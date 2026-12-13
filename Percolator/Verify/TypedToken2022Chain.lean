import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.Token2022Cpi
import Percolator.Verify.TypedSimpleWire
import Percolator.Verify.TypedToken2022Ops
import Percolator.Verify.TypedGenesisReachable

namespace Percolator.Verify.TypedToken2022Chain

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Verify.TypedChainComposition

/-- A mint snapshot uses the transaction serializer, so authority extraction reads the actual mint. -/
def mintSnapshot (c : Chain) (mintKey : Pubkey) : SvmState :=
  serializeTx c [⟨mintKey, false⟩, ⟨splToken2022ProgId, false⟩] [] ByteArray.empty Pubkey.zero

def mintDataPtr : Ptr := AccountView.dataPtr (ACC_MEM_LO + 8)

/-- The permanent delegate is decoded from the supported 32-byte TLV payload. -/
def mintPermanentDelegate (c : Chain) (mintKey : Pubkey) : Option Pubkey :=
  let s := mintSnapshot c mintKey
  match Token2022.findExtensionOffset mintDataPtr (UInt64.ofNat (c.acctOrEmpty mintKey).data.size)
      Token2022.ExtensionType.PermanentDelegate s with
  | .err _ _ => none
  | .ok off _ =>
    if off != 0 && s.mem (mintDataPtr + off - 2) == 32 && s.mem (mintDataPtr + off - 1) == 0 &&
        !memIsZero32 s.mem (mintDataPtr + off) then
      some (readPubkey s (mintDataPtr + off))
    else none

/-- External traces retain the actual collateral mint policy, independently of token account state. -/
def supportedMint (c : Chain) (mintKey : Pubkey) : Prop :=
  let s := mintSnapshot c mintKey
  let specs := txAccSpecs c [⟨mintKey, false⟩, ⟨splToken2022ProgId, false⟩] []
  (match Token2022.requireCollateralMint (ACC_MEM_LO + 8) (accPtr ACC_MEM_LO specs 1)
      (byteArrayRead (c.acctOrEmpty mintKey).data 44) true 1 1 1 1 s with
    | .ok _ _ => true
    | .err _ _ => false) = true

/-- The external token program preserves identity and account authority while permitting freeze/thaw.
    The second disjunct records every ordinary transfer/burn authority, including the mint delegate. -/
def Token2022AccountRule (signers : List Pubkey) (permanentDelegate : Option Pubkey)
    (issuerDebitsAllowed : Bool) (a : ChainAcct) (post : Option ChainAcct) : Prop :=
  (∃ a', post = some a' ∧ a'.isInitToken2022Base165 ∧
    a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
    a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
    a.splAmount.toNat ≤ a'.splAmount.toNat) ∨
  a.splOwner ∈ signers ∨
  (a.splDelegateOpt ≠ 0 ∧ a.splDelegate ∈ signers) ∨
  (issuerDebitsAllowed = true ∧
    ∃ authority, permanentDelegate = some authority ∧ authority ∈ signers)

/-- Issuer custody is an explicit scope condition. Permanent delegates may debit independently
    of the ordinary account delegate. Their debits are excluded, while freeze/thaw remain admissible. -/
structure Token2022ExternalScope (w : TypedWorld) (c c' : AccountDb) where
  runtime : AgaveExternalIxStep splToken2022ProgId w.isOffCurve
    (fun k => k = w.vaultKey) w.allowedSigners c c'
  signers : List Pubkey
  signerPolicy : ExternalSignersValid w.isOffCurve
    (fun k => k = w.vaultKey) w.allowedSigners signers
  mintKey : Pubkey
  vaultMint : ∀ a, c.accts w.vaultKey = some a → a.isInitToken2022Base165 → a.splMint = mintKey
  mintPolicy : supportedMint c mintKey
  permanentDelegate : Option Pubkey
  permanentMatches : permanentDelegate = mintPermanentDelegate c mintKey
  issuerDebitsAllowed : Bool
  issuerExcluded : issuerDebitsAllowed = false
  freezeRule : ∀ a a', c.accts w.vaultKey = some a → a.isInitToken2022Base165 →
    c'.accts w.vaultKey = some a' → a'.splState ≠ a.splState →
    byteArrayReadU32 (c.acctOrEmpty mintKey).data 46 = 1 ∧
      byteArrayReadPubkey (c.acctOrEmpty mintKey).data 50 ∈ signers
  tokenRule : ∀ a, c.accts w.vaultKey = some a → a.isInitToken2022Base165 →
    Token2022AccountRule signers permanentDelegate issuerDebitsAllowed a (c'.accts w.vaultKey)
  mintIdentity : ∀ a, c.accts w.vaultKey = some a →
    (c'.acctOrEmpty a.splMint).data = (c.acctOrEmpty a.splMint).data ∧
    (c'.acctOrEmpty a.splMint).owner = (c.acctOrEmpty a.splMint).owner

private theorem external_vault {w : TypedWorld} {c c' : AccountDb}
    (scope : Token2022ExternalScope w c c') {a : ChainAcct}
    (found : c.accts w.vaultKey = some a) (init : a.isInitToken2022Base165)
    (owner : a.splOwner = w.vaultKey) (delegate : a.splDelegateOpt = 0) :
    ∃ a', c'.accts w.vaultKey = some a' ∧ a'.isInitToken2022Base165 ∧
      a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
      a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
      a.splAmount.toNat ≤ a'.splAmount.toNat := by
  rcases scope.tokenRule a found init with credit | owned | delegated | permanent
  · exact credit
  · have prohibited : ExternalCannotSign w.isOffCurve (fun k => k = w.vaultKey)
        w.allowedSigners a.splOwner := Or.inl ⟨owner ▸ w.hVaultOff, owner⟩
    exact False.elim ((scope.signerPolicy a.splOwner owned) prohibited)
  · exact False.elim (delegated.1 delegate)
  · rw [scope.issuerExcluded] at permanent
    cases permanent.1

/-- Scoped issuer steps preserve backing even when the token account changes frozen state.
    This theorem makes no withdrawal liveness claim. -/
theorem token2022_external_preserves_globalInv {w : TypedWorld} {c c' : AccountDb}
    (scope : Token2022ExternalScope w c c')
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey c' w.dexKey ∧ w.Frozen c c' := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, hMk, hPf⟩ := inv
  have different : splToken2022ProgId ≠ w.progId := w.hProgNe2022.symm
  obtain ⟨lamD, _, hD'⟩ :=
    ProgramAgaveStep.externalTx_preserves_progOwned different scope.runtime hD hDl.1
  obtain ⟨vA', hV', hVi', hMint', hOwn', hDel', _, hAmt⟩ :=
    external_vault scope hV ((isCollateralTokenFor_2022_iff vA).mp hVi) hOwn hDel
  have hmk : MAGIC_MARKET ≠ 0 := by decide
  have hpf : MAGIC_PORTFOLIO ≠ 0 := by decide
  refine ⟨⟨{ dA with lamports := lamD }, vA', hD', hDl, hVk, hBk, hV',
    (isCollateralTokenFor_2022_iff vA').mpr hVi', hMint'.trans hMint,
    hOwn'.trans hOwn, hDel'.trans hDel, Nat.le_trans hBack hAmt, ?_, ?_⟩, ?_⟩
  · intro k a2 h2 hl hd
    obtain ⟨a1, _, h1, _, rfl⟩ :=
      ext_backtrack different scope.runtime h2 hl.1 (fun h => hmk (hl.2.2.symm.trans h))
    exact hMk k a1 h1 hl hd
  · intro k a2 h2 hl hd
    obtain ⟨a1, _, h1, _, rfl⟩ :=
      ext_backtrack different scope.runtime h2 hl.1 (fun h => hpf (hl.2.2.symm.trans h))
    exact hPf k a1 h1 hl hd
  · refine ⟨?_, ?_, ?_⟩
    · intro dA2 h hl
      rw [hD] at h
      cases h
      exact ⟨_, hD', hDl, rfl, rfl⟩
    · intro k a h hl hd
      obtain ⟨_, _, h'⟩ :=
        ProgramAgaveStep.externalTx_preserves_progOwned different scope.runtime h hl.1
      exact ⟨_, h', Or.inl ⟨hl, hd, rfl⟩⟩
    · intro k a h hr
      obtain ⟨_, _, h'⟩ :=
        ProgramAgaveStep.externalTx_preserves_progOwned different scope.runtime h hr.1
      exact ⟨_, h', hr⟩

/-- Other external programs keep Token-2022 custody through the Agave owner rule. -/
theorem token2022_foreign_preserves_globalInv {w : TypedWorld} {c c' : AccountDb} {ext : Pubkey}
    (different : ext ≠ w.progId) (notToken2022 : ext ≠ splToken2022ProgId)
    (runtime : AgaveExternalIxStep ext w.isOffCurve
      (fun k => k = w.vaultKey) w.allowedSigners c c')
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey c' w.dexKey ∧ w.Frozen c c' := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, hMk, hPf⟩ := inv
  obtain ⟨lamD, _, hD'⟩ :=
    ProgramAgaveStep.externalTx_preserves_progOwned different runtime hD hDl.1
  have tokenOwner := ((isCollateralTokenFor_2022_iff vA).mp hVi).1
  obtain ⟨lamV, _, hV'⟩ := runtime.ownerRule w.vaultKey vA hV
    (fun own => notToken2022 (own.symm.trans tokenOwner))
  have hmk : MAGIC_MARKET ≠ 0 := by decide
  have hpf : MAGIC_PORTFOLIO ≠ 0 := by decide
  refine ⟨⟨{dA with lamports := lamD}, {vA with lamports := lamV},
    hD', hDl, hVk, hBk, hV', hVi, hMint, hOwn, hDel, hBack, ?_, ?_⟩, ?_⟩
  · intro k a2 h2 hl hd
    obtain ⟨a1, _, h1, _, rfl⟩ :=
      ext_backtrack different runtime h2 hl.1 (fun h => hmk (hl.2.2.symm.trans h))
    exact hMk k a1 h1 hl hd
  · intro k a2 h2 hl hd
    obtain ⟨a1, _, h1, _, rfl⟩ :=
      ext_backtrack different runtime h2 hl.1 (fun h => hpf (hl.2.2.symm.trans h))
    exact hPf k a1 h1 hl hd
  · refine ⟨?_, ?_, ?_⟩
    · intro dA2 h hl
      rw [hD] at h
      cases h
      exact ⟨_, hD', hDl, rfl, rfl⟩
    · intro k a h hl hd
      obtain ⟨_, _, h'⟩ :=
        ProgramAgaveStep.externalTx_preserves_progOwned different runtime h hl.1
      exact ⟨_, h', Or.inl ⟨hl, hd, rfl⟩⟩
    · intro k a h hr
      obtain ⟨_, _, h'⟩ :=
        ProgramAgaveStep.externalTx_preserves_progOwned different runtime h hr.1
      exact ⟨_, h', hr⟩

/-- Account-preserving steps may advance the slot without changing custody or program records. -/
theorem token2022_accts_eq_preserves_globalInv {w : TypedWorld} {c c' : AccountDb}
    (same : c'.accts = c.accts)
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey c' w.dexKey ∧ w.Frozen c c' := by
  refine ⟨?_, ?_⟩
  · simpa only [TypedChainGlobalInvAtFor, same] using inv
  · obtain ⟨dex, market, retired⟩ := AuthFrozen.refl w.progId w.dexKey c
    exact ⟨fun a h typed => by simpa only [same] using dex a h typed,
      fun k a h typed link => by simpa only [same] using market k a h typed link,
      fun k a h typed => by simpa only [same] using retired k a h typed⟩

/-- A local program-account update lifts independently of the collateral token program. -/
private theorem token2022_local_preserves_globalInv {w : TypedWorld} {c c' : AccountDb}
    {key : Pubkey} (differentDex : key ≠ w.dexKey) (differentVault : key ≠ w.vaultKey)
    (keep : ∀ k, k ≠ key → c'.accts k = c.accts k)
    (dirty : TypedVaultWire.DirtyOK w c c' key)
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey c' w.dexKey ∧ w.Frozen c c' := by
  obtain ⟨d, v, hd, typed, vault, buckets, hv, token, mint, owner, delegate, backing, markets, portfolios⟩ := inv
  have dexKeep := keep w.dexKey differentDex.symm
  have vaultKeep := keep w.vaultKey differentVault.symm
  refine ⟨⟨d, v, dexKeep.trans hd, typed, vault, buckets, vaultKeep.trans hv,
    token, mint, owner, delegate, backing, ?_, ?_⟩, ?_⟩
  · intro k a found hm link
    by_cases eq : k = key
    · subst k
      exact dirty.mkt a found hm link
    · exact markets k a ((keep k eq).symm.trans found) hm link
  · intro k a found hp link
    by_cases eq : k = key
    · subst k
      exact dirty.pfl a found hp link
    · exact portfolios k a ((keep k eq).symm.trans found) hp link
  · refine ⟨?_, ?_, ?_⟩
    · intro a found ht
      exact ⟨a, dexKeep.trans found, ht, rfl, rfl⟩
    · intro k a found hm link
      by_cases eq : k = key
      · subst k
        exact dirty.fmkt a found hm link
      · exact ⟨a, (keep k eq).trans found, Or.inl ⟨hm, link, rfl⟩⟩
    · intro k a found hr
      by_cases eq : k = key
      · subst k
        exact dirty.fret a found hr
      · exact ⟨a, (keep k eq).trans found, hr⟩

private theorem zeroLeg_active : TypedSimpleSpecs.zeroLeg.active = 0 := by
  decide +kernel

private theorem zero_legs_sum (a : ChainAcct)
    (legs : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = TypedSimpleSpecs.zeroLeg) :
    legSum Leg.lockedMm a = 0 := by
  unfold legSum
  apply List.sum_eq_zero_iff_forall_eq_nat.mpr
  intro x member
  obtain ⟨j, jInRange, rfl⟩ := List.mem_map.mp member
  have bound : j < 8 := List.mem_range.mp jInRange
  have eq : legOf a j = TypedSimpleSpecs.zeroLeg := legs j bound
  have inactive : (legOf a j).active = 0 := (congrArg Leg.active eq).trans zeroLeg_active
  simp only [inactive, ↓reduceIte]

private theorem initPortfolio_default_preserves_globalInv {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (present : ∀ k, c.accts k = none → metaIsWritable metas k = false)
    (run : Core.SimpleOps.handleInitPortfolio ACC_MEM_LO
      (serializeTx c metas signers ix w.progId) = .ok () post)
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey (commitTx c metas signers post) w.dexKey ∧
      w.Frozen c (commitTx c metas signers post) := by
  obtain ⟨b, _, ⟨a, found, _, size, header, legs⟩, keep⟩ := (TypedSimpleSpecs.initPortfolio_effect bounds run).1
  obtain ⟨old, oldFound, oldSize, oldMagic, _⟩ := (TypedSimpleSpecs.initPortfolio_effect bounds run).2 b
  have separate (k : Pubkey) (record : ChainAcct) (lookup : c.accts k = some record)
      (different : old.data.size ≠ record.data.size) : b.pflKey ≠ k := by
    intro eq
    have same := Option.some.inj ((eq ▸ oldFound).symm.trans lookup)
    exact different (congrArg (fun a : ChainAcct => a.data.size) same)
  obtain ⟨d, v, hd, typed, _, _, hv, token, _⟩ := id inv
  have differentDex := separate w.dexKey d hd (oldSize ▸ typed.2.1 ▸ by decide)
  have tokenSize := ((isCollateralTokenFor_2022_iff v).mp token).2.1
  have differentVault := separate w.vaultKey v hv (oldSize ▸ tokenSize ▸ by decide)
  apply token2022_local_preserves_globalInv differentDex differentVault
    (fun k different => keep k different (present k)) ?_ inv
  refine TypedVaultWire.DirtyOK.of_lookups oldFound found
    (fun hm => (TypedVaultWire.not_mkt size (by decide) hm).elim) (fun _ _ => ?_)
    (fun hm => (TypedVaultWire.not_mkt oldSize (by decide) hm).elim)
    (fun hr => (TypedVaultWire.not_retired oldMagic (by decide) hr).elim)
  unfold PflMmExact pflOf
  refine Eq.trans ?_ (zero_legs_sum a legs).symm
  exact congrArg UInt64.toNat ((congrArg PortfolioHeader.totalLockedMm header).trans (by rfl))

/-- Successful Core portfolio initialization, including its committed zero-leg invariant. -/
theorem token2022_initPortfolio_preserves_globalInv {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (present : ∀ k, c.accts k = none → metaIsWritable metas k = false)
    (run : LiveOp.initPortfolio.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey (commitTx c metas signers post) w.dexKey ∧
      w.Frozen c (commitTx c metas signers post) := by
  obtain ⟨t, run, committed⟩ := TypedSimpleWire.simple_default_run (by simp) run
  rw [← committed]
  exact initPortfolio_default_preserves_globalInv bounds present run inv

/-- Different record sizes separate a local update from the tracked DEX and Token-2022 vault. -/
private theorem token2022_sized_local_preserves_globalInv {w : TypedWorld} {c c' : AccountDb}
    {key : Pubkey} {old : ChainAcct} (found : c.accts key = some old)
    (notDex : old.data.size ≠ Dex.size.toNat) (notVault : old.data.size ≠ 165)
    (keep : ∀ k, k ≠ key → c'.accts k = c.accts k)
    (dirty : TypedVaultWire.DirtyOK w c c' key)
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey c' w.dexKey ∧ w.Frozen c c' := by
  obtain ⟨d, v, hd, typed, _, _, hv, token, _⟩ := id inv
  have separate (k : Pubkey) (a : ChainAcct) (ha : c.accts k = some a)
      (different : old.data.size ≠ a.data.size) : key ≠ k := by
    intro eq
    have same := Option.some.inj ((eq ▸ found).symm.trans ha)
    exact different (congrArg (fun a : ChainAcct => a.data.size) same)
  exact token2022_local_preserves_globalInv
    (separate _ _ hd (typed.2.1 ▸ notDex))
    (separate _ _ hv (((isCollateralTokenFor_2022_iff v).mp token).2.1 ▸ notVault)) keep dirty inv

/-- Permissionless wind-down preserves Token-2022 custody and every tracked record invariant. -/
theorem token2022_startWindDown_preserves_globalInv {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (present : ∀ k, c.accts k = none → metaIsWritable metas k = false)
    (run : LiveOp.startWindDown.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey (commitTx c metas signers post) w.dexKey ∧
      w.Frozen c (commitTx c metas signers post) := by
  obtain ⟨t, run, committed⟩ := TypedSimpleWire.simple_default_run (by simp) run
  rw [← committed]
  obtain ⟨b, _, _, ⟨a, found, owner, size, read⟩, keep⟩ :=
    (TypedSimpleSpecs.startWindDown_effect bounds run).1
  apply token2022_sized_local_preserves_globalInv b.mkt_some
    (b.mkt_size ▸ by decide) (b.mkt_size ▸ by decide)
    (fun k different => keep k different (present k)) ?_ inv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, markets, _⟩ := id inv
  apply TypedVaultWire.dirtyOK_market b.mkt_some found (owner.trans b.mkt_owner.symm)
    (size.trans b.mkt_size.symm) ⟨b.mkt_owner, b.mkt_size, b.mkt_magic⟩
  · change mktOf a = _ at read
    rw [read]
    refine ⟨rfl, rfl, rfl, fun h => ?_⟩
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      fun resolved => False.elim ((by decide : STATUS_WINDDOWN ≠ STATUS_RESOLVED) resolved)⟩
  · exact markets _ _ b.mkt_some ⟨b.mkt_owner, b.mkt_size, b.mkt_magic⟩

/-- Matcher configuration changes neither locked margin nor any leg or custody record. -/
theorem token2022_setPortfolioMatcher_preserves_globalInv {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (present : ∀ k, c.accts k = none → metaIsWritable metas k = false)
    (run : LiveOp.setPortfolioMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey (commitTx c metas signers post) w.dexKey ∧
      w.Frozen c (commitTx c metas signers post) := by
  obtain ⟨t, run, committed⟩ := TypedSimpleWire.simple_default_run (by simp) run
  rw [← committed]
  obtain ⟨b, old, oldFound, _, _, a, found, _, size, header, legs, keep⟩ :=
    (TypedSimpleSpecs.setPortfolioMatcher_effect bounds run).1
  obtain ⟨old', oldFound', owner, oldSize, magic, _⟩ :=
    (TypedSimpleSpecs.setPortfolioMatcher_effect bounds run).2 b
  have eq := Option.some.inj (oldFound'.symm.trans oldFound)
  subst old'
  apply token2022_sized_local_preserves_globalInv oldFound
    (oldSize ▸ by decide) (oldSize ▸ by decide)
    (fun k different => keep k different (present k)) ?_ inv
  refine TypedVaultWire.DirtyOK.of_lookups oldFound found
    (fun hm => (TypedVaultWire.not_mkt size (by decide) hm).elim) (fun _ link => ?_)
    (fun hm => (TypedVaultWire.not_mkt oldSize (by decide) hm).elim)
    (fun hr => (TypedVaultWire.not_retired magic (by decide) hr).elim)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, portfolios⟩ := id inv
  have pre := portfolios _ _ oldFound ⟨owner, oldSize, magic⟩
    ((congrArg PortfolioHeader.dex header).symm.trans link)
  unfold PflMmExact pflOf at pre ⊢
  rw [header]
  change (PortfolioHeader.readBytes old.data).totalLockedMm.toNat = legSum Leg.lockedMm a
  rw [pre]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j member
  have bound : j < portfolioLayout.count.toNat := List.mem_range.mp member
  have same : legOf a j = legOf old j := by
    unfold legOf
    rw [← portfolioLayout.slotListBytes_getElem a.data bound,
      ← portfolioLayout.slotListBytes_getElem old.data bound]
    simp only [legs]
  simp only [same]

namespace RecordLift

open LeanSVM.Input LeanSVM.Math
open Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Verify.TypedSimpleSpecs
open Percolator.Verify.TypedVaultWire
  (DirtyOK dirtyOK_market not_mkt not_pfl not_retired)
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator.Core.Kernels.Specs (PFrame)
open Percolator.Core.Kernels.Specs.InvMkt (KeepsInv sweepResolvedDust_preserves_inv)
open TypedSimpleWire (acct_eq acctOrEmpty_some_eq accountFrame_of_avoid AccountFrame
  in_slot_dirty inDirtyDataSlots_sub lamports_avoid pureOwnedCM fresh_slot)

private abbrev Inv (w : TypedWorld) (c : AccountDb) :=
  TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey

private def Facts (w : TypedWorld) (k : StepKind) (c c' : AccountDb) : Prop :=
  Inv w c' ∧ w.Frozen c c' ∧ w.splBal c + w.vaultBal c' ≤ w.splBal c' + w.vaultBal c ∧
  (k.isOutflow = false → w.splBal c ≤ w.splBal c')

private theorem token_eq_of_data_eq {a a' : ChainAcct}
    (owner : a'.owner = a.owner) (data : a'.data = a.data) :
    (a'.isCollateralTokenFor splToken2022ProgId ↔ a.isCollateralTokenFor splToken2022ProgId) ∧
      a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
      a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splAmount = a.splAmount := by
  simp only [isCollateralTokenFor_2022_iff, ChainAcct.isInitToken2022Base165,
    ChainAcct.splState, ChainAcct.splMint, ChainAcct.splOwner, ChainAcct.splDelegateOpt,
    ChainAcct.splAmount, owner, data, and_self]

section Lift
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas m : List TxAccMeta} {signers sg : List Pubkey} {ix : ByteArray} {p : Pubkey}
  {n k : Nat} {sPost t : SvmState}

private theorem dirtyUnchanged {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} (hInv : Inv w c)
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
theorem stepFacts_core (hInv : Inv w c) (DirtyKeys : Pubkey → Prop)
    (hOth : ∀ k a, ¬ DirtyKeys k → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hOthN : ∀ k, ¬ DirtyKeys k → c.accts k = none →
      ∀ a', (commitTx c metas signers sPost).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0)
    (hDirty : ∀ k, DirtyKeys k → DirtyOK w c (commitTx c metas signers sPost) k)
    (hDV : ∀ dA vA, c.accts w.dexKey = some dA → c.accts w.vaultKey = some vA → IsDexAcct w.progId dA →
      (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) → vA.isCollateralTokenFor splToken2022ProgId →
      vA.splMint = (dexOf dA).quoteMint → vA.splOwner = w.vaultKey → vA.splDelegateOpt = 0 →
      (dexOf dA).vaultBalance.toNat ≤ vA.splAmount.toNat → ∃ dA' vA',
      (commitTx c metas signers sPost).accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧
      (dexOf dA').vaultPda = w.vaultKey ∧ DexBucketsConserved (dexOf dA') ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
      (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧ vA'.isCollateralTokenFor splToken2022ProgId ∧
      vA'.splMint = (dexOf dA').quoteMint ∧ vA'.splOwner = w.vaultKey ∧ vA'.splDelegateOpt = 0 ∧
      (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat ∧
      vA.splAmount.toNat + (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat + (dexOf dA).vaultBalance.toNat ∧
      (o.isOutflow = false → vA.splAmount.toNat ≤ vA'.splAmount.toNat)) :
    Facts w (.live o) c (commitTx c metas signers sPost) := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, -, -⟩ := id hInv
  obtain ⟨dA', vA', hD', hDxl, hVk', hBk', hQm', hV', hVi', hMint', hOwn', hDel', hBack', hLed, hMono⟩ :=
    hDV dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hBack
  have checked (k : Pubkey) : DirtyOK w c (commitTx c metas signers sPost) k := by
    by_cases hd : DirtyKeys k
    · exact hDirty k hd
    · exact dirtyUnchanged hInv (hOth k · hd) (hOthN k hd)
  unfold Facts
  simp only [TypedWorld.splBal, TypedWorld.vaultBal, acctOrEmpty_eq_of_lookup hV', acctOrEmpty_eq_of_lookup hV,
    acctOrEmpty_eq_of_lookup hD', acctOrEmpty_eq_of_lookup hD]
  exact ⟨⟨dA', vA', hD', hDxl, hVk', hBk', hV', hVi', hMint', hOwn', hDel', hBack',
      fun k => (checked k).mkt, fun k => (checked k).pfl⟩,
    ⟨fun _ h _ => Option.some.inj (hD.symm.trans h) ▸ ⟨dA', hD', hDxl, hQm', hVk'.trans hVk.symm⟩,
      fun k => (checked k).fmkt, fun k => (checked k).fret⟩, hLed, hMono⟩
private def DexAccountPres (w : TypedWorld) (c post : AccountDb) : Prop :=
  ∀ dA, c.accts w.dexKey = some dA → IsDexAcct w.progId dA →
      (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) →
      ∃ dA', post.accts w.dexKey = some dA' ∧
        IsDexAcct w.progId dA' ∧ (dexOf dA').vaultPda = w.vaultKey ∧
        DexBucketsConserved (dexOf dA') ∧
        (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
        (dexOf dA').vaultBalance = (dexOf dA).vaultBalance
private def DexPresFields (d1 d2 : Dex) : Prop :=
  d1.magic = d2.magic ∧ d1.quoteMint = d2.quoteMint ∧
  d1.vaultPda = d2.vaultPda ∧ d1.vaultBalance = d2.vaultBalance ∧
  (DexBucketsConserved d2 → DexBucketsConserved d1)
private theorem frame_dex_preserved {w : TypedWorld} {c post : AccountDb} {dirty : Pubkey → Prop} (h :
    TypedSimpleWire.AccountFrame c post dirty) (hClean : ¬ dirty w.dexKey) : DexAccountPres w c post := by
  intro d hd hDex hPda hConserved
  obtain ⟨d', hd', hOwner, hData⟩ := h.present _ _ hClean hd
  have hRead : dexOf d' = dexOf d := congrArg Dex.readBytes hData
  exact ⟨d', hd', ⟨hOwner.trans hDex.1, hData ▸ hDex.2.1, hRead ▸ hDex.2.2⟩, hRead ▸ hPda,
    hRead ▸ hConserved, congrArg Dex.quoteMint hRead, congrArg Dex.vaultBalance hRead⟩
private theorem dexAccountPres_of {w : TypedWorld} {c post : AccountDb} {d d' : ChainAcct} (hd : c.accts w.dexKey =
    some d) (hd' : post.accts w.dexKey = some d') (hIs : IsDexAcct w.progId d') (hF : DexPresFields (dexOf d') (dexOf
    d)) : DexAccountPres w c post := by
  intro old hOld _ hv hc
  cases hd.symm.trans hOld
  exact ⟨d', hd', hIs, hF.2.2.1.trans hv, hF.2.2.2.2 hc, hF.2.1, hF.2.2.2.1⟩
/-- `StepFacts` for a commit whose writes `W` avoid every slot outside the dirty keys `D`. -/
private theorem stepFacts_of_avoid {W : UInt64 → Prop} (D :
    Pubkey → Prop) (hB : AgaveTxBounds c metas signers ix) (hInv : Inv w c) (hMem : MemStackOr (serializeTx c metas
    signers ix w.progId) sPost W) (hDisj : SlotsAvoid c metas signers D W) (hVault : ¬ D w.vaultKey) (hDex : D
    w.dexKey → DexAccountPres w c (commitTx c metas signers sPost)) (hDirty : ∀ k, D k → DirtyOK w c (commitTx c metas
    signers sPost) k) : Facts w (.live o) c (commitTx c metas signers sPost) := by
  have clean := accountFrame_of_avoid hB hMem hDisj
  refine stepFacts_core hInv D clean.present clean.absent hDirty ?_
  intro d v hd hv hDl hPda hConserved hToken hMint hOwner hDelegate hBacked
  obtain ⟨d', hd', hDex', hPda', hConserved', hQuote, hBalance⟩ :=
    Classical.byCases hDex (frame_dex_preserved clean) d hd hDl hPda hConserved
  obtain ⟨v', hv', hOwner', hData⟩ := clean.present _ _ hVault hv
  obtain ⟨hToken', hMint', hOwner'', hDelegate', hAmount⟩ := token_eq_of_data_eq hOwner' hData
  exact ⟨d', v', hd', hDex', hPda', hConserved', hQuote, hv', hToken'.mpr hToken,
    hMint'.trans (hMint.trans hQuote.symm), hOwner''.trans hOwner, hDelegate'.trans hDelegate,
    by rwa [hBalance, hAmount], Nat.le_of_eq (by rw [hBalance, hAmount]),
    fun _ => Nat.le_of_eq (congrArg UInt64.toNat hAmount.symm)⟩
private theorem ne_dex {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : Inv w c)
    (hD : (c.acctOrEmpty k).data.size ≠ Dex.size.toNat) : w.dexKey ≠ k := by
  obtain ⟨dA, -, hdA, hDl, -⟩ := id hInv
  rintro rfl
  exact hD ((congrArg (·.data.size) (acctOrEmpty_some_eq hdA)).trans hDl.2.1)
private theorem ne_vault {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : Inv w c)
    (hV : (c.acctOrEmpty k).data.size ≠ 165) : w.vaultKey ≠ k := by
  obtain ⟨-, vA, -, -, -, -, hvA, hVi, -⟩ := id hInv
  rintro rfl
  exact hV ((congrArg (·.data.size) (acctOrEmpty_some_eq hvA)).trans ((isCollateralTokenFor_2022_iff vA).mp hVi).2.1)
private theorem stepFacts_slot {b : TxSlotBundle c metas
    signers ix w.progId n} {i : Fin n} {old : ChainAcct} {sz : UInt64} (hInv : Inv w c) (hold : c.accts (b.key i) =
    some old) (hSz : old.data.size = sz.toNat) (hFrame : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val])) (hDirty
    : DirtyOK w c (commitTx c metas signers sPost) (b.key i)) (hD : sz.toNat ≠ Dex.size.toNat := by decide) (hV :
    sz.toNat ≠ 165 := by decide) : Facts w (.live o) c (commitTx c metas signers sPost) :=
  stepFacts_of_avoid (· = b.key i) b.hB hInv hFrame
    (SlotsAvoid.of_dirtyDataSlots (b := b) fun _ h => congrArg b.key (Fin.ext (List.mem_singleton.mp h)))
    (ne_vault hInv (acctOrEmpty_some_eq hold ▸ hSz ▸ hV))
    (absurd · (ne_dex hInv (acctOrEmpty_some_eq hold ▸ hSz ▸ hD))) fun _ h => h ▸ hDirty
private theorem stepFacts_dexMkt {b : TxSlotBundle c metas
    signers ix w.progId n} {i j : Fin n} {d m : ChainAcct} (hInv : Inv w c) (ni : b.nonDup i = true) (nj : b.nonDup j
    = true) (wi : metaIsWritable metas (b.key i) = true) (wj : metaIsWritable metas (b.key j) = true) (hd : c.accts
    (b.key i) = some d) (hm : c.accts (b.key j) = some m) (hDl : IsDexAcct w.progId d) (sm : m.data.size =
    Market.size.toNat) (hFrame : MemStackOr b.sPre sPost (fun x => inSpan (b.dataPtr i.val) Dex.size x ∨ inSpan
    (b.dataPtr j.val) Market.size x))
    (hF : b.key i = w.dexKey → DexPresFields (Dex.read sPost (b.dataPtr i.val)) (dexOf d)) (hMkt : ∀ m',
    (commitTx c metas signers sPost).accts (b.key j) = some m' → m'.owner = m.owner → m'.data.size = m.data.size →
    mktOf m' = Market.read sPost (b.dataPtr j.val) → DirtyOK w c (commitTx c metas signers sPost) (b.key j)) :
    Facts w (.live o) c (commitTx c metas signers sPost) := by
  have hDirty : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val, j.val]) := hFrame.weaken fun _ hx =>
    hx.elim (in_slot_dirty ni (by simp) hd hDl.2.1) (in_slot_dirty nj (by simp) hm sm)
  obtain ⟨d', hd', hO, hS, -, hR⟩ := Dex.readBytes_commitTx b rfl hDirty ni hd (hDl.2.1 ▸ Nat.le_refl _) wi
  obtain ⟨m', hm', hO', hS', -, hR'⟩ := Market.readBytes_commitTx b rfl hDirty nj hm (sm ▸ Nat.le_refl _) wj
  have dex (key : w.dexKey = b.key i) : DexAccountPres w c (commitTx c metas signers sPost) := by
    have fields : DexPresFields (dexOf d') (dexOf d) := by
      change DexPresFields (Dex.readBytes d'.data) (dexOf d)
      rw [hR]
      exact hF key.symm
    exact dexAccountPres_of (key ▸ hd) (key ▸ hd') ⟨hO.trans hDl.1, hS.trans hDl.2.1, fields.1.trans hDl.2.2⟩ fields
  exact stepFacts_of_avoid (fun k => k = b.key i ∨ k = b.key j) b.hB hInv hDirty
    (SlotsAvoid.of_dirtyDataSlots (b := b) fun _ h => (List.mem_cons.mp h).imp (congrArg b.key ∘ Fin.ext)
      (congrArg b.key ∘ Fin.ext ∘ List.mem_singleton.mp))
    (fun h => h.elim (ne_vault hInv (acctOrEmpty_some_eq hd ▸ hDl.2.1 ▸ by decide))
      (ne_vault hInv (acctOrEmpty_some_eq hm ▸ sm ▸ by decide)))
    (fun h => h.elim dex
      (absurd · (ne_dex hInv (acctOrEmpty_some_eq hm ▸ sm ▸ by decide))))
    fun _ h => h.elim (· ▸ DirtyOK.sized hd hd' (hDl.2.1 ▸ by decide) (hS.trans hDl.2.1 ▸ by decide)
      (hS.trans hDl.2.1 ▸ by decide) (absurd · (not_retired (m := MAGIC_DEX) hDl.2.2))) (· ▸ hMkt m' hm' hO' hS' hR')
private theorem slot_dirty {b : TxSlotBundle c metas signers ix p n} {i : Fin n} {a :
    ChainAcct} {sz : UInt64} {s t : SvmState} (nd : b.nonDup i = true) (h : c.accts (b.key i) = some a) (hs :
    a.data.size = sz.toNat) (hW : MemStackOr s t (inSpan (b.dataPtr i.val) sz)) : MemStackOr s t (b.inDirtyDataSlots
    [i.val]) :=
  hW.weaken fun _ => in_slot_dirty nd (List.mem_singleton_self _) h hs
private def MktKeep (m' m : Market) : Prop :=
  m'.dex = m.dex ∧ mktFrozenFields m' = mktFrozenFields m ∧ m'.magic = m.magic ∧ (MktGlobalInv m → MktGlobalInv m')
private theorem keep_of_oracle_rules {pre post : Market} {s : SvmState} {ix : LeanSVM.ByteSlice}
    (rules : TypedCoreExactRules.OracleRules s ix pre post) : MktKeep post pre := by
  have framed := congrArg (fun m => { m with premiumEwma := pre.premiumEwma }) rules.2.2.2.2.2.2.2.2.2.2
  exact (congrArg (MktKeep post) framed).mp ⟨rfl, rfl, rfl, id⟩
private theorem oracleRules (b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p)
    (hv : SpanValid b.mktData Market.size) (run : handleUpdateOracle ACC_MEM_LO b.tx.sPre = .ok () t) :
    TypedCoreExactRules.OracleRules b.tx.sPre ⟨afterAccsPtr ACC_MEM_LO b.tx.specs + 8, UInt64.ofNat ix.size⟩
      (Market.read b.tx.sPre b.mktData) (Market.read t b.mktData) := by
  obtain ⟨_, _, _, _, parsed, rules⟩ := TypedCoreExactRules.handleUpdateOracle_funding_and_snap
    ACC_MEM_LO (serializeTx c metas signers ix p) t
    (show 400 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) (show STACK_MEM_HI - 40 ≠ 0 by decide) run
  obtain ⟨_, _, rfl, _, rfl, _⟩ := Lifecycle.UpdateOracleAccs.unpack_sound b.tx.hB parsed
  exact rules hv b.tx.ixSpanValid
theorem updateOracle_default {w : TypedWorld} {c metas signers ix t}
    (hB : AgaveTxBounds c metas signers ix) (hInv : Inv w c)
    (hRun : LiveOp.updateOracle.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    Facts w (.live .updateOracle) c (commitTx c metas signers t) := by
    have eff := oracle_effect hB hRun
    obtain ⟨b, old, hOld, -⟩ := eff.1
    obtain ⟨hOwn, size, hMag, hWrt, hv, writes⟩ := eff.2 b old hOld
    have keep := keep_of_oracle_rules (oracleRules b hv hRun)
    have hFrame := slot_dirty (b.allNonDup 0) hOld size writes
    let post := commitTx c metas signers t
    let wire : TxCommitAuto.ChainWireEnv c w.progId handleUpdateOracle metas signers ix 2 post :=
      ⟨b.tx, t, hRun, rfl⟩
    have nd := b.allNonDup 0
    have read := TxCommitAuto.commit_mem_to_acct wire ⟨hFrame⟩ (j := 0) nd (Or.inl hWrt)
    obtain rfl : b.tx.acct 0 = old := acct_eq b.tx hOld
    have fit := Nat.le_of_eq size.symm
    have hRead := read.struct (svm_codec Market) fit
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMk, -⟩ := id hInv
    refine stepFacts_slot hInv hOld size hFrame
      (dirtyOK_market hOld (TxCommitAuto.commit_lookup wire nd hWrt) read.owner_eq read.data_size_eq
        ⟨hOwn, size, hMag⟩ ?_ (hMk _ _ hOld ⟨hOwn, size, hMag⟩))
    exact (congr (congrArg MktKeep hRead) (Market.readBytes_eq_read_pre b.tx nd fit)).mpr keep
private theorem closeAndCommit (b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId)
    (hInv : Inv w c) (hWrt : metaIsWritable metas b.accKey = true)
    (wj : metaIsWritable metas (b.tx.key b.destCanon) = true) (ne : b.accKey ≠ b.destKey)
    (hOwnPre : (b.tx.acct 0).owner = w.progId) (closeSize : UInt64)
    (hSzVal : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = closeSize)
    (size : closeSize = PflOff.size ∨ closeSize = Market.size)
    (hRun : closeProgram b.tx 0 b.destCanon closeSize b.tx.sPre = .ok () t) :
    Facts w (.live .closeAccount) c (commitTx c metas signers t) := by
  have fit4 : 4 ≤ closeSize.toNat := size.elim (· ▸ by decide) (· ▸ by decide)
  have ni : b.tx.nonDup 0 = true := b.acc_nonDup
  have nj := b.dest_canon_nonDup
  have info := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := [])
    (s := b.tx.sPre) (MemStackOr.refl _ _) ni
  change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
  rw [hSzVal] at info
  have hs : (b.tx.acct 0).data.size = closeSize.toNat := info.symm
  have hold : c.accts b.accKey = some (b.tx.acct 0) :=
    TypedVaultSpecs.present_of_data_size_pos (show 0 < (b.tx.acct 0).data.size by omega)
  have distinct : (0 : Fin 3) ≠ b.destCanon := fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)
  obtain ⟨_, mid, hFr0, hLam, magic⟩ := closeTail b.tx ni nj distinct hWrt wj hSzVal
    (Nat.le_of_eq hs.symm) fit4 b.dest_canon_key hRun
  have h4 : 4 ≤ (b.tx.acct 0).data.size := hs ▸ fit4
  have slot := b.tx.slot_info ni
  have keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) : t.mem x = mid.mem x := by
    have lo := inSlotHeaderOrData_ge_accLo slot.1 slot.2.1 hx
    have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := lamports_avoid b.tx hj (D := fun _ => False)
      (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hx
    exact hLam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) lo), not_or.mpr ⟨sep nj, sep ni⟩⟩)
  have head := b.tx.hdr_unchanged_of_inDirtyDataSlots hFr0 ni
  have valid := FrameAuto.slot_spanValid (slot_base_span (b := b.tx) (i := 0) (w := 88)
    (by simp [slotSize, ABI.maxPermittedDataIncrease])) ni
  have hm := (readU32_eq_of_memEqRange (a := b.tx.dataPtr 0) (s1 := t) (s2 := mid)
    (Nat.le_trans (Nat.add_le_add_left fit4 _) (Nat.le_of_lt (b.tx.slot_dataSpanValid_of_eq ni hSzVal).2))
    (fun x hx => keep (.inr (.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left h4 _)⟩)))).trans magic
  have hCase := size.imp (fun pf => hs.trans (congrArg UInt64.toNat pf)) (fun pf => hs.trans (congrArg UInt64.toNat pf))
  obtain ⟨aPost, haPost, hPostOwn, hPostSz, -, -, -, hPostU32, -⟩ := b.tx.commitTx_dirty_readback _
    (i := 0) ni hold hWrt (fun x hx => (keep (.inl hx)).trans ((head.subspan valid (off := 40) (subSz := 32)
      (by decide) x hx).symm)) fun x hx => (keep (.inr (.inl hx))).trans
        ((head.subspan valid (off := 80) (subSz := 8) (by decide) x hx).symm)
  have hRet : IsRetiredAcct w.progId aPost := ⟨hPostOwn.trans hOwnPre, hPostSz ▸ h4, by
    rw [hPostU32 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
    exact hm⟩
  exact stepFacts_of_avoid (· = b.accKey) b.tx.hB hInv (hFr0.trans_union hLam)
    ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun _ h =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h))).union
      ((lamports_avoid b.tx b.dest_canon_nonDup).union (lamports_avoid b.tx b.acc_nonDup)))
    (ne_vault hInv (hCase.elim (· ▸ by decide) (· ▸ by decide)))
    (absurd · (ne_dex hInv (hCase.elim (· ▸ by decide) (· ▸ by decide))))
    fun _ h => h ▸
      DirtyOK.of_lookups hold haPost (fun h => absurd (h.2.2.symm.trans hRet.2.2) (by decide))
        (fun h => absurd (h.2.2.symm.trans hRet.2.2) (by decide)) (fun _ _ => Or.inr hRet) fun _ => hRet
theorem closeAccount_default {w : TypedWorld} {c metas signers ix t}
    (bounds : AgaveTxBounds c metas signers ix) (hInv : Inv w c)
    (run : LiveOp.closeAccount.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    Facts w (.live .closeAccount) c (commitTx c metas signers t) := by
    obtain ⟨b, _, ne, _, wi, wj, own, sz, kind, len, _, tail⟩ := closeAccount_effect bounds run
    exact closeAndCommit b hInv wi wj ne own sz len kind tail
private theorem mktGlobalInv_resolved {m' m : Market} {a d : UInt64} (h : MktGlobalInv m) (hL : m'.adlLong =
    m.adlLong) (hS : m'.adlShort = m.adlShort) (hF : m'.maxFrontBps = m.maxFrontBps) (hI : m'.insFronted = 0) (hN :
    m'.resolvedNum = min a d) (hD : m'.resolvedDen = d) : MktGlobalInv m' := by
  refine ⟨hL ▸ h.1, hS ▸ h.2.1, hF ▸ h.2.2.1, Or.inr hI, fun _ => hI, fun _ => ?_⟩
  rw [hN, hD, UInt64ArithAuto.toNat_min]
  exact Nat.min_le_right _ _
private theorem resolve_sweep (b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix w.progId)
    (pf : PFrame b.dexData b.mktData STACK_MEM_HI) (inv : Inv w c) {d m : ChainAcct} {s4 : SvmState}
    (hd : c.accts b.dexKey = some d) (hm : c.accts b.mktKey = some m) (hMkt : IsMktAcct w.progId m)
    (linked : (mktOf m).dex = b.dexKey) (hFr : MemStackOr b.tx.sPre s4 (inSpan b.mktData Market.size))
    (dexPre : Dex.read s4 b.dexData = dexOf d) {num den : UInt64}
    (rf4 : Market.read s4 b.mktData = { mktOf m with
      resolvedNum := min num den
      resolvedDen := den, status := STATUS_RESOLVED, insFronted := 0 })
    (run : Core.Kernels.sweepResolvedDust b.dexData b.mktData s4 = .ok () t) :
    MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) ∧
      (b.dexKey = w.dexKey → DexPresFields (Dex.read t b.dexData) (dexOf d)) ∧
      (Market.read t b.mktData).dex = (mktOf m).dex ∧
      ((mktOf m).dex = w.dexKey → MktKeep (Market.read t b.mktData) (mktOf m)) := by
  have ident := (TypedTradeWire1.sweepResolvedDust_id pf run).1
  have marketMagic : (Market.read t b.mktData).magic = (mktOf m).magic := by
    rw [ident.2.1, rf4]
  have marketDex : (Market.read t b.mktData).dex = (mktOf m).dex := by
    rw [ident.2.2.1, rf4]
  have touched : MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
    (hFr.weaken fun _ => Or.inr).trans_same ((TypedTradeWire1.sweepResolvedDust_frame pf run).weaken fun _ h =>
      h.imp (Percolator.Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
        (Percolator.Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide)))
  have preserve (key : b.dexKey = w.dexKey) :
      KeepsInv (dexOf d) (Market.read s4 b.mktData) (Dex.read t b.dexData) (Market.read t b.mktData) := by
    obtain ⟨dA, -, hD, -, -, conserved, -, -, -, -, -, -, hMarket, -⟩ := id inv
    have hC : DexBucketsConserved (dexOf d) :=
      Option.some.inj (hD.symm.trans (key ▸ hd)) ▸ conserved
    have next : MktGlobalInv (Market.read s4 b.mktData) := by
      rw [rf4]
      exact mktGlobalInv_resolved (hMarket _ _ hm hMkt (linked.trans key)) rfl rfl rfl rfl rfl rfl
    obtain ⟨_, _, readback, facts⟩ := sweepResolvedDust_preserves_inv (pf.leg (i := 0) (by decide))
      s4 t dexPre rfl rfl rfl next hC run
    simpa only [readback.rd, readback.rm] using facts
  refine ⟨touched, ?_, marketDex, ?_⟩
  · intro key
    obtain ⟨-, -, mint, vault, balance, conserved⟩ := preserve key
    exact ⟨ident.1.trans (congrArg Dex.magic dexPre), mint, vault, balance, fun _ => conserved⟩
  · intro key
    obtain ⟨global, frozen, -⟩ := preserve (linked.symm.trans key)
    rw [rf4] at frozen
    exact ⟨marketDex, frozen, marketMagic, fun _ => global⟩
theorem resolveMarket_default {w : TypedWorld} {c metas signers ix t}
    (hB : AgaveTxBounds c metas signers ix) (hInv : Inv w c)
    (hRun : LiveOp.resolveMarket.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    Facts w (.live .resolveMarket) c (commitTx c metas signers t) := by
    obtain ⟨b, d, m, mid, hd, hm, hDl, hMkt, linked, pf, hFr, dexPre, rf4, run⟩ :=
      (resolveMarket_effect hB hRun).2
    obtain ⟨hMem, hDexF, link, keep⟩ := resolve_sweep b pf hInv hd hm hMkt linked hFr dexPre rf4 run
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMk, -⟩ := id hInv
    refine stepFacts_dexMkt hInv (b.allNonDup 0) (b.allNonDup 1) b.dex_writable b.mkt_writable hd hm hDl
      hMkt.2.1 hMem hDexF fun _ hm' hO hS hR => ?_
    by_cases tracked : (mktOf m).dex = w.dexKey
    · exact dirtyOK_market hm hm' hO hS hMkt (hR ▸ keep tracked) (hMk _ _ hm hMkt)
    · exact DirtyOK.of_lookups hm hm' (fun _ key => (tracked ((congrArg Market.dex hR).trans link ▸ key)).elim)
        (fun pfl _ => absurd pfl (not_pfl (hS.trans hMkt.2.1))) (fun _ key => (tracked key).elim)
        (absurd · (not_retired hMkt.2.2))
private theorem marketBirthInv {s : SvmState} {ix : LeanSVM.ByteSlice} {m : Market}
    (birth : TypedCoreExactRules.BirthRules s ix m) : MktGlobalInv m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, front, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, status, long, short, -, -, -, -, -, -, -, -, ins, -⟩ := birth
  exact ⟨UInt64.le_of_eq long, UInt64.le_of_eq short, front, Or.inr ins, fun _ => ins,
    fun resolved => absurd (status.symm.trans resolved) (by decide)⟩
theorem createMarket_default {w : TypedWorld} {c metas signers ix t}
    (bounds : AgaveTxBounds c metas signers ix) (inv : Inv w c)
    (run : LiveOp.createMarket.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    Facts w (.live .createMarket) c (commitTx c metas signers t) := by
    obtain ⟨b, d, m, hd, hm, isDex, size, magic, wd, wm, frame, dex, _, vm, _⟩ := createMarket_effect bounds run
    obtain ⟨_, _, _, _, _, _, parse, rules⟩ := TypedCoreExactRules.handleCreateMarket_birth_rules _ _ _
      (show 400 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) run
    obtain ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds parse
    exact stepFacts_dexMkt inv (b.allNonDup 0) (b.allNonDup 1) wd wm hd hm isDex size frame
      (fun _ => dex ▸ ⟨rfl, rfl, rfl, rfl, id⟩)
      fun _ hm' _ hS hR => DirtyOK.of_lookups hm hm' (fun _ _ => hR ▸ marketBirthInv (rules vm))
        (absurd · (not_pfl (hS.trans size))) (fun h => absurd (h.2.2.symm.trans magic) (by decide))
        (absurd · (not_retired magic))
private theorem fresh_vault_dirty {w : TypedWorld} {c post : AccountDb} {key : Pubkey} {token : ChainAcct}
    (oldEmpty : ∀ a, c.accts key = some a → a.data.size = 0)
    (lookup : post.accts key = some token) (size : token.data.size ≤ 165) : DirtyOK w c post key where
  mkt _ h hm _ := absurd (Option.some.inj (lookup.symm.trans h) ▸ hm.2.1)
    (Nat.ne_of_lt (Nat.lt_of_le_of_lt size (by decide)))
  pfl _ h hp _ := absurd (Option.some.inj (lookup.symm.trans h) ▸ hp.2.1)
    (Nat.ne_of_lt (Nat.lt_of_le_of_lt size (by decide)))
  fmkt a h hm _ := absurd hm (not_mkt (sz := 0) (oldEmpty a h))
  fret a h hr := absurd (oldEmpty a h ▸ hr.2.1) (by decide)
theorem core_checkSysProg_ok {sysProg : AccountView} {s s' : SvmState} (h :
    Percolator.Core.Kernels.checkSysProg sysProg s = .ok () s') : accKey s sysProg = systemProgId ∧ s' = s :=
  (checkSystemProgWithErr_ok_iff sysProg PErr.invalidSysProg s s').mp h
private theorem pre_ok {α : Type} {m : SolanaM α} (hf : CpiHandlerFree m) {c metas signers ix p hCpi} {a : α}
    (h : m (serializeTxWithCpi c metas signers ix p hCpi) = .ok a (serializeTxWithCpi c metas signers ix p hCpi)) :
    m (serializeTx c metas signers ix p) = .ok a (serializeTx c metas signers ix p) :=
  hf defaultCpiHandler _ _ _ h
local notation "vaultW " b:max => fun x : Ptr => inSpan (TxSlotBundle.slotPtr b 1 + ABI.accLamportsOffset) 8 x ∨
  TxSlotBundle.inDirtySlots b [3] x
private theorem initDex_finish (b : Lifecycle.InitDexAccs.Bundle c metas signers ix w.progId) (hInv : Inv w c)
    {old : ChainAcct} (hd : c.accts b.dexKey = some old) (sd : old.data.size = Dex.size.toNat)
    (oldMagic : byteArrayReadU32 old.data 0 = 0) (hWrtD : metaIsWritable metas b.dexKey = true)
    (hWrtV : metaIsWritable metas b.vaultPdaKey = true) (vaultSize : (b.tx.acct 3).data.size = 0)
    {s4 : SvmState} (len : s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165)
    (W4 : MemStackOr b.tx.sPre s4 (vaultW b.tx)) (header : AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) 88)
    (tail : MemStackOr s4 sPost (inSpan (AccountView.dataPtr (b.tx.slotPtr 0)) Dex.size)) :
    Facts w (.live .initDex) c (commitTx c metas signers sPost) := by
  have nd := b.allNonDup
  have tailHead : AccMemUnchanged s4 sPost (b.tx.slotPtr 0) 88 := by
    apply tail.accMemUnchanged ((WireAuto.CpiBufAuto.inAccMem_slot (nd 0)).spanValid (by
      change 88 ≤ 88 + _ + _
      omega))
    intro x hx hit
    exact (Nat.not_le_of_lt hx.2) (dataPtr_toNat_of_lt (FrameAuto.header_end_lt (b := b.tx) (nd 0)) ▸ hit.1)
  have read : SlotReadback b.tx sPost 0 := (readback_of_header (i := 0) ⟨nd 0, hWrtD⟩
    (header.trans tailHead)).1
  have full := (slot_dirty (nd 0) hd sd tail).weaken fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots
  have tailVault := (b.tx.slot_unchanged_of_memStackOr full (nd 3) (by decide)).1
  have same := tailVault.readU64 (off := ABI.accDataLenOffset) (b.tx.slot_spanValid (nd 3)).2
    (vaultSize ▸ by decide)
  have hDLPostV : sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165 := same.symm ▸ len
  have hFrame := (W4.trans tail).weaken (w2 := fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan b.dexData Dex.size x ∨ b.tx.inDirtySlots [3] x) fun _ hx => hx.elim (Or.imp_right Or.inr) (Or.inr ∘ Or.inl)
  let v : Fin 6 := 3
  have hdPostSz := read.data_size_eq.trans (congrArg (·.data.size) (acct_eq b.tx hd))
  have hvPost : (commitTx c metas signers sPost).accts b.vaultPdaKey = some (readChainAcctFromSlot sPost
      b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct v).executable) :=
    commitTx_writable_at_slot c metas signers sPost hWrtV (Nat.lt_of_lt_of_le v.isLt b.tx.hLen) rfl
      (b.tx.hNonDup v (nd v))
  have hvPostSz : (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3)
      (b.tx.acct v).executable).data.size ≤ 165 := by
    rw [readChainAcctFromSlot_size]
    exact UInt64.le_iff_toNat_le.mp hDLPostV
  have hv0 {a} (h : c.accts b.vaultPdaKey = some a) : a.data.size = (0 : UInt64).toNat :=
    acct_eq b.tx (i := v) h ▸ vaultSize
  have hDNeDex : w.dexKey ≠ b.dexKey := by
    obtain ⟨_, -, hdA, hDl, -⟩ := id hInv
    exact fun e => absurd (((Option.some.inj ((e ▸ hdA).symm.trans hd)) ▸ hDl.2.2).symm.trans oldMagic) (by decide)
  let dirty : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  have avoidDex : SlotsAvoid c metas signers dirty (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0])
      (fun i hi => Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))))).mono
      fun _ hx => in_slot_dirty (nd 0) (List.mem_singleton_self 0) hd sd hx
  have avoidVaultDirty : SlotsAvoid c metas signers dirty (b.tx.inDirtySlots [3]) :=
    SlotsAvoid.of_dirtySlots (b := b.tx) fun i hi => Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  have dex : DirtyOK w c (commitTx c metas signers sPost) b.dexKey :=
    DirtyOK.sized hd read.lookup (sd ▸ by decide) (hdPostSz.trans sd ▸ by decide) (hdPostSz.trans sd ▸ by decide)
      (absurd · (not_retired oldMagic))
  have vault : DirtyOK w c (commitTx c metas signers sPost) b.vaultPdaKey :=
    fresh_vault_dirty (fun _ h => hv0 h) hvPost hvPostSz
  have hvD := ne_vault hInv (show (b.tx.acct 0).data.size ≠ 165 from (acct_eq b.tx hd ▸ sd) ▸ by decide)
  have hvV := ne_vault hInv (show (b.tx.acct v).data.size ≠ 165 from vaultSize ▸ by decide)
  have hdV := ne_dex hInv (show (b.tx.acct v).data.size ≠ Dex.size.toNat from vaultSize ▸ by decide)
  refine stepFacts_of_avoid (o := .initDex) dirty b.tx.hB hInv hFrame
    (AgaveAuto.SlotsAvoid.union (lamports_avoid b.tx (nd 1)) (avoidDex.union avoidVaultDirty))
    (fun h => h.elim hvD hvV) (fun h => h.elim (absurd · hDNeDex) (absurd · hdV)) ?_
  exact fun _ h => h.elim (· ▸ dex) (· ▸ vault)
theorem initDex_token2022 {w : TypedWorld} {c metas signers ix hCpi post}
    (bounds : AgaveTxBounds c metas signers ix) (inv : Inv w c)
    (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
    (run : LiveOp.initDex.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post) :
    Facts w (.live .initDex) c (commitTx c metas signers post) := by
  obtain ⟨b, _, _, _, old, s4, hd, sd, magic, wd, wv, vsz, len, frame, header, tail⟩ :=
    initDex_effect bounds policy.toAgave (Or.inr ⟨w.hProgNe2022,
        (TypedToken2022Guard.token2022NoOwnerEscalation_of_policy policy)⟩)
      (pre_ok (TypedSimpleWire.cpiFree_unpack_initDex _)) run
  have nd := b.allNonDup
  have inside : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  exact initDex_finish b inv hd sd magic wd wv vsz len
    (frame.weaken fun _ => Or.imp_right fun hit => ⟨3, by decide, nd 3, TypedSimpleWire.withinSlot_full inside
        hit⟩) header tail

/-- The remaining lifecycle handlers lift to Token-2022 without assuming a postcondition. -/
theorem lifecycle {w : TypedWorld} {c : AccountDb} {o : LiveOp}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (covered : o ∈ [.initDex, .createMarket, .updateOracle, .resolveMarket, .closeAccount])
    (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
    (run : o.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey (commitTx c metas signers post) w.dexKey ∧
      w.Frozen c (commitTx c metas signers post) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at covered
  rcases covered with rfl | rfl | rfl | rfl | rfl
  · have facts := initDex_token2022 bounds inv policy run
    exact ⟨facts.1, facts.2.1⟩
  all_goals
    obtain ⟨t, run, committed⟩ := TypedSimpleWire.simple_default_run (by simp) run
    rw [← committed]
  · have facts := createMarket_default bounds inv run
    exact ⟨facts.1, facts.2.1⟩
  · have facts := updateOracle_default bounds inv run
    exact ⟨facts.1, facts.2.1⟩
  · have facts := resolveMarket_default bounds inv run
    exact ⟨facts.1, facts.2.1⟩
  · have facts := closeAccount_default bounds inv run
    exact ⟨facts.1, facts.2.1⟩

end Lift

end RecordLift

/-- Wire positions of vault transfers and the liquidation fee. -/
def token2022TransferSlots (o : LiveOp) : Fin 7 × Fin 7 × Fin 7 :=
  match o with
  | .depositCollateral | .depositInsurance | .depositBuffer => (3, 5, 4)
  | .claimReward => (4, 5, 3)
  | _ => (5, 3, 4)

/-- Input-only scope for a transfer against the tracked DEX and supported base token accounts. -/
structure Token2022TransferScope (w : TypedWorld) (o : LiveOp) (c : AccountDb)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Prop where
  tracked : ∀ b : TypedToken2022Vault.Slots c metas signers ix w.progId, b.key 0 = w.dexKey
  inputs : ∀ b : TypedToken2022Vault.Slots c metas signers ix w.progId,
    TypedToken2022Ops.TokenInputs b (token2022TransferSlots o).1
      (token2022TransferSlots o).2.1 (token2022TransferSlots o).2.2

namespace RecordLift

open Percolator.Verify.TypedToken2022Vault
open Percolator.Verify.TypedToken2022Ops
open Percolator.Verify.TypedVaultWire (DirtyOK not_mkt not_pfl not_retired)
open LeanSVM.Verify.AgaveAuto

variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler} {post : SvmState}

private inductive TransferMove {o : LiveOp} (b : Slots c metas signers ix w.progId) (amount : UInt64)
    (du : Dex → Dex) : Fin 7 → Fin 7 → Fin 7 → Prop where
  | deposit (auth : Authorization b vaultSlots)
      (credit : ∀ d, (du d).vaultBalance = d.vaultBalance + amount) : TransferMove (o := o) b amount du 3 5 4
  | withdraw {sl : TransferSlots} (auth : Authorization b sl)
      (funded : amount.toNat ≤ (dexOf (b.acct 0)).vaultBalance.toNat)
      (outflow : o.isOutflow = true)
      (debit : ∀ d, (du d).vaultBalance = d.vaultBalance - amount) :
      TransferMove (o := o) b amount du sl.vault sl.counterparty sl.mint

private theorem transfer_tracked {α : Type} {codec : TypedStructCodec α}
    {b bExact : Slots c metas signers ix w.progId} {stSz : UInt64} {stMagic : UInt32}
    {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (inv : Inv w c) (tracked : b.key 0 = w.dexKey)
    (pre : PreGen codec b stSz stMagic)
    (records : PostGen codec b src dst mint amount du au hCpi post)
    (tokens : CollateralPostGen splToken2022ProgId bExact src dst mint amount post)
    (move : TransferMove (o := o) b amount du src dst mint)
    (state : DirtyOK w c (commitTx c metas signers post) (b.key 1))
    (fields : ∀ d, (du d).magic = d.magic ∧ (du d).vaultPda = d.vaultPda ∧
      (du d).quoteMint = d.quoteMint := by exact fun _ => ⟨rfl, rfl, rfl⟩) :
    Inv w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post) := by
  have facts : Facts w (.live o) c (commitTx c metas signers post) := by
    refine stepFacts_core inv (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
      (fun k a nk ha => records.others k a (by simp_all) (by simp_all) (by simp_all) (by simp_all) ha)
      (fun k nk hn => records.othersNone k (by simp_all) (by simp_all) (by simp_all) (by simp_all) hn) ?_ ?_
    · have tokenSlot (i : Fin 7) (hi : i = src ∨ i = dst) :
          DirtyOK w c (commitTx c metas signers post) (b.key i) := by
        rcases hi with rfl | rfl
        · obtain ⟨a, found, owner, size, _, _, _, _, _, _, magic⟩ := tokens.srcCommit
          exact DirtyOK.sized (token_slot_present tokens.srcSize) found
            (tokens.srcSize ▸ by decide) (size ▸ by decide) (size ▸ by decide)
            (fun retired => ⟨owner.trans retired.1, size ▸ by decide, magic.trans retired.2.2⟩)
        · obtain ⟨a, found, owner, size, _, _, _, _, _, _, magic⟩ := tokens.dstCommit
          exact DirtyOK.sized (token_slot_present tokens.dstSize) found
            (tokens.dstSize ▸ by decide) (size ▸ by decide) (size ▸ by decide)
            (fun retired => ⟨owner.trans retired.1, size ▸ by decide, magic.trans retired.2.2⟩)
      rintro k (rfl | rfl | rfl | rfl)
      · obtain ⟨a, found, _, size, _⟩ := records.dexCommit
        exact DirtyOK.sized pre.dexPresent found (pre.dexSize ▸ by decide)
          (size.trans pre.dexSize ▸ by decide) (size.trans pre.dexSize ▸ by decide)
          (fun retired => (not_retired pre.dexMagic (by decide) retired).elim)
      · exact state
      · exact tokenSlot src (Or.inl rfl)
      · exact tokenSlot dst (Or.inr rfl)
    · intro d v hd hv typed vault buckets token mintKey owner delegate backing
      have dEq : b.acct 0 = d := TypedSimpleWire.acct_eq b (tracked.symm ▸ hd)
      obtain ⟨d', foundD, ownerD, sizeD, readD⟩ := records.dexCommit
      obtain ⟨_, foundD', _, _, bucketsD⟩ := records.conservationCommit (dEq.symm ▸ buckets)
      have eqD := Option.some.inj (foundD'.symm.trans foundD)
      have bucketsPost : Conserves (dexOf d') := eqD ▸ bucketsD
      change dexOf d' = du (dexOf (b.acct 0)) at readD
      obtain ⟨magicD, vaultD, mintD⟩ := fields (dexOf (b.acct 0))
      have typedD : IsDexAcct w.progId d' :=
        ⟨ownerD.trans (dEq ▸ typed.1), sizeD.trans (dEq ▸ typed.2.1),
          (congrArg Dex.magic readD).trans (magicD.trans (dEq ▸ typed.2.2))⟩
      have quote : (dexOf d').quoteMint = (dexOf d).quoteMint := by rw [readD, mintD, dEq]
      have vault' : (dexOf d').vaultPda = w.vaultKey := by rw [readD, vaultD, dEq, vault]
      refine ⟨d', ?_⟩
      cases move with
      | deposit auth credit =>
        have key : b.key 5 = w.vaultKey :=
          auth.vault.trans ((congrArg Dex.vaultPda pre.dexRead.symm).trans (dEq ▸ vault))
        have vEq : bExact.acct 5 = v := TypedSimpleWire.acct_eq bExact (key.symm ▸ hv)
        obtain ⟨v', foundV, ownerV, sizeV, mintV, walletV, stateV, delegateV, room, balance, _⟩ :=
          tokens.dstCommit
        refine ⟨v', tracked ▸ foundD, typedD, vault', bucketsPost, quote, key ▸ foundV,
          (isCollateralTokenFor_2022_iff v').mpr ⟨ownerV.trans tokens.dstOwner, sizeV, Or.inl stateV⟩,
          mintV.trans (tokens.dstMintPre.symm.trans
            ((congrArg ChainAcct.splMint vEq).trans (mintKey.trans quote.symm))),
          walletV.trans ((congrArg ChainAcct.splOwner vEq).trans owner), delegateV.trans ((congrArg
              ChainAcct.splDelegateOpt vEq).trans delegate), ?_⟩
        have vBalance : v'.splAmount.toNat = v.splAmount.toNat + amount.toNat := by
          rw [balance, u64_add_toNat_noWrap room, vEq]
        have dBalance : (dexOf d').vaultBalance.toNat ≤ (dexOf d).vaultBalance.toNat + amount.toNat := by
          rw [readD, credit, UInt64.toNat_add, dEq]
          exact Nat.mod_le _ _
        refine ⟨by omega, by omega, fun _ => by omega⟩
      | withdraw auth funded outflow debit =>
        have key : b.key _ = w.vaultKey :=
          auth.vault.trans ((congrArg Dex.vaultPda pre.dexRead.symm).trans (dEq ▸ vault))
        have vEq : bExact.acct _ = v := TypedSimpleWire.acct_eq bExact (key.symm ▸ hv)
        obtain ⟨v', foundV, ownerV, sizeV, mintV, walletV, stateV, delegateV, bound, balance, _⟩ :=
          tokens.srcCommit
        refine ⟨v', tracked ▸ foundD, typedD, vault', bucketsPost, quote, key ▸ foundV,
          (isCollateralTokenFor_2022_iff v').mpr ⟨ownerV.trans tokens.srcOwner, sizeV, Or.inl stateV⟩,
          mintV.trans (tokens.srcMintPre.symm.trans
            ((congrArg ChainAcct.splMint vEq).trans (mintKey.trans quote.symm))),
          walletV.trans ((congrArg ChainAcct.splOwner vEq).trans owner), delegateV ((congrArg
              ChainAcct.splDelegateOpt vEq).trans delegate), ?_⟩
        have vBalance : v'.splAmount.toNat = v.splAmount.toNat - amount.toNat := by
          rw [balance, u64_sub_toNat_noWrap bound, vEq]
        have dBalance : (dexOf d').vaultBalance.toNat = (dexOf d).vaultBalance.toNat - amount.toNat := by
          rw [readD, debit, u64_sub_toNat_noWrap funded, dEq]
        rw [dEq] at funded
        refine ⟨by omega, by omega, ?_⟩
        intro noOutflow
        simp only [outflow, Bool.true_eq_false] at noOutflow
  exact ⟨facts.1, facts.2.1⟩

/-- Seven executed vault handlers lift audited exact Token-2022 transfers to the chain invariant. -/
theorem vault {w : TypedWorld} {c : AccountDb} {o : LiveOp}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (covered : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
      .depositBuffer, .withdrawBuffer, .claimReward])
    (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
    (scope : Token2022TransferScope w o c metas signers ix)
    (run : o.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey (commitTx c metas signers post) w.dexKey ∧
      w.Frozen c (commitTx c metas signers post) := by
  cases o
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, or_self] at covered
  case depositCollateral =>
    obtain ⟨exactBundle, _, exactPost⟩ :=
      TypedToken2022Ops.handleDepositCollateral_token2022_exact bounds policy w.hProgNe2022 run
    have tokens := exactPost (scope.inputs exactBundle)
    obtain ⟨b, auth, _, _, source, pre, ⟨records, _⟩, ⟨a, lookup, legs⟩⟩ :=
      TypedVaultSpecs.handleDepositCollateral_complete bounds policy.toAgave w.hProgNe2022 run
    let update (p : PortfolioHeader) := {p with capital := p.capital + byteArrayReadU64 ix 1}
    apply transfer_tracked (o := .depositCollateral) inv (scope.tracked b) pre records tokens
      (.deposit auth (fun _ => rfl))
    obtain ⟨_, lookup', _, size, read⟩ := records.stateCommit
    cases lookup.symm.trans lookup'
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, portfolios⟩ := id inv
    refine DirtyOK.of_lookups pre.stPresent lookup (fun hm => (not_mkt (size.trans pre.stSize) (by decide) hm).elim)
      (fun _ link => ?_) (fun hm => (not_mkt pre.stSize (by decide) hm).elim)
      (fun hr => (not_retired pre.stMagic (by decide) hr).elim)
    have exactPre := portfolios (b.key 1) (b.acct 1) pre.stPresent
      ⟨pre.stOwner, pre.stSize, pre.stMagic⟩ ((congrArg PortfolioHeader.dex read).symm.trans link)
    unfold PflMmExact TypedChainComposition.legSum at exactPre ⊢
    rw [show pflOf a = update (pflOf (b.acct 1)) from read, exactPre]
    exact congrArg List.sum (List.map_congr_left fun j hj =>
      by rw [show legOf a j = legOf (b.acct 1) j from legs j (List.mem_range.mp hj)])
  case withdrawCollateral =>
    obtain ⟨exactBundle, _, exactPost⟩ :=
      TypedToken2022Ops.handleWithdrawCollateral_token2022_exact bounds policy w.hProgNe2022 run
    have tokens := exactPost (scope.inputs exactBundle)
    obtain ⟨b, auth, _, _, seed, funded, pre, ⟨records, _⟩, ⟨a, lookup, legs⟩, _⟩ :=
      TypedVaultSpecs.handleWithdrawCollateral_complete bounds policy.toAgave w.hProgNe2022 run
    let update (p : PortfolioHeader) := {p with capital := p.capital - byteArrayReadU64 ix 1}
    apply transfer_tracked (o := .withdrawCollateral) inv (scope.tracked b) pre records tokens
      (.withdraw auth funded rfl (fun _ => rfl))
    obtain ⟨_, lookup', _, size, read⟩ := records.stateCommit
    cases lookup.symm.trans lookup'
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, portfolios⟩ := id inv
    refine DirtyOK.of_lookups pre.stPresent lookup (fun hm => (not_mkt (size.trans pre.stSize) (by decide) hm).elim)
      (fun _ link => ?_) (fun hm => (not_mkt pre.stSize (by decide) hm).elim)
      (fun hr => (not_retired pre.stMagic (by decide) hr).elim)
    have exactPre := portfolios (b.key 1) (b.acct 1) pre.stPresent
      ⟨pre.stOwner, pre.stSize, pre.stMagic⟩ ((congrArg PortfolioHeader.dex read).symm.trans link)
    unfold PflMmExact TypedChainComposition.legSum at exactPre ⊢
    rw [show pflOf a = update (pflOf (b.acct 1)) from read, exactPre]
    exact congrArg List.sum (List.map_congr_left fun j hj =>
      by rw [show legOf a j = legOf (b.acct 1) j from legs j (List.mem_range.mp hj)])
  case depositInsurance =>
    obtain ⟨exactBundle, _, exactPost⟩ :=
      TypedToken2022Ops.handleDepositInsurance_token2022_exact bounds policy w.hProgNe2022 run
    have tokens := exactPost (scope.inputs exactBundle)
    obtain ⟨b, auth, _, _, _, source, pre, records, _⟩ :=
      TypedVaultSpecs.handleDepositInsurance_gen_noWrap bounds policy.toAgave w.hProgNe2022 run
    apply transfer_tracked (o := .depositInsurance) inv (scope.tracked b) pre records tokens
      (.deposit auth (fun _ => rfl))
    obtain ⟨a, lookup, owner, size, read⟩ := records.stateCommit
    have old : IsMktAcct w.progId (b.acct 1) := ⟨pre.stOwner, pre.stSize, pre.stMagic⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, markets, _⟩ := id inv
    refine DirtyOK.of_lookups pre.stPresent lookup (fun _ key => ?_)
      (fun hp => (not_pfl (size.trans pre.stSize) (by decide) hp).elim)
      (fun _ key => Or.inl ⟨⟨owner.trans pre.stOwner, size.trans pre.stSize, ?_⟩, ?_, ?_⟩)
      (fun hr => (not_retired pre.stMagic (by decide) hr).elim)
    · rw [show mktOf a = _ from read] at key ⊢
      exact markets _ _ pre.stPresent old key
    · rw [show mktOf a = _ from read]
      exact pre.stMagic
    · rw [show mktOf a = _ from read]
      exact key
    · rw [show mktOf a = _ from read]
      rfl
  case withdrawInsurance =>
    obtain ⟨exactBundle, _, exactPost⟩ :=
      TypedToken2022Ops.handleWithdrawInsurance_token2022_exact bounds policy w.hProgNe2022 run
    have tokens := exactPost (scope.inputs exactBundle)
    obtain ⟨b, auth, _, _, _, _, _, seed, funded, pre, records⟩ :=
      TypedVaultSpecs.handleWithdrawInsurance_gen bounds policy.toAgave w.hProgNe2022 run
    apply transfer_tracked (o := .withdrawInsurance) inv (scope.tracked b) pre records tokens
      (.withdraw auth funded rfl (fun _ => rfl))
    obtain ⟨a, lookup, owner, size, read⟩ := records.stateCommit
    have old : IsMktAcct w.progId (b.acct 1) := ⟨pre.stOwner, pre.stSize, pre.stMagic⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, markets, _⟩ := id inv
    refine DirtyOK.of_lookups pre.stPresent lookup (fun _ key => ?_)
      (fun hp => (not_pfl (size.trans pre.stSize) (by decide) hp).elim)
      (fun _ key => Or.inl ⟨⟨owner.trans pre.stOwner, size.trans pre.stSize, ?_⟩, ?_, ?_⟩)
      (fun hr => (not_retired pre.stMagic (by decide) hr).elim)
    · rw [show mktOf a = _ from read] at key ⊢
      exact markets _ _ pre.stPresent old key
    · rw [show mktOf a = _ from read]
      exact pre.stMagic
    · rw [show mktOf a = _ from read]
      exact key
    · rw [show mktOf a = _ from read]
      rfl
  case depositBuffer =>
    obtain ⟨exactBundle, _, exactPost⟩ :=
      TypedToken2022Ops.handleDepositBuffer_token2022_exact bounds policy w.hProgNe2022 run
    have tokens := exactPost (scope.inputs exactBundle)
    obtain ⟨b, auth, _, _, _, source, pre, records⟩ :=
      TypedVaultSpecs.handleDepositBuffer_gen bounds policy.toAgave w.hProgNe2022 run
    apply transfer_tracked (o := .depositBuffer) inv (scope.tracked b) pre records tokens
      (.deposit auth (fun _ => rfl))
    obtain ⟨a, lookup, owner, size, read⟩ := records.stateCommit
    have old : IsMktAcct w.progId (b.acct 1) := ⟨pre.stOwner, pre.stSize, pre.stMagic⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, markets, _⟩ := id inv
    refine DirtyOK.of_lookups pre.stPresent lookup (fun _ key => ?_)
      (fun hp => (not_pfl (size.trans pre.stSize) (by decide) hp).elim)
      (fun _ key => Or.inl ⟨⟨owner.trans pre.stOwner, size.trans pre.stSize, ?_⟩, ?_, ?_⟩)
      (fun hr => (not_retired pre.stMagic (by decide) hr).elim)
    · rw [show mktOf a = _ from read] at key ⊢
      exact markets _ _ pre.stPresent old key
    · rw [show mktOf a = _ from read]
      exact pre.stMagic
    · rw [show mktOf a = _ from read]
      exact key
    · rw [show mktOf a = _ from read]
      rfl
  case withdrawBuffer =>
    obtain ⟨exactBundle, _, exactPost⟩ :=
      TypedToken2022Ops.handleWithdrawBuffer_token2022_exact bounds policy w.hProgNe2022 run
    have tokens := exactPost (scope.inputs exactBundle)
    obtain ⟨b, auth, _, _, _, _, _, seed, funded, pre, records⟩ :=
      TypedVaultSpecs.handleWithdrawBuffer_gen bounds policy.toAgave w.hProgNe2022 run
    apply transfer_tracked (o := .withdrawBuffer) inv (scope.tracked b) pre records tokens
      (.withdraw auth funded rfl (fun _ => rfl))
    obtain ⟨a, lookup, owner, size, read⟩ := records.stateCommit
    have old : IsMktAcct w.progId (b.acct 1) := ⟨pre.stOwner, pre.stSize, pre.stMagic⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, markets, _⟩ := id inv
    refine DirtyOK.of_lookups pre.stPresent lookup (fun _ key => ?_)
      (fun hp => (not_pfl (size.trans pre.stSize) (by decide) hp).elim)
      (fun _ key => Or.inl ⟨⟨owner.trans pre.stOwner, size.trans pre.stSize, ?_⟩, ?_, ?_⟩)
      (fun hr => (not_retired pre.stMagic (by decide) hr).elim)
    · rw [show mktOf a = _ from read] at key ⊢
      exact markets _ _ pre.stPresent old key
    · rw [show mktOf a = _ from read]
      exact pre.stMagic
    · rw [show mktOf a = _ from read]
      exact key
    · rw [show mktOf a = _ from read]
      rfl
  case claimReward =>
    obtain ⟨exactBundle, _, exactPost⟩ :=
      TypedToken2022Ops.handleClaimReward_token2022_exact bounds policy w.hProgNe2022 run
    have tokens := exactPost (scope.inputs exactBundle)
    obtain ⟨b, auth, _, _, _, _, _, seed, funded, pre, ⟨records, _⟩⟩ :=
      TypedVaultSpecs.handleClaimReward_complete bounds policy.toAgave w.hProgNe2022 run
    apply transfer_tracked (o := .claimReward) inv (scope.tracked b) pre records tokens
      (.withdraw auth funded rfl (fun _ => rfl))
    obtain ⟨a, lookup, owner, size, read⟩ := records.stateCommit
    have old : IsMktAcct w.progId (b.acct 1) := ⟨pre.stOwner, pre.stSize, pre.stMagic⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, markets, _⟩ := id inv
    refine DirtyOK.of_lookups pre.stPresent lookup (fun _ key => ?_)
      (fun hp => (not_pfl (size.trans pre.stSize) (by decide) hp).elim)
      (fun _ key => Or.inl ⟨⟨owner.trans pre.stOwner, size.trans pre.stSize, ?_⟩, ?_, ?_⟩)
      (fun hr => (not_retired pre.stMagic (by decide) hr).elim)
    · rw [show mktOf a = _ from read] at key ⊢
      exact markets _ _ pre.stPresent old key
    · rw [show mktOf a = _ from read]
      exact pre.stMagic
    · rw [show mktOf a = _ from read]
      exact key
    · rw [show mktOf a = _ from read]
      rfl

end RecordLift

namespace DmpLift

open Percolator.Core.Kernels.Specs.InvMkt (KeepsInv)
open Percolator.Verify.TypedKernelInvPfl (DataAgrees)
open Percolator.Verify.TypedTradeWire1
open Percolator.Core.Kernels.Specs
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame

private theorem ctxFit (u : DMPCtx c metas signers ix progId) : Dex.size.toNat ≤ (u.b.acct 0).data.size ∧
    Market.size.toNat ≤ (u.b.acct 1).data.size ∧ PflOff.size.toNat ≤ (u.b.acct 2).data.size := by
  rw [dmp_acct_eq u.b u.hD, dmp_acct_eq u.b u.hM, dmp_acct_eq u.b u.hP, u.szD, u.szM, u.szP]
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
section EnvLemmas
variable {progId : Pubkey} {c c' : Chain} {k0 k1 k2 : Pubkey} {oD oM oP aD aM aP : ChainAcct}
  {s0 sPost : SvmState} {d m p : Ptr}
private theorem env_cases (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) {k : Pubkey} {a : ChainAcct}
    (hk : c.accts k = some a) : (k = k0 ∧ a = oD) ∨ (k = k1 ∧ a = oM) ∨ (k = k2 ∧ a = oP) ∨ (k ≠ k0 ∧ k ≠ k1 ∧ k ≠ k2)
    := by
  by_cases e0 : k = k0
  · exact Or.inl ⟨e0, Option.some.inj (hk.symm.trans (e0 ▸ E.hoD))⟩
  by_cases e1 : k = k1
  · exact Or.inr (Or.inl ⟨e1, Option.some.inj (hk.symm.trans (e1 ▸ E.hoM))⟩)
  by_cases e2 : k = k2
  · exact Or.inr (Or.inr (Or.inl ⟨e2, Option.some.inj (hk.symm.trans (e2 ▸ E.hoP))⟩))
  exact Or.inr (Or.inr (Or.inr ⟨e0, e1, e2⟩))
end EnvLemmas
/-! ### S2: conjunct lemmas -/
/-- The universal market/portfolio clauses of `TypedChainGlobalInvAt`, as a per-account predicate. -/
def UPred (w : TypedWorld) (_k : Pubkey) (a : ChainAcct) : Prop :=
  ((IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey) → MktGlobalInv (mktOf a)) ∧
  ((IsPflAcct w.progId a ∧ (pflOf a).dex = w.dexKey) → PflMmExact a)
theorem magic_ne_closed : MAGIC_DEX ≠ MAGIC_CLOSED ∧ MAGIC_MARKET ≠ MAGIC_CLOSED ∧ MAGIC_PORTFOLIO ≠ MAGIC_CLOSED := by
  decide
section Conj
variable (w : TypedWorld) {c c' : Chain} {k0 k1 k2 : Pubkey} {oD oM oP aD aM aP : ChainAcct}
  {s0 sPost : SvmState} {d m p : Ptr}
  (E : Env w.progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p)
theorem uPred_lam (k : Pubkey) (a : ChainAcct) (lam : UInt64) (h : UPred w k a) : UPred w k { a with lamports := lam }
    := h
theorem uPred_empty (k : Pubkey) (lam : UInt64) : UPred w k (emptyChainAcct k lam) :=
  ⟨fun ⟨h, _⟩ => absurd (show 0 = _ from h.2.1) (by decide), fun ⟨h, _⟩ => absurd (show 0 = _ from h.2.1) (by decide)⟩
theorem uPred_old (hInv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) : ∀ k a, c.accts k = some a →
    UPred w k a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := hInv
  exact fun k a hk => ⟨fun ⟨h1, h2⟩ => hMk k a hk h1 h2, fun ⟨h1, h2⟩ => hPf k a hk h1 h2⟩
include E
theorem caseA_pre (hInv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) (hA : k0 = w.dexKey) :
    MktGlobalInv (Market.read s0 m) ∧ DexBucketsConserved
    (Dex.read s0 d) ∧ GSum s0 p := by
  obtain ⟨dA, -, hdA, -, -, hBk, -, -, -, -, -, -, hMk, hPf⟩ := hInv
  obtain rfl : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
  exact ⟨E.oldM ▸ hMk k1 oM E.hoM E.preM (by rw [E.oldM, E.mdex, hA]), E.oldD ▸ hBk,
    dmp_gsum_of_pflMmExact E.oldP E.oldLeg (hPf k2 oP E.hoP E.preP (by rw [E.oldP, E.pdex, hA]))⟩
theorem dexKey_ne {dA : ChainAcct} (hdA : c.accts w.dexKey = some dA) (hDexA : IsDexAcct w.progId dA) : w.dexKey ≠ k1
    ∧ w.dexKey ≠ k2 :=
  ⟨fun h => sz_dm ((Option.some.inj ((h ▸ hdA).symm.trans E.hoM) ▸ hDexA).2.1.symm.trans E.preM.2.1),
    fun h => sz_dp ((Option.some.inj ((h ▸ hdA).symm.trans E.hoP) ▸ hDexA).2.1.symm.trans E.preP.2.1)⟩
theorem dexOut (hInv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) (hK : MktGlobalInv (Market.read s0
    m) → DexBucketsConserved (Dex.read s0 d) → KeepsInv
    (Dex.read s0 d) (Market.read s0 m) (Dex.read sPost d) (Market.read sPost m)) {dA : ChainAcct} (hdA : c.accts
    w.dexKey = some dA) (hDexA : IsDexAcct w.progId dA) (hcons : DexBucketsConserved (dexOf dA)) : ∃ dA', c'.accts
    w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧ (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧ (dexOf dA').vaultPda
    = (dexOf dA).vaultPda ∧ (dexOf dA').vaultBalance = (dexOf dA).vaultBalance ∧ DexBucketsConserved (dexOf dA') := by
  by_cases hA : k0 = w.dexKey
  · obtain ⟨hM0, hC0, -⟩ := caseA_pre w E hInv hA
    obtain rfl : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
    obtain ⟨-, -, hq, hv, hb, hc⟩ := hK hM0 hC0
    rw [← E.oldD, ← E.rdD] at hq hv hb
    exact ⟨aD, hA ▸ E.cD, E.postD, hq, hv, hb, E.rdD ▸ hc⟩
  · obtain ⟨h1, h2⟩ := dexKey_ne w E hdA hDexA
    exact ⟨dA, E.untouched _ _ (Ne.symm hA) h1 h2 hdA, hDexA, rfl, rfl, rfl, hcons⟩
theorem uPred_post (hA : k0 = w.dexKey → MktGlobalInv (Market.read sPost m) ∧ GSum sPost p) : UPred w k0 aD ∧ UPred w
    k1 aM ∧ UPred w k2 aP := by
  refine ⟨⟨fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) sz_dm, fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) sz_dp⟩,
    ⟨fun ⟨_, hd⟩ => E.rdM ▸ (hA (by rwa [(E.postM).2, E.oldM, E.mdex] at hd)).1,
      fun ⟨h, _⟩ => absurd (E.szM.symm.trans h.2.1) sz_mp⟩,
    ⟨fun ⟨h, _⟩ => absurd (E.szP.symm.trans h.2.1) (by decide), fun ⟨_, hd⟩ => ?_⟩⟩
  exact TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum E.rdP E.rdLeg
    (hA (by rwa [(E.postP).2, E.oldP, E.pdex] at hd)).2
theorem vault_kept {vA : ChainAcct} (hvA : c.accts w.vaultKey = some vA) (hvI : vA.isCollateralTokenFor
    splToken2022ProgId) : c'.accts
    w.vaultKey = some vA := by
  have distinct {k : Pubkey} {a : ChainAcct} {size : Nat} (old : c.accts k = some a)
      (length : a.data.size = size) (different : size ≠ 165) : w.vaultKey ≠ k := by
    intro hk
    rw [hk, old] at hvA
    exact different (length.symm.trans (congrArg (·.data.size) (Option.some.inj hvA) |>.trans
        ((isCollateralTokenFor_2022_iff vA).mp hvI).2.1))
  exact E.untouched _ _ (distinct E.hoD E.preD.2.1 (by decide)) (distinct E.hoM E.preM.2.1 (by decide))
    (distinct E.hoP E.preP.2.1 (portfolioLayout_totalSize ▸ by decide)) hvA
theorem frozen_out (hInv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) (hK : MktGlobalInv
    (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
    KeepsInv (Dex.read s0 d) (Market.read s0 m) (Dex.read sPost d) (Market.read sPost m)) : AuthFrozen w.progId
    w.dexKey c c' := by
  obtain ⟨dA0, -, hdA0, -, -, hBk, -⟩ := id hInv
  refine ⟨fun dA hdA hDex => ?_, fun k a hk hM hd => ?_, fun k a hk hR => ?_⟩
  · obtain ⟨dA', h1, h2, h3, h4, -, -⟩ :=
      dexOut w E hInv hK hdA hDex (Option.some.inj (hdA0.symm.trans hdA) ▸ hBk)
    exact ⟨dA', h1, h2, h3, h4⟩
  · rcases env_cases E hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e0, e1, e2⟩
    · exact absurd (E.preD.2.1.symm.trans hM.2.1) sz_dm
    · obtain ⟨hM0, hC0, -⟩ := caseA_pre w E hInv (by rwa [E.oldM, E.mdex] at hd)
      exact ⟨aM, E.cM, Or.inl ⟨E.postM.1, E.postM.2.trans hd, E.rdM ▸ E.oldM ▸ (hK hM0 hC0).2.1⟩⟩
    · exact absurd (hM.2.1.symm.trans E.preP.2.1) sz_mp
    · exact ⟨a, E.untouched k a e0 e1 e2 hk, Or.inl ⟨hM, hd, rfl⟩⟩
  · rcases env_cases E hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e0, e1, e2⟩
    · exact absurd (E.preD.2.2.symm.trans hR.2.2) magic_ne_closed.1
    · exact absurd (E.preM.2.2.symm.trans hR.2.2) magic_ne_closed.2.1
    · exact absurd (E.preP.2.2.symm.trans hR.2.2) magic_ne_closed.2.2
    · exact ⟨a, E.untouched k a e0 e1 e2 hk, hR⟩
end Conj
theorem dmp_stepFacts (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hCpi : VerifyCpiHandler) (hInv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) (u : DMPCtx c metas
        signers ix w.progId) {sPost : SvmState} (hCert :
    TxCert (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr
    2)) : (TypedToken2022GlobalInvAt w.progId w.vaultKey (commitTx c metas signers sPost) w.dexKey ∧
      w.Frozen c (commitTx c metas signers sPost)) := by
  obtain ⟨hFoot, hId, hK, hG⟩ := hCert
  have hFrame : MemStackOr (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (u.b.inDirtyDataSlots [0, 1, 2]) := MemStackOr.weaken (fun _ h => dmp_foot_dirty u h) hFoot
  have hs0 := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  let post := commitTx c metas signers sPost
  -- The certificate supplies post-state memory independently of a handler run.
  let wire : ChainWireEnv c w.progId (fun _ _ => .ok () sPost) metas signers ix 3 post :=
    ⟨u.b, sPost, rfl, rfl⟩
  have effect : CommitEffect wire [0, 1, 2] :=
    ⟨fun x clean => (hFrame x clean).trans (congrFun hs0 x)⟩
  let aD := post.acctOrEmpty (u.b.key 0)
  let aM := post.acctOrEmpty (u.b.key 1)
  let aP := post.acctOrEmpty (u.b.key 2)
  have hDx := commit_mem_to_acct wire effect (u.hnd 0) (Or.inl u.wD)
  have hMx := commit_mem_to_acct wire effect (u.hnd 1) (Or.inl u.wM)
  have eD := dmp_acct_eq u.b u.hD
  have eM := dmp_acct_eq u.b u.hM
  have eP := dmp_acct_eq u.b u.hP
  obtain ⟨fD, fM, fP⟩ := ctxFit u
  have rP' := (TxCommitFrame.readback_of_header ⟨u.hnd 2, u.wP⟩
    (u.b.hdr_unchanged_of_inDirtyDataSlots effect.frame (u.hnd 2))).1
  obtain ⟨rP, rL⟩ := rP'.readArray portfolioLayout (by rwa [portfolioLayout_totalSize])
  have hag : DataAgrees (serializeTxWithCpi c metas signers ix w.progId hCpi) (u.b.dataPtr 2) u.oP :=
    fun off h => (u.agP off h).trans (congrFun hs0 _).symm
  have hd := u.rdD.trans (dmp_dex_mem hs0 _).symm
  have hm := u.rdM.trans (dmp_mkt_mem hs0 _).symm
  have hp := TypedKernelInvPfl.chain_hdr_eq_read u.pf.vp hag
  have hmd := (congrArg Market.dex (dmp_mkt_mem hs0 _)).trans u.mktDex
  have hpd := (congrArg PortfolioHeader.dex (dmp_hdr_mem hs0 _)).trans u.pflDex
  have hUnt : ∀ k a, k ≠ u.b.key 0 → k ≠ u.b.key 1 → k ≠ u.b.key 2 → c.accts k = some a →
      (commitTx c metas signers sPost).accts k = some a := by
    intro k a h0 h1 h2 hk
    have clean : CleanKey u.b [0, 1, 2] k := CleanKey.of_key_ne fun i mem eq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h
      · exact h0 (eq.symm.trans (congrArg u.b.key (Fin.ext h)))
      · exact h1 (eq.symm.trans (congrArg u.b.key (Fin.ext h)))
      · exact h2 (eq.symm.trans (congrArg u.b.key (Fin.ext h)))
    have same : post.accts k = c.accts k := by svm_commit_wire with wire
    exact same.trans hk
  have E : Env w.progId c post (u.b.key 0) (u.b.key 1) (u.b.key 2) u.oD u.oM u.oP aD aM aP
      (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) :=
    ⟨u.hD, u.hM, u.hP, ⟨u.ownD, u.szD, u.magD⟩, ⟨u.ownM, u.szM, u.magM⟩,
      ⟨u.ownP, portfolioLayout_totalSize ▸ u.szP, u.magP⟩,
      commit_lookup wire (u.hnd 0) u.wD, commit_lookup wire (u.hnd 1) u.wM, rP'.lookup,
      hDx.owner_eq.trans (eD ▸ u.ownD), hMx.owner_eq.trans (eM ▸ u.ownM), rP'.owner_eq.trans (eP ▸ u.ownP),
      hDx.data_size_eq.trans (eD ▸ u.szD), hMx.data_size_eq.trans (eM ▸ u.szM), rP'.data_size_eq.trans (eP ▸ u.szP),
      hDx.struct (svm_codec Dex) fD, hMx.struct (svm_codec Market) fM, rP, hd, hm, hp, hmd, hpd,
      fun _ hj => TypedKernelInvPfl.chain_leg_eq_read u.pf.vp hag hj, rL, hId, u.kDM, u.kDP, u.kMP, hUnt⟩
  obtain ⟨pD, pM, pP⟩ := uPred_post w E fun hA =>
    let ⟨hM0, hC0, hG0⟩ := caseA_pre w E hInv hA
    ⟨(hK hM0 hC0).1, hG hG0⟩
  have hU : ∀ k a', (commitTx c metas signers sPost).accts k = some a' → UPred w k a' := by
    have hMemU : MemStackOr u.b.sPre sPost (u.b.inDirtySlots [0, 1, 2]) :=
      fun x hx => hFrame x (fun h => hx (h.imp_right u.b.inDirtyDataSlots_sub_inDirtySlots))
    refine TypedTradeWire3.commitTx_preserves_pred_of_dirtySlots u.b (UPred w) (uPred_lam w) (uPred_empty w)
      (uPred_old w hInv) hMemU ?_
    intro ⟨k, hk⟩ _ _ a hc
    rcases k with _ | _ | _ | k
    · exact Option.some.inj (E.cD.symm.trans hc) ▸ pD
    · exact Option.some.inj (E.cM.symm.trans hc) ▸ pM
    · exact Option.some.inj (E.cP.symm.trans hc) ▸ pP
    · omega
  obtain ⟨dA, vA, hdA, hDexA, hVk, hBk, hvA, hvI, hvM, hvO, hvDel, hvBal, -, -⟩ := id hInv
  obtain ⟨dA', hc1, hIs, hq, hv, hb, hcons'⟩ := dexOut w E hInv hK hdA hDexA hBk
  have hvA' := vault_kept w E hvA hvI
  exact ⟨⟨dA', vA, hc1, hIs, hv.trans hVk, hcons', hvA', hvI, hvM.trans hq.symm, hvO, hvDel, hb ▸ hvBal,
    fun k a hk h1 h2 => (hU k a hk).1 ⟨h1, h2⟩, fun k a hk h1 h2 => (hU k a hk).2 ⟨h1, h2⟩⟩,
    frozen_out w E hInv hK⟩

/-- The three-slot handlers reuse their existing executed Core certificates. -/
theorem core {w : TypedWorld} {c : AccountDb} {o : LiveOp}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (covered : o ∈ [.refreshLeg, .clearDeadLeg, .claimResolved])
    (bounds : AgaveTxBounds c metas signers ix)
    (run : o.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey (commitTx c metas signers post) w.dexKey ∧
      w.Frozen c (commitTx c metas signers post) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at covered
  rcases covered with rfl | rfl | rfl
  · obtain ⟨u, cert⟩ := handleRefreshLeg_cert w bounds run
    exact dmp_stepFacts w hCpi inv u cert
  · obtain ⟨u, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
    exact dmp_stepFacts w hCpi inv u cert
  · obtain ⟨u, cert⟩ := handleClaimResolved_cert w bounds run
    exact dmp_stepFacts w hCpi inv u cert

end DmpLift

namespace RecordLift

open LeanSVM.Input LeanSVM.Math LeanSVM.CPI
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.AgaveAuto LeanSVM.Verify.SymExec
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedKernelInvPfl (portfolioReads)
open Percolator.Verify.TypedVaultWire (DirtyOK)

private theorem pflPres_of_reads {p : Ptr} {s s' : SvmState}
    (hHdr : PortfolioHeader.read s' p = PortfolioHeader.read s p)
    (hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    PflPres s s' p :=
  ⟨congrArg PortfolioHeader.magic hHdr, congrArg PortfolioHeader.dex hHdr, fun h => by
    simpa only [PflExact, hHdr, activeLockedSum_eq_of_unchanged hLegs] using h⟩

private theorem pflExact_of_readBytes {s : SvmState} {p : Ptr} {a : ChainAcct}
    (hHdr : PortfolioHeader.readBytes a.data = PortfolioHeader.read s p)
    (hSlots : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    PflExact s p ↔ PflMmExact a := by
  unfold PflExact PflMmExact pflOf
  rw [← hHdr]
  exact Eq.to_iff (congrArg (_ = List.sum ·) (List.map_congr_left fun j hj =>
    congrArg (fun L : Leg => if L.active = 0 then 0 else L.lockedMm.toNat) (hSlots j (List.mem_range.mp hj)).symm))
private theorem commitStructRelation {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {i : Fin n} {s : SvmState} (codec : TypedStructCodec α) (P : α → α → Prop) (hw : TxCommitFrame.WritableSlot b i)
    (fit : codec.size.toNat ≤ (b.acct i).data.size) (header : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (rel : P (codec.read b.sPre (b.dataPtr i.val)) (codec.read s (b.dataPtr i.val))) :
    ∃ a, (commitTx c metas signers s).accts (b.key i) = some a ∧ a.owner = (b.acct i).owner ∧
      a.data.size = (b.acct i).data.size ∧ P (codec.readBytes (b.acct i).data) (codec.readBytes a.data) := by
  have after := (TxCommitFrame.readback_of_header hw header).1
  refine ⟨_, after.lookup, after.owner_eq, after.data_size_eq, ?_⟩
  rwa [← TxBuilderAuto.readStruct b hw.1 codec fit, after.readStruct codec fit]
private theorem dirtyOK_portfolio {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {k : Nat} {b : TxSlotBundle c metas signers ix w.progId k} {sPost : SvmState} {i : Fin k}
    (o : Owned b i PflOff.size MAGIC_PORTFOLIO) (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
    (hPres : PflPres b.sPre sPost (b.dataPtr i.val))
    (exact : (pflOf (b.acct i)).dex = w.dexKey → PflMmExact (b.acct i)) :
    DirtyOK w c (commitTx c metas signers sPost) (b.key i) := by
  have hFit : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size := Nat.le_of_eq o.is.2.1.symm
  obtain ⟨hPre, hLegs, _⟩ := portfolioLayout.readBytes_pre b o.nd hFit
  have hr := (TxCommitFrame.readback_of_header ⟨o.nd, o.wr⟩ hHdr).1
  obtain ⟨hPost, hLegs'⟩ := hr.readArray portfolioLayout hFit
  change PortfolioHeader.readBytes _ = PortfolioHeader.read b.sPre (b.dataPtr i.val) at hPre
  change PortfolioHeader.readBytes _ = PortfolioHeader.read sPost (b.dataPtr i.val) at hPost
  have link := (congrArg PortfolioHeader.dex hPost).trans (hPres.2.1.trans (congrArg _ hPre).symm)
  exact .of_lookups o.old hr.lookup (fun hm => absurd (hm.2.1.symm.trans (hr.data_size_eq.trans o.is.2.1)) (by decide))
    (fun _ hd => (pflExact_of_readBytes hPost hLegs').mp
      (hPres.2.2 ((pflExact_of_readBytes hPre hLegs).mpr (exact (link.symm.trans hd)))))
    (fun hm => absurd (hm.2.1.symm.trans o.is.2.1) (by decide))
    (fun hr => absurd (hr.2.2.symm.trans o.is.2.2) (by decide))

/-- Shared `commitTx` StepFacts lifter for BOTH Op 11 (`handleTrade`) and Op 23 (`handleTradeWithMatcher`):
the program-owned slots are written through their data only, the `cpi` slots are foreign-owned. -/
private theorem commitTx_tradeOps_stepFacts {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {k : Nat}
    (b : TxSlotBundle c metas signers ix w.progId k) {sPost : SvmState}
    {iDex iPfl1 iPfl2 : Fin k}
    {mktSlots : List (Fin k)} {cpi dirty : List Nat}
    (dex : Owned b iDex Dex.size MAGIC_DEX) (pfl1 : Owned b iPfl1 PflOff.size MAGIC_PORTFOLIO)
    (pfl2 : Owned b iPfl2 PflOff.size MAGIC_PORTFOLIO)
    (hDPres : DexPres (Dex.read b.sPre (b.dataPtr iDex.val)) (Dex.read sPost (b.dataPtr iDex.val)))
    (hP1Pres : PflPres b.sPre sPost (b.dataPtr iPfl1.val))
    (hP2Pres : PflPres b.sPre sPost (b.dataPtr iPfl2.val))
    (hMktSpec : ∀ im ∈ mktSlots, Owned b im Market.size MAGIC_MARKET ∧
      MktPres (Market.read b.sPre (b.dataPtr im.val)) (Market.read sPost (b.dataPtr im.val)))
    (hMem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x))
    (hData : ∀ i : Fin k, i.val ∈ dirty → i = iDex ∨ i = iPfl1 ∨ i = iPfl2 ∨ i ∈ mktSlots)
    (hCpi : ∀ i : Fin k, i.val ∈ cpi → b.key i ≠ w.vaultKey ∧
      (∃ oa : ChainAcct, c.accts (b.key i) = some oa ∧ oa.owner ≠ w.progId) ∧
      ∀ a', (commitTx c metas signers sPost).accts (b.key i) = some a' →
        a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET)
    (hInv : Inv w c) :
    Facts w (.live .trade) c (commitTx c metas signers sPost) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := id hInv
  have hAll : MemStackOr b.sPre sPost (b.inDirtySlots (cpi ++ dirty)) := hMem.weaken fun _ hx =>
    hx.elim (fun ⟨i, hi, at_⟩ => ⟨i, List.mem_append_left _ hi, at_⟩) fun data =>
      (b.inDirtyDataSlots_sub_inDirtySlots data).elim fun i at_ => ⟨i, List.mem_append_right _ at_.1, at_.2⟩
  have kinds (i : Fin k) (hi : i.val ∈ cpi ++ dirty) := (List.mem_append.mp hi).imp (hCpi i) (hData i)
  have hHdr {i : Fin k} {size : UInt64} {magic : UInt32} (o : Owned b i size magic) :
      AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88 :=
    hdr_unchanged_of_memStackOr_dirtyDataSlots b hMem o.nd fun hi => (hCpi i hi).2.1.elim fun oa foreign =>
      foreign.2 ((congrArg ChainAcct.owner (Option.some.inj (foreign.1.symm.trans o.old))).trans o.is.1)
  let Dirty (key : Pubkey) := ∃ i : Fin k, i.val ∈ cpi ++ dirty ∧ b.nonDup i = true ∧ b.key i = key
  have hClean {key : Pubkey} {old : ChainAcct} (hOld : c.accts key = some old)
      (hKey : ¬ Dirty key) : (commitTx c metas signers sPost).accts key = some old :=
    (b.commitTx_untouched_of_memStackOr rfl hAll (fun i nd eq mem => hKey ⟨i, mem, nd, eq⟩)
      (notNew_of_present hOld)).trans hOld
  obtain ⟨d', hd', hDOwn, hDSz, hDex⟩ := commitStructRelation (svm_codec Dex) DexPres ⟨dex.nd, dex.wr⟩
    (Nat.le_of_eq dex.is.2.1.symm) (hHdr dex) hDPres
  change DexPres (dexOf (b.acct iDex)) (dexOf d') at hDex
  have hIsDex' : IsDexAcct w.progId d' :=
    ⟨hDOwn.trans dex.is.1, hDSz.trans dex.is.2.1, hDex.1.trans dex.is.2.2⟩
  have hClash {α : Type} (f : ChainAcct → α) {db : AccountDb} {key : Pubkey} {a a' : ChainAcct} {x y : α}
      (ha : db.accts key = some a') (hb : db.accts key = some a) (h1 : f a' = x) (h2 : f a = y)
      (hxy : x ≠ y) : False := hxy (h1.symm.trans (Option.some.inj (ha.symm.trans hb) ▸ h2))
  refine stepFacts_core hInv Dirty (fun key a hk ha => ⟨a, hClean ha hk, rfl, rfl⟩) ?_ ?_ ?_
  · intro key hk hOld a hPost
    exact commitTx_preserves_pred_of_dirtySlots b
      (fun key a => c.accts key = none → ¬ Dirty key → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ old missing _ => nomatch old.symm.trans missing) hAll
      (fun i hi nd _ _ _ h => False.elim (h ⟨i, hi, nd, rfl⟩)) key a hPost hOld hk
  · rintro key ⟨i, hi, nd, rfl⟩
    rcases kinds i hi with ⟨_, ⟨old, hOld, hNe⟩, hRet⟩ | rfl | rfl | rfl | hm
    · refine ⟨fun a ha hm _ => (hRet a ha).elim (fun _ => absurd hm.2.1 (by omega : a.data.size ≠ 464))
          fun hM => absurd (hM.symm.trans hm.2.2) (by decide),
        fun a ha hp _ => (hRet a ha).elim (fun _ => absurd hp.2.1 (by omega : a.data.size ≠ 976))
          fun hM => absurd (hM.symm.trans hp.2.2) (by decide),
        fun _ ha hm _ => hClash (·.owner) ha hOld hm.1 rfl (Ne.symm hNe) |>.elim,
        fun _ ha hr => hClash (·.owner) ha hOld hr.1 rfl (Ne.symm hNe) |>.elim⟩
    · exact DirtyOK.sized dex.old hd' (dex.is.2.1 ▸ by decide) (hIsDex'.2.1 ▸ by decide) (hIsDex'.2.1 ▸ by decide)
        (fun hr => absurd (hr.2.2.symm.trans dex.is.2.2) (by decide))
    · exact dirtyOK_portfolio pfl1 (hHdr pfl1) hP1Pres (hPf _ _ pfl1.old pfl1.is)
    · exact dirtyOK_portfolio pfl2 (hHdr pfl2) hP2Pres (hPf _ _ pfl2.old pfl2.is)
    · obtain ⟨o, hPres⟩ := hMktSpec i hm
      obtain ⟨post, hPost, hOwner, hSize, hPres'⟩ := commitStructRelation (svm_codec Market) MktPres ⟨o.nd, o.wr⟩
        (Nat.le_of_eq o.is.2.1.symm) (hHdr o) hPres
      exact TypedVaultWire.dirtyOK_market o.old hPost hOwner hSize o.is
        ⟨hPres'.2.1, hPres'.2.2.2.2.2.2.1, hPres'.1, hPres'.2.2.2.2.2.2.2⟩ (hMk _ _ o.old o.is)
  · intro d v hd hv hIsD0 hVk hBk hIsV hMint hOwn hDel hBack
    have hVault : ¬ Dirty w.vaultKey := by
      rintro ⟨i, hi, nd, hk⟩
      have hv' : c.accts (b.key i) = some v := hk ▸ hv
      rcases kinds i hi with ⟨hNeV, _, _⟩ | rfl | rfl | rfl | hm
      · exact hNeV hk
      · exact hClash (·.data.size) dex.old hv' dex.is.2.1 ((isCollateralTokenFor_2022_iff v).mp hIsV).2.1 (by decide)
      · exact hClash (·.data.size) pfl1.old hv' pfl1.is.2.1 ((isCollateralTokenFor_2022_iff v).mp hIsV).2.1 (by decide)
      · exact hClash (·.data.size) pfl2.old hv' pfl2.is.2.1 ((isCollateralTokenFor_2022_iff v).mp hIsV).2.1 (by decide)
      · exact hClash (·.data.size) (hMktSpec i hm).1.old hv' (hMktSpec i hm).1.is.2.1
          ((isCollateralTokenFor_2022_iff v).mp hIsV).2.1 (by decide)
    have hv' := hClean hv hVault
    by_cases hk : b.key iDex = w.dexKey
    · obtain rfl := Option.some.inj (dex.old.symm.trans (hk.symm ▸ hd))
      exact ⟨d', v, hk ▸ hd', hIsDex', hDex.2.2.1.trans hVk, hDex.2.2.2.2 hBk, hDex.2.1, hv', hIsV,
        hMint.trans hDex.2.1.symm, hOwn, hDel, hDex.2.2.2.1.symm ▸ hBack,
        Nat.le_of_eq (congrArg (_ + UInt64.toNat ·) hDex.2.2.2.1), fun _ => Nat.le_refl _⟩
    · have hd' : (commitTx c metas signers sPost).accts w.dexKey = some d := by
        apply hClean hd
        rintro ⟨i, hi, nd, he⟩
        have hd'' : c.accts (b.key i) = some d := he ▸ hd
        rcases kinds i hi with ⟨_, ⟨a, ha, hNe⟩, _⟩ | rfl | rfl | rfl | hm
        · exact hClash (·.owner) ha hd'' rfl hIsD0.1 hNe
        · exact hk he
        · exact hClash (·.data.size) pfl1.old hd'' pfl1.is.2.1 hIsD0.2.1 (by decide)
        · exact hClash (·.data.size) pfl2.old hd'' pfl2.is.2.1 hIsD0.2.1 (by decide)
        · exact hClash (·.data.size) (hMktSpec i hm).1.old hd'' (hMktSpec i hm).1.is.2.1 hIsD0.2.1 (by decide)
      exact ⟨d, v, hd', hIsD0, hVk, hBk, rfl, hv', hIsV, hMint, hOwn, hDel, hBack,
        Nat.le_refl _, fun _ => Nat.le_refl _⟩
private theorem ownedValid {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {i : Fin n} {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) : SpanValid (b.dataPtr i.val) sz :=
  FrameAuto.slot_spanValid (FrameAuto.slot_data_span o.nd (Nat.le_add_right_of_le o.fits)) o.nd

@[local svm_symexec_rule]
private theorem step_kernelClock {α : Type} {k : UInt64 → SolanaM α} {r : α} {s s' : SvmState}
    (room : StackRoom s 41) (h : (Percolator.Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have run := (kernelClock_iff ..).mp clock
  exact ⟨mid, SvmMetaPres.getClockSlot.cpiHandler run, SvmMetaPres.getClockSlot.callerProgramId run,
    ⟨mem, stack.2, slotEq⟩, stack, rest⟩

private theorem op23_setup {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
    {f : Ptr → Ptr → Ptr → SolanaM α} (hSp : s.stackSp = STACK_MEM_HI)
    (h : (do
      let curSlot ← Core.Kernels.getClockSlot
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2
      storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← PortfolioHeader.get_capital lp)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 seq
      storeU64 ctxBuf 0 a0
      storeU64 ctxBuf 8 a1
      storeU64 ctxBuf 16 a2
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k8.toUInt64
      storeU64 ctxBuf 48 curSlot
      f mktArr reqBuf ctxBuf) s = .ok r t) :
    ∃ mktArr reqBuf ctxBuf u, f mktArr reqBuf ctxBuf u = .ok r t ∧
      u.stackSp = ctxBuf ∧ u.cpiHandler = s.cpiHandler ∧
      STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
      reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
      TypedTradeWire3.MemBelowBoundOr STACK_MEM_HI.toNat s u (fun _ => False) ∧ u.readU8 (reqBuf + 0) = 2 ∧
      u.readU64 (ctxBuf + 8) = a1 ∧ u.readU64 (ctxBuf + 24) = mktArr ∧ u.readU64 (ctxBuf + 32) = reqBuf ∧
      u.readU64 (ctxBuf + 40) = k8.toUInt64 := by
  have hRoom : StackRoom s 576 := by
    rw [StackRoom, hSp]
    decide
  svm_symexec h
  have hsp : s₁₆.stackSp = ctxBuf ∧ s₁₆.cpiHandler = s₁.cpiHandler := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨mktArr, reqBuf, ctxBuf, s₁₆, h, hsp.1, hsp.2.trans hgetClockSlot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · rw [← hSp]
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals try svm_frame_close
  all_goals
    have e2 : s₂.stackSp.toNat = mktArr.toNat := congrArg (fun t => t.stackSp.toNat) hs₂
    have e3 : s₃.stackSp.toNat = reqBuf.toNat := congrArg (fun t => t.stackSp.toNat) hs₃
    have h1 := hSp ▸ hF₁.spLe
    have h2 := hstack.1
    rw [hsp.1, hSp] at h2
    omega
/-- Op 23 post-CPI header check and fresh context/args setup before `settleMatcherOffersLoop`. -/
theorem op23_tail {α : Type} {s t : SvmState} {r : α} {mc seq a0 mktArr k a3 a4 b0 ctxBuf : Ptr}
    {f : Ptr → SolanaM α} (hRoom : StackRoom s 80) (hCtx : s.stackSp.toNat + 256 = ctxBuf.toNat)
    (hHi : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (h : (do
      validateMatcherHeader mc seq
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 a0
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 k
      storeU64 freshCtx 24 a3
      storeU64 freshCtx 32 a4
      let argsBuf ← stackAlloc 40
      storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 b0
      storeU64 ctxBuf 8 mktArr
      storeU64 ctxBuf 16 mc
      storeU64 ctxBuf 24 k
      storeU64 ctxBuf 32 argsBuf
      f argsBuf) s = .ok r t) :
    (MatcherRetHeader.read s mc).magic = MAGIC_MRET ∧ (MatcherRetHeader.read s mc).status = 0 ∧
    (MatcherRetHeader.read s mc).seq = seq ∧
    ∃ argsBuf u, f argsBuf u = .ok r t ∧ u.stackSp.toNat = argsBuf.toNat ∧ argsBuf.toNat + 336 = ctxBuf.toNat ∧
      TypedTradeWire3.MemBelowBoundOr (ctxBuf.toNat + 40) s u (fun _ => False) ∧ u.readU64 (ctxBuf + 8) = mktArr ∧
      u.readU64 (ctxBuf + 24) = k ∧ u.readU64 (ctxBuf + 32) = argsBuf := by
  svm_symexec h using [validateMatcherHeader]
  have hSp : s₁₃.stackSp = argsBuf ∧ s₆.stackSp.toNat = freshCtx.toNat := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨hreq.1.1, hreq.1.2, hreq.2, argsBuf, s₁₃, h, by rw [hSp.1], by omega, ?_, ?_, ?_, ?_⟩
  · change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals svm_frame_close
theorem handleTradeWithMatcher_core_spec
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (notToken2022 : (metas[4]?).map TxAccMeta.key ≠ some splToken2022ProgId)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (k reqSeq : UInt64) (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState)
      (_hM7 : 7 ≤ metas.length),
      1 ≤ k ∧ k ≤ MAX_LEGS ∧
      (∀ w : TypedWorld, w.progId = progId → Inv w c → Facts w (.live .trade) c (commitTx c metas signers sPost)) ∧
      ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          extra ((fullBundle hB progId).slotPtr 3) request (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).status = 0 ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).seq = reqSeq ∧
      MatcherSettlementIm ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
        ((fullBundle hB progId).dataPtr 3) args 0 settlePre sPost ∧
      AccountFrame c (commitTx c metas signers sPost) (fun key =>
        key = (fullBundle hB progId).key ⟨1, by omega⟩ ∨
        key = (fullBundle hB progId).key ⟨3, by omega⟩ ∨
        ∃ a, c.accts key = some a ∧ ¬ IsPflAcct progId a) := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix progId hCpi) ACC_MEM_LO
      (fullBundle hB progId).specs (UInt64.ofNat ix.size) := (fullBundle hB progId).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB progId).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  generalize (serializeTxWithCpi c metas signers ix progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB progId
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB progId i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  have hProg4Ne : b.key programSlot ≠ progId := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
    u64_arith
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  dsimp only [contextSlot] at h5Ge h5NW hMcSz
  have hMcOwnEq : mcAcct.owner = b.key programSlot := by
    rw [← show b.acct contextSlot = mcAcct from AgaveAuto.acctOrEmpty_eq_of_lookup hMcSome, ← hI5.2.2.1,
      ← b.lift_read_keyPtr hNd4]
    exact hkey_4
  rw [hSpLen] at hRun
  -- Clock, request buffers, offer preparation and the matcher call.
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCpiWit, hCpiSp', hAfterMem, hAfterStack, hNotSpl⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) reqBuf
          (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
          .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CpiInvokeAuto.CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) ∧
      b.key programSlot ≠ splTokenProgId := by
    rcases TypedTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      refine ⟨sAfter, hJp, Or.inl ⟨_, hBr⟩, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB progId (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (by
          rintro (hStk | ⟨j, hjM, _, _⟩)
          · omega
          · cases hjM)) (by assumption)
      exact matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega)
        (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
      exact matcherCall_spec programSlot contextSlot contextSlot contextSlot (Or.inl rfl) hNd4 hNd5 hPol
        (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
        hPrepMem hBr
  -- Tail: header validation, fresh context/args setup, settlement loop, frame lifting to `sPre`.
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, hStat, hSeq, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack, hSettleC1, hSettleC3,
    hSettleC4⟩ := op23_tail ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5]) :=
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans
      (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
  have h5DP : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  obtain ⟨hDOut, hP1Out, hP3Out, hMktsOut, hLoopMem, _, hImTrace⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64) (s := settlePre)
      (Nat.zero_le _) hk8Nat hMLen
      (by omega) (by omega) hMktHi
      (show (8 - 0) * 3368 ≤ _ by omega) (by omega)
      hSettleC1 hSettleC3 hSettleC4
      dex taker lp
      (fun j hj =>
        have ⟨_, _, market⟩ := hPrepMkts j (Nat.zero_le _) hj
        market) (fun j _ => hSettleMktArr j)
      hTail
  have hLoopStack := TypedTradeWire3.MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  have hMcEnd (x : Ptr) (hx : inSpanNat (b.dataPtr 5) (16 + k8.toUInt64.toNat * 16) x) :
      sPost.mem x = afterCpi.mem x :=
    (cleanSlotData _ (hLoopStack.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) hNd5
      (by simp +arith [contextSlot]) hMcSz hx).trans
        (hSettleStack x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans (by omega) hx.1)) id))
  have same {j : Fin metas.length} {size : UInt64} {magic : UInt32} (o : Owned b j size magic) (hne : j.val ≠ 5) :
      AccMemUnchanged b.sPre settlePre (b.dataPtr j.val) size :=
    fun _ hx => (cleanSlotData _ hSettleMemPre o.nd (by simpa using hne) o.fits hx).symm
  have hDPreEq := Dex.read_eq_of_mem_agree (ownedValid dex) (same dex (show 0 ≠ 5 by decide))
  have hPflPre {j : Fin metas.length} (o : Owned b j PflOff.size MAGIC_PORTFOLIO) (hne : j.val ≠ 5) :
      PflPres b.sPre settlePre (b.dataPtr j.val) :=
    let ⟨hHdr, hLegs⟩ := portfolioReads (ownedValid o) (same o hne)
    pflPres_of_reads hHdr hLegs
  have hSlot5Magic : ∀ a', (commitTx c metas signers sPost).accts (b.key contextSlot) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
    refine fun a' hCommit5 => (Nat.lt_or_ge _ 4).imp id fun hGe4 => ?_
    have byte (off : Nat) (lt : off < 4) := commitTx_slot_readU8 c metas signers sPost (j := 5) (by omega) rfl
      (b.hNonDup contextSlot hNd5) (hI5.2.2.2.2.2.2.1.mp hrequireWritable_3) hCommit5 off (by omega)
    have four : (4 : UInt64).toNat = 4 := rfl
    have valid : SpanValid (b.dataPtr 5) 4 := ⟨by omega, by omega⟩
    refine (rb_u32_of_mem (s := afterCpi) (off := 0) (sz := 4) (fun off lt => ?_) valid (by decide)).trans hMag
    have at_ := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 5) (k := off) (by omega)
    exact (byte off lt).trans (hMcEnd (b.dataPtr 5 + UInt64.ofNat off) ⟨by omega, by omega⟩)
  refine ⟨k8.toUInt64, _, reqBuf, ctxBuf, sPrepCpi, afterCpi, settlePre, by omega,
    hreq_1.1, hreq_1.2, ?_, hCpiWit, hMag, hStat, hSeq, hImTrace, ?_⟩
  case refine_2 =>
    have nonPfl {j : Fin metas.length} {sz : UInt64} {magic : UInt32}
        (o : Owned b j sz magic) (ne : sz.toNat ≠ portfolioLayout.totalSize.toNat) :
        ∃ a, c.accts (b.key j) = some a ∧ ¬ IsPflAcct progId a :=
      ⟨b.acct j, o.old, fun live => ne (o.is.2.1.symm.trans live.2.1)⟩
    apply accountFrame_of_avoid hB rfl (hSettleMemPre.trans_union hLoopStack)
    apply SlotsAvoid.union
    · apply SlotsAvoid.of_dirtySlots
      intro i hi
      have eq : i = contextSlot := Fin.ext (List.mem_singleton.mp hi)
      subst i
      exact .inr (.inr ⟨mcAcct, hMcSome, fun live => hProg4Ne (hMcOwnEq.symm.trans live.1)⟩)
    · apply SlotsAvoid.of_dirtyDataSlots
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with h | h | h | h
      · have ieq : i = ⟨0, by omega⟩ := Fin.ext h
        rw [ieq]
        exact .inr (.inr (nonPfl dex (by decide)))
      · exact .inl (congrArg b.key (Fin.ext h))
      · exact .inr (.inl (congrArg b.key (Fin.ext h)))
      · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
        obtain ⟨_, _, market⟩ := hPrepMkts j (Nat.zero_le _) (List.mem_range.mp hj)
        have ieq : i = ⟨6 + j, by omega⟩ := Fin.ext eq.symm
        rw [ieq]
        exact .inr (.inr (nonPfl market (by decide)))
  rintro w rfl hInv
  obtain ⟨_, v, _, _, _, _, hv, hvSpec, _⟩ := id hInv
  refine commitTx_tradeOps_stepFacts b (cpi := [5])
    (mktSlots := (List.finRange k8.toUInt64.toNat).map fun idx => ⟨6 + idx.val, by omega⟩)
    dex taker lp (by rwa [← hDPreEq]) ((hPflPre taker (show 1 ≠ 5 by omega)).trans hP1Out)
    ((hPflPre lp (show 3 ≠ 5 by omega)).trans hP3Out) ?_ (hSettleMemPre.trans_union hLoopStack)
    (fun i hi => by simpa [Fin.ext_iff, Fin.exists_iff] using hi) ?_ hInv
  · intro im him
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp him
    obtain ⟨_, _, market⟩ := hPrepMkts j.val (Nat.zero_le _) j.isLt
    exact ⟨market, Market.read_eq_of_mem_agree (ownedValid market) (same market (show 6 + j.val ≠ 5 by omega)) ▸
      hMktsOut j.val j.isLt⟩
  · intro i hi
    obtain rfl : i = contextSlot := Fin.ext (List.mem_singleton.mp hi)
    refine ⟨fun hEq => ?_, ⟨mcAcct, hMcSome, hMcOwnEq ▸ hProg4Ne⟩, hSlot5Magic⟩
    cases hMcSome.symm.trans (hEq ▸ hv)
    apply notToken2022
    rw [List.getElem?_eq_getElem (by omega), Option.map_some]
    exact congrArg some (hMcOwnEq.symm.trans ((isCollateralTokenFor_2022_iff _).mp hvSpec).1)

/-- Direct trading reuses its public executed Core certificate. -/
theorem trade {w : TypedWorld} {c metas signers ix hCpi post}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.trade.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : Inv w c) :
    Inv w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post) := by
  obtain ⟨len, k, dex, market, left, right, body⟩ := handleTrade_core_spec w bounds run
  let b := fullBundle bounds w.progId
  obtain ⟨dexEffect, marketEffect, leftEffect, rightEffect, _⟩ := body.effect
  have facts := commitTx_tradeOps_stepFacts b (mktSlots := [⟨1, by omega⟩]) (cpi := []) dex left right
    dexEffect leftEffect rightEffect (fun _ hm => List.mem_singleton.mp hm ▸ ⟨market, marketEffect⟩)
    ((body.frame.to_memStackOr (Nat.le_refl _)).weaken fun _ h =>
      .inr (dataSlots_wall dex market left right _ h))
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] at hi ⊢
      omega)
    (fun _ h => nomatch h) inv
  exact ⟨facts.1, facts.2.1⟩

/-- Matcher trading preserves Token-2022 custody with a foreign matcher program. -/
theorem tradeWithMatcher {w : TypedWorld} {c metas signers ix hCpi post}
    (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
    (notToken2022 : (metas[4]?).map TxAccMeta.key ≠ some splToken2022ProgId)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : Inv w c) :
    Inv w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, facts, _⟩ :=
    handleTradeWithMatcher_core_spec bounds policy.toAgave notToken2022 run
  have result := facts w rfl inv
  exact ⟨result.1, result.2.1⟩

end RecordLift

namespace LiquidationLift

open Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedToken2022Vault
open Percolator.Verify.TypedToken2022Ops
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto

/-- A liquidation tail writing program records transports the complete committed token image. -/
private theorem token_commit_transport {c metas signers ix pid}
    (b : Slots c metas signers ix pid) {i : Fin 7} {s t : SvmState} {a : ChainAcct}
    (nd : b.nonDup i = true) (writable : metaIsWritable metas (b.key i) = true)
    (found : (commitTx c metas signers s).accts (b.key i) = some a)
    (size : a.data.size = 165) (clean : AccMemUnchanged t s (b.slotPtr i.val) 253) :
    ∃ a', (commitTx c metas signers t).accts (b.key i) = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data := by
  have lookup (u : SvmState) := commitTx_writable_at_slot c metas signers u writable
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (show (metas[i.val]'_).key = b.key i from rfl)
    (b.hNonDup i nd)
  have eqA := Option.some.inj ((lookup s).symm.trans found)
  subst a
  have valid : SpanValid (b.slotPtr i.val) 253 := slot_spanValid
    (slot_base_span (by simp [slotSize, ABI.maxPermittedDataIncrease])) nd
  have bound : (b.slotPtr i.val).toNat + 253 < 2 ^ 64 := valid.2
  rw [readChainAcctFromSlot_size] at size
  refine ⟨_, lookup t, ?_, ?_⟩
  · exact clean.readPubkey valid (off := 40) (by decide)
  · have sameLen := clean.readU64 valid (off := 80) (by decide)
    have len : (s.readU64 (b.slotPtr i.val + 80)).toNat = 165 := size
    change readByteArray t (b.dataPtr i.val) (t.readU64 (b.slotPtr i.val + 80)).toNat =
      readByteArray s (b.dataPtr i.val) (s.readU64 (b.slotPtr i.val + 80)).toNat
    rw [sameLen, len]
    apply congrArg ByteArray.mk
    apply congrArg Array.ofFn
    funext j
    apply clean
    have ptr : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
      dataPtr_toNat_of_lt (by omega)
    have off := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := j.val) (by omega)
    unfold inSpan
    rw [off, ptr]
    change _ ≤ _ ∧ _ < (b.slotPtr i.val).toNat + 253
    exact ⟨by omega, by omega⟩

open LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId
open Percolator.Verify.TypedLiqMeta (MPq)
open Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.TypedVaultWire (DirtyOK)
open LeanSVM.Verify.SplTokenSpecs

section Liquidation
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

private theorem data_clear {b : TxSlotBundle c metas signers ix progId 7} {i : Fin 7} {ds : List Nat}
    (nd : b.nonDup i = true) (clean : i.val ∉ ds) {sz : UInt64} (fit : sz.toNat ≤ (b.acct i).data.size)
    (x : Ptr) (hx : inSpan (b.dataPtr i.val) sz x) : ¬ (b.inDirtySlots ds x ∨ x.toNat < ACC_MEM_LO.toNat) :=
  have r := FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)
  fun h => slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) clean
    ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) (Or.imp_left Or.inr h)
private theorem lt3 {j : Nat} (h : j ∈ [0, 1, 2]) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega
theorem size_le {n : Nat} {b : TxSlotBundle c metas signers ix progId n} {i : Fin n} {a : ChainAcct} {N : Nat}
    (e : c.accts (b.key i) = some a) (z : a.data.size = N) : N ≤ (b.acct i).data.size :=
  Nat.le_of_eq (by rw [← z, show b.acct i = a from acctOrEmpty_eq_of_lookup e])
private theorem key_ne {w : TypedWorld} (hInv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) {k :
    Pubkey} {a : ChainAcct} (e : c.accts k = some a)
    {N : Nat} (z : a.data.size = N) : (N ≠ 165 → k ≠ w.vaultKey) ∧ (N ≠ 136 → k ≠ w.dexKey) := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvI, -⟩ := id hInv
  refine ⟨fun hv => ?_, fun hd => ?_⟩
  all_goals rintro rfl
  · exact hv (z ▸ Option.some.inj (hvA.symm.trans e) ▸ ((isCollateralTokenFor_2022_iff vA).mp hvI).2.1)
  · exact hd (z ▸ Option.some.inj (hdA.symm.trans e) ▸ hDexA.2.1)
private theorem portfolio_dirty {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n}
    {t : SvmState} {a : ChainAcct} (old : c.accts (b.key i) = some a) (typed : IsPflAcct w.progId a)
    (rd : TxCommitFrame.SlotReadback b t i) (link : (PortfolioHeader.read t (b.dataPtr i.val)).dex = (pflOf a).dex)
    (sum : (pflOf a).dex = w.dexKey → GSum t (b.dataPtr i.val)) :
    DirtyOK w c (commitTx c metas signers t) (b.key i) := by
  have eq : b.acct i = a := acctOrEmpty_eq_of_lookup old
  obtain ⟨hdr, legs⟩ := rd.readArray portfolioLayout (eq ▸ Nat.le_of_eq typed.2.1.symm)
  exact .of_lookups old rd.lookup
    (fun hm => absurd (hm.2.1.symm.trans ((rd.data_size_eq.trans (congrArg (·.data.size) eq)).trans typed.2.1))
      (by decide))
    (fun _ key => TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum hdr legs
      (sum ((congrArg PortfolioHeader.dex hdr).trans link ▸ key)))
    (fun hm => absurd (hm.2.1.symm.trans typed.2.1) (by decide))
    (fun hr => absurd (typed.2.2.symm.trans hr.2.2) (by decide))
private def TrackedPost (d m p : Ptr) (s t : SvmState) (fee : Nat) : Prop :=
  MktGlobalInv (Market.read t m) ∧ DexBucketsConserved (Dex.read t d) ∧ GSum t p ∧
    mktFrozenFields (Market.read t m) = mktFrozenFields (Market.read s m) ∧
    (Dex.read t d).quoteMint = (Dex.read s d).quoteMint ∧ (Dex.read t d).vaultPda = (Dex.read s d).vaultPda ∧
    (Dex.read t d).vaultBalance.toNat + fee = (Dex.read s d).vaultBalance.toNat
structure FeeStage (w : TypedWorld) (b : TxSlotBundle c metas signers ix w.progId 7)
    (hCpi : VerifyCpiHandler) (sFee : SvmState) (slotIdx : UInt64) (dsS : List Nat) (fee : Nat) : Prop where
  hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5
  dexNe : b.key 0 ≠ w.dexKey → ∀ {sPost : SvmState} {ds : List Nat},
    MemStackOr sFee sPost (DirtyData b ds) → (∀ j ∈ ds, j < 3 ∨ j = 7) →
    (∀ j (hj : j < metas.length), j ∈ dsS → (metas[j]'hj).key ≠ w.dexKey) ∨
    (∀ dA : ChainAcct, c.accts w.dexKey = some dA →
      ∃ d', (commitTx c metas signers sPost).accts w.dexKey = some d' ∧
        d'.owner = dA.owner ∧ d'.data = dA.data)
  splCommit : ∀ {sPost : SvmState} {ds : List Nat},
    MemStackOr sFee sPost (DirtyData b ds) → (∀ j ∈ ds, j < 3 ∨ j = 7) →
    (∀ j (hj : j < metas.length), j ∈ dsS → DirtyOK w c (commitTx c metas signers sPost) (metas[j]'hj).key) ∧
    (∀ vA : ChainAcct, c.accts w.vaultKey = some vA →
      ((∀ j (hj : j < metas.length), j ∈ dsS → (metas[j]'hj).key ≠ w.vaultKey) →
        ∃ a', (commitTx c metas signers sPost).accts w.vaultKey = some a' ∧
          a'.owner = vA.owner ∧ a'.data = vA.data) →
      vA.isCollateralTokenFor splToken2022ProgId → vA.splDelegateOpt = 0 →
      ∃ v', (commitTx c metas signers sPost).accts w.vaultKey = some v' ∧ v'.isCollateralTokenFor splToken2022ProgId ∧
        v'.splMint = vA.splMint ∧ v'.splOwner = vA.splOwner ∧ v'.splDelegateOpt = 0 ∧
        (if b.key 0 = w.dexKey then v'.splAmount.toNat + fee = vA.splAmount.toNat
         else vA.splAmount.toNat ≤ v'.splAmount.toNat))
  foot : MemStackOr (b.sPreCpi hCpi) sFee (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots dsS x) ∨
    x.toNat < ACC_MEM_LO.toNat)
  id : DMId (b.sPreCpi hCpi) sFee (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
  keeps : MktGlobalInv (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
    DexBucketsConserved (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)) → GSum (b.sPreCpi hCpi) (b.dataPtr 2) →
    TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sFee fee
  act : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0
  room : StackRoom sFee 456
theorem fee_stage {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hInv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) (hPol :
        CpiPolicyAgave w.progId hCpi)
    (policy22 : CpiPolicyAgaveToken2022 w.progId hCpi)
    (scope : Token2022TransferScope w .liquidate c metas signers ix)
    (_h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (_hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (_hScope : w.VaultSeedScope .liquidate metas) (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn (448 + 456))
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hAct : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0)
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (hFeeBlk : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0)) sFeeIn = .ok () sFee) :
    ∃ ds fee, FeeStage w b hCpi sFee slotIdx ds fee := by
  obtain ⟨hF, hI, hK, prefixSum⟩ := cert
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    hF.weaken fun _ => pflFoot_inDirty b hnd accounts
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe hFeeBlk with
    ⟨-, rfl⟩ | ⟨_, sD, H, L, ctxD, magic, dexKey, active, _, locked, leg, C, V, runtime, hspD, hCPI⟩
  · refine ⟨[], 0, nofun, fun _ {_ _} _ _ => Or.inl (fun _ _ h => nomatch h),
      fun _ _ => ⟨nofun, fun vA _ keepV init del => ?_⟩,
      prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), hI, fun mk dx gs =>
        ⟨(hK mk dx).1, (hK mk dx).2.2.2.2.2, prefixSum gs, (hK mk dx).2.1, (hK mk dx).2.2.1, (hK mk dx).2.2.2.1,
          congrArg UInt64.toNat (hK mk dx).2.2.2.2.1⟩, hAct, room.mono (by omega)⟩
    obtain ⟨v', hv', ow, da⟩ := keepV nofun
    obtain ⟨t, m, ow', dl, bl⟩ := RecordLift.token_eq_of_data_eq ow da
    refine ⟨v', hv', t.mpr init, m, ow', dl.trans del, ?_⟩
    split
    all_goals simp [bl]
  · have sum := gsum_of_delta pf hi ctxD rfl rfl hAct active fun _ => by
      have := congrArg UInt64.toNat lockedMm
      omega
    have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    obtain ⟨hTok, hOwn5, hVltOff⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have vaultKey : b.key 0 = w.dexKey → b.key 5 = w.vaultKey := fun sameDex => by
      obtain ⟨dA, _, hdA, _, hVk, -⟩ := id hInv
      obtain rfl : dA = accounts.oD := Option.some.inj (hdA.symm.trans (sameDex ▸ accounts.hD))
      exact hVltOff.symm.trans ((congrArg Dex.vaultPda ((dmp_dex_mem (serializeTxWithCpi_mem c metas signers ix
        w.progId hCpi) (b.dataPtr 0)).trans accounts.rdD.symm)).trans hVk)
    have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := frame
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have hCallerD : sD.callerProgramId = pubkeyToBytes w.progId :=
      runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [hCallerD, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
    have hdrU (i : Fin 7) := b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i)
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (hdrU i)
    have hdrEq (i : Fin 7) := WireAuto.CpiBufAuto.HdrEq.of_unchanged
      ((WireAuto.CpiBufAuto.inAccMem_slot (b := b) (hnd i)).spanValid (sz := 88)
        (Nat.le_trans (Nat.le_add_right 88 _) (Nat.le_add_right _ _))) (hdrU i)
    have hPrivD : sD.callerSlotPrivileges = b.sPre.callerSlotPrivileges := runtime.3.trans hMP.3
    have clr {i : Fin 7} := data_clear (b := b) (i := i) (ds := [5, 3]) (hnd i)
    have mkKeeps {sPost : SvmState}
        (cpiMem : MemStackOr sD sPost (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat)) :
        MktGlobalInv (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
        DexBucketsConserved (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)) →
        GSum (b.sPreCpi hCpi) (b.dataPtr 2) →
        TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sPost liqFee.toNat := by
      intro market dex gs
      have keep := hK market dex
      have eD := Dex.read_eq_of_memStackOr pf.vd cpiMem (clr (i := 0) (by decide) (size_le accounts.hD accounts.szD))
      have eM := Market.read_eq_of_memStackOr pf.vm cpiMem (clr (i := 1) (by decide) (size_le accounts.hM accounts.szM))
      obtain ⟨eH, -⟩ := pfl_read_frame pf cpiMem (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP))
      have bck {D : Dex} (C : liqFee.toNat ≤ D.totalCapital.toNat) (V : liqFee.toNat ≤ D.vaultBalance.toNat) :
          (feeDex D liqFee).vaultBalance.toNat + liqFee.toNat = D.vaultBalance.toNat ∧
            (DexBucketsConserved D → DexBucketsConserved (feeDex D liqFee)) := by
        simp only [feeDex, DexBucketsConserved]
        svm_u64_arith
      have eDf := eD.trans ctxD.rd
      exact ⟨(eM.trans ctxD.rm) ▸ keep.1, eDf ▸ (bck C V).2 keep.2.2.2.2.2, gsum_frame pf cpiMem
          (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP)) (sum (prefixSum gs)),
        (eM.trans ctxD.rm) ▸ keep.2.1, eDf ▸ keep.2.2.1, eDf ▸ keep.2.2.2.1,
        (congrArg (·.vaultBalance.toNat + liqFee.toNat) eDf).trans
          ((bck C V).1.trans (congrArg UInt64.toNat keep.2.2.2.2.1))⟩
    have inputs := scope.inputs b
    have hTok22 := inputs.program
    obtain ⟨hstk, _, _, hFr, _, _, _⟩ := TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame
      b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
      hPol w.hProgNe2022 frameD (runtime.1.trans hMP.1) hCallerD hPrivD hb.1 hb.2
      (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
      ((hdr 6).1.trans hTok22) hCPI
    have cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
      fun x hx => hFr x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
    have eD := Dex.read_eq_of_memStackOr pf.vd cpiMem (clr (i := 0) (by decide) (size_le accounts.hD accounts.szD))
    have eM := Market.read_eq_of_memStackOr pf.vm cpiMem (clr (i := 1) (by decide) (size_le accounts.hM accounts.szM))
    obtain ⟨eH, eL⟩ := pfl_read_frame pf cpiMem (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP))
    have accounting := liquidationTransfer_commit policy22 b 5 3 4 liqFee sFee
      (liquidationTransferRun_of_signed policy22 b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5)
        (by decide) (by decide) inputs.program w.hProgNe2022
        inputs.srcSize inputs.dstSize inputs.srcOwner inputs.dstOwner inputs.srcMint inputs.dstMint
        inputs.srcWrite inputs.dstWrite frameD (runtime.1.trans hMP.1) hCallerD hb.1 hb.2 hCPI)
    refine ⟨[5, 3], liqFee.toNat, fun j h => (by simpa using h : j = 5 ∨ j = 3).symm,
      (fun notTracked => False.elim (notTracked (scope.tracked b))), ?_,
      (frame.trans cpiMem).weaken fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr),
      hI.trans (DMId.trans ⟨ctxD.rd ▸ rfl, ctxD.rm ▸ rfl, ctxD.rm ▸ rfl, ctxD.rh ▸ magic, ctxD.rh ▸ dexKey⟩
        (dmid_of_reads eD eM eH)), mkKeeps cpiMem,
      by rwa [eL slotIdx hi, congrArg Leg.active ctxD.rl, active],
      StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
        ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
          Nat.le_trans (Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
            (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1)))) (Nat.sub_le _ _)⟩⟩
    intro sPost ds tail ds37
    have clean {i : Fin 7} (hz : (b.acct i).data.size = 165) (no : i.val ∉ ds) :
        AccMemUnchanged sPost sFee (b.slotPtr i.val) 253 := fun _ hx =>
      mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) (Nat.lt_of_lt_of_le i.isLt b.hLen)
        (b.hNonDup i (hnd i)) nofun (Or.inl no) (hz ▸ (by decide : 253 ≤ 88 + 165)) hx
    have no5 : 5 ∉ ds := fun h => (by omega : ¬ (5 < 3 ∨ 5 = 7)) (ds37 5 h)
    have no3 : 3 ∉ ds := fun h => (by omega : ¬ (3 < 3 ∨ 3 = 7)) (ds37 3 h)
    obtain ⟨source, srcFound, srcOwner, srcSize, srcMint, srcWallet, srcState, srcDelegate,
      funded, debit, srcMagic⟩ := accounting.srcCommit
    obtain ⟨dest, dstFound, dstOwner, dstSize, _, _, _, _, _, _, dstMagic⟩ := accounting.dstCommit
    obtain ⟨source', srcFound', srcOwner', srcData⟩ := token_commit_transport b (hnd 5)
      inputs.srcWrite srcFound srcSize (clean inputs.srcSize no5)
    obtain ⟨dest', dstFound', dstOwner', dstData⟩ := token_commit_transport b (hnd 3)
      inputs.dstWrite dstFound dstSize (clean inputs.dstSize no3)
    have srcSize' : source'.data.size = 165 := (congrArg ByteArray.size srcData).trans srcSize
    have dstSize' : dest'.data.size = 165 := (congrArg ByteArray.size dstData).trans dstSize
    refine ⟨?_, fun vA hvA keepV init delegate => ?_⟩
    · intro j hj mem
      rcases (by simpa using mem : j = 5 ∨ j = 3) with rfl | rfl
      · exact DirtyOK.sized (token_slot_present inputs.srcSize) srcFound' (inputs.srcSize ▸ by decide)
          (srcSize' ▸ by decide) (srcSize' ▸ by decide)
          (fun retired => ⟨srcOwner'.trans (srcOwner.trans retired.1), srcSize' ▸ by decide,
            (congrArg (byteArrayReadU32 · 0) srcData).trans (srcMagic.trans retired.2.2)⟩)
      · exact DirtyOK.sized (token_slot_present inputs.dstSize) dstFound' (inputs.dstSize ▸ by decide)
          (dstSize' ▸ by decide) (dstSize' ▸ by decide)
          (fun retired => ⟨dstOwner'.trans (dstOwner.trans retired.1), dstSize' ▸ by decide,
            (congrArg (byteArrayReadU32 · 0) dstData).trans (dstMagic.trans retired.2.2)⟩)
    · have same := scope.tracked b
      have k5 := vaultKey same
      have vEq : b.acct 5 = vA := (congrArg c.acctOrEmpty k5).trans (acctOrEmpty_eq_of_lookup hvA)
      obtain ⟨tokenKeep, mintKeep, walletKeep, delegateKeep, amountKeep⟩ :=
        RecordLift.token_eq_of_data_eq srcOwner' srcData
      refine ⟨source', k5 ▸ srcFound', tokenKeep.mpr
        ((isCollateralTokenFor_2022_iff source).mpr
          ⟨srcOwner.trans inputs.srcOwner, srcSize, Or.inl srcState⟩),
        mintKeep.trans (srcMint.trans (inputs.srcMint.symm.trans (congrArg ChainAcct.splMint vEq))),
        walletKeep.trans (srcWallet.trans (congrArg ChainAcct.splOwner vEq)),
        delegateKeep.trans (srcDelegate ((congrArg ChainAcct.splDelegateOpt vEq).trans delegate)), ?_⟩
      simp only [same, ↓reduceIte]
      rw [amountKeep, debit, u64_sub_toNat_noWrap funded]
      exact (Nat.sub_add_cancel funded).trans (congrArg (fun a : ChainAcct => a.splAmount.toNat) vEq)
/-- The established fee frame agrees with serialization at and above the token-program slot. -/
theorem FeeStage.agree6 {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFee : SvmState} {slotIdx : UInt64} {dsS : List Nat} {fee : Nat}
    (FS : FeeStage w b hCpi sFee slotIdx dsS fee) (hnd : ∀ i, b.nonDup i = true)
    (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) : sFee.mem x = (b.sPreCpi hCpi).mem x := by
  have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
  have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
      x.toNat < (b.slotPtr 6).toNat := by
    obtain ⟨j, mem, ndj, _, stop⟩ := hit
    have mono := slotPtr_mono b (Nat.le_of_lt (earlier j mem)) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
    have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
    change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
    omega
  exact FS.foot x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
    above), not_or.mpr ⟨fun hit => Nat.not_lt_of_ge hx (hit.elim
      (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => Nat.lt_trans (lt3 hj) (by decide))
        (b.inDirtyDataSlots_sub_inDirtySlots ⟨⟨j, Nat.lt_trans (lt3 mj) (by decide)⟩, mj, hnd _, hit⟩))
      (below fun j hj => (FS.hdsS j hj).elim (fun h => h ▸ by decide) (fun h => h ▸ by decide))),
      Nat.not_lt_of_ge above⟩⟩)
/-- Finish liquidation after the optional fee transfer across both liquidation modes. -/
private theorem finish_tail {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFee sPost : SvmState} {dsS : List Nat} {fee : Nat}
    {slotIdx n shortfall rawClose curSlot mid freshCtx : UInt64} {mode side : UInt8}
    (hnd : ∀ i, b.nonDup i = true) (hInv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) (P : DMPCtx c
        metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hi : slotIdx.toNat < 8)
    (hN : Input.numAccounts ACC_MEM_LO (b.sPreCpi hCpi) = .ok n (b.sPreCpi hCpi))
    (FS : FeeStage w b hCpi sFee slotIdx dsS fee)
    (hTail : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n shortfall
      mode side rawClose curSlot mid freshCtx slotIdx sFee = .ok () sPost) :
    RecordLift.Facts w (.live .liquidate) c (commitTx c metas signers sPost) := by
  have preMem : (b.sPreCpi hCpi).mem = b.sPre.mem := rfl
  have agP : DataAgrees (b.sPreCpi hCpi) (b.dataPtr 2) P.oP := P.agP
  have dexRead : dexOf P.oD = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) :=
    P.rdD.trans (dmp_dex_mem preMem (b.dataPtr 0)).symm
  have marketRead := P.rdM.trans (dmp_mkt_mem preMem (b.dataPtr 1)).symm
  have pflRead := chain_hdr_eq_read pf.vp agP
  have mdex := (congrArg Market.dex (dmp_mkt_mem preMem (b.dataPtr 1))).trans P.mktDex
  have pdex := (congrArg PortfolioHeader.dex (dmp_hdr_mem preMem (b.dataPtr 2))).trans P.pflDex
  have hL := b.hLen
  have nd (i : Nat) (hi : i < 7) : NdSlot c metas signers i (by omega) := b.hNonDup ⟨i, hi⟩ (hnd ⟨i, hi⟩)
  have charged (same : b.key 0 = w.dexKey) :
      TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sFee fee := by
    obtain ⟨a, _, hd, _, _, cons, _, _, _, _, _, _, markets, portfolios⟩ := id hInv
    obtain rfl : a = P.oD := Option.some.inj (hd.symm.trans (same ▸ P.hD))
    exact FS.keeps (marketRead ▸ markets _ _ P.hM ⟨P.ownM, P.szM, P.magM⟩
        ((congrArg Market.dex marketRead).trans mdex |>.trans same))
      (dexRead ▸ cons) (dmp_gsum_of_pflMmExact pflRead (fun j hj => chain_leg_eq_read pf.vp agP hj)
        (portfolios _ _ P.hP ⟨P.ownP, portfolioLayout_totalSize ▸ P.szP, P.magP⟩
          ((congrArg PortfolioHeader.dex pflRead).trans pdex |>.trans same)))
  have feeHdr {j : Nat} (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (clean : j ∉ dsS) :
      AccMemUnchanged b.sPre sFee (b.slotPtr j) 88 := fun _ hx =>
    (mem_clean FS.foot hj ndj clean (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  suffices body : ∃ ex, MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ ex)) ∧ (∀ j ∈ ex, j = 7) ∧
      (∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ w.vaultKey ∧
        (b.key 0 ≠ w.dexKey → (metas[j]'hj).key ≠ w.dexKey) ∧
        ((NdSlot c metas signers j hj → AccMemUnchanged b.sPre sPost (b.slotPtr j) 88) →
          DirtyOK w c (commitTx c metas signers sPost) (metas[j]'hj).key)) ∧
      DMId (b.sPreCpi hCpi) sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
      (b.key 0 = w.dexKey → TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sPost fee) by
    obtain ⟨ex, tail, ex7, extra, ident, kept⟩ := body
    let post := commitTx c metas signers sPost
    have hdr (j : Nat) (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (noFee : j < 3 ∨ j = 7) :
        AccMemUnchanged b.sPre sPost (b.slotPtr j) 88 :=
      (feeHdr hj ndj fun h => absurd (FS.hdsS j h) (by omega)).trans fun _ hx =>
        (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) hj ndj nofun (Or.inr rfl)
          (Nat.le_add_right _ _) hx).symm
    have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
      (TxCommitFrame.readback_of_header (b := b) (i := i) ⟨hnd i, wr⟩
        (hdr i.val (by omega) (nd i.val i.isLt) (.inl small))).1
    have rd := read 0 (by decide) P.wD
    obtain ⟨splDok, splOut⟩ := FS.splCommit tail fun j h =>
      (List.mem_append.mp h).elim (.inl ∘ lt3) fun e => .inr (ex7 j e)
    have all {Q : ∀ j, j < metas.length → Prop} (q0 : Q 0 (by omega)) (q1 : Q 1 (by omega)) (q2 : Q 2 (by omega))
        (qe : ∀ j hj, j ∈ ex → Q j hj) (qs : ∀ j hj, j ∈ dsS → Q j hj) :
        ∀ j hj, j ∈ [0, 1, 2] ++ ex ++ dsS → Q j hj := fun j hj mem =>
      (List.mem_append.mp mem).elim (fun mem => (List.mem_append.mp mem).elim (fun small => by
        obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
        · exact q0
        · exact q1
        · exact q2) (qe j hj)) (qs j hj)
    have size := rd.data_size_eq.trans ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hD)).trans P.szD)
    have good := all (Q := fun j hj => DirtyOK w c post (metas[j]'hj).key)
      (.sized P.hD rd.lookup (P.szD ▸ by decide) (size ▸ by decide) (size ▸ by decide)
        fun hr => absurd (P.magD.symm.trans hr.2.2) (by decide))
      (TypedVaultWire.market_dirty (b := b) (i := 1) P.hM ⟨P.ownM, P.szM, P.magM⟩ (read 1 (by decide) P.wM)
        (ident.2.2.1.trans (congrArg Market.dex marketRead.symm))
        (ident.2.1.trans (congrArg Market.magic marketRead.symm)) fun key =>
        let out := kept (mdex.symm.trans ((congrArg Market.dex marketRead).symm.trans key))
        ⟨out.1, out.2.2.2.1.trans (congrArg mktFrozenFields marketRead.symm)⟩)
      (portfolio_dirty (b := b) (i := 2) P.hP ⟨P.ownP, portfolioLayout_totalSize ▸ P.szP, P.magP⟩
        (read 2 (by decide) P.wP) (ident.2.2.2.2.trans (congrArg PortfolioHeader.dex pflRead.symm))
        fun key => (kept (pdex.symm.trans ((congrArg PortfolioHeader.dex pflRead).symm.trans key))).2.2.1)
      (fun j hj e => (extra j hj e).2.2 fun ndj => hdr j hj ndj (.inr (ex7 j e))) splDok
    have avoidDirty : SlotsAvoid c metas signers
        (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ dsS ∧ (metas[j]'hj).key = k)
        (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
      fun j hj ndj clean x hx => slot_avoid b hj ndj (fun h => clean ⟨_, by omega, List.mem_append_right _ h, rfl⟩)
        (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas signers ix w.progId b.hB hj ndj).2.1 hx)
        (Or.inl fun h => clean ⟨j, hj, List.mem_append_left _ h, rfl⟩)
    have ac := (accountFrame_of_avoid (pid := w.progId) (s := b.sPreCpi hCpi) b.hB rfl · avoidDirty)
      ((FS.foot.trans tail).weaken fun _ h => h.elim (Or.imp_left
        (Or.imp_left fun ⟨j, hj, m, n, s⟩ => ⟨j, hj, List.mem_append_left _ m, n, s⟩)) (Or.inl ∘ Or.inl))
    apply RecordLift.stepFacts_core hInv _ (fun k a clean ha =>
      (ac.present k a clean ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) ac.absent
      fun _ ⟨j, hj, mem, keyEq⟩ => keyEq ▸ good j hj mem
    intro dA vA hdA hvA typed vaultKey buckets init mint owner delegate back
    obtain ⟨v', hv', typedV, mintV, ownerV, delV, balV⟩ := splOut vA hvA (fun nSpl =>
      (ac.present w.vaultKey vA (fun ⟨j, hj, mem, eq⟩ => all (Q := fun j hj => (metas[j]'hj).key ≠ w.vaultKey)
        ((key_ne hInv P.hD P.szD).1 (by decide)) ((key_ne hInv P.hM P.szM).1 (by decide))
        ((key_ne hInv P.hP P.szP).1 (by decide)) (fun j hj e => (extra j hj e).1) nSpl
        j hj mem eq) hvA).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) init delegate
    by_cases same : b.key 0 = w.dexKey
    · obtain rfl : dA = P.oD := Option.some.inj (hdA.symm.trans (same ▸ P.hD))
      obtain ⟨_, cons, _, _, quote, pda, vbal⟩ := kept same
      have dr : dexOf (post.acctOrEmpty (b.key 0)) = Dex.read sPost (b.dataPtr 0) :=
        rd.readStruct (svm_codec Dex) (size_le P.hD P.szD)
      have orig : b.acct 0 = P.oD := acctOrEmpty_eq_of_lookup P.hD
      have dx : IsDexAcct w.progId (post.acctOrEmpty (b.key 0)) :=
        ⟨rd.owner_eq.trans (orig ▸ P.ownD), rd.data_size_eq.trans (orig ▸ P.szD),
          (congrArg Dex.magic dr).trans (ident.1.trans ((congrArg Dex.magic dexRead.symm).trans P.magD))⟩
      rw [ite_eq_left same] at balV
      have eqQ := (congrArg Dex.quoteMint dr).trans (quote.trans (congrArg Dex.quoteMint dexRead.symm))
      refine ⟨_, v', same ▸ rd.lookup, dx, (congrArg Dex.vaultPda dr).trans
        (pda.trans ((congrArg Dex.vaultPda dexRead.symm).trans vaultKey)), dr ▸ cons, eqQ,
        hv', typedV, mintV.trans (mint.trans eqQ.symm), ownerV.trans owner, delV, ?_, ?_, nofun⟩
      rw [dexRead] at back
      all_goals simp only [dr, dexRead]
      all_goals omega
    · obtain ⟨d', hd', dow, dda⟩ : ∃ d', post.accts w.dexKey = some d' ∧
          d'.owner = dA.owner ∧ d'.data = dA.data := by
        rcases FS.dexNe same tail (fun j h => (List.mem_append.mp h).elim (.inl ∘ lt3)
            fun e => .inr (ex7 j e)) with hDexNe | hDexKeep
        · obtain ⟨d', hd', dow, dda, _⟩ := ac.present w.dexKey dA (fun ⟨j, hj, mem, eq⟩ =>
            all (Q := fun j hj => (metas[j]'hj).key ≠ w.dexKey) same ((key_ne hInv P.hM P.szM).2 (by decide))
              ((key_ne hInv P.hP P.szP).2 (by decide)) (fun j hj e => (extra j hj e).2.1 same)
              hDexNe j hj mem eq) hdA
          exact ⟨d', hd', dow, dda⟩
        · exact hDexKeep dA hdA
      have dexEq : dexOf d' = dexOf dA := congrArg Dex.readBytes dda
      rw [ite_eq_right same] at balV
      exact ⟨d', v', hd', ⟨dow.trans typed.1, dda ▸ typed.2.1, (congrArg Dex.magic dexEq).trans typed.2.2⟩,
        dexEq ▸ vaultKey, dexEq ▸ buckets, congrArg Dex.quoteMint dexEq,
        hv', typedV, (congrArg Dex.quoteMint dexEq).symm ▸ mintV.trans mint, ownerV.trans owner, delV,
        Nat.le_trans (congrArg Dex.vaultBalance dexEq ▸ back) balV,
        Nat.add_le_add balV (Nat.le_of_eq (congrArg (·.vaultBalance.toNat) dexEq)), nofun⟩
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have agree6 := FS.agree6 hnd
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd agree6
      (b.slot_hdr_info_of_unchanged (hnd 0) (feeHdr (by omega) (nd 0 (by decide))
        fun h => absurd (FS.hdsS 0 h) (by decide))).1 hN hn9 pf (size_le P.hD P.szD) (size_le P.hM P.szM)
      (size_le P.hP P.szP) hlq hG
    have h8 := b8.hLen
    have nd7 : NdSlot c metas signers 7 (by omega) := b8.hNonDup 7 ts.canonical
    obtain ⟨oQ, eQ, typed, hdrQ, legsQ⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typed.2.1
    obtain ⟨n7, n7d⟩ := (key_ne hInv eQ zQ).imp (· (by decide)) (· (by decide))
    have hz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat :=
      acctOrEmpty_eq_of_lookup eQ ▸ zQ
    obtain ⟨hU2, hK2, -, hVg, hQgs⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victim {x : Ptr} (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : DirtyData b [0, 1, 2, 7] x :=
      let ⟨j, hj, mem, nj, lo, hi⟩ := dirty_lift (pflFoot_inDirty b hnd P h)
      ⟨j, hj, List.mem_append_left [7] mem, nj, lo, hi⟩
    refine ⟨[7], hU2.2.2.2.weaken fun x hx => hx.elim victim fun h => h.elim (victim ∘ .inl) fun h =>
        h.elim (victim ∘ .inr ∘ .inl) (span7_dirty b8 ts.canonical hz7),
      fun _ => List.mem_singleton.mp, fun j hj mem => ?_, FS.id.trans hU2.1, fun same => ?_⟩
    · obtain rfl := List.mem_singleton.mp mem
      refine ⟨n7, fun _ => n7d, fun header => portfolio_dirty eQ typed (TxCommitFrame.readback_of_header (b := b8)
        (i := 7) ⟨ts.canonical, ts.writable⟩ (header nd7)).1
        (hU2.2.1.2.2.2.2.trans (congrArg PortfolioHeader.dex hdrQ.symm)) fun key => ?_⟩
      have kept := charged (ts.dex.symm.trans ((congrArg PortfolioHeader.dex hdrQ).symm.trans key))
      exact hQgs kept.1 kept.2.1 (dmp_gsum_of_pflMmExact hdrQ legsQ ((DmpLift.uPred_old w hInv _ _ eQ).2 ⟨typed, key⟩))
    · obtain ⟨m1, c1, g1, k1, q1, v1, balance⟩ := charged same
      obtain ⟨m2, c2, k2, q2, v2⟩ := hK2 m1 c1
      exact ⟨m2, c2, hVg FS.act g1, k2.trans k1, q2.trans q1, v2.trans v1,
        (congrArg (·.toNat + fee) hU2.2.2.1).trans balance⟩
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨tId, tDex, tMem, _, tG⟩ := mode0_id_frame_gsum pf hi side _ curSlot (FS.room.mono (by omega)) hTail
    refine ⟨[], tMem.weaken fun x h => dirty_lift (pflFoot_inDirty b hnd P h), nofun, nofun, FS.id.trans tId,
      fun same => ?_⟩
    obtain ⟨m1, c1, g1, k1, mint, pda, balance⟩ := charged same
    obtain ⟨m2, k2, _⟩ := mode0_conditional pf hi side _ curSlot (FS.room.mono (by omega)) hTail m1 c1
    exact ⟨m2, tDex ▸ c1, tG FS.act g1, k2.trans k1, tDex ▸ mint, tDex ▸ pda,
      (congrArg (·.vaultBalance.toNat + fee) tDex).trans balance⟩
end Liquidation

/-- Executed liquidation preserves custody and records in both fee and takeover modes. -/
theorem core {w : TypedWorld} {c metas signers ix hCpi sPost}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey)
    (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
    (scope : Token2022TransferScope w .liquidate c metas signers ix)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope .liquidate metas)
    (hRun : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey (commitTx c metas signers sPost) w.dexKey ∧
      w.Frozen c (commitTx c metas signers sPost) := by
  have hPol := policy.toAgave
  have h22 := TypedToken2022Guard.token2022NoOwnerEscalation_of_policy policy
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh, hP⟩ := liq_prefix_state hSp0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp => (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, -,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
  obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨c2, -, hact⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := pfl_read_frame pf hMem (fun _ _ h => h)
  have hAct : (Leg.read sFeeIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).active ≠ 0 := by
    rwa [hLeg slotIdx hi, hact]
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMem)
  have room : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  obtain ⟨dsS, fee, FS⟩ := fee_stage accounts pf hnd hInv hPol policy scope h22 hSig hScope hi room cert hAct
    (congrArg PortfolioHeader.capital hHdr) (congrArg Leg.lockedMm (hLeg slotIdx hi)) hMP hLe hVM hFeeBlk
  have facts := finish_tail (b := b) (hCpi := hCpi) (sFee := sFee) (mode := mode) (side := side)
    hnd hInv accounts pf hi hN FS hTail
  exact ⟨facts.1, facts.2.1⟩

end LiquidationLift

/-- All scope clauses concern transaction inputs, authorities or the chosen DEX. -/
structure Token2022CoreScope (w : TypedWorld) (o : LiveOp) (c : AccountDb)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Prop where
  present : ∀ k, c.accts k = none → metaIsWritable metas k = false
  transfer : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
    .depositBuffer, .withdrawBuffer, .claimReward, .liquidate] →
    Token2022TransferScope w o c metas signers ix
  signers : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers
  vaultSeed : w.VaultSeedScope o metas
  matcher : o = .tradeWithMatcher → (metas[4]?).map TxAccMeta.key ≠ some splToken2022ProgId

/-- Every Core LiveOp preserves the Token-2022 invariant under the canonical mixed-token CPI policy. -/
theorem token2022_core_preserves_globalInv {w : TypedWorld} {c : AccountDb} (o : LiveOp)
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
    (scope : Token2022CoreScope w o c metas signers ix)
    (run : o.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey (commitTx c metas signers post) w.dexKey ∧
      w.Frozen c (commitTx c metas signers post) := by
  cases o
  case initDex => exact RecordLift.lifecycle (by simp) bounds policy run inv
  case createMarket => exact RecordLift.lifecycle (by simp) bounds policy run inv
  case updateOracle => exact RecordLift.lifecycle (by simp) bounds policy run inv
  case resolveMarket => exact RecordLift.lifecycle (by simp) bounds policy run inv
  case closeAccount => exact RecordLift.lifecycle (by simp) bounds policy run inv
  case initPortfolio => exact token2022_initPortfolio_preserves_globalInv bounds scope.present run inv
  case startWindDown => exact token2022_startWindDown_preserves_globalInv bounds scope.present run inv
  case setPortfolioMatcher => exact token2022_setPortfolioMatcher_preserves_globalInv bounds scope.present run inv
  case depositCollateral =>
    exact RecordLift.vault (by simp) bounds policy (scope.transfer (by simp)) run inv
  case withdrawCollateral =>
    exact RecordLift.vault (by simp) bounds policy (scope.transfer (by simp)) run inv
  case depositInsurance =>
    exact RecordLift.vault (by simp) bounds policy (scope.transfer (by simp)) run inv
  case withdrawInsurance =>
    exact RecordLift.vault (by simp) bounds policy (scope.transfer (by simp)) run inv
  case depositBuffer =>
    exact RecordLift.vault (by simp) bounds policy (scope.transfer (by simp)) run inv
  case withdrawBuffer =>
    exact RecordLift.vault (by simp) bounds policy (scope.transfer (by simp)) run inv
  case claimReward =>
    exact RecordLift.vault (by simp) bounds policy (scope.transfer (by simp)) run inv
  case refreshLeg => exact DmpLift.core (by simp) bounds run inv
  case clearDeadLeg => exact DmpLift.core (by simp) bounds run inv
  case claimResolved => exact DmpLift.core (by simp) bounds run inv
  case trade => exact RecordLift.trade bounds run inv
  case tradeWithMatcher => exact RecordLift.tradeWithMatcher bounds policy (scope.matcher rfl) run inv
  case liquidate =>
    exact LiquidationLift.core bounds inv policy (scope.transfer (by simp)) scope.signers scope.vaultSeed run

/-- Executed steps cover all Core LiveOps under the mixed-token CPI policy. -/
inductive Token2022ScopedStep (w : TypedWorld) : AccountDb → AccountDb → Prop where
  | live {c : AccountDb} (o : LiveOp)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (scope : Token2022CoreScope w o c metas signers ix)
      (dispatchRun : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
      (run : o.handler ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post) :
      Token2022ScopedStep w c (commitTx c metas signers post)
  | foreign {c c'} (ext : Pubkey) (different : ext ≠ w.progId)
      (notToken2022 : ext ≠ splToken2022ProgId)
      (runtime : AgaveExternalIxStep ext w.isOffCurve
        (fun k => k = w.vaultKey) w.allowedSigners c c') : Token2022ScopedStep w c c'
  | tick {c c'} (slotMono : c.slot.toNat ≤ c'.slot.toNat) (same : c'.accts = c.accts) :
      Token2022ScopedStep w c c'
  | external {c c'} (scope : Token2022ExternalScope w c c') : Token2022ScopedStep w c c'
  | core {c : AccountDb} (o : LiveOp)
      (covered : o ∈ [.initPortfolio, .startWindDown, .setPortfolioMatcher,
        .initDex, .createMarket, .updateOracle, .resolveMarket, .closeAccount,
        .refreshLeg, .clearDeadLeg, .claimResolved])
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (present : ∀ k, c.accts k = none → metaIsWritable metas k = false)
      (dispatchRun : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
      (run : o.handler ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post) :
      Token2022ScopedStep w c (commitTx c metas signers post)
  | trading {c : AccountDb} (o : LiveOp) (covered : o = .trade ∨ o = .tradeWithMatcher)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (matcher : o = .tradeWithMatcher → (metas[4]?).map TxAccMeta.key ≠ some splToken2022ProgId)
      (dispatchRun : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
      (run : o.handler ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post) :
      Token2022ScopedStep w c (commitTx c metas signers post)
  | transfer {c : AccountDb} (o : LiveOp)
      (covered : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
        .depositBuffer, .withdrawBuffer, .claimReward])
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (scope : Token2022TransferScope w o c metas signers ix)
      (dispatchRun : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
      (run : o.handler ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post) :
      Token2022ScopedStep w c (commitTx c metas signers post)
  | revert {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (code : UInt64) (post : SvmState)
      (run : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .err code post) :
      Token2022ScopedStep w c
        (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix hCpi)

/-- Single-step preservation uses handler proofs, with no post-invariant premise. -/
theorem token2022_step_preserves_globalInv {w : TypedWorld} {c c' : AccountDb}
    (step : Token2022ScopedStep w c c')
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey c' w.dexKey ∧ w.Frozen c c' := by
  cases step with
  | live o metas signers ix hCpi post bounds policy scope dispatchRun run =>
    exact token2022_core_preserves_globalInv o bounds policy scope run inv
  | foreign ext different notToken2022 runtime =>
    exact token2022_foreign_preserves_globalInv different notToken2022 runtime inv
  | tick mono same => exact token2022_accts_eq_preserves_globalInv same inv
  | external scope => exact token2022_external_preserves_globalInv scope inv
  | core o covered metas signers ix hCpi post bounds policy present dispatchRun run =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at covered
    rcases covered with rfl | rfl | rfl | covered
    · exact token2022_initPortfolio_preserves_globalInv bounds present run inv
    · exact token2022_startWindDown_preserves_globalInv bounds present run inv
    · exact token2022_setPortfolioMatcher_preserves_globalInv bounds present run inv
    · rcases covered with covered | covered | covered | covered | covered | covered
      · exact RecordLift.lifecycle (by simp [covered]) bounds policy run inv
      · exact RecordLift.lifecycle (by simp [covered]) bounds policy run inv
      · exact RecordLift.lifecycle (by simp [covered]) bounds policy run inv
      · exact RecordLift.lifecycle (by simp [covered]) bounds policy run inv
      · exact RecordLift.lifecycle (by simp [covered]) bounds policy run inv
      · exact DmpLift.core (by simpa using covered) bounds run inv
  | trading o covered metas signers ix hCpi post bounds policy matcher dispatchRun run =>
    rcases covered with rfl | rfl
    · exact RecordLift.trade bounds run inv
    · exact RecordLift.tradeWithMatcher bounds policy (matcher rfl) run inv
  | transfer o covered metas signers ix hCpi post bounds policy scope dispatchRun run =>
    exact RecordLift.vault covered bounds policy scope run inv
  | revert metas signers ix hCpi policy code post run =>
    simpa only [executeChainTxnWithCpi, run] using
      (And.intro inv (AuthFrozen.refl w.progId w.dexKey c))

/-- Complete interleaved traces of all 21 Core LiveOps, reverts, ticks and external custody steps. -/
inductive Token2022ScopedTrace (w : TypedWorld) : AccountDb → AccountDb → Prop where
  | refl (c) : Token2022ScopedTrace w c c
  | step {c0 c1 c2} (pre : Token2022ScopedTrace w c0 c1)
      (next : Token2022ScopedStep w c1 c2) : Token2022ScopedTrace w c0 c2
  | tick {c0 c1 c2} (pre : Token2022ScopedTrace w c0 c1)
      (slotMono : c1.slot.toNat ≤ c2.slot.toNat) (same : c2.accts = c1.accts) :
      Token2022ScopedTrace w c0 c2
  | revert {c0 c1 : AccountDb} (pre : Token2022ScopedTrace w c0 c1)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (code : UInt64) (post : SvmState)
      (run : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c1 metas signers ix w.progId hCpi) = .err code post) :
      Token2022ScopedTrace w c0
        (executeChainTxnWithCpi c1 w.progId Core.dispatch metas signers ix hCpi)
  | initPortfolio {c0 c1 : AccountDb} (pre : Token2022ScopedTrace w c0 c1)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas signers ix)
      (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (present : ∀ k, c1.accts k = none → metaIsWritable metas k = false)
      (dispatchRun : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c1 metas signers ix w.progId hCpi) = .ok () post)
      (run : LiveOp.initPortfolio.handler ACC_MEM_LO
        (serializeTxWithCpi c1 metas signers ix w.progId hCpi) = .ok () post) :
      Token2022ScopedTrace w c0 (commitTx c1 metas signers post)
  | external {c0 c1 c2} (pre : Token2022ScopedTrace w c0 c1)
      (scope : Token2022ExternalScope w c1 c2) : Token2022ScopedTrace w c0 c2

theorem token2022_trace_preserves_globalInv (w : TypedWorld) {c0 cN : AccountDb}
    (tr : Token2022ScopedTrace w c0 cN)
    (h0 : TypedToken2022GlobalInvAt w.progId w.vaultKey c0 w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey cN w.dexKey ∧ w.Frozen c0 cN := by
  induction tr with
  | refl => exact ⟨h0, AuthFrozen.refl _ _ _⟩
  | step pre next ih =>
    obtain ⟨inv, frozen⟩ := token2022_step_preserves_globalInv next ih.1
    exact ⟨inv, ih.2.trans frozen⟩
  | tick pre slotMono same ih =>
    obtain ⟨inv, frozen⟩ := token2022_accts_eq_preserves_globalInv same ih.1
    exact ⟨inv, ih.2.trans frozen⟩
  | revert pre metas signers ix hCpi policy code post run ih =>
    simpa only [executeChainTxnWithCpi, run] using ih
  | initPortfolio pre metas signers ix hCpi post bounds policy present dispatchRun run ih =>
    obtain ⟨inv, frozen⟩ := token2022_initPortfolio_preserves_globalInv bounds present run ih.1
    exact ⟨inv, ih.2.trans frozen⟩
  | external pre scope ih =>
    obtain ⟨inv, frozen⟩ := token2022_external_preserves_globalInv scope ih.1
    exact ⟨inv, ih.2.trans frozen⟩

namespace NonVacuity

open LeanSVM.Verify.AgaveAuto
open Percolator.Verify.Token2022InitFixture
open Percolator.Verify.TypedGenesisReachable

/-- Replace one account without changing the slot or any other database entry. -/
def replaceAccount (c : Chain) (a : ChainAcct) : Chain :=
  { c with
    accts := fun k => if k = a.key then some a else c.accts k
    keysConsistent := by
      intro k a' found
      by_cases eq : k = a.key
      · simp only [eq, ↓reduceIte] at found
        exact (eq.trans (congrArg ChainAcct.key (Option.some.inj found))).symm
      · simp only [eq, ↓reduceIte] at found
        exact c.keysConsistent k a' found }

/-- A token-owned base account changes only its frozen-state byte. -/
@[irreducible] def thawAccount (a : ChainAcct) : ChainAcct :=
  { a with data := ⟨Array.ofFn fun j : Fin 165 => if j.val = 108 then 1 else byteArrayRead a.data j.val⟩ }

private theorem thaw_fields (a : ChainAcct) :
    (thawAccount a).data.size = 165 ∧ (thawAccount a).splState = 1 ∧
      (thawAccount a).splMint = a.splMint ∧ (thawAccount a).splOwner = a.splOwner ∧
      (thawAccount a).splDelegateOpt = a.splDelegateOpt ∧
      (thawAccount a).splDelegate = a.splDelegate ∧ (thawAccount a).splAmount = a.splAmount := by
  simp (config := {decide := true}) only [thawAccount, ChainAcct.splState, ChainAcct.splMint, ChainAcct.splOwner,
    ChainAcct.splDelegateOpt, ChainAcct.splDelegate, ChainAcct.splAmount,
    byteArrayReadPubkey, byteArrayReadU64, byteArrayReadU32, byteArrayRead, ByteArray.size,
        ByteArray.getElem_eq_getElem_data,
    Array.size_ofFn, Array.getElem_ofFn, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff,
    ↓reduceIte, dite_true, and_self]

private theorem thaw_token_rule (signers : List Pubkey) (permanent : Option Pubkey)
    (key : Pubkey) (a : ChainAcct) (init : a.isInitToken2022Base165) :
    Token2022AccountRule signers permanent false a (some {thawAccount a with key := key}) := by
  obtain ⟨size, state, mint, owner, delegate, delegated, amount⟩ := thaw_fields a
  have tokenOwner : (thawAccount a).owner = splToken2022ProgId := by
    unfold thawAccount
    exact init.1
  exact Or.inl ⟨{thawAccount a with key := key}, rfl,
    ⟨tokenOwner, size, Or.inl state⟩, mint, owner, delegate, delegated,
    Nat.le_of_eq (congrArg UInt64.toNat amount).symm⟩

private theorem replace_runtime {w : TypedWorld} {c : Chain} {ext : Pubkey} (a : ChainAcct)
    (oldOwner : ∀ old, c.accts a.key = some old → old.owner = ext)
    (newOwner : a.owner = ext ∨ ∀ i, i < a.data.size → byteArrayRead a.data i = 0)
    (notSpl : ext ≠ splTokenProgId) :
    AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c (replaceAccount c a) := by
  refine ⟨Nat.le_refl _, ?_, ?_, fun h => (notSpl h).elim⟩
  · intro k old found foreign
    by_cases eq : k = a.key
    · exact (foreign (oldOwner old (eq ▸ found))).elim
    · exact ⟨old.lamports, Nat.le_refl _, by simp only [replaceAccount, eq, ↓reduceIte, found]⟩
  · intro target k post different initial found owner i bound
    by_cases eq : k = a.key
    · simp only [replaceAccount, eq, ↓reduceIte] at found
      obtain rfl := Option.some.inj found
      rcases newOwner with own | zero
      · exact (different (owner.symm.trans own)).elim
      · exact zero i bound
    · simp only [replaceAccount, eq, ↓reduceIte] at found
      rcases initial with missing | ⟨old, before, notOwned⟩
      · cases missing.symm.trans found
      · cases before.symm.trans found
        exact (notOwned owner).elim

/-- Select the result state without forcing a closed handler during elaboration. -/
@[irreducible] def resultState (result : SvmStep Unit) (fallback : SvmState) : SvmState :=
  match result with
  | .ok _ t => t
  | .err _ _ => fallback

private theorem result_state_run {result : SvmStep Unit} {fallback : SvmState}
    (success : ∃ t, result = .ok () t) : result = .ok () (resultState result fallback) := by
  obtain ⟨t, run⟩ := success
  unfold resultState
  rw [run]

private theorem result_state_property {result : SvmStep Unit} {fallback : SvmState}
    {P : SvmState → Prop} (success : ∃ t, result = .ok () t ∧ P t) : P (resultState result fallback) := by
  obtain ⟨t, run, post⟩ := success
  unfold resultState
  rw [run]
  exact post

/-- The actual Test-92 handler result, used without choosing an abstract satisfying state. -/
def genesisPost : SvmState :=
  resultState (Core.SimpleOps.handleInitDex ACC_MEM_LO initial) initial

def genesis : Chain := commitTx chain metas [payerKey] genesisPost

def portfolioKey : Pubkey := ⟨99, 0, 0, 0⟩
def freezeKey : Pubkey := ⟨44, 0, 0, 0⟩
def portfolioAccount : ChainAcct :=
  { key := portfolioKey
    owner := concreteTypedWorld.progId
    lamports := 0
    data := ⟨Array.replicate portfolioLayout.totalSize.toNat 0⟩ }

def prepared : Chain := replaceAccount genesis portfolioAccount

def thawed : Chain :=
  replaceAccount prepared
    {thawAccount (prepared.acctOrEmpty concreteTypedWorld.vaultKey) with key := concreteTypedWorld.vaultKey}

def portfolioMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, false⟩, ⟨portfolioKey, true⟩, ⟨freezeKey, false⟩]

def portfolioInstruction : ByteArray := ⟨#[5]⟩

private theorem genesis_run :
    Core.SimpleOps.handleInitDex ACC_MEM_LO initial = .ok () genesisPost :=
  @result_state_run (Core.SimpleOps.handleInitDex ACC_MEM_LO initial) initial test92_handleInitDex_exists

private theorem dispatch_initDex {c metas signers ix p hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex) :
    Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      Core.SimpleOps.handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) := by
  have hByte := serializeTx_ix_byte c metas signers ix p bounds.2.2 (i := 0) nonempty
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at hByte
  rw [dispatch_eq_route (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p hCpi bounds).parseIxOnly_valid
    ((congrArg (1 ≤ ·) (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) bounds.2.2))).mpr nonempty)]
  exact congrArg (route · ACC_MEM_LO _) hByte

/-- The fixed Test-92 result is an actual initialized DEX transaction. -/
theorem genesis_step :
    Token2022InitDexStep concreteTypedWorld chain [payerKey] mintKey payerKey genesis :=
  .committed ⟨rfl, rfl, rfl, rfl⟩ Token2022FixtureGenesis.bounds Token2022FixtureGenesis.signerPolicy
    (List.mem_singleton_self _) (token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 _)
    (by decide) (by decide)
    ((dispatch_initDex test92_bounds (by decide) (by decide)).trans genesis_run)

/-- The fixed Test-92 result establishes the initial global invariant. -/
theorem genesis_inv :
    TypedToken2022GlobalInvAt concreteTypedWorld.progId concreteTypedWorld.vaultKey
      genesis concreteTypedWorld.dexKey :=
  (genesis_initDex_token2022_establishes_globalInv concreteTypedWorld
    Token2022FixtureGenesis.test92_clean_token2022_genesis genesis_step).1

private theorem genesis_fixture : FixturePost genesisPost :=
  @result_state_property (Core.SimpleOps.handleInitDex ACC_MEM_LO initial) initial FixturePost
    test92_handleInitDex_committed_exists

private theorem prepared_vault :
    prepared.acctOrEmpty concreteTypedWorld.vaultKey = genesis.acctOrEmpty concreteTypedWorld.vaultKey := by
  simp only [prepared, replaceAccount, Chain.acctOrEmpty, portfolioAccount,
    (by decide : concreteTypedWorld.vaultKey ≠ portfolioKey), ↓reduceIte]

/-- Explicit System-program allocation supplies the zeroed portfolio needed by Core. -/
theorem preparation_runtime :
    AgaveExternalIxStep systemProgId concreteTypedWorld.isOffCurve
      (fun k => k = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners genesis prepared := by
  apply replace_runtime
  · intro old found
    have eq := (acctOrEmpty_eq_of_lookup found).symm
    rw [eq]
    decide +kernel
  · right
    intro i bound
    simp only [portfolioAccount, ByteArray.size, Array.size_replicate] at bound
    simp only [portfolioAccount, byteArrayRead, ByteArray.size, Array.size_replicate,
      bound, dite_true, ByteArray.getElem_eq_getElem_data, Array.getElem_replicate]
  · decide

/-- The freeze authority authorizes a genuine frozen-to-initialized Token-2022 transition. -/
def thaw_scope : Token2022ExternalScope concreteTypedWorld prepared thawed := by
  obtain ⟨_, _, _, _, _, _, owner, _, mint, _, _, _, _, _⟩ := genesis_fixture
  have vaultOwner : (prepared.acctOrEmpty concreteTypedWorld.vaultKey).owner = splToken2022ProgId := by
    rw [prepared_vault]
    exact owner
  have vaultMint : (prepared.acctOrEmpty concreteTypedWorld.vaultKey).splMint = mintKey := by
    rw [prepared_vault]
    exact mint
  refine ⟨?_, [freezeKey], ?_, mintKey, ?_, ?_, mintPermanentDelegate prepared mintKey,
    rfl, false, rfl, ?_, ?_, ?_⟩
  · apply replace_runtime
    · intro old found
      exact (congrArg ChainAcct.owner (acctOrEmpty_eq_of_lookup found)).symm.trans vaultOwner
    · left
      unfold thawAccount
      exact vaultOwner
    · decide
  · intro key member prohibited
    obtain rfl := List.mem_singleton.mp member
    rcases prohibited with ⟨_, same⟩ | ⟨_, notAllowed⟩
    · exact (by decide : freezeKey ≠ concreteTypedWorld.vaultKey) same
    · apply notAllowed
      change freezeKey ≠ concreteTypedWorld.vaultKey
      decide
  · intro a found init
    exact (congrArg ChainAcct.splMint (acctOrEmpty_eq_of_lookup found)).symm.trans vaultMint
  · unfold supportedMint
    decide +kernel
  · intro a a' found init found' changed
    have authorization : byteArrayReadU32 (prepared.acctOrEmpty mintKey).data 46 = 1 ∧
        byteArrayReadPubkey (prepared.acctOrEmpty mintKey).data 50 ∈ [freezeKey] := by
      decide +kernel
    exact authorization
  · intro a found init
    have eq := acctOrEmpty_eq_of_lookup found
    have after : thawed.accts concreteTypedWorld.vaultKey =
        some {thawAccount a with key := concreteTypedWorld.vaultKey} := by
      simp only [thawed, replaceAccount, eq, ↓reduceIte]
    rw [after]
    exact thaw_token_rule _ _ _ a init
  · intro a found
    have mint : a.splMint = mintKey :=
      (congrArg ChainAcct.splMint (acctOrEmpty_eq_of_lookup found)).symm.trans vaultMint
    simp only [mint, thawed, replaceAccount, Chain.acctOrEmpty,
      (by decide : mintKey ≠ concreteTypedWorld.vaultKey), ↓reduceIte, and_self]

private theorem replace_other (c : Chain) (a : ChainAcct) (k : Pubkey) (different : k ≠ a.key) :
    (replaceAccount c a).acctOrEmpty k = c.acctOrEmpty k := by
  simp only [replaceAccount, Chain.acctOrEmpty, different, ↓reduceIte]

private theorem thawed_dex :
    thawed.acctOrEmpty concreteTypedWorld.dexKey = genesis.acctOrEmpty concreteTypedWorld.dexKey := by
  unfold thawed prepared
  rw [replace_other _ _ _ (by decide), replace_other _ _ _ (by decide)]

private theorem thawed_portfolio : thawed.acctOrEmpty portfolioKey = portfolioAccount := by
  unfold thawed
  rw [replace_other _ _ _ (by decide)]
  simp only [prepared, replaceAccount, Chain.acctOrEmpty, portfolioAccount, ↓reduceIte]

private theorem dex_size : (thawed.acctOrEmpty concreteTypedWorld.dexKey).data.size = Dex.size.toNat := by
  rw [thawed_dex]
  obtain ⟨d, _, found, typed, _⟩ := genesis_inv
  rw [acctOrEmpty_eq_of_lookup found]
  exact typed.2.1

private theorem portfolio_size : (thawed.acctOrEmpty portfolioKey).data.size = PflOff.size.toNat := by
  rw [thawed_portfolio]
  simp only [portfolioAccount, ByteArray.size, Array.size_replicate, portfolioLayout_totalSize]

private theorem owner_size : (thawed.acctOrEmpty freezeKey).data.size = 0 := by
  unfold thawed prepared
  rw [replace_other _ _ _ (by decide), replace_other _ _ _ (by decide)]
  unfold genesis Chain.acctOrEmpty
  rw [commitTx_not_writable_eq _ _ _ _ (by decide)]
  rfl

private theorem specs_size_bound (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey)
    (ms : List TxAccMeta) (seen : List Pubkey)
    (sizes : ∀ m ∈ ms, (c.acctOrEmpty m.key).data.size ≤ 1024) :
    totalAccsBytes (txAccSpecsAux c allMetas signers seen ms) ≤ ms.length * (1024 + 10343) := by
  induction ms generalizing seen with
  | nil => exact Nat.le_refl 0
  | cons m ms ih =>
    have rest := ih (m.key :: seen) (fun m hm => sizes m (List.mem_cons_of_mem _ hm))
    have consSize (a : SerializedAccSpec) (restSpecs : List SerializedAccSpec) :
        totalAccsBytes (a :: restSpecs) = a.stride.toNat + totalAccsBytes restSpecs := rfl
    unfold txAccSpecsAux
    dsimp only
    rw [consSize, List.length_cons, Nat.succ_mul]
    cases findKeyIdx m.key seen.reverse with
    | some j =>
      change (8 : UInt64).toNat + _ ≤ _
      have eight : (8 : UInt64).toNat = 8 := rfl
      rw [eight]
      omega
    | none =>
      have sz := sizes m (List.mem_cons_self ..)
      have word : (UInt64.ofNat (c.acctOrEmpty m.key).data.size).toNat = (c.acctOrEmpty m.key).data.size := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have stride := (accStride_bounds (UInt64.ofNat (c.acctOrEmpty m.key).data.size) (by
        rw [word]
        change _ + 10343 < 2 ^ 64
        omega)).2
      rw [word] at stride
      change (((UInt64.ofNat (c.acctOrEmpty m.key).data.size) + ABI.accStrideRoundAdd) &&&
        ABI.align8Mask).toNat + _ ≤ _
      change _ ≤ (c.acctOrEmpty m.key).data.size + 10343 at stride
      omega

private theorem bounds_of_sizes (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (length : metas.length ≤ 255) (ixSize : ix.size ≤ 1232)
    (sizes : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size ≤ 1024) : AgaveTxBounds c metas signers ix := by
  have total := specs_size_bound c metas signers metas [] sizes
  have totalBound := Nat.mul_le_mul_right (1024 + 10343) length
  refine ⟨length, fun m hm => ?_, ?_⟩
  · have bound := sizes m hm
    change _ + 10343 < 2 ^ 64
    omega
  · dsimp only [txAccSpecs]
    generalize eq : totalAccsBytes (txAccSpecsAux c metas signers [] metas) = n at total ⊢
    have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    rw [lo]
    omega

private theorem portfolio_bounds : AgaveTxBounds thawed portfolioMetas [freezeKey] portfolioInstruction := by
  apply bounds_of_sizes _ _ _ _ (by decide) (by decide)
  intro m member
  simp only [portfolioMetas, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · rw [dex_size]
    decide
  · rw [portfolio_size]
    decide
  · rw [owner_size]
    decide

private theorem initPortfolio_exists {c metas signers ix pid hCpi}
    (b : TxSlotBundle c metas signers ix pid 3) (nd : ∀ i, b.nonDup i = true)
    (dex : IsDexAcct pid (b.acct 0))
    (owner : (b.acct 1).owner = pid) (size : (b.acct 1).data.size = PflOff.size.toNat)
    (magic : byteArrayReadU32 (b.acct 1).data 0 = 0)
    (writable : metaIsWritable metas (b.key 1) = true) (signer : b.key 2 ∈ signers) :
    ∃ t, Core.SimpleOps.handleInitPortfolio ACC_MEM_LO (b.sPreCpi hCpi) = .ok () t := by
  let s := b.sPreCpi hCpi
  have facts (i : Fin 3) := ConstructiveChainAuto.slotFacts b i.isLt (nd i)
  have parse : Input.parse3 ACC_MEM_LO s =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, TxBuilderAuto.ixSlice b, b.progIdPtr) s :=
    (b.validInputWithCpi hCpi).parse3_valid (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen)
  have dup (j : Nat) (hj : j < 3) : AccountView.requireNonDup (b.slotPtr j) PErr.aliasedAccounts s = .ok () s :=
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨(facts ⟨j, hj⟩).marker, rfl⟩
  have unpack3run : unpack3 ACC_MEM_LO PErr.aliasedAccounts s =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, TxBuilderAuto.ixSlice b, b.progIdPtr) s := by
    simp only [unpack3, Input.parseStrict3, Bind.bind, SolanaM.bind, parse, dup, Nat.reduceLT]
    rfl
  have signRun : checkSigner (b.slotPtr 2) Err.missingRequiredSignature s = .ok () s :=
    (requireSigner_ok_iff ..).mpr ⟨(facts 2).signer.mpr signer, rfl⟩
  have unpack : Percolator.TypedAccounts.Lifecycle.InitPortfolioAccs.unpack ACC_MEM_LO s =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, TxBuilderAuto.ixSlice b, b.progIdPtr) s := by
    simp only [Percolator.TypedAccounts.Lifecycle.InitPortfolioAccs.unpack, Bind.bind,
      SolanaM.bind, unpack3run, signRun]
    rfl
  have ownRun (i : Fin 3) (len : UInt64) (own : (b.acct i).owner = pid)
      (sz : (b.acct i).data.size = len.toNat) :
      checkOwned (b.slotPtr i.val) b.progIdPtr len s = .ok () s := by
    have ownRead : readPubkey s (AccountView.ownerPtr (b.slotPtr i.val)) = readPubkey s b.progIdPtr := by
      dsimp only [s]
      rw [b.sPreCpi_readPubkey hCpi, b.sPreCpi_readPubkey hCpi]
      exact (facts i).owner.trans (own.trans b.lift_progId.symm)
    have lenRead : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = len := by
      dsimp only [s]
      rw [b.sPreCpi_readU64 hCpi, (facts i).dataLen, sz, UInt64.ofNat_toNat]
    exact (TxForward.fwd_checkOwned _ _ _ s ownRead lenRead).run
  have magicRun (i : Fin 3) (sz : 4 ≤ (b.acct i).data.size) (value : UInt32)
      (hm : byteArrayReadU32 (b.acct i).data 0 = value) (err : UInt64) :
      checkMagic (b.slotPtr i.val) value err s = .ok () s := by
    have read : s.readU32 (AccountView.dataPtr (b.slotPtr i.val)) = value := by
      dsimp only [s]
      rw [b.sPreCpi_readU32 hCpi]
      have pre : b.sPre.readU32 (AccountView.dataPtr (b.slotPtr i.val)) =
          byteArrayReadU32 (b.acct i).data 0 := by
        simpa only [UInt64.add_zero, UInt64.toNat_zero, Fin.eta] using (facts i).readU32 0 sz
      exact pre.trans hm
    exact (TxForward.fwd_checkMagic _ _ _ s read).run
  have dexOwned : checkOwned (b.slotPtr 0) b.progIdPtr Dex.size s = .ok () s :=
    ownRun 0 Dex.size dex.1 dex.2.1
  have pflOwned : checkOwned (b.slotPtr 1) b.progIdPtr PflOff.size s = .ok () s :=
    ownRun 1 PflOff.size owner size
  have dexMagic : checkMagic (b.slotPtr 0) MAGIC_DEX PErr.invalidMagic s = .ok () s :=
    magicRun 0 (dex.2.1 ▸ by decide) MAGIC_DEX dex.2.2 PErr.invalidMagic
  have checkD : checkOwnedMagic (b.slotPtr 0) b.progIdPtr Dex.size MAGIC_DEX PErr.invalidMagic s = .ok () s :=
    (bind_ok_iff ..).mpr ⟨(), s, dexOwned, dexMagic⟩
  have writeRun : AccountView.requireWritable (b.slotPtr 1) Err.invalidAccountData s = .ok () s :=
    (requireWritable_ok_iff ..).mpr ⟨(facts 1).writable.mpr writable, rfl⟩
  have uninit : checkUninitErr (b.slotPtr 1) Err.accountAlreadyInitialized s = .ok () s := by
    change checkMagic (b.slotPtr 1) 0 Err.accountAlreadyInitialized s = .ok () s
    exact magicRun 1 (size ▸ by decide) 0 magic Err.accountAlreadyInitialized
  have fresh : (do
      AccountView.requireWritable (b.slotPtr 1)
      checkOwned (b.slotPtr 1) b.progIdPtr PflOff.size
      checkUninitErr (b.slotPtr 1)) s = .ok () s :=
    (bind_ok_iff ..).mpr ⟨(), s, writeRun, (bind_ok_iff ..).mpr ⟨(), s, pflOwned, uninit⟩⟩
  have endBound : (b.dataPtr 1).toNat + (PflOff.size >>> 3).toNat * 8 < 2 ^ 64 := by
    have fit := (facts 1).fits
    change (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at fit
    have ptr : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := dataPtr_toNat_of_lt (by omega)
    rw [ptr]
    have count : (PflOff.size >>> 3).toNat * 8 = PflOff.size.toNat := by decide
    rw [count]
    rw [size] at fit
    omega
  obtain ⟨value, t0, zero, _⟩ := (ExecAuto.exec_zeroWords (b.dataPtr 1) 0 (PflOff.size >>> 3) s
    (by simpa only [UInt64.toNat_zero, Nat.add_zero] using endBound)).toExecOk
  cases value
  have setTotal (t : SvmState) : ∃ t', PortfolioHeader.set_magic (b.dataPtr 1) MAGIC_PORTFOLIO t = .ok () t' :=
    ⟨_, rfl⟩
  have load (p : Ptr) (t : SvmState) : ExecAuto.ExecOk (rawLoadU64 p) t (fun _ _ => True) :=
    ⟨_, _, rfl, True.intro⟩
  have store (p v : UInt64) (t : SvmState) : ExecAuto.ExecOk (rawStoreU64 p v) t (fun _ _ => True) :=
    ⟨_, _, rfl, True.intro⟩
  have copyTotal (dst src : Ptr) (t : SvmState) : ∃ t', pubkeyCopy dst src t = .ok () t' := by
    have execution : ExecAuto.ExecOk (pubkeyCopy dst src) t (fun _ _ => True) := by
      unfold pubkeyCopy
      apply ExecAuto.ExecOk.bind (load src t)
      intro w0 u0 _
      apply ExecAuto.ExecOk.bind (store dst w0 u0)
      intro _ u1 _
      apply ExecAuto.ExecOk.bind (load (src + 8) u1)
      intro w1 u2 _
      apply ExecAuto.ExecOk.bind (store (dst + 8) w1 u2)
      intro _ u3 _
      apply ExecAuto.ExecOk.bind (load (src + 16) u3)
      intro w2 u4 _
      apply ExecAuto.ExecOk.bind (store (dst + 16) w2 u4)
      intro _ u5 _
      apply ExecAuto.ExecOk.bind (load (src + 24) u5)
      intro w3 u6 _
      exact store (dst + 24) w3 u6
    obtain ⟨value, t', run, _⟩ := execution
    cases value
    exact ⟨t', run⟩
  obtain ⟨t1, set⟩ := setTotal t0
  obtain ⟨t2, copyDex⟩ := copyTotal (b.dataPtr 1 + PortfolioHeader.dexOff) (AccountView.keyPtr (b.slotPtr 0)) t1
  obtain ⟨t3, copyOwner⟩ := copyTotal (b.dataPtr 1 + PortfolioHeader.ownerOff) (AccountView.keyPtr (b.slotPtr 2)) t2
  refine ⟨t3, ?_⟩
  change Core.SimpleOps.handleInitPortfolio ACC_MEM_LO s = .ok () t3
  unfold Core.SimpleOps.handleInitPortfolio
  apply (bind_ok_iff ..).mpr
  refine ⟨_, s, unpack, ?_⟩
  apply (bind_ok_iff ..).mpr
  refine ⟨(), s, checkD, ?_⟩
  apply (bind_ok_iff ..).mpr
  refine ⟨(), s, fresh, ?_⟩
  apply (bind_ok_iff ..).mpr
  refine ⟨(), t0, zero, ?_⟩
  apply (bind_ok_iff ..).mpr
  refine ⟨(), t1, set, ?_⟩
  apply (bind_ok_iff ..).mpr
  exact ⟨(), t2, copyDex, copyOwner⟩

/-- This is the executed dispatcher, including the real committed genesis and the thaw. -/
def portfolioResult : SvmStep Unit :=
  Core.dispatch ACC_MEM_LO
    (serializeTxWithCpi thawed portfolioMetas [freezeKey] portfolioInstruction
      concreteTypedWorld.progId token2022CpiHandler)

def portfolioPost : SvmState := resultState portfolioResult initial

private theorem dispatch_initPortfolio {c metas signers ix p hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initPortfolio) :
    Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      Core.SimpleOps.handleInitPortfolio ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) := by
  have hByte := serializeTx_ix_byte c metas signers ix p bounds.2.2 (i := 0) nonempty
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at hByte
  rw [dispatch_eq_route (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p hCpi bounds).parseIxOnly_valid
    ((congrArg (1 ≤ ·) (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) bounds.2.2))).mpr nonempty)]
  exact congrArg (route · ACC_MEM_LO _) hByte


private theorem zero_bytes_read (n j : Nat) (bound : j < n) :
    byteArrayRead ⟨Array.replicate n (0 : UInt8)⟩ j = 0 := by
  simp only [byteArrayRead, ByteArray.size, Array.size_replicate, bound, dite_true,
    ByteArray.getElem_eq_getElem_data, Array.getElem_replicate]

private theorem zero_bytes_magic (n : Nat) (large : 4 ≤ n) :
    byteArrayReadU32 ⟨Array.replicate n (0 : UInt8)⟩ 0 = 0 := by
  unfold byteArrayReadU32
  rw [zero_bytes_read n 0 (by omega), zero_bytes_read n 1 (by omega),
    zero_bytes_read n 2 (by omega), zero_bytes_read n 3 (by omega)]
  rfl

private theorem portfolio_handler_exists :
    ∃ t, Core.SimpleOps.handleInitPortfolio ACC_MEM_LO
      (serializeTxWithCpi thawed portfolioMetas [freezeKey] portfolioInstruction
        concreteTypedWorld.progId token2022CpiHandler) = .ok () t := by
  let b : TxSlotBundle thawed portfolioMetas [freezeKey] portfolioInstruction concreteTypedWorld.progId 3 :=
    { hB := portfolio_bounds
      hLen := by decide
      hNonDup := by
        intro i _
        obtain ⟨i, hi⟩ := i
        have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases cases with rfl | rfl | rfl
        all_goals exact of_decide_eq_true rfl }
  have typed : IsDexAcct concreteTypedWorld.progId (b.acct 0) := by
    change IsDexAcct concreteTypedWorld.progId (thawed.acctOrEmpty concreteTypedWorld.dexKey)
    rw [thawed_dex]
    obtain ⟨d, _, found, typed, _⟩ := genesis_inv
    rw [acctOrEmpty_eq_of_lookup found]
    exact typed
  have portfolio : b.acct 1 = portfolioAccount := thawed_portfolio
  apply initPortfolio_exists (hCpi := token2022CpiHandler) b (fun _ => rfl) typed
  · rw [portfolio]
    rfl
  · rw [portfolio]
    simp only [portfolioAccount, ByteArray.size, Array.size_replicate, portfolioLayout_totalSize]
  · rw [portfolio]
    exact zero_bytes_magic portfolioLayout.totalSize.toNat (by decide)
  · decide
  · decide

private theorem portfolio_executes : portfolioResult = .ok () portfolioPost := by
  have success : ∃ t, portfolioResult = .ok () t := by
    obtain ⟨t, run⟩ := portfolio_handler_exists
    exact ⟨t, (dispatch_initPortfolio portfolio_bounds (by decide) (by decide)).trans run⟩
  exact @result_state_run portfolioResult initial success

private theorem portfolio_present :
    ∀ k, thawed.accts k = none → metaIsWritable portfolioMetas k = false := by
  intro k missing
  by_cases same : k = portfolioKey
  · subst k
    have found : thawed.accts portfolioKey = some portfolioAccount := by
      simp [thawed, prepared, replaceAccount, portfolioAccount,
        show portfolioKey ≠ concreteTypedWorld.vaultKey by decide]
    cases missing.symm.trans found
  · simp [metaIsWritable, portfolioMetas, Ne.symm same]
/-- Concrete non-vacuity: real Test-92 genesis, System allocation, authorized thaw, and executed Core.
    The successful portfolio transaction is part of the same interleaved invariant-preserving trace. -/
theorem test92_genesis_thaw_core_witness :
    ∃ cN,
      cN = commitTx thawed portfolioMetas [freezeKey] portfolioPost ∧
      Token2022InitDexStep concreteTypedWorld chain [payerKey] mintKey payerKey genesis ∧
      Token2022ScopedStep concreteTypedWorld genesis prepared ∧
      Token2022ScopedStep concreteTypedWorld prepared thawed ∧
      Token2022ScopedStep concreteTypedWorld thawed cN ∧
      Token2022ScopedTrace concreteTypedWorld genesis cN ∧
      (prepared.acctOrEmpty concreteTypedWorld.vaultKey).splState = 2 ∧
      (thawed.acctOrEmpty concreteTypedWorld.vaultKey).splState = 1 ∧
      Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi thawed portfolioMetas [freezeKey] portfolioInstruction
          concreteTypedWorld.progId token2022CpiHandler) = .ok () portfolioPost ∧
      TypedToken2022GlobalInvAt concreteTypedWorld.progId concreteTypedWorld.vaultKey cN
        concreteTypedWorld.dexKey ∧ concreteTypedWorld.Frozen genesis cN := by
  have allocStep : Token2022ScopedStep concreteTypedWorld genesis prepared :=
    .foreign systemProgId (by decide) (by decide) preparation_runtime
  have thawStep : Token2022ScopedStep concreteTypedWorld prepared thawed :=
    .external thaw_scope
  have handlerRun := (dispatch_initPortfolio portfolio_bounds (by decide) (by decide)).symm.trans portfolio_executes
  have coreStep : Token2022ScopedStep concreteTypedWorld thawed
      (commitTx thawed portfolioMetas [freezeKey] portfolioPost) :=
    .core .initPortfolio (by simp) portfolioMetas [freezeKey] portfolioInstruction token2022CpiHandler portfolioPost
      portfolio_bounds (token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 _) portfolio_present
      portfolio_executes handlerRun
  have preparation : Token2022ScopedTrace concreteTypedWorld genesis prepared :=
    .step (.refl _) allocStep
  have thawTrace := preparation.external thaw_scope
  have trace : Token2022ScopedTrace concreteTypedWorld genesis
      (commitTx thawed portfolioMetas [freezeKey] portfolioPost) :=
    .initPortfolio thawTrace portfolioMetas [freezeKey] portfolioInstruction token2022CpiHandler portfolioPost
      portfolio_bounds (token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 _) portfolio_present
      portfolio_executes handlerRun
  have frozenState := genesis_fixture.2.2.2.2.2.2.2.2.2.2.2.2.2
  have states : (prepared.acctOrEmpty concreteTypedWorld.vaultKey).splState = 2 ∧
      (thawed.acctOrEmpty concreteTypedWorld.vaultKey).splState = 1 := by
    refine ⟨?_, ?_⟩
    · rw [prepared_vault]
      exact frozenState
    · simpa only [thawed, replaceAccount, Chain.acctOrEmpty, ↓reduceIte, ChainAcct.splState] using
        (thaw_fields (prepared.acctOrEmpty concreteTypedWorld.vaultKey)).2.1
  exact ⟨_, rfl, genesis_step, allocStep, thawStep, coreStep, trace, states.1, states.2, portfolio_executes,
    token2022_trace_preserves_globalInv concreteTypedWorld trace genesis_inv⟩

end NonVacuity

end Percolator.Verify.TypedToken2022Chain

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedToken2022Chain."
