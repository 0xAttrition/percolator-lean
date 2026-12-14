import Percolator.Verify.TypedVaultLpNavMath
import Percolator.Verify.TypedOpenOwnerScopedNi

/-!
Core commit-frame helpers and Insurance/Reward/Deposit Core CPI deltas (Issue #131).

Proves directly from compiled Core handlers (zero assumed frame predicates) that:
1. `handleDepositCollateral` yields either stutter or exact `PositiveCollateralDelta` (even when
   `vaultAuthPda ∈ signers`), preserving every foreign-owned account (`vaultProgId`).
2. All five Core CPIs invoked by `InsuranceModule` and `RewardModule` (`depositInsurance`,
   `withdrawInsurance`, `claimReward`, `depositBuffer`, `withdrawBuffer`) preserve both
   `OpenPortfolioAt` and every foreign-owned account byte-for-byte.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpCoreFrame

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultSpecs Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedVaultLpNavMath

/-- Exact collateral-debit rule on an open portfolio (dual to `PositiveCollateralDelta`). -/
def NegativeCollateralDelta (before after : ChainAcct) (amount : UInt64) : Prop :=
  0 < amount.toNat ∧ amount.toNat ≤ (pflOf before).capital.toNat ∧
  after.owner = before.owner ∧ after.data.size = before.data.size ∧
  pflOf after = { pflOf before with capital := (pflOf before).capital - amount } ∧
  (pflOf after).capital.toNat = (pflOf before).capital.toNat - amount.toNat ∧
  (∀ j : Fin 8, legOf after j = legOf before j) ∧
  (pflOf after).totalIm.toNat ≤ (pflOf after).capital.toNat + (pflOf after).totalLockedMm.toNat

/-- Exact one-shot matcher-context binding rule (only `matcherCtx` changes). -/
def MatcherBindDelta (before after : ChainAcct) (newCtx : Pubkey) : Prop :=
  after.owner = before.owner ∧ after.data.size = before.data.size ∧
  pflOf after = { pflOf before with matcherCtx := newCtx } ∧
  ∀ j : Fin 8, legOf after j = legOf before j

theorem OpenPortfolioAt.of_negativeCollateralDelta {p d o k : Pubkey} {c post : AccountDb}
    {before after : ChainAcct} {amount : UInt64}
    (portfolio : OpenPortfolioAt p d o c k) (lookup : c.accts k = some before)
    (committed : post.accts k = some after) (debit : NegativeCollateralDelta before after amount) :
    OpenPortfolioAt p d o post k ∧
    (pflOf after).matcherCtx = (pflOf before).matcherCtx ∧
    VaultRealizedEquity after = VaultRealizedEquity before - amount.toNat := by
  obtain ⟨a, old, live, dex, owner⟩ := portfolio
  cases Option.some.inj (old.symm.trans lookup)
  obtain ⟨_, hLe, hOwn, hSz, hHdr, hCap, _, _⟩ := debit
  have hLock : (pflOf after).totalLockedMm = (pflOf before).totalLockedMm := by
    rw [hHdr]
  have hCtx : (pflOf after).matcherCtx = (pflOf before).matcherCtx := by
    rw [hHdr]
  refine ⟨⟨after, committed, ⟨hOwn.trans live.1, hSz.trans live.2.1,
    (congrArg PortfolioHeader.magic hHdr).trans live.2.2⟩,
    (congrArg PortfolioHeader.dex hHdr).trans dex,
    (congrArg PortfolioHeader.owner hHdr).trans owner⟩, hCtx, ?_⟩
  unfold VaultRealizedEquity
  rw [hCap, hLock]
  omega

theorem OpenPortfolioAt.of_matcherBindDelta {p d o k newCtx : Pubkey} {c post : AccountDb}
    {before after : ChainAcct}
    (portfolio : OpenPortfolioAt p d o c k) (lookup : c.accts k = some before)
    (committed : post.accts k = some after) (bind : MatcherBindDelta before after newCtx) :
    OpenPortfolioAt p d o post k ∧
    VaultRealizedEquity after = VaultRealizedEquity before := by
  obtain ⟨a, old, live, dex, owner⟩ := portfolio
  cases Option.some.inj (old.symm.trans lookup)
  obtain ⟨hOwn, hSz, hHdr, _⟩ := bind
  refine ⟨⟨after, committed, ⟨hOwn.trans live.1, hSz.trans live.2.1,
    (congrArg PortfolioHeader.magic hHdr).trans live.2.2⟩,
    (congrArg PortfolioHeader.dex hHdr).trans dex,
    (congrArg PortfolioHeader.owner hHdr).trans owner⟩, ?_⟩
  unfold VaultRealizedEquity
  rw [hHdr]

/-- Any account absent from `dirty` slots whose memory agrees with `b.sPre` commits unchanged. -/
theorem commit_stutter_of_dirty_slots {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {pid key : Pubkey} {n : Nat} {post : SvmState}
    (b : TxSlotBundle c metas signers ix pid n) {dirty : List (Fin n)}
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtySlots (dirty.map Fin.val) x → post.mem x = b.sPre.mem x)
    (clean : ∀ i ∈ dirty, key ≠ b.key i) {before : ChainAcct} (lookup : c.accts key = some before) :
    (commitTx c metas signers post).accts key = some before := by
  apply commitTx_acct_unchanged_of_mem_agree c metas signers ix pid post key before b.hB lookup
  intro j hj same nd _ x hx
  have info := serializeTx_slot_info c metas signers ix pid b.hB hj nd
  have original : c.acctOrEmpty (metas[j]'hj).key = before :=
    AgaveAuto.acctOrEmpty_eq_of_lookup (same ▸ lookup)
  have bound := info.2.1
  rw [original] at bound
  have off : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 :=
    u64_add_toNat_noWrap (by
      change (b.slotPtr j).toNat + 40 < 2 ^ 64
      change (b.slotPtr j).toNat + 88 + before.data.size + _ < 2 ^ 64 at bound
      omega)
  have inside : inSlotFull (b.slotPtr j) before.data.size x := by
    change inSpanNat (b.slotPtr j + 40) (48 + before.data.size) x at hx
    unfold inSpanNat at hx
    unfold inSlotFull inSpanNat
    rw [off] at hx
    omega
  apply frame x (Nat.le_trans info.1 inside.1)
  rintro ⟨i, member, ndi, hit⟩
  obtain ⟨k, hk, eq⟩ := List.mem_map.mp member
  have sameIndex : k = i := Fin.ext eq
  subst k
  have ne : i.val ≠ j := by
    intro eq
    apply clean i hk
    apply Eq.symm
    change (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key = key
    simpa only [eq] using same
  exact inSlotFull_disjoint_of_ne c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) hj ne (b.hNonDup i ndi) nd (original ▸ inside) hit

/-- Any account outside the four dirty slots of a classic-SPL Core vault op is untouched. -/
theorem core_vault_clean_key {α : Type} {codec : TypedStructCodec α}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid key : Pubkey} {before : ChainAcct} {post : SvmState}
    {b : TxSlotBundle c metas signers ix pid 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {su : α → α}
    (pg : PostGen codec b src dst mint amount du su defaultCpiHandler post)
    (hTok1 : b.key 6 = splTokenProgId) (lookup : c.accts key = some before)
    (hNe0 : key ≠ b.key 0) (hNe1 : key ≠ b.key 1)
    (hNeSrc : key ≠ b.key src) (hNeDst : key ≠ b.key dst) :
    (commitTx c metas signers post).accts key = some before := by
  have _ := pg.spl hTok1
  refine commit_stutter_of_dirty_slots b (dirty := [0, 1, src, dst]) ?_ ?_ lookup
  · intro x hLo hOut
    apply pg.frameSlots x hLo
    intro hit
    apply hOut
    rcases hit with hD | ⟨i, hm, nd, hIn⟩
    · obtain ⟨i, hm, nd, hIn⟩ := b.inDirtyDataSlots_sub_inDirtySlots hD
      exact ⟨i, by simpa using List.mem_append_left [src.val, dst.val] hm, nd, hIn⟩
    · exact ⟨i, by simpa using List.mem_append_right [0, 1] hm, nd, hIn⟩
  · intro i hm
    rcases (by simpa using hm : i = 0 ∨ i = 1 ∨ i = src ∨ i = dst) with rfl | rfl | rfl | rfl
    · exact hNe0
    · exact hNe1
    · exact hNeSrc
    · exact hNeDst

/-- Classic-SPL `handleDepositCollateral` (for ANY `signers`, including `vaultAuthPda`) yields
either stutter or exact `PositiveCollateralDelta`, preserving `OpenPortfolioAt` and every
foreign-owned account (`foreignProg ≠ w.progId`, `foreignProg ≠ splTokenProgId`). -/
theorem core_depositCollateral_signed_delta {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (hTok : ∀ b : TxSlotBundle c metas signers ix w.progId 7, b.key 6 = splTokenProgId)
    (run : handleDepositCollateral ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      (((¬ ∀ b : TxSlotBundle c metas signers ix w.progId 7, pKey = b.key 1) ∧ after = pre) ∨
        PositiveCollateralDelta pre after (byteArrayReadU64 ix 1)) ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
      ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
        foreignProg ≠ w.progId → foreignProg ≠ splTokenProgId →
        c.accts fk = some fa → fa.owner = foreignProg →
        (commitTx c metas signers post).accts fk = some fa := by
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave w.progId
  obtain ⟨b, _, hPos, _, _, preG, res, legs, hNoWrap⟩ :=
    handleDepositCollateral_complete_noWrap bounds hPol w.hProgNe2022 run
  have hTok1 := hTok b
  have hSpl := res.1.spl hTok1
  have hForeign : ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
      foreignProg ≠ w.progId → foreignProg ≠ splTokenProgId →
      c.accts fk = some fa → fa.owner = foreignProg →
      (commitTx c metas signers post).accts fk = some fa := by
    intro fp fk fa hNeCore hNeSpl hFk hOwn
    refine core_vault_clean_key res.1 hTok1 hFk ?_ ?_ ?_ ?_
    · intro hEq
      have hRead : b.acct 0 = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
      exact hNeCore (hOwn.symm.trans (hRead ▸ preG.dexOwner))
    · intro hEq
      have hRead : b.acct 1 = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
      exact hNeCore (hOwn.symm.trans (hRead ▸ preG.stOwner))
    · intro hEq
      have hRead : b.acct 3 = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
      exact hNeSpl (hOwn.symm.trans (hRead ▸ hSpl.srcOwner))
    · intro hEq
      have hRead : b.acct 5 = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
      exact hNeSpl (hOwn.symm.trans (hRead ▸ hSpl.dstOwner))
  by_cases hHit : pKey = b.key 1
  · obtain ⟨after, hCom, hOwn, hSz, hHdr⟩ := res.1.stateCommit
    change pflOf after = { pflOf (b.acct 1) with
      capital := (pflOf (b.acct 1)).capital + byteArrayReadU64 ix 1 } at hHdr
    obtain ⟨after', hCom', hLegs⟩ := legs
    have hSame : after = after' := Option.some.inj (hCom.symm.trans hCom')
    have hPreEq : b.acct 1 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hHit, lookup]
    rw [← hHit] at hCom
    rw [hPreEq] at hOwn hSz hHdr hNoWrap
    have hCred : PositiveCollateralDelta pre after (byteArrayReadU64 ix 1) := by
      refine ⟨UInt64.lt_iff_toNat_lt.mp hPos, hOwn, hSz, hHdr, ?_, fun j => ?_⟩
      · rw [hHdr]
        exact MathAuto.toNat_add_eq hNoWrap
      · rw [hSame, ← hPreEq]
        exact hLegs j j.isLt
    exact ⟨after, hCom, Or.inr hCred,
      OpenPortfolioAt.of_positiveCollateralDelta portfolio lookup hCom hCred, hForeign⟩
  · obtain ⟨a, old, live, hDex, hOwnP⟩ := portfolio
    cases Option.some.inj (old.symm.trans lookup)
    have hClean : (commitTx c metas signers post).accts pKey = some pre := by
      refine core_vault_clean_key res.1 hTok1 lookup ?_ hHit ?_ ?_
      · intro hEq
        have hRead : b.acct 0 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, lookup]
        exact (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat)
          ((preG.dexSize.symm.trans (congrArg (fun x => x.data.size) hRead)).trans live.2.1)
      · intro hEq
        have hRead : b.acct 3 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, lookup]
        exact (by decide : (165 : Nat) ≠ portfolioLayout.totalSize.toNat)
          ((hSpl.srcSize.symm.trans (congrArg (fun x => x.data.size) hRead)).trans live.2.1)
      · intro hEq
        have hRead : b.acct 5 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, lookup]
        exact (by decide : (165 : Nat) ≠ portfolioLayout.totalSize.toNat)
          ((hSpl.dstSize.symm.trans (congrArg (fun x => x.data.size) hRead)).trans live.2.1)
    exact ⟨pre, hClean, Or.inl ⟨fun h => hHit (h b), rfl⟩, ⟨pre, hClean, live, hDex, hOwnP⟩, hForeign⟩

/-- Helper for market-level Core ops (`deposit/withdraw Insurance/Buffer`, `claimReward`):
preserves any `OpenPortfolioAt` AND any `foreignProg`-owned account byte-for-byte. -/
theorem core_market_vault_op_preserves {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {mu : Market → Market}
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre)
    (preG : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (pg : PostGen (svm_codec Market) b src dst mint amount du mu defaultCpiHandler post)
    (hTok1 : b.key 6 = splTokenProgId) :
    (commitTx c metas signers post).accts pKey = some pre ∧
    OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
    ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
      foreignProg ≠ w.progId → foreignProg ≠ splTokenProgId →
      c.accts fk = some fa → fa.owner = foreignProg →
      (commitTx c metas signers post).accts fk = some fa := by
  have hSpl := pg.spl hTok1
  obtain ⟨a, old, live, hDex, hOwnP⟩ := portfolio
  cases Option.some.inj (old.symm.trans lookup)
  have hPfl : (commitTx c metas signers post).accts pKey = some pre := by
    refine core_vault_clean_key pg hTok1 lookup ?_ ?_ ?_ ?_
    · intro hEq
      have hRead : b.acct 0 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, lookup]
      exact (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat)
        ((preG.dexSize.symm.trans (congrArg (fun x => x.data.size) hRead)).trans live.2.1)
    · intro hEq
      have hRead : b.acct 1 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, lookup]
      exact (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat)
        ((preG.stSize.symm.trans (congrArg (fun x => x.data.size) hRead)).trans live.2.1)
    · intro hEq
      have hRead : b.acct src = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, lookup]
      exact (by decide : (165 : Nat) ≠ portfolioLayout.totalSize.toNat)
        ((hSpl.srcSize.symm.trans (congrArg (fun x => x.data.size) hRead)).trans live.2.1)
    · intro hEq
      have hRead : b.acct dst = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, lookup]
      exact (by decide : (165 : Nat) ≠ portfolioLayout.totalSize.toNat)
        ((hSpl.dstSize.symm.trans (congrArg (fun x => x.data.size) hRead)).trans live.2.1)
  refine ⟨hPfl, ⟨pre, hPfl, live, hDex, hOwnP⟩, ?_⟩
  intro fp fk fa hNeCore hNeSpl hFk hOwn
  refine core_vault_clean_key pg hTok1 hFk ?_ ?_ ?_ ?_
  · intro hEq
    have hRead : b.acct 0 = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
    exact hNeCore (hOwn.symm.trans (hRead ▸ preG.dexOwner))
  · intro hEq
    have hRead : b.acct 1 = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
    exact hNeCore (hOwn.symm.trans (hRead ▸ preG.stOwner))
  · intro hEq
    have hRead : b.acct src = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
    exact hNeSpl (hOwn.symm.trans (hRead ▸ hSpl.srcOwner))
  · intro hEq
    have hRead : b.acct dst = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
    exact hNeSpl (hOwn.symm.trans (hRead ▸ hSpl.dstOwner))

#print axioms OpenPortfolioAt.of_negativeCollateralDelta
#print axioms OpenPortfolioAt.of_matcherBindDelta
#print axioms commit_stutter_of_dirty_slots
#print axioms core_vault_clean_key
#print axioms core_depositCollateral_signed_delta
#print axioms core_market_vault_op_preserves

end Percolator.Verify.TypedVaultLpCoreFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpCoreFrame."
