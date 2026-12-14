import Percolator.Verify.TypedVaultLpCoreFrame

/-!
Compiled Core CPI deltas for `PercolatorVault`, `InsuranceModule`, and `RewardModule` (Issue #131).

Explicitly models the `vaultAuthPda`-signed LP-portfolio-writable Core paths:
- `handleWithdrawCollateral` (Op 7, called by `PercolatorVault` Op 3 `WithdrawVault`),
- `handleSetPortfolioMatcher` (Op 22, called by `PercolatorVault` Op 1 `SetVaultMatcher`),
- `handleInitPortfolio` (Op 5, called by `PercolatorVault` Op 0 `InitVault`),
- and all five Insurance/Reward Core CPI ops (`depositInsurance`, `withdrawInsurance`,
  `claimReward`, `depositBuffer`, `withdrawBuffer`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpCoreCpi

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.SimpleOps Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedSimpleSpecs
open Percolator.Verify.TypedVaultSpecs Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpCoreFrame

/-- Classic-SPL `handleWithdrawCollateral` (INCLUDING `ownerKey ∈ signers` with `pKey` writable!)
produces either stutter or exact `NegativeCollateralDelta`, preserving `OpenPortfolioAt` and
every `foreignProg`-owned account (`foreignProg ≠ w.progId`, `foreignProg ≠ splTokenProgId`). -/
theorem core_withdrawCollateral_signed_delta {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (hTok : ∀ b : TxSlotBundle c metas signers ix w.progId 7, b.key 6 = splTokenProgId)
    (run : handleWithdrawCollateral ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      (((¬ ∀ b : TxSlotBundle c metas signers ix w.progId 7, pKey = b.key 1) ∧ after = pre) ∨
        NegativeCollateralDelta pre after (byteArrayReadU64 ix 1)) ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
      ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
        foreignProg ≠ w.progId → foreignProg ≠ splTokenProgId →
        c.accts fk = some fa → fa.owner = foreignProg →
        (commitTx c metas signers post).accts fk = some fa := by
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave w.progId
  obtain ⟨b, _, hPos, hLe, _, _, preG, res, legs, _, _, hIm, _⟩ :=
    handleWithdrawCollateral_complete bounds hPol w.hProgNe2022 run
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
      have hRead : b.acct 5 = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
      exact hNeSpl (hOwn.symm.trans (hRead ▸ hSpl.srcOwner))
    · intro hEq
      have hRead : b.acct 3 = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
      exact hNeSpl (hOwn.symm.trans (hRead ▸ hSpl.dstOwner))
  by_cases hHit : pKey = b.key 1
  · obtain ⟨after, hCom, hOwn, hSz, hHdr⟩ := res.1.stateCommit
    change pflOf after = { pflOf (b.acct 1) with
      capital := (pflOf (b.acct 1)).capital - byteArrayReadU64 ix 1 } at hHdr
    obtain ⟨after', hCom', hLegs⟩ := legs
    have hSame : after = after' := Option.some.inj (hCom.symm.trans hCom')
    have hPreEq : b.acct 1 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hHit, lookup]
    rw [← hHit] at hCom
    rw [hPreEq] at hOwn hSz hHdr
    have hHdrP : PortfolioHeader.read b.sPre (b.dataPtr 1) = pflOf pre := by
      have h := preG.stRead
      rw [hPreEq] at h
      exact h.symm
    rw [hHdrP] at hLe hIm
    have hCapSub : (pflOf after).capital.toNat =
        (pflOf pre).capital.toNat - (byteArrayReadU64 ix 1).toNat := by
      rw [hHdr]
      exact UInt64.toNat_sub_of_le _ _ hLe
    have hDeb : NegativeCollateralDelta pre after (byteArrayReadU64 ix 1) := by
      refine ⟨UInt64.lt_iff_toNat_lt.mp hPos, UInt64.le_iff_toNat_le.mp hLe,
        hOwn, hSz, hHdr, hCapSub, fun j => ?_, ?_⟩
      · rw [hSame, ← hPreEq]
        exact hLegs j j.isLt
      · rw [hCapSub, hHdr]
        exact hIm
    exact ⟨after, hCom, Or.inr hDeb,
      (OpenPortfolioAt.of_negativeCollateralDelta portfolio lookup hCom hDeb).1, hForeign⟩
  · obtain ⟨a, old, live, hDex, hOwnP⟩ := portfolio
    cases Option.some.inj (old.symm.trans lookup)
    have hClean : (commitTx c metas signers post).accts pKey = some pre := by
      refine core_vault_clean_key res.1 hTok1 lookup ?_ hHit ?_ ?_
      · intro hEq
        have hRead : b.acct 0 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, lookup]
        exact (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat)
          ((preG.dexSize.symm.trans (congrArg (fun x => x.data.size) hRead)).trans live.2.1)
      · intro hEq
        have hRead : b.acct 5 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, lookup]
        exact (by decide : (165 : Nat) ≠ portfolioLayout.totalSize.toNat)
          ((hSpl.srcSize.symm.trans (congrArg (fun x => x.data.size) hRead)).trans live.2.1)
      · intro hEq
        have hRead : b.acct 3 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, lookup]
        exact (by decide : (165 : Nat) ≠ portfolioLayout.totalSize.toNat)
          ((hSpl.dstSize.symm.trans (congrArg (fun x => x.data.size) hRead)).trans live.2.1)
    exact ⟨pre, hClean, Or.inl ⟨fun h => hHit (h b), rfl⟩, ⟨pre, hClean, live, hDex, hOwnP⟩, hForeign⟩

/-- Compiled `handleSetPortfolioMatcher` (INCLUDING `ownerKey ∈ signers`!) produces either stutter
or exact `MatcherBindDelta`, preserving `OpenPortfolioAt` and every foreign-owned account. -/
theorem core_setPortfolioMatcher_signed_delta {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      (after = pre ∨
        MatcherBindDelta pre after ((metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero)) ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
      ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
        foreignProg ≠ w.progId → c.accts fk = some fa → fa.owner = foreignProg →
        (commitTx c metas signers post).accts fk = some fa := by
  obtain ⟨⟨b, old, hOld, _, _, afterPfl, hCom, hOwn, hSz, hHdr, hLegs, hOthers⟩, hFresh⟩ :=
    setPortfolioMatcher_effect bounds run
  have hForeign : ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
      foreignProg ≠ w.progId → c.accts fk = some fa → fa.owner = foreignProg →
      (commitTx c metas signers post).accts fk = some fa := by
    intro fp fk fa hNe hFk hFaOwn
    have hNePfl : fk ≠ b.pflKey := by
      intro hEq
      obtain ⟨old', hOld', hOwnP, _, _, _⟩ := hFresh b
      have hSame := Option.some.inj ((hEq ▸ hFk).symm.trans hOld')
      exact hNe (hFaOwn.symm.trans (hSame ▸ hOwnP))
    exact (hOthers fk hNePfl (fun hNone => by simp [hFk] at hNone)).trans hFk
  by_cases hHit : pKey = b.pflKey
  · subst hHit
    cases Option.some.inj (hOld.symm.trans lookup)
    obtain ⟨a, oldP, live, _, _⟩ := id portfolio
    cases Option.some.inj (oldP.symm.trans lookup)
    have hBind : MatcherBindDelta pre afterPfl ((metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero) := by
      refine ⟨hOwn.trans live.1.symm, hSz.trans live.2.1.symm, hHdr, fun j => ?_⟩
      have hList := congrArg (fun xs => xs[j.val]?) hLegs
      have hLt : j.val < portfolioLayout.count.toNat := j.isLt
      simp only [TypedStructArray.slotListBytes, List.getElem?_ofFn, hLt, ↓reduceDIte,
        Option.some.injEq] at hList
      exact hList
    exact ⟨afterPfl, hCom, Or.inr hBind,
      (OpenPortfolioAt.of_matcherBindDelta portfolio lookup hCom hBind).1, hForeign⟩
  · have hKeep := (hOthers pKey hHit (fun hNone => by simp [lookup] at hNone)).trans lookup
    exact ⟨pre, hKeep, Or.inl rfl, portfolio.of_lookup_eq (hKeep.trans lookup.symm), hForeign⟩

/-- Compiled `handleInitPortfolio` never modifies an already-live `OpenPortfolioAt` (since
`MAGIC_PORTFOLIO ≠ 0`) and preserves every initialized account (`magic ≠ 0`). -/
theorem core_initPortfolio_signed_stutter {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post) :
    (commitTx c metas signers post).accts pKey = some pre ∧
    OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
    ∀ (fk : Pubkey) (fa : ChainAcct),
      c.accts fk = some fa → byteArrayReadU32 fa.data 0 ≠ 0 →
      (commitTx c metas signers post).accts fk = some fa := by
  obtain ⟨⟨b, _, _, hOthers⟩, hFresh⟩ := initPortfolio_effect bounds run
  obtain ⟨a, old, live, _, _⟩ := id portfolio
  cases Option.some.inj (old.symm.trans lookup)
  have hNe : pKey ≠ b.pflKey := by
    intro hEq
    obtain ⟨oldP, hOldP, _, hZ, _⟩ := hFresh b
    cases Option.some.inj ((hEq ▸ lookup).symm.trans hOldP)
    exact (by decide : MAGIC_PORTFOLIO ≠ 0) (live.2.2.symm.trans hZ)
  have hKeep := (hOthers pKey hNe (fun hNone => by simp [lookup] at hNone)).trans lookup
  refine ⟨hKeep, portfolio.of_lookup_eq (hKeep.trans lookup.symm), ?_⟩
  intro fk fa hFk hMag
  have hNeK : fk ≠ b.pflKey := by
    intro hEq
    obtain ⟨oldP, hOldP, _, hZ, _⟩ := hFresh b
    cases Option.some.inj ((hEq ▸ hFk).symm.trans hOldP)
    exact hMag hZ
  exact (hOthers fk hNeK (fun hNone => by simp [hFk] at hNone)).trans hFk

/-- All five Core ops invoked by `InsuranceModule` and `RewardModule` (`depositInsurance`,
`withdrawInsurance`, `claimReward`, `depositBuffer`, `withdrawBuffer`) preserve BOTH
`OpenPortfolioAt` AND every foreign-owned account (`vaultProgId`) byte-for-byte. -/
theorem core_ins_rew_cpi_stutter {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState} {op : LiveOp}
    (hOp : op ∈ [.depositInsurance, .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer])
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (hTok : ∀ b : TxSlotBundle c metas signers ix w.progId 7, b.key 6 = splTokenProgId)
    (run : op.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post) :
    (commitTx c metas signers post).accts pKey = some pre ∧
    OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
    ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
      foreignProg ≠ w.progId → foreignProg ≠ splTokenProgId →
      c.accts fk = some fa → fa.owner = foreignProg →
      (commitTx c metas signers post).accts fk = some fa := by
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave w.progId
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hOp
  rcases hOp with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨b, _, _, _, _, _, preG, res, _⟩ :=
      handleDepositInsurance_gen_noWrap bounds hPol w.hProgNe2022 run
    exact core_market_vault_op_preserves portfolio lookup preG res (hTok b)
  · obtain ⟨b, _, _, _, _, _, _, _, _, preG, res⟩ :=
      handleWithdrawInsurance_gen bounds hPol w.hProgNe2022 run
    exact core_market_vault_op_preserves portfolio lookup preG res (hTok b)
  · obtain ⟨b, _, _, _, _, _, _, _, _, preG, res, _⟩ :=
      handleClaimReward_complete bounds hPol w.hProgNe2022 run
    exact core_market_vault_op_preserves portfolio lookup preG res (hTok b)
  · obtain ⟨b, _, _, _, _, _, preG, res⟩ :=
      handleDepositBuffer_gen bounds hPol w.hProgNe2022 run
    exact core_market_vault_op_preserves portfolio lookup preG res (hTok b)
  · obtain ⟨b, _, _, _, _, _, _, _, _, preG, res⟩ :=
      handleWithdrawBuffer_gen bounds hPol w.hProgNe2022 run
    exact core_market_vault_op_preserves portfolio lookup preG res (hTok b)

#print axioms core_withdrawCollateral_signed_delta
#print axioms core_setPortfolioMatcher_signed_delta
#print axioms core_initPortfolio_signed_stutter
#print axioms core_ins_rew_cpi_stutter

end Percolator.Verify.TypedVaultLpCoreCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpCoreCpi."
