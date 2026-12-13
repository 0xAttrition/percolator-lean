import Percolator.Verify.TypedCoreNoninterference
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedVaultSpecs
namespace Percolator.Verify.TypedCoreNiSimpleVault
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference
open TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat} {sPost : SvmState}
  {hCpi : VerifyCpiHandler}
private theorem kept (h : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (keep : ∀ a, c.accts pflKey = some a → ∃ a',
      (commitTx c metas signers sPost).accts pflKey = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers sPost) pflKey minCap := by
  obtain ⟨a, ha, fields⟩ := h
  obtain ⟨a', ha', ho, hd⟩ := keep a ha
  refine ⟨a', ha', ?_⟩
  simpa only [IsPflAcct, pflOf, legOf, ho, hd] using fields

private theorem sized {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n) (i : Fin n)
    (h : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (sz : (b.acct i).data.size ≠ portfolioLayout.totalSize.toNat) : pflKey ≠ b.key i := by
  obtain ⟨a, ha, live, _⟩ := h
  intro eq
  have read : b.acct i = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, ha]
  exact sz (read ▸ live.2.1)

private theorem framed {W : Ptr → Prop}
    (h : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (bounds : AgaveTxBounds c metas signers ix)
    (mem : MemStackOr (serializeTx c metas signers ix w.progId) sPost W)
    (avoid : SlotsAvoid c metas signers (· ≠ pflKey) W) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers sPost) pflKey minCap := by
  exact kept h fun a ha => by
    obtain ⟨a', hp, ho, hd, _⟩ := (accountFrame_of_avoid bounds rfl mem avoid).present pflKey a (by simp) ha
    exact ⟨a', hp, ho, hd⟩

private theorem span_avoid {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i : Fin n) (nd : b.nonDup i = true) {a : ChainAcct} {sz : UInt64}
    (h : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat)
    (ne : sz.toNat ≠ portfolioLayout.totalSize.toNat := by decide) :
    SlotsAvoid c metas signers (· ≠ pflKey) (inSpan (b.dataPtr i.val) sz) := by
  have read : b.acct i = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
  exact (SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [i.val]) fun j hj =>
    (congrArg b.key (Fin.ext (List.mem_singleton.mp hj))).symm ▸
      (sized b i h (read ▸ hs ▸ ne)).symm).mono fun _ => in_slot_dirty nd (by simp) ha hs

/-- All eight simple operations preserve the protected portfolio without its owner's signature. -/
theorem simple_preserves_flat_nondelegated {o : LiveOp}
    (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher])
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers sPost) pflKey minCap := by
  by_cases init : o = .initDex
  · subst o
    obtain ⟨b, _, _, _, old, mid, hd, sd, _, _, _, vsz, _, mem, _, tail⟩ :=
      initDex_effect hB hPol (Or.inr ⟨w.hProgNe2022, h22⟩) (fun h => initDex_unpack_default h) hRun
    have inside : FrameAuto.WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
      FrameAuto.slot_subspan (b.allNonDup 3)
        (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
    apply framed hFlat hB (mem.trans tail)
    refine ((lamports_avoid b.tx (b.allNonDup 1)).union ?_).union (span_avoid b.tx 0 (b.allNonDup 0) hFlat hd sd)
    exact (SlotsAvoid.of_dirtySlots (b := b.tx) (slots := [3]) fun i hi =>
      (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi) : i = 3)).symm ▸
        (sized b.tx 3 hFlat (vsz ▸ by decide)).symm).mono fun _ hit =>
          ⟨3, by decide, b.allNonDup 3, slot_contains_span inside hit⟩
  · obtain ⟨t, run, commit⟩ := simple_default_run (by simpa [List.mem_cons, init] using scope) hRun
    rw [← commit]
    cases o
    all_goals simp at scope
    all_goals try contradiction
    case initPortfolio => exact initPortfolio_preserves_flat_nondelegated hFlat hB run
    case setPortfolioMatcher => exact setPortfolioMatcher_preserves_flat_nondelegated hFlat hNoSign hB run
    case createMarket =>
      obtain ⟨b, d, m, hd, hm, live, sz, _, _, _, mem, _⟩ := createMarket_effect hB run
      exact framed hFlat hB mem ((span_avoid b.tx 0 (b.allNonDup 0) hFlat hd live.2.1).union
        (span_avoid b.tx 1 (b.allNonDup 1) hFlat hm sz))
    case updateOracle =>
      obtain ⟨b, a, ha, _⟩ := (oracle_effect hB run).1
      obtain ⟨_, sz, _, _, _, mem⟩ := (oracle_effect hB run).2 b a ha
      exact framed hFlat hB mem (span_avoid b.tx 0 (b.allNonDup 0) hFlat ha sz)
    case startWindDown =>
      obtain ⟨b, _, _, _, _⟩ := (startWindDown_effect hB run).1
      exact framed hFlat hB ((startWindDown_effect hB run).2 b)
        (span_avoid b.tx 0 (b.allNonDup 0) hFlat b.mkt_some b.mkt_size)
    case resolveMarket =>
      obtain ⟨b, d, m, mid, hd, hm, live, market, _, pf, mem, _, _, tail⟩ :=
        (resolveMarket_effect hB run).2
      have writes := (TypedTradeWire1.sweepResolvedDust_frame pf tail).weaken fun _ hit =>
        hit.imp (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
          (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide))
      exact framed hFlat hB ((mem.weaken fun _ => Or.inr).trans_same writes)
        ((span_avoid b.tx 0 (b.allNonDup 0) hFlat hd live.2.1).union
          (span_avoid b.tx 1 (b.allNonDup 1) hFlat hm market.2.1))
    case closeAccount =>
      obtain ⟨b, signed, ne, kind, wi, wj, _, sz, sizes, len, fits, tail⟩ := closeAccount_effect hB run
      have clean : pflKey ≠ b.accKey := by
        intro eq
        obtain ⟨a, ha, live, _, owner, _⟩ := hFlat
        simp only [Chain.acctOrEmpty, ← eq, ha] at kind
        rcases kind with ⟨_, own⟩ | ⟨magic, _⟩
        · exact hNoSign ((owner.symm.trans own) ▸ signed)
        · exact (by decide : MAGIC_PORTFOLIO ≠ MAGIC_MARKET) (live.2.2.symm.trans magic)
      obtain ⟨_, mid, mem, lam, _⟩ := closeTail b.tx b.acc_nonDup b.dest_canon_nonDup
        (fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)) wi wj len fits
        (sizes.elim (fun eq => eq ▸ by decide) (fun eq => eq ▸ by decide)) b.dest_canon_key tail
      exact framed hFlat hB (mem.trans lam) ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0])
        fun i hi => (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi) : i = 0)).symm ▸ clean.symm).union
          ((lamports_avoid b.tx b.dest_canon_nonDup).union (lamports_avoid b.tx b.acc_nonDup)))

private theorem vault_others {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {sz magic src dst mint amount du su}
    (h : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (pre : PreGen codec b sz magic) (post : PostGen codec b src dst mint amount du su hCpi sPost)
    (ne : pflKey ≠ b.key 1) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers sPost) pflKey minCap := by
  rcases post.tokProg with hTok1 | hTok22
  · let spl := post.spl hTok1
    exact kept h fun a ha => post.others pflKey a (sized b 0 h (pre.dexSize ▸ by decide)) ne
      (sized b src h (spl.srcSize ▸ by decide)) (sized b dst h (spl.dstSize ▸ by decide)) ha
  · by_cases hs : pflKey = b.key src
    · have not22 : (b.acct src).owner ≠ splToken2022ProgId := by
        obtain ⟨a, ha, live, _⟩ := h
        have rd : b.acct src = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hs, ha]
        rw [rd, live.1]
        exact w.hProgNe2022
      exact kept h fun a ha => hs ▸ (post.tok22Keep hTok22 src (.inl rfl) not22).1 a (hs ▸ ha)
    · by_cases hd : pflKey = b.key dst
      · have not22 : (b.acct dst).owner ≠ splToken2022ProgId := by
          obtain ⟨a, ha, live, _⟩ := h
          have rd : b.acct dst = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hd, ha]
          rw [rd, live.1]
          exact w.hProgNe2022
        exact kept h fun a ha => hd ▸ (post.tok22Keep hTok22 dst (.inr rfl) not22).1 a (hd ▸ ha)
      · exact kept h fun a ha => post.others pflKey a (sized b 0 h (pre.dexSize ▸ by decide)) ne hs hd ha

/-- All seven vault operations preserve the protected portfolio, including unsolicited deposits. -/
theorem vault_preserves_flat_nondelegated {o : LiveOp}
    (scope : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
      .claimReward, .depositBuffer, .withdrawBuffer])
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers sPost) pflKey minCap := by
  have other {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su}
      (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
      (post : PostGen (svm_codec Market) b src dst mint amount du su hCpi sPost) :=
    vault_others hFlat pre post (sized b 1 hFlat (pre.stSize ▸ by decide))
  cases o
  all_goals simp at scope
  case depositInsurance =>
    obtain ⟨b, _, _, _, _, _, pre, post, _⟩ := handleDepositInsurance_gen_noWrap hB hPol w.hProgNe2022 hRun
    exact other pre post
  case withdrawInsurance =>
    obtain ⟨b, _, _, _, _, _, _, _, _, pre, post⟩ := handleWithdrawInsurance_gen hB hPol w.hProgNe2022 hRun
    exact other pre post
  case depositBuffer =>
    obtain ⟨b, _, _, _, _, _, pre, post⟩ := handleDepositBuffer_gen hB hPol w.hProgNe2022 hRun
    exact other pre post
  case withdrawBuffer =>
    obtain ⟨b, _, _, _, _, _, _, _, _, pre, post⟩ := handleWithdrawBuffer_gen hB hPol w.hProgNe2022 hRun
    exact other pre post
  case claimReward =>
    obtain ⟨b, _, _, _, _, _, _, _, _, pre, post, _⟩ := handleClaimReward_complete hB hPol w.hProgNe2022 hRun
    exact other pre post
  case withdrawCollateral =>
    obtain ⟨b, auth, _, _, _, _, pre, post, _, _, own, _⟩ :=
      handleWithdrawCollateral_complete hB hPol w.hProgNe2022 hRun
    apply vault_others hFlat pre post.1
    intro eq
    obtain ⟨a, ha, _, _, owner, _⟩ := hFlat
    have read : b.acct 1 = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, ha]
    have own' : (pflOf a).owner = b.key 2 := read ▸ (congrArg PortfolioHeader.owner pre.stRead).trans own
    exact hNoSign ((owner.symm.trans own') ▸ auth.signer)
  case depositCollateral =>
    obtain ⟨b, _, _, _, _, pre, post, legs, noWrap⟩ :=
      handleDepositCollateral_complete_noWrap hB hPol w.hProgNe2022 hRun
    by_cases eq : pflKey = b.key 1
    · obtain ⟨a, ha, live, dex, own, flat, im, lock, ctx, cap⟩ := hFlat
      have read : b.acct 1 = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, ha]
      obtain ⟨a', hp, ho, hs, hdr⟩ := post.1.stateCommit
      obtain ⟨a'', hp', hl⟩ := legs
      have same := Option.some.inj (hp.symm.trans hp')
      rw [read] at hdr noWrap hl ho hs
      have header : pflOf a' = {pflOf a with capital := (pflOf a).capital + byteArrayReadU64 ix 1} := hdr
      have flat' : ∀ j : Fin 8, (legOf a' j).active = 0 ∨ (legOf a' j).side = SIDE_FLAT := fun j => by
        have legsEq : legOf a' j = legOf a j :=
          (congrArg (fun x => legOf x j) same).trans (hl j j.isLt)
        simpa only [legsEq] using flat j
      refine ⟨a', eq ▸ hp, ?_⟩
      simp only [IsPflAcct, header, ho, hs, MathAuto.toNat_add_eq (a := (pflOf a).capital) noWrap]
      exact ⟨live, dex, own, flat', im, lock, ctx, Nat.le_trans cap (Nat.le_add_right _ _)⟩
    · exact vault_others hFlat pre post.1 eq
end Percolator.Verify.TypedCoreNiSimpleVault
#audit_namespace "Percolator.Verify.TypedCoreNiSimpleVault."
