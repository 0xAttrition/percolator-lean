import Percolator.Verify.TypedOpenEquityKernels
import Percolator.Verify.TypedOpenOwnerScopedNi
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedVaultSpecs

namespace Percolator.Verify.TypedOpenStepSimpleOracle
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference
open TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open TypedCoreExactRules TypedOpenOwnerScopedNi TypedOpenEquityKernels

/-- Direct non-existential delta for all 15 simple and vault Core operations when the portfolio
owner did not sign: either every portfolio byte and runtime owner is unchanged (preserving
`portfolioEquity` and every `legEquity` identically), or an unsigned positive collateral deposit
increases `capital` (and therefore `portfolioEquity` and every `legEquity`) by exactly `amount`. -/
inductive SimpleVaultDelta (op : LiveOp) (ix : ByteArray) : ChainAcct → ChainAcct → Prop where
  | dataUnchanged {before after : ChainAcct}
      (hOwn : after.owner = before.owner) (hData : after.data = before.data) :
      SimpleVaultDelta op ix before after
  | unsignedDeposit {before after : ChainAcct}
      (hOp : op = .depositCollateral)
      (hCredit : PositiveCollateralDelta before after (byteArrayReadU64 ix 1)) :
      SimpleVaultDelta op ix before after

theorem SimpleVaultDelta.preserves_open {progId dexKey ownerKey : Pubkey} {c c' : AccountDb}
    {op : LiveOp} {ix : ByteArray} {pKey : Pubkey} {before after : ChainAcct}
    (hOpen : OpenPortfolioAt progId dexKey ownerKey c pKey)
    (hPre : c.accts pKey = some before) (hPost : c'.accts pKey = some after)
    (hDelta : SimpleVaultDelta op ix before after) :
    OpenPortfolioAt progId dexKey ownerKey c' pKey := by
  cases hDelta with
  | dataUnchanged hOwn hData =>
    obtain ⟨a, ha, fields⟩ := hOpen
    cases Option.some.inj (ha.symm.trans hPre)
    refine ⟨after, hPost, ?_⟩
    simpa only [IsPflAcct, pflOf, hOwn, hData] using fields
  | unsignedDeposit _ hCredit =>
    exact hOpen.of_positiveCollateralDelta hPre hPost hCredit

theorem SimpleVaultDelta.equity_rule {op : LiveOp} {ix : ByteArray} {before after : ChainAcct}
    (hDelta : SimpleVaultDelta op ix before after) :
    (portfolioEquity after = portfolioEquity before ∧
      ∀ j : Fin 8, legEquity after j = legEquity before j) ∨
    ∃ amount : UInt64, 0 < amount.toNat ∧
      portfolioEquity after = portfolioEquity before + amount.toNat ∧
      ∀ j : Fin 8, legEquity after j = legEquity before j + amount.toNat := by
  cases hDelta with
  | dataUnchanged _ hData =>
    left
    rcases before with ⟨bK, bO, bL, bD, bE⟩
    rcases after with ⟨aK, aO, aL, aD, aE⟩
    dsimp only at hData
    subst hData
    exact ⟨rfl, fun _ => rfl⟩
  | unsignedDeposit _ hCredit =>
    right
    obtain ⟨hPos, _, _, hHdr, hCapNat, hLegs⟩ := hCredit
    have hTot : (pflOf after).totalLockedMm = (pflOf before).totalLockedMm := by
      rw [hHdr]
    have hSum : sumLegPosPnl after = sumLegPosPnl before :=
      congrArg List.sum (List.map_congr_left fun j hj =>
        congrArg (fun l => l.posPnl.toNat) (hLegs ⟨j, List.mem_range.mp hj⟩))
    refine ⟨byteArrayReadU64 ix 1, hPos, ?_, fun j => ?_⟩
    · unfold portfolioEquity
      rw [hCapNat, hTot, hSum]
      omega
    · unfold legEquity
      rw [hCapNat, hLegs j]
      omega

private theorem kept_unchanged {op : LiveOp} {ix : ByteArray} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {pflKey : Pubkey} {pre : ChainAcct} {sPost : SvmState}
    (hPre : c.accts pflKey = some pre)
    (keep : ∀ a, c.accts pflKey = some a → ∃ a',
      (commitTx c metas signers sPost).accts pflKey = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) :
    ∃ after, (commitTx c metas signers sPost).accts pflKey = some after ∧
      SimpleVaultDelta op ix pre after := by
  obtain ⟨a', ha', ho, hd⟩ := keep pre hPre
  exact ⟨a', ha', .dataUnchanged ho hd⟩

private theorem sized_ne {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {ownerKey pflKey : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix w.progId n) (i : Fin n)
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pflKey)
    (sz : (b.acct i).data.size ≠ portfolioLayout.totalSize.toNat) : pflKey ≠ b.key i := by
  obtain ⟨a, ha, live, _⟩ := hOpen
  intro eq
  have read : b.acct i = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, ha]
  exact sz (read ▸ live.2.1)

private theorem framed_unchanged {op : LiveOp} {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {pflKey : Pubkey} {pre : ChainAcct}
    {sPost : SvmState} {W : Ptr → Prop}
    (hPre : c.accts pflKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (mem : MemStackOr (serializeTx c metas signers ix w.progId) sPost W)
    (avoid : SlotsAvoid c metas signers (· ≠ pflKey) W) :
    ∃ after, (commitTx c metas signers sPost).accts pflKey = some after ∧
      SimpleVaultDelta op ix pre after := by
  obtain ⟨a', hp, ho, hd, _⟩ := (accountFrame_of_avoid bounds rfl mem avoid).present pflKey pre (by simp) hPre
  exact ⟨a', hp, .dataUnchanged ho hd⟩

private theorem span_avoid_open {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {ownerKey pflKey : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix w.progId n) (i : Fin n) (nd : b.nonDup i = true)
    {a : ChainAcct} {sz : UInt64}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pflKey)
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat)
    (ne : sz.toNat ≠ portfolioLayout.totalSize.toNat := by decide) :
    SlotsAvoid c metas signers (· ≠ pflKey) (inSpan (b.dataPtr i.val) sz) := by
  have read : b.acct i = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
  exact (SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [i.val]) fun j hj =>
    (congrArg b.key (Fin.ext (List.mem_singleton.mp hj))).symm ▸
      (sized_ne b i hOpen (read ▸ hs ▸ ne)).symm).mono fun _ => in_slot_dirty nd (by simp) ha hs

private theorem vault_others_open {op : LiveOp} {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {ownerKey pflKey : Pubkey} {pre : ChainAcct}
    {sPost : SvmState} {hCpi : VerifyCpiHandler} {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {sz magic src dst mint amount du su}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pflKey) (hPre : c.accts pflKey = some pre)
    (hP : PreGen codec b sz magic) (post : PostGen codec b src dst mint amount du su hCpi sPost)
    (ne : pflKey ≠ b.key 1) :
    ∃ after, (commitTx c metas signers sPost).accts pflKey = some after ∧
      SimpleVaultDelta op ix pre after := by
  rcases post.tokProg with hTok1 | hTok22
  · let spl := post.spl hTok1
    exact kept_unchanged hPre fun a ha =>
      post.others pflKey a (sized_ne b 0 hOpen (hP.dexSize ▸ by decide)) ne
        (sized_ne b src hOpen (spl.srcSize ▸ by decide))
        (sized_ne b dst hOpen (spl.dstSize ▸ by decide)) ha
  · by_cases hs : pflKey = b.key src
    · have not22 : (b.acct src).owner ≠ splToken2022ProgId := by
        obtain ⟨a, ha, live, _⟩ := hOpen
        have rd : b.acct src = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hs, ha]
        rw [rd, live.1]
        exact w.hProgNe2022
      exact kept_unchanged hPre fun a ha => hs ▸ (post.tok22Keep hTok22 src (.inl rfl) not22).1 a (hs ▸ ha)
    · by_cases hd : pflKey = b.key dst
      · have not22 : (b.acct dst).owner ≠ splToken2022ProgId := by
          obtain ⟨a, ha, live, _⟩ := hOpen
          have rd : b.acct dst = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hd, ha]
          rw [rd, live.1]
          exact w.hProgNe2022
        exact kept_unchanged hPre fun a ha => hd ▸ (post.tok22Keep hTok22 dst (.inr rfl) not22).1 a (hd ▸ ha)
      · exact kept_unchanged hPre fun a ha =>
          post.others pflKey a (sized_ne b 0 hOpen (hP.dexSize ▸ by decide)) ne hs hd ha

/-- Direct step-indexed classification of all 15 simple + vault Core operations for any open
portfolio without owner signature (zero existential chains). -/
theorem open_simple_and_vault_step_delta {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {ownerKey pflKey : Pubkey} {pre : ChainAcct}
    {sPost : SvmState} {hCpi : VerifyCpiHandler} {o : LiveOp}
    (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher, .depositCollateral, .withdrawCollateral,
      .depositInsurance, .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer])
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pflKey) (hPre : c.accts pflKey = some pre)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ after, (commitTx c metas signers sPost).accts pflKey = some after ∧
      SimpleVaultDelta o ix pre after := by
  have other {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su}
      (hP : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
      (post : PostGen (svm_codec Market) b src dst mint amount du su hCpi sPost) :
      ∃ after, (commitTx c metas signers sPost).accts pflKey = some after ∧
        SimpleVaultDelta o ix pre after :=
    vault_others_open hOpen hPre hP post (sized_ne b 1 hOpen (hP.stSize ▸ by decide))
  cases o
  all_goals simp at scope
  case initDex =>
    obtain ⟨b, _, _, _, old, mid, hd, sd, _, _, _, vsz, _, mem, _, tail⟩ :=
      initDex_effect hB hPol (Or.inr ⟨w.hProgNe2022, h22⟩) (fun h => initDex_unpack_default h) hRun
    have inside : FrameAuto.WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
      FrameAuto.slot_subspan (b.allNonDup 3)
        (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
    refine framed_unchanged (w := w) hPre hB (mem.trans tail)
      (((lamports_avoid b.tx (b.allNonDup 1)).union ?_).union
        (span_avoid_open b.tx 0 (b.allNonDup 0) hOpen hd sd))
    exact (SlotsAvoid.of_dirtySlots (b := b.tx) (slots := [3]) fun i hi =>
      (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi) : i = 3)).symm ▸
        (sized_ne b.tx 3 hOpen (vsz ▸ by decide)).symm).mono fun _ hit =>
          ⟨3, by decide, b.allNonDup 3, slot_contains_span inside hit⟩
  case createMarket =>
    obtain ⟨t, run, commit⟩ := simple_default_run (by simp) hRun
    rw [← commit]
    obtain ⟨b, d, m, hd, hm, live, sz, _, _, _, mem, _⟩ := createMarket_effect hB run
    exact framed_unchanged (w := w) hPre hB mem
      ((span_avoid_open b.tx 0 (b.allNonDup 0) hOpen hd live.2.1).union
        (span_avoid_open b.tx 1 (b.allNonDup 1) hOpen hm sz))
  case updateOracle =>
    obtain ⟨t, run, commit⟩ := simple_default_run (by simp) hRun
    rw [← commit]
    obtain ⟨b, a, ha, _⟩ := (oracle_effect hB run).1
    obtain ⟨_, sz, _, _, _, mem⟩ := (oracle_effect hB run).2 b a ha
    exact framed_unchanged (w := w) hPre hB mem (span_avoid_open b.tx 0 (b.allNonDup 0) hOpen ha sz)
  case initPortfolio =>
    obtain ⟨t, run, commit⟩ := simple_default_run (by simp) hRun
    rw [← commit]
    obtain ⟨a, ha, live, _⟩ := hOpen
    cases Option.some.inj (ha.symm.trans hPre)
    obtain ⟨⟨b, _, _, others⟩, fresh⟩ := initPortfolio_effect hB run
    have ne : pflKey ≠ b.pflKey := by
      intro eq
      obtain ⟨old, hold, _, zero, _⟩ := fresh b
      rw [← eq, ha] at hold
      cases Option.some.inj hold
      exact (by decide : MAGIC_PORTFOLIO ≠ 0) (live.2.2.symm.trans zero)
    exact ⟨pre, (others pflKey ne (fun m => by simp [ha] at m)).trans ha, .dataUnchanged rfl rfl⟩
  case startWindDown =>
    obtain ⟨t, run, commit⟩ := simple_default_run (by simp) hRun
    rw [← commit]
    obtain ⟨b, _, _, _, _⟩ := (startWindDown_effect hB run).1
    exact framed_unchanged (w := w) hPre hB ((startWindDown_effect hB run).2 b)
      (span_avoid_open b.tx 0 (b.allNonDup 0) hOpen b.mkt_some b.mkt_size)
  case resolveMarket =>
    obtain ⟨t, run, commit⟩ := simple_default_run (by simp) hRun
    rw [← commit]
    obtain ⟨b, d, m, mid, hd, hm, live, market, _, pf, mem, _, _, tail⟩ := (resolveMarket_effect hB run).2
    have writes := (TypedTradeWire1.sweepResolvedDust_frame pf tail).weaken fun _ hit =>
      hit.imp (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
        (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide))
    exact framed_unchanged (w := w) hPre hB ((mem.weaken fun _ => Or.inr).trans_same writes)
      ((span_avoid_open b.tx 0 (b.allNonDup 0) hOpen hd live.2.1).union
        (span_avoid_open b.tx 1 (b.allNonDup 1) hOpen hm market.2.1))
  case closeAccount =>
    obtain ⟨t, run, commit⟩ := simple_default_run (by simp) hRun
    rw [← commit]
    obtain ⟨b, signed, ne, kind, wi, wj, _, sz, sizes, len, fits, tail⟩ := closeAccount_effect hB run
    have clean : pflKey ≠ b.accKey := by
      intro eq
      obtain ⟨a, ha, live, _, owner⟩ := hOpen
      simp only [Chain.acctOrEmpty, ← eq, ha] at kind
      rcases kind with ⟨_, own⟩ | ⟨magic, _⟩
      · exact hNoSign ((owner.symm.trans own) ▸ signed)
      · exact (by decide : MAGIC_PORTFOLIO ≠ MAGIC_MARKET) (live.2.2.symm.trans magic)
    obtain ⟨_, mid, mem, lam, _⟩ := closeTail b.tx b.acc_nonDup b.dest_canon_nonDup
      (fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)) wi wj len fits
      (sizes.elim (fun eq => eq ▸ by decide) (fun eq => eq ▸ by decide)) b.dest_canon_key tail
    exact framed_unchanged (w := w) hPre hB (mem.trans lam)
      ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) fun i hi =>
        (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi) : i = 0)).symm ▸ clean.symm).union
          ((lamports_avoid b.tx b.dest_canon_nonDup).union (lamports_avoid b.tx b.acc_nonDup)))
  case setPortfolioMatcher =>
    obtain ⟨t, run, commit⟩ := simple_default_run (by simp) hRun
    rw [← commit]
    obtain ⟨a, ha, _, _, owner⟩ := hOpen
    cases Option.some.inj (ha.symm.trans hPre)
    obtain ⟨⟨b, old, hold, own, signed, _, _, _, _, _, _, others⟩, _⟩ := setPortfolioMatcher_effect hB run
    have ne : pflKey ≠ b.pflKey := by
      intro eq
      rw [← eq, ha] at hold
      cases Option.some.inj hold
      exact hNoSign ((owner.symm.trans own) ▸ signed)
    exact ⟨pre, (others pflKey ne (fun m => by simp [ha] at m)).trans ha, .dataUnchanged rfl rfl⟩
  case depositInsurance =>
    obtain ⟨b, _, _, _, _, _, hP, post, _⟩ := handleDepositInsurance_gen_noWrap hB hPol w.hProgNe2022 hRun
    exact other hP post
  case withdrawInsurance =>
    obtain ⟨b, _, _, _, _, _, _, _, _, hP, post⟩ := handleWithdrawInsurance_gen hB hPol w.hProgNe2022 hRun
    exact other hP post
  case depositBuffer =>
    obtain ⟨b, _, _, _, _, _, hP, post⟩ := handleDepositBuffer_gen hB hPol w.hProgNe2022 hRun
    exact other hP post
  case withdrawBuffer =>
    obtain ⟨b, _, _, _, _, _, _, _, _, hP, post⟩ := handleWithdrawBuffer_gen hB hPol w.hProgNe2022 hRun
    exact other hP post
  case claimReward =>
    obtain ⟨b, _, _, _, _, _, _, _, _, hP, post, _⟩ := handleClaimReward_complete hB hPol w.hProgNe2022 hRun
    exact other hP post
  case withdrawCollateral =>
    obtain ⟨b, auth, _, _, _, _, hP, post, _, _, own, _⟩ :=
      handleWithdrawCollateral_complete hB hPol w.hProgNe2022 hRun
    apply vault_others_open hOpen hPre hP post.1
    intro eq
    obtain ⟨a, ha, _, _, owner⟩ := hOpen
    have read : b.acct 1 = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, ha]
    have own' : (pflOf a).owner = b.key 2 := read ▸ (congrArg PortfolioHeader.owner hP.stRead).trans own
    exact hNoSign ((owner.symm.trans own') ▸ auth.signer)
  case depositCollateral =>
    obtain ⟨b, _, _, _, _, hP, post, _, _⟩ :=
      handleDepositCollateral_complete_noWrap hB hPol w.hProgNe2022 hRun
    by_cases eq : pflKey = b.key 1
    · obtain ⟨b', after, hPost, hCred⟩ := depositCollateral_exact_delta hB hPol w.hProgNe2022 hRun
      have hKeyEq : b'.key 1 = b.key 1 := rfl
      have hAcctEq : b'.acct 1 = pre := by
        simp only [TxSlotBundle.acct, hKeyEq, ← eq]
        exact AgaveAuto.acctOrEmpty_eq_of_lookup hPre
      rw [hKeyEq, ← eq] at hPost
      rw [hAcctEq] at hCred
      exact ⟨after, hPost, .unsignedDeposit rfl hCred⟩
    · exact vault_others_open hOpen hPre hP post.1 eq

#print axioms SimpleVaultDelta.equity_rule
#print axioms open_simple_and_vault_step_delta
end Percolator.Verify.TypedOpenStepSimpleOracle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepSimpleOracle."
