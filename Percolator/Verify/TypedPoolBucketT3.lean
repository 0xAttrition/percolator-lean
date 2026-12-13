import Percolator.Verify.TypedPoolBucketTradeCore

/-! Op 11 (`trade`) preserves `PoolBucketSum kind` (Issue #136). -/

namespace Percolator.Verify.TypedPoolBucketT3

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TypedTradeWire3
open TxCommitFrame Classical
open TypedTradeWire1 (dmp_dex_mem dmp_mkt_mem)
open TypedMarketSumsTransport TypedMarketSumsT1 TypedMarketSumsT3
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedGenesisNonFlatBacking TypedPoolBucketBase TypedPoolBucketTradeRules TypedPoolBucketTradeCore

private theorem pure_ite_bind' {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} [SvmPeel.PureOp a]
    [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right

private theorem trade_bd (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (qf : QuadFrame ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1)
      ((fullBundle hB w.progId).dataPtr 2) ((fullBundle hB w.progId).dataPtr 4)) :
    DualBucketDelta ((fullBundle hB w.progId).sPreCpi hCpi) sPost ((fullBundle hB w.progId).dataPtr 0)
      ((fullBundle hB w.progId).dataPtr 1) ∧
    (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1)).dex =
      readPubkey ((fullBundle hB w.progId).sPreCpi hCpi)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (fullBundle hB w.progId).specs 0)) := by
  let b := fullBundle hB w.progId
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  refine ⟨?_, hkey⟩
  have hLo : 3456 ≤ (b.sPreCpi hCpi).stackSp.toNat := (by decide : 3456 ≤ STACK_MEM_HI.toNat)
  have hHi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨_, hRun⟩ := pure_ite_bind' hRun
  have qf' : QuadFrame (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 2))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 4)) := qf
  svm_symexec +split hRun using [core_bucket_top, netted_bucket_top]
  all_goals
    have mem0 : SymExec.MemBelowSpOr (b.sPreCpi hCpi) s₁₅ (fun _ => False) := by svm_frame_close
    have p0 : DualBucketDelta (b.sPreCpi hCpi) s₁₅ (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1)) :=
      ⟨stack_bucketDelta qf'.pfL (mem0.to_memStackOr hHi), stack_bucketDelta qf'.pfL (mem0.to_memStackOr hHi)⟩
    first
      | exact p0.trans htradeCore_1.1
      | exact p0.trans htradeNettedCore_1.1

section Commit
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {sPost : SvmState}

/-- A trade writes one DEX, one market and two portfolios: only the market's pool credit can move. -/
private theorem pb_four_update {kind : UInt8} {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i j l r : Fin n) (dex : Owned b i Dex.size MAGIC_DEX) (mkt : Owned b j Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (inv : w.Inv c) (h : PoolBucketSum kind w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val, j.val, l.val, r.val]))
    (balance : ∀ a, (commitTx c metas signers sPost).accts (b.key j) = some a →
      a.owner = (b.acct j).owner → a.data.size = (b.acct j).data.size →
      mktOf a = Market.read sPost (b.dataPtr j.val) →
      (if w.dexKey = b.key i then dexPoolTotal kind (Dex.read sPost (b.dataPtr i.val))
        else dexPoolTotal kind (dexOf (c.acctOrEmpty w.dexKey))) +
        poolCreditAt kind w.progId w.dexKey c (b.key j) =
      dexPoolTotal kind (dexOf (c.acctOrEmpty w.dexKey)) +
        (if IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey then poolCredit kind a else 0)) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  have fr := TypedMarketSumsTransport.avoid_frame b.hB mem (SlotsAvoid.of_dirtyDataSlots (b := b)
    (slots := [i.val, j.val, l.val, r.val])
    (dirty := fun k => k = b.key i ∨ k = b.key j ∨ k = b.key l ∨ k = b.key r)
    fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with e | e | e | e
      · exact Or.inl (congrArg b.key (Fin.ext e))
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext e)))
      · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e))))
      · exact Or.inr (Or.inr (Or.inr (congrArg b.key (Fin.ext e)))))
  have rd := (readback_of_header (b := b) ⟨dex.nd, dex.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem dex.nd)).1
  have rm := (readback_of_header (b := b) ⟨mkt.nd, mkt.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem mkt.nd)).1
  have rl := (readback_of_header (b := b) ⟨left.nd, left.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem left.nd)).1
  have rr := (readback_of_header (b := b) ⟨right.nd, right.wr⟩
    (b.hdr_unchanged_of_inDirtyDataSlots mem right.nd)).1
  have szM := mkt.is.2.1
  apply PoolBucketSum.of_single_update (key := b.key j) h
  · intro k a live
    by_cases eq : k = b.key j
    · exact .inl eq
    · refine .inr ?_
      by_cases eD : k = b.key i
      · subst k
        exact (pbSized (kind := kind) dex.old rd.lookup dex.is.2.1 (rd.data_size_eq.trans dex.is.2.1)
          (by decide)).2 a live
      by_cases eL : k = b.key l
      · subst k
        exact (pbSized (kind := kind) left.old rl.lookup left.is.2.1 (rl.data_size_eq.trans left.is.2.1)
          (by decide)).2 a live
      by_cases eR : k = b.key r
      · subst k
        exact (pbSized (kind := kind) right.old rr.lookup right.is.2.1 (rr.data_size_eq.trans right.is.2.1)
          (by decide)).2 a live
      exact (pbFramed (kind := kind) fr (not_or.mpr ⟨eD, not_or.mpr ⟨eq, not_or.mpr ⟨eL, eR⟩⟩⟩)).2 a live
  · intro k ne
    by_cases eD : k = b.key i
    · subst k
      exact (pbSized dex.old rd.lookup dex.is.2.1 (rd.data_size_eq.trans dex.is.2.1) (by decide)).1
    by_cases eL : k = b.key l
    · subst k
      exact (pbSized left.old rl.lookup left.is.2.1 (rl.data_size_eq.trans left.is.2.1) (by decide)).1
    by_cases eR : k = b.key r
    · subst k
      exact (pbSized right.old rr.lookup right.is.2.1 (rr.data_size_eq.trans right.is.2.1) (by decide)).1
    exact (pbFramed fr (not_or.mpr ⟨eD, not_or.mpr ⟨ne, not_or.mpr ⟨eL, eR⟩⟩⟩)).1
  · have localBalance := balance _ rm.lookup (rm.owner_eq.trans rfl) (rm.data_size_eq.trans rfl)
      (rm.readStruct (svm_codec Market) (by simpa only [szM] using Nat.le_refl Market.size.toNat))
    rw [pbCredit_lookup rm.lookup]
    have readD : dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) =
        Dex.read sPost (b.dataPtr i.val) := rd.readStruct (svm_codec Dex)
          (by simpa only [dex.is.2.1] using Nat.le_refl Dex.size.toNat)
    by_cases eq : w.dexKey = b.key i
    · simpa only [eq, ite_true, readD] using localBalance
    · have ne := TypedChainSums.Transport.key_ne_dex b j inv mkt.old (szM ▸ by decide)
      have neL := TypedChainSums.Transport.key_ne_dex b l inv left.old (left.is.2.1 ▸ by decide)
      have neR := TypedChainSums.Transport.key_ne_dex b r inv right.old (right.is.2.1 ▸ by decide)
      obtain ⟨da, _, hda, live, _⟩ := inv
      obtain ⟨da', hp, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨eq, not_or.mpr ⟨ne, not_or.mpr ⟨neL, neR⟩⟩⟩) hda
      simp only [eq, ite_false] at localBalance
      simpa only [Chain.acctOrEmpty, hp, hda, dexOf, bytes] using localBalance

private theorem pb_trade_balance {kind : UInt8} {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i j : Fin n) (dex : Owned b i Dex.size MAGIC_DEX) (mkt : Owned b j Market.size MAGIC_MARKET)
    (bd : BucketDelta kind b.sPre sPost (b.dataPtr i.val) (b.dataPtr j.val))
    (link : (Market.read b.sPre (b.dataPtr j.val)).dex = b.key i)
    (mp : MktPres (Market.read b.sPre (b.dataPtr j.val)) (Market.read sPost (b.dataPtr j.val))) :
    ∀ a, (commitTx c metas signers sPost).accts (b.key j) = some a →
      a.owner = (b.acct j).owner → a.data.size = (b.acct j).data.size →
      mktOf a = Market.read sPost (b.dataPtr j.val) →
      (if w.dexKey = b.key i then dexPoolTotal kind (Dex.read sPost (b.dataPtr i.val))
        else dexPoolTotal kind (dexOf (c.acctOrEmpty w.dexKey))) +
        poolCreditAt kind w.progId w.dexKey c (b.key j) =
      dexPoolTotal kind (dexOf (c.acctOrEmpty w.dexKey)) +
        (if IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey then poolCredit kind a else 0) := by
  intro a _ hown hsize hread
  have pd := TxBuilderAuto.readStruct b dex.nd (svm_codec Dex) dex.fits
  have pm := TxBuilderAuto.readStruct b mkt.nd (svm_codec Market) mkt.fits
  change Dex.read b.sPre (b.dataPtr i.val) = dexOf (b.acct i) at pd
  change Market.read b.sPre (b.dataPtr j.val) = mktOf (b.acct j) at pm
  have livePre : IsMktAcct w.progId (b.acct j) := ⟨mkt.is.1, mkt.is.2.1, mkt.is.2.2⟩
  have livePost : IsMktAcct w.progId a := ⟨hown.trans mkt.is.1, hsize.trans mkt.is.2.1, by
    change (mktOf a).magic = _
    rw [hread, mp.1, pm]
    exact mkt.is.2.2⟩
  have dexPre : (mktOf (b.acct j)).dex = b.key i := pm ▸ link
  have dexPost : (mktOf a).dex = b.key i := by rw [hread, mp.2.1, pm, dexPre]
  rw [pbCredit_lookup mkt.old]
  by_cases eq : w.dexKey = b.key i
  · simp only [eq, ite_true, livePre, livePost, true_and, dexPre, dexPost, poolCredit_eq_mktPool]
    rw [show c.acctOrEmpty (b.key i) = b.acct i from AgaveAuto.acctOrEmpty_eq_of_lookup dex.old, ← pd]
    simp only [BucketDelta] at bd
    rw [hread, ← pm]
    omega
  · simp only [eq, ite_false, dexPre, dexPost, Ne.symm eq, and_false]

/-- Op 11 (`trade`) preserves `PoolBucketSum kind` for both insurance (`kind = 0`) and buffer (`kind ≠ 0`). -/
theorem trade_preserves_poolBucketSum {kind : UInt8} (w : TypedWorld) {hCpi : VerifyCpiHandler} (inv : w.Inv c)
    (hB : AgaveTxBounds c metas signers ix)
    (run : LiveOp.trade.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (sums : PoolBucketSum kind w.progId c w.dexKey) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨len, _, dex, mkt, left, right, body, _⟩ := handleTrade_credit_spec w hB run
  let b := fullBundle hB w.progId
  have qf := owned_quad dex mkt left right (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨bd, link⟩ := trade_bd w hB run qf
  obtain ⟨_, mp, _⟩ := body.effect
  have memory : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex mkt left right)
  have hd := dmp_dex_mem (b.sPreCpi_mem hCpi) (b.dataPtr 0)
  have hm := dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)
  have same (ptr : Ptr) : readPubkey (b.sPreCpi hCpi) ptr = readPubkey b.sPre ptr :=
    congrArg (memReadPubkey · ptr) (b.sPreCpi_mem hCpi)
  have bdPre : BucketDelta kind b.sPre sPost (b.dataPtr 0) (b.dataPtr 1) :=
    (BucketDelta.of_reads hd hm).trans bd.to_kind
  have k0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = b.key ⟨0, by omega⟩ :=
    b.lift_read_keyPtr (i := ⟨0, by omega⟩) dex.nd
  have linkPre : (Market.read b.sPre (b.dataPtr 1)).dex = b.key ⟨0, by omega⟩ :=
    (congrArg Market.dex hm.symm).trans (link.trans ((same _).trans k0))
  have bal := pb_trade_balance (sPost := sPost) b ⟨0, by omega⟩ ⟨1, by omega⟩ dex mkt bdPre linkPre mp
  exact pb_four_update b ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ dex mkt left right
    inv sums memory bal

end Commit

#print axioms trade_preserves_poolBucketSum
end Percolator.Verify.TypedPoolBucketT3
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPoolBucketT3."
