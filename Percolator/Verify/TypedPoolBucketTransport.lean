import Percolator.Verify.TypedPoolBucketBase

/-!
# Vault, Lifecycle, and Multi-Account Transport for `PoolBucketSum` (Issue #136)
-/

namespace Percolator.Verify.TypedPoolBucketTransport

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open TypedGenesisNonFlatBacking TypedPoolBucketBase
open TypedChainSums.Transport (key_ne_dex)

variable {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

theorem pbVault_frame {kind : UInt8} {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su sz magic}
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (pre : PreGen codec b sz magic) (out : PostGen codec b src dst mint amount du su hCpi sPost) :
    ∀ k, k ≠ b.key 1 → PBKeyPres kind w.progId w.dexKey c (commitTx c metas signers sPost) k := by
  intro k ne
  by_cases h0 : k = b.key 0
  · subst k
    obtain ⟨a, ha, _, hs, _⟩ := out.dexCommit
    exact pbSized pre.dexPresent ha pre.dexSize (hs.trans pre.dexSize) (by decide)
  have tokSlotPres (i : Fin 7) (hi : i = src ∨ i = dst) :
      PBKeyPres kind w.progId w.dexKey c (commitTx c metas signers sPost) (b.key i) := by
    rcases out.tokProg with hTok1 | hTok22
    · let spl := out.spl hTok1
      rcases hi with rfl | rfl
      · obtain ⟨a, ha, _, sz, _⟩ := spl.srcCommit
        exact pbSized (TypedToken2022Vault.token_slot_present spl.srcSize) ha spl.srcSize sz (by decide)
      · obtain ⟨a, ha, _, sz, _⟩ := spl.dstCommit
        exact pbSized (TypedToken2022Vault.token_slot_present spl.dstSize) ha spl.dstSize sz (by decide)
    · by_cases hOwn : (b.acct i).owner = splToken2022ProgId
      · refine pbNonlive_key (fun a ha hm => ?_) (fun a' ha' hm => ?_)
        · have e : a.owner = splToken2022ProgId :=
            (congrArg (·.owner) (acctOrEmpty_eq_of_lookup ha)).symm.trans hOwn
          exact w.hProgNe2022 (hm.1.symm.trans e)
        · exact out.tok22NoEsc hTok22 h22 i hi hOwn a' ha' hm.1
      · obtain ⟨hKeep, hKeepN⟩ := out.tok22Keep hTok22 i hi hOwn
        exact pbFramed (D := fun x => x ≠ b.key i) ⟨fun _ a hn ha => by
          simp only [ne_eq, Decidable.not_not] at hn
          subst hn
          exact hKeep a ha,
          fun _ hn hNone a' ha' => by
            simp only [ne_eq, Decidable.not_not] at hn
            subst hn
            exact hKeepN hNone a' ha'⟩ (by simp)
  by_cases hs : k = b.key src
  · subst k
    exact tokSlotPres src (.inl rfl)
  by_cases hd : k = b.key dst
  · subst k
    exact tokSlotPres dst (.inr rfl)
  apply pbFramed (D := fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
  · exact ⟨fun k a hn hp => by
      obtain ⟨a', ha, ho, hd⟩ := out.others k a (fun h => hn (.inl h))
        (fun h => hn (.inr (.inl h))) (fun h => hn (.inr (.inr (.inl h))))
        (fun h => hn (.inr (.inr (.inr h)))) hp
      exact ⟨a', ha, ho, hd⟩,
      fun k hn => out.othersNone k (fun h => hn (.inl h)) (fun h => hn (.inr (.inl h)))
        (fun h => hn (.inr (.inr (.inl h)))) (fun h => hn (.inr (.inr (.inr h))))⟩
  · simp only [h0, ne, hs, hd, or_self, not_false_eq_true]

theorem pbVault_capital {kind : UInt8} {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su sz magic}
    (inv : w.Inv c) (pre : PreGen codec b sz magic)
    (out : PostGen codec b src dst mint amount du su hCpi sPost)
    (different : sz.toNat ≠ Dex.size.toNat)
    (same : ∀ d, dexPoolTotal kind (du d) = dexPoolTotal kind d) :
    dexPoolTotal kind (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)) =
      dexPoolTotal kind (dexOf (c.acctOrEmpty w.dexKey)) := by
  obtain ⟨d, _, hd, live, _⟩ := inv
  have ne {i : Fin 7} {sz : Nat} (hs : (b.acct i).data.size = sz) (hne : sz ≠ Dex.size.toNat) :
      w.dexKey ≠ b.key i := by
    intro eq
    have read : b.acct i = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, hd]
    exact hne (hs.symm.trans (read ▸ live.2.1))
  by_cases eq : w.dexKey = b.key 0
  · obtain ⟨a, ha, _, _, hr⟩ := out.dexCommit
    simp only [Chain.acctOrEmpty, eq, ha, pre.dexPresent, dexOf, hr, same]
  · rcases out.tokProg with hTok1 | hTok22
    · let spl := out.spl hTok1
      obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize different)
        (ne spl.srcSize (by decide)) (ne spl.dstSize (by decide)) hd
      simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
    · by_cases hs : w.dexKey = b.key src
      · have not22 : (b.acct src).owner ≠ splToken2022ProgId := by
          have rd : b.acct src = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hs, hd]
          rw [rd, live.1]
          exact w.hProgNe2022
        obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 src (.inl rfl) not22).1 d (hs ▸ hd)
        have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
        have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
          AgaveAuto.acctOrEmpty_eq_of_lookup (hs ▸ ha)
        simp only [hPost, hPre, dexOf, bytes]
      · by_cases hdst : w.dexKey = b.key dst
        · have not22 : (b.acct dst).owner ≠ splToken2022ProgId := by
            have rd : b.acct dst = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hdst, hd]
            rw [rd, live.1]
            exact w.hProgNe2022
          obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 dst (.inr rfl) not22).1 d (hdst ▸ hd)
          have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
          have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
            AgaveAuto.acctOrEmpty_eq_of_lookup (hdst ▸ ha)
          simp only [hPost, hPre, dexOf, bytes]
        · obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize different) hs hdst hd
          simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]

theorem pbVault_market {kind : UInt8} {b : TxSlotBundle c metas signers ix w.progId 7}
    {src dst mint amount du su}
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (inv : w.Inv c) (h : PoolBucketSum kind w.progId c w.dexKey)
    (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (out : PostGen (svm_codec Market) b src dst mint amount du su hCpi sPost)
    (link : (mktOf (b.acct 1)).dex = b.key 0)
    (fields : ∀ f, (su f).magic = f.magic ∧ (su f).dex = f.dex)
    (balance : w.dexKey = b.key 0 →
      dexPoolTotal kind (du (dexOf (b.acct 0))) + poolCredit kind (b.acct 1) =
        dexPoolTotal kind (dexOf (b.acct 0)) + mktPool kind (su (mktOf (b.acct 1)))) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨a, ha, ho, hs, hr⟩ := out.stateCommit
  change mktOf a = su (mktOf (b.acct 1)) at hr
  have oldLive : IsMktAcct w.progId (b.acct 1) := ⟨pre.stOwner, pre.stSize, pre.stMagic⟩
  have newLive : IsMktAcct w.progId a :=
    ⟨ho.trans pre.stOwner, hs.trans pre.stSize,
      (congrArg Market.magic hr).trans ((fields _).1.trans pre.stMagic)⟩
  have dexEq : (mktOf a).dex = (mktOf (b.acct 1)).dex := (congrArg Market.dex hr).trans (fields _).2
  apply PoolBucketSum.of_single_update (key := b.key 1) h
  · intro k a hl
    by_cases eq : k = b.key 1
    · exact Or.inl eq
    · exact Or.inr ((pbVault_frame (kind := kind) h22 pre out k eq).2 a hl)
  · exact fun k ne => (pbVault_frame h22 pre out k ne).1
  · rw [pbCredit_lookup pre.stPresent, pbCredit_lookup ha]
    simp only [oldLive, newLive, true_and, dexEq, link]
    by_cases eq : w.dexKey = b.key 0
    · obtain ⟨d, hd, _, _, read⟩ := out.dexCommit
      have cap := balance eq
      simp only [Chain.acctOrEmpty, eq, hd, pre.dexPresent, dexOf, read]
      simp only [ite_true, poolCredit_eq_mktPool, hr] at cap ⊢
      exact cap
    · have unchanged : dexPoolTotal kind (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)) =
          dexPoolTotal kind (dexOf (c.acctOrEmpty w.dexKey)) := by
        obtain ⟨d, _, hd, live, _⟩ := inv
        have ne {i : Fin 7} {sz : Nat} (hs : (b.acct i).data.size = sz) (hne : sz ≠ Dex.size.toNat) :
            w.dexKey ≠ b.key i := by
          intro he
          have rd : b.acct i = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← he, hd]
          exact hne (hs.symm.trans (rd ▸ live.2.1))
        rcases out.tokProg with hTok1 | hTok22
        · let spl := out.spl hTok1
          obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize (by decide))
            (ne spl.srcSize (by decide)) (ne spl.dstSize (by decide)) hd
          simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
        · by_cases hs : w.dexKey = b.key src
          · have not22 : (b.acct src).owner ≠ splToken2022ProgId := by
              have rd : b.acct src = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hs, hd]
              rw [rd, live.1]
              exact w.hProgNe2022
            obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 src (.inl rfl) not22).1 d (hs ▸ hd)
            have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
            have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
              AgaveAuto.acctOrEmpty_eq_of_lookup (hs ▸ ha)
            simp only [hPost, hPre, dexOf, bytes]
          · by_cases hdst : w.dexKey = b.key dst
            · have not22 : (b.acct dst).owner ≠ splToken2022ProgId := by
                have rd : b.acct dst = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hdst, hd]
                rw [rd, live.1]
                exact w.hProgNe2022
              obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 dst (.inr rfl) not22).1 d (hdst ▸ hd)
              have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
              have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
                AgaveAuto.acctOrEmpty_eq_of_lookup (hdst ▸ ha)
              simp only [hPost, hPre, dexOf, bytes]
            · obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize (by decide)) hs hdst hd
              simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
      simp only [Ne.symm eq, ite_false, Nat.add_zero, unchanged]

theorem pbTwo_update {kind : UInt8} {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i j : Fin n) {d m : ChainAcct} (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    (wi : metaIsWritable metas (b.key i) = true) (wj : metaIsWritable metas (b.key j) = true)
    (hd : c.accts (b.key i) = some d) (hm : c.accts (b.key j) = some m)
    (dl : IsDexAcct w.progId d) (sm : m.data.size = Market.size.toNat)
    (inv : w.Inv c) (h : PoolBucketSum kind w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (fun x =>
      inSpan (b.dataPtr i.val) Dex.size x ∨ inSpan (b.dataPtr j.val) Market.size x))
    (balance : ∀ a, (commitTx c metas signers sPost).accts (b.key j) = some a →
      a.owner = m.owner → a.data.size = m.data.size → mktOf a = Market.read sPost (b.dataPtr j.val) →
      (if w.dexKey = b.key i then dexPoolTotal kind (Dex.read sPost (b.dataPtr i.val))
        else dexPoolTotal kind (dexOf (c.acctOrEmpty w.dexKey))) + poolCreditAt kind w.progId w.dexKey c (b.key j) =
      dexPoolTotal kind (dexOf (c.acctOrEmpty w.dexKey)) +
        (if IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey then poolCredit kind a else 0)) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  have fr := TypedMarketSumsTransport.avoid_frame b.hB (mem.weaken fun x hx => hx.elim
    (in_slot_dirty ni (by simp : i.val ∈ [i.val, j.val]) hd dl.2.1)
    (in_slot_dirty nj (by simp : j.val ∈ [i.val, j.val]) hm sm))
    (SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [i.val, j.val])
      (dirty := fun k => k = b.key i ∨ k = b.key j) fun k hk => by
        rcases List.mem_cons.mp hk with hk | hk
        · exact Or.inl (congrArg b.key (Fin.ext hk))
        · exact Or.inr (congrArg b.key (Fin.ext (List.mem_singleton.mp hk))))
  have frame := mem.weaken fun x hx => hx.elim
    (in_slot_dirty ni (by simp : i.val ∈ [i.val, j.val]) hd dl.2.1)
    (in_slot_dirty nj (by simp : j.val ∈ [i.val, j.val]) hm sm)
  have rd := (readback_of_header (b := b) ⟨ni, wi⟩ (b.hdr_unchanged_of_inDirtyDataSlots frame ni)).1
  have rm := (readback_of_header (b := b) ⟨nj, wj⟩ (b.hdr_unchanged_of_inDirtyDataSlots frame nj)).1
  have oldD : b.acct i = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
  have oldM : b.acct j = m := AgaveAuto.acctOrEmpty_eq_of_lookup hm
  apply PoolBucketSum.of_single_update (key := b.key j) h
  · intro k a live
    by_cases eq : k = b.key j
    · exact .inl eq
    · by_cases eqD : k = b.key i
      · subst k
        exact .inr ((pbSized (kind := kind) hd rd.lookup dl.2.1
          (rd.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide)).2 a live)
      · exact .inr ((pbFramed (kind := kind) fr (not_or.mpr ⟨eqD, eq⟩)).2 a live)
  · intro k ne
    by_cases eqD : k = b.key i
    · subst k
      exact (pbSized hd rd.lookup dl.2.1 (rd.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide)).1
    · exact (pbFramed fr (not_or.mpr ⟨eqD, ne⟩)).1
  · have localBalance := balance _ rm.lookup (rm.owner_eq.trans (congrArg ChainAcct.owner oldM))
      (rm.data_size_eq.trans (congrArg (fun a : ChainAcct => a.data.size) oldM))
      (rm.readStruct (svm_codec Market) (by simpa only [oldM, sm] using Nat.le_refl Market.size.toNat))
    rw [pbCredit_lookup rm.lookup]
    have readD : dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) =
        Dex.read sPost (b.dataPtr i.val) := rd.readStruct (svm_codec Dex)
          (by simpa only [oldD, dl.2.1] using Nat.le_refl Dex.size.toNat)
    by_cases eq : w.dexKey = b.key i
    · simpa only [eq, ite_true, readD] using localBalance
    · have ne := key_ne_dex b j inv hm (sm ▸ by decide)
      obtain ⟨da, _, hda, live, _⟩ := inv
      obtain ⟨da', hp, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨eq, ne⟩) hda
      simp only [eq, ite_false] at localBalance
      simpa only [Chain.acctOrEmpty, hp, hda, dexOf, bytes] using localBalance

theorem pbOne_market {kind : UInt8} {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i : Fin n) {m : ChainAcct} (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true)
    (hm : c.accts (b.key i) = some m) (sm : m.data.size = Market.size.toNat)
    (inv : w.Inv c) (h : PoolBucketSum kind w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (inSpan (b.dataPtr i.val) Market.size))
    (fields : ∀ a, (commitTx c metas signers sPost).accts (b.key i) = some a →
      ((mktOf a).magic, (mktOf a).dex, mktPool kind (mktOf a)) =
        ((mktOf m).magic, (mktOf m).dex, mktPool kind (mktOf m))) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  have dirty := mem.weaken (TypedMarketSumsTransport.span_dirty b i nd hm sm)
  have rb := (readback_of_header (b := b) ⟨nd, wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots dirty nd)).1
  have old : b.acct i = m := AgaveAuto.acctOrEmpty_eq_of_lookup hm
  have f := fields _ rb.lookup
  apply pbOne_pres inv h (TypedMarketSumsTransport.avoid_frame b.hB dirty (SlotsAvoid.of_dirtyDataSlots (b := b)
    (dirty := (· = b.key i)) (slots := [i.val]) fun _ hi => congrArg b.key (Fin.ext (List.mem_singleton.mp hi))))
    (key_ne_dex b i inv hm (sm ▸ by decide))
  exact (pbPair hm rb.lookup (by
    simp only [IsMktAcct, rb.owner_eq, rb.data_size_eq, old, (Prod.mk.inj f).1,
      (Prod.mk.inj (Prod.mk.inj f).2).1])
    (Prod.mk.inj (Prod.mk.inj f).2).2).1

#print axioms pbVault_market
#print axioms pbTwo_update

end Percolator.Verify.TypedPoolBucketTransport

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPoolBucketTransport."
