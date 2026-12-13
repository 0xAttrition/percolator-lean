import Percolator.Verify.TypedPoolBucketBase
import Percolator.Verify.TypedMarketSumsT4

/-! Multi-market `PoolBucketSum` commit helper for Op 23 (`tradeWithMatcher`) (Issue #136). -/

namespace Percolator.Verify.TypedPoolBucketT4Commit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TxCommitFrame Classical
open TypedMarketSumsTransport TypedMarketSumsT4 TypedTradeWire3
open TypedGenesisNonFlatBacking TypedPoolBucketBase

/-- Total pool bucket (`insurance` or `buffer`) across `k` leg markets. -/
def pSum (kind : UInt8) (ptr : Nat → Ptr) (k : Nat) (t : SvmState) : Nat :=
  sumListMap (fun j => mktPool kind (Market.read t (ptr j))) (List.range k)

theorem pSum_update {kind : UInt8} {ptr : Nat → Ptr} {k i : Nat} (hi : i < k) {s t : SvmState}
    (same : ∀ j, j < k → j ≠ i → Market.read t (ptr j) = Market.read s (ptr j)) :
    pSum kind ptr k t + mktPool kind (Market.read s (ptr i)) =
      pSum kind ptr k s + mktPool kind (Market.read t (ptr i)) := by
  have upd := sumListMap_update_nodup (fun j => mktPool kind (Market.read s (ptr j))) (List.range k) i
    (mktPool kind (Market.read t (ptr i))) List.nodup_range (List.mem_range.mpr hi)
  have eq := sumListMap_congr (fun j => mktPool kind (Market.read t (ptr j)))
    (fun j => if j = i then mktPool kind (Market.read t (ptr i)) else mktPool kind (Market.read s (ptr j)))
    (List.range k) fun j hj => by
      by_cases e : j = i
      · simp only [e, ite_true]
      · simp only [e, ite_false, same j (List.mem_range.mp hj) e]
  unfold pSum
  omega

theorem poolCreditAt_zero_off {kind : UInt8} {p d : Pubkey} {db : AccountDb} {keys : List Pubkey}
    (cover : ∀ k a, MarketAt p d db k a → k ∈ keys) {k : Pubkey} (no : k ∉ keys) :
    poolCreditAt kind p d db k = 0 := by
  unfold poolCreditAt accountCreditAt
  cases ha : db.accts k with
  | none => rfl
  | some a =>
    have live : ¬ (IsMktAcct p a ∧ (mktOf a).dex = d) := fun h => no (cover k a ⟨ha, h⟩)
    simp [live]

/-- Several changed market pool credits against one exact DEX bucket delta. -/
theorem poolBucketSum_of_multi_update {kind : UInt8} {p d : Pubkey} {db post : AccountDb}
    (h : PoolBucketSum kind p db d) (ks : List Pubkey) (nd : ks.Nodup)
    (cover : ∀ k a, MarketAt p d post k a → k ∈ ks ∨ ∃ old, MarketAt p d db k old)
    (other : ∀ k, k ∉ ks → poolCreditAt kind p d post k = poolCreditAt kind p d db k)
    (delta : dexPoolTotal kind (dexOf (post.acctOrEmpty d)) + sumListMap (poolCreditAt kind p d db) ks =
      dexPoolTotal kind (dexOf (db.acctOrEmpty d)) + sumListMap (poolCreditAt kind p d post) ks) :
    PoolBucketSum kind p post d := by
  classical
  obtain ⟨keys, knd, kcover, ksum⟩ := h
  let rest := keys.filter fun x => decide (x ∉ ks)
  have memK (k : Pubkey) : k ∈ ks ++ rest ↔ k ∈ ks ∨ k ∈ keys := by
    simp only [rest, List.mem_append, List.mem_filter, decide_eq_true_eq]
    by_cases hk : k ∈ ks
    · simp [hk]
    · simp [hk]
  have rnd : (ks ++ rest).Nodup := by
    refine List.nodup_append.mpr ⟨nd, knd.sublist List.filter_sublist, fun a ha b hb eq => ?_⟩
    have := (List.mem_filter.mp hb).2
    simp only [decide_eq_true_eq] at this
    exact this (eq ▸ ha)
  refine ⟨ks ++ rest, rnd, fun k a live => (memK k).mpr ?_, ?_⟩
  · exact (cover k a live).imp id fun ⟨old, hl⟩ => kcover k old hl
  · have dbSum : sumListMap (poolCreditAt kind p d db) (ks ++ rest) =
        dexPoolTotal kind (dexOf (db.acctOrEmpty d)) := by
      rw [← ksum]
      exact sumListMap_eq_of_zero_off _ rnd knd
        (fun k no => poolCreditAt_zero_off kcover fun mem => no ((memK k).mpr (Or.inr mem)))
        (fun k no => poolCreditAt_zero_off kcover no)
    have restEq : sumListMap (poolCreditAt kind p d post) rest =
        sumListMap (poolCreditAt kind p d db) rest :=
      sumListMap_congr _ _ _ fun k hk => other k (by simpa using (List.mem_filter.mp hk).2)
    rw [sumListMap_append] at dbSum ⊢
    omega

theorem pbCredit_cases {kind : UInt8} {p d dk : Pubkey} {db : AccountDb} {x : Pubkey} {a : ChainAcct}
    (h : db.accts x = some a) (live : IsMktAcct p a) (e : (mktOf a).dex = dk) :
    poolCreditAt kind p d db x = if d = dk then mktPool kind (mktOf a) else 0 := by
  rw [pbCredit_lookup h]
  by_cases hd : d = dk
  · subst hd
    simp only [live, e, and_self, ite_true, poolCredit_eq_mktPool]
  · have ne : ¬ (mktOf a).dex = d := fun h => hd (h.symm.trans e)
    simp only [ne, hd, and_false, ite_false]

/-- Op 23 commit: one DEX, two portfolios, `k` markets and one foreign context slot. -/
theorem pb_commit_multi {kind : UInt8} {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} {n : Nat}
    (b : TxSlotBundle c metas signers ix w.progId n) (k : Nat) (hk : 6 + k ≤ n)
    (i0 i1 i3 i5 : Fin n) (v0 : i0.val = 0) (v1 : i1.val = 1) (v3 : i3.val = 3) (v5 : i5.val = 5)
    (dex : Owned b i0 Dex.size MAGIC_DEX) (left : Owned b i1 PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b i3 PflOff.size MAGIC_PORTFOLIO)
    (mkt : ∀ j (hj : j < k), Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (inv : w.Inv c) (sums : PoolBucketSum kind w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots [i5.val] x ∨
      b.inDirtyDataSlots (i0.val :: i1.val :: i3.val :: (List.range k).map (6 + ·)) x))
    (own5 : ∃ oa, c.accts (b.key i5) = some oa ∧ oa.owner ≠ w.progId)
    (magic5 : ∀ a', (commitTx c metas signers sPost).accts (b.key i5) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET)
    (link : ∀ j, j < k → (Market.read b.sPre (b.dataPtr (6 + j))).dex = b.key i0)
    (mp : ∀ j, j < k → MktPres (Market.read b.sPre (b.dataPtr (6 + j)))
      (Market.read sPost (b.dataPtr (6 + j))))
    (delta : dexPoolTotal kind (Dex.read sPost (b.dataPtr i0.val)) +
        pSum kind (fun j => b.dataPtr (6 + j)) k b.sPre =
      dexPoolTotal kind (Dex.read b.sPre (b.dataPtr i0.val)) +
        pSum kind (fun j => b.dataPtr (6 + j)) k sPost) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  classical
  let kf : Nat → Pubkey := fun j => if h : 6 + j < n then b.key ⟨6 + j, h⟩ else w.dexKey
  have hkf (j : Nat) (hj : j < k) : kf j = b.key ⟨6 + j, by omega⟩ := by
    simp only [kf, show 6 + j < n by omega, dite_true]
  have nd : ((List.range k).map kf).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy ne e => by
      have hx := List.mem_range.mp hx
      have hy := List.mem_range.mp hy
      rw [hkf x hx, hkf y hy] at e
      exact b.key_ne (fun h => ne (by simpa using congrArg Fin.val h)) (mkt x hx).nd (mkt y hy).nd e)
      List.nodup_range)
  have hdr {i : Fin n} {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) (ne : i.val ≠ i5.val) :
      AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88 :=
    hdr_unchanged_of_memStackOr_dirtyDataSlots b mem o.nd (by simpa using ne)
  let D : Pubkey → Prop := fun x => x = b.key i5 ∨ x = b.key i0 ∨ x = b.key i1 ∨ x = b.key i3 ∨
    x ∈ (List.range k).map kf
  have fr := TypedMarketSumsTransport.avoid_frame b.hB mem (SlotsAvoid.union
    (SlotsAvoid.of_dirtySlots (b := b) (dirty := D) (slots := [i5.val]) fun i hi =>
      Or.inl (congrArg b.key (Fin.ext (List.mem_singleton.mp hi))))
    (SlotsAvoid.of_dirtyDataSlots (b := b) (dirty := D)
      (slots := i0.val :: i1.val :: i3.val :: (List.range k).map (6 + ·)) fun i hi => by
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hi
      rcases hi with e | e | e | ⟨j, hj, e⟩
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext e)))
      · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e)))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩))))
        rw [hkf j hj]
        exact congrArg b.key (Fin.ext e)))
  have rd := (readback_of_header (b := b) ⟨dex.nd, dex.wr⟩ (hdr dex (by omega))).1
  have rl := (readback_of_header (b := b) ⟨left.nd, left.wr⟩ (hdr left (by omega))).1
  have rr := (readback_of_header (b := b) ⟨right.nd, right.wr⟩ (hdr right (by omega))).1
  have kp (x : Pubkey) (hx : x ∉ (List.range k).map kf) :
      PBKeyPres kind w.progId w.dexKey c (commitTx c metas signers sPost) x := by
    by_cases e0 : x = b.key i0
    · subst x
      exact pbSized dex.old rd.lookup dex.is.2.1 (rd.data_size_eq.trans dex.is.2.1) (by decide)
    by_cases e1 : x = b.key i1
    · subst x
      exact pbSized left.old rl.lookup left.is.2.1 (rl.data_size_eq.trans left.is.2.1) (by decide)
    by_cases e3 : x = b.key i3
    · subst x
      exact pbSized right.old rr.lookup right.is.2.1 (rr.data_size_eq.trans right.is.2.1) (by decide)
    by_cases e5 : x = b.key i5
    · subst x
      obtain ⟨oa, ho, hne⟩ := own5
      refine pbNonlive_key (fun a ha live => hne ?_) (fun a ha live => ?_)
      · cases Option.some.inj (ho.symm.trans ha)
        exact live.1
      · rcases magic5 a ha with small | magic
        · have size := live.2.1
          change a.data.size = Market.size.toNat at size
          have := (by decide : 4 ≤ Market.size.toNat)
          omega
        · exact (by decide : MAGIC_MRET ≠ MAGIC_MARKET) (magic.symm.trans live.2.2)
    exact pbFramed fr fun h => h.elim e5 fun h => h.elim e0 fun h => h.elim e1 fun h => h.elim e3 hx
  refine poolBucketSum_of_multi_update sums _ nd (fun x a live => ?_) (fun x hx => (kp x hx).1) ?_
  · by_cases hx : x ∈ (List.range k).map kf
    · exact Or.inl hx
    · exact Or.inr ((kp x hx).2 a live)
  rw [sumListMap_map', sumListMap_map']
  have pre (j : Nat) (hj : j < k) : poolCreditAt kind w.progId w.dexKey c (kf j) =
      if w.dexKey = b.key i0 then mktPool kind (Market.read b.sPre (b.dataPtr (6 + j))) else 0 := by
    have pm := TxBuilderAuto.readStruct b (mkt j hj).nd (svm_codec Market) (mkt j hj).fits
    change Market.read b.sPre (b.dataPtr (6 + j)) = mktOf (b.acct ⟨6 + j, by omega⟩) at pm
    rw [hkf j hj, pbCredit_cases (mkt j hj).old ⟨(mkt j hj).is.1, (mkt j hj).is.2.1, (mkt j hj).is.2.2⟩
      (pm ▸ link j hj), pm]
  have post (j : Nat) (hj : j < k) :
      poolCreditAt kind w.progId w.dexKey (commitTx c metas signers sPost) (kf j) =
      if w.dexKey = b.key i0 then mktPool kind (Market.read sPost (b.dataPtr (6 + j))) else 0 := by
    obtain ⟨a, lookup, live, read⟩ := mkt_post b ⟨6 + j, by omega⟩ (mkt j hj)
      (hdr (mkt j hj) (by
        simp only [v5]
        omega)) (mp j hj)
    have dexEq : (mktOf a).dex = b.key i0 := by
      rw [read, (mp j hj).2.1]
      exact link j hj
    rw [hkf j hj, pbCredit_cases lookup live dexEq, read]
  rw [sumListMap_congr _ _ _ fun j hj => pre j (List.mem_range.mp hj),
    sumListMap_congr _ (fun j => if w.dexKey = b.key i0 then
      mktPool kind (Market.read sPost (b.dataPtr (6 + j))) else 0) _
      fun j hj => post j (List.mem_range.mp hj)]
  by_cases eq : w.dexKey = b.key i0
  · have readD : dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i0)) =
        Dex.read sPost (b.dataPtr i0.val) := rd.readStruct (svm_codec Dex)
      (by simpa only [dex.is.2.1] using Nat.le_refl Dex.size.toNat)
    have pd := TxBuilderAuto.readStruct b dex.nd (svm_codec Dex) dex.fits
    change Dex.read b.sPre (b.dataPtr i0.val) = dexOf (b.acct i0) at pd
    rw [eq, readD, show c.acctOrEmpty (b.key i0) = b.acct i0 from AgaveAuto.acctOrEmpty_eq_of_lookup dex.old, ← pd]
    simp only [← eq, ite_true]
    exact delta
  · have nD : ¬ D w.dexKey := by
      rintro (e | e | e | e | e)
      · obtain ⟨oa, ho, hne⟩ := own5
        obtain ⟨da, _, hda, live, _⟩ := inv
        cases Option.some.inj (ho.symm.trans (e ▸ hda))
        exact hne live.1
      · exact eq e
      · exact TypedChainSums.Transport.key_ne_dex b i1 inv left.old (left.is.2.1 ▸ by decide) e
      · exact TypedChainSums.Transport.key_ne_dex b i3 inv right.old (right.is.2.1 ▸ by decide) e
      · obtain ⟨j, hj, e⟩ := List.mem_map.mp e
        have hj := List.mem_range.mp hj
        rw [hkf j hj] at e
        exact TypedChainSums.Transport.key_ne_dex b ⟨6 + j, by omega⟩ inv (mkt j hj).old
          ((mkt j hj).is.2.1 ▸ by decide) e.symm
    obtain ⟨da, _, hda, _⟩ := inv
    obtain ⟨da', hp, _, bytes⟩ := fr.present _ _ nD hda
    simp only [eq, ite_false, Chain.acctOrEmpty, hp, hda, dexOf, bytes]

#print axioms pb_commit_multi
end Percolator.Verify.TypedPoolBucketT4Commit
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPoolBucketT4Commit."
