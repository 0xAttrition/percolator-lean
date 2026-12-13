import Percolator.Verify.TypedOiLeRawIdK
import Percolator.Verify.TypedOiLeRawVault
import Percolator.Verify.TypedOiLeRawCreate
import LeanSVM.Verify.Hygiene

/-!
# Simple Lifecycle Ops Preserve `AllMarketsOiLeRaw` (Issue #135)

All 8 simple lifecycle handlers (`initDex`, `createMarket`, `updateOracle`, `initPortfolio`,
`startWindDown`, `resolveMarket`, `closeAccount`, `setPortfolioMatcher`) preserve
`AllMarketsOiLeRaw`.
-/

namespace Percolator.Verify.TypedOiLeRawSimple

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame
open TypedSimpleWire TypedGenesisNonFlatBacking TypedPoolBucketBase TypedPoolBucketTransport
open TypedOiLeRawBase TypedOiLeRawIdK TypedOiLeRawVault TypedOiLeRawCreate

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {t : SvmState}

private theorem dirty01 {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    {i j : Fin n} {a1 a2 : ChainAcct} {sz1 sz2 : UInt64}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    (h1 : c.accts (b.key i) = some a1) (h2 : c.accts (b.key j) = some a2)
    (s1 : a1.data.size = sz1.toNat) (s2 : a2.data.size = sz2.toNat) :
    ∀ x, (inSpan (b.dataPtr i.val) sz1 x ∨ inSpan (b.dataPtr j.val) sz2 x) →
      b.inDirtyDataSlots [i.val, j.val] x := by
  intro x hx
  rcases hx with h | h
  · obtain ⟨k, hm, hnd, hs⟩ := TypedMarketSumsTransport.span_dirty b i ni h1 s1 x h
    exact ⟨k, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hm)), hnd, hs⟩
  · obtain ⟨k, hm, hnd, hs⟩ := TypedMarketSumsTransport.span_dirty b j nj h2 s2 x h
    exact ⟨k, List.mem_cons_of_mem _ (List.mem_singleton.mpr (List.mem_singleton.mp hm)), hnd, hs⟩

private theorem oiUpdateOracle (h : AllMarketsOiLeRaw w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    AllMarketsOiLeRaw w.progId w.dexKey (commitTx c metas signers t) := by
  obtain ⟨b, a, ha, _⟩ := (oracle_effect bounds run).1
  obtain ⟨_, sz, _, wr, hv, mem⟩ := (oracle_effect bounds run).2 b a ha
  have old : b.tx.acct 0 = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have eqPost := (TypedSimpleWire.oracleRules b hv run).2.2.2.2.2.2.2.2.2.2
  have frame := mem.weaken (TypedMarketSumsTransport.span_dirty b.tx 0 (b.allNonDup 0) ha sz)
  have fr := TypedMarketSumsTransport.avoid_frame bounds frame
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) (dirty := (· = b.mktKey)) fun i hi =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  intro k a' ha'
  by_cases eq : k = b.mktKey
  · subst k
    obtain ⟨a2, ha2, hown, _, _, read⟩ := Market.readBytes_commitTx b.tx rfl frame
      (b.allNonDup 0) ha (sz ▸ Nat.le_refl _) wr
    cases Option.some.inj (ha2.symm.trans ha'.1)
    have pre := Market.readBytes_eq_read_pre b.tx (b.allNonDup 0)
      (by simpa only [old, sz] using Nat.le_refl Market.size.toNat)
    have hP : mktOf a = Market.read b.tx.sPre b.mktData := (congrArg mktOf old.symm).trans pre
    have hR : mktOf a' = Market.read t b.mktData := read
    have hF := congrArg (fun m => (m.magic, m.dex, m.oiLong, m.oiShort, m.rawBasisLong, m.rawBasisShort)) eqPost
    simp only [Prod.mk.injEq] at hF
    obtain ⟨hMagic, hDex, h1, h2, h3, h4⟩ := hF
    rw [← hR, ← hP] at hMagic hDex h1 h2 h3 h4
    exact OiRawEq.toOiLeRaw ⟨h1, h2, h3, h4⟩
      (h b.mktKey a ⟨ha, ⟨hown.symm.trans ha'.2.1.1, sz, hMagic.symm.trans ha'.2.1.2.2⟩,
        hDex.symm.trans ha'.2.2⟩)
  · exact oiKey_of_framed h fr eq a' ha'

private theorem oiCreateMarket (h : AllMarketsOiLeRaw w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    AllMarketsOiLeRaw w.progId w.dexKey (commitTx c metas signers t) := by
  obtain ⟨b, d, m, hd, hm, dl, sm, _, wi, wj, mem, _, _⟩ := createMarket_effect bounds run
  obtain ⟨_, zero⟩ := create_oi_zero bounds run
  have frame := mem.weaken (dirty01 b.tx (i := 0) (j := 1) (b.allNonDup 0) (b.allNonDup 1) hd hm dl.2.1 sm)
  have fr := TypedMarketSumsTransport.avoid_frame bounds frame
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0, 1])
      (dirty := fun k => k = b.dexKey ∨ k = b.mktKey) fun i hi => by
        rcases List.mem_cons.mp hi with e | e
        · exact Or.inl (congrArg b.tx.key (Fin.ext e))
        · exact Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp e))))
  intro k a ha
  by_cases eqM : k = b.mktKey
  · subst k
    obtain ⟨a2, ha2, _, _, _, read⟩ := Market.readBytes_commitTx b.tx rfl frame (b.allNonDup 1) hm
      (sm ▸ Nat.le_refl _) wj
    cases Option.some.inj (ha2.symm.trans ha.1)
    have hr : mktOf a = Market.read t b.mktData := read
    rw [hr]
    exact zero
  by_cases eqD : k = b.dexKey
  · subst k
    have rd := (readback_of_header (b := b.tx) (i := 0) ⟨b.allNonDup 0, wi⟩
      (b.tx.hdr_unchanged_of_inDirtyDataSlots frame (b.allNonDup 0))).1
    have oldD : b.tx.acct 0 = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
    exact oiKey_of_sized rd.lookup (rd.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide) a ha
  exact oiKey_of_framed h fr (not_or.mpr ⟨eqD, eqM⟩) a ha

private theorem oiResolveMarket (h : AllMarketsOiLeRaw w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    AllMarketsOiLeRaw w.progId w.dexKey (commitTx c metas signers t) := by
  obtain ⟨b, d, m, _, hd, hm, dl, ml, _, pf, mem, _, rm, tail⟩ :=
    (resolveMarket_effect bounds run).2
  have frTail := (TypedTradeWire1.sweepResolvedDust_frame pf tail).weaken fun _ hx =>
    hx.imp (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
      (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide))
  have frame := ((mem.weaken fun _ => Or.inr).trans_same frTail).weaken
    (dirty01 b.tx (i := 0) (j := 1) (b.allNonDup 0) (b.allNonDup 1) hd hm dl.2.1 ml.2.1)
  have fr := TypedMarketSumsTransport.avoid_frame bounds frame
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0, 1])
      (dirty := fun k => k = b.dexKey ∨ k = b.mktKey) fun i hi => by
        rcases List.mem_cons.mp hi with e | e
        · exact Or.inl (congrArg b.tx.key (Fin.ext e))
        · exact Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp e))))
  intro k a ha
  by_cases eqM : k = b.mktKey
  · subst k
    obtain ⟨a2, ha2, _, _, _, read⟩ := Market.readBytes_commitTx b.tx rfl frame (b.allNonDup 1) hm
      (ml.2.1 ▸ Nat.le_refl _) b.mkt_writable
    cases Option.some.inj (ha2.symm.trans ha.1)
    have sw := sweep_oiRaw pf tail
    have eq1 : OiRawEq (mktOf m) (Market.read t b.mktData) := by
      unfold OiRawEq at sw ⊢
      rw [rm] at sw
      exact sw
    have ident := (TypedTradeWire1.sweepResolvedDust_id pf tail).1.2
    have hDex : (mktOf a).dex = (mktOf m).dex := by
      have hd1 : (mktOf a).dex = (Market.read t b.mktData).dex := congrArg Market.dex read
      rw [hd1, ident.2.1, rm]
    have old := h b.mktKey m ⟨hm, ml, hDex.symm.trans ha.2.2⟩
    have hr : mktOf a = Market.read t b.mktData := read
    rw [hr]
    exact eq1.toOiLeRaw old
  by_cases eqD : k = b.dexKey
  · subst k
    have rd := (readback_of_header (b := b.tx) (i := 0) ⟨b.allNonDup 0, b.dex_writable⟩
      (b.tx.hdr_unchanged_of_inDirtyDataSlots frame (b.allNonDup 0))).1
    have oldD : b.tx.acct 0 = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
    exact oiKey_of_sized rd.lookup (rd.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide) a ha
  exact oiKey_of_framed h fr (not_or.mpr ⟨eqD, eqM⟩) a ha

private theorem oiCloseAccount (h : AllMarketsOiLeRaw w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    AllMarketsOiLeRaw w.progId w.dexKey (commitTx c metas signers t) := by
  obtain ⟨b, _, ne, _, wi, wj, _, sz, sizes, len, fits, tail⟩ := closeAccount_effect bounds run
  have ni := b.acc_nonDup
  have nj := b.dest_canon_nonDup
  have info := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := [])
    (s := b.tx.sPre) (MemStackOr.refl _ _) ni
  change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
  rw [len] at info
  have hs : (b.tx.acct 0).data.size = sz.toNat := info.symm
  have fit4 : 4 ≤ sz.toNat := sizes.elim (· ▸ by decide) (· ▸ by decide)
  have hold : c.accts b.accKey = some (b.tx.acct 0) := present_of_data_size_pos (hs.symm ▸ by omega)
  obtain ⟨_, mid, mem, lam, magic⟩ := closeTail b.tx ni nj
    (fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)) wi wj len fits fit4 b.dest_canon_key tail
  have h4 : 4 ≤ (b.tx.acct 0).data.size := hs ▸ fit4
  have slot := b.tx.slot_info ni
  have keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) :
      t.mem x = mid.mem x := by
    have lo := inSlotHeaderOrData_ge_accLo slot.1 slot.2.1 hx
    have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := lamports_avoid b.tx hj (D := fun _ => False)
      (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hx
    exact lam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) lo), not_or.mpr ⟨sep nj, sep ni⟩⟩)
  have head := b.tx.hdr_unchanged_of_inDirtyDataSlots mem ni
  have valid := FrameAuto.slot_spanValid (FrameAuto.slot_base_span (b := b.tx) (i := 0) (w := 88)
    (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) ni
  have hm := (readU32_eq_of_memEqRange (a := b.tx.dataPtr 0) (s1 := t) (s2 := mid)
    (Nat.le_trans (Nat.add_le_add_left fit4 _) (Nat.le_of_lt (b.tx.slot_dataSpanValid_of_eq ni len).2))
    (fun x hx => keep (.inr (.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2
      (Nat.add_le_add_left h4 _)⟩)))).trans magic
  obtain ⟨a, ha, _, _, _, _, _, read, _⟩ := b.tx.commitTx_dirty_readback _ (i := 0) ni hold wi
    (fun x hx => (keep (.inl hx)).trans ((head.subspan valid (off := 40) (subSz := 32)
      (by decide) x hx).symm)) fun x hx => (keep (.inr (.inl hx))).trans
        ((head.subspan valid (off := 80) (subSz := 8) (by decide) x hx).symm)
  have retired : byteArrayReadU32 a.data 0 = MAGIC_CLOSED := by
    rw [read 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
    exact hm
  have fr := TypedMarketSumsTransport.avoid_frame bounds (mem.trans_union lam)
    ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun i hi =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))).union
        ((lamports_avoid b.tx nj).union (lamports_avoid b.tx ni)))
  intro k a' ha'
  by_cases eq : k = b.accKey
  · subst k
    cases Option.some.inj (ha.symm.trans ha'.1)
    exact ((by decide : MAGIC_MARKET ≠ MAGIC_CLOSED) (ha'.2.1.2.2.symm.trans retired)).elim
  · exact oiKey_of_framed h fr eq a' ha'

/-- All eight simple lifecycle handlers preserve `AllMarketsOiLeRaw`. -/
theorem simple_preserves_oiLeRaw {o : LiveOp} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher])
    (h : AllMarketsOiLeRaw w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    AllMarketsOiLeRaw w.progId w.dexKey (commitTx c metas signers sPost) := by
  by_cases init : o = .initDex
  · subst o
    exact oiInitDex_pres h bounds policy h22 run
  obtain ⟨t, run, commit⟩ := simple_default_run (by simpa [List.mem_cons, init] using scope) run
  rw [← commit]
  cases o
  all_goals simp at scope
  all_goals try contradiction
  case updateOracle => exact oiUpdateOracle h bounds run
  case createMarket => exact oiCreateMarket h bounds run
  case resolveMarket => exact oiResolveMarket h bounds run
  case closeAccount => exact oiCloseAccount h bounds run
  case startWindDown =>
    obtain ⟨b, _, _, ⟨a, ha, _, _, hdr⟩, _⟩ := (startWindDown_effect bounds run).1
    have mem := (startWindDown_effect bounds run).2 b
    have fr := TypedMarketSumsTransport.avoid_frame bounds
      (mem.weaken (TypedMarketSumsTransport.span_dirty b.tx 0 (b.allNonDup 0) b.mkt_some b.mkt_size))
      (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) (dirty := (· = b.mktKey)) fun i hi =>
        congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
    intro k a' ha'
    by_cases eq : k = b.mktKey
    · subst k
      cases Option.some.inj (ha.symm.trans ha'.1)
      change mktOf a = { mktOf b.mktAcct with status := STATUS_WINDDOWN } at hdr
      have hOi : OiRawEq (mktOf b.mktAcct) (mktOf a) := by
        rw [hdr]
        exact ⟨rfl, rfl, rfl, rfl⟩
      have hMagic : (mktOf b.mktAcct).magic = (mktOf a).magic := by
        rw [hdr]
      have hDex : (mktOf b.mktAcct).dex = (mktOf a).dex := by
        rw [hdr]
      exact hOi.toOiLeRaw (h b.mktKey b.mktAcct ⟨b.mkt_some, ⟨b.mkt_owner, b.mkt_size,
        hMagic.trans ha'.2.1.2.2⟩, hDex.trans ha'.2.2⟩)
    · exact oiKey_of_framed h fr eq a' ha'
  case' initPortfolio =>
    obtain ⟨b, _, ⟨a, ha, _, _, _, _⟩, _⟩ := (initPortfolio_effect bounds run).1
    obtain ⟨_, ho, sz, _, mem⟩ := (initPortfolio_effect bounds run).2 b
    let idx : Fin 3 := 1
  case' setPortfolioMatcher =>
    obtain ⟨b, _, ho, _, _, a, ha, _, sz, _, _, _⟩ := (setPortfolioMatcher_effect bounds run).1
    obtain ⟨_, ho', _, _, _, mem⟩ := (setPortfolioMatcher_effect bounds run).2 b
    cases Option.some.inj (ho.symm.trans ho')
    let idx : Fin 2 := 0
  all_goals
    have fr := TypedMarketSumsTransport.avoid_frame bounds mem
      ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.pflKey)) (slots := [idx.val]) fun i hi =>
        congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))).mono
          (TypedMarketSumsTransport.span_dirty b.tx _ (b.allNonDup idx) ho (by assumption)))
    intro k a' ha'
    by_cases eq : k = b.pflKey
    · subst k
      exact oiKey_of_sized ha (by assumption) (by decide) a' ha'
    · exact oiKey_of_framed h fr eq a' ha'

#print axioms simple_preserves_oiLeRaw

end Percolator.Verify.TypedOiLeRawSimple

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOiLeRawSimple."
