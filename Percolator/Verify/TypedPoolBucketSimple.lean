import Percolator.Verify.TypedPoolBucketVault

/-!
# Simple Lifecycle Ops Preserve `PoolBucketSum` (Issue #136)

All 8 simple lifecycle handlers (`initDex`, `createMarket`, `updateOracle`, `initPortfolio`,
`startWindDown`, `resolveMarket`, `closeAccount`, `setPortfolioMatcher`) preserve
`PoolBucketSum kind` for both `kind = 0` (insurance) and `kind ≠ 0` (buffer).
-/

namespace Percolator.Verify.TypedPoolBucketSimple

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open TypedGenesisNonFlatBacking TypedPoolBucketBase TypedPoolBucketTransport TypedPoolBucketVault
open TypedChainSums.Transport (key_ne_dex)

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

private theorem mktPool_zero_of_mc_zero (kind : UInt8) {m : Market} (h : mc m = 0) :
    mktPool kind m = 0 := by
  unfold mc at h
  unfold mktPool
  cases h0 : (kind == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [↓reduceIte]
    omega

/-- All eight lifecycle handlers preserve `PoolBucketSum kind`. -/
theorem simple_preserves_poolBucketSum {kind : UInt8} {o : LiveOp}
    (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher])
    (inv : w.Inv c) (h : PoolBucketSum kind w.progId c w.dexKey)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  by_cases init : o = .initDex
  · subst o
    exact pbInitDex_sums inv h bounds policy h22 run
  · obtain ⟨t, run, commit⟩ := simple_default_run (by simpa [List.mem_cons, init] using scope) run
    rw [← commit]
    cases o
    all_goals simp at scope
    all_goals try contradiction
    case updateOracle =>
      obtain ⟨b, a, ha, _⟩ := (oracle_effect bounds run).1
      obtain ⟨_, sz, _, wr, hv, mem⟩ := (oracle_effect bounds run).2 b a ha
      have old : b.tx.acct 0 = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
      have eqPost := (TypedSimpleWire.oracleRules b hv run).2.2.2.2.2.2.2.2.2.2
      apply pbOne_market b.tx 0 (b.allNonDup 0) wr ha sz inv h mem
      intro a' ha'
      have frame := mem.weaken (TypedMarketSumsTransport.span_dirty b.tx 0 (b.allNonDup 0) ha sz)
      obtain ⟨a2, ha2, _, _, _, read⟩ := Market.readBytes_commitTx b.tx rfl frame
        (b.allNonDup 0) ha (sz ▸ Nat.le_refl _) wr
      cases Option.some.inj (ha2.symm.trans ha')
      have pre := Market.readBytes_eq_read_pre b.tx (b.allNonDup 0)
        (by simpa only [old, sz] using Nat.le_refl Market.size.toNat)
      have hR : mktOf a' = Market.read t b.mktData := read
      have hP : mktOf a = Market.read b.tx.sPre b.mktData := (congrArg mktOf old.symm).trans pre
      rw [hR, hP]
      have hFields := congrArg (fun m => (m.magic, m.dex, mktPool kind m)) eqPost
      simpa only [mktPool] using hFields
    case startWindDown =>
      obtain ⟨b, _, _, ⟨a, ha, _, _, hdr⟩, _⟩ := (startWindDown_effect bounds run).1
      have mem := (startWindDown_effect bounds run).2 b
      apply pbOne_market b.tx 0 (b.allNonDup 0) b.mkt_writable b.mkt_some b.mkt_size inv h mem
      intro a' ha'
      cases Option.some.inj (ha.symm.trans ha')
      exact congrArg (fun m => (m.magic, m.dex, mktPool kind m)) hdr
    case createMarket =>
      obtain ⟨b, d, m, hd, hm, dl, sm, magic, wi, wj, mem, read, _⟩ := createMarket_effect bounds run
      obtain ⟨b', zero⟩ := create_zero bounds run
      apply pbTwo_update b.tx 0 1 (b.allNonDup 0) (b.allNonDup 1) wi wj hd hm dl sm inv h mem
      intro a _ _ _ hr
      change (if w.dexKey = b.dexKey then dexPoolTotal kind (Dex.read t b.dexData) else _) +
        poolCreditAt kind w.progId w.dexKey c b.mktKey = _
      have no : ¬ IsMktAcct w.progId m := fun live =>
        (by decide : MAGIC_MARKET ≠ 0) (live.2.2.symm.trans magic)
      have za : poolCredit kind a = 0 :=
        mktPool_zero_of_mc_zero kind ((congrArg mc hr).trans zero)
      rw [pbCredit_lookup hm]
      simp only [no, false_and, ite_false, za, ite_self, read]
      split
      · rename_i eq
        simp only [Chain.acctOrEmpty, eq, hd]
        rfl
      · rfl
    case resolveMarket =>
      obtain ⟨b, d, m, mid, hd, hm, dl, ml, link, pf, mem, rd, rm, tail⟩ :=
        (resolveMarket_effect bounds run).2
      have fr := (TypedTradeWire1.sweepResolvedDust_frame pf tail).weaken fun _ hx =>
        hx.imp (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
          (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide))
      apply pbTwo_update b.tx 0 1 (b.allNonDup 0) (b.allNonDup 1) b.dex_writable b.mkt_writable
        hd hm dl ml.2.1 inv h ((mem.weaken fun _ => Or.inr).trans_same fr)
      intro a _ own sz hr
      change (if w.dexKey = b.dexKey then dexPoolTotal kind (Dex.read t b.dexData) else _) +
        poolCreditAt kind w.progId w.dexKey c b.mktKey = _
      have rmMagic := congrArg Market.magic rm
      have rmDex := congrArg Market.dex rm
      have ident := (TypedTradeWire1.sweepResolvedDust_id pf tail).1.2
      have magic : (mktOf a).magic = (mktOf m).magic :=
        (congrArg Market.magic hr).trans (ident.1.trans rmMagic)
      have dex : (mktOf a).dex = (mktOf m).dex :=
        (congrArg Market.dex hr).trans (ident.2.1.trans rmDex)
      have live : IsMktAcct w.progId a := ⟨own.trans ml.1, sz.trans ml.2.1, magic.trans ml.2.2⟩
      rw [pbCredit_lookup hm]
      simp only [ml, live, true_and, dex, link]
      by_cases eq : w.dexKey = b.dexKey
      · simp only [eq, ite_true, Chain.acctOrEmpty, hd]
        have delta := sweep_bucketDelta (kind := kind) pf tail
        unfold BucketDelta at delta
        rw [rd, rm] at delta
        exact delta.trans (congrArg (fun m => dexPoolTotal kind (dexOf d) + mktPool kind m) hr.symm)
      · simp only [eq, Ne.symm eq, ite_false, Nat.add_zero]
    case closeAccount =>
      obtain ⟨b, _, ne, _, wi, wj, _, sz, sizes, len, fits, tail⟩ := closeAccount_effect bounds run
      have ni := b.acc_nonDup
      have nj := b.dest_canon_nonDup
      have info := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := [])
        (s := b.tx.sPre) (MemStackOr.refl _ _) ni
      change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
      rw [len] at info
      have hs : (b.tx.acct 0).data.size = sz.toNat := info.symm
      have fit4 : 4 ≤ sz.toNat := sizes.elim (· ▸ by decide) (· ▸ by decide)
      have pos : 0 < (b.tx.acct 0).data.size := by omega
      have hold : c.accts b.accKey = some (b.tx.acct 0) := present_of_data_size_pos pos
      obtain ⟨_, mid, mem, lam, magic⟩ := closeTail b.tx ni nj
        (fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)) wi wj len fits fit4
        b.dest_canon_key tail
      have h4 : 4 ≤ (b.tx.acct 0).data.size := hs ▸ fit4
      have slot := b.tx.slot_info ni
      have keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) :
          t.mem x = mid.mem x := by
        have lo := inSlotHeaderOrData_ge_accLo slot.1 slot.2.1 hx
        have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := lamports_avoid b.tx hj (D := fun _ => False)
          (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hx
        exact lam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) lo),
          not_or.mpr ⟨sep nj, sep ni⟩⟩)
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
      apply pbOne_pres inv h (TypedMarketSumsTransport.avoid_frame bounds (mem.trans_union lam)
        ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun i hi =>
          congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))).union
            ((lamports_avoid b.tx nj).union (lamports_avoid b.tx ni))))
        (key_ne_dex b.tx 0 inv hold
          (sizes.elim (fun eq => hs.trans (congrArg UInt64.toNat eq) ▸ by decide)
            (fun eq => hs.trans (congrArg UInt64.toNat eq) ▸ by decide)))
      have ha' : (commitTx c metas signers t).accts b.accKey = some a := ha
      rw [pbCredit_lookup hold, pbCredit_lookup ha']
      have no : ¬ IsMktAcct w.progId a := fun live =>
        (by decide : MAGIC_MARKET ≠ MAGIC_CLOSED) (live.2.2.symm.trans retired)
      simp only [no, false_and, ite_false]
      by_cases live : IsMktAcct w.progId (b.tx.acct 0) ∧ (mktOf (b.tx.acct 0)).dex = w.dexKey
      · have hz := close_zero_market b bounds run hold live.1
        have zp : poolCredit kind (b.tx.acct 0) = 0 := mktPool_zero_of_mc_zero kind hz
        simp only [zp, ite_self]
      · simp only [live, ite_false]
    case' initPortfolio =>
      obtain ⟨b, _, ⟨a, ha, _, _, hdr, _⟩, _⟩ := (initPortfolio_effect bounds run).1
      obtain ⟨old, ho, sz, _, mem⟩ := (initPortfolio_effect bounds run).2 b
      let idx : Fin 3 := 1
      have nd := b.allNonDup idx
      have ne := key_ne_dex b.tx 1 inv ho (sz ▸ by decide)
    case' setPortfolioMatcher =>
      obtain ⟨b, old, ho, _, _, a, ha, own, sz, hdr, _, _⟩ := (setPortfolioMatcher_effect bounds run).1
      obtain ⟨old', ho', owner, size, magic, mem⟩ := (setPortfolioMatcher_effect bounds run).2 b
      cases Option.some.inj (ho.symm.trans ho')
      have sz := size
      let idx : Fin 2 := 0
      have nd := b.allNonDup idx
      have ne := key_ne_dex b.tx 0 inv ho (sz ▸ by decide)
    all_goals
      apply pbOne_pres inv h (TypedMarketSumsTransport.avoid_frame bounds mem
        ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.pflKey))
          (slots := [idx.val]) fun i hi => congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))).mono
            (TypedMarketSumsTransport.span_dirty b.tx _ nd ho sz))) ne
      exact (pbSized ho ha sz (by assumption) (by decide)).1

#print axioms simple_preserves_poolBucketSum

end Percolator.Verify.TypedPoolBucketSimple

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPoolBucketSimple."
