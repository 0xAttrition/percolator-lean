import Percolator.Verify.TypedCoreLiveFrameVault

/-!
Account-data framing for initialized foreign accounts and `Market.marketId` preservation
on live markets across all 8 Simple Core LiveOps (`initDex`, `createMarket`, `updateOracle`,
`initPortfolio`, `startWindDown`, `resolveMarket`, `closeAccount`, `setPortfolioMatcher`).
-/
namespace Percolator.Verify.TypedCoreLiveFrameSimple

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.Core Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedSimpleSpecs
open Percolator.Verify.TypedSimpleWire Percolator.Verify.TypedVaultSpecs
open Percolator.Verify.TypedCoreMarketIdKernels Percolator.Verify.TypedCoreLiveFrameVault
open Percolator.Verify.TypedInsuranceSpecs

private theorem slot_dirty' {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n}
    {i : Fin n} {a : ChainAcct} {sz : UInt64} {s t : SvmState}
    (nd : b.nonDup i = true) (h : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat)
    (hW : MemStackOr s t (inSpan (b.dataPtr i.val) sz)) :
    MemStackOr s t (b.inDirtyDataSlots [i.val]) :=
  hW.weaken fun _ => in_slot_dirty nd (List.mem_singleton_self _) h hs

private theorem pre_ok {α : Type} {m : SolanaM α} (hf : CpiHandlerFree m)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {p : Pubkey}
    {hCpi : VerifyCpiHandler} {a : α}
    (h : m (serializeTxWithCpi c metas sg ix p hCpi) = .ok a (serializeTxWithCpi c metas sg ix p hCpi)) :
    m (serializeTx c metas sg ix p) = .ok a (serializeTx c metas sg ix p) :=
  hf defaultCpiHandler _ _ _ h

private theorem simple_slot_frames {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n}
    {i : Fin n} {old : ChainAcct} {sz : UInt64} {t : SvmState}
    (nd : b.nonDup i = true) (hOld : c.accts (b.key i) = some old) (hOwn : old.owner = pid)
    (hSz : old.data.size = sz.toNat) (hW : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz))
    (hMid : ∀ m1 m2, c.accts (b.key i) = some m1 →
      (commitTx c metas sg t).accts (b.key i) = some m2 →
      isLiveMktAcct pid m1 → isLiveMktAcct pid m2 →
      byteArrayReadU64 m2.data MktOff.marketId.toNat =
        byteArrayReadU64 m1.data MktOff.marketId.toNat) :
    CoreOpFrames pid c (commitTx c metas sg t) :=
  frames_of_dirty_owned
    (TypedSimpleWire.accountFrame_of_avoid b.hB (slot_dirty' nd hOld hSz hW)
      (SlotsAvoid.of_dirtyDataSlots (b := b) (dirty := (· = b.key i)) (slots := [i.val]) fun _ hj =>
        congrArg b.key (Fin.ext (List.mem_singleton.mp hj))))
    (fun k e a ha => by
      subst e
      exact Option.some.inj (ha.symm.trans hOld) ▸ hOwn)
    (fun k e => by
      subst e
      exact hMid)

private theorem simple_dexMkt_af {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n}
    {i j : Fin n} {d m : ChainAcct} {t : SvmState}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    (hd : c.accts (b.key i) = some d) (hm : c.accts (b.key j) = some m)
    (sd : d.data.size = Dex.size.toNat) (sm : m.data.size = Market.size.toNat)
    (hFr : MemStackOr b.sPre t (fun x => inSpan (b.dataPtr i.val) Dex.size x ∨
      inSpan (b.dataPtr j.val) Market.size x)) :
    MemStackOr b.sPre t (b.inDirtyDataSlots [i.val, j.val]) ∧
    TypedSimpleWire.AccountFrame c (commitTx c metas sg t) (fun k => k = b.key i ∨ k = b.key j) := by
  have hD : MemStackOr b.sPre t (b.inDirtyDataSlots [i.val, j.val]) := hFr.weaken fun _ hx =>
    hx.elim (in_slot_dirty ni (List.mem_cons_self ..) hd sd)
      (in_slot_dirty nj (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hm sm)
  exact ⟨hD, TypedSimpleWire.accountFrame_of_avoid b.hB hD
    (SlotsAvoid.of_dirtyDataSlots (b := b) fun _ h => (List.mem_cons.mp h).imp
      (congrArg b.key ∘ Fin.ext) (congrArg b.key ∘ Fin.ext ∘ List.mem_singleton.mp))⟩

private theorem initDex_frames {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  obtain ⟨b, _, _, _, old, s4, hd, sd, mag, -, -, vsz, -, frame, -, tail⟩ :=
    initDex_effect hB hPol (Or.inr ⟨hNe22, h22⟩) (pre_ok (cpiFree_unpack_initDex _)) hRun
  have nd := b.allNonDup
  have inside : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have hFrAll : MemStackOr b.tx.sPre post (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan b.dexData Dex.size x ∨ b.tx.inDirtySlots [3] x) :=
    ((frame.weaken fun _ => Or.imp_right fun hit =>
      ⟨3, by decide, nd 3, withinSlot_full inside hit⟩).trans tail).weaken
      fun _ hx => hx.elim (Or.imp_right Or.inr) (Or.inr ∘ Or.inl)
  let D : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  have hAvD : SlotsAvoid c metas sg D (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0])
      (fun _ hi => Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))))).mono
      fun _ hx => in_slot_dirty (nd 0) (List.mem_singleton_self 0) hd sd hx
  have hAvV : SlotsAvoid c metas sg D (b.tx.inDirtySlots [3]) :=
    SlotsAvoid.of_dirtySlots (b := b.tx) fun _ hi =>
      Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  have hAF := TypedSimpleWire.accountFrame_of_avoid hB hFrAll
    (SlotsAvoid.union (lamports_avoid b.tx (nd 1)) (hAvD.union hAvV))
  have hNotD (k : Pubkey) (a : ChainAcct) (ha : c.accts k = some a)
      (hPos : 0 < a.data.size) (hMag : byteArrayReadU32 a.data 0 ≠ 0) : ¬ D k := by
    rintro (rfl | rfl)
    · exact hMag (Option.some.inj (ha.symm.trans hd) ▸ mag)
    · have hEq : b.tx.acct 3 = a := acct_eq b.tx (i := 3) ha
      rw [hEq] at vsz
      omega
  refine ⟨fun k a ha _ _ _ hPos hMag => hAF.present k a (hNotD k a ha hPos hMag) ha,
    fun k m1 m2 h1 h2 l1 _ => ?_⟩
  have hM1 : byteArrayReadU32 m1.data 0 = MAGIC_MARKET := l1.2.2
  have hMagNe : byteArrayReadU32 m1.data 0 ≠ 0 := hM1 ▸ by decide
  obtain ⟨a', ha', -, hdata⟩ := hAF.present k m1 (hNotD k m1 h1 (l1.2.1 ▸ by decide) hMagNe) h1
  cases Option.some.inj (h2.symm.trans ha')
  exact mid_eq_of_data hdata

private theorem createMarket_frames {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hRun : handleCreateMarket ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  obtain ⟨t, hDef, hComm⟩ := simple_default_run (o := .createMarket) (by simp) hRun
  rw [← hComm]
  obtain ⟨b, d, m, hd, hm, hDex, hMSz, hMag0, -, -, hFr, -, -, -, -⟩ := createMarket_effect hB hDef
  obtain ⟨_, hAF⟩ := simple_dexMkt_af (b.allNonDup 0) (b.allNonDup 1) hd hm hDex.2.1 hMSz hFr
  refine ⟨fun k a ha ho _ _ _ hMag => hAF.present k a ?_ ha, fun k m1 m2 h1 h2 l1 _ => ?_⟩
  · rintro (rfl | rfl)
    · exact ho (Option.some.inj (ha.symm.trans hd) ▸ hDex.1)
    · exact hMag (Option.some.inj (ha.symm.trans hm) ▸ hMag0)
  · have hND : ¬ (k = b.dexKey ∨ k = b.mktKey) := by
      rintro (rfl | rfl)
      · exact (by decide : Market.size.toNat ≠ Dex.size.toNat)
          (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans hd) ▸ hDex.2.1))
      · have hM1 : byteArrayReadU32 m1.data 0 = MAGIC_MARKET := l1.2.2
        exact (by decide : MAGIC_MARKET ≠ 0) (hM1.symm.trans (Option.some.inj (h1.symm.trans hm) ▸ hMag0))
    obtain ⟨a', ha', -, hdata⟩ := hAF.present k m1 hND h1
    cases Option.some.inj (h2.symm.trans ha')
    exact mid_eq_of_data hdata

private theorem updateOracle_frames {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hRun : handleUpdateOracle ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  obtain ⟨t, hDef, hComm⟩ := simple_default_run (o := .updateOracle) (by simp) hRun
  rw [← hComm]
  have eff := oracle_effect hB hDef
  obtain ⟨b, old, hOld, -⟩ := eff.1
  obtain ⟨hOwn, hSz, -, hWrt, hv, hW⟩ := eff.2 b old hOld
  refine simple_slot_frames (b.allNonDup 0) hOld hOwn hSz hW fun m1 m2 h1 h2 _ _ => ?_
  have hD := slot_dirty' (b.allNonDup 0) hOld hSz hW
  obtain ⟨m', hm', -, -, -, hR⟩ := Market.readBytes_commitTx b.tx rfl hD (b.allNonDup 0) h1
    (Option.some.inj (h1.symm.trans hOld) ▸ Nat.le_of_eq hSz.symm) hWrt
  have hEq2 : m2 = m' := Option.some.inj (h2.symm.trans hm')
  subst hEq2
  have hPre := Market.readBytes_eq_read_pre b.tx (b.allNonDup 0)
    (acct_eq b.tx hOld ▸ Nat.le_of_eq hSz.symm)
  have hEq := congrArg Market.marketId (oracleRules b hv hDef).2.2.2.2.2.2.2.2.2.2
  dsimp only at hEq
  change (Market.readBytes m2.data).marketId = (Market.readBytes m1.data).marketId
  have hR' : Market.readBytes m2.data = Market.read t b.mktData := hR
  have hPre' : Market.readBytes (b.tx.acct 0).data = Market.read b.tx.sPre b.mktData := hPre
  rw [hR', hEq, ← hPre', acct_eq b.tx h1]

private theorem resolveMarket_frames {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hRun : handleResolveMarket ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  obtain ⟨t, hDef, hComm⟩ := simple_default_run (o := .resolveMarket) (by simp) hRun
  rw [← hComm]
  obtain ⟨b, d, m, mid, hd, hm, hDl, hMkt, -, pf, hFr, -, rf4, hSw⟩ := (resolveMarket_effect hB hDef).2
  have hT : MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
    (hFr.weaken fun _ => Or.inr).trans_same ((TypedTradeWire1.sweepResolvedDust_frame pf hSw).weaken fun _ h =>
      h.imp (Percolator.Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
        (Percolator.Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide)))
  obtain ⟨hD, hAF⟩ := simple_dexMkt_af (b.allNonDup 0) (b.allNonDup 1) hd hm hDl.2.1 hMkt.2.1 hT
  refine frames_of_dirty_owned hAF (fun _ h _ ha => h.elim
    (fun e => Option.some.inj ((e ▸ ha).symm.trans hd) ▸ hDl.1)
    (fun e => Option.some.inj ((e ▸ ha).symm.trans hm) ▸ hMkt.1)) fun k h m1 m2 h1 h2 l1 _ => ?_
  rcases h with rfl | rfl
  · exact absurd (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans hd) ▸ hDl.2.1)) (by decide)
  · have hEq1 : m1 = m := Option.some.inj (h1.symm.trans hm)
    subst hEq1
    obtain ⟨m', hm', -, -, -, hR⟩ := Market.readBytes_commitTx b.tx rfl hD (b.allNonDup 1) hm
      (Nat.le_of_eq hMkt.2.1.symm) b.mkt_writable
    have hEq2 : m2 = m' := Option.some.inj (h2.symm.trans hm')
    subst hEq2
    have hR' : Market.readBytes m2.data = Market.read t b.mktData := hR
    change (Market.readBytes m2.data).marketId = (Market.readBytes m1.data).marketId
    rw [hR', sweepResolvedDust_mid pf hSw, rf4]
    rfl

private theorem closeAccount_frames {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hRun : handleCloseAccount ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  obtain ⟨t, hDef, hComm⟩ := simple_default_run (o := .closeAccount) (by simp) hRun
  rw [← hComm]
  obtain ⟨b, _, ne, _, wi, wj, own, sz, kind, len, fits, tail⟩ := closeAccount_effect hB hDef
  have fit4 : 4 ≤ sz.toNat := kind.elim (· ▸ by decide) (· ▸ by decide)
  have distinct : (0 : Fin 3) ≠ b.destCanon := fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)
  have info := readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := [])
    (s := b.tx.sPre) (MemStackOr.refl _ _) b.acc_nonDup
  change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
  rw [len] at info
  have hSz : (b.tx.acct 0).data.size = sz.toNat := info.symm
  have hold : c.accts b.accKey = some (b.tx.acct 0) :=
    present_of_data_size_pos (show 0 < (b.tx.acct 0).data.size by omega)
  obtain ⟨_, mid, hFr0, hLam, magic⟩ := closeTail b.tx b.acc_nonDup b.dest_canon_nonDup distinct
    wi wj len (Nat.le_of_eq hSz.symm) fit4 b.dest_canon_key tail
  have hAF := TypedSimpleWire.accountFrame_of_avoid hB (hFr0.trans_union hLam)
    ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun _ h =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h))).union
      ((lamports_avoid b.tx b.dest_canon_nonDup).union (lamports_avoid b.tx b.acc_nonDup)))
  refine frames_of_dirty_owned hAF
    (fun k e a ha => by
      subst e
      exact Option.some.inj (ha.symm.trans hold) ▸ own) fun k e m1 m2 h1 h2 _ l2 => ?_
  subst e
  have slot := b.tx.slot_info b.acc_nonDup
  have keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) : t.mem x = mid.mem x := by
    have lo := inSlotHeaderOrData_ge_accLo slot.1 slot.2.1 hx
    have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := lamports_avoid b.tx hj (D := fun _ => False)
      (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 b.acc_nonDup) id x hx
    exact hLam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) lo),
      not_or.mpr ⟨sep b.dest_canon_nonDup, sep b.acc_nonDup⟩⟩)
  have head := b.tx.hdr_unchanged_of_inDirtyDataSlots hFr0 b.acc_nonDup
  have valid := slot_spanValid (slot_base_span (b := b.tx) (i := 0) (w := 88)
    (by simp [slotSize, ABI.maxPermittedDataIncrease])) b.acc_nonDup
  have h4 : 4 ≤ (b.tx.acct 0).data.size := hSz ▸ fit4
  obtain ⟨aPost, haPost, -, -, -, -, -, hPostU32, -⟩ := b.tx.commitTx_dirty_readback t (i := 0)
    b.acc_nonDup hold wi
    (fun x hx => (keep (.inl hx)).trans ((head.subspan valid (off := 40) (subSz := 32) (by decide) x hx).symm))
    (fun x hx => (keep (.inr (.inl hx))).trans ((head.subspan valid (off := 80) (subSz := 8) (by decide) x hx).symm))
  have hm := (readU32_eq_of_memEqRange (a := b.tx.dataPtr 0) (s1 := t) (s2 := mid)
    (Nat.le_trans (Nat.add_le_add_left fit4 _) (Nat.le_of_lt (b.tx.slot_dataSpanValid_of_eq b.acc_nonDup len).2))
    (fun x hx => keep (.inr (.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left h4 _)⟩)))).trans magic
  cases Option.some.inj (h2.symm.trans haPost)
  have hClosed : byteArrayReadU32 m2.data 0 = MAGIC_CLOSED := by
    rw [hPostU32 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
    exact hm
  exact absurd (l2.2.2.symm.trans hClosed) (by decide)

/-- All 8 Simple Core LiveOps satisfy `CoreOpFrames`. -/
theorem simpleOps_coreOpFrames {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (op : LiveOp)
    (hScope : op ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio,
      .startWindDown, .resolveMarket, .closeAccount, .setPortfolioMatcher])
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hScope
  rcases hScope with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact initDex_frames hB hPol h22 hNe22 hRun
  · exact createMarket_frames hB hRun
  · exact updateOracle_frames hB hRun
  · obtain ⟨t, hDef, hComm⟩ := simple_default_run (o := .initPortfolio) (by simp) hRun
    rw [← hComm]
    obtain ⟨b, -, -, -⟩ := (initPortfolio_effect hB hDef).1
    obtain ⟨old, hOld, hSz, hMag0, hW⟩ := (initPortfolio_effect hB hDef).2 b
    have hAF := TypedSimpleWire.accountFrame_of_avoid hB (slot_dirty' (b.allNonDup 1) hOld hSz hW)
      (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.pflKey)) (slots := [1]) fun _ hj =>
        congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hj)))
    refine ⟨fun k a ha _ _ _ _ hMag =>
      hAF.present k a (fun e => hMag (Option.some.inj ((e ▸ ha).symm.trans hOld) ▸ hMag0)) ha,
      fun k m1 m2 h1 h2 l1 _ => ?_⟩
    have hM1 : byteArrayReadU32 m1.data 0 = MAGIC_MARKET := l1.2.2
    have hNe : k ≠ b.pflKey := fun e =>
      (by decide : MAGIC_MARKET ≠ 0) (hM1.symm.trans (Option.some.inj ((e ▸ h1).symm.trans hOld) ▸ hMag0))
    obtain ⟨a', ha', -, hdata⟩ := hAF.present k m1 hNe h1
    cases Option.some.inj (h2.symm.trans ha')
    exact mid_eq_of_data hdata
  · obtain ⟨t, hDef, hComm⟩ := simple_default_run (o := .startWindDown) (by simp) hRun
    rw [← hComm]
    obtain ⟨b, -, -, ⟨aPost, haPost, -, -, hR⟩, -⟩ := (startWindDown_effect hB hDef).1
    refine simple_slot_frames (b.allNonDup 0) b.mkt_some b.mkt_owner b.mkt_size
      ((startWindDown_effect hB hDef).2 b) fun m1 m2 h1 h2 _ _ => ?_
    cases Option.some.inj (h1.symm.trans b.mkt_some)
    cases Option.some.inj (h2.symm.trans haPost)
    exact congrArg Market.marketId hR
  · exact resolveMarket_frames hB hRun
  · exact closeAccount_frames hB hRun
  · obtain ⟨t, hDef, hComm⟩ := simple_default_run (o := .setPortfolioMatcher) (by simp) hRun
    rw [← hComm]
    obtain ⟨b, old, hOld, -⟩ := (setPortfolioMatcher_effect hB hDef).1
    obtain ⟨old', hOld', hOwn, hSz, -, hW⟩ := (setPortfolioMatcher_effect hB hDef).2 b
    cases hOld.symm.trans hOld'
    refine simple_slot_frames (b.allNonDup 0) hOld hOwn hSz hW fun m1 _ h1 _ l1 _ => ?_
    exact absurd (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans hOld) ▸ hSz)) (by decide)

#print axioms simpleOps_coreOpFrames
end Percolator.Verify.TypedCoreLiveFrameSimple
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreLiveFrameSimple."
