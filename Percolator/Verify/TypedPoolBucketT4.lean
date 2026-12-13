import Percolator.Verify.TypedPoolBucketT4Loop

/-! Op 23 (`tradeWithMatcher`) preserves `PoolBucketSum kind` (Issue #136). -/

namespace Percolator.Verify.TypedPoolBucketT4

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ChainLegSum
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition TypedTradeWire3 TypedMarketSumsT1 TypedMarketSumsT3
open TypedMarketSumsT4 TypedChainSums TypedMarketSumsTransport TxCommitFrame CpiInvokeAuto Classical
open TypedGenesisNonFlatBacking TypedPoolBucketBase TypedPoolBucketT4Commit TypedPoolBucketT4Loop

private structure Op23PreSettle {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix w.progId metas.length) (sPost : SvmState) where
  k8 : UInt8
  hk8 : k8.toUInt64.toNat ≤ 8
  hMLen : 6 + k8.toUInt64.toNat ≤ metas.length
  mktArr : Ptr
  ctxBuf : Ptr
  argsBuf : Ptr
  afterCpi : SvmState
  settlePre : SvmState
  dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX
  taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  mkts : ∀ j (hj : j < k8.toUInt64.toNat), Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET
  hNd5 : b.nonDup ⟨5, by omega⟩ = true
  h5Ge : ACC_MEM_LO.toNat ≤ (b.slotPtr 5).toNat
  h5NW : (b.slotPtr 5).toNat + 88 + (b.acct ⟨5, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64
  hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct ⟨5, by omega⟩).data.size
  hWr5 : metaIsWritable metas (b.key ⟨5, by omega⟩) = true
  own5 : ∃ oa, c.accts (b.key ⟨5, by omega⟩) = some oa ∧ oa.owner ≠ w.progId
  hMag : afterCpi.readU32 (b.dataPtr 5 + 0) = MAGIC_MRET
  hArgsCtx : argsBuf.toNat + 32 ≤ ctxBuf.toNat
  hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat
  hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat
  hSettleSpLo : 8 * 3368 ≤ settlePre.stackSp.toNat
  hSettleSpHi : settlePre.stackSp.toNat ≤ argsBuf.toNat
  hSettleC1 : settlePre.readU64 (ctxBuf + 8) = mktArr
  hSettleC3 : settlePre.readU64 (ctxBuf + 24) = k8.toUInt64
  hSettleC4 : settlePre.readU64 (ctxBuf + 32) = argsBuf
  hSettleStack : MemBelowBoundOr (ctxBuf.toNat + 40) afterCpi settlePre (fun _ => False)
  hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5])
  hSettleMktArr : ∀ j, j < k8.toUInt64.toNat →
    settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j)
  hLink : ∀ j, j < k8.toUInt64.toNat →
    (Market.read b.sPre (b.dataPtr (6 + j))).dex = b.key ⟨0, by omega⟩
  hTail : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf 0 settlePre = .ok () sPost

private theorem op23_prefix_to_settle (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
      .ok () sPost) : Nonempty (Op23PreSettle (w := w) (fullBundle hB w.progId) sPost) := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix w.progId hCpi) ACC_MEM_LO
      (fullBundle hB w.progId).specs (UInt64.ofNat ix.size) := (fullBundle hB w.progId).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB w.progId).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  generalize (serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB w.progId
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  have hProg4Ne : b.key programSlot ≠ w.progId := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
    u64_arith
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  have hMcOwnEq : mcAcct.owner = b.key programSlot := by
    rw [← show b.acct contextSlot = mcAcct from AgaveAuto.acctOrEmpty_eq_of_lookup hMcSome, ← hI5.2.2.1,
      ← b.lift_read_keyPtr hNd4]
    exact hkey_4
  rw [hSpLen] at hRun
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, hBefC0, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup' (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB w.progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, -, hCpiSp', hAfterMem, hAfterStack, -⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) reqBuf
          (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
          .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) ∧
      b.key programSlot ≠ splTokenProgId := by
    rcases TypedTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      refine ⟨sAfter, hJp, Or.inl ⟨_, hBr⟩, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB w.progId (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (by
          rintro (hStk | ⟨j, hjM, _, _⟩)
          · omega
          · cases hjM)) (by assumption)
      exact matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega)
        (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
      exact matcherCall_spec programSlot contextSlot contextSlot contextSlot (Or.inl rfl) hNd4 hNd5 hPol
        (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
        hPrepMem hBr
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, -, -, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack, hSettleC1, hSettleC3,
    hSettleC4⟩ := op23_tail ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hdk : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 0)).toNat ∧
      (AccountView.keyPtr (b.slotPtr 0)).toNat + 32 ≤ 2 ^ 64 := by
    obtain ⟨hGe0, hNW0, -⟩ := b.slot_info (i := ⟨0, by omega⟩) dex.nd
    have hGe : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := hGe0
    have hNW : (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by omega⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hNW0
    have hOff : ABI.accKeyOffset.toNat = 8 := rfl
    have e : (AccountView.keyPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 8 := by
      unfold AccountView.keyPtr
      rw [u64_add_toNat_noWrap (by omega), hOff]
    omega
  have k0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = b.key ⟨0, by omega⟩ :=
    b.lift_read_keyPtr (i := ⟨0, by omega⟩) dex.nd
  have link := prepLink hB w.progId (i := 0) hk8Nat hMLen hCtxReq hReqMkt hMktHi
    (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC0 hBefC1 hBefC3 hBefC4 hBefC5 hdk hPrep
  refine ⟨⟨k8, hk8Nat, hMLen, mktArr, ctxBuf, argsBuf, afterCpi, settlePre, dex, taker, lp,
    fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2, hNd5, h5Ge, h5NW, hMcSz,
    hI5.2.2.2.2.2.2.1.mp hrequireWritable_3, ⟨mcAcct, hMcSome, hMcOwnEq ▸ hProg4Ne⟩, hMag,
    by omega, by omega, hMktHi, by omega, by omega, hSettleC1, hSettleC3, hSettleC4, hSettleStack,
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega)), fun j hj => by
      have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
      refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
      unfold inSpanNat at hx
      exact (hSettleStack x (not_or_intro (by omega) id)).trans
        (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm,
    fun j hj => (link j (Nat.zero_le _) hj).trans k0, hTail⟩⟩

private theorem op23_settle_and_commit {kind : UInt8} {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (b : TxSlotBundle c metas signers ix w.progId metas.length) (inv : w.Inv c)
    (sums : PoolBucketSum kind w.progId c w.dexKey) (p : Op23PreSettle b sPost) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  have hMLen := p.hMLen
  have h5Ge := p.h5Ge
  have h5NW := p.h5NW
  have hMcSz := p.hMcSz
  have hArgsCtx := p.hArgsCtx
  have hCtxMkt := p.hCtxMkt
  have hMktHi := p.hMktHi
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h5DP : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  obtain ⟨-, -, -, hMktsOut, hLoopMem, -, -⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := p.k8.toUInt64) (s := p.settlePre)
      (Nat.zero_le _) p.hk8 hMLen hArgsCtx hCtxMkt hMktHi
      (show (8 - 0) * 3368 ≤ _ by simpa using p.hSettleSpLo) p.hSettleSpHi
      p.hSettleC1 p.hSettleC3 p.hSettleC4 p.dex p.taker p.lp p.mkts (fun j _ => p.hSettleMktArr j) p.hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  have hMcEnd (x : Ptr) (hx : inSpanNat (b.dataPtr 5) (16 + p.k8.toUInt64.toNat * 16) x) :
      sPost.mem x = p.afterCpi.mem x :=
    (cleanSlotData _ (hLoopStack.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) p.hNd5
      (by simp +arith) hMcSz hx).trans
        (p.hSettleStack x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans (by omega) hx.1)) id))
  have same {j : Fin metas.length} {size : UInt64} {magic : UInt32} (o : Owned b j size magic) (hne : j.val ≠ 5) :
      AccMemUnchanged b.sPre p.settlePre (b.dataPtr j.val) size :=
    fun _ hx => (cleanSlotData _ p.hSettleMemPre o.nd (by simpa using hne) o.fits hx).symm
  have dv := owned_valid p.dex
  have hDPreEq := Dex.read_eq_of_mem_agree dv (same p.dex (show 0 ≠ 5 by decide))
  have hSlot5Magic : ∀ a', (commitTx c metas signers sPost).accts (b.key ⟨5, by omega⟩) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
    refine fun a' hCommit5 => (Nat.lt_or_ge _ 4).imp id fun hGe4 => ?_
    have byte (off : Nat) (lt : off < 4) := commitTx_slot_readU8 c metas signers sPost (j := 5) (by omega) rfl
      (b.hNonDup ⟨5, by omega⟩ p.hNd5) p.hWr5 hCommit5 off (by omega)
    have four : (4 : UInt64).toNat = 4 := rfl
    have valid : SpanValid (b.dataPtr 5) 4 := ⟨by omega, by omega⟩
    have hMem4 : ∀ off : Nat, off < (4 : UInt64).toNat →
        byteArrayRead a'.data off = p.afterCpi.mem (b.dataPtr 5 + UInt64.ofNat off) := fun off lt => by
      have at_ := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 5) (k := off) (by omega)
      exact (byte off lt).trans (hMcEnd (b.dataPtr 5 + UInt64.ofNat off) ⟨by omega, by omega⟩)
    exact (rb_u32_of_mem (ba := a'.data) (s := p.afterCpi) (p := b.dataPtr 5) (sz := 4) (off := 0)
      hMem4 valid (by decide)).trans p.hMag
  have loop := settleBucketDelta (kind := kind) b (i := 0) (k := p.k8.toUInt64)
    (s := p.settlePre) (Nat.zero_le _) p.hk8 hMLen hArgsCtx hCtxMkt hMktHi
    (show (8 - 0) * 3368 ≤ _ by simpa using p.hSettleSpLo) p.hSettleSpHi
    p.hSettleC1 p.hSettleC3 p.hSettleC4 p.dex p.taker p.lp p.mkts (fun j _ => p.hSettleMktArr j) p.hTail
  have sameM (j : Nat) (hj : j < p.k8.toUInt64.toNat) :
      Market.read p.settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) := by
    have ov := owned_valid (p.mkts j hj)
    have sm := same (p.mkts j hj) (show 6 + j ≠ 5 by omega)
    exact Market.read_eq_of_mem_agree ov sm
  have sums_eq : pSum kind (fun j => b.dataPtr (6 + j)) p.k8.toUInt64.toNat p.settlePre =
      pSum kind (fun j => b.dataPtr (6 + j)) p.k8.toUInt64.toNat b.sPre :=
    sumListMap_congr _ _ _ fun j hj => by rw [sameM j (List.mem_range.mp hj)]
  rw [sums_eq, hDPreEq] at loop
  exact pb_commit_multi (sPost := sPost) b p.k8.toUInt64.toNat hMLen
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨5, by omega⟩ rfl rfl rfl rfl p.dex p.taker p.lp p.mkts inv sums
    (p.hSettleMemPre.trans_union hLoopStack) p.own5 hSlot5Magic p.hLink (fun j hj => (sameM j hj) ▸ hMktsOut j hj) loop

/-- Op 23 (`tradeWithMatcher`) preserves `PoolBucketSum kind`. -/
theorem tradeWithMatcher_preserves_poolBucketSum {kind : UInt8} (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} {hCpi : VerifyCpiHandler} (inv : w.Inv c)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (sums : PoolBucketSum kind w.progId c w.dexKey)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
      .ok () sPost) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey :=
  (op23_prefix_to_settle w hB hPol run).elim (op23_settle_and_commit (fullBundle hB w.progId) inv sums)

#print axioms tradeWithMatcher_preserves_poolBucketSum
end Percolator.Verify.TypedPoolBucketT4
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPoolBucketT4."
