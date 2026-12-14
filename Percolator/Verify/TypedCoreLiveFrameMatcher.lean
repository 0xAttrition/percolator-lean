import Percolator.Verify.TypedCoreLiveFrameVault
import Percolator.Verify.TypedCoreMatcherHelpers
import Percolator.Verify.TypedCoreMatcherSettleMid

/-!
Account-data framing for initialized foreign accounts and `Market.marketId` preservation on live
markets for `handleTradeWithMatcher` (Core LiveOp `.tradeWithMatcher`).
Proves BOTH:
1. Unconditional `marketId` preservation on every live market (slot 5 is never owned by `pid`).
2. Foreign account `owner`/`data` preservation whenever EITHER `MatcherPreservesModule a.owner hCpi`
   holds (zero post-state hypothesis) OR the post-commit account has `4 ≤ a'.data.size` and
   `byteArrayReadU32 a'.data 0 ≠ MAGIC_MRET` (zero `MatcherPreservesModule` hypothesis).
-/
namespace Percolator.Verify.TypedCoreLiveFrameMatcher
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.CPI CpiInvokeAuto Percolator Percolator.Core Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedCoreLiveOpsDischarge.FinancialTrade
open Percolator.Verify.TypedCoreMarketIdKernels Percolator.Verify.TypedCoreLiveFrameVault
open Percolator.Verify.TypedCoreMatcherHelpers Percolator.Verify.TypedCoreMatcherSettleMid
private theorem slot5_magic_of_commit {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas sg ix pid metas.length)
    {afterCpi sPost : SvmState} {idx : Fin metas.length} (hNd : b.nonDup idx = true)
    (hWr : metaIsWritable metas (b.key idx) = true)
    (hMag : (MatcherRetHeader.read afterCpi (b.dataPtr idx.val)).magic = MAGIC_MRET)
    (hAgree : ∀ j : Nat, j < 4 → sPost.mem (b.dataPtr idx.val + UInt64.ofNat j) =
      afterCpi.mem (b.dataPtr idx.val + UInt64.ofNat j))
    {a' : ChainAcct} (ha' : (commitTx c metas sg sPost).accts (b.key idx) = some a')
    (hSz : 4 ≤ a'.data.size) : byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
  have hCommit := commitTx_writable_at_slot c metas sg sPost hWr idx.isLt rfl (b.hNonDup idx hNd)
  obtain rfl := Option.some.inj (ha'.symm.trans hCommit)
  have hLen : 4 ≤ (sPost.readU64 (b.slotPtr idx.val + ABI.accDataLenOffset)).toNat := by
    rwa [readChainAcctFromSlot_size] at hSz
  have hb (j : Nat) (hj : j < 4) :
      byteArrayRead (readChainAcctFromSlot sPost (b.key idx) (b.slotPtr idx.val) (b.acct idx).executable).data j =
        afterCpi.mem (b.dataPtr idx.val + UInt64.ofNat j) :=
    (readChainAcctFromSlot_byte sPost (b.key idx) (b.slotPtr idx.val) (b.acct idx).executable j
      (by omega)).trans (hAgree j hj)
  have hM : afterCpi.readU32 (b.dataPtr idx.val) = MAGIC_MRET := by
    simpa only [MatcherRetHeader.read, UInt64.add_zero] using hMag
  change byteArrayReadU32
    (readChainAcctFromSlot sPost (b.key idx) (b.slotPtr idx.val) (b.acct idx).executable).data 0 = MAGIC_MRET
  unfold byteArrayReadU32
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  change (afterCpi.mem (b.dataPtr idx.val + 0)).toUInt32 |||
    (afterCpi.mem (b.dataPtr idx.val + 1)).toUInt32 <<< 8 |||
    (afterCpi.mem (b.dataPtr idx.val + 2)).toUInt32 <<< 16 |||
    (afterCpi.mem (b.dataPtr idx.val + 3)).toUInt32 <<< 24 = MAGIC_MRET
  rw [UInt64.add_zero]
  exact hM
/-- Unified framing theorem for `handleTradeWithMatcher`: preserves every live market's `marketId`
unconditionally, and preserves every non-`pid` account whenever EITHER `MatcherPreservesModule`
holds for its owner OR its post-commit magic differs from `MAGIC_MRET`. -/
theorem tradeWithMatcher_frames_aux {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    (∀ k a, c.accts k = some a → a.owner ≠ pid →
      (MatcherPreservesModule a.owner hCpi ∨
        ∃ a', (commitTx c metas sg post).accts k = some a' ∧
          4 ≤ a'.data.size ∧ byteArrayReadU32 a'.data 0 ≠ MAGIC_MRET) →
      ∃ a', (commitTx c metas sg post).accts k = some a' ∧
        a'.owner = a.owner ∧ a'.data = a.data) ∧
    (∀ k m1 m2, c.accts k = some m1 → (commitTx c metas sg post).accts k = some m2 →
      isLiveMktAcct pid m1 → isLiveMktAcct pid m2 →
      byteArrayReadU64 m2.data MktOff.marketId.toNat =
        byteArrayReadU64 m1.data MktOff.marketId.toNat) := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas sg ix pid hCpi) ACC_MEM_LO
      (fullBundle hB pid).specs (UInt64.ofNat ix.size) := (fullBundle hB pid).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB pid).specs.length = metas.length := txAccSpecs_length c metas sg
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  generalize hkByte : (serializeTxWithCpi c metas sg ix pid hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB pid).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB pid
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB pid i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  have hWr5 : metaIsWritable metas (b.key contextSlot) = true :=
    (b.slot_info hNd5).2.2.2.2.2.2.2.2.1.mp fun h => hrequireWritable_3 h
  have hProg4Ne : b.key programSlot ≠ pid := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
    u64_arith
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  have hMcOwnEq : mcAcct.owner = b.key programSlot := by
    rw [← show b.acct contextSlot = mcAcct from acctOrEmpty_eq_of_lookup hMcSome, ← hI5.2.2.1,
      ← b.lift_read_keyPtr hNd4]
    exact hkey_4
  dsimp only [contextSlot] at h5Ge h5NW hMcSz
  rw [hSpLen] at hRun
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, _, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup' (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB pid (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCpiSp', hAfterMem, hAfterStack, hNotMod⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () post ∧ sAfter.stackSp = sPrepCpi.stackSp - 256 ∧
      MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) ∧
      (∀ modId, MatcherPreservesModule modId hCpi → b.key programSlot ≠ modId) := by
    rcases TypedTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB pid (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (fun h => h.elim (fun hStk => by omega) (fun ⟨_, hjM, _, _⟩ => nomatch hjM)))
        (by assumption)
      have hMC := matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega)
        (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
      exact ⟨sAfter, hJp, hMC.1, hMC.2.1, hMC.2.2.1, fun modId hM =>
        matcherCall_ne_module programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
          (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hM (hPrepHdl.trans hBefHdl) (by omega) (by omega)
          (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr⟩
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
      have hMC := matcherCall_spec programSlot contextSlot contextSlot contextSlot (Or.inl rfl) hNd4 hNd5 hPol
        (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
        hPrepMem hBr
      exact ⟨sAfter, hJp, hMC.1, hMC.2.1, hMC.2.2.1, fun modId hM =>
        matcherCall_ne_module programSlot contextSlot contextSlot contextSlot (Or.inl rfl) hNd4 hNd5 hM
          (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
          hPrepMem hBr⟩
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, _, _, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack, hSettleC1, hSettleC3,
    hSettleC4⟩ := op23_tail ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5]) :=
    CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans
      (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
  have mkts (j : Nat) (hj : j < k8.toUInt64.toNat) : Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET :=
    (hPrepMkts j (Nat.zero_le _) hj).2.2
  obtain ⟨-, -, -, -, hLoopMem, _, _⟩ := settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64)
    (s := settlePre) (Nat.zero_le _) hk8Nat hMLen (by omega) (by omega) hMktHi (show (8 - 0) * 3368 ≤ _ by omega)
    (by omega) hSettleC1 hSettleC3 hSettleC4 dex taker lp mkts (fun j _ => hSettleMktArr j) hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  have hMidLoop := settleMid b (i := 0) (k := k8.toUInt64) (s := settlePre) (Nat.zero_le _) hk8Nat hMLen
    (by omega) (by omega) hMktHi (show (8 - 0) * 3368 ≤ _ by omega) (by omega)
    hSettleC1 hSettleC3 hSettleC4 dex taker lp mkts (fun j _ => hSettleMktArr j) hTail
  have memory := hSettleMemPre.trans_union hLoopStack
  let D (k : Pubkey) : Prop :=
    k = b.key contextSlot ∨ k = b.key ⟨0, by omega⟩ ∨ k = b.key ⟨1, by omega⟩ ∨
      k = b.key ⟨3, by omega⟩ ∨ ∃ j, ∃ hj : j < k8.toUInt64.toNat, k = b.key ⟨6 + j, by omega⟩
  have ac : AccountFrame c (commitTx c metas sg post) D := by
    apply accountFrame_of_avoid hB rfl memory
    apply SlotsAvoid.union
    · apply SlotsAvoid.of_dirtySlots
      intro i hi
      exact .inl (congrArg b.key (Fin.ext (List.mem_singleton.mp hi)))
    · apply SlotsAvoid.of_dirtyDataSlots
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with h | h | h | h
      · exact .inr (.inl (congrArg b.key (Fin.ext h)))
      · exact .inr (.inr (.inl (congrArg b.key (Fin.ext h))))
      · exact .inr (.inr (.inr (.inl (congrArg b.key (Fin.ext h)))))
      · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
        exact .inr (.inr (.inr (.inr ⟨j, List.mem_range.mp hj, congrArg b.key (Fin.ext eq.symm)⟩)))
  have h5Agree (t : Nat) (ht : t < 4) :
      post.mem (b.dataPtr 5 + UInt64.ofNat t) = afterCpi.mem (b.dataPtr 5 + UInt64.ofNat t) := by
    have hD5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := dataPtr_toNat_of_lt (by omega)
    have hOff : (b.dataPtr 5 + UInt64.ofNat t).toNat = (b.dataPtr 5).toNat + t :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hNot5 : (5 : Nat) ∉ (0 :: 1 :: 3 :: (List.range k8.toUInt64.toNat).map (6 + ·)) := by
      simp only [List.mem_cons, List.mem_map]
      rintro (h | h | h | ⟨j, _, hj⟩)
      all_goals omega
    have hL5 := cleanSlotData b (i := ⟨5, by omega⟩)
      (hLoopStack.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) hNd5 hNot5
      (show 4 ≤ (b.acct ⟨5, by omega⟩).data.size by omega)
      (x := b.dataPtr 5 + UInt64.ofNat t) (show inSpanNat (b.dataPtr 5) 4 _ from ⟨by omega, by omega⟩)
    have hS5 := hSettleStack (b.dataPtr 5 + UInt64.ofNat t) (not_or_intro (by omega) id)
    exact hL5.trans hS5
  refine ⟨fun k a ha ho hCond => ?_, fun k m1 m2 h1 h2 l1 _ => ?_⟩
  · by_cases hD : D k
    · rcases hD with rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩
      · have hEq : a = mcAcct := Option.some.inj (ha.symm.trans hMcSome)
        rcases hCond with hMod | ⟨a', ha', hSz4, hNeMag⟩
        · exact absurd (hEq ▸ hMcOwnEq) (hNotMod a.owner hMod).symm
        · exact absurd (slot5_magic_of_commit b hNd5 hWr5 hMag h5Agree ha' hSz4) hNeMag
      · exact absurd (Option.some.inj (ha.symm.trans dex.old) ▸ dex.is.1) ho
      · exact absurd (Option.some.inj (ha.symm.trans taker.old) ▸ taker.is.1) ho
      · exact absurd (Option.some.inj (ha.symm.trans lp.old) ▸ lp.is.1) ho
      · exact absurd (Option.some.inj (ha.symm.trans (mkts j hj).old) ▸ (mkts j hj).is.1) ho
    · obtain ⟨a', ha', ow, da, -⟩ := ac.present k a hD ha
      exact ⟨a', ha', ow, da⟩
  · by_cases hD : D k
    · rcases hD with rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩
      · exact absurd (hMcOwnEq.symm.trans ((Option.some.inj (hMcSome.symm.trans h1)) ▸ l1.1)) hProg4Ne
      · exact absurd (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans dex.old) ▸ dex.is.2.1)) (by decide)
      · exact absurd (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans taker.old) ▸ taker.is.2.1)) (by decide)
      · exact absurd (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans lp.old) ▸ lp.is.2.1)) (by decide)
      · have market := mkts j hj
        have hdr := hdr_unchanged_of_memStackOr_dirtyDataSlots b memory market.nd (by simp +arith)
        have rb := (TxCommitFrame.readback_of_header (b := b) ⟨market.nd, market.wr⟩ hdr).1
        have hEq2 : m2 = (commitTx c metas sg post).acctOrEmpty (b.key ⟨6 + j, by omega⟩) :=
          (acctOrEmpty_eq_of_lookup h2).symm
        have hEq1 : m1 = b.acct ⟨6 + j, by omega⟩ := Option.some.inj (h1.symm.trans market.old)
        have after := rb.readStruct (svm_codec Market) market.fits
        have before := TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits
        have ov := owned_valid market
        have hPreM : Market.read settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) :=
          Market.read_eq_of_mem_agree (s1 := b.sPre) (s2 := settlePre) ov fun _ hx =>
            (cleanSlotData b hSettleMemPre market.nd (by simp +arith) market.fits hx).symm
        have hMidJ : (Market.read post (b.dataPtr (6 + j))).marketId =
            (Market.read settlePre (b.dataPtr (6 + j))).marketId := hMidLoop j hj
        change Market.readBytes _ = Market.read post (b.dataPtr (6 + j)) at after
        change Market.read b.sPre (b.dataPtr (6 + j)) = Market.readBytes _ at before
        change (Market.readBytes m2.data).marketId = (Market.readBytes m1.data).marketId
        exact (congrArg (fun x : ChainAcct => (Market.readBytes x.data).marketId) hEq2).trans
          ((congrArg Market.marketId after).trans (hMidJ.trans
            ((congrArg Market.marketId hPreM).trans ((congrArg Market.marketId before).trans
              (congrArg (fun x : ChainAcct => (Market.readBytes x.data).marketId) hEq1.symm)))))
    · obtain ⟨a', ha', -, hda, -⟩ := ac.present k m1 hD h1
      cases Option.some.inj (h2.symm.trans ha')
      exact mid_eq_of_data hda
/-- `handleTradeWithMatcher` preserves any foreign account whose owner satisfies
`MatcherPreservesModule`. -/
theorem tradeWithMatcher_preserves_module_acct {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {k : Pubkey} {a : ChainAcct} (ha : c.accts k = some a)
    (ho : a.owner ≠ pid) (hMod : MatcherPreservesModule a.owner hCpi) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data :=
  (tradeWithMatcher_frames_aux hB hPol hRun).1 k a ha ho (Or.inl hMod)
/-- `handleTradeWithMatcher` preserves every non-`pid` account whose post-commit magic differs
from `MAGIC_MRET`, with ZERO `MatcherPreservesModule` hypothesis. -/
theorem tradeWithMatcher_preserves_foreign_of_magic {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {k : Pubkey} {a a' : ChainAcct} (ha : c.accts k = some a)
    (ha' : (commitTx c metas sg post).accts k = some a')
    (ho : a.owner ≠ pid) (hSz : 4 ≤ a'.data.size) (hMag : byteArrayReadU32 a'.data 0 ≠ MAGIC_MRET) :
    a'.owner = a.owner ∧ a'.data = a.data := by
  obtain ⟨a2, ha2, hEq⟩ := (tradeWithMatcher_frames_aux hB hPol hRun).1 k a ha ho
    (Or.inr ⟨a', ha', hSz, hMag⟩)
  cases Option.some.inj (ha'.symm.trans ha2)
  exact hEq
#print axioms tradeWithMatcher_frames_aux
#print axioms tradeWithMatcher_preserves_module_acct
#print axioms tradeWithMatcher_preserves_foreign_of_magic
end Percolator.Verify.TypedCoreLiveFrameMatcher
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreLiveFrameMatcher."
