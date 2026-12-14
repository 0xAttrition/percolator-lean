import Percolator.Verify.TypedOpenStepReadback

namespace Percolator.Verify.TypedOpenStepMatcherTx
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open LeanSVM.Input LeanSVM.CPI FrameAuto HandlerAuto TxCommitAuto CpiInvokeAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedLiqMode1Helpers2
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepMatcherLoop
open Percolator.Verify.TypedOpenStepReadback

theorem handleTradeWithMatcher_step_equity
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {sPost : SvmState}
    {hCpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ after : ChainAcct, (commitTx c metas signers sPost).accts pKey = some after ∧
      (after = pre ∨
        ∃ (hM7 : 7 ≤ metas.length),
          let k := (byteArrayRead ix 1).toNat
          1 ≤ k ∧ k ≤ 8 ∧ 6 + k ≤ metas.length ∧
          pKey = (metas.get ⟨3, by omega⟩).key ∧
          (pflOf pre).matcherCtx ≠ Pubkey.zero ∧
          (PortfolioInactiveZeroPnl pre →
            MatcherBasketEquityRule c metas ix k 0 (portfolioEquity pre) (portfolioEquity after) ∧
            PortfolioInactiveZeroPnl after)) := by
  have hAuth := TypedTradeAndLiqSpecs.handleTradeWithMatcher_auth_spec hB hCpi hRun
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
  generalize hK8 : (serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_3 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hIxFit : 2 + k8.toUInt64.toNat * 18 ≤ ix.size := by
    have hEn := UInt64.le_iff_toNat_le.mp hreq_3
    have hB2 := hB.2.1
    u64_arith
  have hkByte : k8 = byteArrayRead ix 1 :=
    hK8.symm.trans (ChainLiveness.serializeTx_ix_readU8 c metas signers ix w.progId hB 1 (by omega))
  have hkNatEq : k8.toUInt64.toNat = (byteArrayRead ix 1).toNat := by
    rw [← hkByte]
    simp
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
  obtain ⟨_, _, hI5⟩ := b.slot_info hNd5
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
    hBefMem, hReq, hBefC1, hBefC3, hBefC4, hBefC5⟩ := matcherSetup_eq (h := hRun) rfl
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
  obtain ⟨afterCpi, hTail, hCpiSp', hAfterMem, hAfterStack⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) := by
    rcases TypedTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB w.progId (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (by
          rintro (hStk | ⟨j, hjM, _, _⟩)
          · omega
          · cases hjM)) (by assumption)
      obtain ⟨hSp', hMem', hStk', _⟩ := matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩
        ⟨3, by omega⟩ (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl)
        (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
      exact ⟨sAfter, hJp, hSp', hMem', hStk'⟩
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
      obtain ⟨hSp', hMem', hStk', _⟩ := matcherCall_spec programSlot contextSlot contextSlot contextSlot
        (Or.inl rfl) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq
        (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
      exact ⟨sAfter, hJp, hSp', hMem', hStk'⟩
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack,
    hSettleC0, hSettleC1, hSettleC3, hSettleC4⟩ := matcherTail_eq ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5]) :=
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans
      (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
  have hMktPre : ∀ j (hj : j < k8.toUInt64.toNat), (0 : UInt64).toNat ≤ j →
      Market.read settlePre (b.dataPtr (6 + j)) = mktOf (c.acctOrEmpty (metas.get ⟨6 + j, by omega⟩).key) := by
    intro j hj _
    have mktj := (hPrepMkts j (Nat.zero_le _) hj).2.2
    have hEq := Market.read_eq_of_mem_agree (owned_valid' mktj) fun x hx =>
      (cleanSlotData b hSettleMemPre mktj.nd (by simp +arith) mktj.fits hx).symm
    exact hEq.trans (pre_market_read b mktj.nd mktj.fits).symm
  have hZ0 : (0 : UInt64).toNat = 0 := rfl
  have hSettleSpLo : 5600 + (8 - (0 : UInt64).toNat) * 3368 ≤ settlePre.stackSp.toNat := by
    rw [hSettleSp, hZ0]
    omega
  have hArgs32 : argsBuf.toNat + 32 ≤ ctxBuf.toNat :=
    Nat.le_trans (Nat.add_le_add_left (by decide) _) (Nat.le_of_eq hArgsCtx)
  have hCtx40 : ctxBuf.toNat + 40 ≤ mktArr.toNat :=
    Nat.le_trans (Nat.add_le_add_left (by decide) _)
      (Nat.le_trans hCtxReq (Nat.le_trans (Nat.le_add_right _ _) hReqMkt))
  have hSpLeArgs : settlePre.stackSp.toNat ≤ argsBuf.toNat := Nat.le_of_eq hSettleSp
  obtain ⟨_, hLpLoop, hLoopMem⟩ := settleMatcherOffersLoop_equity hB b (i := 0) (k := k8.toUInt64)
    (Nat.zero_le _) hk8Nat hMLen hIxFit hArgs32 hCtx40 hMktHi hSettleSpLo hSpLeArgs
    hSettleC0 hSettleC1 hSettleC3 hSettleC4
    (hSettleMemPre.weaken fun _ ⟨j, hj, r⟩ => ⟨j, (List.mem_singleton.mp hj) ▸ List.mem_cons_self, r⟩)
    dex taker lp (fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2) hMktPre (fun j _ => hSettleMktArr j) hTail
  have hLoopStack := TypedTradeWire3.MemBelowBoundOr.to_memStackOr
    (Nat.le_trans hArgs32 (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans hCtx40 (Nat.le_trans (Nat.le_add_right _ _) hMktHi)))) hLoopMem
  by_cases hTgt : pKey = (metas.get ⟨3, by omega⟩).key
  · have hLpPreEq : b.acct ⟨3, by omega⟩ = pre := by
      have hKey : b.key ⟨3, by omega⟩ = pKey := hTgt.symm
      exact AgaveAuto.acctOrEmpty_eq_of_lookup (hKey ▸ lookup)
    have hLpHdr : AccMemUnchanged b.sPre sPost (b.slotPtr 3) 88 :=
      hdr_unchanged_of_memStackOr_dirtyDataSlots b (hSettleMemPre.trans_union hLoopStack) lp.nd (by simp)
    obtain ⟨after, hLk, _, _, _, _, hEqPost, _, hCleanPost⟩ := commit_portfolio_read b lp.nd lp.wr lp.fits hLpHdr
    obtain ⟨_, _, hEqPre, _, hCleanPre⟩ := pre_portfolio_read b lp.nd lp.fits
    have hSettleEq : portfolioEquityState settlePre (b.dataPtr 3) = portfolioEquityState b.sPre (b.dataPtr 3) ∧
        (InactiveLegsZeroPnl settlePre (b.dataPtr 3) ↔ InactiveLegsZeroPnl b.sPre (b.dataPtr 3)) := by
      have hAgree : ∀ x, inSpan (b.dataPtr 3) PflOff.size x → settlePre.mem x = b.sPre.mem x :=
        fun x hx => cleanSlotData b hSettleMemPre lp.nd (by simp) lp.fits hx
      have hHdrV : SpanValid (b.dataPtr 3) PortfolioHeader.size :=
        ⟨(owned_valid' lp).1, Nat.le_trans
          (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) _)
          (owned_valid' lp).2⟩
      have hHdrEq : PortfolioHeader.read settlePre (b.dataPtr 3) = PortfolioHeader.read b.sPre (b.dataPtr 3) :=
        PortfolioHeader.read_eq_of_mem_agree hHdrV fun x hx =>
          (hAgree x ⟨hx.1, Nat.lt_of_lt_of_le hx.2
            (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) _)⟩).symm
      have hLegsEq : ∀ j : UInt64, j.toNat < 8 →
          Leg.read settlePre (legPtrAt (b.dataPtr 3) j) = Leg.read b.sPre (legPtrAt (b.dataPtr 3) j) := by
        intro j hj
        have hVL : SpanValid (legPtrAt (b.dataPtr 3) j) Leg.size := by
          rw [← legLayout_ptr]
          exact Specs.legLayout.elemSpan_valid (owned_valid' lp) hj
        exact Leg.read_eq_of_mem_agree hVL fun x hx =>
          (hAgree x (Specs.legLayout.elemSpan_sub_totalSpan (owned_valid' lp) hj ((legLayout_ptr _ _).symm ▸ hx))).symm
      have hSumEq : sumPosPnl settlePre (b.dataPtr 3) = sumPosPnl b.sPre (b.dataPtr 3) := by
        unfold sumPosPnl Specs.legSum
        exact congrArg List.sum (List.map_congr_left fun j hj =>
          congrArg (fun l => l.posPnl.toNat) (hLegsEq _ (Specs.ofNat_lt8 (List.mem_range.mp hj))))
      refine ⟨?_, ⟨fun hc => hc.of_legs_eq fun j hj => (hLegsEq j hj).symm, fun hc => hc.of_legs_eq hLegsEq⟩⟩
      unfold portfolioEquityState
      rw [hHdrEq, hSumEq]
    obtain ⟨bAuth, _, _, _, _, _, ⟨lpA, hLpAOld, _, _, hEn⟩, _⟩ := hAuth
    have hEnPre : (pflOf pre).matcherCtx ≠ Pubkey.zero := by
      have hKeyA : bAuth.key 3 = pKey := hTgt.symm
      rw [hKeyA, lookup] at hLpAOld
      cases Option.some.inj hLpAOld
      exact hEn
    have hM7 : 7 ≤ metas.length := Nat.le_trans (Nat.add_le_add_left hk1Nat 6) hMLen
    refine ⟨after, hTgt.symm ▸ hLk, Or.inr ⟨hM7, hkNatEq ▸ hk1Nat, hkNatEq ▸ hk8Nat, hkNatEq ▸ hMLen,
      hTgt, hEnPre, fun hC => ?_⟩⟩
    obtain ⟨hRule, hCEnd⟩ := hLpLoop (hSettleEq.2.mpr (hCleanPre.mp (hLpPreEq ▸ hC)))
    rw [hSettleEq.1, ← hEqPre, hLpPreEq, ← hEqPost, hkNatEq] at hRule
    exact ⟨hRule, hCleanPost.mpr hCEnd⟩
  · have hTotMem : MemStackOr b.sPre sPost
        (b.inDirtySlots (5 :: 0 :: 1 :: 3 :: (List.range k8.toUInt64.toNat).map (6 + ·))) :=
      (hSettleMemPre.trans_union hLoopStack).weaken fun _ hit => hit.elim
        (fun ⟨j, hj, r⟩ => ⟨j, (List.mem_singleton.mp hj) ▸ List.mem_cons_self, r⟩)
        (fun hit => by
          obtain ⟨j, hj, r⟩ := b.inDirtyDataSlots_sub_inDirtySlots hit
          exact ⟨j, List.mem_cons_of_mem _ hj, r⟩)
    obtain ⟨old, oldLk, live, _, hOwnKey⟩ := id hOpen
    cases Option.some.inj (oldLk.symm.trans lookup)
    obtain ⟨bAuth, _, _, _, hSigned, ⟨tA, hTAOld, _, hTAOwn⟩, _, _⟩ := hAuth
    have hTakerNe : b.key ⟨1, by omega⟩ ≠ pKey := fun hEq => by
      have hKeyA : bAuth.key 1 = pKey := hEq
      rw [hKeyA, lookup] at hTAOld
      cases Option.some.inj hTAOld
      exact hNoSign ((hOwnKey.symm.trans hTAOwn) ▸ hSigned)
    have hUntouched := b.commitTx_untouched_of_memStackOr (key := pKey) rfl hTotMem (fun j _ hEq hit => by
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hit
      rcases hit with h5 | h0 | h1 | h3 | ⟨m, hm, h6m⟩
      · have hJ5 : j = contextSlot := Fin.ext h5
        subst hJ5
        have hOrig := Option.some.inj (lookup.symm.trans (hEq ▸ hMcSome))
        exact hProg4Ne (hMcOwnEq.symm.trans (hOrig ▸ live.1))
      · exact sized_slot_ne_open hOpen lookup b dex (by decide) ((Fin.ext h0 : j = ⟨0, by omega⟩) ▸ hEq)
      · exact hTakerNe ((Fin.ext h1 : j = ⟨1, by omega⟩) ▸ hEq)
      · have hJ3 : j = ⟨3, by omega⟩ := Fin.ext h3
        exact hTgt (hJ3 ▸ hEq).symm
      · exact sized_slot_ne_open hOpen lookup b (hPrepMkts m (Nat.zero_le _) hm).2.2 (by decide)
          ((Fin.ext h6m.symm : j = ⟨6 + m, by omega⟩) ▸ hEq))
      (fun hMiss => by simp [lookup] at hMiss)
    exact ⟨pre, hUntouched.trans lookup, Or.inl rfl⟩

#print axioms handleTradeWithMatcher_step_equity
end Percolator.Verify.TypedOpenStepMatcherTx

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepMatcherTx."
