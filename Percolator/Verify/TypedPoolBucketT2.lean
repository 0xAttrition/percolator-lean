import Percolator.Verify.TypedPoolBucketT2Fee

/-! Op 12 (`liquidate`) preserves `PoolBucketSum kind` (Issue #136). -/

namespace Percolator.Verify.TypedPoolBucketT2

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums TypedTradeWire1 TypedTradeWire2 TypedLiqPhases TypedKernelInvPfl
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedLiqMode1 TypedLiqId TypedLiqEnv4
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto TypedMarketSumsTransport TypedMarketSumsT1
open TypedMarketSumsT2 TypedChainSums.Transport
open TypedGenesisNonFlatBacking TypedPoolBucketBase TypedPoolBucketKernels TypedPoolBucketT1
open TypedPoolBucketT2Fee

theorem pb_commit_poolBucketSum {kind : UInt8} {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (inv : w.Inv c) (sums : PoolBucketSum kind w.progId c w.dexKey)
    (fee : PBFeeAccounting kind b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (ex7 : ∀ j ∈ ex, j = 7)
    (extra : ∀ j (hj : j < metas.length), j ∈ ex →
      PBKeyPres kind w.progId w.dexKey c (commitTx c metas signers t) (metas[j]'hj).key ∧
        (metas[j]'hj).key ≠ w.dexKey)
    (ident : DMId (b.sPreCpi hCpi) t (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (delta : BucketDelta kind (b.sPreCpi hCpi) t (b.dataPtr 0) (b.dataPtr 1)) :
    PoolBucketSum kind w.progId (commitTx c metas signers t) w.dexKey := by
  obtain ⟨header, frame⟩ := pb_commit_frames hnd fee tail ex7
  have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
    (TxCommitFrame.readback_of_header (b := b) ⟨hnd i, wr⟩
      (header i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) (.inl small))).1
  have rd := read 0 (by decide) P.wD
  have rm := read 1 (by decide) P.wM
  have rp := read 2 (by decide) P.wP
  have oldD : b.acct 0 = P.oD := acctOrEmpty_eq_of_lookup P.hD
  have oldM : b.acct 1 = P.oM := acctOrEmpty_eq_of_lookup P.hM
  have oldP : b.acct 2 = P.oP := acctOrEmpty_eq_of_lookup P.hP
  have dp : dexOf ((commitTx c metas signers t).acctOrEmpty (b.key 0)) = Dex.read t (b.dataPtr 0) :=
    rd.readStruct (svm_codec Dex) (size_le P.hD P.szD)
  have mp : mktOf ((commitTx c metas signers t).acctOrEmpty (b.key 1)) = Market.read t (b.dataPtr 1) :=
    rm.readStruct (svm_codec Market) (size_le P.hM P.szM)
  have slots : ∀ j ∈ [0, 1, 2] ++ ex, j < 3 ∨ j = 7 := by
    intro j hit
    rcases List.mem_append.mp hit with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    · exact .inr (ex7 j h)
  have other (k : Pubkey) (ne : k ≠ b.key 1) :
      PBKeyPres kind w.progId w.dexKey c (commitTx c metas signers t) k := by
    by_cases dx : k = b.key 0
    · subst k
      exact pbSized P.hD rd.lookup P.szD (rd.data_size_eq.trans (oldD ▸ P.szD)) (by decide)
    by_cases pfl : k = b.key 2
    · subst k
      exact pbSized P.hP rp.lookup P.szP (rp.data_size_eq.trans (oldP ▸ P.szP)) (by decide)
    by_cases dirty : ∃ j, ∃ hj : j < metas.length,
        j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k
    · obtain ⟨j, hj, hit, key⟩ := dirty
      rcases List.mem_append.mp hit with body | token
      · rcases List.mem_append.mp body with small | ext
        · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
          · exact (dx key.symm).elim
          · exact (ne key.symm).elim
          · exact (pfl key.symm).elim
        · exact key ▸ (extra j hj ext).1
      · exact key ▸ fee.tokens tail slots j hj token
    · exact pbFramed frame dirty
  apply PoolBucketSum.of_single_update (key := b.key 1) sums
  · intro k a live
    by_cases eq : k = b.key 1
    · exact .inl eq
    · exact .inr ((other k eq).2 a live)
  · exact fun k ne => (other k ne).1
  · have pre : IsMktAcct w.progId P.oM := ⟨P.ownM, P.szM, P.magM⟩
    have preM : mktOf P.oM = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) :=
      P.rdM.trans (dmp_mkt_mem (b.sPreCpi_mem hCpi) _).symm
    have preD : dexOf P.oD = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) :=
      P.rdD.trans (dmp_dex_mem (b.sPreCpi_mem hCpi) _).symm
    have post : IsMktAcct w.progId ((commitTx c metas signers t).acctOrEmpty (b.key 1)) := by
      refine ⟨rm.owner_eq.trans (oldM ▸ P.ownM), rm.data_size_eq.trans (oldM ▸ P.szM), ?_⟩
      change (mktOf _).magic = _
      rw [mp, ident.2.1, ← preM]
      exact P.magM
    have link : (mktOf P.oM).dex = b.key 0 := (congrArg Market.dex P.rdM).trans P.mktDex
    have linkPost : (mktOf ((commitTx c metas signers t).acctOrEmpty (b.key 1))).dex = b.key 0 :=
      (congrArg Market.dex mp).trans (ident.2.2.1.trans
        ((dmp_mkt_mem (b.sPreCpi_mem hCpi) _ |> congrArg Market.dex).trans P.mktDex))
    rw [pbCredit_lookup (show c.accts (b.key 1) = some P.oM from P.hM), pbCredit_lookup rm.lookup]
    simp only [pre, post, true_and, link, linkPost]
    by_cases eq : w.dexKey = b.key 0
    · change c.acctOrEmpty (b.key 0) = P.oD at oldD
      simp only [eq, ite_true, dp, oldD, poolCredit_eq_mktPool, mp]
      simpa only [BucketDelta, ← preD, ← preM] using delta
    · rcases fee.dexNe (Ne.symm eq) tail slots with hDexNe | hDexKeep
      · obtain ⟨d, _, hd, _, _⟩ := id inv
        obtain ⟨d', hd', _, bytes⟩ := frame.present w.dexKey d (by
          rintro ⟨j, hj, hit, key⟩
          rcases List.mem_append.mp hit with body | token
          · rcases List.mem_append.mp body with small | ext
            · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
              · exact eq key.symm
              · exact TypedChainSums.Transport.key_ne_dex b 1 inv P.hM (P.szM ▸ by decide) key.symm
              · exact TypedChainSums.Transport.key_ne_dex b 2 inv P.hP (P.szP ▸ by decide) key.symm
            · exact (extra j hj ext).2 key
          · exact hDexNe j hj token key) hd
        simp only [Ne.symm eq, ite_false, Nat.add_zero, Chain.acctOrEmpty, hd', hd, dexOf, bytes]
      · obtain ⟨d, _, hd, _⟩ := inv
        obtain ⟨d', hd', bytes⟩ := hDexKeep d hd
        simp only [Ne.symm eq, ite_false, Nat.add_zero, Chain.acctOrEmpty, hd', hd, dexOf, bytes]

theorem raw_bucketDelta {kind : UInt8} {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) : BucketDelta kind s t d m := by
  obtain ⟨_, _, _, c, _⟩ := rawLeg_effect pf hi room run
  simp only [BucketDelta, c.rd, c.rm, mktPool]

theorem adl_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw : UInt64) (room : StackRoom s 48)
    (h : adlActive m side raw s = .ok () t) : BucketDelta kind s t d m := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold adlActive at h
  svm_symexec h using [prop_step, adl_step]
  have c := ((c.stackOnly f hproportionalOiForRawU64_1).stackOnly f hderiveAdlU64_1).stackOnly f hderiveAdlU64_1_1
  have sr : StackRoom _ 16 := hstack.room_after (room.mono (by omega))
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · setM Market.read_after_set_status
    have next := close_bucketDelta (kind := kind) pf (side == SIDE_LONG) raw true (sr.of_sp_eq (storeU8_sp hk)) h
    simpa only [BucketDelta, c.rd, c.rm, mktPool] using next
  · obtain ⟨_, h⟩ := bind_require_ok h
    setM Market.read_after_set_oiLong
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_oiShort
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_rawBasisLong
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_rawBasisShort
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    bd
    obtain ⟨_, _, st⟩ := deriveAdlU64_spec (hstack.room_after (need := 8) (room.mono (by omega))) hk
    have c := c.stackOnly f st.2.1
    setM Market.read_after_set_adlLong
    have hstack := StackStep.of_sp (hstack.trans st.1) (storeU64_sp hk)
    bd
    obtain ⟨_, _, st⟩ := deriveAdlU64_spec (hstack.room_after (need := 8) (room.mono (by omega))) hk
    have c := c.stackOnly f st.2.1
    obtain ⟨read, writes⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm h
    have c := c.wM f (by decide) (by decide) (c.rm ▸ read) writes
    simp only [BucketDelta, c.rd, c.rm, mktPool]

theorem mode0_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw cur : UInt64) (room : StackRoom s 128)
    (h : mode0Phase m p i side raw cur s = .ok () t) : BucketDelta kind s t d m := by
  replace h := bind_loadU8_ok h
  rw [← ite_bind_solana, ← ite_bind_solana] at h
  obtain ⟨_, u, close, h⟩ := (bind_ok_iff ..).mp h
  have balance : BucketDelta kind s u d m := by
    split at close
    · exact close_bucketDelta pf (side == SIDE_LONG) raw true (room.mono (by omega)) close
    · exact adl_bucketDelta pf hi side raw (room.mono (by omega)) close
  have step : StackStep s u 64 := (IdK.run (hr := fun _ => room.mono (by omega)) (hok := close) (by
    have c := cl3 false d m
    apply IdK.mono
    unfold adlActive proportionalOiForRawU64 deriveAdlU64
    ikunf
    repeat' first | exact close_idk3_long pf _ _ | exact close_idk3_short pf _ _ | ik3s | omega)).1
  bdn ret v debit
  exact balance.trans ((raw_bucketDelta (side := none) pf hi (step.room_after (room.mono (by omega))) debit).trans
    (free_bucketDelta pf hi h))

theorem mode1_bucketDelta {kind : UInt8} {dex mkt victim takeover : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr victim.dataPtr) {i : UInt64} (hi : i.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mkt.keyPtr)
    {side : UInt8} {raw cur mid fresh oi : UInt64} {s t : SvmState} (room : StackRoom s 456)
    (h : mode1Rest dex mkt victim takeover side raw cur mid fresh i oi s = .ok () t) :
    BucketDelta kind s t dex.dataPtr mkt.dataPtr := by
  obtain ⟨j, s4, find, h⟩ := (bind_ok_iff ..).mp (bind_require_ok h).2
  obtain ⟨hj, _, dx4, mk4, _⟩ :=
    findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW s s4 find
  obtain ⟨_, active, _, _, _, _, sp4, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ find
  have room4 := room.of_sp_eq sp4
  obtain ⟨_, s6, settle, h⟩ := (bind_ok_iff ..).mp (bind_require_ok (bind_loadU8_ok h)).2
  have b6 := settleAndRefreshLeg_bucketDelta (kind := kind) tf.pf hj (room4.mono (by omega)) settle
  obtain ⟨_, step6, _⟩ := o13_settle_cert tf.pf hj (room4.mono (by omega)) active settle
  have room6 := step6.room_after (need := 400) room4
  obtain ⟨_, s7, raw7, h⟩ := (bind_ok_iff ..).mp h
  have b7 := raw_bucketDelta (kind := kind) (side := some side) tf.pf hj (room6.mono (by omega)) raw7
  obtain ⟨_, _, _, _, _, _, step7, _⟩ := TypedTradeWire3.creditLegRaw_pres tf.pf hj side raw cur
    ((settleAndRefreshLeg_id tf.pf hj (room4.mono (by omega)) settle).2 ▸ active)
    (room6.mono (by omega)) raw7
  have room7 := step7.room_after (need := 360) room6
  obtain ⟨_, s8, im, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨mem8, step8⟩ := requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  obtain ⟨_, v, debit, free⟩ := (bind_ok_iff ..).mp h
  exact (BucketDelta.of_reads dx4 mk4).trans (b6.trans (b7.trans ((stack_bucketDelta pf mem8).trans
    ((raw_bucketDelta (side := none) pf hi (step8.room_after (room7.mono (by omega))) debit).trans
      (free_bucketDelta pf hi free)))))

theorem liquidate_preserves_poolBucketSum {kind : UInt8} {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (sums : PoolBucketSum kind w.progId c w.dexKey) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, i,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed⟩ := liq_prefix_state room0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts bounds hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, _, _, hi, _, _, _, input, loc, settle, refresh, steps, _,
    liqFee, feeIn, feeOut, feeStep, metadata, bound, _, feeRun, tail⟩ := parsed
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts bounds hCpi unpack checks md pd
  have roomIn : StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1)
    fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, _, act2⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have legFrame : Leg.read feeIn (legPtrAt (b.dataPtr 2) i) =
      Leg.read sSettle (legPtrAt (b.dataPtr 2) i) := legs i hi
  have act : (Leg.read feeIn (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := by
    rw [legFrame]
    exact act2 ▸ active
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨feeDS, fee, FS⟩ := fee_stage P pf hnd inv policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  obtain ⟨deltaFee, ds, FA⟩ := pb_fee_credit (kind := kind) P pf hnd inv policy h22 hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have balance := ((stack_bucketDelta (kind := kind) pf input.1).trans
    (settleAndRefreshLeg_bucketDelta pf hi roomIn settle)).trans
      ((stack_bucketDelta pf mem).trans deltaFee)
  by_cases mode1 : mode = 1
  · subst mode
    obtain ⟨nine, lq, lo, cursor, _, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have feeHdr : AccMemUnchanged b.sPre feeOut (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean FS.foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
        (fun hit => by
          rcases FS.hdsS 0 hit with h | h
          all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr).1 num nine pf (size_le P.hD P.szD)
        (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    obtain ⟨oQ, oldQ, typedQ, _, _⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨out, _⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victim {x : Ptr} (hit : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
      exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
    have tailMem : MemStackOr feeOut sPost (DirtyData b ([0, 1, 2] ++ [7])) :=
      out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
        h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ))
    apply pb_commit_poolBucketSum P hnd inv sums FA tailMem (fun _ => List.mem_singleton.mp) ?_
      (FS.id.trans out.1) (balance.trans (mode1_bucketDelta pf hi ts.frame FS.room rest))
    intro j hj hit
    obtain rfl := List.mem_singleton.mp hit
    obtain ⟨hdr, _⟩ := pb_commit_frames hnd FA tailMem (fun _ => List.mem_singleton.mp)
    have read := (TxCommitFrame.readback_of_header (b := b8) (i := 7) ⟨ts.canonical, ts.writable⟩
      (hdr 7 (Nat.lt_of_lt_of_le (by decide) b8.hLen) (b8.hNonDup 7 ts.canonical) (.inr rfl))).1
    exact ⟨pbSized oldQ read.lookup zQ
      (read.data_size_eq.trans (show (b8.acct 7).data.size = _ from
        (congrArg (fun a : ChainAcct => a.data.size) (acctOrEmpty_eq_of_lookup oldQ)).trans zQ)) (by decide),
      Ne.symm (TypedChainSums.Transport.key_ne_dex b8 7 inv oldQ (zQ ▸ by decide))⟩
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
    obtain ⟨ident, _, frame, _, _⟩ := mode0_id_frame_gsum pf hi side _ cur
      (FS.room.mono (by omega)) tail
    exact pb_commit_poolBucketSum P hnd inv sums FA
      (frame.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit)) nofun nofun
      (FS.id.trans ident) (balance.trans (mode0_bucketDelta pf hi side _ cur (FS.room.mono (by omega)) tail))

#print axioms liquidate_preserves_poolBucketSum
end Percolator.Verify.TypedPoolBucketT2
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPoolBucketT2."
