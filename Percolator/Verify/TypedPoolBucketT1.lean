import Percolator.Verify.TypedPoolBucketKernels

/-! `refreshLeg`, `clearDeadLeg`, and `claimResolved` preserve `PoolBucketSum` (Issue #136). -/
namespace Percolator.Verify.TypedPoolBucketT1
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 AgaveAuto TxCommitFrame TypedMarketSumsTransport TypedMarketSumsT1
open TypedGenesisNonFlatBacking TypedPoolBucketBase TypedPoolBucketKernels
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState}

theorem dmp_poolBucketSum {kind : UInt8} (u : DMPCtx c metas signers ix w.progId) (inv : w.Inv c)
    (sums : PoolBucketSum kind w.progId c w.dexKey)
    (mem : MemStackOr u.b.sPre sPost (TypedKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (ident : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (delta : w.dexKey = u.b.key 0 → BucketDelta kind u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1)) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  have frame := mem.weaken (fun _ => dmp_foot_dirty u)
  have read (i : Fin 3) (wr : metaIsWritable metas (u.b.key i) = true) := (readback_of_header (b := u.b) ⟨u.hnd i, wr⟩
      (u.b.hdr_unchanged_of_inDirtyDataSlots frame (u.hnd i))).1
  have d := read 0 u.wD
  have m := read 1 u.wM
  have p := read 2 u.wP
  have oldD := dmp_acct_eq u.b u.hD
  have oldM := dmp_acct_eq u.b u.hM
  have oldP := dmp_acct_eq u.b u.hP
  have dp := d.readStruct (svm_codec Dex) (by simpa only [oldD, u.szD] using Nat.le_refl _)
  change dexOf _ = Dex.read sPost (u.b.dataPtr 0) at dp
  have mp := m.readStruct (svm_codec Market) (by simpa only [oldM, u.szM] using Nat.le_refl _)
  change mktOf _ = Market.read sPost (u.b.dataPtr 1) at mp
  have fr := TypedMarketSumsTransport.avoid_frame u.b.hB frame
    (SlotsAvoid.of_dirtyDataSlots (b := u.b) (slots := [0, 1, 2])
      (dirty := fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) fun i hi => by
        rcases List.mem_cons.mp hi with h | h
        · exact Or.inl (congrArg u.b.key (Fin.ext h))
        rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inl (congrArg u.b.key (Fin.ext h)))
        · exact Or.inr (Or.inr (congrArg u.b.key (Fin.ext (List.mem_singleton.mp h)))))
  have other (k : Pubkey) (ne : k ≠ u.b.key 1) :
      PBKeyPres kind w.progId w.dexKey c (commitTx c metas signers sPost) k := by
    by_cases hd : k = u.b.key 0
    · subst k
      exact pbSized u.hD d.lookup u.szD (d.data_size_eq.trans (oldD ▸ u.szD)) (by decide)
    by_cases hp : k = u.b.key 2
    · subst k
      exact pbSized u.hP p.lookup u.szP (p.data_size_eq.trans (oldP ▸ u.szP)) (by decide)
    exact pbFramed fr (not_or.mpr ⟨hd, not_or.mpr ⟨ne, hp⟩⟩)
  apply PoolBucketSum.of_single_update (key := u.b.key 1) sums
  · intro k a live
    by_cases eq : k = u.b.key 1
    · exact Or.inl eq
    · exact Or.inr ((other k eq).2 a live)
  · exact fun k ne => (other k ne).1
  · have pre : IsMktAcct w.progId u.oM := ⟨u.ownM, u.szM, u.magM⟩
    have post : IsMktAcct w.progId ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1)) :=
      ⟨m.owner_eq.trans (oldM ▸ u.ownM), m.data_size_eq.trans (oldM ▸ pre.2.1), by
        change (mktOf _).magic = _
        rw [mp, ident.2.1, ← u.rdM]
        exact u.magM⟩
    have link : (mktOf u.oM).dex = u.b.key 0 := (congrArg Market.dex u.rdM).trans u.mktDex
    rw [pbCredit_lookup u.hM, pbCredit_lookup m.lookup]
    have linkPost : (mktOf ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1))).dex = u.b.key 0 :=
      (congrArg Market.dex mp).trans (ident.2.2.1.trans u.mktDex)
    simp only [pre, post, true_and, linkPost, link]
    by_cases eq : w.dexKey = u.b.key 0
    · have balance := delta eq
      simp only [BucketDelta, ← u.rdD, ← u.rdM] at balance
      simp only [eq, ite_true]
      rw [dp, show c.acctOrEmpty (u.b.key 0) = u.oD from dmp_acctOrEmpty u.hD]
      simp only [poolCredit_eq_mktPool, mp]
      exact balance
    · have neM := TypedChainSums.Transport.key_ne_dex u.b 1 inv u.hM (u.szM ▸ sz_dm.symm)
      have neP := TypedChainSums.Transport.key_ne_dex u.b 2 inv u.hP (u.szP ▸ by decide)
      obtain ⟨dex, _, hdex, _⟩ := inv
      obtain ⟨a, ha, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨eq, not_or.mpr ⟨neM, neP⟩⟩) hdex
      simp only [Ne.symm eq, ite_false, Nat.add_zero, Chain.acctOrEmpty, ha, hdex, dexOf, bytes]
theorem claim_tail_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (pay pp : UInt64)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () t) : BucketDelta kind s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    bdn result mid hf
    obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec pf i hi _ _ hf
    have next := sweep_bucketDelta (kind := kind) pf h
    unfold BucketDelta at next ⊢
    rw [hd, hm, c.rd, c.rm] at next
    simpa only [dexPoolTotal, mktPool] using next
theorem probe_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s sM s5 t : SvmState} (slot : UInt64) (mem : MemStackOr s sM (fun _ => False))
    (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok () s5)
    (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) slot s5 = .ok () t) : BucketDelta kind s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).stackOnly f mem
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h2
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r2) w2
  unfold BucketDelta
  rw [c.rd, c.rm]
theorem close_bucketDelta {kind : UInt8} {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (long : Bool) (raw : UInt64) (wd : Bool) (room : StackRoom s 16)
    (h : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw wd
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) s =
      .ok () t) : BucketDelta kind s t d m := by
  have run : closeSingleLegSide m (InvMkt.sOi long) (InvMkt.sRaw long) (InvMkt.sAdl long) raw wd s =
      .ok () t := by
    cases long
    all_goals exact h
  obtain ⟨_, _, _, read, writes, _⟩ := InvMkt.closeSide_effect long pf.vm room run
  have hd := Dex.read_eq_of_structMemWrites pf.vd pf.vm Market.fieldSpans_fit pf.dm writes
  simp only [BucketDelta, hd, read, mktPool, InvMkt.closedSide]
  cases h0 : (kind == 0)
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals split
  all_goals rfl
theorem clear_tail_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot : UInt64) (room : StackRoom s 40) (h : (do
      Leg.set_side (legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p i slot
      freeLegIfEmpty p i : SolanaM Unit) s = .ok () t) : BucketDelta kind s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s1 from s sp sp1
  stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s1 sp sp2
  sM (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk) as s3 from s2 sp sp3
  bdn result mid hs
  have sr : StackRoom s3 40 := by rwa [StackRoom, sp3, sp2, sp1]
  have next := (sync_bucketDelta (kind := kind) pf hi sr hs).trans (free_bucketDelta pf hi h)
  unfold BucketDelta at next ⊢
  simpa only [c.rd, c.rm, mktPool] using next
theorem clear_rest_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot raw : UInt64) (side : UInt8) (wd : Bool) (room : StackRoom s 56)
    (h : o13Rest m p i slot raw side wd s = .ok () t) : BucketDelta kind s t d m := by
  unfold o13Rest at h
  rcases dmp_ifRun h with ⟨long, h⟩ | ⟨long, h⟩
  all_goals
    obtain ⟨⟨⟩, mid, close, tail⟩ := (bind_ok_iff ..).mp h
    have run := (by simpa only [long, Bool.false_eq_true, ↓reduceIte] using close :
      (if side == SIDE_LONG then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
        Market.adlLongOff raw wd else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
        Market.adlShortOff raw wd) s = .ok () mid)
    exact (close_bucketDelta pf (side == SIDE_LONG) raw wd (room.mono (by decide)) run).trans
      (clear_tail_bucketDelta pf hi slot
        (StackStep.room_after room (closeSingleLegSide_frame pf (side == SIDE_LONG) raw wd
          (room.mono (by decide)) run).2) tail)

set_option hygiene false in
local macro "pb_prefix " H:ident : tactic => `(tactic| (
  change $H ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at run
  unfold $H at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
  have pf := u.pf))

def Trade1BucketDelta (kind : UInt8) (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ {c metas signers ix hCpi sPost}, AgaveTxBounds c metas signers ix →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    ∀ u0 : DMPCtx c metas signers ix w.progId,
      BucketDelta kind (u0.b.sPreCpi hCpi) sPost (u0.b.dataPtr 0) (u0.b.dataPtr 1)

theorem claimResolved_bucketDelta {kind : UInt8} : Trade1BucketDelta kind w .claimResolved := by
  intro c metas signers ix hCpi sPost bounds run u0
  pb_prefix Core.TradeAndLiqOps.handleClaimResolved
  generalize hs0 : serializeTxWithCpi c metas signers ix w.progId hCpi = s0 at h
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, _⟩ := TypedKernelInvPfl.findLegLoop_pure _ _ _ _ _ _ _ rfl find
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_all h
  subst hs0
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · svm_peel_step h
    exact claim_tail_bucketDelta pf hi _ _ h
  · obtain ⟨pay, mid, hp, h⟩ := (bind_ok_iff ..).mp h
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
      (k := 8) (by decide)
    exact (stack_bucketDelta pf (mulDiv64_step room hp).2.2.2.1).trans (claim_tail_bucketDelta pf hi _ _ h)

theorem refreshLeg_bucketDelta {kind : UInt8} : Trade1BucketDelta kind w .refreshLeg := by
  intro c metas signers ix hCpi sPost bounds run u0
  pb_prefix Core.TradeAndLiqOps.handleRefreshLeg
  svm_peel_step h
  obtain ⟨slot, sC, clock, h⟩ := (bind_ok_iff ..).mp h
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 96) (by decide)
  have step := o13_clock (room.mono (by decide)) clock
  have sr : StackRoom sC 56 := StackStep.room_after room step.2
  apply (stack_bucketDelta pf step.1).trans
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, _⟩ := findLegLoop_spec (h := find)
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_step h
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_peel_step h
      rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, _, hm, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, stepM⟩ := mulDiv64CeilSat_spec (by decide) (sr.mono (by decide)) hm
        svm_peel_all h
        exact probe_bucketDelta pf hi _ stepM.2.1 ((storeU8_ok_iff ..).mpr rfl) h
    · svm_peel_step h
      obtain ⟨rr, mid, settle, free⟩ := (bind_ok_iff ..).mp h
      exact (settleAndRefreshLeg_bucketDelta pf hi sr settle).trans (free_bucketDelta pf hi free)

theorem clearDeadLeg_bucketDelta {kind : UInt8} : Trade1BucketDelta kind w .clearDeadLeg := by
  intro c metas signers ix hCpi sPost bounds run u0
  pb_prefix Core.TradeAndLiqOps.handleClearDeadLeg
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by decide)
  svm_peel_step h
  bdn slot sC clock
  obtain ⟨clockMem, clockStep⟩ := o13_clock (room.mono (by decide)) clock
  svm_peel_step h
  bdn idx sF find
  obtain ⟨rfl, hFirst⟩ := findLegLoop_spec (h := find)
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 2 svm_peel_step h
  bdn sf mid settle
  have active := o10_first hFirst hi
  have sr := o13_room room clockStep (show 56 + 40 ≤ 2048 from by decide)
  have balance := settleAndRefreshLeg_bucketDelta (kind := kind) pf hi sr settle
  obtain ⟨_, stack, _⟩ := o13_settle_cert pf hi sr active settle
  obtain ⟨s3, freshMem, freshStep, rest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO)
    (mkt := u.b.slotPtr 1) (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr)
    (fData := AccountView.dataPtr (u.b.slotPtr 2)) (curSlot := slot)
    (o13_room room (clockStep.trans stack) (by decide)) h
  exact (stack_bucketDelta pf clockMem).trans (balance.trans ((stack_bucketDelta pf freshMem).trans
    (clear_rest_bucketDelta pf hi slot _ _ _
      (o13_room room ((clockStep.trans stack).trans freshStep) (by decide)) rest)))
theorem trade1_preserves_poolBucketSum {kind : UInt8} {o : LiveOp} {hCpi : VerifyCpiHandler}
    (scope : o ∈ [.refreshLeg, .clearDeadLeg, .claimResolved]) (inv : w.Inv c)
    (sums : PoolBucketSum kind w.progId c w.dexKey)
    (bounds : AgaveTxBounds c metas signers ix) (_policy : CpiPolicyAgave w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  have certificate : ∃ u : DMPCtx c metas signers ix w.progId,
      TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
    cases o
    all_goals simp at scope
    case refreshLeg => exact handleRefreshLeg_cert w bounds run
    case claimResolved => exact handleClaimResolved_cert w bounds run
    case clearDeadLeg =>
      obtain ⟨u, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
      exact ⟨u, cert⟩
  obtain ⟨u0, cert⟩ := certificate
  have hs := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  apply dmp_poolBucketSum u0 inv sums (fun x hx => (cert.1 x hx).trans (congrFun hs x))
  · have initial : DMId u0.b.sPre (u0.b.sPreCpi hCpi)
        (u0.b.dataPtr 0) (u0.b.dataPtr 1) (u0.b.dataPtr 2) :=
      ⟨congrArg Dex.magic (dmp_dex_mem hs _), congrArg Market.magic (dmp_mkt_mem hs _),
        congrArg Market.dex (dmp_mkt_mem hs _), congrArg PortfolioHeader.magic (dmp_hdr_mem hs _),
        congrArg PortfolioHeader.dex (dmp_hdr_mem hs _)⟩
    exact initial.trans cert.2.1
  · intro _
    suffices delta : BucketDelta kind (u0.b.sPreCpi hCpi) sPost (u0.b.dataPtr 0) (u0.b.dataPtr 1) by
      exact (BucketDelta.of_reads (dmp_dex_mem hs _) (dmp_mkt_mem hs _)).trans delta
    cases o
    all_goals simp at scope
    case claimResolved => exact claimResolved_bucketDelta bounds run u0
    case refreshLeg => exact refreshLeg_bucketDelta bounds run u0
    case clearDeadLeg => exact clearDeadLeg_bucketDelta bounds run u0

#print axioms trade1_preserves_poolBucketSum
end Percolator.Verify.TypedPoolBucketT1
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPoolBucketT1."
