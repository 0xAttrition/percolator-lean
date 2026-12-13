import Percolator.Verify.TypedOiLeRawIdK
import Percolator.Verify.TypedOiLeRawClose
import Percolator.Verify.TypedMarketSumsT1
import LeanSVM.Verify.Hygiene

/-! `refreshLeg`, `clearDeadLeg`, and `claimResolved` preserve `AllMarketsOiLeRaw` (Issue #135). -/
namespace Percolator.Verify.TypedOiLeRawT1
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 AgaveAuto TxCommitFrame TypedMarketSumsTransport TypedMarketSumsT1
open TypedOiLeRawBase TypedOiLeRawIdK TypedOiLeRawClose
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState}

theorem dmp_oiLeRaw (u : DMPCtx c metas signers ix w.progId)
    (h : AllMarketsOiLeRaw w.progId w.dexKey c)
    (mem : MemStackOr u.b.sPre sPost (TypedKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (ident : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (step : OiLeRawMkt (Market.read u.b.sPre (u.b.dataPtr 1)) →
      OiLeRawMkt (Market.read sPost (u.b.dataPtr 1))) :
    AllMarketsOiLeRaw w.progId w.dexKey (commitTx c metas signers sPost) := by
  have frame := mem.weaken (fun _ => dmp_foot_dirty u)
  have read (i : Fin 3) (wr : metaIsWritable metas (u.b.key i) = true) :=
    (readback_of_header (b := u.b) ⟨u.hnd i, wr⟩
      (u.b.hdr_unchanged_of_inDirtyDataSlots frame (u.hnd i))).1
  have d := read 0 u.wD
  have m := read 1 u.wM
  have p := read 2 u.wP
  have oldD := dmp_acct_eq u.b u.hD
  have oldM := dmp_acct_eq u.b u.hM
  have oldP := dmp_acct_eq u.b u.hP
  have mp := m.readStruct (svm_codec Market) (by simpa only [oldM, u.szM] using Nat.le_refl _)
  change mktOf _ = Market.read sPost (u.b.dataPtr 1) at mp
  have fr := TypedMarketSumsTransport.avoid_frame u.b.hB frame
    (SlotsAvoid.of_dirtyDataSlots (b := u.b) (slots := [0, 1, 2])
      (dirty := fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) fun i hi => by
        rcases List.mem_cons.mp hi with e | e
        · exact Or.inl (congrArg u.b.key (Fin.ext e))
        rcases List.mem_cons.mp e with e | e
        · exact Or.inr (Or.inl (congrArg u.b.key (Fin.ext e)))
        · exact Or.inr (Or.inr (congrArg u.b.key (Fin.ext (List.mem_singleton.mp e)))))
  intro k a ha
  by_cases eqM : k = u.b.key 1
  · subst k
    cases Option.some.inj (m.lookup.symm.trans ha.1)
    have linkPost : (mktOf ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1))).dex = u.b.key 0 :=
      (congrArg Market.dex mp).trans (ident.2.2.1.trans u.mktDex)
    have linkPre : (mktOf u.oM).dex = u.b.key 0 := (congrArg Market.dex u.rdM).trans u.mktDex
    have dexEq : (mktOf u.oM).dex = w.dexKey := linkPre.trans (linkPost.symm.trans ha.2.2)
    have pre : OiLeRawMkt (Market.read u.b.sPre (u.b.dataPtr 1)) := by
      rw [← u.rdM]
      exact h (u.b.key 1) u.oM ⟨u.hM, ⟨u.ownM, u.szM, u.magM⟩, dexEq⟩
    rw [mp]
    exact step pre
  by_cases eqD : k = u.b.key 0
  · subst k
    exact oiKey_of_sized d.lookup (d.data_size_eq.trans (oldD ▸ u.szD)) (by decide) a ha
  by_cases eqP : k = u.b.key 2
  · subst k
    exact oiKey_of_sized p.lookup (p.data_size_eq.trans (oldP ▸ u.szP)) (by decide) a ha
  exact oiKey_of_framed h fr (not_or.mpr ⟨eqD, not_or.mpr ⟨eqM, eqP⟩⟩) a ha

private theorem claim_tail_oiRaw {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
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
      sweepResolvedDust d m : SolanaM Unit) s = .ok () t) :
    OiRawEq (Market.read s m) (Market.read t m) := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    bdn _ mid hf
    obtain ⟨_, _, _, _, _, _, hm⟩ := freeLegIfEmpty_spec pf i hi _ _ hf
    have sw := sweep_oiRaw pf h
    unfold OiRawEq at sw ⊢
    rw [hm, c.rm] at sw
    exact sw

private theorem probe_oiRaw {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s sM s5 t : SvmState} (slot : UInt64) (mem : MemStackOr s sM (fun _ => False))
    (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok () s5)
    (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) slot s5 = .ok () t) :
    OiRawEq (Market.read s m) (Market.read t m) := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).stackOnly f mem
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h2
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r2) w2
  rw [c.rm]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem clear_tail_oiRaw {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot : UInt64) (room : StackRoom s 40)
    (h : (do
      Leg.set_side (legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p i slot
      freeLegIfEmpty p i : SolanaM Unit) s = .ok () t) :
    OiRawEq (Market.read s m) (Market.read t m) := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s1 from s sp sp1
  stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s1 sp sp2
  sM (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk) as s3 from s2 sp sp3
  bdn _ mid hs
  have sr : StackRoom s3 40 := by
    rwa [StackRoom, sp3, sp2, sp1]
  have qSync := ((sync_oiRaw_idk pf hi slot).run (fun _ => sr) hs).2.toEq pf.vm
  have qFree := free_oiRaw pf hi h
  unfold OiRawEq at qSync qFree ⊢
  rw [c.rm] at qSync
  exact ⟨qFree.1.trans qSync.1, qFree.2.1.trans qSync.2.1,
    qFree.2.2.1.trans qSync.2.2.1, qFree.2.2.2.trans qSync.2.2.2⟩

private theorem clear_rest_oiLeRaw {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot raw : UInt64) (side : UInt8) (wd : Bool) (room : StackRoom s 56)
    (h : o13Rest m p i slot raw side wd s = .ok () t)
    (pre : OiLeRawMkt (Market.read s m)) : OiLeRawMkt (Market.read t m) := by
  unfold o13Rest at h
  rcases dmp_ifRun h with ⟨long, h⟩ | ⟨long, h⟩
  all_goals
    obtain ⟨⟨⟩, mid, close, tail⟩ := (bind_ok_iff ..).mp h
    have run := (by simpa only [long, Bool.false_eq_true, ↓reduceIte] using close :
      (if side == SIDE_LONG then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
        Market.adlLongOff raw wd else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
        Market.adlShortOff raw wd) s = .ok () mid)
    have hMid := closeSingleLegSide_preserves_oiLeRaw pf (side == SIDE_LONG) raw wd (room.mono (by decide)) run pre
    have sr := StackStep.room_after room (closeSingleLegSide_frame pf (side == SIDE_LONG) raw wd
      (room.mono (by decide)) run).2
    exact (clear_tail_oiRaw pf hi slot sr tail).toOiLeRaw hMid

set_option hygiene false in
local macro "oi1_prefix " H:ident : tactic => `(tactic| (
  change $H ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at run
  unfold $H at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
  have pf := u.pf))

private theorem claimResolved_oiStep {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.claimResolved.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (u0 : DMPCtx c metas signers ix w.progId) :
    OiLeRawMkt (Market.read (u0.b.sPreCpi hCpi) (u0.b.dataPtr 1)) →
      OiLeRawMkt (Market.read sPost (u0.b.dataPtr 1)) := by
  intro pre
  oi1_prefix Core.TradeAndLiqOps.handleClaimResolved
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
    exact (claim_tail_oiRaw pf hi _ _ h).toOiLeRaw pre
  · obtain ⟨pay, mid, hp, h⟩ := (bind_ok_iff ..).mp h
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
      (k := 8) (by decide)
    have eq1 := (QOiRaw.of_stackOnly pf.vm (mulDiv64_step room hp).2.2.2.1).toEq pf.vm
    exact (claim_tail_oiRaw pf hi _ _ h).toOiLeRaw (eq1.toOiLeRaw pre)

private theorem refreshLeg_oiStep {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.refreshLeg.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (u0 : DMPCtx c metas signers ix w.progId) :
    OiLeRawMkt (Market.read (u0.b.sPreCpi hCpi) (u0.b.dataPtr 1)) →
      OiLeRawMkt (Market.read sPost (u0.b.dataPtr 1)) := by
  intro pre
  oi1_prefix Core.TradeAndLiqOps.handleRefreshLeg
  svm_peel_step h
  obtain ⟨slot, sC, clock, h⟩ := (bind_ok_iff ..).mp h
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 96) (by decide)
  have step := o13_clock (room.mono (by decide)) clock
  have sr : StackRoom sC 56 := StackStep.room_after room step.2
  have preC := ((QOiRaw.of_stackOnly pf.vm step.1).toEq pf.vm).toOiLeRaw pre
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
        exact (probe_oiRaw pf hi _ stepM.2.1 ((storeU8_ok_iff ..).mpr rfl) h).toOiLeRaw preC
    · svm_peel_step h
      obtain ⟨rr, mid, settle, free⟩ := (bind_ok_iff ..).mp h
      have preS := ((settle_oiRaw pf hi sr settle).toEq pf.vm).toOiLeRaw preC
      exact (free_oiRaw pf hi free).toOiLeRaw preS

private theorem clearDeadLeg_oiStep {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.clearDeadLeg.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (u0 : DMPCtx c metas signers ix w.progId) :
    OiLeRawMkt (Market.read (u0.b.sPreCpi hCpi) (u0.b.dataPtr 1)) →
      OiLeRawMkt (Market.read sPost (u0.b.dataPtr 1)) := by
  intro pre
  oi1_prefix Core.TradeAndLiqOps.handleClearDeadLeg
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by decide)
  svm_peel_step h
  bdn slot sC clock
  obtain ⟨clockMem, clockStep⟩ := o13_clock (room.mono (by decide)) clock
  have preC := ((QOiRaw.of_stackOnly pf.vm clockMem).toEq pf.vm).toOiLeRaw pre
  svm_peel_step h
  bdn idx sF find
  obtain ⟨rfl, hFirst⟩ := findLegLoop_spec (h := find)
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 2 svm_peel_step h
  bdn sf mid settle
  have active := o10_first hFirst hi
  have sr := o13_room room clockStep (show 56 + 40 ≤ 2048 from by decide)
  have preS := ((settle_oiRaw pf hi sr settle).toEq pf.vm).toOiLeRaw preC
  obtain ⟨_, stack, _⟩ := o13_settle_cert pf hi sr active settle
  obtain ⟨s3, freshMem, freshStep, rest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO)
    (mkt := u.b.slotPtr 1) (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr)
    (fData := AccountView.dataPtr (u.b.slotPtr 2)) (curSlot := slot)
    (o13_room room (clockStep.trans stack) (by decide)) h
  have preF := ((QOiRaw.of_stackOnly pf.vm freshMem).toEq pf.vm).toOiLeRaw preS
  exact clear_rest_oiLeRaw pf hi slot _ _ _
    (o13_room room ((clockStep.trans stack).trans freshStep) (by decide)) rest preF

/-- `refreshLeg`, `clearDeadLeg`, and `claimResolved` all preserve `AllMarketsOiLeRaw`. -/
theorem trade1_preserves_oiLeRaw {o : LiveOp} {hCpi : VerifyCpiHandler}
    (scope : o ∈ [.refreshLeg, .clearDeadLeg, .claimResolved])
    (h : AllMarketsOiLeRaw w.progId w.dexKey c) (bounds : AgaveTxBounds c metas signers ix)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    AllMarketsOiLeRaw w.progId w.dexKey (commitTx c metas signers sPost) := by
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
  apply dmp_oiLeRaw u0 h (fun x hx => (cert.1 x hx).trans (congrFun hs x))
  · have initial : DMId u0.b.sPre (u0.b.sPreCpi hCpi)
        (u0.b.dataPtr 0) (u0.b.dataPtr 1) (u0.b.dataPtr 2) :=
      ⟨congrArg Dex.magic (dmp_dex_mem hs _), congrArg Market.magic (dmp_mkt_mem hs _),
        congrArg Market.dex (dmp_mkt_mem hs _), congrArg PortfolioHeader.magic (dmp_hdr_mem hs _),
        congrArg PortfolioHeader.dex (dmp_hdr_mem hs _)⟩
    exact initial.trans cert.2.1
  · intro pre
    have preCpi : OiLeRawMkt (Market.read (u0.b.sPreCpi hCpi) (u0.b.dataPtr 1)) :=
      (dmp_mkt_mem hs (u0.b.dataPtr 1)).symm ▸ pre
    cases o
    all_goals simp at scope
    case claimResolved => exact claimResolved_oiStep bounds run u0 preCpi
    case refreshLeg => exact refreshLeg_oiStep bounds run u0 preCpi
    case clearDeadLeg => exact clearDeadLeg_oiStep bounds run u0 preCpi

#print axioms trade1_preserves_oiLeRaw

end Percolator.Verify.TypedOiLeRawT1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOiLeRawT1."
