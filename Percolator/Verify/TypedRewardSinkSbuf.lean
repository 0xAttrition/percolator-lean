import Percolator.Verify.TypedRewardSinkBounds

/-!
First-stage stack buffer (`sbuf`) marshalling and PDA signer verification for `settleTransferStage`.
-/
namespace Percolator.Verify.TypedRewardSinkSbuf

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardAccountDbClosureFinal Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace Percolator.Verify.TypedRewardBurnPre
open Percolator.Verify.TypedRewardSinkPre

private def sinkTransferRaw (tp esc tm sink au : AccountView) (amount : UInt64)
    (decimals : UInt8) (key : Ptr) (bump : UInt8) : SolanaM SettleCall := do
  let sbuf ← stackAlloc 104
  storeU64 sbuf 0 esc
  storeU64 sbuf 8 tm
  storeU64 sbuf 16 sink
  storeU64 sbuf 24 au
  let seedBuf := sbuf + 32
  let seedsArr := sbuf + 40
  let signersArr := sbuf + 88
  storeU32 seedBuf 0 TAG_REW_AUTH
  storeU8 seedBuf 4 bump
  storeU64 seedsArr 0 seedBuf
  storeU64 seedsArr 8 4
  storeU64 seedsArr 16 key
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (seedBuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  let source ← loadU64 sbuf 0
  let mint ← loadU64 sbuf 8
  let dest ← loadU64 sbuf 16
  let authority ← loadU64 sbuf 24
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  storeU8 data 0 12
  storeU64 data 1 amount
  storeU8 data 9 decimals
  CPI.writeMeta metas source 1 0
  CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0
  CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos source
  CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest
  CPI.writeAccountInfo (infos + 168) authority
  CPI.writeInstruction buf tp.keyPtr metas 4 data 10
  pure ⟨buf, infos, 4, signersArr, if signersArr == 0 then 0 else 1⟩

def sinkTransferNorm (tp esc tm sink au : AccountView) (amount : UInt64)
    (decimals : UInt8) (key : Ptr) (bump : UInt8) : SolanaM SettleCall := do
  let sbuf ← stackAlloc 104
  storeU64 sbuf 0 esc
  storeU64 sbuf 8 tm
  storeU64 sbuf 16 sink
  storeU64 sbuf 24 au
  let signersArr ← CPI.writePdaSigner3 (sbuf + 32) TAG_REW_AUTH key bump
  let source ← loadU64 sbuf 0
  let mint ← loadU64 sbuf 8
  let dest ← loadU64 sbuf 16
  let authority ← loadU64 sbuf 24
  let buf ← stackAlloc 344
  (storeU8 (buf + 328) 0 12 >>= fun _ => storeU64 (buf + 328) 1 amount)
  storeU8 (buf + 328) 9 decimals
  writeMetasList (buf + 40) [(source, 1, 0), (mint, 0, 0), (dest, 1, 0), (authority, 0, 1)]
  writeInfosList (buf + 104) [source, mint, dest, authority]
  CPI.writeInstruction buf tp.keyPtr (buf + 40) 4 (buf + 328) 10
  pure ⟨buf, buf + 104, 4, signersArr, if signersArr == 0 then 0 else 1⟩

theorem settleTransferStage_eq_norm (tp esc tm sink au : AccountView) (amount : UInt64)
    (decimals : UInt8) (key : Ptr) (bump : UInt8) (z : SvmState) :
    settleTransferStage tp esc tm sink au amount decimals key bump z =
      sinkTransferNorm tp esc tm sink au amount decimals key bump z := by
  change sinkTransferRaw tp esc tm sink au amount decimals key bump z = _
  unfold sinkTransferRaw sinkTransferNorm
  simp only [CPI.writePdaSigner3, writeMetasList, writeInfosList, bind_assoc, pure_bind,
    u64_add_assoc, UInt64.reduceAdd]

theorem sinkBuf_arith {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {z : SvmState} (hz : BurnZone L c t z) :
    (sinkSbuf z).toNat + 104 = z.stackSp.toNat ∧
    (sinkBuf z).toNat + 344 = (sinkSbuf z).toNat ∧
    sinkSbuf z - 344 = sinkBuf z ∧
    z.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ 457 ≤ z.stackSp.toNat := by
  have h1 := hz.room.1
  have h2 := hz.room.2
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have h448 : (448 : UInt64).toNat = 448 := rfl
  have hs : (sinkSbuf z).toNat = z.stackSp.toNat - 104 := by
    rw [u64_sub_toNat_noWrap (by omega), h104]
  have hb : (sinkBuf z).toNat = z.stackSp.toNat - 448 := by
    rw [u64_sub_toNat_noWrap (by omega), h448]
  have heq : sinkSbuf z - 344 = sinkBuf z := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega), hs, h344, hb]
    omega
  exact ⟨by omega, by omega, heq, h2, h1⟩

theorem sbufStage {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {z : SvmState} (hz : BurnZone L c t z) (esc m y au : AccountView)
    (key : Ptr) (bump : UInt8) :
    ∃ u1, (do
        storeU64 (sinkSbuf z) 0 esc
        storeU64 (sinkSbuf z) 8 m
        storeU64 (sinkSbuf z) 16 y
        storeU64 (sinkSbuf z) 24 au
        CPI.writePdaSigner3 (sinkSbuf z + 32) TAG_REW_AUTH key bump)
        { z with stackSp := sinkSbuf z } =
      .ok (sinkSbuf z + 88) u1 ∧
      CpiScratchFrame (sinkSbuf z) z.stackSp z u1 ∧ CpiStaging.CfgKept z u1 ∧
      SplTokenSpecs.Pda3BufAt u1 (sinkSbuf z + 32) TAG_REW_AUTH key bump ∧
      u1.readU64 (sinkSbuf z + 0) = esc ∧ u1.readU64 (sinkSbuf z + 8) = m ∧
      u1.readU64 (sinkSbuf z + 16) = y ∧ u1.readU64 (sinkSbuf z + 24) = au := by
  obtain ⟨hS, _, _, hHi, hLo⟩ := sinkBuf_arith hz
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  let s0 : SvmState := { z with stackSp := sinkSbuf z }
  have sc0 : CpiScratchFrame (sinkSbuf z) z.stackSp z s0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨s1, h1⟩ := storeU64_ok (sinkSbuf z) 0 esc s0
  obtain ⟨s2, h2⟩ := storeU64_ok (sinkSbuf z) 8 m s1
  obtain ⟨s3, h3⟩ := storeU64_ok (sinkSbuf z) 16 y s2
  obtain ⟨s4, h4⟩ := storeU64_ok (sinkSbuf z) 24 au s3
  have step64 (a b : SvmState) (off val : UInt64) (ho : off.toNat + 8 ≤ 32)
      (h : storeU64 (sinkSbuf z) off val a = .ok () b) :
      b.stackSp = a.stackSp ∧ b.cpiHandler = a.cpiHandler ∧ b.callerProgramId = a.callerProgramId ∧
      b.txDataAllocated = a.txDataAllocated ∧ b.slot = a.slot ∧ b.cpiTrace = a.cpiTrace ∧
      b.callerSlotPrivileges = a.callerSlotPrivileges ∧ CpiStaging.CfgKept a b ∧
      b.readU64 (sinkSbuf z + off) = val ∧
      (∀ x, ¬ inSpanNat (sinkSbuf z + off) 8 x → b.mem x = a.mem x) := by
    cases h
    have hadd : (sinkSbuf z + off).toNat = (sinkSbuf z).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩,
      readU64_writeU64_same' a (sinkSbuf z + off) val,
      fun x hx => (memWriteU64_eq_writeU64_mem a (sinkSbuf z + off) val x).symm.trans
        (memWriteU64_outside a.mem (sinkSbuf z + off) x val (by omega) hx)⟩
  obtain ⟨sp1, ha1, ca1, tx1, sl1, tr1, pr1, cg1, rd1, out1⟩ := step64 s0 s1 0 esc (by decide) h1
  obtain ⟨sp2, ha2, ca2, tx2, sl2, tr2, pr2, cg2, rd2, out2⟩ := step64 s1 s2 8 m (by decide) h2
  obtain ⟨sp3, ha3, ca3, tx3, sl3, tr3, pr3, cg3, rd3, out3⟩ := step64 s2 s3 16 y (by decide) h3
  obtain ⟨sp4, ha4, ca4, tx4, sl4, tr4, pr4, cg4, rd4, out4⟩ := step64 s3 s4 24 au (by decide) h4
  have hadd (k : UInt64) (hk : k.toNat ≤ 32) :
      (sinkSbuf z + k).toNat = (sinkSbuf z).toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have h0 : (sinkSbuf z + 0).toNat = (sinkSbuf z).toNat := by simp
  have h8 : (sinkSbuf z + 8).toNat = (sinkSbuf z).toNat + 8 := hadd 8 (by decide)
  have h16 : (sinkSbuf z + 16).toNat = (sinkSbuf z).toNat + 16 := hadd 16 (by decide)
  have h24 : (sinkSbuf z + 24).toNat = (sinkSbuf z).toNat + 24 := hadd 24 (by decide)
  have h32 : (sinkSbuf z + 32).toNat = (sinkSbuf z).toNat + 32 := hadd 32 (by decide)
  have sc1 := sc0.stepSpan (by omega) sp1 ha1 ca1 tx1 sl1 tr1 pr1 out1
  have sc2 := sc1.stepSpan (by omega) sp2 ha2 ca2 tx2 sl2 tr2 pr2 out2
  have sc3 := sc2.stepSpan (by omega) sp3 ha3 ca3 tx3 sl3 tr3 pr3 out3
  have sc4 := sc3.stepSpan (by omega) sp4 ha4 ca4 tx4 sl4 tr4 pr4 out4
  have hpdaEx : ∃ u1, CPI.writePdaSigner3 (sinkSbuf z + 32) TAG_REW_AUTH key bump s4 =
      .ok (sinkSbuf z + 32 + 56) u1 ∧ u1.cpiTrace = s4.cpiTrace ∧
      u1.callerSlotPrivileges = s4.callerSlotPrivileges := by
    unfold CPI.writePdaSigner3 storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
    exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨u1, hseed, tr5, pr5⟩ := hpdaEx
  obtain ⟨_, sp5, ha5, ca5, tx5, sl5, pda, out5, cg5⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (sinkSbuf z + 32) TAG_REW_AUTH key bump s4 u1
      (sinkSbuf z + 32 + 56) (by omega) hseed
  have sc5 := sc4.stepSpan (by omega) sp5 ha5 ca5 tx5 sl5 tr5 pr5 out5
  have h88eq : sinkSbuf z + 32 + 56 = sinkSbuf z + 88 := by
    simp only [u64_add_assoc]
    rfl
  have rdKeep (p : Ptr) (hp1 : (sinkSbuf z).toNat ≤ p.toNat)
      (hp2 : p.toNat + 8 ≤ (sinkSbuf z).toNat + 32) (a b : SvmState) (q : Ptr) (wq : Nat)
      (hsep : p.toNat + 8 ≤ q.toNat ∨ q.toNat + wq ≤ p.toNat)
      (hout : ∀ x, ¬ inSpanNat q wq x → b.mem x = a.mem x) : b.readU64 p = a.readU64 p :=
    readU64_eq_of_mem_agree (by omega) fun x hx => hout x fun hq => by
      unfold inSpanNat at hx hq
      omega
  have r0 : u1.readU64 (sinkSbuf z + 0) = esc := by
    rw [rdKeep _ (by omega) (by omega) s4 u1 _ 72 (Or.inl (by omega)) out5,
      rdKeep _ (by omega) (by omega) s3 s4 _ 8 (Or.inl (by omega)) out4,
      rdKeep _ (by omega) (by omega) s2 s3 _ 8 (Or.inl (by omega)) out3,
      rdKeep _ (by omega) (by omega) s1 s2 _ 8 (Or.inl (by omega)) out2, rd1]
  have r1 : u1.readU64 (sinkSbuf z + 8) = m := by
    rw [rdKeep _ (by omega) (by omega) s4 u1 _ 72 (Or.inl (by omega)) out5,
      rdKeep _ (by omega) (by omega) s3 s4 _ 8 (Or.inl (by omega)) out4,
      rdKeep _ (by omega) (by omega) s2 s3 _ 8 (Or.inl (by omega)) out3, rd2]
  have r2 : u1.readU64 (sinkSbuf z + 16) = y := by
    rw [rdKeep _ (by omega) (by omega) s4 u1 _ 72 (Or.inl (by omega)) out5,
      rdKeep _ (by omega) (by omega) s3 s4 _ 8 (Or.inl (by omega)) out4, rd3]
  have r3 : u1.readU64 (sinkSbuf z + 24) = au := by
    rw [rdKeep _ (by omega) (by omega) s4 u1 _ 72 (Or.inl (by omega)) out5, rd4]
  refine ⟨u1, ?_, sc5, cg5.trans (cg4.trans (cg3.trans (cg2.trans cg1))), pda, r0, r1, r2, r3⟩
  refine (bind_ok_iff ..).mpr ⟨(), s1, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2,
    (bind_ok_iff ..).mpr ⟨(), s3, h3, (bind_ok_iff ..).mpr ⟨(), s4, h4, ?_⟩⟩⟩⟩
  rw [← h88eq]
  exact hseed

theorem pdaBuf_preserve {u w : SvmState} {p key : Ptr} {tag : UInt32} {bump : UInt8}
    (hp : SplTokenSpecs.Pda3BufAt u p tag key bump) (hpNW : p.toNat + 72 ≤ 2 ^ 64)
    (hag : ∀ x, inSpanNat p 72 x → w.mem x = u.mem x) :
    SplTokenSpecs.Pda3BufAt w p tag key bump := by
  have rd64 (off : UInt64) (ho : off.toNat + 8 ≤ 72) :
      w.readU64 (p + off) = u.readU64 (p + off) := by
    have ha : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_mem_agree (by omega) fun x hx => hag x (by
      unfold inSpanNat at hx ⊢
      omega)
  have rd32 : w.readU32 p = u.readU32 p :=
    readU32_eq_of_mem_agree (by omega) fun x hx => hag x (by
      unfold inSpanNat at hx ⊢
      omega)
  have hp4 : w.mem (p + 4) = u.mem (p + 4) := hag (p + 4) (by
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have ha : (p + 4).toNat = p.toNat + 4 := by
      rw [u64_add_toNat_noWrap (by omega), h4]
    unfold inSpanNat
    omega)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hp
  exact ⟨rd32.trans a0, hp4.trans a1, (rd64 8 (by decide)).trans a2,
    (rd64 16 (by decide)).trans a3, (rd64 24 (by decide)).trans a4,
    (rd64 32 (by decide)).trans a5, (rd64 40 (by decide)).trans a6,
    (rd64 48 (by decide)).trans a7, (rd64 56 (by decide)).trans a8,
    (rd64 64 (by decide)).trans a9⟩

theorem signedSink {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    cpiSignedBySeeds u.mem u.callerProgramId au.keyPtr (sinkSbuf z + 88) 1 = true := by
  obtain ⟨hS, _, _, hHi, hLo⟩ := sinkBuf_arith hz
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hseedSpan := accSpanOfBounds (acc := v L.cfgKey) (off := 8) (w := 32)
    (by omega) (by svm_frame_arith)
  have hcid : (t.serialize L c).callerProgramId = pubkeyToBytes L.progId := rfl
  have hcidL : (t.serialize L c).callerProgramId.length = 32 := by
    rw [hcid]
    simp [pubkeyToBytes, u64ToLeBytes]
  have hcidU : u.callerProgramId = (t.serialize L c).callerProgramId :=
    hw.frame.caller.trans hz.tailMeta.2.1
  have hkeyCfg : readPubkey (t.serialize L c) (v L.cfgKey).keyPtr = L.cfgKey := pre.cfgKey
  have hpda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH
      (readPubkey (t.serialize L c) (v L.cfgKey).keyPtr)
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)))
      (t.serialize L c).callerProgramId = pubkeyToBytes (accKey (t.serialize L c) au) := by
    rw [hkeyCfg, pre.bumpEq, hcid, pre.auKey]
    exact inv.custody.derived
  have hoff : ConcreteIsOffCurvePda (accKey (t.serialize L c) au) := by
    rw [pre.auKey]
    exact inv.custody.offCurve
  obtain ⟨htag, hbmp, hs0, hs1, hs2, hs3, hs4, hs5, hsg0, hsg1⟩ := hw.pdaBuf
  have hs40 : sinkSbuf z + 40 = sinkSbuf z + 32 + 8 := by
    simp only [u64_add_assoc]
    rfl
  have hs88 : sinkSbuf z + 88 = sinkSbuf z + 32 + 56 := by
    simp only [u64_add_assoc]
    rfl
  exact ConstructiveAuto.pda3_signedBySeeds_ok (t.serialize L c) u u (v L.cfgKey).keyPtr
    au TAG_REW_AUTH ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))
    (sinkSbuf z) hcidL hcidU (by omega) (by omega) hseedSpan.1 hseedSpan.2 (by omega) (by omega)
    (fun _ _ => rfl) (fun x hx => sinkAccMem hz hw x hx) htag hbmp
    (by
      rw [hs40, UInt64.add_zero]
      exact hs0)
    (by rw [hs40, u64_add_assoc]
        exact hs1)
    (by rw [hs40, u64_add_assoc]
        exact hs2)
    (by rw [hs40, u64_add_assoc]
        exact hs3)
    (by rw [hs40, u64_add_assoc]
        exact hs4)
    (by rw [hs40, u64_add_assoc]
        exact hs5)
    (by rw [hs88, UInt64.add_zero, hs40]
        exact hsg0)
    (by rw [hs88, u64_add_assoc]
        exact hsg1) hpda hoff

end Percolator.Verify.TypedRewardSinkSbuf

#print axioms Percolator.Verify.TypedRewardSinkSbuf.sbufStage
#print axioms Percolator.Verify.TypedRewardSinkSbuf.signedSink
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSinkSbuf."
