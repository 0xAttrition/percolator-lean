import Percolator.Verify.TypedRewardBurnFields

/-!
Marshalling and PDA signer verification for `settleBurnStage`.
-/
namespace Percolator.Verify.TypedRewardBurnWire

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardAccountDbClosureFinal
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardAccountDbLiveness
  (SettlementCpiRuntimeInput settlementBurnMem)
open Percolator.Verify.TypedRewardBurnPre
open Percolator.Verify.TypedRewardBurnFields

theorem burnPrefix {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z : SvmState}
    (pre : BurnPre a e L c t v au m p y) (hz : BurnZone L c t z) :
    let B0 := burnBuf z
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let D0 := burnLayout z (v L.targetEscrowKey) m au
    ∃ w, (do
      storeU8 (B0 + 256) 0 8
      storeU64 (B0 + 256) 1 N0
      writeMetasList (B0 + 40) D0.entries
      writeInfosList (B0 + 88) D0.views
      CPI.writeInstruction B0 p.keyPtr (B0 + 40) 3 (B0 + 256) 9) { z with stackSp := B0 } =
      .ok () w ∧
    CpiScratchFrame B0 z.stackSp z w ∧ CpiStaging.CfgKept z w ∧
    IxHdrReady w B0 p.keyPtr (B0 + 40) 3 (B0 + 256) 9 ∧
    MetasReady w (B0 + 40) D0.entries ∧ InfosReady z w (B0 + 88) D0.views ∧
    BytesReady w (B0 + 256) ([8] ++ u64ToLeBytes N0) := by
  intro B0 N0 D0
  have bg := burnScratchBudget hz
  have hfit1 : 40 + 16 * D0.entries.length + 56 * D0.views.length ≤ 344 := by
    change 40 + 16 * 3 + 56 * 3 ≤ 344
    decide
  have h3a : D0.entries.length ≤ 255 := by
    change 3 ≤ 255
    decide
  have h3b : D0.views.length ≤ 255 := by
    change 3 ≤ 255
    decide
  have fit : D0.Fits B0 z.stackSp := bg.fits_metasFirst hfit1 h3a h3b
  have mems : ∀ x ∈ D0.views, WireAuto.CpiBufAuto.inAccMem x 88 := by
    intro x hx
    change x ∈ [v L.targetEscrowKey, m, au] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
    rcases hx with rfl | rfl | rfl
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  have hm256 : 40 + 16 * D0.entries.length ≤ 256 := by
    change 40 + 16 * 3 ≤ 256
    decide
  have hi256 : 88 + 56 * D0.views.length ≤ 256 := by
    change 88 + 56 * 3 ≤ 256
    decide
  obtain ⟨s2, sM, sI, w, op, hm, hi, hx, _, sc, cfg, me, inf, hd, br, _⟩ := CpiStaging.stageWord
    (L := D0) (km := 40) (ki := 88) (kd := 256) p 8 N0 bg fit mems rfl rfl rfl (by decide)
    hm256 hi256 (by decide)
  refine ⟨w, ?_, sc, cfg, hd, me, inf, br⟩
  obtain ⟨_, v', h1, h2⟩ := (bind_ok_iff ..).mp op
  exact (bind_ok_iff ..).mpr ⟨(), v', h1, (bind_ok_iff ..).mpr ⟨(), s2, h2,
    (bind_ok_iff ..).mpr ⟨(), sM, hm, (bind_ok_iff ..).mpr ⟨(), sI, hi, hx⟩⟩⟩⟩

private theorem writePdaSigner3_exists (sbuf : Ptr) (tag : UInt32) (key : Ptr) (bump : UInt8)
    (s : SvmState) :
    ∃ w, CPI.writePdaSigner3 sbuf tag key bump s = .ok (sbuf + 56) w ∧
      w.cpiTrace = s.cpiTrace ∧ w.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold CPI.writePdaSigner3 storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
  exact ⟨_, rfl, rfl, rfl⟩

private theorem burnBuf_arith {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {z : SvmState} (hz : BurnZone L c t z) :
    (burnBuf z).toNat + 344 = z.stackSp.toNat ∧
    z.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    457 ≤ z.stackSp.toNat := by
  have bg := burnScratchBudget hz
  have hb := bg.bNat
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have h1 := hz.room.1
  have h2 := hz.room.2
  omega

private theorem settleBurnStage_bind (tp esc tm au : AccountView) (amt : UInt64)
    (cfgKey : Ptr) (bump : UInt8) :
    settleBurnStage tp esc tm au amt cfgKey bump = (do
      let buf ← stackAlloc 344
      (do
        storeU8 (buf + 256) 0 8
        storeU64 (buf + 256) 1 amt
        writeMetasList (buf + 40) [(esc, 1, 0), (tm, 1, 0), (au, 0, 1)]
        writeInfosList (buf + 88) [esc, tm, au]
        CPI.writeInstruction buf tp.keyPtr (buf + 40) 3 (buf + 256) 9)
      let signersArr ← CPI.writePdaSigner3 (buf + 272) TAG_REW_AUTH cfgKey bump
      pure ⟨buf, buf + 88, 3, signersArr, 1⟩) := by
  have hrew : ∀ p, writeRewPdaSeeds p cfgKey bump =
      CPI.writePdaSigner3 p TAG_REW_AUTH cfgKey bump := fun _ => rfl
  unfold settleBurnStage
  simp only [hrew, writeMetasList, writeInfosList, bind_assoc, pure_bind,
    u64_add_assoc, UInt64.reduceAdd]

theorem marshalBurn {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z : SvmState}
    (pre : BurnPre a e L c t v au m p y) (hz : BurnZone L c t z) :
    let B0 := burnBuf z
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let b0 := (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)
    ∃ w, settleBurnStage p (v L.targetEscrowKey) m au N0 (v L.cfgKey).keyPtr b0 z =
      .ok ⟨B0, B0 + 88, 3, B0 + 272 + 56, 1⟩ w ∧
      BurnStagePost z w (v L.cfgKey) (v L.targetEscrowKey) m p au N0 b0 := by
  dsimp only
  obtain ⟨hB0, hHi, hLo⟩ := burnBuf_arith hz
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have h272 : (burnBuf z + 272).toNat = (burnBuf z).toNat + 272 := by
    apply u64_add_toNat_noWrap
    change (burnBuf z).toNat + 272 < 2 ^ 64
    omega
  obtain ⟨u, hpre, sc, cfg, hd, me, inf, br⟩ := burnPrefix pre hz
  obtain ⟨w, hseed, htr, hpr⟩ :=
    writePdaSigner3_exists (burnBuf z + 272) TAG_REW_AUTH (v L.cfgKey).keyPtr
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)) u
  have seedEnd : (burnBuf z + 272).toNat + 72 ≤ 2 ^ 64 := by omega
  obtain ⟨_, sp, hand, caller, tx, sl, pda, out, cfg2⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (burnBuf z + 272) TAG_REW_AUTH (v L.cfgKey).keyPtr
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)) u w
      (burnBuf z + 272 + 56) seedEnd hseed
  have sBnd : (burnBuf z).toNat ≤ (burnBuf z + 272).toNat ∧
      (burnBuf z + 272).toNat + 72 ≤ z.stackSp.toNat := by omega
  have scW := sc.stepSpan sBnd sp hand caller tx sl htr hpr out
  have h40 : (burnBuf z + 40).toNat = (burnBuf z).toNat + 40 := by
    apply u64_add_toNat_noWrap
    change (burnBuf z).toNat + 40 < 2 ^ 64
    omega
  have h88 : (burnBuf z + 88).toNat = (burnBuf z).toNat + 88 := by
    apply u64_add_toNat_noWrap
    change (burnBuf z).toNat + 88 < 2 ^ 64
    omega
  have h256 : (burnBuf z + 256).toNat = (burnBuf z).toNat + 256 := by
    apply u64_add_toNat_noWrap
    change (burnBuf z).toNat + 256 < 2 ^ 64
    omega
  have hdW : IxHdrReady w (burnBuf z) p.keyPtr (burnBuf z + 40) 3 (burnBuf z + 256) 9 :=
    hd.preserve out (by
      intro x hx
      unfold inSpanNat at hx ⊢
      omega)
  have meW : MetasReady w (burnBuf z + 40)
      (burnLayout z (v L.targetEscrowKey) m au).entries :=
    me.preserve out (by
      intro x hx
      change inSpanNat (burnBuf z + 40) 48 x at hx
      unfold inSpanNat at hx ⊢
      omega)
  have infW : InfosReady z w (burnBuf z + 88)
      (burnLayout z (v L.targetEscrowKey) m au).views :=
    inf.preserve out (by
      intro x hx
      change inSpanNat (burnBuf z + 88) 168 x at hx
      unfold inSpanNat at hx ⊢
      omega)
  have brLen : ([8] ++ u64ToLeBytes
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))).length = 9 := by
    simp [u64ToLeBytes]
  have brW : BytesReady w (burnBuf z + 256)
      ([8] ++ u64ToLeBytes ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))) :=
    br.preserve out (by
      intro x hx
      rw [brLen] at hx
      unfold inSpanNat at hx ⊢
      omega)
  have specW : CpiInvokeSpec z w (burnLayout z (v L.targetEscrowKey) m au).call p
      ⟨burnBuf z + 256, 9⟩ (burnLayout z (v L.targetEscrowKey) m au).entries
      (burnLayout z (v L.targetEscrowKey) m au).views :=
    CpiInvokeSpec.of_slices scW meW infW hdW
  have halloc : stackAlloc 344 z = .ok (burnBuf z) { z with stackSp := burnBuf z } := rfl
  have hStage : settleBurnStage p (v L.targetEscrowKey) m au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      (v L.cfgKey).keyPtr ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)) z =
      .ok ⟨burnBuf z, burnBuf z + 88, 3, burnBuf z + 272 + 56, 1⟩ w := by
    rw [settleBurnStage_bind, bind_ok_iff]
    exact ⟨burnBuf z, { z with stackSp := burnBuf z }, halloc,
      (bind_ok_iff ..).mpr ⟨(), u, hpre,
        (bind_ok_iff ..).mpr ⟨burnBuf z + 272 + 56, w, hseed, rfl⟩⟩⟩
  exact ⟨w, hStage, ⟨scW, cfg2.trans cfg, hdW, specW, brW, pda⟩⟩

theorem signedBurn {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    cpiSignedBySeeds u.mem u.callerProgramId au.keyPtr (burnBuf z + 272 + 56) 1 = true := by
  obtain ⟨hB0, hHi, hLo⟩ := burnBuf_arith hz
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  let sbuf : Ptr := burnBuf z + 240
  have hsbufNat : sbuf.toNat = (burnBuf z).toNat + 240 := by
    apply u64_add_toNat_noWrap
    change (burnBuf z).toNat + 240 < 2 ^ 64
    omega
  have hs32 : sbuf + 32 = burnBuf z + 272 := by
    simp only [sbuf, u64_add_assoc]
    rfl
  have hs40 : sbuf + 40 = burnBuf z + 272 + 8 := by
    simp only [sbuf, u64_add_assoc]
    rfl
  have hs88 : sbuf + 88 = burnBuf z + 272 + 56 := by
    simp only [sbuf, u64_add_assoc]
    rfl
  have hsbufLo : 0 < sbuf.toNat := by omega
  have hsbufHi : sbuf.toNat + 104 ≤ STACK_MEM_HI.toNat := by omega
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
      (t.serialize L c).callerProgramId =
      pubkeyToBytes (accKey (t.serialize L c) au) := by
    rw [hkeyCfg, pre.bumpEq, hcid, pre.auKey]
    exact inv.custody.derived
  have hoff : ConcreteIsOffCurvePda (accKey (t.serialize L c) au) := by
    rw [pre.auKey]
    exact inv.custody.offCurve
  obtain ⟨htag, hbmp, hs0, hs1, hs2, hs3, hs4, hs5, hsg0, hsg1⟩ := hw.pdaBuf
  have hres := ConstructiveAuto.pda3_signedBySeeds_ok (t.serialize L c) u u (v L.cfgKey).keyPtr
    au TAG_REW_AUTH ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)) sbuf
    hcidL hcidU hsbufLo hsbufHi hseedSpan.1 hseedSpan.2 (by omega) (by omega)
    (fun _ _ => rfl) (fun x hx => burnAccMem hz hw x hx)
    (by
      rw [hs32]
      exact htag)
    (by
      rw [hs32]
      exact hbmp)
    (by
      rw [hs40, UInt64.add_zero, hs32]
      exact hs0)
    (by
      rw [hs40, u64_add_assoc]
      exact hs1)
    (by
      rw [hs40, u64_add_assoc]
      exact hs2)
    (by
      rw [hs40, u64_add_assoc]
      exact hs3)
    (by
      rw [hs40, u64_add_assoc, hs32]
      exact hs4)
    (by
      rw [hs40, u64_add_assoc]
      exact hs5)
    (by
      rw [hs88, UInt64.add_zero, hs40]
      exact hsg0)
    (by
      rw [hs88, u64_add_assoc]
      exact hsg1)
    hpda hoff
  rw [← hs88]
  exact hres

end Percolator.Verify.TypedRewardBurnWire

#print axioms Percolator.Verify.TypedRewardBurnWire.burnPrefix
#print axioms Percolator.Verify.TypedRewardBurnWire.marshalBurn
#print axioms Percolator.Verify.TypedRewardBurnWire.signedBurn
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardBurnWire."
