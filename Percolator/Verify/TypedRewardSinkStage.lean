import Percolator.Verify.TypedRewardSinkCover

/-!
Privilege checks, `SinkCpiInput`, `SettlementCpiRuntimeInput`, and `NativeSyscallStage` assembly
for constructive native wSOL sink settlement (`burnMode ≠ 0`), deriving every escrow-backing and
lamport-debit obligation directly from `CompleteRewardDbInv`.
-/
namespace Percolator.Verify.TypedRewardSinkStage

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardAccountDbClosureFinal Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardAccountDbLiveness
  (SettlementCpiRuntimeInput settlementNativeSinkMem)
open Percolator.Verify.TypedRewardBurnPre Percolator.Verify.TypedRewardSinkPre
open Percolator.Verify.TypedRewardSinkFields Percolator.Verify.TypedRewardSinkBounds
open Percolator.Verify.TypedRewardSinkSbuf Percolator.Verify.TypedRewardSinkWire
open Percolator.Verify.TypedRewardSinkLens Percolator.Verify.TypedRewardSinkCover

theorem privSink {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let I0 := (sinkLayout z (v L.targetEscrowKey) m y au).call.inv u
    let F0 := sinkF0 z (v L.targetEscrowKey)
    let D0 := sinkD0 z y
    let A0 := sinkA0 z au
    cpiPrivilegesValid u.mem I0 = true ∧
      cpiCalleeIsWritable u.mem I0 0 F0 = true ∧
      cpiCalleeIsWritable u.mem I0 2 D0 = true ∧
      cpiCalleeIsSigner u.mem I0 3 A0 = true := by
  dsimp only
  have bg := sinkScratchBudget hz
  obtain ⟨hS, hB, _, hHi, hLo⟩ := sinkBuf_arith hz
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hMetasPtr : ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).metasPtr =
      sinkBuf z + 40 := hw.ixHdr.2.2.1
  have hMetasLen : ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).metasLen = 4 :=
    hw.ixHdr.2.2.2.1
  have hMetasNz : sinkBuf z + 40 ≠ 0 := bg.off_ne_zero (by decide)
  have hSeedsPtr : ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).seedsPtr =
      sinkSbuf z + 88 := rfl
  have hSeedsLen : ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).seedsLen = 1 := rfl
  have hSeedsNz : sinkSbuf z + 88 ≠ 0 := by
    have h88k : (88 : UInt64).toNat = 88 := rfl
    have h0k : (0 : UInt64).toNat = 0 := rfl
    have ha : (sinkSbuf z + 88).toNat = (sinkSbuf z).toNat + 88 := by
      rw [u64_add_toNat_noWrap (by omega), h88k]
    intro h
    have := congrArg UInt64.toNat h
    omega
  have hMetas : decodeCpiMetas u.mem
      ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).metasPtr
      ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).metasLen.toNat =
      [⟨(v L.targetEscrowKey).keyPtr, true, false⟩, ⟨m.keyPtr, false, false⟩,
       ⟨y.keyPtr, true, false⟩, ⟨au.keyPtr, false, true⟩] := hw.spec.metas
  have hInfos := sinkInfosEq hw
  have hPrivMap : ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).callerSlotPrivileges =
      (t.serialize L c).callerSlotPrivileges :=
    hw.frame.privileges.trans hz.tailMeta.2.2.2.1
  obtain ⟨bEsc, hPrivEsc⟩ := pre.privs (v L.targetEscrowKey) (by simp)
  obtain ⟨bY, hPrivY⟩ := pre.privs y (by simp)
  have hEscW : (cpiCallerPrivileges
      ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).callerSlotPrivileges u.mem
      (sinkF0 z (v L.targetEscrowKey))).2 = true := by
    unfold cpiCallerPrivileges
    rw [hPrivMap]
    change (match (t.serialize L c).callerSlotPrivileges (v L.targetEscrowKey + 72) with
      | some p => p | none => _).2 = true
    rw [hPrivEsc]
  have hYW : (cpiCallerPrivileges
      ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).callerSlotPrivileges u.mem
      (sinkD0 z y)).2 = true := by
    unfold cpiCallerPrivileges
    rw [hPrivMap]
    change (match (t.serialize L c).callerSlotPrivileges (y + 72) with
      | some p => p | none => _).2 = true
    rw [hPrivY]
  have hSig := signedSink inv pre hz hw
  obtain ⟨o0, o1, o2, o3, o4, o5, hcfg, hnws⟩ := pre.geo
  have hYnw := pre.sinkNW
  have hsEsc := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 8) (w := 32)
    (by omega) (by svm_frame_arith)
  have hsM := accSpanOfBounds (acc := m) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  have hsY := accSpanOfBounds (acc := y) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  have hsA := accSpanOfBounds (acc := au) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  have hkEsc : readPubkey u (v L.targetEscrowKey).keyPtr =
      accKey (t.serialize L c) (v L.targetEscrowKey) := sinkReadPubkey_acc hz hw _ hsEsc.1 hsEsc.2
  have hkM : readPubkey u m.keyPtr = accKey (t.serialize L c) m :=
    sinkReadPubkey_acc hz hw _ hsM.1 hsM.2
  have hkY : readPubkey u y.keyPtr = accKey (t.serialize L c) y :=
    sinkReadPubkey_acc hz hw _ hsY.1 hsY.2
  have hkA : readPubkey u au.keyPtr = a :=
    (sinkReadPubkey_acc hz hw _ hsA.1 hsA.2).trans pre.auKey
  have hNodup := pre.keysNodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
  have ne32 (p1 p2 : Ptr) (k1 k2 : Pubkey) (h1 : readPubkey u p1 = k1) (h2 : readPubkey u p2 = k2)
      (hne : k1 ≠ k2) : memEq32 u.mem p1 p2 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hne (h1.symm.trans (((memEq32_iff_readPubkey u _ _).mp h).trans h2))
  have hNeEM : memEq32 u.mem (sinkF0 z (v L.targetEscrowKey)).keyPtr m.keyPtr = false :=
    ne32 _ _ _ _ hkEsc hkM hNodup.1.1
  have hNeEY : memEq32 u.mem (sinkF0 z (v L.targetEscrowKey)).keyPtr y.keyPtr = false :=
    ne32 _ _ _ _ hkEsc hkY hNodup.1.2.1
  have hNeEA : memEq32 u.mem (sinkF0 z (v L.targetEscrowKey)).keyPtr au.keyPtr = false :=
    ne32 _ _ _ _ hkEsc hkA hNodup.1.2.2
  have hNeMY : memEq32 u.mem (sinkM0 z m).keyPtr y.keyPtr = false :=
    ne32 _ _ _ _ hkM hkY hNodup.2.1.1
  have hNeMA : memEq32 u.mem (sinkM0 z m).keyPtr au.keyPtr = false :=
    ne32 _ _ _ _ hkM hkA hNodup.2.1.2
  have hNeYA : memEq32 u.mem (sinkD0 z y).keyPtr au.keyPtr = false :=
    ne32 _ _ _ _ hkY hkA hNodup.2.2.1
  have hEqE : memEq32 u.mem (sinkF0 z (v L.targetEscrowKey)).keyPtr (v L.targetEscrowKey).keyPtr =
      true := memEq32_self _ _
  have hEqM : memEq32 u.mem (sinkM0 z m).keyPtr m.keyPtr = true := memEq32_self _ _
  have hEqY : memEq32 u.mem (sinkD0 z y).keyPtr y.keyPtr = true := memEq32_self _ _
  have hEqA : memEq32 u.mem (sinkA0 z au).keyPtr au.keyPtr = true := memEq32_self _ _
  have hMetasLen0 : (((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).metasLen == 0) =
      false := by
    rw [hMetasLen]
    rfl
  have hMetasPtr0 : (((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).metasPtr == 0) =
      false := beq_false_of_ne (hMetasPtr ▸ hMetasNz)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cpiPrivilegesValid
    have hS1 : decide (((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).seedsLen >
        MAX_CPI_SIGNERS) = false := by
      rw [hSeedsLen]
      decide
    have hS2 : (((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).seedsPtr == 0) = false :=
      beq_false_of_ne (hSeedsPtr ▸ hSeedsNz)
    have hM1 : decide (((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).metasLen > 255) =
        false := by
      rw [hMetasLen]
      decide
    have hSig' : cpiSignedBySeeds u.mem
        ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).callerProgramId
        (sinkA0 z au).keyPtr
        ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).seedsPtr
        ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).seedsLen = true := hSig
    simp only [hS1, hS2, hM1, hMetasLen0, hMetasPtr0, hMetas, hInfos, Bool.and_false,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, List.find?,
      hEqE, hEqM, hEqY, hEqA, hNeEM, hNeEY, hNeEA, hNeMY, hNeMA, hNeYA, Bool.not_true,
      Bool.not_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.and_true, hEscW, hYW, hSig']
  · unfold cpiCalleeIsWritable
    simp only [hEscW, hMetasLen0, hMetasPtr0, hMetas, hEqE, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Bool.true_and]
  · unfold cpiCalleeIsWritable
    simp only [hYW, hMetasLen0, hMetasPtr0, hMetas, hEqY, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Bool.true_and]
  · unfold cpiCalleeIsSigner
    have hSig' : cpiSignedBySeeds u.mem
        ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).callerProgramId
        (sinkA0 z au).keyPtr
        ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).seedsPtr
        ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).seedsLen = true := hSig
    simp only [hMetasLen0, hMetasPtr0, hMetas, hEqA, hSig', Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Bool.or_true, Bool.true_and]

theorem inputSink {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)))
    (native : (t.serialize L c).readU32 ((v L.targetEscrowKey).dataPtr + 109) ≠ 0) :
    SinkCpiInput u.mem ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u)
      (sinkF0 z (v L.targetEscrowKey)) (sinkM0 z m) (sinkD0 z y) (sinkA0 z au)
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)) := by
  obtain ⟨hLen, hOp, hAmt, _⟩ := sinkOpcodeAmtDec hw
  obtain ⟨_, hW0, hW2, hS3⟩ := privSink inv pre hz hw
  obtain ⟨hMi, hDec, hEi, hDi, _⟩ := sink_inits inv pre hz hw
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hYnw := pre.sinkNW
  exact ⟨sink_progId pre hz hw, hLen, hOp, sinkInfosEq hw, hAmt, hW0, hW2, hS3,
    sink_owner_eq pre hz hw (by omega) (by omega) pre.escOwner,
    sink_owner_eq pre hz hw (by omega) (by omega) pre.mintOwner,
    sink_owner_eq pre hz hw (by omega) (by omega) pre.sinkOwner,
    sink_len_eq pre hz (by omega) (by omega) pre.escSize,
    sink_len_eq pre hz (by omega) (by omega) pre.mintSize,
    sink_len_eq pre hz (by omega) (by omega) pre.sinkSize,
    hMi, hDec, hEi, hDi, sink_esc_mint pre hz hw, sink_dst_mint pre hz hw,
    sink_native_match pre hz hw native, sink_esc_auth inv pre hz hw,
    sink_noDelegate inv pre hz hw, sink_distinct pre hz hw,
    sink_esc_debit inv pre hz hw, sink_dst_credit inv pre hz hw,
    fun _ => sink_native_debit inv pre hz hw,
    fun _ => sink_native_credit inv pre hz hw⟩

theorem runtimeSink {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let F0 := sinkF0 z (v L.targetEscrowKey)
    let D0 := sinkD0 z y
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    SettlementCpiRuntimeInput u (sinkBuf z) (sinkBuf z + 104) 4 (sinkSbuf z + 88) 1
      ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u)
      (settlementNativeSinkMem u.mem F0 D0 N0) := by
  intro F0 D0 N0
  have bg := sinkScratchBudget hz
  have alloc : u.txDataAllocated = 0 := hw.frame.txAlloc.trans hz.tailMeta.2.2.1
  have base : u.cpiBaselineMem = none := hw.cfgKept.1.trans hz.tailMeta.2.2.2.2.1
  have direct : u.linkedCalleeProgs = [] := hw.cfgKept.2.2.trans hz.tailMeta.2.2.2.2.2
  have len := sinkLens inv pre hz hw
  refine ⟨bg.nz0, Or.inr (bg.off_ne_zero (by decide)), by decide, rfl,
    (privSink inv pre hz hw).1, ?_, ?_, ?_, len.1, ?_, ?_⟩
  · apply expectedCpiInfosList_valid z _ _ _ hw.spec.infos hw.frame.privileges
    intro x hx
    obtain ⟨lo, hi, slot⟩ := pre.callerAccs x hx
    refine ⟨lo, hi, ?_⟩
    rw [hz.tailMeta.2.2.2.1]
    exact slot
  · simp [base]
  · simp [cpiModeOf, direct]
  · rw [len.2, UInt64.add_zero]
    exact UInt64.le_refl _
  · rw [len.2, alloc]
    decide

theorem stageSink {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {n : UInt64} {z : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z) (hn7 : (n ≥ 7) = true)
    (native : (t.serialize L c).readU32 ((v L.targetEscrowKey).dataPtr + 109) ≠ 0) :
    Nonempty (NativeSyscallStage (t.serialize L c) z n (v L.cfgKey) (v e)
      (v L.targetEscrowKey) m p au y
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) := by
  obtain ⟨w, run, hw⟩ := marshalSink pre hz hn7
  obtain ⟨hS, hB, _, hHi, hLo⟩ := sinkBuf_arith hz
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hPriv := privSink inv pre hz hw
  have hGeom := sink_geometry pre
  refine ⟨⟨_, w, _, _, _, _, _, run, ?_, ?_, ?_, rfl, rfl, rfl, rfl,
    inputSink inv pre hz hw native, ?_, runtimeSink inv pre hz hw,
    sink_words pre, sinkCovered inv pre hz hw hPriv.2.1 hPriv.2.2.1, hGeom.1, hGeom.2⟩⟩
  · exact fun x hx => sinkAccMem hz hw x (Nat.le_of_not_gt hx)
  · exact hw.frame.handler.trans hz.tailMeta.1
  · unfold StackRoom
    rw [hw.frame.sp]
    omega
  · have hs := accDataSpan (acc := v L.targetEscrowKey) (off := 109) (w := 4)
      (by omega) (by svm_frame_arith)
    exact sinkReadU32_acc hz hw _ hs.1 hs.2

end Percolator.Verify.TypedRewardSinkStage

#print axioms Percolator.Verify.TypedRewardSinkStage.privSink
#print axioms Percolator.Verify.TypedRewardSinkStage.inputSink
#print axioms Percolator.Verify.TypedRewardSinkStage.runtimeSink
#print axioms Percolator.Verify.TypedRewardSinkStage.stageSink
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSinkStage."
