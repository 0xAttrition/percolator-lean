import Percolator.Verify.TypedRewardBurnLens

/-!
Privilege checks, `BurnCpiInput`, `SettlementCpiRuntimeInput`, and `BurnSyscallStage` assembly
for constructive SPL burn settlement.
-/
namespace Percolator.Verify.TypedRewardBurnStage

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
open Percolator.Verify.TypedRewardBurnWire
open Percolator.Verify.TypedRewardBurnLens

theorem privBurn {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let I0 := (burnLayout z (v L.targetEscrowKey) m au).call.inv u
    let F0 := expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)
    let M0 := expectedCpiInfo z (burnBuf z + 88 + 56) m
    let A0 := expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au
    cpiPrivilegesValid u.mem I0 = true ∧
      cpiCalleeIsWritable u.mem I0 0 F0 = true ∧
      cpiCalleeIsWritable u.mem I0 1 M0 = true ∧
      cpiCalleeIsSigner u.mem I0 2 A0 = true := by
  dsimp only
  have bg := burnScratchBudget hz
  have hMetasPtr : ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).metasPtr =
      burnBuf z + 40 := hw.ixHdr.2.2.1
  have hMetasLen : ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).metasLen = 3 :=
    hw.ixHdr.2.2.2.1
  have hMetasNz : burnBuf z + 40 ≠ 0 := bg.off_ne_zero (by decide)
  have hSeedsPtr : ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).seedsPtr =
      burnBuf z + 272 + 56 := rfl
  have hSeedsLen : ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).seedsLen = 1 := rfl
  have hSeedsNz : burnBuf z + 272 + 56 ≠ 0 := by
    have : burnBuf z + 272 + 56 = burnBuf z + 328 := by
      simp only [u64_add_assoc]
      rfl
    rw [this]
    exact bg.off_ne_zero (by decide)
  have hMetas : decodeCpiMetas u.mem
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).metasPtr
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).metasLen.toNat =
      [⟨(v L.targetEscrowKey).keyPtr, true, false⟩, ⟨m.keyPtr, true, false⟩,
       ⟨au.keyPtr, false, true⟩] := hw.spec.metas
  have hInfos := burnInfosEq hw
  have hPrivMap : ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).callerSlotPrivileges =
      (t.serialize L c).callerSlotPrivileges :=
    hw.frame.privileges.trans hz.tailMeta.2.2.2.1
  obtain ⟨bEsc, hPrivEsc⟩ := pre.privs (v L.targetEscrowKey) (by simp)
  obtain ⟨bMint, hPrivMint⟩ := pre.privs m (by simp)
  have hEscW : (cpiCallerPrivileges
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).callerSlotPrivileges u.mem
      (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey))).2 = true := by
    unfold cpiCallerPrivileges
    rw [hPrivMap]
    change (match (t.serialize L c).callerSlotPrivileges (v L.targetEscrowKey + 72) with
      | some p => p | none => _).2 = true
    rw [hPrivEsc]
  have hMintW : (cpiCallerPrivileges
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).callerSlotPrivileges u.mem
      (expectedCpiInfo z (burnBuf z + 88 + 56) m)).2 = true := by
    unfold cpiCallerPrivileges
    rw [hPrivMap]
    change (match (t.serialize L c).callerSlotPrivileges (m + 72) with
      | some p => p | none => _).2 = true
    rw [hPrivMint]
  have hSig : cpiSignedBySeeds u.mem
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).callerProgramId
      (expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au).keyPtr
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).seedsPtr
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).seedsLen = true :=
    signedBurn inv pre hz hw
  obtain ⟨o0, o1, o2, o3, o4, o5, hcfg, hnws⟩ := pre.geo
  have hsEsc := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 8) (w := 32)
    (by omega) (by svm_frame_arith)
  have hsM := accSpanOfBounds (acc := m) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  have hsA := accSpanOfBounds (acc := au) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  have hkEsc : readPubkey u (v L.targetEscrowKey).keyPtr =
      accKey (t.serialize L c) (v L.targetEscrowKey) :=
    burnReadPubkey_acc hz hw _ hsEsc.1 hsEsc.2
  have hkM : readPubkey u m.keyPtr = accKey (t.serialize L c) m :=
    burnReadPubkey_acc hz hw _ hsM.1 hsM.2
  have hkA : readPubkey u au.keyPtr = a :=
    (burnReadPubkey_acc hz hw _ hsA.1 hsA.2).trans pre.auKey
  have hNodup := pre.keysNodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
  have hNeEM : memEq32 u.mem (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).keyPtr
      m.keyPtr = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have eq := (memEq32_iff_readPubkey u _ _).mp h
    exact hNodup.1.1 (hkEsc.symm.trans (eq.trans hkM))
  have hNeEA : memEq32 u.mem (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).keyPtr
      au.keyPtr = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have eq := (memEq32_iff_readPubkey u _ _).mp h
    exact hNodup.1.2 (hkEsc.symm.trans (eq.trans hkA))
  have hNeMA : memEq32 u.mem (expectedCpiInfo z (burnBuf z + 88 + 56) m).keyPtr
      au.keyPtr = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have eq := (memEq32_iff_readPubkey u _ _).mp h
    exact hNodup.2.1 (hkM.symm.trans (eq.trans hkA))
  have hEqE : memEq32 u.mem (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).keyPtr
      (v L.targetEscrowKey).keyPtr = true := memEq32_self _ _
  have hEqM : memEq32 u.mem (expectedCpiInfo z (burnBuf z + 88 + 56) m).keyPtr
      m.keyPtr = true := memEq32_self _ _
  have hEqA : memEq32 u.mem (expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au).keyPtr
      au.keyPtr = true := memEq32_self _ _
  have hMetasLen0 : (((burnLayout z (v L.targetEscrowKey) m au).call.inv u).metasLen == 0) =
      false := by
    rw [hMetasLen]
    rfl
  have hMetasPtr0 : (((burnLayout z (v L.targetEscrowKey) m au).call.inv u).metasPtr == 0) =
      false := beq_false_of_ne (hMetasPtr ▸ hMetasNz)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cpiPrivilegesValid
    have hS1 : decide (((burnLayout z (v L.targetEscrowKey) m au).call.inv u).seedsLen >
        MAX_CPI_SIGNERS) = false := by
      rw [hSeedsLen]
      decide
    have hS2 : (((burnLayout z (v L.targetEscrowKey) m au).call.inv u).seedsPtr == 0) = false :=
      beq_false_of_ne (hSeedsPtr ▸ hSeedsNz)
    have hM1 : decide (((burnLayout z (v L.targetEscrowKey) m au).call.inv u).metasLen > 255) =
        false := by
      rw [hMetasLen]
      decide
    simp only [hS1, hS2, hM1, hMetasLen0, hMetasPtr0, hMetas, hInfos, Bool.and_false,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, List.find?,
      hEqE, hEqM, hEqA, hNeEM, hNeEA, hNeMA, Bool.not_true, Bool.not_false, Bool.false_or,
      Bool.true_or, Bool.or_true, Bool.and_true, hEscW, hMintW, hSig]
  · unfold cpiCalleeIsWritable
    simp only [hEscW, hMetasLen0, hMetasPtr0, hMetas, hEqE, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Bool.true_and]
  · unfold cpiCalleeIsWritable
    simp only [hMintW, hMetasLen0, hMetasPtr0, hMetas, hEqM, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Bool.true_and]
  · unfold cpiCalleeIsSigner
    simp only [hMetasLen0, hMetasPtr0, hMetas, hEqA, hSig, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Bool.or_true, Bool.true_and]

theorem inputBurn {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    BurnCpiInput u.mem ((burnLayout z (v L.targetEscrowKey) m au).call.inv u)
      (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey))
      (expectedCpiInfo z (burnBuf z + 88 + 56) m)
      (expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au)
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)) := by
  obtain ⟨hLen, hOp, hAmt⟩ := burnOpcodeAndAmt hz.room hw
  obtain ⟨_, hW0, hW1, hS2⟩ := privBurn inv pre hz hw
  exact ⟨burn_progId inv pre hz hw, hLen, hOp, burnInfosEq hw, hAmt, hW0, hW1, hS2,
    burn_esc_owner inv pre hz hw, burn_mint_owner inv pre hz hw,
    burn_esc_len inv pre hz hw, burn_mint_len inv pre hz hw,
    burn_mint_init inv pre hz hw, burn_esc_init inv pre hz hw,
    burn_esc_nonNative inv pre hz hw, burn_esc_mint inv pre hz hw,
    burn_esc_auth inv pre hz hw, burn_noDelegate inv pre hz hw,
    UInt64.le_iff_toNat_le.mp (burn_esc_balanceGe inv pre hz hw),
    UInt64.le_iff_toNat_le.mp (burn_mint_supplyGe inv pre hz hw)⟩

theorem runtimeBurn {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let F0 := expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)
    let M0 := expectedCpiInfo z (burnBuf z + 88 + 56) m
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    SettlementCpiRuntimeInput u (burnBuf z) (burnBuf z + 88) 3 (burnBuf z + 272 + 56) 1
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u)
      (settlementBurnMem u.mem F0 M0 N0) := by
  intro F0 M0 N0
  have bg := burnScratchBudget hz
  have alloc : u.txDataAllocated = 0 := hw.frame.txAlloc.trans hz.tailMeta.2.2.1
  have base : u.cpiBaselineMem = none := hw.cfgKept.1.trans hz.tailMeta.2.2.2.2.1
  have direct : u.linkedCalleeProgs = [] := hw.cfgKept.2.2.trans hz.tailMeta.2.2.2.2.2
  have len := lens inv pre hz hw
  refine ⟨bg.nz0, Or.inr (bg.off_ne_zero (by decide)), by decide, rfl,
    (privBurn inv pre hz hw).1, ?_, ?_, ?_, len.1, ?_, ?_⟩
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

theorem stageBurn {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z) :
    Nonempty (BurnSyscallStage z (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) := by
  obtain ⟨w, run, hw⟩ := marshalBurn pre hz
  have bg := burnScratchBudget hz
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  refine ⟨⟨_, w, _, _, _, _, run, ?_, ?_, ?_, ?_, (lens inv pre hz hw).2, rfl, rfl, ?_, ?_,
    inputBurn inv pre hz hw, runtimeBurn inv pre hz hw⟩⟩
  · exact fun x hx => hw.frame.agreeAccMem hz.room.2 x (Nat.le_of_not_gt hx)
  · exact ⟨hw.frame.handler, hw.frame.caller, hw.frame.txAlloc, hw.frame.privileges,
      hw.cfgKept.1, hw.cfgKept.2.2⟩
  · have h1 := hz.room.1
    have h2 := hz.room.2
    unfold StackRoom
    rw [hw.frame.sp, bg.bNat, show (344 : UInt64).toNat = 344 from rfl]
    omega
  · exact hw.cfgKept.1.trans hz.tailMeta.2.2.2.2.1
  · exact (accDataSpan (acc := v L.targetEscrowKey) (off := 64) (w := 8)
      (by omega) (by svm_frame_arith)).2
  · exact (accDataSpan (acc := m) (off := 36) (w := 8) (by omega) (by svm_frame_arith)).2

end Percolator.Verify.TypedRewardBurnStage

#print axioms Percolator.Verify.TypedRewardBurnStage.privBurn
#print axioms Percolator.Verify.TypedRewardBurnStage.inputBurn
#print axioms Percolator.Verify.TypedRewardBurnStage.runtimeBurn
#print axioms Percolator.Verify.TypedRewardBurnStage.stageBurn
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardBurnStage."
