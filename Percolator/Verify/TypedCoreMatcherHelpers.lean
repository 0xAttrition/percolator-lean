import Percolator.Verify.TypedCoreLiveOpsDischarge
import Percolator.Verify.TypedCorePoolHistoryProjection

/-!
Matcher CPI isolation helpers for `handleTradeWithMatcher`:
- `MatcherPreservesModule modId hCpi`: a matcher CPI invocation (`metasLen ≤ 3`, leading byte `2`)
  targeting `modId` fails under `hCpi`. Proved with zero extra assumptions for `defaultCpiHandler`,
  `AuthenticCpi w hCpi`, and `calleeLinkedProgramCpiHandler modId InsuranceModule.dispatch hRest`.
- `matcherCall_ne_module`: any succeeding `callExternalSigned` matcher CPI satisfies `b.key i4 ≠ modId`.
-/
namespace Percolator.Verify.TypedCoreMatcherHelpers

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.CPI CpiInvokeAuto Percolator Percolator.Core
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCorePoolHistoryProjection

/-- A matcher CPI (`≤ 3` account metas, leading opcode byte `2`) targeting `modId` cannot succeed. -/
def MatcherPreservesModule (modId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  ∀ mem inv, isProgInv modId mem inv → inv.metasLen.toNat ≤ 3 →
    1 ≤ inv.dataLen.toNat → mem inv.dataPtr = 2 → (hCpi mem inv).1 ≠ 0

private theorem pubkey_eq_of_words {p q : Pubkey}
    (h0 : p.w0 = q.w0) (h1 : p.w1 = q.w1) (h2 : p.w2 = q.w2) (h3 : p.w3 = q.w3) : p = q := by
  cases p
  cases q
  simp_all only

private theorem u64_or_zero {a b : UInt64} (h : (a ||| b) = 0) : a = 0 ∧ b = 0 := by
  have hbv : a.toBitVec ||| b.toBitVec = 0 := congrArg UInt64.toBitVec h
  have ht (i : Nat) (hi : i < 64) : (a.toBitVec ||| b.toBitVec)[i] = false := by
    rw [hbv]
    simp
  refine ⟨UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getElem_eq fun i hi => ?_),
    UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getElem_eq fun i hi => ?_)⟩
  · have h1 := ht i hi
    simp only [BitVec.getElem_or, Bool.or_eq_false_iff] at h1
    exact h1.1.trans (by simp)
  · have h1 := ht i hi
    simp only [BitVec.getElem_or, Bool.or_eq_false_iff] at h1
    exact h1.2.trans (by simp)

/-- `defaultCpiHandler` satisfies `MatcherPreservesModule` for every non-SPL, non-System program. -/
theorem matcherPreservesModule_default {modId : Pubkey}
    (hSpl : modId ≠ splTokenProgId) (hSys : modId ≠ systemProgId) :
    MatcherPreservesModule modId defaultCpiHandler := by
  intro mem inv ⟨h0, h1, h2, h3⟩ _ _ _
  have hNSys : ((modId.w0 ||| modId.w1 ||| modId.w2 ||| modId.w3) == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro hOr
    obtain ⟨h012, hw3⟩ := u64_or_zero hOr
    obtain ⟨h01, hw2⟩ := u64_or_zero h012
    obtain ⟨hw0, hw1⟩ := u64_or_zero h01
    exact hSys (pubkey_eq_of_words hw0 hw1 hw2 hw3)
  have hNSpl : (modId.w0 == CPI.TOKEN_PROG_W0 && modId.w1 == CPI.TOKEN_PROG_W1 &&
      modId.w2 == CPI.TOKEN_PROG_W2 && modId.w3 == CPI.TOKEN_PROG_W3) = false := by
    rw [Bool.eq_false_iff]
    intro hB
    simp only [Bool.and_eq_true, beq_iff_eq] at hB
    exact hSpl (pubkey_eq_of_words hB.1.1.1 hB.1.1.2 hB.1.2 hB.2)
  unfold defaultCpiHandler
  dsimp only
  rw [h0, h1, h2, h3, ite_eq_right (Bool.eq_false_iff.mp hNSys),
    ite_eq_right (Bool.eq_false_iff.mp hNSpl)]
  exact (by decide : (1 : UInt64) ≠ 0)

/-- `AuthenticCpi w hCpi` satisfies `MatcherPreservesModule` for every non-Core, non-SPL, non-System
`modId`. -/
theorem matcherPreservesModule_of_authentic {w : TypedWorld} {modId : Pubkey} {hCpi : VerifyCpiHandler}
    (hAuth : AuthenticCpi w hCpi) (hCore : modId ≠ w.progId)
    (hSpl : modId ≠ splTokenProgId) (hSys : modId ≠ systemProgId) :
    MatcherPreservesModule modId hCpi := by
  intro mem inv hP hM hL hOp
  rw [hAuth]
  have hNot : ¬ isProgInv w.progId mem inv := fun hW =>
    hCore (pubkey_eq_of_words (hP.1.symm.trans hW.1) (hP.2.1.symm.trans hW.2.1)
      (hP.2.2.1.symm.trans hW.2.2.1) (hP.2.2.2.symm.trans hW.2.2.2))
  unfold calleeLinkedProgramCpiHandler
  rw [calleeLinkedCpiHandler_fallback w.progId (calleeEntryOfProgram Core.dispatch)
    defaultCpiHandler mem inv hNot]
  exact matcherPreservesModule_default hSpl hSys mem inv hP hM hL hOp

private theorem peekPoolKind_state {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    {s s' : SvmState} {k : UInt8} (hv : ValidSerializedInput s input specs ixLen)
    (h : InsuranceModule.peekPoolKind input s = .ok k s') : s' = s := by
  unfold InsuranceModule.peekPoolKind at h
  obtain ⟨_, _, hP, h⟩ := (bind_ok_iff ..).mp h
  cases hv.parseIxOnly_valid.symm.trans hP
  dsimp only at h
  obtain ⟨_, _, hDL, h⟩ := (bind_ok_iff ..).mp h
  cases hDL
  split at h
  · cases h
    rfl
  · cases h
    rfl

/-- Any callee-linked `InsuranceModule.dispatch` handler satisfies `MatcherPreservesModule`:
opcode `2` routes to `handleWithdraw`, which requires `≥ 10` accounts (`≤ 3` fails immediately). -/
theorem matcherPreservesModule_linked_insuranceModule {modId : Pubkey} {hRest : VerifyCpiHandler} :
    MatcherPreservesModule modId (calleeLinkedProgramCpiHandler modId InsuranceModule.dispatch hRest) := by
  intro mem inv hP hM hL hOp hZero
  cases hRes : calleeLinkedProgramCpiHandler modId InsuranceModule.dispatch hRest mem inv with
  | mk rc prop =>
    rw [hRes] at hZero
    dsimp only at hZero
    subst hZero
    obtain ⟨cs, cs', hMarsh, hEnt, -⟩ := calleeLinkedCpiHandler_callee_ok modId
      (calleeEntryOfProgram InsuranceModule.dispatch) hRest mem prop inv hP hRes
    have hDisp : InsuranceModule.dispatch ACC_MEM_LO cs = .ok () cs' := by
      unfold calleeEntryOfProgram at hEnt
      cases hD : InsuranceModule.dispatch ACC_MEM_LO cs with
      | ok u st =>
        cases u
        rw [hD] at hEnt
        cases hEnt
        rfl
      | err _ _ =>
        rw [hD] at hEnt
        cases hEnt
    unfold marshalCpiCalleeState at hMarsh
    have hv := marshalCpiCalleeState_valid_input hMarsh
    obtain ⟨hB, -, -, -, -, -⟩ := marshalCpiCalleeStateWith_elim hMarsh
    cases hRI : resolveCpiInfos mem inv with
    | none => simp [CpiCalleeMarshalBounds, hRI] at hB
    | some resolved =>
      have hSpecLen : (cpiCalleeAccSpecs mem inv).length = inv.metasLen.toNat :=
        (cpiCalleeAccSpecs_length hRI).trans (resolveCpiInfos_length hRI)
      have hByte0 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 0) = 2 := by
        have hb := marshalCpiCalleeState_ix_byte hMarsh (off := 0) (by omega)
        have h0 : (UInt64.ofNat 0 : UInt64) = 0 := rfl
        rw [h0, UInt64.add_zero, UInt64.add_zero] at hb
        simpa only [UInt64.add_zero] using hb.trans hOp
      unfold InsuranceModule.dispatch at hDisp
      obtain ⟨_, _, hP1, hDisp⟩ := (bind_ok_iff ..).mp hDisp
      cases hv.parseIxOnly_valid.symm.trans hP1
      obtain ⟨-, hDisp⟩ := SvmPeel.bind_require_ok hDisp
      obtain ⟨_, _, hLd, hDisp⟩ := (bind_ok_iff ..).mp hDisp
      cases hLd
      dsimp only at hDisp
      have hRd2 : cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 0) = 2 := hByte0
      rw [hRd2] at hDisp
      unfold InsuranceModule.handleWithdraw at hDisp
      obtain ⟨k, sPk, hPk, hDisp⟩ := (bind_ok_iff ..).mp hDisp
      cases peekPoolKind_state hv hPk
      unfold InsuranceModule.handleWithdrawK at hDisp
      obtain ⟨_, _, hP3, hDisp⟩ := (bind_ok_iff ..).mp hDisp
      cases hv.parseIxOnly_valid.symm.trans hP3
      obtain ⟨hReq, -⟩ := SvmPeel.bind_require_ok hDisp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq
      have hGe : 10 ≤ (UInt64.ofNat (cpiCalleeAccSpecs mem inv).length).toNat :=
        UInt64.le_iff_toNat_le.mp hReq.1
      have hMod : (UInt64.ofNat (cpiCalleeAccSpecs mem inv).length).toNat = inv.metasLen.toNat := by
        rw [hSpecLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega

/-- Under `MatcherPreservesModule modId hCpi`, a succeeding `callExternalSigned` matcher CPI
cannot target `modId`. -/
theorem matcherCall_ne_module {c metas signers ix progId k} {b : TxSlotBundle c metas signers ix progId k}
    {hCpi : VerifyCpiHandler} {modId : Pubkey} {req len n : UInt64} {a1 a2 : AccountView}
    {s s' : SvmState} (i4 i5 i1 i2 : Fin k)
    (hn : n = 1 ∨ n = 3 ∧ (b.nonDup i1 = true ∧ a1 = b.slotPtr i1.val) ∧ b.nonDup i2 = true ∧ a2 = b.slotPtr i2.val)
    (hNd4 : b.nonDup i4 = true) (hNd5 : b.nonDup i5 = true)
    (hMod : MatcherPreservesModule modId hCpi)
    (hHdl : s.cpiHandler = hCpi) (hSpLo : 257 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hReqLo : s.stackSp.toNat ≤ req.toNat) (hReq : s.mem req = 2) (hLen : 1 ≤ len.toNat)
    (hPre : MemStackOr b.sPre s (b.inDirtySlots []))
    (h : callExternalSigned (b.slotPtr i4.val) ⟨req, len⟩ n (b.slotPtr i5.val) 1 a1 0 a2 0 s = .ok () s') :
    b.key i4 ≠ modId := by
  intro hEq
  have hData : MemStackOr b.sPre s (TxCommitFrame.dirtyData b []) := hPre.weaken fun _ ⟨_, hj, _⟩ => nomatch hj
  have hHdr {j : Fin k} (hnd : b.nonDup j = true) := b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) hData hnd
  have hAH (j : Fin k) (hnd : b.nonDup j = true) : AccountHeader (b.slotPtr j.val) := by
    have := b.slot_info hnd
    exact ⟨this.1, by omega⟩
  let entries := typedEntries n (b.slotPtr i5.val) a1 a2 1 0 0
  have hHdrs : ∀ e ∈ entries, AccountHeader e.1 := by
    intro e he
    rcases hn with rfl | ⟨rfl, ⟨nd1, rfl⟩, nd2, rfl⟩
    · have h1 : entries = [(b.slotPtr i5.val, 1, 0)] := rfl
      rw [h1, List.mem_singleton] at he
      rw [he]
      exact hAH i5 hNd5
    · have h3 : entries = [(b.slotPtr i5.val, 1, 0), (b.slotPtr i1.val, 0, 0), (b.slotPtr i2.val, 0, 0)] := rfl
      rw [h3] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hAH i5 hNd5
      · exact hAH i1 nd1
      · exact hAH i2 nd2
  obtain ⟨u, success, _, wire, _⟩ := typedExternal_spec ⟨by omega, hSpHi⟩ hHdrs h
  let inv := (⟨s.stackSp - 256, s.stackSp - 256 + 88, n, 0, 0⟩ : CpiCallArgs).inv u
  have h4 := b.slot_info hNd4
  have hPK : readPubkey u inv.progKeyPtr = modId :=
    (wire.programKey ⟨h4.1, by omega⟩ hSpHi).trans (((b.slot_hdr_info_of_unchanged hNd4 (hHdr hNd4)).1).trans hEq)
  have hProg : isProgInv modId u.mem inv :=
    ⟨congrArg Pubkey.w0 hPK, congrArg Pubkey.w1 hPK, congrArg Pubkey.w2 hPK, congrArg Pubkey.w3 hPK⟩
  have hMLen : inv.metasLen.toNat ≤ 3 := by
    have hL := (decodeCpiMetas_length u.mem inv.metasPtr inv.metasLen.toNat).symm.trans
      (congrArg List.length wire.metas)
    have hEL : (expectedCpiMetasList (typedEntries n (b.slotPtr i5.val) a1 a2 1 0 0)).length ≤ 3 := by
      rcases hn with rfl | ⟨rfl, -⟩
      · exact Nat.le_trans (Nat.le_of_eq (show (expectedCpiMetasList _).length = 1 from rfl)) (by decide)
      · exact Nat.le_of_eq (show (expectedCpiMetasList _).length = 3 from rfl)
    omega
  have hDLen : 1 ≤ inv.dataLen.toNat := by
    rw [wire.dataLen]
    exact hLen
  have hByte : u.mem inv.dataPtr = 2 := wire.dataPtr ▸ (wire.above req hReqLo).trans hReq
  have hNe := hMod u.mem inv hProg hMLen hDLen hByte
  rw [← hHdl, success] at hNe
  exact hNe rfl

#print axioms matcherPreservesModule_default
#print axioms matcherPreservesModule_of_authentic
#print axioms matcherPreservesModule_linked_insuranceModule
#print axioms matcherCall_ne_module

end Percolator.Verify.TypedCoreMatcherHelpers
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreMatcherHelpers."
