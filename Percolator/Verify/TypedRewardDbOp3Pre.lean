import Percolator.Verify.TypedRewardDbSlotHelpers
import Percolator.Verify.TypedRewardDbOp3Tail

/-!
Prefix inversion for `op3` (`handleSettleEpoch`): extracts slots `0..5` and peels `getSlot`
and the key checks, leaving the `totBids > 0` branch followed by `settleTail2`.
-/
namespace Percolator.Verify.TypedRewardDbOp3Pre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbEntry
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbSlotHelpers

/-- State and slot bindings immediately before the `totBids > 0` branch of `handleSettleEpoch`. -/
structure Op3Pre (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn)
    (e : Pubkey) (u z : SvmState) : Prop where
  hl : 6 ≤ t.metas.length
  k0 : (t.metas[0]'(by omega)).key = L.cfgKey
  k1 : (t.metas[1]'(by omega)).key = e
  k3 : (t.metas[3]'(by omega)).key = L.targetEscrowKey
  k5 : (t.metas[5]'(by omega)).key = dbPubkey c L.cfgKey RewOff.targetTokProg
  nd : ∀ j : Nat, (hj : j < 6) →
    ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ by omega)).isDup =
      false
  w0 : metaIsWritable t.metas L.cfgKey = true
  w1 : metaIsWritable t.metas e = true
  sz0 : (dbData c L.cfgKey).size = 400
  sz1 : (dbData c e).size = 112
  zRoom : StackRoom z 465
  zHand : z.cpiHandler = defaultCpiHandler
  zPriv : z.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges
  zMem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → z.mem x = (t.serialize L c).mem x
  mid : settleMid (UInt64.ofNat t.metas.length) (V t c 0) (V t c 1) (V t c 3) (V t c 4)
    (V t c 5) (V t c 2) z = .ok () u

theorem op3_pre {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 3) (ep : AtKey t 1 e)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) :
    ∃ z : SvmState, Op3Pre L c t e u z := by
  have ⟨inv, _, ho, hb, _⟩ := h
  obtain ⟨j⟩ := entry hb ho ok
  have hg := (compiled_settle_iff j).mp ok
  unfold handleSettleEpoch checkRewardCfg checkEpochAcc at hg
  simp only [bind_assoc] at hg
  svm_symexec hg
  cases j.parse.symm.trans hparse
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hm : j.n = UInt64.ofNat t.metas.length := by
    have h1 := (congrArg (fun x => x.1) (SvmStep.ok.inj (hv.parseIxOnly_valid.symm.trans j.parse)).1).symm
    rw [txAccSpecs_length] at h1
    exact h1
  have hl : 6 ≤ t.metas.length := slot_len_ge hb j.parse (by decide) hreq
  have j0 : 0 < t.metas.length := by omega
  have j1 : 1 < t.metas.length := by omega
  have j2 : 2 < t.metas.length := by omega
  have j3 : 3 < t.metas.length := by omega
  have j4 : 4 < t.metas.length := by omega
  have j5 : 5 < t.metas.length := by omega
  cases (slot_nextCursor hb j0).symm.trans hcursor
  cases (slot_nextCursor hb j1).symm.trans hcursor_1
  cases (slot_nextCursor hb j2).symm.trans hcursor_2
  cases (slot_nextCursor hb j3).symm.trans hcursor_3
  cases (slot_nextCursor hb j4).symm.trans hcursor_4
  have nd0 := slot_nonDup hb j0 hrequireNonDup
  have nd1 := slot_nonDup hb j1 hrequireNonDup_1
  have nd2 := slot_nonDup hb j2 hrequireNonDup_2
  have nd3 := slot_nonDup hb j3 hrequireNonDup_3
  have nd4 := slot_nonDup hb j4 hrequireNonDup_4
  have nd5 := slot_nonDup hb j5 hrequireNonDup_5
  have hnd : ∀ idx : Nat, (hi : idx < 6) →
      ((txAccSpecs c t.metas t.signers)[idx]'(txAccSpecs_length c t.metas t.signers ▸ by omega)).isDup
        = false := by
    intro idx hi
    match idx with
    | 0 => exact nd0
    | 1 => exact nd1
    | 2 => exact nd2
    | 3 => exact nd3
    | 4 => exact nd4
    | 5 => exact nd5
  obtain ⟨m0, hm0, hk0⟩ := Option.map_eq_some_iff.mp hb.cfg
  obtain ⟨_, eq0⟩ := List.getElem?_eq_some_iff.mp hm0
  have k0 : (t.metas[0]'j0).key = L.cfgKey := eq0 ▸ hk0
  obtain ⟨m1, hm1, hk1⟩ := Option.map_eq_some_iff.mp ep
  obtain ⟨_, eq1⟩ := List.getElem?_eq_some_iff.mp hm1
  have k1 : (t.metas[1]'j1).key = e := eq1 ▸ hk1
  have w0 : metaIsWritable t.metas L.cfgKey = true := k0 ▸ slot_writable hb j0 nd0 hreq_1
  have w1 : metaIsWritable t.metas e = true := k1 ▸ slot_writable hb j1 nd1 hreq_2
  have sz0 : (dbData c L.cfgKey).size = 400 := k0 ▸ slot_size_eq hb j0 nd0 hreq_4
  have sz1 : (dbData c e).size = 112 := k1 ▸ slot_size_eq hb j1 nd1 hreq_7
  obtain ⟨_, z, hClk, hg⟩ := SymExec.step_bind hg
  have room0 : StackRoom (t.serialize L c) 41 :=
    ⟨by
      change 41 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  obtain ⟨⟨hZHand, _, hZPriv⟩, hZStep, hZMem⟩ := getSlot_props room0 hClk
  have hZRoom : StackRoom z 465 := by
    have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
    have hSp0 : (t.serialize L c).stackSp = STACK_MEM_HI := rfl
    refine ⟨?_, ?_⟩
    · have := hZStep.1
      rw [hSp0, hHi] at this
      omega
    · have := hZStep.2
      rw [hSp0] at this
      exact this
  svm_symexec hg 2
  have hMid : settleMid (UInt64.ofNat t.metas.length) (V t c 0) (V t c 1) (V t c 3) (V t c 4)
      (V t c 5) (V t c 2) z = .ok () u := by
    rw [← hm]
    unfold settleMid
    simpa only [bind_assoc] using hg
  svm_symexec hg 6
  have k3 : (t.metas[3]'j3).key = L.targetEscrowKey := by
    have h1 := z_slot_key hb j3 nd3 hZMem
    have h2 := z_slot_pk (off := RewOff.targetEscrow) hb j0 nd0 (by
      rw [k0, sz0]
      decide) (by decide) hZMem
    rw [k0] at h2
    exact h1.symm.trans (hreq_14.trans (h2.trans inv.accounting.binding.targetKey))
  have k5 : (t.metas[5]'j5).key = dbPubkey c L.cfgKey RewOff.targetTokProg := by
    have h1 := z_slot_key hb j5 nd5 hZMem
    have h2 := z_slot_pk (off := RewOff.targetTokProg) hb j0 nd0 (by
      rw [k0, sz0]
      decide) (by decide) hZMem
    rw [k0] at h2
    exact h1.symm.trans (hreq_16.trans h2)
  exact ⟨z, hl, k0, k1, k3, k5, hnd, w0, w1, sz0, sz1, hZRoom, hZHand, hZPriv, hZMem, hMid⟩

end Percolator.Verify.TypedRewardDbOp3Pre

#print axioms Percolator.Verify.TypedRewardDbOp3Pre.op3_pre
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp3Pre."
