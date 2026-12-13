import Percolator.Verify.TypedRewardDbFrame

/-!
Entry dispatch recovery, non-duplicate account-memory bounds, and `op0` (re-init) impossibility.
-/
namespace Percolator.Verify.TypedRewardDbEntry

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardDbFrame

theorem entry {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {u : SvmState} {op : UInt8}
    (hb : t.Bound L c) (ho : byteArrayRead t.ix 0 = op)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) :
    Nonempty (DispatchAt ACC_MEM_LO (t.serialize L c) (V t c 0) op) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hp := hv.parseIxOnly_valid
  have len : 1 ≤ UInt64.ofNat t.ix.size := by
    unfold RewardModule.dispatch at ok
    svm_symexec ok 2
    cases hp.symm.trans hparse
    exact hreq
  refine ⟨⟨_, _, _, hp, decide_eq_true len, ?_⟩⟩
  have fit : 0 < t.ix.size := by
    cases sz : t.ix.size with
    | zero =>
      rw [sz] at len
      exact False.elim ((by decide : ¬ 1 ≤ UInt64.ofNat 0) len)
    | succ => omega
  have rd := ChainLiveness.serializeTx_ix_readU8 c t.metas t.signers t.ix L.progId
    hb.bounds 0 fit
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, ho] at rd
  simpa only [RewardDbTxn.serialize, serializeTxWithCpi_default] using rd

theorem marker {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat}
    (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : RewardModule.requireNonDup (V t c j) (t.serialize L c) = .ok () (t.serialize L c)) :
    WireAuto.CpiBufAuto.inAccMem (V t c j) 88 := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have m : (t.serialize L c).mem (V t c j) = ABI.nonDupMarker :=
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp nd).1
  have hn := nonDup_of_marker_on_validInput hv (k := j)
    (txAccSpecs_length c t.metas t.signers ▸ hj) m
  obtain ⟨lo, hi, _⟩ := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj hn
  unfold WireAuto.CpiBufAuto.inAccMem V
  exact ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) lo, by omega⟩

theorem op0 {a : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn}
    (h : Run a L c d t 0) : False := by
  obtain ⟨hi, _, ho, hb, _, u, ok, _⟩ := h
  obtain ⟨j⟩ := entry hb ho ok
  have g := (compiled_init_iff j).mp ok
  unfold handleInitReward at g
  svm_symexec g 31
  cases j.parse.symm.trans hparse
  clear g
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  obtain ⟨m, hk, hm⟩ := Option.map_eq_some_iff.mp hb.cfg
  obtain ⟨hj, eq⟩ := List.getElem?_eq_some_iff.mp hk
  have nd := nonDup_of_marker_on_validInput hv (k := 0)
    (txAccSpecs_length c t.metas t.signers ▸ hj)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp hrequireNonDup).1
  have len := ChainLiveness.serializeTx_slot_accDataLen c t.metas t.signers t.ix L.progId
    hb.bounds hj nd
  have sz : 4 ≤ (c.acctOrEmpty t.metas[0].key).data.size := by
    have hn : UInt64.ofNat (c.acctOrEmpty t.metas[0].key).data.size = RewOff.size :=
      len.symm.trans hreq_4
    have mm := congrArg UInt64.toNat hn
    rw [UInt64.toNat_ofNat'] at mm
    have h4 : 4 ≤ (c.acctOrEmpty t.metas[0].key).data.size % 2 ^ 64 := by
      rw [mm]
      decide
    exact Nat.le_trans h4 (Nat.mod_le _ _)
  have rd := serializeTx_slot_readU32 c t.metas t.signers t.ix L.progId hb.bounds hj nd 0 sz
  rw [eq, hm] at rd
  have mg : byteArrayReadU32 (dbData c L.cfgKey) 0 = MAGIC_REWARD := by
    have h := hi.epochs.cfgMagic
    change (byteArrayReadU64 _ 0).toUInt32 = _ at h
    unfold byteArrayReadU64 at h
    have shift (v : UInt64) : (v <<< 32).toUInt32 = 0 := by
      apply UInt32.toBitVec_inj.mp
      simp [UInt64.toBitVec_toUInt32]
    rwa [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64, shift, UInt32.or_zero] at h
  have bad : (0 : UInt32) = MAGIC_REWARD := hreq_5.symm.trans (rd.trans mg)
  exact (by decide : (0 : UInt32) ≠ MAGIC_REWARD) bad

end Percolator.Verify.TypedRewardDbEntry

#print axioms Percolator.Verify.TypedRewardDbEntry.entry
#print axioms Percolator.Verify.TypedRewardDbEntry.marker
#print axioms Percolator.Verify.TypedRewardDbEntry.op0
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbEntry."
