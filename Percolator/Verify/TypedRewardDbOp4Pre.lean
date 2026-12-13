import Percolator.Verify.TypedRewardDbSlotHelpers
import Percolator.Verify.TypedRewardDbOp4Close

/-!
Prefix inversion for `op4` (`handleClaimQuote`): extracts slots `0..8`, peels the payout
`mulDiv64` branch, and yields the `closeThen ... (payEnd ...)` continuation.
-/
namespace Percolator.Verify.TypedRewardDbOp4Pre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbEntry
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbOp4Tail

/-- Extracted slot bindings and post-`mulDiv64` state entering `closeThen ... (payEnd ...)`. -/
theorem disj_nd {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {i j : Nat}
    (hb : t.Bound L c) (hi : i < t.metas.length) (hj : j < t.metas.length) (hne : i ≠ j)
    (ni : ((txAccSpecs c t.metas t.signers)[i]'(txAccSpecs_length c t.metas t.signers ▸ hi)).isDup =
      false)
    (nj : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false) :
    (V t c i).toNat + 88 + (dbData c (t.metas[i]'hi).key).size + 10240 ≤ (V t c j).toNat ∨
    (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size + 10240 ≤ (V t c i).toNat :=
  serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId hb.bounds hi hj hne ni nj

structure Op4Pre (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn)
    (e r : Pubkey) (u z0 : SvmState) (pay : UInt64) : Prop where
  hl : 9 ≤ t.metas.length
  k0 : (t.metas[0]'(by omega)).key = L.cfgKey
  k1 : (t.metas[1]'(by omega)).key = e
  k2 : (t.metas[2]'(by omega)).key = r
  k5 : (t.metas[5]'(by omega)).key = L.quoteVaultKey
  k8 : (t.metas[8]'(by omega)).key = splTokenProgId
  k5ne6 : L.quoteVaultKey ≠ (t.metas[6]'(by omega)).key
  nd : ∀ j : Nat, (hj : j < 9) →
    ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ by omega)).isDup =
      false
  w0 : metaIsWritable t.metas L.cfgKey = true
  w1 : metaIsWritable t.metas e = true
  w2 : metaIsWritable t.metas r = true
  sz0 : (dbData c L.cfgKey).size = 400
  sz1 : (dbData c e).size = 112
  sz2 : (dbData c r).size = 120
  payEq : pay.toNat = (E c e).payout (amt c r)
  z0Room : StackRoom z0 449
  z0Hand : z0.cpiHandler = defaultCpiHandler
  z0Priv : z0.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges
  z0Mem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → z0.mem x = (t.serialize L c).mem x
  tail : closeThen (V t c 0) (V t c 1) (V t c 2) (V t c 3) (dbWord c e EpochOff.totalBids)
    (dbWord c r BidOff.amount) pay
    (payEnd (V t c 0) (V t c 1) (V t c 4) (V t c 5) (V t c 6) (V t c 7) (V t c 8)
      (dbWord c e EpochOff.epochId) (dbWord c r BidOff.amount) pay) z0 = .ok () u

theorem op4_pre {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u : SvmState} {b f : Rows} {p q : List Pubkey}
    (h : Run a L c d t 4) (sp : Split L e r b f p q) (ep : AtKey t 1 e) (rc : AtKey t 2 r)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) :
    ∃ z0 pay, Op4Pre L c t e r u z0 pay := by
  have ⟨inv, _, ho, hb, _⟩ := h
  obtain ⟨j⟩ := entry hb ho ok
  have hg := (compiled_claim_iff j).mp ok
  unfold handleClaimQuote checkRewardCfg checkEpochAcc requireKeyEq at hg
  simp only [bind_assoc] at hg
  svm_symexec hg
  cases j.parse.symm.trans hparse
  have hl : 9 ≤ t.metas.length := slot_len_ge hb j.parse (by decide) hreq
  have j0 : 0 < t.metas.length := by omega
  have j1 : 1 < t.metas.length := by omega
  have j2 : 2 < t.metas.length := by omega
  have j3 : 3 < t.metas.length := by omega
  have j4 : 4 < t.metas.length := by omega
  have j5 : 5 < t.metas.length := by omega
  have j6 : 6 < t.metas.length := by omega
  have j7 : 7 < t.metas.length := by omega
  have j8 : 8 < t.metas.length := by omega
  cases (slot_nextCursor hb j0).symm.trans hcursor
  cases (slot_nextCursor hb j1).symm.trans hcursor_1
  cases (slot_nextCursor hb j2).symm.trans hcursor_2
  cases (slot_nextCursor hb j3).symm.trans hcursor_3
  cases (slot_nextCursor hb j4).symm.trans hcursor_4
  cases (slot_nextCursor hb j5).symm.trans hcursor_5
  cases (slot_nextCursor hb j6).symm.trans hcursor_6
  cases (slot_nextCursor hb j7).symm.trans hcursor_7
  have nd0 := slot_nonDup hb j0 hrequireNonDup
  have nd1 := slot_nonDup hb j1 hrequireNonDup_1
  have nd2 := slot_nonDup hb j2 hrequireNonDup_2
  have nd3 := slot_nonDup hb j3 hrequireNonDup_3
  have nd4 := slot_nonDup hb j4 hrequireNonDup_4
  have nd5 := slot_nonDup hb j5 hrequireNonDup_5
  have nd6 := slot_nonDup hb j6 hrequireNonDup_6
  have nd7 := slot_nonDup hb j7 hrequireNonDup_7
  have nd8 := slot_nonDup hb j8 hrequireNonDup_8
  have hnd : ∀ idx : Nat, (hi : idx < 9) →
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
    | 6 => exact nd6
    | 7 => exact nd7
    | 8 => exact nd8
  obtain ⟨m0, hm0, hk0⟩ := Option.map_eq_some_iff.mp hb.cfg
  obtain ⟨_, eq0⟩ := List.getElem?_eq_some_iff.mp hm0
  have k0 : (t.metas[0]'j0).key = L.cfgKey := eq0 ▸ hk0
  obtain ⟨m1, hm1, hk1⟩ := Option.map_eq_some_iff.mp ep
  obtain ⟨_, eq1⟩ := List.getElem?_eq_some_iff.mp hm1
  have k1 : (t.metas[1]'j1).key = e := eq1 ▸ hk1
  obtain ⟨m2, hm2, hk2⟩ := Option.map_eq_some_iff.mp rc
  obtain ⟨_, eq2⟩ := List.getElem?_eq_some_iff.mp hm2
  have k2 : (t.metas[2]'j2).key = r := eq2 ▸ hk2
  have w0 : metaIsWritable t.metas L.cfgKey = true := k0 ▸ slot_writable hb j0 nd0 hreq_2
  have w1 : metaIsWritable t.metas e = true := k1 ▸ slot_writable hb j1 nd1 hreq_3
  have w2 : metaIsWritable t.metas r = true := k2 ▸ slot_writable hb j2 nd2 hreq_4
  have sz0 : (dbData c L.cfgKey).size = 400 := k0 ▸ slot_size_eq hb j0 nd0 hreq_8
  have sz1 : (dbData c e).size = 112 := k1 ▸ slot_size_eq hb j1 nd1 hreq_11
  have sz2 : (dbData c r).size = 120 := k2 ▸ slot_size_eq hb j2 nd2 hreq_16
  have k5 : (t.metas[5]'j5).key = L.quoteVaultKey := by
    have h1 := slot_key hb j5 nd5
    have h2 := slot_readPubkey (off := RewOff.quoteVault) hb j0 nd0 (by
      rw [k0, sz0]
      decide) (by decide)
    rw [k0] at h2
    exact h1.symm.trans (hreq_22.trans (h2.trans inv.accounting.binding.quoteKey))
  have k5ne6 : L.quoteVaultKey ≠ (t.metas[6]'j6).key := by
    rw [← k5, ← slot_key hb j5 nd5, ← slot_key hb j6 nd6]
    exact hreq_24
  have k8 : (t.metas[8]'j8).key = splTokenProgId := by
    have h1 := slot_owner hb j5 nd5
    rw [k5] at h1
    have h2 := slot_key hb j8 nd8
    exact h2.symm.trans (hreq_26.symm.trans (h1.trans inv.accounting.binding.quoteOwner))
  have hEpId : (t.serialize L c).readU64 ((V t c 1).dataPtr + EpochOff.epochId) =
      dbWord c e EpochOff.epochId := k1 ▸ slot_readU64 (off := EpochOff.epochId) hb j1 nd1 (by
        rw [k1, sz1]
        decide)
  have hQPot : (t.serialize L c).readU64 ((V t c 1).dataPtr + EpochOff.quotePot) =
      dbWord c e EpochOff.quotePot := k1 ▸ slot_readU64 (off := EpochOff.quotePot) hb j1 nd1 (by
        rw [k1, sz1]
        decide)
  have hVirt : (t.serialize L c).readU64 ((V t c 1).dataPtr + EpochOff.virtBids) =
      dbWord c e EpochOff.virtBids := k1 ▸ slot_readU64 (off := EpochOff.virtBids) hb j1 nd1 (by
        rw [k1, sz1]
        decide)
  have hTot : (t.serialize L c).readU64 ((V t c 1).dataPtr + EpochOff.totalBids) =
      dbWord c e EpochOff.totalBids := k1 ▸ slot_readU64 (off := EpochOff.totalBids) hb j1 nd1 (by
        rw [k1, sz1]
        decide)
  have hBid : (t.serialize L c).readU64 ((V t c 2).dataPtr + BidOff.amount) =
      dbWord c r BidOff.amount := k2 ▸ slot_readU64 (off := BidOff.amount) hb j2 nd2 (by
        rw [k2, sz2]
        decide)
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp0 : (t.serialize L c).stackSp = STACK_MEM_HI := rfl
  rcases (do_ite_ok_iff ..).mp hg with ⟨hPos, hg⟩ | ⟨hNotPos, hg⟩
  · svm_symexec hg 1
    obtain ⟨pay, z0, hMd, hg⟩ := SymExec.step_bind hg
    have hDenNat : ((t.serialize L c).readU64 ((V t c 1).dataPtr + EpochOff.totalBids) +
        (t.serialize L c).readU64 ((V t c 1).dataPtr + EpochOff.virtBids)).toNat =
        (E c e).totalBids + (E c e).virtBids := by
      have hnw : ((t.serialize L c).readU64 ((V t c 1).dataPtr + EpochOff.totalBids) +
          (t.serialize L c).readU64 ((V t c 1).dataPtr + EpochOff.virtBids)).toNat =
          ((t.serialize L c).readU64 ((V t c 1).dataPtr + EpochOff.totalBids)).toNat +
          ((t.serialize L c).readU64 ((V t c 1).dataPtr + EpochOff.virtBids)).toNat :=
        u64_add_toNat_noWrap hadd
      rw [hTot, hVirt] at hnw ⊢
      exact hnw
    obtain ⟨hDenPos, hPayNat, _, hMdMem⟩ := Math.mulDiv64_ok_spec _ _ _ pay (t.serialize L c) z0
      (by
        rw [hSp0, hHi]
        decide) hMd
    have hPayEq : pay.toNat = (E c e).payout (amt c r) := by
      unfold TypedRewardTraceInv.Epoch.payout batchPayoutNat
      rw [hDenNat] at hPayNat hDenPos
      rw [hQPot, hBid] at hPayNat
      rw [ite_eq_right (by omega)]
      exact hPayNat
    have hZ0 : z0.cpiHandler = defaultCpiHandler ∧
        z0.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges ∧
        StackRoom z0 449 ∧
        (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → z0.mem x = (t.serialize L c).mem x) := by
      rcases mulDiv64_state_eq _ _ _ pay (t.serialize L c) z0 hMd with rfl | hEqS
      · exact ⟨rfl, rfl, ⟨by
          rw [hSp0, hHi]
          decide, by
          rw [hSp0]
          exact Nat.le_refl _⟩, fun _ _ => rfl⟩
      · have hSub : ((t.serialize L c).stackSp - 8).toNat = (t.serialize L c).stackSp.toNat - 8 := by
          have : (8 : UInt64).toNat = 8 := rfl
          rw [u64_sub_toNat_noWrap (by
            rw [hSp0, hHi]
            decide), this]
        have hZ0Sp : z0.stackSp = (t.serialize L c).stackSp - 8 := by
          rw [hEqS]
          rfl
        have hZ0H : z0.cpiHandler = defaultCpiHandler := by
          rw [hEqS]
          rfl
        have hZ0P : z0.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges := by
          rw [hEqS]
          rfl
        refine ⟨hZ0H, hZ0P, ⟨?_, ?_⟩, fun x hx =>
          hMdMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by
            rw [hSp0]
            omega)))⟩
        · rw [hZ0Sp, hSub, hSp0, hHi]
          decide
        · rw [hZ0Sp, hSub, hSp0]
          omega
    have hTail : closeThen (V t c 0) (V t c 1) (V t c 2) (V t c 3) (dbWord c e EpochOff.totalBids)
        (dbWord c r BidOff.amount) pay
        (payEnd (V t c 0) (V t c 1) (V t c 4) (V t c 5) (V t c 6) (V t c 7) (V t c 8)
          (dbWord c e EpochOff.epochId) (dbWord c r BidOff.amount) pay) z0 = .ok () u := by
      rw [← hEpId, ← hTot, ← hBid]
      unfold closeThen payEnd
      simpa only [bind_assoc] using hg
    exact ⟨z0, pay, hl, k0, k1, k2, k5, k8, k5ne6, hnd, w0, w1, w2, sz0, sz1, sz2, hPayEq,
      hZ0.2.2.1, hZ0.1, hZ0.2.1, hZ0.2.2.2, hTail⟩
  · have hRowMem : (e, p ++ r :: q) ∈ L.settledEpochs := by
      rw [sp]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    have hRowInv := (inv.accounting.epochs _ hRowMem).1
    have hMemAmt : amt c r ∈ (dbEpoch c e (p ++ r :: q)).unclaimed := by
      unfold dbEpoch
      dsimp only
      exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
    have hNotBoth : ¬ (0 < amt c r ∧ 0 < (dbEpoch c e (p ++ r :: q)).totalBids) := by
      rintro ⟨hB, hT⟩
      apply hNotPos
      apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mpr ?_),
        decide_eq_true (UInt64.lt_iff_toNat_lt.mpr ?_)⟩
      · rw [hBid]
        exact hB
      · rw [hTot]
        exact hT
    have hPay0 : (0 : UInt64).toNat = (E c e).payout (amt c r) :=
      (zeroPay hRowInv (amt c r) hMemAmt hNotBoth).symm
    have hTail : closeThen (V t c 0) (V t c 1) (V t c 2) (V t c 3) (dbWord c e EpochOff.totalBids)
        (dbWord c r BidOff.amount) 0
        (payEnd (V t c 0) (V t c 1) (V t c 4) (V t c 5) (V t c 6) (V t c 7) (V t c 8)
          (dbWord c e EpochOff.epochId) (dbWord c r BidOff.amount) 0) (t.serialize L c) = .ok () u := by
      rw [← hEpId, ← hTot, ← hBid]
      unfold closeThen payEnd
      simpa only [bind_assoc] using hg
    exact ⟨t.serialize L c, 0, hl, k0, k1, k2, k5, k8, k5ne6, hnd, w0, w1, w2, sz0, sz1, sz2,
      hPay0, ⟨by
        rw [hSp0, hHi]
        decide, by
        rw [hSp0]
        exact Nat.le_refl _⟩, rfl, rfl, fun _ _ => rfl, hTail⟩

end Percolator.Verify.TypedRewardDbOp4Pre

#print axioms Percolator.Verify.TypedRewardDbOp4Pre.op4_pre
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp4Pre."
