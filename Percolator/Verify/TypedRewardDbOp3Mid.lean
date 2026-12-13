import Percolator.Verify.TypedRewardDbOp3Sink

/-!
Branch dispatcher (`op3_mid`) for `op3` (`handleSettleEpoch`): combines the `totBids == 0`,
SPL-burn (`op3_burn_branch`), and wSOL-sink (`op3_sink_branch`) cases into `Op3Mid`.
-/
namespace Percolator.Verify.TypedRewardDbOp3Mid

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbOp3Pre
open Percolator.Verify.TypedRewardDbOp3Burn
open Percolator.Verify.TypedRewardDbOp3Sink

private theorem add_const {p c : UInt64} {n : Nat} (hc : c.toNat = n)
    (hnw : p.toNat + n < 2 ^ 64) : (p + c).toNat = p.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

theorem op3_mid {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 3) (ep : AtKey t 1 e)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) :
    ∃ z1 qp, Op3Mid L c t e u z1 qp := by
  have ⟨inv, _, _, hb, _⟩ := h
  obtain ⟨z, p⟩ := op3_pre h ep ok
  have hl := p.hl
  have j0 : 0 < t.metas.length := by omega
  have j1 : 1 < t.metas.length := by omega
  have j3 : 3 < t.metas.length := by omega
  have j5 : 5 < t.metas.length := by omega
  have nd0 := p.nd 0 (by decide)
  have nd1 := p.nd 1 (by decide)
  have nd3 := p.nd 3 (by decide)
  have nd5 := p.nd 5 (by decide)
  obtain ⟨hLo0, hHi0⟩ := slot_bounds hb j0 nd0
  obtain ⟨hLo1, hHi1⟩ := slot_bounds hb j1 nd1
  obtain ⟨hLo3, hHi3⟩ := slot_bounds hb j3 nd3
  have hD0 : ((V t c 0).dataPtr).toNat = (V t c 0).toNat + 88 := add_const rfl (by omega)
  have hD1 : ((V t c 1).dataPtr).toNat = (V t c 1).toNat + 88 := add_const rfl (by omega)
  have hD3 : ((V t c 3).dataPtr).toNat = (V t c 3).toNat + 88 := add_const rfl (by omega)
  have hQPot : z.readU64 ((V t c 1).dataPtr + EpochOff.quotePot) = dbWord c e EpochOff.quotePot := by
    have h1 := z_slot_u64 (off := EpochOff.quotePot) hb j1 nd1 (by
      rw [p.k1, p.sz1]
      decide) p.zMem
    rw [p.k1] at h1
    exact h1
  have hVirt : z.readU64 ((V t c 1).dataPtr + EpochOff.virtBids) = dbWord c e EpochOff.virtBids := by
    have h1 := z_slot_u64 (off := EpochOff.virtBids) hb j1 nd1 (by
      rw [p.k1, p.sz1]
      decide) p.zMem
    rw [p.k1] at h1
    exact h1
  have hTot : z.readU64 ((V t c 1).dataPtr + EpochOff.totalBids) = dbWord c e EpochOff.totalBids := by
    have h1 := z_slot_u64 (off := EpochOff.totalBids) hb j1 nd1 (by
      rw [p.k1, p.sz1]
      decide) p.zMem
    rw [p.k1] at h1
    exact h1
  have hEpId : z.readU64 ((V t c 1).dataPtr + EpochOff.epochId) = dbWord c e EpochOff.epochId := by
    have h1 := z_slot_u64 (off := EpochOff.epochId) hb j1 nd1 (by
      rw [p.k1, p.sz1]
      decide) p.zMem
    rw [p.k1] at h1
    exact h1
  have hmid := p.mid
  unfold settleMid at hmid
  svm_symexec hmid 12
  rcases (do_ite_ok_iff ..).mp hmid with ⟨hPos, hmid⟩ | ⟨hNotPos, hmid⟩
  · svm_symexec hmid 1
    obtain ⟨qp, z0, hMd, hmid⟩ := SymExec.step_bind hmid
    have hDenNat : (z.readU64 ((V t c 1).dataPtr + EpochOff.totalBids) +
        z.readU64 ((V t c 1).dataPtr + EpochOff.virtBids)).toNat =
        (E c e).totalBids + (E c e).virtBids := by
      have hnw : (z.readU64 ((V t c 1).dataPtr + EpochOff.totalBids) +
          z.readU64 ((V t c 1).dataPtr + EpochOff.virtBids)).toNat =
          (z.readU64 ((V t c 1).dataPtr + EpochOff.totalBids)).toNat +
          (z.readU64 ((V t c 1).dataPtr + EpochOff.virtBids)).toNat :=
        u64_add_toNat_noWrap hadd
      rw [hTot, hVirt] at hnw ⊢
      exact hnw
    have hSp8 : 8 ≤ z.stackSp.toNat := by
      have := p.zRoom.1
      omega
    obtain ⟨hDenPos, hQpNat, _, hMdMem⟩ := Math.mulDiv64_ok_spec _ _ _ qp z z0 hSp8 hMd
    have hQpEq : qp.toNat = epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids := by
      unfold epochQuotePaidNat batchPayoutNat
      rw [hDenNat] at hQpNat hDenPos
      rw [hQPot, hTot] at hQpNat
      rw [ite_eq_right (by omega)]
      exact hQpNat
    have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hZ0Meta : z0.cpiHandler = defaultCpiHandler ∧
        z0.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges ∧
        StackRoom z0 457 ∧
        (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → z0.mem x = (t.serialize L c).mem x) := by
      have hSpLo := p.zRoom.1
      have hSpHi := p.zRoom.2
      rcases mulDiv64_state_eq _ _ _ qp z z0 hMd with rfl | hEqS
      · exact ⟨p.zHand, p.zPriv, ⟨by omega, hSpHi⟩, p.zMem⟩
      · have hSub : (z.stackSp - 8).toNat = z.stackSp.toNat - 8 := by
          have : (8 : UInt64).toNat = 8 := rfl
          rw [u64_sub_toNat_noWrap (by omega), this]
        have hZ0Sp : z0.stackSp = z.stackSp - 8 := by
          rw [hEqS]
          rfl
        have hZ0H : z0.cpiHandler = z.cpiHandler := by
          rw [hEqS]
          rfl
        have hZ0P : z0.callerSlotPrivileges = z.callerSlotPrivileges := by
          rw [hEqS]
          rfl
        refine ⟨hZ0H.trans p.zHand, hZ0P.trans p.zPriv, ⟨?_, ?_⟩, fun x hx => ?_⟩
        · rw [hZ0Sp]
          omega
        · rw [hZ0Sp]
          omega
        · have h1 : z0.mem x = z.mem x := hMdMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))
          exact h1.trans (p.zMem x hx)
    obtain ⟨hZ0Hand, hZ0Priv, hZ0Room, hZ0Mem⟩ := hZ0Meta
    have hTpId : accKey z0 (V t c 5) = splTokenProgId ∨ accKey z0 (V t c 5) = splToken2022ProgId := by
      unfold accKey
      rw [z_slot_key hb j5 nd5 hZ0Mem, p.k5, ← inv.custody.targetProgram]
      exact inv.accounting.binding.targetOwner
    have hEscNoDel : z0.readU32 ((V t c 3).dataPtr + 72) = 0 := by
      have h72 : ((V t c 3).dataPtr + 72).toNat = (V t c 3).toNat + 88 + 72 := by
        rw [add_const (n := 72) rfl (by omega), hD3]
      have hSz3 : 108 < (dbData c L.targetEscrowKey).size := by
        have hI := inv.custody.targetInitialized
        unfold dbByte byteArrayRead at hI
        split at hI
        · rename_i hlt
          exact hlt
        · exact absurd hI (by decide)
      have h1 : z0.readU32 ((V t c 3).dataPtr + 72) =
          (t.serialize L c).readU32 ((V t c 3).dataPtr + 72) :=
        readU32_eq_of_mem_agree (by omega) fun x hx => hZ0Mem x (by
          unfold inSpanNat at hx
          omega)
      have h2 := slot_readU32 (off := 72) hb j3 nd3 (by
        rw [p.k3]
        have : (72 : UInt64).toNat = 72 := rfl
        omega)
      rw [p.k3] at h2
      exact (h1.trans h2).trans inv.custody.targetDelegate
    dsimp only at hmid
    rcases (do_ite_ok_iff ..).mp hmid with ⟨_, hmid⟩ | ⟨_, hmid⟩
    · obtain ⟨_, z1, hCpi, hTail⟩ := SymExec.step_bind hmid
      have hTail' : settleTail2 (V t c 0) (V t c 1) (dbWord c e EpochOff.epochId)
          (dbWord c e EpochOff.quotePot) (dbWord c e EpochOff.totalBids)
          (dbWord c e EpochOff.virtBids) qp z1 = .ok () u := by
        rw [← hEpId, ← hQPot, ← hTot, ← hVirt]
        exact hTail
      have hRoomB : StackRoom z0 353 := ⟨by
        have := hZ0Room.1
        omega, hZ0Room.2⟩
      exact ⟨z1, qp, op3_burn_branch inv hb p hQpEq hRoomB hZ0Hand hZ0Mem hTpId hEscNoDel hCpi
        hTail'⟩
    · obtain ⟨_, s1, h1, hmid⟩ := SymExec.step_bind hmid
      obtain ⟨bSink, s2, h2, hmid⟩ := SymExec.step_bind hmid
      obtain ⟨_, s3, h3, hmid⟩ := SymExec.step_bind hmid
      obtain ⟨eqS, s4, h4, hmid⟩ := SymExec.step_bind hmid
      obtain ⟨_, s5, h5, hmid⟩ := SymExec.step_bind hmid
      obtain ⟨eqE, s6, h6, hmid⟩ := SymExec.step_bind hmid
      obtain ⟨_, s7, h7, hmid⟩ := SymExec.step_bind hmid
      obtain ⟨tDec, s8, h8, hmid⟩ := SymExec.step_bind hmid
      obtain ⟨_, z1, h9, hTail⟩ := SymExec.step_bind hmid
      have hCpi : (do
          SolanaM.require (UInt64.ofNat t.metas.length >= 7) Err.notEnoughAccountKeys
          let burnSinkTok ← AccountView.nextCursor (V t c 5)
          RewardModule.requireNonDup burnSinkTok
          SolanaM.require
            (← pubkeyEq (AccountView.keyPtr burnSinkTok) ((V t c 0).dataPtr + RewOff.burnSinkTok))
            RErr.sinkMismatch
          SolanaM.require
            (!(← pubkeyEq (AccountView.keyPtr (V t c 3)) (AccountView.keyPtr burnSinkTok)))
            PErr.aliasedAccounts
          let tDec ← loadU8 (V t c 0).dataPtr RewOff.targetDecimals
          CPI.tokenTransferCheckedSigned (V t c 5) (V t c 3) (V t c 4) burnSinkTok (V t c 2)
            (dbWord c e EpochOff.totalBids) tDec TAG_REW_AUTH (V t c 0).keyPtr
            (z.mem ((V t c 0).dataPtr + RewOff.pdaBump))) z0 = .ok () z1 := by
        rw [← hTot]
        exact (bind_ok_iff ..).mpr ⟨_, s1, h1, (bind_ok_iff ..).mpr ⟨bSink, s2, h2,
          (bind_ok_iff ..).mpr ⟨_, s3, h3, (bind_ok_iff ..).mpr ⟨eqS, s4, h4,
            (bind_ok_iff ..).mpr ⟨_, s5, h5, (bind_ok_iff ..).mpr ⟨eqE, s6, h6,
              (bind_ok_iff ..).mpr ⟨_, s7, h7, (bind_ok_iff ..).mpr ⟨tDec, s8, h8, h9⟩⟩⟩⟩⟩⟩⟩⟩
      have hTail' : settleTail2 (V t c 0) (V t c 1) (dbWord c e EpochOff.epochId)
          (dbWord c e EpochOff.quotePot) (dbWord c e EpochOff.totalBids)
          (dbWord c e EpochOff.virtBids) qp z1 = .ok () u := by
        rw [← hEpId, ← hQPot, ← hTot, ← hVirt]
        unfold settleTail2
        simpa only [bind_assoc] using hTail
      exact ⟨z1, qp, op3_sink_branch inv hb p hQpEq hZ0Room hZ0Hand hZ0Priv hZ0Mem hTpId hEscNoDel
        hCpi hTail'⟩
  · have hZ0 : z.readU64 ((V t c 1).dataPtr + EpochOff.totalBids) = 0 := by
      have hle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hNotPos)
      exact UInt64.toNat_inj.mp (Nat.le_antisymm hle (Nat.zero_le _))
    have hTot0 : (E c e).totalBids = 0 := by
      change (dbWord c e EpochOff.totalBids).toNat = 0
      rw [← hTot, hZ0]
      rfl
    have hQp0 : (0 : UInt64).toNat = epochQuotePaidNat (E c e).quotePot (E c e).totalBids
        (E c e).virtBids := by
      unfold epochQuotePaidNat batchPayoutNat
      rw [hTot0]
      split
      · rfl
      · simp
    have hZLo := p.zRoom.1
    refine ⟨z, 0, hl, p.k0, p.k1, nd0, nd1, p.w0, p.w1, p.sz0, p.sz1, hQp0, by omega, p.zRoom.2,
      fun x hx => p.zMem x (Classical.byContradiction fun hlt => hx (Or.inl (by omega))), ?_,
      Or.inl (fun x hx => p.zMem x (Classical.byContradiction fun hlt => hx (Or.inl (by omega)))), ?_⟩
    · intro x hx
      have h400 : (400 : UInt64).toNat = 400 := rfl
      have h112 : (112 : UInt64).toNat = 112 := rfl
      rcases hx with hC | hE
      · unfold inSpan at hC
        exact p.zMem x (by omega)
      · unfold inSpan at hE
        exact p.zMem x (by omega)
    · rw [← hEpId, ← hQPot, ← hTot, ← hVirt]
      exact hmid

end Percolator.Verify.TypedRewardDbOp3Mid

#print axioms Percolator.Verify.TypedRewardDbOp3Mid.op3_mid
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp3Mid."
