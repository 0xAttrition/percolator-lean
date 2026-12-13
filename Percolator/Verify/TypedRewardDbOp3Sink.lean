import Percolator.Verify.TypedRewardDbOp3Burn

/-!
wSOL dead-sink transfer branch (`burnMode ≠ 0`, `totBids > 0`) for `op3` (`handleSettleEpoch`).
-/
namespace Percolator.Verify.TypedRewardDbOp3Sink

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbOp3Tail
open Percolator.Verify.TypedRewardDbOp3Pre
open Percolator.Verify.TypedRewardDbOp3Burn

private theorem add_const {p c : UInt64} {n : Nat} (hc : c.toNat = n)
    (hnw : p.toNat + n < 2 ^ 64) : (p + c).toNat = p.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

/-- wSOL dead-sink transfer branch (`burnMode ≠ 0`, `totBids > 0`) of `settleMid`. -/
theorem op3_sink_branch {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {t : RewardDbTxn} {u z z0 z1 : SvmState} {qp : UInt64} {bump : UInt8}
    (inv : CompleteRewardDbInv a L c) (hb : t.Bound L c) (p : Op3Pre L c t e u z)
    (hQpEq : qp.toNat = epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids)
    (hZ0Room : StackRoom z0 457) (hZ0Hand : z0.cpiHandler = defaultCpiHandler)
    (hZ0Priv : z0.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges)
    (hZ0Mem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → z0.mem x = (t.serialize L c).mem x)
    (hTpId : accKey z0 (V t c 5) = splTokenProgId ∨ accKey z0 (V t c 5) = splToken2022ProgId)
    (hEscNoDel : z0.readU32 ((V t c 3).dataPtr + 72) = 0)
    (hCpi : (do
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
        (dbWord c e EpochOff.totalBids) tDec TAG_REW_AUTH (V t c 0).keyPtr bump) z0 = .ok () z1)
    (hTail : settleTail2 (V t c 0) (V t c 1) (dbWord c e EpochOff.epochId)
      (dbWord c e EpochOff.quotePot) (dbWord c e EpochOff.totalBids)
      (dbWord c e EpochOff.virtBids) qp z1 = .ok () u) :
    Op3Mid L c t e u z1 qp := by
  have hl := p.hl
  have j0 : 0 < t.metas.length := by omega
  have j1 : 1 < t.metas.length := by omega
  have j2 : 2 < t.metas.length := by omega
  have j3 : 3 < t.metas.length := by omega
  have j4 : 4 < t.metas.length := by omega
  have j5 : 5 < t.metas.length := by omega
  have nd0 := p.nd 0 (by decide)
  have nd1 := p.nd 1 (by decide)
  have nd2 := p.nd 2 (by decide)
  have nd3 := p.nd 3 (by decide)
  have nd4 := p.nd 4 (by decide)
  have nd5 := p.nd 5 (by decide)
  obtain ⟨hLo0, hHi0⟩ := slot_bounds hb j0 nd0
  obtain ⟨hLo1, hHi1⟩ := slot_bounds hb j1 nd1
  obtain ⟨hLo2, hHi2⟩ := slot_bounds hb j2 nd2
  obtain ⟨hLo3, hHi3⟩ := slot_bounds hb j3 nd3
  obtain ⟨hLo4, hHi4⟩ := slot_bounds hb j4 nd4
  obtain ⟨hLo5, hHi5⟩ := slot_bounds hb j5 nd5
  have hD0 : ((V t c 0).dataPtr).toNat = (V t c 0).toNat + 88 := add_const rfl (by omega)
  have hD1 : ((V t c 1).dataPtr).toNat = (V t c 1).toNat + 88 := add_const rfl (by omega)
  have hD3 : ((V t c 3).dataPtr).toNat = (V t c 3).toNat + 88 := add_const rfl (by omega)
  svm_symexec hCpi 8
  have hl7 : 7 ≤ t.metas.length := by
    have hle := UInt64.le_iff_toNat_le.mp hreq
    have h7 : (7 : UInt64).toNat = 7 := rfl
    have hlt : t.metas.length < 2 ^ 64 := by
      have := hb.bounds.1
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt, h7] at hle
    exact hle
  have j6 : 6 < t.metas.length := by omega
  have hNx5 : AccountView.nextCursor (V t c 5) z0 = .ok (V t c 6) z0 := by
    have h1 := slot_nextCursor hb j5
    have h80 : (V t c 5 + ABI.accDataLenOffset).toNat = (V t c 5).toNat + 80 :=
      add_const (n := 80) rfl (by omega)
    have hEq : z0.readU64 (V t c 5 + ABI.accDataLenOffset) =
        (t.serialize L c).readU64 (V t c 5 + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by omega) fun x hx => hZ0Mem x (by
        unfold inSpanNat at hx
        omega)
    have hEq1 : z0.mem (V t c 5) = (t.serialize L c).mem (V t c 5) := hZ0Mem _ hLo5
    unfold AccountView.nextCursor rawLoadU8 rawLoadU64 SvmState.readU8 at h1 ⊢
    dsimp only [bind, SolanaM.bind, pure, SolanaM.pure] at h1 ⊢
    rw [hEq1]
    by_cases hnd5b : ((t.serialize L c).mem (V t c 5) == ABI.nonDupMarker) = true
    · rw [ite_eq_left hnd5b] at h1 ⊢
      dsimp only [SolanaM.bind, SolanaM.pure] at h1 ⊢
      rw [hEq]
      exact congrArg (fun r => SvmStep.ok r z0) (SvmStep.ok.inj h1).1
    · rw [ite_eq_right hnd5b] at h1 ⊢
      exact congrArg (fun r => SvmStep.ok r z0) (SvmStep.ok.inj h1).1
  cases hNx5.symm.trans hcursor
  have nd6 : ((txAccSpecs c t.metas t.signers)[6]'(txAccSpecs_length c t.metas t.signers ▸ j6)).isDup
      = false := by
    have hm := ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp
      hrequireNonDup).1
    have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix
      L.progId defaultCpiHandler hb.bounds
    have hLo6 : ACC_MEM_LO.toNat ≤ (V t c 6).toNat := by
      have h1 : (V t c 6).toNat = ACC_MEM_LO.toNat + 8 +
          accOffsetNat (txAccSpecs c t.metas t.signers) 6 :=
        hv.accPtr_toNat (Nat.le_of_lt (txAccSpecs_length c t.metas t.signers ▸ j6))
      omega
    have h1 : (t.serialize L c).mem (V t c 6) = ABI.nonDupMarker := (hZ0Mem _ hLo6).symm.trans hm
    exact nonDup_of_marker_on_validInput hv (txAccSpecs_length c t.metas t.signers ▸ j6) h1
  obtain ⟨hLo6, hHi6⟩ := slot_bounds hb j6 nd6
  have hD6 : ((V t c 6).dataPtr).toNat = (V t c 6).toNat + 88 := add_const rfl (by omega)
  have hZ0Len (j : Nat) (hj : j < t.metas.length)
      (ndj : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup
        = false) : (z0.readU64 (V t c j + ABI.accDataLenOffset)).toNat =
          (dbData c (t.metas[j]'hj).key).size := by
    obtain ⟨hLo, hHi⟩ := slot_bounds hb hj ndj
    have h80 : (V t c j + ABI.accDataLenOffset).toNat = (V t c j).toNat + 80 :=
      add_const (n := 80) rfl (by omega)
    have h1 : z0.readU64 (V t c j + ABI.accDataLenOffset) =
        (t.serialize L c).readU64 (V t c j + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by omega) fun x hx => hZ0Mem x (by
        unfold inSpanNat at hx
        omega)
    have hSer : t.serialize L c = serializeTx c t.metas t.signers t.ix L.progId :=
      serializeTxWithCpi_default c t.metas t.signers t.ix L.progId
    have h2 : (t.serialize L c).readU64 (V t c j + ABI.accDataLenOffset) =
        UInt64.ofNat (dbData c (t.metas[j]'hj).key).size := by
      rw [hSer]
      exact (serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj ndj).2.2.2.2.2.2.1
    rw [h1, h2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLen3 := hZ0Len 3 j3 nd3
  have hLen6 := hZ0Len 6 j6 nd6
  have d36 := disj_nd hb j3 j6 (by decide) nd3 nd6
  have hDisj36 : spansDisjoint (V t c 3) 253 (V t c 6) 253 := by
    unfold spansDisjoint
    have : (253 : UInt64).toNat = 253 := rfl
    omega
  have hK0Ptr : ((V t c 0).keyPtr).toNat = (V t c 0).toNat + 8 := add_const rfl (by omega)
  have hZ0Lo := hZ0Room.1
  have hZ0Hi := hZ0Room.2
  have hRoomX : StackRoom z0 449 := ⟨by omega, hZ0Hi⟩
  obtain ⟨hSpX, _, hAdd6, _, hBal6, _, hW6, hOwn6, hLen3Eq, hLen6Eq, hXMem⟩ :=
    transferSigned_default_ok (progId := L.progId) hRoomX hZ0Hand hTpId hLo5 (by omega) hLo3
      (by omega) hLo6 (by omega) hLo4 (by omega) hLo2 (by omega) (by omega) (by omega) hreq_2
      hDisj36 hEscNoDel hCpi
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hSz3 : (dbData c L.targetEscrowKey).size = 165 := by
    have := congrArg UInt64.toNat hLen3Eq
    rw [← p.k3]
    omega
  have hSz6 : (dbData c (t.metas[6]'j6).key).size = 165 := by
    have := congrArg UInt64.toNat hLen6Eq
    omega
  have hOwn6Db : dbOwner c (t.metas[6]'j6).key = splTokenProgId := by
    have h40 : ((V t c 6).ownerPtr).toNat = (V t c 6).toNat + 40 := add_const rfl (by omega)
    have h1 : accOwner z0 (V t c 6) = readPubkey (t.serialize L c) (V t c 6).ownerPtr :=
      readPubkey_eq_of_mem_agree (by omega) fun x hx => hZ0Mem x (by
        unfold inSpanNat at hx
        omega)
    exact (slot_owner hb j6 nd6).symm.trans (h1.symm.trans hOwn6)
  have hK6NeTgt : (t.metas[6]'j6).key ≠ L.targetEscrowKey := by
    have h3 := z_slot_key hb j3 nd3 hZ0Mem
    have h6 := z_slot_key hb j6 nd6 hZ0Mem
    rw [p.k3] at h3
    rw [← h3, ← h6]
    exact fun hEq => hreq_2 hEq.symm
  have h64_3 : ((V t c 3).dataPtr + 64).toNat = (V t c 3).toNat + 88 + 64 := by
    rw [add_const (n := 64) rfl (by omega), hD3]
  have h64_6 : ((V t c 6).dataPtr + 64).toNat = (V t c 6).toNat + 88 + 64 := by
    rw [add_const (n := 64) rfl (by omega), hD6]
  have h72_3 : (V t c 3 + ABI.accLamportsOffset).toNat = (V t c 3).toNat + 72 :=
    add_const (n := 72) rfl (by omega)
  have h72_6 : (V t c 6 + ABI.accLamportsOffset).toNat = (V t c 6).toNat + 72 :=
    add_const (n := 72) rfl (by omega)
  have hAllow : ∀ x : Ptr, ¬ AllowedByte t c (edits L c 3 e e) x →
      z1.mem x = (t.serialize L c).mem x := by
    intro x hx
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat :=
      Classical.byContradiction fun hlt => hx (Or.inl (by omega))
    refine (hXMem x hxLo ?_).trans (hZ0Mem x hxLo)
    rintro (hS | hD | hLS | hLD)
    · unfold inSpan at hS
      have : (8 : UInt64).toNat = 8 := rfl
      refine hx (Or.inr ⟨3, j3, nd3, Or.inr ⟨x.toNat - ((V t c 3).toNat + 88), ?_, ?_, by omega⟩⟩)
      · rw [p.k3]
        omega
      · rw [p.k3]
        exact Or.inr (Or.inr (Or.inl ⟨by decide, rfl, by omega, by omega⟩))
    · unfold inSpan at hD
      have : (8 : UInt64).toNat = 8 := rfl
      refine hx (Or.inr ⟨6, j6, nd6, Or.inr ⟨x.toNat - ((V t c 6).toNat + 88), by omega, ?_,
        by omega⟩⟩)
      by_cases hQ6 : (t.metas[6]'j6).key = L.quoteVaultKey
      · rw [hQ6]
        exact Or.inr (Or.inl ⟨Or.inl rfl, rfl, by omega, by omega⟩)
      · exact Or.inl ⟨hOwn6Db ▸ inv.accounting.binding.notToken.symm, hQ6, hK6NeTgt⟩
    · unfold inSpan at hLS
      have : (8 : UInt64).toNat = 8 := rfl
      exact hx (Or.inr ⟨3, j3, nd3, Or.inl ⟨by omega, by omega⟩⟩)
    · unfold inSpan at hLD
      have : (8 : UInt64).toNat = 8 := rfl
      exact hx (Or.inr ⟨6, j6, nd6, Or.inl ⟨by omega, by omega⟩⟩)
  have hSpSub : z1.stackSp.toNat = z0.stackSp.toNat - 448 := by
    have : (448 : UInt64).toNat = 448 := rfl
    rw [hSpX, u64_sub_toNat_noWrap (by omega), this]
  have d03 := disj_nd hb j0 j3 (by decide) nd0 nd3
  have d06 := disj_nd hb j0 j6 (by decide) nd0 nd6
  have d13 := disj_nd hb j1 j3 (by decide) nd1 nd3
  have d16 := disj_nd hb j1 j6 (by decide) nd1 nd6
  refine ⟨hl, p.k0, p.k1, nd0, nd1, p.w0, p.w1, p.sz0, p.sz1, hQpEq, ?_, ?_, hAllow, ?_, ?_, hTail⟩
  · omega
  · omega
  · intro x hx
    have h400 : (400 : UInt64).toNat = 400 := rfl
    have h112 : (112 : UInt64).toNat = 112 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases hx with hC | hE
    · unfold inSpan at hC
      rw [p.k0, p.sz0] at d03 d06
      refine (hXMem x (by omega) ?_).trans (hZ0Mem x (by omega))
      unfold SplTokenSpecs.SplTransferFootprintTight inSpan
      omega
    · unfold inSpan at hE
      rw [p.k1, p.sz1] at d13 d16
      refine (hXMem x (by omega) ?_).trans (hZ0Mem x (by omega))
      unfold SplTokenSpecs.SplTransferFootprintTight inSpan
      omega
  · by_cases hQ6 : (t.metas[6]'j6).key = L.quoteVaultKey
    · right
      have hPriv : z0.callerSlotPrivileges =
          (serializeTx c t.metas t.signers t.ix L.progId).callerSlotPrivileges := by
        have hSer : t.serialize L c = serializeTx c t.metas t.signers t.ix L.progId :=
          serializeTxWithCpi_default c t.metas t.signers t.ix L.progId
        rw [hZ0Priv, hSer]
      have hW6Meta : metaIsWritable t.metas L.quoteVaultKey = true :=
        hQ6 ▸ (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c t.metas t.signers t.ix
          L.progId hb.bounds hPriv j6 nd6).mp hW6
      have hPre6 : (splBalance z0 (V t c 6)).toNat = bal c L.quoteVaultKey := by
        have h1 := z_slot_u64 (off := 64) hb j6 nd6 (by
          have : (64 : UInt64).toNat = 64 := rfl
          omega) hZ0Mem
        rw [hQ6] at h1
        exact congrArg UInt64.toNat h1
      have hPost6 : (z1.readU64 ((V t c 6).dataPtr + 64)).toNat =
          bal c L.quoteVaultKey + (E c e).totalBids := by
        change (splBalance z1 (V t c 6)).toNat = _
        have hNw : (splBalance z0 (V t c 6) + dbWord c e EpochOff.totalBids).toNat =
            (splBalance z0 (V t c 6)).toNat + (dbWord c e EpochOff.totalBids).toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt hAdd6]
        rw [hBal6, hNw, hPre6]
        rfl
      exact ⟨j6, nd6, hQ6, hW6Meta, hQ6 ▸ hSz6, by omega⟩
    · left
      intro x hx
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat :=
        Classical.byContradiction fun hlt => hx (Or.inl (by omega))
      refine (hXMem x hxLo ?_).trans (hZ0Mem x hxLo)
      rintro (hS | hD | hLS | hLD)
      · unfold inSpan at hS
        have : (8 : UInt64).toNat = 8 := rfl
        refine hx (Or.inr ⟨3, j3, nd3, Or.inr ⟨x.toNat - ((V t c 3).toNat + 88), ?_, ?_,
          by omega⟩⟩)
        · rw [p.k3]
          omega
        · rw [p.k3]
          exact ⟨Or.inr (Or.inr (Or.inl ⟨by decide, rfl, by omega, by omega⟩)),
            inv.custody.distinct.symm⟩
      · unfold inSpan at hD
        have : (8 : UInt64).toNat = 8 := rfl
        exact hx (Or.inr ⟨6, j6, nd6, Or.inr ⟨x.toNat - ((V t c 6).toNat + 88), by omega,
          ⟨Or.inl ⟨hOwn6Db ▸ inv.accounting.binding.notToken.symm, hQ6, hK6NeTgt⟩, hQ6⟩,
          by omega⟩⟩)
      · unfold inSpan at hLS
        have : (8 : UInt64).toNat = 8 := rfl
        exact hx (Or.inr ⟨3, j3, nd3, Or.inl ⟨by omega, by omega⟩⟩)
      · unfold inSpan at hLD
        have : (8 : UInt64).toNat = 8 := rfl
        exact hx (Or.inr ⟨6, j6, nd6, Or.inl ⟨by omega, by omega⟩⟩)

end Percolator.Verify.TypedRewardDbOp3Sink

#print axioms Percolator.Verify.TypedRewardDbOp3Sink.op3_sink_branch
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp3Sink."
