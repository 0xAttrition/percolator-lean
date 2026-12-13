import Percolator.Verify.TypedRewardDbOp4Xfer

/-!
Execution inversion for `op4` (`handleClaimQuote`): derives `Frame c d (edits L c 4 e r)` and
`D4 L c d e r`.
-/
namespace Percolator.Verify.TypedRewardDbOp4Exec

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbOp4Tail
open Percolator.Verify.TypedRewardDbOp4Close
open Percolator.Verify.TypedRewardDbOp4Pre
open Percolator.Verify.TypedRewardDbOp4Xfer

private theorem add_const {p c : UInt64} {n : Nat} (hc : c.toNat = n)
    (hnw : p.toNat + n < 2 ^ 64) : (p + c).toNat = p.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

/-- Execution inversion for `op4` (`handleClaimQuote`). -/
theorem mask4_and_obs4 {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u : SvmState} {b f : Rows} {p q : List Pubkey}
    (h : Run a L c d t 4) (sp : Split L e r b f p q) (ep : AtKey t 1 e) (rc : AtKey t 2 r)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u)
    (eq : d = commitTx c t.metas t.signers u) :
    Frame c d (edits L c 4 e r) ∧ D4 L c d e r := by
  have ⟨inv, _, _, hb, _⟩ := h
  obtain ⟨z0, pay, pr⟩ := op4_pre h sp ep rc ok
  have hl := pr.hl
  have j0 : 0 < t.metas.length := by omega
  have j1 : 1 < t.metas.length := by omega
  have j2 : 2 < t.metas.length := by omega
  have j3 : 3 < t.metas.length := by omega
  have nd0 := pr.nd 0 (by decide)
  have nd1 := pr.nd 1 (by decide)
  have nd2 := pr.nd 2 (by decide)
  have nd3 := pr.nd 3 (by decide)
  obtain ⟨hLo0, hHi0⟩ := slot_bounds hb j0 nd0
  obtain ⟨hLo1, hHi1⟩ := slot_bounds hb j1 nd1
  obtain ⟨hLo2, hHi2⟩ := slot_bounds hb j2 nd2
  obtain ⟨hLo3, hHi3⟩ := slot_bounds hb j3 nd3
  have hD0 : ((V t c 0).dataPtr).toNat = (V t c 0).toNat + 88 := add_const rfl (by omega)
  have hD1 : ((V t c 1).dataPtr).toNat = (V t c 1).toNat + 88 := add_const rfl (by omega)
  have hD2 : ((V t c 2).dataPtr).toNat = (V t c 2).toNat + 88 := add_const rfl (by omega)
  have d01 := disj_nd hb j0 j1 (by decide) nd0 nd1
  have d02 := disj_nd hb j0 j2 (by decide) nd0 nd2
  have d03 := disj_nd hb j0 j3 (by decide) nd0 nd3
  have d12 := disj_nd hb j1 j2 (by decide) nd1 nd2
  have d13 := disj_nd hb j1 j3 (by decide) nd1 nd3
  have d23 := disj_nd hb j2 j3 (by decide) nd2 nd3
  have h400 : (400 : UInt64).toNat = 400 := rfl
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have h208 : (208 : UInt64).toNat = 208 := rfl
  have h120 : (120 : UInt64).toNat = 120 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [pr.k0, pr.sz0, pr.k1, pr.sz1] at d01
  rw [pr.k0, pr.sz0, pr.k2, pr.sz2] at d02
  rw [pr.k0, pr.sz0] at d03
  rw [pr.k1, pr.sz1, pr.k2, pr.sz2] at d12
  rw [pr.k1, pr.sz1] at d13
  rw [pr.k2, pr.sz2] at d23
  obtain ⟨z1, hPayEnd, hZ1Sp, hZ1Hd, hZ1Pr, hZ1Mem, hZ1Mg, hZ1Cb, hZ1Cq, hZ1Pend, hZ1Roll⟩ :=
    closeThen_spec (by
      rw [pr.k0, pr.sz0] at hHi0
      omega) (by
      rw [pr.k1, pr.sz1] at hHi1
      omega) (by
      rw [pr.k2, pr.sz2] at hHi2
      omega) (by omega) hD2 (by
      unfold spansDisjoint
      omega) (by
      unfold spansDisjoint
      omega) (by
      unfold spansDisjoint
      omega) (by
      unfold spansDisjoint
      omega) (by
      unfold spansDisjoint
      omega) (by
      unfold spansDisjoint
      omega) pr.tail
  have hRc72 : (V t c 2 + ABI.accLamportsOffset).toNat = (V t c 2).toNat + 72 :=
    add_const (n := 72) rfl (by omega)
  have hBd72 : (V t c 3 + ABI.accLamportsOffset).toNat = (V t c 3).toNat + 72 :=
    add_const (n := 72) rfl (by omega)
  have hEp96 : ((V t c 1).dataPtr + 96).toNat = (V t c 1).toNat + 88 + 96 := by
    rw [add_const (n := 96) rfl (by omega), hD1]
  have hC368 : ((V t c 0).dataPtr + 368).toNat = (V t c 0).toNat + 88 + 368 := by
    rw [add_const (n := 368) rfl (by omega), hD0]
  have hCloseAllow (W : Mask) (hW0 : ∀ i, 368 ≤ i → i < 384 → W L.cfgKey i)
      (hW1 : ∀ i, 96 ≤ i → i < 112 → W e i) (hW2 : ∀ i, i < 120 → W r i)
      (x : Ptr) (hx : ¬ AllowedByte t c W x) : z1.mem x = (t.serialize L c).mem x := by
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat :=
      Classical.byContradiction fun hlt => hx (Or.inl (by omega))
    refine (hZ1Mem x ?_).trans (pr.z0Mem x hxLo)
    rintro (hR | hLR | hLB | hE | hC)
    · unfold inSpan at hR
      refine hx (Or.inr ⟨2, j2, nd2, Or.inr ⟨x.toNat - ((V t c 2).toNat + 88), ?_, ?_, by omega⟩⟩)
      · rw [pr.k2, pr.sz2]
        omega
      · rw [pr.k2]
        exact hW2 _ (by omega)
    · unfold inSpan at hLR
      exact hx (Or.inr ⟨2, j2, nd2, Or.inl ⟨by omega, by omega⟩⟩)
    · unfold inSpan at hLB
      exact hx (Or.inr ⟨3, j3, nd3, Or.inl ⟨by omega, by omega⟩⟩)
    · unfold inSpan at hE
      refine hx (Or.inr ⟨1, j1, nd1, Or.inr ⟨x.toNat - ((V t c 1).toNat + 88), ?_, ?_, by omega⟩⟩)
      · rw [pr.k1, pr.sz1]
        omega
      · rw [pr.k1]
        exact hW1 _ (by omega) (by omega)
    · unfold inSpan at hC
      refine hx (Or.inr ⟨0, j0, nd0, Or.inr ⟨x.toNat - ((V t c 0).toNat + 88), ?_, ?_, by omega⟩⟩)
      · rw [pr.k0, pr.sz0]
        omega
      · rw [pr.k0]
        exact hW0 _ (by omega) (by omega)
  have hZ0Cb : z0.readU64 ((V t c 1).dataPtr + EpochOff.claimedBids) =
      dbWord c e EpochOff.claimedBids := pr.k1 ▸ z_slot_u64 hb j1 nd1 (by
        rw [pr.k1, pr.sz1]
        decide) pr.z0Mem
  have hZ0Cq : z0.readU64 ((V t c 1).dataPtr + EpochOff.claimedQuote) =
      dbWord c e EpochOff.claimedQuote := pr.k1 ▸ z_slot_u64 hb j1 nd1 (by
        rw [pr.k1, pr.sz1]
        decide) pr.z0Mem
  have hZ0Qp : z0.readU64 ((V t c 1).dataPtr + EpochOff.quotePaid) =
      dbWord c e EpochOff.quotePaid := pr.k1 ▸ z_slot_u64 hb j1 nd1 (by
        rw [pr.k1, pr.sz1]
        decide) pr.z0Mem
  have hZ0Pend : z0.readU64 ((V t c 0).dataPtr + RewOff.pendingClaims) =
      dbWord c L.cfgKey RewOff.pendingClaims := pr.k0 ▸ z_slot_u64 hb j0 nd0 (by
        rw [pr.k0, pr.sz0]
        decide) pr.z0Mem
  have hZ0Roll : z0.readU64 ((V t c 0).dataPtr + RewOff.rolloverQuote) =
      dbWord c L.cfgKey RewOff.rolloverQuote := pr.k0 ▸ z_slot_u64 hb j0 nd0 (by
        rw [pr.k0, pr.sz0]
        decide) pr.z0Mem
  have hZ1Other (j : Nat) (hj : j < t.metas.length) (h4 : 4 ≤ j)
      (ndj : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup
        = false) :
      ∀ x : Ptr, (V t c j).toNat ≤ x.toNat →
        x.toNat < (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size →
        z1.mem x = (t.serialize L c).mem x := by
    obtain ⟨hLo, _⟩ := slot_bounds hb hj ndj
    have dj0 := disj_nd hb hj j0 (by omega) ndj nd0
    have dj1 := disj_nd hb hj j1 (by omega) ndj nd1
    have dj2 := disj_nd hb hj j2 (by omega) ndj nd2
    have dj3 := disj_nd hb hj j3 (by omega) ndj nd3
    rw [pr.k0, pr.sz0] at dj0
    rw [pr.k1, pr.sz1] at dj1
    rw [pr.k2, pr.sz2] at dj2
    intro x hx1 hx2
    refine (hZ1Mem x ?_).trans (pr.z0Mem x (by omega))
    rintro (hR | hLR | hLB | hE | hC)
    · unfold inSpan at hR
      omega
    · unfold inSpan at hLR
      omega
    · unfold inSpan at hLB
      omega
    · unfold inSpan at hE
      omega
    · unfold inSpan at hC
      omega
  have hRowMem : (e, p ++ r :: q) ∈ L.settledEpochs := by
    rw [sp]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hOwnE := (inv.epochs.settled _ hRowMem).1
  have hOwnR : dbOwner c r = L.progId :=
    ((inv.receipts.settled _ hRowMem).2 r).mp (List.mem_append_right _ (List.mem_cons_self ..)) |>.1
  have hFinish (hLoc : Local t c u (edits L c 4 e r))
      (hUCore : ∀ x : Ptr, (inSpan (V t c 0).dataPtr 400 x ∨ inSpan (V t c 1).dataPtr 112 x ∨
        inSpan (V t c 2).dataPtr 120 x) → u.mem x = z1.mem x)
      (hQvEq : bal d L.quoteVaultKey + pay.toNat = bal c L.quoteVaultKey)
      (hEscMono : bal c L.targetEscrowKey ≤ bal d L.targetEscrowKey) :
      Frame c d (edits L c 4 e r) ∧ D4 L c d e r := by
    have hFr : Frame c d (edits L c 4 e r) := eq ▸ liftFrame hLoc
    have hSz0U := (hLoc L.cfgKey (V t c 0) ⟨0, j0, pr.k0, nd0, rfl⟩ pr.w0).2.1
    have hSz1U := (hLoc e (V t c 1) ⟨1, j1, pr.k1, nd1, rfl⟩ pr.w1).2.1
    have hSz2U := (hLoc r (V t c 2) ⟨2, j2, pr.k2, nd2, rfl⟩ pr.w2).2.1
    have hUMg : u.readU32 ((V t c 2).dataPtr + BidOff.magic) = MAGIC_CLOSED :=
      (readU32_eq_of_mem_agree (by
        change ((V t c 2).dataPtr + 0).toNat + 4 ≤ 2 ^ 64
        rw [UInt64.add_zero]
        omega) fun x hx => hUCore x (Or.inr (Or.inr (by
        unfold inSpanNat at hx
        unfold inSpan
        change ((V t c 2).dataPtr + 0).toNat ≤ x.toNat ∧ x.toNat < ((V t c 2).dataPtr + 0).toNat + 4
          at hx
        rw [UInt64.add_zero] at hx
        omega)))).trans hZ1Mg
    have hUEp (off : UInt64) (hf : off.toNat + 8 ≤ 112) :
        u.readU64 ((V t c 1).dataPtr + off) = z1.readU64 ((V t c 1).dataPtr + off) := by
      have hO : ((V t c 1).dataPtr + off).toNat = (V t c 1).toNat + 88 + off.toNat := by
        rw [u64_add_toNat_noWrap (by omega), hD1]
      exact readU64_eq_of_mem_agree (by omega) fun x hx => hUCore x (Or.inr (Or.inl (by
        unfold inSpanNat at hx
        unfold inSpan
        omega)))
    have hUCfg (off : UInt64) (hf : off.toNat + 8 ≤ 400) :
        u.readU64 ((V t c 0).dataPtr + off) = z1.readU64 ((V t c 0).dataPtr + off) := by
      have hO : ((V t c 0).dataPtr + off).toNat = (V t c 0).toNat + 88 + off.toNat := by
        rw [u64_add_toNat_noWrap (by omega), hD0]
      exact readU64_eq_of_mem_agree (by omega) fun x hx => hUCore x (Or.inl (by
        unfold inSpanNat at hx
        unfold inSpan
        omega))
    rw [hZ0Cb] at hZ1Cb
    rw [hZ0Cb, hZ0Cq, hZ0Qp, pr.payEq] at hZ1Cq
    rw [hZ0Cb, hZ0Pend, hZ0Cq, hZ0Qp, pr.payEq] at hZ1Pend
    rw [hZ0Cb, hZ0Roll, hZ0Cq, hZ0Qp, pr.payEq] at hZ1Roll
    refine ⟨hFr, ?_, ?_, ?_, ?_, ?_, ?_, hEscMono⟩
    · unfold magic
      rw [eq, commit_dbWord hb j2 pr.k2 nd2 pr.w2 hSz2U (by
        rw [pr.sz2]
        decide), readU64_toUInt32]
      exact hUMg
    · change (dbWord d e EpochOff.claimedBids).toNat = _
      rw [eq, commit_dbWord hb j1 pr.k1 nd1 pr.w1 hSz1U (by
        rw [pr.sz1]
        decide), hUEp _ (by decide)]
      exact hZ1Cb
    · change (dbWord d e EpochOff.claimedQuote).toNat = _
      rw [eq, commit_dbWord hb j1 pr.k1 nd1 pr.w1 hSz1U (by
        rw [pr.sz1]
        decide), hUEp _ (by decide)]
      exact hZ1Cq
    · unfold P N
      rw [eq, commit_dbWord hb j0 pr.k0 nd0 pr.w0 hSz0U (by
        rw [pr.sz0]
        decide), hUCfg _ (by decide)]
      exact hZ1Pend
    · unfold R N
      rw [eq, commit_dbWord hb j0 pr.k0 nd0 pr.w0 hSz0U (by
        rw [pr.sz0]
        decide), hUCfg _ (by decide)]
      exact hZ1Roll
    · rw [← pr.payEq]
      exact hQvEq
  rcases paySplit hPayEnd with ⟨hPay0, hUMem⟩ | ⟨_, z2, hXfer, hUMem⟩
  · have hW0 : ∀ i, 368 ≤ i → i < 384 → edits L c 4 e r L.cfgKey i :=
      fun _ h1 h2 => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, h1, h2⟩)⟩)))
    have hW1 : ∀ i, 96 ≤ i → i < 112 → edits L c 4 e r e i :=
      fun _ h1 _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, h1⟩))⟩))))
    have hW2 : ∀ i, i < 120 → edits L c 4 e r r i :=
      fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))))
    have hLoc : Local t c u (edits L c 4 e r) :=
      local_of_allowed hb fun x hx => (congrFun hUMem x).trans (hCloseAllow _ hW0 hW1 hW2 x hx)
    have hLocNoV : Local t c u (fun k i => edits L c 4 e r k i ∧ k ≠ L.quoteVaultKey ∧
        k ≠ L.targetEscrowKey) :=
      local_of_allowed hb fun x hx => (congrFun hUMem x).trans (hCloseAllow _
        (fun i h1 h2 => ⟨hW0 i h1 h2, inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner⟩)
        (fun i h1 h2 => ⟨hW1 i h1 h2, inv.accounting.binding.not_vault hOwnE⟩)
        (fun i hi => ⟨hW2 i hi, inv.accounting.binding.not_vault hOwnR⟩) x hx)
    have hFrNoV : Frame c d (fun k i => edits L c 4 e r k i ∧ k ≠ L.quoteVaultKey ∧
        k ≠ L.targetEscrowKey) := eq ▸ liftFrame hLocNoV
    have hQSame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey :=
      hFrNoV.same fun _ hW => hW.2.1 rfl
    have hTSame : dbData d L.targetEscrowKey = dbData c L.targetEscrowKey :=
      hFrNoV.same fun _ hW => hW.2.2 rfl
    apply hFinish hLoc (fun x _ => congrFun hUMem x)
    · unfold bal N dbWord
      rw [hQSame, hPay0]
      exact Nat.add_zero _
    · unfold bal N dbWord
      rw [hTSame]
      exact Nat.le_refl _
  · obtain ⟨hLoc, hUCore, hQvEq, hEscMono⟩ :=
      op4_xfer_branch inv hb pr eq hOwnE hOwnR hZ1Sp hZ1Hd hZ1Pr hZ1Other hCloseAllow hXfer hUMem
    exact hFinish hLoc hUCore hQvEq hEscMono

end Percolator.Verify.TypedRewardDbOp4Exec

#print axioms Percolator.Verify.TypedRewardDbOp4Exec.mask4_and_obs4
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp4Exec."
