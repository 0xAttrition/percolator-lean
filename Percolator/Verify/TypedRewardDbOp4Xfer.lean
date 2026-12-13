import Percolator.Verify.TypedRewardDbOp4Pre

/-!
Non-zero payout CPI branch (`op4_xfer_branch`) for `op4` (`handleClaimQuote`).
-/
namespace Percolator.Verify.TypedRewardDbOp4Xfer

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbOp3Tail
open Percolator.Verify.TypedRewardDbOp4Pre

private theorem add_const {p c : UInt64} {n : Nat} (hc : c.toNat = n)
    (hnw : p.toNat + n < 2 ^ 64) : (p + c).toNat = p.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

/-- Positive-payout SPL transfer branch of `op4`. -/
theorem op4_xfer_branch {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u z0 z1 z2 : SvmState} {pay : UInt64} {qDec bump : UInt8}
    (inv : CompleteRewardDbInv a L c) (hb : t.Bound L c)
    (pr : Op4Pre L c t e r u z0 pay) (eq : d = commitTx c t.metas t.signers u)
    (hOwnE : dbOwner c e = L.progId) (hOwnR : dbOwner c r = L.progId)
    (hZ1Sp : z1.stackSp = z0.stackSp) (hZ1Hd : z1.cpiHandler = z0.cpiHandler)
    (hZ1Pr : z1.callerSlotPrivileges = z0.callerSlotPrivileges)
    (hZ1Other : ∀ (j : Nat) (hj : j < t.metas.length), 4 ≤ j →
      ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
        false →
      ∀ x : Ptr, (V t c j).toNat ≤ x.toNat →
        x.toNat < (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size →
        z1.mem x = (t.serialize L c).mem x)
    (hCloseAllow : ∀ (W : Mask),
      (∀ i, 368 ≤ i → i < 384 → W L.cfgKey i) →
      (∀ i, 96 ≤ i → i < 112 → W e i) →
      (∀ i, i < 120 → W r i) →
      ∀ x : Ptr, ¬ AllowedByte t c W x → z1.mem x = (t.serialize L c).mem x)
    (hXfer : CPI.tokenTransferCheckedSigned (V t c 8) (V t c 5) (V t c 7) (V t c 6) (V t c 4)
      pay qDec TAG_REW_AUTH (V t c 0).keyPtr bump z1 = .ok () z2)
    (hUMem : u.mem = z2.mem) :
    Local t c u (edits L c 4 e r) ∧
    (∀ x : Ptr, (inSpan (V t c 0).dataPtr 400 x ∨ inSpan (V t c 1).dataPtr 112 x ∨
      inSpan (V t c 2).dataPtr 120 x) → u.mem x = z1.mem x) ∧
    bal d L.quoteVaultKey + pay.toNat = bal c L.quoteVaultKey ∧
    bal c L.targetEscrowKey ≤ bal d L.targetEscrowKey := by
  have hl := pr.hl
  have j0 : 0 < t.metas.length := by omega
  have j1 : 1 < t.metas.length := by omega
  have j2 : 2 < t.metas.length := by omega
  have j4 : 4 < t.metas.length := by omega
  have j5 : 5 < t.metas.length := by omega
  have j6 : 6 < t.metas.length := by omega
  have j7 : 7 < t.metas.length := by omega
  have j8 : 8 < t.metas.length := by omega
  have nd0 := pr.nd 0 (by decide)
  have nd1 := pr.nd 1 (by decide)
  have nd2 := pr.nd 2 (by decide)
  have nd4 := pr.nd 4 (by decide)
  have nd5 := pr.nd 5 (by decide)
  have nd6 := pr.nd 6 (by decide)
  have nd7 := pr.nd 7 (by decide)
  have nd8 := pr.nd 8 (by decide)
  obtain ⟨hLo0, hHi0⟩ := slot_bounds hb j0 nd0
  obtain ⟨hLo1, hHi1⟩ := slot_bounds hb j1 nd1
  obtain ⟨hLo2, hHi2⟩ := slot_bounds hb j2 nd2
  obtain ⟨hLo4, hHi4⟩ := slot_bounds hb j4 nd4
  obtain ⟨hLo5, hHi5⟩ := slot_bounds hb j5 nd5
  obtain ⟨hLo6, hHi6⟩ := slot_bounds hb j6 nd6
  obtain ⟨hLo7, hHi7⟩ := slot_bounds hb j7 nd7
  obtain ⟨hLo8, hHi8⟩ := slot_bounds hb j8 nd8
  have hD0 : ((V t c 0).dataPtr).toNat = (V t c 0).toNat + 88 := add_const rfl (by omega)
  have hD1 : ((V t c 1).dataPtr).toNat = (V t c 1).toNat + 88 := add_const rfl (by omega)
  have hD2 : ((V t c 2).dataPtr).toNat = (V t c 2).toNat + 88 := add_const rfl (by omega)
  have hD5 : ((V t c 5).dataPtr).toNat = (V t c 5).toNat + 88 := add_const rfl (by omega)
  have hD6 : ((V t c 6).dataPtr).toNat = (V t c 6).toNat + 88 := add_const rfl (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h400 : (400 : UInt64).toNat = 400 := rfl
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have h120 : (120 : UInt64).toNat = 120 := rfl
  have hZ1In (j : Nat) (hj : j < t.metas.length) (h4 : 4 ≤ j)
      (ndj : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup
        = false) {p : Ptr} {n : Nat} (h1 : (V t c j).toNat ≤ p.toNat)
      (h2 : p.toNat + n ≤ (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size) :
      ∀ x : Ptr, inSpanNat p n x → z1.mem x = (t.serialize L c).mem x :=
    fun x hx => hZ1Other j hj h4 ndj x (Nat.le_trans h1 hx.1) (Nat.lt_of_lt_of_le hx.2 h2)
  have hZ1Key (j : Nat) (hj : j < t.metas.length) (h4 : 4 ≤ j)
      (ndj : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup
        = false) : accKey z1 (V t c j) = (t.metas[j]'hj).key := by
    obtain ⟨_, hHi⟩ := slot_bounds hb hj ndj
    have h8k : ((V t c j).keyPtr).toNat = (V t c j).toNat + 8 := add_const rfl (by omega)
    exact (readPubkey_eq_of_mem_agree (by omega)
      (hZ1In j hj h4 ndj (by omega) (by omega))).trans (slot_key hb hj ndj)
  have hZ1Len (j : Nat) (hj : j < t.metas.length) (h4 : 4 ≤ j)
      (ndj : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup
        = false) : (z1.readU64 (V t c j + ABI.accDataLenOffset)).toNat =
          (dbData c (t.metas[j]'hj).key).size := by
    obtain ⟨_, hHi⟩ := slot_bounds hb hj ndj
    have h80 : (V t c j + ABI.accDataLenOffset).toNat = (V t c j).toNat + 80 :=
      add_const (n := 80) rfl (by omega)
    have h1 : z1.readU64 (V t c j + ABI.accDataLenOffset) =
        (t.serialize L c).readU64 (V t c j + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by omega) (hZ1In j hj h4 ndj (by omega) (by omega))
    have h2 : (t.serialize L c).readU64 (V t c j + ABI.accDataLenOffset) =
        UInt64.ofNat (dbData c (t.metas[j]'hj).key).size := by
      rw [RewardDbTxn.serialize, serializeTxWithCpi_default c t.metas t.signers t.ix L.progId]
      exact (serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj ndj).2.2.2.2.2.2.1
    rw [h1, h2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLen5 := hZ1Len 5 j5 (by decide) nd5
  have hLen6 := hZ1Len 6 j6 (by decide) nd6
  have d56 := disj_nd hb j5 j6 (by decide) nd5 nd6
  have hDisj56 : spansDisjoint (V t c 5) 253 (V t c 6) 253 := by
    unfold spansDisjoint
    have : (253 : UInt64).toNat = 253 := rfl
    omega
  have hK0Ptr : ((V t c 0).keyPtr).toNat = (V t c 0).toNat + 8 := add_const rfl (by omega)
  have hQNoDel : z1.readU32 ((V t c 5).dataPtr + 72) = 0 := by
    have h72 : ((V t c 5).dataPtr + 72).toNat = (V t c 5).toNat + 88 + 72 := by
      rw [add_const (n := 72) rfl (by omega), hD5]
    have hSz5I : 108 < (dbData c L.quoteVaultKey).size := by
      have hI := inv.custody.quoteInitialized
      unfold dbByte byteArrayRead at hI
      split at hI
      · assumption
      · exact absurd hI (by decide)
    have h1 : z1.readU32 ((V t c 5).dataPtr + 72) =
        (t.serialize L c).readU32 ((V t c 5).dataPtr + 72) :=
      readU32_eq_of_mem_agree (by omega)
        (hZ1In 5 j5 (by decide) nd5 (by omega) (by
          rw [pr.k5]
          omega))
    have h2 := slot_readU32 (off := 72) hb j5 nd5 (by
      rw [pr.k5]
      have : (72 : UInt64).toNat = 72 := rfl
      omega)
    rw [pr.k5] at h2
    exact (h1.trans h2).trans inv.custody.quoteDelegate
  have hRoom1 : StackRoom z1 449 := ⟨hZ1Sp ▸ pr.z0Room.1, hZ1Sp ▸ pr.z0Room.2⟩
  have hDist56 : accKey z1 (V t c 5) ≠ accKey z1 (V t c 6) := by
    rw [hZ1Key 5 j5 (by decide) nd5, hZ1Key 6 j6 (by decide) nd6, pr.k5]
    exact pr.k5ne6
  have hTpId : accKey z1 (V t c 8) = splTokenProgId ∨ accKey z1 (V t c 8) = splToken2022ProgId :=
    Or.inl ((hZ1Key 8 j8 (by decide) nd8).trans pr.k8)
  obtain ⟨_, hLe5, hAdd6, hBal5, hBal6, hW5, hW6, hOwn6, hLen5Eq, hLen6Eq, hXMem⟩ :=
    transferSigned_default_ok (progId := L.progId) hRoom1 (hZ1Hd.trans pr.z0Hand) hTpId
      hLo8 (by omega) hLo5 (by omega) hLo6 (by omega) hLo7 (by omega) hLo4 (by omega)
      (by omega) (by omega) hDist56 hDisj56 hQNoDel hXfer
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hSz5 : (dbData c L.quoteVaultKey).size = 165 := by
    have := congrArg UInt64.toNat hLen5Eq
    rw [pr.k5] at hLen5
    omega
  have hSz6 : (dbData c (t.metas[6]'j6).key).size = 165 :=
    hLen6.symm.trans (congrArg UInt64.toNat hLen6Eq)
  have hOwn6Db : dbOwner c (t.metas[6]'j6).key = splTokenProgId := by
    have h40 : ((V t c 6).ownerPtr).toNat = (V t c 6).toNat + 40 := add_const rfl (by omega)
    have h1 : accOwner z1 (V t c 6) = readPubkey (t.serialize L c) (V t c 6).ownerPtr :=
      readPubkey_eq_of_mem_agree (by omega) (hZ1In 6 j6 (by decide) nd6 (by omega) (by omega))
    exact (slot_owner hb j6 nd6).symm.trans (h1.symm.trans hOwn6)
  have h64_5 : ((V t c 5).dataPtr + 64).toNat = (V t c 5).toNat + 88 + 64 := by
    rw [add_const (n := 64) rfl (by omega), hD5]
  have h64_6 : ((V t c 6).dataPtr + 64).toNat = (V t c 6).toNat + 88 + 64 := by
    rw [add_const (n := 64) rfl (by omega), hD6]
  have h72_5 : (V t c 5 + ABI.accLamportsOffset).toNat = (V t c 5).toNat + 72 :=
    add_const (n := 72) rfl (by omega)
  have h72_6 : (V t c 6 + ABI.accLamportsOffset).toNat = (V t c 6).toNat + 72 :=
    add_const (n := 72) rfl (by omega)
  have hW0 : ∀ i, 368 ≤ i → i < 384 → edits L c 4 e r L.cfgKey i :=
    fun _ h1 h2 => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, h1, h2⟩)⟩)))
  have hW1 : ∀ i, 96 ≤ i → i < 112 → edits L c 4 e r e i :=
    fun _ h1 _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, h1⟩))⟩))))
  have hW2 : ∀ i, i < 120 → edits L c 4 e r r i :=
    fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))))
  have mkLoc (W : Mask) (h0 : ∀ i, 368 ≤ i → i < 384 → W L.cfgKey i)
      (h1 : ∀ i, 96 ≤ i → i < 112 → W e i) (h2 : ∀ i, i < 120 → W r i)
      (h5 : ∀ i, 64 ≤ i → i < 72 → W L.quoteVaultKey i)
      (h6 : ∀ i, 64 ≤ i → i < 72 → W (t.metas[6]'j6).key i) : Local t c u W := by
    apply local_of_allowed hb
    intro x hx
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat :=
      Classical.byContradiction fun hlt => hx (Or.inl (by omega))
    refine (congrFun hUMem x).trans ((hXMem x hxLo ?_).trans (hCloseAllow W h0 h1 h2 x hx))
    rintro (hS | hD | hLS | hLD)
    · unfold inSpan at hS
      refine hx (Or.inr ⟨5, j5, nd5, Or.inr ⟨x.toNat - ((V t c 5).toNat + 88), ?_, ?_, by omega⟩⟩)
      · rw [pr.k5]
        omega
      · rw [pr.k5]
        exact h5 _ (by omega) (by omega)
    · unfold inSpan at hD
      exact hx (Or.inr ⟨6, j6, nd6, Or.inr ⟨x.toNat - ((V t c 6).toNat + 88), by omega,
        h6 _ (by omega) (by omega), by omega⟩⟩)
    · unfold inSpan at hLS
      exact hx (Or.inr ⟨5, j5, nd5, Or.inl ⟨by omega, by omega⟩⟩)
    · unfold inSpan at hLD
      exact hx (Or.inr ⟨6, j6, nd6, Or.inl ⟨by omega, by omega⟩⟩)
  have hLoc : Local t c u (edits L c 4 e r) :=
    mkLoc (edits L c 4 e r) hW0 hW1 hW2
      (fun _ h1 h2 => Or.inr (Or.inl ⟨Or.inr rfl, rfl, h1, h2⟩))
      (fun _ h1 h2 => by
        by_cases hT6 : (t.metas[6]'j6).key = L.targetEscrowKey
        · rw [hT6]
          exact Or.inr (Or.inr (Or.inl ⟨by decide, rfl, h1, h2⟩))
        · exact Or.inl ⟨hOwn6Db ▸ inv.accounting.binding.notToken.symm, pr.k5ne6.symm, hT6⟩)
  have hPriv1 : z1.callerSlotPrivileges =
      (serializeTx c t.metas t.signers t.ix L.progId).callerSlotPrivileges := by
    rw [hZ1Pr, pr.z0Priv, RewardDbTxn.serialize,
      serializeTxWithCpi_default c t.metas t.signers t.ix L.progId]
  have w5 : metaIsWritable t.metas L.quoteVaultKey = true :=
    pr.k5 ▸ (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c t.metas t.signers t.ix
      L.progId hb.bounds hPriv1 j5 nd5).mp hW5
  have hSz5U := (hLoc L.quoteVaultKey (V t c 5) ⟨5, j5, pr.k5, nd5, rfl⟩ w5).2.1
  have hPre5 : (splBalance z1 (V t c 5)).toNat = bal c L.quoteVaultKey := by
    have h1 : z1.readU64 ((V t c 5).dataPtr + 64) =
        (t.serialize L c).readU64 ((V t c 5).dataPtr + 64) :=
      readU64_eq_of_mem_agree (by omega) (hZ1In 5 j5 (by decide) nd5 (by omega) (by
        rw [pr.k5]
        omega))
    have h2 : (t.serialize L c).readU64 ((V t c 5).dataPtr + 64) = dbWord c L.quoteVaultKey 64 :=
      pr.k5 ▸ slot_readU64 (off := 64) hb j5 nd5 (by
        rw [pr.k5, hSz5]
        decide)
    exact congrArg UInt64.toNat (h1.trans h2)
  have hQvEq : bal d L.quoteVaultKey + pay.toNat = bal c L.quoteVaultKey := by
    have hPost5 : bal d L.quoteVaultKey = (splBalance z2 (V t c 5)).toNat := by
      unfold bal N
      rw [eq, commit_dbWord hb j5 pr.k5 nd5 w5 hSz5U (hSz5.symm ▸ by decide)]
      exact congrArg UInt64.toNat (readU64_eq_of_mem_eq fun _ _ => congrFun hUMem _)
    have hSub5 : (splBalance z1 (V t c 5) - pay).toNat =
        (splBalance z1 (V t c 5)).toNat - pay.toNat :=
      u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr hLe5)
    rw [hPost5, hBal5, hSub5, ← hPre5]
    omega
  have hEscMono : bal c L.targetEscrowKey ≤ bal d L.targetEscrowKey := by
    by_cases hT6 : (t.metas[6]'j6).key = L.targetEscrowKey
    · have w6 : metaIsWritable t.metas L.targetEscrowKey = true :=
        hT6 ▸ (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c t.metas t.signers t.ix
          L.progId hb.bounds hPriv1 j6 nd6).mp hW6
      have hSz6U := (hLoc L.targetEscrowKey (V t c 6) ⟨6, j6, hT6, nd6, rfl⟩ w6).2.1
      have hPre6 : (splBalance z1 (V t c 6)).toNat = bal c L.targetEscrowKey := by
        have h1 : z1.readU64 ((V t c 6).dataPtr + 64) =
            (t.serialize L c).readU64 ((V t c 6).dataPtr + 64) :=
          readU64_eq_of_mem_agree (by omega) (hZ1In 6 j6 (by decide) nd6 (by omega) (by omega))
        have h2 : (t.serialize L c).readU64 ((V t c 6).dataPtr + 64) =
            dbWord c L.targetEscrowKey 64 := hT6 ▸ slot_readU64 (off := 64) hb j6 nd6
              (hSz6.symm ▸ by decide)
        exact congrArg UInt64.toNat (h1.trans h2)
      have hPost6 : bal d L.targetEscrowKey = (splBalance z2 (V t c 6)).toNat := by
        unfold bal N
        rw [eq, commit_dbWord hb j6 hT6 nd6 w6 hSz6U (by
          rw [← hT6, hSz6]
          decide)]
        exact congrArg UInt64.toNat (readU64_eq_of_mem_eq fun _ _ => congrFun hUMem _)
      have hAdd6N : (splBalance z1 (V t c 6) + pay).toNat =
          (splBalance z1 (V t c 6)).toNat + pay.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hAdd6]
      rw [hPost6, hBal6, hAdd6N, hPre6]
      omega
    · have hFrNoT : Frame c d (fun k i => edits L c 4 e r k i ∧ k ≠ L.targetEscrowKey) :=
        eq ▸ liftFrame (mkLoc _
          (fun i h1 h2 => ⟨hW0 i h1 h2, (inv.accounting.binding.not_vault
            inv.accounting.binding.cfgOwner).2⟩)
          (fun i h1 h2 => ⟨hW1 i h1 h2, (inv.accounting.binding.not_vault hOwnE).2⟩)
          (fun i hi => ⟨hW2 i hi, (inv.accounting.binding.not_vault hOwnR).2⟩)
          (fun _ h1 h2 => ⟨Or.inr (Or.inl ⟨Or.inr rfl, rfl, h1, h2⟩), inv.custody.distinct⟩)
          (fun _ _ _ => ⟨Or.inl ⟨hOwn6Db ▸ inv.accounting.binding.notToken.symm,
            pr.k5ne6.symm, hT6⟩, hT6⟩))
      rw [show bal d L.targetEscrowKey = bal c L.targetEscrowKey by
        unfold bal N dbWord
        rw [hFrNoT.same fun _ hW => hW.2 rfl]]
      exact Nat.le_refl _
  refine ⟨hLoc, ?_, hQvEq, hEscMono⟩
  intro x hx
  have d05 := disj_nd hb j0 j5 (by decide) nd0 nd5
  have d06 := disj_nd hb j0 j6 (by decide) nd0 nd6
  have d15 := disj_nd hb j1 j5 (by decide) nd1 nd5
  have d16 := disj_nd hb j1 j6 (by decide) nd1 nd6
  have d25 := disj_nd hb j2 j5 (by decide) nd2 nd5
  have d26 := disj_nd hb j2 j6 (by decide) nd2 nd6
  rw [pr.k0, pr.sz0] at d05 d06
  rw [pr.k1, pr.sz1] at d15 d16
  rw [pr.k2, pr.sz2] at d25 d26
  refine (congrFun hUMem x).trans (hXMem x ?_ ?_)
  · rcases hx with hC | hE | hR
    all_goals unfold inSpan at *
    all_goals omega
  · unfold SplTokenSpecs.SplTransferFootprintTight inSpan
    rcases hx with hC | hE | hR
    all_goals unfold inSpan at *
    all_goals omega

end Percolator.Verify.TypedRewardDbOp4Xfer

#print axioms Percolator.Verify.TypedRewardDbOp4Xfer.op4_xfer_branch
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp4Xfer."
