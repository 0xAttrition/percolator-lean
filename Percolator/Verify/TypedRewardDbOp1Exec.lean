import Percolator.Verify.TypedRewardDbOp1Tail

/-!
Execution inversion for `op1` (`handleStartEpoch`): derives the tight `Frame c d (edits L c 1 e e)`
and persistent effects `D1 L c d e`.
-/
namespace Percolator.Verify.TypedRewardDbOp1Exec

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbEntry
open Percolator.Verify.TypedRewardDbStartSkip
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbOp1Tail

private structure Op1Slots (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn)
    (e : Pubkey) : Prop where
  j0 : 0 < t.metas.length
  j1 : 1 < t.metas.length
  k0 : (t.metas[0]'j0).key = L.cfgKey
  k1 : (t.metas[1]'j1).key = e
  nd0 : ((txAccSpecs c t.metas t.signers)[0]'(txAccSpecs_length c t.metas t.signers ▸ j0)).isDup =
    false
  nd1 : ((txAccSpecs c t.metas t.signers)[1]'(txAccSpecs_length c t.metas t.signers ▸ j1)).isDup =
    false
  w0 : metaIsWritable t.metas L.cfgKey = true
  w1 : metaIsWritable t.metas e = true
  sz0 : (dbData c L.cfgKey).size = 400
  sz1 : (dbData c e).size = 112
  own1 : dbOwner c e = L.progId
  blank1 : magic c e = 0

private theorem op1_slots {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 1) (ep : AtKey t 1 e)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) :
    Op1Slots L c t e := by
  have ⟨_, _, ho, hb, _⟩ := h
  obtain ⟨j⟩ := entry hb ho ok
  have hg := (compiled_start_iff j).mp ok
  unfold handleStartEpoch checkRewardCfg at hg
  simp only [bind_assoc] at hg
  svm_symexec hg
  cases j.parse.symm.trans hparse
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  obtain ⟨m0, hm0, hk0⟩ := Option.map_eq_some_iff.mp hb.cfg
  obtain ⟨j0, eq0⟩ := List.getElem?_eq_some_iff.mp hm0
  obtain ⟨m1, hm1, hk1⟩ := Option.map_eq_some_iff.mp ep
  obtain ⟨j1, eq1⟩ := List.getElem?_eq_some_iff.mp hm1
  have k0 : (t.metas[0]'j0).key = L.cfgKey := by
    rw [eq0]
    exact hk0
  have k1 : (t.metas[1]'j1).key = e := by
    rw [eq1]
    exact hk1
  have hnx : AccountView.nextCursor (V t c 0) (t.serialize L c) =
      .ok (V t c 1) (t.serialize L c) :=
    hv.nextCursor_at (txAccSpecs_length c t.metas t.signers ▸ j0)
  cases hnx.symm.trans hcursor
  have nd0 := slot_nonDup hb j0 hrequireNonDup
  have nd1 := slot_nonDup hb j1 hrequireNonDup_1
  have info0 := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds j0 nd0
  have info1 := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds j1 nd1
  have hSer : t.serialize L c = serializeTx c t.metas t.signers t.ix L.progId :=
    serializeTxWithCpi_default c t.metas t.signers t.ix L.progId
  have hW0 : metaIsWritable t.metas L.cfgKey = true := by
    rw [← k0]
    exact slot_writable hb j0 nd0 hreq_1
  have hW1 : metaIsWritable t.metas e = true := by
    rw [← k1]
    exact slot_writable hb j1 nd1 hreq_2
  have hSz0 : (dbData c L.cfgKey).size = 400 := by
    have hlen : (t.serialize L c).readU64 (V t c 0 + 80) = UInt64.ofNat (dbData c L.cfgKey).size := by
      rw [hSer]
      have h1 := info0.2.2.2.2.2.2.1
      rw [k0] at h1
      exact h1
    have hlt : (dbData c L.cfgKey).size < 2 ^ 64 := by
      have h1 := info0.2.1
      rw [k0] at h1
      change _ + 88 + (dbData c L.cfgKey).size + _ < _ at h1
      omega
    have hEq := congrArg UInt64.toNat (hlen.symm.trans hreq_4)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at hEq
    exact hEq
  have hSz1 : (dbData c e).size = 112 := by
    have hlen : (t.serialize L c).readU64 (V t c 1 + 80) = UInt64.ofNat (dbData c e).size := by
      rw [hSer]
      have h1 := info1.2.2.2.2.2.2.1
      rw [k1] at h1
      exact h1
    have hlt : (dbData c e).size < 2 ^ 64 := by
      have h1 := info1.2.1
      rw [k1] at h1
      change _ + 88 + (dbData c e).size + _ < _ at h1
      omega
    have hEq := congrArg UInt64.toNat (hlen.symm.trans hreq_7)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at hEq
    exact hEq
  have hOwn1 : dbOwner c e = L.progId := by
    have h1 := info1.2.2.2.2.1
    rw [k1, ← hSer] at h1
    have hpid2 : j.pid = afterAccsPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers) + 8 +
        UInt64.ofNat t.ix.size :=
      (congrArg (fun x => x.2.2.2) (SvmStep.ok.inj (hv.parseIxOnly_valid.symm.trans j.parse)).1).symm
    have hp : readPubkey (t.serialize L c) j.pid = L.progId := by
      rw [hpid2, hSer]
      exact serializeTx_progId_eq c t.metas t.signers t.ix L.progId hb.bounds
    exact h1.symm.trans (hreq_6.trans hp)
  have hBlank1 : magic c e = 0 := by
    have h4 : 4 ≤ (c.acctOrEmpty (t.metas[1]'j1).key).data.size := by
      rw [k1]
      change 4 ≤ (dbData c e).size
      omega
    have hrd := serializeTx_slot_readU32 c t.metas t.signers t.ix L.progId hb.bounds j1 nd1 0 h4
    rw [k1, ← hSer] at hrd
    have h32 : byteArrayReadU32 (dbData c e) 0 = 0 := hrd.symm.trans hreq_8
    unfold magic dbWord byteArrayReadU64
    have shift (v : UInt64) : (v <<< 32).toUInt32 = 0 := by
      apply UInt32.toBitVec_inj.mp
      simp [UInt64.toBitVec_toUInt32]
    rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64, shift, UInt32.or_zero]
    exact h32
  exact ⟨j0, j1, k0, k1, nd0, nd1, hW0, hW1, hSz0, hSz1, hOwn1, hBlank1⟩

theorem mask1_and_obs1 {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 1) (ep : AtKey t 1 e)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u)
    (eq : d = commitTx c t.metas t.signers u) :
    Frame c d (edits L c 1 e e) ∧ D1 L c d e := by
  have ⟨_, _, ho, hb, _⟩ := h
  have sl := op1_slots h ep ok
  obtain ⟨term, tail⟩ := startSkip hb ho ok
  have info0 := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds sl.j0 sl.nd0
  have info1 := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds sl.j1 sl.nd1
  have disj01 := serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId hb.bounds
    sl.j0 sl.j1 (by decide) sl.nd0 sl.nd1
  rw [sl.k0] at info0 disj01
  rw [sl.k1] at info1 disj01
  have hLoAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo0 : ACC_MEM_LO.toNat ≤ (V t c 0).toNat := info0.1
  have hLo1 : ACC_MEM_LO.toNat ≤ (V t c 1).toNat := info1.1
  have hHi0 : (V t c 0).toNat + 88 + (dbData c L.cfgKey).size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := info0.2.1
  have hHi1 : (V t c 1).toNat + 88 + (dbData c e).size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := info1.2.1
  have hSz0 := sl.sz0
  have hSz1 := sl.sz1
  have hD0 : (V t c 0).dataPtr.toNat = (V t c 0).toNat + 88 := by
    have : (88 : UInt64).toNat = 88 := rfl
    change (V t c 0 + 88).toNat = _
    rw [u64_add_toNat_noWrap (by omega), this]
  have hD1 : (V t c 1).dataPtr.toNat = (V t c 1).toNat + 88 := by
    have : (88 : UInt64).toNat = 88 := rfl
    change (V t c 1 + 88).toNat = _
    rw [u64_add_toNat_noWrap (by omega), this]
  have hK0 : (V t c 0).keyPtr.toNat = (V t c 0).toNat + 8 := by
    have : (8 : UInt64).toNat = 8 := rfl
    change (V t c 0 + 8).toNat = _
    rw [u64_add_toNat_noWrap (by omega), this]
  have hK1 : (V t c 1).keyPtr.toNat = (V t c 1).toNat + 8 := by
    have : (8 : UInt64).toNat = 8 := rfl
    change (V t c 1 + 8).toNat = _
    rw [u64_add_toNat_noWrap (by omega), this]
  have h400 : (400 : UInt64).toNat = 400 := rfl
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have cfgV : SpanValid (V t c 0).dataPtr 400 := ⟨by omega, by omega⟩
  have epV : SpanValid (V t c 1).dataPtr 112 := ⟨by omega, by omega⟩
  have ckV : SpanValid (V t c 0).keyPtr 32 := ⟨by omega, by omega⟩
  have ekV : SpanValid (V t c 1).keyPtr 32 := ⟨by omega, by omega⟩
  have hDisjNat : (V t c 0).toNat + 88 + 400 + ABI.maxPermittedDataIncrease.toNat ≤ (V t c 1).toNat ∨
      (V t c 1).toNat + 88 + 112 + ABI.maxPermittedDataIncrease.toNat ≤ (V t c 0).toNat := by
    change (V t c 0).toNat + 88 + (dbData c L.cfgKey).size +
        ABI.maxPermittedDataIncrease.toNat ≤ (V t c 1).toNat ∨
      (V t c 1).toNat + 88 + (dbData c e).size +
        ABI.maxPermittedDataIncrease.toNat ≤ (V t c 0).toNat at disj01
    rw [hSz0, hSz1] at disj01
    exact disj01
  have sep : spansDisjoint (V t c 0).dataPtr 400 (V t c 1).dataPtr 112 := by
    unfold spansDisjoint
    omega
  have dCK : spansDisjoint (V t c 1).dataPtr 112 (V t c 0).keyPtr 32 := by
    unfold spansDisjoint
    omega
  have dEK1 : spansDisjoint (V t c 0).dataPtr 400 (V t c 1).keyPtr 32 := by
    unfold spansDisjoint
    omega
  have dEK2 : spansDisjoint (V t c 1).dataPtr 112 (V t c 1).keyPtr 32 := by
    unfold spansDisjoint
    omega
  have room : StackRoom (t.serialize L c) 57 :=
    ⟨by
      change 57 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  obtain ⟨hMem, hMg, hEpCfg, hActKey, hCons, hEpRead, hFlag⟩ :=
    startEpochTail_tight room cfgV epV ckV ekV sep dCK dEK1 dEK2 tail
  have hLoc : Local t c u (edits L c 1 e e) := by
    apply local_of_allowed hb
    intro x hx
    apply hMem x
    rintro (hSt | hC | hE)
    · exact hx (Or.inl (by omega))
    · unfold inSpan at hC
      have h296 : ((V t c 0).dataPtr + 296).toNat = (V t c 0).toNat + 88 + 296 := by
        have : (296 : UInt64).toNat = 296 := rfl
        rw [u64_add_toNat_noWrap (by omega), hD0, this]
      have h80 : (80 : UInt64).toNat = 80 := rfl
      refine hx (Or.inr ⟨0, sl.j0, sl.nd0, Or.inr ⟨x.toNat - ((V t c 0).toNat + 88), ?_, ?_, ?_⟩⟩)
      · rw [sl.k0, hSz0]
        omega
      · rw [sl.k0]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, by omega, by omega⟩⟩)))
      · omega
    · unfold inSpan at hE
      refine hx (Or.inr ⟨1, sl.j1, sl.nd1, Or.inr ⟨x.toNat - ((V t c 1).toNat + 88), ?_, ?_, ?_⟩⟩)
      · rw [sl.k1, hSz1]
        omega
      · rw [sl.k1]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))
      · omega
  have hFr : Frame c d (edits L c 1 e e) := eq ▸ liftFrame hLoc
  have hSz0U : (u.readU64 (V t c 0 + 80)).toNat = (dbData c L.cfgKey).size :=
    (hLoc L.cfgKey (V t c 0) ⟨0, sl.j0, sl.k0, sl.nd0, rfl⟩ sl.w0).2.1
  have hSz1U : (u.readU64 (V t c 1 + 80)).toNat = (dbData c e).size :=
    (hLoc e (V t c 1) ⟨1, sl.j1, sl.k1, sl.nd1, rfl⟩ sl.w1).2.1
  have hSer : t.serialize L c = serializeTx c t.metas t.signers t.ix L.progId :=
    serializeTxWithCpi_default c t.metas t.signers t.ix L.progId
  have hW0 (off : UInt64) (hf : off.toNat + 8 ≤ 400) :
      dbWord d L.cfgKey off = u.readU64 ((V t c 0).dataPtr + off) := by
    rw [eq]
    exact commit_dbWord hb sl.j0 sl.k0 sl.nd0 sl.w0 hSz0U (by omega)
  have hW1 (off : UInt64) (hf : off.toNat + 8 ≤ 112) :
      dbWord d e off = u.readU64 ((V t c 1).dataPtr + off) := by
    rw [eq]
    exact commit_dbWord hb sl.j1 sl.k1 sl.nd1 sl.w1 hSz1U (by omega)
  have hRollPre : (t.serialize L c).readU64 ((V t c 0).dataPtr + RewOff.rolloverQuote) =
      dbWord c L.cfgKey RewOff.rolloverQuote := by
    have hr := serializeTx_slot_readU64 c t.metas t.signers t.ix L.progId hb.bounds sl.j0 sl.nd0
      368 (by
        rw [sl.k0]
        change 368 + 8 ≤ (dbData c L.cfgKey).size
        omega)
    rw [sl.k0] at hr
    rw [hSer]
    exact hr
  refine ⟨hFr, sl.own1, sl.blank1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold magic
    rw [hW1 0 (by decide), readU64_toUInt32]
    exact hMg
  · rw [eq, commit_dbPubkey hb sl.j1 sl.k1 sl.nd1 sl.w1 hSz1U (hSz1.symm ▸ by decide) (by decide)]
    exact hEpCfg.trans (hSer ▸ info0.2.2.2.1)
  · rw [eq, commit_dbByte sl.j1 sl.k1 sl.nd1 sl.w1 hSz1U (hSz1.symm ▸ by decide)]
    exact hFlag
  · rw [eq, commit_dbPubkey hb sl.j0 sl.k0 sl.nd0 sl.w0 hSz0U (hSz0.symm ▸ by decide) (by decide)]
    exact hActKey.trans (hSer ▸ info1.2.2.2.1)
  · change (dbWord d e EpochOff.quotePot).toNat = (dbWord d L.cfgKey RewOff.activeQuote).toNat
    rw [hW1 EpochOff.quotePot (by decide), hW0 RewOff.activeQuote (by decide)]
    exact congrArg Epoch.quotePot hEpRead
  · change (dbWord d e EpochOff.totalBids).toNat = 0
    rw [hW1 EpochOff.totalBids (by decide)]
    exact congrArg Epoch.totalBids hEpRead
  · change (dbWord d e EpochOff.claimedBids).toNat = 0
    rw [hW1 EpochOff.claimedBids (by decide)]
    exact congrArg Epoch.claimedBids hEpRead
  · change (dbWord d e EpochOff.claimedQuote).toNat = 0
    rw [hW1 EpochOff.claimedQuote (by decide)]
    exact congrArg Epoch.claimedQuote hEpRead
  · change (dbWord d L.cfgKey RewOff.activeQuote).toNat +
      (dbWord d L.cfgKey RewOff.rolloverQuote).toNat =
      (dbWord c L.cfgKey RewOff.rolloverQuote).toNat
    rw [hW0 RewOff.activeQuote (by decide), hW0 RewOff.rolloverQuote (by decide), ← hRollPre]
    exact hCons

end Percolator.Verify.TypedRewardDbOp1Exec

#print axioms Percolator.Verify.TypedRewardDbOp1Exec.mask1_and_obs1
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp1Exec."
