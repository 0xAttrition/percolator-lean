import Percolator.Verify.TypedRewardDbEntry

/-!
`startSkip`: under `defaultCpiHandler`, any successful `op1` (`handleStartEpoch`) skips the
optional DEX reward-pull CPI and enters `startEpochTail` directly on the initial serialized state.
-/
namespace Percolator.Verify.TypedRewardDbStartSkip

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.AccountView
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbEntry

theorem noPull (m : UInt64 → UInt8) (i : CpiInvocation)
    (tag : m i.dataPtr = IxOp.claimReward) : defaultCpiHandler m i = (1, m) := by
  have lo : (memReadU32 m i.dataPtr).toUInt8 = IxOp.claimReward :=
    (u32_byte0 _ _ _ _).trans tag
  have no (n : UInt32) (h : n.toUInt8 ≠ IxOp.claimReward) :
      (memReadU32 m i.dataPtr == n) = false := beq_false_of_ne fun eq =>
    h ((congrArg UInt32.toUInt8 eq.symm).trans lo)
  unfold defaultCpiHandler
  extract_lets w0 w1 w2 w3 sys spl validTok validMint transfer opSys _ _ opSpl
  have h2 := no 2 (by decide)
  have h8 := no 8 (by decide)
  have h1 := no 1 (by decide)
  change (opSys == 2) = false at h2
  change (opSys == 8) = false at h8
  change (opSys == 1) = false at h1
  change opSpl = IxOp.claimReward at tag
  simp -zeta [h2, h8, h1, tag, IxOp.claimReward]

theorem marshalTag {prog dex mkt auth mint vault dest tok : AccountView}
    {amount : UInt64} {s : SvmState}
    (room : StackRoom s 633)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok],
      WireAuto.CpiBufAuto.inAccMem a 88) :
    let b := s.stackSp - 632
    ∃ z, claimMarshal b prog dex mkt auth mint vault dest tok amount
        { s with stackSp := b } = .ok () z ∧
      z.cpiHandler = s.cpiHandler ∧
      IxHdrReady z b prog.keyPtr (b + 40) 7 (b + 544) 9 ∧
      z.mem (b + 544) = IxOp.claimReward := by
  let buf := s.stackSp - 632
  let L := metasFirstLayout buf (claimEntries dex mkt auth mint vault dest tok)
    [dex, mkt, auth, mint, vault, dest, tok] (buf + 560 + 56) 1
  have bg : CpiScratchBudget s 632 buf :=
    ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr (by exact room.1), rfl⟩
  have h7 : (7 : Nat) ≤ 255 := by decide
  have fits : L.Fits buf s.stackSp :=
    bg.fits_metasFirst (by decide : 40 + 16 * 7 + 56 * 7 ≤ 632) h7 h7
  have hm544 : 40 + 16 * L.entries.length ≤ 544 := by
    change 40 + 16 * 7 ≤ 544
    decide
  have hi544 : 152 + 56 * L.views.length ≤ 544 := by
    change 152 + 56 * 7 ≤ 544
    decide
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, wire, scratch, _, metas, infos, hdr, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544) prog IxOp.claimReward
      amount bg fits mems rfl rfl rfl (by decide) hm544 hi544 (by decide)
  have marshal : claimMarshal buf prog dex mkt auth mint vault dest tok amount
      { s with stackSp := buf } = .ok () u := by
    obtain ⟨_, v, h1, h2⟩ := (bind_ok_iff ..).mp hOp
    exact (bind_ok_iff ..).mpr ⟨(), v, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2,
      (bind_ok_iff ..).mpr ⟨(), sM, hM, (bind_ok_iff ..).mpr ⟨(), sI, hI, hX⟩⟩⟩⟩
  exact ⟨u, marshal, wire.handler, hdr, (List.cons.inj bytes.2).1⟩

theorem bodyReject {prog dex mkt auth mint vault dest tok : AccountView}
    {amount : UInt64} {cfg : Ptr} {bump : UInt8} {s t : SvmState}
    (room : StackRoom s 633)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok],
      WireAuto.CpiBufAuto.inAccMem a 88)
    (hd : s.cpiHandler = defaultCpiHandler)
    (run : claimBody prog dex mkt auth mint vault dest tok amount cfg bump s = .ok () t) :
    False := by
  let buf := s.stackSp - 632
  let L := metasFirstLayout buf (claimEntries dex mkt auth mint vault dest tok)
    [dex, mkt, auth, mint, vault, dest, tok] (buf + 560 + 56) 1
  have bg : CpiScratchBudget s 632 buf :=
    ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr (by exact room.1), rfl⟩
  obtain ⟨u, marshal, hand, dp, bt⟩ := marshalTag (prog := prog) (amount := amount) room mems
  unfold claimBody at run
  obtain ⟨b, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hb, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [show (((632 : UInt64) + 7) &&& 0xfffffffffffffff8) = 632 by decide] at hb
  subst b
  obtain ⟨_, actual, prep, run⟩ := (bind_ok_iff ..).mp run
  have eq := prep.symm.trans marshal
  cases eq
  obtain ⟨groups, z, seeds, run⟩ := (bind_ok_iff ..).mp run
  have seedRun : writePdaSigner3 (buf + 560) TAG_REW_AUTH cfg bump u = .ok groups z := seeds
  have seedEnd : (buf + 560).toNat + 72 ≤ 2 ^ 64 := by
    have := bg.fit0 (by decide : 632 ≤ 632)
    svm_frame_arith
  obtain ⟨groupsEq, sp, handler, caller, tx, slot, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 560) TAG_REW_AUTH cfg bump u z groups seedEnd
      seedRun
  subst groups
  have signed : SignedCpiCallSpec L.call z t := signedCall_of_checked run
  have tag : z.mem (L.call.inv z).dataPtr = IxOp.claimReward := by
    change z.mem (z.readU64 (buf + 24)) = _
    have d := dp.preserve outside (by
      intro x hx
      change inSpanNat buf 40 x at hx
      svm_frame_arith)
    have dp' : z.readU64 (buf + 24) = buf + 544 := d.2.2.2.2.1
    rw [dp']
    exact (outside _ (by
      unfold inSpanNat
      svm_frame_arith)).trans bt
  have ok := signed.success
  rw [handler, hand, hd, noPull _ _ tag] at ok
  cases ok

theorem prefixKeep {s t : SvmState} {cfg : AccountView}
    (j : DispatchAt ACC_MEM_LO s cfg 1) (_room : StackRoom s 745)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    ∃ (ep dex mkt auth mint vault dest tok prog : AccountView) (z : SvmState)
      (pulled : UInt64) (terminal : Bool),
      nextCursor cfg s = .ok ep s ∧ nextCursor ep s = .ok dex s ∧
      nextCursor dex s = .ok mkt s ∧ nextCursor mkt s = .ok auth s ∧
      nextCursor auth s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧
      nextCursor vault s = .ok dest s ∧ nextCursor dest s = .ok tok s ∧
      nextCursor tok s = .ok prog s ∧
      (∀ v ∈ [dex, mkt, auth, mint, vault, dest, tok],
        RewardModule.requireNonDup v s = .ok () s) ∧
      10 ≤ j.n ∧ startEpochTail cfg ep terminal pulled z = .ok () t ∧
      ((z = s ∧ pulled = 0) ∨
        ∃ (prep : SvmState) (table amount : UInt64) (bump : UInt8),
          prep.cpiHandler = s.cpiHandler ∧ StackStep s prep 56 ∧
          [prep.readU64 (table + 0), prep.readU64 (table + 8), prep.readU64 (table + 16),
            prep.readU64 (table + 24), prep.readU64 (table + 32), prep.readU64 (table + 40),
            prep.readU64 (table + 48)] = [dex, mkt, auth, mint, vault, dest, tok] ∧
          cpiClaimReward prog table amount cfg.keyPtr bump prep = .ok () z ∧
          (splBalance z dest).toNat = (splBalance s dest).toNat + pulled.toNat) := by
  have h := (compiled_start_iff j).mp run
  unfold handleStartEpoch checkRewardCfg at h
  simp only [bind_assoc] at h
  svm_symexec h
  have same := j.parse.symm.trans hparse
  cases same
  have nd : ∀ v ∈ [dex, mkt, rewAuthPda, quoteMint, dexVault, quoteVault, quoteTokProg],
      RewardModule.requireNonDup v s = .ok () s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
  rcases (do_ite_ok_iff ..).mp h with ⟨live, h⟩ | ⟨closed, h⟩
  · svm_symexec h
    rcases (do_ite_ok_iff ..).mp h with ⟨magic, h⟩ | ⟨tombstone, h⟩
    · svm_symexec h
      rcases (do_ite_ok_iff ..).mp h with ⟨accrued, h⟩ | ⟨empty, h⟩
      · svm_symexec h 10
        obtain ⟨_, z, claim, h⟩ := SymExec.step_bind h
        svm_symexec h 2
        refine ⟨_, _, _, _, _, _, _, _, _, z, _, _, hcursor, hcursor_1, hcursor_2,
          hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, nd, hreq, h,
          Or.inr ?_⟩
        refine ⟨_, _, _, _, ?_, ?_, ?_, claim, ?_⟩
        · subst_vars
          rfl
        · svm_pres_close
        · congr 1
          all_goals svm_pres_close
        · change (z.readU64 (dataPtr quoteVault + 64)).toNat =
            (s.readU64 (dataPtr quoteVault + 64)).toNat +
              (z.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64)).toNat
          rw [u64_sub_toNat_noWrap hsub]
          omega
      · refine ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2,
          hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, nd, hreq, h,
          Or.inl ⟨rfl, rfl⟩⟩
    · svm_symexec h
      refine ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2,
        hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, nd, hreq, h,
        Or.inl ⟨rfl, rfl⟩⟩
  · svm_symexec h
    refine ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2,
      hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, nd, hreq, h,
      Or.inl ⟨rfl, rfl⟩⟩

theorem startSkip {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {u : SvmState}
    (hb : t.Bound L c) (ho : byteArrayRead t.ix 0 = 1)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) :
    ∃ term, startEpochTail (V t c 0) (V t c 1) term 0 (t.serialize L c) = .ok () u := by
  obtain ⟨j⟩ := entry hb ho ok
  have room : StackRoom (t.serialize L c) 745 :=
    ⟨by
      change 745 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  obtain ⟨ep, x, y, z, m, b, q, p, g, w, n, term, c1, c2, c3, c4, c5, c6, c7, c8, _, nd, len,
    tail, branch⟩ := prefixKeep j room ok
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hl : 10 ≤ t.metas.length := by
    have eq := j.parse.symm.trans hv.parseIxOnly_valid
    have hn := congrArg Prod.fst (SvmStep.ok.inj eq).1
    change j.n = UInt64.ofNat _ at hn
    rw [hn, txAccSpecs_length] at len
    have h := UInt64.le_iff_toNat_le.mp len
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb.bounds.1 (by decide))] at h
    exact h
  have nx (i : Nat) (hi : i < 10) :
      nextCursor (V t c i) (t.serialize L c) = .ok (V t c (i + 1)) (t.serialize L c) :=
    hv.nextCursor_at (txAccSpecs_length c t.metas t.signers ▸ (by omega))
  cases (nx 0 (by decide)).symm.trans c1
  cases (nx 1 (by decide)).symm.trans c2
  cases (nx 2 (by decide)).symm.trans c3
  cases (nx 3 (by decide)).symm.trans c4
  cases (nx 4 (by decide)).symm.trans c5
  cases (nx 5 (by decide)).symm.trans c6
  cases (nx 6 (by decide)).symm.trans c7
  cases (nx 7 (by decide)).symm.trans c8
  rcases branch with ⟨rfl, rfl⟩ | ⟨z, tab, amt, bump, hd, st, eq, call, _⟩
  · exact ⟨_, tail⟩
  exfalso
  rw [claimBody_eq] at call
  apply bodyReject (s := z) _ _ (hd.trans rfl) call
  · exact st.room_after (room.mono (by decide))
  · rw [eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact marker hb (by omega) (nd _ (by simp))
    · exact marker hb (by omega) (nd _ (by simp))
    · exact marker hb (by omega) (nd _ (by simp))
    · exact marker hb (by omega) (nd _ (by simp))
    · exact marker hb (by omega) (nd _ (by simp))
    · exact marker hb (by omega) (nd _ (by simp))
    · exact marker hb (by omega) (nd _ (by simp))

end Percolator.Verify.TypedRewardDbStartSkip

#print axioms Percolator.Verify.TypedRewardDbStartSkip.noPull
#print axioms Percolator.Verify.TypedRewardDbStartSkip.startSkip
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbStartSkip."
