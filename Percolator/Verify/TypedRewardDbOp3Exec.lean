import Percolator.Verify.TypedRewardDbOp3Mid

/-!
Execution inversion for `op3` (`handleSettleEpoch`): runs `settleTail2_spec` on `op3_mid` and
lifts via `local_of_allowed` to derive `Frame c d (edits L c 3 e e)` and `D3 L c d e`.
-/
namespace Percolator.Verify.TypedRewardDbOp3Exec

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbOp3Tail
open Percolator.Verify.TypedRewardDbOp3Burn
open Percolator.Verify.TypedRewardDbOp3Mid

private theorem add_const {p c : UInt64} {n : Nat} (hc : c.toNat = n)
    (hnw : p.toNat + n < 2 ^ 64) : (p + c).toNat = p.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

/-- Derives the tight `Frame c d (edits L c 3 e e)` and persistent effects `D3 L c d e`. -/
theorem mask3_and_obs3 {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 3) (act : L.activeEpoch? = some e) (ep : AtKey t 1 e)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u)
    (eq : d = commitTx c t.metas t.signers u) :
    Frame c d (edits L c 3 e e) ∧ D3 L c d e := by
  have ⟨inv, _, _, hb, _⟩ := h
  obtain ⟨z1, qp, m⟩ := op3_mid h ep ok
  have hl := m.hl
  have j0 : 0 < t.metas.length := by omega
  have j1 : 1 < t.metas.length := by omega
  obtain ⟨hLo0, hHi0⟩ := slot_bounds hb j0 m.nd0
  obtain ⟨hLo1, hHi1⟩ := slot_bounds hb j1 m.nd1
  have hD0 : ((V t c 0).dataPtr).toNat = (V t c 0).toNat + 88 := add_const rfl (by omega)
  have hD1 : ((V t c 1).dataPtr).toNat = (V t c 1).toNat + 88 := add_const rfl (by omega)
  have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have d01 := disj_nd hb j0 j1 (by decide) m.nd0 m.nd1
  have h400 : (400 : UInt64).toNat = 400 := rfl
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have dCE : spansDisjoint (V t c 0).dataPtr 400 (V t c 1).dataPtr 112 := by
    unfold spansDisjoint
    rw [m.k0, m.sz0, m.k1, m.sz1] at d01
    omega
  obtain ⟨hQpLe, hSett1, hQpU, hAct0, hRollU, hPendU, hTailMem⟩ :=
    settleTail2_spec m.spLo m.spHi (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ dCE m.tail
  have hEp4 : ((V t c 1).dataPtr + EpochOff.settled).toNat = (V t c 1).toNat + 88 + 4 := by
    rw [add_const (n := 4) rfl (by omega), hD1]
  have hEp72 : ((V t c 1).dataPtr + EpochOff.quotePaid).toNat = (V t c 1).toNat + 88 + 72 := by
    rw [add_const (n := 72) rfl (by omega), hD1]
  have hC344 : ((V t c 0).dataPtr + 344).toNat = (V t c 0).toNat + 88 + 344 := by
    rw [add_const (n := 344) rfl (by omega), hD0]
  have hTailStep (W : Mask) (hW0 : ∀ i, 344 ≤ i → i < 400 → W L.cfgKey i)
      (hW1 : W e 4 ∧ ∀ i, 72 ≤ i → i < 80 → W e i)
      (hZ1 : ∀ x : Ptr, ¬ AllowedByte t c W x → z1.mem x = (t.serialize L c).mem x) :
      Local t c u W := by
    apply local_of_allowed hb
    intro x hx
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat :=
      Classical.byContradiction fun hlt => hx (Or.inl (by omega))
    refine (hTailMem x hxLo ?_ ?_ ?_).trans (hZ1 x hx)
    · intro hEq
      refine hx (Or.inr ⟨1, j1, m.nd1, Or.inr ⟨4, ?_, ?_, ?_⟩⟩)
      · rw [m.k1, m.sz1]
        decide
      · rw [m.k1]
        exact hW1.1
      · rw [hEq]
        exact hEp4
    · intro hin
      unfold inSpan at hin
      refine hx (Or.inr ⟨1, j1, m.nd1, Or.inr ⟨x.toNat - ((V t c 1).toNat + 88), ?_, ?_, by omega⟩⟩)
      · rw [m.k1, m.sz1]
        omega
      · rw [m.k1]
        exact hW1.2 _ (by omega) (by omega)
    · intro hin
      unfold inSpan at hin
      refine hx (Or.inr ⟨0, j0, m.nd0, Or.inr ⟨x.toNat - ((V t c 0).toNat + 88), ?_, ?_, by omega⟩⟩)
      · rw [m.k0, m.sz0]
        omega
      · rw [m.k0]
        exact hW0 _ (by omega) (by omega)
  have hLoc : Local t c u (edits L c 3 e e) :=
    hTailStep (edits L c 3 e e)
      (fun i h1 _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, h1⟩)⟩))))
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩)))),
       fun i h1 h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
         Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨h1, h2⟩⟩))⟩))))⟩
      m.allow
  have hFr : Frame c d (edits L c 3 e e) := eq ▸ liftFrame hLoc
  have hSz0U := (hLoc L.cfgKey (V t c 0) ⟨0, j0, m.k0, m.nd0, rfl⟩ m.w0).2.1
  have hSz1U := (hLoc e (V t c 1) ⟨1, j1, m.k1, m.nd1, rfl⟩ m.w1).2.1
  have hCfgPre (off : UInt64) (hf : off.toNat + 8 ≤ 400) :
      z1.readU64 ((V t c 0).dataPtr + off) = dbWord c L.cfgKey off := by
    have hO : ((V t c 0).dataPtr + off).toNat = (V t c 0).toNat + 88 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hD0]
    have h1 : z1.readU64 ((V t c 0).dataPtr + off) =
        (t.serialize L c).readU64 ((V t c 0).dataPtr + off) :=
      readU64_eq_of_mem_agree (by omega) fun x hx => m.cfgEp x (Or.inl (by
        unfold inSpanNat at hx
        unfold inSpan
        omega))
    have h2 := slot_readU64 (off := off) hb j0 m.nd0 (by
      rw [m.k0, m.sz0]
      exact hf)
    rw [m.k0] at h2
    exact h1.trans h2
  have hRollPre := hCfgPre RewOff.rolloverQuote (by decide)
  have hPendPre := hCfgPre RewOff.pendingClaims (by decide)
  have hQMono : bal c L.quoteVaultKey ≤ bal d L.quoteVaultKey := by
    rcases m.qMono with hNoQ | ⟨j6, nd6, k6, w6, sz6, hLe6⟩
    · have hENeQ : e ≠ L.quoteVaultKey :=
        (inv.accounting.binding.not_vault (inv.epochs.active e act).1).1
      have hLocNoQ := hTailStep (fun k i => edits L c 3 e e k i ∧ k ≠ L.quoteVaultKey)
        (fun i h1 _ => ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, h1⟩)⟩))),
          (inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner).1⟩)
        ⟨⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩)))),
          hENeQ⟩,
         fun i h1 h2 => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
           Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨h1, h2⟩⟩))⟩)))), hENeQ⟩⟩
        hNoQ
      have hFrNoQ : Frame c d (fun k i => edits L c 3 e e k i ∧ k ≠ L.quoteVaultKey) :=
        eq ▸ liftFrame hLocNoQ
      have hQSame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey :=
        hFrNoQ.same fun _ hW => hW.2 rfl
      unfold bal N dbWord
      rw [hQSame]
      exact Nat.le_refl _
    · obtain ⟨hLo6, hHi6⟩ := slot_bounds hb j6 nd6
      have hD6 : ((V t c 6).dataPtr).toNat = (V t c 6).toNat + 88 := add_const rfl (by omega)
      have h64_6 : ((V t c 6).dataPtr + 64).toNat = (V t c 6).toNat + 88 + 64 := by
        rw [add_const (n := 64) rfl (by omega), hD6]
      have d06 := disj_nd hb j0 j6 (by decide) m.nd0 nd6
      have d16 := disj_nd hb j1 j6 (by decide) m.nd1 nd6
      rw [m.k0, m.sz0, k6, sz6] at d06
      rw [m.k1, m.sz1, k6, sz6] at d16
      have hEq6 : u.readU64 ((V t c 6).dataPtr + 64) = z1.readU64 ((V t c 6).dataPtr + 64) :=
        readU64_eq_of_mem_agree (by omega) fun x hx => by
          unfold inSpanNat at hx
          apply hTailMem x (by omega)
          · intro hEq
            have := congrArg UInt64.toNat hEq
            omega
          · unfold inSpan
            omega
          · unfold inSpan
            omega
      have hSz6U := (hLoc L.quoteVaultKey (V t c 6) ⟨6, j6, k6, nd6, rfl⟩ w6).2.1
      have hBalD : bal d L.quoteVaultKey = (u.readU64 ((V t c 6).dataPtr + 64)).toNat := by
        unfold bal N
        rw [eq, commit_dbWord hb j6 k6 nd6 w6 hSz6U (by
          rw [sz6]
          decide)]
      rw [hBalD, hEq6]
      exact hLe6
  refine ⟨hFr, ?_, ?_, ?_, ?_, ?_, hQMono⟩
  · rw [eq, commit_dbByte j1 m.k1 m.nd1 m.w1 hSz1U (by
      rw [m.sz1]
      decide)]
    exact hSett1
  · change (dbWord d e EpochOff.quotePaid).toNat = _
    rw [eq, commit_dbWord hb j1 m.k1 m.nd1 m.w1 hSz1U (by
      rw [m.sz1]
      decide), hQpU]
    exact m.qpEq
  · unfold A N
    rw [eq, commit_dbWord hb j0 m.k0 m.nd0 m.w0 hSz0U (by
      rw [m.sz0]
      decide), hAct0]
    rfl
  · unfold R N
    rw [eq, commit_dbWord hb j0 m.k0 m.nd0 m.w0 hSz0U (by
      rw [m.sz0]
      decide), hRollU, hRollPre, m.qpEq]
    rfl
  · unfold P N
    rw [eq, commit_dbWord hb j0 m.k0 m.nd0 m.w0 hSz0U (by
      rw [m.sz0]
      decide), hPendU, hPendPre, m.qpEq]

end Percolator.Verify.TypedRewardDbOp3Exec

#print axioms Percolator.Verify.TypedRewardDbOp3Exec.mask3_and_obs3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp3Exec."
