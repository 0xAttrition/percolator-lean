import Percolator.Verify.TypedSameSlotPoolVaultCpiHelper

/-!
Pure handler splits for `PercolatorVault` Op 1 (`SetVaultMatcher`),
Op 7 (`RequestVaultAmmExit`), and Op 8 (`CancelVaultAmmExit`) for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultCpiSplits

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep Percolator
open Percolator.PercolatorVault
open Percolator.Verify.TypedSameSlotPoolVaultCpiHelper

private theorem subset_pure (vData markets : Ptr) (count i n : UInt64) :
    PureM (checkSubsetMarketsLoop vData markets count i n) := by
  induction i using checkSubsetMarketsLoop.induct (mcCount := n) with
  | case1 i hi ih =>
      rw [checkSubsetMarketsLoop, dite_eq_left hi]
      exact .bind (.loadU64 _ _) fun _ =>
        .bind (Percolator.Verify.TypedVaultAmmRewards.pure_checkPvMarketAllowedLoop _ _ _ _)
          fun _ => ih
  | case2 i hi =>
      rw [checkSubsetMarketsLoop, dite_eq_right hi]
      exact PureM.pure _

private theorem no_custom_pure (d : Ptr) (i n : UInt64) :
    PureM (checkAmmNoCustomFeedLoop d i n) := by
  induction i using checkAmmNoCustomFeedLoop.induct d n with
  | case1 i hi ih =>
      rw [checkAmmNoCustomFeedLoop, dite_eq_left hi]
      exact .bind (.loadU8 _ _) fun _ => .bind (.loadU64 _ _) fun _ =>
        .bind (.loadU64 _ _) fun _ => .bind (.require _ _) fun _ => ih
  | case2 i hi =>
      rw [checkAmmNoCustomFeedLoop, dite_eq_right hi]
      exact PureM.pure _

theorem matcher_split {input : Ptr} {s t : SvmState}
    (run : handleSetVaultMatcher input s = .ok () t) :
    ∃ (n : UInt64) (v payer pfl auth perc mc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseIxOnly input s = .ok (n, v, ix, pid) s ∧
      v.nextCursor s = .ok payer s ∧ payer.nextCursor s = .ok pfl s ∧
      pfl.nextCursor s = .ok auth s ∧ auth.nextCursor s = .ok perc s ∧
      perc.nextCursor s = .ok mc s ∧ 6 ≤ n.toNat ∧
      (∀ a ∈ [v, payer, pfl, auth, perc, mc], s.readU8 a = ABI.nonDupMarker) ∧
      accOwner s pfl = accKey s perc ∧
      matcherCpi perc pfl auth mc v.keyPtr (s.readU8 (v.dataPtr + PvOff.pdaBump)) s = .ok () t := by
  unfold handleSetVaultMatcher at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, pvPubkeyIsZero]
  obtain ⟨⟨⟩, _, run⟩ := (do_bind_pure_ok_iff (subset_pure _ _ _ _ _) ..).mp run
  obtain ⟨⟨⟩, _, run⟩ := (do_bind_pure_ok_iff (no_custom_pure _ _ _) ..).mp run
  svm_peel_ext_all run
  refine ⟨n, vault, payer, vaultPfl, vaultAuthPda, percProg, mc, _, progId, hparse,
    hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, UInt64.le_iff_toNat_le.mp hreq, ?_,
    hreq_14, run⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

theorem amm_exit_split_req {input : Ptr} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (run : handleRequestVaultAmmExit input s = .ok () t) :
    ∃ (n : UInt64) (v pfl auth mp amm : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (bump : UInt8) (u : SvmState),
      Input.parseIxOnly input s = .ok (n, v, ix, pid) s ∧
      v.nextCursor s = .ok pfl s ∧ pfl.nextCursor s = .ok auth s ∧
      auth.nextCursor s = .ok mp s ∧ mp.nextCursor s = .ok amm s ∧
      5 ≤ n.toNat ∧ (∀ a ∈ [v, pfl, auth, mp, amm], s.readU8 a = ABI.nonDupMarker) ∧
      accOwner s amm = accKey s mp ∧ SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 8 ∧ u.cpiHandler = s.cpiHandler ∧
      cpiVaultAmmExit mp amm pfl auth v.keyPtr bump 3 u = .ok () t := by
  unfold handleRequestVaultAmmExit at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup]
  have mdMeta := MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv
  refine ⟨n, vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx, _, progId, _, s₁, hparse,
    hcursor, hcursor_1, hcursor_2, hcursor_3, UInt64.le_iff_toNat_le.mp hreq, ?_,
    hreq_15.trans hreq_9.symm, hframe, hstack, mdMeta.2.2.2.2.2.2.2, run⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  all_goals assumption

theorem amm_exit_split_can {input : Ptr} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (run : handleCancelVaultAmmExit input s = .ok () t) :
    ∃ (n : UInt64) (v pfl auth mp amm : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (bump : UInt8) (u : SvmState),
      Input.parseIxOnly input s = .ok (n, v, ix, pid) s ∧
      v.nextCursor s = .ok pfl s ∧ pfl.nextCursor s = .ok auth s ∧
      auth.nextCursor s = .ok mp s ∧ mp.nextCursor s = .ok amm s ∧
      5 ≤ n.toNat ∧ (∀ a ∈ [v, pfl, auth, mp, amm], s.readU8 a = ABI.nonDupMarker) ∧
      accOwner s amm = accKey s mp ∧ SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 8 ∧ u.cpiHandler = s.cpiHandler ∧
      cpiVaultAmmExit mp amm pfl auth v.keyPtr bump 4 u = .ok () t := by
  unfold handleCancelVaultAmmExit at run
  svm_symexec +split run using [checkPvVault, PercolatorVault.requireNonDup]
  · refine ⟨n, vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx, _, progId, _, s, hparse,
      hcursor, hcursor_1, hcursor_2, hcursor_3, UInt64.le_iff_toNat_le.mp hreq, ?_,
      hreq_15.trans hreq_9.symm, .refl _ _, .refl _ _, rfl, run⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  · have mdMeta := MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv
    refine ⟨n, vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx, _, progId, _, s₁, hparse,
      hcursor, hcursor_1, hcursor_2, hcursor_3, UInt64.le_iff_toNat_le.mp hreq, ?_,
      hreq_15.trans hreq_9.symm, hframe, hstack, mdMeta.2.2.2.2.2.2.2, run⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals assumption

end Percolator.Verify.TypedSameSlotPoolVaultCpiSplits

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultCpiSplits."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultCpiSplits.matcher_split
#print axioms Percolator.Verify.TypedSameSlotPoolVaultCpiSplits.amm_exit_split_req
#print axioms Percolator.Verify.TypedSameSlotPoolVaultCpiSplits.amm_exit_split_can
