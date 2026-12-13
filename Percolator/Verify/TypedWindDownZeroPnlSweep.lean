import Percolator.Verify.TypedWindDownMulti

/-! `sweepResolvedDust` constructive lemmas for zero-PnL `ResolveMarket` (Issue #135). -/

namespace Percolator.Verify.TypedWindDownZeroPnlSweep

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto
open ChainLiveness TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete
open TypedWindDownMulti TypedGeneralLiveness

/-- Preconditions for `sweepResolvedDust` when `ResolveMarket` runs with `totalPosPnl = 0`:
    either authorities are set and dust fits in insurance, or all sweepable pools are zero
    (e.g. an empty wind-down market, needing no authority or headroom assumptions at all). -/
def ZeroPnlResolveOk (D : Dex) (M : Market) : Prop :=
  (M.insuranceAuth ≠ Pubkey.zero ∧ M.bufferAuth ≠ Pubkey.zero ∧
    M.realizedPool.toNat ≤ D.totalResidual.toNat ∧
    M.insurance.toNat + M.realizedPool.toNat < 2 ^ 64 ∧
    D.totalInsurance.toNat + M.realizedPool.toNat < 2 ^ 64) ∨
  (M.realizedPool = 0 ∧ M.insurance = 0 ∧ M.buffer = 0)

theorem struct_frame_span {p : Ptr} {sa sb : SvmState} {W : Ptr → Prop} {sz off wd : UInt64}
    (hsp : SpanValid p sz) (fit : off.toNat + wd.toNat ≤ sz.toNat) (hw : StructMemWrites p [⟨off, wd⟩] sa sb)
    (sub : ∀ x, inSpan p sz x → W x) : MemStackOr sa sb W :=
  MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact sub _ (hsp.inSpan_sub fit hx)) hw

private theorem pz_false {q : Ptr} {t : SvmState} (h : readPubkey t q ≠ Pubkey.zero) :
    Core.Kernels.pubkeyIsZero q t = .ok false t := by
  simpa [h] using pubkeyIsZero_eq q t

private theorem u64_zero_of_not_pos {x : UInt64} (h : ¬ x > 0) : x = 0 := by
  apply UInt64.toNat_inj.mp
  have h0 : ¬ 0 < x.toNat := fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)
  rw [UInt64.toNat_zero]
  omega

theorem sweep_zero_pnl_empty {d m : Ptr} {s : SvmState} {D : Dex} {M : Market}
    (dspan : SpanValid d Dex.size) (mspan : SpanValid m Market.size)
    (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hP : M.totalPosPnl = 0) (hSt : M.status = STATUS_RESOLVED)
    (hPool : M.realizedPool = 0) (hIns : M.insurance = 0) (hBuf : M.buffer = 0) :
    ∃ s', Core.Kernels.sweepResolvedDust d m s = .ok () s' ∧
      Dex.read s' d = D ∧ Market.read s' m = { M with insFronted := 0 } ∧
      MemStackOr s s' (inSpan m Market.size) := by
  let s1 := s.writeU64 (m + Market.insFrontedOff) 0
  obtain ⟨rd1, w1⟩ := Market.read_after_set_insFronted m 0 s s1 mspan rfl
  have mf1 : MemStackOr s s1 (inSpan m Market.size) := struct_frame_span mspan (by decide) w1 fun _ h => h
  have hD1 : Dex.read s1 d = D :=
    (Dex.read_eq_of_memStackOr dspan mf1 (fun _ hx hy => disj _ hx hy)).trans hD
  have hM1 : Market.read s1 m = { M with insFronted := 0 } := rd1.trans (hM ▸ rfl)
  refine ⟨s1, ?_, hD1, hM1, mf1⟩
  unfold Core.Kernels.sweepResolvedDust
  refine bind_step (fieldRun Market.totalPosPnl hM) ?_
  rw [hP, ite_eq_left (by decide)]
  refine bind_step (pubkeyIsZero_eq _ _) (bind_step (pubkeyIsZero_eq _ _)
    (bind_step (fieldRun Market.realizedPool hM) ?_))
  rw [hPool, ite_eq_right (by decide)]
  refine bind_step (fieldRun Market.status hM) ?_
  rw [hSt, ite_eq_left (by decide)]
  refine bind_step rfl ?_
  generalize (decide (readPubkey s (Market.ptr_insuranceAuth m) = Pubkey.zero)) = b1
  generalize (decide (readPubkey s (Market.ptr_rewardRecipient m) = Pubkey.zero)) = b2
  have hBufStep : (do
      let __do_lift ← Core.Kernels.pubkeyIsZero (Market.ptr_bufferAuth m)
      have hasBufAuth : Bool := !__do_lift
      if (!hasBufAuth) = true then do
        let orphanBuf ← Market.get_buffer m
        if orphanBuf > 0 then
          if (!b2) = true then do
            Market.set_buffer m 0
            let _ ← Dex.sub_totalBuffer d orphanBuf
            let _ ← Market.add_rewardAccrued m orphanBuf
            let _ ← Dex.add_totalRewards d orphanBuf
            pure ()
          else if (!b1) = true then do
            Market.set_buffer m 0
            let _ ← Dex.sub_totalBuffer d orphanBuf
            let _ ← Market.add_insurance m orphanBuf
            let _ ← Dex.add_totalInsurance d orphanBuf
            pure ()
          else pure ()
        else pure ()
      else pure ()) s1 = .ok () s1 := by
    refine bind_step (pubkeyIsZero_eq _ _) ?_
    generalize (decide (readPubkey s1 (Market.ptr_bufferAuth m) = Pubkey.zero)) = b3
    cases b3
    · simp
    · simp only [Bool.not_true, Bool.not_false, ↓reduceIte]
      refine bind_step (fieldRun Market.buffer hM1) ?_
      dsimp only
      rw [hBuf, ite_eq_right (by decide)]
      rfl
  cases b1
  · simp only [Bool.not_false, Bool.not_true, Bool.false_and, ↓reduceIte]
    exact hBufStep
  · cases b2
    · simp only [Bool.not_true, Bool.not_false, Bool.and_self, ↓reduceIte]
      refine bind_step (fieldRun Market.insurance hM1) ?_
      dsimp only
      rw [hIns, ite_eq_right (by decide)]
      exact hBufStep
    · simp only [Bool.not_true, Bool.and_false]
      exact hBufStep

theorem sweep_zero_pnl_auth {d m : Ptr} {s : SvmState} {D : Dex} {M : Market}
    (dspan : SpanValid d Dex.size) (mspan : SpanValid m Market.size)
    (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hP : M.totalPosPnl = 0) (hSt : M.status = STATUS_RESOLVED)
    (hIA : M.insuranceAuth ≠ Pubkey.zero) (hBA : M.bufferAuth ≠ Pubkey.zero)
    (hRes : M.realizedPool.toNat ≤ D.totalResidual.toNat)
    (hIns : M.insurance.toNat + M.realizedPool.toNat < 2 ^ 64)
    (hTI : D.totalInsurance.toNat + M.realizedPool.toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.sweepResolvedDust d m s = .ok () s' ∧
      Dex.read s' d =
        { D with
          totalResidual := D.totalResidual - M.realizedPool
          totalInsurance := D.totalInsurance + M.realizedPool } ∧
      Market.read s' m =
        { M with
          realizedPool := 0
          insurance := M.insurance + M.realizedPool
          insFronted := 0 } ∧
      MemStackOr s s' (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
  by_cases hpos : M.realizedPool > 0
  · let s1 := s.writeU64 (m + Market.realizedPoolOff) 0
    obtain ⟨rd1, w1⟩ := Market.read_after_set_realizedPool m 0 s s1 mspan rfl
    have mf1 : MemStackOr s s1 (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) :=
      struct_frame_span mspan (by decide) w1 fun _ hx => Or.inr hx
    have hD1 : Dex.read s1 d = D :=
      (Dex.read_eq_of_memStackOr dspan (struct_frame_span mspan (by decide) w1 fun _ hx => hx)
        (fun _ hx hy => disj _ hx hy)).trans hD
    have hM1 : Market.read s1 m = { M with realizedPool := 0 } := rd1.trans (hM ▸ rfl)
    obtain ⟨r2, s2, hk2⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
      (off := Dex.totalResidualOff) (delta := M.realizedPool) (s := s1) (by rwa [← hD1] at hRes)
    obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ dspan hk2
    have mf2 : MemStackOr s1 s2 (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) :=
      struct_frame_span dspan (by decide) w2 fun _ hx => Or.inl hx
    have hD2 : Dex.read s2 d = { D with totalResidual := D.totalResidual - M.realizedPool } :=
      rd2.trans (hD1 ▸ rfl)
    have hM2 : Market.read s2 m = { M with realizedPool := 0 } :=
      (Market.read_eq_of_memStackOr mspan (struct_frame_span dspan (by decide) w2 fun _ hx => hx)
        (fun _ hx hy => disj _ hy hx)).trans hM1
    obtain ⟨r3, s3, hk3⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m)
      (off := Market.insuranceOff) (delta := M.realizedPool) (s := s2)
      (by
        change (Market.read s2 m).insurance.toNat + M.realizedPool.toNat < 2 ^ 64
        rw [hM2]
        exact hIns)
    obtain ⟨rd3, -, -, -, w3⟩ := Market.read_after_add_insurance _ _ _ _ _ mspan hk3
    have mf3 : MemStackOr s2 s3 (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) :=
      struct_frame_span mspan (by decide) w3 fun _ hx => Or.inr hx
    have hD3 : Dex.read s3 d = { D with totalResidual := D.totalResidual - M.realizedPool } :=
      (Dex.read_eq_of_memStackOr dspan (struct_frame_span mspan (by decide) w3 fun _ hx => hx)
        (fun _ hx hy => disj _ hx hy)).trans hD2
    have hM3 : Market.read s3 m = { M with realizedPool := 0, insurance := M.insurance + M.realizedPool } :=
      rd3.trans (hM2 ▸ rfl)
    obtain ⟨r4, s4, hk4⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d)
      (off := Dex.totalInsuranceOff) (delta := M.realizedPool) (s := s3)
      (by
        change (Dex.read s3 d).totalInsurance.toNat + M.realizedPool.toNat < 2 ^ 64
        rw [hD3]
        exact hTI)
    obtain ⟨rd4, -, -, -, w4⟩ := Dex.read_after_add_totalInsurance _ _ _ _ _ dspan hk4
    have mf4 : MemStackOr s3 s4 (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) :=
      struct_frame_span dspan (by decide) w4 fun _ hx => Or.inl hx
    have hD4 : Dex.read s4 d =
        { D with
          totalResidual := D.totalResidual - M.realizedPool
          totalInsurance := D.totalInsurance + M.realizedPool } := rd4.trans (hD3 ▸ rfl)
    have hM4 : Market.read s4 m = { M with realizedPool := 0, insurance := M.insurance + M.realizedPool } :=
      (Market.read_eq_of_memStackOr mspan (struct_frame_span dspan (by decide) w4 fun _ hx => hx)
        (fun _ hx hy => disj _ hy hx)).trans hM3
    let s5 := s4.writeU64 (m + Market.insFrontedOff) 0
    obtain ⟨rd5, w5⟩ := Market.read_after_set_insFronted m 0 s4 s5 mspan rfl
    have mf5 : MemStackOr s4 s5 (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) :=
      struct_frame_span mspan (by decide) w5 fun _ hx => Or.inr hx
    have hD5 : Dex.read s5 d =
        { D with
          totalResidual := D.totalResidual - M.realizedPool
          totalInsurance := D.totalInsurance + M.realizedPool } :=
      (Dex.read_eq_of_memStackOr dspan (struct_frame_span mspan (by decide) w5 fun _ hx => hx)
        (fun _ hx hy => disj _ hx hy)).trans hD4
    have hM5 : Market.read s5 m =
        { M with
          realizedPool := 0
          insurance := M.insurance + M.realizedPool
          insFronted := 0 } := rd5.trans (hM4 ▸ rfl)
    refine ⟨s5, ?_, hD5, hM5, ((mf1.trans_same mf2).trans_same mf3).trans_same (mf4.trans_same mf5)⟩
    unfold Core.Kernels.sweepResolvedDust
    refine bind_step (fieldRun Market.totalPosPnl hM) ?_
    rw [hP, ite_eq_left (by decide)]
    refine bind_step (pz_false fun h => hIA ((congrArg Market.insuranceAuth hM).symm.trans h))
      (bind_step (pubkeyIsZero_eq _ _) (bind_step (fieldRun Market.realizedPool hM) ?_))
    rw [ite_eq_left hpos]
    refine bind_step rfl (bind_step hk2 ?_)
    simp only [Bool.not_false, ↓reduceIte]
    refine bind_step hk3 (bind_step hk4 (bind_step (fieldRun Market.status hM4) ?_))
    dsimp only
    rw [hSt, ite_eq_left (by decide)]
    refine bind_step rfl ?_
    rw [ite_eq_right (by simp)]
    refine bind_step (pz_false fun h => hBA ((congrArg Market.bufferAuth hM5).symm.trans h)) ?_
    rw [ite_eq_right (by simp)]
    rfl
  · have h0 : M.realizedPool = 0 := u64_zero_of_not_pos hpos
    let s1 := s.writeU64 (m + Market.insFrontedOff) 0
    obtain ⟨rd1, w1⟩ := Market.read_after_set_insFronted m 0 s s1 mspan rfl
    have mf1 : MemStackOr s s1 (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) :=
      struct_frame_span mspan (by decide) w1 fun _ hx => Or.inr hx
    have hD1 : Dex.read s1 d = D :=
      (Dex.read_eq_of_memStackOr dspan (struct_frame_span mspan (by decide) w1 fun _ hx => hx)
        (fun _ hx hy => disj _ hx hy)).trans hD
    have hM1 : Market.read s1 m = { M with insFronted := 0 } := rd1.trans (hM ▸ rfl)
    refine ⟨s1, ?_, ?_, ?_, mf1⟩
    · unfold Core.Kernels.sweepResolvedDust
      refine bind_step (fieldRun Market.totalPosPnl hM) ?_
      rw [hP, ite_eq_left (by decide)]
      refine bind_step (pz_false fun h => hIA ((congrArg Market.insuranceAuth hM).symm.trans h))
        (bind_step (pubkeyIsZero_eq _ _) (bind_step (fieldRun Market.realizedPool hM) ?_))
      rw [ite_eq_right hpos]
      refine bind_step (fieldRun Market.status hM) ?_
      rw [hSt, ite_eq_left (by decide)]
      refine bind_step rfl ?_
      rw [ite_eq_right (by simp)]
      refine bind_step (pz_false fun h => hBA ((congrArg Market.bufferAuth hM1).symm.trans h)) ?_
      rw [ite_eq_right (by simp)]
      rfl
    · rw [hD1, h0]
      simp
    · rw [hM1, h0]
      cases M
      simp

#print axioms sweep_zero_pnl_empty
#print axioms sweep_zero_pnl_auth

end Percolator.Verify.TypedWindDownZeroPnlSweep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownZeroPnlSweep."
