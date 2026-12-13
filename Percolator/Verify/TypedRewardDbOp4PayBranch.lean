import Percolator.Verify.TypedRewardDbOp4Tail

/-!
Optional `payout > 0` accounting branch (`payBranch_spec`) for `closeThen` in `op4`
(`handleClaimQuote`).
-/
namespace Percolator.Verify.TypedRewardDbOp4PayBranch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardDbOp4Tail

private theorem add_const {p c : UInt64} {n : Nat} (hc : c.toNat = n)
    (hnw : p.toNat + n < 2 ^ 64) : (p + c).toNat = p.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

/-- Optional `payout > 0` accounting branch of `closeThen`, updating `CloseMid`. -/
theorem payBranch_spec {cfg ep rc bd : AccountView} {bidAmt payout : UInt64}
    {k : SolanaM Unit} {s r4 u : SvmState}
    (cfgNW : cfg.dataPtr.toNat + 400 < 2 ^ 64)
    (epNW : ep.dataPtr.toNat + 112 < 2 ^ 64)
    (rcNW : rc.toNat + 88 + 120 < 2 ^ 64)
    (hD_rc : rc.dataPtr.toNat = rc.toNat + 88)
    (dCE : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (dCR : spansDisjoint cfg.dataPtr 400 rc 208)
    (dER : spansDisjoint ep.dataPtr 112 rc 208)
    (hSp : r4.stackSp = s.stackSp) (hHd : r4.cpiHandler = s.cpiHandler)
    (hPr : r4.callerSlotPrivileges = s.callerSlotPrivileges)
    (hOut : ∀ x : Ptr, ¬ CloseFootprint cfg ep rc bd x → r4.mem x = s.mem x)
    (hMg : r4.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED)
    (hQp : r4.readU64 (ep.dataPtr + EpochOff.quotePaid) = s.readU64 (ep.dataPtr + EpochOff.quotePaid))
    (hCb : (r4.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat =
      (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat)
    (hCq : r4.readU64 (ep.dataPtr + EpochOff.claimedQuote) =
      s.readU64 (ep.dataPtr + EpochOff.claimedQuote))
    (hPend : r4.readU64 (cfg.dataPtr + RewOff.pendingClaims) =
      s.readU64 (cfg.dataPtr + RewOff.pendingClaims))
    (hRoll : r4.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
      s.readU64 (cfg.dataPtr + RewOff.rolloverQuote))
    (run : (do
      if payout > 0 then
        let newClaimed ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.claimedQuote) payout
        let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
        SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
        storeU64 ep.dataPtr EpochOff.claimedQuote newClaimed
        let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) payout
          Err.arithmeticOverflow
        storeU64 cfg.dataPtr RewOff.pendingClaims newPend
      k) r4 = .ok () u) :
    ∃ m : SvmState, k m = .ok () u ∧ CloseMid cfg ep rc bd bidAmt payout s m := by
  have h400 : (400 : UInt64).toNat = 400 := rfl
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have h208 : (208 : UInt64).toNat = 208 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  unfold spansDisjoint at dCE dCR dER
  have hEp72 : (ep.dataPtr + EpochOff.quotePaid).toNat = ep.dataPtr.toNat + 72 :=
    add_const (n := 72) rfl (by omega)
  have hEp96 : (ep.dataPtr + EpochOff.claimedQuote).toNat = ep.dataPtr.toNat + 96 :=
    add_const (n := 96) rfl (by omega)
  have hEp96' : (ep.dataPtr + 96).toNat = ep.dataPtr.toNat + 96 := hEp96
  have hEp104 : (ep.dataPtr + EpochOff.claimedBids).toNat = ep.dataPtr.toNat + 104 :=
    add_const (n := 104) rfl (by omega)
  have hC368 : (cfg.dataPtr + RewOff.rolloverQuote).toNat = cfg.dataPtr.toNat + 368 :=
    add_const (n := 368) rfl (by omega)
  have hC368' : (cfg.dataPtr + 368).toNat = cfg.dataPtr.toNat + 368 := hC368
  have hC376 : (cfg.dataPtr + RewOff.pendingClaims).toNat = cfg.dataPtr.toNat + 376 :=
    add_const (n := 376) rfl (by omega)
  rcases (do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨hPay0, run⟩
  · svm_symexec run 7
    obtain ⟨_, r4₂, hStP, run⟩ := SymExec.step_bind run
    have hr4₂ : r4₂ = r4₁.writeU64 (cfg.dataPtr + RewOff.pendingClaims)
        (r4₁.readU64 (cfg.dataPtr + RewOff.pendingClaims) - payout) := by
      unfold storeU64 rawStoreU64 at hStP
      cases hStP
      rfl
    have hCqAdd := u64_add_toNat_noWrap hadd
    have hPendSub := u64_sub_toNat_noWrap hsub
    have hPendLe := UInt64.le_iff_toNat_le.mp hsub
    have hPendPre : r4₁.readU64 (cfg.dataPtr + RewOff.pendingClaims) =
        s.readU64 (cfg.dataPtr + RewOff.pendingClaims) := by
      rw [hr4₁, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega), hPend]
    have hMeta : r4₂.stackSp = s.stackSp ∧ r4₂.cpiHandler = s.cpiHandler ∧
        r4₂.callerSlotPrivileges = s.callerSlotPrivileges := by
      rw [hr4₂, hr4₁]
      exact ⟨hSp, hHd, hPr⟩
    refine ⟨r4₂, run, hMeta.1, hMeta.2.1, hMeta.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hr4₂, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx (Or.inr (Or.inr (Or.inr
          (Or.inr (by
            unfold inSpan at hin ⊢
            omega)))))),
        hr4₁, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx (Or.inr (Or.inr (Or.inr
          (Or.inl (by
            unfold inSpan at hin ⊢
            omega))))))]
      exact hOut x hx
    · have h1 : r4₂.readU32 (rc.dataPtr + BidOff.magic) = r4.readU32 (rc.dataPtr + BidOff.magic) := by
        apply readU32_eq_of_mem_agree (by
          change (rc.dataPtr + 0).toNat + 4 ≤ 2 ^ 64
          rw [UInt64.add_zero]
          omega)
        intro x hx
        unfold inSpanNat at hx
        change (rc.dataPtr + 0).toNat ≤ x.toNat ∧ x.toNat < (rc.dataPtr + 0).toNat + 4 at hx
        rw [UInt64.add_zero] at hx
        rw [hr4₂, mem_writeU64_outside_span _ _ _ _ (by omega) (by
            unfold inSpan
            omega),
          hr4₁, mem_writeU64_outside_span _ _ _ _ (by omega) (by
            unfold inSpan
            omega)]
      exact h1.trans hMg
    · rw [hr4₂, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega), hr4₁, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega), hQp]
    · rw [hr4₂, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega), hr4₁, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega)]
      exact hCb
    · rw [hr4₂, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega), hr4₁, SvmState.readU64_writeU64_same, hCqAdd, hCq]
    · rw [hr4₂, SvmState.readU64_writeU64_same, hPendSub, hPendPre]
      rw [hPendPre] at hPendLe
      omega
    · rw [hr4₂, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega), hr4₁, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega), hRoll]
  · have hP0 : payout.toNat = 0 := by
      have hle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPay0)
      exact Nat.le_antisymm hle (Nat.zero_le _)
    refine ⟨r4, run, hSp, hHd, hPr, hOut, hMg, hQp, hCb, ?_, ?_, hRoll⟩
    · rw [hCq, hP0, Nat.add_zero]
    · rw [hPend, hP0, Nat.add_zero]

end Percolator.Verify.TypedRewardDbOp4PayBranch

#print axioms Percolator.Verify.TypedRewardDbOp4PayBranch.payBranch_spec
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp4PayBranch."
