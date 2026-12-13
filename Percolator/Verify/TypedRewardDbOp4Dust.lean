import Percolator.Verify.TypedRewardDbOp4Tail

/-!
Final-receipt dust-sweep step (`dustStep_spec`) for `closeThen` in `op4` (`handleClaimQuote`).
-/
namespace Percolator.Verify.TypedRewardDbOp4Dust

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardDbOp4Tail

private theorem add_const {p c : UInt64} {n : Nat} (hc : c.toNat = n)
    (hnw : p.toNat + n < 2 ^ 64) : (p + c).toNat = p.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

/-- Final-receipt dust-sweep branch of `closeThen`, starting from `CloseMid`. -/
theorem dustStep_spec {cfg ep rc bd : AccountView} {totBids bidAmt payout newCB : UInt64}
    {k : SolanaM Unit} {s m u : SvmState}
    (cfgNW : cfg.dataPtr.toNat + 400 < 2 ^ 64)
    (epNW : ep.dataPtr.toNat + 112 < 2 ^ 64)
    (rcNW : rc.toNat + 88 + 120 < 2 ^ 64)
    (hD_rc : rc.dataPtr.toNat = rc.toNat + 88)
    (dCE : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (dCR : spansDisjoint cfg.dataPtr 400 rc 208)
    (dER : spansDisjoint ep.dataPtr 112 rc 208)
    (hm : CloseMid cfg ep rc bd bidAmt payout s m)
    (hcbEq : newCB.toNat = (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat)
    (run : (do
      if totBids > 0 && newCB == totBids then
        let curClaimedQ ← loadU64 ep.dataPtr EpochOff.claimedQuote
        let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
        let dust ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
        if dust > 0 then
          let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) dust
            Err.arithmeticOverflow
          let newRoll ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.rolloverQuote) dust
          storeU64 cfg.dataPtr RewOff.pendingClaims newPend
          storeU64 cfg.dataPtr RewOff.rolloverQuote newRoll
          storeU64 ep.dataPtr EpochOff.claimedQuote quotePaid
      k) m = .ok () u) :
    ∃ z : SvmState,
      k z = .ok () u ∧
      z.stackSp = s.stackSp ∧ z.cpiHandler = s.cpiHandler ∧
      z.callerSlotPrivileges = s.callerSlotPrivileges ∧
      (∀ x : Ptr, ¬ CloseFootprint cfg ep rc bd x → z.mem x = s.mem x) ∧
      z.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED ∧
      (z.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat =
        (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat ∧
      let dNat := if 0 < totBids.toNat ∧
          (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat then
        ((s.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
          (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat) - payout.toNat else 0
      (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
        (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat + dNat ∧
      (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + payout.toNat + dNat =
        (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat ∧
      (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
        (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + dNat := by
  have h400 : (400 : UInt64).toNat = 400 := rfl
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have h208 : (208 : UInt64).toNat = 208 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  unfold spansDisjoint at dCE dCR dER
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
  rcases (do_ite_ok_iff ..).mp run with ⟨hLast, run⟩ | ⟨hNotLast, run⟩
  · have hCond : 0 < totBids.toNat ∧
        (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat := by
      have h1 := Bool.and_eq_true_iff.mp hLast
      have hPos : 0 < totBids.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true h1.1)
      have hEq : newCB = totBids := eq_of_beq h1.2
      exact ⟨hPos, hcbEq.symm.trans (congrArg UInt64.toNat hEq)⟩
    svm_symexec run 3
    have hSubNat := u64_sub_toNat_noWrap hsub
    have hLeQp : (m.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat ≤
        (m.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat := UInt64.le_iff_toNat_le.mp hsub
    have hDNat : (m.readU64 (ep.dataPtr + EpochOff.quotePaid) -
        m.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
        ((s.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
          (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat) - payout.toNat := by
      have hq := congrArg UInt64.toNat hm.qp
      have hc := hm.cq
      omega
    rcases (do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨hDustZero, run⟩
    · svm_symexec run 7
      have hPendSub := u64_sub_toNat_noWrap hsub_1
      have hRollAdd := u64_add_toNat_noWrap hadd
      have hPendLe := UInt64.le_iff_toNat_le.mp hsub_1
      have hMemOut : ∀ x : Ptr, ¬ CloseFootprint cfg ep rc bd x → m₃.mem x = m.mem x := by
        intro x hx
        rw [hm₃, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx (Or.inr (Or.inr (Or.inr
          (Or.inl (by
            unfold inSpan at hin ⊢
            omega)))))),
          hm₂, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx (Or.inr (Or.inr (Or.inr
            (Or.inr (by
              unfold inSpan at hin ⊢
              omega)))))),
          hm₁, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx (Or.inr (Or.inr (Or.inr
            (Or.inr (by
              unfold inSpan at hin ⊢
              omega))))))]
      have hMg3 : m₃.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED := by
        have h1 : m₃.readU32 (rc.dataPtr + BidOff.magic) = m.readU32 (rc.dataPtr + BidOff.magic) := by
          apply readU32_eq_of_mem_agree (by
            change (rc.dataPtr + 0).toNat + 4 ≤ 2 ^ 64
            rw [UInt64.add_zero]
            omega)
          intro x hx
          unfold inSpanNat at hx
          change (rc.dataPtr + 0).toNat ≤ x.toNat ∧ x.toNat < (rc.dataPtr + 0).toNat + 4 at hx
          rw [UInt64.add_zero] at hx
          rw [hm₃, mem_writeU64_outside_span _ _ _ _ (by omega) (by
            unfold inSpan
            omega), hm₂, mem_writeU64_outside_span _ _ _ _ (by omega) (by
            unfold inSpan
            omega), hm₁, mem_writeU64_outside_span _ _ _ _ (by omega) (by
            unfold inSpan
            omega)]
        exact h1.trans hm.mg
      have hCb3 : m₃.readU64 (ep.dataPtr + EpochOff.claimedBids) =
          m.readU64 (ep.dataPtr + EpochOff.claimedBids) := by
        rw [hm₃, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
          unfold spansDisjoint
          omega), hm₂, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
          unfold spansDisjoint
          omega), hm₁, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
          unfold spansDisjoint
          omega)]
      have hCq3 : m₃.readU64 (ep.dataPtr + EpochOff.claimedQuote) =
          m.readU64 (ep.dataPtr + EpochOff.quotePaid) := by
        rw [hm₃, SvmState.readU64_writeU64_same]
      have hPend3 : m₃.readU64 (cfg.dataPtr + RewOff.pendingClaims) =
          m.readU64 (cfg.dataPtr + RewOff.pendingClaims) -
            (m.readU64 (ep.dataPtr + EpochOff.quotePaid) -
              m.readU64 (ep.dataPtr + EpochOff.claimedQuote)) := by
        rw [hm₃, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
          unfold spansDisjoint
          omega), hm₂, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
          unfold spansDisjoint
          omega), hm₁, SvmState.readU64_writeU64_same]
      have hRoll3 : m₃.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
          m.readU64 (cfg.dataPtr + RewOff.rolloverQuote) +
            (m.readU64 (ep.dataPtr + EpochOff.quotePaid) -
              m.readU64 (ep.dataPtr + EpochOff.claimedQuote)) := by
        rw [hm₃, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
          unfold spansDisjoint
          omega), hm₂, SvmState.readU64_writeU64_same]
      have hMeta3 : m₃.stackSp = m.stackSp ∧ m₃.cpiHandler = m.cpiHandler ∧
          m₃.callerSlotPrivileges = m.callerSlotPrivileges := by
        rw [hm₃, hm₂, hm₁]
        exact ⟨rfl, rfl, rfl⟩
      refine ⟨m₃, run, hMeta3.1.trans hm.sp, hMeta3.2.1.trans hm.hand, hMeta3.2.2.trans hm.priv,
        fun x hx => (hMemOut x hx).trans (hm.mem x hx), hMg3, ?_, ?_, ?_, ?_⟩
      · rw [hCb3]
        exact hm.cb
      · rw [ite_eq_left hCond, hCq3, hm.qp]
        have := hm.cq
        have := congrArg UInt64.toNat hm.qp
        omega
      · rw [ite_eq_left hCond, hPend3, hPendSub]
        have := hm.pend
        omega
      · rw [ite_eq_left hCond, hRoll3, hRollAdd, hm.roll]
        omega
    · have hD0 : (m.readU64 (ep.dataPtr + EpochOff.quotePaid) -
          m.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat = 0 := by
        have hle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hDustZero)
        exact Nat.le_antisymm hle (Nat.zero_le _)
      refine ⟨m, run, hm.sp, hm.hand, hm.priv, hm.mem, hm.mg, hm.cb, ?_, ?_, ?_⟩
      · rw [ite_eq_left hCond]
        have := hm.cq
        omega
      · rw [ite_eq_left hCond]
        have := hm.pend
        omega
      · rw [ite_eq_left hCond, hm.roll]
        omega
  · have hNotCond : ¬ (0 < totBids.toNat ∧
        (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat) := by
      rintro ⟨hPos, hEq⟩
      apply hNotLast
      apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hPos), ?_⟩
      exact beq_iff_eq.mpr (UInt64.toNat_inj.mp (hcbEq.trans hEq))
    refine ⟨m, run, hm.sp, hm.hand, hm.priv, hm.mem, hm.mg, hm.cb, ?_, ?_, ?_⟩
    · rw [ite_eq_right hNotCond, Nat.add_zero]
      exact hm.cq
    · rw [ite_eq_right hNotCond, Nat.add_zero]
      exact hm.pend
    · rw [ite_eq_right hNotCond, Nat.add_zero, hm.roll]

end Percolator.Verify.TypedRewardDbOp4Dust

#print axioms Percolator.Verify.TypedRewardDbOp4Dust.dustStep_spec
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp4Dust."
