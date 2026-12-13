import Percolator.Verify.TypedRewardDbOp4Dust
import Percolator.Verify.TypedRewardDbOp4PayBranch

/-!
Exact state-effect and frame specification (`closeThen_spec`) for `closeThen` in `op4`
(`handleClaimQuote`).
-/
namespace Percolator.Verify.TypedRewardDbOp4Close

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardDbOp4Tail
open Percolator.Verify.TypedRewardDbOp4Dust
open Percolator.Verify.TypedRewardDbOp4PayBranch

private theorem add_const {p c : UInt64} {n : Nat} (hc : c.toNat = n)
    (hnw : p.toNat + n < 2 ^ 64) : (p + c).toNat = p.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

/-- Exact state-effect and frame specification for `closeThen`, separating it cleanly from `k`. -/
theorem closeThen_spec {cfg ep rc bd : AccountView} {totBids bidAmt payout : UInt64}
    {k : SolanaM Unit} {s u : SvmState}
    (cfgNW : cfg.dataPtr.toNat + 400 < 2 ^ 64)
    (epNW : ep.dataPtr.toNat + 112 < 2 ^ 64)
    (rcNW : rc.toNat + 88 + 120 < 2 ^ 64) (bdNW : bd.toNat + 88 < 2 ^ 64)
    (hD_rc : rc.dataPtr.toNat = rc.toNat + 88)
    (dCE : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (dCR : spansDisjoint cfg.dataPtr 400 rc 208)
    (dCB : spansDisjoint cfg.dataPtr 400 bd 88)
    (dER : spansDisjoint ep.dataPtr 112 rc 208)
    (dEB : spansDisjoint ep.dataPtr 112 bd 88)
    (dRB : spansDisjoint rc 208 bd 88)
    (run : closeThen cfg ep rc bd totBids bidAmt payout k s = .ok () u) :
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
  have h120 : (120 : UInt64).toNat = 120 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have dCE' := dCE
  have dCR' := dCR
  have dER' := dER
  unfold spansDisjoint at dCE dCR dCB dER dEB dRB
  have hRc72 : (rc + ABI.accLamportsOffset).toNat = rc.toNat + 72 := add_const (n := 72) rfl (by omega)
  have hBd72 : (bd + ABI.accLamportsOffset).toNat = bd.toNat + 72 := add_const (n := 72) rfl (by omega)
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
  unfold closeThen at run
  obtain ⟨_, r0, hZero, run⟩ := SymExec.step_bind run
  obtain ⟨hSp1, hHd1, hPr1, hMem1⟩ := zeroWords_inv (BidOff.size >>> 3).toNat _ _ _ _ _ rfl hZero
  have hMem1' : ∀ x : Ptr, ¬ inSpan rc.dataPtr 120 x → r0.mem x = s.mem x := by
    intro x hx
    apply hMem1 (by
      change rc.dataPtr.toNat + 0 + 8 * 15 < 2 ^ 64
      omega) x
    change ¬ inSpan (rc.dataPtr + 0) 120 x
    rw [UInt64.add_zero]
    exact hx
  svm_symexec run 10
  have hR4Out : ∀ x : Ptr, ¬ CloseFootprint cfg ep rc bd x → r0₄.mem x = s.mem x := by
    intro x hx
    rw [hr0₄, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx (Or.inr (Or.inr (Or.inr
        (Or.inl (by
          unfold inSpan at hin ⊢
          omega)))))),
      hr0₃, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx (Or.inr (Or.inl hin))),
      hr0₂, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx (Or.inr (Or.inr (Or.inl hin)))),
      hr0₁, mem_writeU32_out _ _ _ _ (by
        change (rc.dataPtr + 0).toNat + 4 ≤ 2 ^ 64
        rw [UInt64.add_zero]
        omega) (fun hin => hx (Or.inl (by
        unfold inSpan at hin ⊢
        change (rc.dataPtr + 0).toNat ≤ x.toNat ∧ x.toNat < (rc.dataPtr + 0).toNat + 4 at hin
        rw [UInt64.add_zero] at hin
        omega)))]
    exact hMem1' x (fun hin => hx (Or.inl hin))
  have hR3Eq (p : Ptr) (np : Nat) (hp : p.toNat = np) (hnw : np + 8 ≤ 2 ^ 64)
      (hOut : (np + 8 ≤ rc.toNat ∨ rc.toNat + 208 ≤ np) ∧
        (np + 8 ≤ bd.toNat ∨ bd.toNat + 88 ≤ np)) :
      r0₃.readU64 p = s.readU64 p := by
    apply readU64_eq_of_mem_agree (by omega)
    intro x hx
    unfold inSpanNat at hx
    rw [hr0₃, mem_writeU64_outside_span _ _ _ _ (by omega) (by
        unfold inSpan
        omega),
      hr0₂, mem_writeU64_outside_span _ _ _ _ (by omega) (by
        unfold inSpan
        omega),
      hr0₁, mem_writeU32_out _ _ _ _ (by
        change (rc.dataPtr + 0).toNat + 4 ≤ 2 ^ 64
        rw [UInt64.add_zero]
        omega) (by
        unfold inSpan
        change ¬ ((rc.dataPtr + 0).toNat ≤ x.toNat ∧ x.toNat < (rc.dataPtr + 0).toNat + 4)
        rw [UInt64.add_zero]
        omega)]
    exact hMem1' x (by
      unfold inSpan
      omega)
  have hCB3 : r0₃.readU64 (ep.dataPtr + EpochOff.claimedBids) =
      s.readU64 (ep.dataPtr + EpochOff.claimedBids) := hR3Eq _ _ hEp104 (by omega) ⟨by omega, by omega⟩
  have hNewCB : (r0₃.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt).toNat =
      (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat := by
    have h1 := u64_add_toNat_noWrap hadd_1
    rw [hCB3] at h1 ⊢
    exact h1
  have hR4Meta : r0₄.stackSp = s.stackSp ∧ r0₄.cpiHandler = s.cpiHandler ∧
      r0₄.callerSlotPrivileges = s.callerSlotPrivileges := by
    rw [hr0₄, hr0₃, hr0₂, hr0₁]
    exact ⟨hSp1, hHd1, hPr1⟩
  have hR4Mg : r0₄.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED := by
    have h1 : r0₄.readU32 (rc.dataPtr + BidOff.magic) = r0₁.readU32 (rc.dataPtr + BidOff.magic) := by
      apply readU32_eq_of_mem_agree (by
        change (rc.dataPtr + 0).toNat + 4 ≤ 2 ^ 64
        rw [UInt64.add_zero]
        omega)
      intro x hx
      unfold inSpanNat at hx
      change (rc.dataPtr + 0).toNat ≤ x.toNat ∧ x.toNat < (rc.dataPtr + 0).toNat + 4 at hx
      rw [UInt64.add_zero] at hx
      rw [hr0₄, mem_writeU64_outside_span _ _ _ _ (by omega) (by
          unfold inSpan
          omega),
        hr0₃, mem_writeU64_outside_span _ _ _ _ (by omega) (by
          unfold inSpan
          omega),
        hr0₂, mem_writeU64_outside_span _ _ _ _ (by omega) (by
          unfold inSpan
          omega)]
    rw [h1, hr0₁, readU32_writeU32_same]
  have hR4Disj (p : Ptr) (np : Nat) (hp : p.toNat = np) (hnw : np + 8 ≤ 2 ^ 64)
      (hNotCB : np + 8 ≤ ep.dataPtr.toNat + 104 ∨ ep.dataPtr.toNat + 112 ≤ np)
      (hOut : (np + 8 ≤ rc.toNat ∨ rc.toNat + 208 ≤ np) ∧
        (np + 8 ≤ bd.toNat ∨ bd.toNat + 88 ≤ np)) :
      r0₄.readU64 p = s.readU64 p := by
    rw [hr0₄, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
      unfold spansDisjoint
      omega)]
    exact hR3Eq p np hp hnw hOut
  have hR4Qp := hR4Disj _ _ hEp72 (by omega) (by omega) ⟨by omega, by omega⟩
  have hR4Cq := hR4Disj _ _ hEp96 (by omega) (by omega) ⟨by omega, by omega⟩
  have hR4Pend := hR4Disj _ _ hC376 (by omega) (by omega) ⟨by omega, by omega⟩
  have hR4Roll := hR4Disj _ _ hC368 (by omega) (by omega) ⟨by omega, by omega⟩
  have hR4Cb : (r0₄.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat =
      (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat := by
    rw [hr0₄, SvmState.readU64_writeU64_same]
    exact hNewCB
  obtain ⟨m, run, hMid⟩ := payBranch_spec cfgNW epNW rcNW hD_rc dCE' dCR' dER'
    hR4Meta.1 hR4Meta.2.1 hR4Meta.2.2 hR4Out hR4Mg hR4Qp hR4Cb hR4Cq hR4Pend hR4Roll run
  exact dustStep_spec cfgNW epNW rcNW hD_rc dCE' dCR' dER' hMid hNewCB run

end Percolator.Verify.TypedRewardDbOp4Close

#print axioms Percolator.Verify.TypedRewardDbOp4Close.closeThen_spec
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp4Close."
