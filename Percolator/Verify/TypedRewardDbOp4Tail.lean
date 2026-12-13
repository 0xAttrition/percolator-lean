import Percolator.Verify.TypedRewardDbOp3Tail

/-!
`closeThen` / `payEnd` continuation decomposition, `paySplit`, `zeroWords_inv`, and the first
half (`closeStep1_spec`) of `closeThen` for `op4` (`handleClaimQuote`).
-/
namespace Percolator.Verify.TypedRewardDbOp4Tail

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardDbFrame

/-- State-effect half of `handleClaimQuote` followed by continuation `k`. -/
def closeThen (cfg ep rc bd : AccountView)
    (totBids bidAmt payout : UInt64) (k : SolanaM Unit) : SolanaM Unit := do
  CPI.zeroWords rc.dataPtr 0 (BidOff.size >>> 3)
  storeU32 rc.dataPtr BidOff.magic MAGIC_CLOSED
  let recLam ← rc.lamports
  let bidLam ← bd.lamports
  bd.setLamports (← checkedAdd64 bidLam recLam)
  rc.setLamports 0
  let newClaimedBids ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.claimedBids) bidAmt
  SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
  storeU64 ep.dataPtr EpochOff.claimedBids newClaimedBids
  if payout > 0 then
    let newClaimed ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.claimedQuote) payout
    let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
    SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
    storeU64 ep.dataPtr EpochOff.claimedQuote newClaimed
    let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) payout
      Err.arithmeticOverflow
    storeU64 cfg.dataPtr RewOff.pendingClaims newPend
  if totBids > 0 && newClaimedBids == totBids then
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
  k

/-- CPI payout + event log suffix of `handleClaimQuote`. -/
def payEnd (cfg ep au qv dt qm tp : AccountView) (epId bidAmt payout : UInt64) : SolanaM Unit := do
  if payout > 0 then
    let qDec ← loadU8 cfg.dataPtr RewOff.quoteDecimals
    let bump ← loadU8 cfg.dataPtr RewOff.pdaBump
    CPI.tokenTransferCheckedSigned tp qv qm dt au payout qDec TAG_REW_AUTH cfg.keyPtr bump
  log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 ep.dataPtr EpochOff.claimedQuote)

/-- Splits `payEnd` into `payout = 0` (no memory writes) vs `payout > 0` (`tokenTransferCheckedSigned`). -/
theorem paySplit {cfg ep au qv dt qm tp : AccountView} {id bid pay : UInt64} {s u : SvmState}
    (ok : payEnd cfg ep au qv dt qm tp id bid pay s = .ok () u) :
    (pay = 0 ∧ u.mem = s.mem) ∨
    (0 < pay ∧ ∃ z, CPI.tokenTransferCheckedSigned tp qv qm dt au pay
      (s.readU8 (cfg.dataPtr + RewOff.quoteDecimals)) TAG_REW_AUTH cfg.keyPtr
      (s.readU8 (cfg.dataPtr + RewOff.pdaBump)) s = .ok () z ∧ u.mem = z.mem) := by
  unfold payEnd at ok
  rcases (do_ite_ok_iff ..).mp ok with ⟨pos, ok⟩ | ⟨neg, ok⟩
  · svm_symexec ok 2
    obtain ⟨_, z, call, ok⟩ := SymExec.step_bind ok
    svm_symexec ok
    exact Or.inr ⟨pos, z, call, by svm_pres_close⟩
  · svm_symexec ok
    have hle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp neg)
    exact Or.inl ⟨UInt64.toNat_inj.mp (Nat.le_antisymm hle (Nat.zero_le _)), by svm_pres_close⟩

/-- Tight write predicate for `closeThen`. -/
def CloseFootprint (cfg ep rc bd : AccountView) (x : Ptr) : Prop :=
  inSpan rc.dataPtr 120 x ∨
  inSpan (rc + ABI.accLamportsOffset) 8 x ∨
  inSpan (bd + ABI.accLamportsOffset) 8 x ∨
  inSpan (ep.dataPtr + 96) 16 x ∨
  inSpan (cfg.dataPtr + 368) 16 x

/-- `CPI.zeroWords` preserves `stackSp`, `cpiHandler`, `callerSlotPrivileges`, and memory outside
its zeroed byte range. -/
theorem zeroWords_inv (k : Nat) :
    ∀ (n p o : UInt64) (x y : SvmState), n.toNat = k →
      CPI.zeroWords p o n x = .ok () y →
      y.stackSp = x.stackSp ∧ y.cpiHandler = x.cpiHandler ∧
        y.callerSlotPrivileges = x.callerSlotPrivileges ∧
        (p.toNat + o.toNat + 8 * k < 2 ^ 64 →
          ∀ a : Ptr, ¬ inSpan (p + o) (UInt64.ofNat (8 * k)) a → y.mem a = x.mem a) := by
  induction k with
  | zero =>
    intro n p o x y hn h
    have h0 : n = 0 := UInt64.toNat_inj.mp (by
      rw [hn]
      rfl)
    unfold CPI.zeroWords at h
    rw [h0] at h
    cases h
    exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro n p o x y hn h
    have hne : (n == 0) = false := by
      cases hq : (n == 0) with
      | false => rfl
      | true =>
        have h0 : n = 0 := eq_of_beq hq
        rw [h0] at hn
        have : (0 : UInt64).toNat = 0 := rfl
        omega
    unfold CPI.zeroWords at h
    split at h
    · rename_i htr
      rw [hne] at htr
      exact absurd htr (by decide)
    · obtain ⟨_, m, hs, hrest⟩ := (bind_ok_iff ..).mp h
      unfold storeU64 rawStoreU64 at hs
      cases hs
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hsub : (n - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
        omega
      obtain ⟨hSp, hHd, hPr, hMem⟩ := ih (n - 1) p (o + 8) (x.writeU64 (p + o) 0) y hsub hrest
      refine ⟨hSp, hHd, hPr, fun hnw a ha => ?_⟩
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have ho8 : (o + 8).toNat = o.toNat + 8 := by
        rw [u64_add_toNat_noWrap (by omega), h8]
      have hpo : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
      have hpo8 : (p + (o + 8)).toNat = p.toNat + o.toNat + 8 := by
        rw [u64_add_toNat_noWrap (by omega), ho8]
        omega
      have hW1 : (UInt64.ofNat (8 * (k + 1))).toNat = 8 * (k + 1) := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hW2 : (UInt64.ofNat (8 * k)).toNat = 8 * k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hNot2 : ¬ inSpan (p + (o + 8)) (UInt64.ofNat (8 * k)) a := by
        intro hin
        apply ha
        unfold inSpan at hin ⊢
        omega
      have hNot1 : ¬ inSpan (p + o) 8 a := by
        intro hin
        apply ha
        unfold inSpan at hin ⊢
        omega
      have hA1 := hMem (by omega) a hNot2
      rw [hA1, mem_writeU64_outside_span _ _ _ _ (by omega) hNot1]

/-- Midpoint invariant of `closeThen`, right before the final-receipt dust-sweep branch. -/
structure CloseMid (cfg ep rc bd : AccountView) (bidAmt payout : UInt64)
    (s m : SvmState) : Prop where
  sp : m.stackSp = s.stackSp
  hand : m.cpiHandler = s.cpiHandler
  priv : m.callerSlotPrivileges = s.callerSlotPrivileges
  mem : ∀ x : Ptr, ¬ CloseFootprint cfg ep rc bd x → m.mem x = s.mem x
  mg : m.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED
  qp : m.readU64 (ep.dataPtr + EpochOff.quotePaid) = s.readU64 (ep.dataPtr + EpochOff.quotePaid)
  cb : (m.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat =
    (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat
  cq : (m.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
    (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat
  pend : (m.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + payout.toNat =
    (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat
  roll : m.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
    s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)

/-- `writeU32` outside its 4-byte span preserves memory. -/
theorem mem_writeU32_out (s : SvmState) (p : Ptr) (v : UInt32) (x : Ptr)
    (hnw : p.toNat + 4 ≤ 2 ^ 64) (hout : ¬ inSpan p 4 x) :
    (s.writeU32 p v).mem x = s.mem x := by
  have hNe (i : Nat) (hi : i < 4) : (x == p + UInt64.ofNat i) = false := by
    cases hq : (x == p + UInt64.ofNat i) with
    | false => rfl
    | true =>
      have hEq : x = p + UInt64.ofNat i := eq_of_beq hq
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have hI : (UInt64.ofNat i).toNat = i := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hP : (p + UInt64.ofNat i).toNat = p.toNat + i := by
        rw [u64_add_toNat_noWrap (by omega), hI]
      exact False.elim (hout (by
        unfold inSpan
        rw [hEq, hP]
        omega))
  have hNe0 : (x == p) = false := by
    have := hNe 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at this
    exact this
  have hNe1 : (x == p + 1) = false := hNe 1 (by decide)
  have hNe2 : (x == p + 2) = false := hNe 2 (by decide)
  have hNe3 : (x == p + 3) = false := hNe 3 (by decide)
  have hNe3' : (x == p + 2 + 1) = false := by
    have hEq : p + 2 + 1 = p + 3 := by
      rw [u64_add_assoc]
      rfl
    rw [hEq]
    exact hNe3
  unfold SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp [hNe0, hNe1, hNe2, hNe3']

end Percolator.Verify.TypedRewardDbOp4Tail

#print axioms Percolator.Verify.TypedRewardDbOp4Tail.paySplit
#print axioms Percolator.Verify.TypedRewardDbOp4Tail.zeroWords_inv
#print axioms Percolator.Verify.TypedRewardDbOp4Tail.mem_writeU32_out
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp4Tail."
