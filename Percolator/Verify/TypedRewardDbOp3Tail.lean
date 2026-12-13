import Percolator.Verify.TypedRewardDbBurnInv

/-!
Tail and CPI helpers for `op3` (`handleSettleEpoch`) and `op4` (`handleClaimQuote`).
-/
namespace Percolator.Verify.TypedRewardDbOp3Tail

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardDbCpiInv

/-- `nextReserveRateU64` only touches stack memory below `STACK_MEM_HI`. -/
theorem nextReserveRateU64_acc_eq {prevRate Q B Bv v : UInt64} {s t : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : nextReserveRateU64 prevRate Q B Bv s = .ok v t) :
    ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x := by
  have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold nextReserveRateU64 at run
  split at run
  · split at run
    · cases run
      intro _ _
      rfl
    · obtain ⟨q, m, hmd, hret⟩ := SymExec.step_bind run
      cases hret
      rcases mulDiv64_state_eq B POS_SCALE Q q s t hmd with rfl | rfl
      · intro _ _
        rfl
      · intro x hx
        have hSub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
          have : (8 : UInt64).toNat = 8 := rfl
          rw [u64_sub_toNat_noWrap (by omega), this]
        have hNw : (s.stackSp - 8).toNat + 8 ≤ 2 ^ 64 := by
          have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          omega
        exact mem_writeU64_outside_span _ _ _ _ hNw (by
          unfold inSpan
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
  · dsimp only at run
    split at run
    · split at run
      · cases run
        intro _ _
        rfl
      · split at run
        · cases run
          intro _ _
          rfl
        · cases run
          intro _ _
          rfl
    · cases run
      intro _ _
      rfl

private theorem add_const {p c : UInt64} {n : Nat} (hc : c.toNat = n)
    (hnw : p.toNat + n < 2 ^ 64) : (p + c).toNat = p.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

/-- Tight frame and exact postconditions for `settleTail2`. -/
theorem settleTail2_spec {cfg ep : AccountView} {epId qPot tot virt qp : UInt64} {s t : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCfgLo : ACC_MEM_LO.toNat ≤ cfg.dataPtr.toNat)
    (cfgV : SpanValid cfg.dataPtr 400) (epV : SpanValid ep.dataPtr 112)
    (dCE : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (run : settleTail2 cfg ep epId qPot tot virt qp s = .ok () t) :
    qp.toNat ≤ qPot.toNat ∧
    t.mem (ep.dataPtr + EpochOff.settled) = 1 ∧
    t.readU64 (ep.dataPtr + EpochOff.quotePaid) = qp ∧
    t.readU64 (cfg.dataPtr + RewOff.activeQuote) = 0 ∧
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + (qPot.toNat - qp.toNat) ∧
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
      (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      x ≠ ep.dataPtr + EpochOff.settled →
      ¬ inSpan (ep.dataPtr + EpochOff.quotePaid) 8 x →
      ¬ inSpan (cfg.dataPtr + 344) 56 x →
      t.mem x = s.mem x) := by
  unfold settleTail2 at run
  svm_symexec run 2
  obtain ⟨nextR, m, hRate, run⟩ := SymExec.step_bind run
  have hRateMem := nextReserveRateU64_acc_eq hSpLo hSpHi hRate
  svm_symexec run
  have hSubNat := u64_sub_toNat_noWrap hsub
  have hRollAdd := u64_add_toNat_noWrap hadd
  have hPendAdd := u64_add_toNat_noWrap hadd_1
  have hCfgNW : cfg.dataPtr.toNat + 400 < 2 ^ 64 := by
    have := cfgV.2
    have : (400 : UInt64).toNat = 400 := rfl
    omega
  have hEpNW : ep.dataPtr.toNat + 112 < 2 ^ 64 := by
    have := epV.2
    have : (112 : UInt64).toNat = 112 := rfl
    omega
  have hCE : cfg.dataPtr.toNat + 400 ≤ ep.dataPtr.toNat ∨
      ep.dataPtr.toNat + 112 ≤ cfg.dataPtr.toNat := by
    unfold spansDisjoint at dCE
    have : (400 : UInt64).toNat = 400 := rfl
    have : (112 : UInt64).toNat = 112 := rfl
    omega
  have hDisj (a b : UInt64) (na nb : Nat) (ha : a.toNat = na) (hb : b.toNat = nb)
      (h1 : na + 8 ≤ nb ∨ nb + 8 ≤ na) : spansDisjoint a 8 b 8 := by
    unfold spansDisjoint
    have : (8 : UInt64).toNat = 8 := rfl
    omega
  have hEp4 : (ep.dataPtr + EpochOff.settled).toNat = ep.dataPtr.toNat + 4 :=
    add_const (n := 4) rfl (by omega)
  have hEp72 : (ep.dataPtr + EpochOff.quotePaid).toNat = ep.dataPtr.toNat + 72 :=
    add_const (n := 72) rfl (by omega)
  have hC344 : (cfg.dataPtr + 344).toNat = cfg.dataPtr.toNat + 344 :=
    add_const (n := 344) rfl (by omega)
  have hC344' : (cfg.dataPtr + RewOff.reserveRateE6).toNat = cfg.dataPtr.toNat + 344 := hC344
  have hC360 : (cfg.dataPtr + RewOff.activeQuote).toNat = cfg.dataPtr.toNat + 360 :=
    add_const (n := 360) rfl (by omega)
  have hC368 : (cfg.dataPtr + RewOff.rolloverQuote).toNat = cfg.dataPtr.toNat + 368 :=
    add_const (n := 368) rfl (by omega)
  have hC376 : (cfg.dataPtr + RewOff.pendingClaims).toNat = cfg.dataPtr.toNat + 376 :=
    add_const (n := 376) rfl (by omega)
  have hC384 : (cfg.dataPtr + RewOff.totalQuoteSpent).toNat = cfg.dataPtr.toNat + 384 :=
    add_const (n := 384) rfl (by omega)
  have hC392 : (cfg.dataPtr + RewOff.totalTargetBurned).toNat = cfg.dataPtr.toNat + 392 :=
    add_const (n := 392) rfl (by omega)
  have hOut (x : Ptr) (hx4 : x ≠ ep.dataPtr + EpochOff.settled)
      (hx72 : ¬ inSpan (ep.dataPtr + EpochOff.quotePaid) 8 x)
      (hxC : ¬ inSpan (cfg.dataPtr + 344) 56 x) : t.mem x = m.mem x := by
    have hNotC (off : UInt64) (k : Nat) (ho : (cfg.dataPtr + off).toNat = cfg.dataPtr.toNat + k)
        (hk1 : 344 ≤ k) (hk2 : k + 8 ≤ 400) : ¬ inSpan (cfg.dataPtr + off) 8 x := by
      intro hin
      apply hxC
      unfold inSpan at hin ⊢
      have : (8 : UInt64).toNat = 8 := rfl
      have : (56 : UInt64).toNat = 56 := rfl
      omega
    have hLog := congrFun hlog_1 x
    rw [hLog, hm₈,
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC _ 344 hC344' (by decide) (by decide)),
      hm₇, mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC _ 392 hC392 (by decide) (by decide)),
      hm₆, mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC _ 384 hC384 (by decide) (by decide)),
      hm₅, mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC _ 376 hC376 (by decide) (by decide)),
      hm₄, mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC _ 368 hC368 (by decide) (by decide)),
      hm₃, mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC _ 360 hC360 (by decide) (by decide)),
      hm₂, mem_writeU64_outside_span _ _ _ _ (by omega) hx72,
      hm₁]
    unfold SvmState.writeU8
    dsimp only
    rw [ite_eq_right fun h => hx4 (eq_of_beq h)]
  have hPreC (off : UInt64) (k : Nat) (ho : (cfg.dataPtr + off).toNat = cfg.dataPtr.toNat + k)
      (hk : 368 ≤ k ∧ k + 8 ≤ 400) :
      m₃.readU64 (cfg.dataPtr + off) = s.readU64 (cfg.dataPtr + off) := by
    apply readU64_eq_of_mem_agree (by omega)
    intro x hx
    unfold inSpanNat at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNe4 : x ≠ ep.dataPtr + EpochOff.settled := fun hEq => by
      have := congrArg UInt64.toNat hEq
      omega
    rw [hm₃, mem_writeU64_outside_span _ _ _ _ (by omega) (by
      unfold inSpan
      omega), hm₂, mem_writeU64_outside_span _ _ _ _ (by omega) (by
      unfold inSpan
      omega), hm₁]
    unfold SvmState.writeU8
    dsimp only
    rw [ite_eq_right fun h => hNe4 (eq_of_beq h)]
    exact hRateMem x (by omega)
  have hRollPre := hPreC RewOff.rolloverQuote 368 hC368 (by decide)
  have hPendPre := hPreC RewOff.pendingClaims 376 hC376 (by decide)
  refine ⟨UInt64.le_iff_toNat_le.mp hsub, ?_, ?_, ?_, ?_, ?_,
    fun x hx h4 h72 hC => (hOut x h4 h72 hC).trans (hRateMem x hx)⟩
  · have hEq : t.mem (ep.dataPtr + EpochOff.settled) = m₁.mem (ep.dataPtr + EpochOff.settled) := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [congrFun hlog_1 _, hm₈, mem_writeU64_outside_span _ _ _ _ (by omega) (by
        unfold inSpan
        omega), hm₇, mem_writeU64_outside_span _ _ _ _ (by omega) (by
        unfold inSpan
        omega), hm₆, mem_writeU64_outside_span _ _ _ _ (by omega) (by
        unfold inSpan
        omega), hm₅, mem_writeU64_outside_span _ _ _ _ (by omega) (by
        unfold inSpan
        omega), hm₄, mem_writeU64_outside_span _ _ _ _ (by omega) (by
        unfold inSpan
        omega), hm₃, mem_writeU64_outside_span _ _ _ _ (by omega) (by
        unfold inSpan
        omega), hm₂, mem_writeU64_outside_span _ _ _ _ (by omega) (by
        unfold inSpan
        omega)]
    rw [hEq, hm₁]
    unfold SvmState.writeU8
    simp
  · rw [readU64_eq_of_mem_eq (fun _ _ => congrFun hlog_1 _), hm₈,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (hDisj _ _ _ _ hC344' hEp72 (by omega)), hm₇,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (hDisj _ _ _ _ hC392 hEp72 (by omega)), hm₆,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (hDisj _ _ _ _ hC384 hEp72 (by omega)), hm₅,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (hDisj _ _ _ _ hC376 hEp72 (by omega)), hm₄,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (hDisj _ _ _ _ hC368 hEp72 (by omega)), hm₃,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (hDisj _ _ _ _ hC360 hEp72 (by omega)), hm₂, SvmState.readU64_writeU64_same]
  · rw [readU64_eq_of_mem_eq (fun _ _ => congrFun hlog_1 _), hm₈,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (hDisj _ _ _ _ hC344' hC360 (by omega)), hm₇,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (hDisj _ _ _ _ hC392 hC360 (by omega)), hm₆,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (hDisj _ _ _ _ hC384 hC360 (by omega)), hm₅,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (hDisj _ _ _ _ hC376 hC360 (by omega)), hm₄,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (hDisj _ _ _ _ hC368 hC360 (by omega)), hm₃, SvmState.readU64_writeU64_same]
  · have hEq : t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
        m₃.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + (qPot - qp) := by
      rw [readU64_eq_of_mem_eq (fun _ _ => congrFun hlog_1 _), hm₈,
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (hDisj _ _ _ _ hC344' hC368 (by omega)), hm₇,
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (hDisj _ _ _ _ hC392 hC368 (by omega)), hm₆,
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (hDisj _ _ _ _ hC384 hC368 (by omega)), hm₅,
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (hDisj _ _ _ _ hC376 hC368 (by omega)), hm₄, SvmState.readU64_writeU64_same]
    rw [hEq, hRollAdd, hRollPre, hSubNat]
  · have hEq : t.readU64 (cfg.dataPtr + RewOff.pendingClaims) =
        m₃.readU64 (cfg.dataPtr + RewOff.pendingClaims) + qp := by
      rw [readU64_eq_of_mem_eq (fun _ _ => congrFun hlog_1 _), hm₈,
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (hDisj _ _ _ _ hC344' hC376 (by omega)), hm₇,
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (hDisj _ _ _ _ hC392 hC376 (by omega)), hm₆,
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (hDisj _ _ _ _ hC384 hC376 (by omega)), hm₅, SvmState.readU64_writeU64_same]
    rw [hEq, hPendAdd, hPendPre]

/-- Default-handler `tokenTransferCheckedSigned` spec (excludes Token-2022) with tight
non-delegated write footprint, shared by `op3` (`burnMode ≠ 0`) and `op4` (`claimQuote`). -/
theorem transferSigned_default_ok {progId : Pubkey}
    {tok src mint dst auth : AccountView} {amount : UInt64} {dec : UInt8}
    {tagU32 : UInt32} {seedPtr : Ptr} {bump : UInt8} {s t : SvmState}
    (room : StackRoom s 449)
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hTokId : accKey s tok = splTokenProgId ∨ accKey s tok = splToken2022ProgId)
    (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat) (hTokNW : tok.toNat + 88 < 2 ^ 64)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat)
    (hSrcNW : src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat)
    (hDstNW : dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ seedPtr.toNat) (hSeedNW : seedPtr.toNat + 32 < 2 ^ 64)
    (hDistinct : accKey s src ≠ accKey s dst)
    (hSlotsDisj : spansDisjoint src 253 dst 253)
    (hNoDel : s.readU32 (src.dataPtr + 72) = 0)
    (run : CPI.tokenTransferCheckedSigned tok src mint dst auth amount dec tagU32 seedPtr bump s =
      .ok () t) :
    t.stackSp = s.stackSp - 448 ∧
    amount.toNat ≤ (splBalance s src).toNat ∧
    (splBalance s dst).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance t src = splBalance s src - amount ∧
    splBalance t dst = splBalance s dst + amount ∧
    SplTokenSpecs.accCallerWritable s src = true ∧
    SplTokenSpecs.accCallerWritable s dst = true ∧
    accOwner s dst = splTokenProgId ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧
    s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTokenSpecs.SplTransferFootprintTight src dst x → t.mem x = s.mem x) := by
  have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMems : ∀ a ∈ [src, mint, dst, auth], WireAuto.CpiBufAuto.inAccMem a 88 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  rcases hTokId with hSpl | h22
  · have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave progId
    obtain ⟨hSp, _, _, _, hLe, hAdd, hSubS, hAddD, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hWS, hWD, _, _, hTight, _, hDstOwn, hSrcLen, hDstLen, _, _⟩ :=
      SplTokenSpecs.tokenTransferCheckedSigned_general_ok hPol hHand room.1 room.2 hTokLo hTokNW
        hSpl hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hSeedLo hSeedNW
        hDistinct hSlotsDisj run
    exact ⟨hSp, hLe, hAdd, hSubS, hAddD, hWS, hWD, hDstOwn, hSrcLen, hDstLen, hTight hNoDel⟩
  · exact False.elim (tokenTransferCheckedSigned_not_2022 room hTokLo hTokNW hMems hHand h22 run)

end Percolator.Verify.TypedRewardDbOp3Tail

#print axioms Percolator.Verify.TypedRewardDbOp3Tail.nextReserveRateU64_acc_eq
#print axioms Percolator.Verify.TypedRewardDbOp3Tail.settleTail2_spec
#print axioms Percolator.Verify.TypedRewardDbOp3Tail.transferSigned_default_ok
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp3Tail."
