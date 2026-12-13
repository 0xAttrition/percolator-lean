import Percolator.Verify.TypedRewardDbLocal

/-!
Tight memory write frame and field postconditions for `startEpochStores` and `startEpochTail`
at `pulled = 0`.
-/
namespace Percolator.Verify.TypedRewardDbOp1Tail

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardFullTrace

private theorem pubkeyCopy_read {dst src : Ptr} {s t : SvmState}
    (hDisj : spansDisjoint dst 32 src 32)
    (hd : dst.toNat + 32 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64)
    (run : pubkeyCopy dst src s = .ok () t) :
    readPubkey t dst = readPubkey s src := by
  have heq := (pubkeyCopy_ok_iff dst src s t hDisj hd hs).mp run
  rw [heq]
  exact readPubkey_writePubkey_same s dst (readPubkey s src) hd

theorem startEpochStores_tight {s t : SvmState} {cfg ep : AccountView}
    {slot endSlot newId pot roll virt : UInt64}
    (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (cfgKeyValid : SpanValid cfg.keyPtr 32) (epKeyValid : SpanValid ep.keyPtr 32)
    (separate : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (disjCK : spansDisjoint ep.dataPtr 112 cfg.keyPtr 32)
    (disjEK1 : spansDisjoint cfg.dataPtr 400 ep.keyPtr 32)
    (disjEK2 : spansDisjoint ep.dataPtr 112 ep.keyPtr 32)
    (run : startEpochStores cfg ep slot endSlot newId pot roll virt s = .ok () t) :
    MemStackOr s t (fun x => inSpan (cfg.dataPtr + 296) 80 x ∨ inSpan ep.dataPtr 112 x) ∧
    t.readU32 (ep.dataPtr + EpochOff.magic) = MAGIC_EPOCH ∧
    readPubkey t (ep.dataPtr + EpochOff.cfg) = readPubkey s cfg.keyPtr ∧
    readPubkey t (cfg.dataPtr + RewOff.activeEpochAcc) = readPubkey s ep.keyPtr := by
  unfold startEpochStores at run
  svm_symexec run
  have hCfgSpan : (cfg.dataPtr + 296).toNat + 80 ≤ 2 ^ 64 := by
    have := cfgValid.2
    have h400 : (400 : UInt64).toNat = 400 := rfl
    have h296 : (296 : UInt64).toNat = 296 := rfl
    rw [u64_add_toNat_noWrap (by omega), h296]
    omega
  have hFrame : MemStackOr s t (fun x => inSpan (cfg.dataPtr + 296) 80 x ∨ inSpan ep.dataPtr 112 x) := by
    svm_pres_close
  have hMagic : t.readU32 (ep.dataPtr + EpochOff.magic) = MAGIC_EPOCH := by
    svm_pres_close
  have hEpCfg1 : readPubkey s₄ (ep.dataPtr + EpochOff.cfg) = readPubkey s₃ cfg.keyPtr := by
    have h1 := epValid.field_noWrap (off := EpochOff.cfg) (w := 32) (by decide)
    apply pubkeyCopy_read _ h1.2.1 (Nat.le_of_lt cfgKeyValid.2) hcopy
    unfold spansDisjoint at disjCK ⊢
    have h112 : (112 : UInt64).toNat = 112 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h8 : (EpochOff.cfg : UInt64).toNat = 8 := rfl
    rw [h1.1, h8]
    omega
  have hEpCfg0 : readPubkey s₃ cfg.keyPtr = readPubkey s cfg.keyPtr := by svm_pres_close
  have hEpCfgT : readPubkey t (ep.dataPtr + EpochOff.cfg) = readPubkey s₄ (ep.dataPtr + EpochOff.cfg) := by
    svm_pres_close
  have hAct1 : readPubkey s₁₀ (cfg.dataPtr + RewOff.activeEpochAcc) = readPubkey s₉ ep.keyPtr := by
    have h1 := cfgValid.field_noWrap (off := RewOff.activeEpochAcc) (w := 32) (by decide)
    apply pubkeyCopy_read _ h1.2.1 (Nat.le_of_lt epKeyValid.2) hcopy_1
    unfold spansDisjoint at disjEK1 ⊢
    have h400 : (400 : UInt64).toNat = 400 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h296 : (RewOff.activeEpochAcc : UInt64).toNat = 296 := rfl
    rw [h1.1, h296]
    omega
  have hAct0 : readPubkey s₉ ep.keyPtr = readPubkey s ep.keyPtr := by svm_pres_close
  have hActT : readPubkey t (cfg.dataPtr + RewOff.activeEpochAcc) =
      readPubkey s₁₀ (cfg.dataPtr + RewOff.activeEpochAcc) := by svm_pres_close
  exact ⟨hFrame, hMagic, hEpCfgT.trans (hEpCfg1.trans hEpCfg0), hActT.trans (hAct1.trans hAct0)⟩

theorem startEpochTail_tight {s t : SvmState} {cfg ep : AccountView}
    {terminal : Bool}
    (room : StackRoom s 57)
    (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (cfgKeyValid : SpanValid cfg.keyPtr 32) (epKeyValid : SpanValid ep.keyPtr 32)
    (separate : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (disjCK : spansDisjoint ep.dataPtr 112 cfg.keyPtr 32)
    (disjEK1 : spansDisjoint cfg.dataPtr 400 ep.keyPtr 32)
    (disjEK2 : spansDisjoint ep.dataPtr 112 ep.keyPtr 32)
    (run : startEpochTail cfg ep terminal 0 s = .ok () t) :
    MemStackOr s t (fun x => inSpan (cfg.dataPtr + 296) 80 x ∨ inSpan ep.dataPtr 112 x) ∧
    t.readU32 (ep.dataPtr + EpochOff.magic) = MAGIC_EPOCH ∧
    readPubkey t (ep.dataPtr + EpochOff.cfg) = readPubkey s cfg.keyPtr ∧
    readPubkey t (cfg.dataPtr + RewOff.activeEpochAcc) = readPubkey s ep.keyPtr ∧
    (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat +
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat ∧
    readEpoch t ep [] =
      ⟨(t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat, 0,
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat, 0, 0, 0, []⟩ ∧
    t.readU8 (ep.dataPtr + EpochOff.settled) = 0 := by
  have hacc := startEpochTail_capped_accounting cfgValid epValid separate run
  obtain ⟨cap, _, virt, _, hPot, hRoll, hEp, hFlag⟩ := hacc
  have hPotLe : (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat ≤
      (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat := by
    rw [hPot]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hle := Nat.min_le_left
      ((s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + (0 : UInt64).toNat)
      (if (terminal &&
          (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + 0 <
              s.readU64 (cfg.dataPtr + RewOff.minBatchQuote) ||
            s.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + 0 == 1))
        then (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + (0 : UInt64).toNat
        else cap.toNat)
    omega
  have hCons : (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat +
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat := by
    rw [hRoll]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    omega
  have hEpEq : readEpoch t ep [] =
      ⟨(t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat, 0,
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat, 0, 0, 0, []⟩ := by
    have hv : (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat = virt.toNat :=
      congrArg Epoch.virtBids hEp
    rw [hv]
    exact hEp
  unfold startEpochTail at run
  svm_symexec run
  obtain ⟨cap', afterCap, capRun, run⟩ := SymExec.step_bind run
  obtain ⟨capFrame, capStack⟩ := maxEpochPot_frame (room.mono (by decide)) capRun
  rcases (do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨_, run⟩
  all_goals
    obtain ⟨virt', afterVirt, virtRun, run⟩ := SymExec.step_bind run
    have capRoom : StackRoom afterCap 49 := by
      have := room.1
      have := room.2
      unfold StackStep at capStack
      exact ⟨by omega, by omega⟩
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp virtRun
    svm_symexec run
    obtain ⟨slot, afterClock, clockRun, run⟩ := SymExec.step_bind run
    obtain ⟨clockFrame, clockStack⟩ := getSlot_frame (capRoom.mono (by decide)) clockRun
    svm_symexec run 3
    obtain ⟨fr, mg, ec, ac⟩ := startEpochStores_tight cfgValid epValid cfgKeyValid epKeyValid
      separate disjCK disjEK1 disjEK2 run
    have hCK : readPubkey afterClock cfg.keyPtr = readPubkey s cfg.keyPtr := by svm_pres_close
    have hEK : readPubkey afterClock ep.keyPtr = readPubkey s ep.keyPtr := by svm_pres_close
    exact ⟨by svm_pres_close, mg, ec.trans hCK, ac.trans hEK, hCons, hEpEq, hFlag⟩
  · obtain ⟨virtFrame, virtStack⟩ := computeVirtBids_frame (capRoom.mono (by decide)) virtRun
    have virtRoom : StackRoom afterVirt 41 := by
      have := capRoom.1
      have := capRoom.2
      unfold StackStep at virtStack
      exact ⟨by omega, by omega⟩
    svm_symexec run
    obtain ⟨slot, afterClock, clockRun, run⟩ := SymExec.step_bind run
    obtain ⟨clockFrame, clockStack⟩ := getSlot_frame virtRoom clockRun
    svm_symexec run 3
    obtain ⟨fr, mg, ec, ac⟩ := startEpochStores_tight cfgValid epValid cfgKeyValid epKeyValid
      separate disjCK disjEK1 disjEK2 run
    have hCK : readPubkey afterClock cfg.keyPtr = readPubkey s cfg.keyPtr := by svm_pres_close
    have hEK : readPubkey afterClock ep.keyPtr = readPubkey s ep.keyPtr := by svm_pres_close
    exact ⟨by svm_pres_close, mg, ec.trans hCK, ac.trans hEK, hCons, hEpEq, hFlag⟩

end Percolator.Verify.TypedRewardDbOp1Tail

#print axioms Percolator.Verify.TypedRewardDbOp1Tail.startEpochStores_tight
#print axioms Percolator.Verify.TypedRewardDbOp1Tail.startEpochTail_tight
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp1Tail."
