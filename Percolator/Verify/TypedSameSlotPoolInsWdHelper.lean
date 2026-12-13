import Percolator.Verify.TypedSameSlotPoolInsWdCpi

/-!
Pre-CPI symbolic-execution helpers and field-readback lemma for
`InsuranceModule` Op 2 (`Withdraw`) same-slot proofs for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsWdHelper

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedShareLedgerInsWithdraw
open MathSpecs
open WireAuto.CpiBufAuto (inAccMem)

def WdCfgEq (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs

theorem wd_mulDiv_linked (a b d q : UInt64) (s t : SvmState)
    (h : Math.mulDiv64 a b d s = .ok q t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  rcases MathSpecs.mulDiv64_state_eq a b d q s t h with rfl | rfl
  all_goals rfl

private theorem wd_getClock_linked {s t : SvmState} {slot : UInt64}
    (room : 41 ≤ s.stackSp.toNat) (run : LeanSVM.getClockSlot s = .ok slot t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold LeanSVM.getClockSlot LeanSVM.getClock at run
  svm_symexec run using [sysGetClock]
  all_goals try exact Nat.le_trans (by decide) room
  unfold sysGetClock at hclock
  split at hclock
  · cases hclock
    rw [hs₁]
    rfl
  · split at hclock
    · cases hclock
    · cases hclock
      rw [hs₁]
      rfl

private theorem ins_getClock_eq (r : UInt64) (s s' : SvmState)
    (h : InsuranceModule.getClockSlot s = .ok r s') : LeanSVM.getClockSlot s = .ok r s' := by
  unfold InsuranceModule.getClockSlot at h
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using h

theorem wd_ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, WdCfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧
      f s.slot u = .ok r t :=
  let ⟨v, u, hc, hf⟩ := (bind_ok_iff ..).mp run
  let ⟨w, hw, hF, hS, hn⟩ := AgaveAuto.step_getClockSlot room
    ((bind_ok_iff ..).mpr ⟨v, u, ins_getClock_eq v s u hc, hf⟩)
  ⟨w, ⟨SvmMetaPres.getClockSlot.cpiHandler hw, wd_getClock_linked room hw⟩, hF, hS, hn⟩

theorem wd_exitCap_run {β : Type} {rData : Ptr} {delay burn : UInt64} {f : UInt64 → SolanaM β}
    {r : β} {s t : SvmState} (room : StackRoom s 49)
    (run : (exitCapLimit rData delay burn >>= f) s = .ok r t) :
    ∃ c u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 48 ∧ WdCfgEq s u ∧
      (inAccMem rData InsRecOff.size.toNat → 0 < delay.toNat →
        0 < (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        burn.toNat ≤ (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (rData + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat) ∧
      f c u = .ok r t := by
  unfold exitCapLimit at run
  svm_symexec +split run using [wd_ins_clock]
  · refine ⟨_, _, hframe, hstack,
      ⟨(mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2.trans hgetClockSlot.1,
        (wd_mulDiv_linked _ _ _ _ _ _ hmulDiv).trans hgetClockSlot.2⟩,
      fun _ _ => ⟨hmulDiv_1, UInt64.le_iff_toNat_le.mp hreq_1, UInt64.le_iff_toNat_le.mp hreq_2⟩,
      run⟩
  · exact ⟨_, _, .refl _ _, .refl _ _, ⟨rfl, rfl⟩,
      fun _ hGt => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hc, run⟩

theorem wd_readLiveCash {β : Type} {c : Bool} {m off : Ptr} {f : UInt64 → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (if c = true then loadU64 m off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if c = true then s.readU64 (m + off) else 0) s = .ok r s' := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at h ⊢
    exact h
  · simp only [↓reduceIte] at h ⊢
    exact SvmPeel.bind_loadU64_ok h

theorem wd_cooldown {s s' : SvmState} {rData : Ptr} {cd : UInt64} {f : SolanaM Unit}
    (room : 41 ≤ s.stackSp.toNat) (h : (do
      if cd > 0 then
        let curSlot ← InsuranceModule.getClockSlot
        let depSlot ← loadU64 rData InsRecOff.lastDepositSlot
        let unlockSlot ← checkedAdd64 depSlot cd
        SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive
      f) s = .ok () s') :
    ∃ u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧ WdCfgEq s u ∧
      (0 < cd.toNat → (u.readU64 (rData + InsRecOff.lastDepositSlot)).toNat + cd.toNat ≤ s.slot.toNat) ∧
      f u = .ok () s' := by
  svm_symexec +split h using [wd_ins_clock]
  · exact ⟨s₁, hframe, hstack, hgetClockSlot,
      fun _ => u64_add_toNat_noWrap hadd ▸ UInt64.le_iff_toNat_le.mp hreq, h⟩
  · exact ⟨s, .refl _ _, .refl _ _, ⟨rfl, rfl⟩,
      fun hp => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hp) hc, h⟩

theorem wd_commitExitQueue_step {β : Type} {receipt : Ptr} {delay burn cap : UInt64}
    {f : Unit → SolanaM β} {r : β} {s t : SvmState}
    (run : (commitExitQueue receipt delay burn cap >>= f) s = .ok r t) :
    ∃ u, u.cpiHandler = s.cpiHandler ∧ u.linkedCalleeProgs = s.linkedCalleeProgs ∧
      SymExec.SymFrame (SymExec.WSpan (receipt + InsRecOff.pendingWithdrawShares) 40) s u ∧
      MathSpecs.StackStep s u 0 ∧
      (SpanValid receipt InsRecOff.size →
        u.readU64 (receipt + InsRecOff.pendingWithdrawShares) =
          if delay > 0 then s.readU64 (receipt + InsRecOff.pendingWithdrawShares) - burn
          else s.readU64 (receipt + InsRecOff.pendingWithdrawShares)) ∧
      f () u = .ok r t := by
  obtain ⟨res, u, queue, tail⟩ := (bind_ok_iff ..).mp run
  cases res
  refine ⟨u, ?_, ?_, ?_, ?_, fun valid => (ins_commitExitQueue_effect valid queue).2.1, tail⟩
  · unfold commitExitQueue at queue
    svm_symexec +split queue
    all_goals svm_pres_close
  · unfold commitExitQueue at queue
    svm_symexec +split queue
    all_goals svm_pres_close
  · unfold commitExitQueue at queue
    svm_symexec +split queue
    all_goals svm_pres_close
  · have eq : u.stackSp = s.stackSp := by
      unfold commitExitQueue at queue
      svm_symexec +split queue
      all_goals svm_pres_close
    unfold MathSpecs.StackStep
    rw [eq]
    exact ⟨by omega, Nat.le_refl _⟩

theorem wd_peek_readonly {input : Ptr} {s t : SvmState} {kind : UInt8}
    (run : InsuranceModule.peekPoolKind input s = .ok kind t) : t = s := by
  unfold InsuranceModule.peekPoolKind at run
  svm_symexec run
  split at run
  · svm_symexec run
    exact hpost
  · cases run
    rfl

theorem wd_field_readbacks {s cool priced s₃ s₄ s₅ written : SvmState}
    {p r : Ptr} {burn minimum : UInt64}
    (poolSpan : SpanValid p InsPoolOff.size) (recSpan : SpanValid r InsRecOff.size)
    (separate : spansDisjoint p InsPoolOff.size r InsRecOff.size)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (preCool : SymExec.SymFrame (fun _ => False) s cool)
    (prePrice : SymExec.SymFrame (fun _ => False) s priced)
    (storeShares : s₃ = priced.writeU64 (r + InsRecOff.shares)
      (s.readU64 (r + InsRecOff.shares) - burn))
    (storeMinimum : s₄ = s₃.writeU64 (r + InsRecOff.minShares) minimum)
    (storeTotal : s₅ = s₄.writeU64 (p + InsPoolOff.totalShares)
      (s.readU64 (p + InsPoolOff.totalShares) - burn))
    (queueFrame : SymExec.SymFrame (SymExec.WSpan (r + InsRecOff.pendingWithdrawShares) 40) s₅ written)
    (pending : written.readU64 (r + InsRecOff.pendingWithdrawShares) =
      if cool.readU64 (p + InsPoolOff.withdrawDelaySlots) > 0 then
        s₅.readU64 (r + InsRecOff.pendingWithdrawShares) - burn
      else s₅.readU64 (r + InsRecOff.pendingWithdrawShares)) :
    cool.readU64 (p + InsPoolOff.withdrawDelaySlots) = s.readU64 (p + InsPoolOff.withdrawDelaySlots) ∧
      cool.readU64 (r + InsRecOff.lastDepositSlot) = s.readU64 (r + InsRecOff.lastDepositSlot) ∧
      written.readU64 (r + InsRecOff.shares) = s.readU64 (r + InsRecOff.shares) - burn ∧
      written.readU64 (p + InsPoolOff.cooldownSlots) = s.readU64 (p + InsPoolOff.cooldownSlots) ∧
      written.readU64 (p + InsPoolOff.withdrawDelaySlots) = s.readU64 (p + InsPoolOff.withdrawDelaySlots) ∧
      written.readU8 (p + InsPoolOff.poolKind) = s.readU8 (p + InsPoolOff.poolKind) ∧
      written.readU32 (p + InsPoolOff.magic) = s.readU32 (p + InsPoolOff.magic) ∧
      written.readU32 (r + InsRecOff.magic) = s.readU32 (r + InsRecOff.magic) ∧
      readPubkey written (r + InsRecOff.pool) = readPubkey s (r + InsRecOff.pool) ∧
      readPubkey written (r + InsRecOff.owner) = readPubkey s (r + InsRecOff.owner) ∧
      written.readU64 (r + InsRecOff.pendingWithdrawShares) =
        if s.readU64 (p + InsPoolOff.withdrawDelaySlots) > 0 then
          s.readU64 (r + InsRecOff.pendingWithdrawShares) - burn
        else s.readU64 (r + InsRecOff.pendingWithdrawShares) := by
  have oldDelay : cool.readU64 (p + InsPoolOff.withdrawDelaySlots) =
      s.readU64 (p + InsPoolOff.withdrawDelaySlots) := by svm_pres_close
  have oldLast : cool.readU64 (r + InsRecOff.lastDepositSlot) =
      s.readU64 (r + InsRecOff.lastDepositSlot) := by svm_pres_close
  have beforePending : s₅.readU64 (r + InsRecOff.pendingWithdrawShares) =
      s.readU64 (r + InsRecOff.pendingWithdrawShares) := by svm_pres_close
  refine ⟨oldDelay, oldLast, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · svm_pres_close
  · simpa only [oldDelay, beforePending] using pending

theorem wd_ix_amount {pid : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {instruction : ByteArray}
    {hCpi : VerifyCpiHandler} {initial : SvmState} {a : InsLiquidityAccounts}
    (bounds : AgaveTxBounds c metas signers instruction)
    (initialEq : serializeTxWithCpi c metas signers instruction pid hCpi = initial)
    (admission : InsLiquidityAdmission a ACC_MEM_LO initial) :
    initial.readU64 (a.ix.ptr + 1) = byteArrayReadU64 instruction 1 := by
  subst initial
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers instruction pid hCpi bounds
  have parsedEq := (SvmStep.ok.inj (valid.parseIxOnly_valid.symm.trans admission.parsed.1)).1
  have sliceEq := congrArg (fun r => r.2.2.1) parsedEq
  change _ = a.ix at sliceEq
  have fits := admission.parsed.2.2.1
  rw [← sliceEq] at fits ⊢
  have length : 9 ≤ instruction.size := by
    change 9 ≤ (UInt64.ofNat instruction.size).toNat at fits
    rw [UInt64.toNat_ofNat'] at fits
    exact Nat.le_trans fits (Nat.mod_le _ _)
  change (serializeTx c metas signers instruction pid).readU64
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat 1) = _
  exact serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _) length

theorem wd_mkt_of_pos {P : Prop} [Decidable P] {burn live cap v total : UInt64}
    (hmd : live.toNat = burn.toNat * (if P then v else 0).toNat / total.toNat)
    (hpos : (if live ≤ cap then live else cap) > 0) : P := by
  by_cases h : P
  · exact h
  · exfalso
    have hlp0 : live.toNat = 0 := by
      simp only [h, ite_false, UInt64.toNat_zero, Nat.mul_zero, Nat.zero_div] at hmd
      exact hmd
    have hp := UInt64.lt_iff_toNat_lt.mp hpos
    split at hp
    · omega
    · rename_i hgt
      have : ¬ live.toNat ≤ cap.toNat := fun hle => hgt (UInt64.le_iff_toNat_le.mpr hle)
      omega

theorem wd_effect_frame {s priced s₃ s₄ s₅ written : SvmState}
    {p r : Ptr} {burn minimum : UInt64}
    (poolSpan : SpanValid p InsPoolOff.size) (recSpan : SpanValid r InsRecOff.size)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (prePrice : SymExec.SymFrame (fun _ => False) s priced)
    (storeShares : s₃ = priced.writeU64 (r + InsRecOff.shares)
      (s.readU64 (r + InsRecOff.shares) - burn))
    (storeMinimum : s₄ = s₃.writeU64 (r + InsRecOff.minShares) minimum)
    (storeTotal : s₅ = s₄.writeU64 (p + InsPoolOff.totalShares)
      (s.readU64 (p + InsPoolOff.totalShares) - burn))
    (queueFrame : SymExec.SymFrame (SymExec.WSpan (r + InsRecOff.pendingWithdrawShares) 40) s₅ written) :
    MemStackOr s written (fun x => inSpan p InsPoolOff.size x ∨ inSpan r InsRecOff.size x) := by
  svm_pres_close

end Percolator.Verify.TypedSameSlotPoolInsWdHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsWdHelper."

#print axioms Percolator.Verify.TypedSameSlotPoolInsWdHelper.wd_exitCap_run
#print axioms Percolator.Verify.TypedSameSlotPoolInsWdHelper.wd_cooldown
#print axioms Percolator.Verify.TypedSameSlotPoolInsWdHelper.wd_field_readbacks
