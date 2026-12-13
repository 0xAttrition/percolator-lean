import Percolator.Verify.TypedSameSlotPoolInsCpi
import Percolator.Verify.TypedShareLedgerInsDeposit

/-!
Pre-CPI field and CPI-decode helpers for `InsuranceModule` Op 1 (`Deposit`)
same-slot timing and eligibility proofs.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsDepHelper

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.InsuranceModule
open Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedInsCpiForward
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerIns
open WireAuto.CpiBufAuto (inAccMem)

private theorem zeroWords_slot_linked (p o c : UInt64) (n : Nat) (hn : c.toNat = n)
    (s t : SvmState) (run : CPI.zeroWords p o c s = .ok () t) :
    t.slot = s.slot ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  induction n generalizing o c s t with
  | zero =>
      have h0 : (c == 0) = true := beq_iff_eq.mpr (UInt64.toNat_inj.mp hn)
      rw [CPI.zeroWords.eq_def] at run
      simp only [h0, ↓reduceDIte] at run
      cases run
      exact ⟨rfl, rfl⟩
  | succ n ih =>
      have hne : (c == 0) = false := beq_false_of_ne (fun h => by
        rw [h] at hn
        contradiction)
      rw [CPI.zeroWords.eq_def] at run
      simp only [hne, Bool.false_eq_true, ↓reduceDIte] at run
      obtain ⟨_, mid, hs, rest⟩ := (bind_ok_iff ..).mp run
      have hnext : (c - 1).toNat = n := by
        rw [u64_sub_toNat_noWrap (by
          change 1 ≤ c.toNat
          omega)]
        change c.toNat - 1 = n
        omega
      have hm : mid.slot = s.slot ∧ mid.linkedCalleeProgs = s.linkedCalleeProgs := by
        cases hs
        exact ⟨rfl, rfl⟩
      have hr := ih (o + 8) (c - 1) hnext mid t rest
      exact ⟨hr.1.trans hm.1, hr.2.trans hm.2⟩

theorem ins_dep_nav_slot_linked {kind : UInt8} {p : Ptr} {s t : SvmState} {nav : UInt64}
    (room : 8 ≤ s.stackSp.toNat) (run : depositNav kind p s = .ok nav t) :
    t.slot = s.slot ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold depositNav at run
  svm_symexec +split run
  all_goals try exact room
  · rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with rfl | rfl
    all_goals exact ⟨rfl, rfl⟩
  · subst t
    exact ⟨rfl, rfl⟩

theorem ins_dep_price_slot_linked {amount total nav minted newTotal : UInt64} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat)
    (run : (if total == 0 then do
        SolanaM.require (decide (amount > DEAD_INS_SHARES)) PErr.invalidParams
        let nt ← checkedAdd64 nav amount
        pure (amount - DEAD_INS_SHARES, nt)
      else do
        SolanaM.require (decide (nav > 0)) IErr.poolWipedOut
        let m ← Math.mulDiv64 amount total nav
        SolanaM.require (decide (m > 0)) PErr.invalidParams
        let nt ← checkedAdd64 total m
        pure (m, nt)) s = .ok (minted, newTotal) t) :
    t.slot = s.slot ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  svm_symexec +split run
  all_goals try exact room
  · subst t
    exact ⟨rfl, rfl⟩
  · rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with rfl | rfl
    all_goals exact ⟨rfl, rfl⟩

theorem ins_dep_init_extra {a : InsLiquidityAccounts} {s t : SvmState}
    (receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size)
    (init : (if s.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then do
        SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
        CPI.zeroWords a.receipt.dataPtr 0 (InsRecOff.size >>> 3)
        storeU32 a.receipt.dataPtr InsRecOff.magic MAGIC_INS_RECPT
        pubkeyCopy (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr
        pubkeyCopy (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr
      else do
        SolanaM.require (s.readU32 (a.receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT)
          PErr.invalidMagic
        SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr) IErr.poolMismatch
        SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr) PErr.ownerMismatch)
        s = .ok () t) :
    t.slot = s.slot ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs ∧
      t.readU64 (a.receipt.dataPtr + InsRecOff.withdrawUnlockSlot) =
        (if s.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then 0
          else s.readU64 (a.receipt.dataPtr + InsRecOff.withdrawUnlockSlot)) ∧
      (s.readU32 (a.receipt.dataPtr + InsRecOff.magic) ≠ 0 → t = s) := by
  split at init
  · rename_i hfresh
    svm_symexec init
    have hz := zeroWords_slot_linked _ _ _ _ rfl _ _ (by assumption)
    have hzero := zeroWords_span receiptSpan (by decide) (by assumption)
    have hunlockZero := readU64_zero_of_span receiptSpan
      (off := InsRecOff.withdrawUnlockSlot) (by decide) hzero.1
    have hc1 : s₃.slot = s₂.slot ∧ s₃.linkedCalleeProgs = s₂.linkedCalleeProgs := by
      cases hcopy
      exact ⟨rfl, rfl⟩
    have hc2 : t.slot = s₃.slot ∧ t.linkedCalleeProgs = s₃.linkedCalleeProgs := by
      cases hcopy_1
      exact ⟨rfl, rfl⟩
    have hm : s₂.slot = s₁.slot ∧ s₂.linkedCalleeProgs = s₁.linkedCalleeProgs := by
      rw [hs₂]
      exact ⟨rfl, rfl⟩
    refine ⟨hc2.1.trans (hc1.1.trans (hm.1.trans hz.1)),
      hc2.2.trans (hc1.2.trans (hm.2.trans hz.2)), ?_,
      fun hne => False.elim (hne (beq_iff_eq.mp hfresh))⟩
    simp only [hfresh, ite_true]
    rw [← hunlockZero]
    svm_pres_close
  · rename_i hexist
    svm_symexec init
    subst t
    refine ⟨rfl, rfl, ?_, fun _ => rfl⟩
    simp only [hexist, Bool.false_eq_true, ite_false]

private theorem ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (clock : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    (LeanSVM.getClockSlot >>= f) s = .ok r t := by
  unfold InsuranceModule.getClockSlot at clock
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using clock

private theorem sysclock_linked {p rc : UInt64} {s t : SvmState}
    (run : sysGetClock p s = .ok rc t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold sysGetClock at run
  split at run
  · cases run
    rfl
  · split at run
    · cases run
    · cases run
      rfl

theorem ins_dep_writes_fields {a : InsLiquidityAccounts} {initialized written : SvmState}
    {minted newTotal : UInt64} {accs : Ptr}
    (room : MathSpecs.StackRoom initialized 97)
    (poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size)
    (receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size)
    (separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (writes : (do
        let oldShares ← loadU64 a.receipt.dataPtr InsRecOff.shares
        let oldMin ← loadU64 a.receipt.dataPtr InsRecOff.minShares
        let newShares ← checkedAdd64 oldShares minted
        let slot ← InsuranceModule.getClockSlot
        storeU64 a.pool.dataPtr InsPoolOff.totalShares newTotal
        storeU64 a.receipt.dataPtr InsRecOff.shares newShares
        storeU32 a.receipt.dataPtr InsRecOff.lastDepositBucket ((slot >>> 4) &&& 0xFFFFFFFF).toUInt32
        storeU64 a.receipt.dataPtr InsRecOff.lastDepositSlot slot
        storeU64 a.receipt.dataPtr InsRecOff.startSlot slot
        storeU64 a.receipt.dataPtr InsRecOff.minShares
          (if oldShares == 0 then newShares else if oldMin ≤ newShares then oldMin else newShares)
        let accs ← stackAlloc 56
        storeU64 accs 0 a.dex
        storeU64 accs 8 a.market
        storeU64 accs 16 a.owner
        storeU64 accs 24 a.token
        storeU64 accs 32 a.mint
        storeU64 accs 40 a.vault
        storeU64 accs 48 a.tokenProgram
        pure accs) initialized = .ok accs written) :
    written.readU64 (a.receipt.dataPtr + InsRecOff.lastDepositSlot) = initialized.slot ∧
      written.readU64 (a.receipt.dataPtr + InsRecOff.withdrawUnlockSlot) =
        initialized.readU64 (a.receipt.dataPtr + InsRecOff.withdrawUnlockSlot) ∧
      written.readU64 (a.pool.dataPtr + InsPoolOff.cooldownSlots) =
        initialized.readU64 (a.pool.dataPtr + InsPoolOff.cooldownSlots) ∧
      written.readU8 (a.pool.dataPtr + InsPoolOff.poolKind) =
        initialized.readU8 (a.pool.dataPtr + InsPoolOff.poolKind) ∧
      written.readU32 (a.pool.dataPtr + InsPoolOff.magic) =
        initialized.readU32 (a.pool.dataPtr + InsPoolOff.magic) ∧
      readPubkey written (a.receipt.dataPtr + InsRecOff.owner) =
        readPubkey initialized (a.receipt.dataPtr + InsRecOff.owner) := by
  obtain ⟨roomLo, roomHi⟩ := room
  svm_symexec writes using [ins_clock]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals svm_pres_close

theorem ins_dep_writes_table {a : InsLiquidityAccounts} {s t : SvmState}
    {minted newTotal : UInt64} {accs : Ptr}
    (room : MathSpecs.StackRoom s 97)
    (separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (writes : (do
        let oldShares ← loadU64 a.receipt.dataPtr InsRecOff.shares
        let oldMin ← loadU64 a.receipt.dataPtr InsRecOff.minShares
        let newShares ← checkedAdd64 oldShares minted
        let slot ← InsuranceModule.getClockSlot
        storeU64 a.pool.dataPtr InsPoolOff.totalShares newTotal
        storeU64 a.receipt.dataPtr InsRecOff.shares newShares
        storeU32 a.receipt.dataPtr InsRecOff.lastDepositBucket ((slot >>> 4) &&& 0xFFFFFFFF).toUInt32
        storeU64 a.receipt.dataPtr InsRecOff.lastDepositSlot slot
        storeU64 a.receipt.dataPtr InsRecOff.startSlot slot
        storeU64 a.receipt.dataPtr InsRecOff.minShares
          (if oldShares == 0 then newShares else if oldMin ≤ newShares then oldMin else newShares)
        let accs ← stackAlloc 56
        storeU64 accs 0 a.dex
        storeU64 accs 8 a.market
        storeU64 accs 16 a.owner
        storeU64 accs 24 a.token
        storeU64 accs 32 a.mint
        storeU64 accs 40 a.vault
        storeU64 accs 48 a.tokenProgram
        pure accs) s = .ok accs t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs ∧
      (t.readU64 (accs + 0) = a.dex ∧ t.readU64 (accs + 8) = a.market ∧
        t.readU64 (accs + 16) = a.owner ∧ t.readU64 (accs + 24) = a.token ∧
        t.readU64 (accs + 32) = a.mint ∧ t.readU64 (accs + 40) = a.vault ∧
        t.readU64 (accs + 48) = a.tokenProgram) := by
  obtain ⟨roomLo, roomHi⟩ := room
  unfold InsuranceModule.getClockSlot at writes
  svm_symexec writes using [sysGetClock]
  subst accs
  constructor
  · have hc := sysclock_linked hclock
    have hl : t.linkedCalleeProgs = s₂.linkedCalleeProgs := by
      rw [hs₁₆, hs₁₅, hs₁₄, hs₁₃, hs₁₂, hs₁₁, hs₁₀, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃]
      rfl
    exact hl.trans (by simpa only [hs₁, SymExec.withStackSp] using hc)
  · exact ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close,
      by svm_pres_close, by svm_pres_close, by svm_pres_close⟩

theorem ins_dep_market_checked {input : Ptr} {s t : SvmState}
    {a : InsLiquidityAccounts} {kind : UInt8}
    (parsed : a.Parsed input s) (peek : peekPoolKind input s = .ok kind s)
    (run : InsuranceModule.handleDeposit input s = .ok () t) :
    MktOff.size ≤ s.readU64 (a.market + ABI.accDataLenOffset) := by
  unfold InsuranceModule.handleDeposit at run
  obtain ⟨_, _, head, run⟩ := (bind_ok_iff ..).mp run
  rw [peek] at head
  cases head
  unfold InsuranceModule.handleDepositK at run
  svm_symexec run using [InsuranceModule.requireNonDup, checkInsPool]
  have eq := (SvmStep.ok.inj (hparse.symm.trans parsed.1)).1
  have p : pool = a.pool := congrArg (fun r => r.2.1) eq
  obtain ⟨_, _, _, c0, c1, c2, c3, _⟩ := parsed
  rw [p] at hcursor
  have r : receipt = a.receipt := (SvmStep.ok.inj (hcursor.symm.trans c0)).1
  rw [r] at hcursor_1
  have o : owner = a.owner := (SvmStep.ok.inj (hcursor_1.symm.trans c1)).1
  rw [o] at hcursor_2
  have d : dex = a.dex := (SvmStep.ok.inj (hcursor_2.symm.trans c2)).1
  rw [d] at hcursor_3
  have market : mkt = a.market := (SvmStep.ok.inj (hcursor_3.symm.trans c3)).1
  rw [← market]
  split at run
  all_goals
    svm_symexec run using [requireMarketId]
    assumption

end Percolator.Verify.TypedSameSlotPoolInsDepHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsDepHelper."

#print axioms Percolator.Verify.TypedSameSlotPoolInsDepHelper.ins_dep_init_extra
#print axioms Percolator.Verify.TypedSameSlotPoolInsDepHelper.ins_dep_writes_fields
#print axioms Percolator.Verify.TypedSameSlotPoolInsDepHelper.ins_dep_writes_table
#print axioms Percolator.Verify.TypedSameSlotPoolInsDepHelper.ins_dep_market_checked
