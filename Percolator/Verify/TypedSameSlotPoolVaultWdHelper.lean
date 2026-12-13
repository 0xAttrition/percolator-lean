import Percolator.Verify.TypedSameSlotPoolVaultDepCfg
import Percolator.Verify.TypedShareLedgerVaultWithdrawCommit

/-!
Entry, clock, and NAV/lockup execution lemmas for `PercolatorVault`
Op 3 (`WithdrawVault`) in Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultWdHelper

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedSameSlotPoolVaultDepCfg

theorem wd_entry_extra {input : Ptr} {s t : SvmState}
    (run : handleWithdrawVault input s = .ok () t) :
    ∃ (a : Percolator.Verify.TypedVaultWithdrawExists.Accs)
      (entry : WithdrawEntry input s a) (slot : UInt64) (u : SvmState),
      readPubkey s (a.receipt.dataPtr + PvRecOff.owner) = accKey s a.owner ∧
      PercolatorVault.getClockSlot s = .ok slot u ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwNav a entry.count entry.slice slot u =
        .ok () t := by
  rw [Percolator.Verify.TypedVaultWithdrawExists.handle_split] at run
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwPre at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  obtain ⟨slot, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  let a : Percolator.Verify.TypedVaultWithdrawExists.Accs :=
    ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩
  refine ⟨a, {
    count := n, slice := ix, program := progId, parsed := hparse, enough := hreq,
    cursor0 := hcursor, cursor1 := hcursor_1, cursor2 := hcursor_2, cursor3 := hcursor_3,
    cursor4 := hcursor_4, cursor5 := hcursor_5, cursor6 := hcursor_6, cursor7 := hcursor_7,
    cursor8 := hcursor_8, cursor9 := hcursor_9, markers := ?_,
    vaultWritable := by assumption, receiptWritable := by assumption,
    ownerWritable := by assumption, vaultOwner := by assumption, vaultSize := by assumption,
    vaultMagic := by assumption, receiptOwner := by assumption, receiptSize := by assumption,
    receiptMagic := by assumption, receiptVault := by assumption },
    slot, u, by assumption, clock, tail⟩
  intro v member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

private theorem wd_clock_slot_val {p rc : UInt64} {s t : SvmState}
    (run : sysGetClock p s = .ok rc t) (ok : rc = 0) :
    t.readU64 (p + 0) = s.slot := by
  by_cases h0 : p = 0
  · rw [(sysGetClock_spec p s).1 h0] at run
    cases run
    cases ok
  · by_cases hAcc : p.toNat < ACC_MEM_LO.toNat
    · by_cases hAlign : p.toNat % 8 = 0
      · obtain ⟨s', hEq, hslot, _⟩ := (sysGetClock_spec p s).2 h0 hAcc hAlign
        rw [hEq] at run
        cases run
        rwa [u64_add_0]
      · rw [sysGetClock_abort p s (Or.inr hAlign)] at run
        cases run
    · rw [sysGetClock_abort p s (Or.inl (Nat.not_lt.mp hAcc))] at run
      cases run

theorem wd_clock_extra {slot : UInt64} {s t : SvmState}
    (room : 40 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : PercolatorVault.getClockSlot s = .ok slot t) :
    slot = s.slot ∧ MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 40 ∧ DepCfg s t := by
  unfold PercolatorVault.getClockSlot at run
  svm_symexec run
  have hslot := wd_clock_slot_val hclock hreq
  rw [hs₁] at hslot
  have hfr : SymExec.SymFrame (fun _ => False) s t := by svm_pres_close
  refine ⟨hret.trans hslot, hfr.to_memStackOr hi, hstack, ?_⟩
  simpa only [DepCfg, hs₁, SymExec.withStackSp] using dep_clock_cfg hclock

private theorem wd_count_pfl_len {data n count : Ptr} {pfl : AccountView} {s t : SvmState}
    (run : pvDepositMktCount data pfl n s = .ok count t) :
    s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size := by
  unfold pvDepositMktCount at run
  svm_symexec +split run
  all_goals assumption

theorem wd_nav_extra {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {n slot : UInt64}
    {ix : LeanSVM.ByteSlice} {s t : SvmState}
    (valid : SpanValid a.vault.dataPtr PvOff.size)
    (enough : 11 ≤ n.toNat) (bound : n.toNat ≤ 255)
    (room : 2296 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwNav a n ix slot s = .ok () t) :
    ∃ (mkt cap nm : UInt64) (u v aligned : SvmState),
      (s.readU64 (a.receipt.dataPtr + PvRecOff.lastDepositSlot)).toNat +
        (s.readU64 (a.vault.dataPtr + PvOff.lockupSlots)).toNat ≤ slot.toNat ∧
      MemStackOr s u (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      (u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat =
        (s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat -
          min (s.readU64 (ix.ptr + 1)).toNat
            (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat ∧
      SymExec.SymFrame (fun _ => False) u v ∧
      SymExec.SymFrame (fun _ => False) v aligned ∧
      MathSpecs.StackStep s aligned 2296 ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwB1 a ix slot cap mkt nm aligned = .ok () t ∧
      11 + nm.toNat ≤ n.toNat ∧
      (0 < nm → ∃ w, MemStackOr s w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
        AccountView.nextCursor a.percProg w = .ok mkt w) ∧
      (∃ w, MemStackOr s w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
        w.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size) ∧
      DepCfg s aligned ∧ u.stackSp.toNat ≤ s.stackSp.toNat ∧
      v.stackSp.toNat ≤ s.stackSp.toNat := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwNav
    Percolator.Verify.TypedVaultWithdrawExists.hwN2 at run
  svm_symexec +split run
  all_goals
    obtain ⟨⟨cap, nav⟩, v, navRun, tail⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, aligned, spotRun, tail⟩ := (bind_ok_iff ..).mp tail
    have navEff := vault_nav_stack (by have := hstack.1
                                       omega) (by have := hstack.2
                                                  omega) navRun
    have navFrame := navEff.1
    have count : (v.readU64 (mCtx + 16)).toNat ≤ 255 := by
      have stored : v.readU64 (mCtx + 16) = nMkts := by svm_pres_close
      rw [stored]
      apply Percolator.Verify.TypedShareLedgerVaultDeposit.deposit_count_bound _ _ hpvDepositMktCount
      · rw [u64_sub_toNat_noWrap (a := n) (b := 1) (by change 1 ≤ n.toNat
                                                       omega)]
        change n.toNat - 1 ≤ 255
        omega
      · rw [u64_sub_toNat_noWrap (a := n) (b := 1) (by change 1 ≤ n.toNat
                                                       omega)]
        change 10 ≤ n.toNat - 1
        omega
    have spotEff := Percolator.Verify.TypedShareLedgerVaultDeposit.deposit_spot_stack
      (by have := hstack.1
          have := navEff.2.1
          omega) (by have := hstack.2
                     have := navEff.2.2
                     omega) count spotRun
    have loaded : v.readU64 (mCtx + 16) = s₅.readU64 (mCtx + 16) := by svm_pres_close
    have nmBound : (if (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) == 0) = true
        then n - 11 else s₅.readU64 (mCtx + 16)).toNat ≤ 255 := by
      split
      · rw [u64_sub_toNat_noWrap (a := n) (b := 11) enough]
        change n.toNat - 11 ≤ 255
        omega
      · rw [← loaded]
        exact count
    have countFit : 11 + (if (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) == 0) = true
        then n - 11 else s₅.readU64 (mCtx + 16)).toNat ≤ n.toNat := by
      have hn := UInt64.le_iff_toNat_le.mp hreq_3
      simp only [beq_iff_eq] at nmBound ⊢
      rw [u64_add_toNat_noWrap (by change 11 + _ < 2 ^ 64
                                   omega)] at hn
      exact hn
    have hLock : (s.readU64 (a.receipt.dataPtr + PvRecOff.lastDepositSlot)).toNat +
        (s.readU64 (a.vault.dataPtr + PvOff.lockupSlots)).toNat ≤ slot.toNat := by
      have hge : (s.readU64 (a.receipt.dataPtr + PvRecOff.lastDepositSlot) +
          s.readU64 (a.vault.dataPtr + PvOff.lockupSlots)).toNat ≤ slot.toNat :=
        UInt64.le_iff_toNat_le.mp hreq
      rw [u64_add_toNat_noWrap hadd] at hge
      exact hge
    have hstV : MathSpecs.StackStep s v 216 :=
      ⟨by have := hstack.1
          have := navEff.2.1
          omega,
       by have := hstack.2
          have := navEff.2.2
          omega⟩
    have hstA : MathSpecs.StackStep s aligned 2296 :=
      MathSpecs.StackStep.trans (k1 := 216) (k2 := 2080) hstV spotEff.2
    refine ⟨_, cap, _, _, v, aligned, hLock, by svm_frame_close, ?_, navEff.1, spotEff.1, hstA,
      tail, countFit, ?_, ⟨s₁, by svm_frame_close, wd_count_pfl_len hpvDepositMktCount⟩, ?_,
      hstack.2, hstV.2⟩
    · have stored : s₅.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
          s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) -
          (if s.readU64 (ix.ptr + 1) ≥
            s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) then
              s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s.readU64 (ix.ptr + 1)) := by svm_pres_close
      rw [stored, u64_sub_toNat_noWrap hsub]
      split
      · rename_i ge
        rw [Nat.min_eq_right (UInt64.le_iff_toNat_le.mp ge)]
      · rename_i less
        rw [Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp less)))]
    · intro positive
      first
      | exact ⟨s₁, by svm_frame_close, hcursor⟩
      | have hpos := UInt64.lt_iff_toNat_lt.mp positive
        have nle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc)
        change 11 ≤ n.toNat at enough
        change n.toNat ≤ 11 at nle
        change 0 < _ at hpos
        omega
    · have cfgNav := dep_nav_cfg navRun
      have cfgSpot := dep_spot_cfg (by have := hstack.1
                                       have := navEff.2.1
                                       omega) spotRun
      simpa only [DepCfg, hs₅, hs₄, hs₃, hs₂, hs₁, SymExec.withStackSp,
        writeU64_cpiHandler, dep_write64_linked] using
        And.intro (cfgSpot.1.trans cfgNav.1) (cfgSpot.2.trans cfgNav.2)

end Percolator.Verify.TypedSameSlotPoolVaultWdHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultWdHelper."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdHelper.wd_entry_extra
#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdHelper.wd_clock_extra
#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdHelper.wd_nav_extra
