import Percolator.Verify.TypedSameSlotPoolVaultDepCfg
import Percolator.Verify.TypedVaultAmmRewards

/-!
Pure handler-body split and initialization/prefix/apply/table field readbacks
for `PercolatorVault` Op 2 (`DepositVault`) in Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultDepHelper

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultDeposit Percolator.Verify.TypedVaultAmmRewards
open Percolator.Verify.TypedSameSlotPoolVaultDepCfg

private theorem dep_bind_ite {α β : Type} (p : Prop) [Decidable p]
    (left right : SolanaM α) (f : α → SolanaM β) :
    ((if p then left else right) >>= f) = if p then left >>= f else right >>= f := by
  by_cases h : p
  · simp only [h, ite_true]
  · simp only [h, ite_false]

theorem dep_body_split {a : DepositAccounts} {amount : UInt64} {magic : UInt32}
    {s t : SvmState} (run : depositBody a amount magic s = .ok () t) :
    ∃ initialized preState priced written staged minOut slot nav minted total accs,
      depositInit a magic s = .ok () initialized ∧
      depositPrefix a amount initialized = .ok (minOut, slot, nav) preState ∧
      depositPricing a.vault.dataPtr amount (preState.readU64 (a.vault.dataPtr + PvOff.totalShares))
        nav preState = .ok (minted, total) priced ∧
      pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr (magic != 0) slot amount minted total
        priced = .ok () written ∧
      depTable a written = .ok accs staged ∧
      cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0 staged =
        .ok () t := by
  have grouped : (do
    depositInit a magic
    let (minOut, slot, nav) ← depositPrefix a amount
    let total ← loadU64 a.vault.dataPtr PvOff.totalShares
    let (minted, total') ← depositPricing a.vault.dataPtr amount total nav
    SolanaM.require (minted >= minOut) VErr.minSharesNotMet
    pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr (magic != 0) slot amount minted total'
    let accs ← depTable a
    cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0) s = .ok () t := by
    simpa only [depositBody, depositInit, depositPrefix, depositPricing, depTable,
      bind_assoc, dep_bind_ite, pure_bind] using run
  obtain ⟨⟨⟩, initialized, init, run1⟩ := (bind_ok_iff ..).mp grouped
  obtain ⟨⟨minOut, slot, nav⟩, preState, pre, run2⟩ := (bind_ok_iff ..).mp run1
  dsimp only at run2
  rw [Percolator.Verify.TypedVaultWithdrawCpi.bind_loadU64_eq] at run2
  obtain ⟨⟨minted, total⟩, priced, price, run3⟩ := (bind_ok_iff ..).mp run2
  dsimp only at run3
  svm_symexec run3
  obtain ⟨⟨⟩, written, write, run4⟩ := (bind_ok_iff ..).mp run3
  obtain ⟨accs, staged, table, cpi⟩ := (bind_ok_iff ..).mp run4
  exact ⟨initialized, preState, priced, written, staged, minOut, slot, nav, minted, total, accs,
    init, pre, price, write, table, cpi⟩

private theorem dep_zero_meta (base off count : Ptr) {s t : SvmState}
    (run : CPI.zeroWords base off count s = .ok () t) :
    t.slot = s.slot ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  suffices ∀ n o c, c.toNat = n → ∀ s t,
      CPI.zeroWords base o c s = .ok () t →
      t.slot = s.slot ∧ t.linkedCalleeProgs = s.linkedCalleeProgs from
    this count.toNat off count rfl s t run
  intro n
  induction n with
  | zero =>
      intro o c eq s t run
      have zero : c = 0 := UInt64.toNat_inj.mp eq
      subst c
      rw [CPI.zeroWords.eq_def] at run
      simp only [beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at run
      exact run.2 ▸ ⟨rfl, rfl⟩
  | succ n ih =>
      intro o c eq s t run
      have ne : (c == 0) = false := beq_false_of_ne (fun hz => by rw [hz] at eq
                                                                  contradiction)
      rw [CPI.zeroWords.eq_def] at run
      simp only [ne, Bool.false_eq_true, ↓reduceDIte] at run
      obtain ⟨_, mid, store, rest⟩ := (bind_ok_iff ..).mp run
      have next : (c - 1).toNat = n := by
        rw [u64_sub_toNat_noWrap (by change 1 ≤ c.toNat
                                     omega)]
        change c.toNat - 1 = n
        omega
      have meta1 : mid.slot = s.slot ∧ mid.linkedCalleeProgs = s.linkedCalleeProgs := by
        cases store
        exact ⟨rfl, rfl⟩
      have tail := ih (o + 8) (c - 1) next mid t rest
      exact ⟨tail.1.trans meta1.1, tail.2.trans meta1.2⟩

theorem dep_init_extra {a : DepositAccounts} {s t : SvmState}
    (poolSpan : SpanValid a.vault.dataPtr PvOff.size)
    (recSpan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (separate : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (poolKey : SpanValid a.vault.keyPtr 32) (ownerKey : SpanValid a.depositor.keyPtr 32)
    (poolKeySep : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.keyPtr 32)
    (ownerKeySep : spansDisjoint a.receipt.dataPtr PvRecOff.size a.depositor.keyPtr 32)
    (run : depositInit a (s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) s = .ok () t) :
    MemStackOr s t (inSpan a.receipt.dataPtr PvRecOff.size) ∧
      t.stackSp = s.stackSp ∧ t.slot = s.slot ∧ DepCfg s t ∧
      t.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
        (if s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
          else s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)) ∧
      t.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot) =
        (if s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
          else s.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot)) ∧
      (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) ≠ 0 → t = s) := by
  have base := deposit_initialize_frame poolSpan recSpan separate poolKey ownerKey poolKeySep
    ownerKeySep run
  have hmeta : t.slot = s.slot ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
    unfold depositInit at run
    split at run
    · obtain ⟨_, s0, _, r0⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, s1, hreq, r1⟩ := (bind_ok_iff ..).mp r0
      have eq0 : s0 = s := by
        have h : PureM (AccountView.isSigner a.receipt) := by
          unfold AccountView.isSigner
          exact SvmPeel.PureOp.pureM
        exact h s _ s0 ‹_›
      have eq1 : s1 = s0 := by
        unfold SolanaM.require at hreq
        split at hreq
        · cases hreq
          rfl
        · cases hreq
      obtain ⟨_, s2, h0, r2⟩ := (bind_ok_iff ..).mp r1
      obtain ⟨_, s3, h1, r3⟩ := (bind_ok_iff ..).mp r2
      obtain ⟨_, s4, h2, r4⟩ := (bind_ok_iff ..).mp r3
      obtain ⟨_, s5, h3, r5⟩ := (bind_ok_iff ..).mp r4
      have zm := dep_zero_meta _ _ _ h0
      rw [eq1, eq0] at zm
      cases h1
      cases h2
      cases h3
      exact (pure_ok_iff ..).mp r5 |>.2 ▸ zm
    · have h0 : PureM (do
          SolanaM.require (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC)
            PErr.invalidMagic
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + PvRecOff.vault) a.vault.keyPtr)
            VErr.vaultMismatch
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + PvRecOff.owner) a.depositor.keyPtr)
            PErr.ownerMismatch) := SvmPeel.PureOp.pureM
      rw [h0 s () t run]
      exact ⟨rfl, rfl⟩
  refine ⟨base.1, base.2.1, hmeta.1, ⟨base.2.2.2.2.2.2, hmeta.2⟩, base.2.2.2.1, ?_, ?_⟩
  · unfold depositInit at run
    split at run
    · rename_i fresh
      svm_symexec run
      have zero := zeroWords_span recSpan (by decide) (by assumption)
      have unlZero := readU64_zero_of_span recSpan (off := PvRecOff.withdrawUnlockSlot)
        (by decide) zero.1
      simp only [fresh, ite_true]
      rw [← unlZero]
      svm_pres_close
    · rename_i existing
      svm_symexec run
      subst t
      simp only [existing, Bool.false_eq_true, ite_false]
  · intro hne
    unfold depositInit at run
    split at run
    · rename_i hz
      exact False.elim (hne (beq_iff_eq.mp hz))
    · svm_symexec run
      exact hpost

private theorem dep_count_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {data : Ptr} {pfl : AccountView} {n : UInt64} {s t : SvmState}
    (bound : n.toNat ≤ 255) (enough : 10 ≤ n.toNat)
    (run : (pvDepositMktCount data pfl n >>= f) s = .ok r t) :
    ∃ count, count.toNat ≤ 255 ∧ f count s = .ok r t := by
  obtain ⟨count, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have pureOp : PureM (pvDepositMktCount data pfl n) := by
    unfold pvDepositMktCount
    exact SvmPeel.PureOp.pureM
  exact ⟨count, deposit_count_bound bound enough head, pureOp s count u head ▸ tail⟩

private theorem dep_nav_full_step {β : Type} {f : (UInt64 × UInt64) → SolanaM β} {r : β}
    {data ctx slot : UInt64} {pfl perc : AccountView} {s t : SvmState}
    (room : 192 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ctxEq : ctx = s.stackSp)
    (run : (loadFreshPvNav data pfl perc ctx slot 1 >>= f) s = .ok r t) :
    ∃ q u, loadFreshPvNav data pfl perc ctx slot 1 s = .ok q u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 192 ∧
      DepCfg s u ∧ u.readU64 (ctx + 16) = s.readU64 (ctx + 16) ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := vault_nav_stack room hi head
  refine ⟨q, u, head, effect.1, effect.2, dep_nav_cfg head, ?_, tail⟩
  have limit : STACK_MEM_HI.toNat + 24 < 2 ^ 64 := by decide
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hadd := u64_add_toNat_noWrap (a := s.stackSp) (b := 16) (by omega)
  apply effect.1.readU64_preserved
  · rw [ctxEq, hadd]
    omega
  · rw [ctxEq, hadd]
    omega
  · intro _ _ hit
    exact hit

private theorem dep_spot_full_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {data ctx : UInt64} {pfl perc : AccountView} {s t : SvmState}
    (room : 2080 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (count : (s.readU64 (ctx + 16)).toNat ≤ 255)
    (run : (pvCheckDepositSpotAligned data pfl perc ctx false >>= f) s = .ok r t) :
    ∃ u, pvCheckDepositSpotAligned data pfl perc ctx false s = .ok () u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 2080 ∧
      DepCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := deposit_spot_stack room hi count head
  exact ⟨u, head, effect.1, effect.2, dep_spot_cfg (by omega) head, tail⟩

private theorem dep_clock_slot {p rc : UInt64} {s t : SvmState}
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

theorem dep_prefix_spec {a : DepositAccounts} {amount minOut slot nav : UInt64}
    {s t : SvmState} (room : MathSpecs.StackRoom s 2400) (bound : a.n.toNat ≤ 255)
    (enough : 10 ≤ a.n.toNat) (run : depositPrefix a amount s = .ok (minOut, slot, nav) t) :
    slot = s.slot ∧ SymExec.SymFrame (fun _ => False) s t ∧
      MathSpecs.StackStep s t 2400 ∧ DepCfg s t := by
  obtain ⟨lo, hi⟩ := room
  unfold depositPrefix at run
  obtain ⟨optional, u, head, run⟩ := (bind_ok_iff ..).mp run
  have pureOp : PureM (OracleAmmMatcher.ammOptIxU64 a.ix 17 9) := by
    unfold OracleAmmMatcher.ammOptIxU64
    exact SvmPeel.PureOp.pureM
  rw [pureOp s optional u head] at run
  unfold PercolatorVault.getClockSlot at run
  svm_symexec +split run using [dep_count_step, dep_nav_full_step, dep_spot_full_step]
  all_goals try first | assumption | rfl | omega
  all_goals try (solve | simp_all only [writeU64_stackSp, SymExec.withStackSp])
  all_goals try (solve |
    rw [hloadFreshPvNav_2, show s₆.readU64 (ctx + 16) = count from by svm_pres_close]
    exact hpvDepositMktCount)
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hret
    have hSlot := dep_clock_slot hclock hreq
    rw [hs₁] at hSlot
    refine ⟨hSlot, by svm_pres_close, PeelFrameAuto.StackStep.mono hstack (by decide), ?_⟩
    have clock := dep_clock_cfg hclock
    have startCfg : DepCfg s s₆ := by
      simpa only [DepCfg, hs₆, hs₅, hs₄, hs₃, hs₁, SymExec.withStackSp,
        writeU64_cpiHandler, dep_write64_linked] using clock
    exact ⟨hpvCheckDepositSpotAligned_1.1.trans (hloadFreshPvNav_1.1.trans startCfg.1),
      hpvCheckDepositSpotAligned_1.2.trans (hloadFreshPvNav_1.2.trans startCfg.2)⟩

theorem dep_apply_extra {rData vData : Ptr} {existing : Bool}
    {curSlot amount minted total : UInt64} {s t : SvmState}
    (recSpan : SpanValid rData PvRecOff.size) (poolSpan : SpanValid vData PvOff.size)
    (separate : spansDisjoint rData PvRecOff.size vData PvOff.size)
    (run : pvApplyDepositReceipt rData vData existing curSlot amount minted total s = .ok () t) :
    MemStackOr s t (fun x => inSpan rData PvRecOff.size x ∨ inSpan vData PvOff.size x) ∧
      t.stackSp = s.stackSp ∧ DepCfg s t ∧
      t.readU64 (vData + PvOff.lockupSlots) = s.readU64 (vData + PvOff.lockupSlots) ∧
      t.readU64 (vData + PvOff.withdrawDelaySlots) = s.readU64 (vData + PvOff.withdrawDelaySlots) ∧
      t.readU64 (rData + PvRecOff.pendingWithdrawShares) =
        s.readU64 (rData + PvRecOff.pendingWithdrawShares) ∧
      t.readU64 (rData + PvRecOff.withdrawUnlockSlot) =
        s.readU64 (rData + PvRecOff.withdrawUnlockSlot) ∧
      t.readU64 (rData + PvRecOff.lastDepositSlot) = curSlot ∧
      readPubkey t (rData + PvRecOff.owner) = readPubkey s (rData + PvRecOff.owner) := by
  have eff := compiled_pv_applyDeposit_effects recSpan poolSpan separate run
  have base := deposit_apply_fields recSpan poolSpan separate run
  unfold pvApplyDepositReceipt at run
  svm_symexec +split run using [accruePvReceipt]
  all_goals
    refine ⟨base.1, ?_, ⟨?_, ?_⟩, by svm_pres_close, by svm_pres_close, base.2.2.2.1,
      by svm_pres_close, eff.2.2.1, by svm_pres_close⟩
    all_goals first | rfl | svm_pres_close

end Percolator.Verify.TypedSameSlotPoolVaultDepHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultDepHelper."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultDepHelper.dep_body_split
#print axioms Percolator.Verify.TypedSameSlotPoolVaultDepHelper.dep_init_extra
#print axioms Percolator.Verify.TypedSameSlotPoolVaultDepHelper.dep_prefix_spec
