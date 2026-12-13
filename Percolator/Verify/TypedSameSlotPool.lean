import Percolator.Verify.TypedSameSlotPoolInsWithdraw
import Percolator.Verify.TypedSameSlotPoolVaultWithdraw
import Percolator.Verify.TypedSameSlotPoolZeroDelay

/-!
Top-level compiled same-slot atomic extraction theorems for Issue #138 across
insurance, buffer, and vault pools (`TypedSameSlotPool`):
- `poolLedger_step`, `timing_step`, `rights_step`: single-step preservation of
  pool ledger invariants, pool timing parameters, and per-receipt withdrawal
  rights across every compiled dispatch, external instruction, and frame step.
- `fresh_slot_payout`: for any protected pool (`cooldownSlots > 0 ∨ withdrawDelaySlots > 0`
  for insurance/buffer, `lockupSlots > 0 ∨ withdrawDelaySlots > 0` for vault) and any
  fresh participant (`∀ r, rights p c r = 0`), total payout over any same-slot
  `PoolSlotTrace` is `0`.
- `fresh_slot_net`: consequently `(fs.map Flow.payout).sum ≤ (fs.map Flow.deposit).sum`
  with zero rounding slack.
- Zero-delay behavior (uncapped formulas, positive-gain witnesses, and compiled
  same-slot withdrawal existence witnesses for insurance, buffer, and flat vault)
  is provided explicitly in `TypedSameSlotPoolZeroDelay`.
-/

namespace Percolator.Verify.TypedSameSlotPool

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultTrace
open Percolator.Verify.TypedSameSlotPoolTypes Percolator.Verify.TypedSameSlotPoolTrace
open Percolator.Verify.TypedSameSlotPoolInsWithdraw
open Percolator.Verify.TypedSameSlotPoolVaultWithdraw

private theorem external_pool_data {p : Pool} {ext : Pubkey} {c d : Chain}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    (inv : PoolLedger p c) (hne : ext ≠ p.program)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c d) :
    (d.acctOrEmpty p.key).data = (c.acctOrEmpty p.key).data := by
  cases hk : p.kind with
  | insurance | buffer =>
      simp only [PoolLedger, hk] at inv
      obtain ⟨_, _, _, hInv⟩ := inv
      exact (external_owned_data hne run hInv.poolOwned hInv.poolPresent).2
  | vault =>
      simp only [PoolLedger, hk] at inv
      obtain ⟨_, _, hInv⟩ := inv
      exact (external_owned_data hne run hInv.vaultOwned hInv.vaultPresent).2

private theorem external_receipt_eq {p : Pool} {ext : Pubkey} {c d : Chain}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    (hne : ext ≠ p.program)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c d) (r : Pubkey) :
    receipt p d r = receipt p c r := by
  have helper (layout : ReceiptLayout) (ownOff : Nat) :
      ((liveReceiptB layout p.program p.key d r &&
          (byteArrayReadPubkey (d.acctOrEmpty r).data ownOff == p.owner)) =
        (liveReceiptB layout p.program p.key c r &&
          (byteArrayReadPubkey (c.acctOrEmpty r).data ownOff == p.owner))) ∧
      (liveReceiptB layout p.program p.key c r = true →
        (d.acctOrEmpty r).data = (c.acctOrEmpty r).data) := by
    have hiff : liveReceiptB layout p.program p.key d r = true ↔
        liveReceiptB layout p.program p.key c r = true :=
      (liveReceiptB_iff ..).trans
        ((external_liveReceipt_iff hne run).trans (liveReceiptB_iff ..).symm)
    by_cases hc : liveReceiptB layout p.program p.key c r = true
    · have hd : liveReceiptB layout p.program p.key d r = true := hiff.mpr hc
      obtain ⟨a, ha, hown, _, _, _⟩ := (liveReceiptB_iff ..).mp hc
      have hownE : (c.acctOrEmpty r).owner = p.program := by
        simp only [Chain.acctOrEmpty, ha]
        exact hown
      have hdat := (external_owned_data hne run hownE ⟨a, ha⟩).2
      exact ⟨by simp only [hc, hd, hdat], fun _ => hdat⟩
    · have hcf : liveReceiptB layout p.program p.key c r = false := Bool.eq_false_iff.mpr hc
      have hdf : liveReceiptB layout p.program p.key d r = false :=
        Bool.eq_false_iff.mpr (fun h => hc (hiff.mp h))
      exact ⟨by simp only [hcf, hdf, Bool.false_and], fun h => absurd h hc⟩
  unfold receipt
  dsimp only
  cases p.kind with
  | insurance | buffer =>
      obtain ⟨hcond, hdat⟩ := helper insReceiptLayout InsRecOff.owner.toNat
      rw [hcond]
      by_cases hb : (liveReceiptB insReceiptLayout p.program p.key c r &&
          (byteArrayReadPubkey (c.acctOrEmpty r).data InsRecOff.owner.toNat == p.owner)) = true
      · have hc : liveReceiptB insReceiptLayout p.program p.key c r = true :=
          (Bool.and_eq_true .. |>.mp hb).1
        simp only [hb, ↓reduceIte, hdat hc]
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte]
  | vault =>
      obtain ⟨hcond, hdat⟩ := helper vaultReceiptLayout PvRecOff.owner.toNat
      rw [hcond]
      by_cases hb : (liveReceiptB vaultReceiptLayout p.program p.key c r &&
          (byteArrayReadPubkey (c.acctOrEmpty r).data PvRecOff.owner.toNat == p.owner)) = true
      · have hc : liveReceiptB vaultReceiptLayout p.program p.key c r = true :=
          (Bool.and_eq_true .. |>.mp hb).1
        simp only [hb, ↓reduceIte, hdat hc]
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte]

private theorem insLedger_of_accts_eq {prog pool : Pubkey} {keys : List Pubkey} {dead : Nat}
    {c d : Chain} (haccts : d.accts = c.accts) (hInv : InsShareLedgerInv prog pool keys dead c) :
    InsShareLedgerInv prog pool keys dead d := by
  have hempty : ∀ k, d.acctOrEmpty k = c.acctOrEmpty k := fun k => by
    simp only [Chain.acctOrEmpty, haccts]
  have hlive : ∀ k, isLiveReceiptFor insReceiptLayout prog pool d k ↔
      isLiveReceiptFor insReceiptLayout prog pool c k := fun k => by
    simp only [isLiveReceiptFor, haccts]
  have hsum : insSharesSum d keys = insSharesSum c keys :=
    sumMap_congr (fun k _ => by simp only [insSharesOf, hempty])
  refine ⟨⟨hInv.receipts.nodup, fun k h => (hlive k).mpr (hInv.receipts.sound k h),
    fun k h => hInv.receipts.complete k ((hlive k).mp h)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [haccts] using hInv.poolPresent
  · simpa only [hempty] using hInv.poolOwned
  · simpa only [isLiveInsPool, haccts] using hInv.poolLive
  · rw [hsum]
    simpa only [insTotalShares, hempty] using hInv.totalShares_eq
  · simpa only [insTotalShares, hempty] using hInv.phase
  · intro k hm
    simpa only [insPendingOf, insSharesOf, hempty] using hInv.pending_le k hm
  · intro k hm hp
    simpa only [insDelayOf, insPendingOf, hempty] using hInv.pending_delay k hm
      (by simpa only [insPendingOf, hempty] using hp)

private theorem poolLedger_of_accts_eq {p : Pool} {c d : Chain}
    (haccts : d.accts = c.accts) (inv : PoolLedger p c) : PoolLedger p d := by
  have hempty : ∀ k, d.acctOrEmpty k = c.acctOrEmpty k := fun k => by
    simp only [Chain.acctOrEmpty, haccts]
  cases hk : p.kind with
  | insurance | buffer =>
      simp only [PoolLedger, hk] at inv ⊢
      obtain ⟨hkind, keys, dead, hInv⟩ := inv
      exact ⟨by rw [hempty]
                exact hkind, keys, dead, insLedger_of_accts_eq haccts hInv⟩
  | vault =>
      simp only [PoolLedger, hk] at inv ⊢
      obtain ⟨keys, dead, hInv⟩ := inv
      have hlive : ∀ k, isLiveReceiptFor vaultReceiptLayout p.program p.key d k ↔
          isLiveReceiptFor vaultReceiptLayout p.program p.key c k := fun k => by
        simp only [isLiveReceiptFor, haccts]
      have hsum : vaultSharesSum d keys = vaultSharesSum c keys :=
        sumMap_congr (fun k _ => by simp only [vaultSharesOf, hempty])
      have hpsum : vaultPendingSum d keys = vaultPendingSum c keys :=
        sumMap_congr (fun k _ => by simp only [vaultPendingOf, hempty])
      refine ⟨keys, dead, ⟨⟨hInv.receipts.nodup, fun k h => (hlive k).mpr (hInv.receipts.sound k h),
        fun k h => hInv.receipts.complete k ((hlive k).mp h)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simpa only [haccts] using hInv.vaultPresent
      · simpa only [hempty] using hInv.vaultOwned
      · simpa only [isLiveVault, haccts] using hInv.vaultLive
      · rw [hsum]
        simpa only [vaultTotalShares, hempty] using hInv.totalShares_eq
      · simpa only [vaultTotalShares, hempty] using hInv.phase
      · rw [hpsum]
        simpa only [vaultTotalPendingShares, hempty] using hInv.totalPendingShares_eq
      · intro k hm
        simpa only [vaultPendingOf, vaultSharesOf, hempty] using hInv.pending_le k hm

theorem poolLedger_step {p : Pool} {c d : Chain} {f : Flow}
    (inv : PoolLedger p c) (h : PoolFlowStep p c d f) (ht : (timing p c).protectedPool) :
    PoolLedger p d := by
  cases h with
  | insExecute kindOk _ _ _ _ _ bounds env _ =>
      exact (ins_dispatch_step kindOk ht bounds env inv).2.1
  | vaultExecute kindOk c metas signers ix hCpi bounds env =>
      simp only [PoolLedger, kindOk] at inv ⊢
      obtain ⟨keys, dead, hInv⟩ := inv
      obtain ⟨keys', dead', hInv', _, _⟩ := vault_compiled_step_preserves
        (TypedShareLedgerVaultWithdrawFinal.VaultCompiledStepNoSelf.execute c metas signers ix
          hCpi bounds env) hInv
      exact ⟨keys', dead', hInv'⟩
  | external ext different _ _ _ run _ =>
      have hpd := external_pool_data inv different run
      cases hk : p.kind with
      | insurance | buffer =>
          simp only [PoolLedger, hk] at inv ⊢
          obtain ⟨hkind, keys, dead, hInv⟩ := inv
          exact ⟨hpd ▸ hkind, keys, dead, ins_external_preserves different run hInv⟩
      | vault =>
          simp only [PoolLedger, hk] at inv ⊢
          obtain ⟨keys, dead, hInv⟩ := inv
          exact ⟨keys, dead, vault_external_preserves different run hInv⟩
  | frame accounts _ =>
      exact poolLedger_of_accts_eq accounts inv

theorem timing_step {p : Pool} {c d : Chain} {f : Flow}
    (inv : PoolLedger p c) (h : PoolFlowStep p c d f) (ht : (timing p c).protectedPool) :
    timing p d = timing p c := by
  cases h with
  | insExecute kindOk _ _ _ _ _ bounds env _ =>
      exact (ins_dispatch_step kindOk ht bounds env inv).1
  | vaultExecute kindOk _ _ _ _ _ bounds env =>
      exact (vault_dispatch_step kindOk bounds env ht inv).1
  | external ext different _ _ _ run _ =>
      have hpd := external_pool_data inv different run
      unfold timing
      cases p.kind
      all_goals simp only [hpd]
  | frame accounts _ =>
      exact timing_eq_of_acct_eq (congrFun accounts p.key)

theorem rights_step {p : Pool} {c d : Chain} {f : Flow}
    (inv : PoolLedger p c) (h : PoolFlowStep p c d f)
    (hs : c.slot = d.slot) (ht : (timing p c).protectedPool) (r : Pubkey) :
    rights p d r + (if f.receipt = r then f.burn else 0) ≤ rights p c r := by
  cases h with
  | insExecute kindOk _ _ _ _ _ bounds env _ =>
      exact (ins_dispatch_step kindOk ht bounds env inv).2.2 r
  | vaultExecute kindOk _ _ _ _ _ bounds env =>
      exact (vault_dispatch_step kindOk bounds env ht inv).2 r
  | external ext different _ _ _ run sameSlot =>
      have htim : timing p d = timing p c :=
        timing_step inv (PoolFlowStep.external ext different _ _ _ run sameSlot) ht
      have hrec : receipt p d r = receipt p c r := external_receipt_eq different run r
      simp only [ite_self, Nat.add_zero]
      unfold rights
      rw [htim, ← hs, hrec]
      exact Nat.le_refl _
  | frame accounts sameSlot =>
      have htim : timing p d = timing p c := timing_eq_of_acct_eq (congrFun accounts p.key)
      have hrec : receipt p d r = receipt p c r := receipt_eq_of_acct_eq (congrFun accounts r)
      simp only [ite_self, Nat.add_zero]
      unfold rights
      rw [htim, ← hs, hrec]
      exact Nat.le_refl _

private theorem trace_invariants {p : Pool} {c d : Chain} {fs : List Flow}
    (inv : PoolLedger p c) (h : PoolSlotTrace p c d fs)
    (ht : (timing p c).protectedPool) (fresh : ∀ r, rights p c r = 0) :
    PoolLedger p d ∧ timing p d = timing p c ∧ (∀ r, rights p d r = 0) ∧
      (∀ f ∈ fs, f.burn = 0 ∧ f.payout = 0) := by
  induction h with
  | refl =>
      exact ⟨inv, rfl, fresh, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | @snoc c1 c2 fs1 f tr step ih =>
      obtain ⟨inv1, tim1, fresh1, zero1⟩ := ih
      have ht1 : (timing p c1).protectedPool := tim1 ▸ ht
      have inv2 := poolLedger_step inv1 step ht1
      have tim2 := (timing_step inv1 step ht1).trans tim1
      have hburn : f.burn = 0 := by
        have hr := rights_step inv1 step step.slot_eq ht1 f.receipt
        simp only [ite_true, fresh1 f.receipt] at hr
        omega
      have hpay : f.payout = 0 := step.burn_zero_payout_zero hburn
      have fresh2 : ∀ r, rights p c2 r = 0 := by
        intro r
        have hr := rights_step inv1 step step.slot_eq ht1 r
        rw [fresh1 r] at hr
        omega
      refine ⟨inv2, tim2, fresh2, fun g hg => ?_⟩
      rcases List.mem_append.mp hg with hg1 | hg2
      · exact zero1 g hg1
      · simp only [List.mem_singleton] at hg2
        rw [hg2]
        exact ⟨hburn, hpay⟩

/-- Main #138 theorem (payout = 0): for any protected insurance, buffer, or vault pool
    and any fresh participant (`∀ r, rights p c r = 0`), every same-slot compiled trace
    yields zero total payout (zero rounding slack). -/
theorem fresh_slot_payout {p : Pool} {c d : Chain} {fs : List Flow}
    (inv : PoolLedger p c) (h : PoolSlotTrace p c d fs)
    (ht : (timing p c).protectedPool) (fresh : ∀ r, rights p c r = 0) :
    (fs.map Flow.payout).sum = 0 := by
  have hall := (trace_invariants inv h ht fresh).2.2.2
  clear inv h ht fresh
  induction fs with
  | nil => rfl
  | cons f rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hf : f.payout = 0 := (hall f (List.mem_cons_self ..)).2
      have hr : (rest.map Flow.payout).sum = 0 :=
        ih (fun g hg => hall g (List.mem_cons_of_mem f hg))
      omega

/-- Main #138 theorem (net ≤ 0): for any protected insurance, buffer, or vault pool
    and any fresh participant, total same-slot payout never exceeds total same-slot
    deposits (zero rounding slack). -/
theorem fresh_slot_net {p : Pool} {c d : Chain} {fs : List Flow}
    (inv : PoolLedger p c) (h : PoolSlotTrace p c d fs)
    (ht : (timing p c).protectedPool) (fresh : ∀ r, rights p c r = 0) :
    (fs.map Flow.payout).sum ≤ (fs.map Flow.deposit).sum := by
  rw [fresh_slot_payout inv h ht fresh]
  exact Nat.zero_le _

end Percolator.Verify.TypedSameSlotPool

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPool."

#print axioms Percolator.Verify.TypedSameSlotPool.poolLedger_step
#print axioms Percolator.Verify.TypedSameSlotPool.timing_step
#print axioms Percolator.Verify.TypedSameSlotPool.rights_step
#print axioms Percolator.Verify.TypedSameSlotPool.fresh_slot_payout
#print axioms Percolator.Verify.TypedSameSlotPool.fresh_slot_net
