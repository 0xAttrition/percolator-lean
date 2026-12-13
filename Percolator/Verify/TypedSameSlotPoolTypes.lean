import Percolator.Verify.TypedShareLedgerInsWithdraw
import Percolator.Verify.TypedShareLedgerVaultTrace

/-!
Core definitions, pure timing lemmas, serialized pool/receipt readers, and
`PoolLedger` for Issue #138 (same-slot atomic deposit -> gain -> withdraw bounds
on insurance, buffer, and vault pools).
-/

namespace Percolator.Verify.TypedSameSlotPoolTypes

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace

inductive PoolKind where
  | insurance | buffer | vault

structure Pool where
  kind : PoolKind
  program : Pubkey
  key : Pubkey
  owner : Pubkey

structure Timing where
  cool : Nat
  delay : Nat

structure ReceiptClock where
  shares : Nat
  pending : Nat
  last : Nat
  unlock : Nat

def Timing.protectedPool (t : Timing) : Prop :=
  0 < t.cool ∨ 0 < t.delay

def eligible (t : Timing) (s : Nat) (r : ReceiptClock) : Nat :=
  if 0 < t.cool ∧ s < r.last + t.cool then 0
  else if 0 < t.delay then
    if r.unlock ≤ s then r.pending else 0
  else r.shares

structure Flow where
  receipt : Pubkey
  deposit : Nat
  burn : Nat
  payout : Nat

theorem deposit_cooldown_blocks (t : Timing) (s : Nat) (r : ReceiptClock)
    (hc : 0 < t.cool) (hd : r.last = s) : eligible t s r = 0 := by
  exact ite_eq_left (And.intro hc (by omega))

theorem fresh_queue_blocks (t : Timing) (s : Nat) (r : ReceiptClock)
    (hd : 0 < t.delay) (hp : r.pending = 0) : eligible t s r = 0 := by
  unfold eligible
  by_cases h : 0 < t.cool ∧ s < r.last + t.cool
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_left hd]
    by_cases h2 : r.unlock ≤ s
    · rw [ite_eq_left h2, hp]
    · rw [ite_eq_right h2]

theorem request_not_mature (s d : Nat) (hd : 0 < d) : s < s + d := by
  omega

theorem zero_delay_eligible (s : Nat) (r : ReceiptClock) :
    eligible ⟨0, 0⟩ s r = r.shares := by
  unfold eligible
  simp

theorem ins_zero_delay_uncapped (r b : UInt64) (s : SvmState) :
    InsuranceModule.exitCapLimit r 0 b s = .ok 0xFFFFFFFFFFFFFFFF s := by
  unfold InsuranceModule.exitCapLimit
  simp

theorem vault_zero_delay_uncapped (r b live slot : UInt64) (s : SvmState) :
    PercolatorVault.pvQueuedPayout r 0 b live slot s = .ok live s := by
  unfold PercolatorVault.pvQueuedPayout
  simp

theorem eligible_zero_clock (t : Timing) (s : Nat) :
    eligible t s ⟨0, 0, 0, 0⟩ = 0 := by
  unfold eligible
  split
  · rfl
  · split
    · split
      · rfl
      · rfl
    · rfl

theorem eligible_after_request (t : Timing) (s : Nat) (r : ReceiptClock)
    (hd : 0 < t.delay) (hunlock : s < r.unlock) : eligible t s r = 0 := by
  unfold eligible
  by_cases h : 0 < t.cool ∧ s < r.last + t.cool
  · simp [h]
  · simp [h, hd, Nat.not_le.mpr hunlock]

theorem eligible_after_deposit_protected (t : Timing) (s : Nat) (r r' : ReceiptClock)
    (ht : t.protectedPool) (hlast : r'.last = s)
    (hpend : r'.pending = 0 ∨ (r'.pending = r.pending ∧ r'.unlock = r.unlock)) :
    eligible t s r' ≤ eligible t s r := by
  rcases ht with hc | hd
  · rw [deposit_cooldown_blocks t s r' hc hlast]
    exact Nat.zero_le _
  · by_cases hcool : 0 < t.cool
    · rw [deposit_cooldown_blocks t s r' hcool hlast]
      exact Nat.zero_le _
    · rcases hpend with h0 | ⟨hp, hu⟩
      · rw [fresh_queue_blocks t s r' hd h0]
        exact Nat.zero_le _
      · unfold eligible
        have hnc : ¬ (0 < t.cool ∧ s < r'.last + t.cool) := fun h => hcool h.1
        have hnc0 : ¬ (0 < t.cool ∧ s < r.last + t.cool) := fun h => hcool h.1
        simp [hnc, hnc0, hd, hp, hu]

theorem eligible_after_cancel (t : Timing) (s : Nat) (r r' : ReceiptClock)
    (hsh : r'.shares = r.shares) (hlast : r'.last = r.last) (hpend : r'.pending = 0) :
    eligible t s r' ≤ eligible t s r := by
  by_cases hd : 0 < t.delay
  · rw [fresh_queue_blocks t s r' hd hpend]
    exact Nat.zero_le _
  · unfold eligible
    simp [hlast, hsh, hd]

theorem eligible_after_withdraw (t : Timing) (s burn : Nat) (r r' : ReceiptClock)
    (hcool : 0 < t.cool → r.last + t.cool ≤ s)
    (hdelay : 0 < t.delay → burn ≤ r.pending ∧ r.unlock ≤ s ∧ r'.pending ≤ r.pending - burn)
    (hnodelay : t.delay = 0 → burn ≤ r.shares ∧ r'.shares ≤ r.shares - burn) :
    eligible t s r' + burn ≤ eligible t s r := by
  have hnc : ¬ (0 < t.cool ∧ s < r.last + t.cool) := by
    intro h
    have := hcool h.1
    omega
  by_cases hd : 0 < t.delay
  · obtain ⟨hle, hun, hsub⟩ := hdelay hd
    have hpre : eligible t s r = r.pending := by
      unfold eligible
      simp [hnc, hd, hun]
    have hpost : eligible t s r' ≤ r'.pending := by
      unfold eligible
      by_cases h1 : 0 < t.cool ∧ s < r'.last + t.cool
      · simp [h1]
      · simp [h1, hd]
        split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
    omega
  · have hd0 : t.delay = 0 := by omega
    obtain ⟨hle, hsub⟩ := hnodelay hd0
    have hpre : eligible t s r = r.shares := by
      unfold eligible
      simp [hnc, hd]
    have hpost : eligible t s r' ≤ r'.shares := by
      unfold eligible
      by_cases h1 : 0 < t.cool ∧ s < r'.last + t.cool
      · simp [h1]
      · simp [h1, hd]
    omega

/-- Read pool timing parameters (`cooldownSlots`/`lockupSlots` and `withdrawDelaySlots`). -/
def timing (p : Pool) (c : Chain) : Timing :=
  let d := (c.acctOrEmpty p.key).data
  match p.kind with
  | .insurance | .buffer =>
      ⟨(byteArrayReadU64 d InsPoolOff.cooldownSlots.toNat).toNat,
       (byteArrayReadU64 d InsPoolOff.withdrawDelaySlots.toNat).toNat⟩
  | .vault =>
      ⟨(byteArrayReadU64 d PvOff.lockupSlots.toNat).toNat,
       (byteArrayReadU64 d PvOff.withdrawDelaySlots.toNat).toNat⟩

/-- Read receipt clock fields for a live receipt bound to `p.key` and owned by `p.owner`. -/
def receipt (p : Pool) (c : Chain) (r : Pubkey) : ReceiptClock :=
  let d := (c.acctOrEmpty r).data
  match p.kind with
  | .insurance | .buffer =>
      if liveReceiptB insReceiptLayout p.program p.key c r &&
          (byteArrayReadPubkey d InsRecOff.owner.toNat == p.owner) then
        ⟨(byteArrayReadU64 d InsRecOff.shares.toNat).toNat,
         (byteArrayReadU64 d InsRecOff.pendingWithdrawShares.toNat).toNat,
         (byteArrayReadU64 d InsRecOff.lastDepositSlot.toNat).toNat,
         (byteArrayReadU64 d InsRecOff.withdrawUnlockSlot.toNat).toNat⟩
      else ⟨0, 0, 0, 0⟩
  | .vault =>
      if liveReceiptB vaultReceiptLayout p.program p.key c r &&
          (byteArrayReadPubkey d PvRecOff.owner.toNat == p.owner) then
        ⟨(byteArrayReadU64 d PvRecOff.shares.toNat).toNat,
         (byteArrayReadU64 d PvRecOff.pendingWithdrawShares.toNat).toNat,
         (byteArrayReadU64 d PvRecOff.lastDepositSlot.toNat).toNat,
         (byteArrayReadU64 d PvRecOff.withdrawUnlockSlot.toNat).toNat⟩
      else ⟨0, 0, 0, 0⟩

def rights (p : Pool) (c : Chain) (r : Pubkey) : Nat :=
  eligible (timing p c) c.slot.toNat (receipt p c r)

def PoolLedger (p : Pool) (c : Chain) : Prop :=
  match p.kind with
  | .insurance =>
      byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat = 0 ∧
      ∃ keys dead, InsShareLedgerInv p.program p.key keys dead c
  | .buffer =>
      byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat = 1 ∧
      ∃ keys dead, InsShareLedgerInv p.program p.key keys dead c
  | .vault =>
      ∃ keys dead, VaultShareLedgerInv p.program p.key keys dead c

theorem receipt_eq_of_acct_eq {p : Pool} {c d : Chain} {r : Pubkey}
    (h : d.accts r = c.accts r) : receipt p d r = receipt p c r := by
  have hdata : (d.acctOrEmpty r).data = (c.acctOrEmpty r).data := by
    simp only [Chain.acctOrEmpty, h]
  unfold receipt
  cases p.kind
  all_goals
    simp only [hdata, liveReceiptB, h]
    rfl

theorem receipt_eq_of_frame {p : Pool} {c d : Chain} {r : Pubkey} {P : Pubkey → Prop}
    (frame : AgaveAuto.AccountFrame c d P) (clean : ¬ P r) :
    receipt p d r = receipt p c r := by
  cases hc : c.accts r with
  | none =>
      cases hd : d.accts r with
      | none => exact receipt_eq_of_acct_eq (hd.trans hc.symm)
      | some a' =>
          have hsz := (frame.absent r clean hc a' hd).2
          have h1 : (0 == insReceiptLayout.size) = false := by decide
          have h2 : (0 == vaultReceiptLayout.size) = false := by decide
          unfold receipt
          cases p.kind
          all_goals
            simp only [liveReceiptB, hc, hd, hsz, h1, h2, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ite_false]
  | some a =>
      obtain ⟨b, hb, hown, hdata, _⟩ := frame.present r a clean hc
      have ha : (c.acctOrEmpty r).data = a.data := by simp only [Chain.acctOrEmpty, hc]
      have hb' : (d.acctOrEmpty r).data = b.data := by simp only [Chain.acctOrEmpty, hb]
      unfold receipt
      cases p.kind
      all_goals
        simp only [ha, hb', hdata, liveReceiptB, hc, hb, hown]

theorem timing_eq_of_acct_eq {p : Pool} {c d : Chain}
    (h : d.accts p.key = c.accts p.key) : timing p d = timing p c := by
  have hdata : (d.acctOrEmpty p.key).data = (c.acctOrEmpty p.key).data := by
    simp only [Chain.acctOrEmpty, h]
  unfold timing
  cases p.kind
  all_goals simp only [hdata]

theorem timing_eq_of_frame {p : Pool} {c d : Chain} {P : Pubkey → Prop}
    (frame : AgaveAuto.AccountFrame c d P) (clean : ¬ P p.key) :
    timing p d = timing p c := by
  cases hc : c.accts p.key with
  | none =>
      cases hd : d.accts p.key with
      | none => exact timing_eq_of_acct_eq (hd.trans hc.symm)
      | some a' =>
          have hsz := (frame.absent p.key clean hc a' hd).2
          have hempty : a'.data = ByteArray.empty := ByteArray.size_eq_zero_iff.mp hsz
          have hdata : (d.acctOrEmpty p.key).data = (c.acctOrEmpty p.key).data := by
            simp only [Chain.acctOrEmpty, hc, hd, hempty]
          unfold timing
          cases p.kind
          all_goals simp only [hdata]
  | some a =>
      obtain ⟨b, hb, _, hdata, _⟩ := frame.present p.key a clean hc
      have ha : (c.acctOrEmpty p.key).data = a.data := by simp only [Chain.acctOrEmpty, hc]
      have hb' : (d.acctOrEmpty p.key).data = b.data := by simp only [Chain.acctOrEmpty, hb]
      unfold timing
      cases p.kind
      all_goals simp only [ha, hb', hdata]

end Percolator.Verify.TypedSameSlotPoolTypes

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolTypes."

#print axioms Percolator.Verify.TypedSameSlotPoolTypes.deposit_cooldown_blocks
#print axioms Percolator.Verify.TypedSameSlotPoolTypes.fresh_queue_blocks
#print axioms Percolator.Verify.TypedSameSlotPoolTypes.ins_zero_delay_uncapped
#print axioms Percolator.Verify.TypedSameSlotPoolTypes.vault_zero_delay_uncapped
#print axioms Percolator.Verify.TypedSameSlotPoolTypes.eligible_after_withdraw
