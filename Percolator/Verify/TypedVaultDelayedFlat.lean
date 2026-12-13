import Percolator.Verify.TypedVaultCpiDischarge
import Percolator.Verify.TypedVaultWithdrawFull
import Percolator.Verify.TypedVaultWithdrawSpotSafety
import Percolator.Verify.TypedVaultOpenDelayedDischarge
import LeanSVM.Verify.Hygiene

/-!
Discharged delayed vault withdrawal for a flat vault (`mkts = []`, zero open LP legs)
with `withdrawDelaySlots > 0`, closing #141 without assuming `PayContractTrail`.
-/

namespace Percolator.Verify.TypedVaultDelayedFlat

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedVaultWithdrawExists
open Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal
open Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultCpiDischarge

/-- Core payment premises for a flat vault withdrawal (`mkts = []`), framed across the
    vault's receipt/share writes so `PayContractTrail a [] pay s` is discharged from
    `Core.dispatch` rather than assumed. -/
structure FlatPaymentHyps (a : Accs) (pay : UInt64) (s : SvmState) : Prop where
  clear : CoreClear a
  percMem : CpiBufAuto.inAccMem a.percProg 88
  room : StackRoom s 2000
  handler : ∃ fb, s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s a.percProg) Core.dispatch fb
  core : CoreVaultCpiPremises s a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
    a.dexVault a.tokProg pay

/-- For `mkts = []`, `CoreVaultWithdrawPaymentContract` is definitionally identical to
    `CoreVaultWithdrawTrailPaymentContract ... []`. -/
theorem paymentContract_nil {s : SvmState}
    {percProg dex vaultPfl pda destTok mint dexVault tokProg : AccountView} {amount : UInt64}
    (h : CoreVaultWithdrawPaymentContract s percProg dex vaultPfl pda destTok mint dexVault tokProg amount) :
    CoreVaultWithdrawTrailPaymentContract s percProg dex vaultPfl pda destTok mint dexVault tokProg [] amount := by
  exact h

/-- Discharge `PayContractTrail a [] pay s` from `FlatPaymentHyps` via `Core.dispatch`. -/
theorem flat_pay_contract {a : Accs} {pay : UInt64} {s : SvmState}
    (H : FlatPaymentHyps a pay s) :
    PayContractTrail a [] pay s := by
  intro P fr pl step
  have ct := corePremises_frame H.core H.clear fr pl
  have hi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := H.room.2
    unfold StackStep at step
    omega
  have hpkClear := (H.clear a.percProg (by simp)).sub ABI.accKeyOffset 32 (by decide)
  have pk : accKey P a.percProg = accKey s a.percProg :=
    CpiBufAuto.readPubkey_outside_writes fr hpkClear.1 fun x hx hw => hpkClear.2 x hx hw
  obtain ⟨fb, handler⟩ := H.handler
  have hP : P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P a.percProg) Core.dispatch fb := by
    have cfg : P.cpiHandler = s.cpiHandler := by
      obtain ⟨m0, sp0, rfl⟩ := pl
      rfl
    rw [cfg, pk, handler]
  exact paymentContract_nil
    (core_discharges_CoreVaultWithdrawPaymentContract hi H.percMem hP ct)

/-- An all-inactive portfolio has zero summed `posPnl`. -/
theorem flat_posPnl_zero {a : Accs} {s : SvmState} (fresh : FreshHyp a s) :
    posPnlFrom a.vaultPfl.dataPtr s 0 = 0 := by
  have go : ∀ (k i : Nat), i + k = 8 → posPnlFrom a.vaultPfl.dataPtr s i = 0 := by
    intro k
    induction k with
    | zero =>
      intro i hk
      have hi : i = 8 := by omega
      subst hi
      exact posPnlFrom_ge8 a.vaultPfl.dataPtr s (by omega)
    | succ k ih =>
      intro i hk
      have hlt : i < 8 := by omega
      rw [posPnlFrom_lt8 a.vaultPfl.dataPtr s hlt]
      have hz := fresh.inact (UInt64.ofNat i) (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hlt)
      have e0 : ¬ ((0 : UInt8) != 0) := by decide
      rw [hz, ite_eq_right e0, ih (i + 1) (by omega)]
  exact go 8 0 (by omega)

/-- Flat-vault freshness lifts directly to `FreshHypN` with empty trailing market list `[]`. -/
theorem flat_fresh_nil {a : Accs} {ix : LeanSVM.ByteSlice} {s : SvmState}
    (fresh : FreshHyp a s) (bh : B1HypFull a ix s) :
    FreshHypN a.vault a.vaultPfl a.percProg a.percProg [] s.slot 0 s := by
  have hsum : posPnlSumAt s a.vaultPfl.dataPtr = 0 := flat_posPnl_zero fresh
  have hpow : (0 : Nat) < 2 ^ 64 := by decide
  refine FreshHypN.mk fresh.k1 fresh.k2 fresh.k3 fresh.k4 (by simp) trivial
    (fun m hm => absurd hm (by simp))
    (fun j hj hne => absurd (fresh.inact j hj) hne) ?_ bh.fit ?_
  · rw [hsum]
    exact hpow
  · rw [hsum]
    have := bh.fit
    omega

/-- Flat-vault layout lifts trivially to `LayTrail a ix []`. -/
theorem flat_layout_nil {a : Accs} {ix : LeanSVM.ByteSlice} (lay : Lay a ix) :
    LayTrail a ix [] :=
  ⟨lay, by simp, by simp, by simp, by simp⟩

/-- Flat-vault spot safety for 11 base accounts (`mkts = []`). -/
theorem flat_safety_nil {a : Accs} {ix : LeanSVM.ByteSlice} {s : SvmState}
    (lay : Lay a ix) (fresh : FreshHyp a s) :
    WithdrawSafety a [] 11 s :=
  TypedVaultWithdrawSpotSafety.flat_withdraw_safety
    (fun w hw => flat_count a 11 w (fresh.heap lay hw))
    (fun w hw => (fresh.heap lay hw).flat)
    (by decide) (by decide) (by decide)

/-- Complete hypotheses for a delayed withdrawal (`withdrawDelaySlots > 0`) on a flat vault
    (`mkts = []`, 11 base accounts, zero open LP legs) with Core CPI discharged from `Core.dispatch`. -/
structure DelayedFlatHyps (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) : Prop where
  delay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0
  pending : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0
  burnLe : s.readU64 (ix.ptr + 1) ≤
    s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
  matured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot
  hdr : Hdr input a ix progId s
  room : StackRoom s 2000
  align : s.stackSp.toNat % 8 = 0
  lay : Lay a ix
  nav : NavHyp a ix s.slot s
  fresh : FreshHyp a s
  burn : B1HypFull a ix s
  balances : BalHyps a
  payment : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a [] s
  core : 0 < (payoutOfFull a ix s).toNat → FlatPaymentHyps a (payoutOfFull a ix s) s

/-- Discharged handler-level delayed withdrawal on a flat vault (`withdrawDelaySlots > 0`, `mkts = []`):
    proves `handleWithdrawVault` succeeds, satisfies `WithdrawPostFull`, matches the exact capped
    payout formula, clears the queue on full drain, and discharges `PayContractTrail` via `Core.dispatch`. -/
theorem vault_withdraw_delayed_flat_exists {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice}
    {progId : Ptr} {s : SvmState} (H : DelayedFlatHyps input a ix progId s) :
    ∃ v, PercolatorVault.handleWithdrawVault input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a []) x) ∧
      payoutOfFull a ix s =
        (let live := payoutOf a ix s
         let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
         if live ≤ capLim then live else capLim) ∧
      (s.readU64 (ix.ptr + 1) =
        s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
        (payoutOfFull a ix s =
          (let live := payoutOf a ix s
           let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
           if live ≤ exitCap then live else exitCap)) ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) :=
  handleWithdrawVault_delayed_exists input a [] ix progId s
    H.delay H.pending H.burnLe H.matured (flat_safety_nil H.lay H.fresh)
    (HdrN.ofHdr H.hdr) H.room H.align (flat_layout_nil H.lay) H.nav
    (flat_fresh_nil H.fresh H.burn) H.burn H.balances H.payment
    (fun hpos => flat_pay_contract (H.core hpos))

/-- Discharged dispatcher-level delayed withdrawal on a flat vault (`PercolatorVault.dispatch`, op 3,
    `withdrawDelaySlots > 0`, `mkts = []`, zero open LP legs, any market status). -/
theorem vault_withdraw_delayed_flat_dispatch {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice}
    {progId : Ptr} {s : SvmState} (H : DelayedFlatHyps input a ix progId s)
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a []) x) ∧
      payoutOfFull a ix s =
        (let live := payoutOf a ix s
         let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
         if live ≤ capLim then live else capLim) ∧
      (s.readU64 (ix.ptr + 1) =
        s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
        (payoutOfFull a ix s =
          (let live := payoutOf a ix s
           let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
           if live ≤ exitCap then live else exitCap)) ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) := by
  obtain ⟨v, hrun, hpost, hcap, hclr⟩ := vault_withdraw_delayed_flat_exists H
  exact ⟨v, TypedVaultOpenDelayedDischarge.vault_dispatch_op3_of_handle
    (HdrN.ofHdr H.hdr) opcode hrun, hpost, hcap, hclr⟩

end Percolator.Verify.TypedVaultDelayedFlat

#print axioms Percolator.Verify.TypedVaultDelayedFlat.paymentContract_nil
#print axioms Percolator.Verify.TypedVaultDelayedFlat.flat_pay_contract
#print axioms Percolator.Verify.TypedVaultDelayedFlat.flat_posPnl_zero
#print axioms Percolator.Verify.TypedVaultDelayedFlat.flat_fresh_nil
#print axioms Percolator.Verify.TypedVaultDelayedFlat.flat_layout_nil
#print axioms Percolator.Verify.TypedVaultDelayedFlat.flat_safety_nil
#print axioms Percolator.Verify.TypedVaultDelayedFlat.vault_withdraw_delayed_flat_exists
#print axioms Percolator.Verify.TypedVaultDelayedFlat.vault_withdraw_delayed_flat_dispatch

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultDelayedFlat."
