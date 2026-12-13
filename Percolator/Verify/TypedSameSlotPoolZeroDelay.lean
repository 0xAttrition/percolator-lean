import Percolator.Verify.TypedSameSlotPoolTypes
import Percolator.Verify.TypedInsWithdrawPayment
import Percolator.Verify.TypedVaultWithdrawFinal
import Percolator.Verify.TypedVaultWithdrawFull

/-!
Explicit zero-delay theorems for Issue #138 (138I):
1. Uncapped pro-rata payout formulas when `withdrawDelaySlots = 0` (`wdPayNat` for
   insurance/buffer pools, `payoutOfFull_flat_eq` for flat vaults).
2. Positive-gain arithmetic witnesses showing strictly positive net extraction
   (`payout > deposit`) in the same slot when `cooldownSlots = 0` / `lockupSlots = 0`
   and `withdrawDelaySlots = 0`.
3. Compiled same-slot withdrawal existence witnesses for all three pool kinds
   (`handleWithdrawInsurance_payment_exists`, `handleWithdrawBuffer_payment_exists`,
   and `handleWithdrawVault_flat_exists` with `preIm = 0`), explicitly discharging
   the same-slot cooldown/lockup/delay gates (`lastDepositSlot = s.slot`) in
   committed payment-contract CPI mode (distinguished from identity-CPI fixtures).
-/

namespace Percolator.Verify.TypedSameSlotPoolZeroDelay

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule Percolator.PercolatorVault
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedInsWithdrawPayment
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull

/-- When `withdrawDelaySlots = 0`, `wdPayNat` equals the uncapped pro-rata payout
    `floorMulDiv burn ins totalShares`. -/
theorem ins_zero_delay_wdPayNat (s : SvmState) (ix : LeanSVM.ByteSlice) (pData rData : Ptr)
    (ins : UInt64) (hdel : s.readU64 (pData + InsPoolOff.withdrawDelaySlots) = 0)
    (hfit : floorMulDiv (s.readU64 (ix.ptr + 1)).toNat ins.toNat
      (s.readU64 (pData + InsPoolOff.totalShares)).toNat ≤ 2 ^ 64 - 1) :
    wdPayNat s ix pData rData ins =
      floorMulDiv (s.readU64 (ix.ptr + 1)).toNat ins.toNat
        (s.readU64 (pData + InsPoolOff.totalShares)).toNat := by
  unfold wdPayNat capNat
  simp only [hdel, show ¬ (0 : UInt64) > 0 from by decide, ↓reduceIte]
  exact Nat.min_eq_left hfit

/-- When `withdrawDelaySlots = 0`, `payoutOfFull` reduces to the uncapped flat vault payout
    `payoutOf`. -/
theorem vault_zero_delay_payoutOfFull (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState)
    (hdel : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) = 0) :
    payoutOfFull a ix s = payoutOf a ix s :=
  payoutOfFull_flat_eq a ix s hdel

/-- Positive-gain arithmetic witness (empty initial pool): a fresh depositor depositing
    `d > 0` for `d` shares who sees any positive gain `g > 0` in the same slot receives
    strictly more than `d` on immediate zero-delay withdrawal. -/
theorem zero_delay_positive_gain_fresh_pool (slot d g : Nat) (hd : 0 < d) (hg : 0 < g) :
    eligible ⟨0, 0⟩ slot ⟨d, 0, slot, 0⟩ = d ∧
    floorMulDiv d (d + g) d = d + g ∧
    d < floorMulDiv d (d + g) d := by
  have hel := zero_delay_eligible slot ⟨d, 0, slot, 0⟩
  have hdiv : floorMulDiv d (d + g) d = d + g := by
    unfold floorMulDiv
    exact Nat.mul_div_cancel_left (d + g) hd
  exact ⟨hel, hdiv, by omega⟩

/-- Positive-gain arithmetic witness (non-empty pool): a fresh depositor who mints `sh > 0`
    shares on top of `preSh` shares against `preNav + d` capital extracts strictly more than
    `d` on same-slot zero-delay withdrawal whenever the intra-slot gain `g` satisfies
    `sh * (preNav + d + g) ≥ (d + 1) * (preSh + sh)`. -/
theorem zero_delay_positive_gain_existing_pool (slot preNav preSh d sh g : Nat)
    (hsh : 0 < sh) (hgain : (d + 1) * (preSh + sh) ≤ sh * (preNav + d + g)) :
    eligible ⟨0, 0⟩ slot ⟨sh, 0, slot, 0⟩ = sh ∧
    d < floorMulDiv sh (preNav + d + g) (preSh + sh) := by
  have hel := zero_delay_eligible slot ⟨sh, 0, slot, 0⟩
  have hden : 0 < preSh + sh := by omega
  have hgt : d + 1 ≤ floorMulDiv sh (preNav + d + g) (preSh + sh) := by
    unfold floorMulDiv
    exact (Nat.le_div_iff_mul_le hden).mpr hgain
  exact ⟨hel, by omega⟩

/-- Zero-delay `WdHyps` builder: when `cooldownSlots = 0` and `withdrawDelaySlots = 0`,
    same-slot withdrawal (`lastDepositSlot = s.slot`) discharges both timing gates with
    zero wait. -/
private theorem wdHyps_of_zero_delay {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView} {progId : Ptr}
    {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (parsed : Parsed10 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg
      progId ix)
    (guards : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix)
    (room : MathSpecs.StackRoom s 96) (align : s.stackSp.toNat % 8 = 0)
    (receiptMem : WireAuto.CpiBufAuto.inAccMem (AccountView.dataPtr receipt) 136)
    (poolMem : WireAuto.CpiBufAuto.inAccMem (AccountView.dataPtr pool) 168)
    (disjoint : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤
        (AccountView.dataPtr receipt).toNat ∨
      (AccountView.dataPtr receipt).toNat + 136 ≤
        (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat)
    (hCool0 : s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) = 0)
    (hDel0 : s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) = 0)
    (market : ∀ t, MemStackOr s t (fun _ => False) →
      wdIns kind percProg mkt (AccountView.dataPtr pool) t = .ok ins t)
    (minOk : (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0).toNat ≤
      wdPayNat s ix pool.dataPtr receipt.dataPtr ins)
    (pay : ∀ tE, WdKept (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) 96 s tE →
      0 < wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins →
      PayPre tE kind pool dex mkt destTok mint vault tokProg percProg (AccountView.dataPtr pool)
        (AccountView.dataPtr receipt)
        (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins)) :
    WdHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg
      progId ix ins :=
  ⟨parsed, guards, room, align, receiptMem, poolMem, disjoint,
    fun h => absurd (hCool0 ▸ h) (by decide),
    fun h => absurd (hDel0 ▸ h) (by decide),
    market, minOk, pay⟩

/-- Compiled zero-delay same-slot withdrawal existence witness for the Insurance pool
    (`kind = 0`) with `lastDepositSlot = s.slot`, `cooldownSlots = 0`, `withdrawDelaySlots = 0`,
    and committed payment-contract CPI mode (`link`). -/
theorem ins_zero_delay_same_slot_withdraw_exists
    {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView} {progId : Ptr}
    {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (parsed : Parsed10 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg
      progId ix)
    (guards : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix)
    (room : MathSpecs.StackRoom s 96) (align : s.stackSp.toNat % 8 = 0)
    (receiptMem : WireAuto.CpiBufAuto.inAccMem (AccountView.dataPtr receipt) 136)
    (poolMem : WireAuto.CpiBufAuto.inAccMem (AccountView.dataPtr pool) 168)
    (disjoint : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤
        (AccountView.dataPtr receipt).toNat ∨
      (AccountView.dataPtr receipt).toNat + 136 ≤
        (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat)
    (hSameSlot : s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) = s.slot)
    (hCool0 : s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) = 0)
    (hDel0 : s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) = 0)
    (hFit : floorMulDiv (s.readU64 (ix.ptr + 1)).toNat ins.toNat
      (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat ≤ 2 ^ 64 - 1)
    (market : ∀ t, MemStackOr s t (fun _ => False) →
      wdIns 0 percProg mkt (AccountView.dataPtr pool) t = .ok ins t)
    (minOk : (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0).toNat ≤
      wdPayNat s ix pool.dataPtr receipt.dataPtr ins)
    (pay : ∀ tE, WdKept (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) 96 s tE →
      0 < wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins →
      PayPre tE 0 pool dex mkt destTok mint vault tokProg percProg (AccountView.dataPtr pool)
        (AccountView.dataPtr receipt)
        (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins))
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra 0 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    WdPayConcl 0 s input pool receipt mkt destTok vault ix ins ∧
      wdPayNat s ix pool.dataPtr receipt.dataPtr ins =
        floorMulDiv (s.readU64 (ix.ptr + 1)).toNat ins.toNat
          (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat := by
  have _ := hSameSlot
  exact ⟨handleWithdrawInsurance_payment_exists
      (wdHyps_of_zero_delay parsed guards room align receiptMem poolMem disjoint hCool0 hDel0
        market minOk pay) X link,
    ins_zero_delay_wdPayNat s ix pool.dataPtr receipt.dataPtr ins hDel0 hFit⟩

/-- Compiled zero-delay same-slot withdrawal existence witness for the Buffer pool
    (`kind = 1`) with `lastDepositSlot = s.slot`, `cooldownSlots = 0`, `withdrawDelaySlots = 0`,
    and committed payment-contract CPI mode (`link`). -/
theorem buf_zero_delay_same_slot_withdraw_exists
    {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView} {progId : Ptr}
    {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (parsed : Parsed10 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg
      progId ix)
    (guards : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix)
    (room : MathSpecs.StackRoom s 96) (align : s.stackSp.toNat % 8 = 0)
    (receiptMem : WireAuto.CpiBufAuto.inAccMem (AccountView.dataPtr receipt) 136)
    (poolMem : WireAuto.CpiBufAuto.inAccMem (AccountView.dataPtr pool) 168)
    (disjoint : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤
        (AccountView.dataPtr receipt).toNat ∨
      (AccountView.dataPtr receipt).toNat + 136 ≤
        (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat)
    (hSameSlot : s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) = s.slot)
    (hCool0 : s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) = 0)
    (hDel0 : s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) = 0)
    (hFit : floorMulDiv (s.readU64 (ix.ptr + 1)).toNat ins.toNat
      (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat ≤ 2 ^ 64 - 1)
    (market : ∀ t, MemStackOr s t (fun _ => False) →
      wdIns 1 percProg mkt (AccountView.dataPtr pool) t = .ok ins t)
    (minOk : (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0).toNat ≤
      wdPayNat s ix pool.dataPtr receipt.dataPtr ins)
    (pay : ∀ tE, WdKept (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) 96 s tE →
      0 < wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins →
      PayPre tE 1 pool dex mkt destTok mint vault tokProg percProg (AccountView.dataPtr pool)
        (AccountView.dataPtr receipt)
        (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins))
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra 1 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    WdPayConcl 1 s input pool receipt mkt destTok vault ix ins ∧
      wdPayNat s ix pool.dataPtr receipt.dataPtr ins =
        floorMulDiv (s.readU64 (ix.ptr + 1)).toNat ins.toNat
          (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat := by
  have _ := hSameSlot
  exact ⟨handleWithdrawBuffer_payment_exists
      (wdHyps_of_zero_delay parsed guards room align receiptMem poolMem disjoint hCool0 hDel0
        market minOk pay) X link,
    ins_zero_delay_wdPayNat s ix pool.dataPtr receipt.dataPtr ins hDel0 hFit⟩

/-- Compiled zero-delay same-slot withdrawal existence witness for a flat `PercolatorVault`
    (`preIm = 0`, `lockupSlots = 0`, `withdrawDelaySlots = 0`, `lastDepositSlot = s.slot`),
    discharging `NavHyp`'s lockup and `preIm = 0` same-slot guards and invoking
    `handleWithdrawVault_flat_exists` with `payoutOfFull = payoutOf`. -/
theorem vault_zero_delay_same_slot_withdraw_exists
    (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hdr : Hdr input a ix progId s) (room : MathSpecs.StackRoom s 2000)
    (align : s.stackSp.toNat % 8 = 0) (lay : Lay a ix)
    (hSameSlot : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.lastDepositSlot) = s.slot)
    (hLock0 : s.readU64 (AccountView.dataPtr a.vault + PvOff.lockupSlots) = 0)
    (hDel0 : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) = 0)
    (hPreIm0 : s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) = 0)
    (hPend : (if s.readU64 (ix.ptr + 1) ≥
          s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
        then s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
        else s.readU64 (ix.ptr + 1)).toNat ≤
      (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares)).toNat)
    (fh : FreshHyp a s) (h : B1Hyp a ix (capOf a s) s) (BH : BalHyps a)
    (PH : 0 < (payoutOf a ix s).toNat → PayHyps a ix s)
    (C : 0 < (payoutOf a ix s).toNat → PayContract a ix s) :
    (∃ v, handleWithdrawVault input s = .ok () v ∧
      WithdrawPost a ix s v (fun x => Wall a x ∨ CpiFoot s (Seven a) x)) ∧
      payoutOfFull a ix s = payoutOf a ix s := by
  have nh : NavHyp a ix s.slot s := by
    refine ⟨?_, ?_, ?_, hPend⟩
    · rw [hLock0]
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hlt := (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.lastDepositSlot)).toNat_lt
      omega
    · rw [hSameSlot, hLock0, UInt64.add_zero]
      simp only [decide_eq_true_eq]
      exact UInt64.le_refl _
    · simp only [hPreIm0, beq_self_eq_true, Bool.true_or]
  exact ⟨handleWithdrawVault_flat_exists input a ix progId s hdr room align lay nh fh h BH PH C,
    payoutOfFull_flat_eq a ix s hDel0⟩

end Percolator.Verify.TypedSameSlotPoolZeroDelay

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolZeroDelay."

#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.ins_zero_delay_wdPayNat
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.vault_zero_delay_payoutOfFull
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.zero_delay_positive_gain_fresh_pool
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.zero_delay_positive_gain_existing_pool
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.ins_zero_delay_same_slot_withdraw_exists
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.buf_zero_delay_same_slot_withdraw_exists
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.vault_zero_delay_same_slot_withdraw_exists
