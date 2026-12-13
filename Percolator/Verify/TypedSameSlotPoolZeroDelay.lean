import Percolator.Verify.TypedSameSlotPoolTypes
import Percolator.Verify.TypedInsWithdrawExists
import Percolator.Verify.TypedVaultWithdrawFinal
import Percolator.Verify.TypedVaultWithdrawFull

/-!
Explicit zero-delay theorems for Issue #138 (138I):
1. Uncapped pro-rata payout formulas when `withdrawDelaySlots = 0` (`wdPayNat` for
   insurance/buffer pools, `payoutOfFull_flat_eq` for flat vaults).
2. Exact positive-gain arithmetic witnesses accounting for the permanent `DEAD_SHARES = 1000`
   reserve on empty pools (`minted = d - 1000`) and the exact share-minting formula
   `sh = floorMulDiv d preSh preNav` on existing pools, with concrete numerical witnesses.
3. Handler-level compiled same-slot withdrawal existence witnesses for all three pool kinds
   (`handleWithdrawInsurance_exists`, `handleWithdrawBuffer_exists`, and
   `handleWithdrawVault_flat_cps` with `preIm = 0`), requiring ZERO `linkedCalleeProgs`
   (compatible with `serializeTxWithCpi`'s callback CPI model) and explicitly discharging the
   same-slot cooldown/lockup/delay gates (`lastDepositSlot = s.slot`).
-/

namespace Percolator.Verify.TypedSameSlotPoolZeroDelay

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule Percolator.PercolatorVault
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedInsWithdrawExists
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

/-- Positive-gain arithmetic witness (empty initial pool with permanent `DEAD_SHARES = 1000`
    reserve): depositing `d > 1000` mints `d - 1000` redeemable shares out of `d` total
    shares. After an intra-slot gain `g` with `(d + 1) * d ≤ (d - 1000) * (d + g)`, immediate
    zero-delay withdrawal yields strictly more than `d`. -/
theorem zero_delay_positive_gain_fresh_pool (slot d g : Nat) (hd : 1000 < d)
    (hgain : (d + 1) * d ≤ (d - 1000) * (d + g)) :
    eligible ⟨0, 0⟩ slot ⟨d - 1000, 0, slot, 0⟩ = d - 1000 ∧
    d < floorMulDiv (d - 1000) (d + g) d := by
  have hel := zero_delay_eligible slot ⟨d - 1000, 0, slot, 0⟩
  have hgt : d + 1 ≤ floorMulDiv (d - 1000) (d + g) d := by
    unfold floorMulDiv
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hgain
  exact ⟨hel, by omega⟩

/-- Concrete empty-pool witness (`DEAD_SHARES = 1000`): depositing `1_000_000` mints
    `999_000` redeemable shares, and after a `2_000` intra-slot gain, immediate zero-delay
    redemption pays `1_000_998 > 1_000_000`. -/
theorem zero_delay_positive_gain_fresh_pool_witness (slot : Nat) :
    eligible ⟨0, 0⟩ slot ⟨999000, 0, slot, 0⟩ = 999000 ∧
    floorMulDiv 999000 (1000000 + 2000) 1000000 = 1000998 ∧
    1000000 < floorMulDiv 999000 (1000000 + 2000) 1000000 := by
  refine ⟨zero_delay_eligible slot ⟨999000, 0, slot, 0⟩, by decide, by decide⟩

/-- Positive-gain arithmetic witness (non-empty pool with exact share-minting formula):
    a fresh depositor depositing `d` into `(preNav, preSh)` mints exactly
    `sh = floorMulDiv d preSh preNav` shares, and extracts strictly more than `d` on
    same-slot zero-delay withdrawal whenever `(d + 1) * (preSh + sh) ≤ sh * (preNav + d + g)`. -/
theorem zero_delay_positive_gain_existing_pool (slot preNav preSh d g : Nat)
    (hsh : 0 < floorMulDiv d preSh preNav)
    (hgain : (d + 1) * (preSh + floorMulDiv d preSh preNav) ≤
      floorMulDiv d preSh preNav * (preNav + d + g)) :
    let sh := floorMulDiv d preSh preNav
    eligible ⟨0, 0⟩ slot ⟨sh, 0, slot, 0⟩ = sh ∧
    d < floorMulDiv sh (preNav + d + g) (preSh + sh) := by
  dsimp only
  have hel := zero_delay_eligible slot ⟨floorMulDiv d preSh preNav, 0, slot, 0⟩
  have hden : 0 < preSh + floorMulDiv d preSh preNav := by omega
  have hgt : d + 1 ≤
      floorMulDiv (floorMulDiv d preSh preNav) (preNav + d + g) (preSh + floorMulDiv d preSh preNav) := by
    unfold floorMulDiv
    exact (Nat.le_div_iff_mul_le hden).mpr hgain
  exact ⟨hel, by omega⟩

/-- Concrete non-empty-pool witness: depositing `1_000_000` into `(1_000_000, 1_000_000)`
    mints `1_000_000` shares (`floorMulDiv 1000000 1000000 1000000`), and after a gain of `2`
    pays `1_000_001 > 1_000_000`. -/
theorem zero_delay_positive_gain_existing_pool_witness (slot : Nat) :
    let sh := floorMulDiv 1000000 1000000 1000000
    sh = 1000000 ∧
    eligible ⟨0, 0⟩ slot ⟨sh, 0, slot, 0⟩ = 1000000 ∧
    floorMulDiv sh (1000000 + 1000000 + 2) (1000000 + sh) = 1000001 ∧
    1000000 < floorMulDiv sh (1000000 + 1000000 + 2) (1000000 + sh) := by
  dsimp only
  have hsh : floorMulDiv 1000000 1000000 1000000 = 1000000 := by decide
  rw [hsh]
  exact ⟨rfl, zero_delay_eligible slot ⟨1000000, 0, slot, 0⟩, by decide, by decide⟩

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

/-- Handler-level compiled zero-delay same-slot withdrawal witness for the Insurance pool
    (`kind = 0`) with `lastDepositSlot = s.slot`, `cooldownSlots = 0`, `withdrawDelaySlots = 0`.
    Requires ZERO `linkedCalleeProgs` (compatible with `serializeTxWithCpi`'s callback CPI). -/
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
        (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins)) :
    WdConcl 0 IxOp.withdrawInsurance s input pool receipt dex mkt destTok mint vault tokProg
      percProg ix ins ∧
      wdPayNat s ix pool.dataPtr receipt.dataPtr ins =
        floorMulDiv (s.readU64 (ix.ptr + 1)).toNat ins.toNat
          (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat := by
  have _ := hSameSlot
  exact ⟨handleWithdrawInsurance_exists
      (wdHyps_of_zero_delay parsed guards room align receiptMem poolMem disjoint hCool0 hDel0
        market minOk pay),
    ins_zero_delay_wdPayNat s ix pool.dataPtr receipt.dataPtr ins hDel0 hFit⟩

/-- Handler-level compiled zero-delay same-slot withdrawal witness for the Buffer pool
    (`kind = 1`) with `lastDepositSlot = s.slot`, `cooldownSlots = 0`, `withdrawDelaySlots = 0`.
    Requires ZERO `linkedCalleeProgs` (compatible with `serializeTxWithCpi`'s callback CPI). -/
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
        (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins)) :
    WdConcl 1 IxOp.withdrawBuffer s input pool receipt dex mkt destTok mint vault tokProg
      percProg ix ins ∧
      wdPayNat s ix pool.dataPtr receipt.dataPtr ins =
        floorMulDiv (s.readU64 (ix.ptr + 1)).toNat ins.toNat
          (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat := by
  have _ := hSameSlot
  exact ⟨handleWithdrawBuffer_exists
      (wdHyps_of_zero_delay parsed guards room align receiptMem poolMem disjoint hCool0 hDel0
        market minOk pay),
    ins_zero_delay_wdPayNat s ix pool.dataPtr receipt.dataPtr ins hDel0 hFit⟩

/-- Handler-level compiled zero-delay same-slot withdrawal witness for a flat `PercolatorVault`
    (`preIm = 0`, `lockupSlots = 0`, `withdrawDelaySlots = 0`, `lastDepositSlot = s.slot`),
    discharging `NavHyp`'s lockup and `preIm = 0` same-slot guards without requiring
    `linkedCalleeProgs` (compatible with `serializeTxWithCpi`'s callback CPI model). -/
theorem vault_zero_delay_same_slot_withdraw_exists
    (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    {P : SvmState → Prop}
    (hdr : Hdr input a ix progId s) (room : MathSpecs.StackRoom s 600)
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
    (fh : FreshHyp a s) (h : B1Hyp a ix (capOf a s) s)
    (T : ∀ r u, r.toNat = floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
        (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpi a (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wall a) 80 s u →
      u.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
        s.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
          (if s.readU64 (ix.ptr + 1) ≥
              s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            then s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s.readU64 (ix.ptr + 1)) →
      ∃ v, hwCpi a r 0 0 u = .ok () v ∧ P v) :
    (∃ v, handleWithdrawVault input s = .ok () v ∧ P v) ∧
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
  exact ⟨handleWithdrawVault_flat_cps input a ix progId s hdr room align lay nh fh h T,
    payoutOfFull_flat_eq a ix s hDel0⟩

end Percolator.Verify.TypedSameSlotPoolZeroDelay

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolZeroDelay."

#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.ins_zero_delay_wdPayNat
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.vault_zero_delay_payoutOfFull
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.zero_delay_positive_gain_fresh_pool
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.zero_delay_positive_gain_fresh_pool_witness
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.zero_delay_positive_gain_existing_pool
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.zero_delay_positive_gain_existing_pool_witness
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.ins_zero_delay_same_slot_withdraw_exists
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.buf_zero_delay_same_slot_withdraw_exists
#print axioms Percolator.Verify.TypedSameSlotPoolZeroDelay.vault_zero_delay_same_slot_withdraw_exists
