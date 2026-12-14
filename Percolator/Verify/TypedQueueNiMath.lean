import Percolator.Verify.TypedCorePoolHistoryProjection
import Percolator.Verify.TypedWithdrawQueueNi
import Percolator.Verify.TypedWithdrawQueueNiAgave
import LeanSVM.Verify.Hygiene

/-!
# Shared payout non-interference math and protected-receipt predicates

Pure arithmetic and Agave commit-frame helpers shared across the compiled
`InsuranceModule.dispatch` (insurance and buffer pools) and
`PercolatorVault.dispatch` queue non-interference traces. No abstract
`OtherTrace` model is used here or downstream.
-/

namespace Percolator.Verify.TypedQueueNiMath

open LeanSVM LeanSVM.Verify Percolator InsuranceModule PercolatorVault
open Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedWithdrawQueueNi (Matured matured_mono)
open Percolator.Verify.TypedWithdrawQueueNiAgave (fieldNat receipt_readOnly_frame)

/-- Exact matured claimable payout `min(floor(b * cash / totalShares), exitCap)`
used by insurance pools (`cash = I`), buffer pools (`cash = B`), and
`PercolatorVault` (`cash = capital + totalLockedMm`). -/
def claimPayout (b cash totalShares exitCap : Nat) : Nat :=
  min (b * cash / totalShares) exitCap

/-- Exact prorated queued withdrawal payout for any partial or full burn
`0 < burn ≤ pending`: `min(floor(burn * cash / totalShares), floor(burn * exitCap / pending))`. -/
def proratedClaimPayout (burn cash totalShares exitCap pending : Nat) : Nat :=
  claimPayout burn cash totalShares (burn * exitCap / pending)

/-- On a full burn `burn = pending > 0`, `proratedClaimPayout` reduces to `claimPayout`. -/
theorem proratedClaimPayout_full {cash totalShares exitCap pending : Nat} (hP : 0 < pending) :
    proratedClaimPayout pending cash totalShares exitCap pending =
      claimPayout pending cash totalShares exitCap := by
  unfold proratedClaimPayout
  rw [Nat.mul_div_cancel_left exitCap hP]

/-- Monotonicity of `claimPayout` from non-decreasing cash-per-share ratio. -/
theorem claimPayout_mono_of_ratio {b cash0 S0 cash1 S1 exitCap : Nat}
    (hS0 : 0 < S0) (hS1 : 0 < S1) (hRatio : cash0 * S1 ≤ cash1 * S0) :
    claimPayout b cash0 S0 exitCap ≤ claimPayout b cash1 S1 exitCap := by
  have hDiv : b * cash0 / S0 ≤ b * cash1 / S1 := by
    rw [Nat.le_div_iff_mul_le hS1]
    apply Nat.le_of_mul_le_mul_right (c := S0) _ hS0
    calc b * cash0 / S0 * S1 * S0
        = (b * cash0 / S0 * S0) * S1 := by ac_rfl
      _ ≤ (b * cash0) * S1 := Nat.mul_le_mul_right S1 (Nat.div_mul_le_self _ _)
      _ = b * (cash0 * S1) := by ac_rfl
      _ ≤ b * (cash1 * S0) := Nat.mul_le_mul_left b hRatio
      _ = b * cash1 * S0 := by ac_rfl
  unfold claimPayout
  omega

/-- Monotonicity of `proratedClaimPayout` for any partial or full burn `burn`. -/
theorem proratedClaimPayout_mono_of_ratio {burn cash0 S0 cash1 S1 exitCap pending : Nat}
    (hS0 : 0 < S0) (hS1 : 0 < S1) (hRatio : cash0 * S1 ≤ cash1 * S0) :
    proratedClaimPayout burn cash0 S0 exitCap pending ≤
      proratedClaimPayout burn cash1 S1 exitCap pending :=
  claimPayout_mono_of_ratio hS0 hS1 hRatio

/-- Floor-minted deposit preserves both cash-per-share and combined-NAV-per-share
ratios, even when `cash ≤ nav` (e.g., active insurance fronting `F > 0`). -/
theorem deposit_ratio_mono {cash nav S amt m : Nat}
    (hS : 0 < S) (hNav : 0 < nav) (hLe : cash ≤ nav) (hMint : m = amt * S / nav) :
    cash * (S + m) ≤ (cash + amt) * S ∧ nav * (S + m) ≤ (nav + amt) * S := by
  have hm : m * nav ≤ amt * S := by
    rw [hMint]
    exact Nat.div_mul_le_self _ _
  have hNavMono : nav * (S + m) ≤ (nav + amt) * S := by
    calc nav * (S + m) = nav * S + m * nav := by
          rw [Nat.mul_add, Nat.mul_comm nav m]
      _ ≤ nav * S + amt * S := Nat.add_le_add_left hm _
      _ = (nav + amt) * S := (Nat.add_mul nav amt S).symm
  have hCashMono : cash * (S + m) ≤ (cash + amt) * S := by
    have hcm : cash * m ≤ m * nav := by
      rw [Nat.mul_comm cash m]
      exact Nat.mul_le_mul_left m hLe
    calc cash * (S + m) = cash * S + cash * m := Nat.mul_add cash S m
      _ ≤ cash * S + amt * S := Nat.add_le_add_left (Nat.le_trans hcm hm) _
      _ = (cash + amt) * S := (Nat.add_mul cash amt S).symm
  have _ := hS
  have _ := hNav
  exact ⟨hCashMono, hNavMono⟩

/-- Capped cash-only withdrawal preserves both cash-per-share and combined-NAV
ratios, even with active fronting `F > 0`. -/
theorem withdraw_ratio_mono {cash F S w p : Nat}
    (hS : 0 < S) (hW : w ≤ S) (hPay : p ≤ w * cash / S) :
    cash * (S - w) ≤ (cash - p) * S ∧
      (cash + F) * (S - w) ≤ (cash - p + F) * S := by
  have hpS : p * S ≤ w * cash :=
    Nat.le_trans (Nat.mul_le_mul_right S hPay) (Nat.div_mul_le_self _ _)
  have hpLe : p ≤ cash := by
    apply Nat.le_of_mul_le_mul_right (c := S) _ hS
    have hSC : w * cash ≤ cash * S := by
      rw [Nat.mul_comm cash S]
      exact Nat.mul_le_mul_right cash hW
    exact Nat.le_trans hpS hSC
  have hCash : cash * (S - w) ≤ (cash - p) * S := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
    have hComm : cash * w = w * cash := Nat.mul_comm cash w
    omega
  have hComb : (cash + F) * (S - w) ≤ (cash - p + F) * S := by
    have hF : F * (S - w) ≤ F * S := Nat.mul_le_mul_left F (Nat.sub_le S w)
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add hCash hF
  exact ⟨hCash, hComb⟩

/-- Any `InsPoolStep` that does not increase fronted debt preserves live cash per
share `I / S`, even when pre-existing fronting `F > 0`. -/
theorem insPoolStep_cash_ratio_of_no_fronting {cap : Nat} {a b : Nat × Nat × Nat × Bool}
    (step : InsPoolStep cap a b) (hS : 0 < a.2.2.1) (hNoFront : b.2.1 ≤ a.2.1) :
    a.1 * b.2.2.1 ≤ b.1 * a.2.2.1 := by
  cases step with
  | deposit I F S amt res hNav =>
    exact (deposit_ratio_mono hS hNav (Nat.le_add_right I F) rfl).1
  | donate I F S amt res =>
    exact Nat.mul_le_mul_right S (Nat.le_add_right I amt)
  | withdraw I F S w p res hLt hPay =>
    exact (withdraw_ratio_mono (F := F) hS (Nat.le_of_lt hLt) hPay).1
  | fronting I F S fromIns hLe _ =>
    dsimp only at hNoFront ⊢
    have hz : fromIns = 0 := by omega
    subst hz
    simp only [Nat.sub_zero, Nat.le_refl]
  | repay I F S rep res _ =>
    exact Nat.mul_le_mul_right S (Nat.le_add_right I rep)
  | resolveSweep I F S res =>
    exact Nat.le_refl _

/-- Combined-NAV payout never shrinks across any unresolved `InsPoolTrace`,
even when arbitrary fronting and repayments occur. -/
theorem insPoolTrace_combined_payout_mono {cap b xCap : Nat}
    {I0 F0 S0 I1 F1 S1 : Nat} (hS0 : 0 < S0)
    (trace : InsPoolTrace cap (I0, F0, S0, false) (I1, F1, S1, false)) :
    claimPayout b (I0 + F0) S0 xCap ≤ claimPayout b (I1 + F1) S1 xCap := by
  have hS1 : 0 < S1 :=
    TypedCorePoolNavComplete.insPoolTrace_positive trace hS0
  have hRatio : (I0 + F0) * S1 ≤ (I1 + F1) * S0 :=
    (insPoolTrace_nav_nondecreasing hS0 trace).2 rfl
  exact claimPayout_mono_of_ratio hS0 hS1 hRatio

/-- When fronted debt is repaid (`F1 = 0`) at the endpoint of an unresolved
`InsPoolTrace`, live cash payout `min(floor(b * I / S), xCap)` never shrinks
even if arbitrary fronting occurred mid-trace. -/
theorem insPoolTrace_repaid_cash_payout_mono {cap b xCap : Nat}
    {I0 F0 S0 I1 S1 : Nat} (hS0 : 0 < S0)
    (trace : InsPoolTrace cap (I0, F0, S0, false) (I1, 0, S1, false)) :
    claimPayout b I0 S0 xCap ≤ claimPayout b I1 S1 xCap := by
  have hS1 : 0 < S1 :=
    TypedCorePoolNavComplete.insPoolTrace_positive trace hS0
  have hRatio : (I0 + F0) * S1 ≤ (I1 + 0) * S0 :=
    (insPoolTrace_nav_nondecreasing hS0 trace).2 rfl
  rw [Nat.add_zero] at hRatio
  have hCash : I0 * S1 ≤ I1 * S0 :=
    Nat.le_trans (Nat.mul_le_mul_right S1 (Nat.le_add_right I0 F0)) hRatio
  exact claimPayout_mono_of_ratio hS0 hS1 hCash

/-- Even while fronting is actively open (`F1 * 10000 ≤ (I1 + F1) * cap`), live
cash payout satisfies the exact fronting-floor lower bound. -/
theorem insPoolTrace_fronting_floor_payout {cap b xCap : Nat}
    {I0 F0 S0 I1 F1 S1 : Nat} (hS0 : 0 < S0) (hCapLe : cap ≤ 10000)
    (hFrontCap : F1 * 10000 ≤ (I1 + F1) * cap)
    (trace : InsPoolTrace cap (I0, F0, S0, false) (I1, F1, S1, false)) :
    claimPayout b ((10000 - cap) * (I0 + F0)) (10000 * S0) xCap ≤
      claimPayout b I1 S1 xCap := by
  have hS1 : 0 < S1 :=
    TypedCorePoolNavComplete.insPoolTrace_positive trace hS0
  have hRatio : (I0 + F0) * S1 ≤ (I1 + F1) * S0 :=
    (insPoolTrace_nav_nondecreasing hS0 trace).2 rfl
  have hFloor : (10000 - cap) * (I1 + F1) ≤ 10000 * I1 := by
    have hMul : (10000 - cap) * (I1 + F1) + cap * (I1 + F1) = 10000 * (I1 + F1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hCapLe]
    have hFC : F1 * 10000 ≤ cap * (I1 + F1) := by
      simpa only [Nat.mul_comm] using hFrontCap
    have hDist : 10000 * (I1 + F1) = 10000 * I1 + F1 * 10000 := by
      rw [Nat.mul_add, Nat.mul_comm 10000 F1]
    omega
  have hBig : (10000 - cap) * (I0 + F0) * S1 ≤ I1 * (10000 * S0) := by
    calc (10000 - cap) * (I0 + F0) * S1
        = (10000 - cap) * ((I0 + F0) * S1) := Nat.mul_assoc _ _ _
      _ ≤ (10000 - cap) * ((I1 + F1) * S0) := Nat.mul_le_mul_left _ hRatio
      _ = ((10000 - cap) * (I1 + F1)) * S0 := (Nat.mul_assoc _ _ _).symm
      _ ≤ (10000 * I1) * S0 := Nat.mul_le_mul_right S0 hFloor
      _ = I1 * (10000 * S0) := by ac_rfl
  exact claimPayout_mono_of_ratio (by omega) hS1 hBig

/-- Ratio transitivity across two positive-share transitions. -/
theorem ratio_trans {a0 s0 a1 s1 a2 s2 : Nat} (h1 : 0 < s1)
    (r01 : a0 * s1 ≤ a1 * s0) (r12 : a1 * s2 ≤ a2 * s1) :
    a0 * s2 ≤ a2 * s0 := by
  apply Nat.le_of_mul_le_mul_right (c := s1) _ h1
  calc a0 * s2 * s1 = (a0 * s1) * s2 := by ac_rfl
    _ ≤ (a1 * s0) * s2 := Nat.mul_le_mul_right s2 r01
    _ = (a1 * s2) * s0 := by ac_rfl
    _ ≤ (a2 * s1) * s0 := Nat.mul_le_mul_right s0 r12
    _ = a2 * s0 * s1 := by ac_rfl

/-- Serialized protected insurance/buffer receipt bound on `c : Chain`. -/
def ProtectedInsReceipt (c : Chain) (progId pool rKey pOwner : Pubkey)
    (b p unlock xCap lastDep : Nat) : Prop :=
  ∃ acct : ChainAcct,
    c.accts rKey = some acct ∧ acct.owner = progId ∧
    acct.data.size = InsRecOff.size.toNat ∧
    byteArrayReadU32 acct.data 0 = MAGIC_INS_RECPT ∧
    byteArrayReadPubkey acct.data InsRecOff.pool.toNat = pool ∧
    byteArrayReadPubkey acct.data InsRecOff.owner.toNat = pOwner ∧
    fieldNat acct InsRecOff.shares = b ∧
    fieldNat acct InsRecOff.pendingWithdrawShares = p ∧
    fieldNat acct InsRecOff.withdrawUnlockSlot = unlock ∧
    fieldNat acct InsRecOff.exitCapPayout = xCap ∧
    fieldNat acct InsRecOff.lastDepositSlot = lastDep

/-- Serialized protected `PercolatorVault` receipt bound on `c : Chain`. -/
def ProtectedVaultReceipt (c : Chain) (progId vault rKey pOwner : Pubkey)
    (b p unlock xCap lastDep : Nat) : Prop :=
  ∃ acct : ChainAcct,
    c.accts rKey = some acct ∧ acct.owner = progId ∧
    acct.data.size = PvRecOff.size.toNat ∧
    byteArrayReadU32 acct.data 0 = MAGIC_PVREC ∧
    byteArrayReadPubkey acct.data PvRecOff.vault.toNat = vault ∧
    byteArrayReadPubkey acct.data PvRecOff.owner.toNat = pOwner ∧
    fieldNat acct PvRecOff.shares = b ∧
    fieldNat acct PvRecOff.pendingWithdrawShares = p ∧
    fieldNat acct PvRecOff.withdrawUnlockSlot = unlock ∧
    fieldNat acct PvRecOff.exitCapPayout = xCap ∧
    fieldNat acct PvRecOff.lastDepositSlot = lastDep

/-- Unchanged account image preserves a protected insurance/buffer receipt. -/
theorem protectedInsReceipt_of_acct_eq {c c' : Chain} {progId pool rKey pOwner : Pubkey}
    {b p unlock xCap lastDep : Nat}
    (h : ProtectedInsReceipt c progId pool rKey pOwner b p unlock xCap lastDep)
    (hEq : c'.accts rKey = c.accts rKey) :
    ProtectedInsReceipt c' progId pool rKey pOwner b p unlock xCap lastDep := by
  obtain ⟨acct, hPres, hRest⟩ := h
  exact ⟨acct, hEq.trans hPres, hRest⟩

/-- Unchanged account image preserves a protected vault receipt. -/
theorem protectedVaultReceipt_of_acct_eq {c c' : Chain} {progId vault rKey pOwner : Pubkey}
    {b p unlock xCap lastDep : Nat}
    (h : ProtectedVaultReceipt c progId vault rKey pOwner b p unlock xCap lastDep)
    (hEq : c'.accts rKey = c.accts rKey) :
    ProtectedVaultReceipt c' progId vault rKey pOwner b p unlock xCap lastDep := by
  obtain ⟨acct, hPres, hRest⟩ := h
  exact ⟨acct, hEq.trans hPres, hRest⟩

/-- Read-only meta condition preserves `rKey` across `executeChainTxnWithCpi`. -/
theorem executeChainTxnWithCpi_readOnly_eq (c : Chain) (progId : Pubkey)
    (prog : Ptr → SolanaM Unit) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {rKey : Pubkey}
    (hRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey) :
    (executeChainTxnWithCpi c progId prog metas sg ix hCpi).accts rKey = c.accts rKey := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases prog ACC_MEM_LO (serializeTxWithCpi c metas sg ix progId hCpi) with
  | err _ _ => rfl
  | ok _ post => exact receipt_readOnly_frame c metas sg post hRO

/-- Clock monotonicity for `executeChainTxnWithCpi`. -/
theorem executeChainTxnWithCpi_slot_eq (c : Chain) (progId : Pubkey)
    (prog : Ptr → SolanaM Unit) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) :
    (executeChainTxnWithCpi c progId prog metas sg ix hCpi).slot = c.slot := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases prog ACC_MEM_LO (serializeTxWithCpi c metas sg ix progId hCpi) with
  | err _ _ => rfl
  | ok _ _ => rfl

/-- Maturity survives any non-decreasing slot transition. -/
theorem matured_of_slot_le {u d cd : Nat} {c0 c1 : Chain}
    (hM : Matured u d cd c0.slot.toNat) (hLe : c0.slot ≤ c1.slot) :
    Matured u d cd c1.slot.toNat :=
  matured_mono hM (UInt64.le_iff_toNat_le.mp hLe)

#print axioms claimPayout_mono_of_ratio
#print axioms proratedClaimPayout_full
#print axioms proratedClaimPayout_mono_of_ratio
#print axioms deposit_ratio_mono
#print axioms withdraw_ratio_mono
#print axioms insPoolStep_cash_ratio_of_no_fronting
#print axioms insPoolTrace_combined_payout_mono
#print axioms insPoolTrace_repaid_cash_payout_mono
#print axioms insPoolTrace_fronting_floor_payout
#print axioms ratio_trans

end Percolator.Verify.TypedQueueNiMath

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedQueueNiMath."
