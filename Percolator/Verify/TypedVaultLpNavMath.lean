import Percolator.Verify.TypedVaultDepositNoDilution
import Percolator.Verify.TypedOpenOwnerScopedHistory

/-!
Vault LP realized-equity NAV-per-share non-dilution arithmetic and small compiled
`PercolatorVault` gate helpers (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpNavMath

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition

/-- Realized equity of a Core portfolio account: free `capital` plus `totalLockedMm`. -/
def VaultRealizedEquity (a : ChainAcct) : Nat :=
  (pflOf a).capital.toNat + (pflOf a).totalLockedMm.toNat

/-- Cross-multiplied exact non-decreasing realized NAV per share (`E / S ≤ E' / S'`). -/
def NavPerShareNonDecreasing (eqBefore eqAfter shBefore shAfter : Nat) : Prop :=
  shAfter * eqBefore ≤ shBefore * eqAfter

theorem navPerShare_nonDecreasing_refl (eq sh : Nat) :
    NavPerShareNonDecreasing eq eq sh sh :=
  Nat.le_refl _

theorem navPerShare_nonDecreasing_trans {e0 e1 e2 s0 s1 s2 : Nat}
    (hs1 : 0 < s1) (h01 : NavPerShareNonDecreasing e0 e1 s0 s1)
    (h12 : NavPerShareNonDecreasing e1 e2 s1 s2) :
    NavPerShareNonDecreasing e0 e2 s0 s2 := by
  unfold NavPerShareNonDecreasing at h01 h12 ⊢
  have hL : s2 * e0 * s1 ≤ s0 * e2 * s1 := by
    calc s2 * e0 * s1
        = s2 * (s1 * e0) := by ac_rfl
      _ ≤ s2 * (s0 * e1) := Nat.mul_le_mul_left s2 h01
      _ = s0 * (s2 * e1) := by ac_rfl
      _ ≤ s0 * (s1 * e2) := Nat.mul_le_mul_left s0 h12
      _ = s0 * e2 * s1 := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hL hs1

/-- Floor-minted vault deposit never dilutes incumbent realized NAV per share. -/
theorem navPerShare_nonDecreasing_of_deposit {amount shBefore eqBefore minted : Nat}
    (hS : 0 < shBefore) (hE : 0 < eqBefore) (hm : minted = amount * shBefore / eqBefore) :
    NavPerShareNonDecreasing eqBefore (eqBefore + amount) shBefore (shBefore + minted) :=
  (TypedVaultDepositNoDilution.deposit_pool_bounds amount shBefore eqBefore minted hS hE hm).2.1

/-- Floor-minted vault deposit never dilutes incumbent realized NAV per share, including when
`loadFreshPvNav` uses `navDep ≥ eqBefore` (higher mark-inclusive deposit NAV mints fewer shares). -/
theorem navPerShare_nonDecreasing_of_deposit_ge {amount shBefore eqBefore navDep minted : Nat}
    (hLe : eqBefore ≤ navDep) (hm : minted = amount * shBefore / navDep) :
    NavPerShareNonDecreasing eqBefore (eqBefore + amount) shBefore (shBefore + minted) := by
  unfold NavPerShareNonDecreasing
  have hMul : minted * navDep ≤ amount * shBefore := by
    rw [hm]
    exact Nat.div_mul_le_self (amount * shBefore) navDep
  have hEq : minted * eqBefore ≤ amount * shBefore :=
    Nat.le_trans (Nat.mul_le_mul_left minted hLe) hMul
  have hL : (shBefore + minted) * eqBefore = shBefore * eqBefore + minted * eqBefore :=
    Nat.add_mul shBefore minted eqBefore
  have hR : shBefore * (eqBefore + amount) = shBefore * eqBefore + shBefore * amount :=
    Nat.mul_add shBefore eqBefore amount
  have hComm : shBefore * amount = amount * shBefore := Nat.mul_comm shBefore amount
  rw [hL, hR, hComm]
  omega

/-- Pro-rata floor withdrawal never dilutes remaining LPs' realized NAV per share. -/
theorem navPerShare_nonDecreasing_of_withdraw {eqBefore shBefore burn payout : Nat}
    (hBurn : burn ≤ shBefore) (hPay : payout ≤ eqBefore)
    (hProRata : payout * shBefore ≤ burn * eqBefore) :
    NavPerShareNonDecreasing eqBefore (eqBefore - payout) shBefore (shBefore - burn) := by
  unfold NavPerShareNonDecreasing
  have hL : (shBefore - burn) * eqBefore = shBefore * eqBefore - burn * eqBefore :=
    Nat.sub_mul shBefore burn eqBefore
  have hR : shBefore * (eqBefore - payout) = shBefore * eqBefore - shBefore * payout :=
    Nat.mul_sub shBefore eqBefore payout
  have hComm : shBefore * payout = payout * shBefore := Nat.mul_comm shBefore payout
  have hSubL : burn * eqBefore ≤ shBefore * eqBefore := Nat.mul_le_mul_right eqBefore hBurn
  have hSubR : shBefore * payout ≤ shBefore * eqBefore := Nat.mul_le_mul_left shBefore hPay
  rw [hL, hR, hComm]
  omega

/-- Pro-rata floor withdrawal priced against `cap ≤ eqBefore` (including `payout = 0` or mark-capped
withdrawal NAV) never dilutes remaining LPs' realized NAV per share. -/
theorem navPerShare_nonDecreasing_of_withdraw_le {eqBefore cap shBefore burn payout : Nat}
    (hCapLe : cap ≤ eqBefore) (hBurn : burn ≤ shBefore) (hPay : payout ≤ cap)
    (hProRata : payout * shBefore ≤ burn * cap) :
    NavPerShareNonDecreasing eqBefore (eqBefore - payout) shBefore (shBefore - burn) :=
  navPerShare_nonDecreasing_of_withdraw hBurn (Nat.le_trans hPay hCapLe)
    (Nat.le_trans hProRata (Nat.mul_le_mul_left burn hCapLe))

/-- Compiled `pvPubkeyIsZero` returning `true` implies the 32-byte key equals `Pubkey.zero`. -/
theorem pvPubkeyIsZero_true_eq {p : Ptr} {s t : SvmState}
    (h : pvPubkeyIsZero p s = .ok true t) : t = s ∧ readPubkey s p = Pubkey.zero := by
  unfold pvPubkeyIsZero at h
  svm_symexec h
  have hVal : (s.readU64 (p + 0) == 0 && s.readU64 (p + 8) == 0 &&
      s.readU64 (p + 16) == 0 && s.readU64 (p + 24) == 0) = true := hret.symm
  simp only [Bool.and_eq_true, beq_iff_eq] at hVal
  rcases hVal with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  refine ⟨hpost, ?_⟩
  unfold readPubkey Pubkey.zero
  simp only [Pubkey.mk.injEq, u64_add_0] at h0 h1 h2 h3 ⊢
  exact ⟨h0, h1, h2, h3⟩

/-- Compiled `pvRequireExitGate` yields the exact post-withdraw `≤ 20%` IM exit gate. -/
theorem exit_gate_compiled_spec {fData : Ptr} {payout : UInt64} {s t : SvmState}
    (run : pvRequireExitGate fData payout s = .ok () t) :
    t = s ∧
    (s.readU64 (fData + PflOff.capital)).toNat +
      (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
    (payout = 0 ∨ s.readU64 (fData + PflOff.totalIm) = 0 ∨
      (s.readU64 (fData + PflOff.totalIm)).toNat ≤
        ((s.readU64 (fData + PflOff.capital)).toNat +
          (s.readU64 (fData + PflOff.totalLockedMm)).toNat) / 5) := by
  unfold pvRequireExitGate at run
  svm_symexec run
  have hEq : (s.readU64 (fData + PflOff.capital) +
      s.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (s.readU64 (fData + PflOff.capital)).toNat +
        (s.readU64 (fData + PflOff.totalLockedMm)).toNat := MathAuto.toNat_add_eq hadd
  have hDiv : ((s.readU64 (fData + PflOff.capital) +
      s.readU64 (fData + PflOff.totalLockedMm)) / 5).toNat =
      ((s.readU64 (fData + PflOff.capital)).toNat +
        (s.readU64 (fData + PflOff.totalLockedMm)).toNat) / 5 := by
    rw [UInt64.toNat_div, hEq]
    rfl
  refine ⟨hpost, hadd, ?_⟩
  rcases hreq with (hP0 | hIm0) | hLe
  · exact Or.inl hP0
  · exact Or.inr (Or.inl hIm0)
  · right
    right
    have hLeN := UInt64.le_iff_toNat_le.mp hLe
    rwa [hDiv] at hLeN

/-- Compiled `pvQueuedPayout` never exceeds `livePayout`. -/
theorem queued_payout_le_live {rData : Ptr} {delay burnSh livePayout curSlot payout : UInt64}
    {s t : SvmState} (run : pvQueuedPayout rData delay burnSh livePayout curSlot s = .ok payout t) :
    payout.toNat ≤ livePayout.toNat := by
  unfold pvQueuedPayout at run
  by_cases hd : delay > 0
  · simp only [hd, ↓reduceIte] at run
    unfold pvExitCapLimit at run
    svm_symexec run 6
    obtain ⟨capLimit, sCap, _, hRet⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hRet
    by_cases hle : livePayout ≤ capLimit
    · simp only [hle, ↓reduceIte]
      exact Nat.le_refl _
    · simp only [hle, ↓reduceIte]
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hle))
  · simp only [hd, ↓reduceIte] at run
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp run
    exact Nat.le_refl _

#print axioms navPerShare_nonDecreasing_trans
#print axioms navPerShare_nonDecreasing_of_deposit
#print axioms navPerShare_nonDecreasing_of_deposit_ge
#print axioms navPerShare_nonDecreasing_of_withdraw
#print axioms navPerShare_nonDecreasing_of_withdraw_le
#print axioms pvPubkeyIsZero_true_eq
#print axioms exit_gate_compiled_spec
#print axioms queued_payout_le_live

end Percolator.Verify.TypedVaultLpNavMath

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpNavMath."
