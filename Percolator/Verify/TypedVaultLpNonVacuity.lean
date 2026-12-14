import Percolator.Verify.TypedVaultLpDepositWitness
import Percolator.Verify.TypedVaultLpWithdrawWitness
import Percolator.Verify.TypedVaultLpCompiledWitness

/-!
Closed, non-vacuous multi-step `VaultLpHistory` & `VaultLpNonNegPnlHistory` witnesses
instantiating headline `vault_lp_history_rule_bounded_ni` and `vault_lp_nonNegPnl_history_nav_ni`
with **derived** `NavPerShareNonDecreasing` (Issue #131, Astra 6.3 Findings #1–#4 & #6).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpNonVacuity

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpStep
open Percolator.Verify.TypedVaultLpHistory Percolator.Verify.TypedVaultLpWitnessFixture
open Percolator.Verify.TypedVaultLpDepositWitness Percolator.Verify.TypedVaultLpWithdrawWitness
open Percolator.Verify.TypedVaultLpCompiledWitness

private theorem ext_stutter (c : AccountDb) :
    AgaveExternalIxStep sampleExtProgId (fun _ => False) (fun _ => False) (fun _ => False) c c where
  slotMono := Nat.le_refl _
  ownerRule := fun _ a ha _ => ⟨a.lamports, Nat.le_refl _, ha⟩
  assignZeroInit := fun _ _ _ _ hPre hPost hOwn => by
    rcases hPre with hNone | ⟨a, ha, hNe⟩
    · rw [hNone] at hPost
      cases hPost
    · rw [ha] at hPost
      cases Option.some.inj hPost
      exact (hNe hOwn).elim
  splTokenRule := fun h => absurd h (by decide)

private theorem sample_otherRec_shares0 :
    vaultSharesOf sampleDb0 sampleOtherRecKey = 400000 := by
  unfold vaultSharesOf Chain.acctOrEmpty
  rw [sample_otherRec_lk]
  decide +kernel

private theorem sample_otherRec_pending0 :
    vaultPendingOf sampleDb0 sampleOtherRecKey = 50000 := by
  unfold vaultPendingOf Chain.acctOrEmpty
  rw [sample_otherRec_lk]
  decide +kernel

/-- Closed 3-step `VaultLpHistory` (compiled `vaultDepositCpi` with WRITABLE `lpPflKey` → `tick` →
`externalTx`) instantiating headline `vault_lp_history_rule_bounded_ni` with **derived**
`NavPerShareNonDecreasing` and preserved `ProtectedVaultReceipt` (`shares = 400000`,
`pending = 50000`)! -/
theorem witness_history_deposit_headline :
    ∃ cN postPfl postRec,
      VaultLpHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner true sampleDb0 cN ∧
      cN.accts sampleVaultLpConfig.lpPflKey = some postPfl ∧
      OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
        sampleVaultLpConfig.vaultAuthPda cN sampleVaultLpConfig.lpPflKey ∧
      NavPerShareNonDecreasing (VaultRealizedEquity sampleLpPflAcct) (VaultRealizedEquity postPfl)
        (vaultTotalShares sampleDb0 sampleVaultLpConfig.vaultKey)
        (vaultTotalShares cN sampleVaultLpConfig.vaultKey) ∧
      VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey cN ∧
      cN.accts sampleOtherRecKey = some postRec ∧
      vaultSharesOf cN sampleOtherRecKey = 400000 ∧
      vaultPendingOf cN sampleOtherRecKey = 50000 := by
  obtain ⟨cDep, sDep⟩ := witness_vaultDepositCpi_step
  have sTick : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      cDep cDep := .tick (Nat.le_refl _) rfl
  have sExt : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      cDep cDep :=
    .externalTx sampleExtProgId (by decide) (by decide) (fun _ => False) (fun _ => False)
      (fun _ => False) (ext_stutter cDep)
  have hHist : VaultLpHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner true
      sampleDb0 cDep :=
    .snocCapital (.snocCapital (.snocCapital (.refl true sampleDb0) sDep) sTick) sExt
  obtain ⟨⟨postPfl, hPfl, hOpen, _, hNav⟩, hLive, ⟨postRec, hRec, _, _, _, hSh, hPend⟩⟩ :=
    vault_lp_history_rule_bounded_ni hHist sample_pfl_open sample_pfl_lk
      sample_vault_live.1 sample_rec_protected sample_otherRec_lk
  exact ⟨cDep, postPfl, postRec, hHist, hPfl, hOpen, hNav rfl, hLive, hRec,
    hSh.trans sample_otherRec_shares0, hPend.trans sample_otherRec_pending0⟩

/-- Closed multi-step `VaultLpNonNegPnlHistory` (**POSITIVE-PAYOUT** `vaultWithdrawCpi`,
`payout = 200000 > 0` → `tick`) instantiating headline `vault_lp_nonNegPnl_history_nav_ni` with
**derived** `NavPerShareNonDecreasing`! -/
theorem witness_history_positive_withdraw_headline :
    ∃ cN postPfl postRec,
      VaultLpNonNegPnlHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner sampleDb0 cN ∧
      cN.accts sampleVaultLpConfig.lpPflKey = some postPfl ∧
      NavPerShareNonDecreasing (VaultRealizedEquity sampleLpPflAcct) (VaultRealizedEquity postPfl)
        (vaultTotalShares sampleDb0 sampleVaultLpConfig.vaultKey)
        (vaultTotalShares cN sampleVaultLpConfig.vaultKey) ∧
      VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey cN ∧
      cN.accts sampleOtherRecKey = some postRec ∧
      vaultSharesOf cN sampleOtherRecKey = 400000 ∧
      vaultPendingOf cN sampleOtherRecKey = 50000 := by
  obtain ⟨cWdr, sWdr⟩ := witness_vaultWithdrawCpi_positive_step
  have sTick : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      cWdr cWdr := .tick (Nat.le_refl _) rfl
  have hHist : VaultLpNonNegPnlHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner
      sampleDb0 cWdr := .snocCapital (.snocCapital (.refl sampleDb0) sWdr) sTick
  obtain ⟨postPfl, hPfl, _, _, hNav, hLive, postRec, hRec, _, _, _, hSh, hPend⟩ :=
    vault_lp_nonNegPnl_history_nav_ni hHist sample_pfl_open sample_pfl_lk
      sample_vault_live.1 sample_rec_protected sample_otherRec_lk
  exact ⟨cWdr, postPfl, postRec, hHist, hPfl, hNav, hLive, hRec,
    hSh.trans sample_otherRec_shares0, hPend.trans sample_otherRec_pending0⟩

/-- Closed 2-step `VaultLpHistory` (compiled `vaultCancelQueue` Op 6 → `tick`) instantiating
headline `vault_lp_history_rule_bounded_ni`! -/
theorem witness_history_cancel_headline :
    ∃ cN postPfl postRec,
      VaultLpHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner true sampleDb0 cN ∧
      cN.accts sampleVaultLpConfig.lpPflKey = some postPfl ∧
      NavPerShareNonDecreasing (VaultRealizedEquity sampleLpPflAcct) (VaultRealizedEquity postPfl)
        (vaultTotalShares sampleDb0 sampleVaultLpConfig.vaultKey)
        (vaultTotalShares cN sampleVaultLpConfig.vaultKey) ∧
      VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey cN ∧
      cN.accts sampleOtherRecKey = some postRec ∧
      vaultSharesOf cN sampleOtherRecKey = 400000 ∧
      vaultPendingOf cN sampleOtherRecKey = 50000 := by
  obtain ⟨cCan, sCan⟩ := witness_vaultCancelQueue_step
  have sTick : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      cCan cCan := .tick (Nat.le_refl _) rfl
  have hHist : VaultLpHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner true
      sampleDb0 cCan := .snocCapital (.snocCapital (.refl true sampleDb0) sCan) sTick
  obtain ⟨⟨postPfl, hPfl, _, _, hNav⟩, hLive, ⟨postRec, hRec, _, _, _, hSh, hPend⟩⟩ :=
    vault_lp_history_rule_bounded_ni hHist sample_pfl_open sample_pfl_lk
      sample_vault_live.1 sample_rec_protected sample_otherRec_lk
  exact ⟨cCan, postPfl, postRec, hHist, hPfl, hNav rfl, hLive, hRec,
    hSh.trans sample_otherRec_shares0, hPend.trans sample_otherRec_pending0⟩

#print axioms witness_history_deposit_headline
#print axioms witness_history_positive_withdraw_headline
#print axioms witness_history_cancel_headline

end Percolator.Verify.TypedVaultLpNonVacuity

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpNonVacuity."
