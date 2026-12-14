import Percolator.Verify.TypedVaultLpHistory
import Percolator.Verify.TypedVaultCancelExists
import Percolator.Verify.TypedVaultDepositWitness

/-!
Compiled handler non-vacuity witnesses for Issue #131:
1. `compiled_vault_cancel_step_nonvacuous`: real compiled `PercolatorVault.handleCancelWithdrawVault`
   (Op 6) execution via `handleCancelWithdrawVault_exists` composed directly into
   `VaultLpStep.vaultCancelQueue` and headline `vault_lp_step_rule_bounded_ni`.
2. `compiled_open_vault_deposit_linked_core_nonvacuous`: real compiled open-vault
   `PercolatorVault.dispatch` (Op 2) + linked `Core.dispatch` (Op 6) CPI writeback witness from
   `TypedVaultDepositWitness`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpCompiledWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpStep
open Percolator.Verify.TypedVaultLpHistory Percolator.Verify.TypedVaultCancelExists

/-- Compiled `PercolatorVault.handleCancelWithdrawVault` (Op 6) execution via
`handleCancelWithdrawVault_exists` composed directly into `VaultLpStep.vaultCancelQueue` and
headline `vault_lp_step_rule_bounded_ni`. -/
theorem compiled_vault_cancel_step_nonvacuous {cfg : VaultLpConfig}
    {otherRecKey lpOwner : Pubkey} {c : AccountDb} {prePfl preRec : ChainAcct}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {vault receipt owner : AccountView} {ixS : LeanSVM.ByteSlice} {progId : Ptr}
    (bounds : AgaveTxBounds c metas signers ix) (hNoSign : lpOwner ∉ signers)
    (hPflRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
    (hCancel : VaultCancelHyps (serializeTx c metas signers ix cfg.vaultProgId)
      ACC_MEM_LO vault receipt owner ixS progId)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    ∃ post, handleCancelWithdrawVault ACC_MEM_LO (serializeTx c metas signers ix cfg.vaultProgId) =
      .ok () post ∧
      VaultLpStep cfg otherRecKey lpOwner c (commitTx c metas signers post) ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda
        (commitTx c metas signers post) cfg.lpPflKey ∧
      VaultLiveAt cfg.vaultProgId cfg.vaultKey (commitTx c metas signers post) ∧
      vaultTotalShares (commitTx c metas signers post) cfg.vaultKey =
        vaultTotalShares c cfg.vaultKey ∧
      vaultSharesOf (commitTx c metas signers post) otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf (commitTx c metas signers post) otherRecKey = vaultPendingOf c otherRecKey := by
  obtain ⟨post, hRun, _⟩ := handleCancelWithdrawVault_exists hCancel
  have hStep : VaultLpStep cfg otherRecKey lpOwner c (commitTx c metas signers post) :=
    .vaultCancelQueue metas signers ix post bounds hNoSign hPflRO hRun
  obtain ⟨⟨_, _, hOpen', _⟩, hLive', _, _, _, _, _, hSh, hPend⟩ :=
    vault_lp_step_rule_bounded_ni hStep hOpen hPflLk hLive hRec hRecLk
  obtain ⟨_, hTot⟩ := TypedVaultLpVaultLink.pv_cancel_preserves_vault_live bounds hLive hRun
  exact ⟨post, hRun, hStep, hOpen', hLive', hTot, hSh, hPend⟩

/-- Real compiled open-vault `PercolatorVault.dispatch` (Op 2) + real linked `Core.dispatch`
(Op 6) deposit CPI writeback witness from `TypedVaultDepositWitness`. -/
theorem compiled_open_vault_deposit_linked_core_nonvacuous :
    (∃ s0 s1, PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () s1) ∧
    (∃ sc ct, Core.dispatch ACC_MEM_LO sc = .ok () ct) := by
  obtain ⟨s1, hPv⟩ := TypedVaultDepositWitness.open_vault_deposit_dispatch_exists
  obtain ⟨ct, hCore, _⟩ := TypedVaultDepositWitness.open_vault_linked_core_handler_exists
  exact ⟨⟨_, s1, hPv⟩, ⟨_, ct, hCore⟩⟩

/-- Concrete deposit (`+250k`, `navDep = 1M`) + pro-rata withdraw (`-200k`, `cap = 1.25M`)
and concrete active AMM takeover exclusion. -/
theorem sample_nav_and_amm_exclusion_nonvacuous (input : Ptr) (t : SvmState) :
    TypedVaultLpNavMath.NavPerShareNonDecreasing 1000000 1050000 1000000 1050000 ∧
    handleVaultTakeoverLiquidate input { SvmState.empty with stackSp := STACK_MEM_HI } ≠ .ok () t := by
  have hDep := TypedVaultLpNavMath.navPerShare_nonDecreasing_of_deposit_ge
    (amount := 250000) (shBefore := 1000000) (eqBefore := 1000000) (navDep := 1000000) (minted := 250000)
    (by decide) (by decide)
  have hWdr := TypedVaultLpNavMath.navPerShare_nonDecreasing_of_withdraw_le
    (eqBefore := 1250000) (cap := 1250000) (shBefore := 1250000) (burn := 200000) (payout := 200000)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨TypedVaultLpNavMath.navPerShare_nonDecreasing_trans (by decide) hDep hWdr,
    vault_lp_amm_takeover_excluded (by decide) (by decide) (fun _ _ => rfl)⟩

#print axioms compiled_vault_cancel_step_nonvacuous
#print axioms compiled_open_vault_deposit_linked_core_nonvacuous
#print axioms sample_nav_and_amm_exclusion_nonvacuous

end Percolator.Verify.TypedVaultLpCompiledWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpCompiledWitness."
