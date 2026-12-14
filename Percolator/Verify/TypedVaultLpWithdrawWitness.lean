import Percolator.Verify.TypedVaultLpWitnessFixture

/-!
Closed, non-vacuous compiled witnesses for `VaultLpStep.vaultCancelQueue` (Op 6) and
**POSITIVE-PAYOUT** `VaultLpStep.vaultWithdrawCpi` (`payout = 200000 > 0`, Op 3 + linked compiled
Core Op 7 `handleWithdrawCollateral` with WRITABLE `sampleLpPflKey`) — Issue #131, Astra 6.3
Findings #2, #3, #6.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpWithdrawWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpDeferredCpi
open Percolator.Verify.TypedVaultLpWithdrawPre Percolator.Verify.TypedVaultLpWithdrawLink
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpWitnessFixture

private theorem sampleAccts0_stride_all :
    sampleAccts0.all
      (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
  decide +kernel

private theorem sampleDb0_stride_bound (k : Pubkey) :
    (sampleDb0.acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  unfold Chain.acctOrEmpty sampleDb0
  dsimp only
  cases h : sampleAccts0.find? (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a =>
    exact of_decide_eq_true
      (List.all_eq_true.mp sampleAccts0_stride_all a (List.mem_of_find?_eq_some h))

/-! ### 1. Closed Compiled `VaultLpStep.vaultCancelQueue` Witness (Op 6) -/

def cancelMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, false⟩]
def cancelSigners : List Pubkey := [sampleUser2Key]
def cancelIx : ByteArray := ByteArray.mk #[6]

private theorem cancel_bounds : AgaveTxBounds sampleDb0 cancelMetas cancelSigners cancelIx :=
  ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩

private theorem cancel_run_ok :
    ∃ t, handleCancelWithdrawVault ACC_MEM_LO
      (serializeTx sampleDb0 cancelMetas cancelSigners cancelIx
        sampleVaultLpConfig.vaultProgId) = .ok () t :=
  of_svm_ok (by decide +kernel)

/-- Closed inhabitant of `VaultLpStep.vaultCancelQueue` executing compiled Op 6 on `sampleDb0`. -/
theorem witness_vaultCancelQueue_step :
    ∃ c', VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      sampleDb0 c' := by
  obtain ⟨t, hRun⟩ := cancel_run_ok
  have hRO : cancelMetas.all (fun m => !m.isWritable || m.key != sampleLpPflKey) = true := by
    decide
  refine ⟨commitTx sampleDb0 cancelMetas cancelSigners t,
    .vaultCancelQueue cancelMetas cancelSigners cancelIx t cancel_bounds (by decide) ?_ hRun⟩
  intro m hm hw
  have h1 := List.all_eq_true.mp hRO m hm
  rw [hw] at h1
  change m.key ≠ sampleLpPflKey
  simpa using h1

/-! ### 2. Closed Compiled POSITIVE-PAYOUT `VaultLpStep.vaultWithdrawCpi` Witness (Finding #2 & #3) -/

def wdrPvMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, true⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩,
   ⟨sampleVaultAuthPda, false⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨concreteTypedWorld.progId, false⟩]
def wdrPvSigners : List Pubkey := [sampleUser2Key, sampleVaultAuthPda]
def wdrPvIx : ByteArray := ByteArray.mk #[3] ++ wWord 200000

def wdrCoreMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩, ⟨sampleVaultAuthPda, false⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩]
def wdrCoreSigners : List Pubkey := [sampleVaultAuthPda, sampleDexVaultKey]
def wdrCoreIx : ByteArray := ByteArray.mk #[7] ++ wWord 200000

private theorem wdrPv_bounds : AgaveTxBounds sampleDb0 wdrPvMetas wdrPvSigners wdrPvIx :=
  ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩

private theorem wdrCore_bounds0 : AgaveTxBounds sampleDb0 wdrCoreMetas wdrCoreSigners wdrCoreIx :=
  ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩

private theorem wdrPv_nonDup_all :
    (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners).all (fun s => !s.isDup) = true := by
  decide +kernel

private theorem wdrPv_run_ok :
    ∃ a mk nm u t,
      pvWithdrawPreCpi ACC_MEM_LO
        (serializeTxWithCpi sampleDb0 wdrPvMetas wdrPvSigners wdrPvIx
          sampleVaultLpConfig.vaultProgId deferredCoreCpiHandler) =
            .ok (a, (200000 : UInt64), mk, nm) u ∧
      TypedVaultWithdrawExists.hwCpi a 200000 mk nm u = .ok () t :=
  of_withdraw_pre_cpi (p := 200000) (by decide +kernel)

private theorem wdrCore_run_ok :
    ∃ t, handleWithdrawCollateral ACC_MEM_LO
      (serializeTx sampleDb0 wdrCoreMetas wdrCoreSigners wdrCoreIx
        sampleVaultLpConfig.w.progId) = .ok () t :=
  of_svm_ok (by decide +kernel)

private theorem wdrCore_in_db0_all :
    wdrCoreMetas.all (fun x => x.key != sampleVaultKey &&
      ((wdrPvMetas[1]?).map TxAccMeta.key != some x.key) &&
      ((wdrPvMetas[2]?).map TxAccMeta.key != some x.key) &&
      (sampleDb0.accts x.key).isSome) = true := by
  decide +kernel

/-- Closed inhabitant of `VaultLpStep.vaultWithdrawCpi` with **POSITIVE PAYOUT `payout = 200000 > 0`**
executing BOTH compiled `pvWithdrawPreCpi` + `hwCpi` (with WRITABLE `sampleLpPflKey`) AND linked
compiled Core Op 7 `handleWithdrawCollateral`, proving Finding #2 & #3 non-vacuity! -/
theorem witness_vaultWithdrawCpi_positive_step :
    ∃ c', VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      sampleDb0 c' := by
  obtain ⟨a, mk, nm, uB2, tPv, hPre, hCpi⟩ := wdrPv_run_ok
  obtain ⟨tCore, hCoreRun⟩ := wdrCore_run_ok
  let bPv : TxSlotBundle sampleDb0 wdrPvMetas wdrPvSigners wdrPvIx sampleVaultLpConfig.vaultProgId 11 :=
    { hB := wdrPv_bounds
      hLen := by decide
      nonDup := fun _ => true
      hNonDup := fun i _ => by
        have hMem := List.getElem_mem (l := txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners)
          (n := i.val) (by rw [txAccSpecs_length]
                           exact Nat.lt_of_lt_of_le i.isLt (by decide))
        simpa using List.all_eq_true.mp wdrPv_nonDup_all _ hMem }
  have hLinkPv := pv_withdraw_commit_supply_and_nav wdrPv_bounds rfl rfl
    sample_vault_live.1 sample_pfl_lk (by decide +kernel) hPre hCpi
  obtain ⟨_, _, _, _, _, _, _, _, _, hFrame⟩ := hLinkPv
  have hCoreEq : ∀ m ∈ wdrCoreMetas,
      (commitTx sampleDb0 wdrPvMetas wdrPvSigners tPv).accts m.key = sampleDb0.accts m.key := by
    intro m hm
    have hx := List.all_eq_true.mp wdrCore_in_db0_all m hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isSome_iff_exists] at hx
    obtain ⟨⟨⟨hNe0, hNe1⟩, hNe2⟩, acct, hLk⟩ := hx
    exact hFrame m.key acct hLk hNe0 hNe1 hNe2
  obtain ⟨hSerEq, hBndLift⟩ := serializeTx_commit_eq (progId := sampleVaultLpConfig.w.progId)
    (coreSigners := wdrCoreSigners) (coreIx := wdrCoreIx) hCoreEq
  have hCorePost : handleWithdrawCollateral ACC_MEM_LO
      (serializeTx (commitTx sampleDb0 wdrPvMetas wdrPvSigners tPv) wdrCoreMetas wdrCoreSigners
        wdrCoreIx sampleVaultLpConfig.w.progId) = .ok () tCore := by
    rw [hSerEq]
    exact hCoreRun
  have hNe1 : bPv.key 1 ≠ sampleOtherRecKey := by
    change sampleUser2RecKey ≠ sampleOtherRecKey
    decide
  have hNe2 : bPv.key 2 ≠ sampleOtherRecKey := by
    change sampleUser2Key ≠ sampleOtherRecKey
    decide
  refine ⟨commitTx (commitTx sampleDb0 wdrPvMetas wdrPvSigners tPv) wdrCoreMetas wdrCoreSigners tCore,
    .vaultWithdrawCpi wdrPvMetas wdrPvSigners wdrPvIx a 200000 mk nm uB2 tPv bPv
      rfl rfl rfl rfl hNe1 hNe2 hPre hCpi ?_⟩
  refine Or.inr ⟨by decide, wdrCoreMetas, wdrCoreSigners, wdrCoreIx, tCore,
    hBndLift wdrCore_bounds0, by decide, by decide, by decide, fun _ => ?_,
    hCorePost, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms witness_vaultCancelQueue_step
#print axioms witness_vaultWithdrawCpi_positive_step

end Percolator.Verify.TypedVaultLpWithdrawWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWithdrawWitness."
