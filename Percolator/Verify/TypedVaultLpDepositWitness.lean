import Percolator.Verify.TypedVaultLpWitnessFixture

/-!
Closed, non-vacuous compiled witness for `VaultLpStep.vaultDepositCpi` (Issue #131, Astra 6.3
Findings #1, #3, #6): executes BOTH compiled `handleDepositVault` (Op 2, 10 accounts, WRITABLE
`sampleLpPflKey`, `amount = 250000`) AND linked compiled Core Op 6 `handleDepositCollateral`
(7 accounts, real SPL Token TransferChecked via `defaultCpiHandler`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpDepositWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpDeferredCpi
open Percolator.Verify.TypedVaultLpDepositLink Percolator.Verify.TypedVaultLpStep
open Percolator.Verify.TypedVaultLpWitnessFixture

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

def depPvMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, false⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩,
   ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩, ⟨splTokenProgId, false⟩,
   ⟨concreteTypedWorld.progId, false⟩]
def depPvSigners : List Pubkey := [sampleUser2Key]
def depPvIx : ByteArray := ByteArray.mk #[2] ++ wWord 250000

def depCoreMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩, ⟨sampleUser2Key, false⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩]
def depCoreSigners : List Pubkey := [sampleUser2Key]
def depCoreIx : ByteArray := ByteArray.mk #[6] ++ wWord 250000

private theorem depPv_bounds : AgaveTxBounds sampleDb0 depPvMetas depPvSigners depPvIx :=
  ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩

private theorem depCore_bounds0 : AgaveTxBounds sampleDb0 depCoreMetas depCoreSigners depCoreIx :=
  ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩

private theorem depPv_nonDup_all :
    (txAccSpecs sampleDb0 depPvMetas depPvSigners).all (fun s => !s.isDup) = true := by
  decide +kernel

private theorem depPv_run_ok :
    ∃ t, handleDepositVault ACC_MEM_LO
      (serializeTxWithCpi sampleDb0 depPvMetas depPvSigners depPvIx
        sampleVaultLpConfig.vaultProgId deferredCoreCpiHandler) = .ok () t :=
  of_svm_ok (by decide +kernel)

private theorem depCore_run_ok :
    ∃ t, handleDepositCollateral ACC_MEM_LO
      (serializeTx sampleDb0 depCoreMetas depCoreSigners depCoreIx
        sampleVaultLpConfig.w.progId) = .ok () t :=
  of_svm_ok (by decide +kernel)

private theorem depCore_in_db0_all :
    depCoreMetas.all (fun x => x.key != sampleVaultKey && x.key != sampleUser2RecKey &&
      (sampleDb0.accts x.key).isSome) = true := by
  decide +kernel

/-- Closed inhabitant of `VaultLpStep.vaultDepositCpi` with WRITABLE `sampleLpPflKey`, proving
Finding #1 non-vacuity (`deposit` is genuinely inhabitable with `amount = 250000`) and Finding #3
writable outer LP portfolio support. -/
theorem witness_vaultDepositCpi_step :
    ∃ c', VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      sampleDb0 c' := by
  obtain ⟨tPv, hPvRun⟩ := depPv_run_ok
  obtain ⟨tCore, hCoreRun⟩ := depCore_run_ok
  let bPv : TxSlotBundle sampleDb0 depPvMetas depPvSigners depPvIx sampleVaultLpConfig.vaultProgId 10 :=
    { hB := depPv_bounds
      hLen := by decide
      nonDup := fun _ => true
      hNonDup := fun i _ => by
        have hMem := List.getElem_mem (l := txAccSpecs sampleDb0 depPvMetas depPvSigners)
          (n := i.val) (by rw [txAccSpecs_length]
                           exact Nat.lt_of_lt_of_le i.isLt (by decide))
        simpa using List.all_eq_true.mp depPv_nonDup_all _ hMem }
  have hHw0 : TxCommitFrame.WritableSlot bPv 0 :=
    ⟨rfl, by change metaIsWritable depPvMetas sampleVaultKey = true
             decide⟩
  have hLinkPv := pv_deposit_commit_supply_and_nav bPv (fun _ => rfl) rfl rfl hHw0
    (by decide) sample_vault_live.1 sample_pfl_lk (by decide +kernel)
    ⟨fun _ => by decide, by decide⟩ hPvRun
  obtain ⟨_, _, _, _, _, _, hFrame⟩ := hLinkPv
  have hCoreEq : ∀ m ∈ depCoreMetas,
      (commitTx sampleDb0 depPvMetas depPvSigners tPv).accts m.key = sampleDb0.accts m.key := by
    intro m hm
    have hx := List.all_eq_true.mp depCore_in_db0_all m hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isSome_iff_exists] at hx
    obtain ⟨⟨hNe0, hNe1⟩, acct, hLk⟩ := hx
    exact hFrame m.key acct hLk hNe0 hNe1
  obtain ⟨hSerEq, hBndLift⟩ := serializeTx_commit_eq (progId := sampleVaultLpConfig.w.progId)
    (coreSigners := depCoreSigners) (coreIx := depCoreIx) hCoreEq
  have hCorePost : handleDepositCollateral ACC_MEM_LO
      (serializeTx (commitTx sampleDb0 depPvMetas depPvSigners tPv) depCoreMetas depCoreSigners
        depCoreIx sampleVaultLpConfig.w.progId) = .ok () tCore := by
    rw [hSerEq]
    exact hCoreRun
  have hRecNe : bPv.key 1 ≠ sampleOtherRecKey := by
    change sampleUser2RecKey ≠ sampleOtherRecKey
    decide
  refine ⟨commitTx (commitTx sampleDb0 depPvMetas depPvSigners tPv) depCoreMetas depCoreSigners tCore,
    .vaultDepositCpi depPvMetas depPvSigners depPvIx tPv bPv (fun _ => rfl) rfl rfl
      rfl hHw0 (by decide) hRecNe (fun _ _ => ⟨fun _ => by decide, by decide⟩)
      hPvRun depCoreMetas depCoreSigners depCoreIx tCore (hBndLift depCore_bounds0) ?_
      hCorePost⟩
  refine ⟨by change sampleUser2Key ∈ depCoreSigners
             decide, by decide, by decide, fun _ => ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms witness_vaultDepositCpi_step

end Percolator.Verify.TypedVaultLpDepositWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpDepositWitness."
