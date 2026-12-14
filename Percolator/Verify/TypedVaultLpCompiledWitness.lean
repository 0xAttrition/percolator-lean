import Percolator.Verify.TypedVaultLpWitnessFixture

/-!
Closed compiled witnesses for `VaultLpStep.vaultSetMatcherCpi` (with WRITABLE `lpPflKey`) and
populated 13-account active-AMM (`paused = 0`) takeover exclusion (Issue #131, Astra 6.3
Findings #3 and #6).
- Zero uninstantiated hypotheses.
- Zero independent dispatch existentials.
- Zero empty-memory takeover tests.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpCompiledWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpDeferredCpi
open Percolator.Verify.TypedVaultLpVaultLink Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpStep
open Percolator.Verify.TypedVaultLpHistory Percolator.Verify.TypedVaultLpWitnessFixture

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

/-! ### 1. Closed Compiled `VaultLpStep.vaultSetMatcherCpi` Witness (Op 1 + Core Op 22) -/

def setPvMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨samplePayerKey, false⟩, ⟨sampleLpPflKey, true⟩,
   ⟨sampleVaultAuthPda, false⟩, ⟨concreteTypedWorld.progId, false⟩, ⟨sampleAmmCtxKey, false⟩]
def setPvSigners : List Pubkey := [sampleVaultKey, sampleVaultAuthPda]
def setPvIx : ByteArray := ByteArray.mk #[1]

def setCoreMetas : List TxAccMeta :=
  [⟨sampleLpPflKey, true⟩, ⟨sampleVaultAuthPda, false⟩, ⟨sampleAmmCtxKey, false⟩]
def setCoreSigners : List Pubkey := [sampleVaultAuthPda]
def setCoreIx : ByteArray := ByteArray.mk #[22]

private theorem setPv_bounds : AgaveTxBounds sampleDb0 setPvMetas setPvSigners setPvIx :=
  ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩

private theorem setCore_bounds0 : AgaveTxBounds sampleDb0 setCoreMetas setCoreSigners setCoreIx :=
  ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩

private theorem setPv_nonDup_all :
    (txAccSpecs sampleDb0 setPvMetas setPvSigners).all (fun s => !s.isDup) = true := by
  decide +kernel

private theorem setPv_run_ok :
    ∃ t, handleSetVaultMatcher ACC_MEM_LO
      (serializeTxWithCpi sampleDb0 setPvMetas setPvSigners setPvIx
        sampleVaultLpConfig.vaultProgId deferredCoreCpiHandler) = .ok () t :=
  of_svm_ok (by decide +kernel)

private theorem setCore_run_ok :
    ∃ t, handleSetPortfolioMatcher ACC_MEM_LO
      (serializeTx sampleDb0 setCoreMetas setCoreSigners setCoreIx
        sampleVaultLpConfig.w.progId) = .ok () t :=
  of_svm_ok (by decide +kernel)

private theorem setCore_in_db0_all :
    setCoreMetas.all (fun x => (sampleDb0.accts x.key).isSome) = true := by
  decide +kernel

/-- Closed inhabitant of `VaultLpStep.vaultSetMatcherCpi` with WRITABLE `sampleLpPflKey`, executing
BOTH compiled `handleSetVaultMatcher` (Op 1, 6 accs) AND linked compiled Core Op 22
`handleSetPortfolioMatcher` (3 accs) on `sampleDb0`. -/
theorem witness_vaultSetMatcherCpi_step :
    ∃ c', VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      sampleDb0 c' := by
  obtain ⟨tPv, hPvRun⟩ := setPv_run_ok
  obtain ⟨tCore, hCoreRun⟩ := setCore_run_ok
  let bPv : TxSlotBundle sampleDb0 setPvMetas setPvSigners setPvIx sampleVaultLpConfig.vaultProgId 6 :=
    { hB := setPv_bounds
      hLen := by decide
      nonDup := fun _ => true
      hNonDup := fun i _ => by
        have hMem := List.getElem_mem (l := txAccSpecs sampleDb0 setPvMetas setPvSigners)
          (n := i.val) (by rw [txAccSpecs_length]
                           exact Nat.lt_of_lt_of_le i.isLt (by decide))
        simpa using List.all_eq_true.mp setPv_nonDup_all _ hMem }
  have hFrame := pv_setMatcher_commit_frame setPv_bounds hPvRun
  have hCoreEq : ∀ m ∈ setCoreMetas,
      (commitTx sampleDb0 setPvMetas setPvSigners tPv).accts m.key = sampleDb0.accts m.key := by
    intro m hm
    have hx := List.all_eq_true.mp setCore_in_db0_all m hm
    obtain ⟨acct, hLk⟩ := Option.isSome_iff_exists.mp hx
    exact hFrame m.key acct hLk
  obtain ⟨hSerEq, hBndLift⟩ := serializeTx_commit_eq (progId := sampleVaultLpConfig.w.progId)
    (coreSigners := setCoreSigners) (coreIx := setCoreIx) hCoreEq
  have hCorePost : handleSetPortfolioMatcher ACC_MEM_LO
      (serializeTx (commitTx sampleDb0 setPvMetas setPvSigners tPv) setCoreMetas setCoreSigners
        setCoreIx sampleVaultLpConfig.w.progId) = .ok () tCore := by
    rw [hSerEq]
    exact hCoreRun
  refine ⟨commitTx (commitTx sampleDb0 setPvMetas setPvSigners tPv) setCoreMetas setCoreSigners tCore,
    .vaultSetMatcherCpi setPvMetas setPvSigners setPvIx tPv bPv rfl rfl rfl
      hPvRun setCoreMetas setCoreSigners setCoreIx tCore (hBndLift setCore_bounds0) ?_
      hCorePost⟩
  exact ⟨by decide, by decide, rfl, rfl, rfl⟩

/-- Instantiates headline `vault_lp_step_rule_bounded_ni` directly on the closed compiled
`vaultSetMatcherCpi` witness, deriving `NavPerShareNonDecreasing` and preserving `VaultLiveAt`
and `ProtectedVaultReceipt`. -/
theorem witness_vaultSetMatcherCpi_headline :
    ∃ c' postPfl postRec,
      VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
        sampleDb0 c' ∧
      c'.accts sampleLpPflKey = some postPfl ∧
      OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
        sampleVaultLpConfig.vaultAuthPda c' sampleLpPflKey ∧
      NavPerShareNonDecreasing (VaultRealizedEquity sampleLpPflAcct) (VaultRealizedEquity postPfl)
        (vaultTotalShares sampleDb0 sampleVaultKey) (vaultTotalShares c' sampleVaultKey) ∧
      VaultLiveAt sampleVaultProgId sampleVaultKey c' ∧
      c'.accts sampleOtherRecKey = some postRec ∧
      postRec.data = sampleOtherRecAcct.data := by
  obtain ⟨c', step⟩ := witness_vaultSetMatcherCpi_step
  obtain ⟨⟨postPfl, hPfl, hOpen, _, hNav⟩, hLive, ⟨postRec, hRec, _, hData, _, _, _⟩⟩ :=
    vault_lp_step_rule_bounded_ni step sample_pfl_open sample_pfl_lk
      sample_vault_live.1 sample_rec_protected sample_otherRec_lk
  exact ⟨c', postPfl, postRec, step, hPfl, hOpen, hNav (fun h => nomatch h), hLive, hRec, hData⟩

/-! ### 2. Populated 13-Account Active-AMM (`paused = 0`) Takeover Exclusion Witness -/

def sampleMktKey : Pubkey := ⟨0x4d4b545f4b455900, 0x0000000000000010, 0, 16⟩
def sampleVictimPflKey : Pubkey := ⟨0x56494354494d5f50, 0x464c000000000011, 0, 17⟩
def sampleFeeTokKey : Pubkey := ⟨0x4645455f544f4b00, 0x0000000000000012, 0, 18⟩
def sampleFeedKey : Pubkey := ⟨0x4f5241434c455f46, 0x4545440000000013, 0, 19⟩

/-- 304-byte live `PercolatorVault` with `vaultFeeTok = sampleFeeTokKey`. -/
def sampleVaultDataTakeover : ByteArray :=
  wWord (MAGIC_PVAULT.toUInt64 ||| ((1 : UInt64) <<< 40)) ++
    wPub concreteTypedWorld.progId ++ wPub concreteTypedWorld.dexKey ++ wPub sampleLpPflKey ++
    wPub sampleFeeTokKey ++ wWord 0 ++ wWord 0 ++ wWord 1000000 ++ wWord 0 ++
    wPub sampleMatcherProgId ++ wWord 1 ++ wZeros 56 ++
    wWord 0 ++ wWord 1000000 ++ wWord 0 ++ wWord 0 ++ wWord 100000

/-- 976-byte open `PortfolioHeader` bound to active AMM context `sampleAmmCtxKey` (`paused = 0`). -/
def samplePflDataBound : ByteArray :=
  wWord MAGIC_PORTFOLIO.toUInt64 ++ wWord 1 ++ wWord 0 ++
    wPub concreteTypedWorld.dexKey ++ wPub sampleVaultAuthPda ++
    wWord 1000000 ++ wWord 0 ++ wWord 0 ++ wPub sampleAmmCtxKey ++ wZeros 832

/-- 464-byte live `Market` (`marketId = 1`, `dex = concreteTypedWorld.dexKey`). -/
def sampleMktData : ByteArray :=
  wWord (MAGIC_MARKET.toUInt64 ||| ((1 : UInt64) <<< 32)) ++ wWord 1 ++
    wPub concreteTypedWorld.dexKey ++ wZeros 416

def sampleTakeoverAccts : List ChainAcct :=
  [wAcct sampleVaultKey sampleVaultProgId 2000000 sampleVaultDataTakeover,
   sampleAmmCtxAcct, sampleDexAcct,
   wAcct sampleMktKey concreteTypedWorld.progId 1000000 sampleMktData,
   wAcct sampleVictimPflKey concreteTypedWorld.progId 1000000 samplePflData,
   wAcct sampleFeeTokKey splTokenProgId 1000000 (wTokData sampleMintKey sampleVaultAuthPda 0),
   sampleMintAcct, sampleDexVaultAcct, sampleTokProgAcct,
   wAcct sampleLpPflKey concreteTypedWorld.progId 1000000 samplePflDataBound,
   sampleVaultAuthAcct, sampleCoreProgAcct,
   wAcct sampleFeedKey systemProgId 1000000 (wZeros 64)]

def sampleDbTakeover : AccountDb where
  slot := 10
  accts := fun k => sampleTakeoverAccts.find? (fun a => a.key == k)
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

def takeoverMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleAmmCtxKey, false⟩, ⟨concreteTypedWorld.dexKey, true⟩,
   ⟨sampleMktKey, true⟩, ⟨sampleVictimPflKey, true⟩, ⟨sampleFeeTokKey, true⟩,
   ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩, ⟨splTokenProgId, false⟩,
   ⟨sampleLpPflKey, true⟩, ⟨sampleVaultAuthPda, false⟩, ⟨concreteTypedWorld.progId, false⟩,
   ⟨sampleFeedKey, false⟩]
def takeoverIx : ByteArray := ByteArray.mk #[4] ++ wWord 100

def sActiveAmmTakeover : SvmState :=
  serializeTx sampleDbTakeover takeoverMetas [] takeoverIx sampleVaultProgId

/-- Populated 13-account serialized active-AMM (`paused = 0`) takeover attempt passes all 14
preceding header/account/binding validations and is rejected specifically with
`VErr.matcherNotAllowed` on `ammCtx.paused == 0`! -/
theorem witness_active_amm_takeover_rejected_exact :
    ∃ sErr, handleVaultTakeoverLiquidate ACC_MEM_LO sActiveAmmTakeover =
      .err VErr.matcherNotAllowed sErr := by
  have hCheck : (match handleVaultTakeoverLiquidate ACC_MEM_LO sActiveAmmTakeover with
      | .err code _ => code == VErr.matcherNotAllowed
      | .ok () _ => false) = true := by decide +kernel
  cases hRun : handleVaultTakeoverLiquidate ACC_MEM_LO sActiveAmmTakeover with
  | ok u _ =>
    cases u
    rw [hRun] at hCheck
    cases hCheck
  | err code sErr =>
    rw [hRun] at hCheck
    have hEq : code = VErr.matcherNotAllowed := beq_iff_eq.mp hCheck
    subst hEq
    exact ⟨sErr, rfl⟩

/-- Corollary: `handleVaultTakeoverLiquidate` CANNOT succeed on the populated 13-account
active-AMM transaction `sActiveAmmTakeover`. -/
theorem witness_active_amm_takeover_excluded (t : SvmState) :
    handleVaultTakeoverLiquidate ACC_MEM_LO sActiveAmmTakeover ≠ .ok () t := by
  obtain ⟨sErr, hErr⟩ := witness_active_amm_takeover_rejected_exact
  rw [hErr]
  intro h
  cases h

#print axioms witness_vaultSetMatcherCpi_step
#print axioms witness_vaultSetMatcherCpi_headline
#print axioms witness_active_amm_takeover_rejected_exact
#print axioms witness_active_amm_takeover_excluded

end Percolator.Verify.TypedVaultLpCompiledWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpCompiledWitness."
