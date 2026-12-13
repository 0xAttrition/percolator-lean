import Percolator.Verify.TypedAuditIndex
import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.TypedProofBAndD
import Percolator.Verify.TypedModuleMathAndIns
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.Verify.TypedMatcherSpecs
import Percolator.Verify.TypedRewardModuleSpecs
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.TypedCompanionSuite
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedKernelInvPfl
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedPnlSolvent
import Percolator.Verify.TypedWindDownAndLiveness
import Percolator.Verify.TypedWindDownTrace
import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedLiqId
import Percolator.Verify.TypedLiqEnv4
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedSimpleWire
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedTradeWire2
import Percolator.Verify.TypedTradeWire3
import Percolator.Verify.TypedComposition
import Percolator.Verify.TypedInsSlippageAndNoSat
import Percolator.Verify.TypedInsCpiNonVacuity
import Percolator.Verify.TypedCensorshipBounds
import Percolator.Verify.TypedFrozenAndGenesis
import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedGenesisReachable
import Percolator.Verify.TypedCompanionStrengthened
import Percolator.Verify.TypedMultiMarketOutageExit
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedVaultAmmRewards
import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.TypedGovernanceSpecs
import Percolator.Verify.TypedIncentivesSpecs
import Percolator.Verify.TypedIncentivesGenesisSpecs
import Percolator.Verify.TypedMigrationBounty
import Percolator.Verify.TypedVaultExitLiveness
import Percolator.Verify.TypedInsExitLiveness
import Percolator.Verify.TypedIncentivesNotice
import Percolator.Verify.TypedMarketCreateRules
import Percolator.Verify.TypedPortfolioSumsSV
import Percolator.Verify.TypedPortfolioSumsT1
import Percolator.Verify.TypedPortfolioSumsT2
import Percolator.Verify.TypedUnwindStutter
import Percolator.Verify.TypedRewardExitLiveness
import Percolator.Verify.TypedWithdrawQueueNi
import Percolator.Verify.TypedReduceOnlyAdmission
import Percolator.Verify.TypedReduceOnlyForwardPrefix
import Percolator.Verify.TypedReduceOnlyForwardStep
import Percolator.Verify.TypedReduceOnlyForward
import Percolator.Verify.TypedWithdrawQueueNiAgave
import Percolator.Verify.TypedPortfolioSumsTrace
import Percolator.Verify.TypedLiqChainCommit
import Percolator.Verify.TypedLiquidationExists
import Percolator.Verify.TypedLiqForwardHelpers
import Percolator.Verify.TypedLiqMode1Helpers
import Percolator.Verify.TypedLiqMode1StackFrame
import Percolator.Verify.TypedLiqMode1Exists
import Percolator.Verify.TypedLiqMode1Chain
import Percolator.Verify.TypedMarketSumsSV
import Percolator.Verify.TypedMarketSumsT2
import Percolator.Verify.TypedMarketSumsT1
import Percolator.Verify.TypedMarketSumsT3
import Percolator.Verify.TypedMarketSumsT4
import Percolator.Verify.TypedMarketSumsTrace
import Percolator.Verify.TypedMarketSumsTransport
import Percolator.Verify.TypedGovCpiDisjoint
import Percolator.Verify.TypedGenesisFlatExit
import Percolator.Verify.TypedVaultAmmExit
import Percolator.Verify.TypedWindDownComplete
import Percolator.Verify.TypedWindDownMulti
import Percolator.Verify.TypedCoreOwnerScopedNi
import Percolator.Verify.TypedPortfolioSumsT3
import Percolator.Verify.TypedMultiDexIsolation
import Percolator.Verify.TypedMultiDexUnscopedExit
import Percolator.Verify.TypedBufferExitLiveness
import Percolator.Verify.TypedVetoComposition
import Percolator.Verify.TypedLiqAdlExports
import Percolator.Verify.TypedSequentialShortfall
import Percolator.Verify.TypedRewardClaimExists
import Percolator.Verify.TypedRewardClaimTail
import Percolator.Verify.TypedRewardTraceInv
import Percolator.Verify.TypedRewardCompiledTrace
import Percolator.Verify.TypedRewardFullTrace
import Percolator.Verify.TypedRewardAccountDbTrace
import Percolator.Verify.TypedTokenOwnerPin
import Percolator.Verify.TypedRewardAccountDbClosure
import Percolator.Verify.TypedRewardAccountDbComplete
import Percolator.Verify.TypedRewardAccountDbFinal
import Percolator.Verify.TypedRewardAccountDbLiveness
import Percolator.Verify.TypedRewardAccountDbClosureFinal
import Percolator.Verify.TypedRewardAccountDbOpPres
import Percolator.Verify.TypedInsCpiForward
import Percolator.Verify.TypedInsWithdrawExists
import Percolator.Verify.TypedInsRequestCloseExists
import Percolator.Verify.TypedInsWithdrawPayment
import Percolator.Verify.TypedInsWithdrawMinPayout
import Percolator.Verify.TypedCoreCpiDischarge
import Percolator.Verify.TypedVaultCpiDischarge
import Percolator.Verify.TypedInsCoreLiveOpsLaw
import Percolator.Verify.TypedBufferNavAndBounty
import Percolator.Verify.TypedVaultWithdrawExists
import Percolator.Verify.TypedVaultWithdrawCpi
import Percolator.Verify.TypedVaultWithdrawFinal
import Percolator.Verify.TypedDustRouting
import Percolator.Verify.TypedVaultWithdrawFull
import Percolator.Verify.TypedVaultWithdrawSpotSafety
import Percolator.Verify.TypedVaultSpotAlignedSufficiency
import Percolator.Verify.TypedVaultOpenDelayedFinal
import Percolator.Verify.TypedToken2022Guard
import Percolator.Verify.TypedToken2022Ops
import Percolator.Verify.TypedToken2022Vault
import Percolator.Verify.TypedToken2022Chain
import Percolator.Verify.TypedToken2022InitFixture
import Percolator.Verify.TypedEntrypointDispatch
import Percolator.Verify.TypedLiqMultiLegExists
import Percolator.Verify.TypedReduceOnlyOffMark
import Percolator.Verify.TypedWindDownLosingLeg
import Percolator.Verify.TypedLiqMultiLegMode1
import Percolator.Verify.TypedWindDownLosingComplete
import Percolator.Verify.TypedWindDownClearClaim
import Percolator.Verify.TypedLiveRefresh
import Percolator.Verify.TypedResolveFrontedDebt
import Percolator.Verify.TypedReduceOnlyMultiLegDispatch
import Percolator.Verify.TypedCorePoolHistoryProjection
import Percolator.Verify.TypedBufferShortfallAccounting
import Percolator.Verify.TypedLiqBankruptcyFee
import Percolator.Verify.TypedOpenOwnerScopedNi
import Percolator.Verify.TypedOpenOwnerScopedHistory
import Percolator.Verify.TypedVaultOpenTrailGeneral
import Percolator.Verify.TypedCloseAccountExists
import Percolator.Verify.TypedWithdrawOpenMultiLeg
import Percolator.Verify.TypedRewardSettleAndTrace
import Percolator.Verify.TypedCorePoolNavComplete
import Percolator.Verify.TypedLiqMultiLegComplete
import Percolator.Verify.TypedCoreLiveOpsDischarge
import Percolator.Verify.TypedVaultDepositWitnessFinal
import Percolator.Verify.TypedShareLedgerInsWithdraw
import Percolator.Verify.TypedShareLedgerVaultDeposit
import Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
import Percolator.Verify.TypedShareLedgerVaultTrace
import LeanSVM.Verify.Hygiene
import Percolator.Verify.TypedLiqSolventPnl
import Percolator.Verify.TypedLiqSelected
import Percolator.Verify.TypedLiqPositiveFixture
import Percolator.Verify.TypedLiqPositiveWitness
import Percolator.Verify.TypedLiqLiveSelected
import Percolator.Verify.TypedLiqLiveWitness
import Percolator.Verify.TypedVaultDelayedFlat

/-!
# Typed Core proof hygiene

Run LeanSVM's pinned audit on the source theorems and the facade. The audit includes
private declarations and checks both statement hygiene and transitive kernel axioms.
The trailing dot on each prefix delimits the namespace.

`TypedKernelSpecs.lean` declares its theorems in `Percolator.Core.Kernels.Specs`.
The suite checks both the requested module-name prefix and that declaration namespace.
-/

namespace Percolator.Verify.TypedHygieneCheck

open Lean Elab Command

/-- Attach source locations to the names printed by LeanSVM's audit. Its existential
findings use the user name, while its axiom findings use the environment name. -/
private def locateFindings (nsPrefix report : String) : MetaM String := do
  let env ← getEnv
  let mut declarations : Std.HashMap String Name := {}
  for (name, info) in env.constants do
    let userName := (privateToUserName? name).getD name
    if userName.toString.startsWith nsPrefix then
      if let .thmInfo _ := info then
        declarations := declarations.insert name.toString name
        declarations := declarations.insert userName.toString name

  let mut lines := #[]
  for line in report.splitOn "\n" do
    let theoremName := (line.splitOn ": ").head!
    let mut diagnostic := line
    if let some name := declarations[theoremName]? then
      if let some ranges ← findDeclarationRanges? name then
        let moduleName := (← findModuleOf? name).getD env.mainModule
        let file := moduleName.toString.replace "." "/"
        diagnostic := s!"{file}.lean:{ranges.selectionRange.pos.line}: {line}"
    lines := lines.push diagnostic
  return String.intercalate "\n" lines.toList

-- Log each failed audit as a build error and continue so all namespaces are checked.
#eval show CommandElabM Unit from liftTermElabM do
  for nsPrefix in [
    "Percolator.Core.Kernels.Specs.",
    "Percolator.Verify.KernelSpecs.",
    "Percolator.Verify.TypedTradeAndLiqSpecs.",
    "Percolator.Verify.TypedChainComposition.",
    "Percolator.Verify.TypedChainSums.",
    "Percolator.Verify.TypedCompanionFixes.",
    "Percolator.Verify.TypedAdlSafety.",
    "Percolator.Verify.TypedProofBAndD.",
    "Percolator.Verify.TypedInsuranceSpecs.",
    "Percolator.Verify.TypedModuleMathAndIns.",
    "Percolator.Verify.TypedSimpleSpecs.",
    "Percolator.Verify.TypedVaultSpecs.",
    "Percolator.Verify.TypedEwmaAndOcoSpecs.",
    "Percolator.Verify.TypedMatcherSpecs.",
    "Percolator.Verify.TypedRewardModuleSpecs.",
    "Percolator.Verify.TypedOracleAmmSpecs.",
    "Percolator.Verify.TypedOracleAdapterSpecs.",
    "Percolator.Verify.TypedCompanionSuite.",
    "Percolator.Verify.TypedKernelInvPfl.",
    "Percolator.Verify.TypedCommitAndSplBridge.",
    "Percolator.Verify.TypedPnlSolvent.",
    "Percolator.Verify.TypedWindDownAndLiveness.",
    "Percolator.Verify.TypedWindDownTrace.",
    "Percolator.Verify.TypedOutageExit.",
    "Percolator.Verify.TypedLiqPhases.",
    "Percolator.Verify.TypedLiqMode1.",
    "Percolator.Verify.TypedLiqId.",
    "Percolator.Verify.TypedLiqEnv4.",
    "Percolator.Verify.TypedLiqMeta.",
    "Percolator.Verify.TypedSimpleWire.",
    "Percolator.Verify.TypedVaultWire.",
    "Percolator.Verify.TypedTradeWire1.",
    "Percolator.Verify.TypedTradeWire2.",
    "Percolator.Verify.TypedTradeWire3.",
    "Percolator.Verify.TypedComposition.",
    "Percolator.Verify.TypedInsSlippageAndNoSat.",
    "Percolator.Verify.TypedInsCpiNonVacuity.",
    "Percolator.Verify.TypedCensorshipBounds.",
    "Percolator.Verify.TypedFrozenAndGenesis.",
    "Percolator.Verify.TypedGeneralLiveness.",
    "Percolator.Verify.TypedGenesisReachable.",
    "Percolator.Verify.TypedCompanionStrengthened.",
    "Percolator.Verify.TypedMultiMarketOutageExit.",
    "Percolator.Verify.TypedCoreExactRules.",
    "Percolator.Verify.TypedVaultAmmRewards.",
    "Percolator.Verify.TypedVaultAuditSpecs.",
    "Percolator.Verify.TypedGovernanceSpecs.",
    "Percolator.Verify.TypedIncentivesSpecs.",
    "Percolator.Verify.TypedIncentivesGenesisSpecs.",
    "Percolator.Verify.TypedMigrationBounty.",
    "Percolator.Verify.TypedCoreNoninterference.",
    "Percolator.Verify.TypedCoreNiSimpleVault.",
    "Percolator.Verify.TypedCoreNiRefreshClaimSupport.",
    "Percolator.Verify.TypedCoreNiRefreshClaim.",
    "Percolator.Verify.TypedCoreNiTrade.",
    "Percolator.Verify.TypedCoreUnconditionalExit.",
    "Percolator.Verify.TypedVaultExitLiveness.",
    "Percolator.Verify.TypedInsExitLiveness.",
    "Percolator.Verify.TypedIncentivesNotice.",
    "Percolator.Verify.PureKernels.",
    "Percolator.Verify.PureTradeCore.",
    "Percolator.Verify.PureLiquidateAndWindDown.",
    "Percolator.Verify.PureChainInvariants.",
    "Percolator.Verify.TypedLiqMode1Helpers.",
    "Percolator.Verify.TypedMultiDexUnscopedExit.",
    "Percolator.Verify.TypedLiqMode1StackFrame.",
    "Percolator.Verify.TypedMarketSumsT3.",
    "Percolator.Verify.TypedLiqMode1Exists.",
    "Percolator.Verify.TypedReduceOnlyForwardPrefix.",
    "Percolator.Verify.TypedReduceOnlyForwardStep.",
    "Percolator.Verify.TypedReduceOnlyForward.",
    "Percolator.Verify.TypedMarketSumsT4.",
    "Percolator.Verify.TypedMarketSumsTrace.",
    "Percolator.Verify.TypedLiqMode1Chain.",
    "Percolator.Verify.TypedRewardClaimExists.",
    "Percolator.Verify.TypedRewardClaimTail.",
    "Percolator.Verify.TypedRewardTraceInv.",
    "Percolator.Verify.TypedRewardCompiledTrace.",
    "Percolator.Verify.TypedRewardFullTrace.",
    "Percolator.Verify.TypedRewardAccountDbTrace.",
    "Percolator.Verify.TypedRewardAccountDbClosure.",
    "Percolator.Verify.TypedRewardAccountDbComplete.",
    "Percolator.Verify.TypedRewardAccountDbFinal.",
    "Percolator.Verify.TypedRewardAccountDbLiveness.",
    "Percolator.Verify.TypedRewardAccountDbClosureFinal.",
    "Percolator.Verify.TypedRewardAccountDbOpPres.",
    "Percolator.Verify.TypedInsCpiForward.",
    "Percolator.Verify.TypedInsCoreLiveOpsLaw.",
    "Percolator.Verify.TypedBufferNavAndBounty.",
    "Percolator.Verify.TypedInsWithdrawExists.",
    "Percolator.Verify.TypedInsRequestCloseExists.",
    "Percolator.Verify.TypedInsWithdrawPayment.",
    "Percolator.Verify.TypedCoreCpiDischarge.",
    "Percolator.Verify.TypedVaultCpiDischarge.",
    "Percolator.Verify.TypedVaultWithdrawExists.",
    "Percolator.Verify.TypedVaultWithdrawCpi.",
    "Percolator.Verify.TypedVaultWithdrawFinal.",
    "Percolator.Verify.TypedDustRouting.",
    "Percolator.Verify.TypedVaultWithdrawFull.",
    "Percolator.Verify.TypedVaultWithdrawSpotSafety.",
    "Percolator.Verify.TypedVaultSpotAlignedSufficiency.",
    "Percolator.Verify.TypedVaultOpenDelayedDischarge.",
    "Percolator.Verify.TypedVaultOpenDelayedWitness.",
    "Percolator.Verify.TypedVaultOpenDelayedWitnessRun.",
    "Percolator.Verify.TypedVaultOpenDelayedClosure.",
    "Percolator.Verify.TypedVaultOpenDelayedFinal.",
    "Percolator.Verify.TypedToken2022Guard.",
    "Percolator.Verify.TypedToken2022Ops.",
    "Percolator.Verify.TypedToken2022Vault.",
    "Percolator.Verify.TypedToken2022Chain.",
    "Percolator.Verify.Token2022InitFixture.",
    "Percolator.Verify.TypedEntrypointDispatch.",
    "Percolator.Verify.TypedShareLedgerTrace.",
    "Percolator.Verify.TypedShareLedgerOps.",
    "Percolator.Verify.TypedShareLedgerIns.",
    "Percolator.Verify.TypedShareLedgerInsDeposit.",
    "Percolator.Verify.TypedShareLedgerInsWithdraw.",
    "Percolator.Verify.TypedShareLedgerVault.",
    "Percolator.Verify.TypedShareLedgerVaultOps.",
    "Percolator.Verify.TypedShareLedgerVaultTakeover.",
    "Percolator.Verify.TypedShareLedgerVaultTakeoverCommit.",
    "Percolator.Verify.TypedShareLedgerVaultDeposit.",
    "Percolator.Verify.TypedShareLedgerVaultWithdraw.",
    "Percolator.Verify.TypedShareLedgerVaultWithdrawCommit.",
    "Percolator.Verify.TypedShareLedgerVaultWithdrawFinal.",
    "Percolator.Verify.TypedShareLedgerVaultTrace.",
    "Percolator.Verify.TypedLiqMultiLegExists.",
    "Percolator.Verify.TypedWindDownLosingLeg.",
    "Percolator.Verify.TypedLiqMultiLegMode1.",
    "Percolator.Verify.TypedCloseAccountExists.",
    "Percolator.Verify.TypedWithdrawOpenMultiLeg.",
    "Percolator.Verify.TypedAuditIndex.",
    "Percolator.Verify.TypedWindDownLosingComplete.",
    "Percolator.Verify.TypedReduceOnlyOffMark."
    , "Percolator.Verify.TypedLiqMultiLegCover."
  , "Percolator.Verify.TypedLiqMultiLegFinal."
  , "Percolator.Verify.TypedCoreInsBufLink."
  , "Percolator.Verify.TypedCoreLiveOpsDischarge."
  , "Percolator.Verify.TypedVaultDepositNoDilution."
  , "Percolator.Verify.TypedVaultDepositNavPost."
  , "Percolator.Verify.TypedVaultDepositWitness."
  , "Percolator.Verify.TypedVaultDepositWitnessFinal."
  , "Percolator.Verify.TypedLiqMultiLegComplete."
  , "Percolator.Verify.TypedRewardSettleAndTrace."
  , "Percolator.Verify.TypedCorePoolNavComplete."
  , "Percolator.Verify.TypedTokenOwnerPin."
  , "Percolator.Verify.TypedInsWithdrawMinPayout."
  , "Percolator.Verify.TypedWindDownClearClaim."
  , "Percolator.Verify.TypedLiveRefresh."
  , "Percolator.Verify.TypedResolveFrontedDebt."
  , "Percolator.Verify.TypedReduceOnlyMultiLegDispatch."
  , "Percolator.Verify.TypedCorePoolHistoryProjection."
  , "Percolator.Verify.TypedBufferShortfallAccounting."
  , "Percolator.Verify.TypedVaultOpenTrailGeneral."
  , "Percolator.Verify.TypedLiqBankruptcyFee."
  , "Percolator.Verify.TypedOpenOwnerScopedNi."
  , "Percolator.Verify.TypedOpenOwnerScopedHistory."
  , "Percolator.Verify.TypedLiqSolventPnl."
  , "Percolator.Verify.TypedLiqSelected."
  , "Percolator.Verify.TypedLiqPositiveFixture."
  , "Percolator.Verify.TypedLiqPositiveWitness."
  , "Percolator.Verify.TypedLiqLiveSelected."
  , "Percolator.Verify.TypedLiqLiveWitness."
  , "Percolator.Verify.TypedVaultDelayedFlat."
] do
    try
      LeanSVM.Verify.Hygiene.auditNamespace nsPrefix
    catch ex =>
      let report ← ex.toMessageData.toString
      let located ← locateFindings nsPrefix report
      logError m!"{nsPrefix}\n{located}"

end Percolator.Verify.TypedHygieneCheck
