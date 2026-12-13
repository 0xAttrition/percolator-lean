import Percolator.Verify.TypedRewardAccountDbComplete

/-!
Constructive settlement CPI writeback and downstream trace induction.

The complete step relation is reused without strengthening its constructors. The equivalence
below isolates the missing complete step preservation proof. It does not assume that the compiled
accounting discharges already establish receipt exactness, epoch binding, or token custody.

The runtime lemmas below cross the actual syscall validation and writeback boundary. They do not
assume a successful burn or transfer. Connecting the compiled handler's staging to these input
conditions, and proving the five successful database transitions preserve the full invariant,
remain separate obligations.
-/
namespace Percolator.Verify.TypedRewardAccountDbLiveness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardClaimTail
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardTraceInv

/-- Reuse the existing five-opcode relation, including rollback, clock ticks, and donations. -/
abbrev CompleteRewardDbStep :=
  Percolator.Verify.TypedRewardAccountDbComplete.CompleteRewardDbStep

/-- Reuse the existing reflexive-transitive closure without adding invariant certificates. -/
abbrev CompleteRewardDbTrace :=
  Percolator.Verify.TypedRewardAccountDbComplete.CompleteRewardDbTrace

/-- Runtime guards on an explicitly computed proposal, independently of callee success. -/
structure SettlementCpiRuntimeInput (s : SvmState)
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (inv : CpiInvocation) (proposed : UInt64 → UInt8) : Prop where
  instruction : ixPtr ≠ 0
  infos : infosLen = 0 ∨ infosPtr ≠ 0
  count : infosLen ≤ 255
  decode : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
  privileges : cpiPrivilegesValid s.mem inv = true
  accounts : cpiAccountInfosValid inv = true
  baseline : s.cpiBaselineMem.isSome = true →
    cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
      s.cpiBaselineSlots = true
  writeback : cpiModeOf s inv = .committed → cpiCommittedWritebackOk s.mem proposed inv = true
  lengths : cpiDataLensValid s.mem proposed inv inv.infos = true
  allocation : s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease s.mem proposed inv inv.infos
  budget : s.txDataAllocated + cpiTotalDataIncrease s.mem proposed inv inv.infos ≤ MAX_TX_DATA_ALLOC

/-- Agave commits precisely the writable windows of the computed CPI proposal. -/
def settlementCpiPost (s : SvmState) (inv : CpiInvocation) (proposed : UInt64 → UInt8) : SvmState :=
  let committed := fun a => if (inv.infos.filterMap
    (cpiWriteWindowOf s.mem proposed inv · (cpiModeOf s inv))).any (·.contains a)
    then proposed a else s.mem a
  let returned := match s.cpiReturnDataHandler s.mem inv with
    | none => ([], [])
    | some (pid, data) => if data.isEmpty then ([], []) else (data, pid)
  { s with
    mem := committed
    txDataAllocated := s.txDataAllocated + cpiTotalDataIncrease s.mem proposed inv inv.infos
    returnData := returned.1
    returnDataProgramId := returned.2
    cpiBaselineMem := if s.cpiBaselineMem.isSome then some committed else s.cpiBaselineMem
    cpiTrace := s.cpiTrace ++ [inv] }

private theorem settlementCpi_runtime_succeeds {s : SvmState}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {inv : CpiInvocation} {proposed : UInt64 → UInt8}
    (input : SettlementCpiRuntimeInput s ixPtr infosPtr infosLen seedsPtr seedsLen inv proposed)
    (handler : s.cpiHandler s.mem inv = (0, proposed)) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s =
      .ok 0 (settlementCpiPost s inv proposed) := by
  exact LeanSVM.Verify.ConstructiveCpiFwd.sysInvokeSignedC_succeeds
    ixPtr infosPtr infosLen seedsPtr seedsLen s inv proposed input.instruction input.infos
    input.count input.decode input.privileges input.accounts input.baseline handler
    input.writeback input.lengths input.allocation input.budget

/-- The SPL burn proposal debits the escrow and mint supply. -/
def settlementBurnMem (mem : UInt64 → UInt8) (src mint : CpiAccountInfo) (amount : UInt64) :
    UInt64 → UInt8 :=
  memWriteU64 (memWriteU64 mem (src.dataPtr + 64)
    (memReadU64 mem (src.dataPtr + 64) - amount))
    (mint.dataPtr + 36) (memReadU64 mem (mint.dataPtr + 36) - amount)

/-- Constructive SPL burn through the actual syscall, without an assumed burn execution. -/
theorem settlementBurn_syscall_succeeds {s : SvmState}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {inv : CpiInvocation}
    {src mint auth : CpiAccountInfo} {amount : UInt64}
    (handler : s.cpiHandler = defaultCpiHandler)
    (burn : BurnCpiInput s.mem inv src mint auth amount)
    (runtime : SettlementCpiRuntimeInput s ixPtr infosPtr infosLen seedsPtr seedsLen inv
      (settlementBurnMem s.mem src mint amount)) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s =
      .ok 0 (settlementCpiPost s inv (settlementBurnMem s.mem src mint amount)) := by
  apply settlementCpi_runtime_succeeds runtime
  rw [handler]
  exact burnCpi_succeeds burn

/-- Native sink settlement moves lamports as well as the two token balances. -/
def settlementNativeSinkMem (mem : UInt64 → UInt8) (src dst : CpiAccountInfo) (amount : UInt64) :
    UInt64 → UInt8 :=
  let tokens := sinkTokenMem mem src dst amount
  memWriteU64 (memWriteU64 tokens src.lamportsPtr
    (memReadU64 tokens src.lamportsPtr - amount)) dst.lamportsPtr
    (memReadU64 tokens dst.lamportsPtr + amount)

/-- Constructive native sink syscall with exact lamport writeback and no non-native interface. -/
theorem settlementNativeSink_syscall_succeeds {s : SvmState}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {amount : UInt64}
    (handler : s.cpiHandler = defaultCpiHandler)
    (sink : SinkCpiInput s.mem inv src mint dst auth amount)
    (native : memReadU32 s.mem (src.dataPtr + 109) ≠ 0)
    (runtime : SettlementCpiRuntimeInput s ixPtr infosPtr infosLen seedsPtr seedsLen inv
      (settlementNativeSinkMem s.mem src dst amount)) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s =
      .ok 0 (settlementCpiPost s inv (settlementNativeSinkMem s.mem src dst amount)) := by
  apply settlementCpi_runtime_succeeds runtime
  rw [handler]
  have result := sinkCpi_succeeds sink
  have enabled : (memReadU32 s.mem (src.dataPtr + 109) != 0) = true := bne_iff_ne.mpr native
  simpa only [enabled, Bool.true_eq, ↓reduceIte, settlementNativeSinkMem] using result

/-- Complete trace preservation is exactly the remaining complete step preservation obligation. -/
theorem completeRewardDbTrace_preserves_inv_iff (authPda : Pubkey) :
    (∀ {L L' c d}, CompleteRewardDbInv authPda L c →
      CompleteRewardDbTrace authPda L c L' d → CompleteRewardDbInv authPda L' d) ↔
    (∀ {L L' c d}, CompleteRewardDbInv authPda L c →
      CompleteRewardDbStep authPda L c L' d → CompleteRewardDbInv authPda L' d) := by
  constructor
  · intro preserves L L' c d inv step
    exact preserves inv
      ((Percolator.Verify.TypedRewardAccountDbComplete.CompleteRewardDbTrace.refl L c).step step)
  · intro preserves L L' c d inv trace
    induction trace with
    | refl => exact inv
    | step previous step ih => exact preserves (ih inv) step

/-- Claim dispatch follows after complete step preservation has actually been established. -/
theorem completeRewardDbTrace_claimQuote_liveness_of_step_preservation {authPda : Pubkey}
    (preserves : ∀ {L L' c d}, CompleteRewardDbInv authPda L c →
      CompleteRewardDbStep authPda L c L' d → CompleteRewardDbInv authPda L' d)
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {ep rc bd au dt qm tp : AccountView}
    {before after : List (AccountView × List AccountView)} {pre rest : List AccountView}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (trace : CompleteRewardDbTrace authPda L₀ c₀ L c)
    (reads : RewardDbReadback L c view (tx.serialize L c))
    (cfgMeta : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view)
      ep rc bd au dt qm tp before after pre rest) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      tx.Succeeds L c (commitTx c tx.metas tx.signers post) ∧
      tx.execute L c = commitTx c tx.metas tx.signers post ∧
      ClaimPost (view L.cfgKey) ep rc bd (view L.quoteVaultKey) dt (tx.serialize L c) post := by
  have current := (completeRewardDbTrace_preserves_inv_iff authPda).mpr preserves initial trace
  exact current.claimQuote_liveness reads cfgMeta inputs

/-- Positive native sink settlement cannot instantiate the old `SettleReady` contract. -/
theorem settleReady_excludes_positive_native_sink {s : SvmState} {n : UInt64}
    {cfg ep esc tm tp au sink : AccountView}
    (ready : SettleReady s n cfg ep esc tm tp au sink)
    (positive : 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (mode : s.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0)
    (native : s.readU32 (esc.dataPtr + 109) ≠ 0) : False := by
  exact sinkIn_excludes_native (ready.sink positive mode).1 native

/-- The old dispatch-existence theorem's tail inputs have the same native limitation. -/
theorem settleIn_excludes_positive_native_sink {s : SvmState} {n : UInt64}
    {cfg ep esc tm tp au sink : AccountView}
    (inputs : SettleIn s n cfg ep esc tm tp au sink)
    (positive : 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (mode : s.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0)
    (native : s.readU32 (esc.dataPtr + 109) ≠ 0) : False := by
  exact sinkIn_excludes_native (inputs.sink positive mode).1 native

end Percolator.Verify.TypedRewardAccountDbLiveness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardAccountDbLiveness."
