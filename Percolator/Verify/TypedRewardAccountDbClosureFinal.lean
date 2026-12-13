import Percolator.Verify.TypedRewardAccountDbLiveness

/-!
Native settlement postconditions and constructive native CPI readback.
The native footprint includes both serialized lamport words in addition to `Wsettle`.
-/
namespace Percolator.Verify.TypedRewardAccountDbClosureFinal

open LeanSVM LeanSVM.Input LeanSVM.Verify
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardClaimTail
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbLiveness

/-- Settlement data and stack writes, plus the two native lamport words. -/
def WsettleNative (cfg ep esc tm sink : AccountView) (x : Ptr) : Prop :=
  Wsettle cfg ep esc tm sink x ∨ Sp (esc + 72) 8 x ∨ Sp (sink + 72) 8 x

/-- Exact native settlement accounting, token movement, lamport movement, and memory frame. -/
def SettlePostNative (cfg ep esc tm sink : AccountView) (t u : SvmState) : Prop :=
  u.readU8 (ep.dataPtr + EpochOff.settled) = 1 ∧
  (u.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat =
    epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat = 0 ∧
  (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      ((t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat -
        epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat +
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat =
    nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  u.readU64 (ep.dataPtr + EpochOff.claimedQuote) = t.readU64 (ep.dataPtr + EpochOff.claimedQuote) ∧
  u.readU64 (ep.dataPtr + EpochOff.claimedBids) = t.readU64 (ep.dataPtr + EpochOff.claimedBids) ∧
  u.readU64 (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) =
    t.readU64 (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) - t.readU64 (ep.dataPtr + EpochOff.totalBids) ∧
  u.readU64 (sink.dataPtr + SPL_TOKEN_AMOUNT_OFF) =
    t.readU64 (sink.dataPtr + SPL_TOKEN_AMOUNT_OFF) + t.readU64 (ep.dataPtr + EpochOff.totalBids) ∧
  u.readU64 (esc + 72) = t.readU64 (esc + 72) - t.readU64 (ep.dataPtr + EpochOff.totalBids) ∧
  u.readU64 (sink + 72) = t.readU64 (sink + 72) + t.readU64 (ep.dataPtr + EpochOff.totalBids) ∧
  (∀ x, ¬ WsettleNative cfg ep esc tm sink x → u.mem x = t.mem x)

/-- Logs do not affect native settlement accounting or its write footprint. -/
theorem SettlePostNative.logs {cfg ep esc tm sink : AccountView} {s t : SvmState}
    {logs : List String} (post : SettlePostNative cfg ep esc tm sink s t) :
    SettlePostNative cfg ep esc tm sink s { t with logs := logs } := post

/-- The native frame permits each old settlement write. -/
theorem WsettleNative.of_settle {cfg ep esc tm sink : AccountView} {x : Ptr}
    (inside : Wsettle cfg ep esc tm sink x) : WsettleNative cfg ep esc tm sink x :=
  Or.inl inside

/-- With disjoint serialized words, the native proposal debits the original lamport balance. -/
theorem nativeSink_proposal_debit {mem : UInt64 → UInt8} {src dst : CpiAccountInfo}
    {amount : UInt64}
    (srcFits : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (dstFits : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (lamportsFit : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (destLamportsFit : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (srcSeparate : spansDisjoint (src.dataPtr + 64) 8 src.lamportsPtr 8)
    (dstSeparate : spansDisjoint (dst.dataPtr + 64) 8 src.lamportsPtr 8)
    (lamportsSeparate : spansDisjoint dst.lamportsPtr 8 src.lamportsPtr 8) :
    memReadU64 (settlementNativeSinkMem mem src dst amount) src.lamportsPtr =
      memReadU64 mem src.lamportsPtr - amount := by
  unfold settlementNativeSinkMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ destLamportsFit lamportsFit lamportsSeparate]
  rw [memReadU64_writeU64_same]
  unfold sinkTokenMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ dstFits lamportsFit dstSeparate]
  rw [memReadU64_writeU64_disjoint _ _ _ _ srcFits lamportsFit srcSeparate]

/-- Four disjoint eight-byte words sufficient for native transfer readback. -/
structure NativeSinkWordGeometry (src dst : CpiAccountInfo) : Prop where
  sourceAmount : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64
  sinkAmount : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64
  sourceLamports : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64
  sinkLamports : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64
  amounts : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8
  sourceSource : spansDisjoint (src.dataPtr + 64) 8 src.lamportsPtr 8
  sourceSink : spansDisjoint (src.dataPtr + 64) 8 dst.lamportsPtr 8
  sinkSource : spansDisjoint (dst.dataPtr + 64) 8 src.lamportsPtr 8
  sinkSink : spansDisjoint (dst.dataPtr + 64) 8 dst.lamportsPtr 8
  lamports : spansDisjoint src.lamportsPtr 8 dst.lamportsPtr 8

/-- Exact source-token debit in the native proposal. -/
theorem nativeSink_proposal_sourceAmount {mem : UInt64 → UInt8} {src dst : CpiAccountInfo}
    {amount : UInt64} (g : NativeSinkWordGeometry src dst) :
    memReadU64 (settlementNativeSinkMem mem src dst amount) (src.dataPtr + 64) =
      memReadU64 mem (src.dataPtr + 64) - amount := by
  unfold settlementNativeSinkMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ g.sinkLamports g.sourceAmount
    (spansDisjoint_symm g.sourceSink)]
  rw [memReadU64_writeU64_disjoint _ _ _ _ g.sourceLamports g.sourceAmount
    (spansDisjoint_symm g.sourceSource)]
  unfold sinkTokenMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ g.sinkAmount g.sourceAmount
    (spansDisjoint_symm g.amounts)]
  rw [memReadU64_writeU64_same]

/-- Exact destination-token credit in the native proposal. -/
theorem nativeSink_proposal_sinkAmount {mem : UInt64 → UInt8} {src dst : CpiAccountInfo}
    {amount : UInt64} (g : NativeSinkWordGeometry src dst) :
    memReadU64 (settlementNativeSinkMem mem src dst amount) (dst.dataPtr + 64) =
      memReadU64 mem (dst.dataPtr + 64) + amount := by
  unfold settlementNativeSinkMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ g.sinkLamports g.sinkAmount
    (spansDisjoint_symm g.sinkSink)]
  rw [memReadU64_writeU64_disjoint _ _ _ _ g.sourceLamports g.sinkAmount
    (spansDisjoint_symm g.sinkSource)]
  unfold sinkTokenMem
  rw [memReadU64_writeU64_same]
  rw [memReadU64_writeU64_disjoint _ _ _ _ g.sourceAmount g.sinkAmount g.amounts]

/-- Exact destination-lamport credit in the native proposal. -/
theorem nativeSink_proposal_credit {mem : UInt64 → UInt8} {src dst : CpiAccountInfo}
    {amount : UInt64} (g : NativeSinkWordGeometry src dst) :
    memReadU64 (settlementNativeSinkMem mem src dst amount) dst.lamportsPtr =
      memReadU64 mem dst.lamportsPtr + amount := by
  unfold settlementNativeSinkMem
  rw [memReadU64_writeU64_same]
  unfold sinkTokenMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ g.sinkAmount g.sinkLamports g.sinkSink]
  rw [memReadU64_writeU64_disjoint _ _ _ _ g.sourceAmount g.sinkLamports g.sourceSink]

/-- Committed writable-window coverage gives exact lamport readback from the proposal. -/
theorem settlementCpiPost_lamports {s : SvmState} {inv : CpiInvocation}
    {proposed : UInt64 → UInt8} {p : Ptr}
    (fits : p.toNat + 8 ≤ 2 ^ 64)
    (covered : ∀ x, inSpanNat p 8 x →
      ((inv.infos.filterMap (cpiWriteWindowOf s.mem proposed inv · (cpiModeOf s inv))).any
        (·.contains x)) = true) :
    (settlementCpiPost s inv proposed).readU64 p = memReadU64 proposed p := by
  change (settlementCpiPost s inv proposed).readU64 p =
    ({ SvmState.empty with mem := proposed } : SvmState).readU64 p
  apply readU64_eq_of_mem_agree fits
  intro x inside
  change (if _ then proposed x else s.mem x) = proposed x
  rw [covered x inside]
  rfl

/-- Constructive SPL burn execution with exact committed escrow and mint-supply debits. -/
theorem burn_syscall_exact_balances
    {s : SvmState} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {inv : CpiInvocation} {src mint auth : CpiAccountInfo} {amount : UInt64}
    (handler : s.cpiHandler = defaultCpiHandler)
    (input : BurnCpiInput s.mem inv src mint auth amount)
    (runtime : SettlementCpiRuntimeInput s ixPtr infosPtr infosLen seedsPtr seedsLen inv
      (settlementBurnMem s.mem src mint amount))
    (sourceFits : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (supplyFits : (mint.dataPtr + 36).toNat + 8 ≤ 2 ^ 64)
    (separate : spansDisjoint (mint.dataPtr + 36) 8 (src.dataPtr + 64) 8)
    (covered : ∀ p ∈ [src.dataPtr + 64, mint.dataPtr + 36], ∀ x, inSpanNat p 8 x →
      ((inv.infos.filterMap (cpiWriteWindowOf s.mem (settlementBurnMem s.mem src mint amount)
        inv · (cpiModeOf s inv))).any (·.contains x)) = true) :
    let post := settlementCpiPost s inv (settlementBurnMem s.mem src mint amount)
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 post ∧
      post.readU64 (src.dataPtr + 64) = memReadU64 s.mem (src.dataPtr + 64) - amount ∧
      post.readU64 (mint.dataPtr + 36) = memReadU64 s.mem (mint.dataPtr + 36) - amount := by
  refine ⟨settlementBurn_syscall_succeeds handler input runtime, ?_, ?_⟩
  · rw [settlementCpiPost_lamports sourceFits (covered _ (by simp))]
    unfold settlementBurnMem
    rw [memReadU64_writeU64_disjoint _ _ _ _ supplyFits sourceFits separate]
    rw [memReadU64_writeU64_same]
  · rw [settlementCpiPost_lamports supplyFits (covered _ (by simp))]
    unfold settlementBurnMem
    rw [memReadU64_writeU64_same]

/-- Successful native CPI execution with all four exact committed balance changes.
The assumptions describe the input, runtime guards, geometry, and writable-window coverage.
No successful CPI execution or post-state balance is assumed. -/
theorem nativeSink_syscall_exact_balances
    {s : SvmState} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {inv : CpiInvocation} {src mint dst auth : CpiAccountInfo} {amount : UInt64}
    (handler : s.cpiHandler = defaultCpiHandler)
    (input : SinkCpiInput s.mem inv src mint dst auth amount)
    (native : memReadU32 s.mem (src.dataPtr + 109) ≠ 0)
    (runtime : SettlementCpiRuntimeInput s ixPtr infosPtr infosLen seedsPtr seedsLen inv
      (settlementNativeSinkMem s.mem src dst amount))
    (g : NativeSinkWordGeometry src dst)
    (covered : ∀ p ∈ [src.dataPtr + 64, dst.dataPtr + 64, src.lamportsPtr, dst.lamportsPtr],
      ∀ x, inSpanNat p 8 x →
        ((inv.infos.filterMap (cpiWriteWindowOf s.mem (settlementNativeSinkMem s.mem src dst amount)
          inv · (cpiModeOf s inv))).any (·.contains x)) = true) :
    let post := settlementCpiPost s inv (settlementNativeSinkMem s.mem src dst amount)
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 post ∧
      post.readU64 (src.dataPtr + 64) = memReadU64 s.mem (src.dataPtr + 64) - amount ∧
      post.readU64 (dst.dataPtr + 64) = memReadU64 s.mem (dst.dataPtr + 64) + amount ∧
      post.readU64 src.lamportsPtr = memReadU64 s.mem src.lamportsPtr - amount ∧
      post.readU64 dst.lamportsPtr = memReadU64 s.mem dst.lamportsPtr + amount := by
  refine ⟨settlementNativeSink_syscall_succeeds handler input native runtime, ?_, ?_, ?_, ?_⟩
  · exact (settlementCpiPost_lamports g.sourceAmount (covered _ (by simp))).trans
      (nativeSink_proposal_sourceAmount g)
  · exact (settlementCpiPost_lamports g.sinkAmount (covered _ (by simp))).trans
      (nativeSink_proposal_sinkAmount g)
  · exact (settlementCpiPost_lamports g.sourceLamports (covered _ (by simp))).trans
      (nativeSink_proposal_debit g.sourceAmount g.sinkAmount g.sourceLamports g.sinkLamports
        g.sourceSource g.sinkSource (spansDisjoint_symm g.lamports))
  · exact (settlementCpiPost_lamports g.sinkLamports (covered _ (by simp))).trans
      (nativeSink_proposal_credit g)


open LeanSVM.CPI LeanSVM.Verify.SvmPeel LeanSVM.Verify.MathSpecs LeanSVM.Verify.ConstructiveAuto
open Percolator.Verify.TypedRewardClaimExists Percolator.Verify.TypedReduceOnlyForward
open LeanSVM.Verify.TxForward

/-- Arguments prepared by the compiled signed CPI marshalling prefix. -/
structure SettleCall where
  instruction : Ptr
  infos : Ptr
  count : UInt64
  seeds : Ptr
  seedCount : UInt64

private theorem settle_bind_assoc {α β γ : Type} (m : SolanaM α)
    (f : α → SolanaM β) (g : β → SolanaM γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s
  simp only [Bind.bind, SolanaM.bind]
  cases m s with
  | ok a t => rfl
  | err code t => rfl

/-- The burn prefix performs marshalling only, stopping before the syscall. -/
def settleBurnStage (tokenProg account mint authority : AccountView)
    (amount : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM SettleCall := do
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  let sbuf := buf + 272
  storeU8 data 0 8
  storeU64 data 1 amount
  writeMeta metas account 1 0
  writeMeta (metas + 16) mint 1 0
  writeMeta (metas + 32) authority 0 1
  writeAccountInfo infos account
  writeAccountInfo (infos + 56) mint
  writeAccountInfo (infos + 112) authority
  writeInstruction buf tokenProg.keyPtr metas 3 data 9
  let signersArr ← writeRewPdaSeeds sbuf cfgKeyPtr bump
  pure ⟨buf, infos, 3, signersArr, 1⟩

private theorem settleBurn_split (tp esc tm au : AccountView) (amount : UInt64)
    (key : Ptr) (bump : UInt8) :
    tokenBurnSigned tp esc tm au amount key bump = (do
      let args ← settleBurnStage tp esc tm au amount key bump
      let rc ← sysInvokeSignedC args.instruction args.infos args.count args.seeds args.seedCount
      SolanaM.require (rc == 0) rc) := by
  unfold tokenBurnSigned settleBurnStage
  simp only [settle_bind_assoc]
  rfl


/-- Settlement guard and arithmetic inputs, with neither a burn nor a sink execution field. -/
structure SettleCore (t : SvmState) (cfg ep esc tm tp : AccountView) : Prop where
  activePos : 0 < (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat
  epKey : decide (readPubkey t ep.keyPtr =
      readPubkey t (cfg.dataPtr + RewOff.activeEpochAcc)) = true
  settled0 : t.readU8 (ep.dataPtr + EpochOff.settled) = 0
  slotGe : (t.readU64 (ep.dataPtr + EpochOff.endSlot)).toNat ≤ t.slot.toNat
  escKey : decide (readPubkey t esc.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetEscrow)) =
    true
  tmKey : decide (readPubkey t tm.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetMint)) = true
  tpKey : decide (readPubkey t tp.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetTokProg)) =
    true
  room : StackRoom t 520
  align : t.stackSp.toNat % 8 = 0
  virt3 : (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat + 3 < 2 ^ 64
  denomFit : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
    (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
  rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
    ((t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat -
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) < 2 ^ 64
  pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
    epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64

/-- Raw marshalling and runtime guards for a burn. No callee success is a field. -/
structure BurnSyscallStage (z : SvmState) (cfg esc tm tp au : AccountView)
    (amount : UInt64) (bump : UInt8) where
  args : SettleCall
  staged : SvmState
  inv : CpiInvocation
  src : CpiAccountInfo
  mint : CpiAccountInfo
  auth : CpiAccountInfo
  marshalling : settleBurnStage tp esc tm au amount cfg.keyPtr bump z = .ok args staged
  frame : FrW z staged (fun x => x.toNat < STACK_MEM_HI.toNat)
  metadata : TailMeta z staged
  room : StackRoom staged 8
  baseline : staged.cpiBaselineMem = none
  allocation : cpiTotalDataIncrease staged.mem
    (settlementBurnMem staged.mem src mint amount) inv inv.infos = 0
  source : src.dataPtr = esc.dataPtr
  supply : mint.dataPtr = tm.dataPtr
  sourceFits : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64
  supplyFits : (mint.dataPtr + 36).toNat + 8 ≤ 2 ^ 64
  input : BurnCpiInput staged.mem inv src mint auth amount
  runtime : SettlementCpiRuntimeInput staged args.instruction args.infos args.count
    args.seeds args.seedCount inv (settlementBurnMem staged.mem src mint amount)

private theorem settlementBurn_syscall_post {z : SvmState} {cfg esc tm tp au : AccountView}
    {amount : UInt64} {bump : UInt8} (handler : z.cpiHandler = defaultCpiHandler)
    (raw : BurnSyscallStage z cfg esc tm tp au amount bump) :
    ∃ w, tokenBurnSigned tp esc tm au amount cfg.keyPtr bump z = .ok () w ∧
      StackRoom w 8 ∧ TailMeta z w ∧
      FrW z w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
        Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) := by
  let w := settlementCpiPost raw.staged raw.inv
    (settlementBurnMem raw.staged.mem raw.src raw.mint amount)
  have run := settlementBurn_syscall_succeeds (raw.metadata.1.trans handler) raw.input raw.runtime
  have frame : FrW raw.staged w (fun x =>
      Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) := by
    intro x outside
    have sourceOutside : ¬ inSpan (raw.src.dataPtr + 64) 8 x := by
      rw [raw.source]
      exact fun h => outside (Or.inl h)
    have supplyOutside : ¬ inSpan (raw.mint.dataPtr + 36) 8 x := by
      rw [raw.supply]
      exact fun h => outside (Or.inr h)
    change (if _ then _ else _) = _
    split
    · unfold settlementBurnMem
      rw [memWriteU64_outside _ _ _ _ raw.supplyFits supplyOutside]
      exact memWriteU64_outside _ _ _ _ raw.sourceFits sourceOutside
    · rfl
  refine ⟨w, ?_, raw.room, ?_, ?_⟩
  · rw [settleBurn_split]
    simp only [Bind.bind, SolanaM.bind, raw.marshalling, run]
    rfl
  · apply raw.metadata.trans
    simp [TailMeta, w, settlementCpiPost, raw.allocation, raw.baseline]
  · intro x outside
    exact (frame x (fun h => outside (Or.inr h))).trans
      (raw.frame x (fun h => outside (Or.inl h)))

/-- Constructive opcode-3 SPL burn, deriving the burn execution from its raw syscall guards. -/
theorem settleEpoch_dispatch_spl_burn {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly ACC_MEM_LO s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s)
    (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (core : SettleCore s cfg ep esc tm tp)
    (len : decide (ix.len ≥ 1) = true) (op : s.readU8 ix.ptr = 3)
    (mode : s.readU8 (cfg.dataPtr + RewOff.burnMode) = 0)
    (handler : s.cpiHandler = defaultCpiHandler)
    (staging : ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = s.mem x) → TailMeta s z →
      Nonempty (BurnSyscallStage z cfg esc tm tp au (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU8 (cfg.dataPtr + RewOff.pdaBump)))) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO s = .ok () post ∧ SettlePost cfg ep esc tm sink s post := by
  have inputs : SettleIn s n cfg ep esc tm tp au sink :=
    { activePos := core.activePos
      epKey := core.epKey
      settled0 := core.settled0
      slotGe := core.slotGe
      escKey := core.escKey
      tmKey := core.tmKey
      tpKey := core.tpKey
      room := core.room
      align := core.align
      virt3 := core.virt3
      denomFit := core.denomFit
      rollFit := core.rollFit
      pendFit := core.pendFit
      burn := by
        intro _ _ z room frame metadata
        obtain ⟨raw⟩ := staging z room frame metadata
        exact settlementBurn_syscall_post (metadata.1.trans handler) raw
      sink := by
        intro _ nonzero
        exact (nonzero mode).elim }
  obtain ⟨post, run, result, _⟩ := reward_settleEpoch_dispatch_exists
    parse c1 c2 c3 c4 c5 guards geo inputs len op
  exact ⟨post, run, result⟩


private def settleTransferExecStage (tp : AccountView) (accs : Ptr) (amount : UInt64)
    (decimals : UInt8) (signers : Ptr) : SolanaM SettleCall := do
  let source ← loadU64 accs 0
  let mint ← loadU64 accs 8
  let dest ← loadU64 accs 16
  let authority ← loadU64 accs 24
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  storeU8 data 0 12
  storeU64 data 1 amount
  storeU8 data 9 decimals
  writeMeta metas source 1 0
  writeMeta (metas + 16) mint 0 0
  writeMeta (metas + 32) dest 1 0
  writeMeta (metas + 48) authority 0 1
  writeAccountInfo infos source
  writeAccountInfo (infos + 56) mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) authority
  writeInstruction buf tp.keyPtr metas 4 data 10
  pure ⟨buf, infos, 4, signers, if signers == 0 then 0 else 1⟩

/-- Signed transfer marshalling, with no invocation or callee execution. -/
def settleTransferStage (tp esc tm sink au : AccountView) (amount : UInt64)
    (decimals : UInt8) (key : Ptr) (bump : UInt8) : SolanaM SettleCall := do
  let sbuf ← stackAlloc 104
  storeU64 sbuf 0 esc
  storeU64 sbuf 8 tm
  storeU64 sbuf 16 sink
  storeU64 sbuf 24 au
  let seedBuf := sbuf + 32
  let seedsArr := sbuf + 40
  let signersArr := sbuf + 88
  storeU32 seedBuf 0 TAG_REW_AUTH
  storeU8 seedBuf 4 bump
  storeU64 seedsArr 0 seedBuf
  storeU64 seedsArr 8 4
  storeU64 seedsArr 16 key
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (seedBuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  settleTransferExecStage tp sbuf amount decimals signersArr

private theorem settleTransfer_split (tp esc tm sink au : AccountView) (amount : UInt64)
    (decimals : UInt8) (key : Ptr) (bump : UInt8) :
    tokenTransferCheckedSigned tp esc tm sink au amount decimals TAG_REW_AUTH key bump = (do
      let args ← settleTransferStage tp esc tm sink au amount decimals key bump
      let rc ← sysInvokeSignedC args.instruction args.infos args.count args.seeds args.seedCount
      SolanaM.require (rc == 0) rc) := by
  unfold tokenTransferCheckedSigned settleTransferStage settleTransferExecStage
  simp only [settle_bind_assoc]
  rfl

private theorem settleMid_native (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleCore t cfg ep esc tm tp)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMeta1 : TailMeta t z1) (hRoom1 : StackRoom z1 8) (hRoom465 : StackRoom z1 465)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (mode : t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0) (P : SvmState → Prop)
    (finish : ∀ z2 : SvmState, FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat) →
      TailMeta t z2 → StackRoom z2 457 → ∀ r : UInt64,
      r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      ∃ u, settleSinkProg n cfg ep esc tm tp au sink
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧ P u) :
    ∃ u, settleMid n cfg ep esc tm tp au z1 = .ok () u ∧ P u := by
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ :=
    settleMid_loadsPk cfg ep esc tm tp au sink t z1 G hFrW1
  obtain ⟨hl7, hl8, hl9, hl10, hl11, hl12⟩ :=
    settleMid_loadsRd cfg ep esc tm tp au sink t z1 G hFrW1
  unfold settleMid
  dsimp only
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hl1, hl2]
  refine seq_req I.escKey ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hl3, hl4]
  refine seq_req I.tmKey ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hl5, hl6]
  refine seq_req I.tpKey ?_
  refine seq_ld rfl ?_
  rw [hl7]
  refine seq_ld rfl ?_
  rw [hl8]
  refine seq_ld rfl ?_
  rw [hl9]
  refine seq_ld rfl ?_
  rw [hl10]
  refine seq_ld rfl ?_
  rw [hl11]
  refine seq_ld rfl ?_
  rw [hl12]
  have htot : (t.readU64 (ep.dataPtr + EpochOff.totalBids)) > 0 :=
    UInt64.lt_iff_toNat_lt.mpr htotN
  rw [ite_eq_left htot]
  have hDenomN : (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
      t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat =
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat :=
    u64_add_toNat_noWrap I.denomFit
  have hFloorEq : floorMulDiv (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
          t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat =
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
    rw [hDenomN]
    unfold epochQuotePaidNat batchPayoutNat floorMulDiv
    rw [ite_eq_right (by omega : ¬ ((t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat = 0))]
  have hBound : floorMulDiv (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
          t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 := by
    rw [hFloorEq]
    exact Nat.lt_of_le_of_lt ((epochQuotePaid_le_pot _ _ _).1)
      (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat_lt
  have hNz : (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
      t.readU64 (ep.dataPtr + EpochOff.virtBids)) ≠ 0 := by
    intro hzh
    have hh := congrArg UInt64.toNat hzh
    rw [hDenomN] at hh
    simp only [UInt64.toNat_zero] at hh
    omega
  refine seq_add I.denomFit ?_
  refine seq_mul_meta hNz hBound hRoom1 ?_
  intro r z2 hFr2 hMeta2 hrNat
  rw [hFloorEq] at hrNat
  have hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat) :=
    hFrW1.trans (FrW.ofFr hFr2)
  have hMetaT2 : TailMeta t z2 := hMeta1.trans hMeta2
  have hRoom2 : StackRoom z2 457 :=
    ⟨by have a1 := hFr2.1.1
        have a2 := hRoom465.1
        omega, Nat.le_trans hFr2.1.2 hRoom465.2⟩
  rw [ite_eq_right (by simp [beq_iff_eq, mode])]
  exact finish z2 hFrW2 hMetaT2 hRoom2 r hrNat

private theorem settleTail_native (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t : SvmState) (G : GeoS cfg ep au esc tm tp sink) (I : SettleCore t cfg ep esc tm tp)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (mode : t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0) (P : SvmState → Prop)
    (finish : ∀ z2 : SvmState, FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat) →
      TailMeta t z2 → StackRoom z2 457 → ∀ r : UInt64,
      r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      ∃ u, settleSinkProg n cfg ep esc tm tp au sink
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧ P u) :
    ∃ u, settleTail n cfg ep esc tm tp au t = .ok () u ∧ P u := by
  have hG : GeoS cfg ep au esc tm tp sink := G
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cEnd : EpochOff.endSlot.toNat = 88 := rfl
  have dEp := hdp.dEp
  have dEnd := hdp.dEnd
  unfold settleTail
  refine seq_ld rfl ?_
  refine seq_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr I.activePos)) ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  refine seq_req I.epKey ?_
  refine seq_ld rfl ?_
  have hSet : ((t.readU8 (ep.dataPtr + EpochOff.settled)) == 0) = true := by
    rw [I.settled0]
    decide
  refine seq_req hSet ?_
  refine seq_getSlot (I.room.mono (by omega)) I.align ?_
  intro z1 hFr1 hMeta1 _hSlot1
  have hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat) := FrW.ofFr hFr1
  have hRoom1 : StackRoom z1 8 :=
    ⟨by have a1 := hFr1.1.1
        have a2 := I.room.1
        omega, Nat.le_trans hFr1.1.2 I.room.2⟩
  have hRoom465 : StackRoom z1 465 :=
    ⟨by have a1 := hFr1.1.1
        have a2 := I.room.1
        omega, Nat.le_trans hFr1.1.2 I.room.2⟩
  refine seq_ld rfl ?_
  rw [hFrW1.rd64 _ (by omega) (by
    intro x hx hWx
    unfold Sp at hx
    omega)]
  refine seq_req (decide_eq_true (UInt64.le_iff_toNat_le.mpr I.slotGe)) ?_
  exact settleMid_native n cfg ep esc tm tp au sink t z1 hG I hFrW1 hMeta1 hRoom1 hRoom465
    htotN mode P finish


/-- The native branch guards and signed transfer marshalling, stopping before invocation. -/
def settleNativeStage (n : UInt64) (cfg esc tm tp au : AccountView) (tot : UInt64)
    (bump : UInt8) : SolanaM SettleCall := do
  SolanaM.require (n >= 7) Err.notEnoughAccountKeys
  let sink ← AccountView.nextCursor tp
  RewardModule.requireNonDup sink
  SolanaM.require (← pubkeyEq (AccountView.keyPtr sink) (cfg.dataPtr + RewOff.burnSinkTok)) RErr.sinkMismatch
  SolanaM.require (!(← pubkeyEq esc.keyPtr (AccountView.keyPtr sink))) PErr.aliasedAccounts
  let decimals ← loadU8 cfg.dataPtr RewOff.targetDecimals
  settleTransferStage tp esc tm sink au tot decimals cfg.keyPtr bump

private theorem settleNative_split (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (epId pot tot virt qp : UInt64) (bump : UInt8) :
    settleSinkProg n cfg ep esc tm tp au sink epId pot tot virt qp bump = (do
      let args ← settleNativeStage n cfg esc tm tp au tot bump
      let rc ← sysInvokeSignedC args.instruction args.infos args.count args.seeds args.seedCount
      SolanaM.require (rc == 0) rc
      settleTail2 cfg ep epId pot tot virt qp) := by
  unfold settleSinkProg settleNativeStage
  simp only [settleTransfer_split, settle_bind_assoc]


/-- The accounting suffix writes only stack, configuration data, and epoch data. -/
def WsettleAccounts (cfg ep : AccountView) (x : Ptr) : Prop :=
  x.toNat < STACK_MEM_HI.toNat ∨ Sp cfg.dataPtr 400 x ∨ Sp ep.dataPtr 112 x

private theorem settleWrites_frame (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z : SvmState) (pot qp tot rate : UInt64)
    (frame : FrW t z (WsettleAccounts cfg ep)) :
    FrW t (settleWrites cfg ep t z pot qp tot rate) (WsettleAccounts cfg ep) := by
  have dp := settleDpFacts cfg ep au esc tm tp sink G
  have dCfg := dp.dCfg
  have dEp := dp.dEp
  have dSet := dp.dSet
  have dQp := dp.dQp
  have dAct := dp.dAct
  have dRoll := dp.dRoll
  have dPend := dp.dPend
  have dTotQ := dp.dTotQ
  have dTotB := dp.dTotB
  have dRate := dp.dRate
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have f0 := frame.w8 (ep.dataPtr + EpochOff.settled) 1 (fun _ h => Or.inr h)
  have f1 : FrW t (z.writeU8 (ep.dataPtr + EpochOff.settled) 1) (WsettleAccounts cfg ep) :=
    f0.mono (by
      intro x h
      rcases h with h | h
      · exact h
      · exact Or.inr (Or.inr (by
          unfold Sp at h ⊢
          omega)))
  have f2 := (f1.w64 (ep.dataPtr + EpochOff.quotePaid)
    (qp) (by omega) (fun _ h => Or.inr h)).mono (by
      intro x h
      rcases h with h | h
      · exact h
      · exact Or.inr (Or.inr (by
          unfold Sp at h ⊢
          omega)))
  have f3 := (f2.w64 (cfg.dataPtr + RewOff.activeQuote)
    (0) (by omega) (fun _ h => Or.inr h)).mono (by
      intro x h
      rcases h with h | h
      · exact h
      · exact Or.inr (Or.inl (by
          unfold Sp at h ⊢
          omega)))
  have f4 := (f3.w64 (cfg.dataPtr + RewOff.rolloverQuote)
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + (pot - qp)) (by omega) (fun _ h => Or.inr h)).mono (by
      intro x h
      rcases h with h | h
      · exact h
      · exact Or.inr (Or.inl (by
          unfold Sp at h ⊢
          omega)))
  have f5 := (f4.w64 (cfg.dataPtr + RewOff.pendingClaims)
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims) + qp) (by omega) (fun _ h => Or.inr h)).mono (by
      intro x h
      rcases h with h | h
      · exact h
      · exact Or.inr (Or.inl (by
          unfold Sp at h ⊢
          omega)))
  have f6 := (f5.w64 (cfg.dataPtr + RewOff.totalQuoteSpent)
    (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)) qp)
    (by omega) (fun _ h => Or.inr h)).mono (by
      intro x h
      rcases h with h | h
      · exact h
      · exact Or.inr (Or.inl (by
          unfold Sp at h ⊢
          omega)))
  have f7 := (f6.w64 (cfg.dataPtr + RewOff.totalTargetBurned)
    (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)) tot)
    (by omega) (fun _ h => Or.inr h)).mono (by
      intro x h
      rcases h with h | h
      · exact h
      · exact Or.inr (Or.inl (by
          unfold Sp at h ⊢
          omega)))
  have f8 := (f7.w64 (cfg.dataPtr + RewOff.reserveRateE6)
    (rate) (by omega) (fun _ h => Or.inr h)).mono (by
      intro x h
      rcases h with h | h
      · exact h
      · exact Or.inr (Or.inl (by
          unfold Sp at h ⊢
          omega)))
  exact f8

private theorem settleTail2_precise (cfg ep esc tm tp au sink : AccountView)
    (epId pot tot virt qp : UInt64) (t : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (room : StackRoom t 8)
    (hPot : pot = t.readU64 (ep.dataPtr + EpochOff.quotePot))
    (hTot : tot = t.readU64 (ep.dataPtr + EpochOff.totalBids))
    (hVirt : virt = t.readU64 (ep.dataPtr + EpochOff.virtBids))
    (paid : qp.toNat = epochQuotePaidNat pot.toNat tot.toNat virt.toNat)
    (virt3 : virt.toNat + 3 < 2 ^ 64)
    (roll : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + (pot.toNat - qp.toNat) < 2 ^ 64)
    (pend : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64) :
    ∃ u, settleTail2 cfg ep epId pot tot virt qp t = .ok () u ∧
      SettlePost cfg ep esc tm sink t u ∧ FrW t u (WsettleAccounts cfg ep) := by
  have dp := settleDpFacts cfg ep au esc tm tp sink G
  have dCfg := dp.dCfg
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have lePaid : qp.toNat ≤ pot.toNat := by
    rw [paid]
    exact (epochQuotePaid_le_pot _ _ _).1
  have frame : FrW t t (fun x => x.toNat < STACK_MEM_HI.toNat) := fun _ _ => rfl
  have cfgOut : ∀ x, Sp cfg.dataPtr 400 x → ¬ x.toNat < STACK_MEM_HI.toNat := by
    intro x h
    unfold Sp at h
    omega
  have epOut : ∀ x, Sp ep.dataPtr 112 x → ¬ x.toNat < STACK_MEM_HI.toNat := by
    intro x h
    have dEp := dp.dEp
    unfold Sp at h
    omega
  have paid' : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
    rw [← hPot, ← hTot, ← hVirt]
    exact paid
  obtain ⟨u, run, rate, z, eq, _, fr, _⟩ := settleTail2_run cfg ep esc tm tp au sink
    epId pot tot virt qp t t _ ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ frame
    (fun _ h => Or.inl h) cfgOut room hPot hTot hVirt paid' lePaid virt3 roll pend
  obtain ⟨v, runV, post⟩ := settleTail2_succeeds cfg ep esc tm tp au sink
    epId pot tot virt qp t t _ ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ frame
    (fun _ h => Or.inl h) cfgOut epOut room hPot hTot hVirt paid' lePaid virt3 roll pend
  have same := run.symm.trans runV
  cases same
  refine ⟨u, run, post, ?_⟩
  rw [eq]
  exact settleWrites_frame cfg ep esc tm tp au sink ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ t z pot qp tot rate
    (fr.mono (fun _ h => Or.inl (h.elim id id)))


/-- The four serialized words moved by native settlement. -/
def settleNativeWords (esc sink : AccountView) : List Ptr :=
  [esc.dataPtr + 64, sink.dataPtr + 64, esc + 72, sink + 72]

/-- The pre-CPI footprint: stack plus the four native balance words. -/
def WsettleNativeCpi (esc sink : AccountView) (x : Ptr) : Prop :=
  x.toNat < STACK_MEM_HI.toNat ∨ ∃ p ∈ settleNativeWords esc sink, Sp p 8 x

/-- Native guard, marshalling, and runtime inputs, with no successful invocation assumed. -/
structure NativeSyscallStage (s z : SvmState) (n : UInt64)
    (cfg ep esc tm tp au sink : AccountView) (amount : UInt64) (bump : UInt8) where
  args : SettleCall
  staged : SvmState
  inv : CpiInvocation
  src : CpiAccountInfo
  mint : CpiAccountInfo
  dst : CpiAccountInfo
  auth : CpiAccountInfo
  marshalling : settleNativeStage n cfg esc tm tp au amount bump z = .ok args staged
  frame : FrW s staged (fun x => x.toNat < STACK_MEM_HI.toNat)
  handler : staged.cpiHandler = s.cpiHandler
  room : StackRoom staged 8
  source : src.dataPtr = esc.dataPtr
  destination : dst.dataPtr = sink.dataPtr
  sourceLamports : src.lamportsPtr = esc + 72
  destLamports : dst.lamportsPtr = sink + 72
  input : SinkCpiInput staged.mem inv src mint dst auth amount
  nativeRead : memReadU32 staged.mem (src.dataPtr + 109) = s.readU32 (esc.dataPtr + 109)
  runtime : SettlementCpiRuntimeInput staged args.instruction args.infos args.count
    args.seeds args.seedCount inv (settlementNativeSinkMem staged.mem src dst amount)
  words : NativeSinkWordGeometry src dst
  covered : ∀ p ∈ [src.dataPtr + 64, dst.dataPtr + 64, src.lamportsPtr, dst.lamportsPtr],
    ∀ x, inSpanNat p 8 x →
      ((inv.infos.filterMap (cpiWriteWindowOf staged.mem
        (settlementNativeSinkMem staged.mem src dst amount) inv · (cpiModeOf staged inv))).any
          (·.contains x)) = true
  geometry : ∀ p ∈ settleNativeWords esc sink, p.toNat + 8 ≤ 2 ^ 64 ∧
    ∀ x, Sp p 8 x → ¬ WsettleAccounts cfg ep x
  accounting : ∀ x, Sp cfg.dataPtr 400 x ∨ Sp ep.dataPtr 112 x → ¬ WsettleNativeCpi esc sink x

private theorem settlementNativeSink_syscall_post {s z : SvmState} {n : UInt64}
    {cfg ep esc tm tp au sink : AccountView} {amount : UInt64} {bump : UInt8}
    (handler : s.cpiHandler = defaultCpiHandler)
    (native : s.readU32 (esc.dataPtr + 109) ≠ 0)
    (raw : NativeSyscallStage s z n cfg ep esc tm tp au sink amount bump) :
    let w := settlementCpiPost raw.staged raw.inv
      (settlementNativeSinkMem raw.staged.mem raw.src raw.dst amount)
    sysInvokeSignedC raw.args.instruction raw.args.infos raw.args.count
        raw.args.seeds raw.args.seedCount raw.staged = .ok 0 w ∧
      w.readU64 (esc.dataPtr + 64) = s.readU64 (esc.dataPtr + 64) - amount ∧
      w.readU64 (sink.dataPtr + 64) = s.readU64 (sink.dataPtr + 64) + amount ∧
      w.readU64 (esc + 72) = s.readU64 (esc + 72) - amount ∧
      w.readU64 (sink + 72) = s.readU64 (sink + 72) + amount ∧
      FrW s w (WsettleNativeCpi esc sink) := by
  have exactBalances := nativeSink_syscall_exact_balances (raw.handler.trans handler)
    raw.input (fun h => native (raw.nativeRead.symm.trans h)) raw.runtime raw.words raw.covered
  have preserved : ∀ p ∈ settleNativeWords esc sink, raw.staged.readU64 p = s.readU64 p := by
    intro p member
    obtain ⟨fit, outside⟩ := raw.geometry p member
    exact raw.frame.rd64 p fit (fun x h inside => outside x h (Or.inl inside))
  simp only [raw.source, raw.destination, raw.sourceLamports, raw.destLamports,
    memReadU64_eq_readU64] at exactBalances
  rw [preserved _ (by simp [settleNativeWords]), preserved _ (by simp [settleNativeWords]),
    preserved _ (by simp [settleNativeWords]), preserved _ (by simp [settleNativeWords])] at exactBalances
  refine ⟨exactBalances.1, exactBalances.2.1, exactBalances.2.2.1,
    exactBalances.2.2.2.1, exactBalances.2.2.2.2, ?_⟩
  intro x outside
  have noWord : ∀ p ∈ settleNativeWords esc sink, ¬ inSpan p 8 x := by
    intro p member h
    exact outside (Or.inr ⟨p, member, h⟩)
  have same : settlementNativeSinkMem raw.staged.mem raw.src raw.dst amount x = raw.staged.mem x := by
    unfold settlementNativeSinkMem sinkTokenMem
    rw [memWriteU64_outside _ _ _ _ raw.words.sinkLamports (by
      rw [raw.destLamports]
      exact noWord _ (by simp [settleNativeWords]))]
    rw [memWriteU64_outside _ _ _ _ raw.words.sourceLamports (by
      rw [raw.sourceLamports]
      exact noWord _ (by simp [settleNativeWords]))]
    rw [memWriteU64_outside _ _ _ _ raw.words.sinkAmount (by
      rw [raw.destination]
      exact noWord _ (by simp [settleNativeWords]))]
    exact memWriteU64_outside _ _ _ _ raw.words.sourceAmount (by
      rw [raw.source]
      exact noWord _ (by simp [settleNativeWords]))
  change (if _ then _ else _) = s.mem x
  split
  · exact same.trans (raw.frame x (fun h => outside (Or.inl h)))
  · exact raw.frame x (fun h => outside (Or.inl h))


private theorem settleNative_finish (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (s z : SvmState) (G : GeoS cfg ep au esc tm tp sink) (core : SettleCore s cfg ep esc tm tp)
    (handler : s.cpiHandler = defaultCpiHandler) (native : s.readU32 (esc.dataPtr + 109) ≠ 0)
    (qp : UInt64)
    (paid : qp.toNat = epochQuotePaidNat (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (raw : NativeSyscallStage s z n cfg ep esc tm tp au sink
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU8 (cfg.dataPtr + RewOff.pdaBump))) :
    ∃ post, settleSinkProg n cfg ep esc tm tp au sink
      (s.readU64 (ep.dataPtr + EpochOff.epochId))
      (s.readU64 (ep.dataPtr + EpochOff.quotePot))
      (s.readU64 (ep.dataPtr + EpochOff.totalBids))
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)) qp
      (s.readU8 (cfg.dataPtr + RewOff.pdaBump)) z = .ok () post ∧
      SettlePostNative cfg ep esc tm sink s post := by
  let w := settlementCpiPost raw.staged raw.inv
    (settlementNativeSinkMem raw.staged.mem raw.src raw.dst
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)))
  obtain ⟨invoke, debit, credit, lamDebit, lamCredit, frame⟩ :=
    settlementNativeSink_syscall_post handler native raw
  have dp := settleDpFacts cfg ep au esc tm tp sink G
  have dCfg := dp.dCfg
  have dEp := dp.dEp
  have dPot := dp.dPot
  have cdPot : EpochOff.quotePot.toNat = 48 := rfl
  have dVirt := dp.dVirt
  have cdVirt : EpochOff.virtBids.toNat = 56 := rfl
  have dTot := dp.dTot
  have cdTot : EpochOff.totalBids.toNat = 64 := rfl
  have dCQ := dp.dCQ
  have cdCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have dCB := dp.dCB
  have cdCB : EpochOff.claimedBids.toNat = 104 := rfl
  have dRate := dp.dRate
  have cdRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have dRoll := dp.dRoll
  have cdRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have dPend := dp.dPend
  have cdPend : RewOff.pendingClaims.toNat = 376 := rfl
  have dTotQ := dp.dTotQ
  have cdTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have dTotB := dp.dTotB
  have cdTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have G' := G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G'
  have readAccount : ∀ p : Ptr, p.toNat + 8 ≤ 2 ^ 64 →
      (∀ x, Sp p 8 x → Sp cfg.dataPtr 400 x ∨ Sp ep.dataPtr 112 x) →
      w.readU64 p = s.readU64 p := by
    intro p fit span
    exact frame.rd64 p fit (fun x h => raw.accounting x (span x h))
  have rPot : w.readU64 (ep.dataPtr + EpochOff.quotePot) =
      s.readU64 (ep.dataPtr + EpochOff.quotePot) := readAccount _ (by omega) (by
    intro x h
    apply Or.inr
    unfold Sp at h ⊢
    omega)
  have rVirt : w.readU64 (ep.dataPtr + EpochOff.virtBids) =
      s.readU64 (ep.dataPtr + EpochOff.virtBids) := readAccount _ (by omega) (by
    intro x h
    apply Or.inr
    unfold Sp at h ⊢
    omega)
  have rTot : w.readU64 (ep.dataPtr + EpochOff.totalBids) =
      s.readU64 (ep.dataPtr + EpochOff.totalBids) := readAccount _ (by omega) (by
    intro x h
    apply Or.inr
    unfold Sp at h ⊢
    omega)
  have rCQ : w.readU64 (ep.dataPtr + EpochOff.claimedQuote) =
      s.readU64 (ep.dataPtr + EpochOff.claimedQuote) := readAccount _ (by omega) (by
    intro x h
    apply Or.inr
    unfold Sp at h ⊢
    omega)
  have rCB : w.readU64 (ep.dataPtr + EpochOff.claimedBids) =
      s.readU64 (ep.dataPtr + EpochOff.claimedBids) := readAccount _ (by omega) (by
    intro x h
    apply Or.inr
    unfold Sp at h ⊢
    omega)
  have rRate : w.readU64 (cfg.dataPtr + RewOff.reserveRateE6) =
      s.readU64 (cfg.dataPtr + RewOff.reserveRateE6) := readAccount _ (by omega) (by
    intro x h
    apply Or.inl
    unfold Sp at h ⊢
    omega)
  have rRoll : w.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
      s.readU64 (cfg.dataPtr + RewOff.rolloverQuote) := readAccount _ (by omega) (by
    intro x h
    apply Or.inl
    unfold Sp at h ⊢
    omega)
  have rPend : w.readU64 (cfg.dataPtr + RewOff.pendingClaims) =
      s.readU64 (cfg.dataPtr + RewOff.pendingClaims) := readAccount _ (by omega) (by
    intro x h
    apply Or.inl
    unfold Sp at h ⊢
    omega)
  have rSpent : w.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent) =
      s.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent) := readAccount _ (by omega) (by
    intro x h
    apply Or.inl
    unfold Sp at h ⊢
    omega)
  have rBurned : w.readU64 (cfg.dataPtr + RewOff.totalTargetBurned) =
      s.readU64 (cfg.dataPtr + RewOff.totalTargetBurned) := readAccount _ (by omega) (by
    intro x h
    apply Or.inl
    unfold Sp at h ⊢
    omega)
  obtain ⟨u, run, result, suffixFrame⟩ := settleTail2_precise cfg ep esc tm tp au sink
    (s.readU64 (ep.dataPtr + EpochOff.epochId))
    (s.readU64 (ep.dataPtr + EpochOff.quotePot))
    (s.readU64 (ep.dataPtr + EpochOff.totalBids))
    (s.readU64 (ep.dataPtr + EpochOff.virtBids)) qp w G raw.room
    rPot.symm rTot.symm rVirt.symm paid core.virt3
    (by rw [rRoll, paid]
        exact core.rollFit)
    (by rw [rPend, paid]
        exact core.pendFit)
  have balancesKept : ∀ p ∈ settleNativeWords esc sink, u.readU64 p = w.readU64 p := by
    intro p member
    obtain ⟨fit, outside⟩ := raw.geometry p member
    exact suffixFrame.rd64 p fit outside
  have nativeFrame : ∀ x, ¬ WsettleNative cfg ep esc tm sink x → u.mem x = s.mem x := by
    have dEsc := dp.dEsc
    have dSink := dp.dSink
    have dEscB := dp.dEscB
    have dSinkB := dp.dSinkB
    have c64 : (64 : UInt64).toNat = 64 := rfl
    intro x outside
    have noSettle : ¬ Wsettle cfg ep esc tm sink x := fun h => outside (Or.inl h)
    have noAccounts : ¬ WsettleAccounts cfg ep x := by
      intro h
      rcases h with h | h | h
      · exact noSettle (Or.inl h)
      · exact noSettle (Or.inr (Or.inl h))
      · exact noSettle (Or.inr (Or.inr (Or.inl h)))
    have noCpi : ¬ WsettleNativeCpi esc sink x := by
      intro h
      rcases h with h | ⟨p, member, inside⟩
      · exact noSettle (Or.inl h)
      · simp only [settleNativeWords, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl
        · apply noSettle
          exact Or.inr (Or.inr (Or.inr (Or.inl (by
            unfold Sp at inside ⊢
            omega))))
        · apply noSettle
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
            unfold Sp at inside ⊢
            omega)))))
        · exact outside (Or.inr (Or.inl inside))
        · exact outside (Or.inr (Or.inr inside))
    exact (suffixFrame x noAccounts).trans (frame x noCpi)
  simp only [SettlePost, rPot, rVirt, rTot, rCQ, rCB, rRate, rRoll, rPend, rSpent, rBurned] at result
  rcases result with ⟨settled, quote, active, roll, pend, spent, burned, rate, cq, cb, _⟩
  refine ⟨u, ?_, settled, quote, active, roll, pend, spent, burned, rate, cq, cb,
    ?_, ?_, ?_, ?_, nativeFrame⟩
  · rw [settleNative_split]
    simp only [Bind.bind, SolanaM.bind, raw.marshalling, invoke]
    exact run
  · exact (balancesKept _ (by simp [settleNativeWords])).trans debit
  · exact (balancesKept _ (by simp [settleNativeWords])).trans credit
  · exact (balancesKept _ (by simp [settleNativeWords])).trans lamDebit
  · exact (balancesKept _ (by simp [settleNativeWords])).trans lamCredit


/-- Constructive opcode-3 native wSOL sink, including exact token and lamport balances. -/
theorem settleEpoch_dispatch_wsol_sink {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly ACC_MEM_LO s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s)
    (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (core : SettleCore s cfg ep esc tm tp)
    (len : decide (ix.len ≥ 1) = true) (op : s.readU8 ix.ptr = 3)
    (positive : 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (mode : s.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0)
    (native : s.readU32 (esc.dataPtr + 109) ≠ 0)
    (handler : s.cpiHandler = defaultCpiHandler)
    (staging : ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = s.mem x) → TailMeta s z →
      Nonempty (NativeSyscallStage s z n cfg ep esc tm tp au sink
        (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU8 (cfg.dataPtr + RewOff.pdaBump)))) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO s = .ok () post ∧
      SettlePostNative cfg ep esc tm sink s post := by
  have handle : ∃ post, RewardModule.handleSettleEpoch ACC_MEM_LO s = .ok () post ∧
      SettlePostNative cfg ep esc tm sink s post := by
    obtain ⟨hn, n0, n1, n2, n3, n4, n5, w0, w1, o0, l0, m0, o1, l1, m1, k1⟩ := guards
    unfold RewardModule.handleSettleEpoch
    iterate 19 svm_fwd_step using [fwd_of_eq parse, fwd_of_eq c1, fwd_of_eq c2,
      fwd_of_eq c3, fwd_of_eq c4, fwd_of_eq c5]
    refine settleTail_native n cfg ep esc tm tp au sink s geo core positive mode
      (SettlePostNative cfg ep esc tm sink s) ?_
    intro z frame metadata room qp paid
    obtain ⟨raw⟩ := staging z room (fun x above => frame x (by omega)) metadata
    exact settleNative_finish n cfg ep esc tm tp au sink s z geo core handler native qp paid raw
  unfold RewardModule.dispatch
  refine seq_ld parse ?_
  refine seq_req len ?_
  refine seq_ld rfl ?_
  simp only [UInt64.add_zero, op]
  exact handle

end Percolator.Verify.TypedRewardAccountDbClosureFinal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardAccountDbClosureFinal."
