import Percolator.Verify.TypedCorePoolNavComplete
import Percolator.Verify.TypedInsCpiNonVacuity
import Percolator.Verify.TypedGovernanceSpecs
import LeanSVM.Verify.CalleeLink

/-!
Committed Core, InsuranceModule and unrelated transactions projected to pool NAV.
Only initialization supplies positive shares and zero resolved fronting. Account identity,
serialization/readback, authentic CPI execution and retained-share withdrawal boundaries
are explicit below. No edge assumes a NAV inequality, a compiled pool edge or `Good`.
The buffer counters are unbounded ghost accounting, not serialized modular counters.
-/
namespace Percolator.Verify.TypedCorePoolHistoryProjection

open LeanSVM LeanSVM.Verify LeanSVM.Input Percolator InsuranceModule
open TypedChainComposition TypedInsuranceSpecs TypedModuleMathAndIns
open TypedBufferNavAndBounty TypedBufferExitLiveness TypedCoreLiveOpsDischarge
open TypedCorePoolNavComplete

/-- Fixed market incarnation and its two distinct, nonzero module authorities. -/
structure Tracking (w : TypedWorld) where
  key : Pubkey
  marketId : UInt64
  insPool : Pubkey
  bufPool : Pubkey
  moduleId : Pubkey
  cap : Nat
  insNonzero : insPool ≠ Pubkey.zero
  bufNonzero : bufPool ≠ Pubkey.zero
  distinct : insPool ≠ bufPool

/-- Serialized pool identity, including kind and market incarnation. Positivity is separate. -/
def PoolBound {w : TypedWorld} (t : Tracking w) (c : Chain) (pool : Pubkey)
    (kind : UInt8) (market : ChainAcct) (shares : Nat) : Prop :=
  ∃ p, c.accts pool = some p ∧ p.owner = t.moduleId ∧
    InsPoolOff.size.toNat ≤ p.data.size ∧ byteArrayReadU32 p.data 0 = MAGIC_INS_POOL ∧
    byteArrayRead p.data InsPoolOff.poolKind.toNat = kind ∧
    byteArrayReadPubkey p.data InsPoolOff.market.toNat = t.key ∧
    byteArrayReadU64 p.data InsPoolOff.marketId.toNat = byteArrayReadU64 market.data MktOff.marketId.toNat ∧
    (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat = shares

/-- Account readback only. This deliberately contains neither positive shares nor zero fronting. -/
structure Bound {w : TypedWorld} (t : Tracking w) (c : Chain) (a : PoolNavState) : Prop where
  market : c.accts t.key = some a.market
  live : isLiveMktAcct w.progId a.market
  marketId : byteArrayReadU64 a.market.data MktOff.marketId.toNat = t.marketId
  insuranceAuthority : acctMktInsuranceAuth a.market = t.insPool
  bufferAuthority : acctMktBufferAuth a.market = t.bufPool
  cap : (acctMktMaxFrontBps a.market).toNat = t.cap
  insurancePool : PoolBound t c t.insPool 0 a.market a.insuranceShares
  bufferPool : PoolBound t c t.bufPool 1 a.market a.buffer.totalShares
  cash : a.buffer.cash = (acctMktBuffer a.market).toNat

/-- A committed chain snapshot with its bound pool reads and ghost buffer accounting. -/
structure Snapshot {w : TypedWorld} (t : Tracking w) where
  chain : Chain
  nav : PoolNavState
  bound : Bound t chain nav

/-- All snapshots of a tracking instance read the same market incarnation. -/
theorem snapshot_marketId {w : TypedWorld} {t : Tracking w} (a b : Snapshot t) :
    byteArrayReadU64 a.nav.market.data MktOff.marketId.toNat =
      byteArrayReadU64 b.nav.market.data MktOff.marketId.toNat :=
  a.bound.marketId.trans b.bound.marketId.symm

/-- Authentic Core CPI execution with the default SPL/System semantics in the fallback.
The separate operation contracts below expose the exact layout and cash-readback obligations
used by the existing compiled module theorems. They are not NAV assumptions. -/
def AuthenticCpi (w : TypedWorld) (h : VerifyCpiHandler) : Prop :=
  h = calleeLinkedProgramCpiHandler w.progId Core.dispatch defaultCpiHandler

/-- Resolve metas and exclude overlap with the market from every other writable info's
data and header-writeback spans (`ownerPtr`, `lamportsPtr`, `infoPtr + 16`).
The market itself is writable, so its own resolved info is explicitly exempted. -/
def WellFormedCoreCpiInv (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  cpiMetasResolveOk mem inv = true ∧
    ∀ mi, cpiMetaInfo mem inv 1 = some mi →
      ∀ info ∈ inv.infos, info.isWritable = true → info ≠ mi →
        spansDisjoint info.dataPtr info.dataLen mi.dataPtr mi.dataLen ∧
        spansDisjoint info.ownerPtr 32 mi.dataPtr mi.dataLen ∧
        spansDisjoint info.lamportsPtr 8 mi.dataPtr mi.dataLen ∧
        spansDisjoint (info.infoPtr + 16) 8 mi.dataPtr mi.dataLen

/-- Reject invocations outside a syntactic domain before consulting the original handler. -/
noncomputable def restrictCpiHandler (P : (UInt64 → UInt8) → CpiInvocation → Prop)
    (h : VerifyCpiHandler) : VerifyCpiHandler :=
  fun mem inv => @ite _ (P mem inv) (Classical.propDecidable _) (h mem inv) (1, mem)

theorem restrictCpiHandler_agrees {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {h : VerifyCpiHandler} {mem : UInt64 → UInt8} {inv : CpiInvocation} (ok : P mem inv) :
    restrictCpiHandler P h mem inv = h mem inv := by
  simp only [restrictCpiHandler, ite_eq_left ok]

/-- An execution derivation exposing every CPI invocation and its actual input memory.
CPI-free fragments and monadic composition hide no calls to the handler. -/
inductive CpiRunWithin (P : (UInt64 → UInt8) → CpiInvocation → Prop) :
    {α : Type} → SolanaM α → SvmState → α → SvmState → Prop
  | free {α : Type} {action : SolanaM α} {s post : SvmState} {value : α}
      (free : CpiHandlerFree action) (run : action s = .ok value post)
      (handler : post.cpiHandler = s.cpiHandler) : CpiRunWithin P action s value post
  | invoke {ix infos n seeds ns rc : UInt64} {s post : SvmState}
      (wellFormed : P s.mem (decodeCpiInvocation s.mem ix infos n seeds ns
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))
      (run : sysInvokeSignedC ix infos n seeds ns s = .ok rc post)
      (handler : post.cpiHandler = s.cpiHandler) :
      CpiRunWithin P (sysInvokeSignedC ix infos n seeds ns) s rc post
  | bind {α β : Type} {action : SolanaM α} {next : α → SolanaM β}
      {s mid post : SvmState} {a : α} {b : β}
      (before : CpiRunWithin P action s a mid) (after : CpiRunWithin P (next a) mid b post) :
      CpiRunWithin P (action >>= next) s b post

/-- The unit-valued execution boundary requires well-formedness at the actual CPI calls. -/
abbrev CpiCallsWithin (P : (UInt64 → UInt8) → CpiInvocation → Prop)
    (action : SolanaM Unit) (s post : SvmState) : Prop := CpiRunWithin P action s () post

private theorem invoke_swap {ix infos n seeds ns : UInt64} {s : SvmState} {h : VerifyCpiHandler}
    (agree : h s.mem (decodeCpiInvocation s.mem ix infos n seeds ns
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) =
      s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n seeds ns
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges)) :
    sysInvokeSignedC ix infos n seeds ns {s with cpiHandler := h} =
      TypedGovernanceSpecs.swapStep h (sysInvokeSignedC ix infos n seeds ns s) := by
  unfold sysInvokeSignedC cpiModeOf
  dsimp only at agree ⊢
  generalize decodeCpiInvocation s.mem ix infos n seeds ns
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges = inv at agree ⊢
  simp only [agree]
  clear agree
  by_cases c0 : (ix == 0 || (n != 0 && infos == 0) || n > 255) = true
  · rw [ite_eq_left c0, ite_eq_left c0]
    rfl
  · rw [ite_eq_right c0, ite_eq_right c0]
    by_cases c1 : (!cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid inv) = true
    · rw [ite_eq_left c1, ite_eq_left c1]
      rfl
    · rw [ite_eq_right c1, ite_eq_right c1]
      by_cases c2 : (s.cpiBaselineMem.isSome &&
        !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId s.cpiBaselineSlots) = true
      · rw [ite_eq_left c2, ite_eq_left c2]
        rfl
      · rw [ite_eq_right c2, ite_eq_right c2]
        by_cases c3 : ((s.cpiHandler s.mem inv).1 != 0) = true
        · rw [ite_eq_left c3, ite_eq_left c3]
          rfl
        · rw [ite_eq_right c3, ite_eq_right c3]
          by_cases c4 : (cpiModeOf s inv == .committed &&
            !cpiCommittedWritebackOk s.mem (s.cpiHandler s.mem inv).2 inv) = true
          · dsimp only [cpiModeOf] at c4
            rw [ite_eq_left c4, ite_eq_left c4]
            rfl
          · dsimp only [cpiModeOf] at c4
            rw [ite_eq_right c4, ite_eq_right c4]
            by_cases c5 : (!cpiDataLensValid s.mem (s.cpiHandler s.mem inv).2 inv inv.infos) = true
            · rw [ite_eq_left c5, ite_eq_left c5]
              rfl
            · rw [ite_eq_right c5, ite_eq_right c5]
              by_cases c6 :
                  (s.txDataAllocated + cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv inv.infos <
                    s.txDataAllocated ||
                  s.txDataAllocated + cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv inv.infos >
                    MAX_TX_DATA_ALLOC) = true
              · rw [ite_eq_left c6, ite_eq_left c6]
                rfl
              · rw [ite_eq_right c6, ite_eq_right c6]
                rfl

/-- Invocation-local agreement preserves a whole execution derivation. -/
theorem CpiRunWithin.replay {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {α : Type} {action : SolanaM α} {s post : SvmState} {value : α}
    (calls : CpiRunWithin P action s value post) :
    post.cpiHandler = s.cpiHandler ∧
      ∀ h : VerifyCpiHandler, (∀ mem inv, P mem inv → h mem inv = s.cpiHandler mem inv) →
        action {s with cpiHandler := h} = .ok value {post with cpiHandler := h} := by
  induction calls with
  | free free run handler => exact ⟨handler, fun h _ => free h _ _ _ run⟩
  | invoke wellFormed run handler =>
    refine ⟨handler, fun h agree => ?_⟩
    rw [invoke_swap (agree _ _ wellFormed), run]
    rfl
  | bind before after ihBefore ihAfter =>
    refine ⟨ihAfter.1.trans ihBefore.1, fun h agree => ?_⟩
    apply (bind_ok_iff _ _ _ _ _).mpr
    refine ⟨_, _, ihBefore.2 h agree, ihAfter.2 h ?_⟩
    intro mem inv ok
    rw [ihBefore.1]
    exact agree mem inv ok

noncomputable def restrictCpiState (P : (UInt64 → UInt8) → CpiInvocation → Prop)
    (s : SvmState) : SvmState :=
  {s with cpiHandler := restrictCpiHandler P s.cpiHandler}

theorem CpiRunWithin.restrict {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {action : SolanaM Unit} {s post : SvmState}
    (calls : CpiCallsWithin P action s post) :
    action (restrictCpiState P s) =
      .ok () {post with cpiHandler := (restrictCpiState P s).cpiHandler} :=
  calls.replay.2 _ fun _ _ ok => restrictCpiHandler_agrees ok

/-- Pointwise buffer deposit contract, matching the insurance and withdrawal predicates. -/
def CoreBufDepositAt (pid : Pubkey) (h : VerifyCpiHandler) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) : Prop :=
  ∀ prop mi, h mem inv = (0, prop) → isProgInv pid mem inv → inv.dataLen = 9 →
    mem inv.dataPtr = IxOp.depositBuffer → cpiMetaInfo mem inv 1 = some mi →
    MktOff.size.toNat ≤ mi.dataLen.toNat →
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let cash := memReadU64 mem (mi.dataPtr + MktOff.buffer)
    cash.toNat + amt.toNat < 2 ^ 64 ∧
      memReadU64 prop (mi.dataPtr + MktOff.buffer) = cash + amt ∧
      memReadU64 prop (mi.dataPtr + MktOff.insFronted) = memReadU64 mem (mi.dataPtr + MktOff.insFronted) ∧
      prop (mi.dataPtr + MktOff.status) = mem (mi.dataPtr + MktOff.status)

open TypedInsCpiNonVacuity

theorem restrict_insDeposit {pid : Pubkey} {h : VerifyCpiHandler} :
    CoreInsDepositCpiContract pid (restrictCpiHandler (CoreInsDepositAt pid h) h) := by
  apply (coreInsDepositCpiContract_iff_at _ _).mpr
  intro mem inv prop mi call
  classical
  by_cases ok : CoreInsDepositAt pid h mem inv
  · rw [restrictCpiHandler_agrees ok] at call
    exact ok prop mi call
  · simp only [restrictCpiHandler, ite_eq_right ok, Prod.mk.injEq] at call
    exact absurd call.1 (by decide)

theorem restrict_withdraw {pid : Pubkey} {h : VerifyCpiHandler} {op : UInt8} {off : UInt64} :
    CoreWithdrawCpiContract pid (restrictCpiHandler (CoreWithdrawAt pid h op off) h) op off := by
  apply (coreWithdrawCpiContract_iff_at _ _ _ _).mpr
  intro mem inv prop mi call
  classical
  by_cases ok : CoreWithdrawAt pid h op off mem inv
  · rw [restrictCpiHandler_agrees ok] at call
    exact ok prop mi call
  · simp only [restrictCpiHandler, ite_eq_right ok, Prod.mk.injEq] at call
    exact absurd call.1 (by decide)

theorem restrict_bufDeposit {pid : Pubkey} {h : VerifyCpiHandler} :
    CoreBufDepositCpiContract pid (restrictCpiHandler (CoreBufDepositAt pid h) h) := by
  intro mem prop inv mi call
  classical
  by_cases ok : CoreBufDepositAt pid h mem inv
  · rw [restrictCpiHandler_agrees ok] at call
    exact ok prop mi call
  · simp only [restrictCpiHandler, ite_eq_right ok, Prod.mk.injEq] at call
    exact absurd call.1 (by decide)

private theorem f13_disjoint_indices :
    ∀ k : Fin 8, k.val ≠ 2 →
      spansDisjoint f13Inv.infos[k.val].dataPtr f13Inv.infos[k.val].dataLen
        f13MktInfo.dataPtr f13MktInfo.dataLen ∧
      spansDisjoint f13Inv.infos[k.val].ownerPtr 32 f13MktInfo.dataPtr f13MktInfo.dataLen ∧
      spansDisjoint f13Inv.infos[k.val].lamportsPtr 8 f13MktInfo.dataPtr f13MktInfo.dataLen ∧
      spansDisjoint (f13Inv.infos[k.val].infoPtr + 16) 8 f13MktInfo.dataPtr f13MktInfo.dataLen := by
  unfold spansDisjoint
  decide

private theorem f13_writable_disjoint :
    ∀ info ∈ f13Inv.infos, info.isWritable = true → info ≠ f13MktInfo →
      spansDisjoint info.dataPtr info.dataLen f13MktInfo.dataPtr f13MktInfo.dataLen ∧
      spansDisjoint info.ownerPtr 32 f13MktInfo.dataPtr f13MktInfo.dataLen ∧
      spansDisjoint info.lamportsPtr 8 f13MktInfo.dataPtr f13MktInfo.dataLen ∧
      spansDisjoint (info.infoPtr + 16) 8 f13MktInfo.dataPtr f13MktInfo.dataLen := by
  intro info member _ different
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem member
  have bound : i < 8 := hi
  have other : i ≠ 2 := by
    intro same
    subst i
    exact different eq.symm
  rw [← eq]
  exact f13_disjoint_indices ⟨i, bound⟩ other

/-- A successful authentic Core deposit lies in the disjoint domain, so restriction
preserves the genuine callee execution rather than rejecting every invocation. -/
theorem authenticCpi_f13_wellFormed_compatible :
    WellFormedCoreCpiInv depMem f13Inv ∧
    CoreInsDepositAt pkPerc
      (calleeLinkedProgramCpiHandler pkPerc Core.dispatch defaultCpiHandler) depMem f13Inv ∧
    restrictCpiHandler
      (CoreInsDepositAt pkPerc (calleeLinkedProgramCpiHandler pkPerc Core.dispatch defaultCpiHandler))
      (calleeLinkedProgramCpiHandler pkPerc Core.dispatch defaultCpiHandler) depMem f13Inv =
      calleeLinkedProgramCpiHandler pkPerc Core.dispatch defaultCpiHandler depMem f13Inv := by
  have wf : WellFormedCoreCpiInv depMem f13Inv := by
    refine ⟨f13_privileges_valid, ?_⟩
    intro mi resolved
    rw [f13_meta1_resolves_market] at resolved
    cases Option.some.inj resolved
    exact f13_writable_disjoint
  exact ⟨wf, f13_faithful_core_satisfies_deposit_at,
    restrictCpiHandler_agrees f13_faithful_core_satisfies_deposit_at⟩

private theorem parsed_restrict {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {a : InsLiquidityAccounts} {input : Ptr} {s : SvmState}
    (parse : a.Parsed input s) : a.Parsed input (restrictCpiState P s) := by
  have parser : CpiHandlerFree (parseIxOnly input) := by cpi_free
  have cursor (p : AccountView) : CpiHandlerFree (AccountView.nextCursor p) := by cpi_free
  obtain ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := parse
  exact ⟨parser _ _ _ _ hp, hn, hl, cursor _ _ _ _ _ h1, cursor _ _ _ _ _ h2,
    cursor _ _ _ _ _ h3, cursor _ _ _ _ _ h4, cursor _ _ _ _ _ h5,
    cursor _ _ _ _ _ h6, cursor _ _ _ _ _ h7, cursor _ _ _ _ _ h8, cursor _ _ _ _ _ h9⟩

private theorem kind_restrict {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {input : Ptr} {s : SvmState} {kind : UInt8}
    (run : peekPoolKind input s = .ok kind s) :
    peekPoolKind input (restrictCpiState P s) = .ok kind (restrictCpiState P s) := by
  have free : CpiHandlerFree (peekPoolKind input) := by cpi_free
  exact free _ _ _ _ run

private theorem layout_restrict {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {s : SvmState} {pool receipt dex mkt core : AccountView}
    {poolViews receiptViews : List AccountView}
    (layout : LiquidityLayout s pool receipt dex mkt core poolViews receiptViews) :
    LiquidityLayout (restrictCpiState P s) pool receipt dex mkt core poolViews receiptViews := by
  cases layout
  constructor
  all_goals assumption

private theorem withdrawLayout_restrict {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {s : SvmState}
    {pool receipt owner dex mkt token mint vault tokenProgram core : AccountView}
    (layout : InsWithdrawLayoutOk s pool receipt owner dex mkt token mint vault tokenProgram core) :
    InsWithdrawLayoutOk (restrictCpiState P s) pool receipt owner dex mkt token mint vault tokenProgram core :=
  ⟨layout_restrict layout.toLiquidityLayout, layout.poolNotCoreOwned⟩

/-- Raw kind-zero compiled handler and dispatch evidence, indexed by the same VM endpoints.
Only the actual executed CPI invocation(s) carry the pointwise Core contract (no universal
quantifier over malformed invocations, so this is directly compatible with `AuthenticCpi`). -/
inductive InsuranceExecution (percProgId poolKey trackedKey : Pubkey) (maxFrontBps : Nat) :
    SvmState → SvmState → (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts}
      (inputEq : input = ACC_MEM_LO)
      (dispatch : InsuranceModule.dispatch input s = .ok () s')
      (room : 672 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleDeposit input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (marketKey : accKey s a.market = trackedKey)
      (layout : InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = [])
      (invContract : CpiCallsWithin (CoreInsDepositAt percProgId s.cpiHandler) (handleDeposit input) s s') :
      InsuranceExecution percProgId poolKey trackedKey maxFrontBps s s'
        (moduleInsState s a.market a.pool) (moduleInsState s' a.market a.pool)
  | modWithdraw {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts}
      (inputEq : input = ACC_MEM_LO)
      (dispatch : InsuranceModule.dispatch input s = .ok () s')
      (room : 888 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleWithdraw input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (marketKey : accKey s a.market = trackedKey)
      (own : accOwner s a.market = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (a.market.dataPtr + MktOff.marketId) = s.readU64 (a.pool.dataPtr + InsPoolOff.marketId))
      (burn : (s.readU64 (a.ix.ptr + 1)).toNat < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = [])
      (invContract : CpiCallsWithin
        (CoreWithdrawAt percProgId s.cpiHandler IxOp.withdrawInsurance MktOff.insurance)
        (handleWithdraw input) s s') :
      InsuranceExecution percProgId poolKey trackedKey maxFrontBps s s'
        (moduleInsState s a.market a.pool) (moduleInsState s' a.market a.pool)

/-- Raw kind-one compiled handler and dispatch evidence, indexed by the same VM endpoints. -/
inductive BufferExecution (percProgId poolKey trackedKey : Pubkey) :
    SvmState → SvmState → BufferState → BufferState → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
      (inputEq : input = ACC_MEM_LO)
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (room : 672 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (kind : peekPoolKind input s = .ok 1 s)
      (run : InsuranceModule.handleDeposit input s = .ok () s')
      (parse : v.Parsed input s) (poolEq : accKey s v.pool = poolKey)
      (coreEq : accKey s v.core = percProgId) (marketKey : accKey s v.market = trackedKey)
      (marketOwner : readPubkey s v.market.ownerPtr = percProgId)
      (layout : InsDepositLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
        v.vault v.tokenProgram v.core)
      (link : s.linkedCalleeProgs = [])
      (invContract : CpiCallsWithin (CoreBufDepositAt percProgId s.cpiHandler) (handleDeposit input) s s')
      (dispatchContract : CpiCallsWithin
        (CoreBufDepositAt percProgId s.cpiHandler) (InsuranceModule.dispatch input) s s')
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat) :
      BufferExecution percProgId poolKey trackedKey s s' a
        (moduleBufPost s' v.pool v.market (s.readU64 (v.ix.ptr + 1)).toNat 0 a)
  | modWithdraw {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
      (inputEq : input = ACC_MEM_LO)
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (room : 888 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (kind : peekPoolKind input s = .ok 1 s)
      (run : InsuranceModule.handleWithdraw input s = .ok () s')
      (parse : v.Parsed input s) (poolEq : accKey s v.pool = poolKey)
      (coreEq : accKey s v.core = percProgId) (marketKey : accKey s v.market = trackedKey)
      (marketOwner : readPubkey s v.market.ownerPtr = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (v.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (v.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (v.market.dataPtr + MktOff.marketId) =
        s.readU64 (v.pool.dataPtr + InsPoolOff.marketId))
      (layout : InsWithdrawLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
        v.vault v.tokenProgram v.core)
      (link : s.linkedCalleeProgs = [])
      (invContract : CpiCallsWithin
        (CoreWithdrawAt percProgId s.cpiHandler IxOp.withdrawBuffer MktOff.buffer)
        (handleWithdraw input) s s')
      (dispatchContract : CpiCallsWithin
        (CoreWithdrawAt percProgId s.cpiHandler IxOp.withdrawBuffer MktOff.buffer)
        (InsuranceModule.dispatch input) s s')
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (retain : (s.readU64 (v.ix.ptr + 1)).toNat < a.totalShares) :
      BufferExecution percProgId poolKey trackedKey s s' a
        (moduleBufPost s' v.pool v.market 0
          (a.cash - (s'.readU64 (v.market.dataPtr + MktOff.buffer)).toNat) a)

/-- Raw module evidence is discharged through the compiled InsuranceModule refinement. -/
theorem InsuranceExecution.compiled {pid pool key : Pubkey} {cap : Nat}
    {s post : SvmState} {a b : Nat × Nat × Nat × Bool}
    (h : InsuranceExecution pid pool key cap s post a b) (positive : 0 < a.2.2.1) :
    PoolInsuranceStep pid pool key cap a b := by
  cases h with
  | @modDeposit input s post a inputEq dispatch room hi kind run parse pool core key layout link calls =>
    let P := CoreInsDepositAt pid s.cpiHandler
    apply PoolInsuranceStep.modDeposit (s := restrictCpiState P s)
      (s' := {post with cpiHandler := (restrictCpiState P s).cpiHandler})
    all_goals first
      | assumption
      | exact kind_restrict kind
      | exact calls.restrict
      | exact parsed_restrict parse
      | exact layout_restrict layout
      | exact restrict_insDeposit
  | @modWithdraw input s post a inputEq dispatch room hi kind run parse pool core key own len magic
      mktId burn layout link calls =>
    let P := CoreWithdrawAt pid s.cpiHandler IxOp.withdrawInsurance MktOff.insurance
    apply PoolInsuranceStep.modWithdraw (s := restrictCpiState P s)
      (s' := {post with cpiHandler := (restrictCpiState P s).cpiHandler})
    all_goals first
      | assumption
      | exact kind_restrict kind
      | exact calls.restrict
      | exact parsed_restrict parse
      | exact withdrawLayout_restrict layout
      | exact restrict_withdraw

/-- Raw buffer evidence is discharged through the compiled InsuranceModule refinement. -/
theorem BufferExecution.compiled {pid pool key : Pubkey} {s post : SvmState} {a b : BufferState}
    (h : BufferExecution pid pool key s post a b) : PoolBufferStep pid pool key a b := by
  cases h with
  | @modDeposit input s post v a inputEq runD room hi kind run parse pool core key owner layout link
      calls dispatchCalls cash shares =>
    let P := CoreBufDepositAt pid s.cpiHandler
    apply PoolBufferStep.modDeposit (s := restrictCpiState P s)
      (s' := {post with cpiHandler := (restrictCpiState P s).cpiHandler})
    all_goals first
      | assumption
      | exact kind_restrict kind
      | exact calls.restrict
      | exact dispatchCalls.restrict
      | exact parsed_restrict parse
      | exact layout_restrict layout
      | exact restrict_bufDeposit
  | @modWithdraw input s post v a inputEq runD room hi kind run parse pool core key owner len magic
      mktId layout link calls dispatchCalls cash shares retain =>
    let P := CoreWithdrawAt pid s.cpiHandler IxOp.withdrawBuffer MktOff.buffer
    apply PoolBufferStep.modWithdraw (s := restrictCpiState P s)
      (s' := {post with cpiHandler := (restrictCpiState P s).cpiHandler})
    all_goals first
      | assumption
      | exact kind_restrict kind
      | exact calls.restrict
      | exact dispatchCalls.restrict
      | exact parsed_restrict parse
      | exact withdrawLayout_restrict layout
      | exact restrict_withdraw

/-- The nonfinancial boundary of a typed Core transaction. Pool PDAs cannot sign a direct
Core call, share ledgers are framed, and the ghost counters record the exact cash delta. -/
inductive TypedBoundary {w : TypedWorld} (t : Tracking w) :
    {k : StepKind} → {c d : Chain} → TypedChainStep w k c d → PoolNavState → PoolNavState → Prop
  | live {op : LiveOp} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {post : SvmState}
      {bounds : AgaveTxBounds c metas sg ix} {policy : CpiPolicyAgave w.progId hCpi}
      {token2022 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi}
      {signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg}
      {run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post}
      {scope : w.VaultSeedScope op metas} {a b : PoolNavState}
      (inv : w.Inv c) (insUnsigned : t.insPool ∉ sg) (bufUnsigned : t.bufPool ∉ sg)
      (shares : b.insuranceShares = a.insuranceShares)
      (buffer : b.buffer = bufferLawPost a.buffer (acctMktBuffer b.market).toNat) :
      TypedBoundary t (.live op c metas sg ix hCpi post bounds policy token2022 signer run scope) a b
  | idle {c d : Chain} (step : TypedChainStep w .idle c d) {a b : PoolNavState}
      (market : d.accts t.key = c.accts t.key)
      (insurance : d.accts t.insPool = c.accts t.insPool)
      (buffer : d.accts t.bufPool = c.accts t.bufPool)
      (counters : b.buffer.cumIn = a.buffer.cumIn ∧ b.buffer.cumOut = a.buffer.cumOut ∧
        b.buffer.cumCharged = a.buffer.cumCharged) : TypedBoundary t step a b

/-- Committed transactions with explicit CPI and lifecycle boundaries. The module VM
endpoints are the actual serialized input and committed output, never detached executions.
Unaffected ledger equalities and readback equalities are account/ghost frame conditions. -/
inductive CommittedPoolStep {w : TypedWorld} (t : Tracking w) : Snapshot t → Snapshot t → Prop
  | typed {a b : Snapshot t} {k : StepKind}
      (step : TypedChainStep w k a.chain b.chain)
      (boundary : TypedBoundary t step a.nav b.nav) : CommittedPoolStep t a b
  | insurance {a b : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {post : SvmState}
      (bounds : AgaveTxBounds a.chain metas sg ix)
      (authentic : AuthenticCpi w hCpi)
      (commit : b.chain = commitTx a.chain metas sg post)
      (execution : InsuranceExecution w.progId t.insPool t.key t.cap
        (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) post a.nav.insurance b.nav.insurance)
      (buffer : b.nav.buffer = a.nav.buffer) : CommittedPoolStep t a b
  | buffer {a b : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {post : SvmState}
      (bounds : AgaveTxBounds a.chain metas sg ix)
      (authentic : AuthenticCpi w hCpi)
      (commit : b.chain = commitTx a.chain metas sg post)
      (execution : BufferExecution w.progId t.bufPool t.key
        (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) post a.nav.buffer b.nav.buffer)
      (insurance : b.nav.insurance = a.nav.insurance) : CommittedPoolStep t a b

/-- Stutters follow from unchanged tracked accounts and ghost counters, not from a
hypothesis equating projected states. Unrelated external transactions may change other accounts. -/
theorem bound_stutter {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    (market : b.chain.accts t.key = a.chain.accts t.key)
    (insurance : b.chain.accts t.insPool = a.chain.accts t.insPool)
    (buffer : b.chain.accts t.bufPool = a.chain.accts t.bufPool)
    (counters : b.nav.buffer.cumIn = a.nav.buffer.cumIn ∧ b.nav.buffer.cumOut = a.nav.buffer.cumOut ∧
      b.nav.buffer.cumCharged = a.nav.buffer.cumCharged) : b.nav = a.nav := by
  have m : b.nav.market = a.nav.market :=
    Option.some.inj (b.bound.market.symm.trans (market.trans a.bound.market))
  obtain ⟨p, hp, _, _, _, _, _, _, hs⟩ := a.bound.insurancePool
  obtain ⟨q, hq, _, _, _, _, _, _, ht⟩ := b.bound.insurancePool
  have pq : q = p := Option.some.inj (hq.symm.trans (insurance.trans hp))
  have shares : b.nav.insuranceShares = a.nav.insuranceShares := ht.symm.trans ((congrArg
      (fun x : ChainAcct => (byteArrayReadU64 x.data InsPoolOff.totalShares.toNat).toNat) pq).trans hs)
  obtain ⟨p, hp, _, _, _, _, _, _, hs⟩ := a.bound.bufferPool
  obtain ⟨q, hq, _, _, _, _, _, _, ht⟩ := b.bound.bufferPool
  have pq : q = p := Option.some.inj (hq.symm.trans (buffer.trans hp))
  have bs : b.nav.buffer.totalShares = a.nav.buffer.totalShares := ht.symm.trans ((congrArg
      (fun x : ChainAcct => (byteArrayReadU64 x.data InsPoolOff.totalShares.toNat).toNat) pq).trans hs)
  have cash : b.nav.buffer.cash = a.nav.buffer.cash :=
    b.bound.cash.trans ((congrArg (fun x => (acctMktBuffer x).toNat) m).trans a.bound.cash.symm)
  have bufferExt (x y : BufferState) (hc : x.cash = y.cash) (hs : x.totalShares = y.totalShares)
      (hi : x.cumIn = y.cumIn) (ho : x.cumOut = y.cumOut) (hl : x.cumCharged = y.cumCharged) :
      x = y := by
    cases x
    cases y
    simp_all only
  have bufferEq := bufferExt b.nav.buffer a.nav.buffer cash bs counters.1 counters.2.1 counters.2.2
  have navExt (x y : PoolNavState) (hm : x.market = y.market)
      (hs : x.insuranceShares = y.insuranceShares) (hb : x.buffer = y.buffer) : x = y := by
    cases x
    cases y
    simp_all only
  exact navExt b.nav a.nav m shares bufferEq

/-- Typed-chain evidence discharges the compiled market run at its exact chain endpoints. -/
theorem typed_boundary_projection {w : TypedWorld} {t : Tracking w} {k : StepKind}
    {c d : Chain} {a b : PoolNavState} {step : TypedChainStep w k c d}
    (boundary : TypedBoundary t step a b) (before : Bound t c a) (after : Bound t d b) :
    CompiledCorePoolStep w t.key t.insPool t.bufPool t.cap a b ∨ b = a := by
  cases boundary with
  | @live op c metas sg ix hCpi post bounds policy token2022 signer run scope x y
      inv insUnsigned bufUnsigned shares buffer =>
    left
    exact .core
      ⟨c, metas, sg, ix, hCpi, post, op, bounds, inv, policy, token2022, signer, scope, run,
        before.market, after.market, before.live, after.live⟩
      before.insuranceAuthority t.insNonzero insUnsigned
      before.bufferAuthority t.bufNonzero bufUnsigned before.cap shares buffer
  | idle _ market insurance buffer counters =>
    exact Or.inr (bound_stutter (a := ⟨_, _, before⟩) (b := ⟨_, _, after⟩)
      market insurance buffer counters)

/-- Every committed edge projects to an execution-derived compiled pool edge or an
account-framed stutter. The initial positive share count supplies the deposit precondition,
rather than requiring it separately on every module transaction. -/
theorem committed_step_projection {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    (step : CommittedPoolStep t a b) (positive : 0 < a.nav.insuranceShares) :
    CompiledCorePoolStep w t.key t.insPool t.bufPool t.cap a.nav b.nav ∨ b.nav = a.nav := by
  cases step with
  | typed _ boundary => exact typed_boundary_projection boundary a.bound b.bound
  | insurance _ _ _ execution buffer =>
    exact Or.inl (.insuranceModule (execution.compiled positive) buffer b.bound.cash)
  | buffer _ _ _ execution insurance =>
    exact Or.inl (.bufferModule execution.compiled insurance b.bound.cash)

/-- A committed step either has a compiled execution and derived NAV facts, or stutters.
`initial` is supplied once at genesis and then obtained inductively from the preceding step.
Core laws come from `compiled_core_liveOp_tracked_market_ins_buf_laws` through
`compiledCorePoolStep_facts`, and module laws from the compiled handler refinements. -/
theorem pool_projection_step_or_stutter {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    (step : CommittedPoolStep t a b) (initial : a.nav.Good) :
    (CompiledCorePoolStep w t.key t.insPool t.bufPool t.cap a.nav b.nav ∧
      b.nav.Good ∧ PoolNavEdgeFacts t.cap a.nav b.nav) ∨ b.nav = a.nav := by
  rcases committed_step_projection step initial.2.2.1 with real | stutter
  · exact Or.inl ⟨real, compiledCorePoolStep_facts real initial⟩
  · exact Or.inr stutter

/-- A snoc history keeps every committed transaction, including stutters. -/
inductive CommittedPoolHistory {w : TypedWorld} (t : Tracking w) :
    Snapshot t → List (Snapshot t × Snapshot t) → Snapshot t → Prop
  | refl (a : Snapshot t) : CommittedPoolHistory t a [] a
  | snoc {a b c : Snapshot t} {log : List (Snapshot t × Snapshot t)}
      (history : CommittedPoolHistory t a log b) (step : CommittedPoolStep t b c) :
      CommittedPoolHistory t a (log ++ [(b, c)]) c

/-- Induction over committed transactions constructs the compiled trace, erasing only
stutters. The same induction derives `Good` and financial edge facts at every chain edge. -/
theorem history_projects_compiled_pool_trace {w : TypedWorld} {t : Tracking w}
    {a b : Snapshot t} {log : List (Snapshot t × Snapshot t)}
    (history : CommittedPoolHistory t a log b) (initial : a.nav.Good) :
    ∃ projected, CompiledCorePoolTrace w t.key t.insPool t.bufPool t.cap a.nav projected b.nav ∧
      b.nav.Good ∧ ∀ edge ∈ log, edge.1.nav.Good ∧ edge.2.nav.Good ∧
        (PoolNavEdgeFacts t.cap edge.1.nav edge.2.nav ∨ edge.2.nav = edge.1.nav) := by
  induction history with
  | refl => exact ⟨[], .refl _, initial, by simp⟩
  | @snoc mid last log history step ih =>
    obtain ⟨projected, trace, good, edges⟩ := ih
    have finish (lastGood : last.nav.Good)
        (facts : PoolNavEdgeFacts t.cap mid.nav last.nav ∨ last.nav = mid.nav) :
        ∀ edge ∈ log ++ [(mid, last)], edge.1.nav.Good ∧ edge.2.nav.Good ∧
          (PoolNavEdgeFacts t.cap edge.1.nav edge.2.nav ∨ edge.2.nav = edge.1.nav) := by
      intro edge member
      rcases List.mem_append.mp member with old | new
      · exact edges edge old
      · have equal := List.mem_singleton.mp new
        subst edge
        exact ⟨good, lastGood, facts⟩
    rcases pool_projection_step_or_stutter step good with real | stutter
    · obtain ⟨real, lastGood, facts⟩ := real
      exact ⟨projected ++ [(mid.nav, last.nav)], trace.snoc real, lastGood,
        finish lastGood (Or.inl facts)⟩
    · have lastGood : last.nav.Good := stutter ▸ good
      exact ⟨projected, stutter.symm ▸ trace, lastGood, finish lastGood (Or.inr stutter)⟩

/-- End-to-end Insurance + Buffer NAV for committed chain histories.

Initialization must supply positive insurance and buffer shares and zero resolved fronting.
`Bound` pins initialized pool owner, magic, kind, market incarnation, authorities and exact
serialized shares/cash. Every Core call supplies `w.Inv` and the standard typed execution
premises, unsigned pool authorities and framed shares. Module calls execute compiled dispatch
on the serialized transaction, commit its output, use compiled Core CPIs with default SPL
semantics, and supply the explicit layout/cash contracts in `InsuranceExecution` or
`BufferExecution`. Withdrawals retain positive shares. The tracked market remains live and
bound across lifecycle changes. Unrelated steps frame all three tracked accounts and ghost
counters. Resolution's zero-fronting preservation and all later `Good` states are derived,
not assumed. See `live_market_laws_do_not_imply_resolved_fronting_zero` for why `w.Inv`
alone cannot replace initialization. Insurance share price is monotone before resolution.
Buffer losses are accounted exactly, with fair share price on every non-charge edge.
-/
theorem history_pool_nav {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    {log : List (Snapshot t × Snapshot t)} (history : CommittedPoolHistory t a log b)
    (zero : ResolvedFrontedZero a.nav.market)
    (positive : 0 < a.nav.insuranceShares) (bufferPositive : 0 < a.nav.buffer.totalShares) :
    InsPoolTrace t.cap a.nav.insurance b.nav.insurance ∧ BufferTrace a.nav.buffer b.nav.buffer ∧
      b.nav.Good ∧
      (∀ edge ∈ log, edge.1.nav.Good ∧ edge.2.nav.Good ∧
        (PoolNavEdgeFacts t.cap edge.1.nav edge.2.nav ∨ edge.2.nav = edge.1.nav)) ∧
      (acctMktStatus a.nav.market ≠ STATUS_RESOLVED → acctMktStatus b.nav.market ≠ STATUS_RESOLVED →
        ((acctMktInsurance a.nav.market).toNat + (acctMktInsFronted a.nav.market).toNat) *
            b.nav.insuranceShares ≤
          ((acctMktInsurance b.nav.market).toNat + (acctMktInsFronted b.nav.market).toNat) *
            a.nav.insuranceShares) ∧
      a.nav.buffer.cash + (b.nav.buffer.cumIn - a.nav.buffer.cumIn) =
        b.nav.buffer.cash + (b.nav.buffer.cumOut - a.nav.buffer.cumOut) +
          (b.nav.buffer.cumCharged - a.nav.buffer.cumCharged) := by
  obtain ⟨projected, trace, _, edges⟩ := history_projects_compiled_pool_trace history
    ⟨zero, a.bound.cash, positive, bufferPositive⟩
  obtain ⟨insurance, buffer, good, _, price, accounting⟩ :=
    compiled_core_and_pool_trace_nav trace zero a.bound.cash positive bufferPositive
  exact ⟨insurance, buffer, good, edges, price, accounting⟩

#print axioms authenticCpi_f13_wellFormed_compatible
#print axioms pool_projection_step_or_stutter
#print axioms history_projects_compiled_pool_trace
#print axioms history_pool_nav

end Percolator.Verify.TypedCorePoolHistoryProjection

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCorePoolHistoryProjection."
