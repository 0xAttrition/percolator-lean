import Percolator.Verify.TypedCoreLiveOpsDischarge

/-!
Compiled tracked-market insurance and buffer laws for all 21 Core LiveOps.
Inductive Core/module interleavings retain existing shares and exact loss accounting.

The fronting-event bound below is unconditional on any pre-state fronting cap.
Insurance NAV is monotone before resolution. Resolution writes off outstanding
fronting, and buffer charges reduce buffer NAV with shares unchanged. These
losses must be accounted for rather than described as NAV-preserving steps.
-/
namespace Percolator.Verify.TypedCorePoolNavComplete

open LeanSVM LeanSVM.Verify LeanSVM.Input Percolator
open TypedChainComposition TypedInsuranceSpecs TypedInsCoreLiveOpsLaw
open TypedBufferNavAndBounty TypedBufferExitLiveness TypedCoreLiveOpsDischarge
open TypedModuleMathAndIns TypedCoreInsBufLink

/-- Active markets satisfy the initial invariant independently of their other fields. -/
theorem resolvedFrontedZero_of_active {m : ChainAcct}
    (active : acctMktStatus m = STATUS_ACTIVE) : ResolvedFrontedZero m := by
  intro resolved
  exact absurd (active.symm.trans resolved) (by decide)

/-- Successful compiled creation establishes the invariant on the newly committed market. -/
theorem compiled_createMarket_resolvedFrontedZero
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleCreateMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m, (commitTx c metas sg post).accts key = some m ∧
      acctMktStatus m = STATUS_ACTIVE ∧ ResolvedFrontedZero m := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .createMarket) (by simp) run
  obtain ⟨b, d, m, hd, hm, dex, size, -, -, writable, frame, -, -, -, fields⟩ :=
    TypedSimpleSpecs.createMarket_effect bounds defaultRun
  have dirty : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0, 1]) := by
    apply frame.weaken
    intro x hx
    rcases hx with hx | hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 0) (by simp) hd dex.2.1 hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 1) (by simp) hm size hx
  obtain ⟨created, lookup, -, -, -, read⟩ := Market.readBytes_commitTx b.tx rfl dirty
    (b.allNonDup 1) hm (size ▸ Nat.le_refl _) writable
  have activeRead : (Market.read t b.mktData).status = STATUS_ACTIVE :=
    congrArg (fun f => f.2.1) fields
  have active : acctMktStatus created = STATUS_ACTIVE :=
    (congrArg Market.status read).trans activeRead
  rw [committed] at lookup
  exact ⟨b.mktKey, created, lookup, active, resolvedFrontedZero_of_active active⟩

private def resolvedFrontingFixture : ChainAcct :=
  ⟨Pubkey.zero, Pubkey.zero, 0,
    ByteArray.mk (Array.ofFn fun j : Fin 464 =>
      if j.val = 0 then 0x4D
      else if j.val = 1 then 0x4B
      else if j.val = 2 then 0x54
      else if j.val = 3 then 0x50
      else if j.val = 4 then STATUS_RESOLVED
      else if j.val = 6 then 0x88
      else if j.val = 7 then 0x13
      else if j.val = 360 then 1
      else 0), false⟩

/-- Live typing, the global market invariant, and both reflexive step laws do not imply
zero resolved fronting. An initial zero-fronting invariant is a separate premise. -/
theorem live_market_laws_do_not_imply_resolved_fronting_zero :
    ∃ m : ChainAcct, isLiveMktAcct Pubkey.zero m ∧ MktGlobalInv (mktOf m) ∧
      MktInsStepLaw Pubkey.zero [] m m ∧ MktBufStepLaw Pubkey.zero [] m m ∧
      ¬ ResolvedFrontedZero m := by
  have live : isLiveMktAcct Pubkey.zero resolvedFrontingFixture := by
    unfold isLiveMktAcct
    decide +kernel
  have inv : MktGlobalInv (mktOf resolvedFrontingFixture) := by
    unfold MktGlobalInv
    decide +kernel
  have nonzero : ¬ ResolvedFrontedZero resolvedFrontingFixture := by
    unfold ResolvedFrontedZero
    decide +kernel
  have laws := ins_buf_laws_of_data_eq (perc := Pubkey.zero) (sg := [])
    (m1 := resolvedFrontingFixture) (m2 := resolvedFrontingFixture) rfl
  exact ⟨resolvedFrontingFixture, live, inv, laws.1, laws.2, nonzero⟩

/-- Every LiveOp's opcode selects its own compiled handler. -/
theorem route_liveOp_code (op : LiveOp) (input : Ptr) :
    route op.code input = op.handler input := by
  cases op
  all_goals rfl

/-- Recover dispatch execution from a handler run and the actual parsed opcode. -/
theorem dispatch_of_liveOp_handler
    (op : LiveOp) {input : Ptr} {pre post : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input pre = .ok (n, first, ix, pid) pre)
    (length : 1 ≤ ix.len.toNat) (code : pre.readU8 ix.ptr = op.code)
    (run : op.handler input pre = .ok () post) : Core.dispatch input pre = .ok () post := by
  rw [dispatch_eq_route parse length, code, route_liveOp_code]
  exact run

/-- Discharge the execution predicate using dispatch and the exact parsed market slot.
The market reads refer to the same execution as the handler run. -/
theorem coreBufExecution_of_liveOp_handler
    (op : LiveOp) {input : Ptr} {pre post : SvmState}
    {n index : UInt64} {first market : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {m1 m2 : ChainAcct}
    (parse : parseIxOnly input pre = .ok (n, first, ix, pid) pre)
    (length : 1 ≤ ix.len.toNat) (code : pre.readU8 ix.ptr = op.code)
    (run : op.handler input pre = .ok () post)
    (slot : CoreMktSlotOk op pre ix index)
    (before : Market.read pre market.dataPtr = mktOf m1)
    (after : Market.read post market.dataPtr = mktOf m2)
    (bound : index < n) (account : skipAccounts first index pre = .ok market pre) :
    CoreBufExecution op m1 m2 := by
  exact ⟨input, pre, post, n, first, market, ix, pid, index,
    dispatch_of_liveOp_handler op parse length code run, parse, code, slot, before, after, bound, account⟩

/-- A net increase in fronting in a settlement shape carries the post-state cap.
There is no hypothesis about the pre-state fronting ratio. -/
theorem insSettleShape_fronting_event_cap {m1 m2 : ChainAcct}
    (shape : InsSettleShape m1 m2)
    (fronting : (acctMktInsFronted m1).toNat < (acctMktInsFronted m2).toNat) :
    (acctMktInsFronted m2).toNat * 10000 ≤
      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
        (acctMktMaxFrontBps m1).toNat := by
  obtain ⟨R, A, -, net, -, -, -, cap⟩ := shape
  rcases cap with noFront | capped
  · omega
  · exact capped

/-- The compiled winner-realization kernel enforces the cap on every new fronting event. -/
theorem compiled_realizeWinnerPnl_fronting_event_cap
    {d m p lp : Ptr} (frame : Core.Kernels.Specs.Frame d m p lp)
    (pos ret : UInt64) {s post : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (readD : Dex.read s d = D) (readM : Market.read s m = M)
    (readH : PortfolioHeader.read s p = H) (readL : Leg.read s lp = L)
    (room : MathSpecs.StackRoom s 8)
    (run : Core.Kernels.realizeWinnerPnl d m p pos s = .ok ret post)
    {m1 m2 : ChainAcct} (before : mktOf m1 = M) (after : mktOf m2 = Market.read post m)
    (fronting : (acctMktInsFronted m1).toNat < (acctMktInsFronted m2).toNat) :
    (acctMktInsFronted m2).toNat * 10000 ≤
      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
        (acctMktMaxFrontBps m1).toNat := by
  have shape := TypedCoreInsBufLink.compiled_realizeWinnerPnl_insBufShape
    frame pos ret readD readM readH readL room run before after
  exact insSettleShape_fronting_event_cap shape.1 fronting

/-- The market law also gives the unconditional event cap when resolved fronting starts at zero. -/
theorem mktInsStepLaw_fronting_event_cap
    {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (law : MktInsStepLaw pid sg m1 m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1)
    (fronting : (acctMktInsFronted m1).toNat < (acctMktInsFronted m2).toNat) :
    (acctMktInsFronted m2).toNat * 10000 ≤
      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
        (acctMktMaxFrontBps m1).toNat := by
  obtain ⟨-, resolved, authorized | other⟩ := law live1 live2
  · omega
  · have nonresolved : acctMktStatus m2 ≠ STATUS_RESOLVED := by
      intro status
      have pre : acctMktStatus m1 ≠ STATUS_RESOLVED ∨ (acctMktInsFronted m1).toNat = 0 := by
        by_cases oldStatus : acctMktStatus m1 = STATUS_RESOLVED
        · exact Or.inr (congrArg UInt64.toNat (zero oldStatus))
        · exact Or.inl oldStatus
      have noFront := resolved status pre
      omega
    obtain ⟨-, monotone | capped⟩ := other.1 nonresolved
    · omega
    · exact capped.2

/-- Any existing share count is carried unchanged by an unsigned Core insurance step. -/
theorem mktInsStepLaw_combinedInsStep
    {pid insPoolKey : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (S : Nat) (law : MktInsStepLaw pid sg m1 m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (authority : acctMktInsuranceAuth m1 = insPoolKey)
    (nonzero : insPoolKey ≠ Pubkey.zero) (unsigned : insPoolKey ∉ sg) :
    CombinedInsStep pid insPoolKey (acctMktMaxFrontBps m1).toNat
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S,
        decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S,
        decide (acctMktStatus m2 = STATUS_RESOLVED)) :=
  .coreMktStep law live1 live2 authority nonzero unsigned rfl

/-- All nine financial frame opcodes discharge the laws for every tracked live market. -/
theorem compiled_frame_tracked_market_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} (trackedKey : Pubkey) {m1 m2 : ChainAcct}
    (op : LiveOp)
    (scope : op ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio,
      .depositCollateral, .withdrawCollateral, .claimReward, .closeAccount, .setPortfolioMatcher])
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts trackedKey = some m1)
    (new : (commitTx c metas sg post).accts trackedKey = some m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  exact ins_buf_laws_of_fields_eq
    (compiled_frame_liveOps_ins_buf_fields op scope bounds policy h22 hNe22 run old new live1 live2) zero

/-- The canonical buffer accounting endpoint: increases are inflows, decreases are charges.
This is an abstract accounting endpoint, not evidence of a compiled buffer execution. -/
def bufferLawPost (b : BufferState) (cash : Nat) : BufferState :=
  { b with
    cash := cash
    cumIn := b.cumIn + (cash - b.cash)
    cumCharged := b.cumCharged + (b.cash - cash) }

/-- Every cash endpoint has an exact donation-or-charge accounting trace. -/
theorem bufferLawPost_trace (b : BufferState) (cash : Nat) :
    BufferTrace b (bufferLawPost b cash) := by
  by_cases increase : b.cash ≤ cash
  · have endpoint : bufferLawPost b cash =
        { b with cash := b.cash + (cash - b.cash), cumIn := b.cumIn + (cash - b.cash) } := by
      simp only [bufferLawPost, Nat.sub_eq_zero_of_le increase, Nat.add_zero,
        Nat.add_sub_cancel' increase]
    rw [endpoint]
    exact .step (.refl b) (.donate _)
  · have decrease : cash ≤ b.cash := by omega
    have endpoint : bufferLawPost b cash =
        { b with
          cash := b.cash - min (b.cash - cash) b.cash
          cumCharged := b.cumCharged + min (b.cash - cash) b.cash } := by
      simp only [bufferLawPost, Nat.sub_eq_zero_of_le decrease, Nat.add_zero,
        Nat.min_eq_left (Nat.sub_le _ _), Nat.sub_sub_self decrease]
    rw [endpoint]
    exact .step (.refl b) (.charge _)

/-- Unsigned buffer withdrawals are excluded by the law's actual buffer authority. -/
theorem mktBufStepLaw_unsigned_cases
    {pid bufPoolKey : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (law : MktBufStepLaw pid sg m1 m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (authority : acctMktBufferAuth m1 = bufPoolKey) (unsigned : bufPoolKey ∉ sg) :
    ((acctMktBuffer m1).toNat ≤ (acctMktBuffer m2).toNat ∧
      (acctMktInsFronted m2).toNat ≤ (acctMktInsFronted m1).toNat ∧
      acctMktStatus m2 = acctMktStatus m1) ∨
    ((acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat ∧
      (acctMktInsurance m1).toNat + (acctMktInsFronted m1).toNat ≤
        (acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat ∧ BufStatusMono m1 m2) ∨
    BufResolvedSweep m1 m2 := by
  rcases (law live1 live2).2.2 with signed | other
  · exact (unsigned (authority ▸ signed.2.1)).elim
  · exact other

/-- An arbitrary existing buffer state retains its shares and exact endpoint market cash. -/
theorem buffer_law_accounting (b : BufferState) (m2 : ChainAcct) :
    BufferTrace b (bufferLawPost b (acctMktBuffer m2).toNat) ∧
      (bufferLawPost b (acctMktBuffer m2).toNat).cash = (acctMktBuffer m2).toNat ∧
      (bufferLawPost b (acctMktBuffer m2).toNat).totalShares = b.totalShares ∧
      b.cash + ((bufferLawPost b (acctMktBuffer m2).toNat).cumIn - b.cumIn) =
        (acctMktBuffer m2).toNat +
          ((bufferLawPost b (acctMktBuffer m2).toNat).cumCharged - b.cumCharged) := by
  refine ⟨bufferLawPost_trace b _, rfl, rfl, ?_⟩
  simp only [bufferLawPost, Nat.add_sub_cancel_left]
  omega

/-- Existing compiled insurance traces preserve arbitrary positive shares and pre-resolution NAV. -/
theorem combined_insurance_trace_nav
    {pid poolKey : Pubkey} {cap I F S : Nat} {last : Nat × Nat × Nat × Bool}
    (positive : 0 < S)
    (trace : CombinedInsTrace pid poolKey cap (I, F, S, false) last) :
    0 < last.2.2.1 ∧
      (last.2.2.2 = false → (I + F) * last.2.2.1 ≤ (last.1 + last.2.1) * S) := by
  have abstractTrace := combinedInsTrace_refines_insPoolTrace trace (by simp)
  exact insPoolTrace_nav_nondecreasing positive abstractTrace

/-- Existing compiled buffer traces preserve exact cash accounting from any initial state. -/
theorem combined_buffer_trace_accounting
    {pid poolKey : Pubkey} {b b' : BufferState} (trace : CombinedBufTrace pid poolKey b b') :
    b.cash + (b'.cumIn - b.cumIn) =
      b'.cash + (b'.cumOut - b.cumOut) + (b'.cumCharged - b.cumCharged) :=
  bufferTrace_cash_conservation (combinedBufTrace_refines_bufferTrace trace)

/-- Unsigned insurance laws act on arbitrary existing shares and preserve the inductive invariant.
The event cap is conditional only on an actual increase in fronting. -/
theorem unsigned_insurance_law_endpoints
    {pid poolKey : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (S : Nat) (law : MktInsStepLaw pid sg m1 m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (authority : acctMktInsuranceAuth m1 = poolKey)
    (nonzero : poolKey ≠ Pubkey.zero) (unsigned : poolKey ∉ sg)
    (hResZero : ResolvedFrontedZero m1) :
    CombinedInsStep pid poolKey (acctMktMaxFrontBps m1).toNat
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S,
        decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S,
        decide (acctMktStatus m2 = STATUS_RESOLVED)) ∧
    InsPoolTrace (acctMktMaxFrontBps m1).toNat
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S,
        decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S,
        decide (acctMktStatus m2 = STATUS_RESOLVED)) ∧
    ResolvedFrontedZero m2 ∧
    ((acctMktInsFronted m1).toNat < (acctMktInsFronted m2).toNat →
      (acctMktInsFronted m2).toNat * 10000 ≤
        ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
          (acctMktMaxFrontBps m1).toNat) := by
  refine ⟨mktInsStepLaw_combinedInsStep S law live1 live2 authority nonzero unsigned, ?_,
    resolvedFrontedZero_of_ins_law law live1 live2 hResZero,
    mktInsStepLaw_fronting_event_cap law live1 live2 hResZero⟩
  apply core_mktInsStepLaw_refines_insPoolTrace law live1 live2
  · exact authority ▸ nonzero
  · exact authority ▸ unsigned
  · intro resolved
    exact congrArg UInt64.toNat (hResZero resolved)

/-- Exact endpoint cash and loss accounting retain any existing positive buffer share count. -/
theorem positive_share_buffer_endpoint
    (b : BufferState) (m1 m2 : ChainAcct)
    (cash : b.cash = (acctMktBuffer m1).toNat) (positive : 0 < b.totalShares) :
    BufferTrace b (bufferLawPost b (acctMktBuffer m2).toNat) ∧
    0 < (bufferLawPost b (acctMktBuffer m2).toNat).totalShares ∧
    (bufferLawPost b (acctMktBuffer m2).toNat).cash = (acctMktBuffer m2).toNat ∧
    (acctMktBuffer m1).toNat +
        ((bufferLawPost b (acctMktBuffer m2).toNat).cumIn - b.cumIn) =
      (acctMktBuffer m2).toNat +
        ((bufferLawPost b (acctMktBuffer m2).toNat).cumCharged - b.cumCharged) := by
  obtain ⟨trace, endpoint, shares, accounting⟩ := buffer_law_accounting b m2
  exact ⟨trace, shares ▸ positive, endpoint, cash ▸ accounting⟩

/-- The compiled shortfall witness has strictly falling buffer NAV with 100 positive shares.
Both endpoint cash balances agree exactly with their market projections. -/
theorem compiled_shortfall_positive_share_buffer_nav_loss :
    ∃ (m1 m2 : ChainAcct) (b b' : BufferState),
      MktInsStepLaw Pubkey.zero [] m1 m2 ∧ MktBufStepLaw Pubkey.zero [] m1 m2 ∧
      BufferTrace b b' ∧ b.cash = (acctMktBuffer m1).toNat ∧
      b'.cash = (acctMktBuffer m2).toNat ∧
      b.totalShares = 100 ∧ b'.totalShares = 100 ∧
      b.cash = 400 ∧ b'.cash = 250 ∧
      b'.cash * b.totalShares < b.cash * b'.totalShares := by
  obtain ⟨m1, m2, ins, buf, before, after, -, -⟩ :=
    TypedCoreInsBufLink.compiled_core_settle_ins_buf_witness.2
  let b : BufferState := ⟨400, 100, 0, 0, 0⟩
  let b' : BufferState := ⟨250, 100, 0, 0, 150⟩
  have charge := BufferStep.charge (s := b) 150
  have amount : 400 - min 150 400 = 250 := by omega
  have step : BufferStep b b' := by
    simpa only [b, b', amount, Nat.zero_add, Nat.min_eq_left (show 150 ≤ 400 by omega)] using charge
  exact ⟨m1, m2, b, b', ins, buf, .step (.refl b) step,
    before.symm, after.symm, rfl, rfl, rfl, rfl, by decide⟩

/-- Unconditional non-decreasing buffer NAV is incompatible with permitted shortfall charges. -/
theorem buffer_trace_nav_monotonicity_false :
    ¬ (∀ b b' : BufferState, 0 < b.totalShares → BufferTrace b b' →
      b.cash * b'.totalShares ≤ b'.cash * b.totalShares) := by
  intro monotone
  obtain ⟨-, -, b, b', -, -, trace, -, -, shares, -, -, -, loss⟩ :=
    compiled_shortfall_positive_share_buffer_nav_loss
  have positive : 0 < b.totalShares := by omega
  exact Nat.not_le_of_lt loss (monotone b b' positive trace)

/-- Positive-share abstract fronting, repayment, then proportional insurance withdrawal. -/
theorem positive_share_front_repay_withdraw :
    InsPoolTrace 5000 (900, 100, 100, false) (900, 0, 90, false) ∧
      (900 + 100) * 90 ≤ (900 + 0) * 100 := by
  have front : InsPoolStep 5000 (900, 100, 100, false) (800, 200, 100, false) :=
    .fronting 900 100 100 100 (by decide) (by decide)
  have repay : InsPoolStep 5000 (800, 200, 100, false) (1000, 0, 100, false) :=
    .repay 800 200 100 200 false (by decide)
  have withdraw : InsPoolStep 5000 (1000, 0, 100, false) (900, 0, 90, false) :=
    .withdraw 1000 0 100 10 100 false (by decide) (by decide)
  have trace := Star.snoc (Star.snoc (InsPoolTrace.single front) repay) withdraw
  exact ⟨trace, (insPoolTrace_nav_nondecreasing (by decide) trace).2 rfl⟩

open LeanSVM.Verify.AgaveAuto Percolator.TypedAccounts TypedVaultSpecs


/-- Transfer selected-market laws, using the financial frame for every other tracked key. -/
theorem tracked_laws_of_selected
    {c c' : Chain} {pid key selected : Pubkey} {sg : List Pubkey}
    {m1 m2 a1 a2 : ChainAcct}
    (old : c.accts key = some m1) (new : c'.accts key = some m2)
    (oldSelected : c.accts selected = some a1) (newSelected : c'.accts selected = some a2)
    (ins : MktInsStepLaw pid sg a1 a2) (buf : MktBufStepLaw pid sg a1 a2)
    (frame : key ≠ selected → InsBufFieldsEq m1 m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  by_cases same : key = selected
  · have before : a1 = m1 := Option.some.inj (oldSelected.symm.trans (same ▸ old))
    have after : a2 = m2 := Option.some.inj (newSelected.symm.trans (same ▸ new))
    subst a1
    subst a2
    exact ⟨ins, buf, resolvedFrontedZero_of_ins_law ins live1 live2 zero⟩
  · exact ins_buf_laws_of_fields_eq (frame same) zero

private theorem tracked_key_ne_of_size
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {n : Nat} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} {m : ChainAcct} {sz : Nat}
    (old : c.accts key = some m) (size : (b.acct i).data.size = sz)
    (live : isLiveMktAcct pid m) (different : MktOff.size.toNat ≠ sz) : key ≠ b.key i := by
  intro same
  have account : b.acct i = m := by
    change c.acctOrEmpty (b.key i) = m
    rw [← same]
    exact acctOrEmpty_eq_of_lookup old
  exact different (live.2.1.symm.trans (account ▸ size))

/-- A vault transfer preserves every live market other than its checked state slot. -/
theorem vault_other_market_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {b : TxSlotBundle c metas sg ix pid 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {mu : Market → Market} {hCpi : VerifyCpiHandler} {post : SvmState} {m1 m2 : ChainAcct}
    (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (result : PostGen (svm_codec Market) b src dst mint amount du mu hCpi post)
    (hNe22 : pid ≠ splToken2022ProgId)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) (other : key ≠ b.key 1) : InsBufFieldsEq m1 m2 := by
  have d := tracked_key_ne_of_size b old pre.dexSize live (by decide)
  exact vault_transfer_other_fields result hNe22 old new live d other

/-- The compiled depositInsurance handler discharges both laws for any tracked live market. -/
theorem compiled_depositInsurance_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨b, -, -, -, -, -, pre, result, noWrap⟩ :=
    TypedVaultSpecs.handleDepositInsurance_gen_noWrap bounds policy hNe22 run
  obtain ⟨m2, hm2, -, -, read⟩ := result.stateCommit
  have status : acctMktStatus m2 = acctMktStatus (b.acct 1) := congrArg Market.status read
  have front : acctMktInsFronted m2 = acctMktInsFronted (b.acct 1) := congrArg Market.insFronted read
  have buffer : acctMktBuffer m2 = acctMktBuffer (b.acct 1) := congrArg Market.buffer read
  have bps : acctMktMaxFrontBps m2 = acctMktMaxFrontBps (b.acct 1) := congrArg Market.maxFrontBps read
  have cash : (acctMktInsurance (b.acct 1)).toNat ≤ (acctMktInsurance m2).toNat := by
    have eqCash := congrArg UInt64.toNat (congrArg Market.insurance read)
    rw [u64_add_toNat_noWrap noWrap] at eqCash
    dsimp only at eqCash
    change (Market.readBytes (b.acct 1).data).insurance.toNat ≤ (Market.readBytes m2.data).insurance.toNat
    omega
  have insRecord : CoreLiveOpRecord .depositInsurance sg (b.acct 1) m2 :=
    ⟨status, congrArg UInt64.toNat front, cash⟩
  have bufRecord : CoreBufLiveOpRecord .depositInsurance sg (b.acct 1) m2 :=
    ⟨status, congrArg UInt64.toNat buffer, congrArg UInt64.toNat front, bps⟩
  exact tracked_laws_of_selected old new pre.stPresent hm2
    (mktInsStepLaw_of_any_core_liveOp .depositInsurance insRecord)
    (mktBufStepLaw_of_any_core_buf_liveOp .depositInsurance bufRecord)
    (vault_other_market_fields pre result hNe22 old new live1) live1 live2 zero

/-- The compiled withdrawBuffer handler discharges both laws for any tracked live market. -/
theorem compiled_withdrawBuffer_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleWithdrawBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨b, auth, -, nonzero, authority, positive, funded, -, -, pre, result⟩ :=
    TypedVaultSpecs.handleWithdrawBuffer_gen bounds policy hNe22 run
  obtain ⟨m2, hm2, -, -, read⟩ := result.stateCommit
  have preRead : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := pre.stRead
  rw [← preRead] at nonzero authority funded
  have signer : acctMktBufferAuth (b.acct 1) ∈ sg := by
    have eqAuth : acctMktBufferAuth (b.acct 1) = b.key 2 := authority
    exact eqAuth ▸ auth.signer
  have status : acctMktStatus m2 = acctMktStatus (b.acct 1) := congrArg Market.status read
  have front : acctMktInsFronted m2 = acctMktInsFronted (b.acct 1) := congrArg Market.insFronted read
  have cash : acctMktInsurance m2 = acctMktInsurance (b.acct 1) := congrArg Market.insurance read
  have bps : acctMktMaxFrontBps m2 = acctMktMaxFrontBps (b.acct 1) := congrArg Market.maxFrontBps read
  have net : (acctMktBuffer m2).toNat + (byteArrayReadU64 ix 1).toNat =
      (acctMktBuffer (b.acct 1)).toNat := by
    have eqBuf := congrArg UInt64.toNat (congrArg Market.buffer read)
    rw [UInt64.toNat_sub_of_le _ _ funded] at eqBuf
    have leBuf := UInt64.le_iff_toNat_le.mp funded
    dsimp only at eqBuf leBuf
    change (Market.readBytes m2.data).buffer.toNat + (byteArrayReadU64 ix 1).toNat =
      (Market.readBytes (b.acct 1).data).buffer.toNat
    omega
  have insRecord : CoreLiveOpRecord .withdrawBuffer sg (b.acct 1) m2 :=
    ⟨status, congrArg UInt64.toNat front, Nat.le_of_eq (congrArg UInt64.toNat cash.symm), bps⟩
  have bufRecord : CoreBufLiveOpRecord .withdrawBuffer sg (b.acct 1) m2 :=
    ⟨nonzero, signer, status, congrArg UInt64.toNat cash, congrArg UInt64.toNat front,
      (byteArrayReadU64 ix 1).toNat, UInt64.lt_iff_toNat_lt.mp positive, net⟩
  exact tracked_laws_of_selected old new pre.stPresent hm2
    (mktInsStepLaw_of_any_core_liveOp .withdrawBuffer insRecord)
    (mktBufStepLaw_of_any_core_buf_liveOp .withdrawBuffer bufRecord)
    (vault_other_market_fields pre result hNe22 old new live1) live1 live2 zero

/-- The compiled depositBuffer handler discharges both laws for any tracked live market. -/
theorem compiled_depositBuffer_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨checked, noWrap⟩ := depositBuffer_checked bounds policy hNe22 run
  obtain ⟨b, -, -, -, -, -, pre, result⟩ := handleDepositBuffer_gen bounds policy hNe22 run
  have noWrap : (acctMktBuffer (b.acct 1)).toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := noWrap
  obtain ⟨m2, hm2, -, -, read⟩ := result.stateCommit
  have status : acctMktStatus m2 = acctMktStatus (b.acct 1) := congrArg Market.status read
  have front : acctMktInsFronted m2 = acctMktInsFronted (b.acct 1) := congrArg Market.insFronted read
  have cash : acctMktInsurance m2 = acctMktInsurance (b.acct 1) := congrArg Market.insurance read
  have bps : acctMktMaxFrontBps m2 = acctMktMaxFrontBps (b.acct 1) := congrArg Market.maxFrontBps read
  have buffer : (acctMktBuffer m2).toNat =
      (acctMktBuffer (b.acct 1)).toNat + (byteArrayReadU64 ix 1).toNat := by
    have equal := congrArg UInt64.toNat (congrArg Market.buffer read)
    exact equal.trans (u64_add_toNat_noWrap noWrap)
  have insRecord : CoreLiveOpRecord .depositBuffer sg (b.acct 1) m2 :=
    ⟨status, congrArg UInt64.toNat front, Nat.le_of_eq (congrArg UInt64.toNat cash.symm), bps⟩
  have bufRecord : CoreBufLiveOpRecord .depositBuffer sg (b.acct 1) m2 :=
    ⟨⟨(byteArrayReadU64 ix 1).toNat, buffer⟩, status,
      congrArg UInt64.toNat cash, congrArg UInt64.toNat front⟩
  exact tracked_laws_of_selected old new pre.stPresent hm2
    (mktInsStepLaw_of_any_core_liveOp .depositBuffer insRecord)
    (mktBufStepLaw_of_any_core_buf_liveOp .depositBuffer bufRecord)
    (vault_other_market_fields pre result hNe22 old new live1) live1 live2 zero

/-- Insurance withdrawals preserve buffer cash on every tracked live market. -/
theorem compiled_withdrawInsurance_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {m1 m2 : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleWithdrawInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  have ins := (core_withdrawInsurance_mktInsStepLaw bounds policy hNe22 run).1 key m1 m2 old new
  refine ⟨ins, ?_, resolvedFrontedZero_of_ins_law ins live1 live2 zero⟩
  obtain ⟨b, -, -, -, -, -, -, -, -, pre, result⟩ := handleWithdrawInsurance_gen bounds policy hNe22 run
  by_cases same : key = b.key 1
  · obtain ⟨a, lookup, -, -, read⟩ := result.stateCommit
    have before : b.acct 1 = m1 := Option.some.inj (pre.stPresent.symm.trans (same ▸ old))
    have after : a = m2 := Option.some.inj (lookup.symm.trans (same ▸ new))
    rw [before, after] at read
    exact mktBufStepLaw_of_withdrawInsuranceRecord (congrArg Market.status read)
      (congrArg UInt64.toNat (congrArg Market.buffer read))
      (congrArg UInt64.toNat (congrArg Market.insFronted read))
  · exact (ins_buf_laws_of_fields_eq
      (vault_other_market_fields pre result hNe22 old new live1 same) zero).2.1

open TypedTradeWire1 TypedTradeWire3

/-- The three-slot frame excludes all other live markets, including extra transaction accounts. -/
theorem dmp_other_market_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    (u : DMPCtx c metas sg ix pid) {post : SvmState} {m1 m2 : ChainAcct}
    (frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]))
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) (other : key ≠ u.b.key 1) : InsBufFieldsEq m1 m2 := by
  have dexSize : (u.b.acct 0).data.size = Dex.size.toNat := (dmp_acct_eq u.b u.hD) ▸ u.szD
  have pflSize : (u.b.acct 2).data.size = PflOff.size.toNat := (dmp_acct_eq u.b u.hP) ▸ u.szP
  have d := tracked_key_ne_of_size u.b old dexSize live (by decide)
  have p := tracked_key_ne_of_size u.b old pflSize live (by decide)
  have untouched := u.b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken fun _ => u.b.inDirtyDataSlots_sub_inDirtySlots)
    (key := key) (fun i _ hit member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h | h
      · exact d (hit.symm.trans (congrArg u.b.key (Fin.ext h)))
      · exact other (hit.symm.trans (congrArg u.b.key (Fin.ext h)))
      · exact p (hit.symm.trans (congrArg u.b.key (Fin.ext h)))) (by simp [old])
  rw [new] at untouched
  have equal := Option.some.inj (untouched.trans old)
  exact insBufFieldsEq_of_market_eq (congrArg (fun a : ChainAcct => Market.readBytes a.data) equal)

/-- The compiled refreshLeg handler covers any tracked live market. -/
theorem compiled_refreshLeg_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨u, _, shapes⟩ := refreshLeg_shapes bounds run
  obtain ⟨v, cert⟩ := refreshLeg_cert bounds run
  have writes := cert.1
  change MemStackOr u.b.sPre post (TypedKernelInvPfl.PflFoot
    (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) at writes
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    writes.weaken fun _ hx => dmp_foot_dirty u hx
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx u.b rfl frame
    (u.hnd 1) u.hM (u.szM ▸ Nat.le_refl _) u.wM
  obtain ⟨ins, buf⟩ := shapes u.rdM read
  exact tracked_laws_of_selected old new u.hM hm2
    (mktInsStepLaw_of_insSettleShape ins) (mktBufStepLaw_of_settleChargeRecord ins buf)
    (dmp_other_market_fields u frame old new live1) live1 live2 zero

/-- The compiled clearDeadLeg handler covers any tracked live market. -/
theorem compiled_clearDeadLeg_tracked_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨u, -, effect⟩ := clearDeadLeg_effect bounds run
  obtain ⟨v, -, -, -, -, cert⟩ := handleClearDeadLeg_core_spec w bounds run
  have writes := cert.1
  change MemStackOr u.b.sPre post (TypedKernelInvPfl.PflFoot
    (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) at writes
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    writes.weaken fun _ hx => dmp_foot_dirty u hx
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx u.b rfl frame
    (u.hnd 1) u.hM (u.szM ▸ Nat.le_refl _) u.wM
  obtain ⟨ins, buf⟩ := effect_shapes effect u.rdM read
  exact tracked_laws_of_selected old new u.hM hm2
    (mktInsStepLaw_of_insSettleShape ins) (mktBufStepLaw_of_settleChargeRecord ins buf)
    (dmp_other_market_fields u frame old new live1) live1 live2 zero

/-- The compiled claimResolved handler covers any tracked live market. -/
theorem compiled_claimResolved_tracked_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨u, idx, -, hi, res, bodyRun⟩ := claimResolved_prefix bounds run
  obtain ⟨v, cert⟩ := handleClaimResolved_cert w bounds run
  have writes := cert.1
  change MemStackOr u.b.sPre post (TypedKernelInvPfl.PflFoot
    (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) at writes
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    writes.weaken fun _ hx => dmp_foot_dirty u hx
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx u.b rfl frame
    (u.hnd 1) u.hM (u.szM ▸ Nat.le_refl _) u.wM
  have finish (zero : ResolvedFrontedZero u.oM) :
      MktInsStepLaw w.progId sg u.oM m2 ∧ MktBufStepLaw w.progId sg u.oM m2 := by
    have room : MathSpecs.StackRoom (u.b.sPreCpi hCpi) 8 :=
      TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi (k := 8) (by omega)
    have before := u.rdM.trans (dmp_mkt_mem (u.b.sPreCpi_mem hCpi) (u.b.dataPtr 1)).symm
    have status : (mktOf u.oM).status = STATUS_RESOLVED :=
      (congrArg Market.status u.rdM).trans res
    obtain ⟨ins, buf⟩ := claimResolved_body_records (m1 := u.oM) (m2 := m2)
      (s := u.b.sPreCpi hCpi) u.pf hi room before read status zero bodyRun
    exact ⟨mktInsStepLaw_of_any_core_liveOp .claimResolved ins,
      mktBufStepLaw_of_any_core_buf_liveOp .claimResolved buf⟩
  by_cases same : key = u.b.key 1
  · have before : u.oM = tracked1 := Option.some.inj (u.hM.symm.trans (same ▸ old))
    have after : m2 = tracked2 := Option.some.inj (hm2.symm.trans (same ▸ new))
    have laws := finish (before ▸ zero)
    rw [before, after] at laws
    exact ⟨laws.1, laws.2, resolvedFrontedZero_of_ins_law laws.1 live1 live2 zero⟩
  · exact ins_buf_laws_of_fields_eq (dmp_other_market_fields u frame old new live1 same) zero

/-- Wind-down preserves every other tracked market. -/
theorem compiled_startWindDown_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleStartWindDown ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .startWindDown) (by simp) run
  obtain ⟨b, active, -, ⟨m2, hm2, -, -, read⟩, others⟩ :=
    TypedSimpleSpecs.handleStartWindDown_spec bounds defaultRun
  rw [committed] at hm2
  have status : acctMktStatus m2 = STATUS_WINDDOWN := congrArg Market.status read
  have front : acctMktInsFronted m2 = acctMktInsFronted b.mktAcct := congrArg Market.insFronted read
  have cash : acctMktInsurance m2 = acctMktInsurance b.mktAcct := congrArg Market.insurance read
  have buffer : acctMktBuffer m2 = acctMktBuffer b.mktAcct := congrArg Market.buffer read
  have bps : acctMktMaxFrontBps m2 = acctMktMaxFrontBps b.mktAcct := congrArg Market.maxFrontBps read
  have insRecord : InsSettleShape b.mktAcct m2 := insSettleShape_flip active status
    (congrArg UInt64.toNat cash) (congrArg UInt64.toNat front) bps
  have bufRecord : CoreBufLiveOpRecord .startWindDown sg b.mktAcct m2 :=
    ⟨insRecord, 0, by rw [congrArg UInt64.toNat buffer, Nat.add_zero], Or.inr ⟨active, status⟩, bps⟩
  apply tracked_laws_of_selected old new b.mkt_some hm2
    (mktInsStepLaw_of_any_core_liveOp .startWindDown insRecord)
    (mktBufStepLaw_of_any_core_buf_liveOp .startWindDown bufRecord) _ live1 live2 zero
  intro other
  have unchanged := others key other (by simp [old])
  rw [committed, new] at unchanged
  have equal := Option.some.inj (unchanged.trans old)
  exact insBufFieldsEq_of_market_eq (congrArg (fun a : ChainAcct => Market.readBytes a.data) equal)

open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.SvmPeel LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.MathAuto
open Percolator.Core.Kernels.Specs

/-- The compiled trade handler covers arbitrary tracked live markets. -/
theorem compiled_trade_tracked_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleTrade ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨len, k, dex, market, left, right, body⟩ := TypedTradeWire3.handleTrade_core_spec w bounds run
  let b := fullBundle bounds w.progId
  have quad := FinancialTrade.owned_quad dex market left right
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨effect, -⟩ := FinancialTrade.trade_md w bounds run quad
  have memory : MemStackOr b.sPre post (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (TypedTradeWire3.dataSlots_wall dex market left right)
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx b rfl memory
    market.nd market.old market.fits market.wr
  have before := TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits
  change SettleEffect _ _ at effect
  rw [dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)] at effect
  obtain ⟨ins, buf⟩ := effect_shapes effect before.symm read
  apply tracked_laws_of_selected old new market.old hm2
    (mktInsStepLaw_of_insSettleShape ins) (mktBufStepLaw_of_settleChargeRecord ins buf) _ live1 live2 zero
  intro other
  have d := tracked_key_ne_of_size b old dex.is.2.1 live1 (by decide)
  have l := tracked_key_ne_of_size b old left.is.2.1 live1 (by decide)
  have r := tracked_key_ne_of_size b old right.is.2.1 live1 (by decide)
  have untouched := b.commitTx_untouched_of_memStackOr rfl
    (memory.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    (key := key) (fun i _ hit member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h | h | h
      · exact d (hit.symm.trans (congrArg b.key (Fin.ext h)))
      · exact other (hit.symm.trans (congrArg b.key (Fin.ext h)))
      · exact l (hit.symm.trans (congrArg b.key (Fin.ext h)))
      · exact r (hit.symm.trans (congrArg b.key (Fin.ext h)))) (by simp [old])
  rw [new] at untouched
  have equal := Option.some.inj (untouched.trans old)
  exact insBufFieldsEq_of_market_eq (congrArg (fun a : ChainAcct => Market.readBytes a.data) equal)

/-- The compiled resolveMarket handler covers arbitrary tracked live markets. -/
theorem compiled_resolveMarket_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .resolveMarket) (by simp) run
  have effect := TypedSimpleSpecs.resolveMarket_effect bounds defaultRun
  obtain ⟨v, d0, m0, -, hm0, -, status, -⟩ := effect.1
  obtain ⟨b, d, m, mid, hd, hm, dex, market, -, pf, writes, -, read, sweep⟩ := effect.2
  have same : m0 = m := Option.some.inj (hm0.symm.trans hm)
  subst m0
  have tail := sweepResolvedDust_frame pf sweep
  have touched : MemStackOr b.tx.sPre t (fun x =>
      inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
    (writes.weaken fun _ => Or.inr).trans_same (tail.weaken fun _ h =>
      h.imp (inFieldSpans_inSpan pf.vd (by decide)) (inFieldSpans_inSpan pf.vm (by decide)))
  have dirty : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0, 1]) := by
    apply touched.weaken
    intro x hx
    rcases hx with hx | hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 0) (by simp) hd dex.2.1 hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 1) (by simp) hm market.2.1 hx
  obtain ⟨m2, hm2, -, -, -, postRead⟩ := Market.readBytes_commitTx b.tx rfl dirty
    (b.allNonDup 1) hm (market.2.1 ▸ Nat.le_refl _) b.mkt_writable
  rw [committed] at hm2
  obtain ⟨ins, buf⟩ := resolution_sweep_records pf status read postRead sweep
  apply tracked_laws_of_selected old new hm hm2
    (mktInsStepLaw_of_any_core_liveOp (sg := sg) .resolveMarket ins)
    (mktBufStepLaw_of_any_core_buf_liveOp (sg := sg) .resolveMarket ⟨status, buf⟩) _ live1 live2 zero
  intro other
  have d := tracked_key_ne_of_size b.tx old
    (acctOrEmpty_eq_of_lookup hd ▸ dex.2.1) live1 (by decide)
  have untouched := b.tx.commitTx_untouched_of_memStackOr rfl
    (dirty.weaken fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots)
    (key := key) (fun i _ hit member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h
      · exact d (hit.symm.trans (congrArg b.tx.key (Fin.ext h)))
      · exact other (hit.symm.trans (congrArg b.tx.key (Fin.ext h)))) (by simp [old])
  rw [committed, new] at untouched
  have equal := Option.some.inj (untouched.trans old)
  exact insBufFieldsEq_of_market_eq (congrArg (fun a : ChainAcct => Market.readBytes a.data) equal)

open TypedCoreLiveOpsDischarge.FinancialTrade Core.TradeAndLiqOps
open LeanSVM.Math LeanSVM.CPI CpiInvokeAuto Classical

/-- Every matcher market and every other tracked live market obey both laws. -/
theorem compiled_tradeWithMatcher_tracked_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas signers sPost).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (_live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId signers tracked1 tracked2 ∧ MktBufStepLaw w.progId signers tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  have hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
    .ok () sPost := run
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix w.progId hCpi) ACC_MEM_LO
      (fullBundle hB w.progId).specs (UInt64.ofNat ix.size) := (fullBundle hB w.progId).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB w.progId).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [Core.Kernels.pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  generalize hkByte : (serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB w.progId
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  have hProg4Ne : b.key programSlot ≠ w.progId := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
    u64_arith
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  dsimp only [contextSlot] at h5Ge h5NW hMcSz
  have hMcOwnEq : mcAcct.owner = b.key programSlot := by
    rw [← show b.acct contextSlot = mcAcct from AgaveAuto.acctOrEmpty_eq_of_lookup hMcSome, ← hI5.2.2.1,
      ← b.lift_read_keyPtr hNd4]
    exact hkey_4
  rw [hSpLen] at hRun
  -- Middle: clock, request/context buffers, `prepMatcherOffersLoop_spec`, `matcherCall_spec`.
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, hBefC0, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup' (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB w.progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCpiWit, hCpiSp', hAfterMem, hAfterStack, hNotSpl⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) reqBuf
          (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
          .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) ∧
      b.key programSlot ≠ splTokenProgId := by
    rcases TypedTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      refine ⟨sAfter, hJp, Or.inl ⟨_, hBr⟩, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB w.progId (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (by
          rintro (hStk | ⟨j, hjM, _, _⟩)
          · omega
          · cases hjM)) (by assumption)
      exact matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega)
        (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
      exact matcherCall_spec programSlot contextSlot contextSlot contextSlot (Or.inl rfl) hNd4 hNd5 hPol
        (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
        hPrepMem hBr
  -- Tail: header validation, fresh context/args setup, settlement loop, frame lifting to `sPre`.
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, hStat, hSeq, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack, hSettleC1, hSettleC3,
    hSettleC4⟩ := op23_tail ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5]) :=
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans
      (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
  have h5DP : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  obtain ⟨hDOut, hP1Out, hP3Out, hMktsOut, hLoopMem, _, hImTrace⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64) (s := settlePre)
      (Nat.zero_le _) hk8Nat hMLen
      (by omega) (by omega) hMktHi
      (show (8 - 0) * 3368 ≤ _ by omega) (by omega)
      hSettleC1 hSettleC3 hSettleC4
      dex taker lp
      (fun j hj =>
        have ⟨_, _, market⟩ := hPrepMkts j (Nat.zero_le _) hj
        market) (fun j _ => hSettleMktArr j)
      hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  have same {j : Fin metas.length} {size : UInt64} {magic : UInt32} (o : Owned b j size magic) (hne : j.val ≠ 5) :
      AccMemUnchanged b.sPre settlePre (b.dataPtr j.val) size :=
    fun _ hx => (cleanSlotData _ hSettleMemPre o.nd (by simpa using hne) o.fits hx).symm
  have dv := owned_valid dex
  have hDPreEq := Dex.read_eq_of_mem_agree dv (same dex (show 0 ≠ 5 by decide))
  have mkts (j : Nat) (hj : j < k8.toUInt64.toNat) : Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET :=
    (hPrepMkts j (Nat.zero_le _) hj).2.2
  have loop := settleDelta b (i := 0) (k := k8.toUInt64) (s := settlePre) (Nat.zero_le _) hk8Nat hMLen
    (by omega) (by omega) hMktHi (show (8 - 0) * 3368 ≤ _ by omega) (by omega) hSettleC1 hSettleC3 hSettleC4
    dex taker lp mkts (fun j _ => hSettleMktArr j) hTail
  have sameM (j : Nat) (hj : j < k8.toUInt64.toNat) :
      Market.read settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) := by
    have ov := owned_valid (mkts j hj)
    have sm := same (mkts j hj) (show 6 + j ≠ 5 by omega)
    exact Market.read_eq_of_mem_agree ov sm
  have markets (j : Nat) (hj : j < k8.toUInt64.toNat) :
      ∃ m1 m2, c.accts (b.key ⟨6 + j, by omega⟩) = some m1 ∧
        (commitTx c metas signers sPost).accts (b.key ⟨6 + j, by omega⟩) = some m2 ∧
        InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 := by
    have market := mkts j hj
    have memory := hSettleMemPre.trans_union hLoopStack
    have hdr := hdr_unchanged_of_memStackOr_dirtyDataSlots b memory market.nd (by simp +arith)
    have rb := (TxCommitFrame.readback_of_header (b := b) ⟨market.nd, market.wr⟩ hdr).1
    have after := rb.readStruct (svm_codec Market) market.fits
    have before := TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits
    have effect := loop j hj
    change SettleEffect _ _ at effect
    rw [sameM j hj] at effect
    obtain ⟨ins, buf⟩ := effect_shapes effect before.symm after
    exact ⟨b.acct ⟨6 + j, by omega⟩, _, market.old, rb.lookup, ins, buf⟩
  by_cases hit : ∃ (j : Nat) (hj : j < k8.toUInt64.toNat), key = b.key ⟨6 + j, by omega⟩
  · obtain ⟨j, hj, same⟩ := hit
    obtain ⟨m1, m2, before, after, ins, buf⟩ := markets j hj
    have eq1 : m1 = tracked1 := Option.some.inj (before.symm.trans (same ▸ old))
    have eq2 : m2 = tracked2 := Option.some.inj (after.symm.trans (same ▸ new))
    rw [eq1, eq2] at ins buf
    exact ⟨mktInsStepLaw_of_insSettleShape ins, mktBufStepLaw_of_settleChargeRecord ins buf,
      resolvedFrontedZero_of_settleShape ins zero⟩
  · let dirty (k : Pubkey) : Prop :=
      (∃ (j : Nat) (hj : j < k8.toUInt64.toNat), k = b.key ⟨6 + j, by omega⟩) ∨
        ∃ a, c.accts k = some a ∧ ¬ isLiveMktAcct w.progId a
    have nonMkt {j : Fin metas.length} {sz : UInt64} {magic : UInt32}
        (o : Owned b j sz magic) (ne : sz.toNat ≠ MktOff.size.toNat) : dirty (b.key j) := by
      exact .inr ⟨b.acct j, o.old, fun live => ne (o.is.2.1.symm.trans live.2.1)⟩
    have avoid : SlotsAvoid c metas signers dirty
        (fun x => b.inDirtySlots [5] x ∨
          b.inDirtyDataSlots (0 :: 1 :: 3 :: (List.range k8.toUInt64.toNat).map (6 + ·)) x) := by
      apply SlotsAvoid.union
      · apply SlotsAvoid.of_dirtySlots
        intro i hi
        have eq : i = contextSlot := Fin.ext (List.mem_singleton.mp hi)
        subst i
        exact .inr ⟨mcAcct, hMcSome, fun live => hProg4Ne (hMcOwnEq.symm.trans live.1)⟩
      · apply SlotsAvoid.of_dirtyDataSlots
        intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with h | h | h | h
        · have eq : i = ⟨0, by omega⟩ := Fin.ext h
          rw [eq]
          exact nonMkt dex (by decide)
        · have eq : i = ⟨1, by omega⟩ := Fin.ext h
          rw [eq]
          exact nonMkt taker (by decide)
        · have eq : i = ⟨3, by omega⟩ := Fin.ext h
          rw [eq]
          exact nonMkt lp (by decide)
        · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
          exact .inl ⟨j, List.mem_range.mp hj, congrArg b.key (Fin.ext eq.symm)⟩
    have frame := accountFrame_of_avoid hB rfl (hSettleMemPre.trans_union hLoopStack) avoid
    have clean : ¬ dirty key := by
      rintro (affected | ⟨a, lookup, nonlive⟩)
      · exact hit affected
      · have eq : a = tracked1 := Option.some.inj (lookup.symm.trans old)
        exact nonlive (eq ▸ live1)
    obtain ⟨a, lookup, -, data, -⟩ := frame.present key tracked1 clean old
    have eq : a = tracked2 := Option.some.inj (lookup.symm.trans new)
    apply ins_buf_laws_of_fields_eq _ zero
    apply insBufFieldsEq_of_market_eq
    rw [← eq, data]

open Percolator.Core.Kernels
open TypedTradeWire2 TypedLiqMode1 TypedLiqPhases TypedLiqId TypedLiqEnv4 TypedKernelInvPfl
open TypedCoreLiveOpsDischarge.FinancialLiquidation

private theorem slotsAvoid_nat_data
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : TxSlotBundle c metas sg ix pid 7} {ds : List Nat} {dirty : Pubkey → Prop}
    (keys : ∀ j (hj : j < metas.length), j ∈ ds → dirty (metas[j]'hj).key) :
    SlotsAvoid c metas sg dirty (DirtyData b ds) := by
  intro j hj nd clean x hx hw
  have info := serializeTx_slot_info c metas sg ix pid b.hB hj nd
  have full := inSlotHeaderOrData_sub_inSlotFull info.2.1 hx
  have dsClean : j ∉ ds := fun mem => clean (keys j hj mem)
  exact slot_avoid b (ds0 := ds) (ds1 := []) hj nd nofun full (.inl dsClean) (.inl (.inl hw))

private theorem slotsAvoid_below_accounts
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (bounds : AgaveTxBounds c metas sg ix) (dirty : Pubkey → Prop) :
    SlotsAvoid c metas sg dirty (fun x => x.toNat < ACC_MEM_LO.toNat) := by
  intro j hj nd _ x hx low
  have info := serializeTx_slot_info c metas sg ix pid bounds hj nd
  have full := inSlotHeaderOrData_sub_inSlotFull info.2.1 hx
  exact Nat.not_lt_of_ge (Nat.le_trans info.1 full.1) low

/-- Compiled liquidation also frames every other live market. -/
theorem compiled_liquidate_tracked_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, i,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed⟩ := liq_prefix_state room0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts bounds hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, -, -, hi, -, -, -, input, loc, settle, refresh, steps, -,
    liqFee, feeIn, feeOut, feeStep, metadata, bound, -, feeRun, tail⟩ := parsed
  have active0 := FinancialLiquidation.liquidate_active unpack run
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ :=
    liquidation_accounts bounds hCpi unpack checks md pd
  have roomIn : MathSpecs.StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1)
    fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, -, act2⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have act : (Leg.read feeIn (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := by
    change (Leg.read feeIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).active ≠ 0
    rw [legs i hi]
    exact act2 ▸ active
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : MathSpecs.StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨feeDS, fee, FS⟩ := fee_stage P pf hnd inv policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have feeEq := FinancialLiquidation.fee_market_eq P pf hnd policy hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have feeEffect : FinancialTrade.FinancialEffect feeIn feeOut (b.dataPtr 0) (b.dataPtr 1) := by
    apply FinancialTrade.FinancialEffect.of_fields
    rw [feeEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have settlement : FinancialTrade.FinancialEffect sIn sSettle (b.dataPtr 0) (b.dataPtr 1) :=
    settle_effect pf hi cur (mode == 0) rfl rfl rfl rfl roomIn settle
  have balance := FinancialTrade.FinancialEffect.trans
    (FinancialTrade.FinancialEffect.trans
      (FinancialTrade.financial_stack pf input.1) settlement)
    (FinancialTrade.FinancialEffect.trans
      (FinancialTrade.financial_stack pf mem) feeEffect)
  have finish (ex : List Nat) (exSlots : ∀ j ∈ ex, j = 7)
      (tailMem : MemStackOr feeOut post (DirtyData b ([0, 1, 2] ++ ex)))
      (effect : FinancialTrade.FinancialEffect feeOut post (b.dataPtr 0) (b.dataPtr 1))
      (extra : ∀ j (hj : j < metas.length), j ∈ ex →
        (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat) :
      MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
        ResolvedFrontedZero tracked2 := by
    have hdr : AccMemUnchanged b.sPre post (b.slotPtr 1) 88 := by
      intro x hx
      have len1 : 1 < metas.length := Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen
      have pre := mem_clean FS.foot len1 (b.hNonDup 1 (hnd 1))
        (fun hit => by
          rcases FS.hdsS 1 hit with h | h
          all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx
      have last := mem_clean (ds1 := []) (tailMem.weaken fun _ => Or.inl ∘ Or.inl)
        len1 (b.hNonDup 1 (hnd 1)) nofun (Or.inr rfl) (Nat.le_add_right _ _) hx
      exact (last.trans pre).symm
    have rb := (TxCommitFrame.readback_of_header (b := b) ⟨hnd 1, P.wM⟩ hdr).1
    have read := rb.readStruct (svm_codec Market) (size_le P.hM P.szM)
    have total := FinancialTrade.FinancialEffect.trans balance effect
    change SettleEffect (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
      (Market.read post (b.dataPtr 1)) at total
    rw [dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)] at total
    obtain ⟨ins, buf⟩ := effect_shapes total P.rdM read
    apply tracked_laws_of_selected old new P.hM rb.lookup
      (mktInsStepLaw_of_insSettleShape ins) (mktBufStepLaw_of_settleChargeRecord ins buf) _ live1 live2 zero
    intro other
    have tailSlot (j : Fin 7) (hj : j = 3 ∨ j = 5) (x : Ptr)
        (hx : inSpanNat (b.slotPtr j.val) (88 + (b.acct j).data.size) x) : post.mem x = feeOut.mem x := by
      apply mem_clean (ds1 := []) (tailMem.weaken fun _ => Or.inl ∘ Or.inl)
        (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl ?_) (Nat.le_refl _) hx
      intro hit
      rcases List.mem_append.mp hit with hit | hit
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hj with rfl | rfl
        all_goals rcases hit with hit | hit | hit
        all_goals omega
      · have eq := exSlots j.val hit
        rcases hj with rfl | rfl
        all_goals omega
    by_cases tokenSlot : key = b.key 3 ∨ key = b.key 5
    · have kept (j : Fin 7) (hj : j = 3 ∨ j = 5) (same : key = b.key j) :=
        FinancialLiquidation.fee_token_slot_keep P pf hnd policy hi roomFee cert
          (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
          j hj tracked1 (same ▸ old) live1 (tailSlot j hj)
      rcases tokenSlot with same | same
      · obtain ⟨a, lookup, data⟩ := kept 3 (Or.inl rfl) same
        have equal : a = tracked2 := Option.some.inj (lookup.symm.trans (same ▸ new))
        apply insBufFieldsEq_of_market_eq
        rw [← equal, data]
      · obtain ⟨a, lookup, data⟩ := kept 5 (Or.inr rfl) same
        have equal : a = tracked2 := Option.some.inj (lookup.symm.trans (same ▸ new))
        apply insBufFieldsEq_of_market_eq
        rw [← equal, data]
    let dirty (k : Pubkey) : Prop :=
      (k = b.key 1 ∨ ∃ a, c.accts k = some a ∧ ¬ isLiveMktAcct w.progId a) ∨ k = b.key 3 ∨ k = b.key 5
    have notMkt (j : Nat) (hj : j < metas.length) {sz : Nat}
        (size : (c.acctOrEmpty (metas[j]'hj).key).data.size = sz)
        (different : sz ≠ MktOff.size.toNat) (positive : 0 < sz) : dirty (metas[j]'hj).key := by
      obtain ⟨a, lookup⟩ : ∃ a, c.accts (metas[j]'hj).key = some a := by
        apply Option.ne_none_iff_exists'.mp
        intro missing
        simp only [Chain.acctOrEmpty, missing] at size
        have zero : sz = 0 := size.symm
        omega
      exact .inl (.inr ⟨a, lookup, fun live => different
        ((acctOrEmpty_eq_of_lookup lookup ▸ size).symm.trans live.2.1)⟩)
    have dataKeys (j : Nat) (hj : j < metas.length) (member : j ∈ [0, 1, 2] ++ ex) :
        dirty (metas[j]'hj).key := by
      rcases List.mem_append.mp member with member | member
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · exact notMkt 0 hj (acctOrEmpty_eq_of_lookup P.hD ▸ P.szD) (by decide) (by decide)
        · exact .inl (.inl rfl)
        · exact notMkt 2 hj (acctOrEmpty_eq_of_lookup P.hP ▸ P.szP) (by decide) (by decide)
      · exact notMkt j hj (extra j hj member) (by decide) (by decide)
    have dataAvoid := slotsAvoid_nat_data (b := b) dataKeys
    have initialAvoid : SlotsAvoid c metas sg dirty (DirtyData b [0, 1, 2]) :=
      slotsAvoid_nat_data fun j hj member => dataKeys j hj (List.mem_append_left ex member)
    have feeAvoid : SlotsAvoid c metas sg dirty (b.inDirtySlots feeDS) := by
      apply SlotsAvoid.of_dirtySlots
      intro j member
      rcases FS.hdsS j.val member with eq | eq
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext eq)))
      · exact Or.inr (Or.inr (congrArg b.key (Fin.ext eq)))
    have avoidance := ((initialAvoid.union feeAvoid).union
      (slotsAvoid_below_accounts (pid := w.progId) bounds dirty)).union dataAvoid
    have frame := accountFrame_of_avoid bounds (b.sPreCpi_mem hCpi) (FS.foot.trans_union tailMem) avoidance
    have clean : ¬ dirty key := by
      rintro ((selected | ⟨a, lookup, nonlive⟩) | source | dest)
      · exact other selected
      · have equal : a = tracked1 := Option.some.inj (lookup.symm.trans old)
        exact nonlive (equal ▸ live1)
      · exact tokenSlot (Or.inl source)
      · exact tokenSlot (Or.inr dest)
    obtain ⟨a, lookup, -, data, -⟩ := frame.present key tracked1 clean old
    have equal : a = tracked2 := Option.some.inj (lookup.symm.trans new)
    apply insBufFieldsEq_of_market_eq
    rw [← equal, data]
  by_cases mode1 : mode = 1
  · subst mode
    obtain ⟨nine, lq, lo, cursor, -, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have feeHdr : AccMemUnchanged b.sPre feeOut (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean FS.foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
        (fun hit => by
          rcases FS.hdsS 0 hit with h | h
          all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr).1 num nine pf (size_le P.hD P.szD)
        (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    obtain ⟨oQ, oldQ, typedQ, -, -⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨out, -⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victim {x : Ptr} (hit : TypedKernelInvPfl.PflFoot
        (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
      exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
    have tailMem : MemStackOr feeOut post (DirtyData b ([0, 1, 2] ++ [7])) :=
      out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
        h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ))
    exact finish [7] (fun _ => List.mem_singleton.mp) tailMem
      (FinancialLiquidation.mode1_effect pf hi ts.frame FS.room rest)
      (fun j hj member => by
        have eq : j = 7 := List.mem_singleton.mp member
        subst j
        exact acctOrEmpty_eq_of_lookup oldQ ▸ zQ)
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
    obtain ⟨ident, -, frame, -, -⟩ := mode0_id_frame_gsum pf hi side _ cur
      (FS.room.mono (by omega)) tail
    have live : (Market.read feeOut (b.dataPtr 1)).status = STATUS_ACTIVE ∨
        (Market.read feeOut (b.dataPtr 1)).status = STATUS_WINDDOWN := by
      obtain ⟨⟨R, A, -, -, status, -⟩, -⟩ := balance
      rcases status with same | flip
      · exact Or.inl (same.trans active0)
      · exact Or.inr flip.2
    exact finish [] nofun (frame.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit))
      (FinancialLiquidation.mode0_effect pf hi side _ cur
        (FS.room.mono (by omega)) live tail) (fun _ _ member => nomatch member)

/-- All 21 compiled handlers satisfy both laws for every tracked live market.
No Core financial record or buffer execution certificate is a premise. -/
theorem compiled_core_liveOp_tracked_market_ins_buf_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} (trackedKey : Pubkey) {m1 m2 : ChainAcct}
    (op : LiveOp) (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope op metas)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    (old : c.accts trackedKey = some m1)
    (new : (commitTx c metas sg post).accts trackedKey = some m2)
    (live1 : isLiveMktAcct w.progId m1) (live2 : isLiveMktAcct w.progId m2)
    (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  cases op with
  | initDex =>
    exact compiled_frame_tracked_market_ins_buf_laws trackedKey .initDex (by simp)
      bounds policy h22 w.hProgNe2022 run old new live1 live2 zero
  | createMarket =>
    exact compiled_frame_tracked_market_ins_buf_laws trackedKey .createMarket (by simp)
      bounds policy h22 w.hProgNe2022 run old new live1 live2 zero
  | updateOracle =>
    exact compiled_frame_tracked_market_ins_buf_laws trackedKey .updateOracle (by simp)
      bounds policy h22 w.hProgNe2022 run old new live1 live2 zero
  | initPortfolio =>
    exact compiled_frame_tracked_market_ins_buf_laws trackedKey .initPortfolio (by simp)
      bounds policy h22 w.hProgNe2022 run old new live1 live2 zero
  | depositCollateral =>
    exact compiled_frame_tracked_market_ins_buf_laws trackedKey .depositCollateral (by simp)
      bounds policy h22 w.hProgNe2022 run old new live1 live2 zero
  | withdrawCollateral =>
    exact compiled_frame_tracked_market_ins_buf_laws trackedKey .withdrawCollateral (by simp)
      bounds policy h22 w.hProgNe2022 run old new live1 live2 zero
  | depositInsurance =>
    exact compiled_depositInsurance_tracked_laws bounds policy w.hProgNe2022 run old new live1 live2 zero
  | withdrawInsurance =>
    exact compiled_withdrawInsurance_tracked_laws bounds policy w.hProgNe2022 run old new live1 live2 zero
  | refreshLeg =>
    exact compiled_refreshLeg_tracked_laws bounds run old new live1 live2 zero
  | trade =>
    exact compiled_trade_tracked_laws w bounds run old new live1 live2 zero
  | liquidate =>
    exact compiled_liquidate_tracked_laws w bounds inv policy h22 signer scope run old new live1 live2 zero
  | clearDeadLeg =>
    exact compiled_clearDeadLeg_tracked_laws w bounds run old new live1 live2 zero
  | startWindDown =>
    exact compiled_startWindDown_tracked_laws bounds run old new live1 live2 zero
  | resolveMarket =>
    exact compiled_resolveMarket_tracked_laws bounds run old new live1 live2 zero
  | claimResolved =>
    exact compiled_claimResolved_tracked_laws w bounds run old new live1 live2 zero
  | closeAccount =>
    exact compiled_frame_tracked_market_ins_buf_laws trackedKey .closeAccount (by simp)
      bounds policy h22 w.hProgNe2022 run old new live1 live2 zero
  | claimReward =>
    exact compiled_frame_tracked_market_ins_buf_laws trackedKey .claimReward (by simp)
      bounds policy h22 w.hProgNe2022 run old new live1 live2 zero
  | setPortfolioMatcher =>
    exact compiled_frame_tracked_market_ins_buf_laws trackedKey .setPortfolioMatcher (by simp)
      bounds policy h22 w.hProgNe2022 run old new live1 live2 zero
  | tradeWithMatcher =>
    exact compiled_tradeWithMatcher_tracked_laws w bounds policy run old new live1 live2 zero
  | depositBuffer =>
    exact compiled_depositBuffer_tracked_laws bounds policy w.hProgNe2022 run old new live1 live2 zero
  | withdrawBuffer =>
    exact compiled_withdrawBuffer_tracked_laws bounds policy w.hProgNe2022 run old new live1 live2 zero

open InsuranceModule LeanSVM.Verify.MathSpecs

/-- Existing kind-one shares receive the compiled floor-priced mint without dilution. -/
theorem compiled_bufferDeposit_fair {input : Ptr} {s s' : SvmState}
    (room : 672 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (kind : peekPoolKind input s = .ok 1 s) (run : handleDeposit input s = .ok () s') :
    ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
      (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
          a.tokenProgram a.core → s.linkedCalleeProgs = [] →
        CoreBufDepositCpiContract (accKey s a.core) s.cpiHandler →
        (s'.readU64 (a.market.dataPtr + MktOff.buffer)).toNat =
          (s.readU64 (a.market.dataPtr + MktOff.buffer)).toNat + (s.readU64 (a.ix.ptr + 1)).toNat ∧
        (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat ≤
          (s'.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat ∧
        (0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat →
          (s.readU64 (a.market.dataPtr + MktOff.buffer)).toNat *
              (s'.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat ≤
            ((s.readU64 (a.market.dataPtr + MktOff.buffer)).toNat +
              (s.readU64 (a.ix.ptr + 1)).toNat) *
                (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)) := by
  replace run := runOfPoolKind (g := handleDepositK) kind run
  unfold InsuranceModule.handleDepositK at run
  svm_symexec run using [InsuranceModule.requireNonDup, checkInsPool]
  replace run := peel_optLoad run
  svm_symexec run using [depositNav, requireMarketId]
  generalize mintTail : (fun x : UInt64 × UInt64 =>
    (match x with | (m, n) => _ : SolanaM Unit)) = afterMint at run
  obtain ⟨minted, newTotSh, s2, hst2, hcp2, hFr2, hGrow, hFair, h⟩ :
      ∃ (minted newTotal : UInt64) (u : SvmState),
        MathSpecs.StackStep s u 8 ∧ CfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧
        (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat ≤ newTotal.toNat ∧
        (0 < (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat →
          (s.readU64 ((AccountView.dataPtr mkt) + MktOff.buffer)).toNat * newTotal.toNat ≤
            ((s.readU64 ((AccountView.dataPtr mkt) + MktOff.buffer)).toNat + (s.readU64 (ix.ptr + 1)).toNat) *
              (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat) ∧
        afterMint (minted, newTotal) u = .ok () s' := by
    have room8 : MathSpecs.StackRoom s 8 := ⟨by omega, hi⟩
    svm_symexec +split run
    · exact ⟨_, _, s, MathSpecs.StackStep.refl _ _, ⟨rfl, rfl⟩, SymExec.SymFrame.refl _ _,
        by rw [hc]
           exact Nat.zero_le _, by simp only [hc, UInt64.toNat_zero, Nat.lt_irrefl, false_implies], run⟩
    · obtain ⟨_, price, bound, _, step, _, _⟩ := mulDiv64_full_spec _ _ _ _ _ _ room8 hmulDiv
      refine ⟨_, _, s₁, step,
        ⟨(mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2,
          LinkPres.mulDiv _ _ _ _ _ _ hmulDiv⟩,
        SymExec.SymFrame.of_mulDiv64 room8.1 hmulDiv,
        by rw [u64_add_toNat_noWrap hadd]
           omega, ?_, run⟩
      intro positive
      rw [u64_add_toNat_noWrap hadd]
      have priceBound := bound
      rw [Nat.mul_add, Nat.add_mul]
      exact Nat.add_le_add_left (by simpa only [Nat.mul_comm] using priceBound) _
  rw [← mintTail] at h
  svm_symexec h
  generalize receiptTail : (loadU64 (AccountView.dataPtr receipt) InsRecOff.shares >>= _) = afterReceipt at h
  obtain ⟨sm, hsm, hcpm, hSig, hRec, h⟩ : ∃ sm : SvmState, MathSpecs.StackStep s2 sm 0 ∧ CfgEq s2 sm ∧
      (s2.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 →
        s2.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
        SymExec.SymFrame (inSpan (AccountView.dataPtr receipt) InsRecOff.size) s2 sm ∧
        sm.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
          (if s2.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
           else s2.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) ∧
        sm.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares) =
          (if s2.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
           else s2.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares))) ∧
      afterReceipt sm = .ok () s' := by
    svm_symexec +split h
    · have hz : CfgEq s2 s2₄ :=
        ⟨(pubkeyCopy_meta hcopy_1).1.trans ((pubkeyCopy_meta hcopy).1.trans
        ((congrArg SvmState.cpiHandler hs2₂).trans ((zeroWords_metaPres _ _ _).cpiHandler (s' := s2₁) hzero))),
        (pubkeyCopy_link hcopy_1).trans ((pubkeyCopy_link hcopy).trans
          ((congrArg SvmState.linkedCalleeProgs hs2₂).trans (LinkPres.zeroWords _ _ _ s2 () s2₁ hzero)))⟩
      refine ⟨s2₄, hstack, hz, fun _ => hreq_24, fun hv => ?_, h⟩
      have v : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := hv
      have hzs := (zeroWords_spec _ _ s2 s2₁ hv.2 hzero).2.2.2.2.2.2.2.2.1
      simp only [hc, ↓reduceIte]
      exact ⟨by svm_frame_close,
        (show s2₄.readU64 _ = s2₁.readU64 _ by svm_frame_close).trans (hzs InsRecOff.shares (by decide)),
        (show s2₄.readU64 _ = s2₁.readU64 _ by svm_frame_close).trans (hzs InsRecOff.minShares (by decide))⟩
    · exact ⟨s2, .refl _ _, ⟨rfl, rfl⟩, fun h0 => absurd h0 hc, fun _ => ⟨SymExec.SymFrame.refl _ _, by simp [hc]⟩, h⟩
  rw [← receiptTail] at h
  have hIx9 : 9 ≤ ix.len.toNat := hreq.2.elim (fun h9 => h9 ▸ by decide)
    (fun h17 => Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp h17))
  refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
    ⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, hIx9, hcursor, hcursor_1, hcursor_2,
      hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩, ?_⟩
  intro hL hLink hCore
  have hSpm : MathSpecs.StackRoom sm 657 := (hst2.trans hsm).room_after ⟨by omega, hi⟩
  obtain ⟨vP, vR, marketSpan⟩ := LiquidityLayout.spans hL
  obtain ⟨hF3, _, _⟩ := hRec vR
  have d := hL.poolRecDisj
  svm_symexec h using [ins_clock, peel_accs7_alloc]
  have hS0 : sm₈.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = newTotSh := by
    svm_frame_close
  obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, hs'⟩ := SvmStep.ok.inj hLog
  have hMS8 : MemStackOr s sm₈ (moduleWrites pool receipt) := by
    change MemStackOr s sm₈ (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
      inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x)
    svm_frame_close
  obtain ⟨hL', e1, headers, market⟩ := LiquidityLayout.transport hL hMS8
    (fun _ h => h) (fun _ h => Or.inr h) (by simp) (by simp)
  have mh := headers mkt (by simp)
  obtain ⟨lo7, hi7⟩ := hstack.room_after (need := 617) hSpm
  have ecp : CfgEq s sm₇ := by
    change sm₇.cpiHandler = s.cpiHandler ∧ sm₇.linkedCalleeProgs = s.linkedCalleeProgs
    simp only [hsm₇, hsm₆, hsm₅, hsm₄, hsm₃, hsm₂, writeU64_cpi, writeU32_cpi,
      writeU64_link, writeU32_link]
    exact ⟨hgetClockSlot.1.trans (hcpm.1.trans hcp2.1),
      hgetClockSlot.2.trans (hcpm.2.trans hcp2.2)⟩
  have hLink8 : sm₈.linkedCalleeProgs = [] := hstackAlloc_1.2.trans (ecp.2.trans hLink)
  obtain ⟨hNW2, hI, _, _, hP, _⟩ := cpiDepositBuffer_ok (by omega) (by omega) hLink8 hstackAlloc_3
    (mh.owner.trans (hreq_16.trans e1.symm)) (mh.dataLen ▸ hreq_17) hL'
    (e1 ▸ hstackAlloc_1.1 ▸ ecp.1 ▸ hCore) hCpi
  have logEq := readsOfMemEq (show s'.mem = sCpi.mem from (congrArg SvmState.mem hs').symm)
  rw [← market.readU64 (off := MktOff.buffer) marketSpan (by decide)] at hNW2 hI
  exact ⟨(congrArg UInt64.toNat (((logEq _).1).trans hI)).trans (u64_add_toNat_noWrap hNW2),
    (congrArg UInt64.toNat (((logEq _).1).trans (hP.trans hS0))).symm ▸ hGrow,
    (congrArg UInt64.toNat (((logEq _).1).trans (hP.trans hS0))).symm ▸ hFair⟩

/-- The InsuranceModule projection reads cash, fronting, exact shares and resolution status. -/
def moduleInsState (s : SvmState) (market pool : AccountView) : Nat × Nat × Nat × Bool :=
  ((s.readU64 (market.dataPtr + MktOff.insurance)).toNat,
    (s.readU64 (market.dataPtr + MktOff.insFronted)).toNat,
    (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat,
    decide (s.readU8 (market.dataPtr + MktOff.status) = STATUS_RESOLVED))

/-- Compiled kind-zero module operations, including delayed withdrawal claims. -/
inductive PoolInsuranceStep (percProgId poolKey trackedKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts} (room : 672 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleDeposit input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (marketKey : accKey s a.market = trackedKey)
      (init : 0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = []) (contract : CoreInsDepositCpiContract percProgId s.cpiHandler) :
      PoolInsuranceStep percProgId poolKey trackedKey maxFrontBps
        (moduleInsState s a.market a.pool) (moduleInsState s' a.market a.pool)
  | modWithdraw {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts} (room : 888 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleWithdraw input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (marketKey : accKey s a.market = trackedKey)
      (own : accOwner s a.market = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (a.market.dataPtr + MktOff.marketId) = s.readU64 (a.pool.dataPtr + InsPoolOff.marketId))
      (burn : (s.readU64 (a.ix.ptr + 1)).toNat < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = []) (contract : CoreInsWithdrawCpiContract percProgId s.cpiHandler) :
      PoolInsuranceStep percProgId poolKey trackedKey maxFrontBps
        (moduleInsState s a.market a.pool) (moduleInsState s' a.market a.pool)

/-- Module execution refines to the exact insurance trace and never changes fronting. -/
theorem poolInsuranceStep_refines {pid pool key : Pubkey} {cap : Nat} {a b : Nat × Nat × Nat × Bool}
    (step : PoolInsuranceStep pid pool key cap a b) : InsPoolTrace cap a b ∧ b.2.1 = a.2.1 := by
  cases step with
  | @modDeposit input s post a room hi kind run parse _ core _ init layout link contract =>
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, ref⟩ := compiled_insDeposit_refines_insPoolStep room hi kind run
    cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    have facts := ref layout link contract
    obtain ⟨_, _, _, _, front, _, _, _, _, _, hM⟩ := facts
    exact ⟨.single ((hM.resolve_left fun h => absurd h.1 (Nat.ne_of_gt init)).2.2.2.2.2.1 cap), front⟩
  | @modWithdraw input s post a room hi kind run parse _ core _ own len magic mktId burn layout link contract =>
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, _, _, ref⟩ := compiled_insWithdraw_refines_insPoolStep room hi kind run
    cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, facts⟩ := ref own len magic mktId layout link contract
    exact ⟨.single ((facts.2.2.2.2.2.2.2.2.2.2.2.2.2 burn).1 cap), facts.2.2.2.2.2.2.2.2.1⟩

/-- Compiled kind-one deposits and exact-share withdrawals, including queued claims. -/
inductive PoolBufferStep (percProgId poolKey trackedKey : Pubkey) : BufferState → BufferState → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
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
      (contract : CoreBufDepositCpiContract percProgId s.cpiHandler)
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat) :
      PoolBufferStep percProgId poolKey trackedKey a
        (moduleBufPost s' v.pool v.market (s.readU64 (v.ix.ptr + 1)).toNat 0 a)
  | modWithdraw {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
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
      (contract : CoreBufWithdrawCpiContract percProgId s.cpiHandler)
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (retain : (s.readU64 (v.ix.ptr + 1)).toNat < a.totalShares) :
      PoolBufferStep percProgId poolKey trackedKey a
        (moduleBufPost s' v.pool v.market 0
          (a.cash - (s'.readU64 (v.market.dataPtr + MktOff.buffer)).toNat) a)

/-- A compiled module buffer step has fair NAV and preserves its charge counter. -/
theorem poolBufferStep_refines {pid pool key : Pubkey} {a b : BufferState}
    (step : PoolBufferStep pid pool key a b) (positive : 0 < a.totalShares) :
    BufferTrace a b ∧ 0 < b.totalShares ∧
      a.cash * b.totalShares ≤ b.cash * a.totalShares ∧ b.cumCharged = a.cumCharged := by
  cases step with
  | @modDeposit input s post v a dispatch room hi kind run parse poolEq core _ own layout link contract cash shares =>
    have combined : CombinedBufStep pid pool a
        (moduleBufPost post v.pool v.market (s.readU64 (v.ix.ptr + 1)).toNat 0 a) :=
      .modDeposit dispatch room hi kind run parse poolEq core own layout link contract cash shares
    obtain ⟨w, parsed, facts⟩ := compiled_bufferDeposit_fair room hi kind run
    cases parse.unique parsed
    subst core
    obtain ⟨hCash, hShares, fair⟩ := facts layout link contract
    refine ⟨combinedBufStep_refines_bufferTrace combined, ?_, ?_, rfl⟩
    · dsimp only [moduleBufPost]
      omega
    · dsimp only [moduleBufPost]
      rw [hCash, ← cash]
      rw [← shares, ← cash] at fair
      exact fair positive
  | @modWithdraw input s post v a dispatch room hi kind run parse poolEq core _ own len magic mktId
      layout link contract cash shares retain =>
    have combined : CombinedBufStep pid pool a
        (moduleBufPost post v.pool v.market 0
          (a.cash - (post.readU64 (v.market.dataPtr + MktOff.buffer)).toNat) a) :=
      .modWithdraw dispatch room hi kind run parse poolEq core own len magic mktId
        layout link contract cash shares
    obtain ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid, hp, hn, hl,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _, _, _, ref⟩ :=
      (compiled_buffer_pool_withdraw_cpi_op25 room hi kind run).1
    cases parse.unique (a := v) (b := ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    dsimp only at cash shares
    obtain ⟨payout, facts⟩ := ref own len magic mktId layout link contract
    obtain ⟨_, hb, hr, hS, _, price, pay, hcash, _, hshares, _⟩ := facts
    dsimp only at retain
    have burn : (s.readU64 (ix.ptr + 1)).toNat ≤ a.totalShares := by omega
    have prop : payout.toNat * a.totalShares ≤ (s.readU64 (ix.ptr + 1)).toNat * a.cash := by
      rw [shares, cash]
      exact Nat.le_trans (Nat.mul_le_mul_right _ price.1) (Nat.div_mul_le_self _ _)
    have funded : payout.toNat ≤ a.cash := by omega
    refine ⟨combinedBufStep_refines_bufferTrace combined, ?_, ?_, rfl⟩
    · dsimp only [moduleBufPost]
      rw [hshares, ← shares]
      omega
    · dsimp only [moduleBufPost]
      rw [hshares, hcash, ← cash, ← shares]
      exact bufferTrace_withdraw_nav_monotone (.refl a)
        (.withdraw _ _ burn funded prop) _ _ burn funded prop

/-- A tracked compiled execution contains only transaction and account evidence. -/
structure CompiledMarketRun (w : TypedWorld) (key : Pubkey) (m1 m2 : ChainAcct) where
  chain : Chain
  metas : List TxAccMeta
  signers : List Pubkey
  ix : ByteArray
  cpi : VerifyCpiHandler
  post : SvmState
  op : LiveOp
  bounds : AgaveTxBounds chain metas signers ix
  inv : w.Inv chain
  policy : CpiPolicyAgave w.progId cpi
  token2022 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi
  signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers
  scope : w.VaultSeedScope op metas
  run : op.handler ACC_MEM_LO (serializeTxWithCpi chain metas signers ix w.progId cpi) = .ok () post
  old : chain.accts key = some m1
  new : (commitTx chain metas signers post).accts key = some m2
  live1 : isLiveMktAcct w.progId m1
  live2 : isLiveMktAcct w.progId m2

/-- Both pools track the same market, with independent share ledgers. -/
structure PoolNavState where
  market : ChainAcct
  insuranceShares : Nat
  buffer : BufferState

/-- The kind-zero accounting projection uses all existing shares. -/
def PoolNavState.insurance (a : PoolNavState) : Nat × Nat × Nat × Bool :=
  ((acctMktInsurance a.market).toNat, (acctMktInsFronted a.market).toNat, a.insuranceShares,
    decide (acctMktStatus a.market = STATUS_RESOLVED))

/-- The node invariant binds the buffer ledger to the actual market cash. -/
def PoolNavState.Good (a : PoolNavState) : Prop :=
  ResolvedFrontedZero a.market ∧ a.buffer.cash = (acctMktBuffer a.market).toNat ∧
    0 < a.insuranceShares ∧ 0 < a.buffer.totalShares

/-- Interleaving uses compiled unsigned Core executions and compiled pool-side executions.
A module's unaffected ledger is linked explicitly to the same endpoint market. -/
inductive CompiledCorePoolStep (w : TypedWorld) (key insPool bufPool : Pubkey) (cap : Nat) :
    PoolNavState → PoolNavState → Prop
  | core {a b : PoolNavState} (execution : CompiledMarketRun w key a.market b.market)
      (authority : acctMktInsuranceAuth a.market = insPool) (nonzero : insPool ≠ Pubkey.zero)
      (unsigned : insPool ∉ execution.signers)
      (bufferAuthority : acctMktBufferAuth a.market = bufPool) (bufferNonzero : bufPool ≠ Pubkey.zero)
      (bufferUnsigned : bufPool ∉ execution.signers)
      (bps : (acctMktMaxFrontBps a.market).toNat = cap)
      (shares : b.insuranceShares = a.insuranceShares)
      (buffer : b.buffer = bufferLawPost a.buffer (acctMktBuffer b.market).toNat) :
      CompiledCorePoolStep w key insPool bufPool cap a b
  | insuranceModule {a b : PoolNavState}
      (execution : PoolInsuranceStep w.progId insPool key cap a.insurance b.insurance)
      (buffer : b.buffer = a.buffer)
      (cash : b.buffer.cash = (acctMktBuffer b.market).toNat) :
      CompiledCorePoolStep w key insPool bufPool cap a b
  | bufferModule {a b : PoolNavState} (execution : PoolBufferStep w.progId bufPool key a.buffer b.buffer)
      (insurance : b.insurance = a.insurance)
      (cash : b.buffer.cash = (acctMktBuffer b.market).toNat) :
      CompiledCorePoolStep w key insPool bufPool cap a b

/-- Every edge is retained in the trace, so the theorem can quantify over every intermediate market. -/
inductive CompiledCorePoolTrace (w : TypedWorld) (key insPool bufPool : Pubkey) (cap : Nat) :
    PoolNavState → List (PoolNavState × PoolNavState) → PoolNavState → Prop
  | refl (a : PoolNavState) : CompiledCorePoolTrace w key insPool bufPool cap a [] a
  | snoc {a b c : PoolNavState} {log : List (PoolNavState × PoolNavState)}
      (trace : CompiledCorePoolTrace w key insPool bufPool cap a log b)
      (step : CompiledCorePoolStep w key insPool bufPool cap b c) :
      CompiledCorePoolTrace w key insPool bufPool cap a (log ++ [(b, c)]) c

/-- A single insurance accounting step preserves arbitrary positive shares. -/
theorem insPoolStep_positive {cap : Nat} {a b : Nat × Nat × Nat × Bool}
    (step : InsPoolStep cap a b) (positive : 0 < a.2.2.1) : 0 < b.2.2.1 := by
  cases step
  all_goals first
    | exact positive
    | exact Nat.sub_pos_of_lt (by assumption)
    | exact Nat.lt_of_lt_of_le positive (Nat.le_add_right _ _)

/-- Exact insurance traces preserve positive shares across resolution as well. -/
theorem insPoolTrace_positive {cap : Nat} {a b : Nat × Nat × Nat × Bool}
    (trace : InsPoolTrace cap a b) (positive : 0 < a.2.2.1) : 0 < b.2.2.1 := by
  induction trace with
  | refl => exact positive
  | snoc trace step ih => exact insPoolStep_positive step ih

private theorem insurance_view_zero {a b : PoolNavState} {cap : Nat}
    (trace : InsPoolTrace cap a.insurance b.insurance) (zero : ResolvedFrontedZero a.market) :
    ResolvedFrontedZero b.market := by
  intro resolved
  have initial : a.insurance.2.2.2 = true → a.insurance.2.1 = 0 := by
    intro status
    exact congrArg UInt64.toNat (zero (of_decide_eq_true status))
  have final := insPoolTrace_res_implies_f_zero trace initial (decide_eq_true resolved)
  exact UInt64.toNat_inj.mp final

/-- Each edge has exact loss accounting, fair non-charge buffer NAV, and the Core fronting-event cap. -/
def PoolNavEdgeFacts (cap : Nat) (a b : PoolNavState) : Prop :=
  InsPoolTrace cap a.insurance b.insurance ∧ BufferTrace a.buffer b.buffer ∧
    (b.buffer.cumCharged = a.buffer.cumCharged →
      a.buffer.cash * b.buffer.totalShares ≤ b.buffer.cash * a.buffer.totalShares) ∧
    ((acctMktInsFronted a.market).toNat < (acctMktInsFronted b.market).toNat →
      (acctMktInsFronted b.market).toNat * 10000 ≤
        ((acctMktInsurance b.market).toNat + (acctMktInsFronted b.market).toNat) * cap)

/-- All financial evidence on a Core edge is derived from its actual compiled execution. -/
theorem compiledCorePoolStep_facts
    {w : TypedWorld} {key insPool bufPool : Pubkey} {cap : Nat} {a b : PoolNavState}
    (step : CompiledCorePoolStep w key insPool bufPool cap a b) (good : a.Good) :
    b.Good ∧ PoolNavEdgeFacts cap a b := by
  obtain ⟨zero, cash, positive, bufferPositive⟩ := good
  cases step with
  | core e authority nonzero unsigned bufferAuthority bufferNonzero bufferUnsigned bps shares buffer =>
    obtain ⟨ins, buf, zero2⟩ := compiled_core_liveOp_tracked_market_ins_buf_laws w key e.op
      e.bounds e.inv e.policy e.token2022 e.signer e.scope e.run e.old e.new e.live1 e.live2 zero
    have result := unsigned_insurance_law_endpoints a.insuranceShares ins e.live1 e.live2
      authority nonzero unsigned zero
    have insurance : InsPoolTrace cap a.insurance b.insurance := by
      simpa only [PoolNavState.insurance, shares, bps] using result.2.1
    have accounting := buffer_law_accounting a.buffer b.market
    refine ⟨⟨zero2, ?_, shares ▸ positive, ?_⟩, insurance, ?_, ?_, ?_⟩
    · rw [buffer]
      rfl
    · rw [buffer]
      exact bufferPositive
    · rw [buffer]
      exact accounting.1
    · intro noCharge
      rw [buffer] at noCharge ⊢
      have increase : a.buffer.cash ≤ (acctMktBuffer b.market).toNat := by
        dsimp only [bufferLawPost] at noCharge
        omega
      exact Nat.mul_le_mul_right a.buffer.totalShares increase
    · simpa only [bps] using result.2.2.2
  | insuranceModule execution buffer endpoint =>
    obtain ⟨insurance, front⟩ := poolInsuranceStep_refines execution
    have zero2 := insurance_view_zero insurance zero
    have sharesPositive := insPoolTrace_positive insurance positive
    refine ⟨⟨zero2, endpoint, sharesPositive, buffer ▸ bufferPositive⟩,
      insurance, ?_, ?_, ?_⟩
    · rw [buffer]
      exact .refl _
    · intro _
      rw [buffer]
      exact Nat.le_refl _
    · intro increase
      change (acctMktInsFronted b.market).toNat = (acctMktInsFronted a.market).toNat at front
      omega
  | bufferModule execution insurance endpoint =>
    have insTrace : InsPoolTrace cap a.insurance b.insurance := by
      rw [insurance]
      exact .refl _
    obtain ⟨bufferTrace, bufferPositive2, fair, -⟩ := poolBufferStep_refines execution bufferPositive
    refine ⟨⟨insurance_view_zero insTrace zero, endpoint,
      insPoolTrace_positive insTrace positive, bufferPositive2⟩, insTrace, bufferTrace, fun _ => fair, ?_⟩
    intro increase
    have front := congrArg (fun p : Nat × Nat × Nat × Bool => p.2.1) insurance
    change (acctMktInsFronted b.market).toNat = (acctMktInsFronted a.market).toNat at front
    omega

/-- Compiled interleavings refine both exact accounting traces for arbitrary existing positive shares.
Every logged endpoint retains zero resolved fronting and exact buffer cash.
Each non-charge edge preserves buffer NAV, while cumulative charges telescope exactly. -/
theorem compiled_core_and_pool_trace_nav
    {w : TypedWorld} {key insPool bufPool : Pubkey} {cap : Nat} {a b : PoolNavState}
    {log : List (PoolNavState × PoolNavState)}
    (trace : CompiledCorePoolTrace w key insPool bufPool cap a log b)
    (zero : ResolvedFrontedZero a.market)
    (cash : a.buffer.cash = (acctMktBuffer a.market).toNat)
    (positive : 0 < a.insuranceShares) (bufferPositive : 0 < a.buffer.totalShares) :
    InsPoolTrace cap a.insurance b.insurance ∧ BufferTrace a.buffer b.buffer ∧ b.Good ∧
      (∀ edge ∈ log, edge.1.Good ∧ edge.2.Good ∧ PoolNavEdgeFacts cap edge.1 edge.2) ∧
      (acctMktStatus a.market ≠ STATUS_RESOLVED → acctMktStatus b.market ≠ STATUS_RESOLVED →
        ((acctMktInsurance a.market).toNat + (acctMktInsFronted a.market).toNat) * b.insuranceShares ≤
          ((acctMktInsurance b.market).toNat + (acctMktInsFronted b.market).toNat) * a.insuranceShares) ∧
      a.buffer.cash + (b.buffer.cumIn - a.buffer.cumIn) =
        b.buffer.cash + (b.buffer.cumOut - a.buffer.cumOut) +
          (b.buffer.cumCharged - a.buffer.cumCharged) := by
  have initial : a.Good := ⟨zero, cash, positive, bufferPositive⟩
  have composition : InsPoolTrace cap a.insurance b.insurance ∧ BufferTrace a.buffer b.buffer ∧
      b.Good ∧ ∀ edge ∈ log, edge.1.Good ∧ edge.2.Good ∧ PoolNavEdgeFacts cap edge.1 edge.2 := by
    induction trace with
    | refl => exact ⟨.refl _, .refl _, initial, by simp⟩
    | @snoc mid last log trace step ih =>
      obtain ⟨ins, buf, good, edges⟩ := ih
      obtain ⟨lastGood, facts⟩ := compiledCorePoolStep_facts step good
      refine ⟨ins.trans facts.1, bufferTrace_trans buf facts.2.1, lastGood, ?_⟩
      intro edge member
      rcases List.mem_append.mp member with old | new
      · exact edges edge old
      · have equal : edge = (mid, last) := List.mem_singleton.mp new
        subst edge
        exact ⟨good, lastGood, facts⟩
  obtain ⟨ins, buf, good, edges⟩ := composition
  refine ⟨ins, buf, good, edges, ?_, bufferTrace_cash_conservation buf⟩
  intro active1 active2
  have insurance : InsPoolTrace cap
      ((acctMktInsurance a.market).toNat, (acctMktInsFronted a.market).toNat, a.insuranceShares, false)
      ((acctMktInsurance b.market).toNat, (acctMktInsFronted b.market).toNat, b.insuranceShares, false) := by
    simpa only [PoolNavState.insurance, decide_eq_false active1, decide_eq_false active2] using ins
  exact (insPoolTrace_nav_nondecreasing positive insurance).2 rfl

/-- The compiled insurance withdrawal burns exactly the instruction's share count, including queued claims. -/
theorem compiled_insurance_withdraw_exact_share_burn
    {input : Ptr} {s post : SvmState} {v : InsLiquidityAccounts} {pid : Pubkey}
    (room : 888 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (kind : peekPoolKind input s = .ok 0 s)
    (run : handleWithdraw input s = .ok () post) (parse : v.Parsed input s)
    (core : accKey s v.core = pid) (own : accOwner s v.market = pid)
    (len : MktOff.size.toNat ≤ (s.readU64 (v.market + ABI.accDataLenOffset)).toNat)
    (magic : s.readU32 (v.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
    (mktId : s.readU64 (v.market.dataPtr + MktOff.marketId) =
      s.readU64 (v.pool.dataPtr + InsPoolOff.marketId))
    (layout : InsWithdrawLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
      v.vault v.tokenProgram v.core)
    (link : s.linkedCalleeProgs = []) (contract : CoreInsWithdrawCpiContract pid s.cpiHandler) :
    (post.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat =
      (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat - (s.readU64 (v.ix.ptr + 1)).toNat := by
    obtain ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid, hp, hn, hl,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _, _, _, ref⟩ :=
      compiled_insWithdraw_refines_insPoolStep room hi kind run
    cases parse.unique (a := v) (b := ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨payout, facts⟩ := ref own len magic mktId layout link contract
    exact facts.2.2.2.2.2.2.2.2.2.1

/-- The compiled buffer withdrawal burns exactly the instruction's share count, including queued claims. -/
theorem compiled_buffer_withdraw_exact_share_burn
    {input : Ptr} {s post : SvmState} {v : InsLiquidityAccounts} {pid : Pubkey}
    (room : 888 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (kind : peekPoolKind input s = .ok 1 s)
    (run : handleWithdraw input s = .ok () post) (parse : v.Parsed input s)
    (core : accKey s v.core = pid) (own : accOwner s v.market = pid)
    (len : MktOff.size.toNat ≤ (s.readU64 (v.market + ABI.accDataLenOffset)).toNat)
    (magic : s.readU32 (v.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
    (mktId : s.readU64 (v.market.dataPtr + MktOff.marketId) =
      s.readU64 (v.pool.dataPtr + InsPoolOff.marketId))
    (layout : InsWithdrawLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
      v.vault v.tokenProgram v.core)
    (link : s.linkedCalleeProgs = []) (contract : CoreBufWithdrawCpiContract pid s.cpiHandler) :
    (post.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat =
      (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat - (s.readU64 (v.ix.ptr + 1)).toNat := by
    obtain ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid, hp, hn, hl,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _, _, _, ref⟩ :=
      (compiled_buffer_pool_withdraw_cpi_op25 room hi kind run).1
    cases parse.unique (a := v) (b := ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨payout, facts⟩ := ref own len magic mktId layout link contract
    exact facts.2.2.2.2.2.2.2.2.2.1

private def positivePoolMarket : ChainAcct :=
  ⟨Pubkey.zero, concreteTypedWorld.progId, 0,
    ByteArray.mk (Array.ofFn fun j : Fin 464 =>
      if j.val = 0 then 0x4D
      else if j.val = 1 then 0x4B
      else if j.val = 2 then 0x54
      else if j.val = 3 then 0x50
      else if j.val = 6 then 0x88
      else if j.val = 7 then 0x13
      else if j.val = 184 then 100
      else if j.val = 368 then 1
      else if j.val = 400 then 7
      else if j.val = 408 then 2
      else 0), false⟩

/-- A concrete live market starts both kinds with 100 existing shares and exact buffer cash seven.
This instantiates the trace theorem at its reflexive base, without a zero-share genesis premise. -/
theorem compiled_core_and_pool_trace_nav_positive_witness :
    ∃ a : PoolNavState, isLiveMktAcct concreteTypedWorld.progId a.market ∧
      a.insuranceShares = 100 ∧ a.buffer.totalShares = 100 ∧ a.buffer.cash = 7 ∧
      0 < a.insuranceShares ∧ 0 < a.buffer.totalShares ∧
      acctMktInsuranceAuth a.market ≠ Pubkey.zero ∧ acctMktBufferAuth a.market ≠ Pubkey.zero ∧
      CompiledCorePoolTrace concreteTypedWorld Pubkey.zero
        (acctMktInsuranceAuth a.market) (acctMktBufferAuth a.market) 5000 a [] a ∧
      InsPoolTrace 5000 a.insurance a.insurance ∧ BufferTrace a.buffer a.buffer ∧ a.Good := by
  let a : PoolNavState := ⟨positivePoolMarket, 100, ⟨7, 100, 0, 0, 0⟩⟩
  have live : isLiveMktAcct concreteTypedWorld.progId a.market := by
    unfold isLiveMktAcct
    decide +kernel
  have zero : ResolvedFrontedZero a.market := resolvedFrontedZero_of_active (by decide +kernel)
  have cash : a.buffer.cash = (acctMktBuffer a.market).toNat := by decide +kernel
  have trace : CompiledCorePoolTrace concreteTypedWorld Pubkey.zero
      (acctMktInsuranceAuth a.market) (acctMktBufferAuth a.market) 5000 a [] a :=
    .refl a
  have result := compiled_core_and_pool_trace_nav trace zero cash (by decide) (by decide)
  exact ⟨a, live, rfl, rfl, rfl, by decide, by decide, by decide +kernel, by decide +kernel,
    trace, result.1, result.2.1, result.2.2.1⟩

end Percolator.Verify.TypedCorePoolNavComplete

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCorePoolNavComplete."
