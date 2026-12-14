import Percolator.Verify.TypedInsQueueNiSteps
import LeanSVM.Verify.Hygiene

/-!
# Compiled `InsuranceModule.dispatch` + Core withdraw-queue NI trace

Composes Core `LiveOp`s (`ownerRule` share preservation), `InsuranceModule.dispatch`
liquidity & queue ops (`commitTx` opposite-pool preservation), and slot ticks,
proving prorated matured payout NI for protected insurance AND buffer receipts.
-/

namespace Percolator.Verify.TypedInsQueueNiTrace

open LeanSVM LeanSVM.Verify Percolator InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedBufferNavAndBounty Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.TypedCoreLiveOpsDischarge Percolator.Verify.TypedCorePoolNavComplete
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedWithdrawQueueNi
open Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedInsQueueNiSteps

/-- Ghost buffer counter equality shorthand (non-on-chain accounting fields). -/
abbrev SameGhostCounters (a b : BufferState) : Prop :=
  b.cumIn = a.cumIn ∧ b.cumOut = a.cumOut ∧ b.cumCharged = a.cumCharged

/-- Read-only meta guard protecting both `rInsKey` and `rBufKey`. -/
abbrev BothProtRO (metas : List TxAccMeta) (rInsKey rBufKey : Pubkey) : Prop :=
  ∀ m ∈ metas, m.isWritable = true → m.key ≠ rInsKey ∧ m.key ≠ rBufKey

/-- Compiled step over real `Chain` snapshots protecting `rInsKey` and `rBufKey`. -/
inductive CompiledInsBufQueueStep {w : TypedWorld} (t : Tracking w) (rInsKey rBufKey : Pubkey) :
    Snapshot t → Snapshot t → Prop
  | coreLive {a b : Snapshot t} {op : LiveOp} {metas : List TxAccMeta}
      {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
      {bounds : AgaveTxBounds a.chain metas sg ix} {policy : CpiPolicyAgave w.progId hCpi}
      {token2022 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi}
      {signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg}
      {run : op.handler ACC_MEM_LO
        (serializeTxWithCpi a.chain metas sg ix w.progId hCpi) = .ok () post}
      {scope : w.VaultSeedScope op metas}
      (commit : b.chain = commitTx a.chain metas sg post) (hDisj : t.moduleId ≠ w.progId)
      (hExt : AgaveExternalIxStep w.progId w.isOffCurve (fun k => k = w.vaultKey)
        w.allowedSigners a.chain b.chain)
      (inv : w.Inv a.chain) (insUnsigned : t.insPool ∉ sg) (bufUnsigned : t.bufPool ∉ sg)
      (ghostCounters :
        b.nav.buffer.cumIn =
          a.nav.buffer.cumIn + ((acctMktBuffer b.nav.market).toNat - a.nav.buffer.cash) ∧
        b.nav.buffer.cumOut = a.nav.buffer.cumOut ∧
        b.nav.buffer.cumCharged =
          a.nav.buffer.cumCharged + (a.nav.buffer.cash - (acctMktBuffer b.nav.market).toNat))
      (ro : BothProtRO metas rInsKey rBufKey) :
      CompiledInsBufQueueStep t rInsKey rBufKey a b
  | insLiquidity {a b : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey}
      {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
      (bounds : AgaveTxBounds a.chain metas sg ix) (authentic : AuthenticCpi w hCpi)
      (commit : b.chain = commitTx a.chain metas sg post)
      (execution : InsuranceExecution w.progId t.insPool t.key t.cap
        (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) post
        a.nav.insurance b.nav.insurance)
      (bufRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ t.bufPool)
      (mktBufEq : acctMktBuffer b.nav.market = acctMktBuffer a.nav.market)
      (counters : SameGhostCounters a.nav.buffer b.nav.buffer)
      (ro : BothProtRO metas rInsKey rBufKey) : CompiledInsBufQueueStep t rInsKey rBufKey a b
  | bufLiquidity {a b : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey}
      {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
      (bounds : AgaveTxBounds a.chain metas sg ix) (authentic : AuthenticCpi w hCpi)
      (commit : b.chain = commitTx a.chain metas sg post)
      (execution : BufferExecution w.progId t.bufPool t.key
        (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) post
        a.nav.buffer b.nav.buffer)
      (insRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ t.insPool)
      (mktInsEq : acctMktInsurance b.nav.market = acctMktInsurance a.nav.market ∧
        acctMktInsFronted b.nav.market = acctMktInsFronted a.nav.market ∧
        acctMktStatus b.nav.market = acctMktStatus a.nav.market)
      (ro : BothProtRO metas rInsKey rBufKey) : CompiledInsBufQueueStep t rInsKey rBufKey a b
  | insQueueOp {a b : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey}
      {ix : ByteArray} {hCpi : VerifyCpiHandler}
      (bounds : AgaveTxBounds a.chain metas sg ix)
      (opKind : ix.size = 0 ∨ byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 ∨
        byteArrayRead ix 0 = 5 ∨ 6 ≤ (byteArrayRead ix 0).toNat)
      (exec : b.chain = executeChainTxnWithCpi a.chain t.moduleId
        InsuranceModule.dispatch metas sg ix hCpi)
      (counters : SameGhostCounters a.nav.buffer b.nav.buffer)
      (ro : BothProtRO metas rInsKey rBufKey) : CompiledInsBufQueueStep t rInsKey rBufKey a b
  | slotTick {a b : Snapshot t} (slotLe : a.chain.slot ≤ b.chain.slot)
      (acctsEq : b.chain.accts = a.chain.accts)
      (counters : SameGhostCounters a.nav.buffer b.nav.buffer) :
      CompiledInsBufQueueStep t rInsKey rBufKey a b

/-- Snoc trace retaining every intermediate edge. -/
inductive CompiledInsBufQueueTrace {w : TypedWorld} (t : Tracking w) (rInsKey rBufKey : Pubkey) :
    Snapshot t → List (Snapshot t × Snapshot t) → Snapshot t → Prop
  | refl (a : Snapshot t) : CompiledInsBufQueueTrace t rInsKey rBufKey a [] a
  | snoc {a b c : Snapshot t} {log : List (Snapshot t × Snapshot t)}
      (trace : CompiledInsBufQueueTrace t rInsKey rBufKey a log b)
      (step : CompiledInsBufQueueStep t rInsKey rBufKey b c) :
      CompiledInsBufQueueTrace t rInsKey rBufKey a (log ++ [(b, c)]) c

private theorem step_facts {w : TypedWorld} {t : Tracking w} {rInsKey rBufKey : Pubkey}
    {a b : Snapshot t} (step : CompiledInsBufQueueStep t rInsKey rBufKey a b) (good : a.nav.Good) :
    b.nav.Good ∧ b.chain.accts rInsKey = a.chain.accts rInsKey ∧
      b.chain.accts rBufKey = a.chain.accts rBufKey ∧ a.chain.slot ≤ b.chain.slot ∧
      InsPoolTrace t.cap a.nav.insurance b.nav.insurance ∧
      (acctMktStatus a.nav.market ≠ STATUS_RESOLVED →
        acctMktStatus b.nav.market ≠ STATUS_RESOLVED →
        (acctMktInsFronted b.nav.market).toNat ≤ (acctMktInsFronted a.nav.market).toNat →
        (acctMktInsurance a.nav.market).toNat * b.nav.insuranceShares ≤
          (acctMktInsurance b.nav.market).toNat * a.nav.insuranceShares) ∧
      (b.nav.buffer.cumCharged = a.nav.buffer.cumCharged →
        a.nav.buffer.cash * b.nav.buffer.totalShares ≤
          b.nav.buffer.cash * a.nav.buffer.totalShares) := by
  cases step with
  | coreLive commit hDisj hExt inv insUnsigned bufUnsigned ghostCounters ro =>
    rename_i op metas sg ix hCpi post bounds policy token2022 signer run scope
    obtain ⟨hShEq, hBufShEq⟩ := core_ownerRule_preserves_pool_shares hDisj hExt
    have hBufEq : b.nav.buffer = bufferLawPost a.nav.buffer (acctMktBuffer b.nav.market).toNat := by
      unfold bufferLawPost
      have hCash := b.bound.cash
      cases hb : b.nav.buffer
      cases ha : a.nav.buffer
      simp_all only
    let cs : CompiledCorePoolStep w t.key t.insPool t.bufPool t.cap a.nav b.nav :=
      .core ⟨a.chain, metas, sg, ix, hCpi, post, op, bounds, inv, policy, token2022, signer, scope,
          run, a.bound.market, commit ▸ b.bound.market, a.bound.live, b.bound.live⟩
        a.bound.insuranceAuthority t.insNonzero insUnsigned
        a.bound.bufferAuthority t.bufNonzero bufUnsigned a.bound.cap hShEq hBufEq
    obtain ⟨goodB, facts⟩ := compiledCorePoolStep_facts cs good
    refine ⟨goodB,
      commit ▸ receipt_readOnly_frame a.chain metas sg post (fun m hm hw => (ro m hm hw).1),
      commit ▸ receipt_readOnly_frame a.chain metas sg post (fun m hm hw => (ro m hm hw).2),
      commit ▸ UInt64.le_refl _, facts.1, ?_, facts.2.2.1⟩
    intro actA actB hFLe
    have insF : InsPoolTrace t.cap
        ((acctMktInsurance a.nav.market).toNat, (acctMktInsFronted a.nav.market).toNat,
          a.nav.insuranceShares, false)
        ((acctMktInsurance b.nav.market).toNat, (acctMktInsFronted b.nav.market).toNat,
          b.nav.insuranceShares, false) := by
      simpa only [PoolNavState.insurance, decide_eq_false actA, decide_eq_false actB] using facts.1
    have hComb := (insPoolTrace_nav_nondecreasing good.2.2.1 insF).2 rfl
    dsimp only at hComb
    rw [hShEq] at hComb ⊢
    exact Nat.mul_le_mul_right _ (by
      have := Nat.le_of_mul_le_mul_right hComb good.2.2.1
      omega)
  | insLiquidity bounds authentic commit execution bufRO mktBufEq counters ro =>
    have hBufEq := ins_commit_derives_buf_eq commit bufRO mktBufEq counters
    obtain ⟨goodB, facts⟩ := compiledCorePoolStep_facts (bufPool := t.bufPool)
      (.insuranceModule (execution.compiled good.2.2.1) hBufEq b.bound.cash) good
    exact ⟨goodB, commit ▸ receipt_readOnly_frame _ _ _ _ (fun m hm hw => (ro m hm hw).1),
      commit ▸ receipt_readOnly_frame _ _ _ _ (fun m hm hw => (ro m hm hw).2),
      commit ▸ UInt64.le_refl _, facts.1,
      fun _ _ _ => poolInsuranceStep_cash_ratio (execution.compiled good.2.2.1) good.2.2.1,
      fun _ => by rw [hBufEq]
                  exact Nat.le_refl _⟩
  | bufLiquidity bounds authentic commit execution insRO mktInsEq ro =>
    have hInsEq := buf_commit_derives_ins_eq commit insRO mktInsEq
    obtain ⟨goodB, facts⟩ := compiledCorePoolStep_facts (insPool := t.insPool) (cap := t.cap)
      (.bufferModule execution.compiled hInsEq b.bound.cash) good
    have hI : (acctMktInsurance b.nav.market).toNat = (acctMktInsurance a.nav.market).toNat :=
      congrArg Prod.fst hInsEq
    have hS : b.nav.insuranceShares = a.nav.insuranceShares :=
      congrArg (fun p : Nat × Nat × Nat × Bool => p.2.2.1) hInsEq
    exact ⟨goodB, commit ▸ receipt_readOnly_frame _ _ _ _ (fun m hm hw => (ro m hm hw).1),
      commit ▸ receipt_readOnly_frame _ _ _ _ (fun m hm hw => (ro m hm hw).2),
      commit ▸ UInt64.le_refl _, facts.1,
      fun _ _ _ => by rw [hI, hS]
                      exact Nat.le_refl _, facts.2.2.1⟩
  | insQueueOp bounds opKind exec counters ro =>
    obtain ⟨hIns, hBuf, hZero⟩ := ins_queue_dispatch_preserves_nav bounds opKind exec counters
    have hI : (acctMktInsurance b.nav.market).toNat = (acctMktInsurance a.nav.market).toNat :=
      congrArg Prod.fst hIns
    have hS : b.nav.insuranceShares = a.nav.insuranceShares :=
      congrArg (fun p : Nat × Nat × Nat × Bool => p.2.2.1) hIns
    exact ⟨⟨hZero good.1, b.bound.cash, hS ▸ good.2.2.1, hBuf ▸ good.2.2.2⟩,
      exec ▸ executeChainTxnWithCpi_readOnly_eq a.chain t.moduleId InsuranceModule.dispatch
        _ _ _ _ (fun m hm hw => (ro m hm hw).1),
      exec ▸ executeChainTxnWithCpi_readOnly_eq a.chain t.moduleId InsuranceModule.dispatch
        _ _ _ _ (fun m hm hw => (ro m hm hw).2),
      exec ▸ UInt64.le_of_eq (executeChainTxnWithCpi_slot_eq ..).symm, hIns ▸ .refl _,
      fun _ _ _ => Nat.le_of_eq (by rw [hI, hS]), fun _ => Nat.le_of_eq (by rw [hBuf])⟩
  | slotTick slotLe acctsEq counters =>
    have hNav := bound_stutter (congrArg (fun f => f t.key) acctsEq)
      (congrArg (fun f => f t.insPool) acctsEq) (congrArg (fun f => f t.bufPool) acctsEq) counters
    exact ⟨hNav ▸ good, congrArg (fun f => f rInsKey) acctsEq,
      congrArg (fun f => f rBufKey) acctsEq, slotLe, hNav ▸ .refl _,
      fun _ _ _ => Nat.le_of_eq (by rw [hNav]), fun _ => Nat.le_of_eq (by rw [hNav])⟩

/-- No-new-fronting active-market edge condition for insurance live-cash NI. -/
abbrev NonIncreasingFronting {w : TypedWorld} {t : Tracking w}
    (log : List (Snapshot t × Snapshot t)) : Prop :=
  ∀ e ∈ log, acctMktStatus e.1.nav.market ≠ STATUS_RESOLVED ∧
    acctMktStatus e.2.nav.market ≠ STATUS_RESOLVED ∧
    (acctMktInsFronted e.2.nav.market).toNat ≤ (acctMktInsFronted e.1.nav.market).toNat

private theorem trace_summary {w : TypedWorld} {t : Tracking w} {rInsKey rBufKey : Pubkey}
    {a b : Snapshot t} {log : List (Snapshot t × Snapshot t)}
    (trace : CompiledInsBufQueueTrace t rInsKey rBufKey a log b) (good : a.nav.Good) :
    b.nav.Good ∧ b.chain.accts rInsKey = a.chain.accts rInsKey ∧
      b.chain.accts rBufKey = a.chain.accts rBufKey ∧ a.chain.slot ≤ b.chain.slot ∧
      InsPoolTrace t.cap a.nav.insurance b.nav.insurance ∧
      (NonIncreasingFronting log → (acctMktInsurance a.nav.market).toNat * b.nav.insuranceShares ≤
        (acctMktInsurance b.nav.market).toNat * a.nav.insuranceShares) ∧
      ((∀ e ∈ log, e.2.nav.buffer.cumCharged = e.1.nav.buffer.cumCharged) →
        a.nav.buffer.cash * b.nav.buffer.totalShares ≤
          b.nav.buffer.cash * a.nav.buffer.totalShares) := by
  induction trace with
  | refl => exact ⟨good, rfl, rfl, UInt64.le_refl _, .refl _,
      fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | @snoc mid last log tr step ih =>
    obtain ⟨goodM, rIEq, rBEq, sLe, insTr, hInsR, hBufR⟩ := ih
    obtain ⟨goodN, rIEq', rBEq', sLe', insStep, hStepIns, hStepBuf⟩ := step_facts step goodM
    refine ⟨goodN, rIEq'.trans rIEq, rBEq'.trans rBEq, UInt64.le_trans sLe sLe',
      insTr.trans insStep, ?_, ?_⟩
    · intro hNF
      have hLast := hNF (mid, last) (List.mem_append_right _ List.mem_cons_self)
      exact ratio_trans goodM.2.2.1 (hInsR fun e he => hNF e (List.mem_append_left _ he))
        (hStepIns hLast.1 hLast.2.1 hLast.2.2)
    · intro hNC
      have hLast := hNC (mid, last) (List.mem_append_right _ List.mem_cons_self)
      exact ratio_trans goodM.2.2.2 (hBufR fun e he => hNC e (List.mem_append_left _ he))
        (hStepBuf hLast)

/-- **Insurance queue NI (fronting allowed, exact prorated queued payout).** -/
theorem compiled_ins_queue_ni_fronting_allowed {w : TypedWorld} {t : Tracking w}
    {rInsKey rBufKey pOwner : Pubkey} {a b : Snapshot t} {log : List (Snapshot t × Snapshot t)}
    {sh p burn unlock xCap lastDep cd : Nat}
    (trace : CompiledInsBufQueueTrace t rInsKey rBufKey a log b) (good : a.nav.Good)
    (hRec : ProtectedInsReceipt a.chain t.moduleId t.insPool rInsKey pOwner sh p unlock xCap lastDep)
    (hMat : Matured unlock lastDep cd a.chain.slot.toNat)
    (actA : acctMktStatus a.nav.market ≠ STATUS_RESOLVED)
    (actB : acctMktStatus b.nav.market ≠ STATUS_RESOLVED) :
    let iA := (acctMktInsurance a.nav.market).toNat
    let fA := (acctMktInsFronted a.nav.market).toNat
    let iB := (acctMktInsurance b.nav.market).toNat
    let fB := (acctMktInsFronted b.nav.market).toNat
    b.chain.accts rInsKey = a.chain.accts rInsKey ∧
      ProtectedInsReceipt b.chain t.moduleId t.insPool rInsKey pOwner sh p unlock xCap lastDep ∧
      Matured unlock lastDep cd b.chain.slot.toNat ∧
      proratedClaimPayout burn (iA + fA) a.nav.insuranceShares xCap p ≤
        proratedClaimPayout burn (iB + fB) b.nav.insuranceShares xCap p ∧
      (fB = 0 → proratedClaimPayout burn iA a.nav.insuranceShares xCap p ≤
        proratedClaimPayout burn iB b.nav.insuranceShares xCap p) ∧
      (t.cap ≤ 10000 → fB * 10000 ≤ (iB + fB) * t.cap →
        proratedClaimPayout burn ((10000 - t.cap) * (iA + fA)) (10000 * a.nav.insuranceShares)
            xCap p ≤
          proratedClaimPayout burn iB b.nav.insuranceShares xCap p) := by
  obtain ⟨_, rEq, _, sLe, insTr, _, _⟩ := trace_summary trace good
  have insF : InsPoolTrace t.cap
      ((acctMktInsurance a.nav.market).toNat, (acctMktInsFronted a.nav.market).toNat,
        a.nav.insuranceShares, false)
      ((acctMktInsurance b.nav.market).toNat, (acctMktInsFronted b.nav.market).toNat,
        b.nav.insuranceShares, false) := by
    simpa only [PoolNavState.insurance, decide_eq_false actA, decide_eq_false actB] using insTr
  exact ⟨rEq, protectedInsReceipt_of_acct_eq hRec rEq, matured_of_slot_le hMat sLe,
    insPoolTrace_combined_payout_mono good.2.2.1 insF,
    fun hF0 => insPoolTrace_repaid_cash_payout_mono good.2.2.1 (hF0 ▸ insF),
    fun hCap hFC => insPoolTrace_fronting_floor_payout good.2.2.1 hCap hFC insF⟩

/-- **Insurance & Buffer exact live-cash queue NI (explicit protected matured
insurance AND buffer receipts, exact prorated queued payouts).** -/
theorem compiled_ins_buf_queue_ni_exact {w : TypedWorld} {t : Tracking w}
    {rInsKey rBufKey insOwner bufOwner : Pubkey} {a b : Snapshot t}
    {log : List (Snapshot t × Snapshot t)}
    {shI pI burnI uI xCapI ldI cdI shB pB burnB uB xCapB ldB cdB : Nat}
    (trace : CompiledInsBufQueueTrace t rInsKey rBufKey a log b) (good : a.nav.Good)
    (hRecI : ProtectedInsReceipt a.chain t.moduleId t.insPool rInsKey insOwner shI pI uI xCapI ldI)
    (hMatI : Matured uI ldI cdI a.chain.slot.toNat)
    (hRecB : ProtectedInsReceipt a.chain t.moduleId t.bufPool rBufKey bufOwner shB pB uB xCapB ldB)
    (hMatB : Matured uB ldB cdB a.chain.slot.toNat) :
    b.chain.accts rInsKey = a.chain.accts rInsKey ∧
      ProtectedInsReceipt b.chain t.moduleId t.insPool rInsKey insOwner shI pI uI xCapI ldI ∧
      Matured uI ldI cdI b.chain.slot.toNat ∧
      b.chain.accts rBufKey = a.chain.accts rBufKey ∧
      ProtectedInsReceipt b.chain t.moduleId t.bufPool rBufKey bufOwner shB pB uB xCapB ldB ∧
      Matured uB ldB cdB b.chain.slot.toNat ∧
      (NonIncreasingFronting log →
        proratedClaimPayout burnI (acctMktInsurance a.nav.market).toNat
            a.nav.insuranceShares xCapI pI ≤
          proratedClaimPayout burnI (acctMktInsurance b.nav.market).toNat
            b.nav.insuranceShares xCapI pI) ∧
      ((∀ e ∈ log, e.2.nav.buffer.cumCharged = e.1.nav.buffer.cumCharged) →
        proratedClaimPayout burnB a.nav.buffer.cash a.nav.buffer.totalShares xCapB pB ≤
          proratedClaimPayout burnB b.nav.buffer.cash b.nav.buffer.totalShares xCapB pB) := by
  obtain ⟨goodB, rIEq, rBEq, sLe, _, hInsR, hBufR⟩ := trace_summary trace good
  exact ⟨rIEq, protectedInsReceipt_of_acct_eq hRecI rIEq, matured_of_slot_le hMatI sLe,
    rBEq, protectedInsReceipt_of_acct_eq hRecB rBEq, matured_of_slot_le hMatB sLe,
    fun hNF => proratedClaimPayout_mono_of_ratio good.2.2.1 goodB.2.2.1 (hInsR hNF),
    fun hNC => proratedClaimPayout_mono_of_ratio good.2.2.2 goodB.2.2.2 (hBufR hNC)⟩

#print axioms compiled_ins_queue_ni_fronting_allowed
#print axioms compiled_ins_buf_queue_ni_exact

end Percolator.Verify.TypedInsQueueNiTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsQueueNiTrace."
