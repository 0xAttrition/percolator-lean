import Percolator.Verify.TypedInsQueueNiSteps
import LeanSVM.Verify.Hygiene

/-!
# Compiled `InsuranceModule.dispatch` + Core withdraw-queue non-interference trace

Composes all 21 compiled Core `LiveOp`s (fronting allowed), compiled
`InsuranceModule.dispatch` deposits/withdrawals (insurance and buffer),
compiled `InsuranceModule.dispatch` queue ops (request, cancel, close, invalid),
and slot ticks into `CompiledInsBufQueueTrace`, proving matured payout
non-interference (`min(floor(b * I / S), xCap)` and `min(floor(b * B / S), xCap)`)
with zero abstract `OtherTrace`.
-/

namespace Percolator.Verify.TypedInsQueueNiTrace

open LeanSVM LeanSVM.Verify Percolator InsuranceModule
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.TypedCoreLiveOpsDischarge
open Percolator.Verify.TypedCorePoolNavComplete
open Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedWithdrawQueueNi (Matured)
open Percolator.Verify.TypedWithdrawQueueNiAgave (receipt_readOnly_frame)
open Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedInsQueueNiSteps

/-- Compiled withdraw-queue NI step covering all 21 Core `LiveOp`s (fronting
allowed), compiled `InsuranceModule.dispatch` deposits/withdrawals (insurance
and buffer), compiled `InsuranceModule.dispatch` queue ops (3/4/5/invalid),
and slot ticks. -/
inductive CompiledInsBufQueueStep {w : TypedWorld} (t : Tracking w) (rKey : Pubkey) :
    Snapshot t → Snapshot t → Prop
  | coreLive {a b : Snapshot t} {op : LiveOp} {metas : List TxAccMeta}
      {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
      {bounds : AgaveTxBounds a.chain metas sg ix}
      {policy : CpiPolicyAgave w.progId hCpi}
      {token2022 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi}
      {signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg}
      {run : op.handler ACC_MEM_LO
        (serializeTxWithCpi a.chain metas sg ix w.progId hCpi) = .ok () post}
      {scope : w.VaultSeedScope op metas}
      (commit : b.chain = commitTx a.chain metas sg post)
      (inv : w.Inv a.chain) (insUnsigned : t.insPool ∉ sg) (bufUnsigned : t.bufPool ∉ sg)
      (shares : b.nav.insuranceShares = a.nav.insuranceShares)
      (buffer : b.nav.buffer = bufferLawPost a.nav.buffer (acctMktBuffer b.nav.market).toNat)
      (ro : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey) :
      CompiledInsBufQueueStep t rKey a b
  | insLiquidity {a b : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey}
      {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
      (bounds : AgaveTxBounds a.chain metas sg ix) (authentic : AuthenticCpi w hCpi)
      (commit : b.chain = commitTx a.chain metas sg post)
      (execution : InsuranceExecution w.progId t.insPool t.key t.cap
        (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) post
        a.nav.insurance b.nav.insurance)
      (buffer : b.nav.buffer = a.nav.buffer)
      (ro : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey) :
      CompiledInsBufQueueStep t rKey a b
  | bufLiquidity {a b : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey}
      {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
      (bounds : AgaveTxBounds a.chain metas sg ix) (authentic : AuthenticCpi w hCpi)
      (commit : b.chain = commitTx a.chain metas sg post)
      (execution : BufferExecution w.progId t.bufPool t.key
        (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) post
        a.nav.buffer b.nav.buffer)
      (insurance : b.nav.insurance = a.nav.insurance)
      (ro : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey) :
      CompiledInsBufQueueStep t rKey a b
  | insQueueOp {a b : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey}
      {ix : ByteArray} {hCpi : VerifyCpiHandler}
      (bounds : AgaveTxBounds a.chain metas sg ix)
      (opKind : ix.size = 0 ∨ byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 ∨
        byteArrayRead ix 0 = 5 ∨ 6 ≤ (byteArrayRead ix 0).toNat)
      (exec : b.chain = executeChainTxnWithCpi a.chain t.moduleId
        InsuranceModule.dispatch metas sg ix hCpi)
      (counters : b.nav.buffer.cumIn = a.nav.buffer.cumIn ∧
        b.nav.buffer.cumOut = a.nav.buffer.cumOut ∧
        b.nav.buffer.cumCharged = a.nav.buffer.cumCharged)
      (ro : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey) :
      CompiledInsBufQueueStep t rKey a b
  | slotTick {a b : Snapshot t} (slotLe : a.chain.slot ≤ b.chain.slot)
      (acctsEq : b.chain.accts = a.chain.accts)
      (counters : b.nav.buffer.cumIn = a.nav.buffer.cumIn ∧
        b.nav.buffer.cumOut = a.nav.buffer.cumOut ∧
        b.nav.buffer.cumCharged = a.nav.buffer.cumCharged) :
      CompiledInsBufQueueStep t rKey a b

/-- Snoc trace retaining every intermediate edge. -/
inductive CompiledInsBufQueueTrace {w : TypedWorld} (t : Tracking w) (rKey : Pubkey) :
    Snapshot t → List (Snapshot t × Snapshot t) → Snapshot t → Prop
  | refl (a : Snapshot t) : CompiledInsBufQueueTrace t rKey a [] a
  | snoc {a b c : Snapshot t} {log : List (Snapshot t × Snapshot t)}
      (trace : CompiledInsBufQueueTrace t rKey a log b)
      (step : CompiledInsBufQueueStep t rKey b c) :
      CompiledInsBufQueueTrace t rKey a (log ++ [(b, c)]) c

/-- Per-step financial, receipt-frame, and clock certificate derived from each
compiled execution. -/
theorem compiledInsBufQueueStep_facts {w : TypedWorld} {t : Tracking w} {rKey : Pubkey}
    {a b : Snapshot t} (step : CompiledInsBufQueueStep t rKey a b) (good : a.nav.Good) :
    b.nav.Good ∧ b.chain.accts rKey = a.chain.accts rKey ∧ a.chain.slot ≤ b.chain.slot ∧
      InsPoolTrace t.cap a.nav.insurance b.nav.insurance ∧
      BufferTrace a.nav.buffer b.nav.buffer ∧
      ((acctMktStatus a.nav.market ≠ STATUS_RESOLVED →
          acctMktStatus b.nav.market ≠ STATUS_RESOLVED →
          (acctMktInsFronted b.nav.market).toNat ≤ (acctMktInsFronted a.nav.market).toNat →
          (acctMktInsurance a.nav.market).toNat * b.nav.insuranceShares ≤
            (acctMktInsurance b.nav.market).toNat * a.nav.insuranceShares) ∧
        (b.nav.buffer.cumCharged = a.nav.buffer.cumCharged →
          a.nav.buffer.cash * b.nav.buffer.totalShares ≤
            b.nav.buffer.cash * a.nav.buffer.totalShares)) := by
  cases step with
  | @coreLive op metas sg ix hCpi post bounds policy token2022 signer run scope
      commit inv insU bufU shares buf ro =>
    have cStep : CompiledCorePoolStep w t.key t.insPool t.bufPool t.cap a.nav b.nav :=
      .core ⟨a.chain, metas, sg, ix, hCpi, post, op, bounds, inv, policy, token2022, signer,
        scope, run, a.bound.market, commit ▸ b.bound.market, a.bound.live, b.bound.live⟩
        a.bound.insuranceAuthority t.insNonzero insU a.bound.bufferAuthority t.bufNonzero
        bufU a.bound.cap shares buf
    obtain ⟨goodB, facts⟩ := compiledCorePoolStep_facts cStep good
    refine ⟨goodB, commit ▸ receipt_readOnly_frame a.chain metas sg post ro,
      commit ▸ UInt64.le_refl _, facts.1, facts.2.1, ⟨?_, facts.2.2.1⟩⟩
    intro actA actB noFront
    have hNav : InsPoolTrace t.cap
        ((acctMktInsurance a.nav.market).toNat, (acctMktInsFronted a.nav.market).toNat,
          a.nav.insuranceShares, false)
        ((acctMktInsurance b.nav.market).toNat, (acctMktInsFronted b.nav.market).toNat,
          b.nav.insuranceShares, false) := by
      simpa only [PoolNavState.insurance, decide_eq_false actA, decide_eq_false actB] using facts.1
    have hComb := (insPoolTrace_nav_nondecreasing good.2.2.1 hNav).2 rfl
    dsimp only at hComb
    rw [shares] at hComb ⊢
    have hSum := Nat.le_of_mul_le_mul_right hComb good.2.2.1
    exact Nat.mul_le_mul_right a.nav.insuranceShares (by omega)
  | insLiquidity bounds _ commit execution buf ro =>
    have pStep := execution.compiled good.2.2.1
    have cStep : CompiledCorePoolStep w t.key t.insPool t.bufPool t.cap a.nav b.nav :=
      .insuranceModule pStep buf b.bound.cash
    obtain ⟨goodB, facts⟩ := compiledCorePoolStep_facts cStep good
    exact ⟨goodB, commit ▸ receipt_readOnly_frame a.chain _ _ _ ro, commit ▸ UInt64.le_refl _,
      facts.1, facts.2.1, ⟨fun _ _ _ => poolInsuranceStep_cash_ratio pStep good.2.2.1,
        facts.2.2.1⟩⟩
  | bufLiquidity bounds _ commit execution ins ro =>
    have cStep : CompiledCorePoolStep w t.key t.insPool t.bufPool t.cap a.nav b.nav :=
      .bufferModule execution.compiled ins b.bound.cash
    obtain ⟨goodB, facts⟩ := compiledCorePoolStep_facts cStep good
    have hI := congrArg (fun p : Nat × Nat × Nat × Bool => p.1) ins
    have hS := congrArg (fun p : Nat × Nat × Nat × Bool => p.2.2.1) ins
    change (acctMktInsurance b.nav.market).toNat = (acctMktInsurance a.nav.market).toNat at hI
    change b.nav.insuranceShares = a.nav.insuranceShares at hS
    refine ⟨goodB, commit ▸ receipt_readOnly_frame a.chain _ _ _ ro, commit ▸ UInt64.le_refl _,
      facts.1, facts.2.1, ⟨fun _ _ _ => ?_, facts.2.2.1⟩⟩
    rw [hI, hS]
    exact Nat.le_refl _
  | insQueueOp bounds opKind exec counters ro =>
    obtain ⟨hIns, hBuf, hZero⟩ := ins_queue_dispatch_preserves_nav bounds opKind exec counters
    have hI := congrArg (fun p : Nat × Nat × Nat × Bool => p.1) hIns
    have hS := congrArg (fun p : Nat × Nat × Nat × Bool => p.2.2.1) hIns
    change (acctMktInsurance b.nav.market).toNat = (acctMktInsurance a.nav.market).toNat at hI
    change b.nav.insuranceShares = a.nav.insuranceShares at hS
    refine ⟨⟨hZero good.1, b.bound.cash, hS ▸ good.2.2.1, hBuf ▸ good.2.2.2⟩,
      exec ▸ executeChainTxnWithCpi_readOnly_eq a.chain t.moduleId InsuranceModule.dispatch
        _ _ _ _ ro,
      exec ▸ UInt64.le_of_eq (executeChainTxnWithCpi_slot_eq ..).symm,
      hIns ▸ .refl _, hBuf ▸ .refl _, ⟨fun _ _ _ => ?_, fun _ => ?_⟩⟩
    · rw [hI, hS]
      exact Nat.le_refl _
    · rw [hBuf]
      exact Nat.le_refl _
  | slotTick slotLe acctsEq counters =>
    have hNav := bound_stutter (congrArg (fun f => f t.key) acctsEq)
      (congrArg (fun f => f t.insPool) acctsEq)
      (congrArg (fun f => f t.bufPool) acctsEq) counters
    refine ⟨hNav ▸ good, congrArg (fun f => f rKey) acctsEq, slotLe,
      hNav ▸ .refl _, hNav ▸ .refl _, ⟨fun _ _ _ => ?_, fun _ => ?_⟩⟩
    · rw [hNav]
      exact Nat.le_refl _
    · rw [hNav]
      exact Nat.le_refl _

/-- **Insurance queue NI (fronting allowed).** Over any compiled
`InsuranceModule.dispatch` + Core trace, a matured protected insurance receipt
keeps its bytes and maturity, combined-NAV payout never shrinks, live cash
payout `min(floor(b * I / S), xCap)` never shrinks when `F1 = 0`, and even
mid-fronting it stays above the exact `(10000 - cap) / 10000` cash floor. -/
theorem compiled_ins_queue_ni_fronting_allowed {w : TypedWorld} {t : Tracking w}
    {rKey pOwner : Pubkey} {a b : Snapshot t} {log : List (Snapshot t × Snapshot t)}
    {sh p unlock xCap lastDep cd : Nat}
    (trace : CompiledInsBufQueueTrace t rKey a log b) (good : a.nav.Good)
    (hRec : ProtectedInsReceipt a.chain t.moduleId t.insPool rKey pOwner sh p unlock xCap lastDep)
    (hMat : Matured unlock lastDep cd a.chain.slot.toNat)
    (actA : acctMktStatus a.nav.market ≠ STATUS_RESOLVED)
    (actB : acctMktStatus b.nav.market ≠ STATUS_RESOLVED) :
    b.chain.accts rKey = a.chain.accts rKey ∧
      ProtectedInsReceipt b.chain t.moduleId t.insPool rKey pOwner sh p unlock xCap lastDep ∧
      Matured unlock lastDep cd b.chain.slot.toNat ∧
      claimPayout sh ((acctMktInsurance a.nav.market).toNat + (acctMktInsFronted a.nav.market).toNat)
        a.nav.insuranceShares xCap ≤
      claimPayout sh ((acctMktInsurance b.nav.market).toNat + (acctMktInsFronted b.nav.market).toNat)
        b.nav.insuranceShares xCap ∧
      ((acctMktInsFronted b.nav.market).toNat = 0 →
        claimPayout sh (acctMktInsurance a.nav.market).toNat a.nav.insuranceShares xCap ≤
          claimPayout sh (acctMktInsurance b.nav.market).toNat b.nav.insuranceShares xCap) ∧
      (t.cap ≤ 10000 →
        (acctMktInsFronted b.nav.market).toNat * 10000 ≤
          ((acctMktInsurance b.nav.market).toNat + (acctMktInsFronted b.nav.market).toNat) * t.cap →
        claimPayout sh ((10000 - t.cap) *
          ((acctMktInsurance a.nav.market).toNat + (acctMktInsFronted a.nav.market).toNat))
          (10000 * a.nav.insuranceShares) xCap ≤
        claimPayout sh (acctMktInsurance b.nav.market).toNat b.nav.insuranceShares xCap) := by
  have hInd : b.nav.Good ∧ b.chain.accts rKey = a.chain.accts rKey ∧
      a.chain.slot ≤ b.chain.slot ∧ InsPoolTrace t.cap a.nav.insurance b.nav.insurance := by
    clear actB
    induction trace with
    | refl => exact ⟨good, rfl, UInt64.le_refl _, .refl _⟩
    | snoc _ step ih =>
      obtain ⟨goodM, rEq, sLe, insTr⟩ := ih
      obtain ⟨goodN, rEq', sLe', insStep, _, _⟩ := compiledInsBufQueueStep_facts step goodM
      exact ⟨goodN, rEq'.trans rEq, UInt64.le_trans sLe sLe', insTr.trans insStep⟩
  obtain ⟨_, rEq, sLe, insTr⟩ := hInd
  have insF : InsPoolTrace t.cap
      ((acctMktInsurance a.nav.market).toNat, (acctMktInsFronted a.nav.market).toNat,
        a.nav.insuranceShares, false)
      ((acctMktInsurance b.nav.market).toNat, (acctMktInsFronted b.nav.market).toNat,
        b.nav.insuranceShares, false) := by
    simpa only [PoolNavState.insurance, decide_eq_false actA, decide_eq_false actB] using insTr
  refine ⟨rEq, protectedInsReceipt_of_acct_eq hRec rEq, matured_of_slot_le hMat sLe,
    insPoolTrace_combined_payout_mono good.2.2.1 insF, ?_, ?_⟩
  · intro hF0
    rw [hF0] at insF
    exact insPoolTrace_repaid_cash_payout_mono good.2.2.1 insF
  · intro hCap hFC
    exact insPoolTrace_fronting_floor_payout good.2.2.1 hCap hFC insF

/-- **Insurance & Buffer exact live-cash queue NI.** Over any compiled trace:
1. With non-increasing fronting (even with pre-existing `F0 > 0`), insurance
   payout `min(floor(b * I / S), xCap)` never shrinks.
2. With no buffer shortfall charge, buffer payout `min(floor(b * B / S_buf), xCap)`
   never shrinks. -/
theorem compiled_ins_buf_queue_ni_exact {w : TypedWorld} {t : Tracking w}
    {rKey : Pubkey} {a b : Snapshot t} {log : List (Snapshot t × Snapshot t)}
    {sh xCap : Nat}
    (trace : CompiledInsBufQueueTrace t rKey a log b) (good : a.nav.Good) :
    b.chain.accts rKey = a.chain.accts rKey ∧ a.chain.slot ≤ b.chain.slot ∧
      ((∀ e ∈ log, acctMktStatus e.1.nav.market ≠ STATUS_RESOLVED ∧
          acctMktStatus e.2.nav.market ≠ STATUS_RESOLVED ∧
          (acctMktInsFronted e.2.nav.market).toNat ≤ (acctMktInsFronted e.1.nav.market).toNat) →
        claimPayout sh (acctMktInsurance a.nav.market).toNat a.nav.insuranceShares xCap ≤
          claimPayout sh (acctMktInsurance b.nav.market).toNat b.nav.insuranceShares xCap) ∧
      ((∀ e ∈ log, e.2.nav.buffer.cumCharged = e.1.nav.buffer.cumCharged) →
        claimPayout sh a.nav.buffer.cash a.nav.buffer.totalShares xCap ≤
          claimPayout sh b.nav.buffer.cash b.nav.buffer.totalShares xCap) := by
  have hInd : b.nav.Good ∧ b.chain.accts rKey = a.chain.accts rKey ∧
      a.chain.slot ≤ b.chain.slot ∧
      ((∀ e ∈ log, acctMktStatus e.1.nav.market ≠ STATUS_RESOLVED ∧
          acctMktStatus e.2.nav.market ≠ STATUS_RESOLVED ∧
          (acctMktInsFronted e.2.nav.market).toNat ≤ (acctMktInsFronted e.1.nav.market).toNat) →
        (acctMktInsurance a.nav.market).toNat * b.nav.insuranceShares ≤
          (acctMktInsurance b.nav.market).toNat * a.nav.insuranceShares) ∧
      ((∀ e ∈ log, e.2.nav.buffer.cumCharged = e.1.nav.buffer.cumCharged) →
        a.nav.buffer.cash * b.nav.buffer.totalShares ≤
          b.nav.buffer.cash * a.nav.buffer.totalShares) := by
    induction trace with
    | refl => exact ⟨good, rfl, UInt64.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
    | @snoc mid last log tr step ih =>
      obtain ⟨goodM, rEq, sLe, hInsR, hBufR⟩ := ih
      obtain ⟨goodN, rEq', sLe', _, _, hStepIns, hStepBuf⟩ :=
        compiledInsBufQueueStep_facts step goodM
      refine ⟨goodN, rEq'.trans rEq, UInt64.le_trans sLe sLe', ?_, ?_⟩
      · intro hNF
        have hPrev := hInsR (fun e he => hNF e (List.mem_append_left _ he))
        have hLast := hNF (mid, last) (List.mem_append_right _ List.mem_cons_self)
        exact ratio_trans goodM.2.2.1 hPrev (hStepIns hLast.1 hLast.2.1 hLast.2.2)
      · intro hNC
        have hPrev := hBufR (fun e he => hNC e (List.mem_append_left _ he))
        have hLast := hNC (mid, last) (List.mem_append_right _ List.mem_cons_self)
        exact ratio_trans goodM.2.2.2 hPrev (hStepBuf hLast)
  obtain ⟨goodB, rEq, sLe, hInsR, hBufR⟩ := hInd
  exact ⟨rEq, sLe, fun hNF => claimPayout_mono_of_ratio good.2.2.1 goodB.2.2.1 (hInsR hNF),
    fun hNC => claimPayout_mono_of_ratio good.2.2.2 goodB.2.2.2 (hBufR hNC)⟩

#print axioms compiledInsBufQueueStep_facts
#print axioms compiled_ins_queue_ni_fronting_allowed
#print axioms compiled_ins_buf_queue_ni_exact

end Percolator.Verify.TypedInsQueueNiTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsQueueNiTrace."
