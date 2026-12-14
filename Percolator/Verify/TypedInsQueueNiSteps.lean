import Percolator.Verify.TypedQueueNiMath
import Percolator.Verify.TypedShareLedgerOps
import LeanSVM.Verify.Hygiene

/-!
# Compiled `InsuranceModule.dispatch` per-step lemmas for withdraw-queue NI

Derives the per-step cash-per-share monotonicity for compiled insurance
deposits/withdrawals (`PoolInsuranceStep`) even with active fronting `F > 0`,
and proves that compiled `InsuranceModule.dispatch` Ops 3/4/5 (`CloseReceipt`,
`RequestWithdraw`, `CancelWithdraw`) and invalid txs leave both pool NAV views
unchanged.
-/

namespace Percolator.Verify.TypedInsQueueNiSteps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator InsuranceModule
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.TypedCoreLiveOpsDischarge
open Percolator.Verify.TypedCorePoolNavComplete
open Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedQueueNiMath

/-- Every compiled insurance liquidity step (deposit or withdraw, even when
`F > 0`) preserves live cash per share `I / S`. -/
theorem poolInsuranceStep_cash_ratio {pid pool key : Pubkey} {cap : Nat}
    {a b : Nat × Nat × Nat × Bool}
    (step : PoolInsuranceStep pid pool key cap a b) (hS : 0 < a.2.2.1) :
    a.1 * b.2.2.1 ≤ b.1 * a.2.2.1 := by
  cases step with
  | @modDeposit input s post u room hi kind run parse _ core _ init layout link contract =>
    obtain ⟨n, pl, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, _, _, _, _, _, _, _, ref⟩ := compiled_insDeposit_refines_insPoolStep room hi kind run
    cases parse.unique (a := u) (b := ⟨n, pl, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, _, _, _, front, _, _, _, _, _, hM⟩ := ref layout link contract
    have st := (hM.resolve_left fun h => absurd h.1 (Nat.ne_of_gt init)).2.2.2.2.2.1 cap
    exact insPoolStep_cash_ratio_of_no_fronting st hS (Nat.le_of_eq front)
  | @modWithdraw input s post u room hi kind run parse _ core _ own len magic mktId burn
      layout link contract =>
    obtain ⟨n, pl, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, _, _, _, _, _, _, _, _, _, ref⟩ :=
      compiled_insWithdraw_refines_insPoolStep room hi kind run
    cases parse.unique (a := u) (b := ⟨n, pl, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, facts⟩ := ref own len magic mktId layout link contract
    have st := (facts.2.2.2.2.2.2.2.2.2.2.2.2.2 burn).1 cap
    exact insPoolStep_cash_ratio_of_no_fronting st hS (Nat.le_of_eq facts.2.2.2.2.2.2.2.2.1)

/-- Any account frame whose sole dirty key has size `InsRecOff.size` (136 B)
leaves the tracked market (464 B), insurance pool (≥168 B), and buffer pool
(≥168 B) data unchanged, so both pool NAV views are unchanged. -/
theorem ins_rec_frame_preserves_nav {w : TypedWorld} {t : Tracking w}
    {a b : Snapshot t} {rec : Pubkey} {ra : ChainAcct}
    (hRec : a.chain.accts rec = some ra) (hRecSz : ra.data.size = InsRecOff.size.toNat)
    (frame : AgaveAuto.AccountFrame a.chain b.chain (fun k => k = rec))
    (counters : b.nav.buffer.cumIn = a.nav.buffer.cumIn ∧
      b.nav.buffer.cumOut = a.nav.buffer.cumOut ∧
      b.nav.buffer.cumCharged = a.nav.buffer.cumCharged) :
    b.nav.insurance = a.nav.insurance ∧ b.nav.buffer = a.nav.buffer ∧
      (ResolvedFrontedZero a.nav.market → ResolvedFrontedZero b.nav.market) := by
  have neRec {k : Pubkey} {acct : ChainAcct} (hk : a.chain.accts k = some acct)
      (hSz : acct.data.size ≠ InsRecOff.size.toNat) : k ≠ rec := fun eq => by
    subst k
    exact hSz (congrArg (fun x : ChainAcct => x.data.size)
      (Option.some.inj (hk.symm.trans hRec)) |>.trans hRecSz)
  have mData : b.nav.market.data = a.nav.market.data := by
    have hNe : t.key ≠ rec := neRec a.bound.market (by
      have hL := a.bound.live.2.1
      change a.nav.market.data.size = 464 at hL
      change a.nav.market.data.size ≠ 136
      omega)
    obtain ⟨m', hm', _, hmd, _⟩ := frame.present t.key a.nav.market hNe a.bound.market
    exact congrArg ChainAcct.data (Option.some.inj (b.bound.market.symm.trans hm')) |>.trans hmd
  have poolSh {pool : Pubkey} {kind : UInt8} {s1 s2 : Nat}
      (p1 : PoolBound t a.chain pool kind a.nav.market s1)
      (p2 : PoolBound t b.chain pool kind b.nav.market s2) : s2 = s1 := by
    obtain ⟨pa, hpa, _, hsz, _, _, _, _, hs1⟩ := p1
    obtain ⟨pb, hpb, _, _, _, _, _, _, hs2⟩ := p2
    have hNe : pool ≠ rec := neRec hpa (by
      change 168 ≤ pa.data.size at hsz
      change pa.data.size ≠ 136
      omega)
    obtain ⟨pc, hpc, _, hpd, _⟩ := frame.present pool pa hNe hpa
    have hEq : pb.data = pa.data :=
      (congrArg ChainAcct.data (Option.some.inj (hpb.symm.trans hpc))).trans hpd
    exact hs2.symm.trans ((congrArg
      (fun d => (byteArrayReadU64 d InsPoolOff.totalShares.toNat).toNat) hEq).trans hs1)
  have insSh := poolSh a.bound.insurancePool b.bound.insurancePool
  have bufSh := poolSh a.bound.bufferPool b.bound.bufferPool
  have hIns : b.nav.insurance = a.nav.insurance := by
    simp only [PoolNavState.insurance, acctMktInsurance, acctMktInsFronted, acctMktStatus,
      mData, insSh]
    rfl
  have hBufCash : b.nav.buffer.cash = a.nav.buffer.cash := by
    rw [b.bound.cash, a.bound.cash]
    simp only [acctMktBuffer, mData]
  have bufExt (x y : BufferState) (hc : x.cash = y.cash) (hs : x.totalShares = y.totalShares)
      (hi : x.cumIn = y.cumIn) (ho : x.cumOut = y.cumOut) (hl : x.cumCharged = y.cumCharged) :
      x = y := by
    cases x
    cases y
    simp_all only
  have hBuf : b.nav.buffer = a.nav.buffer :=
    bufExt b.nav.buffer a.nav.buffer hBufCash bufSh counters.1 counters.2.1 counters.2.2
  refine ⟨hIns, hBuf, fun hZero hRes => ?_⟩
  have hResA : acctMktStatus a.nav.market = STATUS_RESOLVED := by
    simpa only [acctMktStatus, mData] using hRes
  simpa only [acctMktInsFronted, mData] using hZero hResA

/-- Compiled `InsuranceModule.dispatch` Op 3 (`CloseReceipt`), Op 4
(`RequestWithdraw`), Op 5 (`CancelWithdraw`), or invalid/short ix leaves both
pool NAV views unchanged. -/
theorem ins_queue_dispatch_preserves_nav {w : TypedWorld} {t : Tracking w}
    {a b : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds a.chain metas sg ix)
    (opKind : ix.size = 0 ∨ byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 ∨
      byteArrayRead ix 0 = 5 ∨ 6 ≤ (byteArrayRead ix 0).toNat)
    (exec : b.chain = executeChainTxnWithCpi a.chain t.moduleId
      InsuranceModule.dispatch metas sg ix hCpi)
    (counters : b.nav.buffer.cumIn = a.nav.buffer.cumIn ∧
      b.nav.buffer.cumOut = a.nav.buffer.cumOut ∧
      b.nav.buffer.cumCharged = a.nav.buffer.cumCharged) :
    b.nav.insurance = a.nav.insurance ∧ b.nav.buffer = a.nav.buffer ∧
      (ResolvedFrontedZero a.nav.market → ResolvedFrontedZero b.nav.market) := by
  have sameChain (hEq : b.chain = a.chain) :
      b.nav.insurance = a.nav.insurance ∧ b.nav.buffer = a.nav.buffer ∧
        (ResolvedFrontedZero a.nav.market → ResolvedFrontedZero b.nav.market) := by
    have hNav := bound_stutter (congrArg (fun c => c.accts t.key) hEq)
      (congrArg (fun c => c.accts t.insPool) hEq)
      (congrArg (fun c => c.accts t.bufPool) hEq) counters
    exact ⟨congrArg PoolNavState.insurance hNav, congrArg PoolNavState.buffer hNav,
      fun hz => (congrArg PoolNavState.market hNav).symm ▸ hz⟩
  have runOp {op : UInt8} (hOp : byteArrayRead ix 0 = op)
      (hStep : ∀ (n : UInt64) (first : AccountView) (sl : LeanSVM.ByteSlice) (pid : Ptr) post,
        Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) =
          .ok (n, first, sl, pid) (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) →
        (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi).readU8 sl.ptr = op →
        InsuranceModule.dispatch ACC_MEM_LO
          (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) = .ok () post →
        ∃ rec ra, a.chain.accts rec = some ra ∧ ra.data.size = InsRecOff.size.toNat ∧
          AgaveAuto.AccountFrame a.chain (commitTx a.chain metas sg post) (fun k => k = rec)) :
      b.nav.insurance = a.nav.insurance ∧ b.nav.buffer = a.nav.buffer ∧
        (ResolvedFrontedZero a.nav.market → ResolvedFrontedZero b.nav.market) := by
    by_cases hsz : ix.size = 0
    · exact sameChain (exec.trans (ins_compiled_invalid_eq bounds (Or.inl hsz)))
    · have parsed := (serializeTxWithCpi_valid_input_of_bounds
        a.chain metas sg ix t.moduleId hCpi bounds).parseIxOnly_valid
      have read := ChainLiveness.serializeTx_ix_readU8 a.chain metas sg ix t.moduleId bounds 0
        (by omega)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] at read
      unfold executeChainTxnWithCpi at exec
      dsimp only at exec
      cases run : InsuranceModule.dispatch ACC_MEM_LO
          (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) with
      | err _ _ => exact sameChain (by simpa only [run] using exec)
      | ok res post =>
        cases res
        have hCommit : b.chain = commitTx a.chain metas sg post := by
          simpa only [run] using exec
        obtain ⟨rec, ra, hRec, hSz, frame⟩ := hStep _ _ _ _ post parsed read run
        exact ins_rec_frame_preserves_nav hRec hSz (hCommit ▸ frame) counters
  rcases opKind with hZero | h3 | h4 | h5 | hHi
  · exact sameChain (exec.trans (ins_compiled_invalid_eq bounds (Or.inl hZero)))
  · exact runOp h3 fun _ _ _ _ _ p r d =>
      let ⟨rec, ra, _, hR, _, _, hS, _, _, _, fr⟩ :=
        ins_close_commit_effect bounds (ins_dispatch_close_run p r d)
      ⟨rec, ra, hR, hS, fr⟩
  · exact runOp h4 fun _ _ _ _ _ p r d => by
      have req := ins_dispatch_request_run p r d
      unfold InsuranceModule.handleRequestWithdraw at req
      obtain ⟨k, u, hPeek, hReq⟩ := (bind_ok_iff ..).mp req
      have hu : u = serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi := by
        unfold InsuranceModule.peekPoolKind at hPeek
        svm_symexec hPeek
        split at hPeek
        · svm_symexec hPeek
          exact hpost
        · cases hPeek
          rfl
      rw [hu] at hReq
      obtain ⟨rec, ra, _, hR, _, _, hS, _, _, _, _, _, _, _, _, fr, _, _⟩ :=
        ins_request_commit_effect bounds hReq
      exact ⟨rec, ra, hR, hS, fr⟩
  · exact runOp h5 fun _ _ _ _ _ p r d =>
      let ⟨rec, ra, _, hR, _, _, hS, _, _, _, _, _, _, _, fr, _⟩ :=
        ins_cancel_commit_effect bounds (ins_dispatch_cancel_run p r d)
      ⟨rec, ra, hR, hS, fr⟩
  · exact sameChain (exec.trans (ins_compiled_invalid_eq bounds (Or.inr hHi)))

/-- Program-owner separation (`AgaveExternalIxStep.ownerRule`) for a Core step
with `t.moduleId ≠ w.progId` derives BOTH unchanged insurance shares AND
unchanged buffer shares directly from the serialized `PoolBound` accounts. -/
theorem core_ownerRule_preserves_pool_shares {w : TypedWorld} {t : Tracking w}
    {a b : Snapshot t} (hDisj : t.moduleId ≠ w.progId)
    (hExt : AgaveExternalIxStep w.progId w.isOffCurve (fun k => k = w.vaultKey)
      w.allowedSigners a.chain b.chain) :
    b.nav.insuranceShares = a.nav.insuranceShares ∧
      b.nav.buffer.totalShares = a.nav.buffer.totalShares := by
  obtain ⟨pI, hpI, hOwnI, _, _, _, _, _, hShI⟩ := a.bound.insurancePool
  obtain ⟨qI, hqI, _, _, _, _, _, _, hShI'⟩ := b.bound.insurancePool
  obtain ⟨lamI, _, hEqI⟩ := hExt.ownerRule t.insPool pI hpI (hOwnI ▸ hDisj)
  have hQIEq : qI = { pI with lamports := lamI } := Option.some.inj (hqI.symm.trans hEqI)
  obtain ⟨pB, hpB, hOwnB, _, _, _, _, _, hShB⟩ := a.bound.bufferPool
  obtain ⟨qB, hqB, _, _, _, _, _, _, hShB'⟩ := b.bound.bufferPool
  obtain ⟨lamB, _, hEqB⟩ := hExt.ownerRule t.bufPool pB hpB (hOwnB ▸ hDisj)
  have hQBEq : qB = { pB with lamports := lamB } := Option.some.inj (hqB.symm.trans hEqB)
  exact ⟨by rw [← hShI', hQIEq, hShI], by rw [← hShB', hQBEq, hShB]⟩

/-- Program-owner separation preserves every `ProtectedInsReceipt` across Core
execution (owner and every serialized data byte are unchanged, and lamports only
increase). -/
theorem core_ownerRule_preserves_receipt {w : TypedWorld} {t : Tracking w}
    {a b : Snapshot t} {pool rKey pOwner : Pubkey} {sh p unlock xCap lastDep : Nat}
    (hDisj : t.moduleId ≠ w.progId)
    (hExt : AgaveExternalIxStep w.progId w.isOffCurve (fun k => k = w.vaultKey)
      w.allowedSigners a.chain b.chain)
    (hRec : ProtectedInsReceipt a.chain t.moduleId pool rKey pOwner sh p unlock xCap lastDep) :
    ProtectedInsReceipt b.chain t.moduleId pool rKey pOwner sh p unlock xCap lastDep := by
  obtain ⟨acct, hGet, hOwn, hRest⟩ := hRec
  obtain ⟨lam', _, hPost⟩ := hExt.ownerRule rKey acct hGet (hOwn ▸ hDisj)
  exact ⟨{ acct with lamports := lam' }, hPost, hOwn, hRest⟩

/-- Read-only buffer pool across a committed insurance tx derives
`b.nav.buffer = a.nav.buffer` from `commitTx` + market buffer cash preservation
+ ghost counters. -/
theorem ins_commit_derives_buf_eq {w : TypedWorld} {t : Tracking w}
    {a b : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey} {post : SvmState}
    (commit : b.chain = commitTx a.chain metas sg post)
    (bufRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ t.bufPool)
    (mktBufEq : acctMktBuffer b.nav.market = acctMktBuffer a.nav.market)
    (counters : b.nav.buffer.cumIn = a.nav.buffer.cumIn ∧
      b.nav.buffer.cumOut = a.nav.buffer.cumOut ∧
      b.nav.buffer.cumCharged = a.nav.buffer.cumCharged) :
    b.nav.buffer = a.nav.buffer := by
  have hBufAcct : b.chain.accts t.bufPool = a.chain.accts t.bufPool :=
    commit ▸ TypedWithdrawQueueNiAgave.receipt_readOnly_frame a.chain metas sg post bufRO
  obtain ⟨p, hp, _, _, _, _, _, _, hSh⟩ := a.bound.bufferPool
  obtain ⟨q, hq, _, _, _, _, _, _, hSh'⟩ := b.bound.bufferPool
  have hQP : q = p := Option.some.inj (hq.symm.trans (hBufAcct.trans hp))
  have hShares : b.nav.buffer.totalShares = a.nav.buffer.totalShares := by
    rw [← hSh', hQP, hSh]
  have hCash : b.nav.buffer.cash = a.nav.buffer.cash := by
    rw [b.bound.cash, a.bound.cash, mktBufEq]
  cases hb : b.nav.buffer
  cases ha : a.nav.buffer
  simp_all only

/-- Read-only insurance pool across a committed buffer tx derives
`b.nav.insurance = a.nav.insurance` from `commitTx` + market insurance fields. -/
theorem buf_commit_derives_ins_eq {w : TypedWorld} {t : Tracking w}
    {a b : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey} {post : SvmState}
    (commit : b.chain = commitTx a.chain metas sg post)
    (insRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ t.insPool)
    (mktInsEq : acctMktInsurance b.nav.market = acctMktInsurance a.nav.market ∧
      acctMktInsFronted b.nav.market = acctMktInsFronted a.nav.market ∧
      acctMktStatus b.nav.market = acctMktStatus a.nav.market) :
    b.nav.insurance = a.nav.insurance := by
  have hInsAcct : b.chain.accts t.insPool = a.chain.accts t.insPool :=
    commit ▸ TypedWithdrawQueueNiAgave.receipt_readOnly_frame a.chain metas sg post insRO
  obtain ⟨p, hp, _, _, _, _, _, _, hSh⟩ := a.bound.insurancePool
  obtain ⟨q, hq, _, _, _, _, _, _, hSh'⟩ := b.bound.insurancePool
  have hQP : q = p := Option.some.inj (hq.symm.trans (hInsAcct.trans hp))
  have hShares : b.nav.insuranceShares = a.nav.insuranceShares := by
    rw [← hSh', hQP, hSh]
  unfold PoolNavState.insurance
  rw [hShares, mktInsEq.1, mktInsEq.2.1, mktInsEq.2.2]

#print axioms poolInsuranceStep_cash_ratio
#print axioms ins_rec_frame_preserves_nav
#print axioms ins_queue_dispatch_preserves_nav
#print axioms core_ownerRule_preserves_pool_shares
#print axioms core_ownerRule_preserves_receipt
#print axioms ins_commit_derives_buf_eq
#print axioms buf_commit_derives_ins_eq

end Percolator.Verify.TypedInsQueueNiSteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsQueueNiSteps."
