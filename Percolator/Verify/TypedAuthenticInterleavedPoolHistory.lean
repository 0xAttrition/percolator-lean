import Percolator.Verify.TypedAgavePoolHistoryProjection
import Percolator.Verify.TypedAuthenticModuleExec

/-!
Top-level unification for Issue #133: arbitrary interleavings of `VaultScopedStep` Core/Agave
transactions AND compiled `InsuranceModule.dispatch` insurance/buffer deposit/withdraw
transactions under `AuthenticCpi w hCpi` project directly to `CommittedPoolHistory` and
`history_pool_nav` — with:
- ZERO assumed Core CPI contracts (`CoreInsDepositAt`, `CoreBufDepositAt`, `CoreWithdrawAt`,
  `invContract`, `dispatchContract`, `InsDepositLayoutOk`, `InsWithdrawLayoutOk`),
- ZERO assumed intermediate `w.Inv` on Core/Agave steps,
- ZERO assumed share frames (`b.insuranceShares = a.insuranceShares`).
-/
namespace Percolator.Verify.TypedAuthenticInterleavedPoolHistory

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness Percolator.Verify.TypedCoreLiveOpsDischarge
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedCoreForeignPoolFrame Percolator.Verify.TypedAuthenticModuleExec
open Percolator.Verify.TypedAgavePoolHistoryProjection

/-- An interleaved chain trace combining raw `VaultScopedStep` Agave/Core steps with compiled
`InsuranceModule.dispatch` deposit/withdraw transactions under `AuthenticCpi w hCpi` (with ZERO
assumed CPI contracts, ZERO assumed layout invariants, and ZERO assumed Core share frames). -/
inductive InterleavedAgaveModuleTrace (w : TypedWorld) (t : Tracking w) :
    AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : InterleavedAgaveModuleTrace w t c c
  | agave {c0 c1 c2 : AccountDb} {sg : List Pubkey} {h : w.Step c1 c2 sg}
      (pre : InterleavedAgaveModuleTrace w t c0 c1)
      (sc : VaultScopedStep w h) (ok : AgaveStepPoolExact w t sc) :
      InterleavedAgaveModuleTrace w t c0 c2
  | insDeposit {c0 c1 : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {post : SvmState} {v : InsLiquidityAccounts}
      (pre : InterleavedAgaveModuleTrace w t c0 c1)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 1)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) = .ok () post)
      (hKind : peekPoolKind ACC_MEM_LO (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) =
        .ok 0 (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi))
      (hParse : v.Parsed ACC_MEM_LO (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi))
      (hPool : accKey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.pool = t.insPool)
      (hCore : accKey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.core = w.progId)
      (hMkt : accKey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.market = t.key)
      (hInvPost : w.Inv (commitTx c1 metas sg post))
      (hPost : ∀ s1 : Snapshot t, s1.chain = c1 →
        s1.nav.insurance = moduleInsState (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.market v.pool ∧
        ∃ s2 : Snapshot t, s2.chain = commitTx c1 metas sg post ∧
          (mktOf s2.nav.market).dex = w.dexKey ∧
          s2.nav.insurance = moduleInsState post v.market v.pool ∧
          s2.nav.buffer = s1.nav.buffer) :
      InterleavedAgaveModuleTrace w t c0 (commitTx c1 metas sg post)
  | insWithdraw {c0 c1 : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {post : SvmState} {v : InsLiquidityAccounts}
      (pre : InterleavedAgaveModuleTrace w t c0 c1)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) = .ok () post)
      (hKind : peekPoolKind ACC_MEM_LO (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) =
        .ok 0 (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi))
      (hParse : v.Parsed ACC_MEM_LO (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi))
      (hPool : accKey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.pool = t.insPool)
      (hCore : accKey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.core = w.progId)
      (hMkt : accKey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.market = t.key)
      (hOwn : accOwner (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.market = w.progId)
      (hMktLen : MktOff.size.toNat ≤
        ((serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64 (v.market + ABI.accDataLenOffset)).toNat)
      (hMagic : (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU32
        (v.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (hMktId : (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64
        (v.market.dataPtr + MktOff.marketId) =
        (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64 (v.pool.dataPtr + InsPoolOff.marketId))
      (hBurn : ((serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64 (v.ix.ptr + 1)).toNat <
        ((serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64
          (v.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (hInvPost : w.Inv (commitTx c1 metas sg post))
      (hPost : ∀ s1 : Snapshot t, s1.chain = c1 →
        s1.nav.insurance = moduleInsState (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.market v.pool ∧
        ∃ s2 : Snapshot t, s2.chain = commitTx c1 metas sg post ∧
          (mktOf s2.nav.market).dex = w.dexKey ∧
          s2.nav.insurance = moduleInsState post v.market v.pool ∧
          s2.nav.buffer = s1.nav.buffer) :
      InterleavedAgaveModuleTrace w t c0 (commitTx c1 metas sg post)
  | bufDeposit {c0 c1 : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {post : SvmState} {v : InsLiquidityAccounts}
      (pre : InterleavedAgaveModuleTrace w t c0 c1)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 1)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) = .ok () post)
      (hKind : peekPoolKind ACC_MEM_LO (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) =
        .ok 1 (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi))
      (hParse : v.Parsed ACC_MEM_LO (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi))
      (hPool : accKey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.pool = t.bufPool)
      (hCore : accKey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.core = w.progId)
      (hMkt : accKey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.market = t.key)
      (hMktOwn : readPubkey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.market.ownerPtr = w.progId)
      (hInvPost : w.Inv (commitTx c1 metas sg post))
      (hPost : ∀ s1 : Snapshot t, s1.chain = c1 →
        s1.nav.buffer.cash =
          ((serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64 (v.market.dataPtr + MktOff.buffer)).toNat ∧
        s1.nav.buffer.totalShares =
          ((serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64
            (v.pool.dataPtr + InsPoolOff.totalShares)).toNat ∧
        ∃ s2 : Snapshot t, s2.chain = commitTx c1 metas sg post ∧
          (mktOf s2.nav.market).dex = w.dexKey ∧
          s2.nav.buffer = moduleBufPost post v.pool v.market
            ((serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64 (v.ix.ptr + 1)).toNat 0 s1.nav.buffer ∧
          s2.nav.insurance = s1.nav.insurance) :
      InterleavedAgaveModuleTrace w t c0 (commitTx c1 metas sg post)
  | bufWithdraw {c0 c1 : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {post : SvmState} {v : InsLiquidityAccounts}
      (pre : InterleavedAgaveModuleTrace w t c0 c1)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) = .ok () post)
      (hKind : peekPoolKind ACC_MEM_LO (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) =
        .ok 1 (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi))
      (hParse : v.Parsed ACC_MEM_LO (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi))
      (hPool : accKey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.pool = t.bufPool)
      (hCore : accKey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.core = w.progId)
      (hMkt : accKey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.market = t.key)
      (hMktOwn : readPubkey (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi) v.market.ownerPtr = w.progId)
      (hMktLen : MktOff.size.toNat ≤
        ((serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64 (v.market + ABI.accDataLenOffset)).toNat)
      (hMagic : (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU32
        (v.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (hMktId : (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64
        (v.market.dataPtr + MktOff.marketId) =
        (serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64 (v.pool.dataPtr + InsPoolOff.marketId))
      (hInvPost : w.Inv (commitTx c1 metas sg post))
      (hPost : ∀ s1 : Snapshot t, s1.chain = c1 →
        s1.nav.buffer.cash =
          ((serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64 (v.market.dataPtr + MktOff.buffer)).toNat ∧
        s1.nav.buffer.totalShares =
          ((serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64
            (v.pool.dataPtr + InsPoolOff.totalShares)).toNat ∧
        ((serializeTxWithCpi c1 metas sg ix t.moduleId hCpi).readU64 (v.ix.ptr + 1)).toNat <
          s1.nav.buffer.totalShares ∧
        ∃ s2 : Snapshot t, s2.chain = commitTx c1 metas sg post ∧
          (mktOf s2.nav.market).dex = w.dexKey ∧
          s2.nav.buffer = moduleBufPost post v.pool v.market 0
            (s1.nav.buffer.cash - (post.readU64 (v.market.dataPtr + MktOff.buffer)).toNat) s1.nav.buffer ∧
          s2.nav.insurance = s1.nav.insurance) :
      InterleavedAgaveModuleTrace w t c0 (commitTx c1 metas sg post)

/-- Every interleaved Agave + authentic `InsuranceModule.dispatch` trace projects directly to a
`CommittedPoolHistory`, deriving every Core CPI contract from `AuthenticCpi w hCpi` and every
Core `w.Inv`, `Bound`, and share frame automatically. -/
theorem interleaved_agave_module_projects_committedPoolHistory {w : TypedWorld} {t : Tracking w}
    {c0 cN : AccountDb} (tr : InterleavedAgaveModuleTrace w t c0 cN) (env : ModuleEnv w t)
    (hInv0 : w.Inv c0) (s0 : Snapshot t) (hCh0 : s0.chain = c0)
    (hDex0 : (mktOf s0.nav.market).dex = w.dexKey) :
    ∃ (log : List (Snapshot t × Snapshot t)) (sN : Snapshot t),
      sN.chain = cN ∧ w.Inv cN ∧ (mktOf sN.nav.market).dex = w.dexKey ∧
      CommittedPoolHistory t s0 log sN := by
  induction tr with
  | refl => exact ⟨[], s0, hCh0, hCh0 ▸ hInv0, hDex0, .refl s0⟩
  | agave _ _ ok ih =>
    obtain ⟨log, s1, hCh1, hInv1, hDex1, hHist⟩ := ih
    cases hCh1
    obtain ⟨s2, hCh2, hInv2, hDex2, hCps⟩ := agave_step_exact_next ok env hInv1 hDex1
    exact ⟨log ++ [(s1, s2)], s2, hCh2, hInv2, hDex2, hHist.snoc hCps⟩
  | insDeposit _ hB hAuth hLen hOp hDisp hKind hParse hPool hCore hMkt hInv2 hPost ih =>
    obtain ⟨log, s1, hCh1, -, -, hHist⟩ := ih
    cases hCh1
    obtain ⟨hPreIns, s2, hCh2, hDex2, hPostIns, hBufEq⟩ := hPost s1 rfl
    have hExec := authentic_insuranceExecution_deposit (cap := t.cap) hB hAuth hLen hOp hDisp
      hKind hParse hPool hCore hMkt
    dsimp only at hExec
    rw [← hPreIns, ← hPostIns] at hExec
    exact ⟨log ++ [(s1, s2)], s2, hCh2, hInv2, hDex2,
      hHist.snoc (.insurance hB hAuth hCh2 hExec hBufEq)⟩
  | insWithdraw _ hB hAuth hLen hOp hDisp hKind hParse hPool hCore hMkt hOwn hML hMag hMid hBurn
      hInv2 hPost ih =>
    obtain ⟨log, s1, hCh1, -, -, hHist⟩ := ih
    cases hCh1
    obtain ⟨hPreIns, s2, hCh2, hDex2, hPostIns, hBufEq⟩ := hPost s1 rfl
    have hExec := authentic_insuranceExecution_withdraw (cap := t.cap) hB hAuth env.modNeCore
      hLen hOp hDisp hKind hParse hPool hCore hMkt hOwn hML hMag hMid hBurn
    dsimp only at hExec
    rw [← hPreIns, ← hPostIns] at hExec
    exact ⟨log ++ [(s1, s2)], s2, hCh2, hInv2, hDex2,
      hHist.snoc (.insurance hB hAuth hCh2 hExec hBufEq)⟩
  | bufDeposit _ hB hAuth hLen hOp hDisp hKind hParse hPool hCore hMkt hMO hInv2 hPost ih =>
    obtain ⟨log, s1, hCh1, -, -, hHist⟩ := ih
    cases hCh1
    obtain ⟨hCash, hSh, s2, hCh2, hDex2, hPostBuf, hInsEq⟩ := hPost s1 rfl
    have hExec := authentic_bufferExecution_deposit hB hAuth hLen hOp hDisp hKind hParse hPool
      hCore hMkt hMO hCash hSh
    dsimp only at hExec
    rw [← hPostBuf] at hExec
    exact ⟨log ++ [(s1, s2)], s2, hCh2, hInv2, hDex2,
      hHist.snoc (.buffer hB hAuth hCh2 hExec hInsEq)⟩
  | bufWithdraw _ hB hAuth hLen hOp hDisp hKind hParse hPool hCore hMkt hMO hML hMag hMid
      hInv2 hPost ih =>
    obtain ⟨log, s1, hCh1, -, -, hHist⟩ := ih
    cases hCh1
    obtain ⟨hCash, hSh, hRet, s2, hCh2, hDex2, hPostBuf, hInsEq⟩ := hPost s1 rfl
    have hExec := authentic_bufferExecution_withdraw hB hAuth env.modNeCore hLen hOp hDisp hKind
      hParse hPool hCore hMkt hMO hML hMag hMid hCash hSh hRet
    dsimp only at hExec
    rw [← hPostBuf] at hExec
    exact ⟨log ++ [(s1, s2)], s2, hCh2, hInv2, hDex2,
      hHist.snoc (.buffer hB hAuth hCh2 hExec hInsEq)⟩

/-- End-to-end pool NAV theorem over interleaved Agave/Core + authentic `InsuranceModule.dispatch`
traces: yields `CommittedPoolHistory`, `InsPoolTrace`, `BufferTrace`, `Good`, insurance NAV
monotonicity, and exact buffer cash conservation directly via `history_pool_nav`. -/
theorem interleaved_agave_module_pool_nav {w : TypedWorld} {t : Tracking w}
    {c0 cN : AccountDb} (tr : InterleavedAgaveModuleTrace w t c0 cN) (env : ModuleEnv w t)
    (hInv0 : w.Inv c0) (s0 : Snapshot t) (hCh0 : s0.chain = c0)
    (hDex0 : (mktOf s0.nav.market).dex = w.dexKey) (zero : ResolvedFrontedZero s0.nav.market)
    (positive : 0 < s0.nav.insuranceShares) (bufPositive : 0 < s0.nav.buffer.totalShares) :
    ∃ (log : List (Snapshot t × Snapshot t)) (sN : Snapshot t),
      sN.chain = cN ∧ w.Inv cN ∧ CommittedPoolHistory t s0 log sN ∧
      InsPoolTrace t.cap s0.nav.insurance sN.nav.insurance ∧
      BufferTrace s0.nav.buffer sN.nav.buffer ∧ sN.nav.Good ∧
      (acctMktStatus s0.nav.market ≠ STATUS_RESOLVED → acctMktStatus sN.nav.market ≠ STATUS_RESOLVED →
        ((acctMktInsurance s0.nav.market).toNat + (acctMktInsFronted s0.nav.market).toNat) *
            sN.nav.insuranceShares ≤
          ((acctMktInsurance sN.nav.market).toNat + (acctMktInsFronted sN.nav.market).toNat) *
            s0.nav.insuranceShares) ∧
      s0.nav.buffer.cash + (sN.nav.buffer.cumIn - s0.nav.buffer.cumIn) =
        sN.nav.buffer.cash + (sN.nav.buffer.cumOut - s0.nav.buffer.cumOut) +
          (sN.nav.buffer.cumCharged - s0.nav.buffer.cumCharged) := by
  obtain ⟨log, sN, hChN, hInvN, -, hHist⟩ :=
    interleaved_agave_module_projects_committedPoolHistory tr env hInv0 s0 hCh0 hDex0
  obtain ⟨hIns, hBuf, hGood, -, hMono, hCash⟩ := history_pool_nav hHist zero positive bufPositive
  exact ⟨log, sN, hChN, hInvN, hHist, hIns, hBuf, hGood, hMono, hCash⟩

#print axioms interleaved_agave_module_projects_committedPoolHistory
#print axioms interleaved_agave_module_pool_nav

end Percolator.Verify.TypedAuthenticInterleavedPoolHistory
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticInterleavedPoolHistory."
