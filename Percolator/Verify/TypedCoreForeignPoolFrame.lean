import Percolator.Verify.TypedComposition
import Percolator.Verify.TypedCoreLiveFrameVault
import Percolator.Verify.TypedCoreLiveFrameSimple
import Percolator.Verify.TypedCoreLiveFrameTradeA
import Percolator.Verify.TypedCoreLiveFrameLiq
import Percolator.Verify.TypedCoreLiveFrameMatcher

/-!
Unified foreign-account framing, `Market.marketId` preservation, `w.Inv`/`w.Frozen` derivation,
share-frame derivation (`b.insuranceShares = a.insuranceShares`), and `CommittedPoolStep.typed`
construction across ALL 21 compiled Core `LiveOp` handlers.
-/
namespace Percolator.Verify.TypedCoreForeignPoolFrame

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedBufferNavAndBounty Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedCoreLiveFrameVault Percolator.Verify.TypedCoreLiveFrameSimple
open Percolator.Verify.TypedCoreLiveFrameTradeA Percolator.Verify.TypedCoreLiveFrameLiq
open Percolator.Verify.TypedCoreMatcherHelpers Percolator.Verify.TypedCoreLiveFrameMatcher

/-- Every non-matcher Core `LiveOp` (20 of 21) satisfies `CoreOpFrames`. -/
theorem core_nonMatcher_liveOp_frames (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (op : LiveOp) (hNe : op ≠ .tradeWithMatcher)
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hRun : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    CoreOpFrames w.progId c (commitTx c metas sg post) := by
  cases op with
  | depositCollateral | withdrawCollateral | depositInsurance | withdrawInsurance
  | claimReward | depositBuffer | withdrawBuffer =>
    exact vaultOps_coreOpFrames _ (by simp) hB hPol w.hProgNe2022 hRun
  | initDex | createMarket | updateOracle | initPortfolio
  | startWindDown | resolveMarket | closeAccount | setPortfolioMatcher =>
    exact simpleOps_coreOpFrames _ (by simp) hB hPol h22 w.hProgNe2022 hRun
  | refreshLeg | clearDeadLeg | claimResolved | trade =>
    exact cpiFreeTrade_coreOpFrames w _ (by simp) hB hRun
  | liquidate =>
    exact liquidate_coreOpFrames hB hPol w.hProgNe2022 hRun
  | tradeWithMatcher =>
    exact absurd rfl hNe

/-- ALL 21 Core `LiveOp` handlers preserve `Market.marketId` on every live market unconditionally. -/
theorem core_liveOp_preserves_marketId (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (op : LiveOp) (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hRun : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {k : Pubkey} {m1 m2 : ChainAcct} (h1 : c.accts k = some m1)
    (h2 : (commitTx c metas sg post).accts k = some m2)
    (l1 : isLiveMktAcct w.progId m1) (l2 : isLiveMktAcct w.progId m2) :
    byteArrayReadU64 m2.data MktOff.marketId.toNat =
      byteArrayReadU64 m1.data MktOff.marketId.toNat := by
  by_cases hm : op = .tradeWithMatcher
  · subst hm
    exact (tradeWithMatcher_frames_aux hB hPol hRun).2 k m1 m2 h1 h2 l1 l2
  · exact (core_nonMatcher_liveOp_frames w op hm hB hPol h22 hRun).2 k m1 m2 h1 h2 l1 l2

/-- ALL 21 Core `LiveOp` handlers preserve `owner` and `data` of every initialized foreign account
(`owner ∉ {w.progId, splTokenProgId, splToken2022ProgId}`), needing only `MatcherPreservesModule`
OR post-magic `≠ MAGIC_MRET` in the `.tradeWithMatcher` case. -/
theorem core_liveOp_preserves_foreign_acct (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (op : LiveOp) (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hRun : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {k : Pubkey} {a : ChainAcct} (ha : c.accts k = some a)
    (ho : a.owner ≠ w.progId) (hNSpl : a.owner ≠ splTokenProgId)
    (hN22 : a.owner ≠ splToken2022ProgId) (hPos : 0 < a.data.size)
    (hMag : byteArrayReadU32 a.data 0 ≠ 0)
    (hMatcher : op = .tradeWithMatcher → MatcherPreservesModule a.owner hCpi ∨
      ∃ a', (commitTx c metas sg post).accts k = some a' ∧
        4 ≤ a'.data.size ∧ byteArrayReadU32 a'.data 0 ≠ MAGIC_MRET) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
  by_cases hm : op = .tradeWithMatcher
  · subst hm
    exact (tradeWithMatcher_frames_aux hB hPol hRun).1 k a ha ho (hMatcher rfl)
  · exact (core_nonMatcher_liveOp_frames w op hm hB hPol h22 hRun).1 k a ha ho hNSpl hN22 hPos hMag

/-- Every `TypedChainStep` derives `w.Inv d ∧ w.Frozen c d` from `w.Inv c` via `waveHandlers w`. -/
theorem typedChainStep_preserves_inv_frozen {w : TypedWorld} {k : StepKind} {c d : AccountDb}
    (step : TypedChainStep w k c d) (hInv : w.Inv c) : w.Inv d ∧ w.Frozen c d :=
  let sf := step.facts (TypedComposition.waveHandlers w) hInv
  ⟨sf.1, sf.2.1⟩

/-- Any Core `LiveOp` preserves `PoolBound` (exact same `shares`, `owner`, `data`, and `marketId`). -/
theorem core_liveOp_preserves_poolBound {w : TypedWorld} {t : Tracking w}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} (op : LiveOp)
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hRun : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    (hMod : t.moduleId ≠ w.progId ∧ t.moduleId ≠ splTokenProgId ∧ t.moduleId ≠ splToken2022ProgId)
    {pool : Pubkey} {kind : UInt8} {m1 m2 : ChainAcct} {shares : Nat}
    (hPB : PoolBound t c pool kind m1 shares)
    (hm1 : c.accts t.key = some m1) (hm2 : (commitTx c metas sg post).accts t.key = some m2)
    (l1 : isLiveMktAcct w.progId m1) (l2 : isLiveMktAcct w.progId m2)
    (hMatch : op = .tradeWithMatcher → MatcherPreservesModule t.moduleId hCpi ∨
      ∃ p', (commitTx c metas sg post).accts pool = some p' ∧
        4 ≤ p'.data.size ∧ byteArrayReadU32 p'.data 0 ≠ MAGIC_MRET) :
    PoolBound t (commitTx c metas sg post) pool kind m2 shares := by
  obtain ⟨p, hp, hOwn, hSz, hMag, hKind, hMkt, hMid, hSh⟩ := hPB
  have hPos : 0 < p.data.size := Nat.lt_of_lt_of_le (by decide : 0 < InsPoolOff.size.toNat) hSz
  have hMagNz : byteArrayReadU32 p.data 0 ≠ 0 := hMag ▸ (by decide : MAGIC_INS_POOL ≠ 0)
  obtain ⟨p', hp', hOwn', hData'⟩ := core_liveOp_preserves_foreign_acct w op hB hPol h22 hRun hp
    (hOwn ▸ hMod.1) (hOwn ▸ hMod.2.1) (hOwn ▸ hMod.2.2) hPos hMagNz (hOwn ▸ hMatch)
  have hMidEq := core_liveOp_preserves_marketId w op hB hPol h22 hRun hm1 hm2 l1 l2
  exact ⟨p', hp', hOwn'.trans hOwn, hData' ▸ hSz, hData' ▸ hMag, hData' ▸ hKind, hData' ▸ hMkt,
    (hData' ▸ hMid).trans hMidEq.symm, hData' ▸ hSh⟩

/-- Derive the share frames (`b.insuranceShares = a.insuranceShares` and
`b.buffer.totalShares = a.buffer.totalShares`) and construct `TypedBoundary.live` directly from
pre/post `Bound`, with ZERO assumed share frames and ZERO `MatcherPreservesModule` hypothesis! -/
theorem typedBoundary_live_derived {w : TypedWorld} {t : Tracking w}
    {op : LiveOp} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    {bounds : AgaveTxBounds c metas sg ix} {policy : CpiPolicyAgave w.progId hCpi}
    {token2022 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi}
    {signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg}
    {run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post}
    {scope : w.VaultSeedScope op metas} {a b : PoolNavState}
    (inv : w.Inv c) (before : Bound t c a) (after : Bound t (commitTx c metas sg post) b)
    (hMod : t.moduleId ≠ w.progId ∧ t.moduleId ≠ splTokenProgId ∧ t.moduleId ≠ splToken2022ProgId)
    (insUnsigned : t.insPool ∉ sg) (bufUnsigned : t.bufPool ∉ sg)
    (buffer : b.buffer = bufferLawPost a.buffer (acctMktBuffer b.market).toNat) :
    b.insuranceShares = a.insuranceShares ∧ b.buffer.totalShares = a.buffer.totalShares ∧
      TypedBoundary t
        (.live op c metas sg ix hCpi post bounds policy token2022 signer run scope) a b := by
  have poolShEq {pool : Pubkey} {kind : UInt8} {s1 s2 : Nat}
      (h1 : PoolBound t c pool kind a.market s1)
      (h2 : PoolBound t (commitTx c metas sg post) pool kind b.market s2) : s2 = s1 := by
    obtain ⟨q, hq, _, hqSz, hqMag, -, -, -, hqSh⟩ := h2
    have hPostM : 4 ≤ q.data.size ∧ byteArrayReadU32 q.data 0 ≠ MAGIC_MRET :=
      ⟨Nat.le_trans (by decide : 4 ≤ InsPoolOff.size.toNat) hqSz, hqMag ▸ by decide⟩
    obtain ⟨p', hp', -, -, -, -, -, -, hpSh⟩ := core_liveOp_preserves_poolBound op bounds policy
      token2022 run hMod h1 before.market after.market before.live after.live
      (fun _ => Or.inr ⟨q, hq, hPostM.1, hPostM.2⟩)
    cases Option.some.inj (hq.symm.trans hp')
    exact hqSh.symm.trans hpSh
  have hIns := poolShEq before.insurancePool after.insurancePool
  have hBuf := poolShEq before.bufferPool after.bufferPool
  exact ⟨hIns, hBuf, @TypedBoundary.live w t op c metas sg ix hCpi post bounds policy token2022
    signer run scope a b inv insUnsigned bufUnsigned hIns buffer⟩

private theorem isMktAcct_of_live {pid : Pubkey} {a : ChainAcct} (h : isLiveMktAcct pid a) :
    IsMktAcct pid a := h

private theorem live_of_isMktAcct {pid : Pubkey} {a : ChainAcct} (h : IsMktAcct pid a) :
    isLiveMktAcct pid a := h

/-- Given a live `TypedChainStep` from a snapshot `s` with `w.Inv s.chain` and tracked market in
`w.dexKey` not retired by this step, construct the post-snapshot `s'` and `CommittedPoolStep.typed`
deriving `w.Inv`, `Bound` (all 9 fields), and both share frames from scratch! -/
theorem core_liveOp_next_snapshot {w : TypedWorld} {t : Tracking w}
    {op : LiveOp} {s : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    {bounds : AgaveTxBounds s.chain metas sg ix} {policy : CpiPolicyAgave w.progId hCpi}
    {token2022 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi}
    {signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg}
    {run : op.handler ACC_MEM_LO (serializeTxWithCpi s.chain metas sg ix w.progId hCpi) = .ok () post}
    {scope : w.VaultSeedScope op metas}
    (inv : w.Inv s.chain) (hDex : (mktOf s.nav.market).dex = w.dexKey)
    (hMod : t.moduleId ≠ w.progId ∧ t.moduleId ≠ splTokenProgId ∧ t.moduleId ≠ splToken2022ProgId)
    (hMatch : op = .tradeWithMatcher → MatcherPreservesModule t.moduleId hCpi)
    (insUnsigned : t.insPool ∉ sg) (bufUnsigned : t.bufPool ∉ sg)
    (hNotRet : ∀ a, (commitTx s.chain metas sg post).accts t.key = some a → ¬ IsRetiredAcct w.progId a) :
    ∃ s' : Snapshot t,
      s'.chain = commitTx s.chain metas sg post ∧
      w.Inv s'.chain ∧ (mktOf s'.nav.market).dex = w.dexKey ∧
      CommittedPoolStep t s s' ∧
      s'.nav.insuranceShares = s.nav.insuranceShares ∧
      s'.nav.buffer.totalShares = s.nav.buffer.totalShares := by
  let step : TypedChainStep w (.live op) s.chain (commitTx s.chain metas sg post) :=
    .live op s.chain metas sg ix hCpi post bounds policy token2022 signer run scope
  obtain ⟨hInv', hFrz⟩ := typedChainStep_preserves_inv_frozen step inv
  obtain ⟨m2, hm2, hCase⟩ := hFrz.2.1 t.key s.nav.market s.bound.market
    (isMktAcct_of_live s.bound.live) hDex
  rcases hCase with ⟨hM2, hDex2, hFrozen⟩ | hRet
  · have hLive2 : isLiveMktAcct w.progId m2 := live_of_isMktAcct hM2
    have hMid2 : byteArrayReadU64 m2.data MktOff.marketId.toNat = t.marketId :=
      (core_liveOp_preserves_marketId w op bounds policy token2022 run s.bound.market hm2
        s.bound.live hLive2).trans s.bound.marketId
    have hAuthEq : mktAuthKeys (mktOf m2) = mktAuthKeys (mktOf s.nav.market) :=
      congrArg Prod.fst hFrozen
    have hRulesEq : marketRules (mktOf m2) = marketRules (mktOf s.nav.market) :=
      congrArg Prod.snd hFrozen
    have hInsAuth : acctMktInsuranceAuth m2 = t.insPool :=
      (congrArg (fun x => x.2.1) hAuthEq).trans s.bound.insuranceAuthority
    have hBufAuth : acctMktBufferAuth m2 = t.bufPool :=
      (congrArg (fun x => x.2.2.1) hAuthEq).trans s.bound.bufferAuthority
    have hCap : (acctMktMaxFrontBps m2).toNat = t.cap :=
      (congrArg (fun x => x.maxFrontBps.toNat) hRulesEq).trans s.bound.cap
    have hPBIns : PoolBound t (commitTx s.chain metas sg post) t.insPool 0 m2 s.nav.insuranceShares :=
      core_liveOp_preserves_poolBound op bounds policy token2022 run hMod s.bound.insurancePool
        s.bound.market hm2 s.bound.live hLive2 (fun h => Or.inl (hMatch h))
    have hPBBuf : PoolBound t (commitTx s.chain metas sg post) t.bufPool 1 m2 s.nav.buffer.totalShares :=
      core_liveOp_preserves_poolBound op bounds policy token2022 run hMod s.bound.bufferPool
        s.bound.market hm2 s.bound.live hLive2 (fun h => Or.inl (hMatch h))
    let nav' : PoolNavState :=
      ⟨m2, s.nav.insuranceShares, bufferLawPost s.nav.buffer (acctMktBuffer m2).toNat⟩
    have hBound' : Bound t (commitTx s.chain metas sg post) nav' :=
      ⟨hm2, hLive2, hMid2, hInsAuth, hBufAuth, hCap, hPBIns, hPBBuf, rfl⟩
    let s' : Snapshot t := ⟨commitTx s.chain metas sg post, nav', hBound'⟩
    exact ⟨s', rfl, hInv', hDex2,
      .typed step (@TypedBoundary.live w t op s.chain metas sg ix hCpi post bounds policy token2022
        signer run scope s.nav s'.nav inv insUnsigned bufUnsigned rfl rfl), rfl, rfl⟩
  · exact absurd hRet (hNotRet m2 hm2)

#print axioms core_liveOp_preserves_marketId
#print axioms core_liveOp_preserves_foreign_acct
#print axioms typedChainStep_preserves_inv_frozen
#print axioms typedBoundary_live_derived
#print axioms core_liveOp_next_snapshot

end Percolator.Verify.TypedCoreForeignPoolFrame
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreForeignPoolFrame."
