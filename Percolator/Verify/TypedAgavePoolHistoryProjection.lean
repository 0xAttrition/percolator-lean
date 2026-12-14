import Percolator.Verify.TypedCoreForeignPoolFrame

/-!
End-to-end projection of Agave traces (`w.AgaveTrace` / `VaultScopedTrace`) directly to
`CommittedPoolHistory` and `history_pool_nav`, deriving `w.Inv`, `w.Frozen`, `Bound`, and
share frames at every step across all 21 compiled Core `LiveOp`s, plus the generalized
lamport-increasing external-tx NAV theorem.
-/
namespace Percolator.Verify.TypedAgavePoolHistoryProjection
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness Percolator.Verify.TypedCoreLiveOpsDischarge
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedCoreMatcherHelpers Percolator.Verify.TypedCoreForeignPoolFrame
/-- Static deployment separation for a tracked market and its insurance/buffer module PDAs. -/
structure ModuleEnv (w : TypedWorld) (t : Tracking w) : Prop where
  modNeCore : t.moduleId ≠ w.progId
  modNeSpl : t.moduleId ≠ splTokenProgId
  modNe22 : t.moduleId ≠ splToken2022ProgId
  modNeSys : t.moduleId ≠ systemProgId
  insOffCurve : w.isOffCurve t.insPool
  insNotInbound : ¬ w.allowedInboundPdas t.insPool
  bufOffCurve : w.isOffCurve t.bufPool
  bufNotInbound : ¬ w.allowedInboundPdas t.bufPool
theorem ModuleEnv.modSep {w : TypedWorld} {t : Tracking w} (env : ModuleEnv w t) :
    t.moduleId ≠ w.progId ∧ t.moduleId ≠ splTokenProgId ∧ t.moduleId ≠ splToken2022ProgId :=
  ⟨env.modNeCore, env.modNeSpl, env.modNe22⟩
theorem not_mem_extSigners {w : TypedWorld} {sg : List Pubkey}
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    {k : Pubkey} (hOff : w.isOffCurve k) (hNot : ¬ w.allowedInboundPdas k) : k ∉ sg :=
  fun hMem => (hSig k hMem).elim (fun h => h.2 hOff) (fun h => hNot h.1)
/-- Per-step admissibility on `VaultScopedStep` (allows lamport-increasing external txs). -/
inductive AgaveStepPoolOk (w : TypedWorld) (t : Tracking w) :
    {c1 c2 : AccountDb} → {sg : List Pubkey} → {h : w.Step c1 c2 sg} → VaultScopedStep w h → Prop where
  | tick {c1 c2 hSlot hAccts} : AgaveStepPoolOk w t (.tick (c := c1) (c' := c2) hSlot hAccts)
  | external {c1 c2 ext hNe hExt} (hExtNeMod : ext ≠ t.moduleId) :
      AgaveStepPoolOk w t (.external (c := c1) (c' := c2) ext hNe hExt)
  | targetTx {c1 metas sg ix hB hSign hScope}
      (hNotRet : ∀ a, (executeChainTxnWithCpi c1 w.progId Core.dispatch metas sg ix
        defaultCpiHandler).accts t.key = some a → ¬ IsRetiredAcct w.progId a) :
      AgaveStepPoolOk w t (.targetTx (c := c1) (metas := metas) (sg := sg) (ix := ix) hB hSign hScope)
  | inboundCpi {c1 metas sg ix hB hSign hScope}
      (hNotRet : ∀ a, (executeChainTxnWithCpi c1 w.progId Core.dispatch metas sg ix
        defaultCpiHandler).accts t.key = some a → ¬ IsRetiredAcct w.progId a) :
      AgaveStepPoolOk w t (.inboundCpi (c := c1) (metas := metas) (sg := sg) (ix := ix) hB hSign hScope)
  | matcherTx {c1 metas sg ix hCpi hPol h22 hGuard hB hSign hScope}
      (hMatcher : MatcherPreservesModule t.moduleId hCpi)
      (hNotRet : ∀ a, (executeChainTxnWithCpi c1 w.progId Core.dispatch metas sg ix
        hCpi).accts t.key = some a → ¬ IsRetiredAcct w.progId a) :
      AgaveStepPoolOk w t (.matcherTx (c := c1) (metas := metas) (sg := sg) (ix := ix) (hCpi := hCpi)
        hPol h22 hGuard hB hSign hScope)
/-- Stronger admissibility where external steps preserve exact accounts on `{t.key, t.insPool, t.bufPool}`. -/
inductive AgaveStepPoolExact (w : TypedWorld) (t : Tracking w) :
    {c1 c2 : AccountDb} → {sg : List Pubkey} → {h : w.Step c1 c2 sg} → VaultScopedStep w h → Prop where
  | tick {c1 c2 hSlot hAccts} : AgaveStepPoolExact w t (.tick (c := c1) (c' := c2) hSlot hAccts)
  | external {c1 c2 ext hNe hExt}
      (hMkt : c2.accts t.key = c1.accts t.key) (hIns : c2.accts t.insPool = c1.accts t.insPool)
      (hBuf : c2.accts t.bufPool = c1.accts t.bufPool) :
      AgaveStepPoolExact w t (.external (c := c1) (c' := c2) ext hNe hExt)
  | targetTx {c1 metas sg ix hB hSign hScope}
      (hNotRet : ∀ a, (executeChainTxnWithCpi c1 w.progId Core.dispatch metas sg ix
        defaultCpiHandler).accts t.key = some a → ¬ IsRetiredAcct w.progId a) :
      AgaveStepPoolExact w t (.targetTx (c := c1) (metas := metas) (sg := sg) (ix := ix) hB hSign hScope)
  | inboundCpi {c1 metas sg ix hB hSign hScope}
      (hNotRet : ∀ a, (executeChainTxnWithCpi c1 w.progId Core.dispatch metas sg ix
        defaultCpiHandler).accts t.key = some a → ¬ IsRetiredAcct w.progId a) :
      AgaveStepPoolExact w t (.inboundCpi (c := c1) (metas := metas) (sg := sg) (ix := ix) hB hSign hScope)
  | matcherTx {c1 metas sg ix hCpi hPol h22 hGuard hB hSign hScope}
      (hMatcher : MatcherPreservesModule t.moduleId hCpi)
      (hNotRet : ∀ a, (executeChainTxnWithCpi c1 w.progId Core.dispatch metas sg ix
        hCpi).accts t.key = some a → ¬ IsRetiredAcct w.progId a) :
      AgaveStepPoolExact w t (.matcherTx (c := c1) (metas := metas) (sg := sg) (ix := ix) (hCpi := hCpi)
        hPol h22 hGuard hB hSign hScope)
/-- Lift `AgaveStepPoolOk` along a `VaultScopedTrace`. -/
inductive AgaveTracePoolOk (w : TypedWorld) (t : Tracking w) :
    {c0 cN : AccountDb} → {tr : w.AgaveTrace c0 cN} → VaultScopedTrace w tr → Prop where
  | refl (c : AccountDb) : AgaveTracePoolOk w t (.refl c)
  | step {c0 c1 c2 : AccountDb} {sg : List Pubkey} {tr : w.AgaveTrace c0 c1} {h : w.Step c1 c2 sg}
      {pre : VaultScopedTrace w tr} {sc : VaultScopedStep w h}
      (hPre : AgaveTracePoolOk w t pre) (hStep : AgaveStepPoolOk w t sc) : AgaveTracePoolOk w t (.step pre sc)
/-- Lift `AgaveStepPoolExact` along a `VaultScopedTrace`. -/
inductive AgaveTracePoolExact (w : TypedWorld) (t : Tracking w) :
    {c0 cN : AccountDb} → {tr : w.AgaveTrace c0 cN} → VaultScopedTrace w tr → Prop where
  | refl (c : AccountDb) : AgaveTracePoolExact w t (.refl c)
  | step {c0 c1 c2 : AccountDb} {sg : List Pubkey} {tr : w.AgaveTrace c0 c1} {h : w.Step c1 c2 sg}
      {pre : VaultScopedTrace w tr} {sc : VaultScopedStep w h}
      (hPre : AgaveTracePoolExact w t pre) (hStep : AgaveStepPoolExact w t sc) :
      AgaveTracePoolExact w t (.step pre sc)
private theorem exec_core_step_next {w : TypedWorld} {t : Tracking w} {s : Snapshot t}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (env : ModuleEnv w t) (hInv : w.Inv s.chain) (hDex : (mktOf s.nav.market).dex = w.dexKey)
    (hB : AgaveTxBounds s.chain metas sg ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hScope : w.TxVaultScope s.chain metas sg ix hCpi)
    (hMatch : MatcherPreservesModule t.moduleId hCpi)
    (hNotRet : ∀ a, (executeChainTxnWithCpi s.chain w.progId Core.dispatch metas sg ix
      hCpi).accts t.key = some a → ¬ IsRetiredAcct w.progId a) :
    ∃ s' : Snapshot t,
      s'.chain = executeChainTxnWithCpi s.chain w.progId Core.dispatch metas sg ix hCpi ∧
      w.Inv (executeChainTxnWithCpi s.chain w.progId Core.dispatch metas sg ix hCpi) ∧
      (mktOf s'.nav.market).dex = w.dexKey ∧ CommittedPoolStep t s s' := by
  cases hR : Core.dispatch ACC_MEM_LO (serializeTxWithCpi s.chain metas sg ix w.progId hCpi) with
  | err _ _ =>
    have hEq : executeChainTxnWithCpi s.chain w.progId Core.dispatch metas sg ix hCpi = s.chain := by
      unfold executeChainTxnWithCpi
      simp only [hR]
    exact ⟨s, hEq.symm, hEq.symm ▸ hInv, hDex,
      .typed (.failed s.chain) (.idle (.failed s.chain) rfl rfl rfl ⟨rfl, rfl, rfl⟩)⟩
  | ok u post =>
    cases u
    have hEq : executeChainTxnWithCpi s.chain w.progId Core.dispatch metas sg ix hCpi =
        commitTx s.chain metas sg post := by
      unfold executeChainTxnWithCpi
      simp only [hR]
    obtain ⟨op, _, _, slice, _, _, hParse, hLen, hCode, hH⟩ := dispatch_ok_exists_op hR
    have valid := serializeTxWithCpi_valid_input_of_bounds s.chain metas sg ix w.progId hCpi hB
    have hSlice : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs s.chain metas sg) + 8, UInt64.ofNat ix.size⟩ :=
      congrArg (fun x => x.2.2.1) (SvmStep.ok.inj (hParse.symm.trans valid.parseIxOnly_valid)).1
    subst slice
    have hFit : 0 < ix.size := Nat.lt_of_lt_of_le hLen (Nat.mod_le ..)
    have hByte := ChainLiveness.serializeTx_ix_readU8 s.chain metas sg ix w.progId hB 0 hFit
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hByte
    have hSc := hScope op post (hByte.symm.trans hCode) hR
    obtain ⟨s', hCh, hInv', hDex', hCps, -, -⟩ := core_liveOp_next_snapshot (s := s) (op := op)
      (bounds := hB) (policy := hPol) (token2022 := h22) (signer := hSign) (run := hH) (scope := hSc)
      hInv hDex env.modSep (fun _ => hMatch)
      (not_mem_extSigners hSign env.insOffCurve env.insNotInbound)
      (not_mem_extSigners hSign env.bufOffCurve env.bufNotInbound) (hEq ▸ hNotRet)
    exact ⟨s', hCh.trans hEq.symm, (hCh.trans hEq.symm) ▸ hInv', hDex', hCps⟩
/-- Lift a single `AgaveStepPoolExact` step from a snapshot `s` to its post-snapshot `s'` and
`CommittedPoolStep t s s'`, deriving `w.Inv`, `Bound`, and share frames. -/
theorem agave_step_exact_next {w : TypedWorld} {t : Tracking w} {s : Snapshot t}
    {c2 : AccountDb} {sg : List Pubkey} {h : w.Step s.chain c2 sg}
    {sc : VaultScopedStep w h} (ok : AgaveStepPoolExact w t sc) (env : ModuleEnv w t)
    (hInv : w.Inv s.chain) (hDex : (mktOf s.nav.market).dex = w.dexKey) :
    ∃ s' : Snapshot t, s'.chain = c2 ∧ w.Inv c2 ∧
      (mktOf s'.nav.market).dex = w.dexKey ∧ CommittedPoolStep t s s' := by
  cases ok with
  | @tick _ hSlot hAccts =>
    obtain ⟨pI, hpI, rI⟩ := s.bound.insurancePool
    obtain ⟨pB, hpB, rB⟩ := s.bound.bufferPool
    have hBound' : Bound t c2 s.nav :=
      ⟨(congrFun hAccts t.key).trans s.bound.market, s.bound.live, s.bound.marketId,
        s.bound.insuranceAuthority, s.bound.bufferAuthority, s.bound.cap,
        ⟨pI, (congrFun hAccts t.insPool).trans hpI, rI⟩,
        ⟨pB, (congrFun hAccts t.bufPool).trans hpB, rB⟩, s.bound.cash⟩
    let s' : Snapshot t := ⟨c2, s.nav, hBound'⟩
    have hInv' := (typedChainStep_preserves_inv_frozen (.tick hAccts) hInv).1
    exact ⟨s', rfl, hInv', hDex, .typed (.tick hAccts)
      (.idle (.tick hAccts) (congrFun hAccts t.key) (congrFun hAccts t.insPool)
        (congrFun hAccts t.bufPool) ⟨rfl, rfl, rfl⟩)⟩
  | @external _ ext hNe hExt hMkt hIns hBuf =>
    obtain ⟨pI, hpI, rI⟩ := s.bound.insurancePool
    obtain ⟨pB, hpB, rB⟩ := s.bound.bufferPool
    have hBound' : Bound t c2 s.nav :=
      ⟨hMkt.trans s.bound.market, s.bound.live, s.bound.marketId, s.bound.insuranceAuthority,
        s.bound.bufferAuthority, s.bound.cap, ⟨pI, hIns.trans hpI, rI⟩,
        ⟨pB, hBuf.trans hpB, rB⟩, s.bound.cash⟩
    let s' : Snapshot t := ⟨c2, s.nav, hBound'⟩
    have hInv' := (typedChainStep_preserves_inv_frozen (.external ext hNe hExt) hInv).1
    exact ⟨s', rfl, hInv', hDex, .typed (.external ext hNe hExt)
      (.idle (.external ext hNe hExt) hMkt hIns hBuf ⟨rfl, rfl, rfl⟩)⟩
  | @targetTx metas sg ix hB hSign hScope hNotRet =>
    exact exec_core_step_next env hInv hDex hB (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _)
      (fun k hk => Or.inl (hSign k hk)) hScope
      (matcherPreservesModule_default env.modNeSpl env.modNeSys) hNotRet
  | @inboundCpi metas sg ix hB hSign hScope hNotRet =>
    exact exec_core_step_next env hInv hDex hB (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _) hSign hScope
      (matcherPreservesModule_default env.modNeSpl env.modNeSys) hNotRet
  | @matcherTx metas sg ix hCpi hPol h22 _ hB hSign hScope hMatch hNotRet =>
    exact exec_core_step_next env hInv hDex hB hPol h22 hSign hScope hMatch hNotRet
/-- **Headline Theorem 1 (Issue #133 Part 3)**: Every `VaultScopedTrace` over `w.AgaveTrace`
satisfying `AgaveTracePoolExact` projects directly to a `CommittedPoolHistory`, deriving `w.Inv`,
`Bound`, and share frames at every step with ZERO assumed intermediate invariants. -/
theorem agaveTrace_projects_committedPoolHistory {w : TypedWorld} {t : Tracking w}
    {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN} {scope : VaultScopedTrace w tr}
    (ok : AgaveTracePoolExact w t scope) (env : ModuleEnv w t)
    (hInv0 : w.Inv c0) (s0 : Snapshot t) (hCh0 : s0.chain = c0)
    (hDex0 : (mktOf s0.nav.market).dex = w.dexKey) :
    ∃ (log : List (Snapshot t × Snapshot t)) (sN : Snapshot t),
      sN.chain = cN ∧ w.Inv cN ∧ (mktOf sN.nav.market).dex = w.dexKey ∧
      CommittedPoolHistory t s0 log sN := by
  induction ok with
  | refl => exact ⟨[], s0, hCh0, hCh0 ▸ hInv0, hDex0, .refl s0⟩
  | step _ hStep ih =>
    obtain ⟨log, s1, hCh1, hInv1, hDex1, hHist⟩ := ih
    cases hCh1
    obtain ⟨s2, hCh2, hInv2, hDex2, hCps⟩ := agave_step_exact_next hStep env hInv1 hDex1
    exact ⟨log ++ [(s1, s2)], s2, hCh2, hInv2, hDex2, hHist.snoc hCps⟩
/-- Corollary: `w.AgaveTrace` / `VaultScopedTrace` directly yields `InsPoolTrace`, `BufferTrace`,
insurance NAV monotonicity, and exact buffer cash conservation via `history_pool_nav`. -/
theorem agaveTrace_pool_nav {w : TypedWorld} {t : Tracking w}
    {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN} {scope : VaultScopedTrace w tr}
    (ok : AgaveTracePoolExact w t scope) (env : ModuleEnv w t)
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
    agaveTrace_projects_committedPoolHistory ok env hInv0 s0 hCh0 hDex0
  obtain ⟨hIns, hBuf, hGood, -, hMono, hCash⟩ := history_pool_nav hHist zero positive bufPositive
  exact ⟨log, sN, hChN, hInvN, hHist, hIns, hBuf, hGood, hMono, hCash⟩
/-- **Headline Theorem 2 (General lamport-increasing external Agave traces)**: Even when unrelated
external instructions increase lamports on `{t.key, t.insPool, t.bufPool}` (ONLY `ext ≠ t.moduleId`),
every `VaultScopedTrace` preserves `w.Inv`, `Bound`, `Good`, `InsPoolTrace`, `BufferTrace`,
insurance NAV monotonicity, and exact buffer cash conservation. -/
theorem agaveTrace_general_pool_nav {w : TypedWorld} {t : Tracking w}
    {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN} {scope : VaultScopedTrace w tr}
    (ok : AgaveTracePoolOk w t scope) (env : ModuleEnv w t)
    (hInv0 : w.Inv c0) (s0 : Snapshot t) (hCh0 : s0.chain = c0)
    (hDex0 : (mktOf s0.nav.market).dex = w.dexKey) (zero : ResolvedFrontedZero s0.nav.market)
    (positive : 0 < s0.nav.insuranceShares) (bufPositive : 0 < s0.nav.buffer.totalShares) :
    ∃ sN : Snapshot t, sN.chain = cN ∧ w.Inv cN ∧ (mktOf sN.nav.market).dex = w.dexKey ∧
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
  have hMain : ∃ sN : Snapshot t, sN.chain = cN ∧ w.Inv cN ∧ (mktOf sN.nav.market).dex = w.dexKey ∧
      InsPoolTrace t.cap s0.nav.insurance sN.nav.insurance ∧
      BufferTrace s0.nav.buffer sN.nav.buffer ∧ sN.nav.Good := by
    induction ok with
    | refl => exact ⟨s0, hCh0, hCh0 ▸ hInv0, hDex0, .refl _, .refl _,
        ⟨zero, s0.bound.cash, positive, bufPositive⟩⟩
    | @step _ c2 sg _ _ _ _ _ hStep ih =>
      obtain ⟨s1, hCh1, hInv1, hDex1, hIns1, hBuf1, hGood1⟩ := ih
      cases hCh1
      have stepCps {c' : AccountDb}
          (hNext : ∃ s2 : Snapshot t, s2.chain = c' ∧ w.Inv c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
            CommittedPoolStep t s1 s2) :
          ∃ s2 : Snapshot t, s2.chain = c' ∧ w.Inv c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
            InsPoolTrace t.cap s0.nav.insurance s2.nav.insurance ∧
            BufferTrace s0.nav.buffer s2.nav.buffer ∧ s2.nav.Good := by
        obtain ⟨s2, hCh2, hInv2, hDex2, hCps⟩ := hNext
        rcases pool_projection_step_or_stutter hCps hGood1 with ⟨-, hGood2, hFacts⟩ | hStut
        · exact ⟨s2, hCh2, hInv2, hDex2, hIns1.trans hFacts.1, bufferTrace_trans hBuf1 hFacts.2.1, hGood2⟩
        · exact ⟨s2, hCh2, hInv2, hDex2, hStut ▸ hIns1, hStut ▸ hBuf1, hStut ▸ hGood1⟩
      cases hStep with
      | @tick _ hSlot hAccts =>
        exact stepCps (agave_step_exact_next (@AgaveStepPoolExact.tick w t _ _ hSlot hAccts) env hInv1 hDex1)
      | @external _ ext hNe hExt hExtNeMod =>
        have hInv2 := (typedChainStep_preserves_inv_frozen (.external ext hNe hExt) hInv1).1
        obtain ⟨lM, -, hM2⟩ := hExt.ownerRule t.key s1.nav.market s1.bound.market
          (s1.bound.live.1 ▸ hNe.symm)
        obtain ⟨pI, hpI, hOwnI, hRestI⟩ := s1.bound.insurancePool
        obtain ⟨lI, -, hI2⟩ := hExt.ownerRule t.insPool pI hpI (hOwnI ▸ hExtNeMod.symm)
        obtain ⟨pB, hpB, hOwnB, hRestB⟩ := s1.bound.bufferPool
        obtain ⟨lB, -, hB2⟩ := hExt.ownerRule t.bufPool pB hpB (hOwnB ▸ hExtNeMod.symm)
        let nav2 : PoolNavState := ⟨{ s1.nav.market with lamports := lM }, s1.nav.insuranceShares, s1.nav.buffer⟩
        have hBound2 : Bound t c2 nav2 :=
          ⟨hM2, s1.bound.live, s1.bound.marketId, s1.bound.insuranceAuthority, s1.bound.bufferAuthority,
            s1.bound.cap, ⟨{ pI with lamports := lI }, hI2, hOwnI, hRestI⟩,
            ⟨{ pB with lamports := lB }, hB2, hOwnB, hRestB⟩, s1.bound.cash⟩
        exact ⟨⟨c2, nav2, hBound2⟩, rfl, hInv2, hDex1, hIns1, hBuf1, hGood1⟩
      | targetTx hNotRet => exact stepCps (exec_core_step_next env hInv1 hDex1 ‹_›
          (defaultCpiHandler_satisfies_cpiPolicyAgave _)
          (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _)
          (fun k hk => Or.inl (‹∀ k ∈ sg, w.allowedSigners k ∧ ¬ w.isOffCurve k› k hk)) ‹_›
          (matcherPreservesModule_default env.modNeSpl env.modNeSys) hNotRet)
      | inboundCpi hNotRet => exact stepCps (exec_core_step_next env hInv1 hDex1 ‹_›
          (defaultCpiHandler_satisfies_cpiPolicyAgave _)
          (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _) ‹_› ‹_›
          (matcherPreservesModule_default env.modNeSpl env.modNeSys) hNotRet)
      | matcherTx hM hNotRet => exact stepCps (exec_core_step_next env hInv1 hDex1 ‹_› ‹_› ‹_› ‹_› ‹_› hM hNotRet)
  obtain ⟨sN, hChN, hInvN, hDexN, hIns, hBuf, hGood⟩ := hMain
  refine ⟨sN, hChN, hInvN, hDexN, hIns, hBuf, hGood, ?_, bufferTrace_cash_conservation hBuf⟩
  intro hA1 hA2
  exact (insPoolTrace_nav_nondecreasing positive (show InsPoolTrace t.cap
    ((acctMktInsurance s0.nav.market).toNat, (acctMktInsFronted s0.nav.market).toNat, s0.nav.insuranceShares, false)
    ((acctMktInsurance sN.nav.market).toNat, (acctMktInsFronted sN.nav.market).toNat, sN.nav.insuranceShares, false)
    by simpa only [PoolNavState.insurance, decide_eq_false hA1, decide_eq_false hA2] using hIns)).2 rfl
#print axioms agaveTrace_projects_committedPoolHistory
#print axioms agaveTrace_pool_nav
#print axioms agaveTrace_general_pool_nav
end Percolator.Verify.TypedAgavePoolHistoryProjection
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAgavePoolHistoryProjection."
