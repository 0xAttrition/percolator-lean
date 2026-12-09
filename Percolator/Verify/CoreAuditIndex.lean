/-
  Percolator.Verify.CoreAuditIndex — Human-Auditor Core Statement Facade & Hardening Index:
    1. H2a (`op0_initDex_unconditional_pflLegsClean_and_ledger`): Op 0 InitDex (zero `hPreFunded`)
       discharges `PflLegsClean` & mode-4 `settleLoss ≤ acctPflMktLossSum` unconditionally.
    2. H6 (`constructive_outage_exit_and_trace_bound`): constructive `Chain`-level `Op 14 → Op 13^k →
       Op 16 → (Op 17)? → Op 7` (`≤ activeLegs₀ + 4` txs) bundled with `outage_exit_bounded_slots_and_txs`.
    3. Headline Index: zero-proof-noise aliases with 1-line docstrings (`Program.lean` lines & README #1–#12).
  Pure Lean 4 kernel `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 warnings.
-/
import Percolator.Verify.Composition
import Percolator.Verify.T2OutflowAuth
import Percolator.Verify.ProofA_ExactRules
import Percolator.Verify.ProofB_MarketIsolation
import Percolator.Verify.T10Rounding
import Percolator.Verify.Op12AntiSelective

namespace Percolator.Verify.CoreAuditIndex

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.Promises

/-! ### 1. H2a — Unconditional `PflLegsClean` & Mode-4 Ledger from `Op 0 InitDex` -/

/-- Pre-genesis + compiled `Program.dispatch` Op 0 (`InitDex`) setup (ZERO `hPreFunded`). -/
abbrev Op0InitDexSetup (df : DeploymentFacts) (cPre : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState) : Prop :=
  df.vaultTokKey = df.vaultPdaKey ∧
  (∀ k a, cPre.accts k = some a → ¬ isLiveMktAcct df.percProgId a) ∧
  (∀ k a, cPre.accts k = some a → isLivePflAcct df.percProgId a → PflTotalLockedMmExact a) ∧
  (∀ k p, cPre.accts k = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → False) ∧
  AgaveTxBounds cPre metas signers ix ∧ (12 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.initDex) ∧
  (∃ _hLen : 6 ≤ metas.length, (metas[0]).key = df.dexKey ∧ (metas[2]).key = df.quoteMintKey ∧ (metas[3]).key = df.vaultPdaKey) ∧
  Program.dispatch ACC_MEM_LO (serializeTx cPre metas signers ix df.percProgId) = .ok () sPost

private theorem handleInitDex_of_dispatch {df : DeploymentFacts} {cPre : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds cPre metas signers ix) (hOp0 : 12 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.initDex)
    (hRun : Program.dispatch ACC_MEM_LO (serializeTx cPre metas signers ix df.percProgId) = .ok () sPost) :
    executeChainTxnWithCpi cPre df.percProgId Program.dispatch metas signers ix defaultCpiHandler = commitTx cPre metas signers sPost ∧
    Program.handleInitDex ACC_MEM_LO (serializeTx cPre metas signers ix df.percProgId) = .ok () sPost := by
  let sPre := serializeTx cPre metas signers ix df.percProgId
  let specs := txAccSpecs cPre metas signers
  refine ⟨by unfold executeChainTxnWithCpi; dsimp only; rw [serializeTxWithCpi_default, hRun], ?_⟩
  have hv := serializeTx_valid_input_of_bounds cPre metas signers ix df.percProgId hB
  unfold Program.dispatch at hRun
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s1, hP, hRest⟩; rw [hv.parseIxOnly_valid] at hP; cases hP
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨⟨⟩, s1', hReq, hRest⟩
  rcases (require_ok_iff _ _ () _ _).mp hReq with ⟨_, rfl⟩
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨op, s2, hLd, hBr⟩; rw [loadU8_ok_iff] at hLd; rcases hLd with ⟨rfl, rfl⟩
  have hByte : sPre.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 0) = IxOp.initDex := by
    rw [u64_add_0]; unfold SvmState.readU8
    simpa [u64_add_0, hOp0.2] using serializeTx_ix_byte cPre metas signers ix df.percProgId hB.2.2 (i := 0) (by omega)
  rw [hByte] at hBr; simpa using hBr

private theorem fold_boundedLedgerChain_with_sideCoh_or_closed
    {df : DeploymentFacts} {vaultBump : UInt8} {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb) (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {u pKey : Pubkey} {pflKeys0 : List Pubkey}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hCoh0 : Op23LegCoherent.SideCohState df c0 pflKeys0) (hAct0 : ChainActivePflOk df u pKey c0) :
    (ChainActivePflOk df u pKey cN ∧ (∃ pflKeysN, Op23LegCoherent.SideCohState df cN pflKeysN) ∧
      ∃ entries, BoundedLedgerChain df u pKey c0 cN entries ∧
        (∀ e ∈ entries, ∀ a1, e.cBefore.accts pKey = some a1 → PflLegsClean a1)) ∨ ChainClosedPflOk df pKey cN := by
  induction hTr with
  | refl => exact Or.inl ⟨hAct0, ⟨pflKeys0, hCoh0⟩, [], TraceLedger.nil c0, fun _ h => by cases h⟩
  | @step c1 c2 signers _ hS ih =>
    rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
    rcases ih with ⟨hAct1, ⟨pflKeys1, hCoh1⟩, entries1, hChain1, hClean1⟩ | ⟨a1, h1, hCl1⟩
    · obtain ⟨pflKeys2, hCoh2⟩ := Op23LegCoherent.agaveStep_preserves_sideRawSumInv_and_legCoherent hS hCoh1
      obtain ⟨ev, hValid⟩ := w.core.pflBoundedEvent u pKey hAct1
      by_cases hCl : ev = .closedFlat
      · subst hCl; rcases hValid with ⟨_, _, a2, _, h2, _, _, _, _, hCl2⟩; exact Or.inr ⟨a2, h2, hCl2⟩
      · have hAct2 := boundedEventValid_preserves_active hValid hCl
        let e : PortfolioLedgerEntry := ⟨c1, c2, signers, ev⟩
        refine Or.inl ⟨hAct2, ⟨pflKeys2, hCoh2⟩, entries1 ++ [e],
          TraceLedger.snoc hChain1 ⟨rfl, rfl, hValid, hCl⟩, fun e' he' a1 ha1 => ?_⟩
        rcases List.mem_append.mp he' with hL | hR
        · exact hClean1 e' hL a1 ha1
        · have hEq : e' = e := List.mem_singleton.mp hR; subst hEq
          rcases hAct1 with ⟨a1', h1', hLive1, hDex1, _⟩
          have ha1Eq : a1' = a1 := by rw [h1'] at ha1; exact Option.some.inj ha1
          subst ha1Eq; exact Op23LegCoherent.chainAllPflLegCoherent_implies_pflLegsClean hCoh1.2.1 h1' hLive1 hDex1
    · exact Or.inr (w.core.closedAbsorbing pKey a1 h1 hCl1)

/-- **H2a (Genesis-to-Trace `ChainGlobalInv` + Unconditional `PflLegsClean`)**:
    From `Op 0 InitDex` (ZERO `hPreFunded`), `ChainGlobalInv`, `ChainAllPflLegCoherent`,
    and `PflLegsClean` hold unconditionally at every reachable portfolio along ANY `PercolatorAgaveTrace`. -/
theorem op0_initDex_agaveTrace_globalInv_and_pflLegsClean
    {df : DeploymentFacts} {vaultBump : UInt8} {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {cPre cN : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInit : Op0InitDexSetup df cPre metas signers ix sPost)
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas
      (executeChainTxnWithCpi cPre df.percProgId Program.dispatch metas signers ix defaultCpiHandler) cN) :
    ChainGlobalInv df (executeChainTxnWithCpi cPre df.percProgId Program.dispatch metas signers ix defaultCpiHandler) ∧
    ChainGlobalInv df cN ∧ ProofC_WindDownLiveness.ChainAllPflLegCoherent df cN ∧
    (∀ pKey p, cN.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → PflLegsClean p) := by
  rcases hInit with ⟨hVt, hCleanPre, hCleanPflPre, hNoPPre, hB, hOp0, ⟨hLen, hK0, hK2, hK3⟩, hRun⟩
  have hInvPost := (initDex_establishes_chainGlobalInv df cPre metas signers ix sPost
    hVt hCleanPre hCleanPflPre hB hOp0 hLen hK0 hK2 hK3 hRun).1
  have hInvN := PercolatorAgaveTrace.preserves_globalInv (HandlerFrames.dispatch_chainStepSummary df tcb) hAvoid hTr hInvPost
  obtain ⟨hExecEq, hOk⟩ := handleInitDex_of_dispatch hB hOp0 hRun
  have hTrC : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas (commitTx cPre metas signers sPost) cN := by
    rw [← hExecEq]; exact hTr
  obtain ⟨hCohN, hCleanN⟩ := Op23LegCoherent.op0_initDex_agaveTrace_discharges_pflLegsClean
    (fun k m hm hLM _ => hCleanPre k m hm hLM) hNoPPre hB hOk hTrC
  exact ⟨hInvPost, hInvN, hCohN, hCleanN⟩

/-- **H2a Master Theorem (`op0_initDex_unconditional_pflLegsClean_and_ledger`)**:
    From `Op 0 InitDex` (zero `hPreFunded`!), across ANY `PercolatorAgaveTrace`, BOTH `PflLegsClean`
    and `account_balance_ledger_exact_and_bounded` hold unconditionally — discharging `(mode ≠ 4 ∨ PflLegsClean a1)`. -/
theorem op0_initDex_unconditional_pflLegsClean_and_ledger
    {df : DeploymentFacts} {vaultBump : UInt8} {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {cPre c0 cN : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    {u pKey : Pubkey} (hInit : Op0InitDexSetup df cPre metas signers ix sPost)
    (hTr0 : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas
      (executeChainTxnWithCpi cPre df.percProgId Program.dispatch metas signers ix defaultCpiHandler) c0)
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hAct0 : ChainActivePflOk df u pKey c0) (hActN : ChainActivePflOk df u pKey cN) :
    let cPost := executeChainTxnWithCpi cPre df.percProgId Program.dispatch metas signers ix defaultCpiHandler
    (ChainGlobalInv df cPost ∧ ChainGlobalInv df c0 ∧ ChainGlobalInv df cN) ∧
    (ProofC_WindDownLiveness.ChainAllPflLegCoherent df cN ∧
      ∀ qKey q, cN.accts qKey = some q → isLivePflAcct df.percProgId q → acctPflDex q = df.dexKey → PflLegsClean q) ∧
    ∃ entries, BoundedLedgerChain df u pKey c0 cN entries ∧
      (chainPflTotalCap cN pKey : Int) - (chainPflTotalCap c0 pKey : Int) = traceNetDelta pKey entries ∧
      (∀ e ∈ entries, ∀ mktKey mode qty execPrice settleLoss fee spreadPaid spreadRecv,
        e.event = .signedTrade mktKey mode qty execPrice settleLoss fee spreadPaid spreadRecv →
        u ∈ e.signers ∧ ∃ a1 a2 m1, e.cBefore.accts pKey = some a1 ∧ e.cAfter.accts pKey = some a2 ∧
          e.cBefore.accts mktKey = some m1 ∧ isLiveMktAcct df.percProgId m1 ∧
          fee ≤ maxTradeFeeNat mode qty (acctMktMarkPrice m1).toNat (acctMktTradeFeeBps m1).toNat ∧
          spreadPaid ≤ maxTradeSpreadNat mode qty execPrice (acctMktMarkPrice m1).toNat ∧
          ((mode = 0 ∨ mode = 2 ∨ mode = 3 ∨ (mode = 4 ∧ MktTradeNetOpened m1 a1 a2)) → execPrice ≠ 0 →
            natAbsDiff execPrice (acctMktMarkPrice m1).toNat ≤ mulDivNat (acctMktMarkPrice m1).toNat (acctMktOpenSpreadCapBps m1).toNat BPS_DEN.toNat) ∧
          ((mode = 0 ∨ ((mode = 2 ∨ mode = 3 ∨ mode = 4) ∧ MktTradeNetOpened m1 a1 a2)) → (acctPflTotalIm a2).toNat ≤ acctPflTotalCap a2) ∧
          acctPflTotalCap a1 ≤ acctPflTotalCap a2 + settleLoss + fee + spreadPaid ∧ PflLegsClean a1 ∧ settleLoss ≤ acctPflMktLossSum m1 a1) ∧
      (∀ e ∈ entries, ∀ matcherCtx matcherProg legs isTaker,
        e.event = .matcherTrade matcherCtx matcherProg legs isTaker →
        matcherProg ≠ df.percProgId ∧ (∃ mp, e.cBefore.accts matcherProg = some mp ∧ mp.executable = true) ∧
        (∃ mc, e.cBefore.accts matcherCtx = some mc ∧ mc.owner = matcherProg) ∧
        ∃ a1 a2, e.cBefore.accts pKey = some a1 ∧ e.cAfter.accts pKey = some a2 ∧ (isTaker = true → u ∈ e.signers) ∧
          (isTaker = false → matcherCtx = acctPflMatcherCtx a1 ∧ acctPflMatcherCtx a1 ≠ Pubkey.zero) ∧ PflLegsClean a1 ∧
          (∀ l ∈ legs, l.valid df e.cBefore a1 a2 ∧ ∀ m1, e.cBefore.accts l.mktKey = some m1 → l.settleLoss ≤ acctPflMktLossSum m1 a1) ∧
          (∀ lLast, legs.getLast? = some lLast → ∀ mLast, e.cBefore.accts lLast.mktKey = some mLast →
            (lLast.mode = 0 ∨ ((lLast.mode = 2 ∨ lLast.mode = 3 ∨ lLast.mode = 4) ∧ MktTradeNetOpened mLast a1 a2)) → (acctPflTotalIm a2).toNat ≤ acctPflTotalCap a2) ∧
          acctPflTotalCap a1 ≤ acctPflTotalCap a2 + listSum (legs.map (·.settleLoss)) + listSum (legs.map (·.fee)) + listSum (legs.map (·.spreadPaid))) := by
  dsimp only; rcases hInit with ⟨hVt, hCleanPre, hCleanPflPre, hNoPPre, hB, hOp0, ⟨hLen, hK0, hK2, hK3⟩, hRun⟩
  have hDisp := HandlerFrames.dispatch_chainStepSummary df tcb
  have hInvPost := (initDex_establishes_chainGlobalInv df cPre metas signers ix sPost
    hVt hCleanPre hCleanPflPre hB hOp0 hLen hK0 hK2 hK3 hRun).1
  have hInv0 := PercolatorAgaveTrace.preserves_globalInv hDisp hAvoid hTr0 hInvPost
  have hInvN := PercolatorAgaveTrace.preserves_globalInv hDisp hAvoid hTr hInv0
  obtain ⟨hExecEq, hOk⟩ := handleInitDex_of_dispatch hB hOp0 hRun
  have hCohPost := Op23LegCoherent.op0_initDex_establishes_sideRawSumInv_and_legCoherent
    (fun k m hm hLM _ => hCleanPre k m hm hLM) hNoPPre hB hOk
  obtain ⟨pflKeys0, hCoh0⟩ := Op23LegCoherent.agaveTrace_preserves_sideRawSumInv_and_legCoherent (by rw [← hExecEq]; exact hTr0) hCohPost
  rcases fold_boundedLedgerChain_with_sideCoh_or_closed hDisp hAvoid hTr hCoh0 hAct0 with
    ⟨_, ⟨pflKeysN, hCohN⟩, entries, hChain, hCleanEntries⟩ | ⟨aN', hN', hCl⟩
  · refine ⟨⟨hInvPost, hInv0, hInvN⟩,
      ⟨hCohN.2.1, fun qKey q hQ hLQ hDQ => Op23LegCoherent.chainAllPflLegCoherent_implies_pflLegsClean hCohN.2.1 hQ hLQ hDQ⟩,
      entries, hChain, hChain.telescopes, ?_, ?_⟩
    · intro e he mktKey mode qty execPrice settleLoss fee spreadPaid spreadRecv hEv
      have ⟨hVal, _⟩ := hChain.all_valid e he; rw [hEv] at hVal
      rcases hVal with ⟨hSig, _, _, a1, a2, h1, h2, _, _, _, _, m1, hm1, hLiveM1, _, hFee, hSpP, _, hClamp, hIm, hCap, hLoss, _⟩
      have hCleanA1 : PflLegsClean a1 := hCleanEntries e he a1 h1
      exact ⟨hSig, a1, a2, m1, h1, h2, hm1, hLiveM1, hFee, hSpP, hClamp, hIm, hCap, hCleanA1, hLoss (Or.inr hCleanA1)⟩
    · intro e he matcherCtx matcherProg legs isTaker hEv
      have ⟨hVal, _⟩ := hChain.all_valid e he; rw [hEv] at hVal
      rcases hVal with ⟨_, _, hMpNe, hMpEx, hMcOwn, a1, a2, h1, h2, _, _, _, _, hTak, hLp, hLegsV, hLastIm, hCap, _⟩
      have hCleanA1 : PflLegsClean a1 := hCleanEntries e he a1 h1
      refine ⟨hMpNe, hMpEx, hMcOwn, a1, a2, h1, h2, hTak, hLp, hCleanA1, fun l hl => ?_, hLastIm, hCap⟩
      have hLV := hLegsV l hl; refine ⟨hLV, fun m1 hm1 => ?_⟩
      rcases hLV with ⟨_, _, _, m1', hm1', _, _, _, _, _, _, _, _, hLoss⟩
      rw [hm1'] at hm1; cases hm1; exact hLoss (Or.inr hCleanA1)
  · rcases hActN with ⟨aN, hN, hLiveN, _, _⟩; rw [hN] at hN'; cases hN'; exact absurd hCl (isLivePflAcct_not_closed hLiveN)

/-! ### 2. H6 — Constructive `Chain`-Level Stale-Market Exit & Trace Bound -/

/-- Shared pre-state conditions for constructive `Op 14 → Op 13^k → Op 16 → (Op 17)? → Op 7` exit. -/
abbrev ConstructiveOutageExitPre (df : DeploymentFacts) {vb : UInt8} (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vb)
    (aS : Pubkey → Prop) (c0 : Chain) (mktKey pKey u destTokKey : Pubkey) (d0 m0 p0 destTok0 mintAcct v0 : ChainAcct) : Prop :=
  (aS u ∧ ¬ tcb.isOffCurve u) ∧ ChainDataBounded c0 ∧ ChainGlobalInv df c0 ∧
  [df.dexKey, pKey, u, destTokKey, df.quoteMintKey, df.vaultPdaKey, splTokenProgId].Nodup ∧
  c0.accts mktKey = some m0 ∧ isLiveMktAcct df.percProgId m0 ∧ acctMktStatus m0 = STATUS_ACTIVE ∧
  (acctMktLastOracleSlot m0).toNat + (acctMktMaxStaleness m0).toNat < c0.slot.toNat ∧
  c0.accts df.dexKey = some d0 ∧ acctDexVaultBump d0 = vb ∧ ConcreteIsOffCurvePda df.vaultPdaKey ∧
  c0.accts pKey = some p0 ∧ isLivePflAcct df.percProgId p0 ∧ acctPflDex p0 = df.dexKey ∧ acctPflOwner p0 = u ∧
  ResolveToWithdrawBridge.SingleMktPflInv mktKey (acctMktMarketId m0) p0 ∧ c0.accts df.vaultPdaKey = some v0 ∧ v0.splIsNative = 0 ∧
  c0.accts df.quoteMintKey = some mintAcct ∧ mintAcct.owner = splTokenProgId ∧ mintAcct.data.size = 82 ∧
  byteArrayRead mintAcct.data 45 = 1 ∧ byteArrayRead mintAcct.data 44 = byteArrayRead d0.data DexOff.decimals.toNat ∧
  c0.accts destTokKey = some destTok0 ∧ destTok0.isInitSplTokenV1 ∧ destTok0.splMint = df.quoteMintKey ∧ destTok0.splIsNative = 0

/-- Shared constructive `Op 14 → Op 13^k → Op 16 → (Op 17)? → Op 7` exit outcome parameterized by `Step`. -/
abbrev ConstructiveOutageExitOutcome (df : DeploymentFacts) {vb : UInt8} (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vb)
    (aS aP : Pubkey → Prop) (c0 : Chain) (mktKey pKey destTokKey : Pubkey) (m0 destTok0 v0 : ChainAcct) (Step : Chain → Chain → Prop) : Prop :=
  let c1 := executeChainTxn c0 df.percProgId Program.dispatch (ConstructiveOutageExit.startWindDownMetas mktKey) [] ConstructiveOutageExit.startWindDownIx
  ∃ m1 c2 k c3 mRes pRes payout, c1.accts mktKey = some m1 ∧ acctMktStatus m1 = STATUS_WINDDOWN ∧
    (acctMktActiveLegs m1).toNat = (acctMktActiveLegs m0).toNat ∧ ConstructiveOutageExit.ChainDispatchTrace df 1 c0 c1 ∧
    k ≤ (acctMktActiveLegs m0).toNat ∧ ConstructiveOutageExit.ChainDispatchTrace df k c1 c2 ∧ ReachWithin Step (acctMktActiveLegs m0).toNat c1 c2 ∧
    chainMktActiveLegs c2 mktKey = 0 ∧ c3 = executeChainTxn c2 df.percProgId Program.dispatch (ProofC_WindDownLiveness.resolveMarketMetas df.dexKey mktKey) [] ProofC_WindDownLiveness.resolveMarketIx ∧
    ConstructiveOutageExit.ChainDispatchTrace df 1 c2 c3 ∧ c3.accts mktKey = some mRes ∧ acctMktStatus mRes = STATUS_RESOLVED ∧ acctMktInsFronted mRes = 0 ∧ c3.accts pKey = some pRes ∧
    ((∀ j < MAX_LEGS.toNat, acctLegActive pRes j = 0) → payout = 0) ∧
    (∀ slotIdx < MAX_LEGS.toNat, acctLegActive pRes slotIdx ≠ 0 → payout = ResolveToWithdrawBridge.resolvedPayout (acctLegPosPnl pRes slotIdx).toNat (chainMktRealizedPool c3 mktKey).toNat (chainMktTotalPosPnl c3 mktKey).toNat) ∧
    PercolatorAgaveTrace df tcb aS aP c0 c3 ∧ ChainGlobalInv df c3 ∧
    ∀ amount : UInt64, amount > 0 → amount.toNat ≤ (acctPflCapital pRes).toNat + payout → destTok0.splAmount.toNat + amount.toNat < 2 ^ 64 →
      ∃ cFinal postExitTxs, postExitTxs ≤ 2 ∧ (∀ slotIdx < MAX_LEGS.toNat, acctLegActive pRes slotIdx ≠ 0 → postExitTxs = 2) ∧
        ConstructiveOutageExit.ChainDispatchTrace df postExitTxs c3 cFinal ∧ ConstructiveOutageExit.ChainDispatchTrace df (1 + k + 1 + postExitTxs) c0 cFinal ∧
        1 + k + 1 + postExitTxs ≤ (acctMktActiveLegs m0).toNat + 4 ∧ PercolatorAgaveTrace df tcb aS aP c0 cFinal ∧ ChainGlobalInv df cFinal ∧
        (Liveness.chainPflCapital cFinal pKey).toNat = (acctPflCapital pRes).toNat + payout - amount.toNat ∧
        (∃ destA, cFinal.accts destTokKey = some destA ∧ destA.splAmount = destTok0.splAmount + amount ∧ destA.splAmount.toNat = destTok0.splAmount.toNat + amount.toNat) ∧
        (∃ vaultA, cFinal.accts df.vaultPdaKey = some vaultA ∧ vaultA.splAmount = v0.splAmount - amount ∧ vaultA.splAmount.toNat = v0.splAmount.toNat - amount.toNat)

/-- **H6 (`constructive_outage_exit_and_trace_bound`)**:
    Bundles single-market and cross-margin constructive `Chain`-level outage exits (`≤ activeLegs₀ + 4` txs)
    right alongside `Promises.outage_exit_bounded_slots_and_txs`. -/
theorem constructive_outage_exit_and_trace_bound
    {df : DeploymentFacts} {vb : UInt8} (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vb)
    {aS aP : Pubkey → Prop} {c0 : Chain} {mktKey pKey u destTokKey : Pubkey} {pflKeys : List Pubkey} {d0 m0 p0 destTok0 mintAcct v0 : ChainAcct}
    (hPre : ConstructiveOutageExitPre df tcb aS c0 mktKey pKey u destTokKey d0 m0 p0 destTok0 mintAcct v0) :
    let c1 := executeChainTxn c0 df.percProgId Program.dispatch (ConstructiveOutageExit.startWindDownMetas mktKey) [] ConstructiveOutageExit.startWindDownIx
    (ProofC_WindDownLiveness.WindDownReadyInv df mktKey pflKeys c1 →
      ConstructiveOutageExitOutcome df tcb aS aP c0 mktKey pKey destTokKey m0 destTok0 v0 (ProofC_WindDownLiveness.WindDownClearStep df mktKey)) ∧
    (CrossMarginWindDown.CrossMarginWindDownReadyInv df mktKey pflKeys c1 →
      ConstructiveOutageExitOutcome df tcb aS aP c0 mktKey pKey destTokKey m0 destTok0 v0 (CrossMarginWindDown.CrossMarginClearStep df mktKey)) ∧
    (∀ {s₀ s₁ s₂ s₃ s₄ s₅ : SvmState} {oi₀ k : Nat} {in14 in16 in17 in7 : Ptr},
      Program.dispatch in14 s₀ = .ok () s₁ → (Liveness.DispatchTrace s₁ s₂ k ∧ k ≤ oi₀) →
      Program.dispatch in16 s₂ = .ok () s₃ → Program.dispatch in17 s₃ = .ok () s₄ → Program.dispatch in7 s₄ = .ok () s₅ →
      ∃ totalTxs : Nat, totalTxs ≤ oi₀ + 4 ∧ Liveness.DispatchTrace s₀ s₅ totalTxs) := by
  rcases hPre with ⟨hSignU, hDataB0, hGlob0, hNodup, hM0, hLiveM0, hActive0, hStale0, hD0, hVBump, hVaultOff,
    hP0, hLiveP0, hDexP0, hOwnP0, hSingle0, hV0, hVNonNat, hMint0, hMintOwn, hMintSz, hMintInit, hMintDec, hDest0, hDestInit, hDestMint, hDestNonNat⟩
  exact ⟨fun hWD1 => ConstructiveOutageExit.constructive_stale_market_exit_single_market tcb
     hSignU hDataB0 hGlob0 hNodup hM0 hLiveM0 hActive0 hStale0 hWD1 hD0 hVBump hVaultOff hP0 hLiveP0 hDexP0 hOwnP0 hSingle0 hV0 hVNonNat hMint0 hMintOwn hMintSz hMintInit hMintDec hDest0 hDestInit hDestMint hDestNonNat,
   fun hCM1 => ConstructiveOutageExit.constructive_stale_market_exit_cross_margin tcb
     hSignU hDataB0 hGlob0 hNodup hM0 hLiveM0 hActive0 hStale0 hCM1 hD0 hVBump hVaultOff hP0 hLiveP0 hDexP0 hOwnP0 hSingle0 hV0 hVNonNat hMint0 hMintOwn hMintSz hMintInit hMintDec hDest0 hDestInit hDestMint hDestNonNat,
   Promises.outage_exit_bounded_slots_and_txs.1⟩

/-! ### 3. Human-Auditor Core Statement Index (`Program.lean` Lines & README #1–#12) -/

/-- TCB / Dispatch (`Program.lean` L2342): compiled 21-opcode + dead-op soundness under `CpiPolicyAgave`. -/
abbrev tcb_dispatch_summary := @Composition.dispatch_summary
/-- Genesis (`Program.lean` L726): Op 0 `InitDex` establishes `ChainGlobalInv` & 165 B SPL vault (zero `hPreFunded`). -/
abbrev genesis_initDex_chainGlobalInv := @Promises.initDex_establishes_chainGlobalInv
/-- README #1 (`Program.lean` L959, L970): 5-bucket conservation `C+I+R+F+B = V ≤ T_actual` & idle safety. -/
abbrev p1_deposit_credited_and_vault_solvent := @Promises.deposit_credited_and_vault_solvent
/-- README #2 & #3 (`Program.lean` L991, L1581, L2050, L2251): only you or your opted-in matcher can trade. -/
abbrev p2_only_you_or_your_opted_in_matcher_can_trade := @Promises.only_you_or_your_opted_in_matcher_can_trade
/-- README #2 & #6 (`Program.lean` L2342): T2 21-opcode vault outflow authorization + H5 exact `liqFee`. -/
abbrev p2_t2_vault_debit_authorized := @T2.vault_debit_authorized
/-- README #2 & #4 (`Program.lean` L1327, L1581, L2251): exact bounded 11-event portfolio balance ledger. -/
abbrev p2_account_balance_ledger_exact_and_bounded := @Promises.account_balance_ledger_exact_and_bounded
/-- README #3 (`Program.lean` L800): birth-frozen market config, fees, speed cap, & oracle key. -/
abbrev p3_market_rules_frozen_no_admin := @Promises.market_rules_frozen_no_admin
/-- README #4 (`Program.lean` L726, L1327, L1581, L2251): H2a unconditional `PflLegsClean` & mode-4 ledger. -/
abbrev p4_op0_initDex_unconditional_pflLegsClean_and_ledger := @op0_initDex_unconditional_pflLegsClean_and_ledger
/-- README #4 (`Program.lean` L1327, L1581, L2251): exact `Op 11`/`Op 23` limit price & `openCapBps = imBps - mmBps`. -/
abbrev p4_op11_op23_user_limit_price_exact := @ProofA_ExactRules.proofA_op11_op23_user_limit_price_exact
/-- README #4 (`LimitMatcher.lean` L411): exact compiled `LimitMatcher` stop/TP trigger execution price. -/
abbrev p4_computeTriggerExecPrice_spec := @T12TriggerPrice.computeTriggerExecPrice_spec
/-- README #5 (`Program.lean` L894): mark-price speed limit per slot & K-slot censorship survival. -/
abbrev p5_price_speed_limit_and_survival := @Promises.price_speed_limit_and_survival
/-- README #5 (`Program.lean` L894): exact `Op 4` oracle direction & external funding budget cap. -/
abbrev p5_op4_oracle_direction_chain_exact := @ProofA_ExactRules.proofA_op4_oracle_direction_chain_exact
/-- README #6 (`Program.lean` L1661): liquidation only below MM (or shortfall) with flat capped fee. -/
abbrev p6_liquidation_only_below_mm_with_capped_fee := @Promises.liquidation_only_below_mm_with_capped_fee
/-- README #6 (`Program.lean` L1661): non-vacuous compiled `Op 12` trigger, flat fee, & post-state debits. -/
abbrev p6_op12_chain_exact_trigger_and_flat_fee := @ProofA_ExactRules.proofA_op12_chain_exact_trigger_and_flat_fee
/-- README #6 (`Program.lean` L341): compiled `checkAllLegsFreshLoop` active-leg freshness & market re-verification. -/
abbrev p6_checkAllLegsFreshLoop_ok_all_active_legs_fresh := @Op12AntiSelective.checkAllLegsFreshLoop_ok_all_active_legs_fresh
/-- README #6 (`Program.lean` L1661): compiled `Op 12` anti-selective-liquidation all-active-legs freshness export. -/
abbrev p6_op12_anti_selective_liquidation_all_legs_fresh := @Op12AntiSelective.op12_anti_selective_liquidation_all_legs_fresh
/-- README #6 (`Program.lean` L1661): contrapositive rejection whenever an active sibling leg is stale (`lastRefreshSlot ≠ curSlot`). -/
abbrev p6_op12_rejects_stale_active_sibling_leg := @Op12AntiSelective.op12_rejects_stale_active_sibling_leg
/-- README #7 (`Program.lean` L689, L800, L1159): from `Op 2`, honest keeper gives 0 shortfall/ADL/ins-loss. -/
abbrev p7_realTrace_from_createMarket_honestKeeper_ins5000_noloss := @ProofB_MarketIsolation.realTrace_from_createMarket_honestKeeper_ins5000_noloss
/-- README #7 (`Program.lean` L689): general `lockedMm`-firewall + ≤5 clamped moves → `shortfall = 0`. -/
abbrev p7_stepHonestKeeper_of_keeper_cadence := @KeeperCadenceBridge.stepHonestKeeper_of_keeper_cadence
/-- README #8 (`Program.lean` L689, L1661, L1916, L1938): 6-pillar bankruptcy waterfall promise. -/
abbrev p8_bankruptcy_waterfall_end_to_end_promise := @Promises.bankruptcy_waterfall_end_to_end_promise
/-- README #8 (`Program.lean` L800, L2342): `Op 2` + 21-opcode inductive `ChainMktPnlSolventInv`. -/
abbrev p8_from_createMarket_agaveTrace_pnlSolvent := @PnlSolventDispatch.from_createMarket_agaveTrace_establishes_and_preserves_pnlSolvent
/-- README #8 & #12 (`Program.lean` L689): refreshed snapshot gives `FN = 0` & full pot at arbitrary `OI > 0`. -/
abbrev p8_active_refreshed_market_zero_fronted_full_pot_and_ins_noloss := @ChainPnlSolvent.active_refreshed_market_zero_fronted_full_pot_and_ins_noloss
/-- README #9 (`Program.lean` L879, L1661): ADL only on own-market bankruptcy, pro-rata value bounded. -/
abbrev p9_adl_only_on_own_market_bankruptcy_and_value_bounded := @Promises.adl_only_on_own_market_bankruptcy_and_value_bounded
/-- README #9 & #5 (`Program.lean` L879): compiled `applySidePay` reduced-side round-trip bleed bound. -/
abbrev p9_compiled_applySidePay_roundtrip_bleed_bound := @T10.compiled_applySidePay_roundtrip_bleed_bound
/-- README #10 (`Program.lean` L991, L1847–1976): H6 constructive outage exit + trace bound (`≤ activeLegs₀ + 4`). -/
abbrev p10_constructive_outage_exit_and_trace_bound := @constructive_outage_exit_and_trace_bound
/-- README #10 (`Program.lean` L991, L1847–1976): cross-margin `Op 14 → Op 13(trailing)^k → Op 16 → Op 17 → Op 7`. -/
abbrev p10_constructive_stale_market_exit_cross_margin := @ConstructiveOutageExit.constructive_stale_market_exit_cross_margin
/-- README #10 (`Program.lean` L2342): trace-level bounded outage exit (`≤ oi₀ + 4`) & dead-market framing. -/
abbrev p10_outage_exit_bounded_slots_and_txs := @Promises.outage_exit_bounded_slots_and_txs
/-- README #10 (`Program.lean` L726, L800, L1847): genesis → trace → `Op 14` reaches `CrossMarginWindDownReadyInv`. -/
abbrev p10_crossMarginWindDownReadyInv_reachable_from_genesis := @WindDownReachabilityFinal.crossMarginWindDownReadyInv_reachable_from_genesis
/-- README #11 & #3 (`Program.lean` L991): above-IM withdrawal succeeds in a single transaction. -/
abbrev p11_withdraw_above_im_in_one_tx := @Promises.withdraw_above_im_in_one_tx
/-- README #12 (`Program.lean` L1040, L1069; `InsuranceModule.lean` L384): `Chain`-linked LP cash floor. -/
abbrev p12_proofD_chainTrace_unconditional_cash_floor := @ProofDChainTrace.proofD_chainTrace_unconditional_cash_floor
/-- README #12 (`InsuranceModule.lean` L384): late-depositor `Chain`-linked unconditional cash floor. -/
abbrev p12_proofD_chainTrace_late_depositor_unconditional_cash_floor := @ProofDChainTrace.proofD_chainTrace_late_depositor_unconditional_cash_floor
/-- README #12 (`Program.lean` L689, L1040; `InsuranceModule.lean` L384): `I₀·Sₙ ≤ Iₙ·S₀` at `maxFront = 5000`. -/
abbrev p12_proofD_chainTrace_ins5000_zero_loss_per_share_when_refreshed := @ProofDChainTrace.proofD_chainTrace_ins5000_zero_loss_per_share_when_refreshed
/-- README #12 (`Program.lean` L689, L800): `maxFrontBps ≤ 5000` 50% cash floor & refreshed zero-loss bounty guard. -/
abbrev p12_bounty_not_claimable_maxFront5000 := @Composition.bounty_not_claimable_maxFront5000

end Percolator.Verify.CoreAuditIndex
