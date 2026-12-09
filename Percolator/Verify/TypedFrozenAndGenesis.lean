/-
  Percolator.Verify.TypedFrozenAndGenesis

  Companion results over the compiled `Percolator.Core.dispatch` / `entrypoint`:

  1. Opcode completeness: the dispatcher has exactly **21 live opcodes**
     (`0,2,4..14,16,17,19,21..25`); `1,3,15,18,20` and `≥ 26` are dead and fail with
     `PErr.invalidInstruction`.  (Op 15 is *retired*; `DepositInsurance` is Op 8.)
  2. `RulesFrozen` preserves all 10 birth-frozen market rule fields across Agave traces
     using the compiled entrypoint and all 21 live handlers.
  3. `PercolatorVault` margin helpers agree bit-for-bit with `Core.Kernels`.
-/
import Percolator.Verify.TypedComposition
import Percolator.PercolatorVault
import Percolator.Core.Kernels
import Percolator.InsuranceModule
import Percolator.LimitMatcher
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedModuleMathAndIns

namespace Percolator.Verify.TypedFrozenAndGenesis

open LeanSVM LeanSVM.Verify LeanSVM.Input
open LeanSVM.Math
open LeanSVM.Verify.DoStep
open Percolator.Verify.TypedModuleMathAndIns
open Percolator.TypedAccounts
open Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedComposition (waveHandlers)

export TypedChainComposition (MarketRules marketRules)

/-! ## 1. Opcode completeness -/

/-- All 21 live opcodes. -/
def liveOps : List LiveOp :=
  [.initDex, .createMarket, .updateOracle, .initPortfolio, .depositCollateral,
   .withdrawCollateral, .depositInsurance, .withdrawInsurance, .refreshLeg, .trade, .liquidate,
   .clearDeadLeg, .startWindDown, .resolveMarket, .claimResolved, .closeAccount, .claimReward,
   .setPortfolioMatcher, .tradeWithMatcher, .depositBuffer, .withdrawBuffer]

theorem liveOps_length : liveOps.length = 21 := by decide

theorem liveOps_codes_nodup : (liveOps.map LiveOp.code).Nodup := by
  unfold liveOps LiveOp.code
  simp only [List.map_cons, List.map_nil]
  decide

theorem liveOps_complete (o : LiveOp) : o ∈ liveOps := by
  cases o <;> simp [liveOps]

/-- A byte is the code of a live opcode iff it is not dead. -/
theorem live_code_iff_not_dead (b : UInt8) : (∃ o : LiveOp, o.code = b) ↔ ¬ isDeadOp b := by
  constructor
  · rintro ⟨o, rfl⟩
    cases o <;> (unfold isDeadOp LiveOp.code; decide)
  · intro h
    have key : ∀ b : UInt8, ¬ isDeadOp b → ∃ o ∈ liveOps, o.code = b := by
      unfold isDeadOp liveOps LiveOp.code
      decide
    obtain ⟨o, _, ho⟩ := key b h
    exact ⟨o, ho⟩

/-- **All opcodes: dispatched and covered.**  For every instruction byte `b` and every world `w`:
* a non-dead byte is the code of a live opcode `o`, and the chain preservation obligation
  `HandlerPres w o` for it is discharged (unconditionally, via `waveHandlers`);
* a dead byte (`1,3,15,18,20`, or `≥ 26`) makes `Core.entrypoint` exit with
  `PErr.invalidInstruction` and leave the state untouched;
* the live opcode set is exactly 21 distinct codes, and includes `8` (`DepositInsurance`), `24`, `25`
  and excludes `15`. -/
theorem all_opcodes_dispatched_and_covered (w : TypedWorld) :
    (∀ b : UInt8, ¬ isDeadOp b → ∃ o : LiveOp, o.code = b ∧ HandlerPres w o) ∧
    (∀ (input : Ptr) (s s1 : SvmState) (n : UInt64) (acc0 : AccountView)
        (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, acc0, ix, progId) s1 → 1 ≤ ix.len.toNat →
      isDeadOp (s.readU8 ix.ptr) →
      Percolator.Core.entrypoint input s = (PErr.invalidInstruction, s)) ∧
    liveOps.length = 21 ∧ (liveOps.map LiveOp.code).Nodup ∧
    LiveOp.depositInsurance.code = 8 ∧ LiveOp.depositBuffer.code = 24 ∧
    LiveOp.withdrawBuffer.code = 25 ∧ isDeadOp 15 := by
  refine ⟨fun b hb => ?_, fun input s s1 n acc0 ix progId hP hL hD =>
    entrypoint_invalid_opcodes_err hP hL hD, liveOps_length, liveOps_codes_nodup,
    rfl, rfl, rfl, by unfold isDeadOp; decide⟩
  obtain ⟨o, ho⟩ := (live_code_iff_not_dead b).mpr hb
  exact ⟨o, ho, (waveHandlers w).get o⟩

/-- Every successful `Core.dispatch` runs exactly one live handler, selected by a non-dead byte. -/
theorem dispatch_ok_is_live {input : Ptr} {s s' : SvmState}
    (hOk : Percolator.Core.dispatch input s = .ok () s') :
    ∃ (o : LiveOp) (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, acc0, ix, progId) s ∧ 1 ≤ ix.len.toNat ∧
      s.readU8 ix.ptr = o.code ∧ ¬ isDeadOp (s.readU8 ix.ptr) ∧ o.handler input s = .ok () s' := by
  obtain ⟨o, n, acc0, ix, progId, s1, hP, hL, hC, hH⟩ := dispatch_ok_exists_op hOk
  have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hP
  subst s1
  exact ⟨o, n, acc0, ix, progId, hP, hL, hC, (live_code_iff_not_dead _).mp ⟨o, hC.symm⟩, hH⟩

/-! ## 2. `MarketRules` frozen across every step -/

/-- Two-state rule immutability: an initialized market of the DEX stays an initialized market of the
    DEX with identical `MarketRules`, or is retired (`closeAccount`); retired stays retired. -/
def RulesFrozen (progId dexKey : Pubkey) (c c' : AccountDb) : Prop :=
  (∀ k a, c.accts k = some a → IsMktAcct progId a → (mktOf a).dex = dexKey →
    ∃ a', c'.accts k = some a' ∧
      ((IsMktAcct progId a' ∧ (mktOf a').dex = dexKey ∧
          marketRules (mktOf a') = marketRules (mktOf a))
        ∨ IsRetiredAcct progId a')) ∧
  (∀ k a, c.accts k = some a → IsRetiredAcct progId a →
    ∃ a', c'.accts k = some a' ∧ IsRetiredAcct progId a')

theorem RulesFrozen.refl (progId dexKey : Pubkey) (c : AccountDb) : RulesFrozen progId dexKey c c :=
  ⟨fun _ a h hl hd => ⟨a, h, Or.inl ⟨hl, hd, rfl⟩⟩, fun _ a h hr => ⟨a, h, hr⟩⟩

theorem RulesFrozen.trans {progId dexKey : Pubkey} {c1 c2 c3 : AccountDb}
    (h12 : RulesFrozen progId dexKey c1 c2) (h23 : RulesFrozen progId dexKey c2 c3) :
    RulesFrozen progId dexKey c1 c3 := by
  obtain ⟨m12, r12⟩ := h12
  obtain ⟨m23, r23⟩ := h23
  refine ⟨fun k a h hl hd => ?_, fun k a h hr => ?_⟩
  · obtain ⟨a2, h2, hc⟩ := m12 k a h hl hd
    rcases hc with ⟨hl2, hd2, hk2⟩ | hr2
    · obtain ⟨a3, h3, hc3⟩ := m23 k a2 h2 hl2 hd2
      rcases hc3 with ⟨hl3, hd3, hk3⟩ | hr3
      · exact ⟨a3, h3, Or.inl ⟨hl3, hd3, hk3.trans hk2⟩⟩
      · exact ⟨a3, h3, Or.inr hr3⟩
    · obtain ⟨a3, h3, hr3⟩ := r23 k a2 h2 hr2
      exact ⟨a3, h3, Or.inr hr3⟩
  · obtain ⟨a2, h2, hr2⟩ := r12 k a h hr
    exact r23 k a2 h2 hr2

/-- A successful run of the compiled handler from an invariant state freezes the market rules. -/
def RulesHandler (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    RulesFrozen w.progId w.dexKey c (commitTx c metas signers sPost)

/-- A market that is live before and after a successful handler run keeps all 10 rule fields. -/
def RulesResidual (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    ∀ (k : Pubkey) (a a' : ChainAcct), c.accts k = some a → IsMktAcct w.progId a →
      (mktOf a).dex = w.dexKey → (commitTx c metas signers sPost).accts k = some a' →
      IsMktAcct w.progId a' → marketRules (mktOf a') = marketRules (mktOf a)

theorem rulesFrozen_of_authFrozen {progId dexKey : Pubkey} {c c' : AccountDb}
    (h : AuthFrozen progId dexKey c c') : RulesFrozen progId dexKey c c' := by
  refine ⟨fun k a hk hl hd => ?_, h.2.2⟩
  obtain ⟨a', hk', hLive | hRetired⟩ := h.2.1 k a hk hl hd
  · exact ⟨a', hk', Or.inl ⟨hLive.1, hLive.2.1, congrArg Prod.snd hLive.2.2⟩⟩
  · exact ⟨a', hk', Or.inr hRetired⟩

theorem rulesHandler (w : TypedWorld) (o : LiveOp) : RulesHandler w o := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSign hRun
  exact rulesFrozen_of_authFrozen ((waveHandlers w).get o c metas signers ix hCpi sPost
    hB hInv hPol hSign hRun).2.1

theorem rulesResidual (w : TypedWorld) (o : LiveOp) : RulesResidual w o := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSign hRun k a a' hk hl hd hk' hl'
  obtain ⟨post, hPost, hCases⟩ :=
    (rulesHandler w o c metas signers ix hCpi sPost hB hInv hPol hSign hRun).1 k a hk hl hd
  have hEq : post = a' := Option.some.inj (hPost.symm.trans hk')
  subst post
  rcases hCases with hLive | hRetired
  · exact hLive.2.2
  · have hMagic : byteArrayReadU32 a'.data 0 = MAGIC_MARKET := hl'.2.2
    exact absurd (hRetired.2.2.symm.trans hMagic) (by decide)

theorem market_rules_frozen_step {w : TypedWorld} {k : StepKind} {c c' : AccountDb}
    (h : TypedChainStep w k c c') (hInv : w.Inv c) : RulesFrozen w.progId w.dexKey c c' :=
  rulesFrozen_of_authFrozen (h.facts (waveHandlers w) hInv).2.1

theorem market_rules_frozen_typedTrace {w : TypedWorld} {log : List StepRec} {c0 cN : AccountDb}
    (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) : RulesFrozen w.progId w.dexKey c0 cN :=
  rulesFrozen_of_authFrozen (typedChainTrace_facts (waveHandlers w) tr h0).2.1

theorem market_rules_frozen_trace (w : TypedWorld) {c0 cN : AccountDb}
    (tr : ProgramAgaveTrace w.progId Percolator.Core.dispatch w.isOffCurve (fun k => k = w.vaultKey)
      w.allowedSigners w.allowedInboundPdas (fun _ => True) c0 cN) (h0 : w.Inv c0) :
    RulesFrozen w.progId w.dexKey c0 cN :=
  rulesFrozen_of_authFrozen (TypedComposition.programAgaveTrace_preserves_globalInv w tr h0).2

/-- Present the compiled ABI entrypoint as a LeanSVM `SvmProgram`. The trace model
    retains the success/error tag that `runEntry` erases. The exit code and resulting
    state come from `Core.entrypoint`. -/
def coreEntrypointProgram (input : Ptr) (s : SvmState) : SvmStep Unit :=
  let result := Percolator.Core.entrypoint input s
  match Percolator.Core.dispatch input s with
  | .ok () _ => .ok () result.2
  | .err _ _ => .err result.1 result.2

theorem coreEntrypointProgram_eq_dispatch : coreEntrypointProgram = Percolator.Core.dispatch := by
  funext input s
  cases h : Percolator.Core.dispatch input s with
  | ok u s' =>
    cases u
    simp only [coreEntrypointProgram, Percolator.Core.entrypoint, SolanaM.runEntry, h]
  | err code s' =>
    simp only [coreEntrypointProgram, Percolator.Core.entrypoint, SolanaM.runEntry, h]

/-- F-03 over the compiled `Percolator.Core.entrypoint`. Across every Agave trace from an
    invariant state, all 21 live opcodes preserve all ten rules of an already-live market
    or retire the account. Retired accounts stay retired. -/
theorem market_rules_frozen_trace_unconditional (w : TypedWorld) {c0 cN : AccountDb}
    (tr : ProgramAgaveTrace w.progId coreEntrypointProgram w.isOffCurve (fun k => k = w.vaultKey)
      w.allowedSigners w.allowedInboundPdas (fun _ => True) c0 cN) (h0 : w.Inv c0) :
    RulesFrozen w.progId w.dexKey c0 cN := by
  rw [coreEntrypointProgram_eq_dispatch] at tr
  exact market_rules_frozen_trace w tr h0

/-! ## 3. `PercolatorVault` margin helpers agree with `Core.Kernels` -/

theorem pvAdlDustMargin_eq_core :
    PercolatorVault.pvAdlDustMargin = Percolator.Core.Kernels.adlDustMargin := rfl

theorem pvComputeMarginWithFloor_eq_core :
    PercolatorVault.pvComputeMarginWithFloor = Percolator.Core.Kernels.computeMarginWithFloor := by
  funext effQty markPrice bps floor
  unfold PercolatorVault.pvComputeMarginWithFloor Percolator.Core.Kernels.computeMarginWithFloor
    Percolator.Core.Kernels.computeMarginReq
  by_cases h : (effQty == 0) = true <;> simp [h]

/-- **F-21**: the vault's ADL-floor margin helper equals `Core.Kernels.computeMarginWithAdlFloor`
    as a monadic function, for ALL inputs and ALL states. -/
theorem pvComputeMarginWithAdlFloor_eq_core :
    PercolatorVault.pvComputeMarginWithAdlFloor = Percolator.Core.Kernels.computeMarginWithAdlFloor := by
  funext effQty oi raw markPrice bps floor
  unfold PercolatorVault.pvComputeMarginWithAdlFloor Percolator.Core.Kernels.computeMarginWithAdlFloor
    Percolator.Core.Kernels.computeMarginReq
  by_cases h : (effQty == 0) = true <;> simp [h, pvAdlDustMargin_eq_core]

/-- The inline `effRaw` computation in `verifyLegMarketEntryKLoop` equals `Kernels.effQtyCeil`. -/
theorem pvInlineEffQty_eq_effQtyCeil (rawB oiSide rawSide : UInt64) :
    (if rawSide == 0 then pure 0
      else if oiSide >= rawSide then pure rawB
      else mulDiv64Ceil rawB oiSide rawSide : SolanaM UInt64) =
    Percolator.Core.Kernels.effQtyCeil rawB oiSide rawSide := rfl

/-! ## 4. `InsuranceModule.handleInitPool`: cooldown guard, seed binding, stored value -/

local macro "skip_pure " h:ident " using " proof:term : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := (do_bind_pure_ok_iff $proof _ _ _ _).mp $h)

private theorem initSystemCalls_split' {s s' : SvmState} {cond : Prop} [Decidable cond]
    {a b c d : SolanaM Unit}
    (h : (if cond then (do a; b; c; d) else (do b; c; d)) s = .ok () s') :
    ∃ sm, (if cond then (do a; b; c) else (do b; c)) s = .ok () sm ∧ d sm = .ok () s' := by
  by_cases hc : cond
  · simp only [ite_eq_left hc] at h ⊢
    obtain ⟨_, s1, ha, h⟩ := (do_bind_ok_iff ..).mp h
    obtain ⟨_, s2, hb, h⟩ := (do_bind_ok_iff ..).mp h
    obtain ⟨_, s3, hc, hd⟩ := (do_bind_ok_iff ..).mp h
    exact ⟨s3, (do_bind_ok_iff ..).mpr ⟨(), s1, ha, (do_bind_ok_iff ..).mpr ⟨(), s2, hb, hc⟩⟩, hd⟩
  · simp only [ite_eq_right hc] at h ⊢
    obtain ⟨_, s1, hb, h⟩ := (do_bind_ok_iff ..).mp h
    obtain ⟨_, s2, hc, hd⟩ := (do_bind_ok_iff ..).mp h
    exact ⟨s2, (do_bind_ok_iff ..).mpr ⟨(), s1, hb, hc⟩, hd⟩

/-- **F-12b** on the compiled `InsuranceModule.handleInitPool` (success path).  With the parse
    `hParse` (state-preserving) and the frame hypotheses of `insModule_init_pins_authorities`
    (pool data span and the four source-key spans are valid/disjoint, and the System CPIs leave those
    four keys unchanged):
    * `ix.len ≥ 18` and the instruction's `cooldownSlots` (LE `u64` at `ix.ptr + 2`) is
      `≤ MAX_COOLDOWN_SLOTS`;
    * the signed System `Allocate`/`Assign` calls (`initSystemCalls`) ran successfully with the
      4-seed PDA `["ins_pool", mkt.key, <the 8 bytes at ix.ptr + 2>, bump]` (both CPIs take the seed
      pointer `ix.ptr + 2`; the seed layout itself is `writeInsPoolPdaSeeds`), with bump = byte `ix.ptr+1`;
    * the stored `InsPoolHeader.cooldownSlots` equals that exact instruction value, and the stored
      `bump` equals the instruction bump. -/
theorem compiled_initPool_binds_cooldown_seed
    {input : Ptr} {s s' : SvmState} {pool payer mkt dex mint perc sys : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseStrict7 input PErr.aliasedAccounts s =
      .ok (pool, payer, mkt, dex, mint, perc, sys, ix, progId) s)
    (hRun : InsuranceModule.handleInitPool input s = .ok () s')
    (hPool : SpanValid (AccountView.dataPtr pool) InsPoolHeader.size)
    (hKeys : ∀ a ∈ [perc, dex, mkt, mint],
      InitKeySpan (AccountView.dataPtr pool) (AccountView.keyPtr a))
    (hSystem : ∀ sm, initSystemCalls pool payer mkt sys ix progId
      (s.readU8 (ix.ptr + 1)) (if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0)
      (s.readU64 (ix.ptr + 10))
      (s.readU64 (pool + ABI.accLamportsOffset)) s = .ok () sm →
      ∀ a ∈ [perc, dex, mkt, mint],
        readPubkey sm (AccountView.keyPtr a) = readPubkey s (AccountView.keyPtr a)) :
    18 ≤ ix.len.toNat ∧
    s.readU64 (ix.ptr + 2) ≤ InsuranceModule.MAX_COOLDOWN_SLOTS ∧
    (∃ sm, initSystemCalls pool payer mkt sys ix progId (s.readU8 (ix.ptr + 1))
        (if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0)
        (s.readU64 (ix.ptr + 10)) (s.readU64 (pool + ABI.accLamportsOffset)) s = .ok () sm) ∧
    (InsPoolHeader.read s' (AccountView.dataPtr pool)).cooldownSlots = s.readU64 (ix.ptr + 2) ∧
    (InsPoolHeader.read s' (AccountView.dataPtr pool)).cooldownSlots ≤
      InsuranceModule.MAX_COOLDOWN_SLOTS ∧
    (InsPoolHeader.read s' (AccountView.dataPtr pool)).bump = s.readU8 (ix.ptr + 1) := by
  have hHdr := insModule_init_pins_authorities hParse hRun hPool hKeys hSystem
  have hCd : (InsPoolHeader.read s' (AccountView.dataPtr pool)).cooldownSlots = s.readU64 (ix.ptr + 2) := by
    rw [hHdr]
  have hBump : (InsPoolHeader.read s' (AccountView.dataPtr pool)).bump = s.readU8 (ix.ptr + 1) := by
    rw [hHdr]
  unfold InsuranceModule.handleInitPool at hRun
  obtain ⟨_, _, hp, h⟩ := (do_bind_ok_iff ..).mp hRun
  rw [hParse] at hp
  cases hp
  obtain ⟨hLen, h⟩ := (do_require_bind_ok _ _ _ _ _ _).mp h
  skip_pure h using (PureM.isSigner _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.isWritable _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.isWritable _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.checkSystemProg _)
  skip_pure h using (PureM.isSigner _)
  skip_pure h using (PureM.require _ _)
  obtain ⟨_, _, hb, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨hv1, hs1⟩ := (loadU8_ok_iff ..).mp hb
  subst hv1
  obtain rfl := hs1.symm
  obtain ⟨_, _, hc, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨hv2, hs2⟩ := (loadU64_ok_iff ..).mp hc
  subst hv2
  obtain rfl := hs2.symm
  obtain ⟨_, _, hr, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨hv3, hs3⟩ := (loadU64_ok_iff ..).mp hr
  subst hv3
  obtain rfl := hs3.symm
  replace h := TypedInsuranceSpecs.peel_optLoad h
  obtain ⟨hMax, h⟩ := (do_require_bind_ok _ _ _ _ _ _).mp h
  have hMax' : s.readU64 (ix.ptr + 2) ≤ InsuranceModule.MAX_COOLDOWN_SLOTS := of_decide_eq_true hMax
  obtain ⟨_, h⟩ := (do_require_bind_ok _ _ _ _ _ _).mp h
  refine ⟨?_, hMax', ?_, hCd, hCd ▸ hMax', hBump⟩
  · exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLen)
  · obtain ⟨_, h⟩ := (do_require_bind_ok _ _ _ _ _ _).mp h
    skip_pure h using (PureM.pubkeyEq _ _)
    skip_pure h using (PureM.require _ _)
    skip_pure h using (PureM.dataLen _)
    skip_pure h using (PureM.require _ _)
    skip_pure h using (PureM.pubkeyEq _ _)
    skip_pure h using (PureM.require _ _)
    skip_pure h using (PureM.dataLen _)
    skip_pure h using (PureM.require _ _)
    skip_pure h using (PureM.loadU32 _ _)
    skip_pure h using (PureM.require _ _)
    skip_pure h using (PureM.pubkeyEq _ _)
    skip_pure h using (PureM.require _ _)
    skip_pure h using (PureM.pubkeyEq _ _)
    skip_pure h using (PureM.require _ _)
    skip_pure h using (PureM.pubkeyEq _ _)
    skip_pure h using (PureM.require _ _)
    skip_pure h using (PureM.dataLen _)
    skip_pure h using (PureM.require _ _)
    skip_pure h using (PureM.loadU32 _ _)
    skip_pure h using (PureM.require _ _)
    skip_pure h using (PureM.pubkeyEq _ _)
    skip_pure h using (PureM.require _ _)
    obtain ⟨_, _, hb, h⟩ := (do_bind_ok_iff ..).mp h
    change rawLoadU64 (pool + ABI.accLamportsOffset) _ = .ok _ _ at hb
    obtain ⟨hv4, hs4⟩ := (rawLoadU64_ok_iff ..).mp hb
    subst hv4
    obtain rfl := hs4.symm
    obtain ⟨sm, hSys, _⟩ := initSystemCalls_split' h
    exact ⟨sm, hSys⟩

/-! ## 5. Genesis `initDex` record and OCO sibling cancel -/

/-- **Genesis (Dex-record level).**  Any successful compiled `Core.SimpleOps.handleInitDex` run
    (Op 0, which requires a zero-magic preallocated account) writes a genesis `Dex` whose every
    bucket is zero, `vaultBalance = 0`, `nextMarketId = 1`, `magic = MAGIC_DEX`, and therefore
    satisfies `DexBucketsConserved`.  NOT proved here: the SPL-vault half of the chain invariant
    (`TypedChainGlobalInvAt`), see the summary. -/
theorem genesis_initDex_dex_record {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Percolator.Core.SimpleOps.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p,
      let d := Dex.read t b.dexData
      d.magic = MAGIC_DEX ∧ d.vaultBalance = 0 ∧ d.totalCapital = 0 ∧ d.totalInsurance = 0 ∧
      d.totalResidual = 0 ∧ d.totalRewards = 0 ∧ d.totalBuffer = 0 ∧ d.nextMarketId = 1 ∧
      DexBucketsConserved d := by
  obtain ⟨b, _, _, start, bump, decimals, freeze, hRec, hCons⟩ :=
    Percolator.Verify.TypedSimpleSpecs.handleInitDex_spec bounds run
  refine ⟨b, ?_⟩
  dsimp only
  refine ?_
  have h := hRec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCons⟩ <;> rw [h] <;> rfl

/-- **OCO fill cancels sibling** (pure `LimitMatcher` model): a fill of at least the sibling's
    remaining quantity zeroes it; in general the decrement is `min fill rem ≤ rem`. -/
theorem oco_fill_cancels_sibling_when_fill_covers (fillQty remOco : Nat) :
    min fillQty remOco ≤ remOco ∧ (fillQty ≥ remOco → remOco - min fillQty remOco = 0) :=
  LimitMatcher.oco_sync_cancels_partner fillQty remOco

#print axioms genesis_initDex_dex_record
#print axioms compiled_initPool_binds_cooldown_seed
#print axioms oco_fill_cancels_sibling_when_fill_covers
#print axioms all_opcodes_dispatched_and_covered
#print axioms dispatch_ok_is_live
#print axioms rulesResidual
#print axioms market_rules_frozen_trace_unconditional
#print axioms pvComputeMarginWithAdlFloor_eq_core
#print axioms pvInlineEffQty_eq_effQtyCeil

end Percolator.Verify.TypedFrozenAndGenesis
