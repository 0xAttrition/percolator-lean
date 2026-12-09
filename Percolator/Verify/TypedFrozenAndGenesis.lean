import LeanSVM.Verify.HandlerAuto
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
open LeanSVM.Verify.DoStep Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedModuleMathAndIns
open Percolator.TypedAccounts
open Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedComposition (waveHandlers)

export TypedChainComposition (MarketRules marketRules)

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

theorem live_code_iff_not_dead (b : UInt8) : (∃ o : LiveOp, o.code = b) ↔ ¬ isDeadOp b := by
  constructor
  · rintro ⟨o, rfl⟩
    cases o <;> unfold isDeadOp LiveOp.code <;> decide
  · intro h
    have key : ∀ b : UInt8, ¬ isDeadOp b → ∃ o ∈ liveOps, o.code = b := by
      unfold isDeadOp liveOps LiveOp.code
      decide
    obtain ⟨o, _, ho⟩ := key b h
    exact ⟨o, ho⟩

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
    rfl, rfl, rfl, by
      unfold isDeadOp
      decide⟩
  obtain ⟨o, ho⟩ := (live_code_iff_not_dead b).mpr hb
  exact ⟨o, ho, (waveHandlers w).get o⟩

theorem dispatch_ok_is_live {input : Ptr} {s s' : SvmState}
    (hOk : Percolator.Core.dispatch input s = .ok () s') :
    ∃ (o : LiveOp) (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, acc0, ix, progId) s ∧ 1 ≤ ix.len.toNat ∧
      s.readU8 ix.ptr = o.code ∧ ¬ isDeadOp (s.readU8 ix.ptr) ∧ o.handler input s = .ok () s' := by
  obtain ⟨o, n, acc0, ix, progId, s1, hP, hL, hC, hH⟩ := dispatch_ok_exists_op hOk
  have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hP
  subst s1
  exact ⟨o, n, acc0, ix, progId, hP, hL, hC, (live_code_iff_not_dead _).mp ⟨o, hC.symm⟩, hH⟩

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
  unfold RulesFrozen at *
  grind

def RulesHandler (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    RulesFrozen w.progId w.dexKey c (commitTx c metas signers sPost)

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

def coreEntrypointProgram (input : Ptr) (s : SvmState) : SvmStep Unit :=
  let result := Percolator.Core.entrypoint input s
  match Percolator.Core.dispatch input s with
  | .ok () _ => .ok () result.2
  | .err _ _ => .err result.1 result.2

theorem coreEntrypointProgram_eq_dispatch : coreEntrypointProgram = Percolator.Core.dispatch := by
  funext input s
  cases h : Percolator.Core.dispatch input s with
  | ok u s' => cases u <;> simp [coreEntrypointProgram, Percolator.Core.entrypoint, SolanaM.runEntry, h]
  | err code s' => simp [coreEntrypointProgram, Percolator.Core.entrypoint, SolanaM.runEntry, h]

theorem market_rules_frozen_trace_unconditional (w : TypedWorld) {c0 cN : AccountDb}
    (tr : ProgramAgaveTrace w.progId coreEntrypointProgram w.isOffCurve (fun k => k = w.vaultKey)
      w.allowedSigners w.allowedInboundPdas (fun _ => True) c0 cN) (h0 : w.Inv c0) :
    RulesFrozen w.progId w.dexKey c0 cN := by
  rw [coreEntrypointProgram_eq_dispatch] at tr
  exact market_rules_frozen_trace w tr h0

theorem pvAdlDustMargin_eq_core :
    PercolatorVault.pvAdlDustMargin = Percolator.Core.Kernels.adlDustMargin := rfl

theorem pvComputeMarginWithFloor_eq_core :
    PercolatorVault.pvComputeMarginWithFloor = Percolator.Core.Kernels.computeMarginWithFloor := by
  funext effQty markPrice bps floor
  unfold PercolatorVault.pvComputeMarginWithFloor Percolator.Core.Kernels.computeMarginWithFloor
    Percolator.Core.Kernels.computeMarginReq
  by_cases h : (effQty == 0) = true <;> simp [h]

theorem pvComputeMarginWithAdlFloor_eq_core :
    PercolatorVault.pvComputeMarginWithAdlFloor = Percolator.Core.Kernels.computeMarginWithAdlFloor := by
  funext effQty oi raw markPrice bps floor
  unfold PercolatorVault.pvComputeMarginWithAdlFloor Percolator.Core.Kernels.computeMarginWithAdlFloor
    Percolator.Core.Kernels.computeMarginReq
  by_cases h : (effQty == 0) = true <;> simp [h, pvAdlDustMargin_eq_core]

theorem pvInlineEffQty_eq_effQtyCeil (rawB oiSide rawSide : UInt64) :
    (if rawSide == 0 then pure 0
      else if oiSide >= rawSide then pure rawB
      else mulDiv64Ceil rawB oiSide rawSide : SolanaM UInt64) =
    Percolator.Core.Kernels.effQtyCeil rawB oiSide rawSide := rfl

private theorem systemPrefix {s t : SvmState} {cond : Prop} [Decidable cond]
    {a b c d : SolanaM Unit}
    (h : (if cond then (a >>= fun _ => b >>= fun _ => c >>= fun _ => d)
      else (b >>= fun _ => c >>= fun _ => d)) s = .ok () t) :
    ∃ u, (if cond then (a >>= fun _ => b >>= fun _ => c) else (b >>= fun _ => c)) s = .ok () u ∧
      d u = .ok () t := by
  have extract (m : SolanaM Unit) (run : (m >>= fun _ => d) s = .ok () t) :
      ∃ u, m s = .ok () u ∧ d u = .ok () t := by
    obtain ⟨r, u, hu, hd⟩ := (do_bind_ok_iff ..).mp run
    cases r
    exact ⟨u, hu, hd⟩
  apply extract
  by_cases hc : cond <;> simpa only [hc, ↓reduceIte, sbind_assoc] using h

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
  have hdr := insModule_init_pins_authorities hParse hRun hPool hKeys hSystem
  unfold InsuranceModule.handleInitPool at hRun
  obtain ⟨_, _, hp, h⟩ := (do_bind_ok_iff ..).mp hRun
  rw [hParse] at hp
  cases hp
  dsimp only at h
  svm_peel_fast h
  have len := UInt64.le_iff_toNat_le.mp (show (18 : UInt64) ≤ ix.len by assumption)
  replace h := TypedInsuranceSpecs.peel_optLoad h
  svm_peel_fast h
  have cooldown : s.readU64 (ix.ptr + 2) ≤ InsuranceModule.MAX_COOLDOWN_SLOTS := by
    first | assumption | exact of_decide_eq_true (by assumption)
  obtain ⟨sm, sysRun, _⟩ := systemPrefix h
  exact ⟨len, cooldown, ⟨sm, sysRun⟩, by rw [hdr], by simpa only [hdr] using cooldown, by rw [hdr]⟩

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCons⟩ <;> rw [hRec] <;> rfl

theorem oco_fill_cancels_sibling_when_fill_covers (fillQty remOco : Nat) :
    min fillQty remOco ≤ remOco ∧ (fillQty ≥ remOco → remOco - min fillQty remOco = 0) :=
  LimitMatcher.oco_sync_cancels_partner fillQty remOco

end Percolator.Verify.TypedFrozenAndGenesis
