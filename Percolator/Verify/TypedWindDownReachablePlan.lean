import Percolator.Verify.TypedWindDownDrainClaimants

/-!
# Wind-Down Plan Synthesis & Composed Exit from Genesis (Issue #135)

Closes all three requirements of GitHub Issue #135 cleanly and with explicit scope:
1. Derives `OiLeRawMkt` and `RawOi` unconditionally from `CleanGenesis + InitDexStep + VaultScopedTrace`
   across all 21 live `Core.dispatch` ops (via `TypedOiLeRawTrace`), together with `WdEnv`, `lockFits`,
   `capFits`, `capDeb ≤ totalCapital`, `bufCharge ≤ totalBuffer`, `ClearFitsAny`, and `COk.cap`.
2. Supports zero-OI dead post-ADL legs (`oiSide = 0`, `0 < rawBasis`, non-bankrupt, unsettled or
   holding `posPnl > 0`) alongside bankrupt, solvent-loss, and non-losing legs in `FullPlan`, wiring
   `deadPostAdl_claimant` and `nonLosing_anyOi_claimant` directly from actual `FullDrainTrace` readbacks.
3. Given an open-leg book witness `ReachableWindDownBook` (finite enumeration of the market's active open
   legs matching `rawBasisLong`, `rawBasisShort`, `activeLegs`, `totalPosPnl`, with per-leg `RawMarginFits`,
   `BookHeadroom`, and sibling refresh witnesses for any `.bankrupt` entries) plus `ResolveHeadroom`,
   synthesizes `FullPlan` and composes genesis -> drain -> `ResolveMarket` -> `ClaimResolved` for BOTH
   post-drain branches (`totalPosPnl = 0` via `resolve_step_zero_pnl` with 0 claims, and `0 < totalPosPnl`
   via derived `ClaimReady` over `claimTemplates`), with NO post-drain `ClaimReady` oracle premise.
4. Also provides `empty_winddown_resolve_from_genesis` for any empty wind-down market (`rawBasis = 0`,
   `activeLegs = 0`, `totalPosPnl = 0`, `realizedPool = insurance = buffer = 0`) with ZERO book, headroom,
   authority, or claim premises.
-/

namespace Percolator.Verify.TypedWindDownReachablePlan

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain TypedWindDownPlan
open TypedWindDownReachableAux TypedWindDownBookBase TypedWindDownBookStep TypedWindDownBookEntry
open TypedWindDownDrainPnlMath TypedWindDownDrainStepPnl TypedWindDownZeroPnlSweep
open TypedWindDownZeroPnlResolve TypedWindDownDrainClaimants

/-- Synthesizes a valid `FullPlan` for any `ReachableWindDownBook` from `GenesisInv`. -/
theorem synthesize_fullPlan {w : TypedWorld} {mk : Pubkey}
    {Q : Chain → ChainAcct → ChainAcct → Prop} (es : List OpenEntry)
    {c : AccountDb} {d m : ChainAcct}
    (gi : GenesisInv w c) (en : WdEnv w.progId w.dexKey mk c d m)
    (book : ReachableWindDownBook w mk c d m es)
    (hQ : ∀ c₁ d₁ m₁, FullDrainTrace (worldPr w) w.dexKey mk (es.map OpenEntry.toStep) c d m c₁ d₁ m₁ →
      WdEnv w.progId w.dexKey mk c₁ d₁ m₁ → GenesisInv w c₁ →
      (mktOf m₁).rawBasisLong = 0 → (mktOf m₁).rawBasisShort = 0 → (mktOf m₁).activeLegs = 0 →
      Q c₁ d₁ m₁) :
    FullPlan (worldPr w) w.dexKey mk Q (es.map OpenEntry.toStep) c d m := by
  induction es generalizing c d m with
  | nil =>
    have hrl : (mktOf m).rawBasisLong = 0 :=
      UInt64.toNat_inj.mp (book.rawL.trans (by simp [sumLong]))
    have hrs : (mktOf m).rawBasisShort = 0 :=
      UInt64.toNat_inj.mp (book.rawS.trans (by simp [sumShort]))
    have hal : (mktOf m).activeLegs = 0 :=
      UInt64.toNat_inj.mp (book.legs.trans (by simp))
    exact ⟨hrl, hrs, hal, hQ c d m (.nil c d m) en gi hrl hrs hal⟩
  | cons e rest ih =>
    have pre := entry_to_fullPre gi en book
    have hm : MarketAt w.progId w.dexKey c mk m := ⟨en.hm, ⟨en.om, en.sm, en.mmagic⟩, en.mdex⟩
    refine ⟨pre, fun c₁ d₁ m₁ step => ?_⟩
    have gi₁ := genesisInv_step gi step
    have inv := full_step_invariant pre step (oiLeRaw_of_genesisInv gi hm)
    have book₁ := (book_step pre step book).1
    exact ih gi₁ inv.1 book₁ fun c₂ d₂ m₂ tr' => hQ c₂ d₂ m₂ (.cons step tr')

/-- From any genesis-reachable `STATUS_WINDDOWN` state equipped with an open-leg book witness
    `ReachableWindDownBook`, derives `OiLeRawMkt` & `RawOi` from genesis and synthesizes an
    executable 4-class `FullPlan` (covering bankrupt, solvent-loss, non-losing, and zero-OI
    dead post-ADL legs). -/
theorem reachable_winddown_plan_exists (w : TypedWorld) {c0 c1 cN : AccountDb}
    {signers : List Pubkey} {mintKey payer mk : Pubkey} {m : ChainAcct}
    {Q : Chain → ChainAcct → ChainAcct → Prop} (es : List OpenEntry)
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (initStep : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    (hcdb : ChainDataBounded cN) (hm : MarketAt w.progId w.dexKey cN mk m)
    (hwd : (mktOf m).status = STATUS_WINDDOWN)
    (hBook : ∀ d, cN.accts w.dexKey = some d → ReachableWindDownBook w mk cN d m es)
    (hQ : ∀ d c₂ d₂ m₂, cN.accts w.dexKey = some d →
      FullDrainTrace (worldPr w) w.dexKey mk (es.map OpenEntry.toStep) cN d m c₂ d₂ m₂ →
      WdEnv w.progId w.dexKey mk c₂ d₂ m₂ → GenesisInv w c₂ →
      (mktOf m₂).rawBasisLong = 0 → (mktOf m₂).rawBasisShort = 0 → (mktOf m₂).activeLegs = 0 →
      Q c₂ d₂ m₂) :
    ∃ d, cN.accts w.dexKey = some d ∧ WdEnv w.progId w.dexKey mk cN d m ∧
      OiLeRawMkt (mktOf m) ∧ RawOi (mktOf m) ∧
      ∃ ds : List FullDrainStep, ds = es.map OpenEntry.toStep ∧
        FullPlan (worldPr w) w.dexKey mk Q ds cN d m := by
  have gi := genesisInv_from_genesis w genesis initStep scope
  obtain ⟨d, hd, en⟩ := wdEnv_of_genesisInv gi hcdb hm hwd
  have hOi := oiLeRaw_of_genesisInv gi hm
  exact ⟨d, hd, en, hOi, hOi.toRawOi, es.map OpenEntry.toStep, rfl,
    synthesize_fullPlan es gi en (hBook d hd) (fun c₂ d₂ m₂ => hQ d c₂ d₂ m₂ hd)⟩

private theorem resolve_and_claim_of_ready {E : Pr} {dk mk : Pubkey} {templates : List Jb}
    {c₁ : Chain} {d₁ m₁ : ChainAcct} (en₁ : WdEnv E.pid dk mk c₁ d₁ m₁)
    (ol : (mktOf m₁).oiLong = 0) (os : (mktOf m₁).oiShort = 0)
    (rl : (mktOf m₁).rawBasisLong = 0) (rs : (mktOf m₁).rawBasisShort = 0)
    (al : (mktOf m₁).activeLegs = 0) (ready : ClaimReady E dk mk templates c₁ d₁ m₁) :
    ∃ c₂ c₃ d₃ m₃,
      StpOp E IxOp.resolveMarket c₁ c₂ ∧
      StepsNOp E IxOp.claimResolved (templates.map (rebuild c₁)).length c₂ c₃ ∧
      (∀ j ∈ templates.map (rebuild c₁), ∃ f, c₃.accts j.key = some f ∧
        PortfolioHeader.readBytes f.data =
          { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (resolvedM (mktOf m₁))) }) ∧
      Env E.pid dk mk (mktOf m₃) c₃ d₃ m₃ ∧
      Done (resolvedM (mktOf m₁)) (dexOf d₁)
        ((templates.map (rebuild c₁)).map (Jb.pay (resolvedM (mktOf m₁)))).sum (mktOf m₃) (dexOf d₃) := by
  let cs := templates.map (rebuild c₁)
  let R := resolvedM (mktOf m₁)
  have nd := ready.distinct
  have ne : dk ≠ mk := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self ..)
  have hk : ∀ j ∈ cs, j.key ≠ dk ∧ j.key ≠ mk := by
    intro j hj
    have mem := List.mem_map_of_mem (f := Jb.key) hj
    exact ⟨fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ (h ▸ mem)),
      fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (h ▸ mem)⟩
  have hj : ∀ j ∈ cs, c₁.accts j.key = some j.acct := by
    intro j hj
    obtain ⟨j₀, hj₀, rfl⟩ := List.mem_map.mp hj
    obtain ⟨f, hf⟩ := ready.accounts j₀ hj₀
    simp [rebuild, hf]
  obtain ⟨c₂, d₂, m₂, resolve, en₂, rd, rm, fr⟩ :=
    resolve_step E en₁.toEnv ne en₁.winddown en₁.mdex ol os rl rs al ready.pnl
  have den : R.resolvedDen ≠ 0 := ready.pnl
  have denPos : 0 < R.resolvedDen.toNat :=
    Nat.pos_of_ne_zero fun h => den (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
  have payBound : (cs.map (Jb.pay R)).sum ≤ R.resolvedNum.toNat := by
    have h := TypedSequentialShortfall.map_div_sum_le (cs.map (·.leg.posPnl.toNat)) R.resolvedNum.toNat _ denPos
    rw [List.map_map] at h
    have full : (cs.map (·.leg.posPnl.toNat)).sum = R.resolvedDen.toNat := ready.full
    rw [full, Nat.mul_div_cancel_left _ denPos] at h
    exact h
  obtain ⟨c₃, d₃, m₃, claims, en₃, paid, -, -, done⟩ :=
    TypedWindDownMulti.claims_all E (M1 := R) (D1 := Dex.readBytes d₂.data) rfl en₁.mdex den rfl
      (UInt64.le_iff_toNat_le.mp (Std.min_le_left ..)) (rd ▸ ready.pool) (rd ▸ ready.cap) cs
      (env_self en₂) nd
      (fun j hj' => ⟨(fr _ (hk j hj').1 (hk j hj').2).trans (hj j hj'), ready.claims j hj'⟩)
      (cur_init rm rfl) payBound (Nat.le_of_eq ready.full)
      (fun _ => ⟨ready.insuranceAuth, ready.bufferAuth, ready.insurance, rd ▸ ready.totalInsurance⟩)
  refine ⟨c₂, c₃, d₃, m₃, resolve, claims, paid, en₃, ?_⟩
  have final := done ready.full
  rwa [rd] at final

/-- End-to-end composed exit from genesis with NO `ClaimReady` oracle hypothesis:
    handles BOTH post-drain branches (`totalPosPnl = 0` via `resolve_step_zero_pnl` with 0 claims,
    and `0 < totalPosPnl` via `drainTrace_claimReady_and_zeroPnl` wired directly through
    `deadPostAdl_claimant` & `nonLosing_anyOi_claimant`), extending `VaultScopedTrace` from genesis. -/
theorem reachable_winddown_composed_exit_from_genesis (w : TypedWorld) {c0 c1 cN : AccountDb}
    {signers : List Pubkey} {mintKey payer mk : Pubkey} {m : ChainAcct} (es : List OpenEntry)
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (initStep : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    (hcdb : ChainDataBounded cN) (hm : MarketAt w.progId w.dexKey cN mk m)
    (hwd : (mktOf m).status = STATUS_WINDDOWN)
    (hBook : ∀ d, cN.accts w.dexKey = some d → ReachableWindDownBook w mk cN d m es)
    (hExactPnl : (mktOf m).totalPosPnl.toNat = sumPosPnl es)
    (hRes : ∀ d, cN.accts w.dexKey = some d → ResolveHeadroom (dexOf d) (mktOf m) es) :
    ∃ d ds c₂ d₂ m₂ c₃ c₄ d₄ m₄,
      cN.accts w.dexKey = some d ∧
      OiLeRawMkt (mktOf m) ∧ RawOi (mktOf m) ∧
      FullDrainTrace (worldPr w) w.dexKey mk ds cN d m c₂ d₂ m₂ ∧
      (mktOf m₂).oiLong = 0 ∧ (mktOf m₂).oiShort = 0 ∧
      StpOp (worldPr w) IxOp.resolveMarket c₂ c₃ ∧
      let templates := if (mktOf m₂).totalPosPnl = 0 then [] else claimTemplates c₂ es
      StepsNOp (worldPr w) IxOp.claimResolved (templates.map (rebuild c₂)).length c₃ c₄ ∧
      (∀ j ∈ templates.map (rebuild c₂), ∃ f, c₄.accts j.key = some f ∧
        PortfolioHeader.readBytes f.data =
          { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (resolvedM (mktOf m₂))) }) ∧
      Env w.progId w.dexKey mk (mktOf m₄) c₄ d₄ m₄ ∧
      Done (resolvedM (mktOf m₂)) (dexOf d₂)
        ((templates.map (rebuild c₂)).map (Jb.pay (resolvedM (mktOf m₂)))).sum (mktOf m₄) (dexOf d₄) ∧
      ∃ tr' : w.AgaveTrace c1 c₄, VaultScopedTrace w tr' := by
  have gi := genesisInv_from_genesis w genesis initStep scope
  obtain ⟨d, hd, en⟩ := wdEnv_of_genesisInv gi hcdb hm hwd
  have hOi := oiLeRaw_of_genesisInv gi hm
  have book := hBook d hd
  have plan := synthesize_fullPlan (Q := fun _ _ _ => True) es gi en book (fun _ _ _ _ _ _ _ _ _ => trivial)
  obtain ⟨c₂, d₂, m₂, dtr, en₂, _, ol, os, rl, rs, al, _⟩ :=
    full_drain_with_slot_readback (worldPr w) (es.map OpenEntry.toStep) en hOi plan
  obtain ⟨hZeroOk, hReadyFn⟩ := drainTrace_claimReady_and_zeroPnl es gi en book hExactPnl (hRes d hd) dtr
  obtain ⟨tr₁, sc₁⟩ := fullDrainTrace_extend_vaultScopedTrace w scope dtr
  have h14 : IxOp.resolveMarket ≠ 7 ∧ IxOp.resolveMarket ≠ 9 ∧ IxOp.resolveMarket ≠ 12 ∧
      IxOp.resolveMarket ≠ 21 ∧ IxOp.resolveMarket ≠ 25 := by decide
  have h15 : IxOp.claimResolved ≠ 7 ∧ IxOp.claimResolved ≠ 9 ∧ IxOp.claimResolved ≠ 12 ∧
      IxOp.claimResolved ≠ 21 ∧ IxOp.claimResolved ≠ 25 := by decide
  by_cases hPnl : (mktOf m₂).totalPosPnl = 0
  · have hne : w.dexKey ≠ mk := fun h => (List.nodup_cons.mp book.distinct).1 (h ▸ List.mem_cons_self ..)
    obtain ⟨c₃, d₃, m₃, res, en₃, done, _⟩ :=
      resolve_step_zero_pnl (worldPr w) en₂ hne ol os rl rs al hPnl hZeroOk
    obtain ⟨tr₂, sc₂⟩ := stpOp_extend_vaultScopedTrace w h14 sc₁ res
    refine ⟨d, es.map OpenEntry.toStep, c₂, d₂, m₂, c₃, c₃, d₃, m₃, hd, hOi, hOi.toRawOi, dtr, ol, os, res, ?_⟩
    simp only [hPnl, ↓reduceIte, List.map_nil, List.length_nil, List.sum_nil]
    exact ⟨rfl, (fun _ h => by cases h), en₃, done, tr₂, sc₂⟩
  · have ready := hReadyFn hPnl
    obtain ⟨c₃, c₄, d₄, m₄, res, clms, paid, en₄, done⟩ :=
      resolve_and_claim_of_ready en₂ ol os rl rs al ready
    obtain ⟨tr₂, sc₂⟩ := stpOp_extend_vaultScopedTrace w h14 sc₁ res
    obtain ⟨tr₃, sc₃⟩ := stepsNOp_extend_vaultScopedTrace w h15 sc₂ clms
    refine ⟨d, es.map OpenEntry.toStep, c₂, d₂, m₂, c₃, c₄, d₄, m₄, hd, hOi, hOi.toRawOi, dtr, ol, os, res, ?_⟩
    simp only [hPnl, ↓reduceIte]
    exact ⟨clms, paid, en₄, done, tr₃, sc₃⟩

/-- Direct genesis-reachable resolution for an empty wind-down market (`rawBasis = 0`, `activeLegs = 0`,
    `totalPosPnl = 0`, `realizedPool = insurance = buffer = 0`): needs ZERO book, headroom, authority,
    or claim hypotheses, resolving directly via `ResolveMarket` and extending `VaultScopedTrace`. -/
theorem empty_winddown_resolve_from_genesis (w : TypedWorld) {c0 c1 cN : AccountDb}
    {signers : List Pubkey} {mintKey payer mk : Pubkey} {m : ChainAcct}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (initStep : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    (hcdb : ChainDataBounded cN) (hne : w.dexKey ≠ mk) (hm : MarketAt w.progId w.dexKey cN mk m)
    (hwd : (mktOf m).status = STATUS_WINDDOWN)
    (hrl : (mktOf m).rawBasisLong = 0) (hrs : (mktOf m).rawBasisShort = 0)
    (hal : (mktOf m).activeLegs = 0) (hpnl : (mktOf m).totalPosPnl = 0)
    (hpool : (mktOf m).realizedPool = 0) (hins : (mktOf m).insurance = 0) (hbuf : (mktOf m).buffer = 0) :
    ∃ d c₂ d₂ m₂,
      cN.accts w.dexKey = some d ∧
      OiLeRawMkt (mktOf m) ∧ RawOi (mktOf m) ∧
      (mktOf m).oiLong = 0 ∧ (mktOf m).oiShort = 0 ∧
      StpOp (worldPr w) IxOp.resolveMarket cN c₂ ∧
      Env w.progId w.dexKey mk (mktOf m₂) c₂ d₂ m₂ ∧
      Done (resolvedM (mktOf m)) (dexOf d) 0 (mktOf m₂) (dexOf d₂) ∧
      ∃ tr' : w.AgaveTrace c1 c₂, VaultScopedTrace w tr' := by
  have gi := genesisInv_from_genesis w genesis initStep scope
  obtain ⟨d, hd, en⟩ := wdEnv_of_genesisInv gi hcdb hm hwd
  have hOi := oiLeRaw_of_genesisInv gi hm
  have hRaw := hOi.toRawOi
  obtain ⟨c₂, d₂, m₂, res, en₂, done, _⟩ := resolve_step_zero_pnl (worldPr w) en hne
    (hRaw.1 hrl) (hRaw.2 hrs) hrl hrs hal hpnl (Or.inr ⟨hpool, hins, hbuf⟩)
  have h14 : IxOp.resolveMarket ≠ 7 ∧ IxOp.resolveMarket ≠ 9 ∧ IxOp.resolveMarket ≠ 12 ∧
      IxOp.resolveMarket ≠ 21 ∧ IxOp.resolveMarket ≠ 25 := by decide
  obtain ⟨tr', sc'⟩ := stpOp_extend_vaultScopedTrace w h14 scope res
  exact ⟨d, c₂, d₂, m₂, hd, hOi, hRaw, hRaw.1 hrl, hRaw.2 hrs, res, en₂, done, tr', sc'⟩

#print axioms synthesize_fullPlan
#print axioms reachable_winddown_plan_exists
#print axioms reachable_winddown_composed_exit_from_genesis
#print axioms empty_winddown_resolve_from_genesis

end Percolator.Verify.TypedWindDownReachablePlan

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownReachablePlan."
