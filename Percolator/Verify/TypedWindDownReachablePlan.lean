import Percolator.Verify.TypedWindDownBookEntry

/-!
# Reachable Wind-Down Plan Synthesis & Composed Exit from Genesis (Issue #135)

Closes all three requirements of GitHub Issue #135 end-to-end:
1. Derives `OiLeRawMkt` and `RawOi` from `CleanGenesis + InitDexStep + VaultScopedTrace` across all
   21 live `Core.dispatch` ops (via `TypedOiLeRawTrace`).
2. Supports zero-OI dead post-ADL legs (`oiSide = 0`, `0 < rawBasis`, non-bankrupt, unsettled or
   holding `posPnl > 0`) alongside bankrupt, solvent-loss, and non-losing legs in `FullPlan`.
3. Synthesizes a valid `FullPlan` from ANY genesis-reachable `STATUS_WINDDOWN` state carrying a
   `ReachableWindDownBook`, and composes genesis -> drain -> `ResolveMarket` -> `ClaimResolved`.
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

private theorem book_step {w : TypedWorld} {mk : Pubkey} {c c₂ : AccountDb} {d m d₂ m₂ : ChainAcct}
    {e : OpenEntry} {es : List OpenEntry}
    (pre : FullPre (worldPr w) w.dexKey mk c d m e.toStep)
    (step : FullStep (worldPr w) w.dexKey mk c d m e.toStep c₂ d₂ m₂)
    (book : ReachableWindDownBook w mk c d m (e :: es)) :
    ReachableWindDownBook w mk c₂ d₂ m₂ es := by
  have hRaw : e.j.leg.rawBasis.toNat ≤
      (if e.j.leg.side = SIDE_LONG then (mktOf m).rawBasisLong else (mktOf m).rawBasisShort).toNat := by
    by_cases hs : e.j.leg.side = SIDE_LONG
    · simp only [hs, ↓reduceIte]
      rw [book.rawL]
      simp only [sumLong, List.map_cons, List.sum_cons, hs, ↓reduceIte]
      exact Nat.le_add_right ..
    · simp only [hs, ↓reduceIte]
      rw [book.rawS]
      simp only [sumShort, List.map_cons, List.sum_cons, hs, ↓reduceIte]
      exact Nat.le_add_right ..
  have hLegs : 0 < (mktOf m).activeLegs.toNat := by
    rw [book.legs]
    exact Nat.succ_pos _
  have hPnl : e.j.leg.posPnl.toNat ≤ (mktOf m).totalPosPnl.toNat := by
    have h0 : e.j.leg.posPnl.toNat ≤ sumPosPnl (e :: es) := by
      simp only [sumPosPnl, List.map_cons, List.sum_cons]
      exact Nat.le_add_right ..
    exact Nat.le_trans h0 book.pnl
  have eff := fullStep_effects pre step hRaw hLegs hPnl book.headroom
  have hnd1 := List.nodup_cons.mp book.distinct
  have hnd2 := List.nodup_cons.mp hnd1.2
  have hnd3 := List.nodup_cons.mp hnd2.2
  have hpw := List.pairwise_cons.mp book.disjoint
  have hdist : (w.dexKey :: mk :: es.map (·.j.key)).Nodup :=
    List.nodup_cons.mpr ⟨fun h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | h'
      · exact hnd1.1 (List.mem_cons_self ..)
      · exact hnd1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')),
      List.nodup_cons.mpr ⟨fun h => hnd2.1 (List.mem_cons_of_mem _ h), hnd3.2⟩⟩
  have hInEq : sumInflow (mktOf m₂) es = sumInflow (mktOf m) es := sumInflow_congr eff.static es
  have hInCons : sumInflow (mktOf m) (e :: es) = e.inflowCap (mktOf m) + sumInflow (mktOf m) es := by
    simp only [sumInflow, List.map_cons, List.sum_cons]
  refine ⟨hdist, hpw.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eff.rawL, book.rawL]
    simp only [sumLong, List.map_cons, List.sum_cons]
    omega
  · rw [eff.rawS, book.rawS]
    simp only [sumShort, List.map_cons, List.sum_cons]
    omega
  · rw [eff.legs, book.legs]
    simp only [List.length_cons]
    omega
  · have hp := book.pnl
    simp only [sumPosPnl, List.map_cons, List.sum_cons] at hp ⊢
    have hlo := eff.pnlLo
    omega
  · have hi := eff.ins
    have hti := eff.tins
    have hpo := eff.pool
    have hre := eff.res
    have b1 := book.headroom.ins
    have b2 := book.headroom.tins
    have b3 := book.headroom.pool
    have b4 := book.headroom.res
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro e₂ he₂
    have hmem : e₂.j.key ∈ es.map (·.j.key) := List.mem_map_of_mem he₂
    have hneD : e₂.j.key ≠ w.dexKey := fun h =>
      hnd1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ hmem)))
    have hneM : e₂.j.key ≠ mk := fun h => hnd2.1 (List.mem_cons_of_mem _ (h ▸ hmem))
    exact entryOk_step eff hneD hneM (hpw.1 e₂ he₂) (book.entries e₂ (List.mem_cons_of_mem _ he₂))

/-- Synthesizes a valid `FullPlan` for ANY `ReachableWindDownBook` from `GenesisInv`. -/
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
    have book₁ := book_step pre step book
    exact ih gi₁ inv.1 book₁ fun c₂ d₂ m₂ tr' => hQ c₂ d₂ m₂ (.cons step tr')

/-- From ANY genesis-reachable `STATUS_WINDDOWN` state with a `ReachableWindDownBook`, derives
    `OiLeRawMkt`, `RawOi`, and synthesizes an executable `FullPlan` (covering all 4 classes
    including zero-OI dead post-ADL legs). -/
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

/-- End-to-end composed exit from genesis: ANY reachable `STATUS_WINDDOWN` state with a
    `ReachableWindDownBook` drains all four leg classes (including zero-OI dead post-ADL legs)
    to `oiLong = oiShort = 0`, resolves via `ResolveMarket`, pays all claimants via `ClaimResolved`,
    and extends `VaultScopedTrace` from genesis through final claim settlement. -/
theorem reachable_winddown_composed_exit_from_genesis (w : TypedWorld) {c0 c1 cN : AccountDb}
    {signers : List Pubkey} {mintKey payer mk : Pubkey} {m : ChainAcct}
    (es : List OpenEntry) (templates : List Jb)
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (initStep : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    (hcdb : ChainDataBounded cN) (hm : MarketAt w.progId w.dexKey cN mk m)
    (hwd : (mktOf m).status = STATUS_WINDDOWN)
    (hBook : ∀ d, cN.accts w.dexKey = some d → ReachableWindDownBook w mk cN d m es)
    (hClaim : ∀ d c₂ d₂ m₂, cN.accts w.dexKey = some d →
      FullDrainTrace (worldPr w) w.dexKey mk (es.map OpenEntry.toStep) cN d m c₂ d₂ m₂ →
      WdEnv w.progId w.dexKey mk c₂ d₂ m₂ → GenesisInv w c₂ →
      (mktOf m₂).rawBasisLong = 0 → (mktOf m₂).rawBasisShort = 0 → (mktOf m₂).activeLegs = 0 →
      ClaimReady (worldPr w) w.dexKey mk templates c₂ d₂ m₂) :
    ∃ d ds c₂ d₂ m₂ c₃ c₄ d₄ m₄,
      cN.accts w.dexKey = some d ∧
      OiLeRawMkt (mktOf m) ∧ RawOi (mktOf m) ∧
      FullDrainTrace (worldPr w) w.dexKey mk ds cN d m c₂ d₂ m₂ ∧
      (mktOf m₂).oiLong = 0 ∧ (mktOf m₂).oiShort = 0 ∧
      StpOp (worldPr w) IxOp.resolveMarket c₂ c₃ ∧
      StepsNOp (worldPr w) IxOp.claimResolved (templates.map (rebuild c₂)).length c₃ c₄ ∧
      (∀ j ∈ templates.map (rebuild c₂), ∃ f, c₄.accts j.key = some f ∧
        PortfolioHeader.readBytes f.data =
          { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (resolvedM (mktOf m₂))) }) ∧
      Env w.progId w.dexKey mk (mktOf m₄) c₄ d₄ m₄ ∧
      Done (resolvedM (mktOf m₂)) (dexOf d₂)
        ((templates.map (rebuild c₂)).map (Jb.pay (resolvedM (mktOf m₂)))).sum (mktOf m₄) (dexOf d₄) ∧
      ∃ tr' : w.AgaveTrace c1 c₄, VaultScopedTrace w tr' := by
  obtain ⟨d, hd, en, hOi, hRaw, ds, _, plan⟩ :=
    reachable_winddown_plan_exists w es genesis initStep scope hcdb hm hwd hBook hClaim
  obtain ⟨c₂, d₂, m₂, c₃, c₄, d₄, m₄, dtr, ol, os, res, clms, paid, en₄, done⟩ :=
    full_winddown_drain_resolve_claim (worldPr w) ds templates en hOi plan
  obtain ⟨tr₁, sc₁⟩ := fullDrainTrace_extend_vaultScopedTrace w scope dtr
  have h14 : IxOp.resolveMarket ≠ 7 ∧ IxOp.resolveMarket ≠ 9 ∧ IxOp.resolveMarket ≠ 12 ∧
      IxOp.resolveMarket ≠ 21 ∧ IxOp.resolveMarket ≠ 25 := by decide
  have h15 : IxOp.claimResolved ≠ 7 ∧ IxOp.claimResolved ≠ 9 ∧ IxOp.claimResolved ≠ 12 ∧
      IxOp.claimResolved ≠ 21 ∧ IxOp.claimResolved ≠ 25 := by decide
  obtain ⟨tr₂, sc₂⟩ := stpOp_extend_vaultScopedTrace w h14 sc₁ res
  obtain ⟨tr₃, sc₃⟩ := stepsNOp_extend_vaultScopedTrace w h15 sc₂ clms
  exact ⟨d, ds, c₂, d₂, m₂, c₃, c₄, d₄, m₄, hd, hOi, hRaw, dtr, ol, os, res, clms, paid, en₄, done, tr₃, sc₃⟩

#print axioms synthesize_fullPlan
#print axioms reachable_winddown_plan_exists
#print axioms reachable_winddown_composed_exit_from_genesis

end Percolator.Verify.TypedWindDownReachablePlan

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownReachablePlan."
