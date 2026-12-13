/-
  Constructive live-breach witness for Issue #143:
  a coherent portfolio whose target leg 0 has stored equity (50) ≥ stored cachedMm (40)
  — so `¬ Underfunded` holds on the target leg — yet whose live shortfall at the current
  mark is 950 > 0, and real compiled `Core.dispatch` achieves strict liquidation progress
  via `liquidate_selected_live`.
-/
import Percolator.Verify.TypedLiqLiveSelected
import Percolator.Verify.TypedLiqPositiveFixture
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqLiveWitness

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqMultiLegExists Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMultiLegCover Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedLiqMultiLegComplete Percolator.Verify.TypedLiqSelected
open Percolator.Verify.TypedLiqPositiveFixture Percolator.Verify.TypedLiqLiveSelected

private instance (a n : Ptr) : Decidable (SpanValid a n) := by
  unfold SpanValid
  infer_instance

private instance (a n b k : Ptr) : Decidable (spansDisjoint a n b k) := by
  unfold spansDisjoint
  infer_instance

private instance (L : Leg) (M : Market) (H : PortfolioHeader) : Decidable (SyncFits L M H) := by
  unfold SyncFits
  infer_instance

/-- Lower stored `cachedMm` on target leg 0 (100 -> 40) and coherent `totalMm` (200 -> 140)
so target leg 0 has stored equity 50 ≥ cachedMm 40 (`¬ Underfunded`) while live shortfall
at the current mark remains 950 > 0. -/
def storedHealthyLive : SvmState :=
  (positiveCapTwo.writeU64 (p0 + PflOff.totalMm) 140).writeU64
    (legPtrAt p0 0 + LegOff.cachedMm) 40

abbrev M0' : Market := Market.read storedHealthyLive CoverageWitness.m0

private abbrev a0 : AccountView := ACC_MEM_LO + 8
private abbrev a1 : AccountView := ACC_MEM_LO + 10480
private abbrev a2 : AccountView := ACC_MEM_LO + 21280
private abbrev a3 : AccountView := ACC_MEM_LO + 32592
private abbrev a4 : AccountView := ACC_MEM_LO + 42928
private abbrev a5 : AccountView := ACC_MEM_LO + 53264
private abbrev a6 : AccountView := ACC_MEM_LO + 63600
private abbrev a7 : AccountView := ACC_MEM_LO + 73936
private abbrev pid : Ptr := ACC_MEM_LO + 84754
private abbrev ix : LeanSVM.ByteSlice := ⟨ACC_MEM_LO + 84744, 10⟩
private abbrev d : Ptr := AccountView.dataPtr a0
private abbrev m : Ptr := AccountView.dataPtr a1
private abbrev lp : Ptr := legPtrAt p0 0
private abbrev W := Op17Wall d m p0 lp

private def clk : SvmState :=
  match Core.Kernels.getClockSlot storedHealthyLive with
  | .ok _ t => t
  | .err _ t => t

private abbrev D : Dex := Dex.read storedHealthyLive d
private abbrev H : PortfolioHeader := PortfolioHeader.read storedHealthyLive p0
private abbrev L : Leg := Leg.read storedHealthyLive lp

private theorem clockMem : MemStackOr storedHealthyLive clk (fun _ => False) :=
  (Percolator.Verify.TypedTradeWire3.getClockSlot_stepB
    (show StackRoom storedHealthyLive 41 from ⟨by decide +kernel, by decide +kernel⟩)
    (show Core.Kernels.getClockSlot storedHealthyLive = .ok 100 clk from rfl)).2.2.1

private theorem outside {a n : Ptr}
    (disj : spansDisjoint d Dex.size a n ∧ spansDisjoint m Market.size a n ∧
      spansDisjoint p0 PortfolioHeader.size a n ∧ spansDisjoint lp Leg.size a n)
    {x : Ptr} (hx : inSpan a n x) : ¬ W x := by
  intro wall
  rcases wall with hd | hm | hp | hl
  · exact not_inSpan_of_spansDisjoint disj.1 hx hd
  · exact not_inSpan_of_spansDisjoint disj.2.1 hx hm
  · exact not_inSpan_of_spansDisjoint disj.2.2.1 hx hp
  · exact not_inSpan_of_spansDisjoint disj.2.2.2 hx hl

private def sibling : SiblingMarketAt d m p0 a1 pid 100 a7 1 0 1 clk := by
  refine ⟨a7, by decide, Or.inr ?_, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_, by decide, ?_, ?_, ?_⟩
    · decide +kernel
    · unfold findMktInTrailLoop
      rfl
    · refine ⟨by decide, by decide, fun _ hx => outside (by decide) hx, ?_⟩
      exact ⟨ACC_MEM_LO + 84736, by rfl, trivial⟩
    · intro x hx
      rcases hx with hd | hk | ho | hl
      · exact outside (by decide) hd
      · exact outside (by decide) hk
      · exact outside (by decide) ho
      · exact outside (by decide) hl
  · decide +kernel
  · refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals decide +kernel
  · decide +kernel

private theorem chain {α β : Type} {f : SolanaM α} {g : α → SolanaM β}
    {s t u : SvmState} {a : α} {b : β} (run : f s = .ok a t) (next : g a t = .ok b u) :
    (f >>= g) s = .ok b u :=
  (bind_ok_iff ..).mpr ⟨a, t, run, next⟩

private theorem skipStep {c n next result : Ptr} (hn : n ≠ 0)
    (run : AccountView.nextCursor c storedHealthyLive = .ok next storedHealthyLive)
    (rest : Input.skipAccounts next (n - 1) storedHealthyLive = .ok result storedHealthyLive) :
    Input.skipAccounts c n storedHealthyLive = .ok result storedHealthyLive := by
  rw [Input.skipAccounts]
  simp only [hn, ↓reduceDIte]
  exact chain run rest

private theorem skipOne : Input.skipAccounts a7 1 storedHealthyLive =
    .ok (ACC_MEM_LO + 84736) storedHealthyLive := by
  refine skipStep (by decide) (by rfl) ?_
  rw [Input.skipAccounts]
  rfl

private theorem skipEight : Input.skipAccounts a0 8 storedHealthyLive =
    .ok (ACC_MEM_LO + 84736) storedHealthyLive := by
  refine skipStep (by decide) (by rfl) ?_
  refine skipStep (by decide) (by rfl) ?_
  refine skipStep (by decide) (by rfl) ?_
  refine skipStep (by decide) (by rfl) ?_
  refine skipStep (by decide) (by rfl) ?_
  refine skipStep (by decide) (by rfl) ?_
  refine skipStep (by decide) (by rfl) ?_
  exact skipOne

private theorem parseSeven : Input.parse7 ACC_MEM_LO storedHealthyLive =
    .ok (a0, a1, a2, a3, a4, a5, a6, ix, pid) storedHealthyLive := by
  unfold Input.parse7
  refine chain (show Input.numAccounts ACC_MEM_LO storedHealthyLive = .ok 8 storedHealthyLive from rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  exact chain skipOne (by rfl)

/-- Stored leg equity (50) ≥ cachedMm (40), so `¬ Underfunded`, while live shortfall is 950 > 0. -/
theorem storedHealthyLive_not_underfunded :
    ¬ Underfunded storedHealthyLive p0 0 ∧
    (Leg.read storedHealthyLive (legPtrAt p0 0)).cachedMm.toNat ≤
      (PortfolioHeader.read storedHealthyLive p0).capital.toNat +
      (Leg.read storedHealthyLive (legPtrAt p0 0)).lockedMm.toNat +
      (Leg.read storedHealthyLive (legPtrAt p0 0)).posPnl.toNat ∧
    legShortfallNat (PortfolioHeader.read storedHealthyLive p0)
      (Leg.read storedHealthyLive (legPtrAt p0 0)) M0' = 950 := by
  unfold Underfunded
  decide +kernel

theorem storedHealthyLive_target : LiveTarget storedHealthyLive p0 0 M0' where
  coherent := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold PflMmExactRead
      decide +kernel
    · decide +kernel
    · decide +kernel
    · intro j hj
      rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel
  idx := by decide
  openLeg := by decide +kernel
  cachedPositive := by decide +kernel
  breach := Or.inl (by decide +kernel)

def storedHealthyLive_mode0 :
    TypedLiqMultiLegComplete.MultiLegMode0Conditions ACC_MEM_LO storedHealthyLive where
  dex := a0
  mkt := a1
  victim := a2
  liqTok := a3
  mint := a4
  vault := a5
  tokProg := a6
  ix := ix
  pid := pid
  sIn := clk
  nAcc := 8
  trailStart := a7
  D := D
  M := M0'
  H := H
  L := L
  i := 0
  slot := 100
  unpack := by
    unfold Core.TradeAndLiqOps.LiquidateBaseAccs.unpack unpack7 Input.parseStrict7
    exact chain (chain parseSeven (by rfl)) (by rfl)
  num := by rfl
  mode := by rfl
  qty := by rfl
  checks := by rfl
  marketDex := by rfl
  victimDex := by rfl
  vaultMint := by rfl
  distinct := by rfl
  statusRead := by rfl
  clock := by rfl
  oracle := by rfl
  scan := by
    unfold findLegLoop
    rfl
  marketKey := by rfl
  frame := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  idx := by decide
  reads := ⟨Dex.read_eq_of_memStackOr (by decide) clockMem (by simp),
    Market.read_eq_of_memStackOr (by decide) clockMem (by simp),
    PortfolioHeader.read_eq_of_memStackOr (by decide) clockMem (by simp),
    Leg.read_eq_of_memStackOr (by decide) clockMem (by simp), MemStackOr.refl _ _⟩
  room := ⟨by decide +kernel, by decide +kernel⟩
  trailRun := by
    intro u hu
    change AccountView.nextCursor a6 u = .ok a7 u
    exact nextCursor_congr hu (by decide) (by decide)
      (fun _ hx => outside (by decide) hx) (by rfl)
  pubkeys := by
    intro u hu
    have owner := hu.readPubkey_disjoint (p := AccountView.ownerPtr a1) (by decide)
      (fun _ hx => outside (by decide) hx)
    have prog := hu.readPubkey_disjoint (p := pid) (by decide)
      (fun _ hx => outside (by decide) hx)
    have len := hu.readU64_disjoint (p := a1 + ABI.accDataLenOffset) (by decide)
      (fun _ hx => outside (by decide) hx)
    have key := hu.readPubkey_disjoint (p := AccountView.keyPtr a1) (by decide)
      (fun _ hx => outside (by decide) hx)
    rw [owner, prog, len, key]
    decide +kernel
  nonzero := by decide
  mktHdr := by
    intro x hx
    rcases hx with hk | ho | hl | hp
    · exact outside (by decide) hk
    · exact outside (by decide) ho
    · exact outside (by decide) hl
    · exact outside (by decide) hp
  mktHdrValid := ⟨by decide, by decide, by decide, by decide⟩
  activeMarket := by decide +kernel
  magic := by decide +kernel
  fresh := by decide +kernel
  activeLeg := by decide +kernel
  openLeg := by decide +kernel
  risk := by decide +kernel
  liveOi := by decide +kernel
  coherent := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold PflMmExactRead
      decide +kernel
    · decide +kernel
    · decide +kernel
    · intro j hj
      rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel
  cachedPositive := by decide +kernel
  shortfall := by decide +kernel
  fits := by decide +kernel
  totPnl := by decide +kernel
  capDex := by decide +kernel
  bufDex := by decide +kernel
  insMktFit := by decide +kernel
  insDexFit := by decide +kernel
  realMktFit := by decide +kernel
  resDexFit := by decide +kernel
  feeLe := by decide +kernel
  rawFits := by decide +kernel
  balOi := by decide +kernel
  oiLongLe := by decide +kernel
  oiShortLe := by decide +kernel
  count := by decide +kernel
  mm := by decide +kernel
  im := by decide +kernel
  siblings := by
    intro j hj ne
    dsimp only
    intro ha hs
    by_cases eq : j = 1
    · subst j
      exact sibling
    · have inactive : (Leg.read clk (legPtrAt p0 j)).active = 0 := by
        rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (ne rfl)
        · exact False.elim (eq rfl)
        all_goals decide +kernel
      exact False.elim (ha inactive)
  parse := by
    unfold Input.parseIxOnly
    exact chain (show Input.numAccounts ACC_MEM_LO storedHealthyLive = .ok 8 storedHealthyLive from rfl)
      (chain skipEight (by rfl))
  ixLen := by decide
  opcode := by decide +kernel

theorem storedHealthyLive_resources :
    LiveSelectedResources ACC_MEM_LO storedHealthyLive storedHealthyLive p0 0 M0'
      (PortfolioHeader.read storedHealthyLive p0)
      (Leg.read storedHealthyLive (legPtrAt p0 0)) where
  mode0 := by
    intro _
    refine ⟨storedHealthyLive_mode0, ?_, rfl, rfl, rfl, rfl, rfl⟩
    decide +kernel
  mode1 := by
    intro zero
    have short := storedHealthyLive_not_underfunded.2.2
    omega

/-- Nonvacuous Issue #143 witness: target leg 0 is stored-healthy (`¬ Underfunded`, stored
equity 50 ≥ cachedMm 40), yet live shortfall is 950 > 0 and real compiled `Core.dispatch`
achieves strict liquidation progress. -/
theorem live_stored_healthy_witness :
    ¬ Underfunded storedHealthyLive p0 0 ∧
    (Leg.read storedHealthyLive (legPtrAt p0 0)).cachedMm.toNat ≤
      (PortfolioHeader.read storedHealthyLive p0).capital.toNat +
      (Leg.read storedHealthyLive (legPtrAt p0 0)).lockedMm.toNat +
      (Leg.read storedHealthyLive (legPtrAt p0 0)).posPnl.toNat ∧
    Progress ACC_MEM_LO storedHealthyLive storedHealthyLive p0 0 M0' :=
  ⟨storedHealthyLive_not_underfunded.1,
    storedHealthyLive_not_underfunded.2.1,
    liquidate_selected_live storedHealthyLive_target storedHealthyLive_resources⟩

end Percolator.Verify.TypedLiqLiveWitness

#print axioms Percolator.Verify.TypedLiqLiveWitness.storedHealthyLive_not_underfunded
#print axioms Percolator.Verify.TypedLiqLiveWitness.storedHealthyLive_mode0
#print axioms Percolator.Verify.TypedLiqLiveWitness.live_stored_healthy_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqLiveWitness."
