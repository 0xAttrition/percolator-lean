/- Constructive selected-target liquidation with positive capital and two deficient markets. -/
import Percolator.Verify.TypedLiqPositiveFixture
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqPositiveWitness

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqMultiLegExists Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMultiLegCover Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedLiqMultiLegComplete Percolator.Verify.TypedLiqSelected
open Percolator.Verify.TypedLiqPositiveFixture

private instance (a n : Ptr) : Decidable (SpanValid a n) := by
  unfold SpanValid
  infer_instance

private instance (a n b k : Ptr) : Decidable (spansDisjoint a n b k) := by
  unfold spansDisjoint
  infer_instance

private instance (L : Leg) (M : Market) (H : PortfolioHeader) : Decidable (SyncFits L M H) := by
  unfold SyncFits
  infer_instance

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

/-- The actual clock output, including its allocated stack frame. -/
private def clk : SvmState :=
  match Core.Kernels.getClockSlot positiveCapTwo with
  | .ok _ t => t
  | .err _ t => t

private abbrev D : Dex := Dex.read positiveCapTwo d
private abbrev H : PortfolioHeader := PortfolioHeader.read positiveCapTwo p0
private abbrev L : Leg := Leg.read positiveCapTwo lp

private theorem clockMem : MemStackOr positiveCapTwo clk (fun _ => False) :=
  (Percolator.Verify.TypedTradeWire3.getClockSlot_stepB
    (show StackRoom positiveCapTwo 41 from ⟨by decide +kernel, by decide +kernel⟩)
    (show Core.Kernels.getClockSlot positiveCapTwo = .ok 100 clk from rfl)).2.2.1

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
    (run : AccountView.nextCursor c positiveCapTwo = .ok next positiveCapTwo)
    (rest : Input.skipAccounts next (n - 1) positiveCapTwo = .ok result positiveCapTwo) :
    Input.skipAccounts c n positiveCapTwo = .ok result positiveCapTwo := by
  rw [Input.skipAccounts]
  simp only [hn, ↓reduceDIte]
  exact chain run rest

private theorem skipOne : Input.skipAccounts a7 1 positiveCapTwo =
    .ok (ACC_MEM_LO + 84736) positiveCapTwo := by
  refine skipStep (by decide) (by rfl) ?_
  rw [Input.skipAccounts]
  rfl

private theorem skipEight : Input.skipAccounts a0 8 positiveCapTwo =
    .ok (ACC_MEM_LO + 84736) positiveCapTwo := by
  refine skipStep (by decide) (by rfl) ?_
  refine skipStep (by decide) (by rfl) ?_
  refine skipStep (by decide) (by rfl) ?_
  refine skipStep (by decide) (by rfl) ?_
  refine skipStep (by decide) (by rfl) ?_
  refine skipStep (by decide) (by rfl) ?_
  refine skipStep (by decide) (by rfl) ?_
  exact skipOne

private theorem parseSeven : Input.parse7 ACC_MEM_LO positiveCapTwo =
    .ok (a0, a1, a2, a3, a4, a5, a6, ix, pid) positiveCapTwo := by
  unfold Input.parse7
  refine chain (show Input.numAccounts ACC_MEM_LO positiveCapTwo = .ok 8 positiveCapTwo from rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  refine chain (by rfl) ?_
  exact chain skipOne (by rfl)

/-- Every execution premise is constructed at the concrete fixture, without evaluating dispatch. -/
def positiveCapTwo_mode0 : TypedLiqMultiLegComplete.MultiLegMode0Conditions ACC_MEM_LO positiveCapTwo where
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
  M := M0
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
  equityBreach := by decide +kernel
  eligible := by decide +kernel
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
    exact chain (show Input.numAccounts ACC_MEM_LO positiveCapTwo = .ok 8 positiveCapTwo from rfl)
      (chain skipEight (by rfl))
  ixLen := by decide
  opcode := by decide +kernel

/-- Resources are supplied only for leg zero. The zero-shortfall branch is impossible. -/
theorem positiveCapTwo_resources : CompleteResourcesSelected ACC_MEM_LO positiveCapTwo positiveCapTwo p0 0 M0
    (PortfolioHeader.read positiveCapTwo p0) (Leg.read positiveCapTwo (legPtrAt p0 0)) where
  mode0 := by
    intro _
    refine ⟨positiveCapTwo_mode0, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · decide +kernel
    · rfl
    · rfl
  mode1 := by
    intro zero
    have short := positiveCapTwo_balances.2.2.2.2.2.2
    omega
  targetMtm := by
    intro zero
    have short := positiveCapTwo_balances.2.2.2.2.2.2
    omega

/-- Real compiled dispatch makes strict progress with capital one and two deficient legs. -/
theorem positiveCapTwo_progress : Progress ACC_MEM_LO positiveCapTwo positiveCapTwo p0 0 M0 :=
  liquidate_selected positiveCapTwo_coherent (by decide)
    positiveCapTwo_two_underfunded.2.2.2.2.2.1 positiveCapTwo_resources

end Percolator.Verify.TypedLiqPositiveWitness

#print axioms Percolator.Verify.TypedLiqPositiveWitness.positiveCapTwo_mode0
#print axioms Percolator.Verify.TypedLiqPositiveWitness.positiveCapTwo_resources
#print axioms Percolator.Verify.TypedLiqPositiveWitness.positiveCapTwo_progress
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqPositiveWitness."
