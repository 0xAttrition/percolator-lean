/-
  Percolator.Verify.TypedTradeWire3
  Discharges the remaining 2 of 6 `TradeOpsPres` obligations of
  `Percolator.Verify.TypedChainComposition.TradeOpsPres`, plus H2b per-opening-leg
  intermediate IM enforcement on the compiled `handleTradeWithMatcher`:
    1. `handleTrade_pres : HandlerPres w .trade` (Op 11)
    2. `handleTradeWithMatcher_pres : HandlerPres w .tradeWithMatcher` (Op 23)
    3. `handleTradeWithMatcher_h2b_im_enforced` (mode 0 & mode 4 intermediate IM)
-/
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.HandlerAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.WireAuto
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedTradeAndLiqSpecs
namespace Percolator.Verify.TypedTradeWire3
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.HandlerAuto
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq toNat_mul_eq checkedAdd64_lift)
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core)
def MemBelowBoundOr (bound : Nat) (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  ∀ x : UInt64, ¬ (x.toNat < bound ∨ W x) → s'.mem x = s.mem x
abbrev MemBelowSpOr (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  MemBelowBoundOr s.stackSp.toNat s s' W
theorem MemBelowBoundOr.refl (bound : Nat) (s : SvmState) (W : Ptr → Prop) :
    MemBelowBoundOr bound s s W := fun _ _ => rfl
theorem MemBelowBoundOr.weaken {b1 b2 : Nat} {s s' : SvmState} {W1 W2 : Ptr → Prop}
    (hb : b1 ≤ b2) (hw : ∀ x, W1 x → W2 x) (h : MemBelowBoundOr b1 s s' W1) :
    MemBelowBoundOr b2 s s' W2 :=
  fun x hx => h x fun h12 => hx (h12.imp (fun h1 => Nat.lt_of_lt_of_le h1 hb) (hw x))
theorem MemBelowBoundOr.trans_same {bound : Nat} {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h12 : MemBelowBoundOr bound s1 s2 W) (h23 : MemBelowBoundOr bound s2 s3 W) :
    MemBelowBoundOr bound s1 s3 W := fun x hx => (h23 x hx).trans (h12 x hx)
theorem MemBelowSpOr.trans {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h12 : MemBelowSpOr s1 s2 W) (hSp : s2.stackSp.toNat ≤ s1.stackSp.toNat)
    (h23 : MemBelowSpOr s2 s3 W) : MemBelowSpOr s1 s3 W :=
  MemBelowBoundOr.trans_same h12 (h23.weaken hSp (fun _ h => h))
theorem MemBelowBoundOr.to_memStackOr {bound : Nat} {s s' : SvmState} {W : Ptr → Prop}
    (hHi : bound ≤ STACK_MEM_HI.toNat) (h : MemBelowBoundOr bound s s' W) :
    MemStackOr s s' W := fun x hx => h x (by
      rintro (hl | hw)
      · exact hx (Or.inl (by omega))
      · exact hx (Or.inr hw))
theorem MemBelowSpOr.of_acc {s s' : SvmState} {W : Ptr → Prop}
    (h : memEqOutside s'.mem s.mem W) : MemBelowSpOr s s' W :=
  fun x hx => h x (fun hw => hx (Or.inr hw))
theorem MemBelowSpOr.read_eq_of_disj {s s' : SvmState} {base sz : Ptr} {W : Ptr → Prop}
    (_hv : SpanValid base sz) (hLo : STACK_MEM_HI.toNat ≤ base.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDisj : ∀ x, inSpan base sz x → ¬ W x) (h : MemBelowSpOr s s' W) :
    AccMemUnchanged s s' base sz := by
  intro x hx
  refine (h x ?_).symm
  rintro (hStk | hW)
  · unfold inSpan at hx
    omega
  · exact hDisj x hx hW
private theorem MemBelowBoundOr.mono_bound {b1 b2 : Nat} {s s' : SvmState} {W : Ptr → Prop}
    (hb : b1 ≤ b2) (h : MemBelowBoundOr b1 s s' W) : MemBelowBoundOr b2 s s' W :=
  MemBelowBoundOr.weaken hb (fun _ hw => hw) h
private theorem MemBelowSpOr.trans_same {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h12 : MemBelowSpOr s1 s2 W) (h23 : MemBelowSpOr s2 s3 W)
    (hsp : s2.stackSp.toNat ≤ s1.stackSp.toNat) : MemBelowSpOr s1 s3 W :=
  MemBelowBoundOr.trans_same h12 (h23.weaken hsp (fun _ h => h))
/-! ### 1. Store framing wrappers over `LeanSVM.Verify.HandlerAuto` (`MemBelowSpOr`) -/
/-- `MemBelowBoundOr` at any bound `≤ STACK_MEM_HI` is a `MemStackOr` (SDK `MemBelowSpOr` form). -/
private theorem memBelowBound_toMemStackOr {bound : Nat} {s s' : SvmState} {W : Ptr → Prop}
    (hHi : bound ≤ STACK_MEM_HI.toNat) (h : MemBelowBoundOr bound s s' W) : MemStackOr s s' W :=
  fun x hx => h x (by
    rintro (hl | hw)
    · exact hx (Or.inl (by omega))
    · exact hx (Or.inr hw))
theorem storeU8_belowSp {base sz off : UInt64} {v : UInt8} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 1 ≤ sz.toNat)
    (h : LeanSVM.storeU8 base off v s = .ok () s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  LeanSVM.Verify.HandlerAuto.storeU8_belowSp
    (fun _ hx => Or.inr (hv.inSpan_sub hFit hx)) h
theorem storeU64_belowSp {base sz off v : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat)
    (h : LeanSVM.storeU64 base off v s = .ok () s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hNW : (base + off).toNat + 8 ≤ 2 ^ 64 := by
    have h1 := (hv.field_noWrap hFit).1
    have h2 := hv.2
    omega
  exact LeanSVM.Verify.HandlerAuto.storeU64_belowSp hNW
    (fun _ hx => Or.inr (hv.inSpan_sub hFit hx)) h
theorem addU64AtErr_belowSp {base sz off d err r : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat)
    (h : addU64AtErr base off d err s = .ok r s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hNW : (base + off).toNat + 8 ≤ 2 ^ 64 := by
    have h1 := (hv.field_noWrap hFit).1
    have h2 := hv.2
    omega
  exact LeanSVM.Verify.HandlerAuto.addU64AtErr_belowSp hNW
    (fun _ hx => Or.inr (hv.inSpan_sub hFit hx)) h
theorem subU64At_belowSp {base sz off d err r : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat)
    (h : subU64At base off d err s = .ok r s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hNW : (base + off).toNat + 8 ≤ 2 ^ 64 := by
    have h1 := (hv.field_noWrap hFit).1
    have h2 := hv.2
    omega
  exact LeanSVM.Verify.HandlerAuto.subU64AtErr_belowSp hNW
    (fun _ hx => Or.inr (hv.inSpan_sub hFit hx)) h
theorem pubkeyCopy_belowSp {base sz off src : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 32 ≤ sz.toNat)
    (h : LeanSVM.pubkeyCopy (base + off) src s = .ok () s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hNW : (base + off).toNat + 32 ≤ 2 ^ 64 := by
    have h1 := (hv.field_noWrap hFit).1
    have h2 := hv.2
    omega
  exact LeanSVM.Verify.HandlerAuto.pubkeyCopy_belowSp hNW
    (fun _ hx => Or.inr (hv.inSpan_sub hFit hx)) h
/-- Stack-only step with caller-stack preservation (`MemBelowSpOr`). -/
def StepOKB (s s' : SvmState) (k : Nat) : Prop :=
  StackStep s s' k ∧ MemBelowSpOr s s' (fun _ => False) ∧ s'.slot = s.slot
theorem StepOKB.refl (s : SvmState) (k : Nat) : StepOKB s s k :=
  ⟨StackStep.refl s k, MemBelowBoundOr.refl _ s _, rfl⟩
theorem StepOKB.trans {s1 s2 s3 : SvmState} {k1 k2 : Nat}
    (h1 : StepOKB s1 s2 k1) (h2 : StepOKB s2 s3 k2) : StepOKB s1 s3 (k1 + k2) :=
  ⟨h1.1.trans h2.1, h1.2.1.trans_same h2.2.1 h1.1.2, h2.2.2.trans h1.2.2⟩
theorem StepOKB.mono {s s' : SvmState} {k1 k2 : Nat} (h : StepOKB s s' k1) (hle : k1 ≤ k2) :
    StepOKB s s' k2 :=
  ⟨⟨by have := h.1.1; omega, h.1.2⟩, h.2⟩
theorem StepOKB.weaken {s s' : SvmState} {k : Nat} {W : Ptr → Prop} (h : StepOKB s s' k) :
    MemBelowSpOr s s' W := h.2.1.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)
/-! ### Record-level preservation predicates matching `TypedChainGlobalInvAt` & `AuthFrozen` -/
def DexPres (D D' : Dex) : Prop :=
  D'.magic = D.magic ∧
  D'.quoteMint = D.quoteMint ∧
  D'.vaultPda = D.vaultPda ∧
  D'.vaultBalance = D.vaultBalance ∧
  (DexBucketsConserved D → DexBucketsConserved D')
theorem DexPres.refl (D : Dex) : DexPres D D := ⟨rfl, rfl, rfl, rfl, id⟩
theorem DexPres.trans {D1 D2 D3 : Dex} (h12 : DexPres D1 D2) (h23 : DexPres D2 D3) : DexPres D1 D3 :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
   h23.2.2.2.1.trans h12.2.2.2.1, fun h => h23.2.2.2.2 (h12.2.2.2.2 h)⟩
def MktPres (M M' : Market) : Prop :=
  M'.magic = M.magic ∧
  M'.dex = M.dex ∧
  M'.status = M.status ∧
  M'.maxFrontBps = M.maxFrontBps ∧
  M'.resolvedNum = M.resolvedNum ∧
  M'.resolvedDen = M.resolvedDen ∧
  mktFrozenFields M' = mktFrozenFields M ∧
  (MktGlobalInv M → MktGlobalInv M')
theorem MktPres.refl (M : Market) : MktPres M M := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
private theorem MktPres.setTotalPosPnl (M : Market) (pnl : UInt64) :
    MktPres M { M with totalPosPnl := pnl } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
theorem MktPres.trans {M1 M2 M3 : Market} (h12 : MktPres M1 M2) (h23 : MktPres M2 M3) : MktPres M1 M3 :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
   h23.2.2.2.1.trans h12.2.2.2.1, h23.2.2.2.2.1.trans h12.2.2.2.2.1,
   h23.2.2.2.2.2.1.trans h12.2.2.2.2.2.1, h23.2.2.2.2.2.2.1.trans h12.2.2.2.2.2.2.1,
   fun h => h23.2.2.2.2.2.2.2 (h12.2.2.2.2.2.2.2 h)⟩
/-- Sum of `lockedMm` over active leg slots (`active ≠ 0`), matching `TypedChainComposition.legSum`. -/
def activeLockedSum (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j =>
    let L := Leg.read s (legPtrAt p (UInt64.ofNat j))
    if L.active = 0 then 0 else L.lockedMm.toNat).sum
def PflExact (s : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s p).totalLockedMm.toNat = activeLockedSum s p
def PflPres (s s' : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s' p).magic = (PortfolioHeader.read s p).magic ∧
  (PortfolioHeader.read s' p).dex = (PortfolioHeader.read s p).dex ∧
  (PflExact s p → PflExact s' p)
theorem PflPres.refl (s : SvmState) (p : Ptr) : PflPres s s p := ⟨rfl, rfl, id⟩
theorem PflPres.trans {s1 s2 s3 : SvmState} {p : Ptr} (h12 : PflPres s1 s2 p) (h23 : PflPres s2 s3 p) :
    PflPres s1 s3 p :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, fun h => h23.2.2 (h12.2.2 h)⟩
/-- Intermediate per-portfolio initial margin & freshness check (H2b). -/
def PortImOk (s : SvmState) (p slot : Ptr) : Prop :=
  let H := PortfolioHeader.read s p
  H.totalIm.toNat ≤ H.capital.toNat + H.totalLockedMm.toNat ∧
  ∀ j : UInt64, j.toNat < 8 →
    let L := Leg.read s (legPtrAt p j)
    L.active ≠ 0 → L.side ≠ SIDE_FLAT →
      L.lastRefreshSlot = slot ∧ L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm
theorem activeLockedSum_ge (s : SvmState) (p : Ptr) {i : UInt64} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0) :
    (Leg.read s (legPtrAt p i)).lockedMm.toNat ≤ activeLockedSum s p := by
  have hle := le_sum (fun j =>
    let L := Leg.read s (legPtrAt p (UInt64.ofNat j))
    if L.active = 0 then 0 else L.lockedMm.toNat) i.toNat hi
  simp only [UInt64.ofNat_toNat, hAct, ↓reduceIte] at hle
  exact hle
theorem activeLockedSum_upd {s s' : SvmState} {p : Ptr} {i : UInt64} (hi : i.toNat < 8)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    activeLockedSum s' p +
      (if (Leg.read s (legPtrAt p i)).active = 0 then 0 else (Leg.read s (legPtrAt p i)).lockedMm.toNat) =
    activeLockedSum s p +
      (if (Leg.read s' (legPtrAt p i)).active = 0 then 0 else (Leg.read s' (legPtrAt p i)).lockedMm.toNat) := by
  have h := sum_update
    (fun j => let L := Leg.read s (legPtrAt p (UInt64.ofNat j)); if L.active = 0 then 0 else L.lockedMm.toNat)
    (fun j => let L := Leg.read s' (legPtrAt p (UInt64.ofNat j)); if L.active = 0 then 0 else L.lockedMm.toNat)
    i.toNat 8 hi (fun j hj hne => by
      dsimp only
      rw [hOth (UInt64.ofNat j) (Verify.ofNat_lt8 hj) (ofNat_ne hj hne)])
  unfold activeLockedSum
  simpa only [UInt64.ofNat_toNat] using h
theorem activeLockedSum_eq_of_unchanged {s s' : SvmState} {p : Ptr}
    (hAll : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    activeLockedSum s' p = activeLockedSum s p := by
  unfold activeLockedSum
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj8 : j < 8 := List.mem_range.mp hj
  dsimp only
  rw [hAll (UInt64.ofNat j) (Verify.ofNat_lt8 hj8)]
theorem legPtrAt_inSpan_pfl {d m p : Ptr} (pf : PFrame d m p) {j x : UInt64} (hj : j.toNat < 8)
    (hx : inSpan (legPtrAt p j) Leg.size x) : inSpan p PflOff.size x := by
  have hPtr := legPtrAt_toNat pf hj
  unfold inSpan at hx ⊢; consts; omega
/-- Pairwise-disjoint `Dex`, `Market`, and two `Portfolio` accounts. -/
structure QuadFrame (d m pL pS : Ptr) : Prop where
  pfL : PFrame d m pL
  pfS : PFrame d m pS
  disjLS : spansDisjoint pL PflOff.size pS PflOff.size
theorem QuadFrame.swap {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) : QuadFrame d m pS pL :=
  ⟨qf.pfS, qf.pfL, spansDisjoint_symm qf.disjLS⟩
def DexMktWall (d m : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x
def MktPflWall (m p : Ptr) (x : Ptr) : Prop :=
  inSpan m Market.size x ∨ inSpan p PflOff.size x
def TriWall (d m p : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x
/-- Whole 4-account memory footprint for `tradeCore` / `tradeNettedCore`. -/
def QuadWall (d m pL pS : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pL PflOff.size x ∨ inSpan pS PflOff.size x
theorem QuadWall_symm {d m pL pS : Ptr} : ∀ {x}, QuadWall d m pL pS x → QuadWall d m pS pL x := by
  rintro x (h | h | h | h) <;> simp only [QuadWall, h, true_or, or_true]
theorem QuadWall.inSpan_to_quadL {d m pL pS : Ptr} {x}
    (h : TriWall d m pL x) :
    QuadWall d m pL pS x := by
  rcases h with h | h | h <;> simp only [QuadWall, h, true_or, or_true]
theorem QuadWall.inSpan_to_quadS {d m pL pS : Ptr} {x}
    (h : TriWall d m pS x) :
    QuadWall d m pL pS x :=
  QuadWall_symm (QuadWall.inSpan_to_quadL h)
private theorem pfl_reads_of_unchanged {p : Ptr} {s s' : SvmState}
    (hv : SpanValid p PflOff.size) (h : AccMemUnchanged s s' p PflOff.size) :
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  consts
  have hp := hv.2
  have ha : ArraySlotFrame p PortfolioHeader.size Leg.size MAX_LEGS :=
    ⟨hv.1, by simp only [c_max, c_hdr, c_leg]; omega⟩
  refine ⟨PortfolioHeader.read_eq_of_mem_agree (hv.mono (by decide)) ?_, fun j hj => ?_⟩
  · exact fun x hx => h x (by unfold inSpan at hx ⊢; omega)
  · rw [legPtrAt_eq]
    have hJ : j.toNat < MAX_LEGS.toNat := by omega
    have hPtr := ha.slotPtr_toNat hJ
    simp only [c_hdr, c_leg] at hPtr
    exact Leg.read_eq_of_mem_agree (ha.arraySlot_spanValid hJ)
      (fun x hx => h x (by unfold inSpan at hx ⊢; rw [hPtr] at hx; omega))
private theorem PflPres.of_reads {p : Ptr} {s s' : SvmState}
    (hHdr : PortfolioHeader.read s' p = PortfolioHeader.read s p)
    (hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    PflPres s s' p :=
  ⟨congrArg PortfolioHeader.magic hHdr, congrArg PortfolioHeader.dex hHdr, fun h => by
    simpa only [PflExact, hHdr, activeLockedSum_eq_of_unchanged hLegs] using h⟩
theorem pfl_unchanged_of_memBelowSpOr {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMem : MemBelowSpOr s s' (TriWall d m pL)) :
    PortfolioHeader.read s' pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    PflPres s s' pS ∧ (∀ slot, PortImOk s pS slot → PortImOk s' pS slot) := by
  have pf := qf.pfS
  have hUnch : AccMemUnchanged s s' pS PflOff.size := by
    refine hMem.read_eq_of_disj pf.vp pf.vp.1 hHi (fun x hx hW => ?_)
    rcases hW with h | h | h
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) h hx
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) h hx
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) h hx
  obtain ⟨hHdr, hLegs⟩ := pfl_reads_of_unchanged pf.vp hUnch
  refine ⟨hHdr, hLegs, PflPres.of_reads hHdr hLegs, ?_⟩
  · intro slot ⟨hIm, hAll⟩
    refine ⟨by rw [hHdr]; exact hIm, fun j hj hAct hSide => ?_⟩
    rw [hLegs j hj] at hAct hSide ⊢
    exact hAll j hj hAct hSide
theorem PortImOk_of_stackOnly {d m p : Ptr} (pf : PFrame d m p)
    {s s' : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMem : MemBelowSpOr s s' (fun _ => False)) {slot : Ptr}
    (h : PortImOk s p slot) : PortImOk s' p slot := by
  have hUnch : AccMemUnchanged s s' p PflOff.size :=
    hMem.read_eq_of_disj pf.vp pf.vp.1 hHi (fun _ _ hF => hF)
  obtain ⟨hHdr, hLegs⟩ := pfl_reads_of_unchanged pf.vp hUnch
  refine ⟨by rw [hHdr]; exact h.1, fun j hj hAct hSide => ?_⟩
  rw [hLegs j hj] at hAct hSide ⊢
  exact h.2 j hj hAct hSide
/-! ### 2. Stack-Only Helpers (`StepOKB`) & Margin/Freshness Specs -/
local instance {a b err : Ptr} : SvmPeel.PureOp (requireKeyEq a b err) :=
  ⟨PureM.requireKeyEq a b err⟩
local macro "pbind" h:ident h1:ident : tactic =>
  `(tactic| (have __tmp := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $h; clear $h; rcases __tmp with ⟨_, _, $h1, $h⟩))
local macro "pbind'" h:ident v:rcasesPat s:rcasesPat h1:ident : tactic =>
  `(tactic| (have __tmp := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $h; clear $h; rcases __tmp with ⟨$v, $s, $h1, $h⟩))
open Lean Elab Tactic Meta in
/-- The `_ok_iff` lemma of the leading pure action of `h : (m >>= f) s = .ok r s'`: generated
struct getters/guards (`T.get_f`, `T.require_f`), `SolanaM.require`, and `loadU8`/`loadU64`. -/
private def peelLemma? (h : Name) : TacticM (Option Name) := withMainContext do
  let ty ← instantiateMVars (← getLocalDeclFromUserName h).type
  let some (_, lhs, _) := ty.eq? | return none
  let a := lhs.appFn!.headBeta
  unless a.isAppOf ``Bind.bind && a.getAppNumArgs == 6 do return none
  let some c := a.getAppArgs[4]!.getAppFn.constName? | return none
  if c == ``SolanaM.require then return some ``require_ok_iff
  let .str p s := c | return none
  let env ← getEnv
  if env.contains (.str p (s ++ "_ok_iff")) then return some (.str p (s ++ "_ok_iff"))
  let svm := Name.str `LeanSVM.Verify (s ++ "_ok_iff")
  return if env.contains svm then some svm else none
open Lean Elab Tactic Meta in
/-- Peel every leading pure getter/guard/load step of `h`, substituting the read values into the
continuation and stopping at the first step it cannot peel; guard facts stay anonymous. -/
local elab "pgets " h:ident : tactic => do
  let mut n := 0
  while n < 64 do
    let some lem ← peelLemma? h.getId | break
    let saved ← saveState
    try
      evalTactic (← `(tactic| (
        have _t := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $h
        clear $h
        obtain ⟨_v, _s, _h1, $h:ident⟩ := _t
        obtain ⟨_hv, _hs⟩ := ($(mkIdent lem) ..).mp _h1
        clear _h1
        subst _s
        try subst _v)))
    catch _ =>
      saved.restore
      break
    n := n + 1
  if n == 0 then throwError "pgets: no pure leading step to peel"
/-- Peel one `>>=` from `h`, binding value/state/step and keeping the continuation as `h`. -/
local macro "pb " h:ident v:rcasesPat s:rcasesPat hh:ident : tactic =>
  `(tactic| obtain ⟨$v, $s, $hh, $h⟩ := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $h)
/-- Peel one bind step and record its frame `fn := ff hh`. -/
local macro "fs " h:ident v:rcasesPat s:rcasesPat hh:ident fn:ident ff:term:max : tactic =>
  `(tactic| (pb $h $v $s $hh; have $fn := ($ff) $hh))
/-- Peel one bind step and obtain frame pattern `pat := (a) hh`. -/
local macro "osv " h:ident v:rcasesPat s:rcasesPat hh:ident pat:rcasesPat a:term:max : tactic =>
  `(tactic| (pb $h $v $s $hh; obtain $pat := ($a) $hh))
/-- Peel one bind step and obtain `pat := a hh` from it. -/
local macro "os " h:ident s:rcasesPat hh:ident pat:rcasesPat a:term:max : tactic =>
  `(tactic| (pb $h _ $s $hh; obtain $pat := ($a) $hh))
/-- Peel one bind step, obtain `pat := a hh`, and record frame `fn := ff hh`. -/
local macro "ws " h:ident s:rcasesPat hh:ident pat:rcasesPat a:term:max ff:term:max fn:ident : tactic =>
  `(tactic| (pb $h _ $s $hh; obtain $pat := ($a) $hh; have $fn := ($ff) $hh))
/-- Peel one bind step, obtain `pat := (lf).mp hh`, and substitute `hs`. -/
local macro "gs " h:ident v:rcasesPat s:rcasesPat hh:ident lf:term:max pat:rcasesPat hs:ident : tactic =>
  `(tactic| (pb $h $v $s $hh; obtain $pat := ($lf).mp $hh; subst $hs))
/-- Peel one bind step, obtain `pat := lf hh`, and substitute `hs`. -/
local macro "g2 " h:ident v:rcasesPat s:rcasesPat hh:ident lf:term:max pat:rcasesPat hs:ident : tactic =>
  `(tactic| (pb $h $v $s $hh; obtain $pat := $lf $hh; subst $hs))
/-- Finish a `pure` tail, substituting the final state. -/
local macro "fin2 " h:ident hs:ident : tactic =>
  `(tactic| (obtain ⟨_, $hs⟩ := (pure_ok_iff _ _ _ _).mp $h; subst $hs))
/-- Peel one bind step and advance a `TQA` chain by one `.step`. -/
local macro "tq " h:ident s:rcasesPat hh:ident qn:ident qp:ident hr:ident body:term:max : tactic =>
  `(tactic| (pb $h _ $s $hh; have $qn := TQA.step $qp $hr (by omega) fun r => $body))
/-- `m` is a stack-only step spending at most `k` bytes from any entry state with room `k`. -/
private abbrev StackOnlyB {α : Type} (k : Nat) (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (r : α) (s' : SvmState), StackRoom s k → m s = .ok r s' → StepOKB s s' k
private theorem StackOnlyB.run_le {α : Type} {k1 k : Nat} {m : SolanaM α} {s s' : SvmState} {r : α}
    (hm : StackOnlyB k1 m) (hle : k1 ≤ k) (hSp : StackRoom s k) (h : m s = .ok r s') :
    StepOKB s s' k :=
  (hm s r s' (hSp.mono hle) h).mono hle
private theorem StackOnlyB.pureM {α : Type} {m : SolanaM α} (hm : PureM m) : StackOnlyB 0 m := by
  intro s r s' _ h
  obtain rfl := hm s r s' h
  exact StepOKB.refl _ _
private theorem StackOnlyB.bind {α β : Type} {k1 k2 : Nat} {m : SolanaM α} {f : α → SolanaM β}
    (hm : StackOnlyB k1 m) (hf : ∀ a, StackOnlyB k2 (f a)) : StackOnlyB (k1 + k2) (m >>= f) := by
  intro s r s' hSp h
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 := hm s a s1 (hSp.mono (by omega)) h1
  exact hs1.trans (hf a s1 r s' (hs1.1.room_after (by rwa [Nat.add_comm] at hSp)) h2)
private theorem StackOnlyB.ite {α : Type} {c : Prop} [Decidable c] {k1 k2 : Nat} {t e : SolanaM α}
    (ht : StackOnlyB k1 t) (he : StackOnlyB k2 e) : StackOnlyB (max k1 k2) (if c then t else e) := by
  split
  · exact fun s r s' hSp h => (ht s r s' (hSp.mono (Nat.le_max_left _ _)) h).mono (Nat.le_max_left _ _)
  · exact fun s r s' hSp h => (he s r s' (hSp.mono (Nat.le_max_right _ _)) h).mono (Nat.le_max_right _ _)
open Lean Elab Tactic Meta in
/-- Purity of a leaf action: `PureOp`-inferable programs, struct getters `T.get_f` (by unfolding to
their load) and the pure search loops. -/
local elab "pure_leaf" : tactic => withMainContext do
  let some (_, m) := (← whnfR (← instantiateMVars (← getMainTarget))).app2? ``PureM
    | throwError "pure_leaf: not a PureM goal"
  match m.getAppFn.constName? with
  | some (.str _ f) =>
    if f.startsWith "get_" then
      evalTactic (← `(tactic| first
        | exact PureM.loadU64 _ _
        | exact PureM.loadU8 _ _
        | exact PureM.loadU32 _ _))
      return
    if f == "findLegLoop" then
      evalTactic (← `(tactic| exact fun _ _ _ h => (findLegLoop_spec _ _ _ _ _ _ h).1))
      return
  | _ => pure ()
  let arr := mkIdent `findMktInArrLoop_pure
  let trail := mkIdent `findMktInTrailLoop_pure
  evalTactic (← `(tactic| with_reducible first
    | exact SvmPeel.PureOp.pureM
    | exact $arr _ _ _ _
    | exact $trail _ _ _))
open Lean Elab Tactic in
/-- Compose a `StackOnlyB ?k prog` goal: pure leaves cost `0`, binds add, branches take `max`, and
the stack-only callee specs (`*_stepB`) are leaves. -/
local elab "stack_only" : tactic => do
  let md := mkIdent `mulDiv64_stepB
  let mdc := mkIdent `mulDiv64Ceil_stepB
  let mdcs := mkIdent `mulDiv64CeilSat_stepB
  let eff := mkIdent `effQtyCeil_stepB
  let cmr := mkIdent `computeMarginReq_stepB
  let cma := mkIdent `computeMarginWithAdlFloor_stepB
  let prr := mkIdent `proportionalRawRedU64_stepB
  let vlf := mkIdent `verifyLegFreshAgainstMkt_stepB
  evalTactic (← `(tactic| repeat' first
    | exact StackOnlyB.pureM (by pure_leaf)
    | with_reducible exact fun _ _ _ hSp h => ($md hSp h).2.2
    | with_reducible exact fun _ _ _ hSp h => ($mdc hSp h).2.2
    | with_reducible exact fun _ _ _ hSp h => $mdcs (by decide) hSp h
    | with_reducible exact fun _ _ _ hSp h => $eff hSp h
    | with_reducible exact fun _ _ _ hSp h => $cmr hSp h
    | with_reducible exact fun _ _ _ hSp h => $cma hSp h
    | with_reducible exact fun _ _ _ hSp h => $prr hSp h
    | with_reducible exact fun _ _ _ hSp h => $vlf _ _ _ _ _ _ hSp h
    | with_reducible apply StackOnlyB.ite
    | with_reducible apply StackOnlyB.bind
    | intro _))
/-- `StepOKB s s' k` from `hSp : StackRoom s k` and `h : prog s = .ok r s'` by unfolding `prog`. -/
local macro "stepb " hSp:term:max h:term:max " unfolding " ids:ident+ : tactic => `(tactic| (
  apply StackOnlyB.run_le (hSp := $hSp) (h := $h)
  · unfold $ids*
    stack_only
  · decide))
theorem getClockSlot_stepB {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 41) (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') :
    r = s.slot ∧ StepOKB s s' 40 := by
  have hr : LeanSVM.getClockSlot s = .ok r s' := by
    unfold Percolator.Core.Kernels.getClockSlot at h
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    simpa only [bind_ok_iff, require_ok_iff, loadU64, u64_add_0] using h
  have hSp1 := hSp.1
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by u64_arith
  obtain ⟨hv, hSlot, hAfter, hMem⟩ := DoStep.do_getClockSlot_ok (by omega) (by u64_arith) hr
  have hAft : s'.stackSp.toNat = s.stackSp.toNat - 40 := by rw [hAfter, hSub]
  refine ⟨hv, ⟨by omega, by omega⟩, fun x hx => hMem x fun hb => hx (Or.inl ?_), hSlot⟩
  have h40 : (40 : UInt64).toNat = 40 := rfl
  unfold inSpan at hb
  omega
theorem getClockSlot_cpiFields {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 41) (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId := by
  unfold Percolator.Core.Kernels.getClockSlot at h
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have hSp1 := hSp.1
  have hne : (s.stackSp - 40 == 0) = false := beq_false_of_ne (by u64_arith)
  simp only [bind_ok_iff, stackAlloc_ok_iff, hAlign40, require_ok_iff, loadU64_ok_iff, u64_add_0] at h
  rcases h with ⟨_, _, ⟨rfl, rfl⟩, _, _, hclk, _, _, ⟨_, rfl⟩, _, rfl⟩
  unfold sysGetClock at hclk; rw [hne] at hclk; simp only [Bool.false_eq_true, ↓reduceIte] at hclk
  split at hclk
  · cases hclk
  · cases hclk; exact ⟨rfl, rfl⟩
theorem mulDiv64_stepB {a b d q : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Math.mulDiv64 a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧ StepOKB s s' 8 := by
  have ⟨hd, hq, _, _, hSt, _, _, hs'⟩ := mulDiv64_full_spec a b d q s s' hSp h
  refine ⟨hd, hq, hSt, ?_, hs'⟩
  rcases mulDiv64_state_eq a b d q s s' h with rfl | rfl
  · exact MemBelowBoundOr.refl _ _ _
  · have ⟨hSp1, hSp2⟩ := hSp
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hSub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by u64_arith
    intro x hx
    refine mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx (Or.inl ?_))
    unfold inSpan at hin
    omega
theorem mulDiv64Ceil_stepB {a b d q : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Math.mulDiv64Ceil a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ StepOKB s s' 8 := by
  have ⟨hd, hq, _⟩ := mulDiv64Ceil_full_spec a b d q s s' hSp h
  exact ⟨hd, hq, by stepb hSp h unfolding Math.mulDiv64Ceil⟩
theorem mulDiv64Sat_stepB {a b d q : UInt64} {s s' : SvmState}
    (_hd : 0 < d.toNat) (hSp : StackRoom s 8) (h : mulDiv64Sat a b d s = .ok q s') :
    StepOKB s s' 8 := by
  stepb hSp h unfolding mulDiv64Sat
theorem mulDiv64CeilSat_stepB {a b d q : UInt64} {s s' : SvmState}
    (_hd : 0 < d.toNat) (hSp : StackRoom s 8) (h : mulDiv64CeilSat a b d s = .ok q s') :
    StepOKB s s' 8 := by
  stepb hSp h unfolding mulDiv64CeilSat
theorem effQtyCeil_stepB {rawB oi raw r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : effQtyCeil rawB oi raw s = .ok r s') :
    StepOKB s s' 8 := by
  stepb hSp h unfolding effQtyCeil
theorem legCloseCap_stepB {rawB oi raw r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : legCloseCap rawB oi raw s = .ok r s') :
    StepOKB s s' 8 := by
  stepb hSp h unfolding legCloseCap
theorem sideEffQty_stepB {mData : Ptr} {side : UInt8} {rawB r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : sideEffQty mData side rawB s = .ok r s') :
    StepOKB s s' 8 := by
  stepb hSp h unfolding sideEffQty
theorem legEffectiveQty_stepB {mData lp : Ptr} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : legEffectiveQty mData lp s = .ok r s') :
    StepOKB s s' 8 := by
  stepb hSp h unfolding legEffectiveQty sideEffQty
theorem computeMarginReq_stepB {eff mark bps r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : computeMarginReq eff mark bps s = .ok r s') :
    StepOKB s s' 16 := by
  stepb hSp h unfolding computeMarginReq
theorem computeMarginWithAdlFloor_stepB {eff oi raw mark bps floor r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') :
    StepOKB s s' 16 := by
  stepb hSp h unfolding computeMarginWithAdlFloor
theorem activeEffQty_stepB {isAct : Bool} {rawB oi raw r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : activeEffQty isAct rawB oi raw s = .ok r s') :
    StepOKB s s' 8 := by
  stepb hSp h unfolding activeEffQty
theorem computeMarginWithFloor_stepB {eff mark bps floor r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : computeMarginWithFloor eff mark bps floor s = .ok r s') :
    StepOKB s s' 16 := by
  stepb hSp h unfolding computeMarginWithFloor
theorem deriveAdlU64_stepB {oi raw r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : deriveAdlU64 oi raw s = .ok r s') :
    r ≤ ADL_ONE ∧ StepOKB s s' 8 := by
  have ⟨_, hrLe, _⟩ := deriveAdlU64_spec hSp h
  refine ⟨UInt64.le_iff_toNat_le.mpr (by rwa [c_adl_one]), ?_⟩
  stepb hSp h unfolding deriveAdlU64
theorem postAdlRawAddU64_stepB {qty oiSide rawSide r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : postAdlRawAddU64 qty oiSide rawSide s = .ok r s') :
    StepOKB s s' 8 := by
  stepb hSp h unfolding postAdlRawAddU64
theorem proportionalRawRedU64_stepB {qty rawLeg rawSide oiSide r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : proportionalRawRedU64 qty rawLeg rawSide oiSide s = .ok r s') :
    StepOKB s s' 8 := by
  stepb hSp h unfolding proportionalRawRedU64
theorem sideCapAndRedU64_stepB {oiSide rMktSide rLeg qty r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : sideCapAndRedU64 oiSide rMktSide rLeg qty s = .ok r s') :
    StepOKB s s' 16 := by
  stepb hSp h unfolding sideCapAndRedU64
theorem legCloseCapU64_stepB {mData pflData mid : Ptr} {targetSide : UInt8} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : legCloseCapU64 mData pflData mid targetSide s = .ok r s') :
    StepOKB s s' 8 := by
  stepb hSp h unfolding legCloseCapU64
theorem checkOracleFresh_pure (mData curSlot : UInt64) : PureM (checkOracleFresh mData curSlot) := by
  unfold checkOracleFresh
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _
theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (findMktInArrLoop mktArr lpKey i count) := by
  unfold findMktInArrLoop
  split
  · exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.pubkeyEq _ _) fun _ =>
      PureM.ite _ (fun _ => PureM.pure _) fun _ => findMktInArrLoop_pure mktArr lpKey (i + 1) count
  · exact PureM.pure _
termination_by (count.toNat - i.toNat)
decreasing_by
  have := UInt64.lt_iff_toNat_lt.mp ‹i < count›
  have := count.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_one]
  omega
theorem findMktInTrailLoop_pure (cur lpKey rem : UInt64) :
    PureM (findMktInTrailLoop cur lpKey rem) := by
  unfold findMktInTrailLoop
  split
  · refine PureM.bind (PureM.rawLoadU8 _) fun _ => PureM.ite _ (fun _ => ?_) fun _ => ?_
    · refine PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.ite _ (fun _ => PureM.pure _) fun _ => ?_
      exact PureM.bind (PureM.nextCursor _) fun nxt => findMktInTrailLoop_pure nxt lpKey (rem - 1)
    · exact PureM.bind (PureM.nextCursor _) fun nxt => findMktInTrailLoop_pure nxt lpKey (rem - 1)
  · exact PureM.pure _
termination_by rem.toNat
decreasing_by
  all_goals
    have : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp ‹rem > 0›
    have := rem.toNat_lt
    rw [UInt64.toNat_sub, UInt64.toNat_one]
    omega
theorem verifyLegFreshAgainstMkt_stepB (pflData lp mkt progId curSlot : UInt64)
    (rl : Bool) {s s' : SvmState} (hSp : StackRoom s 24)
    (hok : verifyLegFreshAgainstMkt pflData lp mkt progId curSlot rl s = .ok () s') :
    StepOKB s s' 24 := by
  stepb hSp hok unfolding verifyLegFreshAgainstMkt
theorem verifyLegMktFresh_stepB (pflData lp freshCtx curSlot : UInt64)
    (rl : Bool) {s s' : SvmState} (hSp : StackRoom s 24)
    (hok : verifyLegMktFresh pflData lp freshCtx curSlot rl s = .ok () s') :
    StepOKB s s' 24 := by
  stepb hSp hok unfolding verifyLegMktFresh
/-- Freshness of leg `j` of `p` at `s`, as enforced by one `checkAllLegsFreshLoop` iteration. -/
private def LegFreshAt (s : SvmState) (p cur j : UInt64) (rl : Bool) : Prop :=
  let L := Leg.read s (legPtrAt p j)
  L.active ≠ 0 → L.side ≠ SIDE_FLAT →
    L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm)
theorem checkAllLegsFreshLoop_stepB {d m p : Ptr} (pf : PFrame d m p)
    (fc cur idx : UInt64) (rl : Bool) {s s' : SvmState}
    (hSp : StackRoom s ((8 - idx.toNat) * 24))
    (h : checkAllLegsFreshLoop p fc cur idx rl s = .ok () s') :
    StepOKB s s' ((8 - idx.toNat) * 24) ∧
    ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      let L := Leg.read s' (legPtrAt p j)
      L.active ≠ 0 → L.side ≠ SIDE_FLAT →
        L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm) := by
  have hLegEq : ∀ {sa sb : SvmState} {j : UInt64}, j.toNat < 8 → sa.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      MemBelowSpOr sa sb (fun _ => False) → Leg.read sb (legPtrAt p j) = Leg.read sa (legPtrAt p j) := by
    intro sa sb j hj hHi hM
    have := legPtrAt_toNat pf hj
    have := pf.vp.1
    exact Leg.read_eq_of_mem_agree (pf.leg hj).vl
      (hM.read_eq_of_disj (pf.leg hj).vl (by omega) hHi (fun _ _ hF => hF))
  have key : ∀ (n : Nat) (idx : UInt64) (s : SvmState), 8 - idx.toNat = n →
      StackRoom s ((8 - idx.toNat) * 24) → checkAllLegsFreshLoop p fc cur idx rl s = .ok () s' →
      StepOKB s s' ((8 - idx.toNat) * 24) ∧
      ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 → LegFreshAt s' p cur j rl := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
    intro idx s hn hRoom h
    rw [checkAllLegsFreshLoop] at h
    split at h
    · rename_i hge
      have := ge8_of_ge hge
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨StepOKB.refl _ _, fun j hj hj8 => by omega⟩
    · rename_i hlt
      have h8 := lt8_of_not_ge hlt
      have hs := succ_toNat h8
      have hfin : ∀ sMid, StepOKB s sMid 24 → checkAllLegsFreshLoop p fc cur (idx + 1) rl sMid = .ok () s' →
          LegFreshAt s p cur idx rl → StepOKB s s' ((8 - idx.toNat) * 24) ∧
          ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 → LegFreshAt s' p cur j rl := by
        intro sMid hStepMid hNext hIdx
        obtain ⟨hStepRest, hAllRest⟩ := ih _ (by omega) (idx + 1) sMid rfl
          (hStepMid.1.room_after (hRoom.mono (by omega))) hNext
        have hTot : StepOKB s s' ((8 - idx.toNat) * 24) := (hStepMid.trans hStepRest).mono (by omega)
        refine ⟨hTot, fun j hj hj8 => ?_⟩
        by_cases hje : j.toNat = idx.toNat
        · obtain rfl : j = idx := UInt64.toNat_inj.mp hje
          unfold LegFreshAt
          rw [hLegEq hj8 hRoom.2 hTot.2.1]
          exact hIdx
        · exact hAllRest j (by omega) hj8
      dsimp only at h
      pgets h
      split at h
      · pgets h
        split at h
        · pgets h
          rename_i hcur
          have hlr := beq_iff_eq.mp hcur
          split at h
          · pgets h
            rename_i hreq
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le] at hreq
            split at h
            · pbind' h _ s6 h6
              exact hfin s6 (verifyLegMktFresh_stepB p _ fc cur rl (hRoom.mono (by omega)) h6) h
                (fun _ _ => ⟨hlr, fun _ => hreq⟩)
            · exact hfin s (StepOKB.refl _ _) h (fun _ _ => ⟨hlr, fun _ => hreq⟩)
          · rename_i hrl
            split at h
            · pbind' h _ s6 h6
              exact hfin s6 (verifyLegMktFresh_stepB p _ fc cur rl (hRoom.mono (by omega)) h6) h
                (fun _ _ => ⟨hlr, fun hh => absurd hh hrl⟩)
            · exact hfin s (StepOKB.refl _ _) h (fun _ _ => ⟨hlr, fun hh => absurd hh hrl⟩)
        · rename_i hside
          exact hfin s (StepOKB.refl _ _) h (fun _ hh => absurd (by simpa using hside) hh)
      · rename_i hact
        exact hfin s (StepOKB.refl _ _) h (fun hh => absurd (by simpa using hact) hh)
  exact key _ idx s rfl hSp h
theorem requirePortfolioIm_stepB {d m p : Ptr} (pf : PFrame d m p)
    (fc cur : UInt64) {s s' : SvmState} (hSp : StackRoom s 192)
    (h : requirePortfolioIm p fc cur s = .ok () s') :
    StepOKB s s' 192 ∧ PortImOk s' p cur := by
  have ⟨hFresh, hTot⟩ := TypedTradeAndLiqSpecs.requirePortfolioIm_header h
  have ⟨hStep, hAll⟩ := checkAllLegsFreshLoop_stepB pf fc cur 0 true (by simpa using hSp) hFresh
  exact ⟨hStep, hTot, fun j hj hAct hSide =>
    ⟨(hAll j (Nat.zero_le _) hj hAct hSide).1, (hAll j (Nat.zero_le _) hj hAct hSide).2 rfl⟩⟩
/-! ### 3. Mutating Core Kernel Specs (`DexPres`, `MktPres`, `PflPres`, `MemBelowSpOr`) -/
theorem settleFirewallLoss_ifRun {α : Type} {c : Prop} [Decidable c] {t e : SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then t else e) s = .ok r s') :
    (c ∧ t s = .ok r s') ∨ (¬ c ∧ e s = .ok r s') := by
  split at h
  · exact Or.inl ⟨‹_›, h⟩
  · exact Or.inr ⟨‹_›, h⟩
/-- A write step confined to `W` (or below the entry stack pointer) keeping `stackSp` and `slot`;
the `*_belowSp` store lemmas produce exactly this shape. -/
private abbrev FlatStep (W : Ptr → Prop) (s s' : SvmState) : Prop :=
  MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot
private theorem FlatStep.refl (W : Ptr → Prop) (s : SvmState) : FlatStep W s s :=
  ⟨MemBelowBoundOr.refl _ _ _, rfl, rfl⟩
private theorem FlatStep.trans {W : Ptr → Prop} {s1 s2 s3 : SvmState}
    (h1 : FlatStep W s1 s2) (h2 : FlatStep W s2 s3) : FlatStep W s1 s3 :=
  ⟨h1.1.trans_same h2.1 (Nat.le_of_eq (congrArg UInt64.toNat h1.2.1)), h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
private theorem FlatStep.mono {W V : Ptr → Prop} {s s' : SvmState} (hw : ∀ x, W x → V x)
    (h : FlatStep W s s') : FlatStep V s s' :=
  ⟨h.1.weaken (Nat.le_refl _) hw, h.2⟩
/-- A flat step spends no stack. -/
private theorem FlatStep.stackStep {W : Ptr → Prop} {s s' : SvmState} (h : FlatStep W s s') (k : Nat) :
    StackStep s s' k := by
  unfold StackStep
  rw [h.2.1]
  exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
/-- The portfolio header span lies inside the portfolio account span. -/
private theorem inSpan_hdr_pfl {p x : Ptr} (hx : inSpan p PortfolioHeader.size x) : inSpan p PflOff.size x := by
  unfold inSpan at hx ⊢
  consts
  omega
/-- A capital-only header update with all legs fixed preserves `PflPres`. -/
private theorem PflPres.of_capital {p : Ptr} {s s' : SvmState} {c : UInt64}
    (hH : PortfolioHeader.read s' p = { PortfolioHeader.read s p with capital := c })
    (hL : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    PflPres s s' p :=
  ⟨by rw [hH], by rw [hH], fun hex => by
    unfold PflExact at hex ⊢
    rw [hH, activeLockedSum_eq_of_unchanged hL]
    exact hex⟩
/-- A header-field write on `pa` keeps Dex, Market, `pb`'s header and both portfolios' legs. -/
private theorem hdr_write_frame {d m pa pb : Ptr} (qf : QuadFrame d m pa pb) {fs : List FieldSpan}
    {s s' : SvmState} (hfit : ∀ g ∈ fs, g.off.toNat + g.size.toNat ≤ PortfolioHeader.size.toNat)
    (w : StructMemWrites pa fs s s') :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' pb = PortfolioHeader.read s pb ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pa j) = Leg.read s (legPtrAt pa j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pb j) = Leg.read s (legPtrAt pb j)) := by
  have hpa : SpanValid pa PortfolioHeader.size := qf.pfL.vp.mono (by decide)
  have hpb : SpanValid pb PortfolioHeader.size := qf.pfS.vp.mono (by decide)
  have hLS := qf.disjLS
  have hD := qf.pfL.dp
  have hM := qf.pfL.mp
  unfold spansDisjoint at hLS hD hM
  have hLegS : ∀ j : UInt64, j.toNat < 8 → spansDisjoint (legPtrAt pb j) Leg.size pa PortfolioHeader.size := by
    intro j hj
    have := legPtrAt_toNat qf.pfS hj
    unfold spansDisjoint
    consts
    omega
  refine ⟨Dex.read_eq_of_structMemWrites qf.pfL.vd hpa hfit ?_ w,
    Market.read_eq_of_structMemWrites qf.pfL.vm hpa hfit ?_ w,
    PortfolioHeader.read_eq_of_structMemWrites hpb hpa hfit ?_ w,
    fun j hj => Leg.read_eq_of_structMemWrites (qf.pfL.leg hj).vl hpa hfit
      (spansDisjoint_symm (qf.pfL.arr.arraySlot_disj_hdr (Nat.lt_of_lt_of_eq hj (by decide)))) w,
    fun j hj => Leg.read_eq_of_structMemWrites (qf.pfS.leg hj).vl hpa hfit (hLegS j hj) w⟩
  all_goals
    unfold spansDisjoint
    consts
    omega
/-- Bundled single-portfolio kernel frame around leg slot `i`: record preservation, slot-`i` activity,
other legs fixed, writes confined to `W`, at most `k` stack bytes spent. -/
private structure LegStep (d m p : Ptr) (i : UInt64) (W : Ptr → Prop) (k : Nat) (s s' : SvmState) : Prop where
  dx : DexPres (Dex.read s d) (Dex.read s' d)
  mt : MktPres (Market.read s m) (Market.read s' m)
  pp : PflPres s s' p
  act : (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active
  oth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)
  mem : MemBelowSpOr s s' W
  st : StackStep s s' k
  sl : s'.slot = s.slot
private theorem LegStep.refl (d m p : Ptr) (i : UInt64) (W : Ptr → Prop) (k : Nat) (s : SvmState) :
    LegStep d m p i W k s s :=
  ⟨DexPres.refl _, MktPres.refl _, PflPres.refl _ _, rfl, fun _ _ _ => rfl, MemBelowBoundOr.refl _ _ _,
    StackStep.refl _ _, rfl⟩
private theorem LegStep.trans {d m p : Ptr} {i : UInt64} {W : Ptr → Prop} {k1 k2 : Nat} {s1 s2 s3 : SvmState}
    (h1 : LegStep d m p i W k1 s1 s2) (h2 : LegStep d m p i W k2 s2 s3) : LegStep d m p i W (k1 + k2) s1 s3 :=
  ⟨h1.dx.trans h2.dx, h1.mt.trans h2.mt, h1.pp.trans h2.pp, h2.act.trans h1.act,
    fun j hj hne => (h2.oth j hj hne).trans (h1.oth j hj hne), h1.mem.trans_same h2.mem h1.st.2, h1.st.trans h2.st,
    h2.sl.trans h1.sl⟩
private theorem LegStep.mono {d m p : Ptr} {i : UInt64} {W V : Ptr → Prop} {k1 k2 : Nat} {s s' : SvmState}
    (h : LegStep d m p i W k1 s s') (hk : k1 ≤ k2) (hw : ∀ x, W x → V x) : LegStep d m p i V k2 s s' :=
  ⟨h.dx, h.mt, h.pp, h.act, h.oth, h.mem.weaken (Nat.le_refl _) hw,
    ⟨Nat.le_trans (Nat.sub_le_sub_left hk _) h.st.1, h.st.2⟩, h.sl⟩
/-- A `Ctx` step on leg `i` keeping the header's `magic`/`dex`/`totalLockedMm` and the leg's
`active`/`lockedMm` is a `LegStep`. -/
private theorem LegStep.of_ctx' {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {W : Ptr → Prop} {k : Nat} {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D M H L)
    (hD : DexPres (Dex.read s d) D) (hM : MktPres (Market.read s m) M)
    (hH : H.magic = (PortfolioHeader.read s p).magic ∧ H.dex = (PortfolioHeader.read s p).dex ∧
      H.totalLockedMm = (PortfolioHeader.read s p).totalLockedMm)
    (hA : L.active = (Leg.read s (legPtrAt p i)).active)
    (hL : L.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm)
    (hm : MemBelowSpOr s s' W) (hst : StackStep s s' k) (hsl : s'.slot = s.slot) :
    LegStep d m p i W k s s' := by
  have hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c
  have hUpd := activeLockedSum_upd hi hOth
  rw [c.rl, hA, hL] at hUpd
  refine ⟨c.rd ▸ hD, c.rm ▸ hM, ⟨by rw [c.rh, hH.1], by rw [c.rh, hH.2.1], fun hex => ?_⟩, by rw [c.rl, hA],
    hOth, hm, hst, hsl⟩
  unfold PflExact at hex ⊢
  rw [c.rh, hH.2.2]
  omega
/-- `LegStep.of_ctx'` for a flat step that keeps the whole portfolio header. -/
private theorem LegStep.of_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {W : Ptr → Prop} {k : Nat} {s s' : SvmState} {D : Dex} {M : Market} {L : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D M (PortfolioHeader.read s p) L)
    (hD : DexPres (Dex.read s d) D) (hM : MktPres (Market.read s m) M)
    (hA : L.active = (Leg.read s (legPtrAt p i)).active)
    (hL : L.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm) (hf : FlatStep W s s') :
    LegStep d m p i W k s s' :=
  LegStep.of_ctx' pf hi c hD hM ⟨rfl, rfl, rfl⟩ hA hL hf.1 (hf.stackStep k) hf.2.2
/-- A stack-only step leaves the whole `PFrame` footprint unchanged. -/
private theorem StepOKB.pfl_unchanged {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {k : Nat}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : StepOKB s s' k) :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have hM := h.weaken (W := fun _ => False)
  have hP := pfl_reads_of_unchanged pf.vp (hM.read_eq_of_disj pf.vp pf.vp.1 hHi (fun _ _ hF => hF))
  exact ⟨Dex.read_eq_of_mem_agree pf.vd (hM.read_eq_of_disj pf.vd pf.vd.1 hHi (fun _ _ hF => hF)),
    Market.read_eq_of_mem_agree pf.vm (hM.read_eq_of_disj pf.vm pf.vm.1 hHi (fun _ _ hF => hF)),
    hP.1, hP.2⟩
/-- A stack-only step is a `LegStep` around any slot. -/
private theorem LegStep.of_stepB {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {W : Ptr → Prop} {k : Nat} {s s' : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : StepOKB s s' k) : LegStep d m p i W k s s' := by
  obtain ⟨hD, hM, hH, hL⟩ := h.pfl_unchanged pf hHi
  exact ⟨hD ▸ DexPres.refl _, hM ▸ MktPres.refl _, PflPres.of_reads hH hL, by rw [hL i hi],
    fun j hj _ => hL j hj, h.weaken, h.1, h.2.2⟩
private theorem mktGlobalInv_creditMarketFromLoser {M M' : Market} {capDeb : UInt64}
    (hEq : M' = { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                         insurance := M.insurance + minU capDeb M.insFronted,
                         cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                         realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) }) :
    MktGlobalInv M → MktGlobalInv M' :=
  fun h => hEq ▸ Percolator.Core.Kernels.Specs.InvMkt.credit_mkt_inv h
private theorem creditMarketFromLoser_belowSp {d m : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (capDeb : UInt64) {s s' : SvmState} (h : creditMarketFromLoser d m capDeb s = .ok () s') :
    MemBelowSpOr s s' (DexMktWall d m) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hW : ∀ {a b : SvmState}, FlatStep (inSpan d Dex.size) a b → FlatStep (DexMktWall d m) a b :=
    FlatStep.mono (fun _ => Or.inl)
  have hWm : ∀ {a b : SvmState}, FlatStep (inSpan m Market.size) a b → FlatStep (DexMktWall d m) a b :=
    FlatStep.mono (fun _ => Or.inr)
  have hTail : ∀ {s0 s1 : SvmState} {toR : UInt64},
      (if toR > 0 then do let _ ← Market.add_realizedPool m toR; let _ ← Dex.add_totalResidual d toR; pure ()
       else pure () : SolanaM Unit) s0 = .ok () s1 → FlatStep (DexMktWall d m) s0 s1 := by
    intro s0 s1 toR ht
    split at ht
    · pbind' ht _ sc h1
      pbind' ht _ sd h2
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp ht
      exact (hWm (addU64AtErr_belowSp vm (by decide) h1)).trans (hW (addU64AtErr_belowSp vd (by decide) h2))
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp ht
      exact FlatStep.refl _ _
  unfold creditMarketFromLoser at h
  pbind' h insF s0 h0; obtain ⟨_, hs0⟩ := (Market.get_insFronted_ok_iff _ _ _ _).mp h0; subst s0
  by_cases hrp : (if capDeb < insF then capDeb else insF) > 0
  · simp only [hrp, ↓reduceIte] at h
    pbind' h _ s1 h1
    pbind' h _ s2 h2
    pbind' h _ s3 h3
    pgets h
    pbind' h _ s5 h5
    exact (hWm (subU64At_belowSp vm (by decide) h1)).trans ((hWm (addU64AtErr_belowSp vm (by decide) h2)).trans
      ((hW (addU64AtErr_belowSp vd (by decide) h3)).trans ((hWm (storeU64_belowSp vm (by decide) h5)).trans (hTail h))))
  · simp only [hrp, ↓reduceIte] at h
    exact hTail h
private theorem realizeWinnerPnl_belowSp {d m p : Ptr} (pf : PFrame d m p)
    (posPnl ret : UInt64) {s s' : SvmState} (hSp : StackRoom s 8)
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') :
    MemBelowSpOr s s' (TriWall d m p) ∧
    StackStep s s' 8 ∧ s'.slot = s.slot := by
  have hpHdr : SpanValid p PortfolioHeader.size := ⟨pf.vp.1, by have := pf.vp.2; consts; omega⟩
  have hWD : ∀ {a b : SvmState}, FlatStep (inSpan d Dex.size) a b → FlatStep (TriWall d m p) a b :=
    FlatStep.mono (fun _ => Or.inl)
  have hWM : ∀ {a b : SvmState}, FlatStep (inSpan m Market.size) a b → FlatStep (TriWall d m p) a b :=
    FlatStep.mono (fun _ h => Or.inr (Or.inl h))
  have hWP : ∀ {a b : SvmState}, FlatStep (inSpan p PortfolioHeader.size) a b → FlatStep (TriWall d m p) a b :=
    FlatStep.mono (fun _ h => Or.inr (Or.inr (inSpan_hdr_pfl h)))
  have hFront : ∀ {s0 s1 : SvmState} {pos rP totP av ret' : UInt64},
      realizeFrontedPnl d m p pos rP totP av s0 = .ok ret' s1 → FlatStep (TriWall d m p) s0 s1 := by
    intro s0 s1 pos rP totP av ret' hf
    unfold realizeFrontedPnl at hf
    pbind hf hCk
    obtain ⟨_, _, rfl⟩ := checkedAdd64_lift hCk
    split at hf
    · have hOptR : ∀ {sa sb : SvmState} {fR : UInt64} {k : SolanaM UInt64},
          (if fR > 0 then do let _ ← Market.sub_realizedPool m fR; let _ ← Dex.sub_totalResidual d fR; k else k) sa = .ok ret' sb →
          ∃ sc, FlatStep (TriWall d m p) sa sc ∧ k sc = .ok ret' sb := by
        intro sa sb fR k hk
        split at hk
        · pbind' hk _ sc h1
          pbind' hk _ sd h2
          exact ⟨_, (hWM (subU64At_belowSp pf.vm (by decide) h1)).trans
            (hWD (subU64At_belowSp pf.vd (by decide) h2)), hk⟩
        · exact ⟨sa, FlatStep.refl _ _, hk⟩
      obtain ⟨sA, fA, hf⟩ := hOptR hf
      have hOptI : ∀ {sa sb : SvmState} {fI : UInt64} {k : SolanaM UInt64},
          (if fI > 0 then do
            let _ ← Market.sub_insurance m fI
            let _ ← Dex.sub_totalInsurance d fI
            let _ ← Market.add_insFronted m fI
            Market.set_cumFronted m ((← Market.get_cumFronted m) + fI)
            k else k) sa = .ok ret' sb →
          ∃ sc, FlatStep (TriWall d m p) sa sc ∧ k sc = .ok ret' sb := by
        intro sa sb fI k hk
        split at hk
        · pbind' hk _ sc1 h1
          pbind' hk _ sc2 h2
          pbind' hk _ sc3 h3
          pgets hk
          pbind' hk _ sc5 h5
          exact ⟨_, (hWM (subU64At_belowSp pf.vm (by decide) h1)).trans
            ((hWD (subU64At_belowSp pf.vd (by decide) h2)).trans ((hWM (addU64AtErr_belowSp pf.vm (by decide) h3)).trans
            (hWM (storeU64_belowSp pf.vm (by decide) h5)))), hk⟩
        · exact ⟨sa, FlatStep.refl _ _, hk⟩
      obtain ⟨sB, fB, hf⟩ := hOptI hf
      pbind' hf _ sC hC
      pbind' hf _ sD hD
      pbind' hf _ sE hE
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hf
      exact fA.trans (fB.trans ((hWP (addU64AtErr_belowSp hpHdr (by decide) hC)).trans
        ((hWD (addU64AtErr_belowSp pf.vd (by decide) hD)).trans (hWM (subU64At_belowSp pf.vm (by decide) hE)))))
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hf
      exact FlatStep.refl _ _
  unfold realizeWinnerPnl at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨MemBelowBoundOr.refl _ _ _, StackStep.refl _ _, rfl⟩
  · pgets h
    split at h
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨MemBelowBoundOr.refl _ _ _, StackStep.refl _ _, rfl⟩
    · split at h
      · pbind' h _ s1 hA
        pbind' h _ s2 hB
        pbind' h _ s3 hC
        pbind' h _ s4 hD
        pbind' h _ s5 hE
        obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        have F := (hWM (subU64At_belowSp pf.vm (by decide) hA)).trans
          ((hWD (subU64At_belowSp pf.vd (by decide) hB)).trans ((hWP (addU64AtErr_belowSp hpHdr (by decide) hC)).trans
          ((hWD (addU64AtErr_belowSp pf.vd (by decide) hD)).trans (hWM (subU64At_belowSp pf.vm (by decide) hE)))))
        exact ⟨F.1, F.stackStep 8, F.2.2⟩
      · pgets h
        split at h
        · pbind' h _ s05 h5; obtain ⟨_, hs05⟩ := (Market.get_insurance_ok_iff _ _ _ _).mp h5; subst s05
          pbind' h _ s06 h6; obtain ⟨_, hs06⟩ := (Market.get_insFronted_ok_iff _ _ _ _).mp h6; subst s06
          pbind' h _ s07 h7; obtain ⟨_, _, hs07⟩ := checkedAdd64_lift h7; subst s07
          have hAv : ∃ av s1, StepOKB s s1 8 ∧
              realizeFrontedPnl d m p posPnl (Market.read s m).realizedPool (Market.read s m).totalPosPnl av s1 = .ok ret s' := by
            split at h
            · pbind' h capIns s1 hCap; obtain ⟨_, hs1⟩ := (pure_ok_iff _ _ _ _).mp hCap; subst s1
              dsimp only at h
              exact ⟨_, _, StepOKB.refl _ _, h⟩
            · pbind' h capIns s1 hMul
              dsimp only at h
              exact ⟨_, _, (mulDiv64_stepB hSp hMul).2.2, h⟩
          obtain ⟨av, s1, hAvStep, hF⟩ := hAv
          have F := hFront hF
          exact ⟨hAvStep.weaken.trans_same F.1 hAvStep.1.2, hAvStep.1.trans (F.stackStep 0), F.2.2.trans hAvStep.2.2⟩
        · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
          exact ⟨MemBelowBoundOr.refl _ _ _, StackStep.refl _ _, rfl⟩
private theorem realizeWinnerPnl_insFronted_of_maxFrontZero {d m p : Ptr}
    (pf : PFrame d m p) (posPnl ret : UInt64) {s s' : SvmState}
    (hZero : (Market.read s m).maxFrontBps = 0)
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') :
    (Market.read s' m).insFronted = (Market.read s m).insFronted := by
  have hpHdr : SpanValid p PortfolioHeader.size := ⟨pf.vp.1, by have := pf.vp.2; consts; omega⟩
  unfold realizeWinnerPnl at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; rfl
  · pgets h
    split at h
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; rfl
    · split at h
      · pbind' h _ s1 ha; obtain ⟨r1, w1⟩ := Market.read_after_sub_realizedPool _ _ _ _ _ _ pf.vm ha
        pbind' h _ s2 hb; obtain ⟨r2, _, _, _, w2⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ pf.vd hb
        pbind' h _ s3 hc; obtain ⟨r3, _, _, _, w3⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ hpHdr hc
        pbind' h _ s4 hd; obtain ⟨r4, _, _, _, w4⟩ := Dex.read_after_add_totalCapital _ _ _ _ _ pf.vd hd
        pbind' h _ s5 he; obtain ⟨r5, _, _, _, w5⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ pf.vm he
        obtain ⟨_, hs5⟩ := (pure_ok_iff _ _ _ _).mp h; subst hs5
        have hm2 : Market.read s2 m = Market.read s1 m := Market.read_eq_of_structMemWrites pf.vm pf.vd (by decide) (spansDisjoint_symm pf.dm) w2
        have hm3 : Market.read s3 m = Market.read s2 m := Market.read_eq_of_structMemWrites pf.vm hpHdr (by decide) (by
          have := pf.mp; unfold spansDisjoint at *; consts; omega) w3
        have hm4 : Market.read s4 m = Market.read s3 m := Market.read_eq_of_structMemWrites pf.vm pf.vd (by decide) (spansDisjoint_symm pf.dm) w4
        rw [r5, hm4, hm3, hm2, r1]
      · pbind' h _ s04 h4; obtain ⟨hmf, hs04⟩ := (Market.get_maxFrontBps_ok_iff _ _ _ _).mp h4; subst s04
        rw [hmf, hZero] at h
        split at h
        · rename_i hImp; exfalso
          simp only [Bool.and_eq_true] at hImp
          exact absurd hImp.1 (by decide)
        · obtain ⟨_, hs'⟩ := (pure_ok_iff _ _ _ _).mp h; subst hs'; rfl
private theorem syncLegMargins_belowSp {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (curSlot : UInt64)
    {s s' : SvmState} (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    MemBelowSpOr s s' (inSpan p PflOff.size) ∧ StackStep s s' 40 ∧ s'.slot = s.slot := by
  have hpHdr : SpanValid p PortfolioHeader.size := ⟨pf.vp.1, by have := pf.vp.2; consts; omega⟩
  have fl := (pf.leg hi).vl
  have hWP : ∀ {a b : SvmState}, FlatStep (inSpan p PortfolioHeader.size) a b → FlatStep (inSpan p PflOff.size) a b :=
    FlatStep.mono (fun _ => inSpan_hdr_pfl)
  have hWL : ∀ {a b : SvmState}, FlatStep (inSpan (legPtrAt p slotIdx) Leg.size) a b →
      FlatStep (inSpan p PflOff.size) a b :=
    FlatStep.mono (fun _ hx => legPtrAt_inSpan_pfl pf hi hx)
  unfold syncLegMargins at h
  pgets h
  fs h eff s1 hEff hs1 (activeEffQty_stepB (hSp.mono (by omega)))
  pgets h
  fs h newMm0 s2 hMm hs2 (computeMarginWithAdlFloor_stepB ((hs1.1.room_after (need := 32) hSp).mono (by omega)))
  pbind' h _ s08 h8; obtain ⟨_, hs08⟩ := (Market.get_imBps_ok_iff _ _ _ _).mp h8; subst s08
  fs h newIm0 s3 hIm hs3 (computeMarginWithAdlFloor_stepB ((hs1.1.trans hs2.1).room_after (need := 16) hSp))
  have hStepTot := (hs1.trans hs2).trans hs3
  pbind' h _ s09 h9; obtain ⟨_, hs09⟩ := (PortfolioHeader.get_totalMm_ok_iff _ _ _ _).mp h9; subst s09
  pbind' h _ s010 h10; obtain ⟨_, hs010⟩ := (PortfolioHeader.get_totalIm_ok_iff _ _ _ _).mp h10; subst s010
  pbind' h _ s011 h11; obtain ⟨_, hs011, _, _⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h11; subst s011
  pbind' h _ s012 h12; obtain ⟨_, hs012, _, _⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h12; subst s012
  pbind' h _ sA hA; have ⟨mA, spA, slA⟩ := storeU64_belowSp hpHdr (by decide) hA
  pbind' h _ sB hB; have ⟨mB, spB, slB⟩ := storeU64_belowSp hpHdr (by decide) hB
  pbind' h _ sC hC; have ⟨mC, spC, slC⟩ := storeU64_belowSp fl (by decide) hC
  pbind' h _ sD hD; have ⟨mD, spD, slD⟩ := storeU64_belowSp fl (by decide) hD
  pbind' h _ sE hE; have ⟨mE, spE, slE⟩ := storeU64_belowSp fl (by decide) hE
  pbind' h _ sF hF; have ⟨mF, spF, slF⟩ := storeU8_belowSp fl (by decide) hF
  pbind' h _ s013 h13; obtain ⟨_, hs013⟩ := (Market.get_lastOracleSlot_ok_iff _ _ _ _).mp h13; subst s013
  pbind' h _ sG hG; have ⟨mG, spG, slG⟩ := storeU8_belowSp fl (by decide) hG
  pgets h
  have hPre : FlatStep (inSpan p PflOff.size) s3 sG := (hWP ⟨mA, spA, slA⟩).trans ((hWP ⟨mB, spB, slB⟩).trans
    ((hWL ⟨mC, spC, slC⟩).trans ((hWL ⟨mD, spD, slD⟩).trans ((hWL ⟨mE, spE, slE⟩).trans
    ((hWL ⟨mF, spF, slF⟩).trans (hWL ⟨mG, spG, slG⟩))))))
  have hFin : ∀ {sX : SvmState}, FlatStep (inSpan p PflOff.size) s3 sX →
      MemBelowSpOr s sX (inSpan p PflOff.size) ∧ StackStep s sX 40 ∧ sX.slot = s.slot :=
    fun F => ⟨hStepTot.weaken.trans_same F.1 hStepTot.1.2, hStepTot.1.trans (F.stackStep 0), F.2.2.trans hStepTot.2.2⟩
  rcases settleFirewallLoss_ifRun h with ⟨_, ht⟩ | ⟨_, ht⟩
  · pbind' ht _ sH hH
    pbind' ht _ sI hI
    pbind' ht _ sJ hJ
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp ht
    exact hFin (hPre.trans ((hWL (storeU64_belowSp fl (by decide) hH)).trans
      ((hWP (subU64At_belowSp hpHdr (by decide) hI)).trans (hWP (addU64AtErr_belowSp hpHdr (by decide) hJ)))))
  · rcases settleFirewallLoss_ifRun ht with ⟨_, ht⟩ | ⟨_, ht⟩
    · pbind' ht _ s015 h15
      obtain ⟨_, rfl⟩ := (PortfolioHeader.get_capital_ok_iff _ _ _ _).mp h15
      rcases settleFirewallLoss_ifRun ht with ⟨_, ha⟩ | ⟨_, ha⟩
      · pbind' ha _ sH hH
        pbind' ha _ sI hI
        exact hFin (hPre.trans ((hWP (storeU64_belowSp hpHdr (by decide) hH)).trans
          ((hWP (addU64AtErr_belowSp hpHdr (by decide) hI)).trans (hWL (storeU64_belowSp fl (by decide) ha)))))
      · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp ha
        exact hFin hPre
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp ht
      exact hFin hPre
/-- `syncLegMargins` on an active leg is a `LegStep` confined to the portfolio. -/
private theorem syncLegMargins_legStep {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s s' : SvmState} (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hSp : StackRoom s 40) (h : syncLegMargins m p i curSlot s = .ok () s') :
    LegStep d m p i (inSpan p PflOff.size) 40 s s' := by
  have ⟨mS, stS, slS⟩ := syncLegMargins_belowSp pf hi curSlot hSp h
  obtain ⟨_, _, _, _, c, hLF, _, _, _⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  have hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c
  have hUpd := activeLockedSum_upd hi hOth
  rw [c.rl] at hUpd
  dsimp only at hUpd
  simp only [hAct, ↓reduceIte] at hUpd
  refine ⟨c.rd ▸ DexPres.refl _, c.rm ▸ MktPres.refl _, ⟨by rw [c.rh], by rw [c.rh], fun hex => ?_⟩,
    by rw [c.rl], hOth, mS, stS, slS⟩
  unfold PflExact at hex ⊢
  rw [c.rh]
  dsimp only
  have := hLF.2
  omega
theorem findOrAllocLegSlot_pres {d m p : Ptr} (pf : PFrame d m p)
    (mktKey : Ptr) (mid : UInt64) {slotIdx : UInt64} {s s' : SvmState}
    (h : findOrAllocLegSlot p mktKey mid s = .ok slotIdx s') :
    slotIdx.toNat < 8 ∧ (Leg.read s' (legPtrAt p slotIdx)).active ≠ 0 ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PflPres s s' p ∧ MemBelowSpOr s s' (inSpan p PflOff.size) ∧
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  unfold findOrAllocLegSlot at h
  pbind' h existing s1 hFind
  obtain ⟨hs1, hResE⟩ := findLegLoop_spec p mid 0 existing s s1 hFind; subst s1
  by_cases he : existing < MAX_LEGS
  · simp only [he, ↓reduceIte] at h
    pbind' h _ s2 hReq
    obtain ⟨_, hs2⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hReq; subst s2
    obtain ⟨hRet, hs'⟩ := (pure_ok_iff _ _ _ _).mp h
    rw [hs', hRet]
    have hlt : existing.toNat < 8 := UInt64.lt_iff_toNat_lt.mp he
    have hAct : (Leg.read s (legPtrAt p existing)).active ≠ 0 := by
      rcases hResE with ⟨_, _, hM, _⟩ | ⟨hMax, _⟩
      · exact hM.1
      · rw [hMax] at he; exact absurd he (by decide)
    exact ⟨hlt, hAct, rfl, fun _ _ _ => rfl, PflPres.refl _ _, MemBelowBoundOr.refl _ _ _, rfl, rfl⟩
  · simp only [he, ↓reduceIte] at h
    pbind' h empty s2 hEmpty
    obtain ⟨hs2, hResEmp⟩ := findEmptySlotLoop_spec p 0 empty s s2 hEmpty; subst s2
    pbind' h _ s3 hReq; obtain ⟨hEmpLt, hs3⟩ := (require_ok_iff _ _ _ _ _).mp hReq; subst s3
    have hlt : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEmpLt)
    have hWasZero : (Leg.read s (legPtrAt p empty)).active = 0 := by
      rcases hResEmp with ⟨_, _, hZ, _⟩ | ⟨hMax, _⟩
      · exact hZ
      · rw [hMax] at hEmpLt; exact absurd (of_decide_eq_true hEmpLt) (by decide)
    have fl := (pf.leg hlt).vl
    pbind' h _ s1 h1; obtain ⟨r1, w1⟩ := Leg.read_after_set_active _ _ _ _ fl h1; have ⟨m1, sp1, sl1⟩ := storeU8_belowSp fl (by decide) h1
    pbind' h _ s2 h2; obtain ⟨r2, w2⟩ := Leg.read_after_set_side _ _ _ _ fl h2; have ⟨m2, sp2, sl2⟩ := storeU8_belowSp fl (by decide) h2
    pbind' h _ s3 h3; obtain ⟨r3, w3⟩ := Leg.read_after_set_marketId _ _ _ _ fl h3; have ⟨m3, sp3, sl3⟩ := storeU64_belowSp fl (by decide) h3
    pbind' h _ s4 h4
    have hNWm : (legPtrAt p empty + Leg.marketOff).toNat + 32 ≤ 2 ^ 64 := (fl.field_noWrap (by decide)).2.1
    have w4 : StructMemWrites (legPtrAt p empty) [⟨Leg.marketOff, 32⟩] s3 s4 := StructMemWrites.pubkeyCopy hNWm h4
    have ⟨m4, sp4, sl4⟩ := pubkeyCopy_belowSp fl (by decide) h4
    pbind' h _ s5 h5; obtain ⟨r5, w5⟩ := Leg.read_after_set_rawBasis _ _ _ _ fl h5; have ⟨m5, sp5, sl5⟩ := storeU64_belowSp fl (by decide) h5
    pbind' h _ s6 h6; obtain ⟨r6, w6⟩ := Leg.read_after_set_entryK _ _ _ _ fl h6; have ⟨m6, sp6, sl6⟩ := storeU64_belowSp fl (by decide) h6
    pbind' h _ s7 h7; obtain ⟨r7, w7⟩ := Leg.read_after_set_posPnl _ _ _ _ fl h7; have ⟨m7, sp7, sl7⟩ := storeU64_belowSp fl (by decide) h7
    pbind' h _ s8 h8; obtain ⟨r8, w8⟩ := Leg.read_after_set_cachedMm _ _ _ _ fl h8; have ⟨m8, sp8, sl8⟩ := storeU64_belowSp fl (by decide) h8
    pbind' h _ s9 h9; obtain ⟨r9, w9⟩ := Leg.read_after_set_cachedIm _ _ _ _ fl h9; have ⟨m9, sp9, sl9⟩ := storeU64_belowSp fl (by decide) h9
    pbind' h _ s10 h10; obtain ⟨r10, w10⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ fl h10; have ⟨m10, sp10, sl10⟩ := storeU64_belowSp fl (by decide) h10
    pbind' h _ s11 h11; obtain ⟨r11, w11⟩ := Leg.read_after_set_lockedMm _ _ _ _ fl h11; have ⟨m11, sp11, sl11⟩ := storeU64_belowSp fl (by decide) h11
    obtain ⟨hRet, hs'⟩ := (pure_ok_iff _ _ _ _).mp h
    rw [hs', hRet]
    have F : FlatStep (inSpan (legPtrAt p empty) Leg.size) s s11 := FlatStep.trans ⟨m1, sp1, sl1⟩ <|
      FlatStep.trans ⟨m2, sp2, sl2⟩ <| FlatStep.trans ⟨m3, sp3, sl3⟩ <| FlatStep.trans ⟨m4, sp4, sl4⟩ <|
      FlatStep.trans ⟨m5, sp5, sl5⟩ <| FlatStep.trans ⟨m6, sp6, sl6⟩ <| FlatStep.trans ⟨m7, sp7, sl7⟩ <|
      FlatStep.trans ⟨m8, sp8, sl8⟩ <| FlatStep.trans ⟨m9, sp9, sl9⟩ <|
      FlatStep.trans ⟨m10, sp10, sl10⟩ ⟨m11, sp11, sl11⟩
    have hWAll : StructMemWrites (legPtrAt p empty) [⟨0, Leg.size⟩] s s11 := by
      refine StructMemWrites.of_memStackOr_subset (w1.union (w2.union (w3.union (w4.union (w5.union (w6.union
        (w7.union (w8.union (w9.union (w10.union w11))))))))))
        (fun x hx => ⟨⟨0, Leg.size⟩, List.mem_singleton.mpr rfl, ?_⟩)
      unfold inFieldSpan
      rw [u64_add_0]
      exact inFieldSpans_inSpan fl (by decide) hx
    obtain ⟨hOth, hHdr, _, _⟩ := legSlotFrame pf hlt hWAll
    have hAct4 : (Leg.read s4 (legPtrAt p empty)).active = 1 := by
      have hA4 : (Leg.read s4 (legPtrAt p empty)).active = (Leg.read s3 (legPtrAt p empty)).active :=
        StructMemWrites.readU8_of_disj w4 fl (by decide) (by decide) (by decide)
      rw [hA4, r3, r2, r1]
    have hActEnd : (Leg.read s11 (legPtrAt p empty)).active = 1 := by
      rw [r11, r10, r9, r8, r7, r6, r5]; exact hAct4
    have hLkEnd : (Leg.read s11 (legPtrAt p empty)).lockedMm = 0 := by rw [r11]
    have hUpd := activeLockedSum_upd hlt hOth
    rw [hWasZero, hActEnd, hLkEnd] at hUpd
    simp only [↓reduceIte, Nat.add_zero, show (1 : UInt8) ≠ 0 by decide, UInt64.toNat_zero] at hUpd
    refine ⟨hlt, hActEnd ▸ (by decide : (1 : UInt8) ≠ 0), hHdr, hOth, ?_,
      FlatStep.mono (fun _ hx => legPtrAt_inSpan_pfl pf hlt hx) F⟩
    refine ⟨by rw [hHdr], by rw [hHdr], fun hex => ?_⟩
    unfold PflExact at hex ⊢
    rw [hHdr, hUpd]; exact hex
theorem freeLegIfEmpty_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) {s s' : SvmState}
    (h : freeLegIfEmpty p slotIdx s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PflPres s s' p ∧ MemBelowSpOr s s' (inSpan p PflOff.size) ∧
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have ⟨_, hZero, hNo, hOth, hHdr, hD, hM⟩ := freeLegIfEmpty_spec pf slotIdx hi s s' h
  have hSum : activeLockedSum s' p = activeLockedSum s p := by
    by_cases hc : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0 ∧
        (Leg.read s (legPtrAt p slotIdx)).side = SIDE_FLAT ∧
        (Leg.read s (legPtrAt p slotIdx)).rawBasis = 0 ∧
        (Leg.read s (legPtrAt p slotIdx)).posPnl = 0 ∧
        (Leg.read s (legPtrAt p slotIdx)).lockedMm = 0
    · have hz := hZero hc
      have hUpd := activeLockedSum_upd hi hOth
      rw [hz] at hUpd
      simp only [hc.1, ↓reduceIte, hc.2.2.2.2, zeroLeg, UInt64.toNat_zero] at hUpd
      omega
    · rw [hNo hc]
  have hSpSlMem : MemBelowSpOr s s' (inSpan p PflOff.size) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
    unfold freeLegIfEmpty at h
    pgets h
    split at h
    · pgets h
      split at h
      · rw [zeroWordsLoop_eq _ _ _ _ rfl] at h
        have h13 : (Leg.size >>> 3).toNat * 8 = Leg.size.toNat := by decide
        have hPtr := legPtrAt_toNat pf hi
        have hv := pf.vp.2
        have hNW : (legPtrAt p slotIdx).toNat + (0 : UInt64).toNat + (Leg.size >>> 3).toNat * 8 < 2 ^ 64 := by
          rw [h13, UInt64.toNat_zero]
          consts
          omega
        obtain ⟨hSp', -, hOut⟩ := zeroWords_exact _ _ _ s s' hNW h
        refine ⟨fun x hx => hOut x ?_, hSp', SvmMetaPres.slot (zeroWords_metaPres _ _ _) h⟩
        have hx' : ¬ inSpan p PflOff.size x := fun hin => hx (Or.inr hin)
        unfold inSpan at hx'
        rw [h13, UInt64.toNat_zero]
        consts
        omega
      · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact ⟨MemBelowBoundOr.refl _ _ _, rfl, rfl⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact ⟨MemBelowBoundOr.refl _ _ _, rfl, rfl⟩
  refine ⟨hD, hM, hHdr, hOth, ⟨by rw [hHdr], by rw [hHdr], fun hex => ?_⟩, hSpSlMem⟩
  unfold PflExact at hex ⊢; rw [hHdr, hSum]; exact hex
theorem settleFirewallLoss_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (posPnl loss : UInt64)
    {s s' : SvmState} {ret : UInt64 × UInt64}
    (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0)
    (h : settleFirewallLoss d m p (legPtrAt p slotIdx) posPnl loss false s = .ok ret s') :
    ret.2 = 0 ∧
    DexPres (Dex.read s d) (Dex.read s' d) ∧
    MktPres (Market.read s m) (Market.read s' m) ∧
    PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s s' (TriWall d m p) ∧
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have f := pf.leg hi
  have hSfl := h
  rw [sfl_eq_model] at hSfl
  unfold sflModel at hSfl
  dsimp only at hSfl
  let D := Dex.read s d
  let M := Market.read s m
  let H := PortfolioHeader.read s p
  let L := Leg.read s (legPtrAt p slotIdx)
  have c0 : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  let pb := if loss < posPnl then loss else posPnl
  os hSfl s1 h1 ⟨M1, c1, hM1, _⟩ (burnStep_spec f pb c0)
  pbind' hSfl fc s2 h2
  obtain ⟨hfc, hs2⟩ := (PortfolioHeader.get_capital_ok_iff _ _ _ _).mp h2; subst s2
  rw [c1.rh] at hfc
  let fd := if loss - pb < H.capital then loss - pb else H.capital
  have hfd : fd = if loss - pb < fc then loss - pb else fc := by simp only [fd, hfc]
  pbind' hSfl _ s3 h3
  rw [← hfd] at h3
  obtain ⟨H2, c2, hH2⟩ := freeStep_spec f fc fd c1 hfc h3
  pbind' hSfl ll s4 h4
  obtain ⟨hll, hs4⟩ := (Leg.get_lockedMm_ok_iff _ _ _ _).mp h4; subst s4
  rw [c2.rl] at hll
  let ld := if (loss - pb) - fd < L.lockedMm then (loss - pb) - fd else L.lockedMm
  pbind' hSfl _ s5 h5
  have h5' : lockStep p (legPtrAt p slotIdx) ll ld s3 = .ok () s5 := by
    simpa only [ld, fd, pb, hfc, hll] using h5
  obtain ⟨H3, L3, c3, hH3, hL3, _⟩ := lockStep_spec f ll ld c2 hll h5'
  pbind' hSfl sf s6 h6
  have h6' : writeOffShortfall d m (((loss - pb) - fd) - ld) false s5 = .ok sf s6 := by
    simpa only [ld, fd, pb, hfc, hll] using h6
  obtain ⟨hsfEq, hab, D2, M2, c4, hD2, hM2, _, _, _⟩ := writeOff_unified f _ _ false c3 h6'
  have hsf0 : (((loss - pb) - fd) - ld) = 0 := Classical.byContradiction fun hne => by
    have := hab hne; cases this
  have hsfZero : sf = 0 := hsfEq.trans hsf0
  subst hsfZero
  pbind' hSfl _ s7 h7
  have h7' : capStep d m (fd + ld) s6 = .ok () s7 := by
    simpa only [ld, fd, pb, hfc, hll] using h7
  obtain ⟨D3, M3, c5, _, hD3, hM3, hb3, _, _⟩ := capStep_spec f (fd + ld) c4 h7'
  obtain ⟨hRet, hs7⟩ := (pure_ok_iff _ _ _ _).mp hSfl; subst hs7
  have hRet2 : ret.2 = 0 := by rw [hRet]
  have hMem : FlatStep (TriWall d m p) s s' := by
    have hp : SpanValid p PortfolioHeader.size := pf.vp.mono (by decide)
    have fromMarket : ∀ {a b}, FlatStep (inSpan m Market.size) a b → FlatStep (TriWall d m p) a b :=
      FlatStep.mono (fun _ h => Or.inr (Or.inl h))
    have fromHeader : ∀ {a b}, FlatStep (inSpan p PortfolioHeader.size) a b → FlatStep (TriWall d m p) a b :=
      FlatStep.mono (fun _ h => Or.inr (Or.inr (inSpan_hdr_pfl h)))
    have f1 : FlatStep (TriWall d m p) s s1 := by
      change burnStep m pb s = .ok _ s1 at h1
      by_cases hb : pb > 0
      · rw [burnStep, ite_eq_left hb] at h1
        pbind' h1 _ after hBurn
        obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h1
        exact fromMarket (subU64At_belowSp pf.vm (by decide) hBurn)
      · rw [burnStep, ite_eq_right hb] at h1
        obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h1
        exact FlatStep.refl _ _
    have f3 : FlatStep (TriWall d m p) s1 s3 := by
      unfold freeStep at h3
      split at h3
      · exact fromHeader (storeU64_belowSp hp (by decide) h3)
      · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h3
        exact FlatStep.refl _ _
    have f5 : FlatStep (TriWall d m p) s3 s5 := by
      unfold lockStep at h5'
      split at h5'
      · pbind' h5' _ after hLock
        pbind' h5' _ afterTotal hTotal
        obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h5'
        exact (FlatStep.mono (fun _ h => Or.inr (Or.inr (legPtrAt_inSpan_pfl pf hi h)))
          (storeU64_belowSp f.vl (by decide) hLock)).trans (fromHeader (subU64At_belowSp hp (by decide) hTotal))
      · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h5'
        exact FlatStep.refl _ _
    have hSame : s6 = s5 := by
      rw [hsf0] at h6'
      simpa only [writeOffShortfall, show ((0 : UInt64) == 0) = true by decide,
        ↓reduceIte, pure_ok_iff, true_and] using h6'
    subst s6
    have f7 : FlatStep (TriWall d m p) s5 s' := by
      unfold capStep at h7'
      split at h7'
      · pbind' h7' _ after hDebit
        exact (FlatStep.mono (fun _ => Or.inl) (subU64At_belowSp pf.vd (by decide) hDebit)).trans
          (FlatStep.mono (fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inl h)))
            (creditMarketFromLoser_belowSp pf.vd pf.vm _ h7'))
      · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h7'
        exact FlatStep.refl _ _
    exact f1.trans (f3.trans (f5.trans f7))
  have hD' := c5.rd
  have hM' := c5.rm
  have hH' := c5.rh
  have hL' := c5.rl
  rw [hsf0] at hD2 hM2
  simp only [minU_zero_left, UInt64.sub_zero, UInt64.add_zero] at hD2 hM2
  subst hD3 hM3 hD2 hM2 hM1 hH3 hH2 hL3
  have hDexP : DexPres D (Dex.read s' d) := by
    rw [hD']; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, fun hc => ?_⟩
    unfold DexBucketsConserved at hc ⊢
    exact hb3.trans hc
  have hMktP : MktPres M (Market.read s' m) := by
    rw [hM']; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    exact mktGlobalInv_creditMarketFromLoser (M := { M with totalPosPnl := M.totalPosPnl - pb }) rfl
  have hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c5
  have hAct' : (Leg.read s' (legPtrAt p slotIdx)).active = L.active := by rw [hL']
  have hPflP : PflPres s s' p := by
    refine ⟨by rw [hH'], by rw [hH'], fun hex => ?_⟩
    unfold PflExact at hex ⊢
    rw [hH']; dsimp only
    have hGe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat := by
      rw [hex]; exact activeLockedSum_ge s p hi hAct
    have hLeLd : ld.toNat ≤ L.lockedMm.toNat := by
      dsimp only [ld]; split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _
    have hUpd := activeLockedSum_upd hi hOth
    rw [hAct', hL'] at hUpd
    dsimp only at hUpd
    dsimp only [L, H] at *
    simp only [hAct, ↓reduceIte] at hUpd
    rw [u64_sub_toNat (by omega)]
    rw [u64_sub_toNat hLeLd] at hUpd
    omega
  exact ⟨hRet2, hDexP, hMktP, hPflP, hAct', hOth, hMem⟩
theorem settleAndRefreshLeg_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (curSlot : UInt64) {s s' : SvmState} {rr : UInt64}
    (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0) (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m p slotIdx curSlot false s = .ok rr s') :
    DexPres (Dex.read s d) (Dex.read s' d) ∧
    MktPres (Market.read s m) (Market.read s' m) ∧
    PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s s' (TriWall d m p) ∧
    StackStep s s' 56 ∧ s'.slot = s.slot := by
  suffices H : LegStep d m p slotIdx (TriWall d m p) 56 s s' from
    ⟨H.dx, H.mt, H.pp, H.act, H.oth, H.mem, H.st, H.sl⟩
  have f := pf.leg hi
  have hWP : ∀ x, inSpan p PflOff.size x → TriWall d m p x := fun _ h => Or.inr (Or.inr h)
  have hWL : ∀ x, inSpan (legPtrAt p slotIdx) Leg.size x → TriWall d m p x :=
    fun _ hx => Or.inr (Or.inr (legPtrAt_inSpan_pfl pf hi hx))
  have hTail : ∀ {s1 : SvmState} {pp : UInt64},
      (Leg.read s1 (legPtrAt p slotIdx)).active ≠ 0 → StackRoom s1 48 →
      (do let x ← realizeWinnerPnl d m p pp; Leg.set_posPnl (legPtrAt p slotIdx) x
          syncLegMargins m p slotIdx curSlot; pure (0 : UInt64)) s1 = .ok rr s' →
      LegStep d m p slotIdx (TriWall d m p) 48 s1 s' := by
    intro s1 pp hAct1 hSp1 ht
    osv ht x s2 hRW ⟨mRW, stRW, slRW⟩ (realizeWinnerPnl_belowSp pf pp x (hSp1.mono (by omega)))
    have h12 : LegStep d m p slotIdx (TriWall d m p) 8 s1 s2 := by
      rcases realizeWinnerPnl_spec f pp x s1 s2 rfl rfl rfl rfl (hSp1.mono (by omega)) hRW with
        ⟨_, c⟩ | ⟨_, _, D2, M2, H2, c, _, hSum, hV, _, hBr⟩
      · exact LegStep.of_ctx' pf hi c (DexPres.refl _) (MktPres.refl _) ⟨rfl, rfl, rfl⟩ rfl rfl mRW stRW slRW
      · have hH : H2.magic = (PortfolioHeader.read s1 p).magic ∧ H2.dex = (PortfolioHeader.read s1 p).dex ∧
            H2.totalLockedMm = (PortfolioHeader.read s1 p).totalLockedMm := by
          rcases hBr with ⟨_, _, _, hHe⟩ | ⟨_, _, hHe⟩ <;> rw [hHe] <;> exact ⟨rfl, rfl, rfl⟩
        have hDP : DexPres (Dex.read s1 d) D2 := by
          refine ⟨?_, ?_, ?_, hV, fun hc => by unfold DexBucketsConserved at hc ⊢; rw [hV]; exact hSum.trans hc⟩ <;>
            rcases hBr with ⟨_, hDe, _, _⟩ | ⟨hDe, _, _⟩ <;> rw [hDe]
        have hMP : MktPres (Market.read s1 m) M2 := by
          rcases hBr with ⟨hle, _, hMe, _⟩ | ⟨_, hMe, _⟩
          · rw [hMe]
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨ha1, ha2, hmf, hDisj, hMf0, hRes⟩ => ?_⟩
            refine ⟨ha1, ha2, hmf, ?_, hMf0, hRes⟩
            rcases hDisj with hR | hF
            · exact Or.inl (by u64_arith)
            · exact Or.inr hF
          · rw [hMe]
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨ha1, ha2, hmf, hDisj, hMf0, hRes⟩ => ?_⟩
            have hm := minU_toNat pp (Market.read s1 m).realizedPool
            refine ⟨ha1, ha2, hmf, ?_, fun hz => ?_, hRes⟩
            · rcases hDisj with hR | hF
              · exact Or.inl (by u64_arith)
              · by_cases hlt : pp.toNat ≤ (Market.read s1 m).realizedPool.toNat
                · exact Or.inr (by u64_arith)
                · exact Or.inl (by u64_arith)
            · have hFr := realizeWinnerPnl_insFronted_of_maxFrontZero pf pp x hz hRW
              rw [c.rm, hMe] at hFr
              dsimp only at hFr ⊢; rw [hFr]; exact hMf0 hz
        exact LegStep.of_ctx' pf hi c hDP hMP hH rfl rfl mRW stRW slRW
    os ht s3 hSetP ⟨rPnl, wPnl⟩ (Leg.read_after_set_posPnl _ _ _ _ f.vl)
    have h13 := h12.trans (LegStep.of_ctx (k := 0) pf hi (Ctx.init.wL f (by decide) (by decide) rPnl wPnl)
      (DexPres.refl _) (MktPres.refl _) rfl rfl (FlatStep.mono hWL (storeU64_belowSp f.vl (by decide) hSetP)))
    pbind' ht _ s4 hSync
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp ht
    have h34 := syncLegMargins_legStep pf hi curSlot (h13.act ▸ hAct1) (h13.st.room_after (need := 40) hSp1) hSync
    exact h13.trans (h34.mono (Nat.le_refl _) hWP)
  unfold settleAndRefreshLeg at h
  pgets h
  by_cases hc : ((Leg.read s (legPtrAt p slotIdx)).side != SIDE_FLAT &&
      decide ((Leg.read s (legPtrAt p slotIdx)).rawBasis > 0)) = true
  · simp only [hc, ↓reduceIte] at h
    pbind' h kS s04 hkK; obtain ⟨_, hs04⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkK; subst s04
    pbind' h _ s05 h4; obtain ⟨_, hs05⟩ := (Leg.get_entryK_ok_iff _ _ _ _).mp h4; subst s05
    have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by unfold POS_SCALE K_SCALE; decide
    have hFinE : ∀ {sa : SvmState} {pp' : UInt64}, LegStep d m p slotIdx (TriWall d m p) 8 s sa →
        (do Leg.set_entryK (legPtrAt p slotIdx) kS
            let x ← realizeWinnerPnl d m p pp'; Leg.set_posPnl (legPtrAt p slotIdx) x
            syncLegMargins m p slotIdx curSlot; pure (0 : UInt64)) sa = .ok rr s' →
        LegStep d m p slotIdx (TriWall d m p) 56 s s' := by
      intro sa pp' h0 hk
      os hk sb hSetK ⟨rK, wK⟩ (Leg.read_after_set_entryK _ _ _ _ f.vl)
      have h0b := h0.trans (LegStep.of_ctx (k := 0) pf hi (Ctx.init.wL f (by decide) (by decide) rK wK)
        (DexPres.refl _) (MktPres.refl _) rfl rfl (FlatStep.mono hWL (storeU64_belowSp f.vl (by decide) hSetK)))
      exact h0b.trans (hTail (h0b.act ▸ hAct) (h0b.st.room_after (need := 48) hSp) hk)
    split at h
    · pbind' h rg s1 hSat
      have h01 := LegStep.of_stepB (W := TriWall d m p) pf hi hSp.2 (mulDiv64Sat_stepB hdPos (hSp.mono (by omega)) hSat)
      pbind' h pn s2 hCred
      have hC_spec := creditSatGain_spec f (Leg.read s (legPtrAt p slotIdx)).posPnl rg pn s1 s2 rfl rfl rfl rfl hCred
      have hc0 := hCred
      unfold creditSatGain at hc0
      pgets hc0
      pbind' hc0 _ sc hSetTP
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hc0
      have h12 := LegStep.of_ctx (W := TriWall d m p) (k := 0) pf hi hC_spec.2.2.2 (DexPres.refl _)
        (MktPres.setTotalPosPnl _ _) rfl rfl
        (FlatStep.mono (fun _ h => Or.inr (Or.inl h)) (storeU64_belowSp pf.vm (by decide) hSetTP))
      exact hFinE (h01.trans h12) h
    · split at h
      · pbind' h loss s1 hCeil
        have h01 := LegStep.of_stepB (W := TriWall d m p) pf hi hSp.2
          (mulDiv64CeilSat_stepB hdPos (hSp.mono (by omega)) hCeil)
        pbind' h x s2 hSfl
        have ⟨hx2, hDP2, hMP2, hPP2, hA2, hO2, hM2, sp2, sl2⟩ :=
          settleFirewallLoss_pres pf hi (Leg.read s (legPtrAt p slotIdx)).posPnl loss (h01.act ▸ hAct) hSfl
        have hNoSf : (x.2 > 0) = false := by simp [hx2]
        simp only [hNoSf, Bool.false_eq_true, ↓reduceIte] at h
        rw [hx2] at h
        exact hFinE (h01.trans ⟨hDP2, hMP2, hPP2, hA2, hO2, hM2, FlatStep.stackStep ⟨hM2, sp2, sl2⟩ 0, sl2⟩) h
      · exact hFinE (LegStep.refl _ _ _ _ _ _ _) h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact (hTail hAct (hSp.mono (by omega)) h).mono (by omega) (fun _ h => h)
theorem applyExecSpread_pres {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    (qty execPrice : UInt64) (clamp : Bool) {s s' : SvmState} (hSp : StackRoom s 16)
    (h : applyExecSpread m pL pS qty execPrice clamp s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PflPres s s' pL ∧ PflPres s s' pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    MemBelowSpOr s s' (QuadWall d m pL pS) ∧ StackStep s s' 16 ∧ s'.slot = s.slot := by
  unfold applyExecSpread at h
  split at h
  · obtain ⟨_, hs'⟩ := (pure_ok_iff _ _ _ _).mp h; subst hs'
    exact ⟨rfl, rfl, PflPres.refl _ _, PflPres.refl _ _, fun _ _ => rfl, fun _ _ => rfl,
      MemBelowBoundOr.refl _ _ _, StackStep.refl _ _, rfl⟩
  · pbind' h markP s0 h1; obtain ⟨hmp, hs0⟩ := (Market.get_markPrice_ok_iff _ _ _ _).mp h1; subst s0; subst markP
    split at h
    · obtain ⟨_, hs'⟩ := (pure_ok_iff _ _ _ _).mp h; subst hs'
      exact ⟨rfl, rfl, PflPres.refl _ _, PflPres.refl _ _, fun _ _ => rfl, fun _ _ => rfl,
        MemBelowBoundOr.refl _ _ _, StackStep.refl _ _, rfl⟩
    · have hBody : ∃ s1, StepOKB s s1 8 ∧
          (do let spread ← mulDiv64Ceil qty (if execPrice > (Market.read s m).markPrice
                then execPrice - (Market.read s m).markPrice
                else (Market.read s m).markPrice - execPrice) POS_SCALE
              if spread > 0 then
                if execPrice > (Market.read s m).markPrice then do
                  let cL ← PortfolioHeader.get_capital pL
                  SolanaM.require (cL ≥ spread) PErr.insufficientFunds
                  PortfolioHeader.set_capital pL (cL - spread)
                  let _ ← PortfolioHeader.add_capital pS spread
                  pure ()
                else do
                  let cS ← PortfolioHeader.get_capital pS
                  SolanaM.require (cS ≥ spread) PErr.insufficientFunds
                  PortfolioHeader.set_capital pS (cS - spread)
                  let _ ← PortfolioHeader.add_capital pL spread
                  pure ()
              else pure ()) s1 = .ok () s' := by
        by_cases hc : clamp = true
        · simp only [hc, ↓reduceIte] at h
          pgets h
          pbind' h _ sc hd; have hStep := (mulDiv64_stepB (hSp.mono (by omega)) hd).2.2
          pbind' h _ sC hr; obtain ⟨_, hsC⟩ := (require_ok_iff _ _ _ _ _).mp hr; subst sC
          exact ⟨sc, hStep, h⟩
        · simp only [Bool.not_eq_true] at hc
          simp only [hc] at h
          exact ⟨s, StepOKB.refl _ _, h⟩
      obtain ⟨s1, hStep1, h⟩ := hBody
      pbind' h spread s2 hSpr
      have hStep12 := hStep1.trans (mulDiv64Ceil_stepB (hStep1.1.room_after (need := 8) (k := 8) hSp) hSpr).2.2
      obtain ⟨hD12, hM12, hHL, hLL⟩ := hStep12.pfl_unchanged qf.pfL hSp.2
      obtain ⟨_, _, hHS, hLS⟩ := hStep12.pfl_unchanged qf.pfS hSp.2
      have hXfer : ∀ {pa pb : Ptr} (qab : QuadFrame d m pa pb) {sa sb : SvmState},
          (do let cA ← PortfolioHeader.get_capital pa
              SolanaM.require (cA ≥ spread) PErr.insufficientFunds
              PortfolioHeader.set_capital pa (cA - spread)
              let _ ← PortfolioHeader.add_capital pb spread; pure ()) sa = .ok () sb →
          Dex.read sb d = Dex.read sa d ∧ Market.read sb m = Market.read sa m ∧
          PflPres sa sb pa ∧ PflPres sa sb pb ∧
          (∀ j : UInt64, j.toNat < 8 → Leg.read sb (legPtrAt pa j) = Leg.read sa (legPtrAt pa j)) ∧
          (∀ j : UInt64, j.toNat < 8 → Leg.read sb (legPtrAt pb j) = Leg.read sa (legPtrAt pb j)) ∧
          FlatStep (QuadWall d m pa pb) sa sb := by
        intro pa pb qab sa sb hx
        have hpa : SpanValid pa PortfolioHeader.size := qab.pfL.vp.mono (by decide)
        have hpb : SpanValid pb PortfolioHeader.size := qab.pfS.vp.mono (by decide)
        pgets hx
        os hx sc h3 ⟨r3, w3⟩ (PortfolioHeader.read_after_set_capital _ _ _ _ hpa)
        os hx sd h4 ⟨r4, _, _, _, w4⟩ (PortfolioHeader.read_after_add_capital _ _ _ _ _ hpb)
        obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hx
        obtain ⟨d3, m3, hb3, la3, lb3⟩ := hdr_write_frame qab (by decide) w3
        obtain ⟨d4, m4, ha4, lb4, la4⟩ := hdr_write_frame qab.swap (by decide) w4
        rw [hb3] at r4
        have lA : ∀ j : UInt64, j.toNat < 8 → Leg.read sb (legPtrAt pa j) = Leg.read sa (legPtrAt pa j) :=
          fun j hj => (la4 j hj).trans (la3 j hj)
        have lB : ∀ j : UInt64, j.toNat < 8 → Leg.read sb (legPtrAt pb j) = Leg.read sa (legPtrAt pb j) :=
          fun j hj => (lb4 j hj).trans (lb3 j hj)
        refine ⟨d4.trans d3, m4.trans m3, PflPres.of_capital (ha4.trans r3) lA, PflPres.of_capital r4 lB, lA, lB,
          FlatStep.trans (FlatStep.mono (fun _ hx => ?_) (storeU64_belowSp hpa (by decide) h3))
            (FlatStep.mono (fun _ hx => ?_) (addU64AtErr_belowSp hpb (by decide) h4))⟩
        · exact QuadWall.inSpan_to_quadL (Or.inr (Or.inr (inSpan_hdr_pfl hx)))
        · exact QuadWall.inSpan_to_quadS (Or.inr (Or.inr (inSpan_hdr_pfl hx)))
      obtain ⟨hD, hM, hPL, hPS, hLL', hLS', hF⟩ : Dex.read s' d = Dex.read s2 d ∧ Market.read s' m = Market.read s2 m ∧
          PflPres s2 s' pL ∧ PflPres s2 s' pS ∧
          (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s2 (legPtrAt pL j)) ∧
          (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s2 (legPtrAt pS j)) ∧
          FlatStep (QuadWall d m pL pS) s2 s' := by
        split at h
        · split at h
          · exact hXfer qf h
          · have ⟨hD, hM, hPS, hPL, hLS, hLL, hF⟩ := hXfer qf.swap h
            exact ⟨hD, hM, hPL, hPS, hLL, hLS, FlatStep.mono (fun _ => QuadWall_symm) hF⟩
        · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
          exact ⟨rfl, rfl, PflPres.refl _ _, PflPres.refl _ _, fun _ _ => rfl, fun _ _ => rfl, FlatStep.refl _ _⟩
      exact ⟨hD.trans hD12, hM.trans hM12, (PflPres.of_reads hHL hLL).trans hPL, (PflPres.of_reads hHS hLS).trans hPS,
        fun j hj => (hLL' j hj).trans (hLL j hj), fun j hj => (hLS' j hj).trans (hLS j hj),
        hStep12.weaken.trans_same hF.1 hStep12.1.2, hStep12.1.trans (hF.stackStep 0), hF.2.2.trans hStep12.2.2⟩
theorem creditTradeFee_pres {d m p : Ptr} (pf : PFrame d m p) (totalFee : UInt64)
    {s s' : SvmState} (h : creditTradeFee d m totalFee s = .ok () s') :
    DexPres (Dex.read s d) (Dex.read s' d) ∧
    MktPres (Market.read s m) (Market.read s' m) ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PflPres s s' p ∧ MemBelowSpOr s s' (DexMktWall d m) ∧
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have f0 := pf.leg (by decide : (0 : UInt64).toNat < 8)
  unfold creditTradeFee at h
  pbind' h _ s1 h1
  obtain ⟨r1, _, h1Nat, h1Le, w1⟩ := Dex.read_after_sub_totalCapital _ _ _ _ _ _ f0.vd h1
  have f1 := subU64At_belowSp pf.vd (by decide) h1
  pbind' h _ s2 h2
  obtain ⟨r2, _, _, _, w2⟩ := Market.read_after_add_rewardAccrued _ _ _ _ _ f0.vm h2
  have f2 := addU64AtErr_belowSp pf.vm (by decide) h2
  pbind' h _ s3 h3
  obtain ⟨r3, _, h3Nat, h3No, w3⟩ := Dex.read_after_add_totalRewards _ _ _ _ _ f0.vd h3
  have f3 := addU64AtErr_belowSp pf.vd (by decide) h3
  obtain ⟨_, hs3⟩ := (pure_ok_iff _ _ _ _).mp h; subst hs3
  have c1 : Ctx s s1 d m p (legPtrAt p 0) { Dex.read s d with totalCapital := (Dex.read s d).totalCapital - totalFee }
      (Market.read s m) (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)) :=
    Ctx.init.wD f0 (by decide) (by decide) r1 w1
  rw [c1.rm] at r2
  have c2 := c1.wM f0 (by decide) (by decide) r2 w2
  rw [c2.rd] at r3 h3Nat h3No
  dsimp only at r3 h3Nat h3No
  have c3 := c2.wD f0 (by decide) (by decide) r3 w3
  have hDP : DexPres (Dex.read s d) (Dex.read s' d) := by
    rw [c3.rd]
    refine ⟨rfl, rfl, rfl, rfl, fun hc => ?_⟩
    unfold DexBucketsConserved at hc ⊢; dsimp only
    rw [u64_sub_toNat h1Le, u64_add_toNat h3No]; omega
  have hMP : MktPres (Market.read s m) (Market.read s' m) := by
    rw [c3.rm]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  have hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
    intro j hj
    have fj := pf.leg hj
    have hLeg1 := Leg.read_eq_of_structMemWrites fj.vl f0.vd (by decide) (spansDisjoint_symm fj.dl) w1
    have hLeg2 := Leg.read_eq_of_structMemWrites fj.vl f0.vm (by decide) (spansDisjoint_symm fj.ml) w2
    have hLeg3 := Leg.read_eq_of_structMemWrites fj.vl f0.vd (by decide) (spansDisjoint_symm fj.dl) w3
    exact hLeg3.trans (hLeg2.trans hLeg1)
  exact ⟨hDP, hMP, c3.rh, hLegs, PflPres.of_reads c3.rh hLegs, FlatStep.trans (FlatStep.mono (fun _ => Or.inl) f1)
    (FlatStep.trans (FlatStep.mono (fun _ => Or.inr) f2) (FlatStep.mono (fun _ => Or.inl) f3))⟩
/-- Writes confined to the market and portfolio leave the `Dex` record unchanged. -/
private theorem dex_eq_of_mktPfl {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : MemBelowSpOr s s' (MktPflWall m p)) :
    Dex.read s' d = Dex.read s d :=
  Dex.read_eq_of_mem_agree pf.vd (h.read_eq_of_disj pf.vd pf.vd.1 hHi (fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dm) hx)
      (not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx)))
theorem creditLegRaw_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (targetSide : UInt8) (rawAdd curSlot : UInt64)
    {s s' : SvmState} (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0) (hSp : StackRoom s 40)
    (h : creditLegRaw m p slotIdx targetSide rawAdd curSlot s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ MktPres (Market.read s m) (Market.read s' m) ∧ PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s s' (MktPflWall m p) ∧
    StackStep s s' 40 ∧ s'.slot = s.slot := by
  have f := pf.leg hi
  have hWL : ∀ x, inSpan (legPtrAt p slotIdx) Leg.size x → MktPflWall m p x :=
    fun _ hx => Or.inr (legPtrAt_inSpan_pfl pf hi hx)
  unfold creditLegRaw at h
  pgets h
  have hPre : ∃ s2, LegStep d m p slotIdx (MktPflWall m p) 0 s s2 ∧
      (do let _ ← Leg.add_rawBasis (legPtrAt p slotIdx) rawAdd; syncLegMargins m p slotIdx curSlot) s2 = .ok () s' := by
    split at h
    · pbind' h _ sA ha
      obtain ⟨rA, wA⟩ := Leg.read_after_set_side _ _ _ _ f.vl ha
      pgets h
      os h sB hb ⟨rB, wB⟩ (Leg.read_after_set_entryK _ _ _ _ f.vl)
      os h sC hc ⟨rC, _, _, _, wC⟩ (Market.read_after_add_activeLegs _ _ _ _ _ f.vm)
      have cA := (Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)).wL f
        (by decide) (by decide) rA wA
      rw [cA.rl] at rB
      have cB := cA.wL f (by decide) (by decide) rB wB
      rw [cB.rm] at rC
      refine ⟨sC, LegStep.of_ctx pf hi (cB.wM f (by decide) (by decide) rC wC) (DexPres.refl _)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩ rfl rfl ?_, h⟩
      exact FlatStep.trans (FlatStep.mono hWL (storeU8_belowSp f.vl (by decide) ha))
        (FlatStep.trans (FlatStep.mono hWL (storeU64_belowSp f.vl (by decide) hb))
          (FlatStep.mono (fun _ => Or.inl) (addU64AtErr_belowSp pf.vm (by decide) hc)))
    · exact ⟨s, LegStep.refl _ _ _ _ _ _ _, h⟩
  obtain ⟨s2, h02, h⟩ := hPre
  os h s3 hAdd ⟨rAdd, _, _, _, wAdd⟩ (Leg.read_after_add_rawBasis _ _ _ _ _ f.vl)
  have h03 := h02.trans (LegStep.of_ctx (k := 0) pf hi (Ctx.init.wL f (by decide) (by decide) rAdd wAdd)
    (DexPres.refl _) (MktPres.refl _) rfl rfl (FlatStep.mono hWL (addU64AtErr_belowSp f.vl (by decide) hAdd)))
  have hSync := syncLegMargins_legStep pf hi curSlot (h03.act ▸ hAct)
    (h03.st.room_after (need := 40) hSp) h
  have H := h03.trans (hSync.mono (Nat.le_refl _) (fun _ => Or.inr))
  exact ⟨dex_eq_of_mktPfl pf hSp.2 H.mem, H.mt, H.pp, H.act, H.oth, H.mem, H.st, H.sl⟩
theorem debitLegRaw_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (rawSub curSlot : UInt64)
    {s s' : SvmState} (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0) (hSp : StackRoom s 40)
    (h : debitLegRaw m p slotIdx rawSub curSlot s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ MktPres (Market.read s m) (Market.read s' m) ∧ PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s s' (MktPflWall m p) ∧
    StackStep s s' 40 ∧ s'.slot = s.slot := by
  have f := pf.leg hi
  have hWL : ∀ x, inSpan (legPtrAt p slotIdx) Leg.size x → MktPflWall m p x :=
    fun _ hx => Or.inr (legPtrAt_inSpan_pfl pf hi hx)
  unfold debitLegRaw at h
  pgets h
  os h s1 hSet ⟨r1, w1⟩ (Leg.read_after_set_rawBasis _ _ _ _ f.vl)
  have h01 := LegStep.of_ctx (k := 0) pf hi (Ctx.init.wL f (by decide) (by decide) r1 w1) (DexPres.refl _)
    (MktPres.refl _) rfl rfl (FlatStep.mono hWL (storeU64_belowSp f.vl (by decide) hSet))
  have hFlat : ∃ s2, LegStep d m p slotIdx (MktPflWall m p) 0 s1 s2 ∧
      syncLegMargins m p slotIdx curSlot s2 = .ok () s' := by
    split at h
    · pbind' h _ sA ha
      obtain ⟨rA, wA⟩ := Leg.read_after_set_side _ _ _ _ f.vl ha
      os h sB hb ⟨rB, _, _, _, wB⟩ (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm)
      have cA := (Ctx.init (s := s1) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)).wL f
        (by decide) (by decide) rA wA
      rw [cA.rm] at rB
      refine ⟨sB, LegStep.of_ctx pf hi (cA.wM f (by decide) (by decide) rB wB) (DexPres.refl _)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩ rfl rfl ?_, h⟩
      exact FlatStep.trans (FlatStep.mono hWL (storeU8_belowSp f.vl (by decide) ha))
        (FlatStep.mono (fun _ => Or.inl) (subU64At_belowSp pf.vm (by decide) hb))
    · exact ⟨s1, LegStep.refl _ _ _ _ _ _ _, h⟩
  obtain ⟨s2, h12, hSync⟩ := hFlat
  have h02 := h01.trans h12
  have h2' := syncLegMargins_legStep pf hi curSlot (h02.act ▸ hAct)
    (h02.st.room_after (need := 40) hSp) hSync
  have H := h02.trans (h2'.mono (Nat.le_refl _) (fun _ => Or.inr))
  exact ⟨dex_eq_of_mktPfl pf hSp.2 H.mem, H.mt, H.pp, H.act, H.oth, H.mem, H.st, H.sl⟩
/-! ### 4. Composite Core Kernels (`bilateralReduceCore`, `tradeCore`, `tradeNettedCore`) & H2b Netted IM -/
private theorem MemBelowBoundOr.quad_unchanged {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {bound : Nat} {s s' : SvmState} (hHi : bound ≤ STACK_MEM_HI.toNat)
    (h : MemBelowBoundOr bound s s' (fun _ => False)) :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' pL = PortfolioHeader.read s pL ∧
    PortfolioHeader.read s' pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    PflPres s s' pL ∧ PflPres s s' pS := by
  have hm := memBelowBound_toMemStackOr hHi h
  have clean {base width : Ptr} (hv : SpanValid base width) : AccMemUnchanged s s' base width :=
    hm.accMemUnchanged hv (fun _ _ => id)
  have hD := Dex.read_eq_of_mem_agree qf.pfL.vd (clean qf.pfL.vd)
  have hM := Market.read_eq_of_mem_agree qf.pfL.vm (clean qf.pfL.vm)
  obtain ⟨hHL, hLL⟩ := pfl_reads_of_unchanged qf.pfL.vp (clean qf.pfL.vp)
  obtain ⟨hHS, hLS⟩ := pfl_reads_of_unchanged qf.pfS.vp (clean qf.pfS.vp)
  exact ⟨hD, hM, hHL, hHS, hLL, hLS, PflPres.of_reads hHL hLL, PflPres.of_reads hHS hLS⟩
private theorem StepOKB.quad_unchanged {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} {k : Nat} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : StepOKB s s' k) :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' pL = PortfolioHeader.read s pL ∧
    PortfolioHeader.read s' pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    PflPres s s' pL ∧ PflPres s s' pS :=
  MemBelowBoundOr.quad_unchanged qf hHi h.2.1
/-! #### Bundled quad-step frames (`TQ` / `TQA`) for `tradeCore` / `tradeNettedCore` -/
/-- Every active leg of `p` stays active from `s` to `s'`. -/
private def LegsActKeep (p : Ptr) (s s' : SvmState) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active ≠ 0 →
    (Leg.read s' (legPtrAt p j)).active ≠ 0
private theorem LegsActKeep.of_eq {p : Ptr} {s s' : SvmState}
    (h : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    LegsActKeep p s s' := fun j hj hA => by rwa [h j hj]
private theorem LegsActKeep.of_slot {p : Ptr} {s s' : SvmState} {i : UInt64}
    (hA : (Leg.read s' (legPtrAt p i)).active ≠ 0 ∨
      (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active)
    (hO : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    LegsActKeep p s s' := fun j hj hAct => by
  by_cases hji : j = i
  · subst hji
    exact hA.elim id fun hEq => hEq ▸ hAct
  · rwa [hO j hj hji]
private theorem stackStep_of_sp {s s' : SvmState} {k : Nat} (h : s'.stackSp = s.stackSp) :
    StackStep s s' k :=
  ⟨h ▸ Nat.sub_le _ _, h ▸ Nat.le_refl _⟩
/-- Frame of a `tradeCore` / `tradeNettedCore` sub-run on the quad `d m pL pS`: record preservation,
writes only below `b` or inside the four accounts, at most `k` stack bytes, and an unchanged slot. -/
private structure TQ (d m pL pS : Ptr) (b : Nat) (s s' : SvmState) (k : Nat) : Prop where
  dex : DexPres (Dex.read s d) (Dex.read s' d)
  mkt : MktPres (Market.read s m) (Market.read s' m)
  pl : PflPres s s' pL
  ps : PflPres s s' pS
  mem : MemBelowBoundOr b s s' (QuadWall d m pL pS)
  st : StackStep s s' k
  slot : s'.slot = s.slot
/-- A `TQ` below the entry stack pointer that also keeps every active leg of both portfolios active. -/
private structure TQA (d m pL pS : Ptr) (s s' : SvmState) (k : Nat) : Prop
    extends TQ d m pL pS s.stackSp.toNat s s' k where
  actL : LegsActKeep pL s s'
  actS : LegsActKeep pS s s'
section TQLemmas
variable {d m pL pS : Ptr} {b : Nat} {s s' s1 s2 s3 : SvmState} {k k1 k2 : Nat}
private theorem TQ.refl (b : Nat) (s : SvmState) (k : Nat) : TQ d m pL pS b s s k :=
  ⟨DexPres.refl _, MktPres.refl _, PflPres.refl _ _, PflPres.refl _ _, MemBelowBoundOr.refl _ _ _,
    StackStep.refl _ _, rfl⟩
private theorem TQ.trans (q1 : TQ d m pL pS b s1 s2 k1) (q2 : TQ d m pL pS b s2 s3 k2) :
    TQ d m pL pS b s1 s3 (k1 + k2) :=
  ⟨q1.dex.trans q2.dex, q1.mkt.trans q2.mkt, q1.pl.trans q2.pl, q1.ps.trans q2.ps,
    q1.mem.trans_same q2.mem, q1.st.trans q2.st, q2.slot.trans q1.slot⟩
private theorem TQ.mono {b' k' : Nat} (q : TQ d m pL pS b s s' k) (hb : b ≤ b') (hk : k ≤ k') :
    TQ d m pL pS b' s s' k' :=
  { q with mem := q.mem.mono_bound hb, st := KernelSpecs.stackStep_mono q.st hk }
private theorem TQ.swap (q : TQ d m pL pS b s s' k) : TQ d m pS pL b s s' k :=
  { q with pl := q.ps, ps := q.pl, mem := q.mem.weaken (Nat.le_refl _) fun _ => QuadWall_symm }
/-- Chain a run framed below its own entry stack pointer onto a run framed below `s1.stackSp`. -/
private theorem TQ.cat (q1 : TQ d m pL pS s1.stackSp.toNat s1 s2 k1)
    (q2 : TQ d m pL pS s2.stackSp.toNat s2 s3 k2) : TQ d m pL pS s1.stackSp.toNat s1 s3 (k1 + k2) :=
  q1.trans (q2.mono q1.st.2 (Nat.le_refl _))
private theorem TQ.room {n need : Nat} (q : TQ d m pL pS b s s' k) (hSp : StackRoom s n)
    (hn : need + k ≤ n) : StackRoom s' need :=
  q.st.room_after (hSp.mono hn)
private theorem TQ.hi {n : Nat} (q : TQ d m pL pS b s s' k) (hSp : StackRoom s n) :
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
  Nat.le_trans q.st.2 hSp.2
/-- Extend a run from `s1` by one sub-run whose stack room is discharged from `s1`'s. -/
private theorem TQ.step {n need : Nat} (q : TQ d m pL pS s1.stackSp.toNat s1 s2 k1)
    (hSp : StackRoom s1 n) (hn : need + k1 ≤ n)
    (f : StackRoom s2 need → TQ d m pL pS s2.stackSp.toNat s2 s3 k2) :
    TQ d m pL pS s1.stackSp.toNat s1 s3 (k1 + k2) :=
  q.cat (f (q.room hSp hn))
/-- A stack-only sub-run (writes below `b ≤ STACK_MEM_HI`) leaves the whole quad unchanged. -/
private theorem TQ.ofStack (qf : QuadFrame d m pL pS) (hB : b ≤ STACK_MEM_HI.toNat)
    (hM : MemBelowBoundOr b s s' (fun _ => False)) (hSt : StackStep s s' k) (hSl : s'.slot = s.slot) :
    TQ d m pL pS b s s' k :=
  have ⟨hD, hMk, _, _, _, _, hPL, hPS⟩ := MemBelowBoundOr.quad_unchanged qf hB hM
  ⟨hD ▸ DexPres.refl _, hMk ▸ MktPres.refl _, hPL, hPS, hM.weaken (Nat.le_refl _) fun _ h => h.elim,
    hSt, hSl⟩
/-- Lift a sub-run confined to `d`, `m` and `pL`; also returns that `pS` is untouched. -/
private theorem TQ.ofL (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hD : DexPres (Dex.read s d) (Dex.read s' d)) (hM : MktPres (Market.read s m) (Market.read s' m))
    (hP : PflPres s s' pL) (hMem : MemBelowSpOr s s' (TriWall d m pL)) (hSt : StackStep s s' k)
    (hSl : s'.slot = s.slot) :
    TQ d m pL pS s.stackSp.toNat s s' k ∧ LegsActKeep pS s s' ∧
      ∀ slot, PortImOk s pS slot → PortImOk s' pS slot :=
  have ⟨_, hLS, hPS, hIm⟩ := pfl_unchanged_of_memBelowSpOr qf hHi hMem
  ⟨⟨hD, hM, hP, hPS, hMem.weaken (Nat.le_refl _) fun _ => QuadWall.inSpan_to_quadL, hSt, hSl⟩,
    .of_eq hLS, hIm⟩
/-- Lift a sub-run writing only `pL`'s account (with unchanged stack pointer). -/
private theorem TQ.ofP (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hP : PflPres s s' pL) (hMem : MemBelowSpOr s s' (inSpan pL PflOff.size))
    (hSp : s'.stackSp = s.stackSp) (hSl : s'.slot = s.slot) :
    TQ d m pL pS s.stackSp.toNat s s' 0 ∧ LegsActKeep pS s s' ∧
      ∀ slot, PortImOk s pS slot → PortImOk s' pS slot :=
  have hD := Dex.read_eq_of_mem_agree qf.pfL.vd (hMem.read_eq_of_disj qf.pfL.vd qf.pfL.vd.1 hHi
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfL.dp) hx hm)
  have hM := Market.read_eq_of_mem_agree qf.pfL.vm (hMem.read_eq_of_disj qf.pfL.vm qf.pfL.vm.1 hHi
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfL.mp) hx hm)
  TQ.ofL qf hHi (hD ▸ DexPres.refl _) (hM ▸ MktPres.refl _) hP
    (hMem.weaken (Nat.le_refl _) fun _ h => Or.inr (Or.inr h)) (stackStep_of_sp hSp) hSl
private theorem TQA.refl (s : SvmState) (k : Nat) : TQA d m pL pS s s k :=
  ⟨TQ.refl _ _ _, fun _ _ h => h, fun _ _ h => h⟩
private theorem TQA.trans (q1 : TQA d m pL pS s1 s2 k1) (q2 : TQA d m pL pS s2 s3 k2) :
    TQA d m pL pS s1 s3 (k1 + k2) :=
  ⟨q1.cat q2.toTQ, fun j hj h => q2.actL j hj (q1.actL j hj h), fun j hj h => q2.actS j hj (q1.actS j hj h)⟩
private theorem TQA.swap (q : TQA d m pL pS s s' k) : TQA d m pS pL s s' k :=
  ⟨q.toTQ.swap, q.actS, q.actL⟩
/-- Extend an active-preserving run from `s1` by one sub-run, discharging its stack room. -/
private theorem TQA.step {n need : Nat} (q : TQA d m pL pS s1 s2 k1) (hSp : StackRoom s1 n)
    (hn : need + k1 ≤ n) (f : StackRoom s2 need → TQA d m pL pS s2 s3 k2) :
    TQA d m pL pS s1 s3 (k1 + k2) :=
  q.trans (f (q.room hSp hn))
private theorem TQA.ofStepOKB (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : StepOKB s s' k) : TQA d m pL pS s s' k :=
  have ⟨hD, hM, _, _, hLL, hLS, hPL, hPS⟩ := h.quad_unchanged qf hHi
  ⟨⟨hD ▸ DexPres.refl _, hM ▸ MktPres.refl _, hPL, hPS, h.weaken, h.1, h.2.2⟩, .of_eq hLL, .of_eq hLS⟩
/-- Lift a sub-run confined to `d`, `m` and `pL` keeping `pL`'s active legs active. -/
private theorem TQA.ofL (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hD : DexPres (Dex.read s d) (Dex.read s' d)) (hM : MktPres (Market.read s m) (Market.read s' m))
    (hP : PflPres s s' pL) (hA : LegsActKeep pL s s') (hMem : MemBelowSpOr s s' (TriWall d m pL))
    (hSt : StackStep s s' k) (hSl : s'.slot = s.slot) : TQA d m pL pS s s' k :=
  have q := TQ.ofL qf hHi hD hM hP hMem hSt hSl
  ⟨q.1, hA, q.2.1⟩
private theorem TQA.settle (qf : QuadFrame d m pL pS) {i cur rr : UInt64} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt pL i)).active ≠ 0) (hR : StackRoom s 56)
    (h : settleAndRefreshLeg d m pL i cur false s = .ok rr s') : TQA d m pL pS s s' 56 :=
  have ⟨hD, hM, hP, hA, hO, hMem, hSt, hSl⟩ := settleAndRefreshLeg_pres qf.pfL hi cur hAct hR h
  .ofL qf hR.2 hD hM hP (.of_slot (.inr hA) hO) hMem hSt hSl
private theorem TQA.credit (qf : QuadFrame d m pL pS) {i raw cur : UInt64} {side : UInt8} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt pL i)).active ≠ 0) (hR : StackRoom s 40)
    (h : creditLegRaw m pL i side raw cur s = .ok () s') : TQA d m pL pS s s' 40 :=
  have ⟨hD, hM, hP, hA, hO, hMem, hSt, hSl⟩ := creditLegRaw_pres qf.pfL hi side raw cur hAct hR h
  .ofL qf hR.2 (hD ▸ DexPres.refl _) hM hP (.of_slot (.inr hA) hO)
    (hMem.weaken (Nat.le_refl _) fun _ => Or.inr) hSt hSl
private theorem TQA.debit (qf : QuadFrame d m pL pS) {i raw cur : UInt64} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt pL i)).active ≠ 0) (hR : StackRoom s 40)
    (h : debitLegRaw m pL i raw cur s = .ok () s') : TQA d m pL pS s s' 40 :=
  have ⟨hD, hM, hP, hA, hO, hMem, hSt, hSl⟩ := debitLegRaw_pres qf.pfL hi raw cur hAct hR h
  .ofL qf hR.2 (hD ▸ DexPres.refl _) hM hP (.of_slot (.inr hA) hO)
    (hMem.weaken (Nat.le_refl _) fun _ => Or.inr) hSt hSl
private theorem TQA.alloc (qf : QuadFrame d m pL pS) {key : Ptr} {mid i : UInt64}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : findOrAllocLegSlot pL key mid s = .ok i s') :
    i.toNat < 8 ∧ (Leg.read s' (legPtrAt pL i)).active ≠ 0 ∧ TQA d m pL pS s s' 0 :=
  have ⟨hi, hA, _, hO, hP, hMem, hSp, hSl⟩ := findOrAllocLegSlot_pres qf.pfL key mid h
  have q := TQ.ofP qf hHi hP hMem hSp hSl
  ⟨hi, hA, q.1, .of_slot (.inl hA) hO, q.2.1⟩
private theorem TQ.free (qf : QuadFrame d m pL pS) {i : UInt64} (hi : i.toNat < 8) (hR : StackRoom s 0)
    (h : freeLegIfEmpty pL i s = .ok () s') :
    TQ d m pL pS s.stackSp.toNat s s' 0 ∧ ∀ slot, PortImOk s pS slot → PortImOk s' pS slot :=
  have ⟨_, _, _, _, hP, hMem, hSp, hSl⟩ := freeLegIfEmpty_pres qf.pfL hi h
  have q := TQ.ofP qf hR.2 hP hMem hSp hSl
  ⟨q.1, q.2.2⟩
private theorem TQA.spread (qf : QuadFrame d m pL pS) {qty px : UInt64} {clamp : Bool} (hR : StackRoom s 16)
    (h : applyExecSpread m pL pS qty px clamp s = .ok () s') : TQA d m pL pS s s' 16 :=
  have ⟨hD, hM, hPL, hPS, hLL, hLS, hMem, hSt, hSl⟩ := applyExecSpread_pres qf qty px clamp hR h
  ⟨⟨hD ▸ DexPres.refl _, hM ▸ MktPres.refl _, hPL, hPS, hMem, hSt, hSl⟩, .of_eq hLL, .of_eq hLS⟩
private theorem TQA.fee (qf : QuadFrame d m pL pS) {fee : UInt64}
    (h : creditTradeFee d m fee s = .ok () s') : TQA d m pL pS s s' 0 :=
  have ⟨hD, hM, _, hLL, hPL, hMem, hSp, hSl⟩ := creditTradeFee_pres qf.pfL fee h
  have ⟨_, _, _, hLS, hPS, _, _, _⟩ := creditTradeFee_pres qf.pfS fee h
  ⟨⟨hD, hM, hPL, hPS, hMem.weaken (Nat.le_refl _) fun _ h => h.elim Or.inl fun h => Or.inr (Or.inl h),
    stackStep_of_sp hSp, hSl⟩, .of_eq hLL, .of_eq hLS⟩
end TQLemmas
private theorem mktWriteTradeStats_pres {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {oiL oiS rL rS adlL adlS : UInt64} (hL : adlL ≤ ADL_ONE) (hS : adlS ≤ ADL_ONE)
    {s s'' : SvmState} {k : SolanaM Unit} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      Market.set_oiLong m oiL
      Market.set_oiShort m oiS
      Market.set_rawBasisLong m rL
      Market.set_rawBasisShort m rS
      Market.set_adlLong m adlL
      Market.set_adlShort m adlS
      k) s = .ok () s'') :
    ∃ s', (TQA d m pL pS s s' 0 ∧ Dex.read s' d = Dex.read s d ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j))) ∧
      k s' = .ok () s'' := by
  have f0L := qf.pfL.leg (by decide : (0 : UInt64).toNat < 8)
  have f0S := qf.pfS.leg (by decide : (0 : UInt64).toNat < 8)
  pbind' h _ s1 h1; obtain ⟨r1, w1⟩ := Market.read_after_set_oiLong _ _ _ _ f0L.vm h1; have ⟨m1, sp1, sl1⟩ := storeU64_belowSp qf.pfL.vm (by decide) h1
  pbind' h _ s2 h2; obtain ⟨r2, w2⟩ := Market.read_after_set_oiShort _ _ _ _ f0L.vm h2; have ⟨m2, sp2, sl2⟩ := storeU64_belowSp qf.pfL.vm (by decide) h2
  pbind' h _ s3 h3; obtain ⟨r3, w3⟩ := Market.read_after_set_rawBasisLong _ _ _ _ f0L.vm h3; have ⟨m3, sp3, sl3⟩ := storeU64_belowSp qf.pfL.vm (by decide) h3
  pbind' h _ s4 h4; obtain ⟨r4, w4⟩ := Market.read_after_set_rawBasisShort _ _ _ _ f0L.vm h4; have ⟨m4, sp4, sl4⟩ := storeU64_belowSp qf.pfL.vm (by decide) h4
  pbind' h _ s5 h5; obtain ⟨r5, w5⟩ := Market.read_after_set_adlLong _ _ _ _ f0L.vm h5; have ⟨m5, sp5, sl5⟩ := storeU64_belowSp qf.pfL.vm (by decide) h5
  os h s' h6 ⟨r6, w6⟩ (Market.read_after_set_adlShort _ _ _ _ f0L.vm)
  have ⟨m6, sp6, sl6⟩ := storeU64_belowSp qf.pfL.vm (by decide) h6
  have cL1 := Ctx.init.wM f0L (by decide) (by decide) r1 w1
  rw [cL1.rm] at r2; have cL2 := cL1.wM f0L (by decide) (by decide) r2 w2
  rw [cL2.rm] at r3; have cL3 := cL2.wM f0L (by decide) (by decide) r3 w3
  rw [cL3.rm] at r4; have cL4 := cL3.wM f0L (by decide) (by decide) r4 w4
  rw [cL4.rm] at r5; have cL5 := cL4.wM f0L (by decide) (by decide) r5 w5
  rw [cL5.rm] at r6; have cL6 := cL5.wM f0L (by decide) (by decide) r6 w6
  have hMemMkt : MemBelowSpOr s s' (inSpan m Market.size) :=
    m1.trans_same (m2.trans_same (m3.trans_same (m4.trans_same (m5.trans_same m6
      (by rw [sp5]; exact Nat.le_refl _)) (by rw [sp4]; exact Nat.le_refl _))
      (by rw [sp3]; exact Nat.le_refl _)) (by rw [sp2]; exact Nat.le_refl _))
      (by rw [sp1]; exact Nat.le_refl _)
  have ⟨_, hLegsS, hPflS, _⟩ := pfl_unchanged_of_memBelowSpOr qf hHi
    (hMemMkt.weaken (Nat.le_refl _) (fun _ hm => Or.inr (Or.inl hm)))
  have ⟨_, hLegsL, hPflL, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hHi
    (hMemMkt.weaken (Nat.le_refl _) (fun _ hm => Or.inr (Or.inl hm)))
  have hMP : MktPres (Market.read s m) (Market.read s' m) := by
    rw [cL6.rm]
    unfold MktPres mktFrozenFields MktGlobalInv; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨_, _, hmf, hDisj, hMf0, hRes⟩ => ⟨hL, hS, hmf, hDisj, hMf0, hRes⟩⟩
  exact ⟨s', ⟨⟨⟨cL6.rd ▸ DexPres.refl _, hMP, hPflL, hPflS,
    hMemMkt.weaken (Nat.le_refl _) fun _ h => Or.inr (Or.inl h),
    stackStep_of_sp (sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))))),
    sl6.trans (sl5.trans (sl4.trans (sl3.trans (sl2.trans sl1))))⟩, .of_eq hLegsL, .of_eq hLegsS⟩,
    cL6.rd, hLegsL, hLegsS⟩, h⟩
theorem bilateralReduceCore_pres {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {slotL slotS : UInt64} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (qty redL redS curSlot : UInt64) (reqPos : Bool)
    {s s' : SvmState}
    (hActL : (Leg.read s (legPtrAt pL slotL)).active ≠ 0)
    (hActS : (Leg.read s (legPtrAt pS slotS)).active ≠ 0)
    (hSp : StackRoom s 112)
    (h : bilateralReduceCore m pL pS slotL slotS qty redL redS curSlot reqPos s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧
    MktPres (Market.read s m) (Market.read s' m) ∧
    PflPres s s' pL ∧ PflPres s s' pS ∧
    (Leg.read s' (legPtrAt pL slotL)).active = (Leg.read s (legPtrAt pL slotL)).active ∧
    (Leg.read s' (legPtrAt pS slotS)).active = (Leg.read s (legPtrAt pS slotS)).active ∧
    MemBelowSpOr s s' (QuadWall d m pL pS) ∧
    StackStep s s' 112 ∧ s'.slot = s.slot := by
  unfold bilateralReduceCore at h
  pgets h
  os h s10 hAdlL ⟨hAdlLB, hStL⟩ (deriveAdlU64_stepB (hSp.mono (by omega)))
  os h s11 hAdlS ⟨hAdlSB, hStS⟩ (deriveAdlU64_stepB (hStL.1.room_after (need := 8) (hSp.mono (by omega))))
  have hSt11 := hStL.trans hStS
  have hR := hSt11.1.room_after (need := 16) (hSp.mono (by omega))
  obtain ⟨s12, hSt12, h⟩ : ∃ s12, StepOKB s s12 32 ∧ (_ : SolanaM Unit) s12 = .ok () s' := by
    split at h
    · dsimp only at h
      obtain ⟨sA, hStA, h⟩ : ∃ sA, StepOKB s11 sA 8 ∧ (_ : SolanaM Unit) sA = .ok () s' := by
        split at h
        · pbind' h _ sA hCap
          pgets h
          exact ⟨sA, legCloseCap_stepB (hR.mono (by omega)) hCap, h⟩
        · exact ⟨s11, StepOKB.refl _ _, h⟩
      split at h
      · pbind' h _ sB hCap
        pgets h
        have hStB := legCloseCap_stepB (hStA.1.room_after hR) hCap
        exact ⟨sB, ((hSt11.trans hStA).trans hStB).mono (by omega), h⟩
      · exact ⟨sA, (hSt11.trans hStA).mono (by omega), h⟩
    · exact ⟨s11, hSt11.mono (by omega), h⟩
  obtain ⟨s18, ⟨q18, hD18, hLL18, hLS18⟩, h⟩ :=
    mktWriteTradeStats_pres qf hAdlLB hAdlSB (Nat.le_trans hSt12.1.2 hSp.2) h
  have ⟨hD12, _, _, _, hLL12, hLS12, _, _⟩ := hSt12.quad_unchanged qf hSp.2
  have q0 := (TQA.ofStepOKB qf hSp.2 hSt12).trans q18
  pbind' h _ s19 hDebL
  have hAL := q0.actL _ hiL hActL
  have ⟨hD19, _, _, hAL19, _, hML19, _, _⟩ :=
    debitLegRaw_pres qf.pfL hiL redL curSlot hAL (q0.room hSp (by omega)) hDebL
  have q19 := q0.step hSp (by omega) (TQA.debit qf hiL hAL · hDebL)
  have ⟨_, hLS19, _, _⟩ :=
    pfl_unchanged_of_memBelowSpOr qf (q0.hi hSp) (hML19.weaken (Nat.le_refl _) fun _ => Or.inr)
  have hAS := q19.actS _ hiS hActS
  have ⟨hD20, _, _, hAS20, _, hMS20, _, _⟩ :=
    debitLegRaw_pres qf.pfS hiS redS curSlot hAS (q19.room hSp (by omega)) h
  have q20 := q19.step hSp (by omega) fun r => (TQA.debit qf.swap hiS hAS r h).swap
  have ⟨_, hLL20, _, _⟩ :=
    pfl_unchanged_of_memBelowSpOr qf.swap (q19.hi hSp) (hMS20.weaken (Nat.le_refl _) fun _ => Or.inr)
  refine ⟨by rw [hD20, hD19, hD18, hD12], q20.mkt, q20.pl, q20.ps, ?_, ?_, q20.mem,
    KernelSpecs.stackStep_mono q20.st (by omega), q20.slot⟩
  · rw [hLL20 slotL hiL, hAL19, hLL18 slotL hiL, hLL12 slotL hiL]
  · rw [hAS20, hLS19 slotS hiS, hLS18 slotS hiS, hLS12 slotS hiS]
private theorem setCapital_pres {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) (cap : UInt64)
    {s s' : SvmState} (h : PortfolioHeader.set_capital pL cap s = .ok () s') : TQA d m pL pS s s' 0 := by
  have hpHdrL : SpanValid pL PortfolioHeader.size := ⟨qf.pfL.vp.1, by have := qf.pfL.vp.2; consts; omega⟩
  have f0L := qf.pfL.leg (by decide : (0 : UInt64).toNat < 8)
  obtain ⟨r1, w1⟩ := PortfolioHeader.read_after_set_capital _ _ _ _ hpHdrL h
  have ⟨m1, sp1, sl1⟩ := storeU64_belowSp hpHdrL (by decide) h
  have c1 := Ctx.init.wH f0L (by decide) (by decide) r1 w1
  have hLgL : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j) := fun j hj => by
    have fj := qf.pfL.leg hj
    exact Leg.read_eq_of_structMemWrites fj.vl hpHdrL (by decide)
      (spansDisjoint_symm (qf.pfL.arr.arraySlot_disj_hdr (by consts; omega))) w1
  have hLgS : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j) := fun j hj => by
    have fj := qf.pfS.leg hj
    have hPtr := legPtrAt_toNat qf.pfS hj
    have hDisj : spansDisjoint (legPtrAt pS j) Leg.size pL PortfolioHeader.size := by
      have := qf.disjLS; unfold spansDisjoint at *; consts; omega
    exact Leg.read_eq_of_structMemWrites fj.vl hpHdrL (by decide) hDisj w1
  have hPSHdr : PortfolioHeader.read s' pS = PortfolioHeader.read s pS := by
    have hpHdrS : SpanValid pS PortfolioHeader.size := ⟨qf.pfS.vp.1, by have := qf.pfS.vp.2; consts; omega⟩
    exact PortfolioHeader.read_eq_of_structMemWrites hpHdrS hpHdrL (by decide)
      (by have := qf.disjLS; unfold spansDisjoint at *; consts; omega) w1
  have hPL : PflPres s s' pL :=
    ⟨by rw [r1], by rw [r1], fun hex => by unfold PflExact at hex ⊢; rw [r1, activeLockedSum_eq_of_unchanged hLgL]; exact hex⟩
  have hPS : PflPres s s' pS := PflPres.of_reads hPSHdr hLgS
  have hm' : MemBelowSpOr s s' (QuadWall d m pL pS) :=
    m1.weaken (Nat.le_refl _) (fun _ hx => QuadWall.inSpan_to_quadL
      (Or.inr (Or.inr (by unfold inSpan at hx ⊢; consts; omega))))
  exact ⟨⟨c1.rd ▸ DexPres.refl _, c1.rm ▸ MktPres.refl _, hPL, hPS, hm', stackStep_of_sp sp1, sl1⟩,
    .of_eq hLgL, .of_eq hLgS⟩
private theorem TQ.bilat {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {slotL slotS qty redL redS cur : UInt64}
    {reqPos : Bool} {s s' : SvmState} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (hAL : (Leg.read s (legPtrAt pL slotL)).active ≠ 0) (hAS : (Leg.read s (legPtrAt pS slotS)).active ≠ 0)
    (hR : StackRoom s 112) (h : bilateralReduceCore m pL pS slotL slotS qty redL redS cur reqPos s = .ok () s') :
    TQ d m pL pS s.stackSp.toNat s s' 112 :=
  have ⟨hD, hM, hPL, hPS, _, _, hMem, hSt, hSl⟩ :=
    bilateralReduceCore_pres qf hiL hiS qty redL redS cur reqPos hAL hAS hR h
  ⟨hD ▸ DexPres.refl _, hM, hPL, hPS, hMem, hSt, hSl⟩
private theorem mode_ne {args : Ptr} {s : SvmState} {a b : UInt8} {P : Prop}
    (h : ((TradeArgs.read s args).mode == a) = true) (hab : a ≠ b) :
    s.readU8 (args + TradeArgs.modeOff) = b → P :=
  fun hb => absurd ((beq_iff_eq.mp h).symm.trans hb) hab
private theorem findLeg_active {p mid r : UInt64} {s : SvmState} (hRes : FirstRes (LegMatch s p mid) 0 r)
    (hLt : r < MAX_LEGS) : (Leg.read s (legPtrAt p r)).active ≠ 0 := by
  rcases hRes with ⟨_, _, hM, _⟩ | ⟨hMax, _⟩
  · exact hM.1
  · exact absurd (hMax ▸ hLt) (by decide)
theorem tradeCore_spec {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (hSp : StackRoom s 800)
    (h : tradeCore d m pL pS args s = .ok () s') :
    DexPres (Dex.read s d) (Dex.read s' d) ∧
    MktPres (Market.read s m) (Market.read s' m) ∧
    PflPres s s' pL ∧ PflPres s s' pS ∧
    MemBelowSpOr s s' (QuadWall d m pL pS) ∧
    StackStep s s' 800 ∧ s'.slot = s.slot ∧
    (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' pL s.slot ∧ PortImOk s' pS s.slot) ∧
    ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) →
      PortImOk s' pS s.slot) := by
  unfold tradeCore at h
  pgets h
  pbind' h curSlot sClk hClk
  obtain ⟨hCur, hStClk⟩ := getClockSlot_stepB (hSp.mono (by omega)) hClk
  subst hCur
  have q0 : TQA d m pL pS s sClk 40 := .ofStepOKB qf hSp.2 hStClk
  letI : SvmPeel.PureOp (checkOracleFresh m s.slot) := ⟨checkOracleFresh_pure _ _⟩
  pgets h
  rcases settleFirewallLoss_ifRun h with ⟨hm0, h⟩ | ⟨hm0, h⟩
  · pgets h
    obtain ⟨_, -, h⟩ := SvmPeel.bind_pureM_ok h
    pbind' h slotL s12 hAllocL
    obtain ⟨hiL, hAL, q12⟩ := TQA.alloc qf (q0.hi hSp) hAllocL
    pbind' h slotS s13 hAllocS
    obtain ⟨hiS, hAS, q13⟩ := TQA.alloc qf.swap ((q0.trans q12).hi hSp) hAllocS
    have qa := (q0.trans q12).trans q13.swap
    have hR := qa.room (need := 760) hSp (by omega)
    have hAL13 := q13.swap.actL _ hiL hAL
    pgets h
    fs h _ s14 hSetL q14 (TQA.settle qf hiL hAL13 (hR.mono (by omega)))
    pbind' h _ s15 hSetS
    have q15 := q14.step hR (by omega) fun r => (TQA.settle qf.swap hiS (q14.actS _ hiS hAS) r hSetS).swap
    pbind' h _ s16 hSpr
    have q16 := q15.step hR (by omega) (TQA.spread qf · hSpr)
    pbind' h oiL s16a h_oiL; obtain ⟨_, hs16a⟩ := (Market.get_oiLong_ok_iff _ _ _ _).mp h_oiL; subst s16a
    pbind' h oiS s16b h_oiS; obtain ⟨_, hs16b⟩ := (Market.get_oiShort_ok_iff _ _ _ _).mp h_oiS; subst s16b
    pbind' h rL s16c h_rL; obtain ⟨_, hs16c⟩ := (Market.get_rawBasisLong_ok_iff _ _ _ _).mp h_rL; subst s16c
    pbind' h rS s16d h_rS; obtain ⟨_, hs16d⟩ := (Market.get_rawBasisShort_ok_iff _ _ _ _).mp h_rS; subst s16d
    pbind' h maxOi s16e h_mo; obtain ⟨_, hs16e⟩ := (Market.get_maxOi_ok_iff _ _ _ _).mp h_mo; subst s16e
    pbind' h oiL' s16f h_oiL'; obtain ⟨_, _, hs16f⟩ := checkedAdd64_lift h_oiL'; subst s16f
    pbind' h oiS' s16g h_oiS'; obtain ⟨_, _, hs16g⟩ := checkedAdd64_lift h_oiS'; subst s16g
    pgets h
    pbind' h openNot s17 h_on
    have q17 := q16.step hR (by omega) fun r => .ofStepOKB qf r.2 (mulDiv64Ceil_stepB r h_on).2.2
    pgets h
    pbind' h rawAddL s18 h_raL
    have q18 := q17.step hR (by omega) fun r => .ofStepOKB qf r.2 (postAdlRawAddU64_stepB r h_raL)
    pbind' h rawAddS s19 h_raS
    have q19 := q18.step hR (by omega) fun r => .ofStepOKB qf r.2 (postAdlRawAddU64_stepB r h_raS)
    pbind' h rL' s19a h_rL'; obtain ⟨_, _, hs19a⟩ := checkedAdd64_lift h_rL'; subst s19a
    pbind' h rS' s19b h_rS'; obtain ⟨_, _, hs19b⟩ := checkedAdd64_lift h_rS'; subst s19b
    pgets h
    pbind' h adlL' s20 h_adlL
    obtain ⟨hAdlLB, hS20⟩ := deriveAdlU64_stepB (q19.room hR (by omega)) h_adlL
    have q20 := q19.trans (.ofStepOKB qf (q19.hi hR) hS20)
    pbind' h adlS' s21 h_adlS
    obtain ⟨hAdlSB, hS21⟩ := deriveAdlU64_stepB (q20.room hR (by omega)) h_adlS
    have q21 := q20.trans (.ofStepOKB qf (q20.hi hR) hS21)
    pbind' h _ s21a h_lgRL; obtain ⟨_, hs21a⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h_lgRL; subst s21a
    pbind' h newRawL s21b h_nRL; obtain ⟨_, _, hs21b⟩ := checkedAdd64_lift h_nRL; subst s21b
    pbind' h _ s21c h_lgRS; obtain ⟨_, hs21c⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h_lgRS; subst s21c
    pbind' h newRawS s21d h_nRS; obtain ⟨_, _, hs21d⟩ := checkedAdd64_lift h_nRS; subst s21d
    pbind' h _ s22 h_ccL
    have q22 := q21.step hR (by omega) fun r => .ofStepOKB qf r.2 (legCloseCap_stepB r h_ccL)
    pbind' h _ s23 h_ccS
    have q23 := q22.step hR (by omega) fun r => .ofStepOKB qf r.2 (legCloseCap_stepB r h_ccS)
    pgets h
    pbind' h fee s24 h_fee
    have q24 := q23.step hR (by omega) fun r => .ofStepOKB qf r.2 (computeMarginReq_stepB r h_fee)
    obtain ⟨s25, q25, h⟩ : ∃ s25, TQA d m pL pS s24 s25 0 ∧ (_ : SolanaM Unit) s25 = .ok () s' := by
      rcases settleFirewallLoss_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · pgets h
        pbind' h _ sa ha
        pbind' h _ sb hb
        pbind' h totFee sc hc
        obtain ⟨_, _, hsc⟩ := checkedAdd64_lift hc
        subst sc
        pbind' h _ s25 hd
        exact ⟨s25, ((setCapital_pres qf _ ha).trans (setCapital_pres qf.swap _ hb).swap).trans (.fee qf hd), h⟩
      · exact ⟨s24, .refl _ _, h⟩
    obtain ⟨s26, ⟨q26, -⟩, h⟩ := mktWriteTradeStats_pres qf hAdlLB hAdlSB ((q24.trans q25).hi hR) h
    have q26 := (q24.trans q25).trans q26
    pbind' h _ s27 hCredL
    have q27 := q26.step hR (by omega) (TQA.credit qf hiL (q26.actL _ hiL hAL13) · hCredL)
    pbind' h _ s28 hCredS
    have q28 := q27.step hR (by omega) fun r => (TQA.credit qf.swap hiS (q27.actS _ hiS hAS) r hCredS).swap
    os h s29 hImL ⟨hS29, hImL⟩ (requirePortfolioIm_stepB qf.pfL _ _ (q28.room hR (by omega)))
    have q29 := q28.trans (.ofStepOKB qf (q28.hi hR) hS29)
    obtain ⟨hS30, hImS⟩ := requirePortfolioIm_stepB qf.pfS _ _ (q29.room hR (by omega)) h
    have hImL' := PortImOk_of_stackOnly qf.pfL (q29.hi hR) hS30.2.1 hImL
    have q := (qa.trans q29).trans (.ofStepOKB qf (q29.hi hR) hS30)
    exact ⟨q.dex, q.mkt, q.pl, q.ps, q.mem, KernelSpecs.stackStep_mono q.st (by omega), q.slot,
      fun _ => ⟨hImL', hImS⟩, fun hm => hm.elim (mode_ne hm0 (by decide)) (mode_ne hm0 (by decide))⟩
  rcases settleFirewallLoss_ifRun h with ⟨hm1, h⟩ | ⟨-, h⟩
  · pgets h
    pbind' h slotL s11 hFL
    obtain ⟨hs11, hResL⟩ := findLegLoop_spec _ _ _ _ _ _ hFL
    subst s11
    pbind' h slotS s12 hFS
    obtain ⟨hs12, hResS⟩ := findLegLoop_spec _ _ _ _ _ _ hFS
    subst s12
    pgets h
    have hLt : slotL < MAX_LEGS ∧ slotS < MAX_LEGS := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using
        ‹(decide (slotL < MAX_LEGS) && decide (slotS < MAX_LEGS)) = true›
    have hiL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLt.1
    have hiS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLt.2
    have hR := q0.room (need := 760) hSp (by omega)
    fs h _ s13 hSetL q13 (TQA.settle qf hiL (findLeg_active hResL hLt.1) (hR.mono (by omega)))
    pbind' h _ s14 hSetS
    have q14 := q13.step hR (by omega) fun r =>
      (TQA.settle qf.swap hiS (q13.actS _ hiS (findLeg_active hResS hLt.2)) r hSetS).swap
    pgets h
    pbind' h redL s15 h_redL
    have q15 := q14.step hR (by omega) fun r => .ofStepOKB qf r.2 (sideCapAndRedU64_stepB r h_redL)
    pbind' h redS s16 h_redS
    have q16 := q15.step hR (by omega) fun r => .ofStepOKB qf r.2 (sideCapAndRedU64_stepB r h_redS)
    pbind' h _ s17 hRed
    have q17 := (q0.trans q16).toTQ.step hSp (by omega) (TQ.bilat qf hiL hiS
      (q16.actL _ hiL (findLeg_active hResL hLt.1)) (q16.actS _ hiS (findLeg_active hResS hLt.2)) · hRed)
    pbind' h _ s18 hSpr
    have q18 := q17.step hSp (by omega) fun r => (TQA.spread qf.swap r hSpr).toTQ.swap
    pgets h
    have hR18 := q18.room (need := 192) hSp (by omega)
    obtain ⟨s19, q19, h⟩ :
        ∃ s19, TQ d m pL pS s18.stackSp.toNat s18 s19 192 ∧ (_ : SolanaM Unit) s19 = .ok () s' := by
      rcases settleFirewallLoss_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases settleFirewallLoss_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
        · pbind' h _ s19 hIm
          exact ⟨s19, (TQA.ofStepOKB qf hR18.2 (requirePortfolioIm_stepB qf.pfS _ _ hR18 hIm).1).toTQ, h⟩
        · pbind' h _ s19 hIm
          exact ⟨s19, (TQA.ofStepOKB qf hR18.2 (requirePortfolioIm_stepB qf.pfL _ _ hR18 hIm).1).toTQ, h⟩
      · exact ⟨s18, .refl _ _ _, h⟩
    pbind' h _ s20 hFreeL
    have q20 := (q18.cat q19).step hSp (by omega) fun r => (TQ.free qf hiL r hFreeL).1
    have q := q20.step hSp (by omega) fun r => (TQ.free qf.swap hiS r h).1.swap
    exact ⟨q.dex, q.mkt, q.pl, q.ps, q.mem, KernelSpecs.stackStep_mono q.st (by omega), q.slot,
      mode_ne hm1 (by decide), fun hm => hm.elim (mode_ne hm1 (by decide)) (mode_ne hm1 (by decide))⟩
  rcases settleFirewallLoss_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  · pgets h
    replace h := (SvmPeel.ite_jp_pureM_ok h).2
    pgets h
    pbind' h slotSell s12a hFL
    obtain ⟨hs12a, hResSell⟩ := findLegLoop_spec _ _ _ _ _ _ hFL
    subst s12a
    pgets h
    have hSLt : slotSell < MAX_LEGS := of_decide_eq_true ‹decide (slotSell < MAX_LEGS) = true›
    have hiSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSLt
    pbind' h slotBuy s13 hAllocBuy
    obtain ⟨hiBuy, hABuy, q13⟩ := TQA.alloc qf.swap (q0.hi hSp) hAllocBuy
    have qa := q0.trans q13.swap
    have hR := qa.room (need := 760) hSp (by omega)
    have hASell := q13.swap.actL _ hiSell (findLeg_active hResSell hSLt)
    pgets h
    fs h _ s14 hSetL q14 (TQA.settle qf hiSell hASell (hR.mono (by omega)))
    pbind' h _ s15 hSetS
    have q15 := q14.step hR (by omega) fun r => (TQA.settle qf.swap hiBuy (q14.actS _ hiBuy hABuy) r hSetS).swap
    pgets h
    pbind' h rawXfer s16 h_rawXfer
    have q16 := q15.step hR (by omega) fun r => .ofStepOKB qf r.2 (sideCapAndRedU64_stepB r h_rawXfer)
    obtain ⟨s17, q17, h⟩ : ∃ s17, TQA d m pL pS s13 s17 136 ∧ (_ : SolanaM Unit) s17 = .ok () s' := by
      rcases settleFirewallLoss_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · pbind' h _ s17 hc
        pgets h
        exact ⟨s17, q16.step hR (by omega) fun r => .ofStepOKB qf r.2 (legCloseCap_stepB r hc), h⟩
      · exact ⟨s16, ⟨q16.toTQ.mono (Nat.le_refl _) (by omega), q16.actL, q16.actS⟩, h⟩
    pbind' h _ s18 hDebL
    have q18 := q17.step hR (by omega) (TQA.debit qf hiSell (q17.actL _ hiSell hASell) · hDebL)
    obtain ⟨s19, q19, h⟩ : ∃ s19, TQA d m pL pS s13 s19 192 ∧ (_ : SolanaM Unit) s19 = .ok () s' := by
      rcases settleFirewallLoss_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · pbind' h _ s19 hSpr
        exact ⟨s19, q18.step hR (by omega) fun r => (TQA.spread qf.swap r hSpr).swap, h⟩
      · pbind' h _ s19 hSpr
        exact ⟨s19, q18.step hR (by omega) (TQA.spread qf · hSpr), h⟩
    pgets h
    pbind' h fee s20 h_fee
    have q20 := q19.step hR (by omega) fun r => .ofStepOKB qf r.2 (computeMarginReq_stepB r h_fee)
    obtain ⟨s21, q21, h⟩ : ∃ s21, TQA d m pL pS s20 s21 0 ∧ (_ : SolanaM Unit) s21 = .ok () s' := by
      rcases settleFirewallLoss_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · pgets h
        pbind' h _ sa ha
        pbind' h _ s21 hb
        exact ⟨s21, (setCapital_pres qf.swap _ ha).swap.trans (.fee qf hb), h⟩
      · exact ⟨s20, .refl _ _, h⟩
    have q21 := q20.trans q21
    pbind' h _ s22 hCredS
    have q22 := q21.step hR (by omega) fun r =>
      (TQA.credit qf.swap hiBuy (q21.actS _ hiBuy hABuy) r hCredS).swap
    os h s23 hImBuy ⟨hS23, hImS⟩ (requirePortfolioIm_stepB qf.pfS _ _ (q22.room hR (by omega)))
    have q23 := q22.trans (.ofStepOKB qf (q22.hi hR) hS23)
    obtain ⟨s24, hS24, h⟩ : ∃ s24, StepOKB s23 s24 192 ∧ (_ : SolanaM Unit) s24 = .ok () s' := by
      rcases settleFirewallLoss_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases settleFirewallLoss_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
        · pbind' h _ s24 hImL
          exact ⟨s24, (requirePortfolioIm_stepB qf.pfL _ _ (q23.room hR (by omega)) hImL).1, h⟩
        · exact ⟨s23, StepOKB.refl _ _, h⟩
      · exact ⟨s23, StepOKB.refl _ _, h⟩
    have hIm24 := PortImOk_of_stackOnly qf.pfS (q23.hi hR) hS24.2.1 hImS
    have q24 := (qa.trans (q23.trans (.ofStepOKB qf (q23.hi hR) hS24))).toTQ
    have hRf := q24.room (need := 0) hSp (by omega)
    have ⟨qf', hImT⟩ := TQ.free qf hiSell hRf h
    have q := q24.cat qf'
    exact ⟨q.dex, q.mkt, q.pl, q.ps, q.mem, KernelSpecs.stackStep_mono q.st (by omega), q.slot,
      fun hm => absurd (beq_iff_eq.mpr hm) hm0, fun _ => hImT _ hIm24⟩
  · cases h
/-- H2b intermediate IM enforcement for `tradeNettedCore` (`mode = 4`):
    every net opening (`rem2 > 0`) enforces `PortImOk` on BOTH `pBuyer` and `pSeller` at `post`,
    and every pure handoff (`mode = 2` or `mode = 3` when `rem2 = 0`) enforces `PortImOk` on the
    transferee at `post`; only a 100% pure bilateral close (`cBoth = qty`) performs no opening. -/
def NettedOpenImEnforced (m pBuyer pSeller args : Ptr) (pre post : SvmState) : Prop :=
  ∃ (closeB closeS : UInt64) (sB sS : SvmState),
    let mid := (Market.read pre m).marketId
    let qty := pre.readU64 (args + TradeArgs.qtyOff)
    legCloseCapU64 m pBuyer mid SIDE_SHORT pre = .ok closeB sB ∧
    legCloseCapU64 m pSeller mid SIDE_LONG sB = .ok closeS sS ∧
    let cBoth := if qty < (if closeB < closeS then closeB else closeS) then qty
                 else (if closeB < closeS then closeB else closeS)
    (cBoth = qty) ∨
    (cBoth < qty ∧ (PortImOk post pBuyer pre.slot ∨ PortImOk post pSeller pre.slot))
private theorem stackStoreU8_below {bound : Nat} {base off : UInt64} {v : UInt8}
    {s s' : SvmState} (hHi : bound ≤ STACK_MEM_HI.toNat) (hFit : base.toNat + off.toNat < bound)
    (h : LeanSVM.storeU8 base off v s = .ok () s') :
    MemBelowBoundOr bound s s' (fun _ => False) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  obtain rfl := (storeU8_ok_iff _ _ _ _ _ _).mp h
  have hLt64 : base.toNat + off.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le hFit (Nat.le_trans hHi (by decide))
  have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap hLt64
  refine ⟨fun x hx => ?_, rfl, rfl⟩
  have hNe : x ≠ base + off := fun hEq => hx (Or.inl (by rw [hEq, hAdd]; exact hFit))
  change (if x == base + off then v else s.mem x) = s.mem x
  simp [beq_iff_eq, hNe]
private theorem stackStoreU64_below {bound : Nat} {base off : UInt64} {v : UInt64}
    {s s' : SvmState} (hHi : bound ≤ STACK_MEM_HI.toNat) (hFit : base.toNat + off.toNat + 8 ≤ bound)
    (h : LeanSVM.storeU64 base off v s = .ok () s') :
    MemBelowBoundOr bound s s' (fun _ => False) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  obtain rfl := (storeU64_ok_iff _ _ _ _ _ _).mp h
  have hLe64 : base.toNat + off.toNat + 8 ≤ 2 ^ 64 := Nat.le_trans hFit (Nat.le_trans hHi (by decide))
  have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨fun x hx => ?_, by simp [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8], rfl⟩
  refine mem_writeU64_outside_span s (base + off) x v (by rw [hAdd]; omega) (fun hin => ?_)
  apply hx; left
  unfold inSpan at hin; rw [hAdd] at hin; have h8 : (8 : UInt64).toNat = 8 := rfl; omega
private theorem tradeArgs_readMode_after_setQty {args v : UInt64} {s s' : SvmState}
    (hHi : args.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (h : TradeArgs.set_qty args v s = .ok () s') :
    s'.readU8 (args + TradeArgs.modeOff) = s.readU8 (args + TradeArgs.modeOff) := by
  have hLe64 : args.toNat + 40 ≤ 2 ^ 64 := Nat.le_trans hHi (by decide)
  have hq : TradeArgs.qtyOff.toNat = 16 := rfl
  have hm : TradeArgs.modeOff.toNat = 8 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have haQ : (args + TradeArgs.qtyOff).toNat = args.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have haM : (args + TradeArgs.modeOff).toNat = args.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hEq := (storeU64_ok_iff _ _ _ _ _ _).mp h
  change s'.mem (args + TradeArgs.modeOff) = s.mem (args + TradeArgs.modeOff)
  rw [hEq]
  exact mem_writeU64_outside_span s (args + TradeArgs.qtyOff) (args + TradeArgs.modeOff) v
    (by rw [haQ]; omega) (fun hin => by unfold inSpan at hin; rw [haQ, haM, h8] at hin; omega)
private theorem sub_pos_of_le_of_ne {a b : UInt64} (h : b ≤ a) (hne : b ≠ a) :
    b < a ∧ a - b > 0 := by
  constructor <;> u64_arith
/-- One `tradeNettedCore` sub-trade on the stack-resident args `sub` (just below `s0.stackSp`):
`set_mode md; set_qty q; tradeCore`, with `tradeCore`'s IM implications read back at mode `md`. -/
private theorem netted_sub {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {sub : Ptr} {md : UInt8}
    {q : UInt64} {s0 s sA sB s' : SvmState} {K : Nat} (q0 : TQ d m pL pS s0.stackSp.toNat s0 s K)
    (hSub : sub.toNat + 40 = s0.stackSp.toNat) (hR : StackRoom s0 (800 + K))
    (ha : TradeArgs.set_mode sub md s = .ok () sA) (hb : TradeArgs.set_qty sub q sA = .ok () sB)
    (hc : tradeCore d m pL pS sub sB = .ok () s') :
    TQ d m pL pS s0.stackSp.toNat s0 s' (K + 800) ∧
      (md = 0 → PortImOk s' pL s0.slot ∧ PortImOk s' pS s0.slot) ∧
      (md = 2 ∨ md = 3 → PortImOk s' pS s0.slot) := by
  have hHi := hR.2
  have h8 : TradeArgs.modeOff.toNat + 1 ≤ 40 := by decide
  have h16 : TradeArgs.qtyOff.toNat + 8 ≤ 40 := by decide
  have ⟨ma, spa, sla⟩ := stackStoreU8_below hHi (by omega) ha
  have ⟨mb, spb, slb⟩ := stackStoreU64_below hHi (by omega) hb
  have hMd : sB.readU8 (sub + TradeArgs.modeOff) = md := by
    rw [tradeArgs_readMode_after_setQty (by omega) hb, (storeU8_ok_iff _ _ _ _ _ _).mp ha]
    simp [SvmState.readU8, SvmState.writeU8, TradeArgs.modeOff]
  have qB := q0.trans (.ofStack (k := 0) qf hHi (ma.trans_same mb) (stackStep_of_sp (spb.trans spa)) (slb.trans sla))
  have ⟨hD, hM, hPL, hPS, hMem, hSt, hSlc, h0, h23⟩ := tradeCore_spec qf (qB.room hR (by omega)) hc
  have qc : TQ d m pL pS sB.stackSp.toNat sB s' 800 := ⟨hD, hM, hPL, hPS, hMem, hSt, hSlc⟩
  have hSl : sB.slot = s0.slot := qB.slot
  exact ⟨(qB.cat qc).mono (Nat.le_refl _) (by omega), fun hm => hSl ▸ h0 (hMd.trans hm),
    fun hm => hSl ▸ h23 (hm.imp hMd.trans hMd.trans)⟩
theorem tradeNettedCore_spec {d m pBuyer pSeller args : Ptr} (qf : QuadFrame d m pBuyer pSeller)
    {s s' : SvmState} (hSp : StackRoom s 2600)
    (h : tradeNettedCore d m pBuyer pSeller args s = .ok () s') :
    DexPres (Dex.read s d) (Dex.read s' d) ∧
    MktPres (Market.read s m) (Market.read s' m) ∧
    PflPres s s' pBuyer ∧ PflPres s s' pSeller ∧
    MemBelowSpOr s s' (QuadWall d m pBuyer pSeller) ∧
    StackStep s s' 2600 ∧ s'.slot = s.slot ∧
    NettedOpenImEnforced m pBuyer pSeller args s s' := by
  unfold tradeNettedCore at h
  pgets h
  fs h closeB sB hCB hStB (legCloseCapU64_stepB (hSp.mono (by omega)))
  pbind' h closeS sS hCS
  have hSt0 := hStB.trans (legCloseCapU64_stepB (hStB.1.room_after (need := 8) (hSp.mono (by omega))) hCS)
  have hSp0 : StackRoom sS 2584 := hSt0.1.room_after hSp
  pbind' h subArgs s1 hAlloc
  have hAlign40 : (TradeArgs.size + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp hAlloc
  rw [hAlign40] at h
  have hSub : (sS.stackSp - 40).toNat + 40 = sS.stackSp.toNat := by
    have := hSp0.1
    u64_arith
  have hW8 : ∀ {sa sb : SvmState} {off : UInt64} {v : UInt8}, off.toNat + 1 ≤ 40 →
      storeU8 (sS.stackSp - 40) off v sa = .ok () sb → TQ d m pBuyer pSeller sS.stackSp.toNat sa sb 0 := by
    intro sa sb off v hf hs
    have ⟨hM, hE, hSl⟩ := stackStoreU8_below hSp0.2 (by omega) hs
    exact .ofStack qf hSp0.2 hM (stackStep_of_sp hE) hSl
  have hW64 : ∀ {sa sb : SvmState} {off v : UInt64}, off.toNat + 8 ≤ 40 →
      storeU64 (sS.stackSp - 40) off v sa = .ok () sb → TQ d m pBuyer pSeller sS.stackSp.toNat sa sb 0 := by
    intro sa sb off v hf hs
    have ⟨hM, hE, hSl⟩ := stackStoreU64_below hSp0.2 (by omega) hs
    exact .ofStack qf hSp0.2 hM (stackStep_of_sp hE) hSl
  pbind' h _ s2a ha
  pbind' h _ s2b hb
  pbind' h _ s2 hc
  have q1 : TQ d m pBuyer pSeller sS.stackSp.toNat sS { sS with stackSp := sS.stackSp - 40 } 40 :=
    .ofStack qf hSp0.2 (fun _ _ => rfl) (by refine ⟨?_, ?_⟩ <;> dsimp only <;> omega) rfl
  have q2 := q1.trans ((hW64 (by decide) ha).trans ((hW64 (by decide) hb).trans (hW64 (by decide) hc)))
  -- Step 1 (`cBoth > 0`): optional `mode = 1` bilateral close
  obtain ⟨s3, q3, h⟩ : ∃ s3, TQ d m pBuyer pSeller sS.stackSp.toNat sS s3 840 ∧
      (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases settleFirewallLoss_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · pbind' h _ s2d hd
      pbind' h _ s2e he
      pbind' h _ s2f hf
      pbind' h _ s3 hPos
      have q2f := q2.trans ((hW8 (by decide) hd).trans ((hW8 (by decide) he).trans (hW64 (by decide) hf)))
      obtain ⟨hD, hM, hPL, hPS, hMem, hSt, hSl, -⟩ := tradeCore_spec qf.swap (q2f.room hSp0 (by omega)) hPos
      exact ⟨s3, q2f.cat (TQ.swap ⟨hD, hM, hPL, hPS, hMem, hSt, hSl⟩), h⟩
    · exact ⟨s2, q2.mono (Nat.le_refl _) (by omega), h⟩
  let qty := (TradeArgs.read s args).qty
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  let tailProg : UInt64 → SolanaM Unit := fun rem2 =>
    if rem2 > 0 then do
      TradeArgs.set_mode (sS.stackSp - 40) 0
      TradeArgs.set_qty (sS.stackSp - 40) rem2
      tradeCore d m pBuyer pSeller (sS.stackSp - 40)
    else pure ()
  -- Step 2 (`rem1 > 0`): optional `mode = 2` / `mode = 3` handoff
  obtain ⟨s4, rem2, q4, hTailRun, hCase4⟩ : ∃ s4 rem2,
      TQ d m pBuyer pSeller sS.stackSp.toNat sS s4 1656 ∧ tailProg rem2 s4 = .ok () s' ∧
      (qty - cBoth > 0 → rem2 > 0 ∨ PortImOk s4 pBuyer s.slot ∨ PortImOk s4 pSeller s.slot) := by
    rcases settleFirewallLoss_ifRun h with ⟨_, h⟩ | ⟨hr1, h⟩
    · pbind' h remS s3a hRS
      pbind' h remB s3b hRB
      have hR3 := q3.room (need := 16) hSp0 (by omega)
      have hSa := legCloseCapU64_stepB (hR3.mono (by omega)) hRS
      have q3b := q3.cat (TQA.ofStepOKB qf hR3.2 (hSa.trans (legCloseCapU64_stepB (hSa.1.room_after hR3) hRB))).toTQ
      rcases settleFirewallLoss_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · pbind' h _ s3c hc
        pbind' h _ s3d hd
        os h s4 hTc ⟨q4, -, hIm⟩ (netted_sub qf.swap q3b.swap hSub (hSp0.mono (by omega)) hc hd)
        exact ⟨s4, _, q4.swap, h, fun _ => Or.inr (Or.inl (hSt0.2.2 ▸ hIm (Or.inl rfl)))⟩
      rcases settleFirewallLoss_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · pbind' h _ s3c hc
        pbind' h _ s3d hd
        os h s4 hTc ⟨q4, -, hIm⟩ (netted_sub qf q3b hSub (hSp0.mono (by omega)) hc hd)
        exact ⟨s4, _, q4, h, fun _ => Or.inr (Or.inr (hSt0.2.2 ▸ hIm (Or.inr rfl)))⟩
      · exact ⟨s3b, _, q3b.mono (Nat.le_refl _) (by omega), h, Or.inl⟩
    · exact ⟨s3, _, q3.mono (Nat.le_refl _) (by omega), h, fun hpos => absurd hpos hr1⟩
  -- Step 3 (`rem2 > 0`): residual `mode = 0` opening
  obtain ⟨qT, hTailIm, hNoTail⟩ : TQ d m pBuyer pSeller sS.stackSp.toNat sS s' 2456 ∧
      (rem2 > 0 → PortImOk s' pBuyer s.slot ∧ PortImOk s' pSeller s.slot) ∧ (¬ rem2 > 0 → s' = s4) := by
    rcases settleFirewallLoss_ifRun hTailRun with ⟨hpos, hT⟩ | ⟨hZ, hT⟩
    · pbind' hT _ sA ha
      pbind' hT _ sB hb
      obtain ⟨q5, hIm, -⟩ := netted_sub qf q4 hSub (hSp0.mono (by omega)) ha hb hT
      exact ⟨q5, fun _ => hSt0.2.2 ▸ hIm rfl, absurd hpos⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hT
      exact ⟨q4.mono (Nat.le_refl _) (by omega), fun hpos => absurd hpos hZ, fun _ => rfl⟩
  have qAll := (TQA.ofStepOKB qf hSp.2 hSt0).toTQ.cat qT
  refine ⟨qAll.dex, qAll.mkt, qAll.pl, qAll.ps, qAll.mem, KernelSpecs.stackStep_mono qAll.st (by omega),
    qAll.slot, closeB, closeS, sB, sS, hCB, hCS, ?_⟩
  change cBoth = qty ∨ _
  by_cases hcEq : cBoth = qty
  · exact Or.inl hcEq
  have hcLe : cBoth ≤ qty := by
    show (if qty < minCS then qty else minCS) ≤ qty
    split
    · exact UInt64.le_refl _
    · exact UInt64.not_lt.mp ‹_›
  obtain ⟨hcLt, hr1Pos⟩ := sub_pos_of_le_of_ne hcLe hcEq
  refine Or.inr ⟨hcLt, ?_⟩
  by_cases hr2 : rem2 > 0
  · exact Or.inl (hTailIm hr2).1
  rw [hNoTail hr2]
  exact (hCase4 hr1Pos).resolve_left hr2
/-! ### 5. `PureMemOnly`, Master `commitTx` Invariant Lift, & Op 11 (`handleTrade_pres`) -/
private def PureMemOnly {α : Type} (m : SolanaM α) : Prop :=
  ∀ s1 s2 a s', s2.mem = s1.mem → m s1 = .ok a s' → m s2 = .ok a s2 ∧ s' = s1
private theorem pmo_pure {α : Type} (v : α) : PureMemOnly (Pure.pure v) := by
  intro s1 s2 a s' _ hOk; obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk; exact ⟨rfl, rfl⟩
private theorem pmo_require (c : Bool) (e : UInt64) : PureMemOnly (SolanaM.require c e) := by
  intro s1 s2 a s' _ hOk; obtain ⟨hc, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hOk
  exact ⟨(require_ok_iff _ _ _ _ _).mpr ⟨hc, rfl⟩, rfl⟩
private theorem pmo_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PureMemOnly m) (hf : ∀ a, PureMemOnly (f a)) : PureMemOnly (m >>= f) := by
  intro s1 s2 b s' hMem hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, sm, h1, h2⟩
  obtain ⟨h1', hSm⟩ := hm s1 s2 a sm hMem h1
  rw [hSm] at h2
  obtain ⟨h2', hs'⟩ := hf a s1 s2 b s' hMem h2
  exact ⟨(bind_ok_iff _ _ _ _ _).mpr ⟨a, s2, h1', h2'⟩, hs'⟩
private theorem pmo_rawLoadU8 (p : Ptr) : PureMemOnly (rawLoadU8 p) := by
  intro s1 s2 a s' hMem hOk; obtain ⟨rfl, rfl⟩ := (rawLoadU8_ok_iff _ _ _ _).mp hOk
  refine ⟨(rawLoadU8_ok_iff _ _ _ _).mpr ⟨?_, rfl⟩, rfl⟩; simp [SvmState.readU8, hMem]
private theorem pmo_rawLoadU32 (p : Ptr) : PureMemOnly (rawLoadU32 p) := by
  intro s1 s2 a s' hMem hOk; obtain ⟨rfl, rfl⟩ := (rawLoadU32_ok_iff _ _ _ _).mp hOk
  refine ⟨(rawLoadU32_ok_iff _ _ _ _).mpr ⟨?_, rfl⟩, rfl⟩
  simp only [SvmState.readU32, hMem]
private theorem pmo_rawLoadU64 (p : Ptr) : PureMemOnly (rawLoadU64 p) := by
  intro s1 s2 a s' hMem hOk; obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hOk
  refine ⟨(rawLoadU64_ok_iff _ _ _ _).mpr ⟨?_, rfl⟩, rfl⟩
  simp only [SvmState.readU64, SvmState.readU32, hMem]
set_option hygiene false in
/-- Close `PureMemOnly` goals of read-only `do` programs by structural decomposition into the
`pmo_*` leaf lemmas (`bind`, `if`/`match` splits, loads, guards, cursors, account parsing). -/
local macro "pmo_auto" : tactic => `(tactic| repeat' first
  | with_reducible exact pmo_pure _
  | with_reducible exact pmo_require _ _
  | with_reducible exact pmo_rawLoadU8 _
  | with_reducible exact pmo_rawLoadU64 _
  | with_reducible exact pmo_nextCursor _
  | with_reducible exact pmo_skipAccounts _ _
  | with_reducible exact pmo_parse6 _
  | with_reducible exact pmo_resolveDup _ _ _ _
  | with_reducible refine pmo_bind ?_ fun _ => ?_
  | split
  | exact pmo_requireNonDup _ _)
private theorem pmo_nextCursor (acc : AccountView) : PureMemOnly (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  pmo_auto
private theorem pmo_skipAccounts (cur rem : UInt64) : PureMemOnly (Input.skipAccounts cur rem) := by
  rw [Input.skipAccounts]
  by_cases h : rem = 0
  · rw [dite_eq_left h]
    exact pmo_pure cur
  · rw [dite_eq_right h]
    exact pmo_bind (pmo_nextCursor cur) fun nxt => pmo_skipAccounts nxt (rem - 1)
termination_by rem.toNat
decreasing_by
  have : rem.toNat ≠ 0 := fun hz => h ((UInt64.toNat_inj (b := 0)).mp hz)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (rem - 1).toNat < rem.toNat
  rw [toNat_sub_eq (by omega), h1]
  omega
private theorem pmo_parse6 (input : Ptr) : PureMemOnly (Input.parse6 input) := by
  unfold Input.parse6 Input.numAccounts
  pmo_auto
private theorem pmo_requireNonDup (acc : AccountView) (err : UInt64) :
    PureMemOnly (AccountView.requireNonDup acc err) :=
  pmo_bind (pmo_rawLoadU8 acc) fun _ => pmo_require _ err
private theorem pmo_resolveDup (acc : AccountView) (prevIdx : UInt8) (prevAcc : AccountView)
    (err : UInt64) : PureMemOnly (AccountView.resolveDup acc prevIdx prevAcc err) := by
  unfold AccountView.resolveDup
  pmo_auto
private theorem pmo_checkWritable (acc : AccountView) (err : UInt64) :
    PureMemOnly (LeanSVM.Verify.checkWritable acc err) := by
  unfold LeanSVM.Verify.checkWritable AccountView.requireWritable AccountView.isWritable
  pmo_auto
private theorem pmo_requireKeyEq (p1 p2 err : Ptr) :
    PureMemOnly (LeanSVM.requireKeyEq p1 p2 err) := by
  unfold LeanSVM.requireKeyEq pubkeyEq
  pmo_auto
private theorem pmo_checkOwnedMagic (acc : AccountView) (progId exactLen : UInt64)
    (magic : UInt32) (err : UInt64) :
    PureMemOnly (LeanSVM.Verify.checkOwnedMagic acc progId exactLen magic err) :=
  pmo_bind
    (pmo_bind (pmo_requireKeyEq _ progId Err.illegalOwner) fun _ =>
      pmo_bind (pmo_rawLoadU64 _) fun dlen =>
      pmo_require (dlen == exactLen) Err.invalidAccountData)
    fun _ => pmo_bind (pmo_rawLoadU32 _) fun m => pmo_require (m == magic) err
local instance {a : AccountView} {pid sz : UInt64} {magic : UInt32} {err : UInt64} :
    SvmPeel.PureOp (checkOwnedMagic a pid sz magic err) :=
  ⟨fun s r t h => (pmo_checkOwnedMagic _ _ _ _ _ s s r t rfl h).2⟩
local instance {a b err : Ptr} : SvmPeel.PureOp (requireKeyNe a b err) :=
  ⟨fun _ _ _ h => ((requireKeyNe_ok_iff _ _ _ _ _).mp h).2⟩
local instance {base pk err : Ptr} : SvmPeel.PureOp (PortfolioHeader.require_dex base pk err) :=
  ⟨fun _ _ _ h => ((PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp h).2⟩
local instance {base pk err : Ptr} : SvmPeel.PureOp (PortfolioHeader.require_owner base pk err) :=
  ⟨fun _ _ _ h => ((PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp h).2⟩
local instance {base pk err : Ptr} : SvmPeel.PureOp (PortfolioHeader.require_matcherCtx base pk err) :=
  ⟨fun _ _ _ h => ((PortfolioHeader.require_matcherCtx_ok_iff _ _ _ _ _).mp h).2⟩
local macro "peel_check " h:ident " with " hCheck:ident : tactic =>
  `(tactic| (have peeled := SvmPeel.bind_pureM_ok $h
             clear $h
             rcases peeled with ⟨⟨⟩, $hCheck, $h⟩))
local macro "peel_guard " h:ident " with " guard:ident : tactic =>
  `(tactic| (have peeled := SvmPeel.bind_require_ok $h
             clear $h
             rcases peeled with ⟨$guard, $h⟩))
private theorem pmo_tradePrefixUnpack (input : Ptr) :
    PureMemOnly (Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input) := by
  unfold Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack
  pmo_auto
private theorem pmo_tradeWithMatcherPrefixUnpack (input : Ptr) :
    PureMemOnly (Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack input) := by
  unfold Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack
    LeanSVM.Verify.unpack6 Input.parseStrict6
  pmo_auto
private theorem activeLockedSum_eq_legSum (s : SvmState) (p : Ptr) (a : ChainAcct)
    (hSlots : ∀ j : Nat, j < 8 →
      portfolioLayout.readSlotBytes a.data j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    activeLockedSum s p = _root_.Percolator.Verify.TypedChainComposition.legSum Leg.lockedMm a := by
  unfold activeLockedSum _root_.Percolator.Verify.TypedChainComposition.legSum
  rw [show MAX_LEGS.toNat = 8 from rfl]
  exact congrArg List.sum (List.map_congr_left fun j hj =>
    congrArg (fun L : Leg => if L.active = 0 then 0 else L.lockedMm.toNat) (hSlots j (List.mem_range.mp hj)).symm)
private theorem pflExact_of_readBytes {s : SvmState} {p : Ptr} {a : ChainAcct}
    (hHdr : PortfolioHeader.readBytes a.data = PortfolioHeader.read s p)
    (hSlots : ∀ j : Nat, j < 8 →
      portfolioLayout.readSlotBytes a.data j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    PflExact s p ↔ PflMmExact a := by
  unfold PflExact PflMmExact pflOf
  rw [← hHdr, activeLockedSum_eq_legSum s p a hSlots]
private theorem slotAcct_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} {b : TxSlotBundle c metas signers ix progId k}
    {i : Fin k} {a : ChainAcct} (h : c.accts (b.key i) = some a) : b.acct i = a := by
  simp [TxSlotBundle.acct, Chain.acctOrEmpty, h]
private theorem readStruct_commitTx {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {α : Type} (codec : TypedStructCodec α) {sPost : SvmState} {i : Fin k}
    (hnd : b.nonDup i = true) {old : ChainAcct}
    (hOld : c.accts (b.key i) = some old) (hSz : codec.size.toNat ≤ old.data.size)
    (hw : metaIsWritable metas (b.key i) = true)
    (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) :
    ∃ a, (commitTx c metas signers sPost).accts (b.key i) = some a ∧
      a.owner = old.owner ∧ a.data.size = old.data.size ∧ a.executable = old.executable ∧
      codec.readBytes a.data = codec.read sPost (b.dataPtr i.val) := by
  have hr := (TxCommitFrame.readback_of_header ⟨hnd, hw⟩ hHdr).1
  have he := slotAcct_eq hOld
  exact ⟨_, hr.lookup, hr.owner_eq.trans (congrArg ChainAcct.owner he),
    hr.data_size_eq.trans (congrArg (fun a => a.data.size) he),
    hr.executable_eq.trans (congrArg ChainAcct.executable he),
    hr.readStruct codec (by rwa [he])⟩
private theorem portfolio_commitTx_pres {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {sPost : SvmState} {i : Fin k}
    (hw : TxCommitFrame.WritableSlot b i) {old : ChainAcct}
    (hOld : c.accts (b.key i) = some old) (hIs : IsPflAcct progId old)
    (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
    (hPres : PflPres b.sPre sPost (b.dataPtr i.val)) :
    ∃ a, (commitTx c metas signers sPost).accts (b.key i) = some a ∧
      IsPflAcct progId a ∧ (pflOf a).dex = (pflOf old).dex ∧
      (PflMmExact old → PflMmExact a) := by
  have he := slotAcct_eq hOld
  have hFit : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size :=
    Nat.le_of_eq (by rw [he, hIs.2.1, portfolioLayout_totalSize])
  obtain ⟨hPre, hLegs, _⟩ := portfolioLayout.readBytes_pre b hw.1 hFit
  rw [he] at hPre hLegs
  have hr := (TxCommitFrame.readback_of_header hw hHdr).1
  obtain ⟨hPost, hLegs'⟩ := hr.readArray portfolioLayout hFit
  change PortfolioHeader.readBytes _ = PortfolioHeader.read b.sPre (b.dataPtr i.val) at hPre
  change PortfolioHeader.readBytes _ = PortfolioHeader.read sPost (b.dataPtr i.val) at hPost
  refine ⟨_, hr.lookup, ⟨hr.owner_eq.trans (he ▸ hIs.1),
    hr.data_size_eq.trans (he ▸ hIs.2.1), ?_⟩, ?_, fun h => ?_⟩
  · exact (congrArg PortfolioHeader.magic hPost).trans (hPres.1.trans ((congrArg _ hPre).symm.trans hIs.2.2))
  · exact (congrArg PortfolioHeader.dex hPost).trans (hPres.2.1.trans (congrArg _ hPre).symm)
  · exact (pflExact_of_readBytes hPost hLegs').mp
      (hPres.2.2 ((pflExact_of_readBytes hPre hLegs).mpr h))
/-- Lift an account predicate by checking only the canonical dirty slots.
    The predicate must hold on newly materialized empty accounts and be independent of lamports. -/
theorem commitTx_preserves_pred_of_dirtySlots
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    (P : Pubkey → ChainAcct → Prop)
    (hLam : ∀ key a lam, P key a → P key { a with lamports := lam })
    (hEmpty : ∀ key lam, P key (emptyChainAcct key lam))
    (hOld : ∀ key a, c.accts key = some a → P key a)
    {sPost : SvmState} {dirty : List Nat}
    (hMem : MemStackOr b.sPre sPost (b.inDirtySlots dirty))
    (hDirty : ∀ i : Fin k, i.val ∈ dirty → b.nonDup i = true →
      ∀ a, (commitTx c metas signers sPost).accts (b.key i) = some a → P (b.key i) a) :
    ∀ key a, (commitTx c metas signers sPost).accts key = some a → P key a := by
  refine commitTx_preserves_universal_acct_pred P hLam hEmpty c metas signers ix progId
    defaultCpiHandler sPost (b.inDirtySlots dirty) b.hB hOld ?_ ?_
  · intro x hx hClean
    have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact hMem x (fun h => h.elim (fun hs => by omega) hClean)
  · rintro _ j hj rfl nd hw ⟨x, hx, i, hi, hnd, hix⟩
    have hx' := inSlotHeaderOrData_sub_inSlotFull
      (serializeTx_slot_info c metas signers ix progId b.hB hj nd).2.1 hx
    have he : j = i.val := Classical.byContradiction fun hne =>
      inSlotFull_disjoint_of_ne c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) hj (Ne.symm hne) (b.hNonDup i hnd) nd hx' hix
    subst j
    exact hDirty i hi hnd _ (commitTx_writable_at_slot c metas signers sPost hw hj rfl nd)
/-- Shared `commitTx` StepFacts lifter for BOTH Op 11 (`handleTrade`) and Op 23 (`handleTradeWithMatcher`). -/
private theorem commitTx_tradeOps_stepFacts {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {k : Nat}
    (b : TxSlotBundle c metas signers ix w.progId k) {sPost : SvmState}
    {iDex iPfl1 iPfl2 : Fin k}
    (hNdD : b.nonDup iDex = true) (hNdP1 : b.nonDup iPfl1 = true) (hNdP2 : b.nonDup iPfl2 = true)
    (hWD : metaIsWritable metas (b.key iDex) = true)
    (hWP1 : metaIsWritable metas (b.key iPfl1) = true)
    (hWP2 : metaIsWritable metas (b.key iPfl2) = true)
    {dAcct p1Acct p2Acct : ChainAcct}
    (hOldD : c.accts (b.key iDex) = some dAcct) (hIsD : IsDexAcct w.progId dAcct)
    (hOldP1 : c.accts (b.key iPfl1) = some p1Acct) (hIsP1 : IsPflAcct w.progId p1Acct)
    (hOldP2 : c.accts (b.key iPfl2) = some p2Acct) (hIsP2 : IsPflAcct w.progId p2Acct)
    (hHdrD : AccMemUnchanged b.sPre sPost (b.slotPtr iDex.val) 88)
    (hHdrP1 : AccMemUnchanged b.sPre sPost (b.slotPtr iPfl1.val) 88)
    (hHdrP2 : AccMemUnchanged b.sPre sPost (b.slotPtr iPfl2.val) 88)
    (hDPres : DexPres (Dex.read b.sPre (b.dataPtr iDex.val)) (Dex.read sPost (b.dataPtr iDex.val)))
    (hP1Pres : PflPres b.sPre sPost (b.dataPtr iPfl1.val))
    (hP2Pres : PflPres b.sPre sPost (b.dataPtr iPfl2.val))
    {mktSlots : List (Fin k)}
    (hMktSpec : ∀ im ∈ mktSlots,
      b.nonDup im = true ∧ metaIsWritable metas (b.key im) = true ∧
      (∃ mAcct : ChainAcct, c.accts (b.key im) = some mAcct ∧ IsMktAcct w.progId mAcct ∧
        (mktOf mAcct).dex = b.key iDex) ∧
      AccMemUnchanged b.sPre sPost (b.slotPtr im.val) 88 ∧
      MktPres (Market.read b.sPre (b.dataPtr im.val)) (Market.read sPost (b.dataPtr im.val)))
    {dirty : List Nat}
    (hMem : MemStackOr b.sPre sPost (b.inDirtySlots dirty))
    (hDirtyCases : ∀ i : Fin k, b.nonDup i = true → i.val ∈ dirty →
      i = iDex ∨ i = iPfl1 ∨ i = iPfl2 ∨ i ∈ mktSlots ∨
      (b.key i ≠ w.vaultKey ∧
       (∃ oa : ChainAcct, c.accts (b.key i) = some oa ∧ oa.owner ≠ w.progId) ∧
       ∀ a', (commitTx c metas signers sPost).accts (b.key i) = some a' →
         a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET))
    (hInv : w.Inv c) :
    StepFacts w (.live .trade) c (commitTx c metas signers sPost) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := id hInv
  let Dirty (key : Pubkey) := ∃ i : Fin k, i.val ∈ dirty ∧ b.nonDup i = true ∧ b.key i = key
  have hClean {key : Pubkey} {old : ChainAcct} (hOld : c.accts key = some old)
      (hKey : ¬ Dirty key) : (commitTx c metas signers sPost).accts key = some old := by
    rw [← hOld]
    exact b.commitTx_untouched_of_memStackOr rfl hMem
      (fun i nd eq mem => hKey ⟨i, mem, nd, eq⟩) (by simp [hOld])
  have ⟨d', hd', hDOwn, hDSz, _, hDRead⟩ :=
    readStruct_commitTx b (svm_codec Dex) hNdD hOldD (Nat.le_of_eq hIsD.2.1.symm) hWD hHdrD
  have hDPre : dexOf dAcct = Dex.read b.sPre (b.dataPtr iDex.val) := slotAcct_eq hOldD ▸
    Dex.readBytes_eq_read_pre b hNdD ((slotAcct_eq hOldD).symm ▸ Nat.le_of_eq hIsD.2.1.symm)
  have hDex : DexPres (dexOf dAcct) (dexOf d') := hDPre ▸ (show dexOf d' = _ from hDRead) ▸ hDPres
  have hIsDex' : IsDexAcct w.progId d' :=
    ⟨hDOwn.trans hIsD.1, hDSz.trans hIsD.2.1, hDex.1.trans hIsD.2.2⟩
  have hClash {α : Type} (f : ChainAcct → α) {db : AccountDb} {key : Pubkey} {a a' : ChainAcct} {x y : α}
      (ha : db.accts key = some a') (hb : db.accts key = some a) (h1 : f a' = x) (h2 : f a = y)
      (hxy : x ≠ y) : False := hxy (h1.symm.trans (Option.some.inj (ha.symm.trans hb) ▸ h2))
  have hPortfolio {i : Fin k} {a : ChainAcct}
      (hw : TxCommitFrame.WritableSlot b i) (hOld : c.accts (b.key i) = some a)
      (hIs : IsPflAcct w.progId a)
      (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
      (hPres : PflPres b.sPre sPost (b.dataPtr i.val)) :
      DirtyOK w c (commitTx c metas signers sPost) (b.key i) := by
    obtain ⟨post, hPost, hIs', hLink, hMm⟩ := portfolio_commitTx_pres b hw hOld hIs hHdr hPres
    refine ⟨fun _ ha hm _ => (hClash (·.data.size) ha hPost hm.2.1 hIs'.2.1 (by decide)).elim,
      fun a' ha _ hd => ?_, fun _ ha hm _ => (hClash (·.data.size) ha hOld hm.2.1 hIs.2.1 (by decide)).elim,
      fun _ ha hr => (hClash (byteArrayReadU32 ·.data 0) ha hOld hr.2.2 hIs.2.2 (by decide)).elim⟩
    cases Option.some.inj (ha.symm.trans hPost)
    exact hMm (hPf _ _ hOld hIs (hLink.symm.trans hd))
  refine stepFacts_core hInv Dirty (fun key a hk ha => ⟨a, hClean ha hk, rfl, rfl⟩) ?_ ?_ ?_
  · intro key hk hOld a hPost
    exact commitTx_preserves_pred_of_dirtySlots b
      (fun key a => c.accts key = none → ¬ Dirty key → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ h he => by rw [h] at he; cases he) hMem
      (fun i hi nd _ _ _ h => False.elim (h ⟨i, hi, nd, rfl⟩)) key a hPost hOld hk
  · rintro key ⟨i, hi, nd, rfl⟩
    rcases hDirtyCases i nd hi with rfl | rfl | rfl | hm | ⟨_, ⟨old, hOld, hNe⟩, hRet⟩
    · exact DirtyOK.sized hOldD hd' (by rw [hIsD.2.1]; decide)
        (by rw [hIsDex'.2.1]; decide) (by rw [hIsDex'.2.1]; decide)
        (fun hr => absurd (hr.2.2.symm.trans hIsD.2.2) (by decide))
    · exact hPortfolio ⟨hNdP1, hWP1⟩ hOldP1 hIsP1 hHdrP1 hP1Pres
    · exact hPortfolio ⟨hNdP2, hWP2⟩ hOldP2 hIsP2 hHdrP2 hP2Pres
    · obtain ⟨nd, hw, ⟨old, hOld, hIs, _⟩, hHdr, hPres⟩ := hMktSpec i hm
      have hFit : Market.size.toNat ≤ old.data.size := Nat.le_of_eq hIs.2.1.symm
      obtain ⟨post, hPost, hOwner, hSize, _, hRead⟩ :=
        readStruct_commitTx b (svm_codec Market) nd hOld hFit hw hHdr
      have hPre : mktOf old = Market.read b.sPre (b.dataPtr i.val) :=
        slotAcct_eq hOld ▸ Market.readBytes_eq_read_pre b nd ((slotAcct_eq hOld).symm ▸ hFit)
      have hPres' : MktPres (mktOf old) (mktOf post) := hPre ▸ (show mktOf post = _ from hRead) ▸ hPres
      have hIs' : IsMktAcct w.progId post :=
        ⟨hOwner.trans hIs.1, hSize.trans hIs.2.1, hPres'.1.trans hIs.2.2⟩
      refine ⟨fun a ha _ hd => ?_,
        fun _ ha hp _ => (hClash (·.data.size) ha hPost hp.2.1 hIs'.2.1 (by decide)).elim, fun a ha _ hd => ?_,
        fun _ ha hr => (hClash (byteArrayReadU32 ·.data 0) ha hOld hr.2.2 hIs.2.2 (by decide)).elim⟩
      · cases Option.some.inj (ha.symm.trans hPost)
        exact hPres'.2.2.2.2.2.2.2 (hMk _ _ hOld hIs (hPres'.2.1.symm.trans hd))
      · cases Option.some.inj (ha.symm.trans hOld)
        exact ⟨post, hPost, Or.inl ⟨hIs', hPres'.2.1.trans hd, hPres'.2.2.2.2.2.2.1⟩⟩
    · refine ⟨fun a ha hm _ => (hRet a ha).elim (fun _ => absurd hm.2.1 (by omega : a.data.size ≠ 464))
          fun hM => absurd (hM.symm.trans hm.2.2) (by decide),
        fun a ha hp _ => (hRet a ha).elim (fun _ => absurd hp.2.1 (by omega : a.data.size ≠ 976))
          fun hM => absurd (hM.symm.trans hp.2.2) (by decide),
        fun _ ha hm _ => hClash (·.owner) ha hOld hm.1 rfl (Ne.symm hNe) |>.elim,
        fun _ ha hr => hClash (·.owner) ha hOld hr.1 rfl (Ne.symm hNe) |>.elim⟩
  · intro d v hd hv hIsD0 hVk hBk hIsV hMint hOwn hDel hBack
    have hVault : ¬ Dirty w.vaultKey := by
      rintro ⟨i, hi, nd, hk⟩
      have hv' : c.accts (b.key i) = some v := hk ▸ hv
      rcases hDirtyCases i nd hi with rfl | rfl | rfl | hm | ⟨hNeV, _, _⟩
      · exact hClash (·.data.size) hOldD hv' hIsD.2.1 hIsV.2.1 (by decide)
      · exact hClash (·.data.size) hOldP1 hv' hIsP1.2.1 hIsV.2.1 (by decide)
      · exact hClash (·.data.size) hOldP2 hv' hIsP2.2.1 hIsV.2.1 (by decide)
      · obtain ⟨_, _, ⟨a, ha, hIs, _⟩, _, _⟩ := hMktSpec i hm
        exact hClash (·.data.size) ha hv' hIs.2.1 hIsV.2.1 (by decide)
      · exact hNeV hk
    have hv' := hClean hv hVault
    by_cases hk : b.key iDex = w.dexKey
    · have he := Option.some.inj (hOldD.symm.trans (hk.symm ▸ hd))
      subst d
      refine ⟨d', v, hk ▸ hd', hIsDex', hDex.2.2.1.trans hVk, hDex.2.2.2.2 hBk,
        hDex.2.1, hv', hIsV, hMint.trans hDex.2.1.symm, hOwn, hDel, ?_, ?_, fun _ => Nat.le_refl _⟩
      · rwa [hDex.2.2.2.1]
      · rw [hDex.2.2.2.1]
        exact Nat.le_refl _
    · have hd' : (commitTx c metas signers sPost).accts w.dexKey = some d := by
        apply hClean hd
        rintro ⟨i, hi, nd, he⟩
        have hd'' : c.accts (b.key i) = some d := he ▸ hd
        rcases hDirtyCases i nd hi with rfl | rfl | rfl | hm | ⟨_, ⟨a, ha, hNe⟩, _⟩
        · exact hk he
        · exact hClash (·.data.size) hOldP1 hd'' hIsP1.2.1 hIsD0.2.1 (by decide)
        · exact hClash (·.data.size) hOldP2 hd'' hIsP2.2.1 hIsD0.2.1 (by decide)
        · obtain ⟨_, _, ⟨a, ha, hIs, _⟩, _, _⟩ := hMktSpec i hm
          exact hClash (·.data.size) ha hd'' hIs.2.1 hIsD0.2.1 (by decide)
        · exact hClash (·.owner) ha hd'' rfl hIsD0.1 hNe
      exact ⟨d, v, hd', hIsD0, hVk, hBk, rfl, hv', hIsV, hMint, hOwn, hDel, hBack,
        Nat.le_refl _, fun _ => Nat.le_refl _⟩
private theorem memBelowSpOr_quad_to_dirtyDataSlots {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {sPost : SvmState} {iD iM iPL iPS : Fin k}
    (hNdD : b.nonDup iD = true) (hNdM : b.nonDup iM = true)
    (hNdPL : b.nonDup iPL = true) (hNdPS : b.nonDup iPS = true)
    (hSzD : Dex.size.toNat ≤ (b.acct iD).data.size)
    (hSzM : Market.size.toNat ≤ (b.acct iM).data.size)
    (hSzPL : PflOff.size.toNat ≤ (b.acct iPL).data.size)
    (hSzPS : PflOff.size.toNat ≤ (b.acct iPS).data.size)
    {dirty : List Nat} (hiD : iD.val ∈ dirty) (hiM : iM.val ∈ dirty)
    (hiPL : iPL.val ∈ dirty) (hiPS : iPS.val ∈ dirty)
    (hPreSp : b.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMem : MemBelowBoundOr b.sPre.stackSp.toNat b.sPre sPost
      (QuadWall (b.dataPtr iD.val) (b.dataPtr iM.val) (b.dataPtr iPL.val) (b.dataPtr iPS.val))) :
    MemStackOr b.sPre sPost (b.inDirtyDataSlots dirty) := by
  refine memBelowBound_toMemStackOr hPreSp (hMem.weaken (Nat.le_refl _) fun x hx => ?_)
  have hIn {idx : Fin k} {sz : UInt64} (hnd : b.nonDup idx = true) (hmem : idx.val ∈ dirty)
      (hle : sz.toNat ≤ (b.acct idx).data.size) (hsp : inSpan (b.dataPtr idx.val) sz x) :
      b.inDirtyDataSlots dirty x :=
    ⟨idx, hmem, hnd, hsp.1, Nat.lt_of_lt_of_le hsp.2 (by omega)⟩
  exact hx.elim (hIn hNdD hiD hSzD) fun h => h.elim (hIn hNdM hiM hSzM) fun h =>
    h.elim (hIn hNdPL hiPL hSzPL) (hIn hNdPS hiPS hSzPS)
private theorem stackAlloc_stepB {sz : UInt64} {s s' : SvmState} {p : Ptr}
    (hAlign : ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8) = sz)
    (hFit : sz.toNat ≤ s.stackSp.toNat) (h : stackAlloc sz s = .ok p s') :
    p.toNat + sz.toNat = s.stackSp.toNat ∧ StepOKB s s' sz.toNat := by
  obtain ⟨hp, rfl⟩ := (stackAlloc_ok_iff ..).mp h
  rw [hAlign] at hp
  have hSub : p.toNat = s.stackSp.toNat - sz.toNat := hp ▸ toNat_sub_eq hFit
  exact ⟨by omega, ⟨by change _ ≤ p.toNat; omega, by change p.toNat ≤ _; omega⟩,
    fun _ _ => rfl, rfl⟩
private theorem StepOKB.append_stackStore {s t u : SvmState} {k : Nat} (h : StepOKB s t k)
    (hw : MemBelowBoundOr s.stackSp.toNat t u (fun _ => False) ∧
      u.stackSp = t.stackSp ∧ u.slot = t.slot) : StepOKB s u k := by
  exact ⟨StackStep.of_sp h.1 hw.2.1, MemBelowBoundOr.trans_same h.2.1 hw.1, hw.2.2.trans h.2.2⟩
private theorem mkt_dex_of_req {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    {iM iD : Fin k} (hndM : b.nonDup iM = true) (hndD : b.nonDup iD = true)
    {mA : ChainAcct} (hmSome : c.accts (b.key iM) = some mA) (hmSz : Market.size.toNat ≤ mA.data.size)
    (hReq : readPubkey b.sPre (b.dataPtr iM.val + Market.dexOff) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr iD.val))) :
    (mktOf mA).dex = b.key iD := by
  have hPre := Market.readBytes_eq_read_pre b hndM (slotAcct_eq hmSome ▸ hmSz)
  rw [slotAcct_eq hmSome] at hPre
  exact (congrArg Market.dex hPre).trans (hReq.trans (b.lift_read_keyPtr hndD))
private theorem pfl_dex_of_req {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    {iP iD : Fin k} (hndP : b.nonDup iP = true) (hndD : b.nonDup iD = true)
    {pA : ChainAcct} (hpSome : c.accts (b.key iP) = some pA) (hpSz : PflOff.size.toNat ≤ pA.data.size)
    (hReq : readPubkey b.sPre (b.dataPtr iP.val + PortfolioHeader.dexOff) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr iD.val))) :
    (pflOf pA).dex = b.key iD := by
  have hPre := PortfolioHeader.readBytes_eq_read_pre b hndP
    (slotAcct_eq hpSome ▸ Nat.le_trans (by decide) hpSz)
  rw [slotAcct_eq hpSome] at hPre
  exact (congrArg PortfolioHeader.dex hPre).trans (hReq.trans (b.lift_read_keyPtr hndD))
private theorem PflPres.of_sPreCpi {d m p : Ptr} (pf : PFrame d m p)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) (hCpi : VerifyCpiHandler)
    {s' : SvmState} (h : PflPres (b.sPreCpi hCpi) s' p) : PflPres b.sPre s' p :=
  have ⟨hHdr, hLegs⟩ := pfl_reads_of_unchanged (s' := b.sPreCpi hCpi) pf.vp
    fun x _ => congrFun (b.sPreCpi_mem hCpi).symm x
  (PflPres.of_reads hHdr hLegs).trans h
private def tradeBody {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (b : Percolator.Core.TradeAndLiqOps.TradePrefixAccs.Bundle c metas signers ix progId)
    (mode : UInt8) (qty execPrice trailStart nAccs : UInt64) : SolanaM Unit := do
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 (b.tx.slotPtr 1)
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 b.tx.progIdPtr
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 1
  storeU64 freshCtx 24 trailStart
  storeU64 freshCtx 32 (if nAccs > 6 then nAccs - 6 else 0)
  let args ← stackAlloc 40
  storeU64 args 0 (AccountView.keyPtr (b.tx.slotPtr 1))
  storeU64 args 8 mode.toUInt64
  storeU8 args 9 1
  storeU64 args 16 qty
  storeU64 args 24 execPrice
  storeU64 args 32 freshCtx
  if (mode == 4) = true then
      tradeNettedCore (AccountView.dataPtr (b.tx.slotPtr 0)) (AccountView.dataPtr (b.tx.slotPtr 1))
        (AccountView.dataPtr (b.tx.slotPtr 2)) (AccountView.dataPtr (b.tx.slotPtr 4)) args
    else
      tradeCore (AccountView.dataPtr (b.tx.slotPtr 0)) (AccountView.dataPtr (b.tx.slotPtr 1))
        (AccountView.dataPtr (b.tx.slotPtr 2)) (AccountView.dataPtr (b.tx.slotPtr 4)) args
private theorem handleTrade_body_spec {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hCpi : VerifyCpiHandler)
    (b : Percolator.Core.TradeAndLiqOps.TradePrefixAccs.Bundle c metas signers ix progId)
    {mode : UInt8} {qty execPrice trailStart nAccs : UInt64} {sPost : SvmState}
    (hSz0 : Dex.size.toNat ≤ (b.tx.acct ⟨0, by decide⟩).data.size)
    (hSz1 : Market.size.toNat ≤ (b.tx.acct ⟨1, by decide⟩).data.size)
    (hSz2 : PflOff.size.toNat ≤ (b.tx.acct ⟨2, by decide⟩).data.size)
    (hSz4 : PflOff.size.toNat ≤ (b.tx.acct ⟨4, by decide⟩).data.size)
    (qf : QuadFrame (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4))
    (hRun : tradeBody b mode qty execPrice trailStart nAccs (b.tx.sPreCpi hCpi) = .ok () sPost) :
    DexPres (Dex.read b.tx.sPre (b.tx.dataPtr 0)) (Dex.read sPost (b.tx.dataPtr 0)) ∧
    MktPres (Market.read b.tx.sPre (b.tx.dataPtr 1)) (Market.read sPost (b.tx.dataPtr 1)) ∧
    PflPres b.tx.sPre sPost (b.tx.dataPtr 2) ∧
    PflPres b.tx.sPre sPost (b.tx.dataPtr 4) ∧
    MemStackOr b.tx.sPre sPost (b.tx.inDirtyDataSlots [0, 1, 2, 4]) := by
  unfold tradeBody at hRun
  have hR0 : StackRoom (b.tx.sPreCpi hCpi) 2688 := ⟨(by decide : 2688 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩
  have hWr64 {cap n : Nat} {sa sb : SvmState} {base off v : UInt64}
      (hB : base.toNat + n ≤ (b.tx.sPreCpi hCpi).stackSp.toNat) (hO : off.toNat + 8 ≤ n)
      (hPre : StepOKB (b.tx.sPreCpi hCpi) sa cap) (hSt : storeU64 base off v sa = .ok () sb) :=
    hPre.append_stackStore (stackStoreU64_below hR0.2 (by omega) hSt)
  have hWr8 {cap n : Nat} {sa sb : SvmState} {base off : UInt64} {v : UInt8}
      (hB : base.toNat + n ≤ (b.tx.sPreCpi hCpi).stackSp.toNat) (hO : off.toNat + 1 ≤ n)
      (hPre : StepOKB (b.tx.sPreCpi hCpi) sa cap) (hSt : storeU8 base off v sa = .ok () sb) :=
    hPre.append_stackStore (stackStoreU8_below hR0.2 (by omega) hSt)
  pbind' hRun mktArr _ hAllocA
  obtain ⟨hArr, hSt⟩ := stackAlloc_stepB (by decide) (hR0.mono (by decide)).1 hAllocA
  pbind' hRun _ _ hb
  replace hSt := hWr64 (Nat.le_of_eq hArr) (by decide) hSt hb
  pbind' hRun freshCtx sFc hAllocB
  obtain ⟨hFc, hStB⟩ := stackAlloc_stepB (sz := 40) (by decide)
    (hSt.1.room_after (need := 40) (hR0.mono (by decide))).1 hAllocB
  have hFcB := Nat.le_trans (Nat.le_of_eq hFc) hSt.1.2
  replace hSt := hSt.trans hStB
  iterate 5
    fs hRun _ _ hb hSt (hWr64 hFcB (by decide) hSt)
  pbind' hRun args _ hAllocC
  obtain ⟨hArgs, hStC⟩ := stackAlloc_stepB (sz := 40) (by decide)
    (hSt.1.room_after (need := 40) (hR0.mono (by decide))).1 hAllocC
  have hArgB := Nat.le_trans (Nat.le_of_eq hArgs) hSt.1.2
  replace hSt := hSt.trans hStC
  iterate 2
    pbind' hRun _ _ hb
    replace hSt := hWr64 hArgB (by decide) hSt hb
  pbind' hRun _ _ hb
  replace hSt := hWr8 hArgB (by decide) hSt hb
  iterate 2
    pbind' hRun _ _ hb
    replace hSt := hWr64 hArgB (by decide) hSt hb
  fs hRun _ sPreCore hb hStPreCore (hWr64 hArgB (by decide) hSt)
  have hUnPre := hStPreCore.quad_unchanged qf hR0.2
  have hSpCore : StackRoom sPreCore 2600 := hStPreCore.1.room_after (need := 2600) (k := 88) hR0
  by_cases hm4 : (mode == 4) = true
  all_goals simp only [hm4, Bool.false_eq_true, ↓reduceIte] at hRun
  obtain ⟨hD, hM, hPL, hPS, hMem, -⟩ := tradeNettedCore_spec qf hSpCore hRun
  rotate_left
  obtain ⟨hD, hM, hPL, hPS, hMem, -⟩ := tradeCore_spec qf (hSpCore.mono (by omega)) hRun
  all_goals
    have hMemCpi : MemBelowSpOr (b.tx.sPreCpi hCpi) sPost
        (QuadWall (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4)) :=
      hStPreCore.weaken.trans_same hMem hStPreCore.1.2
    have hMemPre : MemBelowBoundOr b.tx.sPre.stackSp.toNat b.tx.sPre sPost
        (QuadWall (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4)) :=
      fun x hx => (hMemCpi x hx).trans (congrFun (b.tx.sPreCpi_mem hCpi) x)
    have hm := b.tx.sPreCpi_mem hCpi
    have hDR : Dex.read sPreCore (b.tx.dataPtr 0) = Dex.read b.tx.sPre (b.tx.dataPtr 0) :=
      hUnPre.1.trans (Dex.read_eq_of_mem_agree qf.pfL.vd (fun x _ => congrFun hm x))
    have hMR : Market.read sPreCore (b.tx.dataPtr 1) = Market.read b.tx.sPre (b.tx.dataPtr 1) :=
      hUnPre.2.1.trans (Market.read_eq_of_mem_agree qf.pfL.vm (fun x _ => congrFun hm x))
    refine ⟨(congrArg (DexPres · _) hDR).mp hD, (congrArg (MktPres · _) hMR).mp hM,
      PflPres.of_sPreCpi qf.pfL b.tx hCpi (hUnPre.2.2.2.2.2.2.1.trans hPL),
      PflPres.of_sPreCpi qf.pfS b.tx hCpi (hUnPre.2.2.2.2.2.2.2.trans hPS), ?_⟩
    exact memBelowSpOr_quad_to_dirtyDataSlots b.tx b.dex_nonDup b.mkt_nonDup b.pflL_nonDup b.pflS_nonDup
      hSz0 hSz1 hSz2 hSz4 (by simp) (by simp) (by simp) (by simp) (Nat.le_refl _) hMemPre
private def tradeAfterPrice {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (b : TradePrefixAccs.Bundle c metas signers ix progId)
    (mode : UInt8) (qty execPrice : UInt64) : SolanaM Unit := do
  SolanaM.require (execPrice ≤ MAX_PRICE) PErr.invalidParams
  let nAccs ← numAccounts ACC_MEM_LO
  let trailStart ← if (if nAccs > 6 then nAccs - 6 else 0) > 0 then do
      let ownerSRaw ← AccountView.nextCursor (b.tx.slotPtr 4)
      AccountView.nextCursor ownerSRaw
    else pure 0
  tradeBody b mode qty execPrice trailStart nAccs
private theorem tradeAfterPrice_body {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {b : TradePrefixAccs.Bundle c metas signers ix progId}
    {mode : UInt8} {qty execPrice : UInt64} {s sPost : SvmState}
    (hRun : tradeAfterPrice b mode qty execPrice s = .ok () sPost) :
    ∃ nAccs trailStart, tradeBody b mode qty execPrice trailStart nAccs s = .ok () sPost := by
  unfold tradeAfterPrice at hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨nAccs, _, hRun⟩ := SvmPeel.bind_pureM_ok (hm := ⟨PureM.numAccounts _⟩) hRun
  by_cases hn : (if nAccs > 6 then nAccs - 6 else 0) > 0
  · simp only [hn, ↓reduceIte] at hRun
    obtain ⟨_, _, hRun⟩ := SvmPeel.bind_pureM_ok hRun
    obtain ⟨trailStart, _, hRun⟩ := SvmPeel.bind_pureM_ok hRun
    exact ⟨nAccs, trailStart, hRun⟩
  · simp only [hn, ↓reduceIte] at hRun
    obtain ⟨trailStart, _, hRun⟩ := SvmPeel.bind_pureM_ok hRun
    exact ⟨nAccs, trailStart, hRun⟩
/-- **Op 11 (`handleTrade`) obligation of `TradeOpsPres`.** -/
theorem handleTrade_pres (w : TypedWorld) : HandlerPres w .trade := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun
  change handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  pbind' hRun accs sUnp hUnp
  obtain ⟨hUnpTx, rfl⟩ :=
    pmo_tradePrefixUnpack ACC_MEM_LO _ (serializeTx c metas signers ix w.progId) _ _ (by rfl) hUnp
  rcases accs with ⟨dex, mkt, pflL, ownerL, pflS, ownerS, ixS, pid⟩
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := TradePrefixAccs.unpack_sound (progId := w.progId) hB hUnpTx
  dsimp only at hRun
  iterate 3 peel_check hRun with _h
  peel_check hRun with hWD
  peel_check hRun with hWM
  peel_check hRun with hWPL
  peel_check hRun with hWPS
  peel_check hRun with _h
  peel_check hRun with hOMD
  peel_check hRun with hOMM
  peel_check hRun with hOMPL
  peel_check hRun with hOMPS
  pbind' hRun _ _ hReqDM
  obtain ⟨hMktDexRaw, rfl⟩ := (Market.require_dex_ok_iff _ _ _ _ _).mp hReqDM
  pgets hRun
  obtain ⟨execPrice, hPrice⟩ :
      ∃ execPrice, tradeAfterPrice b _ _ execPrice (b.tx.sPreCpi hCpi) = .ok () sPost := by
    split at hRun
    all_goals
      obtain ⟨execPrice, _, hRun⟩ := SvmPeel.bind_pureM_ok hRun
      exact ⟨execPrice, hRun⟩
  obtain ⟨nAccs, trailStart, hRun⟩ := tradeAfterPrice_body hPrice
  -- Extract writable & owned+magic invariants from runtime checks
  have hW {i : Fin 6} (hnd : b.tx.nonDup i = true) {e : UInt64} {s' : SvmState}
      (h : checkWritable (b.tx.slotPtr i.val) e (b.tx.sPreCpi hCpi) = .ok () s') :=
    (b.tx.lift_checkWritable hnd (pmo_checkWritable _ _ (b.tx.sPreCpi hCpi) b.tx.sPre () _ rfl h).1).1
  have hOM {i : Fin 6} (hnd : b.tx.nonDup i = true) {n e : UInt64} {mg : UInt32} {s' : SvmState}
      (h4 : 4 ≤ n.toNat)
      (h : checkOwnedMagic (b.tx.slotPtr i.val) b.tx.progIdPtr n mg e (b.tx.sPreCpi hCpi) = .ok () s') :=
    (b.tx.lift_checkOwnedMagic hnd h4 (pmo_checkOwnedMagic _ _ _ _ _ (b.tx.sPreCpi hCpi) b.tx.sPre () _ rfl h).1).2
  obtain ⟨dAcct, hdSome, hdOwn, hdSz, hdMag, hdSv⟩ := hOM b.dex_nonDup (by decide) hOMD
  obtain ⟨mAcct, hmSome, hmOwn, hmSz, hmMag, hmSv⟩ := hOM b.mkt_nonDup (by decide) hOMM
  obtain ⟨pLAcct, hpLSome, hpLOwn, hpLSz, hpLMag, hpLSv⟩ := hOM b.pflL_nonDup (by decide) hOMPL
  obtain ⟨pSAcct, hpSSome, hpSOwn, hpSSz, hpSMag, hpSSv⟩ := hOM b.pflS_nonDup (by decide) hOMPS
  have hSz0 := (slotAcct_eq hdSome).symm ▸ Nat.le_of_eq hdSz.symm
  have hSz1 := (slotAcct_eq hmSome).symm ▸ Nat.le_of_eq hmSz.symm
  have hSz2 := (slotAcct_eq hpLSome).symm ▸ Nat.le_of_eq hpLSz.symm
  have hSz4 := (slotAcct_eq hpSSome).symm ▸ Nat.le_of_eq hpSSz.symm
  have hDM := b.tx.lift_disj_data (by decide) b.dex_nonDup b.mkt_nonDup hSz0 hSz1
  have qf : QuadFrame (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4) :=
    ⟨⟨hdSv, hmSv, hpLSv, hDM, b.tx.lift_disj_data (by decide) b.dex_nonDup b.pflL_nonDup hSz0 hSz2,
      b.tx.lift_disj_data (by decide) b.mkt_nonDup b.pflL_nonDup hSz1 hSz2⟩,
     ⟨hdSv, hmSv, hpSSv, hDM, b.tx.lift_disj_data (by decide) b.dex_nonDup b.pflS_nonDup hSz0 hSz4,
      b.tx.lift_disj_data (by decide) b.mkt_nonDup b.pflS_nonDup hSz1 hSz4⟩,
     b.tx.lift_disj_data (by decide) b.pflL_nonDup b.pflS_nonDup hSz2 hSz4⟩
  obtain ⟨hD_out, hM_out, hPL_out, hPS_out, hDirtyMem⟩ :=
    handleTrade_body_spec hCpi b hSz0 hSz1 hSz2 hSz4 qf hRun
  have hHdrU {idx : Fin 6} (hnd : b.tx.nonDup idx = true) :=
    b.tx.hdr_unchanged_of_inDirtyDataSlots hDirtyMem hnd
  have hPk {p q} (h : readPubkey (b.tx.sPreCpi hCpi) p = readPubkey (b.tx.sPreCpi hCpi) q) :
      readPubkey b.tx.sPre p = readPubkey b.tx.sPre q := h
  have hMktDex := mkt_dex_of_req b.tx b.mkt_nonDup b.dex_nonDup hmSome (Nat.le_of_eq hmSz.symm) (hPk hMktDexRaw)
  exact commitTx_tradeOps_stepFacts b.tx
    (iDex := ⟨0, by decide⟩) (iPfl1 := ⟨2, by decide⟩) (iPfl2 := ⟨4, by decide⟩)
    b.dex_nonDup b.pflL_nonDup b.pflS_nonDup (hW b.dex_nonDup hWD) (hW b.pflL_nonDup hWPL)
    (hW b.pflS_nonDup hWPS)
    hdSome ⟨hdOwn, hdSz, hdMag⟩
    hpLSome ⟨hpLOwn, hpLSz, hpLMag⟩
    hpSSome ⟨hpSOwn, hpSSz, hpSMag⟩
    (hHdrU b.dex_nonDup) (hHdrU b.pflL_nonDup) (hHdrU b.pflS_nonDup)
    hD_out hPL_out hPS_out
    (mktSlots := [⟨1, by decide⟩])
    (fun _ hm => by exact List.mem_singleton.mp hm ▸ ⟨b.mkt_nonDup, hW b.mkt_nonDup hWM,
      ⟨mAcct, hmSome, ⟨hmOwn, hmSz, hmMag⟩, hMktDex⟩, hHdrU b.mkt_nonDup, hM_out⟩)
    (dirty := [0, 1, 2, 4])
    (hDirtyMem.weaken (fun _ hx => b.tx.inDirtyDataSlots_sub_inDirtySlots hx))
    (fun i _ hi => by
      rcases i with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> (try simp at hi ⊢) <;> omega)
    hInv
/-! ### 6. Op 23 (`handleTradeWithMatcher_pres` & `handleTradeWithMatcher_h2b_im_enforced`) -/
section Op23Matcher
private theorem pmo_pubkeyIsZero (p : Ptr) :
    PureMemOnly (Percolator.Core.Kernels.pubkeyIsZero p) := by
  unfold Percolator.Core.Kernels.pubkeyIsZero
  exact pmo_bind (pmo_rawLoadU64 _) fun _ =>
    pmo_bind (pmo_rawLoadU64 _) fun _ =>
    pmo_bind (pmo_rawLoadU64 _) fun _ =>
    pmo_bind (pmo_rawLoadU64 _) fun _ => pmo_pure _
private theorem pmo_checkDistinctMarketIdLoop (mktArr : Ptr) (mid j count : UInt64) :
    PureMemOnly (checkDistinctMarketIdLoop mktArr mid j count) := by
  intro s1 s2 a s' hMem hOk
  rw [checkDistinctMarketIdLoop] at hOk ⊢
  by_cases h : j < count
  · rw [dite_eq_left h] at hOk ⊢
    exact (pmo_bind (pmo_rawLoadU64 _) fun prevMkt =>
      pmo_bind (pmo_bind (pmo_rawLoadU64 _) fun v => pmo_pure v) fun prevMid =>
      pmo_bind (pmo_require (prevMid != mid) PErr.aliasedAccounts) fun _ =>
      pmo_checkDistinctMarketIdLoop mktArr mid (j + 1) count) s1 s2 a s' hMem hOk
  · rw [dite_eq_right h] at hOk ⊢
    exact pmo_pure () s1 s2 a s' hMem hOk
termination_by count.toNat - j.toNat
decreasing_by
  have hlt : j.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega
private abbrev fullBundle {c metas signers ix}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) :=
  CommitCoverage.fullBundle (progId := progId) hB
private theorem fullBundle_prefix_nonDup {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (b : Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.Bundle c metas signers ix progId)
    (i : Fin 6) :
    (fullBundle b.tx.hB progId).nonDup (Fin.castLE b.tx.hLen i) = true :=
  (CommitCoverage.full_nonDup b.tx.hB _).2 (b.tx.hNonDup i (b.allNonDup i))
private theorem ptr_add {b : UInt64} (o : UInt64) (n : Nat) (ho : o.toNat = n)
    (h : b.toNat + n < 2 ^ 64) : (b + o).toNat = b.toNat + n := by
  rw [toNat_add_eq (by omega), ho]
private theorem stackAlloc_ok' {n : UInt64} {s s' : SvmState} {p : Ptr}
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hGe : n.toNat ≤ s.stackSp.toNat)
    (hOk : stackAlloc n s = .ok p s') :
    p = s.stackSp - n ∧ p.toNat + n.toNat = s.stackSp.toNat ∧ s' = { s with stackSp := p } := by
  unfold stackAlloc rawStackAlloc at hOk; rw [hAlign] at hOk; cases hOk
  exact ⟨rfl, by rw [u64_sub_toNat_noWrap hGe]; omega, rfl⟩
private theorem fullBundle_slotPtr_ge_accLo {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j ≤ metas.length) :
    ACC_MEM_LO.toNat ≤ ((fullBundle hB progId).slotPtr j).toNat := by
  have hP := (fullBundle hB progId).validInput.accPtr_toNat (by rw [TxSlotBundle.specs, txAccSpecs_length]; exact hj)
  unfold TxSlotBundle.slotPtr
  rw [hP]
  omega
private theorem fullBundle_slotPtr_noWrap {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j < metas.length)
    (hnd : (fullBundle hB progId).nonDup ⟨j, hj⟩ = true) :
    ((fullBundle hB progId).slotPtr j).toNat + 88 + ((fullBundle hB progId).acct ⟨j, hj⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
  ((fullBundle hB progId).slot_info hnd).2.1
private theorem isNonDup_and_nonDup_above {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j < metas.length)
    {s s' : SvmState} (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hOk : isNonDupAcc ((fullBundle hB progId).slotPtr j) s = .ok true s') :
    s' = s ∧ (fullBundle hB progId).nonDup ⟨j, hj⟩ = true := by
  obtain ⟨hEq, rfl⟩ := (isNonDupAcc_ok_iff _ _ _ _).mp hOk
  have hGe := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hj)
  have hMark : (fullBundle hB progId).sPre.mem ((fullBundle hB progId).slotPtr j) = ABI.nonDupMarker := by
    rw [← hAbv _ hGe]; exact beq_iff_eq.mp hEq.symm
  have hIsDup := nonDup_of_marker_on_validInput (fullBundle hB progId).validInput
    (by rw [TxSlotBundle.specs, txAccSpecs_length]; exact hj) hMark
  exact ⟨rfl, (CommitCoverage.full_nonDup hB _).2 hIsDup⟩
private theorem requireWritable_above_accLo {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j < metas.length)
    (hnd : (fullBundle hB progId).nonDup ⟨j, hj⟩ = true)
    {s s' : SvmState} (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    {err : UInt64} (hOk : requireWritable ((fullBundle hB progId).slotPtr j) err s = .ok () s') :
    s' = s ∧ metaIsWritable metas ((fullBundle hB progId).key ⟨j, hj⟩) = true := by
  have hGe := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hj)
  have hNW := fullBundle_slotPtr_noWrap hB progId hj hnd
  have hOff := ptr_add (b := (fullBundle hB progId).slotPtr j) ABI.accIsWritableOffset 2 rfl (by omega)
  have hAgree : s.readU8 ((fullBundle hB progId).slotPtr j + ABI.accIsWritableOffset) = _ := hAbv _ (by omega)
  exact ((fullBundle hB progId).unpack_requireWritable_meta_of_eq hnd hAgree hOk).symm
theorem checkOwnedMagic_fields {acc : AccountView} {pid : Ptr} {sz : UInt64} {mg : UInt32} {err : UInt64}
    {s s' : SvmState} (h : checkOwnedMagic acc pid sz mg err s = .ok () s') :
    readPubkey s (AccountView.ownerPtr acc) = readPubkey s pid ∧
      s.readU64 (acc + ABI.accDataLenOffset) = sz ∧ s.readU32 (AccountView.dataPtr acc) = mg ∧ s' = s := by
  unfold checkOwnedMagic checkOwned at h
  obtain ⟨_, hOwn, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, hKey, hOwn⟩ := SvmPeel.bind_pureM_ok hOwn
  have hk := (requireKeyEq_ok_iff _ _ _ _ _).mp hKey
  have hLen := SvmPeel.bind_dataLen_ok hOwn
  have hl := (require_ok_iff _ _ _ _ _).mp hLen
  unfold checkMagic AccountView.readDataU32 at h
  have hMagic := SvmPeel.bind_rawLoadU32_ok h
  have hm := (require_ok_iff _ _ _ _ _).mp hMagic
  exact ⟨hk.1, beq_iff_eq.mp hl.1, beq_iff_eq.mp hm.1, hm.2⟩
private theorem checkOwnedMagic_above_accLo {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j < metas.length)
    (hnd : (fullBundle hB progId).nonDup ⟨j, hj⟩ = true)
    {exactLen : UInt64} (hGe4 : 4 ≤ exactLen.toNat) {magic : UInt32} {err : UInt64}
    {s s' : SvmState} (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hOk : checkOwnedMagic ((fullBundle hB progId).slotPtr j) (fullBundle hB progId).progIdPtr exactLen magic err s = .ok () s') :
    s' = s ∧ ∃ a : ChainAcct, c.accts ((fullBundle hB progId).key ⟨j, hj⟩) = some a ∧
      a.owner = progId ∧ a.data.size = exactLen.toNat ∧ byteArrayReadU32 a.data 0 = magic ∧
      SpanValid ((fullBundle hB progId).dataPtr j) exactLen := by
  let b := fullBundle hB progId
  have hInfo := b.slot_info hnd
  have hPid := b.disj_progId hnd
  have hPidEq : readPubkey s b.progIdPtr = progId :=
    (readPubkey_eq_of_memEqRange (Nat.le_of_lt hPid.2)
      (fun x hx => (hAbv x (by unfold inSpan at hx; omega)).symm)).symm.trans b.lift_progId
  obtain ⟨hk, hl, hm, rfl⟩ := checkOwnedMagic_fields hOk
  exact ⟨rfl, b.unpack_owned_magic_slot_of_agree hnd hGe4
    (fun x hx => hAbv x (Nat.le_trans hInfo.1 hx.1)) (hk.trans hPidEq) hl hm⟩
private def PrepWall (mktArr reqBuf : Ptr) (x : UInt64) : Prop :=
  inSpan mktArr 64 x ∨ inSpan (reqBuf + 32) 384 x
private theorem storeU8_writesWithin_noWrap {base sz off : UInt64} {v : UInt8}
    (hNW : base.toNat + sz.toNat < 2 ^ 64) (hFit : off.toNat + 1 ≤ sz.toNat) :
    ∀ s r s', LeanSVM.storeU8 base off v s = .ok r s' → memEqOutside s'.mem s.mem (inSpan base sz) := by
  intro s _ s' hSt x hx
  obtain rfl := (storeU8_ok_iff _ _ _ _ _ _).mp hSt
  have hbo : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hNe : x ≠ base + off := fun he => hx (by unfold inSpan; rw [he, hbo]; omega)
  simp only [SvmState.writeU8]
  exact ite_eq_right (fun h => hNe (beq_iff_eq.mp h))
private theorem storeU64_writesWithin_noWrap {base sz off v : UInt64}
    (hNW : base.toNat + sz.toNat < 2 ^ 64) (hFit : off.toNat + 8 ≤ sz.toNat) :
    ∀ s r s', LeanSVM.storeU64 base off v s = .ok r s' → memEqOutside s'.mem s.mem (inSpan base sz) := by
  intro s _ s' hSt x hx
  obtain rfl := (storeU64_ok_iff _ _ _ _ _ _).mp hSt
  have hbo : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact mem_writeU64_outside_span s (base + off) x v (by omega) fun ⟨_, _⟩ => hx ⟨by omega, by omega⟩
private theorem storeU8_fields {base off : UInt64} {v : UInt8} {s s' : SvmState}
    (h : LeanSVM.storeU8 base off v s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId := by
  obtain rfl := (storeU8_ok_iff _ _ _ _ _ _).mp h
  exact ⟨rfl, rfl, rfl, rfl⟩
private theorem storeU64_fields {base off v : UInt64} {s s' : SvmState}
    (h : LeanSVM.storeU64 base off v s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId := by
  obtain rfl := (storeU64_ok_iff _ _ _ _ _ _).mp h
  exact ⟨rfl, rfl, rfl, rfl⟩
/-- A store step confined to `W` that keeps the stack pointer, slot and CPI fields. -/
private def PrepStep (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  memEqOutside s'.mem s.mem W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId
private theorem PrepStep.trans {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h12 : PrepStep s1 s2 W) (h23 : PrepStep s2 s3 W) : PrepStep s1 s3 W :=
  ⟨fun x hx => (h23.1 x hx).trans (h12.1 x hx), h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
    h23.2.2.2.1.trans h12.2.2.2.1, h23.2.2.2.2.trans h12.2.2.2.2⟩
private theorem PrepStep.weaken {s s' : SvmState} {W V : Ptr → Prop} (hWV : ∀ x, W x → V x)
    (h : PrepStep s s' W) : PrepStep s s' V :=
  ⟨fun x hx => h.1 x (fun hw => hx (hWV x hw)), h.2⟩
private theorem prepMatcherOffersLoop_step {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
    {mktArr reqBuf ctxBuf k afterMkts : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hi8 : i < MAX_LEGS) (hik : i < k) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hCtxLo : ctxBuf.toNat + 56 ≤ reqBuf.toNat)
    (hReqMkt : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hCtx0 : s.readU64 (ctxBuf + 0) = AccountView.keyPtr ((fullBundle hB progId).slotPtr 0))
    (hCtx1 : s.readU64 (ctxBuf + 8) = (fullBundle hB progId).progIdPtr)
    (hCtx2 : s.readU64 (ctxBuf + 16) = afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8)
    (hCtx3 : s.readU64 (ctxBuf + 24) = mktArr)
    (hCtx4 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx5 : s.readU64 (ctxBuf + 40) = k)
    (hNd0 : (fullBundle hB progId).nonDup ⟨0, by omega⟩ = true)
    (hOk : prepMatcherOffersLoop ((fullBundle hB progId).slotPtr (6 + i.toNat)) ctxBuf i s = .ok afterMkts sEnd) :
    ∃ hjLt : 6 + i.toNat < metas.length, ∃ s32 : SvmState,
      PrepStep s s32 (PrepWall mktArr reqBuf) ∧
      memEqOutside s32.mem s.mem (fun x => inSpan (mktArr + i * 8) 8 x ∨ inSpan (reqBuf + 32) 384 x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s32.mem x = (fullBundle hB progId).sPre.mem x) ∧
      (∀ off, off.toNat + 8 ≤ 56 → s32.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off)) ∧
      s32.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = (fullBundle hB progId).slotPtr (6 + i.toNat) ∧
      (fullBundle hB progId).nonDup ⟨6 + i.toNat, hjLt⟩ = true ∧
      metaIsWritable metas ((fullBundle hB progId).key ⟨6 + i.toNat, hjLt⟩) = true ∧
      (∃ mAcct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨6 + i.toNat, hjLt⟩) = some mAcct ∧
        IsMktAcct progId mAcct ∧ (mktOf mAcct).dex = (fullBundle hB progId).key ⟨0, by omega⟩ ∧
        SpanValid ((fullBundle hB progId).dataPtr (6 + i.toNat)) Market.size) ∧
      prepMatcherOffersLoop ((fullBundle hB progId).slotPtr (6 + (i + 1).toNat)) ctxBuf (i + 1) s32 = .ok afterMkts sEnd := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hReq32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 := ptr_add 32 32 rfl (by omega)
  have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
  have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
  have hjLt : 6 + i.toNat < metas.length := by omega
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h384 : (384 : UInt64).toNat = 384 := rfl
  rw [prepMatcherOffersLoop, dite_eq_left hi8] at hOk
  pgets hOk
  rw [hCtx5, ite_eq_left hik] at hOk
  pgets hOk
  rw [hCtx0, hCtx1, hCtx2, hCtx3, hCtx4] at hOk
  have hNdCur : (fullBundle hB progId).nonDup ⟨6 + i.toNat, hjLt⟩ = true :=
    (isNonDup_and_nonDup_above hB progId hjLt hAbv ((isNonDupAcc_ok_iff _ _ _ _).mpr ⟨Eq.symm ‹_›, rfl⟩)).2
  have hWrtMeta := (requireWritable_above_accLo hB progId hjLt hNdCur hAbv
    ((requireWritable_ok_iff _ PErr.invalidParams _ _).mpr ⟨‹_›, rfl⟩)).2
  pbind' hOk _ s10 hOwned
  obtain ⟨hs10, mAcct, hmSome, hmOwn, hmSz, hmMag, hmSv⟩ :=
    checkOwnedMagic_above_accLo hB progId hjLt hNdCur (by decide) hAbv hOwned
  subst s10
  dsimp only at hOk
  pgets hOk
  pbind' hOk _ s13 hDist
  have hs13 := (pmo_checkDistinctMarketIdLoop mktArr _ 0 i s s () s13 rfl hDist).2
  subst s13
  pbind' hOk _ s14 hStMkt
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hMktSlotOff : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by
    have hmul : (i * 8).toNat = i.toNat * 8 := by rw [toNat_mul_eq (by rw [h8]; omega), h8]
    rw [u64_add_toNat_noWrap (by omega), hmul]
  have hs14_eq := (storeU64_ok_iff _ _ _ _ _ _).mp hStMkt
  have hMkt : PrepStep s s14 (inSpan (mktArr + i * 8) 8) := ⟨fun x hx => by
    rw [hs14_eq]
    exact mem_writeU64_outside_span s _ x _ (by omega) hx, storeU64_fields hStMkt⟩
  pbind' hOk mode s15 hM1; obtain ⟨_, hs15⟩ := (loadU8_ok_iff _ _ _ _ _).mp hM1; rw [hs15] at hOk
  pbind' hOk tIsL s16 hM2; obtain ⟨_, hs16⟩ := (loadU8_ok_iff _ _ _ _ _).mp hM2; rw [hs16] at hOk
  pbind' hOk maxQ s17 hM3; obtain ⟨_, hs17⟩ := (loadU64_ok_iff _ _ _ _ _).mp hM3; rw [hs17] at hOk
  pbind' hOk limP s18 hM4; obtain ⟨_, hs18⟩ := (loadU64_ok_iff _ _ _ _ _).mp hM4; rw [hs18] at hOk
  pbind' hOk _ s19 hMReq; obtain ⟨_, hs19⟩ := (require_ok_iff _ _ _ _ _).mp hMReq; rw [hs19] at hOk
  pbind' hOk adlL s20 hAdlL; obtain ⟨_, hs20⟩ := (loadU64_ok_iff _ _ _ _ _).mp hAdlL; rw [hs20] at hOk
  pbind' hOk adlS s21 hAdlS; obtain ⟨_, hs21⟩ := (loadU64_ok_iff _ _ _ _ _).mp hAdlS; rw [hs21] at hOk
  have hrOff_eq : (reqBuf + 32 + i * 48).toNat = (reqBuf + 32).toNat + i.toNat * 48 := by
    have hm : (i * 48).toNat = i.toNat * 48 := by rw [UInt64.toNat_mul, h48, Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), hm]
  have hrNW : (reqBuf + 32 + i * 48).toNat + (48 : UInt64).toNat < 2 ^ 64 := by omega
  have st8 {s s' : SvmState} {off : UInt64} {v : UInt8} (hFit : off.toNat + 1 ≤ 48)
      (h : LeanSVM.storeU8 (reqBuf + 32 + i * 48) off v s = .ok () s') :
      PrepStep s s' (inSpan (reqBuf + 32 + i * 48) 48) :=
    ⟨storeU8_writesWithin_noWrap hrNW hFit _ () _ h, storeU8_fields h⟩
  have st64 {s s' : SvmState} {off v : UInt64} (hFit : off.toNat + 8 ≤ 48)
      (h : LeanSVM.storeU64 (reqBuf + 32 + i * 48) off v s = .ok () s') :
      PrepStep s s' (inSpan (reqBuf + 32 + i * 48) 48) :=
    ⟨storeU64_writesWithin_noWrap hrNW hFit _ () _ h, storeU64_fields h⟩
  pbind' hOk _ s22 hW0
  pbind' hOk _ s23 hW1
  pbind' hOk _ s24 hW2
  pbind' hOk _ s25 hW3
  pbind' hOk _ s26 hW4
  pbind' hOk _ s27 hW5
  pbind' hOk mp s28 hMp; obtain ⟨_, hs28⟩ := (loadU64_ok_iff _ _ _ _ _).mp hMp; rw [hs28] at hOk
  pbind' hOk _ s29 hW6
  pbind' hOk imB s30 hIm; obtain ⟨_, hs30⟩ := (loadU64_ok_iff _ _ _ _ _).mp hIm; rw [hs30] at hOk
  pbind' hOk mmB s31 hMm; obtain ⟨_, hs31⟩ := (loadU64_ok_iff _ _ _ _ _).mp hMm; rw [hs31] at hOk
  pbind' hOk _ s32 hW7
  have hR : PrepStep s14 s32 (inSpan (reqBuf + 32 + i * 48) 48) :=
    ((((((st8 (by decide) hW0).trans (st8 (by decide) hW1)).trans (st8 (by decide) hW2)).trans
      (st64 (by decide) hW3)).trans (st64 (by decide) hW4)).trans (st64 (by decide) hW5)).trans
      ((st64 (by decide) hW6).trans (st64 (by decide) hW7))
  have hSlotR : ∀ {x : UInt64}, inSpan (mktArr + i * 8) 8 x → ¬ inSpan (reqBuf + 32 + i * 48) 48 x :=
    fun ⟨_, _⟩ ⟨_, _⟩ => by omega
  have hAll : PrepStep s s32 (fun x => inSpan (mktArr + i * 8) 8 x ∨ inSpan (reqBuf + 32) 384 x) :=
    (hMkt.weaken fun _ => Or.inl).trans (hR.weaken fun _ ⟨_, _⟩ => Or.inr ⟨by omega, by omega⟩)
  have hOut : PrepStep s s32 (PrepWall mktArr reqBuf) :=
    hAll.weaken fun _ hx => hx.elim (fun ⟨_, _⟩ => Or.inl ⟨by omega, by omega⟩) Or.inr
  have hAbv32 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s32.mem x = (fullBundle hB progId).sPre.mem x :=
    fun x hx => (hOut.1 x (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans (hAbv x hx)
  pbind' hOk nxt s33 hNxt
  have hNextEq : 6 + i.toNat + 1 = 6 + (i + 1).toNat := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  have hNxtStep : nxt = (fullBundle hB progId).slotPtr (6 + (i + 1).toNat) ∧ s33 = s32 := by
    have hNxtPre := (fullBundle hB progId).nextCursor_at hjLt
    have hGe := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hjLt)
    have hNW := fullBundle_slotPtr_noWrap hB progId hjLt hNdCur
    have h80 := ptr_add (b := (fullBundle hB progId).slotPtr (6 + i.toNat)) ABI.accDataLenOffset 80 rfl (by omega)
    have hMark : ((fullBundle hB progId).sPre.readU8 ((fullBundle hB progId).slotPtr (6 + i.toNat)) ==
        ABI.nonDupMarker) = true := beq_iff_eq.mpr ((fullBundle hB progId).slot_info hNdCur).2.2.1
    unfold AccountView.nextCursor at hNxt hNxtPre
    pgets hNxt
    pgets hNxtPre
    rw [show s32.readU8 _ = (fullBundle hB progId).sPre.readU8 _ from hAbv32 _ hGe] at hNxt
    simp only [hMark, ↓reduceIte] at hNxt hNxtPre
    pgets hNxt
    pgets hNxtPre
    obtain ⟨hNxt32, hsNxt33⟩ := (pure_ok_iff _ _ _ _).mp hNxt
    have hDlEq : s32.readU64 ((fullBundle hB progId).slotPtr (6 + i.toNat) + ABI.accDataLenOffset) =
        (fullBundle hB progId).sPre.readU64 ((fullBundle hB progId).slotPtr (6 + i.toNat) + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) (fun x ⟨hx, _⟩ => hAbv32 x (by omega))
    rw [hDlEq] at hNxt32
    exact ⟨hNxt32.trans (((pure_ok_iff _ _ _ _).mp hNxtPre).1.symm.trans (by rw [hNextEq])), hsNxt33⟩
  obtain ⟨rfl, hs33⟩ := hNxtStep
  subst s33
  have hCtxPres : ∀ off, off.toNat + 8 ≤ 56 → s32.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := by
    intro off hfit
    have hcb : (ctxBuf + off).toNat = ctxBuf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => hOut.1 x (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
  have hs14_slot : s32.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = (fullBundle hB progId).slotPtr (6 + i.toNat) := by
    have hMul : UInt64.ofNat (i.toNat * 8) = i * 8 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
    rw [hMul, readU64_eq_of_memEqRange (by omega) (fun x hx => hR.1 x (hSlotR hx)), hs14_eq]
    exact SvmState.readU64_writeU64_same _ _ _
  have hDexS : (mktOf mAcct).dex = (fullBundle hB progId).key ⟨0, by omega⟩ := by
    have hNW0 := fullBundle_slotPtr_noWrap hB progId (j := 0) (by omega) hNd0
    have hNWJ := fullBundle_slotPtr_noWrap hB progId hjLt hNdCur
    have hGeJ := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hjLt)
    have hGe0 := fullBundle_slotPtr_ge_accLo hB progId (Nat.zero_le metas.length)
    have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hD88 : ((fullBundle hB progId).dataPtr (6 + i.toNat)).toNat =
        ((fullBundle hB progId).slotPtr (6 + i.toNat)).toNat + 88 := dataPtr_toNat_of_lt (by omega)
    have hK0 : (AccountView.keyPtr ((fullBundle hB progId).slotPtr 0)).toNat =
        ((fullBundle hB progId).slotPtr 0).toNat + 8 := keyPtr_toNat_of_lt (by omega)
    have h16 := ptr_add (b := (fullBundle hB progId).dataPtr (6 + i.toNat)) Market.dexOff 16 rfl (by omega)
    have he (a : Ptr) (h1 : ACC_MEM_LO.toNat ≤ a.toNat) (h2 : a.toNat + 32 ≤ 2 ^ 64) :
        readPubkey s a = readPubkey (fullBundle hB progId).sPre a :=
      readPubkey_eq_of_memEqRange h2 (fun x ⟨hx, _⟩ => hAbv x (by omega))
    refine mkt_dex_of_req _ hNdCur hNd0 hmSome (Nat.le_of_eq hmSz.symm) ?_
    rw [← he ((fullBundle hB progId).dataPtr (6 + i.toNat) + Market.dexOff) (by omega) (by omega),
      ← he (AccountView.keyPtr ((fullBundle hB progId).slotPtr 0)) (by omega) (by omega)]
    assumption
  exact ⟨hjLt, s32, hOut, hAll.1, hAbv32, hCtxPres, hs14_slot, hNdCur, hWrtMeta,
    ⟨mAcct, hmSome, ⟨hmOwn, hmSz, hmMag⟩, hDexS, hmSv⟩, hOk⟩
private theorem prepMatcherOffersLoop_spec {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
    {mktArr reqBuf ctxBuf k afterMkts : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hCtxLo : ctxBuf.toNat + 56 ≤ reqBuf.toNat)
    (hReqMkt : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hCtx0 : s.readU64 (ctxBuf + 0) = AccountView.keyPtr ((fullBundle hB progId).slotPtr 0))
    (hCtx1 : s.readU64 (ctxBuf + 8) = (fullBundle hB progId).progIdPtr)
    (hCtx2 : s.readU64 (ctxBuf + 16) = afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8)
    (hCtx3 : s.readU64 (ctxBuf + 24) = mktArr)
    (hCtx4 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx5 : s.readU64 (ctxBuf + 40) = k)
    (hNd0 : (fullBundle hB progId).nonDup ⟨0, by omega⟩ = true)
    (hOk : prepMatcherOffersLoop ((fullBundle hB progId).slotPtr (6 + i.toNat)) ctxBuf i s = .ok afterMkts sEnd) :
    sEnd.stackSp = s.stackSp ∧ sEnd.slot = s.slot ∧
    sEnd.cpiHandler = s.cpiHandler ∧ sEnd.callerProgramId = s.callerProgramId ∧
    memEqOutside sEnd.mem s.mem (PrepWall mktArr reqBuf) ∧
    afterMkts = (fullBundle hB progId).slotPtr (6 + k.toNat) ∧
    (∀ p : Nat, p < i.toNat →
      sEnd.readU64 (mktArr + UInt64.ofNat (p * 8)) = s.readU64 (mktArr + UInt64.ofNat (p * 8))) ∧
    (∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      ∃ hj : 6 + j < metas.length,
        sEnd.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j) ∧
        (fullBundle hB progId).nonDup ⟨6 + j, hj⟩ = true ∧
        metaIsWritable metas ((fullBundle hB progId).key ⟨6 + j, hj⟩) = true ∧
        ∃ mAcct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨6 + j, hj⟩) = some mAcct ∧
          IsMktAcct progId mAcct ∧ (mktOf mAcct).dex = (fullBundle hB progId).key ⟨0, by omega⟩ ∧
          SpanValid ((fullBundle hB progId).dataPtr (6 + j)) Market.size) := by
  by_cases hgo : i < MAX_LEGS ∧ i < k
  · obtain ⟨hi8, hik⟩ := hgo
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
    obtain ⟨hjLt, s32, hOut, hOutExceptSlot, hAbv32, hCtxPres, hs14_slot, hNdCur, hWrtMeta, hmInfo, hOkRec⟩ :=
      prepMatcherOffersLoop_step hB progId hi8 hik hkLe hMLen hCtxLo hReqMkt hMktHi hAbv
        hCtx0 hCtx1 hCtx2 hCtx3 hCtx4 hCtx5 hNd0 hOk
    have hI1 : (i + 1).toNat = i.toNat + 1 := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨hEndSp, hEndSl, hEndHdl, hEndCall, hEndOut, hAfterMkts, hEndPrevM, hEndMkts⟩ :=
      prepMatcherOffersLoop_spec hB progId (i := i + 1) (by omega) hkLe hMLen
        hCtxLo hReqMkt hMktHi hAbv32
        ((hCtxPres 0 (by decide)).trans hCtx0)
        ((hCtxPres 8 (by decide)).trans hCtx1)
        ((hCtxPres 16 (by decide)).trans hCtx2)
        ((hCtxPres 24 (by decide)).trans hCtx3)
        ((hCtxPres 32 (by decide)).trans hCtx4)
        ((hCtxPres 40 (by decide)).trans hCtx5)
        hNd0 hOkRec
    have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h384 : (384 : UInt64).toNat = 384 := rfl
    have hReq32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 := ptr_add 32 32 rfl (by omega)
    have hMktSlotOff : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by
      have hmul : (i * 8).toNat = i.toNat * 8 := by rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), hmul]
    refine ⟨hEndSp.trans hOut.2.1, hEndSl.trans hOut.2.2.1, hEndHdl.trans hOut.2.2.2.1, hEndCall.trans hOut.2.2.2.2,
      fun x hx => (hEndOut x hx).trans (hOut.1 x hx), hAfterMkts, fun p hp => ?_, fun j hj1 hj2 => ?_⟩
    · have hp8 : (UInt64.ofNat (p * 8)).toNat = p * 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hP8 : (mktArr + UInt64.ofNat (p * 8)).toNat = mktArr.toNat + p * 8 := by
        rw [u64_add_toNat_noWrap (by omega), hp8]
      rw [hEndPrevM p (by omega)]
      refine readU64_eq_of_memEqRange (by omega) fun x ⟨hx1, hx2⟩ => hOutExceptSlot x ?_
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    · by_cases hji : j = i.toNat
      · subst hji
        exact ⟨hjLt, (hEndPrevM i.toNat (by omega)).trans hs14_slot, hNdCur, hWrtMeta, hmInfo⟩
      · exact hEndMkts j (by omega) hj2
  · have hEnd : i.toNat = k.toNat ∧ afterMkts = (fullBundle hB progId).slotPtr (6 + i.toNat) ∧ sEnd = s := by
      rw [prepMatcherOffersLoop] at hOk
      by_cases hi8 : i < MAX_LEGS
      · rw [dite_eq_left hi8] at hOk
        pgets hOk
        rw [hCtx5, ite_eq_right (fun hik => hgo ⟨hi8, hik⟩)] at hOk
        refine ⟨Nat.le_antisymm hiLe (Nat.le_of_not_gt fun hn => ?_), (pure_ok_iff _ _ _ _).mp hOk⟩
        exact hgo ⟨hi8, UInt64.lt_iff_toNat_lt.mpr hn⟩
      · rw [dite_eq_right hi8] at hOk
        have hi8' : ¬ i.toNat < 8 := fun hn => hi8 (UInt64.lt_iff_toNat_lt.mpr hn)
        exact ⟨by omega, (pure_ok_iff _ _ _ _).mp hOk⟩
    obtain ⟨hikEq, rfl, rfl⟩ := hEnd
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, by rw [hikEq], fun _ _ => rfl, fun j hj1 hj2 => by omega⟩
termination_by 8 - i.toNat
decreasing_by
  have _ : (1 : UInt64).toNat = 1 := rfl
  omega
private theorem not_u64_sub_lt (x base len : UInt64)
    (hNoWrap : base.toNat + len.toNat ≤ 2 ^ 64)
    (hOut : x.toNat < base.toNat ∨ base.toNat + len.toNat ≤ x.toNat) :
    decide (x - base < len) = false :=
  decide_eq_false (by u64_arith)
private theorem packedLen_shr8 (len tag : UInt64) (hL : len.toNat < 2 ^ 56) (hT : tag.toNat < 2 ^ 8) :
    (((len <<< 8) ||| tag) >>> 8) = len := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_shiftRight, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft]
  change ((len.toBitVec <<< 8 ||| tag.toBitVec) >>> 8).getLsbD i = len.toBitVec.getLsbD i
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have ht0 : tag.toBitVec.getLsbD (8 + i) = false := by
    change tag.toNat.testBit (8 + i) = false
    exact Nat.testBit_lt_two_pow (by have : 2 ^ 8 ≤ 2 ^ (8 + i) := Nat.pow_le_pow_right (by decide) (by omega); omega)
  rw [ht0, Bool.or_false]
  by_cases h56 : 8 + i < 64
  · have hge8 : ¬ (8 + i < 8) := by omega
    simp [h56, hge8]
  · have hl0 : len.toBitVec.getLsbD i = false := by
      change len.toNat.testBit i = false
      exact Nat.testBit_lt_two_pow (by have : 2 ^ 56 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega)
    simp [h56, hl0]
private def decodeOneInfo (mem : UInt64 → UInt8) (infosPtr : UInt64) : CpiAccountInfo :=
  { infoPtr     := infosPtr
    keyPtr      := memReadU64 mem infosPtr
    lamportsPtr := memReadU64 mem (infosPtr + 8)
    dataLen     := memReadU64 mem (infosPtr + 16)
    dataPtr     := memReadU64 mem (infosPtr + 24)
    ownerPtr    := memReadU64 mem (infosPtr + 32)
    isSigner    := mem (infosPtr + 48) != 0
    isWritable  := mem (infosPtr + 49) != 0 }
/-- CPI frame + stack preservation `[sBefore.stackSp .. ACC_MEM_LO)` + vault isolation
    for Op 23 (`cpiCallMatcher`), covering both `n ≥ 7 + k` (`nInfos = 3`) and `< 7 + k` (`nInfos = 1`). -/
private theorem cpiCallMatcher_frame {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    {n k reqBuf : UInt64} {afterMkts : Ptr} {hCpi : VerifyCpiHandler}
    {sBefore sAfter : SvmState}
    (hnEq : n = UInt64.ofNat metas.length)
    (hk1 : 1 ≤ k.toNat) (hk8 : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hPol : CpiPolicyAgave progId hCpi)
    (hCpiHdl : sBefore.cpiHandler = hCpi) (hCaller : sBefore.callerProgramId = pubkeyToBytes progId)
    (hSpLo : 257 ≤ sBefore.stackSp.toNat) (hSpHi : sBefore.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hReqGe : sBefore.stackSp.toNat ≤ reqBuf.toNat) (hReqLt : reqBuf.toNat < ACC_MEM_LO.toNat)
    (hReqOp : sBefore.mem reqBuf = 2)
    (hPre : MemStackOr (fullBundle hB progId).sPre sBefore ((fullBundle hB progId).inDirtySlots []))
    (hNd3 : (fullBundle hB progId).nonDup ⟨3, by omega⟩ = true)
    (hNd4 : (fullBundle hB progId).nonDup ⟨4, by omega⟩ = true)
    (hNd5 : (fullBundle hB progId).nonDup ⟨5, by omega⟩ = true)
    (hHdr3 : AccMemUnchanged (fullBundle hB progId).sPre sBefore ((fullBundle hB progId).slotPtr 3) 88)
    (hHdr5 : AccMemUnchanged (fullBundle hB progId).sPre sBefore ((fullBundle hB progId).slotPtr 5) 88)
    (hExtraAt : afterMkts = (fullBundle hB progId).slotPtr (6 + k.toNat))
    (hExtraHdr : ∀ hj : 6 + k.toNat < metas.length,
      AccMemUnchanged (fullBundle hB progId).sPre sBefore ((fullBundle hB progId).slotPtr (6 + k.toNat)) 88)
    (hBr : (if n ≥ 7 + k then do
        SolanaM.require (← isNonDupAcc afterMkts) PErr.aliasedAccounts
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          afterMkts ((fullBundle hB progId).slotPtr 3) reqBuf (((32 + k * 48) <<< 8) ||| 3)
      else
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          0 0 reqBuf (((32 + k * 48) <<< 8) ||| 1)) sBefore = .ok () sAfter) :
    sAfter.stackSp = sBefore.stackSp - 256 ∧
    sAfter.slot = sBefore.slot ∧
    sAfter.cpiHandler = hCpi ∧
    sAfter.callerProgramId = pubkeyToBytes progId ∧
    MemStackOr (fullBundle hB progId).sPre sAfter ((fullBundle hB progId).inDirtySlots [5]) ∧
    (∀ x : UInt64, sBefore.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat →
      sAfter.mem x = sBefore.mem x) ∧
    (∀ j : Fin metas.length, (fullBundle hB progId).nonDup j = true → j.val ≠ 5 →
      AccMemUnchanged sBefore sAfter ((fullBundle hB progId).slotPtr j.val)
        (UInt64.ofNat (88 + ((fullBundle hB progId).acct j).data.size)) ∧
      AccMemUnchanged sBefore sAfter ((fullBundle hB progId).dataPtr j.val)
        (UInt64.ofNat ((fullBundle hB progId).acct j).data.size)) ∧
    (fullBundle hB progId).key ⟨4, by omega⟩ ≠ splTokenProgId := by
  let bFull := fullBundle hB progId
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sBefore.mem x = bFull.sPre.mem x :=
    fun x hx => hPre x (by rintro (hStk | ⟨j, hjM, _, _⟩) <;> first | omega | cases hjM)
  -- Helper proving stack [sBefore.stackSp .. ACC_MEM_LO) preservation and `key 4 ≠ splTokenProgId`
  -- directly on `callExternalSigned ... numAccs ...`
  have hStackAndSpl : ∀ {numAccs : UInt64} {w1 w2 : UInt8} {a1 a2 : Ptr},
      (numAccs = 1 ∨ numAccs = 3) →
      (numAccs = 3 → ∃ j1 j2 : Fin metas.length,
        bFull.nonDup j1 = true ∧ bFull.nonDup j2 = true ∧
        a1 = bFull.slotPtr j1.val ∧ a2 = bFull.slotPtr j2.val) →
      callExternalSigned (bFull.slotPtr 4) ⟨reqBuf, ((32 + k * 48) <<< 8 ||| numAccs) >>> 8⟩
        numAccs (bFull.slotPtr 5) 1 a1 w1 a2 w2 sBefore = .ok () sAfter →
      (∀ x : UInt64, sBefore.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat →
        sAfter.mem x = sBefore.mem x) ∧
      bFull.key ⟨4, by omega⟩ ≠ splTokenProgId := by
    intro numAccs w1 w2 a1 a2 hNum hExtNd hCall
    unfold callExternalSigned at hCall
    obtain ⟨-, hCall⟩ := SvmPeel.bind_require_ok hCall
    pbind' hCall buf sA hAlloc
    have h256 : (256 : UInt64).toNat = 256 := rfl
    have ⟨_, hBufHi, hsA⟩ := stackAlloc_ok' (n := 256) (by decide) (by omega) hAlloc
    pbind' hCall _ s0m hM0
    pbind' hCall _ s0 hI0
    pbind' hCall _ s1 hS1
    pbind' hCall _ s2 hS2
    pbind' hCall _ sPrep hIx
    pbind' hCall rc sPost' hSys
    obtain ⟨hRc0, hsPost'⟩ := (require_ok_iff _ _ _ _ _).mp hCall
    subst sPost'
    have hRcZero : rc = 0 := beq_iff_eq.mp hRc0
    subst hRcZero
    have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h40NW : (buf + 40).toNat = buf.toNat + 40 := ptr_add 40 40 rfl (by omega)
    have h88NW : (buf + 88).toNat = buf.toNat + 88 := ptr_add 88 88 rfl (by omega)
    have h56NW : (buf + 40 + 16).toNat = buf.toNat + 56 := by rw [ptr_add 16 16 rfl (by omega), h40NW]
    have h144NW : (buf + 88 + 56).toNat = buf.toNat + 144 := by rw [ptr_add 56 56 rfl (by omega), h88NW]
    have h72NW : (buf + 40 + 32).toNat = buf.toNat + 72 := by rw [ptr_add 32 32 rfl (by omega), h40NW]
    have h200NW : (buf + 88 + 112).toNat = buf.toNat + 200 := by rw [ptr_add 112 112 rfl (by omega), h88NW]
    have hNot {p : UInt64} {sz : Nat} {y : UInt64} (h : y.toNat < p.toNat ∨ p.toNat + sz ≤ y.toNat) :
        ¬ inSpanNat p sz y := fun ⟨h1, h2⟩ => by omega
    -- Every optional `writeMeta`/`writeAccountInfo` pair keeps the handler and the bytes outside both spans.
    have optW {cond : Bool} {mp ip a : Ptr} {w : UInt8} {st st' : SvmState}
        (hm : mp.toNat + 16 ≤ 2 ^ 64) (hi : ip.toNat + 56 ≤ 2 ^ 64)
        (h : (if cond then (do CPI.writeMeta mp a w 0; CPI.writeAccountInfo ip a) else pure ()) st = .ok () st') :
        st'.cpiHandler = st.cpiHandler ∧
          ∀ y, ¬ inSpanNat mp 10 y → ¬ inSpanNat ip 51 y → st'.mem y = st.mem y := by
      split at h
      · obtain ⟨_, sm, hM, hI⟩ := (bind_ok_iff _ _ _ _ _).mp h
        have hmS := writeMeta_ok_spec mp a w 0 _ _ hm hM
        have hiS := writeAccountInfo_ok_spec ip a _ _ hi hI
        exact ⟨hiS.2.1.trans hmS.2.1, fun y h1 h2 =>
          (hiS.2.2.2.2.2.2.2.2.2.2.2 y h2).trans (hmS.2.2.2.2.2.2.2 y h1)⟩
      · cases h
        exact ⟨rfl, fun _ _ _ => rfl⟩
    have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
    have h5Ge := fullBundle_slotPtr_ge_accLo hB progId (by omega : 5 ≤ metas.length)
    have h5NW := fullBundle_slotPtr_noWrap hB progId (by omega : 5 < metas.length) hNd5
    have hW0 := writeMeta_ok_spec (buf + 40) (bFull.slotPtr 5) 1 0 sA s0m (by omega) hM0
    have hI0W := writeAccountInfo_ok_spec (buf + 88) (bFull.slotPtr 5) s0m s0 (by omega) hI0
    have hO1 := optW (by omega) (by omega) hS1
    have hO2 := optW (by omega) (by omega) hS2
    have hB0m : ∀ y, sBefore.stackSp.toNat ≤ y.toNat → s0m.mem y = sBefore.mem y := fun y hy => by
      rw [hW0.2.2.2.2.2.2.2 y (hNot (by omega)), hsA]
    have hB0 : ∀ y, sBefore.stackSp.toNat ≤ y.toNat → s0.mem y = sBefore.mem y := fun y hy => by
      rw [hI0W.2.2.2.2.2.2.2.2.2.2.2 y (hNot (by omega)), hB0m y hy]
    have hStackPrep : ∀ x : UInt64, sBefore.stackSp.toNat ≤ x.toNat → sPrep.mem x = sBefore.mem x := fun x hx => by
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (hNot (by omega)), hO2.2 x (hNot (by omega)) (hNot (by omega)),
        hO1.2 x (hNot (by omega)) (hNot (by omega)), hB0 x hx]
    obtain ⟨_, _, _, proposedMem, hCallHdl, _, _, _, _, hPostMem⟩ :=
      sysInvokeSignedC_ok0_elim buf (buf + 88) numAccs 0 0 sPrep sAfter hSys
    have hPrepHdl : sPrep.cpiHandler = sBefore.cpiHandler := by
      rw [hS_Ix.2.1, hO2.1, hO1.1, hI0W.2.1, hW0.2.1, hsA]
    -- Helper: any `info` written by `writeAccountInfo ip (bFull.slotPtr j)` has ptrs ≥ ACC_MEM_LO and infoPtr = ip
    have hWriteInfoFields : ∀ {st st' : SvmState} {ip : Ptr} {j : Fin metas.length}
        (hIpHi : ip.toNat + 56 ≤ buf.toNat + 256)
        (hAfter : ∀ x, inSpanNat ip 56 x → sPrep.mem x = st'.mem x)
        (hNdJ : bFull.nonDup j = true)
        (hBef : ∀ x, sBefore.stackSp.toNat ≤ x.toNat → st.mem x = sBefore.mem x)
        (hI : CPI.writeAccountInfo ip (bFull.slotPtr j) st = .ok () st'),
        let inf := decodeOneInfo sPrep.mem ip
        (inf.infoPtr + 16).toNat + 8 ≤ sBefore.stackSp.toNat ∧
        ACC_MEM_LO.toNat ≤ inf.lamportsPtr.toNat ∧ inf.lamportsPtr.toNat + 16 < 2 ^ 64 ∧
        ACC_MEM_LO.toNat ≤ inf.ownerPtr.toNat ∧ inf.ownerPtr.toNat + 32 < 2 ^ 64 ∧
        ACC_MEM_LO.toNat ≤ inf.dataPtr.toNat ∧
        inf.dataPtr.toNat + inf.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
      intro st st' ip j hIpHi hAfter hNdJ hBef hI
      have hJGe : ACC_MEM_LO.toNat ≤ (bFull.slotPtr j.val).toNat :=
        fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt j.isLt)
      have hJNW : (bFull.slotPtr j.val).toNat + 88 + (bFull.acct j).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
        fullBundle_slotPtr_noWrap hB progId j.isLt hNdJ
      have hIs := writeAccountInfo_ok_spec ip (bFull.slotPtr j) st st' (by omega) hI
      have h8v : (8 : UInt64).toNat = 8 := rfl
      have hR : ∀ off, off.toNat + 8 ≤ 56 → memReadU64 sPrep.mem (ip + off) = st'.readU64 (ip + off) :=
        fun off hfit => by
          have hno : (ip + off).toNat = ip.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
          rw [memReadU64_eq_readU64]
          exact readU64_eq_of_memEqRange (by omega) fun y ⟨hy1, hy2⟩ => hAfter y ⟨by omega, by omega⟩
      have h80 := ptr_add (b := bFull.slotPtr j) ABI.accDataLenOffset 80 rfl (by omega)
      have hDlSt : st.readU64 (bFull.slotPtr j + ABI.accDataLenOffset) = UInt64.ofNat (bFull.acct j).data.size := by
        rw [readU64_eq_of_memEqRange (s2 := bFull.sPre) (by omega)
          fun y ⟨hy1, hy2⟩ => (hBef y (by omega)).trans (hAbv y (by omega))]
        exact (bFull.slot_info hNdJ).2.2.2.2.2.2.1
      have hSzLt : (bFull.acct j).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
        bFull.hB.2.1 (bFull.accMeta j) (List.getElem_mem j.isLt)
      have hRAdd : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      have hModSz : (UInt64.ofNat (bFull.acct j).data.size).toNat = (bFull.acct j).data.size := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h72 : (bFull.slotPtr j + ABI.accLamportsOffset).toNat = (bFull.slotPtr j).toNat + 72 :=
        ptr_add (b := bFull.slotPtr j) ABI.accLamportsOffset 72 rfl (by omega)
      have h40 : (AccountView.ownerPtr (bFull.slotPtr j)).toNat = (bFull.slotPtr j).toNat + 40 :=
        ptr_add (b := bFull.slotPtr j) 40 40 rfl (by omega)
      have h88 : (AccountView.dataPtr (bFull.slotPtr j)).toNat = (bFull.slotPtr j).toNat + 88 :=
        dataPtr_toNat_of_lt (by omega)
      have hMaxInc : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
      have hInfoPtr : ((decodeOneInfo sPrep.mem ip).infoPtr + 16).toNat = ip.toNat + 16 :=
        ptr_add (b := ip) 16 16 rfl (by omega)
      have hLam : (decodeOneInfo sPrep.mem ip).lamportsPtr.toNat = (bFull.slotPtr j + ABI.accLamportsOffset).toNat :=
        congrArg UInt64.toNat ((hR 8 (by decide)).trans hIs.2.2.2.2.2.1)
      have hDL : (decodeOneInfo sPrep.mem ip).dataLen.toNat = (UInt64.ofNat (bFull.acct j).data.size).toNat :=
        congrArg UInt64.toNat (((hR 16 (by decide)).trans hIs.2.2.2.2.2.2.1).trans hDlSt)
      have hDat : (decodeOneInfo sPrep.mem ip).dataPtr.toNat = (AccountView.dataPtr (bFull.slotPtr j)).toNat :=
        congrArg UInt64.toNat ((hR 24 (by decide)).trans hIs.2.2.2.2.2.2.2.1)
      have hOwn : (decodeOneInfo sPrep.mem ip).ownerPtr.toNat = (AccountView.ownerPtr (bFull.slotPtr j)).toNat :=
        congrArg UInt64.toNat ((hR 32 (by decide)).trans hIs.2.2.2.2.2.2.2.2.1)
      dsimp only
      omega
    -- Show `cpiAddrWritable = false` for `x ∈ [sBefore.stackSp .. ACC_MEM_LO)`
    have hStackPres : ∀ x : UInt64, sBefore.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat →
        sAfter.mem x = sBefore.mem x := by
      intro x hxLo hxHi
      rw [hPostMem x]
      have hInfoBounds : ∀ info ∈ (decodeCpiInvocation sPrep.mem buf (buf + 88) numAccs 0 0
          sPrep.callerProgramId sPrep.txDataAllocated).infos,
          (info.infoPtr + 16).toNat + 8 ≤ sBefore.stackSp.toNat ∧
          ACC_MEM_LO.toNat ≤ info.lamportsPtr.toNat ∧ info.lamportsPtr.toNat + 16 < 2 ^ 64 ∧
          ACC_MEM_LO.toNat ≤ info.ownerPtr.toNat ∧ info.ownerPtr.toNat + 32 < 2 ^ 64 ∧
          ACC_MEM_LO.toNat ≤ info.dataPtr.toNat ∧
          info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
        intro info hIn
        have hI0Fld := hWriteInfoFields (ip := buf + 88) (j := ⟨5, by omega⟩) (by omega)
          (fun y ⟨hy1, hy2⟩ => by
            rw [hS_Ix.2.2.2.2.2.2.2.2.2 y (hNot (by omega)), hO2.2 y (hNot (by omega)) (hNot (by omega)),
              hO1.2 y (hNot (by omega)) (hNot (by omega))])
          hNd5 hB0m hI0
        rcases hNum with rfl | rfl
        · change info ∈ decodeCpiInfos sPrep.mem (buf + 88) 1 at hIn
          rw [show decodeCpiInfos sPrep.mem (buf + 88) 1 = [decodeOneInfo sPrep.mem (buf + 88)] from rfl,
            List.mem_singleton] at hIn
          subst hIn
          exact hI0Fld
        · obtain ⟨j1, j2, hNdJ1, hNdJ2, ha1Eq, ha2Eq⟩ := hExtNd rfl
          subst ha1Eq ha2Eq
          simp only [show ((3 : UInt64) == 3) = true by decide, ↓reduceIte] at hS1 hS2
          rcases (bind_ok_iff _ _ _ _ _).mp hS1 with ⟨_, s1m, hM1, hI1⟩
          rcases (bind_ok_iff _ _ _ _ _).mp hS2 with ⟨_, s2m, hM2, hI2⟩
          have hM1S := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM1
          have hI1S := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI1
          have hM2S := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM2
          have hI2S := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI2
          have hB1m : ∀ y, sBefore.stackSp.toNat ≤ y.toNat → s1m.mem y = sBefore.mem y := fun y hy => by
            rw [hM1S.2.2.2.2.2.2.2 y (hNot (by omega)), hB0 y hy]
          have hB2m : ∀ y, sBefore.stackSp.toNat ≤ y.toNat → s2m.mem y = sBefore.mem y := fun y hy => by
            rw [hM2S.2.2.2.2.2.2.2 y (hNot (by omega)), hI1S.2.2.2.2.2.2.2.2.2.2.2 y (hNot (by omega)), hB1m y hy]
          have hI1Fld := hWriteInfoFields (ip := buf + 88 + 56) (j := j1) (by omega)
            (fun y ⟨hy1, hy2⟩ => by
              rw [hS_Ix.2.2.2.2.2.2.2.2.2 y (hNot (by omega)), hI2S.2.2.2.2.2.2.2.2.2.2.2 y (hNot (by omega)),
                hM2S.2.2.2.2.2.2.2 y (hNot (by omega))])
            hNdJ1 hB1m hI1
          have hI2Fld := hWriteInfoFields (ip := buf + 88 + 112) (j := j2) (by omega)
            (fun y ⟨hy1, hy2⟩ => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 y (hNot (by omega))])
            hNdJ2 hB2m hI2
          change info ∈ decodeCpiInfos sPrep.mem (buf + 88) 3 at hIn
          have hIAdd : buf + 88 + 56 + 56 = buf + 88 + 112 := by rw [UInt64.add_assoc]; rfl
          have hIn' : info = decodeOneInfo sPrep.mem (buf + 88) ∨
              info = decodeOneInfo sPrep.mem (buf + 88 + 56) ∨
              info = decodeOneInfo sPrep.mem (buf + 88 + 112) := by
            rw [show decodeCpiInfos sPrep.mem (buf + 88) 3 =
              [decodeOneInfo sPrep.mem (buf + 88),
               decodeOneInfo sPrep.mem (buf + 88 + 56),
               decodeOneInfo sPrep.mem (buf + 88 + 112)] from by
                 unfold decodeCpiInfos; unfold decodeCpiInfos; unfold decodeCpiInfos; rw [hIAdd]; rfl] at hIn
            simpa only [List.mem_cons, List.not_mem_nil, or_false] using hIn
          rcases hIn' with rfl | rfl | rfl
          · exact hI0Fld
          · exact hI1Fld
          · exact hI2Fld
      have hWinFalse : cpiAddrWritable sPrep.mem proposedMem
          (decodeCpiInvocation sPrep.mem buf (buf + 88) numAccs 0 0
            sPrep.callerProgramId sPrep.txDataAllocated) x = false := by
        unfold cpiAddrWritable
        rw [List.any_eq_false]
        intro info hIn
        unfold cpiAccountWritable
        cases hWin : cpiWriteWindowOf sPrep.mem proposedMem
            (decodeCpiInvocation sPrep.mem buf (buf + 88) numAccs 0 0
              sPrep.callerProgramId sPrep.txDataAllocated) info with
        | none => dsimp only; exact Bool.false_ne_true
        | some win =>
          obtain ⟨hIp, hLamLo, hLamNW, hOwnLo, hOwnNW, hDataLo, hDataNW⟩ := hInfoBounds info hIn
          unfold cpiWriteWindowOf at hWin
          by_cases hm : (!cpiMetaAllowsWrite sPrep.mem
              (decodeCpiInvocation sPrep.mem buf (buf + 88) numAccs 0 0 sPrep.callerProgramId sPrep.txDataAllocated) info) = true
          · rw [ite_eq_left hm] at hWin; cases hWin
          · rw [ite_eq_right hm] at hWin; injection hWin with hWinEq; subst hWinEq
            let maxL : UInt64 :=
              if (!memEq32 sPrep.mem info.ownerPtr (decodeCpiInvocation sPrep.mem buf (buf + 88) numAccs 0 0
                  sPrep.callerProgramId sPrep.txDataAllocated).progKeyPtr) = true then 0
              else
                if memReadU64 proposedMem (info.infoPtr + 16) > info.dataLen then
                  if memReadU64 proposedMem (info.infoPtr + 16) ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE then
                    memReadU64 proposedMem (info.infoPtr + 16)
                  else info.dataLen + MAX_PERMITTED_DATA_INCREASE
                else info.dataLen
            have hMaxBnd : maxL.toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
              have hIncNat : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
              have hSumInc : (info.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat =
                  info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := u64_add_toNat_noWrap (by omega)
              dsimp only [maxL]
              repeat' split
              all_goals first
                | omega
                | exact Nat.le_trans (UInt64.le_iff_toNat_le.mp ‹_›) (Nat.le_of_eq hSumInc)
                | exact Nat.zero_le _
            have h8 : (8 : UInt64).toNat = 8 := rfl
            have h32 : (32 : UInt64).toNat = 32 := rfl
            have hLam8 : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := u64_add_toNat_noWrap (by omega)
            have hf1 := not_u64_sub_lt x info.lamportsPtr 8 (by omega) (Or.inl (by omega))
            have hf2 := not_u64_sub_lt x info.ownerPtr 32 (by omega) (Or.inl (by omega))
            have hf3 := not_u64_sub_lt x (info.infoPtr + 16) 8
              (Nat.le_trans (by omega) (Nat.le_of_lt sBefore.stackSp.toNat_lt)) (Or.inr (by omega))
            have hf4 := not_u64_sub_lt x (info.lamportsPtr + 8) 8 (by omega) (Or.inl (by omega))
            have hf5 := not_u64_sub_lt x info.dataPtr maxL (by omega) (Or.inl (by omega))
            unfold CpiWriteWindow.contains
            change ((_ && decide (x - info.lamportsPtr < 8)) ||
              (_ && (decide (x - info.ownerPtr < 32) || decide (x - (info.infoPtr + 16) < 8) ||
                decide (x - (info.lamportsPtr + 8) < 8) || decide (x - info.dataPtr < maxL)))) ≠ true
            rw [hf1, hf2, hf3, hf4, hf5]
            simp only [Bool.and_false, Bool.or_false]
            exact Bool.false_ne_true
      simp only [hWinFalse, Bool.false_eq_true, ↓reduceIte]
      exact hStackPrep x hxLo
    -- Show `bFull.key 4 ≠ splTokenProgId` via `hPol.1` + `sPrep.mem reqBuf = 2`
    have hNotSpl : bFull.key ⟨4, by omega⟩ ≠ splTokenProgId := by
      intro hSpl
      let inv := decodeCpiInvocation sPrep.mem buf (buf + 88) numAccs 0 0
        sPrep.callerProgramId sPrep.txDataAllocated
      have hInvSpl : isSplTokenV1Inv sPrep.mem inv := by
        rw [isSplTokenV1Inv_iff_readPubkey]
        rw [show inv.progKeyPtr = AccountView.keyPtr (bFull.slotPtr 4) from hS_Ix.2.2.2.2.1]
        have h40B : ACC_MEM_LO.toNat ≤ (bFull.slotPtr 4).toNat :=
          fullBundle_slotPtr_ge_accLo hB progId (by omega : 4 ≤ metas.length)
        have h4NW : (bFull.slotPtr 4).toNat + 88 + (bFull.acct ⟨4, by omega⟩).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
          fullBundle_slotPtr_noWrap hB progId (by omega : 4 < metas.length) hNd4
        have hK4 : (AccountView.keyPtr (bFull.slotPtr 4)).toNat = (bFull.slotPtr 4).toNat + 8 :=
          keyPtr_toNat_of_lt (by omega)
        have hEq4 := readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := bFull.sPre)
          (a := AccountView.keyPtr (bFull.slotPtr 4)) (by omega)
          (fun y ⟨hy1, _⟩ => (hStackPrep y (by omega)).trans (hAbv y (by omega)))
        rw [hEq4, bFull.lift_read_keyPtr hNd4]
        exact hSpl
      have hEqDef := hPol.1 sPrep.mem inv (Or.inl hInvSpl)
      obtain ⟨hw0, hw1, hw2, hw3⟩ := hInvSpl
      rw [hPrepHdl, hCpiHdl] at hCallHdl
      rw [hCallHdl] at hEqDef
      have hDataPtr : inv.dataPtr = reqBuf := hS_Ix.2.2.2.2.2.2.2.1
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h48 : (48 : UInt64).toNat = 48 := rfl
      have hkm : (k * 48).toNat = k.toNat * 48 := by rw [UInt64.toNat_mul, h48, Nat.mod_eq_of_lt (by omega)]
      have h32k : (32 + k * 48).toNat = 32 + k.toNat * 48 := by rw [u64_add_toNat_noWrap (by omega), hkm, h32]
      have hDataLen : inv.dataLen = 32 + k * 48 := by
        change memReadU64 sPrep.mem (buf + 32) = _
        rw [memReadU64_eq_readU64, hS_Ix.2.2.2.2.2.2.2.2.1]
        have hTagLt : numAccs.toNat < 2 ^ 8 := by rcases hNum with rfl | rfl <;> decide
        exact packedLen_shr8 (32 + k * 48) numAccs (by omega) hTagLt
      have hReqMem : sPrep.mem reqBuf = 2 := by rw [hStackPrep reqBuf hReqGe]; exact hReqOp
      have hLenGe1 : ¬ (inv.dataLen < 1) := by
        rw [hDataLen, UInt64.lt_iff_toNat_lt, h32k, show (1 : UInt64).toNat = 1 from rfl]
        omega
      unfold defaultCpiHandler at hEqDef
      simp (config := { decide := true }) only [hw0, hw1, hw2, hw3, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1,
        CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3, ↓reduceIte] at hEqDef
      rw [ite_eq_right hLenGe1, hDataPtr, hReqMem] at hEqDef
      simp only [show ((2 : UInt8) == 3) = false by decide,
        show ((2 : UInt8) == 12) = false by decide,
        show ((2 : UInt8) == 7) = false by decide,
        show ((2 : UInt8) == 8) = false by decide,
        show ((2 : UInt8) == 18) = false by decide, Bool.false_eq_true, ↓reduceIte] at hEqDef
      cases hEqDef
    exact ⟨hStackPres, hNotSpl⟩
  by_cases hHasExtra : n ≥ 7 + k
  · rw [ite_eq_left hHasExtra] at hBr
    pbind' hBr bNd s1 hNdB
    have h6k : 6 + k.toNat < metas.length := by
      have h7 : (7 : UInt64).toNat = 7 := rfl
      have hn : metas.length < 2 ^ 64 := by have := hB.1; omega
      have h7k : (7 + k).toNat = 7 + k.toNat := by rw [UInt64.toNat_add, h7, Nat.mod_eq_of_lt (by omega)]
      have hle := UInt64.le_iff_toNat_le.mp hHasExtra
      rw [hnEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn, h7k] at hle; omega
    rw [hExtraAt] at hNdB hBr
    replace hBr := SvmPeel.bind_require_ok hBr
    obtain ⟨rfl, hBr⟩ := hBr
    obtain ⟨hs1, hNdExtraT⟩ := isNonDup_and_nonDup_above hB progId h6k hAbv hNdB
    subst hs1
    rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
    have ⟨hStackPres, hNotSpl⟩ := hStackAndSpl (numAccs := 3) (w1 := 0) (w2 := 0)
      (a1 := bFull.slotPtr (6 + k.toNat)) (a2 := bFull.slotPtr 3) (Or.inr rfl)
      (fun _ => ⟨⟨6 + k.toNat, h6k⟩, ⟨3, by omega⟩, hNdExtraT, hNd3, rfl, rfl⟩) hBr
    have hFrame := bFull.callExternalSigned3_bundle_preserves_other_slots (i0 := ⟨5, by omega⟩) (w0 := 1)
      (i1 := ⟨6 + k.toNat, h6k⟩) (w1 := 0) (i2 := ⟨3, by omega⟩) (w2 := 0)
      hNd5 hNdExtraT hNd3 hPre hHdr5 (hExtraHdr h6k) hHdr3 hSpLo hSpHi hBr
    simp only [show ((1 : UInt8) != 0) = true by decide,
      show ((0 : UInt8) != 0) = false by decide, ↓reduceIte, Bool.false_eq_true,
      List.append_nil, List.mem_singleton] at hFrame
    exact ⟨hFrame.1, hFrame.2.1, hFrame.2.2.1.trans hCpiHdl, hFrame.2.2.2.1.trans hCaller,
      hFrame.2.2.2.2.2.1, hStackPres, fun j hj hne => hFrame.2.2.2.2.2.2 j hj hne, hNotSpl⟩
  · rw [ite_eq_right hHasExtra] at hBr
    rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
    have ⟨hStackPres, hNotSpl⟩ := hStackAndSpl (numAccs := 1) (w1 := 0) (w2 := 0) (a1 := 0) (a2 := 0)
      (Or.inl rfl) (fun h => by cases h) hBr
    have hFrame := bFull.callExternalSigned1_bundle_preserves_other_slots (i0 := ⟨5, by omega⟩) (w0 := 1)
      hNd5 hPre hHdr5 hSpLo hSpHi hBr
    simp only [show ((1 : UInt8) != 0) = true by decide, ↓reduceIte] at hFrame
    exact ⟨hFrame.1, hFrame.2.1, hFrame.2.2.1.trans hCpiHdl, hFrame.2.2.2.1.trans hCaller,
      hFrame.2.2.2.2.2.1, hStackPres, fun j hj hne => hFrame.2.2.2.2.2.2 j hj (by simp [hne]), hNotSpl⟩
private def mktIdxFrom (i k : UInt64) : List Nat :=
  (List.range' i.toNat (k.toNat - i.toNat)).map (6 + ·)
private def mktIdxList (k : UInt64) : List Nat :=
  mktIdxFrom 0 k
private theorem mem_mktIdxFrom {m : Nat} {i k : UInt64} (hm : m ∈ mktIdxFrom i k) :
    ∃ j : Nat, i.toNat ≤ j ∧ j < k.toNat ∧ m = 6 + j := by
  rcases List.mem_map.mp hm with ⟨j, hjR, rfl⟩
  rw [List.mem_range'_1] at hjR
  exact ⟨j, hjR.1, by omega, rfl⟩
private theorem mem_mktIdxFrom_succ {m : Nat} {i k : UInt64}
    (hI1 : (i + 1).toNat = i.toNat + 1) (hm : m ∈ mktIdxFrom (i + 1) k) :
    m ∈ mktIdxFrom i k := by
  obtain ⟨j, hj1, hj2, rfl⟩ := mem_mktIdxFrom hm
  exact List.mem_map.mpr ⟨j, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩
private theorem mem_mktIdxFrom_self {i k : UInt64} (hik : i.toNat < k.toNat) :
    6 + i.toNat ∈ mktIdxFrom i k :=
  List.mem_map.mpr ⟨i.toNat, List.mem_range'_1.mpr ⟨Nat.le_refl _, by omega⟩, rfl⟩
private theorem not_mem_dirty_prev_mkt {i k : UInt64} (hI1 : (i + 1).toNat = i.toNat + 1) :
    6 + i.toNat ∉ (0 :: 1 :: 3 :: mktIdxFrom (i + 1) k) := by
  simp only [List.mem_cons, not_or]
  refine ⟨by omega, by omega, by omega, fun hm => ?_⟩
  obtain ⟨j, hj1, _, heq⟩ := mem_mktIdxFrom hm
  omega
/-- H2b per-opening-leg IM enforcement trace across `settleMatcherOffersLoop`:
    extends `TypedTradeAndLiqSpecs.MatcherSettlement` with BOTH mode 4 (`NettedOpenImEnforced`)
    and mode 0 (`PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot`)
    checked at intermediate exit `corePost` BEFORE entering the next leg `(i + 1)`. -/
inductive MatcherSettlementIm (dex taker lp ctx : Ptr) : UInt64 → SvmState → SvmState → Prop
  | done {i : UInt64} {s : SvmState} :
      (i.toNat ≥ 8 ∨ s.readU64 (ctx + 24) ≤ i) → MatcherSettlementIm dex taker lp ctx i s s
  | leg {i : UInt64} {s quotePost corePre corePost post : SvmState}
      {market args quotePtr maxQty limitPrice price qty : UInt64} {mode buy : UInt8}
      {long short : Ptr} :
      i.toNat < 8 →
      i < s.readU64 (ctx + 24) →
      validateMatcherLeg quotePtr maxQty limitPrice buy s = .ok (price, qty) quotePost →
      0 < price → price ≤ MAX_PRICE → 0 < qty → qty ≤ maxQty →
      (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) →
      (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) →
      ((mode = 4 ∧ tradeNettedCore dex market long short args corePre = .ok () corePost ∧
          NettedOpenImEnforced market long short args corePre corePost) ∨
        (mode ≠ 4 ∧ tradeCore dex market long short args corePre = .ok () corePost ∧
          (mode = 0 → PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot))) →
      MatcherSettlementIm dex taker lp ctx (i + 1) corePost post →
      MatcherSettlementIm dex taker lp ctx i s post
theorem MatcherSettlementIm.toMatcherSettlement {dex taker lp ctx : Ptr} {i : UInt64} {s post : SvmState}
    (h : MatcherSettlementIm dex taker lp ctx i s post) :
    Percolator.Verify.TypedTradeAndLiqSpecs.MatcherSettlement dex taker lp ctx i s post := by
  induction h with
  | done hDone => exact .done hDone
  | leg hi hk hV hP1 hP2 hQ1 hQ2 hL1 hL2 hCore _ ih =>
    rcases hCore with ⟨hm, hc, _⟩ | ⟨hm, hc, _⟩
    · exact .leg hi hk hV hP1 hP2 hQ1 hQ2 hL1 hL2 (Or.inl ⟨hm, hc⟩) ih
    · exact .leg hi hk hV hP1 hP2 hQ1 hQ2 hL1 hL2 (Or.inr ⟨hm, hc⟩) ih
private theorem pmo_parseIxOnly (input : Ptr) : PureMemOnly (Input.parseIxOnly input) := by
  unfold Input.parseIxOnly Input.numAccounts
  exact pmo_bind (pmo_rawLoadU64 _) fun n =>
    pmo_bind (pmo_skipAccounts _ n) fun cur =>
    pmo_bind (pmo_rawLoadU64 cur) fun _ => pmo_pure _
/-- `omega` after normalising `UInt64` literal `toNat`s in the goal and hypotheses. -/
local macro "lit_omega" : tactic => `(tactic| (
  try simp only [UInt64.reduceToNat] at *
  omega))
/-- Discharge `n ∉ [a, b, ...]` (concrete `Nat` list) by `omega`. -/
local macro "not_mem_omega" : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega))
private theorem readU8_writeU64_low (s : SvmState) (a : UInt64) (v : UInt8) :
    (s.writeU64 a v.toUInt64).readU8 a = v := by
  have hne : ∀ k : UInt64, 0 < k.toNat → k.toNat < 8 → (a == a + k) = false := fun k h0 h8 =>
    beq_false_of_ne fun h => by
      have := congrArg UInt64.toNat h
      rw [UInt64.toNat_add] at this
      have := a.toNat_lt
      omega
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8 SvmState.readU8
  simp only [UInt64.add_assoc, UInt64.reduceAdd, hne 1 (by decide) (by decide), hne 2 (by decide) (by decide),
    hne 3 (by decide) (by decide), hne 4 (by decide) (by decide), hne 5 (by decide) (by decide),
    hne 6 (by decide) (by decide), hne 7 (by decide) (by decide), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  apply UInt8.toNat_inj.mp
  simp [UInt64.toUInt32, UInt32.toUInt16, UInt16.toUInt8]
/-- A clean non-dup slot's data bytes survive a frame confined below `bound` or to dirty data. -/
private theorem mem_eq_of_clean_data {c metas signers ix progId n}
    (b : TxSlotBundle c metas signers ix progId n) {bound : Nat} {s s' : SvmState} {dirty : List Nat}
    (hBound : bound ≤ ACC_MEM_LO.toNat) (hMem : MemBelowBoundOr bound s s' (b.inDirtyDataSlots dirty))
    {i : Fin n} (hi : b.nonDup i = true) (hClean : i.val ∉ dirty) {sz : Nat}
    (hsz : sz ≤ (b.acct i).data.size) {x : UInt64} (hx : inSpanNat (b.dataPtr i.val) sz x) :
    s'.mem x = s.mem x := by
  have hI := (b.slot_info hi).1
  have hDi := dataPtr_noWrap (header_end_lt hi)
  change (b.dataPtr i.val).toNat = _ at hDi
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  unfold inSpanNat at hx
  refine hMem x ?_
  rintro (hLo | ⟨j, hjM, hj, hxj⟩)
  · omega
  · have hDisj := TxCommitFrame.slotDisjoint (fun (h : i = j) => hClean (h ▸ hjM)) hi hj
    have hDj := dataPtr_noWrap (header_end_lt hj)
    change (b.dataPtr j.val).toNat = _ at hDj
    unfold TxCommitFrame.SlotDisjoint at hDisj
    unfold inSpanNat at hxj
    omega
private theorem settleMatcherOffersLoop_spec_full {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sAfterCpi sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 2600 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hMcSz : 16 + k.toNat * 16 ≤ ((fullBundle hB progId).acct ⟨5, by omega⟩).data.size)
    (hMcAgree : ∀ x, inSpanNat ((fullBundle hB progId).dataPtr 5) (16 + k.toNat * 16) x → s.mem x = sAfterCpi.mem x)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (hNd0 : (fullBundle hB progId).nonDup ⟨0, by omega⟩ = true)
    (hNd1 : (fullBundle hB progId).nonDup ⟨1, by omega⟩ = true)
    (hNd3 : (fullBundle hB progId).nonDup ⟨3, by omega⟩ = true)
    (hNd5 : (fullBundle hB progId).nonDup ⟨5, by omega⟩ = true)
    (hSz0 : Dex.size.toNat ≤ ((fullBundle hB progId).acct ⟨0, by omega⟩).data.size)
    (hSz1 : PflOff.size.toNat ≤ ((fullBundle hB progId).acct ⟨1, by omega⟩).data.size)
    (hSz3 : PflOff.size.toNat ≤ ((fullBundle hB progId).acct ⟨3, by omega⟩).data.size)
    (hSv0 : SpanValid ((fullBundle hB progId).dataPtr 0) Dex.size)
    (hSv1 : SpanValid ((fullBundle hB progId).dataPtr 1) PflOff.size)
    (hSv3 : SpanValid ((fullBundle hB progId).dataPtr 3) PflOff.size)
    (hMktPre : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      ∃ hj : 6 + j < metas.length,
        s.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j) ∧
        (fullBundle hB progId).nonDup ⟨6 + j, hj⟩ = true ∧
        Market.size.toNat ≤ ((fullBundle hB progId).acct ⟨6 + j, hj⟩).data.size ∧
        SpanValid ((fullBundle hB progId).dataPtr (6 + j)) Market.size)
    (hOk : settleMatcherOffersLoop ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
      ((fullBundle hB progId).dataPtr 3) ctxBuf i s = .ok () sEnd) :
    DexPres (Dex.read s ((fullBundle hB progId).dataPtr 0)) (Dex.read sEnd ((fullBundle hB progId).dataPtr 0)) ∧
    PflPres s sEnd ((fullBundle hB progId).dataPtr 1) ∧
    PflPres s sEnd ((fullBundle hB progId).dataPtr 3) ∧
    (∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      MktPres (Market.read s ((fullBundle hB progId).dataPtr (6 + j)))
        (Market.read sEnd ((fullBundle hB progId).dataPtr (6 + j)))) ∧
    MemBelowBoundOr (argsBuf.toNat + 32) s sEnd ((fullBundle hB progId).inDirtyDataSlots (0 :: 1 :: 3 :: mktIdxFrom i k)) ∧
    (∀ x, inSpanNat ((fullBundle hB progId).dataPtr 5) (16 + k.toNat * 16) x → sEnd.mem x = sAfterCpi.mem x) ∧
    MatcherSettlementIm ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
      ((fullBundle hB progId).dataPtr 3) ctxBuf i s sEnd := by
  obtain ⟨n, hn⟩ : ∃ n, 8 - i.toNat = n := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing i s
  rename_i n ih
  let b := fullBundle hB progId
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  by_cases hi8 : i < MAX_LEGS
  · have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    pgets hOk
    rw [hCtx3] at hOk
    by_cases hik : i < k
    · rw [ite_eq_left hik] at hOk
      have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      have hI1 : (i + 1).toNat = i.toNat + 1 := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      obtain ⟨hjLt, hMktSlotI, hNdM, hSzM, hSvM⟩ := hMktPre i.toNat (Nat.le_refl _) hikNat
      have hiMul8 : i * 8 = UInt64.ofNat (i.toNat * 8) := by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      pgets hOk
      rw [hCtx1, hCtx4, hiMul8, hMktSlotI] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      pbind' hOk quote s11 hVal
      obtain ⟨price, qty⟩ := quote
      obtain ⟨-, -, hP1, hP2, hQ1, hQ2, hL1, hL2, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      dsimp only at hOk
      fs hOk _ s12 hSt0 hSt0B (stackStoreU64_below hArgs32Lt (by lit_omega))
      fs hOk _ s13 hSt1 hSt1B (stackStoreU64_below hArgs32Lt (by lit_omega))
      fs hOk _ s14 hSt2 hSt2B (stackStoreU8_below hArgs32Lt (by lit_omega))
      fs hOk _ s15 hSt3 hSt3B (stackStoreU64_below hArgs32Lt (by lit_omega))
      fs hOk _ s16 hSt4 hSt4B (stackStoreU64_below hArgs32Lt (by lit_omega))
      have hPreMem16 : MemBelowBoundOr (argsBuf.toNat + 32) s s16 (fun _ => False) :=
        hSt0B.1.trans_same (hSt1B.1.trans_same (hSt2B.1.trans_same (hSt3B.1.trans_same hSt4B.1)))
      have hSp16 : s16.stackSp.toNat = s.stackSp.toNat := congrArg UInt64.toNat
        (hSt4B.2.1.trans (hSt3B.2.1.trans (hSt2B.2.1.trans (hSt1B.2.1.trans hSt0B.2.1))))
      have hMode16 : s16.readU8 (argsBuf + TradeArgs.modeOff) = mode := by
        rw [show TradeArgs.modeOff = 8 from rfl, (storeU64_ok_iff ..).mp hSt4,
          readU8_writeU64_field_disj s15 argsBuf 8 24 _ (by decide) (by lit_omega) (by lit_omega),
          (storeU64_ok_iff ..).mp hSt3,
          readU8_writeU64_field_disj s14 argsBuf 8 16 _ (by decide) (by lit_omega) (by lit_omega),
          (storeU8_ok_iff ..).mp hSt2, readU8_writeU8_ne s13 (argsBuf + 9) (argsBuf + 8) _ (by simp),
          (storeU64_ok_iff ..).mp hSt1, readU8_writeU64_low]
      have qfBase : QuadFrame (b.dataPtr 0) (b.dataPtr (6 + i.toNat)) (b.dataPtr 1) (b.dataPtr 3) :=
        ⟨⟨hSv0, hSvM, hSv1, b.lift_disj_data (Fin.ne_of_val_ne (by omega : 0 ≠ 6 + i.toNat)) hNd0 hNdM hSz0 hSzM,
          b.lift_disj_data (Fin.ne_of_val_ne (by omega : 0 ≠ 1)) hNd0 hNd1 hSz0 hSz1,
          b.lift_disj_data (Fin.ne_of_val_ne (by omega : 6 + i.toNat ≠ 1)) hNdM hNd1 hSzM hSz1⟩,
         ⟨hSv0, hSvM, hSv3, b.lift_disj_data (Fin.ne_of_val_ne (by omega : 0 ≠ 6 + i.toNat)) hNd0 hNdM hSz0 hSzM,
          b.lift_disj_data (Fin.ne_of_val_ne (by omega : 0 ≠ 3)) hNd0 hNd3 hSz0 hSz3,
          b.lift_disj_data (Fin.ne_of_val_ne (by omega : 6 + i.toNat ≠ 3)) hNdM hNd3 hSzM hSz3⟩,
         b.lift_disj_data (Fin.ne_of_val_ne (by omega : 1 ≠ 3)) hNd1 hNd3 hSz1 hSz3⟩
      have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase hArgs32Lt hPreMem16
      have hRoom16 : StackRoom s16 2600 := ⟨by omega, by omega⟩
      have hSpNext : (8 - (i + 1).toNat) * 2600 ≤ s16.stackSp.toNat - 2600 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 2600
      have hToDirty : ∀ (idx : Fin metas.length) (sz : UInt64), idx.val ∈ [0, 6 + i.toNat, 1, 3] →
          b.nonDup idx = true → sz.toNat ≤ (b.acct idx).data.size → ∀ x, inSpan (b.dataPtr idx.val) sz x →
          b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3] x := fun idx _ hi hn hsz _ hin =>
        ⟨idx, hi, hn, hin.1, Nat.lt_of_lt_of_le hin.2 (by omega)⟩
      have hInDirty : ∀ x, QuadWall (b.dataPtr 0) (b.dataPtr (6 + i.toNat)) (b.dataPtr 1) (b.dataPtr 3) x →
          b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3] x := by
        rintro x (h | h | h | h)
        · exact hToDirty ⟨0, by omega⟩ Dex.size (by simp) hNd0 hSz0 x h
        · exact hToDirty ⟨6 + i.toNat, hjLt⟩ Market.size (by simp) hNdM hSzM x h
        · exact hToDirty ⟨1, by omega⟩ PflOff.size (by simp) hNd1 hSz1 x h
        · exact hToDirty ⟨3, by omega⟩ PflOff.size (by simp) hNd3 hSz3 x h
      obtain ⟨corePost, fL, fS, mode', hCoreC, hMemP, hStP, hDP, hP1P, hP3P, hMP, hRec⟩ :
          ∃ (corePost : SvmState) (fL fS : Ptr) (mode' : UInt8),
            ((mode' = 4 ∧ tradeNettedCore (b.dataPtr 0) (b.dataPtr (6 + i.toNat)) fL fS argsBuf s16 = .ok () corePost ∧
                NettedOpenImEnforced (b.dataPtr (6 + i.toNat)) fL fS argsBuf s16 corePost) ∨
              (mode' ≠ 4 ∧ tradeCore (b.dataPtr 0) (b.dataPtr (6 + i.toNat)) fL fS argsBuf s16 = .ok () corePost ∧
                (mode' = 0 → PortImOk corePost fL s16.slot ∧ PortImOk corePost fS s16.slot))) ∧
            MemBelowSpOr s16 corePost (QuadWall (b.dataPtr 0) (b.dataPtr (6 + i.toNat)) (b.dataPtr 1) (b.dataPtr 3)) ∧
            StackStep s16 corePost 2600 ∧ DexPres (Dex.read s16 (b.dataPtr 0)) (Dex.read corePost (b.dataPtr 0)) ∧
            PflPres s16 corePost (b.dataPtr 1) ∧ PflPres s16 corePost (b.dataPtr 3) ∧
            MktPres (Market.read s16 (b.dataPtr (6 + i.toNat))) (Market.read corePost (b.dataPtr (6 + i.toNat))) ∧
            settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf (i + 1) corePost =
              .ok () sEnd := by
        have h800 : ∀ {s'}, StackStep s16 s' 800 → StackStep s16 s' 2600 := fun h =>
          ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h.1, h.2⟩
        split at hOk <;> pbind' hOk ⟨⟩ corePost hCore <;> split at hCore <;> rename_i hm4 hTL
        · have h := tradeNettedCore_spec qfBase hRoom16 hCore
          exact ⟨_, _, _, _, Or.inl ⟨beq_iff_eq.mp hm4, hCore, h.2.2.2.2.2.2.2⟩,
            h.2.2.2.2.1, h.2.2.2.2.2.1, h.1, h.2.2.1, h.2.2.2.1, h.2.1, hOk⟩
        · have h := tradeNettedCore_spec qfBase.swap hRoom16 hCore
          exact ⟨_, _, _, _, Or.inl ⟨beq_iff_eq.mp hm4, hCore, h.2.2.2.2.2.2.2⟩,
            h.2.2.2.2.1.weaken (Nat.le_refl _) (fun _ => QuadWall_symm), h.2.2.2.2.2.1, h.1, h.2.2.2.1, h.2.2.1,
            h.2.1, hOk⟩
        · have h := tradeCore_spec qfBase (hRoom16.mono (by omega)) hCore
          exact ⟨_, _, _, _, Or.inr ⟨fun e => hm4 (beq_iff_eq.mpr e), hCore,
            fun e => h.2.2.2.2.2.2.2.1 (hMode16.trans e)⟩, h.2.2.2.2.1, h800 h.2.2.2.2.2.1, h.1, h.2.2.1,
            h.2.2.2.1, h.2.1, hOk⟩
        · have h := tradeCore_spec qfBase.swap (hRoom16.mono (by omega)) hCore
          exact ⟨_, _, _, _, Or.inr ⟨fun e => hm4 (beq_iff_eq.mpr e), hCore,
            fun e => h.2.2.2.2.2.2.2.1 (hMode16.trans e)⟩, h.2.2.2.2.1.weaken (Nat.le_refl _) (fun _ => QuadWall_symm),
            h800 h.2.2.2.2.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.1, hOk⟩
      rw [hQuad16.1] at hDP
      rw [hQuad16.2.1] at hMP
      have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          ((hMemP.mono_bound (by omega)).weaken (Nat.le_refl _) hInDirty)
      have hStackRd : ∀ p off : UInt64, argsBuf.toNat + 32 ≤ p.toNat →
          p.toNat + off.toNat + 8 ≤ STACK_MEM_HI.toNat → corePost.readU64 (p + off) = s.readU64 (p + off) := by
        intro p off hLo hHi
        have hpo : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        refine readU64_eq_of_mem_agree (by omega) fun x hx => hTotMem x ?_
        unfold inSpanNat at hx
        rintro (h | ⟨j, _, hj, hxj⟩)
        · omega
        · have hI := (b.slot_info hj).1
          have hDj := dataPtr_noWrap (header_end_lt hj)
          change (b.dataPtr j.val).toNat = _ at hDj
          have h88 : ABI.accDataOffset.toNat = 88 := rfl
          unfold inSpanNat at hxj
          omega
      obtain ⟨hDRec, hP1Rec, hP3Rec, hMRec, hMemRec, hMcEnd, hImRec⟩ :=
        ih _ (by omega) (i := i + 1) (s := corePost) (by omega) (Nat.le_trans hSpNext hStP.1)
          (Nat.le_trans hStP.2 (by omega)) hMcSz
          (fun x hx => (mem_eq_of_clean_data b (by omega) hTotMem hNd5 (by not_mem_omega) hMcSz hx).trans
            (hMcAgree x hx))
          ((hStackRd ctxBuf 8 (by omega) (by lit_omega)).trans hCtx1)
          ((hStackRd ctxBuf 24 (by omega) (by lit_omega)).trans hCtx3)
          ((hStackRd ctxBuf 32 (by omega) (by lit_omega)).trans hCtx4) hNd0 hNd1 hNd3 hNd5 hSz0 hSz1 hSz3
          (fun j hj1 hj2 => by
            obtain ⟨hjLt', hSlot, hNdJ, hSzJ, hSvJ⟩ := hMktPre j (by omega) hj2
            have hjU : (UInt64.ofNat (j * 8)).toNat = j * 8 := by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            exact ⟨hjLt', (hStackRd mktArr (UInt64.ofNat (j * 8)) (by omega) (by omega)).trans hSlot,
              hNdJ, hSzJ, hSvJ⟩)
          hRec rfl
      have hSub : ∀ {l1 l2 : List Nat}, l1 ⊆ l2 → ∀ x, b.inDirtyDataSlots l1 x → b.inDirtyDataSlots l2 x :=
        fun hl _ ⟨idx, hm, hn, hin⟩ => ⟨idx, hl hm, hn, hin⟩
      have hStepSub : [0, 6 + i.toNat, 1, 3] ⊆ 0 :: 1 :: 3 :: mktIdxFrom i k := fun {n} hn => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
        rcases hn with h | h | h | h <;> simp [h, mem_mktIdxFrom_self hikNat]
      have hRecSub : 0 :: 1 :: 3 :: mktIdxFrom (i + 1) k ⊆ 0 :: 1 :: 3 :: mktIdxFrom i k :=
        List.cons_subset_cons _ (List.cons_subset_cons _ (List.cons_subset_cons _ fun _ h => mem_mktIdxFrom_succ hI1 h))
      refine ⟨hDP.trans hDRec, (hQuad16.2.2.2.2.2.2.1.trans hP1P).trans hP1Rec,
        (hQuad16.2.2.2.2.2.2.2.trans hP3P).trans hP3Rec, fun j hj1 hj2 => ?_,
        (hTotMem.weaken (Nat.le_refl _) (hSub hStepSub)).trans_same
          (hMemRec.weaken (Nat.le_refl _) (hSub hRecSub)),
        hMcEnd, .leg hiNat (hCtx3 ▸ hik) hVal hP1 hP2 hQ1 hQ2 hL1 hL2 hCoreC hImRec⟩
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hjGt
      · rw [Market.read_eq_of_mem_agree hSvM fun x hx =>
          (mem_eq_of_clean_data b (by omega) hMemRec hNdM (not_mem_dirty_prev_mkt hI1) hSzM hx).symm]
        exact hMP
      · obtain ⟨hjLtJ, _, hNdJ, hSzJ, hSvJ⟩ := hMktPre j hj1 hj2
        rw [← Market.read_eq_of_mem_agree hSvJ fun x hx =>
          (mem_eq_of_clean_data b (by omega) hTotMem hNdJ (by not_mem_omega) hSzJ hx).symm]
        exact hMRec j (by omega) hj2
    · rw [ite_eq_right hik] at hOk
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      refine ⟨DexPres.refl _, PflPres.refl _ _, PflPres.refl _ _, fun _ _ _ => MktPres.refl _,
        MemBelowBoundOr.refl _ _ _, hMcAgree, .done (Or.inr (hCtx3 ▸
          UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt fun hn => hik (UInt64.lt_iff_toNat_lt.mpr hn))))⟩
  · rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    refine ⟨DexPres.refl _, PflPres.refl _ _, PflPres.refl _ _, fun _ _ _ => MktPres.refl _,
      MemBelowBoundOr.refl _ _ _, hMcAgree, .done (Or.inl (Nat.le_of_not_gt fun hn =>
        hi8 (UInt64.lt_iff_toNat_lt.mpr hn)))⟩
private theorem hdr_unchanged_of_memStackOr_dirtyDataSlots
    {c metas signers ix progId k} (b : TxSlotBundle c metas signers ix progId k)
    {s1 s2 : SvmState} {dirty : List Nat} (hMem : MemStackOr s1 s2 (b.inDirtyDataSlots dirty))
    {i : Fin k} (hi : b.nonDup i = true) : AccMemUnchanged s1 s2 (b.slotPtr i.val) 88 := by
  apply hMem.accMemUnchanged (FrameAuto.slot_spanValid (slot_base_span (by simp [slotSize]; omega)) hi)
  rintro x hx ⟨j, _, hj, hData⟩
  have hDataPtr := dataPtr_noWrap (header_end_lt hj)
  change (b.dataPtr j.val).toNat = _ at hDataPtr
  unfold inSpan inSpanNat at *
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hWidth : (88 : UInt64).toNat = 88 := rfl
  by_cases hEq : i = j
  · subst j
    omega
  · have hSlots := TxCommitFrame.slotDisjoint hEq hi hj
    unfold TxCommitFrame.SlotDisjoint at hSlots
    omega
private theorem storeU64_read {base off v : UInt64} {s s' : SvmState}
    (h : storeU64 base off v s = .ok () s') : s'.readU64 (base + off) = v := by
  rw [(storeU64_ok_iff ..).mp h, SvmState.readU64_writeU64_same]
private theorem storeU64_preserves_stack_field {base offRead offWrite v : UInt64}
    {s s' : SvmState} (hRead : base.toNat + offRead.toNat + 8 ≤ 2 ^ 64)
    (hWrite : base.toNat + offWrite.toNat + 8 ≤ 2 ^ 64)
    (hDisj : FieldSpan.disjoint ⟨offRead, 8⟩ ⟨offWrite, 8⟩ = true)
    (h : storeU64 base offWrite v s = .ok () s') :
    s'.readU64 (base + offRead) = s.readU64 (base + offRead) := by
  rw [(storeU64_ok_iff ..).mp h]
  exact readU64_writeU64_field_disj _ _ _ _ _ hDisj hRead hWrite
open Lean Elab Tactic in
local elab "read_stack_field " write:ident " preserved_by " later:ident,* : tactic => do
  for fact in later.getElems do
    evalTactic (← `(tactic| rw [storeU64_preserves_stack_field
      (by simp only [UInt64.reduceToNat]; omega)
      (by simp only [UInt64.reduceToNat]; omega) (by decide) $fact]))
  evalTactic (← `(tactic| rw [storeU64_read $write]))
/-- Stack-local write step: memory changes only below `bound`; stack pointer, slot and CPI context kept. -/
private structure StkFr (bound : Nat) (s s' : SvmState) : Prop where
  mem : MemBelowBoundOr bound s s' (fun _ => False)
  sp : s'.stackSp = s.stackSp
  slot : s'.slot = s.slot
  hdl : s'.cpiHandler = s.cpiHandler
  call : s'.callerProgramId = s.callerProgramId
private theorem StkFr.trans {b : Nat} {s1 s2 s3 : SvmState} (h1 : StkFr b s1 s2) (h2 : StkFr b s2 s3) :
    StkFr b s1 s3 :=
  ⟨h1.mem.trans_same h2.mem, h2.sp.trans h1.sp, h2.slot.trans h1.slot, h2.hdl.trans h1.hdl,
    h2.call.trans h1.call⟩
private theorem StkFr.u64 {b : Nat} {base off v : UInt64} {s s' : SvmState}
    (hHi : b ≤ STACK_MEM_HI.toNat) (hFit : base.toNat + off.toNat + 8 ≤ b)
    (h : storeU64 base off v s = .ok () s') : StkFr b s s' :=
  let hF := storeU64_fields h
  ⟨(stackStoreU64_below hHi hFit h).1, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩
private theorem StkFr.u8 {b : Nat} {base off : UInt64} {v : UInt8} {s s' : SvmState}
    (hHi : b ≤ STACK_MEM_HI.toNat) (hFit : base.toNat + off.toNat < b)
    (h : storeU8 base off v s = .ok () s') : StkFr b s s' :=
  let hF := storeU8_fields h
  ⟨(stackStoreU8_below hHi hFit h).1, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩
/-- `stackAlloc n` at stack pointer `sp` returns `sp - n` and only moves the stack pointer. -/
private theorem stackAlloc_at {n sp : UInt64} {s s' : SvmState} {p : Ptr} (hOk : stackAlloc n s = .ok p s')
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hSp : s.stackSp = sp) (hGe : n.toNat ≤ sp.toNat) :
    p = sp - n ∧ p.toNat + n.toNat = sp.toNat ∧ s' = { s with stackSp := p } := by
  subst hSp
  exact stackAlloc_ok' hAlign hGe hOk
/-- A byte outside a successful `storeU64` is unchanged. -/
private theorem mem_storeU64_other {base off v x : UInt64} {s s' : SvmState}
    (h : storeU64 base off v s = .ok () s') (hNW : base.toNat + off.toNat + 8 ≤ 2 ^ 64)
    (hx : x.toNat < base.toNat + off.toNat ∨ base.toNat + off.toNat + 8 ≤ x.toNat) : s'.mem x = s.mem x := by
  have hbo : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [(storeU64_ok_iff _ _ _ _ _ _).mp h]
  refine mem_writeU64_outside_span s (base + off) x v (by omega) fun hin => ?_
  unfold inSpan at hin
  omega
/-- A byte other than the target of a successful `storeU8` is unchanged. -/
private theorem mem_storeU8_other {base off x : UInt64} {v : UInt8} {s s' : SvmState}
    (h : storeU8 base off v s = .ok () s') (hNW : base.toNat + off.toNat < 2 ^ 64)
    (hx : x.toNat ≠ base.toNat + off.toNat) : s'.mem x = s.mem x := by
  have hbo : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap hNW
  rw [(storeU8_ok_iff _ _ _ _ _ _).mp h]
  exact ite_eq_right fun hb => hx (by rw [beq_iff_eq.mp hb, hbo])
/-- A `mktArr` slot survives any step preserving stack memory from `lo` up to `STACK_MEM_HI`. -/
private theorem readU64_mktArr_eq {mktArr : Ptr} {lo j : Nat} {s s' : SvmState}
    (hLo : lo ≤ mktArr.toNat) (hHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) (hj : j < 8)
    (hAg : ∀ x : UInt64, lo ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → s'.mem x = s.mem x) :
    s'.readU64 (mktArr + UInt64.ofNat (j * 8)) = s.readU64 (mktArr + UInt64.ofNat (j * 8)) := by
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hjU : (UInt64.ofNat (j * 8)).toNat = j * 8 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hmb := u64_add_toNat_noWrap (a := mktArr) (b := UInt64.ofNat (j * 8)) (by omega)
  apply readU64_eq_of_mem_agree (by omega)
  intro x hx
  unfold inSpanNat at hx
  exact hAg x (by omega) (by omega)
/-- Split a join-point `if` (guarded call vs. plain call) whose branches both continue with `jp`. -/
private theorem ite_jp_cpi_split {α : Type} {c : Prop} [Decidable c] {g : SolanaM Bool} {e : UInt64}
    {t f : SolanaM Unit} {jp : Unit → SolanaM α} {s s' : SvmState} {r : α}
    (h : (if c then g >>= fun l => SolanaM.require l e >>= fun _ => t >>= jp else f >>= jp) s = .ok r s') :
    ∃ sMid, (if c then g >>= fun l => SolanaM.require l e >>= fun _ => t else f) s = .ok () sMid ∧
      jp () sMid = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    obtain ⟨l, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact ⟨s3, (bind_ok_iff _ _ _ _ _).mpr ⟨l, s1, h1, (bind_ok_iff _ _ _ _ _).mpr ⟨(), s2, h2, h3⟩⟩, h⟩
  · simp only [hc, ↓reduceIte] at h ⊢
    obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact ⟨s1, h1, h⟩
/-- Discharge a stack-fit / disjointness side condition over `UInt64` literal offsets. -/
local macro "stk_fit" : tactic => `(tactic| ((try simp only [UInt64.reduceToNat]) <;> omega))
open Lean Elab Tactic Meta in
/-- Is `h : store… base off v s = .ok () s'` a byte store (`storeU8`)? -/
private def isStoreU8 (h : Ident) : TacticM Bool := withMainContext do
  let ty ← instantiateMVars (← getLocalDeclFromUserName h.getId).type
  let some (_, lhs, _) := ty.eq? | throwError "expected a store equation"
  return lhs.getAppFn.isConstOf ``LeanSVM.storeU8
open Lean Elab Tactic in
/-- Close `StkFr b s₀ sₙ` from successive `storeU64`/`storeU8` hypotheses `s₀ → … → sₙ`. -/
local elab "stk_steps " hs:ident,+ : tactic => do
  let hs := hs.getElems
  for h in hs.pop do
    if ← isStoreU8 h then
      evalTactic (← `(tactic| refine StkFr.trans (StkFr.u8 (by omega) (by stk_fit) $h) ?_))
    else
      evalTactic (← `(tactic| refine StkFr.trans (StkFr.u64 (by omega) (by stk_fit) $h) ?_))
  let h := hs.back!
  if ← isStoreU8 h then
    evalTactic (← `(tactic| exact StkFr.u8 (by omega) (by stk_fit) $h))
  else
    evalTactic (← `(tactic| exact StkFr.u64 (by omega) (by stk_fit) $h))
open Lean Elab Tactic Meta in
/-- `stk_chain hW b from h₁, …, hₙ` introduces `hW : StkFr b s₀ sₙ` from successive
`storeU64`/`storeU8` hypotheses `hᵢ : store … sᵢ₋₁ = .ok () sᵢ`. -/
local elab "stk_chain " hW:ident b:term:max " from " hs:ident,+ : tactic => withMainContext do
  let ty0 ← instantiateMVars (← getLocalDeclFromUserName hs.getElems[0]!.getId).type
  let tyN ← instantiateMVars (← getLocalDeclFromUserName hs.getElems.back!.getId).type
  let some (_, lhs0, _) := ty0.eq? | throwError "stk_chain: expected a store equation"
  let some (_, _, rhsN) := tyN.eq? | throwError "stk_chain: expected a store equation"
  let s0 ← Term.exprToSyntax lhs0.appArg!
  let sN ← Term.exprToSyntax rhsN.appArg!
  evalTactic (← `(tactic| have $hW : StkFr $b $s0 $sN := by stk_steps $hs,*))
open Lean Elab Tactic in
/-- Rewrite a goal `sₙ.mem x = v` back through successive stores `hᵢ` that miss `x`. -/
local elab "mem_thru " hs:ident,+ : tactic => do
  for h in hs.getElems do
    if ← isStoreU8 h then
      evalTactic (← `(tactic| refine (mem_storeU8_other $h (by stk_fit) (by stk_fit)).trans ?_))
    else
      evalTactic (← `(tactic| refine (mem_storeU64_other $h (by stk_fit) (by stk_fit)).trans ?_))
/-- Shared decomposition of compiled `handleTradeWithMatcher` under `AgaveTxBounds` + `CpiPolicyAgave`:
    drives both `handleTradeWithMatcher_pres` (`StepFacts`) and `handleTradeWithMatcher_h2b_im_enforced`! -/
private theorem handleTradeWithMatcher_core_spec
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (k reqSeq : UInt64) (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState)
      (_hM7 : 7 ≤ metas.length),
      1 ≤ k ∧ k ≤ MAX_LEGS ∧ 6 + k.toNat ≤ metas.length ∧
      (fullBundle hB progId).nonDup ⟨0, by omega⟩ = true ∧
      (fullBundle hB progId).nonDup ⟨1, by omega⟩ = true ∧
      (fullBundle hB progId).nonDup ⟨3, by omega⟩ = true ∧
      (fullBundle hB progId).nonDup ⟨4, by omega⟩ = true ∧
      (fullBundle hB progId).nonDup ⟨5, by omega⟩ = true ∧
      metaIsWritable metas ((fullBundle hB progId).key ⟨0, by omega⟩) = true ∧
      metaIsWritable metas ((fullBundle hB progId).key ⟨1, by omega⟩) = true ∧
      metaIsWritable metas ((fullBundle hB progId).key ⟨3, by omega⟩) = true ∧
      metaIsWritable metas ((fullBundle hB progId).key ⟨5, by omega⟩) = true ∧
      (∃ dAcct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨0, by omega⟩) = some dAcct ∧
        IsDexAcct progId dAcct) ∧
      (∃ p1Acct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨1, by omega⟩) = some p1Acct ∧
        IsPflAcct progId p1Acct ∧ (pflOf p1Acct).dex = (fullBundle hB progId).key ⟨0, by omega⟩) ∧
      (∃ p2Acct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨3, by omega⟩) = some p2Acct ∧
        IsPflAcct progId p2Acct ∧ (pflOf p2Acct).dex = (fullBundle hB progId).key ⟨0, by omega⟩) ∧
      ((fullBundle hB progId).key ⟨4, by omega⟩ ≠ splTokenProgId ∧
        ∃ mcAcct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨5, by omega⟩) = some mcAcct ∧
          mcAcct.owner = (fullBundle hB progId).key ⟨4, by omega⟩ ∧ mcAcct.owner ≠ progId) ∧
      AccMemUnchanged (fullBundle hB progId).sPre sPost ((fullBundle hB progId).slotPtr 0) 88 ∧
      AccMemUnchanged (fullBundle hB progId).sPre sPost ((fullBundle hB progId).slotPtr 1) 88 ∧
      AccMemUnchanged (fullBundle hB progId).sPre sPost ((fullBundle hB progId).slotPtr 3) 88 ∧
      DexPres (Dex.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 0))
        (Dex.read sPost ((fullBundle hB progId).dataPtr 0)) ∧
      PflPres (fullBundle hB progId).sPre sPost ((fullBundle hB progId).dataPtr 1) ∧
      PflPres (fullBundle hB progId).sPre sPost ((fullBundle hB progId).dataPtr 3) ∧
      (∀ j : Nat, j < k.toNat →
        ∃ hj : 6 + j < metas.length,
          (fullBundle hB progId).nonDup ⟨6 + j, hj⟩ = true ∧
          metaIsWritable metas ((fullBundle hB progId).key ⟨6 + j, hj⟩) = true ∧
          (∃ mAcct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨6 + j, hj⟩) = some mAcct ∧
            IsMktAcct progId mAcct ∧ (mktOf mAcct).dex = (fullBundle hB progId).key ⟨0, by omega⟩) ∧
          AccMemUnchanged (fullBundle hB progId).sPre sPost ((fullBundle hB progId).slotPtr (6 + j)) 88 ∧
          MktPres (Market.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr (6 + j)))
            (Market.read sPost ((fullBundle hB progId).dataPtr (6 + j)))) ∧
      MemStackOr (fullBundle hB progId).sPre sPost ((fullBundle hB progId).inDirtySlots (5 :: 0 :: 1 :: 3 :: mktIdxList k)) ∧
      (∀ a', (commitTx c metas signers sPost).accts ((fullBundle hB progId).key ⟨5, by omega⟩) = some a' →
        a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET) ∧
      ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          extra ((fullBundle hB progId).slotPtr 3) request (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).status = 0 ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).seq = reqSeq ∧
      MatcherSettlementIm ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
        ((fullBundle hB progId).dataPtr 3) args 0 settlePre sPost := by
  unfold handleTradeWithMatcher at hRun
  pbind' hRun ⟨n, firstAcc, ixS, pid⟩ s00 hParseIx
  peel_guard hRun with _hMin
  pbind' hRun k8 s02 hk8
  have he := ((loadU8_ok_iff _ _ _ _ _).mp hk8).2
  subst s02
  peel_guard hRun with hKChk
  peel_guard hRun with hNChk
  peel_guard hRun with _hIxChk
  pbind' hRun ⟨dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, ixS2, pid2⟩ sUnp hUnp
  pbind' hRun mkt0 sNxt hNxt5
  peel_check hRun with _hSg2
  peel_check hRun with hW0
  peel_check hRun with hW1
  peel_check hRun with hW3
  peel_check hRun with hW5
  peel_check hRun with _hNe13
  peel_check hRun with hOMD
  peel_check hRun with hOM1
  peel_check hRun with hOM3
  peel_check hRun with hReqD1
  peel_check hRun with hReqD3
  peel_check hRun with _hReqOwn
  pbind' hRun zMc s18 hZMc
  have hs18 := (pmo_pubkeyIsZero _ _ _ zMc s18 rfl hZMc).2
  subst s18
  peel_guard hRun with hNz
  have hzFalse : zMc = false := by cases zMc <;> first | rfl | (simp at hNz)
  subst hzFalse
  peel_check hRun with _hReqMc
  pbind' hRun ex4 s21 hEx4
  unfold AccountView.isExecutable at hEx4
  pgets hEx4
  have hs21 := ((pure_ok_iff _ _ _ _).mp hEx4).2
  subst s21
  peel_guard hRun with _hEx4
  peel_check hRun with hNe4P
  peel_check hRun with hEq54
  pbind' hRun dl5 s25 hDl5
  have hs25 := ((rawLoadU64_ok_iff _ _ _ _).mp hDl5).2
  subst s25
  peel_guard hRun with hDl5Chk
  have hBody := hRun
  clear hRun
  have hPI_cpi := pmo_parseIxOnly ACC_MEM_LO
    (serializeTxWithCpi c metas signers ix progId hCpi)
    (serializeTx c metas signers ix progId) (n, firstAcc, ixS, pid) s00 rfl hParseIx
  have hPI_tx : Input.parseIxOnly ACC_MEM_LO (fullBundle hB progId).sPre =
      .ok (n, firstAcc, ixS, pid) (fullBundle hB progId).sPre := hPI_cpi.1
  rw [(fullBundle hB progId).validInput.parseIxOnly_valid] at hPI_tx
  cases hPI_tx
  have hSpLen : (fullBundle hB progId).specs.length = metas.length := txAccSpecs_length c metas signers
  have hs00 : s00 = (fullBundle hB progId).sPreCpi hCpi := hPI_cpi.2
  subst hs00
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hKChk
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hKChk.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hKChk.2
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by
    have h6 : (6 : UInt64).toNat = 6 := rfl
    have hB1 := hB.1
    have hnB : metas.length < 2 ^ 64 := by omega
    have hNLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNChk)
    rw [hSpLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hnB, UInt64.toNat_add, h6,
      Nat.mod_eq_of_lt (by omega)] at hNLe
    exact hNLe
  have hUnpCpi := pmo_tradeWithMatcherPrefixUnpack ACC_MEM_LO
    ((fullBundle hB progId).sPreCpi hCpi) (fullBundle hB progId).sPre
    (dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, ixS2, pid2) sUnp rfl hUnp
  have hsUnp : sUnp = (fullBundle hB progId).sPreCpi hCpi := hUnpCpi.2
  obtain ⟨_, bPrefix, hdex, htaker, _hown, hlp, hprog, hctx, _, _⟩ :=
    Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack_sound (progId := progId) hB hUnpCpi.1
  have hNd0 : (fullBundle hB progId).nonDup ⟨0, by omega⟩ = true := fullBundle_prefix_nonDup bPrefix ⟨0, by decide⟩
  have hNd1 : (fullBundle hB progId).nonDup ⟨1, by omega⟩ = true := fullBundle_prefix_nonDup bPrefix ⟨1, by decide⟩
  have hNd3 : (fullBundle hB progId).nonDup ⟨3, by omega⟩ = true := fullBundle_prefix_nonDup bPrefix ⟨3, by decide⟩
  have hNd4 : (fullBundle hB progId).nonDup ⟨4, by omega⟩ = true := fullBundle_prefix_nonDup bPrefix ⟨4, by decide⟩
  have hNd5 : (fullBundle hB progId).nonDup ⟨5, by omega⟩ = true := fullBundle_prefix_nonDup bPrefix ⟨5, by decide⟩
  have hdex' : dex = (fullBundle hB progId).slotPtr 0 := hdex
  have htaker' : takerPfl = (fullBundle hB progId).slotPtr 1 := htaker
  have hlp' : lpPfl = (fullBundle hB progId).slotPtr 3 := hlp
  have hprog' : matcherProg = (fullBundle hB progId).slotPtr 4 := hprog
  have hctx' : matcherCtx = (fullBundle hB progId).slotPtr 5 := hctx
  subst hsUnp hdex' htaker' hlp' hprog' hctx'
  have hNxt5' : mkt0 = (fullBundle hB progId).slotPtr 6 ∧ sNxt = (fullBundle hB progId).sPreCpi hCpi := by
    have hPre5 := (fullBundle hB progId).nextCursor_at (i := 5) (by omega)
    have hCpi5 := pmo_nextCursor _ ((fullBundle hB progId).sPreCpi hCpi) (fullBundle hB progId).sPre mkt0 sNxt rfl hNxt5
    rw [hPre5] at hCpi5
    cases hCpi5.1
    exact ⟨rfl, hCpi5.2⟩
  obtain ⟨rfl, rfl⟩ := hNxt5'
  have toPre {m : SolanaM Unit} (hm : PureMemOnly m) (h : m ((fullBundle hB progId).sPreCpi hCpi) =
      .ok () ((fullBundle hB progId).sPreCpi hCpi)) := (hm _ (fullBundle hB progId).sPre () _ (by rfl) h).1
  have hWD_w := ((fullBundle hB progId).lift_checkWritable hNd0 (toPre (pmo_checkWritable _ _) hW0)).1
  have hW1_w := ((fullBundle hB progId).lift_checkWritable hNd1 (toPre (pmo_checkWritable _ _) hW1)).1
  have hW3_w := ((fullBundle hB progId).lift_checkWritable hNd3 (toPre (pmo_checkWritable _ _) hW3)).1
  have hW5_w := ((fullBundle hB progId).lift_checkWritable hNd5 (toPre (pmo_checkWritable _ _) hW5)).1
  obtain ⟨_, dAcct, hdSome, hdOwn, hdSz, hdMag, hdSv⟩ :=
    (fullBundle hB progId).lift_checkOwnedMagic hNd0 (by decide) (toPre (pmo_checkOwnedMagic _ _ _ _ _) hOMD)
  obtain ⟨_, p1Acct, hp1Some, hp1Own, hp1Sz, hp1Mag, hp1Sv⟩ :=
    (fullBundle hB progId).lift_checkOwnedMagic hNd1 (by decide) (toPre (pmo_checkOwnedMagic _ _ _ _ _) hOM1)
  obtain ⟨_, p2Acct, hp2Some, hp2Own, hp2Sz, hp2Mag, hp2Sv⟩ :=
    (fullBundle hB progId).lift_checkOwnedMagic hNd3 (by decide) (toPre (pmo_checkOwnedMagic _ _ _ _ _) hOM3)
  have hSzOf {i : Fin metas.length} {a : ChainAcct} {n : Nat} (hS : c.accts ((fullBundle hB progId).key i) = some a)
      (hn : a.data.size = n) : n ≤ ((fullBundle hB progId).acct i).data.size := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty
    rw [hS, hn]
    exact Nat.le_refl _
  have hSz0 := hSzOf hdSome hdSz
  have hSz1 := hSzOf hp1Some hp1Sz
  have hSz3 := hSzOf hp2Some hp2Sz
  have hPDexRaw {i : Nat} (hReq : PortfolioHeader.require_dex (AccountView.dataPtr ((fullBundle hB progId).slotPtr i))
      (AccountView.keyPtr ((fullBundle hB progId).slotPtr 0)) PErr.dexMismatch ((fullBundle hB progId).sPreCpi hCpi) =
        .ok () ((fullBundle hB progId).sPreCpi hCpi)) :
      readPubkey (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr i + PortfolioHeader.dexOff) =
      readPubkey (fullBundle hB progId).sPre (AccountView.keyPtr ((fullBundle hB progId).slotPtr 0)) := by
    have h := (PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp hReq |>.1
    unfold PortfolioHeader.read at h
    dsimp only at h
    rwa [(fullBundle hB progId).sPreCpi_readPubkey hCpi, (fullBundle hB progId).sPreCpi_readPubkey hCpi] at h
  have hP1Dex := pfl_dex_of_req (fullBundle hB progId) hNd1 hNd0 hp1Some (Nat.le_of_eq hp1Sz.symm) (hPDexRaw hReqD1)
  have hP2Dex := pfl_dex_of_req (fullBundle hB progId) hNd3 hNd0 hp2Some (Nat.le_of_eq hp2Sz.symm) (hPDexRaw hReqD3)
  have hProg4NeRaw : readPubkey (fullBundle hB progId).sPre (AccountView.keyPtr ((fullBundle hB progId).slotPtr 4)) ≠
      readPubkey (fullBundle hB progId).sPre (fullBundle hB progId).progIdPtr := by
    have h := (requireKeyNe_ok_iff _ _ _ _ _).mp hNe4P |>.1
    change readPubkey ((fullBundle hB progId).sPreCpi hCpi) (AccountView.keyPtr ((fullBundle hB progId).slotPtr 4)) ≠
      readPubkey ((fullBundle hB progId).sPreCpi hCpi) (fullBundle hB progId).progIdPtr at h
    rwa [(fullBundle hB progId).sPreCpi_readPubkey hCpi, (fullBundle hB progId).sPreCpi_readPubkey hCpi] at h
  have hProg4Ne : (fullBundle hB progId).key ⟨4, by omega⟩ ≠ progId := fun hEq =>
    hProg4NeRaw (by
      rw [show (4 : Nat) = (⟨4, by omega⟩ : Fin metas.length).val from rfl,
          (fullBundle hB progId).lift_read_keyPtr hNd4, (fullBundle hB progId).lift_progId]
      exact hEq)
  have hDl5Eq := (rawLoadU64_ok_iff _ _ _ _).mp hDl5 |>.1
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ ((fullBundle hB progId).acct ⟨5, by omega⟩).data.size := by
    have hI5 := (fullBundle hB progId).slot_info hNd5
    have hDlPre : (fullBundle hB progId).sPre.readU64 ((fullBundle hB progId).slotPtr 5 + ABI.accDataLenOffset) =
        UInt64.ofNat ((fullBundle hB progId).acct ⟨5, by omega⟩).data.size := hI5.2.2.2.2.2.2.1
    have hDlCpi :
        ((fullBundle hB progId).sPreCpi hCpi).readU64 ((fullBundle hB progId).slotPtr 5 + ABI.accDataLenOffset) =
        (fullBundle hB progId).sPre.readU64 ((fullBundle hB progId).slotPtr 5 + ABI.accDataLenOffset) :=
      (fullBundle hB progId).sPreCpi_readU64 hCpi _
    have hI52 := hI5.2.1
    have hSz5B : ((fullBundle hB progId).acct ⟨5, by omega⟩).data.size < 2 ^ 64 := by omega
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hDl5Chk)
    rw [hDl5Eq, hDlCpi, hDlPre, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSz5B,
        UInt64.toNat_add, h16, UInt64.toNat_mul, h16, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hLe
    exact hLe
  have hMcOwnRaw : readPubkey (fullBundle hB progId).sPre (AccountView.ownerPtr ((fullBundle hB progId).slotPtr 5)) =
      readPubkey (fullBundle hB progId).sPre (AccountView.keyPtr ((fullBundle hB progId).slotPtr 4)) := by
    have h := (requireKeyEq_ok_iff _ _ _ _ _).mp hEq54 |>.1
    rwa [(fullBundle hB progId).sPreCpi_readPubkey hCpi, (fullBundle hB progId).sPreCpi_readPubkey hCpi] at h
  have hMcChain : ∃ mcAcct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨5, by omega⟩) = some mcAcct ∧
      mcAcct.owner = (fullBundle hB progId).key ⟨4, by omega⟩ ∧ mcAcct.owner ≠ progId := by
    have hI5 := (fullBundle hB progId).slot_info hNd5
    have hOwnEq : ((fullBundle hB progId).acct ⟨5, by omega⟩).owner = (fullBundle hB progId).key ⟨4, by omega⟩ := by
      rw [← hI5.2.2.2.2.1, ← (fullBundle hB progId).lift_read_keyPtr hNd4]
      dsimp only
      exact hMcOwnRaw
    cases hC5 : c.accts ((fullBundle hB progId).key ⟨5, by omega⟩) with
    | none =>
      have hSzEmpty : ((fullBundle hB progId).acct ⟨5, by omega⟩).data.size = 0 := by
        unfold TxSlotBundle.acct Chain.acctOrEmpty
        rw [hC5]
        rfl
      omega
    | some mcAcct =>
      have hEqA : (fullBundle hB progId).acct ⟨5, by omega⟩ = mcAcct := by
        unfold TxSlotBundle.acct Chain.acctOrEmpty
        rw [hC5]
      have hOwn5 : mcAcct.owner = (fullBundle hB progId).key ⟨4, by omega⟩ := by rw [← hEqA, hOwnEq]
      exact ⟨mcAcct, rfl, hOwn5, hOwn5 ▸ hProg4Ne⟩
  rw [hSpLen] at hBody
  -- Middle: clock, request/context buffers, `prepMatcherOffersLoop_spec`, `cpiCallMatcher_frame`.
  have hPreCpiMem : (serializeTxWithCpi c metas signers ix progId hCpi).mem = (fullBundle hB progId).sPre.mem :=
    (fullBundle hB progId).sPreCpi_mem hCpi
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  pbind' hBody preSeq s27 hPreSeq
  obtain ⟨_, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp hPreSeq
  pbind' hBody curSlot sClk hClk
  have hCpiSp : ((fullBundle hB progId).sPreCpi hCpi).stackSp = STACK_MEM_HI := rfl
  have hRoom : StackRoom ((fullBundle hB progId).sPreCpi hCpi) 41 := by
    rw [StackRoom, hCpiSp, hHiVal]
    decide
  obtain ⟨_hCurSlot, hStClk⟩ := getClockSlot_stepB hRoom hClk
  have hClkF := getClockSlot_cpiFields hRoom hClk
  have hClkMem : MemBelowBoundOr STACK_MEM_HI.toNat ((fullBundle hB progId).sPreCpi hCpi) sClk (fun _ => False) :=
    hStClk.2.1
  have hClkSpB : STACK_MEM_HI.toNat - 40 ≤ sClk.stackSp.toNat ∧ sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    hStClk.1
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h416 : (416 : UInt64).toNat = 416 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  pbind' hBody mktArr s28 hAllocM
  obtain ⟨_, hMktHiEq, rfl⟩ := stackAlloc_at hAllocM (by decide) rfl (by omega)
  pbind' hBody reqBuf s29 hAllocR
  obtain ⟨_, hReqMktEq, rfl⟩ := stackAlloc_at (sp := mktArr) hAllocR (by decide) rfl (by omega)
  pbind' hBody ctxBuf s30 hAllocC
  obtain ⟨_, hCtxReqEq, rfl⟩ := stackAlloc_at (sp := reqBuf) hAllocC (by decide) rfl (by omega)
  have hCtxGe : STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
      reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat := by
    omega
  pbind' hBody _ sR0 hR0
  pbind' hBody _ sR1 hR1
  replace hBody := SvmPeel.bind_loadU64_ok hBody
  pbind' hBody _ sR2 hR2
  pbind' hBody _ sR3 hR3
  pbind' hBody _ sR4 hR4
  pbind' hBody _ sC0 hC0
  pbind' hBody _ sC1 hC1
  pbind' hBody _ sC2 hC2
  pbind' hBody _ sC3 hC3
  pbind' hBody _ sC4 hC4
  pbind' hBody _ sC5 hC5
  pbind' hBody _ sBefore hC6
  stk_chain hW (STACK_MEM_HI.toNat) from hR0, hR1, hR2, hR3, hR4, hC0, hC1, hC2, hC3, hC4, hC5, hC6
  have hBefSp : sBefore.stackSp = ctxBuf := hW.sp
  have hBefMem : MemBelowBoundOr STACK_MEM_HI.toNat (fullBundle hB progId).sPre sBefore (fun _ => False) :=
    fun x hx => ((MemBelowBoundOr.trans_same (s2 := sClk) hClkMem hW.mem) x hx).trans (congrFun hPreCpiMem x)
  have hBefAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sBefore.mem x = (fullBundle hB progId).sPre.mem x := fun x hx =>
    hBefMem x (not_or_intro (by omega) id)
  have hBefReq : sBefore.mem (reqBuf) = 2 := by
    mem_thru hC6, hC5, hC4, hC3, hC2, hC1, hC0, hR4, hR3, hR2, hR1
    obtain rfl := (storeU8_ok_iff _ _ _ _ _ _).mp hR0
    simp [SvmState.writeU8]
  have hBefC0 : sBefore.readU64 (ctxBuf + 0) = AccountView.keyPtr ((fullBundle hB progId).slotPtr 0) := by
    read_stack_field hC0 preserved_by hC6, hC5, hC4, hC3, hC2, hC1
  have hBefC1 : sBefore.readU64 (ctxBuf + 8) = (fullBundle hB progId).progIdPtr := by
    read_stack_field hC1 preserved_by hC6, hC5, hC4, hC3, hC2
    rfl
  have hBefC2 : sBefore.readU64 (ctxBuf + 16) = afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 := by
    read_stack_field hC2 preserved_by hC6, hC5, hC4, hC3
  have hBefC3 : sBefore.readU64 (ctxBuf + 24) = mktArr := by
    read_stack_field hC3 preserved_by hC6, hC5, hC4
  have hBefC4 : sBefore.readU64 (ctxBuf + 32) = reqBuf := by
    read_stack_field hC4 preserved_by hC6, hC5
  have hBefC5 : sBefore.readU64 (ctxBuf + 40) = k8.toUInt64 := by
    read_stack_field hC5 preserved_by hC6
  pbind' hBody afterMkts sPrepCpi hPrep
  obtain ⟨hPrepSp, _hPrepSl, hPrepHdl, hPrepCall, hPrepOut, rfl, _, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxGe.2.1 hCtxGe.2.2.1 hCtxGe.2.2.2 hBefAbv
      hBefC0 hBefC1 hBefC2 hBefC3 hBefC4 hBefC5 hNd0 hPrep
  have hPSp : sPrepCpi.stackSp.toNat = (ctxBuf).toNat := by rw [hPrepSp, hBefSp]
  have hNotPW : ∀ x : UInt64, x.toNat ≤ (reqBuf).toNat ∨ STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ PrepWall mktArr (reqBuf) x := fun x hx hw => by
    have _ : (384 : UInt64).toNat = 384 := rfl
    have _ : (32 : UInt64).toNat = 32 := rfl
    have hR32 := u64_add_toNat_noWrap (a := reqBuf) (b := 32) (by omega)
    unfold PrepWall inSpan at hw
    omega
  have hPrepMem : MemStackOr (fullBundle hB progId).sPre sPrepCpi ((fullBundle hB progId).inDirtySlots []) := by
    intro x hx
    have hGeStack : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt (fun hlt => hx (Or.inl hlt))
    rw [hPrepOut x (hNotPW x (Or.inr hGeStack))]
    exact hBefMem x fun h => hx (h.imp_right False.elim)
  have hPrepReq : sPrepCpi.mem (reqBuf) = 2 := by
    rw [hPrepOut _ (hNotPW _ (Or.inl (Nat.le_refl _))), hBefReq]
  have hPrepHdrU : ∀ j : Fin metas.length,
      AccMemUnchanged (fullBundle hB progId).sPre sPrepCpi ((fullBundle hB progId).slotPtr j.val) 88 := fun j x hx => by
    have hjGe := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt j.isLt)
    have hNotS : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ (fullBundle hB progId).inDirtySlots [] x) := by
      rintro (hSt | ⟨_, hMemD, _⟩)
      · unfold inSpan at hx
        omega
      · simp at hMemD
    exact (hPrepMem x hNotS).symm
  obtain ⟨afterCpi, hBr, hTail⟩ := ite_jp_cpi_split hBody
  obtain ⟨hCpiSp', _hCpiSl', _hCpiHdl', _hCpiCall', hAfterMem, hAfterStack, _, hNotSpl⟩ :=
    cpiCallMatcher_frame hB rfl hk1Nat hk8Nat hMLen hPol
      (hPrepHdl.trans (hW.hdl.trans hClkF.1)) (hPrepCall.trans (hW.call.trans hClkF.2))
      (by omega) (by omega) (by omega) (by omega) hPrepReq hPrepMem
      hNd3 hNd4 hNd5 (hPrepHdrU ⟨3, by omega⟩) (hPrepHdrU ⟨5, by omega⟩)
      rfl (fun hj => hPrepHdrU ⟨6 + k8.toUInt64.toNat, hj⟩) hBr
  have hAfterMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      afterCpi.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j) :=
    fun j hj => (readU64_mktArr_eq (lo := sPrepCpi.stackSp.toNat) (by omega) hCtxGe.2.2.2 (by omega)
      fun x hx _ => hAfterStack x hx (by omega)).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
  have hAfterSp : afterCpi.stackSp = ctxBuf - 256 := by rw [hCpiSp', hPrepSp, hBefSp]
  -- Tail: header validation, fresh context/args setup, settlement loop, frame lifting to `sPre`.
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have h256 : (256 : UInt64).toNat = 256 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hCtxSub : (ctxBuf - 256).toNat + 256 = ctxBuf.toNat := by
    rw [u64_sub_toNat_noWrap (by omega), h256]
    omega
  pbind' hTail _ sValH hValH
  have hsValH : sValH = afterCpi := (TypedTradeAndLiqSpecs.matcherHeader_valid hValH).2.2.2
  have hHdrV := Percolator.Verify.TypedTradeAndLiqSpecs.matcherHeader_valid (hsValH ▸ hValH)
  rw [hsValH] at hTail
  pbind' hTail freshCtx sFC hAllocFC
  obtain ⟨rfl, hFC_hi, hsFC⟩ := stackAlloc_at hAllocFC (by decide) hAfterSp (by omega)
  have hCtx40Hi : ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
  pbind' hTail _ sF0 hF0
  pbind' hTail _ sF1 hF1
  pbind' hTail _ sF2 hF2
  pbind' hTail _ sF3 hF3
  pbind' hTail _ sF4 hF4
  stk_chain hWF (ctxBuf.toNat + 40) from hF0, hF1, hF2, hF3, hF4
  pbind' hTail argsBuf sAB hAllocAB
  obtain ⟨rfl, hAB_hi, hsAB⟩ :=
    stackAlloc_at (sp := ctxBuf - 256 - 40) hAllocAB (by decide) (hWF.sp.trans (by rw [hsFC])) (by omega)
  pbind' hTail _ sA0 hA0
  pbind' hTail _ sT0 hT0
  pbind' hTail _ sT1 hT1
  pbind' hTail _ sT2 hT2
  pbind' hTail _ sT3 hT3
  pbind' hTail _ settlePre hT4
  stk_chain hWT (ctxBuf.toNat + 40) from hA0, hT0, hT1, hT2, hT3, hT4
  have hSettleSp : settlePre.stackSp.toNat = (ctxBuf - 256 - 40 - 40).toNat := by rw [hWT.sp, hsAB]
  have hSettleStack : MemBelowBoundOr (ctxBuf.toNat + 40) afterCpi settlePre (fun _ => False) :=
    MemBelowBoundOr.trans_same (s2 := sFC) (fun _ _ => by rw [hsFC]) (hWF.mem.trans_same
      (MemBelowBoundOr.trans_same (s2 := sAB) (fun _ _ => by rw [hsAB]) hWT.mem))
  have hSettleMemPre : MemStackOr (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).inDirtySlots [5]) :=
    (hAfterMem.trans (memBelowBound_toMemStackOr (Nat.le_refl _)
      ((hSettleStack.mono_bound hCtx40Hi).weaken (Nat.le_refl _) (fun _ hF => False.elim hF)))).weaken
      (fun _ hx => hx.elim id False.elim)
  have _ : (56 : UInt64).toNat = 56 := rfl
  have hCNoW : ctxBuf.toNat + 56 < 2 ^ 64 := by omega
  have hSettleC1 : settlePre.readU64 (ctxBuf + 8) = mktArr := by
    read_stack_field hT1 preserved_by hT4, hT3, hT2
  have hSettleC3 : settlePre.readU64 (ctxBuf + 24) = k8.toUInt64 := by
    read_stack_field hT3 preserved_by hT4
  have hSettleC4 : settlePre.readU64 (ctxBuf + 32) = ctxBuf - 256 - 40 - 40 := storeU64_read hT4
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j) := fun j hj =>
    (readU64_mktArr_eq (lo := ctxBuf.toNat + 40) (by omega) hCtxGe.2.2.2 (by omega) fun x hx _ =>
      hSettleStack x (not_or_intro (by omega) id)).trans (hAfterMktArr j hj)
  have hSettleAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → settlePre.mem x = afterCpi.mem x := fun x hx =>
    hSettleStack x (not_or_intro (by omega) id)
  have hNon5Agree (j : Fin metas.length) (nd : (fullBundle hB progId).nonDup j = true)
      (hClean : j.val ≠ 5) :=
    ((fullBundle hB progId).slot_unchanged_of_memStackOr hSettleMemPre nd
      (fun h => hClean (List.mem_singleton.mp h))).1
  have hZeroToNat : (0 : UInt64).toNat = 0 := rfl
  have h5Ge := fullBundle_slotPtr_ge_accLo hB progId (by omega : 5 ≤ metas.length)
  have h5NW := fullBundle_slotPtr_noWrap hB progId (j := 5) (by omega) hNd5
  have h5DP : ((fullBundle hB progId).dataPtr 5).toNat = ((fullBundle hB progId).slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  obtain ⟨hDOut, hP1Out, hP3Out, hMktsOut, hLoopMem, hMcEnd, hImTrace⟩ :=
    settleMatcherOffersLoop_spec_full hB progId (i := 0) (k := k8.toUInt64) (s := settlePre) (sAfterCpi := afterCpi)
      (by omega) hk8Nat hMLen
      (by omega) (by omega) hCtxGe.2.2.2
      (hZeroToNat ▸ by omega) (by omega)
      hMcSz (fun x hx => hSettleAbv x (by
        unfold inSpanNat at hx
        omega))
      hSettleC1 hSettleC3 hSettleC4
      hNd0 hNd1 hNd3 hNd5 hSz0 hSz1 hSz3 hdSv hp1Sv hp2Sv
      (fun j _ hj2 => by
        obtain ⟨hjLt, _, hNdJ, _, _, hmS, hmIs, _, hmSv⟩ := hPrepMkts j (Nat.zero_le _) hj2
        exact ⟨hjLt, hSettleMktArr j hj2, hNdJ, hSzOf hmS hmIs.2.1, hmSv⟩)
      hTail
  have hNon5Hdr : ∀ (j : Fin metas.length), (fullBundle hB progId).nonDup j = true → j.val ≠ 5 →
      AccMemUnchanged (fullBundle hB progId).sPre sPost ((fullBundle hB progId).slotPtr j.val) 88 :=
    fun j hndJ hne5 x hx => by
    have hjGe := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt j.isLt)
    have hPostHdr : AccMemUnchanged settlePre sPost ((fullBundle hB progId).slotPtr j.val) 88 :=
      hdr_unchanged_of_memStackOr_dirtyDataSlots (fullBundle hB progId)
        (memBelowBound_toMemStackOr (by omega) hLoopMem) hndJ
    refine (hNon5Agree j hndJ hne5 x ?_).trans (hPostHdr x hx)
    have _ : (88 : UInt64).toNat = 88 := rfl
    have hjNW : ((fullBundle hB progId).slotPtr j.val).toNat + 88 +
        ((fullBundle hB progId).acct j).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
      fullBundle_slotPtr_noWrap hB progId j.isLt hndJ
    have hlen : (UInt64.ofNat (88 + ((fullBundle hB progId).acct j).data.size)).toNat =
        88 + ((fullBundle hB progId).acct j).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold inSpan at hx ⊢
    omega
  have hNon5DataAgree (j : Fin metas.length) (sz : UInt64)
      (nd : (fullBundle hB progId).nonDup j = true) (hne : j.val ≠ 5)
      (fit : sz.toNat ≤ ((fullBundle hB progId).acct j).data.size) :
      AccMemUnchanged (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).dataPtr j.val) sz := by
    let b := fullBundle hB progId
    have hInfo := b.slot_info nd
    have hLen : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hFrame := (b.slot_unchanged_of_memStackOr hSettleMemPre nd
      (fun h => hne (List.mem_singleton.mp h))).2
    exact fun x hx => hFrame x (by
      change inSpan (b.dataPtr j.val) sz x at hx
      change sz.toNat ≤ (b.acct j).data.size at fit
      unfold inSpan at hx ⊢
      rw [hLen]
      omega)
  have hDPreEq : Dex.read settlePre ((fullBundle hB progId).dataPtr 0) =
      Dex.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 0) :=
    Dex.read_eq_of_mem_agree hdSv
      (fun x hx => hNon5DataAgree ⟨0, by omega⟩ Dex.size hNd0 (show 0 ≠ 5 by omega) hSz0 x hx)
  have hPflPre (j : Fin metas.length) (nd : (fullBundle hB progId).nonDup j = true)
      (hne : j.val ≠ 5) (hSize : PflOff.size.toNat ≤ ((fullBundle hB progId).acct j).data.size)
      (hv : SpanValid ((fullBundle hB progId).dataPtr j.val) PflOff.size) :
      PflPres (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).dataPtr j.val) :=
    let ⟨hHdr, hLegs⟩ := pfl_reads_of_unchanged hv (hNon5DataAgree j _ nd hne hSize)
    PflPres.of_reads hHdr hLegs
  have hP1PreEq := hPflPre ⟨1, by omega⟩ hNd1 (show 1 ≠ 5 by omega) hSz1 hp1Sv
  have hP3PreEq := hPflPre ⟨3, by omega⟩ hNd3 (show 3 ≠ 5 by omega) hSz3 hp2Sv
  have hLoopStack := memBelowBound_toMemStackOr (by omega) hLoopMem
  have hTotDirtyMem : MemStackOr (fullBundle hB progId).sPre sPost
      ((fullBundle hB progId).inDirtySlots (5 :: 0 :: 1 :: 3 :: mktIdxList k8.toUInt64)) :=
    (hSettleMemPre.trans_union hLoopStack).weaken fun _ hx => by
      rcases hx with ⟨i, hi, nd, hp⟩ | hData
      · exact ⟨i, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hi)), nd, hp⟩
      · obtain ⟨i, hi, nd, hp⟩ := (fullBundle hB progId).inDirtyDataSlots_sub_inDirtySlots hData
        exact ⟨i, List.mem_cons.mpr (Or.inr hi), nd, hp⟩
  have hSlot5Magic : ∀ a', (commitTx c metas signers sPost).accts ((fullBundle hB progId).key ⟨5, by omega⟩) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
    intro a' hCommit5
    by_cases hLt4 : a'.data.size < 4
    · exact Or.inl hLt4
    · right
      have hGe4 : 4 ≤ a'.data.size := Nat.le_of_not_lt hLt4
      have hB5 : ∀ off : Nat, off < 4 →
          byteArrayRead a'.data off = afterCpi.mem ((fullBundle hB progId).dataPtr 5 + UInt64.ofNat off) := by
        intro off hoff
        rw [commitTx_slot_readU8 c metas signers sPost (j := 5) (by omega) rfl
          ((fullBundle hB progId).hNonDup ⟨5, by omega⟩ hNd5) hW5_w hCommit5 off (by omega)]
        exact hMcEnd ((fullBundle hB progId).dataPtr 5 + UInt64.ofNat off) (by
          have hoffU : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hAdd := u64_add_toNat_noWrap (a := (fullBundle hB progId).dataPtr 5) (b := UInt64.ofNat off) (by omega)
          unfold inSpanNat
          omega)
      have hMagCpi : afterCpi.readU32 ((fullBundle hB progId).dataPtr 5) = MAGIC_MRET := by
        have h := hHdrV.1
        unfold MatcherRetHeader.read MatcherRetHeader.magicOff at h
        rw [u64_add_0] at h
        exact h
      rw [← hMagCpi]
      unfold byteArrayReadU32 SvmState.readU32
      rw [hB5 0 (by decide), hB5 1 (by decide), hB5 2 (by decide), hB5 3 (by decide)]
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0,
        show UInt64.ofNat 1 = 1 from rfl, show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl]
  refine ⟨k8.toUInt64, preSeq + 1, reqBuf, ctxBuf, sPrepCpi, afterCpi, settlePre, by omega,
    hKChk.1, hKChk.2, hMLen, hNd0, hNd1, hNd3, hNd4, hNd5, hWD_w, hW1_w, hW3_w, hW5_w,
    ⟨dAcct, hdSome, hdOwn, hdSz, hdMag⟩,
    ⟨p1Acct, hp1Some, ⟨hp1Own, hp1Sz, hp1Mag⟩, hP1Dex⟩,
    ⟨p2Acct, hp2Some, ⟨hp2Own, hp2Sz, hp2Mag⟩, hP2Dex⟩,
    ⟨hNotSpl, hMcChain⟩,
    hNon5Hdr ⟨0, by omega⟩ hNd0 (by dsimp only; omega),
    hNon5Hdr ⟨1, by omega⟩ hNd1 (by dsimp only; omega),
    hNon5Hdr ⟨3, by omega⟩ hNd3 (by dsimp only; omega),
    hDPreEq ▸ hDOut, hP1PreEq.trans hP1Out, hP3PreEq.trans hP3Out,
    fun j hj => by
      obtain ⟨hjLt, _, hNdJ, hWrtJ, mA, hmS, hmIs, hmDex, hmSv⟩ := hPrepMkts j (Nat.zero_le _) hj
      refine ⟨hjLt, hNdJ, hWrtJ, ⟨mA, hmS, hmIs, hmDex⟩, hNon5Hdr ⟨6 + j, hjLt⟩ hNdJ (show 6 + j ≠ 5 by omega), ?_⟩
      rw [← Market.read_eq_of_mem_agree hmSv fun x hx => hNon5DataAgree ⟨6 + j, hjLt⟩ Market.size hNdJ
        (show 6 + j ≠ 5 by omega) (hSzOf hmS hmIs.2.1) x hx]
      exact hMktsOut j (Nat.zero_le _) hj,
    hTotDirtyMem, hSlot5Magic, ?_, hHdrV.1, hHdrV.2.1, hHdrV.2.2.1, hImTrace⟩
  by_cases hHas : UInt64.ofNat metas.length ≥ 7 + k8.toUInt64
  · simp only [hHas, ↓reduceIte] at hBr
    pgets hBr
    exact Or.inl ⟨(fullBundle hB progId).slotPtr (6 + k8.toUInt64.toNat), hBr⟩
  · simp only [hHas, ↓reduceIte] at hBr
    exact Or.inr hBr
/-- **Op 23 (`handleTradeWithMatcher`) Chain-Step Preservation Theorem** (`TradeOpsPres.tradeWithMatcher`). -/
theorem handleTradeWithMatcher_pres (w : TypedWorld) : HandlerPres w .tradeWithMatcher := by
  intro c metas signers ix hCpi sPost hB hInv hPol _hSig hRun
  obtain ⟨k, _, _, _, _, _, _, hM7, hk1, _hk8, hMLen, hNd0, hNd1, hNd3, _hNd4, hNd5,
    hWD_w, hW1_w, hW3_w, _hW5_w, ⟨dAcct, hdSome, hIsD⟩, ⟨p1Acct, hp1Some, hIsP1, hP1Dex⟩,
    ⟨p2Acct, hp2Some, hIsP2, hP2Dex⟩, ⟨hNotSpl, mcAcct, hMcSome, hMcOwnEq, hMcNeProg⟩,
    hHdr0, hHdr1, hHdr3, hDOut, hP1Out, hP3Out, hMktsOut, hMemTot, hSlot5Magic, _, _, _, _, _⟩ :=
    handleTradeWithMatcher_core_spec hB hPol hRun
  have ⟨_wDA, wVA, _hwD, _hwDl, _hwVk, _hwBk, hwV, hwVi, _⟩ := hInv
  have hNeV5 : (fullBundle hB w.progId).key ⟨5, by omega⟩ ≠ w.vaultKey := by
    intro hEq
    rw [← hEq, hMcSome] at hwV
    cases hwV
    exact hNotSpl (hMcOwnEq.symm.trans hwVi.1)
  let mktSlots : List (Fin metas.length) :=
    (List.finRange k.toNat).map fun idx => ⟨6 + idx.val, by omega⟩
  have hSF : StepFacts w (.live .trade) c (commitTx c metas signers sPost) :=
    commitTx_tradeOps_stepFacts (fullBundle hB w.progId)
      (iDex := ⟨0, by omega⟩) (iPfl1 := ⟨1, by omega⟩) (iPfl2 := ⟨3, by omega⟩)
      hNd0 hNd1 hNd3 hWD_w hW1_w hW3_w
      hdSome hIsD hp1Some hIsP1 hp2Some hIsP2
      hHdr0 hHdr1 hHdr3 hDOut hP1Out hP3Out
      (mktSlots := mktSlots)
      (fun im him => by
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp him
        obtain ⟨hjLt, hNdJ, hWrtJ, hMktChain, hHdrJ, hMktPres⟩ := hMktsOut idx.val idx.isLt
        exact ⟨hNdJ, hWrtJ, hMktChain, hHdrJ, hMktPres⟩)
      (dirty := 5 :: 0 :: 1 :: 3 :: mktIdxList k)
      hMemTot
      (fun i _ hi => by
        simp only [List.mem_cons] at hi
        rcases hi with h5 | h0 | h1 | h3 | hm
        · have hi5 : i = ⟨5, by omega⟩ := Fin.ext h5
          rw [hi5]
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hNeV5, ⟨mcAcct, hMcSome, hMcNeProg⟩, hSlot5Magic⟩)))
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Or.inl (Fin.ext h1))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
        · obtain ⟨j, _, hj, hiEq⟩ := mem_mktIdxFrom hm
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, Fin.ext hiEq.symm⟩)))))
      hInv
  exact ⟨hSF.1, hSF.2.1, hSF.2.2.1, fun _ => hSF.2.2.2 rfl⟩
/-- **H2b Per-Opening-Leg Intermediate Margin Theorem** on compiled `handleTradeWithMatcher`:
    proves BOTH `mode = 0` (`PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot`)
    AND `mode = 4` (`NettedOpenImEnforced market long short args corePre corePost`)
    are enforced after each opening leg BEFORE entering the next leg `(i + 1)`. -/
theorem handleTradeWithMatcher_h2b_im_enforced
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (dex taker lp prog ctx : AccountView) (k seq : UInt64)
      (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState),
      1 ≤ k ∧ k ≤ MAX_LEGS ∧
      ((∃ extra : AccountView, cpiCallMatcher prog ctx extra lp request
          (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher prog ctx 0 0 request
          (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).status = 0 ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).seq = seq ∧
      Percolator.Verify.TypedTradeAndLiqSpecs.MatcherSettlement (AccountView.dataPtr dex) (AccountView.dataPtr taker)
        (AccountView.dataPtr lp) args 0 settlePre sPost ∧
      MatcherSettlementIm (AccountView.dataPtr dex) (AccountView.dataPtr taker)
        (AccountView.dataPtr lp) args 0 settlePre sPost := by
  obtain ⟨k, seq, request, args, beforeCpi, afterCpi, settlePre, _hM7, hk1, hk8, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCpiWit, hMag, hSt, hSeq, hIm⟩ :=
    handleTradeWithMatcher_core_spec hB hPol hRun
  exact ⟨(fullBundle hB progId).slotPtr 0, (fullBundle hB progId).slotPtr 1,
    (fullBundle hB progId).slotPtr 3, (fullBundle hB progId).slotPtr 4,
    (fullBundle hB progId).slotPtr 5, k, seq, request, args, beforeCpi, afterCpi, settlePre,
    hk1, hk8, hCpiWit, hMag, hSt, hSeq, hIm.toMatcherSettlement, hIm⟩
#print axioms handleTrade_pres
#print axioms handleTradeWithMatcher_pres
#print axioms handleTradeWithMatcher_h2b_im_enforced
end Op23Matcher
end Percolator.Verify.TypedTradeWire3
