/-
  Percolator.Verify.TypedTradeWire3

  Discharges the remaining 2 of 6 `TradeOpsPres` obligations of
  `Percolator.Verify.TypedChainComposition.TradeOpsPres`, plus H2b per-opening-leg
  intermediate IM enforcement on the compiled `handleTradeWithMatcher`:
    1. `handleTrade_pres : HandlerPres w .trade` (Op 11)
    2. `handleTradeWithMatcher_pres : HandlerPres w .tradeWithMatcher` (Op 23)
    3. `handleTradeWithMatcher_h2b_im_enforced` (mode 0 & mode 4 intermediate IM)
-/
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedTradeAndLiqSpecs

namespace Percolator.Verify.TypedTradeWire3

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition

/-! ### 1. Core Memory Framing (`MemBelowBoundOr` / `MemBelowSpOr`), Record Invariants, & Sum Helpers -/

/-- Memory writes confined either to `x.toNat < bound` (below caller stack boundary) or `W x`. -/
def MemBelowBoundOr (bound : Nat) (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  ∀ x : UInt64, ¬ (x.toNat < bound ∨ W x) → s'.mem x = s.mem x

/-- Memory writes confined either strictly below entry `s.stackSp` or inside `W`. -/
abbrev MemBelowSpOr (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  MemBelowBoundOr s.stackSp.toNat s s' W

theorem MemBelowBoundOr.refl (bound : Nat) (s : SvmState) (W : Ptr → Prop) :
    MemBelowBoundOr bound s s W := fun _ _ => rfl

theorem MemBelowBoundOr.weaken {b1 b2 : Nat} {s s' : SvmState} {W1 W2 : Ptr → Prop}
    (hb : b1 ≤ b2) (hw : ∀ x, W1 x → W2 x) (h : MemBelowBoundOr b1 s s' W1) :
    MemBelowBoundOr b2 s s' W2 := by
  intro x hx
  apply h x
  rintro (h1 | h2)
  · exact hx (Or.inl (Nat.lt_of_lt_of_le h1 hb))
  · exact hx (Or.inr (hw x h2))

theorem MemBelowBoundOr.trans_same {bound : Nat} {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h12 : MemBelowBoundOr bound s1 s2 W) (h23 : MemBelowBoundOr bound s2 s3 W) :
    MemBelowBoundOr bound s1 s3 W := fun x hx => (h23 x hx).trans (h12 x hx)

theorem MemBelowSpOr.trans {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h12 : MemBelowSpOr s1 s2 W) (hSp : s2.stackSp.toNat ≤ s1.stackSp.toNat)
    (h23 : MemBelowSpOr s2 s3 W) : MemBelowSpOr s1 s3 W :=
  MemBelowBoundOr.trans_same h12 (h23.weaken hSp (fun _ h => h))

theorem MemBelowBoundOr.to_memStackOr {bound : Nat} {s s' : SvmState} {W : Ptr → Prop}
    (hHi : bound ≤ STACK_MEM_HI.toNat) (h : MemBelowBoundOr bound s s' W) :
    MemStackOr s s' W := fun x hx => h x (by rintro (hl | hw); exact hx (Or.inl (by omega)); exact hx (Or.inr hw))

theorem MemBelowSpOr.of_acc {s s' : SvmState} {W : Ptr → Prop}
    (h : memEqOutside s'.mem s.mem W) : MemBelowSpOr s s' W :=
  fun x hx => h x (fun hw => hx (Or.inr hw))

theorem MemBelowSpOr.read_eq_of_disj {s s' : SvmState} {base sz : Ptr} {W : Ptr → Prop}
    (_hv : SpanValid base sz) (hLo : STACK_MEM_HI.toNat ≤ base.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDisj : ∀ x, inSpan base sz x → ¬ W x) (h : MemBelowSpOr s s' W) :
    AccMemUnchanged s s' base sz := by
  intro x hx
  refine (h x ?_).symm
  rintro (hStk | hW)
  · unfold inSpan at hx; omega
  · exact hDisj x hx hW

theorem storeU8_belowSp {base sz off : UInt64} {v : UInt8} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 1 ≤ sz.toNat)
    (h : LeanSVM.storeU8 base off v s = .ok () s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hW := storeU8_writesWithin hv hFit s () s' h
  obtain rfl := (storeU8_ok_iff _ _ _ _ _ _).mp h
  exact ⟨MemBelowSpOr.of_acc hW, rfl, rfl⟩

theorem storeU64_belowSp {base sz off v : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat)
    (h : LeanSVM.storeU64 base off v s = .ok () s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hW := storeU64_writesWithin hv hFit s () s' h
  obtain rfl := (storeU64_ok_iff _ _ _ _ _ _).mp h
  exact ⟨MemBelowSpOr.of_acc hW, by simp [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8], rfl⟩

theorem addU64AtErr_belowSp {base sz off d err r : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat)
    (h : addU64AtErr base off d err s = .ok r s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  obtain ⟨_, _, _, hs'⟩ := (addU64AtErr_ok_iff base off d err r s s').mp h
  have hSt : LeanSVM.storeU64 base off r s = .ok () s' := (storeU64_ok_iff base off r () s s').mpr hs'
  exact storeU64_belowSp hv hFit hSt

theorem subU64At_belowSp {base sz off d err r : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat)
    (h : subU64At base off d err s = .ok r s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  obtain ⟨_, _, _, hs'⟩ := (subU64At_ok_iff base off d err r s s').mp h
  have hSt : LeanSVM.storeU64 base off r s = .ok () s' := (storeU64_ok_iff base off r () s s').mpr hs'
  exact storeU64_belowSp hv hFit hSt

theorem pubkeyCopy_belowSp {base sz off src : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 32 ≤ sz.toNat)
    (h : LeanSVM.pubkeyCopy (base + off) src s = .ok () s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hNW := (hv.field_noWrap hFit).2.1
  have hW : memEqOutside s'.mem s.mem (inSpan base sz) :=
    WritesWithin.weaken (fun _ hx => hv.inSpan_sub hFit hx) (WritesWithin.pubkeyCopy (base + off) src hNW) s () s' h
  have ⟨hSp, _⟩ := pubkeyCopy_preserves_outside (base + off) src s s'
    (by have := hv.2; have := (hv.field_noWrap hFit).1; omega) h
  have hSl : s'.slot = s.slot := by
    unfold LeanSVM.pubkeyCopy rawLoadU64 rawStoreU64 at h
    simp only [Bind.bind, SolanaM.bind] at h
    cases h; rfl
  exact ⟨MemBelowSpOr.of_acc hW, hSp, hSl⟩

/-- Stack-only step with caller-stack preservation (`MemBelowSpOr`). -/
def StepOKB (s s' : SvmState) (k : Nat) : Prop :=
  StackStep s s' k ∧ MemBelowSpOr s s' (fun _ => False) ∧ s'.slot = s.slot

theorem StepOKB.refl (s : SvmState) (k : Nat) : StepOKB s s k :=
  ⟨StackStep.refl s k, MemBelowBoundOr.refl _ s _, rfl⟩

theorem StepOKB.trans {s1 s2 s3 : SvmState} {k1 k2 : Nat}
    (h1 : StepOKB s1 s2 k1) (h2 : StepOKB s2 s3 k2) : StepOKB s1 s3 (k1 + k2) :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h1.1.2 h2.2.1, h2.2.2.trans h1.2.2⟩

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
  intro x hx; rcases hx with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem QuadWall.inSpan_to_quadL {d m pL pS : Ptr} {x}
    (h : TriWall d m pL x) :
    QuadWall d m pL pS x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem QuadWall.inSpan_to_quadS {d m pL pS : Ptr} {x}
    (h : TriWall d m pS x) :
    QuadWall d m pL pS x :=
  QuadWall_symm (QuadWall.inSpan_to_quadL h)

theorem pfl_unchanged_of_memBelowSpOr {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMem : MemBelowSpOr s s' (TriWall d m pL)) :
    PortfolioHeader.read s' pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    PflPres s s' pS ∧ (∀ slot, PortImOk s pS slot → PortImOk s' pS slot) := by
  have pf := qf.pfS
  have hUnch : AccMemUnchanged s s' pS PflOff.size :=
    MemBelowSpOr.read_eq_of_disj pf.vp pf.vp.1 hHi (fun x hx hW => by
      rcases hW with h | h | h
      · exact not_inSpan_of_spansDisjoint pf.dp hx h
      · exact not_inSpan_of_spansDisjoint pf.mp hx h
      · exact not_inSpan_of_spansDisjoint qf.disjLS hx h) hMem
  have hHdr : PortfolioHeader.read s' pS = PortfolioHeader.read s pS :=
    PortfolioHeader.read_eq_of_mem_agree (pf.leg (by decide : (0 : UInt64).toNat < 8)).vp
      (fun x hx => hUnch x (by unfold inSpan at hx ⊢; consts; omega))
  have hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j) := by
    intro j hj
    have fj := pf.leg hj
    have hPtr := legPtrAt_toNat pf hj
    refine Leg.read_eq_of_mem_agree fj.vl (fun x hx => hUnch x ?_)
    unfold inSpan at hx ⊢; consts; omega
  refine ⟨hHdr, hLegs, ?_, ?_⟩
  · refine ⟨by rw [hHdr], by rw [hHdr], fun hex => ?_⟩
    unfold PflExact at hex ⊢
    rw [hHdr, activeLockedSum_eq_of_unchanged hLegs]
    exact hex
  · intro slot ⟨hIm, hAll⟩
    refine ⟨by rw [hHdr]; exact hIm, fun j hj hAct hSide => ?_⟩
    rw [hLegs j hj] at hAct hSide ⊢
    exact hAll j hj hAct hSide

theorem PortImOk_of_stackOnly {d m p : Ptr} (pf : PFrame d m p)
    {s s' : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMem : MemBelowSpOr s s' (fun _ => False)) {slot : Ptr}
    (h : PortImOk s p slot) : PortImOk s' p slot := by
  have hUnch : AccMemUnchanged s s' p PflOff.size :=
    MemBelowSpOr.read_eq_of_disj pf.vp pf.vp.1 hHi (fun _ _ hF => hF) hMem
  have hHdr : PortfolioHeader.read s' p = PortfolioHeader.read s p :=
    PortfolioHeader.read_eq_of_mem_agree (pf.leg (by decide : (0 : UInt64).toNat < 8)).vp
      (fun x hx => hUnch x (by unfold inSpan at hx ⊢; consts; omega))
  have hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
    intro j hj
    have fj := pf.leg hj
    have hPtr := legPtrAt_toNat pf hj
    refine Leg.read_eq_of_mem_agree fj.vl (fun x hx => hUnch x ?_)
    unfold inSpan at hx ⊢; consts; omega
  refine ⟨by rw [hHdr]; exact h.1, fun j hj hAct hSide => ?_⟩
  rw [hLegs j hj] at hAct hSide ⊢
  exact h.2 j hj hAct hSide

/-! ### 2. Stack-Only Helpers (`StepOKB`) & Margin/Freshness Specs -/

local macro "pbind" h:ident h1:ident : tactic =>
  `(tactic| (have __tmp := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $h; clear $h; rcases __tmp with ⟨_, _, $h1, $h⟩))

local macro "pbind'" h:ident v:rcasesPat s:rcasesPat h1:ident : tactic =>
  `(tactic| (have __tmp := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $h; clear $h; rcases __tmp with ⟨$v, $s, $h1, $h⟩))

theorem getClockSlot_stepB {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 41) (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') :
    r = s.slot ∧ StepOKB s s' 40 := by
  unfold Percolator.Core.Kernels.getClockSlot at h
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40]; have := hSp.1; omega), h40]
  have hSpNe : s.stackSp - 40 ≠ 0 := fun h0 => by
    have := congrArg UInt64.toNat h0; rw [hSubNat, UInt64.toNat_zero] at this; have := hSp.1; omega
  have hne : (s.stackSp - 40 == 0) = false := beq_false_of_ne hSpNe
  simp only [bind_ok_iff, stackAlloc_ok_iff, hAlign40, require_ok_iff, loadU64_ok_iff, u64_add_0] at h
  rcases h with ⟨buf, s1, ⟨rfl, rfl⟩, rc, s2, hclk, _, s3, ⟨hrc, rfl⟩, hr, rfl⟩
  unfold sysGetClock at hclk
  rw [hne] at hclk; simp only [Bool.false_eq_true, ↓reduceIte] at hclk
  split at hclk
  · cases hclk
  · rename_i hNotBad
    have hF : (decide ((s.stackSp - 40).toNat ≥ ACC_MEM_LO.toNat) ||
        ((s.stackSp - 40).toNat % 8 != 0)) = false := Bool.eq_false_iff.mpr hNotBad
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hF
    have hAcc : (s.stackSp - 40).toNat < ACC_MEM_LO.toNat := Nat.lt_of_not_le hF.1
    have hMod : (s.stackSp - 40).toNat % 8 = 0 := hF.2
    cases hclk
    rcases (sysGetClock_spec (s.stackSp - 40) { s with stackSp := s.stackSp - 40 }).2 hSpNe hAcc hMod with
      ⟨sClk, hClkEq, hSlot, _, _, _, _⟩
    unfold sysGetClock at hClkEq
    rw [hne] at hClkEq; simp only [Bool.false_eq_true, ↓reduceIte, Bool.eq_false_iff.mpr hNotBad] at hClkEq
    cases hClkEq
    have hAccVal : ACC_MEM_LO.toNat = 0x400000000 := by decide
    have hb : (s.stackSp - 40).toNat + 40 < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_right hAcc 40) (by rw [hAccVal]; decide)
    have hOff : ∀ c : UInt64, c.toNat ≤ 32 → (s.stackSp - 40 + c).toNat = (s.stackSp - 40).toNat + c.toNat :=
      fun c hc => u64_add_toNat_noWrap (by omega)
    have hOut : ∀ (x c : UInt64), c.toNat ≤ 32 →
        ¬ (x.toNat < s.stackSp.toNat) → ¬ inSpan (s.stackSp - 40 + c) 8 x := by
      intro x c hc hx hin; apply hx; unfold inSpan at hin; rw [hOff c hc] at hin
      have h8 : (8 : UInt64).toNat = 8 := rfl; rw [hSubNat, h8] at hin; have := hSp.1; omega
    have hSpWrite : ∀ (st : SvmState) (c v : UInt64), (st.writeU64 c v).stackSp = st.stackSp := fun _ _ _ => rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h8  : (8 : UInt64).toNat = 8 := rfl
    refine ⟨hr.trans hSlot, ⟨by simp only [hSpWrite]; rw [hSubNat]; have := hSp.1; omega,
      by simp only [hSpWrite]; rw [hSubNat]; exact Nat.sub_le _ _⟩, ?_, rfl⟩
    intro x hx
    have hxNot : ¬ (x.toNat < s.stackSp.toNat) := fun hl => hx (Or.inl hl)
    rw [mem_writeU64_outside_span _ _ x _ (by rw [hOff 32 (by decide), h32]; omega) (hOut x 32 (by decide) hxNot),
        mem_writeU64_outside_span _ _ x _ (by rw [hOff 24 (by decide), h24]; omega) (hOut x 24 (by decide) hxNot),
        mem_writeU64_outside_span _ _ x _ (by rw [hOff 16 (by decide), h16]; omega) (hOut x 16 (by decide) hxNot),
        mem_writeU64_outside_span _ _ x _ (by rw [hOff 8  (by decide), h8]; omega)  (hOut x 8  (by decide) hxNot),
        mem_writeU64_outside_span _ _ x _ (by omega) (by
          intro hin; apply hxNot; unfold inSpan at hin; rw [hSubNat, h8] at hin; have := hSp.1; omega)]

theorem getClockSlot_cpiFields {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 41) (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId := by
  unfold Percolator.Core.Kernels.getClockSlot at h
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40]; have := hSp.1; omega), h40]
  have hSpNe : s.stackSp - 40 ≠ 0 := fun h0 => by
    have := congrArg UInt64.toNat h0; rw [hSubNat, UInt64.toNat_zero] at this; have := hSp.1; omega
  have hne : (s.stackSp - 40 == 0) = false := beq_false_of_ne hSpNe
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
  have hMem : MemBelowSpOr s s' (fun _ => False) := by
    rcases mulDiv64_state_eq a b d q s s' h with rfl | rfl
    · exact MemBelowBoundOr.refl _ _ _
    · have h8 : (8 : UInt64).toNat = 8 := rfl
      have hSubNat : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
        rw [u64_sub_toNat_noWrap (by rw [h8]; exact hSp.1), h8]
      have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      have hNW : (s.stackSp - 8).toNat + 8 ≤ 2 ^ 64 := by have := hSp.1; have := hSp.2; omega
      intro x hx
      refine mem_writeU64_outside_span _ _ x _ hNW (fun hin => hx (Or.inl ?_))
      unfold inSpan at hin; rw [hSubNat, h8] at hin; have := hSp.1; omega
  exact ⟨hd, hq, hSt, hMem, hs'⟩

theorem mulDiv64Ceil_stepB {a b d q : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Math.mulDiv64Ceil a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ StepOKB s s' 8 := by
  have ⟨hd, hq, _, _, _, hSt, _, _, hs'⟩ := mulDiv64Ceil_full_spec a b d q s s' hSp h
  have hMem : MemBelowSpOr s s' (fun _ => False) := by
    unfold Math.mulDiv64Ceil at h
    by_cases hdv : (d != 0) = true
    · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hdv, ↓reduceIte, SolanaM.pure] at h
      by_cases hz : (a == 0 || b == 0) = true
      · simp only [hz, ↓reduceIte] at h; cases h; exact MemBelowBoundOr.refl _ _ _
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
        unfold SolanaM.bind at h
        cases hmd : Math.mulDiv64 a b d s with
        | err _ _ => rw [hmd] at h; cases h
        | ok q0 s1 =>
          rw [hmd] at h; dsimp only at h
          have ⟨_, _, _, hM1, _⟩ := mulDiv64_stepB hSp hmd
          split at h
          · split at h
            · cases h; exact hM1
            · rw [PureM.checkedAdd64 q0 1 s1 q s' h]; exact hM1
          · split at h
            · cases h; exact hM1
            · rw [PureM.checkedAdd64 q0 1 s1 q s' h]; exact hM1
    · simp only [Bind.bind, SolanaM.bind, SolanaM.require, hdv, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
      cases h
  exact ⟨hd, hq, hSt, hMem, hs'⟩

theorem mulDiv64Sat_stepB {a b d q : UInt64} {s s' : SvmState}
    (_hd : 0 < d.toNat) (hSp : StackRoom s 8) (h : mulDiv64Sat a b d s = .ok q s') :
    StepOKB s s' 8 := by
  unfold mulDiv64Sat at h
  by_cases hc : mulHi64 a b ≥ d
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact StepOKB.refl _ _
  · simp only [hc, ↓reduceIte] at h
    exact (mulDiv64_stepB hSp h).2.2

theorem mulDiv64CeilSat_stepB {a b d q : UInt64} {s s' : SvmState}
    (_hd : 0 < d.toNat) (hSp : StackRoom s 8) (h : mulDiv64CeilSat a b d s = .ok q s') :
    StepOKB s s' 8 := by
  unfold mulDiv64CeilSat at h
  by_cases hc : mulHi64 a b ≥ d
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact StepOKB.refl _ _
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨qq, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hOk := (mulDiv64_stepB hSp h1).2.2
    split at h2
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h2; exact hOk
    · split at h2
      · split at h2 <;> (obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h2; exact hOk)
      · split at h2 <;> (obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h2; exact hOk)

theorem effQtyCeil_stepB {rawB oi raw r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : effQtyCeil rawB oi raw s = .ok r s') :
    StepOKB s s' 8 := by
  unfold effQtyCeil at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
  · split at h
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
    · exact (mulDiv64Ceil_stepB hSp h).2.2

theorem legCloseCap_stepB {rawB oi raw r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : legCloseCap rawB oi raw s = .ok r s') :
    StepOKB s s' 8 := by
  unfold legCloseCap at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
  · split at h
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
    · exact (mulDiv64_stepB hSp h).2.2

theorem sideEffQty_stepB {mData : Ptr} {side : UInt8} {rawB r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : sideEffQty mData side rawB s = .ok r s') :
    StepOKB s s' 8 := by
  unfold sideEffQty at h
  obtain ⟨_, _, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h1
  obtain ⟨_, _, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h2
  exact effQtyCeil_stepB hSp h

theorem legEffectiveQty_stepB {mData lp : Ptr} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : legEffectiveQty mData lp s = .ok r s') :
    StepOKB s s' 8 := by
  unfold legEffectiveQty at h
  pbind h h1; obtain ⟨_, rfl⟩ := (Leg.get_side_ok_iff _ _ _ _).mp h1
  pbind h h2; obtain ⟨_, rfl⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h2
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
  · exact sideEffQty_stepB hSp h

theorem computeMarginReq_stepB {eff mark bps r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : computeMarginReq eff mark bps s = .ok r s') :
    StepOKB s s' 16 := by
  unfold computeMarginReq at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
  · obtain ⟨q1, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hs1 := (mulDiv64Ceil_stepB (hSp.mono (by omega)) h1).2.2
    have hs2 := (mulDiv64Ceil_stepB (hs1.1.room_after (need := 8) (k := 8) hSp) h2).2.2
    exact hs1.trans hs2

theorem computeMarginWithAdlFloor_stepB {eff oi raw mark bps floor r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') :
    StepOKB s s' 16 := by
  unfold computeMarginWithAdlFloor at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
  · obtain ⟨q0, s1, h1, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hs1 := computeMarginReq_stepB hSp h1
    obtain ⟨q, s2, hadd, h2⟩ := (bind_ok_iff _ _ _ _ _).mp hb
    obtain ⟨_, _, _, rfl⟩ := MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hadd
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h2
    exact hs1

theorem activeEffQty_stepB {isAct : Bool} {rawB oi raw r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : activeEffQty isAct rawB oi raw s = .ok r s') :
    StepOKB s s' 8 := by
  unfold activeEffQty at h
  cases isAct
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
  · simp only [↓reduceIte] at h
    exact effQtyCeil_stepB hSp h

theorem computeMarginWithFloor_stepB {eff mark bps floor r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : computeMarginWithFloor eff mark bps floor s = .ok r s') :
    StepOKB s s' 16 := by
  unfold computeMarginWithFloor at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
  · obtain ⟨q, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hs1 := computeMarginReq_stepB hSp h1
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h2
    exact hs1

theorem deriveAdlU64_stepB {oi raw r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : deriveAdlU64 oi raw s = .ok r s') :
    r ≤ ADL_ONE ∧ StepOKB s s' 8 := by
  have ⟨_, hrLe, _⟩ := deriveAdlU64_spec hSp h
  have hrU : r ≤ ADL_ONE := UInt64.le_iff_toNat_le.mpr (by rw [c_adl_one]; exact hrLe)
  unfold deriveAdlU64 at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact ⟨hrU, StepOKB.refl _ _⟩
  · exact ⟨hrU, (mulDiv64_stepB hSp h).2.2⟩

theorem postAdlRawAddU64_stepB {qty oiSide rawSide r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : postAdlRawAddU64 qty oiSide rawSide s = .ok r s') :
    StepOKB s s' 8 := by
  unfold postAdlRawAddU64 at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
  · pbind h h1; obtain ⟨_, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h1
    split at h
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
    · pbind h h2; obtain ⟨_, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h2
      pbind h h3
      have hs := (mulDiv64_stepB hSp h3).2.2
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact hs

theorem proportionalRawRedU64_stepB {qty rawLeg rawSide oiSide r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : proportionalRawRedU64 qty rawLeg rawSide oiSide s = .ok r s') :
    StepOKB s s' 8 := by
  unfold proportionalRawRedU64 at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
  · split at h
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
    · pbind h h1
      have hs := (mulDiv64Ceil_stepB hSp h1).2.2
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact hs

theorem sideCapAndRedU64_stepB {oiSide rMktSide rLeg qty r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : sideCapAndRedU64 oiSide rMktSide rLeg qty s = .ok r s') :
    StepOKB s s' 16 := by
  unfold sideCapAndRedU64 at h
  pbind' h _ s0 h1; obtain ⟨_, hs0⟩ := (require_ok_iff _ _ _ _ _).mp h1; subst s0
  have hTail : ∀ (cap : UInt64) (s1 : SvmState), StepOKB s s1 8 →
      (do SolanaM.require (qty ≤ cap) PErr.invalidParams
          let red0 ← proportionalRawRedU64 qty rLeg rMktSide oiSide
          let red := if qty == cap then rLeg else red0
          SolanaM.require (red > 0 && rLeg >= red && rMktSide >= red) PErr.invalidParams
          pure red) s1 = .ok r s' →
      StepOKB s s' 16 := by
    intro cap s1 hs1 hk
    pbind' hk _ s1' h3; obtain ⟨_, hs1'⟩ := (require_ok_iff _ _ _ _ _).mp h3; subst s1'
    pbind' hk _ s2 h4
    have hs2 := proportionalRawRedU64_stepB (hs1.1.room_after (need := 8) (k := 8) hSp) h4
    pbind' hk _ s2' h5; obtain ⟨_, hs2'⟩ := (require_ok_iff _ _ _ _ _).mp h5; subst s2'
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hk
    exact hs1.trans hs2
  by_cases hc : (oiSide == rMktSide) = true
  · simp only [hc, ↓reduceIte] at h
    pbind' h cap s1 h2; obtain ⟨_, hs1⟩ := (pure_ok_iff _ _ _ _).mp h2; subst s1
    exact hTail cap s (StepOKB.refl _ _) h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    pbind' h q s1 hq
    have hms := (mulDiv64_stepB (hSp.mono (by omega)) hq).2.2
    pbind' h cap s2 h2; obtain ⟨_, hs2⟩ := (pure_ok_iff _ _ _ _).mp h2; subst s2
    exact hTail cap s1 hms h

theorem legCloseCapU64_stepB {mData pflData mid : Ptr} {targetSide : UInt8} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : legCloseCapU64 mData pflData mid targetSide s = .ok r s') :
    StepOKB s s' 8 := by
  unfold legCloseCapU64 at h
  pbind' h slot s1 hFind
  obtain ⟨rfl, _⟩ := findLegLoop_spec pflData mid 0 slot s s1 hFind
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
  · pbind h h2; obtain ⟨_, rfl⟩ := (Leg.get_side_ok_iff _ _ _ _).mp h2
    split at h
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
    · pbind h h3; obtain ⟨_, rfl⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h3
      split at h
      · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
      · pbind h h4; obtain ⟨_, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h4
        pbind h h5; obtain ⟨_, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h5
        split at h
        · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
        · split at h
          · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact StepOKB.refl _ _
          · pbind h h6
            have hs := (mulDiv64_stepB hSp h6).2.2
            obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
            exact hs

theorem checkOracleFresh_pure (mData curSlot : UInt64) : PureM (checkOracleFresh mData curSlot) := by
  unfold checkOracleFresh
  exact PureM.bind (fun s _ s' h => ((Market.get_lastOracleSlot_ok_iff _ _ _ _).mp h).2) fun _ =>
    PureM.bind (fun s _ s' h => ((Market.get_maxStaleness_ok_iff _ _ _ _).mp h).2) fun _ =>
      PureM.require _ _

private theorem findMktInArrLoop_pure' (mktArr lpKey i count : UInt64) :
    PureM (findMktInArrLoop mktArr lpKey i count) := by
  intro s r s' hok
  unfold findMktInArrLoop at hok
  by_cases hlt : i < count
  · simp only [hlt, ↓reduceDIte] at hok
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.pubkeyEq _ _) hok with ⟨_, _, hok⟩
    cases ‹Bool›
    · simp only [Bool.false_eq_true, ↓reduceIte] at hok
      exact findMktInArrLoop_pure' mktArr lpKey (i + 1) count s r s' hok
    · simp only [↓reduceIte, pure_ok_iff] at hok; exact hok.2
  · simp only [hlt, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
termination_by (count.toNat - i.toNat)
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hltN : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

private theorem findMktInTrailLoop_pure' (cur lpKey rem : UInt64) :
    PureM (findMktInTrailLoop cur lpKey rem) := by
  intro s r s' hok
  unfold findMktInTrailLoop at hok
  by_cases hpos : rem > 0
  · simp only [hpos, ↓reduceDIte] at hok
    pbind' hok tag s1 hTag
    obtain ⟨_, hs1⟩ := (rawLoadU8_ok_iff _ _ _ _).mp hTag; subst s1
    split at hok
    · rcases bind_pureM_ok (PureM.pubkeyEq _ _) hok with ⟨eqB, _, hok⟩
      cases eqB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hok
        rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨nxt, _, hok⟩
        exact findMktInTrailLoop_pure' nxt lpKey (rem - 1) s r s' hok
      · simp only [↓reduceIte, pure_ok_iff] at hok; exact hok.2
    · rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨nxt, _, hok⟩
      exact findMktInTrailLoop_pure' nxt lpKey (rem - 1) s r s' hok
  · simp only [hpos, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
termination_by rem.toNat
decreasing_by
  all_goals
    have hposN : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp hpos
    have h1 : (1 : UInt64).toNat = 1 := rfl
    change (rem - 1).toNat < rem.toNat
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega

theorem verifyLegFreshAgainstMkt_stepB (pflData lp mkt progId curSlot : UInt64)
    (rl : Bool) {s s' : SvmState} (hSp : StackRoom s 24)
    (hok : verifyLegFreshAgainstMkt pflData lp mkt progId curSlot rl s = .ok () s') :
    StepOKB s s' 24 := by
  unfold verifyLegFreshAgainstMkt at hok
  rcases bind_pureM_ok (PureM.requireKeyEq _ _ _) hok with ⟨_, _, hok⟩
  rcases bind_pureM_ok (PureM.dataLen _) hok with ⟨_, _, hok⟩
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU32_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok
  by_cases hNorm : (s.readU8 (lp + Leg.bankruptMarkOff) == 0 || rl) = true
  · simp only [hNorm, ↓reduceIte] at hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU8_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    obtain ⟨effRaw, s1, hEff, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
    have h1 := effQtyCeil_stepB (hSp.mono (by omega)) hEff
    obtain ⟨expMm, s2, hMm, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
    have h2 := computeMarginWithAdlFloor_stepB (h1.1.room_after (need := 16) hSp) hMm
    have hok := bind_loadU64_ok hok
    obtain ⟨_, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hok
    exact h1.trans h2
  · simp only [hNorm, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    obtain ⟨loss, s1, hCeil, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
    have h1 := mulDiv64CeilSat_stepB (by decide) (hSp.mono (by omega)) hCeil
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    obtain ⟨_, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hok
    exact h1.mono (by omega)

theorem verifyLegMktFresh_stepB (pflData lp freshCtx curSlot : UInt64)
    (rl : Bool) {s s' : SvmState} (hSp : StackRoom s 24)
    (hok : verifyLegMktFresh pflData lp freshCtx curSlot rl s = .ok () s') :
    StepOKB s s' 24 := by
  unfold verifyLegMktFresh at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hm1 : ∃ m1, (if (m1 != 0) = true then do
        SolanaM.require (m1 != 0) PErr.stalePortfolioLeg
        verifyLegFreshAgainstMkt pflData lp m1 (s.readU64 (freshCtx + 0)) curSlot rl
      else if s.readU64 (freshCtx + 32) > 0 then do
        let mFound ← findMktInTrailLoop (s.readU64 (freshCtx + 24)) (lp + Leg.marketOff) (s.readU64 (freshCtx + 32))
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        verifyLegFreshAgainstMkt pflData lp mFound (s.readU64 (freshCtx + 0)) curSlot rl
      else do
        let mFound : UInt64 := 0
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        verifyLegFreshAgainstMkt pflData lp mFound (s.readU64 (freshCtx + 0)) curSlot rl) s = .ok () s' := by
    by_cases hna : s.readU64 (freshCtx + 16) > 0
    · simp only [hna, ↓reduceIte] at hok
      pbind' hok m1 s1 hM1
      have hs1 : s1 = s := findMktInArrLoop_pure' _ _ _ _ s m1 s1 hM1; subst s1; exact ⟨m1, hok⟩
    · simp only [hna, ↓reduceIte] at hok; exact ⟨0, hok⟩
  obtain ⟨m1, hok⟩ := hm1
  have hTail : ∃ mFound,
      (do
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        verifyLegFreshAgainstMkt pflData lp mFound (s.readU64 (freshCtx + 0)) curSlot rl) s = .ok () s' := by
    split at hok
    · exact ⟨m1, hok⟩
    · split at hok
      · pbind' hok mF s2 hTr
        have hs2 : s2 = s := findMktInTrailLoop_pure' _ _ _ s mF s2 hTr; subst s2; exact ⟨mF, hok⟩
      · exact ⟨0, hok⟩
  obtain ⟨mFound, hok⟩ := hTail
  have ⟨_, hok⟩ := bind_require_ok hok
  exact verifyLegFreshAgainstMkt_stepB pflData lp mFound _ curSlot rl hSp hok

theorem checkAllLegsFreshLoop_stepB {d m p : Ptr} (pf : PFrame d m p)
    (fc cur idx : UInt64) (rl : Bool) {s s' : SvmState}
    (hSp : StackRoom s ((8 - idx.toNat) * 24))
    (h : checkAllLegsFreshLoop p fc cur idx rl s = .ok () s') :
    StepOKB s s' ((8 - idx.toNat) * 24) ∧
    ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      let L := Leg.read s' (legPtrAt p j)
      L.active ≠ 0 → L.side ≠ SIDE_FLAT →
        L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm) := by
  have key : ∀ (n : Nat) (idx : UInt64) (s : SvmState), 8 - idx.toNat = n →
      StackRoom s ((8 - idx.toNat) * 24) →
      checkAllLegsFreshLoop p fc cur idx rl s = .ok () s' →
      StepOKB s s' ((8 - idx.toNat) * 24) ∧
      ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
        let L := Leg.read s' (legPtrAt p j)
        L.active ≠ 0 → L.side ≠ SIDE_FLAT →
          L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
    intro idx s hn hRoom h
    rw [checkAllLegsFreshLoop] at h
    split at h
    · rename_i hge
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨StepOKB.refl _ _, fun j hj hj8 => by have := ge8_of_ge hge; omega⟩
    · rename_i hlt
      have h8 := lt8_of_not_ge hlt
      have hs := succ_toNat h8
      have hLegEq : ∀ (sa sb : SvmState) (j : UInt64), j.toNat < 8 →
          sa.stackSp.toNat ≤ STACK_MEM_HI.toNat → MemBelowSpOr sa sb (fun _ => False) →
          Leg.read sb (legPtrAt p j) = Leg.read sa (legPtrAt p j) := by
        intro sa sb j hj hHi hM
        have fj := pf.leg hj
        have hPtr := legPtrAt_toNat pf hj
        have hUnch := MemBelowSpOr.read_eq_of_disj fj.vl (by have := pf.vp.1; omega) hHi (fun _ _ hF => hF) hM
        exact Leg.read_eq_of_mem_agree fj.vl hUnch
      have hfin : ∀ (sMid : SvmState),
          StepOKB s sMid 24 →
          checkAllLegsFreshLoop p fc cur (idx + 1) rl sMid = .ok () s' →
          ((Leg.read s (legPtrAt p idx)).active ≠ 0 → (Leg.read s (legPtrAt p idx)).side ≠ SIDE_FLAT →
            (Leg.read s (legPtrAt p idx)).lastRefreshSlot = cur ∧
            (rl = true → (Leg.read s (legPtrAt p idx)).bankruptMark = 0 ∧
              (Leg.read s (legPtrAt p idx)).cachedMm ≤ (Leg.read s (legPtrAt p idx)).lockedMm)) →
          StepOKB s s' ((8 - idx.toNat) * 24) ∧
          ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
            let L := Leg.read s' (legPtrAt p j)
            L.active ≠ 0 → L.side ≠ SIDE_FLAT →
              L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm) := by
        intro sMid hStepMid hNext hIdx
        have hRoomNext : StackRoom sMid ((8 - (idx + 1).toNat) * 24) :=
          hStepMid.1.room_after (hRoom.mono (by rw [hs]; omega))
        obtain ⟨hStepRest, hAllRest⟩ := ih (8 - (idx + 1).toNat) (by omega) (idx + 1) sMid rfl hRoomNext hNext
        have hTotStep : StepOKB s s' ((8 - idx.toNat) * 24) :=
          (hStepMid.trans hStepRest).mono (by rw [hs]; omega)
        refine ⟨hTotStep, fun j hj hj8 hAct hSide => ?_⟩
        by_cases hje : j.toNat = idx.toNat
        · have hjEq : j = idx := UInt64.toNat_inj.mp hje
          subst hjEq
          have hL : Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
            hLegEq s s' j hj8 hRoom.2 hTotStep.2.1
          rw [hL] at hAct hSide ⊢
          exact hIdx hAct hSide
        · exact hAllRest j (by omega) hj8 hAct hSide
      pbind' h act s1 h1; obtain ⟨ha, hs1⟩ := (Leg.get_active_ok_iff _ _ _ _).mp h1; subst s1
      split at h
      · rename_i hact
        pbind' h side s2 h2; obtain ⟨hsd, hs2⟩ := (Leg.get_side_ok_iff _ _ _ _).mp h2; subst s2
        split at h
        · rename_i hside
          pbind' h rSlot s3 h3; obtain ⟨hrs, hs3⟩ := (Leg.get_lastRefreshSlot_ok_iff _ _ _ _).mp h3; subst s3
          pbind' h _ s4 h4; obtain ⟨hcur, hs4⟩ := (require_ok_iff _ _ _ _ _).mp h4; subst s4
          have hlr : (Leg.read s (legPtrAt p idx)).lastRefreshSlot = cur := by
            rw [← hrs]; exact beq_iff_eq.mp hcur
          have hStepTail : ∀ (hrl : rl = true → (Leg.read s (legPtrAt p idx)).bankruptMark = 0 ∧
              (Leg.read s (legPtrAt p idx)).cachedMm ≤ (Leg.read s (legPtrAt p idx)).lockedMm),
              (if (fc != 0) = true then do
                  let __r ← verifyLegMktFresh p (legPtrAt p idx) fc cur rl
                  checkAllLegsFreshLoop p fc cur (idx + 1) rl
                else checkAllLegsFreshLoop p fc cur (idx + 1) rl) s = .ok () s' →
              StepOKB s s' ((8 - idx.toNat) * 24) ∧
              ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
                let L := Leg.read s' (legPtrAt p j)
                L.active ≠ 0 → L.side ≠ SIDE_FLAT →
                  L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm) := by
            intro hrl hh
            split at hh
            · pbind' hh _ s6 h6
              have hStepV := verifyLegMktFresh_stepB p (legPtrAt p idx) fc cur rl (hRoom.mono (by omega)) h6
              exact hfin s6 hStepV hh (fun _ _ => ⟨hlr, hrl⟩)
            · exact hfin s (StepOKB.refl _ _) hh (fun _ _ => ⟨hlr, hrl⟩)
          split at h
          · rename_i hrl
            pbind' h bk s5 h5; obtain ⟨hbk, hs5⟩ := (Leg.get_bankruptMark_ok_iff _ _ _ _).mp h5; subst s5
            pbind' h lk s6 h6; obtain ⟨hlk, hs6⟩ := (Leg.get_lockedMm_ok_iff _ _ _ _).mp h6; subst s6
            pbind' h cm s7 h7; obtain ⟨hcm, hs7⟩ := (Leg.get_cachedMm_ok_iff _ _ _ _).mp h7; subst s7
            pbind' h _ s8 h8'; obtain ⟨hreq, hs8⟩ := (require_ok_iff _ _ _ _ _).mp h8'; subst s8
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le] at hreq
            exact hStepTail (fun _ => ⟨by rw [← hbk]; exact hreq.1, by rw [← hcm, ← hlk]; exact hreq.2⟩) h
          · rename_i hrl
            exact hStepTail (fun hh => absurd hh hrl) h
        · rename_i hside
          exact hfin s (StepOKB.refl _ _) h (fun _ hh => absurd (by rw [← hsd]; simpa using hside) hh)
      · rename_i hact
        exact hfin s (StepOKB.refl _ _) h (fun hh => absurd (by rw [← ha]; simpa using hact) hh)
  exact key _ idx s rfl hSp h

theorem requirePortfolioIm_stepB {d m p : Ptr} (pf : PFrame d m p)
    (fc cur : UInt64) {s s' : SvmState} (hSp : StackRoom s 192)
    (h : requirePortfolioIm p fc cur s = .ok () s') :
    StepOKB s s' 192 ∧ PortImOk s' p cur := by
  have ⟨hFresh, hTot⟩ := TypedTradeAndLiqSpecs.requirePortfolioIm_header h
  have ⟨hStep, hAll⟩ := checkAllLegsFreshLoop_stepB pf fc cur 0 true (by simpa using hSp) hFresh
  have h192 : ((8 - (0 : UInt64).toNat) * 24) = 192 := by decide
  rw [h192] at hStep
  exact ⟨hStep, hTot, fun j hj hAct hSide =>
    let r := hAll j (Nat.zero_le _) hj hAct hSide
    ⟨r.1, r.2 rfl⟩⟩

/-! ### 3. Mutating Core Kernel Specs (`DexPres`, `MktPres`, `PflPres`, `MemBelowSpOr`) -/

private theorem mktGlobalInv_creditMarketFromLoser {M M' : Market} {capDeb : UInt64}
    (hEq : M' = { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                         insurance := M.insurance + minU capDeb M.insFronted,
                         cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                         realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) }) :
    MktGlobalInv M → MktGlobalInv M' := by
  intro ⟨ha1, ha2, hmf, hDisj, hMf0, hRes⟩
  subst hEq
  have hm := minU_toNat capDeb M.insFronted
  have hLeF : (minU capDeb M.insFronted).toNat ≤ M.insFronted.toNat := by omega
  have hLeC : (minU capDeb M.insFronted).toNat ≤ capDeb.toNat := by omega
  refine ⟨ha1, ha2, hmf, ?_, ?_, hRes⟩
  · rcases hDisj with hR | hF
    · by_cases hlt : capDeb.toNat ≤ M.insFronted.toNat
      · left; apply UInt64.toNat_inj.mp
        have hmEq : (minU capDeb M.insFronted).toNat = capDeb.toNat := by omega
        have hSub : (capDeb - minU capDeb M.insFronted).toNat = 0 := by
          rw [u64_sub_toNat hLeC, hmEq]; omega
        have hR0 : M.realizedPool.toNat = 0 := by rw [hR, UInt64.toNat_zero]
        have hAdd : (M.realizedPool + (capDeb - minU capDeb M.insFronted)).toNat = 0 := by
          rw [UInt64.toNat_add, hR0, hSub]
        exact hAdd
      · right; apply UInt64.toNat_inj.mp
        have hmEq : (minU capDeb M.insFronted).toNat = M.insFronted.toNat := by omega
        rw [u64_sub_toNat hLeF, hmEq, UInt64.toNat_zero]; omega
    · right; apply UInt64.toNat_inj.mp
      have hF0 : M.insFronted.toNat = 0 := by rw [hF, UInt64.toNat_zero]
      rw [u64_sub_toNat hLeF, UInt64.toNat_zero]; omega
  · intro hz
    have hF0 := hMf0 hz
    apply UInt64.toNat_inj.mp
    have hFn : M.insFronted.toNat = 0 := by rw [hF0, UInt64.toNat_zero]
    rw [u64_sub_toNat hLeF, UInt64.toNat_zero]; omega

private theorem creditMarketFromLoser_belowSp {d m : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (capDeb : UInt64) {s s' : SvmState} (h : creditMarketFromLoser d m capDeb s = .ok () s') :
    MemBelowSpOr s s' (DexMktWall d m) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hW : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan d Dex.size) →
      MemBelowSpOr a b (DexMktWall d m) :=
    fun hM => hM.weaken (Nat.le_refl _) (fun _ => Or.inl)
  have hWm : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan m Market.size) →
      MemBelowSpOr a b (DexMktWall d m) :=
    fun hM => hM.weaken (Nat.le_refl _) (fun _ => Or.inr)
  have hTail : ∀ {s0 s1 : SvmState} {toR : UInt64},
      (if toR > 0 then do let _ ← Market.add_realizedPool m toR; let _ ← Dex.add_totalResidual d toR; pure ()
       else pure () : SolanaM Unit) s0 = .ok () s1 →
      MemBelowSpOr s0 s1 (DexMktWall d m) ∧ s1.stackSp = s0.stackSp ∧ s1.slot = s0.slot := by
    intro s0 s1 toR ht
    split at ht
    · pbind' ht _ sc h1; have ⟨m1, sp1, sl1⟩ := addU64AtErr_belowSp vm (by decide) h1
      pbind' ht _ sd h2; have ⟨m2, sp2, sl2⟩ := addU64AtErr_belowSp vd (by decide) h2
      obtain ⟨_, hs2⟩ := (pure_ok_iff _ _ _ _).mp ht; subst hs2
      exact ⟨(hWm m1).trans (by rw [sp1]; exact Nat.le_refl _) (hW m2), sp2.trans sp1, sl2.trans sl1⟩
    · obtain ⟨_, hs0⟩ := (pure_ok_iff _ _ _ _).mp ht; subst hs0
      exact ⟨MemBelowBoundOr.refl _ _ _, rfl, rfl⟩
  unfold creditMarketFromLoser at h
  pbind' h insF s0 h0; obtain ⟨_, hs0⟩ := (Market.get_insFronted_ok_iff _ _ _ _).mp h0; subst s0
  by_cases hrp : (if capDeb < insF then capDeb else insF) > 0
  · simp only [hrp, ↓reduceIte] at h
    pbind' h _ s1 h1; have ⟨m1, sp1, sl1⟩ := subU64At_belowSp vm (by decide) h1
    pbind' h _ s2 h2; have ⟨m2, sp2, sl2⟩ := addU64AtErr_belowSp vm (by decide) h2
    pbind' h _ s3 h3; have ⟨m3, sp3, sl3⟩ := addU64AtErr_belowSp vd (by decide) h3
    pbind' h _ s4 h4; obtain ⟨_, hs4⟩ := (Market.get_cumRepaid_ok_iff _ _ _ _).mp h4; subst s4
    pbind' h _ s5 h5; have ⟨m5, sp5, sl5⟩ := storeU64_belowSp vm (by decide) h5
    obtain ⟨mT, spT, slT⟩ := hTail h
    refine ⟨(hWm m1).trans (by rw [sp1]; exact Nat.le_refl _) ((hWm m2).trans (by rw [sp2]; exact Nat.le_refl _)
      ((hW m3).trans (by rw [sp3]; exact Nat.le_refl _) ((hWm m5).trans (by rw [sp5]; exact Nat.le_refl _) mT))), ?_, ?_⟩
    · exact spT.trans (sp5.trans (sp3.trans (sp2.trans sp1)))
    · exact slT.trans (sl5.trans (sl3.trans (sl2.trans sl1)))
  · simp only [hrp, ↓reduceIte] at h
    exact hTail h

private theorem realizeWinnerPnl_belowSp {d m p : Ptr} (pf : PFrame d m p)
    (posPnl ret : UInt64) {s s' : SvmState} (hSp : StackRoom s 8)
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') :
    MemBelowSpOr s s' (TriWall d m p) ∧
    StackStep s s' 8 ∧ s'.slot = s.slot := by
  have hpHdr : SpanValid p PortfolioHeader.size := ⟨pf.vp.1, by have := pf.vp.2; consts; omega⟩
  have hWD : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan d Dex.size) →
      MemBelowSpOr a b (TriWall d m p) :=
    fun hM => hM.weaken (Nat.le_refl _) (fun _ => Or.inl)
  have hWM : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan m Market.size) →
      MemBelowSpOr a b (TriWall d m p) :=
    fun hM => hM.weaken (Nat.le_refl _) (fun _ h => Or.inr (Or.inl h))
  have hWP : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan p PortfolioHeader.size) →
      MemBelowSpOr a b (TriWall d m p) :=
    fun hM => hM.weaken (Nat.le_refl _) (fun _ hx => Or.inr (Or.inr (by unfold inSpan at hx ⊢; consts; omega)))
  have hFront : ∀ {s0 s1 : SvmState} {pos rP totP av ret' : UInt64},
      realizeFrontedPnl d m p pos rP totP av s0 = .ok ret' s1 →
      MemBelowSpOr s0 s1 (TriWall d m p) ∧
      s1.stackSp = s0.stackSp ∧ s1.slot = s0.slot := by
    intro s0 s1 pos rP totP av ret' hf
    unfold realizeFrontedPnl at hf
    pbind hf hCk
    obtain ⟨_, _, _, rfl⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hCk
    split at hf
    · have hOptR : ∀ {sa sb : SvmState} {fR : UInt64} {k : SolanaM UInt64},
          (if fR > 0 then do let _ ← Market.sub_realizedPool m fR; let _ ← Dex.sub_totalResidual d fR; k else k) sa = .ok ret' sb →
          ∃ sc, MemBelowSpOr sa sc (TriWall d m p) ∧
            sc.stackSp = sa.stackSp ∧ sc.slot = sa.slot ∧ k sc = .ok ret' sb := by
        intro sa sb fR k hk
        split at hk
        · pbind' hk _ sc h1
          have ⟨m1, sp1, sl1⟩ := subU64At_belowSp pf.vm (by decide) h1
          pbind' hk _ sd h2
          have ⟨m2, sp2, sl2⟩ := subU64At_belowSp pf.vd (by decide) h2
          exact ⟨_, (hWM m1).trans (by rw [sp1]; exact Nat.le_refl _) (hWD m2), sp2.trans sp1, sl2.trans sl1, hk⟩
        · exact ⟨sa, MemBelowBoundOr.refl _ _ _, rfl, rfl, hk⟩
      obtain ⟨sA, mA, spA, slA, hf⟩ := hOptR hf
      have hOptI : ∀ {sa sb : SvmState} {fI : UInt64} {k : SolanaM UInt64},
          (if fI > 0 then do
            let _ ← Market.sub_insurance m fI
            let _ ← Dex.sub_totalInsurance d fI
            let _ ← Market.add_insFronted m fI
            Market.set_cumFronted m ((← Market.get_cumFronted m) + fI)
            k else k) sa = .ok ret' sb →
          ∃ sc, MemBelowSpOr sa sc (TriWall d m p) ∧
            sc.stackSp = sa.stackSp ∧ sc.slot = sa.slot ∧ k sc = .ok ret' sb := by
        intro sa sb fI k hk
        split at hk
        · pbind' hk _ sc1 h1; have ⟨m1, sp1, sl1⟩ := subU64At_belowSp pf.vm (by decide) h1
          pbind' hk _ sc2 h2; have ⟨m2, sp2, sl2⟩ := subU64At_belowSp pf.vd (by decide) h2
          pbind' hk _ sc3 h3; have ⟨m3, sp3, sl3⟩ := addU64AtErr_belowSp pf.vm (by decide) h3
          pbind' hk _ sc4 h4; obtain ⟨_, hsc4⟩ := (Market.get_cumFronted_ok_iff _ _ _ _).mp h4; subst sc4
          pbind' hk _ sc5 h5; have ⟨m5, sp5, sl5⟩ := storeU64_belowSp pf.vm (by decide) h5
          exact ⟨_, (hWM m1).trans (by rw [sp1]; exact Nat.le_refl _) ((hWD m2).trans (by rw [sp2]; exact Nat.le_refl _)
            ((hWM m3).trans (by rw [sp3]; exact Nat.le_refl _) (hWM m5))),
            sp5.trans (sp3.trans (sp2.trans sp1)), sl5.trans (sl3.trans (sl2.trans sl1)), hk⟩
        · exact ⟨sa, MemBelowBoundOr.refl _ _ _, rfl, rfl, hk⟩
      obtain ⟨sB, mB, spB, slB, hf⟩ := hOptI hf
      pbind' hf _ sC hC; have ⟨mC, spC, slC⟩ := addU64AtErr_belowSp hpHdr (by decide) hC
      pbind' hf _ sD hD; have ⟨mD, spD, slD⟩ := addU64AtErr_belowSp pf.vd (by decide) hD
      pbind' hf _ sE hE; have ⟨mE, spE, slE⟩ := subU64At_belowSp pf.vm (by decide) hE
      obtain ⟨_, hsE⟩ := (pure_ok_iff _ _ _ _).mp hf; subst hsE
      refine ⟨mA.trans (by rw [spA]; exact Nat.le_refl _) (mB.trans (by rw [spB]; exact Nat.le_refl _) ((hWP mC).trans (by rw [spC]; exact Nat.le_refl _)
        ((hWD mD).trans (by rw [spD]; exact Nat.le_refl _) (hWM mE)))), ?_, ?_⟩
      · exact spE.trans (spD.trans (spC.trans (spB.trans spA)))
      · exact slE.trans (slD.trans (slC.trans (slB.trans slA)))
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hf
      exact ⟨MemBelowBoundOr.refl _ _ _, rfl, rfl⟩
  unfold realizeWinnerPnl at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨MemBelowBoundOr.refl _ _ _, StackStep.refl _ _, rfl⟩
  · pbind' h rPool s01 h1; obtain ⟨hrp, hs01⟩ := (Market.get_realizedPool_ok_iff _ _ _ _).mp h1; subst s01; subst rPool
    pbind' h tPnl s02 h2; obtain ⟨htp, hs02⟩ := (Market.get_totalPosPnl_ok_iff _ _ _ _).mp h2; subst s02; subst tPnl
    pbind' h _ s03 h3; obtain ⟨_, hs03⟩ := (Market.get_status_ok_iff _ _ _ _).mp h3; subst s03
    split at h
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨MemBelowBoundOr.refl _ _ _, StackStep.refl _ _, rfl⟩
    · split at h
      · pbind' h _ s1 hA; have ⟨m1, sp1, sl1⟩ := subU64At_belowSp pf.vm (by decide) hA
        pbind' h _ s2 hB; have ⟨m2, sp2, sl2⟩ := subU64At_belowSp pf.vd (by decide) hB
        pbind' h _ s3 hC; have ⟨m3, sp3, sl3⟩ := addU64AtErr_belowSp hpHdr (by decide) hC
        pbind' h _ s4 hD; have ⟨m4, sp4, sl4⟩ := addU64AtErr_belowSp pf.vd (by decide) hD
        pbind' h _ s5 hE; have ⟨m5, sp5, sl5⟩ := subU64At_belowSp pf.vm (by decide) hE
        obtain ⟨_, hs5⟩ := (pure_ok_iff _ _ _ _).mp h; subst hs5
        have hSpEq : s'.stackSp = s.stackSp := sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1)))
        exact ⟨(hWM m1).trans (by rw [sp1]; exact Nat.le_refl _) ((hWD m2).trans (by rw [sp2]; exact Nat.le_refl _) ((hWP m3).trans (by rw [sp3]; exact Nat.le_refl _)
          ((hWD m4).trans (by rw [sp4]; exact Nat.le_refl _) (hWM m5)))),
          ⟨by rw [hSpEq]; exact Nat.sub_le _ _, by rw [hSpEq]; exact Nat.le_refl _⟩,
          sl5.trans (sl4.trans (sl3.trans (sl2.trans sl1)))⟩
      · pbind' h _ s04 h4; obtain ⟨_, hs04⟩ := (Market.get_maxFrontBps_ok_iff _ _ _ _).mp h4; subst s04
        split at h
        · pbind' h _ s05 h5; obtain ⟨_, hs05⟩ := (Market.get_insurance_ok_iff _ _ _ _).mp h5; subst s05
          pbind' h _ s06 h6; obtain ⟨_, hs06⟩ := (Market.get_insFronted_ok_iff _ _ _ _).mp h6; subst s06
          pbind' h _ s07 h7; obtain ⟨_, _, _, hs07⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h7; subst s07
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
          have ⟨mF, spF, slF⟩ := hFront hF
          exact ⟨hAvStep.weaken.trans hAvStep.1.2 mF, ⟨by rw [spF]; exact hAvStep.1.1, by rw [spF]; exact hAvStep.1.2⟩, slF.trans hAvStep.2.2⟩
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
  · pbind' h _ s01 h1; obtain ⟨_, hs01⟩ := (Market.get_realizedPool_ok_iff _ _ _ _).mp h1; subst s01
    pbind' h _ s02 h2; obtain ⟨_, hs02⟩ := (Market.get_totalPosPnl_ok_iff _ _ _ _).mp h2; subst s02
    pbind' h _ s03 h3; obtain ⟨_, hs03⟩ := (Market.get_status_ok_iff _ _ _ _).mp h3; subst s03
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
  have hWP : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan p PortfolioHeader.size) →
      MemBelowSpOr a b (inSpan p PflOff.size) :=
    fun hM => hM.weaken (Nat.le_refl _) (fun _ hx => by unfold inSpan at hx ⊢; consts; omega)
  have hWL : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan (legPtrAt p slotIdx) Leg.size) →
      MemBelowSpOr a b (inSpan p PflOff.size) :=
    fun hM => hM.weaken (Nat.le_refl _) (fun _ hx => legPtrAt_inSpan_pfl pf hi hx)
  unfold syncLegMargins at h
  pbind' h _ s01 h1; obtain ⟨_, hs01⟩ := (Leg.get_cachedMm_ok_iff _ _ _ _).mp h1; subst s01
  pbind' h _ s02 h2; obtain ⟨_, hs02⟩ := (Leg.get_cachedIm_ok_iff _ _ _ _).mp h2; subst s02
  pbind' h _ s03 h3; obtain ⟨_, hs03⟩ := (Leg.get_side_ok_iff _ _ _ _).mp h3; subst s03
  pbind' h _ s04 h4; obtain ⟨_, hs04⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h4; subst s04
  pbind' h _ s04a h4a; obtain ⟨_, hs04a⟩ := (loadU64_ok_iff _ _ _ _ _).mp h4a; subst s04a
  pbind' h _ s04b h4b; obtain ⟨_, hs04b⟩ := (loadU64_ok_iff _ _ _ _ _).mp h4b; subst s04b
  pbind' h eff s1 hEff
  have hs1 := activeEffQty_stepB (hSp.mono (by omega)) hEff
  pbind' h _ s05 h5; obtain ⟨_, hs05⟩ := (Market.get_markPrice_ok_iff _ _ _ _).mp h5; subst s05
  pbind' h _ s06 h6; obtain ⟨_, hs06⟩ := (Market.get_minMm_ok_iff _ _ _ _).mp h6; subst s06
  pbind' h _ s07 h7; obtain ⟨_, hs07⟩ := (Market.get_mmBps_ok_iff _ _ _ _).mp h7; subst s07
  pbind' h newMm0 s2 hMm
  have hs2 := computeMarginWithAdlFloor_stepB ((hs1.1.room_after (need := 32) hSp).mono (by omega)) hMm
  pbind' h _ s08 h8; obtain ⟨_, hs08⟩ := (Market.get_imBps_ok_iff _ _ _ _).mp h8; subst s08
  pbind' h newIm0 s3 hIm
  have hs3 := computeMarginWithAdlFloor_stepB ((hs1.1.trans hs2.1).room_after (need := 16) hSp) hIm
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
  pbind' h _ s014 h14; obtain ⟨_, hs014⟩ := (Leg.get_lockedMm_ok_iff _ _ _ _).mp h14; subst s014
  have hPreMem : MemBelowSpOr s sG (inSpan p PflOff.size) :=
    hStepTot.weaken.trans hStepTot.1.2 ((hWP mA).trans (by rw [spA]; exact Nat.le_refl _)
      ((hWP mB).trans (by rw [spB]; exact Nat.le_refl _)
      ((hWL mC).trans (by rw [spC]; exact Nat.le_refl _)
      ((hWL mD).trans (by rw [spD]; exact Nat.le_refl _)
      ((hWL mE).trans (by rw [spE]; exact Nat.le_refl _)
      ((hWL mF).trans (by rw [spF]; exact Nat.le_refl _) (hWL mG)))))))
  have hPreSp : sG.stackSp = s3.stackSp := spG.trans (spF.trans (spE.trans (spD.trans (spC.trans (spB.trans spA)))))
  have hPreSl : sG.slot = s.slot := slG.trans (slF.trans (slE.trans (slD.trans (slC.trans (slB.trans (slA.trans hStepTot.2.2))))))
  have hFin : ∀ {sX : SvmState}, MemBelowSpOr s sX (inSpan p PflOff.size) → sX.stackSp = s3.stackSp → sX.slot = s.slot →
      MemBelowSpOr s sX (inSpan p PflOff.size) ∧ StackStep s sX 40 ∧ sX.slot = s.slot := by
    intro sX hM hSpEq hSlEq
    exact ⟨hM, ⟨by rw [hSpEq]; exact hStepTot.1.1, by rw [hSpEq]; exact hStepTot.1.2⟩, hSlEq⟩
  have hTail : ∀ (newMm : UInt64) (legLock : UInt64),
      (if legLock > newMm then do
          Leg.set_lockedMm (legPtrAt p slotIdx) newMm
          let _ ← PortfolioHeader.sub_totalLockedMm p (legLock - newMm)
          let _ ← PortfolioHeader.add_capital p (legLock - newMm)
          pure ()
        else if newMm > legLock then do
          let freeCap ← PortfolioHeader.get_capital p
          let addLock := if newMm - legLock < freeCap then newMm - legLock else freeCap
          if addLock > 0 then do
            PortfolioHeader.set_capital p (freeCap - addLock)
            let _ ← PortfolioHeader.add_totalLockedMm p addLock
            Leg.set_lockedMm (legPtrAt p slotIdx) (legLock + addLock)
          else pure ()
        else pure ()) sG = .ok () s' →
      MemBelowSpOr s s' (inSpan p PflOff.size) ∧ StackStep s s' 40 ∧ s'.slot = s.slot := by
    intro newMm legLock ht
    split at ht
    · pbind' ht _ sH hH; have ⟨mH, spH, slH⟩ := storeU64_belowSp fl (by decide) hH
      pbind' ht _ sI hI; have ⟨mI, spI, slI⟩ := subU64At_belowSp hpHdr (by decide) hI
      pbind' ht _ sJ hJ; have ⟨mJ, spJ, slJ⟩ := addU64AtErr_belowSp hpHdr (by decide) hJ
      obtain ⟨_, hsJ⟩ := (pure_ok_iff _ _ _ _).mp ht; subst hsJ
      exact hFin (hPreMem.trans (by rw [hPreSp]; exact hStepTot.1.2)
        ((hWL mH).trans (by rw [spH]; exact Nat.le_refl _) ((hWP mI).trans (by rw [spI]; exact Nat.le_refl _) (hWP mJ))))
        (spJ.trans (spI.trans (spH.trans hPreSp))) (slJ.trans (slI.trans (slH.trans hPreSl)))
    · split at ht
      · pbind' ht freeCap s015 h15; obtain ⟨_, hs015⟩ := (PortfolioHeader.get_capital_ok_iff _ _ _ _).mp h15; subst s015
        have hAdd : ∀ (fc a : UInt64),
            (if a > 0 then do
                PortfolioHeader.set_capital p (fc - a)
                let _ ← PortfolioHeader.add_totalLockedMm p a
                Leg.set_lockedMm (legPtrAt p slotIdx) (legLock + a)
              else pure ()) sG = .ok () s' →
            MemBelowSpOr s s' (inSpan p PflOff.size) ∧ StackStep s s' 40 ∧ s'.slot = s.slot := by
          intro fc a ha
          split at ha
          · pbind' ha _ sH hH; have ⟨mH, spH, slH⟩ := storeU64_belowSp hpHdr (by decide) hH
            pbind' ha _ sI hI; have ⟨mI, spI, slI⟩ := addU64AtErr_belowSp hpHdr (by decide) hI
            have ⟨mJ, spJ, slJ⟩ := storeU64_belowSp fl (by decide) ha
            exact hFin (hPreMem.trans (by rw [hPreSp]; exact hStepTot.1.2)
              ((hWP mH).trans (by rw [spH]; exact Nat.le_refl _) ((hWP mI).trans (by rw [spI]; exact Nat.le_refl _) (hWL mJ))))
              (spJ.trans (spI.trans (spH.trans hPreSp))) (slJ.trans (slI.trans (slH.trans hPreSl)))
          · obtain ⟨_, hsG'⟩ := (pure_ok_iff _ _ _ _).mp ha; subst hsG'
            exact hFin hPreMem hPreSp hPreSl
        exact hAdd freeCap _ ht
      · obtain ⟨_, hsG'⟩ := (pure_ok_iff _ _ _ _).mp ht; subst hsG'
        exact hFin hPreMem hPreSp hPreSl
  exact hTail _ _ h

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
    have hWL : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan (legPtrAt p empty) Leg.size) →
        MemBelowSpOr a b (inSpan p PflOff.size) :=
      fun hM => hM.weaken (Nat.le_refl _) (fun _ hx => legPtrAt_inSpan_pfl pf hlt hx)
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
    have hMem : MemBelowSpOr s s11 (inSpan p PflOff.size) :=
      (hWL m1).trans (by rw [sp1]; exact Nat.le_refl _) ((hWL m2).trans (by rw [sp2]; exact Nat.le_refl _)
        ((hWL m3).trans (by rw [sp3]; exact Nat.le_refl _) ((hWL m4).trans (by rw [sp4]; exact Nat.le_refl _)
        ((hWL m5).trans (by rw [sp5]; exact Nat.le_refl _) ((hWL m6).trans (by rw [sp6]; exact Nat.le_refl _)
        ((hWL m7).trans (by rw [sp7]; exact Nat.le_refl _) ((hWL m8).trans (by rw [sp8]; exact Nat.le_refl _)
        ((hWL m9).trans (by rw [sp9]; exact Nat.le_refl _) ((hWL m10).trans (by rw [sp10]; exact Nat.le_refl _) (hWL m11))))))))))
    have hSpEq : s11.stackSp = s.stackSp :=
      sp11.trans (sp10.trans (sp9.trans (sp8.trans (sp7.trans (sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1)))))))))
    have hSlEq : s11.slot = s.slot :=
      sl11.trans (sl10.trans (sl9.trans (sl8.trans (sl7.trans (sl6.trans (sl5.trans (sl4.trans (sl3.trans (sl2.trans sl1)))))))))
    have hWAll : StructMemWrites (legPtrAt p empty) [⟨0, Leg.size⟩] s s11 := by
      have hWk : ∀ (fs : List FieldSpan) {sa sb : SvmState},
          (∀ f ∈ fs, f.off.toNat + f.size.toNat ≤ Leg.size.toNat) →
          StructMemWrites (legPtrAt p empty) fs sa sb → StructMemWrites (legPtrAt p empty) [⟨0, Leg.size⟩] sa sb := by
        intro fs sa sb hf hW
        refine StructMemWrites.of_memStackOr_subset hW (fun x hx => ?_)
        refine ⟨⟨0, Leg.size⟩, List.mem_singleton.mpr rfl, ?_⟩
        unfold inFieldSpan; rw [u64_add_0]; exact inFieldSpans_inSpan fl hf hx
      exact (hWk _ (by decide) w1).trans ((hWk _ (by decide) w2).trans ((hWk _ (by decide) w3).trans
        ((hWk _ (by decide) w4).trans ((hWk _ (by decide) w5).trans ((hWk _ (by decide) w6).trans
        ((hWk _ (by decide) w7).trans ((hWk _ (by decide) w8).trans ((hWk _ (by decide) w9).trans
        ((hWk _ (by decide) w10).trans (hWk _ (by decide) w11))))))))))
    obtain ⟨hOth, hHdr, _, _⟩ := legSlotFrame pf hlt hWAll
    have hAct4 : (Leg.read s4 (legPtrAt p empty)).active = 1 := by
      have hNW1 := (fl.field_noWrap (by decide : Leg.marketOff.toNat + 32 ≤ Leg.size.toNat)).1
      have hmo : 1 ≤ Leg.marketOff.toNat := by decide
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hUn : AccMemUnchanged s3 s4 (legPtrAt p empty) 1 :=
        w4.accMemUnchanged ⟨fl.1, by have := fl.2; consts; omega⟩
          (fun x hx ⟨g, hg, hgx⟩ => by
            cases List.mem_singleton.mp hg
            unfold inSpan at hx; unfold inFieldSpan at hgx; unfold inSpan at hgx; dsimp only at hgx; rw [hNW1] at hgx; consts; omega)
      have hA4 : (Leg.read s4 (legPtrAt p empty)).active = (Leg.read s3 (legPtrAt p empty)).active := by
        unfold Leg.read SvmState.readU8; dsimp only
        exact (hUn (legPtrAt p empty + Leg.activeOff) (by
          rw [show Leg.activeOff = 0 from rfl, u64_add_0]; unfold inSpan; have := fl.2; consts; omega)).symm
      rw [hA4, r3, r2, r1]
    have hActEnd : (Leg.read s11 (legPtrAt p empty)).active = 1 := by
      rw [r11, r10, r9, r8, r7, r6, r5]; exact hAct4
    have hLkEnd : (Leg.read s11 (legPtrAt p empty)).lockedMm = 0 := by rw [r11]
    have hUpd := activeLockedSum_upd hlt hOth
    rw [hWasZero, hActEnd, hLkEnd] at hUpd
    simp only [↓reduceIte, Nat.add_zero, show (1 : UInt8) ≠ 0 by decide, UInt64.toNat_zero] at hUpd
    refine ⟨hlt, by rw [hActEnd]; decide, hHdr, hOth, ?_, hMem, hSpEq, hSlEq⟩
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
    pbind h h1; obtain ⟨_, rfl⟩ := (Leg.get_active_ok_iff _ _ _ _).mp h1
    split at h
    · pbind h h2; obtain ⟨_, rfl⟩ := (Leg.get_side_ok_iff _ _ _ _).mp h2
      pbind h h3; obtain ⟨_, rfl⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h3
      pbind h h4; obtain ⟨_, rfl⟩ := (Leg.get_posPnl_ok_iff _ _ _ _).mp h4
      pbind h h5; obtain ⟨_, rfl⟩ := (Leg.get_lockedMm_ok_iff _ _ _ _).mp h5
      split at h
      · rw [zeroWordsLoop_eq _ _ _ _ rfl] at h
        have fl := (pf.leg hi).vl
        have hW : ∀ (n : Nat) (o w : UInt64) (sa sb : SvmState), w.toNat = n →
            o.toNat + w.toNat * 8 ≤ Leg.size.toNat →
            CPI.zeroWords (legPtrAt p slotIdx) o w sa = .ok () sb →
            MemBelowSpOr sa sb (inSpan p PflOff.size) ∧ sb.stackSp = sa.stackSp ∧ sb.slot = sa.slot := by
          intro n
          induction n with
          | zero =>
            intro o w sa sb hn _ hz
            rw [CPI.zeroWords] at hz
            have hw0 : (w == 0) = true := by
              have : w = 0 := UInt64.toNat_inj.mp (by rw [hn]; rfl)
              subst this; rfl
            simp only [hw0, ↓reduceDIte] at hz
            obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hz
            exact ⟨MemBelowBoundOr.refl _ _ _, rfl, rfl⟩
          | succ k ih =>
            intro o w sa sb hn hfit hz
            rw [CPI.zeroWords] at hz
            have hne : (w == 0) = false := beq_false_of_ne (fun e => by subst e; cases hn)
            simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hz
            pbind' hz _ sc hs1
            have ⟨m1, sp1, sl1⟩ := storeU64_belowSp fl (by omega) hs1
            have hm1 : MemBelowSpOr sa sc (inSpan p PflOff.size) :=
              m1.weaken (Nat.le_refl _) (fun _ hx => legPtrAt_inSpan_pfl pf hi hx)
            have h1 : (1 : UInt64).toNat = 1 := rfl
            have hSubW : (w - 1).toNat = k := by rw [u64_sub_toNat (by omega), h1]; omega
            have hAddO : (o + 8).toNat = o.toNat + 8 := by
              have hLt : o.toNat + 8 ≤ Leg.size.toNat := by omega
              have hLs : Leg.size.toNat < 256 := by decide
              have h8 : (8 : UInt64).toNat = 8 := rfl
              rw [u64_add_toNat (by omega)]; rfl
            have ⟨m2, sp2, sl2⟩ := ih (o + 8) (w - 1) sc sb hSubW (by rw [hAddO, hSubW]; omega) hz
            exact ⟨hm1.trans (by rw [sp1]; exact Nat.le_refl _) m2, sp2.trans sp1, sl2.trans sl1⟩
        exact hW (Leg.size >>> 3).toNat 0 (Leg.size >>> 3) _ s' rfl (by decide) h
      · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact ⟨MemBelowBoundOr.refl _ _ _, rfl, rfl⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; exact ⟨MemBelowBoundOr.refl _ _ _, rfl, rfl⟩
  refine ⟨hD, hM, hHdr, hOth, ⟨by rw [hHdr], by rw [hHdr], fun hex => ?_⟩, hSpSlMem⟩
  unfold PflExact at hex ⊢; rw [hHdr, hSum]; exact hex

theorem settleFirewallLoss_ifRun {α : Type} {c : Prop} [Decidable c] {t e : SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then t else e) s = .ok r s') :
    (c ∧ t s = .ok r s') ∨ (¬ c ∧ e s = .ok r s') := by
  split at h
  · exact Or.inl ⟨‹_›, h⟩
  · exact Or.inr ⟨‹_›, h⟩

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
  pbind' hSfl _ s1 h1
  obtain ⟨M1, c1, hM1, _⟩ := burnStep_spec f pb c0 h1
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
  have hMem : MemBelowSpOr s s' (TriWall d m p) ∧
      s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
    have hWD : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan d Dex.size) →
        MemBelowSpOr a b (TriWall d m p) := fun hm => hm.weaken (Nat.le_refl _) (fun _ => Or.inl)
    have hWM : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan m Market.size) →
        MemBelowSpOr a b (TriWall d m p) := fun hm => hm.weaken (Nat.le_refl _) (fun _ h => Or.inr (Or.inl h))
    have hpHdr : SpanValid p PortfolioHeader.size := ⟨pf.vp.1, by have := pf.vp.2; consts; omega⟩
    have fl := f.vl
    have hWP : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan p PortfolioHeader.size) →
        MemBelowSpOr a b (TriWall d m p) :=
      fun hm => hm.weaken (Nat.le_refl _) (fun _ hx => Or.inr (Or.inr (by unfold inSpan at hx ⊢; consts; omega)))
    have hWL : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan (legPtrAt p slotIdx) Leg.size) →
        MemBelowSpOr a b (TriWall d m p) :=
      fun hm => hm.weaken (Nat.le_refl _) (fun _ hx => Or.inr (Or.inr (legPtrAt_inSpan_pfl pf hi hx)))
    unfold settleFirewallLoss at h
    have hStepCap : ∀ {sE : SvmState} {capDeb : UInt64},
        MemBelowSpOr s sE (TriWall d m p) → sE.stackSp = s.stackSp → sE.slot = s.slot →
        (if capDeb > 0 then do
            let _ ← Dex.sub_totalCapital d capDeb
            let __r ← creditMarketFromLoser d m capDeb
            pure (posPnl - pb, (0 : UInt64))
          else pure (posPnl - pb, (0 : UInt64))) sE = .ok ret s' →
        MemBelowSpOr s s' (TriWall d m p) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
      intro sE capDeb mE spE slE hk
      split at hk
      · pbind' hk _ sM1 hM1
        have ⟨m1, sp1, sl1⟩ := subU64At_belowSp pf.vd (by decide) hM1
        pbind' hk _ sM2 hM2
        have ⟨m2, sp2, sl2⟩ := creditMarketFromLoser_belowSp pf.vd pf.vm capDeb hM2
        obtain ⟨_, hs'⟩ := (pure_ok_iff _ _ _ _).mp hk; subst s'
        exact ⟨mE.trans (by rw [spE]; exact Nat.le_refl _) ((hWD m1).trans (by rw [sp1]; exact Nat.le_refl _)
          (m2.weaken (Nat.le_refl _) (fun _ x => x.elim Or.inl (fun y => Or.inr (Or.inl y))))),
          sp2.trans (sp1.trans spE), sl2.trans (sl1.trans slE)⟩
      · obtain ⟨_, hs'⟩ := (pure_ok_iff _ _ _ _).mp hk; subst s'; exact ⟨mE, spE, slE⟩
    have hStepWO : ∀ {sC : SvmState} {rem3 : UInt64} {capDeb : UInt64},
        MemBelowSpOr s sC (TriWall d m p) → sC.stackSp = s.stackSp → sC.slot = s.slot →
        (do let sf' ← writeOffShortfall d m rem3 false
            if capDeb > 0 then do
              let _ ← Dex.sub_totalCapital d capDeb
              let __r ← creditMarketFromLoser d m capDeb
              pure (posPnl - pb, sf')
            else pure (posPnl - pb, sf')) sC = .ok ret s' →
        MemBelowSpOr s s' (TriWall d m p) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
      intro sC rem3 capDeb mC spC slC hk
      pbind' hk sf' sD hD
      have ⟨hsf0', hsD⟩ : sf' = 0 ∧ sD = sC := by
        unfold writeOffShortfall at hD
        split at hD
        · obtain ⟨hsf, hsd⟩ := (pure_ok_iff _ _ _ _).mp hD; exact ⟨hsf, hsd⟩
        · simp only [Bool.not_false, ↓reduceIte] at hD; pbind' hD _ sF hf
          exact absurd hf (by rw [fail_ok_iff]; exact id)
      subst hsD; subst hsf0'
      exact hStepCap mC spC slC hk
    have hStepLock : ∀ {sB : SvmState} {rem2 freeDeb : UInt64},
        MemBelowSpOr s sB (TriWall d m p) → sB.stackSp = s.stackSp → sB.slot = s.slot →
        (do let legLock ← Leg.get_lockedMm (legPtrAt p slotIdx)
            have lockDeb := if rem2 < legLock then rem2 else legLock
            have __do_jp := fun (__r : Unit) => do
              let sf' ← writeOffShortfall d m (rem2 - lockDeb) false
              have capDeb := freeDeb + lockDeb
              if capDeb > 0 then do
                let _ ← Dex.sub_totalCapital d capDeb
                let __r ← creditMarketFromLoser d m capDeb
                pure (posPnl - pb, sf')
              else pure (posPnl - pb, sf')
            if lockDeb > 0 then do
              Leg.set_lockedMm (legPtrAt p slotIdx) (legLock - lockDeb)
              let _ ← PortfolioHeader.sub_totalLockedMm p lockDeb
              __do_jp ()
            else __do_jp ()) sB = .ok ret s' →
        MemBelowSpOr s s' (TriWall d m p) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
      intro sB rem2 freeDeb mB spB slB hk
      pbind' hk ll0 sC0 hC0; obtain ⟨_, hsC0⟩ := (Leg.get_lockedMm_ok_iff _ _ _ _).mp hC0; subst sC0
      rcases settleFirewallLoss_ifRun hk with ⟨_, hk⟩ | ⟨_, hk⟩
      · pbind' hk _ sM1 h1; have ⟨m1, sp1, sl1⟩ := storeU64_belowSp fl (by decide) h1
        pbind' hk _ sM2 h2; have ⟨m2, sp2, sl2⟩ := subU64At_belowSp hpHdr (by decide) h2
        dsimp only at hk
        exact hStepWO (mB.trans (by rw [spB]; exact Nat.le_refl _)
          ((hWL m1).trans (by rw [sp1]; exact Nat.le_refl _) (hWP m2)))
          (sp2.trans (sp1.trans spB)) (sl2.trans (sl1.trans slB)) hk
      · dsimp only at hk
        exact hStepWO mB spB slB hk
    have hStepFree : ∀ {sA : SvmState},
        MemBelowSpOr s sA (TriWall d m p) → sA.stackSp = s.stackSp → sA.slot = s.slot →
        (do let freeCap ← PortfolioHeader.get_capital p
            have freeDeb := if (loss - pb) < freeCap then loss - pb else freeCap
            have __do_jp := fun (__r : Unit) => do
              let legLock ← Leg.get_lockedMm (legPtrAt p slotIdx)
              have rem2 := (loss - pb) - freeDeb
              have lockDeb := if rem2 < legLock then rem2 else legLock
              have __do_jp := fun (__r : Unit) => do
                let sf' ← writeOffShortfall d m (rem2 - lockDeb) false
                have capDeb := freeDeb + lockDeb
                if capDeb > 0 then do
                  let _ ← Dex.sub_totalCapital d capDeb
                  let __r ← creditMarketFromLoser d m capDeb
                  pure (posPnl - pb, sf')
                else pure (posPnl - pb, sf')
              if lockDeb > 0 then do
                Leg.set_lockedMm (legPtrAt p slotIdx) (legLock - lockDeb)
                let _ ← PortfolioHeader.sub_totalLockedMm p lockDeb
                __do_jp ()
              else __do_jp ()
            if freeDeb > 0 then do
              let __r ← PortfolioHeader.set_capital p (freeCap - freeDeb)
              __do_jp __r
            else __do_jp ()) sA = .ok ret s' →
        MemBelowSpOr s s' (TriWall d m p) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
      intro sA mA spA slA hk
      pbind' hk fc0 sB0 hB0; obtain ⟨_, hsB0⟩ := (PortfolioHeader.get_capital_ok_iff _ _ _ _).mp hB0; subst sB0
      rcases settleFirewallLoss_ifRun hk with ⟨_, hk⟩ | ⟨_, hk⟩
      · pbind' hk _ sB hB; have ⟨m1, sp1, sl1⟩ := storeU64_belowSp hpHdr (by decide) hB
        dsimp only at hk
        exact hStepLock (mA.trans (by rw [spA]; exact Nat.le_refl _) (hWP m1))
          (sp1.trans spA) (sl1.trans slA) hk
      · dsimp only at hk
        exact hStepLock mA spA slA hk
    rcases settleFirewallLoss_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · pbind' h _ sA hA; have ⟨mA, spA, slA⟩ := subU64At_belowSp pf.vm (by decide) hA
      dsimp only at h
      exact hStepFree (hWM mA) spA slA h
    · dsimp only at h
      exact hStepFree (MemBelowBoundOr.refl _ _ _) rfl rfl h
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
  have f := pf.leg hi
  have fl := f.vl
  have hWM : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan m Market.size) →
      MemBelowSpOr a b (TriWall d m p) :=
    fun hm => hm.weaken (Nat.le_refl _) (fun _ h => Or.inr (Or.inl h))
  have hWP : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan p PflOff.size) →
      MemBelowSpOr a b (TriWall d m p) :=
    fun hm => hm.weaken (Nat.le_refl _) (fun _ h => Or.inr (Or.inr h))
  have hWL : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan (legPtrAt p slotIdx) Leg.size) →
      MemBelowSpOr a b (TriWall d m p) :=
    fun hm => hm.weaken (Nat.le_refl _) (fun _ hx => Or.inr (Or.inr (legPtrAt_inSpan_pfl pf hi hx)))
  have hTail : ∀ {s1 : SvmState} {pp : UInt64},
      (Leg.read s1 (legPtrAt p slotIdx)).active ≠ 0 → StackRoom s1 48 →
      (do let x ← realizeWinnerPnl d m p pp; Leg.set_posPnl (legPtrAt p slotIdx) x
          syncLegMargins m p slotIdx curSlot; pure (0 : UInt64)) s1 = .ok rr s' →
      DexPres (Dex.read s1 d) (Dex.read s' d) ∧
      MktPres (Market.read s1 m) (Market.read s' m) ∧
      PflPres s1 s' p ∧
      (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s1 (legPtrAt p slotIdx)).active ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s1 (legPtrAt p j)) ∧
      MemBelowSpOr s1 s' (TriWall d m p) ∧
      StackStep s1 s' 48 ∧ s'.slot = s1.slot := by
    intro s1 pp hAct1 hSp1 ht
    pbind' ht x s2 hRW
    have ⟨mRW, stRW, slRW⟩ := realizeWinnerPnl_belowSp pf pp x (hSp1.mono (by omega)) hRW
    have hWO := realizeWinnerPnl_spec f pp x s1 s2 rfl rfl rfl rfl (hSp1.mono (by omega)) hRW
    obtain ⟨D2, M2, H2, cRW, hDexP12, hMktP12, hPflP12, hAct2, hOth12⟩ :
        ∃ D2 M2 H2, Ctx s1 s2 d m p (legPtrAt p slotIdx) D2 M2 H2 (Leg.read s1 (legPtrAt p slotIdx)) ∧
          DexPres (Dex.read s1 d) D2 ∧ MktPres (Market.read s1 m) M2 ∧
          PflPres s1 s2 p ∧ (Leg.read s2 (legPtrAt p slotIdx)).active = (Leg.read s1 (legPtrAt p slotIdx)).active ∧
          (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s2 (legPtrAt p j) = Leg.read s1 (legPtrAt p j)) := by
      rcases hWO with ⟨_, c⟩ | ⟨_, _, D2, M2, H2, c, _, hSum, hV, _, hBr⟩
      · have hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s2 (legPtrAt p j) = Leg.read s1 (legPtrAt p j) :=
          fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c
        have hPfl12 : PflPres s1 s2 p := by
          have hUpd := activeLockedSum_upd hi hOth
          rw [c.rl] at hUpd
          refine ⟨by rw [c.rh], by rw [c.rh], fun hex => ?_⟩
          unfold PflExact at hex ⊢; rw [c.rh]; omega
        exact ⟨_, _, _, c, DexPres.refl _, MktPres.refl _, hPfl12, by rw [c.rl], hOth⟩
      · have hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s2 (legPtrAt p j) = Leg.read s1 (legPtrAt p j) :=
          fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c
        have hUpd := activeLockedSum_upd hi hOth
        rw [c.rl] at hUpd
        have hDP : DexPres (Dex.read s1 d) D2 := by
          refine ⟨?_, ?_, ?_, hV, fun hc => by unfold DexBucketsConserved at hc ⊢; rw [hV]; exact hSum.trans hc⟩ <;>
            rcases hBr with ⟨_, hDe, _, _⟩ | ⟨hDe, _, _⟩ <;> rw [hDe]
        have hMP : MktPres (Market.read s1 m) M2 := by
          rcases hBr with ⟨hle, _, hMe, _⟩ | ⟨_, hMe, _⟩
          · rw [hMe]; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
            intro ⟨ha1, ha2, hmf, hDisj, hMf0, hRes⟩
            refine ⟨ha1, ha2, hmf, ?_, hMf0, hRes⟩
            rcases hDisj with hR | hF
            · left; apply UInt64.toNat_inj.mp
              have hR0 : (Market.read s1 m).realizedPool.toNat = 0 := by rw [hR, UInt64.toNat_zero]
              rw [u64_sub_toNat (by omega : pp.toNat ≤ (Market.read s1 m).realizedPool.toNat), hR0, UInt64.toNat_zero]; omega
            · right; exact hF
          · rw [hMe]; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
            intro ⟨ha1, ha2, hmf, hDisj, hMf0, hRes⟩
            have hm := minU_toNat pp (Market.read s1 m).realizedPool
            have hLeR : (minU pp (Market.read s1 m).realizedPool).toNat ≤ (Market.read s1 m).realizedPool.toNat := by omega
            have hLeP : (minU pp (Market.read s1 m).realizedPool).toNat ≤ pp.toNat := by omega
            refine ⟨ha1, ha2, hmf, ?_, fun hz => ?_, hRes⟩
            · rcases hDisj with hR | hF
              · left; apply UInt64.toNat_inj.mp
                have hR0 : (Market.read s1 m).realizedPool.toNat = 0 := by rw [hR, UInt64.toNat_zero]
                rw [u64_sub_toNat hLeR, hR0, UInt64.toNat_zero]; omega
              · by_cases hlt : pp.toNat ≤ (Market.read s1 m).realizedPool.toNat
                · right; apply UInt64.toNat_inj.mp
                  have hmEq : (minU pp (Market.read s1 m).realizedPool).toNat = pp.toNat := by omega
                  have hSub : (pp - minU pp (Market.read s1 m).realizedPool).toNat = 0 := by
                    rw [u64_sub_toNat hLeP, hmEq]; omega
                  have hF0 : (Market.read s1 m).insFronted.toNat = 0 := by rw [hF, UInt64.toNat_zero]
                  rw [UInt64.toNat_add, hF0, hSub, UInt64.toNat_zero]
                · left; apply UInt64.toNat_inj.mp
                  have hmEq : (minU pp (Market.read s1 m).realizedPool).toNat = (Market.read s1 m).realizedPool.toNat := by omega
                  rw [u64_sub_toNat hLeR, hmEq, UInt64.toNat_zero]; omega
            · have hFr := realizeWinnerPnl_insFronted_of_maxFrontZero pf pp x hz hRW
              rw [c.rm, hMe] at hFr
              dsimp only at hFr ⊢; rw [hFr]; exact hMf0 hz
        refine ⟨D2, M2, H2, c, hDP, hMP, ?_, by rw [c.rl], hOth⟩
        have hLkEq : H2.totalLockedMm = (PortfolioHeader.read s1 p).totalLockedMm := by
          rcases hBr with ⟨_, _, _, hHe⟩ | ⟨_, _, hHe⟩ <;> rw [hHe]
        refine ⟨by rw [c.rh]; rcases hBr with ⟨_, _, _, hHe⟩ | ⟨_, _, hHe⟩ <;> rw [hHe],
                by rw [c.rh]; rcases hBr with ⟨_, _, _, hHe⟩ | ⟨_, _, hHe⟩ <;> rw [hHe],
                fun hex => ?_⟩
        unfold PflExact at hex ⊢; rw [c.rh, hLkEq]; omega
    pbind' ht _ s3 hSetP
    obtain ⟨rPnl, wPnl⟩ := Leg.read_after_set_posPnl _ _ _ _ fl hSetP
    have ⟨mPnl, spPnl, slPnl⟩ := storeU64_belowSp fl (by decide) hSetP
    have c23 : Ctx s2 s3 d m p (legPtrAt p slotIdx) D2 M2 H2 { Leg.read s2 (legPtrAt p slotIdx) with posPnl := x } := by
      have cTmp := (Ctx.init (s := s2) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)).wL f (by decide) (by decide) rPnl wPnl
      rw [← cRW.rd, ← cRW.rm, ← cRW.rh]; exact cTmp
    have hOth23 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s3 (legPtrAt p j) = Leg.read s2 (legPtrAt p j) :=
      fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c23
    have hAct3 : (Leg.read s3 (legPtrAt p slotIdx)).active = (Leg.read s2 (legPtrAt p slotIdx)).active := by
      rw [rPnl]
    have hH2Eq : H2 = PortfolioHeader.read s2 p := cRW.rh.symm
    have hPflP23 : PflPres s2 s3 p := by
      have hUpd := activeLockedSum_upd hi hOth23
      rw [hAct3, rPnl] at hUpd
      dsimp only at hUpd
      refine ⟨by rw [c23.rh, hH2Eq], by rw [c23.rh, hH2Eq], fun hex => ?_⟩
      unfold PflExact at hex ⊢; rw [c23.rh, hH2Eq]; omega
    pbind' ht _ s4 hSync
    obtain ⟨_, hs4⟩ := (pure_ok_iff _ _ _ _).mp ht; subst s4
    have hSp3 : StackRoom s3 40 := by
      have hr2 := stRW.room_after (need := 40) hSp1
      unfold StackRoom at hr2 ⊢; rw [spPnl]; exact hr2
    have ⟨mSync, stSync, slSync⟩ := syncLegMargins_belowSp pf hi curSlot hSp3 hSync
    obtain ⟨_, _, _, _, cSync, hLF, _, _, _⟩ :=
      syncLegMargins_spec pf hi curSlot s3 s' rfl rfl rfl rfl hSp3 hSync
    have hOth34 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s3 (legPtrAt p j) :=
      fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) cSync
    have hAct4 : (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s3 (legPtrAt p slotIdx)).active := by
      rw [cSync.rl]
    have hAct3NZ : (Leg.read s3 (legPtrAt p slotIdx)).active ≠ 0 := by rw [hAct3, hAct2]; exact hAct1
    have hPflP34 : PflPres s3 s' p := by
      have hUpd := activeLockedSum_upd hi hOth34
      rw [hAct4, cSync.rl] at hUpd
      dsimp only at hUpd
      simp only [hAct3NZ, ↓reduceIte] at hUpd
      refine ⟨by rw [cSync.rh], by rw [cSync.rh], fun hex => ?_⟩
      unfold PflExact at hex ⊢
      rw [cSync.rh]; dsimp only
      have := hLF.2; omega
    have hDP34 : DexPres (Dex.read s3 d) (Dex.read s' d) := by rw [cSync.rd]; exact DexPres.refl _
    have hMP34 : MktPres (Market.read s3 m) (Market.read s' m) := by rw [cSync.rm]; exact MktPres.refl _
    have hDP23 : DexPres D2 (Dex.read s3 d) := by rw [c23.rd, ← cRW.rd]; exact DexPres.refl _
    have hMP23 : MktPres M2 (Market.read s3 m) := by rw [c23.rm, ← cRW.rm]; exact MktPres.refl _
    have hStTot : StackStep s1 s' 48 := by
      unfold StackStep at stSync
      rw [spPnl] at stSync
      exact ⟨by have := stRW.1; have := stSync.1; omega, by have := stRW.2; have := stSync.2; omega⟩
    have hMemTot : MemBelowSpOr s1 s' (TriWall d m p) :=
      mRW.trans stRW.2 ((hWL mPnl).trans (by rw [spPnl]; exact Nat.le_refl _) (hWP mSync))
    refine ⟨(hDexP12.trans hDP23).trans hDP34, (hMktP12.trans hMP23).trans hMP34,
      (hPflP12.trans hPflP23).trans hPflP34, hAct4.trans (hAct3.trans hAct2),
      fun j hj hne => (hOth34 j hj hne).trans ((hOth23 j hj hne).trans (hOth12 j hj hne)),
      hMemTot, hStTot, slSync.trans (slPnl.trans slRW)⟩
  unfold settleAndRefreshLeg at h
  pbind' h sd s01 h1; obtain ⟨hsd, hs01⟩ := (Leg.get_side_ok_iff _ _ _ _).mp h1; subst s01; subst sd
  pbind' h rb s02 h2; obtain ⟨hrb, hs02⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h2; subst s02; subst rb
  pbind' h pp s03 h3; obtain ⟨hpp, hs03⟩ := (Leg.get_posPnl_ok_iff _ _ _ _).mp h3; subst s03; subst pp
  by_cases hc : ((Leg.read s (legPtrAt p slotIdx)).side != SIDE_FLAT && decide ((Leg.read s (legPtrAt p slotIdx)).rawBasis > 0)) = true
  · simp only [hc, ↓reduceIte] at h
    pbind' h kS s04 hkK; obtain ⟨_, hs04⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkK; subst s04
    pbind' h _ s05 h4; obtain ⟨_, hs05⟩ := (Leg.get_entryK_ok_iff _ _ _ _).mp h4; subst s05
    have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by unfold POS_SCALE K_SCALE; decide
    have hFinE : ∀ {sa : SvmState} {pp' : UInt64},
        DexPres (Dex.read s d) (Dex.read sa d) → MktPres (Market.read s m) (Market.read sa m) →
        PflPres s sa p → (Leg.read sa (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active →
        (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read sa (legPtrAt p j) = Leg.read s (legPtrAt p j)) →
        MemBelowSpOr s sa (TriWall d m p) →
        StackStep s sa 8 → sa.slot = s.slot →
        (do Leg.set_entryK (legPtrAt p slotIdx) kS
            let x ← realizeWinnerPnl d m p pp'; Leg.set_posPnl (legPtrAt p slotIdx) x
            syncLegMargins m p slotIdx curSlot; pure (0 : UInt64)) sa = .ok rr s' →
        DexPres (Dex.read s d) (Dex.read s' d) ∧ MktPres (Market.read s m) (Market.read s' m) ∧
        PflPres s s' p ∧ (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
        (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
        MemBelowSpOr s s' (TriWall d m p) ∧
        StackStep s s' 56 ∧ s'.slot = s.slot := by
      intro sa pp' hDP0 hMP0 hPP0 hA0 hO0 hM0 hSt0 hSl0 hk
      pbind' hk _ sb hSetK
      obtain ⟨rK, wK⟩ := Leg.read_after_set_entryK _ _ _ _ fl hSetK
      have ⟨mK, spK, slK⟩ := storeU64_belowSp fl (by decide) hSetK
      have cK : Ctx sa sb d m p (legPtrAt p slotIdx) (Dex.read sa d) (Market.read sa m)
          (PortfolioHeader.read sa p) { Leg.read sa (legPtrAt p slotIdx) with entryK := kS } :=
        Ctx.init.wL f (by decide) (by decide) rK wK
      have hOthK : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read sb (legPtrAt p j) = Leg.read sa (legPtrAt p j) :=
        fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) cK
      have hActK : (Leg.read sb (legPtrAt p slotIdx)).active = (Leg.read sa (legPtrAt p slotIdx)).active := by rw [rK]
      have hPflK : PflPres sa sb p := by
        have hUpd := activeLockedSum_upd hi hOthK; rw [hActK, rK] at hUpd; dsimp only at hUpd
        refine ⟨by rw [cK.rh], by rw [cK.rh], fun hex => ?_⟩; unfold PflExact at hex ⊢; rw [cK.rh]; omega
      have hSpB : StackRoom sb 48 := by
        have hr := hSt0.room_after (need := 48) (k := 8) hSp
        unfold StackRoom at hr ⊢; rw [spK]; exact hr
      have ⟨hDP1, hMP1, hPP1, hA1, hO1, hM1, hSt1, hSl1⟩ :=
        hTail (by rw [hActK, hA0]; exact hAct) hSpB hk
      have hDP0K : DexPres (Dex.read sa d) (Dex.read sb d) := by rw [cK.rd]; exact DexPres.refl _
      have hMP0K : MktPres (Market.read sa m) (Market.read sb m) := by rw [cK.rm]; exact MktPres.refl _
      refine ⟨(hDP0.trans hDP0K).trans hDP1, (hMP0.trans hMP0K).trans hMP1,
        (hPP0.trans hPflK).trans hPP1, hA1.trans (hActK.trans hA0),
        fun j hj hne => (hO1 j hj hne).trans ((hOthK j hj hne).trans (hO0 j hj hne)),
        hM0.trans hSt0.2 ((hWL mK).trans (by rw [spK]; exact Nat.le_refl _) hM1),
        ⟨by have := hSt0.1; have := hSt1.1; rw [spK] at *; omega,
         by have := hSt0.2; have := hSt1.2; rw [spK] at *; omega⟩,
        hSl1.trans (slK.trans hSl0)⟩
    split at h
    · pbind' h rg s1 hSat
      have hStep1 := mulDiv64Sat_stepB hdPos (hSp.mono (by omega)) hSat
      pbind' h pn s2 hCred
      have hC_spec := creditSatGain_spec f (Leg.read s (legPtrAt p slotIdx)).posPnl rg pn s1 s2 rfl rfl rfl rfl hCred
      have hUnchM : Dex.read s1 d = Dex.read s d ∧ Market.read s1 m = Market.read s m ∧
          PortfolioHeader.read s1 p = PortfolioHeader.read s p ∧
          (∀ j : UInt64, j.toNat < 8 → Leg.read s1 (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
        have hM := hStep1.weaken (W := fun _ => False)
        have hD := Dex.read_eq_of_mem_agree pf.vd (MemBelowSpOr.read_eq_of_disj pf.vd pf.vd.1 hSp.2 (fun _ _ hF => hF) hM)
        have hMk := Market.read_eq_of_mem_agree pf.vm (MemBelowSpOr.read_eq_of_disj pf.vm pf.vm.1 hSp.2 (fun _ _ hF => hF) hM)
        have hHd := PortfolioHeader.read_eq_of_mem_agree f.vp (MemBelowSpOr.read_eq_of_disj f.vp pf.vp.1 hSp.2 (fun _ _ hF => hF) hM)
        refine ⟨hD, hMk, hHd, fun j hj => Leg.read_eq_of_mem_agree (pf.leg hj).vl
          (MemBelowSpOr.read_eq_of_disj (pf.leg hj).vl (by have := legPtrAt_toNat pf hj; have := pf.vp.1; consts; omega) hSp.2 (fun _ _ hF => hF) hM)⟩
      obtain ⟨_, _, s2', hSetTP, hs2'⟩ : ∃ (val : UInt64) (tp : Unit) (sc : SvmState),
          Market.set_totalPosPnl m val s1 = .ok tp sc ∧ sc = s2 := by
        have hc0 := hCred
        unfold creditSatGain at hc0
        rcases (bind_ok_iff _ _ _ _ _).mp hc0 with ⟨_, sG1, hgT, hc1⟩
        obtain ⟨_, hsG1⟩ := (Market.get_totalPosPnl_ok_iff _ _ _ _).mp hgT; subst sG1
        rcases (bind_ok_iff _ _ _ _ _).mp hc1 with ⟨tp, sc, hStp, hc2⟩
        obtain ⟨_, hsc⟩ := (pure_ok_iff _ _ _ _).mp hc2
        exact ⟨_, tp, sc, hStp, hsc.symm⟩
      subst s2'
      have ⟨mTP, spTP, slTP⟩ := storeU64_belowSp pf.vm (by decide) hSetTP
      have c2 := hC_spec.2.2.2
      have hOth2 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s2 (legPtrAt p j) = Leg.read s1 (legPtrAt p j) :=
        fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c2
      have hAct2 : (Leg.read s2 (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active := by
        rw [c2.rl, hUnchM.2.2.2 slotIdx hi]
      have hPfl2 : PflPres s s2 p := by
        have hAll : ∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt p j) = Leg.read s (legPtrAt p j) := fun j hj => by
          by_cases hje : j = slotIdx
          · subst j; rw [c2.rl, hUnchM.2.2.2 slotIdx hi]
          · rw [hOth2 j hj hje, hUnchM.2.2.2 j hj]
        refine ⟨by rw [c2.rh, hUnchM.2.2.1], by rw [c2.rh, hUnchM.2.2.1], fun hex => ?_⟩
        unfold PflExact at hex ⊢; rw [c2.rh, hUnchM.2.2.1, activeLockedSum_eq_of_unchanged hAll]; exact hex
      have hMkt2 : MktPres (Market.read s m) (Market.read s2 m) := by
        rw [c2.rm, hUnchM.2.1]
        exact MktPres.setTotalPosPnl _ _
      have hDex2 : DexPres (Dex.read s d) (Dex.read s2 d) := by
        rw [c2.rd, hUnchM.1]; exact DexPres.refl _
      exact hFinE hDex2 hMkt2 hPfl2 hAct2
        (fun j hj hne => (hOth2 j hj hne).trans (hUnchM.2.2.2 j hj))
        (hStep1.weaken.trans hStep1.1.2 (hWM mTP))
        ⟨by rw [spTP]; exact hStep1.1.1, by rw [spTP]; exact hStep1.1.2⟩
        (slTP.trans hStep1.2.2) h
    · split at h
      · pbind' h loss s1 hCeil
        have hStep1 := mulDiv64CeilSat_stepB hdPos (hSp.mono (by omega)) hCeil
        have hUnchM : Dex.read s1 d = Dex.read s d ∧ Market.read s1 m = Market.read s m ∧
            PortfolioHeader.read s1 p = PortfolioHeader.read s p ∧
            (∀ j : UInt64, j.toNat < 8 → Leg.read s1 (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
          have hM := hStep1.weaken (W := fun _ => False)
          have hD := Dex.read_eq_of_mem_agree pf.vd (MemBelowSpOr.read_eq_of_disj pf.vd pf.vd.1 hSp.2 (fun _ _ hF => hF) hM)
          have hMk := Market.read_eq_of_mem_agree pf.vm (MemBelowSpOr.read_eq_of_disj pf.vm pf.vm.1 hSp.2 (fun _ _ hF => hF) hM)
          have hHd := PortfolioHeader.read_eq_of_mem_agree f.vp (MemBelowSpOr.read_eq_of_disj f.vp pf.vp.1 hSp.2 (fun _ _ hF => hF) hM)
          refine ⟨hD, hMk, hHd, fun j hj => Leg.read_eq_of_mem_agree (pf.leg hj).vl
            (MemBelowSpOr.read_eq_of_disj (pf.leg hj).vl (by have := legPtrAt_toNat pf hj; have := pf.vp.1; consts; omega) hSp.2 (fun _ _ hF => hF) hM)⟩
        pbind' h x s2 hSfl
        have ⟨hx2, hDP2, hMP2, hPP2, hA2, hO2, hM2, sp2, sl2⟩ :=
          settleFirewallLoss_pres pf hi (Leg.read s (legPtrAt p slotIdx)).posPnl loss
            (by rw [hUnchM.2.2.2 slotIdx hi]; exact hAct) hSfl
        have hNoSf : (x.2 > 0) = false := by rw [hx2]; decide
        have hx2Z : x.2 = 0 := hx2
        simp only [hNoSf, Bool.false_eq_true, ↓reduceIte] at h
        rw [hx2Z] at h
        have hDP02 : DexPres (Dex.read s d) (Dex.read s2 d) := by rw [← hUnchM.1]; exact hDP2
        have hMP02 : MktPres (Market.read s m) (Market.read s2 m) := by rw [← hUnchM.2.1]; exact hMP2
        have hPP02 : PflPres s s2 p := by
          refine ⟨hPP2.1.trans (by rw [hUnchM.2.2.1]), hPP2.2.1.trans (by rw [hUnchM.2.2.1]), fun hex => hPP2.2.2 ?_⟩
          unfold PflExact at hex ⊢; rw [hUnchM.2.2.1, activeLockedSum_eq_of_unchanged hUnchM.2.2.2]; exact hex
        exact hFinE hDP02 hMP02 hPP02 (hA2.trans (by rw [hUnchM.2.2.2 slotIdx hi]))
          (fun j hj hne => (hO2 j hj hne).trans (hUnchM.2.2.2 j hj))
          (hStep1.weaken.trans hStep1.1.2 hM2)
          ⟨by rw [sp2]; exact hStep1.1.1, by rw [sp2]; exact hStep1.1.2⟩
          (sl2.trans hStep1.2.2) h
      · exact hFinE (DexPres.refl _) (MktPres.refl _) (PflPres.refl _ _) rfl (fun _ _ _ => rfl)
          (MemBelowBoundOr.refl _ _ _) (StackStep.refl _ _) rfl h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have ⟨hDP, hMP, hPP, hA, hO, hM, hSt, hSl⟩ := hTail hAct (hSp.mono (by omega)) h
    exact ⟨hDP, hMP, hPP, hA, hO, hM, ⟨by have := hSt.1; omega, hSt.2⟩, hSl⟩

theorem applyExecSpread_pres {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    (qty execPrice : UInt64) (clamp : Bool) {s s' : SvmState} (hSp : StackRoom s 16)
    (h : applyExecSpread m pL pS qty execPrice clamp s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PflPres s s' pL ∧ PflPres s s' pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    MemBelowSpOr s s' (QuadWall d m pL pS) ∧ StackStep s s' 16 ∧ s'.slot = s.slot := by
  have hpHdrL : SpanValid pL PortfolioHeader.size := ⟨qf.pfL.vp.1, by have := qf.pfL.vp.2; consts; omega⟩
  have hpHdrS : SpanValid pS PortfolioHeader.size := ⟨qf.pfS.vp.1, by have := qf.pfS.vp.2; consts; omega⟩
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
          pbind' h _ sA ha; obtain ⟨_, hsA⟩ := (Market.get_imBps_ok_iff _ _ _ _).mp ha; subst sA
          pbind' h _ sB hb; obtain ⟨_, hsB⟩ := (Market.get_mmBps_ok_iff _ _ _ _).mp hb; subst sB
          pbind' h _ sc hd; have hStep := (mulDiv64_stepB (hSp.mono (by omega)) hd).2.2
          pbind' h _ sC hr; obtain ⟨_, hsC⟩ := (require_ok_iff _ _ _ _ _).mp hr; subst sC
          exact ⟨sc, hStep, h⟩
        · simp only [Bool.not_eq_true] at hc
          simp only [hc] at h
          exact ⟨s, StepOKB.refl _ _, h⟩
      obtain ⟨s1, hStep1, h⟩ := hBody
      pbind' h spread s2 hSpr
      have hStep2 := (mulDiv64Ceil_stepB (hStep1.1.room_after (need := 8) (k := 8) hSp) hSpr).2.2
      have hStep12 := hStep1.trans hStep2
      have hUnch12 : Dex.read s2 d = Dex.read s d ∧ Market.read s2 m = Market.read s m ∧
          PortfolioHeader.read s2 pL = PortfolioHeader.read s pL ∧
          PortfolioHeader.read s2 pS = PortfolioHeader.read s pS ∧
          (∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
          (∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) := by
        have hM := hStep12.weaken (W := fun _ => False)
        refine ⟨Dex.read_eq_of_mem_agree qf.pfL.vd (MemBelowSpOr.read_eq_of_disj qf.pfL.vd qf.pfL.vd.1 hSp.2 (fun _ _ hF => hF) hM),
          Market.read_eq_of_mem_agree qf.pfL.vm (MemBelowSpOr.read_eq_of_disj qf.pfL.vm qf.pfL.vm.1 hSp.2 (fun _ _ hF => hF) hM),
          PortfolioHeader.read_eq_of_mem_agree hpHdrL (MemBelowSpOr.read_eq_of_disj hpHdrL qf.pfL.vp.1 hSp.2 (fun _ _ hF => hF) hM),
          PortfolioHeader.read_eq_of_mem_agree hpHdrS (MemBelowSpOr.read_eq_of_disj hpHdrS qf.pfS.vp.1 hSp.2 (fun _ _ hF => hF) hM),
          fun j hj => Leg.read_eq_of_mem_agree (qf.pfL.leg hj).vl
            (MemBelowSpOr.read_eq_of_disj (qf.pfL.leg hj).vl (by have := legPtrAt_toNat qf.pfL hj; have := qf.pfL.vp.1; consts; omega) hSp.2 (fun _ _ hF => hF) hM),
          fun j hj => Leg.read_eq_of_mem_agree (qf.pfS.leg hj).vl
            (MemBelowSpOr.read_eq_of_disj (qf.pfS.leg hj).vl (by have := legPtrAt_toNat qf.pfS hj; have := qf.pfS.vp.1; consts; omega) hSp.2 (fun _ _ hF => hF) hM)⟩
      have hXfer : ∀ {pa pb : Ptr} (qab : QuadFrame d m pa pb) {sa sb : SvmState},
          (do let cA ← PortfolioHeader.get_capital pa
              SolanaM.require (cA ≥ spread) PErr.insufficientFunds
              PortfolioHeader.set_capital pa (cA - spread)
              let _ ← PortfolioHeader.add_capital pb spread; pure ()) sa = .ok () sb →
          Dex.read sb d = Dex.read sa d ∧ Market.read sb m = Market.read sa m ∧
          PflPres sa sb pa ∧ PflPres sa sb pb ∧
          (∀ j : UInt64, j.toNat < 8 → Leg.read sb (legPtrAt pa j) = Leg.read sa (legPtrAt pa j)) ∧
          (∀ j : UInt64, j.toNat < 8 → Leg.read sb (legPtrAt pb j) = Leg.read sa (legPtrAt pb j)) ∧
          MemBelowSpOr sa sb (QuadWall d m pa pb) ∧ sb.stackSp = sa.stackSp ∧ sb.slot = sa.slot := by
        intro pa pb qab sa sb hx
        have hpa : SpanValid pa PortfolioHeader.size := ⟨qab.pfL.vp.1, by have := qab.pfL.vp.2; consts; omega⟩
        have hpb : SpanValid pb PortfolioHeader.size := ⟨qab.pfS.vp.1, by have := qab.pfS.vp.2; consts; omega⟩
        have fa := qab.pfL.leg (by decide : (0 : UInt64).toNat < 8)
        pbind' hx _ sa1 h1; obtain ⟨_, hsa1⟩ := (PortfolioHeader.get_capital_ok_iff _ _ _ _).mp h1; subst sa1
        pbind' hx _ sa2 h2; obtain ⟨_, hsa2⟩ := (require_ok_iff _ _ _ _ _).mp h2; subst sa2
        pbind' hx _ sc h3
        obtain ⟨r3, w3⟩ := PortfolioHeader.read_after_set_capital _ _ _ _ hpa h3
        have ⟨m3, sp3, sl3⟩ := storeU64_belowSp hpa (by decide) h3
        pbind' hx _ sd h4
        obtain ⟨r4, _, _, _, w4⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ hpb h4
        have ⟨m4, sp4, sl4⟩ := addU64AtErr_belowSp hpb (by decide) h4
        obtain ⟨_, hsd⟩ := (pure_ok_iff _ _ _ _).mp hx; subst sb
        have c0a : Ctx sa sa d m pa (legPtrAt pa 0) (Dex.read sa d) (Market.read sa m)
            (PortfolioHeader.read sa pa) (Leg.read sa (legPtrAt pa 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
        have ca := c0a.wH fa (by decide) (by decide) r3 w3
        have hPb1 : PortfolioHeader.read sc pb = PortfolioHeader.read sa pb :=
          PortfolioHeader.read_eq_of_structMemWrites hpb hpa (by decide) (spansDisjoint_symm (by
            have := qab.disjLS; unfold spansDisjoint at *; consts; omega)) w3
        rw [hPb1] at r4
        have hDisjBA : spansDisjoint pa PortfolioHeader.size pb PortfolioHeader.size := by
          have := qab.disjLS; unfold spansDisjoint at *; consts; omega
        have hPa2 : PortfolioHeader.read sd pa = PortfolioHeader.read sc pa :=
          PortfolioHeader.read_eq_of_structMemWrites hpa hpb (by decide) hDisjBA w4
        have hD2 : Dex.read sd d = Dex.read sa d := by
          rw [Dex.read_eq_of_structMemWrites qab.pfS.vd hpb (by decide)
            (by have := qab.pfS.dp; unfold spansDisjoint at *; consts; omega) w4, ca.rd]
        have hM2 : Market.read sd m = Market.read sa m := by
          rw [Market.read_eq_of_structMemWrites qab.pfS.vm hpb (by decide)
            (by have := qab.pfS.mp; unfold spansDisjoint at *; consts; omega) w4, ca.rm]
        have hLegsA : ∀ j : UInt64, j.toNat < 8 → Leg.read sd (legPtrAt pa j) = Leg.read sa (legPtrAt pa j) := by
          intro j hj
          have fj := qab.pfL.leg hj
          have hPtr := legPtrAt_toNat qab.pfL hj
          have hDisjJ : spansDisjoint (legPtrAt pa j) Leg.size pb PortfolioHeader.size := by
            have := qab.disjLS; unfold spansDisjoint at *; consts; omega
          rw [Leg.read_eq_of_structMemWrites fj.vl hpb (by decide) hDisjJ w4]
          exact Leg.read_eq_of_structMemWrites fj.vl hpa (by decide) (spansDisjoint_symm (qab.pfL.arr.arraySlot_disj_hdr (by consts; omega))) w3
        have hLegsB : ∀ j : UInt64, j.toNat < 8 → Leg.read sd (legPtrAt pb j) = Leg.read sa (legPtrAt pb j) := by
          intro j hj
          have fj := qab.pfS.leg hj
          have hPtr := legPtrAt_toNat qab.pfS hj
          have hDisjJ : spansDisjoint (legPtrAt pb j) Leg.size pa PortfolioHeader.size := by
            have := qab.disjLS; unfold spansDisjoint at *; consts; omega
          rw [Leg.read_eq_of_structMemWrites fj.vl hpb (by decide) (spansDisjoint_symm (qab.pfS.arr.arraySlot_disj_hdr (by consts; omega))) w4]
          exact Leg.read_eq_of_structMemWrites fj.vl hpa (by decide) hDisjJ w3
        have hPflA : PflPres sa sd pa := by
          refine ⟨by rw [hPa2, r3], by rw [hPa2, r3], fun hex => ?_⟩
          unfold PflExact at hex ⊢; rw [hPa2, r3, activeLockedSum_eq_of_unchanged hLegsA]; exact hex
        have hPflB : PflPres sa sd pb := by
          refine ⟨by rw [r4], by rw [r4], fun hex => ?_⟩
          unfold PflExact at hex ⊢; rw [r4, activeLockedSum_eq_of_unchanged hLegsB]; exact hex
        have hm3' : MemBelowSpOr sa sc (QuadWall d m pa pb) :=
          m3.weaken (Nat.le_refl _) (fun _ hx => QuadWall.inSpan_to_quadL (Or.inr (Or.inr (by unfold inSpan at hx ⊢; consts; omega))))
        have hm4' : MemBelowSpOr sc sd (QuadWall d m pa pb) :=
          m4.weaken (Nat.le_refl _) (fun _ hx => QuadWall.inSpan_to_quadS (Or.inr (Or.inr (by unfold inSpan at hx ⊢; consts; omega))))
        exact ⟨hD2, hM2, hPflA, hPflB, hLegsA, hLegsB,
          hm3'.trans (by rw [sp3]; exact Nat.le_refl _) hm4', sp4.trans sp3, sl4.trans sl3⟩
      have hPflL12 : PflPres s s2 pL :=
        ⟨by rw [hUnch12.2.2.1], by rw [hUnch12.2.2.1], fun hex => by
          unfold PflExact at hex ⊢; rw [hUnch12.2.2.1, activeLockedSum_eq_of_unchanged hUnch12.2.2.2.2.1]; exact hex⟩
      have hPflS12 : PflPres s s2 pS :=
        ⟨by rw [hUnch12.2.2.2.1], by rw [hUnch12.2.2.2.1], fun hex => by
          unfold PflExact at hex ⊢; rw [hUnch12.2.2.2.1, activeLockedSum_eq_of_unchanged hUnch12.2.2.2.2.2]; exact hex⟩
      split at h
      · split at h
        · have ⟨hD, hM, hPL, hPS, hLL, hLS, hMem, spX, slX⟩ := hXfer qf h
          exact ⟨hD.trans hUnch12.1, hM.trans hUnch12.2.1, hPflL12.trans hPL, hPflS12.trans hPS,
            fun j hj => (hLL j hj).trans (hUnch12.2.2.2.2.1 j hj),
            fun j hj => (hLS j hj).trans (hUnch12.2.2.2.2.2 j hj),
            hStep12.weaken.trans hStep12.1.2 hMem, ⟨by rw [spX]; exact hStep12.1.1, by rw [spX]; exact hStep12.1.2⟩,
            slX.trans hStep12.2.2⟩
        · have ⟨hD, hM, hPS, hPL, hLS, hLL, hMem, spX, slX⟩ := hXfer qf.swap h
          exact ⟨hD.trans hUnch12.1, hM.trans hUnch12.2.1, hPflL12.trans hPL, hPflS12.trans hPS,
            fun j hj => (hLL j hj).trans (hUnch12.2.2.2.2.1 j hj),
            fun j hj => (hLS j hj).trans (hUnch12.2.2.2.2.2 j hj),
            hStep12.weaken.trans hStep12.1.2 (hMem.weaken (Nat.le_refl _) (fun _ => QuadWall_symm)),
            ⟨by rw [spX]; exact hStep12.1.1, by rw [spX]; exact hStep12.1.2⟩,
            slX.trans hStep12.2.2⟩
      · obtain ⟨_, hs2⟩ := (pure_ok_iff _ _ _ _).mp h; subst hs2
        exact ⟨hUnch12.1, hUnch12.2.1, hPflL12, hPflS12, hUnch12.2.2.2.2.1, hUnch12.2.2.2.2.2,
          hStep12.weaken, hStep12.1, hStep12.2.2⟩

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
  have ⟨m1, sp1, sl1⟩ := subU64At_belowSp pf.vd (by decide) h1
  pbind' h _ s2 h2
  obtain ⟨r2, _, _, _, w2⟩ := Market.read_after_add_rewardAccrued _ _ _ _ _ f0.vm h2
  have ⟨m2, sp2, sl2⟩ := addU64AtErr_belowSp pf.vm (by decide) h2
  pbind' h _ s3 h3
  obtain ⟨r3, _, h3Nat, h3No, w3⟩ := Dex.read_after_add_totalRewards _ _ _ _ _ f0.vd h3
  have ⟨m3, sp3, sl3⟩ := addU64AtErr_belowSp pf.vd (by decide) h3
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
  have hPfl : PflPres s s' p := by
    refine ⟨by rw [c3.rh], by rw [c3.rh], fun hex => ?_⟩
    unfold PflExact at hex ⊢; rw [c3.rh, activeLockedSum_eq_of_unchanged hLegs]; exact hex
  have hm1' : MemBelowSpOr s s1 (DexMktWall d m) := m1.weaken (Nat.le_refl _) (fun _ => Or.inl)
  have hm2' : MemBelowSpOr s1 s2 (DexMktWall d m) := m2.weaken (Nat.le_refl _) (fun _ => Or.inr)
  have hm3' : MemBelowSpOr s2 s' (DexMktWall d m) := m3.weaken (Nat.le_refl _) (fun _ => Or.inl)
  have hMem : MemBelowSpOr s s' (DexMktWall d m) :=
    hm1'.trans (by rw [sp1]; exact Nat.le_refl _) (hm2'.trans (by rw [sp2]; exact Nat.le_refl _) hm3')
  exact ⟨hDP, hMP, c3.rh, hLegs, hPfl, hMem, sp3.trans (sp2.trans sp1), sl3.trans (sl2.trans sl1)⟩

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
  have fl := f.vl
  have hWM : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan m Market.size) →
      MemBelowSpOr a b (MktPflWall m p) := fun hm => hm.weaken (Nat.le_refl _) (fun _ => Or.inl)
  have hWP : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan p PflOff.size) →
      MemBelowSpOr a b (MktPflWall m p) := fun hm => hm.weaken (Nat.le_refl _) (fun _ => Or.inr)
  have hWL : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan (legPtrAt p slotIdx) Leg.size) →
      MemBelowSpOr a b (MktPflWall m p) :=
    fun hm => hm.weaken (Nat.le_refl _) (fun _ hx => Or.inr (legPtrAt_inSpan_pfl pf hi hx))
  unfold creditLegRaw at h
  pbind' h _ s0 h1; obtain ⟨_, hs0⟩ := (Leg.get_side_ok_iff _ _ _ _).mp h1; subst s0
  have hPre : ∃ s2, MktPres (Market.read s m) (Market.read s2 m) ∧ Dex.read s2 d = Dex.read s d ∧
      PortfolioHeader.read s2 p = PortfolioHeader.read s p ∧
      (Leg.read s2 (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s2 (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
      PflPres s s2 p ∧ MemBelowSpOr s s2 (MktPflWall m p) ∧
      s2.stackSp = s.stackSp ∧ s2.slot = s.slot ∧
      (do let _ ← Leg.add_rawBasis (legPtrAt p slotIdx) rawAdd; syncLegMargins m p slotIdx curSlot) s2 = .ok () s' := by
    split at h
    · pbind' h _ sA ha; obtain ⟨rA, wA⟩ := Leg.read_after_set_side _ _ _ _ fl ha; have ⟨mA, spA, slA⟩ := storeU8_belowSp fl (by decide) ha
      pbind' h _ sA' hk; obtain ⟨_, hsA'⟩ := (loadU64_ok_iff _ _ _ _ _).mp hk; subst sA'
      pbind' h _ sB hb; obtain ⟨rB, wB⟩ := Leg.read_after_set_entryK _ _ _ _ fl hb; have ⟨mB, spB, slB⟩ := storeU64_belowSp fl (by decide) hb
      pbind' h _ sC hc; obtain ⟨rC, _, _, _, wC⟩ := Market.read_after_add_activeLegs _ _ _ _ _ f.vm hc; have ⟨mC, spC, slC⟩ := addU64AtErr_belowSp pf.vm (by decide) hc
      have cA : Ctx s sA d m p (legPtrAt p slotIdx) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) _ := Ctx.init.wL f (by decide) (by decide) rA wA
      rw [cA.rl] at rB; have cB := cA.wL f (by decide) (by decide) rB wB
      rw [cB.rm] at rC; have cC := cB.wM f (by decide) (by decide) rC wC
      have hOthC : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read sC (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
        fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) cC
      have hActC : (Leg.read sC (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active := by rw [cC.rl]
      have hPflC : PflPres s sC p := by
        have hUpd := activeLockedSum_upd hi hOthC; rw [hActC, cC.rl] at hUpd; dsimp only at hUpd
        refine ⟨by rw [cC.rh], by rw [cC.rh], fun hex => ?_⟩; unfold PflExact at hex ⊢; rw [cC.rh]; omega
      exact ⟨sC, by rw [cC.rm]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩, cC.rd, cC.rh, hActC, hOthC, hPflC,
        (hWL mA).trans (by rw [spA]; exact Nat.le_refl _) ((hWL mB).trans (by rw [spB]; exact Nat.le_refl _) (hWM mC)),
        spC.trans (spB.trans spA), slC.trans (slB.trans slA), h⟩
    · exact ⟨s, MktPres.refl _, rfl, rfl, rfl, fun _ _ _ => rfl, PflPres.refl _ _, MemBelowBoundOr.refl _ _ _, rfl, rfl, h⟩
  obtain ⟨s2, hMP2, hD2, hH2, hA2, hO2, hP2, hM2, sp2, sl2, h⟩ := hPre
  pbind' h _ s3 hAdd
  obtain ⟨rAdd, _, _, _, wAdd⟩ := Leg.read_after_add_rawBasis _ _ _ _ _ fl hAdd
  have ⟨mAdd, spAdd, slAdd⟩ := addU64AtErr_belowSp fl (by decide) hAdd
  have cAdd : Ctx s2 s3 d m p (legPtrAt p slotIdx) (Dex.read s2 d) (Market.read s2 m) (PortfolioHeader.read s2 p) _ :=
    Ctx.init.wL f (by decide) (by decide) rAdd wAdd
  have hOth3 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s3 (legPtrAt p j) = Leg.read s2 (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) cAdd
  have hAct3 : (Leg.read s3 (legPtrAt p slotIdx)).active = (Leg.read s2 (legPtrAt p slotIdx)).active := by rw [cAdd.rl]
  have hPfl3 : PflPres s2 s3 p := by
    have hUpd := activeLockedSum_upd hi hOth3; rw [hAct3, cAdd.rl] at hUpd; dsimp only at hUpd
    refine ⟨by rw [cAdd.rh], by rw [cAdd.rh], fun hex => ?_⟩; unfold PflExact at hex ⊢; rw [cAdd.rh]; omega
  have hSp3 : StackRoom s3 40 := by
    unfold StackRoom at hSp ⊢; rw [spAdd, sp2]; exact hSp
  have ⟨mSync, stSync, slSync⟩ := syncLegMargins_belowSp pf hi curSlot hSp3 h
  obtain ⟨_, _, _, _, cSync, hLF, _, _, _⟩ := syncLegMargins_spec pf hi curSlot s3 s' rfl rfl rfl rfl hSp3 h
  have hOth4 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s3 (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) cSync
  have hAct4 : (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s3 (legPtrAt p slotIdx)).active := by rw [cSync.rl]
  have hAct3NZ : (Leg.read s3 (legPtrAt p slotIdx)).active ≠ 0 := by rw [hAct3, hA2]; exact hAct
  have hPfl4 : PflPres s3 s' p := by
    have hUpd := activeLockedSum_upd hi hOth4; rw [hAct4, cSync.rl] at hUpd; dsimp only at hUpd
    simp only [hAct3NZ, ↓reduceIte] at hUpd
    refine ⟨by rw [cSync.rh], by rw [cSync.rh], fun hex => ?_⟩; unfold PflExact at hex ⊢; rw [cSync.rh]; dsimp only
    have := hLF.2; omega
  have hMP4 : MktPres (Market.read s m) (Market.read s' m) := by rw [cSync.rm, cAdd.rm]; exact hMP2
  refine ⟨by rw [cSync.rd, cAdd.rd, hD2], hMP4, (hP2.trans hPfl3).trans hPfl4,
    hAct4.trans (hAct3.trans hA2),
    fun j hj hne => (hOth4 j hj hne).trans ((hOth3 j hj hne).trans (hO2 j hj hne)),
    hM2.trans (by rw [sp2]; exact Nat.le_refl _) ((hWL mAdd).trans (by rw [spAdd]; exact Nat.le_refl _) (hWP mSync)),
    ⟨by have := stSync.1; rw [spAdd, sp2] at this; exact this, by have := stSync.2; rw [spAdd, sp2] at this; exact this⟩,
    slSync.trans (slAdd.trans sl2)⟩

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
  have fl := f.vl
  have hWM : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan m Market.size) →
      MemBelowSpOr a b (MktPflWall m p) := fun hm => hm.weaken (Nat.le_refl _) (fun _ => Or.inl)
  have hWP : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan p PflOff.size) →
      MemBelowSpOr a b (MktPflWall m p) := fun hm => hm.weaken (Nat.le_refl _) (fun _ => Or.inr)
  have hWL : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan (legPtrAt p slotIdx) Leg.size) →
      MemBelowSpOr a b (MktPflWall m p) :=
    fun hm => hm.weaken (Nat.le_refl _) (fun _ hx => Or.inr (legPtrAt_inSpan_pfl pf hi hx))
  unfold debitLegRaw at h
  pbind' h _ s0 h1; obtain ⟨_, hs0⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h1; subst s0
  pbind' h _ s1 hSet
  obtain ⟨r1, w1⟩ := Leg.read_after_set_rawBasis _ _ _ _ fl hSet
  have ⟨m1, sp1, sl1⟩ := storeU64_belowSp fl (by decide) hSet
  have c1 : Ctx s s1 d m p (legPtrAt p slotIdx) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) _ :=
    Ctx.init.wL f (by decide) (by decide) r1 w1
  have hOth1 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s1 (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c1
  have hAct1 : (Leg.read s1 (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active := by rw [c1.rl]
  have hPfl1 : PflPres s s1 p := by
    have hUpd := activeLockedSum_upd hi hOth1; rw [hAct1, c1.rl] at hUpd; dsimp only at hUpd
    refine ⟨by rw [c1.rh], by rw [c1.rh], fun hex => ?_⟩; unfold PflExact at hex ⊢; rw [c1.rh]; omega
  have hFlat : ∃ s2, MktPres (Market.read s1 m) (Market.read s2 m) ∧ Dex.read s2 d = Dex.read s1 d ∧
      PortfolioHeader.read s2 p = PortfolioHeader.read s1 p ∧
      (Leg.read s2 (legPtrAt p slotIdx)).active = (Leg.read s1 (legPtrAt p slotIdx)).active ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s2 (legPtrAt p j) = Leg.read s1 (legPtrAt p j)) ∧
      PflPres s1 s2 p ∧ MemBelowSpOr s1 s2 (MktPflWall m p) ∧
      s2.stackSp = s1.stackSp ∧ s2.slot = s1.slot ∧ syncLegMargins m p slotIdx curSlot s2 = .ok () s' := by
    split at h
    · pbind' h _ sA ha
      obtain ⟨rA, wA⟩ := Leg.read_after_set_side _ _ _ _ fl ha; have ⟨mA, spA, slA⟩ := storeU8_belowSp fl (by decide) ha
      pbind' h _ sB hb
      obtain ⟨rB, _, _, _, wB⟩ := Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hb; have ⟨mB, spB, slB⟩ := subU64At_belowSp pf.vm (by decide) hb
      have cA := (Ctx.init (s := s1) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)).wL f (by decide) (by decide) rA wA
      rw [cA.rm] at rB; have cB := cA.wM f (by decide) (by decide) rB wB
      have hOthB : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read sB (legPtrAt p j) = Leg.read s1 (legPtrAt p j) :=
        fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) cB
      have hActB : (Leg.read sB (legPtrAt p slotIdx)).active = (Leg.read s1 (legPtrAt p slotIdx)).active := by rw [cB.rl]
      have hPflB : PflPres s1 sB p := by
        have hUpd := activeLockedSum_upd hi hOthB; rw [hActB, cB.rl] at hUpd; dsimp only at hUpd
        refine ⟨by rw [cB.rh], by rw [cB.rh], fun hex => ?_⟩; unfold PflExact at hex ⊢; rw [cB.rh]; omega
      exact ⟨sB, by rw [cB.rm]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩, cB.rd, cB.rh, hActB, hOthB, hPflB,
        (hWL mA).trans (by rw [spA]; exact Nat.le_refl _) (hWM mB), spB.trans spA, slB.trans slA, h⟩
    · exact ⟨s1, MktPres.refl _, rfl, rfl, rfl, fun _ _ _ => rfl, PflPres.refl _ _, MemBelowBoundOr.refl _ _ _, rfl, rfl, h⟩
  obtain ⟨s2, hMP2, hD2, hH2, hA2, hO2, hP2, hM2, sp2, sl2, hSync⟩ := hFlat
  have hSp2 : StackRoom s2 40 := by unfold StackRoom at hSp ⊢; rw [sp2, sp1]; exact hSp
  have ⟨mSync, stSync, slSync⟩ := syncLegMargins_belowSp pf hi curSlot hSp2 hSync
  obtain ⟨_, _, _, _, cSync, hLF, _, _, _⟩ := syncLegMargins_spec pf hi curSlot s2 s' rfl rfl rfl rfl hSp2 hSync
  have hOth3 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s2 (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) cSync
  have hAct3 : (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s2 (legPtrAt p slotIdx)).active := by rw [cSync.rl]
  have hAct2NZ : (Leg.read s2 (legPtrAt p slotIdx)).active ≠ 0 := by rw [hA2, hAct1]; exact hAct
  have hPfl3 : PflPres s2 s' p := by
    have hUpd := activeLockedSum_upd hi hOth3; rw [hAct3, cSync.rl] at hUpd; dsimp only at hUpd
    simp only [hAct2NZ, ↓reduceIte] at hUpd
    refine ⟨by rw [cSync.rh], by rw [cSync.rh], fun hex => ?_⟩; unfold PflExact at hex ⊢; rw [cSync.rh]; dsimp only
    have := hLF.2; omega
  have hMP01 : MktPres (Market.read s m) (Market.read s1 m) := by rw [c1.rm]; exact MktPres.refl _
  have hMP23 : MktPres (Market.read s2 m) (Market.read s' m) := by rw [cSync.rm]; exact MktPres.refl _
  exact ⟨by rw [cSync.rd, hD2, c1.rd], (hMP01.trans hMP2).trans hMP23, (hPfl1.trans hP2).trans hPfl3,
    hAct3.trans (hA2.trans hAct1),
    fun j hj hne => (hOth3 j hj hne).trans ((hO2 j hj hne).trans (hOth1 j hj hne)),
    (hWL m1).trans (by rw [sp1]; exact Nat.le_refl _) (hM2.trans (by rw [sp2]; exact Nat.le_refl _) (hWP mSync)),
    ⟨by have := stSync.1; rw [sp2, sp1] at this; exact this, by have := stSync.2; rw [sp2, sp1] at this; exact this⟩,
    slSync.trans (sl2.trans sl1)⟩

/-! ### 4. Composite Core Kernels (`bilateralReduceCore`, `tradeCore`, `tradeNettedCore`) & H2b Netted IM -/

private theorem StepOKB.quad_unchanged {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} {k : Nat} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : StepOKB s s' k) :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' pL = PortfolioHeader.read s pL ∧
    PortfolioHeader.read s' pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    PflPres s s' pL ∧ PflPres s s' pS := by
  have hm := h.weaken (W := fun _ => False)
  have hUnD := MemBelowSpOr.read_eq_of_disj qf.pfL.vd qf.pfL.vd.1 hHi (fun _ _ hF => hF) hm
  have hUnM := MemBelowSpOr.read_eq_of_disj qf.pfL.vm qf.pfL.vm.1 hHi (fun _ _ hF => hF) hm
  have ⟨hHdrL, hLegsL, hPflL, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hHi (h.weaken (W := TriWall d m pS))
  have ⟨hHdrS, hLegsS, hPflS, _⟩ := pfl_unchanged_of_memBelowSpOr qf hHi (h.weaken (W := TriWall d m pL))
  exact ⟨Dex.read_eq_of_mem_agree qf.pfL.vd hUnD, Market.read_eq_of_mem_agree qf.pfL.vm hUnM,
    hHdrL, hHdrS, hLegsL, hLegsS, hPflL, hPflS⟩

private theorem MemBelowBoundOr.quad_unchanged {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {bound : Nat} {s s' : SvmState} (hHi : bound ≤ STACK_MEM_HI.toNat)
    (h : MemBelowBoundOr bound s s' (fun _ => False)) :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' pL = PortfolioHeader.read s pL ∧
    PortfolioHeader.read s' pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    PflPres s s' pL ∧ PflPres s s' pS := by
  have hUnD : AccMemUnchanged s s' d Dex.size := fun x hx =>
    (h x (by rintro (hl | hF); exact (by have := qf.pfL.vd.1; unfold inSpan at hx; omega); exact hF)).symm
  have hUnM : AccMemUnchanged s s' m Market.size := fun x hx =>
    (h x (by rintro (hl | hF); exact (by have := qf.pfL.vm.1; unfold inSpan at hx; omega); exact hF)).symm
  have hUnL : AccMemUnchanged s s' pL PflOff.size := fun x hx =>
    (h x (by rintro (hl | hF); exact (by have := qf.pfL.vp.1; unfold inSpan at hx; omega); exact hF)).symm
  have hUnS : AccMemUnchanged s s' pS PflOff.size := fun x hx =>
    (h x (by rintro (hl | hF); exact (by have := qf.pfS.vp.1; unfold inSpan at hx; omega); exact hF)).symm
  have hHL : PortfolioHeader.read s' pL = PortfolioHeader.read s pL :=
    PortfolioHeader.read_eq_of_mem_agree (qf.pfL.leg (by decide : (0 : UInt64).toNat < 8)).vp
      (fun x hx => hUnL x (by unfold inSpan at hx ⊢; consts; omega))
  have hHS : PortfolioHeader.read s' pS = PortfolioHeader.read s pS :=
    PortfolioHeader.read_eq_of_mem_agree (qf.pfS.leg (by decide : (0 : UInt64).toNat < 8)).vp
      (fun x hx => hUnS x (by unfold inSpan at hx ⊢; consts; omega))
  have hLL : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j) := fun j hj => by
    have fj := qf.pfL.leg hj; have hPtr := legPtrAt_toNat qf.pfL hj
    exact Leg.read_eq_of_mem_agree fj.vl (fun x hx => hUnL x (by unfold inSpan at hx ⊢; consts; omega))
  have hLS : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j) := fun j hj => by
    have fj := qf.pfS.leg hj; have hPtr := legPtrAt_toNat qf.pfS hj
    exact Leg.read_eq_of_mem_agree fj.vl (fun x hx => hUnS x (by unfold inSpan at hx ⊢; consts; omega))
  refine ⟨Dex.read_eq_of_mem_agree qf.pfL.vd hUnD, Market.read_eq_of_mem_agree qf.pfL.vm hUnM, hHL, hHS, hLL, hLS,
    ⟨by rw [hHL], by rw [hHL], fun hex => by unfold PflExact at hex ⊢; rw [hHL, activeLockedSum_eq_of_unchanged hLL]; exact hex⟩,
    ⟨by rw [hHS], by rw [hHS], fun hex => by unfold PflExact at hex ⊢; rw [hHS, activeLockedSum_eq_of_unchanged hLS]; exact hex⟩⟩

private theorem mktWriteTradeStats_pres {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {oiL oiS rL rS adlL adlS : UInt64} (hL : adlL ≤ ADL_ONE) (hS : adlS ≤ ADL_ONE)
    {s s' : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do Market.set_oiLong m oiL; Market.set_oiShort m oiS;
             Market.set_rawBasisLong m rL; Market.set_rawBasisShort m rS;
             Market.set_adlLong m adlL; Market.set_adlShort m adlS) s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ MktPres (Market.read s m) (Market.read s' m) ∧
    PflPres s s' pL ∧ PflPres s s' pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    MemBelowSpOr s s' (QuadWall d m pL pS) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have f0L := qf.pfL.leg (by decide : (0 : UInt64).toNat < 8)
  have f0S := qf.pfS.leg (by decide : (0 : UInt64).toNat < 8)
  have hWM : ∀ {a b : SvmState}, MemBelowSpOr a b (inSpan m Market.size) →
      MemBelowSpOr a b (QuadWall d m pL pS) :=
    fun hm => hm.weaken (Nat.le_refl _) (fun _ h => Or.inr (Or.inl h))
  pbind' h _ s1 h1; obtain ⟨r1, w1⟩ := Market.read_after_set_oiLong _ _ _ _ f0L.vm h1; have ⟨m1, sp1, sl1⟩ := storeU64_belowSp qf.pfL.vm (by decide) h1
  pbind' h _ s2 h2; obtain ⟨r2, w2⟩ := Market.read_after_set_oiShort _ _ _ _ f0L.vm h2; have ⟨m2, sp2, sl2⟩ := storeU64_belowSp qf.pfL.vm (by decide) h2
  pbind' h _ s3 h3; obtain ⟨r3, w3⟩ := Market.read_after_set_rawBasisLong _ _ _ _ f0L.vm h3; have ⟨m3, sp3, sl3⟩ := storeU64_belowSp qf.pfL.vm (by decide) h3
  pbind' h _ s4 h4; obtain ⟨r4, w4⟩ := Market.read_after_set_rawBasisShort _ _ _ _ f0L.vm h4; have ⟨m4, sp4, sl4⟩ := storeU64_belowSp qf.pfL.vm (by decide) h4
  pbind' h _ s5 h5; obtain ⟨r5, w5⟩ := Market.read_after_set_adlLong _ _ _ _ f0L.vm h5; have ⟨m5, sp5, sl5⟩ := storeU64_belowSp qf.pfL.vm (by decide) h5
  obtain ⟨r6, w6⟩ := Market.read_after_set_adlShort _ _ _ _ f0L.vm h; have ⟨m6, sp6, sl6⟩ := storeU64_belowSp qf.pfL.vm (by decide) h
  have cL1 := Ctx.init.wM f0L (by decide) (by decide) r1 w1
  rw [cL1.rm] at r2; have cL2 := cL1.wM f0L (by decide) (by decide) r2 w2
  rw [cL2.rm] at r3; have cL3 := cL2.wM f0L (by decide) (by decide) r3 w3
  rw [cL3.rm] at r4; have cL4 := cL3.wM f0L (by decide) (by decide) r4 w4
  rw [cL4.rm] at r5; have cL5 := cL4.wM f0L (by decide) (by decide) r5 w5
  rw [cL5.rm] at r6; have cL6 := cL5.wM f0L (by decide) (by decide) r6 w6
  have hMem : MemBelowSpOr s s' (QuadWall d m pL pS) :=
    (hWM m1).trans (by rw [sp1]; exact Nat.le_refl _) ((hWM m2).trans (by rw [sp2]; exact Nat.le_refl _)
      ((hWM m3).trans (by rw [sp3]; exact Nat.le_refl _) ((hWM m4).trans (by rw [sp4]; exact Nat.le_refl _)
      ((hWM m5).trans (by rw [sp5]; exact Nat.le_refl _) (hWM m6)))))
  have hMemMkt : MemBelowSpOr s s' (inSpan m Market.size) :=
    m1.trans (by rw [sp1]; exact Nat.le_refl _) (m2.trans (by rw [sp2]; exact Nat.le_refl _)
      (m3.trans (by rw [sp3]; exact Nat.le_refl _) (m4.trans (by rw [sp4]; exact Nat.le_refl _)
      (m5.trans (by rw [sp5]; exact Nat.le_refl _) m6))))
  have ⟨_, hLegsS, hPflS, _⟩ := pfl_unchanged_of_memBelowSpOr qf hHi
    (hMemMkt.weaken (Nat.le_refl _) (fun _ hm => Or.inr (Or.inl hm)))
  have ⟨_, hLegsL, hPflL, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hHi
    (hMemMkt.weaken (Nat.le_refl _) (fun _ hm => Or.inr (Or.inl hm)))
  have hMP : MktPres (Market.read s m) (Market.read s' m) := by
    rw [cL6.rm]
    unfold MktPres mktFrozenFields MktGlobalInv; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨_, _, hmf, hDisj, hMf0, hRes⟩ => ⟨hL, hS, hmf, hDisj, hMf0, hRes⟩⟩
  exact ⟨cL6.rd, hMP, hPflL, hPflS, hLegsL, hLegsS, hMem,
    sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1)))),
    sl6.trans (sl5.trans (sl4.trans (sl3.trans (sl2.trans sl1))))⟩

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
  pbind' h oiL s01 h1; obtain ⟨_, hs01⟩ := (Market.get_oiLong_ok_iff _ _ _ _).mp h1; subst s01
  pbind' h oiS s02 h2; obtain ⟨_, hs02⟩ := (Market.get_oiShort_ok_iff _ _ _ _).mp h2; subst s02
  pbind' h rMktL s03 h3; obtain ⟨_, hs03⟩ := (Market.get_rawBasisLong_ok_iff _ _ _ _).mp h3; subst s03
  pbind' h rMktS s04 h4; obtain ⟨_, hs04⟩ := (Market.get_rawBasisShort_ok_iff _ _ _ _).mp h4; subst s04
  pbind' h _ s05 h5; obtain ⟨_, hs05⟩ := (require_ok_iff _ _ _ _ _).mp h5; subst s05
  pbind' h rLegL s06 h6; obtain ⟨_, hs06⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h6; subst s06
  pbind' h rLegS s07 h7; obtain ⟨_, hs07⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h7; subst s07
  pbind' h _ s08 h8; obtain ⟨_, hs08⟩ := (require_ok_iff _ _ _ _ _).mp h8; subst s08
  pbind' h _ s09 h9; obtain ⟨_, hs09⟩ := (require_ok_iff _ _ _ _ _).mp h9; subst s09
  pbind' h adlL' s10 hAdlL; obtain ⟨hAdlLB, hStL⟩ := deriveAdlU64_stepB (hSp.mono (by omega)) hAdlL
  pbind' h adlS' s11 hAdlS; obtain ⟨hAdlSB, hStS⟩ := deriveAdlU64_stepB (hStL.1.room_after (need := 8) (k := 8) (hSp.mono (by omega))) hAdlS
  have hSt11 := hStL.trans hStS
  have hAfterReq : ∃ s12, StepOKB s s12 32 ∧
      (do Market.set_oiLong m (oiL - qty); Market.set_oiShort m (oiS - qty)
          Market.set_rawBasisLong m (rMktL - redL); Market.set_rawBasisShort m (rMktS - redS)
          Market.set_adlLong m adlL'; Market.set_adlShort m adlS'
          debitLegRaw m pL slotL redL curSlot; debitLegRaw m pS slotS redS curSlot) s12 = .ok () s' := by
    by_cases hrp : reqPos = true
    · simp only [hrp, ↓reduceIte] at h
      have hOpt1 : ∃ sA, StepOKB s11 sA 8 ∧
          (do if rLegS - redS > 0 then
                let cap ← legCloseCap (rLegS - redS) (oiS - qty) (rMktS - redS)
                SolanaM.require (cap > 0) PErr.invalidParams
              Market.set_oiLong m (oiL - qty); Market.set_oiShort m (oiS - qty)
              Market.set_rawBasisLong m (rMktL - redL); Market.set_rawBasisShort m (rMktS - redS)
              Market.set_adlLong m adlL'; Market.set_adlShort m adlS'
              debitLegRaw m pL slotL redL curSlot; debitLegRaw m pS slotS redS curSlot) sA = .ok () s' := by
        split at h
        · pbind' h _ sA1 hCap; have hC1 := legCloseCap_stepB (hSt11.1.room_after (need := 8) (k := 8 + 8) (hSp.mono (by omega))) hCap
          pbind' h _ sA2 hRq; obtain ⟨_, hsA2⟩ := (require_ok_iff _ _ _ _ _).mp hRq; subst sA2
          exact ⟨sA1, hC1, h⟩
        · exact ⟨s11, StepOKB.refl _ _, h⟩
      obtain ⟨sA, hStA, h⟩ := hOpt1
      have hSt11A := hSt11.trans hStA
      split at h
      · pbind' h _ sB1 hCap; have hC2 := legCloseCap_stepB (hSt11A.1.room_after (need := 8) (k := (8 + 8) + 8) (hSp.mono (by omega))) hCap
        pbind' h _ sB2 hRq; obtain ⟨_, hsB2⟩ := (require_ok_iff _ _ _ _ _).mp hRq; subst sB2
        exact ⟨sB1, (hSt11A.trans hC2).mono (by omega), h⟩
      · exact ⟨sA, hSt11A.mono (by omega), h⟩
    · simp only [Bool.not_eq_true] at hrp; simp only [hrp] at h
      exact ⟨s11, hSt11.mono (by omega), h⟩
  obtain ⟨s12, hSt12, h⟩ := hAfterReq
  have hUn12 := hSt12.quad_unchanged qf hSp.2
  pbind' h _ s13 h13; pbind' h _ s14 h14; pbind' h _ s15 h15
  pbind' h _ s16 h16; pbind' h _ s17 h17; pbind' h _ s18 h18
  have hMktExpr : (do
      Market.set_oiLong m (oiL - qty)
      Market.set_oiShort m (oiS - qty)
      Market.set_rawBasisLong m (rMktL - redL)
      Market.set_rawBasisShort m (rMktS - redS)
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS') s12 = .ok () s18 :=
    (bind_ok_iff _ _ _ _ _).mpr ⟨(), s13, h13, (bind_ok_iff _ _ _ _ _).mpr ⟨(), s14, h14,
      (bind_ok_iff _ _ _ _ _).mpr ⟨(), s15, h15, (bind_ok_iff _ _ _ _ _).mpr ⟨(), s16, h16,
      (bind_ok_iff _ _ _ _ _).mpr ⟨(), s17, h17, h18⟩⟩⟩⟩⟩
  pbind' h _ s19 hDebL
  have hDebS := h
  obtain ⟨hD13, hMP13, hPL13, hPS13, hLgL13, hLgS13, hM13, sp13, sl13⟩ :=
    mktWriteTradeStats_pres qf hAdlLB hAdlSB (Nat.le_trans hSt12.1.2 hSp.2) hMktExpr
  have hSp13 : StackRoom s18 80 := by
    have hr := hSt12.1.room_after (need := 80) hSp
    unfold StackRoom at hr ⊢; rw [sp13]; exact hr
  have hActL13 : (Leg.read s18 (legPtrAt pL slotL)).active ≠ 0 := by
    rw [hLgL13 slotL hiL, hUn12.2.2.2.2.1 slotL hiL]; exact hActL
  have ⟨hD14, hMP14, hPL14, hAL14, hOL14, hML14, hSt14, sl14⟩ :=
    debitLegRaw_pres qf.pfL hiL redL curSlot hActL13 (hSp13.mono (by omega)) hDebL
  have hML14' : MemBelowSpOr s18 s19 (TriWall d m pL) :=
    hML14.weaken (Nat.le_refl _) (fun _ hm => Or.inr hm)
  have ⟨_, hLgS14, hPS14, _⟩ := pfl_unchanged_of_memBelowSpOr qf hSp13.2 hML14'
  have hSp14 : StackRoom s19 40 := hSt14.room_after (need := 40) (k := 40) (hSp13.mono (by omega))
  have hActS14 : (Leg.read s19 (legPtrAt pS slotS)).active ≠ 0 := by
    rw [hLgS14 slotS hiS, hLgS13 slotS hiS, hUn12.2.2.2.2.2.1 slotS hiS]; exact hActS
  have ⟨hD15, hMP15, hPS15, hAS15, hOS15, hMS15, hSt15, sl15⟩ :=
    debitLegRaw_pres qf.pfS hiS redS curSlot hActS14 hSp14 hDebS
  have hMS15' : MemBelowSpOr s19 s' (TriWall d m pS) :=
    hMS15.weaken (Nat.le_refl _) (fun _ hm => Or.inr hm)
  have ⟨_, hLgL15, hPL15, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hSp14.2 hMS15'
  have hM013 : MemBelowSpOr s s18 (QuadWall d m pL pS) :=
    hSt12.weaken.trans hSt12.1.2 hM13
  have hM1314 : MemBelowSpOr s18 s19 (QuadWall d m pL pS) :=
    hML14'.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadL)
  have hM1415 : MemBelowSpOr s19 s' (QuadWall d m pL pS) :=
    hMS15'.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadS)
  have hSp013 : s18.stackSp.toNat ≤ s.stackSp.toNat := by rw [sp13]; exact hSt12.1.2
  refine ⟨by rw [hD15, hD14, hD13, hUn12.1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hM12 : MktPres (Market.read s m) (Market.read s12 m) := by rw [hUn12.2.1]; exact MktPres.refl _
    exact (hM12.trans hMP13).trans (hMP14.trans hMP15)
  · exact ((hUn12.2.2.2.2.2.2.1.trans hPL13).trans hPL14).trans hPL15
  · exact ((hUn12.2.2.2.2.2.2.2.trans hPS13).trans hPS14).trans hPS15
  · rw [hLgL15 slotL hiL, hAL14, hLgL13 slotL hiL, hUn12.2.2.2.2.1 slotL hiL]
  · rw [hAS15, hLgS14 slotS hiS, hLgS13 slotS hiS, hUn12.2.2.2.2.2.1 slotS hiS]
  · exact hM013.trans hSp013 (hM1314.trans hSt14.2 hM1415)
  · exact ⟨by have := hSt12.1.1; have := hSt14.1; have := hSt15.1; rw [sp13] at *; omega,
     Nat.le_trans hSt15.2 (Nat.le_trans hSt14.2 hSp013)⟩
  · exact sl15.trans (sl14.trans (sl13.trans hSt12.2.2))

private theorem setCapital_pres {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) (cap : UInt64)
    {s s' : SvmState} (h : PortfolioHeader.set_capital pL cap s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PflPres s s' pL ∧ PflPres s s' pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    MemBelowSpOr s s' (QuadWall d m pL pS) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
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
  have hPS : PflPres s s' pS :=
    ⟨by rw [hPSHdr], by rw [hPSHdr], fun hex => by unfold PflExact at hex ⊢; rw [hPSHdr, activeLockedSum_eq_of_unchanged hLgS]; exact hex⟩
  have hm' : MemBelowSpOr s s' (QuadWall d m pL pS) :=
    m1.weaken (Nat.le_refl _) (fun _ hx => QuadWall.inSpan_to_quadL (Or.inr (Or.inr (by unfold inSpan at hx ⊢; consts; omega))))
  exact ⟨c1.rd, c1.rm, hPL, hPS, hLgL, hLgS, hm', sp1, sl1⟩

private theorem pure_ite_cont {α : Type} {c : Prop} [Decidable c]
    {f : SolanaM Unit} (hf : PureM f) {k : Unit → SolanaM α} {s s' : SvmState} {r : α}
    (h : (if c then (do let x ← f; k x) else k ()) s = .ok r s') :
    k () s = .ok r s' := by
  rcases settleFirewallLoss_ifRun h with ⟨_, ht⟩ | ⟨_, hf'⟩
  · obtain ⟨⟨⟩, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp ht
    rw [hf _ _ _ h1] at h2; exact h2
  · exact hf'

private theorem ite4_cont_exists {α : Type} {c : Prop} [Decidable c]
    {a b e t : SolanaM Unit} {k : Unit → SolanaM α} {s s' : SvmState} {r : α}
    (h : (if c then (do a; b; e; let x ← t; k x) else k ()) s = .ok r s') :
    ∃ s1 s2 s3 sMid, ((c ∧ a s = .ok () s1 ∧ b s1 = .ok () s2 ∧ e s2 = .ok () s3 ∧ t s3 = .ok () sMid) ∨
      (¬ c ∧ s1 = s ∧ s2 = s ∧ s3 = s ∧ sMid = s)) ∧ k () sMid = .ok r s' := by
  rcases settleFirewallLoss_ifRun h with ⟨hc, ht⟩ | ⟨hnc, hf'⟩
  · obtain ⟨⟨⟩, s1, ha, ht⟩ := (bind_ok_iff _ _ _ _ _).mp ht
    obtain ⟨⟨⟩, s2, hb, ht⟩ := (bind_ok_iff _ _ _ _ _).mp ht
    obtain ⟨⟨⟩, s3, he, ht⟩ := (bind_ok_iff _ _ _ _ _).mp ht
    obtain ⟨⟨⟩, sm, htc, hk⟩ := (bind_ok_iff _ _ _ _ _).mp ht
    exact ⟨s1, s2, s3, sm, Or.inl ⟨hc, ha, hb, he, htc⟩, hk⟩
  · exact ⟨s, s, s, s, Or.inr ⟨hnc, rfl, rfl, rfl, rfl⟩, hf'⟩

private theorem ite_cont_exists {α : Type} {c : Prop} [Decidable c]
    {t : SolanaM Unit} {k : Unit → SolanaM α} {s s' : SvmState} {r : α}
    (h : (if c then (do let x ← t; k x) else k ()) s = .ok r s') :
    ∃ sMid, ((c ∧ t s = .ok () sMid) ∨ (¬ c ∧ sMid = s)) ∧ k () sMid = .ok r s' := by
  rcases settleFirewallLoss_ifRun h with ⟨hc, ht⟩ | ⟨hnc, hf'⟩
  · obtain ⟨⟨⟩, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp ht
    exact ⟨s1, Or.inl ⟨hc, h1⟩, h2⟩
  · exact ⟨s, Or.inr ⟨hnc, rfl⟩, hf'⟩

private theorem ite_both_cont_exists {α : Type} {c : Prop} [Decidable c]
    {t1 t2 : SolanaM Unit} {k : Unit → SolanaM α} {s s' : SvmState} {r : α}
    (h : (if c then (do let x ← t1; k x) else (do let y ← t2; k y)) s = .ok r s') :
    ∃ sMid, ((c ∧ t1 s = .ok () sMid) ∨ (¬ c ∧ t2 s = .ok () sMid)) ∧ k () sMid = .ok r s' := by
  rcases settleFirewallLoss_ifRun h with ⟨hc, ht⟩ | ⟨hnc, hf'⟩
  · obtain ⟨⟨⟩, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp ht
    exact ⟨s1, Or.inl ⟨hc, h1⟩, h2⟩
  · obtain ⟨⟨⟩, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp hf'
    exact ⟨s1, Or.inr ⟨hnc, h1⟩, h2⟩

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
  pbind' h mktKeyPtr s01 h1; obtain ⟨hmKp, hs01⟩ := (TradeArgs.get_mktKey_ok_iff _ _ _ _).mp h1; subst s01
  pbind' h mode s02 h2; obtain ⟨hmode, hs02⟩ := (TradeArgs.get_mode_ok_iff _ _ _ _).mp h2; subst s02
  unfold TradeArgs.read at hmode; dsimp only at hmode
  pbind' h allowWideClose s03 h3; obtain ⟨haw, hs03⟩ := (TradeArgs.get_allowWideClose_ok_iff _ _ _ _).mp h3; subst s03
  pbind' h qty s04 h4; obtain ⟨hqty, hs04⟩ := (TradeArgs.get_qty_ok_iff _ _ _ _).mp h4; subst s04
  pbind' h execPrice s05 h5; obtain ⟨hep, hs05⟩ := (TradeArgs.get_execPrice_ok_iff _ _ _ _).mp h5; subst s05
  pbind' h freshCtx s06 h6; obtain ⟨hfc, hs06⟩ := (TradeArgs.get_freshCtx_ok_iff _ _ _ _).mp h6; subst s06
  pbind' h _ s07 h7; obtain ⟨_, hs07⟩ := (require_ok_iff _ _ _ _ _).mp h7; subst s07
  pbind' h st s08 h8; obtain ⟨_, hs08⟩ := (Market.get_status_ok_iff _ _ _ _).mp h8; subst s08
  pbind' h curSlot sClk hClk; obtain ⟨hCurEq, hStClk⟩ := getClockSlot_stepB (hSp.mono (by omega)) hClk
  have hUnClk := hStClk.quad_unchanged qf hSp.2
  have hSpClk : StackRoom sClk 760 := hStClk.1.room_after (need := 760) hSp
  pbind' h mid s09 h9; obtain ⟨_, hs09⟩ := (Market.get_marketId_ok_iff _ _ _ _).mp h9; subst s09
  have hCurSlot : curSlot = s.slot := hCurEq
  by_cases hm0 : (mode == 0) = true
  · simp only [hm0, ↓reduceIte] at h
    have hm0Eq : mode = 0 := beq_iff_eq.mp hm0
    pbind' h _ s10 h10; obtain ⟨_, hs10⟩ := (require_ok_iff _ _ _ _ _).mp h10; subst s10
    pbind' h _ s11 h11; have hs11 : s11 = sClk := checkOracleFresh_pure _ _ sClk () s11 h11; subst s11
    pbind' h slotL s12 hAllocL
    have ⟨hiL, hActL12, _, _, hPL12, hML12, sp12, sl12⟩ := findOrAllocLegSlot_pres qf.pfL mktKeyPtr mid hAllocL
    have hML12' : MemBelowSpOr sClk s12 (TriWall d m pL) :=
      hML12.weaken (Nat.le_refl _) (fun _ hm => Or.inr (Or.inr hm))
    have ⟨_, hLgS12, hPS12, _⟩ := pfl_unchanged_of_memBelowSpOr qf hSpClk.2 hML12'
    have hD12 := Dex.read_eq_of_mem_agree qf.pfL.vd (MemBelowSpOr.read_eq_of_disj qf.pfL.vd qf.pfL.vd.1 hSpClk.2
      (fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfL.dp) hx hm) hML12)
    have hM12 := Market.read_eq_of_mem_agree qf.pfL.vm (MemBelowSpOr.read_eq_of_disj qf.pfL.vm qf.pfL.vm.1 hSpClk.2
      (fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfL.mp) hx hm) hML12)
    have hSp12 : StackRoom s12 760 := by unfold StackRoom at hSpClk ⊢; rw [sp12]; exact hSpClk
    pbind' h slotS s13 hAllocS
    have ⟨hiS, hActS13, _, _, hPS13, hMS13, sp13, sl13⟩ := findOrAllocLegSlot_pres qf.pfS mktKeyPtr mid hAllocS
    have hMS13' : MemBelowSpOr s12 s13 (TriWall d m pS) :=
      hMS13.weaken (Nat.le_refl _) (fun _ hm => Or.inr (Or.inr hm))
    have ⟨_, hLgL13, hPL13, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hSp12.2 hMS13'
    have hD13 := Dex.read_eq_of_mem_agree qf.pfS.vd (MemBelowSpOr.read_eq_of_disj qf.pfS.vd qf.pfS.vd.1 hSp12.2
      (fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfS.dp) hx hm) hMS13)
    have hM13 := Market.read_eq_of_mem_agree qf.pfS.vm (MemBelowSpOr.read_eq_of_disj qf.pfS.vm qf.pfS.vm.1 hSp12.2
      (fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfS.mp) hx hm) hMS13)
    have hSp13 : StackRoom s13 760 := by unfold StackRoom at hSp12 ⊢; rw [sp13]; exact hSp12
    pbind' h _ s13a ha; obtain ⟨_, hsa⟩ := (Leg.get_side_ok_iff _ _ _ _).mp ha; subst s13a
    pbind' h _ s13b hb; obtain ⟨_, hsb⟩ := (Leg.get_side_ok_iff _ _ _ _).mp hb; subst s13b
    pbind' h _ s13c hc; obtain ⟨_, hsc⟩ := (require_ok_iff _ _ _ _ _).mp hc; subst s13c
    pbind' h _ s13d hd; obtain ⟨_, hsd⟩ := (require_ok_iff _ _ _ _ _).mp hd; subst s13d
    pbind' h _ s14 hSetL
    have hActL13 : (Leg.read s13 (legPtrAt pL slotL)).active ≠ 0 := by rw [hLgL13 slotL hiL]; exact hActL12
    have ⟨hDP14, hMP14, hPL14, hAL14, _, hM14, hSt14, sl14⟩ :=
      settleAndRefreshLeg_pres qf.pfL hiL curSlot hActL13 (hSp13.mono (by omega)) hSetL
    have ⟨_, hLgS14, hPS14, _⟩ := pfl_unchanged_of_memBelowSpOr qf hSp13.2 hM14
    have hSp14 : StackRoom s14 704 := hSt14.room_after (need := 704) (k := 56) (hSp13.mono (by omega))
    pbind' h _ s15 hSetS
    have hActS14 : (Leg.read s14 (legPtrAt pS slotS)).active ≠ 0 := by rw [hLgS14 slotS hiS]; exact hActS13
    have ⟨hDP15, hMP15, hPS15, hAS15, _, hM15, hSt15, sl15⟩ :=
      settleAndRefreshLeg_pres qf.pfS hiS curSlot hActS14 (hSp14.mono (by omega)) hSetS
    have ⟨_, hLgL15, hPL15, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hSp14.2 hM15
    have hSp15 : StackRoom s15 648 := hSt15.room_after (need := 648) (k := 56) (hSp14.mono (by omega))
    pbind' h _ s16 hSpr
    have ⟨hD16, hM16, hPL16, hPS16, hLL16, hLS16, hM16W, hSt16, sl16⟩ :=
      applyExecSpread_pres qf qty execPrice true (hSp15.mono (by omega)) hSpr
    have hSp16 : StackRoom s16 632 := hSt16.room_after (need := 632) (k := 16) (hSp15.mono (by omega))
    pbind' h oiL s16a h_oiL; obtain ⟨_, hs16a⟩ := (Market.get_oiLong_ok_iff _ _ _ _).mp h_oiL; subst s16a
    pbind' h oiS s16b h_oiS; obtain ⟨_, hs16b⟩ := (Market.get_oiShort_ok_iff _ _ _ _).mp h_oiS; subst s16b
    pbind' h rL s16c h_rL; obtain ⟨_, hs16c⟩ := (Market.get_rawBasisLong_ok_iff _ _ _ _).mp h_rL; subst s16c
    pbind' h rS s16d h_rS; obtain ⟨_, hs16d⟩ := (Market.get_rawBasisShort_ok_iff _ _ _ _).mp h_rS; subst s16d
    pbind' h maxOi s16e h_mo; obtain ⟨_, hs16e⟩ := (Market.get_maxOi_ok_iff _ _ _ _).mp h_mo; subst s16e
    pbind' h oiL' s16f h_oiL'; obtain ⟨_, _, _, hs16f⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h_oiL'; subst s16f
    pbind' h oiS' s16g h_oiS'; obtain ⟨_, _, _, hs16g⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h_oiS'; subst s16g
    pbind' h _ s16h h_rqOi; obtain ⟨_, hs16h⟩ := (require_ok_iff _ _ _ _ _).mp h_rqOi; subst s16h
    pbind' h markP s16i h_mp; obtain ⟨_, hs16i⟩ := (Market.get_markPrice_ok_iff _ _ _ _).mp h_mp; subst s16i
    pbind' h openNot s17 h_on; have hSt17 := (mulDiv64Ceil_stepB (hSp16.mono (by omega)) h_on).2.2
    pbind' h _ s17a h_rqOn; obtain ⟨_, hs17a⟩ := (require_ok_iff _ _ _ _ _).mp h_rqOn; subst s17a
    pbind' h rawAddL s18 h_raL; have hSt18 := postAdlRawAddU64_stepB (hSt17.1.room_after (need := 8) (k := 8) (hSp16.mono (by omega))) h_raL
    pbind' h rawAddS s19 h_raS; have hSt19 := postAdlRawAddU64_stepB ((hSt17.trans hSt18).1.room_after (need := 8) (k := 16) (hSp16.mono (by omega))) h_raS
    pbind' h rL' s19a h_rL'; obtain ⟨_, _, _, hs19a⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h_rL'; subst s19a
    pbind' h rS' s19b h_rS'; obtain ⟨_, _, _, hs19b⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h_rS'; subst s19b
    pbind' h _ s19c h_rqR; obtain ⟨_, hs19c⟩ := (require_ok_iff _ _ _ _ _).mp h_rqR; subst s19c
    pbind' h adlL' s20 h_adlL; obtain ⟨hAdlLB, hSt20⟩ := deriveAdlU64_stepB (((hSt17.trans hSt18).trans hSt19).1.room_after (need := 8) (k := 24) (hSp16.mono (by omega))) h_adlL
    pbind' h adlS' s21 h_adlS; obtain ⟨hAdlSB, hSt21⟩ := deriveAdlU64_stepB ((((hSt17.trans hSt18).trans hSt19).trans hSt20).1.room_after (need := 8) (k := 32) (hSp16.mono (by omega))) h_adlS
    pbind' h _ s21a h_lgRL; obtain ⟨_, hs21a⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h_lgRL; subst s21a
    pbind' h newRawL s21b h_nRL; obtain ⟨_, _, _, hs21b⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h_nRL; subst s21b
    pbind' h _ s21c h_lgRS; obtain ⟨_, hs21c⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h_lgRS; subst s21c
    pbind' h newRawS s21d h_nRS; obtain ⟨_, _, _, hs21d⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h_nRS; subst s21d
    pbind' h _ s22 h_ccL; have hSt22 := legCloseCap_stepB (((((hSt17.trans hSt18).trans hSt19).trans hSt20).trans hSt21).1.room_after (need := 8) (k := 40) (hSp16.mono (by omega))) h_ccL
    pbind' h _ s23 h_ccS; have hSt23 := legCloseCap_stepB ((((((hSt17.trans hSt18).trans hSt19).trans hSt20).trans hSt21).trans hSt22).1.room_after (need := 8) (k := 48) (hSp16.mono (by omega))) h_ccS
    pbind' h _ s23a h_rqCC; obtain ⟨_, hs23a⟩ := (require_ok_iff _ _ _ _ _).mp h_rqCC; subst s23a
    pbind' h _ s23b h_tfBps; obtain ⟨_, hs23b⟩ := (Market.get_tradeFeeBps_ok_iff _ _ _ _).mp h_tfBps; subst s23b
    pbind' h fee s24 h_fee
    have hSt16_23 := ((((hSt17.trans hSt18).trans hSt19).trans hSt20).trans hSt21).trans (hSt22.trans hSt23)
    have hSt24 := computeMarginReq_stepB (hSt16_23.1.room_after (need := 16) (hSp16.mono (by omega))) h_fee
    have hSt16_24 : StepOKB s16 s24 88 := (hSt16_23.trans hSt24).mono (by omega)
    have hUn16_24 := hSt16_24.quad_unchanged qf hSp16.2
    have hSp24 : StackRoom s24 544 := hSt16_24.1.room_after (need := 544) (hSp16.mono (by omega))
    have hActL24 : (Leg.read s24 (legPtrAt pL slotL)).active ≠ 0 := by
      rw [hUn16_24.2.2.2.2.1 slotL hiL, hLL16 slotL hiL, hLgL15 slotL hiL, hAL14]; exact hActL13
    have hActS24 : (Leg.read s24 (legPtrAt pS slotS)).active ≠ 0 := by
      rw [hUn16_24.2.2.2.2.2.1 slotS hiS, hLS16 slotS hiS, hAS15]; exact hActS14
    -- Fee block (`if fee > 0`)
    have hFeeBlk : ∃ s25, DexPres (Dex.read s24 d) (Dex.read s25 d) ∧
        MktPres (Market.read s24 m) (Market.read s25 m) ∧
        PflPres s24 s25 pL ∧ PflPres s24 s25 pS ∧
        (Leg.read s25 (legPtrAt pL slotL)).active ≠ 0 ∧
        (Leg.read s25 (legPtrAt pS slotS)).active ≠ 0 ∧
        MemBelowSpOr s24 s25 (QuadWall d m pL pS) ∧ s25.stackSp = s24.stackSp ∧ s25.slot = s24.slot ∧
        (do Market.set_oiLong m oiL'; Market.set_oiShort m oiS'
            Market.set_rawBasisLong m rL'; Market.set_rawBasisShort m rS'
            Market.set_adlLong m adlL'; Market.set_adlShort m adlS'
            creditLegRaw m pL slotL SIDE_LONG rawAddL curSlot
            creditLegRaw m pS slotS SIDE_SHORT rawAddS curSlot
            requirePortfolioIm pL freshCtx curSlot
            requirePortfolioIm pS freshCtx curSlot) s25 = .ok () s' := by
      rcases settleFirewallLoss_ifRun h with ⟨_, hFee⟩ | ⟨_, hNoFee⟩
      · pbind' hFee cL s24a ha; obtain ⟨_, hs24a⟩ := (PortfolioHeader.get_capital_ok_iff _ _ _ _).mp ha; subst s24a
        pbind' hFee cS s24b hb; obtain ⟨_, hs24b⟩ := (PortfolioHeader.get_capital_ok_iff _ _ _ _).mp hb; subst s24b
        pbind' hFee _ s24c hc; obtain ⟨_, hs24c⟩ := (require_ok_iff _ _ _ _ _).mp hc; subst s24c
        pbind' hFee _ s24d hd
        have ⟨hDd, hMd, hPLd, hPSd, hLLd, hLSd, hMmd, spd, sld⟩ := setCapital_pres qf (cL - fee) hd
        pbind' hFee _ s24e he
        have ⟨hDe, hMe, hPSe, hPLe, hLSe, hLLe, hMme, spe, sle⟩ := setCapital_pres qf.swap (cS - fee) he
        pbind' hFee totFee s24f hf; obtain ⟨_, _, _, hs24f⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hf; subst s24f
        pbind' hFee _ s25 hg
        have ⟨hDg, hMg, _, hLLg, hPLg, hMmg, spg, slg⟩ := creditTradeFee_pres qf.pfL totFee hg
        have ⟨_, hMgS, _, hLSg, hPSg, _, _, _⟩ := creditTradeFee_pres qf.pfS totFee hg
        have hDP24 : DexPres (Dex.read s24 d) (Dex.read s25 d) := by rw [hDe, hDd] at hDg; exact hDg
        have hMP24 : MktPres (Market.read s24 m) (Market.read s25 m) := by rw [hMe, hMd] at hMg; exact hMg
        have hM24 : MemBelowSpOr s24 s25 (QuadWall d m pL pS) :=
          hMmd.trans (by rw [spd]; exact Nat.le_refl _)
            (MemBelowSpOr.trans (hMme.weaken (Nat.le_refl _) (fun _ => QuadWall_symm)) (by rw [spe]; exact Nat.le_refl _)
              (hMmg.weaken (Nat.le_refl _) (fun _ hx => by rcases hx with h | h; exact Or.inl h; exact Or.inr (Or.inl h))))
        refine ⟨s25, hDP24, hMP24, (hPLd.trans hPLe).trans hPLg, (hPSd.trans hPSe).trans hPSg,
          ?_, ?_, hM24, spg.trans (spe.trans spd), slg.trans (sle.trans sld), hFee⟩
        · rw [hLLg slotL hiL, hLLe slotL hiL, hLLd slotL hiL]; exact hActL24
        · rw [hLSg slotS hiS, hLSe slotS hiS, hLSd slotS hiS]; exact hActS24
      · exact ⟨s24, DexPres.refl _, MktPres.refl _, PflPres.refl _ _, PflPres.refl _ _,
          hActL24, hActS24, MemBelowBoundOr.refl _ _ _, rfl, rfl, hNoFee⟩
    obtain ⟨s25, hDP25, hMP25, hPL25, hPS25, hActL25, hActS25, hM25, sp25, sl25, h⟩ := hFeeBlk
    have hSp25 : StackRoom s25 544 := by unfold StackRoom at hSp24 ⊢; rw [sp25]; exact hSp24
    pbind' h _ s26a ha1; pbind' h _ s26b ha2; pbind' h _ s26c ha3
    pbind' h _ s26d ha4; pbind' h _ s26e ha5; pbind' h _ s26 ha6
    have hMktExpr : (do
        Market.set_oiLong m oiL'
        Market.set_oiShort m oiS'
        Market.set_rawBasisLong m rL'
        Market.set_rawBasisShort m rS'
        Market.set_adlLong m adlL'
        Market.set_adlShort m adlS') s25 = .ok () s26 :=
      (bind_ok_iff _ _ _ _ _).mpr ⟨(), s26a, ha1, (bind_ok_iff _ _ _ _ _).mpr ⟨(), s26b, ha2,
        (bind_ok_iff _ _ _ _ _).mpr ⟨(), s26c, ha3, (bind_ok_iff _ _ _ _ _).mpr ⟨(), s26d, ha4,
        (bind_ok_iff _ _ _ _ _).mpr ⟨(), s26e, ha5, ha6⟩⟩⟩⟩⟩
    obtain ⟨hD26, hMP26, hPL26, hPS26, hLL26, hLS26, hM26, sp26, sl26⟩ :=
      mktWriteTradeStats_pres qf hAdlLB hAdlSB hSp25.2 hMktExpr
    have hSp26 : StackRoom s26 544 := by unfold StackRoom at hSp25 ⊢; rw [sp26]; exact hSp25
    pbind' h _ s27 hCredL
    have ⟨hD27, hMP27, hPL27, _, _, hML27, hSt27, sl27⟩ :=
      creditLegRaw_pres qf.pfL hiL SIDE_LONG rawAddL curSlot
        (by rw [hLL26 slotL hiL]; exact hActL25) (hSp26.mono (by omega)) hCredL
    have hML27' : MemBelowSpOr s26 s27 (TriWall d m pL) :=
      hML27.weaken (Nat.le_refl _) (fun _ hx => Or.inr hx)
    have ⟨_, hLS27, hPS27, _⟩ := pfl_unchanged_of_memBelowSpOr qf hSp26.2 hML27'
    have hSp27 : StackRoom s27 504 := hSt27.room_after (need := 504) (k := 40) (hSp26.mono (by omega))
    pbind' h _ s28 hCredS
    have ⟨hD28, hMP28, hPS28, _, _, hMS28, hSt28, sl28⟩ :=
      creditLegRaw_pres qf.pfS hiS SIDE_SHORT rawAddS curSlot
        (by rw [hLS27 slotS hiS, hLS26 slotS hiS]; exact hActS25) (hSp27.mono (by omega)) hCredS
    have hMS28' : MemBelowSpOr s27 s28 (TriWall d m pS) :=
      hMS28.weaken (Nat.le_refl _) (fun _ hx => Or.inr hx)
    have ⟨_, _, hPL28, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hSp27.2 hMS28'
    have hSp28 : StackRoom s28 464 := hSt28.room_after (need := 464) (k := 40) (hSp27.mono (by omega))
    pbind' h _ s29 hImL
    obtain ⟨hSt29, hImOkL29⟩ := requirePortfolioIm_stepB qf.pfL freshCtx curSlot (hSp28.mono (by omega)) hImL
    have hUn29 := hSt29.quad_unchanged qf hSp28.2
    have hSp29 : StackRoom s29 272 := hSt29.1.room_after (need := 272) (hSp28.mono (by omega))
    obtain ⟨hSt30, hImOkS⟩ := requirePortfolioIm_stepB qf.pfS freshCtx curSlot (hSp29.mono (by omega)) h
    have hUn30 := hSt30.quad_unchanged qf hSp29.2
    have hImOkL : PortImOk s' pL s.slot := by
      rw [← hCurSlot]
      exact PortImOk_of_stackOnly qf.pfL hSp29.2 hSt30.2.1 hImOkL29
    have hImOkS' : PortImOk s' pS s.slot := by rw [← hCurSlot]; exact hImOkS
    -- Chain DexPres, MktPres, PflPres, MemBelowSpOr, StackStep, slot
    have hDP0_13 : DexPres (Dex.read s d) (Dex.read s13 d) := by
      rw [hD13, hD12, hUnClk.1]; exact DexPres.refl _
    have hDP15_24 : DexPres (Dex.read s15 d) (Dex.read s24 d) := by
      rw [hUn16_24.1, hD16]; exact DexPres.refl _
    have hDP25_28 : DexPres (Dex.read s25 d) (Dex.read s' d) := by
      rw [hUn30.1, hUn29.1, hD28, hD27, hD26]; exact DexPres.refl _
    have hMP0_13 : MktPres (Market.read s m) (Market.read s13 m) := by
      rw [hM13, hM12, hUnClk.2.1]; exact MktPres.refl _
    have hMP15_24 : MktPres (Market.read s15 m) (Market.read s24 m) := by
      rw [hUn16_24.2.1, hM16]; exact MktPres.refl _
    have hMP28_30 : MktPres (Market.read s28 m) (Market.read s' m) := by
      rw [hUn30.2.1, hUn29.2.1]; exact MktPres.refl _
    have hPL_all : PflPres s s' pL :=
      ((((((((hUnClk.2.2.2.2.2.2.1.trans hPL12).trans hPL13).trans hPL14).trans hPL15).trans
        hPL16).trans hUn16_24.2.2.2.2.2.2.1).trans hPL25).trans
        ((hPL26.trans hPL27).trans hPL28)).trans (hUn29.2.2.2.2.2.2.1.trans hUn30.2.2.2.2.2.2.1)
    have hPS_all : PflPres s s' pS :=
      ((((((((hUnClk.2.2.2.2.2.2.2.trans hPS12).trans hPS13).trans hPS14).trans hPS15).trans
        hPS16).trans hUn16_24.2.2.2.2.2.2.2).trans hPS25).trans
        ((hPS26.trans hPS27).trans hPS28)).trans (hUn29.2.2.2.2.2.2.2.trans hUn30.2.2.2.2.2.2.2)
    have hMW12 : MemBelowSpOr sClk s12 (QuadWall d m pL pS) :=
      hML12'.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadL)
    have hMW13 : MemBelowSpOr s12 s13 (QuadWall d m pL pS) :=
      hMS13'.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadS)
    have hMW14 : MemBelowSpOr s13 s14 (QuadWall d m pL pS) :=
      hM14.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadL)
    have hMW15 : MemBelowSpOr s14 s15 (QuadWall d m pL pS) :=
      hM15.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadS)
    have hMW27 : MemBelowSpOr s26 s27 (QuadWall d m pL pS) :=
      hML27'.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadL)
    have hMW28 : MemBelowSpOr s27 s28 (QuadWall d m pL pS) :=
      hMS28'.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadS)
    have hMemTot : MemBelowSpOr s s' (QuadWall d m pL pS) :=
      hStClk.weaken.trans hStClk.1.2
        (hMW12.trans (by rw [sp12]; exact Nat.le_refl _)
        (hMW13.trans (by rw [sp13]; exact Nat.le_refl _)
        (hMW14.trans hSt14.2
        (hMW15.trans hSt15.2
        (hM16W.trans hSt16.2
        (hSt16_24.weaken.trans hSt16_24.1.2
        (hM25.trans (by rw [sp25]; exact Nat.le_refl _)
        (hM26.trans (by rw [sp26]; exact Nat.le_refl _)
        (hMW27.trans hSt27.2
        (hMW28.trans hSt28.2
        (hSt29.weaken.trans hSt29.1.2 hSt30.weaken)))))))))))
    have hStTot : StackStep s s' 800 :=
      ⟨by have := hStClk.1.1; have := hSt14.1; have := hSt15.1; have := hSt16.1
          have := hSt16_24.1.1; have := hSt27.1; have := hSt28.1; have := hSt29.1.1; have := hSt30.1.1
          rw [sp12] at *; rw [sp13] at *; rw [sp25] at *; rw [sp26] at *; omega,
       by have := hStClk.1.2; have := hSt14.2; have := hSt15.2; have := hSt16.2
          have := hSt16_24.1.2; have := hSt27.2; have := hSt28.2; have := hSt29.1.2; have := hSt30.1.2
          rw [sp12] at *; rw [sp13] at *; rw [sp25] at *; rw [sp26] at *; omega⟩
    have hSlTot : s'.slot = s.slot :=
      hSt30.2.2.trans (hSt29.2.2.trans (sl28.trans (sl27.trans (sl26.trans (sl25.trans
        (hSt16_24.2.2.trans (sl16.trans (sl15.trans (sl14.trans (sl13.trans (sl12.trans hStClk.2.2)))))))))))
    exact ⟨((hDP0_13.trans hDP14).trans (hDP15.trans hDP15_24)).trans (hDP25.trans hDP25_28),
      ((hMP0_13.trans hMP14).trans (hMP15.trans hMP15_24)).trans ((hMP25.trans hMP26).trans ((hMP27.trans hMP28).trans hMP28_30)),
      hPL_all, hPS_all, hMemTot, hStTot, hSlTot,
      fun _ => ⟨hImOkL, hImOkS'⟩, fun hm => by rw [← hmode, hm0Eq] at hm; rcases hm with h2 | h3 <;> cases h2 <;> cases h3⟩
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h
    have hm0Ne : mode ≠ 0 := fun he => hm0 (beq_iff_eq.mpr he)
    by_cases hm1 : (mode == 1) = true
    · simp only [hm1, ↓reduceIte] at h
      have hm1Eq : mode = 1 := beq_iff_eq.mp hm1
      pbind' h _ s10 h10; obtain ⟨_, hs10⟩ := (require_ok_iff _ _ _ _ _).mp h10; subst s10
      pbind' h slotL s11 hFL; obtain ⟨hs11, hResL⟩ := findLegLoop_spec pL mid 0 slotL sClk s11 hFL; subst s11
      pbind' h slotS s12 hFS; obtain ⟨hs12, hResS⟩ := findLegLoop_spec pS mid 0 slotS sClk s12 hFS; subst s12
      pbind' h _ s12a ha; obtain ⟨hSlotLt, hs12a⟩ := (require_ok_iff _ _ _ _ _).mp ha
      have hBothLt : slotL < MAX_LEGS ∧ slotS < MAX_LEGS := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hSlotLt
      subst s12a
      have hiL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hBothLt.1
      have hiS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hBothLt.2
      have hActL10 : (Leg.read sClk (legPtrAt pL slotL)).active ≠ 0 := by
        rcases hResL with ⟨_, _, hM, _⟩ | ⟨hMax, _⟩
        · exact hM.1
        · rw [hMax] at hBothLt; exact absurd hBothLt.1 (by decide)
      have hActS10 : (Leg.read sClk (legPtrAt pS slotS)).active ≠ 0 := by
        rcases hResS with ⟨_, _, hM, _⟩ | ⟨hMax, _⟩
        · exact hM.1
        · rw [hMax] at hBothLt; exact absurd hBothLt.2 (by decide)
      pbind' h _ s12b hb; obtain ⟨_, hs12b⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hb; subst s12b
      pbind' h _ s12c hc; obtain ⟨_, hs12c⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hc; subst s12c
      pbind' h _ s12d hd; obtain ⟨_, hs12d⟩ := (Leg.get_side_ok_iff _ _ _ _).mp hd; subst s12d
      pbind' h _ s12e he; obtain ⟨_, hs12e⟩ := (Leg.get_side_ok_iff _ _ _ _).mp he; subst s12e
      pbind' h _ s12f hf; obtain ⟨_, hs12f⟩ := (require_ok_iff _ _ _ _ _).mp hf; subst s12f
      pbind' h _ s13 hSetL
      have ⟨hDP13, hMP13, hPL13, hAL13, _, hM13, hSt13, sl13⟩ :=
        settleAndRefreshLeg_pres qf.pfL hiL curSlot hActL10 (hSpClk.mono (by omega)) hSetL
      have ⟨_, hLgS13, hPS13, _⟩ := pfl_unchanged_of_memBelowSpOr qf hSpClk.2 hM13
      have hSp13 : StackRoom s13 704 := hSt13.room_after (need := 704) (k := 56) (hSpClk.mono (by omega))
      pbind' h _ s14 hSetS
      have hActS13 : (Leg.read s13 (legPtrAt pS slotS)).active ≠ 0 := by rw [hLgS13 slotS hiS]; exact hActS10
      have ⟨hDP14, hMP14, hPS14, hAS14, _, hM14, hSt14, sl14⟩ :=
        settleAndRefreshLeg_pres qf.pfS hiS curSlot hActS13 (hSp13.mono (by omega)) hSetS
      have ⟨_, hLgL14, hPL14, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hSp13.2 hM14
      have hSp14 : StackRoom s14 648 := hSt14.room_after (need := 648) (k := 56) (hSp13.mono (by omega))
      pbind' h oiL s14a h_oiL; obtain ⟨_, hs14a⟩ := (Market.get_oiLong_ok_iff _ _ _ _).mp h_oiL; subst s14a
      pbind' h oiS s14b h_oiS; obtain ⟨_, hs14b⟩ := (Market.get_oiShort_ok_iff _ _ _ _).mp h_oiS; subst s14b
      pbind' h rLegL s14c h_rLL; obtain ⟨_, hs14c⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h_rLL; subst s14c
      pbind' h rLegS s14d h_rLS; obtain ⟨_, hs14d⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h_rLS; subst s14d
      pbind' h rMktL s14e h_rML; obtain ⟨_, hs14e⟩ := (Market.get_rawBasisLong_ok_iff _ _ _ _).mp h_rML; subst s14e
      pbind' h rMktS s14f h_rMS; obtain ⟨_, hs14f⟩ := (Market.get_rawBasisShort_ok_iff _ _ _ _).mp h_rMS; subst s14f
      pbind' h redL s15 h_redL; have hSt15 := sideCapAndRedU64_stepB (hSp14.mono (by omega)) h_redL
      pbind' h redS s16 h_redS; have hSt16 := sideCapAndRedU64_stepB (hSt15.1.room_after (need := 16) (k := 16) (hSp14.mono (by omega))) h_redS
      have hSt14_16 := hSt15.trans hSt16
      have hUn14_16 := hSt14_16.quad_unchanged qf hSp14.2
      have hSp16 : StackRoom s16 616 := hSt14_16.1.room_after (need := 616) (k := 32) (hSp14.mono (by omega))
      pbind' h _ s17 hRed
      have hActL16 : (Leg.read s16 (legPtrAt pL slotL)).active ≠ 0 := by
        rw [hUn14_16.2.2.2.2.1 slotL hiL, hLgL14 slotL hiL, hAL13]; exact hActL10
      have hActS16 : (Leg.read s16 (legPtrAt pS slotS)).active ≠ 0 := by
        rw [hUn14_16.2.2.2.2.2.1 slotS hiS, hAS14]; exact hActS13
      have ⟨hD17, hMP17, hPL17, hPS17, _, _, hM17, hSt17, sl17⟩ :=
        bilateralReduceCore_pres qf hiL hiS qty redL redS curSlot true hActL16 hActS16 (hSp16.mono (by omega)) hRed
      have hSp17 : StackRoom s17 504 := hSt17.room_after (need := 504) (k := 112) (hSp16.mono (by omega))
      pbind' h _ s18 hSpr
      have ⟨hD18, hM18, hPS18, hPL18, _, _, hM18W, hSt18, sl18⟩ :=
        applyExecSpread_pres qf.swap qty execPrice (allowWideClose == 0) (hSp17.mono (by omega)) hSpr
      have hSp18 : StackRoom s18 488 := hSt18.room_after (need := 488) (k := 16) (hSp17.mono (by omega))
      pbind' h markP s18a h_mp; obtain ⟨_, hs18a⟩ := (Market.get_markPrice_ok_iff _ _ _ _).mp h_mp; subst s18a
      have hFreeBoth : ∀ (s19 : SvmState), StepOKB s18 s19 192 →
          (do freeLegIfEmpty pL slotL; freeLegIfEmpty pS slotS) s19 = .ok () s' →
          DexPres (Dex.read s d) (Dex.read s' d) ∧
          MktPres (Market.read s m) (Market.read s' m) ∧
          PflPres s s' pL ∧ PflPres s s' pS ∧
          MemBelowSpOr s s' (QuadWall d m pL pS) ∧
          StackStep s s' 800 ∧ s'.slot = s.slot ∧
          (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' pL s.slot ∧ PortImOk s' pS s.slot) ∧
          ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) →
            PortImOk s' pS s.slot) := by
        intro s19 hStep19 hfBoth
        have hUn19 := hStep19.quad_unchanged qf hSp18.2
        have hSp19 : StackRoom s19 296 := hStep19.1.room_after (need := 296) (hSp18.mono (by omega))
        pbind' hfBoth _ s20 hFreeL
        have ⟨hD20, hM20, _, _, hPL20, hML20, sp20, sl20⟩ := freeLegIfEmpty_pres qf.pfL hiL hFreeL
        have hML20' : MemBelowSpOr s19 s20 (TriWall d m pL) := hML20.weaken (Nat.le_refl _) (fun _ hx => Or.inr (Or.inr hx))
        have ⟨_, _, hPS20, _⟩ := pfl_unchanged_of_memBelowSpOr qf hSp19.2 hML20'
        have ⟨hD21, hM21, _, _, hPS21, hMS21, sp21, sl21⟩ := freeLegIfEmpty_pres qf.pfS hiS hfBoth
        have hMS21' : MemBelowSpOr s20 s' (TriWall d m pS) := hMS21.weaken (Nat.le_refl _) (fun _ hx => Or.inr (Or.inr hx))
        have ⟨_, _, hPL21, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap (by unfold StackRoom at hSp19; rw [sp20]; exact hSp19.2) hMS21'
        have hDP0_12 : DexPres (Dex.read s d) (Dex.read sClk d) := by rw [hUnClk.1]; exact DexPres.refl _
        have hDP14_19 : DexPres (Dex.read s14 d) (Dex.read s' d) := by
          rw [hD21, hD20, hUn19.1, hD18, hD17, hUn14_16.1]; exact DexPres.refl _
        have hMP0_12 : MktPres (Market.read s m) (Market.read sClk m) := by rw [hUnClk.2.1]; exact MktPres.refl _
        have hMP14_16 : MktPres (Market.read s14 m) (Market.read s16 m) := by rw [hUn14_16.2.1]; exact MktPres.refl _
        have hMP17_21 : MktPres (Market.read s17 m) (Market.read s' m) := by rw [hM21, hM20, hUn19.2.1, hM18]; exact MktPres.refl _
        have hPL_all : PflPres s s' pL :=
          (((((hUnClk.2.2.2.2.2.2.1.trans hPL13).trans hPL14).trans hUn14_16.2.2.2.2.2.2.1).trans
            (hPL17.trans hPL18)).trans hUn19.2.2.2.2.2.2.1).trans (hPL20.trans hPL21)
        have hPS_all : PflPres s s' pS :=
          (((((hUnClk.2.2.2.2.2.2.2.trans hPS13).trans hPS14).trans hUn14_16.2.2.2.2.2.2.2).trans
            (hPS17.trans hPS18)).trans hUn19.2.2.2.2.2.2.2).trans (hPS20.trans hPS21)
        have hMemTot : MemBelowSpOr s s' (QuadWall d m pL pS) :=
          MemBelowSpOr.trans hStClk.weaken hStClk.1.2
            (MemBelowSpOr.trans (hM13.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadL)) hSt13.2
            (MemBelowSpOr.trans (hM14.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadS)) hSt14.2
            (MemBelowSpOr.trans hSt14_16.weaken hSt14_16.1.2
            (MemBelowSpOr.trans hM17 hSt17.2
            (MemBelowSpOr.trans (hM18W.weaken (Nat.le_refl _) (fun _ => QuadWall_symm)) hSt18.2
            (MemBelowSpOr.trans hStep19.weaken hStep19.1.2
            (MemBelowSpOr.trans (hML20'.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadL))
              (by rw [sp20]; exact Nat.le_refl _)
              (hMS21'.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadS)))))))))
        have hStTot : StackStep s s' 800 :=
          ⟨by have := hStClk.1.1; have := hSt13.1; have := hSt14.1; have := hSt14_16.1.1
              have := hSt17.1; have := hSt18.1; have := hStep19.1.1
              rw [sp21, sp20]; omega,
           by have := hStClk.1.2; have := hSt13.2; have := hSt14.2; have := hSt14_16.1.2
              have := hSt17.2; have := hSt18.2; have := hStep19.1.2
              rw [sp21, sp20]; omega⟩
        have hSlTot : s'.slot = s.slot :=
          sl21.trans (sl20.trans (hStep19.2.2.trans (sl18.trans (sl17.trans (hSt14_16.2.2.trans (sl14.trans (sl13.trans hStClk.2.2)))))))
        refine ⟨(hDP0_12.trans hDP13).trans (hDP14.trans hDP14_19),
          (hMP0_12.trans hMP13).trans ((hMP14.trans hMP14_16).trans (hMP17.trans hMP17_21)),
          hPL_all, hPS_all, hMemTot, hStTot, hSlTot, ?_, ?_⟩
        · intro hm; rw [← hmode, hm1Eq] at hm; cases hm
        · intro hm; rw [← hmode, hm1Eq] at hm; rcases hm with h2 | h3 <;> cases h2 <;> cases h3
      rcases settleFirewallLoss_ifRun h with ⟨_, hIm⟩ | ⟨_, hNoIm⟩
      · rcases settleFirewallLoss_ifRun hIm with ⟨_, hS⟩ | ⟨_, hL⟩
        · pbind' hS _ s19 hImS
          exact hFreeBoth s19 (requirePortfolioIm_stepB qf.pfS freshCtx curSlot (hSp18.mono (by omega)) hImS).1 hS
        · pbind' hL _ s19 hImL
          exact hFreeBoth s19 (requirePortfolioIm_stepB qf.pfL freshCtx curSlot (hSp18.mono (by omega)) hImL).1 hL
      · exact hFreeBoth s18 (StepOKB.refl _ _) hNoIm
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
      have hm1Ne : mode ≠ 1 := fun he => hm1 (beq_iff_eq.mpr he)
      by_cases hm23 : (mode == 2 || mode == 3) = true
      · simp only [hm23, ↓reduceIte] at h
        pbind' h _ s10 h10; obtain ⟨_, hs10⟩ := (require_ok_iff _ _ _ _ _).mp h10; subst s10
        replace h := pure_ite_cont (checkOracleFresh_pure m curSlot) h
        pbind' h oiSide s11a h_oi; obtain ⟨_, hs11a⟩ := (loadU64_ok_iff _ _ _ _ _).mp h_oi; subst s11a
        pbind' h rMktSide s11b h_rM; obtain ⟨_, hs11b⟩ := (loadU64_ok_iff _ _ _ _ _).mp h_rM; subst s11b
        pbind' h _ s11c h_rq1; obtain ⟨_, hs11c⟩ := (require_ok_iff _ _ _ _ _).mp h_rq1; subst s11c
        pbind' h slotSell s12a hFL; obtain ⟨hs12a, hResSell⟩ := findLegLoop_spec pL mid 0 slotSell sClk s12a hFL; subst s12a
        pbind' h _ s12b h_rqSL; obtain ⟨hSLt, hs12b⟩ := (require_ok_iff _ _ _ _ _).mp h_rqSL; subst s12b
        have hiSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSLt)
        have hActSell10 : (Leg.read sClk (legPtrAt pL slotSell)).active ≠ 0 := by
          rcases hResSell with ⟨_, _, hM, _⟩ | ⟨hMax, _⟩
          · exact hM.1
          · rw [hMax] at hSLt; exact absurd (of_decide_eq_true hSLt) (by decide)
        pbind' h _ s12c hc; obtain ⟨_, hs12c⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hc; subst s12c
        pbind' h _ s12d hd; obtain ⟨_, hs12d⟩ := (Leg.get_side_ok_iff _ _ _ _).mp hd; subst s12d
        pbind' h _ s12e he; obtain ⟨_, hs12e⟩ := (require_ok_iff _ _ _ _ _).mp he; subst s12e
        pbind' h slotBuy s13 hAllocBuy
        have ⟨hiBuy, hActBuy13, _, _, hPS13, hMS13, sp13, sl13⟩ := findOrAllocLegSlot_pres qf.pfS mktKeyPtr mid hAllocBuy
        have hMS13' : MemBelowSpOr sClk s13 (TriWall d m pS) := hMS13.weaken (Nat.le_refl _) (fun _ hx => Or.inr (Or.inr hx))
        have hD13 := Dex.read_eq_of_mem_agree qf.pfS.vd (MemBelowSpOr.read_eq_of_disj qf.pfS.vd qf.pfS.vd.1 hSpClk.2
          (fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfS.dp) hx hm) hMS13)
        have hM13 := Market.read_eq_of_mem_agree qf.pfS.vm (MemBelowSpOr.read_eq_of_disj qf.pfS.vm qf.pfS.vm.1 hSpClk.2
          (fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfS.mp) hx hm) hMS13)
        have ⟨_, hLgL13, hPL13, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hSpClk.2 hMS13'
        have hSp13 : StackRoom s13 760 := by unfold StackRoom at hSpClk ⊢; rw [sp13]; exact hSpClk
        pbind' h _ s13a ha; obtain ⟨_, hs13a⟩ := (Leg.get_side_ok_iff _ _ _ _).mp ha; subst s13a
        pbind' h _ s13b hb; obtain ⟨_, hs13b⟩ := (require_ok_iff _ _ _ _ _).mp hb; subst s13b
        pbind' h _ s14 hSetL
        have hActSell13 : (Leg.read s13 (legPtrAt pL slotSell)).active ≠ 0 := by rw [hLgL13 slotSell hiSell]; exact hActSell10
        have ⟨hDP14, hMP14, hPL14, hAL14, _, hM14, hSt14, sl14⟩ :=
          settleAndRefreshLeg_pres qf.pfL hiSell curSlot hActSell13 (hSp13.mono (by omega)) hSetL
        have ⟨_, hLgS14, hPS14, _⟩ := pfl_unchanged_of_memBelowSpOr qf hSp13.2 hM14
        have hSp14 : StackRoom s14 704 := hSt14.room_after (need := 704) (k := 56) (hSp13.mono (by omega))
        pbind' h _ s15 hSetS
        have hActBuy14 : (Leg.read s14 (legPtrAt pS slotBuy)).active ≠ 0 := by rw [hLgS14 slotBuy hiBuy]; exact hActBuy13
        have ⟨hDP15, hMP15, hPS15, hAS15, _, hM15, hSt15, sl15⟩ :=
          settleAndRefreshLeg_pres qf.pfS hiBuy curSlot hActBuy14 (hSp14.mono (by omega)) hSetS
        have ⟨_, hLgL15, hPL15, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hSp14.2 hM15
        have hSp15 : StackRoom s15 648 := hSt15.room_after (need := 648) (k := 56) (hSp14.mono (by omega))
        pbind' h rSell s15a h_rSell; obtain ⟨_, hs15a⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h_rSell; subst s15a
        pbind' h rawXfer s16 h_rawXfer; have hSt16 := sideCapAndRedU64_stepB (hSp15.mono (by omega)) h_rawXfer
        have hAfterCap : ∀ s17 : SvmState, StepOKB s16 s17 8 →
            (do
              debitLegRaw m pL slotSell rawXfer curSlot
              if (mode == 2) = true then applyExecSpread m pS pL qty execPrice
              else applyExecSpread m pL pS qty execPrice
              let markP ← Market.get_markPrice m
              let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
              if fee > 0 then do
                let cBuy ← PortfolioHeader.get_capital pS
                SolanaM.require (cBuy >= fee) PErr.insufficientFunds
                PortfolioHeader.set_capital pS (cBuy - fee)
                creditTradeFee d m fee
              let targetSide := if (mode == 2) = true then SIDE_LONG else SIDE_SHORT
              creditLegRaw m pS slotBuy targetSide rawXfer curSlot
              requirePortfolioIm pS freshCtx curSlot
              if (execPrice != 0 && execPrice != markP) = true then
                if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then
                  requirePortfolioIm pL freshCtx curSlot
              freeLegIfEmpty pL slotSell) s17 = .ok () s' →
            DexPres (Dex.read s d) (Dex.read s' d) ∧
            MktPres (Market.read s m) (Market.read s' m) ∧
            PflPres s s' pL ∧ PflPres s s' pS ∧
            MemBelowSpOr s s' (QuadWall d m pL pS) ∧
            StackStep s s' 800 ∧ s'.slot = s.slot ∧
            (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' pL s.slot ∧ PortImOk s' pS s.slot) ∧
            ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) →
              PortImOk s' pS s.slot) := by
          intro s17 hSt17 h
          have hSt15_17 : StepOKB s15 s17 24 := hSt16.trans hSt17
          have hUn15_17 := hSt15_17.quad_unchanged qf hSp15.2
          have hSp17 : StackRoom s17 624 := hSt15_17.1.room_after (need := 624) (k := 24) (hSp15.mono (by omega))
          pbind' h _ s18 hDebL
          have hActSell17 : (Leg.read s17 (legPtrAt pL slotSell)).active ≠ 0 := by
            rw [hUn15_17.2.2.2.2.1 slotSell hiSell, hLgL15 slotSell hiSell, hAL14]; exact hActSell13
          have ⟨hD18, hMP18, hPL18, _, _, hML18, hSt18, sl18⟩ :=
            debitLegRaw_pres qf.pfL hiSell rawXfer curSlot hActSell17 (hSp17.mono (by omega)) hDebL
          have hML18' : MemBelowSpOr s17 s18 (TriWall d m pL) := hML18.weaken (Nat.le_refl _) (fun _ hx => Or.inr hx)
          have ⟨_, hLgS18, hPS18, _⟩ := pfl_unchanged_of_memBelowSpOr qf hSp17.2 hML18'
          have hSp18 : StackRoom s18 584 := hSt18.room_after (need := 584) (k := 40) (hSp17.mono (by omega))
          obtain ⟨s19, hSpr, h⟩ := ite_both_cont_exists h
          dsimp only at h
          have ⟨hD19, hM19, hPL19, hPS19, hLL19, hLS19, hM19W, hSt19, sl19⟩ :
              Dex.read s19 d = Dex.read s18 d ∧ Market.read s19 m = Market.read s18 m ∧
              PflPres s18 s19 pL ∧ PflPres s18 s19 pS ∧
              (∀ j : UInt64, j.toNat < 8 → Leg.read s19 (legPtrAt pL j) = Leg.read s18 (legPtrAt pL j)) ∧
              (∀ j : UInt64, j.toNat < 8 → Leg.read s19 (legPtrAt pS j) = Leg.read s18 (legPtrAt pS j)) ∧
              MemBelowSpOr s18 s19 (QuadWall d m pL pS) ∧ StackStep s18 s19 16 ∧ s19.slot = s18.slot := by
            rcases hSpr with ⟨_, hSp2⟩ | ⟨_, hSp3⟩
            · have ⟨hD, hM, hPS, hPL, hLS, hLL, hMW, hSt, sl⟩ := applyExecSpread_pres qf.swap qty execPrice true (hSp18.mono (by omega)) hSp2
              exact ⟨hD, hM, hPL, hPS, hLL, hLS, hMW.weaken (Nat.le_refl _) (fun _ => QuadWall_symm), hSt, sl⟩
            · exact applyExecSpread_pres qf qty execPrice true (hSp18.mono (by omega)) hSp3
          have hSp19 : StackRoom s19 568 := hSt19.room_after (need := 568) (k := 16) (hSp18.mono (by omega))
          pbind' h markP s19a h_mp; obtain ⟨_, hs19a⟩ := (Market.get_markPrice_ok_iff _ _ _ _).mp h_mp; subst s19a
          pbind' h _ s19b h_tf; obtain ⟨_, hs19b⟩ := (Market.get_tradeFeeBps_ok_iff _ _ _ _).mp h_tf; subst s19b
          pbind' h fee s20 h_fee
          have hSt20 := computeMarginReq_stepB (hSp19.mono (by omega)) h_fee
          have hUn20 := hSt20.quad_unchanged qf hSp19.2
          have hSp20 : StackRoom s20 552 := hSt20.1.room_after (need := 552) (k := 16) (hSp19.mono (by omega))
          have hActBuy20 : (Leg.read s20 (legPtrAt pS slotBuy)).active ≠ 0 := by
            rw [hUn20.2.2.2.2.2.1 slotBuy hiBuy, hLS19 slotBuy hiBuy, hLgS18 slotBuy hiBuy,
                hUn15_17.2.2.2.2.2.1 slotBuy hiBuy, hAS15]
            exact hActBuy14
          have hAfterFee : ∀ s21 : SvmState,
              DexPres (Dex.read s20 d) (Dex.read s21 d) → MktPres (Market.read s20 m) (Market.read s21 m) →
              PflPres s20 s21 pL → PflPres s20 s21 pS →
              (∀ j : UInt64, j.toNat < 8 → Leg.read s21 (legPtrAt pS j) = Leg.read s20 (legPtrAt pS j)) →
              MemBelowSpOr s20 s21 (QuadWall d m pL pS) → s21.stackSp = s20.stackSp → s21.slot = s20.slot →
              (do
                let targetSide := if (mode == 2) = true then SIDE_LONG else SIDE_SHORT
                creditLegRaw m pS slotBuy targetSide rawXfer curSlot
                requirePortfolioIm pS freshCtx curSlot
                if (execPrice != 0 && execPrice != markP) = true then
                  if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then
                    requirePortfolioIm pL freshCtx curSlot
                freeLegIfEmpty pL slotSell) s21 = .ok () s' →
              DexPres (Dex.read s d) (Dex.read s' d) ∧
              MktPres (Market.read s m) (Market.read s' m) ∧
              PflPres s s' pL ∧ PflPres s s' pS ∧
              MemBelowSpOr s s' (QuadWall d m pL pS) ∧
              StackStep s s' 800 ∧ s'.slot = s.slot ∧
              (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' pL s.slot ∧ PortImOk s' pS s.slot) ∧
              ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) →
                PortImOk s' pS s.slot) := by
            intro s21 hDP21 hMP21 hPL21 hPS21 hLS21 hMF21 sp21 sl21 h
            have hSp21 : StackRoom s21 552 := by unfold StackRoom at hSp20 ⊢; rw [sp21]; exact hSp20
            pbind' h _ s22 hCredS
            have ⟨hD22, hMP22, hPS22, _, _, hMS22, hSt22, sl22⟩ :=
              creditLegRaw_pres qf.pfS hiBuy (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer curSlot
                (by rw [hLS21 slotBuy hiBuy]; exact hActBuy20) (hSp21.mono (by omega)) hCredS
            have hMS22' : MemBelowSpOr s21 s22 (TriWall d m pS) := hMS22.weaken (Nat.le_refl _) (fun _ hx => Or.inr hx)
            have ⟨_, _, hPL22, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hSp21.2 hMS22'
            have hSp22 : StackRoom s22 512 := hSt22.room_after (need := 512) (k := 40) (hSp21.mono (by omega))
            pbind' h _ s23 hImBuy
            obtain ⟨hSt23, hImOkS23⟩ := requirePortfolioIm_stepB qf.pfS freshCtx curSlot (hSp22.mono (by omega)) hImBuy
            have hUn23 := hSt23.quad_unchanged qf hSp22.2
            have hSp23 : StackRoom s23 320 := hSt23.1.room_after (need := 320) (k := 192) (hSp22.mono (by omega))
            have hFreeTail : ∀ s24 : SvmState, StepOKB s23 s24 192 →
                freeLegIfEmpty pL slotSell s24 = .ok () s' →
                DexPres (Dex.read s d) (Dex.read s' d) ∧
                MktPres (Market.read s m) (Market.read s' m) ∧
                PflPres s s' pL ∧ PflPres s s' pS ∧
                MemBelowSpOr s s' (QuadWall d m pL pS) ∧
                StackStep s s' 800 ∧ s'.slot = s.slot ∧
                (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' pL s.slot ∧ PortImOk s' pS s.slot) ∧
                ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) →
                  PortImOk s' pS s.slot) := by
              intro s24 hSt24 hFreeS
              have hUn24 := hSt24.quad_unchanged qf hSp23.2
              have hImOkS24 : PortImOk s24 pS curSlot := PortImOk_of_stackOnly qf.pfS hSp23.2 hSt24.2.1 hImOkS23
              have hSp24 : StackRoom s24 128 := hSt24.1.room_after (need := 128) (k := 192) (hSp23.mono (by omega))
              have ⟨hD25, hM25, _, _, hPL25, hML25, sp25, sl25⟩ := freeLegIfEmpty_pres qf.pfL hiSell hFreeS
              have hML25' : MemBelowSpOr s24 s' (TriWall d m pL) := hML25.weaken (Nat.le_refl _) (fun _ hx => Or.inr (Or.inr hx))
              have ⟨_, _, hPS25, hImTransport⟩ := pfl_unchanged_of_memBelowSpOr qf hSp24.2 hML25'
              have hImOkS' : PortImOk s' pS s.slot := by rw [← hCurSlot]; exact hImTransport curSlot hImOkS24
              have hDP0_13 : DexPres (Dex.read s d) (Dex.read s13 d) := by rw [hD13, hUnClk.1]; exact DexPres.refl _
              have hDP15_20 : DexPres (Dex.read s15 d) (Dex.read s20 d) := by rw [hUn20.1, hD19, hD18, hUn15_17.1]; exact DexPres.refl _
              have hDP21_25 : DexPres (Dex.read s21 d) (Dex.read s' d) := by rw [hD25, hUn24.1, hUn23.1, hD22]; exact DexPres.refl _
              have hMP0_13 : MktPres (Market.read s m) (Market.read s13 m) := by rw [hM13, hUnClk.2.1]; exact MktPres.refl _
              have hMP15_17 : MktPres (Market.read s15 m) (Market.read s17 m) := by rw [hUn15_17.2.1]; exact MktPres.refl _
              have hMP18_20 : MktPres (Market.read s18 m) (Market.read s20 m) := by rw [hUn20.2.1, hM19]; exact MktPres.refl _
              have hMP22_25 : MktPres (Market.read s22 m) (Market.read s' m) := by rw [hM25, hUn24.2.1, hUn23.2.1]; exact MktPres.refl _
              have hPL_all : PflPres s s' pL :=
                ((((((((((hUnClk.2.2.2.2.2.2.1.trans hPL13).trans hPL14).trans hPL15).trans
                  hUn15_17.2.2.2.2.2.2.1).trans hPL18).trans hPL19).trans hUn20.2.2.2.2.2.2.1).trans
                  hPL21).trans hPL22).trans (hUn23.2.2.2.2.2.2.1.trans hUn24.2.2.2.2.2.2.1)).trans hPL25
              have hPS_all : PflPres s s' pS :=
                ((((((((((hUnClk.2.2.2.2.2.2.2.trans hPS13).trans hPS14).trans hPS15).trans
                  hUn15_17.2.2.2.2.2.2.2).trans hPS18).trans hPS19).trans hUn20.2.2.2.2.2.2.2).trans
                  hPS21).trans hPS22).trans (hUn23.2.2.2.2.2.2.2.trans hUn24.2.2.2.2.2.2.2)).trans hPS25
              have hMemTot : MemBelowSpOr s s' (QuadWall d m pL pS) :=
                MemBelowSpOr.trans hStClk.weaken hStClk.1.2
                  (MemBelowSpOr.trans (hMS13'.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadS)) (by rw [sp13]; exact Nat.le_refl _)
                  (MemBelowSpOr.trans (hM14.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadL)) hSt14.2
                  (MemBelowSpOr.trans (hM15.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadS)) hSt15.2
                  (MemBelowSpOr.trans hSt15_17.weaken hSt15_17.1.2
                  (MemBelowSpOr.trans (hML18'.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadL)) hSt18.2
                  (MemBelowSpOr.trans hM19W hSt19.2
                  (MemBelowSpOr.trans hSt20.weaken hSt20.1.2
                  (MemBelowSpOr.trans hMF21 (by rw [sp21]; exact Nat.le_refl _)
                  (MemBelowSpOr.trans (hMS22'.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadS)) hSt22.2
                  (MemBelowSpOr.trans hSt23.weaken hSt23.1.2
                  (MemBelowSpOr.trans hSt24.weaken hSt24.1.2
                  (hML25'.weaken (Nat.le_refl _) (fun _ => QuadWall.inSpan_to_quadL)))))))))))))
              have hStTot : StackStep s s' 800 :=
                ⟨by have := hStClk.1.1; have := hSt14.1; have := hSt15.1; have := hSt15_17.1.1
                    have := hSt18.1; have := hSt19.1; have := hSt20.1.1; have := hSt22.1
                    have := hSt23.1.1; have := hSt24.1.1
                    rw [sp25, sp21, sp13] at *; omega,
                 Nat.le_trans (by rw [sp25]; exact hSt24.1.2)
                   (Nat.le_trans hSt23.1.2 (Nat.le_trans hSt22.2
                   (Nat.le_trans (by rw [sp21]; exact Nat.le_refl _ : s21.stackSp.toNat ≤ s20.stackSp.toNat)
                   (Nat.le_trans hSt20.1.2 (Nat.le_trans hSt19.2 (Nat.le_trans hSt18.2 (Nat.le_trans hSt15_17.1.2
                   (Nat.le_trans hSt15.2 (Nat.le_trans hSt14.2 (Nat.le_trans (by rw [sp13]; exact Nat.le_refl _ : s13.stackSp.toNat ≤ sClk.stackSp.toNat) hStClk.1.2))))))))))⟩
              have hSlTot : s'.slot = s.slot :=
                sl25.trans (hSt24.2.2.trans (hSt23.2.2.trans (sl22.trans (sl21.trans (hSt20.2.2.trans
                  (sl19.trans (sl18.trans (hSt15_17.2.2.trans (sl15.trans (sl14.trans (sl13.trans hStClk.2.2)))))))))))
              refine ⟨((hDP0_13.trans hDP14).trans (hDP15.trans hDP15_20)).trans (hDP21.trans hDP21_25),
                ((hMP0_13.trans hMP14).trans ((hMP15.trans hMP15_17).trans (hMP18.trans hMP18_20))).trans ((hMP21.trans hMP22).trans hMP22_25),
                hPL_all, hPS_all, hMemTot, hStTot, hSlTot, ?_, fun _ => hImOkS'⟩
              intro hm
              rw [← hmode] at hm
              exact absurd hm hm0Ne
            rcases settleFirewallLoss_ifRun h with ⟨_, hA⟩ | ⟨_, hNA⟩
            · rcases settleFirewallLoss_ifRun hA with ⟨_, hB⟩ | ⟨_, hNB⟩
              · pbind' hB _ s24 hImL
                exact hFreeTail s24 (requirePortfolioIm_stepB qf.pfL freshCtx curSlot (hSp23.mono (by omega)) hImL).1 hB
              · exact hFreeTail s23 (StepOKB.refl _ _) hNB
            · exact hFreeTail s23 (StepOKB.refl _ _) hNA
          rcases settleFirewallLoss_ifRun h with ⟨_, hF⟩ | ⟨_, hNF⟩
          · pbind' hF cBuy s20a ha; obtain ⟨_, hs20a⟩ := (PortfolioHeader.get_capital_ok_iff _ _ _ _).mp ha; subst s20a
            pbind' hF _ s20b hb; obtain ⟨_, hs20b⟩ := (require_ok_iff _ _ _ _ _).mp hb; subst s20b
            pbind' hF _ s20c hc
            have ⟨hDc, hMc, hPSc, hPLc, hLSc, _, hMmc, spc, slc⟩ := setCapital_pres qf.swap (cBuy - fee) hc
            pbind' hF _ s21 hd
            have ⟨hDd, hMd, _, hLSd, hPSd, hMmd, spd, sld⟩ := creditTradeFee_pres qf.pfS fee hd
            have ⟨_, _, _, _, hPLd, _, _, _⟩ := creditTradeFee_pres qf.pfL fee hd
            exact hAfterFee s21 (by rw [← hDc]; exact hDd) (by rw [← hMc]; exact hMd) (hPLc.trans hPLd) (hPSc.trans hPSd)
              (fun j hj => (hLSd j hj).trans (hLSc j hj))
              (MemBelowSpOr.trans (hMmc.weaken (Nat.le_refl _) (fun _ => QuadWall_symm)) (by rw [spc]; exact Nat.le_refl _)
                (hMmd.weaken (Nat.le_refl _) (fun _ hx => by rcases hx with h | h; exact Or.inl h; exact Or.inr (Or.inl h))))
              (spd.trans spc) (sld.trans slc) hF
          · exact hAfterFee s20 (DexPres.refl _) (MktPres.refl _) (PflPres.refl _ _) (PflPres.refl _ _) (fun _ _ => rfl)
              (MemBelowBoundOr.refl _ _ _) rfl rfl hNF
        rcases settleFirewallLoss_ifRun h with ⟨_, hPos⟩ | ⟨_, hNeg⟩
        · pbind' hPos cap s16a hc; have hSc := legCloseCap_stepB (hSt16.1.room_after (need := 8) (k := 16) (hSp15.mono (by omega))) hc
          pbind' hPos _ s17 hd; obtain ⟨_, hs17⟩ := (require_ok_iff _ _ _ _ _).mp hd; subst hs17
          exact hAfterCap s17 hSc hPos
        · exact hAfterCap s16 (StepOKB.refl _ _) hNeg
      · simp only [hm23, Bool.false_eq_true, ↓reduceIte] at h
        unfold SolanaM.fail at h; cases h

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

private theorem stackStep_eq_left {s1 s2 s3 : SvmState} {k : Nat}
    (hSp : s2.stackSp = s1.stackSp) (hSt : StackStep s2 s3 k) : StackStep s1 s3 k :=
  ⟨by rw [← hSp]; exact hSt.1, by rw [← hSp]; exact hSt.2⟩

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

private theorem stackStep_sum_left_eq {s1 s2 s2' s3 : SvmState} {k1 k2 : Nat}
    (h12 : StackStep s1 s2 k1) (hEq : s2'.stackSp = s2.stackSp) (h23 : StackStep s2' s3 k2) :
    StackStep s1 s3 (k1 + k2) := by
  have := h12.1; have := h12.2; have := h23.1; have := h23.2; rw [hEq] at *; exact ⟨by omega, by omega⟩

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
  pbind' h mktKeyPtr s01 h1; obtain ⟨hmKp, hs01⟩ := (TradeArgs.get_mktKey_ok_iff _ _ _ _).mp h1; subst s01
  pbind' h allowWideClose s02 h2; obtain ⟨haw, hs02⟩ := (TradeArgs.get_allowWideClose_ok_iff _ _ _ _).mp h2; subst s02
  pbind' h qty s03 h3; obtain ⟨hqty, hs03⟩ := (TradeArgs.get_qty_ok_iff _ _ _ _).mp h3; subst s03
  unfold TradeArgs.read at hqty; dsimp only at hqty
  pbind' h execPrice s04 h4; obtain ⟨hep, hs04⟩ := (TradeArgs.get_execPrice_ok_iff _ _ _ _).mp h4; subst s04
  pbind' h freshCtx s05 h5; obtain ⟨hfc, hs05⟩ := (TradeArgs.get_freshCtx_ok_iff _ _ _ _).mp h5; subst s05
  pbind' h _ s06 h6; obtain ⟨_, hs06⟩ := (require_ok_iff _ _ _ _ _).mp h6; subst s06
  pbind' h mid s07 h7; obtain ⟨hmid, hs07⟩ := (Market.get_marketId_ok_iff _ _ _ _).mp h7; subst s07
  pbind' h closeB sB hCB; have hStB := legCloseCapU64_stepB (hSp.mono (by omega)) hCB
  pbind' h closeS sS hCS; have hStS := legCloseCapU64_stepB (hStB.1.room_after (need := 8) (k := 8) (hSp.mono (by omega))) hCS
  have hSt0 := hStB.trans hStS
  have hUn0 := hSt0.quad_unchanged qf hSp.2
  have hSp0 : StackRoom sS 2584 := hSt0.1.room_after (need := 2584) (k := 16) hSp
  pbind' h subArgs s1 hAlloc
  have hAlign40 : (TradeArgs.size + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  obtain ⟨rfl, hs1⟩ := (stackAlloc_ok_iff _ _ _ _).mp hAlloc; rw [hAlign40] at hs1 h
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub40 : (sS.stackSp - 40).toNat = sS.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40]; have := hSp0.1; omega), h40]
  have hSubHi : (sS.stackSp - 40).toNat + 40 ≤ sS.stackSp.toNat := by
    have := hSp0.1; omega
  have hSubHiMax : (sS.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat :=
    Nat.le_trans hSubHi hSp0.2
  have hU64 : ∀ {sa sb : SvmState} {off v : UInt64},
      off.toNat + 8 ≤ 40 → storeU64 (sS.stackSp - 40) off v sa = .ok () sb →
      MemBelowBoundOr sS.stackSp.toNat sa sb (fun _ => False) ∧ sb.stackSp = sa.stackSp ∧ sb.slot = sa.slot :=
    fun hf hs => stackStoreU64_below hSp0.2 (by omega) hs
  have hU8 : ∀ {sa sb : SvmState} {off : UInt64} {v : UInt8},
      off.toNat + 1 ≤ 40 → storeU8 (sS.stackSp - 40) off v sa = .ok () sb →
      MemBelowBoundOr sS.stackSp.toNat sa sb (fun _ => False) ∧ sb.stackSp = sa.stackSp ∧ sb.slot = sa.slot :=
    fun hf hs => stackStoreU8_below hSp0.2 (by omega) hs
  have hS1B : MemBelowBoundOr sS.stackSp.toNat sS s1 (fun _ => False) ∧ s1.stackSp = sS.stackSp - 40 ∧ s1.slot = sS.slot := by
    rw [hs1]; exact ⟨MemBelowBoundOr.refl _ _ _, rfl, rfl⟩
  pbind' h _ s2a ha; have ⟨ma, spa, sla⟩ := hU64 (by decide) ha
  pbind' h _ s2b hb; have ⟨mb, spb, slb⟩ := hU64 (by decide) hb
  pbind' h _ s2 hc; have ⟨mc, spc, slc⟩ := hU64 (by decide) hc
  have hSp2c : s2.stackSp = sS.stackSp - 40 := spc.trans (spb.trans (spa.trans hS1B.2.1))
  have hSl2c : s2.slot = sS.slot := slc.trans (slb.trans (sla.trans hS1B.2.2))
  have hM2c : MemBelowBoundOr sS.stackSp.toNat sS s2 (fun _ => False) :=
    hS1B.1.trans_same ma |>.trans_same mb |>.trans_same mc
  have hSt0_2 : StepOKB s s2 56 := by
    have hM02 : MemBelowSpOr s s2 (fun _ => False) :=
      hSt0.weaken.trans hSt0.1.2 hM2c
    refine ⟨⟨by rw [hSp2c, hSub40]; have := hSt0.1.1; omega,
             by rw [hSp2c, hSub40]; have := hSt0.1.2; omega⟩, hM02, hSl2c.trans hSt0.2.2⟩
  obtain ⟨hD0_2, hM0_2, _, _, _, _, hPB0_2, hPS0_2⟩ := hSt0_2.quad_unchanged qf hSp.2
  have hSp2 : StackRoom s2 2544 := hSt0_2.1.room_after (need := 2544) hSp
  -- Step 1 (`cBoth > 0`): optional `mode = 1`
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  obtain ⟨s2d, s2e, s2f, s3, hSt1Br, h⟩ := ite4_cont_exists h
  dsimp only at h
  have ⟨hD3, hM3, hPB3, hPS3, hMem3, hSt3, sl3⟩ :
      DexPres (Dex.read s2 d) (Dex.read s3 d) ∧
      MktPres (Market.read s2 m) (Market.read s3 m) ∧
      PflPres s2 s3 pBuyer ∧ PflPres s2 s3 pSeller ∧
      MemBelowBoundOr sS.stackSp.toNat s2 s3 (QuadWall d m pBuyer pSeller) ∧
      StackStep s2 s3 800 ∧ s3.slot = s2.slot := by
    rcases hSt1Br with ⟨_, hd, he, hf, hPos⟩ | ⟨_, rfl, rfl, rfl, rfl⟩
    · have ⟨md, spd, sld⟩ := hU8 (by decide) hd
      have ⟨me, spe, sle⟩ := hU8 (by decide) he
      have ⟨mf, spf, slf⟩ := hU64 (by decide) hf
      have hSp2f : s2f.stackSp = s2.stackSp := spf.trans (spe.trans spd)
      have hSl2f : s2f.slot = s2.slot := slf.trans (sle.trans sld)
      have hM2f : MemBelowBoundOr sS.stackSp.toNat s2 s2f (fun _ => False) :=
        md.trans_same me |>.trans_same mf
      obtain ⟨hD2f, hM2fE, _, _, _, _, hPB2f, hPS2f⟩ := MemBelowBoundOr.quad_unchanged qf hSp0.2 hM2f
      have hSp2fRoom : StackRoom s2f 800 := ⟨by rw [hSp2f]; have := hSp2.1; omega,
        by rw [hSp2f]; exact hSp2.2⟩
      have ⟨hD3, hM3, hPS3, hPB3, hMem3, hSt3, sl3, _, _⟩ := tradeCore_spec qf.swap hSp2fRoom hPos
      have hMem3B : MemBelowBoundOr sS.stackSp.toNat s2f s3 (QuadWall d m pBuyer pSeller) :=
        (hMem3.weaken (Nat.le_refl _) (fun _ => QuadWall_symm)).weaken
          (by rw [hSp2f, hSp2c, hSub40]; omega) (fun _ hx => hx)
      refine ⟨by rw [← hD2f]; exact hD3, by rw [← hM2fE]; exact hM3,
        hPB2f.trans hPB3, hPS2f.trans hPS3,
        (hM2f.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same hMem3B,
        ⟨by rw [← hSp2f]; exact hSt3.1, by rw [← hSp2f]; exact hSt3.2⟩,
        sl3.trans hSl2f⟩
    · exact ⟨DexPres.refl _, MktPres.refl _, PflPres.refl _ _, PflPres.refl _ _,
        MemBelowBoundOr.refl _ _ _, StackStep.refl _ _, rfl⟩
  have hSp3 : StackRoom s3 1744 := hSt3.room_after (need := 1744) (k := 800) hSp2
  let tailProg : UInt64 → SolanaM Unit := fun rem2 =>
    if rem2 > 0 then do
      TradeArgs.set_mode (sS.stackSp - 40) 0
      TradeArgs.set_qty (sS.stackSp - 40) rem2
      tradeCore d m pBuyer pSeller (sS.stackSp - 40)
    else pure ()
  have hTail : ∀ {sa : SvmState} (rem2 : UInt64), StackRoom sa 800 →
      sa.stackSp.toNat ≤ (sS.stackSp - 40).toNat →
      tailProg rem2 sa = .ok () s' →
      DexPres (Dex.read sa d) (Dex.read s' d) ∧ MktPres (Market.read sa m) (Market.read s' m) ∧
      PflPres sa s' pBuyer ∧ PflPres sa s' pSeller ∧
      MemBelowBoundOr sS.stackSp.toNat sa s' (QuadWall d m pBuyer pSeller) ∧
      StackStep sa s' 800 ∧ s'.slot = sa.slot ∧
      (rem2 > 0 → PortImOk s' pBuyer sa.slot ∧ PortImOk s' pSeller sa.slot) := by
    intro sa rem2 hSpa hLe hk
    rcases settleFirewallLoss_ifRun hk with ⟨hPos, hMode0⟩ | ⟨hZero, hPure⟩
    · pbind' hMode0 _ sA ha; have ⟨ma, spa, sla⟩ := hU8 (by decide) ha
      have hMdA : sA.readU8 (sS.stackSp - 40 + TradeArgs.modeOff) = 0 :=
        (storeU8_ok_iff _ _ _ _ _ _).mp ha |> fun hsA => by
          rw [hsA]; simp [SvmState.readU8, SvmState.writeU8, TradeArgs.modeOff]
      pbind' hMode0 _ sB hb; have ⟨mb, spb, slb⟩ := hU64 (by decide) hb
      have hMdB : sB.readU8 (sS.stackSp - 40 + TradeArgs.modeOff) = 0 :=
        (tradeArgs_readMode_after_setQty hSubHiMax hb).trans hMdA
      have hSpB : sB.stackSp = sa.stackSp := spb.trans spa
      have hSlB : sB.slot = sa.slot := slb.trans sla
      have hMB : MemBelowBoundOr sS.stackSp.toNat sa sB (fun _ => False) := ma.trans_same mb
      obtain ⟨hDAB, hMAB, _, _, _, _, hPBAB, hPSAB⟩ := MemBelowBoundOr.quad_unchanged qf hSp0.2 hMB
      have hSpBR : StackRoom sB 800 := ⟨by rw [hSpB]; exact hSpa.1, by rw [hSpB]; exact hSpa.2⟩
      have ⟨hD, hM, hPB, hPS, hMem, hSt, sl, hIm0, _⟩ := tradeCore_spec qf hSpBR hMode0
      have ⟨hImB, hImS⟩ := hIm0 hMdB
      rw [hSlB] at hImB hImS
      have hMemB : MemBelowBoundOr sS.stackSp.toNat sB s' (QuadWall d m pBuyer pSeller) :=
        hMem.weaken (by rw [hSpB]; have := hLe; rw [hSub40] at this; omega) (fun _ hx => hx)
      refine ⟨by rw [← hDAB]; exact hD, by rw [← hMAB]; exact hM,
        hPBAB.trans hPB, hPSAB.trans hPS,
        (hMB.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same hMemB,
        ⟨by rw [← hSpB]; exact hSt.1, by rw [← hSpB]; exact hSt.2⟩, sl.trans hSlB, fun _ => ⟨hImB, hImS⟩⟩
    · obtain ⟨_, hsP⟩ := (pure_ok_iff _ _ _ _).mp hPure; subst hsP
      exact ⟨DexPres.refl _, MktPres.refl _, PflPres.refl _ _, PflPres.refl _ _,
        MemBelowBoundOr.refl _ _ _, StackStep.refl _ _, rfl, fun hp => absurd hp hZero⟩
  have hS3Le : s3.stackSp.toNat ≤ (sS.stackSp - 40).toNat := by rw [← hSp2c]; exact hSt3.2
  have hStep2 : ∃ s4 rem2,
      DexPres (Dex.read s3 d) (Dex.read s4 d) ∧ MktPres (Market.read s3 m) (Market.read s4 m) ∧
      PflPres s3 s4 pBuyer ∧ PflPres s3 s4 pSeller ∧
      MemBelowBoundOr sS.stackSp.toNat s3 s4 (QuadWall d m pBuyer pSeller) ∧
      StackStep s3 s4 816 ∧ s4.slot = s3.slot ∧ s4.stackSp.toNat ≤ (sS.stackSp - 40).toNat ∧
      tailProg rem2 s4 = .ok () s' ∧
      (qty - cBoth > 0 → ∃ remS remB : UInt64,
        (rem2 > 0) ∨
        (remS > 0 ∧ qty - cBoth ≤ remS ∧ PortImOk s4 pBuyer s.slot) ∨
        (remS = 0 ∧ remB > 0 ∧ qty - cBoth ≤ remB ∧ PortImOk s4 pSeller s.slot)) := by
    rcases settleFirewallLoss_ifRun h with ⟨hr1, h⟩ | ⟨hr1, h⟩
    · pbind' h remS s3a hRS; have hStRS := legCloseCapU64_stepB (hSp3.mono (by omega)) hRS
      pbind' h remB s3b hRB; have hStRB := legCloseCapU64_stepB (hStRS.1.room_after (need := 8) (k := 8) (hSp3.mono (by omega))) hRB
      have hStRSB := hStRS.trans hStRB
      obtain ⟨hDRSB, hMRSB, _, _, _, _, hPBRSB, hPSRSB⟩ := hStRSB.quad_unchanged qf hSp3.2
      have hSp3b : StackRoom s3b 1728 := hStRSB.1.room_after (need := 1728) (k := 16) (hSp3.mono (by omega))
      have hS3bLe : s3b.stackSp.toNat ≤ (sS.stackSp - 40).toNat := Nat.le_trans hStRSB.1.2 hS3Le
      have hSl3b : s3b.slot = s.slot := hStRSB.2.2.trans (sl3.trans hSt0_2.2.2)
      have hMRSB_B : MemBelowBoundOr sS.stackSp.toNat s3 s3b (QuadWall d m pBuyer pSeller) :=
        (hStRSB.weaken (W := QuadWall d m pBuyer pSeller)).weaken
          (by have := hS3Le; rw [hSub40] at this; omega) (fun _ hx => hx)
      rcases settleFirewallLoss_ifRun h with ⟨hrs, h⟩ | ⟨hrs, h⟩
      · pbind' h _ s3c hc; have ⟨mc, spc, slc⟩ := hU8 (by decide) hc
        have hMdC : s3c.readU8 (sS.stackSp - 40 + TradeArgs.modeOff) = 2 :=
          (storeU8_ok_iff _ _ _ _ _ _).mp hc |> fun hsc => by
            rw [hsc]; simp [SvmState.readU8, SvmState.writeU8, TradeArgs.modeOff]
        pbind' h _ s3d hd; have ⟨md, spd, sld⟩ := hU64 (by decide) hd
        have hMdD : s3d.readU8 (sS.stackSp - 40 + TradeArgs.modeOff) = 2 :=
          (tradeArgs_readMode_after_setQty hSubHiMax hd).trans hMdC
        have hSp3d : s3d.stackSp = s3b.stackSp := spd.trans spc
        have hSl3d : s3d.slot = s3b.slot := sld.trans slc
        have hM3d : MemBelowBoundOr sS.stackSp.toNat s3b s3d (fun _ => False) := mc.trans_same md
        obtain ⟨hD3d, hM3dE, _, _, _, _, hPB3d, hPS3d⟩ := MemBelowBoundOr.quad_unchanged qf hSp0.2 hM3d
        have hSp3dR : StackRoom s3d 800 := ⟨by rw [hSp3d]; have := hSp3b.1; omega,
          by rw [hSp3d]; exact hSp3b.2⟩
        pbind' h _ s4 hTc2
        have ⟨hD4, hM4, hPS4, hPB4, hMem4, hSt4, sl4, _, hImBuy4⟩ := tradeCore_spec qf.swap hSp3dR hTc2
        have hImB : PortImOk s4 pBuyer s.slot := by
          rw [← hSl3b, ← hSl3d]
          exact hImBuy4 (Or.inl hMdD)
        let cHo := if qty - cBoth < remS then qty - cBoth else remS
        let rem2 := qty - cBoth - cHo
        have hMem4B : MemBelowBoundOr sS.stackSp.toNat s3d s4 (QuadWall d m pBuyer pSeller) :=
          (hMem4.weaken (Nat.le_refl _) (fun _ => QuadWall_symm)).weaken
            (by rw [hSp3d]; have := hS3bLe; rw [hSub40] at this; omega) (fun _ hx => hx)
        have hMem34 : MemBelowBoundOr sS.stackSp.toNat s3 s4 (QuadWall d m pBuyer pSeller) :=
          fun x hx => (hMem4B x hx).trans ((hM3d x (fun hOr => hx (Or.elim hOr Or.inl False.elim))).trans (hMRSB_B x hx))
        have hSt34 : StackStep s3 s4 816 :=
          @stackStep_sum_left_eq s3 s3b s3d s4 16 800 hStRSB.1 hSp3d hSt4
        have hSl34 : s4.slot = s3.slot := sl4.trans (hSl3d.trans hStRSB.2.2)
        have hLe34 : s4.stackSp.toNat ≤ (sS.stackSp - 40).toNat := Nat.le_trans (by rw [← hSp3d]; exact hSt4.2) hS3bLe
        refine ⟨s4, rem2, by rw [hD3d, hDRSB] at hD4; exact hD4, by rw [hM3dE, hMRSB] at hM4; exact hM4,
          (hPBRSB.trans hPB3d).trans hPB4, (hPSRSB.trans hPS3d).trans hPS4,
          hMem34, hSt34, hSl34, hLe34, h, ?_⟩
        intro _
        refine ⟨remS, remB, ?_⟩
        by_cases hle : qty - cBoth ≤ remS
        · right; left; exact ⟨hrs, hle, hImB⟩
        · left
          have hlt : remS < qty - cBoth := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le (fun h => hle (UInt64.le_iff_toNat_le.mpr h)))
          have hNotLt : ¬ (qty - cBoth < remS) := fun hc => by
            have := UInt64.lt_iff_toNat_lt.mp hc; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
          change (qty - cBoth - cHo) > 0
          have hcHo : cHo = remS := by simp only [cHo, hNotLt, ↓reduceIte]
          rw [hcHo]
          apply UInt64.lt_iff_toNat_lt.mpr
          have hSub : (qty - cBoth - remS).toNat = (qty - cBoth).toNat - remS.toNat :=
            u64_sub_toNat (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt))
          rw [hSub, UInt64.toNat_zero]
          have := UInt64.lt_iff_toNat_lt.mp hlt; omega
      · have hrsZ : remS = 0 := by
          apply UInt64.toNat_inj.mp
          exact Classical.byContradiction fun hnz =>
            hrs (UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero hnz))
        rcases settleFirewallLoss_ifRun h with ⟨hrb, h⟩ | ⟨hrb, h⟩
        · pbind' h _ s3c hc; have ⟨mc, spc, slc⟩ := hU8 (by decide) hc
          have hMdC : s3c.readU8 (sS.stackSp - 40 + TradeArgs.modeOff) = 3 :=
            (storeU8_ok_iff _ _ _ _ _ _).mp hc |> fun hsc => by
              rw [hsc]; simp [SvmState.readU8, SvmState.writeU8, TradeArgs.modeOff]
          pbind' h _ s3d hd; have ⟨md, spd, sld⟩ := hU64 (by decide) hd
          have hMdD : s3d.readU8 (sS.stackSp - 40 + TradeArgs.modeOff) = 3 :=
            (tradeArgs_readMode_after_setQty hSubHiMax hd).trans hMdC
          have hSp3d : s3d.stackSp = s3b.stackSp := spd.trans spc
          have hSl3d : s3d.slot = s3b.slot := sld.trans slc
          have hM3d : MemBelowBoundOr sS.stackSp.toNat s3b s3d (fun _ => False) := mc.trans_same md
          obtain ⟨hD3d, hM3dE, _, _, _, _, hPB3d, hPS3d⟩ := MemBelowBoundOr.quad_unchanged qf hSp0.2 hM3d
          have hSp3dR : StackRoom s3d 800 := ⟨by rw [hSp3d]; have := hSp3b.1; omega,
            by rw [hSp3d]; exact hSp3b.2⟩
          pbind' h _ s4 hTc3
          have ⟨hD4, hM4, hPB4, hPS4, hMem4, hSt4, sl4, _, hImSell4⟩ := tradeCore_spec qf hSp3dR hTc3
          have hImS : PortImOk s4 pSeller s.slot := by
            rw [← hSl3b, ← hSl3d]
            exact hImSell4 (Or.inr hMdD)
          let cHo := if qty - cBoth < remB then qty - cBoth else remB
          let rem2 := qty - cBoth - cHo
          have hMem4B : MemBelowBoundOr sS.stackSp.toNat s3d s4 (QuadWall d m pBuyer pSeller) :=
            hMem4.weaken (by rw [hSp3d]; have := hS3bLe; rw [hSub40] at this; omega) (fun _ hx => hx)
          have hMem34 : MemBelowBoundOr sS.stackSp.toNat s3 s4 (QuadWall d m pBuyer pSeller) :=
            fun x hx => (hMem4B x hx).trans ((hM3d x (fun hOr => hx (Or.elim hOr Or.inl False.elim))).trans (hMRSB_B x hx))
          have hSt34 : StackStep s3 s4 816 :=
          @stackStep_sum_left_eq s3 s3b s3d s4 16 800 hStRSB.1 hSp3d hSt4
          have hSl34 : s4.slot = s3.slot := sl4.trans (hSl3d.trans hStRSB.2.2)
          have hLe34 : s4.stackSp.toNat ≤ (sS.stackSp - 40).toNat := Nat.le_trans (by rw [← hSp3d]; exact hSt4.2) hS3bLe
          refine ⟨s4, rem2, by rw [hD3d, hDRSB] at hD4; exact hD4, by rw [hM3dE, hMRSB] at hM4; exact hM4,
            (hPBRSB.trans hPB3d).trans hPB4, (hPSRSB.trans hPS3d).trans hPS4,
            hMem34, hSt34, hSl34, hLe34, h, ?_⟩
          intro _
          refine ⟨remS, remB, ?_⟩
          by_cases hle : qty - cBoth ≤ remB
          · right; right; exact ⟨hrsZ, hrb, hle, hImS⟩
          · left
            have hlt : remB < qty - cBoth := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le (fun h => hle (UInt64.le_iff_toNat_le.mpr h)))
            have hNotLt : ¬ (qty - cBoth < remB) := fun hc => by
              have := UInt64.lt_iff_toNat_lt.mp hc; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
            change (qty - cBoth - cHo) > 0
            have hcHo : cHo = remB := by simp only [cHo, hNotLt, ↓reduceIte]
            rw [hcHo]
            apply UInt64.lt_iff_toNat_lt.mpr
            have hSub : (qty - cBoth - remB).toNat = (qty - cBoth).toNat - remB.toNat :=
              u64_sub_toNat (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt))
            rw [hSub, UInt64.toNat_zero]
            have := UInt64.lt_iff_toNat_lt.mp hlt; omega
        · refine ⟨s3b, qty - cBoth, by rw [hDRSB]; exact DexPres.refl _,
            by rw [hMRSB]; exact MktPres.refl _, hPBRSB, hPSRSB,
            hMRSB_B, ⟨by have := hStRSB.1.1; omega, hStRSB.1.2⟩, hStRSB.2.2, hS3bLe, h,
            fun hpos => ⟨remS, remB, Or.inl hpos⟩⟩
    · exact ⟨s3, qty - cBoth, DexPres.refl _, MktPres.refl _, PflPres.refl _ _, PflPres.refl _ _,
        MemBelowBoundOr.refl _ _ _, StackStep.refl _ _, rfl, hS3Le, h, fun hpos => absurd hpos hr1⟩
  obtain ⟨s4, rem2, hD4, hM4, hPB4, hPS4, hMem4, hSt4, sl4, hS4Le, hTailRun, hCase4⟩ := hStep2
  have hSp4 : StackRoom s4 800 := hSt4.room_after (need := 800) (k := 816) (hSp3.mono (by omega))
  have ⟨hD5, hM5, hPB5, hPS5, hMem5, hSt5, sl5, hTailIm⟩ := hTail rem2 hSp4 hS4Le hTailRun
  have hSl4_0 : s4.slot = s.slot := sl4.trans (sl3.trans hSt0_2.2.2)
  have hDP02 : DexPres (Dex.read s d) (Dex.read s2 d) := by rw [hD0_2]; exact DexPres.refl _
  have hMP02 : MktPres (Market.read s m) (Market.read s2 m) := by rw [hM0_2]; exact MktPres.refl _
  have hMem25 : MemBelowBoundOr sS.stackSp.toNat s2 s' (QuadWall d m pBuyer pSeller) :=
    fun x hx => (hMem5 x hx).trans ((hMem4 x hx).trans (hMem3 x hx))
  have hMemTot : MemBelowSpOr s s' (QuadWall d m pBuyer pSeller) :=
    fun x hx =>
      (hMem25 x (fun hOr => hx (Or.elim hOr (fun hL => Or.inl (Nat.lt_of_lt_of_le hL hSt0.1.2)) Or.inr))).trans
      ((hM2c x (fun hOr => hx (Or.elim hOr (fun hL => Or.inl (Nat.lt_of_lt_of_le hL hSt0.1.2)) (fun hW => False.elim hW)))).trans
      (hSt0.2.1 x (fun hOr => hx (Or.elim hOr Or.inl (fun hF => False.elim hF)))))
  have hStTot : StackStep s s' 2600 :=
    KernelSpecs.stackStep_mono ((hSt0_2.1.trans hSt3).trans (hSt4.trans hSt5)) (by decide)
  have hSlTot : s'.slot = s.slot := sl5.trans hSl4_0
  have hImNet : NettedOpenImEnforced m pBuyer pSeller args s s' := by
    refine ⟨closeB, closeS, sB, sS, ?_, ?_, ?_⟩
    · rw [← hmid]; exact hCB
    · rw [← hmid]; exact hCS
    · dsimp only
      rw [← hqty]
      change cBoth = qty ∨ _
      by_cases hcEq : cBoth = qty
      · exact Or.inl hcEq
      · right
        have hcLe : cBoth ≤ qty := by
          by_cases hq : qty < minCS
          · simp only [cBoth, hq, ↓reduceIte]; exact UInt64.le_refl _
          · simp only [cBoth, hq, ↓reduceIte]
            exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt fun hc => hq (UInt64.lt_iff_toNat_lt.mpr hc))
        have hcLt : cBoth < qty := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_ne (UInt64.le_iff_toNat_le.mp hcLe)
          (fun he => hcEq (UInt64.toNat_inj.mp he)))
        have hr1Pos : qty - cBoth > 0 := UInt64.lt_iff_toNat_lt.mpr (by
          rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp hcLe), UInt64.toNat_zero]
          have := UInt64.lt_iff_toNat_lt.mp hcLt; omega)
        obtain ⟨remS, remB, hDisj⟩ := hCase4 hr1Pos
        refine ⟨hcLt, ?_⟩
        rcases hDisj with hr2Pos | ⟨_, _, hIm4⟩ | ⟨_, _, _, hIm4⟩
        · obtain ⟨hImB, _⟩ := hTailIm hr2Pos
          rw [hSl4_0] at hImB
          exact Or.inl hImB
        · by_cases hr2Pos : rem2 > 0
          · obtain ⟨hImB, _⟩ := hTailIm hr2Pos
            rw [hSl4_0] at hImB; exact Or.inl hImB
          · obtain ⟨_, hsP⟩ := (pure_ok_iff _ _ _ _).mp
              (by simpa only [tailProg, hr2Pos, ↓reduceIte] using hTailRun)
            rw [hsP]; exact Or.inl hIm4
        · by_cases hr2Pos : rem2 > 0
          · obtain ⟨_, hImS⟩ := hTailIm hr2Pos
            rw [hSl4_0] at hImS; exact Or.inr hImS
          · obtain ⟨_, hsP⟩ := (pure_ok_iff _ _ _ _).mp
              (by simpa only [tailProg, hr2Pos, ↓reduceIte] using hTailRun)
            rw [hsP]; exact Or.inr hIm4
  refine ⟨(hDP02.trans hD3).trans (hD4.trans hD5),
    (hMP02.trans hM3).trans (hM4.trans hM5),
    ((hPB0_2.trans hPB3).trans hPB4).trans hPB5,
    ((hPS0_2.trans hPS3).trans hPS4).trans hPS5,
    hMemTot, hStTot, hSlTot, hImNet⟩

/-! ### 5. `PureMemOnly`, Master `commitTx` Invariant Lift, & Op 11 (`handleTrade_pres`) -/

section ChainLifting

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

private theorem pmo_nextCursor (acc : AccountView) : PureMemOnly (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine pmo_bind (pmo_rawLoadU8 acc) fun dup => ?_
  by_cases h : (dup == ABI.nonDupMarker) = true
  · simp only [h, ↓reduceIte]
    exact pmo_bind (pmo_rawLoadU64 _) fun _ => pmo_pure _
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact pmo_pure _

private theorem pmo_skipAccounts (cur rem : UInt64) : PureMemOnly (Input.skipAccounts cur rem) := by
  intro s1 s2 a s' hMem hOk
  rw [Input.skipAccounts] at hOk ⊢
  by_cases h : rem = 0
  · rw [dite_eq_left h] at hOk ⊢; exact pmo_pure cur s1 s2 a s' hMem hOk
  · rw [dite_eq_right h] at hOk ⊢
    exact (pmo_bind (pmo_nextCursor cur) fun nxt =>
      pmo_skipAccounts nxt (rem - 1)) s1 s2 a s' hMem hOk
termination_by rem.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < rem.toNat := by
    have hne : rem.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega

private theorem pmo_parse6 (input : Ptr) : PureMemOnly (Input.parse6 input) := by
  unfold Input.parse6 Input.numAccounts
  refine pmo_bind (pmo_rawLoadU64 input) fun n =>
    pmo_bind (pmo_require (n >= 6) Err.notEnoughAccountKeys) fun _ =>
    pmo_bind (pmo_nextCursor _) fun a1 =>
    pmo_bind (pmo_nextCursor a1) fun a2 =>
    pmo_bind (pmo_nextCursor a2) fun a3 =>
    pmo_bind (pmo_nextCursor a3) fun a4 =>
    pmo_bind (pmo_nextCursor a4) fun a5 =>
    pmo_bind (pmo_nextCursor a5) fun af5 =>
    pmo_bind (pmo_skipAccounts af5 (n - 6)) fun af =>
    pmo_bind (pmo_rawLoadU64 af) fun _ => pmo_pure _

private theorem pmo_requireNonDup (acc : AccountView) (err : UInt64) :
    PureMemOnly (AccountView.requireNonDup acc err) :=
  pmo_bind (pmo_rawLoadU8 acc) fun _ => pmo_require _ err

private theorem pmo_resolveDup (acc : AccountView) (prevIdx : UInt8) (prevAcc : AccountView)
    (err : UInt64) : PureMemOnly (AccountView.resolveDup acc prevIdx prevAcc err) := by
  unfold AccountView.resolveDup
  refine pmo_bind (pmo_rawLoadU8 acc) fun d => ?_
  by_cases h : (d == ABI.nonDupMarker) = true
  · simp only [h, ↓reduceIte]; exact pmo_pure _
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact pmo_bind (pmo_require _ err) fun _ => pmo_pure _

private theorem pmo_checkSigner (acc : AccountView) (err : UInt64) :
    PureMemOnly (LeanSVM.Verify.checkSigner acc err) := by
  intro s1 s2 a s' hMem hOk
  obtain ⟨hne, rfl⟩ := (requireSigner_ok_iff _ _ _ _).mp hOk
  refine ⟨(requireSigner_ok_iff _ _ _ _).mpr ⟨?_, rfl⟩, rfl⟩
  simpa [SvmState.readU8, hMem] using hne

private theorem pmo_checkWritable (acc : AccountView) (err : UInt64) :
    PureMemOnly (LeanSVM.Verify.checkWritable acc err) := by
  intro s1 s2 a s' hMem hOk
  obtain ⟨hne, rfl⟩ := (requireWritable_ok_iff _ _ _ _).mp hOk
  refine ⟨(requireWritable_ok_iff _ _ _ _).mpr ⟨?_, rfl⟩, rfl⟩
  simpa [SvmState.readU8, hMem] using hne

private theorem pmo_checkExecutable (acc : AccountView) (err : UInt64) :
    PureMemOnly (LeanSVM.Verify.checkExecutable acc err) := by
  unfold LeanSVM.Verify.checkExecutable AccountView.isExecutable
  exact pmo_bind (pmo_bind (pmo_rawLoadU8 _) fun _ => pmo_pure _)
    fun ok => pmo_require ok err

private theorem pmo_requireKeyEq (p1 p2 err : Ptr) :
    PureMemOnly (LeanSVM.requireKeyEq p1 p2 err) := by
  intro s1 s2 a s' hMem hOk
  obtain ⟨heq, rfl⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hOk
  refine ⟨(requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨?_, rfl⟩, rfl⟩
  simpa [readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU16, SvmState.readU8, hMem] using heq

private theorem pmo_checkOwnedMagic (acc : AccountView) (progId exactLen : UInt64)
    (magic : UInt32) (err : UInt64) :
    PureMemOnly (LeanSVM.Verify.checkOwnedMagic acc progId exactLen magic err) :=
  pmo_bind
    (pmo_bind (pmo_requireKeyEq _ progId Err.illegalOwner) fun _ =>
      pmo_bind (pmo_rawLoadU64 _) fun dlen =>
      pmo_require (dlen == exactLen) Err.invalidAccountData)
    fun _ => pmo_bind (pmo_rawLoadU32 _) fun m => pmo_require (m == magic) err

private theorem pmo_fwd {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s1 s2 : SvmState} {b : β} {s' : SvmState}
    (h : (m >>= f) s1 = .ok b s')
    (h1_fn : ∀ {a sm}, m s1 = .ok a sm → m s2 = .ok a s2 ∧ sm = s1)
    (h2_fn : ∀ a, f a s1 = .ok b s' → f a s2 = .ok b s2 ∧ s' = s1) :
    (m >>= f) s2 = .ok b s2 ∧ s' = s1 := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨a, sm, h1, h2⟩
  obtain ⟨h1', hSm⟩ := h1_fn h1
  rw [hSm] at h2
  obtain ⟨h2', hs'⟩ := h2_fn a h2
  exact ⟨(bind_ok_iff _ _ _ _ _).mpr ⟨a, s2, h1', h2'⟩, hs'⟩

private theorem pmo_tradePrefixUnpack (input : Ptr) :
    PureMemOnly (Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input) := by
  intro s1 s2 r s' hMem h
  unfold Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack at h ⊢
  refine pmo_fwd h (fun h1 => pmo_parse6 input s1 s2 _ _ hMem h1) fun x h => ?_
  rcases x with ⟨a0, a1, a2, a3, a4, a5, ixS, pid⟩
  dsimp only at h ⊢
  refine pmo_fwd h (fun h1 => pmo_requireNonDup _ _ s1 s2 _ _ hMem h1) fun _ h => ?_
  refine pmo_fwd h (fun h1 => pmo_requireNonDup _ _ s1 s2 _ _ hMem h1) fun _ h => ?_
  refine pmo_fwd h (fun h1 => pmo_requireNonDup _ _ s1 s2 _ _ hMem h1) fun _ h => ?_
  refine pmo_fwd h (fun h1 => pmo_requireNonDup _ _ s1 s2 _ _ hMem h1) fun _ h => ?_
  refine pmo_fwd h (fun h1 => pmo_requireNonDup _ _ s1 s2 _ _ hMem h1) fun _ h => ?_
  refine pmo_fwd h (fun h1 => pmo_resolveDup _ _ _ _ s1 s2 _ _ hMem h1) fun a5' h => ?_
  exact pmo_pure _ s1 s2 r s' hMem h

private theorem pmo_tradeWithMatcherPrefixUnpack (input : Ptr) :
    PureMemOnly (Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack input) := by
  intro s1 s2 r s' hMem h
  unfold Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack
    LeanSVM.Verify.unpack6 Input.parseStrict6 at h ⊢
  refine pmo_fwd h (fun {y'} {s''} h' => ?_) fun y h => ?_
  · refine pmo_fwd h' (fun h1 => pmo_parse6 input s1 s2 _ _ hMem h1) fun x h' => ?_
    rcases x with ⟨a0, a1, a2, a3, a4, a5, ixS, pid⟩
    dsimp only at h' ⊢
    refine pmo_fwd h' (fun h1 => pmo_requireNonDup _ _ s1 s2 _ _ hMem h1) fun _ h' => ?_
    refine pmo_fwd h' (fun h1 => pmo_requireNonDup _ _ s1 s2 _ _ hMem h1) fun _ h' => ?_
    refine pmo_fwd h' (fun h1 => pmo_requireNonDup _ _ s1 s2 _ _ hMem h1) fun _ h' => ?_
    refine pmo_fwd h' (fun h1 => pmo_requireNonDup _ _ s1 s2 _ _ hMem h1) fun _ h' => ?_
    refine pmo_fwd h' (fun h1 => pmo_requireNonDup _ _ s1 s2 _ _ hMem h1) fun _ h' => ?_
    refine pmo_fwd h' (fun h1 => pmo_requireNonDup _ _ s1 s2 _ _ hMem h1) fun _ h' => ?_
    exact pmo_pure _ s1 s2 y' s'' hMem h'
  exact pmo_pure _ s1 s2 r s' hMem h

private theorem pmo_nextCursor_pure (acc : AccountView) : PureM (AccountView.nextCursor acc) :=
  fun s a s' h => (pmo_nextCursor acc s s a s' rfl h).2

private theorem leg_active_locked_eq (L1 L2 : Leg) (h : L1 = L2) :
    (if L1.active = 0 then 0 else L1.lockedMm.toNat) =
    (if L2.active = 0 then 0 else L2.lockedMm.toNat) := by cases h; rfl

private theorem sum_range_8_eq (f g : Nat → Nat) (h : ∀ j, j < 8 → f j = g j) :
    ((List.range 8).map f).sum = ((List.range 8).map g).sum :=
  congrArg List.sum (List.map_congr_left fun j hj => h j (List.mem_range.mp hj))

private theorem activeLockedSum_eq_legSum (s : SvmState) (p : Ptr) (a : ChainAcct)
    (hSlots : ∀ j : Nat, j < 8 →
      portfolioLayout.readSlotBytes a.data j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    activeLockedSum s p = _root_.Percolator.Verify.TypedChainComposition.legSum Leg.lockedMm a := by
  unfold activeLockedSum _root_.Percolator.Verify.TypedChainComposition.legSum
  rw [show MAX_LEGS.toNat = 8 from rfl]
  exact sum_range_8_eq _ _ (fun j hj => leg_active_locked_eq _ _ (hSlots j hj).symm)

private theorem pflExact_of_readBytes {s : SvmState} {p : Ptr} {a : ChainAcct}
    (hHdr : PortfolioHeader.readBytes a.data = PortfolioHeader.read s p)
    (hSlots : ∀ j : Nat, j < 8 →
      portfolioLayout.readSlotBytes a.data j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    PflExact s p ↔ PflMmExact a := by
  unfold PflExact PflMmExact pflOf
  rw [← hHdr, activeLockedSum_eq_legSum s p a hSlots]

private def inSpanB (base : UInt64) (len : Nat) (x : UInt64) : Bool :=
  decide (base.toNat ≤ x.toNat) && decide (x.toNat < base.toNat + len)

private theorem inSpanB_eq_true (base : UInt64) (len : Nat) (x : UInt64) :
    inSpanB base len x = true ↔ inSpanNat base len x := by
  simp [inSpanB, inSpanNat]

private def cleanAcctState {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    (sPost : SvmState) (i : Fin k) (oldAcct : ChainAcct) : SvmState :=
  let f : UInt64 → UInt8 := fun x =>
    cond (inSpanB (b.dataPtr i.val) oldAcct.data.size x) (sPost.mem x) (b.sPre.mem x)
  { sPost with mem := f }

private theorem cleanAcctState_mem {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    (sPost : SvmState) (i : Fin k) (oldAcct : ChainAcct) (x : UInt64) :
    (cleanAcctState b sPost i oldAcct).mem x =
      cond (inSpanB (b.dataPtr i.val) oldAcct.data.size x) (sPost.mem x) (b.sPre.mem x) := rfl

private theorem commitTx_hdrUnch_acct_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    {sPost : SvmState} {i : Fin k} (hnd : b.nonDup i = true) {oldAcct : ChainAcct}
    (hOld : c.accts (b.key i) = some oldAcct) (hWrt : metaIsWritable metas (b.key i) = true)
    (hHdrU : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) :
    (commitTx c metas signers sPost).accts (b.key i) =
      (commitTx c metas signers (cleanAcctState b sPost i oldAcct)).accts (b.key i) ∧
    MemStackOr b.sPre (cleanAcctState b sPost i oldAcct) (b.inDirtyDataSlots [i.val]) := by
  let sClean := cleanAcctState b sPost i oldAcct
  have hCleanMem : ∀ x, sClean.mem x =
      cond (inSpanB (b.dataPtr i.val) oldAcct.data.size x) (sPost.mem x) (b.sPre.mem x) := fun _ => rfl
  have hiLen := Nat.lt_of_lt_of_le i.isLt b.hLen
  have hNdSpec := b.hNonDup i hnd
  have hCommit1 := commitTx_writable_at_slot c metas signers sPost hWrt hiLen rfl hNdSpec
  have hCommit2 := commitTx_writable_at_slot c metas signers sClean hWrt hiLen rfl hNdSpec
  have hSlotPtrEq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.val = b.slotPtr i.val := rfl
  rw [hSlotPtrEq] at hCommit1 hCommit2
  have hI := b.slot_info hnd
  have hOr : b.acct i = oldAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hOld]
  have hI21 : (b.slotPtr i.val).toNat + 88 + oldAcct.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    rw [← hOr]; exact hI.2.1
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hSzLt : oldAcct.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    rw [← hOr]; exact b.hB.2.1 (b.accMeta i) (List.getElem_mem hiLen)
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hOwnU : ∀ x : UInt64, inSpanNat (b.slotPtr i.val + 40) 32 x → sPost.mem x = b.sPre.mem x := fun x hx => by
    have h40 : (b.slotPtr i.val + 40).toNat = (b.slotPtr i.val).toNat + 40 :=
      u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
    unfold inSpanNat at hx; exact (hHdrU x (by unfold inSpan; rw [h88]; omega)).symm
  have hLenU : ∀ x : UInt64, inSpanNat (b.slotPtr i.val + 80) 8 x → sPost.mem x = b.sPre.mem x := fun x hx => by
    have h80 : (b.slotPtr i.val + 80).toNat = (b.slotPtr i.val).toNat + 80 :=
      u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    unfold inSpanNat at hx; exact (hHdrU x (by unfold inSpan; rw [h88]; omega)).symm
  have hLamU : ∀ x : UInt64, inSpanNat (b.slotPtr i.val + ABI.accLamportsOffset) 8 x → sPost.mem x = b.sPre.mem x := fun x hx => by
    have h72 : (b.slotPtr i.val + ABI.accLamportsOffset).toNat = (b.slotPtr i.val).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    unfold inSpanNat at hx; exact (hHdrU x (by unfold inSpan; rw [h88]; omega)).symm
  have hNotBF : ∀ {x : UInt64}, ¬ inSpanNat (b.dataPtr i.val) oldAcct.data.size x →
      inSpanB (b.dataPtr i.val) oldAcct.data.size x = false := fun h =>
    Bool.eq_false_iff.mpr fun ht => h ((inSpanB_eq_true _ _ _).mp ht)
  have hOwnEq : readPubkey sPost (AccountView.ownerPtr (b.slotPtr i.val)) =
      readPubkey sClean (AccountView.ownerPtr (b.slotPtr i.val)) := by
    apply readPubkey_eq_of_memEqRange (by have : (40 : UInt64).toNat = 40 := rfl; have h40 := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := 40) (by omega); exact by change (b.slotPtr i.val + 40).toNat + 32 ≤ 2 ^ 64; rw [h40]; omega)
    intro x hx
    have h40 := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := 40) (by have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hIn40 : inSpanNat (b.slotPtr i.val + 40) 32 x := by
      change inSpan (b.slotPtr i.val + 40) 32 x at hx; unfold inSpan at hx; unfold inSpanNat; have : (32 : UInt64).toNat = 32 := rfl; omega
    have hNotD : ¬ inSpanNat (b.dataPtr i.val) oldAcct.data.size x := by
      have h40v : (40 : UInt64).toNat = 40 := rfl
      unfold inSpanNat at hIn40 ⊢; rw [h40, h40v] at hIn40; unfold TxSlotBundle.dataPtr; rw [hPD]; omega
    rw [hCleanMem, hNotBF hNotD]; exact hOwnU x hIn40
  have hLamEq : sPost.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) =
      sClean.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) := by
    have h72 : (b.slotPtr i.val + ABI.accLamportsOffset).toNat = (b.slotPtr i.val).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    apply readU64_eq_of_memEqRange (by rw [h72]; omega)
    intro x hx
    have hIn72 : inSpanNat (b.slotPtr i.val + ABI.accLamportsOffset) 8 x := by
      unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega
    have hNotD : ¬ inSpanNat (b.dataPtr i.val) oldAcct.data.size x := by
      unfold inSpanNat at hIn72 ⊢; rw [h72] at hIn72; unfold TxSlotBundle.dataPtr; rw [hPD]; omega
    rw [hCleanMem, hNotBF hNotD]; exact hLamU x hIn72
  have hLenEq1 : sPost.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat oldAcct.data.size := by
    have h80 : (b.slotPtr i.val + 80).toNat = (b.slotPtr i.val).toNat + 80 :=
      u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    have hR := readU64_eq_of_memEqRange (s1 := sPost) (s2 := b.sPre) (a := b.slotPtr i.val + 80)
      (by rw [h80]; omega) (fun x hx => hLenU x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega))
    change sPost.readU64 (b.slotPtr i.val + 80) = _
    rw [hR]; exact hI.2.2.2.2.2.2.1.trans (by rw [hOr])
  have hLenEq2 : sClean.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat oldAcct.data.size := by
    have h80 : (b.slotPtr i.val + 80).toNat = (b.slotPtr i.val).toNat + 80 :=
      u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    have hR := readU64_eq_of_memEqRange (s1 := sClean) (s2 := b.sPre) (a := b.slotPtr i.val + 80)
      (by rw [h80]; omega) (fun x hx => by
        have hNotD : ¬ inSpanNat (b.dataPtr i.val) oldAcct.data.size x := by
          unfold inSpan at hx; unfold inSpanNat; unfold TxSlotBundle.dataPtr; rw [hPD]; have : (8 : UInt64).toNat = 8 := rfl; omega
        rw [hCleanMem, hNotBF hNotD]; rfl)
    change sClean.readU64 (b.slotPtr i.val + 80) = _
    rw [hR]; exact hI.2.2.2.2.2.2.1.trans (by rw [hOr])
  have hLenNat1 : (sPost.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = oldAcct.data.size := by
    rw [hLenEq1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLenNat2 : (sClean.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = oldAcct.data.size := by
    rw [hLenEq2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [hCommit1, hCommit2]; congr 1
    refine chainAcct_ext rfl hOwnEq hLamEq ?_ rfl
    apply byteArray_ext_of_read_eq (by rw [readChainAcctFromSlot_size, readChainAcctFromSlot_size, hLenNat1, hLenNat2])
    intro j hj
    have hjO : j < oldAcct.data.size := by rw [readChainAcctFromSlot_size, hLenNat1] at hj; exact hj
    rw [readChainAcctFromSlot_byte sPost _ _ _ j (by omega),
        readChainAcctFromSlot_byte sClean _ _ _ j (by omega)]
    have hOff := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr i.val)) (k := j) (by rw [hPD]; omega)
    have hIn : inSpanB (b.dataPtr i.val) oldAcct.data.size (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat j) = true :=
      (inSpanB_eq_true _ _ _).mpr (by unfold inSpanNat TxSlotBundle.dataPtr; rw [hOff, hPD]; omega)
    rw [hCleanMem, hIn]; rfl
  · intro x hx
    have hNotD : ¬ inSpanNat (b.dataPtr i.val) oldAcct.data.size x := fun hIn => hx (Or.inr ⟨i, by simp, hnd, by
      unfold inSpanNat at hIn ⊢; rw [hOr]; omega⟩)
    rw [hCleanMem, hNotBF hNotD]; rfl

private theorem dex_readBytes_commitTx_of_hdrUnch {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {sPost : SvmState} {i : Fin k} (hnd : b.nonDup i = true) {oldAcct : ChainAcct}
    (hOld : c.accts (b.key i) = some oldAcct) (hSz : Dex.size.toNat ≤ oldAcct.data.size)
    (hWrt : metaIsWritable metas (b.key i) = true)
    (hHdrU : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧ a'.executable = oldAcct.executable ∧
      Dex.readBytes a'.data = Dex.read sPost (b.dataPtr i.val) := by
  have ⟨hCommitEq, hCleanFrame⟩ := commitTx_hdrUnch_acct_eq b hnd hOld hWrt hHdrU
  obtain ⟨a', hC, hO, hS, hE, hRead⟩ := Dex.readBytes_commitTx b rfl hCleanFrame hnd hOld hSz hWrt
  rw [← hCommitEq] at hC
  have hOr : b.acct i = oldAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hOld]
  have hSv := (b.slot_spanValid hnd).1; rw [hOr] at hSv
  have hSzLt : oldAcct.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    rw [← hOr]; exact b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hSvDex : SpanValid (b.dataPtr i.val) Dex.size :=
    ⟨hSv.1, by have := hSv.2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; have hd : Dex.size.toNat = 136 := rfl; omega⟩
  have hEqRead := Dex.read_eq_of_mem_agree (s1 := sPost) (s2 := cleanAcctState b sPost i oldAcct) hSvDex (by
    intro x hx
    have hIn : inSpanB (b.dataPtr i.val) oldAcct.data.size x = true := (inSpanB_eq_true _ _ _).mpr (by
      unfold inSpan at hx; unfold inSpanNat; have hd : Dex.size.toNat = 136 := rfl; omega)
    simp only [cleanAcctState_mem, hIn, Bool.cond_true])
  rw [hEqRead] at hRead
  exact ⟨a', hC, hO, hS, hE, hRead⟩

private theorem mkt_readBytes_commitTx_of_hdrUnch {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {sPost : SvmState} {i : Fin k} (hnd : b.nonDup i = true) {oldAcct : ChainAcct}
    (hOld : c.accts (b.key i) = some oldAcct) (hSz : Market.size.toNat ≤ oldAcct.data.size)
    (hWrt : metaIsWritable metas (b.key i) = true)
    (hHdrU : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧ a'.executable = oldAcct.executable ∧
      Market.readBytes a'.data = Market.read sPost (b.dataPtr i.val) := by
  have ⟨hCommitEq, hCleanFrame⟩ := commitTx_hdrUnch_acct_eq b hnd hOld hWrt hHdrU
  obtain ⟨a', hC, hO, hS, hE, hRead⟩ := Market.readBytes_commitTx b rfl hCleanFrame hnd hOld hSz hWrt
  rw [← hCommitEq] at hC
  have hOr : b.acct i = oldAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hOld]
  have hSv := (b.slot_spanValid hnd).1; rw [hOr] at hSv
  have hSzLt : oldAcct.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    rw [← hOr]; exact b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hSvMkt : SpanValid (b.dataPtr i.val) Market.size :=
    ⟨hSv.1, by have := hSv.2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; have hm : Market.size.toNat = 464 := rfl; omega⟩
  have hEqRead := Market.read_eq_of_mem_agree (s1 := sPost) (s2 := cleanAcctState b sPost i oldAcct) hSvMkt (by
    intro x hx
    have hIn : inSpanB (b.dataPtr i.val) oldAcct.data.size x = true := (inSpanB_eq_true _ _ _).mpr (by
      unfold inSpan at hx; unfold inSpanNat; have hm : Market.size.toNat = 464 := rfl; omega)
    simp only [cleanAcctState_mem, hIn, Bool.cond_true])
  rw [hEqRead] at hRead
  exact ⟨a', hC, hO, hS, hE, hRead⟩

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
    (hOldP1 : c.accts (b.key iPfl1) = some p1Acct) (hIsP1 : IsPflAcct w.progId p1Acct) (hP1Dex : (pflOf p1Acct).dex = b.key iDex)
    (hOldP2 : c.accts (b.key iPfl2) = some p2Acct) (hIsP2 : IsPflAcct w.progId p2Acct) (hP2Dex : (pflOf p2Acct).dex = b.key iDex)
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
  obtain ⟨wDA, wVA, hwD, hwDl, hwVk, hwBk, hwV, hwVi, hwMint, hwOwn, hwDel, hwBack, hwMk, hwPf⟩ := hInv
  have hSzD : Dex.size.toNat ≤ dAcct.data.size := by rw [hIsD.2.1]; decide
  have hSzP : portfolioLayout.totalSize.toNat ≤ PflOff.size.toNat := by decide
  have hSzP1 : portfolioLayout.totalSize.toNat ≤ p1Acct.data.size := by rw [hIsP1.2.1]; exact hSzP
  have hSzP2 : portfolioLayout.totalSize.toNat ≤ p2Acct.data.size := by rw [hIsP2.2.1]; exact hSzP
  have hSzM : Market.size.toNat = 464 := rfl
  have hSz165 : wVA.data.size = 165 := hwVi.2.1
  have hSz136 : dAcct.data.size = 136 := hIsD.2.1
  have hSz976_1 : p1Acct.data.size = 976 := hIsP1.2.1
  have hSz976_2 : p2Acct.data.size = 976 := hIsP2.2.1
  have hSzWDA : wDA.data.size = 136 := hwDl.2.1
  -- 1. `w.vaultKey` is untouched across `commitTx`.
  have hVaultUnch : (commitTx c metas signers sPost).accts w.vaultKey = some wVA := by
    rw [← hwV]
    apply b.commitTx_untouched_of_memStackOr rfl hMem
    · intro i hnd hKey hMemD
      rcases hDirtyCases i hnd hMemD with rfl | rfl | rfl | hm | ⟨hNeV, _, _⟩
      · have : dAcct = wVA := by have h := hwV; rw [← hKey, hOldD] at h; cases h; rfl
        rw [this, hSz165] at hSz136; cases hSz136
      · have : p1Acct = wVA := by have h := hwV; rw [← hKey, hOldP1] at h; cases h; rfl
        rw [this, hSz165] at hSz976_1; cases hSz976_1
      · have : p2Acct = wVA := by have h := hwV; rw [← hKey, hOldP2] at h; cases h; rfl
        rw [this, hSz165] at hSz976_2; cases hSz976_2
      · obtain ⟨_, _, ⟨mA, hmOld, hmIs, _⟩, _, _⟩ := hMktSpec i hm
        have : mA = wVA := by have h := hwV; rw [← hKey, hmOld] at h; cases h; rfl
        have : mA.data.size = 464 := hmIs.2.1
        rw [‹mA = wVA›, hSz165] at this; cases this
      · exact hNeV hKey
    · intro hNone; rw [hwV] at hNone; cases hNone
  -- 2. Readback helpers on `iDex`, `iPfl1`, `iPfl2`, and `mktSlots`
  have ⟨d', hCD', hOD', hSD', _, hReadD'⟩ := dex_readBytes_commitTx_of_hdrUnch b hNdD hOldD hSzD hWD hHdrD
  have hDPreEq : dexOf dAcct = Dex.read b.sPre (b.dataPtr iDex.val) := by
    have h := Dex.readBytes_eq_read_pre b hNdD (by rw [show b.acct iDex = dAcct by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hOldD]]; exact hSzD)
    unfold TxSlotBundle.acct Chain.acctOrEmpty at h; rw [hOldD] at h; exact h
  have hIsDexD' : IsDexAcct w.progId d' :=
    ⟨hOD'.trans hIsD.1, hSD'.trans hIsD.2.1, by change (dexOf d').magic = _; unfold dexOf; rw [hReadD']; rw [hDPres.1, ← hDPreEq]; exact hIsD.2.2⟩
  have hDexPres' : DexPres (dexOf dAcct) (dexOf d') := by
    unfold dexOf at hDPreEq ⊢; rw [hDPreEq, hReadD']; exact hDPres
  have ⟨p1', hCP1', hOP1', hSP1', _, hHdrP1', hSlotsP1', _⟩ :=
    portfolioLayout.readBytes_commitTx_of_accUnch b hNdP1 hOldP1 hSzP1 hWP1 hHdrP1 (fun _ _ => rfl)
  have ⟨p2', hCP2', hOP2', hSP2', _, hHdrP2', hSlotsP2', _⟩ :=
    portfolioLayout.readBytes_commitTx_of_accUnch b hNdP2 hOldP2 hSzP2 hWP2 hHdrP2 (fun _ _ => rfl)
  have hP1PreBytes := portfolioLayout.readBytes_pre b hNdP1 (by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hOldP1]; exact hSzP1)
  have hP2PreBytes := portfolioLayout.readBytes_pre b hNdP2 (by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hOldP2]; exact hSzP2)
  have hHdrP1'' : PortfolioHeader.readBytes p1'.data = PortfolioHeader.read sPost (b.dataPtr iPfl1.val) := hHdrP1'
  have hHdrP2'' : PortfolioHeader.readBytes p2'.data = PortfolioHeader.read sPost (b.dataPtr iPfl2.val) := hHdrP2'
  have hSlotsP1'' : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes p1'.data j = Leg.read sPost (legPtrAt (b.dataPtr iPfl1.val) (UInt64.ofNat j)) := hSlotsP1'
  have hSlotsP2'' : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes p2'.data j = Leg.read sPost (legPtrAt (b.dataPtr iPfl2.val) (UInt64.ofNat j)) := hSlotsP2'
  have hP1PreHdr : PortfolioHeader.readBytes p1Acct.data = PortfolioHeader.read b.sPre (b.dataPtr iPfl1.val) := by
    have h := hP1PreBytes.1; unfold TxSlotBundle.acct Chain.acctOrEmpty at h; rw [hOldP1] at h; exact h
  have hP2PreHdr : PortfolioHeader.readBytes p2Acct.data = PortfolioHeader.read b.sPre (b.dataPtr iPfl2.val) := by
    have h := hP2PreBytes.1; unfold TxSlotBundle.acct Chain.acctOrEmpty at h; rw [hOldP2] at h; exact h
  have hP1PreSlots : ∀ j < 8, portfolioLayout.readSlotBytes p1Acct.data j = Leg.read b.sPre (legPtrAt (b.dataPtr iPfl1.val) (UInt64.ofNat j)) := by
    intro j hj; have h := hP1PreBytes.2.1 j hj; unfold TxSlotBundle.acct Chain.acctOrEmpty at h; rw [hOldP1] at h; exact h
  have hP2PreSlots : ∀ j < 8, portfolioLayout.readSlotBytes p2Acct.data j = Leg.read b.sPre (legPtrAt (b.dataPtr iPfl2.val) (UInt64.ofNat j)) := by
    intro j hj; have h := hP2PreBytes.2.1 j hj; unfold TxSlotBundle.acct Chain.acctOrEmpty at h; rw [hOldP2] at h; exact h
  have hIsPfl1' : IsPflAcct w.progId p1' :=
    ⟨hOP1'.trans hIsP1.1, hSP1'.trans hIsP1.2.1,
     by change (PortfolioHeader.readBytes p1'.data).magic = _
        rw [hHdrP1'', hP1Pres.1, ← hP1PreHdr]; exact hIsP1.2.2⟩
  have hIsPfl2' : IsPflAcct w.progId p2' :=
    ⟨hOP2'.trans hIsP2.1, hSP2'.trans hIsP2.2.1,
     by change (PortfolioHeader.readBytes p2'.data).magic = _
        rw [hHdrP2'', hP2Pres.1, ← hP2PreHdr]; exact hIsP2.2.2⟩
  have hP1Dex' : (pflOf p1').dex = b.key iDex := by
    change (PortfolioHeader.readBytes p1'.data).dex = _
    rw [hHdrP1'', hP1Pres.2.1, ← hP1PreHdr]; exact hP1Dex
  have hP2Dex' : (pflOf p2').dex = b.key iDex := by
    change (PortfolioHeader.readBytes p2'.data).dex = _
    rw [hHdrP2'', hP2Pres.2.1, ← hP2PreHdr]; exact hP2Dex
  have hP1Mm' : PflMmExact p1Acct → PflMmExact p1' := fun hEx => by
    have hPre := (pflExact_of_readBytes hP1PreHdr hP1PreSlots).mpr hEx
    have hPost := hP1Pres.2.2 hPre
    exact (pflExact_of_readBytes hHdrP1'' hSlotsP1'').mp hPost
  have hP2Mm' : PflMmExact p2Acct → PflMmExact p2' := fun hEx => by
    have hPre := (pflExact_of_readBytes hP2PreHdr hP2PreSlots).mpr hEx
    have hPost := hP2Pres.2.2 hPre
    exact (pflExact_of_readBytes hHdrP2'' hSlotsP2'').mp hPost
  -- 3. Resolve `w.dexKey` account `wDA'`
  have hDexAcct' : ∃ wDA', (commitTx c metas signers sPost).accts w.dexKey = some wDA' ∧
      IsDexAcct w.progId wDA' ∧ (dexOf wDA').quoteMint = (dexOf wDA).quoteMint ∧
      (dexOf wDA').vaultPda = w.vaultKey ∧ DexBucketsConserved (dexOf wDA') ∧
      (dexOf wDA').vaultBalance = (dexOf wDA).vaultBalance := by
    by_cases hIsWD : b.key iDex = w.dexKey
    · have : dAcct = wDA := by have h := hwD; rw [← hIsWD, hOldD] at h; cases h; rfl
      rw [hIsWD] at hCD'
      refine ⟨d', hCD', hIsDexD', ?_, ?_, ?_, ?_⟩
      · rw [hDexPres'.2.1, this]
      · rw [hDexPres'.2.2.1, this, hwVk]
      · exact hDexPres'.2.2.2.2 (by rw [← this] at hwBk; exact hwBk)
      · rw [hDexPres'.2.2.2.1, this]
    · have hwD' : (commitTx c metas signers sPost).accts w.dexKey = some wDA := by
        rw [← hwD]
        apply b.commitTx_untouched_of_memStackOr rfl hMem
        · intro i hnd hKey hMemD
          rcases hDirtyCases i hnd hMemD with rfl | rfl | rfl | hm | ⟨_, ⟨oa, hoa, hoNe⟩, _⟩
          · exact hIsWD hKey
          · have : p1Acct = wDA := by have h := hwD; rw [← hKey, hOldP1] at h; cases h; rfl
            rw [this, hSzWDA] at hSz976_1; cases hSz976_1
          · have : p2Acct = wDA := by have h := hwD; rw [← hKey, hOldP2] at h; cases h; rfl
            rw [this, hSzWDA] at hSz976_2; cases hSz976_2
          · obtain ⟨_, _, ⟨mA, hmOld, hmIs, _⟩, _, _⟩ := hMktSpec i hm
            have : mA = wDA := by have h := hwD; rw [← hKey, hmOld] at h; cases h; rfl
            have : mA.data.size = 464 := hmIs.2.1
            rw [‹mA = wDA›, hSzWDA] at this; cases this
          · have : oa = wDA := by have h := hwD; rw [← hKey, hoa] at h; cases h; rfl
            exact hoNe (this ▸ hwDl.1)
        · intro hNone; rw [hwD] at hNone; cases hNone
      exact ⟨wDA, hwD', hwDl, rfl, hwVk, hwBk, rfl⟩
  obtain ⟨wDA', hwD', hwDl', hwMint', hwVk', hwBk', hwVBal'⟩ := hDexAcct'
  -- 4. Market preservation across `commitTx` for any slot `k`
  have hMagNe_Dex : MAGIC_DEX ≠ MAGIC_MRET := by decide
  have hMagNe_Mkt : MAGIC_MARKET ≠ MAGIC_MRET := by decide
  have hMagNe_Pfl : MAGIC_PORTFOLIO ≠ MAGIC_MRET := by decide
  have hMagNe_Clo : MAGIC_CLOSED ≠ MAGIC_MRET := by decide
  have hMagNe_DM : MAGIC_MARKET ≠ MAGIC_DEX := by decide
  have hMagNe_DP : MAGIC_PORTFOLIO ≠ MAGIC_DEX := by decide
  have hMagNe_DC : MAGIC_CLOSED ≠ MAGIC_DEX := by decide
  have hMagNe_MP : MAGIC_PORTFOLIO ≠ MAGIC_MARKET := by decide
  have hMagNe_MC : MAGIC_CLOSED ≠ MAGIC_MARKET := by decide
  have hMagNe_PC : MAGIC_CLOSED ≠ MAGIC_PORTFOLIO := by decide
  have hNotDirtySize0 : ∀ key, c.accts key = none →
      (∀ i : Fin k, b.nonDup i = true → i.val ∈ dirty → b.key i ≠ key) →
      ∀ a', (commitTx c metas signers sPost).accts key = some a' → a'.data.size = 0 := by
    intro key hNone hNoHit a' hSome'
    rcases commitTx_accts_cases c metas signers sPost key with hEq | ⟨j, hj, hkj, _, hndJ, hCommitJ⟩
    · rw [hNone] at hEq; rw [hEq] at hSome'; cases hSome'
    · rw [hSome'] at hCommitJ; cases hCommitJ
      rw [readChainAcctFromSlot_size]
      have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hI := serializeTx_slot_info c metas signers ix w.progId b.hB hj hndJ
      dsimp only at hI
      have hOrNone : Chain.acctOrEmpty c (metas[j]'hj).key = emptyChainAcct key 0 := by
        unfold Chain.acctOrEmpty emptyChainAcct; rw [hkj, hNone]
      have hSz0 : (Chain.acctOrEmpty c (metas[j]'hj).key).data.size = 0 := by rw [hOrNone]; rfl
      rw [hSz0] at hI
      have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
        u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
      have hAgree : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
          b.sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) := by
        apply readU64_eq_of_memEqRange (by change (accPtr _ _ j + 80).toNat + 8 ≤ 2 ^ 64; rw [h80]; omega)
        intro x hx
        have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
            (Chain.acctOrEmpty c (metas[j]'hj).key).data.size x := by
          rw [hSz0]; unfold inSlotFull inSpanNat; change inSpan (accPtr _ _ j + 80) 8 x at hx
          unfold inSpan at hx; rw [h80] at hx; have h8 : (8 : UInt64).toNat = 8 := rfl; omega
        apply hMem x
        rintro (hSt | ⟨i, hiMem, hiNd, hiIn⟩)
        · unfold inSlotFull inSpanNat at hInJ; omega
        · by_cases hEq : i.val = j
          · exact hNoHit i hiNd hiMem (by unfold TxSlotBundle.key TxSlotBundle.accMeta; simp only [hEq, hkj])
          · exact inSlotFull_disjoint_of_ne c metas signers ix w.progId b.hB
              (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hEq (b.hNonDup i hiNd) hndJ hInJ hiIn
      rw [hAgree]; change ((serializeTx c metas signers ix w.progId).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat = 0
      rw [hI.2.2.2.2.2.2.1]; rfl
  have hCommitUntouchedIfOld : ∀ {key : Pubkey} {old : ChainAcct},
      c.accts key = some old →
      (∀ i : Fin k, b.nonDup i = true → i.val ∈ dirty → b.key i ≠ key) →
      (commitTx c metas signers sPost).accts key = some old := by
    intro key old hOld hNoHit
    rw [← hOld]
    exact b.commitTx_untouched_of_memStackOr rfl hMem (fun i hnd hKey hMemD => hNoHit i hnd hMemD hKey)
      (fun hNone => by rw [hOld] at hNone; cases hNone)
  have hMkts' : ∀ key a', (commitTx c metas signers sPost).accts key = some a' →
      IsMktAcct w.progId a' → (mktOf a').dex = w.dexKey → MktGlobalInv (mktOf a') := by
    intro key a' hSome' hIsM' hMktDex'
    by_cases hHit : ∃ i : Fin k, i.val ∈ dirty ∧ b.nonDup i = true ∧ b.key i = key
    · obtain ⟨i, hiMem, hiNd, hiKey⟩ := hHit
      rcases hDirtyCases i hiNd hiMem with rfl | rfl | rfl | hm | ⟨_, _, hMret⟩
      · rw [hiKey] at hCD'; rw [hCD'] at hSome'; cases hSome'
        have h136 : d'.data.size = 136 := hIsDexD'.2.1
        have h464 : d'.data.size = 464 := hIsM'.2.1; omega
      · rw [hiKey] at hCP1'; rw [hCP1'] at hSome'; cases hSome'
        have h976 : p1'.data.size = 976 := hIsPfl1'.2.1
        have h464 : p1'.data.size = 464 := hIsM'.2.1; omega
      · rw [hiKey] at hCP2'; rw [hCP2'] at hSome'; cases hSome'
        have h976 : p2'.data.size = 976 := hIsPfl2'.2.1
        have h464 : p2'.data.size = 464 := hIsM'.2.1; omega
      · obtain ⟨hmNd, hmW, ⟨mA, hmOld, hmIs, _⟩, hHdrM, hMPres⟩ := hMktSpec i hm
        have hSzMkt : Market.size.toNat ≤ mA.data.size := by rw [hmIs.2.1]; decide
        have ⟨m', hCM', _, _, _, hReadM'⟩ := mkt_readBytes_commitTx_of_hdrUnch b hmNd hmOld hSzMkt hmW hHdrM
        rw [hiKey] at hCM'; rw [hCM'] at hSome'
        have hmEq : m' = a' := Option.some.inj hSome'
        have hMPreEq : mktOf mA = Market.read b.sPre (b.dataPtr i.val) := by
          have h := Market.readBytes_eq_read_pre b hmNd (by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hmOld]; exact hSzMkt)
          unfold TxSlotBundle.acct Chain.acctOrEmpty at h; rw [hmOld] at h; exact h
        have hMktPres' : MktPres (mktOf mA) (mktOf a') := by
          rw [← hmEq]; change MktPres (mktOf mA) (Market.readBytes m'.data)
          rw [hMPreEq, hReadM']; exact hMPres
        have hOldDexW : (mktOf mA).dex = w.dexKey := hMktPres'.2.1.symm.trans hMktDex'
        exact hMktPres'.2.2.2.2.2.2.2 (hwMk key mA (by rw [← hiKey]; exact hmOld) hmIs hOldDexW)
      · rw [← hiKey] at hSome'
        rcases hMret a' hSome' with hLt | hMag
        · have h464 : a'.data.size = 464 := hIsM'.2.1; omega
        · exact absurd (hMag.symm.trans hIsM'.2.2) hMagNe_Mkt.symm
    · have hNoHit : ∀ i : Fin k, b.nonDup i = true → i.val ∈ dirty → b.key i ≠ key :=
        fun i hnd hMemD hKey => hHit ⟨i, hMemD, hnd, hKey⟩
      cases hOldK : c.accts key with
      | none =>
        have h0 := hNotDirtySize0 key hOldK hNoHit a' hSome'
        have h464 : a'.data.size = 464 := hIsM'.2.1; omega
      | some old =>
        rw [hCommitUntouchedIfOld hOldK hNoHit] at hSome'
        have holdEq : old = a' := Option.some.inj hSome'
        rw [← holdEq]
        exact hwMk key old hOldK (holdEq ▸ hIsM') (holdEq ▸ hMktDex')
  have hPfls' : ∀ key a', (commitTx c metas signers sPost).accts key = some a' →
      IsPflAcct w.progId a' → (pflOf a').dex = w.dexKey → PflMmExact a' := by
    intro key a' hSome' hIsP' hPflDex'
    by_cases hHit : ∃ i : Fin k, i.val ∈ dirty ∧ b.nonDup i = true ∧ b.key i = key
    · obtain ⟨i, hiMem, hiNd, hiKey⟩ := hHit
      rcases hDirtyCases i hiNd hiMem with rfl | rfl | rfl | hm | ⟨_, _, hMret⟩
      · rw [hiKey] at hCD'; rw [hCD'] at hSome'; cases hSome'
        have h136 : d'.data.size = 136 := hIsDexD'.2.1
        have h976 : d'.data.size = 976 := hIsP'.2.1; omega
      · rw [hiKey] at hCP1'; rw [hCP1'] at hSome'; cases hSome'
        have hOldDexW : (pflOf p1Acct).dex = w.dexKey := by rw [hP1Dex, ← hP1Dex']; exact hPflDex'
        exact hP1Mm' (hwPf key p1Acct (by rw [← hiKey]; exact hOldP1) hIsP1 hOldDexW)
      · rw [hiKey] at hCP2'; rw [hCP2'] at hSome'; cases hSome'
        have hOldDexW : (pflOf p2Acct).dex = w.dexKey := by rw [hP2Dex, ← hP2Dex']; exact hPflDex'
        exact hP2Mm' (hwPf key p2Acct (by rw [← hiKey]; exact hOldP2) hIsP2 hOldDexW)
      · obtain ⟨hmNd, hmW, ⟨mA, hmOld, hmIs, _⟩, hHdrM, _⟩ := hMktSpec i hm
        have hSzMkt : Market.size.toNat ≤ mA.data.size := by rw [hmIs.2.1]; decide
        have ⟨m', hCM', _, hSM', _, _⟩ := mkt_readBytes_commitTx_of_hdrUnch b hmNd hmOld hSzMkt hmW hHdrM
        rw [hiKey] at hCM'; rw [hCM'] at hSome'
        have hmEq : m' = a' := Option.some.inj hSome'
        have h464 : a'.data.size = 464 := hmEq ▸ hSM'.trans hmIs.2.1
        have h976 : a'.data.size = 976 := hIsP'.2.1; omega
      · rw [← hiKey] at hSome'
        rcases hMret a' hSome' with hLt | hMag
        · have h976 : a'.data.size = 976 := hIsP'.2.1; omega
        · exact absurd (hMag.symm.trans hIsP'.2.2) hMagNe_Pfl.symm
    · have hNoHit : ∀ i : Fin k, b.nonDup i = true → i.val ∈ dirty → b.key i ≠ key :=
        fun i hnd hMemD hKey => hHit ⟨i, hMemD, hnd, hKey⟩
      cases hOldK : c.accts key with
      | none =>
        have h0 := hNotDirtySize0 key hOldK hNoHit a' hSome'
        have h976 : a'.data.size = 976 := hIsP'.2.1; omega
      | some old =>
        rw [hCommitUntouchedIfOld hOldK hNoHit] at hSome'
        have holdEq : old = a' := Option.some.inj hSome'
        rw [← holdEq]
        exact hwPf key old hOldK (holdEq ▸ hIsP') (holdEq ▸ hPflDex')
  have hInv' : w.Inv (commitTx c metas signers sPost) :=
    ⟨wDA', wVA, hwD', hwDl', hwVk', hwBk', hVaultUnch, hwVi,
     hwMint'.symm ▸ hwMint, hwOwn, hwDel,
     by rw [← hwVBal'] at hwBack; exact hwBack, hMkts', hPfls'⟩
  have hFrozen' : w.Frozen c (commitTx c metas signers sPost) := by
    refine ⟨?_, ?_, ?_⟩
    · intro dA_in hGetD _
      rw [hwD] at hGetD; cases hGetD
      exact ⟨wDA', hwD', hwDl', hwMint', hwVk'.trans hwVk.symm⟩
    · intro key a hGet hIsM hDex
      by_cases hHit : ∃ i : Fin k, i.val ∈ dirty ∧ b.nonDup i = true ∧ b.key i = key
      · obtain ⟨i, hiMem, hiNd, hiKey⟩ := hHit
        rcases hDirtyCases i hiNd hiMem with rfl | rfl | rfl | hm | ⟨_, ⟨oa, hoa, hoNe⟩, _⟩
        · have : a = dAcct := by have h := hGet; rw [← hiKey, hOldD] at h; cases h; rfl
          have h136 : a.data.size = 136 := this ▸ hSz136
          have h464 : a.data.size = 464 := hIsM.2.1; omega
        · have : a = p1Acct := by have h := hGet; rw [← hiKey, hOldP1] at h; cases h; rfl
          have h976 : a.data.size = 976 := this ▸ hSz976_1
          have h464 : a.data.size = 464 := hIsM.2.1; omega
        · have : a = p2Acct := by have h := hGet; rw [← hiKey, hOldP2] at h; cases h; rfl
          have h976 : a.data.size = 976 := this ▸ hSz976_2
          have h464 : a.data.size = 464 := hIsM.2.1; omega
        · obtain ⟨hmNd, hmW, ⟨mA, hmOld, hmIs, _⟩, hHdrM, hMPres⟩ := hMktSpec i hm
          have heqM : mA = a := by have h := hGet; rw [← hiKey, hmOld] at h; cases h; rfl
          subst heqM
          have hSzMkt : Market.size.toNat ≤ mA.data.size := by rw [hmIs.2.1]; decide
          have ⟨m', hCM', hOM', hSM', _, hReadM'⟩ := mkt_readBytes_commitTx_of_hdrUnch b hmNd hmOld hSzMkt hmW hHdrM
          have hMPreEq : mktOf mA = Market.read b.sPre (b.dataPtr i.val) := by
            have h := Market.readBytes_eq_read_pre b hmNd (by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hmOld]; exact hSzMkt)
            unfold TxSlotBundle.acct Chain.acctOrEmpty at h; rw [hmOld] at h; exact h
          have hMktPres' : MktPres (mktOf mA) (mktOf m') := by
            change MktPres (mktOf mA) (Market.readBytes m'.data); rw [hMPreEq, hReadM']; exact hMPres
          rw [hiKey] at hCM'
          refine ⟨m', hCM', Or.inl ⟨⟨hOM'.trans hIsM.1, hSM'.trans hIsM.2.1, hMktPres'.1.trans hIsM.2.2⟩,
            hMktPres'.2.1.trans hDex, hMktPres'.2.2.2.2.2.2.1⟩⟩
        · have : oa = a := by have h := hGet; rw [← hiKey, hoa] at h; cases h; rfl
          exact absurd (this ▸ hIsM.1) hoNe
      · have hNoHit : ∀ i : Fin k, b.nonDup i = true → i.val ∈ dirty → b.key i ≠ key :=
          fun i hnd hMemD hKey => hHit ⟨i, hMemD, hnd, hKey⟩
        exact ⟨a, hCommitUntouchedIfOld hGet hNoHit, Or.inl ⟨hIsM, hDex, rfl⟩⟩
    · intro key a hGet hIsR
      have hNoHit : ∀ i : Fin k, b.nonDup i = true → i.val ∈ dirty → b.key i ≠ key := by
        intro i hiNd hiMem hiKey
        rcases hDirtyCases i hiNd hiMem with rfl | rfl | rfl | hm | ⟨_, ⟨oa, hoa, hoNe⟩, _⟩
        · have : a = dAcct := by have h := hGet; rw [← hiKey, hOldD] at h; cases h; rfl
          rw [← this] at hIsD
          exact hMagNe_DC (hIsR.2.2.symm.trans hIsD.2.2)
        · have : a = p1Acct := by have h := hGet; rw [← hiKey, hOldP1] at h; cases h; rfl
          rw [← this] at hIsP1
          exact hMagNe_PC (hIsR.2.2.symm.trans hIsP1.2.2)
        · have : a = p2Acct := by have h := hGet; rw [← hiKey, hOldP2] at h; cases h; rfl
          rw [← this] at hIsP2
          exact hMagNe_PC (hIsR.2.2.symm.trans hIsP2.2.2)
        · obtain ⟨_, _, ⟨mA, hmOld, hmIs, _⟩, _, _⟩ := hMktSpec i hm
          have : a = mA := by have h := hGet; rw [← hiKey, hmOld] at h; cases h; rfl
          rw [← this] at hmIs
          exact hMagNe_MC (hIsR.2.2.symm.trans hmIs.2.2)
        · have : oa = a := by have h := hGet; rw [← hiKey, hoa] at h; cases h; rfl
          exact hoNe (this ▸ hIsR.1)
      exact ⟨a, hCommitUntouchedIfOld hGet hNoHit, hIsR⟩
  have hS_eq : w.splBal (commitTx c metas signers sPost) = w.splBal c := by
    unfold TypedWorld.splBal Chain.acctOrEmpty; rw [hVaultUnch, hwV]
  have hV_eq : w.vaultBal (commitTx c metas signers sPost) = w.vaultBal c := by
    unfold TypedWorld.vaultBal Chain.acctOrEmpty; rw [hwD', hwD]; exact congrArg UInt64.toNat hwVBal'
  exact ⟨hInv', hFrozen', by rw [hS_eq, hV_eq]; exact Nat.le_refl _, fun _ => by rw [hS_eq]; exact Nat.le_refl _⟩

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
  have hin : ∀ x, QuadWall (b.dataPtr iD.val) (b.dataPtr iM.val) (b.dataPtr iPL.val) (b.dataPtr iPS.val) x →
      b.inDirtyDataSlots dirty x := by
    intro x hx
    have hInS : ∀ {idx : Fin k} {sz : UInt64}, b.nonDup idx = true → idx.val ∈ dirty →
        sz.toNat ≤ (b.acct idx).data.size → inSpan (b.dataPtr idx.val) sz x → b.inDirtyDataSlots dirty x := by
      intro idx sz hnd hmem hle hsp
      exact ⟨idx, hmem, hnd, by unfold inSpan at hsp; unfold inSpanNat; omega⟩
    rcases hx with h | h | h | h
    · exact hInS hNdD hiD hSzD h
    · exact hInS hNdM hiM hSzM h
    · exact hInS hNdPL hiPL hSzPL h
    · exact hInS hNdPS hiPS hSzPS h
  exact (hMem.weaken (Nat.le_refl _) hin).to_memStackOr hPreSp

private theorem stackAlloc_stepB {sz : UInt64} {s s' : SvmState} {p : Ptr}
    (hFit : ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat ≤ s.stackSp.toNat)
    (h : stackAlloc sz s = .ok p s') :
    StepOKB s s' ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat := by
  obtain ⟨rfl, hs'⟩ := (stackAlloc_ok_iff _ _ _ _).mp h
  rw [hs']
  have hSub := u64_sub_toNat_noWrap hFit
  refine ⟨⟨by rw [hSub]; exact Nat.le_refl _, by rw [hSub]; exact Nat.sub_le _ _⟩, fun _ _ => rfl, rfl⟩

private theorem mkt_dex_of_req {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    {iM iD : Fin k} (hndM : b.nonDup iM = true) (hndD : b.nonDup iD = true)
    {mA : ChainAcct} (hmSome : c.accts (b.key iM) = some mA) (hmSz : Market.size.toNat ≤ mA.data.size)
    (hReq : readPubkey b.sPre (b.dataPtr iM.val + Market.dexOff) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr iD.val))) :
    (mktOf mA).dex = b.key iD := by
  have hPre := Market.readBytes_eq_read_pre b hndM
    (by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hmSome]; exact hmSz)
  unfold TxSlotBundle.acct Chain.acctOrEmpty at hPre; rw [hmSome] at hPre; dsimp only at hPre
  unfold mktOf; rw [hPre, ← b.lift_read_keyPtr hndD]; exact hReq

private theorem pfl_dex_of_req {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    {iP iD : Fin k} (hndP : b.nonDup iP = true) (hndD : b.nonDup iD = true)
    {pA : ChainAcct} (hpSome : c.accts (b.key iP) = some pA) (hpSz : PflOff.size.toNat ≤ pA.data.size)
    (hReq : readPubkey b.sPre (b.dataPtr iP.val + PortfolioHeader.dexOff) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr iD.val))) :
    (pflOf pA).dex = b.key iD := by
  have hPflGe : PortfolioHeader.size.toNat ≤ pA.data.size :=
    Nat.le_trans (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) hpSz
  have hPre := PortfolioHeader.readBytes_eq_read_pre b hndP
    (by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hpSome]; exact hPflGe)
  unfold TxSlotBundle.acct Chain.acctOrEmpty at hPre; rw [hpSome] at hPre; dsimp only at hPre
  unfold pflOf; change (PortfolioHeader.readBytes pA.data).dex = _
  rw [hPre, ← b.lift_read_keyPtr hndD]; exact hReq

private theorem PflPres.of_sPreCpi {d m p : Ptr} (pf : PFrame d m p)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) (hCpi : VerifyCpiHandler)
    {s' : SvmState} (h : PflPres (b.sPreCpi hCpi) s' p) : PflPres b.sPre s' p := by
  have hm := b.sPreCpi_mem hCpi
  have hHdr : PortfolioHeader.read (b.sPreCpi hCpi) p = PortfolioHeader.read b.sPre p :=
    PortfolioHeader.read_eq_of_mem_agree (pf.leg (by decide : (0 : UInt64).toNat < 8)).vp
      (fun x _ => congrFun hm x)
  have hLegs : ∀ j : UInt64, j.toNat < 8 →
      Leg.read (b.sPreCpi hCpi) (legPtrAt p j) = Leg.read b.sPre (legPtrAt p j) :=
    fun j hj => Leg.read_eq_of_mem_agree (pf.leg hj).vl (fun x _ => congrFun hm x)
  refine ⟨h.1.trans (congrArg PortfolioHeader.magic hHdr),
    h.2.1.trans (congrArg PortfolioHeader.dex hHdr), fun hx => h.2.2 ?_⟩
  unfold PflExact at hx ⊢
  rw [hHdr, activeLockedSum_eq_of_unchanged hLegs]
  exact hx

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
    (hRun : (do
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
            (AccountView.dataPtr (b.tx.slotPtr 2)) (AccountView.dataPtr (b.tx.slotPtr 4)) args)
      (b.tx.sPreCpi hCpi) = .ok () sPost) :
    DexPres (Dex.read b.tx.sPre (b.tx.dataPtr 0)) (Dex.read sPost (b.tx.dataPtr 0)) ∧
    MktPres (Market.read b.tx.sPre (b.tx.dataPtr 1)) (Market.read sPost (b.tx.dataPtr 1)) ∧
    PflPres b.tx.sPre sPost (b.tx.dataPtr 2) ∧
    PflPres b.tx.sPre sPost (b.tx.dataPtr 4) ∧
    MemStackOr b.tx.sPre sPost (b.tx.inDirtyDataSlots [0, 1, 2, 4]) := by
  have hCpiSp : (b.tx.sPreCpi hCpi).stackSp = STACK_MEM_HI := rfl
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have h8v : (8 : UInt64).toNat = 8 := rfl
  have h40v : (40 : UInt64).toNat = 40 := rfl
  have h0v : (0 : UInt64).toNat = 0 := rfl
  pbind' hRun mktArr sA hAllocA
  have hAl8 : (8 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8 = 8 := by decide
  have hStA : StepOKB (b.tx.sPreCpi hCpi) sA 8 := by
    have := stackAlloc_stepB (sz := 8) (by rw [hAl8, h8v, hCpiSp, hHiVal]; decide) hAllocA
    rw [hAl8] at this; exact this
  pbind' hRun _ sA0 hStoreA
  have hStA0 : StepOKB (b.tx.sPreCpi hCpi) sA0 8 := by
    have hSub : sA0.stackSp = sA.stackSp ∧ sA0.slot = sA.slot ∧
        MemBelowBoundOr STACK_MEM_HI.toNat sA sA0 (fun _ => False) := by
      have h8m : mktArr.toNat + (0 : UInt64).toNat + 8 ≤ STACK_MEM_HI.toNat := by
        obtain ⟨rfl, _⟩ := (stackAlloc_ok_iff _ _ _ _).mp hAllocA
        have h8le : (8 : UInt64).toNat ≤ (b.tx.sPreCpi hCpi).stackSp.toNat := by rw [h8v, hCpiSp, hHiVal]; decide
        rw [hAl8]; rw [u64_sub_toNat_noWrap h8le, hCpiSp, hHiVal, h8v, h0v]; omega
      have hss := stackStoreU64_below (Nat.le_refl _) h8m hStoreA
      exact ⟨hss.2.1, hss.2.2, hss.1⟩
    exact ⟨⟨by rw [hSub.1]; exact hStA.1.1, by rw [hSub.1]; exact hStA.1.2⟩,
      fun x hx => (hSub.2.2 x (by simpa [hCpiSp] using hx)).trans (hStA.2.1 x hx),
      hSub.2.1.trans hStA.2.2⟩
  pbind' hRun freshCtx sB hAllocB
  have hAl40 : (40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have hSpA0 : STACK_MEM_HI.toNat - 8 ≤ sA0.stackSp.toNat ∧ sA0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have hA0Lo := hStA0.1.1; have hA0Hi := hStA0.1.2; rw [hCpiSp] at hA0Lo hA0Hi; exact ⟨hA0Lo, hA0Hi⟩
  have h40leA0 : (40 : UInt64).toNat ≤ sA0.stackSp.toNat := by
    rw [h40v]; have h := hSpA0.1; rw [hHiVal] at h; omega
  have hStB : StepOKB sA0 sB 40 := by
    have := stackAlloc_stepB (sz := 40) (by rw [hAl40]; exact h40leA0) hAllocB
    rw [hAl40] at this; exact this
  have hSt0B := hStA0.trans hStB
  have hWr64Below : ∀ (cap : Nat) {sa sb : SvmState} {p off v : UInt64},
      p.toNat + off.toNat + 8 ≤ STACK_MEM_HI.toNat →
      StepOKB (b.tx.sPreCpi hCpi) sa cap → storeU64 p off v sa = .ok () sb →
      StepOKB (b.tx.sPreCpi hCpi) sb cap := by
    intro cap sa sb p off v hFit hPre hSt
    have hss := stackStoreU64_below (Nat.le_refl _) hFit hSt
    exact ⟨⟨by rw [hss.2.1]; exact hPre.1.1, by rw [hss.2.1]; exact hPre.1.2⟩,
      fun x hx => (hss.1 x (by simpa [hCpiSp] using hx)).trans (hPre.2.1 x hx),
      hss.2.2.trans hPre.2.2⟩
  have hWr8Below : ∀ (cap : Nat) {sa sb : SvmState} {p off : UInt64} {v : UInt8},
      p.toNat + off.toNat < STACK_MEM_HI.toNat →
      StepOKB (b.tx.sPreCpi hCpi) sa cap → storeU8 p off v sa = .ok () sb →
      StepOKB (b.tx.sPreCpi hCpi) sb cap := by
    intro cap sa sb p off v hFit hPre hSt
    have hss := stackStoreU8_below (Nat.le_refl _) hFit hSt
    exact ⟨⟨by rw [hss.2.1]; exact hPre.1.1, by rw [hss.2.1]; exact hPre.1.2⟩,
      fun x hx => (hss.1 x (by simpa [hCpiSp] using hx)).trans (hPre.2.1 x hx),
      hss.2.2.trans hPre.2.2⟩
  have hFcEq : freshCtx = sA0.stackSp - 40 := by
    have h := ((stackAlloc_ok_iff _ _ _ _).mp hAllocB).1; rw [hAl40] at h; exact h
  have hFcBounds : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [hFcEq, u64_sub_toNat_noWrap h40leA0, h40v]
    have h1 := hSpA0.2; have h2 := h40leA0; rw [h40v] at h2; omega
  pbind' hRun _ sB0 hb0; have hStB0 := hWr64Below 48 (by omega) hSt0B hb0
  pbind' hRun _ sB1 hb1; have hStB1 := hWr64Below 48 (by have : (8 : UInt64).toNat = 8 := rfl; omega) hStB0 hb1
  pbind' hRun _ sB2 hb2; have hStB2 := hWr64Below 48 (by have : (16 : UInt64).toNat = 16 := rfl; omega) hStB1 hb2
  pbind' hRun _ sB3 hb3; have hStB3 := hWr64Below 48 (by have : (24 : UInt64).toNat = 24 := rfl; omega) hStB2 hb3
  pbind' hRun _ sB4 hb4; have hStB4 := hWr64Below 48 (by have : (32 : UInt64).toNat = 32 := rfl; omega) hStB3 hb4
  pbind' hRun args sC hAllocC
  have hSpB4 : STACK_MEM_HI.toNat - 48 ≤ sB4.stackSp.toNat ∧ sB4.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have hB4Lo := hStB4.1.1; have hB4Hi := hStB4.1.2; rw [hCpiSp] at hB4Lo hB4Hi; exact ⟨hB4Lo, hB4Hi⟩
  have h40leB4 : (40 : UInt64).toNat ≤ sB4.stackSp.toNat := by
    rw [h40v]; have h := hSpB4.1; rw [hHiVal] at h; omega
  have hStC : StepOKB sB4 sC 40 := by
    have := stackAlloc_stepB (sz := 40) (by rw [hAl40]; exact h40leB4) hAllocC
    rw [hAl40] at this; exact this
  have hSt0C : StepOKB (b.tx.sPreCpi hCpi) sC 88 := by
    refine ⟨⟨by have hLo := hStC.1.1; have hB4 := hSpB4.1; rw [hCpiSp]; omega,
             by rw [hCpiSp]; exact Nat.le_trans hStC.1.2 hSpB4.2⟩,
      fun x hx => (hStC.2.1 x (by
        rintro (hl | hf)
        · exact hx (Or.inl (Nat.lt_of_lt_of_le hl (by rw [hCpiSp]; exact hSpB4.2)))
        · exact hf)).trans (hStB4.2.1 x hx),
      hStC.2.2.trans hStB4.2.2⟩
  have hArgsEq : args = sB4.stackSp - 40 := by
    have h := ((stackAlloc_ok_iff _ _ _ _).mp hAllocC).1; rw [hAl40] at h; exact h
  have hArgsBounds : args.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [hArgsEq, u64_sub_toNat_noWrap h40leB4, h40v]
    have h1 := hSpB4.2; have h2 := h40leB4; rw [h40v] at h2; omega
  pbind' hRun _ sC0 hc0; have hStC0 := hWr64Below 88 (by omega) hSt0C hc0
  pbind' hRun _ sC1 hc1; have hStC1 := hWr64Below 88 (by have : (8 : UInt64).toNat = 8 := rfl; omega) hStC0 hc1
  pbind' hRun _ sC2 hc2; have hStC2 := hWr8Below 88 (by have : (9 : UInt64).toNat = 9 := rfl; omega) hStC1 hc2
  pbind' hRun _ sC3 hc3; have hStC3 := hWr64Below 88 (by have : (16 : UInt64).toNat = 16 := rfl; omega) hStC2 hc3
  pbind' hRun _ sC4 hc4; have hStC4 := hWr64Below 88 (by have : (24 : UInt64).toNat = 24 := rfl; omega) hStC3 hc4
  pbind' hRun _ sPreCore hc5; have hStPreCore := hWr64Below 88 (by have : (32 : UInt64).toNat = 32 := rfl; omega) hStC4 hc5
  have hUnPre := hStPreCore.quad_unchanged qf (by rw [hCpiSp]; exact Nat.le_refl _)
  have hSpCore : StackRoom sPreCore 2600 := hStPreCore.1.room_after (need := 2600) (k := 88)
    ⟨by rw [hCpiSp, hHiVal]; decide, by rw [hCpiSp]; exact Nat.le_refl _⟩
  have hLift : ∀ {W : Type},
      DexPres (Dex.read sPreCore (b.tx.dataPtr 0)) (Dex.read sPost (b.tx.dataPtr 0)) →
      MktPres (Market.read sPreCore (b.tx.dataPtr 1)) (Market.read sPost (b.tx.dataPtr 1)) →
      PflPres sPreCore sPost (b.tx.dataPtr 2) → PflPres sPreCore sPost (b.tx.dataPtr 4) →
      MemBelowSpOr sPreCore sPost (QuadWall (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4)) →
      DexPres (Dex.read b.tx.sPre (b.tx.dataPtr 0)) (Dex.read sPost (b.tx.dataPtr 0)) ∧
      MktPres (Market.read b.tx.sPre (b.tx.dataPtr 1)) (Market.read sPost (b.tx.dataPtr 1)) ∧
      PflPres b.tx.sPre sPost (b.tx.dataPtr 2) ∧
      PflPres b.tx.sPre sPost (b.tx.dataPtr 4) ∧
      MemStackOr b.tx.sPre sPost (b.tx.inDirtyDataSlots [0, 1, 2, 4]) := by
    intro _ hD hM hPL hPS hMem
    have hMemCpi : MemBelowSpOr (b.tx.sPreCpi hCpi) sPost
        (QuadWall (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4)) :=
      MemBelowSpOr.trans hStPreCore.weaken hStPreCore.1.2 hMem
    have hMemPre : MemBelowBoundOr b.tx.sPre.stackSp.toNat b.tx.sPre sPost
        (QuadWall (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4)) := by
      intro x hx; exact (hMemCpi x hx).trans (congrFun (b.tx.sPreCpi_mem hCpi) x)
    have hm := b.tx.sPreCpi_mem hCpi
    have hDR : Dex.read (b.tx.sPreCpi hCpi) (b.tx.dataPtr 0) = Dex.read b.tx.sPre (b.tx.dataPtr 0) :=
      Dex.read_eq_of_mem_agree qf.pfL.vd (fun x _ => congrFun hm x)
    have hMR : Market.read (b.tx.sPreCpi hCpi) (b.tx.dataPtr 1) = Market.read b.tx.sPre (b.tx.dataPtr 1) :=
      Market.read_eq_of_mem_agree qf.pfL.vm (fun x _ => congrFun hm x)
    refine ⟨by rw [← hDR, ← hUnPre.1]; exact hD, by rw [← hMR, ← hUnPre.2.1]; exact hM,
      PflPres.of_sPreCpi qf.pfL b.tx hCpi (hUnPre.2.2.2.2.2.2.1.trans hPL),
      PflPres.of_sPreCpi qf.pfS b.tx hCpi (hUnPre.2.2.2.2.2.2.2.trans hPS), ?_⟩
    exact memBelowSpOr_quad_to_dirtyDataSlots b.tx b.dex_nonDup b.mkt_nonDup b.pflL_nonDup b.pflS_nonDup
      hSz0 hSz1 hSz2 hSz4 (by simp) (by simp) (by simp) (by simp) (Nat.le_refl _) hMemPre
  by_cases hm4 : (mode == 4) = true
  · simp only [hm4, ↓reduceIte] at hRun
    have ⟨hD, hM, hPL, hPS, hMem, _, _, _⟩ := tradeNettedCore_spec qf hSpCore hRun
    exact hLift (W := Unit) hD hM hPL hPS hMem
  · simp only [hm4, Bool.false_eq_true, ↓reduceIte] at hRun
    have ⟨hD, hM, hPL, hPS, hMem, _, _, _, _⟩ := tradeCore_spec qf (hSpCore.mono (by omega)) hRun
    exact hLift (W := Unit) hD hM hPL hPS hMem

/-- **Op 11 (`handleTrade`) obligation of `TradeOpsPres`.** -/
theorem handleTrade_pres (w : TypedWorld) : HandlerPres w .trade := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun
  change handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  pbind' hRun accs sUnp hUnp
  rcases accs with ⟨dex, mkt, pflL, ownerL, pflS, ownerS, ixS, pid⟩
  have hUnpCpi := (pmo_tradePrefixUnpack ACC_MEM_LO
    (serializeTxWithCpi c metas signers ix w.progId hCpi)
    (serializeTx c metas signers ix w.progId)
    (dex, mkt, pflL, ownerL, pflS, ownerS, ixS, pid) sUnp rfl hUnp)
  have hUnpEq : sUnp = serializeTxWithCpi c metas signers ix w.progId hCpi := hUnpCpi.2
  subst hUnpEq
  have hUnpTx : Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack ACC_MEM_LO
      (serializeTx c metas signers ix w.progId) =
      .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ixS, pid)
        (serializeTx c metas signers ix w.progId) := hUnpCpi.1
  obtain ⟨_, b, hdex, hmkt, hpflL, hownL, hpflS, hownS, hixS, hpid⟩ :=
    Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack_sound (progId := w.progId) hB hUnpTx
  subst hdex hmkt hpflL hownL hpflS hownS hixS hpid
  dsimp only at hRun
  pbind' hRun _ s01 hLen; obtain ⟨_, hs01⟩ := (require_ok_iff _ _ _ _ _).mp hLen; subst hs01
  pbind' hRun _ s02 hSgL; obtain ⟨_, hs02⟩ := (requireSigner_ok_iff _ _ _ _).mp hSgL; subst hs02
  pbind' hRun _ s03 hSgS; obtain ⟨_, hs03⟩ := (requireSigner_ok_iff _ _ _ _).mp hSgS; subst hs03
  pbind' hRun u04 s04 hWD; cases u04; obtain ⟨_, hs04⟩ := (requireWritable_ok_iff _ _ _ _).mp hWD; subst hs04
  pbind' hRun u05 s05 hWM; cases u05; obtain ⟨_, hs05⟩ := (requireWritable_ok_iff _ _ _ _).mp hWM; subst hs05
  pbind' hRun u06 s06 hWPL; cases u06; obtain ⟨_, hs06⟩ := (requireWritable_ok_iff _ _ _ _).mp hWPL; subst hs06
  pbind' hRun u07 s07 hWPS; cases u07; obtain ⟨_, hs07⟩ := (requireWritable_ok_iff _ _ _ _).mp hWPS; subst hs07
  pbind' hRun _ s08 hNeLS; obtain ⟨hPflNeRaw, hs08⟩ := (requireKeyNe_ok_iff _ _ _ _ _).mp hNeLS; subst hs08
  pbind' hRun u09 s09 hOMD; cases u09; have hs09 := (pmo_checkOwnedMagic _ _ _ _ _ _ _ _ _ rfl hOMD).2; subst hs09
  pbind' hRun u10 s10 hOMM; cases u10; have hs10 := (pmo_checkOwnedMagic _ _ _ _ _ _ _ _ _ rfl hOMM).2; subst hs10
  pbind' hRun u11 s11 hOMPL; cases u11; have hs11 := (pmo_checkOwnedMagic _ _ _ _ _ _ _ _ _ rfl hOMPL).2; subst hs11
  pbind' hRun u12 s12 hOMPS; cases u12; have hs12 := (pmo_checkOwnedMagic _ _ _ _ _ _ _ _ _ rfl hOMPS).2; subst hs12
  pbind' hRun _ s13 hReqDM; obtain ⟨hMktDexRaw, hs13⟩ := (Market.require_dex_ok_iff _ _ _ _ _).mp hReqDM; subst hs13
  pbind' hRun _ s14 hReqDL; obtain ⟨hPflLDexRaw, hs14⟩ := (PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp hReqDL; subst hs14
  pbind' hRun _ s15 hReqDS; obtain ⟨hPflSDexRaw, hs15⟩ := (PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp hReqDS; subst hs15
  pbind' hRun _ s16 hReqOL; obtain ⟨_, hs16⟩ := (PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp hReqOL; subst hs16
  pbind' hRun _ s17 hReqOS; obtain ⟨_, hs17⟩ := (PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp hReqOS; subst hs17
  pbind' hRun mode s18 hMode; obtain ⟨_, hs18⟩ := (loadU8_ok_iff _ _ _ _ _).mp hMode; subst hs18
  pbind' hRun qty s19 hQty; obtain ⟨_, hs19⟩ := (loadU64_ok_iff _ _ _ _ _).mp hQty; subst hs19
  have hRunEx : ∃ execPrice : UInt64,
      (do
        SolanaM.require (decide (execPrice ≤ MAX_PRICE)) PErr.invalidParams
        let nAccs ← numAccounts ACC_MEM_LO
        if (if nAccs > 6 then nAccs - 6 else 0) > 0 then do
            let ownerSRaw ← AccountView.nextCursor (b.tx.slotPtr 4)
            let trailStart ← AccountView.nextCursor ownerSRaw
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
          else do
            let trailStart ← pure 0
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
                  (AccountView.dataPtr (b.tx.slotPtr 2)) (AccountView.dataPtr (b.tx.slotPtr 4)) args)
      (b.tx.sPreCpi hCpi) = .ok () sPost := by
    by_cases hl : UInt64.ofNat ix.size >= 18
    · simp only [hl, ↓reduceIte] at hRun
      pbind' hRun execPrice s20 hExP; obtain ⟨_, hs20⟩ := (loadU64_ok_iff _ _ _ _ _).mp hExP; subst hs20
      exact ⟨execPrice, hRun⟩
    · simp only [hl, ↓reduceIte] at hRun
      pbind' hRun execPrice s20 hExP; obtain ⟨_, hs20⟩ := (pure_ok_iff _ _ _ _).mp hExP; subst hs20
      exact ⟨execPrice, hRun⟩
  obtain ⟨execPrice, hRun⟩ := hRunEx
  pbind' hRun _ s21 hReqMax; obtain ⟨_, hs21⟩ := (require_ok_iff _ _ _ _ _).mp hReqMax; subst hs21
  pbind' hRun nAccs s22 hNA; have hs22 := (pmo_rawLoadU64 _ _ _ _ _ rfl hNA).2; subst hs22
  have hRunTS : ∃ trailStart : UInt64,
      (do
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
              (AccountView.dataPtr (b.tx.slotPtr 2)) (AccountView.dataPtr (b.tx.slotPtr 4)) args)
      (b.tx.sPreCpi hCpi) = .ok () sPost := by
    by_cases htc : (if nAccs > 6 then nAccs - 6 else 0) > 0
    · simp only [htc, ↓reduceIte] at hRun
      pbind' hRun oRaw s22a ha
      have := pmo_nextCursor_pure _ _ _ _ ha; subst this
      pbind' hRun trailStart s23 hTS
      have := pmo_nextCursor_pure _ _ _ _ hTS; subst this
      exact ⟨trailStart, hRun⟩
    · simp only [htc, ↓reduceIte] at hRun
      pbind' hRun trailStart s23 hTS
      obtain ⟨_, hs23⟩ := (pure_ok_iff _ _ _ _).mp hTS; subst hs23
      exact ⟨trailStart, hRun⟩
  obtain ⟨trailStart, hRun⟩ := hRunTS
  -- Extract writable & owned+magic invariants from runtime checks
  have hWD_w : metaIsWritable metas (b.tx.key ⟨0, by decide⟩) = true :=
    (b.tx.lift_checkWritable b.dex_nonDup
      (pmo_checkWritable _ _ (b.tx.sPreCpi hCpi) b.tx.sPre () _ rfl hWD).1).1
  have hWM_w : metaIsWritable metas (b.tx.key ⟨1, by decide⟩) = true :=
    (b.tx.lift_checkWritable b.mkt_nonDup
      (pmo_checkWritable _ _ (b.tx.sPreCpi hCpi) b.tx.sPre () _ rfl hWM).1).1
  have hWPL_w : metaIsWritable metas (b.tx.key ⟨2, by decide⟩) = true :=
    (b.tx.lift_checkWritable b.pflL_nonDup
      (pmo_checkWritable _ _ (b.tx.sPreCpi hCpi) b.tx.sPre () _ rfl hWPL).1).1
  have hWPS_w : metaIsWritable metas (b.tx.key ⟨4, by decide⟩) = true :=
    (b.tx.lift_checkWritable b.pflS_nonDup
      (pmo_checkWritable _ _ (b.tx.sPreCpi hCpi) b.tx.sPre () _ rfl hWPS).1).1
  obtain ⟨_, dAcct, hdSome, hdOwn, hdSz, hdMag, hdSv⟩ :=
    b.tx.lift_checkOwnedMagic b.dex_nonDup (by decide)
      (pmo_checkOwnedMagic _ _ _ _ _ (b.tx.sPreCpi hCpi) b.tx.sPre () _ rfl hOMD).1
  obtain ⟨_, mAcct, hmSome, hmOwn, hmSz, hmMag, hmSv⟩ :=
    b.tx.lift_checkOwnedMagic b.mkt_nonDup (by decide)
      (pmo_checkOwnedMagic _ _ _ _ _ (b.tx.sPreCpi hCpi) b.tx.sPre () _ rfl hOMM).1
  obtain ⟨_, pLAcct, hpLSome, hpLOwn, hpLSz, hpLMag, hpLSv⟩ :=
    b.tx.lift_checkOwnedMagic b.pflL_nonDup (by decide)
      (pmo_checkOwnedMagic _ _ _ _ _ (b.tx.sPreCpi hCpi) b.tx.sPre () _ rfl hOMPL).1
  obtain ⟨_, pSAcct, hpSSome, hpSOwn, hpSSz, hpSMag, hpSSv⟩ :=
    b.tx.lift_checkOwnedMagic b.pflS_nonDup (by decide)
      (pmo_checkOwnedMagic _ _ _ _ _ (b.tx.sPreCpi hCpi) b.tx.sPre () _ rfl hOMPS).1
  have hSz0 : Dex.size.toNat ≤ (b.tx.acct ⟨0, by decide⟩).data.size := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hdSome, hdSz]; exact Nat.le_refl _
  have hSz1 : Market.size.toNat ≤ (b.tx.acct ⟨1, by decide⟩).data.size := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hmSome, hmSz]; exact Nat.le_refl _
  have hSz2 : PflOff.size.toNat ≤ (b.tx.acct ⟨2, by decide⟩).data.size := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hpLSome, hpLSz]; exact Nat.le_refl _
  have hSz4 : PflOff.size.toNat ≤ (b.tx.acct ⟨4, by decide⟩).data.size := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hpSSome, hpSSz]; exact Nat.le_refl _
  have qf : QuadFrame (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4) :=
    ⟨⟨hdSv, hmSv, hpLSv,
      b.tx.lift_disj_data (by decide : (⟨0, by decide⟩ : Fin 6) ≠ ⟨1, by decide⟩) b.dex_nonDup b.mkt_nonDup hSz0 hSz1,
      b.tx.lift_disj_data (by decide : (⟨0, by decide⟩ : Fin 6) ≠ ⟨2, by decide⟩) b.dex_nonDup b.pflL_nonDup hSz0 hSz2,
      b.tx.lift_disj_data (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨2, by decide⟩) b.mkt_nonDup b.pflL_nonDup hSz1 hSz2⟩,
     ⟨hdSv, hmSv, hpSSv,
      b.tx.lift_disj_data (by decide : (⟨0, by decide⟩ : Fin 6) ≠ ⟨1, by decide⟩) b.dex_nonDup b.mkt_nonDup hSz0 hSz1,
      b.tx.lift_disj_data (by decide : (⟨0, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩) b.dex_nonDup b.pflS_nonDup hSz0 hSz4,
      b.tx.lift_disj_data (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩) b.mkt_nonDup b.pflS_nonDup hSz1 hSz4⟩,
     b.tx.lift_disj_data (by decide : (⟨2, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩) b.pflL_nonDup b.pflS_nonDup hSz2 hSz4⟩
  obtain ⟨hD_out, hM_out, hPL_out, hPS_out, hDirtyMem⟩ :=
    handleTrade_body_spec hCpi b hSz0 hSz1 hSz2 hSz4 qf hRun
  have hHdrU : ∀ idx : Fin 6, idx.val ∈ [0, 1, 2, 4] → b.tx.nonDup idx = true →
      AccMemUnchanged b.tx.sPre sPost (b.tx.slotPtr idx.val) 88 := fun idx _ hnd =>
    b.tx.hdr_unchanged_of_inDirtyDataSlots hDirtyMem hnd
  have hPreCpiPk : ∀ p q, readPubkey (serializeTxWithCpi c metas signers ix w.progId hCpi) p =
      readPubkey (serializeTxWithCpi c metas signers ix w.progId hCpi) q →
      readPubkey b.tx.sPre p = readPubkey b.tx.sPre q := fun _ _ h => h
  have hMktDex := mkt_dex_of_req b.tx b.mkt_nonDup b.dex_nonDup hmSome (by rw [hmSz]; exact Nat.le_refl _) (hPreCpiPk _ _ hMktDexRaw)
  have hPflLDex := pfl_dex_of_req b.tx b.pflL_nonDup b.dex_nonDup hpLSome (by rw [hpLSz]; exact Nat.le_refl _) (hPreCpiPk _ _ hPflLDexRaw)
  have hPflSDex := pfl_dex_of_req b.tx b.pflS_nonDup b.dex_nonDup hpSSome (by rw [hpSSz]; exact Nat.le_refl _) (hPreCpiPk _ _ hPflSDexRaw)
  exact commitTx_tradeOps_stepFacts b.tx
    (iDex := ⟨0, by decide⟩) (iPfl1 := ⟨2, by decide⟩) (iPfl2 := ⟨4, by decide⟩)
    b.dex_nonDup b.pflL_nonDup b.pflS_nonDup hWD_w hWPL_w hWPS_w
    hdSome ⟨hdOwn, hdSz, hdMag⟩
    hpLSome ⟨hpLOwn, hpLSz, hpLMag⟩ hPflLDex
    hpSSome ⟨hpSOwn, hpSSz, hpSMag⟩ hPflSDex
    (hHdrU ⟨0, by decide⟩ (by simp) b.dex_nonDup)
    (hHdrU ⟨2, by decide⟩ (by simp) b.pflL_nonDup)
    (hHdrU ⟨4, by decide⟩ (by simp) b.pflS_nonDup)
    hD_out hPL_out hPS_out
    (mktSlots := [⟨1, by decide⟩])
    (fun im hm => by
      simp only [List.mem_singleton] at hm; subst hm
      exact ⟨b.mkt_nonDup, hWM_w,
        ⟨mAcct, hmSome, ⟨hmOwn, hmSz, hmMag⟩, hMktDex⟩,
        hHdrU ⟨1, by decide⟩ (by simp) b.mkt_nonDup, hM_out⟩)
    (dirty := [0, 1, 2, 4])
    (hDirtyMem.weaken (fun _ hx => b.tx.inDirtyDataSlots_sub_inDirtySlots hx))
    (fun i _ hi => by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => left; rfl
      | 1 => right; right; right; left; exact List.mem_singleton.mpr rfl
      | 2 => right; left; rfl
      | 4 => right; right; left; rfl
      | 3 => simp at hi
      | 5 => simp at hi
      | n + 6 => omega)
    hInv

end ChainLifting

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

private def fullBundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) :
    TxSlotBundle c metas signers ix progId metas.length where
  hB := hB
  hLen := Nat.le_refl _
  nonDup := fun i =>
    !((txAccSpecs c metas signers)[i.val]'(by rw [txAccSpecs_length]; exact i.isLt)).isDup
  hNonDup := fun i hi => by simp at hi; exact hi

private theorem fullBundle_prefix_nonDup {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (b : Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.Bundle c metas signers ix progId)
    (i : Fin 6) :
    (fullBundle b.tx.hB progId).nonDup ⟨i.val, Nat.lt_of_lt_of_le i.isLt b.tx.hLen⟩ = true := by
  have h := b.tx.hNonDup i (b.allNonDup i)
  unfold fullBundle
  dsimp only
  rw [h]
  rfl

private theorem ptr_add {b : UInt64} (o : UInt64) (n : Nat) (ho : o.toNat = n)
    (h : b.toNat + n < 2 ^ 64) : (b + o).toNat = b.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), ho]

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
  exact ⟨rfl, by unfold fullBundle; unfold TxSlotBundle.specs at hIsDup; dsimp only; rw [hIsDup]; rfl⟩

private theorem requireWritable_above_accLo {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j < metas.length)
    (hnd : (fullBundle hB progId).nonDup ⟨j, hj⟩ = true)
    {s s' : SvmState} (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    {err : UInt64} (hOk : requireWritable ((fullBundle hB progId).slotPtr j) err s = .ok () s') :
    s' = s ∧ metaIsWritable metas ((fullBundle hB progId).key ⟨j, hj⟩) = true := by
  obtain ⟨hne, rfl⟩ := (requireWritable_ok_iff _ _ _ _).mp hOk
  have hGe := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hj)
  have hNW := fullBundle_slotPtr_noWrap hB progId hj hnd
  have h1 := ptr_add (b := (fullBundle hB progId).slotPtr j) ABI.accIsWritableOffset 2 rfl (by omega)
  have hPreReq : requireWritable ((fullBundle hB progId).slotPtr j) err (fullBundle hB progId).sPre =
      .ok () (fullBundle hB progId).sPre := by
    refine (requireWritable_ok_iff _ _ _ _).mpr ⟨?_, rfl⟩
    change (fullBundle hB progId).sPre.mem ((fullBundle hB progId).slotPtr j + ABI.accIsWritableOffset) ≠ 0
    rw [← hAbv _ (by rw [h1]; omega)]; exact hne
  exact ⟨rfl, ((fullBundle hB progId).unpack_requireWritable_meta hnd hPreReq).1⟩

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
  have hs' : s' = s := (pmo_checkOwnedMagic _ _ _ _ _ s s () s' rfl hOk).2
  have hGe := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hj)
  have hNW := fullBundle_slotPtr_noWrap hB progId hj hnd
  rw [hs'] at hOk
  unfold checkOwnedMagic checkOwned checkMagic AccountView.dataLen AccountView.readDataU32 at hOk
  pbind' hOk _ s1 hCheckOwn
  pbind' hCheckOwn _ s1a hOwn
  obtain ⟨hOwnEq, hs1a⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hOwn; rw [hs1a] at hCheckOwn
  pbind' hCheckOwn dlen s3 hDL; obtain ⟨rfl, hs3⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hDL; rw [hs3] at hCheckOwn
  obtain ⟨hDL_eq, hs1⟩ := (require_ok_iff _ _ _ _ _).mp hCheckOwn; rw [hs1] at hOk
  pbind' hOk m s4 hM; obtain ⟨rfl, hs4⟩ := (rawLoadU32_ok_iff _ _ _ _).mp hM; rw [hs4] at hOk
  obtain ⟨hMag_eq, _⟩ := (require_ok_iff _ _ _ _ _).mp hOk
  have hPidNat : ((fullBundle hB progId).progIdPtr).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) metas.length + 8 + ix.size := by
    have hA := (fullBundle hB progId).validInput.accPtr_toNat (k := metas.length)
      (by rw [TxSlotBundle.specs, txAccSpecs_length]; exact Nat.le_refl _)
    have hNWv := (fullBundle hB progId).validInput.noWrap
    have hAbove := (fullBundle hB progId).validInput.aboveAccLo
    have hTot : accOffsetNat (txAccSpecs c metas signers) metas.length ≤
        totalAccsBytes (txAccSpecs c metas signers) :=
      accOffsetNat_le_total (by rw [txAccSpecs_length]; exact Nat.le_refl _)
    have h8v : (8 : UInt64).toNat = 8 := rfl
    have hIxSz : (UInt64.ofNat ix.size).toNat = ix.size := by
      have := hB.2.2
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA' : (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) metas.length := by
      unfold afterAccsPtr
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact hA
    have hA8 : (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) metas.length + 8 := by
      rw [TxSlotBundle.specs] at hNWv
      rw [u64_add_toNat_noWrap (by rw [hA', h8v]; omega), hA', h8v]
    change (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 + UInt64.ofNat ix.size).toNat = _
    rw [TxSlotBundle.specs] at hNWv
    rw [u64_add_toNat_noWrap (by rw [hA8, hIxSz]; omega), hA8, hIxSz]
  have hPidGe : ACC_MEM_LO.toNat ≤ (fullBundle hB progId).progIdPtr.toNat := by
    rw [hPidNat]; omega
  have hPidNoW : ((fullBundle hB progId).progIdPtr).toNat + 32 < 2 ^ 64 := by
    have hNWv := (fullBundle hB progId).validInput.noWrap
    have hAbove := (fullBundle hB progId).validInput.aboveAccLo
    have hIxSz : (UInt64.ofNat ix.size).toNat = ix.size := by
      have := hB.2.2
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hTot : accOffsetNat (txAccSpecs c metas signers) metas.length ≤
        totalAccsBytes (txAccSpecs c metas signers) :=
      accOffsetNat_le_total (by rw [txAccSpecs_length]; exact Nat.le_refl _)
    rw [TxSlotBundle.specs, hIxSz] at hNWv
    rw [hPidNat]; omega
  have hOwnPre : readPubkey (fullBundle hB progId).sPre (AccountView.ownerPtr ((fullBundle hB progId).slotPtr j)) =
      readPubkey (fullBundle hB progId).sPre (fullBundle hB progId).progIdPtr := by
    have hO40 := ptr_add (b := (fullBundle hB progId).slotPtr j) 40 40 rfl (by omega)
    have he1 := readPubkey_eq_of_memEqRange (s1 := (fullBundle hB progId).sPre) (s2 := s)
      (a := AccountView.ownerPtr ((fullBundle hB progId).slotPtr j)) (by change ((fullBundle hB progId).slotPtr j + 40).toNat + 32 ≤ 2 ^ 64; rw [hO40]; omega)
      (fun x hx => (hAbv x (by unfold AccountView.ownerPtr at hx; unfold inSpan at hx; rw [hO40] at hx; omega)).symm)
    have he2 := readPubkey_eq_of_memEqRange (s1 := (fullBundle hB progId).sPre) (s2 := s)
      (a := (fullBundle hB progId).progIdPtr) (by exact Nat.le_of_lt hPidNoW)
      (fun x hx => (hAbv x (by unfold inSpan at hx; omega)).symm)
    rw [he1, he2]; exact hOwnEq
  have hDLPre : (fullBundle hB progId).sPre.readU64 ((fullBundle hB progId).slotPtr j + ABI.accDataLenOffset) = exactLen := by
    have h80 := ptr_add (b := (fullBundle hB progId).slotPtr j) ABI.accDataLenOffset 80 rfl (by omega)
    have he := readU64_eq_of_memEqRange (s1 := (fullBundle hB progId).sPre) (s2 := s)
      (a := (fullBundle hB progId).slotPtr j + ABI.accDataLenOffset) (by rw [h80]; omega)
      (fun x hx => (hAbv x (by unfold inSpan at hx; rw [h80] at hx; omega)).symm)
    rw [he]; exact beq_iff_eq.mp hDL_eq
  have hMagPre : (fullBundle hB progId).sPre.readU32 ((fullBundle hB progId).dataPtr j + 0) = magic := by
    have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have h88 := ptr_add (b := (fullBundle hB progId).slotPtr j) 88 88 rfl (by omega)
    have hD0 : ((fullBundle hB progId).dataPtr j + 0).toNat = ((fullBundle hB progId).slotPtr j).toNat + 88 := by
      unfold TxSlotBundle.dataPtr AccountView.dataPtr; rw [u64_add_0, h88]
    have h4v : (4 : UInt64).toNat = 4 := rfl
    have he := readU32_eq_of_memEqRange (s1 := (fullBundle hB progId).sPre) (s2 := s)
      (a := (fullBundle hB progId).dataPtr j + 0) (by rw [hD0]; omega)
      (fun x hx => (hAbv x (by unfold inSpan at hx; rw [hD0] at hx; omega)).symm)
    rw [he]
    have hD0Ptr : (fullBundle hB progId).dataPtr j + 0 = (fullBundle hB progId).slotPtr j + (ABI.accDataOffset + 0) := by
      unfold TxSlotBundle.dataPtr AccountView.dataPtr ABI.accDataOffset
      rw [u64_add_0, u64_add_0]
    rw [hD0Ptr]; exact beq_iff_eq.mp hMag_eq
  have hChkPre : checkOwnedMagic ((fullBundle hB progId).slotPtr j) (fullBundle hB progId).progIdPtr exactLen magic err (fullBundle hB progId).sPre =
      .ok () (fullBundle hB progId).sPre := by
    have hMagPre' : (fullBundle hB progId).sPre.readU32 ((fullBundle hB progId).slotPtr j + (ABI.accDataOffset + 0)) = magic := by
      have : (fullBundle hB progId).dataPtr j + 0 = (fullBundle hB progId).slotPtr j + (ABI.accDataOffset + 0) := by
        unfold TxSlotBundle.dataPtr AccountView.dataPtr ABI.accDataOffset; rw [u64_add_0, u64_add_0]
      rw [← this]; exact hMagPre
    unfold checkOwnedMagic checkOwned checkMagic AccountView.dataLen AccountView.readDataU32
    rw [bind_ok_iff]
    refine ⟨(), (fullBundle hB progId).sPre, ?_, ?_⟩
    · rw [bind_ok_iff]
      refine ⟨(), (fullBundle hB progId).sPre, (requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨hOwnPre, rfl⟩, ?_⟩
      rw [bind_ok_iff]
      exact ⟨_, (fullBundle hB progId).sPre, (rawLoadU64_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩,
        (require_ok_iff _ _ _ _ _).mpr ⟨beq_iff_eq.mpr hDLPre, rfl⟩⟩
    · rw [bind_ok_iff]
      exact ⟨_, (fullBundle hB progId).sPre, (rawLoadU32_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩,
        (require_ok_iff _ _ _ _ _).mpr ⟨beq_iff_eq.mpr hMagPre', rfl⟩⟩
  exact ⟨hs', ((fullBundle hB progId).lift_checkOwnedMagic hnd hGe4 hChkPre).2⟩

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
  refine mem_writeU64_outside_span s (base + off) x v (by rw [hbo]; omega) (fun hin => hx ?_)
  unfold inSpan at hin ⊢; rw [hbo] at hin; omega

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
      s32.stackSp = s.stackSp ∧ s32.slot = s.slot ∧
      s32.cpiHandler = s.cpiHandler ∧ s32.callerProgramId = s.callerProgramId ∧
      memEqOutside s32.mem s.mem (PrepWall mktArr reqBuf) ∧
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
  rw [prepMatcherOffersLoop, dite_eq_left hi8] at hOk
  pbind' hOk kRd s1 hkRd
  obtain ⟨hkEq, hs1⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkRd
  have hkRdEq : kRd = k := hkEq.trans hCtx5
  rw [hkRdEq, hs1, ite_eq_left hik] at hOk
  pbind' hOk dexKeyPtr s2 h2; obtain ⟨h2Eq, hs2⟩ := (loadU64_ok_iff _ _ _ _ _).mp h2
  have h2' : dexKeyPtr = AccountView.keyPtr ((fullBundle hB progId).slotPtr 0) := h2Eq.trans hCtx0
  rw [h2', hs2] at hOk
  pbind' hOk pidRd s3 h3; obtain ⟨h3Eq, hs3⟩ := (loadU64_ok_iff _ _ _ _ _).mp h3
  have h3' : pidRd = (fullBundle hB progId).progIdPtr := h3Eq.trans hCtx1
  rw [h3', hs3] at hOk
  pbind' hOk ixPtrRd s4 h4; obtain ⟨h4Eq, hs4⟩ := (loadU64_ok_iff _ _ _ _ _).mp h4
  have h4' : ixPtrRd = afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 := h4Eq.trans hCtx2
  rw [h4', hs4] at hOk
  pbind' hOk mktArrRd s5 h5; obtain ⟨h5Eq, hs5⟩ := (loadU64_ok_iff _ _ _ _ _).mp h5
  have h5' : mktArrRd = mktArr := h5Eq.trans hCtx3
  rw [h5', hs5] at hOk
  pbind' hOk reqBufRd s6 h6; obtain ⟨h6Eq, hs6⟩ := (loadU64_ok_iff _ _ _ _ _).mp h6
  have h6' : reqBufRd = reqBuf := h6Eq.trans hCtx4
  rw [h6', hs6] at hOk
  pbind' hOk isNd s7 hNdB
  obtain ⟨hIsNdEq, hs7⟩ := (isNonDupAcc_ok_iff _ _ _ _).mp hNdB
  rw [hs7] at hOk
  pbind' hOk _ s8 hReqNd
  obtain ⟨hIsNdTrue, hs8⟩ := (require_ok_iff _ _ _ _ _).mp hReqNd
  rw [hs8] at hOk
  have hNdCur : (fullBundle hB progId).nonDup ⟨6 + i.toNat, hjLt⟩ = true :=
    (isNonDup_and_nonDup_above hB progId hjLt hAbv
      ((isNonDupAcc_ok_iff _ _ _ _).mpr ⟨by rw [← hIsNdEq, hIsNdTrue], rfl⟩)).2
  pbind' hOk _ s9 hWrt; obtain ⟨hs9, hWrtMeta⟩ := requireWritable_above_accLo hB progId hjLt hNdCur hAbv hWrt
  rw [hs9] at hOk
  pbind' hOk _ s10 hOwned
  obtain ⟨hs10, mAcct, hmSome, hmOwn, hmSz, hmMag, hmSv⟩ :=
    checkOwnedMagic_above_accLo hB progId hjLt hNdCur (by decide) hAbv hOwned
  rw [hs10] at hOk
  pbind' hOk _ s11 hReqDex
  obtain ⟨hDexRaw, hs11⟩ := (Market.require_dex_ok_iff _ _ _ _ _).mp hReqDex
  rw [hs11] at hOk
  pbind' hOk mid s12 hMid; obtain ⟨_, hs12⟩ := (loadU64_ok_iff _ _ _ _ _).mp hMid
  rw [hs12] at hOk
  pbind' hOk _ s13 hDist
  have hs13 : s13 = s := (pmo_checkDistinctMarketIdLoop mktArr mid 0 i s s () s13 rfl hDist).2
  rw [hs13] at hOk
  pbind' hOk _ s14 hStMkt
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hiFitM : (i * 8).toNat + 8 ≤ 64 := by
    rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]; omega
  have hMktSlotOff : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by
    have hmul : (i * 8).toNat = i.toNat * 8 := by rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), hmul]
  have hF14 := storeU64_fields hStMkt
  have hs14_eq := (storeU64_ok_iff _ _ _ _ _ _).mp hStMkt
  have hStMktW_slot : memEqOutside s14.mem s.mem (inSpan (mktArr + i * 8) 8) := fun x hx => by
    rw [hs14_eq]
    exact mem_writeU64_outside_span s (mktArr + i * 8) x ((fullBundle hB progId).slotPtr (6 + i.toNat))
      (by rw [hMktSlotOff]; omega) hx
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have hStMktW : memEqOutside s14.mem s.mem (inSpan mktArr 64) :=
    storeU64_writesWithin_noWrap (by omega) hiFitM s _ s14 hStMkt
  pbind' hOk mode s15 hM1; obtain ⟨_, hs15⟩ := (loadU8_ok_iff _ _ _ _ _).mp hM1; rw [hs15] at hOk
  pbind' hOk tIsL s16 hM2; obtain ⟨_, hs16⟩ := (loadU8_ok_iff _ _ _ _ _).mp hM2; rw [hs16] at hOk
  pbind' hOk maxQ s17 hM3; obtain ⟨_, hs17⟩ := (loadU64_ok_iff _ _ _ _ _).mp hM3; rw [hs17] at hOk
  pbind' hOk limP s18 hM4; obtain ⟨_, hs18⟩ := (loadU64_ok_iff _ _ _ _ _).mp hM4; rw [hs18] at hOk
  pbind' hOk _ s19 hMReq; obtain ⟨_, hs19⟩ := (require_ok_iff _ _ _ _ _).mp hMReq; rw [hs19] at hOk
  pbind' hOk adlL s20 hAdlL; obtain ⟨_, hs20⟩ := (loadU64_ok_iff _ _ _ _ _).mp hAdlL; rw [hs20] at hOk
  pbind' hOk adlS s21 hAdlS; obtain ⟨_, hs21⟩ := (loadU64_ok_iff _ _ _ _ _).mp hAdlS; rw [hs21] at hOk
  let rOff := reqBuf + 32 + i * 48
  have hrOff_eq : rOff.toNat = (reqBuf + 32).toNat + i.toNat * 48 := by
    have h48 : (48 : UInt64).toNat = 48 := rfl
    have hmul : (i * 48).toNat = i.toNat * 48 := by
      rw [UInt64.toNat_mul, h48, Nat.mod_eq_of_lt (by omega)]
    have hnoW : (reqBuf + 32).toNat + (i * 48).toNat < 2 ^ 64 := by omega
    exact u64_add_toNat_noWrap hnoW |> fun he => by rw [he, hmul]
  have hrSub : ∀ {x : UInt64},
      inSpan rOff 48 x → inSpan (reqBuf + 32) 384 x := by
    intro x hx
    unfold inSpan at hx ⊢
    have : (48 : UInt64).toNat = 48 := rfl
    have : (384 : UInt64).toNat = 384 := rfl
    omega
  have hrNW : rOff.toNat + (48 : UInt64).toNat < 2 ^ 64 := by
    have : (48 : UInt64).toNat = 48 := rfl; omega
  pbind' hOk _ s22 hW0; have hW0_m := storeU8_writesWithin_noWrap hrNW (by decide) _ () s22 hW0
  have hF22 := storeU8_fields hW0
  pbind' hOk _ s23 hW1; have hW1_m := storeU8_writesWithin_noWrap hrNW (by decide) _ () s23 hW1
  have hF23 := storeU8_fields hW1
  pbind' hOk _ s24 hW2; have hW2_m := storeU8_writesWithin_noWrap hrNW (by decide) _ () s24 hW2
  have hF24 := storeU8_fields hW2
  pbind' hOk _ s25 hW3; have hW3_m := storeU64_writesWithin_noWrap hrNW (by decide) _ () s25 hW3
  have hF25 := storeU64_fields hW3
  pbind' hOk _ s26 hW4; have hW4_m := storeU64_writesWithin_noWrap hrNW (by decide) _ () s26 hW4
  have hF26 := storeU64_fields hW4
  pbind' hOk _ s27 hW5; have hW5_m := storeU64_writesWithin_noWrap hrNW (by decide) _ () s27 hW5
  have hF27 := storeU64_fields hW5
  pbind' hOk mp s28 hMp; obtain ⟨_, hs28⟩ := (loadU64_ok_iff _ _ _ _ _).mp hMp; rw [hs28] at hOk
  pbind' hOk _ s29 hW6; have hW6_m := storeU64_writesWithin_noWrap hrNW (by decide) _ () s29 hW6
  have hF29 := storeU64_fields hW6
  pbind' hOk imB s30 hIm; obtain ⟨_, hs30⟩ := (loadU64_ok_iff _ _ _ _ _).mp hIm; rw [hs30] at hOk
  pbind' hOk mmB s31 hMm; obtain ⟨_, hs31⟩ := (loadU64_ok_iff _ _ _ _ _).mp hMm; rw [hs31] at hOk
  pbind' hOk _ s32 hW7; have hW7_m := storeU64_writesWithin_noWrap hrNW (by decide) _ () s32 hW7
  have hF32 := storeU64_fields hW7
  pbind' hOk nxt s33 hNxt
  have hI1 : (i + 1).toNat = i.toNat + 1 := by
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  have hNextEq : 6 + i.toNat + 1 = 6 + (i + 1).toNat := by omega
  have hSpNext : s32.stackSp = s.stackSp :=
    hF32.1.trans (hF29.1.trans (hF27.1.trans (hF26.1.trans (hF25.1.trans (hF24.1.trans (hF23.1.trans (hF22.1.trans hF14.1)))))))
  have hSlNext : s32.slot = s.slot :=
    hF32.2.1.trans (hF29.2.1.trans (hF27.2.1.trans (hF26.2.1.trans (hF25.2.1.trans (hF24.2.1.trans (hF23.2.1.trans (hF22.2.1.trans hF14.2.1)))))))
  have hHdlNext : s32.cpiHandler = s.cpiHandler :=
    hF32.2.2.1.trans (hF29.2.2.1.trans (hF27.2.2.1.trans (hF26.2.2.1.trans (hF25.2.2.1.trans (hF24.2.2.1.trans (hF23.2.2.1.trans (hF22.2.2.1.trans hF14.2.2.1)))))))
  have hCallerNext : s32.callerProgramId = s.callerProgramId :=
    hF32.2.2.2.trans (hF29.2.2.2.trans (hF27.2.2.2.trans (hF26.2.2.2.trans (hF25.2.2.2.trans (hF24.2.2.2.trans (hF23.2.2.2.trans (hF22.2.2.2.trans hF14.2.2.2)))))))
  have hOutStep : memEqOutside s32.mem s.mem (PrepWall mktArr reqBuf) := by
    intro x hx
    have hNotR : ¬ inSpan rOff 48 x := fun hin => hx (Or.inr (hrSub hin))
    have hNotM : ¬ inSpan mktArr 64 x := fun hin => hx (Or.inl hin)
    rw [hW7_m _ hNotR, hW6_m _ hNotR, hW5_m _ hNotR, hW4_m _ hNotR,
        hW3_m _ hNotR, hW2_m _ hNotR, hW1_m _ hNotR, hW0_m _ hNotR, hStMktW _ hNotM]
  have hOutExceptSlot : memEqOutside s32.mem s.mem (fun x => inSpan (mktArr + i * 8) 8 x ∨ inSpan (reqBuf + 32) 384 x) := by
    intro x hx
    have hNotR : ¬ inSpan rOff 48 x := fun hin => hx (Or.inr (hrSub hin))
    have hNotS : ¬ inSpan (mktArr + i * 8) 8 x := fun hin => hx (Or.inl hin)
    rw [hW7_m _ hNotR, hW6_m _ hNotR, hW5_m _ hNotR, hW4_m _ hNotR,
        hW3_m _ hNotR, hW2_m _ hNotR, hW1_m _ hNotR, hW0_m _ hNotR, hStMktW_slot _ hNotS]
  have hAbv32 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s32.mem x = (fullBundle hB progId).sPre.mem x := fun x hx => by
    have hNotWall : ¬ PrepWall mktArr reqBuf x := by
      have h64 : (64 : UInt64).toNat = 64 := rfl
      have h384 : (384 : UInt64).toNat = 384 := rfl
      rintro (hM | hR) <;> (unfold inSpan at *; omega)
    rw [hOutStep x hNotWall]; exact hAbv x hx
  have hNxtStep : nxt = (fullBundle hB progId).slotPtr (6 + (i + 1).toNat) ∧ s33 = s32 := by
    have hNxtPre := (fullBundle hB progId).nextCursor_at hjLt
    have hGe := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hjLt)
    have hNW := fullBundle_slotPtr_noWrap hB progId hjLt hNdCur
    have h80 := ptr_add (b := (fullBundle hB progId).slotPtr (6 + i.toNat)) ABI.accDataLenOffset 80 rfl (by omega)
    unfold AccountView.nextCursor at hNxt hNxtPre
    pbind' hNxt dup32 sN1 hDup32; obtain ⟨rfl, hsN1⟩ := (rawLoadU8_ok_iff _ _ _ _).mp hDup32; rw [hsN1] at hNxt
    pbind' hNxtPre dupPre sP1 hDupPre; obtain ⟨rfl, hsP1⟩ := (rawLoadU8_ok_iff _ _ _ _).mp hDupPre; rw [hsP1] at hNxtPre
    have hDupEq : s32.readU8 ((fullBundle hB progId).slotPtr (6 + i.toNat)) =
        (fullBundle hB progId).sPre.readU8 ((fullBundle hB progId).slotPtr (6 + i.toNat)) := hAbv32 _ hGe
    rw [hDupEq] at hNxt
    by_cases hIsNd : ((fullBundle hB progId).sPre.readU8 ((fullBundle hB progId).slotPtr (6 + i.toNat)) == ABI.nonDupMarker) = true
    · simp only [hIsNd, ↓reduceIte] at hNxt hNxtPre
      pbind' hNxt dl32 sN2 hDl32; obtain ⟨rfl, hsN2⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hDl32; rw [hsN2] at hNxt
      pbind' hNxtPre dlPre sP2 hDlPre; obtain ⟨rfl, hsP2⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hDlPre; rw [hsP2] at hNxtPre
      obtain ⟨hNxt32, hsNxt33⟩ := (pure_ok_iff _ _ _ _).mp hNxt
      obtain ⟨hNxtP, _⟩ := (pure_ok_iff _ _ _ _).mp hNxtPre
      have hDlEq : s32.readU64 ((fullBundle hB progId).slotPtr (6 + i.toNat) + ABI.accDataLenOffset) =
          (fullBundle hB progId).sPre.readU64 ((fullBundle hB progId).slotPtr (6 + i.toNat) + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by rw [h80]; omega)
          (fun x hx => hAbv32 x (by unfold inSpan at hx; rw [h80] at hx; omega))
      rw [hDlEq] at hNxt32
      exact ⟨hNxt32.trans (hNxtP.symm.trans (by rw [hNextEq])), hsNxt33⟩
    · have hMark := ((fullBundle hB progId).slot_info hNdCur).2.2.1
      have hFalse : ((fullBundle hB progId).sPre.readU8 ((fullBundle hB progId).slotPtr (6 + i.toNat)) == ABI.nonDupMarker) = true :=
        beq_iff_eq.mpr hMark
      exact absurd hFalse hIsNd
  obtain ⟨rfl, hs33⟩ := hNxtStep
  rw [hs33] at hOk
  have hCtxPres : ∀ off, off.toNat + 8 ≤ 56 → s32.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := by
    intro off hfit
    have hcb : (ctxBuf + off).toNat = ctxBuf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    apply readU64_eq_of_memEqRange (by rw [hcb]; omega)
    intro x hx
    have hNotW : ¬ PrepWall mktArr reqBuf x := by
      have h64 : (64 : UInt64).toNat = 64 := rfl
      have h384 : (384 : UInt64).toNat = 384 := rfl
      rintro (hM | hR) <;> (unfold inSpan at *; rw [hcb] at hx; omega)
    exact hOutStep x hNotW
  have hs14_slot : s32.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = (fullBundle hB progId).slotPtr (6 + i.toNat) := by
    have hMul : UInt64.ofNat (i.toNat * 8) = i * 8 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
    rw [hMul]
    have h48 : (48 : UInt64).toNat = 48 := rfl
    have hNotR : ∀ x, inSpan (mktArr + i * 8) 8 x → ¬ inSpan rOff 48 x := fun x h1 h2 => by
      unfold inSpan at h1 h2; rw [hMktSlotOff] at h1; omega
    have hEq1 : s32.readU64 (mktArr + i * 8) = s14.readU64 (mktArr + i * 8) :=
      readU64_eq_of_memEqRange (by rw [hMktSlotOff]; omega)
        (fun x hx => by
          have hnr := hNotR x hx
          rw [hW7_m _ hnr, hW6_m _ hnr, hW5_m _ hnr, hW4_m _ hnr, hW3_m _ hnr, hW2_m _ hnr, hW1_m _ hnr, hW0_m _ hnr])
    rw [hEq1, hs14_eq]
    exact SvmState.readU64_writeU64_same _ _ _
  have hDexS : (mktOf mAcct).dex = (fullBundle hB progId).key ⟨0, by omega⟩ :=
    mkt_dex_of_req (fullBundle hB progId) hNdCur hNd0 hmSome (by rw [hmSz]; exact Nat.le_refl _) (by
      have hGe0 := fullBundle_slotPtr_ge_accLo hB progId (by omega : 0 ≤ metas.length)
      have hNW0 := fullBundle_slotPtr_noWrap hB progId (j := 0) (by omega) hNd0
      have hGeJ := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hjLt)
      have hNWJ := fullBundle_slotPtr_noWrap hB progId hjLt hNdCur
      have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h16 := ptr_add (b := (fullBundle hB progId).dataPtr (6 + i.toNat)) Market.dexOff 16 rfl
        (by unfold TxSlotBundle.dataPtr AccountView.dataPtr; rw [ptr_add (b := (fullBundle hB progId).slotPtr (6 + i.toNat)) 88 88 rfl (by omega)]; omega)
      have hK0 : (AccountView.keyPtr ((fullBundle hB progId).slotPtr 0)).toNat = ((fullBundle hB progId).slotPtr 0).toNat + 8 :=
        keyPtr_toNat_of_lt (by omega)
      have he1 := readPubkey_eq_of_memEqRange (s1 := s) (s2 := (fullBundle hB progId).sPre)
        (a := (fullBundle hB progId).dataPtr (6 + i.toNat) + Market.dexOff)
        (by rw [h16]; unfold TxSlotBundle.dataPtr AccountView.dataPtr; rw [ptr_add (b := (fullBundle hB progId).slotPtr (6 + i.toNat)) 88 88 rfl (by omega)]; omega)
        (fun x hx => hAbv x (by unfold inSpan at hx; rw [h16] at hx; unfold TxSlotBundle.dataPtr AccountView.dataPtr at hx; rw [ptr_add (b := (fullBundle hB progId).slotPtr (6 + i.toNat)) 88 88 rfl (by omega)] at hx; omega))
      have he2 := readPubkey_eq_of_memEqRange (s1 := s) (s2 := (fullBundle hB progId).sPre)
        (a := AccountView.keyPtr ((fullBundle hB progId).slotPtr 0))
        (by change (AccountView.keyPtr ((fullBundle hB progId).slotPtr 0)).toNat + 32 ≤ 2 ^ 64; rw [hK0]; omega)
        (fun x hx => hAbv x (by unfold inSpan at hx; rw [hK0] at hx; omega))
      rw [← he1, ← he2]; exact hDexRaw)
  exact ⟨hjLt, s32, hSpNext, hSlNext, hHdlNext, hCallerNext, hOutStep, hOutExceptSlot, hAbv32, hCtxPres,
    hs14_slot, hNdCur, hWrtMeta, ⟨mAcct, hmSome, ⟨hmOwn, hmSz, hmMag⟩, hDexS, hmSv⟩, hOk⟩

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
  by_cases hi8 : i < MAX_LEGS
  · have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    by_cases hik : i < k
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      obtain ⟨hjLt, s32, hSpNext, hSlNext, hHdlNext, hCallerNext, hOutStep, hOutExceptSlot,
        hAbv32, hCtxPres, hs14_slot, hNdCur, hWrtMeta, hmInfo, hOkRec⟩ :=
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
      have hReq32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 := ptr_add 32 32 rfl (by omega)
      have hMktSlotOff : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by
        have hmul : (i * 8).toNat = i.toNat * 8 := by rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by omega), hmul]
      refine ⟨hEndSp.trans hSpNext, hEndSl.trans hSlNext, hEndHdl.trans hHdlNext, hEndCall.trans hCallerNext,
        fun x hx => (hEndOut x hx).trans (hOutStep x hx), hAfterMkts, ?_, ?_⟩
      · intro p hp
        have hpLtI1 : p < (i + 1).toNat := by omega
        rw [hEndPrevM p hpLtI1]
        apply readU64_eq_of_memEqRange
        · have hP8 : (mktArr + UInt64.ofNat (p * 8)).toNat = mktArr.toNat + p * 8 := by
            rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
                UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          rw [hP8]; omega
        · intro x hx
          apply hOutExceptSlot x
          have hP8 : (mktArr + UInt64.ofNat (p * 8)).toNat = mktArr.toNat + p * 8 := by
            rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
                UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have h384 : (384 : UInt64).toNat = 384 := rfl
          rintro (h1 | h2)
          · unfold inSpan at h1 hx; rw [hP8] at hx; rw [hMktSlotOff] at h1; omega
          · unfold inSpan at h2 hx; rw [hP8] at hx; omega
      · intro j hj1 hj2
        by_cases hji : j = i.toNat
        · subst hji
          exact ⟨hjLt, (hEndPrevM i.toNat (by omega)).trans hs14_slot, hNdCur, hWrtMeta, hmInfo⟩
        · exact hEndMkts j (by omega) hj2
    · rw [prepMatcherOffersLoop, dite_eq_left hi8] at hOk
      pbind' hOk kRd s1 hkRd
      obtain ⟨hkEq, hs1⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkRd
      rw [hkEq.trans hCtx5, hs1, ite_eq_right hik] at hOk
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      have hikEq : i.toNat = k.toNat := Nat.le_antisymm hiLe (Nat.le_of_not_gt fun hn => hik (UInt64.lt_iff_toNat_lt.mpr hn))
      refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, by rw [hikEq], fun _ _ => rfl, fun j hj1 hj2 => by omega⟩
  · rw [prepMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    have hi8Nat : 8 ≤ i.toNat := Nat.le_of_not_gt fun hn => hi8 (UInt64.lt_iff_toNat_lt.mpr hn)
    have hikEq : i.toNat = k.toNat := by omega
    refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, by rw [hikEq], fun _ _ => rfl, fun j hj1 hj2 => by omega⟩
termination_by 8 - i.toNat
decreasing_by
  have _ : (1 : UInt64).toNat = 1 := rfl
  omega

private theorem not_u64_sub_lt (x base len : UInt64)
    (hNoWrap : base.toNat + len.toNat ≤ 2 ^ 64)
    (hOut : x.toNat < base.toNat ∨ base.toNat + len.toNat ≤ x.toNat) :
    decide (x - base < len) = false := by
  have hx := x.toNat_lt; have hb := base.toNat_lt; have hl := len.toNat_lt
  refine decide_eq_false (fun (hlt : x - base < len) => ?_)
  have hltNat := UInt64.lt_iff_toNat_lt.mp hlt
  rcases hOut with hLo | hHi
  · have hSub : (x - base).toNat = (2 ^ 64 - base.toNat + x.toNat) % 2 ^ 64 := UInt64.toNat_sub x base
    have hlt2 : 2 ^ 64 - base.toNat + x.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt2] at hSub; omega
  · have hSub : (x - base).toNat = x.toNat - base.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    omega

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
  have hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sBefore.mem x = bFull.sPre.mem x := fun x hx =>
    hPre x (fun h => by
      rcases h with hStk | ⟨j, hjM, _, _⟩
      · have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
        omega
      · cases hjM)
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
    pbind' hCall _ sReq hReq0
    obtain ⟨_, hsReq⟩ := (require_ok_iff _ _ _ _ _).mp hReq0
    rw [hsReq] at hCall
    pbind' hCall buf sA hAlloc
    have h256 : (256 : UInt64).toNat = 256 := rfl
    have ⟨hBufEq, hBufHi, hsA⟩ := stackAlloc_ok' (n := 256) (by decide) (by rw [h256]; omega) hAlloc
    rw [h256] at hBufHi
    have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hBFit : buf.toNat + 256 ≤ STACK_MEM_HI.toNat := by omega
    have hBufSp : buf.toNat + 256 = sBefore.stackSp.toNat := hBufHi
    pbind' hCall _ s0m hM0
    pbind' hCall _ s0 hI0
    pbind' hCall _ s1 hS1
    pbind' hCall _ s2 hS2
    pbind' hCall _ sPrep hIx
    pbind' hCall rc sPost' hSys
    obtain ⟨hRc0, hsPost'⟩ := (require_ok_iff _ _ _ _ _).mp hCall
    rw [← hsPost'] at hSys
    have hRcZero : rc = 0 := beq_iff_eq.mp hRc0; rw [hRcZero] at hSys
    have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h40NW : (buf + 40).toNat = buf.toNat + 40 := ptr_add 40 40 rfl (by omega)
    have h88NW : (buf + 88).toNat = buf.toNat + 88 := ptr_add 88 88 rfl (by omega)
    have h56NW : (buf + 40 + 16).toNat = buf.toNat + 56 := by rw [ptr_add 16 16 rfl (by rw [h40NW]; omega), h40NW]
    have h144NW : (buf + 88 + 56).toNat = buf.toNat + 144 := by rw [ptr_add 56 56 rfl (by rw [h88NW]; omega), h88NW]
    have h72NW : (buf + 40 + 32).toNat = buf.toNat + 72 := by rw [ptr_add 32 32 rfl (by rw [h40NW]; omega), h40NW]
    have h200NW : (buf + 88 + 112).toNat = buf.toNat + 200 := by rw [ptr_add 112 112 rfl (by rw [h88NW]; omega), h88NW]
    have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
    have h5Ge := fullBundle_slotPtr_ge_accLo hB progId (by omega : 5 ≤ metas.length)
    have h5NW := fullBundle_slotPtr_noWrap hB progId (by omega : 5 < metas.length) hNd5
    have hW0 := writeMeta_ok_spec (buf + 40) (bFull.slotPtr 5) 1 0 sA s0m (by rw [h40NW]; omega) hM0
    have hI0W := writeAccountInfo_ok_spec (buf + 88) (bFull.slotPtr 5) s0m s0 (by rw [h88NW]; omega) hI0
    have hStackPrep : ∀ x : UInt64, sBefore.stackSp.toNat ≤ x.toNat → sPrep.mem x = sBefore.mem x := fun x hx => by
      have hNoBuf : ∀ {p : UInt64} (sz : Nat), buf.toNat ≤ p.toNat → p.toNat + sz ≤ buf.toNat + 256 →
          ¬ inSpanNat p sz x := fun {p} sz hlo hhi hin => by unfold inSpanNat at hin; omega
      have hW1Out : ∀ {st st' : SvmState} {cond : Bool} {mp ip a : Ptr} {w : UInt8},
          mp.toNat + 16 ≤ buf.toNat + 256 → buf.toNat ≤ mp.toNat →
          ip.toNat + 56 ≤ buf.toNat + 256 → buf.toNat ≤ ip.toNat →
          (if cond then (do CPI.writeMeta mp a w 0; CPI.writeAccountInfo ip a) else pure ()) st = .ok () st' →
          st'.mem x = st.mem x := fun {st st' cond mp ip a w} hm1 hm0 hi1 hi0 hSt => by
        by_cases hc : cond
        · rw [ite_eq_left hc] at hSt
          rcases (bind_ok_iff _ _ _ _ _).mp hSt with ⟨_, sm, hM, hI⟩
          have hmS := writeMeta_ok_spec mp a w 0 st sm (by omega) hM
          have hiS := writeAccountInfo_ok_spec ip a sm st' (by omega) hI
          rw [hiS.2.2.2.2.2.2.2.2.2.2.2 x (hNoBuf 51 hi0 (by omega)), hmS.2.2.2.2.2.2.2 x (hNoBuf 10 hm0 (by omega))]
        · rw [ite_eq_right hc] at hSt; cases hSt; rfl
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (hNoBuf 40 (Nat.le_refl _) (by omega))]
      rw [hW1Out (by rw [h72NW]; omega) (by rw [h72NW]; omega) (by rw [h200NW]; omega) (by rw [h200NW]; omega) hS2]
      rw [hW1Out (by rw [h56NW]; omega) (by rw [h56NW]; omega) (by rw [h144NW]; omega) (by rw [h144NW]; omega) hS1]
      rw [hI0W.2.2.2.2.2.2.2.2.2.2.2 x (hNoBuf 51 (by rw [h88NW]; omega) (by omega))]
      rw [hW0.2.2.2.2.2.2.2 x (hNoBuf 10 (by rw [h40NW]; omega) (by omega))]
      exact congrFun (congrArg SvmState.mem hsA) x
    obtain ⟨_, _, _, proposedMem, hCallHdl, _, _, _, _, hPostMem⟩ :=
      sysInvokeSignedC_ok0_elim buf (buf + 88) numAccs 0 0 sPrep sAfter hSys
    have hPrepHdl : sPrep.cpiHandler = sBefore.cpiHandler := by
      have hC1 : s1.cpiHandler = s0.cpiHandler := by
        by_cases hc : (numAccs == 2 || numAccs == 3) = true
        · rw [ite_eq_left hc] at hS1
          rcases (bind_ok_iff _ _ _ _ _).mp hS1 with ⟨_, sm, hM, hI⟩
          have hm := writeMeta_ok_spec _ _ _ _ _ _ (by rw [h56NW]; omega) hM
          have hi := writeAccountInfo_ok_spec _ _ _ _ (by rw [h144NW]; omega) hI
          exact hi.2.1.trans hm.2.1
        · rw [ite_eq_right hc] at hS1; cases hS1; rfl
      have hC2 : s2.cpiHandler = s1.cpiHandler := by
        by_cases hc : (numAccs == 3) = true
        · rw [ite_eq_left hc] at hS2
          rcases (bind_ok_iff _ _ _ _ _).mp hS2 with ⟨_, sm, hM, hI⟩
          have hm := writeMeta_ok_spec _ _ _ _ _ _ (by rw [h72NW]; omega) hM
          have hi := writeAccountInfo_ok_spec _ _ _ _ (by rw [h200NW]; omega) hI
          exact hi.2.1.trans hm.2.1
        · rw [ite_eq_right hc] at hS2; cases hS2; rfl
      rw [hS_Ix.2.1, hC2, hC1, hI0W.2.1, hW0.2.1, hsA]
    -- Helper: any `info` written by `writeAccountInfo ip (bFull.slotPtr j)` has ptrs ≥ ACC_MEM_LO and infoPtr = ip
    have hWriteInfoFields : ∀ {st st' : SvmState} {ip : Ptr} {j : Fin metas.length}
        (hIpHi : ip.toNat + 56 ≤ buf.toNat + 256)
        (hAfter : ∀ x, inSpanNat ip 56 x → sPrep.mem x = st'.mem x)
        (hNdJ : bFull.nonDup j = true)
        (hBef : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st.mem x = bFull.sPre.mem x)
        (hI : CPI.writeAccountInfo ip (bFull.slotPtr j) st = .ok () st'),
        let inf := decodeOneInfo sPrep.mem ip
        inf.infoPtr = ip ∧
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
      have hR : ∀ off, off.toNat + 8 ≤ 56 → sPrep.readU64 (ip + off) = st'.readU64 (ip + off) := fun off hfit => by
        have h8v : (8 : UInt64).toNat = 8 := rfl
        have h56 : (56 : UInt64).toNat = 56 := rfl
        have hno : ip.toNat + off.toNat < 2 ^ 64 := by omega
        have hnw : (ip + off).toNat + 8 ≤ 2 ^ 64 := by
          rw [u64_add_toNat_noWrap hno]; omega
        exact readU64_eq_of_memEqRange hnw fun y hy => by
          unfold inSpan at hy
          rw [u64_add_toNat_noWrap hno] at hy
          exact hAfter y (by unfold inSpanNat; omega)
      have h80 := ptr_add (b := bFull.slotPtr j) ABI.accDataLenOffset 80 rfl (by omega)
      have h8v : (8 : UInt64).toNat = 8 := rfl
      have hDlSt : st.readU64 (bFull.slotPtr j + ABI.accDataLenOffset) = UInt64.ofNat (bFull.acct j).data.size := by
        rw [readU64_eq_of_memEqRange (by rw [h80]; omega) (fun y hy => hBef y (by unfold inSpan at hy; rw [h80] at hy; omega))]
        exact (bFull.slot_info hNdJ).2.2.2.2.2.2.1
      have hInfoDL : (decodeOneInfo sPrep.mem ip).dataLen = UInt64.ofNat (bFull.acct j).data.size := by
        show memReadU64 sPrep.mem (ip + 16) = _
        rw [memReadU64_eq_readU64, hR 16 (by decide), hIs.2.2.2.2.2.2.1, hDlSt]
      have hInfoLam : (decodeOneInfo sPrep.mem ip).lamportsPtr = bFull.slotPtr j + ABI.accLamportsOffset := by
        show memReadU64 sPrep.mem (ip + 8) = _
        rw [memReadU64_eq_readU64, hR 8 (by decide), hIs.2.2.2.2.2.1]
      have hInfoData : (decodeOneInfo sPrep.mem ip).dataPtr = AccountView.dataPtr (bFull.slotPtr j) := by
        show memReadU64 sPrep.mem (ip + 24) = _
        rw [memReadU64_eq_readU64, hR 24 (by decide), hIs.2.2.2.2.2.2.2.1]
      have hInfoOwn : (decodeOneInfo sPrep.mem ip).ownerPtr = AccountView.ownerPtr (bFull.slotPtr j) := by
        show memReadU64 sPrep.mem (ip + 32) = _
        rw [memReadU64_eq_readU64, hR 32 (by decide), hIs.2.2.2.2.2.2.2.2.1]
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
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hInfoLam, h72]; omega
      · rw [hInfoLam, h72]; omega
      · rw [hInfoOwn, h40]; omega
      · rw [hInfoOwn, h40]; omega
      · rw [hInfoData, h88]; omega
      · rw [hInfoData, hInfoDL, h88, hModSz, hMaxInc]; omega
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
        have hAbv0m : ∀ y, ACC_MEM_LO.toNat ≤ y.toNat → s0m.mem y = bFull.sPre.mem y := fun y hy => by
          rw [hW0.2.2.2.2.2.2.2 y (fun hin => by unfold inSpanNat at hin; omega),
              congrFun (congrArg SvmState.mem hsA) y, hAbv y hy]
        have hAbv0 : ∀ y, ACC_MEM_LO.toNat ≤ y.toNat → s0.mem y = bFull.sPre.mem y := fun y hy => by
          rw [hI0W.2.2.2.2.2.2.2.2.2.2.2 y (fun hin => by unfold inSpanNat at hin; omega), hAbv0m y hy]
        have hI0Fld := hWriteInfoFields (ip := buf + 88) (j := ⟨5, by omega⟩) (by rw [h88NW]; omega)
          (fun y hy => by
            have hNotIx : ¬ inSpanNat buf 40 y := fun hin => by unfold inSpanNat at hy hin; rw [h88NW] at hy; omega
            have hW2Out : ∀ {st st' : SvmState} {cond : Bool} {mp ip a : Ptr} {w : UInt8},
                (ip.toNat + 56 ≤ buf.toNat + 256) → (buf.toNat + 144 ≤ ip.toNat) →
                (mp.toNat + 16 ≤ buf.toNat + 88) →
                (if cond then (do CPI.writeMeta mp a w 0; CPI.writeAccountInfo ip a) else pure ()) st = .ok () st' →
                inSpanNat (buf + 88) 56 y → st'.mem y = st.mem y :=
              fun {st st' cond mp ip a w} hi0 hi1 hm1 hSt hyy => by
              cases cond
              · simp only [Bool.false_eq_true, ↓reduceIte] at hSt; cases hSt; rfl
              · simp only [↓reduceIte] at hSt
                rcases (bind_ok_iff _ _ _ _ _).mp hSt with ⟨_, sm, hM, hI⟩
                have hmS := writeMeta_ok_spec mp a w 0 _ _ (by omega) hM
                have hiS := writeAccountInfo_ok_spec ip a _ _ (by omega) hI
                rw [hiS.2.2.2.2.2.2.2.2.2.2.2 y (fun hin => by unfold inSpanNat at hin hyy; rw [h88NW] at hyy; omega),
                    hmS.2.2.2.2.2.2.2 y (fun hin => by unfold inSpanNat at hin hyy; rw [h88NW] at hyy; omega)]
            rw [hS_Ix.2.2.2.2.2.2.2.2.2 y hNotIx,
                hW2Out (by rw [h200NW]; omega) (by rw [h200NW]; omega) (by rw [h72NW]; omega) hS2 hy,
                hW2Out (by rw [h144NW]; omega) (by rw [h144NW]; omega) (by rw [h56NW]; omega) hS1 hy])
          hNd5 hAbv0m hI0
        have hI0Add : ((decodeOneInfo sPrep.mem (buf + 88)).infoPtr + 16).toNat + 8 ≤ sBefore.stackSp.toNat := by
          have hP : (decodeOneInfo sPrep.mem (buf + 88)).infoPtr = buf + 88 := rfl
          rw [hP, ptr_add 16 16 rfl (by rw [h88NW]; omega), h88NW]; omega
        rcases hNum with rfl | rfl
        · change info ∈ decodeCpiInfos sPrep.mem (buf + 88) 1 at hIn
          rw [show decodeCpiInfos sPrep.mem (buf + 88) 1 = [decodeOneInfo sPrep.mem (buf + 88)] from rfl,
            List.mem_singleton] at hIn
          subst hIn
          exact ⟨hI0Add, hI0Fld.2⟩
        · obtain ⟨j1, j2, hNdJ1, hNdJ2, ha1Eq, ha2Eq⟩ := hExtNd rfl
          subst ha1Eq ha2Eq
          simp only [show ((3 : UInt64) == 3) = true by decide, ↓reduceIte] at hS1 hS2
          rcases (bind_ok_iff _ _ _ _ _).mp hS1 with ⟨_, s1m, hM1, hI1⟩
          rcases (bind_ok_iff _ _ _ _ _).mp hS2 with ⟨_, s2m, hM2, hI2⟩
          have hM1S := writeMeta_ok_spec _ _ _ _ _ _ (by rw [h56NW]; omega) hM1
          have hI1S := writeAccountInfo_ok_spec _ _ _ _ (by rw [h144NW]; omega) hI1
          have hM2S := writeMeta_ok_spec _ _ _ _ _ _ (by rw [h72NW]; omega) hM2
          have hI2S := writeAccountInfo_ok_spec _ _ _ _ (by rw [h200NW]; omega) hI2
          have hAbv1m : ∀ y, ACC_MEM_LO.toNat ≤ y.toNat → s1m.mem y = bFull.sPre.mem y := fun y hy => by
            rw [hM1S.2.2.2.2.2.2.2 y (fun hin => by unfold inSpanNat at hin; rw [h56NW] at hin; omega), hAbv0 y hy]
          have hAbv1 : ∀ y, ACC_MEM_LO.toNat ≤ y.toNat → s1.mem y = bFull.sPre.mem y := fun y hy => by
            rw [hI1S.2.2.2.2.2.2.2.2.2.2.2 y (fun hin => by unfold inSpanNat at hin; rw [h144NW] at hin; omega), hAbv1m y hy]
          have hAbv2m : ∀ y, ACC_MEM_LO.toNat ≤ y.toNat → s2m.mem y = bFull.sPre.mem y := fun y hy => by
            rw [hM2S.2.2.2.2.2.2.2 y (fun hin => by unfold inSpanNat at hin; rw [h72NW] at hin; omega), hAbv1 y hy]
          have hI1Fld := hWriteInfoFields (ip := buf + 88 + 56) (j := j1) (by rw [h144NW]; omega)
            (fun y hy => by
              have h1 : ¬ inSpanNat buf 40 y := fun hin => by unfold inSpanNat at hy hin; rw [h144NW] at hy; omega
              have h2 : ¬ inSpanNat (buf + 40 + 32) 10 y := fun hin => by unfold inSpanNat at hy hin; rw [h72NW, h144NW] at *; omega
              have h3 : ¬ inSpanNat (buf + 88 + 112) 51 y := fun hin => by unfold inSpanNat at hy hin; rw [h200NW, h144NW] at *; omega
              rw [hS_Ix.2.2.2.2.2.2.2.2.2 y h1, hI2S.2.2.2.2.2.2.2.2.2.2.2 y h3, hM2S.2.2.2.2.2.2.2 y h2])
            hNdJ1 hAbv1m hI1
          have hI2Fld := hWriteInfoFields (ip := buf + 88 + 112) (j := j2) (by rw [h200NW]; omega)
            (fun y hy => by
              have h1 : ¬ inSpanNat buf 40 y := fun hin => by unfold inSpanNat at hy hin; rw [h200NW] at hy; omega
              rw [hS_Ix.2.2.2.2.2.2.2.2.2 y h1])
            hNdJ2 hAbv2m hI2
          have hI1Add : ((decodeOneInfo sPrep.mem (buf + 88 + 56)).infoPtr + 16).toNat + 8 ≤ sBefore.stackSp.toNat := by
            have hP : (decodeOneInfo sPrep.mem (buf + 88 + 56)).infoPtr = buf + 88 + 56 := rfl
            rw [hP, ptr_add 16 16 rfl (by rw [h144NW]; omega), h144NW]; omega
          have hI2Add : ((decodeOneInfo sPrep.mem (buf + 88 + 112)).infoPtr + 16).toNat + 8 ≤ sBefore.stackSp.toNat := by
            have hP : (decodeOneInfo sPrep.mem (buf + 88 + 112)).infoPtr = buf + 88 + 112 := rfl
            rw [hP, ptr_add 16 16 rfl (by rw [h200NW]; omega), h200NW]; omega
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
          · exact ⟨hI0Add, hI0Fld.2⟩
          · exact ⟨hI1Add, hI1Fld.2⟩
          · exact ⟨hI2Add, hI2Fld.2⟩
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
              have hDlNat : info.dataLen.toNat < 2 ^ 64 - 10240 := by omega
              have hSumInc : (info.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat =
                  info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
                rw [u64_add_toNat_noWrap (by omega)]
              dsimp only [maxL]
              split
              · exact Nat.zero_le _
              · split
                · split
                  · rename_i hle
                    exact Nat.le_trans (UInt64.le_iff_toNat_le.mp hle) (Nat.le_of_eq hSumInc)
                  · exact Nat.le_of_eq hSumInc
                · exact Nat.le_add_right _ _
            have h8 : (8 : UInt64).toNat = 8 := rfl
            have h32 : (32 : UInt64).toNat = 32 := rfl
            have hLam2NW : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 := by
              rw [u64_add_toNat_noWrap (by omega), h8]; omega
            have hIpNW : (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64 := by
              have : sBefore.stackSp.toNat ≤ 2 ^ 64 := Nat.le_of_lt sBefore.stackSp.toNat_lt; omega
            have hf1 := not_u64_sub_lt x info.lamportsPtr 8 (by omega) (Or.inl (by omega))
            have hf2 := not_u64_sub_lt x info.ownerPtr 32 (by omega) (Or.inl (by omega))
            have hf3 := not_u64_sub_lt x (info.infoPtr + 16) 8 hIpNW (Or.inr (by rw [h8]; exact Nat.le_trans hIp hxLo))
            have hf4 := not_u64_sub_lt x (info.lamportsPtr + 8) 8 hLam2NW (Or.inl (by
              rw [u64_add_toNat_noWrap (by omega)]; omega))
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
        have hProgKey : inv.progKeyPtr = AccountView.keyPtr (bFull.slotPtr 4) := hS_Ix.2.2.2.2.1
        rw [hProgKey]
        have h40B : ACC_MEM_LO.toNat ≤ (bFull.slotPtr 4).toNat :=
          fullBundle_slotPtr_ge_accLo hB progId (by omega : 4 ≤ metas.length)
        have h4NW : (bFull.slotPtr 4).toNat + 88 + (bFull.acct ⟨4, by omega⟩).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
          fullBundle_slotPtr_noWrap hB progId (by omega : 4 < metas.length) hNd4
        have hK4 : (AccountView.keyPtr (bFull.slotPtr 4)).toNat = (bFull.slotPtr 4).toNat + 8 :=
          keyPtr_toNat_of_lt (by omega)
        have hEq4 := readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := bFull.sPre)
          (a := AccountView.keyPtr (bFull.slotPtr 4)) (by change (AccountView.keyPtr (bFull.slotPtr 4)).toNat + 32 ≤ 2 ^ 64; rw [hK4]; omega)
          (fun y hy => by
            have hyGe : ACC_MEM_LO.toNat ≤ y.toNat := by unfold inSpan at hy; rw [hK4] at hy; omega
            rw [hStackPrep y (by omega), hAbv y hyGe])
        rw [hEq4, bFull.lift_read_keyPtr hNd4]
        exact hSpl
      have hTokT : (memReadU64 sPrep.mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
          memReadU64 sPrep.mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
          memReadU64 sPrep.mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
          memReadU64 sPrep.mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = true := by
        unfold isSplTokenV1Inv at hInvSpl
        simp only [hInvSpl, beq_self_eq_true, Bool.and_self]
      have hSysF : ¬ (((memReadU64 sPrep.mem inv.progKeyPtr |||
          memReadU64 sPrep.mem (inv.progKeyPtr + 8) |||
          memReadU64 sPrep.mem (inv.progKeyPtr + 16) |||
          memReadU64 sPrep.mem (inv.progKeyPtr + 24)) == 0) = true) := by
        have hm := hTokT
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        rw [hm.1.1.1, hm.1.1.2, hm.1.2, hm.2]
        decide
      have hEqDef := hPol.1 sPrep.mem inv (Or.inl hInvSpl)
      rw [hPrepHdl, hCpiHdl] at hCallHdl
      rw [hCallHdl] at hEqDef
      have hDataPtr : inv.dataPtr = reqBuf := hS_Ix.2.2.2.2.2.2.2.1
      have hDataLen : inv.dataLen = 32 + k * 48 := by
        change memReadU64 sPrep.mem (buf + 32) = _
        rw [memReadU64_eq_readU64, hS_Ix.2.2.2.2.2.2.2.2.1]
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have h48 : (48 : UInt64).toNat = 48 := rfl
        have hkm : (k * 48).toNat = k.toNat * 48 := by
          rw [UInt64.toNat_mul, h48, Nat.mod_eq_of_lt (by omega)]
        have hK48 : (32 + k * 48).toNat < 2 ^ 56 := by
          rw [UInt64.toNat_add, h32, hkm, Nat.mod_eq_of_lt (by omega)]; omega
        have hTagLt : numAccs.toNat < 2 ^ 8 := by rcases hNum with rfl | rfl <;> decide
        exact packedLen_shr8 (32 + k * 48) numAccs hK48 hTagLt
      have hReqMem : sPrep.mem reqBuf = 2 := by rw [hStackPrep reqBuf hReqGe]; exact hReqOp
      have hLenGe1 : ¬ (inv.dataLen < 1) := by
        rw [hDataLen]
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have h48 : (48 : UInt64).toNat = 48 := rfl
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hkm : (k * 48).toNat = k.toNat * 48 := by
          rw [UInt64.toNat_mul, h48, Nat.mod_eq_of_lt (by omega)]
        intro hlt
        have hltN := UInt64.lt_iff_toNat_lt.mp hlt
        rw [UInt64.toNat_add, h32, hkm, Nat.mod_eq_of_lt (by omega), h1] at hltN
        omega
      unfold defaultCpiHandler at hEqDef
      rw [ite_eq_right hSysF, ite_eq_left hTokT, ite_eq_right hLenGe1, hDataPtr, hReqMem] at hEqDef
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
    obtain ⟨hIsNdEq, hs1⟩ := (isNonDupAcc_ok_iff _ _ _ _).mp hNdB
    subst hs1
    pbind' hBr _ sReqNd hReqNd
    obtain ⟨hBndT, hsReqNd⟩ := (require_ok_iff _ _ _ _ _).mp hReqNd
    subst hsReqNd
    have hNdExtraT : bFull.nonDup ⟨6 + k.toNat, h6k⟩ = true :=
      (isNonDup_and_nonDup_above hB progId h6k hAbv
        ((isNonDupAcc_ok_iff _ _ _ _).mpr ⟨by rw [← hIsNdEq, hBndT], rfl⟩)).2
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
  intro hm
  rcases List.mem_cons.mp hm with h0 | hm
  · omega
  · rcases List.mem_cons.mp hm with h1 | hm
    · omega
    · rcases List.mem_cons.mp hm with h3 | hm
      · omega
      · obtain ⟨j, hj1, _, heq⟩ := mem_mktIdxFrom hm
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

private theorem pmo_validateMatcherHeader (mcData reqSeq : UInt64) :
    PureMemOnly (validateMatcherHeader mcData reqSeq) := by
  unfold validateMatcherHeader MatcherRetHeader.get_magic MatcherRetHeader.get_status MatcherRetHeader.get_seq
  exact pmo_bind (pmo_rawLoadU32 _) fun _ =>
    pmo_bind (pmo_rawLoadU32 _) fun _ =>
    pmo_bind (pmo_rawLoadU64 _) fun _ => pmo_require _ _

private theorem pmo_validateMatcherLeg (legRetPtr maxQty limitPrice : UInt64) (takerIsBuying : UInt8) :
    PureMemOnly (validateMatcherLeg legRetPtr maxQty limitPrice takerIsBuying) := by
  unfold validateMatcherLeg
  by_cases hl : (limitPrice != 0) = true
  · simp only [hl, ↓reduceIte]
    by_cases ht : (takerIsBuying != 0) = true
    · simp only [ht, ↓reduceIte]
      exact pmo_bind (pmo_rawLoadU64 _) fun _ =>
        pmo_bind (pmo_rawLoadU64 _) fun _ =>
        pmo_bind (pmo_require _ _) fun _ =>
        pmo_bind (pmo_require _ _) fun _ => pmo_pure _
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      exact pmo_bind (pmo_rawLoadU64 _) fun _ =>
        pmo_bind (pmo_rawLoadU64 _) fun _ =>
        pmo_bind (pmo_require _ _) fun _ =>
        pmo_bind (pmo_require _ _) fun _ => pmo_pure _
  · simp only [hl, Bool.false_eq_true, ↓reduceIte]
    exact pmo_bind (pmo_rawLoadU64 _) fun _ =>
      pmo_bind (pmo_rawLoadU64 _) fun _ =>
      pmo_bind (pmo_require _ _) fun _ => pmo_pure _

private theorem settleMatcherOffersLoop_step {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sAfterCpi sEnd : SvmState}
    (hi8 : i < MAX_LEGS) (hik : i < k) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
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
    ∃ corePre corePost : SvmState,
      ∃ quotePtr maxQty limitPrice price qty : UInt64, ∃ mode buy : UInt8,
      ∃ long short : Ptr,
        validateMatcherLeg quotePtr maxQty limitPrice buy s = .ok (price, qty) s ∧
        0 < price ∧ price ≤ MAX_PRICE ∧ 0 < qty ∧ qty ≤ maxQty ∧
        (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) ∧
        (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) ∧
        corePre.readU8 (argsBuf + TradeArgs.modeOff) = mode ∧
        ((mode = 4 ∧ tradeNettedCore ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr (6 + i.toNat))
            long short argsBuf corePre = .ok () corePost ∧
            NettedOpenImEnforced ((fullBundle hB progId).dataPtr (6 + i.toNat)) long short argsBuf corePre corePost) ∨
          (mode ≠ 4 ∧ tradeCore ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr (6 + i.toNat))
            long short argsBuf corePre = .ok () corePost ∧
            (mode = 0 → PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot))) ∧
        DexPres (Dex.read s ((fullBundle hB progId).dataPtr 0)) (Dex.read corePost ((fullBundle hB progId).dataPtr 0)) ∧
        PflPres s corePost ((fullBundle hB progId).dataPtr 1) ∧
        PflPres s corePost ((fullBundle hB progId).dataPtr 3) ∧
        MktPres (Market.read s ((fullBundle hB progId).dataPtr (6 + i.toNat)))
          (Market.read corePost ((fullBundle hB progId).dataPtr (6 + i.toNat))) ∧
        (∀ j : Nat, (i + 1).toNat ≤ j → j < k.toNat →
          Market.read corePost ((fullBundle hB progId).dataPtr (6 + j)) =
            Market.read s ((fullBundle hB progId).dataPtr (6 + j))) ∧
        MemBelowBoundOr (argsBuf.toNat + 32) s corePost
          ((fullBundle hB progId).inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) ∧
        (∀ x, inSpanNat ((fullBundle hB progId).dataPtr 5) (16 + k.toNat * 16) x → corePost.mem x = sAfterCpi.mem x) ∧
        (∀ off, off.toNat + 8 ≤ 40 → corePost.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off)) ∧
        (∀ j : Nat, (i + 1).toNat ≤ j → j < k.toNat →
          corePost.readU64 (mktArr + UInt64.ofNat (j * 8)) = s.readU64 (mktArr + UInt64.ofNat (j * 8))) ∧
        (8 - (i + 1).toNat) * 2600 ≤ corePost.stackSp.toNat ∧
        corePost.stackSp.toNat ≤ argsBuf.toNat ∧
        settleMatcherOffersLoop ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
          ((fullBundle hB progId).dataPtr 3) ctxBuf (i + 1) corePost = .ok () sEnd := by
  have hi8Nat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
  have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
  have hI1 : (i + 1).toNat = i.toNat + 1 := by
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
  rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
  pbind' hOk kRd s1 hkRd; obtain ⟨hkEq, hs1⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkRd
  have hkRdEq : kRd = k := hkEq.trans hCtx3
  rw [hkRdEq, hs1, ite_eq_left hik] at hOk
  pbind' hOk ixPtr s2 h2; obtain ⟨h2Eq, hs2⟩ := (loadU64_ok_iff _ _ _ _ _).mp h2; rw [hs2] at hOk
  pbind' hOk mktArrRd s3 h3; obtain ⟨h3Eq, hs3⟩ := (loadU64_ok_iff _ _ _ _ _).mp h3
  have h3' : mktArrRd = mktArr := h3Eq.trans hCtx1
  rw [h3', hs3] at hOk
  pbind' hOk mcData s4 h4; obtain ⟨h4Eq, hs4⟩ := (loadU64_ok_iff _ _ _ _ _).mp h4; rw [hs4] at hOk
  pbind' hOk argsBufRd s5 h5; obtain ⟨h5Eq, hs5⟩ := (loadU64_ok_iff _ _ _ _ _).mp h5
  have h5' : argsBufRd = argsBuf := h5Eq.trans hCtx4
  rw [h5', hs5] at hOk
  pbind' hOk mkt s6 h6; obtain ⟨h6Eq, hs6⟩ := (loadU64_ok_iff _ _ _ _ _).mp h6
  obtain ⟨hjLt, hMktSlotI, hNdM, hSzM, hSvM⟩ := hMktPre i.toNat (Nat.le_refl _) hikNat
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hiMul8 : i * 8 = UInt64.ofNat (i.toNat * 8) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hMktEq : mkt = (fullBundle hB progId).slotPtr (6 + i.toNat) := by
    rw [h6Eq, hiMul8]; exact hMktSlotI
  rw [hMktEq, hs6] at hOk
  pbind' hOk mode s7 h7; obtain ⟨_, hs7⟩ := (loadU8_ok_iff _ _ _ _ _).mp h7; rw [hs7] at hOk
  pbind' hOk tIsL s8 h8L; obtain ⟨_, hs8⟩ := (loadU8_ok_iff _ _ _ _ _).mp h8L; rw [hs8] at hOk
  pbind' hOk maxQ s9 h9; obtain ⟨_, hs9⟩ := (loadU64_ok_iff _ _ _ _ _).mp h9; rw [hs9] at hOk
  pbind' hOk limP s10 h10; obtain ⟨_, hs10⟩ := (loadU64_ok_iff _ _ _ _ _).mp h10; rw [hs10] at hOk
  pbind' hOk quote s11 hVal
  rcases quote with ⟨price, qty⟩
  have hs11 : s11 = s := (pmo_validateMatcherLeg _ _ _ _ s s (price, qty) s11 rfl hVal).2
  have hValS : validateMatcherLeg (mcData + 16 + i * 16) maxQ limP
      (if (mode != 1 && tIsL != 0) || (mode == 1 && tIsL == 0) then 1 else 0) s = .ok (price, qty) s :=
    hs11 ▸ hVal
  have hv := Percolator.Verify.TypedTradeAndLiqSpecs.matcherLeg_valid hValS
  rw [hs11] at hOk
  dsimp only at hOk
  have hArgs32NoW : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := hArgs32Lt
  pbind' hOk _ s12 hSt0
  have hSt0B := stackStoreU64_below hArgs32NoW (by have : (0 : UInt64).toNat = 0 := rfl; omega) hSt0
  pbind' hOk _ s13 hSt1
  have hSt1B := stackStoreU64_below hArgs32NoW (by have : (8 : UInt64).toNat = 8 := rfl; omega) hSt1
  pbind' hOk _ s14 hSt2
  have hSt2B := stackStoreU8_below hArgs32NoW (by have : (9 : UInt64).toNat = 9 := rfl; omega) hSt2
  pbind' hOk _ s15 hSt3
  have hSt3B := stackStoreU64_below hArgs32NoW (by have : (16 : UInt64).toNat = 16 := rfl; omega) hSt3
  pbind' hOk _ s16 hSt4
  have hSt4B := stackStoreU64_below hArgs32NoW (by have : (24 : UInt64).toNat = 24 := rfl; omega) hSt4
  have hPreMem16 : MemBelowBoundOr (argsBuf.toNat + 32) s s16 (fun _ => False) :=
    hSt0B.1.trans_same (hSt1B.1.trans_same (hSt2B.1.trans_same (hSt3B.1.trans_same hSt4B.1)))
  have hSp16 : s16.stackSp = s.stackSp :=
    hSt4B.2.1.trans (hSt3B.2.1.trans (hSt2B.2.1.trans (hSt1B.2.1.trans hSt0B.2.1)))
  have hSl16 : s16.slot = s.slot :=
    hSt4B.2.2.trans (hSt3B.2.2.trans (hSt2B.2.2.trans (hSt1B.2.2.trans hSt0B.2.2)))
  have hDataMktEq : AccountView.dataPtr ((fullBundle hB progId).slotPtr (6 + i.toNat)) = (fullBundle hB progId).dataPtr (6 + i.toNat) := rfl
  rw [hDataMktEq] at hOk
  have qfBase : QuadFrame ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr (6 + i.toNat))
      ((fullBundle hB progId).dataPtr 1) ((fullBundle hB progId).dataPtr 3) :=
    ⟨⟨hSv0, hSvM, hSv1,
      (fullBundle hB progId).lift_disj_data (Fin.ne_of_val_ne (by omega : 0 ≠ 6 + i.toNat)) hNd0 hNdM hSz0 hSzM,
      (fullBundle hB progId).lift_disj_data (Fin.ne_of_val_ne (by omega : 0 ≠ 1)) hNd0 hNd1 hSz0 hSz1,
      (fullBundle hB progId).lift_disj_data (Fin.ne_of_val_ne (by omega : 6 + i.toNat ≠ 1)) hNdM hNd1 hSzM hSz1⟩,
     ⟨hSv0, hSvM, hSv3,
      (fullBundle hB progId).lift_disj_data (Fin.ne_of_val_ne (by omega : 0 ≠ 6 + i.toNat)) hNd0 hNdM hSz0 hSzM,
      (fullBundle hB progId).lift_disj_data (Fin.ne_of_val_ne (by omega : 0 ≠ 3)) hNd0 hNd3 hSz0 hSz3,
      (fullBundle hB progId).lift_disj_data (Fin.ne_of_val_ne (by omega : 6 + i.toNat ≠ 3)) hNdM hNd3 hSzM hSz3⟩,
     (fullBundle hB progId).lift_disj_data (Fin.ne_of_val_ne (by omega : 1 ≠ 3)) hNd1 hNd3 hSz1 hSz3⟩
  have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase hArgs32Lt hPreMem16
  have hRoom16 : StackRoom s16 2600 := by
    refine ⟨by rw [hSp16]; exact Nat.le_trans (Nat.le_mul_of_pos_left 2600 (by omega)) hSpLo,
            by rw [hSp16]; omega⟩
  have hInDirty : ∀ fL fS, (fL = (fullBundle hB progId).dataPtr 1 ∧ fS = (fullBundle hB progId).dataPtr 3 ∨
      fL = (fullBundle hB progId).dataPtr 3 ∧ fS = (fullBundle hB progId).dataPtr 1) →
      ∀ x, QuadWall ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr (6 + i.toNat)) fL fS x →
        (fullBundle hB progId).inDirtyDataSlots [0, 6 + i.toNat, 1, 3] x := by
    intro fL fS hFL x hW
    have hToDirty : ∀ (idx : Fin metas.length) (sz : UInt64),
        idx.val ∈ ([0, 6 + i.toNat, 1, 3] : List Nat) →
        (fullBundle hB progId).nonDup idx = true → sz.toNat ≤ ((fullBundle hB progId).acct idx).data.size →
        inSpan ((fullBundle hB progId).dataPtr idx.val) sz x →
        (fullBundle hB progId).inDirtyDataSlots [0, 6 + i.toNat, 1, 3] x := fun idx sz hi hn hsz hin =>
      ⟨idx, hi, hn, by unfold inSpan at hin; unfold inSpanNat; omega⟩
    rcases hW with hD | hM | hL | hS
    · exact hToDirty ⟨0, by omega⟩ Dex.size (by simp) hNd0 hSz0 hD
    · exact hToDirty ⟨6 + i.toNat, hjLt⟩ Market.size (by simp) hNdM hSzM hM
    · rcases hFL with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hToDirty ⟨1, by omega⟩ PflOff.size (by simp) hNd1 hSz1 hL
      · exact hToDirty ⟨3, by omega⟩ PflOff.size (by simp) hNd3 hSz3 hL
    · rcases hFL with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hToDirty ⟨3, by omega⟩ PflOff.size (by simp) hNd3 hSz3 hS
      · exact hToDirty ⟨1, by omega⟩ PflOff.size (by simp) hNd1 hSz1 hS
  have hStepPost : ∀ {corePost : SvmState} {fL fS : Ptr},
      (fL = (fullBundle hB progId).dataPtr 1 ∧ fS = (fullBundle hB progId).dataPtr 3 ∨
        fL = (fullBundle hB progId).dataPtr 3 ∧ fS = (fullBundle hB progId).dataPtr 1) →
      MemBelowSpOr s16 corePost (QuadWall ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr (6 + i.toNat)) fL fS) →
      StackStep s16 corePost 2600 →
      (DexPres (Dex.read s16 ((fullBundle hB progId).dataPtr 0)) (Dex.read corePost ((fullBundle hB progId).dataPtr 0)) ∧
       PflPres s16 corePost ((fullBundle hB progId).dataPtr 1) ∧ PflPres s16 corePost ((fullBundle hB progId).dataPtr 3) ∧
       MktPres (Market.read s16 ((fullBundle hB progId).dataPtr (6 + i.toNat)))
         (Market.read corePost ((fullBundle hB progId).dataPtr (6 + i.toNat)))) →
      (DexPres (Dex.read s ((fullBundle hB progId).dataPtr 0)) (Dex.read corePost ((fullBundle hB progId).dataPtr 0)) ∧
       PflPres s corePost ((fullBundle hB progId).dataPtr 1) ∧ PflPres s corePost ((fullBundle hB progId).dataPtr 3) ∧
       MktPres (Market.read s ((fullBundle hB progId).dataPtr (6 + i.toNat)))
         (Market.read corePost ((fullBundle hB progId).dataPtr (6 + i.toNat))) ∧
       (∀ j : Nat, (i + 1).toNat ≤ j → j < k.toNat →
         Market.read corePost ((fullBundle hB progId).dataPtr (6 + j)) = Market.read s ((fullBundle hB progId).dataPtr (6 + j))) ∧
       MemBelowBoundOr (argsBuf.toNat + 32) s corePost ((fullBundle hB progId).inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) ∧
       (∀ x, inSpanNat ((fullBundle hB progId).dataPtr 5) (16 + k.toNat * 16) x → corePost.mem x = sAfterCpi.mem x) ∧
       (∀ off, off.toNat + 8 ≤ 40 → corePost.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off)) ∧
       (∀ j : Nat, (i + 1).toNat ≤ j → j < k.toNat →
         corePost.readU64 (mktArr + UInt64.ofNat (j * 8)) = s.readU64 (mktArr + UInt64.ofNat (j * 8))) ∧
       (8 - (i + 1).toNat) * 2600 ≤ corePost.stackSp.toNat ∧ corePost.stackSp.toNat ≤ argsBuf.toNat) := by
    intro corePost fL fS hFL hMemP hStP ⟨hDP, hP1P, hP3P, hMP⟩
    have hCoreMem : MemBelowBoundOr (argsBuf.toNat + 32) s16 corePost ((fullBundle hB progId).inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
      hMemP.weaken (by rw [hSp16]; omega) (hInDirty fL fS hFL)
    have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost ((fullBundle hB progId).inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
      (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same hCoreMem
    have hDP' : DexPres (Dex.read s ((fullBundle hB progId).dataPtr 0)) (Dex.read corePost ((fullBundle hB progId).dataPtr 0)) := by
      rw [← hQuad16.1]; exact hDP
    have hMP' : MktPres (Market.read s ((fullBundle hB progId).dataPtr (6 + i.toNat)))
        (Market.read corePost ((fullBundle hB progId).dataPtr (6 + i.toNat))) := by
      rw [← hQuad16.2.1]; exact hMP
    have hP1' : PflPres s corePost ((fullBundle hB progId).dataPtr 1) := hQuad16.2.2.2.2.2.2.1.trans hP1P
    have hP3' : PflPres s corePost ((fullBundle hB progId).dataPtr 3) := hQuad16.2.2.2.2.2.2.2.trans hP3P
    have hDisjSlot : ∀ (idx : Fin metas.length) (sz : UInt64),
        (fullBundle hB progId).nonDup idx = true → idx.val ≠ 0 → idx.val ≠ 6 + i.toNat → idx.val ≠ 1 → idx.val ≠ 3 →
        sz.toNat ≤ ((fullBundle hB progId).acct idx).data.size →
        ∀ x, inSpanNat ((fullBundle hB progId).dataPtr idx.val) sz.toNat x →
          ¬ (fullBundle hB progId).inDirtyDataSlots [0, 6 + i.toNat, 1, 3] x := by
      intro idx sz hndI hn0 hnM hn1 hn3 hszI x hx ⟨idxD, hMemD, hndD, hxD⟩
      have hNe : idx ≠ idxD := by
        intro heq; rw [← heq] at hMemD
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemD
        rcases hMemD with h | h | h | h <;> contradiction
      have hI1' := ((fullBundle hB progId).slot_info hndI).2.1
      have hI2' := ((fullBundle hB progId).slot_info hndD).2.1
      have hPD1 := dataPtr_toNat_of_lt (a := (fullBundle hB progId).slotPtr idx.val) (by omega)
      have hPD2 := dataPtr_toNat_of_lt (a := (fullBundle hB progId).slotPtr idxD.val) (by omega)
      have hS1 : inSlotFull ((fullBundle hB progId).slotPtr idx.val) ((fullBundle hB progId).acct idx).data.size x := by
        unfold inSlotFull inSpanNat; unfold TxSlotBundle.dataPtr at hx; unfold inSpanNat at hx
        rw [hPD1] at hx; omega
      have hS2 : inSlotFull ((fullBundle hB progId).slotPtr idxD.val) ((fullBundle hB progId).acct idxD).data.size x := by
        unfold inSlotFull inSpanNat; unfold TxSlotBundle.dataPtr at hxD; unfold inSpanNat at hxD
        rw [hPD2] at hxD; omega
      exact inSlotFull_disjoint_of_ne c metas signers ix progId (fullBundle hB progId).hB idx.isLt idxD.isLt
        (Fin.val_ne_of_ne hNe) ((fullBundle hB progId).hNonDup idx hndI) ((fullBundle hB progId).hNonDup idxD hndD) hS2 hS1
    have hOthMkt : ∀ j : Nat, (i + 1).toNat ≤ j → j < k.toNat →
        Market.read corePost ((fullBundle hB progId).dataPtr (6 + j)) = Market.read s ((fullBundle hB progId).dataPtr (6 + j)) := by
      intro j hj1 hj2
      obtain ⟨hjLtJ, _, hNdJ, hSzJ, hSvJ⟩ := hMktPre j (by omega) hj2
      apply Market.read_eq_of_mem_agree hSvJ
      intro x hx
      refine (hTotMem x ?_).symm
      rintro (hLo | hDir)
      · have := hSvJ.1; unfold inSpan at hx; omega
      · exact hDisjSlot ⟨6 + j, hjLtJ⟩ Market.size hNdJ (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) hSzJ x
          (by unfold inSpan at hx; unfold inSpanNat; exact hx) hDir
    have hMcPost : ∀ x, inSpanNat ((fullBundle hB progId).dataPtr 5) (16 + k.toNat * 16) x → corePost.mem x = sAfterCpi.mem x := by
      intro x hx
      rw [hTotMem x ?_, hMcAgree x hx]
      have h5Ge := fullBundle_slotPtr_ge_accLo hB progId (by omega : 5 ≤ metas.length)
      have h5NW := fullBundle_slotPtr_noWrap hB progId (j := 5) (by omega) hNd5
      have h5DP : ((fullBundle hB progId).dataPtr 5).toNat = ((fullBundle hB progId).slotPtr 5).toNat + 88 := by
        unfold TxSlotBundle.dataPtr; exact dataPtr_toNat_of_lt (by omega)
      have hSz5U : (UInt64.ofNat (16 + k.toNat * 16)).toNat = 16 + k.toNat * 16 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rintro (hLo | hDir)
      · unfold inSpanNat at hx; rw [h5DP] at hx; omega
      · exact hDisjSlot ⟨5, by omega⟩ (UInt64.ofNat (16 + k.toNat * 16)) hNd5 (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by rw [hSz5U]; exact hMcSz)
          x (by rw [hSz5U]; exact hx) hDir
    have hCtxPost : ∀ off, off.toNat + 8 ≤ 40 → corePost.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := by
      intro off hfit
      have hcb : (ctxBuf + off).toNat = ctxBuf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      apply readU64_eq_of_mem_agree (by rw [hcb]; omega)
      intro x hx
      refine hTotMem x ?_
      rintro (hLo | hDir)
      · unfold inSpanNat at hx; rw [hcb] at hx; omega
      · exact absurd hDir (by
          rintro ⟨idxD, _, hndD, hxD⟩
          have := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt idxD.isLt)
          have hID := ((fullBundle hB progId).slot_info hndD).2.1
          have hPD := dataPtr_toNat_of_lt (a := (fullBundle hB progId).slotPtr idxD.val) (by omega)
          unfold inSpanNat at hx hxD; rw [hcb] at hx
          unfold TxSlotBundle.dataPtr at hxD; rw [hPD] at hxD; omega)
    have hMktArrPost : ∀ j : Nat, (i + 1).toNat ≤ j → j < k.toNat →
        corePost.readU64 (mktArr + UInt64.ofNat (j * 8)) = s.readU64 (mktArr + UInt64.ofNat (j * 8)) := by
      intro j _ hj2
      have hjU : (UInt64.ofNat (j * 8)).toNat = j * 8 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hmb : (mktArr + UInt64.ofNat (j * 8)).toNat = mktArr.toNat + j * 8 := by
        rw [u64_add_toNat_noWrap (a := mktArr) (b := UInt64.ofNat (j * 8)) (by rw [hjU]; omega), hjU]
      apply readU64_eq_of_mem_agree (by rw [hmb]; omega)
      intro x hx
      refine hTotMem x ?_
      rintro (hLo | hDir)
      · unfold inSpanNat at hx; rw [hmb] at hx; omega
      · exact absurd hDir (by
          rintro ⟨idxD, _, hndD, hxD⟩
          have := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt idxD.isLt)
          have hID := ((fullBundle hB progId).slot_info hndD).2.1
          have hPD := dataPtr_toNat_of_lt (a := (fullBundle hB progId).slotPtr idxD.val) (by omega)
          unfold inSpanNat at hx hxD; rw [hmb] at hx
          unfold TxSlotBundle.dataPtr at hxD; rw [hPD] at hxD; omega)
    have hSpNext : (8 - (i + 1).toNat) * 2600 ≤ corePost.stackSp.toNat ∧ corePost.stackSp.toNat ≤ argsBuf.toNat := by
      have hStep1 : 8 - (i + 1).toNat + 1 = 8 - i.toNat := by omega
      have hMul : (8 - (i + 1).toNat) * 2600 + 2600 = (8 - i.toNat) * 2600 := by
        calc (8 - (i + 1).toNat) * 2600 + 2600
            = (8 - (i + 1).toNat + 1) * 2600 := by rw [Nat.add_mul, Nat.one_mul]
          _ = (8 - i.toNat) * 2600 := by rw [hStep1]
      have hGe16 : (8 - (i + 1).toNat) * 2600 + 2600 ≤ s16.stackSp.toNat := by
        rw [hSp16, hMul]; exact hSpLo
      exact ⟨Nat.le_trans (Nat.le_sub_of_add_le hGe16) hStP.1,
             Nat.le_trans hStP.2 (by rw [hSp16]; exact hSpHi)⟩
    exact ⟨hDP', hP1', hP3', hMP', hOthMkt, hTotMem, hMcPost, hCtxPost, hMktArrPost, hSpNext⟩
  have hMode16 : s16.readU8 (argsBuf + TradeArgs.modeOff) = mode := by
    have hOffM : TradeArgs.modeOff = 8 := rfl
    have h8v : (8 : UInt64).toNat = 8 := rfl
    have h9v : (9 : UInt64).toNat = 9 := rfl
    have h16v : (16 : UInt64).toNat = 16 := rfl
    have h24v : (24 : UInt64).toNat = 24 := rfl
    have h8NW : (argsBuf + 8).toNat = argsBuf.toNat + 8 := u64_add_toNat_noWrap (a := argsBuf) (b := 8) (by omega)
    have h9NW : (argsBuf + 9).toNat = argsBuf.toNat + 9 := u64_add_toNat_noWrap (a := argsBuf) (b := 9) (by omega)
    have h16NW : (argsBuf + 16).toNat = argsBuf.toNat + 16 := u64_add_toNat_noWrap (a := argsBuf) (b := 16) (by omega)
    have h24NW : (argsBuf + 24).toNat = argsBuf.toNat + 24 := u64_add_toNat_noWrap (a := argsBuf) (b := 24) (by omega)
    have h16_15 : s16.mem (argsBuf + 8) = s15.mem (argsBuf + 8) := by
      rw [(storeU64_ok_iff _ _ _ _ _ _).mp hSt4]
      exact mem_writeU64_outside_span s15 (argsBuf + 24) (argsBuf + 8) price (by rw [h24NW]; omega)
        (fun hin => by unfold inSpan at hin; rw [h24NW, h8NW] at hin; omega)
    have h15_14 : s15.mem (argsBuf + 8) = s14.mem (argsBuf + 8) := by
      rw [(storeU64_ok_iff _ _ _ _ _ _).mp hSt3]
      exact mem_writeU64_outside_span s14 (argsBuf + 16) (argsBuf + 8) qty (by rw [h16NW]; omega)
        (fun hin => by unfold inSpan at hin; rw [h16NW, h8NW] at hin; omega)
    have h14_13 : s14.mem (argsBuf + 8) = s13.mem (argsBuf + 8) := by
      rw [(storeU8_ok_iff _ _ _ _ _ _).mp hSt2]
      have hne : argsBuf + 8 ≠ argsBuf + 9 := fun heq => by
        have := congrArg UInt64.toNat heq; rw [h8NW, h9NW] at this; omega
      simp only [SvmState.writeU8]
      exact ite_eq_right (fun hb => hne (beq_iff_eq.mp hb))
    have h13_v : s13.mem (argsBuf + 8) = mode := by
      rw [(storeU64_ok_iff _ _ _ _ _ _).mp hSt1]
      have hDiff : ∀ (c : UInt64), 1 ≤ c.toNat → c.toNat ≤ 7 → argsBuf + 8 ≠ argsBuf + 8 + c := by
        intro c hc1 hc7 heq
        have hno : (argsBuf + 8 + c).toNat = (argsBuf + 8).toNat + c.toNat :=
          u64_add_toNat_noWrap (by rw [h8NW]; omega)
        have hnat := congrArg UInt64.toNat heq
        rw [hno] at hnat; omega
      have hbeq : ∀ (c : UInt64), 1 ≤ c.toNat → c.toNat ≤ 7 → (argsBuf + 8 == argsBuf + 8 + c) = false :=
        fun c h1 h7 => beq_false_of_ne (hDiff c h1 h7)
      unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
      simp only [show argsBuf + 8 + 2 + 1 = argsBuf + 8 + 3 from by rw [UInt64.add_assoc]; rfl,
        show argsBuf + 8 + 4 + 1 = argsBuf + 8 + 5 from by rw [UInt64.add_assoc]; rfl,
        show argsBuf + 8 + 4 + 2 = argsBuf + 8 + 6 from by rw [UInt64.add_assoc]; rfl,
        show argsBuf + 8 + 6 + 1 = argsBuf + 8 + 7 from by rw [UInt64.add_assoc]; rfl,
        hbeq 1 (by decide) (by decide), hbeq 2 (by decide) (by decide),
        hbeq 3 (by decide) (by decide), hbeq 4 (by decide) (by decide),
        hbeq 5 (by decide) (by decide), hbeq 6 (by decide) (by decide),
        hbeq 7 (by decide) (by decide),
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      apply UInt8.toNat_inj.mp
      simp [UInt64.toUInt32, UInt32.toUInt16, UInt16.toUInt8]
    change s16.mem (argsBuf + TradeArgs.modeOff) = mode
    rw [hOffM, h16_15, h15_14, h14_13, h13_v]
  by_cases hm4 : (mode == 4) = true
  · rw [ite_eq_left hm4] at hOk
    have hm4Eq : mode = 4 := beq_iff_eq.mp hm4
    pbind' hOk _ corePost hCore
    by_cases hTL : (tIsL != 0) = true
    · simp only [hTL, ↓reduceIte] at hCore
      have hSpec := tradeNettedCore_spec qfBase hRoom16 hCore
      have hEnd := hStepPost (Or.inl ⟨rfl, rfl⟩) hSpec.2.2.2.2.1 hSpec.2.2.2.2.2.1
        ⟨hSpec.1, hSpec.2.2.1, hSpec.2.2.2.1, hSpec.2.1⟩
      exact ⟨s16, corePost, mcData + 16 + i * 16, maxQ, limP, price, qty, mode, _,
        (fullBundle hB progId).dataPtr 1, (fullBundle hB progId).dataPtr 3, hValS, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hMode16,
        Or.inl ⟨hm4Eq, hCore, hSpec.2.2.2.2.2.2.2⟩,
        hEnd.1, hEnd.2.1, hEnd.2.2.1, hEnd.2.2.2.1, hEnd.2.2.2.2.1, hEnd.2.2.2.2.2.1,
        hEnd.2.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.2.2.1,
        hEnd.2.2.2.2.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.2.2.2.2, hOk⟩
    · simp only [hTL, Bool.false_eq_true, ↓reduceIte] at hCore
      have hSpec := tradeNettedCore_spec qfBase.swap hRoom16 hCore
      have hEnd := hStepPost (Or.inr ⟨rfl, rfl⟩) hSpec.2.2.2.2.1 hSpec.2.2.2.2.2.1
        ⟨hSpec.1, hSpec.2.2.2.1, hSpec.2.2.1, hSpec.2.1⟩
      exact ⟨s16, corePost, mcData + 16 + i * 16, maxQ, limP, price, qty, mode, _,
        (fullBundle hB progId).dataPtr 3, (fullBundle hB progId).dataPtr 1, hValS, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hMode16,
        Or.inl ⟨hm4Eq, hCore, hSpec.2.2.2.2.2.2.2⟩,
        hEnd.1, hEnd.2.1, hEnd.2.2.1, hEnd.2.2.2.1, hEnd.2.2.2.2.1, hEnd.2.2.2.2.2.1,
        hEnd.2.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.2.2.1,
        hEnd.2.2.2.2.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.2.2.2.2, hOk⟩
  · rw [ite_eq_right hm4] at hOk
    have hm4Ne : mode ≠ 4 := fun h => hm4 (beq_iff_eq.mpr h)
    pbind' hOk _ corePost hCore
    have hRoom800 : StackRoom s16 800 := hRoom16.mono (by omega)
    by_cases hTL : (tIsL != 0) = true
    · simp only [hTL, ↓reduceIte] at hCore
      have hSpec := tradeCore_spec qfBase hRoom800 hCore
      have hEnd := hStepPost (Or.inl ⟨rfl, rfl⟩) hSpec.2.2.2.2.1
        ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide : 800 ≤ 2600) _) hSpec.2.2.2.2.2.1.1, hSpec.2.2.2.2.2.1.2⟩
        ⟨hSpec.1, hSpec.2.2.1, hSpec.2.2.2.1, hSpec.2.1⟩
      have hCoreP :
          (mode = 4 ∧ tradeNettedCore ((fullBundle hB progId).dataPtr 0)
              ((fullBundle hB progId).dataPtr (6 + i.toNat)) ((fullBundle hB progId).dataPtr 1)
              ((fullBundle hB progId).dataPtr 3) argsBuf s16 = .ok () corePost ∧
              NettedOpenImEnforced ((fullBundle hB progId).dataPtr (6 + i.toNat)) ((fullBundle hB progId).dataPtr 1)
                ((fullBundle hB progId).dataPtr 3) argsBuf s16 corePost) ∨
          (mode ≠ 4 ∧ tradeCore ((fullBundle hB progId).dataPtr 0)
              ((fullBundle hB progId).dataPtr (6 + i.toNat)) ((fullBundle hB progId).dataPtr 1)
              ((fullBundle hB progId).dataPtr 3) argsBuf s16 = .ok () corePost ∧
              (mode = 0 → PortImOk corePost ((fullBundle hB progId).dataPtr 1) s16.slot ∧
                PortImOk corePost ((fullBundle hB progId).dataPtr 3) s16.slot)) :=
        Or.inr ⟨hm4Ne, hCore, fun hm0 => hSpec.2.2.2.2.2.2.2.1 (hMode16.trans hm0)⟩
      exact ⟨s16, corePost, mcData + 16 + i * 16, maxQ, limP, price, qty, mode, _,
        (fullBundle hB progId).dataPtr 1, (fullBundle hB progId).dataPtr 3, hValS, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hMode16, hCoreP,
        hEnd.1, hEnd.2.1, hEnd.2.2.1, hEnd.2.2.2.1, hEnd.2.2.2.2.1, hEnd.2.2.2.2.2.1,
        hEnd.2.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.2.2.1,
        hEnd.2.2.2.2.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.2.2.2.2, hOk⟩
    · simp only [hTL, Bool.false_eq_true, ↓reduceIte] at hCore
      have hSpec := tradeCore_spec qfBase.swap hRoom800 hCore
      have hEnd := hStepPost (Or.inr ⟨rfl, rfl⟩) hSpec.2.2.2.2.1
        ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide : 800 ≤ 2600) _) hSpec.2.2.2.2.2.1.1, hSpec.2.2.2.2.2.1.2⟩
        ⟨hSpec.1, hSpec.2.2.2.1, hSpec.2.2.1, hSpec.2.1⟩
      have hCoreP :
          (mode = 4 ∧ tradeNettedCore ((fullBundle hB progId).dataPtr 0)
              ((fullBundle hB progId).dataPtr (6 + i.toNat)) ((fullBundle hB progId).dataPtr 3)
              ((fullBundle hB progId).dataPtr 1) argsBuf s16 = .ok () corePost ∧
              NettedOpenImEnforced ((fullBundle hB progId).dataPtr (6 + i.toNat)) ((fullBundle hB progId).dataPtr 3)
                ((fullBundle hB progId).dataPtr 1) argsBuf s16 corePost) ∨
          (mode ≠ 4 ∧ tradeCore ((fullBundle hB progId).dataPtr 0)
              ((fullBundle hB progId).dataPtr (6 + i.toNat)) ((fullBundle hB progId).dataPtr 3)
              ((fullBundle hB progId).dataPtr 1) argsBuf s16 = .ok () corePost ∧
              (mode = 0 → PortImOk corePost ((fullBundle hB progId).dataPtr 3) s16.slot ∧
                PortImOk corePost ((fullBundle hB progId).dataPtr 1) s16.slot)) :=
        Or.inr ⟨hm4Ne, hCore, fun hm0 => hSpec.2.2.2.2.2.2.2.1 (hMode16.trans hm0)⟩
      exact ⟨s16, corePost, mcData + 16 + i * 16, maxQ, limP, price, qty, mode, _,
        (fullBundle hB progId).dataPtr 3, (fullBundle hB progId).dataPtr 1, hValS, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hMode16, hCoreP,
        hEnd.1, hEnd.2.1, hEnd.2.2.1, hEnd.2.2.2.1, hEnd.2.2.2.2.1, hEnd.2.2.2.2.2.1,
        hEnd.2.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.2.2.1,
        hEnd.2.2.2.2.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.2.2.2.2, hOk⟩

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
  by_cases hi8 : i < MAX_LEGS
  · have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    by_cases hik : i < k
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      have hI1 : (i + 1).toNat = i.toNat + 1 := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨corePre, corePost, quotePtr, maxQty, limitPrice, price, qty, mode, buy, long, short,
        hVal, hP1, hP2, hQ1, hQ2, hL1, hL2, _hMode, hCore, hDP, hP1P, hP3P, hMP, hOthM, hMemStep, hMcPost,
        hCtxPost, hMktArrPost, hSpLo', hSpHi', hRecOk⟩ :=
        settleMatcherOffersLoop_step hB progId hi8 hik hkLe hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi
          hMcSz hMcAgree hCtx1 hCtx3 hCtx4 hNd0 hNd1 hNd3 hNd5 hSz0 hSz1 hSz3 hSv0 hSv1 hSv3
          hMktPre hOk
      obtain ⟨hDRec, hP1Rec, hP3Rec, hMRec, hMemRec, hMcEnd, hImRec⟩ :=
        settleMatcherOffersLoop_spec_full hB progId (i := i + 1) (by omega) hkLe hMLen hArgsFit hCtxMkt hMktHi
          hSpLo' hSpHi' hMcSz hMcPost
          ((hCtxPost 8 (by decide)).trans hCtx1)
          ((hCtxPost 24 (by decide)).trans hCtx3)
          ((hCtxPost 32 (by decide)).trans hCtx4)
          hNd0 hNd1 hNd3 hNd5 hSz0 hSz1 hSz3 hSv0 hSv1 hSv3
          (fun j hj1 hj2 => by
            obtain ⟨hjLt, hSlot, hNdJ, hSzJ, hSvJ⟩ := hMktPre j (by omega) hj2
            exact ⟨hjLt, (hMktArrPost j hj1 hj2).trans hSlot, hNdJ, hSzJ, hSvJ⟩)
          hRecOk
      have hDirtyStepSub : ∀ x, (fullBundle hB progId).inDirtyDataSlots [0, 6 + i.toNat, 1, 3] x →
          (fullBundle hB progId).inDirtyDataSlots (0 :: 1 :: 3 :: mktIdxFrom i k) x := by
        rintro x ⟨idx, hMemD, hndD, hInD⟩
        refine ⟨idx, ?_, hndD, hInD⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemD ⊢
        rcases hMemD with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (by rw [h]; exact mem_mktIdxFrom_self hikNat)))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      have hDirtyRecSub : ∀ x, (fullBundle hB progId).inDirtyDataSlots (0 :: 1 :: 3 :: mktIdxFrom (i + 1) k) x →
          (fullBundle hB progId).inDirtyDataSlots (0 :: 1 :: 3 :: mktIdxFrom i k) x := by
        rintro x ⟨idx, hMemD, hndD, hInD⟩
        refine ⟨idx, ?_, hndD, hInD⟩
        simp only [List.mem_cons] at hMemD ⊢
        rcases hMemD with h0 | h1 | h3 | hM
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (mem_mktIdxFrom_succ hI1 hM)))
      have hMemTot : MemBelowBoundOr (argsBuf.toNat + 32) s sEnd
          ((fullBundle hB progId).inDirtyDataSlots (0 :: 1 :: 3 :: mktIdxFrom i k)) :=
        (hMemStep.weaken (Nat.le_refl _) hDirtyStepSub).trans_same (hMemRec.weaken (Nat.le_refl _) hDirtyRecSub)
      have hMktsTot : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
          MktPres (Market.read s ((fullBundle hB progId).dataPtr (6 + j)))
            (Market.read sEnd ((fullBundle hB progId).dataPtr (6 + j))) := by
        intro j hj1 hj2
        by_cases hji : j = i.toNat
        · subst hji
          obtain ⟨hjLtI, _, hNdI, hSzI, hSvI⟩ := hMktPre i.toNat (Nat.le_refl _) hikNat
          have hAgreeI : AccMemUnchanged corePost sEnd ((fullBundle hB progId).dataPtr (6 + i.toNat)) Market.size := by
            intro x hx
            refine (hMemRec x ?_).symm
            rintro (hLo | ⟨idxD, hMemD, hndD, hxD⟩)
            · have := hSvI.1; unfold inSpan at hx; omega
            · have hNeI : (⟨6 + i.toNat, hjLtI⟩ : Fin metas.length) ≠ idxD := by
                intro heq; rw [← heq] at hMemD
                exact not_mem_dirty_prev_mkt hI1 hMemD
              have hI1' := ((fullBundle hB progId).slot_info hNdI).2.1
              have hI2' := ((fullBundle hB progId).slot_info hndD).2.1
              dsimp only at hI1'
              have hPD1 := dataPtr_toNat_of_lt (a := (fullBundle hB progId).slotPtr (6 + i.toNat)) (by omega)
              have hPD2 := dataPtr_toNat_of_lt (a := (fullBundle hB progId).slotPtr idxD.val) (by omega)
              have hS1 : inSlotFull ((fullBundle hB progId).slotPtr (6 + i.toNat))
                  ((fullBundle hB progId).acct ⟨6 + i.toNat, hjLtI⟩).data.size x := by
                unfold inSlotFull inSpanNat; unfold inSpan at hx; unfold TxSlotBundle.dataPtr at hx
                rw [hPD1] at hx; omega
              have hS2 : inSlotFull ((fullBundle hB progId).slotPtr idxD.val)
                  ((fullBundle hB progId).acct idxD).data.size x := by
                unfold inSlotFull inSpanNat; unfold TxSlotBundle.dataPtr at hxD; unfold inSpanNat at hxD
                rw [hPD2] at hxD; omega
              exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hjLtI idxD.isLt
                (Fin.val_ne_of_ne hNeI) ((fullBundle hB progId).hNonDup _ hNdI) ((fullBundle hB progId).hNonDup _ hndD) hS2 hS1
          have hReadEq : Market.read sEnd ((fullBundle hB progId).dataPtr (6 + i.toNat)) =
              Market.read corePost ((fullBundle hB progId).dataPtr (6 + i.toNat)) :=
            Market.read_eq_of_mem_agree hSvI hAgreeI
          rw [hReadEq]; exact hMP
        · have hjGe : (i + 1).toNat ≤ j := by omega
          rw [← hOthM j hjGe hj2]
          exact hMRec j hjGe hj2
      exact ⟨hDP.trans hDRec, hP1P.trans hP1Rec, hP3P.trans hP3Rec, hMktsTot, hMemTot, hMcEnd,
        .leg hiNat (by rw [hCtx3]; exact hik) hVal hP1 hP2 hQ1 hQ2 hL1 hL2 hCore hImRec⟩
    · rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
      pbind' hOk kRd s1 hkRd; obtain ⟨hkEq, hs1⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkRd
      rw [hkEq.trans hCtx3, hs1, ite_eq_right hik] at hOk
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      refine ⟨DexPres.refl _, PflPres.refl _ _, PflPres.refl _ _, fun _ _ _ => MktPres.refl _,
        MemBelowBoundOr.refl _ _ _, hMcAgree, .done (Or.inr (by
          rw [hCtx3]
          exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt fun hn => hik (UInt64.lt_iff_toNat_lt.mpr hn))))⟩
  · rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    refine ⟨DexPres.refl _, PflPres.refl _ _, PflPres.refl _ _, fun _ _ _ => MktPres.refl _,
      MemBelowBoundOr.refl _ _ _, hMcAgree, .done (Or.inl (Nat.le_of_not_gt fun hn =>
        hi8 (UInt64.lt_iff_toNat_lt.mpr hn)))⟩
termination_by 8 - i.toNat
decreasing_by
  have _ : (1 : UInt64).toNat = 1 := rfl
  omega

private theorem hdr_unchanged_of_memStackOr_dirtyDataSlots
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {s1 s2 : SvmState} {dirty : List Nat}
    (hMem : MemStackOr s1 s2 (b.inDirtyDataSlots dirty))
    {i : Fin k} (hnd : b.nonDup i = true) :
    AccMemUnchanged s1 s2 (b.slotPtr i.val) 88 := by
  have hI := b.slot_info hnd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hSv : SpanValid (b.slotPtr i.val) 88 := ⟨by omega, by omega⟩
  apply hMem.accMemUnchanged hSv
  rintro x hx ⟨j, _, hjNd, hjIn⟩
  have hJ := b.slot_info hjNd
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  unfold inSpan at hx; unfold TxSlotBundle.dataPtr inSpanNat at hjIn; rw [hPD] at hjIn
  by_cases hEq : j = i
  · subst hEq; omega
  · have hd := (b.disj_hdr (fun h => hEq h.symm) hnd hjNd).2
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold spansDisjoint TxSlotBundle.dataPtr at hd; rw [hPD] at hd
    have hNoWJ : (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease).toNat =
        (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat := by
      have hSz := b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
      have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    rw [hNoWJ] at hd
    rcases hd with h1 | h2 <;> omega

/-- Tail of `handleTradeWithMatcher` after `cpiCallMatcher`: header validation, fresh context/args setup,
    `settleMatcherOffersLoop_spec_full`, frame lifting back to `sPre`, and slot-5 `MAGIC_MRET` readback. -/
private theorem handleTradeWithMatcher_tail_spec
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {k8 : UInt8} {preSeq mktArr ctxBuf : UInt64} {afterCpi sPost : SvmState}
    (hk1Nat : 1 ≤ k8.toUInt64.toNat) (hk8Nat : k8.toUInt64.toNat ≤ 8)
    (hMLen : 6 + k8.toUInt64.toNat ≤ metas.length)
    (hCtxGe : STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ mktArr.toNat ∧
      mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hAfterSp : afterCpi.stackSp = ctxBuf - 256)
    (hAfterMem : MemStackOr (fullBundle hB progId).sPre afterCpi ((fullBundle hB progId).inDirtySlots [5]))
    (hAfterMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      afterCpi.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j))
    (hAfterNon5 : ∀ j : Fin metas.length, (fullBundle hB progId).nonDup j = true → j.val ≠ 5 →
      AccMemUnchanged (fullBundle hB progId).sPre afterCpi ((fullBundle hB progId).slotPtr j.val)
        (UInt64.ofNat (88 + ((fullBundle hB progId).acct j).data.size)))
    (hNd0 : (fullBundle hB progId).nonDup ⟨0, by omega⟩ = true)
    (hNd1 : (fullBundle hB progId).nonDup ⟨1, by omega⟩ = true)
    (hNd3 : (fullBundle hB progId).nonDup ⟨3, by omega⟩ = true)
    (hNd5 : (fullBundle hB progId).nonDup ⟨5, by omega⟩ = true)
    (hW5_w : metaIsWritable metas ((fullBundle hB progId).key ⟨5, by omega⟩) = true)
    (hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ ((fullBundle hB progId).acct ⟨5, by omega⟩).data.size)
    (hSz0 : Dex.size.toNat ≤ ((fullBundle hB progId).acct ⟨0, by omega⟩).data.size)
    (hSz1 : PflOff.size.toNat ≤ ((fullBundle hB progId).acct ⟨1, by omega⟩).data.size)
    (hSz3 : PflOff.size.toNat ≤ ((fullBundle hB progId).acct ⟨3, by omega⟩).data.size)
    (hdSv : SpanValid ((fullBundle hB progId).dataPtr 0) Dex.size)
    (hp1Sv : SpanValid ((fullBundle hB progId).dataPtr 1) PflOff.size)
    (hp2Sv : SpanValid ((fullBundle hB progId).dataPtr 3) PflOff.size)
    (hMktInfo : ∀ j : Nat, j < k8.toUInt64.toNat →
      ∃ hjLt : 6 + j < metas.length,
        (fullBundle hB progId).nonDup ⟨6 + j, hjLt⟩ = true ∧
        Market.size.toNat ≤ ((fullBundle hB progId).acct ⟨6 + j, hjLt⟩).data.size ∧
        SpanValid ((fullBundle hB progId).dataPtr (6 + j)) Market.size)
    (hTail : (do
        _root_.Percolator.Core.TradeAndLiqOps.validateMatcherHeader
          (AccountView.dataPtr ((fullBundle hB progId).slotPtr 5)) (preSeq + 1)
        let trailCnt := if UInt64.ofNat metas.length > 6 + k8.toUInt64 then
          UInt64.ofNat metas.length - (6 + k8.toUInt64) else 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 + UInt64.ofNat ix.size)
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 k8.toUInt64
        storeU64 freshCtx 24 ((fullBundle hB progId).slotPtr (6 + k8.toUInt64.toNat))
        storeU64 freshCtx 32 trailCnt
        let argsBuf ← stackAlloc 40
        storeU64 argsBuf 32 freshCtx
        storeU64 ctxBuf 0 (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8)
        storeU64 ctxBuf 8 mktArr
        storeU64 ctxBuf 16 (AccountView.dataPtr ((fullBundle hB progId).slotPtr 5))
        storeU64 ctxBuf 24 k8.toUInt64
        storeU64 ctxBuf 32 argsBuf
        settleMatcherOffersLoop (AccountView.dataPtr ((fullBundle hB progId).slotPtr 0))
          (AccountView.dataPtr ((fullBundle hB progId).slotPtr 1))
          (AccountView.dataPtr ((fullBundle hB progId).slotPtr 3)) ctxBuf 0) afterCpi = .ok () sPost) :
    ∃ (args : Ptr) (settlePre : SvmState),
      DexPres (Dex.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 0))
        (Dex.read sPost ((fullBundle hB progId).dataPtr 0)) ∧
      PflPres (fullBundle hB progId).sPre sPost ((fullBundle hB progId).dataPtr 1) ∧
      PflPres (fullBundle hB progId).sPre sPost ((fullBundle hB progId).dataPtr 3) ∧
      (∀ j : Nat, j < k8.toUInt64.toNat →
        MktPres (Market.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr (6 + j)))
          (Market.read sPost ((fullBundle hB progId).dataPtr (6 + j)))) ∧
      (∀ j : Fin metas.length, (fullBundle hB progId).nonDup j = true → j.val ≠ 5 →
        AccMemUnchanged (fullBundle hB progId).sPre sPost ((fullBundle hB progId).slotPtr j.val) 88) ∧
      MemStackOr (fullBundle hB progId).sPre sPost
        ((fullBundle hB progId).inDirtySlots (5 :: 0 :: 1 :: 3 :: mktIdxList k8.toUInt64)) ∧
      (∀ a', (commitTx c metas signers sPost).accts ((fullBundle hB progId).key ⟨5, by omega⟩) = some a' →
        a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET) ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).status = 0 ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).seq = preSeq + 1 ∧
      MatcherSettlementIm ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
        ((fullBundle hB progId).dataPtr 3) args 0 settlePre sPost := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have h256 : (256 : UInt64).toNat = 256 := rfl
  have hCtxSub : (ctxBuf - 256).toNat + 256 = ctxBuf.toNat := by
    have hGe := hCtxGe.1
    rw [hHiVal] at hGe
    rw [u64_sub_toNat_noWrap (by omega), h256]
    omega
  pbind' hTail _ sValH hValH
  have hsValH : sValH = afterCpi := (pmo_validateMatcherHeader _ _ afterCpi afterCpi () sValH rfl hValH).2
  have hHdrV := Percolator.Verify.TypedTradeAndLiqSpecs.matcherHeader_valid (hsValH ▸ hValH)
  rw [hsValH] at hTail
  pbind' hTail freshCtx sFC hAllocFC
  have hAl40 : (40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have h40 : (40 : UInt64).toNat = 40 := rfl
  obtain ⟨hFrEq, hFC_hi, hsFC⟩ := stackAlloc_ok' hAl40 (by rw [hAfterSp, h40]; have := hCtxGe.1; rw [hHiVal] at this; omega) hAllocFC
  rw [hAfterSp] at hFrEq hFC_hi
  subst hFrEq
  have hFC_sp : sFC.stackSp = ctxBuf - 256 - 40 := by rw [hsFC]
  have hCtx40Hi : ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
  pbind' hTail _ sF0 hF0; have hF0B := stackStoreU64_below hCtx40Hi (by have : (0 : UInt64).toNat = 0 := rfl; omega) hF0
  have hF0F := storeU64_fields hF0
  pbind' hTail _ sF1 hF1; have hF1B := stackStoreU64_below hCtx40Hi (by have : (8 : UInt64).toNat = 8 := rfl; omega) hF1
  have hF1F := storeU64_fields hF1
  pbind' hTail _ sF2 hF2; have hF2B := stackStoreU64_below hCtx40Hi (by have : (16 : UInt64).toNat = 16 := rfl; omega) hF2
  have hF2F := storeU64_fields hF2
  pbind' hTail _ sF3 hF3; have hF3B := stackStoreU64_below hCtx40Hi (by have : (24 : UInt64).toNat = 24 := rfl; omega) hF3
  have hF3F := storeU64_fields hF3
  pbind' hTail _ sF4 hF4; have hF4B := stackStoreU64_below hCtx40Hi (by have : (32 : UInt64).toNat = 32 := rfl; omega) hF4
  have hF4F := storeU64_fields hF4
  pbind' hTail argsBuf sAB hAllocAB
  have hFCSp : sF4.stackSp = ctxBuf - 256 - 40 :=
    hF4F.1.trans (hF3F.1.trans (hF2F.1.trans (hF1F.1.trans (hF0F.1.trans hFC_sp))))
  obtain ⟨hAbEq, hAB_hi, hsAB⟩ := stackAlloc_ok' hAl40 (by rw [hFCSp, h40]; have := hCtxGe.1; rw [hHiVal] at this; omega) hAllocAB
  rw [hFCSp] at hAbEq hAB_hi
  subst hAbEq
  have hAB_sp : sAB.stackSp = ctxBuf - 256 - 40 - 40 := by rw [hsAB]
  pbind' hTail _ sA0 hA0; have hA0B := stackStoreU64_below hCtx40Hi (by have : (32 : UInt64).toNat = 32 := rfl; omega) hA0
  have hA0F := storeU64_fields hA0
  pbind' hTail _ sT0 hT0; have hT0B := stackStoreU64_below hCtx40Hi (by have : (0 : UInt64).toNat = 0 := rfl; omega) hT0
  have hT0F := storeU64_fields hT0
  pbind' hTail _ sT1 hT1; have hT1B := stackStoreU64_below hCtx40Hi (by have : (8 : UInt64).toNat = 8 := rfl; omega) hT1
  have hT1F := storeU64_fields hT1
  pbind' hTail _ sT2 hT2; have hT2B := stackStoreU64_below hCtx40Hi (by have : (16 : UInt64).toNat = 16 := rfl; omega) hT2
  have hT2F := storeU64_fields hT2
  pbind' hTail _ sT3 hT3; have hT3B := stackStoreU64_below hCtx40Hi (by have : (24 : UInt64).toNat = 24 := rfl; omega) hT3
  have hT3F := storeU64_fields hT3
  pbind' hTail _ settlePre hT4; have hT4B := stackStoreU64_below hCtx40Hi (by have : (32 : UInt64).toNat = 32 := rfl; omega) hT4
  have hT4F := storeU64_fields hT4
  have hSettleSp : settlePre.stackSp = ctxBuf - 256 - 40 - 40 :=
    hT4F.1.trans (hT3F.1.trans (hT2F.1.trans (hT1F.1.trans (hT0F.1.trans (hA0F.1.trans hAB_sp)))))
  have hSettleStack : MemBelowBoundOr (ctxBuf.toNat + 40) afterCpi settlePre (fun _ => False) := by
    have hAlloc1 : MemBelowBoundOr (ctxBuf.toNat + 40) afterCpi sFC (fun _ => False) := by
      intro x _; rw [hsFC]
    have hAlloc2 : MemBelowBoundOr (ctxBuf.toNat + 40) sF4 sAB (fun _ => False) := by
      intro x _; rw [hsAB]
    exact hAlloc1.trans_same (hF0B.1.trans_same (hF1B.1.trans_same (hF2B.1.trans_same (hF3B.1.trans_same
      (hF4B.1.trans_same (hAlloc2.trans_same (hA0B.1.trans_same (hT0B.1.trans_same (hT1B.1.trans_same
        (hT2B.1.trans_same (hT3B.1.trans_same hT4B.1)))))))))))
  have hSettleMemPre : MemStackOr (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).inDirtySlots [5]) :=
    (hAfterMem.trans ((hSettleStack.weaken hCtx40Hi (fun _ hF => False.elim hF)).to_memStackOr (Nat.le_refl _))).weaken
      (fun _ hx => hx.elim id False.elim)
  have _ : (56 : UInt64).toNat = 56 := rfl
  have hCNoW : ctxBuf.toNat + (56 : UInt64).toNat < 2 ^ 64 := by omega
  have hCtxRd : ∀ {off : UInt64} {st st' : SvmState} {v : UInt64},
      off.toNat + 8 ≤ 56 →
      storeU64 ctxBuf off v st = .ok () st' →
      st'.readU64 (ctxBuf + off) = v := fun {_ _ _ _} _ hSt => by
    rw [(storeU64_ok_iff _ _ _ _ _ _).mp hSt]
    exact SvmState.readU64_writeU64_same _ _ _
  have hCtxOut : ∀ {off1 off2 : UInt64} {st st' : SvmState} {v : UInt64},
      off1.toNat + 8 ≤ 56 → off2.toNat + 8 ≤ 56 → (off1.toNat + 8 ≤ off2.toNat ∨ off2.toNat + 8 ≤ off1.toNat) →
      storeU64 ctxBuf off2 v st = .ok () st' →
      st'.readU64 (ctxBuf + off1) = st.readU64 (ctxBuf + off1) := fun {off1 off2 _ _ _} _ _ _ hSt => by
    have ha1 := u64_add_toNat_noWrap (a := ctxBuf) (b := off1) (by omega)
    have ha2 := u64_add_toNat_noWrap (a := ctxBuf) (b := off2) (by omega)
    have _ : (8 : UInt64).toNat = 8 := rfl
    apply readU64_eq_of_mem_agree (by rw [ha1]; omega)
    intro x hx
    exact (storeU64_ok_iff _ _ _ _ _ _).mp hSt ▸
      mem_writeU64_outside_span _ (ctxBuf + off2) x _ (by rw [ha2]; omega)
        (fun hin => by unfold inSpan at hin; unfold inSpanNat at hx; rw [ha1] at hx; rw [ha2] at hin; omega)
  have hSettleC1 : settlePre.readU64 (ctxBuf + 8) = mktArr := by
    rw [hCtxOut (by decide) (by decide) (Or.inl (by decide)) hT4,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hT3,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hT2,
        hCtxRd (by decide) hT1]
  have hSettleC3 : settlePre.readU64 (ctxBuf + 24) = k8.toUInt64 := by
    rw [hCtxOut (by decide) (by decide) (Or.inl (by decide)) hT4,
        hCtxRd (by decide) hT3]
  have hSettleC4 : settlePre.readU64 (ctxBuf + 32) = ctxBuf - 256 - 40 - 40 := hCtxRd (by decide) hT4
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j) := fun j hj => by
    have hjU : (UInt64.ofNat (j * 8)).toNat = j * 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hmb : (mktArr + UInt64.ofNat (j * 8)).toNat = mktArr.toNat + j * 8 := by
      rw [u64_add_toNat_noWrap (a := mktArr) (b := UInt64.ofNat (j * 8)) (by rw [hjU]; omega), hjU]
    have hAg : settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = afterCpi.readU64 (mktArr + UInt64.ofNat (j * 8)) := by
      apply readU64_eq_of_mem_agree (by rw [hmb]; omega)
      intro x hx
      have hxCtx : ¬ (x.toNat < ctxBuf.toNat + 40) := by unfold inSpanNat at hx; rw [hmb] at hx; omega
      exact hSettleStack x (by rintro (hl | hf); exact hxCtx hl; exact hf)
    rw [hAg]
    exact hAfterMktArr j hj
  have hSettleAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → settlePre.mem x = afterCpi.mem x := fun x hx =>
    hSettleStack x (by rintro (hl | hf); omega; exact hf)
  have hNon5Agree : ∀ j : Fin metas.length, (fullBundle hB progId).nonDup j = true → j.val ≠ 5 →
      AccMemUnchanged (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).slotPtr j.val)
        (UInt64.ofNat (88 + ((fullBundle hB progId).acct j).data.size)) := fun j hndJ hne5 x hx => by
    have hjGe := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt j.isLt)
    have hjNW := fullBundle_slotPtr_noWrap hB progId j.isLt hndJ
    have hjLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpan at hx; omega
    rw [hSettleAbv x hjLo, hAfterNon5 j hndJ hne5 x hx]
  have hTailLoop : settleMatcherOffersLoop ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
      ((fullBundle hB progId).dataPtr 3) ctxBuf 0 settlePre = .ok () sPost :=
    hTail
  have hZeroToNat : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨hDOut, hP1Out, hP3Out, hMktsOut, hLoopMem, hMcEnd, hImTrace⟩ :=
    settleMatcherOffersLoop_spec_full hB progId (i := 0) (k := k8.toUInt64) (s := settlePre) (sAfterCpi := afterCpi)
      (by omega) hk8Nat hMLen
      (by omega) (by omega) hCtxGe.2.2
      (by rw [hSettleSp, hZeroToNat]; have := hCtxGe.1; rw [hHiVal] at this; omega) (by rw [hSettleSp]; exact Nat.le_refl _)
      hMcSz (fun x hx => hSettleAbv x (by
        have h5Ge := fullBundle_slotPtr_ge_accLo hB progId (by omega : 5 ≤ metas.length)
        have h5NW := fullBundle_slotPtr_noWrap hB progId (j := 5) (by omega) hNd5
        have h5DP := dataPtr_toNat_of_lt (a := (fullBundle hB progId).slotPtr 5) (by omega)
        unfold inSpanNat at hx; unfold TxSlotBundle.dataPtr at hx; rw [h5DP] at hx; omega))
      hSettleC1 hSettleC3 hSettleC4
      hNd0 hNd1 hNd3 hNd5 hSz0 hSz1 hSz3 hdSv hp1Sv hp2Sv
      (fun j _ hj2 => by
        obtain ⟨hjLt, hNdJ, hSzJ, hmSv⟩ := hMktInfo j hj2
        exact ⟨hjLt, hSettleMktArr j hj2, hNdJ, hSzJ, hmSv⟩)
      hTailLoop
  have hNon5Hdr : ∀ (j : Fin metas.length), (fullBundle hB progId).nonDup j = true → j.val ≠ 5 →
      AccMemUnchanged (fullBundle hB progId).sPre sPost ((fullBundle hB progId).slotPtr j.val) 88 := fun j hndJ hne5 x hx => by
    have hjGe := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt j.isLt)
    have hPostHdr : AccMemUnchanged settlePre sPost ((fullBundle hB progId).slotPtr j.val) 88 :=
      hdr_unchanged_of_memStackOr_dirtyDataSlots (fullBundle hB progId)
        (hLoopMem.to_memStackOr (by have := hCtxGe.1; omega)) hndJ
    exact (hNon5Agree j hndJ hne5 x (by
      have _ : (88 : UInt64).toNat = 88 := rfl
      have hjNW : ((fullBundle hB progId).slotPtr j.val).toNat + 88 +
          ((fullBundle hB progId).acct j).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
        fullBundle_slotPtr_noWrap hB progId j.isLt hndJ
      have hlen : (UInt64.ofNat (88 + ((fullBundle hB progId).acct j).data.size)).toNat =
          88 + ((fullBundle hB progId).acct j).data.size := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      unfold inSpan at hx ⊢; rw [hlen]; omega)).trans (hPostHdr x hx)
  have hNon5DataAgree : ∀ (j : Fin metas.length) (sz : UInt64),
      (fullBundle hB progId).nonDup j = true → j.val ≠ 5 → sz.toNat ≤ ((fullBundle hB progId).acct j).data.size →
      AccMemUnchanged (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).dataPtr j.val) sz := by
    rintro ⟨jVal, hjLt⟩ sz hndJ hne5 hsz x hx
    have hjGe := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hjLt)
    have hjNW := fullBundle_slotPtr_noWrap hB progId hjLt hndJ
    have hDP := dataPtr_toNat_of_lt (a := (fullBundle hB progId).slotPtr jVal) (by omega)
    have h88 : (88 : UInt64).toNat = 88 := rfl
    exact hNon5Agree ⟨jVal, hjLt⟩ hndJ hne5 x (by
      have hlen : (UInt64.ofNat (88 + ((fullBundle hB progId).acct ⟨jVal, hjLt⟩).data.size)).toNat =
          88 + ((fullBundle hB progId).acct ⟨jVal, hjLt⟩).data.size := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      dsimp only at hx ⊢
      unfold inSpan at hx ⊢; unfold TxSlotBundle.dataPtr at hx; rw [hDP] at hx; rw [hlen]; omega)
  have hDPreEq : Dex.read settlePre ((fullBundle hB progId).dataPtr 0) =
      Dex.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 0) :=
    Dex.read_eq_of_mem_agree hdSv
      (fun x hx => hNon5DataAgree ⟨0, by omega⟩ Dex.size hNd0 (by dsimp only; omega) hSz0 x hx)
  have hP1PreEq : PflPres (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).dataPtr 1) := by
    have hA : AccMemUnchanged (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).dataPtr 1) PflOff.size :=
      hNon5DataAgree ⟨1, by omega⟩ PflOff.size hNd1 (by dsimp only; omega) hSz1
    have hH : PortfolioHeader.read settlePre ((fullBundle hB progId).dataPtr 1) =
        PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 1) :=
      PortfolioHeader.read_eq_of_mem_agree ⟨hp1Sv.1, by
        have := hp1Sv.2; have : PortfolioHeader.size.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
        (fun x hx => hA x (by
        unfold inSpan at hx ⊢; have : PortfolioHeader.size.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega))
    have hL : ∀ jj : UInt64, jj.toNat < 8 →
        Leg.read settlePre (legPtrAt ((fullBundle hB progId).dataPtr 1) jj) =
          Leg.read (fullBundle hB progId).sPre (legPtrAt ((fullBundle hB progId).dataPtr 1) jj) := fun jj hjj => by
      have hLs : Leg.size.toNat = 104 := rfl
      have hP144 : PortfolioHeader.size.toNat = 144 := rfl
      have h976 : PflOff.size.toNat = 976 := rfl
      have hOff : (jj * Leg.size).toNat = jj.toNat * 104 := by
        rw [UInt64.toNat_mul, hLs, Nat.mod_eq_of_lt (by omega)]
      have h1NW := hp1Sv.2
      have hDP144 : ((fullBundle hB progId).dataPtr 1 + PortfolioHeader.size).toNat =
          ((fullBundle hB progId).dataPtr 1).toNat + 144 :=
        u64_add_toNat_noWrap (by rw [hP144]; omega)
      have hPtr : (legPtrAt ((fullBundle hB progId).dataPtr 1) jj).toNat =
          ((fullBundle hB progId).dataPtr 1).toNat + 144 + jj.toNat * 104 := by
        unfold legPtrAt slotAddr
        rw [u64_add_toNat_noWrap (by rw [hDP144, hOff]; omega), hDP144, hOff]
      exact Leg.read_eq_of_mem_agree ⟨by have := hp1Sv.1; omega, by omega⟩
        (fun x hx => hA x (by unfold inSpan at hx ⊢; rw [hPtr, hLs] at hx; omega))
    exact ⟨by rw [hH], by rw [hH], fun hex => by unfold PflExact at hex ⊢; rw [hH, activeLockedSum_eq_of_unchanged hL]; exact hex⟩
  have hP3PreEq : PflPres (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).dataPtr 3) := by
    have hA : AccMemUnchanged (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).dataPtr 3) PflOff.size :=
      hNon5DataAgree ⟨3, by omega⟩ PflOff.size hNd3 (by dsimp only; omega) hSz3
    have hH : PortfolioHeader.read settlePre ((fullBundle hB progId).dataPtr 3) =
        PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 3) :=
      PortfolioHeader.read_eq_of_mem_agree ⟨hp2Sv.1, by
        have := hp2Sv.2; have : PortfolioHeader.size.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
        (fun x hx => hA x (by
        unfold inSpan at hx ⊢; have : PortfolioHeader.size.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega))
    have hL : ∀ jj : UInt64, jj.toNat < 8 →
        Leg.read settlePre (legPtrAt ((fullBundle hB progId).dataPtr 3) jj) =
          Leg.read (fullBundle hB progId).sPre (legPtrAt ((fullBundle hB progId).dataPtr 3) jj) := fun jj hjj => by
      have hLs : Leg.size.toNat = 104 := rfl
      have hP144 : PortfolioHeader.size.toNat = 144 := rfl
      have h976 : PflOff.size.toNat = 976 := rfl
      have hOff : (jj * Leg.size).toNat = jj.toNat * 104 := by
        rw [UInt64.toNat_mul, hLs, Nat.mod_eq_of_lt (by omega)]
      have h3NW := hp2Sv.2
      have hDP3_144 : ((fullBundle hB progId).dataPtr 3 + PortfolioHeader.size).toNat =
          ((fullBundle hB progId).dataPtr 3).toNat + 144 :=
        u64_add_toNat_noWrap (by rw [hP144]; omega)
      have hPtr : (legPtrAt ((fullBundle hB progId).dataPtr 3) jj).toNat =
          ((fullBundle hB progId).dataPtr 3).toNat + 144 + jj.toNat * 104 := by
        unfold legPtrAt slotAddr
        rw [u64_add_toNat_noWrap (by rw [hDP3_144, hOff]; omega), hDP3_144, hOff]
      exact Leg.read_eq_of_mem_agree ⟨by have := hp2Sv.1; omega, by omega⟩
        (fun x hx => hA x (by unfold inSpan at hx ⊢; rw [hPtr, hLs] at hx; omega))
    exact ⟨by rw [hH], by rw [hH], fun hex => by unfold PflExact at hex ⊢; rw [hH, activeLockedSum_eq_of_unchanged hL]; exact hex⟩
  have hLoopStack : MemStackOr settlePre sPost
      ((fullBundle hB progId).inDirtySlots (0 :: 1 :: 3 :: mktIdxList k8.toUInt64)) := by
    have h1 := hLoopMem.to_memStackOr (by have := hCtxGe.1; omega)
    intro x hx
    exact h1 x (by
      rintro (hSt | hD)
      · exact hx (Or.inl hSt)
      · exact hx (Or.inr ((fullBundle hB progId).inDirtyDataSlots_sub_inDirtySlots hD)))
  have hTotDirtyMem : MemStackOr (fullBundle hB progId).sPre sPost
      ((fullBundle hB progId).inDirtySlots (5 :: 0 :: 1 :: 3 :: mktIdxList k8.toUInt64)) :=
    (hSettleMemPre.trans hLoopStack).weaken (fun _ hx => by
      rcases hx with ⟨i, hm, hn, hi⟩ | ⟨i, hm, hn, hi⟩
      · refine ⟨i, ?_, hn, hi⟩
        simp only [List.mem_cons] at hm ⊢
        exact Or.inl (by simpa using hm)
      · exact ⟨i, by simp only [List.mem_cons] at hm ⊢; exact Or.inr hm, hn, hi⟩)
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
          have h5Ge := fullBundle_slotPtr_ge_accLo hB progId (by omega : 5 ≤ metas.length)
          have h5NW := fullBundle_slotPtr_noWrap hB progId (j := 5) (by omega) hNd5
          have h5DP := dataPtr_toNat_of_lt (a := (fullBundle hB progId).slotPtr 5) (by omega)
          have hoffU : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hAdd : ((fullBundle hB progId).dataPtr 5 + UInt64.ofNat off).toNat =
              ((fullBundle hB progId).dataPtr 5).toNat + off := by
            unfold TxSlotBundle.dataPtr at h5DP ⊢
            rw [u64_add_toNat_noWrap (by rw [h5DP, hoffU]; omega), hoffU]
          unfold inSpanNat; rw [hAdd]; omega)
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
  refine ⟨ctxBuf, settlePre, ?_, hP1PreEq.trans hP1Out, hP3PreEq.trans hP3Out, ?_, hNon5Hdr,
      hTotDirtyMem, hSlot5Magic, hHdrV.1, hHdrV.2.1, hHdrV.2.2.1, hImTrace⟩
  · rw [← hDPreEq]; exact hDOut
  · intro j hj
    obtain ⟨hjLt, hNdJ, _, hmSv⟩ := hMktInfo j hj
    have hSzJ : Market.size.toNat ≤ ((fullBundle hB progId).acct ⟨6 + j, hjLt⟩).data.size := (hMktInfo j hj).2.2.1
    have hMPreEq : Market.read settlePre ((fullBundle hB progId).dataPtr (6 + j)) =
        Market.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr (6 + j)) :=
      Market.read_eq_of_mem_agree hmSv
        (fun x hx => hNon5DataAgree ⟨6 + j, hjLt⟩ Market.size hNdJ (by dsimp only; omega) hSzJ x hx)
    rw [← hMPreEq]; exact hMktsOut j (Nat.zero_le _) hj

private def matcherTradeBody
    (k8 : UInt8) (nAccs : UInt64) (ixPtr progIdPtr : Ptr)
    (dex takerPfl lpPfl matcherProg matcherCtx mkt0 : AccountView) : SolanaM Unit := do
  let preSeq ← MatcherRetHeader.get_seq (AccountView.dataPtr matcherCtx)
  let curSlot ← Percolator.Core.Kernels.getClockSlot
  let mktArr ← stackAlloc 64
  let reqBuf ← stackAlloc 416
  let ctxBuf ← stackAlloc 56
  storeU8 reqBuf 0 2
  storeU8 reqBuf 1 k8
  let lpCap ← PortfolioHeader.get_capital (AccountView.dataPtr lpPfl)
  storeU64 reqBuf 8 lpCap
  storeU64 reqBuf 16 curSlot
  storeU64 reqBuf 24 (preSeq + 1)
  storeU64 ctxBuf 0 (AccountView.keyPtr dex)
  storeU64 ctxBuf 8 progIdPtr
  storeU64 ctxBuf 16 ixPtr
  storeU64 ctxBuf 24 mktArr
  storeU64 ctxBuf 32 reqBuf
  storeU64 ctxBuf 40 k8.toUInt64
  storeU64 ctxBuf 48 curSlot
  let afterMkts ← prepMatcherOffersLoop mkt0 ctxBuf 0
  if nAccs ≥ 7 + k8.toUInt64 then
    SolanaM.require (← isNonDupAcc afterMkts) PErr.aliasedAccounts
    cpiCallMatcher matcherProg matcherCtx
      afterMkts lpPfl reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 3)
  else
    cpiCallMatcher matcherProg matcherCtx
      0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1)
  Percolator.Core.TradeAndLiqOps.validateMatcherHeader (AccountView.dataPtr matcherCtx) (preSeq + 1)
  let trailCnt := if nAccs > 6 + k8.toUInt64 then nAccs - (6 + k8.toUInt64) else 0
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 progIdPtr
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 k8.toUInt64
  storeU64 freshCtx 24 afterMkts
  storeU64 freshCtx 32 trailCnt
  let argsBuf ← stackAlloc 40
  storeU64 argsBuf 32 freshCtx
  storeU64 ctxBuf 0 ixPtr
  storeU64 ctxBuf 8 mktArr
  storeU64 ctxBuf 16 (AccountView.dataPtr matcherCtx)
  storeU64 ctxBuf 24 k8.toUInt64
  storeU64 ctxBuf 32 argsBuf
  settleMatcherOffersLoop (AccountView.dataPtr dex)
    (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl) ctxBuf 0

private theorem handleTradeWithMatcher_peel
    (input : Ptr) (s sPost : SvmState)
    (hRun : handleTradeWithMatcher input s = .ok () sPost) :
    ∃ (n : UInt64) (firstAcc : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s00 : SvmState)
      (k8 : UInt8) (dex takerPfl takerOwner lpPfl matcherProg matcherCtx : AccountView)
      (ix2 : LeanSVM.ByteSlice) (pid2 : Ptr) (sUnp : SvmState) (mkt0 : AccountView) (sNxt : SvmState),
      Input.parseIxOnly input s = .ok (n, firstAcc, ix, progId) s00 ∧
      n ≥ 7 ∧ ix.len ≥ 20 ∧
      loadU8 ix.ptr 1 s00 = .ok k8 s00 ∧
      (decide (k8.toUInt64 ≥ 1) && decide (k8.toUInt64 ≤ MAX_LEGS)) = true ∧
      n ≥ 6 + k8.toUInt64 ∧ ix.len ≥ 2 + k8.toUInt64 * 18 ∧
      TradeWithMatcherPrefixAccs.unpack input s00 =
        .ok (dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, ix2, pid2) sUnp ∧
      AccountView.nextCursor matcherCtx sUnp = .ok mkt0 sNxt ∧
      requireSigner takerOwner Err.missingRequiredSignature sNxt = .ok () sNxt ∧
      requireWritable dex Err.invalidAccountData sNxt = .ok () sNxt ∧
      requireWritable takerPfl Err.invalidAccountData sNxt = .ok () sNxt ∧
      requireWritable lpPfl Err.invalidAccountData sNxt = .ok () sNxt ∧
      requireWritable matcherCtx Err.invalidAccountData sNxt = .ok () sNxt ∧
      requireKeyNe (AccountView.keyPtr takerPfl) (AccountView.keyPtr lpPfl) PErr.aliasedAccounts sNxt = .ok () sNxt ∧
      checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic sNxt = .ok () sNxt ∧
      checkOwnedMagic takerPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic sNxt = .ok () sNxt ∧
      checkOwnedMagic lpPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic sNxt = .ok () sNxt ∧
      PortfolioHeader.require_dex (AccountView.dataPtr takerPfl) (AccountView.keyPtr dex) PErr.dexMismatch sNxt = .ok () sNxt ∧
      PortfolioHeader.require_dex (AccountView.dataPtr lpPfl) (AccountView.keyPtr dex) PErr.dexMismatch sNxt = .ok () sNxt ∧
      PortfolioHeader.require_owner (AccountView.dataPtr takerPfl) (AccountView.keyPtr takerOwner) PErr.ownerMismatch sNxt = .ok () sNxt ∧
      pubkeyIsZero (PortfolioHeader.ptr_matcherCtx (AccountView.dataPtr lpPfl)) sNxt = .ok false sNxt ∧
      PortfolioHeader.require_matcherCtx (AccountView.dataPtr lpPfl) (AccountView.keyPtr matcherCtx) PErr.invalidMatcher sNxt = .ok () sNxt ∧
      requireKeyNe (AccountView.keyPtr matcherProg) progId PErr.invalidMatcher sNxt = .ok () sNxt ∧
      requireKeyEq (AccountView.ownerPtr matcherCtx) (AccountView.keyPtr matcherProg) PErr.invalidMatcher sNxt = .ok () sNxt ∧
      (∃ dl5 : UInt64, rawLoadU64 (matcherCtx + ABI.accDataLenOffset) sNxt = .ok dl5 sNxt ∧
        16 + k8.toUInt64 * 16 ≤ dl5) ∧
      matcherTradeBody k8 n ix.ptr progId dex takerPfl lpPfl matcherProg matcherCtx mkt0 sNxt = .ok () sPost := by
  unfold handleTradeWithMatcher at hRun
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨⟨n, firstAcc, ix, progId⟩, s00, hPI, hRun⟩
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s01, hReq0, hRun⟩
  obtain ⟨hMin, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hReq0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hMin
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨k8, s02, hk8, hRun⟩
  obtain ⟨_, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp hk8
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s03, hReqK, hRun⟩
  obtain ⟨hK, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hReqK
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s04, hReqN, hRun⟩
  obtain ⟨hN, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hReqN
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s05, hReqIx, hRun⟩
  obtain ⟨hIx, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hReqIx
  rw [bind_ok_iff] at hRun
  rcases hRun with ⟨⟨dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, ix2, pid2⟩, sUnp, hUnp, hRun⟩
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨mkt0, sNxt, hNxt, hRun⟩
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s06, hSg, hRun⟩
  obtain ⟨_, hs06⟩ := (requireSigner_ok_iff _ _ _ _).mp hSg; subst hs06
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s07, hW0, hRun⟩
  obtain ⟨_, hs07⟩ := (requireWritable_ok_iff _ _ _ _).mp hW0; subst hs07
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s08, hW1, hRun⟩
  obtain ⟨_, hs08⟩ := (requireWritable_ok_iff _ _ _ _).mp hW1; subst hs08
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s09, hW3, hRun⟩
  obtain ⟨_, hs09⟩ := (requireWritable_ok_iff _ _ _ _).mp hW3; subst hs09
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s10, hW5, hRun⟩
  obtain ⟨_, hs10⟩ := (requireWritable_ok_iff _ _ _ _).mp hW5; subst hs10
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s11, hNe13, hRun⟩
  obtain ⟨_, hs11⟩ := (requireKeyNe_ok_iff _ _ _ _ _).mp hNe13; subst hs11
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s12, hOMD, hRun⟩
  have hs12 := (pmo_checkOwnedMagic _ _ _ _ _ _ _ () s12 rfl hOMD).2; subst hs12
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s13, hOM1, hRun⟩
  have hs13 := (pmo_checkOwnedMagic _ _ _ _ _ _ _ () s13 rfl hOM1).2; subst hs13
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s14, hOM3, hRun⟩
  have hs14 := (pmo_checkOwnedMagic _ _ _ _ _ _ _ () s14 rfl hOM3).2; subst hs14
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s15, hReqD1, hRun⟩
  obtain ⟨_, hs15⟩ := (PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp hReqD1; subst hs15
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s16, hReqD3, hRun⟩
  obtain ⟨_, hs16⟩ := (PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp hReqD3; subst hs16
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s17, hReqOwn, hRun⟩
  obtain ⟨_, hs17⟩ := (PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp hReqOwn; subst hs17
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨zMc, s18, hZMc, hRun⟩
  have hs18 := (pmo_pubkeyIsZero _ _ _ zMc s18 rfl hZMc).2; subst hs18
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s19, hReqNz, hRun⟩
  obtain ⟨hNz, hs19⟩ := (require_ok_iff _ _ _ _ _).mp hReqNz; subst hs19
  have hzFalse : zMc = false := by cases zMc <;> first | rfl | (simp at hNz)
  subst hzFalse
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s20, hReqMc, hRun⟩
  obtain ⟨_, hs20⟩ := (PortfolioHeader.require_matcherCtx_ok_iff _ _ _ _ _).mp hReqMc; subst hs20
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨ex4, s21, hEx4, hRun⟩
  unfold AccountView.isExecutable at hEx4
  rw [bind_ok_iff] at hEx4; rcases hEx4 with ⟨_, s21a, h1, h2⟩
  obtain ⟨_, hs21a⟩ := (rawLoadU8_ok_iff _ _ _ _).mp h1; subst hs21a
  obtain ⟨_, hs21b⟩ := (pure_ok_iff _ _ _ _).mp h2; subst hs21b
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s22, hReqEx, hRun⟩
  obtain ⟨_, hs22⟩ := (require_ok_iff _ _ _ _ _).mp hReqEx; subst hs22
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s23, hNe4P, hRun⟩
  obtain ⟨_, hs23⟩ := (requireKeyNe_ok_iff _ _ _ _ _).mp hNe4P; subst hs23
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s24, hEq54, hRun⟩
  obtain ⟨_, hs24⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hEq54; subst hs24
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨dl5, s25, hDl5, hRun⟩
  obtain ⟨_, hs25⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hDl5; subst hs25
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s26, hReqDl5, hRun⟩
  obtain ⟨hDl5Chk, hs26⟩ := (require_ok_iff _ _ _ _ _).mp hReqDl5; subst hs26
  refine ⟨n, firstAcc, ix, progId, _, k8, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx,
    ix2, pid2, sUnp, mkt0, _, hPI, hMin.1, hMin.2, hk8, hK,
    of_decide_eq_true hN, of_decide_eq_true hIx, hUnp, hNxt, hSg, hW0, hW1, hW3, hW5,
    hNe13, hOMD, hOM1, hOM3, hReqD1, hReqD3, hReqOwn, hZMc, hReqMc, hNe4P, hEq54,
    ⟨dl5, hDl5, of_decide_eq_true hDl5Chk⟩, hRun⟩

private theorem handleTradeWithMatcher_prefix_spec
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (k8 : UInt8) (_hM7 : 7 ≤ metas.length),
      1 ≤ k8.toUInt64 ∧ k8.toUInt64 ≤ MAX_LEGS ∧ 6 + k8.toUInt64.toNat ≤ metas.length ∧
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
        IsDexAcct progId dAcct ∧ SpanValid ((fullBundle hB progId).dataPtr 0) Dex.size ∧
        Dex.size.toNat ≤ ((fullBundle hB progId).acct ⟨0, by omega⟩).data.size) ∧
      (∃ p1Acct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨1, by omega⟩) = some p1Acct ∧
        IsPflAcct progId p1Acct ∧ (pflOf p1Acct).dex = (fullBundle hB progId).key ⟨0, by omega⟩ ∧
        SpanValid ((fullBundle hB progId).dataPtr 1) PflOff.size ∧
        PflOff.size.toNat ≤ ((fullBundle hB progId).acct ⟨1, by omega⟩).data.size) ∧
      (∃ p2Acct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨3, by omega⟩) = some p2Acct ∧
        IsPflAcct progId p2Acct ∧ (pflOf p2Acct).dex = (fullBundle hB progId).key ⟨0, by omega⟩ ∧
        SpanValid ((fullBundle hB progId).dataPtr 3) PflOff.size ∧
        PflOff.size.toNat ≤ ((fullBundle hB progId).acct ⟨3, by omega⟩).data.size) ∧
      (16 + k8.toUInt64.toNat * 16 ≤ ((fullBundle hB progId).acct ⟨5, by omega⟩).data.size ∧
        ∃ mcAcct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨5, by omega⟩) = some mcAcct ∧
          mcAcct.owner = (fullBundle hB progId).key ⟨4, by omega⟩ ∧ mcAcct.owner ≠ progId) ∧
      matcherTradeBody k8 (UInt64.ofNat metas.length)
        (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8)
        (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 + UInt64.ofNat ix.size)
        ((fullBundle hB progId).slotPtr 0) ((fullBundle hB progId).slotPtr 1)
        ((fullBundle hB progId).slotPtr 3) ((fullBundle hB progId).slotPtr 4)
        ((fullBundle hB progId).slotPtr 5) ((fullBundle hB progId).slotPtr 6)
        ((fullBundle hB progId).sPreCpi hCpi) = .ok () sPost := by
  obtain ⟨n, firstAcc, ixS, pid, s00, k8, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx,
      ixS2, pid2, sUnp, mkt0, sNxt, hParseIx, _hN7, _hIx20, _hk8, hKChk, hNChk, _hIxChk, hUnp, hNxt5,
      _hSg2, hW0, hW1, hW3, hW5, _hNe13, hOMD, hOM1, hOM3, hReqD1, hReqD3, _hReqOwn, _hZMc, _hReqMc,
      hNe4P, hEq54, ⟨dl5, hDl5, hDl5Chk⟩, hBody⟩ :=
    handleTradeWithMatcher_peel ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) sPost hRun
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
    have hnB : metas.length < 2 ^ 64 := by have := hB.1; omega
    have hNLe := UInt64.le_iff_toNat_le.mp hNChk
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
  subst hsUnp
  have hNxt5' : mkt0 = (fullBundle hB progId).slotPtr 6 ∧ sNxt = (fullBundle hB progId).sPreCpi hCpi := by
    have hPre5 := (fullBundle hB progId).nextCursor_at (i := 5) (by omega)
    have hCpi5 := pmo_nextCursor matcherCtx ((fullBundle hB progId).sPreCpi hCpi) (fullBundle hB progId).sPre mkt0 sNxt rfl hNxt5
    rw [hctx', hPre5] at hCpi5
    cases hCpi5.1
    exact ⟨rfl, hCpi5.2⟩
  obtain ⟨hmkt0', hsNxt⟩ := hNxt5'; subst hsNxt
  rw [hdex'] at hW0 hOMD hReqD1 hReqD3
  rw [htaker'] at hW1 hOM1 hReqD1
  rw [hlp'] at hW3 hOM3 hReqD3
  rw [hprog'] at hNe4P hEq54
  rw [hctx'] at hW5 hEq54 hDl5
  have hWD_w : metaIsWritable metas ((fullBundle hB progId).key ⟨0, by omega⟩) = true :=
    ((fullBundle hB progId).lift_checkWritable hNd0
      (pmo_checkWritable _ _ ((fullBundle hB progId).sPreCpi hCpi) (fullBundle hB progId).sPre () _ rfl hW0).1).1
  have hW1_w : metaIsWritable metas ((fullBundle hB progId).key ⟨1, by omega⟩) = true :=
    ((fullBundle hB progId).lift_checkWritable hNd1
      (pmo_checkWritable _ _ ((fullBundle hB progId).sPreCpi hCpi) (fullBundle hB progId).sPre () _ rfl hW1).1).1
  have hW3_w : metaIsWritable metas ((fullBundle hB progId).key ⟨3, by omega⟩) = true :=
    ((fullBundle hB progId).lift_checkWritable hNd3
      (pmo_checkWritable _ _ ((fullBundle hB progId).sPreCpi hCpi) (fullBundle hB progId).sPre () _ rfl hW3).1).1
  have hW5_w : metaIsWritable metas ((fullBundle hB progId).key ⟨5, by omega⟩) = true :=
    ((fullBundle hB progId).lift_checkWritable hNd5
      (pmo_checkWritable _ _ ((fullBundle hB progId).sPreCpi hCpi) (fullBundle hB progId).sPre () _ rfl hW5).1).1
  obtain ⟨_, dAcct, hdSome, hdOwn, hdSz, hdMag, hdSv⟩ :=
    (fullBundle hB progId).lift_checkOwnedMagic hNd0 (by decide)
      (pmo_checkOwnedMagic _ _ _ _ _ ((fullBundle hB progId).sPreCpi hCpi) (fullBundle hB progId).sPre () _ rfl hOMD).1
  obtain ⟨_, p1Acct, hp1Some, hp1Own, hp1Sz, hp1Mag, hp1Sv⟩ :=
    (fullBundle hB progId).lift_checkOwnedMagic hNd1 (by decide)
      (pmo_checkOwnedMagic _ _ _ _ _ ((fullBundle hB progId).sPreCpi hCpi) (fullBundle hB progId).sPre () _ rfl hOM1).1
  obtain ⟨_, p2Acct, hp2Some, hp2Own, hp2Sz, hp2Mag, hp2Sv⟩ :=
    (fullBundle hB progId).lift_checkOwnedMagic hNd3 (by decide)
      (pmo_checkOwnedMagic _ _ _ _ _ ((fullBundle hB progId).sPreCpi hCpi) (fullBundle hB progId).sPre () _ rfl hOM3).1
  have hSz0 : Dex.size.toNat ≤ ((fullBundle hB progId).acct ⟨0, by omega⟩).data.size := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hdSome, hdSz]; exact Nat.le_refl _
  have hSz1 : PflOff.size.toNat ≤ ((fullBundle hB progId).acct ⟨1, by omega⟩).data.size := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hp1Some, hp1Sz]; exact Nat.le_refl _
  have hSz3 : PflOff.size.toNat ≤ ((fullBundle hB progId).acct ⟨3, by omega⟩).data.size := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hp2Some, hp2Sz]; exact Nat.le_refl _
  have hP1DexRaw : readPubkey (fullBundle hB progId).sPre
      ((fullBundle hB progId).dataPtr 1 + PortfolioHeader.dexOff) =
      readPubkey (fullBundle hB progId).sPre (AccountView.keyPtr ((fullBundle hB progId).slotPtr 0)) := by
    have h := (PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp hReqD1 |>.1
    unfold PortfolioHeader.read at h
    dsimp only at h
    rwa [(fullBundle hB progId).sPreCpi_readPubkey hCpi, (fullBundle hB progId).sPreCpi_readPubkey hCpi] at h
  have hP2DexRaw : readPubkey (fullBundle hB progId).sPre
      ((fullBundle hB progId).dataPtr 3 + PortfolioHeader.dexOff) =
      readPubkey (fullBundle hB progId).sPre (AccountView.keyPtr ((fullBundle hB progId).slotPtr 0)) := by
    have h := (PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp hReqD3 |>.1
    unfold PortfolioHeader.read at h
    dsimp only at h
    rwa [(fullBundle hB progId).sPreCpi_readPubkey hCpi, (fullBundle hB progId).sPreCpi_readPubkey hCpi] at h
  have hP1Dex := pfl_dex_of_req (fullBundle hB progId) hNd1 hNd0 hp1Some (by rw [hp1Sz]; exact Nat.le_refl _) hP1DexRaw
  have hP2Dex := pfl_dex_of_req (fullBundle hB progId) hNd3 hNd0 hp2Some (by rw [hp2Sz]; exact Nat.le_refl _) hP2DexRaw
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
    have hDlCpi : ((fullBundle hB progId).sPreCpi hCpi).readU64 ((fullBundle hB progId).slotPtr 5 + ABI.accDataLenOffset) =
        (fullBundle hB progId).sPre.readU64 ((fullBundle hB progId).slotPtr 5 + ABI.accDataLenOffset) :=
      (fullBundle hB progId).sPreCpi_readU64 hCpi _
    have hSz5B : ((fullBundle hB progId).acct ⟨5, by omega⟩).data.size < 2 ^ 64 := by
      have := hI5.2.1; omega
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hLe := UInt64.le_iff_toNat_le.mp hDl5Chk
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
        unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hC5]; rfl
      omega
    | some mcAcct =>
      have hEqA : (fullBundle hB progId).acct ⟨5, by omega⟩ = mcAcct := by
        unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hC5]
      exact ⟨mcAcct, rfl, by rw [← hEqA, hOwnEq], by rw [← hEqA, hOwnEq]; exact hProg4Ne⟩
  rw [hSpLen, hdex', htaker', hlp', hprog', hctx', hmkt0'] at hBody
  refine ⟨k8, by omega, hKChk.1, hKChk.2, hMLen, hNd0, hNd1, hNd3, hNd4, hNd5,
    hWD_w, hW1_w, hW3_w, hW5_w,
    ⟨dAcct, hdSome, ⟨hdOwn, hdSz, hdMag⟩, hdSv, hSz0⟩,
    ⟨p1Acct, hp1Some, ⟨hp1Own, hp1Sz, hp1Mag⟩, hP1Dex, hp1Sv, hSz1⟩,
    ⟨p2Acct, hp2Some, ⟨hp2Own, hp2Sz, hp2Mag⟩, hP2Dex, hp2Sv, hSz3⟩,
    ⟨hMcSz, hMcChain⟩, hBody⟩

/-- Middle phase of `handleTradeWithMatcher`: `getClockSlot`, request/context buffer setup,
    `prepMatcherOffersLoop_spec`, and `cpiCallMatcher_frame`. -/
private theorem handleTradeWithMatcher_prep_cpi_spec
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    {k8 : UInt8}
    (hk1Nat : 1 ≤ k8.toUInt64.toNat) (hk8Nat : k8.toUInt64.toNat ≤ 8)
    (hMLen : 6 + k8.toUInt64.toNat ≤ metas.length)
    (hNd0 : (fullBundle hB progId).nonDup ⟨0, by omega⟩ = true)
    (hNd3 : (fullBundle hB progId).nonDup ⟨3, by omega⟩ = true)
    (hNd4 : (fullBundle hB progId).nonDup ⟨4, by omega⟩ = true)
    (hNd5 : (fullBundle hB progId).nonDup ⟨5, by omega⟩ = true)
    (hBody : matcherTradeBody k8 (UInt64.ofNat metas.length)
      (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8)
      (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 + UInt64.ofNat ix.size)
      ((fullBundle hB progId).slotPtr 0) ((fullBundle hB progId).slotPtr 1)
      ((fullBundle hB progId).slotPtr 3) ((fullBundle hB progId).slotPtr 4)
      ((fullBundle hB progId).slotPtr 5) ((fullBundle hB progId).slotPtr 6)
      ((fullBundle hB progId).sPreCpi hCpi) = .ok () sPost) :
    ∃ (preSeq mktArr reqBuf ctxBuf : UInt64) (sPrepCpi afterCpi : SvmState),
      (fullBundle hB progId).key ⟨4, by omega⟩ ≠ splTokenProgId ∧
      (STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
        reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) ∧
      afterCpi.stackSp = ctxBuf - 256 ∧
      MemStackOr (fullBundle hB progId).sPre afterCpi ((fullBundle hB progId).inDirtySlots [5]) ∧
      (∀ j : Nat, j < k8.toUInt64.toNat →
        afterCpi.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j)) ∧
      (∀ j : Fin metas.length, (fullBundle hB progId).nonDup j = true → j.val ≠ 5 →
        AccMemUnchanged (fullBundle hB progId).sPre afterCpi ((fullBundle hB progId).slotPtr j.val)
          (UInt64.ofNat (88 + ((fullBundle hB progId).acct j).data.size))) ∧
      (∀ j : Nat, j < k8.toUInt64.toNat →
        ∃ hjLt : 6 + j < metas.length,
          (fullBundle hB progId).nonDup ⟨6 + j, hjLt⟩ = true ∧
          metaIsWritable metas ((fullBundle hB progId).key ⟨6 + j, hjLt⟩) = true ∧
          (∃ mAcct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨6 + j, hjLt⟩) = some mAcct ∧
            IsMktAcct progId mAcct ∧ (mktOf mAcct).dex = (fullBundle hB progId).key ⟨0, by omega⟩) ∧
          SpanValid ((fullBundle hB progId).dataPtr (6 + j)) Market.size) ∧
      ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          extra ((fullBundle hB progId).slotPtr 3) reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () afterCpi) ∨
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi = .ok () afterCpi) ∧
      (do
        _root_.Percolator.Core.TradeAndLiqOps.validateMatcherHeader
          (AccountView.dataPtr ((fullBundle hB progId).slotPtr 5)) (preSeq + 1)
        let trailCnt := if UInt64.ofNat metas.length > 6 + k8.toUInt64 then
          UInt64.ofNat metas.length - (6 + k8.toUInt64) else 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 + UInt64.ofNat ix.size)
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 k8.toUInt64
        storeU64 freshCtx 24 ((fullBundle hB progId).slotPtr (6 + k8.toUInt64.toNat))
        storeU64 freshCtx 32 trailCnt
        let argsBuf ← stackAlloc 40
        storeU64 argsBuf 32 freshCtx
        storeU64 ctxBuf 0 (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8)
        storeU64 ctxBuf 8 mktArr
        storeU64 ctxBuf 16 (AccountView.dataPtr ((fullBundle hB progId).slotPtr 5))
        storeU64 ctxBuf 24 k8.toUInt64
        storeU64 ctxBuf 32 argsBuf
        settleMatcherOffersLoop (AccountView.dataPtr ((fullBundle hB progId).slotPtr 0))
          (AccountView.dataPtr ((fullBundle hB progId).slotPtr 1))
          (AccountView.dataPtr ((fullBundle hB progId).slotPtr 3)) ctxBuf 0) afterCpi = .ok () sPost := by
  have hPreCpiMem : (serializeTxWithCpi c metas signers ix progId hCpi).mem = (fullBundle hB progId).sPre.mem :=
    (fullBundle hB progId).sPreCpi_mem hCpi
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiLe : STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold matcherTradeBody at hBody
  pbind' hBody preSeq s27 hPreSeq; obtain ⟨_, hs27⟩ := (loadU64_ok_iff _ _ _ _ _).mp hPreSeq; rw [hs27] at hBody
  pbind' hBody curSlot sClk hClk
  have hCpiSp : ((fullBundle hB progId).sPreCpi hCpi).stackSp = STACK_MEM_HI := rfl
  obtain ⟨_hCurSlot, hStClk⟩ := getClockSlot_stepB (⟨by rw [hCpiSp, hHiVal]; decide, by rw [hCpiSp]; exact Nat.le_refl _⟩) hClk
  have hClkMem : MemBelowBoundOr STACK_MEM_HI.toNat ((fullBundle hB progId).sPreCpi hCpi) sClk (fun _ => False) := by
    intro x hx; exact hStClk.2.1 x (by rw [hCpiSp]; exact hx)
  have hClkSpB : STACK_MEM_HI.toNat - 40 ≤ sClk.stackSp.toNat ∧ sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hStClk.1; unfold StackStep at this; rw [hCpiSp] at this; exact this
  pbind' hBody mktArr s28 hAllocM
  have hAl64 : (64 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8 = 64 := by decide
  have h64 : (64 : UInt64).toNat = 64 := rfl
  obtain ⟨rfl, hMktHiEq, hs28⟩ := stackAlloc_ok' hAl64 (by rw [h64]; have := hClkSpB.1; rw [hHiVal] at this; omega) hAllocM
  have hS28Sp : s28.stackSp = sClk.stackSp - 64 := by rw [hs28]
  have hMktHi : (sClk.stackSp - 64).toNat + 64 ≤ STACK_MEM_HI.toNat := by omega
  pbind' hBody reqBuf s29 hAllocR
  have hAl416 : (416 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8 = 416 := by decide
  have h416 : (416 : UInt64).toNat = 416 := rfl
  obtain ⟨hReqEq, hReqMktEq, hs29⟩ := stackAlloc_ok' hAl416 (by rw [hS28Sp, h416]; have := hClkSpB.1; rw [hHiVal] at this; omega) hAllocR
  rw [hS28Sp] at hReqEq hReqMktEq
  subst hReqEq
  have hS29Sp : s29.stackSp = sClk.stackSp - 64 - 416 := by rw [hs29]
  pbind' hBody ctxBuf s30 hAllocC
  have hAl56 : (56 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8 = 56 := by decide
  have h56 : (56 : UInt64).toNat = 56 := rfl
  obtain ⟨hCtxEq, hCtxReqEq, hs30⟩ := stackAlloc_ok' hAl56 (by rw [hS29Sp, h56]; have := hClkSpB.1; rw [hHiVal] at this; omega) hAllocC
  rw [hS29Sp] at hCtxEq hCtxReqEq
  subst hCtxEq
  have hCtxSp : s30.stackSp = sClk.stackSp - 64 - 416 - 56 := by rw [hs30]
  have hCtxGe : STACK_MEM_HI.toNat - 576 ≤ (sClk.stackSp - 64 - 416 - 56).toNat ∧
      (sClk.stackSp - 64 - 416 - 56).toNat + 56 ≤ (sClk.stackSp - 64 - 416).toNat ∧
      (sClk.stackSp - 64 - 416).toNat + 416 ≤ (sClk.stackSp - 64).toNat ∧
      (sClk.stackSp - 64).toNat + 64 ≤ STACK_MEM_HI.toNat := by
    have := hClkSpB.1; have := hClkSpB.2
    exact ⟨by omega, by omega, by omega, hMktHi⟩
  have h30Mem : MemBelowBoundOr STACK_MEM_HI.toNat ((fullBundle hB progId).sPreCpi hCpi) s30 (fun _ => False) := by
    intro x hx
    have h30' : s30.mem x = sClk.mem x := by rw [hs30, hs29, hs28]
    rw [h30', hClkMem x hx]
  have h30Flds : s30.slot = ((fullBundle hB progId).sPreCpi hCpi).slot ∧ s30.cpiHandler = hCpi ∧
      s30.callerProgramId = pubkeyToBytes progId := by
    have hClkF := getClockSlot_cpiFields ⟨by rw [hCpiSp, hHiVal]; decide, by rw [hCpiSp]; exact Nat.le_refl _⟩ hClk
    have hCpiH : ((fullBundle hB progId).sPreCpi hCpi).cpiHandler = hCpi := rfl
    have hCpiC : ((fullBundle hB progId).sPreCpi hCpi).callerProgramId = pubkeyToBytes progId := rfl
    rw [hs30, hs29, hs28]
    exact ⟨hStClk.2.2, hClkF.1.trans hCpiH, hClkF.2.trans hCpiC⟩
  have hRNoW : (sClk.stackSp - 64 - 416).toNat + (416 : UInt64).toNat < 2 ^ 64 := by omega
  have hCNoW : (sClk.stackSp - 64 - 416 - 56).toNat + (56 : UInt64).toNat < 2 ^ 64 := by omega
  pbind' hBody _ sR0 hR0
  have hR0B := stackStoreU8_below hHiLe (by have : (0 : UInt64).toNat = 0 := rfl; rw [hHiVal]; omega) hR0
  have hR0F := storeU8_fields hR0
  have hR0_val : sR0.mem (sClk.stackSp - 64 - 416) = 2 := by
    obtain rfl := (storeU8_ok_iff _ _ _ _ _ _).mp hR0
    simp [SvmState.writeU8]
  pbind' hBody _ sR1 hR1
  have hR1B := stackStoreU8_below hHiLe (by have : (1 : UInt64).toNat = 1 := rfl; rw [hHiVal]; omega) hR1
  have hR1F := storeU8_fields hR1
  have hR1_val : sR1.mem (sClk.stackSp - 64 - 416) = 2 := by
    have h1 := (storeU8_ok_iff _ _ _ _ _ _).mp hR1
    have hne : sClk.stackSp - 64 - 416 ≠ sClk.stackSp - 64 - 416 + 1 := fun he => by
      have := congrArg UInt64.toNat he
      rw [u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)] at this
      have : (1 : UInt64).toNat = 1 := rfl; omega
    rw [h1]; simp only [SvmState.writeU8]; exact (ite_eq_right (fun hb => hne (beq_iff_eq.mp hb))).trans hR0_val
  pbind' hBody lpCap sCap hCap; obtain ⟨_, hsCap⟩ := (loadU64_ok_iff _ _ _ _ _).mp hCap; rw [hsCap] at hBody
  pbind' hBody _ sR2 hR2
  have hR2B := stackStoreU64_below hHiLe (by have : (8 : UInt64).toNat = 8 := rfl; rw [hHiVal]; omega) hR2
  have hR2F := storeU64_fields hR2
  pbind' hBody _ sR3 hR3
  have hR3B := stackStoreU64_below hHiLe (by have : (16 : UInt64).toNat = 16 := rfl; rw [hHiVal]; omega) hR3
  have hR3F := storeU64_fields hR3
  pbind' hBody _ sR4 hR4
  have hR4B := stackStoreU64_below hHiLe (by have : (24 : UInt64).toNat = 24 := rfl; rw [hHiVal]; omega) hR4
  have hR4F := storeU64_fields hR4
  pbind' hBody _ sC0 hC0
  have hC0B := stackStoreU64_below hHiLe (by have : (0 : UInt64).toNat = 0 := rfl; rw [hHiVal]; omega) hC0
  have hC0F := storeU64_fields hC0
  have hC0W := storeU64_writesWithin_noWrap hCNoW (by decide) _ () sC0 hC0
  pbind' hBody _ sC1 hC1
  have hC1B := stackStoreU64_below hHiLe (by have : (8 : UInt64).toNat = 8 := rfl; rw [hHiVal]; omega) hC1
  have hC1F := storeU64_fields hC1
  have hC1W := storeU64_writesWithin_noWrap hCNoW (by decide) _ () sC1 hC1
  pbind' hBody _ sC2 hC2
  have hC2B := stackStoreU64_below hHiLe (by have : (16 : UInt64).toNat = 16 := rfl; rw [hHiVal]; omega) hC2
  have hC2F := storeU64_fields hC2
  have hC2W := storeU64_writesWithin_noWrap hCNoW (by decide) _ () sC2 hC2
  pbind' hBody _ sC3 hC3
  have hC3B := stackStoreU64_below hHiLe (by have : (24 : UInt64).toNat = 24 := rfl; rw [hHiVal]; omega) hC3
  have hC3F := storeU64_fields hC3
  have hC3W := storeU64_writesWithin_noWrap hCNoW (by decide) _ () sC3 hC3
  pbind' hBody _ sC4 hC4
  have hC4B := stackStoreU64_below hHiLe (by have : (32 : UInt64).toNat = 32 := rfl; rw [hHiVal]; omega) hC4
  have hC4F := storeU64_fields hC4
  have hC4W := storeU64_writesWithin_noWrap hCNoW (by decide) _ () sC4 hC4
  pbind' hBody _ sC5 hC5
  have hC5B := stackStoreU64_below hHiLe (by have : (40 : UInt64).toNat = 40 := rfl; rw [hHiVal]; omega) hC5
  have hC5F := storeU64_fields hC5
  have hC5W := storeU64_writesWithin_noWrap hCNoW (by decide) _ () sC5 hC5
  pbind' hBody _ sBefore hC6
  have hC6B := stackStoreU64_below hHiLe (by have : (48 : UInt64).toNat = 48 := rfl; rw [hHiVal]; omega) hC6
  have hC6F := storeU64_fields hC6
  have hC6W := storeU64_writesWithin_noWrap hCNoW (by decide) _ () sBefore hC6
  have hBefSp : sBefore.stackSp = sClk.stackSp - 64 - 416 - 56 :=
    hC6F.1.trans (hC5F.1.trans (hC4F.1.trans (hC3F.1.trans (hC2F.1.trans (hC1F.1.trans (hC0F.1.trans
      (hR4F.1.trans (hR3F.1.trans (hR2F.1.trans (hR1F.1.trans (hR0F.1.trans hCtxSp)))))))))))
  have hBefSl : sBefore.slot = ((fullBundle hB progId).sPreCpi hCpi).slot :=
    hC6F.2.1.trans (hC5F.2.1.trans (hC4F.2.1.trans (hC3F.2.1.trans (hC2F.2.1.trans (hC1F.2.1.trans (hC0F.2.1.trans
      (hR4F.2.1.trans (hR3F.2.1.trans (hR2F.2.1.trans (hR1F.2.1.trans (hR0F.2.1.trans h30Flds.1)))))))))))
  have hBefHdl : sBefore.cpiHandler = hCpi :=
    hC6F.2.2.1.trans (hC5F.2.2.1.trans (hC4F.2.2.1.trans (hC3F.2.2.1.trans (hC2F.2.2.1.trans (hC1F.2.2.1.trans (hC0F.2.2.1.trans
      (hR4F.2.2.1.trans (hR3F.2.2.1.trans (hR2F.2.2.1.trans (hR1F.2.2.1.trans (hR0F.2.2.1.trans h30Flds.2.1)))))))))))
  have hBefCall : sBefore.callerProgramId = pubkeyToBytes progId :=
    hC6F.2.2.2.trans (hC5F.2.2.2.trans (hC4F.2.2.2.trans (hC3F.2.2.2.trans (hC2F.2.2.2.trans (hC1F.2.2.2.trans (hC0F.2.2.2.trans
      (hR4F.2.2.2.trans (hR3F.2.2.2.trans (hR2F.2.2.2.trans (hR1F.2.2.2.trans (hR0F.2.2.2.trans h30Flds.2.2)))))))))))
  have hBefMem : MemBelowBoundOr STACK_MEM_HI.toNat (fullBundle hB progId).sPre sBefore (fun _ => False) := by
    have h1 := hR0B.1.trans_same (hR1B.1.trans_same (hR2B.1.trans_same (hR3B.1.trans_same (hR4B.1.trans_same
      (hC0B.1.trans_same (hC1B.1.trans_same (hC2B.1.trans_same (hC3B.1.trans_same (hC4B.1.trans_same (hC5B.1.trans_same hC6B.1))))))))))
    have h2 := h30Mem.trans_same h1
    intro x hx; rw [h2 x hx]; exact congrFun hPreCpiMem x
  have hBefAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sBefore.mem x = (fullBundle hB progId).sPre.mem x := fun x hx =>
    hBefMem x (by rintro (hLo | hF); omega; exact hF)
  have hBefReq : sBefore.mem (sClk.stackSp - 64 - 416) = 2 := by
    have h8v : (8 : UInt64).toNat = 8 := rfl
    have h16v : (16 : UInt64).toNat = 16 := rfl
    have h24v : (24 : UInt64).toNat = 24 := rfl
    have hNotC : ¬ inSpan (sClk.stackSp - 64 - 416 - 56) 56 (sClk.stackSp - 64 - 416) := fun hin => by
      unfold inSpan at hin; omega
    have hNotR2 : ¬ inSpan (sClk.stackSp - 64 - 416 + 8) 8 (sClk.stackSp - 64 - 416) := fun hin => by
      have h8 := u64_add_toNat_noWrap (a := sClk.stackSp - 64 - 416) (b := 8) (by omega)
      unfold inSpan at hin; rw [h8] at hin; omega
    have hNotR3 : ¬ inSpan (sClk.stackSp - 64 - 416 + 16) 8 (sClk.stackSp - 64 - 416) := fun hin => by
      have h16 := u64_add_toNat_noWrap (a := sClk.stackSp - 64 - 416) (b := 16) (by omega)
      unfold inSpan at hin; rw [h16] at hin; omega
    have hNotR4 : ¬ inSpan (sClk.stackSp - 64 - 416 + 24) 8 (sClk.stackSp - 64 - 416) := fun hin => by
      have h24 := u64_add_toNat_noWrap (a := sClk.stackSp - 64 - 416) (b := 24) (by omega)
      unfold inSpan at hin; rw [h24] at hin; omega
    have h2 : sR2.mem (sClk.stackSp - 64 - 416) = 2 := by
      have hm := (storeU64_ok_iff _ _ _ _ _ _).mp hR2
      have hAdd8 := u64_add_toNat_noWrap (a := sClk.stackSp - 64 - 416) (b := 8) (by omega)
      rw [hm]
      exact (mem_writeU64_outside_span sR1 (sClk.stackSp - 64 - 416 + 8) (sClk.stackSp - 64 - 416) lpCap
        (by rw [hAdd8]; omega) hNotR2).trans hR1_val
    have h3 : sR3.mem (sClk.stackSp - 64 - 416) = 2 := by
      have hm := (storeU64_ok_iff _ _ _ _ _ _).mp hR3
      have hAdd16 := u64_add_toNat_noWrap (a := sClk.stackSp - 64 - 416) (b := 16) (by omega)
      rw [hm]
      exact (mem_writeU64_outside_span sR2 (sClk.stackSp - 64 - 416 + 16) (sClk.stackSp - 64 - 416) curSlot
        (by rw [hAdd16]; omega) hNotR3).trans h2
    have h4 : sR4.mem (sClk.stackSp - 64 - 416) = 2 := by
      have hm := (storeU64_ok_iff _ _ _ _ _ _).mp hR4
      have hAdd24 := u64_add_toNat_noWrap (a := sClk.stackSp - 64 - 416) (b := 24) (by omega)
      rw [hm]
      exact (mem_writeU64_outside_span sR3 (sClk.stackSp - 64 - 416 + 24) (sClk.stackSp - 64 - 416) (preSeq + 1)
        (by rw [hAdd24]; omega) hNotR4).trans h3
    rw [hC6W _ hNotC, hC5W _ hNotC, hC4W _ hNotC, hC3W _ hNotC, hC2W _ hNotC, hC1W _ hNotC, hC0W _ hNotC, h4]
  have hCtxRd : ∀ {off : UInt64} {st st' : SvmState} {v : UInt64},
      off.toNat + 8 ≤ 56 →
      storeU64 (sClk.stackSp - 64 - 416 - 56) off v st = .ok () st' →
      st'.readU64 (sClk.stackSp - 64 - 416 - 56 + off) = v := fun {_ _ _ _} _ hSt => by
    rw [(storeU64_ok_iff _ _ _ _ _ _).mp hSt]
    exact SvmState.readU64_writeU64_same _ _ _
  have hCtxOut : ∀ {off1 off2 : UInt64} {st st' : SvmState} {v : UInt64},
      off1.toNat + 8 ≤ 56 → off2.toNat + 8 ≤ 56 → (off1.toNat + 8 ≤ off2.toNat ∨ off2.toNat + 8 ≤ off1.toNat) →
      storeU64 (sClk.stackSp - 64 - 416 - 56) off2 v st = .ok () st' →
      st'.readU64 (sClk.stackSp - 64 - 416 - 56 + off1) = st.readU64 (sClk.stackSp - 64 - 416 - 56 + off1) :=
    fun {off1 off2 _ _ _} _ _ _ hSt => by
    have ha1 := u64_add_toNat_noWrap (a := sClk.stackSp - 64 - 416 - 56) (b := off1) (by omega)
    have ha2 := u64_add_toNat_noWrap (a := sClk.stackSp - 64 - 416 - 56) (b := off2) (by omega)
    have _ : (8 : UInt64).toNat = 8 := rfl
    apply readU64_eq_of_mem_agree (by rw [ha1]; omega)
    intro x hx
    exact (storeU64_ok_iff _ _ _ _ _ _).mp hSt ▸
      mem_writeU64_outside_span _ (sClk.stackSp - 64 - 416 - 56 + off2) x _ (by rw [ha2]; omega)
        (fun hin => by unfold inSpan at hin; unfold inSpanNat at hx; rw [ha1] at hx; rw [ha2] at hin; omega)
  have hBefC0 : sBefore.readU64 (sClk.stackSp - 64 - 416 - 56 + 0) = AccountView.keyPtr ((fullBundle hB progId).slotPtr 0) := by
    rw [hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC6,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC5,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC4,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC3,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC2,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC1,
        hCtxRd (by decide) hC0]
  have hBefC1 : sBefore.readU64 (sClk.stackSp - 64 - 416 - 56 + 8) = (fullBundle hB progId).progIdPtr := by
    rw [hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC6,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC5,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC4,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC3,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC2,
        hCtxRd (by decide) hC1]
    rfl
  have hBefC2 : sBefore.readU64 (sClk.stackSp - 64 - 416 - 56 + 16) = afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 := by
    rw [hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC6,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC5,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC4,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC3,
        hCtxRd (by decide) hC2]
  have hBefC3 : sBefore.readU64 (sClk.stackSp - 64 - 416 - 56 + 24) = sClk.stackSp - 64 := by
    rw [hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC6,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC5,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC4,
        hCtxRd (by decide) hC3]
  have hBefC4 : sBefore.readU64 (sClk.stackSp - 64 - 416 - 56 + 32) = sClk.stackSp - 64 - 416 := by
    rw [hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC6,
        hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC5,
        hCtxRd (by decide) hC4]
  have hBefC5 : sBefore.readU64 (sClk.stackSp - 64 - 416 - 56 + 40) = k8.toUInt64 := by
    rw [hCtxOut (by decide) (by decide) (Or.inl (by decide)) hC6,
        hCtxRd (by decide) hC5]
  pbind' hBody afterMkts sPrepCpi hPrep
  obtain ⟨hPrepSp, _hPrepSl, hPrepHdl, hPrepCall, hPrepOut, rfl, _, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxGe.2.1 hCtxGe.2.2.1 hCtxGe.2.2.2 hBefAbv
      hBefC0 hBefC1 hBefC2 hBefC3 hBefC4 hBefC5 hNd0 hPrep
  have hPrepMem : MemStackOr (fullBundle hB progId).sPre sPrepCpi ((fullBundle hB progId).inDirtySlots []) := by
    intro x hx
    have hGeStack : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt (fun hlt => hx (Or.inl hlt))
    rw [hHiVal] at hGeStack
    have hNotW : ¬ PrepWall (sClk.stackSp - 64) (sClk.stackSp - 64 - 416) x := fun hw => by
      have _ : (64 : UInt64).toNat = 64 := rfl
      have _ : (384 : UInt64).toNat = 384 := rfl
      have _ : (32 : UInt64).toNat = 32 := rfl
      have hR32 := u64_add_toNat_noWrap (a := sClk.stackSp - 64 - 416) (b := 32) (by omega)
      rcases hw with hM | hR
      · unfold inSpan at hM; omega
      · unfold inSpan at hR; rw [hR32] at hR; omega
    rw [hPrepOut x hNotW]
    exact hBefMem x (by rintro (hSt | hD); exact hx (Or.inl hSt); exact hD)
  have hPrepReq : sPrepCpi.mem (sClk.stackSp - 64 - 416) = 2 := by
    have hNotW : ¬ PrepWall (sClk.stackSp - 64) (sClk.stackSp - 64 - 416) (sClk.stackSp - 64 - 416) := fun hw => by
      have _ : (64 : UInt64).toNat = 64 := rfl
      have _ : (384 : UInt64).toNat = 384 := rfl
      have _ : (32 : UInt64).toNat = 32 := rfl
      have hR32 := u64_add_toNat_noWrap (a := sClk.stackSp - 64 - 416) (b := 32) (by omega)
      rcases hw with hM | hR
      · unfold inSpan at hM; omega
      · unfold inSpan at hR; rw [hR32] at hR; omega
    rw [hPrepOut (sClk.stackSp - 64 - 416) hNotW, hBefReq]
  have hPrepHdrU : ∀ j : Fin metas.length,
      AccMemUnchanged (fullBundle hB progId).sPre sPrepCpi ((fullBundle hB progId).slotPtr j.val) 88 := fun j x hx => by
    have hjGe := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt j.isLt)
    have hNotS : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ (fullBundle hB progId).inDirtySlots [] x) := by
      rintro (hSt | ⟨_, hMemD, _⟩)
      · unfold inSpan at hx; omega
      · simp at hMemD
    exact (hPrepMem x hNotS).symm
  have hCpiSplit : ∃ afterCpi : SvmState,
      ((if UInt64.ofNat metas.length ≥ 7 + k8.toUInt64 then do
          SolanaM.require (← isNonDupAcc ((fullBundle hB progId).slotPtr (6 + k8.toUInt64.toNat))) PErr.aliasedAccounts
          cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
            ((fullBundle hB progId).slotPtr (6 + k8.toUInt64.toNat)) ((fullBundle hB progId).slotPtr 3)
            (sClk.stackSp - 64 - 416) (((32 + k8.toUInt64 * 48) <<< 8) ||| 3)
        else
          cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
            0 0 (sClk.stackSp - 64 - 416) (((32 + k8.toUInt64 * 48) <<< 8) ||| 1)) sPrepCpi = .ok () afterCpi) ∧
      ((do
          _root_.Percolator.Core.TradeAndLiqOps.validateMatcherHeader
            (AccountView.dataPtr ((fullBundle hB progId).slotPtr 5)) (preSeq + 1)
          let trailCnt := if UInt64.ofNat metas.length > 6 + k8.toUInt64 then
            UInt64.ofNat metas.length - (6 + k8.toUInt64) else 0
          let freshCtx ← stackAlloc 40
          storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 + UInt64.ofNat ix.size)
          storeU64 freshCtx 8 (sClk.stackSp - 64)
          storeU64 freshCtx 16 k8.toUInt64
          storeU64 freshCtx 24 ((fullBundle hB progId).slotPtr (6 + k8.toUInt64.toNat))
          storeU64 freshCtx 32 trailCnt
          let argsBuf ← stackAlloc 40
          storeU64 argsBuf 32 freshCtx
          storeU64 (sClk.stackSp - 64 - 416 - 56) 0 (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8)
          storeU64 (sClk.stackSp - 64 - 416 - 56) 8 (sClk.stackSp - 64)
          storeU64 (sClk.stackSp - 64 - 416 - 56) 16 (AccountView.dataPtr ((fullBundle hB progId).slotPtr 5))
          storeU64 (sClk.stackSp - 64 - 416 - 56) 24 k8.toUInt64
          storeU64 (sClk.stackSp - 64 - 416 - 56) 32 argsBuf
          settleMatcherOffersLoop (AccountView.dataPtr ((fullBundle hB progId).slotPtr 0))
            (AccountView.dataPtr ((fullBundle hB progId).slotPtr 1))
            (AccountView.dataPtr ((fullBundle hB progId).slotPtr 3))
            (sClk.stackSp - 64 - 416 - 56) 0) afterCpi = .ok () sPost) := by
    by_cases hHas : UInt64.ofNat metas.length ≥ 7 + k8.toUInt64
    · simp only [hHas, ↓reduceIte] at hBody
      pbind' hBody ndEx sN hNdEx
      pbind' hBody _ sRN hRN
      pbind' hBody _ afterCpi hCall
      refine ⟨afterCpi, ?_, hBody⟩
      simp only [hHas, ↓reduceIte]
      rw [bind_ok_iff]
      refine ⟨ndEx, sN, hNdEx, ?_⟩
      rw [bind_ok_iff]
      exact ⟨(), sRN, hRN, hCall⟩
    · simp only [hHas, ↓reduceIte] at hBody
      pbind' hBody _ afterCpi hCall
      exact ⟨afterCpi, by simp only [hHas, ↓reduceIte]; exact hCall, hBody⟩
  obtain ⟨afterCpi, hBr, hTail⟩ := hCpiSplit
  obtain ⟨hCpiSp', _hCpiSl', _hCpiHdl', _hCpiCall', hAfterMem, hAfterStack, hAfterSlots, hNotSpl⟩ :=
    cpiCallMatcher_frame hB rfl hk1Nat hk8Nat hMLen hPol
      (hPrepHdl.trans hBefHdl) (hPrepCall.trans hBefCall)
      (by rw [hPrepSp, hBefSp]; have := hCtxGe.1; rw [hHiVal] at this; omega)
      (by rw [hPrepSp, hBefSp]; omega)
      (by rw [hPrepSp, hBefSp]; omega)
      (by omega) hPrepReq hPrepMem
      hNd3 hNd4 hNd5 (hPrepHdrU ⟨3, by omega⟩) (hPrepHdrU ⟨5, by omega⟩)
      rfl (fun hj => hPrepHdrU ⟨6 + k8.toUInt64.toNat, hj⟩) hBr
  have hAfterMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      afterCpi.readU64 ((sClk.stackSp - 64) + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j) := fun j hj => by
    have hjU : (UInt64.ofNat (j * 8)).toNat = j * 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hmb : ((sClk.stackSp - 64) + UInt64.ofNat (j * 8)).toNat = (sClk.stackSp - 64).toNat + j * 8 := by
      rw [u64_add_toNat_noWrap (a := sClk.stackSp - 64) (b := UInt64.ofNat (j * 8)) (by rw [hjU]; omega), hjU]
    have hAg : afterCpi.readU64 ((sClk.stackSp - 64) + UInt64.ofNat (j * 8)) =
        sPrepCpi.readU64 ((sClk.stackSp - 64) + UInt64.ofNat (j * 8)) := by
      apply readU64_eq_of_mem_agree (by rw [hmb]; omega)
      intro x hx
      have hxLo : sBefore.stackSp.toNat ≤ x.toNat := by unfold inSpanNat at hx; rw [hmb] at hx; rw [hBefSp]; omega
      have hxHi : x.toNat < ACC_MEM_LO.toNat := by unfold inSpanNat at hx; rw [hmb] at hx; omega
      exact hAfterStack x (by rw [hPrepSp]; exact hxLo) hxHi
    rw [hAg]
    exact (hPrepMkts j (Nat.zero_le _) hj).2.1
  have hAfterNon5 : ∀ j : Fin metas.length, (fullBundle hB progId).nonDup j = true → j.val ≠ 5 →
      AccMemUnchanged (fullBundle hB progId).sPre afterCpi ((fullBundle hB progId).slotPtr j.val)
        (UInt64.ofNat (88 + ((fullBundle hB progId).acct j).data.size)) := fun j hndJ hne5 x hx => by
    have hjGe := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt j.isLt)
    have hjNW := fullBundle_slotPtr_noWrap hB progId j.isLt hndJ
    have hjLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpan at hx; omega
    rw [← (hAfterSlots j hndJ hne5).1 x hx]
    have hEqP : sPrepCpi.mem x = sBefore.mem x := hPrepOut x (fun hw => by
      have _ : (64 : UInt64).toNat = 64 := rfl
      have _ : (384 : UInt64).toNat = 384 := rfl
      have _ : (32 : UInt64).toNat = 32 := rfl
      have hR32 := u64_add_toNat_noWrap (a := sClk.stackSp - 64 - 416) (b := 32) (by omega)
      rcases hw with hM | hR
      · unfold inSpan at hM; omega
      · unfold inSpan at hR; rw [hR32] at hR; omega)
    exact (hEqP.trans (hBefAbv x hjLo)).symm
  have hCpiCallWit :
      ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          extra ((fullBundle hB progId).slotPtr 3) (sClk.stackSp - 64 - 416) (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () afterCpi) ∨
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          0 0 (sClk.stackSp - 64 - 416) (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi = .ok () afterCpi) := by
    by_cases hHas : UInt64.ofNat metas.length ≥ 7 + k8.toUInt64
    · simp only [hHas, ↓reduceIte] at hBr
      pbind' hBr uNd sNd hNd; pbind' hBr uR sR hR
      obtain ⟨_, hsNd⟩ := (isNonDupAcc_ok_iff _ _ _ _).mp hNd
      obtain ⟨_, hsR⟩ := (require_ok_iff _ _ _ _ _).mp hR
      rw [hsR, hsNd] at hBr
      exact Or.inl ⟨(fullBundle hB progId).slotPtr (6 + k8.toUInt64.toNat), hBr⟩
    · simp only [hHas, ↓reduceIte] at hBr
      exact Or.inr hBr
  refine ⟨preSeq, sClk.stackSp - 64, sClk.stackSp - 64 - 416, sClk.stackSp - 64 - 416 - 56,
    sPrepCpi, afterCpi, hNotSpl, hCtxGe, by rw [hCpiSp', hPrepSp, hBefSp], hAfterMem,
    hAfterMktArr, hAfterNon5,
    fun j hj => by
      obtain ⟨hjLt, _, hNdJ, hWrtJ, mA, hmS, hmIs, hmDex, hmSv⟩ := hPrepMkts j (Nat.zero_le _) hj
      exact ⟨hjLt, hNdJ, hWrtJ, ⟨mA, hmS, hmIs, hmDex⟩, hmSv⟩,
    hCpiCallWit, hTail⟩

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
  obtain ⟨k8, hM7, hk1, hk8, hMLen, hNd0, hNd1, hNd3, hNd4, hNd5, hWD_w, hW1_w, hW3_w, hW5_w,
      ⟨dAcct, hdSome, hdIs, hdSv, hSz0⟩, ⟨p1Acct, hp1Some, hp1Is, hP1Dex, hp1Sv, hSz1⟩,
      ⟨p2Acct, hp2Some, hp2Is, hP2Dex, hp2Sv, hSz3⟩, ⟨hMcSz, hMcChain⟩, hBody⟩ :=
    handleTradeWithMatcher_prefix_spec hB hRun
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hk1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hk8
  obtain ⟨preSeq, mktArr, reqBuf, ctxBuf, sPrepCpi, afterCpi, hNotSpl, hCtxGe, hAfterSp,
      hAfterMem, hAfterMktArr, hAfterNon5, hMktsPre, hCpiCallWit, hTail⟩ :=
    handleTradeWithMatcher_prep_cpi_spec hB hPol hk1Nat hk8Nat hMLen hNd0 hNd3 hNd4 hNd5 hBody
  obtain ⟨argsBuf, settlePre, hDOut, hP1Out, hP3Out, hTailMkts, hNon5Hdr, hTotDirtyMem,
      hSlot5Magic, hMag, hSt, hSeq, hImTrace⟩ :=
    handleTradeWithMatcher_tail_spec hB hk1Nat hk8Nat hMLen
      ⟨hCtxGe.1, by omega, hCtxGe.2.2.2⟩ hAfterSp hAfterMem hAfterMktArr hAfterNon5
      hNd0 hNd1 hNd3 hNd5 hW5_w hMcSz hSz0 hSz1 hSz3 hdSv hp1Sv hp2Sv
      (fun j hj => by
        obtain ⟨hjLt, hNdJ, _, ⟨mA, hmS, hmIs, _⟩, hmSv⟩ := hMktsPre j hj
        have hSzJ : Market.size.toNat ≤ ((fullBundle hB progId).acct ⟨6 + j, hjLt⟩).data.size := by
          unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hmS, hmIs.2.1]; exact Nat.le_refl _
        exact ⟨hjLt, hNdJ, hSzJ, hmSv⟩)
      hTail
  refine ⟨k8.toUInt64, preSeq + 1, reqBuf, argsBuf, sPrepCpi, afterCpi, settlePre, hM7,
    hk1, hk8, hMLen, hNd0, hNd1, hNd3, hNd4, hNd5, hWD_w, hW1_w, hW3_w, hW5_w,
    ⟨dAcct, hdSome, hdIs⟩,
    ⟨p1Acct, hp1Some, hp1Is, hP1Dex⟩,
    ⟨p2Acct, hp2Some, hp2Is, hP2Dex⟩,
    ⟨hNotSpl, hMcChain⟩,
    hNon5Hdr ⟨0, by omega⟩ hNd0 (by dsimp only; omega),
    hNon5Hdr ⟨1, by omega⟩ hNd1 (by dsimp only; omega),
    hNon5Hdr ⟨3, by omega⟩ hNd3 (by dsimp only; omega),
    hDOut, hP1Out, hP3Out,
    fun j hj => by
      obtain ⟨hjLt, hNdJ, hWrtJ, hMktChain, _⟩ := hMktsPre j hj
      exact ⟨hjLt, hNdJ, hWrtJ, hMktChain, hNon5Hdr ⟨6 + j, hjLt⟩ hNdJ (by dsimp only; omega),
        hTailMkts j hj⟩,
    hTotDirtyMem, hSlot5Magic, hCpiCallWit, hMag, hSt, hSeq, hImTrace⟩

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
      hdSome hIsD hp1Some hIsP1 hP1Dex hp2Some hIsP2 hP2Dex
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
