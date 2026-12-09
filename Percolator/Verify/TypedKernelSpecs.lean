/-
  Percolator.Verify.TypedKernelSpecs
  Pure-record specifications of the typed-DSL Core kernels (`Percolator.Core.Kernels`), stated directly over
  `Dex.read` / `Market.read` / `PortfolioHeader.read` / `Leg.read` (`svm_struct` records), `slotAddr` /
  `arraySnapshot` leg arrays, and exact `StructMemWrites` / `MemStackOr` framing.
-/
import LeanSVM
import Percolator.Layout
import Percolator.Core.Kernels

namespace Percolator.Core.Kernels.Specs

section


open LeanSVM LeanSVM.Verify LeanSVM.Math Percolator Percolator.Core.Kernels

/-! ### 1. Joint typed-record context (`Dex`, `Market`, `PortfolioHeader`, `Leg`) -/

/-- Pairwise-disjoint, non-wrapping account regions for a `Dex`, a `Market`, a portfolio header and one leg. -/
structure Frame (d m p lp : Ptr) : Prop where
  vd : SpanValid d Dex.size
  vm : SpanValid m Market.size
  vp : SpanValid p PortfolioHeader.size
  vl : SpanValid lp Leg.size
  dm : spansDisjoint d Dex.size m Market.size
  dp : spansDisjoint d Dex.size p PortfolioHeader.size
  dl : spansDisjoint d Dex.size lp Leg.size
  mp : spansDisjoint m Market.size p PortfolioHeader.size
  ml : spansDisjoint m Market.size lp Leg.size
  pl : spansDisjoint p PortfolioHeader.size lp Leg.size

/-- Union of all four struct footprints. -/
def Wall (d m p lp : Ptr) (x : Ptr) : Prop :=
  inFieldSpans d Dex.fieldSpans x ∨ inFieldSpans m Market.fieldSpans x ∨
  inFieldSpans p PortfolioHeader.fieldSpans x ∨ inFieldSpans lp Leg.fieldSpans x

/-- `Ctx s0 s d m p lp D M H L`: at `s` the four typed records read exactly `D M H L`, and every byte change
    since the anchor state `s0` lies inside the four struct spans (or the stack). -/
structure Ctx (s0 s : SvmState) (d m p lp : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  rd : Dex.read s d = D
  rm : Market.read s m = M
  rh : PortfolioHeader.read s p = H
  rl : Leg.read s lp = L
  w : MemStackOr s0 s (Wall d m p lp)

theorem Ctx.init {s : SvmState} {d m p lp : Ptr} :
    Ctx s s d m p lp (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) (Leg.read s lp) :=
  ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩

theorem Ctx.trans {s0 s s' : SvmState} {d m p lp : Ptr} {D D' : Dex} {M M' : Market}
    {H H' : PortfolioHeader} {L L' : Leg} (c : Ctx s0 s d m p lp D M H L) (c' : Ctx s s' d m p lp D' M' H' L') :
    Ctx s0 s' d m p lp D' M' H' L' :=
  ⟨c'.rd, c'.rm, c'.rh, c'.rl, MemStackOr.trans_same c.w c'.w⟩

theorem fit1 {sp : FieldSpan} {n : Nat} (h : sp.off.toNat + sp.size.toNat ≤ n) :
    ∀ g ∈ [sp], g.off.toNat + g.size.toNat ≤ n := by
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact h

/-- A write confined to one field of the `Dex` span updates the `Dex` record and frames the other three. -/
theorem Ctx.wD {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {D' : Dex} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ Dex.size.toNat) (hmem : sp ∈ Dex.fieldSpans)
    (hr : Dex.read s' d = D') (hw : StructMemWrites d [sp] s s') :
    Ctx s0 s' d m p lp D' M H L := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hr
  · rw [Market.read_eq_of_structMemWrites f.vm f.vd (fit1 hfit) (spansDisjoint_symm f.dm) hw]; exact c.rm
  · rw [PortfolioHeader.read_eq_of_structMemWrites f.vp f.vd (fit1 hfit) (spansDisjoint_symm f.dp) hw]; exact c.rh
  · rw [Leg.read_eq_of_structMemWrites f.vl f.vd (fit1 hfit) (spansDisjoint_symm f.dl) hw]; exact c.rl
  · exact MemStackOr.trans_same c.w (MemStackOr.weaken (fun x ⟨g, hg, hx⟩ => by
      obtain rfl := List.mem_singleton.mp hg; exact Or.inl ⟨_, hmem, hx⟩) hw)

/-- A write confined to one field of the `Market` span updates the `Market` record and frames the other three. -/
theorem Ctx.wM {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {M' : Market} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ Market.size.toNat) (hmem : sp ∈ Market.fieldSpans)
    (hr : Market.read s' m = M') (hw : StructMemWrites m [sp] s s') :
    Ctx s0 s' d m p lp D M' H L := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Dex.read_eq_of_structMemWrites f.vd f.vm (fit1 hfit) (f.dm) hw]; exact c.rd
  · exact hr
  · rw [PortfolioHeader.read_eq_of_structMemWrites f.vp f.vm (fit1 hfit) (spansDisjoint_symm f.mp) hw]; exact c.rh
  · rw [Leg.read_eq_of_structMemWrites f.vl f.vm (fit1 hfit) (spansDisjoint_symm f.ml) hw]; exact c.rl
  · exact MemStackOr.trans_same c.w (MemStackOr.weaken (fun x ⟨g, hg, hx⟩ => by
      obtain rfl := List.mem_singleton.mp hg; exact Or.inr (Or.inl ⟨_, hmem, hx⟩)) hw)

/-- A write confined to one field of the `PortfolioHeader` span updates the `PortfolioHeader` record and frames the other three. -/
theorem Ctx.wH {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {H' : PortfolioHeader} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ PortfolioHeader.size.toNat) (hmem : sp ∈ PortfolioHeader.fieldSpans)
    (hr : PortfolioHeader.read s' p = H') (hw : StructMemWrites p [sp] s s') :
    Ctx s0 s' d m p lp D M H' L := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Dex.read_eq_of_structMemWrites f.vd f.vp (fit1 hfit) (f.dp) hw]; exact c.rd
  · rw [Market.read_eq_of_structMemWrites f.vm f.vp (fit1 hfit) (f.mp) hw]; exact c.rm
  · exact hr
  · rw [Leg.read_eq_of_structMemWrites f.vl f.vp (fit1 hfit) (spansDisjoint_symm f.pl) hw]; exact c.rl
  · exact MemStackOr.trans_same c.w (MemStackOr.weaken (fun x ⟨g, hg, hx⟩ => by
      obtain rfl := List.mem_singleton.mp hg; exact Or.inr (Or.inr (Or.inl ⟨_, hmem, hx⟩))) hw)

/-- A write confined to one field of the `Leg` span updates the `Leg` record and frames the other three. -/
theorem Ctx.wL {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {L' : Leg} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ Leg.size.toNat) (hmem : sp ∈ Leg.fieldSpans)
    (hr : Leg.read s' lp = L') (hw : StructMemWrites lp [sp] s s') :
    Ctx s0 s' d m p lp D M H L' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Dex.read_eq_of_structMemWrites f.vd f.vl (fit1 hfit) (f.dl) hw]; exact c.rd
  · rw [Market.read_eq_of_structMemWrites f.vm f.vl (fit1 hfit) (f.ml) hw]; exact c.rm
  · rw [PortfolioHeader.read_eq_of_structMemWrites f.vp f.vl (fit1 hfit) (f.pl) hw]; exact c.rh
  · exact hr
  · exact MemStackOr.trans_same c.w (MemStackOr.weaken (fun x ⟨g, hg, hx⟩ => by
      obtain rfl := List.mem_singleton.mp hg; exact Or.inr (Or.inr (Or.inr ⟨_, hmem, hx⟩))) hw)

/-! ### 2. Step macros (bind peeling + typed-record update) -/

set_option hygiene false

/-- Peel one `>>=`. -/
macro "bd" : tactic => `(tactic| obtain ⟨v, _, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h)
/-- Finish a `pure` tail. -/
macro "fin" : tactic => `(tactic| obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h)

/-- `D`-struct getter step. -/
macro "getD " L:ident : tactic => `(tactic| (bd; obtain ⟨hv, rfl⟩ := ($L _ _ _ _).mp hk; rw [c.rd] at hv; subst hv))
/-- `D`-struct setter step. -/
macro "setD " L:ident : tactic => `(tactic| (bd; obtain ⟨r, w⟩ := $L _ _ _ _ f.vd hk; rw [c.rd] at r; have c := c.wD f (by decide) (by decide) r w))
/-- `D`-struct checked `add_` step (keeps no-overflow facts). -/
macro "adD " L:ident : tactic => `(tactic| (bd; obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ f.vd hk; rw [c.rd] at r rv rn ro; have c := c.wD f (by decide) (by decide) r w))
/-- `D`-struct checked `sub_` step (keeps no-underflow facts). -/
macro "sbD " L:ident : tactic => `(tactic| (bd; obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ _ f.vd hk; rw [c.rd] at r rv rn ro; have c := c.wD f (by decide) (by decide) r w))

/-- `M`-struct getter step. -/
macro "getM " L:ident : tactic => `(tactic| (bd; obtain ⟨hv, rfl⟩ := ($L _ _ _ _).mp hk; rw [c.rm] at hv; subst hv))
/-- `M`-struct setter step. -/
macro "setM " L:ident : tactic => `(tactic| (bd; obtain ⟨r, w⟩ := $L _ _ _ _ f.vm hk; rw [c.rm] at r; have c := c.wM f (by decide) (by decide) r w))
/-- `M`-struct checked `add_` step (keeps no-overflow facts). -/
macro "adM " L:ident : tactic => `(tactic| (bd; obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ f.vm hk; rw [c.rm] at r rv rn ro; have c := c.wM f (by decide) (by decide) r w))
/-- `M`-struct checked `sub_` step (keeps no-underflow facts). -/
macro "sbM " L:ident : tactic => `(tactic| (bd; obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ _ f.vm hk; rw [c.rm] at r rv rn ro; have c := c.wM f (by decide) (by decide) r w))

/-- `H`-struct getter step. -/
macro "getH " L:ident : tactic => `(tactic| (bd; obtain ⟨hv, rfl⟩ := ($L _ _ _ _).mp hk; rw [c.rh] at hv; subst hv))
/-- `H`-struct setter step. -/
macro "setH " L:ident : tactic => `(tactic| (bd; obtain ⟨r, w⟩ := $L _ _ _ _ f.vp hk; rw [c.rh] at r; have c := c.wH f (by decide) (by decide) r w))
/-- `H`-struct checked `add_` step (keeps no-overflow facts). -/
macro "adH " L:ident : tactic => `(tactic| (bd; obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ f.vp hk; rw [c.rh] at r rv rn ro; have c := c.wH f (by decide) (by decide) r w))
/-- `H`-struct checked `sub_` step (keeps no-underflow facts). -/
macro "sbH " L:ident : tactic => `(tactic| (bd; obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ _ f.vp hk; rw [c.rh] at r rv rn ro; have c := c.wH f (by decide) (by decide) r w))

/-- `L`-struct getter step. -/
macro "getL " L:ident : tactic => `(tactic| (bd; obtain ⟨hv, rfl⟩ := ($L _ _ _ _).mp hk; rw [c.rl] at hv; subst hv))
/-- `L`-struct setter step. -/
macro "setL " L:ident : tactic => `(tactic| (bd; obtain ⟨r, w⟩ := $L _ _ _ _ f.vl hk; rw [c.rl] at r; have c := c.wL f (by decide) (by decide) r w))
/-- `L`-struct checked `add_` step (keeps no-overflow facts). -/
macro "adL " L:ident : tactic => `(tactic| (bd; obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ f.vl hk; rw [c.rl] at r rv rn ro; have c := c.wL f (by decide) (by decide) r w))
/-- `L`-struct checked `sub_` step (keeps no-underflow facts). -/
macro "sbL " L:ident : tactic => `(tactic| (bd; obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ _ f.vl hk; rw [c.rl] at r rv rn ro; have c := c.wL f (by decide) (by decide) r w))

set_option hygiene true

/-! ### 3. `UInt64` arithmetic bridges (for `omega`) -/

theorem u64_add_toNat {x y : UInt64} (h : x.toNat + y.toNat < 2 ^ 64) : (x + y).toNat = x.toNat + y.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem u64_sub_toNat {x y : UInt64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

theorem u64_pos_iff {x : UInt64} : x > 0 ↔ 0 < x.toNat := by
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; rfl

theorem u64_eq_zero_of_not_pos {x : UInt64} (h : ¬ x > 0) : x = 0 := by
  rw [u64_pos_iff] at h
  exact UInt64.toNat_inj.mp (by simp only [UInt64.toNat_zero]; omega)

/-- Unsigned minimum (spec-side name for the kernels' inline `if a < b then a else b`). -/
def minU (a b : UInt64) : UInt64 := if a < b then a else b

theorem minU_toNat (a b : UInt64) : (minU a b).toNat = min a.toNat b.toNat := by
  unfold minU
  by_cases h : a < b
  · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
  · simp only [h, ↓reduceIte]; have : ¬ a.toNat < b.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega

/-- Five-bucket DEX accounting: `C + I + R + F + B` (exact naturals). -/
def bucketSum (D : Dex) : Nat :=
  D.totalCapital.toNat + D.totalInsurance.toNat + D.totalResidual.toNat + D.totalRewards.toNat + D.totalBuffer.toNat

/-- `C + I + R + F + B = V`. -/
def Cons5 (D : Dex) : Prop := bucketSum D = D.vaultBalance.toNat

/-! ### 4. Stack-only steps (`mulDiv64` & friends) and portfolio-level framing -/

theorem memStackOr_false_of_stack {s s' : SvmState}
    (h : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    MemStackOr s s' (fun _ => False) :=
  fun x hx => h x (fun hlt => hx (Or.inl hlt))

/-- A step that only touches the stack leaves every typed record unchanged. -/
theorem Ctx.stackOnly {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) (hs : MemStackOr s s' (fun _ => False)) :
    Ctx s0 s' d m p lp D M H L :=
  ⟨by rw [Dex.read_eq_of_memStackOr f.vd hs (fun _ _ h => h)]; exact c.rd,
   by rw [Market.read_eq_of_memStackOr f.vm hs (fun _ _ h => h)]; exact c.rm,
   by rw [PortfolioHeader.read_eq_of_memStackOr f.vp hs (fun _ _ h => h)]; exact c.rh,
   by rw [Leg.read_eq_of_memStackOr f.vl hs (fun _ _ h => h)]; exact c.rl,
   MemStackOr.trans_same c.w (MemStackOr.weaken (fun _ h => False.elim h) hs)⟩

theorem inFieldSpans_inSpan {base sz : UInt64} {fs : List FieldSpan} (hv : SpanValid base sz)
    (hfit : ∀ g ∈ fs, g.off.toNat + g.size.toNat ≤ sz.toNat) {x : UInt64} (h : inFieldSpans base fs x) :
    inSpan base sz x := by
  obtain ⟨g, hg, hx⟩ := h
  have hf := hfit g hg
  have hnw : (base + g.off).toNat = base.toNat + g.off.toNat := u64_add_toNat_noWrap (by have := hv.2; omega)
  unfold inFieldSpan inSpan at hx
  rw [hnw] at hx
  unfold inSpan; omega

theorem c_max : MAX_LEGS.toNat = 8 := rfl
theorem c_leg : Leg.size.toNat = 104 := rfl
theorem c_hdr : PortfolioHeader.size.toNat = 144 := rfl
theorem c_dex : Dex.size.toNat = 136 := rfl
theorem c_mkt : Market.size.toNat = 464 := rfl
theorem c_pfl : PflOff.size.toNat = 976 := rfl

/-- Bring the layout constants into scope for `omega`. -/
macro "consts" : tactic => `(tactic| (have := c_max; have := c_leg; have := c_hdr; have := c_dex; have := c_mkt; have := c_pfl))

/-- Portfolio-level frame: `Dex`, `Market` and the whole 976-byte portfolio account are pairwise disjoint. -/
structure PFrame (d m p : Ptr) : Prop where
  vd : SpanValid d Dex.size
  vm : SpanValid m Market.size
  vp : SpanValid p PflOff.size
  dm : spansDisjoint d Dex.size m Market.size
  dp : spansDisjoint d Dex.size p PflOff.size
  mp : spansDisjoint m Market.size p PflOff.size

theorem PFrame.arr {d m p : Ptr} (pf : PFrame d m p) :
    ArraySlotFrame p PortfolioHeader.size Leg.size MAX_LEGS :=
  ⟨pf.vp.1, by have := pf.vp.2; simp only [c_max, c_leg, c_hdr, c_pfl] at *; omega⟩

theorem legPtrAt_eq (p i : UInt64) : legPtrAt p i = arraySlotPtr p PortfolioHeader.size Leg.size i := rfl

theorem legPtrAt_toNat {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) :
    (legPtrAt p i).toNat = p.toNat + 144 + i.toNat * 104 := by
  consts
  rw [legPtrAt_eq, pf.arr.slotPtr_toNat (by omega)]; simp only [c_hdr, c_leg]

theorem PFrame.leg {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) :
    Frame d m p (legPtrAt p i) := by
  consts
  have hLt := legPtrAt_toNat pf hi
  have hVl : SpanValid (legPtrAt p i) Leg.size := by
    rw [legPtrAt_eq]; exact pf.arr.arraySlot_spanValid (by omega)
  have hPl : spansDisjoint p PortfolioHeader.size (legPtrAt p i) Leg.size := by
    rw [legPtrAt_eq]; exact pf.arr.arraySlot_disj_hdr (by omega)
  have hvp := pf.vp.2
  refine ⟨pf.vd, pf.vm, ⟨pf.vp.1, by omega⟩, hVl, pf.dm, ?_, ?_, ?_, ?_, hPl⟩
  · have := pf.dp; unfold spansDisjoint at *; omega
  · have := pf.dp; unfold spansDisjoint at *; omega
  · have := pf.mp; unfold spansDisjoint at *; omega
  · have := pf.mp; unfold spansDisjoint at *; omega

theorem legs_disj {d m p : Ptr} (pf : PFrame d m p) {i j : UInt64} (hi : i.toNat < 8) (hj : j.toNat < 8)
    (hne : i ≠ j) : spansDisjoint (legPtrAt p i) Leg.size (legPtrAt p j) Leg.size := by
  consts
  rw [legPtrAt_eq, legPtrAt_eq]
  exact pf.arr.arraySlot_disj_other (by omega) (by omega) hne

/-- Every leg slot `j ≠ i` is untouched by any `Ctx`-tracked change (anchor `s0` to `s`). -/
theorem Ctx.other_leg {s0 s : SvmState} {d m p : Ptr} {i j : UInt64} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (pf : PFrame d m p) (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) :
    Leg.read s (legPtrAt p j) = Leg.read s0 (legPtrAt p j) := by
  have fj := pf.leg hj
  have fi := pf.leg hi
  have hdj := legs_disj pf hj hi (Ne.symm hne)
  refine Leg.read_eq_of_memStackOr fj.vl c.w ?_
  intro x hx hW
  rcases hW with h | h | h | h
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.dl) (inFieldSpans_inSpan fj.vd (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.ml) (inFieldSpans_inSpan fj.vm (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.pl) (inFieldSpans_inSpan fj.vp (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint hdj (inFieldSpans_inSpan fi.vl (by decide) h) hx


end

section


open LeanSVM LeanSVM.Verify LeanSVM.Math Percolator Percolator.Core.Kernels

/-! ### Waterfall accounting -/

theorem creditTail_spec {s0 s s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (toR : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : (if toR > 0 then (do
            let _ ← Market.add_realizedPool m toR
            let _ ← Dex.add_totalResidual d toR
            pure ()) else pure () : SolanaM Unit) s = .ok () s') :
    Ctx s0 s' d m p lp { D with totalResidual := D.totalResidual + toR }
      { M with realizedPool := M.realizedPool + toR } H L ∧
    D.totalResidual.toNat + toR.toNat < 2 ^ 64 ∧ M.realizedPool.toNat + toR.toNat < 2 ^ 64 := by
  by_cases hq : toR > 0
  · simp only [hq, ↓reduceIte] at h
    adM Market.read_after_add_realizedPool
    adD Dex.read_after_add_totalResidual
    fin
    exact ⟨c, by omega, by omega⟩
  · simp only [hq, ↓reduceIte] at h
    fin
    have hz := u64_eq_zero_of_not_pos hq
    subst hz
    have h1 := D.totalResidual.toNat_lt; have h2 := M.realizedPool.toNat_lt
    exact ⟨by simpa using c, by simpa using h1, by simpa using h2⟩

theorem creditMarketFromLoser_spec {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L)
    (h : creditMarketFromLoser d m capDeb s = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧
      D' = { D with totalInsurance := D.totalInsurance + minU capDeb M.insFronted,
                    totalResidual := D.totalResidual + (capDeb - minU capDeb M.insFronted) } ∧
      M' = { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                    insurance := M.insurance + minU capDeb M.insFronted,
                    cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                    realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } ∧
      (minU capDeb M.insFronted).toNat = min capDeb.toNat M.insFronted.toNat ∧
      D'.totalInsurance.toNat + D'.totalResidual.toNat =
        D.totalInsurance.toNat + D.totalResidual.toNat + capDeb.toNat := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold creditMarketFromLoser at h
  getM Market.get_insFronted_ok_iff
  dsimp only at h
  have hmin := minU_toNat capDeb M.insFronted
  simp only [minU] at hmin ⊢
  generalize (if capDeb < M.insFronted then capDeb else M.insFronted) = repay at h hmin ⊢
  by_cases hp : repay > 0
  · simp only [hp, ↓reduceIte] at h
    sbM Market.read_after_sub_insFronted
    adM Market.read_after_add_insurance
    adD Dex.read_after_add_totalInsurance
    getM Market.get_cumRepaid_ok_iff
    setM Market.read_after_set_cumRepaid
    obtain ⟨c, hn1, hn2⟩ := creditTail_spec f (capDeb - repay) c h
    refine ⟨_, _, c, rfl, rfl, hmin, ?_⟩
    dsimp only at hn1 hn2 ⊢
    have hs := u64_sub_toNat (x := capDeb) (y := repay) (by omega)
    rw [u64_add_toNat (by omega), u64_add_toNat (by omega)]; omega
  · simp only [hp, ↓reduceIte] at h
    have hz := u64_eq_zero_of_not_pos hp
    subst hz
    obtain ⟨c, hn1, hn2⟩ := creditTail_spec f (capDeb - 0) c h
    refine ⟨_, _, c, by simp, by simp, hmin, ?_⟩
    dsimp only at hn1 hn2 ⊢
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hs := u64_sub_toNat (x := capDeb) (y := 0) (by omega)
    rw [u64_add_toNat (by omega)]; omega


end

section


open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels

/-! ### `mulHi64` -/

theorem mulHi64_spec (a b : UInt64) : (mulHi64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have hm : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
  have hAnd : ∀ x : UInt64, (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
    intro x; rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hShr : ∀ x : UInt64, (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
    intro x; rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hA := a.toNat_lt; have hB := b.toNat_lt
  have hAl : (a &&& 0xFFFFFFFF).toNat = a.toNat % 2 ^ 32 := hAnd a
  have hBl : (b &&& 0xFFFFFFFF).toNat = b.toNat % 2 ^ 32 := hAnd b
  have hAh : (a >>> 32).toNat = a.toNat / 2 ^ 32 := hShr a
  have hBh : (b >>> 32).toNat = b.toNat / 2 ^ 32 := hShr b
  have hAlt : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hBlt : b.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hAht : a.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have hBht : b.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  -- limb products (no wrap)
  have hp : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y < 2 ^ 64 := by
    intro x y hx hy
    calc x * y < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 64 := by decide
  have hP0 := hp _ _ hAlt hBlt
  have hP1 := hp _ _ hAlt hBht
  have hP2 := hp _ _ hAht hBlt
  have hP3 := hp _ _ hAht hBht
  unfold mulHi64
  simp only [UInt64.toNat_add, UInt64.toNat_mul, hAnd, hShr]
  -- abstract
  generalize hl : a.toNat % 2 ^ 32 = al at *
  generalize hh : a.toNat / 2 ^ 32 = ah at *
  generalize hl' : b.toNat % 2 ^ 32 = bl at *
  generalize hh' : b.toNat / 2 ^ 32 = bh at *
  have hAe : a.toNat = ah * 2 ^ 32 + al := by omega
  have hBe : b.toNat = bh * 2 ^ 32 + bl := by omega
  rw [Nat.mod_eq_of_lt hP0, Nat.mod_eq_of_lt hP1, Nat.mod_eq_of_lt hP2, Nat.mod_eq_of_lt hP3]
  have hprod : a.toNat * b.toNat = (ah * bh) * 2 ^ 64 + (ah * bl + al * bh) * 2 ^ 32 + al * bl := by
    have h64 : (2:Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [hAe, hBe, h64]
    generalize (2:Nat) ^ 32 = X
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
    omega
  have hlt : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hA hB
  rw [hprod] at hlt
  rw [hprod]
  generalize ah * bh = p3 at *
  generalize ah * bl = p2 at *
  generalize al * bh = p1 at *
  generalize al * bl = p0 at *
  have m1 : (p3 + p1 / 2 ^ 32) % 2 ^ 64 = p3 + p1 / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  have m2 : (p3 + p1 / 2 ^ 32 + p2 / 2 ^ 32) % 2 ^ 64 = p3 + p1 / 2 ^ 32 + p2 / 2 ^ 32 :=
    Nat.mod_eq_of_lt (by omega)
  have m3 : (p0 / 2 ^ 32 + p1 % 2 ^ 32) % 2 ^ 64 = p0 / 2 ^ 32 + p1 % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  have m4 : (p0 / 2 ^ 32 + p1 % 2 ^ 32 + p2 % 2 ^ 32) % 2 ^ 64 = p0 / 2 ^ 32 + p1 % 2 ^ 32 + p2 % 2 ^ 32 :=
    Nat.mod_eq_of_lt (by omega)
  rw [m1, m2, m3, m4]
  have m5 : (p3 + p1 / 2 ^ 32 + p2 / 2 ^ 32 + (p0 / 2 ^ 32 + p1 % 2 ^ 32 + p2 % 2 ^ 32) / 2 ^ 32) % 2 ^ 64 =
      p3 + p1 / 2 ^ 32 + p2 / 2 ^ 32 + (p0 / 2 ^ 32 + p1 % 2 ^ 32 + p2 % 2 ^ 32) / 2 ^ 32 :=
    Nat.mod_eq_of_lt (by omega)
  rw [m5]
  omega

/-! ### Stack-only step bookkeeping -/

/-- A step that spends at most `k` stack bytes and writes only stack memory (and keeps the slot). -/
def StepOK (s s' : SvmState) (k : Nat) : Prop :=
  StackStep s s' k ∧ MemStackOr s s' (fun _ => False) ∧ s'.slot = s.slot

theorem StepOK.refl (s : SvmState) (k : Nat) : StepOK s s k :=
  ⟨StackStep.refl s k, MemStackOr.refl _ _, rfl⟩

theorem StepOK.trans {s1 s2 s3 : SvmState} {k1 k2 : Nat} (h1 : StepOK s1 s2 k1) (h2 : StepOK s2 s3 k2) :
    StepOK s1 s3 (k1 + k2) :=
  ⟨h1.1.trans h2.1, MemStackOr.trans_same h1.2.1 h2.2.1, h2.2.2.trans h1.2.2⟩

theorem StepOK.mono {s s' : SvmState} {k1 k2 : Nat} (h : StepOK s s' k1) (hle : k1 ≤ k2) : StepOK s s' k2 :=
  ⟨⟨by have := h.1.1; omega, h.1.2⟩, h.2⟩

theorem StepOK.ofStack {s s' : SvmState} {k : Nat} (h1 : StackStep s s' k)
    (h2 : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) (h3 : s'.slot = s.slot) :
    StepOK s s' k := ⟨h1, memStackOr_false_of_stack h2, h3⟩

theorem mulDiv64_step {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64 a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧ StepOK s s' 8 := by
  obtain ⟨h1, h2, -, -, h5, h6, -, h8⟩ := mulDiv64_full_spec a b d q s s' hSp h
  exact ⟨h1, h2, StepOK.ofStack h5 h6 h8⟩

theorem mulDiv64Ceil_step {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ StepOK s s' 8 := by
  obtain ⟨h1, h2, -, -, -, h6, h7, -, h9⟩ := mulDiv64Ceil_full_spec a b d q s s' hSp h
  exact ⟨h1, h2, StepOK.ofStack h6 h7 h9⟩

/-! ### Saturating multiply-divide -/

theorem mulHi_ge {a b d : UInt64} (hd : 0 < d.toNat) (h : d ≤ mulHi64 a b) :
    2 ^ 64 ≤ a.toNat * b.toNat / d.toNat := by
  have h1 := UInt64.le_iff_toNat_le.mp h
  rw [mulHi64_spec] at h1
  rw [Nat.le_div_iff_mul_le hd]
  have := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 64)).mp h1
  rw [Nat.mul_comm]; exact this

theorem mulHi_lt {a b d : UInt64} (h : mulHi64 a b < d) : a.toNat * b.toNat / d.toNat < 2 ^ 64 := by
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  rw [mulHi64_spec] at h1
  have hd : 0 < d.toNat := by omega
  rw [Nat.div_lt_iff_lt_mul hd]
  have := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mp h1
  rw [Nat.mul_comm (2 ^ 64)]; exact this

theorem mulDiv64Sat_spec {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat) (hSp : StackRoom s 8)
    (h : mulDiv64Sat a b d s = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) (a.toNat * b.toNat / d.toNat) ∧ StepOK s s' 8 := by
  unfold mulDiv64Sat at h
  by_cases hc : mulHi64 a b ≥ d
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have := mulHi_ge hd hc
    exact ⟨by have e : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
              omega, StepOK.refl _ _⟩
  · simp only [hc, ↓reduceIte] at h
    have hlt := mulHi_lt (by simpa using hc)
    obtain ⟨-, hq, hs⟩ := mulDiv64_step hSp h
    exact ⟨by omega, hs⟩

theorem ceilNat_eq (N d : Nat) (hd : 0 < d) :
    (N + d - 1) / d = if N % d = 0 then N / d else N / d + 1 := by
  by_cases h : N % d = 0
  · simp only [h, ↓reduceIte]; exact ceilDiv_eq_floor_of_dvd hd h
  · simp only [h, ↓reduceIte]; exact ceilDiv_eq_floor_add_one_of_mod_pos hd h

theorem u64_lt_of_or_le {a b : UInt64} (h : (a ||| b) ≤ 0xFFFFFFFF) : a.toNat < 2 ^ 32 ∧ b.toNat < 2 ^ 32 := by
  have h1 := UInt64.le_iff_toNat_le.mp h
  rw [UInt64.toNat_or] at h1
  have e : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
  have := @Nat.left_le_or a.toNat b.toNat
  have := @Nat.right_le_or a.toNat b.toNat
  omega

theorem mulDiv64CeilSat_spec {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat) (hSp : StackRoom s 8)
    (h : mulDiv64CeilSat a b d s = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) ∧ StepOK s s' 8 := by
  have eM : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hceil : a.toNat * b.toNat / d.toNat ≤ (a.toNat * b.toNat + d.toNat - 1) / d.toNat :=
    Nat.div_le_div_right (by omega)
  unfold mulDiv64CeilSat at h
  by_cases hc : mulHi64 a b ≥ d
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have := mulHi_ge hd hc
    exact ⟨by omega, StepOK.refl _ _⟩
  · simp only [hc, ↓reduceIte] at h
    have hlt := mulHi_lt (by simpa using hc)
    obtain ⟨qq, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨-, hq, hs⟩ := mulDiv64_step hSp h1
    by_cases hm : (qq == 0xFFFFFFFFFFFFFFFF) = true
    · simp only [hm, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      have := beq_iff_eq.mp hm
      rw [this] at hq
      exact ⟨by omega, hs⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      have hne : qq ≠ 0xFFFFFFFFFFFFFFFF := fun e => hm (by simp [e])
      have hne' : qq.toNat ≠ 2 ^ 64 - 1 := fun e => hne (UInt64.toNat_inj.mp (by rw [e, eM]))
      have hq1 : (qq + 1).toNat = qq.toNat + 1 := u64_add_toNat (by have : (1 : UInt64).toNat = 1 := rfl; omega)
      have hce := ceilNat_eq (a.toNat * b.toNat) d.toNat hd
      by_cases hf : (a ||| b) ≤ 0xFFFFFFFF
      · simp only [hf, ↓reduceIte] at h
        obtain ⟨ha, hb⟩ := u64_lt_of_or_le hf
        have hab : (a * b).toNat = a.toNat * b.toNat := by
          rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt
          calc a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' ha hb
            _ = 2 ^ 64 := by decide
        have hmod : ((a * b) % d).toNat = a.toNat * b.toNat % d.toNat := by rw [UInt64.toNat_mod, hab]
        by_cases hz : ((a * b) % d == 0) = true
        · simp only [hz, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
          have h0 : a.toNat * b.toNat % d.toNat = 0 := by
            have := beq_iff_eq.mp hz
            have h2 := congrArg UInt64.toNat this
            rw [hmod] at h2; exact h2
          refine ⟨?_, hs⟩; rw [hce]; simp only [h0, ↓reduceIte]; omega
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
          have h0 : ¬ a.toNat * b.toNat % d.toNat = 0 := by
            intro h0; apply hz
            apply beq_iff_eq.mpr; apply UInt64.toNat_inj.mp; rw [hmod, h0]; rfl
          refine ⟨?_, hs⟩; rw [hce]; simp only [h0, ↓reduceIte]; omega
      · simp only [hf, ↓reduceIte] at h
        have hqd : (qq * d).toNat = qq.toNat * d.toNat % 2 ^ 64 := UInt64.toNat_mul qq d
        have hab : (a * b).toNat = a.toNat * b.toNat % 2 ^ 64 := UInt64.toNat_mul a b
        have hdiv := Nat.div_add_mod (a.toNat * b.toNat) d.toNat
        have hmodlt := Nat.mod_lt (a.toNat * b.toNat) hd
        have hdlt := d.toNat_lt
        by_cases hz : (qq * d == a * b) = true
        · simp only [hz, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
          have h2 := congrArg UInt64.toNat (beq_iff_eq.mp hz)
          rw [hqd, hab] at h2
          have h0 : a.toNat * b.toNat % d.toNat = 0 := by
            rw [hq] at h2
            rw [Nat.mul_comm (a.toNat * b.toNat / d.toNat)] at h2
            omega
          refine ⟨?_, hs⟩; rw [hce]; simp only [h0, ↓reduceIte]; omega
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
          have h0 : ¬ a.toNat * b.toNat % d.toNat = 0 := by
            intro h0; apply hz
            apply beq_iff_eq.mpr; apply UInt64.toNat_inj.mp; rw [hqd, hab, hq]
            rw [Nat.mul_comm (a.toNat * b.toNat / d.toNat)]
            congr 1; omega
          refine ⟨?_, hs⟩; rw [hce]; simp only [h0, ↓reduceIte]; omega

/-! ### Margin requirement -/

theorem c_pos_scale : POS_SCALE.toNat = 1000000 := rfl
theorem c_bps_den : BPS_DEN.toNat = 10000 := rfl
theorem c_adl_one : ADL_ONE.toNat = 1000000000 := rfl

/-- `⌈⌈eff·mark / POS_SCALE⌉ · bps / BPS_DEN⌉` over the naturals (`0` for `eff = 0`). -/
def marginReqNat (eff mark bps : Nat) : Nat :=
  if eff = 0 then 0 else
    (((eff * mark + 1000000 - 1) / 1000000) * bps + 10000 - 1) / 10000

theorem computeMarginReq_spec {eff mark bps r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : computeMarginReq eff mark bps s = .ok r s') :
    r.toNat = marginReqNat eff.toNat mark.toNat bps.toNat ∧ StepOK s s' 16 := by
  unfold computeMarginReq at h
  by_cases he : (eff == 0) = true
  · simp only [he, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have : eff = 0 := beq_iff_eq.mp he
    subst this
    exact ⟨by simp [marginReqNat], StepOK.refl _ _⟩
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    have hne : eff.toNat ≠ 0 := fun e => he (by simp [UInt64.toNat_inj.mp (by rw [e]; rfl : eff.toNat = (0 : UInt64).toNat)])
    obtain ⟨q1, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨-, hq1, hs1⟩ := mulDiv64Ceil_step (hSp.mono (by omega)) h1
    have hSp2 : StackRoom s1 8 := StackStep.room_after (need := 8) (k := 8) hSp hs1.1
    obtain ⟨-, hq2, hs2⟩ := mulDiv64Ceil_step hSp2 h2
    refine ⟨?_, hs1.trans hs2⟩
    rw [hq2, hq1, c_pos_scale, c_bps_den]
    simp only [marginReqNat, hne, ↓reduceIte]

/-- `max floor (marginReqNat …)` (`0` for `eff = 0`). -/
def marginFloorNat (eff mark bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max floor (marginReqNat eff mark bps)

theorem computeMarginWithFloor_spec {eff mark bps floor r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : computeMarginWithFloor eff mark bps floor s = .ok r s') :
    r.toNat = marginFloorNat eff.toNat mark.toNat bps.toNat floor.toNat ∧ StepOK s s' 16 := by
  unfold computeMarginWithFloor at h
  by_cases he : (eff == 0) = true
  · simp only [he, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have : eff = 0 := beq_iff_eq.mp he
    subst this
    exact ⟨by simp [marginFloorNat], StepOK.refl _ _⟩
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    have hne : eff.toNat ≠ 0 := fun e => he (by simp [UInt64.toNat_inj.mp (by rw [e]; rfl : eff.toNat = (0 : UInt64).toNat)])
    obtain ⟨q, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hq, hs⟩ := computeMarginReq_spec hSp h1
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h2
    refine ⟨?_, hs⟩
    simp only [marginFloorNat, hne, ↓reduceIte]
    by_cases hl : q < floor
    · have := UInt64.lt_iff_toNat_lt.mp hl
      simp only [hl, ↓reduceIte]; omega
    · have : ¬ q.toNat < floor.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
      simp only [hl, ↓reduceIte]; omega

/-- Post-ADL 5-move keeper rounding cushion in `Nat`. -/
def adlDustNat (eff oi raw : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi ∨ eff = 0 then 0 else (eff - 1) / 2_000_000 + 1

/-- `max floor (marginReqNat … + adlDustNat …)` (`0` for `eff = 0`). -/
def marginAdlFloorNat (eff oi raw mark bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max floor (marginReqNat eff mark bps + adlDustNat eff oi raw)

theorem adlDustMargin_toNat (eff oi raw : UInt64) :
    (adlDustMargin eff oi raw).toNat = adlDustNat eff.toNat oi.toNat raw.toNat := by
  unfold adlDustMargin adlDustNat
  by_cases hc : (raw == 0 || oi >= raw || eff == 0) = true
  · simp only [hc, ↓reduceIte]
    have hc' : raw.toNat = 0 ∨ raw.toNat ≤ oi.toNat ∨ eff.toNat = 0 := by
      rcases Bool.or_eq_true_iff.mp hc with h1 | h3
      · rcases Bool.or_eq_true_iff.mp h1 with h1a | h1b
        · left; have := beq_iff_eq.mp h1a; subst this; rfl
        · right; left; exact UInt64.le_iff_toNat_le.mp (by simpa using h1b)
      · right; right; have := beq_iff_eq.mp h3; subst this; rfl
    simp [hc']
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hc' : ¬ (raw.toNat = 0 ∨ raw.toNat ≤ oi.toNat ∨ eff.toNat = 0) := by
      intro hh; apply hc
      rcases hh with h0 | hle | he0
      · have : raw = 0 := UInt64.toNat_inj.mp (by rw [h0]; rfl); simp [this]
      · have : oi >= raw := UInt64.le_iff_toNat_le.mpr hle; simp [this]
      · have : eff = 0 := UInt64.toNat_inj.mp (by rw [he0]; rfl); simp [this]
    simp only [hc', ↓reduceIte]
    have hePos : 1 ≤ eff.toNat := by omega
    have hsub : (eff - 1).toNat = eff.toNat - 1 := u64_sub_toNat hePos
    have h2m : (2_000_000 : UInt64).toNat = 2_000_000 := rfl
    have hdiv : ((eff - 1) / 2_000_000).toNat = (eff.toNat - 1) / 2_000_000 := by
      rw [UInt64.toNat_div, hsub, h2m]
    have hlt : eff.toNat < 2 ^ 64 := eff.toNat_lt
    have hno : ((eff - 1) / 2_000_000).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
      rw [hdiv]; have : (1 : UInt64).toNat = 1 := rfl; omega
    rw [u64_add_toNat hno, hdiv]; rfl

theorem computeMarginWithAdlFloor_spec {eff oi raw mark bps floor r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16)
    (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') :
    r.toNat = marginAdlFloorNat eff.toNat oi.toNat raw.toNat mark.toNat bps.toNat floor.toNat ∧
    StepOK s s' 16 := by
  unfold computeMarginWithAdlFloor at h
  by_cases he : (eff == 0) = true
  · simp only [he, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have : eff = 0 := beq_iff_eq.mp he
    subst this
    exact ⟨by simp [marginAdlFloorNat], StepOK.refl _ _⟩
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    have hne : eff.toNat ≠ 0 := fun e => he (by simp [UInt64.toNat_inj.mp (by rw [e]; rfl : eff.toNat = (0 : UInt64).toNat)])
    obtain ⟨q0, s1, h1, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hq0, hs⟩ := computeMarginReq_spec hSp h1
    obtain ⟨q, s2, hadd, h2⟩ := (bind_ok_iff _ _ _ _ _).mp hb
    obtain ⟨_, _, hq, rfl⟩ := MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hadd
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h2
    refine ⟨?_, hs⟩
    simp only [marginAdlFloorNat, hne, ↓reduceIte]
    rw [hq0, adlDustMargin_toNat] at hq
    by_cases hl : q < floor
    · have := UInt64.lt_iff_toNat_lt.mp hl
      simp only [hl, ↓reduceIte]; omega
    · have : ¬ q.toNat < floor.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
      simp only [hl, ↓reduceIte]; omega

/-! ### ADL / proportional-reduction helpers -/

theorem deriveAdlU64_spec {oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : deriveAdlU64 oi raw s = .ok r s') :
    r.toNat = (if raw = 0 ∨ raw ≤ oi then 1000000000 else 1000000000 * oi.toNat / raw.toNat) ∧
    r.toNat ≤ 1000000000 ∧ StepOK s s' 8 := by
  unfold deriveAdlU64 at h
  by_cases hc : (raw == 0 || oi >= raw) = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have hc' : raw = 0 ∨ raw ≤ oi := by simpa using hc
    refine ⟨by simp only [hc', ↓reduceIte]; rfl, by decide, StepOK.refl _ _⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have hc' : ¬ (raw = 0 ∨ raw ≤ oi) := by simpa using hc
    obtain ⟨hd, hq, hs⟩ := mulDiv64_step hSp h
    have hlt : oi.toNat < raw.toNat := by
      have h2 : ¬ raw ≤ oi := fun x => hc' (Or.inr x)
      exact Nat.lt_of_not_le (fun hn => h2 (UInt64.le_iff_toNat_le.mpr hn))
    refine ⟨by simp only [hc', ↓reduceIte]; rw [hq, c_adl_one], ?_, hs⟩
    rw [hq, c_adl_one]
    have hm := Nat.mul_le_mul_left 1000000000 (Nat.le_of_lt hlt)
    have : 1000000000 * oi.toNat / raw.toNat < 1000000000 + 1 :=
      (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.add_mul]; omega)
    omega

/-- Spec-side ceiling-then-clamp used by the proportional reducers. -/
def propClampNat (q a b rLeg : Nat) : Nat := min (max 1 ((q * a + b - 1) / b)) rLeg

theorem proportionalRawRedU64_spec {qty rawLeg rawSide oiSide r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : proportionalRawRedU64 qty rawLeg rawSide oiSide s = .ok r s') :
    r.toNat = (if oiSide = 0 ∨ rawSide = 0 then rawLeg.toNat
      else if oiSide = rawSide then min qty.toNat rawLeg.toNat
      else propClampNat qty.toNat rawSide.toNat oiSide.toNat rawLeg.toNat) ∧ StepOK s s' 8 := by
  unfold proportionalRawRedU64 at h
  by_cases h1 : oiSide = 0 ∨ rawSide = 0
  · simp only [h1, Bool.or_eq_true, beq_iff_eq, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨by simp only [h1, ↓reduceIte], StepOK.refl _ _⟩
  · simp only [h1, Bool.or_eq_true, beq_iff_eq, ↓reduceIte] at h
    by_cases h2 : oiSide = rawSide
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      refine ⟨?_, StepOK.refl _ _⟩
      simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
      by_cases hl : qty < rawLeg
      · have := UInt64.lt_iff_toNat_lt.mp hl; simp only [hl, ↓reduceIte]; omega
      · have : ¬ qty.toNat < rawLeg.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
        simp only [hl, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨c, s1, hc, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hq, hs⟩ := mulDiv64Ceil_step hSp hc
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      refine ⟨?_, hs⟩
      simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte, propClampNat]
      by_cases hz : c = 0
      · have hz' : c.toNat = 0 := by rw [hz]; rfl
        simp only [hz, ↓reduceIte]
        by_cases hl : (1 : UInt64) < rawLeg
        · have := UInt64.lt_iff_toNat_lt.mp hl; have h1' : (1 : UInt64).toNat = 1 := rfl
          simp only [hl, ↓reduceIte]; omega
        · have : ¬ (1 : UInt64).toNat < rawLeg.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
          have h1' : (1 : UInt64).toNat = 1 := rfl
          simp only [hl, ↓reduceIte]; omega
      · have hz' : c.toNat ≠ 0 := fun e => hz (UInt64.toNat_inj.mp (by rw [e]; rfl))
        simp only [hz, ↓reduceIte]
        by_cases hl : c < rawLeg
        · have := UInt64.lt_iff_toNat_lt.mp hl
          simp only [hl, ↓reduceIte]; omega
        · have : ¬ c.toNat < rawLeg.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
          simp only [hl, ↓reduceIte]; omega

theorem proportionalOiForRawU64_spec {rawClose oiSide rawSide r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : proportionalOiForRawU64 rawClose oiSide rawSide s = .ok r s') :
    r.toNat = (if oiSide = 0 ∨ rawSide = 0 then 0
      else if oiSide = rawSide then min rawClose.toNat oiSide.toNat
      else propClampNat rawClose.toNat oiSide.toNat rawSide.toNat oiSide.toNat) ∧ StepOK s s' 8 := by
  unfold proportionalOiForRawU64 at h
  by_cases h1 : oiSide = 0 ∨ rawSide = 0
  · simp only [h1, Bool.or_eq_true, beq_iff_eq, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨by simp only [h1, ↓reduceIte]; rfl, StepOK.refl _ _⟩
  · simp only [h1, Bool.or_eq_true, beq_iff_eq, ↓reduceIte] at h
    by_cases h2 : oiSide = rawSide
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      refine ⟨?_, StepOK.refl _ _⟩
      simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
      by_cases hl : rawClose < rawSide
      · have := UInt64.lt_iff_toNat_lt.mp hl; simp only [hl, ↓reduceIte]; omega
      · have : ¬ rawClose.toNat < rawSide.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
        simp only [hl, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨c, s1, hc, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hq, hs⟩ := mulDiv64Ceil_step hSp hc
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      refine ⟨?_, hs⟩
      simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte, propClampNat]
      by_cases hz : c = 0
      · have hz' : c.toNat = 0 := by rw [hz]; rfl
        simp only [hz, ↓reduceIte]
        by_cases hl : (1 : UInt64) < oiSide
        · have := UInt64.lt_iff_toNat_lt.mp hl; have h1' : (1 : UInt64).toNat = 1 := rfl
          simp only [hl, ↓reduceIte]; omega
        · have : ¬ (1 : UInt64).toNat < oiSide.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
          have h1' : (1 : UInt64).toNat = 1 := rfl
          simp only [hl, ↓reduceIte]; omega
      · have hz' : c.toNat ≠ 0 := fun e => hz (UInt64.toNat_inj.mp (by rw [e]; rfl))
        simp only [hz, ↓reduceIte]
        by_cases hl : c < oiSide
        · have := UInt64.lt_iff_toNat_lt.mp hl
          simp only [hl, ↓reduceIte]; omega
        · have : ¬ c.toNat < oiSide.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
          simp only [hl, ↓reduceIte]; omega

theorem postAdlRawAddU64_spec {qty oiSide rawSide r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : postAdlRawAddU64 qty oiSide rawSide s = .ok r s') :
    r.toNat = (if rawSide = 0 then qty.toNat else if oiSide = rawSide then qty.toNat
      else max qty.toNat (qty.toNat * rawSide.toNat / oiSide.toNat)) ∧
    (rawSide ≠ 0 → 0 < oiSide.toNat ∧ oiSide.toNat ≤ rawSide.toNat) ∧ StepOK s s' 8 := by
  unfold postAdlRawAddU64 at h
  by_cases h0 : rawSide = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨by simp only [h0, ↓reduceIte], fun hn => absurd h0 hn, StepOK.refl _ _⟩
  · have h0' : (rawSide == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨u1, s1, hr1, hA⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hpos, hs1⟩ := (require_ok_iff _ _ _ _ _).mp hr1
    subst hs1
    have hpos' : 0 < oiSide.toNat := u64_pos_iff.mp (by simpa using hpos)
    by_cases h2 : oiSide = rawSide
    · subst h2
      simp only [beq_self_eq_true, ↓reduceIte] at hA
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hA
      exact ⟨by simp only [h0, ↓reduceIte], fun _ => ⟨hpos', Nat.le_refl _⟩, StepOK.refl _ _⟩
    · have h2' : (oiSide == rawSide) = false := by simpa using h2
      simp only [h2', Bool.false_eq_true, ↓reduceIte] at hA
      obtain ⟨u2, s2, hr2, hB⟩ := (bind_ok_iff _ _ _ _ _).mp hA
      obtain ⟨hlt, hs2⟩ := (require_ok_iff _ _ _ _ _).mp hr2
      subst hs2
      have hlt' : oiSide.toNat < rawSide.toNat := UInt64.lt_iff_toNat_lt.mp (by simpa using hlt)
      obtain ⟨r0, s3, h3, hC⟩ := (bind_ok_iff _ _ _ _ _).mp hB
      obtain ⟨-, hq, hs⟩ := mulDiv64_step hSp h3
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hC
      refine ⟨?_, fun _ => ⟨hpos', Nat.le_of_lt hlt'⟩, hs⟩
      simp only [h0, h2, ↓reduceIte]
      by_cases hl : r0 < qty
      · have := UInt64.lt_iff_toNat_lt.mp hl; simp only [hl, ↓reduceIte]; omega
      · have : ¬ r0.toNat < qty.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
        simp only [hl, ↓reduceIte]; omega

theorem postAdlRawAddU64_err_wipedOut {qty oiSide rawSide : UInt64} (s : SvmState)
    (hr : rawSide ≠ 0) (ho : oiSide = 0) :
    postAdlRawAddU64 qty oiSide rawSide s = .err PErr.adlHaircutActive s := by
  subst ho
  have h0 : (rawSide == 0) = false := by simpa using hr
  simp [postAdlRawAddU64, h0, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail]

theorem postAdlRawAddU64_err_overfull {qty oiSide rawSide : UInt64} (s : SvmState)
    (hr : rawSide ≠ 0) (ho : 0 < oiSide.toNat) (hgt : rawSide.toNat < oiSide.toNat) :
    postAdlRawAddU64 qty oiSide rawSide s = .err PErr.invalidParams s := by
  have h0 : (rawSide == 0) = false := by simpa using hr
  have h1 : decide (oiSide > 0) = true := by simpa using u64_pos_iff.mpr ho
  have h2 : (oiSide == rawSide) = false := by
    have : oiSide ≠ rawSide := fun e => by subst e; omega
    simpa using this
  have h3 : decide (oiSide < rawSide) = false := by
    simp only [decide_eq_false_iff_not]; intro hh; have := UInt64.lt_iff_toNat_lt.mp hh; omega
  simp [postAdlRawAddU64, h0, h1, h2, h3, Bind.bind, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail]

/-! ### `legEffectiveQty` (typed `Leg` + `Market` reads) -/

theorem oi_raw_load {m : Ptr} {s s1 s2 : SvmState} {M : Market} {oi raw : UInt64} {side : UInt8}
    (hM : Market.read s m = M)
    (h1 : loadU64 m (if (side == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) s = .ok oi s1)
    (h2 : loadU64 m (if (side == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) s1 = .ok raw s2) :
    oi = (if side = SIDE_LONG then M.oiLong else M.oiShort) ∧
    raw = (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) ∧
    s1 = s ∧ s2 = s := by
  by_cases hl : side = SIDE_LONG
  · simp only [hl, beq_self_eq_true, ↓reduceIte] at h1 h2 ⊢
    obtain ⟨e1, hs1⟩ := (Market.get_oiLong_ok_iff m oi s s1).mp h1
    subst s1
    obtain ⟨e2, hs2⟩ := (Market.get_rawBasisLong_ok_iff m raw s s2).mp h2
    subst s2
    rw [hM] at e1 e2; exact ⟨e1, e2, rfl, rfl⟩
  · have hb : (side == SIDE_LONG) = false := beq_false_of_ne hl
    simp only [hl, hb, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    obtain ⟨e1, hs1⟩ := (Market.get_oiShort_ok_iff m oi s s1).mp h1
    subst s1
    obtain ⟨e2, hs2⟩ := (Market.get_rawBasisShort_ok_iff m raw s s2).mp h2
    subst s2
    rw [hM] at e1 e2; exact ⟨e1, e2, rfl, rfl⟩

theorem effQtyCeil_step {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : effQtyCeil rawB oi raw s = .ok r s') :
    r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) ∧
    StepOK s s' 8 := by
  unfold effQtyCeil at h
  by_cases hr : raw = 0
  · simp only [hr, beq_self_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨rfl, StepOK.refl _ _⟩
  · have hrb : (raw == 0) = false := beq_false_of_ne hr
    simp only [hr, hrb, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hge : oi ≥ raw
    · simp only [hge, ↓reduceIte] at h ⊢
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨rfl, StepOK.refl _ _⟩
    · simp only [hge, ↓reduceIte] at h ⊢
      obtain ⟨-, hq, hs⟩ := mulDiv64Ceil_step hSp h
      exact ⟨hq, hs⟩

theorem effQtyCeil_spec {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : effQtyCeil rawB oi raw s = .ok r s') :
    r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat
      else (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) ∧ StepOK s s' 8 :=
  effQtyCeil_step hSp h

theorem legCloseCap_spec {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : legCloseCap rawB oi raw s = .ok r s') :
    r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat
      else rawB.toNat * oi.toNat / raw.toNat) ∧ StepOK s s' 8 := by
  unfold legCloseCap at h
  by_cases hr : (raw == 0) = true
  · simp only [hr, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have : raw = 0 := beq_iff_eq.mp hr
    exact ⟨by simp [this], StepOK.refl _ _⟩
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
    have hne : raw ≠ 0 := fun e => hr (by simp [e])
    by_cases hge : oi ≥ raw
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨by simp [hne, hge], StepOK.refl _ _⟩
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨-, hq, hs⟩ := mulDiv64_step hSp h
      exact ⟨by simp [hne, hge, hq], hs⟩

theorem activeEffQty_spec {isActive : Bool} {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : activeEffQty isActive rawB oi raw s = .ok r s') :
    r.toNat = (if isActive = true then
      (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat
        else (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) else 0) ∧ StepOK s s' 8 := by
  unfold activeEffQty at h
  cases isActive
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨by simp, StepOK.refl _ _⟩
  · simp only [↓reduceIte] at h
    obtain ⟨hq, hs⟩ := effQtyCeil_step hSp h
    exact ⟨by simp [hq], hs⟩

theorem legEffectiveQty_spec {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {r : UInt64}
    (c : Ctx s0 s d m p lp D M H L) (hSp : StackRoom s 8)
    (h : legEffectiveQty m lp s = .ok r s') :
    r.toNat = (if L.side = SIDE_FLAT ∨ L.rawBasis = 0 then 0
      else
        let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
        let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
        if raw = 0 then 0 else if oi ≥ raw then L.rawBasis.toNat
        else (L.rawBasis.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) ∧
    StepOK s s' 8 ∧ Ctx s0 s' d m p lp D M H L := by
  unfold legEffectiveQty at h
  getL Leg.get_side_ok_iff
  getL Leg.get_rawBasis_ok_iff
  by_cases hc : L.side = SIDE_FLAT ∨ L.rawBasis = 0
  · simp only [hc, Bool.or_eq_true, beq_iff_eq, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨by simp only [hc, ↓reduceIte]; rfl, StepOK.refl _ _, c⟩
  · simp only [hc, Bool.or_eq_true, beq_iff_eq, ↓reduceIte] at h
    unfold sideEffQty at h
    obtain ⟨oi, s1, h1, hB⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨raw, s2, h2, hC⟩ := (bind_ok_iff _ _ _ _ _).mp hB
    obtain ⟨hoi, hraw, rfl, rfl⟩ := oi_raw_load c.rm h1 h2
    obtain ⟨hq, hs⟩ := effQtyCeil_step hSp hC
    refine ⟨?_, hs, c.stackOnly f hs.2.1⟩
    simp only [hc, ↓reduceIte]; rw [hq, hoi, hraw]


end

section


open LeanSVM LeanSVM.Verify LeanSVM.Math Percolator Percolator.Core.Kernels

/-! ### Leg-array loops (read-only scans; leg `j` lives at `legPtrAt p j`) -/

theorem lt8_of_not_ge {idx : UInt64} (h : ¬ idx ≥ MAX_LEGS) : idx.toNat < 8 := by
  have : ¬ MAX_LEGS.toNat ≤ idx.toNat := fun h' => h (UInt64.le_iff_toNat_le.mpr h')
  have := c_max; omega

theorem ge8_of_ge {idx : UInt64} (h : idx ≥ MAX_LEGS) : 8 ≤ idx.toNat := by
  have := UInt64.le_iff_toNat_le.mp h; have := c_max; omega

theorem succ_toNat {idx : UInt64} (h : idx.toNat < 8) : (idx + 1).toNat = idx.toNat + 1 := by
  rw [UInt64.toNat_add]; show (idx.toNat + 1) % _ = _; omega

/-- `r` is the first `j ≥ idx` (`j < 8`) satisfying `P`, or `MAX_LEGS` when none does. -/
def FirstRes (P : UInt64 → Prop) (idx r : UInt64) : Prop :=
  (r.toNat < 8 ∧ idx.toNat ≤ r.toNat ∧ P r ∧
      ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < r.toNat → ¬ P j) ∨
  (r = MAX_LEGS ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 → ¬ P j)

theorem FirstRes.stop {P : UInt64 → Prop} {idx : UInt64} (h : 8 ≤ idx.toNat) : FirstRes P idx MAX_LEGS :=
  Or.inr ⟨rfl, fun j hj hj8 => by omega⟩

theorem FirstRes.here {P : UInt64 → Prop} {idx : UInt64} (h8 : idx.toNat < 8) (hp : P idx) :
    FirstRes P idx idx :=
  Or.inl ⟨h8, Nat.le_refl _, hp, fun j hj hjr => by omega⟩

theorem FirstRes.skip {P : UInt64 → Prop} {idx r : UInt64} (h8 : idx.toNat < 8) (hn : ¬ P idx)
    (hr : FirstRes P (idx + 1) r) : FirstRes P idx r := by
  have hs := succ_toNat h8
  have hne : ∀ j : UInt64, idx.toNat ≤ j.toNat → ¬ P j → idx.toNat + 1 ≤ j.toNat ∨ j.toNat = idx.toNat → True :=
    fun _ _ _ _ => trivial
  have hjj : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat ≠ idx.toNat → (idx+1).toNat ≤ j.toNat := by
    intro j h1 h2; omega
  have hjeq : ∀ j : UInt64, j.toNat = idx.toNat → j = idx := fun j h => UInt64.toNat_inj.mp h
  rcases hr with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h1, by omega, h3, fun j hj hjr => ?_⟩
    by_cases hje : j.toNat = idx.toNat
    · rw [hjeq j hje]; exact hn
    · exact h4 j (hjj j hj hje) hjr
  · refine Or.inr ⟨h1, fun j hj hj8 => ?_⟩
    by_cases hje : j.toNat = idx.toNat
    · rw [hjeq j hje]; exact hn
    · exact h2 j (hjj j hj hje) hj8

/-- Leg `j` of portfolio `p` is active and belongs to market id `mid`. -/
def LegMatch (s : SvmState) (p mid j : UInt64) : Prop :=
  (Leg.read s (legPtrAt p j)).active ≠ 0 ∧ (Leg.read s (legPtrAt p j)).marketId = mid

/-- `findLegLoop`: read-only scan returning the least active leg `≥ idx` of market id `mid`, else `MAX_LEGS`. -/
theorem findLegLoop_spec (p mid idx r : UInt64) (s s' : SvmState)
    (h : findLegLoop p mid idx s = .ok r s') :
    s' = s ∧ FirstRes (LegMatch s p mid) idx r := by
  have key : ∀ (n : Nat) (idx : UInt64) (s : SvmState), 8 - idx.toNat = n →
      findLegLoop p mid idx s = .ok r s' → s' = s ∧ FirstRes (LegMatch s p mid) idx r := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
    intro idx s hn h
    rw [findLegLoop] at h
    split at h
    · rename_i hge
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨rfl, FirstRes.stop (ge8_of_ge hge)⟩
    · rename_i hlt
      have h8 := lt8_of_not_ge hlt
      dsimp only at h
      obtain ⟨a, s1, h1, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
      clear h
      have h := hb; clear hb
      obtain ⟨ha, rfl⟩ := (Leg.get_active_ok_iff _ _ _ _).mp h1
      have hs := succ_toNat h8
      have hrec : findLegLoop p mid (idx + 1) s1 = .ok r s' → s' = s1 ∧ FirstRes (LegMatch s1 p mid) (idx+1) r :=
        fun hr => ih (8 - (idx+1).toNat) (by omega) (idx+1) s1 rfl hr
      split at h
      · rename_i hact
        obtain ⟨lm, s2, h2, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
        clear h
        have h := hb; clear hb
        obtain ⟨hm, rfl⟩ := (Leg.get_marketId_ok_iff _ _ _ _).mp h2
        split at h
        · rename_i hmid
          obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
          refine ⟨rfl, FirstRes.here h8 ⟨?_, ?_⟩⟩
          · rw [← ha]; simpa using hact
          · rw [← hm]; simpa using hmid
        · rename_i hmid
          obtain ⟨hs', hr⟩ := hrec h
          refine ⟨hs', FirstRes.skip h8 (fun ⟨_, hh⟩ => ?_) hr⟩
          apply hmid; rw [hm]; simpa using hh
      · rename_i hact
        obtain ⟨hs', hr⟩ := hrec h
        refine ⟨hs', FirstRes.skip h8 (fun ⟨hh, _⟩ => ?_) hr⟩
        apply hact; rw [ha]; simpa using hh
  exact key _ idx s rfl h

/-- `findEmptySlotLoop`: read-only scan returning the first inactive leg `≥ idx`, else `MAX_LEGS`. -/
theorem findEmptySlotLoop_spec (p idx r : UInt64) (s s' : SvmState)
    (h : findEmptySlotLoop p idx s = .ok r s') :
    s' = s ∧ FirstRes (fun j => (Leg.read s (legPtrAt p j)).active = 0) idx r := by
  have key : ∀ (n : Nat) (idx : UInt64) (s : SvmState), 8 - idx.toNat = n →
      findEmptySlotLoop p idx s = .ok r s' →
      s' = s ∧ FirstRes (fun j => (Leg.read s (legPtrAt p j)).active = 0) idx r := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
    intro idx s hn h
    rw [findEmptySlotLoop] at h
    split at h
    · rename_i hge
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨rfl, FirstRes.stop (ge8_of_ge hge)⟩
    · rename_i hlt
      have h8 := lt8_of_not_ge hlt
      obtain ⟨a, s1, h1, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
      clear h
      have h := hb; clear hb
      obtain ⟨ha, rfl⟩ := (Leg.get_active_ok_iff _ _ _ _).mp h1
      have hs := succ_toNat h8
      split at h
      · rename_i hz
        obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        exact ⟨rfl, FirstRes.here h8 (by rw [← ha]; simpa using hz)⟩
      · rename_i hz
        obtain ⟨hs', hr⟩ := ih (8 - (idx+1).toNat) (by omega) (idx+1) _ rfl h
        exact ⟨hs', FirstRes.skip h8 (fun hh => hz (by rw [ha]; simpa using hh)) hr⟩
  exact key _ idx s rfl h

/-- `checkAllLegsFlatLoop` succeeds iff every slot `j ≥ idx` is inactive AND `SIDE_FLAT`
    (the code requires `active == 0 && side == SIDE_FLAT`), and is read-only. -/
theorem checkAllLegsFlatLoop_spec (p idx : UInt64) (s s' : SvmState)
    (h : checkAllLegsFlatLoop p idx s = .ok () s') :
    s' = s ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT := by
  have key : ∀ (n : Nat) (idx : UInt64) (s : SvmState), 8 - idx.toNat = n →
      checkAllLegsFlatLoop p idx s = .ok () s' → s' = s ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
    intro idx s hn h
    rw [checkAllLegsFlatLoop] at h
    split at h
    · rename_i hge
      obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨rfl, fun j hj hj8 => by have := ge8_of_ge hge; omega⟩
    · rename_i hlt
      have h8 := lt8_of_not_ge hlt
      dsimp only at h
      obtain ⟨a, s1, h1, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
      clear h
      have h := hb; clear hb
      obtain ⟨ha, rfl⟩ := (Leg.get_active_ok_iff _ _ _ _).mp h1
      obtain ⟨sd, s2, h2, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
      clear h
      have h := hb; clear hb
      obtain ⟨hsd, rfl⟩ := (Leg.get_side_ok_iff _ _ _ _).mp h2
      obtain ⟨u, s3, h3, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
      clear h
      have h := hb; clear hb
      obtain ⟨hc, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h3
      have hs := succ_toNat h8
      obtain ⟨hs', hr⟩ := ih (8 - (idx+1).toNat) (by omega) (idx+1) _ rfl h
      refine ⟨hs', fun j hj hj8 => ?_⟩
      by_cases hje : j.toNat = idx.toNat
      · have hjj : j = idx := UInt64.toNat_inj.mp hje
        subst hjj
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨by rw [← ha]; exact hc.1, by rw [← hsd]; exact hc.2⟩
      · exact hr j (by omega) hj8
  exact key _ idx s rfl h

/-- Converse: if every slot `j ≥ idx` is inactive and flat, `checkAllLegsFlatLoop` succeeds without
    changing state (so success ↔ all-flat). -/
theorem checkAllLegsFlatLoop_succeeds (p idx : UInt64) (s : SvmState)
    (hflat : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT) :
    checkAllLegsFlatLoop p idx s = .ok () s := by
  have key : ∀ (n : Nat) (idx : UInt64), 8 - idx.toNat = n →
      (∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
        (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT) →
      checkAllLegsFlatLoop p idx s = .ok () s := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
    intro idx hn hfl
    rw [checkAllLegsFlatLoop]
    split
    · exact (pure_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩
    · rename_i hlt
      have h8 := lt8_of_not_ge hlt
      have hs := succ_toNat h8
      have hi := hfl idx (Nat.le_refl _) h8
      refine (bind_ok_iff _ _ _ _ _).mpr ⟨_, s, (Leg.get_active_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩,
        (bind_ok_iff _ _ _ _ _).mpr ⟨_, s, (Leg.get_side_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩,
        (bind_ok_iff _ _ _ _ _).mpr ⟨(), s, (require_ok_iff _ _ _ _ _).mpr ⟨?_, rfl⟩, ?_⟩⟩⟩
      · simp only [Bool.and_eq_true, beq_iff_eq]; exact hi
      · exact ih (8 - (idx+1).toNat) (by omega) (idx+1) rfl (fun j hj hj8 => hfl j (by omega) hj8)
  exact key _ idx rfl hflat

/-! ### `freeLegIfEmpty` / `zeroWordsLoop` -/

theorem zeroWordsLoop_eq (base : UInt64) : ∀ (n : Nat) (o w : UInt64), w.toNat = n →
    zeroWordsLoop base o w = CPI.zeroWords base o w := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro o w hn
  rw [zeroWordsLoop, CPI.zeroWords]
  split
  · rfl
  · rename_i hw
    have hne : w.toNat ≠ 0 := fun hz => hw (by
      have : w = 0 := UInt64.toNat_inj.mp (by rw [hz]; rfl)
      subst this; rfl)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hsub : (w - 1).toNat = w.toNat - 1 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have := ih (w - 1).toNat (by omega) (o + 8) (w - 1) rfl
    show (storeU64 base o 0 >>= fun _ => zeroWordsLoop base (o + 8) (w - 1)) =
         (storeU64 base o 0 >>= fun _ => CPI.zeroWords base (o + 8) (w - 1))
    rw [this]

/-- The all-zero leg record. -/
def zeroLeg : Leg :=
  { active := 0, side := 0, bankruptMark := 0, postOracle := 0, marketId := 0, market := Pubkey.zero,
    rawBasis := 0, entryK := 0, posPnl := 0, cachedMm := 0, cachedIm := 0, lastRefreshSlot := 0,
    lockedMm := 0 }

/-- Everything `freeLegIfEmpty` can change lies in leg `i`'s own 104-byte slot; legs `j ≠ i`,
    the header, the `Dex` and the `Market` are untouched. -/
theorem legSlotFrame {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState}
    (hw : StructMemWrites (legPtrAt p i) [⟨0, Leg.size⟩] s s') :
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m := by
  have fi := pf.leg hi
  have hfit : ∀ g ∈ [(⟨0, Leg.size⟩ : FieldSpan)], g.off.toNat + g.size.toNat ≤ Leg.size.toNat := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp
  refine ⟨fun j hj hne => ?_, ?_, ?_, ?_⟩
  · have fj := pf.leg hj
    exact Leg.read_eq_of_structMemWrites fj.vl fi.vl hfit (legs_disj pf hj hi hne) hw
  · exact PortfolioHeader.read_eq_of_structMemWrites fi.vp fi.vl hfit fi.pl hw
  · exact Dex.read_eq_of_structMemWrites fi.vd fi.vl hfit fi.dl hw
  · exact Market.read_eq_of_structMemWrites fi.vm fi.vl hfit fi.ml hw

theorem freeLegIfEmpty_spec {d m p : Ptr} (pf : PFrame d m p) (i : UInt64) (hi : i.toNat < 8)
    (s s' : SvmState) (h : freeLegIfEmpty p i s = .ok () s') :
    StructMemWrites (legPtrAt p i) [⟨0, Leg.size⟩] s s' ∧
    ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0 →
      Leg.read s' (legPtrAt p i) = zeroLeg) ∧
    (¬ ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0) → s' = s) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m := by
  have fi := pf.leg hi
  suffices hmain : StructMemWrites (legPtrAt p i) [⟨0, Leg.size⟩] s s' ∧
      ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0 →
      Leg.read s' (legPtrAt p i) = zeroLeg) ∧
    (¬ ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0) → s' = s) from
    ⟨hmain.1, hmain.2.1, hmain.2.2, legSlotFrame pf hi hmain.1⟩
  unfold freeLegIfEmpty at h
  obtain ⟨act, s1, h1, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  have h := hb; clear hb
  obtain ⟨ha, rfl⟩ := (Leg.get_active_ok_iff _ _ _ _).mp h1
  split at h
  · rename_i hact
    obtain ⟨sd, s2, h2, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hsd, rfl⟩ := (Leg.get_side_ok_iff _ _ _ _).mp h2
    obtain ⟨rb, s3, h3, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hrb, rfl⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h3
    obtain ⟨pn, s4, h4, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hpn, rfl⟩ := (Leg.get_posPnl_ok_iff _ _ _ _).mp h4
    obtain ⟨lk, s5, h5, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hlk, rfl⟩ := (Leg.get_lockedMm_ok_iff _ _ _ _).mp h5
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [zeroWordsLoop_eq _ _ _ _ rfl] at h
      obtain ⟨hW, -, -, -, hR8, -, -, hR64, hRPk⟩ :=
        zeroInit_all_zero_fields _ _ fi.vl (by decide) h
      refine ⟨hW, fun _ => ?_, fun hn => absurd ?_ hn⟩
      · unfold Leg.read zeroLeg
        congr 1 <;> first | exact hR8 _ (by decide) | exact hR64 _ (by decide) | exact hRPk _ (by decide)
      · obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
        refine ⟨by rw [← ha]; simpa using hact, ?_, ?_, ?_, ?_⟩
        · rw [← hsd]; exact c1
        · rw [← hrb]; exact c2
        · rw [← hpn]; exact c3
        · rw [← hlk]; exact c4
    · rename_i hc
      obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      refine ⟨StructMemWrites.refl _ _ _, fun hh => absurd ?_ hc, fun _ => rfl⟩
      obtain ⟨-, a, b, c, d⟩ := hh
      exact ⟨⟨⟨by rw [hsd]; exact a, by rw [hrb]; exact b⟩, by rw [hpn]; exact c⟩, by rw [hlk]; exact d⟩
  · rename_i hact
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    refine ⟨StructMemWrites.refl _ _ _, fun hh => absurd ?_ hact, fun _ => rfl⟩
    rw [ha]; simpa using hh.1

/-! ### `checkAllLegsFreshLoop` -/

/-- Callee contract assumed by the loop spec: `verifyLegMktFresh` (loads, market lookup, `mulDiv64*`)
    only writes stack memory. -/
def VerifyStable : Prop :=
  ∀ (pfl lp fc cur : UInt64) (rl : Bool) (s1 s2 : SvmState),
    verifyLegMktFresh pfl lp fc cur rl s1 = .ok () s2 → MemStackOr s1 s2 (fun _ => False)

theorem legRead_stable {d m p : Ptr} (pf : PFrame d m p) {j : UInt64} (hj : j.toNat < 8) {s s2 : SvmState}
    (hs : MemStackOr s s2 (fun _ => False)) : Leg.read s2 (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
  Leg.read_eq_of_memStackOr (pf.leg hj).vl hs (fun _ _ h => h)

/-- What a successful visit of an active, non-flat leg `j` establishes. -/
def FreshFact (s : SvmState) (p fc cur : UInt64) (rl : Bool) (j : UInt64) : Prop :=
  (Leg.read s (legPtrAt p j)).lastRefreshSlot = cur ∧
  (rl = true → (Leg.read s (legPtrAt p j)).bankruptMark = 0 ∧
    (Leg.read s (legPtrAt p j)).cachedMm ≤ (Leg.read s (legPtrAt p j)).lockedMm) ∧
  (fc ≠ 0 → ∃ s1 s2, verifyLegMktFresh p (legPtrAt p j) fc cur rl s1 = .ok () s2)

/-- `checkAllLegsFreshLoop` (assuming the `verifyLegMktFresh` stack-only contract `hV`): success keeps all
    account memory fixed (only stack changes) and every active non-flat leg `j ≥ idx` has
    `lastRefreshSlot = cur`, (if `rl`) `bankruptMark = 0 ∧ cachedMm ≤ lockedMm`, and (if `fc ≠ 0`) passed
    `verifyLegMktFresh`. -/
theorem checkAllLegsFreshLoop_spec {d m p : Ptr} (pf : PFrame d m p) (hV : VerifyStable)
    (fc cur idx : UInt64) (rl : Bool) (s s' : SvmState)
    (h : checkAllLegsFreshLoop p fc cur idx rl s = .ok () s') :
    MemStackOr s s' (fun _ => False) ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read s (legPtrAt p j)).side ≠ SIDE_FLAT →
      FreshFact s p fc cur rl j := by
  have key : ∀ (n : Nat) (idx : UInt64) (s : SvmState), 8 - idx.toNat = n →
      checkAllLegsFreshLoop p fc cur idx rl s = .ok () s' →
      MemStackOr s s' (fun _ => False) ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read s (legPtrAt p j)).side ≠ SIDE_FLAT →
      FreshFact s p fc cur rl j := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
    intro idx s hn h
    rw [checkAllLegsFreshLoop] at h
    split at h
    · rename_i hge
      obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨MemStackOr.refl _ _, fun j hj hj8 => by have := ge8_of_ge hge; omega⟩
    · rename_i hlt
      have h8 := lt8_of_not_ge hlt
      have hs := succ_toNat h8
      have hfin : ∀ s2, MemStackOr s s2 (fun _ => False) →
          checkAllLegsFreshLoop p fc cur (idx + 1) rl s2 = .ok () s' →
          ((Leg.read s (legPtrAt p idx)).active ≠ 0 → (Leg.read s (legPtrAt p idx)).side ≠ SIDE_FLAT →
            FreshFact s p fc cur rl idx) →
          MemStackOr s s' (fun _ => False) ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
            (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read s (legPtrAt p j)).side ≠ SIDE_FLAT →
            FreshFact s p fc cur rl j := by
        intro s2 hm hr hidx
        obtain ⟨hm2, hf⟩ := ih (8 - (idx+1).toNat) (by omega) (idx+1) s2 rfl hr
        refine ⟨MemStackOr.trans_same hm hm2, fun j hj hj8 hact hside => ?_⟩
        by_cases hje : j.toNat = idx.toNat
        · have : j = idx := UInt64.toNat_inj.mp hje
          subst this; exact hidx hact hside
        · have e := legRead_stable pf hj8 hm
          have := hf j (by omega) hj8 (by rw [e]; exact hact) (by rw [e]; exact hside)
          unfold FreshFact at this ⊢
          rw [e] at this
          exact this
      obtain ⟨a, s1, h1, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
      clear h; have h := hb; clear hb
      obtain ⟨ha, rfl⟩ := (Leg.get_active_ok_iff _ _ _ _).mp h1
      split at h
      · rename_i hact
        obtain ⟨sd, s2, h2, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
        clear h; have h := hb; clear hb
        obtain ⟨hsd, rfl⟩ := (Leg.get_side_ok_iff _ _ _ _).mp h2
        split at h
        · rename_i hside
          obtain ⟨rs, s3, h3, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
          clear h; have h := hb; clear hb
          obtain ⟨hrs, rfl⟩ := (Leg.get_lastRefreshSlot_ok_iff _ _ _ _).mp h3
          obtain ⟨u, s4, h4, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
          clear h; have h := hb; clear hb
          obtain ⟨hcur, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h4
          simp only [beq_iff_eq] at hcur
          have hlr : (Leg.read s4 (legPtrAt p idx)).lastRefreshSlot = cur := by rw [← hrs]; exact hcur
          have hk : ∀ s5, MemStackOr s4 s5 (fun _ => False) →
              checkAllLegsFreshLoop p fc cur (idx + 1) rl s5 = .ok () s' →
              (rl = true → (Leg.read s4 (legPtrAt p idx)).bankruptMark = 0 ∧
                (Leg.read s4 (legPtrAt p idx)).cachedMm ≤ (Leg.read s4 (legPtrAt p idx)).lockedMm) →
              (fc ≠ 0 → ∃ s1 s2, verifyLegMktFresh p (legPtrAt p idx) fc cur rl s1 = .ok () s2) →
              MemStackOr s4 s' (fun _ => False) ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
                (Leg.read s4 (legPtrAt p j)).active ≠ 0 → (Leg.read s4 (legPtrAt p j)).side ≠ SIDE_FLAT →
                FreshFact s4 p fc cur rl j :=
            fun s5 hm hr h1 h2 => hfin s5 hm hr (fun _ _ => ⟨hlr, h1, h2⟩)
          -- tail after the margin check: optional `verifyLegMktFresh`, then recurse
          have htail : ∀ s5, MemStackOr s4 s5 (fun _ => False) →
              (rl = true → (Leg.read s4 (legPtrAt p idx)).bankruptMark = 0 ∧
                (Leg.read s4 (legPtrAt p idx)).cachedMm ≤ (Leg.read s4 (legPtrAt p idx)).lockedMm) →
              (if (fc != 0) = true then do
                  let __r ← verifyLegMktFresh p (legPtrAt p idx) fc cur rl
                  (fun __r => checkAllLegsFreshLoop p fc cur (idx + 1) rl) __r
                else (fun __r => checkAllLegsFreshLoop p fc cur (idx + 1) rl) ()) s5 = .ok () s' →
              MemStackOr s4 s' (fun _ => False) ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
                (Leg.read s4 (legPtrAt p j)).active ≠ 0 → (Leg.read s4 (legPtrAt p j)).side ≠ SIDE_FLAT →
                FreshFact s4 p fc cur rl j := by
            intro s5 hm5 hrl hh
            split at hh
            · rename_i hfc
              obtain ⟨u2, s6, h6, hb⟩ := (bind_ok_iff _ _ _ _ _).mp hh
              clear hh; have hh := hb; clear hb
              have hm6 := MemStackOr.trans_same hm5 (hV _ _ _ _ _ _ _ h6)
              exact hk s6 hm6 hh hrl (fun _ => ⟨s5, s6, h6⟩)
            · rename_i hfc
              refine hk s5 hm5 hh hrl (fun hne => absurd ?_ hne)
              simpa using hfc
          dsimp only at h
          split at h
          · rename_i hrl
            obtain ⟨bk, s5, h5, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
            clear h; have h := hb; clear hb
            obtain ⟨hbk, rfl⟩ := (Leg.get_bankruptMark_ok_iff _ _ _ _).mp h5
            obtain ⟨lk, s6, h6, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
            clear h; have h := hb; clear hb
            obtain ⟨hlk, rfl⟩ := (Leg.get_lockedMm_ok_iff _ _ _ _).mp h6
            obtain ⟨cm, s7, h7, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
            clear h; have h := hb; clear hb
            obtain ⟨hcm, rfl⟩ := (Leg.get_cachedMm_ok_iff _ _ _ _).mp h7
            obtain ⟨u3, s8, h8', hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
            clear h; have h := hb; clear hb
            obtain ⟨hreq, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h8'
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le] at hreq
            exact htail _ (MemStackOr.refl _ _) (fun _ => ⟨by rw [← hbk]; exact hreq.1,
              by rw [← hcm, ← hlk]; exact hreq.2⟩) h
          · rename_i hrl
            exact htail _ (MemStackOr.refl _ _) (fun hh => absurd hh hrl) h
        · rename_i hside
          exact hfin _ (MemStackOr.refl _ _) h (fun _ hh => absurd (by rw [← hsd]; simpa using hside) hh)
      · rename_i hact
        exact hfin _ (MemStackOr.refl _ _) h (fun hh => absurd (by rw [← ha]; simpa using hact) hh)
  exact key _ idx s rfl h

/-! ### `verifyLegFreshAgainstMkt` (exact normal-mode vs bankrupt-mode disjunction) -/

/-- Market-side 64-bit `kSide` selected by the leg side. -/
def kSideOf (M : Market) (side : UInt8) : UInt64 := if side == SIDE_LONG then M.kLong else M.kShort

/-- `verifyLegFreshAgainstMkt` succeeds iff the leg is, against its live market `mData = dataPtr mkt`,
    either (normal mode) `bankruptMark = 0`, `entryK = kSide`, post-oracle / not-same-slot, and
    `cachedMm` equals the freshly recomputed (floored) margin — the recomputation is stated as the exact
    monadic `mulDiv64` / `computeMarginWithFloor` runs (their values are `LeanSVM.Verify.MathSpecs`' job;
    `cachedMm` is read at the post-computation state `s2`, stack-only steps leave it unchanged) — or
    (bankrupt mode, only when `¬ requireLocked`) `entryK > kSide` and `loss > posPnl + capital + lockedMm`
    where `loss` is the exact result of `mulDiv64CeilSat` (read at post-state `s1`). -/
theorem verifyLegFreshAgainstMkt_spec (pfl lp mkt progId cur : UInt64) (rl : Bool) (s s' : SvmState)
    (h : verifyLegFreshAgainstMkt pfl lp mkt progId cur rl s = .ok () s') :
    let M := Market.read s (AccountView.dataPtr mkt)
    let L := Leg.read s lp
    (L.bankruptMark = 0 ∧ L.entryK = kSideOf M L.side ∧ (M.lastOracleSlot ≠ cur ∨ L.postOracle = 1) ∧
      let oiSide  := if L.side == SIDE_LONG then M.oiLong else M.oiShort
      let rawSide := if L.side == SIDE_LONG then M.rawBasisLong else M.rawBasisShort
      ∃ s1 effRaw s2 expMm0, effQtyCeil L.rawBasis oiSide rawSide s = .ok effRaw s1 ∧
        computeMarginWithAdlFloor effRaw oiSide rawSide M.markPrice M.mmBps M.minMm s1 = .ok expMm0 s2 ∧
        (Leg.read s2 lp).cachedMm = (if L.rawBasis > 0 && expMm0 < M.minMm then M.minMm else expMm0)) ∨
    (L.bankruptMark ≠ 0 ∧ rl = false ∧ kSideOf M L.side < L.entryK ∧
      ∃ s1 loss, mulDiv64CeilSat L.rawBasis (L.entryK - kSideOf M L.side) (POS_SCALE * K_SCALE) s = .ok loss s1 ∧
        (Leg.read s1 lp).posPnl.toNat + (PortfolioHeader.read s1 pfl).capital.toNat +
          (Leg.read s1 lp).lockedMm.toNat < loss.toNat) := by
  intro M L
  unfold verifyLegFreshAgainstMkt at h
  obtain ⟨_, _, hk0, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h; have h := hb; clear hb
  obtain rfl := PureM.eq_state (PureM.requireKeyEq _ _ _) hk0
  obtain ⟨_, _, hk0, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h; have h := hb; clear hb
  obtain rfl := PureM.eq_state (PureM.dataLen _) hk0
  obtain ⟨u1, s1, h1, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h; have h := hb; clear hb
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h1
  obtain ⟨mg, s2, h2, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h; have h := hb; clear hb
  obtain ⟨-, rfl⟩ := (Market.get_magic_ok_iff _ _ _ _).mp h2
  obtain ⟨u2, s3, h3, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h; have h := hb; clear hb
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h3
  obtain ⟨sd, s4, h4, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h; have h := hb; clear hb
  obtain ⟨hsd, rfl⟩ := (Leg.get_side_ok_iff _ _ _ _).mp h4
  obtain ⟨kS, s5, h5, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h; have h := hb; clear hb
  obtain ⟨hkS, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h5
  obtain ⟨eK, s6, h6, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h; have h := hb; clear hb
  obtain ⟨heK, rfl⟩ := (Leg.get_entryK_ok_iff _ _ _ _).mp h6
  obtain ⟨bk, s7, h7, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
  clear h; have h := hb; clear hb
  obtain ⟨hbk, rfl⟩ := (Leg.get_bankruptMark_ok_iff _ _ _ _).mp h7
  have hk : kS = kSideOf M L.side := by
    rw [hkS, hsd]; unfold kSideOf; split <;> rfl
  split at h
  · rename_i hcase
    obtain ⟨u, s8, h8, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hb0, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h8
    obtain ⟨u, s8, h8, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hek, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h8
    obtain ⟨lo, s8, h8, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hlo, rfl⟩ := (Market.get_lastOracleSlot_ok_iff _ _ _ _).mp h8
    obtain ⟨po, s8, h8, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hpo, rfl⟩ := (Leg.get_postOracle_ok_iff _ _ _ _).mp h8
    obtain ⟨u, s8, h8, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hor, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h8
    obtain ⟨rB, s8, h8, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hrB, rfl⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h8
    obtain ⟨oiS, s8, h8, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hoiS, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h8
    obtain ⟨rawS, s8, h8, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hrawS, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h8
    obtain ⟨mp, s8, h8, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hmp, rfl⟩ := (Market.get_markPrice_ok_iff _ _ _ _).mp h8
    obtain ⟨mb, s8, h8, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hmb, rfl⟩ := (Market.get_mmBps_ok_iff _ _ _ _).mp h8
    obtain ⟨mm, s8, h8, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hmm, rfl⟩ := (Market.get_minMm_ok_iff _ _ _ _).mp h8
    obtain ⟨eff, sA, hA, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨e0, sB, hB, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨cm, sC, hC, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hcmv, rfl⟩ := (Leg.get_cachedMm_ok_iff _ _ _ _).mp hC
    obtain ⟨hq, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h
    have hoiEq : oiS = (if L.side == SIDE_LONG then M.oiLong else M.oiShort) := by
      rw [hoiS, hsd]; split <;> rfl
    have hrawEq : rawS = (if L.side == SIDE_LONG then M.rawBasisLong else M.rawBasisShort) := by
      rw [hrawS, hsd]; split <;> rfl
    subst hrB hmp hmb hmm hsd hoiEq hrawEq
    refine Or.inl ⟨?_, ?_, ?_, sA, eff, _, e0, hA, hB, ?_⟩
    · rw [← hbk]; simpa using hb0
    · rw [← heK, ← hk]; simpa using hek
    · rw [← hlo, ← hpo]; simpa [bne_iff_ne] using hor
    · rw [← hcmv]; simpa using hq
  · rename_i hcase
    obtain ⟨u, s8, h8, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hgt, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h8
    obtain ⟨rB, s8, h8, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hrB, rfl⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp h8
    obtain ⟨loss, sL, hL, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨pn, s9, h9, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hpn, rfl⟩ := (Leg.get_posPnl_ok_iff _ _ _ _).mp h9
    obtain ⟨cp, s10, h10, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hcp, rfl⟩ := (PortfolioHeader.get_capital_ok_iff _ _ _ _).mp h10
    obtain ⟨a1, s11, h11, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hn1, hv1, hn1', rfl⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h11
    obtain ⟨lk, s12, h12, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hlk, rfl⟩ := (Leg.get_lockedMm_ok_iff _ _ _ _).mp h12
    obtain ⟨a2, s13, h13, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h; have h := hb; clear hb
    obtain ⟨hn2, hv2, hn2', rfl⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h13
    obtain ⟨hlt, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h
    subst hrB
    have hbk0 : L.bankruptMark ≠ 0 ∧ rl = false := by
      rw [← hbk]; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hcase
      exact ⟨hcase.1, by simpa using hcase.2⟩
    have hlt' := UInt64.lt_iff_toNat_lt.mp (by simpa using hlt)
    rw [heK, hk] at hL
    refine Or.inr ⟨hbk0.1, hbk0.2, ?_, _, loss, hL, ?_⟩
    · rw [← hk, ← heK]; simpa using hgt
    · subst hpn hcp hlk
      rw [hn2', hn1'] at hlt'
      exact hlt'


end

section


open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator Percolator.Core.Kernels

/-- Per-market P&L solvency (zero-unrealized form): `P⁺ + F ≤ R`. -/
def MktPnlSolvent (M : Market) : Prop := M.totalPosPnl.toNat + M.insFronted.toNat ≤ M.realizedPool.toNat

theorem MktPnlSolvent.weak {M : Market} (h : MktPnlSolvent M) :
    M.totalPosPnl.toNat ≤ M.realizedPool.toNat + M.insFronted.toNat := by
  unfold MktPnlSolvent at h; omega

theorem checkedAdd_step {a b r : UInt64} {s s1 : SvmState}
    (h : checkedAdd64 a b s = .ok r s1) : a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b ∧ s1 = s := by
  have := (checkedAdd64_ok_iff a b r s s1).mp h
  exact ⟨this.1, this.2.1, this.2.2.2⟩

theorem optR_k {α : Type} {s0 s s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (fromR : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (k : SolanaM α) (r : α)
    (h : (if fromR > 0 then (do
            let _ ← Market.sub_realizedPool m fromR
            let _ ← Dex.sub_totalResidual d fromR
            k) else k) s = .ok r s') :
    ∃ s1 D' M', Ctx s0 s1 d m p lp D' M' H L ∧ D' = { D with totalResidual := D.totalResidual - fromR } ∧
      M' = { M with realizedPool := M.realizedPool - fromR } ∧
      fromR.toNat ≤ M.realizedPool.toNat ∧ fromR.toNat ≤ D.totalResidual.toNat ∧ k s1 = .ok r s' := by
  by_cases hq : fromR > 0
  · simp only [hq, ↓reduceIte] at h
    sbM Market.read_after_sub_realizedPool
    sbD Dex.read_after_sub_totalResidual
    exact ⟨_, _, _, c, rfl, rfl, by omega, by omega, h⟩
  · simp only [hq, ↓reduceIte] at h
    have hz := u64_eq_zero_of_not_pos hq
    subst hz
    exact ⟨_, _, _, c, by simp, by simp, by simp, by simp, h⟩

theorem optIns_k {α : Type} {s0 s s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (fromIns : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (k : SolanaM α) (r : α)
    (h : (if fromIns > 0 then (do
            let _ ← Market.sub_insurance m fromIns
            let _ ← Dex.sub_totalInsurance d fromIns
            let _ ← Market.add_insFronted m fromIns
            let cf ← Market.get_cumFronted m
            let _ ← Market.set_cumFronted m (cf + fromIns)
            k) else k) s = .ok r s') :
    ∃ s1 D' M', Ctx s0 s1 d m p lp D' M' H L ∧ D' = { D with totalInsurance := D.totalInsurance - fromIns } ∧
      M' = { M with insurance := M.insurance - fromIns,
                    insFronted := M.insFronted + fromIns,
                    cumFronted := M.cumFronted + fromIns } ∧
      fromIns.toNat ≤ M.insurance.toNat ∧ fromIns.toNat ≤ D.totalInsurance.toNat ∧
      M.insFronted.toNat + fromIns.toNat < 2 ^ 64 ∧ k s1 = .ok r s' := by
  by_cases hq : fromIns > 0
  · simp only [hq, ↓reduceIte] at h
    sbM Market.read_after_sub_insurance
    sbD Dex.read_after_sub_totalInsurance
    adM Market.read_after_add_insFronted
    getM Market.get_cumFronted_ok_iff
    setM Market.read_after_set_cumFronted
    exact ⟨_, _, _, c, rfl, rfl, by omega, by omega, by omega, h⟩
  · simp only [hq, ↓reduceIte] at h
    have hz := u64_eq_zero_of_not_pos hq
    subst hz
    have h1 := M.insFronted.toNat_lt
    exact ⟨_, _, _, c, by simp, by simp, by simp, by simp, by simpa using h1, h⟩

theorem capTail_spec {s0 s s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pos ret : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : (do
        let _ ← PortfolioHeader.add_capital p pos
        let _ ← Dex.add_totalCapital d pos
        let _ ← Market.sub_totalPosPnl m pos
        pure 0 : SolanaM UInt64) s = .ok ret s') :
    ret = 0 ∧ ∃ D' M' H', Ctx s0 s' d m p lp D' M' H' L ∧ D' = { D with totalCapital := D.totalCapital + pos } ∧
      M' = { M with totalPosPnl := M.totalPosPnl - pos } ∧
      H' = { H with capital := H.capital + pos } ∧
      pos.toNat ≤ M.totalPosPnl.toNat ∧ D.totalCapital.toNat + pos.toNat < 2 ^ 64 ∧
      H.capital.toNat + pos.toNat < 2 ^ 64 := by
  adH PortfolioHeader.read_after_add_capital
  adD Dex.read_after_add_totalCapital
  sbM Market.read_after_sub_totalPosPnl
  obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨hr0, _, _, _, c, rfl, rfl, rfl, by omega, by omega, by omega⟩

/-- `realizeFrontedPnl`: either it declines (`ret = posPnl`, state untouched) or it pays `posPnl` from
    `R_m` (then `I_m` fronting) into `pfl.capital`. -/
theorem realizeFrontedPnl_spec {d m p lp : Ptr} (f : Frame d m p lp)
    (posPnl rPool totPnl availIns ret : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L)
    (h : realizeFrontedPnl d m p posPnl rPool totPnl availIns s = .ok ret s') :
    rPool.toNat + availIns.toNat < 2 ^ 64 ∧
    ((ret = posPnl ∧ s' = s ∧ ¬ (totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ posPnl.toNat ≤ totPnl.toNat)) ∨
     (ret = 0 ∧ totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ posPnl.toNat ≤ totPnl.toNat ∧
      ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧
        D' = { D with totalResidual := D.totalResidual - minU posPnl rPool,
                      totalInsurance := D.totalInsurance - (posPnl - minU posPnl rPool),
                      totalCapital := D.totalCapital + posPnl } ∧
        M' = { M with realizedPool := M.realizedPool - minU posPnl rPool,
                      insurance := M.insurance - (posPnl - minU posPnl rPool),
                      insFronted := M.insFronted + (posPnl - minU posPnl rPool),
                      cumFronted := M.cumFronted + (posPnl - minU posPnl rPool),
                      totalPosPnl := M.totalPosPnl - posPnl } ∧
        H' = { H with capital := H.capital + posPnl } ∧
        posPnl.toNat ≤ M.totalPosPnl.toNat ∧ H'.capital.toNat = H.capital.toNat + posPnl.toNat ∧
        bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧
        (MktPnlSolvent M → MktPnlSolvent M'))) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold realizeFrontedPnl at h
  bd
  obtain ⟨hn, hv, rfl⟩ := checkedAdd_step hk
  subst hv
  refine ⟨hn, ?_⟩
  by_cases hc : (decide (rPool + availIns ≥ totPnl) && decide (posPnl ≤ totPnl)) = true
  · right
    simp only [hc, ↓reduceIte] at h
    have hc' := hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at hc'
    rw [u64_add_toNat hn] at hc'
    generalize hfr : (if posPnl < rPool then posPnl else rPool) = fromR at h
    generalize hfi : posPnl - fromR = fromIns at h
    have hfr' : fromR = minU posPnl rPool := hfr.symm
    have hRn : fromR.toNat = min posPnl.toNat rPool.toNat := by rw [hfr', minU_toNat]
    have hIn : fromIns.toNat = posPnl.toNat - fromR.toNat := by
      rw [← hfi]; exact u64_sub_toNat (by omega)
    obtain ⟨s1, D1, M1, c1, hD1, hM1, hf1, hf2, h⟩ := optR_k f fromR c _ _ h
    obtain ⟨s2, D2, M2, c2, hD2, hM2, hf3, hf4, hf5, h⟩ := optIns_k f fromIns c1 _ _ h
    obtain ⟨hr0, D3, M3, H3, c3, hD3, hM3, hH3, hf6, hf7, hf8⟩ := capTail_spec f posPnl ret c2 h
    subst hD1 hM1 hD2 hM2 hD3 hM3 hH3
    dsimp only at hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8
    rw [← hfr', hfi]
    refine ⟨hr0, hc'.1, hc'.2, _, _, _, c3, rfl, rfl, rfl, hf6, ?_, ?_, rfl, ?_⟩
    · dsimp only; rw [u64_add_toNat hf8]
    · unfold bucketSum; dsimp only
      rw [u64_add_toNat hf7, u64_sub_toNat hf4, u64_sub_toNat hf2]; omega
    · intro hs
      unfold MktPnlSolvent at hs ⊢; dsimp only
      rw [u64_sub_toNat hf6, u64_add_toNat hf5, u64_sub_toNat hf1]; omega
  · left
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    refine ⟨rfl, rfl, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at hc
    rw [u64_add_toNat hn] at hc
    exact hc

/-- Outcome of `realizeWinnerPnl`: decline (`ret = posPnl`, records unchanged) or pay `posPnl` into `pfl.capital`
    (`ret = 0`), either directly from `R_m` or via `I_m` fronting. -/
def WinnerOut (s s' : SvmState) (d m p lp : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg)
    (pos ret : UInt64) : Prop :=
  (ret = pos ∧ Ctx s s' d m p lp D M H L) ∨
  (ret = 0 ∧ pos.toNat ≤ M.totalPosPnl.toNat ∧
    ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧
      H'.capital.toNat = H.capital.toNat + pos.toNat ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧
      (MktPnlSolvent M → MktPnlSolvent M') ∧
      ((M.totalPosPnl.toNat ≤ M.realizedPool.toNat ∧
        D' = { D with totalResidual := D.totalResidual - pos, totalCapital := D.totalCapital + pos } ∧
        M' = { M with realizedPool := M.realizedPool - pos, totalPosPnl := M.totalPosPnl - pos } ∧
        H' = { H with capital := H.capital + pos }) ∨
       (D' = { D with totalResidual := D.totalResidual - minU pos M.realizedPool,
                      totalInsurance := D.totalInsurance - (pos - minU pos M.realizedPool),
                      totalCapital := D.totalCapital + pos } ∧
        M' = { M with realizedPool := M.realizedPool - minU pos M.realizedPool,
                      insurance := M.insurance - (pos - minU pos M.realizedPool),
                      insFronted := M.insFronted + (pos - minU pos M.realizedPool),
                      cumFronted := M.cumFronted + (pos - minU pos M.realizedPool),
                      totalPosPnl := M.totalPosPnl - pos } ∧
        H' = { H with capital := H.capital + pos })))

theorem frontedFinish {s s1 s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pos ret avail : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L)
    (h : realizeFrontedPnl d m p pos M.realizedPool M.totalPosPnl avail s1 = .ok ret s') :
    WinnerOut s s' d m p lp D M H L pos ret := by
  obtain ⟨-, hs | hs⟩ := realizeFrontedPnl_spec f pos M.realizedPool M.totalPosPnl avail ret s1 s'
    c.rd c.rm c.rh c.rl h
  · obtain ⟨hr0, rfl, -⟩ := hs
    exact Or.inl ⟨hr0, c⟩
  · obtain ⟨hr0, -, -, D', M', H', c', hD, hM, hH, hpos, hcap, hb, hv, hsol⟩ := hs
    exact Or.inr ⟨hr0, hpos, D', M', H', c.trans c', hcap, hb, hv, hsol, Or.inr ⟨hD, hM, hH⟩⟩

theorem realizeWinnerPnl_spec {d m p lp : Ptr} (f : Frame d m p lp)
    (posPnl ret : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hSp : StackRoom s 8)
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') :
    WinnerOut s s' d m p lp D M H L posPnl ret := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold realizeWinnerPnl at h
  by_cases hp0 : (posPnl == 0) = true
  · simp only [hp0, ↓reduceIte] at h
    obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact Or.inl ⟨hr0.trans (eq_of_beq hp0).symm, c⟩
  · simp only [hp0, Bool.false_eq_true, ↓reduceIte] at h
    getM Market.get_realizedPool_ok_iff
    getM Market.get_totalPosPnl_ok_iff
    getM Market.get_status_ok_iff
    by_cases hst : (M.status != STATUS_ACTIVE) = true
    · simp only [hst, ↓reduceIte] at h
      obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact Or.inl ⟨hr0, c⟩
    · simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hc : (decide (M.realizedPool ≥ M.totalPosPnl) && decide (M.totalPosPnl > 0)) = true
      · simp only [hc, ↓reduceIte] at h
        sbM Market.read_after_sub_realizedPool
        sbD Dex.read_after_sub_totalResidual
        adH PortfolioHeader.read_after_add_capital
        adD Dex.read_after_add_totalCapital
        sbM Market.read_after_sub_totalPosPnl
        obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at hc
        have hR : posPnl.toNat ≤ M.realizedPool.toNat := by assumption
        have hRd : posPnl.toNat ≤ D.totalResidual.toNat := by assumption
        have hP : posPnl.toNat ≤ M.totalPosPnl.toNat := by assumption
        have hC : D.totalCapital.toNat + posPnl.toNat < 2 ^ 64 := by assumption
        have hK : H.capital.toNat + posPnl.toNat < 2 ^ 64 := by assumption
        refine Or.inr ⟨hr0, hP, _, _, _, c, ?_, ?_, rfl, ?_, Or.inl ⟨hc.1, rfl, rfl, rfl⟩⟩
        · dsimp only; rw [u64_add_toNat hK]
        · unfold bucketSum; dsimp only
          rw [u64_add_toNat hC, u64_sub_toNat hRd]; omega
        · intro hs
          unfold MktPnlSolvent at hs ⊢; dsimp only
          rw [u64_sub_toNat hP, u64_sub_toNat hR]; omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        getM Market.get_maxFrontBps_ok_iff
        by_cases hf : (decide (M.maxFrontBps > 0) && decide (M.totalPosPnl > 0)) = true
        · simp only [hf, ↓reduceIte] at h
          getM Market.get_insurance_ok_iff
          getM Market.get_insFronted_ok_iff
          bd
          obtain ⟨hn, hv, rfl⟩ := checkedAdd_step hk
          subst hv
          by_cases hb : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
          · simp only [hb, ↓reduceIte] at h
            bd
            obtain ⟨hv, rfl⟩ := (pure_ok_iff _ _ _ _).mp hk
            subst hv
            exact frontedFinish f posPnl ret _ c h
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
            bd
            obtain ⟨-, -, -, -, -, hFr, -, -⟩ := mulDiv64_full_spec _ _ _ _ _ _ hSp hk
            have c1 := c.stackOnly f (memStackOr_false_of_stack hFr)
            exact frontedFinish f posPnl ret _ c1 h
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
          exact Or.inl ⟨hr0, c⟩

theorem minU_zero_left (x : UInt64) : minU 0 x = 0 :=
  UInt64.toNat_inj.mp (by rw [minU_toNat]; show min 0 x.toNat = 0; simp)

/-- Overflow side conditions of `creditMarketFromLoser` on the `Market` record. -/
theorem creditMarketFromLoser_bounds {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L)
    (h : creditMarketFromLoser d m capDeb s = .ok () s') :
    M.realizedPool.toNat + (capDeb.toNat - (minU capDeb M.insFronted).toNat) < 2 ^ 64 ∧
    M.insurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64 := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold creditMarketFromLoser at h
  getM Market.get_insFronted_ok_iff
  dsimp only at h
  have hmin := minU_toNat capDeb M.insFronted
  simp only [minU] at hmin ⊢
  generalize (if capDeb < M.insFronted then capDeb else M.insFronted) = repay at h hmin ⊢
  by_cases hp : repay > 0
  · simp only [hp, ↓reduceIte] at h
    sbM Market.read_after_sub_insFronted
    adM Market.read_after_add_insurance
    have hI : M.insurance.toNat + repay.toNat < 2 ^ 64 := by assumption
    adD Dex.read_after_add_totalInsurance
    getM Market.get_cumRepaid_ok_iff
    setM Market.read_after_set_cumRepaid
    obtain ⟨-, -, hn2⟩ := creditTail_spec f (capDeb - repay) c h
    dsimp only at hn2
    have hs := u64_sub_toNat (x := capDeb) (y := repay) (by omega)
    exact ⟨by omega, hI⟩
  · simp only [hp, ↓reduceIte] at h
    have hz := u64_eq_zero_of_not_pos hp
    subst hz
    obtain ⟨-, -, hn2⟩ := creditTail_spec f (capDeb - 0) c h
    try dsimp only at hn2
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hs := u64_sub_toNat (x := capDeb) (y := 0) (by omega)
    have h1 := M.insurance.toNat_lt
    exact ⟨by omega, by omega⟩

theorem writeOffShortfall_spec {d m p lp : Ptr} (f : Frame d m p lp) (sf ret : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L)
    (h : writeOffShortfall d m sf allowBankrupt s = .ok ret s') :
    ret = sf ∧ ((sf = 0 ∧ Ctx s s' d m p lp D M H L) ∨
      (sf ≠ 0 ∧ allowBankrupt = true ∧
        ∃ D' M', Ctx s s' d m p lp D' M' H L ∧
          D' = { D with totalBuffer := D.totalBuffer - minU sf M.buffer,
                        totalInsurance := D.totalInsurance + minU (minU sf M.buffer) M.insFronted,
                        totalResidual := D.totalResidual +
                          (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
          M' = { M with buffer := M.buffer - minU sf M.buffer,
                        cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer,
                        insFronted := M.insFronted - minU (minU sf M.buffer) M.insFronted,
                        insurance := M.insurance + minU (minU sf M.buffer) M.insFronted,
                        cumRepaid := M.cumRepaid + minU (minU sf M.buffer) M.insFronted,
                        realizedPool := M.realizedPool +
                          (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
          bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧
          (MktPnlSolvent M → MktPnlSolvent M'))) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold writeOffShortfall at h
  by_cases hs0 : (sf == 0) = true
  · simp only [hs0, ↓reduceIte] at h
    obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have := eq_of_beq hs0
    exact ⟨hr0.trans this.symm, Or.inl ⟨this, c⟩⟩
  · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at h
    cases allowBankrupt
    · simp only [Bool.not_false, ↓reduceIte] at h
      obtain ⟨_, _, hk, _⟩ := (bind_ok_iff _ _ _ _ _).mp h
      exact absurd hk (fun hk => (fail_ok_iff _ _ _ _).mp hk)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      getM Market.get_buffer_ok_iff
      try dsimp only at h
      have hmin := minU_toNat sf M.buffer
      generalize hcv : (if sf < M.buffer then sf else M.buffer) = cc at h
      have hcv' : cc = minU sf M.buffer := hcv.symm
      rw [← hcv'] at hmin ⊢
      have hne : sf ≠ 0 := fun hz => hs0 (by simp [hz])
      by_cases hcp : cc > 0
      · simp only [hcp, ↓reduceIte] at h
        sbM Market.read_after_sub_buffer
        sbD Dex.read_after_sub_totalBuffer
        have hB : cc.toNat ≤ M.buffer.toNat := by assumption
        have hBd : cc.toNat ≤ D.totalBuffer.toNat := by assumption
        getM Market.get_cumBadDebtPaid_ok_iff
        setM Market.read_after_set_cumBadDebtPaid
        bd
        obtain ⟨D2, M2, c2, hD2, hM2, -, hsum⟩ :=
          creditMarketFromLoser_spec f cc _ _ c.rd c.rm c.rh c.rl hk
        obtain ⟨hbR, -⟩ := creditMarketFromLoser_bounds f cc _ _ c.rd c.rm c.rh c.rl hk
        obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        refine ⟨hr0, Or.inr ⟨hne, rfl, _, _, c.trans c2, hD2, hM2, ?_, ?_, ?_⟩⟩
        · subst hD2
          unfold bucketSum; dsimp only at hsum ⊢
          rw [u64_sub_toNat hBd]; omega
        · subst hD2; rfl
        · subst hD2 hM2
          intro hs
          unfold MktPnlSolvent at hs ⊢; dsimp only at hbR ⊢
          have hmr := minU_toNat cc M.insFronted
          have hle : (minU cc M.insFronted).toNat ≤ cc.toNat := by omega
          have hleF : (minU cc M.insFronted).toNat ≤ M.insFronted.toNat := by omega
          have hsub := u64_sub_toNat hle
          rw [u64_sub_toNat hleF, u64_add_toNat (by omega), hsub]
          omega
      · simp only [hcp, ↓reduceIte] at h
        obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        have hz := u64_eq_zero_of_not_pos hcp
        subst hz
        refine ⟨hr0, Or.inr ⟨hne, rfl, _, _, c, by simp [minU_zero_left], by simp [minU_zero_left], ?_, ?_, ?_⟩⟩
        · simp
        · simp
        · intro hs; simpa [minU_zero_left] using hs


end

section


open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels

set_option hygiene false in
/-- Checked-add step (`checkedAdd64` is pure): binds the result `v`, its value equation and no-overflow fact. -/
macro "ck" : tactic => `(tactic| (bd; obtain ⟨hn, hv, hvn, rfl⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hk; subst hv))

/-- Leg's effective quantity at the Nat level (exact ceiling `⌈rawB · oi / raw⌉`). -/
def effNat (L : Leg) (M : Market) : Nat :=
  if L.side = SIDE_FLAT ∨ L.rawBasis = 0 then 0
  else
    let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
    let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
    if raw = 0 then 0 else if oi ≥ raw then L.rawBasis.toNat
    else (L.rawBasis.toNat * oi.toNat + raw.toNat - 1) / raw.toNat

/-- `isActivePos`-floored margin requirement (`bps` = `mmBps` or `imBps`), including post-ADL keeper dust cushion. -/
def newMarginNat (L : Leg) (M : Market) (bps : UInt64) : Nat :=
  let oi  := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  if (L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat) ∧
      marginAdlFloorNat (effNat L M) oi.toNat raw.toNat M.markPrice.toNat bps.toNat M.minMm.toNat < M.minMm.toNat
  then M.minMm.toNat else marginAdlFloorNat (effNat L M) oi.toNat raw.toNat M.markPrice.toNat bps.toNat M.minMm.toNat

/-- Rebalance of the leg's isolated `lockedMm` against free capital: `(lockedMm', capital', totalLockedMm')`. -/
def lockRebal (oldLock newMm cap tlm : UInt64) : UInt64 × UInt64 × UInt64 :=
  if oldLock > newMm then (newMm, cap + (oldLock - newMm), tlm - (oldLock - newMm))
  else if newMm > oldLock then
    (if minU (newMm - oldLock) cap > 0
     then (oldLock + minU (newMm - oldLock) cap, cap - minU (newMm - oldLock) cap,
           tlm + minU (newMm - oldLock) cap)
     else (oldLock, cap, tlm))
  else (oldLock, cap, tlm)


/-- Conservation facts of the `lockedMm` ↔ `capital` rebalance. -/
def LockFacts (oldLock newMm cap tlm : UInt64) : Prop :=
  (lockRebal oldLock newMm cap tlm).2.1.toNat + (lockRebal oldLock newMm cap tlm).2.2.toNat = cap.toNat + tlm.toNat ∧
  (lockRebal oldLock newMm cap tlm).2.2.toNat + oldLock.toNat = tlm.toNat + (lockRebal oldLock newMm cap tlm).1.toNat

theorem lockFacts_A {oldLock newMm cap tlm : UInt64} (hA : oldLock > newMm)
    (hle : (oldLock - newMm).toNat ≤ tlm.toNat) (hno : cap.toNat + (oldLock - newMm).toNat < 2 ^ 64) :
    LockFacts oldLock newMm cap tlm := by
  have hg := UInt64.lt_iff_toNat_lt.mp hA
  have hs := u64_sub_toNat (x := oldLock) (y := newMm) (by omega)
  unfold LockFacts lockRebal; simp only [hA, ↓reduceIte]
  rw [u64_add_toNat hno, u64_sub_toNat hle]; omega

theorem lockFacts_C {oldLock newMm cap tlm : UInt64} (hA : ¬ oldLock > newMm) (hB : ¬ newMm > oldLock) :
    LockFacts oldLock newMm cap tlm := by
  unfold LockFacts lockRebal; simp only [hA, hB, ↓reduceIte]; exact ⟨trivial, trivial⟩

theorem lockFacts_B {oldLock newMm cap tlm : UInt64} (hA : ¬ oldLock > newMm) (hB : newMm > oldLock)
    (hT : minU (newMm - oldLock) cap > 0) (hno : tlm.toNat + (minU (newMm - oldLock) cap).toNat < 2 ^ 64) :
    LockFacts oldLock newMm cap tlm := by
  have h1 := mt UInt64.lt_iff_toNat_lt.mpr hA; have h2 := UInt64.lt_iff_toNat_lt.mp hB
  have hs := u64_sub_toNat (x := newMm) (y := oldLock) (by simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt] at *; omega)
  have hm := minU_toNat (newMm - oldLock) cap
  unfold LockFacts lockRebal; simp only [hA, hB, hT, ↓reduceIte]
  have hl1 := newMm.toNat_lt
  have hle : (minU (newMm - oldLock) cap).toNat ≤ cap.toNat := by omega
  have hle2 : (minU (newMm - oldLock) cap).toNat ≤ (newMm - oldLock).toNat := by omega
  rw [u64_sub_toNat hle, u64_add_toNat hno, u64_add_toNat (by omega)]; omega

theorem lockFacts_B0 {oldLock newMm cap tlm : UInt64} (hA : ¬ oldLock > newMm) (hB : newMm > oldLock)
    (hT : ¬ minU (newMm - oldLock) cap > 0) : LockFacts oldLock newMm cap tlm := by
  unfold LockFacts lockRebal; simp only [hA, hB, hT, ↓reduceIte]
  exact ⟨trivial, trivial⟩

/-- `newMm` computed by the kernel, in Nat form. -/
theorem newMargin_toNat {L : Leg} {M : Market} {bps eff n0 newMm : UInt64}
    (heff : eff.toNat = effNat L M)
    (hq : n0.toNat = marginAdlFloorNat eff.toNat (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
            (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
            M.markPrice.toNat bps.toNat M.minMm.toNat)
    (hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
            then M.minMm else n0) = newMm) : newMm.toNat = newMarginNat L M bps := by
  subst hNM
  unfold newMarginNat
  dsimp only
  rw [← heff, ← hq]
  by_cases hc : (L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat) ∧ n0.toNat < M.minMm.toNat
  · have h1 : (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt,
        UInt64.lt_iff_toNat_lt]
      exact ⟨⟨hc.1.1, hc.1.2⟩, hc.2⟩
    have h3 : (L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat) ∧ n0.toNat < M.minMm.toNat := hc
    simp only [h1, hc.1.1, hc.1.2, hc.2, and_true, ne_eq, not_false_eq_true, ↓reduceIte]
  · have h1 : ¬ (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt,
        UInt64.lt_iff_toNat_lt]
      intro h; exact hc ⟨⟨h.1.1, h.1.2⟩, h.2⟩
    simp only [h1, hc, ↓reduceIte, Bool.false_eq_true]


theorem tot_nat {tot old new : UInt64} (hn : (if tot ≥ old then tot - old else 0).toNat + new.toNat < 2 ^ 64)
    (hle : old.toNat ≤ tot.toNat) :
    ((if tot ≥ old then tot - old else 0) + new).toNat + old.toNat = tot.toNat + new.toNat := by
  have hg : tot ≥ old := UInt64.le_iff_toNat_le.mpr hle
  simp only [hg, ↓reduceIte] at hn ⊢
  rw [u64_sub_toNat hle] at hn
  rw [u64_add_toNat (by rw [u64_sub_toNat hle]; exact hn), u64_sub_toNat hle]; omega

theorem syncLegMargins_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    ∃ newMm newIm : UInt64,
      newMm.toNat = newMarginNat L M M.mmBps ∧ newIm.toNat = newMarginNat L M M.imBps ∧
      Ctx s s' d m p (legPtrAt p slotIdx) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + newMm,
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + newIm,
                 capital := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).2.1,
                 totalLockedMm := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := newMm, cachedIm := newIm, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
                 lockedMm := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm newMm H.capital H.totalLockedMm ∧
      (L.cachedMm.toNat ≤ H.totalMm.toNat →
        ((if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + newMm).toNat + L.cachedMm.toNat
          = H.totalMm.toNat + newMm.toNat) ∧
      (L.cachedIm.toNat ≤ H.totalIm.toNat →
        ((if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + newIm).toNat + L.cachedIm.toNat
          = H.totalIm.toNat + newIm.toNat) ∧
      (∃ sm : SvmState, StackStep s sm 40) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold syncLegMargins at h
  dsimp only at h
  getL Leg.get_cachedMm_ok_iff
  getL Leg.get_cachedIm_ok_iff
  getL Leg.get_side_ok_iff
  getL Leg.get_rawBasis_ok_iff
  obtain ⟨oiS, s_oi, hkOi, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hoiS, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkOi
  obtain ⟨rawS, s_raw, hkRaw, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
  obtain ⟨hrawS, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkRaw
  have hoiEq : oiS = (if L.side = SIDE_LONG then M.oiLong else M.oiShort) := by
    rw [hoiS, ← c.rm]; by_cases hL : L.side = SIDE_LONG
    · simp only [hL, ↓reduceIte, beq_self_eq_true]; rfl
    · simp only [hL, ↓reduceIte, beq_eq_false_iff_ne.mpr hL, Bool.false_eq_true]; rfl
  have hrawEq : rawS = (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) := by
    rw [hrawS, ← c.rm]; by_cases hL : L.side = SIDE_LONG
    · simp only [hL, ↓reduceIte, beq_self_eq_true]; rfl
    · simp only [hL, ↓reduceIte, beq_eq_false_iff_ne.mpr hL, Bool.false_eq_true]; rfl
  subst hoiEq hrawEq
  obtain ⟨eff, s_eff, hkEff, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
  obtain ⟨hqEff, hs⟩ := activeEffQty_spec (hSp.mono (by omega)) hkEff
  have hq0 : eff.toNat = effNat L M := by
    rw [hqEff]; unfold effNat
    by_cases hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
    · have hact' : L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat := by
        simpa [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] using hact
      have hne : ¬ (L.side = SIDE_FLAT ∨ L.rawBasis = 0) := fun hh => by
        rcases hh with h0 | h0
        · exact hact'.1 h0
        · rw [h0] at hact'; exact Nat.lt_irrefl 0 hact'.2
      simp only [hact, hne, ↓reduceIte]
    · have hflat : L.side = SIDE_FLAT ∨ L.rawBasis = 0 := by
        by_cases hs0 : L.side = SIDE_FLAT
        · exact Or.inl hs0
        · right
          by_cases hr0 : L.rawBasis = 0
          · exact hr0
          · exfalso; apply hact
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
            exact ⟨hs0, Nat.pos_of_ne_zero (fun hz => hr0 (UInt64.toNat_inj.mp (by rw [hz]; rfl)))⟩
      simp only [hact, hflat, Bool.false_eq_true, ↓reduceIte]
  have c := c.stackOnly f hs.2.1
  clear h h1 h2; have h := h3; clear h3
  getM Market.get_markPrice_ok_iff
  getM Market.get_minMm_ok_iff
  getM Market.get_mmBps_ok_iff
  obtain ⟨newMm0, s_mm, hkMm, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hR : StackRoom _ 32 := StackStep.room_after (need := 32) (k := 8) (hSp.mono (by omega)) hs.1
  have hs0 := hs
  obtain ⟨hq1, hs1⟩ := computeMarginWithAdlFloor_spec (hR.mono (by omega)) hkMm
  have c := c.stackOnly f hs1.2.1
  have hR2 : StackRoom _ 16 := StackStep.room_after (need := 16) (k := 16) hR hs1.1
  clear h; have h := h4; clear h4
  getM Market.get_imBps_ok_iff
  obtain ⟨newIm0, s_im, hkIm, h5⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hq2, hs2⟩ := computeMarginWithAdlFloor_spec hR2 hkIm
  have c := c.stackOnly f hs2.2.1
  clear h; have h := h5; clear h5
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (newMm0 < M.minMm)) = true then M.minMm else newMm0) = newMm at h
  generalize hNI : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (newIm0 < M.minMm)) = true then M.minMm else newIm0) = newIm at h
  getH PortfolioHeader.get_totalMm_ok_iff
  getH PortfolioHeader.get_totalIm_ok_iff
  ck
  ck
  setH PortfolioHeader.read_after_set_totalMm
  setH PortfolioHeader.read_after_set_totalIm
  setL Leg.read_after_set_cachedMm
  setL Leg.read_after_set_cachedIm
  setL Leg.read_after_set_lastRefreshSlot
  setL Leg.read_after_set_bankruptMark
  getM Market.get_lastOracleSlot_ok_iff
  setL Leg.read_after_set_postOracle
  getL Leg.get_lockedMm_ok_iff
  dsimp only at h
  have hMm := newMargin_toNat (L := L) (M := M) (bps := M.mmBps) hq0 hq1 hNM
  have hIm := newMargin_toNat (L := L) (M := M) (bps := M.imBps) hq0 hq2 hNI
  have hSt : StackStep _ _ 40 := (hs0.1.trans hs1.1).trans hs2.1
  by_cases hA : L.lockedMm > newMm
  · simp only [hA, ↓reduceIte] at h
    setL Leg.read_after_set_lockedMm
    sbH PortfolioHeader.read_after_sub_totalLockedMm
    adH PortfolioHeader.read_after_add_capital
    fin
    dsimp only at *
    refine ⟨newMm, newIm, hMm, hIm, ?_, lockFacts_A hA (by omega) (by omega),
      fun hle => tot_nat (by assumption) hle, fun hle => tot_nat (by assumption) hle, _, hSt⟩
    simp only [lockRebal, hA, ↓reduceIte]
    exact c
  · simp only [hA, ↓reduceIte] at h
    by_cases hB : newMm > L.lockedMm
    · simp only [hB, ↓reduceIte] at h
      getH PortfolioHeader.get_capital_ok_iff
      dsimp only at h
      generalize hTU : (if newMm - L.lockedMm < H.capital then newMm - L.lockedMm else H.capital) = topUp at h
      have hmu : minU (newMm - L.lockedMm) H.capital = topUp := hTU
      by_cases hT : topUp > 0
      · simp only [hT, ↓reduceIte] at h
        setH PortfolioHeader.read_after_set_capital
        adH PortfolioHeader.read_after_add_totalLockedMm
        obtain ⟨r, w⟩ := Leg.read_after_set_lockedMm _ _ _ _ f.vl h
        rw [c.rl] at r
        have c := c.wL f (by decide) (by decide) r w
        dsimp only at *
        refine ⟨newMm, newIm, hMm, hIm, ?_, lockFacts_B hA hB (by rw [hmu]; exact hT) (by rw [hmu]; omega),
          fun hle => tot_nat (by assumption) hle, fun hle => tot_nat (by assumption) hle, _, hSt⟩
        simp only [lockRebal, hA, hB, hmu, hT, ↓reduceIte]
        exact c
      · simp only [hT, ↓reduceIte] at h
        fin
        dsimp only at *
        refine ⟨newMm, newIm, hMm, hIm, ?_, lockFacts_B0 hA hB (by rw [hmu]; exact hT),
          fun hle => tot_nat (by assumption) hle, fun hle => tot_nat (by assumption) hle, _, hSt⟩
        simp only [lockRebal, hA, hB, hmu, hT, ↓reduceIte]
        exact c
    · simp only [hB, ↓reduceIte] at h
      fin
      dsimp only at *
      refine ⟨newMm, newIm, hMm, hIm, ?_, lockFacts_C hA hB,
        fun hle => tot_nat (by assumption) hle, fun hle => tot_nat (by assumption) hle, _, hSt⟩
      simp only [lockRebal, hA, hB, ↓reduceIte]
      exact c

/-! ### Leg-array sums and the exact `Σ` invariants -/

/-- `Σ_{j<8} f(leg j).toNat` over the portfolio's leg array. -/
def legSum (f : Leg → UInt64) (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat).sum

/-- `Σ cachedMm`. -/
abbrev sumCachedMm (s : SvmState) (p : Ptr) : Nat := legSum Leg.cachedMm s p
/-- `Σ cachedIm`. -/
abbrev sumCachedIm (s : SvmState) (p : Ptr) : Nat := legSum Leg.cachedIm s p
/-- `Σ lockedMm`. -/
abbrev sumLockedMm (s : SvmState) (p : Ptr) : Nat := legSum Leg.lockedMm s p

theorem sum_update (g g' : Nat → Nat) (i : Nat) :
    ∀ n, i < n → (∀ j, j < n → j ≠ i → g' j = g j) →
      ((List.range n).map g').sum + g i = ((List.range n).map g).sum + g' i := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hi hj
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    by_cases hin : i = n
    · subst hin
      have : ((List.range i).map g').sum = ((List.range i).map g).sum := by
        congr 1
        apply List.map_congr_left
        intro j hjm
        have := List.mem_range.mp hjm
        exact hj j (by omega) (by omega)
      omega
    · have := ih (by omega) (fun j hjl hne => hj j (by omega) hne)
      have := hj n (by omega) (fun e => hin e.symm)
      omega

theorem le_sum (g : Nat → Nat) (i : Nat) (hi : i < 8) :
    g i ≤ ((List.range 8).map g).sum := by
  have := sum_update g (fun j => if j = i then 0 else g j) i 8 hi
    (fun j _ hne => by simp [hne])
  simp at this
  omega

theorem ofNat_toNat' {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat = j := by
  exact UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)

theorem legSum_ge (f : Leg → UInt64) (s : SvmState) (p : Ptr) {i : UInt64} (hi : i.toNat < 8) :
    (f (Leg.read s (legPtrAt p i))).toNat ≤ legSum f s p := by
  have := le_sum (fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat) i.toNat hi
  simpa only [UInt64.ofNat_toNat, legSum] using this

theorem ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  rw [ofNat_toNat' hj]; exact hj

theorem ofNat_ne {j : Nat} {i : UInt64} (hj : j < 8) (hne : j ≠ i.toNat) : UInt64.ofNat j ≠ i := by
  intro e; apply hne; rw [← e, ofNat_toNat' hj]

/-- Exact `Σ` invariants after `syncLegMargins`: if the header totals equal the leg-array sums before,
    they equal them after; `capital + totalLockedMm` is bit-for-bit invariant; other legs are untouched. -/
theorem syncLegMargins_sums {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    ((PortfolioHeader.read s p).totalMm.toNat = sumCachedMm s p → (PortfolioHeader.read s' p).totalMm.toNat = sumCachedMm s' p) ∧
    ((PortfolioHeader.read s p).totalIm.toNat = sumCachedIm s p → (PortfolioHeader.read s' p).totalIm.toNat = sumCachedIm s' p) ∧
    ((PortfolioHeader.read s p).totalLockedMm.toNat = sumLockedMm s p → (PortfolioHeader.read s' p).totalLockedMm.toNat = sumLockedMm s' p) ∧
    (PortfolioHeader.read s' p).capital.toNat + (PortfolioHeader.read s' p).totalLockedMm.toNat = (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨newMm, newIm, -, -, c, hLF, hMt, hIt, -⟩ :=
    syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  have hoth : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
      Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c
  have hsum : ∀ (f : Leg → UInt64) (v : Nat), (f (Leg.read s' (legPtrAt p slotIdx))).toNat = v →
      legSum f s' p + (f (Leg.read s (legPtrAt p slotIdx))).toNat = legSum f s p + v := by
    intro f v hv
    have := sum_update (fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat)
      (fun j => (f (Leg.read s' (legPtrAt p (UInt64.ofNat j)))).toNat) slotIdx.toNat 8 hi
      (fun j hj hne => by simp only [hoth _ (ofNat_lt8 hj) (ofNat_ne hj hne)])
    simp only [UInt64.ofNat_toNat] at this
    rw [hv] at this
    exact this
  have hrh := c.rh
  have hrl := c.rl
  refine ⟨?_, ?_, ?_, ?_, hoth⟩
  · intro hT
    have hle := legSum_ge Leg.cachedMm s p hi
    have e := hsum Leg.cachedMm newMm.toNat (by rw [hrl])
    unfold sumCachedMm at hT ⊢
    have e2 := hMt (by omega)
    change (PortfolioHeader.read s' p).totalMm.toNat = _
    rw [hrh]; dsimp only; omega
  · intro hT
    have hle := legSum_ge Leg.cachedIm s p hi
    have e := hsum Leg.cachedIm newIm.toNat (by rw [hrl])
    unfold sumCachedIm at hT ⊢
    have e2 := hIt (by omega)
    change (PortfolioHeader.read s' p).totalIm.toNat = _
    rw [hrh]; dsimp only; omega
  · intro hT
    have e := hsum Leg.lockedMm (lockRebal (Leg.read s (legPtrAt p slotIdx)).lockedMm newMm
      (PortfolioHeader.read s p).capital (PortfolioHeader.read s p).totalLockedMm).1.toNat (by rw [hrl])
    have := hLF.2
    unfold sumLockedMm at hT ⊢
    change (PortfolioHeader.read s' p).totalLockedMm.toNat = _
    rw [hrh]; dsimp only; omega
  · change (PortfolioHeader.read s' p).capital.toNat + (PortfolioHeader.read s' p).totalLockedMm.toNat = _
    rw [hrh]; dsimp only; exact hLF.1


end

section


open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator Percolator.Core.Kernels

theorem ite_bind_unit {β : Type} (c : Prop) [Decidable c] (A : SolanaM Unit) (k : Unit → SolanaM β) :
    ((if c then A else pure ()) >>= k) = (if c then A >>= k else k ()) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  rfl

theorem sbind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  change SolanaM.bind (SolanaM.bind m f) g s = SolanaM.bind m (fun a => SolanaM.bind (f a) g) s
  unfold SolanaM.bind
  cases m s <;> rfl

theorem spure_bind {α β : Type} (a : α) (f : α → SolanaM β) : ((pure a : SolanaM α) >>= f) = f a := rfl

def burnStep (m : Ptr) (pb : UInt64) : SolanaM Unit :=
  if pb > 0 then (do let _ ← Market.sub_totalPosPnl m pb; pure ()) else pure ()
def freeStep (p : Ptr) (freeCap fd : UInt64) : SolanaM Unit :=
  if fd > 0 then PortfolioHeader.set_capital p (freeCap - fd) else pure ()
def lockStep (p lp : Ptr) (legLock ld : UInt64) : SolanaM Unit :=
  if ld > 0 then (do Leg.set_lockedMm lp (legLock - ld); let _ ← PortfolioHeader.sub_totalLockedMm p ld; pure ())
  else pure ()
def capStep (d m : Ptr) (capDeb : UInt64) : SolanaM Unit :=
  if capDeb > 0 then (do let _ ← Dex.sub_totalCapital d capDeb; creditMarketFromLoser d m capDeb) else pure ()

def sflModel (d m p lp : Ptr) (posPnl loss : UInt64) (ab : Bool) : SolanaM (UInt64 × UInt64) := do
  let pb := if loss < posPnl then loss else posPnl
  burnStep m pb
  let freeCap ← PortfolioHeader.get_capital p
  let fd := if loss - pb < freeCap then loss - pb else freeCap
  freeStep p freeCap fd
  let legLock ← Leg.get_lockedMm lp
  let ld := if (loss - pb) - fd < legLock then (loss - pb) - fd else legLock
  lockStep p lp legLock ld
  let sf ← writeOffShortfall d m (((loss - pb) - fd) - ld) ab
  capStep d m (fd + ld)
  return (posPnl - pb, sf)

theorem sfl_eq_model (d m p lp : Ptr) (posPnl loss : UInt64) (ab : Bool) :
    settleFirewallLoss d m p lp posPnl loss ab = sflModel d m p lp posPnl loss ab := by
  unfold settleFirewallLoss sflModel burnStep freeStep lockStep capStep
  simp only [ite_bind_unit, sbind_assoc, spure_bind]

theorem burnStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pb : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : burnStep m pb s = .ok () s1) :
    ∃ M', Ctx s0 s1 d m p lp D M' H L ∧ M' = { M with totalPosPnl := M.totalPosPnl - pb } ∧
      pb.toNat ≤ M.totalPosPnl.toNat := by
  unfold burnStep at h
  by_cases hq : pb > 0
  · simp only [hq, ↓reduceIte] at h
    sbM Market.read_after_sub_totalPosPnl
    fin
    exact ⟨_, c, rfl, by omega⟩
  · simp only [hq, ↓reduceIte] at h
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have hz := u64_eq_zero_of_not_pos hq
    subst hz
    exact ⟨_, c, by simp, by simp⟩

theorem freeStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (freeCap fd : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (hfc : freeCap = H.capital) (h : freeStep p freeCap fd s = .ok () s1) :
    ∃ H', Ctx s0 s1 d m p lp D M H' L ∧ H' = { H with capital := H.capital - fd } := by
  unfold freeStep at h
  subst hfc
  by_cases hq : fd > 0
  · simp only [hq, ↓reduceIte] at h
    obtain ⟨r, w⟩ := PortfolioHeader.read_after_set_capital _ _ _ _ f.vp h
    rw [c.rh] at r
    exact ⟨_, c.wH f (by decide) (by decide) r w, rfl⟩
  · simp only [hq, ↓reduceIte] at h
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have hz := u64_eq_zero_of_not_pos hq
    subst hz
    exact ⟨_, c, by simp⟩

theorem lockStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (legLock ld : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (hll : legLock = L.lockedMm) (h : lockStep p lp legLock ld s = .ok () s1) :
    ∃ H' L', Ctx s0 s1 d m p lp D M H' L' ∧ H' = { H with totalLockedMm := H.totalLockedMm - ld } ∧
      L' = { L with lockedMm := L.lockedMm - ld } ∧ (ld > 0 → ld.toNat ≤ H.totalLockedMm.toNat) := by
  unfold lockStep at h
  subst hll
  by_cases hq : ld > 0
  · simp only [hq, ↓reduceIte] at h
    setL Leg.read_after_set_lockedMm
    sbH PortfolioHeader.read_after_sub_totalLockedMm
    fin
    exact ⟨_, _, c, rfl, rfl, fun _ => by omega⟩
  · simp only [hq, ↓reduceIte] at h
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have hz := u64_eq_zero_of_not_pos hq
    subst hz
    exact ⟨_, _, c, by simp, by simp, fun h => absurd h hq⟩

theorem capStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : capStep d m capDeb s = .ok () s1) :
    ∃ D' M', Ctx s0 s1 d m p lp D' M' H L ∧ capDeb.toNat ≤ D.totalCapital.toNat ∧
      D' = { D with totalCapital := D.totalCapital - capDeb,
                    totalInsurance := D.totalInsurance + minU capDeb M.insFronted,
                    totalResidual := D.totalResidual + (capDeb - minU capDeb M.insFronted) } ∧
      M' = { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                    insurance := M.insurance + minU capDeb M.insFronted,
                    cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                    realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧
      (MktPnlSolvent M → MktPnlSolvent M') := by
  unfold capStep at h
  by_cases hq : capDeb > 0
  · simp only [hq, ↓reduceIte] at h
    sbD Dex.read_after_sub_totalCapital
    have hCap : capDeb.toNat ≤ D.totalCapital.toNat := by assumption
    obtain ⟨D2, M2, c2, hD2, hM2, -, hsum⟩ :=
      creditMarketFromLoser_spec f capDeb _ _ c.rd c.rm c.rh c.rl h
    obtain ⟨hbR, -⟩ := creditMarketFromLoser_bounds f capDeb _ _ c.rd c.rm c.rh c.rl h
    subst hD2 hM2
    refine ⟨_, _, c.trans c2, hCap, rfl, rfl, ?_, rfl, ?_⟩
    · unfold bucketSum; dsimp only at hsum ⊢
      rw [u64_sub_toNat hCap]; omega
    · intro hs
      unfold MktPnlSolvent at hs ⊢; dsimp only at hbR ⊢
      have hmr := minU_toNat capDeb M.insFronted
      have hle : (minU capDeb M.insFronted).toNat ≤ capDeb.toNat := by omega
      have hleF : (minU capDeb M.insFronted).toNat ≤ M.insFronted.toNat := by omega
      have hsub := u64_sub_toNat hle
      rw [u64_sub_toNat hleF, u64_add_toNat (by omega), hsub]
      omega
  · simp only [hq, ↓reduceIte] at h
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have hz := u64_eq_zero_of_not_pos hq
    subst hz
    refine ⟨_, _, c, by simp, by simp [minU_zero_left], by simp [minU_zero_left], ?_, by simp, ?_⟩
    · simp
    · intro hs; simpa [minU_zero_left] using hs

theorem minU_zero_right (x : UInt64) : minU x 0 = 0 := by
  unfold minU
  by_cases h : x < 0
  · exact absurd h (by rw [UInt64.lt_iff_toNat_lt]; simp)
  · simp [h]

/-- `writeOffShortfall_spec` with the `sf = 0` / `sf ≠ 0` disjunction unified into one set of exact records. -/
theorem writeOff_unified {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (sf ret : UInt64)
    (allowBankrupt : Bool) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : writeOffShortfall d m sf allowBankrupt s = .ok ret s1) :
    ret = sf ∧ (sf ≠ 0 → allowBankrupt = true) ∧
    ∃ D' M', Ctx s0 s1 d m p lp D' M' H L ∧
      D' = { D with totalBuffer := D.totalBuffer - minU sf M.buffer,
                    totalInsurance := D.totalInsurance + minU (minU sf M.buffer) M.insFronted,
                    totalResidual := D.totalResidual +
                      (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
      M' = { M with buffer := M.buffer - minU sf M.buffer,
                    cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer,
                    insFronted := M.insFronted - minU (minU sf M.buffer) M.insFronted,
                    insurance := M.insurance + minU (minU sf M.buffer) M.insFronted,
                    cumRepaid := M.cumRepaid + minU (minU sf M.buffer) M.insFronted,
                    realizedPool := M.realizedPool +
                      (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧
      (MktPnlSolvent M → MktPnlSolvent M') := by
  obtain ⟨hr, hcase⟩ := writeOffShortfall_spec f sf ret allowBankrupt s s1 c.rd c.rm c.rh c.rl h
  refine ⟨hr, ?_⟩
  rcases hcase with ⟨hz, c2⟩ | ⟨hne, hab, D', M', c2, hD, hM, hb, hv, hs⟩
  · subst hz
    refine ⟨fun h => absurd rfl h, _, _, c.trans c2, ?_, ?_, ?_, rfl, fun h => h⟩
    · simp [minU_zero_left]
    · simp [minU_zero_left]
    · simp
  · exact ⟨fun _ => hab, _, _, c.trans c2, hD, hM, hb, hv, hs⟩

theorem settleFirewallLoss_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L)
    (h : settleFirewallLoss d m p lp posPnl loss allowBankrupt s = .ok ret s') :
    let pb := minU loss posPnl
    let fd := minU (loss - pb) H.capital
    let ld := minU ((loss - pb) - fd) L.lockedMm
    ret.1 = posPnl - pb ∧ ret.2 = ((loss - pb) - fd) - ld ∧
    (ret.2 ≠ 0 → allowBankrupt = true) ∧
    pb.toNat ≤ M.totalPosPnl.toNat ∧
    ∃ D' M' H' L', Ctx s s' d m p lp D' M' H' L' ∧
      H' = { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld } ∧
      L' = { L with lockedMm := L.lockedMm - ld } ∧
      D'.totalCapital = D.totalCapital - (fd + ld) ∧ D'.vaultBalance = D.vaultBalance ∧
      D'.totalRewards = D.totalRewards ∧
      M'.totalPosPnl = M.totalPosPnl - pb ∧
      bucketSum D' = bucketSum D ∧ (Cons5 D → Cons5 D') ∧
      (MktPnlSolvent M → MktPnlSolvent M') ∧
      (ret.2 ≠ 0 → H'.capital = 0 ∧ L'.lockedMm = 0) := by
  intro pb fd ld
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model] at h
  unfold sflModel at h
  dsimp only at h
  generalize hpb : (if loss < posPnl then loss else posPnl) = pb' at h
  have hpbE : pb' = pb := hpb.symm
  subst hpbE
  bd
  obtain ⟨M1, c, hM1, hpbLe⟩ := burnStep_spec f pb c hk
  getH PortfolioHeader.get_capital_ok_iff
  generalize hfd : (if loss - pb < H.capital then loss - pb else H.capital) = fd' at h
  have hfdE : fd' = fd := hfd.symm
  subst hfdE
  bd
  obtain ⟨H2, c, hH2⟩ := freeStep_spec f _ fd c rfl hk
  getL Leg.get_lockedMm_ok_iff
  generalize hld : (if (loss - pb) - fd < L.lockedMm then (loss - pb) - fd else L.lockedMm) = ld' at h
  have hldE : ld' = ld := hld.symm
  subst hldE
  bd
  obtain ⟨H3, L3, c, hH3, hL3, hldH⟩ := lockStep_spec f _ ld c rfl hk
  bd
  obtain ⟨hret, hab, D2, M2, c, hD2, hM2, hb2, hv2, hs2⟩ := writeOff_unified f _ _ allowBankrupt c hk
  bd
  obtain ⟨D3, M3, c, hCap, hD3, hM3, hb3, hv3, hs3⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  subst hr0 hret
  subst hD2 hM2 hD3 hM3 hM1 hH2 hH3 hL3
  have hpbn : pb.toNat = min loss.toNat posPnl.toNat := minU_toNat _ _
  have hsub1 : (loss - pb).toNat = loss.toNat - pb.toNat := u64_sub_toNat (by omega)
  have hfdn : fd.toNat = min (loss - pb).toNat H.capital.toNat := minU_toNat _ _
  have hs2n : ((loss - pb) - fd).toNat = (loss - pb).toNat - fd.toNat := u64_sub_toNat (by omega)
  have hldn : ld.toNat = min ((loss - pb) - fd).toNat L.lockedMm.toNat := minU_toNat _ _
  have hs3n : (((loss - pb) - fd) - ld).toNat = ((loss - pb) - fd).toNat - ld.toNat :=
    u64_sub_toNat (by omega)
  refine ⟨rfl, rfl, hab, hpbLe, _, _, _, _, c, rfl, rfl, rfl, rfl, rfl, rfl, hb3.trans hb2, ?_, ?_, ?_⟩
  · intro h5; unfold Cons5 at h5 ⊢; rw [hb3, hb2, hv3, hv2]; exact h5
  · intro hs
    have hs1 : MktPnlSolvent { M with totalPosPnl := M.totalPosPnl - pb } := by
      unfold MktPnlSolvent at hs ⊢
      dsimp only
      rw [u64_sub_toNat hpbLe]; omega
    exact hs3 (hs2 hs1)
  · intro hne
    have hsf : 0 < (((loss - pb) - fd) - ld).toNat := by
      rcases Nat.eq_zero_or_pos (((loss - pb) - fd) - ld).toNat with hz | hp
      · exact absurd (UInt64.toNat_inj.mp (by simpa using hz)) hne
      · exact hp
    have hcap : fd.toNat ≤ H.capital.toNat := by omega
    have hlk : ld.toNat ≤ L.lockedMm.toNat := by omega
    refine ⟨?_, ?_⟩
    · dsimp only
      apply UInt64.toNat_inj.mp
      rw [u64_sub_toNat hcap]; simp only [UInt64.toNat_zero]; omega
    · dsimp only
      apply UInt64.toNat_inj.mp
      rw [u64_sub_toNat hlk]; simp only [UInt64.toNat_zero]; omega


end

section


open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator Percolator.Core.Kernels

set_option hygiene false in
/-- `Leg` getter step that keeps the pre-state name (`sx` is eliminated, not `s`). -/
macro "gtL " L:ident : tactic => `(tactic| (bd; obtain ⟨hv, hs⟩ := ($L _ _ _ _).mp hk; have hs' := hs.symm; subst hs'; rw [c.rl] at hv; subst hv))
set_option hygiene false in
/-- `Market` getter step that keeps the pre-state name. -/
macro "gtM " L:ident : tactic => `(tactic| (bd; obtain ⟨hv, hs⟩ := ($L _ _ _ _).mp hk; have hs' := hs.symm; subst hs'; rw [c.rm] at hv; subst hv))

/-! ### 1. Stack-pointer bookkeeping for single stores -/

theorem storeU8_sp {q o : UInt64} {v : UInt8} {s s' : SvmState} (h : storeU8 q o v s = .ok () s') :
    s'.stackSp = s.stackSp := by
  obtain rfl := (storeU8_ok_iff _ _ _ _ _ _).mp h; rfl

theorem storeU64_sp {q o v : UInt64} {s s' : SvmState} (h : storeU64 q o v s = .ok () s') :
    s'.stackSp = s.stackSp := by
  obtain rfl := (storeU64_ok_iff _ _ _ _ _ _).mp h
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]

theorem StackStep.of_sp {s s1 s2 : SvmState} {k : Nat} (h : StackStep s s1 k) (e : s2.stackSp = s1.stackSp) :
    StackStep s s2 k := by
  unfold StackStep at *; rw [e]; exact h

/-- Side condition: a kernel that never moves `stackSp` by more than `k` bytes. -/
def SpKeeps {α : Type} (m : SolanaM α) (k : Nat) : Prop := ∀ s a s', m s = .ok a s' → StackStep s s' k

/-! ### 2. `creditSatGain` -/

theorem satAddGain_toNat (a pp tp : UInt64) :
    (satAddGain a pp tp).toNat + tp.toNat ≤ 2 ^ 64 - 1 ∧ (satAddGain a pp tp).toNat ≤ a.toNat := by
  have eM : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have h1 := tp.toNat_lt
  have h2 := pp.toNat_lt
  have hT : (0xFFFFFFFFFFFFFFFF - tp).toNat = 2 ^ 64 - 1 - tp.toNat :=
    u64_sub_toNat (by rw [eM]; omega)
  have hP : (0xFFFFFFFFFFFFFFFF - pp).toNat = 2 ^ 64 - 1 - pp.toNat :=
    u64_sub_toNat (by rw [eM]; omega)
  unfold satAddGain
  dsimp only
  generalize 0xFFFFFFFFFFFFFFFF - pp = rp at *
  generalize 0xFFFFFFFFFFFFFFFF - tp = rt at *
  split <;> split <;> rename_i hx hy <;> simp only [UInt64.lt_iff_toNat_lt] at hx hy <;> omega

theorem creditSatGain_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl rawGain r : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : creditSatGain m posPnl rawGain s = .ok r s') :
    let gain := satAddGain rawGain posPnl M.totalPosPnl
    r = posPnl + gain ∧ s'.stackSp = s.stackSp ∧ gain.toNat + M.totalPosPnl.toNat ≤ 2 ^ 64 - 1 ∧
    Ctx s s' d m p lp D { M with totalPosPnl := M.totalPosPnl + gain } H L := by
  intro gain
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold creditSatGain at h
  getM Market.get_totalPosPnl_ok_iff
  bd
  obtain ⟨r1, w1⟩ := Market.read_after_set_totalPosPnl _ _ _ _ f.vm hk
  rw [c.rm] at r1
  have c := c.wM f (by decide) (by decide) r1 w1
  obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨hr, storeU64_sp hk, (satAddGain_toNat rawGain posPnl M.totalPosPnl).1, c⟩

/-! ### 3. Leg-sum update, winner normal form -/

/-- Replacing leg `i` (all other legs unchanged) shifts `legSum` by exactly the leg's own contribution. -/
theorem legSum_upd (f : Leg → UInt64) {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D M H L) :
    legSum f s' p + (f (Leg.read s (legPtrAt p i))).toNat = legSum f s p + (f (Leg.read s' (legPtrAt p i))).toNat := by
  have := sum_update (fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat)
    (fun j => (f (Leg.read s' (legPtrAt p (UInt64.ofNat j)))).toNat) i.toNat 8 hi
    (fun j hj hne => by
      rw [Ctx.other_leg pf hi (ofNat_lt8 hj) (ofNat_ne hj hne).symm c])
  unfold legSum
  simpa only [UInt64.ofNat_toNat] using this

theorem winner_norm {s s2 : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {pos ret : UInt64} (wo : WinnerOut s s2 d m p lp D M H L pos ret) :
    ∃ D2 M2 H2, Ctx s s2 d m p lp D2 M2 H2 L ∧ H2.totalLockedMm = H.totalLockedMm ∧
      bucketSum D2 = bucketSum D ∧ D2.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M2) := by
  rcases wo with ⟨-, c⟩ | ⟨-, -, D2, M2, H2, c, -, hb, hV, hsol, hf⟩
  · exact ⟨D, M, H, c, rfl, rfl, rfl, id⟩
  · refine ⟨D2, M2, H2, c, ?_, hb, hV, hsol⟩
    rcases hf with ⟨-, -, -, hH⟩ | ⟨-, -, hH⟩ <;> rw [hH]

/-- Common outcome shape of the settle tail (`realizeWinnerPnl` → `set_posPnl` → `syncLegMargins`). -/
def FinOut (d m p lp : Ptr) (s1 s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader)
    (r0 r : UInt64) : Prop :=
  r = r0 ∧ ∃ D' M' H' L', Ctx s1 s' d m p lp D' M' H' L' ∧ bucketSum D' = bucketSum D ∧
    D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
    (H.totalLockedMm.toNat = sumLockedMm s1 p → H'.totalLockedMm.toNat = sumLockedMm s' p)

/-- `realizeWinnerPnl` → store `posPnl` → `syncLegMargins`. -/
def tailK (d m p slotIdx curSlot pp r0 : UInt64) : SolanaM UInt64 := do
  let x ← realizeWinnerPnl d m p pp
  Leg.set_posPnl (legPtrAt p slotIdx) x
  syncLegMargins m p slotIdx curSlot
  pure r0

theorem tailK_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p slotIdx curSlot pp r0 s1 = .ok r s') :
    FinOut d m p (legPtrAt p slotIdx) s1 s' D M H r0 r := by
  have f := pf.leg hi
  unfold tailK at h
  obtain ⟨v, s2, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨D2, M2, H2, c, hlk, hb, hV, hsol⟩ := winner_norm
    (realizeWinnerPnl_spec f pp v s1 s2 hD hM hH hL (hSp.mono (by omega)) hk)
  have hst := hRW _ _ _ _ (hSp.mono (by omega)) hk
  obtain ⟨v3, s3, hk3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨r1, w1⟩ := Leg.read_after_set_posPnl _ _ _ _ f.vl hk3
  rw [c.rl] at r1
  have c := c.wL f (by decide) (by decide) r1 w1
  have hst3 : StackStep s1 s3 8 := StackStep.of_sp hst (storeU64_sp hk3)
  have hroom := StackStep.room_after hSp hst3
  obtain ⟨v4, s4, hk4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨newMm, newIm, -, -, c', -, -, -, -⟩ :=
    syncLegMargins_spec pf hi curSlot s3 s4 c.rd c.rm c.rh c.rl hroom hk4
  obtain ⟨-, -, hLk, -, -⟩ := syncLegMargins_sums pf hi curSlot s3 s4 hroom hk4
  obtain ⟨hr, hs4⟩ := (pure_ok_iff _ _ _ _).mp h
  subst hs4
  refine ⟨hr, _, _, _, _, c.trans c', hb, hV, hsol, ?_⟩
  intro hT
  have hs := legSum_upd Leg.lockedMm pf hi c
  rw [hL, c.rl] at hs
  rw [c.rh] at hLk
  have key := hLk (by
    rw [hlk, hT]
    unfold sumLockedMm at *
    dsimp only at hs
    omega)
  rw [c'.rh] at key
  exact key

/-- `set_entryK` followed by the tail. -/
def finK (d m p slotIdx curSlot kSide pp r0 : UInt64) : SolanaM UInt64 := do
  Leg.set_entryK (legPtrAt p slotIdx) kSide
  tailK d m p slotIdx curSlot pp r0

theorem finK_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot kSide pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p slotIdx curSlot kSide pp r0 s1 = .ok r s') :
    FinOut d m p (legPtrAt p slotIdx) s1 s' D M H r0 r := by
  have f := pf.leg hi
  have c : Ctx s1 s1 d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold finK at h
  obtain ⟨v, s2, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨r1, w1⟩ := Leg.read_after_set_entryK _ _ _ _ f.vl hk
  rw [c.rl] at r1
  have c := c.wL f (by decide) (by decide) r1 w1
  have hsp := storeU64_sp hk
  obtain ⟨hr, D', M', H', L', c', hb, hV, hsol, hlk⟩ :=
    tailK_spec pf hi curSlot pp r0 r s2 s' c.rd c.rm c.rh c.rl (by unfold StackRoom at *; rw [hsp]; exact hSp) hRW h
  refine ⟨hr, D', M', H', L', c.trans c', hb, hV, hsol, ?_⟩
  intro hT
  have hs := legSum_upd Leg.lockedMm pf hi c
  rw [hL, c.rl] at hs
  have := hlk (by
    unfold sumLockedMm at *
    dsimp only at hs ⊢
    omega)
  exact this

/-! ### 4. Prefix / suffix composition -/

/-- Outcome of the settle prefix (gain or loss accounting) up to the state before the tail. -/
def PreOut (d m p lp : Ptr) (s s1 : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg)
    (D1 : Dex) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg) (g : Nat) : Prop :=
  Ctx s s1 d m p lp D1 M1 H1 L1 ∧ bucketSum D1 = bucketSum D ∧ D1.vaultBalance = D.vaultBalance ∧
  (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤ M1.realizedPool.toNat + g) ∧
  (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
    H1.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L1.lockedMm.toNat)

/-- Whole-kernel conclusion (conservation form). `M1` is the market after the gain/loss prefix. -/
def MainConcl (d m p lp : Ptr) (s s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) : Prop :=
  ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg) (M1 : Market) (g : Nat),
    Ctx s s' d m p lp D' M' H' L' ∧ bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧
    (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤ M1.realizedPool.toNat + g) ∧
    (MktPnlSolvent M1 → MktPnlSolvent M') ∧
    (H.totalLockedMm.toNat = sumLockedMm s p → H'.totalLockedMm.toNat = sumLockedMm s' p)

theorem compose {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {s s1 s' : SvmState} {D D1 : Dex} {M M1 : Market} {H H1 : PortfolioHeader} {L L1 : Leg} {g : Nat}
    {r0 r : UInt64} (hL : Leg.read s (legPtrAt p slotIdx) = L)
    (pre : PreOut d m p (legPtrAt p slotIdx) s s1 D M H L D1 M1 H1 L1 g)
    (fin : FinOut d m p (legPtrAt p slotIdx) s1 s' D1 M1 H1 r0 r) :
    MainConcl d m p (legPtrAt p slotIdx) s s' D M H := by
  obtain ⟨c1, hb1, hV1, hsol1, hlk1⟩ := pre
  obtain ⟨-, D', M', H', L', c2, hb2, hV2, hsol2, hlk2⟩ := fin
  refine ⟨D', M', H', L', M1, g, c1.trans c2, hb2.trans hb1, hV2.trans hV1, hsol1, hsol2, ?_⟩
  intro hT
  have hs := legSum_upd Leg.lockedMm pf hi c1
  rw [hL, c1.rl] at hs
  have hge := legSum_ge Leg.lockedMm s p hi
  rw [hL] at hge
  apply hlk2
  have := hlk1 (by unfold sumLockedMm legSum at *; omega)
  unfold sumLockedMm at *
  omega

/-! ### 5. `settleAndRefreshLeg` -/

theorem ld_le (a b : UInt64) : (minU a b).toNat ≤ b.toNat := by rw [minU_toNat]; omega

theorem lockRel_loss (ld lk tot : UInt64) (hld : ld.toNat ≤ lk.toNat) (h : lk.toNat ≤ tot.toNat) :
    (tot - ld).toNat + lk.toNat = tot.toNat + (lk - ld).toNat := by
  rw [u64_sub_toNat (by omega), u64_sub_toNat (by omega)]; omega

theorem settleAndRefreshLeg_core {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (hSF : ∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb →
      sb.stackSp = sa.stackSp)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    MainConcl d m p (legPtrAt p slotIdx) s s' D M H ∧ (rr ≠ 0 → ab = true) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold settleAndRefreshLeg at h
  dsimp only at h
  gtL Leg.get_side_ok_iff
  gtL Leg.get_rawBasis_ok_iff
  gtL Leg.get_posPnl_ok_iff
  by_cases hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨kS, _, hkK, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨-, hsK⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkK
    have hsK' := hsK.symm; subst hsK'
    gtL Leg.get_entryK_ok_iff
    have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by unfold POS_SCALE K_SCALE; decide
    by_cases hg : kS > L.entryK
    · simp only [hg, ↓reduceIte] at h
      obtain ⟨rg, sA, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hstep⟩ := mulDiv64Sat_spec hdPos (hSp.mono (by omega)) hk1
      have c := c.stackOnly f hstep.2.1
      obtain ⟨pn, sB, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hspB, hgn, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      have h' : finK d m p slotIdx curSlot kS pn 0 _ = .ok rr s' := h
      have hst : StackStep s _ 8 := StackStep.of_sp hstep.1 hspB
      obtain ⟨hr, hF⟩ := finK_spec pf hi curSlot kS pn 0 rr _ s' c.rd c.rm c.rh c.rl
        (StackStep.room_after hSp hst) hRW h'
      refine ⟨compose (g := (satAddGain rg L.posPnl M.totalPosPnl).toNat) pf hi hL ⟨c, rfl, rfl, ?_, fun _ => by omega⟩ ⟨hr, hF⟩, fun hne => absurd hr hne⟩
      intro hs
      unfold MktPnlSolvent at hs
      dsimp only
      rw [u64_add_toNat (by omega)]
      omega
    · simp only [hg, ↓reduceIte] at h
      by_cases hl : L.entryK > kS
      · simp only [hl, ↓reduceIte] at h
        obtain ⟨loss, sA, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec hdPos (hSp.mono (by omega)) hk1
        have c := c.stackOnly f hstep.2.1
        obtain ⟨x, sB, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        have hspB := hSF _ _ _ _ _ hk2
        obtain ⟨hx1, hx2, hab, hpb, D1, M1, H1, L1, cB, hH1, hL1, -, hV, -, hMp, hb5, -, hsol, -⟩ :=
          settleFirewallLoss_spec f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        have c := c.trans cB
        have hst : StackStep s sB 8 := StackStep.of_sp hstep.1 hspB
        have hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
            H1.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L1.lockedMm.toNat := by
          intro hle
          subst hH1 hL1
          exact lockRel_loss _ _ _ (ld_le _ _) hle
        have mk : ∀ (sC : SvmState) (Mx : Market), Ctx s sC d m p (legPtrAt p slotIdx) D1 Mx H1 L1 →
            Mx.totalPosPnl = M1.totalPosPnl → Mx.insFronted = M1.insFronted → Mx.realizedPool = M1.realizedPool →
            PreOut d m p (legPtrAt p slotIdx) s sC D M H L D1 Mx H1 L1 0 := by
          intro sC Mx cC e1 e2 e3
          refine ⟨cC, hb5, hV, fun hs => ?_, hlock⟩
          have := hsol hs
          unfold MktPnlSolvent at this
          rw [e1, e2, e3]; omega
        by_cases hs : x.snd > 0
        · simp only [hs, ↓reduceIte] at h
          gtM Market.get_status_ok_iff
          gtM Market.get_buffer_ok_iff
          by_cases hw : (M1.status == STATUS_ACTIVE && M1.buffer == 0) = true
          · simp only [hw, ↓reduceIte] at h
            setM Market.read_after_set_status
            have hst2 : StackStep s _ 8 := StackStep.of_sp hst (storeU8_sp hk)
            have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
            obtain ⟨hr, hF⟩ := finK_spec pf hi curSlot kS x.fst x.snd rr _ s' c.rd c.rm c.rh c.rl
              (StackStep.room_after hSp hst2) hRW h'
            exact ⟨compose pf hi hL (mk _ _ c rfl rfl rfl) ⟨hr, hF⟩, fun hne => hab (hr ▸ hne)⟩
          · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
            have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
            obtain ⟨hr, hF⟩ := finK_spec pf hi curSlot kS x.fst x.snd rr _ s' c.rd c.rm c.rh c.rl
              (StackStep.room_after hSp hst) hRW h'
            exact ⟨compose pf hi hL (mk _ _ c rfl rfl rfl) ⟨hr, hF⟩, fun hne => hab (hr ▸ hne)⟩
        · simp only [hs, ↓reduceIte] at h
          have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
          obtain ⟨hr, hF⟩ := finK_spec pf hi curSlot kS x.fst x.snd rr _ s' c.rd c.rm c.rh c.rl
            (StackStep.room_after hSp hst) hRW h'
          exact ⟨compose pf hi hL (mk _ _ c rfl rfl rfl) ⟨hr, hF⟩, fun hne => hab (hr ▸ hne)⟩
      · simp only [hl, ↓reduceIte] at h
        have h' : finK d m p slotIdx curSlot kS L.posPnl 0 s = .ok rr s' := h
        obtain ⟨hr, hF⟩ := finK_spec pf hi curSlot kS _ 0 rr s s' hD hM hH hL (hSp.mono (by omega)) hRW h'
        refine ⟨compose (g := 0) pf hi hL ⟨c, rfl, rfl, fun hs => ?_, fun _ => by omega⟩ ⟨hr, hF⟩, fun hne => absurd hr hne⟩
        unfold MktPnlSolvent at hs; omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have h' : tailK d m p slotIdx curSlot L.posPnl 0 s = .ok rr s' := h
    obtain ⟨hr, hF⟩ : FinOut d m p (legPtrAt p slotIdx) s s' D M H 0 rr :=
      tailK_spec pf hi curSlot _ _ _ s s' hD hM hH hL (hSp.mono (by omega)) hRW h'
    refine ⟨compose (g := 0) pf hi hL ⟨c, rfl, rfl, fun hs => ?_, fun _ => by omega⟩ ⟨hr, hF⟩, fun hne => absurd hr hne⟩
    unfold MktPnlSolvent at hs; omega

/-- **`settleAndRefreshLeg` spec** (conservation form): exact `Ctx` framing, 5-bucket conservation
    (`C+I+R+F+B = V`), other legs untouched, `Σ lockedMm = totalLockedMm` preserved, and the gain-aware
    solvency statement (`M1` = market after the gain/loss prefix, `g` = saturated gain credited to
    `totalPosPnl`; `g = 0` unless the gain branch ran). -/
theorem settleAndRefreshLeg_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (hSF : ∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb →
      sb.stackSp = sa.stackSp)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    (∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg) (M1 : Market) (g : Nat),
      Ctx s s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (Cons5 D → Cons5 D') ∧
      (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤ M1.realizedPool.toNat + g) ∧
      (MktPnlSolvent M1 → MktPnlSolvent M') ∧
      (H.totalLockedMm.toNat = sumLockedMm s p → H'.totalLockedMm.toNat = sumLockedMm s' p)) ∧
    (rr ≠ 0 → ab = true) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨⟨D', M', H', L', M1, g, c, hb, hV, hs1, hs2, hlk⟩, hab⟩ :=
    settleAndRefreshLeg_core pf hi curSlot ab s s' rr hD hM hH hL hSp hSF hRW h
  refine ⟨⟨D', M', H', L', M1, g, c, hb, hV, fun h5 => ?_, hs1, hs2, hlk⟩, hab,
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c⟩
  unfold Cons5 at *
  rw [hb, hV]; exact h5


end

end Percolator.Core.Kernels.Specs

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify

/-- Account memory (`≥ STACK_MEM_HI`) is byte-for-byte unchanged. -/
def AccMemUnchanged (s s' : SvmState) : Prop :=
  memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)

theorem AccMemUnchanged.refl (s : SvmState) : AccMemUnchanged s s :=
  memEqOutside_refl s.mem _

theorem AccMemUnchanged.trans {s1 s2 s3 : SvmState}
    (h12 : AccMemUnchanged s1 s2) (h23 : AccMemUnchanged s2 s3) : AccMemUnchanged s1 s3 :=
  memEqOutside_trans h23 h12

theorem AccMemUnchanged.to_memStackOr {s s' : SvmState} {R : UInt64 → Prop}
    (h : AccMemUnchanged s s') :
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat ∨ R x) :=
  DoStep.memEqOutside_union_left h

theorem stackStep_mono {s1 s2 : SvmState} {k1 k2 : Nat}
    (h : MathSpecs.StackStep s1 s2 k1) (hle : k1 ≤ k2) : MathSpecs.StackStep s1 s2 k2 :=
  ⟨by have := h.1; omega, h.2⟩

theorem bind_loadU32_ok {α : Type} {p off : UInt64} {f : UInt32 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU32 p off >>= f) s = .ok r s') : f (s.readU32 (p + off)) s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, hLd, hF⟩
  rcases DoStep.do_readU32_ok hLd with ⟨rfl, rfl⟩; exact hF

theorem do_if_jp_ok {α : Type} {c : Prop} [Decidable c] {m : SolanaM Unit} {jp : Unit → SolanaM α}
    {r : α} {s s' : SvmState}
    (h : (if c then (m >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then m else pure ()) s = .ok () s1 ∧ jp () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢; rcases h with ⟨⟨⟩, s1, h1, h2⟩; exact ⟨s1, h1, h2⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; exact ⟨s, ⟨trivial, rfl⟩, h⟩

theorem do_if_val_jp_ok {α β : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α} {jp : α → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (if c then (m1 >>= jp) else (m2 >>= jp)) s = .ok r s') :
    ∃ a s1, (if c then m1 else m2) s = .ok a s1 ∧ jp a s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢; exact h
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢; exact h

end Percolator.Verify.KernelSpecs
