import Percolator.Verify.TypedCoreLiveOpsDischarge

/-!
Kernel-level `Market.marketId` preservation across Core settlement, liquidation,
and trading kernels. Every kernel write targets `Dex`, `Portfolio`, stack memory,
or `Market` fields outside `[Market.marketIdOff, Market.marketIdOff + 8)`.
-/
namespace Percolator.Verify.TypedCoreMarketIdKernels

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1

/-- The 8-byte `Market.marketId` span inside market data `m`. -/
def MidSpan (m : Ptr) (x : Ptr) : Prop :=
  inSpan (m + Market.marketIdOff) 8 x

/-- Preservation of `Market.marketId` across VM states. -/
def KeepsMid (m : Ptr) (s s' : SvmState) : Prop :=
  (Market.read s' m).marketId = (Market.read s m).marketId

theorem KeepsMid.refl (m : Ptr) (s : SvmState) : KeepsMid m s s := rfl

theorem KeepsMid.trans {m : Ptr} {s1 s2 s3 : SvmState}
    (h1 : KeepsMid m s1 s2) (h2 : KeepsMid m s2 s3) : KeepsMid m s1 s3 :=
  Eq.trans h2 h1

theorem clMid {m : Ptr} (vm : SpanValid m Market.size) : Cl (MidSpan m) (KeepsMid m) where
  ofMem h := readU64_eq_of_mem_agree
    (vm.field_noWrap (off := Market.marketIdOff) (w := 8) (by decide)).2.1 h
  trans h1 h2 := h1.trans h2
  nstack x hx := by
    have hnw := vm.field_noWrap (off := Market.marketIdOff) (w := 8) (by decide)
    have h8 : Market.marketIdOff.toNat = 8 := rfl
    unfold MidSpan inSpan at hx
    rw [hnw.1, h8] at hx
    have h1 := vm.1
    omega

theorem KeepsMid.of_memStackOr {m : Ptr} (vm : SpanValid m Market.size) {W : Ptr → Prop}
    {s s' : SvmState} (h : MemStackOr s s' W) (hD : ∀ x, MidSpan m x → ¬ W x) :
    KeepsMid m s s' :=
  (clMid vm).ofMem fun x hx => h x fun hOr => hOr.elim
    (fun hStk => Nat.not_lt_of_ge ((clMid vm).nstack x hx) hStk)
    (fun hW => hD x hx hW)

theorem midSpan_in_mkt {m : Ptr} (vm : SpanValid m Market.size) {x : Ptr}
    (hx : MidSpan m x) : inSpan m Market.size x :=
  vm.inSpan_sub (off := Market.marketIdOff) (w := 8) (by decide) hx

theorem safe_mid_mkt {m : Ptr} (vm : SpanValid m Market.size) (o w : UInt64)
    (h : (o.toNat + w.toNat ≤ 8 ∨ 16 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 464) :
    (m + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (m + o) w x → ¬ MidSpan m x := by
  have hnwO := vm.field_noWrap (off := o) (w := w.toNat) h.2
  have hnwM := vm.field_noWrap (off := Market.marketIdOff) (w := 8) (by decide)
  refine ⟨hnwO.2.1, fun x hx hm => ?_⟩
  have h8 : Market.marketIdOff.toNat = 8 := rfl
  unfold MidSpan inSpan at hx hm
  rw [hnwO.1] at hx
  rw [hnwM.1, h8] at hm
  omega

theorem safe_mid_disj {m b sz : Ptr} (vm : SpanValid m Market.size) (vb : SpanValid b sz)
    (hd : spansDisjoint b sz m Market.size) (o w : UInt64)
    (h : o.toNat + w.toNat ≤ sz.toNat) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ MidSpan m x :=
  ⟨(vb.field_noWrap (w := w.toNat) h).2.1, fun _ hx hm =>
    not_inSpan_of_spansDisjoint hd (midSpan_in_mkt vm hm)
      (vb.inSpan_sub (off := o) (w := w) h hx)⟩

theorem idk_of_stack_mem {m : Ptr} (vm : SpanValid m Market.size) {α : Type} {k : Nat}
    {act : SolanaM α}
    (h : ∀ s a s', (0 < k → StackRoom s k) → act s = .ok a s' →
      StackStep s s' k ∧ MemStackOr s s' (fun _ => False)) :
    IdK (KeepsMid m) k act := by
  unfold IdK
  intro s a s' hr hok
  obtain ⟨st, mem⟩ := h s a s' hr hok
  exact ⟨st, KeepsMid.of_memStackOr vm mem fun _ _ hF => hF⟩

theorem idk_getClockSlot {m : Ptr} (vm : SpanValid m Market.size) :
    IdK (KeepsMid m) 41 Percolator.Core.Kernels.getClockSlot :=
  idk_of_stack_mem vm fun _ _ _ hr h => by
    obtain ⟨mem, st⟩ := o13_clock (hr (by decide)) h
    exact ⟨st.mono (by decide), mem⟩

theorem idk_requirePortfolioIm {m p fc cur : Ptr} (vm : SpanValid m Market.size) :
    IdK (KeepsMid m) 320 (requirePortfolioIm p fc cur) :=
  idk_of_stack_mem vm fun _ _ _ hr h => by
    obtain ⟨mem, st⟩ := requirePortfolioIm_stack p fc cur (hr (by decide)) h
    exact ⟨st, mem⟩

theorem idk_findOrAlloc {d m p key : Ptr} (pf : PFrame d m p) (mid : UInt64) :
    IdK (KeepsMid m) 1 (findOrAllocLegSlot p key mid) := by
  unfold IdK
  intro s a s' hr hok
  obtain ⟨_, _, _, _, _, mem, hsp, _⟩ := findOrAllocLegSlot_pres pf key mid hok
  have hM : MemStackOr s s' (inSpan p PflOff.size) := mem.to_memStackOr (hr (by decide)).2
  exact ⟨(StackStep.of_sp (StackStep.refl s 0) hsp).mono (by decide),
    KeepsMid.of_memStackOr pf.vm hM fun _ hm hp =>
      not_inSpan_of_spansDisjoint pf.mp hp (midSpan_in_mkt pf.vm hm)⟩

theorem idk_freeLeg {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) :
    IdK (KeepsMid m) 0 (freeLegIfEmpty p i) := by
  unfold IdK
  intro s a s' _ hok
  obtain ⟨_, hM, _, _, _, _, hsp, _⟩ := freeLegIfEmpty_pres pf hi hok
  exact ⟨StackStep.of_sp (StackStep.refl s 0) hsp, congrArg Market.marketId hM⟩

theorem idk_syncLeg {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (cur : UInt64) : IdK (KeepsMid m) 40 (syncLegMargins m p i cur) := by
  unfold IdK
  intro s a s' hr hok
  have hRoom := hr (by decide)
  obtain ⟨st, _⟩ := (sync_idk pf hi cur).run (fun _ => hRoom) hok
  obtain ⟨_, _, hM, _, _⟩ :=
    TypedKernelInvPfl.syncLegMargins_preserves_lockedMm pf hi cur s s' hRoom hok
  exact ⟨st, congrArg Market.marketId hM⟩

theorem idk_mkt_store64 {m o v : UInt64} (vm : SpanValid m Market.size)
    (h : (o.toNat + 8 ≤ 8 ∨ 16 ≤ o.toNat) ∧ o.toNat + 8 ≤ 464) :
    IdK (KeepsMid m) 0 (storeU64 m o v) :=
  IdK.store64 (clMid vm) (safe_mid_mkt vm o 8 h).1 (safe_mid_mkt vm o 8 h).2

theorem idk_mkt_add64 {m o dd e : UInt64} (vm : SpanValid m Market.size)
    (h : (o.toNat + 8 ≤ 8 ∨ 16 ≤ o.toNat) ∧ o.toNat + 8 ≤ 464) :
    IdK (KeepsMid m) 0 (addU64AtErr m o dd e) :=
  IdK.add64 (clMid vm) (safe_mid_mkt vm o 8 h).1 (safe_mid_mkt vm o 8 h).2

theorem idk_mkt_sub64 {m o dd e : UInt64} (vm : SpanValid m Market.size)
    (h : (o.toNat + 8 ≤ 8 ∨ 16 ≤ o.toNat) ∧ o.toNat + 8 ≤ 464) :
    IdK (KeepsMid m) 0 (subU64At m o dd e) :=
  IdK.sub64 (clMid vm) (safe_mid_mkt vm o 8 h).1 (safe_mid_mkt vm o 8 h).2

theorem idk_mkt_store8 {m o : UInt64} {v : UInt8} (vm : SpanValid m Market.size)
    (h : (o.toNat + 1 ≤ 8 ∨ 16 ≤ o.toNat) ∧ o.toNat + 1 ≤ 464) :
    IdK (KeepsMid m) 0 (storeU8 m o v) :=
  IdK.store8 (clMid vm) (safe_mid_mkt vm o 1 h).2

theorem idk_disj_s64 {m b sz o v : UInt64} (vm : SpanValid m Market.size) (vb : SpanValid b sz)
    (hd : spansDisjoint b sz m Market.size) (h : o.toNat + 8 ≤ sz.toNat) :
    IdK (KeepsMid m) 0 (storeU64 b o v) :=
  IdK.store64 (clMid vm) (safe_mid_disj vm vb hd o 8 h).1 (safe_mid_disj vm vb hd o 8 h).2

theorem idk_disj_a64 {m b sz o dd e : UInt64} (vm : SpanValid m Market.size) (vb : SpanValid b sz)
    (hd : spansDisjoint b sz m Market.size) (h : o.toNat + 8 ≤ sz.toNat) :
    IdK (KeepsMid m) 0 (addU64AtErr b o dd e) :=
  IdK.add64 (clMid vm) (safe_mid_disj vm vb hd o 8 h).1 (safe_mid_disj vm vb hd o 8 h).2

theorem idk_disj_b64 {m b sz o dd e : UInt64} (vm : SpanValid m Market.size) (vb : SpanValid b sz)
    (hd : spansDisjoint b sz m Market.size) (h : o.toNat + 8 ≤ sz.toNat) :
    IdK (KeepsMid m) 0 (subU64At b o dd e) :=
  IdK.sub64 (clMid vm) (safe_mid_disj vm vb hd o 8 h).1 (safe_mid_disj vm vb hd o 8 h).2

theorem idk_disj_s8 {m b sz o : UInt64} {v : UInt8} (vm : SpanValid m Market.size)
    (vb : SpanValid b sz) (hd : spansDisjoint b sz m Market.size) (h : o.toNat + 1 ≤ sz.toNat) :
    IdK (KeepsMid m) 0 (storeU8 b o v) :=
  IdK.store8 (clMid vm) (safe_mid_disj vm vb hd o 1 h).2

set_option hygiene false in
macro "ik_mid" : tactic => `(tactic| repeat first
  | with_reducible exact idk_mkt_store64 pf.vm (by decide)
  | with_reducible exact idk_mkt_add64 pf.vm (by decide)
  | with_reducible exact idk_mkt_sub64 pf.vm (by decide)
  | with_reducible exact idk_mkt_store8 pf.vm (by decide)
  | with_reducible exact idk_disj_s64 pf.vm pf.vd pf.dm (by decide)
  | with_reducible exact idk_disj_a64 pf.vm pf.vd pf.dm (by decide)
  | with_reducible exact idk_disj_b64 pf.vm pf.vd pf.dm (by decide)
  | with_reducible exact idk_disj_s64 pf.vm pf.vp (spansDisjoint_symm pf.mp) (by decide)
  | with_reducible exact idk_disj_a64 pf.vm pf.vp (spansDisjoint_symm pf.mp) (by decide)
  | with_reducible exact idk_disj_b64 pf.vm pf.vp (spansDisjoint_symm pf.mp) (by decide)
  | with_reducible exact idk_disj_s64 pf.vm (pf.leg hi).vl (spansDisjoint_symm (pf.leg hi).ml) (by decide)
  | with_reducible exact idk_disj_a64 pf.vm (pf.leg hi).vl (spansDisjoint_symm (pf.leg hi).ml) (by decide)
  | with_reducible exact idk_disj_b64 pf.vm (pf.leg hi).vl (spansDisjoint_symm (pf.leg hi).ml) (by decide)
  | with_reducible exact idk_disj_s8 pf.vm (pf.leg hi).vl (spansDisjoint_symm (pf.leg hi).ml) (by decide)
  | with_reducible exact idk_syncLeg pf hi _
  | with_reducible exact idk_freeLeg pf hi
  | ik_step (clMid pf.vm))

set_option hygiene false in
local macro "mid_idk " ids:ident+ " => " t:tactic : tactic => `(tactic| (
  apply IdK.mono
  · unfold $ids*
    ikunf
    $t
  · omega))

theorem sweepResolvedDust_idk {d m p : Ptr} (pf : PFrame d m p) :
    IdK (KeepsMid m) 0 (sweepResolvedDust d m) := by
  have hi : (0 : UInt64).toNat < 8 := by decide
  mid_idk sweepResolvedDust => ik_mid

theorem sweepResolvedDust_mid {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (h : sweepResolvedDust d m s = .ok () s') : KeepsMid m s s' :=
  ((sweepResolvedDust_idk pf).run (fun k => absurd k (by omega)) h).2

theorem closeSingleLegSide_idk_long {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) :
    IdK (KeepsMid m) 16
      (closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w) := by
  have hi : (0 : UInt64).toNat < 8 := by decide
  mid_idk closeSingleLegSide deriveAdlU64 => ik_mid

theorem closeSingleLegSide_idk_short {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) :
    IdK (KeepsMid m) 16
      (closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) := by
  have hi : (0 : UInt64).toNat < 8 := by decide
  mid_idk closeSingleLegSide deriveAdlU64 => ik_mid

private theorem cml_mid_idk {d m p : Ptr} (pf : PFrame d m p) (c : UInt64) :
    IdK (KeepsMid m) 0 (creditMarketFromLoser d m c) := by
  have hi : (0 : UInt64).toNat < 8 := by decide
  mid_idk creditMarketFromLoser => ik_mid

private theorem wos_mid_idk {d m p : Ptr} (pf : PFrame d m p) (sf : UInt64) (ab : Bool) :
    IdK (KeepsMid m) 0 (writeOffShortfall d m sf ab) := by
  have hi : (0 : UInt64).toNat < 8 := by decide
  mid_idk writeOffShortfall => repeat' first | exact cml_mid_idk pf _ | ik_mid

private theorem rfp_mid_idk {d m p : Ptr} (pf : PFrame d m p) (a b c e : UInt64) :
    IdK (KeepsMid m) 0 (realizeFrontedPnl d m p a b c e) := by
  have hi : (0 : UInt64).toNat < 8 := by decide
  mid_idk realizeFrontedPnl => ik_mid

private theorem rwp_mid_idk {d m p : Ptr} (pf : PFrame d m p) (pp : UInt64) :
    IdK (KeepsMid m) 8 (realizeWinnerPnl d m p pp) := by
  have hi : (0 : UInt64).toNat < 8 := by decide
  mid_idk realizeWinnerPnl => repeat' first | exact rfp_mid_idk pf _ _ _ _ | ik_mid

private theorem sfl_mid_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (pp loss : UInt64) (ab : Bool) :
    IdK (KeepsMid m) 0 (settleFirewallLoss d m p (legPtrAt p i) pp loss ab) := by
  mid_idk settleFirewallLoss => repeat' first | exact cml_mid_idk pf _ | exact wos_mid_idk pf _ _ | ik_mid

private theorem csg_mid_idk {d m p : Ptr} (pf : PFrame d m p) (pp g : UInt64) :
    IdK (KeepsMid m) 0 (creditSatGain m pp g) := by
  have hi : (0 : UInt64).toNat < 8 := by decide
  mid_idk creditSatGain => ik_mid

theorem settleAndRefreshLeg_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) (ab : Bool) :
    IdK (KeepsMid m) 56 (settleAndRefreshLeg d m p i curSlot ab) := by
  mid_idk settleAndRefreshLeg mulDiv64Sat mulDiv64CeilSat =>
    repeat' first | exact sfl_mid_idk pf hi _ _ _ | exact rwp_mid_idk pf _ | exact csg_mid_idk pf _ _ | ik_mid

theorem creditLegRaw_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (side : UInt8) (rawAdd curSlot : UInt64) :
    IdK (KeepsMid m) 40 (creditLegRaw m p i side rawAdd curSlot) := by
  mid_idk creditLegRaw => ik_mid

theorem debitLegRaw_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (rawSub curSlot : UInt64) : IdK (KeepsMid m) 40 (debitLegRaw m p i rawSub curSlot) := by
  mid_idk debitLegRaw => ik_mid

#print axioms sweepResolvedDust_mid
#print axioms settleAndRefreshLeg_idk
#print axioms creditLegRaw_idk
#print axioms debitLegRaw_idk

end Percolator.Verify.TypedCoreMarketIdKernels

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreMarketIdKernels."
