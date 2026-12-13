/-
  Kernel-level oracle-field preservation (`MarketOracleFieldsEq` / `QOracle`) for Issue #139.
  Proves via `TypedTradeWire1.IdK` that `sweepResolvedDust`, `syncLegMargins`, `debitLegRaw`,
  `creditLegRaw`, `closeSingleLegSide`, `realizeWinnerPnl`, and `settleAndRefreshLeg` never
  modify `Market`'s four oracle fields (`markPrice`, `lastOracleSlot`, `kLong`, `kShort`).
-/
import Percolator.Verify.TypedTradeWire1
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.TypedTradeWire1

namespace Percolator.Verify.TypedOracleIdK

structure MarketOracleFieldsEq (M1 M2 : Market) : Prop where
  price : M2.markPrice = M1.markPrice
  long : M2.kLong = M1.kLong
  short : M2.kShort = M1.kShort
  last : M2.lastOracleSlot = M1.lastOracleSlot

theorem MarketOracleFieldsEq.refl (M : Market) : MarketOracleFieldsEq M M :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem MarketOracleFieldsEq.trans {M1 M2 M3 : Market}
    (h1 : MarketOracleFieldsEq M1 M2) (h2 : MarketOracleFieldsEq M2 M3) :
    MarketOracleFieldsEq M1 M3 :=
  ⟨h2.price.trans h1.price, h2.long.trans h1.long,
   h2.short.trans h1.short, h2.last.trans h1.last⟩

/-- The four oracle fields occupy two 16-byte spans: `[m+80, m+96)` and `[m+256, m+272)`. -/
def ROracle (m x : Ptr) : Prop :=
  inSpan (m + 80) 16 x ∨ inSpan (m + 256) 16 x

def QOracle (m : Ptr) (s t : SvmState) : Prop :=
  ∀ x, ROracle m x → t.mem x = s.mem x

theorem QOracle.toEq {m : Ptr} (vm : SpanValid m Market.size) {s t : SvmState}
    (q : QOracle m s t) : MarketOracleFieldsEq (Market.read s m) (Market.read t m) := by
  have rd : ∀ (o : UInt64) (hfit : o.toNat + 8 ≤ Market.size.toNat),
      (∀ x, inSpanNat (m + o) 8 x → ROracle m x) →
      t.readU64 (m + o) = s.readU64 (m + o) := by
    intro o hfit hsub
    exact readU64_eq_of_mem_agree (vm.field_noWrap hfit).2.1 fun x hx => q x (hsub x hx)
  have nw80 := (vm.field_noWrap (off := 80) (w := 16) (by decide)).1
  have nw256 := (vm.field_noWrap (off := 256) (w := 16) (by decide)).1
  have c80 : (80 : UInt64).toNat = 80 := rfl
  have c256 : (256 : UInt64).toNat = 256 := rfl
  have c16 : (16 : UInt64).toNat = 16 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine rd Market.markPriceOff (by decide) fun x hx => Or.inl ?_
    have nw := (vm.field_noWrap (off := Market.markPriceOff) (w := 8) (by decide)).1
    unfold inSpanNat at hx
    unfold inSpan
    have : Market.markPriceOff.toNat = 80 := rfl
    omega
  · refine rd Market.kLongOff (by decide) fun x hx => Or.inr ?_
    have nw := (vm.field_noWrap (off := Market.kLongOff) (w := 8) (by decide)).1
    unfold inSpanNat at hx
    unfold inSpan
    have : Market.kLongOff.toNat = 256 := rfl
    omega
  · refine rd Market.kShortOff (by decide) fun x hx => Or.inr ?_
    have nw := (vm.field_noWrap (off := Market.kShortOff) (w := 8) (by decide)).1
    unfold inSpanNat at hx
    unfold inSpan
    have : Market.kShortOff.toNat = 264 := rfl
    omega
  · refine rd Market.lastOracleSlotOff (by decide) fun x hx => Or.inl ?_
    have nw := (vm.field_noWrap (off := Market.lastOracleSlotOff) (w := 8) (by decide)).1
    unfold inSpanNat at hx
    unfold inSpan
    have : Market.lastOracleSlotOff.toNat = 88 := rfl
    omega

theorem clOracle {m : Ptr} (vm : SpanValid m Market.size) : Cl (ROracle m) (QOracle m) where
  ofMem h := h
  trans h1 h2 := fun x hx => (h2 x hx).trans (h1 x hx)
  nstack x hx := by
    have nw80 := (vm.field_noWrap (off := 80) (w := 16) (by decide)).1
    have nw256 := (vm.field_noWrap (off := 256) (w := 16) (by decide)).1
    have hlo := vm.1
    rcases hx with h | h
    · unfold inSpan at h
      omega
    · unfold inSpan at h
      omega

def NonOracleOff (o w : UInt64) : Prop :=
  o.toNat + w.toNat ≤ Market.size.toNat ∧
  (o.toNat + w.toNat ≤ 80 ∨ 96 ≤ o.toNat) ∧
  (o.toNat + w.toNat ≤ 256 ∨ 272 ≤ o.toNat)

theorem safe_mkt_nonOracle {m o w : UInt64} (vm : SpanValid m Market.size)
    (h : NonOracleOff o w) :
    (m + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (m + o) w x → ¬ ROracle m x := by
  have nw := vm.field_noWrap h.1
  have nw80 := (vm.field_noWrap (off := 80) (w := 16) (by decide)).1
  have nw256 := (vm.field_noWrap (off := 256) (w := 16) (by decide)).1
  have c80 : (80 : UInt64).toNat = 80 := rfl
  have c256 : (256 : UInt64).toNat = 256 := rfl
  have c16 : (16 : UInt64).toNat = 16 := rfl
  have h1 := h.2.1
  have h2 := h.2.2
  refine ⟨nw.2.1, fun x hx hr => ?_⟩
  unfold inSpan at hx
  rcases hr with hr | hr
  · unfold inSpan at hr
    omega
  · unfold inSpan at hr
    omega

theorem safe_other_span {m b sz o w : UInt64} (vm : SpanValid m Market.size)
    (vb : SpanValid b sz) (hdisj : spansDisjoint b sz m Market.size)
    (hfit : o.toNat + w.toNat ≤ sz.toNat) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ ROracle m x := by
  have nw := vb.field_noWrap hfit
  refine ⟨nw.2.1, fun x hx hr => ?_⟩
  have hxb : inSpan b sz x := vb.inSpan_sub hfit hx
  have hxm : inSpan m Market.size x := by
    rcases hr with hr | hr
    · exact vm.inSpan_sub (off := 80) (w := 16) (by decide) hr
    · exact vm.inSpan_sub (off := 256) (w := 16) (by decide) hr
  unfold spansDisjoint at hdisj
  unfold inSpan at hxb hxm
  omega

def SfO (d m p lp b o w : UInt64) : Prop :=
  (b = d ∧ o.toNat + w.toNat ≤ Dex.size.toNat) ∨
  (b = m ∧ NonOracleOff o w) ∨
  (b = p ∧ o.toNat + w.toNat ≤ PortfolioHeader.size.toNat) ∨
  (b = lp ∧ o.toNat + w.toNat ≤ Leg.size.toNat)

theorem safeO {d m p lp b o w : UInt64} (f : Frame d m p lp) (h : SfO d m p lp b o w) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ ROracle m x := by
  rcases h with ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩
  · exact safe_other_span f.vm f.vd f.dm hf
  · exact safe_mkt_nonOracle f.vm hf
  · exact safe_other_span f.vm f.vp f.mp.symm hf
  · exact safe_other_span f.vm f.vl f.ml.symm hf

theorem IdK.store64_O {d m p lp b o v : UInt64} (f : Frame d m p lp)
    (c : Cl (ROracle m) (QOracle m)) (h : SfO d m p lp b o 8) :
    IdK (QOracle m) 0 (storeU64 b o v) :=
  IdK.store64 c (safeO f h).1 (safeO f h).2

theorem IdK.add64_O {d m p lp b o dd e : UInt64} (f : Frame d m p lp)
    (c : Cl (ROracle m) (QOracle m)) (h : SfO d m p lp b o 8) :
    IdK (QOracle m) 0 (addU64AtErr b o dd e) :=
  IdK.add64 c (safeO f h).1 (safeO f h).2

theorem IdK.sub64_O {d m p lp b o dd e : UInt64} (f : Frame d m p lp)
    (c : Cl (ROracle m) (QOracle m)) (h : SfO d m p lp b o 8) :
    IdK (QOracle m) 0 (subU64At b o dd e) :=
  IdK.sub64 c (safeO f h).1 (safeO f h).2

theorem IdK.store8_O {d m p lp b o : UInt64} {v : UInt8} (f : Frame d m p lp)
    (c : Cl (ROracle m) (QOracle m)) (h : SfO d m p lp b o 1) :
    IdK (QOracle m) 0 (storeU8 b o v) :=
  IdK.store8 c (safeO f h).2

local macro "sfO" : tactic => `(tactic| (
  unfold SfO NonOracleOff
  first
  | exact Or.inl ⟨rfl, by decide⟩
  | exact Or.inr (Or.inl ⟨rfl, by decide⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  | exact Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))))

set_option hygiene false in
local macro "ikOs" : tactic => `(tactic| first
  | with_reducible exact IdK.store64_O f c (by sfO)
  | with_reducible exact IdK.add64_O f c (by sfO)
  | with_reducible exact IdK.sub64_O f c (by sfO)
  | with_reducible exact IdK.store8_O f c (by sfO)
  | ik_step c)

local macro "ikO" : tactic => `(tactic| repeat ikOs)

theorem sweep_oracle_idk {d m p : Ptr} (pf : PFrame d m p) :
    IdK (QOracle m) 0 (sweepResolvedDust d m) := by
  have f := pf.leg (i := 0) (by decide)
  have c := clOracle f.vm
  apply IdK.mono
  · unfold sweepResolvedDust
    ikunf
    ikO
  · omega

theorem sync_oracle_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) : IdK (QOracle m) 40 (syncLegMargins m p i curSlot) := by
  unfold IdK
  intro s _ t hr hok
  have hroom := hr (by omega)
  have hfr := syncLegMargins_frame pf hi hok hroom
  have hmem := hfr.1.to_memStackOr hroom.2
  refine ⟨hfr.2, fun x hx => hmem x fun hor => ?_⟩
  rcases hor with hlo | hw
  · have := (clOracle pf.vm).nstack x hx
    omega
  · have hxm : inSpan m Market.size x := by
      rcases hx with hx | hx
      · exact pf.vm.inSpan_sub (off := 80) (w := 16) (by decide) hx
      · exact pf.vm.inSpan_sub (off := 256) (w := 16) (by decide) hx
    unfold AccountFrameAuto.WallOf at hw
    rcases hw with hp | hl | hfalse
    · have hdisj := pf.mp
      unfold spansDisjoint at hdisj
      unfold inSpan at hp hxm
      dsimp only at hp
      omega
    · have hdisj := (pf.leg hi).ml
      unfold spansDisjoint at hdisj
      unfold inSpan at hl hxm
      dsimp only at hl
      omega
    · exact hfalse

theorem debit_oracle_idk {d m p i raw cur : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) :
    IdK (QOracle m) 40 (debitLegRaw m p i raw cur) := by
  have f := pf.leg hi
  have c := clOracle f.vm
  apply IdK.mono
  · unfold debitLegRaw
    ikunf
    repeat (first | exact sync_oracle_idk pf hi _ | ikOs)
  · omega

theorem cml_oracle_idk {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64) :
    IdK (QOracle m) 0 (creditMarketFromLoser d m capDeb) := by
  have c := clOracle f.vm
  apply IdK.mono
  · unfold creditMarketFromLoser
    ikunf
    ikO
  · omega

theorem wos_oracle_idk {d m p lp : Ptr} (f : Frame d m p lp) (sf : UInt64) (ab : Bool) :
    IdK (QOracle m) 0 (writeOffShortfall d m sf ab) := by
  have c := clOracle f.vm
  apply IdK.mono
  · unfold writeOffShortfall
    ikunf
    repeat (first | with_reducible exact cml_oracle_idk f _ | ikOs)
  · omega

theorem sfl_oracle_idk {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (ab : Bool) :
    IdK (QOracle m) 0 (settleFirewallLoss d m p lp posPnl loss ab) := by
  have c := clOracle f.vm
  apply IdK.mono
  · unfold settleFirewallLoss
    ikunf
    repeat (first
      | with_reducible exact cml_oracle_idk f _
      | with_reducible exact wos_oracle_idk f _ _
      | ikOs)
  · omega

theorem rfp_oracle_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b c' e : UInt64) :
    IdK (QOracle m) 0 (realizeFrontedPnl d m p a b c' e) := by
  have c := clOracle f.vm
  apply IdK.mono
  · unfold realizeFrontedPnl
    ikunf
    ikO
  · omega

theorem mds_oracle_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b dd : UInt64) :
    IdK (QOracle m) 8 (mulDiv64Sat a b dd) := by
  have c := clOracle f.vm
  apply IdK.mono
  · unfold mulDiv64Sat
    ikunf
    ikO
  · omega

theorem mdcs_oracle_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b dd : UInt64) :
    IdK (QOracle m) 8 (mulDiv64CeilSat a b dd) := by
  have c := clOracle f.vm
  apply IdK.mono
  · unfold mulDiv64CeilSat
    ikunf
    ikO
  · omega

theorem csg_oracle_idk {d m p lp : Ptr} (f : Frame d m p lp) (pp rg : UInt64) :
    IdK (QOracle m) 0 (creditSatGain m pp rg) := by
  have c := clOracle f.vm
  apply IdK.mono
  · unfold creditSatGain
    ikunf
    ikO
  · omega

theorem realize_oracle_idk {d m p : Ptr} (pf : PFrame d m p) (posPnl : UInt64) :
    IdK (QOracle m) 8 (realizeWinnerPnl d m p posPnl) := by
  have f := pf.leg (i := 0) (by decide)
  have c := clOracle f.vm
  apply IdK.mono
  · unfold realizeWinnerPnl
    ikunf
    repeat (first | exact rfp_oracle_idk f _ _ _ _ | exact mds_oracle_idk f _ _ _ | ikOs)
  · omega

theorem credit_oracle_idk {d m p i : Ptr} {side : UInt8} {raw cur : Ptr}
    (pf : PFrame d m p) (hi : i.toNat < 8) :
    IdK (QOracle m) 40 (creditLegRaw m p i side raw cur) := by
  have f := pf.leg hi
  have c := clOracle f.vm
  apply IdK.mono
  · unfold creditLegRaw
    ikunf
    repeat (first | with_reducible exact sync_oracle_idk pf hi _ | ikOs)
  · omega

theorem tail_oracle_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot pp r0 : UInt64) :
    IdK (QOracle m) (8 + 40)
      (realizeWinnerPnl d m p pp >>= fun x =>
        storeU64 (legPtrAt p i) Leg.posPnlOff x >>= fun _ =>
          syncLegMargins m p i curSlot >>= fun _ => pure r0) := by
  have f := pf.leg hi
  have c := clOracle f.vm
  exact IdK.mono
    (IdK.bind' c (realize_oracle_idk pf _) fun _ =>
      IdK.bind' c (IdK.store64_O f c (by sfO)) fun _ =>
        IdK.bind' c (sync_oracle_idk pf hi _) fun _ => IdK.of_pure c (PureM.pure _))
    (by omega)

theorem settle_oracle_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) (ab : Bool) :
    IdK (QOracle m) (40 + 8 + 8) (settleAndRefreshLeg d m p i curSlot ab) := by
  have f := pf.leg hi
  have c := clOracle f.vm
  apply IdK.mono
  · unfold settleAndRefreshLeg
    ikunf
    repeat (first
      | with_reducible exact tail_oracle_idk pf hi _ _ _
      | with_reducible exact realize_oracle_idk pf _
      | with_reducible exact sync_oracle_idk pf hi _
      | with_reducible exact sfl_oracle_idk f _ _ _
      | with_reducible exact mds_oracle_idk f _ _ _
      | with_reducible exact mdcs_oracle_idk f _ _ _
      | with_reducible exact csg_oracle_idk f _ _
      | ikOs)
  · omega

theorem close_oracle_idk {d m p : Ptr} (pf : PFrame d m p) (long : Bool) (rawB : UInt64)
    (w : Bool) :
    IdK (QOracle m) 16
      (if long then
        closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w
      else
        closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) := by
  cases long
  · have f := pf.leg (i := 0) (by decide)
    have c := clOracle f.vm
    apply IdK.mono
    · unfold closeSingleLegSide deriveAdlU64
      ikunf
      ikO
    · omega
  · have f := pf.leg (i := 0) (by decide)
    have c := clOracle f.vm
    apply IdK.mono
    · unfold closeSingleLegSide deriveAdlU64
      ikunf
      ikO
    · omega

end Percolator.Verify.TypedOracleIdK

#print axioms Percolator.Verify.TypedOracleIdK.QOracle.toEq
#print axioms Percolator.Verify.TypedOracleIdK.sweep_oracle_idk
#print axioms Percolator.Verify.TypedOracleIdK.sync_oracle_idk
#print axioms Percolator.Verify.TypedOracleIdK.debit_oracle_idk
#print axioms Percolator.Verify.TypedOracleIdK.credit_oracle_idk
#print axioms Percolator.Verify.TypedOracleIdK.close_oracle_idk
#print axioms Percolator.Verify.TypedOracleIdK.realize_oracle_idk
#print axioms Percolator.Verify.TypedOracleIdK.settle_oracle_idk
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOracleIdK."
