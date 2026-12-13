import Percolator.Verify.TypedOiLeRawBase
import LeanSVM.Verify.Hygiene

/-!
# Kernel `QOiRaw` Preservation via `IdK` (Issue #135)

Proves via `TypedTradeWire1.IdK` that `sweepResolvedDust`, `syncLegMargins`, `debitLegRaw`,
`creditLegRaw`, `freeLegIfEmpty`, `realizeWinnerPnl`, and `settleAndRefreshLeg` never modify
`Market`'s four OI / rawBasis fields `[m + 208, m + 240)`.
-/

namespace Percolator.Verify.TypedOiLeRawIdK

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs TypedTradeWire1 TypedOiLeRawBase

def SfOR (d m p lp b o w : UInt64) : Prop :=
  (b = d ∧ o.toNat + w.toNat ≤ Dex.size.toNat) ∨
  (b = m ∧ NonOiRawOff o w) ∨
  (b = p ∧ o.toNat + w.toNat ≤ PortfolioHeader.size.toNat) ∨
  (b = lp ∧ o.toNat + w.toNat ≤ Leg.size.toNat)

theorem safeOR {d m p lp b o w : UInt64} (f : Frame d m p lp) (h : SfOR d m p lp b o w) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ ROiRaw m x := by
  rcases h with ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩
  · exact safe_other_span_oiRaw f.vm f.vd f.dm hf
  · exact safe_mkt_nonOiRaw f.vm hf
  · exact safe_other_span_oiRaw f.vm f.vp f.mp.symm hf
  · exact safe_other_span_oiRaw f.vm f.vl f.ml.symm hf

theorem IdK.store64_OR {d m p lp b o v : UInt64} (f : Frame d m p lp)
    (c : Cl (ROiRaw m) (QOiRaw m)) (h : SfOR d m p lp b o 8) :
    IdK (QOiRaw m) 0 (storeU64 b o v) :=
  IdK.store64 c (safeOR f h).1 (safeOR f h).2

theorem IdK.add64_OR {d m p lp b o dd e : UInt64} (f : Frame d m p lp)
    (c : Cl (ROiRaw m) (QOiRaw m)) (h : SfOR d m p lp b o 8) :
    IdK (QOiRaw m) 0 (addU64AtErr b o dd e) :=
  IdK.add64 c (safeOR f h).1 (safeOR f h).2

theorem IdK.sub64_OR {d m p lp b o dd e : UInt64} (f : Frame d m p lp)
    (c : Cl (ROiRaw m) (QOiRaw m)) (h : SfOR d m p lp b o 8) :
    IdK (QOiRaw m) 0 (subU64At b o dd e) :=
  IdK.sub64 c (safeOR f h).1 (safeOR f h).2

theorem IdK.store8_OR {d m p lp b o : UInt64} {v : UInt8} (f : Frame d m p lp)
    (c : Cl (ROiRaw m) (QOiRaw m)) (h : SfOR d m p lp b o 1) :
    IdK (QOiRaw m) 0 (storeU8 b o v) :=
  IdK.store8 c (safeOR f h).2

local macro "sfOR" : tactic => `(tactic| (
  unfold SfOR NonOiRawOff
  first
  | exact Or.inl ⟨rfl, by decide⟩
  | exact Or.inr (Or.inl ⟨rfl, by decide⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  | exact Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))))

set_option hygiene false in
local macro "ikORs" : tactic => `(tactic| first
  | with_reducible exact IdK.store64_OR f c (by sfOR)
  | with_reducible exact IdK.add64_OR f c (by sfOR)
  | with_reducible exact IdK.sub64_OR f c (by sfOR)
  | with_reducible exact IdK.store8_OR f c (by sfOR)
  | ik_step c)

local macro "ikOR" : tactic => `(tactic| repeat ikORs)

theorem sweep_oiRaw {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (h : sweepResolvedDust d m s = .ok () t) : OiRawEq (Market.read s m) (Market.read t m) := by
  let f := pf.leg (i := 0) (by decide)
  have c : Ctx s s d m p (legPtrAt p 0) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  unfold sweepResolvedDust at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize tailEq : (Market.get_status m >>= _) = tail at h
    have finish {st : SvmState} {DX : Dex} {MX : Market}
        (c : Ctx s st d m p (legPtrAt p 0) DX MX (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)))
        (eq : OiRawEq (Market.read s m) MX) (h : tail st = .ok () t) :
        OiRawEq (Market.read s m) (Market.read t m) := by
      rw [← tailEq] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        fin
        unfold OiRawEq at eq ⊢
        rw [c.rm]
        exact eq
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      apply finish c _ h
      exact ⟨rfl, rfl, rfl, rfl⟩
  · fin
    rw [c.rm]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem sync_oiRaw_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) : IdK (QOiRaw m) 40 (syncLegMargins m p i curSlot) := by
  unfold IdK
  intro s _ t hr hok
  have hroom := hr (by omega)
  have hfr := syncLegMargins_frame pf hi hok hroom
  have hmem := hfr.1.to_memStackOr hroom.2
  refine ⟨hfr.2, fun x hx => hmem x fun hor => ?_⟩
  rcases hor with hlo | hw
  · have := (clOiRaw pf.vm).nstack x hx
    omega
  · have hxm : inSpan m Market.size x := pf.vm.inSpan_sub (off := 208) (w := 32) (by decide) hx
    unfold AccountFrameAuto.WallOf at hw
    rcases hw with hp | hl | hfalse
    · exact not_inSpan_of_spansDisjoint pf.mp hp hxm
    · exact not_inSpan_of_spansDisjoint (pf.leg hi).ml hl hxm
    · exact hfalse

theorem debit_oiRaw_idk {d m p i raw cur : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) :
    IdK (QOiRaw m) 40 (debitLegRaw m p i raw cur) := by
  have f := pf.leg hi
  have c := clOiRaw f.vm
  apply IdK.mono
  · unfold debitLegRaw
    ikunf
    repeat (first | exact sync_oiRaw_idk pf hi _ | ikORs)
  · omega

theorem credit_oiRaw_idk {d m p i : Ptr} {side : UInt8} {raw cur : Ptr}
    (pf : PFrame d m p) (hi : i.toNat < 8) :
    IdK (QOiRaw m) 40 (creditLegRaw m p i side raw cur) := by
  have f := pf.leg hi
  have c := clOiRaw f.vm
  apply IdK.mono
  · unfold creditLegRaw
    ikunf
    repeat (first | with_reducible exact sync_oiRaw_idk pf hi _ | ikORs)
  · omega

theorem cml_oiRaw_idk {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64) :
    IdK (QOiRaw m) 0 (creditMarketFromLoser d m capDeb) := by
  have c := clOiRaw f.vm
  apply IdK.mono
  · unfold creditMarketFromLoser
    ikunf
    ikOR
  · omega

theorem wos_oiRaw_idk {d m p lp : Ptr} (f : Frame d m p lp) (sf : UInt64) (ab : Bool) :
    IdK (QOiRaw m) 0 (writeOffShortfall d m sf ab) := by
  have c := clOiRaw f.vm
  apply IdK.mono
  · unfold writeOffShortfall
    ikunf
    repeat (first | with_reducible exact cml_oiRaw_idk f _ | ikORs)
  · omega

theorem sfl_oiRaw_idk {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (ab : Bool) :
    IdK (QOiRaw m) 0 (settleFirewallLoss d m p lp posPnl loss ab) := by
  have c := clOiRaw f.vm
  apply IdK.mono
  · unfold settleFirewallLoss
    ikunf
    repeat (first
      | with_reducible exact cml_oiRaw_idk f _
      | with_reducible exact wos_oiRaw_idk f _ _
      | ikORs)
  · omega

theorem rfp_oiRaw_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b c' e : UInt64) :
    IdK (QOiRaw m) 0 (realizeFrontedPnl d m p a b c' e) := by
  have c := clOiRaw f.vm
  apply IdK.mono
  · unfold realizeFrontedPnl
    ikunf
    ikOR
  · omega

theorem mds_oiRaw_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b dd : UInt64) :
    IdK (QOiRaw m) 8 (mulDiv64Sat a b dd) := by
  have c := clOiRaw f.vm
  apply IdK.mono
  · unfold mulDiv64Sat
    ikunf
    ikOR
  · omega

theorem mdcs_oiRaw_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b dd : UInt64) :
    IdK (QOiRaw m) 8 (mulDiv64CeilSat a b dd) := by
  have c := clOiRaw f.vm
  apply IdK.mono
  · unfold mulDiv64CeilSat
    ikunf
    ikOR
  · omega

theorem csg_oiRaw_idk {d m p lp : Ptr} (f : Frame d m p lp) (pp rg : UInt64) :
    IdK (QOiRaw m) 0 (creditSatGain m pp rg) := by
  have c := clOiRaw f.vm
  apply IdK.mono
  · unfold creditSatGain
    ikunf
    ikOR
  · omega

theorem realize_oiRaw_idk {d m p : Ptr} (pf : PFrame d m p) (posPnl : UInt64) :
    IdK (QOiRaw m) 8 (realizeWinnerPnl d m p posPnl) := by
  have f := pf.leg (i := 0) (by decide)
  have c := clOiRaw f.vm
  apply IdK.mono
  · unfold realizeWinnerPnl
    ikunf
    repeat (first | exact rfp_oiRaw_idk f _ _ _ _ | exact mds_oiRaw_idk f _ _ _ | ikORs)
  · omega

theorem tail_oiRaw_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot pp r0 : UInt64) :
    IdK (QOiRaw m) (8 + 40)
      (realizeWinnerPnl d m p pp >>= fun x =>
        storeU64 (legPtrAt p i) Leg.posPnlOff x >>= fun _ =>
          syncLegMargins m p i curSlot >>= fun _ => pure r0) := by
  have f := pf.leg hi
  have c := clOiRaw f.vm
  exact IdK.mono
    (IdK.bind' c (realize_oiRaw_idk pf _) fun _ =>
      IdK.bind' c (IdK.store64_OR f c (by sfOR)) fun _ =>
        IdK.bind' c (sync_oiRaw_idk pf hi _) fun _ => IdK.of_pure c (PureM.pure _))
    (by omega)

theorem settle_oiRaw_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) (ab : Bool) :
    IdK (QOiRaw m) (40 + 8 + 8) (settleAndRefreshLeg d m p i curSlot ab) := by
  have f := pf.leg hi
  have c := clOiRaw f.vm
  apply IdK.mono
  · unfold settleAndRefreshLeg
    ikunf
    repeat (first
      | with_reducible exact tail_oiRaw_idk pf hi _ _ _
      | with_reducible exact realize_oiRaw_idk pf _
      | with_reducible exact sync_oiRaw_idk pf hi _
      | with_reducible exact sfl_oiRaw_idk f _ _ _
      | with_reducible exact mds_oiRaw_idk f _ _ _
      | with_reducible exact mdcs_oiRaw_idk f _ _ _
      | with_reducible exact csg_oiRaw_idk f _ _
      | ikORs)
  · omega

theorem free_oiRaw {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} (h : freeLegIfEmpty p i s = .ok () t) :
    OiRawEq (Market.read s m) (Market.read t m) := by
  obtain ⟨-, -, -, -, -, -, hm⟩ := freeLegIfEmpty_spec pf i hi s t h
  rw [hm]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem settle_oiRaw {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {curSlot rr : UInt64} {ab : Bool} {s t : SvmState} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i curSlot ab s = .ok rr t) : QOiRaw m s t :=
  ((settle_oiRaw_idk pf hi curSlot ab).run (fun _ => room) h).2

#print axioms sweep_oiRaw
#print axioms settle_oiRaw
#print axioms debit_oiRaw_idk
#print axioms credit_oiRaw_idk

end Percolator.Verify.TypedOiLeRawIdK

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOiLeRawIdK."
