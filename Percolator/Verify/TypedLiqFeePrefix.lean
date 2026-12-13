/-
  Pre-CPI accounting prefix of `liqFeeBlock` (Issue #137):
  splits the four `feeFree`/`feeLock` branches before `tokenTransferCheckedSigned`, proving exact
  `capital`, `lockedMm`, `totalLockedMm`, and `Dex` updates plus `MPq` and `stackSp` preservation.
-/
import Percolator.Verify.TypedLiqId
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1

namespace Percolator.Verify.TypedLiqFeePrefix

private theorem u64_sub_add_nat {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat + b.toNat = a.toNat := by
  have hs := MathAuto.toNat_sub_eq (a := a) (b := b) (by omega)
  omega

theorem liqFeeBlock_prefix_exact {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (freeCap legLock liqFee t1 t2 t3 t4 t5 : UInt64) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap)
    (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat) (hp : liqFee > 0)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    ∃ (sD : SvmState) (H' : PortfolioHeader) (L' : Leg),
      Ctx s sD d m p (legPtrAt p slotIdx) (feeDex (Dex.read s d) liqFee) (Market.read s m) H' L' ∧
      L' = { Leg.read s (legPtrAt p slotIdx) with
        lockedMm := legLock - (liqFee - feeFreeOf liqFee freeCap) } ∧
      H'.magic = (PortfolioHeader.read s p).magic ∧
      H'.capital.toNat + (feeFreeOf liqFee freeCap).toNat = freeCap.toNat ∧
      H'.totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      L'.lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat = legLock.toNat ∧
      TypedLiqMeta.MPq s sD ∧ sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals
        TAG_DEX_VAULT t5 (Dex.read s d).vaultBump sD = .ok () sF := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) _ _ _ _ := Ctx.init
  unfold liqFeeBlock at h
  unfold feeFreeOf
  have hff := minU_toNat liqFee freeCap
  unfold minU at hff
  have md : TypedLiqMeta.MPq s s ∧ s.stackSp = s.stackSp := ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  have stepMeta : ∀ {α : Type} {op : SolanaM α} {u v : SvmState} {a : α},
      TypedLiqMeta.MPq s u ∧ u.stackSp = s.stackSp → SvmMetaPres op → TypedLiqMeta.PrivPres op →
      op u = .ok a v → v.stackSp = u.stackSp → TypedLiqMeta.MPq s v ∧ v.stackSp = s.stackSp :=
    fun m p1 p2 r hsp => ⟨m.1.trans (.of_pres p1 p2 r), hsp.trans m.2⟩
  by_cases hf : (if liqFee < freeCap then liqFee else freeCap) > 0
  all_goals by_cases hl : liqFee - (if liqFee < freeCap then liqFee else freeCap) > 0
  all_goals simp only [hp, hf, hl, ↓reduceIte] at h
  iterate 2
    obtain ⟨_, _, hk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨r, w⟩ := PortfolioHeader.read_after_set_capital p _ _ _ f.vp hk
    rw [c.rh] at r
    have c := c.wH f (by decide) (by decide) r w
    have md := stepMeta md (SvmMetaPres.st64 _ _ _) (TypedLiqMeta.PrivPres.st64 _ _ _) hk (storeU64_sp hk)
    rotate_left
  iterate 2
    obtain ⟨_, _, hk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨r, w⟩ := Leg.read_after_set_lockedMm _ _ _ _ f.vl hk
    rw [c.rl] at r
    have c := c.wL f (by decide) (by decide) r w
    have md := stepMeta md (SvmMetaPres.st64 _ _ _) (TypedLiqMeta.PrivPres.st64 _ _ _) hk (storeU64_sp hk)
    obtain ⟨_, _, hk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨r, _, _, hSubLe, w⟩ := PortfolioHeader.read_after_sub_totalLockedMm p _ _ _ _ _ f.vp hk
    rw [c.rh] at r hSubLe
    have c := c.wH f (by decide) (by decide) r w
    have md := stepMeta md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    rotate_left 2
  all_goals
    obtain ⟨_, _, hk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨r, _, _, _, w⟩ := Dex.read_after_sub_totalCapital d _ _ _ _ _ f.vd hk
    rw [c.rd] at r
    have c := c.wD f (by decide) (by decide) r w
    have md := stepMeta md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    obtain ⟨_, _, hk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨r, _, _, _, w⟩ := Dex.read_after_sub_vaultBalance d _ _ _ _ _ f.vd hk
    rw [c.rd] at r
    have c := c.wD f (by decide) (by decide) r w
    have md := stepMeta md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    obtain ⟨_, _, hk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨r1, r2⟩ := (Dex.get_decimals_ok_iff ..).mp hk
    rw [r2] at h
    obtain ⟨_, _, hk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨r3, r4⟩ := (Dex.get_vaultBump_ok_iff ..).mp hk
    rw [r4] at h
    rw [c.rd] at r1 r3
    subst r1 r3
    refine ⟨_, _, _, c, ?_, ?_, ?_, ?_, ?_, md.1, md.2, h⟩
  all_goals
    first
    | rfl
    | (have h0 := u64_eq_zero_of_not_pos hl
       rw [h0, UInt64.sub_zero, ← hL])
    | exact u64_sub_add_nat (by omega)
    | (have h0 := u64_eq_zero_of_not_pos hf
       rw [h0, UInt64.toNat_zero, Nat.add_zero, hH])
    | (have h0 := u64_eq_zero_of_not_pos hl
       rw [h0, UInt64.toNat_zero, Nat.add_zero, hL])
    | (have h0 := u64_eq_zero_of_not_pos hl
       rw [h0, UInt64.toNat_zero, Nat.add_zero])
    | (have hSub1 : (liqFee - if liqFee < freeCap then liqFee else freeCap).toNat =
          liqFee.toNat - (if liqFee < freeCap then liqFee else freeCap).toNat :=
          MathAuto.toNat_sub_eq (by omega)
       exact u64_sub_add_nat (by omega))
    | exact u64_sub_add_nat hSubLe

end Percolator.Verify.TypedLiqFeePrefix

#print axioms Percolator.Verify.TypedLiqFeePrefix.liqFeeBlock_prefix_exact
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqFeePrefix."
