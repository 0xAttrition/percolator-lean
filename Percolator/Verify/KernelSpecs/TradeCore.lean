/-
  Percolator.Verify.KernelSpecs.TradeCore
  Kernel spec 10: bilateralReduceCore, tradeCore, and tradeNettedCore core specs.
-/
import Percolator.Verify.KernelSpecs.LegsAndFresh

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Internal

/-! ===========================================================================
    SECTION 4: KERNEL SPEC 10
               (`updatePremiumEwma`, `legCloseCapU64`, `tradeCore`, `tradeNettedCore`)
    =========================================================================== -/

theorem log64_spec (a b c d e : UInt64) (s s' : SvmState)
    (hok : log64 a b c d e s = .ok () s') :
    s'.mem = s.mem ∧ s'.stackSp = s.stackSp := by
  unfold log64 sysLog64 at hok; cases hok; exact ⟨rfl, rfl⟩

theorem getClockSlot_step (slotOut : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 41)
    (hok : Program.getClockSlot s = .ok slotOut s') :
    slotOut = s.slot ∧ AccMemUnchanged s s' ∧ StackStep s s' 40 := by
  have ⟨hSl, _, hSp', hAcc, _⟩ :=
    DoStep.do_getSlot_ok (by have := hSp.1; omega) hSp.2 ((prog_getClockSlot_ok_iff_leanSVM ..).mp hok)
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [u64_sub_toNat_noWrap (by have := hSp.1; omega), h40]
  exact ⟨hSl, hAcc, by rw [hSp', hSubNat]; omega, by rw [hSp', hSubNat]; omega⟩

theorem kernel_legCloseCapU64_spec (mData pflData mid : UInt64) (targetSide : UInt8)
    (cap : UInt64) (s s' : SvmState) (hSp : StackRoom s 8)
    (hok : Program.legCloseCapU64 mData pflData mid targetSide s = .ok cap s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.legCloseCapU64 at hok
  rcases bind_pureM_ok (findLegLoop_pure pflData mid 0) hok with ⟨slot, _, hok⟩
  rcases ite_sol_cases hok with hR | hok
  · rw [pure_ok_iff] at hR; rcases hR with ⟨_, hs'⟩; subst s'; exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
  · have hok := bind_loadU8_ok hok
    rcases ite_sol_cases hok with hR | hok
    · rw [pure_ok_iff] at hR; rcases hR with ⟨_, hs'⟩; subst s'; exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
    · have hok := bind_loadU64_ok hok
      rcases ite_sol_cases hok with hR | hok
      · rw [pure_ok_iff] at hR; rcases hR with ⟨_, hs'⟩; subst s'; exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
      · have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
        rcases ite_sol_cases hok with hR | hok
        · rw [pure_ok_iff] at hR; rcases hR with ⟨_, hs'⟩; subst s'; exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
        · rcases ite_sol_cases hok with hR | hok
          · rw [pure_ok_iff] at hR; rcases hR with ⟨_, hs'⟩; subst s'; exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
          · rw [bind_ok_iff] at hok; rcases hok with ⟨q, s1, hFl, hRet⟩
            rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
            have ⟨_, _, _, _, hSt, hAcc, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ q s s1 hSp hFl
            exact ⟨hAcc, hSt⟩

/-! #### Shared `TradeCore` Footprint, Svm Market Invariants & Composition Algebra -/

/-- Mutable bytes of a `Portfolio`: strictly excludes `magic@0`, `portfolioId@8`, `dex@24..56`,
    `owner@56..88`, and `matcherCtx@112..144`! -/
def PflMutableFootprint (fData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (fData + PflOff.totalLockedMm) 8 x ∨
    inSpan (fData + PflOff.capital) 8 x ∨
    inSpan (fData + PflOff.totalMm) 8 x ∨
    inSpan (fData + PflOff.totalIm) 8 x ∨
    inSpan (fData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x

theorem PflMutableFootprint.subset_pfl {fData x : UInt64} (hf : PflPtrValid fData)
    (h : PflMutableFootprint fData x) : inSpan fData PflOff.size x := by
  rcases h with h | h | h | h | h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) h

theorem legPtrAt_inSpan_legs {fData slotIdx x : UInt64} (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8) (hx : inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x) :
    inSpan (fData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x := by
  have hBase := legPtrAt_toNat hf hIdx
  have hHdr : PflOff.headerSize.toNat = 144 := rfl
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hSz : PflOff.size.toNat = 976 := rfl
  have hRem : (PflOff.size - PflOff.headerSize).toNat = 832 := by decide
  have hAdd : (fData + PflOff.headerSize).toNat = fData.toNat + 144 := by
    have := hf.2; rw [u64_add_toNat_noWrap (by omega), hHdr]
  unfold inSpan at hx ⊢; rw [hAdd, hRem]; rw [hBase, hStr] at hx; omega

theorem syncLegFootprint_sub_pflMut {fData slotIdx x : UInt64} (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8) (h : SyncLegFootprint fData slotIdx x) :
    PflMutableFootprint fData x := by
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hf hIdx h))))

/-- Exact write footprint of `tradeCore` / `tradeNettedCore`:
    excludes ALL `DexBirthFrozenOff`, `Dex.vaultBalance`, `Dex.totalBuffer`, `Dex.next*Id`,
    ALL `MktBirthFrozenOff`, `Mkt.markPrice`, `Mkt.lastOracleSlot`, `Mkt.kLong/kShort`,
    `Mkt.totalInsShares`, `Mkt.status`, `Mkt.resolvedNum/Den`,
    `Mkt.buffer`, `Mkt.bufferAuth`, `Mkt.cumBadDebtPaid`,
    AND both portfolios' `magic`, `portfolioId`, `dex`, `owner`, `matcherCtx`! -/
def TradeCoreFootprint (dData mData fLData fSData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalInsurance) 8 x ∨
    inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (mData + MktOff.insFronted) 8 x ∨
    inSpan (dData + DexOff.totalCapital) 8 x ∨
    inSpan (dData + DexOff.totalResidual) 8 x ∨
    inSpan (dData + DexOff.totalRewards) 8 x ∨
    inSpan (mData + MktOff.realizedPool) 8 x ∨
    inSpan (mData + MktOff.totalPosPnl) 8 x ∨
    inSpan (mData + MktOff.oiLong) 8 x ∨
    inSpan (mData + MktOff.oiShort) 8 x ∨
    inSpan (mData + MktOff.rawBasisLong) 8 x ∨
    inSpan (mData + MktOff.rawBasisShort) 8 x ∨
    inSpan (mData + MktOff.adlLong) 8 x ∨
    inSpan (mData + MktOff.adlShort) 8 x ∨
    inSpan (mData + MktOff.activeLegs) 8 x ∨
    inSpan (mData + MktOff.rewardAccrued) 8 x ∨
    inSpan (mData + MktOff.cumFronted) 8 x ∨
    inSpan (mData + MktOff.cumRepaid) 8 x ∨
    PflMutableFootprint fLData x ∨
    PflMutableFootprint fSData x

theorem TradeCoreFootprint.symm_pfl {dData mData fLData fSData x : UInt64}
    (h : TradeCoreFootprint dData mData fSData fLData x) :
    TradeCoreFootprint dData mData fLData fSData x := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))

/-- Svm-level ADL pro-rata invariant matching `Spec.ChainMktAdlProRataInv`:
    `oi ≤ rawBasis`, `adl ≤ ADL_ONE`, exact 1-ULP upper + lower derived-ADL bracket on both
    Long and Short sides, and flat-side reset `rawBasisSide = 0 → adlSide = ADL_ONE`. -/
def SvmMktAdlProRataInv (mData : Ptr) (s : SvmState) : Prop :=
  (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
  (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
  (s.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat ∧
  (s.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat ∧
  (s.readU64 (mData + MktOff.adlLong)).toNat * (s.readU64 (mData + MktOff.rawBasisLong)).toNat ≤
    ADL_ONE.toNat * (s.readU64 (mData + MktOff.oiLong)).toNat ∧
  (s.readU64 (mData + MktOff.adlShort)).toNat * (s.readU64 (mData + MktOff.rawBasisShort)).toNat ≤
    ADL_ONE.toNat * (s.readU64 (mData + MktOff.oiShort)).toNat ∧
  (0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat →
    ADL_ONE.toNat * (s.readU64 (mData + MktOff.oiLong)).toNat <
      ((s.readU64 (mData + MktOff.adlLong)).toNat + 1) * (s.readU64 (mData + MktOff.rawBasisLong)).toNat) ∧
  (0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat →
    ADL_ONE.toNat * (s.readU64 (mData + MktOff.oiShort)).toNat <
      ((s.readU64 (mData + MktOff.adlShort)).toNat + 1) * (s.readU64 (mData + MktOff.rawBasisShort)).toNat) ∧
  (s.readU64 (mData + MktOff.rawBasisLong) = 0 → s.readU64 (mData + MktOff.adlLong) = ADL_ONE) ∧
  (s.readU64 (mData + MktOff.rawBasisShort) = 0 → s.readU64 (mData + MktOff.adlShort) = ADL_ONE)

/-- Svm-level exact 1-ULP derived-ADL scale bound (direct SVM counterpart of `Spec.AdlScaleBound`):
    - When `rawBasis = 0`: `oi = 0 ∧ adl = ADL_ONE`,
    - When `0 < rawBasis`: `oi ≤ rawBasis ∧ adl * rawBasis ≤ ADL_ONE * oi < (adl + 1) * rawBasis`. -/
def SvmAdlScaleBound (mData : Ptr) (s : SvmState) : Prop :=
  let oiL := (s.readU64 (mData + MktOff.oiLong)).toNat
  let rL  := (s.readU64 (mData + MktOff.rawBasisLong)).toNat
  let aL  := (s.readU64 (mData + MktOff.adlLong)).toNat
  let oiS := (s.readU64 (mData + MktOff.oiShort)).toNat
  let rS  := (s.readU64 (mData + MktOff.rawBasisShort)).toNat
  let aS  := (s.readU64 (mData + MktOff.adlShort)).toNat
  (rL = 0 → oiL = 0 ∧ aL = ADL_ONE.toNat) ∧
  (0 < rL → oiL ≤ rL ∧ aL * rL ≤ ADL_ONE.toNat * oiL ∧ ADL_ONE.toNat * oiL < (aL + 1) * rL) ∧
  (rS = 0 → oiS = 0 ∧ aS = ADL_ONE.toNat) ∧
  (0 < rS → oiS ≤ rS ∧ aS * rS ≤ ADL_ONE.toNat * oiS ∧ ADL_ONE.toNat * oiS < (aS + 1) * rS)

/-- **`ActiveLegMarginPositive` (Svm-level per-market portfolio invariant)**:
    Every active non-flat leg of `fData` on market `mData` has `minMm ≤ cachedMm ∧ minMm ≤ cachedIm`. -/
def SvmPflMktActiveMarginPos (mData fData : Ptr) (s : SvmState) : Prop :=
  let mid := s.readU64 (mData + MktOff.marketId)
  let minMm := (s.readU64 (mData + MktOff.minMm)).toNat
  ∀ j : UInt64, j.toNat < 8 →
    let lp := Program.legPtrAt fData j
    s.readU8 (lp + LegOff.active) ≠ 0 →
    s.readU64 (lp + LegOff.marketId) = mid →
    s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
    0 < (s.readU64 (lp + LegOff.rawBasis)).toNat →
    minMm ≤ (s.readU64 (lp + LegOff.cachedMm)).toNat ∧
    minMm ≤ (s.readU64 (lp + LegOff.cachedIm)).toNat

/-- **Positive Effective Quantity (`SvmPflMktEffQtyPos`)**:
    Every active leg of `fData` on market `mData` with nonzero `rawBasis` has strictly positive
    effective quantity `0 < mulDivNat rawBasis adlSide ADL_ONE`. -/
def SvmPflMktEffQtyPos (mData fData : Ptr) (s : SvmState) : Prop :=
  let mid := s.readU64 (mData + MktOff.marketId)
  ∀ j : UInt64, j.toNat < 8 →
    let lp := Program.legPtrAt fData j
    s.readU8 (lp + LegOff.active) ≠ 0 →
    s.readU64 (lp + LegOff.marketId) = mid →
    0 < (s.readU64 (lp + LegOff.rawBasis)).toNat →
    let adlSide := if s.readU8 (lp + LegOff.side) = SIDE_LONG
      then s.readU64 (mData + MktOff.adlLong)
      else s.readU64 (mData + MktOff.adlShort)
    0 < mulDivNat (s.readU64 (lp + LegOff.rawBasis)).toNat adlSide.toNat ADL_ONE.toNat

/-- Tight stack room needed by `Program.tradeCore` (`736` in Mode 0, `704` in Modes 1/2/3). -/
abbrev tradeCoreStackNeed (mode : UInt8) : Nat := if mode = 0 then 736 else 704

/-- Byte-for-byte preservation of all leg slots on other markets (`marketId ≠ mid`):
    1. Any active leg slot `j < 8` with `marketId ≠ mid` is byte-for-byte unchanged across all 104 bytes.
    2. Any inactive (`active = 0`) or `marketId = mid` slot remains inactive or `marketId = mid`. -/
def OtherMktLegsPres (fData : Ptr) (mid : UInt64) (s s' : SvmState) : Prop :=
  ∀ j : UInt64, j.toNat < 8 →
    let lp := Program.legPtrAt fData j
    (s.readU8 (lp + LegOff.active) ≠ 0 ∧ s.readU64 (lp + LegOff.marketId) ≠ mid →
      ∀ off : UInt64, off.toNat < PflOff.legStride.toNat → s'.mem (lp + off) = s.mem (lp + off)) ∧
    ((s.readU8 (lp + LegOff.active) = 0 ∨ s.readU64 (lp + LegOff.marketId) = mid) →
      s'.readU8 (lp + LegOff.active) = 0 ∨ s'.readU64 (lp + LegOff.marketId) = mid)

theorem legBytes_readU8_eq {lp o : UInt64} {s s' : SvmState}
    (hFit : o.toNat < PflOff.legStride.toNat)
    (hBytes : ∀ off : UInt64, off.toNat < PflOff.legStride.toNat → s'.mem (lp + off) = s.mem (lp + off)) :
    s'.readU8 (lp + o) = s.readU8 (lp + o) := hBytes o hFit

theorem legBytes_readU64_eq {lp o : UInt64} {s s' : SvmState}
    (hFit : o.toNat + 8 ≤ PflOff.legStride.toNat)
    (hBytes : ∀ off : UInt64, off.toNat < PflOff.legStride.toNat → s'.mem (lp + off) = s.mem (lp + off)) :
    s'.readU64 (lp + o) = s.readU64 (lp + o) := by
  have hStep : ∀ k : UInt64, k.toNat < 8 → s'.mem (lp + o + k) = s.mem (lp + o + k) := fun k hk => by
    rw [UInt64.add_assoc]
    have hStr : PflOff.legStride.toNat = 104 := rfl
    exact hBytes (o + k) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hStep2 : ∀ k1 k2 : UInt64, k1.toNat + k2.toNat < 8 → s'.mem (lp + o + k1 + k2) = s.mem (lp + o + k1 + k2) :=
    fun k1 k2 hk => by
      rw [UInt64.add_assoc (lp + o) k1 k2]
      exact hStep (k1 + k2) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  unfold SvmState.readU64 SvmState.readU32
  have h0 : s'.mem (lp + o) = s.mem (lp + o) := hBytes o (by omega)
  rw [h0, hStep 1 (by decide), hStep 2 (by decide), hStep 3 (by decide),
      hStep 4 (by decide), hStep2 4 1 (by decide), hStep2 4 2 (by decide), hStep2 4 3 (by decide)]

theorem OtherMktLegsPres.refl (fData mid : UInt64) (s : SvmState) :
    OtherMktLegsPres fData mid s s :=
  fun _ _ => ⟨fun _ _ _ => rfl, id⟩

theorem OtherMktLegsPres.trans {fData mid : UInt64} {s s1 s2 : SvmState}
    (h1 : OtherMktLegsPres fData mid s s1) (h2 : OtherMktLegsPres fData mid s1 s2) :
    OtherMktLegsPres fData mid s s2 := fun j hj =>
  ⟨fun hPre off hOff => by
      have hB1 := (h1 j hj).1 hPre
      have hAct1 : s1.readU8 (Program.legPtrAt fData j + LegOff.active) ≠ 0 := by
        rw [legBytes_readU8_eq (by decide) hB1]; exact hPre.1
      have hMid1 : s1.readU64 (Program.legPtrAt fData j + LegOff.marketId) ≠ mid := by
        rw [legBytes_readU64_eq (by decide) hB1]; exact hPre.2
      exact ((h2 j hj).1 ⟨hAct1, hMid1⟩ off hOff).trans (hB1 off hOff),
   fun h0 => (h2 j hj).2 ((h1 j hj).2 h0)⟩

theorem legBytes_eq_of_memEqOutside {fData j : UInt64} {s s' : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fData) (hj : j.toNat < 8)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (Program.legPtrAt fData j) PflOff.legStride x → ¬ R x) :
    ∀ off : UInt64, off.toNat < PflOff.legStride.toNat →
      s'.mem (Program.legPtrAt fData j + off) = s.mem (Program.legPtrAt fData j + off) := fun off hOff => by
  have hLpV := legPtrAt_spanValid hf hj
  have h1 : (1 : UInt64).toNat = 1 := rfl
  exact hLpV.memEqOutside_readU8 (off := off) (by omega) hMem fun hr =>
    hDisj _ (hLpV.inSpan_sub (off := off) (w := 1) (by omega) ⟨Nat.le_refl _, by omega⟩) hr

theorem OtherMktLegsPres.of_allLegsUnchanged {fData mid : UInt64} {s s' : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fData) (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ j : UInt64, j.toNat < 8 → ∀ x, inSpan (Program.legPtrAt fData j) PflOff.legStride x → ¬ R x) :
    OtherMktLegsPres fData mid s s' := fun j hj => by
  have hB := legBytes_eq_of_memEqOutside hf hj hMem (hDisj j hj)
  exact ⟨fun _ => hB, fun h => by rw [legBytes_readU8_eq (by decide) hB, legBytes_readU64_eq (by decide) hB]; exact h⟩

theorem OtherMktLegsPres.of_singleSlot {fData mid slot : UInt64} {s s' : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fData) (hSlot : slot.toNat < 8)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hOtherDisj : ∀ j : UInt64, j.toNat < 8 → j ≠ slot → ∀ x, inSpan (Program.legPtrAt fData j) PflOff.legStride x → ¬ R x)
    (hPreSlot : s.readU8 (Program.legPtrAt fData slot + LegOff.active) = 0 ∨
                s.readU64 (Program.legPtrAt fData slot + LegOff.marketId) = mid)
    (hPostSlot : s'.readU8 (Program.legPtrAt fData slot + LegOff.active) = 0 ∨
                 s'.readU64 (Program.legPtrAt fData slot + LegOff.marketId) = mid) :
    OtherMktLegsPres fData mid s s' := fun j hj => by
  by_cases hEq : j = slot
  · subst hEq
    exact ⟨fun ⟨hAct, hMid⟩ => False.elim (hPreSlot.elim hAct hMid), fun _ => hPostSlot⟩
  · have hB := legBytes_eq_of_memEqOutside hf hj hMem (hOtherDisj j hj hEq)
    exact ⟨fun _ => hB, fun h => by rw [legBytes_readU8_eq (by decide) hB, legBytes_readU64_eq (by decide) hB]; exact h⟩

/-! #### Kernel 7e: Factored `bilateralReduceCore` (Refactor #2 — Shared by `tradeCore` Mode 1 & Op 15) -/

/-- Exact write footprint of `Program.bilateralReduceCore`: OI/rawBasis/ADL
    + `LegRawFootprint` on both `fLData` and `fSData` (+ stack). -/
def BilateralReduceFootprint (mData fLData fSData slotL slotS : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
    inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
    inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
    LegRawFootprint mData fLData slotL x ∨
    LegRawFootprint mData fSData slotS x

/-- Bundled postcondition for `Program.bilateralReduceCore`, reused by BOTH `tradeCore` (`mode = 1`)
    AND `handleForceClosePair` (`Op 15`). -/
structure BilateralReducePost (mData fLData fSData : Ptr)
    (slotL slotS qty redL redS : UInt64) (requirePosRemEff : Bool)
    (s s' : SvmState) : Prop where
  memOut       : memEqOutside s'.mem s.mem (MemStackOr (BilateralReduceFootprint mData fLData fSData slotL slotS))
  st           : StackStep s s' 112
  qtyLeL       : qty.toNat ≤ (s.readU64 (mData + MktOff.oiLong)).toNat
  qtyLeS       : qty.toNat ≤ (s.readU64 (mData + MktOff.oiShort)).toNat
  redLPos      : 0 < redL.toNat
  redSPos      : 0 < redS.toNat
  redLLeMkt    : redL.toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat
  redSLeMkt    : redS.toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat
  redLLeLeg    : redL.toNat ≤ (s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat
  redSLeLeg    : redS.toNat ≤ (s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat
  oiL'         : s'.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) - qty
  oiS'         : s'.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) - qty
  rMktL'       : s'.readU64 (mData + MktOff.rawBasisLong) = s.readU64 (mData + MktOff.rawBasisLong) - redL
  rMktS'       : s'.readU64 (mData + MktOff.rawBasisShort) = s.readU64 (mData + MktOff.rawBasisShort) - redS
  oiLLeR'      : (s'.readU64 (mData + MktOff.oiLong)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat
  oiSLeR'      : (s'.readU64 (mData + MktOff.oiShort)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat
  adlL'        : (s'.readU64 (mData + MktOff.adlLong)).toNat =
                   deriveAdlNat (s'.readU64 (mData + MktOff.oiLong)).toNat (s'.readU64 (mData + MktOff.rawBasisLong)).toNat
  adlS'        : (s'.readU64 (mData + MktOff.adlShort)).toNat =
                   deriveAdlNat (s'.readU64 (mData + MktOff.oiShort)).toNat (s'.readU64 (mData + MktOff.rawBasisShort)).toNat
  adlScale'    : SvmAdlScaleBound mData s'
  adlProRata'  : SvmMktAdlProRataInv mData s'
  adlMono      : qty.toNat * (s.readU64 (mData + MktOff.rawBasisLong)).toNat ≤ redL.toNat * (s.readU64 (mData + MktOff.oiLong)).toNat →
                 qty.toNat * (s.readU64 (mData + MktOff.rawBasisShort)).toNat ≤ redS.toNat * (s.readU64 (mData + MktOff.oiShort)).toNat →
                 SvmAdlScaleBound mData s →
                 (s.readU64 (mData + MktOff.adlLong)).toNat ≤ (s'.readU64 (mData + MktOff.adlLong)).toNat ∧
                 (s.readU64 (mData + MktOff.adlShort)).toNat ≤ (s'.readU64 (mData + MktOff.adlShort)).toNat
  rLegL'       : s'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) =
                   s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL
  rLegS'       : s'.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) =
                   s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS
  sideL'       : s'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) =
                   if s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL == 0 then SIDE_FLAT
                   else s.readU8 (Program.legPtrAt fLData slotL + LegOff.side)
  sideS'       : s'.readU8 (Program.legPtrAt fSData slotS + LegOff.side) =
                   if s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS == 0 then SIDE_FLAT
                   else s.readU8 (Program.legPtrAt fSData slotS + LegOff.side)
  entryKL'     : s'.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) =
                   s.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK)
  entryKS'     : s'.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) =
                   s.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK)
  idL'         : s'.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = s.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ∧
                 s'.readU64 (Program.legPtrAt fLData slotL + LegOff.marketId) = s.readU64 (Program.legPtrAt fLData slotL + LegOff.marketId)
  idS'         : s'.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = s.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ∧
                 s'.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = s.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId)
  capL'        : (s'.readU64 (fLData + PflOff.capital)).toNat + (s'.readU64 (fLData + PflOff.totalLockedMm)).toNat =
                   (s.readU64 (fLData + PflOff.capital)).toNat + (s.readU64 (fLData + PflOff.totalLockedMm)).toNat
  capS'        : (s'.readU64 (fSData + PflOff.capital)).toNat + (s'.readU64 (fSData + PflOff.totalLockedMm)).toNat =
                   (s.readU64 (fSData + PflOff.capital)).toNat + (s.readU64 (fSData + PflOff.totalLockedMm)).toNat
  marginPosL'  : s'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) ≠ SIDE_FLAT →
                 0 < (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat →
                 (s.readU64 (mData + MktOff.minMm)).toNat ≤ (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.cachedMm)).toNat ∧
                 (s.readU64 (mData + MktOff.minMm)).toNat ≤ (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.cachedIm)).toNat
  marginPosS'  : s'.readU8 (Program.legPtrAt fSData slotS + LegOff.side) ≠ SIDE_FLAT →
                 0 < (s'.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat →
                 (s.readU64 (mData + MktOff.minMm)).toNat ≤ (s'.readU64 (Program.legPtrAt fSData slotS + LegOff.cachedMm)).toNat ∧
                 (s.readU64 (mData + MktOff.minMm)).toNat ≤ (s'.readU64 (Program.legPtrAt fSData slotS + LegOff.cachedIm)).toNat
  effPosL'     : requirePosRemEff = true →
                 0 < (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat →
                 0 < mulDivNat (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat
                       (s'.readU64 (mData + MktOff.adlLong)).toNat ADL_ONE.toNat
  effPosS'     : requirePosRemEff = true →
                 0 < (s'.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat →
                 0 < mulDivNat (s'.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat
                       (s'.readU64 (mData + MktOff.adlShort)).toNat ADL_ONE.toNat

/-- **Factored Bilateral Reduce Core Spec (`kernel_bilateralReduceCore_spec` — Refactor #2)**:
    Single reusable spec for `Program.bilateralReduceCore`, reused by BOTH `tradeCore` (`mode = 1`)
    AND `handleForceClosePair` (`Op 15`). -/
theorem kernel_bilateralReduceCore_spec
    (mData fLData fSData slotL slotS qty redL redS curSlot : UInt64)
    (requirePosRemEff : Bool) (s s' : SvmState)
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 112)
    (hok : Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot
             requirePosRemEff s = .ok () s') :
    BilateralReducePost mData fLData fSData slotL slotS qty redL redS requirePosRemEff s s' := by
  let lpL := Program.legPtrAt fLData slotL
  let lpS := Program.legPtrAt fSData slotS
  have hLpL := legPtrAt_spanValid hfL hIdxL
  have hLpS := legPtrAt_spanValid hfS hIdxS
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.bilateralReduceCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨hReq1, hok⟩ := bind_require_ok hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq1
  have hQtyLeL : qty.toNat ≤ (s.readU64 (mData + MktOff.oiLong)).toNat := UInt64.le_iff_toNat_le.mp hReq1.1.1.1.1.1
  have hQtyLeS : qty.toNat ≤ (s.readU64 (mData + MktOff.oiShort)).toNat := UInt64.le_iff_toNat_le.mp hReq1.1.1.1.1.2
  have hRedLPos : 0 < redL.toNat := UInt64.lt_iff_toNat_lt.mp hReq1.1.1.1.2
  have hRedSPos : 0 < redS.toNat := UInt64.lt_iff_toNat_lt.mp hReq1.1.1.2
  have hRedLLeMkt : redL.toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat := UInt64.le_iff_toNat_le.mp hReq1.1.2
  have hRedSLeMkt : redS.toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat := UInt64.le_iff_toNat_le.mp hReq1.2
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨hReq2, hok⟩ := bind_require_ok hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq2
  have hRedLLeLeg : redL.toNat ≤ (s.readU64 (lpL + LegOff.rawBasis)).toNat := UInt64.le_iff_toNat_le.mp hReq2.1
  have hRedSLeLeg : redS.toNat ≤ (s.readU64 (lpS + LegOff.rawBasis)).toNat := UInt64.le_iff_toNat_le.mp hReq2.2
  let oiL' := s.readU64 (mData + MktOff.oiLong) - qty
  let oiS' := s.readU64 (mData + MktOff.oiShort) - qty
  let rMktL' := s.readU64 (mData + MktOff.rawBasisLong) - redL
  let rMktS' := s.readU64 (mData + MktOff.rawBasisShort) - redS
  have ⟨hReq3, hok⟩ := bind_require_ok hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq3
  have hOiLLeR' : oiL'.toNat ≤ rMktL'.toNat := UInt64.le_iff_toNat_le.mp hReq3.1
  have hOiSLeR' : oiS'.toNat ≤ rMktS'.toNat := UInt64.le_iff_toNat_le.mp hReq3.2
  rw [bind_ok_iff] at hok; rcases hok with ⟨adlL', sa, hDerL, hok⟩
  have ⟨hAdlLNat, hAccA, hStA⟩ := deriveAdlU64_spec oiL' rMktL' adlL' s sa (hSp.mono (by omega)) hDerL
  rw [bind_ok_iff] at hok; rcases hok with ⟨adlS', sb, hDerS, hok⟩
  have ⟨hAdlSNat, hAccB, hStB⟩ := deriveAdlU64_spec oiS' rMktS' adlS' sa sb (hStA.room_after (need := 104) hSp |>.mono (by omega)) hDerS
  have hSpB : StackRoom sb 96 := (hStA.trans hStB).room_after (need := 96) hSp
  -- Optional `requirePosRemEff` check (`AccMemUnchanged`, `StackStep 16`)
  have hSC : ∃ sc, AccMemUnchanged sb sc ∧ StackStep sb sc 16 ∧
      (requirePosRemEff = true → 0 < (s.readU64 (lpL + LegOff.rawBasis) - redL).toNat →
        0 < mulDivNat (s.readU64 (lpL + LegOff.rawBasis) - redL).toNat adlL'.toNat ADL_ONE.toNat) ∧
      (requirePosRemEff = true → 0 < (s.readU64 (lpS + LegOff.rawBasis) - redS).toNat →
        0 < mulDivNat (s.readU64 (lpS + LegOff.rawBasis) - redS).toNat adlS'.toNat ADL_ONE.toNat) ∧
      (do storeU64 mData MktOff.oiLong oiL'
          storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rMktL'
          storeU64 mData MktOff.rawBasisShort rMktS'
          storeU64 mData MktOff.adlLong adlL'
          storeU64 mData MktOff.adlShort adlS'
          Program.debitLegRaw mData fLData slotL redL curSlot
          Program.debitLegRaw mData fSData slotS redS curSlot) sc = .ok () s' := by
    cases requirePosRemEff
    · simp only [Bool.false_eq_true, ↓reduceIte] at hok
      exact ⟨sb, AccMemUnchanged.refl sb, StackStep.refl sb 16, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, hok⟩
    · simp only [↓reduceIte] at hok
      have hLRes : ∃ sc1, AccMemUnchanged sb sc1 ∧ StackStep sb sc1 8 ∧
          (0 < (s.readU64 (lpL + LegOff.rawBasis) - redL).toNat →
            0 < mulDivNat (s.readU64 (lpL + LegOff.rawBasis) - redL).toNat adlL'.toNat ADL_ONE.toNat) ∧
          (if s.readU64 (lpS + LegOff.rawBasis) - redS > 0 then do
            let __do_lift ← Math.mulDiv64 (s.readU64 (lpS + LegOff.rawBasis) - redS) adlS' ADL_ONE
            SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
            storeU64 mData MktOff.oiLong oiL'
            storeU64 mData MktOff.oiShort oiS'
            storeU64 mData MktOff.rawBasisLong rMktL'
            storeU64 mData MktOff.rawBasisShort rMktS'
            storeU64 mData MktOff.adlLong adlL'
            storeU64 mData MktOff.adlShort adlS'
            Program.debitLegRaw mData fLData slotL redL curSlot
            Program.debitLegRaw mData fSData slotS redS curSlot
          else do
            storeU64 mData MktOff.oiLong oiL'
            storeU64 mData MktOff.oiShort oiS'
            storeU64 mData MktOff.rawBasisLong rMktL'
            storeU64 mData MktOff.rawBasisShort rMktS'
            storeU64 mData MktOff.adlLong adlL'
            storeU64 mData MktOff.adlShort adlS'
            Program.debitLegRaw mData fLData slotL redL curSlot
            Program.debitLegRaw mData fSData slotS redS curSlot) sc1 = .ok () s' := by
        by_cases hgt : s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL > 0
        · simp only [hgt, ↓reduceIte] at hok
          rw [bind_ok_iff] at hok; rcases hok with ⟨eL, s1, hMul, hok⟩
          have ⟨_, heL, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ adlL' ADL_ONE eL sb s1 (hSpB.mono (by omega)) hMul
          rw [MathSpecs.floorMulDiv_eq_mulDivNat] at heL
          have ⟨hReqL, hRest⟩ := bind_require_ok hok
          exact ⟨s1, hAcc1, hSt1, fun _ => by rw [← heL]; exact UInt64.lt_iff_toNat_lt.mp (decide_eq_true_eq.mp hReqL), hRest⟩
        · simp only [hgt, ↓reduceIte] at hok
          exact ⟨sb, AccMemUnchanged.refl _, StackStep.refl _ 8, fun hpos => absurd (UInt64.lt_iff_toNat_lt.mpr (show (0 : UInt64).toNat < _ from hpos)) hgt, hok⟩
      rcases hLRes with ⟨sc1, hAccL, hStL, hEffL, hok⟩
      have hSpC1 : StackRoom sc1 8 := (hStL.room_after (need := 88) hSpB).mono (by omega)
      by_cases hgt : s.readU64 (lpS + LegOff.rawBasis) - redS > 0
      · simp only [hgt, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨eS, sc, hMul, hok⟩
        have ⟨_, heS, _, _, hSt2, hAcc2, _, _⟩ := MathSpecs.mulDiv64_full_spec _ adlS' ADL_ONE eS sc1 sc hSpC1 hMul
        rw [MathSpecs.floorMulDiv_eq_mulDivNat] at heS
        have ⟨hReqS, hRest⟩ := bind_require_ok hok
        exact ⟨sc, hAccL.trans hAcc2, hStL.trans hSt2, fun _ => hEffL, fun _ _ => by rw [← heS]; exact UInt64.lt_iff_toNat_lt.mp (decide_eq_true_eq.mp hReqS), hRest⟩
      · simp only [hgt, ↓reduceIte] at hok
        exact ⟨sc1, hAccL, stackStep_mono hStL (by omega), fun _ => hEffL,
          fun _ hpos => absurd (UInt64.lt_iff_toNat_lt.mpr (show (0 : UInt64).toNat < _ from hpos)) hgt, hok⟩
  rcases hSC with ⟨sc, hAccC, hStC, hEffL, hEffS, hok⟩
  have hAcc0C : AccMemUnchanged s sc := (hAccA.trans hAccB).trans hAccC
  have hSt0C : StackStep s sc 32 := (hStA.trans hStB).trans hStC
  -- 6 market stores (`oiLong`, `oiShort`, `rawBasisLong`, `rawBasisShort`, `adlLong`, `adlShort`)
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, st1, hW1, hok⟩; rw [storeU64_ok_iff] at hW1; subst st1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, st2, hW2, hok⟩; rw [storeU64_ok_iff] at hW2; subst st2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, st3, hW3, hok⟩; rw [storeU64_ok_iff] at hW3; subst st3
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, st4, hW4, hok⟩; rw [storeU64_ok_iff] at hW4; subst st4
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, st5, hW5, hok⟩; rw [storeU64_ok_iff] at hW5; subst st5
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sM, hW6, hok⟩; rw [storeU64_ok_iff] at hW6; subst sM
  let sM := (((((sc.writeU64 (mData + MktOff.oiLong) oiL').writeU64 (mData + MktOff.oiShort) oiS').writeU64
      (mData + MktOff.rawBasisLong) rMktL').writeU64 (mData + MktOff.rawBasisShort) rMktS').writeU64
      (mData + MktOff.adlLong) adlL').writeU64 (mData + MktOff.adlShort) adlS'
  have hMM : memEqOutside sM.mem sc.mem (fun x =>
      inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
      inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
      inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) := fun x hx => by
    dsimp only [sM]
    rw [mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.adlShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))),
        mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.adlLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.oiShort (by decide)) (fun h => hx (Or.inr (Or.inl h))),
        mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.oiLong (by decide)) (fun h => hx (Or.inl h))]
  have hReadM6 : sM.readU64 (mData + MktOff.oiLong) = oiL' ∧
      sM.readU64 (mData + MktOff.oiShort) = oiS' ∧
      sM.readU64 (mData + MktOff.rawBasisLong) = rMktL' ∧
      sM.readU64 (mData + MktOff.rawBasisShort) = rMktS' ∧
      sM.readU64 (mData + MktOff.adlLong) = adlL' ∧
      sM.readU64 (mData + MktOff.adlShort) = adlS' := by
    have hD : ∀ {st : SvmState} {o1 o2 v2 : UInt64},
        o1.toNat + 8 ≤ MktOff.size.toNat → o2.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o1, size := 8 } : FieldSpan).disjoint { off := o2, size := 8 } = true →
        (st.writeU64 (mData + o2) v2).readU64 (mData + o1) = st.readU64 (mData + o1) := fun {st o1 o2 v2} hf1 hf2 hdj =>
      readU64_eq_of_memEqRange (hNW_M o1 hf1) fun x hx =>
        mem_writeU64_outside_span st _ x v2 (hNW_M o2 hf2) (spanValid_field_disj hm hf1 hf2 hdj hx)
    refine ⟨?_, ?_, ?_, ?_, ?_, SvmState.readU64_writeU64_same _ _ _⟩
    · dsimp only [sM]
      rw [hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide),
          hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide),
          hD (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
    · dsimp only [sM]
      rw [hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide),
          hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide),
          SvmState.readU64_writeU64_same]
    · dsimp only [sM]
      rw [hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide),
          hD (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
    · dsimp only [sM]
      rw [hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide),
          SvmState.readU64_writeU64_same]
    · dsimp only [sM]
      rw [hD (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  have hM0M : memEqOutside sM.mem s.mem (MemStackOr (fun x =>
      inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
      inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
      inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x)) := fun x hx => by
    rw [hMM x (fun h => hx (Or.inr h)), hAcc0C x (fun h => hx (Or.inl h))]
  -- Two `debitLegRaw` calls (`fLData`, then `fSData`)
  have hSpM : StackRoom sM 80 := hSt0C.room_after (need := 80) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sL, hDebL, hDebS⟩
  have ⟨hML, hStL, hRawL1, hSideL1, hEKL1, _, hActL1, hMidL1, hCapL1, hMargL1⟩ :=
    kernel_debitLegRaw_spec mData fLData slotL redL curSlot sM sL hm hfL hIdxL hMFL (hSpM.mono (by omega)) hDebL
  have hSpL : StackRoom sL 40 := hStL.room_after (need := 40) hSpM
  have ⟨hMS, hStS, hRawS2, hSideS2, hEKS2, _, hActS2, hMidS2, hCapS2, hMargS2⟩ :=
    kernel_debitLegRaw_spec mData fSData slotS redS curSlot sL s' hm hfS hIdxS hMFS hSpL hDebS
  -- Helper: any `fLData` read is preserved across `s → sM`, and any `fSData` read across `s → sM → sL`; `fLData` preserved across `sL → s'`
  have hNotM6Pfl : ∀ (fX : Ptr), PflPtrValid fX → spansDisjoint mData MktOff.size fX PflOff.size →
      ∀ o w : UInt64, o.toNat + w.toNat ≤ PflOff.size.toNat →
      ∀ x, inSpan (fX + o) w x → ¬ (inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
        inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
        inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) := fun fX hfX hMFX o w hFit x hx => by
    rintro (h | h | h | h | h | h)
    · exact not_inSpan_of_spansDisjoint hMFX (hfX.inSpan_sub hFit hx) (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMFX (hfX.inSpan_sub hFit hx) (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMFX (hfX.inSpan_sub hFit hx) (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMFX (hfX.inSpan_sub hFit hx) (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMFX (hfX.inSpan_sub hFit hx) (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMFX (hfX.inSpan_sub hFit hx) (hm.inSpan_sub (by decide) h)
  have hNotLegRawOther : ∀ (fX fY slotX : Ptr), PflPtrValid fX → PflPtrValid fY → slotX.toNat < 8 →
      spansDisjoint mData MktOff.size fY PflOff.size → spansDisjoint fX PflOff.size fY PflOff.size →
      ∀ o w : UInt64, o.toNat + w.toNat ≤ PflOff.size.toNat →
      ∀ x, inSpan (fY + o) w x → ¬ LegRawFootprint mData fX slotX x := fun fX fY slotX hfX hfY hIdxX hMFY hXY o w hFit x hx hr => by
    rcases hr with h | h
    · exact not_inSpan_of_spansDisjoint hMFY (hfY.inSpan_sub hFit hx) (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hXY (hfY.inSpan_sub hFit hx) ((syncLegFootprint_sub_pflMut hfX hIdxX h).subset_pfl hfX)
  have hNotLegRawMkt : ∀ (fX slotX : Ptr), PflPtrValid fX → slotX.toNat < 8 →
      spansDisjoint mData MktOff.size fX PflOff.size →
      ∀ o w : UInt64, o.toNat + w.toNat ≤ MktOff.size.toNat →
      ({ off := o, size := w } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      ∀ x, inSpan (mData + o) w x → ¬ LegRawFootprint mData fX slotX x := fun fX slotX hfX hIdxX hMFX o w hFit hdj x hx hr => by
    rcases hr with h | h
    · exact spanValid_field_disj hm hFit (by decide) hdj hx h
    · exact not_inSpan_of_spansDisjoint hMFX ((syncLegFootprint_sub_pflMut hfX hIdxX h).subset_pfl hfX) (hm.inSpan_sub hFit hx)
  -- Market fields unchanged across `sM → sL → s'` (anything disjoint from `activeLegs`)
  have hEqMLS_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s'.readU64 (mData + o) = sM.readU64 (mData + o) := fun o hf' hdj => by
    rw [hm.memEqOutside_readU64 hf' hMS (hNotLegRawMkt fSData slotS hfS hIdxS hMFS o 8 hf' hdj),
        hm.memEqOutside_readU64 hf' hML (hNotLegRawMkt fLData slotL hfL hIdxL hMFL o 8 hf' hdj)]
  have hEqM0_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      sM.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 d6 =>
    hm.memEqOutside_readU64 hf' hM0M fun x hx hr => by
      rcases hr with h | h | h | h | h | h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact spanValid_field_disj hm hf' (by decide) d3 hx h
      · exact spanValid_field_disj hm hf' (by decide) d4 hx h
      · exact spanValid_field_disj hm hf' (by decide) d5 hx h
      · exact spanValid_field_disj hm hf' (by decide) d6 hx h
  -- Compose footprint & stack step
  have hMOut : memEqOutside s'.mem s.mem (MemStackOr (BilateralReduceFootprint mData fLData fSData slotL slotS)) := fun x hx => by
    rw [hMS x (fun h => hx (h.elim Or.inl (fun hr => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))))))),
        hML x (fun h => hx (h.elim Or.inl (fun hr => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))))))),
        hM0M x (fun h => hx (h.elim Or.inl (fun hr => Or.inr (by
          rcases hr with h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))]
  have hStFinal : StackStep s s' 112 := (hSt0C.trans hStL).trans hStS
  -- Final market reads
  have hOiLFinal : s'.readU64 (mData + MktOff.oiLong) = oiL' :=
    (hEqMLS_M MktOff.oiLong (by decide) (by decide)).trans hReadM6.1
  have hOiSFinal : s'.readU64 (mData + MktOff.oiShort) = oiS' :=
    (hEqMLS_M MktOff.oiShort (by decide) (by decide)).trans hReadM6.2.1
  have hRMLFinal : s'.readU64 (mData + MktOff.rawBasisLong) = rMktL' :=
    (hEqMLS_M MktOff.rawBasisLong (by decide) (by decide)).trans hReadM6.2.2.1
  have hRMSFinal : s'.readU64 (mData + MktOff.rawBasisShort) = rMktS' :=
    (hEqMLS_M MktOff.rawBasisShort (by decide) (by decide)).trans hReadM6.2.2.2.1
  have hAdlLFinal : s'.readU64 (mData + MktOff.adlLong) = adlL' :=
    (hEqMLS_M MktOff.adlLong (by decide) (by decide)).trans hReadM6.2.2.2.2.1
  have hAdlSFinal : s'.readU64 (mData + MktOff.adlShort) = adlS' :=
    (hEqMLS_M MktOff.adlShort (by decide) (by decide)).trans hReadM6.2.2.2.2.2
  -- Frame reads on `fLData` (`s → sM` and `sL → s'`) and `fSData` (`s → sM → sL`)
  have hPfl0M64 : ∀ (fX : Ptr), PflPtrValid fX → spansDisjoint mData MktOff.size fX PflOff.size →
      ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sM.readU64 (fX + o) = s.readU64 (fX + o) := fun fX hfX hMFX o hf' =>
    hfX.memEqOutside_readU64 hf' hM0M (hNotM6Pfl fX hfX hMFX o 8 hf')
  have hLp0M64 : ∀ (fX slotX : Ptr), PflPtrValid fX → slotX.toNat < 8 → spansDisjoint mData MktOff.size fX PflOff.size →
      ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
      sM.readU64 (Program.legPtrAt fX slotX + o) = s.readU64 (Program.legPtrAt fX slotX + o) := fun fX slotX hfX hIdxX hMFX o hf' =>
    let hLpX := legPtrAt_spanValid hfX hIdxX
    hLpX.memEqOutside_readU64 hf' hM0M fun x hx hr =>
      hNotM6Pfl fX hfX hMFX 0 PflOff.size (by simp) x (by rw [UInt64.add_zero]; exact legPtrAt_inSpan_pfl hfX hIdxX (hLpX.inSpan_sub hf' hx)) hr
  have hLp0M8 : ∀ (fX slotX : Ptr), PflPtrValid fX → slotX.toNat < 8 → spansDisjoint mData MktOff.size fX PflOff.size →
      ∀ o : UInt64, o.toNat < PflOff.legStride.toNat →
      sM.readU8 (Program.legPtrAt fX slotX + o) = s.readU8 (Program.legPtrAt fX slotX + o) := fun fX slotX hfX hIdxX hMFX o hf' => by
    let hLpX := legPtrAt_spanValid hfX hIdxX
    have hIn : inSpan (Program.legPtrAt fX slotX + o) 1 (Program.legPtrAt fX slotX + o) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hLpX.memEqOutside_readU8 hf' hM0M fun hr =>
      hNotM6Pfl fX hfX hMFX 0 PflOff.size (by simp) _ (by rw [UInt64.add_zero]; exact legPtrAt_inSpan_pfl hfX hIdxX (hLpX.inSpan_sub (by have : (1 : UInt64).toNat = 1 := rfl; omega) hIn)) hr
  have hLPresS64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → s'.readU64 (fLData + o) = sL.readU64 (fLData + o) := fun o hf' =>
    hfL.memEqOutside_readU64 hf' hMS (hNotLegRawOther fSData fLData slotS hfS hfL hIdxS hMFL (spansDisjoint_symm hLS) o 8 hf')
  have hLpLPresS64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → s'.readU64 (lpL + o) = sL.readU64 (lpL + o) := fun o hf' =>
    hLpL.memEqOutside_readU64 hf' hMS fun x hx hr =>
      hNotLegRawOther fSData fLData slotS hfS hfL hIdxS hMFL (spansDisjoint_symm hLS) 0 PflOff.size (by simp) x
        (by rw [UInt64.add_zero]; exact legPtrAt_inSpan_pfl hfL hIdxL (hLpL.inSpan_sub hf' hx)) hr
  have hLpLPresS8 : ∀ o : UInt64, o.toNat < PflOff.legStride.toNat → s'.readU8 (lpL + o) = sL.readU8 (lpL + o) := fun o hf' => by
    have hIn : inSpan (lpL + o) 1 (lpL + o) := ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hLpL.memEqOutside_readU8 hf' hMS fun hr =>
      hNotLegRawOther fSData fLData slotS hfS hfL hIdxS hMFL (spansDisjoint_symm hLS) 0 PflOff.size (by simp) _
        (by rw [UInt64.add_zero]; exact legPtrAt_inSpan_pfl hfL hIdxL (hLpL.inSpan_sub (by have : (1 : UInt64).toNat = 1 := rfl; omega) hIn)) hr
  have hSPresL64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sL.readU64 (fSData + o) = sM.readU64 (fSData + o) := fun o hf' =>
    hfS.memEqOutside_readU64 hf' hML (hNotLegRawOther fLData fSData slotL hfL hfS hIdxL hMFS hLS o 8 hf')
  have hLpSPresL64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → sL.readU64 (lpS + o) = sM.readU64 (lpS + o) := fun o hf' =>
    hLpS.memEqOutside_readU64 hf' hML fun x hx hr =>
      hNotLegRawOther fLData fSData slotL hfL hfS hIdxL hMFS hLS 0 PflOff.size (by simp) x
        (by rw [UInt64.add_zero]; exact legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub hf' hx)) hr
  have hLpSPresL8 : ∀ o : UInt64, o.toNat < PflOff.legStride.toNat → sL.readU8 (lpS + o) = sM.readU8 (lpS + o) := fun o hf' => by
    have hIn : inSpan (lpS + o) 1 (lpS + o) := ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hLpS.memEqOutside_readU8 hf' hML fun hr =>
      hNotLegRawOther fLData fSData slotL hfL hfS hIdxL hMFS hLS 0 PflOff.size (by simp) _
        (by rw [UInt64.add_zero]; exact legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (by have : (1 : UInt64).toNat = 1 := rfl; omega) hIn)) hr
  have hMinM : sM.readU64 (mData + MktOff.minMm) = s.readU64 (mData + MktOff.minMm) :=
    hEqM0_M MktOff.minMm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMinL : sL.readU64 (mData + MktOff.minMm) = s.readU64 (mData + MktOff.minMm) :=
    (hm.memEqOutside_readU64 (by decide) hML (hNotLegRawMkt fLData slotL hfL hIdxL hMFL MktOff.minMm 8 (by decide) (by decide))).trans hMinM
  -- ADL invariants
  have hAdlScale' : SvmAdlScaleBound mData s' := by
    unfold SvmAdlScaleBound; rw [hOiLFinal, hOiSFinal, hRMLFinal, hRMSFinal, hAdlLFinal, hAdlSFinal, hAdlLNat, hAdlSNat]
    exact ⟨fun h0 => ⟨by omega, by rw [h0]; unfold deriveAdlNat; simp⟩,
           fun hPos => ⟨hOiLLeR', deriveAdlNat_mul_le _ _ hOiLLeR', deriveAdlNat_lt_succ hPos hOiLLeR'⟩,
           fun h0 => ⟨by omega, by rw [h0]; unfold deriveAdlNat; simp⟩,
           fun hPos => ⟨hOiSLeR', deriveAdlNat_mul_le _ _ hOiSLeR', deriveAdlNat_lt_succ hPos hOiSLeR'⟩⟩
  have hAdlProRata' : SvmMktAdlProRataInv mData s' := by
    unfold SvmMktAdlProRataInv; rw [hOiLFinal, hOiSFinal, hRMLFinal, hRMSFinal, hAdlLFinal, hAdlSFinal]
    refine ⟨hOiLLeR', hOiSLeR',
      by rw [hAdlLNat]; exact deriveAdlNat_le_adlOne _ _,
      by rw [hAdlSNat]; exact deriveAdlNat_le_adlOne _ _,
      by rw [hAdlLNat]; exact deriveAdlNat_mul_le _ _ hOiLLeR',
      by rw [hAdlSNat]; exact deriveAdlNat_mul_le _ _ hOiSLeR',
      fun hPos => by rw [hAdlLNat]; exact deriveAdlNat_lt_succ hPos hOiLLeR',
      fun hPos => by rw [hAdlSNat]; exact deriveAdlNat_lt_succ hPos hOiSLeR',
      fun h0 => UInt64.toNat_inj.mp (by rw [hAdlLNat, h0]; unfold deriveAdlNat; simp),
      fun h0 => UInt64.toNat_inj.mp (by rw [hAdlSNat, h0]; unfold deriveAdlNat; simp)⟩
  have hAdlMono : qty.toNat * (s.readU64 (mData + MktOff.rawBasisLong)).toNat ≤ redL.toNat * (s.readU64 (mData + MktOff.oiLong)).toNat →
      qty.toNat * (s.readU64 (mData + MktOff.rawBasisShort)).toNat ≤ redS.toNat * (s.readU64 (mData + MktOff.oiShort)).toNat →
      SvmAdlScaleBound mData s →
      (s.readU64 (mData + MktOff.adlLong)).toNat ≤ (s'.readU64 (mData + MktOff.adlLong)).toNat ∧
      (s.readU64 (mData + MktOff.adlShort)).toNat ≤ (s'.readU64 (mData + MktOff.adlShort)).toNat := fun hCrL hCrS hB => by
    rw [hAdlLFinal, hAdlSFinal, hAdlLNat, hAdlSNat]
    have hSubOiL : oiL'.toNat = (s.readU64 (mData + MktOff.oiLong)).toNat - qty.toNat := u64_sub_toNat_noWrap hQtyLeL
    have hSubOiS : oiS'.toNat = (s.readU64 (mData + MktOff.oiShort)).toNat - qty.toNat := u64_sub_toNat_noWrap hQtyLeS
    have hSubRL : rMktL'.toNat = (s.readU64 (mData + MktOff.rawBasisLong)).toNat - redL.toNat := u64_sub_toNat_noWrap hRedLLeMkt
    have hSubRS : rMktS'.toNat = (s.readU64 (mData + MktOff.rawBasisShort)).toNat - redS.toNat := u64_sub_toNat_noWrap hRedSLeMkt
    refine ⟨deriveAdlNat_mono_of_ratio hB.1 (fun hp => ⟨(hB.2.1 hp).1, (hB.2.1 hp).2.1⟩) (fun h0 => by omega) (fun _ => ?_),
            deriveAdlNat_mono_of_ratio hB.2.2.1 (fun hp => ⟨(hB.2.2.2 hp).1, (hB.2.2.2 hp).2.1⟩) (fun h0 => by omega) (fun _ => ?_)⟩
    · rw [hSubOiL, hSubRL]
      have h1 : (s.readU64 (mData + MktOff.oiLong)).toNat * ((s.readU64 (mData + MktOff.rawBasisLong)).toNat - redL.toNat) +
          (s.readU64 (mData + MktOff.oiLong)).toNat * redL.toNat =
          (s.readU64 (mData + MktOff.oiLong)).toNat * (s.readU64 (mData + MktOff.rawBasisLong)).toNat := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hRedLLeMkt]
      have h2 : ((s.readU64 (mData + MktOff.oiLong)).toNat - qty.toNat) * (s.readU64 (mData + MktOff.rawBasisLong)).toNat +
          qty.toNat * (s.readU64 (mData + MktOff.rawBasisLong)).toNat =
          (s.readU64 (mData + MktOff.oiLong)).toNat * (s.readU64 (mData + MktOff.rawBasisLong)).toNat := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hQtyLeL]
      have h3 : redL.toNat * (s.readU64 (mData + MktOff.oiLong)).toNat = (s.readU64 (mData + MktOff.oiLong)).toNat * redL.toNat := Nat.mul_comm _ _
      omega
    · rw [hSubOiS, hSubRS]
      have h1 : (s.readU64 (mData + MktOff.oiShort)).toNat * ((s.readU64 (mData + MktOff.rawBasisShort)).toNat - redS.toNat) +
          (s.readU64 (mData + MktOff.oiShort)).toNat * redS.toNat =
          (s.readU64 (mData + MktOff.oiShort)).toNat * (s.readU64 (mData + MktOff.rawBasisShort)).toNat := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hRedSLeMkt]
      have h2 : ((s.readU64 (mData + MktOff.oiShort)).toNat - qty.toNat) * (s.readU64 (mData + MktOff.rawBasisShort)).toNat +
          qty.toNat * (s.readU64 (mData + MktOff.rawBasisShort)).toNat =
          (s.readU64 (mData + MktOff.oiShort)).toNat * (s.readU64 (mData + MktOff.rawBasisShort)).toNat := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hQtyLeS]
      have h3 : redS.toNat * (s.readU64 (mData + MktOff.oiShort)).toNat = (s.readU64 (mData + MktOff.oiShort)).toNat * redS.toNat := Nat.mul_comm _ _
      omega
  -- Final leg fields
  have hRLegL' : s'.readU64 (lpL + LegOff.rawBasis) = s.readU64 (lpL + LegOff.rawBasis) - redL := by
    rw [hLpLPresS64 LegOff.rawBasis (by decide), hRawL1,
        hLp0M64 fLData slotL hfL hIdxL hMFL LegOff.rawBasis (by decide)]
  have hRLegS' : s'.readU64 (lpS + LegOff.rawBasis) = s.readU64 (lpS + LegOff.rawBasis) - redS := by
    rw [hRawS2, hLpSPresL64 LegOff.rawBasis (by decide),
        hLp0M64 fSData slotS hfS hIdxS hMFS LegOff.rawBasis (by decide)]
  exact ⟨hMOut, hStFinal, hQtyLeL, hQtyLeS, hRedLPos, hRedSPos, hRedLLeMkt, hRedSLeMkt, hRedLLeLeg, hRedSLeLeg,
    hOiLFinal, hOiSFinal, hRMLFinal, hRMSFinal,
    by rw [hOiLFinal, hRMLFinal]; exact hOiLLeR', by rw [hOiSFinal, hRMSFinal]; exact hOiSLeR',
    by rw [hAdlLFinal, hOiLFinal, hRMLFinal]; exact hAdlLNat,
    by rw [hAdlSFinal, hOiSFinal, hRMSFinal]; exact hAdlSNat,
    hAdlScale', hAdlProRata', hAdlMono, hRLegL', hRLegS',
    by rw [hLpLPresS8 LegOff.side (by decide), hSideL1,
           hLp0M64 fLData slotL hfL hIdxL hMFL LegOff.rawBasis (by decide),
           hLp0M8 fLData slotL hfL hIdxL hMFL LegOff.side (by decide)],
    by rw [hSideS2, hLpSPresL64 LegOff.rawBasis (by decide),
           hLp0M64 fSData slotS hfS hIdxS hMFS LegOff.rawBasis (by decide),
           hLpSPresL8 LegOff.side (by decide), hLp0M8 fSData slotS hfS hIdxS hMFS LegOff.side (by decide)],
    by rw [hLpLPresS64 LegOff.entryK (by decide), hEKL1,
           hLp0M64 fLData slotL hfL hIdxL hMFL LegOff.entryK (by decide)],
    by rw [hEKS2, hLpSPresL64 LegOff.entryK (by decide),
           hLp0M64 fSData slotS hfS hIdxS hMFS LegOff.entryK (by decide)],
    ⟨by rw [hLpLPresS8 LegOff.active (by decide), hActL1,
            hLp0M8 fLData slotL hfL hIdxL hMFL LegOff.active (by decide)],
     by rw [hLpLPresS64 LegOff.marketId (by decide), hMidL1,
            hLp0M64 fLData slotL hfL hIdxL hMFL LegOff.marketId (by decide)]⟩,
    ⟨by rw [hActS2, hLpSPresL8 LegOff.active (by decide),
            hLp0M8 fSData slotS hfS hIdxS hMFS LegOff.active (by decide)],
     by rw [hMidS2, hLpSPresL64 LegOff.marketId (by decide),
            hLp0M64 fSData slotS hfS hIdxS hMFS LegOff.marketId (by decide)]⟩,
    by rw [hLPresS64 PflOff.capital (by decide), hLPresS64 PflOff.totalLockedMm (by decide), hCapL1,
           hPfl0M64 fLData hfL hMFL PflOff.capital (by decide), hPfl0M64 fLData hfL hMFL PflOff.totalLockedMm (by decide)],
    by rw [hCapS2, hSPresL64 PflOff.capital (by decide), hSPresL64 PflOff.totalLockedMm (by decide),
           hPfl0M64 fSData hfS hMFS PflOff.capital (by decide), hPfl0M64 fSData hfS hMFS PflOff.totalLockedMm (by decide)],
    fun hS hR => by
      rw [hLpLPresS64 LegOff.cachedMm (by decide), hLpLPresS64 LegOff.cachedIm (by decide), ← hMinM]
      exact hMargL1 (by rw [← hLpLPresS8 LegOff.side (by decide)]; exact hS)
                    (by rw [← hLpLPresS64 LegOff.rawBasis (by decide)]; exact hR),
    fun hS hR => by
      rw [← hMinL]
      exact hMargS2 hS hR,
    fun hReq hPos => by rw [hRLegL', hAdlLFinal]; exact hEffL hReq (by rw [← hRLegL']; exact hPos),
    fun hReq hPos => by rw [hRLegS', hAdlSFinal]; exact hEffS hReq (by rw [← hRLegS']; exact hPos)⟩

/-- Unconditional, composable core postcondition for `tradeCore` / `tradeNettedCore`:
    tracks `TradeCoreFootprint`, `StackStep`, 5-bucket conservation (`C + I + R + F + B`),
    insurance NAV + `SvmMktMaxFrontValid` + `SvmMktPotMutex` + `SvmMktFrontCounterInv` +
    origination-cap disjunction, monotone rewards, unchanged bad-debt buffer & `status`
    (`allowBankrupt = false`), `marketId` preservation, 1-ULP `SvmMktAdlProRataInv` (with
    flat-side `ADL_ONE` reset) + `SvmAdlScaleBound` + monotone ADL, unconditional P4 value
    conservation, and byte-for-byte `OtherMktLegsPres` on both portfolios. -/
structure TradeCoreCorePost (dData mData fLData fSData : Ptr) (nStack : Nat) (s s' : SvmState) : Prop where
  memOut           : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData))
  st               : StackStep s s' nStack
  cons5            : (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
                       (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat +
                       (s'.readU64 (dData + DexOff.totalBuffer)).toNat =
                     (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
                       (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
                       (s.readU64 (dData + DexOff.totalBuffer)).toNat
  navEq            : (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
                     (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat
  dNavEq           : (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
                     (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat
  maxFrEq          : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps)
  maxFrValid       : SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s'
  potMutexPres     : SvmMktPotMutex mData s → SvmMktPotMutex mData s'
  frontCounterPres : SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s'
  insCap           : (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat ∨
                     (s'.readU64 (mData + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
                       ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat) *
                         (s.readU16 (mData + MktOff.maxFrontBps)).toNat
  rewMono          : (s.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (s'.readU64 (mData + MktOff.rewardAccrued)).toNat
  dRewMono         : (s.readU64 (dData + DexOff.totalRewards)).toNat ≤ (s'.readU64 (dData + DexOff.totalRewards)).toNat
  bufUnchanged     : s'.readU64 (mData + MktOff.buffer) = s.readU64 (mData + MktOff.buffer) ∧
                     s'.readU64 (dData + DexOff.totalBuffer) = s.readU64 (dData + DexOff.totalBuffer)
  statusEq         : s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status)
  midEq            : s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId)
  adlProRataPres   : SvmMktAdlProRataInv mData s → SvmMktAdlProRataInv mData s'
  adlScalePres     : SvmAdlScaleBound mData s → SvmAdlScaleBound mData s'
  adlMono          : SvmAdlScaleBound mData s →
                     (s.readU64 (mData + MktOff.adlLong)).toNat ≤ (s'.readU64 (mData + MktOff.adlLong)).toNat ∧
                     (s.readU64 (mData + MktOff.adlShort)).toNat ≤ (s'.readU64 (mData + MktOff.adlShort)).toNat
  p4               : ∃ gain loss haircut : Nat,
                     haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat +
                       (s'.readU64 (mData + MktOff.insFronted)).toNat + loss =
                     (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s'.readU64 (mData + MktOff.realizedPool)).toNat +
                       (s.readU64 (mData + MktOff.insFronted)).toNat + gain
  otherL           : OtherMktLegsPres fLData (s.readU64 (mData + MktOff.marketId)) s s'
  otherS           : OtherMktLegsPres fSData (s.readU64 (mData + MktOff.marketId)) s s'

theorem TradeCoreCorePost.mono {dData mData fLData fSData : Ptr} {n1 n2 : Nat} {s s' : SvmState}
    (h : TradeCoreCorePost dData mData fLData fSData n1 s s') (hle : n1 ≤ n2) :
    TradeCoreCorePost dData mData fLData fSData n2 s s' :=
  { h with st := stackStep_mono h.st hle }

theorem TradeCoreCorePost.symm_pfl {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (h : TradeCoreCorePost dData mData fSData fLData n s s') :
    TradeCoreCorePost dData mData fLData fSData n s s' :=
  { memOut := memEqOutside_weaken h.memOut (fun _ hx => hx.elim Or.inl (fun hf => Or.inr hf.symm_pfl)),
    st := h.st, cons5 := h.cons5, navEq := h.navEq, dNavEq := h.dNavEq, maxFrEq := h.maxFrEq,
    maxFrValid := h.maxFrValid, potMutexPres := h.potMutexPres, frontCounterPres := h.frontCounterPres,
    insCap := h.insCap, rewMono := h.rewMono, dRewMono := h.dRewMono,
    bufUnchanged := h.bufUnchanged, statusEq := h.statusEq, midEq := h.midEq,
    adlProRataPres := h.adlProRataPres, adlScalePres := h.adlScalePres,
    adlMono := h.adlMono, p4 := h.p4,
    otherL := h.otherS, otherS := h.otherL }

theorem TradeCoreCorePost.trans {dData mData fLData fSData : Ptr} {n1 n2 : Nat} {s s1 s2 : SvmState}
    (h1 : TradeCoreCorePost dData mData fLData fSData n1 s s1)
    (h2 : TradeCoreCorePost dData mData fLData fSData n2 s1 s2) :
    TradeCoreCorePost dData mData fLData fSData (n1 + n2) s s2 := by
  have ⟨hNav, hInsCap⟩ := mktInsStepLaw_settle_trans h1.navEq h2.navEq h1.insCap
    (by rw [← h1.maxFrEq]; exact h2.insCap)
  rcases h1.p4 with ⟨g1, l1, hc1, hp1⟩
  rcases h2.p4 with ⟨g2, l2, hc2, hp2⟩
  exact ⟨fun x hx => (h2.memOut x hx).trans (h1.memOut x hx), h1.st.trans h2.st,
    h2.cons5.trans h1.cons5, hNav, h2.dNavEq.trans h1.dNavEq, h2.maxFrEq.trans h1.maxFrEq,
    fun h => h2.maxFrValid (h1.maxFrValid h), fun h => h2.potMutexPres (h1.potMutexPres h),
    fun h => h2.frontCounterPres (h1.frontCounterPres h), hInsCap,
    Nat.le_trans h1.rewMono h2.rewMono, Nat.le_trans h1.dRewMono h2.dRewMono,
    ⟨h2.bufUnchanged.1.trans h1.bufUnchanged.1, h2.bufUnchanged.2.trans h1.bufUnchanged.2⟩,
    h2.statusEq.trans h1.statusEq, h2.midEq.trans h1.midEq,
    fun hAdl => h2.adlProRataPres (h1.adlProRataPres hAdl),
    fun hB => h2.adlScalePres (h1.adlScalePres hB),
    fun hB => let ⟨hL1, hS1⟩ := h1.adlMono hB; let ⟨hL2, hS2⟩ := h2.adlMono (h1.adlScalePres hB);
      ⟨Nat.le_trans hL1 hL2, Nat.le_trans hS1 hS2⟩,
    ⟨g1 + g2, l1 + l2, hc1 + hc2, by omega⟩,
    h1.otherL.trans (by rw [← h1.midEq]; exact h2.otherL),
    h1.otherS.trans (by rw [← h1.midEq]; exact h2.otherS)⟩

theorem TradeCoreCorePost.refl {dData mData fLData fSData : Ptr} (n : Nat) (s : SvmState) :
    TradeCoreCorePost dData mData fLData fSData n s s :=
  ⟨memEqOutside_refl _ _, StackStep.refl s n, rfl, rfl, rfl, rfl, id, id, id, Or.inl (Nat.le_refl _),
    Nat.le_refl _, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, rfl, id, id,
    fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩, ⟨0, 0, 0, by omega⟩,
    OtherMktLegsPres.refl _ _ _, OtherMktLegsPres.refl _ _ _⟩

theorem TradeCoreCorePost.of_pflOnly {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr (fun x => PflMutableFootprint fLData x ∨ PflMutableFootprint fSData x)))
    (hSt : StackStep s s' n)
    (hOL : OtherMktLegsPres fLData (s.readU64 (mData + MktOff.marketId)) s s')
    (hOS : OtherMktLegsPres fSData (s.readU64 (mData + MktOff.marketId)) s s') :
    TradeCoreCorePost dData mData fLData fSData n s s' := by
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s'.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' =>
    hd.memEqOutside_readU64 (off := o) hf' hMem fun x hx hr => by
      rcases hr with h | h
      · exact not_inSpan_of_spansDisjoint hDFL (h.subset_pfl hfL) (hd.inSpan_sub hf' hx)
      · exact not_inSpan_of_spansDisjoint hDFS (h.subset_pfl hfS) (hd.inSpan_sub hf' hx)
  have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 (off := o) hf' hMem fun x hx hr => by
      rcases hr with h | h
      · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub hf' hx)
      · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub hf' hx)
  have hEqMax : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
    hm.memEqOutside_readU16 (by decide) hMem fun x hx hr => by
      rcases hr with h | h
      · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub (by decide) hx)
      · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub (by decide) hx)
  have hEqSt : s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
    have hInM : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hm.memEqOutside_readU8 (by decide) hMem fun hr => by
      rcases hr with h | h
      · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub (by decide) hInM)
      · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub (by decide) hInM)
  have hMI := hEqM MktOff.insurance (by decide)
  have hMF := hEqM MktOff.insFronted (by decide)
  have hDI := hEqD DexOff.totalInsurance (by decide)
  refine ⟨memEqOutside_weaken hMem (fun _ h => h.elim Or.inl fun h => Or.inr (Or.inr (Or.inr (Or.inr (h.elim
      (fun hl => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))))))))))))))
      (fun hs => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs))))))))))))))))))))),
    hSt,
    by rw [hEqD DexOff.totalCapital (by decide), hDI, hEqD DexOff.totalResidual (by decide),
           hEqD DexOff.totalRewards (by decide), hEqD DexOff.totalBuffer (by decide)],
    by rw [hMI, hMF], by rw [hDI, hMF], hEqMax, svmMktMaxFrontValid_of_fields_eq hEqMax hMF,
    svmMktPotMutex_of_fields_eq (hEqM MktOff.realizedPool (by decide)) hMF,
    svmMktFrontCounterInv_of_fields_eq hEqSt hMF (hEqM MktOff.cumRepaid (by decide)) (hEqM MktOff.cumFronted (by decide)),
    Or.inl (by rw [hMI]; exact Nat.le_refl _),
    by rw [hEqM MktOff.rewardAccrued (by decide)]; exact Nat.le_refl _,
    by rw [hEqD DexOff.totalRewards (by decide)]; exact Nat.le_refl _,
    ⟨hEqM MktOff.buffer (by decide), hEqD DexOff.totalBuffer (by decide)⟩,
    hEqSt, hEqM MktOff.marketId (by decide),
    fun hAdl => by
      unfold SvmMktAdlProRataInv at hAdl ⊢
      rw [hEqM MktOff.oiLong (by decide), hEqM MktOff.oiShort (by decide),
          hEqM MktOff.rawBasisLong (by decide), hEqM MktOff.rawBasisShort (by decide),
          hEqM MktOff.adlLong (by decide), hEqM MktOff.adlShort (by decide)]
      exact hAdl,
    fun hB => by
      unfold SvmAdlScaleBound at hB ⊢
      rw [hEqM MktOff.oiLong (by decide), hEqM MktOff.oiShort (by decide),
          hEqM MktOff.rawBasisLong (by decide), hEqM MktOff.rawBasisShort (by decide),
          hEqM MktOff.adlLong (by decide), hEqM MktOff.adlShort (by decide)]; exact hB,
    fun _ => by
      rw [hEqM MktOff.adlLong (by decide), hEqM MktOff.adlShort (by decide)]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
    ⟨0, 0, 0, by rw [hEqM MktOff.totalPosPnl (by decide), hEqM MktOff.realizedPool (by decide), hMF]; omega⟩,
    hOL, hOS⟩

theorem TradeCoreCorePost.of_accMem {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hAcc : AccMemUnchanged s s') (hSt : StackStep s s' n) :
    TradeCoreCorePost dData mData fLData fSData n s s' :=
  TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS
    (DoStep.memEqOutside_union_left hAcc) hSt
    (OtherMktLegsPres.of_allLegsUnchanged (R := fun _ => False) hfL (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ _ _ h => h))
    (OtherMktLegsPres.of_allLegsUnchanged (R := fun _ => False) hfS (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ _ _ h => h))

theorem TradeCoreFootprint.preserves_mkt_readU64 {dData mData fLData fSData o : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hFit : o.toNat + 8 ≤ MktOff.size.toNat)
    (hDisj :
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumFronted, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumRepaid, size := 8 } = true)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData))) :
    s'.readU64 (mData + o) = s.readU64 (mData + o) := by
  rcases hDisj with ⟨di, df, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩
  exact hm.memEqOutside_readU64 (off := o) hFit hMem fun x hx hr => by
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact spanValid_disj_other_acct hm hd hFit (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hm hFit (by decide) di hx h
    · exact spanValid_field_disj hm hFit (by decide) df hx h
    · exact spanValid_disj_other_acct hm hd hFit (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_disj_other_acct hm hd hFit (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_disj_other_acct hm hd hFit (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hm hFit (by decide) d1 hx h
    · exact spanValid_field_disj hm hFit (by decide) d2 hx h
    · exact spanValid_field_disj hm hFit (by decide) d3 hx h
    · exact spanValid_field_disj hm hFit (by decide) d4 hx h
    · exact spanValid_field_disj hm hFit (by decide) d5 hx h
    · exact spanValid_field_disj hm hFit (by decide) d6 hx h
    · exact spanValid_field_disj hm hFit (by decide) d7 hx h
    · exact spanValid_field_disj hm hFit (by decide) d8 hx h
    · exact spanValid_field_disj hm hFit (by decide) d9 hx h
    · exact spanValid_field_disj hm hFit (by decide) d10 hx h
    · exact spanValid_field_disj hm hFit (by decide) d11 hx h
    · exact spanValid_field_disj hm hFit (by decide) d12 hx h
    · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub hFit hx)
    · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub hFit hx)

/-- Lift `settleAndRefreshLeg` (with `allowBankrupt = false`) on `fLData` directly into `TradeCoreCorePost`! -/
private theorem tradeCorePost_of_settleL (dData mData fLData fSData slotIdx curSlot sf : UInt64)
    (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 56)
    (hSlot : s.readU8 (Program.legPtrAt fLData slotIdx + LegOff.active) = 0 ∨
             s.readU64 (Program.legPtrAt fLData slotIdx + LegOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hok : Program.settleAndRefreshLeg dData mData fLData slotIdx curSlot false s = .ok sf s') :
    TradeCoreCorePost dData mData fLData fSData 56 s s' := by
  have hS := kernel_settleAndRefreshLeg_spec dData mData fLData slotIdx curSlot sf false s s'
    hd hm hfL hIdx hDM hDFL hMFL hSp hok
  have hId := kernel_settleAndRefreshLeg_cap_and_entryK dData mData fLData slotIdx curSlot sf false s s'
    hd hm hfL hIdx hDM hDFL hMFL hSp hok
  rcases hS with ⟨hM, hSt, h5b, ⟨hNav, hDNav, hFr, hInsCap, hPm, hFC⟩, _, _, hMBuf, hDBuf, _, hAb, hStDisj, _, gain, hc, _, hP4⟩
  have hSf0 : sf = 0 := hAb rfl
  have hBufChg0 : min sf.toNat (s.readU64 (mData + MktOff.buffer)).toNat = 0 := by
    rw [hSf0]; simp
  have hMBufEq : s'.readU64 (mData + MktOff.buffer) = s.readU64 (mData + MktOff.buffer) :=
    UInt64.toNat_inj.mp (by rw [hBufChg0] at hMBuf; omega)
  have hDBufEq : s'.readU64 (dData + DexOff.totalBuffer) = s.readU64 (dData + DexOff.totalBuffer) :=
    UInt64.toNat_inj.mp (by rw [hBufChg0] at hDBuf; omega)
  have hStEq : s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) :=
    hStDisj.elim id (fun h => absurd hSf0 h.1)
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalInsurance, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalResidual, size := 8 } = true →
      s'.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' di d1 d2 =>
    hd.memEqOutside_readU64 (off := o) hf' hM fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h | ⟨hcF, _⟩ | h
      · exact spanValid_field_disj hd hf' (by decide) di hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_field_disj hd hf' (by decide) d1 hx h
      · exact spanValid_field_disj hd hf' (by decide) d2 hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact Bool.noConfusion hcF
      · exact not_inSpan_of_spansDisjoint hDFL ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL) (hd.inSpan_sub hf' hx)
  have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumFronted, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumRepaid, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' di df dcf dcr d1 d2 =>
    hm.memEqOutside_readU64 (off := o) hf' hM fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h | ⟨hcF, _⟩ | h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) di hx h
      · exact spanValid_field_disj hm hf' (by decide) df hx h
      · exact spanValid_field_disj hm hf' (by decide) dcf hx h
      · exact spanValid_field_disj hm hf' (by decide) dcr hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact Bool.noConfusion hcF
      · exact not_inSpan_of_spansDisjoint hMFL ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL) (hm.inSpan_sub hf' hx)
  have hEqMax : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
    hm.memEqOutside_readU16 (by decide) hM fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h | ⟨hcF, _⟩ | h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact Bool.noConfusion hcF
      · exact not_inSpan_of_spansDisjoint hMFL ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL) (hm.inSpan_sub (by decide) hx)
  have hOiL := hEqM MktOff.oiLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hOiS := hEqM MktOff.oiShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRawL := hEqM MktOff.rawBasisLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRawS := hEqM MktOff.rawBasisShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAdlL := hEqM MktOff.adlLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAdlS := hEqM MktOff.adlShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRew := hEqM MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMidEq := hEqM MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hDF := hEqD DexOff.totalRewards (by decide) (by decide) (by decide) (by decide)
  have hMemTC : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) :=
    memEqOutside_weaken hM fun _ hx => hx.elim Or.inl fun hr => Or.inr (by
      rcases hr with h | h | h | h | h | h | h | h | h | ⟨hcF, _⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Bool.noConfusion hcF
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (syncLegFootprint_sub_pflMut hfL hIdx h))))))))))))))))))))
  have hHdrVL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hOL : OtherMktLegsPres fLData (s.readU64 (mData + MktOff.marketId)) s s' :=
    OtherMktLegsPres.of_singleSlot hfL hIdx hM (fun j hj hne x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h | ⟨hcF, _⟩ | h
      · exact not_inSpan_of_spansDisjoint hDFL (legPtrAt_inSpan_pfl hfL hj hx) (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDFL (legPtrAt_inSpan_pfl hfL hj hx) (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDFL (legPtrAt_inSpan_pfl hfL hj hx) (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
      · exact Bool.noConfusion hcF
      · rcases h with h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_other hfL hj hIdx hne) h hx)
      hSlot (by rw [hId.2.2.1, hId.2.2.2.2.1]; exact hSlot)
  have hOS : OtherMktLegsPres fSData (s.readU64 (mData + MktOff.marketId)) s s' :=
    OtherMktLegsPres.of_allLegsUnchanged hfS hM fun j hj x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h | ⟨hcF, _⟩ | h
      · exact not_inSpan_of_spansDisjoint hDFS (legPtrAt_inSpan_pfl hfS hj hx) (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDFS (legPtrAt_inSpan_pfl hfS hj hx) (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDFS (legPtrAt_inSpan_pfl hfS hj hx) (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
      · exact Bool.noConfusion hcF
      · exact not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hj hx) ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL)
  refine ⟨hMemTC, hSt, by rw [hDF]; omega, hNav, hDNav, hEqMax, hFr, hPm, hFC, hInsCap,
    by rw [hRew]; exact Nat.le_refl _, by rw [hDF]; exact Nat.le_refl _,
    ⟨hMBufEq, hDBufEq⟩, hStEq, hMidEq,
    fun hAdl => by unfold SvmMktAdlProRataInv at hAdl ⊢; rw [hOiL, hOiS, hRawL, hRawS, hAdlL, hAdlS]; exact hAdl,
    fun hB => by unfold SvmAdlScaleBound at hB ⊢; rw [hOiL, hOiS, hRawL, hRawS, hAdlL, hAdlS]; exact hB,
    fun _ => by rw [hAdlL, hAdlS]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
    ⟨gain, _, hc, by rw [hBufChg0, hSf0] at hP4; rw [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero, Nat.add_zero] at hP4; exact hP4⟩,
    hOL, hOS⟩

/-- Helper: fee debit (`cL/cS` optional) + `creditTradeFee` (100% to rewards)
    preserves `TradeCoreCorePost` (untouched `insurance`/`totalInsurance`, monotone rewards)! -/
private theorem tradeCorePost_of_feeBlock (dData mData fLData fSData fee : UInt64)
    (debitBoth : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hok : (if debitBoth then do
        let cL ← loadU64 fLData PflOff.capital
        let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (cL ≥ fee && cS ≥ fee) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee)
        storeU64 fSData PflOff.capital (cS - fee)
        Program.creditTradeFee dData mData (← checkedAdd64 fee fee)
      else do
        let cBuy ← loadU64 fSData PflOff.capital
        SolanaM.require (cBuy ≥ fee) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee)
        Program.creditTradeFee dData mData fee) s = .ok () s') :
    TradeCoreCorePost dData mData fLData fSData 8 s s' ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o)) := by
  have hHdrVL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hHdrVS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hSplit : ∃ s1 totalFee,
      memEqOutside s1.mem s.mem (MemStackOr (fun x => inSpan (fLData + PflOff.capital) 8 x ∨ inSpan (fSData + PflOff.capital) 8 x)) ∧
      s1.stackSp = s.stackSp ∧
      Program.creditTradeFee dData mData totalFee s1 = .ok () s' := by
    have hNWL := (hfL.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
    have hNWS := (hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
    cases debitBoth
    · simp only [Bool.false_eq_true, ↓reduceIte] at hok
      have hok := bind_loadU64_ok hok; have ⟨_, hok⟩ := bind_require_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hSt, hTail⟩; rw [storeU64_ok_iff] at hSt; subst s1
      exact ⟨_, fee, fun x hx => mem_writeU64_outside_span s _ x _ hNWS (fun h => hx (Or.inr (Or.inr h))), rfl, hTail⟩
    · simp only [↓reduceIte] at hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have ⟨_, hok⟩ := bind_require_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hSt1, hok⟩; rw [storeU64_ok_iff] at hSt1; subst sa
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hSt2, hok⟩; rw [storeU64_ok_iff] at hSt2; subst s1
      rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨totF, _, hTail⟩
      refine ⟨(s.writeU64 (fLData + PflOff.capital) (s.readU64 (fLData + PflOff.capital) - fee)).writeU64
          (fSData + PflOff.capital) (s.readU64 (fSData + PflOff.capital) - fee), totF, fun x hx => ?_, rfl, hTail⟩
      rw [mem_writeU64_outside_span _ _ x _ hNWS (fun h => hx (Or.inr (Or.inr h))),
          mem_writeU64_outside_span s _ x _ hNWL (fun h => hx (Or.inr (Or.inl h)))]
  rcases hSplit with ⟨s1, totalFee, hM01, hSp01, hCred⟩
  have hP01 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS
    (memEqOutside_weaken hM01 fun _ h => h.elim Or.inl fun h => Or.inr (h.elim
      (fun hl => Or.inl (Or.inr (Or.inl hl))) (fun hs => Or.inr (Or.inr (Or.inl hs)))))
    (by unfold StackStep; rw [hSp01]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep s s1 0)
    (OtherMktLegsPres.of_allLegsUnchanged hfL hM01 fun j hj x hx hr =>
      hr.elim (fun hl => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) hl))
              (fun hs => not_inSpan_of_spansDisjoint hLS (hfS.inSpan_sub (by decide) hs) (legPtrAt_inSpan_pfl hfL hj hx)))
    (OtherMktLegsPres.of_allLegsUnchanged hfS hM01 fun j hj x hx hr =>
      hr.elim (fun hl => not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hj hx) (hfL.inSpan_sub (by decide) hl))
              (fun hs => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrVS.inSpan_sub (by decide) hs)))
  have ⟨hM12, hSp12, _, hDI12, hDF12, hMI12, hMF12, h3b⟩ :=
    kernel_creditTradeFee_spec dData mData totalFee s1 s' hd hm hDM hCred
  have hSt12 : StackStep s1 s' 8 := by unfold StackStep; rw [hSp12]; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
  have hEqR12 : s'.readU64 (dData + DexOff.totalResidual) = s1.readU64 (dData + DexOff.totalResidual) :=
    DoStep.readU64_eq_of_mem_eq_outside (hd.off_noWrap (off := DexOff.totalResidual) (w := 8) (by decide) (by decide)).2.1 hM12 fun x hx hr => by
      rcases hr with h | h | h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
  have hEqB12 : s'.readU64 (dData + DexOff.totalBuffer) = s1.readU64 (dData + DexOff.totalBuffer) :=
    DoStep.readU64_eq_of_mem_eq_outside (hd.off_noWrap (off := DexOff.totalBuffer) (w := 8) (by decide) (by decide)).2.1 hM12 fun x hx hr => by
      rcases hr with h | h | h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
  have hEqM12 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
      s'.readU64 (mData + o) = s1.readU64 (mData + o) := fun o hf' d1 =>
    DoStep.readU64_eq_of_mem_eq_outside (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1 hM12 fun x hx hr => by
      rcases hr with h | h | h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
  have hEqSt12 : s'.readU8 (mData + MktOff.status) = s1.readU8 (mData + MktOff.status) := by
    have hInM : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact DoStep.readU8_eq_of_mem_eq_outside hM12 fun hr => by
      rcases hr with h | h | h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInM h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInM h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
  have hM12_tc : memEqOutside s'.mem s1.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) :=
    memEqOutside_weaken hM12 fun _ hr => Or.inr (by
      rcases hr with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
  have hEqMax12 : s'.readU16 (mData + MktOff.maxFrontBps) = s1.readU16 (mData + MktOff.maxFrontBps) :=
    DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hM12 fun x hx hr => by
      rcases hr with h | h | h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
  have hP12 : TradeCoreCorePost dData mData fLData fSData 8 s1 s' := by
    have hMF12' := hEqM12 MktOff.insFronted (by decide) (by decide)
    have hOL12 : OtherMktLegsPres fLData (s1.readU64 (mData + MktOff.marketId)) s1 s' :=
      OtherMktLegsPres.of_allLegsUnchanged hfL (memEqOutside_weaken hM12 (fun _ h => Or.inr h)) fun j hj x hx hr => by
        rcases hr with h | h | h
        · exact not_inSpan_of_spansDisjoint hDFL (legPtrAt_inSpan_pfl hfL hj hx) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDFL (legPtrAt_inSpan_pfl hfL hj hx) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
    have hOS12 : OtherMktLegsPres fSData (s1.readU64 (mData + MktOff.marketId)) s1 s' :=
      OtherMktLegsPres.of_allLegsUnchanged hfS (memEqOutside_weaken hM12 (fun _ h => Or.inr h)) fun j hj x hx hr => by
        rcases hr with h | h | h
        · exact not_inSpan_of_spansDisjoint hDFS (legPtrAt_inSpan_pfl hfS hj hx) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDFS (legPtrAt_inSpan_pfl hfS hj hx) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
    refine ⟨hM12_tc, hSt12,
      by rw [hEqR12, hEqB12]; omega,
      by rw [hMI12, hMF12'], by rw [hDI12, hMF12'], hEqMax12,
      svmMktMaxFrontValid_of_fields_eq hEqMax12 hMF12',
      svmMktPotMutex_of_fields_eq (hEqM12 MktOff.realizedPool (by decide) (by decide)) hMF12',
      svmMktFrontCounterInv_of_fields_eq hEqSt12 hMF12'
        (hEqM12 MktOff.cumRepaid (by decide) (by decide))
        (hEqM12 MktOff.cumFronted (by decide) (by decide)),
      Or.inl (by rw [hMI12]; exact Nat.le_refl _),
      by omega, by omega,
      ⟨hEqM12 MktOff.buffer (by decide) (by decide), hEqB12⟩,
      hEqSt12,
      hEqM12 MktOff.marketId (by decide) (by decide),
      fun hAdl1 => by
        unfold SvmMktAdlProRataInv at hAdl1 ⊢
        rw [hEqM12 MktOff.oiLong (by decide) (by decide), hEqM12 MktOff.oiShort (by decide) (by decide),
            hEqM12 MktOff.rawBasisLong (by decide) (by decide), hEqM12 MktOff.rawBasisShort (by decide) (by decide),
            hEqM12 MktOff.adlLong (by decide) (by decide), hEqM12 MktOff.adlShort (by decide) (by decide)]
        exact hAdl1,
      fun hB1 => by
        unfold SvmAdlScaleBound at hB1 ⊢
        rw [hEqM12 MktOff.oiLong (by decide) (by decide), hEqM12 MktOff.oiShort (by decide) (by decide),
            hEqM12 MktOff.rawBasisLong (by decide) (by decide), hEqM12 MktOff.rawBasisShort (by decide) (by decide),
            hEqM12 MktOff.adlLong (by decide) (by decide), hEqM12 MktOff.adlShort (by decide) (by decide)]
        exact hB1,
      fun _ => by
        rw [hEqM12 MktOff.adlLong (by decide) (by decide), hEqM12 MktOff.adlShort (by decide) (by decide)]
        exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
      ⟨0, 0, 0, by
        rw [hEqM12 MktOff.totalPosPnl (by decide) (by decide),
            hEqM12 MktOff.realizedPool (by decide) (by decide), hMF12']; omega⟩,
      hOL12, hOS12⟩
  refine ⟨(hP01.trans hP12).mono (by omega), fun o hf' d1 => ?_⟩
  rw [hEqM12 o hf' d1]
  exact hm.memEqOutside_readU64 hf' hM01 fun x hx hr => hr.elim
    (fun hl => not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) hl) (hm.inSpan_sub hf' hx))
    (fun hs => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) hs) (hm.inSpan_sub hf' hx))


private theorem tradeCorePost_of_findOrAllocL (dData mData fLData fSData mktKeyPtr slot : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hok : Program.findOrAllocLegSlot fLData mktKeyPtr (s.readU64 (mData + MktOff.marketId)) s = .ok slot s') :
    slot.toNat < 8 ∧
    TradeCoreCorePost dData mData fLData fSData 0 s s' ∧
    s'.readU64 (Program.legPtrAt fLData slot + LegOff.marketId) = s.readU64 (mData + MktOff.marketId) := by
  have ⟨hIdx, hSp, hM⟩ := findOrAllocLegSlot_spec fLData mktKeyPtr _ slot s s' hfL hok
  have ⟨_, _, hMid', hOr⟩ := findOrAllocLegSlot_leg_props fLData mktKeyPtr _ slot s s' hfL hok
  have hPre : s.readU8 (Program.legPtrAt fLData slot + LegOff.active) = 0 ∨
      s.readU64 (Program.legPtrAt fLData slot + LegOff.marketId) = s.readU64 (mData + MktOff.marketId) :=
    hOr.elim (fun hs => Or.inr (by rw [hs] at hMid'; exact hMid')) (fun h => Or.inl h.1)
  have hOL : OtherMktLegsPres fLData (s.readU64 (mData + MktOff.marketId)) s s' :=
    OtherMktLegsPres.of_singleSlot hfL hIdx (memEqOutside_weaken hM fun _ h => Or.inr h)
      (fun j hj hne x hx h => not_inSpan_of_spansDisjoint (legPtrAt_disj_other hfL hj hIdx hne) h hx)
      hPre (Or.inr hMid')
  have hOS : OtherMktLegsPres fSData (s.readU64 (mData + MktOff.marketId)) s s' :=
    OtherMktLegsPres.of_allLegsUnchanged hfS (memEqOutside_weaken hM fun _ h => Or.inr h)
      (fun j hj x hx h => not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hj hx) (legPtrAt_inSpan_pfl hfL hIdx h))
  exact ⟨hIdx, TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS
    (memEqOutside_weaken hM fun _ h => Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdx h)))))))
    (by unfold StackStep; rw [hSp]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩) hOL hOS, hMid'⟩

private theorem tradeCorePost_of_freeL (dData mData fLData fSData slot : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdx : slot.toNat < 8)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSlot : s.readU8 (Program.legPtrAt fLData slot + LegOff.active) = 0 ∨
             s.readU64 (Program.legPtrAt fLData slot + LegOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hok : Program.freeLegIfEmpty fLData slot s = .ok () s') :
    TradeCoreCorePost dData mData fLData fSData 0 s s' := by
  have ⟨hM, hSp, _, _⟩ := kernel_freeLegIfEmpty_spec fLData slot s s' hfL hIdx hok
  have hSt := kernel_freeLegIfEmpty_state fLData slot s s' hfL hIdx hok
  have hPost : s'.readU8 (Program.legPtrAt fLData slot + LegOff.active) = 0 ∨
      s'.readU64 (Program.legPtrAt fLData slot + LegOff.marketId) = s.readU64 (mData + MktOff.marketId) :=
    hSt.elim (fun hs => by rw [hs]; exact hSlot) (fun h => Or.inl h.2.2)
  have hOL : OtherMktLegsPres fLData (s.readU64 (mData + MktOff.marketId)) s s' :=
    OtherMktLegsPres.of_singleSlot hfL hIdx (memEqOutside_weaken hM fun _ h => Or.inr h)
      (fun j hj hne x hx h => not_inSpan_of_spansDisjoint (legPtrAt_disj_other hfL hj hIdx hne) h hx)
      hSlot hPost
  have hOS : OtherMktLegsPres fSData (s.readU64 (mData + MktOff.marketId)) s s' :=
    OtherMktLegsPres.of_allLegsUnchanged hfS (memEqOutside_weaken hM fun _ h => Or.inr h)
      (fun j hj x hx h => not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hj hx) (legPtrAt_inSpan_pfl hfL hIdx h))
  exact TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS
    (memEqOutside_weaken hM fun _ h => Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdx h)))))))
    (by unfold StackStep; rw [hSp]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩) hOL hOS

private theorem tradeCorePost_of_spread (dData mData fLData fSData qty execPrice : UInt64)
    (clampSpread : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 16)
    (hok : Program.applyExecSpread mData fLData fSData qty execPrice clampSpread s = .ok () s') :
    TradeCoreCorePost dData mData fLData fSData 16 s s' := by
  have ⟨hM, hSt, _, _⟩ := kernel_applyExecSpread_spec mData fLData fSData qty execPrice clampSpread s s' hfL hfS hLS hSp hok
  have hHdrVL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hHdrVS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hOL : OtherMktLegsPres fLData (s.readU64 (mData + MktOff.marketId)) s s' :=
    OtherMktLegsPres.of_allLegsUnchanged hfL hM fun j hj x hx hr =>
      hr.elim (fun hl => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) hl))
              (fun hs => not_inSpan_of_spansDisjoint hLS (hfS.inSpan_sub (by decide) hs) (legPtrAt_inSpan_pfl hfL hj hx))
  have hOS : OtherMktLegsPres fSData (s.readU64 (mData + MktOff.marketId)) s s' :=
    OtherMktLegsPres.of_allLegsUnchanged hfS hM fun j hj x hx hr =>
      hr.elim (fun hl => not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hj hx) (hfL.inSpan_sub (by decide) hl))
              (fun hs => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrVS.inSpan_sub (by decide) hs))
  exact TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS
    (memEqOutside_weaken hM fun _ h => h.elim Or.inl (fun hp => Or.inr (hp.elim
      (fun hl => Or.inl (Or.inr (Or.inl hl))) (fun hs => Or.inr (Or.inr (Or.inl hs))))))
    hSt hOL hOS

/-- Helper: 6-store OI/rawBasis/ADL market transition (`TradeCoreCorePost dData mData fLData fSData 0 s6 s7`). -/
private theorem tradeCore_mktOiAdlStores_post {dData mData fLData fSData oiL' oiS' rL' rS' adlL' adlS' : UInt64}
    {s6 s7 : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hM6_7 : memEqOutside s7.mem s6.mem (MemStackOr (fun x =>
        inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
        inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
        inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x)))
    (hSpEq : s7.stackSp = s6.stackSp)
    (hRead : s7.readU64 (mData + MktOff.oiLong) = oiL' ∧
             s7.readU64 (mData + MktOff.oiShort) = oiS' ∧
             s7.readU64 (mData + MktOff.rawBasisLong) = rL' ∧
             s7.readU64 (mData + MktOff.rawBasisShort) = rS' ∧
             s7.readU64 (mData + MktOff.adlLong) = adlL' ∧
             s7.readU64 (mData + MktOff.adlShort) = adlS')
    (hLeL : oiL'.toNat ≤ rL'.toNat) (hLeS : oiS'.toNat ≤ rS'.toNat)
    (hDerL : adlL'.toNat = deriveAdlNat oiL'.toNat rL'.toNat)
    (hDerS : adlS'.toNat = deriveAdlNat oiS'.toNat rS'.toNat)
    (hAdlMono : SvmAdlScaleBound mData s6 →
        (s6.readU64 (mData + MktOff.adlLong)).toNat ≤ adlL'.toNat ∧
        (s6.readU64 (mData + MktOff.adlShort)).toNat ≤ adlS'.toNat) :
    TradeCoreCorePost dData mData fLData fSData 0 s6 s7 := by
  have ⟨hOiL, hOiS, hRL, hRS, hAL, hAS⟩ := hRead
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s7.readU64 (dData + o) = s6.readU64 (dData + o) := fun o hf' =>
    hd.memEqOutside_readU64 (off := o) hf' hM6_7 fun x hx hr => by
      rcases hr with h | h | h | h | h | h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
  have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      s7.readU64 (mData + o) = s6.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 d6 =>
    hm.memEqOutside_readU64 (off := o) hf' hM6_7 fun x hx hr => by
      rcases hr with h | h | h | h | h | h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact spanValid_field_disj hm hf' (by decide) d3 hx h
      · exact spanValid_field_disj hm hf' (by decide) d4 hx h
      · exact spanValid_field_disj hm hf' (by decide) d5 hx h
      · exact spanValid_field_disj hm hf' (by decide) d6 hx h
  have hEqSt : s7.readU8 (mData + MktOff.status) = s6.readU8 (mData + MktOff.status) := by
    have hInM : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hm.memEqOutside_readU8 (by decide) hM6_7 fun hr => by
      rcases hr with h | h | h | h | h | h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
  have hEqMax : s7.readU16 (mData + MktOff.maxFrontBps) = s6.readU16 (mData + MktOff.maxFrontBps) :=
    hm.memEqOutside_readU16 (by decide) hM6_7 fun x hx hr => by
      rcases hr with h | h | h | h | h | h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
  have hMI := hEqM MktOff.insurance (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMF := hEqM MktOff.insFronted (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hDI := hEqD DexOff.totalInsurance (by decide)
  have hAdl7 : SvmMktAdlProRataInv mData s7 := by
    unfold SvmMktAdlProRataInv; rw [hOiL, hOiS, hRL, hRS, hAL, hAS]
    refine ⟨hLeL, hLeS,
      by rw [hDerL]; exact deriveAdlNat_le_adlOne _ _,
      by rw [hDerS]; exact deriveAdlNat_le_adlOne _ _,
      by rw [hDerL]; exact deriveAdlNat_mul_le _ _ hLeL,
      by rw [hDerS]; exact deriveAdlNat_mul_le _ _ hLeS,
      fun hPos => by rw [hDerL]; exact deriveAdlNat_lt_succ hPos hLeL,
      fun hPos => by rw [hDerS]; exact deriveAdlNat_lt_succ hPos hLeS,
      fun h0 => UInt64.toNat_inj.mp (by rw [hDerL, h0]; unfold deriveAdlNat; simp),
      fun h0 => UInt64.toNat_inj.mp (by rw [hDerS, h0]; unfold deriveAdlNat; simp)⟩
  have hAdlScale7 : SvmAdlScaleBound mData s7 := by
    unfold SvmAdlScaleBound; rw [hOiL, hOiS, hRL, hRS, hAL, hAS, hDerL, hDerS]
    exact ⟨fun h0 => ⟨by omega, by rw [h0]; unfold deriveAdlNat; simp⟩,
           fun hPos => ⟨hLeL, deriveAdlNat_mul_le _ _ hLeL, deriveAdlNat_lt_succ hPos hLeL⟩,
           fun h0 => ⟨by omega, by rw [h0]; unfold deriveAdlNat; simp⟩,
           fun hPos => ⟨hLeS, deriveAdlNat_mul_le _ _ hLeS, deriveAdlNat_lt_succ hPos hLeS⟩⟩
  have hOtherL7 : OtherMktLegsPres fLData (s6.readU64 (mData + MktOff.marketId)) s6 s7 :=
    OtherMktLegsPres.of_allLegsUnchanged hfL hM6_7 (fun j hj x hx hr => by
      rcases hr with h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h))
  have hOtherS7 : OtherMktLegsPres fSData (s6.readU64 (mData + MktOff.marketId)) s6 s7 :=
    OtherMktLegsPres.of_allLegsUnchanged hfS hM6_7 (fun j hj x hx hr => by
      rcases hr with h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h))
  exact ⟨memEqOutside_weaken hM6_7 (fun _ hx => hx.elim Or.inl fun hr => Or.inr (Or.inr (Or.inr (Or.inr (by
    rcases hr with h | h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))) ))))),
    (by unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩),
    by rw [hEqD DexOff.totalCapital (by decide), hDI,
           hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide),
           hEqD DexOff.totalBuffer (by decide)],
    by rw [hMI, hMF], by rw [hDI, hMF], hEqMax, svmMktMaxFrontValid_of_fields_eq hEqMax hMF,
    svmMktPotMutex_of_fields_eq (hEqM MktOff.realizedPool (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hMF,
    svmMktFrontCounterInv_of_fields_eq hEqSt hMF
      (hEqM MktOff.cumRepaid (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hEqM MktOff.cumFronted (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    Or.inl (by rw [hMI]; exact Nat.le_refl _),
    by rw [hEqM MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact Nat.le_refl _,
    by rw [hEqD DexOff.totalRewards (by decide)]; exact Nat.le_refl _,
    ⟨hEqM MktOff.buffer (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hEqD DexOff.totalBuffer (by decide)⟩,
    hEqSt,
    hEqM MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    fun _ => hAdl7, fun _ => hAdlScale7, fun hB => by rw [hAL, hAS]; exact hAdlMono hB,
    ⟨0, 0, 0, by
      rw [hEqM MktOff.totalPosPnl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hEqM MktOff.realizedPool (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMF]; omega⟩,
    hOtherL7, hOtherS7⟩

/-- Lift `LegRawFootprint` (`creditLegRaw` OR `debitLegRaw`) on `fLData` directly into `TradeCoreCorePost`! -/
private theorem tradeCorePost_of_legRawL {dData mData fLData fSData slot : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdx : slot.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (_hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hM : memEqOutside s'.mem s.mem (MemStackOr (LegRawFootprint mData fLData slot)))
    (hSt : StackStep s s' 40)
    (hAct : s'.readU8 (Program.legPtrAt fLData slot + LegOff.active) = s.readU8 (Program.legPtrAt fLData slot + LegOff.active))
    (hMidL : s'.readU64 (Program.legPtrAt fLData slot + LegOff.marketId) = s.readU64 (Program.legPtrAt fLData slot + LegOff.marketId))
    (hSlot : s.readU8 (Program.legPtrAt fLData slot + LegOff.active) = 0 ∨
             s.readU64 (Program.legPtrAt fLData slot + LegOff.marketId) = s.readU64 (mData + MktOff.marketId)) :
    TradeCoreCorePost dData mData fLData fSData 40 s s' := by
  have hHdrVL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s'.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' =>
    hd.memEqOutside_readU64 hf' hM fun x hx hr => hr.elim
      (fun h => spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h)
      (fun h => not_inSpan_of_spansDisjoint hDFL ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL) (hd.inSpan_sub hf' hx))
  have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' hdj =>
    hm.memEqOutside_readU64 hf' hM fun x hx hr => hr.elim
      (fun h => spanValid_field_disj hm hf' (by decide) hdj hx h)
      (fun h => not_inSpan_of_spansDisjoint hMFL ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL) (hm.inSpan_sub hf' hx))
  have hEqSt : s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
    have hIn : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hm.memEqOutside_readU8 (by decide) hM fun hr => hr.elim
      (fun h => spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h)
      (fun h => not_inSpan_of_spansDisjoint hMFL ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL) (hm.inSpan_sub (by decide) hIn))
  have hEqMax : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
    hm.memEqOutside_readU16 (by decide) hM fun x hx hr => hr.elim
      (fun h => spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
      (fun h => not_inSpan_of_spansDisjoint hMFL ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL) (hm.inSpan_sub (by decide) hx))
  have hMI := hEqM MktOff.insurance (by decide) (by decide)
  have hMF := hEqM MktOff.insFronted (by decide) (by decide)
  have hDI := hEqD DexOff.totalInsurance (by decide)
  have hOL : OtherMktLegsPres fLData (s.readU64 (mData + MktOff.marketId)) s s' :=
    OtherMktLegsPres.of_singleSlot hfL hIdx hM
      (fun j hj hne x hx hr => hr.elim
        (fun h => not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h))
        (fun h => by
          rcases h with h | h | h | h | h
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_other hfL hj hIdx hne) h hx))
      hSlot (by rw [hAct, hMidL]; exact hSlot)
  have hOS : OtherMktLegsPres fSData (s.readU64 (mData + MktOff.marketId)) s s' :=
    OtherMktLegsPres.of_allLegsUnchanged hfS hM fun j hj x hx hr => hr.elim
      (fun h => not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h))
      (fun h => not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hj hx) ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL))
  refine ⟨memEqOutside_weaken hM (fun _ hx => hx.elim Or.inl fun hr => Or.inr (Or.inr (Or.inr (Or.inr (hr.elim
      (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
      (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (syncLegFootprint_sub_pflMut hfL hIdx h)))))))))))))))))))))),
    hSt,
    by rw [hEqD DexOff.totalCapital (by decide), hDI, hEqD DexOff.totalResidual (by decide),
           hEqD DexOff.totalRewards (by decide), hEqD DexOff.totalBuffer (by decide)],
    by rw [hMI, hMF], by rw [hDI, hMF], hEqMax, svmMktMaxFrontValid_of_fields_eq hEqMax hMF,
    svmMktPotMutex_of_fields_eq (hEqM MktOff.realizedPool (by decide) (by decide)) hMF,
    svmMktFrontCounterInv_of_fields_eq hEqSt hMF
      (hEqM MktOff.cumRepaid (by decide) (by decide)) (hEqM MktOff.cumFronted (by decide) (by decide)),
    Or.inl (by rw [hMI]; exact Nat.le_refl _),
    by rw [hEqM MktOff.rewardAccrued (by decide) (by decide)]; exact Nat.le_refl _,
    by rw [hEqD DexOff.totalRewards (by decide)]; exact Nat.le_refl _,
    ⟨hEqM MktOff.buffer (by decide) (by decide), hEqD DexOff.totalBuffer (by decide)⟩,
    hEqSt, hEqM MktOff.marketId (by decide) (by decide),
    fun hAdl => by
      unfold SvmMktAdlProRataInv at hAdl ⊢
      rw [hEqM MktOff.oiLong (by decide) (by decide), hEqM MktOff.oiShort (by decide) (by decide),
          hEqM MktOff.rawBasisLong (by decide) (by decide), hEqM MktOff.rawBasisShort (by decide) (by decide),
          hEqM MktOff.adlLong (by decide) (by decide), hEqM MktOff.adlShort (by decide) (by decide)]; exact hAdl,
    fun hB => by
      unfold SvmAdlScaleBound at hB ⊢
      rw [hEqM MktOff.oiLong (by decide) (by decide), hEqM MktOff.oiShort (by decide) (by decide),
          hEqM MktOff.rawBasisLong (by decide) (by decide), hEqM MktOff.rawBasisShort (by decide) (by decide),
          hEqM MktOff.adlLong (by decide) (by decide), hEqM MktOff.adlShort (by decide) (by decide)]; exact hB,
    fun _ => by rw [hEqM MktOff.adlLong (by decide) (by decide), hEqM MktOff.adlShort (by decide) (by decide)]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
    ⟨0, 0, 0, by rw [hEqM MktOff.totalPosPnl (by decide) (by decide), hEqM MktOff.realizedPool (by decide) (by decide), hMF]; omega⟩,
    hOL, hOS⟩

/-- Lift `BilateralReducePost` directly into `TradeCoreCorePost`! -/
private theorem tradeCorePost_of_bilateralReduceCore
    {dData mData fLData fSData slotL slotS qty redL redS : Ptr} {reqPos : Bool} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hBR : BilateralReducePost mData fLData fSData slotL slotS qty redL redS reqPos s s')
    (hCrL : qty.toNat * (s.readU64 (mData + MktOff.rawBasisLong)).toNat ≤ redL.toNat * (s.readU64 (mData + MktOff.oiLong)).toNat)
    (hCrS : qty.toNat * (s.readU64 (mData + MktOff.rawBasisShort)).toNat ≤ redS.toNat * (s.readU64 (mData + MktOff.oiShort)).toNat)
    (hSlotL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = 0 ∨
              s.readU64 (Program.legPtrAt fLData slotL + LegOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hSlotS : s.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = 0 ∨
              s.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = s.readU64 (mData + MktOff.marketId)) :
    TradeCoreCorePost dData mData fLData fSData 112 s s' := by
  have hHdrVL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hHdrVS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s'.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' =>
    hd.memEqOutside_readU64 hf' hBR.memOut fun x hx hr => by
      rcases hr with h | h | h | h | h | h | (h | h) | (h | h)
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact not_inSpan_of_spansDisjoint hDFL ((syncLegFootprint_sub_pflMut hfL hIdxL h).subset_pfl hfL) (hd.inSpan_sub hf' hx)
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact not_inSpan_of_spansDisjoint hDFS ((syncLegFootprint_sub_pflMut hfS hIdxS h).subset_pfl hfS) (hd.inSpan_sub hf' hx)
  have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 d6 d7 =>
    hm.memEqOutside_readU64 hf' hBR.memOut fun x hx hr => by
      rcases hr with h | h | h | h | h | h | (h | h) | (h | h)
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact spanValid_field_disj hm hf' (by decide) d3 hx h
      · exact spanValid_field_disj hm hf' (by decide) d4 hx h
      · exact spanValid_field_disj hm hf' (by decide) d5 hx h
      · exact spanValid_field_disj hm hf' (by decide) d6 hx h
      · exact spanValid_field_disj hm hf' (by decide) d7 hx h
      · exact not_inSpan_of_spansDisjoint hMFL ((syncLegFootprint_sub_pflMut hfL hIdxL h).subset_pfl hfL) (hm.inSpan_sub hf' hx)
      · exact spanValid_field_disj hm hf' (by decide) d7 hx h
      · exact not_inSpan_of_spansDisjoint hMFS ((syncLegFootprint_sub_pflMut hfS hIdxS h).subset_pfl hfS) (hm.inSpan_sub hf' hx)
  have hEqMax : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
    hm.memEqOutside_readU16 (by decide) hBR.memOut fun x hx hr => by
      rcases hr with h | h | h | h | h | h | (h | h) | (h | h)
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact not_inSpan_of_spansDisjoint hMFL ((syncLegFootprint_sub_pflMut hfL hIdxL h).subset_pfl hfL) (hm.inSpan_sub (by decide) hx)
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact not_inSpan_of_spansDisjoint hMFS ((syncLegFootprint_sub_pflMut hfS hIdxS h).subset_pfl hfS) (hm.inSpan_sub (by decide) hx)
  have hEqSt : s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
    have hIn : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hm.memEqOutside_readU8 (by decide) hBR.memOut fun hr => by
      rcases hr with h | h | h | h | h | h | (h | h) | (h | h)
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h
      · exact not_inSpan_of_spansDisjoint hMFL ((syncLegFootprint_sub_pflMut hfL hIdxL h).subset_pfl hfL) (hm.inSpan_sub (by decide) hIn)
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h
      · exact not_inSpan_of_spansDisjoint hMFS ((syncLegFootprint_sub_pflMut hfS hIdxS h).subset_pfl hfS) (hm.inSpan_sub (by decide) hIn)
  have hMI := hEqM MktOff.insurance (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMF := hEqM MktOff.insFronted (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hDI := hEqD DexOff.totalInsurance (by decide)
  have hOL : OtherMktLegsPres fLData (s.readU64 (mData + MktOff.marketId)) s s' :=
    OtherMktLegsPres.of_singleSlot hfL hIdxL hBR.memOut
      (fun j hj hne x hx hr => by
        rcases hr with h | h | h | h | h | h | (h | h) | (h | h)
        · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
        · rcases h with h | h | h | h | h
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrVL.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_other hfL hj hIdxL hne) h hx
        · exact not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hLS ((syncLegFootprint_sub_pflMut hfS hIdxS h).subset_pfl hfS) (legPtrAt_inSpan_pfl hfL hj hx))
      hSlotL (by rw [hBR.idL'.1, hBR.idL'.2]; exact hSlotL)
  have hOS : OtherMktLegsPres fSData (s.readU64 (mData + MktOff.marketId)) s s' :=
    OtherMktLegsPres.of_singleSlot hfS hIdxS hBR.memOut
      (fun j hj hne x hx hr => by
        rcases hr with h | h | h | h | h | h | (h | h) | (h | h)
        · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hj hx) ((syncLegFootprint_sub_pflMut hfL hIdxL h).subset_pfl hfL)
        · exact not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj hx) (hm.inSpan_sub (by decide) h)
        · rcases h with h | h | h | h | h
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrVS.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrVS.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrVS.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrVS.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_other hfS hj hIdxS hne) h hx)
      hSlotS (by rw [hBR.idS'.1, hBR.idS'.2]; exact hSlotS)
  have hFoot : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) :=
    memEqOutside_weaken hBR.memOut fun _ hx => by
      rcases hx with hs | hr
      · exact Or.inl hs
      · right; unfold TradeCoreFootprint
        rcases hr with h | h | h | h | h | h | (h | h) | (h | h)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (syncLegFootprint_sub_pflMut hfL hIdxL h)))))))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (syncLegFootprint_sub_pflMut hfS hIdxS h)))))))))))))))))))
  refine ⟨hFoot,
    hBR.st,
    by rw [hEqD DexOff.totalCapital (by decide), hDI, hEqD DexOff.totalResidual (by decide),
           hEqD DexOff.totalRewards (by decide), hEqD DexOff.totalBuffer (by decide)],
    by rw [hMI, hMF], by rw [hDI, hMF], hEqMax, svmMktMaxFrontValid_of_fields_eq hEqMax hMF,
    svmMktPotMutex_of_fields_eq (hEqM MktOff.realizedPool (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hMF,
    svmMktFrontCounterInv_of_fields_eq hEqSt hMF
      (hEqM MktOff.cumRepaid (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hEqM MktOff.cumFronted (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    Or.inl (by rw [hMI]; exact Nat.le_refl _),
    by rw [hEqM MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact Nat.le_refl _,
    by rw [hEqD DexOff.totalRewards (by decide)]; exact Nat.le_refl _,
    ⟨hEqM MktOff.buffer (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hEqD DexOff.totalBuffer (by decide)⟩,
    hEqSt,
    hEqM MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    fun _ => hBR.adlProRata',
    fun _ => hBR.adlScale',
    hBR.adlMono hCrL hCrS,
    ⟨0, 0, 0, by
      rw [hEqM MktOff.totalPosPnl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hEqM MktOff.realizedPool (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMF]; omega⟩,
    hOL, hOS⟩

/-- Helper: Mode 2/3 (`tradeCore` hand-off) core `TradeCoreCorePost` proof using factored helpers
    `sideCapAndRedU64`, `debitLegRaw`, and `creditLegRaw`. -/
private theorem tradeCore_mode23_core_helper
    {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : UInt64} {mode : UInt8} {sClk s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpClk : StackRoom sClk 664)
    (hMode23 : (do
        let oiSide ← loadU64 mData (if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)
        let rMktSide ← loadU64 mData (if (mode == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)
        SolanaM.require (decide (oiSide > 0) && decide (qty ≤ oiSide)) PErr.invalidParams
        let slotSell ← Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0
        SolanaM.require (decide (slotSell < MAX_LEGS)) PErr.legNotFound
        Program.requireKeyEq mktKeyPtr (Program.legPtrAt fLData slotSell + LegOff.market) PErr.marketMismatch
        let __do_lift ← loadU8 (Program.legPtrAt fLData slotSell) LegOff.side
        SolanaM.require (__do_lift == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
        let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr (sClk.readU64 (mData + MktOff.marketId))
        let sBuy ← loadU8 (Program.legPtrAt fSData slotBuy) LegOff.side
        SolanaM.require (sBuy == SIDE_FLAT || sBuy == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
        let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false
        let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false
        let rSell ← loadU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis
        let rawXfer ← Program.sideCapAndRedU64 oiSide rMktSide rSell qty
        let rSell' := rSell - rawXfer
        if rSell' > 0 then do
          let adlSide ← loadU64 mData (if (mode == 2) = true then MktOff.adlLong else MktOff.adlShort)
          let __do_lift ← Math.mulDiv64 rSell' adlSide ADL_ONE
          SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
        else pure ()
        Program.debitLegRaw mData fLData slotSell rawXfer curSlot
        if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice
        else Program.applyExecSpread mData fLData fSData qty execPrice
        let markP ← loadU64 mData MktOff.markPrice
        let __do_lift ← loadU64 mData MktOff.tradeFeeBps
        let fee ← Program.computeMarginReq qty markP __do_lift
        if fee > 0 then do
          let cBuy ← loadU64 fSData PflOff.capital
          SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
          storeU64 fSData PflOff.capital (cBuy - fee)
          Program.creditTradeFee dData mData fee
        else pure ()
        Program.creditLegRaw mData fSData slotBuy (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot
        if (execPrice != 0 && execPrice != markP) = true then
          if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then
            Program.requirePortfolioIm fLData freshCtx curSlot
          else pure ()
        else pure ()
        Program.freeLegIfEmpty fLData slotSell) sClk = .ok () s') :
    TradeCoreCorePost dData mData fLData fSData 664 sClk s' := by
  let mid := sClk.readU64 (mData + MktOff.marketId)
  have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23
  have ⟨_, hMode23⟩ := bind_require_ok hMode23
  rcases bind_pureM_ok (findLegLoop_pure fLData mid 0) hMode23 with ⟨slotSell, hFindSell, hMode23⟩
  have ⟨hSlLt, hMode23⟩ := bind_require_ok hMode23
  have hIdxSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlLt)
  have hSlotSell0 : sClk.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) = 0 ∨
      sClk.readU64 (Program.legPtrAt fLData slotSell + LegOff.marketId) = sClk.readU64 (mData + MktOff.marketId) :=
    Or.inr (findLegLoop_found fLData mid 0 slotSell sClk sClk hFindSell (of_decide_eq_true hSlLt)).2.2
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode23 with ⟨_, _, hMode23⟩
  have hMode23 := bind_loadU8_ok hMode23; have ⟨_, hMode23⟩ := bind_require_ok hMode23
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨slotBuy, s1, hAlloc, hMode23⟩
  have ⟨hIdxBuy, hP01', hMidBuy1⟩ := tradeCorePost_of_findOrAllocL dData mData fSData fLData mktKeyPtr slotBuy sClk s1
    hd hm hfS hfL hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) hAlloc
  have hP01 := hP01'.symm_pfl
  have hSlotSell1 : s1.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) = 0 ∨
      s1.readU64 (Program.legPtrAt fLData slotSell + LegOff.marketId) = s1.readU64 (mData + MktOff.marketId) := by
    rw [hP01.midEq]; exact (hP01.otherL slotSell hIdxSell).2 hSlotSell0
  have hSlotBuy1 : s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) = 0 ∨
      s1.readU64 (Program.legPtrAt fSData slotBuy + LegOff.marketId) = s1.readU64 (mData + MktOff.marketId) := by
    rw [hP01.midEq]; exact Or.inr hMidBuy1
  have hMode23 := bind_loadU8_ok hMode23; have ⟨_, hMode23⟩ := bind_require_ok hMode23
  have hSp1r : StackRoom s1 664 := hP01.st.room_after (need := 664) hSpClk
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨sfSell, s2, hSetL, hMode23⟩
  have hSL := tradeCorePost_of_settleL dData mData fLData fSData slotSell curSlot sfSell s1 s2
    hd hm hfL hfS hIdxSell hDM hDFL hDFS hMFL hMFS hLS (hSp1r.mono (by omega)) hSlotSell1 hSetL
  have hSp2r : StackRoom s2 608 := hSL.st.room_after (need := 608) hSp1r
  have hSlotBuy2 : s2.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) = 0 ∨
      s2.readU64 (Program.legPtrAt fSData slotBuy + LegOff.marketId) = s2.readU64 (mData + MktOff.marketId) := by
    rw [hSL.midEq]; exact (hSL.otherS slotBuy hIdxBuy).2 hSlotBuy1
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨sfBuy, s3, hSetS, hMode23⟩
  have hSS := tradeCorePost_of_settleL dData mData fSData fLData slotBuy curSlot sfBuy s2 s3
    hd hm hfS hfL hIdxBuy hDM hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) (hSp2r.mono (by omega)) hSlotBuy2 hSetS
  have hP03 := (hP01.trans hSL).trans hSS.symm_pfl
  have hSp3r : StackRoom s3 552 := hSS.st.room_after (need := 552) hSp2r
  have hMode23 := bind_loadU64_ok hMode23
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨rawXfer, s4, hSideCap, hMode23⟩
  have ⟨hA34, hSt34, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty rawXfer s3 s4 (hSp3r.mono (by omega)) hSideCap
  have hP34 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hA34 hSt34
  have hSp4r : StackRoom s4 536 := hSt34.room_after (need := 536) hSp3r
  -- Optional seller rem-eff check
  have hOptEff : ∀ (rest : SolanaM Unit),
      (if s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer > 0 then do
        let adlSide ← loadU64 mData (if (mode == 2) = true then MktOff.adlLong else MktOff.adlShort)
        let __do_lift ← Math.mulDiv64 (s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer) adlSide ADL_ONE
        SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
        rest
      else rest) s4 = .ok () s' →
      ∃ s5, TradeCoreCorePost dData mData fLData fSData 8 s4 s5 ∧ rest s5 = .ok () s' := fun rest hE => by
    rcases ite_sol_cases hE with hPos | hZero
    · have hPos := bind_loadU64_ok hPos
      rw [bind_ok_iff] at hPos; rcases hPos with ⟨v, s5, hMd, hPos⟩
      have ⟨_, _, _, _, hStE, hAccE, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE v s4 s5 (hSp4r.mono (by omega)) hMd
      have ⟨_, hRest⟩ := bind_require_ok hPos
      exact ⟨s5, TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hAccE hStE, hRest⟩
    · exact ⟨s4, TradeCoreCorePost.refl 8 s4, hZero⟩
  rcases hOptEff _ hMode23 with ⟨s5, hP45, hMode23⟩
  have hP05 := (hP03.trans hP34).trans hP45
  have hSp5r : StackRoom s5 528 := hP45.st.room_after (need := 528) hSp4r
  have hSlotSell5 : s5.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) = 0 ∨
      s5.readU64 (Program.legPtrAt fLData slotSell + LegOff.marketId) = s5.readU64 (mData + MktOff.marketId) := by
    rw [hP05.midEq]; exact (hP05.otherL slotSell hIdxSell).2 hSlotSell0
  -- Factored `debitLegRaw` on seller (`fLData`)
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s7, hDeb, hMode23⟩
  have ⟨hMDeb, hStDeb, _, _, _, _, hActDeb, hMidDeb, _, _⟩ :=
    kernel_debitLegRaw_spec mData fLData slotSell rawXfer curSlot s5 s7 hm hfL hIdxSell hMFL (hSp5r.mono (by omega)) hDeb
  have hP5_7 := tradeCorePost_of_legRawL hd hm hfL hfS hIdxSell hDM hDFL hDFS hMFL hMFS hLS hMDeb hStDeb hActDeb hMidDeb hSlotSell5
  have hSp7r : StackRoom s7 488 := hP5_7.st.room_after (need := 488) hSp5r
  -- Spread (`applyExecSpread`)
  have hAfterSpr : ∀ (rest : SolanaM Unit),
      (if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice >>= fun _ => rest
       else Program.applyExecSpread mData fLData fSData qty execPrice >>= fun _ => rest) s7 = .ok () s' →
      ∃ s8, TradeCoreCorePost dData mData fLData fSData 16 s7 s8 ∧ rest s8 = .ok () s' := fun rest hS => by
    rcases ite_sol_cases hS with hS2 | hS3
    · rw [bind_ok_iff] at hS2; rcases hS2 with ⟨_, s8, hSpr, hT⟩
      exact ⟨s8, (tradeCorePost_of_spread dData mData fSData fLData qty execPrice true s7 s8
        hd hm hfS hfL hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) (hSp7r.mono (by omega)) hSpr).symm_pfl, hT⟩
    · rw [bind_ok_iff] at hS3; rcases hS3 with ⟨_, s8, hSpr, hT⟩
      exact ⟨s8, tradeCorePost_of_spread dData mData fLData fSData qty execPrice true s7 s8
        hd hm hfL hfS hDFL hDFS hMFL hMFS hLS (hSp7r.mono (by omega)) hSpr, hT⟩
  rcases hAfterSpr _ hMode23 with ⟨s8, hP7_8, hMode23⟩
  have hSp8r : StackRoom s8 472 := hP7_8.st.room_after (need := 472) hSp7r
  have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨fee, s9, hFee, hMode23⟩
  have ⟨_, hA9, hSt9⟩ := computeMarginReq_spec qty _ _ fee s8 s9 (hSp8r.mono (by omega)) hFee
  have hP8_9 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hA9 hSt9
  have hP09 := ((hP05.trans hP5_7).trans hP7_8).trans hP8_9
  have hSp9r : StackRoom s9 456 := hSt9.room_after (need := 456) hSp8r
  -- Optional buyer fee block
  have hAfterFee : ∀ (rest : SolanaM Unit),
      (if fee > 0 then do
        let cBuy ← loadU64 fSData PflOff.capital
        SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee)
        Program.creditTradeFee dData mData fee
        rest
      else rest) s9 = .ok () s' →
      ∃ s10, TradeCoreCorePost dData mData fLData fSData 32 s9 s10 ∧ rest s10 = .ok () s' := fun rest hF => by
    rcases ite_sol_cases hF with hPos | hZero
    · rw [bind_ok_iff] at hPos; rcases hPos with ⟨cBuy, sa0, hL1, hPos⟩; rw [loadU64_ok_iff] at hL1; rcases hL1 with ⟨rfl, hsa0⟩; subst sa0
      have ⟨hReqF, hPos⟩ := bind_require_ok hPos
      rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sa, hStS, hPos⟩; rw [storeU64_ok_iff] at hStS
      rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s10, hCred, hTail⟩
      have hBlkOk : (if false then do
          let cL ← loadU64 fLData PflOff.capital; let cS ← loadU64 fSData PflOff.capital
          SolanaM.require (cL ≥ fee && cS ≥ fee) PErr.insufficientFunds
          storeU64 fLData PflOff.capital (cL - fee); storeU64 fSData PflOff.capital (cS - fee)
          Program.creditTradeFee dData mData (← checkedAdd64 fee fee)
        else do
          let cBuy ← loadU64 fSData PflOff.capital
          SolanaM.require (cBuy ≥ fee) PErr.insufficientFunds
          storeU64 fSData PflOff.capital (cBuy - fee)
          Program.creditTradeFee dData mData fee) s9 = .ok () s10 := by
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, loadU64_ok_iff, require_ok_iff, storeU64_ok_iff]
        exact ⟨_, s9, ⟨rfl, rfl⟩, (), s9, ⟨hReqF, rfl⟩, (), sa, hStS, hCred⟩
      exact ⟨s10, ((tradeCorePost_of_feeBlock dData mData fLData fSData fee false s9 s10
        hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hBlkOk).1).mono (by omega), hTail⟩
    · exact ⟨s9, TradeCoreCorePost.refl 32 s9, hZero⟩
  rcases hAfterFee _ hMode23 with ⟨s10, hP9_10, hMode23⟩
  have hP0_10 := hP09.trans hP9_10
  have hSp10r : StackRoom s10 424 := hP9_10.st.room_after (need := 424) hSp9r
  have hSlotBuy10 : s10.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) = 0 ∨
      s10.readU64 (Program.legPtrAt fSData slotBuy + LegOff.marketId) = s10.readU64 (mData + MktOff.marketId) := by
    have hP1_10 := ((((((hSL.trans hSS.symm_pfl).trans hP34).trans hP45).trans hP5_7).trans hP7_8).trans hP8_9).trans hP9_10
    rw [hP1_10.midEq]; exact (hP1_10.otherS slotBuy hIdxBuy).2 hSlotBuy1
  -- Factored `creditLegRaw` on buyer (`fSData`)
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s13, hCredBuy, hMode23⟩
  have ⟨hMCr, hStCr, _, _, _, _, hActCr, hMidCr, _, _⟩ :=
    kernel_creditLegRaw_spec mData fSData slotBuy _ rawXfer curSlot s10 s13 hm hfS hIdxBuy hMFS (hSp10r.mono (by omega)) hCredBuy
  have hP10_13 := (tradeCorePost_of_legRawL hd hm hfS hfL hIdxBuy hDM hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS)
    hMCr hStCr hActCr hMidCr hSlotBuy10).symm_pfl
  have hSp13r : StackRoom s13 384 := hP10_13.st.room_after (need := 384) hSp10r
  -- `requirePortfolioIm fSData` + optional `requirePortfolioIm fLData` + `freeLegIfEmpty`
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s14, hImS, hMode23⟩
  have ⟨hAImS, hStImS, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s13 s14 hfS (hSp13r.mono (by omega)) hImS
  have hP13_14 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hAImS hStImS
  have hSp14r : StackRoom s14 192 := hStImS.room_after (need := 192) hSp13r
  have hAfterOptImL : ∃ s15, TradeCoreCorePost dData mData fLData fSData 192 s14 s15 ∧
      Program.freeLegIfEmpty fLData slotSell s15 = .ok () s' := by
    rcases ite_sol_cases hMode23 with h1 | h0
    · rcases ite_sol_cases h1 with hI | h0'
      · rw [bind_ok_iff] at hI; rcases hI with ⟨_, s15, hImL, hTail⟩
        have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s14 s15 hfL (hSp14r.mono (by omega)) hImL
        exact ⟨s15, TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hA hSt, hTail⟩
      · exact ⟨s14, TradeCoreCorePost.refl 192 s14, h0'⟩
    · exact ⟨s14, TradeCoreCorePost.refl 192 s14, h0⟩
  rcases hAfterOptImL with ⟨s15, hP14_15, hFrL⟩
  have hP0_15 := ((hP0_10.trans hP10_13).trans hP13_14).trans hP14_15
  have hSlotSell15 : s15.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) = 0 ∨
      s15.readU64 (Program.legPtrAt fLData slotSell + LegOff.marketId) = s15.readU64 (mData + MktOff.marketId) := by
    rw [hP0_15.midEq]; exact (hP0_15.otherL slotSell hIdxSell).2 hSlotSell0
  have hP15_16 := tradeCorePost_of_freeL dData mData fLData fSData slotSell s15 s'
    hd hm hfL hfS hIdxSell hDFL hDFS hMFL hMFS hLS hSlotSell15 hFrL
  exact (hP0_15.trans hP15_16).mono (by omega)

theorem kernel_tradeCore_core_spec (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s (tradeCoreStackNeed (s.readU8 (argsPtr + 8))))
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    TradeCoreCorePost dData mData fLData fSData (tradeCoreStackNeed (s.readU8 (argsPtr + 8))) s s' := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have hNeedGe41 : 41 ≤ tradeCoreStackNeed (s.readU8 (argsPtr + 8)) := by
    unfold tradeCoreStackNeed; split <;> omega
  have ⟨_, hAccClk, hStClk⟩ := getClockSlot_step curSlot s sClk (hSp.mono hNeedGe41) hClk
  have hPClk := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hAccClk hStClk
  have hSpClkRaw : StackRoom sClk (tradeCoreStackNeed (s.readU8 (argsPtr + 8)) - 40) :=
    hStClk.room_after (need := tradeCoreStackNeed (s.readU8 (argsPtr + 8)) - 40) (hSp.mono (by omega))
  have hok := bind_loadU64_ok hok
  let mktKeyPtr := s.readU64 (argsPtr + 0)
  let mode := s.readU8 (argsPtr + 8)
  let allowWideClose := s.readU8 (argsPtr + 9)
  let qty := s.readU64 (argsPtr + 16)
  let execPrice := s.readU64 (argsPtr + 24)
  let freshCtx := s.readU64 (argsPtr + 32)
  let mid := sClk.readU64 (mData + MktOff.marketId)
  by_cases hM0 : (mode == 0) = true
  · -- ===== MODE 0: Open / Increase bilateral trade =====
    have hMode0Eq : s.readU8 (argsPtr + 8) = 0 := beq_iff_eq.mp hM0
    have hNeedEq : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) = 736 := by
      unfold tradeCoreStackNeed; rw [hMode0Eq]; rfl
    have hSpClk : StackRoom sClk 696 := by rw [hNeedEq] at hSpClkRaw; exact hSpClkRaw
    have hMode0 := hok; simp only [mode] at hM0; simp only [hM0, ↓reduceIte] at hMode0
    have ⟨_, hMode0⟩ := bind_require_ok hMode0
    rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hMode0 with ⟨_, _, hMode0⟩
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotL, s1, hFL, hMode0⟩
    have ⟨hIdxL, hP1, hMidL1⟩ := tradeCorePost_of_findOrAllocL dData mData fLData fSData mktKeyPtr slotL sClk s1
      hd hm hfL hfS hDFL hDFS hMFL hMFS hLS hFL
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotS, s2, hFS, hMode0⟩
    have ⟨hIdxS, hP2', hMidS2⟩ := tradeCorePost_of_findOrAllocL dData mData fSData fLData mktKeyPtr slotS s1 s2
      hd hm hfS hfL hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) (by rw [hP1.midEq]; exact hFS)
    have hP02 := hP1.trans hP2'.symm_pfl
    have hSlotL2 : s2.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = 0 ∨
        s2.readU64 (Program.legPtrAt fLData slotL + LegOff.marketId) = s2.readU64 (mData + MktOff.marketId) := by
      rw [hP2'.symm_pfl.midEq]; exact (hP2'.symm_pfl.otherL slotL hIdxL).2 (Or.inr (by rw [hP1.midEq]; exact hMidL1))
    have hSlotS2 : s2.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = 0 ∨
        s2.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = s2.readU64 (mData + MktOff.marketId) := by
      rw [hP2'.symm_pfl.midEq]; exact Or.inr hMidS2
    have hMode0 := bind_loadU8_ok hMode0; have hMode0 := bind_loadU8_ok hMode0
    have ⟨_, hMode0⟩ := bind_require_ok hMode0; have ⟨_, hMode0⟩ := bind_require_ok hMode0
    have hSp2r : StackRoom s2 696 := hP02.st.room_after (need := 696) hSpClk
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨sfL, s3, hSetL, hMode0⟩
    have hSL := tradeCorePost_of_settleL dData mData fLData fSData slotL curSlot sfL s2 s3
      hd hm hfL hfS hIdxL hDM hDFL hDFS hMFL hMFS hLS (hSp2r.mono (by omega)) hSlotL2 hSetL
    have hSp3r : StackRoom s3 640 := hSL.st.room_after (need := 640) hSp2r
    have hSlotS3 : s3.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = 0 ∨
        s3.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = s3.readU64 (mData + MktOff.marketId) := by
      rw [hSL.midEq]; exact (hSL.otherS slotS hIdxS).2 hSlotS2
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨sfS, s4, hSetS, hMode0⟩
    have hSS := tradeCorePost_of_settleL dData mData fSData fLData slotS curSlot sfS s3 s4
      hd hm hfS hfL hIdxS hDM hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) (hSp3r.mono (by omega)) hSlotS3 hSetS
    have hP04 := (hP02.trans hSL).trans hSS.symm_pfl
    have hSp4r : StackRoom s4 584 := hSS.st.room_after (need := 584) hSp3r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s5, hSpr, hMode0⟩
    have hP45 := tradeCorePost_of_spread dData mData fLData fSData qty execPrice true s4 s5
      hd hm hfL hfS hDFL hDFS hMFL hMFS hLS (hSp4r.mono (by omega)) hSpr
    have hP05 := hP04.trans hP45
    have hSp5r : StackRoom s5 568 := hP45.st.room_after (need := 568) hSp4r
    have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨oiL', hAddOiL, hMode0⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨oiS', hAddOiS, hMode0⟩
    have ⟨_, hMode0⟩ := bind_require_ok hMode0
    have hMode0 := bind_loadU64_ok hMode0
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨openNot, s6, hON, hMode0⟩
    have ⟨_, _, hSp6, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ POS_SCALE openNot s5 s6 (hSp5r.mono (by omega)).1 hON
    have hA56 : AccMemUnchanged s5 s6 :=
      WritesWithin.mulDiv64Ceil_stack_frame _ _ POS_SCALE openNot s5 s6 (hSp5r.mono (by omega)).1 hSp5r.2 hON
    have hP56 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hA56 (StackStep.of_mulDiv (hSp5r.mono (by omega)) hSp6)
    have ⟨_, hMode0⟩ := bind_require_ok hMode0
    have hSp6r : StackRoom s6 560 := hP56.st.room_after (need := 560) hSp5r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddL, s7, hRAL, hMode0⟩
    have ⟨hA7, hSt7, _, _, hRALCases⟩ := postAdlRawAddU64_exact_spec qty _ _ rawAddL s6 s7 (hSp6r.mono (by omega)) hRAL
    have hP67 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hA7 hSt7
    have hSp7r : StackRoom s7 552 := hSt7.room_after (need := 552) hSp6r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddS, s8, hRAS, hMode0⟩
    have ⟨hA8, hSt8, _, _, hRASCases⟩ := postAdlRawAddU64_exact_spec qty _ _ rawAddS s7 s8 (hSp7r.mono (by omega)) hRAS
    have hP78 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hA8 hSt8
    have hSp8r : StackRoom s8 544 := hSt8.room_after (need := 544) hSp7r
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨rL', hAddRL, hMode0⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨rS', hAddRS, hMode0⟩
    have ⟨hRawReq, hMode0⟩ := bind_require_ok hMode0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hRawReq
    have hOiLeRL : oiL'.toNat ≤ rL'.toNat := UInt64.le_iff_toNat_le.mp hRawReq.1.2
    have hOiLeRS : oiS'.toNat ≤ rS'.toNat := UInt64.le_iff_toNat_le.mp hRawReq.2
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨adlL', s8a, hDerL, hMode0⟩
    have ⟨hDerLNat, hAL, hStAL⟩ := deriveAdlU64_spec oiL' rL' adlL' s8 s8a (hSp8r.mono (by omega)) hDerL
    have hP8a := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hAL hStAL
    have hSp8ar : StackRoom s8a 536 := hStAL.room_after (need := 536) hSp8r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨adlS', s8b, hDerS, hMode0⟩
    have ⟨hDerSNat, hAS, hStAS⟩ := deriveAdlU64_spec oiS' rS' adlS' s8a s8b (hSp8ar.mono (by omega)) hDerS
    have hP8b := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hAS hStAS
    have hSp8br : StackRoom s8b 528 := hStAS.room_after (need := 528) hSp8ar
    have hMode0 := bind_loadU64_ok hMode0
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨newRawL, _, hMode0⟩
    have hMode0 := bind_loadU64_ok hMode0
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨newRawS, _, hMode0⟩
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨effL', s8c, hEffL, hMode0⟩
    have ⟨_, _, _, _, hStEffL, hAEffL, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawL adlL' ADL_ONE effL' s8b s8c (hSp8br.mono (by omega)) hEffL
    have hP8c := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hAEffL hStEffL
    have hSp8cr : StackRoom s8c 520 := hStEffL.room_after (need := 520) hSp8br
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨effS', s8d, hEffS, hMode0⟩
    have ⟨_, _, _, _, hStEffS, hAEffS, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawS adlS' ADL_ONE effS' s8c s8d (hSp8cr.mono (by omega)) hEffS
    have hP8d := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hAEffS hStEffS
    have hSp8dr : StackRoom s8d 512 := hStEffS.room_after (need := 512) hSp8cr
    have ⟨_, hMode0⟩ := bind_require_ok hMode0
    have hMode0 := bind_loadU64_ok hMode0
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨fee, s9, hFee, hMode0⟩
    have ⟨_, hA9, hSt9⟩ := computeMarginReq_spec qty _ _ fee s8d s9 (hSp8dr.mono (by omega)) hFee
    have hP89 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hA9 hSt9
    have hP59 := (((((((hP56.trans hP67).trans hP78).trans hP8a).trans hP8b).trans hP8c).trans hP8d).trans hP89)
    have hP09 := hP05.trans hP59
    have hSp9r : StackRoom s9 496 := hSt9.room_after (need := 496) hSp8dr
    -- Optional fee block
    have hAfterFee : ∀ (rest : SolanaM Unit),
        (if fee > 0 then do
          let cL ← loadU64 fLData PflOff.capital
          let cS ← loadU64 fSData PflOff.capital
          SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds
          storeU64 fLData PflOff.capital (cL - fee)
          storeU64 fSData PflOff.capital (cS - fee)
          let __do_lift ← checkedAdd64 fee fee
          Program.creditTradeFee dData mData __do_lift
          rest
        else rest) s9 = .ok () s' →
        ∃ s10, TradeCoreCorePost dData mData fLData fSData 32 s9 s10 ∧
          (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
            ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
            s10.readU64 (mData + o) = s9.readU64 (mData + o)) ∧
          rest s10 = .ok () s' := fun rest hF => by
      rcases ite_sol_cases hF with hFeePos | hFeeZero
      · rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨cL, sa0, hL1, hFeePos⟩; rw [loadU64_ok_iff] at hL1; rcases hL1 with ⟨rfl, hsa0⟩; subst sa0
        rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨cS, sa1, hL2, hFeePos⟩; rw [loadU64_ok_iff] at hL2; rcases hL2 with ⟨rfl, hsa1⟩; subst sa1
        have ⟨hReqF, hFeePos⟩ := bind_require_ok hFeePos
        rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨_, sa, hStL, hFeePos⟩; rw [storeU64_ok_iff] at hStL
        rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨_, sb, hStS, hFeePos⟩; rw [storeU64_ok_iff] at hStS
        rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hFeePos with ⟨totF, hAddF, hFeePos⟩
        rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨_, s10, hCred, hTail⟩
        have hBlkOk : (if true then do
            let cL ← loadU64 fLData PflOff.capital; let cS ← loadU64 fSData PflOff.capital
            SolanaM.require (cL ≥ fee && cS ≥ fee) PErr.insufficientFunds
            storeU64 fLData PflOff.capital (cL - fee); storeU64 fSData PflOff.capital (cS - fee)
            Program.creditTradeFee dData mData (← checkedAdd64 fee fee)
          else do
            let cBuy ← loadU64 fSData PflOff.capital
            SolanaM.require (cBuy ≥ fee) PErr.insufficientFunds
            storeU64 fSData PflOff.capital (cBuy - fee)
            Program.creditTradeFee dData mData fee) s9 = .ok () s10 := by
          simp only [↓reduceIte, bind_ok_iff, loadU64_ok_iff, require_ok_iff, storeU64_ok_iff]
          exact ⟨_, s9, ⟨rfl, rfl⟩, _, s9, ⟨rfl, rfl⟩, (), s9, ⟨hReqF, rfl⟩, (), sa, hStL, (), sb, hStS, totF, sb, hAddF, hCred⟩
        have ⟨hPF, hEqMF⟩ := tradeCorePost_of_feeBlock dData mData fLData fSData fee true s9 s10
          hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hBlkOk
        exact ⟨s10, hPF.mono (by omega), hEqMF, hTail⟩
      · exact ⟨s9, TradeCoreCorePost.refl 32 s9, fun _ _ _ => rfl, hFeeZero⟩
    rcases hAfterFee _ hMode0 with ⟨s10, hP9_10, hEq9_10M, hMode0⟩
    have hP5_10 := hP59.trans hP9_10
    have hP0_10 := hP09.trans hP9_10
    have hSp10r : StackRoom s10 464 := hP9_10.st.room_after (need := 464) hSp9r
    have hM5_10_u64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
        s10.readU64 (mData + o) = s5.readU64 (mData + o) := fun o hf' d1 => by
      have hA : AccMemUnchanged s5 s9 := ((((((hA56.trans hA7).trans hA8).trans hAL).trans hAS).trans hAEffL).trans hAEffS).trans hA9
      exact (hEq9_10M o hf' d1).trans (hm.memEqOutside_readU64 (R := fun _ => False) hf' hA.to_memStackOr (fun _ _ h => h))
    -- 6 contiguous OI / rawBasis / ADL stores -> `tradeCore_mktOiAdlStores_post`
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st1, hW1, hMode0⟩; rw [storeU64_ok_iff] at hW1
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st2, hW2, hMode0⟩; rw [storeU64_ok_iff] at hW2
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st3, hW3, hMode0⟩; rw [storeU64_ok_iff] at hW3
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st4, hW4, hMode0⟩; rw [storeU64_ok_iff] at hW4
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st5, hW5, hMode0⟩; rw [storeU64_ok_iff] at hW5
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s11, hW6, hMode0⟩; rw [storeU64_ok_iff] at hW6
    have hM10_11 : memEqOutside s11.mem s10.mem (MemStackOr (fun x =>
        inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
        inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
        inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x)) := fun x hx => by
      rw [hW6, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.adlShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))),
          hW5, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.adlLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
          hW4, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          hW3, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          hW2, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.oiShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
          hW1, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.oiLong (by decide)) (fun h => hx (Or.inr (Or.inl h)))]
    have hRead11 : s11.readU64 (mData + MktOff.oiLong) = oiL' ∧ s11.readU64 (mData + MktOff.oiShort) = oiS' ∧
        s11.readU64 (mData + MktOff.rawBasisLong) = rL' ∧ s11.readU64 (mData + MktOff.rawBasisShort) = rS' ∧
        s11.readU64 (mData + MktOff.adlLong) = adlL' ∧ s11.readU64 (mData + MktOff.adlShort) = adlS' := by
      have hD := fun {st : SvmState} {o1 o2 v2 : UInt64} (hf1 : o1.toNat + 8 ≤ MktOff.size.toNat)
          (hf2 : o2.toNat + 8 ≤ MktOff.size.toNat) (hdj : ({ off := o1, size := 8 } : FieldSpan).disjoint { off := o2, size := 8 } = true) =>
        readU64_eq_of_memEqRange (hNW_M o1 hf1) fun x hx =>
          mem_writeU64_outside_span st _ x v2 (hNW_M o2 hf2) (spanValid_field_disj hm hf1 hf2 hdj hx)
      refine ⟨by rw [hW6, hD (by decide) (by decide) (by decide), hW5, hD (by decide) (by decide) (by decide),
                     hW4, hD (by decide) (by decide) (by decide), hW3, hD (by decide) (by decide) (by decide),
                     hW2, hD (by decide) (by decide) (by decide), hW1, SvmState.readU64_writeU64_same],
        by rw [hW6, hD (by decide) (by decide) (by decide), hW5, hD (by decide) (by decide) (by decide),
               hW4, hD (by decide) (by decide) (by decide), hW3, hD (by decide) (by decide) (by decide),
               hW2, SvmState.readU64_writeU64_same],
        by rw [hW6, hD (by decide) (by decide) (by decide), hW5, hD (by decide) (by decide) (by decide),
               hW4, hD (by decide) (by decide) (by decide), hW3, SvmState.readU64_writeU64_same],
        by rw [hW6, hD (by decide) (by decide) (by decide), hW5, hD (by decide) (by decide) (by decide),
               hW4, SvmState.readU64_writeU64_same],
        by rw [hW6, hD (by decide) (by decide) (by decide), hW5, SvmState.readU64_writeU64_same],
        by rw [hW6, SvmState.readU64_writeU64_same]⟩
    have hP10_11 : TradeCoreCorePost dData mData fLData fSData 0 s10 s11 :=
      tradeCore_mktOiAdlStores_post hd hm hfL hfS hDM hMFL hMFS hM10_11
        (by rw [hW6, hW5, hW4, hW3, hW2, hW1]; rfl) hRead11 hOiLeRL hOiLeRS hDerLNat hDerSNat
        (fun hB10 => by
          rw [checkedAdd64_ok_iff] at hAddOiL hAddOiS hAddRL hAddRS
          have hB5 : SvmAdlScaleBound mData s5 := by
            unfold SvmAdlScaleBound at hB10 ⊢
            rw [← hM5_10_u64 MktOff.oiLong (by decide) (by decide),
                ← hM5_10_u64 MktOff.oiShort (by decide) (by decide),
                ← hM5_10_u64 MktOff.rawBasisLong (by decide) (by decide),
                ← hM5_10_u64 MktOff.rawBasisShort (by decide) (by decide),
                ← hM5_10_u64 MktOff.adlLong (by decide) (by decide),
                ← hM5_10_u64 MktOff.adlShort (by decide) (by decide)]; exact hB10
          rw [hM5_10_u64 MktOff.adlLong (by decide) (by decide),
              hM5_10_u64 MktOff.adlShort (by decide) (by decide),
              hDerLNat, hDerSNat, hAddOiL.2.2.1, hAddOiS.2.2.1, hAddRL.2.2.1, hAddRS.2.2.1]
          exact ⟨(postAdlRawAdd_adl_mono hB5.1 (fun hp => ⟨(hB5.2.1 hp).1, (hB5.2.1 hp).2.1⟩) hRALCases).2.2,
                 (postAdlRawAdd_adl_mono hB5.2.2.1 (fun hp => ⟨(hB5.2.2.2 hp).1, (hB5.2.2.2 hp).2.1⟩) hRASCases).2.2⟩)
    have hP0_11 := hP0_10.trans hP10_11
    have hSp11r : StackRoom s11 464 := hP10_11.st.room_after (need := 464) hSp10r
    have hSlotL11 : s11.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = 0 ∨
        s11.readU64 (Program.legPtrAt fLData slotL + LegOff.marketId) = s11.readU64 (mData + MktOff.marketId) := by
      have hP2_11 := ((((hSL.trans hSS.symm_pfl).trans hP45).trans hP5_10).trans hP10_11)
      rw [hP2_11.midEq]; exact (hP2_11.otherL slotL hIdxL).2 hSlotL2
    have hSlotS11 : s11.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = 0 ∨
        s11.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = s11.readU64 (mData + MktOff.marketId) := by
      have hP2_11 := ((((hSL.trans hSS.symm_pfl).trans hP45).trans hP5_10).trans hP10_11)
      rw [hP2_11.midEq]; exact (hP2_11.otherS slotS hIdxS).2 hSlotS2
    -- Factored `creditLegRaw` × 2 + `requirePortfolioIm` × 2
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s12, hCrL, hMode0⟩
    have ⟨hMCrL, hStCrL, _, _, _, _, hActL12, hMidL12, _, _⟩ :=
      kernel_creditLegRaw_spec mData fLData slotL SIDE_LONG rawAddL curSlot s11 s12 hm hfL hIdxL hMFL (hSp11r.mono (by omega)) hCrL
    have hP11_12 := tradeCorePost_of_legRawL hd hm hfL hfS hIdxL hDM hDFL hDFS hMFL hMFS hLS hMCrL hStCrL hActL12 hMidL12 hSlotL11
    have hSp12r : StackRoom s12 424 := hP11_12.st.room_after (need := 424) hSp11r
    have hSlotS12 : s12.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = 0 ∨
        s12.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = s12.readU64 (mData + MktOff.marketId) := by
      rw [hP11_12.midEq]; exact (hP11_12.otherS slotS hIdxS).2 hSlotS11
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s13, hCrS, hMode0⟩
    have ⟨hMCrS, hStCrS, _, _, _, _, hActS13, hMidS13, _, _⟩ :=
      kernel_creditLegRaw_spec mData fSData slotS SIDE_SHORT rawAddS curSlot s12 s13 hm hfS hIdxS hMFS (hSp12r.mono (by omega)) hCrS
    have hP12_13 := (tradeCorePost_of_legRawL hd hm hfS hfL hIdxS hDM hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS)
      hMCrS hStCrS hActS13 hMidS13 hSlotS12).symm_pfl
    have hSp13r : StackRoom s13 384 := hP12_13.st.room_after (need := 384) hSp12r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s14, hImL, hImS⟩
    have ⟨hAImL, hStImL, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s13 s14 hfL (hSp13r.mono (by omega)) hImL
    have hP13_14 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hAImL hStImL
    have hSp14r : StackRoom s14 192 := hStImL.room_after (need := 192) hSp13r
    have ⟨hAImS, hStImS, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s14 s' hfS hSp14r hImS
    have hP14_15 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hAImS hStImS
    exact (hPClk.trans (((((hP0_11.trans hP11_12).trans hP12_13).trans hP13_14).trans hP14_15))).mono (by rw [hNeedEq]; omega)
  · have hModeNe0 : s.readU8 (argsPtr + 8) ≠ 0 := fun h => hM0 (beq_iff_eq.mpr h)
    have hNeedEq : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) = 704 := by
      unfold tradeCoreStackNeed; simp [hModeNe0]
    have hSpClk : StackRoom sClk 664 := by rw [hNeedEq] at hSpClkRaw; exact hSpClkRaw
    have hNot0 := hok; simp only [mode] at hM0; simp only [hM0, Bool.false_eq_true, ↓reduceIte] at hNot0
    rcases ite_sol_cases hNot0 with hMode1 | hNot01
    · -- ===== MODE 1: Bilateral risk-reducing close (via `sideCapAndRedU64` × 2 + `bilateralReduceCore`) =====
      have ⟨_, hMode1⟩ := bind_require_ok hMode1
      rcases bind_pureM_ok (findLegLoop_pure fLData mid 0) hMode1 with ⟨slotL, hFindL, hMode1⟩
      rcases bind_pureM_ok (findLegLoop_pure fSData mid 0) hMode1 with ⟨slotS, hFindS, hMode1⟩
      have ⟨hSlots, hMode1⟩ := bind_require_ok hMode1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSlots
      have hIdxL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlots.1
      have hIdxS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlots.2
      have hSlotL0 : sClk.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = 0 ∨
          sClk.readU64 (Program.legPtrAt fLData slotL + LegOff.marketId) = sClk.readU64 (mData + MktOff.marketId) :=
        Or.inr (findLegLoop_found fLData mid 0 slotL sClk sClk hFindL hSlots.1).2.2
      have hSlotS0 : sClk.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = 0 ∨
          sClk.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = sClk.readU64 (mData + MktOff.marketId) :=
        Or.inr (findLegLoop_found fSData mid 0 slotS sClk sClk hFindS hSlots.2).2.2
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, _, hMode1⟩
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, _, hMode1⟩
      have hMode1 := bind_loadU8_ok hMode1; have hMode1 := bind_loadU8_ok hMode1
      have ⟨_, hMode1⟩ := bind_require_ok hMode1
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfL, s1, hSetL, hMode1⟩
      have hSL := tradeCorePost_of_settleL dData mData fLData fSData slotL curSlot sfL sClk s1
        hd hm hfL hfS hIdxL hDM hDFL hDFS hMFL hMFS hLS (hSpClk.mono (by omega)) hSlotL0 hSetL
      have hSp1r : StackRoom s1 608 := hSL.st.room_after (need := 608) hSpClk
      have hSlotS1 : s1.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = 0 ∨
          s1.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = s1.readU64 (mData + MktOff.marketId) := by
        rw [hSL.midEq]; exact (hSL.otherS slotS hIdxS).2 hSlotS0
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfS, s2, hSetS, hMode1⟩
      have hSS := tradeCorePost_of_settleL dData mData fSData fLData slotS curSlot sfS s1 s2
        hd hm hfS hfL hIdxS hDM hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) (hSp1r.mono (by omega)) hSlotS1 hSetS
      have hP02 := hSL.trans hSS.symm_pfl
      have hSp2r : StackRoom s2 552 := hSS.st.room_after (need := 552) hSp1r
      have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redL, s3, hSCL, hMode1⟩
      have ⟨hA3, hSt3, _, _, _, _, _, _, _, hCrL⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redL s2 s3 (hSp2r.mono (by omega)) hSCL
      have hP23 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hA3 hSt3
      have hSp3r : StackRoom s3 536 := hSt3.room_after (need := 536) hSp2r
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redS, s4, hSCS, hMode1⟩
      have ⟨hA4, hSt4, _, _, _, _, _, _, _, hCrS⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redS s3 s4 (hSp3r.mono (by omega)) hSCS
      have hP34 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hA4 hSt4
      have hP04 := (hP02.trans hP23).trans hP34
      have hSp4r : StackRoom s4 520 := hSt4.room_after (need := 520) hSp3r
      have hEq24 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s4.readU64 (mData + o) = s2.readU64 (mData + o) := fun o hf' =>
        hm.memEqOutside_readU64 (R := fun _ => False) hf' (hA3.trans hA4).to_memStackOr (fun _ _ h => h)
      have hSlotL4 : s4.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = 0 ∨
          s4.readU64 (Program.legPtrAt fLData slotL + LegOff.marketId) = s4.readU64 (mData + MktOff.marketId) := by
        rw [hP04.midEq]; exact (hP04.otherL slotL hIdxL).2 hSlotL0
      have hSlotS4 : s4.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = 0 ∨
          s4.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = s4.readU64 (mData + MktOff.marketId) := by
        rw [hP04.midEq]; exact (hP04.otherS slotS hIdxS).2 hSlotS0
      -- Factored `bilateralReduceCore`!
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s10, hBR, hMode1⟩
      have hBRPost := kernel_bilateralReduceCore_spec mData fLData fSData slotL slotS qty redL redS curSlot true
        s4 s10 hm hfL hfS hIdxL hIdxS hMFL hMFS hLS (hSp4r.mono (by omega)) hBR
      have hP4_10 := tradeCorePost_of_bilateralReduceCore hd hm hfL hfS hIdxL hIdxS hDM hDFL hDFS hMFL hMFS hLS hBRPost
        (by rw [hEq24 MktOff.rawBasisLong (by decide), hEq24 MktOff.oiLong (by decide)]; exact hCrL)
        (by rw [hEq24 MktOff.rawBasisShort (by decide), hEq24 MktOff.oiShort (by decide)]; exact hCrS)
        hSlotL4 hSlotS4
      have hSp10r : StackRoom s10 408 := hP4_10.st.room_after (need := 408) hSp4r
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s11, hSpr, hMode1⟩
      have hP10_11 := (tradeCorePost_of_spread dData mData fSData fLData qty execPrice _ s10 s11
        hd hm hfS hfL hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) (hSp10r.mono (by omega)) hSpr).symm_pfl
      have hSp11r : StackRoom s11 392 := hP10_11.st.room_after (need := 392) hSp10r
      have hMode1 := bind_loadU64_ok hMode1
      have hOptIm : ∃ s12, TradeCoreCorePost dData mData fLData fSData 192 s11 s12 ∧
          (Program.freeLegIfEmpty fLData slotL >>= fun _ =>
            Program.freeLegIfEmpty fSData slotS) s12 = .ok () s' := by
        rcases ite_sol_cases hMode1 with hIm | hSkip
        · rcases ite_sol_cases hIm with hImS | hImL
          · rw [bind_ok_iff] at hImS; rcases hImS with ⟨_, s12, hI, hT⟩
            have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s11 s12 hfS (hSp11r.mono (by omega)) hI
            exact ⟨s12, TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hA hSt, hT⟩
          · rw [bind_ok_iff] at hImL; rcases hImL with ⟨_, s12, hI, hT⟩
            have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s11 s12 hfL (hSp11r.mono (by omega)) hI
            exact ⟨s12, TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hA hSt, hT⟩
        · exact ⟨s11, TradeCoreCorePost.refl 192 s11, hSkip⟩
      rcases hOptIm with ⟨s12, hP11_12, hMode1⟩
      have hP0_12 := ((hP04.trans hP4_10).trans hP10_11).trans hP11_12
      have hSlotL12 : s12.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = 0 ∨
          s12.readU64 (Program.legPtrAt fLData slotL + LegOff.marketId) = s12.readU64 (mData + MktOff.marketId) := by
        rw [hP0_12.midEq]; exact (hP0_12.otherL slotL hIdxL).2 hSlotL0
      have hSlotS12 : s12.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = 0 ∨
          s12.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = s12.readU64 (mData + MktOff.marketId) := by
        rw [hP0_12.midEq]; exact (hP0_12.otherS slotS hIdxS).2 hSlotS0
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s13, hFrL, hFrS⟩
      have hP12_13 := tradeCorePost_of_freeL dData mData fLData fSData slotL s12 s13
        hd hm hfL hfS hIdxL hDFL hDFS hMFL hMFS hLS hSlotL12 hFrL
      have hSlotS13 : s13.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = 0 ∨
          s13.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = s13.readU64 (mData + MktOff.marketId) := by
        rw [hP12_13.midEq]; exact (hP12_13.otherS slotS hIdxS).2 hSlotS12
      have hP13_14 := (tradeCorePost_of_freeL dData mData fSData fLData slotS s13 s'
        hd hm hfS hfL hIdxS hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) hSlotS13 hFrS).symm_pfl
      exact (hPClk.trans ((hP0_12.trans hP12_13).trans hP13_14)).mono (by rw [hNeedEq]; omega)
    · rcases ite_sol_cases hNot01 with hMode23 | hFail
      · -- ===== MODE 2 / 3: Position Hand-Off (OI / rawBasis / ADL bit-for-bit invariant!) =====
        have ⟨_, hMode23⟩ := bind_require_ok hMode23
        have hMode23 : (do
            let oiSide ← loadU64 mData (if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)
            let rMktSide ← loadU64 mData (if (mode == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)
            SolanaM.require (decide (oiSide > 0) && decide (qty ≤ oiSide)) PErr.invalidParams
            let slotSell ← Program.findLegLoop fLData mid 0
            SolanaM.require (decide (slotSell < MAX_LEGS)) PErr.legNotFound
            Program.requireKeyEq mktKeyPtr (Program.legPtrAt fLData slotSell + LegOff.market) PErr.marketMismatch
            let __do_lift ← loadU8 (Program.legPtrAt fLData slotSell) LegOff.side
            SolanaM.require (__do_lift == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
            let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr mid
            let sBuy ← loadU8 (Program.legPtrAt fSData slotBuy) LegOff.side
            SolanaM.require (sBuy == SIDE_FLAT || sBuy == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
            let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false
            let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false
            let rSell ← loadU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis
            let rawXfer ← Program.sideCapAndRedU64 oiSide rMktSide rSell qty
            let rSell' := rSell - rawXfer
            if rSell' > 0 then do
              let adlSide ← loadU64 mData (if (mode == 2) = true then MktOff.adlLong else MktOff.adlShort)
              let __do_lift ← Math.mulDiv64 rSell' adlSide ADL_ONE
              SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
            else pure ()
            Program.debitLegRaw mData fLData slotSell rawXfer curSlot
            if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice
            else Program.applyExecSpread mData fLData fSData qty execPrice
            let markP ← loadU64 mData MktOff.markPrice
            let __do_lift ← loadU64 mData MktOff.tradeFeeBps
            let fee ← Program.computeMarginReq qty markP __do_lift
            if fee > 0 then do
              let cBuy ← loadU64 fSData PflOff.capital
              SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee)
              Program.creditTradeFee dData mData fee
            else pure ()
            Program.creditLegRaw mData fSData slotBuy (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer curSlot
            Program.requirePortfolioIm fSData freshCtx curSlot
            if (execPrice != 0 && execPrice != markP) = true then
              if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then
                Program.requirePortfolioIm fLData freshCtx curSlot
              else pure ()
            else pure ()
            Program.freeLegIfEmpty fLData slotSell) sClk = .ok () s' := by
          rcases ite_sol_cases hMode23 with hAct | hWd
          · rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hAct with ⟨_, _, hT⟩; exact hT
          · exact hWd
        exact (hPClk.trans (tradeCore_mode23_core_helper hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSpClk hMode23)).mono
          (by rw [hNeedEq]; omega)
      · unfold SolanaM.fail at hFail; cases hFail

namespace Internal
/-- Helper: reading low byte of a `writeU64 p v` yields `v.toUInt8` when `p + 8 ≤ 2^64`. -/
theorem readU8_writeU64_same (s : SvmState) (p v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).readU8 p = v.toUInt8 := by
  have hNe : ∀ k : UInt64, 0 < k.toNat → k.toNat < 8 → p + k ≠ p := fun k hk1 hk2 heq => by
    have hAdd : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hNat := congrArg UInt64.toNat heq; rw [hAdd] at hNat; omega
  have hNe41 : p + 4 + 1 ≠ p := by
    have : p + 4 + 1 = p + 5 := by rw [UInt64.add_assoc]; rfl
    rw [this]; exact hNe 5 (by decide) (by decide)
  have hNe42 : p + 4 + 2 ≠ p := by
    have : p + 4 + 2 = p + 6 := by rw [UInt64.add_assoc]; rfl
    rw [this]; exact hNe 6 (by decide) (by decide)
  have hNe421 : p + 4 + 2 + 1 ≠ p := by
    have : p + 4 + 2 + 1 = p + 7 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    rw [this]; exact hNe 7 (by decide) (by decide)
  have hNe21 : p + 2 + 1 ≠ p := by
    have : p + 2 + 1 = p + 3 := by rw [UInt64.add_assoc]; rfl
    rw [this]; exact hNe 3 (by decide) (by decide)
  unfold SvmState.readU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [beq_eq_false_iff_ne.mpr (hNe 1 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 2 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 4 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr hNe41.symm, beq_eq_false_iff_ne.mpr hNe42.symm,
    beq_eq_false_iff_ne.mpr hNe421.symm, beq_eq_false_iff_ne.mpr hNe21.symm,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  apply UInt8.toNat_inj.mp
  change ((v.toNat % 2 ^ 32) % 2 ^ 16) % 2 ^ 8 = v.toNat % 2 ^ 8
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 16), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32)]
end Internal

/-- Compositional spec of `Program.tradeNettedCore` (Mode 4 atomic auto-netting + flip):
    composes up to 3 `kernel_tradeCore_core_spec` calls plus `legCloseCapU64` and stack-local `subArgs`,
    preserving `TradeCoreCorePost` (4-bucket conservation, insurance monotonicity, S1(a), ADL pro-rata,
    and P4 pure-`Nat` value conservation) across the entire atomic netted trade! -/
theorem kernel_tradeNettedCore_core_spec (dData mData fBuyer fSeller argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSp : StackRoom s 2232)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    TradeCoreCorePost dData mData fBuyer fSeller 2232 s s' := by
  have hStackWrite : ∀ (subArgs off : UInt64) (w : UInt64) (st : SvmState),
      subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + w.toNat ≤ 40 → 0 < w.toNat →
      ∀ x : UInt64, inSpan (subArgs + off) w x → x.toNat < STACK_MEM_HI.toNat := by
    intro subArgs off w st hSub hFit hw x hx
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hAdd : (subArgs + off).toNat = subArgs.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    unfold inSpan at hx; rw [hAdd] at hx; omega
  have hStackStore64 : ∀ (subArgs off v : UInt64) (st : SvmState),
      subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + 8 ≤ 40 →
      AccMemUnchanged st (st.writeU64 (subArgs + off) v) := by
    intro subArgs off v st hSub hFit x hx
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hNW : (subArgs + off).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    exact mem_writeU64_outside_span st (subArgs + off) x v hNW fun hin =>
      hx (hStackWrite subArgs off 8 st hSub hFit (by decide) x hin)
  have hStackStore8 : ∀ (subArgs off : UInt64) (v : UInt8) (st : SvmState),
      subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + 1 ≤ 40 →
      AccMemUnchanged st (st.writeU8 (subArgs + off) v) := by
    intro subArgs off v st hSub hFit x hx
    exact mem_writeU8_outside st (subArgs + off) x v fun hin =>
      hx (hStackWrite subArgs off 1 st hSub hFit (by decide) x hin)
  unfold Program.tradeNettedCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeB, s1, hCB, hok⟩
  have ⟨hA1, hSt1⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT closeB s s1 (hSp.mono (by omega)) hCB
  have hP01 := TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hA1 hSt1
  have hSp1r : StackRoom s1 2224 := hSt1.room_after (need := 2224) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCS, hok⟩
  have ⟨hA2, hSt2⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG closeS s1 s2 (hSp1r.mono (by omega)) hCS
  have hP12 := TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hA2 hSt2
  have hP02 := hP01.trans hP12
  have hSp2r : StackRoom s2 2216 := hSt2.room_after (need := 2216) hSp1r
  rw [bind_ok_iff] at hok; rcases hok with ⟨subArgs, s3a, hAlloc, hok⟩
  rw [stackAlloc_ok_iff] at hAlloc; rcases hAlloc with ⟨hSubEq, hs3a⟩; subst s3a
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign40] at hSubEq; subst hSubEq
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSubNat : (s2.stackSp - 40).toNat = s2.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by have := hSp2r.1; omega), h40]
  have hSubBound : (s2.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hSp2r.1; have := hSp2r.2; omega
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
  have hA23 : AccMemUnchanged s2 s3 := by
    have h1 : AccMemUnchanged s2 s3b := by
      rw [hW1]; exact (AccMemUnchanged.refl s2).trans (hStackStore64 (s2.stackSp - 40) 0 _ _ hSubBound (by decide))
    have h2 : AccMemUnchanged s3b s3c := by
      rw [hW2]; exact hStackStore64 (s2.stackSp - 40) 24 _ s3b hSubBound (by decide)
    have h3 : AccMemUnchanged s3c s3 := by
      rw [hW3]; exact hStackStore64 (s2.stackSp - 40) 32 _ s3c hSubBound (by decide)
    exact (h1.trans h2).trans h3
  have hSt23 : StackStep s2 s3 40 := by
    have hSpEq : s3.stackSp = s2.stackSp - 40 := by rw [hW3, hW2, hW1]; rfl
    unfold StackStep; rw [hSpEq, hSubNat]; have := hSp2r.1; omega
  have hP23 := TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hA23 hSt23
  have hP03 := hP02.trans hP23
  have hSp3r : StackRoom s3 2176 := hSt23.room_after (need := 2176) hSp2r
  have hModeAt8_2 : ∀ (st : SvmState) (v q : UInt64),
      ((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU64 ((s2.stackSp - 40) + 16) q).readU8 ((s2.stackSp - 40) + 8) = v.toUInt8 := by
    intro st v q
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNW16 : ((s2.stackSp - 40) + 16).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNW8 : ((s2.stackSp - 40) + 8).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNotIn16 : ¬ inSpan ((s2.stackSp - 40) + 16) 8 ((s2.stackSp - 40) + 8) := by
      unfold inSpan
      rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]; omega
    change ((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU64 ((s2.stackSp - 40) + 16) q).mem ((s2.stackSp - 40) + 8) = _
    rw [mem_writeU64_outside_span _ _ _ q hNW16 hNotIn16]
    exact readU8_writeU64_same st ((s2.stackSp - 40) + 8) v hNW8
  have hModeAt8_3 : ∀ (st : SvmState) (v q : UInt64) (aw : UInt8),
      (((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU8 ((s2.stackSp - 40) + 9) aw).writeU64 ((s2.stackSp - 40) + 16) q).readU8 ((s2.stackSp - 40) + 8) = v.toUInt8 := by
    intro st v q aw
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h9 : (9 : UInt64).toNat = 9 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNW16 : ((s2.stackSp - 40) + 16).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNW8 : ((s2.stackSp - 40) + 8).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNotIn16 : ¬ inSpan ((s2.stackSp - 40) + 16) 8 ((s2.stackSp - 40) + 8) := by
      unfold inSpan
      rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]; omega
    have hNe9 : (s2.stackSp - 40) + 8 ≠ (s2.stackSp - 40) + 9 := fun heq => by
      have hNat := congrArg UInt64.toNat heq
      rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hNat; omega
    change (((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU8 ((s2.stackSp - 40) + 9) aw).writeU64 ((s2.stackSp - 40) + 16) q).mem ((s2.stackSp - 40) + 8) = _
    rw [mem_writeU64_outside_span _ _ _ q hNW16 hNotIn16, mem_writeU8_ne _ _ _ aw hNe9]
    exact readU8_writeU64_same st ((s2.stackSp - 40) + 8) v hNW8
  -- Final phase 3 helper: `if rem2 > 0 then storeU64 8 0 >> storeU64 16 rem2 >> tradeCore fBuyer fSeller else pure ()`
  have hPhase3 : ∀ (rem2 : UInt64) (st : SvmState),
      TradeCoreCorePost dData mData fBuyer fSeller 1496 s st →
      StackRoom st 736 →
      (if rem2 > 0 then do
        storeU64 (s2.stackSp - 40) 8 0
        storeU64 (s2.stackSp - 40) 16 rem2
        Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
      else pure ()) st = .ok () s' →
      TradeCoreCorePost dData mData fBuyer fSeller 2232 s s' := fun rem2 st hPst hSpSt hStep => by
    rcases ite_sol_cases hStep with hPos | hZero
    · rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sa, hW1, hPos⟩; rw [storeU64_ok_iff] at hW1
      rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sb, hW2, hTC⟩; rw [storeU64_ok_iff] at hW2
      have hA : AccMemUnchanged st sb := by
        have h1 : AccMemUnchanged st sa := by rw [hW1]; exact hStackStore64 _ 8 0 st hSubBound (by decide)
        have h2 : AccMemUnchanged sa sb := by rw [hW2]; exact hStackStore64 _ 16 rem2 sa hSubBound (by decide)
        exact h1.trans h2
      have hStW : StackStep st sb 0 := by
        have hSpEq : sb.stackSp = st.stackSp := by rw [hW2, hW1]; rfl
        unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      have hPa := TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hA hStW
      have hP0b := hPst.trans hPa
      have hMode0 : sb.readU8 ((s2.stackSp - 40) + 8) = 0 := by rw [hW2, hW1]; exact hModeAt8_2 st 0 rem2
      have hNeed0 : tradeCoreStackNeed (sb.readU8 ((s2.stackSp - 40) + 8)) = 736 := by
        unfold tradeCoreStackNeed; rw [hMode0]; rfl
      have hPTC := kernel_tradeCore_core_spec dData mData fBuyer fSeller (s2.stackSp - 40) sb s'
        hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (by rw [hNeed0]; exact hStW.room_after (need := 736) hSpSt) hTC
      rw [hNeed0] at hPTC
      exact (hP0b.trans hPTC).mono (by omega)
    · rw [pure_ok_iff] at hZero; rcases hZero with ⟨_, hs'⟩; subst s'
      exact hPst.mono (by omega)
  -- Phase 2 helper: optional hand-off (`mode 2` or `mode 3`) followed by `hPhase3`
  have hPhase2 : ∀ (rem1 : UInt64) (st : SvmState),
      TradeCoreCorePost dData mData fBuyer fSeller 776 s st →
      StackRoom st 1456 →
      (if rem1 > 0 then do
        let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
        let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
        if remS > 0 then do
          storeU64 (s2.stackSp - 40) 8 2
          storeU64 (s2.stackSp - 40) 16 (if rem1 < remS then rem1 else remS)
          Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40)
          if rem1 - (if rem1 < remS then rem1 else remS) > 0 then do
            storeU64 (s2.stackSp - 40) 8 0
            storeU64 (s2.stackSp - 40) 16 (rem1 - (if rem1 < remS then rem1 else remS))
            Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          else pure ()
        else if remB > 0 then do
          storeU64 (s2.stackSp - 40) 8 3
          storeU64 (s2.stackSp - 40) 16 (if rem1 < remB then rem1 else remB)
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          if rem1 - (if rem1 < remB then rem1 else remB) > 0 then do
            storeU64 (s2.stackSp - 40) 8 0
            storeU64 (s2.stackSp - 40) 16 (rem1 - (if rem1 < remB then rem1 else remB))
            Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          else pure ()
        else if rem1 > 0 then do
          storeU64 (s2.stackSp - 40) 8 0
          storeU64 (s2.stackSp - 40) 16 rem1
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
        else pure ()
      else if rem1 > 0 then do
        storeU64 (s2.stackSp - 40) 8 0
        storeU64 (s2.stackSp - 40) 16 rem1
        Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
      else pure ()) st = .ok () s' →
      TradeCoreCorePost dData mData fBuyer fSeller 2232 s s' := fun rem1 st hPst hSpSt hStep => by
    rcases ite_sol_cases hStep with hPos | hZero
    · rw [bind_ok_iff] at hPos; rcases hPos with ⟨remS, sa, hRS, hPos⟩
      have ⟨hAa, hSta⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG remS st sa (hSpSt.mono (by omega)) hRS
      have hPsa := hPst.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hAa hSta)
      have hSpa : StackRoom sa 1448 := hSta.room_after (need := 1448) hSpSt
      rw [bind_ok_iff] at hPos; rcases hPos with ⟨remB, sb, hRB, hPos⟩
      have ⟨hAb, hStb⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT remB sa sb (hSpa.mono (by omega)) hRB
      have hPsb := hPsa.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hAb hStb)
      have hSpb : StackRoom sb 1440 := hStb.room_after (need := 1440) hSpa
      rcases ite_sol_cases hPos with hS | hNotS
      · rw [bind_ok_iff] at hS; rcases hS with ⟨_, sc, hW1, hS⟩; rw [storeU64_ok_iff] at hW1
        rw [bind_ok_iff] at hS; rcases hS with ⟨_, sd, hW2, hS⟩; rw [storeU64_ok_iff] at hW2
        rw [bind_ok_iff] at hS; rcases hS with ⟨_, se, hTC, hTail⟩
        have hAw : AccMemUnchanged sb sd := by
          have h1 : AccMemUnchanged sb sc := by rw [hW1]; exact hStackStore64 _ 8 2 sb hSubBound (by decide)
          have h2 : AccMemUnchanged sc sd := by rw [hW2]; exact hStackStore64 _ 16 _ sc hSubBound (by decide)
          exact h1.trans h2
        have hStW : StackStep sb sd 0 := by
          have hSpEq : sd.stackSp = sb.stackSp := by rw [hW2, hW1]; rfl
          unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        have hPsd := hPsb.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hAw hStW)
        have hSpd : StackRoom sd 1440 := hStW.room_after (need := 1440) hSpb
        have hMode2 : sd.readU8 ((s2.stackSp - 40) + 8) = 2 := by rw [hW2, hW1]; exact hModeAt8_2 sb 2 _
        have hNeed2 : tradeCoreStackNeed (sd.readU8 ((s2.stackSp - 40) + 8)) = 704 := by
          unfold tradeCoreStackNeed; rw [hMode2]; rfl
        have hPTC := (kernel_tradeCore_core_spec dData mData fSeller fBuyer (s2.stackSp - 40) sd se
          hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (by rw [hNeed2]; exact hSpd.mono (by omega)) hTC).symm_pfl
        rw [hNeed2] at hPTC
        have hPse : TradeCoreCorePost dData mData fBuyer fSeller 1496 s se := (hPsd.trans hPTC).mono (by omega)
        exact hPhase3 _ se hPse (hPTC.st.room_after (need := 736) hSpd) hTail
      · rcases ite_sol_cases hNotS with hB | hSkip
        · rw [bind_ok_iff] at hB; rcases hB with ⟨_, sc, hW1, hB⟩; rw [storeU64_ok_iff] at hW1
          rw [bind_ok_iff] at hB; rcases hB with ⟨_, sd, hW2, hB⟩; rw [storeU64_ok_iff] at hW2
          rw [bind_ok_iff] at hB; rcases hB with ⟨_, se, hTC, hTail⟩
          have hAw : AccMemUnchanged sb sd := by
            have h1 : AccMemUnchanged sb sc := by rw [hW1]; exact hStackStore64 _ 8 3 sb hSubBound (by decide)
            have h2 : AccMemUnchanged sc sd := by rw [hW2]; exact hStackStore64 _ 16 _ sc hSubBound (by decide)
            exact h1.trans h2
          have hStW : StackStep sb sd 0 := by
            have hSpEq : sd.stackSp = sb.stackSp := by rw [hW2, hW1]; rfl
            unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
          have hPsd := hPsb.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hAw hStW)
          have hSpd : StackRoom sd 1440 := hStW.room_after (need := 1440) hSpb
          have hMode3 : sd.readU8 ((s2.stackSp - 40) + 8) = 3 := by rw [hW2, hW1]; exact hModeAt8_2 sb 3 _
          have hNeed3 : tradeCoreStackNeed (sd.readU8 ((s2.stackSp - 40) + 8)) = 704 := by
            unfold tradeCoreStackNeed; rw [hMode3]; rfl
          have hPTC := kernel_tradeCore_core_spec dData mData fBuyer fSeller (s2.stackSp - 40) sd se
            hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (by rw [hNeed3]; exact hSpd.mono (by omega)) hTC
          rw [hNeed3] at hPTC
          have hPse : TradeCoreCorePost dData mData fBuyer fSeller 1496 s se := (hPsd.trans hPTC).mono (by omega)
          exact hPhase3 _ se hPse (hPTC.st.room_after (need := 736) hSpd) hTail
        · exact hPhase3 rem1 sb (hPsb.mono (by omega)) (hSpb.mono (by omega)) hSkip
    · exact hPhase3 rem1 st (hPst.mono (by omega)) (hSpSt.mono (by omega)) hZero
  -- Phase 1: optional `cBoth > 0` (`mode 1` close) followed by `hPhase2`
  rcases ite_sol_cases hok with hBoth | hNoBoth
  · rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4a, hW1, hBoth⟩; rw [storeU64_ok_iff] at hW1
    rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4b, hW2, hBoth⟩; rw [storeU8_ok_iff] at hW2
    rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4c, hW3, hBoth⟩; rw [storeU64_ok_iff] at hW3
    rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4, hTC1, hTail⟩
    have hAw : AccMemUnchanged s3 s4c := by
      have h1 : AccMemUnchanged s3 s4a := by rw [hW1]; exact hStackStore64 _ 8 1 s3 hSubBound (by decide)
      have h2 : AccMemUnchanged s4a s4b := by rw [hW2]; exact hStackStore8 _ 9 _ s4a hSubBound (by decide)
      have h3 : AccMemUnchanged s4b s4c := by rw [hW3]; exact hStackStore64 _ 16 _ s4b hSubBound (by decide)
      exact (h1.trans h2).trans h3
    have hStW : StackStep s3 s4c 0 := by
      have hSpEq : s4c.stackSp = s3.stackSp := by rw [hW3, hW2, hW1]; rfl
      unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have hP04c := hP03.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hAw hStW)
    have hSp4c : StackRoom s4c 2176 := hStW.room_after (need := 2176) hSp3r
    have hMode1 : s4c.readU8 ((s2.stackSp - 40) + 8) = 1 := by rw [hW3, hW2, hW1]; exact hModeAt8_3 s3 1 _ _
    have hNeed1 : tradeCoreStackNeed (s4c.readU8 ((s2.stackSp - 40) + 8)) = 704 := by
      unfold tradeCoreStackNeed; rw [hMode1]; rfl
    have hPTC1 := (kernel_tradeCore_core_spec dData mData fSeller fBuyer (s2.stackSp - 40) s4c s4
      hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (by rw [hNeed1]; exact hSp4c.mono (by omega)) hTC1).symm_pfl
    rw [hNeed1] at hPTC1
    exact hPhase2 _ s4 ((hP04c.trans hPTC1).mono (by omega)) (hPTC1.st.room_after (need := 1456) (hSp4c.mono (by omega))) hTail
  · exact hPhase2 _ s3 (hP03.mono (by omega)) (hSp3r.mono (by omega)) hNoBoth

end Percolator.Verify.KernelSpecs
