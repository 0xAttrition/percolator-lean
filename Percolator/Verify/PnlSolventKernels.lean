/-
  Percolator.Verify.PnlSolventKernels
  Shared SVM-level P&L-solvency kernel bridge module consumed by downstream opcode modules
  (`PnlSolventDispatchA`, `PnlSolventDispatchB`, `PnlSolventDispatchC`).
  Strictly pure Lean 4 kernel (`[propext, Classical.choice, Quot.sound]` only):
  0 `sorry`, 0 custom `axiom`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings.
-/
import Percolator.Verify.ChainPnlSolvent
import Percolator.Verify.KernelSpecs
import Percolator.Verify.ProofC_WindDownLiveness

namespace Percolator.Verify.PnlSolventKernels

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.ChainPnlSolvent
open Percolator.Verify.ProofC_WindDownLiveness hiding legSideRawBasis isLiveDexPflBool isLiveDexPflBool_eq_true_iff

/-! ===========================================================================
    SECTION 1: NON-SATURATION LOSS PREDICATE & BOUNDED-DRIFT HELPERS
    =========================================================================== -/

def ChainMktNoSatLoss (df : DeploymentFacts) (c : Chain) (mktKey : Pubkey) : Prop :=
  ∀ m, c.accts mktKey = some m → isLiveMktAcct df.percProgId m → acctMktDex m = df.dexKey → acctMktStatus m = STATUS_ACTIVE → ∀ pKey p slotIdx, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → slotIdx < MAX_LEGS.toNat → acctLegActive p slotIdx ≠ 0 → acctLegMarket p slotIdx = mktKey →
      let side := acctLegSide p slotIdx; let rawB := (acctLegRawBasis p slotIdx).toNat; let entryK := (acctLegEntryK p slotIdx).toNat; let kSide := if side == SIDE_LONG then (acctMktKLong m).toNat else (acctMktKShort m).toNat
      side ≠ SIDE_FLAT → 0 < rawB → kSide < entryK → rawB * (entryK - kSide) ≤ (UInt64.size - 1) * D_PNL

def SvmLegNoSatLoss (mktKey : Pubkey) (mData fData : Ptr) (s : SvmState) (j : Nat) : Prop :=
  let lp := Program.legPtrAt fData (UInt64.ofNat j); let side := s.readU8 (lp + LegOff.side); let rawB := (s.readU64 (lp + LegOff.rawBasis)).toNat; let entryK := (s.readU64 (lp + LegOff.entryK)).toNat; let kSide := (s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat
  s.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s (lp + LegOff.market) = mktKey → side ≠ SIDE_FLAT → 0 < rawB → kSide < entryK → rawB * (entryK - kSide) ≤ (UInt64.size - 1) * D_PNL

def SvmMktNoSatLoss (mktKey : Pubkey) (mData fData : Ptr) (s : SvmState) : Prop := ∀ j : Nat, j < 8 → SvmLegNoSatLoss mktKey mData fData s j

theorem mulDivCeilSatNat_exact_of_le (a b : Nat) (hLe : a * b ≤ (UInt64.size - 1) * D_PNL) : a * b ≤ mulDivCeilSatNat a b D_PNL * D_PNL := by
  unfold mulDivCeilSatNat; have hU64 : UInt64.size = 2 ^ 64 := rfl
  by_cases hSat : 2 ^ 64 - 1 ≤ mulDivCeilNat a b D_PNL
  · rw [Nat.min_eq_left hSat, ← hU64]; exact hLe
  · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hSat))]; have hEq : a * b + (D_PNL - 1) = a * b + D_PNL - 1 := by have := D_PNL_pos; omega
    unfold mulDivCeilNat; rw [hEq]; exact gap4_loss_ceil_mul_D_ge a b D_PNL D_PNL_pos

theorem noSatLoss_of_bounded_drift {rawB diff : Nat} (hRaw : rawB ≤ MAX_OI.toNat) (hDiff : diff ≤ MAX_PRICE.toNat * K_SCALE.toNat) : rawB * diff ≤ (UInt64.size - 1) * D_PNL := by
  have hO : MAX_OI.toNat = 10 ^ 13 := (by decide); have hP : MAX_PRICE.toNat = 10 ^ 12 := (by decide); have hK : K_SCALE.toNat = 10 ^ 4 := (by decide); have hD : D_PNL = 10 ^ 10 := (by decide)
  have h19 : (10 ^ 19 : Nat) ≤ UInt64.size - 1 := by
    have : UInt64.size = 18446744073709551616 := rfl; have : (10 ^ 9 : Nat) = 1000000000 := rfl; have : (10 ^ 10 : Nat) = 10000000000 := rfl; have : (10 ^ 19 : Nat) = 10 ^ 9 * 10 ^ 10 := by rw [← Nat.pow_add]
    omega
  calc rawB * diff ≤ MAX_OI.toNat * (MAX_PRICE.toNat * K_SCALE.toNat) := Nat.mul_le_mul hRaw hDiff
    _ = 10 ^ 19 * D_PNL := by rw [hO, hP, hK, hD, ← Nat.pow_add, ← Nat.pow_add, Nat.pow_add]
    _ ≤ (UInt64.size - 1) * D_PNL := Nat.mul_le_mul_right D_PNL h19

theorem chainMktNoSatLoss_of_bounded_drift {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey} (hBound : ∀ m, c.accts mktKey = some m → isLiveMktAcct df.percProgId m → acctMktDex m = df.dexKey → acctMktStatus m = STATUS_ACTIVE →
      ∀ pKey p slotIdx, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → slotIdx < MAX_LEGS.toNat → acctLegActive p slotIdx ≠ 0 → acctLegMarket p slotIdx = mktKey →
        let side := acctLegSide p slotIdx; let rawB := (acctLegRawBasis p slotIdx).toNat; let entryK := (acctLegEntryK p slotIdx).toNat; let kSide := if side == SIDE_LONG then (acctMktKLong m).toNat else (acctMktKShort m).toNat
        side ≠ SIDE_FLAT → 0 < rawB → kSide < entryK → rawB ≤ MAX_OI.toNat ∧ entryK - kSide ≤ MAX_PRICE.toNat * K_SCALE.toNat) :
    ChainMktNoSatLoss df c mktKey := fun m hm hLM hDM hSt pKey p sIdx hp hLP hDP hs hAct hMkt hSide hRaw hK =>
  let ⟨hR, hD⟩ := hBound m hm hLM hDM hSt pKey p sIdx hp hLP hDP hs hAct hMkt hSide hRaw hK; noSatLoss_of_bounded_drift hR hD

/-! ===========================================================================
    SECTION 2: SVM-LEVEL PER-LEG / PER-PORTFOLIO UNREALIZED P&L & BRIDGE
    =========================================================================== -/

def svmLegSideRaw (mktKey : Pubkey) (side : UInt8) (fData : Ptr) (s : SvmState) (j : Nat) : Nat := ProofC_WindDownLiveness.svmLegSideRaw mktKey side fData s j
def svmLegSideEntryK (mktKey : Pubkey) (side : UInt8) (fData : Ptr) (s : SvmState) (j : Nat) : Nat :=
  let lp := Program.legPtrAt fData (UInt64.ofNat j)
  if s.readU8 (lp + LegOff.active) != 0 && readPubkey s (lp + LegOff.market) == mktKey && s.readU8 (lp + LegOff.side) == side then (s.readU64 (lp + LegOff.entryK)).toNat else 0
def svmLegSideUnreal (mktKey : Pubkey) (side : UInt8) (kSide : Nat) (fData : Ptr) (s : SvmState) (j : Nat) : Int :=
  let lp := Program.legPtrAt fData (UInt64.ofNat j)
  if s.readU8 (lp + LegOff.active) != 0 && readPubkey s (lp + LegOff.market) == mktKey && s.readU8 (lp + LegOff.side) == side
  then ((s.readU64 (lp + LegOff.rawBasis)).toNat : Int) * (((s.readU64 (lp + LegOff.entryK)).toNat : Int) - (kSide : Int)) else 0
def svmPflSideUnreal (mktKey : Pubkey) (side : UInt8) (kSide : Nat) (fData : Ptr) (s : SvmState) : Int := sumListInt (svmLegSideUnreal mktKey side kSide fData s) (List.range 8)
def svmPflSideRaw (mktKey : Pubkey) (side : UInt8) (fData : Ptr) (s : SvmState) : Nat := sumN (svmLegSideRaw mktKey side fData s) 8
theorem svmPflSideRaw_eq_svmPflSum (mktKey : Pubkey) (side : UInt8) (fData : Ptr) (s : SvmState) : svmPflSideRaw mktKey side fData s = svmPflSum mktKey side fData s := rfl
theorem svmLegSideUnreal_eq_mul (mktKey : Pubkey) (side : UInt8) (kSide : Nat) (fData : Ptr) (s : SvmState) (j : Nat) : svmLegSideUnreal mktKey side kSide fData s j = (svmLegSideRaw mktKey side fData s j : Int) * ((svmLegSideEntryK mktKey side fData s j : Int) - (kSide : Int)) := by
  unfold svmLegSideUnreal svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw svmLegSideEntryK; dsimp only; split <;> simp
theorem svmLegSideUnreal_zero_of_rawBasis_zero {mktKey : Pubkey} {side : UInt8} {kSide : Nat} {fData : Ptr} {s : SvmState} {j : Nat} (hZero : svmLegSideRaw mktKey side fData s j = 0) : svmLegSideUnreal mktKey side kSide fData s j = 0 := by rw [svmLegSideUnreal_eq_mul, hZero]; simp
theorem svmLegSideUnreal_zero_of_settled {mktKey : Pubkey} {side : UInt8} {kSide : Nat} {fData : Ptr} {s : SvmState} {j : Nat} (hSet : svmLegSideEntryK mktKey side fData s j = kSide) : svmLegSideUnreal mktKey side kSide fData s j = 0 := by rw [svmLegSideUnreal_eq_mul, hSet]; simp
theorem svmLegSideUnreal_zero_of_settled_or_zero {mktKey : Pubkey} {side : UInt8} {kSide : Nat} {fData : Ptr} {s : SvmState} {j : Nat} (h : svmLegSideRaw mktKey side fData s j = 0 ∨ svmLegSideEntryK mktKey side fData s j = kSide) : svmLegSideUnreal mktKey side kSide fData s j = 0 :=
  h.elim svmLegSideUnreal_zero_of_rawBasis_zero svmLegSideUnreal_zero_of_settled
theorem svmPflSideUnreal_congr {mktKey : Pubkey} {side : UInt8} {kSide : Nat} {fData : Ptr} {s s' : SvmState} (h : ∀ j < 8, svmLegSideUnreal mktKey side kSide fData s' j = svmLegSideUnreal mktKey side kSide fData s j) :
    svmPflSideUnreal mktKey side kSide fData s' = svmPflSideUnreal mktKey side kSide fData s := sumListInt_congr _ _ (List.range 8) fun j hj => h j (List.mem_range.mp hj)
theorem svmPflSideUnreal_update_one {mktKey : Pubkey} {side : UInt8} {kSide : Nat} {fData : Ptr} {s s' : SvmState} {slotIdx : Nat} (hIdx : slotIdx < 8) (hOther : ∀ j < 8, j ≠ slotIdx → svmLegSideUnreal mktKey side kSide fData s' j = svmLegSideUnreal mktKey side kSide fData s j) :
    svmPflSideUnreal mktKey side kSide fData s' = svmPflSideUnreal mktKey side kSide fData s - svmLegSideUnreal mktKey side kSide fData s slotIdx + svmLegSideUnreal mktKey side kSide fData s' slotIdx :=
  sumListInt_update_one _ _ (List.range 8) slotIdx List.nodup_range (List.mem_range.mpr hIdx) fun j hj => hOther j (List.mem_range.mp hj)
theorem svmPflSideUnreal_kShift_win (mktKey : Pubkey) (side : UInt8) (k dk : Nat) (fData : Ptr) (s : SvmState) : svmPflSideUnreal mktKey side (k + dk) fData s = svmPflSideUnreal mktKey side k fData s - (svmPflSideRaw mktKey side fData s : Int) * (dk : Int) := by
  unfold svmPflSideUnreal svmPflSideRaw; rw [sumListInt_congr _ _ (List.range 8) (fun j _ => svmLegSideUnreal_eq_mul mktKey side (k + dk) fData s j), sumListInt_congr (svmLegSideUnreal mktKey side k fData s) _ (List.range 8) (fun j _ => svmLegSideUnreal_eq_mul mktKey side k fData s j), sumListInt_kShift_win (svmLegSideRaw mktKey side fData s) (svmLegSideEntryK mktKey side fData s) k dk (List.range 8), foldl_range_nat_eq_sumN]
theorem svmPflSideUnreal_kShift_lose (mktKey : Pubkey) (side : UInt8) (k dk : Nat) (fData : Ptr) (s : SvmState) (hLe : dk ≤ k) : svmPflSideUnreal mktKey side (k - dk) fData s = svmPflSideUnreal mktKey side k fData s + (svmPflSideRaw mktKey side fData s : Int) * (dk : Int) := by
  unfold svmPflSideUnreal svmPflSideRaw; rw [sumListInt_congr _ _ (List.range 8) (fun j _ => svmLegSideUnreal_eq_mul mktKey side (k - dk) fData s j), sumListInt_congr (svmLegSideUnreal mktKey side k fData s) _ (List.range 8) (fun j _ => svmLegSideUnreal_eq_mul mktKey side k fData s j), sumListInt_kShift_lose (svmLegSideRaw mktKey side fData s) (svmLegSideEntryK mktKey side fData s) k dk (List.range 8) hLe, foldl_range_nat_eq_sumN]
private abbrev Slot5Eq (fData slotIdx : Ptr) (s s' : SvmState) : Prop :=
  let lp := Program.legPtrAt fData slotIdx; s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧ s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
  readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧ s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧ s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)
private abbrev Leg5FieldsEq (fData : Ptr) (s s' : SvmState) (j : Nat) : Prop := Slot5Eq fData (UInt64.ofNat j) s s'
private theorem ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
private theorem kSide_eq_of_long_short {mData : Ptr} {s s' : SvmState} {side : UInt8} (hKL : s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong)) (hKS : s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort)) : s'.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort) = s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by split <;> assumption
private theorem pfl_hdrValid {fData : Ptr} (hf : PflPtrValid fData) : SpanValid fData PflOff.headerSize :=
  ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
private theorem slot5_of_memEq {fData slotIdx : Ptr} {s s' : SvmState} (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hMem : ∀ x, inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x → s'.mem x = s.mem x) : Slot5Eq fData slotIdx s s' := by
  have hLpV := legPtrAt_spanValid hf hIdx; have h1N : (1 : UInt64).toNat = 1 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl; have hLp2 : (Program.legPtrAt fData slotIdx).toNat + 104 < 2 ^ 64 := by have := hLpV.2; rw [hStr] at this; exact this
  have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride (Program.legPtrAt fData slotIdx + o) := fun o ho =>
    hLpV.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
  exact ⟨hMem _ (hIn1 LegOff.active (by decide)), hMem _ (hIn1 LegOff.side (by decide)), readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hMem x (hLpV.inSpan_sub (w := 32) (by decide) hx)), readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 (fun x hx => hMem x (hLpV.inSpan_sub (w := 8) (by decide) hx)),
    readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 (fun x hx => hMem x (hLpV.inSpan_sub (w := 8) (by decide) hx))⟩
private theorem legSlot_5fields_eq_of_memEqOutside {fData : Ptr} {s s' : SvmState} {R : UInt64 → Prop} (hf : PflPtrValid fData) {j : Nat} (hj : j < 8) (hMem : memEqOutside s'.mem s.mem (MemStackOr R)) (hDisj : ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x → ¬ R x) : Leg5FieldsEq fData s s' j :=
  slot5_of_memEq hf (ofNat_lt8 hj) fun x hx => hMem x fun hm => hm.elim (fun hlt => by have := Nat.le_trans hf.1 (legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) hx).1; omega) (hDisj x hx)
private theorem accPflEq {fData : Ptr} {s s' : SvmState} (hf : PflPtrValid fData) (hA : AccMemUnchanged s s') : ∀ x, inSpan fData PflOff.size x → s'.mem x = s.mem x := fun _ hx => hA _ fun hlt => by have := Nat.le_trans hf.1 hx.1; omega
private theorem accLegsEq {fData : Ptr} {s s' : SvmState} (hf : PflPtrValid fData) (hA : AccMemUnchanged s s') : ∀ x, inSpan (fData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s'.mem x = s.mem x :=
  fun _ hx => accPflEq hf hA _ (hf.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx)
private theorem accMkt64 {mData : Ptr} {s s' : SvmState} (hm : MktPtrValid mData) (hA : AccMemUnchanged s s') {o : UInt64} (ho : o.toNat + 8 ≤ MktOff.size.toNat) : s'.readU64 (mData + o) = s.readU64 (mData + o) := hm.memEqOutside_readU64 ho hA.to_memStackOr fun _ _ h => h
private theorem slot5_of_pflMemEq {fData slotIdx : Ptr} {s s' : SvmState} (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hMem : ∀ x, inSpan fData PflOff.size x → s'.mem x = s.mem x) : Slot5Eq fData slotIdx s s' := slot5_of_memEq hf hIdx fun _ hx => hMem _ (legPtrAt_inSpan_pfl hf hIdx hx)
private theorem legSlot5_of_legsMem {fData : Ptr} {s s' : SvmState} (hf : PflPtrValid fData) (hLegs : ∀ x, inSpan (fData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s'.mem x = s.mem x) {j : Nat} (hj : j < 8) : Leg5FieldsEq fData s s' j := slot5_of_memEq hf (ofNat_lt8 hj) fun _ hx => hLegs _ (legPtrAt_inSpan_legs hf (ofNat_lt8 hj) hx)
private theorem pflCoh_of_memEq {fData : Ptr} {s s' : SvmState} (hf : PflPtrValid fData) (hMem : ∀ x, inSpan fData PflOff.size x → s'.mem x = s.mem x) (hC : ∀ m, SvmPflMktCoherent m fData s) : ∀ m, SvmPflMktCoherent m fData s' := fun m j hj hA hM => by
  obtain ⟨h1, h2, h3, h4, _⟩ := slot5_of_pflMemEq hf (ofNat_lt8 hj) hMem; rw [h2, h4]; exact hC m j hj (by rwa [← h1]) (by rwa [← h3])
theorem svmPflSideUnreal_eq_of_mem_eq {mktKey : Pubkey} {side : UInt8} {kSide : Nat} {fData : Ptr} {s s' : SvmState} (hf : PflPtrValid fData) (hMem : ∀ x, inSpan fData PflOff.size x → s'.mem x = s.mem x) : svmPflSideUnreal mktKey side kSide fData s' = svmPflSideUnreal mktKey side kSide fData s :=
  svmPflSideUnreal_congr fun j hj => by obtain ⟨h1, h2, h3, h4, h5⟩ := slot5_of_pflMemEq hf (ofNat_lt8 hj) hMem; unfold svmLegSideUnreal; dsimp only; rw [h1, h2, h3, h4, h5]
theorem svmPflSideRaw_eq_of_mem_eq {mktKey : Pubkey} {side : UInt8} {fData : Ptr} {s s' : SvmState} (hf : PflPtrValid fData) (hMem : ∀ x, inSpan fData PflOff.size x → s'.mem x = s.mem x) : svmPflSideRaw mktKey side fData s' = svmPflSideRaw mktKey side fData s :=
  sumN_congr _ _ 8 fun j hj => by obtain ⟨h1, h2, h3, h4, _⟩ := slot5_of_pflMemEq hf (ofNat_lt8 hj) hMem; unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4]
private theorem leg_noSatLoss_of_eq {mktKey : Pubkey} {mData fData : Ptr} {s s' : SvmState} {j : Nat} (hKL : s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong)) (hKS : s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort)) (hEq : Leg5FieldsEq fData s s' j) (hNS : SvmLegNoSatLoss mktKey mData fData s j) : SvmLegNoSatLoss mktKey mData fData s' j := fun hA' hM' hS' hR' hK' => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hEq; have hk := kSide_eq_of_long_short hKL hKS (mData := mData) (side := s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.side)); have hNSj := hNS (by rwa [← h1]) (by rwa [← h3]) (by rwa [← h2]) (by rwa [← h4]); rw [h2, h4, h5, hk]; rw [h2, h5, hk] at hK'; exact hNSj hK'
private theorem svmMktNoSatLoss_of_other_slots_eq {mktKey : Pubkey} {mData fData : Ptr} {s s' : SvmState} {slotIdx : Nat} (hKL : s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong)) (hKS : s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort)) (hOth : ∀ j < 8, j ≠ slotIdx → Leg5FieldsEq fData s s' j) (hSlot : SvmLegNoSatLoss mktKey mData fData s' slotIdx) (hNS : SvmMktNoSatLoss mktKey mData fData s) :
    SvmMktNoSatLoss mktKey mData fData s' := fun j hj => by by_cases hjs : j = slotIdx; subst hjs; exact hSlot; exact leg_noSatLoss_of_eq hKL hKS (hOth j hj hjs) (hNS j hj)
private theorem svmMktNoSatLoss_of_slots_eq {mktKey : Pubkey} {mData fData : Ptr} {s s' : SvmState} (hKL : s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong)) (hKS : s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort)) (hAll : ∀ j < 8, Leg5FieldsEq fData s s' j) (hNS : SvmMktNoSatLoss mktKey mData fData s) : SvmMktNoSatLoss mktKey mData fData s' := fun j hj => leg_noSatLoss_of_eq hKL hKS (hAll j hj) (hNS j hj)

def OtherPubkeyLegsEq (mktK : Pubkey) (fData : Ptr) (s s' : SvmState) : Prop :=
  ∀ j : Nat, j < 8 → let lp := Program.legPtrAt fData (UInt64.ofNat j)
    (s.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s (lp + LegOff.market) ≠ mktK → Leg5FieldsEq fData s s' j) ∧ (s'.readU8 (lp + LegOff.active) = 0 ∨ s'.readU8 (lp + LegOff.side) = SIDE_FLAT ∨ readPubkey s' (lp + LegOff.market) = mktK ∨ (s.readU8 (lp + LegOff.active) = s'.readU8 (lp + LegOff.active) ∧ s.readU8 (lp + LegOff.side) = s'.readU8 (lp + LegOff.side) ∧ readPubkey s (lp + LegOff.market) = readPubkey s' (lp + LegOff.market)))
theorem OtherPubkeyLegsEq.refl (mktK : Pubkey) (fData : Ptr) (s : SvmState) : OtherPubkeyLegsEq mktK fData s s :=
  fun _ _ => ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
theorem OtherPubkeyLegsEq.trans {mktK : Pubkey} {fData : Ptr} {s s1 s2 : SvmState} (h1 : OtherPubkeyLegsEq mktK fData s s1) (h2 : OtherPubkeyLegsEq mktK fData s1 s2) : OtherPubkeyLegsEq mktK fData s s2 := fun j hj =>
  ⟨fun hAct hMkt => by obtain ⟨a1, s1', m1, r1, e1⟩ := (h1 j hj).1 hAct hMkt; obtain ⟨a2, s2', m2, r2, e2⟩ := (h2 j hj).1 (by rwa [a1]) (by rwa [m1]); exact ⟨a2.trans a1, s2'.trans s1', m2.trans m1, r2.trans r1, e2.trans e1⟩, (h2 j hj).2.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun ⟨ha2, hs2, hm2⟩ =>
     (h1 j hj).2.elim (fun h0 => Or.inl (by rw [← ha2, h0])) fun h => h.elim (fun hf => Or.inr (Or.inl (by rw [← hs2, hf]))) fun h =>
       h.elim (fun hm => Or.inr (Or.inr (Or.inl (by rw [← hm2, hm])))) fun ⟨ha1, hs1, hm1⟩ => Or.inr (Or.inr (Or.inr ⟨ha1.trans ha2, hs1.trans hs2, hm1.trans hm2⟩))⟩
private theorem otherPubkeyLegsEq_of_allSlots (mktK : Pubkey) (fData : Ptr) {s s' : SvmState} (hAll : ∀ j < 8, Leg5FieldsEq fData s s' j) : OtherPubkeyLegsEq mktK fData s s' := fun j hj => by
  obtain ⟨hA, hS, hM, hR, hE⟩ := hAll j hj; exact ⟨fun _ _ => ⟨hA, hS, hM, hR, hE⟩, Or.inr (Or.inr (Or.inr ⟨hA.symm, hS.symm, hM.symm⟩))⟩
theorem OtherPubkeyLegsEq.of_memEqInSpan (mktK : Pubkey) {fData : Ptr} {s s' : SvmState} (hf : PflPtrValid fData) (hMem : ∀ x, inSpan fData PflOff.size x → s'.mem x = s.mem x) : OtherPubkeyLegsEq mktK fData s s' := otherPubkeyLegsEq_of_allSlots mktK fData fun _ hj => slot5_of_pflMemEq hf (ofNat_lt8 hj) hMem
private theorem otherPubkeyLegsEq_of_slot (mktK : Pubkey) (fData slotIdx : Ptr) {s s' : SvmState} (hOth : ∀ j < 8, j ≠ slotIdx.toNat → Leg5FieldsEq fData s s' j) (hPre : let lp := Program.legPtrAt fData slotIdx; s.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s (lp + LegOff.market) = mktK)
    (hPost : let lp := Program.legPtrAt fData slotIdx; s'.readU8 (lp + LegOff.active) = 0 ∨ s'.readU8 (lp + LegOff.side) = SIDE_FLAT ∨ readPubkey s' (lp + LegOff.market) = mktK) :
    OtherPubkeyLegsEq mktK fData s s' := fun j hj => by
  by_cases hjs : j = slotIdx.toNat
  · subst hjs; rw [UInt64.ofNat_toNat]; exact ⟨fun hA hNe => absurd (hPre hA) hNe, hPost.elim Or.inl (Or.inr ∘ fun h => h.elim Or.inl (Or.inr ∘ Or.inl))⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hOth j hj hjs; exact ⟨fun _ _ => ⟨h1, h2, h3, h4, h5⟩, Or.inr (Or.inr (Or.inr ⟨h1.symm, h2.symm, h3.symm⟩))⟩
private theorem OtherPubkeyLegsEq.slot_match {mktK m' : Pubkey} {sd : UInt8} {fData : Ptr} {s s' : SvmState} (hOth : OtherPubkeyLegsEq mktK fData s s') (hne : m' ≠ mktK) (hSd : sd = SIDE_LONG ∨ sd = SIDE_SHORT) {j : Nat} (hj : j < 8) :
    let lp := Program.legPtrAt fData (UInt64.ofNat j)
    ((s'.readU8 (lp + LegOff.active) != 0 && readPubkey s' (lp + LegOff.market) == m' && s'.readU8 (lp + LegOff.side) == sd) = false ∧ (s.readU8 (lp + LegOff.active) != 0 && readPubkey s (lp + LegOff.market) == m' && s.readU8 (lp + LegOff.side) == sd) = false) ∨ Leg5FieldsEq fData s s' j := by
  have hFlNe : SIDE_FLAT ≠ sd := by rcases hSd with rfl | rfl <;> decide
  have hTriv : (s'.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) != 0 && readPubkey s' (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.market) == m' && s'.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.side) == sd) = false → ((s'.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) != 0 && readPubkey s' (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.market) == m' && s'.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.side) == sd) = false ∧
       (s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) != 0 && readPubkey s (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.market) == m' && s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.side) == sd) = false) ∨ Leg5FieldsEq fData s s' j := fun hf => by
    by_cases hA : s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) = 0; · exact Or.inl ⟨hf, by simp [hA]⟩
    · by_cases hMs : readPubkey s (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.market) = mktK; · exact Or.inl ⟨hf, by simp [hMs, beq_false_of_ne hne.symm]⟩
      · exact Or.inr ((hOth j hj).1 hA hMs)
  rcases (hOth j hj).2 with h0 | hFl | hM | ⟨ha, _, hm⟩
  · exact hTriv (by simp [h0])
  · exact hTriv (by simp [hFl, beq_false_of_ne hFlNe])
  · exact hTriv (by simp [hM, beq_false_of_ne hne.symm])
  · by_cases hA : s'.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) = 0; · exact Or.inl ⟨by simp [hA], by simp [ha, hA]⟩
    · by_cases hMs : readPubkey s' (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.market) = mktK; · exact Or.inl ⟨by simp [hMs, beq_false_of_ne hne.symm], by simp [hm, hMs, beq_false_of_ne hne.symm]⟩
      · exact Or.inr ((hOth j hj).1 (by rw [ha]; exact hA) (by rw [hm]; exact hMs))
theorem OtherPubkeyLegsEq.preserves_raw {mktK m' : Pubkey} {sd : UInt8} {fData : Ptr} {s s' : SvmState} (hOth : OtherPubkeyLegsEq mktK fData s s') (hne : m' ≠ mktK) (hSd : sd = SIDE_LONG ∨ sd = SIDE_SHORT) : svmPflSideRaw m' sd fData s' = svmPflSideRaw m' sd fData s := sumN_congr _ _ 8 fun j hj => by
  unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rcases hOth.slot_match hne hSd hj with ⟨hf1, hf2⟩ | ⟨h1, h2, h3, h4, _⟩; simp [hf1, hf2]; rw [h1, h2, h3, h4]
theorem OtherPubkeyLegsEq.preserves_unreal {mktK m' : Pubkey} {sd : UInt8} {kSide : Nat} {fData : Ptr} {s s' : SvmState} (hOth : OtherPubkeyLegsEq mktK fData s s') (hne : m' ≠ mktK) (hSd : sd = SIDE_LONG ∨ sd = SIDE_SHORT) :
    svmPflSideUnreal m' sd kSide fData s' = svmPflSideUnreal m' sd kSide fData s := svmPflSideUnreal_congr fun j hj => by
  unfold svmLegSideUnreal; dsimp only; rcases hOth.slot_match hne hSd hj with ⟨hf1, hf2⟩ | ⟨h1, h2, h3, h4, h5⟩; simp [hf1, hf2]; rw [h1, h2, h3, h4, h5]
theorem OtherPubkeyLegsEq.preserves_noSatLoss {mktK m' : Pubkey} {mOth fData : Ptr} {s s' : SvmState} (hOth : OtherPubkeyLegsEq mktK fData s s') (hne : m' ≠ mktK) (hKL : s'.readU64 (mOth + MktOff.kLong) = s.readU64 (mOth + MktOff.kLong))
    (hKS : s'.readU64 (mOth + MktOff.kShort) = s.readU64 (mOth + MktOff.kShort)) (hNS : SvmMktNoSatLoss m' mOth fData s) : SvmMktNoSatLoss m' mOth fData s' := fun j hj hAct hM hSide hRaw hK => by
  have hMNotK : readPubkey s' (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.market) ≠ mktK := by rw [hM]; exact hne
  rcases (hOth j hj).2 with h0 | hFl | hMk | ⟨ha, _, hm⟩
  · exact absurd h0 hAct
  · exact absurd hFl hSide
  · exact absurd hMk hMNotK
  · exact leg_noSatLoss_of_eq hKL hKS ((hOth j hj).1 (by rw [ha]; exact hAct) (by rw [hm, hM]; exact hne)) (hNS j hj) hAct hM hSide hRaw hK
private abbrev SvmChainLegReads (fData : Ptr) (s : SvmState) (p : ChainAcct) : Prop :=
  ∀ idx < 8, let lp := Program.legPtrAt fData (UInt64.ofNat idx); s.readU8 (lp + LegOff.active) = acctLegActive p idx ∧ s.readU8 (lp + LegOff.side) = acctLegSide p idx ∧
    readPubkey s (lp + LegOff.market) = acctLegMarket p idx ∧ s.readU64 (lp + LegOff.rawBasis) = acctLegRawBasis p idx ∧ s.readU64 (lp + LegOff.entryK) = acctLegEntryK p idx
private theorem txSlot_legOff_eq {fData : Ptr} (hf : PflPtrValid fData) {j : Nat} (hj : j < 8) {o : UInt64} (ho : o.toNat < 104) :
    Program.legPtrAt fData (UInt64.ofNat j) + o = fData + UInt64.ofNat (legOffNat j + o.toNat) := by
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl; have hSzP : PflOff.size.toNat = 976 := rfl; have hf2 : fData.toNat + 976 < 2 ^ 64 := by have := hf.2; rw [hSzP] at this; exact this
  apply UInt64.toNat_inj.mp
  have hLpE : (Program.legPtrAt fData (UInt64.ofNat j)).toNat = fData.toNat + 144 + j * 104 := by
    unfold Program.legPtrAt; have hm1 : (UInt64.ofNat j * PflOff.legStride).toNat = j * 104 := by rw [UInt64.toNat_mul, UInt64.toNat_ofNat', hStrP, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]; omega), u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]
  rw [u64_add_toNat_noWrap (by omega), hLpE, u64_add_ofNat_toNat_noWrap (by unfold legOffNat; rw [hHdrP, hStrP]; omega)]; unfold legOffNat; rw [hHdrP, hStrP]; omega
private theorem pfl_unreal_of_reads {df : DeploymentFacts} {c : Chain} {pKey : Pubkey} {p : ChainAcct} {fData : Ptr} {s : SvmState} (hGet : c.accts pKey = some p) (hLiveB : isLiveDexPflBool df p = true) (hRds : SvmChainLegReads fData s p) : (∀ mktK sd i, i < 8 → svmLegSideRaw mktK sd fData s i = legSideRawBasis df c mktK sd pKey i) ∧ (∀ mktK sd i, i < 8 → svmLegSideEntryK mktK sd fData s i = legSideEntryK df c mktK sd pKey i) ∧
    (∀ mktK sd kSide i, i < 8 → svmLegSideUnreal mktK sd kSide fData s i = legSideUnrealInt df c mktK sd kSide pKey i) ∧ (∀ mktK sd kSide, svmPflSideUnreal mktK sd kSide fData s = sumListInt (legSideUnrealInt df c mktK sd kSide pKey) (List.range MAX_LEGS.toNat)) ∧ (∀ mktK sd, svmPflSideRaw mktK sd fData s = sumN (legSideRawBasis df c mktK sd pKey) MAX_LEGS.toNat) := by
  have hRaw : ∀ mktK sd i, i < 8 → svmLegSideRaw mktK sd fData s i = legSideRawBasis df c mktK sd pKey i := fun _ _ i hi => by
    obtain ⟨h1, h2, h3, h4, _⟩ := hRds i hi; unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw legSideRawBasis; dsimp only; rw [hGet, h1, h2, h3, h4]; simp [hLiveB]
  have hEK : ∀ mktK sd i, i < 8 → svmLegSideEntryK mktK sd fData s i = legSideEntryK df c mktK sd pKey i := fun _ _ i hi => by
    obtain ⟨h1, h2, h3, _, h5⟩ := hRds i hi; unfold svmLegSideEntryK legSideEntryK; dsimp only; rw [hGet, h1, h2, h3, h5]; simp [hLiveB]
  have hUn : ∀ mktK sd kSide i, i < 8 → svmLegSideUnreal mktK sd kSide fData s i = legSideUnrealInt df c mktK sd kSide pKey i := fun mktK sd kSide i hi => by
    rw [svmLegSideUnreal_eq_mul, legSideUnrealInt_eq_mul, hRaw mktK sd i hi, hEK mktK sd i hi]
  have hMax : MAX_LEGS.toNat = 8 := rfl; exact ⟨hRaw, hEK, hUn, fun mktK sd kSide => by unfold svmPflSideUnreal; rw [hMax]; exact sumListInt_congr _ _ (List.range 8) fun i hi => hUn mktK sd kSide i (List.mem_range.mp hi),
    fun mktK sd => by rw [hMax]; exact sumN_congr _ _ 8 (hRaw mktK sd)⟩
private theorem txSlot_pfl_reads_pre {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {p : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLiveP : isLivePflAcct df.percProgId p) {s : SvmState}
    (hAgree : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) PflOff.size x → s.mem x = (serializeTx c metas signers ix df.percProgId).mem x) : SvmChainLegReads (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) s p := fun idx hi => by
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j); have hf := txSlot_spanValid df.percProgId hB hj hNDj hGet (sz := PflOff.size) hLiveP.2.1; have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl; have hSzP : PflOff.size.toNat = 976 := rfl; have hf2 : fData.toNat + 976 < 2 ^ 64 := by have := hf.2; rw [hSzP] at this; exact this
  have hMod : ∀ n, n < 976 → (UInt64.ofNat n).toNat = n := fun n hn => by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hAgrOff : ∀ (off : Nat) (w : UInt64), off + w.toNat ≤ 976 → 0 < w.toNat → ∀ x, inSpan (fData + UInt64.ofNat off) w x → s.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun off w hFit _ x hx => hAgree x (hf.inSpan_sub (off := UInt64.ofNat off) (w := w) (by rw [hMod off (by omega), hSzP]; exact hFit) hx)
  have hRd8' : ∀ o : UInt64, o.toNat < 104 → s.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + o) = byteArrayRead p.data (legOffNat idx + o.toNat) := fun o ho => by
    have hFit : legOffNat idx + o.toNat < 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [txSlot_legOff_eq hf hi ho]; change s.mem _ = _; rw [hAgrOff _ 1 (by change _ + 1 ≤ 976; omega) (by decide) _ ⟨Nat.le_refl _, by rw [u64_add_ofNat_toNat_noWrap (by omega), show (1 : UInt64).toNat = 1 from rfl]; omega⟩]; have hS := serializeTx_slot_readU8_at c metas signers ix df.percProgId hB hj hNDj hGet (UInt64.ofNat (legOffNat idx + o.toNat)) (by rw [hLiveP.2.1, hMod _ hFit]; exact hFit); rwa [hMod _ hFit] at hS
  have hRd64' : ∀ o : UInt64, o.toNat + 8 ≤ 104 → s.readU64 (Program.legPtrAt fData (UInt64.ofNat idx) + o) = byteArrayReadU64 p.data (legOffNat idx + o.toNat) := fun o ho => by
    have hFit : legOffNat idx + o.toNat + 8 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [txSlot_legOff_eq hf hi (by omega), readU64_eq_of_memEqRange (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) (hAgrOff _ 8 (by change _ + 8 ≤ 976; omega) (by decide))]; have hS := serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hj hNDj hGet (UInt64.ofNat (legOffNat idx + o.toNat)) (by rw [hLiveP.2.1, hMod _ (by omega)]; exact hFit); rwa [hMod _ (by omega)] at hS
  have hRdPk : readPubkey s (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.market) = acctLegMarket p idx := by
    have hMO : LegOff.market.toNat = 16 := rfl; have hFit : legOffNat idx + LegOff.market.toNat + 32 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP, hMO]; omega
    rw [txSlot_legOff_eq hf hi (by decide), readPubkey_eq_of_memEqRange (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) (hAgrOff _ 32 (by change _ + 32 ≤ 976; omega) (by decide))]; have hS := serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hj hNDj hGet (UInt64.ofNat (legOffNat idx + LegOff.market.toNat)) (by rw [hLiveP.2.1, hMod _ (by omega)]; exact hFit); rwa [hMod _ (by omega)] at hS
  exact ⟨hRd8' LegOff.active (by decide), hRd8' LegOff.side (by decide), hRdPk, hRd64' LegOff.rawBasis (by decide), hRd64' LegOff.entryK (by decide)⟩
private theorem commitTx_pfl_reads_post {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {p p' : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLiveP : isLivePflAcct df.percProgId p) {sPost : SvmState}
    (hByte' : ∀ i < p.data.size, byteArrayRead p'.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hU64' : ∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 p'.data off = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hPk' : ∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey p'.data off = readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off)) :
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
    ∀ idx < 8, let lp := Program.legPtrAt fData (UInt64.ofNat idx); acctLegActive p' idx = sPost.readU8 (lp + LegOff.active) ∧ acctLegSide p' idx = sPost.readU8 (lp + LegOff.side) ∧
      acctLegMarket p' idx = readPubkey sPost (lp + LegOff.market) ∧ acctLegRawBasis p' idx = sPost.readU64 (lp + LegOff.rawBasis) ∧ acctLegEntryK p' idx = sPost.readU64 (lp + LegOff.entryK) := fun idx hi => by
  have hf := txSlot_spanValid df.percProgId hB hj hNDj hGet (sz := PflOff.size) hLiveP.2.1; have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl; have hSzP : p.data.size = 976 := hLiveP.2.1; have hMO : LegOff.market.toNat = 16 := rfl; exact ⟨by unfold acctLegActive; have : LegOff.active.toNat = 0 := rfl; rw [hByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; omega), txSlot_legOff_eq hf hi (by decide)]; rfl,
         by unfold acctLegSide; have : LegOff.side.toNat = 1 := rfl; rw [hByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 1 < _; omega), txSlot_legOff_eq hf hi (by decide)]; rfl,
         by unfold acctLegMarket; rw [hPk' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP, hMO]; omega), txSlot_legOff_eq hf hi (by decide)],
         by unfold acctLegRawBasis; rw [hU64' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 48 + 8 ≤ _; omega), txSlot_legOff_eq hf hi (by decide)],
         by unfold acctLegEntryK; rw [hU64' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 56 + 8 ≤ _; omega), txSlot_legOff_eq hf hi (by decide)]⟩

theorem txSlot_pfl_unreal_pre {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLiveP : isLivePflAcct df.percProgId p) (hDexP : acctPflDex p = df.dexKey) {s : SvmState}
    (hAgree : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) PflOff.size x → s.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
    (∀ mktK sd i, i < 8 → svmLegSideRaw mktK sd fData s i = legSideRawBasis df c mktK sd (metas[j]'hj).key i) ∧ (∀ mktK sd i, i < 8 → svmLegSideEntryK mktK sd fData s i = legSideEntryK df c mktK sd (metas[j]'hj).key i) ∧ (∀ mktK sd kSide i, i < 8 → svmLegSideUnreal mktK sd kSide fData s i = legSideUnrealInt df c mktK sd kSide (metas[j]'hj).key i) ∧
    (∀ mktK sd kSide, svmPflSideUnreal mktK sd kSide fData s = sumListInt (legSideUnrealInt df c mktK sd kSide (metas[j]'hj).key) (List.range MAX_LEGS.toNat)) ∧ (∀ mktK sd, svmPflSideRaw mktK sd fData s = sumN (legSideRawBasis df c mktK sd (metas[j]'hj).key) MAX_LEGS.toNat) :=
  pfl_unreal_of_reads hGet (isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP, hDexP⟩) (txSlot_pfl_reads_pre hB hj hNDj hGet hLiveP hAgree)

theorem serializeTxWithCpi_pfl_unreal_pre {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {p : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLiveP : isLivePflAcct df.percProgId p) (hDexP : acctPflDex p = df.dexKey) :
    let s0 := serializeTxWithCpi c metas signers ix df.percProgId hCpi; let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
    (∀ mktK sd kSide, svmPflSideUnreal mktK sd kSide fData s0 = sumListInt (legSideUnrealInt df c mktK sd kSide (metas[j]'hj).key) (List.range MAX_LEGS.toNat)) ∧ (∀ mktK sd, svmPflSideRaw mktK sd fData s0 = sumN (legSideRawBasis df c mktK sd (metas[j]'hj).key) MAX_LEGS.toNat) :=
  let h := txSlot_pfl_unreal_pre hB hj hNDj hGet hLiveP hDexP (s := serializeTxWithCpi c metas signers ix df.percProgId hCpi) (fun _ _ => rfl); ⟨h.2.2.2.1, h.2.2.2.2⟩

theorem commitTx_pfl_unreal_post {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p p' : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLiveP : isLivePflAcct df.percProgId p) {sPost : SvmState} (hCommit : (commitTx c metas signers sPost).accts (metas[j]'hj).key = some p') (_hSz' : p'.data.size = p.data.size)
    (hByte' : ∀ i < p.data.size, byteArrayRead p'.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hU64' : ∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 p'.data off = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hPk' : ∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey p'.data off = readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off)) (hLiveP' : isLivePflAcct df.percProgId p') (hDexP' : acctPflDex p' = df.dexKey) :
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j); let c' := commitTx c metas signers sPost
    (∀ mktK sd i, i < 8 → legSideRawBasis df c' mktK sd (metas[j]'hj).key i = svmLegSideRaw mktK sd fData sPost i) ∧ (∀ mktK sd i, i < 8 → legSideEntryK df c' mktK sd (metas[j]'hj).key i = svmLegSideEntryK mktK sd fData sPost i) ∧ (∀ mktK sd kSide i, i < 8 → legSideUnrealInt df c' mktK sd kSide (metas[j]'hj).key i = svmLegSideUnreal mktK sd kSide fData sPost i) ∧
    (∀ mktK sd kSide, sumListInt (legSideUnrealInt df c' mktK sd kSide (metas[j]'hj).key) (List.range MAX_LEGS.toNat) = svmPflSideUnreal mktK sd kSide fData sPost) ∧ (∀ mktK sd, sumN (legSideRawBasis df c' mktK sd (metas[j]'hj).key) MAX_LEGS.toNat = svmPflSideRaw mktK sd fData sPost) := by
  have hR := pfl_unreal_of_reads hCommit (isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP', hDexP'⟩) fun idx hi => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := commitTx_pfl_reads_post hB hj hNDj hGet hLiveP hByte' hU64' hPk' idx hi; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  exact ⟨fun m s i hi => (hR.1 m s i hi).symm, fun m s i hi => (hR.2.1 m s i hi).symm, fun m s k i hi => (hR.2.2.1 m s k i hi).symm, fun m s k => (hR.2.2.2.1 m s k).symm, fun m s => (hR.2.2.2.2 m s).symm⟩
private theorem kSide_ite_nat {mData : Ptr} {s : SvmState} {kl ks : UInt64} {sd : UInt8} (hKL : s.readU64 (mData + MktOff.kLong) = kl) (hKS : s.readU64 (mData + MktOff.kShort) = ks) : (s.readU64 (mData + if sd == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat = if sd == SIDE_LONG then kl.toNat else ks.toNat := by by_cases hL : (sd == SIDE_LONG) = true <;> simp [hL, hKL, hKS]

theorem txSlot_noSatLoss_pre {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix) {jM jP : Nat} (hjM : jM < metas.length) (hjP : jP < metas.length)
    (hNDM : ((txAccSpecs c metas signers)[jM]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false) (hNDP : ((txAccSpecs c metas signers)[jP]'(by rw [txAccSpecs_length]; exact hjP)).isDup = false) {m p : ChainAcct} {mktKey : Pubkey} (hMKey : (metas[jM]'hjM).key = mktKey)
    (hMGet : c.accts mktKey = some m) (hLiveM : isLiveMktAcct df.percProgId m) (hDexM : acctMktDex m = df.dexKey) (hStM : acctMktStatus m = STATUS_ACTIVE) (hPGet : c.accts (metas[jP]'hjP).key = some p) (hLiveP : isLivePflAcct df.percProgId p) (hDexP : acctPflDex p = df.dexKey) {s : SvmState}
    (hAgreeM : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)) MktOff.size x → s.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hAgreeP : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) PflOff.size x → s.mem x = (serializeTx c metas signers ix df.percProgId).mem x) (hNS : ChainMktNoSatLoss df c mktKey) :
    SvmMktNoSatLoss mktKey (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) s := by
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM); have hm := txSlot_spanValid df.percProgId hB hjM hNDM (by rw [hMKey]; exact hMGet) (sz := MktOff.size) hLiveM.2.1; have hMRd64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s.readU64 (mData + o) = byteArrayReadU64 m.data o.toNat := fun o ho =>
    (readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx => hAgreeM x (hm.inSpan_sub ho hx)).trans (serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hjM hNDM (by rw [hMKey]; exact hMGet) o (by rw [hLiveM.2.1]; exact ho))
  have hRds := txSlot_pfl_reads_pre hB hjP hNDP hPGet hLiveP hAgreeP; intro j hj hAct hMkt hSide hRaw hK; obtain ⟨hA, hS, hM, hR, hE⟩ := hRds j hj; have hk := kSide_ite_nat (hMRd64 MktOff.kLong (by decide)) (hMRd64 MktOff.kShort (by decide)) (sd := acctLegSide p j); have hNSj := hNS m hMGet hLiveM hDexM hStM (metas[jP]'hjP).key p j hPGet hLiveP hDexP hj (by rwa [← hA]) (by rwa [← hM]) (by rwa [← hS]) (by rwa [← hR]); rw [hS, hR, hE]; rw [hS, hE, hk] at hK; rw [hk]; exact hNSj hK

theorem commitTx_leg_noSatLoss_post {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix) {jP : Nat} (hjP : jP < metas.length) (hNDP : ((txAccSpecs c metas signers)[jP]'(by rw [txAccSpecs_length]; exact hjP)).isDup = false)
    {p p' m' : ChainAcct} {mktKey : Pubkey} {mData : Ptr} {sPost : SvmState} (hPGet : c.accts (metas[jP]'hjP).key = some p) (hLiveP : isLivePflAcct df.percProgId p)
    (hByte' : ∀ i < p.data.size, byteArrayRead p'.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat i))
    (hU64' : ∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 p'.data off = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat off))
    (hPk' : ∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey p'.data off = readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat off)) (hKL : acctMktKLong m' = sPost.readU64 (mData + MktOff.kLong)) (hKS : acctMktKShort m' = sPost.readU64 (mData + MktOff.kShort))
    (hNS : SvmMktNoSatLoss mktKey mData (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) sPost) : ∀ slotIdx < MAX_LEGS.toNat, acctLegActive p' slotIdx ≠ 0 → acctLegMarket p' slotIdx = mktKey →
      let side := acctLegSide p' slotIdx; let rawB := (acctLegRawBasis p' slotIdx).toNat; let entryK := (acctLegEntryK p' slotIdx).toNat; let kSide := if side == SIDE_LONG then (acctMktKLong m').toNat else (acctMktKShort m').toNat
      side ≠ SIDE_FLAT → 0 < rawB → kSide < entryK → rawB * (entryK - kSide) ≤ (UInt64.size - 1) * D_PNL := fun idx hi hAct hMkt hSide hRaw hK => by
  have hi8 : idx < 8 := hi; obtain ⟨hA, hS, hM, hR, hE⟩ := commitTx_pfl_reads_post hB hjP hNDP hPGet hLiveP hByte' hU64' hPk' idx hi8; have hk := (kSide_ite_nat hKL.symm hKS.symm (sd := sPost.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) (UInt64.ofNat idx) + LegOff.side))).symm; have hNSj := hNS idx hi8 (by rwa [← hA]) (by rwa [← hM]) (by rwa [← hS]) (by rwa [← hR]); rw [hS, hk, hE] at hK; rw [hS, hk, hR, hE]; exact hNSj hK

/-! ===========================================================================
    SECTION 3: SVM POOL NET & KERNELS 1–4
    =========================================================================== -/

def svmMktPoolNetInt (mData : Ptr) (s : SvmState) : Int :=
  ((s.readU64 (mData + MktOff.realizedPool)).toNat : Int) * D_PNL - (((s.readU64 (mData + MktOff.totalPosPnl)).toNat : Int) + (s.readU64 (mData + MktOff.insFronted)).toNat) * D_PNL
private theorem applySidePay_pay_le {oiL rL rW adlW delta : UInt64} (hOiLeRL : oiL.toNat ≤ rL.toNat) (hAdlB : rW.toNat * adlW.toNat ≤ oiL.toNat * ADL_ONE.toNat) :
    let deltaK := delta.toNat * K_SCALE.toNat; let dkW := if delta = 0 then 0 else mulDivNat adlW.toNat deltaK ADL_ONE.toNat; let dkL := if delta = 0 then 0 else if rL = 0 then deltaK else mulDivCeilNat oiL.toNat deltaK rL.toNat; rW.toNat * dkW ≤ rL.toNat * dkL := by
  dsimp only; by_cases hd0 : delta = 0; · simp [hd0]
  have hDkW : (if delta = 0 then 0 else mulDivNat adlW.toNat (delta.toNat * K_SCALE.toNat) ADL_ONE.toNat) = (adlW.toNat * (delta.toNat * K_SCALE.toNat)) / ADL_ONE.toNat := by simp [hd0, mulDivNat]
  rw [hDkW]; simp only [hd0, ↓reduceIte]; have hLhsB : (rW.toNat * ((adlW.toNat * (delta.toNat * K_SCALE.toNat)) / ADL_ONE.toNat)) * ADL_ONE.toNat ≤ (oiL.toNat * (delta.toNat * K_SCALE.toNat)) * ADL_ONE.toNat := calc
    _ = rW.toNat * (((adlW.toNat * (delta.toNat * K_SCALE.toNat)) / ADL_ONE.toNat) * ADL_ONE.toNat) := Nat.mul_assoc _ _ _
    _ ≤ rW.toNat * (adlW.toNat * (delta.toNat * K_SCALE.toNat)) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = (rW.toNat * adlW.toNat) * (delta.toNat * K_SCALE.toNat) := (Nat.mul_assoc _ _ _).symm
    _ ≤ (oiL.toNat * ADL_ONE.toNat) * (delta.toNat * K_SCALE.toNat) := Nat.mul_le_mul_right _ hAdlB
    _ = (oiL.toNat * (delta.toNat * K_SCALE.toNat)) * ADL_ONE.toNat := by rw [Nat.mul_assoc, Nat.mul_comm ADL_ONE.toNat _, ← Nat.mul_assoc]
  have hLhsLe := Nat.le_of_mul_le_mul_right hLhsB (by decide)
  by_cases hr0 : rL = 0
  · have hRl0 : rL.toNat = 0 := by rw [hr0]; rfl
    have hOi0 : oiL.toNat = 0 := by omega
    rw [hOi0, Nat.zero_mul] at hLhsLe; exact Nat.le_trans hLhsLe (Nat.zero_le _)
  · have hRlPos : 0 < rL.toNat := Nat.pos_of_ne_zero fun h => hr0 (UInt64.toNat_inj.mp h)
    simp only [hr0, ↓reduceIte]; have hEq : oiL.toNat * (delta.toNat * K_SCALE.toNat) + (rL.toNat - 1) = oiL.toNat * (delta.toNat * K_SCALE.toNat) + rL.toNat - 1 := by omega
    unfold mulDivCeilNat; rw [hEq]; exact Nat.le_trans hLhsLe (by rw [Nat.mul_comm rL.toNat _]; exact gap4_loss_ceil_mul_D_ge oiL.toNat (delta.toNat * K_SCALE.toNat) rL.toNat hRlPos)

/-- **Kernel 1 (`applySidePay_preserves_pnlSlack`)**. -/
theorem applySidePay_preserves_pnlSlack (mData : Ptr) (winLong : Bool) (delta : UInt64) (s s' : SvmState) (hm : MktPtrValid mData) (hSp : StackRoom s 16) (hOiEq : (s.readU64 (mData + MktOff.oiLong)).toNat = (s.readU64 (mData + MktOff.oiShort)).toNat)
    (hOiL : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat) (hOiS : (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hAdlL : (s.readU64 (mData + MktOff.rawBasisLong)).toNat * (s.readU64 (mData + MktOff.adlLong)).toNat ≤ (s.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat)
    (hAdlS : (s.readU64 (mData + MktOff.rawBasisShort)).toNat * (s.readU64 (mData + MktOff.adlShort)).toNat ≤ (s.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat) (hok : Program.applySidePay mData winLong delta s = .ok () s') :
    let adlW := s.readU64 (mData + if winLong then MktOff.adlLong else MktOff.adlShort); let oiL := s.readU64 (mData + if winLong then MktOff.oiShort else MktOff.oiLong); let rL := s.readU64 (mData + if winLong then MktOff.rawBasisShort else MktOff.rawBasisLong); let rW := s.readU64 (mData + if winLong then MktOff.rawBasisLong else MktOff.rawBasisShort); let deltaK := delta.toNat * K_SCALE.toNat; let dkW := if delta = 0 then 0 else mulDivNat adlW.toNat deltaK ADL_ONE.toNat
    let dkL := if delta = 0 then 0 else if rL = 0 then deltaK else mulDivCeilNat oiL.toNat deltaK rL.toNat
    memEqOutside s'.mem s.mem (MemStackOr (ApplySidePayFootprint mData)) ∧ StackStep s s' 16 ∧ s'.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) ∧ s'.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) ∧ s'.readU64 (mData + MktOff.rawBasisLong) = s.readU64 (mData + MktOff.rawBasisLong) ∧ s'.readU64 (mData + MktOff.rawBasisShort) = s.readU64 (mData + MktOff.rawBasisShort) ∧
    s'.readU64 (mData + MktOff.adlLong) = s.readU64 (mData + MktOff.adlLong) ∧ s'.readU64 (mData + MktOff.adlShort) = s.readU64 (mData + MktOff.adlShort) ∧ s'.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) ∧ s'.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) ∧ s'.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) ∧ s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∧
    s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧ svmMktPoolNetInt mData s' = svmMktPoolNetInt mData s ∧ (s'.readU64 (mData + MktOff.oiLong)).toNat = (s'.readU64 (mData + MktOff.oiShort)).toNat ∧ (s'.readU64 (mData + MktOff.oiLong)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s'.readU64 (mData + MktOff.oiShort)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisLong)).toNat * (s'.readU64 (mData + MktOff.adlLong)).toNat ≤ (s'.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat ∧ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat * (s'.readU64 (mData + MktOff.adlShort)).toNat ≤ (s'.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat ∧ rW.toNat * dkW ≤ rL.toNat * dkL ∧
    (winLong = true → (s'.readU64 (mData + MktOff.kLong)).toNat = (s.readU64 (mData + MktOff.kLong)).toNat + dkW ∧ (s'.readU64 (mData + MktOff.kShort)).toNat + dkL = (s.readU64 (mData + MktOff.kShort)).toNat ∧ ∀ unrealL unrealS : Int, (unrealL - (rW.toNat : Int) * (dkW : Int)) + (unrealS + (rL.toNat : Int) * (dkL : Int)) ≥ unrealL + unrealS) ∧
    (winLong = false → (s'.readU64 (mData + MktOff.kShort)).toNat = (s.readU64 (mData + MktOff.kShort)).toNat + dkW ∧ (s'.readU64 (mData + MktOff.kLong)).toNat + dkL = (s.readU64 (mData + MktOff.kLong)).toNat ∧ ∀ unrealL unrealS : Int, (unrealL + (rL.toNat : Int) * (dkL : Int)) + (unrealS - (rW.toNat : Int) * (dkW : Int)) ≥ unrealL + unrealS) := by
  have ⟨hMem, hSt, hWL, hWF, _⟩ := kernel_applySidePay_spec mData winLong delta s s' hm hSp hok; have hMEq : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.kLong, size := 8 } = true ∧ ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.kShort, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho ⟨d1, d2⟩ => hm.memEqOutside_readU64 ho hMem fun x hx hr => hr.elim (spanValid_field_disj hm ho (by decide) d1 hx) (spanValid_field_disj hm ho (by decide) d2 hx)
  have hPay : (s.readU64 (mData + if winLong then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat * (if delta = 0 then 0 else mulDivNat (s.readU64 (mData + if winLong then MktOff.adlLong else MktOff.adlShort)).toNat (delta.toNat * K_SCALE.toNat) ADL_ONE.toNat) ≤
      (s.readU64 (mData + if winLong then MktOff.rawBasisShort else MktOff.rawBasisLong)).toNat * (if delta = 0 then 0 else if s.readU64 (mData + if winLong then MktOff.rawBasisShort else MktOff.rawBasisLong) = 0 then delta.toNat * K_SCALE.toNat
        else mulDivCeilNat (s.readU64 (mData + if winLong then MktOff.oiShort else MktOff.oiLong)).toNat (delta.toNat * K_SCALE.toNat) (s.readU64 (mData + if winLong then MktOff.rawBasisShort else MktOff.rawBasisLong)).toNat) := by
    apply applySidePay_pay_le; cases winLong; exact hOiL; exact hOiS; cases winLong; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hOiEq]; exact hAdlS; simp only [↓reduceIte]; rw [← hOiEq]; exact hAdlL
  have hPayInt := Int.ofNat_le.mpr hPay; rw [Int.natCast_mul, Int.natCast_mul] at hPayInt; refine ⟨hMem, hSt, hMEq MktOff.oiLong (by decide) (by decide), hMEq MktOff.oiShort (by decide) (by decide), hMEq MktOff.rawBasisLong (by decide) (by decide), hMEq MktOff.rawBasisShort (by decide) (by decide),
    hMEq MktOff.adlLong (by decide) (by decide), hMEq MktOff.adlShort (by decide) (by decide), hMEq MktOff.realizedPool (by decide) (by decide), hMEq MktOff.totalPosPnl (by decide) (by decide), hMEq MktOff.insFronted (by decide) (by decide),
    hm.memEqOutside_readU8 (by decide) hMem (fun hr => have hIn : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) := ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩; hr.elim (spanValid_field_disj hm (by decide) (by decide) (by decide) hIn) (spanValid_field_disj hm (by decide) (by decide) (by decide) hIn)),
    hMEq MktOff.marketId (by decide) (by decide), by unfold svmMktPoolNetInt; rw [hMEq MktOff.realizedPool (by decide) (by decide), hMEq MktOff.totalPosPnl (by decide) (by decide), hMEq MktOff.insFronted (by decide) (by decide)],
    by rw [hMEq MktOff.oiLong (by decide) (by decide), hMEq MktOff.oiShort (by decide) (by decide)]; exact hOiEq, by rw [hMEq MktOff.oiLong (by decide) (by decide), hMEq MktOff.rawBasisLong (by decide) (by decide)]; exact hOiL,
    by rw [hMEq MktOff.oiShort (by decide) (by decide), hMEq MktOff.rawBasisShort (by decide) (by decide)]; exact hOiS, by rw [hMEq MktOff.rawBasisLong (by decide) (by decide), hMEq MktOff.adlLong (by decide) (by decide), hMEq MktOff.oiLong (by decide) (by decide)]; exact hAdlL,
    by rw [hMEq MktOff.rawBasisShort (by decide) (by decide), hMEq MktOff.adlShort (by decide) (by decide), hMEq MktOff.oiShort (by decide) (by decide)]; exact hAdlS, hPay,
    fun hw => let ⟨h1, h2⟩ := hWL hw; ⟨h1, h2, fun _ _ => by simp only [hw, ↓reduceIte] at hPayInt; omega⟩,
    fun hw => let ⟨h1, h2⟩ := hWF hw; ⟨h1, h2, fun _ _ => by simp only [hw, Bool.false_eq_true, ↓reduceIte] at hPayInt; omega⟩⟩

theorem applySidePay_svmPflSideUnreal_delta (mData fData : Ptr) (mktKey : Pubkey) (winLong : Bool) (delta : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 16) (hok : Program.applySidePay mData winLong delta s = .ok () s') :
    let adlW := s.readU64 (mData + if winLong then MktOff.adlLong else MktOff.adlShort); let oiL := s.readU64 (mData + if winLong then MktOff.oiShort else MktOff.oiLong); let rL := s.readU64 (mData + if winLong then MktOff.rawBasisShort else MktOff.rawBasisLong); let deltaK := delta.toNat * K_SCALE.toNat
    let dkW := if delta = 0 then 0 else mulDivNat adlW.toNat deltaK ADL_ONE.toNat; let dkL := if delta = 0 then 0 else if rL = 0 then deltaK else mulDivCeilNat oiL.toNat deltaK rL.toNat
    (∀ sd, svmPflSideRaw mktKey sd fData s' = svmPflSideRaw mktKey sd fData s) ∧ (winLong = true → svmPflSideUnreal mktKey SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fData s' = svmPflSideUnreal mktKey SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fData s - (svmPflSideRaw mktKey SIDE_LONG fData s : Int) * (dkW : Int) ∧
      svmPflSideUnreal mktKey SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fData s' = svmPflSideUnreal mktKey SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fData s + (svmPflSideRaw mktKey SIDE_SHORT fData s : Int) * (dkL : Int)) ∧
    (winLong = false → svmPflSideUnreal mktKey SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fData s' = svmPflSideUnreal mktKey SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fData s - (svmPflSideRaw mktKey SIDE_SHORT fData s : Int) * (dkW : Int) ∧
      svmPflSideUnreal mktKey SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fData s' = svmPflSideUnreal mktKey SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fData s + (svmPflSideRaw mktKey SIDE_LONG fData s : Int) * (dkL : Int)) := by
  have ⟨hMem, _, hWL, hWF, _⟩ := kernel_applySidePay_spec mData winLong delta s s' hm hSp hok; have hFMem : ∀ x, inSpan fData PflOff.size x → s'.mem x = s.mem x := fun x hx =>
    hMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hf.1 hx.1; omega) (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMF hx (hm.inSpan_sub (by decide) h)) (fun h => not_inSpan_of_spansDisjoint hMF hx (hm.inSpan_sub (by decide) h)))
  have hUnEq : ∀ sd k, svmPflSideUnreal mktKey sd k fData s' = svmPflSideUnreal mktKey sd k fData s := fun _ _ => svmPflSideUnreal_eq_of_mem_eq hf hFMem
  let oiL := s.readU64 (mData + if winLong then MktOff.oiShort else MktOff.oiLong); let rL := s.readU64 (mData + if winLong then MktOff.rawBasisShort else MktOff.rawBasisLong); let dkL := if delta = 0 then 0 else if rL = 0 then delta.toNat * K_SCALE.toNat else mulDivCeilNat oiL.toNat (delta.toNat * K_SCALE.toNat) rL.toNat; refine ⟨fun _ => svmPflSideRaw_eq_of_mem_eq hf hFMem, fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨hKL, hKS⟩ := hWL hw; rw [hKL, Nat.eq_sub_of_add_eq hKS, hUnEq, svmPflSideUnreal_kShift_win, hUnEq, svmPflSideUnreal_kShift_lose _ _ _ _ _ _ (hKS ▸ Nat.le_add_left _ _)]; exact ⟨rfl, rfl⟩
  · obtain ⟨hKS, hKL⟩ := hWF hw; rw [hKS, Nat.eq_sub_of_add_eq hKL, hUnEq, svmPflSideUnreal_kShift_win, hUnEq, svmPflSideUnreal_kShift_lose _ _ _ _ _ _ (hKL ▸ Nat.le_add_left _ _)]; exact ⟨rfl, rfl⟩
private theorem syncLeg_disj_other_slot {fData slotIdx : Ptr} (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) {j : Nat} (hj : j < 8) (hne : j ≠ slotIdx.toNat) {x : UInt64} (hx : inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x) : ¬ SyncLegFootprint fData slotIdx x := fun hSy => by
  have hjU := ofNat_lt8 hj; have hNeU : UInt64.ofNat j ≠ slotIdx := fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  have hH := fun {o w : UInt64} (hw : o.toNat + w.toNat ≤ PflOff.headerSize.toNat) (h : inSpan (fData + o) w x) =>
    not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) hx ((pfl_hdrValid hf).inSpan_sub hw h)
  exact hSy.elim (hH (by decide)) (fun h => h.elim (hH (by decide)) (fun h => h.elim (hH (by decide)) (fun h => h.elim (hH (by decide)) fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hjU hIdx hNeU) h hx)))
private theorem settleFootprint_sub {d m f s : Ptr} {ab : Bool} {x : UInt64} (hd : DexPtrValid d) (hm : MktPtrValid m) (h : SettleRefreshFootprint d m f s ab x) : inSpan d DexOff.size x ∨ inSpan m MktOff.size x ∨ SyncLegFootprint f s x := by
  let G := inSpan d DexOff.size x ∨ inSpan m MktOff.size x ∨ SyncLegFootprint f s x; have fD : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ DexOff.size.toNat → inSpan (d + o) w x → G := fun hw h => Or.inl (hd.inSpan_sub hw h)
  have fM : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ MktOff.size.toNat → inSpan (m + o) w x → G := fun hw h => Or.inr (Or.inl (hm.inSpan_sub hw h))
  exact h.elim (fun h => fD (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fD (by decide) h) (fun h => h.elim (fun h => fD (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h)
    (fun h => h.elim (fun ⟨_, hB⟩ => hB.elim (fun h => fD (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => fM (by decide) h)))) (Or.inr ∘ Or.inr))))))))))
private theorem settle_other_slots_eq {dData mData fData slotIdx : UInt64} {allowBankrupt : Bool} {s s' : SvmState} (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx allowBankrupt))) : ∀ j < 8, j ≠ slotIdx.toNat → Leg5FieldsEq fData s s' j := fun j hj hne =>
  legSlot_5fields_eq_of_memEqOutside hf hj hMem fun x hx hSF => by
    have hxf := legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) hx; rcases settleFootprint_sub hd hm hSF with h | h | h
    · exact not_inSpan_of_spansDisjoint hDF hxf h
    · exact not_inSpan_of_spansDisjoint hMF hxf h
    · exact syncLeg_disj_other_slot hf hIdx hj hne hx h
private abbrev settleLossNat (mData fData slotIdx : Ptr) (s : SvmState) : Nat :=
  let lp := Program.legPtrAt fData slotIdx; let sd := s.readU8 (lp + LegOff.side); let r := (s.readU64 (lp + LegOff.rawBasis)).toNat; let ek := (s.readU64 (lp + LegOff.entryK)).toNat; let k := (s.readU64 (mData + if sd == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat
  if sd ≠ SIDE_FLAT ∧ 0 < r ∧ k < ek then mulDivCeilSatNat r (ek - k) D_PNL else 0
private abbrev settleGainMax (mData fData slotIdx : Ptr) (s : SvmState) : Nat :=
  let lp := Program.legPtrAt fData slotIdx; let sd := s.readU8 (lp + LegOff.side); let r := (s.readU64 (lp + LegOff.rawBasis)).toNat; let ek := (s.readU64 (lp + LegOff.entryK)).toNat; let k := (s.readU64 (mData + if sd == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat
  if sd ≠ SIDE_FLAT ∧ 0 < r ∧ ek < k then mulDivSatNat r (k - ek) D_PNL else 0
private theorem settle_side_slack_arith {mData fData slotIdx : UInt64} {mktKey : Pubkey} {s s' : SvmState} (hIdx : slotIdx.toNat < 8) {gain : Nat} (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0) (hMkt : readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktKey) (hRawPos : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hSlotAct : s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active)) (hSlotSide : s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side))
    (hSlotMkt : readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) = readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market))
    (hEKPost : s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) = s.readU64 (mData + if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    (hSide : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_LONG ∨ s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_SHORT) (hNoSat : SvmLegNoSatLoss mktKey mData fData s slotIdx.toNat)
    (hGainLe : gain ≤ settleGainMax mData fData slotIdx s) (hP4Int : svmMktPoolNetInt mData s' ≥ svmMktPoolNetInt mData s + (settleLossNat mData fData slotIdx s : Int) * D_PNL - (gain : Int) * D_PNL)
    (hOth : ∀ sd k j, j < 8 → j ≠ slotIdx.toNat → svmLegSideUnreal mktKey sd k fData s' j = svmLegSideUnreal mktKey sd k fData s j) :
    svmMktPoolNetInt mData s' + svmPflSideUnreal mktKey SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fData s' + svmPflSideUnreal mktKey SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fData s' ≥
    svmMktPoolNetInt mData s + svmPflSideUnreal mktKey SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fData s + svmPflSideUnreal mktKey SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fData s := by
  let lp := Program.legPtrAt fData slotIdx; have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat; have hSideNeF : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT := by rcases hSide with h | h <;> (rw [h]; decide)
  let rawB := (s.readU64 (lp + LegOff.rawBasis)).toNat; let entryK := (s.readU64 (lp + LegOff.entryK)).toNat; let kSide := (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat; have hSlotVals : ∀ (sideU : UInt8) (kU : Nat), s.readU8 (lp + LegOff.side) = sideU → (s.readU64 (mData + if sideU == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat = kU →
      svmLegSideUnreal mktKey sideU kU fData s' slotIdx.toNat = 0 ∧ svmLegSideUnreal mktKey sideU kU fData s slotIdx.toNat = (rawB : Int) * ((entryK : Int) - kU) := fun sideU kU hSU hKU =>
    ⟨svmLegSideUnreal_zero_of_settled (by
      unfold svmLegSideEntryK; dsimp only; rw [hU]; have hT : (s'.readU8 (lp + LegOff.active) != 0 && readPubkey s' (lp + LegOff.market) == mktKey && s'.readU8 (lp + LegOff.side) == sideU) = true := by simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨⟨by rw [hSlotAct]; exact hAct, hSlotMkt.trans hMkt⟩, by rw [hSlotSide, hSU]⟩
      dsimp only [lp] at hT hEKPost; rw [hT, congrArg UInt64.toNat hEKPost, hSU]; exact hKU),
     by unfold svmLegSideUnreal; dsimp only; rw [hU]
        have hT : (s.readU8 (lp + LegOff.active) != 0 && readPubkey s (lp + LegOff.market) == mktKey && s.readU8 (lp + LegOff.side) == sideU) = true := by simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨⟨hAct, hMkt⟩, hSU⟩
        dsimp only [lp] at hT; rw [hT]; rfl⟩
  have hOpp0 : ∀ (st : SvmState) (sA sB : UInt8) (k : Nat), (sA == sB) = false → st.readU8 (lp + LegOff.side) = sA → svmLegSideUnreal mktKey sB k fData st slotIdx.toNat = 0 := fun st sA sB k hNe hEq => by
    unfold svmLegSideUnreal; dsimp only; rw [hU, hEq]; simp [hNe]
  have hPrePost : svmLegSideUnreal mktKey SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fData s' slotIdx.toNat + svmLegSideUnreal mktKey SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fData s' slotIdx.toNat - (svmLegSideUnreal mktKey SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fData s slotIdx.toNat + svmLegSideUnreal mktKey SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fData s slotIdx.toNat) = -((rawB : Int) * ((entryK : Int) - (kSide : Int))) := by
    rcases hSide with hSL | hSS
    · obtain ⟨hPost, hPre⟩ := hSlotVals SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat hSL rfl; have hkE : kSide = (s.readU64 (mData + MktOff.kLong)).toNat := by dsimp only [kSide]; rw [hSL]; rfl
      rw [hPost, hPre, hOpp0 s _ _ _ (by decide) hSL, hOpp0 s' _ _ _ (by decide) (hSlotSide.trans hSL), hkE]; omega
    · obtain ⟨hPost, hPre⟩ := hSlotVals SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat hSS rfl; have hkE : kSide = (s.readU64 (mData + MktOff.kShort)).toNat := by dsimp only [kSide]; rw [hSS]; rfl
      rw [hPost, hPre, hOpp0 s _ _ _ (by decide) hSS, hOpp0 s' _ _ _ (by decide) (hSlotSide.trans hSS), hkE]; omega
  have hPoolDelta : svmMktPoolNetInt mData s' ≥ svmMktPoolNetInt mData s + (rawB : Int) * ((entryK : Int) - (kSide : Int)) := by
    have hZ0 : ((0 : Nat) : Int) * D_PNL = 0 := by simp
    unfold settleGainMax at hGainLe; unfold settleLossNat at hP4Int; dsimp only at hGainLe hP4Int
    by_cases hWin : kSide < entryK
    · have hGain0 : gain = 0 := by rw [ite_eq_right_iff.mpr (fun ⟨_, _, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_of_lt hWin)))] at hGainLe; exact Nat.eq_zero_of_le_zero hGainLe
      have hNS := hNoSat; dsimp only [SvmLegNoSatLoss] at hNS; rw [hU] at hNS; have hCeilInt : (rawB : Int) * ((entryK : Int) - kSide) ≤ (mulDivCeilSatNat rawB (entryK - kSide) D_PNL : Int) * D_PNL := by have h := Int.ofNat_le.mpr (mulDivCeilSatNat_exact_of_le rawB (entryK - kSide) (hNS hAct hMkt hSideNeF hRawPos hWin)); rwa [Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (Nat.le_of_lt hWin)] at h
      rw [ite_eq_left_iff.mpr (fun h => absurd (⟨hSideNeF, hRawPos, hWin⟩ : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < rawB ∧ kSide < entryK) h), hGain0, hZ0, Int.sub_zero] at hP4Int; exact Int.le_trans (Int.add_le_add_left hCeilInt _) hP4Int
    · rw [ite_eq_right_iff.mpr (fun ⟨_, _, h⟩ => absurd h hWin), hZ0, Int.add_zero] at hP4Int
      by_cases hGt : entryK < kSide
      · have hGainLe' : gain ≤ mulDivSatNat rawB (kSide - entryK) D_PNL := by rwa [ite_eq_left_iff.mpr (fun h => absurd (⟨hSideNeF, hRawPos, hGt⟩ : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < rawB ∧ entryK < kSide) h)] at hGainLe
        have hGainInt : (rawB : Int) * ((entryK : Int) - kSide) ≤ -((gain : Int) * D_PNL) := by
          have h := Int.ofNat_le.mpr (gap4_win_gain_mul_D_le rawB (kSide - entryK) D_PNL gain (Nat.le_trans hGainLe' (mulDivSatNat_le_mulDiv _ _ _))); rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (Nat.le_of_lt hGt), Int.mul_sub] at h; have hNeg : -((rawB : Int) * ((entryK : Int) - kSide)) = (rawB : Int) * (kSide : Int) - (rawB : Int) * (entryK : Int) := by rw [Int.mul_sub]; omega
          have h2 := Int.neg_le_neg (hNeg ▸ h); rwa [Int.neg_neg] at h2
        exact Int.le_trans (Int.add_le_add_left hGainInt _) (by rw [← Int.sub_eq_add_neg]; exact hP4Int)
      · have hEqK : entryK = kSide := Nat.le_antisymm (Nat.not_lt.mp hWin) (Nat.not_lt.mp hGt)
        rw [ite_eq_right_iff.mpr (fun ⟨_, _, h⟩ => absurd h hGt)] at hGainLe; have hGain0 : gain = 0 := Nat.eq_zero_of_le_zero hGainLe; rw [hGain0, hZ0, Int.sub_zero] at hP4Int; have hZero : (rawB : Int) * ((entryK : Int) - kSide) = 0 := by rw [hEqK]; simp
        rw [hZero, Int.add_zero]; exact hP4Int
  rw [svmPflSideUnreal_update_one (mktKey := mktKey) (side := SIDE_LONG) hIdx (hOth SIDE_LONG _), svmPflSideUnreal_update_one (mktKey := mktKey) (side := SIDE_SHORT) hIdx (hOth SIDE_SHORT _)]; omega

/-- **Kernel 2 (`settleAndRefreshLeg_preserves_svmPnlSolvent`)**. -/
theorem settleAndRefreshLeg_preserves_svmPnlSolvent (dData mData fData slotIdx curSlot sf : UInt64) (allowBankrupt : Bool) (mktKey : Pubkey) (s s' : SvmState) (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56) (hCoh : SvmPflMktCoherent mktKey fData s) (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0) (hMkt : readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktKey)
    (hStPost : s'.readU8 (mData + MktOff.status) = STATUS_ACTIVE) (hNoSat : SvmLegNoSatLoss mktKey mData fData s slotIdx.toNat) (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    memEqOutside s'.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx allowBankrupt)) ∧ StackStep s s' 56 ∧ s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong) ∧ s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort) ∧ s'.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) ∧ s'.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) ∧
    s'.readU64 (mData + MktOff.rawBasisLong) = s.readU64 (mData + MktOff.rawBasisLong) ∧ s'.readU64 (mData + MktOff.rawBasisShort) = s.readU64 (mData + MktOff.rawBasisShort) ∧ s'.readU64 (mData + MktOff.adlLong) = s.readU64 (mData + MktOff.adlLong) ∧ s'.readU64 (mData + MktOff.adlShort) = s.readU64 (mData + MktOff.adlShort) ∧ s'.readU64 (mData + MktOff.activeLegs) = s.readU64 (mData + MktOff.activeLegs) ∧ s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
    (∀ m sd, svmPflSideRaw m sd fData s' = svmPflSideRaw m sd fData s) ∧ (∀ m, SvmPflMktCoherent m fData s → SvmPflMktCoherent m fData s') ∧ (s'.readU8 (lp + LegOff.side) ≠ SIDE_FLAT → 0 < (s'.readU64 (lp + LegOff.rawBasis)).toNat → s'.readU64 (lp + LegOff.entryK) = s'.readU64 (mData + if s'.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) ∧
    svmMktPoolNetInt mData s' + svmPflSideUnreal mktKey SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fData s' + svmPflSideUnreal mktKey SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fData s' ≥
    svmMktPoolNetInt mData s + svmPflSideUnreal mktKey SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fData s + svmPflSideUnreal mktKey SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fData s ∧ SvmLegNoSatLoss mktKey mData fData s' slotIdx.toNat ∧ (SvmMktNoSatLoss mktKey mData fData s → SvmMktNoSatLoss mktKey mData fData s') ∧ OtherPubkeyLegsEq mktKey fData s s' := by
  let lp := Program.legPtrAt fData slotIdx; have hSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf allowBankrupt s s' hd hm hf hIdx hDM hDF hMF hSp hok; have hCapEK := kernel_settleAndRefreshLeg_cap_and_entryK dData mData fData slotIdx curSlot sf allowBankrupt s s' hd hm hf hIdx hDM hDF hMF hSp hok
  have hSide := settleAndRefreshLeg_preserves_svm_side hd hm hf hIdx hDM hDF hMF hSp hok; have hSlot := settleAndRefreshLeg_preserves_slot_fields hd hm hf hIdx hDM hDF hMF hSp hok; rcases hSpec with ⟨hMem, hSt, _, _, _, _, _, _, _, _, hStDisj, hStWd, gain, _, hGainLe, hP4⟩; have hMNotSF : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true ∧ ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true ∧ ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumFronted, size := 8 } = true ∧ ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumRepaid, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true ∧ ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true ∧ ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.buffer, size := 8 } = true ∧ ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumBadDebtPaid, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.status, size := 1 } = true → s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ => hm.memEqOutside_readU64 ho hMem fun x hx hSF => by
    rcases hSF with h | h | h | h | h | h | h | h | h | ⟨_, hB⟩ | hSy
    · exact spanValid_disj_other_acct hm hd ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hm ho (by decide) d1 hx h
    · exact spanValid_field_disj hm ho (by decide) d2 hx h
    · exact spanValid_field_disj hm ho (by decide) d3 hx h
    · exact spanValid_field_disj hm ho (by decide) d4 hx h
    · exact spanValid_disj_other_acct hm hd ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_disj_other_acct hm hd ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hm ho (by decide) d5 hx h
    · exact spanValid_field_disj hm ho (by decide) d6 hx h
    · rcases hB with h | h | h | h
      · exact spanValid_disj_other_acct hm hd ho (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm ho (by decide) d7 hx h
      · exact spanValid_field_disj hm ho (by decide) d8 hx h
      · exact spanValid_field_disj hm ho (by decide) d9 hx h
    · exact not_inSpan_of_spansDisjoint hMF (PflMutableFootprint.subset_pfl hf (syncLegFootprint_sub_pflMut hf hIdx hSy)) (hm.inSpan_sub ho hx)
  have hKL := hMNotSF MktOff.kLong (by decide) (by decide); have hKS := hMNotSF MktOff.kShort (by decide) (by decide); have hStPre : s.readU8 (mData + MktOff.status) = STATUS_ACTIVE := hStDisj.elim (fun h => by rw [← h, hStPost]) (fun ⟨_, _, _, hw⟩ => absurd (hw ▸ hStPost) (by decide)); have hBufEqSf : min sf.toNat (s.readU64 (mData + MktOff.buffer)).toNat = sf.toNat := by
    by_cases hSf0 : sf = 0; rw [hSf0]; simp; have hBufPos : (s'.readU64 (mData + MktOff.buffer)).toNat ≠ 0 := fun h0 => absurd (hStWd hSf0 hStPre h0) (by rw [hStPost]; decide); omega
  have hOthJ := settle_other_slots_eq hd hm hf hIdx hDF hMF hMem; have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat; have hEKPost : s'.readU8 (lp + LegOff.side) ≠ SIDE_FLAT → 0 < (s'.readU64 (lp + LegOff.rawBasis)).toNat →
      s'.readU64 (lp + LegOff.entryK) = s'.readU64 (mData + if s'.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) := fun hS hR => by
    rw [hSlot.2.1] at hS; rw [hSlot.2.2.2] at hR; rw [hCapEK.2.1 hS hR, hSlot.2.1]; exact (kSide_eq_of_long_short hKL hKS).symm
  have hSlack : svmMktPoolNetInt mData s' + svmPflSideUnreal mktKey SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fData s' + svmPflSideUnreal mktKey SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fData s' ≥ svmMktPoolNetInt mData s + svmPflSideUnreal mktKey SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fData s + svmPflSideUnreal mktKey SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fData s := by
    rw [hKL, hKS]; rw [hBufEqSf] at hP4; have hOthUn : ∀ sd k j, j < 8 → j ≠ slotIdx.toNat → svmLegSideUnreal mktKey sd k fData s' j = svmLegSideUnreal mktKey sd k fData s j := fun sd k j hj hne => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hOthJ j hj hne; unfold svmLegSideUnreal; dsimp only; rw [h1, h2, h3, h4, h5]
    have hP4Int : svmMktPoolNetInt mData s' ≥ svmMktPoolNetInt mData s + (settleLossNat mData fData slotIdx s : Int) * D_PNL - (gain : Int) * D_PNL := by
      have hNat : (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat + settleLossNat mData fData slotIdx s ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s'.readU64 (mData + MktOff.realizedPool)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat + gain := by
        unfold settleLossNat; dsimp only; have hDP : (POS_SCALE * K_SCALE).toNat = D_PNL := rfl; rw [hDP] at hP4; omega
      have hMul := Int.ofNat_le.mpr (Nat.mul_le_mul_right D_PNL hNat); simp only [Int.natCast_mul, Int.natCast_add, Int.add_mul] at hMul; unfold svmMktPoolNetInt; rw [Int.add_mul, Int.add_mul]; omega
    rcases hCoh slotIdx.toNat hIdx (by rwa [hU]) (by rwa [hU]) with ⟨hFl, _⟩ | ⟨hSides, hRawPos⟩
    · rw [hU] at hFl; have hGain0 : gain = 0 := by simp [hFl] at hGainLe; omega
      have hLoss0 : settleLossNat mData fData slotIdx s = 0 := by unfold settleLossNat; dsimp only; simp [hFl]
      rw [hGain0, hLoss0] at hP4Int; have hZ : ∀ st : SvmState, st.readU8 (lp + LegOff.side) = SIDE_FLAT → ∀ sd k, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) → svmLegSideUnreal mktKey sd k fData st slotIdx.toNat = 0 := fun st hF sd _ hSd => by
        unfold svmLegSideUnreal; dsimp only; rw [hU, hF]; simp [show (SIDE_FLAT == sd) = false from by rcases hSd with rfl | rfl <;> decide]
      rw [svmPflSideUnreal_update_one hIdx (hOthUn SIDE_LONG _), svmPflSideUnreal_update_one hIdx (hOthUn SIDE_SHORT _), hZ s hFl _ _ (Or.inl rfl), hZ s hFl _ _ (Or.inr rfl), hZ s' (by rw [hSlot.2.1]; exact hFl) _ _ (Or.inl rfl), hZ s' (by rw [hSlot.2.1]; exact hFl) _ _ (Or.inr rfl)]; unfold svmMktPoolNetInt at hP4Int ⊢; simp at hP4Int ⊢; omega
    · rw [hU] at hSides hRawPos; exact settle_side_slack_arith hIdx hAct hMkt hRawPos hSlot.1 hSlot.2.1 hSlot.2.2.1 (hCapEK.2.1 (by rcases hSides with h | h <;> (rw [h]; decide)) hRawPos) hSides hNoSat hGainLe hP4Int hOthUn
  have hNS_slot : SvmLegNoSatLoss mktKey mData fData s' slotIdx.toNat := fun _ _ hS' hR' hK' => by
    dsimp only [lp] at hEKPost; rw [hU] at hS' hR' hK' ⊢; rw [hEKPost hS' hR'] at hK'; exact absurd hK' (Nat.lt_irrefl _)
  exact ⟨hMem, hSt, hKL, hKS, hSide.2.2.1, hSide.2.2.2.1, hSide.1, hSide.2.1, hMNotSF MktOff.adlLong (by decide) (by decide), hMNotSF MktOff.adlShort (by decide) (by decide), hSide.2.2.2.2.1, hSide.2.2.2.2.2.1, hSide.2.2.2.2.2.2.2.1, hSide.2.2.2.2.2.2.2.2.2, hEKPost, hSlack, hNS_slot, svmMktNoSatLoss_of_other_slots_eq hKL hKS hOthJ hNS_slot, otherPubkeyLegsEq_of_slot mktKey fData slotIdx hOthJ (fun _ => hMkt) (Or.inr (Or.inr (hSlot.2.2.1.trans hMkt)))⟩

theorem settleAndRefreshLeg_otherMkt_frame (dData mData fData slotIdx curSlot sf : UInt64) (allowBankrupt : Bool) (mktKey : Pubkey) (s s' : SvmState) (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 56)
    (hNotMkt : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = 0 ∨ readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) ≠ mktKey) (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    (∀ sd, svmPflSideRaw mktKey sd fData s' = svmPflSideRaw mktKey sd fData s) ∧ (∀ sd kSide, svmPflSideUnreal mktKey sd kSide fData s' = svmPflSideUnreal mktKey sd kSide fData s) ∧ (SvmPflMktCoherent mktKey fData s → SvmPflMktCoherent mktKey fData s') ∧
    (∀ mOth : Ptr, MktPtrValid mOth → s'.readU64 (mOth + MktOff.kLong) = s.readU64 (mOth + MktOff.kLong) → s'.readU64 (mOth + MktOff.kShort) = s.readU64 (mOth + MktOff.kShort) → SvmMktNoSatLoss mktKey mOth fData s → SvmMktNoSatLoss mktKey mOth fData s') := by
  have hMem := (kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf allowBankrupt s s' hd hm hf hIdx hDM hDF hMF hSp hok).1; have hSide := settleAndRefreshLeg_preserves_svm_side hd hm hf hIdx hDM hDF hMF hSp hok; have hSlot := settleAndRefreshLeg_preserves_slot_fields hd hm hf hIdx hDM hDF hMF hSp hok; have hOthJ := settle_other_slots_eq hd hm hf hIdx hDF hMF hMem; have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  refine ⟨fun sd => hSide.2.2.2.2.2.2.2.1 mktKey sd, fun sd kSide => svmPflSideUnreal_congr fun j hj => ?_, hSide.2.2.2.2.2.2.2.2.2 mktKey, fun mOth _ hKL hKS hNS j hj => ?_⟩
  · by_cases hjs : j = slotIdx.toNat
    · subst hjs; unfold svmLegSideUnreal; dsimp only; rw [hU]; rcases hNotMkt with h0 | hNe; simp [hSlot.1, h0]
      simp [beq_false_of_ne hNe, beq_false_of_ne (by rw [hSlot.2.2.1]; exact hNe : readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) ≠ mktKey)]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hOthJ j hj hjs; unfold svmLegSideUnreal; dsimp only; rw [h1, h2, h3, h4, h5]
  · by_cases hjs : j = slotIdx.toNat
    · intro hA' hM'; subst hjs; rw [hU] at hA' hM'; rcases hNotMkt with h0 | hNe; exact absurd h0 (by rwa [← hSlot.1]); exact absurd (by rwa [← hSlot.2.2.1] : readPubkey s _ = mktKey) hNe
    · exact leg_noSatLoss_of_eq hKL hKS (hOthJ j hj hjs) (hNS j hj)
private theorem bind_storeU64_ok {α : Type} {p off v : UInt64} {f : Unit → SolanaM α} {r : α} {s s' : SvmState} (h : (storeU64 p off v >>= f) s = .ok r s') : f () (s.writeU64 (p + off) v) = .ok r s' := by rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hw, h⟩; rw [storeU64_ok_iff] at hw; subst s1; exact h
private theorem bind_storeU8_ok {α : Type} {p off : UInt64} {v : UInt8} {f : Unit → SolanaM α} {r : α} {s s' : SvmState} (h : (storeU8 p off v >>= f) s = .ok r s') : f () (s.writeU8 (p + off) v) = .ok r s' := by rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hw, h⟩; rw [storeU8_ok_iff] at hw; subst s1; exact h
private theorem debitLegRaw_preserves_leg_market {mData fData slotIdx rawSub curSlot : UInt64} {s s' : SvmState} (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 40)
    (hok : Program.debitLegRaw mData fData slotIdx rawSub curSlot s = .ok () s') : readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) = readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) := by
  let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hf hIdx; have hHdrV := pfl_hdrValid hf; have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1; have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_Mkt := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1; let W : UInt64 → Prop := fun x => x.toNat < STACK_MEM_HI.toNat ∨ inSpan fData PflOff.headerSize x ∨ inSpan (lp + LegOff.bankruptMark) 1 x ∨
    inSpan (lp + LegOff.postOracle) 1 x ∨ inSpan (lp + LegOff.cachedMm) 8 x ∨ inSpan (lp + LegOff.cachedIm) 8 x ∨ inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x
  have hW64 : ∀ (st1 st2 : SvmState) (p v : UInt64), st2 = st1.writeU64 p v → p.toNat + 8 ≤ 2 ^ 64 → (∀ x, inSpan p 8 x → W x) → memEqOutside st2.mem st1.mem W :=
    fun st1 st2 p v hw hnw hIn x hx => by rw [hw]; exact mem_writeU64_outside_span st1 p x v hnw fun hin => hx (hIn x hin)
  have hW8 : ∀ (st1 st2 : SvmState) (p : UInt64) (v : UInt8), st2 = st1.writeU8 p v → W p → memEqOutside st2.mem st1.mem W :=
    fun st1 st2 p v hw hIn x hx => by rw [hw]; exact mem_writeU8_ne st1 p x v fun hne => hx (hne ▸ hIn)
  have hSyncMkt : ∀ {sa sb : SvmState}, StackRoom sa 40 → Program.syncLegMargins mData fData slotIdx curSlot sa = .ok () sb → readPubkey sb (lp + LegOff.market) = readPubkey sa (lp + LegOff.market) := fun {sa sb} hSpa hSync => by
    have hOutW : memEqOutside sb.mem sa.mem W := by
      unfold Program.syncLegMargins at hSync; have hSync := bind_loadU64_ok hSync; have hSync := bind_loadU64_ok hSync; have hSync := bind_loadU8_ok hSync; have hSync := bind_loadU64_ok hSync; rw [bind_ok_iff] at hSync; rcases hSync with ⟨eff, s1, hEff, hSync⟩; have ⟨hA1, hSt1⟩ := legEffectiveQty_spec mData lp eff sa s1 (hSpa.mono (by omega)) hEff
      have hSp1 := hSt1.room_after (need := 32) hSpa; have hSync := bind_loadU64_ok hSync; have hSync := bind_loadU64_ok hSync; have hSync := bind_loadU64_ok hSync; rw [bind_ok_iff] at hSync; rcases hSync with ⟨newMm0, s2, hMm, hSync⟩; have ⟨_, hA2, hSt2⟩ := computeMarginWithFloor_spec _ _ _ _ newMm0 s1 s2 (hSp1.mono (by omega)) hMm; have hSp2 := hSt2.room_after (need := 16) hSp1; have hSync := bind_loadU64_ok hSync; rw [bind_ok_iff] at hSync; rcases hSync with ⟨newIm0, s3, hIm, hSync⟩
      have ⟨_, hA3, _⟩ := computeMarginWithFloor_spec _ _ _ _ newIm0 s2 s3 hSp2 hIm; have hA03 := (hA1.trans hA2).trans hA3; have hSync := bind_loadU64_ok hSync; have hSync := bind_loadU64_ok hSync; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hSync with ⟨_, _, hSync⟩; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hSync with ⟨_, _, hSync⟩
      rw [bind_ok_iff] at hSync; rcases hSync with ⟨_, s3a, hW1, hSync⟩; rw [storeU64_ok_iff] at hW1; rw [bind_ok_iff] at hSync; rcases hSync with ⟨_, s3b, hW2, hSync⟩; rw [storeU64_ok_iff] at hW2; rw [bind_ok_iff] at hSync; rcases hSync with ⟨_, s3c, hW3, hSync⟩; rw [storeU64_ok_iff] at hW3; rw [bind_ok_iff] at hSync; rcases hSync with ⟨_, s3d, hW4, hSync⟩; rw [storeU64_ok_iff] at hW4
      rw [bind_ok_iff] at hSync; rcases hSync with ⟨_, s3e, hW5, hSync⟩; rw [storeU64_ok_iff] at hW5; rw [bind_ok_iff] at hSync; rcases hSync with ⟨_, s3f, hW6, hSync⟩; rw [storeU8_ok_iff] at hW6; have hSync := bind_loadU64_ok hSync; rw [bind_ok_iff] at hSync; rcases hSync with ⟨_, s4, hW7, hSync⟩; rw [storeU8_ok_iff] at hW7; have h1N : (1 : UInt64).toNat = 1 := rfl; have hM04 : memEqOutside s4.mem sa.mem W := fun x hx =>
        (hW8 s3f s4 _ _ hW7 (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, by dsimp only [lp]; have := (hLpV.off_noWrap (off := LegOff.postOracle) (w := 1) (by decide) (by decide)).2.1; omega⟩)))) x hx).trans ((hW8 s3e s3f _ 0 hW6 (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, by dsimp only [lp]; have := (hLpV.off_noWrap (off := LegOff.bankruptMark) (w := 1) (by decide) (by decide)).2.1; omega⟩))) x hx).trans
        ((hW64 s3d s3e _ _ hW5 (hNW_L LegOff.lastRefreshSlot (by decide)) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) x hx).trans ((hW64 s3c s3d _ _ hW4 (hNW_L LegOff.cachedIm (by decide)) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) x hx).trans ((hW64 s3b s3c _ _ hW3 (hNW_L LegOff.cachedMm (by decide)) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) x hx).trans
        ((hW64 s3a s3b _ _ hW2 (hNW_F PflOff.totalIm (by decide)) (fun _ h => Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))) x hx).trans ((hW64 s3 s3a _ _ hW1 (hNW_F PflOff.totalMm (by decide)) (fun _ h => Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))) x hx).trans (hA03 x fun h => hx (Or.inl h))))))))
      have hSync := bind_loadU64_ok hSync; rcases ite_sol_cases hSync with hGt | hLe
      · have hGt := bind_storeU64_ok hGt; rw [bind_ok_iff] at hGt; rcases hGt with ⟨_, sb1, hSubL, hAddC⟩
        have ⟨hML, _, _⟩ := subU64At_step hf (by decide) hSubL; have ⟨hMC, _, _⟩ := addU64At_step hf (by decide) hAddC; exact fun x hx => (hMC x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))))).trans ((hML x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))))).trans
          ((hW64 s4 _ _ _ rfl (hNW_L LegOff.lockedMm (by decide)) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))) x hx).trans (hM04 x hx)))
      · rcases ite_sol_cases hLe with hLt | hEq
        · have hLt := bind_loadU64_ok hLt; rcases ite_sol_cases hLt with hPos | hZ
          · have hPos := bind_storeU64_ok hPos; rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sb1, hAddL, hStL⟩; rw [storeU64_ok_iff] at hStL; have ⟨hML, _, _⟩ := addU64At_step hf (by decide) hAddL
            exact fun x hx => (hW64 _ _ _ _ hStL (hNW_L LegOff.lockedMm (by decide)) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))) x hx).trans
              ((hML x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))))).trans ((hW64 s4 _ _ _ rfl (hNW_F PflOff.capital (by decide)) (fun _ h => Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))) x hx).trans (hM04 x hx)))
          · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact hM04
        · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, rfl⟩; exact hM04
    exact readPubkey_eq_of_memEqRange hNW_Mkt fun x hx => hOutW x fun hW => by
      have hMktHi : STACK_MEM_HI.toNat ≤ (lp + LegOff.market).toNat := by have := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).1; have h16 : LegOff.market.toNat = 16 := rfl; exact Nat.le_trans hLpV.1 (by rw [this, h16]; omega)
      rcases hW with h | h | h | h | h | h | h | h
      · exact absurd h (by have := hx.1; omega)
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hIdx) (hLpV.inSpan_sub (by decide) hx) h
      all_goals exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx h
  unfold Program.debitLegRaw at hok; have hok := bind_loadU64_ok hok; have hok := bind_storeU64_ok hok; have hM1 : readPubkey (s.writeU64 (lp + LegOff.rawBasis) (s.readU64 (lp + LegOff.rawBasis) - rawSub)) (lp + LegOff.market) = readPubkey s (lp + LegOff.market) :=
    readPubkey_eq_of_memEqRange hNW_Mkt fun x hx => mem_writeU64_outside_span s _ x _ (hNW_L LegOff.rawBasis (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
  rcases ite_sol_cases hok with h0 | hPos
  · have h0 := bind_storeU8_ok h0; rw [bind_ok_iff] at h0; rcases h0 with ⟨_, s2, hSub, hSync⟩; have ⟨hMA, hSpA, _⟩ := subU64At_step hm (by decide) hSub
    have hM2 : readPubkey s2 (lp + LegOff.market) = readPubkey s (lp + LegOff.market) :=
      (readPubkey_eq_of_memEqRange hNW_Mkt fun x hx => hMA x fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)).trans ((readPubkey_eq_of_memEqRange hNW_Mkt fun x hx => mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)).trans hM1)
    exact (hSyncMkt (by unfold StackRoom at hSp ⊢; rw [hSpA]; exact hSp) hSync).trans hM2
  · dsimp only at hPos; exact (hSyncMkt (by unfold StackRoom at hSp ⊢; exact hSp) hPos).trans hM1
private theorem legRaw_other_slots_eq {mData fData slotIdx : UInt64} {s s' : SvmState} (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hMem : memEqOutside s'.mem s.mem (MemStackOr (LegRawFootprint mData fData slotIdx))) : ∀ j < 8, j ≠ slotIdx.toNat → Leg5FieldsEq fData s s' j := fun j hj hne =>
  legSlot_5fields_eq_of_memEqOutside hf hj hMem fun x hx hLR =>
    hLR.elim (fun hm1 => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) hx) (hm.inSpan_sub (by decide) hm1)) (syncLeg_disj_other_slot hf hIdx hj hne hx)
private theorem legRaw_otherPfl_memEq {mData fA fB slotA : UInt64} {s s' : SvmState} (hm : MktPtrValid mData) (hfA : PflPtrValid fA) (hfB : PflPtrValid fB) (hIdxA : slotA.toNat < 8) (hMFB : spansDisjoint mData MktOff.size fB PflOff.size) (hAB : spansDisjoint fA PflOff.size fB PflOff.size) (hMem : memEqOutside s'.mem s.mem (MemStackOr (LegRawFootprint mData fA slotA))) : ∀ x, inSpan fB PflOff.size x → s'.mem x = s.mem x := fun x hx =>
  hMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hfB.1 hx.1; omega)
    fun hLR => hLR.elim (fun ha => not_inSpan_of_spansDisjoint hMFB hx (hm.inSpan_sub (by decide) ha)) (fun hsy => not_inSpan_of_spansDisjoint hAB hx (PflMutableFootprint.subset_pfl hfA (syncLegFootprint_sub_pflMut hfA hIdxA hsy)))
private theorem legRaw_term_pos_of_sum_gt {fData slotIdx : UInt64} {side : UInt8} {mktK : Pubkey} {s s' : SvmState} (hIdx : slotIdx.toNat < 8) (hOthJ : ∀ j < 8, j ≠ slotIdx.toNat → Leg5FieldsEq fData s s' j) (hGt : svmLegSideRaw mktK side fData s slotIdx.toNat + svmPflSum mktK side fData s' > svmPflSum mktK side fData s) : readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) = mktK := by
  have hOthSum : ∀ j < 8, j ≠ slotIdx.toNat → svmLegSideRaw mktK side fData s' j = svmLegSideRaw mktK side fData s j := fun j hj hne => by
    obtain ⟨h1, h2, h3, h4, _⟩ := hOthJ j hj hne; unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4]
  have hSplit : ∀ st : SvmState, svmPflSum mktK side fData st = sumN (fun j => if j = slotIdx.toNat then 0 else svmLegSideRaw mktK side fData st j) 8 + svmLegSideRaw mktK side fData st slotIdx.toNat := fun st => by
    have hUp := sumN_update_at (ProofC_WindDownLiveness.svmLegSideRaw mktK side fData st) 8 slotIdx.toNat 0 hIdx; unfold svmPflSum; rw [Nat.add_zero] at hUp; exact hUp.symm
  have hEqOth : sumN (fun j => if j = slotIdx.toNat then 0 else svmLegSideRaw mktK side fData s' j) 8 = sumN (fun j => if j = slotIdx.toNat then 0 else svmLegSideRaw mktK side fData s j) 8 :=
    sumN_congr _ _ 8 fun j hj => by by_cases hjs : j = slotIdx.toNat <;> simp [hjs, hOthSum j hj]
  have hTermPos : 0 < svmLegSideRaw mktK side fData s' slotIdx.toNat := by have h1 := hSplit s; have h2 := hSplit s'; omega
  have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat; unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw at hTermPos; dsimp only at hTermPos; rw [hU] at hTermPos
  by_cases hC : (s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 && readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) == mktK && s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == side) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hC; exact hC.1.2
  · simp [hC] at hTermPos
private theorem legRaw_unreal_and_post {mData fData slotIdx : UInt64} {side : UInt8} {mktK : Pubkey} {s s' : SvmState} (_hIdx : slotIdx.toNat < 8) (hSd : side = SIDE_LONG ∨ side = SIDE_SHORT) (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0) (hLMkt : readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktK)
    (hKL : s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong)) (hKS : s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort)) (hOthJ : ∀ j < 8, j ≠ slotIdx.toNat → Leg5FieldsEq fData s s' j)
    (hPreSetOr : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∨ (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = side ∧ s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) = s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)))
    (hPostSetOr : s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∨ (s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = side ∧ s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 ∧ readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) = mktK ∧ s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) = s'.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))) :
    svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fData s' = svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fData s ∧ svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fData s' = svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fData s ∧
    SvmLegNoSatLoss mktK mData fData s' slotIdx.toNat ∧ (SvmMktNoSatLoss mktK mData fData s → SvmMktNoSatLoss mktK mData fData s') ∧ OtherPubkeyLegsEq mktK fData s s' := by
  let lp := Program.legPtrAt fData slotIdx; have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat; have hZeroAt : ∀ (st : SvmState) (sd : UInt8), (sd = SIDE_LONG ∨ sd = SIDE_SHORT) →
      (st.readU8 (lp + LegOff.side) = SIDE_FLAT ∨ (st.readU8 (lp + LegOff.side) = side ∧ st.readU8 (lp + LegOff.active) ≠ 0 ∧ readPubkey st (lp + LegOff.market) = mktK ∧ st.readU64 (lp + LegOff.entryK) = st.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))) →
      svmLegSideUnreal mktK sd (st.readU64 (mData + if sd == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat fData st slotIdx.toNat = 0 := fun st sd hS hOr => by
    rcases hOr with hFl | ⟨hTs, hA, hM, hEqK⟩
    · unfold svmLegSideUnreal; dsimp only; rw [hU, hFl]; simp [show (SIDE_FLAT == sd) = false from by rcases hS with rfl | rfl <;> decide]
    · by_cases hEqS : sd = side
      · subst hEqS; apply svmLegSideUnreal_zero_of_settled; unfold svmLegSideEntryK; dsimp only; rw [hU]
        have hT : (st.readU8 (lp + LegOff.active) != 0 && readPubkey st (lp + LegOff.market) == mktK && st.readU8 (lp + LegOff.side) == sd) = true := by simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨⟨hA, hM⟩, hTs⟩
        rw [hT]; dsimp only [lp] at hEqK; exact congrArg UInt64.toNat hEqK
      · unfold svmLegSideUnreal; dsimp only; rw [hU, hTs, beq_false_of_ne (fun h => hEqS h.symm), Bool.and_false]; simp
  have hUnEq : ∀ sd : UInt8, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) → svmPflSideUnreal mktK sd (s'.readU64 (mData + if sd == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat fData s' = svmPflSideUnreal mktK sd (s.readU64 (mData + if sd == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat fData s := fun sd hS => by
    have hPre0 := hZeroAt s sd hS (hPreSetOr.elim Or.inl fun ⟨hTs, hEqK⟩ => Or.inr ⟨hTs, hAct, hLMkt, hEqK⟩); have hPost0 := hZeroAt s' sd hS hPostSetOr; rw [show (s'.readU64 (mData + if sd == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat = (s.readU64 (mData + if sd == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat from by rcases hS with rfl | rfl; exact congrArg UInt64.toNat hKL; exact congrArg UInt64.toNat hKS] at hPost0 ⊢
    apply svmPflSideUnreal_congr; intro j hj; by_cases hjs : j = slotIdx.toNat; subst hjs; rw [hPre0, hPost0]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hOthJ j hj hjs; unfold svmLegSideUnreal; dsimp only; rw [h1, h2, h3, h4, h5]
  have hNS_slot : SvmLegNoSatLoss mktK mData fData s' slotIdx.toNat := fun _ _ hS' _ hK' => by
    rw [hU] at hS' hK'; rcases hPostSetOr with hFl | ⟨hTs, _, _, hEqK⟩; exact absurd hFl hS'
    rw [hTs] at hK'; rw [show (s'.readU64 (lp + LegOff.entryK)).toNat = (s'.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat from congrArg UInt64.toNat hEqK] at hK'; exact absurd hK' (Nat.lt_irrefl _)
  exact ⟨hUnEq SIDE_LONG (Or.inl rfl), hUnEq SIDE_SHORT (Or.inr rfl), hNS_slot, svmMktNoSatLoss_of_other_slots_eq hKL hKS hOthJ hNS_slot, otherPubkeyLegsEq_of_slot mktK fData slotIdx hOthJ (fun _ => hLMkt) (hPostSetOr.elim (fun h => Or.inr (Or.inl h)) (fun ⟨_, _, hM, _⟩ => Or.inr (Or.inr hM)))⟩

/-- **Kernel 3a (`creditLegRaw_preserves_svmPnlUnreal`)**. -/
theorem creditLegRaw_preserves_svmPnlUnreal {mData fData slotIdx : UInt64} {targetSide : UInt8} {rawAdd curSlot : UInt64} {mktK : Pubkey} {s s' : SvmState} (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 40)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0) (hLMkt : readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktK)
    (hTarget : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT) (hPreSide : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∨ s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = targetSide)
    (hAddPos : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat + rawAdd.toNat) (hCoh : ∀ m, SvmPflMktCoherent m fData s)
    (hSettled : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∨ s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) = s.readU64 (mData + if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    (hok : Program.creditLegRaw mData fData slotIdx targetSide rawAdd curSlot s = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx; let oppSide := if targetSide == SIDE_LONG then SIDE_SHORT else SIDE_LONG
    memEqOutside s'.mem s.mem (MemStackOr (LegRawFootprint mData fData slotIdx)) ∧ StackStep s s' 40 ∧ (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true → s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧ svmPflSideRaw mktK targetSide fData s' = svmPflSideRaw mktK targetSide fData s + rawAdd.toNat ∧ svmPflSideRaw mktK oppSide fData s' = svmPflSideRaw mktK oppSide fData s ∧
    svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fData s' = svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fData s ∧ svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fData s' = svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fData s ∧ s'.readU64 (lp + LegOff.entryK) = s'.readU64 (mData + if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort) ∧
    (∀ m, SvmPflMktCoherent m fData s') ∧ SvmLegNoSatLoss mktK mData fData s' slotIdx.toNat ∧ (SvmMktNoSatLoss mktK mData fData s → SvmMktNoSatLoss mktK mData fData s') ∧ OtherPubkeyLegsEq mktK fData s s' := by
  let lp := Program.legPtrAt fData slotIdx; have hSpec := kernel_creditLegRaw_spec mData fData slotIdx targetSide rawAdd curSlot s s' hm hf hIdx hMF hSp hok; obtain ⟨hMem, hSt, hMktU64, hSumTgt, hSumOpp, _, _, hCoh'⟩ := creditLegRaw_svm_side_delta hm hf hIdx hMF hSp hAct hLMkt hTarget hPreSide hAddPos hCoh hok; have hKL := hMktU64 MktOff.kLong (by decide) (by decide); have hKS := hMktU64 MktOff.kShort (by decide) (by decide); have hOthJ := legRaw_other_slots_eq hm hf hIdx hMF hMem
  have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat; have hSide' : s'.readU8 (lp + LegOff.side) = targetSide := by rw [hSpec.2.2.2.1]; rcases hPreSide with h | h <;> simp [h]
  have hEK' : s'.readU64 (lp + LegOff.entryK) = s'.readU64 (mData + if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by
    rw [show s'.readU64 (mData + if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort) = s.readU64 (mData + if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort) from by rcases hTarget with rfl | rfl; exact hKL; exact hKS, hSpec.2.2.2.2.1]; rcases hPreSide with hFl | hTs; simp [hFl]; have hFlNe : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT := by rw [hTs]; rcases hTarget with rfl | rfl <;> decide
    rw [ite_eq_right_iff.mpr fun h => absurd (beq_iff_eq.mp h) hFlNe]; exact hSettled.elim (fun hFl' => absurd (hTs ▸ hFl') (by rcases hTarget with rfl | rfl <;> decide)) id
  have hMkt' : readPubkey s' (lp + LegOff.market) = mktK := by
    apply legRaw_term_pos_of_sum_gt (side := targetSide) hIdx hOthJ; rcases hPreSide with hFl | hTs
    · have hRawZ : (s.readU64 (lp + LegOff.rawBasis)).toNat = 0 := by
        rcases hCoh mktK slotIdx.toNat hIdx (by rwa [hU]) (by rwa [hU]) with ⟨_, hz⟩ | ⟨hBad, _⟩
        · rw [hU] at hz; rw [hz]; rfl
        · rw [hU, hFl] at hBad; exact absurd hBad (by decide)
      have h0 : svmLegSideRaw mktK targetSide fData s slotIdx.toNat = 0 := by
        have hF : (SIDE_FLAT == targetSide) = false := by rcases hTarget with rfl | rfl <;> decide
        unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [hU, hFl]; simp [hF]
      have hSum' : svmPflSum mktK targetSide fData s' = svmPflSum mktK targetSide fData s + rawAdd.toNat := hSumTgt; rw [hRawZ] at hAddPos; omega
    · have hPos : 0 < svmLegSideRaw mktK targetSide fData s slotIdx.toNat := by
        unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [hU]; have hT : (s.readU8 (lp + LegOff.active) != 0 && readPubkey s (lp + LegOff.market) == mktK && s.readU8 (lp + LegOff.side) == targetSide) = true := by simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨⟨hAct, hLMkt⟩, hTs⟩
        rw [hT, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; rcases hCoh mktK slotIdx.toNat hIdx (by rwa [hU]) (by rwa [hU]) with ⟨hBad, _⟩ | ⟨_, hPos⟩
        · rw [hU, hTs] at hBad; exact absurd hBad (by rcases hTarget with rfl | rfl <;> decide)
        · rw [hU] at hPos; exact hPos
      have hSum' : svmPflSum mktK targetSide fData s' = svmPflSum mktK targetSide fData s + rawAdd.toNat := hSumTgt; omega
  have ⟨hUnL, hUnS, hNS_slot, hNS, hOthPub⟩ := legRaw_unreal_and_post hIdx hTarget hAct hLMkt hKL hKS hOthJ
    (hPreSide.elim Or.inl fun hTs => Or.inr ⟨hTs, hSettled.elim (fun hf => absurd (hTs ▸ hf) (by rcases hTarget with rfl | rfl <;> decide)) id⟩) (Or.inr ⟨hSide', by rw [hSpec.2.2.2.2.2.2.1]; exact hAct, hMkt', hEK'⟩)
  exact ⟨hMem, hSt, hMktU64, hSumTgt, hSumOpp, hUnL, hUnS, hEK', hCoh', hNS_slot, hNS, hOthPub⟩

/-- **Kernel 3b (`debitLegRaw_preserves_svmPnlUnreal`)**. -/
theorem debitLegRaw_preserves_svmPnlUnreal {mData fData slotIdx rawSub curSlot : UInt64} {side : UInt8} {mktK : Pubkey} {s s' : SvmState} (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 40)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0) (hLMkt : readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktK) (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT) (hPreSide : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = side)
    (hSubLe : rawSub.toNat ≤ (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat) (hCoh : ∀ m, SvmPflMktCoherent m fData s) (hSettled : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) = s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    (hok : Program.debitLegRaw mData fData slotIdx rawSub curSlot s = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx; let oppSide := if side == SIDE_LONG then SIDE_SHORT else SIDE_LONG
    memEqOutside s'.mem s.mem (MemStackOr (LegRawFootprint mData fData slotIdx)) ∧ StackStep s s' 40 ∧ (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true → s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧ svmPflSideRaw mktK side fData s' + rawSub.toNat = svmPflSideRaw mktK side fData s ∧ svmPflSideRaw mktK oppSide fData s' = svmPflSideRaw mktK oppSide fData s ∧
    svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fData s' = svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fData s ∧ svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fData s' = svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fData s ∧
    (s'.readU8 (lp + LegOff.side) = SIDE_FLAT ∨ s'.readU64 (lp + LegOff.entryK) = s'.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)) ∧ readPubkey s' (lp + LegOff.market) = mktK ∧ (∀ m, SvmPflMktCoherent m fData s') ∧ SvmLegNoSatLoss mktK mData fData s' slotIdx.toNat ∧ (SvmMktNoSatLoss mktK mData fData s → SvmMktNoSatLoss mktK mData fData s') ∧ OtherPubkeyLegsEq mktK fData s s' := by
  let lp := Program.legPtrAt fData slotIdx; have hSpec := kernel_debitLegRaw_spec mData fData slotIdx rawSub curSlot s s' hm hf hIdx hMF hSp hok; obtain ⟨hMem, hSt, hMktU64, hSumSide, hSumOpp, _, _, hCoh'⟩ := debitLegRaw_svm_side_delta hm hf hIdx hMF hSp hAct hLMkt hSide hPreSide hSubLe hCoh hok; have hKL := hMktU64 MktOff.kLong (by decide) (by decide); have hKS := hMktU64 MktOff.kShort (by decide) (by decide); have hOthJ := legRaw_other_slots_eq hm hf hIdx hMF hMem
  have hEK' : s'.readU64 (lp + LegOff.entryK) = s'.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by rw [hSpec.2.2.2.2.1, hSettled]; rcases hSide with rfl | rfl; exact hKL.symm; exact hKS.symm
  have hMkt' : readPubkey s' (lp + LegOff.market) = mktK := (debitLegRaw_preserves_leg_market hm hf hIdx hMF hSp hok).trans hLMkt; have hSideOr : s'.readU8 (lp + LegOff.side) = SIDE_FLAT ∨ (s'.readU8 (lp + LegOff.side) = side ∧ s'.readU8 (lp + LegOff.active) ≠ 0 ∧ readPubkey s' (lp + LegOff.market) = mktK ∧ s'.readU64 (lp + LegOff.entryK) = s'.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)) := by
    rw [hSpec.2.2.2.1]; by_cases hz : (s.readU64 (lp + LegOff.rawBasis) - rawSub == 0) = true
    · left; rw [ite_eq_left_iff.mpr (fun h => absurd hz h)]
    · right; rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]; exact ⟨hPreSide, by rw [hSpec.2.2.2.2.2.2.1]; exact hAct, hMkt', hEK'⟩
  have ⟨hUnL, hUnS, hNS_slot, hNS, hOthPub⟩ := legRaw_unreal_and_post hIdx hSide hAct hLMkt hKL hKS hOthJ (Or.inr ⟨hPreSide, hSettled⟩) hSideOr; exact ⟨hMem, hSt, hMktU64, hSumSide, hSumOpp, hUnL, hUnS, Or.inr hEK', hMkt', hCoh', hNS_slot, hNS, hOthPub⟩
private theorem legRaw_preserves_status {mData fData slotIdx : UInt64} {s s' : SvmState} (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hMem : memEqOutside s'.mem s.mem (MemStackOr (LegRawFootprint mData fData slotIdx))) : s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := hm.memEqOutside_readU8 (by decide) hMem fun hLR => by
  have hIn : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) := ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  exact hLR.elim (spanValid_field_disj hm (by decide) (by decide) (by decide) hIn) (fun hsy => not_inSpan_of_spansDisjoint hMF (PflMutableFootprint.subset_pfl hf (syncLegFootprint_sub_pflMut hf hIdx hsy)) (hm.inSpan_sub (by decide) hIn))
private theorem mkt6Stores_preserves {mData oiL' oiS' rL' rS' adlL' adlS' : Ptr} {s sc sM : SvmState} (hm : MktPtrValid mData) (hAcc : AccMemUnchanged s sc) (hStores : sM = (((((sc.writeU64 (mData + MktOff.oiLong) oiL').writeU64 (mData + MktOff.oiShort) oiS').writeU64 (mData + MktOff.rawBasisLong) rL').writeU64 (mData + MktOff.rawBasisShort) rS').writeU64 (mData + MktOff.adlLong) adlL').writeU64 (mData + MktOff.adlShort) adlS') :
    memEqOutside sM.mem s.mem (MemStackOr fun x => inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨ inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) ∧ sM.stackSp = sc.stackSp ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true ∧ ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true ∧ ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true ∧ ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true ∧ ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      sM.readU64 (mData + o) = s.readU64 (mData + o)) ∧
    sM.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∧ sM.readU64 (mData + MktOff.oiLong) = oiL' ∧ sM.readU64 (mData + MktOff.oiShort) = oiS' ∧ sM.readU64 (mData + MktOff.rawBasisLong) = rL' ∧ sM.readU64 (mData + MktOff.rawBasisShort) = rS' ∧ sM.readU64 (mData + MktOff.adlLong) = adlL' ∧ sM.readU64 (mData + MktOff.adlShort) = adlS' ∧ (∀ fX : Ptr, PflPtrValid fX → spansDisjoint mData MktOff.size fX PflOff.size → ∀ x, inSpan fX PflOff.size x → sM.mem x = s.mem x) := by
  have hNW := fun o ho => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hMem : memEqOutside sM.mem s.mem (MemStackOr fun x => inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨ inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) := fun x hx => by
    rw [hStores, mem_writeU64_outside_span _ _ x _ (hNW MktOff.adlShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))), mem_writeU64_outside_span _ _ x _ (hNW MktOff.adlLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))), mem_writeU64_outside_span _ _ x _ (hNW MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        mem_writeU64_outside_span _ _ x _ (hNW MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))), mem_writeU64_outside_span _ _ x _ (hNW MktOff.oiShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))), mem_writeU64_outside_span _ _ x _ (hNW MktOff.oiLong (by decide)) (fun h => hx (Or.inr (Or.inl h)))]; exact hAcc x (fun hlt => hx (Or.inl hlt))
  subst sM; have hD := fun {st : SvmState} {o1 o2 v2 : UInt64} (hf1 : o1.toNat + 8 ≤ MktOff.size.toNat) (hf2 : o2.toNat + 8 ≤ MktOff.size.toNat) (hdj : ({ off := o1, size := 8 } : FieldSpan).disjoint { off := o2, size := 8 } = true) =>
    readU64_eq_of_memEqRange (hNW o1 hf1) fun x hx => mem_writeU64_outside_span st _ x v2 (hNW o2 hf2) (spanValid_field_disj hm hf1 hf2 hdj hx)
  refine ⟨hMem, rfl, fun o ho ⟨d1, d2, d3, d4, d5, d6⟩ => hm.memEqOutside_readU64 ho hMem fun x hx hr =>
      hr.elim (spanValid_field_disj hm ho (by decide) d1 hx) (fun h => h.elim (spanValid_field_disj hm ho (by decide) d2 hx) (fun h => h.elim (spanValid_field_disj hm ho (by decide) d3 hx) (fun h => h.elim (spanValid_field_disj hm ho (by decide) d4 hx) (fun h => h.elim (spanValid_field_disj hm ho (by decide) d5 hx) (spanValid_field_disj hm ho (by decide) d6 hx))))),
    hm.memEqOutside_readU8 (by decide) hMem fun hr => by have hIn : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) := ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩; rcases hr with h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h,
    by rw [hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same],
    by rw [hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same],
    by rw [hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same],
    by rw [hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same],
    by rw [hD (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same], by rw [SvmState.readU64_writeU64_same],
    fun fX hfX hMFX x hx => hMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hfX.1 hx.1; omega) fun hr => by rcases hr with h | h | h | h | h | h <;> exact not_inSpan_of_spansDisjoint hMFX hx (hm.inSpan_sub (by decide) h)⟩
private theorem optReqMulDivPos {rem adlVal : UInt64} {st s' : SvmState} {rest : SolanaM Unit} (hSp : StackRoom st 8) (hok : (if rem > 0 then do let z ← Math.mulDiv64 rem adlVal ADL_ONE; SolanaM.require (z > 0) PErr.invalidParams; rest else rest) st = .ok () s') : ∃ st', AccMemUnchanged st st' ∧ StackStep st st' 8 ∧ rest st' = .ok () s' := by
  rcases ite_sol_cases hok with h | h
  · rw [bind_ok_iff] at h; rcases h with ⟨z, s1, hm1, ht⟩; have ⟨_, _, _, _, hSt1, hA1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE z st s1 hSp hm1; exact ⟨s1, hA1, hSt1, (bind_require_ok ht).2⟩
  · exact ⟨st, AccMemUnchanged.refl st, StackStep.refl st 8, h⟩

/-- **Kernel 4 (`bilateralReduceCore_preserves_svmPnlSolvent`)**. -/
theorem bilateralReduceCore_preserves_svmPnlSolvent {mData fLData fSData slotL slotS qty redL redS curSlot : UInt64} {reqPos : Bool} {mktK : Pubkey} {s s' : SvmState} (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size) (hSp : StackRoom s 112)
    (hActL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0) (hActS : s.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0) (hMktL : readPubkey s (Program.legPtrAt fLData slotL + LegOff.market) = mktK) (hMktS : readPubkey s (Program.legPtrAt fSData slotS + LegOff.market) = mktK)
    (hSideL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG) (hSideS : s.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT) (hOiEq : (s.readU64 (mData + MktOff.oiLong)).toNat = (s.readU64 (mData + MktOff.oiShort)).toNat)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData s) (hCohS : ∀ m, SvmPflMktCoherent m fSData s) (hSettledL : s.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) = s.readU64 (mData + MktOff.kLong)) (hSettledS : s.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) = s.readU64 (mData + MktOff.kShort))
    (hok : Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot reqPos s = .ok () s') : memEqOutside s'.mem s.mem (MemStackOr (BilateralReduceFootprint mData fLData fSData slotL slotS)) ∧ StackStep s s' 112 ∧
    s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong) ∧ s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort) ∧
    s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∧ s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧ svmMktPoolNetInt mData s' = svmMktPoolNetInt mData s ∧ (s'.readU64 (mData + MktOff.oiLong)).toNat = (s'.readU64 (mData + MktOff.oiShort)).toNat ∧
    (s'.readU64 (mData + MktOff.oiLong)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s'.readU64 (mData + MktOff.oiShort)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisLong)).toNat * (s'.readU64 (mData + MktOff.adlLong)).toNat ≤ (s'.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisShort)).toNat * (s'.readU64 (mData + MktOff.adlShort)).toNat ≤ (s'.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisLong)).toNat + redL.toNat = (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat + redS.toNat = (s.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
    svmPflSideRaw mktK SIDE_LONG fLData s' + redL.toNat = svmPflSideRaw mktK SIDE_LONG fLData s ∧ svmPflSideRaw mktK SIDE_SHORT fLData s' = svmPflSideRaw mktK SIDE_SHORT fLData s ∧
    svmPflSideRaw mktK SIDE_SHORT fSData s' + redS.toNat = svmPflSideRaw mktK SIDE_SHORT fSData s ∧ svmPflSideRaw mktK SIDE_LONG fSData s' = svmPflSideRaw mktK SIDE_LONG fSData s ∧
    svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fLData s' = svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fLData s ∧
    svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fLData s' = svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fLData s ∧
    svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fSData s' = svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fSData s ∧
    svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fSData s' = svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fSData s ∧ readPubkey s' (Program.legPtrAt fLData slotL + LegOff.market) = mktK ∧ readPubkey s' (Program.legPtrAt fSData slotS + LegOff.market) = mktK ∧
    (∀ m, SvmPflMktCoherent m fLData s') ∧ (∀ m, SvmPflMktCoherent m fSData s') ∧ (SvmMktNoSatLoss mktK mData fLData s → SvmMktNoSatLoss mktK mData fLData s') ∧ (SvmMktNoSatLoss mktK mData fSData s → SvmMktNoSatLoss mktK mData fSData s') ∧ OtherPubkeyLegsEq mktK fLData s s' ∧ OtherPubkeyLegsEq mktK fSData s s' := by
  have hPost := kernel_bilateralReduceCore_spec mData fLData fSData slotL slotS qty redL redS curSlot reqPos s s' hm hfL hfS hIdxL hIdxS hMFL hMFS hLS hSp hok; unfold Program.bilateralReduceCore at hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hok := (bind_require_ok hok).2; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := (bind_require_ok hok).2; have ⟨_, hok⟩ := bind_require_ok hok; rw [bind_ok_iff] at hok; rcases hok with ⟨adlL', sa, hDerL, hok⟩; have ⟨_, hAa, hSta⟩ := deriveAdlU64_spec _ _ adlL' s sa (hSp.mono (by omega)) hDerL; rw [bind_ok_iff] at hok; rcases hok with ⟨adlS', sb, hDerS, hok⟩; have hSpa : StackRoom sa 104 := hSta.room_after (need := 104) hSp
  have ⟨_, hAb, hStb⟩ := deriveAdlU64_spec _ _ adlS' sa sb (hSpa.mono (by omega)) hDerS; have hSpb : StackRoom sb 96 := hStb.room_after (need := 96) hSpa; have hOpt : ∃ sc, AccMemUnchanged sb sc ∧ StackStep sb sc 16 ∧
      (do storeU64 mData MktOff.oiLong (s.readU64 (mData + MktOff.oiLong) - qty); storeU64 mData MktOff.oiShort (s.readU64 (mData + MktOff.oiShort) - qty)
          storeU64 mData MktOff.rawBasisLong (s.readU64 (mData + MktOff.rawBasisLong) - redL); storeU64 mData MktOff.rawBasisShort (s.readU64 (mData + MktOff.rawBasisShort) - redS); storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
          Program.debitLegRaw mData fLData slotL redL curSlot; Program.debitLegRaw mData fSData slotS redS curSlot) sc = .ok () s' := by
    cases reqPos
    · exact ⟨sb, AccMemUnchanged.refl sb, StackStep.refl sb 16, hok⟩
    · simp only [↓reduceIte] at hok; obtain ⟨sc1, hA1, hS1, hok⟩ := optReqMulDivPos (hSpb.mono (by omega)) hok; obtain ⟨sc2, hA2, hS2, hok⟩ := optReqMulDivPos ((hS1.room_after (need := 88) hSpb).mono (by omega)) hok; exact ⟨sc2, hA1.trans hA2, hS1.trans hS2, hok⟩
  rcases hOpt with ⟨sc, hAbc, hStbc, hRest⟩; have hSpc : StackRoom sc 80 := ((hSta.trans hStb).trans hStbc).room_after (need := 80) hSp; rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s1, hW1, hRest⟩; rw [storeU64_ok_iff] at hW1; rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s2, hW2, hRest⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s3, hW3, hRest⟩; rw [storeU64_ok_iff] at hW3; rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s4, hW4, hRest⟩; rw [storeU64_ok_iff] at hW4; rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s5, hW5, hRest⟩; rw [storeU64_ok_iff] at hW5; rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sM, hW6, hRest⟩; rw [storeU64_ok_iff] at hW6
  have hStores : sM = (((((sc.writeU64 (mData + MktOff.oiLong) (s.readU64 (mData + MktOff.oiLong) - qty)).writeU64 (mData + MktOff.oiShort) (s.readU64 (mData + MktOff.oiShort) - qty)).writeU64 (mData + MktOff.rawBasisLong) (s.readU64 (mData + MktOff.rawBasisLong) - redL)).writeU64 (mData + MktOff.rawBasisShort) (s.readU64 (mData + MktOff.rawBasisShort) - redS)).writeU64 (mData + MktOff.adlLong) adlL').writeU64 (mData + MktOff.adlShort) adlS' := by rw [hW6, hW5, hW4, hW3, hW2, hW1]
  have ⟨_, _, hM_keep, hStatus_M, _, _, _, _, _, _, hM_pfl⟩ := mkt6Stores_preserves hm ((hAa.trans hAb).trans hAbc) hStores; have hMK_M : sM.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong) ∧ sM.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort) := ⟨hM_keep MktOff.kLong (by decide) (by decide), hM_keep MktOff.kShort (by decide) (by decide)⟩
  have hSpM : StackRoom sM 80 := by unfold StackRoom at hSpc ⊢; rw [hStores]; exact hSpc
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sL, hDebL, hDebS⟩; have hL_M := slot5_of_pflMemEq hfL hIdxL (hM_pfl fLData hfL hMFL); obtain ⟨hMemL, hStL, hMktL64, hRawLL, hRawLS, hUnLL, hUnLS, _, hMktL_L, hCohL', _, hNSL, hOthL⟩ := debitLegRaw_preserves_svmPnlUnreal hm hfL hIdxL hMFL (hSpM.mono (by omega))
    (by rw [hL_M.1]; exact hActL) (hL_M.2.2.1.trans hMktL) (Or.inl rfl) (by rw [hL_M.2.1]; exact hSideL) (by rw [hL_M.2.2.2.1]; exact hPost.redLLeLeg) (pflCoh_of_memEq hfL (hM_pfl fLData hfL hMFL) hCohL)
    (by simp only [beq_self_eq_true, ↓reduceIte]; rw [hL_M.2.2.2.2, hMK_M.1]; exact hSettledL) hDebL
  have hSM_S := legRaw_otherPfl_memEq hm hfL hfS hIdxL hMFS hLS hMemL; have hS_L := slot5_of_pflMemEq hfS hIdxS fun x hx => (hSM_S x hx).trans (hM_pfl fSData hfS hMFS x hx)
  obtain ⟨hMemS, _, hMktS64, hRawSS, hRawSL, hUnSL, hUnSS, _, hMktS_S, hCohS', _, hNSS, hOthS⟩ := debitLegRaw_preserves_svmPnlUnreal hm hfS hIdxS hMFS (hStL.room_after (need := 40) hSpM)
    (by rw [hS_L.1]; exact hActS) (hS_L.2.2.1.trans hMktS) (Or.inr rfl) (by rw [hS_L.2.1]; exact hSideS) (by rw [hS_L.2.2.2.1]; exact hPost.redSLeLeg) (pflCoh_of_memEq hfS hSM_S (pflCoh_of_memEq hfS (hM_pfl fSData hfS hMFS) hCohS))
    (by simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [hS_L.2.2.2.2, hMktL64 MktOff.kShort (by decide) (by decide), hMK_M.2]; exact hSettledS) hDebS
  have hSL_L := legRaw_otherPfl_memEq hm hfS hfL hIdxS hMFL (spansDisjoint_symm hLS) hMemS; have hKL_L := hMktL64 MktOff.kLong (by decide) (by decide); have hKS_L := hMktL64 MktOff.kShort (by decide) (by decide); have hKL_S := hMktS64 MktOff.kLong (by decide) (by decide); have hKS_S := hMktS64 MktOff.kShort (by decide) (by decide); have hAdlP := hPost.adlProRata'; have hMFin := fun (o : UInt64) ho dAct d6 => (hMktS64 o ho dAct).trans ((hMktL64 o ho dAct).trans (hM_keep o ho d6))
  exact ⟨hPost.memOut, hPost.st, hKL_S.trans (hKL_L.trans hMK_M.1), hKS_S.trans (hKS_L.trans hMK_M.2), (legRaw_preserves_status hm hfS hIdxS hMFS hMemS).trans ((legRaw_preserves_status hm hfL hIdxL hMFL hMemL).trans hStatus_M), hMFin MktOff.marketId (by decide) (by decide) (by decide),
    by unfold svmMktPoolNetInt; rw [hMFin MktOff.realizedPool (by decide) (by decide) (by decide), hMFin MktOff.totalPosPnl (by decide) (by decide) (by decide), hMFin MktOff.insFronted (by decide) (by decide) (by decide)],
    by rw [hPost.oiL', hPost.oiS', u64_sub_toNat_noWrap hPost.qtyLeL, u64_sub_toNat_noWrap hPost.qtyLeS, hOiEq],
    hPost.oiLLeR', hPost.oiSLeR', by rw [Nat.mul_comm, Nat.mul_comm _ ADL_ONE.toNat]; exact hAdlP.2.2.2.2.1, by rw [Nat.mul_comm, Nat.mul_comm _ ADL_ONE.toNat]; exact hAdlP.2.2.2.2.2.1,
    by rw [hPost.rMktL', u64_sub_toNat_noWrap hPost.redLLeMkt]; have := hPost.redLLeMkt; omega, by rw [hPost.rMktS', u64_sub_toNat_noWrap hPost.redSLeMkt]; have := hPost.redSLeMkt; omega,
    by rw [svmPflSideRaw_eq_of_mem_eq hfL hSL_L, hRawLL, svmPflSideRaw_eq_of_mem_eq hfL (hM_pfl fLData hfL hMFL)],
    by rw [svmPflSideRaw_eq_of_mem_eq hfL hSL_L, show svmPflSideRaw mktK SIDE_SHORT fLData sL = svmPflSideRaw mktK SIDE_SHORT fLData sM from by simpa only [show (SIDE_LONG == SIDE_LONG) = true from rfl, ↓reduceIte] using hRawLS, svmPflSideRaw_eq_of_mem_eq hfL (hM_pfl fLData hfL hMFL)],
    by rw [hRawSS, svmPflSideRaw_eq_of_mem_eq hfS hSM_S, svmPflSideRaw_eq_of_mem_eq hfS (hM_pfl fSData hfS hMFS)],
    by rw [show svmPflSideRaw mktK SIDE_LONG fSData s' = svmPflSideRaw mktK SIDE_LONG fSData sL from by simpa only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] using hRawSL, svmPflSideRaw_eq_of_mem_eq hfS hSM_S, svmPflSideRaw_eq_of_mem_eq hfS (hM_pfl fSData hfS hMFS)],
    by rw [svmPflSideUnreal_eq_of_mem_eq hfL hSL_L, hKL_S, hUnLL, hMK_M.1, svmPflSideUnreal_eq_of_mem_eq hfL (hM_pfl fLData hfL hMFL)],
    by rw [svmPflSideUnreal_eq_of_mem_eq hfL hSL_L, hKS_S, hUnLS, hMK_M.2, svmPflSideUnreal_eq_of_mem_eq hfL (hM_pfl fLData hfL hMFL)],
    by rw [hUnSL, hKL_L, hMK_M.1, svmPflSideUnreal_eq_of_mem_eq hfS hSM_S, svmPflSideUnreal_eq_of_mem_eq hfS (hM_pfl fSData hfS hMFS)],
    by rw [hUnSS, hKS_L, hMK_M.2, svmPflSideUnreal_eq_of_mem_eq hfS hSM_S, svmPflSideUnreal_eq_of_mem_eq hfS (hM_pfl fSData hfS hMFS)],
    (slot5_of_pflMemEq hfL hIdxL hSL_L).2.2.1.trans hMktL_L, hMktS_S, pflCoh_of_memEq hfL hSL_L hCohL', hCohS', fun hNS => svmMktNoSatLoss_of_slots_eq hKL_S hKS_S (fun _ hj => legSlot5_of_legsMem hfL (fun _ hx => hSL_L _ (hfL.inSpan_sub (by decide) hx)) hj)
      (hNSL (svmMktNoSatLoss_of_slots_eq hMK_M.1 hMK_M.2 (fun _ hj => legSlot5_of_legsMem hfL (fun _ hx => hM_pfl fLData hfL hMFL _ (hfL.inSpan_sub (by decide) hx)) hj) hNS)),
    fun hNS => hNSS (svmMktNoSatLoss_of_slots_eq (hKL_L.trans hMK_M.1) (hKS_L.trans hMK_M.2)
      (fun _ hj => legSlot5_of_legsMem hfS (fun x hx => (hSM_S x (hfS.inSpan_sub (by decide) hx)).trans (hM_pfl fSData hfS hMFS x (hfS.inSpan_sub (by decide) hx))) hj) hNS),
    (OtherPubkeyLegsEq.of_memEqInSpan mktK hfL (hM_pfl fLData hfL hMFL)).trans (hOthL.trans (OtherPubkeyLegsEq.of_memEqInSpan mktK hfL hSL_L)), (OtherPubkeyLegsEq.of_memEqInSpan mktK hfS (fun x hx => (hSM_S x hx).trans (hM_pfl fSData hfS hMFS x hx))).trans hOthS⟩

/-! ===========================================================================
    SECTION 4: KERNEL 5 (`tradeCore` & `tradeNettedCore` P&L SOLVENCY)
    =========================================================================== -/
private structure TradeDisj (dData mData fLData fSData : Ptr) : Prop where
  hd : DexPtrValid dData
  hm : MktPtrValid mData
  hfL : PflPtrValid fLData
  hfS : PflPtrValid fSData
  hDM : spansDisjoint dData DexOff.size mData MktOff.size
  hDFL : spansDisjoint dData DexOff.size fLData PflOff.size
  hDFS : spansDisjoint dData DexOff.size fSData PflOff.size
  hMFL : spansDisjoint mData MktOff.size fLData PflOff.size
  hMFS : spansDisjoint mData MktOff.size fSData PflOff.size
  hLS : spansDisjoint fLData PflOff.size fSData PflOff.size
private theorem TradeDisj.symm_pfl {d m fL fS : Ptr} (t : TradeDisj d m fL fS) : TradeDisj d m fS fL :=
  ⟨t.hd, t.hm, t.hfS, t.hfL, t.hDM, t.hDFS, t.hDFL, t.hMFS, t.hMFL, spansDisjoint_symm t.hLS⟩
private abbrev MktPnlFrame (mData : Ptr) (s s' : SvmState) : Prop :=
  s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∧ s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧ s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong) ∧ s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort) ∧ s'.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) ∧ s'.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) ∧
  s'.readU64 (mData + MktOff.rawBasisLong) = s.readU64 (mData + MktOff.rawBasisLong) ∧ s'.readU64 (mData + MktOff.rawBasisShort) = s.readU64 (mData + MktOff.rawBasisShort) ∧ s'.readU64 (mData + MktOff.adlLong) = s.readU64 (mData + MktOff.adlLong) ∧ s'.readU64 (mData + MktOff.adlShort) = s.readU64 (mData + MktOff.adlShort) ∧ s'.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) ∧ s'.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) ∧
  s'.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted)
private theorem mktPnlFrame_of_memEqOutside {mData : Ptr} {s s' : SvmState} {R : UInt64 → Prop} (hm : MktPtrValid mData) (hMem : memEqOutside s'.mem s.mem (MemStackOr R)) (hNoSt : ¬ R (mData + MktOff.status)) (hNo64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true → ∀ x, inSpan (mData + o) 8 x → ¬ R x) :
    MktPnlFrame mData s s' :=
  have h64 := fun o ho hdj => hm.memEqOutside_readU64 ho hMem (hNo64 o ho hdj)
  ⟨hm.memEqOutside_readU8 (by decide) hMem hNoSt, h64 MktOff.marketId (by decide) (by decide), h64 MktOff.kLong (by decide) (by decide), h64 MktOff.kShort (by decide) (by decide), h64 MktOff.oiLong (by decide) (by decide), h64 MktOff.oiShort (by decide) (by decide), h64 MktOff.rawBasisLong (by decide) (by decide), h64 MktOff.rawBasisShort (by decide) (by decide), h64 MktOff.adlLong (by decide) (by decide),
   h64 MktOff.adlShort (by decide) (by decide), h64 MktOff.realizedPool (by decide) (by decide), h64 MktOff.totalPosPnl (by decide) (by decide), h64 MktOff.insFronted (by decide) (by decide)⟩
private abbrev SideScaleInv (mData : Ptr) (s : SvmState) : Prop :=
  (s.readU64 (mData + MktOff.rawBasisLong)).toNat * (s.readU64 (mData + MktOff.adlLong)).toNat ≤ (s.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat ∧ (s.readU64 (mData + MktOff.rawBasisShort)).toNat * (s.readU64 (mData + MktOff.adlShort)).toNat ≤ (s.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat
private structure TradeCorePnlDelta (mktK : Pubkey) (mData fLData fSData : Ptr) (nStack : Nat) (s s' : SvmState) : Prop where
  st : StackStep s s' nStack
  statusEq : s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status)
  kLongEq : s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong)
  kShortEq : s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort)
  midEq : s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId)
  oiEq : (s.readU64 (mData + MktOff.oiLong)).toNat = (s.readU64 (mData + MktOff.oiShort)).toNat → (s'.readU64 (mData + MktOff.oiLong)).toNat = (s'.readU64 (mData + MktOff.oiShort)).toNat
  oiLLeR' : (s'.readU64 (mData + MktOff.oiLong)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat
  oiSLeR' : (s'.readU64 (mData + MktOff.oiShort)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat
  scale : SideScaleInv mData s → SideScaleInv mData s'
  sumL : (s'.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktK SIDE_LONG fLData s + svmPflSideRaw mktK SIDE_LONG fSData s =
    (s.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktK SIDE_LONG fLData s' + svmPflSideRaw mktK SIDE_LONG fSData s'
  sumS : (s'.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktK SIDE_SHORT fLData s + svmPflSideRaw mktK SIDE_SHORT fSData s =
    (s.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktK SIDE_SHORT fLData s' + svmPflSideRaw mktK SIDE_SHORT fSData s'
  pnlSlack : svmMktPoolNetInt mData s' + svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fLData s' + svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fSData s' +
      svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fLData s' + svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fSData s' ≥
    svmMktPoolNetInt mData s + svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fLData s + svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fSData s +
      svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fLData s + svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fSData s
  cohL : (∀ m, SvmPflMktCoherent m fLData s) → ∀ m, SvmPflMktCoherent m fLData s'
  cohS : (∀ m, SvmPflMktCoherent m fSData s) → ∀ m, SvmPflMktCoherent m fSData s'
  noSatL : SvmMktNoSatLoss mktK mData fLData s → SvmMktNoSatLoss mktK mData fLData s'
  noSatS : SvmMktNoSatLoss mktK mData fSData s → SvmMktNoSatLoss mktK mData fSData s'
  othL : OtherPubkeyLegsEq mktK fLData s s'
  othS : OtherPubkeyLegsEq mktK fSData s s'
private theorem TradeCorePnlDelta.mono {mktK : Pubkey} {mData fLData fSData : Ptr} {n1 n2 : Nat} {s s' : SvmState}
    (h : TradeCorePnlDelta mktK mData fLData fSData n1 s s') (hle : n1 ≤ n2) : TradeCorePnlDelta mktK mData fLData fSData n2 s s' := { h with st := stackStep_mono h.st hle }
private theorem TradeCorePnlDelta.symm_pfl {mktK : Pubkey} {mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState} (h : TradeCorePnlDelta mktK mData fSData fLData n s s') : TradeCorePnlDelta mktK mData fLData fSData n s s' :=
  { st := h.st, statusEq := h.statusEq, kLongEq := h.kLongEq, kShortEq := h.kShortEq, midEq := h.midEq, oiEq := h.oiEq, oiLLeR' := h.oiLLeR', oiSLeR' := h.oiSLeR', scale := h.scale,
    sumL := by have := h.sumL; omega, sumS := by have := h.sumS; omega, pnlSlack := by have := h.pnlSlack; omega, cohL := h.cohS, cohS := h.cohL, noSatL := h.noSatS, noSatS := h.noSatL, othL := h.othS, othS := h.othL }
private theorem TradeCorePnlDelta.trans {mktK : Pubkey} {mData fLData fSData : Ptr} {n1 n2 : Nat} {s s1 s2 : SvmState} (h1 : TradeCorePnlDelta mktK mData fLData fSData n1 s s1) (h2 : TradeCorePnlDelta mktK mData fLData fSData n2 s1 s2) : TradeCorePnlDelta mktK mData fLData fSData (n1 + n2) s s2 :=
  { st := h1.st.trans h2.st, statusEq := h2.statusEq.trans h1.statusEq, kLongEq := h2.kLongEq.trans h1.kLongEq, kShortEq := h2.kShortEq.trans h1.kShortEq, midEq := h2.midEq.trans h1.midEq,
    oiEq := fun h => h2.oiEq (h1.oiEq h), oiLLeR' := h2.oiLLeR', oiSLeR' := h2.oiSLeR', scale := fun h => h2.scale (h1.scale h),
    sumL := by have a := h1.sumL; have b := h2.sumL; omega, sumS := by have a := h1.sumS; have b := h2.sumS; omega, pnlSlack := Int.le_trans h1.pnlSlack h2.pnlSlack,
    cohL := fun h => h2.cohL (h1.cohL h), cohS := fun h => h2.cohS (h1.cohS h), noSatL := fun h => h2.noSatL (h1.noSatL h), noSatS := fun h => h2.noSatS (h1.noSatS h), othL := h1.othL.trans h2.othL, othS := h1.othS.trans h2.othS }
private theorem TradeCorePnlDelta.of_mktAndLegs (mktK : Pubkey) (mData fLData fSData : Ptr) {n : Nat} {s s' : SvmState} (hSt : StackStep s s' n) (hMF : MktPnlFrame mData s s') (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hL : (∀ sd, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) → svmPflSideRaw mktK sd fLData s' = svmPflSideRaw mktK sd fLData s) ∧ (∀ sd k, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) → svmPflSideUnreal mktK sd k fLData s' = svmPflSideUnreal mktK sd k fLData s) ∧
          (∀ m, SvmPflMktCoherent m fLData s → SvmPflMktCoherent m fLData s') ∧ (SvmMktNoSatLoss mktK mData fLData s → SvmMktNoSatLoss mktK mData fLData s') ∧ OtherPubkeyLegsEq mktK fLData s s') (hS : (∀ sd, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) → svmPflSideRaw mktK sd fSData s' = svmPflSideRaw mktK sd fSData s) ∧
          (∀ sd k, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) → svmPflSideUnreal mktK sd k fSData s' = svmPflSideUnreal mktK sd k fSData s) ∧ (∀ m, SvmPflMktCoherent m fSData s → SvmPflMktCoherent m fSData s') ∧ (SvmMktNoSatLoss mktK mData fSData s → SvmMktNoSatLoss mktK mData fSData s') ∧ OtherPubkeyLegsEq mktK fSData s s') :
    TradeCorePnlDelta mktK mData fLData fSData n s s' :=
  have ⟨hStE, hMid, hKL, hKS, hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hPool, hTotP, hFront⟩ := hMF
  { st := hSt, statusEq := hStE, kLongEq := hKL, kShortEq := hKS, midEq := hMid, oiEq := fun h => by rw [hOiL, hOiS]; exact h,
    oiLLeR' := by rw [hOiL, hRL]; exact hOi.1, oiSLeR' := by rw [hOiS, hRS]; exact hOi.2, scale := fun ⟨h1, h2⟩ => ⟨by rw [hRL, hAdlL, hOiL]; exact h1, by rw [hRS, hAdlS, hOiS]; exact h2⟩,
    sumL := by rw [hRL, hL.1 SIDE_LONG (Or.inl rfl), hS.1 SIDE_LONG (Or.inl rfl)], sumS := by rw [hRS, hL.1 SIDE_SHORT (Or.inr rfl), hS.1 SIDE_SHORT (Or.inr rfl)],
    pnlSlack := by unfold svmMktPoolNetInt; rw [hPool, hTotP, hFront, hKL, hKS, hL.2.1 SIDE_LONG _ (Or.inl rfl), hS.2.1 SIDE_LONG _ (Or.inl rfl), hL.2.1 SIDE_SHORT _ (Or.inr rfl), hS.2.1 SIDE_SHORT _ (Or.inr rfl)]; exact Int.le_refl _,
    cohL := fun h m => hL.2.2.1 m (h m), cohS := fun h m => hS.2.2.1 m (h m), noSatL := hL.2.2.2.1, noSatS := hS.2.2.2.1, othL := hL.2.2.2.2, othS := hS.2.2.2.2 }
private theorem TradeCorePnlDelta.of_allSlots (mktK : Pubkey) (mData fLData fSData : Ptr) {n : Nat} {s s' : SvmState} (hSt : StackStep s s' n) (hMF : MktPnlFrame mData s s') (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hL : ∀ j < 8, Leg5FieldsEq fLData s s' j) (hS : ∀ j < 8, Leg5FieldsEq fSData s s' j) : TradeCorePnlDelta mktK mData fLData fSData n s s' :=
  have mkP : ∀ fX, (∀ j < 8, Leg5FieldsEq fX s s' j) → (∀ sd, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) → svmPflSideRaw mktK sd fX s' = svmPflSideRaw mktK sd fX s) ∧ (∀ sd k, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) → svmPflSideUnreal mktK sd k fX s' = svmPflSideUnreal mktK sd k fX s) ∧ (∀ m, SvmPflMktCoherent m fX s → SvmPflMktCoherent m fX s') ∧ (SvmMktNoSatLoss mktK mData fX s → SvmMktNoSatLoss mktK mData fX s') ∧ OtherPubkeyLegsEq mktK fX s s' := fun fX hF =>
    ⟨fun _ _ => sumN_congr _ _ 8 fun j hj => by obtain ⟨h1, h2, h3, h4, _⟩ := hF j hj; unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4], fun _ _ _ => svmPflSideUnreal_congr fun j hj => by obtain ⟨h1, h2, h3, h4, h5⟩ := hF j hj; unfold svmLegSideUnreal; dsimp only; rw [h1, h2, h3, h4, h5], fun _ hC j hj hA hM => by obtain ⟨h1, h2, h3, h4, _⟩ := hF j hj; rw [h2, h4]; exact hC j hj (by rwa [← h1]) (by rwa [← h3]),
     svmMktNoSatLoss_of_slots_eq hMF.2.2.1 hMF.2.2.2.1 hF, otherPubkeyLegsEq_of_allSlots mktK fX hF⟩
  TradeCorePnlDelta.of_mktAndLegs mktK mData fLData fSData hSt hMF hOi (mkP fLData hL) (mkP fSData hS)
private theorem TradeCorePnlDelta.refl (mktK : Pubkey) (mData fLData fSData : Ptr) (n : Nat) (s : SvmState) (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat) : TradeCorePnlDelta mktK mData fLData fSData n s s :=
  TradeCorePnlDelta.of_allSlots mktK mData fLData fSData (StackStep.refl s n) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hOi (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
private theorem TradeCorePnlDelta.of_accMem (mktK : Pubkey) {mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState} (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hAcc : AccMemUnchanged s s') (hSt : StackStep s s' n) (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat) :
    TradeCorePnlDelta mktK mData fLData fSData n s s' :=
  TradeCorePnlDelta.of_allSlots mktK mData fLData fSData hSt (mktPnlFrame_of_memEqOutside hm hAcc.to_memStackOr (fun h => h) (fun _ _ _ _ _ h => h)) hOi (fun _ hj => legSlot_5fields_eq_of_memEqOutside hfL hj hAcc.to_memStackOr (fun _ _ h => h)) (fun _ hj => legSlot_5fields_eq_of_memEqOutside hfS hj hAcc.to_memStackOr (fun _ _ h => h))
private theorem hdrCap_disj_legs {fX : Ptr} (hfX : PflPtrValid fX) {x : UInt64} (hCap : inSpan (fX + PflOff.capital) 8 x) : ¬ inSpan (fX + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x := by
  have hDisjH : spansDisjoint (fX + PflOff.headerSize) (PflOff.size - PflOff.headerSize) fX PflOff.headerSize := by have hL := hfX.off_noWrap (off := PflOff.headerSize) (w := 832) (by decide) (by decide); have : (PflOff.size - PflOff.headerSize).toNat = 832 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; unfold spansDisjoint; rw [hL.1]; right; omega
  exact fun hx => not_inSpan_of_spansDisjoint hDisjH ((pfl_hdrValid hfX).inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hCap) hx
private theorem TradeCorePnlDelta.of_hdrCapFoot (mktK : Pubkey) {mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState} {R : UInt64 → Prop} (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hSt : StackStep s s' n) (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hNotM : ∀ o w : UInt64, o.toNat + w.toNat ≤ MktOff.size.toNat → 0 < w.toNat → ({ off := o, size := w } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true → ∀ x, inSpan (mData + o) w x → ¬ R x)
    (hNotL : ∀ x, inSpan (fLData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → ¬ R x) (hNotS : ∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → ¬ R x)
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat) :
    TradeCorePnlDelta mktK mData fLData fSData n s s' ∧ (∀ x, inSpan (fLData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s'.mem x = s.mem x) ∧ (∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s'.mem x = s.mem x) ∧ (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true → s'.readU64 (mData + o) = s.readU64 (mData + o)) := by
  have hSub := fun {fX} (hfX : PflPtrValid fX) (hN : ∀ x, inSpan (fX + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → ¬ R x) x hx =>
    hMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hfX.1 (hfX.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx).1; omega) (hN x hx)
  have hLL := hSub hfL hNotL; have hSS := hSub hfS hNotS; have hMF := mktPnlFrame_of_memEqOutside hm hMem (hNotM MktOff.status 1 (by decide) (by decide) (by decide) _ ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩) (fun o ho hdj => hNotM o 8 ho (by decide) hdj); exact ⟨TradeCorePnlDelta.of_allSlots mktK mData fLData fSData hSt hMF hOi (fun _ hj => legSlot5_of_legsMem hfL hLL hj) (fun _ hj => legSlot5_of_legsMem hfS hSS hj),
    hLL, hSS, fun o ho hdj => hm.memEqOutside_readU64 ho hMem (hNotM o 8 ho (by decide) hdj)⟩
private theorem im_acc_step (mktK : Pubkey) {mData fLData fSData fX freshCtx curSlot : Ptr} {s s1 : SvmState} (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hfX : PflPtrValid fX) (hSp : StackRoom s 192) (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hIm : Program.requirePortfolioIm fX freshCtx curSlot s = .ok () s1) : AccMemUnchanged s s1 ∧ StackStep s s1 192 ∧ TradeCorePnlDelta mktK mData fLData fSData 192 s s1 :=
  have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fX freshCtx curSlot s s1 hfX hSp hIm
  ⟨hA, hSt, TradeCorePnlDelta.of_accMem mktK hm hfL hfS hA hSt hOi⟩
private theorem slot5_acc {fX slotIdx : Ptr} {s s' : SvmState} (hfX : PflPtrValid fX) (hIdx : slotIdx.toNat < 8) (hAcc : AccMemUnchanged s s') : Slot5Eq fX slotIdx s s' :=
  slot5_of_pflMemEq hfX hIdx fun _ hx => hAcc _ fun hlt => by have := Nat.le_trans hfX.1 hx.1; omega
private theorem im_cond_step (mktK : Pubkey) {mData fLData fSData fX freshCtx curSlot : Ptr} {c : Bool} {s s' : SvmState} (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hfX : PflPtrValid fX) (hSp : StackRoom s 192) (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hIm : (if c = true then Program.requirePortfolioIm fX freshCtx curSlot else pure ()) s = .ok () s') : AccMemUnchanged s s' ∧ StackStep s s' 192 ∧ TradeCorePnlDelta mktK mData fLData fSData 192 s s' := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hIm; rcases hIm with ⟨_, hs'⟩; subst s'; exact ⟨AccMemUnchanged.refl s, StackStep.refl s 192, TradeCorePnlDelta.refl mktK mData fLData fSData 192 s hOi⟩
  · simp only [↓reduceIte] at hIm; exact im_acc_step mktK hm hfL hfS hfX hSp hOi hIm
private theorem tradeCorePnlDelta_of_findOrAllocL (mktK : Pubkey) {mData fLData fSData mktKeyPtr slotL : Ptr} {s s' : SvmState} (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hmNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64) (hDisjMK : spansDisjoint fLData PflOff.size mktKeyPtr 32) (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat) (hok : Program.findOrAllocLegSlot fLData mktKeyPtr (s.readU64 (mData + MktOff.marketId)) s = .ok slotL s') :
    slotL.toNat < 8 ∧ readPubkey s' (Program.legPtrAt fLData slotL + LegOff.market) = readPubkey s mktKeyPtr ∧ s'.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 ∧ (∀ x, inSpan fSData PflOff.size x → s'.mem x = s.mem x) ∧ TradeCorePnlDelta mktK mData fLData fSData 0 s s' := by
  have hSpec := findOrAllocLegSlot_spec fLData mktKeyPtr _ slotL s s' hfL hok; have hProps := findOrAllocLegSlot_leg_props fLData mktKeyPtr _ slotL s s' hfL hok; have hPr := findOrAllocLegSlot_preserves_svm_side hfL hmNW hDisjMK hok; have hIdx := hSpec.1; have hU : UInt64.ofNat slotL.toNat = slotL := UInt64.ofNat_toNat; have hMem : memEqOutside s'.mem s.mem (MemStackOr fun x => inSpan (Program.legPtrAt fLData slotL) PflOff.legStride x) := memEqOutside_weaken hSpec.2.2 fun _ h => Or.inr h
  have hMF := mktPnlFrame_of_memEqOutside hm hMem (fun hl => not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hIdx hl) (hm.inSpan_sub (off := MktOff.status) (w := 1) (by decide) ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩))
    (fun o ho _ x hx hl => not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hIdx hl) (hm.inSpan_sub ho hx))
  have hOthJ : ∀ j < 8, j ≠ slotL.toNat → Leg5FieldsEq fLData s s' j := fun j hj hne => legSlot_5fields_eq_of_memEqOutside hfL hj hMem fun x hx hIn =>
    not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfL (ofNat_lt8 hj) hIdx (fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))) hIn hx
  have hSMem : ∀ x, inSpan fSData PflOff.size x → s'.mem x = s.mem x := fun x hx => hSpec.2.2 x fun hin => not_inSpan_of_spansDisjoint hLS hx (legPtrAt_inSpan_pfl hfL hIdx hin)
  have hUnL : ∀ sd k, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) → svmPflSideUnreal mktK sd k fLData s' = svmPflSideUnreal mktK sd k fLData s := fun sd k hSd => svmPflSideUnreal_congr fun j hj => by
    by_cases hjs : j = slotL.toNat
    · subst hjs; rcases hProps.2.2.2 with rfl | ⟨hA0, hFl, _⟩; rfl; unfold svmLegSideUnreal; dsimp only; rw [hU, hA0, hFl]; simp [show (SIDE_FLAT == sd) = false from by rcases hSd with rfl | rfl <;> decide]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hOthJ j hj hjs; unfold svmLegSideUnreal; dsimp only; rw [h1, h2, h3, h4, h5]
  have hNS_L : SvmMktNoSatLoss mktK mData fLData s → SvmMktNoSatLoss mktK mData fLData s' := fun hNS => by
    rcases hProps.2.2.2 with hEq | ⟨_, hFl, _⟩
    · subst hEq; exact hNS
    · exact svmMktNoSatLoss_of_other_slots_eq hMF.2.2.1 hMF.2.2.2.1 hOthJ (fun _ _ hS' => absurd (by rwa [hU] at hS') (by rw [hFl]; decide)) hNS
  have hOthL : OtherPubkeyLegsEq mktK fLData s s' := hProps.2.2.2.elim (fun hEq => hEq ▸ OtherPubkeyLegsEq.refl mktK fLData _) (fun ⟨hA0, hFl, _⟩ => otherPubkeyLegsEq_of_slot mktK fLData slotL hOthJ (fun hA => absurd hA0 hA) (Or.inr (Or.inl hFl))); have hSAll : ∀ j < 8, Leg5FieldsEq fSData s s' j := fun _ hj => slot5_of_pflMemEq hfS (ofNat_lt8 hj) hSMem
  exact ⟨hIdx, hPr.2.1, hProps.2.1, hSMem, TradeCorePnlDelta.of_mktAndLegs mktK mData fLData fSData (by unfold StackStep; rw [hSpec.2.1]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩) hMF hOi ⟨fun sd _ => hPr.2.2.2.2.1 mktK sd, hUnL, fun m hC => hPr.2.2.2.2.2.2 m hC, hNS_L, hOthL⟩ ⟨fun _ _ => svmPflSideRaw_eq_of_mem_eq hfS hSMem, fun _ _ _ => svmPflSideUnreal_eq_of_mem_eq hfS hSMem,
     fun m hC j hj hA hM => by obtain ⟨h1, h2, h3, h4, _⟩ := hSAll j hj; rw [h2, h4]; exact hC j hj (by rwa [← h1]) (by rwa [← h3]),
     svmMktNoSatLoss_of_slots_eq hMF.2.2.1 hMF.2.2.2.1 hSAll, otherPubkeyLegsEq_of_allSlots mktK fSData hSAll⟩⟩
private theorem tradeCorePnlDelta_of_freeL (mktK : Pubkey) {mData fLData fSData slotL : Ptr} {s s' : SvmState} (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hIdxL : slotL.toNat < 8) (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size) (hPreMkt : s.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 → readPubkey s (Program.legPtrAt fLData slotL + LegOff.market) = mktK)
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat) (hok : Program.freeLegIfEmpty fLData slotL s = .ok () s') : TradeCorePnlDelta mktK mData fLData fSData 0 s s' := by
  have ⟨hM, hSpF, _⟩ := kernel_freeLegIfEmpty_spec fLData slotL s s' hfL hIdxL hok; have hSt := kernel_freeLegIfEmpty_state fLData slotL s s' hfL hIdxL hok; have hP := freeLegIfEmpty_preserves_svm_side hfL hIdxL hok; have hU : UInt64.ofNat slotL.toNat = slotL := UInt64.ofNat_toNat; have hMem : memEqOutside s'.mem s.mem (MemStackOr (FreeLegFootprint fLData slotL)) := memEqOutside_weaken hM fun _ h => Or.inr h
  have hMF := mktPnlFrame_of_memEqOutside hm hMem (fun hf => not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hIdxL hf) (hm.inSpan_sub (off := MktOff.status) (w := 1) (by decide) ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩))
    (fun o ho _ x hx hf => not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hIdxL hf) (hm.inSpan_sub ho hx))
  have hOthJ : ∀ j < 8, j ≠ slotL.toNat → Leg5FieldsEq fLData s s' j := fun j hj hne => legSlot_5fields_eq_of_memEqOutside hfL hj hMem fun x hx hIn =>
    not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfL (ofNat_lt8 hj) hIdxL (fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))) hIn hx
  have hSMem : ∀ x, inSpan fSData PflOff.size x → s'.mem x = s.mem x := fun x hx => hM x fun hin => not_inSpan_of_spansDisjoint hLS hx (legPtrAt_inSpan_pfl hfL hIdxL hin)
  have hSAll : ∀ j < 8, Leg5FieldsEq fSData s s' j := fun _ hj => slot5_of_pflMemEq hfS (ofNat_lt8 hj) hSMem
  have hUnL : ∀ sd k, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) → svmPflSideUnreal mktK sd k fLData s' = svmPflSideUnreal mktK sd k fLData s := fun sd k hSd => svmPflSideUnreal_congr fun j hj => by
    by_cases hjs : j = slotL.toNat
    · subst hjs; rcases hSt with rfl | ⟨hFl, _, hA0⟩; rfl; unfold svmLegSideUnreal; dsimp only; rw [hU, hFl, hA0]; simp [show (SIDE_FLAT == sd) = false from by rcases hSd with rfl | rfl <;> decide]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hOthJ j hj hjs; unfold svmLegSideUnreal; dsimp only; rw [h1, h2, h3, h4, h5]
  have hNS_L : SvmMktNoSatLoss mktK mData fLData s → SvmMktNoSatLoss mktK mData fLData s' := fun hNS => by
    rcases hSt with hEq | ⟨_, _, hA0⟩
    · subst hEq; exact hNS
    · exact svmMktNoSatLoss_of_other_slots_eq hMF.2.2.1 hMF.2.2.2.1 hOthJ (fun hA' => absurd hA0 (by rwa [hU] at hA')) hNS
  have hOthL : OtherPubkeyLegsEq mktK fLData s s' := hSt.elim (fun hEq => hEq ▸ OtherPubkeyLegsEq.refl mktK fLData _) (fun ⟨_, _, hA0⟩ => otherPubkeyLegsEq_of_slot mktK fLData slotL hOthJ hPreMkt (Or.inl hA0)); exact TradeCorePnlDelta.of_mktAndLegs mktK mData fLData fSData (by unfold StackStep; rw [hSpF]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩) hMF hOi
    ⟨fun sd _ => hP.1 mktK sd, hUnL, fun m hC => hP.2.2 m hC, hNS_L, hOthL⟩
    ⟨fun _ _ => svmPflSideRaw_eq_of_mem_eq hfS hSMem, fun _ _ _ => svmPflSideUnreal_eq_of_mem_eq hfS hSMem, fun m hC j hj hA hM => by obtain ⟨h1, h2, h3, h4, _⟩ := hSAll j hj; rw [h2, h4]; exact hC j hj (by rwa [← h1]) (by rwa [← h3]), svmMktNoSatLoss_of_slots_eq hMF.2.2.1 hMF.2.2.2.1 hSAll, otherPubkeyLegsEq_of_allSlots mktK fSData hSAll⟩
private theorem tradeCorePnlDelta_of_spread (mktK : Pubkey) {dData mData fLData fSData fA fB qty execPrice : Ptr} {clampSpread : Bool} {s s' : SvmState} (t : TradeDisj dData mData fLData fSData) (hSwap : (fA = fLData ∧ fB = fSData) ∨ (fA = fSData ∧ fB = fLData)) (hSp : StackRoom s 16)
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat) (hok : Program.applyExecSpread mData fA fB qty execPrice clampSpread s = .ok () s') :
    TradeCorePnlDelta mktK mData fLData fSData 16 s s' ∧ (∀ x, inSpan (fLData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s'.mem x = s.mem x) ∧ (∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s'.mem x = s.mem x) ∧ (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o)) := by
  have hfA : PflPtrValid fA := by rcases hSwap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact t.hfL; exact t.hfS
  have hfB : PflPtrValid fB := by rcases hSwap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact t.hfS; exact t.hfL
  have hAB : spansDisjoint fA PflOff.size fB PflOff.size := by rcases hSwap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact t.hLS; exact spansDisjoint_symm t.hLS
  have ⟨hM, hSt, _⟩ := kernel_applyExecSpread_spec mData fA fB qty execPrice clampSpread s s' hfA hfB hAB hSp hok; have hInM : ∀ {fX} (hfX : PflPtrValid fX) {x}, inSpan (fX + PflOff.capital) 8 x → inSpan fX PflOff.size x := fun hfX x hx => hfX.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hx
  have hNotM : ∀ {x}, inSpan mData MktOff.size x → ¬ ApplySpreadFootprint fA fB x := fun hx ha =>
    hSwap.elim (fun ⟨eA, eB⟩ => ha.elim (fun h => not_inSpan_of_spansDisjoint t.hMFL (hInM t.hfL (eA ▸ h)) hx) (fun h => not_inSpan_of_spansDisjoint t.hMFS (hInM t.hfS (eB ▸ h)) hx)) (fun ⟨eA, eB⟩ => ha.elim (fun h => not_inSpan_of_spansDisjoint t.hMFS (hInM t.hfS (eA ▸ h)) hx) (fun h => not_inSpan_of_spansDisjoint t.hMFL (hInM t.hfL (eB ▸ h)) hx))
  have hNotLegs : ∀ {fX} (hfX : PflPtrValid fX), (fX = fLData ∨ fX = fSData) → ∀ x, inSpan (fX + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → ¬ ApplySpreadFootprint fA fB x := fun hfX hRel x hx ha =>
    have hLegSub := hfX.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx
    hRel.elim (fun eX => hSwap.elim (fun ⟨eA, eB⟩ => ha.elim (fun h => hdrCap_disj_legs t.hfL (eA ▸ h) (eX ▸ hx)) (fun h => not_inSpan_of_spansDisjoint t.hLS (hInM t.hfS (eB ▸ h)) (eX ▸ hLegSub))) (fun ⟨eA, eB⟩ => ha.elim (fun h => not_inSpan_of_spansDisjoint t.hLS (hInM t.hfS (eA ▸ h)) (eX ▸ hLegSub)) (fun h => hdrCap_disj_legs t.hfL (eB ▸ h) (eX ▸ hx))))
      (fun eX => hSwap.elim (fun ⟨eA, eB⟩ => ha.elim (fun h => not_inSpan_of_spansDisjoint t.hLS (eX ▸ hLegSub) (hInM t.hfL (eA ▸ h))) (fun h => hdrCap_disj_legs t.hfS (eB ▸ h) (eX ▸ hx))) (fun ⟨eA, eB⟩ => ha.elim (fun h => hdrCap_disj_legs t.hfS (eA ▸ h) (eX ▸ hx)) (fun h => not_inSpan_of_spansDisjoint t.hLS (eX ▸ hLegSub) (hInM t.hfL (eB ▸ h)))))
  have ⟨hD, hLL, hSS, _⟩ := TradeCorePnlDelta.of_hdrCapFoot mktK t.hm t.hfL t.hfS hSt hM (fun _ _ ho _ _ x hx => hNotM (t.hm.inSpan_sub ho hx)) (hNotLegs t.hfL (Or.inl rfl)) (hNotLegs t.hfS (Or.inr rfl)) hOi; exact ⟨hD, hLL, hSS, fun o ho => t.hm.memEqOutside_readU64 ho hM fun x hx => hNotM (t.hm.inSpan_sub ho hx)⟩
private abbrev FeeFootprint (dData mData fLData fSData : Ptr) (x : UInt64) : Prop :=
  inSpan (fLData + PflOff.capital) 8 x ∨ inSpan (fSData + PflOff.capital) 8 x ∨ CreditTradeFeeFootprint dData mData x
private theorem tradeCorePnlDelta_of_feeMem (mktK : Pubkey) {dData mData fLData fSData : Ptr} {s s' : SvmState} (t : TradeDisj dData mData fLData fSData) (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat) (hMem : memEqOutside s'.mem s.mem (MemStackOr (FeeFootprint dData mData fLData fSData))) (hSpEq : s'.stackSp = s.stackSp) :
    TradeCorePnlDelta mktK mData fLData fSData 0 s s' ∧ (∀ x, inSpan (fLData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s'.mem x = s.mem x) ∧ (∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s'.mem x = s.mem x) ∧ (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true → s'.readU64 (mData + o) = s.readU64 (mData + o)) := by
  have hNotM : ∀ o w : UInt64, o.toNat + w.toNat ≤ MktOff.size.toNat → 0 < w.toNat → ({ off := o, size := w } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true → ∀ x, inSpan (mData + o) w x → ¬ FeeFootprint dData mData fLData fSData x := fun o w ho _ hdj x hx r => by
    have hxm := t.hm.inSpan_sub ho hx; exact r.elim (fun h => not_inSpan_of_spansDisjoint t.hMFL (t.hfL.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) h) hxm)
      (fun h => h.elim (fun h => not_inSpan_of_spansDisjoint t.hMFS (t.hfS.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) h) hxm) (fun h => h.elim (fun h => not_inSpan_of_spansDisjoint t.hDM hxm (t.hd.inSpan_sub (off := DexOff.totalCapital) (w := 8) (by decide) h)) (fun h => h.elim (fun h => not_inSpan_of_spansDisjoint t.hDM hxm (t.hd.inSpan_sub (off := DexOff.totalRewards) (w := 8) (by decide) h)) (spanValid_field_disj t.hm ho (by decide) hdj hx))))
  have hNotP : ∀ {fX} (hfX : PflPtrValid fX), spansDisjoint dData DexOff.size fX PflOff.size → (fX = fLData ∨ fX = fSData) → ∀ x, inSpan (fX + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → ¬ FeeFootprint dData mData fLData fSData x := fun hfX hDF hRel x hx r => by
    have hxf := hfX.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx; exact r.elim (fun h => hRel.elim (fun e => hdrCap_disj_legs t.hfL h (e ▸ hx)) (fun e => not_inSpan_of_spansDisjoint t.hLS (e ▸ hxf) (t.hfL.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) h)))
      (fun h => h.elim (fun h => hRel.elim (fun e => not_inSpan_of_spansDisjoint t.hLS (t.hfS.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) h) (e ▸ hxf)) (fun e => hdrCap_disj_legs t.hfS h (e ▸ hx))) (fun h => h.elim (fun h => not_inSpan_of_spansDisjoint hDF hxf (t.hd.inSpan_sub (off := DexOff.totalCapital) (w := 8) (by decide) h)) (fun h => h.elim (fun h => not_inSpan_of_spansDisjoint hDF hxf (t.hd.inSpan_sub (off := DexOff.totalRewards) (w := 8) (by decide) h))
            (fun h => hRel.elim (fun e => not_inSpan_of_spansDisjoint t.hMFL (e ▸ hxf) (t.hm.inSpan_sub (off := MktOff.rewardAccrued) (w := 8) (by decide) h)) (fun e => not_inSpan_of_spansDisjoint t.hMFS (e ▸ hxf) (t.hm.inSpan_sub (off := MktOff.rewardAccrued) (w := 8) (by decide) h))))))
  exact TradeCorePnlDelta.of_hdrCapFoot mktK t.hm t.hfL t.hfS (by unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩) hMem hNotM (hNotP t.hfL t.hDFL (Or.inl rfl)) (hNotP t.hfS t.hDFS (Or.inr rfl)) hOi
private theorem pnl_add_frame {p p' uL uL' uS uS' vL vS : Int} (h : p' + uL' + uS' ≥ p + uL + uS) : p' + uL' + vL + uS' + vS ≥ p + uL + vL + uS + vS := by omega
private theorem tradeCorePnlDelta_of_settleL (mktK : Pubkey) {dData mData fLData fSData slotL curSlot sfL : Ptr} {s s' : SvmState} (t : TradeDisj dData mData fLData fSData) (hIdxL : slotL.toNat < 8) (hSp : StackRoom s 56) (hStPre : s.readU8 (mData + MktOff.status) = STATUS_ACTIVE) (hActL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0) (hMktL : readPubkey s (Program.legPtrAt fLData slotL + LegOff.market) = mktK)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData s) (hNSL : SvmMktNoSatLoss mktK mData fLData s) (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hok : Program.settleAndRefreshLeg dData mData fLData slotL curSlot false s = .ok sfL s') : TradeCorePnlDelta mktK mData fLData fSData 56 s s' ∧ (∀ x, inSpan fSData PflOff.size x → s'.mem x = s.mem x) ∧ s'.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = s.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ∧ s'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = s.readU8 (Program.legPtrAt fLData slotL + LegOff.side) ∧
    readPubkey s' (Program.legPtrAt fLData slotL + LegOff.market) = readPubkey s (Program.legPtrAt fLData slotL + LegOff.market) ∧ (s'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) ≠ SIDE_FLAT → 0 < (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat → s'.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) = s'.readU64 (mData + if s'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) := by
  have hK := kernel_settleAndRefreshLeg_spec dData mData fLData slotL curSlot sfL false s s' t.hd t.hm t.hfL hIdxL t.hDM t.hDFL t.hMFL hSp hok; have hStEq : s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := hK.2.2.2.2.2.2.2.2.2.2.1.elim id fun ⟨hNe, _⟩ => absurd (hK.2.2.2.2.2.2.2.2.2.1 rfl) hNe
  have hSlot := settleAndRefreshLeg_preserves_slot_fields t.hd t.hm t.hfL hIdxL t.hDM t.hDFL t.hMFL hSp hok; have hSide := settleAndRefreshLeg_preserves_svm_side t.hd t.hm t.hfL hIdxL t.hDM t.hDFL t.hMFL hSp hok; have hSMem := hSide.2.2.2.2.2.2.1 fSData t.hfS t.hLS t.hDFS t.hMFS; obtain ⟨_, hSt, hKL, hKS, hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, _, hMid, hRawL, _, hEKPost, hSlackL, _, hNSL', hOthL⟩ :=
    settleAndRefreshLeg_preserves_svmPnlSolvent dData mData fLData slotL curSlot sfL false mktK s s' t.hd t.hm t.hfL hIdxL t.hDM t.hDFL t.hMFL hSp (hCohL mktK) hActL hMktL (hStEq.trans hStPre) (hNSL slotL.toNat hIdxL) hok
  have hUnSL : svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fSData s' = svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fSData s := by rw [hKL]; exact svmPflSideUnreal_eq_of_mem_eq t.hfS hSMem
  have hUnSS : svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fSData s' = svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fSData s := by rw [hKS]; exact svmPflSideUnreal_eq_of_mem_eq t.hfS hSMem
  have hSAll : ∀ j < 8, Leg5FieldsEq fSData s s' j := fun _ hj => slot5_of_pflMemEq t.hfS (ofNat_lt8 hj) hSMem
  have hD : TradeCorePnlDelta mktK mData fLData fSData 56 s s' :=
    { st := hSt, statusEq := hStEq, kLongEq := hKL, kShortEq := hKS, midEq := hMid,
      oiEq := fun h => by rw [hOiL, hOiS]; exact h,
      oiLLeR' := by rw [hOiL, hRL]; exact hOi.1,
      oiSLeR' := by rw [hOiS, hRS]; exact hOi.2,
      scale := fun ⟨h1, h2⟩ => ⟨by rw [hRL, hAdlL, hOiL]; exact h1, by rw [hRS, hAdlS, hOiS]; exact h2⟩,
      sumL := by rw [hRL, hRawL mktK SIDE_LONG, svmPflSideRaw_eq_of_mem_eq t.hfS hSMem],
      sumS := by rw [hRS, hRawL mktK SIDE_SHORT, svmPflSideRaw_eq_of_mem_eq t.hfS hSMem],
      pnlSlack := by rw [hUnSL, hUnSS]; exact pnl_add_frame hSlackL,
      cohL := fun h m => hSide.2.2.2.2.2.2.2.2.2 m (h m),
      cohS := fun h m j hj hAj hMj => by obtain ⟨h1, h2, h3, h4, _⟩ := hSAll j hj; rw [h2, h4]; exact h m j hj (by rwa [← h1]) (by rwa [← h3]),
      noSatL := hNSL', noSatS := svmMktNoSatLoss_of_slots_eq hKL hKS hSAll, othL := hOthL, othS := otherPubkeyLegsEq_of_allSlots mktK fSData hSAll }
  exact ⟨hD, hSMem, hSlot.1, hSlot.2.1, hSlot.2.2.1, hEKPost⟩
private theorem debit_mid_credit_pnl_delta (mktK : Pubkey) {mData fLData fSData slotSell slotBuy rawXfer curSlot : Ptr} {targetSide : UInt8} {nMid : Nat} {s5 s6 s9 s10 : SvmState} (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hIdxSell : slotSell.toNat < 8) (hIdxBuy : slotBuy.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size) (hSp5 : StackRoom s5 528) (hSp9 : StackRoom s9 456) (hTgt : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hActSell : s5.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0) (hMktSell : readPubkey s5 (Program.legPtrAt fLData slotSell + LegOff.market) = mktK)
    (hSideSell : s5.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide) (hRawSell : rawXfer.toNat ≤ (s5.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)).toNat)
    (hSetSell : s5.readU64 (Program.legPtrAt fLData slotSell + LegOff.entryK) = s5.readU64 (mData + if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    (hActBuy : s5.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ≠ 0) (hMktBuy : readPubkey s5 (Program.legPtrAt fSData slotBuy + LegOff.market) = mktK)
    (hPreSideBuy : s5.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = SIDE_FLAT ∨ s5.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide)
    (hSetBuy : s5.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = SIDE_FLAT ∨ s5.readU64 (Program.legPtrAt fSData slotBuy + LegOff.entryK) = s5.readU64 (mData + if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    (hRawXferPos : 0 < rawXfer.toNat) (hCohL5 : ∀ m, SvmPflMktCoherent m fLData s5) (hCohS5 : ∀ m, SvmPflMktCoherent m fSData s5) (hDeb : Program.debitLegRaw mData fLData slotSell rawXfer curSlot s5 = .ok () s6) (hMid : TradeCorePnlDelta mktK mData fLData fSData nMid s6 s9)
    (hMidRL : s9.readU64 (mData + MktOff.rawBasisLong) = s6.readU64 (mData + MktOff.rawBasisLong)) (hMidRS : s9.readU64 (mData + MktOff.rawBasisShort) = s6.readU64 (mData + MktOff.rawBasisShort))
    (hMidS : ∀ x, inSpan (Program.legPtrAt fSData slotBuy) PflOff.legStride x → s9.mem x = s6.mem x) (hCr : Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot s9 = .ok () s10) : TradeCorePnlDelta mktK mData fLData fSData (40 + nMid + 40) s5 s10 := by
  obtain ⟨hDebMem, hSt56, hDebMkt, hDebSumTgt, hDebSumOpp, hDebUnL, hDebUnS, _, _, hDebCohL, _, hDebNSL, hDebOthL⟩ :=
    debitLegRaw_preserves_svmPnlUnreal hm hfL hIdxSell hMFL (hSp5.mono (by omega)) hActSell hMktSell hTgt hSideSell hRawSell hCohL5 hSetSell hDeb
  have hS6_S := legRaw_otherPfl_memEq hm hfL hfS hIdxSell hMFS hLS hDebMem; have hR95 := slot5_of_memEq hfS hIdxBuy fun x hx => (hMidS x hx).trans (hS6_S x (legPtrAt_inSpan_pfl hfS hIdxBuy hx))
  have hKL56 := hDebMkt MktOff.kLong (by decide) (by decide); have hKS56 := hDebMkt MktOff.kShort (by decide) (by decide); have hKL95 := hMid.kLongEq.trans hKL56; have hKS95 := hMid.kShortEq.trans hKS56; obtain ⟨hCrMem, hSt910, hCrMkt, hCrSumTgt, hCrSumOpp, hCrUnL, hCrUnS, _, hCrCohS, _, hCrNSS, hCrOthS⟩ :=
    creditLegRaw_preserves_svmPnlUnreal hm hfS hIdxBuy hMFS (hSp9.mono (by omega)) (by rw [hR95.1]; exact hActBuy) (hR95.2.2.1.trans hMktBuy) hTgt (by rw [hR95.2.1]; exact hPreSideBuy) (by omega) (hMid.cohS (pflCoh_of_memEq hfS hS6_S hCohS5)) (by rcases hSetBuy with hFl | hEqK; exact Or.inl (by rw [hR95.2.1]; exact hFl); right; rw [hR95.2.2.2.2, hEqK]; rcases hTgt with rfl | rfl; exact hKL95.symm; exact hKS95.symm) hCr
  have hS10_L := legRaw_otherPfl_memEq hm hfS hfL hIdxBuy hMFL (spansDisjoint_symm hLS) hCrMem; have hKL910 := hCrMkt MktOff.kLong (by decide) (by decide); have hKS910 := hCrMkt MktOff.kShort (by decide) (by decide); have hPool56 : svmMktPoolNetInt mData s6 = svmMktPoolNetInt mData s5 := by unfold svmMktPoolNetInt; rw [hDebMkt MktOff.realizedPool (by decide) (by decide), hDebMkt MktOff.totalPosPnl (by decide) (by decide), hDebMkt MktOff.insFronted (by decide) (by decide)]
  have hPool910 : svmMktPoolNetInt mData s10 = svmMktPoolNetInt mData s9 := by unfold svmMktPoolNetInt; rw [hCrMkt MktOff.realizedPool (by decide) (by decide), hCrMkt MktOff.totalPosPnl (by decide) (by decide), hCrMkt MktOff.insFronted (by decide) (by decide)]
  have hRL910 := hCrMkt MktOff.rawBasisLong (by decide) (by decide); have hRS910 := hCrMkt MktOff.rawBasisShort (by decide) (by decide); have hRL56 := hDebMkt MktOff.rawBasisLong (by decide) (by decide); have hRS56 := hDebMkt MktOff.rawBasisShort (by decide) (by decide); have hMidSumL := hMid.sumL; have hMidSumS := hMid.sumS; have hSAll6 : ∀ j < 8, Leg5FieldsEq fSData s5 s6 j := fun _ hj => slot5_of_pflMemEq hfS (ofNat_lt8 hj) hS6_S
  have hLAll10 : ∀ j < 8, Leg5FieldsEq fLData s9 s10 j := fun _ hj => slot5_of_pflMemEq hfL (ofNat_lt8 hj) hS10_L
  exact
    { st := (hSt56.trans hMid.st).trans hSt910, statusEq := (legRaw_preserves_status hm hfS hIdxBuy hMFS hCrMem).trans (hMid.statusEq.trans (legRaw_preserves_status hm hfL hIdxSell hMFL hDebMem)),
      kLongEq := hKL910.trans (hMid.kLongEq.trans hKL56), kShortEq := hKS910.trans (hMid.kShortEq.trans hKS56), midEq := (hCrMkt _ (by decide) (by decide)).trans (hMid.midEq.trans (hDebMkt _ (by decide) (by decide))),
      oiEq := fun h => by rw [hCrMkt MktOff.oiLong (by decide) (by decide), hCrMkt MktOff.oiShort (by decide) (by decide)]; apply hMid.oiEq; rw [hDebMkt MktOff.oiLong (by decide) (by decide), hDebMkt MktOff.oiShort (by decide) (by decide)]; exact h,
      oiLLeR' := by rw [hCrMkt MktOff.oiLong (by decide) (by decide), hRL910]; exact hMid.oiLLeR', oiSLeR' := by rw [hCrMkt MktOff.oiShort (by decide) (by decide), hRS910]; exact hMid.oiSLeR',
      scale := fun ⟨h1, h2⟩ =>
        have hm' := hMid.scale ⟨by rw [hRL56, hDebMkt MktOff.adlLong (by decide) (by decide), hDebMkt MktOff.oiLong (by decide) (by decide)]; exact h1,
          by rw [hRS56, hDebMkt MktOff.adlShort (by decide) (by decide), hDebMkt MktOff.oiShort (by decide) (by decide)]; exact h2⟩
        ⟨by rw [hRL910, hCrMkt MktOff.adlLong (by decide) (by decide), hCrMkt MktOff.oiLong (by decide) (by decide)]; exact hm'.1,
         by rw [hRS910, hCrMkt MktOff.adlShort (by decide) (by decide), hCrMkt MktOff.oiShort (by decide) (by decide)]; exact hm'.2⟩,
      sumL := by have hSL := svmPflSideRaw_eq_of_mem_eq (mktKey := mktK) (side := SIDE_LONG) hfL hS10_L; have hSS := svmPflSideRaw_eq_of_mem_eq (mktKey := mktK) (side := SIDE_LONG) hfS hS6_S
                 rcases hTgt with rfl | rfl
                 · rw [hRL910, hMidRL, ← hRL56]; rw [hMidRL] at hMidSumL; omega
                 · simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hDebSumOpp hCrSumOpp; rw [hRL910, hMidRL, ← hRL56]; rw [hMidRL] at hMidSumL; omega,
      sumS := by have hSL := svmPflSideRaw_eq_of_mem_eq (mktKey := mktK) (side := SIDE_SHORT) hfL hS10_L; have hSS := svmPflSideRaw_eq_of_mem_eq (mktKey := mktK) (side := SIDE_SHORT) hfS hS6_S
                 rcases hTgt with rfl | rfl
                 · simp only [beq_self_eq_true, ↓reduceIte] at hDebSumOpp hCrSumOpp; rw [hRS910, hMidRS, ← hRS56]; rw [hMidRS] at hMidSumS; omega
                 · rw [hRS910, hMidRS, ← hRS56]; rw [hMidRS] at hMidSumS; omega,
      pnlSlack := by
        have h1 := hMid.pnlSlack; have hUnSL6 := svmPflSideUnreal_eq_of_mem_eq hfS hS6_S (mktKey := mktK) (side := SIDE_LONG) (kSide := (s5.readU64 (mData + MktOff.kLong)).toNat)
        have hUnSS6 := svmPflSideUnreal_eq_of_mem_eq hfS hS6_S (mktKey := mktK) (side := SIDE_SHORT) (kSide := (s5.readU64 (mData + MktOff.kShort)).toNat)
        have hUnLL10 := svmPflSideUnreal_eq_of_mem_eq hfL hS10_L (mktKey := mktK) (side := SIDE_LONG) (kSide := (s9.readU64 (mData + MktOff.kLong)).toNat)
        have hUnLS10 := svmPflSideUnreal_eq_of_mem_eq hfL hS10_L (mktKey := mktK) (side := SIDE_SHORT) (kSide := (s9.readU64 (mData + MktOff.kShort)).toNat)
        rw [hPool56, hDebUnL, hDebUnS, hKL56, hKS56, hUnSL6, hUnSS6] at h1; rw [hPool910, hCrUnL, hCrUnS, hKL910, hKS910, hUnLL10, hUnLS10]; exact h1,
      cohL := fun _ m j hj hAj hMj => by obtain ⟨h1, h2, h3, h4, _⟩ := hLAll10 j hj; rw [h2, h4]; exact hMid.cohL hDebCohL m j hj (by rwa [← h1]) (by rwa [← h3]),
      cohS := fun _ => hCrCohS, noSatL := fun h => svmMktNoSatLoss_of_slots_eq hKL910 hKS910 hLAll10 (hMid.noSatL (hDebNSL h)), noSatS := fun h => hCrNSS (hMid.noSatS (svmMktNoSatLoss_of_slots_eq hKL56 hKS56 hSAll6 h)), othL := hDebOthL.trans (hMid.othL.trans (OtherPubkeyLegsEq.of_memEqInSpan mktK hfL hS10_L)), othS := (OtherPubkeyLegsEq.of_memEqInSpan mktK hfS hS6_S).trans (hMid.othS.trans hCrOthS) }
private theorem mkt6PlusCredits_pnl_delta (mktK : Pubkey) {mData fLData fSData slotL slotS oiL' oiS' rL' rS' adlL' adlS' rawAddL rawAddS curSlot : Ptr} {s sM s12 s13 : SvmState} (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size) (hSpM : StackRoom sM 80)
    (hStores : sM = (((((s.writeU64 (mData + MktOff.oiLong) oiL').writeU64 (mData + MktOff.oiShort) oiS').writeU64 (mData + MktOff.rawBasisLong) rL').writeU64 (mData + MktOff.rawBasisShort) rS').writeU64 (mData + MktOff.adlLong) adlL').writeU64 (mData + MktOff.adlShort) adlS')
    (hOiEq' : (s.readU64 (mData + MktOff.oiLong)).toNat = (s.readU64 (mData + MktOff.oiShort)).toNat → oiL'.toNat = oiS'.toNat) (hRL_eq : rL'.toNat = (s.readU64 (mData + MktOff.rawBasisLong)).toNat + rawAddL.toNat) (hRS_eq : rS'.toNat = (s.readU64 (mData + MktOff.rawBasisShort)).toNat + rawAddS.toNat)
    (hOiLLeR : oiL'.toNat ≤ rL'.toNat) (hOiSLeR : oiS'.toNat ≤ rS'.toNat) (hAdlL' : rL'.toNat * adlL'.toNat ≤ oiL'.toNat * ADL_ONE.toNat) (hAdlS' : rS'.toNat * adlS'.toNat ≤ oiS'.toNat * ADL_ONE.toNat)
    (hActL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0) (hActS : s.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0) (hMktL : readPubkey s (Program.legPtrAt fLData slotL + LegOff.market) = mktK) (hMktS : readPubkey s (Program.legPtrAt fSData slotS + LegOff.market) = mktK)
    (hPreSideL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_FLAT ∨ s.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG) (hPreSideS : s.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_FLAT ∨ s.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT)
    (hSetL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_FLAT ∨ s.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) = s.readU64 (mData + MktOff.kLong))
    (hSetS : s.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_FLAT ∨ s.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) = s.readU64 (mData + MktOff.kShort))
    (hAddLPos : 0 < (s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat + rawAddL.toNat) (hAddSPos : 0 < (s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat + rawAddS.toNat) (hCohL : ∀ m, SvmPflMktCoherent m fLData s) (hCohS : ∀ m, SvmPflMktCoherent m fSData s)
    (hCrL : Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot sM = .ok () s12) (hCrS : Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot s12 = .ok () s13) : TradeCorePnlDelta mktK mData fLData fSData 80 s s13 := by
  have ⟨_, hSpEqM, hM_keep, hStatus_M, hOiL_M, hOiS_M, hRL_M, hRS_M, hAdlL_M, hAdlS_M, hM_pfl⟩ := mkt6Stores_preserves hm (AccMemUnchanged.refl s) hStores; have hKL_M := hM_keep MktOff.kLong (by decide) (by decide); have hKS_M := hM_keep MktOff.kShort (by decide) (by decide); have hL_M := slot5_of_pflMemEq hfL hIdxL (hM_pfl fLData hfL hMFL); obtain ⟨hMem12, hSt12, hMkt64_12, hSumLL_12, hSumLS_12, hUnLL_12, hUnLS_12, _, hCohL_12, _, hNSL_12, hOthL_12⟩ :=
    creditLegRaw_preserves_svmPnlUnreal hm hfL hIdxL hMFL (hSpM.mono (by omega)) (by rw [hL_M.1]; exact hActL) (hL_M.2.2.1.trans hMktL) (Or.inl rfl) (by rw [hL_M.2.1]; exact hPreSideL) (by rw [hL_M.2.2.2.1]; exact hAddLPos) (pflCoh_of_memEq hfL (hM_pfl fLData hfL hMFL) hCohL) (by simp only [beq_self_eq_true, ↓reduceIte]; rcases hSetL with hFl | hEqK; exact Or.inl (by rw [hL_M.2.1]; exact hFl); right; rw [hL_M.2.2.2.2, hKL_M, hEqK]) hCrL
  have hSM_12 := legRaw_otherPfl_memEq hm hfL hfS hIdxL hMFS hLS hMem12; have hS_12L := slot5_of_pflMemEq hfS hIdxS fun x hx => (hSM_12 x hx).trans (hM_pfl fSData hfS hMFS x hx)
  have hKL_12 := hMkt64_12 MktOff.kLong (by decide) (by decide); have hKS_12 := hMkt64_12 MktOff.kShort (by decide) (by decide); obtain ⟨hMem13, hSt13, hMkt64_13, hSumSS_13, hSumSL_13, hUnSL_13, hUnSS_13, _, hCohS_13, _, hNSS_13, hOthS_13⟩ :=
    creditLegRaw_preserves_svmPnlUnreal hm hfS hIdxS hMFS (hSt12.room_after (need := 40) hSpM) (by rw [hS_12L.1]; exact hActS) (hS_12L.2.2.1.trans hMktS) (Or.inr rfl) (by rw [hS_12L.2.1]; exact hPreSideS) (by rw [hS_12L.2.2.2.1]; exact hAddSPos) (pflCoh_of_memEq hfS hSM_12 (pflCoh_of_memEq hfS (hM_pfl fSData hfS hMFS) hCohS))
      (by simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rcases hSetS with hFl | hEqK; exact Or.inl (by rw [hS_12L.2.1]; exact hFl); right; rw [hS_12L.2.2.2.2, hKS_12, hKS_M, hEqK]) hCrS
  have hL_13 := legRaw_otherPfl_memEq hm hfS hfL hIdxS hMFL (spansDisjoint_symm hLS) hMem13; have hKL_13 := hMkt64_13 MktOff.kLong (by decide) (by decide); have hKS_13 := hMkt64_13 MktOff.kShort (by decide) (by decide); have hMFin := fun (o : UInt64) ho (dAct : ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true) d6 => (hMkt64_13 o ho dAct).trans ((hMkt64_12 o ho dAct).trans (hM_keep o ho d6))
  have hMPre := fun (o : UInt64) ho (dAct : ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true) => (hMkt64_13 o ho dAct).trans (hMkt64_12 o ho dAct)
  simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hSumSL_13; simp only [beq_self_eq_true, ↓reduceIte] at hSumLS_12; have hLAll13 : ∀ j < 8, Leg5FieldsEq fLData s12 s13 j := fun _ hj => slot5_of_pflMemEq hfL (ofNat_lt8 hj) hL_13
  exact
    { st := by have h := hSt12.trans hSt13; unfold StackStep at h ⊢; rw [hSpEqM] at h; exact h,
      statusEq := (legRaw_preserves_status hm hfS hIdxS hMFS hMem13).trans ((legRaw_preserves_status hm hfL hIdxL hMFL hMem12).trans hStatus_M), kLongEq := hKL_13.trans (hKL_12.trans hKL_M), kShortEq := hKS_13.trans (hKS_12.trans hKS_M), midEq := hMFin MktOff.marketId (by decide) (by decide) (by decide),
      oiEq := fun h => by rw [hMPre MktOff.oiLong (by decide) (by decide), hOiL_M, hMPre MktOff.oiShort (by decide) (by decide), hOiS_M]; exact hOiEq' h,
      oiLLeR' := by rw [hMPre MktOff.oiLong (by decide) (by decide), hOiL_M, hMPre MktOff.rawBasisLong (by decide) (by decide), hRL_M]; exact hOiLLeR,
      oiSLeR' := by rw [hMPre MktOff.oiShort (by decide) (by decide), hOiS_M, hMPre MktOff.rawBasisShort (by decide) (by decide), hRS_M]; exact hOiSLeR,
      scale := fun _ => ⟨by rw [hMPre MktOff.rawBasisLong (by decide) (by decide), hRL_M, hMPre MktOff.adlLong (by decide) (by decide), hAdlL_M, hMPre MktOff.oiLong (by decide) (by decide), hOiL_M]; exact hAdlL',
                         by rw [hMPre MktOff.rawBasisShort (by decide) (by decide), hRS_M, hMPre MktOff.adlShort (by decide) (by decide), hAdlS_M, hMPre MktOff.oiShort (by decide) (by decide), hOiS_M]; exact hAdlS'⟩,
      sumL := by rw [hMPre MktOff.rawBasisLong (by decide) (by decide), hRL_M, hRL_eq, svmPflSideRaw_eq_of_mem_eq hfL hL_13, hSumSL_13, hSumLL_12, svmPflSideRaw_eq_of_mem_eq hfS hSM_12, svmPflSideRaw_eq_of_mem_eq hfL (hM_pfl fLData hfL hMFL), svmPflSideRaw_eq_of_mem_eq hfS (hM_pfl fSData hfS hMFS)]; omega,
      sumS := by rw [hMPre MktOff.rawBasisShort (by decide) (by decide), hRS_M, hRS_eq, svmPflSideRaw_eq_of_mem_eq hfL hL_13, hSumSS_13, hSumLS_12, svmPflSideRaw_eq_of_mem_eq hfS hSM_12, svmPflSideRaw_eq_of_mem_eq hfL (hM_pfl fLData hfL hMFL), svmPflSideRaw_eq_of_mem_eq hfS (hM_pfl fSData hfS hMFS)]; omega,
      pnlSlack := by
        have hP13 : svmMktPoolNetInt mData s13 = svmMktPoolNetInt mData s := by unfold svmMktPoolNetInt; rw [hMFin MktOff.realizedPool (by decide) (by decide) (by decide), hMFin MktOff.totalPosPnl (by decide) (by decide) (by decide), hMFin MktOff.insFronted (by decide) (by decide) (by decide)]
        have hL13L := svmPflSideUnreal_eq_of_mem_eq (mktKey := mktK) (side := SIDE_LONG) (kSide := (s13.readU64 (mData + MktOff.kLong)).toNat) hfL hL_13
        have hL13S := svmPflSideUnreal_eq_of_mem_eq (mktKey := mktK) (side := SIDE_SHORT) (kSide := (s13.readU64 (mData + MktOff.kShort)).toNat) hfL hL_13
        have hS12L := svmPflSideUnreal_eq_of_mem_eq (mktKey := mktK) (side := SIDE_LONG) (kSide := (sM.readU64 (mData + MktOff.kLong)).toNat) hfS hSM_12
        have hS12S := svmPflSideUnreal_eq_of_mem_eq (mktKey := mktK) (side := SIDE_SHORT) (kSide := (sM.readU64 (mData + MktOff.kShort)).toNat) hfS hSM_12
        have hML_L := svmPflSideUnreal_eq_of_mem_eq (mktKey := mktK) (side := SIDE_LONG) (kSide := (s.readU64 (mData + MktOff.kLong)).toNat) hfL (hM_pfl fLData hfL hMFL)
        have hML_S := svmPflSideUnreal_eq_of_mem_eq (mktKey := mktK) (side := SIDE_SHORT) (kSide := (s.readU64 (mData + MktOff.kShort)).toNat) hfL (hM_pfl fLData hfL hMFL)
        have hMS_L := svmPflSideUnreal_eq_of_mem_eq (mktKey := mktK) (side := SIDE_LONG) (kSide := (s.readU64 (mData + MktOff.kLong)).toNat) hfS (hM_pfl fSData hfS hMFS)
        have hMS_S := svmPflSideUnreal_eq_of_mem_eq (mktKey := mktK) (side := SIDE_SHORT) (kSide := (s.readU64 (mData + MktOff.kShort)).toNat) hfS (hM_pfl fSData hfS hMFS)
        rw [hP13, hL13L, hL13S, hUnSL_13, hUnSS_13, hKL_13, hKS_13, hUnLL_12, hUnLS_12, hKL_12, hKS_12, hS12L, hS12S, hKL_M, hKS_M, hML_L, hML_S, hMS_L, hMS_S]; exact Int.le_refl _,
      cohL := fun _ m j hj hAj hMj => by obtain ⟨h1, h2, h3, h4, _⟩ := hLAll13 j hj; rw [h2, h4]; exact hCohL_12 m j hj (by rwa [← h1]) (by rwa [← h3]),
      cohS := fun _ => hCohS_13, noSatL := fun h => svmMktNoSatLoss_of_slots_eq hKL_13 hKS_13 hLAll13 (hNSL_12 (svmMktNoSatLoss_of_slots_eq hKL_M hKS_M (fun _ hj => slot5_of_pflMemEq hfL (ofNat_lt8 hj) (hM_pfl fLData hfL hMFL)) h)), noSatS := fun h => hNSS_13 (svmMktNoSatLoss_of_slots_eq (hKL_12.trans hKL_M) (hKS_12.trans hKS_M) (fun _ hj => slot5_of_pflMemEq hfS (ofNat_lt8 hj) fun x hx => (hSM_12 x hx).trans (hM_pfl fSData hfS hMFS x hx)) h),
      othL := (OtherPubkeyLegsEq.of_memEqInSpan mktK hfL (hM_pfl fLData hfL hMFL)).trans (hOthL_12.trans (OtherPubkeyLegsEq.of_memEqInSpan mktK hfL hL_13)), othS := (OtherPubkeyLegsEq.of_memEqInSpan mktK hfS (fun x hx => (hSM_12 x hx).trans (hM_pfl fSData hfS hMFS x hx))).trans hOthS_13 }
private theorem tradeCorePnlDelta_settlePair (mktK : Pubkey) {dData mData fLData fSData slotL slotS curSlot sfL sfS : Ptr} {s2 s3 s4 : SvmState} (t : TradeDisj dData mData fLData fSData) (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8) (hSp2 : StackRoom s2 112) (hSt2 : s2.readU8 (mData + MktOff.status) = STATUS_ACTIVE) (hActL : s2.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0) (hMktL : readPubkey s2 (Program.legPtrAt fLData slotL + LegOff.market) = mktK)
    (hActS : s2.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0) (hMktS : readPubkey s2 (Program.legPtrAt fSData slotS + LegOff.market) = mktK)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData s2) (hCohS : ∀ m, SvmPflMktCoherent m fSData s2) (hNSL : SvmMktNoSatLoss mktK mData fLData s2) (hNSS : SvmMktNoSatLoss mktK mData fSData s2)
    (hOi : (s2.readU64 (mData + MktOff.oiLong)).toNat ≤ (s2.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s2.readU64 (mData + MktOff.oiShort)).toNat ≤ (s2.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hSetL : Program.settleAndRefreshLeg dData mData fLData slotL curSlot false s2 = .ok sfL s3) (hSetS : Program.settleAndRefreshLeg dData mData fSData slotS curSlot false s3 = .ok sfS s4) :
    TradeCorePnlDelta mktK mData fLData fSData 112 s2 s4 ∧ s4.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = s2.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ∧ s4.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) ∧ readPubkey s4 (Program.legPtrAt fLData slotL + LegOff.market) = readPubkey s2 (Program.legPtrAt fLData slotL + LegOff.market) ∧
    s4.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = s2.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ∧ s4.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) ∧ readPubkey s4 (Program.legPtrAt fSData slotS + LegOff.market) = readPubkey s2 (Program.legPtrAt fSData slotS + LegOff.market) ∧
    (s4.readU8 (Program.legPtrAt fLData slotL + LegOff.side) ≠ SIDE_FLAT → 0 < (s4.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat → s4.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) = s4.readU64 (mData + if s4.readU8 (Program.legPtrAt fLData slotL + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) ∧
    (s4.readU8 (Program.legPtrAt fSData slotS + LegOff.side) ≠ SIDE_FLAT → 0 < (s4.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat → s4.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) = s4.readU64 (mData + if s4.readU8 (Program.legPtrAt fSData slotS + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) := by
  obtain ⟨hD23, h3S_mem, h3ActL, h3SideL, h3MktL, h3EKL⟩ := tradeCorePnlDelta_of_settleL mktK t hIdxL (hSp2.mono (by omega)) hSt2 hActL hMktL hCohL hNSL hOi hSetL; have h3S := slot5_of_pflMemEq t.hfS hIdxS h3S_mem; obtain ⟨hD34, h4L_mem, h4ActS, h4SideS, h4MktS, h4EKS⟩ := tradeCorePnlDelta_of_settleL mktK t.symm_pfl hIdxS (hD23.st.room_after (need := 56) hSp2) (by rw [hD23.statusEq]; exact hSt2)
    (by rw [h3S.1]; exact hActS) (h3S.2.2.1.trans hMktS) (hD23.cohS hCohS) (hD23.noSatS hNSS) ⟨hD23.oiLLeR', hD23.oiSLeR'⟩ hSetS
  have h4L := slot5_of_pflMemEq t.hfL hIdxL h4L_mem; exact ⟨hD23.trans hD34.symm_pfl, h4L.1.trans h3ActL, h4L.2.1.trans h3SideL, h4L.2.2.1.trans h3MktL, h4ActS.trans h3S.1, h4SideS.trans h3S.2.1, h4MktS.trans h3S.2.2.1,
    fun hS hR => by
      have hS3 : s3.readU8 (Program.legPtrAt fLData slotL + LegOff.side) ≠ SIDE_FLAT := by rwa [← h4L.2.1]
      have hR3 : 0 < (s3.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat := by rwa [← h4L.2.2.2.1]
      rw [h4L.2.2.2.2, h3EKL hS3 hR3, h4L.2.1]; exact (kSide_eq_of_long_short hD34.kLongEq hD34.kShortEq).symm,
    h4EKS⟩
private theorem coh_leg_rawPos {mktK : Pubkey} {fX slotX : Ptr} {s : SvmState} {targetSide : UInt8} (hIdx : slotX.toNat < 8) (hCoh : ∀ m, SvmPflMktCoherent m fX s) (hAct : s.readU8 (Program.legPtrAt fX slotX + LegOff.active) ≠ 0) (hMkt : readPubkey s (Program.legPtrAt fX slotX + LegOff.market) = mktK)
    (hSide : s.readU8 (Program.legPtrAt fX slotX + LegOff.side) = targetSide) (hNe : targetSide ≠ SIDE_FLAT) : 0 < (s.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis)).toNat := by
  have hU : UInt64.ofNat slotX.toNat = slotX := UInt64.ofNat_toNat; rcases hCoh mktK slotX.toNat hIdx (by rwa [hU]) (by rwa [hU]) with ⟨hBad, _⟩ | ⟨_, hPos⟩
  · exact absurd (by rwa [hU, hSide] at hBad) hNe
  · rwa [hU] at hPos
private theorem settledOr_after_acc {mData fData slot : Ptr} {mktK : Pubkey} (tgtSide : UInt8) {s4 s10 : SvmState} (hIdx : slot.toNat < 8) (hR : Slot5Eq fData slot s4 s10) (hCoh : ∀ m, SvmPflMktCoherent m fData s10) (hAct : s10.readU8 (Program.legPtrAt fData slot + LegOff.active) ≠ 0) (hMkt : readPubkey s10 (Program.legPtrAt fData slot + LegOff.market) = mktK)
    (hSide : s4.readU8 (Program.legPtrAt fData slot + LegOff.side) = SIDE_FLAT ∨ s4.readU8 (Program.legPtrAt fData slot + LegOff.side) = tgtSide) (hEK : s4.readU8 (Program.legPtrAt fData slot + LegOff.side) ≠ SIDE_FLAT → 0 < (s4.readU64 (Program.legPtrAt fData slot + LegOff.rawBasis)).toNat → s4.readU64 (Program.legPtrAt fData slot + LegOff.entryK) = s4.readU64 (mData + if s4.readU8 (Program.legPtrAt fData slot + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    (hKMkt : s10.readU64 (mData + if tgtSide == SIDE_LONG then MktOff.kLong else MktOff.kShort) = s4.readU64 (mData + if tgtSide == SIDE_LONG then MktOff.kLong else MktOff.kShort)) : s10.readU8 (Program.legPtrAt fData slot + LegOff.side) = SIDE_FLAT ∨ s10.readU64 (Program.legPtrAt fData slot + LegOff.entryK) = s10.readU64 (mData + if tgtSide == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by
  by_cases hFl : s10.readU8 (Program.legPtrAt fData slot + LegOff.side) = SIDE_FLAT
  · exact Or.inl hFl
  · right; have hS4 : s4.readU8 (Program.legPtrAt fData slot + LegOff.side) ≠ SIDE_FLAT := by rwa [← hR.2.1]
    have hR4 : 0 < (s4.readU64 (Program.legPtrAt fData slot + LegOff.rawBasis)).toNat := by rw [← hR.2.2.2.1]; exact coh_leg_rawPos hIdx hCoh hAct hMkt rfl hFl
    rw [hR.2.2.2.2, hEK hS4 hR4, hSide.resolve_left hS4, hKMkt]
private theorem tradeCore_mode0_pnl_delta (mktK : Pubkey) {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : Ptr} {sClk s' : SvmState} (t : TradeDisj dData mData fLData fSData) (hmNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64) (hDisjMKL : spansDisjoint fLData PflOff.size mktKeyPtr 32) (hDisjMKS : spansDisjoint fSData PflOff.size mktKeyPtr 32) (hMktK : readPubkey sClk mktKeyPtr = mktK) (hStAct : sClk.readU8 (mData + MktOff.status) = STATUS_ACTIVE)
    (hPreOi : (sClk.readU64 (mData + MktOff.oiLong)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (sClk.readU64 (mData + MktOff.oiShort)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData sClk) (hCohS : ∀ m, SvmPflMktCoherent m fSData sClk) (hNSL : SvmMktNoSatLoss mktK mData fLData sClk) (hNSS : SvmMktNoSatLoss mktK mData fSData sClk) (hSpClk : StackRoom sClk 696)
    (hMode0 : (do
        Program.checkOracleFresh mData curSlot; let slotL ← Program.findOrAllocLegSlot fLData mktKeyPtr (sClk.readU64 (mData + MktOff.marketId)); let slotS ← Program.findOrAllocLegSlot fSData mktKeyPtr (sClk.readU64 (mData + MktOff.marketId)); let sL ← loadU8 (Program.legPtrAt fLData slotL) LegOff.side; let sS ← loadU8 (Program.legPtrAt fSData slotS) LegOff.side
        SolanaM.require (sL == SIDE_FLAT || sL == SIDE_LONG) PErr.invalidSide; SolanaM.require (sS == SIDE_FLAT || sS == SIDE_SHORT) PErr.invalidSide; let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false; let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false; Program.applyExecSpread mData fLData fSData qty execPrice
        let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort; let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort; let maxOi ← loadU64 mData MktOff.maxOi; let oiL' ← checkedAdd64 oiL qty; let oiS' ← checkedAdd64 oiS qty; SolanaM.require (decide (oiL' ≤ maxOi) && decide (oiS' ≤ maxOi)) PErr.oiLimitExceeded; let markP ← loadU64 mData MktOff.markPrice; let maxOi' := if oiL' > oiS' then oiL' else oiS'
        let openNot ← Math.mulDiv64Ceil maxOi' markP POS_SCALE; SolanaM.require (decide (openNot ≤ MAX_MKT_NOTIONAL)) PErr.oiLimitExceeded; let rawAddL ← Program.postAdlRawAddU64 qty oiL rL; let rawAddS ← Program.postAdlRawAddU64 qty oiS rS; let rL' ← checkedAdd64 rL rawAddL; let rS' ← checkedAdd64 rS rawAddS; SolanaM.require (decide (rL' ≤ MAX_RAW) && decide (rS' ≤ MAX_RAW) && decide (oiL' ≤ rL') && decide (oiS' ≤ rS')) PErr.oiLimitExceeded
        let adlL' ← Program.deriveAdlU64 oiL' rL'; let adlS' ← Program.deriveAdlU64 oiS' rS'; let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS; let newRawL ← checkedAdd64 (← loadU64 lpL LegOff.rawBasis) rawAddL; let newRawS ← checkedAdd64 (← loadU64 lpS LegOff.rawBasis) rawAddS; let effL' ← Math.mulDiv64 newRawL adlL' ADL_ONE; let effS' ← Math.mulDiv64 newRawS adlS' ADL_ONE
        SolanaM.require (decide (effL' > 0) && decide (effS' > 0)) PErr.invalidParams; let feeBps ← loadU64 mData MktOff.tradeFeeBps; let fee ← Program.computeMarginReq qty markP feeBps
        if fee > 0 then do
          let cL ← loadU64 fLData PflOff.capital; let cS ← loadU64 fSData PflOff.capital; SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds; storeU64 fLData PflOff.capital (cL - fee); storeU64 fSData PflOff.capital (cS - fee); let totFee ← checkedAdd64 fee fee; Program.creditTradeFee dData mData totFee
        else pure ()
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'; storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'; storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'; Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot; Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
        Program.requirePortfolioIm fLData freshCtx curSlot; Program.requirePortfolioIm fSData freshCtx curSlot) sClk = .ok () s') :
    TradeCorePnlDelta mktK mData fLData fSData 696 sClk s' := by
  rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hMode0 with ⟨_, _, hMode0⟩; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotL, s1, hAllocL, hMode0⟩; obtain ⟨hIdxL, hMktL1, hActL1, _, hD01⟩ := tradeCorePnlDelta_of_findOrAllocL mktK t.hm t.hfL t.hfS hmNW hDisjMKL t.hMFL t.hLS hPreOi hAllocL
  have hMktK1 : readPubkey s1 mktKeyPtr = mktK := (readPubkey_eq_of_memEqRange hmNW fun x hx => (findOrAllocLegSlot_spec fLData mktKeyPtr _ slotL sClk s1 t.hfL hAllocL).2.2 x fun hin => not_inSpan_of_spansDisjoint hDisjMKL hx (legPtrAt_inSpan_pfl t.hfL hIdxL hin)).trans hMktK; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotS, s2, hAllocS, hMode0⟩
  have hAllocS' : Program.findOrAllocLegSlot fSData mktKeyPtr (s1.readU64 (mData + MktOff.marketId)) s1 = .ok slotS s2 := by rw [hD01.midEq]; exact hAllocS
  obtain ⟨hIdxS, hMktS2, hActS2, hS2_L, hD12⟩ := tradeCorePnlDelta_of_findOrAllocL mktK t.hm t.hfS t.hfL hmNW hDisjMKS t.hMFS (spansDisjoint_symm t.hLS) ⟨hD01.oiLLeR', hD01.oiSLeR'⟩ hAllocS'; have hD02 := hD01.trans hD12.symm_pfl; have h2L := slot5_of_pflMemEq t.hfL hIdxL hS2_L; have hMode0 := bind_loadU8_ok hMode0; have hMode0 := bind_loadU8_ok hMode0; have ⟨hReqSL, hMode0⟩ := bind_require_ok hMode0; have ⟨hReqSS, hMode0⟩ := bind_require_ok hMode0
  simp only [Bool.or_eq_true, beq_iff_eq] at hReqSL hReqSS; have hSp2 : StackRoom s2 696 := hD02.st.room_after (need := 696) hSpClk; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨sfL, s3, hSetL, hMode0⟩; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨sfS, s4, hSetS, hMode0⟩; obtain ⟨hD24, h4ActL, h4SideL, h4MktL, h4ActS, h4SideS, h4MktS, h4EKL, h4EKS⟩ := tradeCorePnlDelta_settlePair mktK t hIdxL hIdxS
    (hSp2.mono (by omega)) (by rw [hD02.statusEq]; exact hStAct) (by rw [h2L.1]; exact hActL1) (h2L.2.2.1.trans (hMktL1.trans hMktK)) hActS2 (hMktS2.trans hMktK1)
    (hD02.cohL hCohL) (hD02.cohS hCohS) (hD02.noSatL hNSL) (hD02.noSatS hNSS) ⟨hD02.oiLLeR', hD02.oiSLeR'⟩ hSetL hSetS
  have hSp4 : StackRoom s4 584 := hD24.st.room_after (need := 584) hSp2; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s5, hSpr, hMode0⟩; obtain ⟨hD45, hSprL, hSprS, hSprM⟩ := tradeCorePnlDelta_of_spread mktK t (Or.inl ⟨rfl, rfl⟩) (hSp4.mono (by omega)) ⟨hD24.oiLLeR', hD24.oiSLeR'⟩ hSpr; have hSp5 : StackRoom s5 568 := hD45.st.room_after (need := 568) hSp4
  have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨oiL', hAddOiL, hMode0⟩; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨oiS', hAddOiS, hMode0⟩
  have ⟨_, hMode0⟩ := bind_require_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨openNot, s6, hON, hMode0⟩; have ⟨_, _, hSp6', _⟩ := Math.mulDiv64Ceil_ok_spec _ _ POS_SCALE openNot s5 s6 (hSp5.mono (by omega)).1 hON; have hA56 : AccMemUnchanged s5 s6 := WritesWithin.mulDiv64Ceil_stack_frame _ _ POS_SCALE openNot s5 s6 (hSp5.mono (by omega)).1 hSp5.2 hON
  have hSt56 := StackStep.of_mulDiv (hSp5.mono (by omega)) hSp6'; have ⟨_, hMode0⟩ := bind_require_ok hMode0; have hSp6 : StackRoom s6 560 := hSt56.room_after (need := 560) hSp5; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddL, s7, hRAL, hMode0⟩; have ⟨hA67, hSt67, _, _, _⟩ := postAdlRawAddU64_exact_spec qty _ _ rawAddL s6 s7 (hSp6.mono (by omega)) hRAL; have hSp7 : StackRoom s7 552 := hSt67.room_after (need := 552) hSp6
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddS, s8, hRAS, hMode0⟩; have ⟨hA78, hSt78, _, _, _⟩ := postAdlRawAddU64_exact_spec qty _ _ rawAddS s7 s8 (hSp7.mono (by omega)) hRAS; have hSp8 : StackRoom s8 544 := hSt78.room_after (need := 544) hSp7; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨rL', hAddRL, hMode0⟩; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨rS', hAddRS, hMode0⟩
  have ⟨hRawReq, hMode0⟩ := bind_require_ok hMode0; simp only [Bool.and_eq_true, decide_eq_true_eq] at hRawReq; have hOiLeRL := UInt64.le_iff_toNat_le.mp hRawReq.1.2; have hOiLeRS := UInt64.le_iff_toNat_le.mp hRawReq.2; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨adlL', s8a, hDerL, hMode0⟩; have ⟨hDerL_inv, hA8a, hSt8a⟩ := deriveAdlU64_spec oiL' rL' adlL' s8 s8a (hSp8.mono (by omega)) hDerL; have hSp8a : StackRoom s8a 536 := hSt8a.room_after (need := 536) hSp8
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨adlS', s8b, hDerS, hMode0⟩; have ⟨hDerS_inv, hA8b, hSt8b⟩ := deriveAdlU64_spec oiS' rS' adlS' s8a s8b (hSp8a.mono (by omega)) hDerS; have hSp8b : StackRoom s8b 528 := hSt8b.room_after (need := 528) hSp8a; have hMode0 := bind_loadU64_ok hMode0; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨newRawL, hAddNewL, hMode0⟩
  have hMode0 := bind_loadU64_ok hMode0; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨newRawS, hAddNewS, hMode0⟩; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨effL', s8c, hEffL, hMode0⟩; have ⟨_, hEffLNat, _, _, hSt8c, hA8c, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawL adlL' ADL_ONE effL' s8b s8c (hSp8b.mono (by omega)) hEffL; have hSp8c : StackRoom s8c 520 := hSt8c.room_after (need := 520) hSp8b
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨effS', s8d, hEffS, hMode0⟩; have ⟨_, hEffSNat, _, _, hSt8d, hA8d, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawS adlS' ADL_ONE effS' s8c s8d (hSp8c.mono (by omega)) hEffS; have hSp8d : StackRoom s8d 512 := hSt8d.room_after (need := 512) hSp8c; have ⟨hEffReq, hMode0⟩ := bind_require_ok hMode0; simp only [Bool.and_eq_true, decide_eq_true_eq] at hEffReq
  have hNewRawLPos : 0 < newRawL.toNat := Nat.pos_of_ne_zero fun h0 => by have hp := UInt64.lt_iff_toNat_lt.mp hEffReq.1; rw [hEffLNat, MathSpecs.floorMulDiv_eq_mulDivNat, h0] at hp; change _ < mulDivNat 0 adlL'.toNat ADL_ONE.toNat at hp; unfold mulDivNat at hp; rw [Nat.zero_mul, Nat.zero_div] at hp; omega
  have hNewRawSPos : 0 < newRawS.toNat := Nat.pos_of_ne_zero fun h0 => by have hp := UInt64.lt_iff_toNat_lt.mp hEffReq.2; rw [hEffSNat, MathSpecs.floorMulDiv_eq_mulDivNat, h0] at hp; change _ < mulDivNat 0 adlS'.toNat ADL_ONE.toNat at hp; unfold mulDivNat at hp; rw [Nat.zero_mul, Nat.zero_div] at hp; omega
  have hMode0 := bind_loadU64_ok hMode0; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨fee, s9, hFee, hMode0⟩; have ⟨_, hA89, hSt89⟩ := computeMarginReq_spec qty _ _ fee s8d s9 (hSp8d.mono (by omega)) hFee; have hA59 : AccMemUnchanged s5 s9 := (((((((hA56.trans hA67).trans hA78).trans hA8a).trans hA8b).trans hA8c).trans hA8d).trans hA89)
  have hSt59 : StackStep s5 s9 72 := stackStep_mono (((((((hSt56.trans hSt67).trans hSt78).trans hSt8a).trans hSt8b).trans hSt8c).trans hSt8d).trans hSt89) (by omega); have hD59 := TradeCorePnlDelta.of_accMem mktK t.hm t.hfL t.hfS hA59 hSt59 ⟨hD45.oiLLeR', hD45.oiSLeR'⟩; have hSp9 : StackRoom s9 496 := hSt59.room_after (need := 496) hSp5; obtain ⟨s10, hD910, hSp10, hFeeL, hFeeS, hFeeM, hMode0⟩ : ∃ s10, TradeCorePnlDelta mktK mData fLData fSData 0 s9 s10 ∧ StackRoom s10 496 ∧
      (∀ x, inSpan (fLData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s10.mem x = s9.mem x) ∧ (∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s10.mem x = s9.mem x) ∧ (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true → s10.readU64 (mData + o) = s9.readU64 (mData + o)) ∧
      (do storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'; storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
          storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'; Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot; Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
          Program.requirePortfolioIm fLData freshCtx curSlot; Program.requirePortfolioIm fSData freshCtx curSlot) s10 = .ok () s' := by
    by_cases hF : fee > 0
    · simp only [hF, ↓reduceIte] at hMode0; have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; have ⟨_, hMode0⟩ := bind_require_ok hMode0
      rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s9a, hW1, hMode0⟩; rw [storeU64_ok_iff] at hW1; subst s9a; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s9b, hW2, hMode0⟩; rw [storeU64_ok_iff] at hW2; subst s9b; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨totFee, _, hMode0⟩; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s10, hCred, hTail⟩; have ⟨hMC, hSpC, _⟩ := kernel_creditTradeFee_spec dData mData totFee _ s10 t.hd t.hm t.hDM hCred
      have hNWL := (t.hfL.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1; have hNWS := (t.hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1; have hMemF : memEqOutside s10.mem s9.mem (MemStackOr (FeeFootprint dData mData fLData fSData)) := fun x hx =>
        (hMC x fun hc => hx (Or.inr (Or.inr (Or.inr hc)))).trans ((mem_writeU64_outside_span _ _ x _ hNWS fun hin => hx (Or.inr (Or.inr (Or.inl hin)))).trans (mem_writeU64_outside_span s9 _ x _ hNWL fun hin => hx (Or.inr (Or.inl hin))))
      have ⟨hD, hL, hS, hM⟩ := tradeCorePnlDelta_of_feeMem mktK t ⟨hD59.oiLLeR', hD59.oiSLeR'⟩ hMemF (by rw [hSpC]; rfl); exact ⟨s10, hD, hD.st.room_after (need := 496) hSp9, hL, hS, hM, hTail⟩
    · simp only [hF, ↓reduceIte] at hMode0; exact ⟨s9, TradeCorePnlDelta.refl mktK mData fLData fSData 0 s9 ⟨hD59.oiLLeR', hD59.oiSLeR'⟩, hSp9, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, hMode0⟩
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st1, hW1, hMode0⟩; rw [storeU64_ok_iff] at hW1; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st2, hW2, hMode0⟩; rw [storeU64_ok_iff] at hW2; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st3, hW3, hMode0⟩; rw [storeU64_ok_iff] at hW3; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st4, hW4, hMode0⟩; rw [storeU64_ok_iff] at hW4
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st5, hW5, hMode0⟩; rw [storeU64_ok_iff] at hW5; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, sM, hW6, hMode0⟩; rw [storeU64_ok_iff] at hW6; have hStores : sM = (((((s10.writeU64 (mData + MktOff.oiLong) oiL').writeU64 (mData + MktOff.oiShort) oiS').writeU64 (mData + MktOff.rawBasisLong) rL').writeU64
      (mData + MktOff.rawBasisShort) rS').writeU64 (mData + MktOff.adlLong) adlL').writeU64 (mData + MktOff.adlShort) adlS' := by rw [hW6, hW5, hW4, hW3, hW2, hW1]
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s12, hCrL, hMode0⟩; rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s13, hCrS, hMode0⟩; rw [checkedAdd64_ok_iff] at hAddOiL hAddOiS hAddRL hAddRS hAddNewL hAddNewS; have hR10_4L := legSlot5_of_legsMem t.hfL (fun x hx => (hFeeL x hx).trans ((accLegsEq t.hfL hA59 x hx).trans (hSprL x hx))) hIdxL; have hR10_4S := legSlot5_of_legsMem t.hfS (fun x hx => (hFeeS x hx).trans ((accLegsEq t.hfS hA59 x hx).trans (hSprS x hx))) hIdxS
  dsimp only [Leg5FieldsEq] at hR10_4L hR10_4S; rw [@UInt64.ofNat_toNat slotL] at hR10_4L; rw [@UInt64.ofNat_toNat slotS] at hR10_4S; have hD0_10 := (((((hD02.trans hD24).trans hD45).trans hD59).trans hD910).mono (by omega : _ ≤ 200))
  have hM10_5 := fun o ho hdj => (hFeeM o ho hdj).trans (accMkt64 t.hm hA59 ho); have hM10_4 := fun o ho hdj => (hM10_5 o ho hdj).trans (hSprM o ho)
  have hA58b : AccMemUnchanged s5 s8b := (((hA56.trans hA67).trans hA78).trans hA8a).trans hA8b; have hS8b_4_L := legSlot5_of_legsMem t.hfL (fun x hx => (accLegsEq t.hfL hA58b x hx).trans (hSprL x hx)) hIdxL; have hS8b_4_S := legSlot5_of_legsMem t.hfS (fun x hx => (accLegsEq t.hfS hA58b x hx).trans (hSprS x hx)) hIdxS; dsimp only [Leg5FieldsEq] at hS8b_4_L hS8b_4_S; rw [@UInt64.ofNat_toNat slotL] at hS8b_4_L; rw [@UInt64.ofNat_toNat slotS] at hS8b_4_S
  have hD10_13 := mkt6PlusCredits_pnl_delta mktK t.hm t.hfL t.hfS hIdxL hIdxS t.hMFL t.hMFS t.hLS (by unfold StackRoom; rw [hStores]; exact hSp10.mono (by omega)) hStores
    (fun hEq => by rw [hM10_5 _ (by decide) (by decide), hM10_5 _ (by decide) (by decide)] at hEq; omega)
    (by rw [hM10_5 _ (by decide) (by decide)]; exact hAddRL.2.2.1) (by rw [hM10_5 _ (by decide) (by decide)]; exact hAddRS.2.2.1) hOiLeRL hOiLeRS
    (by rw [Nat.mul_comm rL'.toNat, Nat.mul_comm oiL'.toNat, hDerL_inv]; exact deriveAdlNat_mul_le oiL'.toNat rL'.toNat hOiLeRL)
    (by rw [Nat.mul_comm rS'.toNat, Nat.mul_comm oiS'.toNat, hDerS_inv]; exact deriveAdlNat_mul_le oiS'.toNat rS'.toNat hOiLeRS)
    (by rw [hR10_4L.1, h4ActL, h2L.1]; exact hActL1) (by rw [hR10_4S.1, h4ActS]; exact hActS2)
    (hR10_4L.2.2.1.trans (h4MktL.trans (h2L.2.2.1.trans (hMktL1.trans hMktK)))) (hR10_4S.2.2.1.trans (h4MktS.trans (hMktS2.trans hMktK1)))
    (by rw [hR10_4L.2.1, h4SideL]; exact hReqSL) (by rw [hR10_4S.2.1, h4SideS]; exact hReqSS)
    (by have h := settledOr_after_acc SIDE_LONG hIdxL hR10_4L (hD0_10.cohL hCohL) (by rw [hR10_4L.1, h4ActL, h2L.1]; exact hActL1) (hR10_4L.2.2.1.trans (h4MktL.trans (h2L.2.2.1.trans (hMktL1.trans hMktK)))) (by rw [h4SideL]; exact hReqSL) h4EKL (hM10_4 MktOff.kLong (by decide) (by decide))
        simp only [beq_self_eq_true, ↓reduceIte] at h; exact h)
    (by have h := settledOr_after_acc SIDE_SHORT hIdxS hR10_4S (hD0_10.cohS hCohS) (by rw [hR10_4S.1, h4ActS]; exact hActS2) (hR10_4S.2.2.1.trans (h4MktS.trans (hMktS2.trans hMktK1))) (by rw [h4SideS]; exact hReqSS) h4EKS (hM10_4 MktOff.kShort (by decide) (by decide))
        simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h; exact h)
    (by rw [hR10_4L.2.2.2.1, ← hS8b_4_L.2.2.2.1, ← hAddNewL.2.2.1]; exact hNewRawLPos) (by rw [hR10_4S.2.2.2.1, ← hS8b_4_S.2.2.2.1, ← hAddNewS.2.2.1]; exact hNewRawSPos)
    (hD0_10.cohL hCohL) (hD0_10.cohS hCohS) hCrL hCrS
  have hSp13 : StackRoom s13 384 := by have := hD0_10.st.room_after (need := 496) hSpClk; exact hD10_13.st.room_after (need := 384) (this.mono (by omega))
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s14, hImL, hImS⟩; have ⟨_, hSt13_14, hD13_14⟩ := im_acc_step mktK t.hm t.hfL t.hfS t.hfL (hSp13.mono (by omega)) ⟨hD10_13.oiLLeR', hD10_13.oiSLeR'⟩ hImL; have ⟨_, _, hD14_15⟩ := im_acc_step mktK t.hm t.hfL t.hfS t.hfS (hSt13_14.room_after (need := 192) hSp13) ⟨hD13_14.oiLLeR', hD13_14.oiSLeR'⟩ hImS; exact (((hD0_10.trans hD10_13).trans hD13_14).trans hD14_15).mono (by omega)
private theorem tradeCore_mode1_pnl_delta (mktK : Pubkey) {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : Ptr} {allowWideClose : UInt8} {sClk s' : SvmState} (t : TradeDisj dData mData fLData fSData) (hMktK : readPubkey sClk mktKeyPtr = mktK) (hStAct : sClk.readU8 (mData + MktOff.status) = STATUS_ACTIVE) (hOiEq : (sClk.readU64 (mData + MktOff.oiLong)).toNat = (sClk.readU64 (mData + MktOff.oiShort)).toNat)
    (hPreOi : (sClk.readU64 (mData + MktOff.oiLong)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (sClk.readU64 (mData + MktOff.oiShort)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData sClk) (hCohS : ∀ m, SvmPflMktCoherent m fSData sClk) (hNSL : SvmMktNoSatLoss mktK mData fLData sClk) (hNSS : SvmMktNoSatLoss mktK mData fSData sClk) (hSpClk : StackRoom sClk 664)
    (hMode1 : (do
        let slotL ← Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0; let slotS ← Program.findLegLoop fSData (sClk.readU64 (mData + MktOff.marketId)) 0; SolanaM.require (decide (slotL < MAX_LEGS) && decide (slotS < MAX_LEGS)) PErr.legNotFound; Program.requireKeyEq mktKeyPtr (Program.legPtrAt fLData slotL + LegOff.market) PErr.marketMismatch; Program.requireKeyEq mktKeyPtr (Program.legPtrAt fSData slotS + LegOff.market) PErr.marketMismatch
        let sL ← loadU8 (Program.legPtrAt fLData slotL) LegOff.side; let sS ← loadU8 (Program.legPtrAt fSData slotS) LegOff.side; SolanaM.require (sL == SIDE_LONG && sS == SIDE_SHORT) PErr.invalidSide; let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false; let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false
        let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort; let rLegL ← loadU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis; let rLegS ← loadU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis; let rMktL ← loadU64 mData MktOff.rawBasisLong; let rMktS ← loadU64 mData MktOff.rawBasisShort; let redL ← Program.sideCapAndRedU64 oiL rMktL rLegL qty; let redS ← Program.sideCapAndRedU64 oiS rMktS rLegS qty
        Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot true; Program.applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0); let markP ← loadU64 mData MktOff.markPrice
        if execPrice != 0 && execPrice != markP then if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot else Program.requirePortfolioIm fLData freshCtx curSlot
        Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS) sClk = .ok () s') : TradeCorePnlDelta mktK mData fLData fSData 664 sClk s' := by
  let mid := sClk.readU64 (mData + MktOff.marketId); rcases bind_pureM_ok (findLegLoop_pure fLData mid 0) hMode1 with ⟨slotL, hFindL, hMode1⟩; rcases bind_pureM_ok (findLegLoop_pure fSData mid 0) hMode1 with ⟨slotS, hFindS, hMode1⟩; have ⟨hSlots, hMode1⟩ := bind_require_ok hMode1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hSlots; have hIdxL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlots.1; have hIdxS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlots.2
  have hActL0 := (findLegLoop_found fLData mid 0 slotL sClk sClk hFindL hSlots.1).2.1; have hActS0 := (findLegLoop_found fSData mid 0 slotS sClk sClk hFindS hSlots.2).2.1; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, hReqML, hMode1⟩; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, hReqMS, hMode1⟩; have hMktL0 : readPubkey sClk (Program.legPtrAt fLData slotL + LegOff.market) = mktK := ((requireKeyEq_ok_iff ..).mp hReqML).1.symm.trans hMktK
  have hMktS0 : readPubkey sClk (Program.legPtrAt fSData slotS + LegOff.market) = mktK := ((requireKeyEq_ok_iff ..).mp hReqMS).1.symm.trans hMktK; have hMode1 := bind_loadU8_ok hMode1; have hMode1 := bind_loadU8_ok hMode1; have ⟨hSides, hMode1⟩ := bind_require_ok hMode1; simp only [Bool.and_eq_true, beq_iff_eq] at hSides; rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfL, s1, hSetL, hMode1⟩; rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfS, s2, hSetS, hMode1⟩
  obtain ⟨hD02, h2ActL, h2SideL, h2MktL, h2ActS, h2SideS, h2MktS, h2EKL, h2EKS⟩ := tradeCorePnlDelta_settlePair mktK t hIdxL hIdxS
    (hSpClk.mono (by omega)) hStAct hActL0 hMktL0 hActS0 hMktS0 hCohL hCohS hNSL hNSS hPreOi hSetL hSetS
  have hSp2 : StackRoom s2 552 := hD02.st.room_after (need := 552) hSpClk; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redL, s3, hSCL, hMode1⟩; have ⟨hA23, hSt23, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redL s2 s3 (hSp2.mono (by omega)) hSCL
  have hSp3 : StackRoom s3 536 := hSt23.room_after (need := 536) hSp2; rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redS, s4, hSCS, hMode1⟩; have ⟨hA34, hSt34, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redS s3 s4 (hSp3.mono (by omega)) hSCS; have hA24 := hA23.trans hA34; have hD24 := TradeCorePnlDelta.of_accMem mktK t.hm t.hfL t.hfS hA24 (hSt23.trans hSt34) ⟨hD02.oiLLeR', hD02.oiSLeR'⟩; have hSp4 : StackRoom s4 520 := hSt34.room_after (need := 520) hSp3; have hD04 := hD02.trans hD24
  have hL4_2 := slot5_acc t.hfL hIdxL hA24; have hS4_2 := slot5_acc t.hfS hIdxS hA24; have hR2_L := coh_leg_rawPos hIdxL (hD02.cohL hCohL) (by rw [h2ActL]; exact hActL0) (h2MktL.trans hMktL0) h2SideL (by rw [hSides.1]; decide); have hR2_S := coh_leg_rawPos hIdxS (hD02.cohS hCohS) (by rw [h2ActS]; exact hActS0) (h2MktS.trans hMktS0) h2SideS (by rw [hSides.2]; decide)
  have hSetL4 : s4.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) = s4.readU64 (mData + MktOff.kLong) := by have hE2 := h2EKL (by rw [h2SideL, hSides.1]; decide) hR2_L; rw [h2SideL, hSides.1] at hE2; simp only [beq_self_eq_true, ↓reduceIte] at hE2; rw [hL4_2.2.2.2.2, hE2, hD24.kLongEq]
  have hSetS4 : s4.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) = s4.readU64 (mData + MktOff.kShort) := by have hE2 := h2EKS (by rw [h2SideS, hSides.2]; decide) hR2_S; rw [h2SideS, hSides.2] at hE2; simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hE2; rw [hS4_2.2.2.2.2, hE2, hD24.kShortEq]
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s10, hBR, hMode1⟩; obtain ⟨_, hStBR, hKL_BR, hKS_BR, hStatus_BR, hMid_BR, hPool_BR, hOiEq_BR, hOiLLeR_BR, hOiSLeR_BR, hAdlL_BR, hAdlS_BR, _, _, _, _, _, _, hUnLL_BR, hUnLS_BR, hUnSL_BR, hUnSS_BR, hMktL_BR, hMktS_BR, hCohL_BR, hCohS_BR, hNSL_BR, hNSS_BR, hOthL_BR, hOthS_BR⟩ :=
    bilateralReduceCore_preserves_svmPnlSolvent t.hm t.hfL t.hfS hIdxL hIdxS t.hMFL t.hMFS t.hLS (hSp4.mono (by omega)) (by rw [hL4_2.1, h2ActL]; exact hActL0) (by rw [hS4_2.1, h2ActS]; exact hActS0) (hL4_2.2.2.1.trans (h2MktL.trans hMktL0)) (hS4_2.2.2.1.trans (h2MktS.trans hMktS0)) (by rw [hL4_2.2.1, h2SideL]; exact hSides.1) (by rw [hS4_2.2.1, h2SideS]; exact hSides.2) (hD04.oiEq hOiEq) (hD04.cohL hCohL) (hD04.cohS hCohS) hSetL4 hSetS4 hBR
  have hBRP : TradeCorePnlDelta mktK mData fLData fSData 112 s4 s10 :=
    { st := hStBR, statusEq := hStatus_BR, kLongEq := hKL_BR, kShortEq := hKS_BR, midEq := hMid_BR, oiEq := fun _ => hOiEq_BR, oiLLeR' := hOiLLeR_BR, oiSLeR' := hOiSLeR_BR,
      scale := fun _ => ⟨hAdlL_BR, hAdlS_BR⟩, sumL := by omega, sumS := by omega, pnlSlack := by rw [hPool_BR, hUnLL_BR, hUnLS_BR, hUnSL_BR, hUnSS_BR]; exact Int.le_refl _,
      cohL := fun _ => hCohL_BR, cohS := fun _ => hCohS_BR, noSatL := hNSL_BR, noSatS := hNSS_BR, othL := hOthL_BR, othS := hOthS_BR }
  have hSp10 : StackRoom s10 408 := hBRP.st.room_after (need := 408) hSp4; rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s11, hSpr, hMode1⟩; have ⟨hD10_11, hSprL11, hSprS11, _⟩ := tradeCorePnlDelta_of_spread mktK t (Or.inr ⟨rfl, rfl⟩) (hSp10.mono (by omega)) ⟨hBRP.oiLLeR', hBRP.oiSLeR'⟩ hSpr; have hSp11 : StackRoom s11 392 := hD10_11.st.room_after (need := 392) hSp10; have hMode1 := bind_loadU64_ok hMode1
  have hMktL11 := (slot5_of_memEq t.hfL hIdxL fun x hx => hSprL11 x (legPtrAt_inSpan_legs t.hfL hIdxL hx)).2.2.1.trans hMktL_BR; have hMktS11 := (slot5_of_memEq t.hfS hIdxS fun x hx => hSprS11 x (legPtrAt_inSpan_legs t.hfS hIdxS hx)).2.2.1.trans hMktS_BR; obtain ⟨s12, hD11_12, hMktL12, hMktS12, hFreeL⟩ : ∃ s12, TradeCorePnlDelta mktK mData fLData fSData 192 s11 s12 ∧ readPubkey s12 (Program.legPtrAt fLData slotL + LegOff.market) = mktK ∧
      readPubkey s12 (Program.legPtrAt fSData slotS + LegOff.market) = mktK ∧ (do Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS) s12 = .ok () s' := by
    rcases ite_sol_cases hMode1 with hNe | hEq
    · rcases ite_sol_cases hNe with hGt | hLe
      · rw [bind_ok_iff] at hGt; rcases hGt with ⟨_, s12, hImS, hTail⟩; have ⟨hA, _, hD⟩ := im_acc_step mktK t.hm t.hfL t.hfS t.hfS (hSp11.mono (by omega)) ⟨hD10_11.oiLLeR', hD10_11.oiSLeR'⟩ hImS; exact ⟨s12, hD, (slot5_acc t.hfL hIdxL hA).2.2.1.trans hMktL11, (slot5_acc t.hfS hIdxS hA).2.2.1.trans hMktS11, hTail⟩
      · rw [bind_ok_iff] at hLe; rcases hLe with ⟨_, s12, hImL, hTail⟩; have ⟨hA, _, hD⟩ := im_acc_step mktK t.hm t.hfL t.hfS t.hfL (hSp11.mono (by omega)) ⟨hD10_11.oiLLeR', hD10_11.oiSLeR'⟩ hImL; exact ⟨s12, hD, (slot5_acc t.hfL hIdxL hA).2.2.1.trans hMktL11, (slot5_acc t.hfS hIdxS hA).2.2.1.trans hMktS11, hTail⟩
    · exact ⟨s11, TradeCorePnlDelta.refl mktK mData fLData fSData 192 s11 ⟨hD10_11.oiLLeR', hD10_11.oiSLeR'⟩, hMktL11, hMktS11, hEq⟩
  rw [bind_ok_iff] at hFreeL; rcases hFreeL with ⟨_, s13, hFrL, hFrS⟩; have hD12_13 := tradeCorePnlDelta_of_freeL mktK t.hm t.hfL t.hfS hIdxL t.hMFL t.hLS (fun _ => hMktL12) ⟨hD11_12.oiLLeR', hD11_12.oiSLeR'⟩ hFrL
  have hMktS13 : readPubkey s13 (Program.legPtrAt fSData slotS + LegOff.market) = mktK := by have ⟨hM13, _, _⟩ := kernel_freeLegIfEmpty_spec fLData slotL s12 s13 t.hfL hIdxL hFrL; exact (slot5_of_pflMemEq t.hfS hIdxS fun x hx => hM13 x fun hin => not_inSpan_of_spansDisjoint t.hLS hx (legPtrAt_inSpan_pfl t.hfL hIdxL hin)).2.2.1.trans hMktS12
  have hD13_14 := (tradeCorePnlDelta_of_freeL mktK t.hm t.hfS t.hfL hIdxS t.hMFS (spansDisjoint_symm t.hLS) (fun _ => hMktS13) ⟨hD12_13.oiLLeR', hD12_13.oiSLeR'⟩ hFrS).symm_pfl; exact (((((hD04.trans hBRP).trans hD10_11).trans hD11_12).trans hD12_13).trans hD13_14).mono (by omega)
private abbrev tradeMode23Body (dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : Ptr) (mode : UInt8) (mid : UInt64) : SolanaM Unit := do
  let oiSide ← loadU64 mData (if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort); let rMktSide ← loadU64 mData (if (mode == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)
  SolanaM.require (decide (oiSide > 0) && decide (qty ≤ oiSide)) PErr.invalidParams
  let slotSell ← Program.findLegLoop fLData mid 0; SolanaM.require (decide (slotSell < MAX_LEGS)) PErr.legNotFound
  Program.requireKeyEq mktKeyPtr (Program.legPtrAt fLData slotSell + LegOff.market) PErr.marketMismatch
  let __do_lift ← loadU8 (Program.legPtrAt fLData slotSell) LegOff.side; SolanaM.require (__do_lift == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide; let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr mid; let sBuy ← loadU8 (Program.legPtrAt fSData slotBuy) LegOff.side
  SolanaM.require (sBuy == SIDE_FLAT || sBuy == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
  let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false; let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false; let rSell ← loadU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis; let rawXfer ← Program.sideCapAndRedU64 oiSide rMktSide rSell qty; let rSell' := rSell - rawXfer
  if rSell' > 0 then do let adlSide ← loadU64 mData (if (mode == 2) = true then MktOff.adlLong else MktOff.adlShort); let __do_lift ← Math.mulDiv64 rSell' adlSide ADL_ONE; SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams else pure ()
  Program.debitLegRaw mData fLData slotSell rawXfer curSlot
  if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
  let markP ← loadU64 mData MktOff.markPrice; let __do_lift ← loadU64 mData MktOff.tradeFeeBps; let fee ← Program.computeMarginReq qty markP __do_lift
  if fee > 0 then do let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds; storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee else pure ()
  Program.creditLegRaw mData fSData slotBuy (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
  if (execPrice != 0 && execPrice != markP) = true then
    if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then Program.requirePortfolioIm fLData freshCtx curSlot else pure ()
  else pure ()
  Program.freeLegIfEmpty fLData slotSell
private theorem tradeCore_mode23_pnl_delta (mktK : Pubkey) {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : Ptr} {mode : UInt8} {sClk s' : SvmState} (t : TradeDisj dData mData fLData fSData) (hmNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64) (hDisjMKS : spansDisjoint fSData PflOff.size mktKeyPtr 32) (hMktK : readPubkey sClk mktKeyPtr = mktK) (hStAct : sClk.readU8 (mData + MktOff.status) = STATUS_ACTIVE)
    (hPreOi : (sClk.readU64 (mData + MktOff.oiLong)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (sClk.readU64 (mData + MktOff.oiShort)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData sClk) (hCohS : ∀ m, SvmPflMktCoherent m fSData sClk) (hNSL : SvmMktNoSatLoss mktK mData fLData sClk) (hNSS : SvmMktNoSatLoss mktK mData fSData sClk)
    (hSpClk : StackRoom sClk 664) (hMode : mode = 2 ∨ mode = 3) (hMode23 : tradeMode23Body dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot mode (sClk.readU64 (mData + MktOff.marketId)) sClk = .ok () s') : TradeCorePnlDelta mktK mData fLData fSData 664 sClk s' := by
  let targetSide := if (mode == 2) = true then SIDE_LONG else SIDE_SHORT; have hTgt : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT := by dsimp only [targetSide]; rcases hMode with rfl | rfl <;> simp
  unfold tradeMode23Body at hMode23; have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23; have ⟨_, hMode23⟩ := bind_require_ok hMode23; rcases bind_pureM_ok (findLegLoop_pure fLData (sClk.readU64 (mData + MktOff.marketId)) 0) hMode23 with ⟨slotSell, hFindSell, hMode23⟩; have ⟨hSlLt, hMode23⟩ := bind_require_ok hMode23; have hIdxSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlLt)
  have hActSell0 : sClk.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 := (findLegLoop_found fLData _ 0 slotSell sClk sClk hFindSell (of_decide_eq_true hSlLt)).2.1; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode23 with ⟨_, hReqMS, hMode23⟩; have hMktSell0 : readPubkey sClk (Program.legPtrAt fLData slotSell + LegOff.market) = mktK := ((requireKeyEq_ok_iff ..).mp hReqMS).1.symm.trans hMktK
  have hMode23 := bind_loadU8_ok hMode23; have ⟨hReqSideSell, hMode23⟩ := bind_require_ok hMode23; have hSideSell0 : sClk.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide := beq_iff_eq.mp hReqSideSell; rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨slotBuy, s1, hAlloc, hMode23⟩; obtain ⟨hIdxBuy, hMktBuy1, hActBuy1, hS1_L, hD01⟩ := tradeCorePnlDelta_of_findOrAllocL mktK t.hm t.hfS t.hfL hmNW hDisjMKS t.hMFS (spansDisjoint_symm t.hLS) hPreOi hAlloc
  have hD01' := hD01.symm_pfl; have hL1_0 := slot5_of_pflMemEq t.hfL hIdxSell hS1_L; have hMode23 := bind_loadU8_ok hMode23; have ⟨hReqSideBuy, hMode23⟩ := bind_require_ok hMode23; have hPreSideBuy1 : s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = SIDE_FLAT ∨ s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide := by
    rcases hMode with rfl | rfl <;> (dsimp only [targetSide] at *; simp only [Bool.or_eq_true, beq_iff_eq] at hReqSideBuy; exact hReqSideBuy)
  have hSp1 : StackRoom s1 664 := hD01'.st.room_after (need := 664) hSpClk; rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨sfL, s2, hSetL, hMode23⟩; rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨sfS, s3, hSetS, hMode23⟩; obtain ⟨hD13, h3ActL, h3SideL, h3MktL, h3ActS, h3SideS, h3MktS, h3EKL, h3EKS⟩ := tradeCorePnlDelta_settlePair mktK t hIdxSell hIdxBuy
    (hSp1.mono (by omega)) (by rw [hD01'.statusEq]; exact hStAct) (by rw [hL1_0.1]; exact hActSell0) (hL1_0.2.2.1.trans hMktSell0) hActBuy1 (hMktBuy1.trans hMktK)
    (hD01'.cohL hCohL) (hD01'.cohS hCohS) (hD01'.noSatL hNSL) (hD01'.noSatS hNSS) ⟨hD01'.oiLLeR', hD01'.oiSLeR'⟩ hSetL hSetS
  have hD03 := hD01'.trans hD13; have hSp3 : StackRoom s3 552 := hD13.st.room_after (need := 552) hSp1; have hMode23 := bind_loadU64_ok hMode23; rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨rawXfer, s4, hSC, hMode23⟩; have ⟨hA34, hSt34, _, _, _, hRawXferPos, hRawXferLe, _, _, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty rawXfer s3 s4 (hSp3.mono (by omega)) hSC; have hSp4 : StackRoom s4 536 := hSt34.room_after (need := 536) hSp3
  have ⟨s5, hA45, hSt45, hMode23⟩ : ∃ s5, AccMemUnchanged s4 s5 ∧ StackStep s4 s5 8 ∧
      (do Program.debitLegRaw mData fLData slotSell rawXfer curSlot; if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
          let markP ← loadU64 mData MktOff.markPrice; let __do_lift ← loadU64 mData MktOff.tradeFeeBps; let fee ← Program.computeMarginReq qty markP __do_lift
          if fee > 0 then do let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds; storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee else pure ()
          Program.creditLegRaw mData fSData slotBuy (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
          if (execPrice != 0 && execPrice != markP) = true then
            if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then Program.requirePortfolioIm fLData freshCtx curSlot else pure () else pure ()
          Program.freeLegIfEmpty fLData slotSell) s5 = .ok () s' := by
    rcases ite_sol_cases hMode23 with hp | hz
    · have hp := bind_loadU64_ok hp; rw [bind_ok_iff] at hp; rcases hp with ⟨v, s5, hm5, hp⟩; have ⟨_, _, _, _, hSt5, hA5, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE v s4 s5 (hSp4.mono (by omega)) hm5; exact ⟨s5, hA5, hSt5, (bind_require_ok hp).2⟩
    · exact ⟨s4, AccMemUnchanged.refl s4, StackStep.refl s4 8, hz⟩
  have hA35 := hA34.trans hA45; have hD35 := TradeCorePnlDelta.of_accMem mktK t.hm t.hfL t.hfS hA35 (hSt34.trans hSt45) ⟨hD03.oiLLeR', hD03.oiSLeR'⟩; have hD05 := (hD03.trans hD35).mono (by omega : _ ≤ 136); have hSp5 : StackRoom s5 528 := hSt45.room_after (need := 528) hSp4; have hL5_3 := slot5_acc t.hfL hIdxSell hA35; have hS5_3 := slot5_acc t.hfS hIdxBuy hA35; have hActSell3 : s3.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 := by rw [h3ActL, hL1_0.1]; exact hActSell0
  have hSideSell3 : s3.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide := by rw [h3SideL, hL1_0.2.1]; exact hSideSell0
  have hMktSell3 : readPubkey s3 (Program.legPtrAt fLData slotSell + LegOff.market) = mktK := h3MktL.trans (hL1_0.2.2.1.trans hMktSell0); have hActBuy3 : s3.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ≠ 0 := by rw [h3ActS]; exact hActBuy1
  have hPreSideBuy3 : s3.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = SIDE_FLAT ∨ s3.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide := by rw [h3SideS]; exact hPreSideBuy1
  have hMktBuy3 : readPubkey s3 (Program.legPtrAt fSData slotBuy + LegOff.market) = mktK := h3MktS.trans (hMktBuy1.trans hMktK)
  have hSetSell5 : s5.readU64 (Program.legPtrAt fLData slotSell + LegOff.entryK) = s5.readU64 (mData + if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by have hE3 := h3EKL (by rw [hSideSell3]; rcases hTgt with hEq | hEq <;> (rw [hEq]; decide)) (by omega); rw [hSideSell3] at hE3; rw [hL5_3.2.2.2.2, hE3]; exact (kSide_eq_of_long_short hD35.kLongEq hD35.kShortEq).symm
  have hSetBuy5 : s5.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = SIDE_FLAT ∨ s5.readU64 (Program.legPtrAt fSData slotBuy + LegOff.entryK) = s5.readU64 (mData + if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by
    by_cases hFl : s3.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = SIDE_FLAT
    · exact Or.inl (by rw [hS5_3.2.1]; exact hFl)
    · have hSideBuy3 : s3.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide := hPreSideBuy3.resolve_left hFl; have hE3 := h3EKS hFl (coh_leg_rawPos hIdxBuy (hD13.cohS (hD01'.cohS hCohS)) hActBuy3 hMktBuy3 rfl hFl); rw [hSideBuy3] at hE3; right; rw [hS5_3.2.2.2.2, hE3]; exact (kSide_eq_of_long_short hD35.kLongEq hD35.kShortEq).symm
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s6, hDeb, hMode23⟩; have ⟨_, hSt56, hDebM64, _, _, _, _, _, hDebMktL6, _, _, _, _⟩ := debitLegRaw_preserves_svmPnlUnreal t.hm t.hfL hIdxSell t.hMFL (hSp5.mono (by omega))
    (by rw [hL5_3.1]; exact hActSell3) (hL5_3.2.2.1.trans hMktSell3) hTgt (by rw [hL5_3.2.1]; exact hSideSell3) (by rw [hL5_3.2.2.2.1]; exact hRawXferLe) (hD05.cohL hCohL) hSetSell5 hDeb
  have hOi6 : (s6.readU64 (mData + MktOff.oiLong)).toNat ≤ (s6.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s6.readU64 (mData + MktOff.oiShort)).toNat ≤ (s6.readU64 (mData + MktOff.rawBasisShort)).toNat :=
    ⟨by rw [hDebM64 _ (by decide) (by decide), hDebM64 _ (by decide) (by decide)]; exact hD05.oiLLeR', by rw [hDebM64 _ (by decide) (by decide), hDebM64 _ (by decide) (by decide)]; exact hD05.oiSLeR'⟩
  have hSp6 : StackRoom s6 488 := hSt56.room_after (need := 488) hSp5; obtain ⟨s7, hSpr, hMode23⟩ : ∃ s7, (if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice) s6 = .ok () s7 ∧
      (do let markP ← loadU64 mData MktOff.markPrice; let __do_lift ← loadU64 mData MktOff.tradeFeeBps; let fee ← Program.computeMarginReq qty markP __do_lift
          if fee > 0 then do let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds; storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee else pure ()
          Program.creditLegRaw mData fSData slotBuy (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
          if (execPrice != 0 && execPrice != markP) = true then
            if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then Program.requirePortfolioIm fLData freshCtx curSlot else pure () else pure ()
          Program.freeLegIfEmpty fLData slotSell) s7 = .ok () s' := by
    by_cases hM2 : (mode == 2) = true
    · simp only [hM2, ↓reduceIte, bind_ok_iff] at hMode23 ⊢; rcases hMode23 with ⟨⟨⟩, s7, h1, h2⟩; exact ⟨s7, h1, h2⟩
    · simp only [hM2, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at hMode23 ⊢; rcases hMode23 with ⟨⟨⟩, s7, h1, h2⟩; exact ⟨s7, h1, h2⟩
  have ⟨hD67, hSpr7L, hSpr7S, hSprM⟩ : TradeCorePnlDelta mktK mData fLData fSData 16 s6 s7 ∧ (∀ x, inSpan (fLData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s7.mem x = s6.mem x) ∧ (∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s7.mem x = s6.mem x) ∧ (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s7.readU64 (mData + o) = s6.readU64 (mData + o)) := by
    by_cases hM2 : (mode == 2) = true
    · simp only [hM2, ↓reduceIte] at hSpr; exact tradeCorePnlDelta_of_spread mktK t (Or.inr ⟨rfl, rfl⟩) (hSp6.mono (by omega)) hOi6 hSpr
    · simp only [hM2, Bool.false_eq_true, ↓reduceIte] at hSpr; exact tradeCorePnlDelta_of_spread mktK t (Or.inl ⟨rfl, rfl⟩) (hSp6.mono (by omega)) hOi6 hSpr
  have hSp7 : StackRoom s7 472 := hD67.st.room_after (need := 472) hSp6; have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23; rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨fee, s8, hFee, hMode23⟩; have ⟨_, hA78, hSt78⟩ := computeMarginReq_spec qty _ _ fee s7 s8 (hSp7.mono (by omega)) hFee; have hD78 := TradeCorePnlDelta.of_accMem mktK t.hm t.hfL t.hfS hA78 hSt78 ⟨hD67.oiLLeR', hD67.oiSLeR'⟩; have hSp8 : StackRoom s8 456 := hSt78.room_after (need := 456) hSp7
  obtain ⟨s9, hD89, hSp9, hS9_L, hS9_S, hM9_8, hRest⟩ : ∃ s9, TradeCorePnlDelta mktK mData fLData fSData 0 s8 s9 ∧ StackRoom s9 456 ∧ (∀ x, inSpan (fLData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s9.mem x = s8.mem x) ∧ (∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s9.mem x = s8.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true → s9.readU64 (mData + o) = s8.readU64 (mData + o)) ∧
      (do Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
          if (execPrice != 0 && execPrice != s7.readU64 (mData + MktOff.markPrice)) = true then
            if ((mode == 2 && decide (execPrice < s7.readU64 (mData + MktOff.markPrice))) || (mode == 3 && decide (execPrice > s7.readU64 (mData + MktOff.markPrice)))) = true then Program.requirePortfolioIm fLData freshCtx curSlot else pure () else pure ()
          Program.freeLegIfEmpty fLData slotSell) s9 = .ok () s' := by
    by_cases hF : fee > 0
    · simp only [hF, ↓reduceIte] at hMode23; have hMode23 := bind_loadU64_ok hMode23; have ⟨_, hMode23⟩ := bind_require_ok hMode23
      rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s8a, hW, hMode23⟩; rw [storeU64_ok_iff] at hW; subst s8a; rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s9, hCred, hTail⟩; have ⟨hMC, hSpC, _⟩ := kernel_creditTradeFee_spec dData mData fee _ s9 t.hd t.hm t.hDM hCred; have hNWS := (t.hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1; have hMemF : memEqOutside s9.mem s8.mem (MemStackOr (FeeFootprint dData mData fLData fSData)) := fun x hx =>
        (hMC x fun hc => hx (Or.inr (Or.inr (Or.inr hc)))).trans (mem_writeU64_outside_span s8 _ x _ hNWS fun hin => hx (Or.inr (Or.inr (Or.inl hin))))
      have ⟨hD89, hS9L, hS9, hM9⟩ := tradeCorePnlDelta_of_feeMem mktK t ⟨hD78.oiLLeR', hD78.oiSLeR'⟩ hMemF (by rw [hSpC]; rfl); exact ⟨s9, hD89, hD89.st.room_after (need := 456) hSp8, hS9L, hS9, hM9, hTail⟩
    · simp only [hF, ↓reduceIte] at hMode23; exact ⟨s8, TradeCorePnlDelta.refl mktK mData fLData fSData 0 s8 ⟨hD78.oiLLeR', hD78.oiSLeR'⟩, hSp8, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, hMode23⟩
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s10, hCr, hRest⟩; have hD69 := (hD67.trans hD78).trans hD89; have hM9_6 := fun o ho hdj => (hM9_8 o ho hdj).trans ((t.hm.memEqOutside_readU64 ho hA78.to_memStackOr fun _ _ h => h).trans (hSprM o ho))
  have hD5_10 := debit_mid_credit_pnl_delta mktK t.hm t.hfL t.hfS hIdxSell hIdxBuy t.hMFL t.hMFS t.hLS hSp5 (hSp9.mono (by omega)) hTgt
    (by rw [hL5_3.1]; exact hActSell3) (hL5_3.2.2.1.trans hMktSell3) (by rw [hL5_3.2.1]; exact hSideSell3) (by rw [hL5_3.2.2.2.1]; exact hRawXferLe) hSetSell5
    (by rw [hS5_3.1]; exact hActBuy3) (hS5_3.2.2.1.trans hMktBuy3) (by rw [hS5_3.2.1]; exact hPreSideBuy3) hSetBuy5 hRawXferPos (hD05.cohL hCohL) (hD05.cohS hCohS) hDeb hD69
    (hM9_6 _ (by decide) (by decide)) (hM9_6 _ (by decide) (by decide))
    (fun x hx => have hxIn := legPtrAt_inSpan_legs t.hfS hIdxBuy hx; (hS9_S x hxIn).trans ((hA78 x (fun hlt => by have := Nat.le_trans t.hfS.1 (t.hfS.inSpan_sub (by decide) hxIn).1; omega)).trans (hSpr7S x hxIn))) hCr
  have ⟨hCrMem, hStCr, _⟩ := kernel_creditLegRaw_spec mData fSData slotBuy targetSide rawXfer curSlot s9 s10 t.hm t.hfS hIdxBuy t.hMFS (hSp9.mono (by omega)) hCr; have hSp10 : StackRoom s10 416 := hStCr.room_after (need := 416) hSp9; have hCrL10 := legRaw_otherPfl_memEq t.hm t.hfS t.hfL hIdxBuy t.hMFL (spansDisjoint_symm t.hLS) hCrMem; have hMktSell10 := (slot5_of_memEq t.hfL hIdxSell fun x hx => have hxIn := legPtrAt_inSpan_legs t.hfL hIdxSell hx
    (hCrL10 x (t.hfL.inSpan_sub (by decide) hxIn)).trans ((hS9_L x hxIn).trans ((hA78 x (fun hlt => by have := Nat.le_trans t.hfL.1 (t.hfL.inSpan_sub (by decide) hxIn).1; omega)).trans (hSpr7L x hxIn)))).2.2.1.trans hDebMktL6
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s11, hImS, hRest⟩; have ⟨hA10_11, hSt10_11, hD10_11⟩ := im_acc_step mktK t.hm t.hfL t.hfS t.hfS (hSp10.mono (by omega)) ⟨hD5_10.oiLLeR', hD5_10.oiSLeR'⟩ hImS; have hMktSell11 := (slot5_acc t.hfL hIdxSell hA10_11).2.2.1.trans hMktSell10; have hSp11 : StackRoom s11 224 := hSt10_11.room_after (need := 224) hSp10
  have ⟨s12, hD11_12, hMktSell12, hFrL⟩ : ∃ s12, TradeCorePnlDelta mktK mData fLData fSData 192 s11 s12 ∧ readPubkey s12 (Program.legPtrAt fLData slotSell + LegOff.market) = mktK ∧ Program.freeLegIfEmpty fLData slotSell s12 = .ok () s' := by
    by_cases h1 : (execPrice != 0 && execPrice != s7.readU64 (mData + MktOff.markPrice)) = true
    · simp only [h1, ↓reduceIte] at hRest
      by_cases h2 : ((mode == 2 && decide (execPrice < s7.readU64 (mData + MktOff.markPrice))) || (mode == 3 && decide (execPrice > s7.readU64 (mData + MktOff.markPrice)))) = true
      · simp only [h2, ↓reduceIte] at hRest; rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s12, hImC, hT⟩; have ⟨hA11_12, _, hD11_12⟩ := im_acc_step mktK t.hm t.hfL t.hfS t.hfL (hSp11.mono (by omega)) ⟨hD10_11.oiLLeR', hD10_11.oiSLeR'⟩ hImC; exact ⟨s12, hD11_12, (slot5_acc t.hfL hIdxSell hA11_12).2.2.1.trans hMktSell11, hT⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hRest; exact ⟨s11, TradeCorePnlDelta.refl mktK mData fLData fSData 192 s11 ⟨hD10_11.oiLLeR', hD10_11.oiSLeR'⟩, hMktSell11, hRest⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hRest; exact ⟨s11, TradeCorePnlDelta.refl mktK mData fLData fSData 192 s11 ⟨hD10_11.oiLLeR', hD10_11.oiSLeR'⟩, hMktSell11, hRest⟩
  exact ((((hD05.trans hD5_10).trans hD10_11).trans hD11_12).trans (tradeCorePnlDelta_of_freeL mktK t.hm t.hfL t.hfS hIdxSell t.hMFL t.hLS (fun _ => hMktSell12) ⟨hD11_12.oiLLeR', hD11_12.oiSLeR'⟩ hFrL)).mono (by omega)
private theorem tradeCore_pnl_delta (mktK : Pubkey) {dData mData fLData fSData argsPtr : Ptr} {s s' : SvmState} (t : TradeDisj dData mData fLData fSData) (hmNW : (s.readU64 (argsPtr + 0)).toNat + 32 ≤ 2 ^ 64) (hMkHi : STACK_MEM_HI.toNat ≤ (s.readU64 (argsPtr + 0)).toNat) (hDisjMKL : spansDisjoint fLData PflOff.size (s.readU64 (argsPtr + 0)) 32) (hDisjMKS : spansDisjoint fSData PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (hMktK : readPubkey s (s.readU64 (argsPtr + 0)) = mktK) (hStAct : s.readU8 (mData + MktOff.status) = STATUS_ACTIVE) (hOiEq : (s.readU64 (mData + MktOff.oiLong)).toNat = (s.readU64 (mData + MktOff.oiShort)).toNat)
    (hPreOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData s) (hCohS : ∀ m, SvmPflMktCoherent m fSData s) (hNSL : SvmMktNoSatLoss mktK mData fLData s) (hNSS : SvmMktNoSatLoss mktK mData fSData s)
    (hSp : StackRoom s (tradeCoreStackNeed (s.readU8 (argsPtr + 8)))) (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') : TradeCorePnlDelta mktK mData fLData fSData (tradeCoreStackNeed (s.readU8 (argsPtr + 8))) s s' := by
  unfold Program.tradeCore at hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU8_ok hok; rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩; have hNeedGe41 : 41 ≤ tradeCoreStackNeed (s.readU8 (argsPtr + 8)) := by unfold tradeCoreStackNeed; split <;> omega
  have ⟨_, hAccClk, hStClk⟩ := getClockSlot_step curSlot s sClk (hSp.mono hNeedGe41) hClk; have hDClk := TradeCorePnlDelta.of_accMem mktK t.hm t.hfL t.hfS hAccClk hStClk hPreOi; have hSpClkRaw : StackRoom sClk (tradeCoreStackNeed (s.readU8 (argsPtr + 8)) - 40) := hStClk.room_after (need := tradeCoreStackNeed (s.readU8 (argsPtr + 8)) - 40) (hSp.mono (by omega)); have hok := bind_loadU64_ok hok
  have hMktK' : readPubkey sClk (s.readU64 (argsPtr + 0)) = mktK := (readPubkey_eq_of_memEqRange hmNW fun x hx => hAccClk x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans hMktK; have hOiClk : (sClk.readU64 (mData + MktOff.oiLong)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (sClk.readU64 (mData + MktOff.oiShort)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisShort)).toNat := ⟨hDClk.oiLLeR', hDClk.oiSLeR'⟩
  have hStClkAct : sClk.readU8 (mData + MktOff.status) = STATUS_ACTIVE := by rw [hDClk.statusEq]; exact hStAct
  by_cases hM0 : (s.readU8 (argsPtr + 8) == 0) = true
  · have hNeedEq : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) = 736 := by unfold tradeCoreStackNeed; rw [beq_iff_eq.mp hM0]; rfl
    have hSpClk : StackRoom sClk 696 := by rw [hNeedEq] at hSpClkRaw; exact hSpClkRaw
    simp only [hM0, ↓reduceIte] at hok; have ⟨_, hMode0⟩ := bind_require_ok hok; exact (hDClk.trans (tradeCore_mode0_pnl_delta mktK t hmNW hDisjMKL hDisjMKS hMktK' hStClkAct hOiClk (hDClk.cohL hCohL) (hDClk.cohS hCohS) (hDClk.noSatL hNSL) (hDClk.noSatS hNSS) hSpClk hMode0)).mono (by rw [hNeedEq]; omega)
  · have hModeNe0 : s.readU8 (argsPtr + 8) ≠ 0 := fun h => hM0 (beq_iff_eq.mpr h)
    have hNeedEq : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) = 704 := by unfold tradeCoreStackNeed; simp [hModeNe0]
    have hSpClk : StackRoom sClk 664 := by rw [hNeedEq] at hSpClkRaw; exact hSpClkRaw
    simp only [hM0, Bool.false_eq_true, ↓reduceIte] at hok; rcases ite_sol_cases hok with hMode1 | hNot01
    · have ⟨_, hMode1'⟩ := bind_require_ok hMode1; exact (hDClk.trans (tradeCore_mode1_pnl_delta mktK t hMktK' hStClkAct (hDClk.oiEq hOiEq) hOiClk (hDClk.cohL hCohL) (hDClk.cohS hCohS) (hDClk.noSatL hNSL) (hDClk.noSatS hNSS) hSpClk hMode1')).mono (by rw [hNeedEq]; omega)
    · by_cases hM23 : (s.readU8 (argsPtr + 8) == 2 || s.readU8 (argsPtr + 8) == 3) = true
      · simp only [hM23, ↓reduceIte] at hNot01; have ⟨_, hM23Body⟩ := bind_require_ok hNot01
        have hMode23Eq : s.readU8 (argsPtr + 8) = 2 ∨ s.readU8 (argsPtr + 8) = 3 := by simp only [Bool.or_eq_true, beq_iff_eq] at hM23; exact hM23
        have hM23Clean : tradeMode23Body dData mData fLData fSData (s.readU64 (argsPtr + 0)) (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) (s.readU64 (argsPtr + 32)) curSlot (s.readU8 (argsPtr + 8)) (sClk.readU64 (mData + MktOff.marketId)) sClk = .ok () s' := by
          unfold tradeMode23Body; rcases ite_sol_cases hM23Body with hAct | hWd
          · rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hAct with ⟨_, _, hT⟩; exact hT
          · exact hWd
        exact (hDClk.trans (tradeCore_mode23_pnl_delta mktK t hmNW hDisjMKS hMktK' hStClkAct hOiClk (hDClk.cohL hCohL) (hDClk.cohS hCohS) (hDClk.noSatL hNSL) (hDClk.noSatS hNSS) hSpClk hMode23Eq hM23Clean)).mono (by rw [hNeedEq]; omega)
      · simp only [hM23, Bool.false_eq_true, ↓reduceIte] at hNot01; unfold SolanaM.fail at hNot01; cases hNot01
private theorem readU8_writeU64_same_k (s : SvmState) (p v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64) : (s.writeU64 p v).readU8 p = v.toUInt8 := by
  have hNe : ∀ k : UInt64, 0 < k.toNat → k.toNat < 8 → p + k ≠ p := fun k hk1 hk2 heq => by have hAdd : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega); have hNat := congrArg UInt64.toNat heq; rw [hAdd] at hNat; omega
  have hNe41 : p + 4 + 1 ≠ p := by rw [UInt64.add_assoc]; exact hNe 5 (by decide) (by decide)
  have hNe42 : p + 4 + 2 ≠ p := by rw [UInt64.add_assoc]; exact hNe 6 (by decide) (by decide)
  have hNe421 : p + 4 + 2 + 1 ≠ p := by rw [UInt64.add_assoc, UInt64.add_assoc]; exact hNe 7 (by decide) (by decide)
  have hNe21 : p + 2 + 1 ≠ p := by rw [UInt64.add_assoc]; exact hNe 3 (by decide) (by decide)
  unfold SvmState.readU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8; simp only [beq_eq_false_iff_ne.mpr (hNe 1 (by decide) (by decide)).symm, beq_eq_false_iff_ne.mpr (hNe 2 (by decide) (by decide)).symm, beq_eq_false_iff_ne.mpr (hNe 4 (by decide) (by decide)).symm, beq_eq_false_iff_ne.mpr hNe41.symm, beq_eq_false_iff_ne.mpr hNe42.symm, beq_eq_false_iff_ne.mpr hNe421.symm, beq_eq_false_iff_ne.mpr hNe21.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  apply UInt8.toNat_inj.mp; change ((v.toNat % 2 ^ 32) % 2 ^ 16) % 2 ^ 8 = v.toNat % 2 ^ 8; rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 16), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32)]
private theorem cf_legCloseCapU64_k {mD fD mid : UInt64} {side : UInt8} {r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8) (h : Program.legCloseCapU64 mD fD mid side s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.legCloseCapU64 at h; rcases bind_pureM_ok (findLegLoop_pure fD mid 0) h with ⟨slot, _, h⟩; rcases ite_sol_cases h with h1 | h1; · rw [pure_ok_iff] at h1; rcases h1 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · have h1 := bind_loadU8_ok h1; rcases ite_sol_cases h1 with h2 | h2; · rw [pure_ok_iff] at h2; rcases h2 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
    · have h2 := bind_loadU64_ok h2; rcases ite_sol_cases h2 with h3 | h3; · rw [pure_ok_iff] at h3; rcases h3 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
      · have h3 := bind_loadU64_ok h3; have h3 := bind_loadU64_ok h3; rcases ite_sol_cases h3 with h4 | h4; · rw [pure_ok_iff] at h4; rcases h4 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
        · rcases ite_sol_cases h4 with h5 | h5; · rw [pure_ok_iff] at h5; rcases h5 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
          · rw [bind_ok_iff] at h5; rcases h5 with ⟨_, s1, hMd, hRet⟩; rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'; have ⟨_, _, hSp', hMem⟩ := Math.mulDiv64_ok_spec _ _ _ _ s s1 hSp.1 hMd; exact ⟨StackStep.of_mulDiv hSp hSp', fun x hx _ => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩
private theorem tradeFoot_disj_span {dData mData fLData fSData sp : Ptr} {w : UInt64} (t : TradeDisj dData mData fLData fSData) (hD : spansDisjoint dData DexOff.size sp w) (hM : spansDisjoint mData MktOff.size sp w) (hL : spansDisjoint fLData PflOff.size sp w) (hS : spansDisjoint fSData PflOff.size sp w) : ∀ x, inSpan sp w x → ¬ TradeCoreFootprint dData mData fLData fSData x := fun x hx hf => by
  have fD : ∀ {o w' : UInt64}, o.toNat + w'.toNat ≤ DexOff.size.toNat → inSpan (dData + o) w' x → False := fun hw h => not_inSpan_of_spansDisjoint hD hx (t.hd.inSpan_sub hw h)
  have fM : ∀ {o w' : UInt64}, o.toNat + w'.toNat ≤ MktOff.size.toNat → inSpan (mData + o) w' x → False := fun hw h => not_inSpan_of_spansDisjoint hM hx (t.hm.inSpan_sub hw h)
  exact hf.elim (fun h => fD (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fD (by decide) h) (fun h => h.elim (fun h => fD (by decide) h) (fun h => h.elim (fun h => fD (by decide) h)
    (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h)
    (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => fM (by decide) h) (fun h => h.elim (fun h => not_inSpan_of_spansDisjoint hL hx (h.subset_pfl t.hfL)) (fun h => not_inSpan_of_spansDisjoint hS hx (h.subset_pfl t.hfS))))))))))))))))))))
private theorem tradeNettedCore_pnl_delta (mktK : Pubkey) {dData mData fBuyer fSeller argsPtr : Ptr} {s s' : SvmState} (t : TradeDisj dData mData fBuyer fSeller) (hmNW : (s.readU64 (argsPtr + 0)).toNat + 32 ≤ 2 ^ 64) (hMkHi : STACK_MEM_HI.toNat ≤ (s.readU64 (argsPtr + 0)).toNat) (hDisjMKD : spansDisjoint dData DexOff.size (s.readU64 (argsPtr + 0)) 32) (hDisjMKM : spansDisjoint mData MktOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKB : spansDisjoint fBuyer PflOff.size (s.readU64 (argsPtr + 0)) 32) (hDisjMKS : spansDisjoint fSeller PflOff.size (s.readU64 (argsPtr + 0)) 32) (hMktK : readPubkey s (s.readU64 (argsPtr + 0)) = mktK) (hStAct : s.readU8 (mData + MktOff.status) = STATUS_ACTIVE)
    (hOiEq : (s.readU64 (mData + MktOff.oiLong)).toNat = (s.readU64 (mData + MktOff.oiShort)).toNat) (hPreOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hCohB : ∀ m, SvmPflMktCoherent m fBuyer s) (hCohS : ∀ m, SvmPflMktCoherent m fSeller s) (hNSB : SvmMktNoSatLoss mktK mData fBuyer s) (hNSS : SvmMktNoSatLoss mktK mData fSeller s)
    (hSp : StackRoom s 2232) (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') : TradeCorePnlDelta mktK mData fBuyer fSeller 2232 s s' := by
  let mktKeyPtr := s.readU64 (argsPtr + 0); have hMkNotFoot := tradeFoot_disj_span t hDisjMKD hDisjMKM hDisjMKB hDisjMKS; have hStackWrite : ∀ (subArgs off w : UInt64), subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + w.toNat ≤ 40 → 0 < w.toNat → ∀ x : UInt64, inSpan (subArgs + off) w x → x.toNat < STACK_MEM_HI.toNat := fun subArgs off w hSub hFit _ x hx => by
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt; have hAdd : (subArgs + off).toNat = subArgs.toNat + off.toNat := u64_add_toNat_noWrap (by omega); unfold inSpan at hx; rw [hAdd] at hx; omega
  have hStackStore64 : ∀ (subArgs off v : UInt64) (st : SvmState), subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + 8 ≤ 40 → AccMemUnchanged st (st.writeU64 (subArgs + off) v) := fun subArgs off v st hSub hFit x hx => by
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt; have hNW : (subArgs + off).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    exact mem_writeU64_outside_span st (subArgs + off) x v hNW fun hin => hx (hStackWrite subArgs off 8 hSub hFit (by decide) x hin)
  have hStackStore8 : ∀ (subArgs off : UInt64) (v : UInt8) (st : SvmState), subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + 1 ≤ 40 → AccMemUnchanged st (st.writeU8 (subArgs + off) v) := fun subArgs off v st hSub hFit x hx =>
    mem_writeU8_outside st (subArgs + off) x v fun hin => hx (hStackWrite subArgs off 1 hSub hFit (by decide) x hin)
  unfold Program.tradeNettedCore at hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok; rw [bind_ok_iff] at hok; rcases hok with ⟨closeB, s1, hCB, hok⟩; have ⟨hA1, hSt1⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT closeB s s1 (hSp.mono (by omega)) hCB
  have hD01 := TradeCorePnlDelta.of_accMem mktK t.hm t.hfL t.hfS hA1 hSt1 hPreOi; have hSp1 : StackRoom s1 2224 := hSt1.room_after (need := 2224) hSp; rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCS, hok⟩; have ⟨hA2, hSt2⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG closeS s1 s2 (hSp1.mono (by omega)) hCS
  have hD02 := hD01.trans (TradeCorePnlDelta.of_accMem mktK t.hm t.hfL t.hfS hA2 hSt2 ⟨hD01.oiLLeR', hD01.oiSLeR'⟩); have hSp2 : StackRoom s2 2216 := hSt2.room_after (need := 2216) hSp1; rw [bind_ok_iff] at hok; rcases hok with ⟨subArgs, s3a, hAlloc, hok⟩; rw [stackAlloc_ok_iff] at hAlloc; rcases hAlloc with ⟨hSubEq, hs3a⟩; subst s3a; have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign40] at hSubEq; subst hSubEq; have h40 : (40 : UInt64).toNat = 40 := rfl; have hSubNat : (s2.stackSp - 40).toNat = s2.stackSp.toNat - 40 := by rw [u64_sub_toNat_noWrap (by have := hSp2.1; omega), h40]
  have hSubBound : (s2.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hSp2.1; have := hSp2.2; omega
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW1, hok⟩; rw [storeU64_ok_iff] at hW1; rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW2, hok⟩; rw [storeU64_ok_iff] at hW2; rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hW3, hok⟩; rw [storeU64_ok_iff] at hW3; have hA23 : AccMemUnchanged s2 s3 :=
    have h1 : AccMemUnchanged s2 s3b := by rw [hW1]; exact hStackStore64 (s2.stackSp - 40) 0 _ _ hSubBound (by decide)
    have h2 : AccMemUnchanged s3b s3c := by rw [hW2]; exact hStackStore64 (s2.stackSp - 40) 24 _ s3b hSubBound (by decide)
    have h3 : AccMemUnchanged s3c s3 := by rw [hW3]; exact hStackStore64 (s2.stackSp - 40) 32 _ s3c hSubBound (by decide)
    (h1.trans h2).trans h3
  have hS3SpEq : s3.stackSp = s2.stackSp - 40 := by rw [hW3, hW2, hW1]; rfl
  have hSt23 : StackStep s2 s3 40 := by unfold StackStep; rw [hS3SpEq, hSubNat]; have := hSp2.1; omega
  have hD03 := hD02.trans (TradeCorePnlDelta.of_accMem mktK t.hm t.hfL t.hfS hA23 hSt23 ⟨hD02.oiLLeR', hD02.oiSLeR'⟩); have hSp3 : StackRoom s3 2176 := hSt23.room_after (need := 2176) hSp2; have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt; have h0 : (0 : UInt64).toNat = 0 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h9 : (9 : UInt64).toNat = 9 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl; have hSubAdd : ∀ off : UInt64, off.toNat ≤ 40 → ((s2.stackSp - 40) + off).toNat = (s2.stackSp - 40).toNat + off.toNat := fun _ ho => u64_add_toNat_noWrap (by omega)
  have hSubArg0_w : ∀ (off w : UInt64), 8 ≤ off.toNat → off.toNat + w.toNat ≤ 40 → 0 < w.toNat → ∀ x, inSpan ((s2.stackSp - 40) + 0) 8 x → ¬ inSpan ((s2.stackSp - 40) + off) w x := fun _ _ ho1 ho2 _ _ hx h => by
    unfold inSpan at hx h; rw [hSubAdd 0 (by decide)] at hx; rw [hSubAdd _ (by omega)] at h; omega
  have hSubArg8_w : ∀ (off w : UInt64), 16 ≤ off.toNat → off.toNat + w.toNat ≤ 40 → 0 < w.toNat → ¬ inSpan ((s2.stackSp - 40) + off) w ((s2.stackSp - 40) + 8) := fun _ _ ho1 ho2 _ h => by
    unfold inSpan at h; rw [hSubAdd _ (by omega), hSubAdd 8 (by decide)] at h; omega
  have hS3Arg0 : s3.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr := by
    rw [hW3, hW2, hW1]; rw [readU64_eq_of_memEqRange (by rw [hSubAdd 0 (by decide)]; omega) (fun x hx => (mem_writeU64_outside_span _ _ x _ (by rw [hSubAdd 32 (by decide)]; omega) (hSubArg0_w 32 8 (by decide) (by decide) (by decide) x hx)).trans (mem_writeU64_outside_span _ _ x _ (by rw [hSubAdd 24 (by decide)]; omega) (hSubArg0_w 24 8 (by decide) (by decide) (by decide) x hx)))]; exact SvmState.readU64_writeU64_same _ _ _
  have hCfArg0 : ∀ {sa sb : SvmState} {n}, CallerFramePres n sa sb → sa.stackSp.toNat ≤ (s2.stackSp - 40).toNat → sa.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr → sb.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr := fun hCf hSpLe hA0 => by
    have h0n : (0 : UInt64).toNat = 0 := rfl; have hP0 : ((s2.stackSp - 40) + 0).toNat = (s2.stackSp - 40).toNat := by rw [u64_add_toNat_noWrap (by rw [h0n]; omega), h0n, Nat.add_zero]
    exact (hCf.readU64_eq (by rw [hP0]; exact hSpLe) (by rw [hP0]; omega)).trans hA0
  have hTC_gen : ∀ {f1 f2 : Ptr} (tf : TradeDisj dData mData f1 f2) (hDK1 : spansDisjoint f1 PflOff.size mktKeyPtr 32) (hDK2 : spansDisjoint f2 PflOff.size mktKeyPtr 32) (v q : UInt64) (st se : SvmState) (nBefore : Nat) (ht : TradeCorePnlDelta mktK mData f1 f2 nBefore s st), st.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr → readPubkey st mktKeyPtr = mktK → StackRoom st 736 → st.stackSp.toNat ≤ (s2.stackSp - 40).toNat →
      (v = 0 ∨ v = 2 ∨ v = 3) → (∀ m, SvmPflMktCoherent m f1 s) → (∀ m, SvmPflMktCoherent m f2 s) → SvmMktNoSatLoss mktK mData f1 s → SvmMktNoSatLoss mktK mData f2 s →
      (∀ x, inSpan mktKeyPtr 32 x → ¬ TradeCoreFootprint dData mData f1 f2 x) →
      (do storeU64 (s2.stackSp - 40) 8 v; storeU64 (s2.stackSp - 40) 16 q; Program.tradeCore dData mData f1 f2 (s2.stackSp - 40)) st = .ok () se →
      TradeCorePnlDelta mktK mData f1 f2 (nBefore + tradeCoreStackNeed (v.toUInt8)) s se ∧ se.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr ∧ readPubkey se mktKeyPtr = mktK ∧ se.stackSp.toNat ≤ (s2.stackSp - 40).toNat ∧ StackStep st se (tradeCoreStackNeed (v.toUInt8)) := fun {f1 f2} tf hDK1 hDK2 v q st se nBefore ht hArg0 hMkSt hSpSt hSpLe hv hC1 hC2 hN1 hN2 hNotF hvRun => by
    rw [bind_ok_iff] at hvRun; rcases hvRun with ⟨_, sa, hW1, hvRun⟩; rw [storeU64_ok_iff] at hW1; rw [bind_ok_iff] at hvRun; rcases hvRun with ⟨_, sb, hW2, hTC⟩; rw [storeU64_ok_iff] at hW2; have hAw : AccMemUnchanged st sb :=
      have h1 : AccMemUnchanged st sa := by rw [hW1]; exact hStackStore64 _ 8 v st hSubBound (by decide)
      have h2 : AccMemUnchanged sa sb := by rw [hW2]; exact hStackStore64 _ 16 q sa hSubBound (by decide)
      h1.trans h2
    have hSbSpEq : sb.stackSp = st.stackSp := by rw [hW2, hW1]; rfl
    have hStW : StackStep st sb 0 := by unfold StackStep; rw [hSbSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have hDb := ht.trans (TradeCorePnlDelta.of_accMem mktK tf.hm tf.hfL tf.hfS hAw hStW ⟨ht.oiLLeR', ht.oiSLeR'⟩); have hSbArg0 : sb.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr := by
      rw [hW2, hW1, readU64_eq_of_memEqRange (by rw [hSubAdd 0 (by decide)]; omega) (fun x hx => (mem_writeU64_outside_span _ _ x q (by rw [hSubAdd 16 (by decide)]; omega) (hSubArg0_w 16 8 (by decide) (by decide) (by decide) x hx)).trans (mem_writeU64_outside_span st _ x v (by rw [hSubAdd 8 (by decide)]; omega) (hSubArg0_w 8 8 (by decide) (by decide) (by decide) x hx))), hArg0]
    have hSbMode : sb.readU8 ((s2.stackSp - 40) + 8) = v.toUInt8 := by rw [hW2, hW1]; change ((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU64 ((s2.stackSp - 40) + 16) q).mem ((s2.stackSp - 40) + 8) = _; rw [mem_writeU64_outside_span _ _ _ q (by rw [hSubAdd 16 (by decide)]; omega) (hSubArg8_w 16 8 (by decide) (by decide) (by decide))]; exact readU8_writeU64_same_k st ((s2.stackSp - 40) + 8) v (by rw [hSubAdd 8 (by decide)]; omega)
    have hSbMk : readPubkey sb mktKeyPtr = mktK := (readPubkey_eq_of_memEqRange hmNW fun x hx => hAw x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans hMkSt; have hNeedLt : tradeCoreStackNeed (sb.readU8 ((s2.stackSp - 40) + 8)) ≤ 736 := by rw [hSbMode]; rcases hv with rfl | rfl | rfl <;> decide
    have hSpSb : StackRoom sb 736 := by unfold StackRoom at hSpSt ⊢; rw [hSbSpEq]; exact hSpSt
    have hTCK := kernel_tradeCore_spec dData mData f1 f2 (s2.stackSp - 40) sb se tf.hd tf.hm tf.hfL tf.hfS tf.hDM tf.hDFL tf.hDFS tf.hMFL tf.hMFS tf.hLS (hSpSb.mono (by omega)) hTC; have hCfTC := cf_tradeCore tf.hd tf.hm tf.hfL tf.hfS (hSpSb.mono hNeedLt) hTC; have hDTC := tradeCore_pnl_delta mktK tf (by rw [hSbArg0]; exact hmNW) (by rw [hSbArg0]; exact hMkHi) (by rw [hSbArg0]; exact hDK1) (by rw [hSbArg0]; exact hDK2)
      (by rw [hSbArg0]; exact hSbMk) (by rw [hDb.statusEq]; exact hStAct) (hDb.oiEq hOiEq) ⟨hDb.oiLLeR', hDb.oiSLeR'⟩ (hDb.cohL hC1) (hDb.cohS hC2) (hDb.noSatL hN1) (hDb.noSatS hN2) (hSpSb.mono hNeedLt) hTC
    rw [hSbMode] at hDTC; have hSeMk : readPubkey se mktKeyPtr = mktK := (readPubkey_eq_of_memEqRange hmNW fun x hx => hTCK.core.memOut x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega) (hNotF x hx)).trans hSbMk; exact ⟨(hDb.trans hDTC).mono (by omega), hCfArg0 hCfTC (by rw [hSbSpEq]; exact hSpLe) hSbArg0, hSeMk,
      Nat.le_trans (by have := hDTC.st.2; rw [hSbSpEq] at this; exact this) hSpLe, by have := hDTC.st; unfold StackStep at this ⊢; rw [hSbSpEq] at this; exact this⟩
  have hPhase3 : ∀ (rem2 : UInt64) (st : SvmState), TradeCorePnlDelta mktK mData fBuyer fSeller 1496 s st → st.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr → readPubkey st mktKeyPtr = mktK → StackRoom st 736 → st.stackSp.toNat ≤ (s2.stackSp - 40).toNat → (if rem2 > 0 then do storeU64 (s2.stackSp - 40) 8 0; storeU64 (s2.stackSp - 40) 16 rem2; Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40) else pure ()) st = .ok () s' →
      TradeCorePnlDelta mktK mData fBuyer fSeller 2232 s s' := fun rem2 st hDSt hArg0 hMkSt hSpSt hSpLe hStep => by
    rcases ite_sol_cases hStep with hPos | hZero
    · exact (hTC_gen t hDisjMKB hDisjMKS 0 rem2 st s' 1496 hDSt hArg0 hMkSt (hSpSt.mono (by omega)) hSpLe (Or.inl rfl) hCohB hCohS hNSB hNSS hMkNotFoot hPos).1.mono (by simp [tradeCoreStackNeed])
    · rw [pure_ok_iff] at hZero; rcases hZero with ⟨_, hs'⟩; subst s'; exact hDSt.mono (by omega)
  have hPhase2 : ∀ (rem1 : UInt64) (st : SvmState), TradeCorePnlDelta mktK mData fBuyer fSeller 776 s st → st.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr → readPubkey st mktKeyPtr = mktK → StackRoom st 1456 → st.stackSp.toNat ≤ (s2.stackSp - 40).toNat → (if rem1 > 0 then do
        let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG; let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
        if remS > 0 then do
          storeU64 (s2.stackSp - 40) 8 2; storeU64 (s2.stackSp - 40) 16 (if rem1 < remS then rem1 else remS); Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40)
          if rem1 - (if rem1 < remS then rem1 else remS) > 0 then do storeU64 (s2.stackSp - 40) 8 0; storeU64 (s2.stackSp - 40) 16 (rem1 - (if rem1 < remS then rem1 else remS)); Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40) else pure ()
        else if remB > 0 then do
          storeU64 (s2.stackSp - 40) 8 3; storeU64 (s2.stackSp - 40) 16 (if rem1 < remB then rem1 else remB); Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          if rem1 - (if rem1 < remB then rem1 else remB) > 0 then do storeU64 (s2.stackSp - 40) 8 0; storeU64 (s2.stackSp - 40) 16 (rem1 - (if rem1 < remB then rem1 else remB)); Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40) else pure ()
        else if rem1 > 0 then do storeU64 (s2.stackSp - 40) 8 0; storeU64 (s2.stackSp - 40) 16 rem1; Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40) else pure ()
      else if rem1 > 0 then do storeU64 (s2.stackSp - 40) 8 0; storeU64 (s2.stackSp - 40) 16 rem1; Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40) else pure ()) st = .ok () s' →
      TradeCorePnlDelta mktK mData fBuyer fSeller 2232 s s' := fun rem1 st hDSt hArg0 hMkSt hSpSt hSpLe hStep => by
    rcases ite_sol_cases hStep with hPos | hZero
    · rw [bind_ok_iff] at hPos; rcases hPos with ⟨remS, sa, hRS, hPos⟩
      have hCfa := cf_legCloseCapU64_k (hSpSt.mono (by omega)) hRS; have ⟨hAa, hSta⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG remS st sa (hSpSt.mono (by omega)) hRS; have hDsa := hDSt.trans (TradeCorePnlDelta.of_accMem mktK t.hm t.hfL t.hfS hAa hSta ⟨hDSt.oiLLeR', hDSt.oiSLeR'⟩); have hSpa : StackRoom sa 1448 := hSta.room_after (need := 1448) hSpSt; rw [bind_ok_iff] at hPos; rcases hPos with ⟨remB, sb, hRB, hPos⟩
      have hCfb := cf_legCloseCapU64_k (hSpa.mono (by omega)) hRB; have ⟨hAb, hStb⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT remB sa sb (hSpa.mono (by omega)) hRB; have hDsb := hDsa.trans (TradeCorePnlDelta.of_accMem mktK t.hm t.hfL t.hfS hAb hStb ⟨hDsa.oiLLeR', hDsa.oiSLeR'⟩); have hSpb : StackRoom sb 1440 := hStb.room_after (need := 1440) hSpa; have hSpLeB : sb.stackSp.toNat ≤ (s2.stackSp - 40).toNat := by have := hSta.2; have := hStb.2; omega
      have hArg0b := hCfArg0 (hCfa.trans hCfb) hSpLe hArg0; have hMkb : readPubkey sb mktKeyPtr = mktK := (readPubkey_eq_of_memEqRange hmNW fun x hx => (hAa.trans hAb) x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans hMkSt; rcases ite_sol_cases hPos with hS | hNotS
      · rw [bind_ok_iff] at hS; rcases hS with ⟨_, sc, hW1, hS⟩; rw [storeU64_ok_iff] at hW1; rw [bind_ok_iff] at hS; rcases hS with ⟨_, sd, hW2, hS⟩; rw [storeU64_ok_iff] at hW2; rw [bind_ok_iff] at hS; rcases hS with ⟨_, se, hTC, hTail⟩
        have hRun2 : (do storeU64 (s2.stackSp - 40) 8 2; storeU64 (s2.stackSp - 40) 16 (if rem1 < remS then rem1 else remS); Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40)) sb = .ok () se := by rw [bind_ok_iff]; refine ⟨(), sc, (storeU64_ok_iff ..).mpr hW1, ?_⟩; rw [bind_ok_iff]; exact ⟨(), sd, (storeU64_ok_iff ..).mpr hW2, hTC⟩
        have ⟨hDse, hArg0e, hMke, hSpLeE, hStSe⟩ := hTC_gen t.symm_pfl hDisjMKS hDisjMKB 2 _ sb se 792 (hDsb.symm_pfl.mono (by omega)) hArg0b hMkb (hSpb.mono (by omega)) hSpLeB (Or.inr (Or.inl rfl)) hCohS hCohB hNSS hNSB (fun x hx hf => hMkNotFoot x hx hf.symm_pfl) hRun2; have hStSe704 : StackStep sb se 704 := by have hN2 : tradeCoreStackNeed (2 : UInt64).toUInt8 = 704 := rfl; rwa [hN2] at hStSe
        exact hPhase3 _ se (hDse.symm_pfl.mono (by simp [tradeCoreStackNeed])) hArg0e hMke (hStSe704.room_after (need := 736) hSpb) hSpLeE hTail
      · rcases ite_sol_cases hNotS with hB | hSkip
        · rw [bind_ok_iff] at hB; rcases hB with ⟨_, sc, hW1, hB⟩; rw [storeU64_ok_iff] at hW1; rw [bind_ok_iff] at hB; rcases hB with ⟨_, sd, hW2, hB⟩; rw [storeU64_ok_iff] at hW2; rw [bind_ok_iff] at hB; rcases hB with ⟨_, se, hTC, hTail⟩
          have hRun3 : (do storeU64 (s2.stackSp - 40) 8 3; storeU64 (s2.stackSp - 40) 16 (if rem1 < remB then rem1 else remB); Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)) sb = .ok () se := by rw [bind_ok_iff]; refine ⟨(), sc, (storeU64_ok_iff ..).mpr hW1, ?_⟩; rw [bind_ok_iff]; exact ⟨(), sd, (storeU64_ok_iff ..).mpr hW2, hTC⟩
          have ⟨hDse, hArg0e, hMke, hSpLeE, hStSe⟩ := hTC_gen t hDisjMKB hDisjMKS 3 _ sb se 792 (hDsb.mono (by omega)) hArg0b hMkb (hSpb.mono (by omega)) hSpLeB (Or.inr (Or.inr rfl)) hCohB hCohS hNSB hNSS hMkNotFoot hRun3; have hStSe704 : StackStep sb se 704 := by have hN3 : tradeCoreStackNeed (3 : UInt64).toUInt8 = 704 := rfl; rwa [hN3] at hStSe
          exact hPhase3 _ se (hDse.mono (by simp [tradeCoreStackNeed])) hArg0e hMke (hStSe704.room_after (need := 736) hSpb) hSpLeE hTail
        · exact hPhase3 rem1 sb (hDsb.mono (by omega)) hArg0b hMkb (hSpb.mono (by omega)) hSpLeB hSkip
    · exact hPhase3 rem1 st (hDSt.mono (by omega)) hArg0 hMkSt (hSpSt.mono (by omega)) hSpLe hZero
  rcases ite_sol_cases hok with hBoth | hNoBoth
  · rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4a, hW1, hBoth⟩; rw [storeU64_ok_iff] at hW1; rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4b, hW2, hBoth⟩; rw [storeU8_ok_iff] at hW2
    rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4c, hW3, hBoth⟩; rw [storeU64_ok_iff] at hW3; rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4, hTC1, hTail⟩; have hAw : AccMemUnchanged s3 s4c :=
      have h1 : AccMemUnchanged s3 s4a := by rw [hW1]; exact hStackStore64 _ 8 1 s3 hSubBound (by decide)
      have h2 : AccMemUnchanged s4a s4b := by rw [hW2]; exact hStackStore8 _ 9 _ s4a hSubBound (by decide)
      have h3 : AccMemUnchanged s4b s4c := by rw [hW3]; exact hStackStore64 _ 16 _ s4b hSubBound (by decide)
      (h1.trans h2).trans h3
    have h4cSpEq : s4c.stackSp = s3.stackSp := by rw [hW3, hW2, hW1]; rfl
    have hStW : StackStep s3 s4c 0 := by unfold StackStep; rw [h4cSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have hD04c := hD03.trans (TradeCorePnlDelta.of_accMem mktK t.hm t.hfL t.hfS hAw hStW ⟨hD03.oiLLeR', hD03.oiSLeR'⟩); have hSp4c : StackRoom s4c 2176 := hStW.room_after (need := 2176) hSp3; have h4cArg0 : s4c.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr := by
      rw [hW3, hW2, hW1, readU64_eq_of_memEqRange (by rw [hSubAdd 0 (by decide)]; omega) (fun x hx => (mem_writeU64_outside_span _ _ x _ (by rw [hSubAdd 16 (by decide)]; omega) (hSubArg0_w 16 8 (by decide) (by decide) (by decide) x hx)).trans ((mem_writeU8_ne _ _ x _ fun heq => by unfold inSpan at hx; rw [heq, hSubAdd 0 (by decide), hSubAdd 9 (by decide)] at hx; omega).trans
         (mem_writeU64_outside_span s3 _ x _ (by rw [hSubAdd 8 (by decide)]; omega) (hSubArg0_w 8 8 (by decide) (by decide) (by decide) x hx)))), hS3Arg0]
    have hMode1 : s4c.readU8 ((s2.stackSp - 40) + 8) = 1 := by
      rw [hW3, hW2, hW1]; change (((s3.writeU64 ((s2.stackSp - 40) + 8) 1).writeU8 ((s2.stackSp - 40) + 9) _).writeU64 ((s2.stackSp - 40) + 16) _).mem ((s2.stackSp - 40) + 8) = _; rw [mem_writeU64_outside_span _ _ _ _ (by rw [hSubAdd 16 (by decide)]; omega) (hSubArg8_w 16 8 (by decide) (by decide) (by decide)), mem_writeU8_ne _ _ _ _ fun heq => by have := congrArg UInt64.toNat heq; rw [hSubAdd 9 (by decide), hSubAdd 8 (by decide)] at this; omega]
      exact readU8_writeU64_same_k s3 ((s2.stackSp - 40) + 8) 1 (by rw [hSubAdd 8 (by decide)]; omega)
    have hMk4c : readPubkey s4c mktKeyPtr = mktK := (readPubkey_eq_of_memEqRange hmNW fun x hx => hAw x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans
      ((readPubkey_eq_of_memEqRange hmNW fun x hx => (hA1.trans (hA2.trans hA23)) x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans hMktK)
    have hNeed1 : tradeCoreStackNeed (s4c.readU8 ((s2.stackSp - 40) + 8)) = 704 := by unfold tradeCoreStackNeed; rw [hMode1]; rfl
    have hTCK1 := kernel_tradeCore_spec dData mData fSeller fBuyer (s2.stackSp - 40) s4c s4 t.hd t.hm t.hfS t.hfL t.hDM t.hDFS t.hDFL t.hMFS t.hMFL (spansDisjoint_symm t.hLS) (hSp4c.mono (by omega)) hTC1; have hCfTC1 := cf_tradeCore t.hd t.hm t.hfS t.hfL (by rw [hNeed1]; exact hSp4c.mono (by omega)) hTC1; have hPTC1 := (tradeCore_pnl_delta mktK t.symm_pfl (by rw [h4cArg0]; exact hmNW) (by rw [h4cArg0]; exact hMkHi) (by rw [h4cArg0]; exact hDisjMKS) (by rw [h4cArg0]; exact hDisjMKB)
      (by rw [h4cArg0]; exact hMk4c) (by rw [hD04c.statusEq]; exact hStAct) (hD04c.oiEq hOiEq) ⟨hD04c.oiLLeR', hD04c.oiSLeR'⟩ (hD04c.cohS hCohS) (hD04c.cohL hCohB) (hD04c.noSatS hNSS) (hD04c.noSatL hNSB)
      (by rw [hNeed1]; exact hSp4c.mono (by omega)) hTC1).symm_pfl
    rw [hNeed1] at hPTC1; have hSpLe4c : s4c.stackSp.toNat ≤ (s2.stackSp - 40).toNat := by rw [h4cSpEq, hS3SpEq]; exact Nat.le_refl _
    have hSpLe4 : s4.stackSp.toNat ≤ (s2.stackSp - 40).toNat := by have h4 := hPTC1.st.2; rw [h4cSpEq, hS3SpEq] at h4; exact h4
    have hS4Mk : readPubkey s4 mktKeyPtr = mktK := (readPubkey_eq_of_memEqRange hmNW fun x hx => hTCK1.core.memOut x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega) (fun hf => hMkNotFoot x hx hf.symm_pfl)).trans hMk4c; exact hPhase2 _ s4 ((hD04c.trans hPTC1).mono (by omega)) (hCfArg0 hCfTC1 hSpLe4c h4cArg0) hS4Mk (hPTC1.st.room_after (need := 1456) (hSp4c.mono (by omega))) hSpLe4 hTail
  · have hMk3 : readPubkey s3 mktKeyPtr = mktK := (readPubkey_eq_of_memEqRange hmNW fun x hx => (hA1.trans (hA2.trans hA23)) x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans hMktK; exact hPhase2 _ s3 (hD03.mono (by omega)) hS3Arg0 hMk3 (hSp3.mono (by omega)) (by rw [hS3SpEq]; exact Nat.le_refl _) hNoBoth

/-- **Kernel 5a (`tradeCore_preserves_svmPnlSolvent`)**. -/
theorem tradeCore_preserves_svmPnlSolvent (dData mData fLData fSData argsPtr : UInt64) (mktK : Pubkey) (s s' : SvmState) (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size) (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size) (hmNW : (s.readU64 (argsPtr + 0)).toNat + 32 ≤ 2 ^ 64) (hMkHi : STACK_MEM_HI.toNat ≤ (s.readU64 (argsPtr + 0)).toNat)
    (hDisjMKL : spansDisjoint fLData PflOff.size (s.readU64 (argsPtr + 0)) 32) (hDisjMKS : spansDisjoint fSData PflOff.size (s.readU64 (argsPtr + 0)) 32) (hMktK : readPubkey s (s.readU64 (argsPtr + 0)) = mktK) (hStAct : s.readU8 (mData + MktOff.status) = STATUS_ACTIVE)
    (hOiEq : (s.readU64 (mData + MktOff.oiLong)).toNat = (s.readU64 (mData + MktOff.oiShort)).toNat) (hOiL : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat) (hOiS : (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hAdlL : (s.readU64 (mData + MktOff.rawBasisLong)).toNat * (s.readU64 (mData + MktOff.adlLong)).toNat ≤ (s.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat)
    (hAdlS : (s.readU64 (mData + MktOff.rawBasisShort)).toNat * (s.readU64 (mData + MktOff.adlShort)).toNat ≤ (s.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData s) (hCohS : ∀ m, SvmPflMktCoherent m fSData s) (hNSL : SvmMktNoSatLoss mktK mData fLData s) (hNSS : SvmMktNoSatLoss mktK mData fSData s) (hSp : StackRoom s 736) (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) ∧ StackStep s s' 736 ∧ s'.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧ s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong) ∧ s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort) ∧
    s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧ (s'.readU64 (mData + MktOff.oiLong)).toNat = (s'.readU64 (mData + MktOff.oiShort)).toNat ∧
    (s'.readU64 (mData + MktOff.oiLong)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s'.readU64 (mData + MktOff.oiShort)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisLong)).toNat * (s'.readU64 (mData + MktOff.adlLong)).toNat ≤ (s'.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisShort)).toNat * (s'.readU64 (mData + MktOff.adlShort)).toNat ≤ (s'.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat ∧ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktK SIDE_LONG fLData s + svmPflSideRaw mktK SIDE_LONG fSData s =
      (s.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktK SIDE_LONG fLData s' + svmPflSideRaw mktK SIDE_LONG fSData s' ∧ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktK SIDE_SHORT fLData s + svmPflSideRaw mktK SIDE_SHORT fSData s =
      (s.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktK SIDE_SHORT fLData s' + svmPflSideRaw mktK SIDE_SHORT fSData s' ∧
    svmMktPoolNetInt mData s' + svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fLData s' + svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fSData s' +
      svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fLData s' + svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fSData s' ≥
    svmMktPoolNetInt mData s + svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fLData s + svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fSData s +
      svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fLData s + svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fSData s ∧ (∀ m, SvmPflMktCoherent m fLData s') ∧ (∀ m, SvmPflMktCoherent m fSData s') ∧
    SvmMktNoSatLoss mktK mData fLData s' ∧ SvmMktNoSatLoss mktK mData fSData s' ∧ OtherPubkeyLegsEq mktK fLData s s' ∧ OtherPubkeyLegsEq mktK fSData s s' := by
  have hNeedLe : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) ≤ 736 := by unfold tradeCoreStackNeed; split <;> omega
  have hK := kernel_tradeCore_spec dData mData fLData fSData argsPtr s s' hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp hok; have hD := (tradeCore_pnl_delta mktK ⟨hd, hm, hfL, hfS, hDM, hDFL, hDFS, hMFL, hMFS, hLS⟩ hmNW hMkHi hDisjMKL hDisjMKS hMktK hStAct hOiEq ⟨hOiL, hOiS⟩ hCohL hCohS hNSL hNSS (hSp.mono hNeedLe) hok).mono hNeedLe; have hSc := hD.scale ⟨hAdlL, hAdlS⟩
  exact ⟨hK.core.memOut, hK.core.st, hD.statusEq.trans hStAct, hD.kLongEq, hD.kShortEq, hD.midEq, hD.oiEq hOiEq, hD.oiLLeR', hD.oiSLeR', hSc.1, hSc.2, hD.sumL, hD.sumS, hD.pnlSlack, hD.cohL hCohL, hD.cohS hCohS, hD.noSatL hNSL, hD.noSatS hNSS, hD.othL, hD.othS⟩

/-- **Kernel 5b (`tradeNettedCore_preserves_svmPnlSolvent`)**. -/
theorem tradeNettedCore_preserves_svmPnlSolvent (dData mData fBuyer fSeller argsPtr : UInt64) (mktK : Pubkey) (s s' : SvmState) (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size) (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size) (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size) (hmNW : (s.readU64 (argsPtr + 0)).toNat + 32 ≤ 2 ^ 64) (hMkHi : STACK_MEM_HI.toNat ≤ (s.readU64 (argsPtr + 0)).toNat)
    (hDisjMKD : spansDisjoint dData DexOff.size (s.readU64 (argsPtr + 0)) 32) (hDisjMKM : spansDisjoint mData MktOff.size (s.readU64 (argsPtr + 0)) 32) (hDisjMKB : spansDisjoint fBuyer PflOff.size (s.readU64 (argsPtr + 0)) 32) (hDisjMKS : spansDisjoint fSeller PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (hMktK : readPubkey s (s.readU64 (argsPtr + 0)) = mktK) (hStAct : s.readU8 (mData + MktOff.status) = STATUS_ACTIVE) (hOiEq : (s.readU64 (mData + MktOff.oiLong)).toNat = (s.readU64 (mData + MktOff.oiShort)).toNat) (hOiL : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat)
    (hOiS : (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat) (hAdlL : (s.readU64 (mData + MktOff.rawBasisLong)).toNat * (s.readU64 (mData + MktOff.adlLong)).toNat ≤ (s.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat)
    (hAdlS : (s.readU64 (mData + MktOff.rawBasisShort)).toNat * (s.readU64 (mData + MktOff.adlShort)).toNat ≤ (s.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat)
    (hCohB : ∀ m, SvmPflMktCoherent m fBuyer s) (hCohS : ∀ m, SvmPflMktCoherent m fSeller s) (hNSB : SvmMktNoSatLoss mktK mData fBuyer s) (hNSS : SvmMktNoSatLoss mktK mData fSeller s) (hSp : StackRoom s 2232) (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fBuyer fSeller)) ∧ StackStep s s' 2232 ∧ s'.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧ s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong) ∧ s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort) ∧
    s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧ (s'.readU64 (mData + MktOff.oiLong)).toNat = (s'.readU64 (mData + MktOff.oiShort)).toNat ∧
    (s'.readU64 (mData + MktOff.oiLong)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat ∧ (s'.readU64 (mData + MktOff.oiShort)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisLong)).toNat * (s'.readU64 (mData + MktOff.adlLong)).toNat ≤ (s'.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisShort)).toNat * (s'.readU64 (mData + MktOff.adlShort)).toNat ≤ (s'.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat ∧ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktK SIDE_LONG fBuyer s + svmPflSideRaw mktK SIDE_LONG fSeller s =
      (s.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktK SIDE_LONG fBuyer s' + svmPflSideRaw mktK SIDE_LONG fSeller s' ∧ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktK SIDE_SHORT fBuyer s + svmPflSideRaw mktK SIDE_SHORT fSeller s =
      (s.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktK SIDE_SHORT fBuyer s' + svmPflSideRaw mktK SIDE_SHORT fSeller s' ∧
    svmMktPoolNetInt mData s' + svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fBuyer s' + svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fSeller s' +
      svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fBuyer s' + svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fSeller s' ≥
    svmMktPoolNetInt mData s + svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fBuyer s + svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fSeller s +
      svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fBuyer s + svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fSeller s ∧ (∀ m, SvmPflMktCoherent m fBuyer s') ∧ (∀ m, SvmPflMktCoherent m fSeller s') ∧
    SvmMktNoSatLoss mktK mData fBuyer s' ∧ SvmMktNoSatLoss mktK mData fSeller s' ∧ OtherPubkeyLegsEq mktK fBuyer s s' ∧ OtherPubkeyLegsEq mktK fSeller s s' := by
  have hK := kernel_tradeNettedCore_spec dData mData fBuyer fSeller argsPtr s s' hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSp hok; have hD := tradeNettedCore_pnl_delta mktK ⟨hd, hm, hfB, hfS, hDM, hDFB, hDFS, hMFB, hMFS, hBS⟩ hmNW hMkHi hDisjMKD hDisjMKM hDisjMKB hDisjMKS hMktK hStAct hOiEq ⟨hOiL, hOiS⟩ hCohB hCohS hNSB hNSS hSp hok; have hSc := hD.scale ⟨hAdlL, hAdlS⟩
  exact ⟨hK.core.memOut, hK.core.st, hD.statusEq.trans hStAct, hD.kLongEq, hD.kShortEq, hD.midEq, hD.oiEq hOiEq, hD.oiLLeR', hD.oiSLeR', hSc.1, hSc.2, hD.sumL, hD.sumS, hD.pnlSlack, hD.cohL hCohB, hD.cohS hCohS, hD.noSatL hNSB, hD.noSatS hNSS, hD.othL, hD.othS⟩

end Percolator.Verify.PnlSolventKernels
