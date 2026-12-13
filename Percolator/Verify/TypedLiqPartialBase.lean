/-
  Core kernel helpers for Issue #137 (partial liquidation remainder rule and no-loop).
  Proves `MarginFieldsEq`, partial-guard extraction on `liqPostFresh`, and isolated-firewall
  self-sufficiency of `lockRebal`.
-/
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedLiqId
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl

namespace Percolator.Verify.TypedLiqPartialBase

/-- Market fields that determine a leg's effective quantity, margin floor, fee rate, `kSide`, and `marketId`. -/
structure MarginFieldsEq (M1 M2 : Market) : Prop where
  marketId      : M2.marketId = M1.marketId
  markPrice     : M2.markPrice = M1.markPrice
  mmBps         : M2.mmBps = M1.mmBps
  liqFeeBps     : M2.liqFeeBps = M1.liqFeeBps
  minMm         : M2.minMm = M1.minMm
  oiLong        : M2.oiLong = M1.oiLong
  oiShort       : M2.oiShort = M1.oiShort
  rawBasisLong  : M2.rawBasisLong = M1.rawBasisLong
  rawBasisShort : M2.rawBasisShort = M1.rawBasisShort
  kLong         : M2.kLong = M1.kLong
  kShort        : M2.kShort = M1.kShort

theorem MarginFieldsEq.refl (M : Market) : MarginFieldsEq M M :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem MarginFieldsEq.trans {M1 M2 M3 : Market}
    (h1 : MarginFieldsEq M1 M2) (h2 : MarginFieldsEq M2 M3) : MarginFieldsEq M1 M3 :=
  ⟨h2.marketId.trans h1.marketId, h2.markPrice.trans h1.markPrice, h2.mmBps.trans h1.mmBps,
   h2.liqFeeBps.trans h1.liqFeeBps, h2.minMm.trans h1.minMm, h2.oiLong.trans h1.oiLong,
   h2.oiShort.trans h1.oiShort, h2.rawBasisLong.trans h1.rawBasisLong,
   h2.rawBasisShort.trans h1.rawBasisShort, h2.kLong.trans h1.kLong, h2.kShort.trans h1.kShort⟩

def sideOi (side : UInt8) (M : Market) : UInt64 :=
  if side = SIDE_LONG then M.oiLong else M.oiShort

def sideRaw (side : UInt8) (M : Market) : UInt64 :=
  if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort

def sideK (side : UInt8) (M : Market) : UInt64 :=
  if side = SIDE_LONG then M.kLong else M.kShort

def effQtyCeilNat (rawB oi raw : Nat) : Nat :=
  if raw = 0 then 0 else if raw ≤ oi then rawB else (rawB * oi + raw - 1) / raw

def legCloseCapNat (rawB oi raw : Nat) : Nat :=
  if raw = 0 then 0 else if raw ≤ oi then rawB else rawB * oi / raw

theorem MarginFieldsEq.effNat_eq {M1 M2 : Market} (h : MarginFieldsEq M1 M2) (L : Leg) :
    effNat L M2 = effNat L M1 := by
  unfold effNat
  rw [h.oiLong, h.oiShort, h.rawBasisLong, h.rawBasisShort]

theorem MarginFieldsEq.newMarginNat_eq {M1 M2 : Market} (h : MarginFieldsEq M1 M2) (L : Leg) :
    newMarginNat L M2 M2.mmBps = newMarginNat L M1 M1.mmBps := by
  unfold newMarginNat
  rw [h.effNat_eq L, h.oiLong, h.oiShort, h.rawBasisLong, h.rawBasisShort,
    h.markPrice, h.mmBps, h.minMm]

theorem MarginFieldsEq.sideK_eq {M1 M2 : Market} (h : MarginFieldsEq M1 M2) (side : UInt8) :
    sideK side M2 = sideK side M1 := by
  unfold sideK
  rw [h.kLong, h.kShort]

private theorem u64_le_of_not_gt {a b : UInt64} (h : ¬ a > b) : a.toNat ≤ b.toNat := by
  have hlt : ¬ b < a := h
  rw [UInt64.lt_iff_toNat_lt] at hlt
  omega

/-- `lockRebal` conserves `capital + lockedMm` and leaves the leg's own firewall
    self-sufficient (`newMm ≤ lockedMm' + posPnl`) whenever `newMm ≤ cap + oldLock + posPnl`. -/
theorem lockRebal_post_ge (oldLock newMm cap tlm : UInt64) (posPnl : Nat)
    (hCapFit : cap.toNat + oldLock.toNat < 2 ^ 64)
    (hEq : newMm.toNat ≤ cap.toNat + oldLock.toNat + posPnl) :
    (lockRebal oldLock newMm cap tlm).2.1.toNat + (lockRebal oldLock newMm cap tlm).1.toNat =
      cap.toNat + oldLock.toNat ∧
    newMm.toNat ≤ (lockRebal oldLock newMm cap tlm).1.toNat + posPnl := by
  unfold lockRebal minU
  by_cases hA : oldLock > newMm
  · simp only [hA, ↓reduceIte]
    have hgt : newMm.toNat < oldLock.toNat := UInt64.lt_iff_toNat_lt.mp hA
    have hsub : (oldLock - newMm).toNat = oldLock.toNat - newMm.toNat :=
      MathAuto.toNat_sub_eq (Nat.le_of_lt hgt)
    have hadd : (cap + (oldLock - newMm)).toNat = cap.toNat + (oldLock.toNat - newMm.toNat) := by
      rw [MathAuto.toNat_add_eq (by omega), hsub]
    omega
  · simp only [hA, ↓reduceIte]
    have hle1 : oldLock.toNat ≤ newMm.toNat := u64_le_of_not_gt hA
    by_cases hB : newMm > oldLock
    · simp only [hB, ↓reduceIte]
      have hgt : oldLock.toNat < newMm.toNat := UInt64.lt_iff_toNat_lt.mp hB
      have hsub : (newMm - oldLock).toNat = newMm.toNat - oldLock.toNat :=
        MathAuto.toNat_sub_eq (Nat.le_of_lt hgt)
      by_cases hMin : newMm - oldLock < cap
      · simp only [hMin, ↓reduceIte]
        have hlt : newMm.toNat - oldLock.toNat < cap.toNat := by
          have := UInt64.lt_iff_toNat_lt.mp hMin
          omega
        have hPos : newMm - oldLock > 0 := by
          change (0 : UInt64) < newMm - oldLock
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_zero, hsub]
          omega
        simp only [hPos, ↓reduceIte]
        have h1 : (oldLock + (newMm - oldLock)).toNat = newMm.toNat := by
          rw [MathAuto.toNat_add_eq (by omega), hsub]
          omega
        have h2 : (cap - (newMm - oldLock)).toNat = cap.toNat - (newMm.toNat - oldLock.toNat) := by
          rw [MathAuto.toNat_sub_eq (by omega), hsub]
        omega
      · simp only [hMin, ↓reduceIte]
        have hge : cap.toNat ≤ newMm.toNat - oldLock.toNat := by
          have := u64_le_of_not_gt hMin
          omega
        by_cases hPos : cap > 0
        · simp only [hPos, ↓reduceIte]
          have h1 : (oldLock + cap).toNat = oldLock.toNat + cap.toNat :=
            MathAuto.toNat_add_eq (by omega)
          have h2 : (cap - cap).toNat = 0 := by simp
          omega
        · simp only [hPos, ↓reduceIte]
          have hc0 : cap.toNat = 0 := by
            have := u64_le_of_not_gt hPos
            rw [UInt64.toNat_zero] at this
            omega
          exact ⟨trivial, by omega⟩
    · simp only [hB, ↓reduceIte]
      have hle2 : newMm.toNat ≤ oldLock.toNat := u64_le_of_not_gt hB
      exact ⟨trivial, by omega⟩

/-- Partial-liquidation remainder predicates enforced by `liqPostFresh` when `remRaw > 0`. -/
structure PartialRemOk (M : Market) (side : UInt8) (remRaw availCap posPnl liqFee : UInt64) : Prop where
  remCapPos  : 0 < legCloseCapNat remRaw.toNat (sideOi side M).toNat (sideRaw side M).toNat
  remEffPos  : 0 < effQtyCeilNat remRaw.toNat (sideOi side M).toNat (sideRaw side M).toNat
  postAvail  : 0 < (availCap - liqFee).toNat
  postEqGe   : marginAdlFloorNat
      (effQtyCeilNat remRaw.toNat (sideOi side M).toNat (sideRaw side M).toNat)
      (sideOi side M).toNat (sideRaw side M).toNat M.markPrice.toNat M.mmBps.toNat M.minMm.toNat ≤
      (availCap - liqFee).toNat + posPnl.toNat
  remMmGeMin : M.minMm.toNat ≤ marginAdlFloorNat
      (effQtyCeilNat remRaw.toNat (sideOi side M).toNat (sideRaw side M).toNat)
      (sideOi side M).toNat (sideRaw side M).toNat M.markPrice.toNat M.mmBps.toNat M.minMm.toNat
  availSub   : liqFee.toNat ≤ availCap.toNat

private theorem qty_branch_eq {rawB oi raw : UInt64} {f : Nat} :
    (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else f) =
    (if raw.toNat = 0 then 0 else if raw.toNat ≤ oi.toNat then rawB.toNat else f) := by
  by_cases hz : raw = 0
  · simp [hz]
  · have hz' : raw.toNat ≠ 0 := fun e => hz (UInt64.toNat_inj.mp e)
    by_cases hge : oi ≥ raw
    · have hge' : raw.toNat ≤ oi.toNat := UInt64.le_iff_toNat_le.mp hge
      simp [hz, hz', hge, hge']
    · have hge' : ¬ raw.toNat ≤ oi.toNat := fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
      simp [hz, hz', hge, hge']

private theorem read_side_oi_raw {m : Ptr} {s : SvmState} (side : UInt8) :
    s.readU64 (m + if (side == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) =
      sideOi side (Market.read s m) ∧
    s.readU64 (m + if (side == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) =
      sideRaw side (Market.read s m) := by
  unfold sideOi sideRaw
  by_cases hl : side = SIDE_LONG
  · simp [hl, Market.read]
  · simp [hl, Market.read]

private theorem bind_stepOK {op : SolanaM UInt64} {next : UInt64 → SolanaM Unit}
    {s t post : SvmState} {k cost : Nat}
    (run : (op >>= next) t = .ok () post)
    (pres : SvmMetaPres op) (priv : TypedLiqMeta.PrivPres op)
    (effect : ∀ {u r}, StackRoom t cost → op t = .ok r u → StepOK t u cost)
    (step : StepOK s t k ∧ TypedLiqMeta.MPq s t) (room : StackRoom s 64)
    (fits : cost + k ≤ 64 := by decide) :
    ∃ r u, op t = .ok r u ∧ (StepOK s u (k + cost) ∧ TypedLiqMeta.MPq s u) ∧
      next r u = .ok () post := by
  obtain ⟨r, u, ok, rest⟩ := (bind_ok_iff ..).mp run
  exact ⟨r, u, ok, ⟨step.1.trans (effect (step.1.1.room_after (room.mono fits)) ok),
    step.2.trans (.of_pres pres priv ok)⟩, rest⟩

/-- Directly extracts all five partial-liquidation remainder guards from compiled `liqPostFresh`
    whenever `remRaw > 0`, together with `liqFeeBlock` and `tail`. -/
theorem liqPostFresh_partial (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) {s0 sPost : SvmState} (hSp : StackRoom s0 64)
    (hvm : SpanValid (AccountView.dataPtr mkt) Market.size) (hRem : 0 < remRaw.toNat)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock
      legMm shortfall mode side tail s0 = .ok () sPost) :
    let M := Market.read s0 (AccountView.dataPtr mkt)
    freeCap.toNat + legLock.toNat < 2 ^ 64 ∧ (mode = 1 ∨ 0 < shortfall.toNat) ∧
    ∃ (liqFee closeEff : UInt64) (sE sFeeIn sFee : SvmState),
      sideEffQty (AccountView.dataPtr mkt) side rawClose s0 = .ok closeEff sE ∧
      liqFee.toNat = liqFeeExact closeEff.toNat M.markPrice.toNat M.liqFeeBps.toNat
        (freeCap.toNat + legLock.toNat) ∧
      PartialRemOk M side remRaw (freeCap + legLock) posPnl liqFee ∧
      StepOK s0 sFeeIn 56 ∧ TypedLiqMeta.MPq s0 sFeeIn ∧
      liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
      tail sFee = .ok () sPost := by
  unfold liqPostFresh at h
  revert hSp
  svm_peel_body h
  intro hSp
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hreq_1
  obtain ⟨closeEff, s1, hEff, st1, h⟩ :=
    bind_stepOK h (TypedLiqMeta.mp_sEff _ _ _) (TypedLiqMeta.pp_sEff _ _ _)
      (fun r o => sideEffQty_stepOK _ _ _ _ r o) ⟨StepOK.refl _ 0, rfl, rfl, rfl⟩ hSp
  obtain ⟨notional, s2, hNot, st2, h⟩ :=
    bind_stepOK h (SvmMetaPres.mdc _ _ _) (TypedLiqMeta.PrivPres.mdc _ _ _)
      (fun r o => (mulDiv64Ceil_step r o).2.2) st1 hSp
  replace h := bind_loadU64_ok h
  obtain ⟨maxFee, s3, hMax, st3, h⟩ :=
    bind_stepOK h (SvmMetaPres.md _ _ _) (TypedLiqMeta.PrivPres.md _ _ _)
      (fun r o => (mulDiv64_step r o).2.2) st2 hSp
  have hRemPos : remRaw > 0 := UInt64.lt_iff_toNat_lt.mpr hRem
  simp only [hRemPos, ↓reduceIte] at h
  svm_peel_body h
  obtain ⟨remEff, s4, hRemEff, st4, h⟩ :=
    bind_stepOK h (TypedLiqMeta.mp_eqc _ _ _) (TypedLiqMeta.pp_eqc _ _ _)
      (fun r o => (effQtyCeil_spec r o).2) st3 hSp
  obtain ⟨remCap, s5, hRemCap, st5, h⟩ :=
    bind_stepOK h (TypedLiqMeta.mp_lcc _ _ _) (TypedLiqMeta.pp_lcc _ _ _)
      (fun r o => (legCloseCap_spec r o).2) st4 hSp
  obtain ⟨remMm, s6, hRemMm, st6, h⟩ :=
    bind_stepOK h (TypedLiqMeta.mp_cmaf _ _ _ _ _ _) (TypedLiqMeta.pp_cmaf _ _ _ _ _ _)
      (fun r o => (computeMarginWithAdlFloor_spec r o).2) st5 hSp
  svm_peel_body h
  rw [liqFeeThen_eq] at h
  obtain ⟨_, sFee, hFeeBlk, hTail⟩ := (bind_ok_iff ..).mp h
  have hM2 : Market.read s2 (AccountView.dataPtr mkt) = Market.read s0 (AccountView.dataPtr mkt) :=
    Market.read_eq_of_memStackOr hvm st2.1.2.1 (fun _ _ hx => hx)
  have hM3 : Market.read s3 (AccountView.dataPtr mkt) = Market.read s0 (AccountView.dataPtr mkt) :=
    Market.read_eq_of_memStackOr hvm st3.1.2.1 (fun _ _ hx => hx)
  have hNotNat := (mulDiv64Ceil_step (st1.1.1.room_after (hSp.mono (by decide))) hNot).2.1
  have hMaxNat := (mulDiv64_step (st2.1.1.room_after (hSp.mono (by decide))) hMax).2.1
  have hRE := (effQtyCeil_spec (st3.1.1.room_after (hSp.mono (by decide))) hRemEff).1
  have hRC := (legCloseCap_spec (st4.1.1.room_after (hSp.mono (by decide))) hRemCap).1
  have hRM := (computeMarginWithAdlFloor_spec (st5.1.1.room_after (hSp.mono (by decide))) hRemMm).1
  have hBps : s2.readU64 (AccountView.dataPtr mkt + Market.liqFeeBpsOff) =
      (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps := congrArg Market.liqFeeBps hM2
  obtain ⟨hOi3, hRaw3⟩ := read_side_oi_raw (m := AccountView.dataPtr mkt) (s := s3) side
  rw [hM3] at hOi3 hRaw3 hRM hreq_2
  rw [hOi3, hRaw3] at hRE hRC hRM
  have hAvail : (freeCap + legLock).toNat = freeCap.toNat + legLock.toNat := MathAuto.toNat_add_eq hadd
  have hLeAvail : (if maxFee < freeCap + legLock then maxFee else freeCap + legLock).toNat ≤
      (freeCap + legLock).toNat := by
    have := minU_toNat maxFee (freeCap + legLock)
    unfold minU at this
    omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hreq_2
  obtain ⟨⟨⟨⟨hG1, hG2⟩, hG3⟩, hG4⟩, hG5⟩ := hreq_2
  have hRE' : remEff.toNat = effQtyCeilNat remRaw.toNat
      (sideOi side (Market.read s0 (AccountView.dataPtr mkt))).toNat
      (sideRaw side (Market.read s0 (AccountView.dataPtr mkt))).toNat :=
    hRE.trans qty_branch_eq
  have hRC' : remCap.toNat = legCloseCapNat remRaw.toNat
      (sideOi side (Market.read s0 (AccountView.dataPtr mkt))).toNat
      (sideRaw side (Market.read s0 (AccountView.dataPtr mkt))).toNat :=
    hRC.trans qty_branch_eq
  refine ⟨hadd, hreq_1.imp_right UInt64.lt_iff_toNat_lt.mp, _, closeEff, s1, s6, sFee, hEff, ?_, ?_,
    st6.1.mono (by decide), st6.2, hFeeBlk, hTail⟩
  · have hm := minU_toNat maxFee (freeCap + legLock)
    unfold minU at hm
    rw [hm, hMaxNat, hBps, hNotNat, hAvail]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, hLeAvail⟩
    · rw [← hRC']
      exact UInt64.lt_iff_toNat_lt.mp hG1
    · rw [← hRE']
      exact UInt64.lt_iff_toNat_lt.mp hG2
    · exact UInt64.lt_iff_toNat_lt.mp hG3
    · rw [← hRE', ← hRM, ← hadd_5]
      exact UInt64.le_iff_toNat_le.mp hG4
    · rw [← hRE', ← hRM]
      exact UInt64.le_iff_toNat_le.mp hG5

end Percolator.Verify.TypedLiqPartialBase

#print axioms Percolator.Verify.TypedLiqPartialBase.lockRebal_post_ge
#print axioms Percolator.Verify.TypedLiqPartialBase.liqPostFresh_partial
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqPartialBase."
