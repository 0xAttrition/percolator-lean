/-
  Issue #137 Part 3c: Multi-call same-slot liquidation fee bounds over any sequence of compiled
  `handleLiquidate` + `commitTx` calls on a victim portfolio in one slot (across the victim's legs
  and splits, both mode 0 and mode 1, classic SPL and Token-2022).
  Proves total fees are bounded by `liqFeeBps * Σ closed notional` (with explicit per-call
  `effQtyCeil` ADL rounding slack and notional-ceiling rounding slack) AND by the victim's
  `freeCap + Σ lockedMm` (and unconditionally `freeCap + Σ lockedMm + Σ posPnl`).
-/
import Percolator.Verify.TypedLiqCallFee
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2 Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqSettleSpec
open Percolator.Verify.TypedLiqPrefix Percolator.Verify.TypedLiqFeeStep Percolator.Verify.TypedLiqCallFee

namespace Percolator.Verify.TypedLiqSlotFeeBound

/-- One compiled `handleLiquidate` + `commitTx` call on victim `victimKey` in slot `slot`
    (unrestricted: covers both mode 0 and mode 1, partial and full, and favorable or adverse
    settlements). -/
structure SlotLiqStep (pid victimKey : Pubkey) (slot : UInt64) (c c' : Chain) where
  metas : List TxAccMeta
  sg : List Pubkey
  ix : ByteArray
  hCpi : VerifyCpiHandler
  sPost : SvmState
  hSlot : c.slot = slot
  hB : AgaveTxBounds c metas sg ix
  hPol : CpiPolicyAgave pid hCpi
  hNe22 : pid ≠ splToken2022ProgId
  hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost
  hCommit : c' = commitTx c metas sg sPost
  b : TxSlotBundle c metas sg ix pid 7
  slice : LeanSVM.ByteSlice
  mode : UInt8
  side : UInt8
  reqQty : UInt64
  rawB : UInt64
  slotIdx : UInt64
  curSlot : UInt64
  mid : UInt64
  shortfall : UInt64
  sIn : SvmState
  sSettle : SvmState
  hBound : LiqCallBound hCpi b slice mode side reqQty rawB slotIdx curSlot mid shortfall sIn sSettle
  hVictim : b.key 2 = victimKey

namespace SlotLiqStep
variable {pid victimKey : Pubkey} {slot : UInt64} {c c' : Chain}
def mkt0 (st : SlotLiqStep pid victimKey slot c c') : Market := mktOf (st.b.acct 1)
def rawClose (st : SlotLiqStep pid victimKey slot c c') : UInt64 :=
  liqRawClose st.shortfall (PortfolioHeader.read st.sSettle (st.b.dataPtr 2)).capital
    (Leg.read st.sSettle (legPtrAt (st.b.dataPtr 2) st.slotIdx)).lockedMm st.reqQty st.rawB
def oiSide (st : SlotLiqStep pid victimKey slot c c') : Nat := (sideOi st.side st.mkt0).toNat
def rawSide (st : SlotLiqStep pid victimKey slot c c') : Nat := (sideRaw st.side st.mkt0).toNat
def markPrice (st : SlotLiqStep pid victimKey slot c c') : Nat := st.mkt0.markPrice.toNat
def feeBps (st : SlotLiqStep pid victimKey slot c c') : Nat := st.mkt0.liqFeeBps.toNat
def closeEff (st : SlotLiqStep pid victimKey slot c c') : Nat :=
  effQtyCeilNat st.rawClose.toNat st.oiSide st.rawSide
def notional (st : SlotLiqStep pid victimKey slot c c') : Nat :=
  notionalCeil st.closeEff st.markPrice
def liqFee (st : SlotLiqStep pid victimKey slot c c') : Nat :=
  liqFeeExact st.closeEff st.markPrice st.feeBps
    ((PortfolioHeader.read st.sSettle (st.b.dataPtr 2)).capital.toNat +
      (Leg.read st.sSettle (legPtrAt (st.b.dataPtr 2) st.slotIdx)).lockedMm.toNat)
/-- Explicit `effQtyCeil` ADL rounding slack per call (`0` whenever `rawSide ≤ oiSide`). -/
def adlSlack (st : SlotLiqStep pid victimKey slot c c') : Nat :=
  if st.oiSide < st.rawSide then (st.rawSide - 1) * st.markPrice else 0
/-- Explicit notional-ceiling rounding slack per call (scaled by `rawSide`). -/
def notionalSlack (st : SlotLiqStep pid victimKey slot c c') : Nat :=
  (POS_SCALE.toNat - 1) * st.rawSide
/-- Upper bound on realized settlement gain for this call (`0` whenever `sideK ≤ entryK`). -/
def settleGain (st : SlotLiqStep pid victimKey slot c c') : Nat :=
  settleGainNat (legOf (st.b.acct 2) st.slotIdx.toNat) st.mkt0
theorem accounting (st : SlotLiqStep pid victimKey slot c c') :
    CallFeeAccounting st.b st.sSettle st.sPost st.slotIdx st.rawClose st.side := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hB', hAcc⟩ :=
    handleLiquidate_call_fee_and_capital st.hB st.hPol st.hNe22 st.hRun
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := liqCallBound_det hB' st.hBound
  exact ⟨hAcc.hi, hAcc.feeNotBps, hAcc.feeEffSlk, hAcc.feeRawSlk, hAcc.uncondCap, hAcc.sideInEq⟩
theorem victim_cap_step (st : SlotLiqStep pid victimKey slot c c') :
    (pflOf (c'.acctOrEmpty victimKey)).capital.toNat +
      (pflOf (c'.acctOrEmpty victimKey)).totalLockedMm.toNat +
      sumPosPnlAcct (c'.acctOrEmpty victimKey) + st.liqFee ≤
      (pflOf (c.acctOrEmpty victimKey)).capital.toNat +
      (pflOf (c.acctOrEmpty victimKey)).totalLockedMm.toNat +
      sumPosPnlAcct (c.acctOrEmpty victimKey) + st.settleGain := by
  have hA := st.accounting.uncondCap
  have hKey : st.b.acct 2 = c.acctOrEmpty victimKey := congrArg c.acctOrEmpty st.hVictim
  have hKey' : (commitTx c st.metas st.sg st.sPost).acctOrEmpty (st.b.key 2) =
      c'.acctOrEmpty victimKey := by
    rw [← st.hCommit, st.hVictim]
  change (pflOf ((commitTx c st.metas st.sg st.sPost).acctOrEmpty (st.b.key 2))).capital.toNat +
      (pflOf ((commitTx c st.metas st.sg st.sPost).acctOrEmpty (st.b.key 2))).totalLockedMm.toNat +
      sumPosPnlAcct ((commitTx c st.metas st.sg st.sPost).acctOrEmpty (st.b.key 2)) + st.liqFee ≤
      (pflOf (st.b.acct 2)).capital.toNat + (pflOf (st.b.acct 2)).totalLockedMm.toNat +
      sumPosPnlAcct (st.b.acct 2) + st.settleGain at hA
  rw [hKey, hKey'] at hA
  exact hA
end SlotLiqStep
/-- Arbitrary sequence of compiled op-12 (`handleLiquidate`) calls on `victimKey` in one slot. -/
inductive SlotLiqSeq (pid victimKey : Pubkey) (slot : UInt64) : Chain → Chain → Type where
  | nil (c : Chain) : SlotLiqSeq pid victimKey slot c c
  | cons {c0 c1 c2 : Chain} (step : SlotLiqStep pid victimKey slot c0 c1)
      (rest : SlotLiqSeq pid victimKey slot c1 c2) : SlotLiqSeq pid victimKey slot c0 c2
namespace SlotLiqSeq
variable {pid victimKey : Pubkey} {slot : UInt64}
def sumOf (f : ∀ {a b : Chain}, SlotLiqStep pid victimKey slot a b → Nat) :
    {c0 c1 : Chain} → SlotLiqSeq pid victimKey slot c0 c1 → Nat
  | _, _, .nil _ => 0
  | _, _, .cons s r => f s + sumOf f r
abbrev length {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) : Nat :=
  seq.sumOf (fun _ => 1)
abbrev totalFee {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) : Nat :=
  seq.sumOf (fun s => s.liqFee)
abbrev totalNotionalBps {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) : Nat :=
  seq.sumOf (fun s => s.notional * s.feeBps)
abbrev totalEffNotionalBps {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) : Nat :=
  seq.sumOf (fun s => s.feeBps * (s.closeEff * s.markPrice))
abbrev totalNotionalSlackBps {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) : Nat :=
  seq.sumOf (fun s => s.feeBps * (POS_SCALE.toNat - 1))
abbrev totalFeeScaledByRaw {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) : Nat :=
  seq.sumOf (fun s => s.liqFee * BPS_DEN.toNat * POS_SCALE.toNat * s.rawSide)
abbrev totalRawNotionalBps {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) : Nat :=
  seq.sumOf (fun s => s.feeBps * (s.rawClose.toNat * min s.oiSide s.rawSide * s.markPrice))
abbrev totalAdlSlackBps {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) : Nat :=
  seq.sumOf (fun s => s.feeBps * s.adlSlack)
abbrev totalRawNotionalSlackBps {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) : Nat :=
  seq.sumOf (fun s => s.feeBps * s.notionalSlack)
abbrev totalRawClosed {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) : Nat :=
  seq.sumOf (fun s => s.rawClose.toNat)
abbrev totalSettleGain {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) : Nat :=
  seq.sumOf (fun s => s.settleGain)
def AllSteps (P : ∀ {c0 c1 : Chain}, SlotLiqStep pid victimKey slot c0 c1 → Prop) :
    {c0 c1 : Chain} → SlotLiqSeq pid victimKey slot c0 c1 → Prop
  | _, _, .nil _ => True
  | _, _, .cons s r => P s ∧ AllSteps P r

/-- **Issue #137 Part 3 (notional-bps bound):** over any sequence of op-12 calls in one slot,
    `(Σ liqFee) * BPS_DEN ≤ Σ (notionalCeil * liqFeeBps)`. -/
theorem totalFee_le_notional_bps {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) :
    seq.totalFee * BPS_DEN.toNat ≤ seq.totalNotionalBps := by
  induction seq with
  | nil _ => simp [sumOf]
  | cons st rest ih =>
    simp only [sumOf, Nat.add_mul]
    exact Nat.add_le_add st.accounting.feeNotBps ih

/-- **Issue #137 Part 3 (exact notional-ceiling slack per call):**
    `(Σ liqFee) * BPS_DEN * POS_SCALE ≤ Σ (liqFeeBps * closeEff * markPrice) + Σ (liqFeeBps * (POS_SCALE - 1))`. -/
theorem totalFee_le_eff_slack {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) :
    seq.totalFee * BPS_DEN.toNat * POS_SCALE.toNat ≤
      seq.totalEffNotionalBps + seq.totalNotionalSlackBps := by
  induction seq with
  | nil _ => simp [sumOf]
  | cons st rest ih =>
    simp only [totalFee, totalEffNotionalBps, totalNotionalSlackBps, sumOf, Nat.add_mul] at ih ⊢
    have hStep := st.accounting.feeEffSlk
    change st.liqFee * BPS_DEN.toNat * POS_SCALE.toNat ≤
      st.feeBps * (st.closeEff * st.markPrice + (POS_SCALE.toNat - 1)) at hStep
    rw [Nat.mul_add] at hStep
    omega

/-- **Issue #137 Part 3 (explicit `effQtyCeil` + notional rounding slack per call):**
    decomposes the total fee bound into exact closed raw notional plus per-call `effQtyCeil` ADL
    slack `(if oiSide < rawSide then (rawSide - 1) * markPrice else 0)` and per-call notional
    ceiling slack `(POS_SCALE - 1) * rawSide`. -/
theorem totalFee_le_raw_slack {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1)
    (hRawPos : seq.AllSteps (fun st => 0 < st.rawSide)) :
    seq.totalFeeScaledByRaw ≤
      seq.totalRawNotionalBps + seq.totalAdlSlackBps + seq.totalRawNotionalSlackBps := by
  induction seq with
  | nil _ => simp [sumOf]
  | cons st rest ih =>
    simp only [totalFeeScaledByRaw, totalRawNotionalBps, totalAdlSlackBps,
      totalRawNotionalSlackBps, sumOf] at ih ⊢
    have hStep := st.accounting.feeRawSlk hRawPos.1
    change st.liqFee * BPS_DEN.toNat * POS_SCALE.toNat * st.rawSide ≤
      st.feeBps * (st.rawClose.toNat * min st.oiSide st.rawSide * st.markPrice +
        st.adlSlack + st.notionalSlack) at hStep
    rw [Nat.mul_add, Nat.mul_add] at hStep
    have hRec := ih hRawPos.2
    omega

/-- **Issue #137 Part 3 (unhaircutted uniform-rate bound, zero `effQtyCeil` slack):**
    when every call has `liqFeeBps ≤ bps`, `markPrice ≤ mark`, and `0 < rawSide ≤ oiSide`
    (no ADL haircut), `effQtyCeil` slack is identically `0` and
    `(Σ liqFee) * BPS_DEN * POS_SCALE ≤ bps * (Σ rawClose * mark + calls * (POS_SCALE - 1))`. -/
theorem totalFee_unhaircutted_uniform {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1)
    {bps mark : Nat}
    (hBps : seq.AllSteps (fun st => st.feeBps ≤ bps))
    (hMark : seq.AllSteps (fun st => st.markPrice ≤ mark))
    (hNoAdl : seq.AllSteps (fun st => 0 < st.rawSide ∧ st.rawSide ≤ st.oiSide)) :
    seq.totalFee * BPS_DEN.toNat * POS_SCALE.toNat ≤
      bps * (seq.totalRawClosed * mark + seq.length * (POS_SCALE.toNat - 1)) := by
  induction seq with
  | nil _ => simp [sumOf]
  | cons st rest ih =>
    simp only [sumOf, Nat.add_mul]
    have hEff : st.closeEff = st.rawClose.toNat :=
      effQtyCeilNat_no_adl_eq hNoAdl.1.1 hNoAdl.1.2
    have hStep := st.accounting.feeEffSlk
    change st.liqFee * BPS_DEN.toNat * POS_SCALE.toNat ≤
      st.feeBps * (st.closeEff * st.markPrice + (POS_SCALE.toNat - 1)) at hStep
    rw [hEff] at hStep
    have h1 : st.feeBps * (st.rawClose.toNat * st.markPrice + (POS_SCALE.toNat - 1)) ≤
        bps * (st.rawClose.toNat * mark + (POS_SCALE.toNat - 1)) :=
      Nat.mul_le_mul hBps.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hMark.1) _)
    have hRec := ih hBps.2 hMark.2 hNoAdl.2
    have hDist : bps * (st.rawClose.toNat * mark + rest.totalRawClosed * mark +
        (1 * (POS_SCALE.toNat - 1) + rest.length * (POS_SCALE.toNat - 1))) =
        bps * (st.rawClose.toNat * mark + (POS_SCALE.toNat - 1)) +
        bps * (rest.totalRawClosed * mark + rest.length * (POS_SCALE.toNat - 1)) := by
      rw [Nat.one_mul, ← Nat.mul_add]
      congr 1
      omega
    rw [hDist]
    exact Nat.add_le_add (Nat.le_trans hStep h1) hRec

/-- **Issue #137 Part 3 (unconditional victim equity bound including realized settlement gains):**
    holds for ALL compiled op-12 sequences (even with favorable settlements `entryK < sideK`):
    `Σ liqFee + equity_end ≤ equity_0 + Σ settleGain`. -/
theorem totalFee_le_equity_plus_gain {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1) :
    seq.totalFee + (pflOf (c1.acctOrEmpty victimKey)).capital.toNat +
      (pflOf (c1.acctOrEmpty victimKey)).totalLockedMm.toNat +
      sumPosPnlAcct (c1.acctOrEmpty victimKey) ≤
      (pflOf (c0.acctOrEmpty victimKey)).capital.toNat +
      (pflOf (c0.acctOrEmpty victimKey)).totalLockedMm.toNat +
      sumPosPnlAcct (c0.acctOrEmpty victimKey) + seq.totalSettleGain := by
  induction seq with
  | nil _ => simp [sumOf]
  | cons st rest ih =>
    simp only [totalFee, totalSettleGain, sumOf] at ih ⊢
    have hStep := st.victim_cap_step
    omega

/-- When no step realizes positive settlement gain (`sideK ≤ entryK`), `totalSettleGain = 0`. -/
theorem totalSettleGain_eq_zero {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1)
    (hNoGain : seq.AllSteps (fun st =>
      (sideK st.side st.mkt0).toNat ≤ (legOf (st.b.acct 2) st.slotIdx.toNat).entryK.toNat)) :
    seq.totalSettleGain = 0 := by
  induction seq with
  | nil _ => rfl
  | cons st rest ih =>
    simp only [totalSettleGain, sumOf] at ih ⊢
    have hZ : st.settleGain = 0 := by
      unfold SlotLiqStep.settleGain
      exact settleGainNat_eq_zero (st.accounting.sideInEq.symm ▸ hNoGain.1)
    rw [hZ, ih hNoGain.2]

/-- **Issue #137 Part 3 (no-realized-gain equity bound):**
    under `sideK ≤ entryK` per step, `Σ liqFee + equity_end ≤ equity_0`. -/
theorem totalFee_le_equity_no_gain {c0 c1 : Chain} (seq : SlotLiqSeq pid victimKey slot c0 c1)
    (hNoGain : seq.AllSteps (fun st =>
      (sideK st.side st.mkt0).toNat ≤ (legOf (st.b.acct 2) st.slotIdx.toNat).entryK.toNat)) :
    seq.totalFee + (pflOf (c1.acctOrEmpty victimKey)).capital.toNat +
      (pflOf (c1.acctOrEmpty victimKey)).totalLockedMm.toNat +
      sumPosPnlAcct (c1.acctOrEmpty victimKey) ≤
      (pflOf (c0.acctOrEmpty victimKey)).capital.toNat +
      (pflOf (c0.acctOrEmpty victimKey)).totalLockedMm.toNat +
      sumPosPnlAcct (c0.acctOrEmpty victimKey) := by
  have hEq := seq.totalFee_le_equity_plus_gain
  rw [seq.totalSettleGain_eq_zero hNoGain, Nat.add_zero] at hEq
  exact hEq

/-- **Issue #137 Part 3 (`totalFee ≤ freeCap + Σ lockedMm`):**
    over any sequence of compiled op-12 calls on `victimKey` in one slot with no positive
    settlement gain (`sideK ≤ entryK`), `PflMmExact`, and zero initial `posPnl`:
    `Σ liqFee ≤ freeCap_0 + Σ_{i < 8} lockedMm_0`. -/
theorem totalFee_le_freeCap_plus_lockedMm {c0 c1 : Chain}
    (seq : SlotLiqSeq pid victimKey slot c0 c1)
    (hNoGain : seq.AllSteps (fun st =>
      (sideK st.side st.mkt0).toNat ≤ (legOf (st.b.acct 2) st.slotIdx.toNat).entryK.toNat))
    (hMm : PflMmExact (c0.acctOrEmpty victimKey))
    (hNoPnl : sumPosPnlAcct (c0.acctOrEmpty victimKey) = 0) :
    seq.totalFee ≤
      (pflOf (c0.acctOrEmpty victimKey)).capital.toNat +
      legSum Leg.lockedMm (c0.acctOrEmpty victimKey) := by
  have hEq := seq.totalFee_le_equity_no_gain hNoGain
  rw [hMm, hNoPnl, Nat.add_zero] at hEq
  omega
end SlotLiqSeq
end Percolator.Verify.TypedLiqSlotFeeBound

#print axioms Percolator.Verify.TypedLiqSlotFeeBound.SlotLiqSeq.totalFee_le_notional_bps
#print axioms Percolator.Verify.TypedLiqSlotFeeBound.SlotLiqSeq.totalFee_le_eff_slack
#print axioms Percolator.Verify.TypedLiqSlotFeeBound.SlotLiqSeq.totalFee_le_raw_slack
#print axioms Percolator.Verify.TypedLiqSlotFeeBound.SlotLiqSeq.totalFee_unhaircutted_uniform
#print axioms Percolator.Verify.TypedLiqSlotFeeBound.SlotLiqSeq.totalFee_le_equity_plus_gain
#print axioms Percolator.Verify.TypedLiqSlotFeeBound.SlotLiqSeq.totalFee_le_equity_no_gain
#print axioms Percolator.Verify.TypedLiqSlotFeeBound.SlotLiqSeq.totalFee_le_freeCap_plus_lockedMm
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSlotFeeBound."
