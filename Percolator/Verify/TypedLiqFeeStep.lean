/-
  Issue #137 Part 3a: Exact per-call liquidation fee rounding slack (`effQtyCeil` + notional ceiling)
  and victim capital/margin accounting directly from compiled `handleLiquidate` (both mode 0 and
  mode 1, partial and full, classic SPL and Token-2022).
-/
import Percolator.Verify.TypedLiqPrefix
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqSettleSpec
open Percolator.Verify.TypedLiqTailPost Percolator.Verify.TypedLiqFeeCpi
open Percolator.Verify.TypedLiqPrefix

namespace Percolator.Verify.TypedLiqFeeStep

/-- Exact ceiling notional computed by `handleLiquidate`: `⌈closeEff · markPrice / POS_SCALE⌉`. -/
def notionalCeil (closeEff markPrice : Nat) : Nat :=
  (closeEff * markPrice + POS_SCALE.toNat - 1) / POS_SCALE.toNat

/-- Sum of `posPnl` across all 8 leg slots of a portfolio account. -/
def sumPosPnlAcct (a : ChainAcct) : Nat :=
  ((List.range 8).map fun j => (legOf a j).posPnl.toNat).sum

theorem effQtyCeilNat_no_adl_eq {rawClose oi raw : Nat} (hRaw : 0 < raw) (hGe : raw ≤ oi) :
    effQtyCeilNat rawClose oi raw = rawClose := by
  unfold effQtyCeilNat
  have hNe : raw ≠ 0 := Nat.ne_of_gt hRaw
  simp only [hNe, hGe, ↓reduceIte]

/-- Exact `effQtyCeil` rounding bound: when unhaircutted (`raw ≤ oi`) the slack is `0`,
    and under ADL (`oi < raw`) the slack is at most `raw - 1` (one effective atom). -/
theorem effQtyCeilNat_mul_le {rawClose oi raw : Nat} (hRaw : 0 < raw) :
    effQtyCeilNat rawClose oi raw * raw ≤
      rawClose * min oi raw + (if oi < raw then raw - 1 else 0) := by
  unfold effQtyCeilNat
  have hNe : raw ≠ 0 := Nat.ne_of_gt hRaw
  by_cases hlt : oi < raw
  · have hNotLe : ¬ raw ≤ oi := Nat.not_le_of_gt hlt
    simp only [hNe, hNotLe, hlt, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt hlt)]
    have hDiv := Nat.div_mul_le_self (rawClose * oi + raw - 1) raw
    omega
  · have hGe : raw ≤ oi := Nat.le_of_not_lt hlt
    simp only [hNe, hGe, hlt, ↓reduceIte, Nat.min_eq_right hGe, Nat.add_zero]
    exact Nat.le_refl _

theorem liqFeeExact_le_notional_bps (closeEff mark feeBps avail : Nat) :
    liqFeeExact closeEff mark feeBps avail * BPS_DEN.toNat ≤
      notionalCeil closeEff mark * feeBps := by
  unfold liqFeeExact notionalCeil
  have h1 : min (((closeEff * mark + POS_SCALE.toNat - 1) / POS_SCALE.toNat * feeBps) / BPS_DEN.toNat)
      avail ≤ ((closeEff * mark + POS_SCALE.toNat - 1) / POS_SCALE.toNat * feeBps) / BPS_DEN.toNat :=
    Nat.min_le_left _ _
  exact Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.div_mul_le_self _ _)

/-- Exact per-call fee bound in `closeEff * mark` with explicit notional-ceiling rounding slack
    `feeBps * (POS_SCALE - 1)`. -/
theorem liqFeeExact_le_eff_slack (closeEff mark feeBps avail : Nat) :
    liqFeeExact closeEff mark feeBps avail * BPS_DEN.toNat * POS_SCALE.toNat ≤
      feeBps * (closeEff * mark + (POS_SCALE.toNat - 1)) := by
  have h1 := Nat.mul_le_mul_right POS_SCALE.toNat (liqFeeExact_le_notional_bps closeEff mark feeBps avail)
  have h2 : notionalCeil closeEff mark * POS_SCALE.toNat ≤ closeEff * mark + (POS_SCALE.toNat - 1) := by
    unfold notionalCeil
    have hPs : 0 < POS_SCALE.toNat := by decide
    have hD := Nat.div_mul_le_self (closeEff * mark + POS_SCALE.toNat - 1) POS_SCALE.toNat
    omega
  have h3 := Nat.mul_le_mul_left feeBps h2
  have hComm : notionalCeil closeEff mark * feeBps * POS_SCALE.toNat =
      feeBps * (notionalCeil closeEff mark * POS_SCALE.toNat) := by
    rw [Nat.mul_right_comm, Nat.mul_comm]
  rw [hComm] at h1
  exact Nat.le_trans h1 h3

/-- Exact per-call fee bound in raw closed quantity `rawClose` with BOTH explicit rounding slacks:
    `effQtyCeil` ADL slack `(if oiSide < rawSide then (rawSide - 1) * mark else 0)` and
    notional-ceiling slack `(POS_SCALE - 1) * rawSide`. -/
theorem liqFeeExact_le_raw_slack {rawClose oiSide rawSide mark feeBps avail : Nat}
    (hRaw : 0 < rawSide) :
    liqFeeExact (effQtyCeilNat rawClose oiSide rawSide) mark feeBps avail *
        BPS_DEN.toNat * POS_SCALE.toNat * rawSide ≤
      feeBps * (rawClose * min oiSide rawSide * mark +
        (if oiSide < rawSide then (rawSide - 1) * mark else 0) +
        (POS_SCALE.toNat - 1) * rawSide) := by
  have hEff := Nat.mul_le_mul_right rawSide
    (liqFeeExact_le_eff_slack (effQtyCeilNat rawClose oiSide rawSide) mark feeBps avail)
  have hMul := Nat.mul_le_mul_right mark (effQtyCeilNat_mul_le (rawClose := rawClose) (oi := oiSide) hRaw)
  have hSlack : (if oiSide < rawSide then rawSide - 1 else 0) * mark =
      if oiSide < rawSide then (rawSide - 1) * mark else 0 := by
    by_cases hlt : oiSide < rawSide
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte, Nat.zero_mul]
  rw [Nat.add_mul, hSlack] at hMul
  have hInner : (effQtyCeilNat rawClose oiSide rawSide * mark + (POS_SCALE.toNat - 1)) * rawSide ≤
      rawClose * min oiSide rawSide * mark +
      (if oiSide < rawSide then (rawSide - 1) * mark else 0) +
      (POS_SCALE.toNat - 1) * rawSide := by
    rw [Nat.add_mul, Nat.mul_right_comm (effQtyCeilNat rawClose oiSide rawSide) mark rawSide]
    exact Nat.add_le_add_right hMul _
  have hFinal := Nat.mul_le_mul_left feeBps hInner
  rw [← Nat.mul_assoc] at hFinal
  exact Nat.le_trans hEff hFinal

private theorem list_sum_eq_zero {l : List Nat} : l.sum = 0 ↔ ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp, Nat.add_eq_zero_iff, ih]

theorem sumPosPnlAcct_eq_zero_iff (a : ChainAcct) :
    sumPosPnlAcct a = 0 ↔ ∀ j : Nat, j < 8 → (legOf a j).posPnl = 0 := by
  unfold sumPosPnlAcct
  rw [list_sum_eq_zero]
  constructor
  · intro h j hj
    exact UInt64.toNat_inj.mp (h _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [h j (List.mem_range.mp hj)]
    rfl

private theorem list_sum_update (f g : Nat → Nat) (k : Nat) :
    ∀ l : List Nat, l.Nodup → k ∈ l → (∀ j ∈ l, j ≠ k → g j = f j) →
      (l.map g).sum + f k = (l.map f).sum + g k := by
  intro l hnd hk hoth
  induction l with
  | nil => cases hk
  | cons a t ih =>
    obtain ⟨haNot, hndT⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hak : a = k
    · subst hak
      have hMap : t.map g = t.map f := List.map_congr_left fun j hj =>
        hoth j (List.mem_cons_of_mem _ hj) (fun h => haNot (h ▸ hj))
      rw [hMap]
      omega
    · have hkT : k ∈ t := (List.mem_cons.mp hk).resolve_left (Ne.symm hak)
      have haEq : g a = f a := hoth a (List.mem_cons_self ..) hak
      have hRec := ih hndT hkT fun j hj => hoth j (List.mem_cons_of_mem _ hj)
      omega

theorem sumPosPnl_update_eq {a b : ChainAcct} {k : Nat} (hk : k < 8)
    (hOth : ∀ j : Nat, j < 8 → j ≠ k → (legOf b j).posPnl = (legOf a j).posPnl) :
    sumPosPnlAcct b + (legOf a k).posPnl.toNat = sumPosPnlAcct a + (legOf b k).posPnl.toNat :=
  list_sum_update (fun j => (legOf a j).posPnl.toNat) (fun j => (legOf b j).posPnl.toNat) k
    (List.range 8) List.nodup_range (List.mem_range.mpr hk)
    (fun j hj hne => congrArg UInt64.toNat (hOth j (List.mem_range.mp hj) hne))

private theorem qty_branch_u64 {raw oi r : UInt64} :
    (if r = 0 then 0 else if oi ≥ r then raw.toNat else (raw.toNat * oi.toNat + r.toNat - 1) / r.toNat) =
      effQtyCeilNat raw.toNat oi.toNat r.toNat := by
  unfold effQtyCeilNat
  simp only [← UInt64.toNat_inj, UInt64.toNat_zero, ge_iff_le, UInt64.le_iff_toNat_le]

private theorem sideEffQty_toNat {m : Ptr} {side : UInt8} {raw r : UInt64} {s t : SvmState}
    (hSp : StackRoom s 8) (h : sideEffQty m side raw s = .ok r t) :
    r.toNat = effQtyCeilNat raw.toNat (sideOi side (Market.read s m)).toNat
      (sideRaw side (Market.read s m)).toNat := by
  unfold sideEffQty at h
  by_cases hL : side = SIDE_LONG
  · simp only [hL, beq_self_eq_true, ↓reduceIte] at h
    replace h := bind_loadU64_ok (bind_loadU64_ok h)
    have hE := (effQtyCeil_spec hSp h).1
    simpa only [sideOi, sideRaw, hL, ↓reduceIte, Market.read] using hE.trans qty_branch_u64
  · have hBf : (side == SIDE_LONG) = false := beq_false_of_ne hL
    simp only [hBf, Bool.false_eq_true, ↓reduceIte] at h
    replace h := bind_loadU64_ok (bind_loadU64_ok h)
    have hE := (effQtyCeil_spec hSp h).1
    simpa only [sideOi, sideRaw, hL, ↓reduceIte, Market.read] using hE.trans qty_branch_u64

theorem liqPostFresh_any_fee (dex mkt victim liqTok mint vault tokProg : AccountView)
    (lp : Ptr) (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64)
    (mode side : UInt8) (tail : SolanaM Unit) {s0 sPost : SvmState}
    (hSp : StackRoom s0 64) (hvm : SpanValid (AccountView.dataPtr mkt) Market.size)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap
      legLock legMm shortfall mode side tail s0 = .ok () sPost) :
    let M := Market.read s0 (AccountView.dataPtr mkt)
    freeCap.toNat + legLock.toNat < 2 ^ 64 ∧
    ∃ (liqFee closeEff : UInt64) (sFeeIn sFee : SvmState),
      closeEff.toNat = effQtyCeilNat rawClose.toNat (sideOi side M).toNat (sideRaw side M).toNat ∧
      liqFee.toNat = liqFeeExact closeEff.toNat M.markPrice.toNat M.liqFeeBps.toNat
        (freeCap.toNat + legLock.toNat) ∧
      liqFee.toNat ≤ freeCap.toNat + legLock.toNat ∧
      StepOK s0 sFeeIn 56 ∧ TypedLiqMeta.MPq s0 sFeeIn ∧
      liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
      tail sFee = .ok () sPost := by
  by_cases hRem : 0 < remRaw.toNat
  · obtain ⟨hFit, _, liqFee, closeEff, sE, sFeeIn, sFee, hEff, hFeeEq, hRemOk, hSt, hMP,
        hFeeBlk, hTail⟩ :=
      liqPostFresh_partial dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw
        freeCap legLock legMm shortfall mode side tail hSp hvm hRem h
    have hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat := by
      have := hRemOk.availSub
      rwa [MathAuto.toNat_add_eq hFit] at this
    exact ⟨hFit, liqFee, closeEff, sFeeIn, sFee, sideEffQty_toNat (hSp.mono (by decide)) hEff,
      hFeeEq, hLe, hSt, hMP, hFeeBlk, hTail⟩
  · unfold liqPostFresh at h
    revert hSp
    svm_peel_body h
    intro hSp
    obtain ⟨closeEff, s1, hEff, h⟩ := (bind_ok_iff ..).mp h
    have st1 : StepOK s0 s1 8 ∧ TypedLiqMeta.MPq s0 s1 :=
      ⟨sideEffQty_stepOK _ _ _ _ (hSp.mono (by decide)) hEff,
       TypedLiqMeta.MPq.of_pres (TypedLiqMeta.mp_sEff _ _ _) (TypedLiqMeta.pp_sEff _ _ _) hEff⟩
    obtain ⟨notional, s2, hNot, h⟩ := (bind_ok_iff ..).mp h
    have hNotSp := mulDiv64Ceil_step (st1.1.1.room_after (hSp.mono (by decide))) hNot
    have st2 : StepOK s0 s2 16 ∧ TypedLiqMeta.MPq s0 s2 :=
      ⟨st1.1.trans hNotSp.2.2,
       st1.2.trans (.of_pres (SvmMetaPres.mdc _ _ _) (TypedLiqMeta.PrivPres.mdc _ _ _) hNot)⟩
    replace h := bind_loadU64_ok h
    obtain ⟨maxFee, s3, hMax, h⟩ := (bind_ok_iff ..).mp h
    have hMaxSp := mulDiv64_step (st2.1.1.room_after (hSp.mono (by decide))) hMax
    have st3 : StepOK s0 s3 24 ∧ TypedLiqMeta.MPq s0 s3 :=
      ⟨st2.1.trans hMaxSp.2.2,
       st2.2.trans (.of_pres (SvmMetaPres.md _ _ _) (TypedLiqMeta.PrivPres.md _ _ _) hMax)⟩
    have hNoRem : ¬ (remRaw > 0) := fun hGt => hRem (UInt64.lt_iff_toNat_lt.mp hGt)
    simp only [hNoRem, ↓reduceIte] at h
    rw [liqFeeThen_eq] at h
    obtain ⟨_, sFee, hFeeBlk, hTail⟩ := (bind_ok_iff ..).mp h
    have hM2 : Market.read s2 (AccountView.dataPtr mkt) = Market.read s0 (AccountView.dataPtr mkt) :=
      Market.read_eq_of_memStackOr hvm st2.1.2.1 (fun _ _ hx => hx)
    have hBps : s2.readU64 (AccountView.dataPtr mkt + Market.liqFeeBpsOff) =
        (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps := congrArg Market.liqFeeBps hM2
    have hAvail : (freeCap + legLock).toNat = freeCap.toNat + legLock.toNat :=
      MathAuto.toNat_add_eq hadd
    have hMin := minU_toNat maxFee (freeCap + legLock)
    unfold minU at hMin
    refine ⟨hadd, _, closeEff, s3, sFee, sideEffQty_toNat (hSp.mono (by decide)) hEff, ?_, ?_,
      st3.1.mono (by decide), st3.2, hFeeBlk, hTail⟩
    · rw [hMin, hMaxSp.2.1, hBps, hNotSp.2.1, hAvail]
      rfl
    · omega

theorem pre_readback_dmp_call {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas sg ix pid 7) (accounts : DMPCtx c metas sg ix pid)
    (hnd : ∀ i, b.nonDup i = true) :
    Market.read (b.sPreCpi hCpi) (b.dataPtr 1) = mktOf (b.acct 1) ∧
    PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) = pflOf (b.acct 2) ∧
    (∀ j : Nat, j < 8 →
      Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = legOf (b.acct 2) j) := by
  have hMem : (b.sPreCpi hCpi).mem = b.sPre.mem := serializeTxWithCpi_mem c metas sg ix pid hCpi
  have hSzP : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    have h1 : PflOff.size.toNat ≤ (b.acct 2).data.size := size_le accounts.hP accounts.szP
    have h2 : portfolioLayout.totalSize.toNat = PflOff.size.toNat := by decide
    omega
  obtain ⟨hH0, hL0, _⟩ := portfolioLayout.readBytes_pre b (i := 2) (hnd 2) hSzP
  refine ⟨(dmp_mkt_mem hMem _).trans
      (TxBuilderAuto.readStruct b (hnd 1) (svm_codec Market) (size_le accounts.hM accounts.szM)),
    (dmp_hdr_mem hMem _).trans hH0.symm, fun j hj => ?_⟩
  have hLegMem : Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) =
      Leg.read b.sPre (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := by
    simp only [Leg.read, readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU8, hMem]
  exact hLegMem.trans (hL0 j hj).symm

end Percolator.Verify.TypedLiqFeeStep

#print axioms Percolator.Verify.TypedLiqFeeStep.effQtyCeilNat_mul_le
#print axioms Percolator.Verify.TypedLiqFeeStep.liqFeeExact_le_eff_slack
#print axioms Percolator.Verify.TypedLiqFeeStep.liqFeeExact_le_raw_slack
#print axioms Percolator.Verify.TypedLiqFeeStep.sumPosPnl_update_eq
#print axioms Percolator.Verify.TypedLiqFeeStep.liqPostFresh_any_fee
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqFeeStep."
