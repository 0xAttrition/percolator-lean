import Percolator.Verify.TypedLiqMode1Exact

namespace Percolator.Verify.TypedLiqMode1Headline
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedOpenSettleEquity Percolator.Verify.TypedLiqMode1Helpers2
open Percolator.Verify.TypedLiqMode1Exact

/-- Clean CPI-transfer frame condition for the fee transfer CPI. -/
def FeeCpiFrame (d m v k : Ptr) (u sFee : SvmState) : Prop :=
  MemStackOr u sFee (fun x => ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x ∧
    ¬ inSpan v PflOff.size x ∧ ¬ inSpan k PflOff.size x) ∧
  StackRoom sFee 600

/-- Ceiling effective-qty formula matching `effQtyCeil` on a market side. -/
def sideEffQtyNat (mkt : Market) (side : UInt8) (rawClose : UInt64) : Nat :=
  let oi := if side = SIDE_LONG then mkt.oiLong else mkt.oiShort
  let rb := if side = SIDE_LONG then mkt.rawBasisLong else mkt.rawBasisShort
  if rb = 0 then 0 else if oi ≥ rb then rawClose.toNat
  else (rawClose.toNat * oi.toNat + rb.toNat - 1) / rb.toNat

/-- Full value-level result of a successful mode-1 `handleLiquidate` (partial or full,
arbitrary `reqQty` and arbitrary `liqFeeBps`). -/
structure Mode1LiqSummary (m v k : Ptr) (side : UInt8) (reqQty rawB slotIdx liqFee rawClose : UInt64)
    (s sSettle sPost : SvmState) (keeperSlot : UInt64) (sKSet : SvmState) : Prop where
  slotLt : slotIdx.toNat < 8
  keeperSlotLt : keeperSlot.toNat < 8
  rawCloseDef : rawClose = liqRawClose 0 (PortfolioHeader.read sSettle v).capital
    (Leg.read sSettle (legPtrAt v slotIdx)).lockedMm reqQty rawB
  underMargined : legEquityState sSettle v slotIdx < (Leg.read sSettle (legPtrAt v slotIdx)).cachedMm.toNat
  feeExact : liqFee.toNat = liqFeeExact (sideEffQtyNat (Market.read s m) side rawClose)
    (Market.read s m).markPrice.toNat (Market.read s m).liqFeeBps.toNat
    ((PortfolioHeader.read sSettle v).capital.toNat +
      (Leg.read sSettle (legPtrAt v slotIdx)).lockedMm.toNat)
  victimEntrySettlePort : MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt v slotIdx)) 0
    (portfolioEquityState s v) (portfolioEquityState sSettle v)
  victimEntrySettleLeg : MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt v slotIdx)) 0
    (legEquityState s v slotIdx) (legEquityState sSettle v slotIdx)
  victimPostPortExact : portfolioEquityState sPost v + liqFee.toNat = portfolioEquityState sSettle v
  victimPostLegExact : legEquityState sPost v slotIdx + liqFee.toNat = legEquityState sSettle v slotIdx
  mktOiRawAdlUnchanged : MktTradeFieldsEq (Market.read sPost m) (Market.read s m)
  keeperSide : (Leg.read sPost (legPtrAt k keeperSlot)).side = side
  keeperRawGain : (Leg.read sPost (legPtrAt k keeperSlot)).rawBasis.toNat =
    (if (Leg.read s (legPtrAt k keeperSlot)).active = 0 then 0
     else (Leg.read s (legPtrAt k keeperSlot)).rawBasis.toNat) + rawClose.toNat
  keeperEntryK :
    ((Leg.read s (legPtrAt k keeperSlot)).active = 0 ∨
     (Leg.read s (legPtrAt k keeperSlot)).side = SIDE_FLAT ∨
     (Leg.read s (legPtrAt k keeperSlot)).rawBasis ≠ 0) →
    (Leg.read sPost (legPtrAt k keeperSlot)).entryK =
      if side = SIDE_LONG then (Market.read s m).kLong else (Market.read s m).kShort
  keeperPostSettlePortEq : portfolioEquityState sPost k = portfolioEquityState sKSet k
  keeperPostSettleLegEq : legEquityState sPost k keeperSlot = legEquityState sKSet k keeperSlot
  keeperEntrySettlePort :
    ((Leg.read s (legPtrAt k keeperSlot)).active = 0 →
      portfolioEquityState sPost k + (Leg.read s (legPtrAt k keeperSlot)).posPnl.toNat =
        portfolioEquityState s k) ∧
    ((Leg.read s (legPtrAt k keeperSlot)).active ≠ 0 →
      MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt k keeperSlot)) 0
        (portfolioEquityState s k) (portfolioEquityState sPost k))
  keeperEntrySettleLeg :
    ((Leg.read s (legPtrAt k keeperSlot)).active = 0 →
      legEquityState sPost k keeperSlot = (PortfolioHeader.read s k).capital.toNat) ∧
    ((Leg.read s (legPtrAt k keeperSlot)).active ≠ 0 →
      MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt k keeperSlot)) 0
        (legEquityState s k keeperSlot) (legEquityState sPost k keeperSlot))

private theorem wall_disj_keeper {d m v k : Ptr} (fr : Mode1Frame d m v k) {i : UInt64} (hi : i.toNat < 8) :
    ∀ x, inSpan k PflOff.size x → ¬ Wall d m v (legPtrAt v i) x := by
  intro x hx hw
  rcases hw with hd | hm | hv | hl
  · exact not_inSpan_of_spansDisjoint fr.pfK.dp hx (inFieldSpans_inSpan fr.pfV.vd (by decide) hd)
  · exact not_inSpan_of_spansDisjoint fr.pfK.mp hx (inFieldSpans_inSpan fr.pfV.vm (by decide) hm)
  · exact not_inSpan_of_spansDisjoint fr.disjVK hx (inFieldSpans_inSpan fr.pfV.vp (by decide) hv)
  · have hL := inFieldSpans_inSpan (fr.pfV.leg hi).vl (by decide) hl
    have hV := Specs.legLayout.elemSpan_sub_totalSpan fr.pfV.vp hi ((legLayout_ptr v i).symm ▸ hL)
    exact not_inSpan_of_spansDisjoint fr.disjVK hx hV

private theorem markSettle_congr {m1 m2 : Market} {L : Leg} {sf : UInt64} {a b : Nat}
    (hm : MktTradeFieldsEq m1 m2) :
    MarkSettleEquityRule m1 L sf a b ↔ MarkSettleEquityRule m2 L sf a b := by
  unfold MarkSettleEquityRule
  rw [hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1]

/-- **Issue #132 Deliverable 3 (compiled `handleLiquidate` mode-1 exactness):**
For every successful mode-1 `handleLiquidate` (partial `reqQty > 0` or full `reqQty = 0`,
arbitrary `liqFeeBps`): victim equity changes by `-liqFee`, keeper leg gains `rawClose` at
`entryK = kSide` with zero post-settle equity change, and market OI/rawBasis/ADL are unchanged. -/
theorem handleLiquidate_mode1_exact {input : Ptr} {s sPost : SvmState}
    (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (hMode1 : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode : UInt8),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      loadOptU8 slice.ptr slice.len 1 s = .ok mode s → mode = 1)
    (hKeepFrame : ∀ (dex mkt victim keeper owner : AccountView) (pid : Ptr) (sFee : SvmState),
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) →
      TakerGuards dex victim keeper owner pid sFee →
      Mode1Frame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr keeper))
    (hCpiFrame : ∀ (dex mkt victim liqTok mint vault tokProg keeper : AccountView)
      (fee : UInt64) (dec bump : UInt8) (u sFee : SvmState),
      Mode1Frame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr keeper) →
      StackRoom u 1600 →
      LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault fee dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump u = .ok () sFee →
      FeeCpiFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr keeper) u sFee)
    (hRun : handleLiquidate input s = .ok () sPost) :
    ∃ (mkt victim keeper : AccountView) (side : UInt8)
      (reqQty rawB slotIdx liqFee rawClose keeperSlot : UInt64) (sSettle sKSet : SvmState),
      Mode1LiqSummary (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        (AccountView.dataPtr keeper) side reqQty rawB slotIdx liqFee rawClose
        s sSettle sPost keeperSlot sKSet := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, sf, freshCtx, sIn, sSettle, sD4, sFresh, hHead, hExt, _⟩ :=
    handleLiquidate_trigger_and_exact_fee hSp hPF hRun
  have hModeEq : mode = 1 := hMode1 dex mkt victim liqTok mint vault tokProg slice pid mode
    hHead.1.1 hHead.1.2.1
  subst hModeEq
  have pfV := hPF dex mkt victim liqTok mint vault tokProg slice pid hHead.1.1 hHead.2.2.1
  have hiV : slotIdx.toNat < 8 := hHead.2.2.2.2.2.2.2.2.1
  have hInStk : Stk s sIn 40 := hHead.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFreshStk : Stk sSettle sFresh (48 + 192) := hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAllStep : StackStep s sFresh 336 := hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSettleRun := hHead.1.2.2.2.2.2.2
  have hRmIn : StackRoom sIn 56 := hInStk.2.room_after (hSp.mono (by omega))
  obtain ⟨hVSetPort, hVSetLeg, hVSetAb, _, hVSetMkt, _, _, _⟩ :=
    settleAndRefreshLeg_equity pfV hiV hRmIn hSettleRun
  have hSfZero : sf = 0 := by
    by_cases hz : sf = 0
    · exact hz
    · exact Bool.noConfusion (hVSetAb hz)
  subst hSfZero
  obtain ⟨hTrig, _, liqFee, closeEff, sE, sFeeIn, sFee, hSideEff, hFeeEq, hFeeStep, hFeeRun, hTailRun⟩ := hExt
  have hUnder : legEquityState sSettle (AccountView.dataPtr victim) slotIdx <
      (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).cachedMm.toNat := by
    rcases hTrig with hPos | hLt
    · exact absurd hPos (by decide)
    · exact hLt
  obtain ⟨_, keeper, owner, _, _, hGuards, oiSide, hMode1Run⟩ :=
    liqTail_mode1_split dex mkt victim tokProg pid n 0 side _ curSlot mid freshCtx slotIdx hTailRun
  have fr := hKeepFrame dex mkt victim keeper owner pid sFee pfV hGuards
  let d := AccountView.dataPtr dex
  let m := AccountView.dataPtr mkt
  let v := AccountView.dataPtr victim
  let k := AccountView.dataPtr keeper
  have hMktIn : Market.read sIn m = Market.read s m :=
    Market.read_eq_of_memStackOr pfV.vm hInStk.1 (fun _ _ bad => bad)
  have hVIn := equity_eq_of_memStackOr pfV.vp hiV hInStk.1 (fun _ _ bad => bad)
  have hSetToFeeIn : MemStackOr sSettle sFeeIn (fun _ => False) := hFreshStk.1.trans_same hFeeStep.2.1
  have hVFeeIn := equity_eq_of_memStackOr pfV.vp hiV hSetToFeeIn (fun _ _ bad => bad)
  have hMktFresh : Market.read sFresh m = Market.read sSettle m :=
    Market.read_eq_of_memStackOr pfV.vm hFreshStk.1 (fun _ _ bad => bad)
  have hMktFeeIn : Market.read sFeeIn m = Market.read sSettle m :=
    Market.read_eq_of_memStackOr pfV.vm hSetToFeeIn (fun _ _ bad => bad)
  have hRmFeeIn : StackRoom sFeeIn 1656 := (hAllStep.trans hFeeStep.1).room_after (hSp.mono (by omega))
  have hFeeBound : liqFee.toNat ≤ (PortfolioHeader.read sSettle v).capital.toNat +
      (Leg.read sSettle (legPtrAt v slotIdx)).lockedMm.toNat := by
    rw [hFeeEq]
    exact Nat.min_le_right _ _
  have hKIn := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) hInStk.1 (fun _ _ bad => bad)
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m v slotIdx false
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctxVSet, _⟩, _⟩ :=
    settleAndRefreshLeg_spec pfV hiV curSlot false sIn sSettle 0 rfl rfl rfl rfl hRmIn hSF hRW hSettleRun
  have hKVSet := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) ctxVSet.w (wall_disj_keeper fr hiV)
  have hKFeeIn := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) hSetToFeeIn (fun _ _ bad => bad)
  have hFeeSummary :
      portfolioEquityState sFee v + liqFee.toNat = portfolioEquityState sSettle v ∧
      legEquityState sFee v slotIdx + liqFee.toNat = legEquityState sSettle v slotIdx ∧
      Market.read sFee m = Market.read sSettle m ∧
      PortfolioHeader.read sFee k = PortfolioHeader.read s k ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read sFee (legPtrAt k j) = Leg.read s (legPtrAt k j)) ∧
      portfolioEquityState sFee k = portfolioEquityState s k ∧
      StackRoom sFee 600 := by
    rcases liqFeeBlock_equity pfV hiV (congrArg PortfolioHeader.capital hVFeeIn.1)
        (congrArg Leg.lockedMm (hVFeeIn.2.1 slotIdx hiV)) hFeeBound hFeeRun with
      ⟨rfl, rfl⟩ | ⟨_, u, hUPort, hULeg, hUMkt, _, _, hUW, hUSp, hUCpi⟩
    · refine ⟨by rw [hVFeeIn.2.2.1, UInt64.toNat_zero, Nat.add_zero],
        by rw [hVFeeIn.2.2.2, UInt64.toNat_zero, Nat.add_zero], hMktFeeIn,
        hKFeeIn.1.trans (hKVSet.1.trans hKIn.1),
        fun j hj => (hKFeeIn.2.1 j hj).trans ((hKVSet.2.1 j hj).trans (hKIn.2.1 j hj)),
        hKFeeIn.2.2.1.trans (hKVSet.2.2.1.trans hKIn.2.2.1), hRmFeeIn.mono (by omega)⟩
    · have hKU := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) hUW (wall_disj_keeper fr hiV)
      have hRmU : StackRoom u 1600 := StackRoom.of_sp_eq (hRmFeeIn.mono (by omega)) hUSp
      obtain ⟨hCpiMem, hRmFee⟩ := hCpiFrame dex mkt victim liqTok mint vault tokProg keeper
        liqFee (Dex.read sFeeIn d).decimals (Dex.read sFeeIn d).vaultBump u sFee fr hRmU hUCpi
      have hVCpi := equity_eq_of_memStackOr pfV.vp hiV hCpiMem (fun _ hx hw => hw.2.2.1 hx)
      have hKCpi := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) hCpiMem (fun _ hx hw => hw.2.2.2 hx)
      have hMCpi : Market.read sFee m = Market.read u m :=
        Market.read_eq_of_memStackOr pfV.vm hCpiMem (fun _ hx hw => hw.2.1 hx)
      refine ⟨by rw [hVCpi.2.2.1, hUPort, hVFeeIn.2.2.1],
        by rw [hVCpi.2.2.2, hULeg, hVFeeIn.2.2.2],
        hMCpi.trans (hUMkt.trans hMktFeeIn),
        hKCpi.1.trans (hKU.1.trans (hKFeeIn.1.trans (hKVSet.1.trans hKIn.1))),
        fun j hj => (hKCpi.2.1 j hj).trans ((hKU.2.1 j hj).trans
          ((hKFeeIn.2.1 j hj).trans ((hKVSet.2.1 j hj).trans (hKIn.2.1 j hj)))),
        hKCpi.2.2.1.trans (hKU.2.2.1.trans (hKFeeIn.2.2.1.trans (hKVSet.2.2.1.trans hKIn.2.2.1))),
        hRmFee⟩
  obtain ⟨hFeeVPort, hFeeVLeg, hFeeMkt, hFeeKHdr, hFeeKLegs, hFeeKPort, hRmFee⟩ := hFeeSummary
  obtain ⟨keeperSlot, sKSet, hRes, hRestVLeg⟩ := mode1Rest_exact fr hiV hRmFee hMode1Run
  have hMktS : MktTradeFieldsEq (Market.read sFee m) (Market.read s m) := by
    rw [hFeeMkt]
    exact hVSetMkt.trans (hMktIn ▸ MktTradeFieldsEq.refl _)
  have hMktBps : (Market.read sFresh m).liqFeeBps = (Market.read s m).liqFeeBps := by
    rw [hMktFresh]
    have hEq1 := TypedTradeWire3.settleAndRefreshLeg_pres pfV hiV curSlot
      ((findLegLoop_spec (h := hHead.1.2.2.2.2.1)).2.elim (·.2.2.1.1) fun bad => absurd (bad.1 ▸ hiV) (by decide))
      hRmIn hSettleRun
    exact (congrArg (fun x => x.2.liqFeeBps) hEq1.2.1.2.2.2.2.2.2.1).trans (congrArg Market.liqFeeBps hMktIn)
  have hMktMark : (Market.read sFresh m).markPrice = (Market.read s m).markPrice := by
    rw [hMktFresh]
    exact hVSetMkt.2.2.2.2.2.2.2.2.trans (congrArg Market.markPrice hMktIn)
  have hCloseEffVal : closeEff.toNat = sideEffQtyNat (Market.read s m) side
      (liqRawClose 0 (PortfolioHeader.read sSettle v).capital
        (Leg.read sSettle (legPtrAt v slotIdx)).lockedMm reqQty rawB) := by
    unfold sideEffQty at hSideEff
    replace hSideEff := SvmPeel.bind_loadU64_ok hSideEff
    replace hSideEff := SvmPeel.bind_loadU64_ok hSideEff
    have hEff := (effQtyCeil_spec (hAllStep.room_after (hSp.mono (by omega))) hSideEff).1
    have hMktFrS : MktTradeFieldsEq (Market.read sFresh m) (Market.read s m) :=
      hMktFresh ▸ (hVSetMkt.trans (hMktIn ▸ MktTradeFieldsEq.refl _))
    have hOiEq : sFresh.readU64 (m + if (side == SIDE_LONG) = true
        then Market.oiLongOff else Market.oiShortOff) =
        if side = SIDE_LONG then (Market.read s m).oiLong else (Market.read s m).oiShort := by
      by_cases hl : side = SIDE_LONG
      · simp only [hl, beq_self_eq_true, ↓reduceIte]
        exact hMktFrS.1
      · simp only [hl, beq_iff_eq, ↓reduceIte]
        exact hMktFrS.2.1
    have hRbEq : sFresh.readU64 (m + if (side == SIDE_LONG) = true
        then Market.rawBasisLongOff else Market.rawBasisShortOff) =
        if side = SIDE_LONG then (Market.read s m).rawBasisLong else (Market.read s m).rawBasisShort := by
      by_cases hl : side = SIDE_LONG
      · simp only [hl, beq_self_eq_true, ↓reduceIte]
        exact hMktFrS.2.2.1
      · simp only [hl, beq_iff_eq, ↓reduceIte]
        exact hMktFrS.2.2.2.1
    dsimp only [sideEffQtyNat, m, v] at hOiEq hRbEq ⊢
    rw [hEff, hOiEq, hRbEq]
  refine ⟨mkt, victim, keeper, side, reqQty, rawB, slotIdx, liqFee,
    liqRawClose 0 (PortfolioHeader.read sSettle v).capital
      (Leg.read sSettle (legPtrAt v slotIdx)).lockedMm reqQty rawB,
    keeperSlot, sSettle, sKSet, ?_⟩
  have hKLegEq := hFeeKLegs keeperSlot hRes.keeperSlotLt
  have hKLegEqS : legEquityState sFee k keeperSlot = legEquityState s k keeperSlot := by
    simp only [legEquityState, hFeeKHdr, hKLegEq]
  refine ⟨hiV, hRes.keeperSlotLt, rfl, hUnder, ?_, ?_, ?_, ?_, ?_, hRes.mktUnchanged.trans hMktS,
    hRes.keeperSide, ?_, ?_, hRes.keeperPostSettlePortEq, hRes.keeperPostSettleLegEq, ?_, ?_⟩
  · rw [hFeeEq, hCloseEffVal, hMktMark, hMktBps]
  · rwa [hMktIn, hVIn.2.1 slotIdx hiV, hVIn.2.2.1] at hVSetPort
  · rwa [hMktIn, hVIn.2.1 slotIdx hiV, hVIn.2.2.2] at hVSetLeg
  · rw [hRes.victimPortEq, hFeeVPort]
  · rw [hRestVLeg, hFeeVLeg]
  · dsimp only [v, k] at hKLegEq ⊢
    simpa only [hKLegEq] using hRes.keeperRawGain
  · intro hValid
    dsimp only [k] at hKLegEq
    have hEk := hRes.keeperEntryK (by simpa only [hKLegEq] using hValid)
    rw [hEk, hMktS.2.2.2.2.2.2.1, hMktS.2.2.2.2.2.2.2.1]
  · constructor
    · intro hA0
      have h1 := hRes.keeperEntrySettlePort.1 (hKLegEq.symm ▸ hA0)
      rwa [hKLegEq, hFeeKPort] at h1
    · intro hAnz
      have h1 := hRes.keeperEntrySettlePort.2 (hKLegEq.symm ▸ hAnz)
      rw [hKLegEq, hFeeKPort] at h1
      exact (markSettle_congr hMktS).mp h1
  · constructor
    · intro hA0
      have h1 := hRes.keeperEntrySettleLeg.1 (hKLegEq.symm ▸ hA0)
      rwa [hFeeKHdr] at h1
    · intro hAnz
      have h1 := hRes.keeperEntrySettleLeg.2 (hKLegEq.symm ▸ hAnz)
      rw [hKLegEq, hKLegEqS] at h1
      exact (markSettle_congr hMktS).mp h1

#print axioms handleLiquidate_mode1_exact
end Percolator.Verify.TypedLiqMode1Headline

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMode1Headline."
