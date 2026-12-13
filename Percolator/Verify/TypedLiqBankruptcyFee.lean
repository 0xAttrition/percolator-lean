/-
  Bankruptcy liquidation fee characterization for Issue #128.
  Proves that any positive-shortfall `settleAndRefreshLeg` leaves zero free capital
  and zero locked maintenance margin on the victim leg, so `handleLiquidate` computes
  `liqFee = 0` and executes the no-CPI `liqFeeBlock` branch (`0` keeper transfer).
-/
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedLiqForwardHelpers
import Percolator.Verify.TypedCommitAndSplBridge
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqBankruptcyFee

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1

private theorem lockRebal_zero (newMm tlm : UInt64) :
    lockRebal 0 newMm 0 tlm = (0, 0, tlm) := by
  unfold lockRebal minU
  by_cases hgt : newMm > 0
  · simp [hgt]
  · simp [hgt]

theorem syncLegMargins_zero_avail {d m p : Ptr} (pf : PFrame d m p) {i slot : UInt64}
    (hi : i.toNat < 8) {s t : SvmState} (room : StackRoom s 40)
    (hcap : (PortfolioHeader.read s p).capital = 0)
    (hlock : (Leg.read s (legPtrAt p i)).lockedMm = 0)
    (h : syncLegMargins m p i slot s = .ok () t) :
    (PortfolioHeader.read t p).capital = 0 ∧ (Leg.read t (legPtrAt p i)).lockedMm = 0 := by
  obtain ⟨newMm, newIm, _, _, c, _, _, _, _⟩ :=
    syncLegMargins_spec pf hi slot s t rfl rfl rfl rfl room h
  have rh := c.rh
  have rl := c.rl
  simp only [hcap, hlock, lockRebal_zero] at rh rl
  exact ⟨congrArg PortfolioHeader.capital rh, congrArg Leg.lockedMm rl⟩

theorem realizeWinnerPnl_zero_noop {d m p r : Ptr} {s t : SvmState}
    (h : realizeWinnerPnl d m p 0 s = .ok r t) :
    r = 0 ∧ t = s := by
  unfold realizeWinnerPnl at h
  simp [pure] at h
  injection h with h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem firewall_shortfall_zero_posPnl {d m p lp : Ptr} (f : Frame d m p lp)
    (posPnl loss : UInt64) (allowBankrupt : Bool) {s s' : SvmState}
    {ret : UInt64 × UInt64}
    (h : settleFirewallLoss d m p lp posPnl loss allowBankrupt s = .ok ret s')
    (bad : 0 < ret.2.toNat) :
    ret.1 = 0 ∧ (PortfolioHeader.read s' p).capital = 0 ∧
      (Leg.read s' lp).lockedMm = 0 := by
  have hsp := settleFirewallLoss_spec f posPnl loss allowBankrupt s s' ret rfl rfl rfl rfl h
  obtain ⟨hr1, hr2, _, _, D', M', H', L', c, _, _, _, _, _, _, _, _, _, hzero⟩ := hsp
  have hne : ret.2 ≠ 0 := by
    intro e
    rw [e] at bad
    exact Nat.lt_irrefl 0 bad
  obtain ⟨hc0, hl0⟩ := hzero hne
  have hr1z : ret.1 = 0 := by
    by_cases hlt : loss < posPnl
    · have hmb : minU loss posPnl = loss := by
        unfold minU
        simp [hlt]
      have hsub : loss - minU loss posPnl = 0 := by
        rw [hmb]
        exact UInt64.sub_self loss
      have hz : ret.2 = 0 := by
        rw [hr2, hsub, minU_zero_left, UInt64.sub_zero, minU_zero_left, UInt64.sub_zero]
      exact absurd hz hne
    · have hmb : minU loss posPnl = posPnl := by
        unfold minU
        simp [hlt]
      rw [hr1, hmb]
      exact UInt64.sub_self posPnl
  exact ⟨hr1z, c.rh ▸ hc0, c.rl ▸ hl0⟩

private theorem tailK_zero_avail {d m p : Ptr} (pf : PFrame d m p) {i slot r0 rr : UInt64}
    (hi : i.toNat < 8) {s t : SvmState} (room : StackRoom s 40)
    (hcap : (PortfolioHeader.read s p).capital = 0)
    (hlock : (Leg.read s (legPtrAt p i)).lockedMm = 0)
    (h : tailK d m p i slot 0 r0 s = .ok rr t) :
    rr = r0 ∧ (PortfolioHeader.read t p).capital = 0 ∧
      (Leg.read t (legPtrAt p i)).lockedMm = 0 := by
  unfold tailK at h
  obtain ⟨v, s1, h1, h'⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := realizeWinnerPnl_zero_noop h1
  obtain ⟨_, s2, h2, h''⟩ := (bind_ok_iff ..).mp h'
  obtain ⟨hLeg, hMem⟩ := Leg.read_after_set_posPnl (legPtrAt p i) 0 s1 s2 (pf.leg hi).vl h2
  have hcap2 : (PortfolioHeader.read s2 p).capital = 0 := by
    have hp := PortfolioHeader.read_eq_of_memStackOr (pf.leg hi).vp hMem (fun _ hx hW =>
      not_inSpan_of_spansDisjoint (pf.leg hi).pl
        (inFieldSpans_inSpan (pf.leg hi).vl (by decide) hW) hx)
    rw [hp]
    exact hcap
  have hlock2 : (Leg.read s2 (legPtrAt p i)).lockedMm = 0 := by
    rw [hLeg]
    exact hlock
  obtain ⟨_, s3, h3, h'''⟩ := (bind_ok_iff ..).mp h''
  have hroom2 : StackRoom s2 40 := StackRoom.of_sp_eq room (storeU64_sp h2)
  obtain ⟨hc3, hl3⟩ := syncLegMargins_zero_avail pf hi hroom2 hcap2 hlock2 h3
  obtain ⟨hr, rfl⟩ := (pure_ok_iff ..).mp h'''
  exact ⟨hr, hc3, hl3⟩

private theorem finK_zero_avail {d m p : Ptr} (pf : PFrame d m p) {i slot kSide r0 rr : UInt64}
    (hi : i.toNat < 8) {s t : SvmState} (room : StackRoom s 40)
    (hcap : (PortfolioHeader.read s p).capital = 0)
    (hlock : (Leg.read s (legPtrAt p i)).lockedMm = 0)
    (h : finK d m p i slot kSide 0 r0 s = .ok rr t) :
    rr = r0 ∧ (PortfolioHeader.read t p).capital = 0 ∧
      (Leg.read t (legPtrAt p i)).lockedMm = 0 := by
  unfold finK at h
  obtain ⟨_, s1, h1, h'⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hLeg, hMem⟩ := Leg.read_after_set_entryK (legPtrAt p i) kSide s s1 (pf.leg hi).vl h1
  have hcap1 : (PortfolioHeader.read s1 p).capital = 0 := by
    have hp := PortfolioHeader.read_eq_of_memStackOr (pf.leg hi).vp hMem (fun _ hx hW =>
      not_inSpan_of_spansDisjoint (pf.leg hi).pl
        (inFieldSpans_inSpan (pf.leg hi).vl (by decide) hW) hx)
    rw [hp]
    exact hcap
  have hlock1 : (Leg.read s1 (legPtrAt p i)).lockedMm = 0 := by
    rw [hLeg]
    exact hlock
  exact tailK_zero_avail pf hi (StackRoom.of_sp_eq room (storeU64_sp h1)) hcap1 hlock1 h'

private theorem tailK_ret_eq {d m p : Ptr} {i slot pp r0 rr : UInt64} {s t : SvmState}
    (h : tailK d m p i slot pp r0 s = .ok rr t) : rr = r0 := by
  unfold tailK at h
  obtain ⟨_, _, _, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨_, _, _, h3⟩ := (bind_ok_iff ..).mp h2
  exact ((pure_ok_iff ..).mp h3).1

private theorem finK_ret_eq {d m p : Ptr} {i slot kSide pp r0 rr : UInt64} {s t : SvmState}
    (h : finK d m p i slot kSide pp r0 s = .ok rr t) : rr = r0 := by
  unfold finK at h
  obtain ⟨_, _, _, h1⟩ := (bind_ok_iff ..).mp h
  exact tailK_ret_eq h1

/-- Any positive-shortfall `settleAndRefreshLeg` drains free capital and leg `lockedMm` to `0`. -/
theorem mode0_shortfall_zero_avail {d m p : Ptr} (pf : PFrame d m p) {i slot sf : UInt64}
    (hi : i.toNat < 8) {s t : SvmState} (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i slot true s = .ok sf t)
    (bad : 0 < sf.toNat) :
    (PortfolioHeader.read t p).capital = 0 ∧ (Leg.read t (legPtrAt p i)).lockedMm = 0 := by
  have f := pf.leg hi
  have hSF : ∀ pp loss sa sb x, settleFirewallLoss d m p (legPtrAt p i) pp loss true sa = .ok x sb →
      sb.stackSp = sa.stackSp := fun pp loss sa sb x hx =>
    Percolator.Verify.TypedCommitAndSplBridge.settleFirewallLoss_sp d m p (legPtrAt p i) pp loss
      true hx
  unfold settleAndRefreshLeg at run
  change (do
    let lp := legPtrAt p i
    let side ← Leg.get_side lp
    let rawB ← Leg.get_rawBasis lp
    let posPnl ← Leg.get_posPnl lp
    if side != SIDE_FLAT && rawB > 0 then
      let kSide ← loadU64 m (if side == SIDE_LONG then Market.kLongOff else Market.kShortOff)
      let entryK ← Leg.get_entryK lp
      if kSide > entryK then
        let rawGain ← mulDiv64Sat rawB (kSide - entryK) (POS_SCALE * K_SCALE)
        let pp' ← creditSatGain m posPnl rawGain
        finK d m p i slot kSide pp' 0
      else if entryK > kSide then
        let loss ← mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
        let x ← settleFirewallLoss d m p lp posPnl loss true
        if x.2 > 0 then
          if (← Market.get_status m) == STATUS_ACTIVE && (← Market.get_buffer m) == 0 then
            Market.set_status m STATUS_WINDDOWN
            finK d m p i slot kSide x.1 x.2
          else finK d m p i slot kSide x.1 x.2
        else finK d m p i slot kSide x.1 x.2
      else finK d m p i slot kSide posPnl 0
    else tailK d m p i slot posPnl 0) s = .ok sf t at run
  replace run := bind_loadU8_ok run
  replace run := bind_loadU64_ok run
  replace run := bind_loadU64_ok run
  by_cases hact : ((s.readU8 (legPtrAt p i + Leg.sideOff) != SIDE_FLAT) &&
      decide (s.readU64 (legPtrAt p i + Leg.rawBasisOff) > 0)) = true
  · simp only [hact, ↓reduceIte] at run
    replace run := bind_loadU64_ok run
    replace run := bind_loadU64_ok run
    generalize hks : s.readU64 (m + if (s.readU8 (legPtrAt p i + Leg.sideOff) == SIDE_LONG) = true
      then Market.kLongOff else Market.kShortOff) = kS at run
    by_cases hg : kS > s.readU64 (legPtrAt p i + Leg.entryKOff)
    · simp only [hg, ↓reduceIte] at run
      obtain ⟨_, _, _, r1⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, _, _, r2⟩ := (bind_ok_iff ..).mp r1
      have h0 : sf = 0 := finK_ret_eq r2
      rw [h0] at bad
      exact absurd bad (Nat.lt_irrefl 0)
    · simp only [hg, ↓reduceIte] at run
      by_cases hl : s.readU64 (legPtrAt p i + Leg.entryKOff) > kS
      · simp only [hl, ↓reduceIte] at run
        obtain ⟨loss, s1, h1, r1⟩ := (bind_ok_iff ..).mp run
        obtain ⟨_, hstep⟩ := mulDiv64CeilSat_spec (by decide) (room.mono (by omega)) h1
        obtain ⟨x, s2, h2, r2⟩ := (bind_ok_iff ..).mp r1
        have hsp2 : StackRoom s2 40 :=
          (MathSpecs.StackStep.room_after room (StackStep.of_sp hstep.1 (hSF _ _ _ _ _ h2))).mono
            (by omega)
        by_cases hpos : x.2 > 0
        · simp only [hpos, ↓reduceIte] at r2
          have hbadx : 0 < x.2.toNat := UInt64.lt_iff_toNat_lt.mp hpos
          obtain ⟨hx1, hc2, hl2⟩ := firewall_shortfall_zero_posPnl f _ loss true h2 hbadx
          rw [hx1] at r2
          replace r2 := bind_loadU8_ok r2
          replace r2 := bind_loadU64_ok r2
          by_cases hwd : ((s2.readU8 (m + Market.statusOff) == STATUS_ACTIVE) &&
              (s2.readU64 (m + Market.bufferOff) == 0)) = true
          · simp only [hwd, ↓reduceIte] at r2
            obtain ⟨_, s3, h3, r3⟩ := (bind_ok_iff ..).mp r2
            obtain ⟨_, hMem3⟩ := Market.read_after_set_status m STATUS_WINDDOWN s2 s3 pf.vm h3
            have hc3 : (PortfolioHeader.read s3 p).capital = 0 := by
              have hp := PortfolioHeader.read_eq_of_memStackOr f.vp hMem3 (fun _ hx hW =>
                not_inSpan_of_spansDisjoint (spansDisjoint_symm f.mp)
                  (inFieldSpans_inSpan f.vm (by decide) hW) hx)
              rw [hp]
              exact hc2
            have hl3 : (Leg.read s3 (legPtrAt p i)).lockedMm = 0 := by
              have hl := Leg.read_eq_of_memStackOr f.vl hMem3 (fun _ hx hW =>
                not_inSpan_of_spansDisjoint (spansDisjoint_symm f.ml)
                  (inFieldSpans_inSpan f.vm (by decide) hW) hx)
              rw [hl]
              exact hl2
            exact (finK_zero_avail pf hi (StackRoom.of_sp_eq hsp2 (storeU8_sp h3)) hc3 hl3 r3).2
          · simp only [hwd, Bool.false_eq_true, ↓reduceIte] at r2
            exact (finK_zero_avail pf hi hsp2 hc2 hl2 r2).2
        · simp only [hpos, ↓reduceIte] at r2
          have hret : sf = x.2 := finK_ret_eq r2
          rw [hret] at bad
          have hgt : x.2 > 0 := UInt64.lt_iff_toNat_lt.mpr bad
          exact absurd hgt hpos
      · simp only [hl, ↓reduceIte] at run
        have h0 : sf = 0 := finK_ret_eq run
        rw [h0] at bad
        exact absurd bad (Nat.lt_irrefl 0)
  · simp only [hact, Bool.false_eq_true, ↓reduceIte] at run
    have h0 : sf = 0 := tailK_ret_eq run
    rw [h0] at bad
    exact absurd bad (Nat.lt_irrefl 0)

/-- Closes #128: any bankruptcy (`shortfall > 0`) `settleAndRefreshLeg` makes `liqFeeExact = 0`. -/
theorem mode0_liqFee_zero {d m p : Ptr} (pf : PFrame d m p) {i slot sf : UInt64}
    (hi : i.toNat < 8) {s t : SvmState} (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i slot true s = .ok sf t)
    (bad : 0 < sf.toNat) (eff mark bps : Nat) :
    liqFeeExact eff mark bps ((PortfolioHeader.read t p).capital.toNat +
      (Leg.read t (legPtrAt p i)).lockedMm.toNat) = 0 := by
  obtain ⟨hc, hl⟩ := mode0_shortfall_zero_avail pf hi room run bad
  rw [hc, hl]
  simp [liqFeeExact]

/-- End-to-end corollary on `handleLiquidate`: any successful `mode = 0` bankruptcy liquidation
computes `liqFee = 0` and takes the zero-CPI `liqFeeBlock` path (`sFee = sFeeIn`, no keeper
token transfer). -/
theorem mode0_handleLiquidate_zero_fee {input : Ptr} {s sPost : SvmState}
    (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView)
        (slice : LeanSVM.ByteSlice) (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr) (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      LiqExtras dex mkt victim liqTok mint vault tokProg pid mode side n reqQty rawB slotIdx
        curSlot mid shortfall freshCtx sSettle sFresh sPost ∧
      (mode = 0 →
        0 < shortfall.toNat ∧
        (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital = 0 ∧
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm = 0 ∧
        ∃ (liqFee closeEff : UInt64) (sE sFeeIn sFee : SvmState),
          sideEffQty (AccountView.dataPtr mkt) side
            (TypedLiqPhases.liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
              (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB)
            sFresh = .ok closeEff sE ∧
          liqFee = 0 ∧
          StepOK sFresh sFeeIn 56 ∧
          TypedLiqPhases.liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim)
            (legPtrAt (AccountView.dataPtr victim) slotIdx)
            (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
            (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm
            liqFee tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
          sFee = sFeeIn) := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sD4, sFresh, hHead, hExt, _⟩ :=
    handleLiquidate_trigger_and_exact_fee hSp hPF h
  refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sD4, sFresh, hHead, hExt, ?_⟩
  intro hmode
  obtain ⟨hSet, _, hDMP, _, _, _, _, _, hi, _, _, _, hStkIn, _⟩ := hHead
  obtain ⟨hUnp, _, _, _, _, _, hSettle⟩ := hSet
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hUnp hDMP
  have hbad : 0 < shortfall.toNat := by
    rcases hExt.2.1 with hm1 | hpos
    · rw [hmode] at hm1
      cases hm1
    · exact hpos
  have hroomIn : StackRoom sIn 56 := by
    have hsp := hStkIn.2
    exact (MathSpecs.StackStep.room_after hSp hsp).mono (by omega)
  have hSettleTrue : settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) slotIdx curSlot true sIn = .ok shortfall sSettle := by
    simpa [hmode] using hSettle
  obtain ⟨hc, hl⟩ := mode0_shortfall_zero_avail pf hi hroomIn hSettleTrue hbad
  obtain ⟨liqFee, closeEff, sE, sFeeIn, sFee, hSideEff, hFeeNat, hStepIn, hFeeBlk, _⟩ := hExt.2.2
  have hFeeZeroNat : liqFee.toNat = 0 := by
    rw [hFeeNat, hc, hl]
    simp [liqFeeExact]
  have hFeeZero : liqFee = 0 := UInt64.toNat_inj.mp hFeeZeroNat
  have hFeeEq : sFee = sFeeIn := by
    have h0 := liqFeeBlock_zero (AccountView.dataPtr dex) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) slotIdx)
      (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
      (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm
      tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn
    rw [hFeeZero] at hFeeBlk
    have hEq := hFeeBlk.symm.trans h0
    injection hEq
  exact ⟨hbad, hc, hl, liqFee, closeEff, sE, sFeeIn, sFee, hSideEff, hFeeZero, hStepIn, hFeeBlk,
    hFeeEq⟩

end Percolator.Verify.TypedLiqBankruptcyFee

#print axioms Percolator.Verify.TypedLiqBankruptcyFee.mode0_shortfall_zero_avail
#print axioms Percolator.Verify.TypedLiqBankruptcyFee.mode0_liqFee_zero
#print axioms Percolator.Verify.TypedLiqBankruptcyFee.mode0_handleLiquidate_zero_fee

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqBankruptcyFee."
