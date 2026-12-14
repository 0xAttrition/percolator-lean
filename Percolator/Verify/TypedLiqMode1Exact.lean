import Percolator.Verify.TypedLiqMode1Helpers2

namespace Percolator.Verify.TypedLiqMode1Exact
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedOpenSettleEquity Percolator.Verify.TypedLiqMode1Helpers2

/-- Frame assumption for a mode-1 liquidation: valid disjoint dex, market, victim, and keeper spans. -/
structure Mode1Frame (d m v k : Ptr) : Prop where
  pfV : PFrame d m v
  pfK : PFrame d m k
  disjVK : spansDisjoint v PflOff.size k PflOff.size

/-- Summary of exact mode-1 takeover effects on victim, keeper, and market from `sFee` to `sPost`. -/
structure Mode1RestResult (m v k : Ptr) (side : UInt8) (rawClose : UInt64)
    (sFee sPost : SvmState) (keeperSlot : UInt64) (keeperSettleState : SvmState) : Prop where
  victimPortEq : portfolioEquityState sPost v = portfolioEquityState sFee v
  victimLegEq : ∀ i : UInt64, i.toNat < 8 →
    (Leg.read sPost (legPtrAt v i)).posPnl = (Leg.read sFee (legPtrAt v i)).posPnl
  mktUnchanged : MktTradeFieldsEq (Market.read sPost m) (Market.read sFee m)
  keeperSlotLt : keeperSlot.toNat < 8
  keeperSide : (Leg.read sPost (legPtrAt k keeperSlot)).side = side
  keeperRawGain : (Leg.read sPost (legPtrAt k keeperSlot)).rawBasis.toNat =
    (if (Leg.read sFee (legPtrAt k keeperSlot)).active = 0 then 0
     else (Leg.read sFee (legPtrAt k keeperSlot)).rawBasis.toNat) + rawClose.toNat
  keeperEntryK :
    ((Leg.read sFee (legPtrAt k keeperSlot)).active = 0 ∨
     (Leg.read sFee (legPtrAt k keeperSlot)).side = SIDE_FLAT ∨
     (Leg.read sFee (legPtrAt k keeperSlot)).rawBasis ≠ 0) →
    (Leg.read sPost (legPtrAt k keeperSlot)).entryK =
      if side = SIDE_LONG then (Market.read sFee m).kLong else (Market.read sFee m).kShort
  keeperPostSettlePortEq : portfolioEquityState sPost k = portfolioEquityState keeperSettleState k
  keeperPostSettleLegEq : legEquityState sPost k keeperSlot = legEquityState keeperSettleState k keeperSlot
  keeperEntrySettlePort :
    ((Leg.read sFee (legPtrAt k keeperSlot)).active = 0 →
      portfolioEquityState sPost k + (Leg.read sFee (legPtrAt k keeperSlot)).posPnl.toNat =
        portfolioEquityState sFee k) ∧
    ((Leg.read sFee (legPtrAt k keeperSlot)).active ≠ 0 →
      MarkSettleEquityRule (Market.read sFee m) (Leg.read sFee (legPtrAt k keeperSlot)) 0
        (portfolioEquityState sFee k) (portfolioEquityState sPost k))
  keeperEntrySettleLeg :
    ((Leg.read sFee (legPtrAt k keeperSlot)).active = 0 →
      legEquityState sPost k keeperSlot = (PortfolioHeader.read sFee k).capital.toNat) ∧
    ((Leg.read sFee (legPtrAt k keeperSlot)).active ≠ 0 →
      MarkSettleEquityRule (Market.read sFee m) (Leg.read sFee (legPtrAt k keeperSlot)) 0
        (legEquityState sFee k keeperSlot) (legEquityState sPost k keeperSlot))

private theorem pflFoot_disj_other {d m p q : Ptr} (pfP : PFrame d m p) (pfQ : PFrame d m q)
    (disj : spansDisjoint q PflOff.size p PflOff.size) :
    ∀ x, inSpan q PflOff.size x → ¬ PflFoot d m p x := by
  intro x hx hf
  rcases hf with hd | hm | hp
  · exact not_inSpan_of_spansDisjoint pfQ.dp hx (inFieldSpans_inSpan pfP.vd (by decide) hd)
  · exact not_inSpan_of_spansDisjoint pfQ.mp hx (inFieldSpans_inSpan pfP.vm (by decide) hm)
  · exact not_inSpan_of_spansDisjoint disj hp hx

/-- Exact accounting for `mode1Rest`: preserves victim equity and market OI/rawBasis/ADL,
credits `rawClose` to keeper at `entryK = kSide` with exact keeper equity rule. -/
theorem mode1Rest_exact {dex mkt victim keeper : AccountView} {side : UInt8}
    {rawClose curSlot mid freshCtx slotIdx oiSide : UInt64} {sFee sPost : SvmState}
    (fr : Mode1Frame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (AccountView.dataPtr keeper))
    (hiV : slotIdx.toNat < 8) (hRoom : StackRoom sFee 600)
    (hRun : mode1Rest dex mkt victim keeper side rawClose curSlot mid freshCtx slotIdx oiSide sFee =
      .ok () sPost) :
    ∃ (keeperSlot : UInt64) (sKAlloc sKSet : SvmState),
      findOrAllocLegSlot (AccountView.dataPtr keeper) (AccountView.keyPtr mkt) mid sFee = .ok keeperSlot sKAlloc ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr keeper) keeperSlot curSlot false sKAlloc = .ok 0 sKSet ∧
      Mode1RestResult (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        (AccountView.dataPtr keeper) side rawClose sFee sPost keeperSlot sKSet ∧
      legEquityState sPost (AccountView.dataPtr victim) slotIdx =
        legEquityState sFee (AccountView.dataPtr victim) slotIdx := by
  let d := AccountView.dataPtr dex
  let m := AccountView.dataPtr mkt
  let v := AccountView.dataPtr victim
  let k := AccountView.dataPtr keeper
  unfold mode1Rest at hRun
  obtain ⟨_, hRun⟩ := bind_require_ok hRun
  obtain ⟨liqSlot, sAlloc, hAlloc, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hiK, _, hKHdrA, _, hKMktA, hKMemA, hKSpA, _, hKOthA, hKBranch⟩ :=
    findOrAllocLegSlot_equity fr.pfK hAlloc
  have hAllocFrame : MemStackOr sFee sAlloc (inSpan k PflOff.size) :=
    fun x hx => hKMemA x fun hw => hx (Or.inr hw)
  have hVicAlloc := equity_eq_of_memStackOr fr.pfV.vp hiV hAllocFrame
    (fun x hx hk => not_inSpan_of_spansDisjoint fr.disjVK hk hx)
  replace hRun := SvmPeel.bind_loadU8_ok hRun
  obtain ⟨hSideOk, hRun⟩ := bind_require_ok hRun
  have hSideOr : (Leg.read sAlloc (legPtrAt k liqSlot)).side = SIDE_FLAT ∨
      (Leg.read sAlloc (legPtrAt k liqSlot)).side = side := by
    have hOr : sAlloc.readU8 (legPtrAt k liqSlot + Leg.sideOff) = SIDE_FLAT ∨
        sAlloc.readU8 (legPtrAt k liqSlot + Leg.sideOff) = side := by
      simpa only [Bool.or_eq_true, beq_iff_eq] using hSideOk
    exact hOr
  obtain ⟨kSf, sKSet, hKSet, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hRmAlloc : StackRoom sAlloc 600 := StackRoom.of_sp_eq hRoom hKSpA
  obtain ⟨hKSetPort, hKSetLeg, hKSetAb, hKSetEk, hKSetMkt, hKSetSide, hKSetRaw, hKSetOth⟩ :=
    settleAndRefreshLeg_equity fr.pfK hiK (hRmAlloc.mono (by omega)) hKSet
  have hKSfZero : kSf = 0 := by
    by_cases hz : kSf = 0
    · exact hz
    · exact Bool.noConfusion (hKSetAb hz)
  subst hKSfZero
  obtain ⟨hKSetSp, hKSetFrame⟩ : StackStep sAlloc sKSet 56 ∧ MemStackOr sAlloc sKSet (PflFoot d m k) := by
    obtain ⟨hL, hSt⟩ := settle_keeps fr.pfK hiK curSlot false (hRmAlloc.mono (by omega)) hKSet
    obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m k liqSlot false
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctxK, _⟩, _⟩ :=
      settleAndRefreshLeg_spec fr.pfK hiK curSlot false sAlloc sKSet 0 rfl rfl rfl rfl
        (hRmAlloc.mono (by omega)) hSF hRW hKSet
    exact ⟨hSt, MemStackOr.weaken (fun _ => wall_pflFoot fr.pfK hiK) ctxK.w⟩
  have hVicKSet := equity_eq_of_memStackOr fr.pfV.vp hiV hKSetFrame
    (pflFoot_disj_other fr.pfK fr.pfV fr.disjVK)
  obtain ⟨_, sKCred, hKCred, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hRmKSet : StackRoom sKSet 544 := hKSetSp.room_after (hRmAlloc.mono (by omega))
  obtain ⟨hCredPort, hCredLeg, hCredRaw, hCredFlat, hCredOpen, hCredMkt, _⟩ :=
    creditLegRaw_equity_and_fields fr.pfK hiK (hRmKSet.mono (by omega)) hKCred
  have hCredFrame : MemStackOr sKSet sKCred (PflFoot d m k) :=
    (creditLegRaw_preserves_inv fr.pfK hiK sKSet sKCred (hRmKSet.mono (by omega)) hKCred).2.2.2
  have hCredSp : StackStep sKSet sKCred 40 :=
    creditLegRaw_stack fr.pfK hiK sKSet sKCred (hRmKSet.mono (by omega)) hKCred
  have hVicKCred := equity_eq_of_memStackOr fr.pfV.vp hiV hCredFrame
    (pflFoot_disj_other fr.pfK fr.pfV fr.disjVK)
  obtain ⟨_, sIm, hIm, hDebitFree⟩ := (bind_ok_iff ..).mp hRun
  have hRmCred : StackRoom sKCred 504 := hCredSp.room_after (hRmKSet.mono (by omega))
  obtain ⟨hImMem, hImSp⟩ := requirePortfolioIm_stack k freshCtx curSlot (hRmCred.mono (by omega)) hIm
  have hVicIm := equity_eq_of_memStackOr fr.pfV.vp hiV hImMem (fun _ _ bad => bad)
  have hKeepIm := equity_eq_of_memStackOr fr.pfK.vp hiK hImMem (fun _ _ bad => bad)
  have hMktIm : Market.read sIm m = Market.read sKCred m :=
    Market.read_eq_of_memStackOr fr.pfK.vm hImMem (fun _ _ bad => bad)
  unfold debitFreeK at hDebitFree
  obtain ⟨_, sDeb, hDeb, hFree⟩ := (bind_ok_iff ..).mp hDebitFree
  have hRmIm : StackRoom sIm 184 := hImSp.room_after (hRmCred.mono (by omega))
  obtain ⟨hDebPort, hDebLeg, _, hDebMkt, hDebOth⟩ := debitLegRaw_equity fr.pfV hiV (hRmIm.mono (by omega)) hDeb
  have hDebFrame : MemStackOr sIm sDeb (PflFoot d m v) :=
    (debitLegRaw_preserves_inv fr.pfV hiV sIm sDeb (hRmIm.mono (by omega)) hDeb).2.2.2
  have hKeepDeb := equity_eq_of_memStackOr fr.pfK.vp hiK hDebFrame
    (pflFoot_disj_other fr.pfV fr.pfK (spansDisjoint_symm fr.disjVK))
  obtain ⟨hFreePort, hFreeLeg, _, hFreeMkt, hFreeOth⟩ := freeLegIfEmpty_equity fr.pfV hiV hFree
  have hFreeW := (freeLegIfEmpty_spec fr.pfV slotIdx hiV sDeb sPost hFree).1
  have hKeepFree := equity_eq_of_memStackOr fr.pfK.vp hiK hFreeW (fun x hx hw => by
    rcases hw with ⟨_, hg, hIn⟩
    have hLeg : inSpan (legPtrAt v slotIdx) Leg.size x := by
      have hg' := List.mem_singleton.mp hg
      subst hg'
      simpa [inFieldSpan] using hIn
    have hV := Specs.legLayout.elemSpan_sub_totalSpan fr.pfV.vp hiV ((legLayout_ptr v slotIdx).symm ▸ hLeg)
    exact not_inSpan_of_spansDisjoint fr.disjVK hx hV)
  have hMktAlloc : MktTradeFieldsEq (Market.read sAlloc m) (Market.read sFee m) := by
    rw [hKMktA]
    exact MktTradeFieldsEq.refl _
  have hMktAll : MktTradeFieldsEq (Market.read sPost m) (Market.read sFee m) :=
    (hFreeMkt ▸ hDebMkt).trans (hMktIm ▸ hCredMkt.trans (hKSetMkt.trans hMktAlloc))
  have hKLegPost : Leg.read sPost (legPtrAt k liqSlot) = Leg.read sKCred (legPtrAt k liqSlot) :=
    (hKeepFree.2.1 liqSlot hiK).trans ((hKeepDeb.2.1 liqSlot hiK).trans (hKeepIm.2.1 liqSlot hiK))
  have hSetSameSide : (Leg.read sKSet (legPtrAt k liqSlot)).side = (Leg.read sAlloc (legPtrAt k liqSlot)).side ∧
      (Leg.read sKSet (legPtrAt k liqSlot)).rawBasis = (Leg.read sAlloc (legPtrAt k liqSlot)).rawBasis :=
    ⟨hKSetSide, hKSetRaw⟩
  have hKSide : (Leg.read sPost (legPtrAt k liqSlot)).side = side := by
    rw [hKLegPost]
    rcases hSideOr with hFl | hEqS
    · exact (hCredFlat (hSetSameSide.1.trans hFl)).1
    · by_cases hFl : (Leg.read sKSet (legPtrAt k liqSlot)).side = SIDE_FLAT
      · exact (hCredFlat hFl).1
      · exact (hCredOpen hFl).1.trans (hSetSameSide.1.trans hEqS)
  have hKRaw : (Leg.read sPost (legPtrAt k liqSlot)).rawBasis.toNat =
      (if (Leg.read sFee (legPtrAt k liqSlot)).active = 0 then 0
       else (Leg.read sFee (legPtrAt k liqSlot)).rawBasis.toNat) + rawClose.toNat := by
    rw [hKLegPost, hCredRaw, hSetSameSide.2]
    rcases hKBranch with ⟨hEqS, _⟩ | ⟨hZero, _, hR0, _, _⟩
    · rw [hEqS]
      have hActNz : (Leg.read sFee (legPtrAt k liqSlot)).active ≠ 0 := by
        simpa [hEqS] using (allocation_effect fr.pfK hAlloc).active
      simp only [hActNz, ↓reduceIte]
    · rw [ite_eq_left hZero, hR0, UInt64.toNat_zero]
  have hKEk : ((Leg.read sFee (legPtrAt k liqSlot)).active = 0 ∨
      (Leg.read sFee (legPtrAt k liqSlot)).side = SIDE_FLAT ∨
      (Leg.read sFee (legPtrAt k liqSlot)).rawBasis ≠ 0) →
      (Leg.read sPost (legPtrAt k liqSlot)).entryK =
        if side = SIDE_LONG then (Market.read sFee m).kLong else (Market.read sFee m).kShort := by
    intro hValid
    rw [hKLegPost]
    have hMktK : (if side = SIDE_LONG then (Market.read sKSet m).kLong else (Market.read sKSet m).kShort) =
        if side = SIDE_LONG then (Market.read sFee m).kLong else (Market.read sFee m).kShort := by
      have hm1 := hKSetMkt.trans hMktAlloc
      rw [hm1.2.2.2.2.2.2.1, hm1.2.2.2.2.2.2.2.1]
    rcases hKBranch with ⟨hEqS, _⟩ | ⟨_, hFl, _, _, _⟩
    · rcases hSideOr with hFl | hEqSide
      · exact (hCredFlat (hSetSameSide.1.trans hFl)).2.trans hMktK
      · by_cases hFl : (Leg.read sAlloc (legPtrAt k liqSlot)).side = SIDE_FLAT
        · exact (hCredFlat (hSetSameSide.1.trans hFl)).2.trans hMktK
        · have hRnz : (Leg.read sAlloc (legPtrAt k liqSlot)).rawBasis ≠ 0 := by
            rw [hEqS] at hFl ⊢
            rcases hValid with hA0 | hS0 | hR
            · exact absurd hA0 (by simpa [hEqS] using (allocation_effect fr.pfK hAlloc).active)
            · exact (hFl hS0).elim
            · exact hR
          have hOpenEk := (hCredOpen (hSetSameSide.1 ▸ hFl)).2
          rw [hOpenEk, hKSetEk hFl hRnz, hEqSide, hKMktA]
    · exact (hCredFlat (hSetSameSide.1.trans hFl)).2.trans hMktK
  have hKPostPort : portfolioEquityState sPost k = portfolioEquityState sKSet k :=
    hKeepFree.2.2.1.trans (hKeepDeb.2.2.1.trans (hKeepIm.2.2.1.trans hCredPort))
  have hKPostLeg : legEquityState sPost k liqSlot = legEquityState sKSet k liqSlot :=
    hKeepFree.2.2.2.trans (hKeepDeb.2.2.2.trans (hKeepIm.2.2.2.trans hCredLeg))
  have hVPnlAll : ∀ i : UInt64, i.toNat < 8 →
      (Leg.read sPost (legPtrAt v i)).posPnl = (Leg.read sFee (legPtrAt v i)).posPnl := by
    intro i hi
    have hVPre : Leg.read sIm (legPtrAt v i) = Leg.read sFee (legPtrAt v i) :=
      (hVicIm.2.1 i hi).trans ((hVicKCred.2.1 i hi).trans ((hVicKSet.2.1 i hi).trans (hVicAlloc.2.1 i hi)))
    have hDebPnl : (Leg.read sDeb (legPtrAt v i)).posPnl = (Leg.read sIm (legPtrAt v i)).posPnl := by
      by_cases hEqI : i = slotIdx
      · subst hEqI
        have hSum := TypedOpenSettleHelpers.sumPosPnl_of_other_eq hiV hDebOth
        have hCapEq := TypedPortfolioSumsT2.rawLeg_credit (side := none) fr.pfV hiV (hRmIm.mono (by omega)) hDeb
        unfold portfolioEquityState at hDebPort
        dsimp only [v] at hSum ⊢
        exact UInt64.toNat_inj.mp (by omega)
      · exact congrArg Leg.posPnl (hDebOth i hi hEqI)
    have hFreePnl : (Leg.read sPost (legPtrAt v i)).posPnl = (Leg.read sDeb (legPtrAt v i)).posPnl := by
      by_cases hEqI : i = slotIdx
      · subst hEqI
        have hSum := TypedOpenSettleHelpers.sumPosPnl_of_other_eq hiV hFreeOth
        have hHdr := (freeLegIfEmpty_equity fr.pfV hiV hFree).2.2.1
        unfold portfolioEquityState at hFreePort
        rw [hHdr] at hFreePort
        dsimp only [v] at hSum ⊢
        exact UInt64.toNat_inj.mp (by omega)
      · exact congrArg Leg.posPnl (hFreeOth i hi hEqI)
    exact hFreePnl.trans (hDebPnl.trans (congrArg Leg.posPnl hVPre))
  refine ⟨liqSlot, sAlloc, sKSet, hAlloc, hKSet,
    ⟨hFreePort.trans (hDebPort.trans (hVicIm.2.2.1.trans (hVicKCred.2.2.1.trans
      (hVicKSet.2.2.1.trans hVicAlloc.2.2.1)))),
    hVPnlAll, hMktAll, hiK, hKSide, hKRaw, hKEk, hKPostPort, hKPostLeg,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
    hFreeLeg.trans (hDebLeg.trans (hVicIm.2.2.2.trans (hVicKCred.2.2.2.trans
      (hVicKSet.2.2.2.trans hVicAlloc.2.2.2))))⟩
  · intro hA0
    rcases hKBranch with ⟨rfl, _⟩ | ⟨_, hFl, _, hP0, _⟩
    · exact absurd hA0 (by simpa using (allocation_effect fr.pfK hAlloc).active)
    · unfold MarkSettleEquityRule at hKSetPort
      simp only [hFl, true_or, ↓reduceIte] at hKSetPort
      rw [hKPostPort, hKSetPort]
      have hSumA := TypedOpenSettleHelpers.sumPosPnl_of_other_eq hiK hKOthA
      rw [hP0, UInt64.toNat_zero] at hSumA
      unfold portfolioEquityState
      rw [hKHdrA]
      omega
  · intro hAnz
    rcases hKBranch with ⟨rfl, _⟩ | ⟨hA0, _, _, _, _⟩
    · rwa [hKPostPort]
    · exact (hAnz hA0).elim
  · intro hA0
    rcases hKBranch with ⟨rfl, _⟩ | ⟨_, hFl, _, hP0, hL0⟩
    · exact absurd hA0 (by simpa using (allocation_effect fr.pfK hAlloc).active)
    · unfold MarkSettleEquityRule at hKSetLeg
      simp only [hFl, true_or, ↓reduceIte] at hKSetLeg
      rw [hKPostLeg, hKSetLeg]
      unfold legEquityState
      rw [hKHdrA, hP0, hL0]
      simp
  · intro hAnz
    rcases hKBranch with ⟨rfl, _⟩ | ⟨hA0, _, _, _, _⟩
    · rwa [hKPostLeg]
    · exact (hAnz hA0).elim

#print axioms mode1Rest_exact
end Percolator.Verify.TypedLiqMode1Exact

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMode1Exact."
