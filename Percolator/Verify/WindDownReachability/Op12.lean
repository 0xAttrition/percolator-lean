/-
  Percolator.Verify.WindDownReachability.Op12
  Liquidation Opcode (`Op 12`: `handleLiquidate`).
  Pure Lean 4 kernel ONLY: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 warnings.
-/
import Percolator.Verify.WindDownReachability.Common

namespace Percolator.Verify.WindDownReachability

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem op12_stk_store64 {base off v : UInt64} {sPost st : SvmState} {k : SolanaM Unit}
    (hLo : (base + off).toNat + 8 ≤ STACK_MEM_HI.toNat)
    (h : (storeU64 base off v >>= fun _ => k) st = .ok () sPost) :
    ∃ st', st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st'.mem x = st.mem x) ∧ k st' = .ok () sPost := by
  rcases (bind_ok_iff ..).mp h with ⟨_, st', hW, hk⟩; rw [storeU64_ok_iff] at hW; subst st'
  have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hNoW : (base + off).toNat + 8 ≤ 2 ^ 64 := by omega
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact ⟨_, writeU64_stackSp .., rfl,
    fun x hx => mem_writeU64_outside_span _ _ x _ hNoW fun hin => by unfold inSpan at hin; omega, hk⟩

private def op12RawClose (shortfall freeCap legLock reqQty rawB : UInt64) : UInt64 :=
  if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB else reqQty

private def op12PreFeeBody
    (n : UInt64) (mkt tokProg : AccountView)
    (mData fData _slotIdx curSlot pidPtr rawClose remRaw freeCap legLock legMm posPnl shortfall : UInt64)
    (mode side : UInt8) (jp : Ptr → UInt64 → SolanaM Unit) : SolanaM Unit := do
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 mkt
  let (trailStart, trailCnt) ← if mode == 1 then do
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let lpTmp ← AccountView.nextCursor tokProg
      let loTmp ← AccountView.nextCursor lpTmp
      let tc := if n > 9 then n - 9 else 0
      let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
      pure (ts, tc)
    else do
      let tc := if n > 7 then n - 7 else 0
      let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
      pure (ts, tc)
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 pidPtr
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 1
  storeU64 freshCtx 24 trailStart
  storeU64 freshCtx 32 trailCnt
  Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 false
  let availCap ← checkedAdd64 freeCap legLock
  let eq ← checkedAdd64 availCap posPnl
  SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
  SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
  let markP ← loadU64 mData MktOff.markPrice
  let adlSide ← loadU64 mData (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
  let closeEff ← Math.mulDiv64 rawClose adlSide ADL_ONE
  let notional ← Math.mulDiv64Ceil closeEff markP POS_SCALE
  let maxFee ← Math.mulDiv64 notional (← loadU64 mData MktOff.liqFeeBps) BPS_DEN
  have liqFee : UInt64 := if maxFee < availCap then maxFee else availCap
  if remRaw > 0 then
    let minMm ← loadU64 mData MktOff.minMm
    let mmBps ← loadU64 mData MktOff.mmBps
    let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
    let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
    have postAvail : UInt64 := availCap - liqFee
    let postEq ← checkedAdd64 postAvail posPnl
    SolanaM.require (decide (remEff > 0) && decide (postAvail > 0) && decide (postEq ≥ remMm) && decide (remMm ≥ minMm)) PErr.invalidParams
  jp freshCtx liqFee

private theorem op12_pre_fee_step
    {n : UInt64} {mkt tokProg : AccountView}
    {mData fData slotIdx curSlot pidPtr rawClose remRaw freeCap legLock legMm posPnl shortfall : UInt64}
    {mode side : UInt8}
    (_hmV : MktPtrValid mData) (hfV : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    {sSet sPost : SvmState} (hSetRoom : StackRoom sSet 4000)
    (hFreeCap : freeCap = sSet.readU64 (fData + PflOff.capital))
    (hLegLock : legLock = sSet.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm))
    {jp : Ptr → UInt64 → SolanaM Unit}
    (hRun : op12PreFeeBody n mkt tokProg mData fData slotIdx curSlot pidPtr rawClose remRaw freeCap legLock legMm posPnl shortfall mode side jp sSet = .ok () sPost) :
    ∃ sPreFee liqFee, AccMemUnchanged sSet sPreFee ∧ StackRoom sPreFee 3712 ∧ sPreFee.cpiHandler = sSet.cpiHandler ∧
      liqFee.toNat ≤ freeCap.toNat + legLock.toNat ∧
      sPreFee.readU64 (fData + PflOff.capital) = freeCap ∧
      sPreFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = legLock ∧
      jp (sSet.stackSp - 8 - 40) liqFee sPreFee = .ok () sPost := by
  unfold op12PreFeeBody at hRun
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hAl8 : ((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8 := by decide
  have hAl40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have hGe8 : 8 ≤ sSet.stackSp.toNat := by have := hSetRoom.1; omega
  have hSub8 : (sSet.stackSp - 8).toNat = sSet.stackSp.toNat - 8 := u64_sub_toNat_noWrap hGe8
  rcases (bind_ok_iff ..).mp hRun with ⟨mktArr, sMa, hMa, hRun⟩; rw [stackAlloc_ok_iff] at hMa; rcases hMa with ⟨rfl, rfl⟩
  rw [hAl8] at hRun
  rcases op12_stk_store64 (by have : (0 : UInt64).toNat = 0 := rfl; rw [u64_add_0, hSub8]; have := hSetRoom.2; omega) hRun with
    ⟨sTr, hTrSp, hTrCpi, hTrAcc, hRun⟩
  have hTrSp' : sTr.stackSp = sSet.stackSp - 8 := hTrSp
  have hTrRoom : StackRoom sTr 3992 := ⟨by rw [hTrSp', hSub8]; have := hSetRoom.1; omega, by rw [hTrSp', hSub8]; have := hSetRoom.2; omega⟩
  have ⟨trailStart, trailCnt, hRunTrail⟩ : ∃ trailStart trailCnt,
      (do
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pidPtr
        storeU64 freshCtx 8 (sSet.stackSp - 8)
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 trailStart
        storeU64 freshCtx 32 trailCnt
        Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 false
        let availCap ← checkedAdd64 freeCap legLock
        let eq ← checkedAdd64 availCap posPnl
        SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
        SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
        let markP ← loadU64 mData MktOff.markPrice
        let adlSide ← loadU64 mData (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
        let closeEff ← Math.mulDiv64 rawClose adlSide ADL_ONE
        let notional ← Math.mulDiv64Ceil closeEff markP POS_SCALE
        let maxFee ← Math.mulDiv64 notional (← loadU64 mData MktOff.liqFeeBps) BPS_DEN
        have liqFee : UInt64 := if maxFee < availCap then maxFee else availCap
        if remRaw > 0 then
          let minMm ← loadU64 mData MktOff.minMm
          let mmBps ← loadU64 mData MktOff.mmBps
          let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
          let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
          have postAvail : UInt64 := availCap - liqFee
          let postEq ← checkedAdd64 postAvail posPnl
          SolanaM.require (decide (remEff > 0) && decide (postAvail > 0) && decide (postEq ≥ remMm) && decide (remMm ≥ minMm)) PErr.invalidParams
        jp freshCtx liqFee) sTr = .ok () sPost := by
    by_cases hm1 : (mode == 1) = true
    · rw [ite_eq_left hm1] at hRun
      have ⟨_, h1⟩ := bind_require_ok hRun
      rcases bind_pureM_ok (PureM.nextCursor _) h1 with ⟨_, _, h2⟩
      rcases bind_pureM_ok (PureM.nextCursor _) h2 with ⟨_, _, h3⟩
      by_cases hTc : (if n > 9 then n - 9 else 0) > 0
      · rw [ite_eq_left hTc] at h3; rcases bind_pureM_ok (PureM.nextCursor _) h3 with ⟨ts, _, h4⟩
        rw [bind_ok_iff] at h4; rcases h4 with ⟨_, _, hPr, h4⟩; rw [pure_ok_iff] at hPr; rcases hPr with ⟨rfl, rfl⟩; exact ⟨_, _, h4⟩
      · rw [ite_eq_right hTc] at h3; rcases (bind_ok_iff ..).mp h3 with ⟨_, _, hp0, h4⟩; rw [pure_ok_iff] at hp0; rcases hp0 with ⟨rfl, rfl⟩
        rw [bind_ok_iff] at h4; rcases h4 with ⟨_, _, hPr, h4⟩; rw [pure_ok_iff] at hPr; rcases hPr with ⟨rfl, rfl⟩; exact ⟨_, _, h4⟩
    · rw [ite_eq_right hm1] at hRun
      by_cases hTc : (if n > 7 then n - 7 else 0) > 0
      · rw [ite_eq_left hTc] at hRun; rcases bind_pureM_ok (PureM.nextCursor _) hRun with ⟨ts, _, h4⟩
        rw [bind_ok_iff] at h4; rcases h4 with ⟨_, _, hPr, h4⟩; rw [pure_ok_iff] at hPr; rcases hPr with ⟨rfl, rfl⟩; exact ⟨_, _, h4⟩
      · rw [ite_eq_right hTc] at hRun; rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hp0, h4⟩; rw [pure_ok_iff] at hp0; rcases hp0 with ⟨rfl, rfl⟩
        rw [bind_ok_iff] at h4; rcases h4 with ⟨_, _, hPr, h4⟩; rw [pure_ok_iff] at hPr; rcases hPr with ⟨rfl, rfl⟩; exact ⟨_, _, h4⟩
  rcases (bind_ok_iff ..).mp hRunTrail with ⟨freshCtx, sFc0, hFcAl, hRun⟩; rw [stackAlloc_ok_iff] at hFcAl; rcases hFcAl with ⟨rfl, rfl⟩
  rw [hAl40, hTrSp'] at hRun
  have hGe40 : 40 ≤ (sSet.stackSp - 8).toNat := by rw [hSub8]; have := hSetRoom.1; omega
  have hFcSub : (sSet.stackSp - 8 - 40).toNat = (sSet.stackSp - 8).toNat - 40 := u64_sub_toNat_noWrap hGe40
  have hFcSub8 : ∀ {off : UInt64}, off.toNat ≤ 32 →
      (sSet.stackSp - 8 - 40 + off).toNat + 8 ≤ STACK_MEM_HI.toNat := fun {off} ho => by
    have hNW := u64_add_toNat_noWrap (a := sSet.stackSp - 8 - 40) (b := off) (by rw [hFcSub, hSub8]; have := hSetRoom.2; omega)
    rw [hNW, hFcSub, hSub8]; have := hSetRoom.2; omega
  rcases op12_stk_store64 (hFcSub8 (by decide)) hRun with ⟨sf1, hSf1Sp, hSf1Cpi, hSf1Acc, hRun⟩
  rcases op12_stk_store64 (hFcSub8 (by decide)) hRun with ⟨sf2, hSf2Sp, hSf2Cpi, hSf2Acc, hRun⟩
  rcases op12_stk_store64 (hFcSub8 (by decide)) hRun with ⟨sf3, hSf3Sp, hSf3Cpi, hSf3Acc, hRun⟩
  rcases op12_stk_store64 (hFcSub8 (by decide)) hRun with ⟨sf4, hSf4Sp, hSf4Cpi, hSf4Acc, hRun⟩
  rcases op12_stk_store64 (hFcSub8 (by decide)) hRun with ⟨sf5, hSf5Sp, hSf5Cpi, hSf5Acc, hRun⟩
  have hSf5Sp' : sf5.stackSp = sSet.stackSp - 8 - 40 := by rw [hSf5Sp, hSf4Sp, hSf3Sp, hSf2Sp, hSf1Sp]
  have hSf5Room : StackRoom sf5 3952 := ⟨by rw [hSf5Sp', hFcSub, hSub8]; have := hSetRoom.1; omega, by rw [hSf5Sp', hFcSub, hSub8]; have := hSetRoom.2; omega⟩
  have hSf5Acc : AccMemUnchanged sSet sf5 := fun x hx => by
    have hLo : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt hx
    rw [hSf5Acc x hLo, hSf4Acc x hLo, hSf3Acc x hLo, hSf2Acc x hLo, hSf1Acc x hLo, hTrAcc x hLo]
  have hSf5Cpi : sf5.cpiHandler = sSet.cpiHandler := by rw [hSf5Cpi, hSf4Cpi, hSf3Cpi, hSf2Cpi, hSf1Cpi, hTrCpi]
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sFr, hFr, hRun⟩
  have hFrSp := kernel_checkAllLegsFreshLoop_spec fData (sSet.stackSp - 8 - 40) curSlot 0 false sf5 sFr
    (by rw [show (MAX_LEGS - 0).toNat * 24 = 192 by decide]; exact hSf5Room.mono (by decide)) hFr
  have hFrAcc := hFrSp.1
  have hFrCpi := (checkAllLegsFreshLoop_cpi fData (sSet.stackSp - 8 - 40) curSlot 0 false sf5 sFr hFr).trans hSf5Cpi
  have hFrRoom : StackRoom sFr 3760 := (show StackStep sf5 sFr 192 from (show (MAX_LEGS - 0).toNat * 24 = 192 by decide) ▸ hFrSp.2).room_after (need := 3760) (hSf5Room.mono (by decide))
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hRun with ⟨availCap, hAvail, hRun⟩
  have hAvNat : availCap.toNat = freeCap.toNat + legLock.toNat := by rw [checkedAdd64_ok_iff] at hAvail; exact hAvail.2.2.1
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hRun with ⟨_, _, hRun⟩
  have ⟨_, hRun⟩ := bind_require_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨closeEff, sM1, hM1, hRun⟩
  have ⟨_, _, _, _, hM1St, hM1Acc, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE closeEff sFr sM1 (hFrRoom.mono (by decide)) hM1
  have hM1Room : StackRoom sM1 3752 := hM1St.room_after (need := 3752) (hFrRoom.mono (by decide))
  rcases (bind_ok_iff ..).mp hRun with ⟨notional, sM2, hM2, hRun⟩
  have ⟨_, _, _, _, _, hM2St, hM2Acc, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec closeEff _ POS_SCALE notional sM1 sM2 (hM1Room.mono (by decide)) hM2
  have hM2Room : StackRoom sM2 3744 := hM2St.room_after (need := 3744) (hM1Room.mono (by decide))
  have hRun := bind_loadU64_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨maxFee, sM3, hM3, hRun⟩
  have ⟨_, _, _, _, hM3St, hM3Acc, _, _⟩ := MathSpecs.mulDiv64_full_spec notional _ BPS_DEN maxFee sM2 sM3 (hM2Room.mono (by decide)) hM3
  have hM3Room : StackRoom sM3 3736 := hM3St.room_after (need := 3736) (hM2Room.mono (by decide))
  have hM3Acc : AccMemUnchanged sSet sM3 := fun x hx =>
    (hM3Acc x hx).trans ((hM2Acc x hx).trans ((hM1Acc x hx).trans ((hFrAcc x hx).trans (hSf5Acc x hx))))
  have hM3Cpi : sM3.cpiHandler = sSet.cpiHandler :=
    (MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hM3).2.2.2.2.2.2.2.trans
      ((MathSpecs.mulDiv64Ceil_preservesMeta _ _ _ _ _ _ hM2).2.2.2.2.2.2.2.trans
        ((MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hM1).2.2.2.2.2.2.2.trans hFrCpi))
  let liqFee : UInt64 := if maxFee < availCap then maxFee else availCap
  have hFeeBnd : liqFee.toNat ≤ freeCap.toNat + legLock.toNat := by
    rw [← hAvNat]; dsimp only [liqFee]; split; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›); exact Nat.le_refl _
  have hF_rd : ∀ {st : SvmState}, AccMemUnchanged sSet st →
      st.readU64 (fData + PflOff.capital) = freeCap ∧ st.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = legLock := fun {st} hA => by
    have hLpV := legPtrAt_spanValid hfV hIdx
    refine ⟨(hfV.memEqOutside_readU64 (R := fun _ => False) (off := PflOff.capital) (by decide) (memEqOutside_weaken hA fun _ h => Or.inl h) fun _ _ h => h).trans hFreeCap.symm,
            (hLpV.memEqOutside_readU64 (R := fun _ => False) (off := LegOff.lockedMm) (by decide) (memEqOutside_weaken hA fun _ h => Or.inl h) fun _ _ h => h).trans hLegLock.symm⟩
  by_cases hR : remRaw > 0
  · rw [ite_eq_left hR] at hRun
    have h0' := bind_loadU64_ok hRun; have h1 := bind_loadU64_ok h0'
    rcases (bind_ok_iff ..).mp h1 with ⟨remEff, sR1, hR1, h2⟩
    have ⟨_, _, _, _, hR1St, hR1Acc, _, _⟩ := MathSpecs.mulDiv64_full_spec remRaw _ ADL_ONE remEff sM3 sR1 (hM3Room.mono (by decide)) hR1
    have hR1Room := hR1St.room_after (need := 3728) hM3Room
    rcases (bind_ok_iff ..).mp h2 with ⟨remMm, sR2, hR2, h3⟩
    have ⟨_, hR2Acc, hR2St⟩ := computeMarginWithFloor_spec remEff (sFr.readU64 (mData + MktOff.markPrice)) _ _ remMm sR1 sR2 (hR1Room.mono (by decide)) hR2
    have hR2Room := hR2St.room_after (need := 3712) hR1Room
    rcases bind_pureM_ok (PureM.checkedAdd64 _ posPnl) h3 with ⟨_, _, h4⟩
    rcases (bind_ok_iff ..).mp h4 with ⟨_, sPreFee, hReq, hJp⟩
    rw [require_ok_iff] at hReq; rcases hReq with ⟨_, hEq⟩; subst hEq
    have hAcc : AccMemUnchanged sSet sPreFee := fun x hx => (hR2Acc x hx).trans ((hR1Acc x hx).trans (hM3Acc x hx))
    have hCpiR2 : sPreFee.cpiHandler = sSet.cpiHandler := by
      have hC2 := (MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hR1).2.2.2.2.2.2.2
      unfold Program.computeMarginWithFloor at hR2
      have : sPreFee.cpiHandler = sR1.cpiHandler := by
        split at hR2
        · rw [pure_ok_iff] at hR2; rw [hR2.2]
        · rcases (bind_ok_iff ..).mp hR2 with ⟨mReq, _, hReqM, hP⟩; rw [pure_ok_iff] at hP; rw [hP.2]
          unfold Program.computeMarginReq at hReqM; split at hReqM
          · rw [pure_ok_iff] at hReqM; rw [hReqM.2]
          · rcases (bind_ok_iff ..).mp hReqM with ⟨_, s1', hMa, hMb⟩
            exact (MathSpecs.mulDiv64Ceil_preservesMeta _ _ _ _ _ _ hMb).2.2.2.2.2.2.2.trans (MathSpecs.mulDiv64Ceil_preservesMeta _ _ _ _ _ _ hMa).2.2.2.2.2.2.2
      exact this.trans (hC2.trans hM3Cpi)
    have hRd := hF_rd hAcc
    exact ⟨sPreFee, liqFee, hAcc, hR2Room, hCpiR2, hFeeBnd, hRd.1, hRd.2, hJp⟩
  · rw [ite_eq_right hR] at hRun
    have hRd := hF_rd hM3Acc
    exact ⟨sM3, liqFee, hM3Acc, hM3Room.mono (by decide), hM3Cpi, hFeeBnd, hRd.1, hRd.2, hRun⟩

private def op12AfterSettle
    (n : UInt64) (mkt tokProg : AccountView)
    (mData fData slotIdx curSlot pidPtr reqQty rawB shortfall : UInt64)
    (mode side : UInt8) (jp : UInt64 → UInt64 → UInt64 → Ptr → UInt64 → SolanaM Unit) : SolanaM Unit := do
  let freeCap ← loadU64 fData PflOff.capital
  let legLock ← loadU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm
  let legMm ← loadU64 (Program.legPtrAt fData slotIdx) LegOff.cachedMm
  let posPnl ← loadU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl
  let rawClose := op12RawClose shortfall freeCap legLock reqQty rawB
  let remRaw := rawB - rawClose
  op12PreFeeBody n mkt tokProg mData fData slotIdx curSlot pidPtr rawClose remRaw
    freeCap legLock legMm posPnl shortfall mode side (jp rawClose freeCap legLock)

private theorem op12_after_settle_step
    {n : UInt64} {mkt tokProg : AccountView}
    {mData fData slotIdx curSlot pidPtr reqQty rawB shortfall : UInt64}
    {mode side : UInt8}
    (hmV : MktPtrValid mData) (hfV : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    {sSet sPost : SvmState} (hSetRoom : StackRoom sSet 4000)
    {jp : UInt64 → UInt64 → UInt64 → Ptr → UInt64 → SolanaM Unit}
    (hRun : op12AfterSettle n mkt tokProg mData fData slotIdx curSlot pidPtr reqQty rawB shortfall mode side jp sSet = .ok () sPost) :
    ∃ sPreFee liqFee, AccMemUnchanged sSet sPreFee ∧ StackRoom sPreFee 3712 ∧ sPreFee.cpiHandler = sSet.cpiHandler ∧
      liqFee.toNat ≤ (sSet.readU64 (fData + PflOff.capital)).toNat +
        (sSet.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat ∧
      sPreFee.readU64 (fData + PflOff.capital) = sSet.readU64 (fData + PflOff.capital) ∧
      sPreFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) =
        sSet.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) ∧
      jp (op12RawClose shortfall (sSet.readU64 (fData + PflOff.capital))
          (sSet.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)) reqQty rawB)
        (sSet.readU64 (fData + PflOff.capital))
        (sSet.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm))
        (sSet.stackSp - 8 - 40) liqFee sPreFee = .ok () sPost := by
  unfold op12AfterSettle at hRun
  have h1 := bind_loadU64_ok hRun
  have h2 := bind_loadU64_ok h1
  have h3 := bind_loadU64_ok h2
  have h4 : op12PreFeeBody n mkt tokProg mData fData slotIdx curSlot pidPtr
      (op12RawClose shortfall (sSet.readU64 (fData + PflOff.capital)) (sSet.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)) reqQty rawB)
      (rawB - op12RawClose shortfall (sSet.readU64 (fData + PflOff.capital)) (sSet.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)) reqQty rawB)
      (sSet.readU64 (fData + PflOff.capital)) (sSet.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm))
      (sSet.readU64 (Program.legPtrAt fData slotIdx + LegOff.cachedMm)) (sSet.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl))
      shortfall mode side (jp (op12RawClose shortfall (sSet.readU64 (fData + PflOff.capital)) (sSet.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)) reqQty rawB)
        (sSet.readU64 (fData + PflOff.capital)) (sSet.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm))) sSet = .ok () sPost :=
    bind_loadU64_ok h3
  exact op12_pre_fee_step hmV hfV hIdx hSetRoom rfl rfl h4

private theorem stack_le_accLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide

private theorem lamports_inSlotFull {acc : Ptr} {sz : Nat} {x : UInt64}
    (hHi : acc.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hx : inSpan (acc + ABI.accLamportsOffset) 8 x) :
    inSlotFull acc sz x := by
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hA := u64_add_toNat_noWrap (a := acc) (b := ABI.accLamportsOffset) (by omega)
  unfold inSpan at hx; rw [hA, h72, h8] at hx; unfold inSlotFull inSpanNat; omega

private theorem subU64At_cpi {b o v : UInt64} {s s' : SvmState}
    (h : Program.subU64At b o v s = .ok () s') : s'.cpiHandler = s.cpiHandler := by
  unfold Program.subU64At at h; have h := bind_loadU64_ok h
  rcases bind_pureM_ok (PureM.checkedSub64 _ _) h with ⟨_, _, h⟩; rw [storeU64_ok_iff] at h; rw [h]; rfl

private theorem op12_lock_fee_ex
    {dData fData lp : Ptr} {slotIdx liqFee feeLock legLock : UInt64}
    {a6 a5 a4 a3 : Ptr} {s1 sPost : SvmState} {jp : SolanaM Unit}
    (hfV : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hLockLe : feeLock.toNat ≤ legLock.toNat)
    (hLk1 : s1.readU64 (lp + LegOff.lockedMm) = legLock)
    (hLpEq : lp = Program.legPtrAt fData slotIdx)
    (hRun : (do
      if feeLock > 0 then
        storeU64 lp LegOff.lockedMm (legLock - feeLock)
        Program.subU64At fData PflOff.totalLockedMm feeLock
      Program.subU64At dData DexOff.totalCapital liqFee
      Program.subU64At dData DexOff.vaultBalance liqFee
      let dec ← loadU8 dData DexOff.decimals
      let bump ← loadU8 dData DexOff.vaultBump
      CPI.tokenTransferCheckedSigned a6 a5 a4 a3 a5 liqFee dec TAG_DEX_VAULT a0 bump
      jp) s1 = .ok () sPost) :
    ∃ s2 : SvmState,
      memEqOutside s2.mem s1.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) ∧
      s2.stackSp = s1.stackSp ∧ s2.cpiHandler = s1.cpiHandler ∧
      (s2.readU64 (lp + LegOff.lockedMm)).toNat + feeLock.toNat = legLock.toNat ∧
      (s2.readU64 (fData + PflOff.totalLockedMm)).toNat + feeLock.toNat = (s1.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (do
        Program.subU64At dData DexOff.totalCapital liqFee
        Program.subU64At dData DexOff.vaultBalance liqFee
        let dec ← loadU8 dData DexOff.decimals
        let bump ← loadU8 dData DexOff.vaultBump
        CPI.tokenTransferCheckedSigned a6 a5 a4 a3 a5 liqFee dec TAG_DEX_VAULT a0 bump
        jp) s2 = .ok () sPost := by
  have hLpV : SpanValid lp PflOff.legStride := hLpEq ▸ legPtrAt_spanValid hfV hIdx
  have hHdrV := hdrValid_of_pfl hfV
  have hDisjH : spansDisjoint fData PflOff.headerSize lp PflOff.legStride := hLpEq ▸ legPtrAt_disj_hdr hfV hIdx
  by_cases hL : feeLock > 0
  · rw [ite_eq_left hL] at hRun
    rcases (bind_ok_iff ..).mp hRun with ⟨_, sa, hWa, hRest⟩
    rw [storeU64_ok_iff] at hWa
    rcases (bind_ok_iff ..).mp hRest with ⟨_, s2, hSb, hRest⟩
    have hSub := subU64At_step hfV (by decide) hSb
    have hNW := (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1
    have hLk2 : s2.readU64 (lp + LegOff.lockedMm) = legLock - feeLock := by
      rw [readU64_eq_of_memEqRange hNW fun x hx =>
        (hSub.1 x (fun h => not_inSpan_of_spansDisjoint hDisjH (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h))).trans
          (by rw [hWa])]
      exact SvmState.readU64_writeU64_same _ _ _
    refine ⟨s2, fun x hx => by
      rw [hSub.1 x (fun h => hx (Or.inr h)), hWa, mem_writeU64_outside_span _ _ x _ hNW (fun h => hx (Or.inl h))],
      by rw [hSub.2.1, hWa, writeU64_stackSp],
      (subU64At_cpi hSb).trans (by rw [hWa]; rfl),
      by rw [hLk2, u64_sub_toNat_noWrap hLockLe]; omega,
      ?_, hRest⟩
    have hEq : sa.readU64 (fData + PflOff.totalLockedMm) = s1.readU64 (fData + PflOff.totalLockedMm) := by
      rw [hWa]
      exact readU64_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.totalLockedMm) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        mem_writeU64_outside_span _ _ x _ hNW fun h => not_inSpan_of_spansDisjoint hDisjH (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
    rw [← hEq]; exact hSub.2.2
  · rw [ite_eq_right hL] at hRun
    have hL0 : feeLock = 0 := Classical.byContradiction fun hn => hL (UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hn (UInt64.toNat_inj.mp h)))
    exact ⟨s1, fun _ _ => rfl, rfl, rfl, by rw [hLk1, hL0]; simp, by rw [hL0]; simp, hRun⟩

private theorem op12_fee_step
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix)
    {h0 : 0 < metas.length} {h1 : 1 < metas.length} {h2 : 2 < metas.length} {h3 : 3 < metas.length} {h4 : 4 < metas.length} {h5 : 5 < metas.length} {h6 : 6 < metas.length}
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    {dPre mPre pPre : ChainAcct}
    (hDGet : c.accts (metas[0]'h0).key = some dPre) (hDSz : dPre.data.size = DexOff.size.toNat)
    (hMGet : c.accts (metas[1]'h1).key = some mPre) (hMSz : mPre.data.size = MktOff.size.toNat)
    (hPGet : c.accts (metas[2]'h2).key = some pPre) (hPSz : pPre.data.size = PflOff.size.toNat)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDisjDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hDisjDP : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hDisjMP : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hTokKey : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId)
    {slotIdx liqFee freeCap legLock : UInt64} (hIdx : slotIdx.toNat < 8)
    {sPreFee sPost : SvmState} (hPreRoom : StackRoom sPreFee 3712) (hPreCpi : sPreFee.cpiHandler = defaultCpiHandler)
    (hPreOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x) →
      sPreFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hFeeBnd : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (hCapPre : sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) = freeCap)
    (hLkPre : sPreFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.lockedMm) = legLock)
    (hZPre : (metas[0]'h0).key = df.dexKey → SvmPflSlotsZeroClean (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) sPreFee)
    (hActPre : sPreFee.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.active) ≠ 0)
    (hSlotPre : (metas[0]'h0).key = df.dexKey →
      readPubkey sPreFee (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.market) = (metas[1]'h1).key ∧
      sPreFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.marketId) =
        sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
    {jp : SolanaM Unit}
    (hRun : (do
      if liqFee > 0 then
        have feeFree : UInt64 := if liqFee < freeCap then liqFee else freeCap
        have feeLock : UInt64 := liqFee - feeFree
        if feeFree > 0 then
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.capital (freeCap - feeFree)
        if feeLock > 0 then
          storeU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx) LegOff.lockedMm (legLock - feeLock)
          Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.totalLockedMm feeLock
        Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.totalCapital liqFee
        Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBalance liqFee
        let dec ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBump
        CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
          liqFee dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) bump
      jp) sPreFee = .ok () sPost) :
    ∃ sFee, ((metas[0]'h0).key = df.dexKey → SvmMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (metas[1]'h1).key
        (sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
        [AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)] sPreFee sFee) ∧
      StackRoom sFee 3200 ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
           inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
           inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x ∨
           (liqFee > 0 ∧ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∨
             inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∨
             inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∨
             inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x))) →
        sFee.mem x = sPreFee.mem x) ∧
      (∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) 4 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.nextMarketId) 8 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) 4 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.dex) 32 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) 8 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) 1 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + 0) 4 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.dex) 32 x →
        sFee.mem x = sPreFee.mem x) ∧
      (liqFee > 0 → (c.acctOrEmpty (metas[5]'h5).key).owner = splTokenProgId ∧
        (c.acctOrEmpty (metas[3]'h3).key).owner = splTokenProgId ∧
        (c.acctOrEmpty (metas[5]'h5).key).data.size = 165 ∧ (c.acctOrEmpty (metas[3]'h3).key).data.size = 165) ∧
      ((metas[0]'h0).key = df.dexKey →
        sFee.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.active) ≠ 0 ∧
        readPubkey sFee (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.market) = (metas[1]'h1).key ∧
        sFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.marketId) =
          sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId)) ∧
      jp sFee = .ok () sPost := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hfV hIdx
  have hHdrV := hdrValid_of_pfl hfV; have hDisjH := legPtrAt_disj_hdr hfV hIdx
  by_cases hPos : liqFee > 0
  · rw [ite_eq_left hPos] at hRun
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    have hFreeMin : feeFree.toNat = min liqFee.toNat freeCap.toNat := by
      by_cases hLt : liqFee < freeCap
      · simp only [feeFree, hLt, ↓reduceIte]; exact (Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hLt))).symm
      · simp only [feeFree, hLt, ↓reduceIte]; exact (Nat.min_eq_right (Nat.le_of_not_gt fun hgt => hLt (UInt64.lt_iff_toNat_lt.mpr hgt))).symm
    have hFreeLe : feeFree.toNat ≤ freeCap.toNat := by omega
    have hLockEq : feeLock.toNat = liqFee.toNat - feeFree.toNat := u64_sub_toNat_noWrap (by omega)
    have hLockLe : feeLock.toNat ≤ legLock.toNat := by omega
    have hSumFee : feeFree.toNat + feeLock.toNat = liqFee.toNat := by omega
    have hCapEx : ∃ s1 : SvmState,
        memEqOutside s1.mem sPreFee.mem (inSpan (fData + PflOff.capital) 8) ∧ s1.stackSp = sPreFee.stackSp ∧
        s1.cpiHandler = sPreFee.cpiHandler ∧ (s1.readU64 (fData + PflOff.capital)).toNat + feeFree.toNat = freeCap.toNat ∧
        (do
          if feeLock > 0 then
            storeU64 lp LegOff.lockedMm (legLock - feeLock)
            Program.subU64At fData PflOff.totalLockedMm feeLock
          Program.subU64At dData DexOff.totalCapital liqFee
          Program.subU64At dData DexOff.vaultBalance liqFee
          let dec ← loadU8 dData DexOff.decimals
          let bump ← loadU8 dData DexOff.vaultBump
          CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 5)
            (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 3) (accPtr ACC_MEM_LO specs 5)
            liqFee dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) bump
          jp) s1 = .ok () sPost := by
      by_cases hF : feeFree > 0
      · have hF' : (if liqFee < freeCap then liqFee else freeCap) > 0 := hF
        simp only [hF', ↓reduceIte] at hRun
        rcases (bind_ok_iff ..).mp hRun with ⟨_, s1, hWa, hRest⟩; rw [storeU64_ok_iff] at hWa; subst s1
        refine ⟨sPreFee.writeU64 (fData + PflOff.capital) (freeCap - feeFree),
          fun x hx => mem_writeU64_outside_span sPreFee (fData + PflOff.capital) x (freeCap - feeFree)
            (hfV.off_noWrap (by decide) (by decide)).2.1 hx,
          rfl, rfl, ?_, hRest⟩
        rw [SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hFreeLe]; omega
      · have hF' : ¬ ((if liqFee < freeCap then liqFee else freeCap) > 0) := hF
        simp only [hF', ↓reduceIte] at hRun
        have hF0 : feeFree = 0 := Classical.byContradiction fun hn => hF (UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hn (UInt64.toNat_inj.mp h)))
        exact ⟨sPreFee, memEqOutside_refl _ _, rfl, rfl, by rw [hCapPre, hF0]; simp, hRun⟩
    rcases hCapEx with ⟨s1, hS1Mem, hS1Sp, hS1Cpi, hS1Cap, hRun⟩
    have hS1 : memEqOutside s1.mem sPreFee.mem (inSpan (fData + PflOff.capital) 8) ∧ s1.stackSp = sPreFee.stackSp ∧
        s1.cpiHandler = sPreFee.cpiHandler ∧ (s1.readU64 (fData + PflOff.capital)).toNat + feeFree.toNat = freeCap.toNat :=
      ⟨hS1Mem, hS1Sp, hS1Cpi, hS1Cap⟩
    have hEqLk1 : s1.readU64 (lp + LegOff.lockedMm) = legLock := by
      rw [readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        hS1.1 x (fun h => not_inSpan_of_spansDisjoint hDisjH (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h))]
      exact hLkPre
    rcases op12_lock_fee_ex (a0 := AccountView.keyPtr (accPtr ACC_MEM_LO specs 0))
        hfV hIdx hLockLe hEqLk1 rfl hRun with ⟨s2, hS2Mem, hS2Sp, hS2Cpi, hS2Lk, hS2TLk, hRun⟩
    have hS2 : memEqOutside s2.mem s1.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) ∧
        s2.stackSp = s1.stackSp ∧ s2.cpiHandler = s1.cpiHandler ∧
        (s2.readU64 (lp + LegOff.lockedMm)).toNat + feeLock.toNat = legLock.toNat ∧
        (s2.readU64 (fData + PflOff.totalLockedMm)).toNat + feeLock.toNat = (s1.readU64 (fData + PflOff.totalLockedMm)).toNat :=
      ⟨hS2Mem, hS2Sp, hS2Cpi, hS2Lk, hS2TLk⟩
    rcases (bind_ok_iff ..).mp hRun with ⟨_, sD1, hD1, hRun⟩; have hD1S := subU64At_step hdV (by decide) hD1
    rcases (bind_ok_iff ..).mp hRun with ⟨_, sD2, hD2, hRun⟩; have hD2S := subU64At_step hdV (by decide) hD2
    have hRun := bind_loadU8_ok hRun; have hRun := bind_loadU8_ok hRun
    rcases (bind_ok_iff ..).mp hRun with ⟨_, sFee, hCpiRun, hJp⟩
    have hD2MemOut : memEqOutside sD2.mem sPreFee.mem (fun x => inSpan (fData + PflOff.capital) 8 x ∨
        inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
        inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (dData + DexOff.vaultBalance) 8 x) := fun x hx => by
      rw [hD2S.1 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h))))),
          hD1S.1 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          hS2.1 x (fun h => hx (h.elim (fun ha => Or.inr (Or.inl ha)) (fun hb => Or.inr (Or.inr (Or.inl hb))))),
          hS1.1 x (fun h => hx (Or.inl h))]
    have hD2Sp : sD2.stackSp = sPreFee.stackSp := by rw [hD2S.2.1, hD1S.2.1, hS2.2.1, hS1.2.1]
    have hD2Cpi : sD2.cpiHandler = defaultCpiHandler :=
      (subU64At_cpi hD2).trans ((subU64At_cpi hD1).trans (hS2.2.2.1.trans (hS1.2.2.1.trans hPreCpi)))
    have hD2OutSlot : ∀ {j} (hj : j < metas.length) (hne0 : j ≠ 0) (hne1 : j ≠ 1) (hne2 : j ≠ 2)
        (hndJ : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
          sD2.mem x = sPre.mem x := fun {j} hj hne0 hne1 hne2 hndJ x hxLo hx => by
      have hSz0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]
      have hSz1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hMGet, hMSz]
      have hSz2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hPGet, hPSz]
      have hNot := fun {i} (hi : i < metas.length) (hne : i ≠ j) (hndi : (specs[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) {sz : Nat} {len : UInt64}
          (hsz : (c.acctOrEmpty (metas[i]'hi).key).data.size = sz) (hfit : len.toNat ≤ sz) (hin : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs i)) len x) =>
        inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hi hj hne hndi hndJ (x := x) hx
          (slot_inSlotFull_of_span (progId := df.percProgId) hB hi hndi (off := 0) (w := len) (by rw [hsz, show (0:UInt64).toNat = 0 from rfl, Nat.zero_add]; exact hfit) (by dsimp only [specs] at hin; rwa [u64_add_0]))
      have hN0 := hNot h0 hne0.symm hnd0 (len := DexOff.size) hSz0 (by decide)
      have hN1 := hNot h1 hne1.symm hnd1 (len := MktOff.size) hSz1 (by decide)
      have hN2 := hNot h2 hne2.symm hnd2 (len := PflOff.size) hSz2 (by decide)
      rw [hD2MemOut x fun hr => hr.elim (fun h => hN2 (hfV.inSpan_sub (by decide) h)) fun hr =>
            hr.elim (fun h => hN2 (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))) fun hr =>
            hr.elim (fun h => hN2 (hfV.inSpan_sub (by decide) h)) fun hr =>
            hr.elim (fun h => hN0 (hdV.inSpan_sub (by decide) h)) (fun h => hN0 (hdV.inSpan_sub (by decide) h)),
          hPreOut x hxLo fun hr => hr.elim hN0 fun hr => hr.elim hN1 hN2]
    have hTokD2 : accKey sD2 (accPtr ACC_MEM_LO specs 6) = splTokenProgId := by
      have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
      have hK6 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 6) (by dsimp only [specs]; have := hI6.2.1; omega)
      have hEq : accKey sD2 (accPtr ACC_MEM_LO specs 6) = accKey sPre (accPtr ACC_MEM_LO specs 6) := by
        unfold accKey; exact readPubkey_eq_of_memEqRange (by rw [hK6]; dsimp only [specs]; have := hI6.2.1; omega) fun x hx =>
          hD2OutSlot h6 (by decide) (by decide) (by decide) hnd6 x (by unfold inSpan at hx; rw [hK6] at hx; have := hI6.1; dsimp only [specs] at hx ⊢; omega)
            (by unfold inSpan at hx; rw [hK6] at hx; unfold inSlotFull inSpanNat; have : (32:UInt64).toNat = 32 := rfl; dsimp only [specs] at hx ⊢; have := hI6.2.1; omega)
      exact hEq.trans hTokKey
    have hCpiF := spl_ttcs_slot h5 h3 h4 h5 h6 hB hnd5 hnd3 hnd4 hnd5 hnd6
      hD2Cpi (by rw [hD2Sp]; have := hPreRoom.1; omega) (by rw [hD2Sp]; exact hPreRoom.2) hTokD2 hCpiRun
      (fun x hx1 hx2 => hD2OutSlot h5 (by decide) (by decide) (by decide) hnd5 x hx1 hx2)
      (fun x hx1 hx2 => hD2OutSlot h3 (by decide) (by decide) (by decide) hnd3 x hx1 hx2)
    have hFeeRoom : StackRoom sFee 3200 := by
      have h448 : (448 : UInt64).toNat = 448 := rfl
      exact ⟨by rw [hCpiF.1, hD2Sp, u64_sub_toNat_noWrap (by have := hPreRoom.1; omega)]; have := hPreRoom.1; omega,
        by rw [hCpiF.1, hD2Sp, u64_sub_toNat_noWrap (by have := hPreRoom.1; omega)]; have := hPreRoom.2; omega⟩
    have hFeeOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x ∨
        (liqFee > 0 ∧ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) 65 x ∨
          inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) 8 x ∨
          inSpan (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset) 8 x ∨
          inSpan (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset) 8 x))) →
        sFee.mem x = sPreFee.mem x := fun x hxLo hx => by
      have hND : ¬ inSpan dData DexOff.size x := fun h => hx (Or.inl h)
      have hNF : ¬ inSpan fData PflOff.size x := fun h => hx (Or.inr (Or.inr (Or.inl h)))
      rw [hCpiF.2.2.2.2.2.2 x hxLo (fun h => hx (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inl h⟩))))
            (fun h => hx (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inr (Or.inl h)⟩))))
            (fun h => hx (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inr (Or.inr (Or.inl h))⟩))))
            (fun h => hx (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inr (Or.inr (Or.inr h))⟩)))),
          hD2MemOut x fun hr => hr.elim (fun h => hNF (hfV.inSpan_sub (by decide) h)) fun hr =>
            hr.elim (fun h => hNF (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))) fun hr =>
            hr.elim (fun h => hNF (hfV.inSpan_sub (by decide) h)) fun hr =>
            hr.elim (fun h => hND (hdV.inSpan_sub (by decide) h)) (fun h => hND (hdV.inSpan_sub (by decide) h))]
    have h5Sz := hCpiF.2.2.2.2.1; have h3Sz := hCpiF.2.2.2.2.2.1
    have hFeeSelf012 : ∀ {j0} (hj0 : j0 < metas.length) (hnd0' : (specs[j0]'(by rw [txAccSpecs_length]; exact hj0)).isDup = false)
        (hne3 : j0 ≠ 3) (hne5 : j0 ≠ 5) {sz0 : Nat} (hSz0 : (c.acctOrEmpty (metas[j0]'hj0).key).data.size = sz0) {x},
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j0)) (UInt64.ofNat sz0) x →
        sFee.mem x = sD2.mem x := fun {j0} hj0 hnd0' hne3 hne5 {sz0} hSz0 {x} hx => by
      have hInJ := slot_inSlotFull_of_span (progId := df.percProgId) hB hj0 hnd0' (off := 0) (w := UInt64.ofNat sz0)
        (by rw [hSz0, show (0:UInt64).toNat = 0 from rfl, Nat.zero_add, UInt64.toNat_ofNat']; exact Nat.mod_le _ _)
        (by dsimp only [specs] at hx; rwa [u64_add_0])
      have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
      have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
      have hIJ := serializeTx_slot_info c metas signers ix df.percProgId hB hj0 hnd0'
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSlotFull inSpanNat at hInJ; exact Nat.le_trans hIJ.1 hInJ.1
      exact hCpiF.2.2.2.2.2.2 x hxLo
        (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h5 hj0 hne5.symm hnd5 hnd0' (x := x) hInJ
          (slot_inSlotFull_of_span (progId := df.percProgId) hB h5 hnd5 (off := 64) (w := 65) (by rw [h5Sz]; decide) h))
        (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h3 hj0 hne3.symm hnd3 hnd0' (x := x) hInJ
          (slot_inSlotFull_of_span (progId := df.percProgId) hB h3 hnd3 (off := 64) (w := 8) (by rw [h3Sz]; decide) h))
        (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h5 hj0 hne5.symm hnd5 hnd0' (x := x) hInJ (lamports_inSlotFull hI5.2.1 h))
        (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h3 hj0 hne3.symm hnd3 hnd0' (x := x) hInJ (lamports_inSlotFull hI3.2.1 h))
    have hSz0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]
    have hSz1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hMGet, hMSz]
    have hSz2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hPGet, hPSz]
    have hFeeD := fun {x} (hx : inSpan dData DexOff.size x) => hFeeSelf012 h0 hnd0 (by decide) (by decide) hSz0 (show inSpan dData DexOff.size x from hx)
    have hFeeM := fun {x} (hx : inSpan mData MktOff.size x) => hFeeSelf012 h1 hnd1 (by decide) (by decide) hSz1 (show inSpan mData MktOff.size x from hx)
    have hFeeF := fun {x} (hx : inSpan fData PflOff.size x) => hFeeSelf012 h2 hnd2 (by decide) (by decide) hSz2 (show inSpan fData PflOff.size x from hx)
    have hBktFee : SvmBktDelta dData mData [fData] sPreFee sFee := by
      have hmEq : ∀ {o : UInt64}, o.toNat + 8 ≤ MktOff.size.toNat → sFee.readU64 (mData + o) = sPreFee.readU64 (mData + o) := fun {o} ho =>
        readU64_eq_of_memEqRange (hmV.off_noWrap ho (by decide)).2.1 fun x hx => by
          have hxm := hmV.inSpan_sub ho hx
          rw [hFeeM hxm, hD2MemOut x fun hr => hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (hfV.inSpan_sub (by decide) h)) fun hr =>
            hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))) fun hr =>
            hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (hfV.inSpan_sub (by decide) h)) fun hr =>
            hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) hxm) (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) hxm)]
      have hdEq : ∀ {o : UInt64}, o.toNat + 8 ≤ DexOff.size.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.vaultBalance, size := 8 } = true →
          sFee.readU64 (dData + o) = sPreFee.readU64 (dData + o) := fun {o} ho h1' h2' =>
        readU64_eq_of_memEqRange (hdV.off_noWrap ho (by decide)).2.1 fun x hx => by
          have hxd := hdV.inSpan_sub ho hx
          rw [hFeeD hxd, hD2MemOut x fun hr => hr.elim (fun h => spansDisjoint_elim' hDisjDP hxd (hfV.inSpan_sub (by decide) h)) fun hr =>
            hr.elim (fun h => spansDisjoint_elim' hDisjDP hxd (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))) fun hr =>
            hr.elim (fun h => spansDisjoint_elim' hDisjDP hxd (hfV.inSpan_sub (by decide) h)) fun hr =>
            hr.elim (spanValid_field_disj hdV ho (by decide) h1' hx) (spanValid_field_disj hdV ho (by decide) h2' hx)]
      have hCap2 : (sFee.readU64 (fData + PflOff.capital)).toNat + feeFree.toNat = freeCap.toNat := by
        have hEq := readU64_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
          hFeeF (hfV.inSpan_sub (by decide) hx)
        have hD2C : sD2.readU64 (fData + PflOff.capital) = s1.readU64 (fData + PflOff.capital) :=
          readU64_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
            have hxf := hfV.inSpan_sub (by decide) hx
            rw [hD2S.1 x (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf),
                hD1S.1 x (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf),
                hS2.1 x fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDisjH (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx))
                  (spanValid_field_disj hfV (by decide) (by decide) (by decide) hx)]
        rw [hEq, hD2C]; exact hS1.2.2.2
      have hTLk2 : (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat + feeLock.toNat = (sPreFee.readU64 (fData + PflOff.totalLockedMm)).toNat := by
        have hEq := readU64_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.totalLockedMm) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
          hFeeF (hfV.inSpan_sub (by decide) hx)
        have hD2T : sD2.readU64 (fData + PflOff.totalLockedMm) = s2.readU64 (fData + PflOff.totalLockedMm) :=
          readU64_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.totalLockedMm) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
            have hxf := hfV.inSpan_sub (by decide) hx
            rw [hD2S.1 x (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf),
                hD1S.1 x (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf)]
        have hS1T : s1.readU64 (fData + PflOff.totalLockedMm) = sPreFee.readU64 (fData + PflOff.totalLockedMm) := by
          dsimp only [fData] at hS1 ⊢
          exact hfV.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide)
            (memEqOutside_weaken hS1.1 fun _ => Or.inr) (fun x hx => spanValid_field_disj hfV (by decide) (by decide) (by decide) hx)
        rw [hEq, hD2T]; have := hS2.2.2.2.2; rw [hS1T] at this; exact this
      have hDC2 : (sFee.readU64 (dData + DexOff.totalCapital)).toNat + liqFee.toNat = (sPreFee.readU64 (dData + DexOff.totalCapital)).toNat := by
        have hEq := readU64_eq_of_memEqRange (hdV.off_noWrap (off := DexOff.totalCapital) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
          hFeeD (hdV.inSpan_sub (by decide) hx)
        have hD2DC : sD2.readU64 (dData + DexOff.totalCapital) = sD1.readU64 (dData + DexOff.totalCapital) := by
          dsimp only [dData] at hD2S ⊢
          exact hdV.memEqOutside_readU64 (off := DexOff.totalCapital) (by decide)
            (memEqOutside_weaken hD2S.1 fun _ => Or.inr) (fun x hx => spanValid_field_disj hdV (by decide) (by decide) (by decide) hx)
        have hS2DC : s2.readU64 (dData + DexOff.totalCapital) = sPreFee.readU64 (dData + DexOff.totalCapital) :=
          readU64_eq_of_memEqRange (hdV.off_noWrap (off := DexOff.totalCapital) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
            have hxd := hdV.inSpan_sub (by decide) hx
            rw [hS2.1 x fun hr => hr.elim (fun h => spansDisjoint_elim' hDisjDP hxd (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h)))
                  (fun h => spansDisjoint_elim' hDisjDP hxd (hfV.inSpan_sub (by decide) h)),
                hS1.1 x (fun h => spansDisjoint_elim' hDisjDP hxd (hfV.inSpan_sub (by decide) h))]
        rw [hEq, hD2DC]; have := hD1S.2.2; rw [hS2DC] at this; exact this
      refine ⟨by rw [hmEq (by decide), hdEq (by decide) (by decide) (by decide)],
        by rw [hmEq (by decide), hdEq (by decide) (by decide) (by decide)],
        by rw [hmEq (by decide), hdEq (by decide) (by decide) (by decide)],
        by rw [hmEq (by decide), hdEq (by decide) (by decide) (by decide)],
        by simp only [sumListMap, svmPflTotalCap]; rw [hCapPre]; omega⟩
    have hSlotEqFee : ∀ j < 8, j ≠ slotIdx.toNat → LegCoreEq (Program.legPtrAt fData (UInt64.ofNat j)) sPreFee sFee := fun j hj hne =>
      legSlot_eq_of_mem hfV hj (R := fun x => ¬ inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x) (fun x hx => by
        have hinLeg : inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x :=
          Classical.byContradiction fun h => hx (Or.inr h)
        have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
        have hxf := legPtrAt_inSpan_pfl hfV hjU hinLeg
        have hDJ := legPtrAt_disj_slots hfV hjU hIdx fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
        have hDH := legPtrAt_disj_hdr hfV hjU
        rw [hFeeF hxf, hD2MemOut x fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDH hinLeg (hHdrV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDJ hinLeg (hLpV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => not_inSpan_of_spansDisjoint hDH hinLeg (hHdrV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf) (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf)])
        fun _ hxLeg hr => hr hxLeg
    have hSlotFee : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.legStride.toNat →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
        ∀ x, inSpan (lp + o) w x → sFee.mem x = sPreFee.mem x := fun {o w} ho hdis x hx => by
      have hxf := legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub ho hx)
      rw [hFeeF hxf, hD2MemOut x fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDisjH (hLpV.inSpan_sub ho hx) (hHdrV.inSpan_sub (by decide) h)) fun hr =>
        hr.elim (spanValid_field_disj hLpV ho (by decide) hdis hx) fun hr =>
        hr.elim (fun h => not_inSpan_of_spansDisjoint hDisjH (hLpV.inSpan_sub ho hx) (hHdrV.inSpan_sub (by decide) h)) fun hr =>
        hr.elim (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf) (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf)]
    have hActFee : sFee.readU8 (lp + LegOff.active) = sPreFee.readU8 (lp + LegOff.active) :=
      hSlotFee (w := 1) (by decide) (by decide) _ legSlot_in1
    have hMidFee : sFee.readU64 (lp + LegOff.marketId) = sPreFee.readU64 (lp + LegOff.marketId) :=
      readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.marketId) (w := 8) (by decide) (by decide)).2.1 (hSlotFee (by decide) (by decide))
    have hMktFee : readPubkey sFee (lp + LegOff.market) = readPubkey sPreFee (lp + LegOff.market) :=
      readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1 (hSlotFee (by decide) (by decide))
    have hPnlFee : sFee.readU64 (lp + LegOff.posPnl) = sPreFee.readU64 (lp + LegOff.posPnl) :=
      readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.posPnl) (w := 8) (by decide) (by decide)).2.1 (hSlotFee (by decide) (by decide))
    have hLkFee : (sFee.readU64 (lp + LegOff.lockedMm)).toNat + feeLock.toNat = legLock.toNat := by
      have hEq1 : sFee.readU64 (lp + LegOff.lockedMm) = sD2.readU64 (lp + LegOff.lockedMm) :=
        readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
          hFeeF (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) hx))
      have hEq2 : sD2.readU64 (lp + LegOff.lockedMm) = s2.readU64 (lp + LegOff.lockedMm) :=
        readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
          have hxf := legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) hx)
          rw [hD2S.1 x (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf),
              hD1S.1 x (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf)]
      rw [hEq1, hEq2]; exact hS2.2.2.2.1
    have hTLkFee : (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat + feeLock.toNat = (sPreFee.readU64 (fData + PflOff.totalLockedMm)).toNat := by
      have hEq := readU64_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.totalLockedMm) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        hFeeF (hfV.inSpan_sub (by decide) hx)
      have hD2T : sD2.readU64 (fData + PflOff.totalLockedMm) = s2.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.totalLockedMm) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
          have hxf := hfV.inSpan_sub (by decide) hx
          rw [hD2S.1 x (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf),
              hD1S.1 x (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf)]
      have hS1T : s1.readU64 (fData + PflOff.totalLockedMm) = sPreFee.readU64 (fData + PflOff.totalLockedMm) := by
        dsimp only [fData] at hS1 ⊢
        exact hfV.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide)
          (memEqOutside_weaken hS1.1 fun _ => Or.inr) (fun x hx => spanValid_field_disj hfV (by decide) (by decide) (by decide) hx)
      rw [hEq, hD2T]; have := hS2.2.2.2.2; rw [hS1T] at this; exact this
    have hMTPFee : sFee.readU64 (mData + MktOff.totalPosPnl) = sPreFee.readU64 (mData + MktOff.totalPosPnl) :=
      readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
        have hxm := hmV.inSpan_sub (by decide) hx
        rw [hFeeM hxm, hD2MemOut x fun hr => hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) hxm) (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) hxm)]
    have hStepFee : (metas[0]'h0).key = df.dexKey → SvmMktStep dData mData (metas[1]'h1).key (sPreFee.readU64 (mData + MktOff.marketId)) [fData] sPreFee sFee := fun hk0 =>
      sms_of_oneSlot_keepId (metas[1]'h1).key (sPreFee.readU64 (mData + MktOff.marketId)) hIdx (hZPre hk0) hBktFee hSlotEqFee
        (by dsimp only [lp] at hActFee hMktFee hPnlFee ⊢; rw [hActFee, hMktFee, hPnlFee, hMTPFee]; exact Nat.le_refl _)
        (by have hA := hLkFee; have hB' := hTLkFee; dsimp only [lp, fData, specs] at hA hB' ⊢; rw [← hLkPre] at hA; omega)
        ⟨hActFee, hMidFee, hMktFee⟩ (fun h0' => absurd h0' hActPre) (fun _ hNe => absurd (hSlotPre hk0).1 hNe)
    have hHdrFee : ∀ x, inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x ∨
        inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x ∨ inSpan (mData + MktOff.marketId) 8 x ∨
        inSpan (mData + MktOff.status) 1 x ∨ inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x →
        sFee.mem x = sPreFee.mem x := fun x hx => by
      have djD : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ DexOff.size.toNat → (inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x) →
          80 ≤ o.toNat → ¬ inSpan (dData + o) w x := fun {o w} ho hxD hb h =>
        hxD.elim (fun h1' => spanValid_field_disj hdV (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : (0:UInt64).toNat = 0 := rfl; have : (4:UInt64).toNat = 4 := rfl; omega) h1' h)
          (fun h2' => spanValid_field_disj hdV (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : DexOff.nextMarketId.toNat = 72 := rfl; have : (8:UInt64).toNat = 8 := rfl; omega) h2' h)
      rcases hx with hD | hD | hM | hM | hM | hM | hF | hF
      · have hxd := hdV.inSpan_sub (by decide) hD
        rw [hFeeD hxd, hD2MemOut x fun hr => hr.elim (fun h => spansDisjoint_elim' hDisjDP hxd (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDP hxd (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDP hxd (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (djD (by decide) (Or.inl hD) (by decide)) (djD (by decide) (Or.inl hD) (by decide))]
      · have hxd := hdV.inSpan_sub (by decide) hD
        rw [hFeeD hxd, hD2MemOut x fun hr => hr.elim (fun h => spansDisjoint_elim' hDisjDP hxd (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDP hxd (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDP hxd (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (djD (by decide) (Or.inr hD) (by decide)) (djD (by decide) (Or.inr hD) (by decide))]
      · have hxm := hmV.inSpan_sub (by decide) hM
        rw [hFeeM hxm, hD2MemOut x fun hr => hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) hxm) (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) hxm)]
      · have hxm := hmV.inSpan_sub (by decide) hM
        rw [hFeeM hxm, hD2MemOut x fun hr => hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) hxm) (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) hxm)]
      · have hxm := hmV.inSpan_sub (by decide) hM
        rw [hFeeM hxm, hD2MemOut x fun hr => hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) hxm) (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) hxm)]
      · have hxm := hmV.inSpan_sub (w := 1) (by decide) hM
        rw [hFeeM hxm, hD2MemOut x fun hr => hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjMP hxm (hfV.inSpan_sub (by decide) h)) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) hxm) (fun h => spansDisjoint_elim' hDisjDM (hdV.inSpan_sub (by decide) h) hxm)]
      · have hxf := hfV.inSpan_sub (by decide) hF
        rw [hFeeF hxf, hD2MemOut x fun hr => hr.elim (spanValid_field_disj hfV (by decide) (by decide) (by decide) hF) fun hr =>
          hr.elim (fun h => not_inSpan_of_spansDisjoint hDisjH (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hF)) fun hr =>
          hr.elim (spanValid_field_disj hfV (by decide) (by decide) (by decide) hF) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf) (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf)]
      · have hxf := hfV.inSpan_sub (by decide) hF
        rw [hFeeF hxf, hD2MemOut x fun hr => hr.elim (spanValid_field_disj hfV (by decide) (by decide) (by decide) hF) fun hr =>
          hr.elim (fun h => not_inSpan_of_spansDisjoint hDisjH (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hF)) fun hr =>
          hr.elim (spanValid_field_disj hfV (by decide) (by decide) (by decide) hF) fun hr =>
          hr.elim (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf) (fun h => spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf)]
    exact ⟨sFee, hStepFee, hFeeRoom, hFeeOut, hHdrFee, fun _ => ⟨hCpiF.2.2.1, hCpiF.2.2.2.1, hCpiF.2.2.2.2.1, hCpiF.2.2.2.2.2.1⟩,
      fun hk0 => ⟨by rw [hActFee]; exact hActPre, hMktFee.trans (hSlotPre hk0).1, hMidFee.trans (hSlotPre hk0).2⟩, hJp⟩
  · rw [ite_eq_right hPos] at hRun
    exact ⟨sPreFee, fun hk0 => SvmMktStep.refl _ _ _ _ _ _ fun _ hf' => by cases List.mem_singleton.mp hf'; exact hZPre hk0,
      hPreRoom.mono (by decide), fun _ _ _ => rfl, fun _ _ => rfl, fun h => absurd h hPos,
      fun hk0 => ⟨hActPre, hSlotPre hk0⟩, hRun⟩

private theorem nextCursor_of_hdr_mem_eq
    {s s0 : SvmState} {acc next : AccountView}
    (hU8 : s.readU8 acc = s0.readU8 acc)
    (hU64 : (s0.readU8 acc == ABI.nonDupMarker) = true →
      s.readU64 (acc + ABI.accDataLenOffset) = s0.readU64 (acc + ABI.accDataLenOffset))
    (h0 : AccountView.nextCursor acc s0 = .ok next s0) :
    AccountView.nextCursor acc s = .ok next s := by
  have ⟨_, hNext⟩ := (nextCursor_ok_iff acc next s0 s0).mp h0
  rw [nextCursor_ok_iff]; refine ⟨rfl, ?_⟩; rw [hU8]
  cases hM : (s0.readU8 acc == ABI.nonDupMarker) <;> simp only [hM, Bool.false_eq_true, ↓reduceIte] at hNext ⊢
  · exact hNext
  · rw [hU64 hM]; exact hNext

private theorem legRaw_hdr_disj {dData mData fData slotIdx : Ptr}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) :
    (∀ x, inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x → ¬ LegRawFootprint mData fData slotIdx x) ∧
    (∀ x, inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x ∨ inSpan (mData + MktOff.marketId) 8 x ∨ inSpan (mData + MktOff.status) 1 x →
      ¬ LegRawFootprint mData fData slotIdx x) ∧
    (∀ x, inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x → ¬ LegRawFootprint mData fData slotIdx x) := by
  have hSubM : ∀ {x}, inSpan (mData + MktOff.activeLegs) 8 x → inSpan mData MktOff.size x := fun {x} h =>
    hm.inSpan_sub (off := MktOff.activeLegs) (w := 8) (by decide) h
  have hSubF : ∀ {x}, SyncLegFootprint fData slotIdx x → inSpan fData PflOff.size x := fun {x} h =>
    (syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf
  refine ⟨fun x hx hr => hr.elim (fun h => spansDisjoint_elim' hDM (hx.elim (fun h1 => hd.inSpan_sub (by decide) h1) (fun h2 => hd.inSpan_sub (by decide) h2)) (hSubM h))
      (fun h => spansDisjoint_elim' hDF (hx.elim (fun h1 => hd.inSpan_sub (by decide) h1) (fun h2 => hd.inSpan_sub (by decide) h2)) (hSubF h)),
    fun x hx hr => hr.elim (fun h => by
      rcases hx with h1 | h1 | h1 | h1
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) h1 h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) h1 h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) h1 h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) h1 h)
      (fun h => by
        have hxm : inSpan mData MktOff.size x := by
          rcases hx with h1 | h1 | h1 | h1
          · exact hm.inSpan_sub (by decide) h1
          · exact hm.inSpan_sub (by decide) h1
          · exact hm.inSpan_sub (by decide) h1
          · exact hm.inSpan_sub (w := 1) (by decide) h1
        exact spansDisjoint_elim' hMF hxm (hSubF h)),
    fun x hx hr => hr.elim (fun h => spansDisjoint_elim' hMF (hSubM h) (hx.elim (fun h1 => hf.inSpan_sub (by decide) h1) (fun h2 => hf.inSpan_sub (by decide) h2)))
      (fun h => syncLeg_hdr_disj hf hIdx x hx h)⟩

private theorem op12_mode1_step
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix)
    {h0 : 0 < metas.length} {h1 : 1 < metas.length} {h2 : 2 < metas.length} {h3 : 3 < metas.length} {h5 : 5 < metas.length} {h6 : 6 < metas.length}
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    {dPre mPre pPre : ChainAcct}
    (hDGet : c.accts (metas[0]'h0).key = some dPre) (hDSz : dPre.data.size = DexOff.size.toNat)
    (hMGet : c.accts (metas[1]'h1).key = some mPre) (hMSz : mPre.data.size = MktOff.size.toNat)
    (hPGet : c.accts (metas[2]'h2).key = some pPre) (hPSz : pPre.data.size = PflOff.size.toNat)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDisjDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hDisjDP : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hDisjMP : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    {shortfall mid curSlot rawClose freshCtx liqFee : UInt64} {side : UInt8}
    {sFee sPost : SvmState} (hFeeRoom : StackRoom sFee 3200)
    (_hMidEqFee : sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) = mid)
    (hFeeSpl : liqFee > 0 → (c.acctOrEmpty (metas[5]'h5).key).data.size = 165 ∧ (c.acctOrEmpty (metas[3]'h3).key).data.size = 165)
    (hFeePre : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x ∨
         (liqFee > 0 ∧ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∨
           inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∨
           inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∨
           inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x))) →
      sFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hZFee2 : (metas[0]'h0).key = df.dexKey → SvmPflSlotsZeroClean (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) sFee)
    (hStruct : ∀ pK p, c.accts pK = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ j < MAX_LEGS.toNat, acctLegActive p j = 0 →
        acctLegSide p j = SIDE_FLAT ∧ acctLegRawBasis p j = 0 ∧ acctLegPosPnl p j = 0 ∧ acctLegLockedMm p j = 0)
    {jp : SolanaM Unit}
    (hRun : (do
      SolanaM.require (shortfall == 0) PErr.insufficientMargin
      SolanaM.require (UInt64.ofNat (txAccSpecs c metas signers).length >= 9) Err.notEnoughAccountKeys
      let liqPfl ← AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
      let liqOwner ← AccountView.nextCursor liqPfl
      Program.requireNonDup liqPfl; Program.requireNonDup liqOwner
      Program.requireSigner liqOwner; Program.requireWritable liqPfl
      Program.requireKeyNe (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
      Program.checkOwnedMagic liqPfl (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) PflOff.size MAGIC_PORTFOLIO
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (AccountView.dataPtr liqPfl + PflOff.dex) PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr liqOwner) (AccountView.dataPtr liqPfl + PflOff.owner) PErr.ownerMismatch
      let oiSide ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
      SolanaM.require (oiSide > 0) PErr.adlHaircutActive
      let liqSlot ← Program.findOrAllocLegSlot (AccountView.dataPtr liqPfl) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) mid
      let liqSide ← loadU8 (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) LegOff.side
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (AccountView.dataPtr liqPfl) liqSlot curSlot false
      Program.creditLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (AccountView.dataPtr liqPfl) liqSlot side rawClose curSlot
      Program.requirePortfolioIm (AccountView.dataPtr liqPfl) freshCtx curSlot
      jp) sFee = .ok () sPost) :
    ∃ (sBr : SvmState) (h7m : 7 < metas.length) (lPre : ChainAcct),
      ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7m)).isDup = false ∧
      metaIsWritable metas (metas[7]'h7m).key = true ∧
      c.accts (metas[7]'h7m).key = some lPre ∧ isLivePflAcct df.percProgId lPre ∧ acctPflDex lPre = (metas[0]'h0).key ∧
      ((metas[0]'h0).key = df.dexKey → SvmMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (metas[1]'h1).key mid
        [AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2),
         AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)] sFee sBr) ∧
      StackRoom sBr 128 ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
           inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
           inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size x) →
        sBr.mem x = sFee.mem x) ∧
      (∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) 4 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.nextMarketId) 8 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) 4 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.dex) 32 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) 8 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) 1 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + 0) 4 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.dex) 32 x →
        sBr.mem x = sFee.mem x) ∧
      jp sBr = .ok () sPost := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  have ⟨_, hBr⟩ := bind_require_ok hRun; have ⟨hN9, hBr⟩ := bind_require_ok hBr
  have h9 : 9 ≤ metas.length := by
    have hGe9 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN9)
    have hLen := hB.1; have hM : MAX_TX_ACCOUNTS < 2 ^ 64 := by decide
    rw [txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hGe9; exact hGe9
  have h7m : 7 < metas.length := by omega
  have hNotFull : ∀ {i} (hi : i < metas.length) (hik : i < 6)
      (hndI : (specs[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) {x : UInt64},
      (accPtr ACC_MEM_LO specs 6).toNat ≤ x.toNat →
      ¬ inSlotFull (accPtr ACC_MEM_LO specs i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := fun {i} hi hik hndI {x} hx hinF => by
    have hi' : i < specs.length := by rw [txAccSpecs_length]; exact hi
    have h6' : 6 < specs.length := by rw [txAccSpecs_length]; exact h6
    have hpI := hv.accPtr_toNat (Nat.le_of_lt hi')
    have hp6 := hv.accPtr_toNat (Nat.le_of_lt h6')
    have hLe : accOffsetNat specs i + (specs[i]'hi').stride.toNat ≤ accOffsetNat specs 6 := by
      rw [← accOffsetNat_succ hi']; exact accOffsetNat_mono (Nat.succ_le_of_lt hik) (Nat.le_of_lt h6')
    have hV := hv.slotsValid i hi'; unfold ValidAccSlot at hV; dsimp only [specs] at hndI
    simp only [hndI, Bool.false_eq_true, ↓reduceIte] at hV
    have hBnd := accStride_bounds (specs[i]'hi').dataLen hV.2.2.2.2.2.2.2.2
    have hStr : (specs[i]'hi').stride = ((specs[i]'hi').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      unfold SerializedAccSpec.stride; dsimp only [specs]; simp [hndI]
    have hSz := hB.2.1 (metas[i]'hi) (List.getElem_mem hi); have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hDN : (specs[i]'hi').dataLen.toNat = (c.acctOrEmpty (metas[i]'hi).key).data.size := by
      rw [(txAccSpecs_nonDup_fields c metas signers hi hndI).2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hi hndI
    unfold inSlotFull inSpanNat at hinF; dsimp only [specs] at hinF hpI hp6 hLe hStr hBnd hDN hx ⊢; rw [hStr] at hLe; omega
  have hGe6Fee : ∀ x, (accPtr ACC_MEM_LO specs 6).toNat ≤ x.toNat → sFee.mem x = sPre.mem x := fun x hx => by
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      have hp6 := hv.accPtr_toNat (Nat.le_of_lt (by rw [txAccSpecs_length]; exact h6))
      have hAb := hv.aboveAccLo; dsimp only [specs] at hp6 hx; omega
    refine hFeePre x hxLo fun hm => by
      rcases hm with h | h | h | ⟨hF, h | h | h | h⟩
      · exact hNotFull h0 (by decide) hnd0 hx (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := 0) (w := DexOff.size)
          (by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide) (by rwa [u64_add_0]))
      · exact hNotFull h1 (by decide) hnd1 hx (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := 0) (w := MktOff.size)
          (by unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide) (by rwa [u64_add_0]))
      · exact hNotFull h2 (by decide) hnd2 hx (slot_inSlotFull_of_span (progId := df.percProgId) hB h2 hnd2 (off := 0) (w := PflOff.size)
          (by unfold Chain.acctOrEmpty; rw [hPGet, hPSz]; decide) (by rwa [u64_add_0]))
      · obtain ⟨h5_165, _⟩ := hFeeSpl hF
        exact hNotFull h5 (by decide) hnd5 hx (slot_inSlotFull_of_span (progId := df.percProgId) hB h5 hnd5 (off := 64) (w := 65) (by rw [h5_165]; decide) h)
      · obtain ⟨_, h3_165⟩ := hFeeSpl hF
        exact hNotFull h3 (by decide) hnd3 hx (slot_inSlotFull_of_span (progId := df.percProgId) hB h3 hnd3 (off := 64) (w := 8) (by rw [h3_165]; decide) h)
      · have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
        exact hNotFull h5 (by decide) hnd5 hx (lamports_inSlotFull hI5.2.1 h)
      · have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
        exact hNotFull h3 (by decide) hnd3 hx (lamports_inSlotFull hI3.2.1 h)
  have hGe7Fee : ∀ x, (accPtr ACC_MEM_LO specs 7).toNat ≤ x.toNat → sFee.mem x = sPre.mem x := fun x hx =>
    hGe6Fee x (by
      have hp6 := hv.accPtr_toNat (Nat.le_of_lt (by rw [txAccSpecs_length]; exact h6))
      have hp7 := hv.accPtr_toNat (Nat.le_of_lt (by rw [txAccSpecs_length]; exact h7m))
      have hMono := @accOffsetNat_mono (txAccSpecs c metas signers) 6 7 (by decide) (Nat.le_of_lt (by rw [txAccSpecs_length]; exact h7m))
      dsimp only [specs] at hp6 hp7 hx ⊢; omega)
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hNC6_eq : AccountView.nextCursor (accPtr ACC_MEM_LO specs 6) sFee = .ok (accPtr ACC_MEM_LO specs 7) sFee :=
    nextCursor_of_hdr_mem_eq (hGe6Fee _ (Nat.le_refl _)) (fun _ => by
      have : ABI.accDataLenOffset.toNat = 80 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have : (8 : UInt64).toNat = 8 := rfl; have : (88 : UInt64).toNat = 88 := rfl
      have hDL := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs 6) (b := ABI.accDataLenOffset) (by dsimp only [specs]; have := hI6.2.1; omega)
      exact readU64_eq_of_memEqRange (by rw [hDL]; dsimp only [specs]; have := hI6.2.1; omega)
        fun x hx => hGe6Fee x (by unfold inSpan at hx; dsimp only [specs] at hx hDL ⊢; rw [hDL] at hx; exact Nat.le_trans (Nat.le_add_right _ _) hx.1))
      (hv.nextCursor_at (k := 6) (by rw [txAccSpecs_length]; exact h6))
  rcases (bind_ok_iff ..).mp hBr with ⟨liqPfl, _, hNC6, hBr⟩
  rw [hNC6_eq] at hNC6; cases hNC6
  have hNC7_eq : AccountView.nextCursor (accPtr ACC_MEM_LO specs 7) sFee = .ok (accPtr ACC_MEM_LO specs 8) sFee :=
    nextCursor_of_hdr_mem_eq (hGe7Fee _ (Nat.le_refl _)) (fun hM => by
      have hnd7' : (specs[7]'(by rw [txAccSpecs_length]; exact h7m)).isDup = false :=
        slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h7m) (of_decide_eq_true hM)
      have hIL' := serializeTx_slot_info c metas signers ix df.percProgId hB h7m hnd7'
      have : ABI.accDataLenOffset.toNat = 80 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have : (8 : UInt64).toNat = 8 := rfl; have : (88 : UInt64).toNat = 88 := rfl
      have hDL := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs 7) (b := ABI.accDataLenOffset) (by dsimp only [specs]; have := hIL'.2.1; omega)
      exact readU64_eq_of_memEqRange (by rw [hDL]; dsimp only [specs]; have := hIL'.2.1; omega)
        fun x hx => hGe7Fee x (by unfold inSpan at hx; dsimp only [specs] at hx hDL ⊢; rw [hDL] at hx; exact Nat.le_trans (Nat.le_add_right _ _) hx.1))
      (hv.nextCursor_at (k := 7) (by rw [txAccSpecs_length]; exact h7m))
  rcases (bind_ok_iff ..).mp hBr with ⟨liqOwner, _, hNC7, hBr⟩
  rw [hNC7_eq] at hNC7; cases hNC7
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hBr with ⟨_, hND7, hBr⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hBr with ⟨_, _, hBr⟩
  have hnd7 : (specs[7]'(by rw [txAccSpecs_length]; exact h7m)).isDup = false :=
    slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h7m) ((hGe7Fee _ (Nat.le_refl _)).symm.trans ((prog_requireNonDup_ok_iff ..).mp hND7).1)
  have hI7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7m hnd7
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hBr with ⟨_, _, hBr⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hBr with ⟨_, hW7, hBr⟩
  have hWrt7 : metaIsWritable metas (metas[7]'h7m).key = true := by
    have : ABI.accIsWritableOffset.toNat = 2 := rfl
    have hWOff := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs 7) (b := ABI.accIsWritableOffset) (by dsimp only [specs]; have := hI7.2.1; omega)
    exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h7m hnd7
      (by rw [← hGe7Fee _ (by rw [hWOff]; omega)]; exact ((prog_requireWritable_ok_iff ..).mp hW7).1)
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hBr with ⟨_, _, hBr⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hBr with ⟨_, hChk7, hBr⟩
  have hPidFee : readPubkey sFee (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId :=
    serializeTx_pidPtr_agree hB fun x hx => hGe7Fee x (by
      have := (serializeTx_nonDup_disj_progId c metas signers ix df.percProgId hB h7m hnd7).1
      have := hx.1; dsimp only [specs] at *; omega)
  have ⟨lPre, hLGet, hLOwn, hLSz, hLMag⟩ :=
    slot_checkOwnedMagic_of_mem_eq hB h7m hnd7 (by decide) (fun x hx => hGe7Fee x hx.1) hChk7 hPidFee
  have hLiveL : isLivePflAcct df.percProgId lPre := ⟨hLOwn, hLSz, hLMag⟩
  let lData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 7)
  have hlV : PflPtrValid lData := txSlot_spanValid df.percProgId hB h7m hnd7 hLGet (sz := PflOff.size) hLSz
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hBr with ⟨_, hReqDex, hBr⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hBr with ⟨_, _, hBr⟩
  have hKey01 : ∀ {j : Nat} (hj : j < metas.length) (hj01 : j = 0 ∨ j = 1)
      (hndJ : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      readPubkey sFee (AccountView.keyPtr (accPtr ACC_MEM_LO specs j)) = (metas[j]'hj).key := fun {j} hj hj01 hndJ => by
    have hIJ := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndJ
    have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs j) (by dsimp only [specs]; have := hIJ.2.1; omega)
    have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs j) (by dsimp only [specs]; have := hIJ.2.1; omega)
    have hInJ : ∀ x, inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO specs j)) 32 x →
        inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := fun x hx => by
      unfold inSpan at hx; unfold inSlotFull inSpanNat; dsimp only [specs] at hx hK ⊢; rw [hK] at hx; have : (32 : UInt64).toNat = 32 := rfl; omega
    have hNotOth : ∀ {k : Nat} (hk : k < metas.length) (hne : k ≠ j)
        (hndK : (specs[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false) {x},
        inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO specs j)) 32 x →
        ¬ inSlotFull (accPtr ACC_MEM_LO specs k) (c.acctOrEmpty (metas[k]'hk).key).data.size x := fun {k} hk hne hndK {x} hx hinK =>
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hk hj hne hndK hndJ (hInJ x hx) hinK
    have hNotSelf : ∀ {k : Nat} (hk : k < metas.length) (hndK : (specs[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false) {sz : UInt64},
        (c.acctOrEmpty (metas[k]'hk).key).data.size = sz.toNat →
        ∀ {x}, inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO specs j)) 32 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs k)) sz x := fun {k} hk hndK {sz} hsz {x} hx hinD => by
      by_cases hkj : k = j
      · rw [hkj] at hinD; unfold inSpan at hx hinD; rw [hK] at hx; rw [hD88] at hinD; have : (32 : UInt64).toNat = 32 := rfl; omega
      · exact hNotOth hk hkj hndK hx (slot_inSlotFull_of_span (progId := df.percProgId) hB hk hndK (off := 0) (w := sz)
          (by rw [hsz, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add]; exact Nat.le_refl _) (by dsimp only [specs] at hinD; rwa [u64_add_0]))
    have hEq := readPubkey_eq_of_memEqRange (by rw [hK]; dsimp only [specs]; have := hIJ.2.1; omega) fun x hx =>
      hFeePre x (by have hLo := hIJ.1; have h := (hInJ x hx).1; dsimp only [specs] at hLo h ⊢; omega) fun hm => by
        rcases hm with h | h | h | ⟨hF, h | h | h | h⟩
        · exact hNotSelf h0 hnd0 (by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]) hx h
        · exact hNotSelf h1 hnd1 (by unfold Chain.acctOrEmpty; rw [hMGet, hMSz]) hx h
        · exact hNotSelf h2 hnd2 (by unfold Chain.acctOrEmpty; rw [hPGet, hPSz]) hx h
        · obtain ⟨h5_165, _⟩ := hFeeSpl hF
          exact hNotOth h5 (by rcases hj01 with rfl | rfl <;> decide) hnd5 hx (slot_inSlotFull_of_span (progId := df.percProgId) hB h5 hnd5 (off := 64) (w := 65) (by rw [h5_165]; decide) h)
        · obtain ⟨_, h3_165⟩ := hFeeSpl hF
          exact hNotOth h3 (by rcases hj01 with rfl | rfl <;> decide) hnd3 hx (slot_inSlotFull_of_span (progId := df.percProgId) hB h3 hnd3 (off := 64) (w := 8) (by rw [h3_165]; decide) h)
        · have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
          exact hNotOth h5 (by rcases hj01 with rfl | rfl <;> decide) hnd5 hx (lamports_inSlotFull hI5.2.1 h)
        · have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
          exact hNotOth h3 (by rcases hj01 with rfl | rfl <;> decide) hnd3 hx (lamports_inSlotFull hI3.2.1 h)
    exact hEq.trans hIJ.2.2.2.1
  have hK0Fee := hKey01 h0 (Or.inl rfl) hnd0
  have hK1Fee := hKey01 h1 (Or.inr rfl) hnd1
  have hDexL : acctPflDex lPre = (metas[0]'h0).key := by
    have hOr7 : c.acctOrEmpty (metas[7]'h7m).key = lPre := by unfold Chain.acctOrEmpty; rw [hLGet]
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h7m hnd7 (off := PflOff.dex.toNat) (by rw [hOr7, hLSz]; decide)
    have hEq7 := readPubkey_eq_of_memEqRange (hlV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hGe7Fee x (by
        have h := (hlV.inSpan_sub (by decide) hx).1
        have hD7 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 7) (by dsimp only [specs]; have := hI7.2.1; omega)
        dsimp only [lData] at h ⊢; rw [hD7] at h; omega)
    rw [hOr7] at hR; exact hR.symm.trans (hEq7.symm.trans (((prog_requireKeyEq_ok_iff ..).mp hReqDex).1.symm.trans hK0Fee))
  have hBr := bind_loadU64_ok hBr; have ⟨_, hBr⟩ := bind_require_ok hBr
  rcases (bind_ok_iff ..).mp hBr with ⟨liqSlot, s1, hAl, hBr⟩
  have ⟨hIdxL, hAlSp, hAlMem⟩ := findOrAllocLegSlot_spec lData (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) mid liqSlot sFee s1 hlV hAl
  have hBr := bind_loadU8_ok hBr; have ⟨_, hBr⟩ := bind_require_ok hBr
  have hSz0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]
  have hSz1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hMGet, hMSz]
  have hSz2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hPGet, hPSz]
  have hSz7 : (c.acctOrEmpty (metas[7]'h7m).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hLGet, hLSz]
  have hDisjDL := txSlot_disj_data_any df.percProgId hB h0 h7m (by decide) hnd0 hnd7 (li := DexOff.size) (lj := PflOff.size) (by rw [hSz0]; decide) (by rw [hSz7]; decide)
  have hDisjML := txSlot_disj_data_any df.percProgId hB h1 h7m (by decide) hnd1 hnd7 (li := MktOff.size) (lj := PflOff.size) (by rw [hSz1]; decide) (by rw [hSz7]; decide)
  have hDisjFL := txSlot_disj_data_any df.percProgId hB h2 h7m (by decide) hnd2 hnd7 (li := PflOff.size) (lj := PflOff.size) (by rw [hSz2]; decide) (by rw [hSz7]; decide)
  rcases (bind_ok_iff ..).mp hBr with ⟨sfL, s2, hSetL, hBr⟩
  have hSp1 : StackRoom s1 3200 := by unfold StackRoom; rw [hAlSp]; exact hFeeRoom
  have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData lData liqSlot curSlot sfL false s1 s2 hdV hmV hlV hIdxL hDisjDM hDisjDL hDisjML (hSp1.mono (by decide)) hSetL
  have hSetMem := hSetSpec.1; have hSetSt := hSetSpec.2.1; clear hSetSpec
  have hSp2 : StackRoom s2 3144 := hSetSt.room_after (need := 3144) (hSp1.mono (by decide))
  rcases (bind_ok_iff ..).mp hBr with ⟨_, s3, hCr, hBr⟩
  have hCrSpec := kernel_creditLegRaw_spec mData lData liqSlot side rawClose curSlot s2 s3 hmV hlV hIdxL hDisjML (hSp2.mono (by decide)) hCr
  have hCrMem := hCrSpec.1; have hCrSt := hCrSpec.2.1; clear hCrSpec
  have hSp3 : StackRoom s3 3104 := hCrSt.room_after (need := 3104) (hSp2.mono (by decide))
  rcases (bind_ok_iff ..).mp hBr with ⟨_, sBr, hIm, hJp⟩
  have ⟨hImAcc, hImSt, _⟩ := kernel_requirePortfolioIm_spec lData freshCtx curSlot s3 sBr hlV (hSp3.mono (by decide)) hIm
  have hBrRoom : StackRoom sBr 128 := hImSt.room_after (need := 128) (hSp3.mono (by decide))
  have hBrOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan lData PflOff.size x) → sBr.mem x = sFee.mem x := fun x hx hNo => by
    have hSep := stack_le_accLo
    have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
    rw [hImAcc x (by omega),
        hCrMem x (fun hr => hr.elim hNSt fun h => h.elim (fun hm' => hNo (Or.inr (Or.inl (hmV.inSpan_sub (by decide) hm'))))
          fun hsy => hNo (Or.inr (Or.inr ((syncLegFootprint_sub_pflMut hlV hIdxL hsy).subset_pfl hlV)))),
        hSetMem x (fun hr => hr.elim hNSt fun hs => by
          rcases settleRefreshFootprint_sub_accts hdV hmV hlV hIdxL hs with hd' | hm' | hl'
          · exact hNo (Or.inl hd')
          · exact hNo (Or.inr (Or.inl hm'))
          · exact hNo (Or.inr (Or.inr hl'))),
        hAlMem x (fun hl' => hNo (Or.inr (Or.inr (legPtrAt_inSpan_pfl hlV hIdxL hl'))))]
  have hBrHdr : ∀ x, inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x ∨
      inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x ∨ inSpan (mData + MktOff.marketId) 8 x ∨
      inSpan (mData + MktOff.status) 1 x ∨ inSpan (lData + 0) 4 x ∨ inSpan (lData + PflOff.dex) 32 x →
      sBr.mem x = sFee.mem x := fun x hx => by
    have hSep := stack_le_accLo
    have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := by
      rcases hx with h | h | h | h | h | h | h | h
      · exact fun hlt => by have := (hdV.inSpan_sub (by decide) h).1; have := hdV.1; omega
      · exact fun hlt => by have := (hdV.inSpan_sub (by decide) h).1; have := hdV.1; omega
      · exact fun hlt => by have := (hmV.inSpan_sub (by decide) h).1; have := hmV.1; omega
      · exact fun hlt => by have := (hmV.inSpan_sub (by decide) h).1; have := hmV.1; omega
      · exact fun hlt => by have := (hmV.inSpan_sub (by decide) h).1; have := hmV.1; omega
      · exact fun hlt => by have := (hmV.inSpan_sub (w := 1) (by decide) h).1; have := hmV.1; omega
      · exact fun hlt => by have := (hlV.inSpan_sub (by decide) h).1; have := hlV.1; omega
      · exact fun hlt => by have := (hlV.inSpan_sub (by decide) h).1; have := hlV.1; omega
    have hDisjSR := settleRefresh_hdr_disj (ab := false) hdV hmV hlV hIdxL hDisjDM hDisjDL hDisjML
    have hDisjLR := legRaw_hdr_disj hdV hmV hlV hIdxL hDisjDM hDisjDL hDisjML
    have hNotLp : ¬ inSpan (Program.legPtrAt lData liqSlot) PflOff.legStride x := fun hin => by
      have hxl := legPtrAt_inSpan_pfl hlV hIdxL hin
      rcases hx with h | h | h | h | h | h | h | h
      · exact spansDisjoint_elim' hDisjDL (hdV.inSpan_sub (by decide) h) hxl
      · exact spansDisjoint_elim' hDisjDL (hdV.inSpan_sub (by decide) h) hxl
      · exact spansDisjoint_elim' hDisjML (hmV.inSpan_sub (by decide) h) hxl
      · exact spansDisjoint_elim' hDisjML (hmV.inSpan_sub (by decide) h) hxl
      · exact spansDisjoint_elim' hDisjML (hmV.inSpan_sub (by decide) h) hxl
      · exact spansDisjoint_elim' hDisjML (hmV.inSpan_sub (w := 1) (by decide) h) hxl
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hlV hIdxL) hin ((hdrValid_of_pfl hlV).inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hlV hIdxL) hin ((hdrValid_of_pfl hlV).inSpan_sub (by decide) h)
    have hN3 : ¬ MemStackOr (LegRawFootprint mData lData liqSlot) x := fun hr => hr.elim hNSt fun hr' => by
      rcases hx with h | h | h | h | h | h | h | h
      · exact hDisjLR.1 x (Or.inl h) hr'
      · exact hDisjLR.1 x (Or.inr h) hr'
      · exact hDisjLR.2.1 x (Or.inl h) hr'
      · exact hDisjLR.2.1 x (Or.inr (Or.inl h)) hr'
      · exact hDisjLR.2.1 x (Or.inr (Or.inr (Or.inl h))) hr'
      · exact hDisjLR.2.1 x (Or.inr (Or.inr (Or.inr h))) hr'
      · exact hDisjLR.2.2 x (Or.inl h) hr'
      · exact hDisjLR.2.2 x (Or.inr h) hr'
    have hN2 : ¬ MemStackOr (SettleRefreshFootprint dData mData lData liqSlot false) x := fun hr => hr.elim hNSt fun hr' => by
      rcases hx with h | h | h | h | h | h | h | h
      · exact hDisjSR.1 x (Or.inl h) hr'
      · exact hDisjSR.1 x (Or.inr h) hr'
      · exact hDisjSR.2.1 x (Or.inl h) hr'
      · exact hDisjSR.2.1 x (Or.inr (Or.inl h)) hr'
      · exact hDisjSR.2.1 x (Or.inr (Or.inr (Or.inl h))) hr'
      · exact hDisjSR.2.1 x (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))) hr'
      · exact hDisjSR.2.2 x (Or.inl h) hr'
      · exact hDisjSR.2.2 x (Or.inr h) hr'
    rw [hImAcc x (by omega), hCrMem x hN3, hSetMem x hN2, hAlMem x hNotLp]
  have hStepBr : (metas[0]'h0).key = df.dexKey →
      SvmMktStep dData mData (metas[1]'h1).key mid [fData, lData] sFee sBr := fun hk0 => by
    have hZ7 : SvmPflSlotsZeroClean lData sFee := by
      have hA7 : ∀ x, inSpan lData PflOff.size x → sFee.mem x = sPre.mem x := fun x hx =>
        hGe7Fee x (by
          have h := hx.1
          have hD7 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 7) (by dsimp only [specs]; have := hI7.2.1; omega)
          dsimp only [lData, specs] at h hD7 ⊢; rw [hD7] at h; omega)
      exact (svm_pfl_pre_bridge hB h7m hnd7 hLGet hLSz hA7).2.2.2.2.1 (hStruct _ lPre hLGet hLiveL (hDexL.trans hk0))
    have hK1NW : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat + 32 ≤ 2 ^ 64 := by
      have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
      have hK1 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by dsimp only [specs]; have := hI1.2.1; omega)
      dsimp only [specs] at hK1 ⊢; have := hI1.2.1; omega
    have hK1Disj : spansDisjoint lData PflOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) 32 := by
      have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
      have hK1 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by dsimp only [specs]; have := hI1.2.1; omega)
      have hD7 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 7) (by dsimp only [specs]; have := hI7.2.1; omega)
      have h17 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h7m (by decide) hnd1 hnd7
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have : (32 : UInt64).toNat = 32 := rfl; have : PflOff.size.toNat = 976 := rfl
      unfold spansDisjoint; dsimp only [lData, specs] at hK1 hD7 ⊢
      rw [hSz7] at h17; simp only [hK1, hD7, hMax] at h17 ⊢; rcases h17 with h | h; right; omega; left; omega
    have hStep1 := findOrAllocLegSlot_step (metas[1]'h1).key mid hdV hmV hlV hDisjDL hDisjML hK1Fee hK1NW hK1Disj hZ7 hAl
    have hStep2 := settleAndRefreshLeg_step (metas[1]'h1).key mid hdV hmV hlV hIdxL hDisjDM hDisjDL hDisjML (hSp1.mono (by decide))
      (hStep1.2.1.zClean _ (by simp)) (fun _ => ⟨hStep1.2.2.2.2, hStep1.2.2.2.1⟩) hSetL
    have hAct2 : s2.readU8 (Program.legPtrAt lData liqSlot + LegOff.active) ≠ 0 := by
      rw [(settleAndRefreshLeg_preserves_slot_fields hdV hmV hlV hIdxL hDisjDM hDisjDL hDisjML (hSp1.mono (by decide)) hSetL).1]
      exact hStep1.2.2.1
    have hSlot2 := hStep2.slot_id_of_act (by simp) hIdxL hAct2 ⟨hStep1.2.2.2.2, hStep1.2.2.2.1⟩
    have hStep3 := creditLegRaw_step (metas[1]'h1).key mid hdV hmV hlV hIdxL hDisjDM hDisjDL hDisjML (hSp2.mono (by decide)) (hStep2.zClean _ (by simp)) hAct2 hSlot2 hCr
    have hStep4 := SvmMktStep.of_accMem (metas[1]'h1).key mid hdV hmV (fun f hf => by rcases List.mem_singleton.mp hf with rfl; exact hlV)
      (fun f hf => by rcases List.mem_singleton.mp hf with rfl; exact hStep3.zClean _ (by simp)) hImAcc
    have hOne := hStep1.2.1.trans (hStep2.trans (hStep3.trans hStep4))
    have hTwo := sms_of_one_disj hOne
      (R := fun x => ¬ inSpan fData PflOff.size x)
      hfV
      (fun x hx => by
        have hxf : inSpan fData PflOff.size x := Classical.byContradiction fun h => hx (Or.inr h)
        have hfLo : ACC_MEM_LO.toNat ≤ fData.toNat := by
          have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
          have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; omega)
          dsimp only [fData, specs]; rw [hDP2]; have := hI2.1; omega
        exact hBrOut x (Nat.le_trans hfLo hxf.1) fun hr => hr.elim (spansDisjoint_elim' hDisjDP · hxf) fun hr =>
          hr.elim (spansDisjoint_elim' hDisjMP · hxf) (spansDisjoint_elim' hDisjFL hxf))
      (fun _ hxf h => h hxf)
      (hZFee2 hk0)
    exact hTwo.swap2
  exact ⟨sBr, h7m, lPre, hnd7, hWrt7, hLGet, hLiveL, hDexL, hStepBr, hBrRoom, hBrOut, hBrHdr, hJp⟩

private theorem proportionalOiForRawU64_frame (rawClose oiSide rawSide r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.proportionalOiForRawU64 rawClose oiSide rawSide s = .ok r s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.proportionalOiForRawU64 at hok
  rcases ite_sol_cases hok with h0 | h0
  · rw [pure_ok_iff] at h0; rw [h0.2]; exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
  · rcases ite_sol_cases h0 with hEq | hEq
    · rw [pure_ok_iff] at hEq; rw [hEq.2]; exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
    · rw [bind_ok_iff] at hEq; rcases hEq with ⟨c, s1, hCeil, hRet⟩; rw [pure_ok_iff] at hRet; rw [hRet.2]
      obtain ⟨_, _, _, _, _, hSt, hAcc, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec rawClose oiSide rawSide c s s1 hSp hCeil
      exact ⟨hAcc, hSt⟩

private theorem op12_mode0_step
    {dData mData fData rawClose : Ptr} (mktK : Pubkey) (mid : Ptr) {side : UInt8}
    {sFee sPost : SvmState} (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfV : PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (_hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom sFee 200)
    (hZ : SvmPflSlotsZeroClean fData sFee → True)
    {jp : SolanaM Unit}
    (hRun : (do
      if (← loadU8 mData MktOff.status) == STATUS_WINDDOWN then
        if side == SIDE_LONG then
          Program.closeSingleLegSide mData MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawClose true
        else
          Program.closeSingleLegSide mData MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawClose true
      else
        let oiL ← loadU64 mData MktOff.oiLong
        let oiS ← loadU64 mData MktOff.oiShort
        let rL ← loadU64 mData MktOff.rawBasisLong
        let rS ← loadU64 mData MktOff.rawBasisShort
        let minOi := if oiL < oiS then oiL else oiS
        let oiSide := if side == SIDE_LONG then oiL else oiS
        let rawSide := if side == SIDE_LONG then rL else rS
        let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
        let mut eff := if effProp < minOi then effProp else minOi
        let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
        let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
        if eff < minOi then
          let remOi := minOi - eff
          if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
            eff := minOi
        let oiL' := oiL - eff
        let oiS' := oiS - eff
        SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
        storeU64 mData MktOff.oiLong oiL'
        storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'
        storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
        storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      jp) sFee = .ok () sPost) :
    ∃ sBr : SvmState, (SvmPflSlotsZeroClean fData sFee → SvmMktStep dData mData mktK mid [fData] sFee sBr) ∧
      StackRoom sBr 96 ∧
      memEqOutside sBr.mem sFee.mem (MemStackOr fun x => inSpan (mData + MktOff.oiLong) 48 x) ∧
      (∀ x, inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x ∨
        inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x ∨ inSpan (mData + MktOff.marketId) 8 x ∨
        inSpan (mData + MktOff.status) 1 x ∨ inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x →
        sBr.mem x = sFee.mem x) ∧
      jp sBr = .ok () sPost := by
  have _ := hZ
  have h48sub : ∀ {o : UInt64}, 208 ≤ o.toNat → o.toNat + 8 ≤ 256 → ∀ x, inSpan (mData + o) 8 x → inSpan (mData + MktOff.oiLong) 48 x := fun {o} h1 h2 x hx => by
    have hMSz : MktOff.size.toNat = 464 := rfl; have hm2 : mData.toNat + 464 < 2 ^ 64 := (by have := hmV.2; omega)
    have hOL : MktOff.oiLong.toNat = 208 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1' := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    have h2' := u64_add_toNat_noWrap (a := mData) (b := MktOff.oiLong) (by omega)
    unfold inSpan at hx ⊢; rw [h2', h48]; rw [h1', h8] at hx; omega
  have hHdrOf48 : ∀ {sBr : SvmState}, memEqOutside sBr.mem sFee.mem (MemStackOr fun x => inSpan (mData + MktOff.oiLong) 48 x) →
      ∀ x, inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x ∨
        inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x ∨ inSpan (mData + MktOff.marketId) 8 x ∨
        inSpan (mData + MktOff.status) 1 x ∨ inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x →
        sBr.mem x = sFee.mem x := fun {sBr} hM x hx => by
    have hSep := stack_le_accLo
    have h48m : ∀ {x}, inSpan (mData + MktOff.oiLong) 48 x → inSpan mData MktOff.size x := fun {x} h =>
      hmV.inSpan_sub (off := MktOff.oiLong) (w := 48) (by decide) h
    refine hM x (fun hr => hr.elim (fun hlt => by
      rcases hx with h | h | h | h | h | h | h | h
      · have := (hdV.inSpan_sub (by decide) h).1; have := hdV.1; omega
      · have := (hdV.inSpan_sub (by decide) h).1; have := hdV.1; omega
      · have := (hmV.inSpan_sub (by decide) h).1; have := hmV.1; omega
      · have := (hmV.inSpan_sub (by decide) h).1; have := hmV.1; omega
      · have := (hmV.inSpan_sub (by decide) h).1; have := hmV.1; omega
      · have := (hmV.inSpan_sub (w := 1) (by decide) h).1; have := hmV.1; omega
      · have := (hfV.inSpan_sub (by decide) h).1; have := hfV.1; omega
      · have := (hfV.inSpan_sub (by decide) h).1; have := hfV.1; omega) fun h48 => by
      rcases hx with h | h | h | h | h | h | h | h
      · exact spansDisjoint_elim' hDM (hdV.inSpan_sub (by decide) h) (h48m h48)
      · exact spansDisjoint_elim' hDM (hdV.inSpan_sub (by decide) h) (h48m h48)
      · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) h h48
      · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) h h48
      · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) h h48
      · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) h h48
      · exact spansDisjoint_elim' hMF (h48m h48) (hfV.inSpan_sub (by decide) h)
      · exact spansDisjoint_elim' hMF (h48m h48) (hfV.inSpan_sub (by decide) h))
  have hRun := bind_loadU8_ok hRun
  by_cases hWd : (sFee.readU8 (mData + MktOff.status) == STATUS_WINDDOWN) = true
  · rw [ite_eq_left hWd] at hRun
    rcases ite_sol_cases hRun with hL | hS
    · rcases (bind_ok_iff ..).mp hL with ⟨_, sBr, hC, hJp⟩
      have ⟨hM, hSt⟩ := closeSingleLegSide_memOut hmV (hSp.mono (by decide)) (Or.inl ⟨rfl, rfl, rfl⟩) hC
      have hM48 : memEqOutside sBr.mem sFee.mem (MemStackOr fun x => inSpan (mData + MktOff.oiLong) 48 x) := fun x hx =>
        hM x (fun hr => hr.elim (fun h => hx (Or.inl h)) fun h => hx (Or.inr (by
          rcases h with h1 | h1 | h1
          · exact h48sub (by decide) (by decide) x h1
          · exact h48sub (by decide) (by decide) x h1
          · exact h48sub (by decide) (by decide) x h1)))
      exact ⟨sBr, fun hz => closeSingleLegSide_step mktK mid hdV hmV hDM (fun _ hf => by cases List.mem_singleton.mp hf; exact ⟨hfV, hMF⟩)
        (fun _ hf => by cases List.mem_singleton.mp hf; exact hz) (hSp.mono (by decide)) (Or.inl ⟨rfl, rfl, rfl⟩) hC,
        hSt.room_after (need := 96) (hSp.mono (by decide)), hM48, hHdrOf48 hM48, hJp⟩
    · rcases (bind_ok_iff ..).mp hS with ⟨_, sBr, hC, hJp⟩
      have ⟨hM, hSt⟩ := closeSingleLegSide_memOut hmV (hSp.mono (by decide)) (Or.inr ⟨rfl, rfl, rfl⟩) hC
      have hM48 : memEqOutside sBr.mem sFee.mem (MemStackOr fun x => inSpan (mData + MktOff.oiLong) 48 x) := fun x hx =>
        hM x (fun hr => hr.elim (fun h => hx (Or.inl h)) fun h => hx (Or.inr (by
          rcases h with h1 | h1 | h1
          · exact h48sub (by decide) (by decide) x h1
          · exact h48sub (by decide) (by decide) x h1
          · exact h48sub (by decide) (by decide) x h1)))
      exact ⟨sBr, fun hz => closeSingleLegSide_step mktK mid hdV hmV hDM (fun _ hf => by cases List.mem_singleton.mp hf; exact ⟨hfV, hMF⟩)
        (fun _ hf => by cases List.mem_singleton.mp hf; exact hz) (hSp.mono (by decide)) (Or.inr ⟨rfl, rfl, rfl⟩) hC,
        hSt.room_after (need := 96) (hSp.mono (by decide)), hM48, hHdrOf48 hM48, hJp⟩
  · rw [ite_eq_right hWd] at hRun
    have hRun := bind_loadU64_ok hRun; dsimp only at hRun
    have hRun := bind_loadU64_ok hRun
    have hRun := bind_loadU64_ok hRun
    have hRun := bind_loadU64_ok hRun
    rcases (bind_ok_iff ..).mp hRun with ⟨effProp, sp1, hProp, hRun⟩
    have ⟨hAccP, hStP⟩ := proportionalOiForRawU64_frame _ _ _ effProp sFee sp1 (hSp.mono (by decide)) hProp
    rcases bind_pureM_ok (PureM.checkedSub64 _ _) hRun with ⟨rL', _, hRun⟩
    rcases bind_pureM_ok (PureM.checkedSub64 _ _) hRun with ⟨rS', _, hRun⟩
    have hSp1 := hStP.room_after (need := 192) (hSp.mono (by decide))
    let oiL := sFee.readU64 (mData + MktOff.oiLong); let oiS := sFee.readU64 (mData + MktOff.oiShort)
    let minOi := if oiL < oiS then oiL else oiS
    have hEff : ∃ (eff : UInt64) (sp2 : SvmState), AccMemUnchanged sp1 sp2 ∧ StackStep sp1 sp2 16 ∧
        (let oiL' := oiL - eff; let oiS' := oiS - eff
         (do
           SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
           storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
           storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
           storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
           storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
           jp) sp2 = .ok () sPost) := by
      rcases ite_sol_cases hRun with hLT | hNoLT
      · rcases (bind_ok_iff ..).mp hLT with ⟨d1, sa, hD1, hLT⟩
        have ⟨_, hAccD1, hStD1⟩ := deriveAdlU64_spec _ _ d1 sp1 sa (hSp1.mono (by decide)) hD1
        rcases (bind_ok_iff ..).mp hLT with ⟨d2, sb, hD2, hLT⟩
        have ⟨_, hAccD2, hStD2⟩ := deriveAdlU64_spec _ _ d2 sa sb ((hStD1.room_after (need := 184) hSp1).mono (by decide)) hD2
        rcases ite_sol_cases hLT with hSnap | hKeep
        · exact ⟨_, sb, hAccD1.trans hAccD2, hStD1.trans hStD2, hSnap⟩
        · exact ⟨_, sb, hAccD1.trans hAccD2, hStD1.trans hStD2, hKeep⟩
      · exact ⟨_, sp1, AccMemUnchanged.refl sp1, StackStep.refl sp1 16, hNoLT⟩
    rcases hEff with ⟨eff, sp2, hAcc2, hSt2, hStores⟩
    have hSp2 := hSt2.room_after (need := 176) hSp1
    have ⟨_, hStores⟩ := bind_require_ok hStores
    rcases (bind_ok_iff ..).mp hStores with ⟨_, sW1, hW1, hStores⟩; rw [storeU64_ok_iff] at hW1; subst sW1
    rcases (bind_ok_iff ..).mp hStores with ⟨_, sW2, hW2, hStores⟩; rw [storeU64_ok_iff] at hW2; subst sW2
    rcases (bind_ok_iff ..).mp hStores with ⟨_, sW3, hW3, hStores⟩; rw [storeU64_ok_iff] at hW3; subst sW3
    rcases (bind_ok_iff ..).mp hStores with ⟨_, sW4, hW4, hStores⟩; rw [storeU64_ok_iff] at hW4; subst sW4
    rcases (bind_ok_iff ..).mp hStores with ⟨aL', sA1, hAd1, hStores⟩
    have hSpW4 : StackRoom ((((sp2.writeU64 (mData + MktOff.oiLong) (oiL - eff)).writeU64 (mData + MktOff.oiShort) (oiS - eff)).writeU64 (mData + MktOff.rawBasisLong) rL').writeU64 (mData + MktOff.rawBasisShort) rS') 176 :=
      ⟨by simp [writeU64_stackSp]; exact hSp2.1, by simp [writeU64_stackSp]; exact hSp2.2⟩
    have ⟨_, hAccA1, hStA1⟩ := deriveAdlU64_spec _ _ aL' _ sA1 (hSpW4.mono (by decide)) hAd1
    rcases (bind_ok_iff ..).mp hStores with ⟨_, sW5, hW5, hStores⟩; rw [storeU64_ok_iff] at hW5; subst sW5
    rcases (bind_ok_iff ..).mp hStores with ⟨aS', sA2, hAd2, hStores⟩
    have hSpA2 := hStA1.room_after (need := 168) hSpW4
    have hSpA2_8 : StackRoom sA1 8 := hSpA2.mono (by decide)
    have ⟨_, hAccA2, hStA2⟩ := deriveAdlU64_spec _ _ aS' _ sA2 ⟨by simp [writeU64_stackSp]; exact hSpA2_8.1, by simp [writeU64_stackSp]; exact hSpA2_8.2⟩ hAd2
    rcases (bind_ok_iff ..).mp hStores with ⟨_, sBr, hW6, hJp⟩; rw [storeU64_ok_iff] at hW6; subst sBr
    have hM48 : memEqOutside (sA2.writeU64 (mData + MktOff.adlShort) aS').mem sFee.mem (MemStackOr fun x => inSpan (mData + MktOff.oiLong) 48 x) := fun x hx => by
      have hNW : ∀ {o : UInt64}, 208 ≤ o.toNat → o.toNat + 8 ≤ 256 → (mData + o).toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan (mData + o) 8 x := fun {o} h1 h2 =>
        ⟨(hmV.off_noWrap (by have : MktOff.size.toNat = 464 := rfl; omega) (by decide)).2.1, fun hin => hx (Or.inr (h48sub h1 h2 x hin))⟩
      rw [mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
          hAccA2 x (fun h => hx (Or.inl h)),
          mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
          hAccA1 x (fun h => hx (Or.inl h)),
          mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
          mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
          mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
          mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
          hAcc2 x (fun h => hx (Or.inl h)), hAccP x (fun h => hx (Or.inl h))]
    have hStBr : StackRoom (sA2.writeU64 (mData + MktOff.adlShort) aS') 96 := by
      have hBnd := hStA2.room_after (need := 96) ⟨by simp [writeU64_stackSp]; have := hSpA2.1; omega, by simp [writeU64_stackSp]; have := hSpA2.2; omega⟩
      exact ⟨by simp [writeU64_stackSp] at hBnd ⊢; exact hBnd.1, by simp [writeU64_stackSp] at hBnd ⊢; exact hBnd.2⟩
    have hNonBkt : SvmKernelPres dData mData [fData] sFee (sA2.writeU64 (mData + MktOff.adlShort) aS') :=
      nonBucket_mkt_pres_rel hdV hmV hDM (fun _ hf => by cases List.mem_singleton.mp hf; exact ⟨hfV, hMF⟩) hM48
        (fun x h => hmV.inSpan_sub (off := MktOff.oiLong) (w := 48) (by decide) h)
        (fun _ hx h => spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h)
        (fun _ hx h => spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h)
        (fun _ hx h => spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h)
        (fun _ hx h => spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h)
        (fun _ hx h => spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h)
    exact ⟨sA2.writeU64 (mData + MktOff.adlShort) aS', fun hz => skp_toMktStep hNonBkt mktK mid (fun _ hf => by cases List.mem_singleton.mp hf; exact hz),
      hStBr, hM48, hHdrOf48 hM48, hJp⟩

private theorem loadOptU8_pure (p l o : UInt64) : PureM (Program.loadOptU8 p l o) := fun _ _ _ h => by
  unfold Program.loadOptU8 at h; split at h; exact PureM.loadU8 _ _ _ _ _ h; cases h; rfl

private theorem loadOptU64_pure (p l o : UInt64) : PureM (Program.loadOptU64 p l o) := fun _ _ _ h => by
  unfold Program.loadOptU64 at h; split at h; exact PureM.loadU64 _ _ _ _ _ h; cases h; rfl

private theorem op12_mode1_finish
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPreFee sFee sBr sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hSideAny : ∃ ks, ChainAllMktsSideRawSumInv df (commitTx c metas signers sPost) ks)
    (hCoh' : ChainAllPflLegCoherent df (commitTx c metas signers sPost))
    {h0 : 0 < metas.length} {h1 : 1 < metas.length} {h2 : 2 < metas.length}
    {h3 : 3 < metas.length} {h5 : 5 < metas.length} {h7m : 7 < metas.length}
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7m)).isDup = false)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hWrt1 : metaIsWritable metas (metas[1]'h1).key = true)
    (hWrt2 : metaIsWritable metas (metas[2]'h2).key = true)
    (hWrt7 : metaIsWritable metas (metas[7]'h7m).key = true)
    {dPre mPre fPre lPre : ChainAcct}
    (hDGet : c.accts (metas[0]'h0).key = some dPre) (hLiveD : isLiveDexAcct df.percProgId dPre)
    (hMGet : c.accts (metas[1]'h1).key = some mPre) (hLiveM : isLiveMktAcct df.percProgId mPre)
    (hPGet : c.accts (metas[2]'h2).key = some fPre) (hLiveP : isLivePflAcct df.percProgId fPre)
    (hLGet : c.accts (metas[7]'h7m).key = some lPre) (hLiveL : isLivePflAcct df.percProgId lPre)
    (hDexM : acctMktDex mPre = (metas[0]'h0).key)
    (hDexP : acctPflDex fPre = (metas[0]'h0).key)
    (hDexL : acctPflDex lPre = (metas[0]'h0).key)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDisjDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hDisjDP : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hDisjMP : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    {slotIdx rawClose curSlot liqFee : UInt64} (hIdx : slotIdx.toNat < 8)
    (hPreOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x) →
      sPreFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hStepClk : (metas[0]'h0).key = df.dexKey →
      SvmMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (metas[1]'h1).key
        ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
        [AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)]
        (serializeTx c metas signers ix df.percProgId) sPreFee)
    (hFeeStep : (metas[0]'h0).key = df.dexKey →
      SvmMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (metas[1]'h1).key
        (sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
        [AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)] sPreFee sFee)
    (hFeeOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x ∨
         (liqFee > 0 ∧ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∨
           inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∨
           inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∨
           inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x))) →
      sFee.mem x = sPreFee.mem x)
    (hFeePre : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x ∨
         (liqFee > 0 ∧ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∨
           inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∨
           inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∨
           inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x))) →
      sFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hFeeHdrPre : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) 4 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.nextMarketId) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) 4 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.dex) 32 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + 0) 4 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.dex) 32 x →
      sFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hFeeSt01 : sFee.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) = STATUS_ACTIVE ∨
      sFee.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) = STATUS_WINDDOWN)
    (hMidFee : sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) =
      (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
    (hMidPreFee : sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) =
      (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
    (hFeeSlot' : (metas[0]'h0).key = df.dexKey →
      sFee.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.active) ≠ 0 ∧
      readPubkey sFee (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.market) = (metas[1]'h1).key ∧
      sFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.marketId) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
    (hFeeSpl : liqFee > 0 →
      (c.acctOrEmpty (metas[5]'h5).key).owner = splTokenProgId ∧ (c.acctOrEmpty (metas[3]'h3).key).owner = splTokenProgId ∧
      (c.acctOrEmpty (metas[5]'h5).key).data.size = 165 ∧ (c.acctOrEmpty (metas[3]'h3).key).data.size = 165)
    (hDFzPre : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_DEX ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.nextMarketId) = acctDexNextMarketId dPre)
    (hMFzPre : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) = MAGIC_MARKET ∧
      readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.dex) = (metas[0]'h0).key)
    (hPFzPre : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + 0) = MAGIC_PORTFOLIO ∧
      readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.dex) = (metas[0]'h0).key)
    (hStepBr : (metas[0]'h0).key = df.dexKey → SvmMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (metas[1]'h1).key
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
      [AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2),
       AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)] sFee sBr)
    (hBrRoom : StackRoom sBr 128)
    (hBrOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size x) →
      sBr.mem x = sFee.mem x)
    (hBrHdr : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) 4 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.nextMarketId) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) 4 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.dex) 32 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) 1 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + 0) 4 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.dex) 32 x →
      sBr.mem x = sFee.mem x)
    (hTail : (do
      Program.debitLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx rawClose curSlot
      Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx) sBr = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key
  let k3 := (metas[3]'h3).key; let k5 := (metas[5]'h5).key; let k7 := (metas[7]'h7m).key
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  let lData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 7)
  have hDOwn := hLiveD.1; have hDSz := hLiveD.2.1; have hMOwn := hLiveM.1; have hMSz := hLiveM.2.1
  have hPOwn := hLiveP.1; have hPSz := hLiveP.2.1; have hLOwn := hLiveL.1
  have hSz0 : (c.acctOrEmpty k0).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; rfl
  have hSz1 : (c.acctOrEmpty k1).data.size = 464 := by unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; rfl
  have hSz2 : (c.acctOrEmpty k2).data.size = 976 := by unfold Chain.acctOrEmpty; rw [hPGet, hPSz]; rfl
  have hdLo : ACC_MEM_LO.toNat ≤ dData.toNat := by
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
    have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
    dsimp only [dData, specs]; rw [hDP0]; have := hI0.1; omega
  have hmLo : ACC_MEM_LO.toNat ≤ mData.toNat := by
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
    dsimp only [mData, specs]; rw [hDP1]; have := hI1.1; omega
  have hfLo : ACC_MEM_LO.toNat ≤ fData.toNat := by
    have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
    have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; omega)
    dsimp only [fData, specs]; rw [hDP2]; have := hI2.1; omega
  have hlLo : ACC_MEM_LO.toNat ≤ lData.toNat := by
    have hI7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7m hnd7
    have hDP7 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by have := hI7.2.1; omega)
    dsimp only [lData, specs]; rw [hDP7]; have := hI7.1; omega
  have hlV : PflPtrValid lData := txSlot_spanValid df.percProgId hB h7m hnd7 hLGet (sz := PflOff.size) hLiveL.2.1
  have hLpV := legPtrAt_spanValid hfV hIdx
  have hSplSz : liqFee > 0 → (c.acctOrEmpty k5).data.size = 165 ∧ (c.acctOrEmpty k3).data.size = 165 := fun hF =>
    ⟨(hFeeSpl hF).2.2.1, (hFeeSpl hF).2.2.2⟩
  have hModKeepSpl : ∀ {k a}, (k = k5 ∨ k = k3) → liqFee > 0 → c.accts k = some a → a.owner = df.percProgId → False := fun h53 hF hA hO => by
    rcases h53 with rfl | rfl
    · have ⟨a0, hA0, hO0⟩ := not_none_of_acctOrEmpty_owner_spl (hFeeSpl hF).1; rw [hA0] at hA; cases hA; exact df.percProgNeSpl (hO.symm.trans hO0)
    · have ⟨a0, hA0, hO0⟩ := not_none_of_acctOrEmpty_owner_spl (hFeeSpl hF).2.1; rw [hA0] at hA; cases hA; exact df.percProgNeSpl (hO.symm.trans hO0)
  have hAgreePre012 : (∀ x, inSpan dData DexOff.size x → sPre.mem x = sPre.mem x) ∧
      (∀ x, inSpan mData MktOff.size x → sPre.mem x = sPre.mem x) ∧
      (∀ x, inSpan fData PflOff.size x → sPre.mem x = sPre.mem x) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rcases (bind_ok_iff ..).mp hTail with ⟨_, sDeb, hDeb, hFr⟩
  have hDebSpec := kernel_debitLegRaw_spec mData fData slotIdx rawClose curSlot sBr sDeb hmV hfV hIdx hDisjMP (hBrRoom.mono (by decide)) hDeb
  have hDebMem := hDebSpec.1; have hDebActEq := hDebSpec.2.2.2.2.2.2.1; clear hDebSpec
  have ⟨hFrMem, _, _, _⟩ := kernel_freeLegIfEmpty_spec fData slotIdx sDeb sPost hfV hIdx hFr
  have hDisjDL := txSlot_disj_data_any df.percProgId hB h0 h7m (by decide) hnd0 hnd7 (li := DexOff.size) (lj := PflOff.size) (by rw [hSz0]; decide) (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide)
  have hDisjML := txSlot_disj_data_any df.percProgId hB h1 h7m (by decide) hnd1 hnd7 (li := MktOff.size) (lj := PflOff.size) (by rw [hSz1]; decide) (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide)
  have hDisjFL := txSlot_disj_data_any df.percProgId hB h2 h7m (by decide) hnd2 hnd7 (li := PflOff.size) (lj := PflOff.size) (by rw [hSz2]; decide) (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide)
  have hDisjLR := legRaw_hdr_disj hdV hmV hfV hIdx hDisjDM hDisjDP hDisjMP
  have hPostBrOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x) → sPost.mem x = sBr.mem x := fun x hx hNo => by
    have hSep := stack_le_accLo
    have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
    rw [hFrMem x (fun h => hNo (Or.inr (legPtrAt_inSpan_pfl hfV hIdx h))),
        hDebMem x (fun hr => hr.elim hNSt fun h => h.elim (fun hm' => hNo (Or.inl (hmV.inSpan_sub (by decide) hm')))
          fun hsy => hNo (Or.inr ((syncLegFootprint_sub_pflMut hfV hIdx hsy).subset_pfl hfV)))]
  have hPostOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x ∨ inSpan lData PflOff.size x ∨
         (liqFee > 0 ∧ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) 65 x ∨
           inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) 8 x ∨
           inSpan (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset) 8 x ∨
           inSpan (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset) 8 x))) →
      sPost.mem x = sPre.mem x := fun x hx hNo =>
    (hPostBrOut x hx (fun h => hNo (h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl)))).trans
      ((hBrOut x hx (fun h => hNo (h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl))))).trans
        (hFeePre x hx (fun h => hNo (h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)))))))
  have hBrF_eq : ∀ x, inSpan fData PflOff.size x → sBr.mem x = sFee.mem x := fun x hxf =>
    hBrOut x (Nat.le_trans hfLo hxf.1) fun h => h.elim (spansDisjoint_elim' hDisjDP · hxf) fun h =>
      h.elim (spansDisjoint_elim' hDisjMP · hxf) (spansDisjoint_elim' hDisjFL hxf)
  have hPostDFz : sPost.readU32 (dData + 0) = MAGIC_DEX ∧ sPost.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId dPre := by
    have h0E : ∀ x, inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
      (hPostBrOut x (hx.elim (fun h => Nat.le_trans hdLo (hdV.inSpan_sub (by decide) h).1) (fun h => Nat.le_trans hdLo (hdV.inSpan_sub (by decide) h).1))
        (fun h => h.elim (fun hm' => spansDisjoint_elim' hDisjDM (hx.elim (hdV.inSpan_sub (by decide)) (hdV.inSpan_sub (by decide))) hm')
          (fun hf' => spansDisjoint_elim' hDisjDP (hx.elim (hdV.inSpan_sub (by decide)) (hdV.inSpan_sub (by decide))) hf'))).trans
        ((hBrHdr x (hx.elim Or.inl (Or.inr ∘ Or.inl))).trans (hFeeHdrPre x (hx.elim Or.inl (Or.inr ∘ Or.inl))))
    exact ⟨(readU32_eq_of_memEqRange (hdV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx => h0E x (Or.inl hx)).trans hDFzPre.1,
      (readU64_eq_of_memEqRange (hdV.off_noWrap (off := DexOff.nextMarketId) (w := 8) (by decide) (by decide)).2.1 fun x hx => h0E x (Or.inr hx)).trans hDFzPre.2⟩
  have hPostHdr012 : ∀ x, inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x ∨ inSpan (mData + MktOff.marketId) 8 x ∨
      inSpan (mData + MktOff.status) 1 x ∨ inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x →
      sPost.mem x = sFee.mem x := fun x hx => by
    have hSep := stack_le_accLo
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      rcases hx with h | h | h | h | h | h
      · exact Nat.le_trans hmLo (hmV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hmLo (hmV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hmLo (hmV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hmLo (hmV.inSpan_sub (w := 1) (by decide) h).1
      · exact Nat.le_trans hfLo (hfV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hfLo (hfV.inSpan_sub (by decide) h).1
    have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
    have hNFr : ¬ inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x := fun hin => by
      have hxf := legPtrAt_inSpan_pfl hfV hIdx hin
      rcases hx with h | h | h | h | h | h
      · exact spansDisjoint_elim' hDisjMP (hmV.inSpan_sub (by decide) h) hxf
      · exact spansDisjoint_elim' hDisjMP (hmV.inSpan_sub (by decide) h) hxf
      · exact spansDisjoint_elim' hDisjMP (hmV.inSpan_sub (by decide) h) hxf
      · exact spansDisjoint_elim' hDisjMP (hmV.inSpan_sub (w := 1) (by decide) h) hxf
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hIdx) hin ((hdrValid_of_pfl hfV).inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hIdx) hin ((hdrValid_of_pfl hfV).inSpan_sub (by decide) h)
    have hNDb : ¬ MemStackOr (LegRawFootprint mData fData slotIdx) x := fun hr => hr.elim hNSt fun lr => by
      rcases hx with h | h | h | h | h | h
      · exact hDisjLR.2.1 x (Or.inl h) lr
      · exact hDisjLR.2.1 x (Or.inr (Or.inl h)) lr
      · exact hDisjLR.2.1 x (Or.inr (Or.inr (Or.inl h))) lr
      · exact hDisjLR.2.1 x (Or.inr (Or.inr (Or.inr h))) lr
      · exact hDisjLR.2.2 x (Or.inl h) lr
      · exact hDisjLR.2.2 x (Or.inr h) lr
    rw [hFrMem x hNFr, hDebMem x hNDb]
    rcases hx with h | h | h | h | h | h
    · exact hBrHdr x (Or.inr (Or.inr (Or.inl h)))
    · exact hBrHdr x (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact hBrHdr x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact hBrHdr x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact hBrF_eq x (hfV.inSpan_sub (by decide) h)
    · exact hBrF_eq x (hfV.inSpan_sub (by decide) h)
  have hPostMFz : sPost.readU32 (mData + 0) = MAGIC_MARKET ∧ readPubkey sPost (mData + MktOff.dex) = k0 :=
    ⟨(readU32_eq_of_memEqRange (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx =>
      (hPostHdr012 x (Or.inl hx)).trans (hFeeHdrPre x (Or.inr (Or.inr (Or.inl hx))))).trans hMFzPre.1,
     (readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx =>
      (hPostHdr012 x (Or.inr (Or.inl hx))).trans (hFeeHdrPre x (Or.inr (Or.inr (Or.inr (Or.inl hx)))))).trans hMFzPre.2⟩
  have hPostPFz : sPost.readU32 (fData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPost (fData + PflOff.dex) = k0 :=
    ⟨(readU32_eq_of_memEqRange (hfV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx =>
      (hPostHdr012 x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))).trans (hFeeHdrPre x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))))).trans hPFzPre.1,
     (readPubkey_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx =>
      (hPostHdr012 x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))).trans (hFeeHdrPre x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))))).trans hPFzPre.2⟩
  have hPostLFz : sPost.readU32 (lData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPost (lData + PflOff.dex) = k0 := by
    have h7P : ∀ x, inSpan (lData + 0) 4 x ∨ inSpan (lData + PflOff.dex) 32 x → sPost.mem x = sFee.mem x := fun x hx =>
      (hPostBrOut x (hx.elim (fun h => Nat.le_trans hlLo (hlV.inSpan_sub (by decide) h).1) (fun h => Nat.le_trans hlLo (hlV.inSpan_sub (by decide) h).1))
        (hx.elim (fun h => fun hm => hm.elim (spansDisjoint_elim' hDisjML · (hlV.inSpan_sub (by decide) h)) (spansDisjoint_elim' hDisjFL · (hlV.inSpan_sub (by decide) h)))
          (fun h => fun hm => hm.elim (spansDisjoint_elim' hDisjML · (hlV.inSpan_sub (by decide) h)) (spansDisjoint_elim' hDisjFL · (hlV.inSpan_sub (by decide) h))))).trans
        (hBrHdr x (hx.elim (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)))
    have hFee7 : ∀ x, inSpan lData PflOff.size x → sFee.mem x = sPre.mem x := fun x hxl =>
      hFeePre x (Nat.le_trans hlLo hxl.1) fun hr => by
        have hIn7 := slot_inSlotFull_of_span (progId := df.percProgId) hB h7m hnd7 (off := 0) (w := PflOff.size)
          (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) (by dsimp only [lData, specs] at hxl; rwa [u64_add_0])
        rcases hr with h | h | h | ⟨hF, h | h | h | h⟩
        · exact spansDisjoint_elim' hDisjDL h hxl
        · exact spansDisjoint_elim' hDisjML h hxl
        · exact spansDisjoint_elim' hDisjFL h hxl
        · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h5 h7m (by decide) hnd5 hnd7 hIn7
            (slot_inSlotFull_of_span (progId := df.percProgId) hB h5 hnd5 (off := 64) (w := 65) (by rw [(hSplSz hF).1]; decide) h)
        · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h3 h7m (by decide) hnd3 hnd7 hIn7
            (slot_inSlotFull_of_span (progId := df.percProgId) hB h3 hnd3 (off := 64) (w := 8) (by rw [(hSplSz hF).2]; decide) h)
        · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h5 h7m (by decide) hnd5 hnd7 hIn7 (lamports_inSlotFull (serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5).2.1 h)
        · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h3 h7m (by decide) hnd3 hnd7 hIn7 (lamports_inSlotFull (serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3).2.1 h)
    have hL0 : sPre.readU32 (lData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPre (lData + PflOff.dex) = k0 :=
      ⟨(serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h7m hnd7 hLGet 0 (by rw [hLiveL.2.1]; decide)).trans hLiveL.2.2,
        by dsimp only [k0]; rw [← hDexL]; unfold acctPflDex; exact serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h7m hnd7 hLGet PflOff.dex (by rw [hLiveL.2.1]; decide)⟩
    exact ⟨(readU32_eq_of_memEqRange (hlV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx =>
        (h7P x (Or.inl hx)).trans (hFee7 x (hlV.inSpan_sub (by decide) hx))).trans hL0.1,
      (readPubkey_eq_of_memEqRange (hlV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx =>
        (h7P x (Or.inr hx)).trans (hFee7 x (hlV.inSpan_sub (by decide) hx))).trans hL0.2⟩
  have hDirtyMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), (specs[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        (fun k => k = k0 ∨ k = k1 ∨ k = k2 ∨ k = k7 ∨ (liqFee > 0 ∧ (k = k5 ∨ k = k3))) (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO specs i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo =>
    hPostOut x hx fun hr => by
      rcases hr with h | h | h | h | ⟨hF, h | h | h | h⟩
      · exact hNo 0 h0 hnd0 (Or.inl rfl) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := 0) (w := DexOff.size) (by rw [hSz0]; decide) (by dsimp only [dData, specs] at h; rwa [u64_add_0]))
      · exact hNo 1 h1 hnd1 (Or.inr (Or.inl rfl)) (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := 0) (w := MktOff.size) (by rw [hSz1]; decide) (by dsimp only [mData, specs] at h; rwa [u64_add_0]))
      · exact hNo 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl))) (slot_inSlotFull_of_span (progId := df.percProgId) hB h2 hnd2 (off := 0) (w := PflOff.size) (by rw [hSz2]; decide) (by dsimp only [fData, specs] at h; rwa [u64_add_0]))
      · exact hNo 7 h7m hnd7 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (slot_inSlotFull_of_span (progId := df.percProgId) hB h7m hnd7 (off := 0) (w := PflOff.size) (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) (by dsimp only [lData, specs] at h; rwa [u64_add_0]))
      · exact hNo 5 h5 hnd5 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inl rfl⟩)))) (slot_inSlotFull_of_span (progId := df.percProgId) hB h5 hnd5 (off := 64) (w := 65) (by rw [(hSplSz hF).1]; decide) h)
      · exact hNo 3 h3 hnd3 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inr rfl⟩)))) (slot_inSlotFull_of_span (progId := df.percProgId) hB h3 hnd3 (off := 64) (w := 8) (by rw [(hSplSz hF).2]; decide) h)
      · exact hNo 5 h5 hnd5 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inl rfl⟩)))) (lamports_inSlotFull (serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5).2.1 h)
      · exact hNo 3 h3 hnd3 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inr rfl⟩)))) (lamports_inSlotFull (serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3).2.1 h)
  have hHdr0127 : ∀ (j : Nat) (hj : j < metas.length) (hnd : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 7 ∨ (liqFee > 0 ∧ (j = 5 ∨ j = 3)) →
      ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = sPre.mem x := fun j hj hnd _ x hx => by
    obtain ⟨hLo, hInF, hSelfD, hSelfL⟩ := txSlot_hdr_disj_own (progId := df.percProgId) hB hj hnd hx
    have hNotD : ∀ {i} (hi : i < metas.length) (hndI : (specs[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) {off w : UInt64},
        off.toNat + w.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs i) + off) w x := fun {i} hi hndI {off w} hfit hin =>
      if e : i = j then by subst e; exact hSelfD hfit hin
      else inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj hi (fun e' => e e'.symm) hnd hndI
        (slot_inSlotFull_of_span (progId := df.percProgId) hB hi hndI hfit hin) hInF
    have hNotL : ∀ {i} (hi : i < metas.length) (hne : i ≠ j) (hndI : (specs[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false),
        ¬ inSpan (accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) 8 x := fun hi hne hndI hin =>
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj hi (fun e => hne e.symm) hnd hndI
        (lamports_inSlotFull (serializeTx_slot_info c metas signers ix df.percProgId hB hi hndI).2.1 hin) hInF
    refine hPostOut x hLo fun hr => ?_
    rcases hr with h | h | h | h | ⟨hF, h | h | h | h⟩
    · exact hNotD h0 hnd0 (off := 0) (w := DexOff.size) (by rw [hSz0]; decide) (by dsimp only [dData, specs] at h; rwa [u64_add_0])
    · exact hNotD h1 hnd1 (off := 0) (w := MktOff.size) (by rw [hSz1]; decide) (by dsimp only [mData, specs] at h; rwa [u64_add_0])
    · exact hNotD h2 hnd2 (off := 0) (w := PflOff.size) (by rw [hSz2]; decide) (by dsimp only [fData, specs] at h; rwa [u64_add_0])
    · exact hNotD h7m hnd7 (off := 0) (w := PflOff.size) (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) (by dsimp only [lData, specs] at h; rwa [u64_add_0])
    · exact hNotD h5 hnd5 (by rw [(hSplSz hF).1]; decide) h
    · exact hNotD h3 hnd3 (by rw [(hSplSz hF).2]; decide) h
    · exact if e5 : 5 = j then by subst e5; exact hSelfL h else hNotL h5 e5 hnd5 h
    · exact if e3 : 3 = j then by subst e3; exact hSelfL h else hNotL h3 e3 hnd3 h
  obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, hmPByte, _, hmPU32, _, hmPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k1 mPre hB hMGet 1 h1 rfl hnd1 hWrt1 (fun x hx => hHdr0127 1 h1 hnd1 (Or.inr (Or.inl rfl)) x (Or.inl hx)) (fun x hx => hHdr0127 1 h1 hnd1 (Or.inr (Or.inl rfl)) x (Or.inr hx))
  by_cases hk0df : k0 = df.dexKey
  · have hNe27 : k2 ≠ k7 := txAccSpecs_nonDup_key_ne c metas signers h2 h7m (by decide) hnd2 hnd7
    have hInAct : inSpan fData PflOff.size (Program.legPtrAt fData slotIdx + LegOff.active) :=
      legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide) legSlot_in1)
    have hInActL : inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride (Program.legPtrAt fData slotIdx + LegOff.active) :=
      hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide) legSlot_in1
    have hStepFull : SvmMktStep dData mData k1 (sPre.readU64 (mData + MktOff.marketId)) [fData, lData] sPre sPost := by
      have hSClk2 := sms_of_one_accDisj (hStepClk hk0df) (R := fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x)
        hlV hlLo hPreOut
        (fun x hxl hr => by rcases hr with h | h | h; exact spansDisjoint_elim' hDisjDL h hxl; exact spansDisjoint_elim' hDisjML h hxl; exact spansDisjoint_elim' hDisjFL h hxl)
        (fun j hj hz => by
          have hFee7 : ∀ x, inSpan lData PflOff.size x → sPre.mem x = sPre.mem x := fun _ _ => rfl
          exact (svm_pfl_pre_bridge hB h7m hnd7 hLGet hLiveL.2.1 hFee7).2.2.2.2.1 (hInv.2.2.2.2.1 k7 lPre hLGet hLiveL (hDexL.trans hk0df)).2.1 j hj hz)
      have hSFee2 := sms_of_one_accDisj (hFeeStep hk0df)
        (R := fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x ∨
          (liqFee > 0 ∧ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) 65 x ∨
            inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) 8 x ∨
            inSpan (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset) 8 x ∨
            inSpan (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset) 8 x)))
        hlV hlLo hFeeOut
        (fun x hxl hr => by
          have hIn7 := slot_inSlotFull_of_span (progId := df.percProgId) hB h7m hnd7 (off := 0) (w := PflOff.size)
            (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) (by dsimp only [lData, specs] at hxl; rwa [u64_add_0])
          rcases hr with h | h | h | ⟨hF, h | h | h | h⟩
          · exact spansDisjoint_elim' hDisjDL h hxl
          · exact spansDisjoint_elim' hDisjML h hxl
          · exact spansDisjoint_elim' hDisjFL h hxl
          · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h5 h7m (by decide) hnd5 hnd7 hIn7
              (slot_inSlotFull_of_span (progId := df.percProgId) hB h5 hnd5 (off := 64) (w := 65) (by rw [(hSplSz hF).1]; decide) h)
          · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h3 h7m (by decide) hnd3 hnd7 hIn7
              (slot_inSlotFull_of_span (progId := df.percProgId) hB h3 hnd3 (off := 64) (w := 8) (by rw [(hSplSz hF).2]; decide) h)
          · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h5 h7m (by decide) hnd5 hnd7 hIn7 (lamports_inSlotFull (serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5).2.1 h)
          · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h3 h7m (by decide) hnd3 hnd7 hIn7 (lamports_inSlotFull (serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3).2.1 h))
        (hSClk2.zClean _ (by simp))
      have hSBr2 : SvmMktStep dData mData k1 (sPre.readU64 (mData + MktOff.marketId)) [fData, lData] sPreFee sBr := by
        rw [hMidPreFee] at hSFee2; rw [hMidFee] at hStepBr; exact hSFee2.trans (hStepBr hk0df)
      have hActBr : sBr.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 := by
        have hEq : sBr.mem (Program.legPtrAt fData slotIdx + LegOff.active) = sFee.mem (Program.legPtrAt fData slotIdx + LegOff.active) := hBrF_eq _ hInAct
        change sBr.mem _ ≠ 0; rw [hEq]; exact (hFeeSlot' hk0df).1
      have hSlotBr : readPubkey sBr (Program.legPtrAt fData slotIdx + LegOff.market) = k1 ∧
          sBr.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = sBr.readU64 (mData + MktOff.marketId) := by
        have hMidBr : sBr.readU64 (mData + MktOff.marketId) = sFee.readU64 (mData + MktOff.marketId) :=
          readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
            fun x hx => hBrHdr x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
        exact ⟨(readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
            fun x hx => hBrF_eq x (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (off := LegOff.market) (w := 32) (by decide) hx))).trans (hFeeSlot' hk0df).2.1,
          (readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.marketId) (w := 8) (by decide) (by decide)).2.1
            fun x hx => hBrF_eq x (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (off := LegOff.marketId) (w := 8) (by decide) hx))).trans ((hFeeSlot' hk0df).2.2.trans hMidBr.symm)⟩
      have hSDeb := debitL_two k1 (sBr.readU64 (mData + MktOff.marketId)) hdV hmV hfV hlV hIdx hDisjDM hDisjDP hDisjMP hDisjML hDisjFL
        (hBrRoom.mono (by decide)) (hSBr2.zClean fData (by simp)) (hSBr2.zClean lData (by simp)) hActBr hSlotBr hDeb
      have hActDeb : sDeb.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 := by
        rw [hDebActEq]; exact hActBr
      have hSlotDeb : sDeb.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 →
          readPubkey sDeb (Program.legPtrAt fData slotIdx + LegOff.market) = k1 := fun h =>
        ((hSDeb.1).slot_id_of_act (by dsimp only [fData, specs]; simp) hIdx h hSlotBr).1
      have hSFr := freeL_two k1 (sBr.readU64 (mData + MktOff.marketId)) hdV hmV hfV hlV hIdx hDisjDM hDisjDP hDisjMP hDisjFL
        (hSDeb.1.zClean fData (by dsimp only [fData, specs]; simp)) (hSDeb.1.zClean lData (by simp)) hSlotDeb hFr
      have hE1 := (readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
        fun x hx => hBrHdr x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))).trans hMidFee
      have hSDeb1 := hSDeb.1; have hSFr1 := hSFr.1; rw [hE1] at hSDeb1 hSFr1
      exact hSClk2.trans (hSBr2.trans (hSDeb1.trans hSFr1))
    have hClean : ∀ k a, k ≠ df.dexKey → k ≠ k1 → k ≠ k2 → k ≠ k7 →
        (c.accts k = some a → a.owner = df.percProgId → (commitTx c metas signers sPost).accts k = some a) ∧
        ((commitTx c metas signers sPost).accts k = some a → a.owner = df.percProgId → (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO) → c.accts k = some a) := by
      have hCleanRaw := dirty_mem_clean_pair_noMag hB (fun k => k = k0 ∨ k = k1 ∨ k = k2 ∨ k = k7 ∨ (liqFee > 0 ∧ (k = k5 ∨ k = k3))) hDirtyMem
      intro k a hk0 hk1 hk2 hk7
      by_cases h53 : liqFee > 0 ∧ (k = k5 ∨ k = k3)
      · refine ⟨fun hA hO => absurd hO (fun ho => hModKeepSpl h53.2 h53.1 hA ho), fun hPost hO _ => ?_⟩
        exfalso
        rcases h53 with ⟨hF, rfl | rfl⟩
        · exact spl_slot_owner_preserved hB h5 hnd5 (hFeeSpl hF).1 (fun x hx => hHdr0127 5 h5 hnd5 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inl rfl⟩)))) x hx) a hPost hO
        · exact spl_slot_owner_preserved hB h3 hnd3 (hFeeSpl hF).2.1 (fun x hx => hHdr0127 3 h3 hnd3 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inr rfl⟩)))) x hx) a hPost hO
      · exact hCleanRaw k a (by rintro (rfl | rfl | rfl | rfl | h); exact hk0 hk0df; exact hk1 rfl; exact hk2 rfl; exact hk7 rfl; exact h53 h)
    refine commitTx_svmMultiMkt_dexLifecycleInv hB hInv hGlob' hSideAny hCoh' h0 hnd0 hWrt0 hk0df (hk0df ▸ hDGet) hLiveD
      [(k1, 1)] (by simp)
      (fun mk jM hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact ⟨h1, by decide, hnd1, hWrt1, rfl, mPre, hMGet, hLiveM, hDexM.trans hk0df⟩)
      [(k2, 2), (k7, 7)] (by simp [hNe27])
      (fun pk jP hMem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h2, by decide, by simp, hnd2, hWrt2, rfl, fPre, hPGet, hLiveP, hDexP.trans hk0df⟩
        · exact ⟨h7m, by decide, by simp, hnd7, hWrt7, rfl, lPre, hLGet, hLiveL, hDexL.trans hk0df⟩)
      ⟨hAgreePre012.1, fun _ _ hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact hAgreePre012.2.1,
       fun _ _ hMem => by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hAgreePre012.2.2; exact fun _ _ => rfl⟩
      (fun j hj hjIn => hHdr0127 j hj
        (by rcases hjIn with rfl | hM | hP; exact hnd0; obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp hM; simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact hnd1
            obtain ⟨⟨_, _⟩, hp, rfl⟩ := List.mem_map.mp hP; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hnd2; exact hnd7)
        (by rcases hjIn with rfl | hM | hP; exact Or.inl rfl; obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp hM; simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact Or.inr (Or.inl rfl)
            obtain ⟨⟨_, _⟩, hp, rfl⟩ := List.mem_map.mp hP; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (SvmMktStep.embed (by simp) (by simp) (by dsimp only [mData, specs]; simp)
        (by dsimp only [mData, specs]; exact (readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
          fun x hx => (hPostHdr012 x (Or.inr (Or.inr (Or.inl hx)))).trans (hFeeHdrPre x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))) )
        (fun _ hM' hne _ => by simp only [List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hM'; exact absurd hM'.2 hne) hStepFull)
      hPostDFz (fun _ _ hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact ⟨hPostMFz.1, hPostMFz.2.trans hk0df⟩)
      (fun _ _ hMem => by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨hPostPFz.1, hPostPFz.2.trans hk0df⟩; exact ⟨hPostLFz.1, hPostLFz.2.trans hk0df⟩)
      (fun _ _ mPost' hMem hM' => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; rw [hmPost] at hM'; cases hM'
        have hS4 : (byteArrayRead mPost.data MktOff.status.toNat : UInt8) = sPost.readU8 (mData + MktOff.status) := hmPByte MktOff.status.toNat (by rw [hMSz]; decide)
        have hEqS : sPost.readU8 (mData + MktOff.status) = sFee.readU8 (mData + MktOff.status) :=
          hPostHdr012 (mData + MktOff.status) (Or.inr (Or.inr (Or.inr (Or.inl legSlot_in1))))
        change acctMktStatus mPost = _ ∨ _ ∨ _
        unfold acctMktStatus; rw [hS4, hEqS]; rcases hFeeSt01 with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
      (fun k a hkd hkm hkp => hClean k a hkd (by simp only [List.map_cons, List.map_nil, List.mem_singleton] at hkm; exact hkm)
        (fun h => hkp (by simp [h])) (fun h => hkp (by simp [h])))
  · obtain ⟨dPost, hdPost, hdPOwn, hdPSz, _, _, _, hdPU32, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
      sPost k0 dPre hB hDGet 0 h0 rfl hnd0 hWrt0 (fun x hx => hHdr0127 0 h0 hnd0 (Or.inl rfl) x (Or.inl hx)) (fun x hx => hHdr0127 0 h0 hnd0 (Or.inl rfl) x (Or.inr hx))
    obtain ⟨fPost, hfPost, hfPOwn, hfPSz, _, _, _, hfPU32, _, hfPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
      sPost k2 fPre hB hPGet 2 h2 rfl hnd2 hWrt2 (fun x hx => hHdr0127 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl))) x (Or.inl hx)) (fun x hx => hHdr0127 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl))) x (Or.inr hx))
    obtain ⟨lPost, hlPost, hlPOwn, hlPSz, _, _, _, hlPU32, _, hlPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
      sPost k7 lPre hB hLGet 7 h7m rfl hnd7 hWrt7 (fun x hx => hHdr0127 7 h7m hnd7 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) x (Or.inl hx)) (fun x hx => hHdr0127 7 h7m hnd7 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) x (Or.inr hx))
    have hLDPost : isLiveDexAcct df.percProgId dPost := ⟨hdPOwn.trans hDOwn, hdPSz.trans hDSz, by unfold acctMagic; rw [hdPU32 0 (by rw [hDSz]; decide)]; exact hPostDFz.1⟩
    have hLMPost : isLiveMktAcct df.percProgId mPost := ⟨hmPOwn.trans hMOwn, hmPSz.trans hMSz, by unfold acctMagic; rw [hmPU32 0 (by rw [hMSz]; decide)]; exact hPostMFz.1⟩
    have hLPPost : isLivePflAcct df.percProgId fPost := ⟨hfPOwn.trans hPOwn, hfPSz.trans hPSz, by unfold acctMagic; rw [hfPU32 0 (by rw [hPSz]; decide)]; exact hPostPFz.1⟩
    have hLLPost : isLivePflAcct df.percProgId lPost := ⟨hlPOwn.trans hLOwn, hlPSz.trans hLiveL.2.1, by unfold acctMagic; rw [hlPU32 0 (by rw [hLiveL.2.1]; decide)]; exact hPostLFz.1⟩
    have hMDxP : acctMktDex mPost = k0 := by unfold acctMktDex; rw [hmPPk MktOff.dex.toNat (by rw [hMSz]; decide)]; exact hPostMFz.2
    have hPDxP : acctPflDex fPost = k0 := by unfold acctPflDex; rw [hfPPk PflOff.dex.toNat (by rw [hPSz]; decide)]; exact hPostPFz.2
    have hLDxP : acctPflDex lPost = k0 := by unfold acctPflDex; rw [hlPPk PflOff.dex.toNat (by rw [hLiveL.2.1]; decide)]; exact hPostLFz.2
    have hNe1D : k1 ≠ df.dexKey := fun e => by obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e, hMGet] at hD0; cases hD0; exact isLiveMktAcct_not_dex hLiveM hLD0
    have hNe2D : k2 ≠ df.dexKey := fun e => by obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e, hPGet] at hD0; cases hD0; exact isLivePflAcct_not_dex hLiveP hLD0
    have hNe7D : k7 ≠ df.dexKey := fun e => by obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e, hLGet] at hD0; cases hD0; exact isLivePflAcct_not_dex hLiveL hLD0
    have hNe53D : ∀ {k}, (k = k5 ∨ k = k3) → liqFee > 0 → k ≠ df.dexKey := fun h53 hF e => by
      obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [e] at h53; exact hModKeepSpl h53 hF hD0 hLD0.1
    refine dexLifecycleInv_of_nonDf_dirty hB hInv hGlob'
      (fun k => k = k0 ∨ k = k1 ∨ k = k2 ∨ k = k7 ∨ (liqFee > 0 ∧ (k = k5 ∨ k = k3)))
      (fun k => liqFee > 0 ∧ (k = k5 ∨ k = k3))
      (fun x hx hD _ => hDirtyMem x hx hD) ?_ ?_ ?_
    · intro k a hMod hA
      rcases hMod with rfl | rfl | rfl | rfl | ⟨hF, h53⟩
      · rw [hDGet] at hA; cases hA; exact ⟨fun h => isLiveDexAcct_not_mkt hLiveD h.1, fun h => isLiveDexAcct_not_pfl hLiveD h.1, isLiveDexAcct_not_closed hLiveD, hk0df⟩
      · rw [hMGet] at hA; cases hA; exact ⟨fun h => hk0df (hDexM.symm.trans h.2), fun h => isLiveMktAcct_not_pfl hLiveM h.1, isLiveMktAcct_not_closed hLiveM, hNe1D⟩
      · rw [hPGet] at hA; cases hA; exact ⟨fun h => isLivePflAcct_not_mkt hLiveP h.1, fun h => hk0df (hDexP.symm.trans h.2), isLivePflAcct_not_closed hLiveP, hNe2D⟩
      · rw [hLGet] at hA; cases hA; exact ⟨fun h => isLivePflAcct_not_mkt hLiveL h.1, fun h => hk0df (hDexL.symm.trans h.2), isLivePflAcct_not_closed hLiveL, hNe7D⟩
      · rcases h53 with rfl | rfl
        · have ⟨a0, hA0, hO0⟩ := not_none_of_acctOrEmpty_owner_spl (hFeeSpl hF).1; rw [hA0] at hA; cases hA
          exact ⟨fun h => df.percProgNeSpl (h.1.1.symm.trans hO0), fun h => df.percProgNeSpl (h.1.1.symm.trans hO0),
            fun h => df.percProgNeSpl (h.1.symm.trans hO0), hNe53D (Or.inl rfl) hF⟩
        · have ⟨a0, hA0, hO0⟩ := not_none_of_acctOrEmpty_owner_spl (hFeeSpl hF).2.1; rw [hA0] at hA; cases hA
          exact ⟨fun h => df.percProgNeSpl (h.1.1.symm.trans hO0), fun h => df.percProgNeSpl (h.1.1.symm.trans hO0),
            fun h => df.percProgNeSpl (h.1.symm.trans hO0), hNe53D (Or.inr rfl) hF⟩
    · intro k a hMod hA hO _
      rcases hMod with rfl | rfl | rfl | rfl | ⟨hF, h53⟩
      · rw [hDGet] at hA; cases hA; exact ⟨dPost, hdPost, hLDPost.1, by rw [hLDPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLDPost (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLDPost (isLiveDexPflBool_eq_true_iff.mp h).1⟩
      · rw [hMGet] at hA; cases hA; exact ⟨mPost, hmPost, hLMPost.1, by rw [hLMPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => hk0df (hMDxP.symm.trans (isLiveDexMktBool_eq_true_iff.mp h).2),
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLMPost (isLiveDexPflBool_eq_true_iff.mp h).1⟩
      · rw [hPGet] at hA; cases hA; exact ⟨fPost, hfPost, hLPPost.1, by rw [hLPPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => isLivePflAcct_not_mkt hLPPost (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => hk0df (hPDxP.symm.trans (isLiveDexPflBool_eq_true_iff.mp h).2)⟩
      · rw [hLGet] at hA; cases hA; exact ⟨lPost, hlPost, hLLPost.1, by rw [hLLPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => isLivePflAcct_not_mkt hLLPost (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => hk0df (hLDxP.symm.trans (isLiveDexPflBool_eq_true_iff.mp h).2)⟩
      · exact False.elim (hModKeepSpl h53 hF hA hO)
    · intro k a' hMod hA'
      rcases hMod with rfl | rfl | rfl | rfl | ⟨hF, h53⟩
      · rw [hdPost] at hA'; cases hA'; exact ⟨fun h => isLiveDexAcct_not_mkt hLDPost h.1, fun h => isLiveDexAcct_not_pfl hLDPost h.1, hk0df⟩
      · rw [hmPost] at hA'; cases hA'; exact ⟨fun h => hk0df (hMDxP.symm.trans h.2), fun h => isLiveMktAcct_not_pfl hLMPost h.1, hNe1D⟩
      · rw [hfPost] at hA'; cases hA'; exact ⟨fun h => isLivePflAcct_not_mkt hLPPost h.1, fun h => hk0df (hPDxP.symm.trans h.2), hNe2D⟩
      · rw [hlPost] at hA'; cases hA'; exact ⟨fun h => isLivePflAcct_not_mkt hLLPost h.1, fun h => hk0df (hLDxP.symm.trans h.2), hNe7D⟩
      · rcases h53 with rfl | rfl
        · have hNO := spl_slot_owner_preserved hB h5 hnd5 (hFeeSpl hF).1 (fun x hx => hHdr0127 5 h5 hnd5 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inl rfl⟩)))) x hx) a' hA'
          exact ⟨fun h => hNO h.1.1, fun h => hNO h.1.1, hNe53D (Or.inl rfl) hF⟩
        · have hNO := spl_slot_owner_preserved hB h3 hnd3 (hFeeSpl hF).2.1 (fun x hx => hHdr0127 3 h3 hnd3 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inr rfl⟩)))) x hx) a' hA'
          exact ⟨fun h => hNO h.1.1, fun h => hNO h.1.1, hNe53D (Or.inr rfl) hF⟩

private theorem op12_mode0_finish
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPreFee sFee sBr sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hSideAny : ∃ ks, ChainAllMktsSideRawSumInv df (commitTx c metas signers sPost) ks)
    (hCoh' : ChainAllPflLegCoherent df (commitTx c metas signers sPost))
    {h0 : 0 < metas.length} {h1 : 1 < metas.length} {h2 : 2 < metas.length}
    {h3 : 3 < metas.length} {h5 : 5 < metas.length}
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hWrt1 : metaIsWritable metas (metas[1]'h1).key = true)
    (hWrt2 : metaIsWritable metas (metas[2]'h2).key = true)
    {dPre mPre fPre : ChainAcct}
    (hDGet : c.accts (metas[0]'h0).key = some dPre) (hLiveD : isLiveDexAcct df.percProgId dPre)
    (hMGet : c.accts (metas[1]'h1).key = some mPre) (hLiveM : isLiveMktAcct df.percProgId mPre)
    (hPGet : c.accts (metas[2]'h2).key = some fPre) (hLiveP : isLivePflAcct df.percProgId fPre)
    (hDexM : acctMktDex mPre = (metas[0]'h0).key)
    (hDexP : acctPflDex fPre = (metas[0]'h0).key)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDisjDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hDisjDP : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hDisjMP : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    {slotIdx rawClose curSlot liqFee : UInt64} (hIdx : slotIdx.toNat < 8)
    (hStepClk : (metas[0]'h0).key = df.dexKey →
      SvmMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (metas[1]'h1).key
        ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
        [AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)]
        (serializeTx c metas signers ix df.percProgId) sPreFee)
    (hFeeStep : (metas[0]'h0).key = df.dexKey →
      SvmMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (metas[1]'h1).key
        (sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
        [AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)] sPreFee sFee)
    (hFeePre : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x ∨
         (liqFee > 0 ∧ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∨
           inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∨
           inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∨
           inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x))) →
      sFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hFeeHdrPre : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) 4 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.nextMarketId) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) 4 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.dex) 32 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + 0) 4 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.dex) 32 x →
      sFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hFeeSt01 : sFee.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) = STATUS_ACTIVE ∨
      sFee.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) = STATUS_WINDDOWN)
    (hMidFee : sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) =
      (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
    (hMidPreFee : sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) =
      (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
    (hFeeSlot' : (metas[0]'h0).key = df.dexKey →
      sFee.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.active) ≠ 0 ∧
      readPubkey sFee (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.market) = (metas[1]'h1).key ∧
      sFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.marketId) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
    (hFeeSpl : liqFee > 0 →
      (c.acctOrEmpty (metas[5]'h5).key).owner = splTokenProgId ∧ (c.acctOrEmpty (metas[3]'h3).key).owner = splTokenProgId ∧
      (c.acctOrEmpty (metas[5]'h5).key).data.size = 165 ∧ (c.acctOrEmpty (metas[3]'h3).key).data.size = 165)
    (hDFzPre : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_DEX ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.nextMarketId) = acctDexNextMarketId dPre)
    (hMFzPre : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) = MAGIC_MARKET ∧
      readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.dex) = (metas[0]'h0).key)
    (hPFzPre : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + 0) = MAGIC_PORTFOLIO ∧
      readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.dex) = (metas[0]'h0).key)
    (hStepBr : SvmPflSlotsZeroClean (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) sFee →
      SvmMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (metas[1]'h1).key
        (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
        [AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)] sFee sBr)
    (hBrRoom : StackRoom sBr 96)
    (hBrOut : memEqOutside sBr.mem sFee.mem (MemStackOr fun x => inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.oiLong) 48 x))
    (hBrHdr : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) 4 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.nextMarketId) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) 4 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.dex) 32 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) 1 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + 0) 4 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.dex) 32 x →
      sBr.mem x = sFee.mem x)
    (hTail : (do
      Program.debitLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx rawClose curSlot
      Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx) sBr = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key
  let k3 := (metas[3]'h3).key; let k5 := (metas[5]'h5).key
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  have hDOwn := hLiveD.1; have hDSz := hLiveD.2.1; have hMOwn := hLiveM.1; have hMSz := hLiveM.2.1
  have hPOwn := hLiveP.1; have hPSz := hLiveP.2.1
  have hSz0 : (c.acctOrEmpty k0).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; rfl
  have hSz1 : (c.acctOrEmpty k1).data.size = 464 := by unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; rfl
  have hSz2 : (c.acctOrEmpty k2).data.size = 976 := by unfold Chain.acctOrEmpty; rw [hPGet, hPSz]; rfl
  have hdLo : ACC_MEM_LO.toNat ≤ dData.toNat := by
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
    have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
    dsimp only [dData, specs]; rw [hDP0]; have := hI0.1; omega
  have hmLo : ACC_MEM_LO.toNat ≤ mData.toNat := by
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
    dsimp only [mData, specs]; rw [hDP1]; have := hI1.1; omega
  have hfLo : ACC_MEM_LO.toNat ≤ fData.toNat := by
    have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
    have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; omega)
    dsimp only [fData, specs]; rw [hDP2]; have := hI2.1; omega
  have hSplSz : liqFee > 0 → (c.acctOrEmpty k5).data.size = 165 ∧ (c.acctOrEmpty k3).data.size = 165 := fun hF =>
    ⟨(hFeeSpl hF).2.2.1, (hFeeSpl hF).2.2.2⟩
  have hModKeepSpl : ∀ {k a}, (k = k5 ∨ k = k3) → liqFee > 0 → c.accts k = some a → a.owner = df.percProgId → False := fun h53 hF hA hO => by
    rcases h53 with rfl | rfl
    · have ⟨a0, hA0, hO0⟩ := not_none_of_acctOrEmpty_owner_spl (hFeeSpl hF).1; rw [hA0] at hA; cases hA; exact df.percProgNeSpl (hO.symm.trans hO0)
    · have ⟨a0, hA0, hO0⟩ := not_none_of_acctOrEmpty_owner_spl (hFeeSpl hF).2.1; rw [hA0] at hA; cases hA; exact df.percProgNeSpl (hO.symm.trans hO0)
  have hAgreePre012 : (∀ x, inSpan dData DexOff.size x → sPre.mem x = sPre.mem x) ∧
      (∀ x, inSpan mData MktOff.size x → sPre.mem x = sPre.mem x) ∧
      (∀ x, inSpan fData PflOff.size x → sPre.mem x = sPre.mem x) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hLpV := legPtrAt_spanValid hfV hIdx
  rcases (bind_ok_iff ..).mp hTail with ⟨_, sDeb, hDeb, hFr⟩
  have hDebSpec := kernel_debitLegRaw_spec mData fData slotIdx rawClose curSlot sBr sDeb hmV hfV hIdx hDisjMP (hBrRoom.mono (by decide)) hDeb
  have hDebMem := hDebSpec.1; have hDebActEq := hDebSpec.2.2.2.2.2.2.1; clear hDebSpec
  have ⟨hFrMem, _, _, _⟩ := kernel_freeLegIfEmpty_spec fData slotIdx sDeb sPost hfV hIdx hFr
  have hDisjLR := legRaw_hdr_disj hdV hmV hfV hIdx hDisjDM hDisjDP hDisjMP
  have hPostBrOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x) → sPost.mem x = sBr.mem x := fun x hx hNo => by
    have hSep := stack_le_accLo; have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
    rw [hFrMem x (fun h => hNo (Or.inr (legPtrAt_inSpan_pfl hfV hIdx h))),
        hDebMem x (fun hr => hr.elim hNSt fun h => h.elim (fun hm' => hNo (Or.inl (hmV.inSpan_sub (by decide) hm')))
          fun hsy => hNo (Or.inr ((syncLegFootprint_sub_pflMut hfV hIdx hsy).subset_pfl hfV)))]
  have hPostOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x ∨
         (liqFee > 0 ∧ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) 65 x ∨
           inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) 8 x ∨
           inSpan (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset) 8 x ∨
           inSpan (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset) 8 x))) →
      sPost.mem x = sPre.mem x := fun x hx hNo => by
    have hSep := stack_le_accLo; have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
    exact (hPostBrOut x hx (fun h => hNo (h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl)))).trans
      ((hBrOut x fun hr => hr.elim hNSt fun h => hNo (Or.inr (Or.inl (hmV.inSpan_sub (by decide) h)))).trans
        (hFeePre x hx hNo))
  have hBrF_eq : ∀ x, inSpan fData PflOff.size x → sBr.mem x = sFee.mem x := fun x hxf =>
    hBrOut x fun hr => hr.elim (fun hlt => by have := hfV.1; have := hxf.1; have := stack_le_accLo; omega)
      fun h48 => spansDisjoint_elim' hDisjMP (hmV.inSpan_sub (by decide) h48) hxf
  have hPostHdr012 : ∀ x, inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x ∨
      inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x ∨ inSpan (mData + MktOff.marketId) 8 x ∨
      inSpan (mData + MktOff.status) 1 x ∨ inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x →
      sPost.mem x = sFee.mem x := fun x hx => by
    have hSep := stack_le_accLo
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      rcases hx with h | h | h | h | h | h | h | h
      · exact Nat.le_trans hdLo (hdV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hdLo (hdV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hmLo (hmV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hmLo (hmV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hmLo (hmV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hmLo (hmV.inSpan_sub (w := 1) (by decide) h).1
      · exact Nat.le_trans hfLo (hfV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hfLo (hfV.inSpan_sub (by decide) h).1
    have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
    have hNFr : ¬ inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x := fun hin => by
      have hxf := legPtrAt_inSpan_pfl hfV hIdx hin
      rcases hx with h | h | h | h | h | h | h | h
      · exact spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf
      · exact spansDisjoint_elim' hDisjDP (hdV.inSpan_sub (by decide) h) hxf
      · exact spansDisjoint_elim' hDisjMP (hmV.inSpan_sub (by decide) h) hxf
      · exact spansDisjoint_elim' hDisjMP (hmV.inSpan_sub (by decide) h) hxf
      · exact spansDisjoint_elim' hDisjMP (hmV.inSpan_sub (by decide) h) hxf
      · exact spansDisjoint_elim' hDisjMP (hmV.inSpan_sub (w := 1) (by decide) h) hxf
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hIdx) hin ((hdrValid_of_pfl hfV).inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hIdx) hin ((hdrValid_of_pfl hfV).inSpan_sub (by decide) h)
    have hNDb : ¬ MemStackOr (LegRawFootprint mData fData slotIdx) x := fun hr => hr.elim hNSt fun lr => by
      rcases hx with h | h | h | h | h | h | h | h
      · exact hDisjLR.1 x (Or.inl h) lr
      · exact hDisjLR.1 x (Or.inr h) lr
      · exact hDisjLR.2.1 x (Or.inl h) lr
      · exact hDisjLR.2.1 x (Or.inr (Or.inl h)) lr
      · exact hDisjLR.2.1 x (Or.inr (Or.inr (Or.inl h))) lr
      · exact hDisjLR.2.1 x (Or.inr (Or.inr (Or.inr h))) lr
      · exact hDisjLR.2.2 x (Or.inl h) lr
      · exact hDisjLR.2.2 x (Or.inr h) lr
    rw [hFrMem x hNFr, hDebMem x hNDb]; exact hBrHdr x hx
  have hPostDFz : sPost.readU32 (dData + 0) = MAGIC_DEX ∧ sPost.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId dPre :=
    ⟨(readU32_eq_of_memEqRange (hdV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx =>
      (hPostHdr012 x (Or.inl hx)).trans (hFeeHdrPre x (Or.inl hx))).trans hDFzPre.1,
     (readU64_eq_of_memEqRange (hdV.off_noWrap (off := DexOff.nextMarketId) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
      (hPostHdr012 x (Or.inr (Or.inl hx))).trans (hFeeHdrPre x (Or.inr (Or.inl hx)))).trans hDFzPre.2⟩
  have hPostMFz : sPost.readU32 (mData + 0) = MAGIC_MARKET ∧ readPubkey sPost (mData + MktOff.dex) = k0 :=
    ⟨(readU32_eq_of_memEqRange (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx =>
      (hPostHdr012 x (Or.inr (Or.inr (Or.inl hx)))).trans (hFeeHdrPre x (Or.inr (Or.inr (Or.inl hx))))).trans hMFzPre.1,
     (readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx =>
      (hPostHdr012 x (Or.inr (Or.inr (Or.inr (Or.inl hx))))).trans (hFeeHdrPre x (Or.inr (Or.inr (Or.inr (Or.inl hx)))))).trans hMFzPre.2⟩
  have hPostPFz : sPost.readU32 (fData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPost (fData + PflOff.dex) = k0 :=
    ⟨(readU32_eq_of_memEqRange (hfV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx =>
      (hPostHdr012 x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))))).trans (hFeeHdrPre x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))))).trans hPFzPre.1,
     (readPubkey_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx =>
      (hPostHdr012 x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))))).trans (hFeeHdrPre x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))))).trans hPFzPre.2⟩
  have hDirtyMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), (specs[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        (fun k => k = k0 ∨ k = k1 ∨ k = k2 ∨ (liqFee > 0 ∧ (k = k5 ∨ k = k3))) (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO specs i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo =>
    hPostOut x hx fun hr => by
      rcases hr with h | h | h | ⟨hF, h | h | h | h⟩
      · exact hNo 0 h0 hnd0 (Or.inl rfl) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := 0) (w := DexOff.size) (by rw [hSz0]; decide) (by dsimp only [dData, specs] at h; rwa [u64_add_0]))
      · exact hNo 1 h1 hnd1 (Or.inr (Or.inl rfl)) (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := 0) (w := MktOff.size) (by rw [hSz1]; decide) (by dsimp only [mData, specs] at h; rwa [u64_add_0]))
      · exact hNo 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl))) (slot_inSlotFull_of_span (progId := df.percProgId) hB h2 hnd2 (off := 0) (w := PflOff.size) (by rw [hSz2]; decide) (by dsimp only [fData, specs] at h; rwa [u64_add_0]))
      · exact hNo 5 h5 hnd5 (Or.inr (Or.inr (Or.inr ⟨hF, Or.inl rfl⟩))) (slot_inSlotFull_of_span (progId := df.percProgId) hB h5 hnd5 (off := 64) (w := 65) (by rw [(hSplSz hF).1]; decide) h)
      · exact hNo 3 h3 hnd3 (Or.inr (Or.inr (Or.inr ⟨hF, Or.inr rfl⟩))) (slot_inSlotFull_of_span (progId := df.percProgId) hB h3 hnd3 (off := 64) (w := 8) (by rw [(hSplSz hF).2]; decide) h)
      · exact hNo 5 h5 hnd5 (Or.inr (Or.inr (Or.inr ⟨hF, Or.inl rfl⟩))) (lamports_inSlotFull (serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5).2.1 h)
      · exact hNo 3 h3 hnd3 (Or.inr (Or.inr (Or.inr ⟨hF, Or.inr rfl⟩))) (lamports_inSlotFull (serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3).2.1 h)
  have hHdr012 : ∀ (j : Nat) (hj : j < metas.length) (hnd : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j = 0 ∨ j = 1 ∨ j = 2 ∨ (liqFee > 0 ∧ (j = 5 ∨ j = 3)) →
      ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = sPre.mem x := fun j hj hnd _ x hx => by
    obtain ⟨hLo, hInF, hSelfD, hSelfL⟩ := txSlot_hdr_disj_own (progId := df.percProgId) hB hj hnd hx
    have hNotD : ∀ {i} (hi : i < metas.length) (hndI : (specs[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) {off w : UInt64},
        off.toNat + w.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs i) + off) w x := fun {i} hi hndI {off w} hfit hin =>
      if e : i = j then by subst e; exact hSelfD hfit hin
      else inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj hi (fun e' => e e'.symm) hnd hndI
        (slot_inSlotFull_of_span (progId := df.percProgId) hB hi hndI hfit hin) hInF
    have hNotL : ∀ {i} (hi : i < metas.length) (hne : i ≠ j) (hndI : (specs[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false),
        ¬ inSpan (accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) 8 x := fun hi hne hndI hin =>
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj hi (fun e => hne e.symm) hnd hndI
        (lamports_inSlotFull (serializeTx_slot_info c metas signers ix df.percProgId hB hi hndI).2.1 hin) hInF
    refine hPostOut x hLo fun hr => ?_
    rcases hr with h | h | h | ⟨hF, h | h | h | h⟩
    · exact hNotD h0 hnd0 (off := 0) (w := DexOff.size) (by rw [hSz0]; decide) (by dsimp only [dData, specs] at h; rwa [u64_add_0])
    · exact hNotD h1 hnd1 (off := 0) (w := MktOff.size) (by rw [hSz1]; decide) (by dsimp only [mData, specs] at h; rwa [u64_add_0])
    · exact hNotD h2 hnd2 (off := 0) (w := PflOff.size) (by rw [hSz2]; decide) (by dsimp only [fData, specs] at h; rwa [u64_add_0])
    · exact hNotD h5 hnd5 (by rw [(hSplSz hF).1]; decide) h
    · exact hNotD h3 hnd3 (by rw [(hSplSz hF).2]; decide) h
    · exact if e5 : 5 = j then by subst e5; exact hSelfL h else hNotL h5 e5 hnd5 h
    · exact if e3 : 3 = j then by subst e3; exact hSelfL h else hNotL h3 e3 hnd3 h
  obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, hmPByte, _, hmPU32, _, hmPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k1 mPre hB hMGet 1 h1 rfl hnd1 hWrt1 (fun x hx => hHdr012 1 h1 hnd1 (Or.inr (Or.inl rfl)) x (Or.inl hx)) (fun x hx => hHdr012 1 h1 hnd1 (Or.inr (Or.inl rfl)) x (Or.inr hx))
  by_cases hk0df : k0 = df.dexKey
  · have hInAct : inSpan fData PflOff.size (Program.legPtrAt fData slotIdx + LegOff.active) :=
      legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide) legSlot_in1)
    have hInActL : inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride (Program.legPtrAt fData slotIdx + LegOff.active) :=
      hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide) legSlot_in1
    have hStepFull : SvmMktStep dData mData k1 (sPre.readU64 (mData + MktOff.marketId)) [fData] sPre sPost := by
      have hSFee0 := hFeeStep hk0df; rw [hMidPreFee] at hSFee0
      have hSBr0 := hStepBr ((hFeeStep hk0df).zClean _ (by simp)); rw [hMidFee] at hSBr0
      have hSBr := (hStepClk hk0df).trans (hSFee0.trans hSBr0)
      have hActBr : sBr.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 := by
        have hEq : sBr.mem (Program.legPtrAt fData slotIdx + LegOff.active) = sFee.mem (Program.legPtrAt fData slotIdx + LegOff.active) := hBrF_eq _ hInAct
        change sBr.mem _ ≠ 0; rw [hEq]; exact (hFeeSlot' hk0df).1
      have hSlotBr : readPubkey sBr (Program.legPtrAt fData slotIdx + LegOff.market) = k1 ∧
          sBr.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = sBr.readU64 (mData + MktOff.marketId) := by
        have hMidBr : sBr.readU64 (mData + MktOff.marketId) = sFee.readU64 (mData + MktOff.marketId) :=
          readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
            fun x hx => hBrHdr x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
        exact ⟨(readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
            fun x hx => hBrF_eq x (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (off := LegOff.market) (w := 32) (by decide) hx))).trans (hFeeSlot' hk0df).2.1,
          (readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.marketId) (w := 8) (by decide) (by decide)).2.1
            fun x hx => hBrF_eq x (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (off := LegOff.marketId) (w := 8) (by decide) hx))).trans ((hFeeSlot' hk0df).2.2.trans hMidBr.symm)⟩
      have hSDeb := debitLegRaw_step k1 (sBr.readU64 (mData + MktOff.marketId)) hdV hmV hfV hIdx hDisjDM hDisjDP hDisjMP
        (hBrRoom.mono (by decide)) (hSBr.zClean fData (by dsimp only [fData, specs]; simp)) hActBr hSlotBr hDeb
      have hActDeb : sDeb.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 := by
        rw [hDebActEq]; exact hActBr
      have hSlotDeb : sDeb.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 →
          readPubkey sDeb (Program.legPtrAt fData slotIdx + LegOff.market) = k1 := fun h =>
        (hSDeb.slot_id_of_act (by dsimp only [fData, specs]; simp) hIdx h hSlotBr).1
      have hSFr := freeLegIfEmpty_step k1 (sBr.readU64 (mData + MktOff.marketId)) hdV hmV hfV hIdx hDisjDM hDisjDP hDisjMP
        (hSDeb.zClean fData (by dsimp only [fData, specs]; simp)) hSlotDeb hFr
      have hE1 : sBr.readU64 (mData + MktOff.marketId) = sPre.readU64 (mData + MktOff.marketId) :=
        (readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
          fun x hx => hBrHdr x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))).trans hMidFee
      rw [hE1] at hSDeb hSFr
      exact hSBr.trans (hSDeb.trans hSFr)
    have hClean : ∀ k a, k ≠ df.dexKey → k ≠ k1 → k ≠ k2 →
        (c.accts k = some a → a.owner = df.percProgId → (commitTx c metas signers sPost).accts k = some a) ∧
        ((commitTx c metas signers sPost).accts k = some a → a.owner = df.percProgId → (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO) → c.accts k = some a) := by
      have hCleanRaw := dirty_mem_clean_pair_noMag hB (fun k => k = k0 ∨ k = k1 ∨ k = k2 ∨ (liqFee > 0 ∧ (k = k5 ∨ k = k3))) hDirtyMem
      intro k a hk0 hk1 hk2
      by_cases h53 : liqFee > 0 ∧ (k = k5 ∨ k = k3)
      · refine ⟨fun hA hO => absurd hO (fun ho => hModKeepSpl h53.2 h53.1 hA ho), fun hPost hO _ => ?_⟩
        exfalso
        rcases h53 with ⟨hF, rfl | rfl⟩
        · exact spl_slot_owner_preserved hB h5 hnd5 (hFeeSpl hF).1 (fun x hx => hHdr012 5 h5 hnd5 (Or.inr (Or.inr (Or.inr ⟨hF, Or.inl rfl⟩))) x hx) a hPost hO
        · exact spl_slot_owner_preserved hB h3 hnd3 (hFeeSpl hF).2.1 (fun x hx => hHdr012 3 h3 hnd3 (Or.inr (Or.inr (Or.inr ⟨hF, Or.inr rfl⟩))) x hx) a hPost hO
      · exact hCleanRaw k a (by rintro (rfl | rfl | rfl | h); exact hk0 hk0df; exact hk1 rfl; exact hk2 rfl; exact h53 h)
    refine commitTx_svmMultiMkt_dexLifecycleInv hB hInv hGlob' hSideAny hCoh' h0 hnd0 hWrt0 hk0df (hk0df ▸ hDGet) hLiveD
      [(k1, 1)] (by simp)
      (fun mk jM hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact ⟨h1, by decide, hnd1, hWrt1, rfl, mPre, hMGet, hLiveM, hDexM.trans hk0df⟩)
      [(k2, 2)] (by simp)
      (fun pk jP hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact ⟨h2, by decide, by simp, hnd2, hWrt2, rfl, fPre, hPGet, hLiveP, hDexP.trans hk0df⟩)
      ⟨hAgreePre012.1, fun _ _ hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact hAgreePre012.2.1,
       fun _ _ hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact hAgreePre012.2.2⟩
      (fun j hj hjIn => hHdr012 j hj
        (by rcases hjIn with rfl | hM | hP; exact hnd0; obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp hM; simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact hnd1
            obtain ⟨⟨_, _⟩, hp, rfl⟩ := List.mem_map.mp hP; simp only [List.mem_singleton, Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩; exact hnd2)
        (by rcases hjIn with rfl | hM | hP; exact Or.inl rfl; obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp hM; simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact Or.inr (Or.inl rfl)
            obtain ⟨⟨_, _⟩, hp, rfl⟩ := List.mem_map.mp hP; simp only [List.mem_singleton, Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩; exact Or.inr (Or.inr (Or.inl rfl))))
      (SvmMktStep.embed (by simp) (by simp) (by dsimp only [mData, specs]; simp)
        (by dsimp only [mData, specs]; exact (readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
          fun x hx => (hPostHdr012 x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))).trans (hFeeHdrPre x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))))
        (fun _ hM' hne _ => by simp only [List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hM'; exact absurd hM'.2 hne) hStepFull)
      hPostDFz (fun _ _ hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact ⟨hPostMFz.1, hPostMFz.2.trans hk0df⟩)
      (fun _ _ hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact ⟨hPostPFz.1, hPostPFz.2.trans hk0df⟩)
      (fun _ _ mPost' hMem hM' => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; rw [hmPost] at hM'; cases hM'
        have hS4 : (byteArrayRead mPost.data MktOff.status.toNat : UInt8) = sPost.readU8 (mData + MktOff.status) := hmPByte MktOff.status.toNat (by rw [hMSz]; decide)
        have hEqS : sPost.readU8 (mData + MktOff.status) = sFee.readU8 (mData + MktOff.status) :=
          hPostHdr012 (mData + MktOff.status) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl legSlot_in1))))))
        change acctMktStatus mPost = _ ∨ _ ∨ _
        unfold acctMktStatus; rw [hS4, hEqS]; rcases hFeeSt01 with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
      (fun k a hkd hkm hkp => hClean k a hkd (by simp only [List.map_cons, List.map_nil, List.mem_singleton] at hkm; exact hkm)
        (by simp only [List.map_cons, List.map_nil, List.mem_singleton] at hkp; exact hkp))
  · obtain ⟨dPost, hdPost, hdPOwn, hdPSz, _, _, _, hdPU32, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
      sPost k0 dPre hB hDGet 0 h0 rfl hnd0 hWrt0 (fun x hx => hHdr012 0 h0 hnd0 (Or.inl rfl) x (Or.inl hx)) (fun x hx => hHdr012 0 h0 hnd0 (Or.inl rfl) x (Or.inr hx))
    obtain ⟨fPost, hfPost, hfPOwn, hfPSz, _, _, _, hfPU32, _, hfPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
      sPost k2 fPre hB hPGet 2 h2 rfl hnd2 hWrt2 (fun x hx => hHdr012 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl))) x (Or.inl hx)) (fun x hx => hHdr012 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl))) x (Or.inr hx))
    have hLDPost : isLiveDexAcct df.percProgId dPost := ⟨hdPOwn.trans hDOwn, hdPSz.trans hDSz, by unfold acctMagic; rw [hdPU32 0 (by rw [hDSz]; decide)]; exact hPostDFz.1⟩
    have hLMPost : isLiveMktAcct df.percProgId mPost := ⟨hmPOwn.trans hMOwn, hmPSz.trans hMSz, by unfold acctMagic; rw [hmPU32 0 (by rw [hMSz]; decide)]; exact hPostMFz.1⟩
    have hLPPost : isLivePflAcct df.percProgId fPost := ⟨hfPOwn.trans hPOwn, hfPSz.trans hPSz, by unfold acctMagic; rw [hfPU32 0 (by rw [hPSz]; decide)]; exact hPostPFz.1⟩
    have hMDxP : acctMktDex mPost = k0 := by unfold acctMktDex; rw [hmPPk MktOff.dex.toNat (by rw [hMSz]; decide)]; exact hPostMFz.2
    have hPDxP : acctPflDex fPost = k0 := by unfold acctPflDex; rw [hfPPk PflOff.dex.toNat (by rw [hPSz]; decide)]; exact hPostPFz.2
    have hNe1D : k1 ≠ df.dexKey := fun e => by obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e, hMGet] at hD0; cases hD0; exact isLiveMktAcct_not_dex hLiveM hLD0
    have hNe2D : k2 ≠ df.dexKey := fun e => by obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e, hPGet] at hD0; cases hD0; exact isLivePflAcct_not_dex hLiveP hLD0
    have hNe53D : ∀ {k}, (k = k5 ∨ k = k3) → liqFee > 0 → k ≠ df.dexKey := fun h53 hF e => by
      obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [e] at h53; exact hModKeepSpl h53 hF hD0 hLD0.1
    refine dexLifecycleInv_of_nonDf_dirty hB hInv hGlob'
      (fun k => k = k0 ∨ k = k1 ∨ k = k2 ∨ (liqFee > 0 ∧ (k = k5 ∨ k = k3)))
      (fun k => liqFee > 0 ∧ (k = k5 ∨ k = k3))
      (fun x hx hD _ => hDirtyMem x hx hD) ?_ ?_ ?_
    · intro k a hMod hA
      rcases hMod with rfl | rfl | rfl | ⟨hF, h53⟩
      · rw [hDGet] at hA; cases hA; exact ⟨fun h => isLiveDexAcct_not_mkt hLiveD h.1, fun h => isLiveDexAcct_not_pfl hLiveD h.1, isLiveDexAcct_not_closed hLiveD, hk0df⟩
      · rw [hMGet] at hA; cases hA; exact ⟨fun h => hk0df (hDexM.symm.trans h.2), fun h => isLiveMktAcct_not_pfl hLiveM h.1, isLiveMktAcct_not_closed hLiveM, hNe1D⟩
      · rw [hPGet] at hA; cases hA; exact ⟨fun h => isLivePflAcct_not_mkt hLiveP h.1, fun h => hk0df (hDexP.symm.trans h.2), isLivePflAcct_not_closed hLiveP, hNe2D⟩
      · rcases h53 with rfl | rfl
        · have ⟨a0, hA0, hO0⟩ := not_none_of_acctOrEmpty_owner_spl (hFeeSpl hF).1; rw [hA0] at hA; cases hA
          exact ⟨fun h => df.percProgNeSpl (h.1.1.symm.trans hO0), fun h => df.percProgNeSpl (h.1.1.symm.trans hO0),
            fun h => df.percProgNeSpl (h.1.symm.trans hO0), hNe53D (Or.inl rfl) hF⟩
        · have ⟨a0, hA0, hO0⟩ := not_none_of_acctOrEmpty_owner_spl (hFeeSpl hF).2.1; rw [hA0] at hA; cases hA
          exact ⟨fun h => df.percProgNeSpl (h.1.1.symm.trans hO0), fun h => df.percProgNeSpl (h.1.1.symm.trans hO0),
            fun h => df.percProgNeSpl (h.1.symm.trans hO0), hNe53D (Or.inr rfl) hF⟩
    · intro k a hMod hA hO _
      rcases hMod with rfl | rfl | rfl | ⟨hF, h53⟩
      · rw [hDGet] at hA; cases hA; exact ⟨dPost, hdPost, hLDPost.1, by rw [hLDPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLDPost (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLDPost (isLiveDexPflBool_eq_true_iff.mp h).1⟩
      · rw [hMGet] at hA; cases hA; exact ⟨mPost, hmPost, hLMPost.1, by rw [hLMPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => hk0df (hMDxP.symm.trans (isLiveDexMktBool_eq_true_iff.mp h).2),
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLMPost (isLiveDexPflBool_eq_true_iff.mp h).1⟩
      · rw [hPGet] at hA; cases hA; exact ⟨fPost, hfPost, hLPPost.1, by rw [hLPPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => isLivePflAcct_not_mkt hLPPost (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => hk0df (hPDxP.symm.trans (isLiveDexPflBool_eq_true_iff.mp h).2)⟩
      · exact False.elim (hModKeepSpl h53 hF hA hO)
    · intro k a' hMod hA'
      rcases hMod with rfl | rfl | rfl | ⟨hF, h53⟩
      · rw [hdPost] at hA'; cases hA'; exact ⟨fun h => isLiveDexAcct_not_mkt hLDPost h.1, fun h => isLiveDexAcct_not_pfl hLDPost h.1, hk0df⟩
      · rw [hmPost] at hA'; cases hA'; exact ⟨fun h => hk0df (hMDxP.symm.trans h.2), fun h => isLiveMktAcct_not_pfl hLMPost h.1, hNe1D⟩
      · rw [hfPost] at hA'; cases hA'; exact ⟨fun h => isLivePflAcct_not_mkt hLPPost h.1, fun h => hk0df (hPDxP.symm.trans h.2), hNe2D⟩
      · rcases h53 with rfl | rfl
        · have hNO := spl_slot_owner_preserved hB h5 hnd5 (hFeeSpl hF).1 (fun x hx => hHdr012 5 h5 hnd5 (Or.inr (Or.inr (Or.inr ⟨hF, Or.inl rfl⟩))) x hx) a' hA'
          exact ⟨fun h => hNO h.1.1, fun h => hNO h.1.1, hNe53D (Or.inl rfl) hF⟩
        · have hNO := spl_slot_owner_preserved hB h3 hnd3 (hFeeSpl hF).2.1 (fun x hx => hHdr012 3 h3 hnd3 (Or.inr (Or.inr (Or.inr ⟨hF, Or.inr rfl⟩))) x hx) a' hA'
          exact ⟨fun h => hNO h.1.1, fun h => hNO h.1.1, hNe53D (Or.inr rfl) hF⟩

private def op12Tail (n : UInt64) (dex mkt pfl tokProg : AccountView)
    (pidPtr freshCtx mid slotIdx curSlot rawClose shortfall : UInt64) (mode side : UInt8) : SolanaM Unit := do
  if mode == 1 then do
    SolanaM.require (shortfall == 0) PErr.insufficientMargin
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    let liqPfl ← AccountView.nextCursor tokProg
    let liqOwner ← AccountView.nextCursor liqPfl
    Program.requireNonDup liqPfl; Program.requireNonDup liqOwner
    Program.requireSigner liqOwner; Program.requireWritable liqPfl
    Program.requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
    Program.checkOwnedMagic liqPfl pidPtr PflOff.size MAGIC_PORTFOLIO
    Program.requireKeyEq (AccountView.keyPtr dex) (AccountView.dataPtr liqPfl + PflOff.dex) PErr.dexMismatch
    Program.requireKeyEq (AccountView.keyPtr liqOwner) (AccountView.dataPtr liqPfl + PflOff.owner) PErr.ownerMismatch
    let oiSide ← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
    SolanaM.require (oiSide > 0) PErr.adlHaircutActive
    let liqSlot ← Program.findOrAllocLegSlot (AccountView.dataPtr liqPfl) (AccountView.keyPtr mkt) mid
    let liqSide ← loadU8 (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) LegOff.side
    SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
    let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) liqSlot curSlot false
    Program.creditLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) liqSlot side rawClose curSlot
    Program.requirePortfolioIm (AccountView.dataPtr liqPfl) freshCtx curSlot
  else
    if (← loadU8 (AccountView.dataPtr mkt) MktOff.status) == STATUS_WINDDOWN then
      if side == SIDE_LONG then
        Program.closeSingleLegSide (AccountView.dataPtr mkt) MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawClose true
      else
        Program.closeSingleLegSide (AccountView.dataPtr mkt) MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawClose true
    else
      let oiL ← loadU64 (AccountView.dataPtr mkt) MktOff.oiLong
      let oiS ← loadU64 (AccountView.dataPtr mkt) MktOff.oiShort
      let rL ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong
      let rS ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort
      let minOi := if oiL < oiS then oiL else oiS
      let oiSide := if side == SIDE_LONG then oiL else oiS
      let rawSide := if side == SIDE_LONG then rL else rS
      let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
      let mut eff := if effProp < minOi then effProp else minOi
      let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
      let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
      if eff < minOi then
        let remOi := minOi - eff
        if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
          eff := minOi
      let oiL' := oiL - eff
      let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      storeU64 (AccountView.dataPtr mkt) MktOff.oiLong oiL'
      storeU64 (AccountView.dataPtr mkt) MktOff.oiShort oiS'
      storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong rL'
      storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort rS'
      storeU64 (AccountView.dataPtr mkt) MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
      storeU64 (AccountView.dataPtr mkt) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
  Program.debitLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx rawClose curSlot
  Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx

private def op12PreFeeTail (n : UInt64) (dex mkt pfl a3 a4 a5 tokProg : AccountView)
    (pidPtr mid slotIdx curSlot shortfall : UInt64) (mode side : UInt8)
    (rawClose freeCap legLock freshCtx liqFee : UInt64) : SolanaM Unit := do
  if liqFee > 0 then
    have feeFree : UInt64 := if liqFee < freeCap then liqFee else freeCap
    have feeLock : UInt64 := liqFee - feeFree
    if feeFree > 0 then
      storeU64 (AccountView.dataPtr pfl) PflOff.capital (freeCap - feeFree)
    if feeLock > 0 then
      storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.lockedMm (legLock - feeLock)
      Program.subU64At (AccountView.dataPtr pfl) PflOff.totalLockedMm feeLock
    Program.subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
    Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
    let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
    let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
    CPI.tokenTransferCheckedSigned tokProg a5 a4 a3 a5 liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
  op12Tail n dex mkt pfl tokProg pidPtr freshCtx mid slotIdx curSlot rawClose shortfall mode side

private structure Op12PostFee (df : DeploymentFacts) (pflKeys : List Pubkey) (c : Chain)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState) : Type where
  h0 : 0 < metas.length
  h1 : 1 < metas.length
  h2 : 2 < metas.length
  h3 : 3 < metas.length
  h5 : 5 < metas.length
  h6 : 6 < metas.length
  hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false
  hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false
  hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false
  hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false
  hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false
  hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false
  hWrt0 : metaIsWritable metas (metas[0]'h0).key = true
  hWrt1 : metaIsWritable metas (metas[1]'h1).key = true
  hWrt2 : metaIsWritable metas (metas[2]'h2).key = true
  dPre : ChainAcct
  mPre : ChainAcct
  fPre : ChainAcct
  hDGet : c.accts (metas[0]'h0).key = some dPre
  hDSz : dPre.data.size = DexOff.size.toNat
  hLiveD : isLiveDexAcct df.percProgId dPre
  hMGet : c.accts (metas[1]'h1).key = some mPre
  hMSz : mPre.data.size = MktOff.size.toNat
  hLiveM : isLiveMktAcct df.percProgId mPre
  hPGet : c.accts (metas[2]'h2).key = some fPre
  hPSz : fPre.data.size = PflOff.size.toNat
  hLiveP : isLivePflAcct df.percProgId fPre
  hDexM : acctMktDex mPre = (metas[0]'h0).key
  hDexP : acctPflDex fPre = (metas[0]'h0).key
  hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
  hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
  hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
  hDisjDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
  hDisjDP : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size
  hDisjMP : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size
  shortfall : UInt64
  mid : UInt64
  slotIdx : UInt64
  curSlot : UInt64
  rawClose : UInt64
  freshCtx : UInt64
  liqFee : UInt64
  side : UInt8
  mode : UInt8
  sPreFee : SvmState
  sFee : SvmState
  hIdx : slotIdx.toNat < 8
  hPreOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
       inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
       inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x) →
    sPreFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x
  hStepClk : (metas[0]'h0).key = df.dexKey →
    SvmMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (metas[1]'h1).key
      ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
      [AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)]
      (serializeTx c metas signers ix df.percProgId) sPreFee
  hFeeStep : (metas[0]'h0).key = df.dexKey →
    SvmMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (metas[1]'h1).key
      (sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
      [AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)] sPreFee sFee
  hFeeRoom : StackRoom sFee 3200
  hFeeOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
       inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
       inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x ∨
       (liqFee > 0 ∧ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∨
         inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∨
         inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x))) →
    sFee.mem x = sPreFee.mem x
  hFeePre : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
       inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
       inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x ∨
       (liqFee > 0 ∧ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∨
         inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∨
         inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x))) →
    sFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x
  hFeeHdrPre : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) 4 x ∨
    inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.nextMarketId) 8 x ∨
    inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) 4 x ∨
    inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.dex) 32 x ∨
    inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) 8 x ∨
    inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + 0) 4 x ∨
    inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.dex) 32 x →
    sFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x
  hFeeSt01 : sFee.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) = STATUS_ACTIVE ∨
    sFee.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) = STATUS_WINDDOWN
  hMidFee : sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) =
    (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId)
  hMidEqFee : sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) = mid
  hMidPreFee : sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) =
    (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId)
  hFeeSlot' : (metas[0]'h0).key = df.dexKey →
    sFee.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.active) ≠ 0 ∧
    readPubkey sFee (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.market) = (metas[1]'h1).key ∧
    sFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.marketId) =
      sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId)
  hFeeSpl : liqFee > 0 →
    (c.acctOrEmpty (metas[5]'h5).key).owner = splTokenProgId ∧ (c.acctOrEmpty (metas[3]'h3).key).owner = splTokenProgId ∧
    (c.acctOrEmpty (metas[5]'h5).key).data.size = 165 ∧ (c.acctOrEmpty (metas[3]'h3).key).data.size = 165
  hDFzPre : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_DEX ∧
    (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.nextMarketId) = acctDexNextMarketId dPre
  hMFzPre : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) = MAGIC_MARKET ∧
    readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.dex) = (metas[0]'h0).key
  hPFzPre : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + 0) = MAGIC_PORTFOLIO ∧
    readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.dex) = (metas[0]'h0).key
  hTailRun : op12Tail (UInt64.ofNat (txAccSpecs c metas signers).length)
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
    freshCtx mid slotIdx curSlot rawClose shortfall mode side sFee = .ok () sPost

private structure Op12Clk (df : DeploymentFacts) (c : Chain)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState) : Type where
  h0 : 0 < metas.length
  h1 : 1 < metas.length
  h2 : 2 < metas.length
  h3 : 3 < metas.length
  h4 : 4 < metas.length
  h5 : 5 < metas.length
  h6 : 6 < metas.length
  hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false
  hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false
  hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false
  hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false
  hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false
  hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false
  hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false
  hWrt0 : metaIsWritable metas (metas[0]'h0).key = true
  hWrt1 : metaIsWritable metas (metas[1]'h1).key = true
  hWrt2 : metaIsWritable metas (metas[2]'h2).key = true
  dPre : ChainAcct
  mPre : ChainAcct
  fPre : ChainAcct
  hDGet : c.accts (metas[0]'h0).key = some dPre
  hDSz : dPre.data.size = DexOff.size.toNat
  hDMag : acctMagic dPre = MAGIC_DEX
  hLiveD : isLiveDexAcct df.percProgId dPre
  hMGet : c.accts (metas[1]'h1).key = some mPre
  hMSz : mPre.data.size = MktOff.size.toNat
  hMMag : acctMagic mPre = MAGIC_MARKET
  hLiveM : isLiveMktAcct df.percProgId mPre
  hPGet : c.accts (metas[2]'h2).key = some fPre
  hPSz : fPre.data.size = PflOff.size.toNat
  hPMag : acctMagic fPre = MAGIC_PORTFOLIO
  hLiveP : isLivePflAcct df.percProgId fPre
  hDexM : acctMktDex mPre = (metas[0]'h0).key
  hDexP : acctPflDex fPre = (metas[0]'h0).key
  hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
  hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
  hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
  hDisjDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
  hDisjDP : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size
  hDisjMP : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size
  hTokKey : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId
  reqQty : UInt64
  mid : UInt64
  slotIdx : UInt64
  curSlot : UInt64
  rawB : UInt64
  mode : UInt8
  side : UInt8
  sClk : SvmState
  hIdx : slotIdx.toNat < 8
  hClkAcc : AccMemUnchanged (serializeTx c metas signers ix df.percProgId) sClk
  hClkMem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x
  hAgreeClk : (∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
    (∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
    (∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
  hClkRoom : StackRoom sClk 4056
  hClkCpi : sClk.cpiHandler = defaultCpiHandler
  hMStActPre : (serializeTx c metas signers ix df.percProgId).readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) = STATUS_ACTIVE
  hActClk : sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.active) ≠ 0
  hMidClk : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.marketId) = mid
  hMktClk : readPubkey sClk (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.market) = (metas[1]'h1).key
  hMidEqClk : mid = sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId)
  hSettleRun : (do
    let shortfall ← Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx curSlot (mode == 0)
    op12AfterSettle (UInt64.ofNat (txAccSpecs c metas signers).length)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      slotIdx curSlot (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
      reqQty rawB shortfall mode side
      (op12PreFeeTail (UInt64.ofNat (txAccSpecs c metas signers).length)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
        mid slotIdx curSlot shortfall mode side)) sClk = .ok () sPost

private theorem op12_to_clk
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState}
    (hRun : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    Nonempty (Op12Clk df c metas signers ix sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleLiquidate at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨n, dex, ixSl, progId⟩, _, hP, hRun⟩
  rw [hv.parseIxOnly_valid] at hP; cases hP; dsimp only at hRun
  have ⟨hN7, hRun⟩ := bind_require_ok hRun
  have hMLen : 7 ≤ metas.length := by
    have hGe7 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN7)
    have hLen := hB.1; have hM : MAX_TX_ACCOUNTS < 2 ^ 64 := by decide
    rw [txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hGe7; exact hGe7
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 4 < metas.length ∧ 5 < metas.length ∧ 6 < metas.length :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have mkNC : ∀ (k : Nat) (hk : k < metas.length) (f : AccountView → SolanaM Unit),
      (AccountView.nextCursor (accPtr ACC_MEM_LO specs k) >>= f) sPre = .ok () sPost →
      f (accPtr ACC_MEM_LO specs (k + 1)) sPre = .ok () sPost := fun k hk f hF => by
    rw [bind_ok_iff] at hF; rcases hF with ⟨_, _, hC, hR⟩
    rw [hv.nextCursor_at (k := k) (by rw [txAccSpecs_length]; exact hk)] at hC; cases hC; exact hR
  have hRun := mkNC 0 h0 _ hRun; have hRun := mkNC 1 h1 _ hRun; have hRun := mkNC 2 h2 _ hRun
  have hRun := mkNC 3 h3 _ hRun; have hRun := mkNC 4 h4 _ hRun; have hRun := mkNC 5 h5 _ hRun
  simp only [Nat.reduceAdd] at hRun
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hNd0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hNd1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hNd2, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hNd3, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hNd4, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hNd5, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hNd6, hRun⟩
  have hnd0 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff ..).mp hNd0).1
  have hnd1 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h1) ((prog_requireNonDup_ok_iff ..).mp hNd1).1
  have hnd2 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h2) ((prog_requireNonDup_ok_iff ..).mp hNd2).1
  have hnd3 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h3) ((prog_requireNonDup_ok_iff ..).mp hNd3).1
  have hnd4 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h4) ((prog_requireNonDup_ok_iff ..).mp hNd4).1
  have hnd5 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h5) ((prog_requireNonDup_ok_iff ..).mp hNd5).1
  have hnd6 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h6) ((prog_requireNonDup_ok_iff ..).mp hNd6).1
  rcases bind_pureM_ok (loadOptU8_pure _ _ _) hRun with ⟨mode, _, hRun⟩
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (loadOptU64_pure _ _ _) hRun with ⟨reqQty, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW2, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC2, hRun⟩
  obtain ⟨dPre, hDGet, hDOwn, hDSz, hDMag, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hC0
  obtain ⟨mPre, hMGet, hMOwn, hMSz, hMMag, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) hC1
  obtain ⟨fPre, hPGet, hPOwn, hPSz, hPMag, hfSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h2 hnd2 (by decide) hC2
  have hLiveD : isLiveDexAcct df.percProgId dPre := ⟨hDOwn, hDSz, hDMag⟩
  have hLiveM : isLiveMktAcct df.percProgId mPre := ⟨hMOwn, hMSz, hMMag⟩
  have hLiveP : isLivePflAcct df.percProgId fPre := ⟨hPOwn, hPSz, hPMag⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqM, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqP, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) hRun with ⟨_, hCVM, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hRun with ⟨_, _, hRun⟩
  have hTokKey : accKey sPre (accPtr ACC_MEM_LO specs 6) = splTokenProgId := checkDexVaultAndMint_tokKey hCVM
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hOrM : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hMGet]
  have hOrP : c.acctOrEmpty k2 = fPre := by unfold Chain.acctOrEmpty; rw [hPGet]
  have hDexM : acctMktDex mPre = k0 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.dex.toNat) (by rw [hOrM, hMSz]; decide)
    rw [hOrM] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hReqM).1).symm.trans hI0.2.2.2.1)
  have hDexP : acctPflDex fPre = k0 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 (off := PflOff.dex.toNat) (by rw [hOrP, hPSz]; decide)
    rw [hOrP] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hReqP).1).symm.trans hI0.2.2.2.1)
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hW1).1
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff ..).mp hW2).1
  have hRun := bind_loadU8_ok hRun; have ⟨hStAct, hRun⟩ := bind_require_ok hRun
  have hMStActPre : sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.status) = STATUS_ACTIVE :=
    of_decide_eq_true hStAct
  rcases (bind_ok_iff ..).mp hRun with ⟨curSlot, sClk, hClk, hRun⟩
  have hSpPre : sPre.stackSp = STACK_MEM_HI := (serializeTx_resets_runtime c metas signers ix df.percProgId).1
  have ⟨_, hClkAcc, hClkSt⟩ := getClockSlot_step curSlot sPre sClk (by unfold StackRoom; rw [hSpPre]; decide) hClk
  have hClkRoom : StackRoom sClk 4056 := hClkSt.room_after (need := 4056) (by unfold StackRoom; rw [hSpPre]; decide)
  have hClkCpi : sClk.cpiHandler = defaultCpiHandler := by
    unfold Program.getClockSlot at hClk
    rcases (bind_ok_iff ..).mp hClk with ⟨_, _, hAl, hCk⟩
    rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨_, rfl⟩
    rcases (bind_ok_iff ..).mp hCk with ⟨_, _, hSys, hCk⟩
    rcases bind_require_ok hCk with ⟨_, hLd⟩; rw [loadU64_ok_iff] at hLd; rcases hLd with ⟨_, rfl⟩
    unfold sysGetClock at hSys; split at hSys <;> cases hSys <;> rfl
  rcases bind_pureM_ok (checkOracleFresh_pure _ curSlot) hRun with ⟨_, _, hRun⟩
  have hRun := bind_loadU64_ok hRun
  rcases bind_pureM_ok (findLegLoop_pure _ _ 0) hRun with ⟨slotIdx, hFnd, hRun⟩
  have ⟨hIdxReq, hRun⟩ := bind_require_ok hRun
  have hIdx : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIdxReq)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hMktEq, hRun⟩
  have hRun := bind_loadU8_ok hRun; have hRun := bind_loadU64_ok hRun
  have ⟨_, hRun⟩ := bind_require_ok hRun
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  have hdV : DexPtrValid dData := ⟨hdSpan.1, hdSpan.2⟩
  have hmV : MktPtrValid mData := ⟨hmSpan.1, hmSpan.2⟩
  have hfV : PflPtrValid fData := ⟨hfSpan.1, hfSpan.2⟩
  have hSz0 : (c.acctOrEmpty k0).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; rfl
  have hSz1 : (c.acctOrEmpty k1).data.size = 464 := by unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; rfl
  have hSz2 : (c.acctOrEmpty k2).data.size = 976 := by unfold Chain.acctOrEmpty; rw [hPGet, hPSz]; rfl
  have hDisjDM := txSlot_disj_data_any df.percProgId hB h0 h1 (by decide) hnd0 hnd1 (li := DexOff.size) (lj := MktOff.size) (by rw [hSz0]; decide) (by rw [hSz1]; decide)
  have hDisjDP := txSlot_disj_data_any df.percProgId hB h0 h2 (by decide) hnd0 hnd2 (li := DexOff.size) (lj := PflOff.size) (by rw [hSz0]; decide) (by rw [hSz2]; decide)
  have hDisjMP := txSlot_disj_data_any df.percProgId hB h1 h2 (by decide) hnd1 hnd2 (li := MktOff.size) (lj := PflOff.size) (by rw [hSz1]; decide) (by rw [hSz2]; decide)
  have hClkMem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = sPre.mem x := fun x hx =>
    hClkAcc x (by have := stack_le_accLo; omega)
  have hAgreeClk : (∀ x, inSpan dData DexOff.size x → sClk.mem x = sPre.mem x) ∧
      (∀ x, inSpan mData MktOff.size x → sClk.mem x = sPre.mem x) ∧
      (∀ x, inSpan fData PflOff.size x → sClk.mem x = sPre.mem x) :=
    ⟨fun x hx => hClkAcc x (by have := stack_le_accLo; have := Nat.le_trans hdV.1 hx.1; omega),
     fun x hx => hClkAcc x (by have := stack_le_accLo; have := Nat.le_trans hmV.1 hx.1; omega),
     fun x hx => hClkAcc x (by have := stack_le_accLo; have := Nat.le_trans hfV.1 hx.1; omega)⟩
  have ⟨_, hActClk, hMidClk⟩ := findLegLoop_found fData (sClk.readU64 (mData + MktOff.marketId)) 0 slotIdx sClk sClk hFnd hIdx
  have hMktClk : readPubkey sClk (Program.legPtrAt fData slotIdx + LegOff.market) = k1 := by
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have hK1NW := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by dsimp only [specs]; have := hI1.2.1; omega)
    have hEq1 : readPubkey sClk (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) = k1 :=
      (readPubkey_eq_of_memEqRange (by rw [hK1NW]; dsimp only [specs]; have := hI1.2.1; omega)
        fun x hx => hClkMem x (by have := hI1.1; unfold inSpan at hx; dsimp only [specs] at hK1NW hx ⊢; rw [hK1NW] at hx; omega)).trans hI1.2.2.2.1
    exact (((prog_requireKeyEq_ok_iff ..).mp hMktEq).1.symm.trans hEq1)
  exact ⟨{
    h0 := h0, h1 := h1, h2 := h2, h3 := h3, h4 := h4, h5 := h5, h6 := h6,
    hnd0 := hnd0, hnd1 := hnd1, hnd2 := hnd2, hnd3 := hnd3, hnd4 := hnd4, hnd5 := hnd5, hnd6 := hnd6,
    hWrt0 := hWrt0, hWrt1 := hWrt1, hWrt2 := hWrt2,
    dPre := dPre, mPre := mPre, fPre := fPre,
    hDGet := hDGet, hDSz := hDSz, hDMag := hDMag, hLiveD := hLiveD,
    hMGet := hMGet, hMSz := hMSz, hMMag := hMMag, hLiveM := hLiveM,
    hPGet := hPGet, hPSz := hPSz, hPMag := hPMag, hLiveP := hLiveP,
    hDexM := hDexM, hDexP := hDexP, hdV := hdV, hmV := hmV, hfV := hfV,
    hDisjDM := hDisjDM, hDisjDP := hDisjDP, hDisjMP := hDisjMP, hTokKey := hTokKey,
    reqQty := reqQty, mid := _, slotIdx := slotIdx, curSlot := curSlot, rawB := _, mode := mode, side := _, sClk := sClk,
    hIdx := hIdx, hClkAcc := hClkAcc, hClkMem := hClkMem, hAgreeClk := hAgreeClk,
    hClkRoom := hClkRoom, hClkCpi := hClkCpi, hMStActPre := hMStActPre,
    hActClk := hActClk, hMidClk := hMidClk, hMktClk := hMktClk, hMidEqClk := rfl, hSettleRun := hRun }⟩

private structure Op12PreFee (df : DeploymentFacts) (c : Chain)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState) : Type where
  ck : Op12Clk df c metas signers ix sPost
  shortfall : UInt64
  rawClose : UInt64
  liqFee : UInt64
  sSet : SvmState
  sPreFee : SvmState
  hSet : Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) ck.slotIdx ck.curSlot (ck.mode == 0) ck.sClk = .ok shortfall sSet
  hPreAcc : AccMemUnchanged sSet sPreFee
  hPreRoom : StackRoom sPreFee 3712
  hPreCpi : sPreFee.cpiHandler = sSet.cpiHandler
  hFeeBnd : liqFee.toNat ≤ (sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
    (sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) ck.slotIdx + LegOff.lockedMm)).toNat
  hCapPre : sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) =
    sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)
  hLkPre : sPreFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) ck.slotIdx + LegOff.lockedMm) =
    sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) ck.slotIdx + LegOff.lockedMm)
  hPreOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
       inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
       inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x) →
    sPreFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x
  hFeeRun : op12PreFeeTail (UInt64.ofNat (txAccSpecs c metas signers).length)
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
    ck.mid ck.slotIdx ck.curSlot shortfall ck.mode ck.side rawClose
    (sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital))
    (sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) ck.slotIdx + LegOff.lockedMm))
    (sSet.stackSp - 8 - 40) liqFee sPreFee = .ok () sPost

private theorem op12_to_prefee
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState}
    (hRun : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    Nonempty (Op12PreFee df c metas signers ix sPost) := by
  obtain ⟨ck⟩ := op12_to_clk hB hRun
  rcases (bind_ok_iff ..).mp ck.hSettleRun with ⟨shortfall, sSet, hSet, hRun⟩
  have hSetSpec := kernel_settleAndRefreshLeg_spec _ _ _ ck.slotIdx ck.curSlot shortfall _ ck.sClk sSet ck.hdV ck.hmV ck.hfV ck.hIdx ck.hDisjDM ck.hDisjDP ck.hDisjMP (ck.hClkRoom.mono (by decide)) hSet
  have hSetMem := hSetSpec.1; have hSetSt := hSetSpec.2.1
  clear hSetSpec
  have hSetRoom : StackRoom sSet 4000 := hSetSt.room_after (need := 4000) (ck.hClkRoom.mono (by decide))
  obtain ⟨sPreFee, liqFee, hPreAcc, hPreRoom, hPreCpi, hFeeBnd, hCapPre, hLkPre, hRun⟩ :=
    op12_after_settle_step ck.hmV ck.hfV ck.hIdx hSetRoom hRun
  have hPreOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x) →
      sPreFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx hNo => by
    have hSep := stack_le_accLo; have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
    rw [hPreAcc x hNSt]
    rw [hSetMem x (fun hr => hr.elim hNSt fun hs => by
      rcases settleRefreshFootprint_sub_accts ck.hdV ck.hmV ck.hfV ck.hIdx hs with h | h | h
      · exact hNo (Or.inl h)
      · exact hNo (Or.inr (Or.inl h))
      · exact hNo (Or.inr (Or.inr h))), ck.hClkMem x hx]
  exact ⟨{
    ck := ck, shortfall := shortfall, rawClose := _, liqFee := liqFee, sSet := sSet, sPreFee := sPreFee,
    hSet := hSet, hPreAcc := hPreAcc, hPreRoom := hPreRoom, hPreCpi := hPreCpi, hFeeBnd := hFeeBnd,
    hCapPre := hCapPre, hLkPre := hLkPre, hPreOut := hPreOut, hFeeRun := hRun }⟩

private theorem op12_preamble
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c) {sPost : SvmState}
    (hRun : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    Nonempty (Op12PostFee df pflKeys c metas signers ix sPost) := by
  obtain ⟨pf0⟩ := op12_to_prefee hB hRun
  let ck := pf0.ck
  have h0 := ck.h0; have h1 := ck.h1; have h2 := ck.h2; have h3 := ck.h3; have h4 := ck.h4; have h5 := ck.h5; have h6 := ck.h6
  have hnd0 := ck.hnd0; have hnd1 := ck.hnd1; have hnd2 := ck.hnd2; have hnd3 := ck.hnd3; have hnd4 := ck.hnd4; have hnd5 := ck.hnd5; have hnd6 := ck.hnd6
  have hDGet := ck.hDGet; have hDSz := ck.hDSz; have hMGet := ck.hMGet; have hMSz := ck.hMSz; have hPGet := ck.hPGet; have hPSz := ck.hPSz
  have hdV := ck.hdV; have hmV := ck.hmV; have hfV := ck.hfV
  have hDisjDM := ck.hDisjDM; have hDisjDP := ck.hDisjDP; have hDisjMP := ck.hDisjMP
  have hIdx := ck.hIdx; have hClkMem := ck.hClkMem; have hAgreeClk := ck.hAgreeClk
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key
  let k3 := (metas[3]'h3).key; let k5 := (metas[5]'h5).key
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  let sClk := ck.sClk; let sSet := pf0.sSet; let sPreFee := pf0.sPreFee
  let slotIdx := ck.slotIdx; let curSlot := ck.curSlot; let shortfall := pf0.shortfall; let rawClose := pf0.rawClose; let liqFee := pf0.liqFee
  have hdLo : ACC_MEM_LO.toNat ≤ dData.toNat := by
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
    have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
    dsimp only [dData, specs]; rw [hDP0]; have := hI0.1; omega
  have hmLo : ACC_MEM_LO.toNat ≤ mData.toNat := by
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
    dsimp only [mData, specs]; rw [hDP1]; have := hI1.1; omega
  have hfLo : ACC_MEM_LO.toNat ≤ fData.toNat := by
    have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
    have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; omega)
    dsimp only [fData, specs]; rw [hDP2]; have := hI2.1; omega
  have hSet := pf0.hSet
  have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot shortfall _ sClk sSet hdV hmV hfV hIdx hDisjDM hDisjDP hDisjMP (ck.hClkRoom.mono (by decide)) hSet
  have hSetMem := hSetSpec.1; have hSetStatus := hSetSpec.2.2.2.2.2.2.2.2.2.2.1
  clear hSetSpec
  have hMStSet : sSet.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨ sSet.readU8 (mData + MktOff.status) = STATUS_WINDDOWN := by
    have hActC : sClk.readU8 (mData + MktOff.status) = STATUS_ACTIVE :=
      (hAgreeClk.2.1 _ (hmV.inSpan_sub (w := 1) (by decide) legSlot_in1)).trans ck.hMStActPre
    rcases hSetStatus with h | ⟨_, _, _, h⟩; exact Or.inl (h.trans hActC); exact Or.inr h
  have hPreAcc := pf0.hPreAcc
  have hDisjSR := settleRefresh_hdr_disj (ab := ck.mode == 0) hdV hmV hfV hIdx hDisjDM hDisjDP hDisjMP
  have hSetHdr : ∀ x, inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x ∨
      inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x ∨ inSpan (mData + MktOff.marketId) 8 x ∨
      inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x → sPreFee.mem x = sPre.mem x := fun x hx => by
    have hSep := stack_le_accLo
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      rcases hx with h | h | h | h | h | h | h
      · exact Nat.le_trans hdLo (hdV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hdLo (hdV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hmLo (hmV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hmLo (hmV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hmLo (hmV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hfLo (hfV.inSpan_sub (by decide) h).1
      · exact Nat.le_trans hfLo (hfV.inSpan_sub (by decide) h).1
    have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
    have hNSr : ¬ MemStackOr (SettleRefreshFootprint dData mData fData slotIdx (ck.mode == 0)) x := fun hr => hr.elim hNSt fun hs => by
      rcases hx with h | h | h | h | h | h | h
      · exact hDisjSR.1 x (Or.inl h) hs
      · exact hDisjSR.1 x (Or.inr h) hs
      · exact hDisjSR.2.1 x (Or.inl h) hs
      · exact hDisjSR.2.1 x (Or.inr (Or.inl h)) hs
      · exact hDisjSR.2.1 x (Or.inr (Or.inr (Or.inl h))) hs
      · exact hDisjSR.2.2 x (Or.inl h) hs
      · exact hDisjSR.2.2 x (Or.inr h) hs
    rw [hPreAcc x hNSt, hSetMem x hNSr, hClkMem x hxLo]
  have hZPreFee : k0 = df.dexKey → SvmPflSlotsZeroClean fData sPreFee := fun hk0 => by
    have hZClk := (svm_pfl_pre_bridge hB h2 hnd2 hPGet hPSz hAgreeClk.2.2).2.2.2.2.1 (hInv.2.2.2.2.1 k2 ck.fPre hPGet ck.hLiveP (ck.hDexP.trans hk0)).2.1
    have hStepS := settleAndRefreshLeg_step k1 (sClk.readU64 (mData + MktOff.marketId)) hdV hmV hfV hIdx hDisjDM hDisjDP hDisjMP (ck.hClkRoom.mono (by decide)) hZClk
      (fun _ => ⟨ck.hMktClk, ck.hMidClk.trans ck.hMidEqClk⟩) hSet
    have hStepP := SvmMktStep.of_accMem k1 (sClk.readU64 (mData + MktOff.marketId)) hdV hmV
      (fun f hf => by cases List.mem_singleton.mp hf; exact hfV) hStepS.zClean hPreAcc
    exact hStepP.zClean _ (by dsimp only [fData, specs]; simp)
  have hLpV := legPtrAt_spanValid hfV hIdx
  have hActPreFee : sPreFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 := by
    have hSep := stack_le_accLo
    have hActLo := Nat.le_trans hfLo (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide) legSlot_in1)).1
    have hPreA : sPreFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = sSet.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) :=
      hPreAcc _ (by dsimp only [fData, specs, slotIdx]; omega)
    rw [hPreA, (settleAndRefreshLeg_preserves_slot_fields hdV hmV hfV hIdx hDisjDM hDisjDP hDisjMP (ck.hClkRoom.mono (by decide)) hSet).1]
    exact ck.hActClk
  have hMidPreFee : sPreFee.readU64 (mData + MktOff.marketId) = sPre.readU64 (mData + MktOff.marketId) :=
    readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hSetHdr x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
  have hStepClk : k0 = df.dexKey → SvmMktStep dData mData k1 (sPre.readU64 (mData + MktOff.marketId)) [fData] sPre sPreFee := fun hk0 => by
    have hZ0 := (svm_pfl_pre_bridge (progId := df.percProgId) (s := sPre) hB h2 hnd2 hPGet hPSz (fun _ _ => rfl)).2.2.2.2.1 (hInv.2.2.2.2.1 k2 ck.fPre hPGet ck.hLiveP (ck.hDexP.trans hk0)).2.1
    have hS0C : SvmMktStep dData mData k1 (sPre.readU64 (mData + MktOff.marketId)) [fData] sPre ck.sClk :=
      SvmMktStep.of_accMem k1 (sPre.readU64 (mData + MktOff.marketId)) hdV hmV (fun _ hf => by cases List.mem_singleton.mp hf; exact hfV) (fun _ hf => by cases List.mem_singleton.mp hf; exact hZ0) ck.hClkAcc
    have hS_S : SvmMktStep dData mData k1 (sPre.readU64 (mData + MktOff.marketId)) [fData] ck.sClk sSet :=
      settleAndRefreshLeg_step k1 (sPre.readU64 (mData + MktOff.marketId)) hdV hmV hfV hIdx hDisjDM hDisjDP hDisjMP (ck.hClkRoom.mono (by decide))
        (hS0C.zClean _ (by dsimp only [fData, specs]; simp)) (fun _ => ⟨ck.hMktClk, ck.hMidClk.trans (ck.hMidEqClk.trans (readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
          fun x hx => hClkMem x (Nat.le_trans hmLo (hmV.inSpan_sub (by decide) hx).1)))⟩) hSet
    have hS_P : SvmMktStep dData mData k1 (sPre.readU64 (mData + MktOff.marketId)) [fData] sSet sPreFee :=
      SvmMktStep.of_accMem k1 (sPre.readU64 (mData + MktOff.marketId)) hdV hmV (fun _ hf => by cases List.mem_singleton.mp hf; exact hfV)
        hS_S.zClean hPreAcc
    exact hS0C.trans (hS_S.trans hS_P)
  have hSlotPreFee : k0 = df.dexKey →
      readPubkey sPreFee (Program.legPtrAt fData slotIdx + LegOff.market) = k1 ∧
      sPreFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = sPreFee.readU64 (mData + MktOff.marketId) := fun hk0 => by
    have hSPre : readPubkey sPre (Program.legPtrAt fData slotIdx + LegOff.market) = k1 ∧
        sPre.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = sPre.readU64 (mData + MktOff.marketId) :=
      ⟨(readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
          fun x hx => (hClkMem x (Nat.le_trans hfLo (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (off := LegOff.market) (w := 32) (by decide) hx)).1)).symm).trans ck.hMktClk,
       (readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.marketId) (w := 8) (by decide) (by decide)).2.1
          fun x hx => (hClkMem x (Nat.le_trans hfLo (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (off := LegOff.marketId) (w := 8) (by decide) hx)).1)).symm).trans
          (ck.hMidClk.trans (ck.hMidEqClk.trans (readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
            fun x hx => hAgreeClk.2.1 x (hmV.inSpan_sub (by decide) hx))))⟩
    have hSlot' := (hStepClk hk0).slot_id_of_act (by dsimp only [fData, specs]; simp) hIdx hActPreFee hSPre
    exact ⟨hSlot'.1, hSlot'.2.trans hMidPreFee.symm⟩
  have hFeeRun' := pf0.hFeeRun
  unfold op12PreFeeTail at hFeeRun'
  have ⟨sFee, hFeeStep, hFeeRoom, hFeeOut, hFeeHdr, hFeeSpl, hFeeSlot, hRun⟩ :=
    op12_fee_step (h3 := h3) (h4 := h4) (h5 := h5) (h6 := h6) hB hnd0 hnd1 hnd2 hnd3 hnd4 hnd5 hnd6 hDGet hDSz hMGet hMSz hPGet hPSz hdV hmV hfV
      hDisjDM hDisjDP hDisjMP ck.hTokKey hIdx pf0.hPreRoom (pf0.hPreCpi.trans (ck.hClkCpi ▸ SvmProofKit.settleAndRefreshLeg_cpiHandler dData mData fData slotIdx curSlot shortfall _ sClk sSet hSet))
      pf0.hPreOut pf0.hFeeBnd pf0.hCapPre pf0.hLkPre hZPreFee hActPreFee hSlotPreFee
      (jp := op12Tail (UInt64.ofNat (txAccSpecs c metas signers).length)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
        (sSet.stackSp - 8 - 40) ck.mid ck.slotIdx ck.curSlot rawClose shortfall ck.mode ck.side)
      hFeeRun'
  have hPreOut := pf0.hPreOut
  have hFeePre : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x ∨
         (liqFee > 0 ∧ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) 65 x ∨
           inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) 8 x ∨
           inSpan (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset) 8 x ∨
           inSpan (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset) 8 x))) →
      sFee.mem x = sPre.mem x := fun x hx hNo =>
    (hFeeOut x hx hNo).trans (hPreOut x hx fun h => hNo (h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))))
  have hFeeHdrPre : ∀ x, inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x ∨
      inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x ∨ inSpan (mData + MktOff.marketId) 8 x ∨
      inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x → sFee.mem x = sPre.mem x := by
    intro x hx
    refine Eq.trans (hFeeHdr x ?_) (hSetHdr x hx)
    rcases hx with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  have hFeeSt01 : sFee.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨ sFee.readU8 (mData + MktOff.status) = STATUS_WINDDOWN := by
    have hEq := hFeeHdr _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl legSlot_in1))))))
    have hPreEq : sPreFee.readU8 (mData + MktOff.status) = sSet.readU8 (mData + MktOff.status) := by
      have hSep := stack_le_accLo
      have hStLo := Nat.le_trans hmLo (hmV.inSpan_sub (off := MktOff.status) (w := 1) (by decide) legSlot_in1).1
      exact hPreAcc _ (by dsimp only [mData, specs]; omega)
    change sFee.mem (mData + MktOff.status) = _ ∨ sFee.mem (mData + MktOff.status) = _
    rw [hEq, show sPreFee.mem (mData + MktOff.status) = sPreFee.readU8 (mData + MktOff.status) from rfl, hPreEq]
    exact hMStSet
  have hMidFee : sFee.readU64 (mData + MktOff.marketId) = sPre.readU64 (mData + MktOff.marketId) :=
    readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hFeeHdrPre x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
  have hFeeSlot' : k0 = df.dexKey → sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 ∧
      readPubkey sFee (Program.legPtrAt fData slotIdx + LegOff.market) = k1 ∧
      sFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = sFee.readU64 (mData + MktOff.marketId) := fun hk0 =>
    ⟨(hFeeSlot hk0).1, (hFeeSlot hk0).2.1, (hFeeSlot hk0).2.2.trans (hMidPreFee.trans hMidFee.symm)⟩
  have hDFzPre : sPre.readU32 (dData + 0) = MAGIC_DEX ∧ sPre.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId ck.dPre :=
    ⟨(serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h0 hnd0 hDGet 0 (by rw [hDSz]; decide)).trans ck.hDMag,
     by unfold acctDexNextMarketId; exact serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h0 hnd0 hDGet DexOff.nextMarketId (by rw [hDSz]; decide)⟩
  have hMFzPre : sPre.readU32 (mData + 0) = MAGIC_MARKET ∧ readPubkey sPre (mData + MktOff.dex) = k0 :=
    ⟨(serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h1 hnd1 hMGet 0 (by rw [hMSz]; decide)).trans ck.hMMag,
     by have hDx := ck.hDexM; dsimp only [k0]; rw [← hDx]; unfold acctMktDex; exact serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.dex (by rw [hMSz]; decide)⟩
  have hPFzPre : sPre.readU32 (fData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPre (fData + PflOff.dex) = k0 :=
    ⟨(serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h2 hnd2 hPGet 0 (by rw [hPSz]; decide)).trans ck.hPMag,
     by have hDx := ck.hDexP; dsimp only [k0]; rw [← hDx]; unfold acctPflDex; exact serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h2 hnd2 hPGet PflOff.dex (by rw [hPSz]; decide)⟩
  have hMidEqFee : sFee.readU64 (mData + MktOff.marketId) = ck.mid :=
    hMidFee.trans (ck.hMidEqClk.trans (readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
      (fun x hx => hAgreeClk.2.1 x (hmV.inSpan_sub (off := MktOff.marketId) (w := 8) (by decide) hx)))).symm
  exact ⟨{
    h0 := h0, h1 := h1, h2 := h2, h3 := h3, h5 := h5, h6 := h6,
    hnd0 := hnd0, hnd1 := hnd1, hnd2 := hnd2, hnd3 := hnd3, hnd5 := hnd5, hnd6 := hnd6,
    hWrt0 := ck.hWrt0, hWrt1 := ck.hWrt1, hWrt2 := ck.hWrt2,
    dPre := ck.dPre, mPre := ck.mPre, fPre := ck.fPre,
    hDGet := hDGet, hDSz := hDSz, hLiveD := ck.hLiveD,
    hMGet := hMGet, hMSz := hMSz, hLiveM := ck.hLiveM,
    hPGet := hPGet, hPSz := hPSz, hLiveP := ck.hLiveP,
    hDexM := ck.hDexM, hDexP := ck.hDexP, hdV := hdV, hmV := hmV, hfV := hfV,
    hDisjDM := hDisjDM, hDisjDP := hDisjDP, hDisjMP := hDisjMP,
    shortfall := shortfall, mid := ck.mid, slotIdx := slotIdx, curSlot := curSlot, rawClose := rawClose,
    freshCtx := sSet.stackSp - 8 - 40, liqFee := liqFee, side := ck.side, mode := ck.mode, sPreFee := sPreFee, sFee := sFee,
    hIdx := hIdx, hPreOut := hPreOut, hStepClk := hStepClk, hFeeStep := hFeeStep,
    hFeeRoom := hFeeRoom, hFeeOut := hFeeOut, hFeePre := hFeePre, hFeeHdrPre := hFeeHdrPre,
    hFeeSt01 := hFeeSt01, hMidFee := hMidFee, hMidEqFee := hMidEqFee, hMidPreFee := hMidPreFee, hFeeSlot' := hFeeSlot',
    hFeeSpl := hFeeSpl, hDFzPre := hDFzPre, hMFzPre := hMFzPre, hPFzPre := hPFzPre, hTailRun := hRun }⟩

theorem op12_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hSideAny : ∃ ks, ChainAllMktsSideRawSumInv df (commitTx c metas signers sPost) ks)
    (hCoh' : ChainAllPflLegCoherent df (commitTx c metas signers sPost))
    (hRun : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  obtain ⟨pf⟩ := op12_preamble hB hInv hRun
  have hTail := pf.hTailRun
  unfold op12Tail at hTail
  have hSplSz : pf.liqFee > 0 → (c.acctOrEmpty (metas[5]'pf.h5).key).data.size = 165 ∧ (c.acctOrEmpty (metas[3]'pf.h3).key).data.size = 165 := fun hF =>
    ⟨(pf.hFeeSpl hF).2.2.1, (pf.hFeeSpl hF).2.2.2⟩
  by_cases hMode : (pf.mode == 1) = true
  · simp only [hMode, ↓reduceIte] at hTail
    obtain ⟨sBr, h7m, lPre, hnd7, hWrt7, hLGet, hLiveL, hDexL, hStepBr, hBrRoom, hBrOut, hBrHdr, hTail⟩ :=
      op12_mode1_step (h6 := pf.h6) hB pf.hnd0 pf.hnd1 pf.hnd2 pf.hnd3 pf.hnd5 pf.hnd6 pf.hDGet pf.hDSz pf.hMGet pf.hMSz pf.hPGet pf.hPSz
        pf.hdV pf.hmV pf.hfV pf.hDisjDM pf.hDisjDP pf.hDisjMP (pf.hFeeRoom.mono (by decide)) pf.hMidEqFee hSplSz pf.hFeePre
        (fun hk0 => (pf.hFeeStep hk0).zClean _ (by simp)) (fun pK p hA hL hD => (hInv.2.2.2.2.1 pK p hA hL hD).2.1) hTail
    exact op12_mode1_finish hB hInv hGlob' hSideAny hCoh' pf.hnd0 pf.hnd1 pf.hnd2 pf.hnd3 pf.hnd5 hnd7 pf.hWrt0 pf.hWrt1 pf.hWrt2 hWrt7
      pf.hDGet pf.hLiveD pf.hMGet pf.hLiveM pf.hPGet pf.hLiveP hLGet hLiveL pf.hDexM pf.hDexP hDexL pf.hdV pf.hmV pf.hfV pf.hDisjDM pf.hDisjDP pf.hDisjMP
      pf.hIdx pf.hPreOut pf.hStepClk pf.hFeeStep pf.hFeeOut pf.hFeePre pf.hFeeHdrPre pf.hFeeSt01 pf.hMidFee pf.hMidPreFee pf.hFeeSlot' pf.hFeeSpl
      pf.hDFzPre pf.hMFzPre pf.hPFzPre (fun hk0 => pf.hMidEqFee ▸ hStepBr hk0) hBrRoom hBrOut hBrHdr hTail
  · simp only [hMode, Bool.false_eq_true, ↓reduceIte] at hTail
    obtain ⟨sBr, hStepBr, hBrRoom, hBrOut, hBrHdr, hTail⟩ :=
      op12_mode0_step (metas[1]'pf.h1).key (pf.sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
        pf.hdV pf.hmV pf.hfV pf.hDisjDM pf.hDisjDP pf.hDisjMP (pf.hFeeRoom.mono (by decide)) (fun _ => trivial) hTail
    exact op12_mode0_finish hB hInv hGlob' hSideAny hCoh' pf.hnd0 pf.hnd1 pf.hnd2 pf.hnd3 pf.hnd5 pf.hWrt0 pf.hWrt1 pf.hWrt2
      pf.hDGet pf.hLiveD pf.hMGet pf.hLiveM pf.hPGet pf.hLiveP pf.hDexM pf.hDexP pf.hdV pf.hmV pf.hfV pf.hDisjDM pf.hDisjDP pf.hDisjMP
      pf.hIdx pf.hStepClk pf.hFeeStep pf.hFeePre pf.hFeeHdrPre pf.hFeeSt01 pf.hMidFee pf.hMidPreFee pf.hFeeSlot' pf.hFeeSpl
      pf.hDFzPre pf.hMFzPre pf.hPFzPre hStepBr hBrRoom hBrOut hBrHdr hTail


end Percolator.Verify.WindDownReachability
