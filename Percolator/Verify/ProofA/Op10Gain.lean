/-
  Percolator.Verify.ProofA.Op10Gain — Proof A Rules 5 & 6 (`settleAndRefreshLeg` & `Op 10`
  exact `K_SCALE` gain credited, full 1:1 payout, & `ChainPnlSolvent` pot-cover discharge).
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import Percolator.Verify.ProofA.Shared
import Percolator.Verify.T10Rounding
import Percolator.Verify.ChainPnlSolvent

namespace Percolator.Verify.ProofA_ExactRules

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs

open Percolator.Verify.ProofA.Shared

private theorem if_sol_false {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    {s s' : SvmState} {r : α} (hc : ¬ c) (h : (if c then a else b) s = .ok r s') :
    b s = .ok r s' := by
  by_cases h' : c
  · exact absurd h' hc
  · simp only [h', ↓reduceIte] at h; exact h


/-- **Proof A, Rule 5 (`proofA_settle_exact_gain_credited_k_scale`)**:
    Function-level theorem directly on compiled `Program.settleAndRefreshLeg` (no `forceHaircut`):
    whenever `side ≠ SIDE_FLAT ∧ 0 < rawB ∧ entryK < kSide` and no `u64` saturation occurs
    (`posPnl0 + exactGain < 2^64 ∧ curTot + exactGain < 2^64`):
    1. Exact `rawGain = ⌊rawB * (kSide - entryK) / (POS_SCALE * K_SCALE)⌋` is credited (`=`, both `≤` and `≥`)
       to `posPnl` and `Mkt.totalPosPnl` right before `realizeWinnerPnl` (`sMid`),
    2. Across the full `settleAndRefreshLeg` call (`s → s'`), `sf = 0`, `lp.entryK' = kSide`, and total gain
       is conserved exact (`posPnl' + realized = posPnl0 + exactGain` and `totalPosPnl' + realized = curTot + exactGain`),
    3. When non-active (`status ≠ STATUS_ACTIVE`), `realized = 0`, `posPnl' = posPnl0 + exactGain`,
       and `totalPosPnl' = curTot + exactGain`; when active with pot covering claims (`curTot + exactGain ≤ rPool`),
       `posPnl' = 0`, `realized = posPnl0 + exactGain`, and `totalPosPnl' + (posPnl0 + exactGain) = curTot + exactGain`,
    4. Exact rational floor sandwich and `T10.change3_k_scale_unreduced_exact` unreduced equivalence. -/
theorem proofA_settle_exact_gain_credited_k_scale
    (dData mData fData slotIdx curSlot sf : UInt64) (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hSet : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
    let posPnl0 := (s.readU64 (lp + LegOff.posPnl)).toNat
    let curTot := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let rPool := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let dK := kSide.toNat - entryK.toNat
    let exactGain := floorMulDiv rawB.toNat dK (POS_SCALE.toNat * K_SCALE.toNat)
    let realized := ((s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat) -
                    ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (side ≠ SIDE_FLAT → 0 < rawB.toNat → entryK.toNat < kSide.toNat →
      posPnl0 + exactGain < 2 ^ 64 → curTot + exactGain < 2 ^ 64 →
      sf = 0 ∧
      s'.readU64 (lp + LegOff.entryK) = kSide ∧
      (s'.readU64 (lp + LegOff.posPnl)).toNat + realized = posPnl0 + exactGain ∧
      (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + realized = curTot + exactGain ∧
      (∃ (posPnlMid : UInt64) (sMid : SvmState),
        posPnlMid.toNat = posPnl0 + exactGain ∧
        (sMid.readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + exactGain ∧
        (do let posPnl2 ← Program.realizeWinnerPnl dData mData fData posPnlMid
            storeU64 lp LegOff.posPnl posPnl2
            Program.syncLegMargins mData fData slotIdx curSlot
            return (0 : UInt64)) sMid = .ok sf s') ∧
      (s.readU8 (mData + MktOff.status) ≠ STATUS_ACTIVE →
        realized = 0 ∧
        (s'.readU64 (lp + LegOff.posPnl)).toNat = posPnl0 + exactGain ∧
        (s'.readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + exactGain) ∧
      (s.readU8 (mData + MktOff.status) = STATUS_ACTIVE → posPnl0 ≤ curTot → curTot + exactGain ≤ rPool →
        (s'.readU64 (lp + LegOff.posPnl)).toNat = 0 ∧
        realized = posPnl0 + exactGain ∧
        (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (posPnl0 + exactGain) = curTot + exactGain) ∧
       (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
         (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat) ∧
    (entryK.toNat < kSide.toNat →
      exactGain * (POS_SCALE.toNat * K_SCALE.toNat) ≤ rawB.toNat * dK ∧
      rawB.toNat * dK < (exactGain + 1) * (POS_SCALE.toNat * K_SCALE.toNat)) ∧
    (∀ deltaP : Nat, floorMulDiv rawB.toNat (deltaP * K_SCALE.toNat) (POS_SCALE.toNat * K_SCALE.toNat) =
      floorMulDiv rawB.toNat deltaP POS_SCALE.toNat) ∧
    (∀ oi rSide deltaP : Nat, 0 < oi → oi ≤ rSide →
      let dKWin  := (deltaP * K_SCALE.toNat * oi) / rSide
      let dKLose := (deltaP * K_SCALE.toNat * oi + rSide - 1) / rSide
      dKWin ≤ dKLose ∧ dKLose ≤ dKWin + 1) := by
  intro lp side rawB entryK kSide posPnl0 curTot rPool dK exactGain realized
  refine ⟨fun hSide hRaw hWin hNoSatP hNoSatT => ?_, fun _ => ?_,
    fun deltaP => (T10.change3_k_scale_unreduced_exact rawB.toNat 1 deltaP).2.2.1,
    fun oi rSide deltaP hOi hLe => ?_⟩
  · have hLpV := legPtrAt_spanValid hf hIdx
    have hHdrV : SpanValid fData PflOff.headerSize :=
      ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
    have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
    have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
    have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
    have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
    have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
    have hOpenB : (side != SIDE_FLAT && decide (rawB > 0)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact ⟨hSide, UInt64.lt_iff_toNat_lt.mp hRaw⟩
    have hWinB : kSide > entryK := UInt64.lt_iff_toNat_lt.mpr hWin
    have hPeel := hSet
    unfold Program.settleAndRefreshLeg at hPeel
    have hPeel := bind_loadU8_ok hPeel
    have hPeel := bind_loadU64_ok hPeel
    have hPeel := bind_loadU64_ok hPeel
    dsimp only [side, rawB, kSide, entryK, lp] at hOpenB hWinB
    simp only [hOpenB, ↓reduceIte] at hPeel
    have hPeel := bind_loadU64_ok hPeel
    have hPeel := bind_loadU64_ok hPeel
    simp only [hWinB, ↓reduceIte] at hPeel
    rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨rawGain, sA, hMul, hPeel⟩
    rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨ppMid, sB, hCred, hPeel⟩
    rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sMid, hWek, hTail⟩
    rw [storeU64_ok_iff] at hWek; subst sMid
    let posPnlMid := ppMid
    have hPpMidEq : ppMid = posPnlMid := rfl
    have hSubNat : (kSide - entryK).toNat = dK := u64_sub_toNat_noWrap (by omega)
    have hGainCombined : (do
        let rg ← Program.mulDiv64Sat rawB (kSide - entryK) (POS_SCALE * K_SCALE)
        Program.creditSatGain mData (s.readU64 (lp + LegOff.posPnl)) rg) s = .ok ppMid sB := by
      rw [bind_ok_iff]; exact ⟨rawGain, sA, hMul, hCred⟩
    have hT10 := T10.compiled_settleGain_k_scale_exact mData (s.readU64 (lp + LegOff.posPnl)) rawB (kSide - entryK) ppMid s sB
      (by have := hSp.1; omega) (by have := hm.2; omega) (by have := hm.1; have := hSp.2; omega) hGainCombined
    rw [hSubNat] at hT10
    have ⟨hPpMid, hTotMid⟩ := hT10.2.2 hNoSatP hNoSatT
    have hScaleMul : (POS_SCALE * K_SCALE).toNat = POS_SCALE.toNat * K_SCALE.toNat := by decide
    try rw [hScaleMul] at hPpMid
    try rw [hScaleMul] at hTotMid
    change ppMid.toNat = posPnl0 + exactGain at hPpMid
    change (sB.readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + exactGain at hTotMid
    have ⟨_, hAccA, hStA⟩ := mulDiv64Sat_spec rawB (kSide - entryK) (POS_SCALE * K_SCALE) rawGain s sA (hSp.mono (by omega)) (by decide) hMul
    have ⟨_, _, _, hSpB, hMemB⟩ := creditSatGain_spec mData (s.readU64 (lp + LegOff.posPnl)) rawGain ppMid sA sB hm hCred
    have hSpMid : StackRoom (sB.writeU64 (lp + LegOff.entryK) kSide) 48 := by
      have h1 : StackStep s sB 8 := by unfold StackStep at hStA ⊢; rw [hSpB]; exact hStA
      exact h1.room_after (need := 48) hSp
    have hOutB : memEqOutside sB.mem s.mem (MemStackOr (inSpan (mData + MktOff.totalPosPnl) 8)) := fun x hx => by
      rw [hMemB x (fun hin => hx (Or.inr hin)), hAccA x (fun hin => hx (Or.inl hin))]
    have hOutMid : memEqOutside (sB.writeU64 (lp + LegOff.entryK) kSide).mem s.mem
        (MemStackOr (fun x => inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (lp + LegOff.entryK) 8 x)) := fun x hx => by
      rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) (fun hin => hx (Or.inr (Or.inr hin))),
          hOutB x (fun hin => hx (hin.elim Or.inl (fun hr => Or.inr (Or.inl hr))))]
    have hEqMidM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
        (sB.writeU64 (lp + LegOff.entryK) kSide).readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' hdj =>
      hm.memEqOutside_readU64 hf' hOutMid fun x hx hr => hr.elim (spanValid_field_disj hm hf' (by decide) hdj hx)
        (fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hm.inSpan_sub hf' hx))
    have hMidTot : ((sB.writeU64 (lp + LegOff.entryK) kSide).readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + exactGain := by
      rw [readU64_eq_of_memEqRange (hNW_M MktOff.totalPosPnl (by decide)) fun x hx =>
            mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
              not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hm.inSpan_sub (by decide) hx)]
      exact hTotMid
    have hMidSt : (sB.writeU64 (lp + LegOff.entryK) kSide).readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
      have hInSt : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) := ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
      exact hm.memEqOutside_readU8 (by decide) hOutMid fun hr => hr.elim
        (spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt)
        (fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hm.inSpan_sub (by decide) hInSt))
    have hMidCap : (sB.writeU64 (lp + LegOff.entryK) kSide).readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
      hf.memEqOutside_readU64 (by decide) hOutMid fun x hx hr => hr.elim
        (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)
        (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx))
    have hMidLock : (sB.writeU64 (lp + LegOff.entryK) kSide).readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
      hf.memEqOutside_readU64 (by decide) hOutMid fun x hx hr => hr.elim
        (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)
        (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx))
    have hMidEK : (sB.writeU64 (lp + LegOff.entryK) kSide).readU64 (lp + LegOff.entryK) = kSide := SvmState.readU64_writeU64_same _ _ _
    -- Peel tail: `realizeWinnerPnl` → `storeU64 posPnl` → `syncLegMargins` → `return 0`
    have hTail' := hTail
    rw [bind_ok_iff] at hTail'; rcases hTail' with ⟨pp2, sR, hReal, hTail'⟩
    rw [bind_ok_iff] at hTail'; rcases hTail' with ⟨_, sW, hStW, hTail'⟩
    rw [storeU64_ok_iff] at hStW; subst sW
    rw [bind_ok_iff] at hTail'; rcases hTail' with ⟨_, sSy, hSync, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, rfl⟩
    have hRSpec := kernel_realizeWinnerPnl_spec dData mData fData ppMid pp2 (sB.writeU64 (lp + LegOff.entryK) kSide) sR
      hd hm hf hDM hDF hMF (hSpMid.mono (by omega)) hReal
    rcases hRSpec with ⟨hMR, hStR, _, _, _, _, _, _, hNonActR, _, _, _, _, _, _⟩
    have hRT10 := T10.compiled_realizeWinnerPnl_exact_payout_and_fronting_guards dData mData fData ppMid pp2
      (sB.writeU64 (lp + LegOff.entryK) kSide) sR
      (by have := hSpMid.1; omega) (by have := hd.1; have := hSpMid.2; omega)
      (by have := hm.1; have := hSpMid.2; omega) (by have := hf.1; have := hSpMid.2; omega)
      (by have := hd.2; omega) (by have := hm.2; omega) (by have := hf.2; omega)
      (by unfold spansDisjoint at hDM; exact hDM)
      (by unfold spansDisjoint at hDF; exact hDF)
      (by unfold spansDisjoint at hMF; exact hMF) hReal
    have hSpR : StackRoom (sR.writeU64 (lp + LegOff.posPnl) pp2) 40 := hStR.room_after (need := 40) hSpMid
    have ⟨hMSy, _, hCapSy⟩ := kernel_syncLegMargins_spec mData fData slotIdx curSlot _ s' hf hIdx (hSpR.mono (by omega)) hSync
    have hIdSy := kernel_syncLegMargins_preserves_leg_id mData fData slotIdx curSlot _ s' hf hIdx (hSpR.mono (by omega)) hSync
    have hPosPnlSy := (syncLegMargins_exact_mm_and_cap_lock mData fData slotIdx curSlot _ s' hm hf hIdx hMF (hSpR.mono (by omega)) hSync).2.2.2
    -- Preserve `entryK` across `realizeWinnerPnl` → `storeU64 posPnl` → `syncLegMargins`
    have hREK : sR.readU64 (lp + LegOff.entryK) = kSide := by
      rw [← hMidEK]
      exact hLpV.memEqOutside_readU64 (by decide) hMR fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
    have hEK' : s'.readU64 (lp + LegOff.entryK) = kSide := by
      rw [hIdSy.2.2.2.2, readU64_eq_of_memEqRange (hNW_L LegOff.entryK (by decide)) fun x hx =>
            mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx), hREK]
    -- Preserve `mData.totalPosPnl` from `sR` to `s'`
    have hTotR_to_s' : s'.readU64 (mData + MktOff.totalPosPnl) = sR.readU64 (mData + MktOff.totalPosPnl) := by
      rw [hm.memEqOutside_readU64 (by decide) hMSy fun x hx hr => by
            rcases hr with h | h | h | h | h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub (by decide) hx),
          readU64_eq_of_memEqRange (hNW_M MktOff.totalPosPnl (by decide)) fun x hx =>
            mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
              not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub (by decide) hx)]
    have hRLock : sR.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := by
      rw [← hMidLock]
      exact hf.memEqOutside_readU64 (by decide) hMR fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
    have hWCap : (sR.writeU64 (lp + LegOff.posPnl) pp2).readU64 (fData + PflOff.capital) = sR.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
        mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) fun hin =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)
    have hWLock : (sR.writeU64 (lp + LegOff.posPnl) pp2).readU64 (fData + PflOff.totalLockedMm) = sR.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) fun hin =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)
    have hRealizedEq : realized = (sR.readU64 (fData + PflOff.capital)).toNat - (s.readU64 (fData + PflOff.capital)).toNat := by
      dsimp only [realized]; rw [hCapSy, hWCap, hWLock, hRLock]; omega
    have hPosPnl' : s'.readU64 (lp + LegOff.posPnl) = pp2 := by
      rw [hPosPnlSy, readU64_eq_of_memEqRange (hNW_L LegOff.posPnl (by decide)) fun x hx => rfl, SvmState.readU64_writeU64_same]
    have ⟨hCapLeR, _, hRealPay, hRealTot⟩ := realizeWinnerPnl_exact_eq dData mData fData ppMid pp2
      (sB.writeU64 (lp + LegOff.entryK) kSide) sR hd hm hf hDM hDF hMF (hSpMid.mono (by omega)) hReal
    rw [hMidCap] at hCapLeR hRealPay hRealTot
    rw [hMidTot] at hRealTot
    have hRP_eq : (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + realized = curTot + exactGain := by
      rw [hTotR_to_s', hRealizedEq]; omega
    have hPP_eq : (s'.readU64 (lp + LegOff.posPnl)).toNat + realized = posPnl0 + exactGain := by
      rw [hPosPnl', hRealizedEq, ← hPpMid]; exact hRealPay
    refine ⟨rfl, hEK', hPP_eq, hRP_eq, ⟨ppMid, sB.writeU64 (lp + LegOff.entryK) kSide, hPpMid, hMidTot, hTail⟩, ?_, ?_, ?_⟩
    · intro hNonAct
      have hNA := hNonActR (by rw [hMidSt]; exact hNonAct)
      rw [hMidCap] at hNA
      have hRz0 : realized = 0 := by rw [hRealizedEq]; exact hNA.2.1
      refine ⟨hRz0, by rw [hPosPnl', hNA.1]; exact hPpMid, by rw [← hRP_eq, hRz0]; omega⟩
    · intro hAct hPosLe hCov
      by_cases hPpZ : posPnl0 + exactGain = 0
      · have hPpMid0 : ppMid = 0 := UInt64.toNat_inj.mp (by rw [hPpMid, hPpZ]; rfl)
        have hReal0 := hRealPay
        rw [hPpMid0] at hReal0
        have hPp0' : (s'.readU64 (lp + LegOff.posPnl)).toNat = 0 := by
          rw [hPosPnl', hPpMid0] at *; rw [hPosPnl']; have hZ : (0 : UInt64).toNat = 0 := rfl; rw [hZ] at hReal0; omega
        have hRz : realized = posPnl0 + exactGain := by rw [← hPP_eq, hPp0']; omega
        exact ⟨hPp0', hRz, by rw [← hRP_eq, hRz]⟩
      · have hRPoolMid : ((sB.writeU64 (lp + LegOff.entryK) kSide).readU64 (mData + MktOff.realizedPool)).toNat = rPool := by
          rw [hEqMidM MktOff.realizedPool (by decide) (by decide)]
        have hA := hRT10.1 ⟨by rw [hMidSt]; exact hAct, by rw [hMidTot, hRPoolMid]; exact hCov,
          by rw [hMidTot]; omega, by rw [hPpMid]; omega⟩
        rw [hMidCap] at hA
        have hPp0' : (s'.readU64 (lp + LegOff.posPnl)).toNat = 0 := by rw [hPosPnl', hA.1]; rfl
        have hRz : realized = posPnl0 + exactGain := by rw [← hPP_eq, hPp0']; omega
        exact ⟨hPp0', hRz, by rw [← hRP_eq, hRz]⟩
    · rw [hCapSy, hWCap, hWLock, hRLock]; exact Nat.add_le_add_right hCapLeR _
  · exact MathSpecs.floorMulDiv_exact_sandwich rawB.toNat dK (POS_SCALE.toNat * K_SCALE.toNat) (by decide)
  · have hrPos : 0 < rSide := Nat.lt_of_lt_of_le hOi hLe
    dsimp only
    exact ⟨Nat.div_le_div_right (by omega),
      Nat.le_trans (Nat.div_le_div_right (by omega) : _ ≤ (deltaP * K_SCALE.toNat * oi + rSide) / rSide)
        (by rw [Nat.add_div_right _ hrPos]; exact Nat.le_refl _)⟩

/-- **Proof A, Rule 5 Chain-State (`proofA_op10_refreshLeg_exact_gain_chain`)**:
    Directly on compiled `Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost`
    with `cPost := commitTx c metas signers sPost`:
    pins `dAcct1, mAcct1, pAcct1` (`metas[0..2]`) and `slotIdx < 8` (`acctLegActive pAcct1 slotIdx ≠ 0 ∧ acctLegMarket pAcct1 slotIdx = metas[1].key`),
    enforces `optFlag ∈ {0, 2}`, and whenever `optFlag = 0 ∧ side ≠ SIDE_FLAT ∧ 0 < rawB ∧ entryK < kSide`
    with no `u64` saturation (`posPnl0 + exactGain < 2^64 ∧ curTot + exactGain < 2^64`):
    1. `acctLegEntryK pAcct2 slotIdx = kSide`,
    2. Exact gain conservation on `cPost` (`acctLegPosPnl pAcct2 slotIdx + (acctPflTotalCap pAcct2 - acctPflTotalCap pAcct1) = posPnl0 + exactGain` and `totalPosPnl2 + (acctPflTotalCap pAcct2 - acctPflTotalCap pAcct1) = curTot + exactGain`),
    3. Non-active (`status ≠ STATUS_ACTIVE`): `acctPflTotalCap pAcct2 = acctPflTotalCap pAcct1`, `acctLegPosPnl pAcct2 slotIdx = posPnl0 + exactGain`, `totalPosPnl2 = curTot + exactGain`,
    4. Active with pot covering claims (`curTot + exactGain ≤ rPool1`): `acctLegPosPnl pAcct2 slotIdx = 0`, `acctPflTotalCap pAcct2 = acctPflTotalCap pAcct1 + posPnl0 + exactGain`, `totalPosPnl2 + (posPnl0 + exactGain) = curTot + exactGain`. -/
theorem proofA_op10_refreshLeg_exact_gain_chain
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let optFlag : UInt8 := if 2 ≤ ix.size then byteArrayRead ix 1 else 0
    let cPost := commitTx c metas signers sPost
    3 ≤ metas.length ∧ (optFlag = 0 ∨ optFlag = 2) ∧
    ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length),
      ∃ (dAcct1 mAcct1 pAcct1 mAcct2 pAcct2 : ChainAcct) (slotIdx : Nat),
        (metas[0]'h0).key ≠ (metas[1]'h1).key ∧ (metas[0]'h0).key ≠ (metas[2]'h2).key ∧ (metas[1]'h1).key ≠ (metas[2]'h2).key ∧
      c.accts (metas[0]'h0).key = some dAcct1 ∧ c.accts (metas[1]'h1).key = some mAcct1 ∧ c.accts (metas[2]'h2).key = some pAcct1 ∧
      cPost.accts (metas[1]'h1).key = some mAcct2 ∧ cPost.accts (metas[2]'h2).key = some pAcct2 ∧
      isLiveDexAcct df.percProgId dAcct1 ∧ isLiveMktAcct df.percProgId mAcct1 ∧ isLivePflAcct df.percProgId pAcct1 ∧
      acctMktDex mAcct1 = (metas[0]'h0).key ∧ acctPflDex pAcct1 = (metas[0]'h0).key ∧
      ((metas[0]'h0).key = df.dexKey →
      ((acctMktStatus mAcct1 = STATUS_ACTIVE ∨ acctMktStatus mAcct1 = STATUS_WINDDOWN) ∧
       slotIdx < MAX_LEGS.toNat ∧
       acctLegActive pAcct1 slotIdx ≠ 0 ∧ acctLegMarket pAcct1 slotIdx = (metas[1]'h1).key ∧
       (optFlag = 0 →
         isLiveMktAcct df.percProgId mAcct2 ∧ isLivePflAcct df.percProgId pAcct2 ∧
         let side := acctLegSide pAcct1 slotIdx
         let rawB := (acctLegRawBasis pAcct1 slotIdx).toNat
         let entryK := (acctLegEntryK pAcct1 slotIdx).toNat
         let kSide := (if side == SIDE_LONG then acctMktKLong mAcct1 else acctMktKShort mAcct1).toNat
         let posPnl0 := (acctLegPosPnl pAcct1 slotIdx).toNat
         let curTot := (acctMktTotalPosPnl mAcct1).toNat
         let rPool := (acctMktRealizedPool mAcct1).toNat
         let exactGain := floorMulDiv rawB (kSide - entryK) (POS_SCALE.toNat * K_SCALE.toNat)
         let realized := acctPflTotalCap pAcct2 - acctPflTotalCap pAcct1
         side ≠ SIDE_FLAT → 0 < rawB → entryK < kSide →
         posPnl0 + exactGain < 2 ^ 64 → curTot + exactGain < 2 ^ 64 →
         acctPflTotalCap pAcct1 ≤ acctPflTotalCap pAcct2 ∧
         acctLegEntryK pAcct2 slotIdx = (if side == SIDE_LONG then acctMktKLong mAcct1 else acctMktKShort mAcct1) ∧
         (acctLegPosPnl pAcct2 slotIdx).toNat + realized = posPnl0 + exactGain ∧
         (acctMktTotalPosPnl mAcct2).toNat + realized = curTot + exactGain ∧
         (acctMktStatus mAcct1 ≠ STATUS_ACTIVE →
           realized = 0 ∧ (acctLegPosPnl pAcct2 slotIdx).toNat = posPnl0 + exactGain ∧
           (acctMktTotalPosPnl mAcct2).toNat = curTot + exactGain) ∧
         (acctMktStatus mAcct1 = STATUS_ACTIVE → posPnl0 ≤ curTot → curTot + exactGain ≤ rPool →
           (acctLegPosPnl pAcct2 slotIdx).toNat = 0 ∧ realized = posPnl0 + exactGain ∧
           (acctMktTotalPosPnl mAcct2).toNat + (posPnl0 + exactGain) = curTot + exactGain)))) := by
  intro optFlag cPost
  let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  have hPeel := hCall; unfold Program.handleRefreshLeg at hPeel
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨⟨n, dex, ixS, progId⟩, sP, hP0, hPeel⟩
  have hP0' := hP0; rw [hv.parseIxOnly_valid] at hP0'
  rcases Prod.mk.inj (SvmStep.ok.inj hP0').1 with ⟨rfl, rfl, rfl, rfl⟩
  cases (SvmStep.ok.inj hP0').2
  have ⟨hN3B, hPeel⟩ := bind_require_ok hPeel
  have hLen3 : 3 ≤ metas.length := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN3B)
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    rw [UInt64.toNat_ofNat_of_lt' (by rw [txAccSpecs_length]; have := hB.1; omega), txAccSpecs_length] at hGe
    exact hGe
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨mkt, hN1, hPeel⟩
  have hMktEq : mkt = accPtr ACC_MEM_LO specs 1 := by
    have h := hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; omega); rw [h] at hN1; cases hN1; rfl
  subst hMktEq
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨pfl, hN2, hPeel⟩
  have hPflEq : pfl = accPtr ACC_MEM_LO specs 2 := by
    have h := hv.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; omega); rw [h] at hN2; cases hN2; rfl
  subst hPflEq
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd2, hPeel⟩
  have hnd0 := nonDup_of_requireNonDup hB h0 hNd0
  have hnd1 := nonDup_of_requireNonDup hB h1 hNd1
  have hnd2 := nonDup_of_requireNonDup hB h2 hNd2
  have hNe01 : (metas[0]'h0).key ≠ (metas[1]'h1).key := txAccSpecs_nonDup_key_ne c metas signers h0 h1 (by omega) hnd0 hnd1
  have hNe02 : (metas[0]'h0).key ≠ (metas[2]'h2).key := txAccSpecs_nonDup_key_ne c metas signers h0 h2 (by omega) hnd0 hnd2
  have hNe12 : (metas[1]'h1).key ≠ (metas[2]'h2).key := txAccSpecs_nonDup_key_ne c metas signers h1 h2 (by omega) hnd1 hnd2
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr2, hPeel⟩
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hWr1).1
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff ..).mp hWr2).1
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk2, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hDexM, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hDexP, hPeel⟩
  obtain ⟨dAcct1, hd1, hdOwn, hdSz, hdMag, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨mAcct1, hm1, hmLive, hmDexRaw, hmSpan, _, _, _⟩ := Spec.requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hChk1 hDexM
  obtain ⟨pAcct1, hp1, hpLive, hpDexRaw, hpSpan, _, _, _⟩ := Spec.requirePflAcct_ok rfl hB h0 h2 hnd0 hnd2 hChk2 hDexP
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hdSpan.1, hdSpan.2⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := ⟨hmSpan.1, hmSpan.2⟩
  have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) := ⟨hpSpan.1, hpSpan.2⟩
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dAcct1 := by unfold Chain.acctOrEmpty; rw [hd1]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = pAcct1 := by unfold Chain.acctOrEmpty; rw [hp1]
  have hDM := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _)
  have hDF := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _)
  have hMF := slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _)
  have hDM' : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size := hDM
  have hDF' : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size := hDF
  have hMF' : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size := hMF
  have hPeel := bind_loadU8_ok hPeel
  have ⟨hStReqB, hPeel⟩ := bind_require_ok hPeel
  have hStPre : acctMktStatus mAcct1 = STATUS_ACTIVE ∨ acctMktStatus mAcct1 = STATUS_WINDDOWN := by
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat) (by rw [hOr1, hmLive.2.1]; decide)
    rw [hOr1] at hR; simp only [Bool.or_eq_true, beq_iff_eq] at hStReqB
    unfold acctMktStatus; rw [← hR]; exact hStReqB
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨curSlot, sClk, hCk, hPeel⟩
  have hSpPre : StackRoom sPre 4096 := ⟨by change 4096 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot sPre sClk (hSpPre.mono (by omega)) hCk
  have hSpCk : StackRoom sClk 128 := hStCk.room_after (need := 128) (hSpPre.mono (by omega))
  have hPeel := bind_loadU64_ok hPeel
  rcases bind_pureM_ok (findLegLoop_pure _ _ _) hPeel with ⟨slotIdxU, hFind, hPeel⟩
  have ⟨hSlotLtB, hPeel⟩ := bind_require_ok hPeel
  have hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hLegMkt, hPeel⟩
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hEqM_Clk : ∀ (p : Ptr) (w : Nat), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + w ≤ 2 ^ 64 →
      ∀ x, inSpanNat p w x → sClk.mem x = sPre.mem x := fun _ _ hL _ x hx =>
    hAccCk x (by unfold inSpanNat at hx; omega)
  have ⟨_, hActCk, _⟩ := findLegLoop_found_active _ _ 0 hFind hSlotLt
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hActPre : sPre.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.active) ≠ 0 := by
    change sClk.mem _ ≠ 0 at hActCk
    rw [hAccCk _ (by have := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).1; have := hLpV.1; have := hfV.1; omega)] at hActCk
    exact hActCk
  have hMktCk : readPubkey sClk (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.market) =
      (metas[1]'h1).key := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sClk sClk).mp hLegMkt).1
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have hK1Ck : readPubkey sClk (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) = (metas[1]'h1).key := by
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl
      have hSz64 : UInt64.size = 2 ^ 64 := rfl
      have hMaxI : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 8 :=
        ptr_add_nat ABI.accKeyOffset 8 (by dsimp only [specs]; have := hI1.2.1; omega) h8
      have hK32 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat + 32 ≤ 2 ^ 64 := by
        rw [hK8]; dsimp only [specs] at hI1 ⊢; have := hI1.2.1; omega
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) hK32 fun x hx =>
        hEqM_Clk _ 32 (by dsimp only [specs] at hI1 hK8 ⊢; unfold inSpanNat at hx; rw [hK8] at hx; have := hI1.1; omega) hK32 x hx]
      exact hI1.2.2.2.1
    rw [← hK1Ck, hEq]
  have hMktPre : readPubkey sPre (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.market) =
      (metas[1]'h1).key := by
    have hM32 := hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)
    rw [← hMktCk]; symm
    exact readPubkey_eq_of_mem_agree hM32.2.1 fun x hx =>
      hAccCk x (by unfold inSpanNat at hx; have := hM32.1; have := hLpV.1; have := hfV.1; omega)
  have ⟨hLegAct1, hLegMkt1⟩ := slot_leg_active_and_market (progId := df.percProgId) hB h2 hnd2 hp1 hpLive.2.1 hfV hSlotLt hActPre hMktPre
  -- Now peel `optFlag`
  have hIxB := ixPtr_bounds (progId := df.percProgId) hB
  have hOptEq : (if UInt64.ofNat ix.size ≥ 2 then sClk.readU8 ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) else 0) = optFlag := by
    dsimp only [optFlag]
    have h1u : (1 : UInt64).toNat = 1 := rfl
    have h8u : (8 : UInt64).toNat = 8 := rfl
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    by_cases h2le : 2 ≤ ix.size
    · have hGeU : UInt64.ofNat ix.size ≥ 2 := UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)]; exact h2le)
      simp only [hGeU, h2le, ↓reduceIte]
      have hCk1 : sClk.mem ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) = sPre.mem ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) :=
        hAccCk _ (by dsimp only [specs]; have := hIxB.1; have := hIxB.2; rw [u64_add_toNat_noWrap (by omega)]; omega)
      change sClk.mem ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) = byteArrayRead ix 1
      rw [hCk1]; exact serializeTx_ix_readU8 c metas signers ix df.percProgId hB 1 (by omega)
    · have hLtU : ¬ UInt64.ofNat ix.size ≥ 2 := fun h => h2le (by have := UInt64.le_iff_toNat_le.mp h; rwa [UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)] at this)
      simp only [hLtU, h2le, ↓reduceIte]
  have hOf2 : ∃ ofv sOpt, (if UInt64.ofNat ix.size ≥ 2 then loadU8 (afterAccsPtr ACC_MEM_LO specs + 8) 1 else pure 0) sClk = .ok ofv sOpt ∧
      (if (ofv == 2) = true then do
          let lp := Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU
          let side ← loadU8 lp LegOff.side
          let rawB ← loadU64 lp LegOff.rawBasis
          SolanaM.require (side != SIDE_FLAT && decide (rawB > 0)) PErr.positionHealthy
          let kSide ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
          let entryK ← loadU64 lp LegOff.entryK
          SolanaM.require (decide (entryK > kSide)) PErr.positionHealthy
          let loss ← Program.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
          let avail1 ← checkedAdd64 (← loadU64 lp LegOff.posPnl) (← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.capital)
          let availTot ← checkedAdd64 avail1 (← loadU64 lp LegOff.lockedMm)
          SolanaM.require (decide (loss > availTot)) PErr.positionHealthy
          storeU8 lp LegOff.bankruptMark 1
          storeU64 lp LegOff.lastRefreshSlot curSlot
        else do
          SolanaM.require (ofv == 0) PErr.invalidParams
          let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
              (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))
              slotIdxU curSlot false
          Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU) sOpt = .ok () sPost := by
    by_cases hGe : UInt64.ofNat ix.size ≥ 2
    · simp only [hGe, ↓reduceIte, bind_ok_iff] at hPeel ⊢
      rcases hPeel with ⟨ofv, sOpt, hOf, hRest⟩
      exact ⟨ofv, sOpt, hOf, hRest⟩
    · simp only [hGe, ↓reduceIte, bind_ok_iff, pure_ok_iff] at hPeel ⊢
      rcases hPeel with ⟨ofv, sOpt, ⟨rfl, rfl⟩, hRest⟩
      exact ⟨0, sOpt, ⟨rfl, rfl⟩, hRest⟩
  rcases hOf2 with ⟨ofv, sOpt, hOf, hPeelOpt⟩
  have hOfEq : ofv = optFlag := by
    by_cases h2le : UInt64.ofNat ix.size ≥ 2
    · simp only [h2le, ↓reduceIte, loadU8_ok_iff] at hOf; rcases hOf with ⟨rfl, rfl⟩; simpa [h2le] using hOptEq
    · simp only [h2le, ↓reduceIte, pure_ok_iff] at hOf; rcases hOf with ⟨rfl, rfl⟩; simpa [h2le] using hOptEq
  have hOptS : sOpt = sClk := by
    by_cases h2le : UInt64.ofNat ix.size ≥ 2
    · simp only [h2le, ↓reduceIte, loadU8_ok_iff] at hOf; exact hOf.2
    · simp only [h2le, ↓reduceIte, pure_ok_iff] at hOf; exact hOf.2
  have hOptVals : optFlag = 0 ∨ optFlag = 2 := by
    rw [hOfEq] at hPeelOpt
    by_cases hOpt2B : (optFlag == 2) = true
    · exact Or.inr (beq_iff_eq.mp hOpt2B)
    · have hF2' : (optFlag == 2) = false := Bool.eq_false_iff.mpr hOpt2B
      simp only [hF2', Bool.false_eq_true, ↓reduceIte] at hPeelOpt
      have ⟨hReq0, _⟩ := bind_require_ok hPeelOpt
      exact Or.inl (beq_iff_eq.mp hReq0)
  have hC2M := commitTx_writable_at_slot c metas signers sPost hWrt1 h1 rfl hnd1
  have hC2P := commitTx_writable_at_slot c metas signers sPost hWrt2 h2 rfl hnd2
  refine ⟨hLen3, hOptVals, fun _ _ _ => ⟨dAcct1, mAcct1, pAcct1,
    readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty (metas[1]'h1).key).executable,
    readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2) (c.acctOrEmpty (metas[2]'h2).key).executable,
    slotIdxU.toNat, hNe01, hNe02, hNe12, hd1, hm1, hp1, hC2M, hC2P,
    ⟨hdOwn, hdSz, hdMag⟩, hmLive, hpLive, hmDexRaw, hpDexRaw, fun hDexIsKey => ?_⟩⟩
  refine ⟨hStPre, hSlotLt, hLegAct1, hLegMkt1, fun hOpt0 => ?_⟩
  rw [hOfEq, hOpt0, hOptS] at hPeelOpt
  have hOpt0F : ((0 : UInt8) == 2) = false := rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hOpt0F]; decide))] at hPeelOpt
  have ⟨_, hPeel⟩ := bind_require_ok hPeelOpt
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨sf, sSet, hSet, hFree⟩
  -- `settleAndRefreshLeg` preserves outside `d/m/f` + `magic` + `side` + `rawBasis`
  have ⟨hOutSet, _, hMagMSet, hMagPSet, hSideSet, hRawSet⟩ :=
    settleRefresh_preserves_outside_data4 hdV hmV hfV hSlotLt hDM' hDF' hMF' (hSpCk.mono (by omega)) hSet
  have ⟨hFrMem, _, _, _⟩ := kernel_freeLegIfEmpty_spec _ slotIdxU sSet sPost hfV hSlotLt hFree
  have hFreeSt := kernel_freeLegIfEmpty_state _ slotIdxU sSet sPost hfV hSlotLt hFree
  -- `sPost` preserves slot headers (`< dataPtr j`) for `mAcct` and `pAcct` (outside `d/m/f`)
  have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hOutAllPost : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size x →
      sPost.mem x = sPre.mem x := fun x hx hd' hm' hf' => by
    rw [hFrMem x (fun h => hf' (legPtrAt_inSpan_pfl hfV hSlotLt h)),
        hOutSet x hx hd' hm' hf',
        hAccCk x (by omega)]
  have hHdrM := readChainAcct_live_pres_of_hdr_agree hB h1 hnd1 hm1 hmLive.2.1 fun x hLo hHi =>
    hOutAllPost x (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1).1; omega)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h0 hnd1 hnd0 (by rw [hOr0, hdSz]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h2 hnd1 hnd2 (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _) hLo hHi)
  have hHdrP := readChainAcct_live_pres_of_hdr_agree hB h2 hnd2 hp1 hpLive.2.1 fun x hLo hHi =>
    hOutAllPost x (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2).1; omega)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h2 h0 hnd2 hnd0 (by rw [hOr0, hdSz]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h2 h1 hnd2 hnd1 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h2 h2 hnd2 hnd2 (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _) hLo hHi)
  have hDisjHdrLp := legPtrAt_disj_hdr hfV hSlotLt
  have hHdrV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.headerSize :=
    ⟨hfV.1, by have := hfV.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hU0 : UInt64.ofNat 0 = (0 : UInt64) := rfl
  have hMagM2 : acctMagic (readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable) = MAGIC_MARKET := by
    unfold acctMagic
    rw [readChainAcctFromSlot_readU32 _ _ _ _ 0 (by rw [hHdrM.2.2.1]; decide) (by rw [hHdrM.2.2.1]; exact hHdrM.2.2.2)]
    rw [hU0, u64_add_0]
    have hFrM0 : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) =
        sSet.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) :=
      readU32_eq_of_mem_agree (by have := hmV.2; have : MktOff.size.toNat = 464 := rfl; omega) fun x hx =>
        hFrMem x fun hL => not_inSpan_of_spansDisjoint hMF' (legPtrAt_inSpan_pfl hfV hSlotLt hL)
          (hmV.inSpan_sub (off := 0) (w := 4) (by decide) (by rw [u64_add_0]; exact ⟨hx.1, hx.2⟩))
    have hPreM0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) = MAGIC_MARKET := by
      have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h1 hnd1 (off := 0) (by rw [hOr1, hmLive.2.1]; decide)
      dsimp only [specs]
      rw [hOr1] at hR; change _ = acctMagic mAcct1 at hR; rw [hU0, u64_add_0] at hR; rw [hR, hmLive.2.2]
    have hClkM0 : sClk.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) =
        sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) :=
      readU32_eq_of_mem_agree (by have := hmV.2; have : MktOff.size.toNat = 464 := rfl; omega) fun x hx =>
        hAccCk x (by have := hmV.1; unfold inSpanNat at hx; omega)
    rw [hFrM0, hMagMSet, hClkM0, hPreM0]
  have hMagP2 : acctMagic (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable) = MAGIC_PORTFOLIO := by
    unfold acctMagic
    rw [readChainAcctFromSlot_readU32 _ _ _ _ 0 (by rw [hHdrP.2.2.1]; decide) (by rw [hHdrP.2.2.1]; exact hHdrP.2.2.2)]
    rw [hU0, u64_add_0]
    have hFrP0 : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) =
        sSet.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) :=
      readU32_eq_of_mem_agree (by have := hfV.2; have : PflOff.size.toNat = 976 := rfl; omega) fun x hx =>
        hFrMem x fun hL => not_inSpan_of_spansDisjoint hDisjHdrLp hL
          (hHdrV.inSpan_sub (off := 0) (w := 4) (by decide) (by rw [u64_add_0]; exact ⟨hx.1, hx.2⟩))
    have hPreP0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) = MAGIC_PORTFOLIO := by
      have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h2 hnd2 (off := 0) (by rw [hOr2, hpLive.2.1]; decide)
      dsimp only [specs]
      rw [hOr2] at hR; change _ = acctMagic pAcct1 at hR; rw [hU0, u64_add_0] at hR; rw [hR, hpLive.2.2]
    have hClkP0 : sClk.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) =
        sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) :=
      readU32_eq_of_mem_agree (by have := hfV.2; have : PflOff.size.toNat = 976 := rfl; omega) fun x hx =>
        hAccCk x (by have := hfV.1; unfold inSpanNat at hx; omega)
    rw [hFrP0, hMagPSet, hClkP0, hPreP0]
  refine ⟨⟨hmLive.1.symm ▸ hHdrM.1, hHdrM.2.1, hMagM2⟩, ⟨hpLive.1.symm ▸ hHdrP.1, hHdrP.2.1, hMagP2⟩, ?_⟩
  dsimp only
  intro hSide hRaw hWin hNoSatP hNoSatT
  have hPreEq : ∀ (a : ChainAcct) (j : Nat) (hj : j < metas.length)
      (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      c.accts (metas[j]'hj).key = some a →
      ∀ (off : UInt64), off.toNat + 8 ≤ a.data.size →
      sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs j) + off) = byteArrayReadU64 a.data off.toNat := by
    intro a j hj hnd ha off ho
    have hD := hB.valid_input df.percProgId
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [ha]
    have hMaxI : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    dsimp only [specs] at hI ⊢
    have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 :=
      ptr_add_nat ABI.accDataOffset 88 (by have := hI.2.1; rw [hOr] at this; omega) rfl
    have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by rw [hDP]; have := hI.2.1; rw [hOr] at this; omega), hDP]; have := hI.2.1; rw [hOr] at this; omega
    rw [readU64_eq_of_mem_agree (s2 := sPre) hNW fun x hx =>
      hAccCk x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by rw [hDP]; have := hI.2.1; rw [hOr] at this; omega), hDP] at hx; have := hI.1; omega)]
    exact slot_rdU64 hB hj hnd ha off ho
  have hPreM := hPreEq mAcct1 1 h1 hnd1 hm1
  have hPreP := hPreEq pAcct1 2 h2 hnd2 hp1
  have hPreL64 : ∀ (off : UInt64), off.toNat + 8 ≤ PflOff.legStride.toNat →
      sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + off) =
        byteArrayReadU64 pAcct1.data (legOffNat slotIdxU.toNat + off.toNat) := fun off ho => by
    have hSlotLt8 : slotIdxU.toNat < 8 := hSlotLt
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl
    have hHo : off.toNat + 8 ≤ 104 := by rw [← h104]; exact ho
    have hLegSz : legOffNat slotIdxU.toNat + off.toNat + 8 ≤ 976 := by
      unfold legOffNat; rw [h144, h104]; omega
    have hLegBound : legOffNat slotIdxU.toNat + off.toNat < 2 ^ 64 := by omega
    have hAdd : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + off =
        AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + off.toNat) := by
      apply UInt64.toNat_inj.mp
      dsimp only [specs] at hfV ⊢
      have hf976 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + 976 < 2 ^ 64 := by
        have := hfV.2; rw [h976] at this; exact this
      have hMul : (slotIdxU * PflOff.legStride).toNat = slotIdxU.toNat * 104 := by rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
      have hA1 : (PflOff.headerSize + slotIdxU * PflOff.legStride).toNat = 144 + slotIdxU.toNat * 104 := by
        rw [u64_add_toNat_noWrap (by rw [h144, hMul]; omega), h144, hMul]
      have hBase : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU).toNat =
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + (144 + slotIdxU.toNat * 104) := by
        unfold Program.legPtrAt; rw [u64_add_assoc, u64_add_toNat_noWrap (by rw [hA1]; omega), hA1]
      have hL := (hLpV.off_noWrap (off := off) (w := 8) ho (by decide)).1
      dsimp only [specs] at hL
      have hOffNoW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat +
          (legOffNat slotIdxU.toNat + off.toNat) < 2 ^ 64 := by omega
      rw [hL, hBase, u64_add_ofNat_toNat_noWrap hOffNoW]
      unfold legOffNat; rw [h144, h104]; omega
    rw [hAdd]; exact hPreP (UInt64.ofNat (legOffNat slotIdxU.toNat + off.toNat))
      (by rw [UInt64.toNat_ofNat_of_lt' hLegBound, hpLive.2.1]; exact hLegSz)
      |>.trans (by rw [UInt64.toNat_ofNat_of_lt' hLegBound])
  have hPreSide : sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.side) =
      acctLegSide pAcct1 slotIdxU.toNat := by
    have hSlotLt8 : slotIdxU.toNat < 8 := hSlotLt
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl; have hS1 : LegOff.side.toNat = 1 := rfl
    dsimp only [specs] at hfV ⊢
    have hf976 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + 976 < 2 ^ 64 := by
      have := hfV.2; rw [h976] at this; exact this
    have hMul : (slotIdxU * PflOff.legStride).toNat = slotIdxU.toNat * 104 := by rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
    have hA1 : (PflOff.headerSize + slotIdxU * PflOff.legStride).toNat = 144 + slotIdxU.toNat * 104 := by
      rw [u64_add_toNat_noWrap (by rw [h144, hMul]; omega), h144, hMul]
    have hBase : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + (144 + slotIdxU.toNat * 104) := by
      unfold Program.legPtrAt; rw [u64_add_assoc, u64_add_toNat_noWrap (by rw [hA1]; omega), hA1]
    have hLegSz : legOffNat slotIdxU.toNat + LegOff.side.toNat + 1 ≤ 976 := by
      unfold legOffNat; rw [h144, h104, hS1]; omega
    have hAdd : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + LegOff.side.toNat) := by
      apply UInt64.toNat_inj.mp
      have hL := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1
      dsimp only [specs] at hL
      have hOffNoW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat +
          (legOffNat slotIdxU.toNat + LegOff.side.toNat) < 2 ^ 64 := by omega
      rw [hL, hBase, u64_add_ofNat_toNat_noWrap hOffNoW]
      unfold legOffNat; rw [h144, h104, hS1]; omega
    rw [hAdd]
    change sClk.mem _ = byteArrayRead pAcct1.data (legOffNat slotIdxU.toNat + LegOff.side.toNat)
    have hNW1 := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1
    dsimp only [specs] at hNW1
    have hSideGe : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + LegOff.side.toNat)).toNat := by
      rw [← hAdd, hNW1]; have := hLpV.1; omega
    rw [hAccCk _ (by omega)]
    have hOffOk : legOffNat slotIdxU.toNat + LegOff.side.toNat + 1 ≤ (c.acctOrEmpty (metas[2]'h2).key).data.size := by
      rw [hOr2, hpLive.2.1]; omega
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h2 hnd2 (off := legOffNat slotIdxU.toNat + LegOff.side.toNat) hOffOk
    rw [hOr2] at hR; exact hR
  have hPreRaw : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.rawBasis) =
      acctLegRawBasis pAcct1 slotIdxU.toNat := by simpa [acctLegRawBasis] using hPreL64 LegOff.rawBasis (by decide)
  have hPreEK : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.entryK) =
      acctLegEntryK pAcct1 slotIdxU.toNat := by simpa [acctLegEntryK] using hPreL64 LegOff.entryK (by decide)
  have hPrePP : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.posPnl) =
      acctLegPosPnl pAcct1 slotIdxU.toNat := by simpa [acctLegPosPnl] using hPreL64 LegOff.posPnl (by decide)
  have hPreCap : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.capital) = acctPflCapital pAcct1 := by
    simpa [acctPflCapital] using hPreP PflOff.capital (by rw [hpLive.2.1]; decide)
  have hPreLock : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.totalLockedMm) = acctPflTotalLockedMm pAcct1 := by
    simpa [acctPflTotalLockedMm] using hPreP PflOff.totalLockedMm (by rw [hpLive.2.1]; decide)
  have hPreKS : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) +
      if sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.side) == SIDE_LONG
      then MktOff.kLong else MktOff.kShort) =
      if acctLegSide pAcct1 slotIdxU.toNat == SIDE_LONG then acctMktKLong mAcct1 else acctMktKShort mAcct1 := by
    rw [hPreSide]; split
    · simpa [acctMktKLong] using hPreM MktOff.kLong (by rw [hmLive.2.1]; decide)
    · simpa [acctMktKShort] using hPreM MktOff.kShort (by rw [hmLive.2.1]; decide)
  have hPreTot : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalPosPnl) = acctMktTotalPosPnl mAcct1 := by
    simpa [acctMktTotalPosPnl] using hPreM MktOff.totalPosPnl (by rw [hmLive.2.1]; decide)
  have hPrePool : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.realizedPool) = acctMktRealizedPool mAcct1 := by
    simpa [acctMktRealizedPool] using hPreM MktOff.realizedPool (by rw [hmLive.2.1]; decide)
  have hPreSt : sClk.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.status) = acctMktStatus mAcct1 := by
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat) (by rw [hOr1, hmLive.2.1]; decide)
    rw [hOr1] at hR; change _ = acctMktStatus mAcct1 at hR
    dsimp only [specs] at hmV ⊢
    have hStEq : MktOff.status = UInt64.ofNat MktOff.status.toNat := rfl
    have hInGe : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + UInt64.ofNat MktOff.status.toNat).toNat := by
      rw [← hStEq]
      have := (hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).1
      have := hmV.1; omega
    change sClk.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) = _
    rw [hStEq]; change sClk.mem _ = _; rw [hAccCk _ (by have := hInGe; omega)]; exact hR
  -- Since `rawB > 0` and `settleAndRefreshLeg` preserves `rawBasis`, `freeLegIfEmpty` leaves `sPost = sSet`!
  have hSetEq := (proofA_settle_exact_gain_credited_k_scale
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU curSlot sf false sClk sSet
    hdV hmV hfV hSlotLt hDM' hDF' hMF' (hSpCk.mono (by omega)) hSet).1
  rw [hPreKS, hPreSide, hPreRaw, hPreEK, hPrePP, hPreTot, hPrePool] at hSetEq
  have hSetOk := hSetEq hSide hRaw hWin hNoSatP hNoSatT
  have hRawSetPos : 0 < (sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.rawBasis)).toNat := by
    rw [hRawSet, hPreRaw]; exact hRaw
  have hsPostEq : sPost = sSet := by
    rcases hFreeSt with rfl | ⟨_, hR0, _⟩
    · rfl
    · exact absurd (by rw [hR0]; rfl) (Nat.ne_of_gt hRawSetPos)
  subst hsPostEq
  -- Readback of `cPost` fields from `sPost`
  have hPostP64 : ∀ (off : UInt64), off.toNat + 8 ≤ PflOff.size.toNat →
      byteArrayReadU64 (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
        (c.acctOrEmpty (metas[2]'h2).key).executable).data off.toNat =
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + off) := fun off ho => by
    have := readChainAcctFromSlot_readU64 sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable off.toNat (by rw [hHdrP.2.2.1]; exact ho)
      (by have := (hfV.off_noWrap (off := off) (w := 8) ho (by decide)).2.1; rw [u64_add_toNat_noWrap (by have := hfV.2; omega)] at this; exact this)
    simpa [UInt64.ofNat_toNat] using this
  have hPostM64 : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 (readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
        (c.acctOrEmpty (metas[1]'h1).key).executable).data off.toNat =
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + off) := fun off ho => by
    have := readChainAcctFromSlot_readU64 sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable off.toNat (by rw [hHdrM.2.2.1]; exact ho)
      (by have := (hmV.off_noWrap (off := off) (w := 8) ho (by decide)).2.1; rw [u64_add_toNat_noWrap (by have := hmV.2; omega)] at this; exact this)
    simpa [UInt64.ofNat_toNat] using this
  have hPostL64 : ∀ (off : UInt64), off.toNat + 8 ≤ PflOff.legStride.toNat →
      byteArrayReadU64 (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
        (c.acctOrEmpty (metas[2]'h2).key).executable).data (legOffNat slotIdxU.toNat + off.toNat) =
      sPost.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + off) := fun off ho => by
    have hSlotLt8 : slotIdxU.toNat < 8 := hSlotLt
    dsimp only [specs]
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl
    have hHo : off.toNat + 8 ≤ 104 := by rw [← h104]; exact ho
    have hLegSz : legOffNat slotIdxU.toNat + off.toNat + 8 ≤ 976 := by
      unfold legOffNat; rw [h144, h104]; omega
    have hLegBound : legOffNat slotIdxU.toNat + off.toNat < 2 ^ 64 := by omega
    have hf976 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + 976 < 2 ^ 64 := by
      have := hfV.2; rw [h976] at this; exact this
    have hMul : (slotIdxU * PflOff.legStride).toNat = slotIdxU.toNat * 104 := by rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
    have hA1 : (PflOff.headerSize + slotIdxU * PflOff.legStride).toNat = 144 + slotIdxU.toNat * 104 := by
      rw [u64_add_toNat_noWrap (by rw [h144, hMul]; omega), h144, hMul]
    have hBase : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + (144 + slotIdxU.toNat * 104) := by
      unfold Program.legPtrAt; rw [u64_add_assoc, u64_add_toNat_noWrap (by rw [hA1]; omega), hA1]
    have hAdd : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + off =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + off.toNat) := by
      apply UInt64.toNat_inj.mp
      have hL := (hLpV.off_noWrap (off := off) (w := 8) ho (by decide)).1
      dsimp only [specs] at hL
      have hOffNoW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat +
          (legOffNat slotIdxU.toNat + off.toNat) < 2 ^ 64 := by omega
      rw [hL, hBase, u64_add_ofNat_toNat_noWrap hOffNoW]
      unfold legOffNat; rw [h144, h104]; omega
    have hR := hPostP64 (UInt64.ofNat (legOffNat slotIdxU.toNat + off.toNat))
      (by rw [UInt64.toNat_ofNat_of_lt' hLegBound, h976]; exact hLegSz)
    dsimp only [specs] at hR
    rw [UInt64.toNat_ofNat_of_lt' hLegBound, ← hAdd] at hR
    exact hR
  have hCap2 : acctPflTotalCap (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable) =
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.capital)).toNat +
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.totalLockedMm)).toNat := by
    unfold acctPflTotalCap acctPflCapital acctPflTotalLockedMm
    rw [hPostP64 PflOff.capital (by decide), hPostP64 PflOff.totalLockedMm (by decide)]
  have hCap1 : acctPflTotalCap pAcct1 =
      (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.capital)).toNat +
      (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.totalLockedMm)).toNat := by
    unfold acctPflTotalCap; rw [hPreCap, hPreLock]
  have hEK2 : acctLegEntryK (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable) slotIdxU.toNat =
      sPost.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.entryK) := by
    simpa [acctLegEntryK] using hPostL64 LegOff.entryK (by decide)
  have hPP2 : acctLegPosPnl (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable) slotIdxU.toNat =
      sPost.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.posPnl) := by
    simpa [acctLegPosPnl] using hPostL64 LegOff.posPnl (by decide)
  have hTot2 : acctMktTotalPosPnl (readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable) =
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalPosPnl) := by
    simpa [acctMktTotalPosPnl] using hPostM64 MktOff.totalPosPnl (by decide)
  have hCapLe : acctPflTotalCap pAcct1 ≤ acctPflTotalCap (readChainAcctFromSlot sPost (metas[2]'h2).key
      (accPtr ACC_MEM_LO specs 2) (c.acctOrEmpty (metas[2]'h2).key).executable) := by
    rw [hCap2, hCap1]; exact hSetOk.2.2.2.2.2.2.2
  rw [hCap2, hCap1, hEK2, hPP2, hTot2] at *
  rcases hSetOk with ⟨_, hEK', hPP', hRP', _, hNonAct', hAct', _⟩
  refine ⟨hCapLe, hEK', hPP', hRP', ?_, ?_⟩
  · intro hNA; exact hNonAct' (by rw [hPreSt]; exact hNA)
  · intro hA hPosLe hCov; exact hAct' (by rw [hPreSt]; exact hA) hPosLe hCov


/-! ## Section 5: Rule 6 — Full 1:1 Payout + `ChainPnlSolvent` Automatic Discharge -/

/-- **Proof A, Rule 6 Part A (`proofA_healthy_market_full_pot_pays_exact_claim`)**:
    Directly on compiled 4-arg `Program.realizeWinnerPnl` (no `forceHaircut`!) & `Program.creditMarketFromLoser`:
    whenever active and `totalPosPnl ≤ realizedPool`, 100% of `claim` is realized 1:1 into `pfl.capital`
    with `remPnl = 0` and zero insurance fronting. -/
theorem proofA_healthy_market_full_pot_pays_exact_claim :
    (∀ (dData mData fData claim remPnl : UInt64) (s s' : SvmState),
      StackRoom s 16 →
      STACK_MEM_HI.toNat ≤ dData.toNat → STACK_MEM_HI.toNat ≤ mData.toNat → STACK_MEM_HI.toNat ≤ fData.toNat →
      dData.toNat + DexOff.size.toNat ≤ 2 ^ 64 → mData.toNat + MktOff.size.toNat ≤ 2 ^ 64 →
      fData.toNat + PflOff.size.toNat ≤ 2 ^ 64 →
      (dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat) →
      (dData.toNat + DexOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ dData.toNat) →
      (mData.toNat + MktOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ mData.toNat) →
      Program.realizeWinnerPnl dData mData fData claim s = .ok remPnl s' →
      s.readU8 (mData + MktOff.status) = STATUS_ACTIVE →
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤ (s.readU64 (mData + MktOff.realizedPool)).toNat →
      0 < (s.readU64 (mData + MktOff.totalPosPnl)).toNat → 0 < claim.toNat →
      remPnl = 0 ∧
      (s'.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + claim.toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat ∧
      (s'.readU64 (mData + MktOff.insFronted)).toNat = (s.readU64 (mData + MktOff.insFronted)).toNat ∧
      (claim.toNat ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat →
        (s.readU64 (mData + MktOff.realizedPool)).toNat - claim.toNat ≥ (s.readU64 (mData + MktOff.totalPosPnl)).toNat - claim.toNat)) ∧
    (∀ (dData mData cashIn : UInt64) (s s' : SvmState),
      dData.toNat + DexOff.size.toNat ≤ 2 ^ 64 → mData.toNat + MktOff.size.toNat ≤ 2 ^ 64 →
      (dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat) →
      Program.creditMarketFromLoser dData mData cashIn s = .ok () s' →
      let ins := (s.readU64 (mData + MktOff.insurance)).toNat; let fronted := (s.readU64 (mData + MktOff.insFronted)).toNat
      let rPool := (s.readU64 (mData + MktOff.realizedPool)).toNat; let repay := min cashIn.toNat fronted; let poolAdd := cashIn.toNat - repay
      (s'.readU64 (mData + MktOff.insurance)).toNat = ins + repay ∧ (s'.readU64 (mData + MktOff.insFronted)).toNat = fronted - repay ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat = rPool + poolAdd ∧ (0 < poolAdd → (s'.readU64 (mData + MktOff.insFronted)).toNat = 0)) := by
  refine ⟨?_, ?_⟩
  · intro dData mData fData claim remPnl s s' hSp hDA hMA hPA hDO hMO hPO hDM hDF hMF hOk hAct hCov hTot hCl
    have hR := (T10.compiled_realizeWinnerPnl_exact_payout_and_fronting_guards dData mData fData claim remPnl s s'
      (by have := hSp.1; omega) (by have := hSp.2; omega) (by have := hSp.2; omega) (by have := hSp.2; omega)
      hDO hMO hPO hDM hDF hMF hOk).1 ⟨hAct, hCov, hTot, hCl⟩
    exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, fun _ => by omega⟩
  · intro dData mData cashIn s s' hDO hMO hDM hOk
    have hC := T10.compiled_creditMarketFromLoser_senior_repayment dData mData cashIn s s' hDO hMO hDM hOk
    exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.2.2.2.1⟩

private theorem settleAndRefreshLeg_flat_realize_exact
    (dData mData fData slotIdx curSlot sf : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hFlat : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∨
             s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0)
    (hAct : s.readU8 (mData + MktOff.status) = STATUS_ACTIVE)
    (hCov : (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤ (s.readU64 (mData + MktOff.realizedPool)).toNat)
    (hTotPos : 0 < (s.readU64 (fData + PflOff.capital + (0 : UInt64))).toNat ∨ True)
    (hTotNZ : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat →
              0 < (s.readU64 (mData + MktOff.totalPosPnl)).toNat)
    (hSet : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let claim := (s.readU64 (lp + LegOff.posPnl)).toNat
    sf = 0 ∧
    s'.readU64 (lp + LegOff.posPnl) = 0 ∧
    (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat + claim ∧
    (s'.readU64 (mData + MktOff.realizedPool)).toNat + claim = (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
    (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + claim = (s.readU64 (mData + MktOff.totalPosPnl)).toNat ∧
    s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
    s'.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hFlatB : (s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0)) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    rcases hFlat with hs | hr
    · exact h.1 hs
    · rw [hr] at h; exact absurd h.2 (by decide)
  unfold Program.settleAndRefreshLeg at hSet
  have hSet := bind_loadU8_ok hSet
  have hSet := bind_loadU64_ok hSet
  have hSet := bind_loadU64_ok hSet
  have hNotAct : ¬ ((s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
      decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0)) = true) := by
    dsimp only [lp] at hFlatB; rw [hFlatB]; decide
  have hTail := if_sol_false hNotAct hSet
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨pp2, sR, hReal, hTail⟩
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sW, hW, hTail⟩
  rw [storeU64_ok_iff] at hW
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sSy, hSync, hRet⟩
  rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, rfl⟩
  have hRSpec := kernel_realizeWinnerPnl_spec dData mData fData (s.readU64 (lp + LegOff.posPnl)) pp2 s sR
    hd hm hf hDM hDF hMF (hSp.mono (by omega)) hReal
  have hSpR : StackRoom sR 40 := hRSpec.2.1.room_after (need := 40) (hSp.mono (by omega))
  have ⟨hMSy, _, hCapSy⟩ := kernel_syncLegMargins_spec mData fData slotIdx curSlot sW s' hf hIdx
    (by unfold StackRoom at hSpR ⊢; rw [hW, writeU64_stackSp]; exact StackRoom.mono hSpR (by omega)) hSync
  have hPosPnlSy := (syncLegMargins_exact_mm_and_cap_lock mData fData slotIdx curSlot sW s' hm hf hIdx hMF
    (by unfold StackRoom at hSpR ⊢; rw [hW, writeU64_stackSp]; exact StackRoom.mono hSpR (by omega)) hSync).2.2.2
  have ⟨hPp0, hCapGain, hPayM⟩ : pp2 = 0 ∧
      (sR.readU64 (fData + PflOff.capital)).toNat =
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat ∧
      ((sR.readU64 (mData + MktOff.realizedPool)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
       (sR.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat ∧
       sR.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
       sR.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted)) := by
    by_cases hC0 : s.readU64 (lp + LegOff.posPnl) = 0
    · rw [hC0] at hReal; unfold Program.realizeWinnerPnl at hReal; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hReal
      rcases hReal with ⟨rfl, rfl⟩; rw [hC0]; exact ⟨rfl, by simp, rfl, rfl, rfl, rfl⟩
    · have hClPos : 0 < (s.readU64 (lp + LegOff.posPnl)).toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.pos_iff_ne_zero.mpr hC0)
      have hRT10 := T10.compiled_realizeWinnerPnl_exact_payout_and_fronting_guards dData mData fData (s.readU64 (lp + LegOff.posPnl)) pp2 s sR
        (by have := hSp.1; omega) (by have := hd.1; have := hSp.2; omega)
        (by have := hm.1; have := hSp.2; omega) (by have := hf.1; have := hSp.2; omega)
        (by have := hd.2; omega) (by have := hm.2; omega) (by have := hf.2; omega)
        hDM hDF hMF hReal
      have hREx := realizeWinnerPnl_exact_eq dData mData fData (s.readU64 (lp + LegOff.posPnl)) pp2 s sR
        hd hm hf hDM hDF hMF (hSp.mono (by omega)) hReal
      have hA := hRT10.1 ⟨hAct, hCov, hTotNZ hClPos, hClPos⟩
      have hHaircut := hRSpec.2.2.2.2.2.2.2.2.2.1
      have hPoolEq : (sR.readU64 (mData + MktOff.realizedPool)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat =
          (s.readU64 (mData + MktOff.realizedPool)).toNat := by
        have := hREx.2.2.1; have := hREx.2.2.2; have := hA.1; have := hA.2.1; have := hA.2.2.2.1; omega
      have hTotEq : (sR.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat =
          (s.readU64 (mData + MktOff.totalPosPnl)).toNat := by
        have := hREx.2.2.1; have := hREx.2.2.2; have := hA.1; have := hA.2.1; omega
      exact ⟨hA.1, hA.2.1, hPoolEq, hTotEq, UInt64.toNat_inj.mp hA.2.2.1, UInt64.toNat_inj.mp hA.2.2.2.1⟩
  have hRLock : sR.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
    hf.memEqOutside_readU64 (by decide) hRSpec.1 fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
  have hWCap : sW.readU64 (fData + PflOff.capital) = sR.readU64 (fData + PflOff.capital) := by
    rw [hW]
    exact readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
      mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) fun hin =>
        not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)
  have hWLock : sW.readU64 (fData + PflOff.totalLockedMm) = sR.readU64 (fData + PflOff.totalLockedMm) := by
    rw [hW]
    exact readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
      mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) fun hin =>
        not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)
  have hMEq_s' : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = sR.readU64 (mData + o) := fun o ho => by
    rw [hm.memEqOutside_readU64 ho hMSy fun x hx hr => by
          rcases hr with h | h | h | h | h
          · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h
          · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h
          · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h
          · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h
          · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub ho hx),
        hW, readU64_eq_of_memEqRange (hNW_M o ho) fun x hx =>
          mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
            not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub ho hx)]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPosPnlSy, hW, readU64_eq_of_memEqRange (hNW_L LegOff.posPnl (by decide)) (fun _ _ => rfl), SvmState.readU64_writeU64_same, hPp0]
  · change (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat
    have hCapSum : (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (sR.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat := by
      rw [hCapSy, hWCap, hWLock, hRLock]
    rw [hCapSum, hCapGain]; omega
  · rw [hMEq_s' MktOff.realizedPool (by decide)]; exact hPayM.1
  · rw [hMEq_s' MktOff.totalPosPnl (by decide)]; exact hPayM.2.1
  · rw [hMEq_s' MktOff.insurance (by decide)]; exact hPayM.2.2.1
  · rw [hMEq_s' MktOff.insFronted (by decide)]; exact hPayM.2.2.2

/-- **Proof A, Rule 6 Part B (`proofA_active_flat_market_full_payout_from_pnlSolvent`)**:
    End-to-end Gap-4 payout theorem on compiled `Program.handleRefreshLeg` (`Op 10`) & `cPost := commitTx c metas signers sPost`:
    under `ChainMktPnlSolventInv` + `ChainMktPotMutex`, on ANY active flat market (`rawBasisLong = 0 ∧ rawBasisShort = 0`),
    **WITHOUT assuming `totalPosPnl ≤ realizedPool`**:
    1. Automatically discharges `acctMktInsFronted m1 = 0` and `(acctMktTotalPosPnl m1).toNat ≤ (acctMktRealizedPool m1).toNat`
       via `ChainPnlSolvent.active_flat_market_pool_ge_totPnl_plus_fronted`,
    2. Proves 100% 1:1 payout of `acctLegPosPnl p1 slotIdx` directly into `p2` (`acctPflTotalCap p2 = acctPflTotalCap p1 + posPnl0`,
       `acctLegPosPnl p2 slotIdx = 0`, `realizedPool2 + posPnl0 = realizedPool1`, `totalPosPnl2 + posPnl0 = totalPosPnl1`,
       and `acctMktInsurance m2 = acctMktInsurance m1 ∧ acctMktInsFronted m2 = 0`). -/
theorem proofA_active_flat_market_full_payout_from_pnlSolvent
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (pflKeys : List Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    (hOpt0 : (if 2 ≤ ix.size then byteArrayRead ix 1 else 0) = 0)
    (hCall : Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let cPost := commitTx c metas signers sPost
    3 ≤ metas.length ∧
    ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length),
      ∃ (dAcct1 mAcct1 pAcct1 mAcct2 pAcct2 : ChainAcct) (slotIdx : Nat),
        c.accts (metas[0]'h0).key = some dAcct1 ∧ c.accts (metas[1]'h1).key = some mAcct1 ∧ c.accts (metas[2]'h2).key = some pAcct1 ∧
      cPost.accts (metas[1]'h1).key = some mAcct2 ∧ cPost.accts (metas[2]'h2).key = some pAcct2 ∧
      isLiveDexAcct df.percProgId dAcct1 ∧ isLiveMktAcct df.percProgId mAcct1 ∧ isLivePflAcct df.percProgId pAcct1 ∧
      acctMktDex mAcct1 = (metas[0]'h0).key ∧ acctPflDex pAcct1 = (metas[0]'h0).key ∧
      slotIdx < MAX_LEGS.toNat ∧ acctLegActive pAcct1 slotIdx ≠ 0 ∧ acctLegMarket pAcct1 slotIdx = (metas[1]'h1).key ∧
      ((metas[0]'h0).key = df.dexKey →
       ChainPnlSolvent.ChainMktPnlSolventInv df c (metas[1]'h1).key pflKeys →
       ChainMktPotMutex df.percProgId mAcct1 →
       acctMktStatus mAcct1 = STATUS_ACTIVE →
       acctMktRawBasisLong mAcct1 = 0 → acctMktRawBasisShort mAcct1 = 0 →
       (acctLegSide pAcct1 slotIdx = SIDE_FLAT ∨ acctLegSide pAcct1 slotIdx = SIDE_LONG ∨ acctLegSide pAcct1 slotIdx = SIDE_SHORT) →
       (0 < (acctLegPosPnl pAcct1 slotIdx).toNat → 0 < (acctMktTotalPosPnl mAcct1).toNat) →
       acctMktInsFronted mAcct1 = 0 ∧
       (acctMktTotalPosPnl mAcct1).toNat ≤ (acctMktRealizedPool mAcct1).toNat ∧
       (acctLegSide pAcct1 slotIdx = SIDE_FLAT ∨ (acctLegRawBasis pAcct1 slotIdx).toNat = 0) ∧
       let claim := (acctLegPosPnl pAcct1 slotIdx).toNat
       acctLegPosPnl pAcct2 slotIdx = 0 ∧
       acctPflTotalCap pAcct2 = acctPflTotalCap pAcct1 + claim ∧
       (acctMktRealizedPool mAcct2).toNat + claim = (acctMktRealizedPool mAcct1).toNat ∧
       (acctMktTotalPosPnl mAcct2).toNat + claim = (acctMktTotalPosPnl mAcct1).toNat ∧
       acctMktInsurance mAcct2 = acctMktInsurance mAcct1 ∧
       acctMktInsFronted mAcct2 = 0) := by
  intro cPost
  let optFlag : UInt8 := if 2 ≤ ix.size then byteArrayRead ix 1 else 0
  let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  have hPeel := hCall; unfold Program.handleRefreshLeg at hPeel
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨⟨n, dex, ixS, progId⟩, sP, hP0, hPeel⟩
  have hP0' := hP0; rw [hv.parseIxOnly_valid] at hP0'
  rcases Prod.mk.inj (SvmStep.ok.inj hP0').1 with ⟨rfl, rfl, rfl, rfl⟩
  cases (SvmStep.ok.inj hP0').2
  have ⟨hN3B, hPeel⟩ := bind_require_ok hPeel
  have hLen3 : 3 ≤ metas.length := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN3B)
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    rw [UInt64.toNat_ofNat_of_lt' (by rw [txAccSpecs_length]; have := hB.1; omega), txAccSpecs_length] at hGe
    exact hGe
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨mkt, hN1, hPeel⟩
  have hMktEq : mkt = accPtr ACC_MEM_LO specs 1 := by
    have h := hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; omega); rw [h] at hN1; cases hN1; rfl
  subst hMktEq
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨pfl, hN2, hPeel⟩
  have hPflEq : pfl = accPtr ACC_MEM_LO specs 2 := by
    have h := hv.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; omega); rw [h] at hN2; cases hN2; rfl
  subst hPflEq
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd2, hPeel⟩
  have hnd0 := nonDup_of_requireNonDup hB h0 hNd0
  have hnd1 := nonDup_of_requireNonDup hB h1 hNd1
  have hnd2 := nonDup_of_requireNonDup hB h2 hNd2
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, _, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr2, hPeel⟩
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hWr1).1
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff ..).mp hWr2).1
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk2, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hDexM, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hDexP, hPeel⟩
  obtain ⟨dAcct1, hd1, hdOwn, hdSz, hdMag, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨mAcct1, hm1, hmLive, hmDexRaw, hmSpan, _, _, _⟩ := Spec.requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hChk1 hDexM
  obtain ⟨pAcct1, hp1, hpLive, hpDexRaw, hpSpan, _, _, _⟩ := Spec.requirePflAcct_ok rfl hB h0 h2 hnd0 hnd2 hChk2 hDexP
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hdSpan.1, hdSpan.2⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := ⟨hmSpan.1, hmSpan.2⟩
  have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) := ⟨hpSpan.1, hpSpan.2⟩
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dAcct1 := by unfold Chain.acctOrEmpty; rw [hd1]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = pAcct1 := by unfold Chain.acctOrEmpty; rw [hp1]
  have hDM' : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _)
  have hDF' : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _)
  have hMF' : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _)
  have hPeel := bind_loadU8_ok hPeel; have ⟨_, hPeel⟩ := bind_require_ok hPeel
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨curSlot, sClk, hCk, hPeel⟩
  have hSpPre : StackRoom sPre 4096 := ⟨by change 4096 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot sPre sClk (hSpPre.mono (by omega)) hCk
  have hSpCk : StackRoom sClk 128 := hStCk.room_after (need := 128) (hSpPre.mono (by omega))
  have hPeel := bind_loadU64_ok hPeel
  rcases bind_pureM_ok (findLegLoop_pure _ _ _) hPeel with ⟨slotIdxU, hFind, hPeel⟩
  have ⟨hSlotLtB, hPeel⟩ := bind_require_ok hPeel
  have hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hLegMkt, hPeel⟩
  have ⟨_, hActCk, _⟩ := findLegLoop_found_active _ _ 0 hFind hSlotLt
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hActPre : sPre.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.active) ≠ 0 := by
    change sClk.mem _ ≠ 0 at hActCk
    have hNW0 := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).1
    rw [hAccCk _ (by have := hLpV.1; omega)] at hActCk
    exact hActCk
  have hMktPre : readPubkey sPre (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.market) =
      (metas[1]'h1).key := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sClk sClk).mp hLegMkt).1
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 8 :=
      ptr_add_nat ABI.accKeyOffset 8 (by dsimp only [specs]; have := hI1.2.1; omega) h8
    have hMaxI : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hK32 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat + 32 ≤ 2 ^ 64 := by
      rw [hK8]; dsimp only [specs] at hI1 ⊢; have := hI1.2.1; omega
    have hM32 := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
    have hL32 := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).1
    rw [readPubkey_eq_of_mem_agree (s2 := sClk) hM32 (fun x hx => (hAccCk x (by unfold inSpanNat at hx; rw [hL32] at hx; have := hLpV.1; omega)).symm)]
    rw [← hEq, readPubkey_eq_of_mem_agree (s2 := sPre) hK32 (fun x hx => by
      have hStLe : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      exact hAccCk x (by dsimp only [specs] at hI1 hK8 ⊢; unfold inSpanNat at hx; rw [hK8] at hx; have := hI1.1; omega))]
    exact hI1.2.2.2.1
  have ⟨hLegAct1, hLegMkt1⟩ := slot_leg_active_and_market (progId := df.percProgId) hB h2 hnd2 hp1 hpLive.2.1 hfV hSlotLt hActPre hMktPre
  have hIxB := ixPtr_bounds (progId := df.percProgId) hB
  have hOf2 : ∃ ofv sOpt, (if UInt64.ofNat ix.size ≥ 2 then loadU8 (afterAccsPtr ACC_MEM_LO specs + 8) 1 else pure 0) sClk = .ok ofv sOpt ∧
      (if (ofv == 2) = true then do
          let lp := Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU
          let side ← loadU8 lp LegOff.side
          let rawB ← loadU64 lp LegOff.rawBasis
          SolanaM.require (side != SIDE_FLAT && decide (rawB > 0)) PErr.positionHealthy
          let kSide ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
          let entryK ← loadU64 lp LegOff.entryK
          SolanaM.require (decide (entryK > kSide)) PErr.positionHealthy
          let loss ← Program.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
          let avail1 ← checkedAdd64 (← loadU64 lp LegOff.posPnl) (← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.capital)
          let availTot ← checkedAdd64 avail1 (← loadU64 lp LegOff.lockedMm)
          SolanaM.require (decide (loss > availTot)) PErr.positionHealthy
          storeU8 lp LegOff.bankruptMark 1
          storeU64 lp LegOff.lastRefreshSlot curSlot
        else do
          SolanaM.require (ofv == 0) PErr.invalidParams
          let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
              (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))
              slotIdxU curSlot false
          Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU) sOpt = .ok () sPost := by
    by_cases hGe : UInt64.ofNat ix.size ≥ 2
    · simp only [hGe, ↓reduceIte, bind_ok_iff] at hPeel ⊢
      rcases hPeel with ⟨ofv, sOpt, hOf, hRest⟩
      exact ⟨ofv, sOpt, hOf, hRest⟩
    · simp only [hGe, ↓reduceIte, bind_ok_iff, pure_ok_iff] at hPeel ⊢
      rcases hPeel with ⟨ofv, sOpt, ⟨rfl, rfl⟩, hRest⟩
      exact ⟨0, sOpt, ⟨rfl, rfl⟩, hRest⟩
  rcases hOf2 with ⟨ofv, sOpt, hOf, hPeelOpt⟩
  have hOfEq : ofv = 0 := by
    rw [← hOpt0]
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    have h8u : (8 : UInt64).toNat = 8 := rfl
    have h1u : (1 : UInt64).toNat = 1 := rfl
    have hIxNat : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)
    by_cases h2le : 2 ≤ ix.size
    · have h2leU : UInt64.ofNat ix.size ≥ 2 := UInt64.le_iff_toNat_le.mpr (by rw [hIxNat]; exact h2le)
      simp only [h2leU, ↓reduceIte, loadU8_ok_iff] at hOf; rcases hOf with ⟨rfl, _⟩
      simp only [h2le, ↓reduceIte]
      have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hCk1 : sClk.mem ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) = sPre.mem ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) :=
        hAccCk _ (by dsimp only [specs] at hIxB ⊢; have h1u : (1 : UInt64).toNat = 1 := rfl; have := hIxB.1; have := hIxB.2; rw [u64_add_toNat_noWrap (by omega)]; omega)
      change sClk.mem ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) = byteArrayRead ix 1
      rw [hCk1]; exact serializeTx_ix_readU8 c metas signers ix df.percProgId hB 1 (by omega)
    · have hLtU' : ¬ UInt64.ofNat ix.size ≥ 2 := fun h => h2le (by have := UInt64.le_iff_toNat_le.mp h; rwa [hIxNat] at this)
      simp only [hLtU', ↓reduceIte, pure_ok_iff] at hOf
      simp only [h2le, ↓reduceIte]; exact hOf.1
  have hOptS : sOpt = sClk := by
    by_cases h2le : UInt64.ofNat ix.size ≥ 2
    · simp only [h2le, ↓reduceIte, loadU8_ok_iff] at hOf; exact hOf.2
    · simp only [h2le, ↓reduceIte, pure_ok_iff] at hOf; exact hOf.2
  rw [hOfEq, hOptS] at hPeelOpt
  have hOpt0F : ((0 : UInt8) == 2) = false := rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hOpt0F]; decide))] at hPeelOpt
  have ⟨_, hPeel⟩ := bind_require_ok hPeelOpt
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨sf, sSet, hSet, hFree⟩
  have hC2M := commitTx_writable_at_slot c metas signers sPost hWrt1 h1 rfl hnd1
  have hC2P := commitTx_writable_at_slot c metas signers sPost hWrt2 h2 rfl hnd2
  refine ⟨hLen3, fun _ _ _ => ⟨dAcct1, mAcct1, pAcct1,
    readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty (metas[1]'h1).key).executable,
    readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2) (c.acctOrEmpty (metas[2]'h2).key).executable,
    slotIdxU.toNat, hd1, hm1, hp1, hC2M, hC2P, ⟨hdOwn, hdSz, hdMag⟩, hmLive, hpLive, hmDexRaw, hpDexRaw,
    hSlotLt, hLegAct1, hLegMkt1, fun hDexIsKey hPnlSolv hPotMut hAct hFlatL hFlatS hSideClean hTotNZ => ?_⟩⟩
  have hmDex : acctMktDex mAcct1 = df.dexKey := hmDexRaw.trans hDexIsKey
  have hpDex : acctPflDex pAcct1 = df.dexKey := hpDexRaw.trans hDexIsKey
  have ⟨hCovPF, hCovOnly⟩ := ChainPnlSolvent.active_flat_market_pool_ge_totPnl_plus_fronted hPnlSolv hm1 hmLive hmDex hAct hFlatL hFlatS
  have hFront0 : acctMktInsFronted mAcct1 = 0 := by
    have hMut := hPotMut hmLive
    rcases hMut with hR0 | hF0
    · have : (acctMktRealizedPool mAcct1).toNat = 0 := by rw [hR0]; rfl
      have hZ : (0 : UInt64).toNat = 0 := rfl
      exact UInt64.toNat_inj.mp (by rw [hZ]; omega)
    · exact hF0
  have hLegFlat : acctLegSide pAcct1 slotIdxU.toNat = SIDE_FLAT ∨ (acctLegRawBasis pAcct1 slotIdxU.toNat).toNat = 0 := by
    rcases hSideClean with hs | hs | hs
    · exact Or.inl hs
    · right
      have hSumL := (hPnlSolv.2.2 mAcct1 hm1 hmLive hmDex hAct).2.1
      rw [hFlatL] at hSumL
      have hMem := hPnlSolv.2.1 (metas[2]'h2).key pAcct1 hp1 hpLive hpDex
      have hZ := (LeanSVM.Verify.ChainLegSum.sumChainLegs_eq_zero_iff _ _ _).mp hSumL.symm (metas[2]'h2).key hMem slotIdxU.toNat hSlotLt
      rwa [ChainPnlSolvent.legSideRawBasis_of_live hp1 hpLive hpDex hLegAct1 hLegMkt1 hs] at hZ
    · right
      have hSumS := (hPnlSolv.2.2 mAcct1 hm1 hmLive hmDex hAct).2.2.1
      rw [hFlatS] at hSumS
      have hMem := hPnlSolv.2.1 (metas[2]'h2).key pAcct1 hp1 hpLive hpDex
      have hZ := (LeanSVM.Verify.ChainLegSum.sumChainLegs_eq_zero_iff _ _ _).mp hSumS.symm (metas[2]'h2).key hMem slotIdxU.toNat hSlotLt
      rwa [ChainPnlSolvent.legSideRawBasis_of_live hp1 hpLive hpDex hLegAct1 hLegMkt1 hs] at hZ
  -- Readback pre-state values at `sClk`
  have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPreEq : ∀ (a : ChainAcct) (j : Nat) (hj : j < metas.length)
      (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      c.accts (metas[j]'hj).key = some a → ∀ (off : UInt64), off.toNat + 8 ≤ a.data.size →
      sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs j) + off) = byteArrayReadU64 a.data off.toNat := fun a j hj hnd ha off ho => by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [ha]
    have hMaxI : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    dsimp only [specs] at hI ⊢
    have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 :=
      ptr_add_nat ABI.accDataOffset 88 (by have := hI.2.1; rw [hOr] at this; omega) rfl
    have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by rw [hDP]; have := hI.2.1; rw [hOr] at this; omega), hDP]; have := hI.2.1; rw [hOr] at this; omega
    rw [readU64_eq_of_mem_agree (s2 := sPre) hNW fun x hx =>
      hAccCk x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by rw [hDP]; have := hI.2.1; rw [hOr] at this; omega), hDP] at hx; have := hI.1; omega)]
    exact slot_rdU64 hB hj hnd ha off ho
  have hPreM := hPreEq mAcct1 1 h1 hnd1 hm1; have hPreP := hPreEq pAcct1 2 h2 hnd2 hp1
  have hLpPtrAdd : ∀ (off : UInt64), off.toNat ≤ PflOff.legStride.toNat →
      Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + off =
      AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + off.toNat) := fun off ho => by
    apply UInt64.toNat_inj.mp
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl; have hMax : MAX_LEGS.toNat = 8 := rfl
    have hf976 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)).toNat + 976 < 2 ^ 64 := by have := hfV.2; rw [h976] at this; exact this
    have hMul : (slotIdxU * PflOff.legStride).toNat = slotIdxU.toNat * 104 := by rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
    have hA1 : (PflOff.headerSize + slotIdxU * PflOff.legStride).toNat = 144 + slotIdxU.toNat * 104 := by
      rw [u64_add_toNat_noWrap (by rw [h144, hMul]; omega), h144, hMul]
    have hBase : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)).toNat + (144 + slotIdxU.toNat * 104) := by
      unfold Program.legPtrAt; rw [u64_add_assoc, u64_add_toNat_noWrap (by rw [hA1]; omega), hA1]
    have hL : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + off).toNat =
        (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU).toNat + off.toNat :=
      u64_add_toNat_noWrap (by rw [hBase]; omega)
    unfold legOffNat; rw [hL, hBase, u64_add_ofNat_toNat_noWrap (by rw [h144, h104]; omega), h144, h104]; omega
  have hPreSide : sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.side) =
      acctLegSide pAcct1 slotIdxU.toNat := by
    have hSlotLt8 : slotIdxU.toNat < 8 := hSlotLt
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl; have hS1 : LegOff.side.toNat = 1 := rfl
    have hOffOk : legOffNat slotIdxU.toNat + LegOff.side.toNat + 1 ≤ (c.acctOrEmpty (metas[2]'h2).key).data.size := by
      rw [hOr2, hpLive.2.1]; unfold legOffNat; rw [h144, h104, h976, hS1]; omega
    dsimp only [specs] at *
    rw [hLpPtrAdd LegOff.side (by decide)]; change sClk.mem _ = _
    have := hAccCk (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + LegOff.side.toNat))
      (by have := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1; rw [← hLpPtrAdd LegOff.side (by decide)]; have := hLpV.1; omega)
    rw [this]; have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h2 hnd2
      (off := legOffNat slotIdxU.toNat + LegOff.side.toNat) hOffOk
    rw [hOr2] at hR; exact hR
  have hPreL64 : ∀ (off : UInt64), off.toNat + 8 ≤ PflOff.legStride.toNat →
      sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + off) =
        byteArrayReadU64 pAcct1.data (legOffNat slotIdxU.toNat + off.toNat) := fun off ho => by
    have hSlotLt8 : slotIdxU.toNat < 8 := hSlotLt
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl
    have hHo : off.toNat + 8 ≤ 104 := by rw [← h104]; exact ho
    have hSz : legOffNat slotIdxU.toNat + off.toNat + 8 ≤ 976 := by
      unfold legOffNat; rw [h144, h104]; omega
    have hBnd : legOffNat slotIdxU.toNat + off.toNat < 2 ^ 64 := by omega
    rw [hLpPtrAdd off (by omega)]
    exact (hPreP (UInt64.ofNat (legOffNat slotIdxU.toNat + off.toNat))
      (by rw [UInt64.toNat_ofNat_of_lt' hBnd, hpLive.2.1, h976]; exact hSz)).trans
      (by rw [UInt64.toNat_ofNat_of_lt' hBnd])
  have hPreRaw : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.rawBasis) = acctLegRawBasis pAcct1 slotIdxU.toNat :=
    by simpa [acctLegRawBasis] using hPreL64 LegOff.rawBasis (by decide)
  have hPrePP : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.posPnl) = acctLegPosPnl pAcct1 slotIdxU.toNat :=
    by simpa [acctLegPosPnl] using hPreL64 LegOff.posPnl (by decide)
  have hPreCap : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.capital) = acctPflCapital pAcct1 :=
    by simpa [acctPflCapital] using hPreP PflOff.capital (by rw [hpLive.2.1]; decide)
  have hPreLock : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.totalLockedMm) = acctPflTotalLockedMm pAcct1 :=
    by simpa [acctPflTotalLockedMm] using hPreP PflOff.totalLockedMm (by rw [hpLive.2.1]; decide)
  have hPrePool : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.realizedPool) = acctMktRealizedPool mAcct1 :=
    by simpa [acctMktRealizedPool] using hPreM MktOff.realizedPool (by rw [hmLive.2.1]; decide)
  have hPreTot : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalPosPnl) = acctMktTotalPosPnl mAcct1 :=
    by simpa [acctMktTotalPosPnl] using hPreM MktOff.totalPosPnl (by rw [hmLive.2.1]; decide)
  have hPreIns : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) = acctMktInsurance mAcct1 :=
    by simpa [acctMktInsurance] using hPreM MktOff.insurance (by rw [hmLive.2.1]; decide)
  have hPreFr : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insFronted) = acctMktInsFronted mAcct1 :=
    by simpa [acctMktInsFronted] using hPreM MktOff.insFronted (by rw [hmLive.2.1]; decide)
  have hPreSt : sClk.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.status) = acctMktStatus mAcct1 := by
    dsimp only [specs] at hmV ⊢
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat) (by rw [hOr1, hmLive.2.1]; decide)
    rw [hOr1] at hR; change _ = acctMktStatus mAcct1 at hR
    have hStEq : MktOff.status = UInt64.ofNat MktOff.status.toNat := rfl
    have hInGe : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + UInt64.ofNat MktOff.status.toNat).toNat := by
      rw [← hStEq]; have := (hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).1; have := hmV.1; omega
    change sClk.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) = _
    rw [hStEq]; change sClk.mem _ = _; rw [hAccCk _ (by have := hInGe; omega)]; exact hR
  have hFlatClk : sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.side) = SIDE_FLAT ∨
      sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.rawBasis) = 0 := by
    rw [hPreSide, hPreRaw]; rcases hLegFlat with h | h; exact Or.inl h; exact Or.inr (UInt64.toNat_inj.mp h)
  have ⟨_, hSetPP, hSetCap, hSetPool, hSetTot, hSetIns, hSetFr⟩ := settleAndRefreshLeg_flat_realize_exact _ _ _ slotIdxU curSlot sf sClk sSet
    hdV hmV hfV hSlotLt hDM' hDF' hMF' (hSpCk.mono (by omega)) hFlatClk (by rw [hPreSt]; exact hAct) (by rw [hPreTot, hPrePool]; exact hCovOnly)
    (Or.inr trivial) (fun hPos => by rw [hPrePP] at hPos; rw [hPreTot]; exact hTotNZ hPos) hSet
  have ⟨hFrMem, _, hFrCap, hFrLock⟩ := kernel_freeLegIfEmpty_spec _ slotIdxU sSet sPost hfV hSlotLt hFree
  have hFrSt := kernel_freeLegIfEmpty_state _ slotIdxU sSet sPost hfV hSlotLt hFree
  have ⟨hOutSet, _, _, _, _, _⟩ := settleRefresh_preserves_outside_data4 hdV hmV hfV hSlotLt hDM' hDF' hMF' (hSpCk.mono (by omega)) hSet
  have hOutAllPost : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size x →
      sPost.mem x = sPre.mem x := fun x hx hd' hm' hf' => by
    rw [hFrMem x (fun h => hf' (legPtrAt_inSpan_pfl hfV hSlotLt h)), hOutSet x hx hd' hm' hf', hAccCk x (by omega)]
  have hHdrM := readChainAcct_live_pres_of_hdr_agree hB h1 hnd1 hm1 hmLive.2.1 fun x hLo hHi =>
    hOutAllPost x (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1).1; omega)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h0 hnd1 hnd0 (by rw [hOr0, hdSz]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h2 hnd1 hnd2 (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _) hLo hHi)
  have hHdrP := readChainAcct_live_pres_of_hdr_agree hB h2 hnd2 hp1 hpLive.2.1 fun x hLo hHi =>
    hOutAllPost x (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2).1; omega)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h2 h0 hnd2 hnd0 (by rw [hOr0, hdSz]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h2 h1 hnd2 hnd1 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h2 h2 hnd2 hnd2 (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _) hLo hHi)
  have hPostP64 : ∀ (off : UInt64), off.toNat + 8 ≤ PflOff.size.toNat →
      byteArrayReadU64 (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
        (c.acctOrEmpty (metas[2]'h2).key).executable).data off.toNat =
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + off) := fun off ho => by
    have := readChainAcctFromSlot_readU64 sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable off.toNat (by rw [hHdrP.2.2.1]; exact ho)
      (by have := (hfV.off_noWrap (off := off) (w := 8) ho (by decide)).2.1; rw [u64_add_toNat_noWrap (by have := hfV.2; omega)] at this; exact this)
    simpa [UInt64.ofNat_toNat] using this
  have hPostM64 : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 (readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
        (c.acctOrEmpty (metas[1]'h1).key).executable).data off.toNat =
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + off) := fun off ho => by
    have := readChainAcctFromSlot_readU64 sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable off.toNat (by rw [hHdrM.2.2.1]; exact ho)
      (by have := (hmV.off_noWrap (off := off) (w := 8) ho (by decide)).2.1; rw [u64_add_toNat_noWrap (by have := hmV.2; omega)] at this; exact this)
    simpa [UInt64.ofNat_toNat] using this
  have hMPost : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + off) =
      sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + off) := fun off ho =>
    readU64_eq_of_mem_agree (hmV.off_noWrap (off := off) (w := 8) ho (by decide)).2.1 fun x hx =>
      hFrMem x fun hL => not_inSpan_of_spansDisjoint hMF' (legPtrAt_inSpan_pfl hfV hSlotLt hL) (hmV.inSpan_sub ho (w := 8) ⟨hx.1, hx.2⟩)
  have hPPPost0 : byteArrayReadU64 (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable).data (legOffNat slotIdxU.toNat + LegOff.posPnl.toNat) = 0 := by
    have hSlotLt8 : slotIdxU.toNat < 8 := hSlotLt
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl; have hPpLe : LegOff.posPnl.toNat + 8 ≤ 104 := by decide
    have hBnd : legOffNat slotIdxU.toNat + LegOff.posPnl.toNat < 2 ^ 64 := by
      unfold legOffNat; rw [h144, h104]; omega
    have hSz : legOffNat slotIdxU.toNat + LegOff.posPnl.toNat + 8 ≤ PflOff.size.toNat := by
      unfold legOffNat; rw [h144, h104, h976]; omega
    have hEqP := hPostP64 (UInt64.ofNat (legOffNat slotIdxU.toNat + LegOff.posPnl.toNat))
      (by rw [UInt64.toNat_ofNat_of_lt' hBnd]; exact hSz)
    rw [UInt64.toNat_ofNat_of_lt' hBnd, ← hLpPtrAdd LegOff.posPnl (by decide)] at hEqP
    rw [hEqP]
    rcases hFrSt with rfl | _
    · exact hSetPP
    · -- When `freeLegIfEmpty` zeroes `lp`, `posPnl` in `sSet` was already `0`, or `zeroWordsLoop` wrote 0!
      have := hSetPP
      have hFrZero : Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU sSet = .ok () sPost := hFree
      unfold Program.freeLegIfEmpty at hFrZero
      have hFrZero := bind_loadU8_ok hFrZero
      by_cases hA : (sSet.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.active) != 0) = true
      · simp only [hA, ↓reduceIte] at hFrZero
        have hFrZero := bind_loadU8_ok hFrZero; have hFrZero := bind_loadU64_ok hFrZero
        have hFrZero := bind_loadU64_ok hFrZero; have hFrZero := bind_loadU64_ok hFrZero
        rcases ite_sol_cases hFrZero with hFrZero | hFrZero
        · have hLP0 : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + 0).toNat +
              (PflOff.legStride >>> 3).toNat * 8 ≤ 2 ^ 64 := by
            rw [u64_add_0]; have : (PflOff.legStride >>> 3).toNat = 13 := by decide
            have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega
          have hZ5 := zeroWordsLoop_zero_u64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU)
            13 0 (PflOff.legStride >>> 3) 8 sSet sPost (by decide) (by decide) hLP0 (by decide) hFrZero
          have h5Eq : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + 0 + (8 : UInt64) * 8 =
              Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.posPnl := by
            rw [u64_add_0]; congr 1
          rwa [h5Eq] at hZ5
        · rw [pure_ok_iff] at hFrZero; rw [hFrZero.2]; exact hSetPP
      · simp only [hA, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hFrZero; rw [hFrZero.2]; exact hSetPP
  refine ⟨hFront0, hCovOnly, hLegFlat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [acctLegPosPnl] using hPPPost0
  · unfold acctPflTotalCap acctPflCapital acctPflTotalLockedMm
    rw [hPostP64 PflOff.capital (by decide), hPostP64 PflOff.totalLockedMm (by decide), hFrCap, hFrLock]
    rw [hPrePP, hPreCap, hPreLock] at hSetCap; exact hSetCap
  · rw [acctMktRealizedPool, hPostM64 MktOff.realizedPool (by decide), hMPost MktOff.realizedPool (by decide)]
    rw [hPrePP, hPrePool] at hSetPool; exact hSetPool
  · rw [acctMktTotalPosPnl, hPostM64 MktOff.totalPosPnl (by decide), hMPost MktOff.totalPosPnl (by decide)]
    rw [hPrePP, hPreTot] at hSetTot; exact hSetTot
  · unfold acctMktInsurance at hPreIns ⊢
    rw [hPostM64 MktOff.insurance (by decide), hMPost MktOff.insurance (by decide), hSetIns, hPreIns]
  · unfold acctMktInsFronted at hPreFr ⊢
    rw [hPostM64 MktOff.insFronted (by decide), hMPost MktOff.insFronted (by decide), hSetFr, hPreFr]
    exact hFront0


end Percolator.Verify.ProofA_ExactRules
