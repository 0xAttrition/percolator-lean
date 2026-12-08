/- Percolator.Verify.PnlSolventOp13: Uniform Chain P&L-Solvency Preservation for `Op 13` (`ClearDeadLeg`).
   Pure Lean 4 kernel (`[propext, Classical.choice, Quot.sound]` only): 0 `sorry`, 0 `axiom`, 0 warnings. -/
import Percolator.Verify.PnlSolventKernels

namespace Percolator.Verify.PnlSolventOp13

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.ChainPnlSolvent Percolator.Verify.PnlSolventKernels
open Percolator.Verify.ProofC_WindDownLiveness hiding legSideRawBasis isLiveDexPflBool isLiveDexPflBool_eq_true_iff svmLegSideRaw

private abbrev sideOiOff  (isLong : Bool) : UInt64 := if isLong then MktOff.oiLong       else MktOff.oiShort
private abbrev sideRawOff (isLong : Bool) : UInt64 := if isLong then MktOff.rawBasisLong else MktOff.rawBasisShort
private abbrev sideAdlOff (isLong : Bool) : UInt64 := if isLong then MktOff.adlLong      else MktOff.adlShort

private def ClearDeadLegTailW (mData fData slotIdx : Ptr) (x : UInt64) : Prop :=
  inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨ inSpan (mData + MktOff.rawBasisLong) 8 x ∨
  inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
  inSpan (mData + MktOff.activeLegs) 8 x ∨ SyncLegFootprint fData slotIdx x ∨ FreeLegFootprint fData slotIdx x

private def ClearDeadLegW (dData mData fData slotIdx : Ptr) (x : UInt64) : Prop :=
  SettleRefreshFootprint dData mData fData slotIdx true x ∨ ClearDeadLegTailW mData fData slotIdx x

private theorem pnl_slack_close {r0 f0 r1 f1 net0 net1 cL0 cL1 cS0 cS1 uL0 uL1 uS0 uS1 D : Int}
    (hn0 : net0 = r0 * D - f0 * D) (hn1 : net1 = r1 * D - f1 * D) (h0 : r0 * D + cL0 + cS0 ≥ f0 * D)
    (hSl : net1 + uL1 + uS1 ≥ net0 + uL0 + uS0) (hL : cL1 = cL0 - uL0 + uL1) (hS : cS1 = cS0 - uS0 + uS1) : r1 * D + cL1 + cS1 ≥ f1 * D := by omega

private theorem ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj

private theorem fSpan_disj {a b wa wb : UInt64} (h : a.toNat + wa.toNat ≤ b.toNat ∨ b.toNat + wb.toNat ≤ a.toNat) :
    ({ off := a, size := wa } : FieldSpan).disjoint { off := b, size := wb } = true := by
  simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change a.toNat + wa.toNat ≤ b.toNat ∨ b.toNat + wb.toNat ≤ a.toNat; exact h

private theorem stk_store64_step {base off v : UInt64} {sz : Nat} {s s' r : SvmState} {cont : SolanaM Unit}
    (hSub : base.toNat + sz ≤ STACK_MEM_HI.toNat) (hFit : off.toNat + 8 ≤ sz) (hAcc : AccMemUnchanged s s')
    (hRun : (do storeU64 base off v; cont) s' = .ok () r) : ∃ s'', AccMemUnchanged s s'' ∧ s''.stackSp = s'.stackSp ∧ cont s'' = .ok () r := by
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, s'', hSt, hCont⟩; rw [storeU64_ok_iff] at hSt; subst s''
  refine ⟨_, hAcc.trans fun x hx => ?_, writeU64_stackSp .., hCont⟩
  have hHi := STACK_MEM_HI.toNat_lt; have h8 : (8 : UInt64).toNat = 8 := rfl; have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  exact mem_writeU64_outside_span s' (base + off) x v (by rw [hAdd]; omega) fun hin => hx (by unfold inSpan at hin; rw [hAdd, h8] at hin; omega)

/-- Steps past `#25.2` read-only `if sf > 0 then ... checkAllLegsFreshLoop ...` via `kernel_checkAllLegsFreshLoop_spec`. -/
private theorem checkFreshIfPos_accUnchanged
    {n sf mkt pfl progId fData curSlot : UInt64} {sSet sPost : SvmState} {cont : SolanaM Unit} (hSpSet : StackRoom sSet 512)
    (hRun : (do
      if sf > 0 then
        let mktArr ← stackAlloc 8; storeU64 mktArr 0 mkt; let tc := if n > 3 then n - 3 else 0
        let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
        let freshCtx ← stackAlloc 40; storeU64 freshCtx 0 progId; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
        storeU64 freshCtx 24 ts; storeU64 freshCtx 32 tc; Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 false
      cont) sSet = .ok () sPost) : ∃ sFr : SvmState, AccMemUnchanged sSet sFr ∧ StackRoom sFr 256 ∧ cont sFr = .ok () sPost := by
  by_cases hPos : sf > 0
  · simp only [hPos, ↓reduceIte] at hRun; have h8u : (8 : UInt64).toNat = 8 := rfl; have h40u : (40 : UInt64).toNat = 40 := rfl
    rw [bind_ok_iff] at hRun; rcases hRun with ⟨mktArr, sM1, hAl1, h⟩; rw [stackAlloc_ok_iff] at hAl1; rcases hAl1 with ⟨hMAEq, hsM1⟩
    rw [show ((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8 from by decide] at hMAEq
    have hGe8 : (8 : UInt64).toNat ≤ sSet.stackSp.toNat := by have := hSpSet.1; omega
    have hMA8 : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat := by rw [hMAEq, u64_sub_toNat_noWrap hGe8, h8u]; have := hSpSet.1; have := hSpSet.2; omega
    obtain ⟨sM2, hAccM2, hsM2, h⟩ := stk_store64_step hMA8 (by decide) (fun _ _ => by rw [hsM1]) h
    have hSpM2 := (show StackStep sSet sM2 8 from by unfold StackStep; rw [hsM2, hsM1, hMAEq, u64_sub_toNat_noWrap hGe8, h8u]; omega).room_after (need := 500) (hSpSet.mono (by omega))
    have hTsEx : ∃ ts : UInt64, (do let freshCtx ← stackAlloc 40; storeU64 freshCtx 0 progId; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1; storeU64 freshCtx 24 ts; storeU64 freshCtx 32 (if n > 3 then n - 3 else 0); Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 false; cont) sM2 = .ok () sPost := by
      by_cases hTc : (if n > 3 then n - 3 else 0) > 0
      · rw [ite_eq_left hTc] at h; rcases bind_pureM_ok (PureM.nextCursor _) h with ⟨ts, _, h⟩; exact ⟨ts, h⟩
      · rw [ite_eq_right hTc] at h; rcases bind_pureM_ok (PureM.pure (0 : UInt64)) h with ⟨ts, _, h⟩; exact ⟨ts, h⟩
    rcases hTsEx with ⟨ts, h⟩; rw [bind_ok_iff] at h; rcases h with ⟨freshCtx, sF0, hAl2, h⟩; rw [stackAlloc_ok_iff] at hAl2; rcases hAl2 with ⟨hFEq, hsF0⟩
    rw [show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 from by decide] at hFEq
    have hGe40 : (40 : UInt64).toNat ≤ sM2.stackSp.toNat := by have := hSpM2.1; omega
    have hF40 : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by rw [hFEq, u64_sub_toNat_noWrap hGe40, h40u]; have := hSpM2.1; have := hSpM2.2; omega
    obtain ⟨sF1, hAF1, hsF1, h⟩ := stk_store64_step hF40 (by decide) (fun _ _ => by rw [hsF0]) h; obtain ⟨sF2, hAF2, hsF2, h⟩ := stk_store64_step hF40 (by decide) hAF1 h
    obtain ⟨sF3, hAF3, hsF3, h⟩ := stk_store64_step hF40 (by decide) hAF2 h; obtain ⟨sF4, hAF4, hsF4, h⟩ := stk_store64_step hF40 (by decide) hAF3 h
    obtain ⟨sF5, hAF5, hsF5, h⟩ := stk_store64_step hF40 (by decide) hAF4 h
    have hSpF5 := (show StackStep sM2 sF5 40 from by unfold StackStep; rw [hsF5, hsF4, hsF3, hsF2, hsF1, hsF0, hFEq, u64_sub_toNat_noWrap hGe40, h40u]; omega).room_after (need := 450) (hSpM2.mono (by omega))
    rw [bind_ok_iff] at h; rcases h with ⟨_, sFr, hFr, h⟩; have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
    have ⟨hAccFr, hStFr0⟩ := kernel_checkAllLegsFreshLoop_spec fData freshCtx curSlot 0 false sF5 sFr (by rw [h192]; exact hSpF5.mono (by omega)) hFr
    exact ⟨sFr, (hAccM2.trans hAF5).trans hAccFr, (show StackStep sF5 sFr 192 from h192 ▸ hStFr0).room_after (need := 256) (hSpF5.mono (by omega)), h⟩
  · simp only [hPos, ↓reduceIte] at hRun; exact ⟨sSet, AccMemUnchanged.refl sSet, hSpSet.mono (by omega), hRun⟩

/-- Footprint and active-branch (`isWindDown = false`) specification of `closeSingleLegSide`. -/
private theorem closeSingleLegSide_spec_op13
    (mData oiOff rawOff adlOff rawB : UInt64) (isWindDown : Bool) (s s' : SvmState) (hm : MktPtrValid mData)
    (hOiFit : oiOff.toNat + 8 ≤ MktOff.size.toNat) (hRawFit : rawOff.toNat + 8 ≤ MktOff.size.toNat) (hAdlFit : adlOff.toNat + 8 ≤ MktOff.size.toNat)
    (hDisjOR : oiOff.toNat + 8 ≤ rawOff.toNat ∨ rawOff.toNat + 8 ≤ oiOff.toNat) (hDisjOA : oiOff.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ oiOff.toNat)
    (hDisjRA : rawOff.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ rawOff.toNat) (hSp : StackRoom s 16)
    (hok : Program.closeSingleLegSide mData oiOff rawOff adlOff rawB isWindDown s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan (mData + oiOff) 8 x ∨ inSpan (mData + rawOff) 8 x ∨ inSpan (mData + adlOff) 8 x)) ∧
    StackStep s s' 16 ∧ (isWindDown = false → s.readU64 (mData + oiOff) = 0 ∧ s'.readU64 (mData + oiOff) = 0 ∧ rawB.toNat ≤ (s.readU64 (mData + rawOff)).toNat ∧
      (s'.readU64 (mData + rawOff)).toNat + rawB.toNat = (s.readU64 (mData + rawOff)).toNat ∧ (s'.readU64 (mData + adlOff)).toNat = deriveAdlNat 0 (s'.readU64 (mData + rawOff)).toNat) := by
  have hNW_O := (hm.off_noWrap hOiFit (by decide)).2.1; have hNW_R := (hm.off_noWrap hRawFit (by decide)).2.1; have hNW_A := (hm.off_noWrap hAdlFit (by decide)).2.1
  have h8 : (8 : UInt64).toNat = 8 := rfl; have hOiF : oiOff.toNat + (8 : UInt64).toNat ≤ MktOff.size.toNat := h8 ▸ hOiFit
  have hRawF : rawOff.toNat + (8 : UInt64).toNat ≤ MktOff.size.toNat := h8 ▸ hRawFit; have hAdlF : adlOff.toNat + (8 : UInt64).toNat ≤ MktOff.size.toNat := h8 ▸ hAdlFit
  unfold Program.closeSingleLegSide at hok; have hok := bind_loadU64_ok (bind_loadU64_ok hok); let oi := s.readU64 (mData + oiOff); let r := s.readU64 (mData + rawOff)
  cases isWindDown
  · simp only [Bool.not_false, ↓reduceIte] at hok; rcases bind_require_ok hok with ⟨hOi0B, hok⟩; have hOi0 : s.readU64 (mData + oiOff) = 0 := beq_iff_eq.mp hOi0B
    rcases bind_pureM_ok (PureM.checkedSub64 _ _) hok with ⟨r', hSub, hok⟩; rcases (checkedSub64_ok_iff _ _ _ _ _ _).mp hSub with ⟨hLe, hR'Eq, _, _⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hStR, hok⟩; rw [storeU64_ok_iff] at hStR; subst s1
    rw [bind_ok_iff] at hok; rcases hok with ⟨adl', s2, hAdl, hStA⟩; rw [storeU64_ok_iff] at hStA; subst s'
    have ⟨hAdlNat, hAdlAcc, hAdlSt⟩ := deriveAdlU64_spec oi r' adl' _ s2 ⟨by simp only [writeU64_stackSp]; exact (hSp.mono (n1 := 8) (by decide)).1, by simp only [writeU64_stackSp]; exact (hSp.mono (n1 := 8) (by decide)).2⟩ hAdl
    have hOut : memEqOutside (s2.writeU64 (mData + adlOff) adl').mem s.mem (MemStackOr (fun x => inSpan (mData + oiOff) 8 x ∨ inSpan (mData + rawOff) 8 x ∨ inSpan (mData + adlOff) 8 x)) := fun x hx => by
      rw [mem_writeU64_outside_span _ _ x _ hNW_A (fun h => hx (Or.inr (Or.inr (Or.inr h)))), hAdlAcc x (fun h => hx (Or.inl h)), mem_writeU64_outside_span _ _ x _ hNW_R (fun h => hx (Or.inr (Or.inr (Or.inl h))))]
    have hOiPost : (s2.writeU64 (mData + adlOff) adl').readU64 (mData + oiOff) = 0 := by
      rw [readU64_eq_of_memEqRange hNW_O (fun x hx => mem_writeU64_outside_span _ _ x _ hNW_A (spanValid_field_disj hm hOiF hAdlF (fSpan_disj (h8 ▸ hDisjOA)) hx)),
          hm.memEqOutside_readU64 hOiF (AccMemUnchanged.to_memStackOr hAdlAcc) (fun _ _ h => h), readU64_eq_of_memEqRange hNW_O (fun x hx => mem_writeU64_outside_span _ _ x _ hNW_R (spanValid_field_disj hm hOiF hRawF (fSpan_disj (h8 ▸ hDisjOR)) hx))]; exact hOi0
    have hRPost : (s2.writeU64 (mData + adlOff) adl').readU64 (mData + rawOff) = r' := by
      rw [readU64_eq_of_memEqRange hNW_R (fun x hx => mem_writeU64_outside_span _ _ x _ hNW_A (spanValid_field_disj hm hRawF hAdlF (fSpan_disj (h8 ▸ hDisjRA)) hx)),
          hm.memEqOutside_readU64 hRawF (AccMemUnchanged.to_memStackOr hAdlAcc) (fun _ _ h => h), SvmState.readU64_writeU64_same]
    have hRNat : (r - rawB).toNat + rawB.toNat = r.toNat := by dsimp only [r]; rw [u64_sub_toNat_noWrap hLe]; omega
    exact ⟨hOut, ⟨by simp only [writeU64_stackSp]; have := hAdlSt.1; simp only [writeU64_stackSp] at this; omega, by simp only [writeU64_stackSp]; exact hAdlSt.2⟩,
      fun _ => ⟨hOi0, hOiPost, hLe, by rw [hRPost, hR'Eq]; exact hRNat, by rw [SvmState.readU64_writeU64_same, hAdlNat, hRPost]; dsimp only [oi]; rw [hOi0]; rfl⟩⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok; rcases bind_pureM_ok (PureM.checkedSub64 _ _) hok with ⟨r', _, hok⟩
    have hRedJp : ∃ oiRed s1, AccMemUnchanged s s1 ∧ StackStep s s1 8 ∧ ((do let oi' ← checkedSub64 oi oiRed; storeU64 mData oiOff oi'; storeU64 mData rawOff r'; storeU64 mData adlOff (← Program.deriveAdlU64 oi' r')) s1 = .ok () s') := by
      split at hok
      · rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hP, hCont⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, hs1⟩; exact ⟨_, s, AccMemUnchanged.refl s, StackStep.refl s 8, hs1 ▸ hCont⟩
      · split at hok
        · rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hP, hCont⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, hs1⟩; exact ⟨_, s, AccMemUnchanged.refl s, StackStep.refl s 8, hs1 ▸ hCont⟩
        · rw [bind_ok_iff] at hok; rcases hok with ⟨oiRed, s1, hRed, hCont⟩; have ⟨_, _, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec rawB oi r oiRed s s1 (hSp.mono (by omega)) hRed; exact ⟨oiRed, s1, hAcc1, hSt1, hCont⟩
    rcases hRedJp with ⟨oiRed, s1, hAcc1, hSt1, hok⟩; have hSp1 := hSt1.room_after hSp; rcases bind_pureM_ok (PureM.checkedSub64 _ _) hok with ⟨oi', _, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hStO, hok⟩; rw [storeU64_ok_iff] at hStO; subst s2; rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hStR, hok⟩; rw [storeU64_ok_iff] at hStR; subst s3
    rw [bind_ok_iff] at hok; rcases hok with ⟨adl', s4, hAdl, hStA⟩; rw [storeU64_ok_iff] at hStA; subst s'
    have ⟨_, hAdlAcc, hAdlSt⟩ := deriveAdlU64_spec oi' r' adl' _ s4 ⟨by simp only [writeU64_stackSp]; exact hSp1.1, by simp only [writeU64_stackSp]; exact hSp1.2⟩ hAdl
    exact ⟨fun x hx => by rw [mem_writeU64_outside_span _ _ x _ hNW_A (fun h => hx (Or.inr (Or.inr (Or.inr h)))), hAdlAcc x (fun h => hx (Or.inl h)), mem_writeU64_outside_span _ _ x _ hNW_R (fun h => hx (Or.inr (Or.inr (Or.inl h)))), mem_writeU64_outside_span _ _ x _ hNW_O (fun h => hx (Or.inr (Or.inl h))), hAcc1 x (fun h => hx (Or.inl h))],
      hSt1.trans ⟨by have := hAdlSt.1; simp only [writeU64_stackSp] at this ⊢; exact this, by have := hAdlSt.2; simp only [writeU64_stackSp] at this ⊢; exact this⟩, fun hF => absurd hF (by decide)⟩

private theorem clearDeadLegW_sub_coarse {dData mData fData slotIdx x : Ptr} (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hW : ClearDeadLegW dData mData fData slotIdx x) :
    inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ SyncLegFootprint fData slotIdx x ∨ FreeLegFootprint fData slotIdx x :=
  let ds {o w : UInt64} (ho : o.toNat + w.toNat ≤ DexOff.size.toNat) (h : inSpan (dData + o) w x) := Or.inl (hd.inSpan_sub ho h)
  let ms {o w : UInt64} (ho : o.toNat + w.toNat ≤ MktOff.size.toNat) (h : inSpan (mData + o) w x) := Or.inr (Or.inl (hm.inSpan_sub ho h))
  hW.elim (fun hS => hS.elim (ds (by decide)) <| fun h => h.elim (ms (by decide)) <| fun h => h.elim (ms (by decide)) <| fun h => h.elim (ms (by decide)) <| fun h => h.elim (ms (by decide)) <| fun h => h.elim (ds (by decide)) <| fun h => h.elim (ds (by decide)) <| fun h => h.elim (ms (by decide)) <| fun h => h.elim (ms (by decide)) <| fun h => h.elim (fun ⟨_, hB⟩ => hB.elim (ds (by decide)) <| fun h => h.elim (ms (by decide)) <| fun h => h.elim (ms (by decide)) (ms (by decide))) (fun hSy => Or.inr (Or.inr (Or.inl hSy))))
    (fun hT => hT.elim (ms (by decide)) <| fun h => h.elim (ms (by decide)) <| fun h => h.elim (ms (by decide)) <| fun h => h.elim (ms (by decide)) <| fun h => h.elim (ms (by decide)) <| fun h => h.elim (ms (by decide)) <| fun h => h.elim (ms (by decide)) <| fun h => h.elim (fun hSy => Or.inr (Or.inr (Or.inl hSy))) (fun hFr => Or.inr (Or.inr (Or.inr hFr))))

private theorem clearDeadLegTailW_disj_mkt {mData fData slotIdx : Ptr} {o w : UInt64} (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (ho : o.toNat + w.toNat ≤ MktOff.size.toNat) (hD : o.toNat + w.toNat ≤ 208 ∨ (256 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 288) ∨ 296 ≤ o.toNat) :
    ∀ x, inSpan (mData + o) w x → ¬ ClearDeadLegTailW mData fData slotIdx x := fun x hx hT =>
  have dj : ∀ {f : UInt64}, (f.toNat = 208 ∨ f.toNat = 216 ∨ f.toNat = 224 ∨ f.toNat = 232 ∨ f.toNat = 240 ∨ f.toNat = 248 ∨ f.toNat = 288) → ({ off := o, size := w } : FieldSpan).disjoint { off := f, size := 8 } = true := fun {f} hf' => by
    apply fSpan_disj; rw [show (8 : UInt64).toNat = 8 from rfl]; rcases hD with h1 | h1 | h1 <;> rcases hf' with h | h | h | h | h | h | h <;> omega
  let m {f : UInt64} (hf' : f.toNat + 8 ≤ MktOff.size.toNat) (hdj : ({ off := o, size := w } : FieldSpan).disjoint { off := f, size := 8 } = true) := spanValid_field_disj hm ho hf' hdj hx
  hT.elim (m (by decide) (dj (Or.inl rfl))) <| fun h => h.elim (m (by decide) (dj (Or.inr (Or.inl rfl)))) <| fun h => h.elim (m (by decide) (dj (Or.inr (Or.inr (Or.inl rfl))))) <| fun h => h.elim (m (by decide) (dj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) <| fun h => h.elim (m (by decide) (dj (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) <| fun h => h.elim (m (by decide) (dj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) <| fun h => h.elim (m (by decide) (dj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) <|
    fun h => h.elim (fun hSy => not_inSpan_of_spansDisjoint hMF (PflMutableFootprint.subset_pfl hf (syncLegFootprint_sub_pflMut hf hIdx hSy)) (hm.inSpan_sub ho hx)) (fun hFr => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx hFr) (hm.inSpan_sub ho hx))

private theorem clearDeadLegW_disj_mkt {dData mData fData slotIdx : Ptr} {o w : UInt64} (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (ho : o.toNat + w.toNat ≤ MktOff.size.toNat)
    (hS : o.toNat + w.toNat ≤ 4 ∨ (6 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 176) ∨ (256 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 272)) : ∀ x, inSpan (mData + o) w x → ¬ ClearDeadLegW dData mData fData slotIdx x := fun x hx hW =>
  have dj : ∀ {f w' : UInt64}, ((f.toNat = 184 ∨ f.toNat = 360 ∨ f.toNat = 440 ∨ f.toNat = 448 ∨ f.toNat = 176 ∨ f.toNat = 192 ∨ f.toNat = 400 ∨ f.toNat = 456) ∧ w'.toNat = 8) ∨ (f.toNat = 4 ∧ w'.toNat = 1) → ({ off := o, size := w } : FieldSpan).disjoint { off := f, size := w' } = true := fun {f w'} hfw => by
    apply fSpan_disj; rcases hfw with ⟨hf', _⟩ | ⟨hf', _⟩; rcases hS with h1 | h1 | h1 <;> rcases hf' with h | h | h | h | h | h | h | h <;> omega; rcases hS with h1 | h1 | h1 <;> omega
  let da {f w' : UInt64} (hf' : f.toNat + w'.toNat ≤ DexOff.size.toNat) := spanValid_disj_other_acct hm hd ho hf' (spansDisjoint_symm hDM) hx
  let mf {f w' : UInt64} (hf' : f.toNat + w'.toNat ≤ MktOff.size.toNat) (hdj : ({ off := o, size := w } : FieldSpan).disjoint { off := f, size := w' } = true) := spanValid_field_disj hm ho hf' hdj hx
  hW.elim (fun hS' => hS'.elim (da (by decide)) <| fun h => h.elim (mf (by decide) (dj (Or.inl ⟨Or.inl rfl, rfl⟩))) <| fun h => h.elim (mf (by decide) (dj (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩))) <| fun h => h.elim (mf (by decide) (dj (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩))) <| fun h => h.elim (mf (by decide) (dj (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩))) <| fun h => h.elim (da (by decide)) <| fun h => h.elim (da (by decide)) <| fun h => h.elim (mf (by decide) (dj (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩))) <| fun h => h.elim (mf (by decide) (dj (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩))) <| fun h => h.elim (fun ⟨_, hB⟩ => hB.elim (da (by decide)) <| fun h => h.elim (mf (by decide) (dj (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), rfl⟩))) <| fun h => h.elim (mf (by decide) (dj (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), rfl⟩))) (mf (by decide) (dj (Or.inr ⟨rfl, rfl⟩)))) (fun hSy => not_inSpan_of_spansDisjoint hMF (PflMutableFootprint.subset_pfl hf (syncLegFootprint_sub_pflMut hf hIdx hSy)) (hm.inSpan_sub ho hx)))
    (clearDeadLegTailW_disj_mkt hm hf hIdx hMF ho (by rcases hS with h1 | h1 | h1; exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inr (Or.inl (by omega))) x hx)

private theorem clearDeadLegW_disj_pfl {dData mData fData slotIdx x : Ptr} (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hInPfl : inSpan fData PflOff.size x) (hSync : ¬ SyncLegFootprint fData slotIdx x) (hFree : ¬ FreeLegFootprint fData slotIdx x) : ¬ ClearDeadLegW dData mData fData slotIdx x := fun hW =>
  (clearDeadLegW_sub_coarse hd hm hW).elim (not_inSpan_of_spansDisjoint hDF hInPfl) fun h => h.elim (not_inSpan_of_spansDisjoint hMF hInPfl) fun h => h.elim hSync hFree

private abbrev opData (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (j : Nat) : Ptr :=
  AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)

private structure Op13Exec (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState) (hCpi : VerifyCpiHandler) where
  h0 : 0 < metas.length
  h1 : 1 < metas.length
  h2 : 2 < metas.length
  hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false
  hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false
  hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false
  hWrt : metaIsWritable metas (metas[0]'h0).key = true ∧ metaIsWritable metas (metas[1]'h1).key = true ∧ metaIsWritable metas (metas[2]'h2).key = true
  dPre : ChainAcct
  mOpPre : ChainAcct
  pOpPre : ChainAcct
  hPre : c.accts (metas[0]'h0).key = some dPre ∧ isLiveDexAcct df.percProgId dPre ∧ DexPtrValid (opData c metas signers 0) ∧ c.accts (metas[1]'h1).key = some mOpPre ∧ isLiveMktAcct df.percProgId mOpPre ∧ acctMktDex mOpPre = (metas[0]'h0).key ∧ MktPtrValid (opData c metas signers 1) ∧ c.accts (metas[2]'h2).key = some pOpPre ∧ isLivePflAcct df.percProgId pOpPre ∧ acctPflDex pOpPre = (metas[0]'h0).key ∧ PflPtrValid (opData c metas signers 2)
  hDisj : spansDisjoint (opData c metas signers 0) DexOff.size (opData c metas signers 1) MktOff.size ∧ spansDisjoint (opData c metas signers 0) DexOff.size (opData c metas signers 2) PflOff.size ∧ spansDisjoint (opData c metas signers 1) MktOff.size (opData c metas signers 2) PflOff.size
  curSlot : UInt64
  slotIdx : UInt64
  sf : UInt64
  sClk : SvmState
  sSet : SvmState
  hSlotLt : slotIdx.toNat < 8
  hClkAcc : AccMemUnchanged (serializeTxWithCpi c metas signers ix df.percProgId hCpi) sClk
  hSpClk : StackRoom sClk 900
  hLegClk : sClk.readU8 (Program.legPtrAt (opData c metas signers 2) slotIdx + LegOff.active) ≠ 0 ∧ readPubkey sClk (Program.legPtrAt (opData c metas signers 2) slotIdx + LegOff.market) = (metas[1]'h1).key ∧ sClk.readU8 (Program.legPtrAt (opData c metas signers 2) slotIdx + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (sClk.readU64 (Program.legPtrAt (opData c metas signers 2) slotIdx + LegOff.rawBasis)).toNat
  hSet : Program.settleAndRefreshLeg (opData c metas signers 0) (opData c metas signers 1) (opData c metas signers 2) slotIdx curSlot true sClk = .ok sf sSet
  hPostOutSet : memEqOutside sPost.mem sSet.mem (MemStackOr (ClearDeadLegTailW (opData c metas signers 1) (opData c metas signers 2) slotIdx))
  hPostOut0 : memEqOutside sPost.mem (serializeTxWithCpi c metas signers ix df.percProgId hCpi).mem (MemStackOr (ClearDeadLegW (opData c metas signers 0) (opData c metas signers 1) (opData c metas signers 2) slotIdx))
  hSlotPost : sPost.readU8 (Program.legPtrAt (opData c metas signers 2) slotIdx + LegOff.active) = 0 ∨ (sPost.readU8 (Program.legPtrAt (opData c metas signers 2) slotIdx + LegOff.side) = SIDE_FLAT ∧ sPost.readU64 (Program.legPtrAt (opData c metas signers 2) slotIdx + LegOff.rawBasis) = 0)
  hActiveCase : sPost.readU8 (opData c metas signers 1 + MktOff.status) = STATUS_ACTIVE →
      let mData := opData c metas signers 1; let lp := Program.legPtrAt (opData c metas signers 2) slotIdx; let isLong := sClk.readU8 (lp + LegOff.side) == SIDE_LONG; let rawB := sClk.readU64 (lp + LegOff.rawBasis)
      sSet.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧ sClk.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧ sPost.readU64 (mData + MktOff.kLong) = sSet.readU64 (mData + MktOff.kLong) ∧ sPost.readU64 (mData + MktOff.kShort) = sSet.readU64 (mData + MktOff.kShort) ∧ svmMktPoolNetInt mData sPost = svmMktPoolNetInt mData sSet ∧ sSet.readU64 (mData + sideOiOff isLong) = 0 ∧ sPost.readU64 (mData + sideOiOff isLong) = 0 ∧
      rawB.toNat ≤ (sSet.readU64 (mData + sideRawOff isLong)).toNat ∧ (sPost.readU64 (mData + sideRawOff isLong)).toNat + rawB.toNat = (sSet.readU64 (mData + sideRawOff isLong)).toNat ∧ (sPost.readU64 (mData + sideAdlOff isLong)).toNat = deriveAdlNat 0 (sPost.readU64 (mData + sideRawOff isLong)).toNat ∧
      sPost.readU64 (mData + sideOiOff (!isLong)) = sSet.readU64 (mData + sideOiOff (!isLong)) ∧ sPost.readU64 (mData + sideRawOff (!isLong)) = sSet.readU64 (mData + sideRawOff (!isLong)) ∧ sPost.readU64 (mData + sideAdlOff (!isLong)) = sSet.readU64 (mData + sideAdlOff (!isLong))

private theorem op13_unpack_tail {dData mData fData slotIdx curSlot sf : Ptr} {st : UInt8} {s0 sClk sSet sFr sPost : SvmState}
    (hmV : MktPtrValid mData) (hfV : PflPtrValid fData) (hSlotLt : slotIdx.toNat < 8) (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size) (hClkAcc : AccMemUnchanged s0 sClk) (hStDef : st = s0.readU8 (mData + MktOff.status))
    (hClkOut : ∀ x, ¬ x.toNat < STACK_MEM_HI.toNat → sClk.mem x = s0.mem x) (hSetOut : memEqOutside sSet.mem sClk.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx true)))
    (hSetStOr : sSet.readU8 (mData + MktOff.status) = sClk.readU8 (mData + MktOff.status) ∨ (sf ≠ 0 ∧ sClk.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧ (sSet.readU64 (mData + MktOff.buffer)).toNat = 0 ∧ sSet.readU8 (mData + MktOff.status) = STATUS_WINDDOWN))
    (hFrAcc : AccMemUnchanged sSet sFr) (hSpFr : StackRoom sFr 256)
    (hAfterFr : (do
      let lp := Program.legPtrAt fData slotIdx; let side := sClk.readU8 (lp + LegOff.side); let rawB := sClk.readU64 (lp + LegOff.rawBasis)
      if side == SIDE_LONG then Program.closeSingleLegSide mData MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawB (st == STATUS_WINDDOWN) else Program.closeSingleLegSide mData MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawB (st == STATUS_WINDDOWN)
      storeU8 lp LegOff.side SIDE_FLAT; storeU64 lp LegOff.rawBasis 0; Program.subU64At mData MktOff.activeLegs 1; Program.syncLegMargins mData fData slotIdx curSlot; Program.freeLegIfEmpty fData slotIdx) sFr = .ok () sPost) :
    let lp := Program.legPtrAt fData slotIdx; let isLong := sClk.readU8 (lp + LegOff.side) == SIDE_LONG; let rawB := sClk.readU64 (lp + LegOff.rawBasis)
    memEqOutside sPost.mem sSet.mem (MemStackOr (ClearDeadLegTailW mData fData slotIdx)) ∧ memEqOutside sPost.mem s0.mem (MemStackOr (ClearDeadLegW dData mData fData slotIdx)) ∧
    (sPost.readU8 (lp + LegOff.active) = 0 ∨ (sPost.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ sPost.readU64 (lp + LegOff.rawBasis) = 0)) ∧
    (sPost.readU8 (mData + MktOff.status) = STATUS_ACTIVE → sSet.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧ sClk.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧
      sPost.readU64 (mData + MktOff.kLong) = sSet.readU64 (mData + MktOff.kLong) ∧ sPost.readU64 (mData + MktOff.kShort) = sSet.readU64 (mData + MktOff.kShort) ∧ svmMktPoolNetInt mData sPost = svmMktPoolNetInt mData sSet ∧ sSet.readU64 (mData + sideOiOff isLong) = 0 ∧ sPost.readU64 (mData + sideOiOff isLong) = 0 ∧
      rawB.toNat ≤ (sSet.readU64 (mData + sideRawOff isLong)).toNat ∧ (sPost.readU64 (mData + sideRawOff isLong)).toNat + rawB.toNat = (sSet.readU64 (mData + sideRawOff isLong)).toNat ∧ (sPost.readU64 (mData + sideAdlOff isLong)).toNat = deriveAdlNat 0 (sPost.readU64 (mData + sideRawOff isLong)).toNat ∧
      sPost.readU64 (mData + sideOiOff (!isLong)) = sSet.readU64 (mData + sideOiOff (!isLong)) ∧ sPost.readU64 (mData + sideRawOff (!isLong)) = sSet.readU64 (mData + sideRawOff (!isLong)) ∧ sPost.readU64 (mData + sideAdlOff (!isLong)) = sSet.readU64 (mData + sideAdlOff (!isLong))) := by
  let lp := Program.legPtrAt fData slotIdx; let side := sClk.readU8 (lp + LegOff.side); let rawB := sClk.readU64 (lp + LegOff.rawBasis); let isLong := (side == SIDE_LONG)
  have hFrMkt64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sFr.readU64 (mData + o) = sSet.readU64 (mData + o) := fun o ho => hmV.memEqOutside_readU64 ho (AccMemUnchanged.to_memStackOr hFrAcc) fun _ _ h => h
  have hClsUnpack : ∃ sBr, Program.closeSingleLegSide mData (sideOiOff isLong) (sideRawOff isLong) (sideAdlOff isLong) rawB (st == STATUS_WINDDOWN) sFr = .ok () sBr ∧
      (do storeU8 lp LegOff.side SIDE_FLAT; storeU64 lp LegOff.rawBasis 0; Program.subU64At mData MktOff.activeLegs 1; Program.syncLegMargins mData fData slotIdx curSlot; Program.freeLegIfEmpty fData slotIdx) sBr = .ok () sPost := by
    by_cases hL : isLong = true
    · rw [ite_eq_left hL, bind_ok_iff] at hAfterFr; rcases hAfterFr with ⟨_, sBr, hC, hT⟩; exact ⟨sBr, by simpa only [isLong, hL, ↓reduceIte, sideOiOff, sideRawOff, sideAdlOff] using hC, hT⟩
    · rw [ite_eq_right hL, bind_ok_iff] at hAfterFr; rcases hAfterFr with ⟨_, sBr, hC, hT⟩; exact ⟨sBr, by simpa only [isLong, hL, Bool.false_eq_true, ↓reduceIte, sideOiOff, sideRawOff, sideAdlOff] using hC, hT⟩
  rcases hClsUnpack with ⟨sBr, hCls, hTail⟩
  obtain ⟨hOut1, hBrSt, hAct⟩ := closeSingleLegSide_spec_op13 mData (sideOiOff isLong) (sideRawOff isLong) (sideAdlOff isLong) rawB (st == STATUS_WINDDOWN) sFr sBr hmV
    (by cases isLong <;> decide) (by cases isLong <;> decide) (by cases isLong <;> decide) (by cases isLong <;> decide) (by cases isLong <;> decide) (by cases isLong <;> decide) (hSpFr.mono (by omega)) hCls
  have hBrOut : memEqOutside sBr.mem sSet.mem (MemStackOr (fun x => inSpan (mData + sideOiOff isLong) 8 x ∨ inSpan (mData + sideRawOff isLong) 8 x ∨ inSpan (mData + sideAdlOff isLong) 8 x)) := fun x hx => (hOut1 x hx).trans (hFrAcc x (fun h => hx (Or.inl h)))
  have hSpBr := hBrSt.room_after (need := 200) (hSpFr.mono (by omega)); have hLpV := legPtrAt_spanValid hfV hSlotLt
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s1a, hStS, hTail⟩; rw [storeU8_ok_iff] at hStS; subst s1a; rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s1b, hStRB, hTail⟩; rw [storeU64_ok_iff] at hStRB; subst s1b
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sAct, hSubAct, hTail⟩; rcases subU64At_step hmV (by decide) hSubAct with ⟨hActOut, hActSp, _⟩; rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sSync, hSync, hFree⟩
  have hSpAct : StackRoom sAct 128 := ⟨by rw [hActSp]; simp only [writeU64_stackSp, writeU8_stackSp]; exact (hSpBr.mono (n1 := 128) (by decide)).1, by rw [hActSp]; simp only [writeU64_stackSp, writeU8_stackSp]; exact (hSpBr.mono (n1 := 128) (by decide)).2⟩
  have hSyncSpec := kernel_syncLegMargins_spec mData fData slotIdx curSlot sAct sSync hfV hSlotLt (hSpAct.mono (by omega)) hSync; have hSyncId := kernel_syncLegMargins_preserves_leg_id mData fData slotIdx curSlot sAct sSync hfV hSlotLt (hSpAct.mono (by omega)) hSync
  have hFreeSpec := kernel_freeLegIfEmpty_spec fData slotIdx sSync sPost hfV hSlotLt hFree; have hFreeSt := kernel_freeLegIfEmpty_state fData slotIdx sSync sPost hfV hSlotLt hFree
  have hPostOutBr : memEqOutside sPost.mem sBr.mem (MemStackOr (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ SyncLegFootprint fData slotIdx x ∨ FreeLegFootprint fData slotIdx x)) := fun x hx => by
    have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h); have hxR : ¬ (inSpan (mData + MktOff.activeLegs) 8 x ∨ SyncLegFootprint fData slotIdx x ∨ FreeLegFootprint fData slotIdx x) := fun h => hx (Or.inr h)
    rw [hFreeSpec.1 x (fun h => hxR (Or.inr (Or.inr h))), hSyncSpec.1 x (by rintro (h | h); exact hxSt h; exact hxR (Or.inr (Or.inl h))), hActOut x (fun h => hxR (Or.inl h)), mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hxR (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) h)))), mem_writeU8_outside _ _ x _ (fun h => hxR (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) h))))]
  have hSideWSub : ∀ {x}, (inSpan (mData + sideOiOff isLong) 8 x ∨ inSpan (mData + sideRawOff isLong) 8 x ∨ inSpan (mData + sideAdlOff isLong) 8 x) → ClearDeadLegTailW mData fData slotIdx x := fun {x} hx => by
    cases hL : isLong <;> rw [hL] at hx
    · exact hx.elim (Or.inr ∘ Or.inl) (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl))
    · exact hx.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl))
  have hPostOutSet : memEqOutside sPost.mem sSet.mem (MemStackOr (ClearDeadLegTailW mData fData slotIdx)) := fun x hx => by
    have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h); have hxT : ¬ ClearDeadLegTailW mData fData slotIdx x := fun h => hx (Or.inr h)
    rw [hPostOutBr x (by rintro (h | h | h | h); exact hxSt h; exact hxT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))); exact hxT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))); exact hxT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))), hBrOut x (by rintro (h | h); exact hxSt h; exact hxT (hSideWSub h))]
  have hPostOut0 : memEqOutside sPost.mem s0.mem (MemStackOr (ClearDeadLegW dData mData fData slotIdx)) := fun x hx => by
    have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h); have hxW : ¬ ClearDeadLegW dData mData fData slotIdx x := fun h => hx (Or.inr h)
    rw [hPostOutSet x (by rintro (h | h); exact hxSt h; exact hxW (Or.inr h)), hSetOut x (by rintro (h | h); exact hxSt h; exact hxW (Or.inl h)), hClkOut x hxSt]
  have hSlotPost : sPost.readU8 (lp + LegOff.active) = 0 ∨ (sPost.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ sPost.readU64 (lp + LegOff.rawBasis) = 0) := by
    have hDisjMS : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.legStride.toNat → ∀ x, inSpan (lp + o) w x → ¬ inSpan (mData + MktOff.activeLegs) 8 x := fun ho x hx hm => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub ho hx)) (hmV.inSpan_sub (by decide) hm)
    have hInSide : inSpan (lp + LegOff.side) 1 (lp + LegOff.side) := ⟨Nat.le_refl _, by have := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩
    have hActOutM : memEqOutside sAct.mem (sBr.writeU8 (lp + LegOff.side) SIDE_FLAT |>.writeU64 (lp + LegOff.rawBasis) 0).mem (MemStackOr (fun x => inSpan (mData + MktOff.activeLegs) 8 x)) := memEqOutside_weaken hActOut fun _ h => Or.inr h
    have hSideAct : sAct.readU8 (lp + LegOff.side) = SIDE_FLAT := by rw [hLpV.memEqOutside_readU8 (off := LegOff.side) (by decide) hActOutM (hDisjMS (by decide) _ hInSide)]; change (sBr.writeU8 (lp + LegOff.side) SIDE_FLAT |>.writeU64 (lp + LegOff.rawBasis) 0).mem (lp + LegOff.side) = SIDE_FLAT; rw [mem_writeU64_outside_span _ _ _ _ (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hInSide)]; exact mem_writeU8_same _ _ _
    have hRbAct : sAct.readU64 (lp + LegOff.rawBasis) = 0 := by rw [hLpV.memEqOutside_readU64 (off := LegOff.rawBasis) (by decide) hActOutM (hDisjMS (by decide))]; exact SvmState.readU64_writeU64_same _ _ _
    rcases hFreeSt with rfl | ⟨_, _, hAct0⟩; exact Or.inr ⟨hSyncId.2.1.trans hSideAct, hSyncId.2.2.2.1.trans hRbAct⟩; exact Or.inl hAct0
  refine ⟨hPostOutSet, hPostOut0, hSlotPost, fun hPostAct => ?_⟩
  have hInStM : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) := ⟨Nat.le_refl _, by have := (hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩
  have hStSet : sSet.readU8 (mData + MktOff.status) = STATUS_ACTIVE := by rw [← hPostAct]; exact (hmV.memEqOutside_readU8 (by decide) hPostOutSet (clearDeadLegTailW_disj_mkt hmV hfV hSlotLt hDisjMF (by decide) (Or.inl (by decide)) (mData + MktOff.status) hInStM)).symm
  have hStClk : sClk.readU8 (mData + MktOff.status) = STATUS_ACTIVE := by
    rcases hSetStOr with hEq | ⟨_, _, _, hWd⟩
    · rw [← hEq, hStSet]
    · rw [hWd] at hStSet; exact absurd hStSet (by decide)
  have hSt0 : st = STATUS_ACTIVE := hStDef.trans ((hClkAcc (mData + MktOff.status) (Nat.not_lt_of_ge (hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).2.2)).symm.trans hStClk)
  have hMPostBr : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true → sPost.readU64 (mData + o) = sBr.readU64 (mData + o) := fun o ho hD => hmV.memEqOutside_readU64 ho hPostOutBr fun x hx hr => by
    rcases hr with h | h | h
    · exact spanValid_field_disj hmV ho (by decide) hD hx h
    · exact not_inSpan_of_spansDisjoint hDisjMF (PflMutableFootprint.subset_pfl hfV (syncLegFootprint_sub_pflMut hfV hSlotLt h)) (hmV.inSpan_sub ho hx)
    · exact not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt h) (hmV.inSpan_sub ho hx)
  have hMPostSet : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → (o.toNat + 8 ≤ 208 ∨ (256 ≤ o.toNat ∧ o.toNat + 8 ≤ 288) ∨ 296 ≤ o.toNat) → sPost.readU64 (mData + o) = sSet.readU64 (mData + o) := fun o ho hD => hmV.memEqOutside_readU64 ho hPostOutSet (clearDeadLegTailW_disj_mkt hmV hfV hSlotLt hDisjMF ho hD)
  obtain ⟨h0a, h0b, hLe, hSub, hAdl⟩ := hAct (by simp [hSt0, STATUS_ACTIVE, STATUS_WINDDOWN]); rw [hFrMkt64 _ (by cases isLong <;> decide)] at h0a hLe hSub
  have hOpp : ∀ {b : Bool}, isLong = b → ∀ (o : UInt64), o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := sideOiOff b, size := 8 } = true → ({ off := o, size := 8 } : FieldSpan).disjoint { off := sideRawOff b, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := sideAdlOff b, size := 8 } = true → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true → sPost.readU64 (mData + o) = sSet.readU64 (mData + o) := fun {b} hb o ho d1 d2 d3 d4 =>
    (hMPostBr o ho d4).trans ((hmV.memEqOutside_readU64 ho (hb ▸ hOut1) fun x hx hr => by rcases hr with h | h | h <;> first | exact spanValid_field_disj hmV ho (by cases b <;> decide) d1 hx h | exact spanValid_field_disj hmV ho (by cases b <;> decide) d2 hx h | exact spanValid_field_disj hmV ho (by cases b <;> decide) d3 hx h).trans (hFrMkt64 o ho))
  have hPoolNetEq : svmMktPoolNetInt mData sPost = svmMktPoolNetInt mData sSet := by unfold svmMktPoolNetInt; rw [hMPostSet MktOff.realizedPool (by decide) (Or.inl (by decide)), hMPostSet MktOff.totalPosPnl (by decide) (Or.inl (by decide)), hMPostSet MktOff.insFronted (by decide) (Or.inr (Or.inr (by decide)))]
  cases hL : isLong
  · have hL' : (sClk.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = false := hL; rw [hL] at h0a h0b hLe hSub hAdl; rw [hL']
    exact ⟨hStSet, hStClk, hMPostSet MktOff.kLong (by decide) (Or.inr (Or.inl (by decide))), hMPostSet MktOff.kShort (by decide) (Or.inr (Or.inl (by decide))), hPoolNetEq, h0a, (hMPostBr _ (by decide) (by decide)).trans h0b, hLe, by rw [hMPostBr _ (by decide) (by decide)]; exact hSub, by rw [hMPostBr _ (by decide) (by decide), hMPostBr _ (by decide) (by decide)]; exact hAdl, hOpp hL _ (by decide) (by decide) (by decide) (by decide) (by decide), hOpp hL _ (by decide) (by decide) (by decide) (by decide) (by decide), hOpp hL _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · have hL' : (sClk.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true := hL; rw [hL] at h0a h0b hLe hSub hAdl; rw [hL']
    exact ⟨hStSet, hStClk, hMPostSet MktOff.kLong (by decide) (Or.inr (Or.inl (by decide))), hMPostSet MktOff.kShort (by decide) (Or.inr (Or.inl (by decide))), hPoolNetEq, h0a, (hMPostBr _ (by decide) (by decide)).trans h0b, hLe, by rw [hMPostBr _ (by decide) (by decide)]; exact hSub, by rw [hMPostBr _ (by decide) (by decide), hMPostBr _ (by decide) (by decide)]; exact hAdl, hOpp hL _ (by decide) (by decide) (by decide) (by decide) (by decide), hOpp hL _ (by decide) (by decide) (by decide) (by decide) (by decide), hOpp hL _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem op13_unpack_svm {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (hOk : Program.handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) : Nonempty (Op13Exec df c metas signers ix sPost hCpi) := by
  let s0 := serializeTxWithCpi c metas signers ix df.percProgId hCpi; let specs := txAccSpecs c metas signers
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB; have hS0Mem : s0.mem = (serializeTx c metas signers ix df.percProgId).mem := serializeTxWithCpi_mem ..
  have hS0Sp : s0.stackSp = STACK_MEM_HI := (serializeTx_resets_runtime c metas signers ix df.percProgId).1; have hStLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold Program.handleClearDeadLeg at hOk; rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨_, _, _, _⟩, _, hParse, hRest⟩; rw [hv.parseIxOnly_valid] at hParse; cases hParse
  rcases bind_require_ok hRest with ⟨hGe3B, hRest⟩; have hSpecsLt64 : specs.length < 2 ^ 64 := by have := hB.1; dsimp only [specs]; rw [txAccSpecs_length]; omega
  have hLenM : 3 ≤ metas.length := by have h3n := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe3B); have : (3 : UInt64).toNat = 3 := rfl; dsimp only [specs] at hSpecsLt64; rw [UInt64.toNat_ofNat_of_lt' hSpecsLt64, txAccSpecs_length] at h3n; omega
  have h0 : 0 < metas.length := (by omega); have h1 : 1 < metas.length := (by omega); have h2 : 2 < metas.length := (by omega)
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, _, hN1, hRest⟩; rw [hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; exact h0)] at hN1; cases hN1
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, _, hN2, hRest⟩; rw [hv.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; exact h1)] at hN2; cases hN2
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRest with ⟨_, hND0, hRest⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRest with ⟨_, hND1, hRest⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRest with ⟨_, hND2, hRest⟩
  have hnd0 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff ..).mp hND0).1
  have hnd1 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h1) ((prog_requireNonDup_ok_iff ..).mp hND1).1
  have hnd2 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h2) ((prog_requireNonDup_ok_iff ..).mp hND2).1
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRest with ⟨_, hW0, hRest⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) hRest with ⟨_, hW1, hRest⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) hRest with ⟨_, hW2, hRest⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW0).1)
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW1).1)
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW2).1)
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRest with ⟨_, hDchk, hRest⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRest with ⟨_, hMchk, hRest⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRest with ⟨_, hPchk, hRest⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, hMDexRaw, hRest⟩; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, hPDexRaw, hRest⟩
  obtain ⟨dPre, hDGet, hLiveD, (hdV : DexPtrValid _), _, _, _⟩ := requireDexAcct_ok hS0Mem hB h0 hnd0 hDchk; obtain ⟨mOpPre, hMGet, hLiveM, hMDex, (hmV : MktPtrValid _), _, _, hMKeyEq⟩ := requireMktAcct_ok hS0Mem hB h0 h1 hnd0 hnd1 hMchk hMDexRaw; obtain ⟨pOpPre, hPGet, hLiveP, hPDex, (hfV : PflPtrValid _), _, _, _⟩ := requirePflAcct_ok hS0Mem hB h0 h2 hnd0 hnd2 hPchk hPDexRaw
  let dData := opData c metas signers 0; let mData := opData c metas signers 1; let fData := opData c metas signers 2
  have hDisjDM := txSlot_disj_data_any df.percProgId hB h0 h1 (by omega) hnd0 hnd1 (by unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; exact Nat.le_refl _) (by unfold Chain.acctOrEmpty; rw [hMGet, hLiveM.2.1]; exact Nat.le_refl _)
  have hDisjDF := txSlot_disj_data_any df.percProgId hB h0 h2 (by omega) hnd0 hnd2 (by unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; exact Nat.le_refl _) (by unfold Chain.acctOrEmpty; rw [hPGet, hLiveP.2.1]; exact Nat.le_refl _)
  have hDisjMF := txSlot_disj_data_any df.percProgId hB h1 h2 (by omega) hnd1 hnd2 (by unfold Chain.acctOrEmpty; rw [hMGet, hLiveM.2.1]; exact Nat.le_refl _) (by unfold Chain.acctOrEmpty; rw [hPGet, hLiveP.2.1]; exact Nat.le_refl _)
  have hRest := bind_loadU8_ok hRest; let st := s0.readU8 (mData + MktOff.status); rcases bind_require_ok hRest with ⟨_, hRest⟩
  have hSpPre : StackRoom s0 1024 := ⟨by rw [hS0Sp]; decide, by rw [hS0Sp]; decide⟩
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨curSlot, sClk, hClk, hRest⟩; rcases getClockSlot_step curSlot s0 sClk (hSpPre.mono (by omega)) hClk with ⟨_, hClkAcc, hStepClk⟩
  have hSpClk := hStepClk.room_after (need := 900) (hSpPre.mono (by omega)); have hClkOut : ∀ x, ¬ x.toNat < STACK_MEM_HI.toNat → sClk.mem x = s0.mem x := fun x hx => hClkAcc x (by omega)
  have hRest := bind_loadU64_ok hRest; rw [bind_ok_iff] at hRest; rcases hRest with ⟨slotIdx, sF, hFind, hRest⟩
  have hsF : sF = sClk := findLegLoop_pure fData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk slotIdx sF hFind; rw [hsF] at hFind hRest
  rcases bind_require_ok hRest with ⟨hSlotLtB, hRest⟩; have hSlotLt : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  have hLegActClk := (findLegLoop_found fData (sClk.readU64 (mData + MktOff.marketId)) 0 slotIdx sClk sClk hFind hSlotLt).2.1
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, hLegMktRaw, hRest⟩
  have hLegMktClk : readPubkey sClk (Program.legPtrAt fData slotIdx + LegOff.market) = (metas[1]'h1).key := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sClk sClk).mp hLegMktRaw).1; have hIm := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have hP8 : (accPtr ACC_MEM_LO specs 1 + 8).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; have := hIm.2.1; dsimp only [specs]; omega)
    have hKClk : readPubkey sClk (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) = readPubkey s0 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) := readPubkey_eq_of_memEqRange (by unfold AccountView.keyPtr; rw [hP8]; have := hIm.2.1; dsimp only [specs]; omega) fun x hx => hClkAcc x (by unfold AccountView.keyPtr inSpan at hx; rw [hP8] at hx; have := hIm.1; dsimp only [specs] at hx ⊢; omega)
    rw [← hEq, hKClk]; exact hMKeyEq
  have hRest := bind_loadU8_ok hRest; have hRest := bind_loadU64_ok hRest; rcases bind_require_ok hRest with ⟨hSideRawB, hRest⟩
  have hSideNeF := bne_iff_ne.mp (Bool.and_eq_true_iff.mp hSideRawB).1; have hRawPos := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hSideRawB).2)
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨sf, sSet, hSet, hRest⟩
  rcases kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf true sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF (hSpClk.mono (by omega)) hSet with ⟨hSetOut, hSetSt, _, _, _, _, _, _, _, _, hSetStOr, _⟩
  obtain ⟨sFr, hFrAcc, hSpFr, hAfterFr⟩ := checkFreshIfPos_accUnchanged (hSetSt.room_after (hSpClk.mono (by omega))) hRest
  obtain ⟨hPostOutSet, hPostOut0, hSlotPost, hActiveCase⟩ := op13_unpack_tail hmV hfV hSlotLt hDisjMF hClkAcc rfl hClkOut hSetOut hSetStOr hFrAcc hSpFr (by simpa only [dData, mData, fData, st, s0] using hAfterFr)
  exact ⟨⟨h0, h1, h2, hnd0, hnd1, hnd2, ⟨hWrt0, hWrt1, hWrt2⟩, dPre, mOpPre, pOpPre, ⟨hDGet, hLiveD, hdV, hMGet, hLiveM, hMDex, hmV, hPGet, hLiveP, hPDex, hfV⟩,
    ⟨hDisjDM, hDisjDF, hDisjMF⟩, curSlot, slotIdx, sf, sClk, sSet, hSlotLt, hClkAcc, hSpClk, ⟨hLegActClk, hLegMktClk, hSideNeF, hRawPos⟩, hSet, hPostOutSet, hPostOut0, hSlotPost, hActiveCase⟩⟩

private theorem leg_slot_off_eq {fData : Ptr} (hf : PflPtrValid fData) {slotIdx : Nat} (hi : slotIdx < 8) {o : UInt64} (ho : o.toNat < 104) :
    Program.legPtrAt fData (UInt64.ofNat slotIdx) + o = fData + UInt64.ofNat (legOffNat slotIdx + o.toNat) := by
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl; have hf2 : fData.toNat + 976 < 2 ^ 64 := by have := hf.2; have : PflOff.size.toNat = 976 := rfl; omega
  have hLpE : (Program.legPtrAt fData (UInt64.ofNat slotIdx)).toNat = fData.toNat + 144 + slotIdx * 104 := by have h := legPtrAt_toNat hf (ofNat_lt8 hi); rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
  apply UInt64.toNat_inj.mp; rw [u64_add_toNat_noWrap (by omega), hLpE, u64_add_ofNat_toNat_noWrap (by unfold legOffNat; rw [hHdrP, hStrP]; omega)]; unfold legOffNat; rw [hHdrP, hStrP]; omega

private theorem svm_leg_reads_pre {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLive : isLivePflAcct df.percProgId p)
    {s : SvmState} (hAgree : ∀ x, inSpan (opData c metas signers j) PflOff.size x → s.mem x = (serializeTx c metas signers ix df.percProgId).mem x) {slotIdx : Nat} (hi : slotIdx < 8) :
    let lp := Program.legPtrAt (opData c metas signers j) (UInt64.ofNat slotIdx)
    s.readU8 (lp + LegOff.active) = acctLegActive p slotIdx ∧ s.readU8 (lp + LegOff.side) = acctLegSide p slotIdx ∧ readPubkey s (lp + LegOff.market) = acctLegMarket p slotIdx ∧ s.readU64 (lp + LegOff.rawBasis) = acctLegRawBasis p slotIdx ∧ s.readU64 (lp + LegOff.entryK) = acctLegEntryK p slotIdx := by
  let fData := opData c metas signers j; have hf := txSlot_spanValid df.percProgId hB hj hnd hGet (sz := PflOff.size) hLive.2.1; have hSzP := hLive.2.1; have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl; have hSzP' : PflOff.size.toNat = 976 := rfl
  have hMod : ∀ n, n < 976 → (UInt64.ofNat n).toNat = n := fun n hn => by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hf2 : fData.toNat + 976 < 2 ^ 64 := by have := hf.2; rw [hSzP'] at this; exact this
  have hAgrOff : ∀ (off : Nat) (w : UInt64), off + w.toNat ≤ 976 → 0 < w.toNat → ∀ x, inSpan (fData + UInt64.ofNat off) w x → s.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun off w hFit _ x hx => hAgree x (hf.inSpan_sub (off := UInt64.ofNat off) (w := w) (by rw [hMod off (by omega), hSzP']; exact hFit) hx)
  have hRd8 : ∀ o : UInt64, o.toNat < 104 → s.readU8 (Program.legPtrAt fData (UInt64.ofNat slotIdx) + o) = byteArrayRead p.data (legOffNat slotIdx + o.toNat) := fun o ho => by
    have hFit : legOffNat slotIdx + o.toNat < 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [leg_slot_off_eq hf hi ho]; change s.mem _ = _; rw [hAgrOff _ 1 (by rw [show (1 : UInt64).toNat = 1 from rfl]; omega) (by decide) _ ⟨Nat.le_refl _, by rw [u64_add_ofNat_toNat_noWrap (by omega), show (1 : UInt64).toNat = 1 from rfl]; omega⟩]
    have hS := serializeTx_slot_readU8_at c metas signers ix df.percProgId hB hj hnd hGet (UInt64.ofNat (legOffNat slotIdx + o.toNat)) (by rw [hSzP, hMod _ hFit]; exact hFit); rwa [hMod _ hFit] at hS
  have hRd64 : ∀ o : UInt64, o.toNat + 8 ≤ 104 → s.readU64 (Program.legPtrAt fData (UInt64.ofNat slotIdx) + o) = byteArrayReadU64 p.data (legOffNat slotIdx + o.toNat) := fun o ho => by
    have hFit : legOffNat slotIdx + o.toNat + 8 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [leg_slot_off_eq hf hi (by omega), readU64_eq_of_memEqRange (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) (hAgrOff _ 8 (by change _ + 8 ≤ 976; omega) (by decide))]
    have hS := serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hj hnd hGet (UInt64.ofNat (legOffNat slotIdx + o.toNat)) (by rw [hSzP, hMod _ (by omega)]; exact hFit); rwa [hMod _ (by omega)] at hS
  have hRdPk : readPubkey s (Program.legPtrAt fData (UInt64.ofNat slotIdx) + LegOff.market) = acctLegMarket p slotIdx := by
    have hMO : LegOff.market.toNat = 16 := rfl; have hFit : legOffNat slotIdx + LegOff.market.toNat + 32 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP, hMO]; omega
    rw [leg_slot_off_eq hf hi (by decide), readPubkey_eq_of_memEqRange (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) (hAgrOff _ 32 (by change _ + 32 ≤ 976; omega) (by decide))]
    have hS := serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hj hnd hGet (UInt64.ofNat (legOffNat slotIdx + LegOff.market.toNat)) (by rw [hSzP, hMod _ (by omega)]; exact hFit); rwa [hMod _ (by omega)] at hS
  exact ⟨by unfold acctLegActive; rw [show LegOff.active.toNat = 0 from rfl, hRd8 LegOff.active (by decide)]; rfl, by unfold acctLegSide; rw [show LegOff.side.toNat = 1 from rfl, hRd8 LegOff.side (by decide)]; rfl, hRdPk, hRd64 LegOff.rawBasis (by decide), hRd64 LegOff.entryK (by decide)⟩

/-- **Uniform P&L-Solvency Preservation (`op13_clearDeadLeg_preserves_pnlSolvent`)**:
    Compiled `Program.handleClearDeadLeg` (`Op 13`) preserves both `ChainMktPnlSolventInv`
    and `ChainMktLegCoherent` for every live market `mktKey` of deployment `df`. -/
theorem op13_clearDeadLeg_preserves_pnlSolvent {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {mktKey : Pubkey} {pflKeys : List Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys) (hCoh : ChainMktLegCoherent df c mktKey) (hNoSat : ChainMktNoSatLoss df c mktKey) :
    ∃ pflKeys', ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧ ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  obtain ⟨ex⟩ := op13_unpack_svm hB hOk; obtain ⟨hWrt0, hWrt1, hWrt2⟩ := ex.hWrt; obtain ⟨hDGet, hLiveD, hdV, hMGet, hLiveM, hMDex, hmV, hPGet, hLiveP, hPDex, hfV⟩ := ex.hPre
  obtain ⟨hDisjDM, hDisjDF, hDisjMF⟩ := ex.hDisj; obtain ⟨hLegActClk, hLegMktClk, hSideNeF, hRawPos⟩ := ex.hLegClk; let s0 := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  let dData := opData c metas signers 0; let mData := opData c metas signers 1; let fData := opData c metas signers 2
  let dKey := (metas[0]'ex.h0).key; let mOpKey := (metas[1]'ex.h1).key; let pOpKey := (metas[2]'ex.h2).key; let c' := commitTx c metas signers sPost
  have hSzM : ex.mOpPre.data.size = 464 := by rw [hLiveM.2.1]; decide
  have hSzP : ex.pOpPre.data.size = 976 := by rw [hLiveP.2.1]; decide
  have hS0Mem : s0.mem = (serializeTx c metas signers ix df.percProgId).mem := serializeTxWithCpi_mem ..; have hStLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hPostOutAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan dData DexOff.size x → ¬ inSpan mData MktOff.size x → ¬ inSpan fData PflOff.size x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx hD hM hP => by
    rw [← hS0Mem]; exact ex.hPostOut0 x (by rintro (h | hW); omega; rcases clearDeadLegW_sub_coarse hdV hmV hW with h | h | h | h; exact hD h; exact hM h; exact hP (PflMutableFootprint.subset_pfl hfV (syncLegFootprint_sub_pflMut hfV ex.hSlotLt h)); exact hP (legPtrAt_inSpan_pfl hfV ex.hSlotLt h))
  have hNotWrt : ∀ {j : Nat} (hj : j < metas.length) (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {x : UInt64}, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun {j} hj hNDj {x} hx => by
    have hIJ := serializeTx_slot_info c metas signers ix df.percProgId hB hj hNDj; have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h80 : ABI.accDataLenOffset.toNat = 80 := rfl; have h40' : (40 : UInt64).toNat = 40 := rfl; have h80' : (80 : UInt64).toNat = 80 := rfl
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by rcases hx with h | h <;> (have h1 := h.1; rw [u64_add_toNat_noWrap (by have := hIJ.2.1; omega)] at h1; omega)
    exact hPostOutAcc x hxLo (by rw [← u64_add_0 dData]; exact inSlotOwnerDataLen_disj_data_span c metas signers ix hB ex.h0 hj ex.hnd0 hNDj 0 DexOff.size (by unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; exact Nat.le_refl _) hx)
      (by rw [← u64_add_0 mData]; exact inSlotOwnerDataLen_disj_data_span c metas signers ix hB ex.h1 hj ex.hnd1 hNDj 0 MktOff.size (by unfold Chain.acctOrEmpty; rw [hMGet, hLiveM.2.1]; exact Nat.le_refl _) hx)
      (by rw [← u64_add_0 fData]; exact inSlotOwnerDataLen_disj_data_span c metas signers ix hB ex.h2 hj ex.hnd2 hNDj 0 PflOff.size (by unfold Chain.acctOrEmpty; rw [hPGet, hLiveP.2.1]; exact Nat.le_refl _) hx)
  have ⟨hCleanKeep, hCleanPre⟩ := commitTx_clean_accts_of_mem_outside (df := df) (sPost := sPost) hB (fun k => k = dKey ∨ k = mOpKey ∨ k = pOpKey) fun j hj hNDK hnd x hx => by
    have hne0 : j ≠ 0 := fun e => hNDK (Or.inl (by subst e; rfl)); have hne1 : j ≠ 1 := fun e => hNDK (Or.inr (Or.inl (by subst e; rfl))); have hne2 : j ≠ 2 := fun e => hNDK (Or.inr (Or.inr (by subst e; rfl)))
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd; have h40n : (40 : UInt64).toNat = 40 := rfl; have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 := u64_add_toNat_noWrap (by have := hI.2.1; omega)
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
    have hDisjK : ∀ {idx} (hidx : idx < metas.length) (hne : idx ≠ j) (hndIdx : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false) {len : UInt64}, len.toNat ≤ (c.acctOrEmpty (metas[idx]'hidx).key).data.size → ¬ inSpan (opData c metas signers idx) len x := fun {idx} hidx hne hndIdx {len} hfit hIn => by
      have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hidx hndIdx; have hDI := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hII.2.1; omega); have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hAO : ABI.accDataOffset.toNat = 88 := rfl
      have hX1 := hIn.1; have hX2 := hIn.2; dsimp only [opData] at hX1 hX2; unfold inSpanNat at hx; rw [hP40] at hx; exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hidx hj hne hndIdx hnd (x := x) (by unfold inSlotFull inSpanNat; omega) (by unfold inSlotFull inSpanNat; omega)
    exact hPostOutAcc x hxLo (hDisjK ex.h0 hne0.symm ex.hnd0 (by unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; exact Nat.le_refl _)) (hDisjK ex.h1 hne1.symm ex.hnd1 (by unfold Chain.acctOrEmpty; rw [hMGet, hLiveM.2.1]; exact Nat.le_refl _)) (hDisjK ex.h2 hne2.symm ex.hnd2 (by unfold Chain.acctOrEmpty; rw [hPGet, hLiveP.2.1]; exact Nat.le_refl _))
  obtain ⟨dPost, hD', _, hDSz', _, _, _, _, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost dKey ex.dPre hB hDGet 0 ex.h0 rfl ex.hnd0 hWrt0 (fun x hx => hNotWrt ex.h0 ex.hnd0 (Or.inl hx)) (fun x hx => hNotWrt ex.h0 ex.hnd0 (Or.inr hx))
  obtain ⟨mOpPost, hM', hMOwn', hMSz', _, hMByte', _, hMU32', hMU64', hMPk'⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost mOpKey ex.mOpPre hB hMGet 1 ex.h1 rfl ex.hnd1 hWrt1 (fun x hx => hNotWrt ex.h1 ex.hnd1 (Or.inl hx)) (fun x hx => hNotWrt ex.h1 ex.hnd1 (Or.inr hx))
  obtain ⟨pOpPost, hP', hPOwn', hPSz', _, hPByte', _, hPU32', hPU64', hPPk'⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost pOpKey ex.pOpPre hB hPGet 2 ex.h2 rfl ex.hnd2 hWrt2 (fun x hx => hNotWrt ex.h2 ex.hnd2 (Or.inl hx)) (fun x hx => hNotWrt ex.h2 ex.hnd2 (Or.inr hx))
  have hPostOut0M : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ MktOff.size.toNat → (o.toNat + w.toNat ≤ 4 ∨ (6 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 176) ∨ (256 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 272)) → ∀ x, inSpan (mData + o) w x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x :=
    fun ho hS x hx => by rw [← hS0Mem]; exact ex.hPostOut0 x (by rintro (h | hW); exact absurd h (by have := hmV.1; have := (hmV.inSpan_sub ho hx).1; omega); exact clearDeadLegW_disj_mkt hdV hmV hfV ex.hSlotLt hDisjDM hDisjMF ho hS x hx hW)
  have hPostOut0P : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.size.toNat → (o.toNat + w.toNat ≤ 16 ∨ (24 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 88)) → ∀ x, inSpan (fData + o) w x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun {o w} ho hImm x hx => by
    have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hSzP976 : PflOff.size.toNat = 976 := rfl; have hHdr : o.toNat + w.toNat ≤ PflOff.headerSize.toNat := by rw [hHdrP]; rcases hImm with h | h <;> omega
    have hfV' : PflPtrValid fData := hfV; have hHdrV : SpanValid fData PflOff.headerSize := ⟨hfV'.1, by have := hfV'.2; omega⟩
    have hDj : ∀ {f : UInt64}, (f.toNat = 16 ∨ f.toNat = 88 ∨ f.toNat = 96 ∨ f.toNat = 104) → ({ off := o, size := w } : FieldSpan).disjoint { off := f, size := 8 } = true := fun {f} hf' => by apply fSpan_disj; rw [show (8 : UInt64).toNat = 8 from rfl]; rcases hImm with h1 | h1 <;> rcases hf' with h | h | h | h <;> omega
    rw [← hS0Mem]; apply ex.hPostOut0 x; rintro (h | hW); exact absurd h (by have := hfV.1; have := (hfV.inSpan_sub ho hx).1; omega)
    refine clearDeadLegW_disj_pfl hdV hmV hDisjDF hDisjMF (hfV.inSpan_sub ho hx) ?_ (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV ex.hSlotLt) h (hHdrV.inSpan_sub hHdr hx)) hW
    rintro (h | h | h | h | h); exact spanValid_field_disj hfV ho (by decide) (hDj (Or.inr (Or.inl rfl))) hx h; exact spanValid_field_disj hfV ho (by decide) (hDj (Or.inl rfl)) hx h; exact spanValid_field_disj hfV ho (by decide) (hDj (Or.inr (Or.inr (Or.inl rfl)))) hx h; exact spanValid_field_disj hfV ho (by decide) (hDj (Or.inr (Or.inr (Or.inr rfl)))) hx h; exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV ex.hSlotLt) h (hHdrV.inSpan_sub hHdr hx)
  have hLiveM' : isLiveMktAcct df.percProgId mOpPost := ⟨hMOwn'.trans hLiveM.1, hMSz'.trans hLiveM.2.1, by unfold acctMagic; rw [hMU32' 0 (by rw [hSzM]; decide)]; exact (readU32_eq_of_memEqRange (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (hPostOut0M (by decide) (Or.inl (by decide)))).trans ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB ex.h1 ex.hnd1 hMGet 0 (by rw [hSzM]; decide)).trans hLiveM.2.2)⟩
  have hMDex' : acctMktDex mOpPost = dKey := by unfold acctMktDex; rw [hMPk' MktOff.dex.toNat (by rw [hSzM]; decide), UInt64.ofNat_toNat]; exact (readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 (hPostOut0M (by decide) (Or.inr (Or.inl (by decide))))).trans ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB ex.h1 ex.hnd1 hMGet MktOff.dex (by rw [hSzM]; decide)).trans hMDex)
  have hLiveP' : isLivePflAcct df.percProgId pOpPost := ⟨hPOwn'.trans hLiveP.1, hPSz'.trans hLiveP.2.1, by unfold acctMagic; rw [hPU32' 0 (by rw [hSzP]; decide)]; exact (readU32_eq_of_memEqRange (hfV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (hPostOut0P (by decide) (Or.inl (by decide)))).trans ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB ex.h2 ex.hnd2 hPGet 0 (by rw [hSzP]; decide)).trans hLiveP.2.2)⟩
  have hPDex' : acctPflDex pOpPost = dKey := by unfold acctPflDex; rw [hPPk' PflOff.dex.toNat (by rw [hSzP]; decide), UInt64.ofNat_toNat]; exact (readPubkey_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 (hPostOut0P (by decide) (Or.inr (by decide)))).trans ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB ex.h2 ex.hnd2 hPGet PflOff.dex (by rw [hSzP]; decide)).trans hPDex)
  have hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys := fun pKey p hP hLP hDP => by
    by_cases hP2 : pKey = pOpKey; · subst hP2; rw [hP'] at hP; cases hP; exact hInv.2.1 pOpKey ex.pOpPre hPGet hLiveP (hPDex.trans (hPDex'.symm.trans hDP))
    by_cases hD2 : pKey = dKey; · subst hD2; rw [hD'] at hP; cases hP; have h1 := hLP.2.1; have h2 := hDSz'.trans hLiveD.2.1; rw [show PflOff.size.toNat = 976 from rfl] at h1; rw [show DexOff.size.toNat = 136 from rfl] at h2; omega
    by_cases hM2 : pKey = mOpKey; · subst hM2; rw [hM'] at hP; cases hP; have h1 := hLP.2.1; have h2 := hMSz'.trans hLiveM.2.1; rw [show PflOff.size.toNat = 976 from rfl] at h1; rw [show MktOff.size.toNat = 464 from rfl] at h2; omega
    · exact hInv.2.1 pKey p (hCleanPre pKey p (by rintro (rfl | rfl | rfl) <;> contradiction) hP (by rw [hLP.2.1]; decide)) hLP hDP
  have hAgreeP0 : ∀ x, inSpan fData PflOff.size x → s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun _ _ => hS0Mem ▸ rfl
  have hLegPostSvm : ∀ {j : Nat} (hj : j < 8), let lpJ := Program.legPtrAt fData (UInt64.ofNat j)
      acctLegActive pOpPost j = sPost.readU8 (lpJ + LegOff.active) ∧ acctLegSide pOpPost j = sPost.readU8 (lpJ + LegOff.side) ∧ acctLegMarket pOpPost j = readPubkey sPost (lpJ + LegOff.market) ∧ acctLegRawBasis pOpPost j = sPost.readU64 (lpJ + LegOff.rawBasis) ∧ acctLegEntryK pOpPost j = sPost.readU64 (lpJ + LegOff.entryK) := fun {j} hj => by
    have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
    exact ⟨by unfold acctLegActive; rw [hPByte' _ (by unfold legOffNat; change _ + 0 < _; rw [hSzP, hHdrP, hStrP]; omega), leg_slot_off_eq hfV hj (by decide)]; rfl, by unfold acctLegSide; rw [hPByte' _ (by unfold legOffNat; change _ + 1 < _; rw [hSzP, hHdrP, hStrP]; omega), leg_slot_off_eq hfV hj (by decide)]; rfl,
      by unfold acctLegMarket; rw [hPPk' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP, show LegOff.market.toNat = 16 from rfl]; omega), leg_slot_off_eq hfV hj (by decide)], by unfold acctLegRawBasis; rw [hPU64' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 48 + 8 ≤ _; omega), leg_slot_off_eq hfV hj (by decide)],
      by unfold acctLegEntryK; rw [hPU64' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 56 + 8 ≤ _; omega), leg_slot_off_eq hfV hj (by decide)]⟩
  have hOtherSlot5 : ∀ {st : SvmState} (_ : memEqOutside sPost.mem st.mem (MemStackOr (ClearDeadLegW dData mData fData ex.slotIdx))) {j : Nat} (hj : j < 8) (_ : j ≠ ex.slotIdx.toNat),
      let lpJ := Program.legPtrAt fData (UInt64.ofNat j); sPost.readU8 (lpJ + LegOff.active) = st.readU8 (lpJ + LegOff.active) ∧ sPost.readU8 (lpJ + LegOff.side) = st.readU8 (lpJ + LegOff.side) ∧ readPubkey sPost (lpJ + LegOff.market) = readPubkey st (lpJ + LegOff.market) ∧ sPost.readU64 (lpJ + LegOff.rawBasis) = st.readU64 (lpJ + LegOff.rawBasis) ∧ sPost.readU64 (lpJ + LegOff.entryK) = st.readU64 (lpJ + LegOff.entryK) :=
    fun {st} hMem {j} hj hne => by
      have hjU := ofNat_lt8 hj; have hNeU : UInt64.ofNat j ≠ ex.slotIdx := fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hSzP976 : PflOff.size.toNat = 976 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
      have hfV' : PflPtrValid fData := hfV; have hHdrV : SpanValid fData PflOff.headerSize := ⟨hfV'.1, by have := hfV'.2; omega⟩; have hLpJ := legPtrAt_spanValid hfV hjU; have hLp2 : (Program.legPtrAt fData (UInt64.ofNat j)).toNat + 104 < 2 ^ 64 := by have := hLpJ.2; rwa [hStr] at this
      have hO : ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x → sPost.mem x = st.mem x := fun x hx => by
        apply hMem x; rintro (h | hW); · exact False.elim (by have := hfV.1; have := (legPtrAt_inSpan_pfl hfV hjU hx).1; omega)
        · refine clearDeadLegW_disj_pfl hdV hmV hDisjDF hDisjMF (legPtrAt_inSpan_pfl hfV hjU hx) ?_ (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfV hjU ex.hSlotLt hNeU) h hx) hW
          exact fun h => h.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hjU) hx (hHdrV.inSpan_sub (by decide) h)) <| fun h => h.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hjU) hx (hHdrV.inSpan_sub (by decide) h)) <| fun h => h.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hjU) hx (hHdrV.inSpan_sub (by decide) h)) <| fun h => h.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hjU) hx (hHdrV.inSpan_sub (by decide) h)) (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfV hjU ex.hSlotLt hNeU) h hx)
      have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun o ho => hLpJ.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1]; omega⟩
      exact ⟨hO _ (hIn1 LegOff.active (by decide)), hO _ (hIn1 LegOff.side (by decide)), readPubkey_eq_of_memEqRange (hLpJ.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1 (fun _ hx => hO _ (hLpJ.inSpan_sub (by decide) hx)), readU64_eq_of_memEqRange (hLpJ.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 (fun _ hx => hO _ (hLpJ.inSpan_sub (by decide) hx)), readU64_eq_of_memEqRange (hLpJ.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 (fun _ hx => hO _ (hLpJ.inSpan_sub (by decide) hx))⟩
  have hOtherSlotPost : ∀ j < 8, j ≠ ex.slotIdx.toNat → acctLegActive pOpPost j = acctLegActive ex.pOpPre j ∧ acctLegSide pOpPost j = acctLegSide ex.pOpPre j ∧ acctLegMarket pOpPost j = acctLegMarket ex.pOpPre j ∧ acctLegRawBasis pOpPost j = acctLegRawBasis ex.pOpPre j ∧ acctLegEntryK pOpPost j = acctLegEntryK ex.pOpPre j := fun j hj hne => by
    obtain ⟨pa1, ps1, pm1, pr1, pe1⟩ := hLegPostSvm hj; obtain ⟨sa, ss, sm, sr, se⟩ := hOtherSlot5 ex.hPostOut0 hj hne; obtain ⟨pa0, ps0, pm0, pr0, pe0⟩ := svm_leg_reads_pre hB ex.h2 ex.hnd2 hPGet hLiveP hAgreeP0 hj; exact ⟨pa1.trans (sa.trans pa0), ps1.trans (ss.trans ps0), pm1.trans (sm.trans pm0), pr1.trans (sr.trans pr0), pe1.trans (se.trans pe0)⟩
  have hSlotPostAcct : acctLegActive pOpPost ex.slotIdx.toNat = 0 ∨ (acctLegSide pOpPost ex.slotIdx.toNat = SIDE_FLAT ∧ acctLegRawBasis pOpPost ex.slotIdx.toNat = 0) := by
    obtain ⟨hA, hS, _, hR, _⟩ := hLegPostSvm ex.hSlotLt; rw [UInt64.ofNat_toNat] at hA hS hR; rcases ex.hSlotPost with h0 | ⟨hSs, hRs⟩; exact Or.inl (hA.trans h0); exact Or.inr ⟨hS.trans hSs, hR.trans hRs⟩
  have hCoh' : ChainMktLegCoherent df c' mktKey := fun pKey p i hP hLP hDP hi hAct hMkt => by
    by_cases hP2 : pKey = pOpKey
    · subst hP2; rw [hP'] at hP; cases hP; by_cases his : i = ex.slotIdx.toNat
      · subst his; rcases hSlotPostAcct with h0 | ⟨hS, hR⟩; exact absurd h0 hAct; exact Or.inl ⟨hS, hR⟩
      · obtain ⟨hA, hS, hM, hR, _⟩ := hOtherSlotPost i hi his; rw [hS, hR]; exact hCoh pOpKey ex.pOpPre i hPGet hLiveP (hPDex.trans (hPDex'.symm.trans hDP)) hi (by rwa [← hA]) (by rwa [← hM])
    by_cases hD2 : pKey = dKey; · subst hD2; rw [hD'] at hP; cases hP; have h1 := hLP.2.1; have h2 := hDSz'.trans hLiveD.2.1; rw [show PflOff.size.toNat = 976 from rfl] at h1; rw [show DexOff.size.toNat = 136 from rfl] at h2; omega
    by_cases hM2 : pKey = mOpKey; · subst hM2; rw [hM'] at hP; cases hP; have h1 := hLP.2.1; have h2 := hMSz'.trans hLiveM.2.1; rw [show PflOff.size.toNat = 976 from rfl] at h1; rw [show MktOff.size.toNat = 464 from rfl] at h2; omega
    · exact hCoh pKey p i (hCleanPre pKey p (by rintro (rfl | rfl | rfl) <;> contradiction) hP (by rw [hLP.2.1]; decide)) hLP hDP hi hAct hMkt
  have hNonPflFrame : ∀ k (_ : k = dKey ∨ k = mOpKey ∨ (k = pOpKey ∧ dKey ≠ df.dexKey)), ∀ m' sd i, legSideRawBasis df c' m' sd k i = legSideRawBasis df c m' sd k i ∧ legSideEntryK df c' m' sd k i = legSideEntryK df c m' sd k i := fun k hNC m' sd i => by
    have hz : ∀ {a a'} (_ : c.accts k = some a) (_ : c'.accts k = some a'), isLiveDexPflBool df a = false → isLiveDexPflBool df a' = false → legSideRawBasis df c' m' sd k i = legSideRawBasis df c m' sd k i ∧ legSideEntryK df c' m' sd k i = legSideEntryK df c m' sd k i :=
      fun hPre hPost hF1 hF2 => by unfold legSideRawBasis legSideEntryK; rw [hPre, hPost]; dsimp only; rw [hF1, hF2]; simp
    rcases hNC with rfl | rfl | ⟨rfl, hDexNe⟩
    · exact hz hDGet hD' (Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; rw [hLiveD.2.1] at this; revert this; decide) (Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; rw [hDSz', hLiveD.2.1] at this; revert this; decide)
    · exact hz hMGet hM' (Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; rw [hLiveM.2.1] at this; revert this; decide) (Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; rw [hLiveM'.2.1] at this; revert this; decide)
    · exact hz hPGet hP' (Bool.eq_false_iff.mpr fun h => hDexNe (hPDex.symm.trans (isLiveDexPflBool_eq_true_iff.mp h).2)) (Bool.eq_false_iff.mpr fun h => hDexNe (hPDex'.symm.trans (isLiveDexPflBool_eq_true_iff.mp h).2))
  have hCleanPflLegs : ∀ k, k ≠ dKey → k ≠ mOpKey → k ≠ pOpKey → ∀ m' sd i, legSideRawBasis df c' m' sd k i = legSideRawBasis df c m' sd k i ∧ legSideEntryK df c' m' sd k i = legSideEntryK df c m' sd k i := fun k hkD hkM hkP m' sd i => by
    have hNC : ¬ (k = dKey ∨ k = mOpKey ∨ k = pOpKey) := by rintro (rfl | rfl | rfl) <;> contradiction
    cases hPre : c.accts k with
    | some a => unfold legSideRawBasis legSideEntryK; rw [hPre, hCleanKeep k a hNC hPre]; exact ⟨rfl, rfl⟩
    | none => cases hPost : c'.accts k with | none => unfold legSideRawBasis legSideEntryK; rw [hPre, hPost]; exact ⟨rfl, rfl⟩ | some a' =>
      have hSz0 : a'.data.size = 0 := by by_cases hnz : a'.data.size = 0; exact hnz; exfalso; have := hCleanPre k a' hNC hPost (Nat.pos_of_ne_zero hnz); rw [hPre] at this; cases this
      have hNL' : isLiveDexPflBool df a' = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; rw [show PflOff.size.toNat = 976 from rfl] at this; omega
      unfold legSideRawBasis legSideEntryK; rw [hPre, hPost]; dsimp only; rw [hNL']; simp
  by_cases hSameMkt : dKey = df.dexKey ∧ mktKey = mOpKey
  · rcases hSameMkt with ⟨hDexEq, hMktEq⟩; subst hMktEq
    have hSolv' : ChainMktPnlSolventInv df c' mOpKey pflKeys := by
      refine ⟨hInv.1, hCover', fun m' hM'C hLM' hDM' hStM' => ?_⟩; rw [hM'] at hM'C; cases hM'C
      have hStPostSvm : sPost.readU8 (mData + MktOff.status) = STATUS_ACTIVE := by have h1' := hMByte' MktOff.status.toNat (by rw [hSzM]; decide); rw [show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at h1'; exact h1'.symm.trans hStM'
      obtain ⟨hStSet, hStClk, hKL_post, hKS_post, hPool_post, hOiS0, hOiP, _, hSubR, hAdlP, hOiO, hRO, hAdlO⟩ := ex.hActiveCase hStPostSvm
      have hStPre : acctMktStatus ex.mOpPre = STATUS_ACTIVE := by
        have hS := serializeTx_slot_readU8_at c metas signers ix df.percProgId hB ex.h1 ex.hnd1 hMGet MktOff.status (by rw [hSzM]; decide)
        have hClkM := ex.hClkAcc (mData + MktOff.status) (Nat.not_lt_of_ge (hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).2.2)
        exact hS.symm.trans ((congrFun hS0Mem _).trans (hClkM.symm.trans hStClk))
      obtain ⟨hOiEq0, _, _, _, _, hAdlMulL0, hAdlMulS0, hSolv0⟩ := hInv.2.2 ex.mOpPre hMGet hLiveM (hMDex.trans hDexEq) hStPre
      have hAgreeMClk : ∀ x, inSpan mData MktOff.size x → ex.sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => (ex.hClkAcc x (by have h1 := hx.1; have h2 := hmV.1; dsimp only [mData] at h1; omega)).trans (congrFun hS0Mem x)
      have hAgreePClk : ∀ x, inSpan fData PflOff.size x → ex.sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => (ex.hClkAcc x (by have h1 := hx.1; have h2 := hfV.1; dsimp only [fData] at h1; omega)).trans (congrFun hS0Mem x)
      have hCohClk : SvmPflMktCoherent mOpKey fData ex.sClk := fun idx hi hAct hMkt => by obtain ⟨hA, hS, hM, hR, _⟩ := svm_leg_reads_pre hB ex.h2 ex.hnd2 hPGet hLiveP hAgreePClk hi; rw [hS, hR]; exact hCoh pOpKey ex.pOpPre idx hPGet hLiveP (hPDex.trans hDexEq) hi (by rwa [← hA]) (by rwa [← hM])
      have hNoSatClk := txSlot_noSatLoss_pre hB ex.h1 ex.h2 ex.hnd1 ex.hnd2 rfl hMGet hLiveM (hMDex.trans hDexEq) hStPre hPGet hLiveP (hPDex.trans hDexEq) hAgreeMClk hAgreePClk hNoSat ex.slotIdx.toNat ex.hSlotLt
      rcases settleAndRefreshLeg_preserves_svmPnlSolvent dData mData fData ex.slotIdx ex.curSlot ex.sf true mOpKey ex.sClk ex.sSet hdV hmV hfV ex.hSlotLt hDisjDM hDisjDF hDisjMF (ex.hSpClk.mono (by omega)) hCohClk hLegActClk hLegMktClk hStSet hNoSatClk ex.hSet with ⟨_, _, hKL_s, hKS_s, hOiL_s, hOiS_s, hRL_s, hRS_s, hAL_s, hAS_s, _, _, _, _, hEK_s, hSlack_s, _⟩
      have hSlotSet := settleAndRefreshLeg_preserves_slot_fields hdV hmV hfV ex.hSlotLt hDisjDM hDisjDF hDisjMF (ex.hSpClk.mono (by omega)) ex.hSet
      have hMClk : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ex.sClk.readU64 (mData + o) = byteArrayReadU64 ex.mOpPre.data o.toNat := fun o ho => (readU64_eq_of_memEqRange (hmV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx => hAgreeMClk x (hmV.inSpan_sub ho hx)).trans (serializeTx_slot_readU64_at c metas signers ix df.percProgId hB ex.h1 ex.hnd1 hMGet o (by rw [hSzM]; exact ho))
      have hMPost : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → byteArrayReadU64 mOpPost.data o.toNat = sPost.readU64 (mData + o) := fun o ho => by have h := hMU64' o.toNat (by rw [hSzM]; exact ho); rwa [UInt64.ofNat_toNat] at h
      have hMPre64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → (byteArrayReadU64 ex.mOpPre.data o.toNat).toNat = (ex.sClk.readU64 (mData + o)).toNat := fun o ho => congrArg UInt64.toNat (hMClk o ho).symm
      have hMPost64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → (byteArrayReadU64 mOpPost.data o.toNat).toNat = (sPost.readU64 (mData + o)).toNat := fun o ho => congrArg UInt64.toNat (hMPost o ho)
      have hKL_0 : (acctMktKLong ex.mOpPre).toNat = (ex.sClk.readU64 (mData + MktOff.kLong)).toNat := hMPre64 MktOff.kLong (by decide)
      have hKS_0 : (acctMktKShort ex.mOpPre).toNat = (ex.sClk.readU64 (mData + MktOff.kShort)).toNat := hMPre64 MktOff.kShort (by decide)
      have hKL_eq : (acctMktKLong mOpPost).toNat = (ex.sSet.readU64 (mData + MktOff.kLong)).toNat := (hMPost64 MktOff.kLong (by decide)).trans (congrArg UInt64.toNat hKL_post)
      have hKS_eq : (acctMktKShort mOpPost).toNat = (ex.sSet.readU64 (mData + MktOff.kShort)).toNat := (hMPost64 MktOff.kShort (by decide)).trans (congrArg UInt64.toNat hKS_post)
      have hPreU := txSlot_pfl_unreal_pre hB ex.h2 ex.hnd2 hPGet hLiveP (hPDex.trans hDexEq) hAgreePClk
      have hPostU := commitTx_pfl_unreal_post hB ex.h2 ex.hnd2 hPGet hLiveP hP' hPSz' hPByte' hPU64' hPPk' hLiveP' (hPDex'.trans hDexEq)
      have hMemP := hInv.2.1 pOpKey ex.pOpPre hPGet hLiveP (hPDex.trans hDexEq)
      have hOtherLegChain : ∀ k, k ≠ pOpKey → ∀ sd i, legSideRawBasis df c' mOpKey sd k i = legSideRawBasis df c mOpKey sd k i ∧ legSideEntryK df c' mOpKey sd k i = legSideEntryK df c mOpKey sd k i := fun k hkP sd i => by
        by_cases hkD : k = dKey
        · exact hNonPflFrame k (Or.inl hkD) mOpKey sd i
        · by_cases hkM : k = mOpKey
          · exact hNonPflFrame k (Or.inr (Or.inl hkM)) mOpKey sd i
          · exact hCleanPflLegs k hkD hkM hkP mOpKey sd i
      have hRawPost0 : ∀ sd, svmPflSideRaw mOpKey sd fData sPost + (if ex.sClk.readU8 (Program.legPtrAt fData ex.slotIdx + LegOff.side) == sd then (ex.sClk.readU64 (Program.legPtrAt fData ex.slotIdx + LegOff.rawBasis)).toNat else 0) = svmPflSideRaw mOpKey sd fData ex.sClk := fun sd => by
        have hSplit : ∀ st : SvmState, svmPflSideRaw mOpKey sd fData st = sumN (fun j => if j = ex.slotIdx.toNat then 0 else svmLegSideRaw mOpKey sd fData st j) 8 + svmLegSideRaw mOpKey sd fData st ex.slotIdx.toNat := fun st => by unfold svmPflSideRaw; have hUp := sumN_update_at (svmLegSideRaw mOpKey sd fData st) 8 ex.slotIdx.toNat 0 ex.hSlotLt; rw [Nat.add_zero] at hUp; exact hUp.symm
        have hOth : sumN (fun j => if j = ex.slotIdx.toNat then 0 else svmLegSideRaw mOpKey sd fData sPost j) 8 = sumN (fun j => if j = ex.slotIdx.toNat then 0 else svmLegSideRaw mOpKey sd fData ex.sClk j) 8 := sumN_congr _ _ 8 fun j hj => by
          by_cases hjs : j = ex.slotIdx.toNat
          · simp [hjs]
          · simp only [hjs, ↓reduceIte]; rw [← hPostU.1 mOpKey sd j hj, hPreU.1 mOpKey sd j hj]; obtain ⟨hA', hS', hM', hR', _⟩ := hOtherSlotPost j hj hjs; have hL1 := isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP, hPDex.trans hDexEq⟩; have hL2 := isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP', hPDex'.trans hDexEq⟩; unfold legSideRawBasis; rw [hPGet, hP']; dsimp only; rw [hL1, hL2, hA', hS', hM', hR']
        have hSlotZ : svmLegSideRaw mOpKey sd fData sPost ex.slotIdx.toNat = 0 := by
          unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only [fData]; rw [UInt64.ofNat_toNat]
          rcases ex.hSlotPost with h0 | ⟨hS, hR⟩
          · simp [h0]
          · simp [hS, hR]
        have hSlotPre : svmLegSideRaw mOpKey sd fData ex.sClk ex.slotIdx.toNat = if ex.sClk.readU8 (Program.legPtrAt fData ex.slotIdx + LegOff.side) == sd then (ex.sClk.readU64 (Program.legPtrAt fData ex.slotIdx + LegOff.rawBasis)).toNat else 0 := by
          unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only [fData, mOpKey]; rw [UInt64.ofNat_toNat]; simp [bne_iff_ne.mpr hLegActClk, show (readPubkey ex.sClk (Program.legPtrAt (opData c metas signers 2) ex.slotIdx + LegOff.market) == (metas[1]'ex.h1).key) = true from beq_iff_eq.mpr hLegMktClk]
        rw [hSplit sPost, hSplit ex.sClk, hOth, hSlotZ, hSlotPre]; omega
      have hSumChainRaw : ∀ sd, sumChainLegs (legSideRawBasis df c' mOpKey sd) MAX_LEGS.toNat pflKeys + (if ex.sClk.readU8 (Program.legPtrAt fData ex.slotIdx + LegOff.side) == sd then (ex.sClk.readU64 (Program.legPtrAt fData ex.slotIdx + LegOff.rawBasis)).toNat else 0) = sumChainLegs (legSideRawBasis df c mOpKey sd) MAX_LEGS.toNat pflKeys := fun sd => by
        have hS := sumChainLegs_update_one_key (legSideRawBasis df c mOpKey sd) (legSideRawBasis df c' mOpKey sd) MAX_LEGS.toNat pflKeys pOpKey hInv.1 hMemP (fun k _ hkP i _ => (hOtherLegChain k hkP sd i).1)
        change _ + sumN (legSideRawBasis df c mOpKey sd pOpKey) MAX_LEGS.toNat = _ + sumN (legSideRawBasis df c' mOpKey sd pOpKey) MAX_LEGS.toNat at hS
        dsimp only [pOpKey] at hS; rw [← hPreU.2.2.2.2 mOpKey sd, hPostU.2.2.2.2 mOpKey sd, svmPflSideRaw_eq_svmPflSum, svmPflSideRaw_eq_svmPflSum] at hS; have hR := hRawPost0 sd; rw [svmPflSideRaw_eq_svmPflSum, svmPflSideRaw_eq_svmPflSum] at hR; dsimp only [fData, opData] at hS hR ⊢; omega
      have hSideCases : ex.sClk.readU8 (Program.legPtrAt fData ex.slotIdx + LegOff.side) = SIDE_LONG ∨ ex.sClk.readU8 (Program.legPtrAt fData ex.slotIdx + LegOff.side) = SIDE_SHORT := by
        rcases hCohClk ex.slotIdx.toNat ex.hSlotLt (by rw [UInt64.ofNat_toNat]; exact hLegActClk) (by rw [UInt64.ofNat_toNat]; exact hLegMktClk) with ⟨hFl, _⟩ | ⟨hSides, _⟩; rw [UInt64.ofNat_toNat] at hFl; exact absurd hFl hSideNeF; rw [UInt64.ofNat_toNat] at hSides; exact hSides
      let isL := ex.sClk.readU8 (Program.legPtrAt fData ex.slotIdx + LegOff.side) == SIDE_LONG
      have hOiS0'' : (ex.sSet.readU64 (mData + sideOiOff isL)).toNat = 0 := by simpa [mData, fData, isL] using congrArg UInt64.toNat hOiS0
      have hOiP' : (sPost.readU64 (mData + sideOiOff isL)).toNat = 0 := by simpa [mData, fData, isL] using congrArg UInt64.toNat hOiP
      have hOiO' : (sPost.readU64 (mData + sideOiOff (!isL))).toNat = (ex.sSet.readU64 (mData + sideOiOff (!isL))).toNat := by simpa only [mData, fData, isL] using congrArg UInt64.toNat hOiO
      have hSubR' : (sPost.readU64 (mData + sideRawOff isL)).toNat + (ex.sClk.readU64 (Program.legPtrAt fData ex.slotIdx + LegOff.rawBasis)).toNat = (ex.sSet.readU64 (mData + sideRawOff isL)).toNat := by simpa only [mData, fData, isL] using hSubR
      have hAdlP' : (sPost.readU64 (mData + sideAdlOff isL)).toNat = deriveAdlNat 0 (sPost.readU64 (mData + sideRawOff isL)).toNat := by simpa only [mData, fData, isL] using hAdlP
      have hRO' : (sPost.readU64 (mData + sideRawOff (!isL))).toNat = (ex.sSet.readU64 (mData + sideRawOff (!isL))).toNat := by simpa only [mData, fData, isL] using congrArg UInt64.toNat hRO
      have hAdlO' : (sPost.readU64 (mData + sideAdlOff (!isL))).toNat = (ex.sSet.readU64 (mData + sideAdlOff (!isL))).toNat := by simpa only [mData, fData, isL] using congrArg UInt64.toNat hAdlO
      have hRL_s' : (ex.sSet.readU64 (mData + MktOff.rawBasisLong)).toNat = (acctMktRawBasisLong ex.mOpPre).toNat := (congrArg UInt64.toNat hRL_s).trans (hMPre64 MktOff.rawBasisLong (by decide)).symm
      have hRS_s' : (ex.sSet.readU64 (mData + MktOff.rawBasisShort)).toNat = (acctMktRawBasisShort ex.mOpPre).toNat := (congrArg UInt64.toNat hRS_s).trans (hMPre64 MktOff.rawBasisShort (by decide)).symm
      have hOiBoth0 : (acctMktOiLong ex.mOpPre).toNat = 0 ∧ (acctMktOiShort ex.mOpPre).toNat = 0 := by
        cases hL : isL
        · have hS0 : (acctMktOiShort ex.mOpPre).toNat = 0 := by rw [acctMktOiShort, hMPre64 MktOff.oiShort (by decide), ← congrArg UInt64.toNat hOiS_s, show MktOff.oiShort = sideOiOff isL from by simp [hL, sideOiOff]]; exact hOiS0''
          exact ⟨by omega, hS0⟩
        · have hL0 : (acctMktOiLong ex.mOpPre).toNat = 0 := by rw [acctMktOiLong, hMPre64 MktOff.oiLong (by decide), ← congrArg UInt64.toNat hOiL_s, show MktOff.oiLong = sideOiOff isL from by simp [hL, sideOiOff]]; exact hOiS0''
          exact ⟨hL0, by omega⟩
      have hSideBundle : (acctMktOiLong mOpPost).toNat = 0 ∧ (acctMktOiShort mOpPost).toNat = 0 ∧ (acctMktRawBasisLong mOpPost).toNat = sumChainLegs (legSideRawBasis df c' mOpKey SIDE_LONG) MAX_LEGS.toNat pflKeys ∧
          (acctMktRawBasisShort mOpPost).toNat = sumChainLegs (legSideRawBasis df c' mOpKey SIDE_SHORT) MAX_LEGS.toNat pflKeys ∧ (acctMktRawBasisLong mOpPost).toNat * (acctMktAdlLong mOpPost).toNat ≤ (acctMktOiLong mOpPost).toNat * ADL_ONE.toNat ∧ (acctMktRawBasisShort mOpPost).toNat * (acctMktAdlShort mOpPost).toNat ≤ (acctMktOiShort mOpPost).toNat * ADL_ONE.toNat := by
        have hSumL_1 := hSumChainRaw SIDE_LONG; have hSumS_1 := hSumChainRaw SIDE_SHORT; cases hL : isL
        · have hSC : (ex.sClk.readU8 (Program.legPtrAt fData ex.slotIdx + LegOff.side) == SIDE_LONG) = false := hL; have hSB : (ex.sClk.readU8 (Program.legPtrAt fData ex.slotIdx + LegOff.side) == SIDE_SHORT) = true := by rcases hSideCases with h | h <;> simp_all [isL, SIDE_LONG, SIDE_SHORT]
          simp only [hSC, hSB, Bool.false_eq_true, ↓reduceIte] at hSumL_1 hSumS_1
          have hOiLp : (acctMktOiLong mOpPost).toNat = 0 := by rw [acctMktOiLong, hMPost64 MktOff.oiLong (by decide), show MktOff.oiLong = sideOiOff (!isL) from by simp [hL, sideOiOff], hOiO', show sideOiOff (!isL) = MktOff.oiLong from by simp [hL, sideOiOff], congrArg UInt64.toNat hOiL_s, ← hMPre64 MktOff.oiLong (by decide)]; exact hOiBoth0.1
          have hOiSp : (acctMktOiShort mOpPost).toNat = 0 := by rw [acctMktOiShort, hMPost64 MktOff.oiShort (by decide), show MktOff.oiShort = sideOiOff isL from by simp [hL, sideOiOff]]; exact hOiP'
          have hRL0 : (acctMktRawBasisLong mOpPost).toNat = (acctMktRawBasisLong ex.mOpPre).toNat := by rw [acctMktRawBasisLong, hMPost64 MktOff.rawBasisLong (by decide), show MktOff.rawBasisLong = sideRawOff (!isL) from by simp [hL, sideRawOff], hRO', show sideRawOff (!isL) = MktOff.rawBasisLong from by simp [hL, sideRawOff], hRL_s']
          have hRS0 : (acctMktRawBasisShort mOpPost).toNat + (ex.sClk.readU64 (Program.legPtrAt fData ex.slotIdx + LegOff.rawBasis)).toNat = (acctMktRawBasisShort ex.mOpPre).toNat := by rw [acctMktRawBasisShort, hMPost64 MktOff.rawBasisShort (by decide)]; rw [show sideRawOff isL = MktOff.rawBasisShort from by simp [hL, sideRawOff]] at hSubR'; dsimp only [mData, fData] at hSubR' ⊢; rw [hSubR']; exact hRS_s'
          have hAL : (acctMktAdlLong mOpPost).toNat = (acctMktAdlLong ex.mOpPre).toNat := by rw [acctMktAdlLong, hMPost64 MktOff.adlLong (by decide), show MktOff.adlLong = sideAdlOff (!isL) from by simp [hL, sideAdlOff], hAdlO', show sideAdlOff (!isL) = MktOff.adlLong from by simp [hL, sideAdlOff], congrArg UInt64.toNat hAL_s]; exact (hMPre64 MktOff.adlLong (by decide)).symm
          refine ⟨hOiLp, hOiSp, by omega, by omega, by rw [hRL0, hAL, hOiLp, ← hOiBoth0.1]; exact hAdlMulL0, by rw [hOiSp, acctMktRawBasisShort, acctMktAdlShort, hMPost64 MktOff.rawBasisShort (by decide), hMPost64 MktOff.adlShort (by decide), show MktOff.rawBasisShort = sideRawOff isL from by simp [hL, sideRawOff], show MktOff.adlShort = sideAdlOff isL from by simp [hL, sideAdlOff], hAdlP']; exact gap4_deriveAdl_mul_le_oi ADL_ONE.toNat 0 _ (Nat.zero_le _)⟩
        · have hSC : (ex.sClk.readU8 (Program.legPtrAt fData ex.slotIdx + LegOff.side) == SIDE_LONG) = true := hL; have hSB : (ex.sClk.readU8 (Program.legPtrAt fData ex.slotIdx + LegOff.side) == SIDE_SHORT) = false := by rcases hSideCases with h | h <;> simp_all [isL, SIDE_LONG, SIDE_SHORT]
          simp only [hSC, hSB, Bool.false_eq_true, ↓reduceIte] at hSumL_1 hSumS_1
          have hOiLp : (acctMktOiLong mOpPost).toNat = 0 := by rw [acctMktOiLong, hMPost64 MktOff.oiLong (by decide), show MktOff.oiLong = sideOiOff isL from by simp [hL, sideOiOff]]; exact hOiP'
          have hOiSp : (acctMktOiShort mOpPost).toNat = 0 := by rw [acctMktOiShort, hMPost64 MktOff.oiShort (by decide), show MktOff.oiShort = sideOiOff (!isL) from by simp [hL, sideOiOff], hOiO', show sideOiOff (!isL) = MktOff.oiShort from by simp [hL, sideOiOff], congrArg UInt64.toNat hOiS_s, ← hMPre64 MktOff.oiShort (by decide)]; exact hOiBoth0.2
          have hRL0 : (acctMktRawBasisLong mOpPost).toNat + (ex.sClk.readU64 (Program.legPtrAt fData ex.slotIdx + LegOff.rawBasis)).toNat = (acctMktRawBasisLong ex.mOpPre).toNat := by rw [acctMktRawBasisLong, hMPost64 MktOff.rawBasisLong (by decide)]; rw [show sideRawOff isL = MktOff.rawBasisLong from by simp [hL, sideRawOff]] at hSubR'; dsimp only [mData, fData] at hSubR' ⊢; rw [hSubR']; exact hRL_s'
          have hRS0 : (acctMktRawBasisShort mOpPost).toNat = (acctMktRawBasisShort ex.mOpPre).toNat := by rw [acctMktRawBasisShort, hMPost64 MktOff.rawBasisShort (by decide), show MktOff.rawBasisShort = sideRawOff (!isL) from by simp [hL, sideRawOff], hRO', show sideRawOff (!isL) = MktOff.rawBasisShort from by simp [hL, sideRawOff], hRS_s']
          have hAS : (acctMktAdlShort mOpPost).toNat = (acctMktAdlShort ex.mOpPre).toNat := by rw [acctMktAdlShort, hMPost64 MktOff.adlShort (by decide), show MktOff.adlShort = sideAdlOff (!isL) from by simp [hL, sideAdlOff], hAdlO', show sideAdlOff (!isL) = MktOff.adlShort from by simp [hL, sideAdlOff], congrArg UInt64.toNat hAS_s]; exact (hMPre64 MktOff.adlShort (by decide)).symm
          refine ⟨hOiLp, hOiSp, by omega, by omega, by rw [hOiLp, acctMktRawBasisLong, acctMktAdlLong, hMPost64 MktOff.rawBasisLong (by decide), hMPost64 MktOff.adlLong (by decide), show MktOff.rawBasisLong = sideRawOff isL from by simp [hL, sideRawOff], show MktOff.adlLong = sideAdlOff isL from by simp [hL, sideAdlOff], hAdlP']; exact gap4_deriveAdl_mul_le_oi ADL_ONE.toNat 0 _ (Nat.zero_le _), by rw [hRS0, hAS, hOiSp, ← hOiBoth0.2]; exact hAdlMulS0⟩
      have hUnrealPPost : ∀ sd kSide, kSide = (ex.sSet.readU64 (mData + if sd == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat → svmPflSideUnreal mOpKey sd kSide fData sPost = svmPflSideUnreal mOpKey sd kSide fData ex.sSet := fun sd kSide hk => by
        apply svmPflSideUnreal_congr; intro j hj; by_cases hjs : j = ex.slotIdx.toNat
        · subst hjs; have hZPre : svmLegSideUnreal mOpKey sd kSide fData ex.sSet ex.slotIdx.toNat = 0 := by
            by_cases hSD : ex.sSet.readU8 (Program.legPtrAt fData ex.slotIdx + LegOff.side) = sd
            · apply svmLegSideUnreal_zero_of_settled; unfold svmLegSideEntryK; dsimp only [fData, mOpKey]; rw [UInt64.ofNat_toNat]
              have hT : (ex.sSet.readU8 (Program.legPtrAt fData ex.slotIdx + LegOff.active) != 0 && readPubkey ex.sSet (Program.legPtrAt fData ex.slotIdx + LegOff.market) == mOpKey && ex.sSet.readU8 (Program.legPtrAt fData ex.slotIdx + LegOff.side) == sd) = true := by simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨⟨by rw [hSlotSet.1]; exact hLegActClk, by rw [hSlotSet.2.2.1]; exact hLegMktClk⟩, hSD⟩
              rw [hT]; simp only [↓reduceIte]; have hEKEq := hEK_s (by rw [hSlotSet.2.1]; exact hSideNeF) (by rw [hSlotSet.2.2.2]; exact hRawPos); dsimp only [fData, mData] at hEKEq hSD ⊢; rw [hEKEq, hSD, hk]
            · unfold svmLegSideUnreal; dsimp only [fData, mOpKey] at hSD ⊢; rw [UInt64.ofNat_toNat]; simp [beq_false_of_ne hSD]
          have hZPost : svmLegSideUnreal mOpKey sd kSide fData sPost ex.slotIdx.toNat = 0 := by
            unfold svmLegSideUnreal; dsimp only [fData]; rw [UInt64.ofNat_toNat]
            rcases ex.hSlotPost with h0 | ⟨hS, hR⟩
            · simp [h0]
            · simp [hS, hR]
          rw [hZPost, hZPre]
        · have hO := hOtherSlot5 (st := ex.sSet) (fun x hx => ex.hPostOutSet x (fun h => hx (h.elim Or.inl (fun hT => Or.inr (Or.inr hT))))) hj hjs; unfold svmLegSideUnreal; dsimp only; rw [hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1, hO.2.2.2.2]
      have hSumUSide : ∀ sd (k0 k1 : UInt64), k1.toNat = k0.toNat → k1.toNat = (ex.sSet.readU64 (mData + if sd == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat →
          sumChainLegsInt (legSideUnrealInt df c' mOpKey sd k1.toNat) MAX_LEGS.toNat pflKeys = sumChainLegsInt (legSideUnrealInt df c mOpKey sd k0.toNat) MAX_LEGS.toNat pflKeys - svmPflSideUnreal mOpKey sd k0.toNat (opData c metas signers 2) ex.sClk + svmPflSideUnreal mOpKey sd k1.toNat (opData c metas signers 2) ex.sSet := fun sd k0 k1 hkAll hkSet => by
        have hS := sumListInt_update_one (fun k => sumListInt (legSideUnrealInt df c mOpKey sd k0.toNat k) (List.range MAX_LEGS.toNat)) (fun k => sumListInt (legSideUnrealInt df c' mOpKey sd k1.toNat k) (List.range MAX_LEGS.toNat)) pflKeys pOpKey hInv.1 hMemP fun k _ hkP => sumListInt_congr _ _ (List.range MAX_LEGS.toNat) fun i _ => by rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, (hOtherLegChain k hkP sd i).1, (hOtherLegChain k hkP sd i).2, hkAll]
        change sumChainLegsInt _ MAX_LEGS.toNat pflKeys = sumChainLegsInt _ MAX_LEGS.toNat pflKeys - sumListInt _ _ + sumListInt _ _ at hS
        dsimp only [pOpKey] at hS; dsimp only [fData, opData] at hUnrealPPost; rw [← hPreU.2.2.2.1 mOpKey sd _, hPostU.2.2.2.1 mOpKey sd _, hUnrealPPost sd k1.toNat hkSet] at hS; exact hS
      have hSumUL := hSumUSide SIDE_LONG (acctMktKLong ex.mOpPre) (acctMktKLong mOpPost) (by rw [hKL_eq, congrArg UInt64.toNat hKL_s, ← hKL_0]) (by simpa [SIDE_LONG] using hKL_eq)
      have hSumUS := hSumUSide SIDE_SHORT (acctMktKShort ex.mOpPre) (acctMktKShort mOpPost) (by rw [hKS_eq, congrArg UInt64.toNat hKS_s, ← hKS_0]) (by simpa [SIDE_LONG, SIDE_SHORT] using hKS_eq)
      have hNet0 : svmMktPoolNetInt mData ex.sClk = ((acctMktRealizedPool ex.mOpPre).toNat : Int) * D_PNL - (((acctMktTotalPosPnl ex.mOpPre).toNat : Int) + (acctMktInsFronted ex.mOpPre).toNat) * D_PNL := by unfold svmMktPoolNetInt acctMktRealizedPool acctMktTotalPosPnl acctMktInsFronted; rw [hMClk MktOff.realizedPool (by decide), hMClk MktOff.totalPosPnl (by decide), hMClk MktOff.insFronted (by decide)]
      have hNetPost : svmMktPoolNetInt mData sPost = ((acctMktRealizedPool mOpPost).toNat : Int) * D_PNL - (((acctMktTotalPosPnl mOpPost).toNat : Int) + (acctMktInsFronted mOpPost).toNat) * D_PNL := by unfold svmMktPoolNetInt acctMktRealizedPool acctMktTotalPosPnl acctMktInsFronted; rw [hMPost MktOff.realizedPool (by decide), hMPost MktOff.totalPosPnl (by decide), hMPost MktOff.insFronted (by decide)]
      dsimp only [fData, opData] at hSlack_s; rw [← hPool_post, ← hKL_eq, ← hKS_eq, ← hKL_0, ← hKS_0] at hSlack_s
      exact ⟨by rw [hSideBundle.1, hSideBundle.2.1], hSideBundle.2.2.1, hSideBundle.2.2.2.1, by rw [hSideBundle.1]; exact Nat.zero_le _, by rw [hSideBundle.2.1]; exact Nat.zero_le _, hSideBundle.2.2.2.2.1, hSideBundle.2.2.2.2.2, pnl_slack_close hNet0 hNetPost hSolv0 hSlack_s hSumUL hSumUS⟩
    exact ⟨pflKeys, hSolv', hCoh'⟩
  · have hInv' : ChainMktPnlSolventInv df c' mktKey pflKeys := by
      apply pnlSolventInv_preserved_by_frame hInv hCover'
      · intro k _ i hi
        by_cases hkD : k = dKey; · exact ⟨(hNonPflFrame k (Or.inl hkD) mktKey SIDE_LONG i).1, (hNonPflFrame k (Or.inl hkD) mktKey SIDE_SHORT i).1, (hNonPflFrame k (Or.inl hkD) mktKey SIDE_LONG i).2, (hNonPflFrame k (Or.inl hkD) mktKey SIDE_SHORT i).2⟩
        by_cases hkM : k = mOpKey; · exact ⟨(hNonPflFrame k (Or.inr (Or.inl hkM)) mktKey SIDE_LONG i).1, (hNonPflFrame k (Or.inr (Or.inl hkM)) mktKey SIDE_SHORT i).1, (hNonPflFrame k (Or.inr (Or.inl hkM)) mktKey SIDE_LONG i).2, (hNonPflFrame k (Or.inr (Or.inl hkM)) mktKey SIDE_SHORT i).2⟩
        by_cases hkP : k = pOpKey
        · subst hkP; by_cases hDexEq : dKey = df.dexKey
          · have hMNe : mOpKey ≠ mktKey := fun e => hSameMkt ⟨hDexEq, e.symm⟩
            by_cases his : i = ex.slotIdx.toNat
            · subst his
              have hAgreePClk : ∀ x, inSpan fData PflOff.size x → ex.sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => (ex.hClkAcc x (by have h1 := hx.1; have h2 := hfV.1; dsimp only [fData] at h1; omega)).trans (congrFun hS0Mem x)
              have hPreMkt : acctLegMarket ex.pOpPre ex.slotIdx.toNat = mOpKey := by have hR := (svm_leg_reads_pre hB ex.h2 ex.hnd2 hPGet hLiveP hAgreePClk ex.hSlotLt).2.2.1; rw [UInt64.ofNat_toNat] at hR; exact hR.symm.trans hLegMktClk
              have hZPre : ∀ sd, legSideRawBasis df c mktKey sd pOpKey ex.slotIdx.toNat = 0 ∧ legSideEntryK df c mktKey sd pOpKey ex.slotIdx.toNat = 0 := fun sd => by unfold legSideRawBasis legSideEntryK; rw [hPGet]; simp [hPreMkt, beq_false_of_ne hMNe]
              have hZPost : ∀ sd, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) → legSideRawBasis df c' mktKey sd pOpKey ex.slotIdx.toNat = 0 ∧ legSideEntryK df c' mktKey sd pOpKey ex.slotIdx.toNat = 0 := fun sd hSd => by
                rcases hSlotPostAcct with h0 | ⟨hS, _⟩
                · unfold legSideRawBasis legSideEntryK; rw [hP']; simp [h0]
                · have hFlNe : SIDE_FLAT ≠ sd := by rcases hSd with rfl | rfl <;> decide
                  unfold legSideRawBasis legSideEntryK; rw [hP']; simp [hS, beq_false_of_ne hFlNe]
              exact ⟨(hZPost SIDE_LONG (Or.inl rfl)).1.trans (hZPre SIDE_LONG).1.symm, (hZPost SIDE_SHORT (Or.inr rfl)).1.trans (hZPre SIDE_SHORT).1.symm, (hZPost SIDE_LONG (Or.inl rfl)).2.trans (hZPre SIDE_LONG).2.symm, (hZPost SIDE_SHORT (Or.inr rfl)).2.trans (hZPre SIDE_SHORT).2.symm⟩
            · obtain ⟨hA, hS, hM, hR, hE⟩ := hOtherSlotPost i hi his; have hL := isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP, hPDex.trans hDexEq⟩; have hL' := isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP', hPDex'.trans hDexEq⟩
              exact ⟨by unfold legSideRawBasis; rw [hPGet, hP']; dsimp only; rw [hL, hL', hA, hS, hM, hR], by unfold legSideRawBasis; rw [hPGet, hP']; dsimp only; rw [hL, hL', hA, hS, hM, hR], by unfold legSideEntryK; rw [hPGet, hP']; dsimp only; rw [hL, hL', hA, hS, hM, hE], by unfold legSideEntryK; rw [hPGet, hP']; dsimp only; rw [hL, hL', hA, hS, hM, hE]⟩
          · have hL := hNonPflFrame pOpKey (Or.inr (Or.inr ⟨rfl, hDexEq⟩)) mktKey; exact ⟨(hL SIDE_LONG i).1, (hL SIDE_SHORT i).1, (hL SIDE_LONG i).2, (hL SIDE_SHORT i).2⟩
        · have hL := hCleanPflLegs k hkD hkM hkP mktKey SIDE_LONG i; have hS := hCleanPflLegs k hkD hkM hkP mktKey SIDE_SHORT i; exact ⟨hL.1, hS.1, hL.2, hS.2⟩
      · intro m' hM'C hLM' hDM' hSt'
        by_cases hmOp : mktKey = mOpKey; · subst hmOp; rw [hM'] at hM'C; cases hM'C; exact absurd (hMDex'.symm.trans hDM') (fun h => hSameMkt ⟨h, rfl⟩)
        · have hNotDirty : ¬ (mktKey = dKey ∨ mktKey = mOpKey ∨ mktKey = pOpKey) := by
            rintro (rfl | rfl | rfl)
            · rw [hD'] at hM'C; cases hM'C; have h1 := hLM'.2.1; have h2 := hDSz'.trans hLiveD.2.1; rw [h1] at h2; revert h2; decide
            · exact hmOp rfl
            · rw [hP'] at hM'C; cases hM'C; have h1 := hLM'.2.1; have h2 := hPSz'.trans hLiveP.2.1; rw [h1] at h2; revert h2; decide
          exact ⟨m', hCleanPre mktKey m' hNotDirty hM'C (by rw [hLM'.2.1]; decide), hLM', hDM', hSt', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨pflKeys, hInv', hCoh'⟩

end Percolator.Verify.PnlSolventOp13
