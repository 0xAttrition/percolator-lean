/-
  Percolator.Verify.PnlSolventDispatchC
  Uniform Chain-Level P&L-Solvency Preservation for Compiled `Op 23` (`TradeWithMatcher`)
  under Enforced W2 `CpiPolicyAgave` (`op23_tradeWithMatcher_preserves_pnlSolvent`).

  Strictly pure Lean 4 Core (`[propext, Classical.choice, Quot.sound]`):
  0 `sorry`, 0 custom `axiom`, 0 `bv_decide`, 0 `native_decide`,
  0 `maxHeartbeats` bumps, 0 warnings (`-DwarningAsError=true`).
-/
import Percolator.Verify.PnlSolventKernels
import Percolator.Verify.HandlerFramesC
import Percolator.Verify.ProofC_WindDownLiveness
import Percolator.Verify.SvmProofKit

namespace Percolator.Verify.PnlSolventDispatchC

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.ChainPnlSolvent
open Percolator.Verify.PnlSolventKernels
open Percolator.Verify.ProofC_WindDownLiveness hiding legSideRawBasis isLiveDexPflBool isLiveDexPflBool_eq_true_iff svmLegSideRaw
open Percolator.Verify.SvmProofKit hiding ite_sol_cases

/-! ===========================================================================
    SECTION 1: COMPACT HELPERS & `OtherPubkeyCohPres` FOR `tradeCore` / `tradeNettedCore`
    =========================================================================== -/

private theorem readPubkey_writeU64_outside {s : SvmState} {p v q : Ptr}
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 32 ≤ 2 ^ 64) (hd : ∀ x, inSpan p 8 x → ¬ inSpan q 32 x) :
    readPubkey (s.writeU64 p v) q = readPubkey s q :=
  readPubkey_eq_of_memEqRange hq fun x hx => mem_writeU64_outside_span s p x v hp (fun hp' => hd x hp' hx)

private theorem readPubkey_writeU8_outside {s : SvmState} {p : Ptr} {v : UInt8} {q : Ptr}
    (hq : q.toNat + 32 ≤ 2 ^ 64) (hDisj : ∀ x, inSpan q 32 x → x ≠ p) :
    readPubkey (s.writeU8 p v) q = readPubkey s q :=
  readPubkey_eq_of_memEqRange hq fun x hx => mem_writeU8_ne s p x v (hDisj x hx)

private abbrev Leg5FieldsEq (fData : Ptr) (s s' : SvmState) (j : Nat) : Prop :=
  let lp := Program.legPtrAt fData (UInt64.ofNat j)
  s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
  s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
  readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
  s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
  s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)

private theorem legSlot5_of_memEq {fData : Ptr} {s s' : SvmState} (hf : PflPtrValid fData) {j : Nat} (hj : j < 8)
    (hMem : ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x → s'.mem x = s.mem x) :
    Leg5FieldsEq fData s s' j := by
  have hLpV := legPtrAt_spanValid hf (ofNat_lt8 hj)
  have hStr : PflOff.legStride.toNat = 104 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  have hLp2 : (Program.legPtrAt fData (UInt64.ofNat j)).toNat + 104 < 2 ^ 64 := by have := hLpV.2; rw [hStr] at this; exact this
  have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 →
      inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun o ho =>
    hLpV.inSpan_sub (off := o) (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1]; omega⟩
  exact ⟨hMem _ (hIn1 LegOff.active (by decide)), hMem _ (hIn1 LegOff.side (by decide)),
    readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hMem x (hLpV.inSpan_sub (w := 32) (by decide) hx)),
    readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 (fun x hx => hMem x (hLpV.inSpan_sub (w := 8) (by decide) hx)),
    readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 (fun x hx => hMem x (hLpV.inSpan_sub (w := 8) (by decide) hx))⟩

private theorem syncLegMargins_preserves_market {mData fData slotIdx curSlot : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) =
      readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) := by
  let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hf hIdx; have hHdrV := pfl_hdrValid hf
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_Mkt := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
  let W : UInt64 → Prop := fun x => x.toNat < STACK_MEM_HI.toNat ∨ inSpan fData PflOff.headerSize x ∨
    inSpan (lp + LegOff.bankruptMark) 1 x ∨ inSpan (lp + LegOff.postOracle) 1 x ∨ inSpan (lp + LegOff.cachedMm) 8 x ∨
    inSpan (lp + LegOff.cachedIm) 8 x ∨ inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x
  have hW64 : ∀ (st1 st2 : SvmState) (p v : UInt64), st2 = st1.writeU64 p v → p.toNat + 8 ≤ 2 ^ 64 →
      (∀ x, inSpan p 8 x → W x) → memEqOutside st2.mem st1.mem W :=
    fun _ _ p v hw hnw hIn x hx => by rw [hw]; exact mem_writeU64_outside_span _ p x v hnw fun hin => hx (hIn x hin)
  have hW8 : ∀ (st1 st2 : SvmState) (p : UInt64) (v : UInt8), st2 = st1.writeU8 p v → W p → memEqOutside st2.mem st1.mem W :=
    fun _ _ p v hw hIn x hx => by rw [hw]; exact mem_writeU8_ne _ p x v fun hne => hx (hne ▸ hIn)
  have hIn1 : ∀ {o : UInt64}, o.toNat + 1 ≤ PflOff.legStride.toNat → inSpan (lp + o) 1 (lp + o) := fun {o} ho =>
    ⟨Nat.le_refl _, by have := (hLpV.off_noWrap (off := o) (w := 1) ho (by decide)).2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩
  have hOutW : memEqOutside s'.mem s.mem W := by
    unfold Program.syncLegMargins at hok
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨eff, s1, hEff, hok⟩
    have ⟨hA1, hSt1⟩ := legEffectiveQty_spec mData lp eff s s1 (hSp.mono (by omega)) hEff; have hSp1 := hSt1.room_after (need := 32) hSp
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨newMm0, s2, hMm, hok⟩
    have ⟨_, hA2, hSt2⟩ := computeMarginWithFloor_spec _ _ _ _ newMm0 s1 s2 (hSp1.mono (by omega)) hMm; have hSp2 := hSt2.room_after (need := 16) hSp1
    have hok := bind_loadU64_ok hok; rw [bind_ok_iff] at hok; rcases hok with ⟨newIm0, s3, hIm, hok⟩
    have ⟨_, hA3, _⟩ := computeMarginWithFloor_spec _ _ _ _ newIm0 s2 s3 hSp2 hIm; have hA03 := (hA1.trans hA2).trans hA3
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3a, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3d, hW4, hok⟩; rw [storeU64_ok_iff] at hW4
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3e, hW5, hok⟩; rw [storeU64_ok_iff] at hW5
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3f, hW6, hok⟩; rw [storeU8_ok_iff] at hW6
    have hok := bind_loadU64_ok hok; rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hW7, hok⟩; rw [storeU8_ok_iff] at hW7
    have hM04 : memEqOutside s4.mem s.mem W := fun x hx =>
      (hW8 s3f s4 _ _ hW7 (Or.inr (Or.inr (Or.inr (Or.inl (hIn1 (by decide)))))) x hx).trans
      ((hW8 s3e s3f _ 0 hW6 (Or.inr (Or.inr (Or.inl (hIn1 (by decide))))) x hx).trans
      ((hW64 s3d s3e _ _ hW5 (hNW_L LegOff.lastRefreshSlot (by decide)) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) x hx).trans
      ((hW64 s3c s3d _ _ hW4 (hNW_L LegOff.cachedIm (by decide)) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) x hx).trans
      ((hW64 s3b s3c _ _ hW3 (hNW_L LegOff.cachedMm (by decide)) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) x hx).trans
      ((hW64 s3a s3b _ _ hW2 (hNW_F PflOff.totalIm (by decide)) (fun _ h => Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))) x hx).trans
      ((hW64 s3 s3a _ _ hW1 (hNW_F PflOff.totalMm (by decide)) (fun _ h => Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))) x hx).trans
      (hA03 x fun h => hx (Or.inl h))))))))
    have hok := bind_loadU64_ok hok; rcases ite_sol_cases hok with hGt | hLe
    · have hGt := bind_storeU64_ok hGt; rw [bind_ok_iff] at hGt; rcases hGt with ⟨_, _, hSubL, hAddC⟩
      have ⟨hML, _, _⟩ := subU64At_step hf (by decide) hSubL; have ⟨hMC, _, _⟩ := addU64At_step hf (by decide) hAddC
      exact fun x hx => (hMC x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))))).trans
        ((hML x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))))).trans
        ((hW64 s4 _ _ _ rfl (hNW_L LegOff.lockedMm (by decide)) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))) x hx).trans (hM04 x hx)))
    · rcases ite_sol_cases hLe with hLt | hEq
      · have hLt := bind_loadU64_ok hLt; rcases ite_sol_cases hLt with hPos | hZ
        · have hPos := bind_storeU64_ok hPos; rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, _, hAddL, hStL⟩; rw [storeU64_ok_iff] at hStL
          have ⟨hML, _, _⟩ := addU64At_step hf (by decide) hAddL
          exact fun x hx => (hW64 _ _ _ _ hStL (hNW_L LegOff.lockedMm (by decide)) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))) x hx).trans
            ((hML x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))))).trans
            ((hW64 s4 _ _ _ rfl (hNW_F PflOff.capital (by decide)) (fun _ h => Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))) x hx).trans (hM04 x hx)))
        · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact hM04
      · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, rfl⟩; exact hM04
  have hMktAdd : (lp + LegOff.market).toNat = lp.toNat + 16 := by
    have h1 := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).1
    have h16 : LegOff.market.toNat = 16 := rfl; change (lp + LegOff.market).toNat = lp.toNat + LegOff.market.toNat at h1; rw [h1, h16]
  have hLp1 : STACK_MEM_HI.toNat ≤ lp.toNat := hLpV.1
  have hMktHi : STACK_MEM_HI.toNat ≤ (lp + LegOff.market).toNat := by omega
  exact readPubkey_eq_of_memEqRange hNW_Mkt fun x hx => hOutW x fun hW => by
    rcases hW with h | h | h | h | h | h | h | h
    · exact absurd (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h hMktHi) hx.1) (Nat.lt_irrefl _)
    · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hIdx) (hLpV.inSpan_sub (by decide) hx) h
    all_goals exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx h

private theorem creditLegRaw_preserves_market {mData fData slotIdx : UInt64} {targetSide : UInt8}
    {rawAdd curSlot : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 40)
    (hok : Program.creditLegRaw mData fData slotIdx targetSide rawAdd curSlot s = .ok () s') :
    readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) =
      readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) := by
  let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hf hIdx
  have hNW_Mkt := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
  unfold Program.creditLegRaw at hok; have hok := bind_loadU8_ok hok
  have hS1 : ∃ s1 : SvmState, readPubkey s1 (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      s1.stackSp = s.stackSp ∧ (do Program.addU64At lp LegOff.rawBasis rawAdd; Program.syncLegMargins mData fData slotIdx curSlot) s1 = .ok () s' := by
    rcases ite_sol_cases hok with hFl | hNe
    · have hFl := bind_storeU8_ok hFl; have hFl := bind_loadU64_ok hFl; have hFl := bind_storeU64_ok hFl
      rw [bind_ok_iff] at hFl; rcases hFl with ⟨_, s1, hAddA, hRest⟩; have ⟨hMA, hSpA, _⟩ := addU64At_step hm (by decide) hAddA
      exact ⟨s1, readPubkey_eq_of_memEqRange hNW_Mkt fun x hx =>
        (hMA x fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)).trans
        ((mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)).trans
        (mem_writeU8_ne s _ x _ fun he => spanValid_field_disj hLpV (off1 := LegOff.market) (w1 := 32) (off2 := LegOff.side) (w2 := 1) (by decide) (by decide) (by decide) hx
          ⟨he ▸ Nat.le_refl _, by rw [he, show (1 : UInt64).toNat = 1 from rfl]; have := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).2.1; omega⟩)), hSpA, hRest⟩
    · exact ⟨s, rfl, rfl, hNe⟩
  rcases hS1 with ⟨s1, hM1, hSp1, hRest⟩
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s2, hAddR, hSync⟩; have ⟨hMR, hSpR, _⟩ := addU64At_step hLpV (by decide) hAddR
  exact (syncLegMargins_preserves_market hf hIdx (by unfold StackRoom at hSp ⊢; rw [hSpR, hSp1]; exact hSp) hSync).trans
    ((readPubkey_eq_of_memEqRange hNW_Mkt fun x hx => hMR x (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)).trans hM1)

private theorem debitLegRaw_preserves_market {mData fData slotIdx rawSub curSlot : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 40)
    (hok : Program.debitLegRaw mData fData slotIdx rawSub curSlot s = .ok () s') :
    readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) =
      readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) := by
  let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hf hIdx
  have hNW_Mkt := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
  unfold Program.debitLegRaw at hok; have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hW64, hok⟩; rw [storeU64_ok_iff] at hW64
  have hM1 : readPubkey s1 (lp + LegOff.market) = readPubkey s (lp + LegOff.market) := by
    rw [hW64]; exact readPubkey_writeU64_outside (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 hNW_Mkt fun x hx hm2 =>
      spanValid_field_disj hLpV (off1 := LegOff.market) (w1 := 32) (off2 := LegOff.rawBasis) (w2 := 8) (by decide) (by decide) (by decide) hm2 hx
  have hSp1 : s1.stackSp = s.stackSp := by rw [hW64]; rfl
  have hSideIn : inSpan (lp + LegOff.side) 1 (lp + LegOff.side) :=
    ⟨Nat.le_refl _, by have := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩
  have hDisjSide : ∀ x, inSpan (lp + LegOff.market) 32 x → x ≠ lp + LegOff.side := fun x hx he =>
    spanValid_field_disj hLpV (off1 := LegOff.market) (w1 := 32) (off2 := LegOff.side) (w2 := 1) (by decide) (by decide) (by decide) hx (he ▸ hSideIn)
  rcases ite_sol_cases hok with h0 | hPos
  · rw [bind_ok_iff] at h0; rcases h0 with ⟨_, s1b, hW8, h0⟩; rw [storeU8_ok_iff] at hW8
    rw [bind_ok_iff] at h0; rcases h0 with ⟨_, s2, hSub, hSync⟩; have ⟨hMA, hSpA, _⟩ := subU64At_step hm (by decide) hSub
    have hM1b : readPubkey s1b (lp + LegOff.market) = readPubkey s (lp + LegOff.market) :=
      (by rw [hW8]; exact readPubkey_writeU8_outside hNW_Mkt hDisjSide : readPubkey s1b _ = readPubkey s1 _).trans hM1
    have hM2 : readPubkey s2 (lp + LegOff.market) = readPubkey s (lp + LegOff.market) :=
      (readPubkey_eq_of_memEqRange hNW_Mkt fun x hx => hMA x fun h =>
        not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)).trans hM1b
    have hSp2 : s2.stackSp = s.stackSp := hSpA.trans (by rw [hW8, ← hSp1]; rfl)
    exact (syncLegMargins_preserves_market hf hIdx (by unfold StackRoom at hSp ⊢; rw [hSp2]; exact hSp) hSync).trans hM2
  · exact (syncLegMargins_preserves_market hf hIdx (by unfold StackRoom at hSp ⊢; rw [hSp1]; exact hSp) hPos).trans hM1

/-- Preservation of all non-`mktI` legs (`Leg5FieldsEq`, `OtherPubkeyLegsEq`, `SvmPflMktCoherent m`)
    AND `SvmPflMktCoherent mktI` across any `tradeCore` / `tradeNettedCore` step. -/
structure OtherPubkeyCohPres (mktI : Pubkey) (fData : Ptr) (s s' : SvmState) : Prop where
  other : ∀ j < 8, let lp := Program.legPtrAt fData (UInt64.ofNat j)
    (s.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s (lp + LegOff.market) ≠ mktI → Leg5FieldsEq fData s s' j) ∧
    (s'.readU8 (lp + LegOff.active) = 0 ∨ readPubkey s' (lp + LegOff.market) = mktI ∨ Leg5FieldsEq fData s s' j)
  cohI : SvmPflMktCoherent mktI fData s → SvmPflMktCoherent mktI fData s'

theorem OtherPubkeyCohPres.refl (mktI : Pubkey) (fData : Ptr) (s : SvmState) :
    OtherPubkeyCohPres mktI fData s s :=
  ⟨fun _ _ => ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)⟩, id⟩

theorem OtherPubkeyCohPres.trans {mktI : Pubkey} {fData : Ptr} {s s1 s2 : SvmState}
    (h1 : OtherPubkeyCohPres mktI fData s s1) (h2 : OtherPubkeyCohPres mktI fData s1 s2) :
    OtherPubkeyCohPres mktI fData s s2 :=
  ⟨fun j hj => by
    refine ⟨fun hA hM => ?_, ?_⟩
    · obtain ⟨a1, s1', m1, r1, e1⟩ := (h1.other j hj).1 hA hM
      obtain ⟨a2, s2', m2, r2, e2⟩ := (h2.other j hj).1 (by rwa [a1]) (by rwa [m1])
      exact ⟨a2.trans a1, s2'.trans s1', m2.trans m1, r2.trans r1, e2.trans e1⟩
    · rcases (h2.other j hj).2 with h0 | hM | ⟨a2, s2', m2, r2, e2⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hM)
      · rcases (h1.other j hj).2 with h0 | hM | ⟨a1, s1', m1, r1, e1⟩
        · exact Or.inl (by rw [a2, h0])
        · exact Or.inr (Or.inl (by rw [m2, hM]))
        · exact Or.inr (Or.inr ⟨a2.trans a1, s2'.trans s1', m2.trans m1, r2.trans r1, e2.trans e1⟩),
   fun hC => h2.cohI (h1.cohI hC)⟩

theorem OtherPubkeyCohPres.to_otherPubkeyLegsEq {mktI : Pubkey} {fData : Ptr} {s s' : SvmState}
    (h : OtherPubkeyCohPres mktI fData s s') : OtherPubkeyLegsEq mktI fData s s' := fun j hj =>
  ⟨(h.other j hj).1, (h.other j hj).2.elim Or.inl fun h2 => h2.elim (Or.inr ∘ Or.inr ∘ Or.inl)
    fun ⟨a, s1, m, _, _⟩ => Or.inr (Or.inr (Or.inr ⟨a.symm, s1.symm, m.symm⟩))⟩

theorem OtherPubkeyCohPres.preserves_coh {mktI : Pubkey} {fData : Ptr} {s s' : SvmState}
    (h : OtherPubkeyCohPres mktI fData s s') {m : Pubkey} (hC : SvmPflMktCoherent m fData s) :
    SvmPflMktCoherent m fData s' := by
  by_cases hm : m = mktI
  · subst hm; exact h.cohI hC
  · exact fun j hj hAct hM => by
      rcases (h.other j hj).2 with h0 | hMktI | ⟨h1, h2, h3, h4, _⟩
      · exact absurd h0 hAct
      · exact absurd (Eq.trans hM.symm hMktI) hm
      · rw [h2, h4]; exact hC j hj (by rwa [← h1]) (by rwa [← h3])

theorem OtherPubkeyCohPres.slot_active_mkt {mktI : Pubkey} {fData slotIdx : Ptr} {s s' : SvmState}
    (h : OtherPubkeyCohPres mktI fData s s') (hIdx : slotIdx.toNat < 8)
    (hPre : let lp := Program.legPtrAt fData slotIdx; s.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s (lp + LegOff.market) = mktI) :
    let lp := Program.legPtrAt fData slotIdx
    s'.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s' (lp + LegOff.market) = mktI := fun hA' => by
  have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  rcases (h.other slotIdx.toNat hIdx).2 with h0 | hM | ⟨h1, _, h3, _, _⟩
  · rw [hU] at h0; exact absurd h0 hA'
  · rwa [hU] at hM
  · rw [hU] at h1 h3; rw [h3]; exact hPre (by rwa [← h1])

theorem OtherPubkeyCohPres.of_memEqOutside_legs {mktI : Pubkey} {fData : Ptr} {s s' : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fData) (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (fData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → ¬ R x) :
    OtherPubkeyCohPres mktI fData s s' :=
  { other := fun j hj =>
      have hAll := legSlot5_of_memEq hf hj fun x hx =>
        hMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hf.1 (legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) hx).1; omega)
          (hDisj x (legPtrAt_inSpan_legs hf (ofNat_lt8 hj) hx))
      ⟨fun _ _ => hAll, Or.inr (Or.inr hAll)⟩,
    cohI := fun hC j hj hAct hM => by
      have ⟨a, sd, m, r, _⟩ := legSlot5_of_memEq hf hj fun x hx =>
        hMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hf.1 (legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) hx).1; omega)
          (hDisj x (legPtrAt_inSpan_legs hf (ofNat_lt8 hj) hx))
      rw [sd, r]; exact hC j hj (by rwa [← a]) (by rwa [← m]) }

theorem OtherPubkeyCohPres.of_slotUntouched {mktI : Pubkey} {fData slotIdx : Ptr} {s s' : SvmState}
    (_hIdx : slotIdx.toNat < 8)
    (hOth : ∀ j < 8, j ≠ slotIdx.toNat → Leg5FieldsEq fData s s' j)
    (hPre : let lp := Program.legPtrAt fData slotIdx; s.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s (lp + LegOff.market) = mktI)
    (hPost : let lp := Program.legPtrAt fData slotIdx; s'.readU8 (lp + LegOff.active) = 0 ∨ readPubkey s' (lp + LegOff.market) = mktI)
    (hSlotCoh : SvmPflMktCoherent mktI fData s →
      let lp := Program.legPtrAt fData slotIdx
      s'.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s' (lp + LegOff.market) = mktI →
      (s'.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ s'.readU64 (lp + LegOff.rawBasis) = 0) ∨
      ((s'.readU8 (lp + LegOff.side) = SIDE_LONG ∨ s'.readU8 (lp + LegOff.side) = SIDE_SHORT) ∧
        0 < (s'.readU64 (lp + LegOff.rawBasis)).toNat)) :
    OtherPubkeyCohPres mktI fData s s' :=
  have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  { other := fun j hj => by
      by_cases hjs : j = slotIdx.toNat
      · subst hjs; rw [hU]; exact ⟨fun hA hNe => absurd (hPre hA) hNe, hPost.elim Or.inl (Or.inr ∘ Or.inl)⟩
      · have hEq := hOth j hj hjs; exact ⟨fun _ _ => hEq, Or.inr (Or.inr hEq)⟩,
    cohI := fun hC j hj hAct hM => by
      by_cases hjs : j = slotIdx.toNat
      · subst hjs; rw [hU] at hAct hM ⊢; exact hSlotCoh hC hAct hM
      · obtain ⟨a, sd, m, r, _⟩ := hOth j hj hjs; rw [sd, r]; exact hC j hj (by rwa [← a]) (by rwa [← m]) }

private abbrev OCohPair (mktI : Pubkey) (f1 f2 : Ptr) (s s' : SvmState) : Prop :=
  OtherPubkeyCohPres mktI f1 s s' ∧ OtherPubkeyCohPres mktI f2 s s'

private theorem OCohPair.refl (mktI : Pubkey) (f1 f2 : Ptr) (s : SvmState) : OCohPair mktI f1 f2 s s :=
  ⟨OtherPubkeyCohPres.refl _ _ _, OtherPubkeyCohPres.refl _ _ _⟩

private theorem OCohPair.symm {mktI : Pubkey} {f1 f2 : Ptr} {s s' : SvmState} (h : OCohPair mktI f1 f2 s s') :
    OCohPair mktI f2 f1 s s' := ⟨h.2, h.1⟩

private theorem OCohPair.trans {mktI : Pubkey} {f1 f2 : Ptr} {s s1 s2 : SvmState}
    (h1 : OCohPair mktI f1 f2 s s1) (h2 : OCohPair mktI f1 f2 s1 s2) : OCohPair mktI f1 f2 s s2 :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem otherPubkeyCohPres_hdr_disj {fData : Ptr} (hf : PflPtrValid fData) {o w : UInt64}
    (ho : o.toNat + w.toNat ≤ PflOff.headerSize.toNat) {x : UInt64} (hH : inSpan (fData + o) w x) :
    ¬ inSpan (fData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x := fun hL => by
  have hDisj : spansDisjoint (fData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) fData PflOff.headerSize := by
    have hNW := hf.off_noWrap (off := PflOff.headerSize) (w := 832) (by decide) (by decide)
    have : (PflOff.size - PflOff.headerSize).toNat = 832 := rfl; have : PflOff.headerSize.toNat = 144 := rfl
    unfold spansDisjoint; rw [hNW.1]; right; omega
  exact not_inSpan_of_spansDisjoint hDisj ((pfl_hdrValid hf).inSpan_sub ho hH) hL

private theorem otherPubkeyCohPres_accMem {mktI : Pubkey} {f1 f2 : Ptr} {s s' : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (hAcc : AccMemUnchanged s s') :
    OCohPair mktI f1 f2 s s' :=
  ⟨OtherPubkeyCohPres.of_memEqOutside_legs hf1 hAcc.to_memStackOr (fun _ _ h => h),
   OtherPubkeyCohPres.of_memEqOutside_legs hf2 hAcc.to_memStackOr (fun _ _ h => h)⟩

private theorem syncLeg_disj_other_c {fData slotIdx : Ptr} (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    {j : Nat} (hj : j < 8) (hne : j ≠ slotIdx.toNat) {x : UInt64}
    (hx : inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x) :
    ¬ SyncLegFootprint fData slotIdx x := fun hSy => by
  have hL := legPtrAt_inSpan_legs hf (ofNat_lt8 hj) hx
  rcases hSy with h | h | h | h | h
  · exact otherPubkeyCohPres_hdr_disj hf (by decide) h hL
  · exact otherPubkeyCohPres_hdr_disj hf (by decide) h hL
  · exact otherPubkeyCohPres_hdr_disj hf (by decide) h hL
  · exact otherPubkeyCohPres_hdr_disj hf (by decide) h hL
  · exact spansDisjoint_elim (legPtrAt_disj_slots hf (ofNat_lt8 hj) hIdx (fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))) hx h

private theorem settleRefresh_in_sync {dData mData fData fX slotIdx : Ptr} {x : UInt64}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (_hfX : PflPtrValid fX)
    (hDFX : spansDisjoint dData DexOff.size fX PflOff.size)
    (hMFX : spansDisjoint mData MktOff.size fX PflOff.size)
    (hx : inSpan fX PflOff.size x)
    (hSF : SettleRefreshFootprint dData mData fData slotIdx false x) : SyncLegFootprint fData slotIdx x := by
  have elimD : ∀ {o w : UInt64}, inSpan (dData + o) w x → o.toNat + w.toNat ≤ DexOff.size.toNat → False :=
    fun h hw => not_inSpan_of_spansDisjoint hDFX hx (hd.inSpan_sub hw h)
  have elimM : ∀ {o w : UInt64}, inSpan (mData + o) w x → o.toNat + w.toNat ≤ MktOff.size.toNat → False :=
    fun h hw => not_inSpan_of_spansDisjoint hMFX hx (hm.inSpan_sub hw h)
  rcases hSF with h | h | h | h | h | h | h | h | h | ⟨hF, _⟩ | hSy
  · exact False.elim (elimD h (by decide))
  · exact False.elim (elimM h (by decide))
  · exact False.elim (elimM h (by decide))
  · exact False.elim (elimM h (by decide))
  · exact False.elim (elimM h (by decide))
  · exact False.elim (elimD h (by decide))
  · exact False.elim (elimD h (by decide))
  · exact False.elim (elimM h (by decide))
  · exact False.elim (elimM h (by decide))
  · cases hF
  · exact hSy

theorem otherPubkeyCohPres_settle {dData mData fData fOth slotIdx curSlot sf : Ptr} {mktI : Pubkey}
    {s s' : SvmState} (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hfO : PflPtrValid fOth)
    (hIdx : slotIdx.toNat < 8) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hDFO : spansDisjoint dData DexOff.size fOth PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hMFO : spansDisjoint mData MktOff.size fOth PflOff.size)
    (hFO : spansDisjoint fData PflOff.size fOth PflOff.size) (hSp : StackRoom s 56)
    (hPre : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 → readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktI)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false s = .ok sf s') :
    OCohPair mktI fData fOth s s' ∧ StackStep s s' 56 := by
  have hSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf false s s' hd hm hf hIdx hDM hDF hMF hSp hok
  have hSlot := settleAndRefreshLeg_preserves_slot_fields hd hm hf hIdx hDM hDF hMF hSp hok
  have hSide := settleAndRefreshLeg_preserves_svm_side hd hm hf hIdx hDM hDF hMF hSp hok
  have hOthJ : ∀ j < 8, j ≠ slotIdx.toNat → Leg5FieldsEq fData s s' j := fun j hj hne =>
    legSlot5_of_memEq hf hj fun x hx =>
      hSpec.1 x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hf.1 (legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) hx).1; omega)
        fun hSF => syncLeg_disj_other_c hf hIdx hj hne hx (settleRefresh_in_sync hd hm hf hDF hMF (legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) hx) hSF)
  exact ⟨⟨OtherPubkeyCohPres.of_slotUntouched hIdx hOthJ hPre (by
      by_cases hA : s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = 0
      · exact Or.inl hA
      · exact Or.inr (by rw [hSlot.2.2.1]; exact hPre (by rwa [← hSlot.1])))
      (fun hC hA' hM' => by
        have hR := hSide.2.2.2.2.2.2.2.2.2 mktI hC slotIdx.toNat hIdx (by rwa [UInt64.ofNat_toNat]) (by rwa [UInt64.ofNat_toNat])
        rwa [UInt64.ofNat_toNat] at hR),
    OtherPubkeyCohPres.of_memEqOutside_legs hfO hSpec.1 fun x hx hSF => by
      have hxf := hfO.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx
      exact spansDisjoint_elim hFO (PflMutableFootprint.subset_pfl hf (syncLegFootprint_sub_pflMut hf hIdx (settleRefresh_in_sync hd hm hfO hDFO hMFO hxf hSF))) hxf⟩, hSpec.2.1⟩

private theorem otherPubkeyCohPres_legRaw_common {mData fData fOth slotIdx : Ptr} {mktI : Pubkey}
    {s s' : SvmState} (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hfO : PflPtrValid fOth)
    (hIdx : slotIdx.toNat < 8) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hMFO : spansDisjoint mData MktOff.size fOth PflOff.size) (hFO : spansDisjoint fData PflOff.size fOth PflOff.size)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr (LegRawFootprint mData fData slotIdx)))
    (hPre : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 → readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktI)
    (hPost : s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = 0 ∨ readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) = mktI)
    (hSlotCoh : SvmPflMktCoherent mktI fData s →
      s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 →
      readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) = mktI →
      (s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∧
        s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0) ∨
      ((s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_LONG ∨
        s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_SHORT) ∧
        0 < (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)) :
    OCohPair mktI fData fOth s s' := by
  have hDisjSy : ∀ {fX} (hfX : PflPtrValid fX), spansDisjoint mData MktOff.size fX PflOff.size →
      (∀ x, inSpan fX PflOff.size x → LegRawFootprint mData fData slotIdx x → SyncLegFootprint fData slotIdx x) :=
    fun hfX hMFX x hx hLR => hLR.elim (fun hM => False.elim (spansDisjoint_elim hMFX (hm.inSpan_sub (by decide) hM) hx)) id
  have hOthJ : ∀ j < 8, j ≠ slotIdx.toNat → Leg5FieldsEq fData s s' j := fun j hj hne =>
    legSlot5_of_memEq hf hj fun x hx =>
      hMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hf.1 (legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) hx).1; omega)
        fun hLR => syncLeg_disj_other_c hf hIdx hj hne hx (hDisjSy hf hMF x (legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) hx) hLR)
  exact ⟨OtherPubkeyCohPres.of_slotUntouched hIdx hOthJ hPre hPost hSlotCoh,
    OtherPubkeyCohPres.of_memEqOutside_legs hfO hMem fun x hx hLR => by
      have hxf := hfO.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx
      exact spansDisjoint_elim hFO (PflMutableFootprint.subset_pfl hf (syncLegFootprint_sub_pflMut hf hIdx (hDisjSy hfO hMFO x hxf hLR))) hxf⟩

private theorem otherPubkeyCohPres_findOrAlloc {fData fOth mktKeyPtr mid slot : Ptr} {mktI : Pubkey} {s s' : SvmState}
    (hf : PflPtrValid fData) (hfO : PflPtrValid fOth) (hFO : spansDisjoint fData PflOff.size fOth PflOff.size)
    (hmNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64) (hDisjMK : spansDisjoint fData PflOff.size mktKeyPtr 32)
    (hMktI : readPubkey s mktKeyPtr = mktI)
    (hok : Program.findOrAllocLegSlot fData mktKeyPtr mid s = .ok slot s') :
    slot.toNat < 8 ∧ readPubkey s' (Program.legPtrAt fData slot + LegOff.market) = mktI ∧
    OCohPair mktI fData fOth s s' ∧ s'.stackSp = s.stackSp := by
  have hSpec := findOrAllocLegSlot_spec fData mktKeyPtr mid slot s s' hf hok
  have hProps := findOrAllocLegSlot_leg_props fData mktKeyPtr mid slot s s' hf hok
  have hPr := findOrAllocLegSlot_preserves_svm_side hf hmNW hDisjMK hok
  have hIdx := hSpec.1; have hMkt' : readPubkey s' (Program.legPtrAt fData slot + LegOff.market) = mktI := hPr.2.1.trans hMktI
  have hMem : memEqOutside s'.mem s.mem (MemStackOr fun x => inSpan (Program.legPtrAt fData slot) PflOff.legStride x) :=
    memEqOutside_weaken hSpec.2.2 fun _ h => Or.inr h
  have hOthJ : ∀ j < 8, j ≠ slot.toNat → Leg5FieldsEq fData s s' j := fun j hj hne =>
    legSlot5_of_memEq hf hj fun x hx =>
      hMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hf.1 (legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) hx).1; omega)
        fun hIn => spansDisjoint_elim (legPtrAt_disj_slots hf (ofNat_lt8 hj) hIdx (fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))) hx hIn
  have hPre : s.readU8 (Program.legPtrAt fData slot + LegOff.active) ≠ 0 → readPubkey s (Program.legPtrAt fData slot + LegOff.market) = mktI := by
    rcases hProps.2.2.2 with rfl | ⟨hA0, _⟩
    · intro _; exact hMkt'
    · intro hA; exact absurd hA0 hA
  exact ⟨hIdx, hMkt', ⟨OtherPubkeyCohPres.of_slotUntouched hIdx hOthJ hPre (Or.inr hMkt')
      (fun hC hA' hM' => by
        have hR := hPr.2.2.2.2.2.2 mktI hC slot.toNat hIdx (by rwa [UInt64.ofNat_toNat]) (by rwa [UInt64.ofNat_toNat])
        rwa [UInt64.ofNat_toNat] at hR),
    OtherPubkeyCohPres.of_memEqOutside_legs hfO hMem fun x hx hIn =>
      spansDisjoint_elim hFO (legPtrAt_inSpan_pfl hf hIdx hIn) (hfO.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx)⟩, hSpec.2.1⟩

theorem otherPubkeyCohPres_free {fData fOth slotIdx : Ptr} {mktI : Pubkey} {s s' : SvmState}
    (hf : PflPtrValid fData) (hfO : PflPtrValid fOth) (hIdx : slotIdx.toNat < 8) (hFO : spansDisjoint fData PflOff.size fOth PflOff.size)
    (hPre : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 → readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktI)
    (hok : Program.freeLegIfEmpty fData slotIdx s = .ok () s') :
    OCohPair mktI fData fOth s s' := by
  have ⟨hM, _, _⟩ := kernel_freeLegIfEmpty_spec fData slotIdx s s' hf hIdx hok
  have hSt := kernel_freeLegIfEmpty_state fData slotIdx s s' hf hIdx hok
  have hMem : memEqOutside s'.mem s.mem (MemStackOr (FreeLegFootprint fData slotIdx)) := memEqOutside_weaken hM fun _ h => Or.inr h
  have hOthJ : ∀ j < 8, j ≠ slotIdx.toNat → Leg5FieldsEq fData s s' j := fun j hj hne =>
    legSlot5_of_memEq hf hj fun x hx =>
      hMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hf.1 (legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) hx).1; omega)
        fun hIn => spansDisjoint_elim (legPtrAt_disj_slots hf (ofNat_lt8 hj) hIdx (fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))) hx hIn
  have hPost : s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = 0 ∨ readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) = mktI := by
    rcases hSt with rfl | ⟨_, _, hA0⟩
    · by_cases hA : s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = 0; exact Or.inl hA; exact Or.inr (hPre hA)
    · exact Or.inl hA0
  have hCoh : SvmPflMktCoherent mktI fData s → s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 →
      readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) = mktI →
      (s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∧ s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0) ∨
      ((s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_LONG ∨ s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_SHORT) ∧
        0 < (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat) :=
    fun hC hA' hM' => by
      rcases hSt with rfl | ⟨_, _, hA0⟩
      · have hR := hC slotIdx.toNat hIdx (by rwa [UInt64.ofNat_toNat]) (by rwa [UInt64.ofNat_toNat]); rwa [UInt64.ofNat_toNat] at hR
      · exact absurd hA0 hA'
  exact ⟨OtherPubkeyCohPres.of_slotUntouched hIdx hOthJ hPre hPost hCoh,
    OtherPubkeyCohPres.of_memEqOutside_legs hfO hMem fun x hx hIn =>
      spansDisjoint_elim hFO (legPtrAt_inSpan_pfl hf hIdx hIn) (hfO.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx)⟩

private theorem otherPubkeyCohPres_spread {mData fA fB qty execPrice : Ptr} {clamp : Bool}
    {mktI : Pubkey} {s s' : SvmState}
    (hfA : PflPtrValid fA) (hfB : PflPtrValid fB) (hAB : spansDisjoint fA PflOff.size fB PflOff.size)
    (hSp : StackRoom s 16) (hok : Program.applyExecSpread mData fA fB qty execPrice clamp s = .ok () s') :
    OCohPair mktI fA fB s s' ∧ StackStep s s' 16 := by
  have ⟨hM, hSt, _⟩ := kernel_applyExecSpread_spec mData fA fB qty execPrice clamp s s' hfA hfB hAB hSp hok
  refine ⟨⟨OtherPubkeyCohPres.of_memEqOutside_legs hfA hM fun x hx h => h.elim
      (fun hA => otherPubkeyCohPres_hdr_disj hfA (by decide) hA hx)
      (fun hB => spansDisjoint_elim hAB (hfA.inSpan_sub (by decide) hx) (hfB.inSpan_sub (by decide) hB)),
    OtherPubkeyCohPres.of_memEqOutside_legs hfB hM fun x hx h => h.elim
      (fun hA => spansDisjoint_elim hAB (hfA.inSpan_sub (by decide) hA) (hfB.inSpan_sub (by decide) hx))
      (fun hB => otherPubkeyCohPres_hdr_disj hfB (by decide) hB hx)⟩, hSt⟩

private theorem otherPubkeyCohPres_bilateral {mData fLData fSData slotL slotS qty redL redS curSlot : Ptr}
    {req : Bool} {mktI : Pubkey} {s s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size) (hSp : StackRoom s 112)
    (hPreL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 → readPubkey s (Program.legPtrAt fLData slotL + LegOff.market) = mktI)
    (hPreS : s.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 → readPubkey s (Program.legPtrAt fSData slotS + LegOff.market) = mktI)
    (hok : Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot req s = .ok () s') :
    OCohPair mktI fLData fSData s s' ∧ StackStep s s' 112 := by
  have hPost := kernel_bilateralReduceCore_spec mData fLData fSData slotL slotS qty redL redS curSlot req s s' hm hfL hfS hIdxL hIdxS hMFL hMFS hLS hSp hok
  have ⟨hML, hMS⟩ : readPubkey s' (Program.legPtrAt fLData slotL + LegOff.market) = readPubkey s (Program.legPtrAt fLData slotL + LegOff.market) ∧
      readPubkey s' (Program.legPtrAt fSData slotS + LegOff.market) = readPubkey s (Program.legPtrAt fSData slotS + LegOff.market) := by
    unfold Program.bilateralReduceCore at hok
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok; have ⟨_, hok⟩ := bind_require_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hDa, hok⟩
    have ⟨_, hAccA, hStA⟩ := deriveAdlU64_spec _ _ _ s sa (hSp.mono (by omega)) hDa
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hDb, hok⟩
    have ⟨_, hAccB, hStB⟩ := deriveAdlU64_spec _ _ _ sa sb ((hStA.room_after (need := 104) hSp).mono (by omega)) hDb
    have hSpB : StackRoom sb 96 := (hStA.trans hStB).room_after (need := 96) hSp
    have hAfter : ∀ {adlL' adlS' : UInt64} {sc : SvmState}, AccMemUnchanged s sc → StackRoom sc 80 →
        (do storeU64 mData MktOff.oiLong (s.readU64 (mData + MktOff.oiLong) - qty); storeU64 mData MktOff.oiShort (s.readU64 (mData + MktOff.oiShort) - qty)
            storeU64 mData MktOff.rawBasisLong (s.readU64 (mData + MktOff.rawBasisLong) - redL); storeU64 mData MktOff.rawBasisShort (s.readU64 (mData + MktOff.rawBasisShort) - redS)
            storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
            Program.debitLegRaw mData fLData slotL redL curSlot; Program.debitLegRaw mData fSData slotS redS curSlot) sc = .ok () s' →
        readPubkey s' (Program.legPtrAt fLData slotL + LegOff.market) = readPubkey s (Program.legPtrAt fLData slotL + LegOff.market) ∧
        readPubkey s' (Program.legPtrAt fSData slotS + LegOff.market) = readPubkey s (Program.legPtrAt fSData slotS + LegOff.market) := by
      intro adlL' adlS' sc hAccC hSpC hTail
      have hStM : ∀ {fX slotX} (hfX : PflPtrValid fX) (hIdxX : slotX.toNat < 8) (hMFX : spansDisjoint mData MktOff.size fX PflOff.size)
          {o v : UInt64} {st1 st2 : SvmState}, o.toNat + 8 ≤ MktOff.size.toNat → storeU64 mData o v st1 = .ok () st2 →
          readPubkey st2 (Program.legPtrAt fX slotX + LegOff.market) = readPubkey st1 (Program.legPtrAt fX slotX + LegOff.market) ∧ st2.stackSp = st1.stackSp := by
        intro fX slotX hfX hIdxX hMFX o v st1 st2 ho hw; rw [storeU64_ok_iff] at hw; subst st2; have hLpX := legPtrAt_spanValid hfX hIdxX
        exact ⟨readPubkey_writeU64_outside (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 (hLpX.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
          fun x hx hM => spansDisjoint_elim hMFX (hm.inSpan_sub ho hx) (legPtrAt_inSpan_pfl hfX hIdxX (hLpX.inSpan_sub (by decide) hM)), rfl⟩
      rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sd1, hW1, hTail⟩; rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sd2, hW2, hTail⟩
      rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sd3, hW3, hTail⟩; rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sd4, hW4, hTail⟩
      rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sd5, hW5, hTail⟩; rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sd, hW6, hTail⟩
      rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, se, hDebL, hDebS⟩
      have hMk6 : ∀ {fX slotX} (hfX : PflPtrValid fX) (hIdxX : slotX.toNat < 8) (hMFX : spansDisjoint mData MktOff.size fX PflOff.size),
          readPubkey sd (Program.legPtrAt fX slotX + LegOff.market) = readPubkey s (Program.legPtrAt fX slotX + LegOff.market) := fun hfX hIdxX hMFX => by
        have hLpX := legPtrAt_spanValid hfX hIdxX
        have hPreC := readPubkey_eq_of_memEqRange (hLpX.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
          fun x hx => hAccC x fun hlt => by have := Nat.le_trans hfX.1 (legPtrAt_inSpan_pfl hfX hIdxX (hLpX.inSpan_sub (by decide) hx)).1; omega
        exact (hStM hfX hIdxX hMFX (by decide) hW6).1.trans <| (hStM hfX hIdxX hMFX (by decide) hW5).1.trans <|
              (hStM hfX hIdxX hMFX (by decide) hW4).1.trans <| (hStM hfX hIdxX hMFX (by decide) hW3).1.trans <|
              (hStM hfX hIdxX hMFX (by decide) hW2).1.trans <| (hStM hfX hIdxX hMFX (by decide) hW1).1.trans hPreC
      have hSpEq : sd.stackSp = sc.stackSp :=
        (hStM hfL hIdxL hMFL (by decide) hW6).2.trans <| (hStM hfL hIdxL hMFL (by decide) hW5).2.trans <|
        (hStM hfL hIdxL hMFL (by decide) hW4).2.trans <| (hStM hfL hIdxL hMFL (by decide) hW3).2.trans <|
        (hStM hfL hIdxL hMFL (by decide) hW2).2.trans (hStM hfL hIdxL hMFL (by decide) hW1).2
      have hSpD : StackRoom sd 80 := by unfold StackRoom at hSpC ⊢; rwa [hSpEq]
      have ⟨hMDebL, hStDebL, _, _, _, _, _, _, _, _⟩ := kernel_debitLegRaw_spec mData fLData slotL redL curSlot sd se hm hfL hIdxL hMFL (hSpD.mono (by omega)) hDebL
      have hSpE : StackRoom se 40 := hStDebL.room_after (need := 40) hSpD
      have hML_se := (debitLegRaw_preserves_market hm hfL hIdxL hMFL (hSpD.mono (by omega)) hDebL).trans (hMk6 hfL hIdxL hMFL)
      have hMS_se : readPubkey se (Program.legPtrAt fSData slotS + LegOff.market) = readPubkey s (Program.legPtrAt fSData slotS + LegOff.market) := by
        have hLpS := legPtrAt_spanValid hfS hIdxS
        exact (readPubkey_eq_of_memEqRange (hLpS.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1 fun x hx => hMDebL x fun hm2 =>
          hm2.elim (fun hlt => by have := Nat.le_trans hfS.1 (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (by decide) hx)).1; omega)
            fun hLR => hLR.elim (fun hM => spansDisjoint_elim hMFS (hm.inSpan_sub (by decide) hM) (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (by decide) hx)))
              (fun hSy => spansDisjoint_elim hLS (PflMutableFootprint.subset_pfl hfL (syncLegFootprint_sub_pflMut hfL hIdxL hSy)) (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (by decide) hx)))).trans (hMk6 hfS hIdxS hMFS)
      have ⟨hMDebS, _, _, _, _, _, _, _, _, _⟩ := kernel_debitLegRaw_spec mData fSData slotS redS curSlot se s' hm hfS hIdxS hMFS hSpE hDebS
      have hML_s' : readPubkey s' (Program.legPtrAt fLData slotL + LegOff.market) = readPubkey se (Program.legPtrAt fLData slotL + LegOff.market) := by
        have hLpL := legPtrAt_spanValid hfL hIdxL
        exact readPubkey_eq_of_memEqRange (hLpL.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1 fun x hx => hMDebS x fun hm2 =>
          hm2.elim (fun hlt => by have := Nat.le_trans hfL.1 (legPtrAt_inSpan_pfl hfL hIdxL (hLpL.inSpan_sub (by decide) hx)).1; omega)
            fun hLR => hLR.elim (fun hM => spansDisjoint_elim hMFL (hm.inSpan_sub (by decide) hM) (legPtrAt_inSpan_pfl hfL hIdxL (hLpL.inSpan_sub (by decide) hx)))
              (fun hSy => spansDisjoint_elim hLS (legPtrAt_inSpan_pfl hfL hIdxL (hLpL.inSpan_sub (by decide) hx)) (PflMutableFootprint.subset_pfl hfS (syncLegFootprint_sub_pflMut hfS hIdxS hSy)))
      exact ⟨hML_s'.trans hML_se, (debitLegRaw_preserves_market hm hfS hIdxS hMFS hSpE hDebS).trans hMS_se⟩
    have hOneMulChk : ∀ {rL adlV : UInt64} {st : SvmState} {rest : SolanaM Unit}, StackRoom st 8 →
        (if rL > 0 then do let __do_lift ← Math.mulDiv64 rL adlV ADL_ONE; let __r ← SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams; rest else rest) st = .ok () s' →
        ∃ st1, AccMemUnchanged st st1 ∧ StackStep st st1 8 ∧ rest st1 = .ok () s' := fun {rL adlV st rest} hSpSt hIf => by
      rcases ite_sol_cases hIf with h1 | h0
      · rw [bind_ok_iff] at h1; rcases h1 with ⟨v, st1, hM, h1⟩
        have ⟨_, _, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE v st st1 hSpSt hM
        exact ⟨st1, hAcc1, hSt1, (bind_require_ok h1).2⟩
      · exact ⟨st, AccMemUnchanged.refl st, StackStep.refl st 8, h0⟩
    rcases ite_sol_cases hok with hR | hNR
    · obtain ⟨sc1, hAcc1, hSt1, hR1⟩ := hOneMulChk (hSpB.mono (by omega)) hR
      obtain ⟨sc, hAcc2, hSt2, hR2⟩ := hOneMulChk ((hSt1.room_after (need := 88) hSpB).mono (by omega)) hR1
      exact hAfter (hAccA.trans (hAccB.trans (hAcc1.trans hAcc2))) ((hSt1.trans hSt2).room_after (need := 80) hSpB) hR2
    · exact hAfter (hAccA.trans hAccB) (hSpB.mono (by omega)) hNR
  have hDisjSide : ∀ {f1 f2 slot1 slot2} (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
      (hIdx1 : slot1.toNat < 8) (hIdx2 : slot2.toNat < 8) (hMF1 : spansDisjoint mData MktOff.size f1 PflOff.size)
      (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hMem : memEqOutside s'.mem s.mem (MemStackOr (BilateralReduceFootprint mData f1 f2 slot1 slot2)))
      (j : Nat) (hj : j < 8) (hne : j ≠ slot1.toNat), Leg5FieldsEq f1 s s' j := fun hf1 hf2 hIdx1 hIdx2 hMF1 h12 hMem j hj hne =>
    legSlot5_of_memEq hf1 hj fun x hx =>
      hMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hf1.1 (legPtrAt_inSpan_pfl hf1 (ofNat_lt8 hj) hx).1; omega)
        fun hBR => by
          have hP := legPtrAt_inSpan_pfl hf1 (ofNat_lt8 hj) hx
          rcases hBR with hM | hM | hM | hM | hM | hM | ⟨hM | hSy⟩ | ⟨hM | hSy⟩
          · exact spansDisjoint_elim hMF1 (hm.inSpan_sub (by decide) hM) hP
          · exact spansDisjoint_elim hMF1 (hm.inSpan_sub (by decide) hM) hP
          · exact spansDisjoint_elim hMF1 (hm.inSpan_sub (by decide) hM) hP
          · exact spansDisjoint_elim hMF1 (hm.inSpan_sub (by decide) hM) hP
          · exact spansDisjoint_elim hMF1 (hm.inSpan_sub (by decide) hM) hP
          · exact spansDisjoint_elim hMF1 (hm.inSpan_sub (by decide) hM) hP
          · exact spansDisjoint_elim hMF1 (hm.inSpan_sub (by decide) hM) hP
          · exact syncLeg_disj_other_c hf1 hIdx1 hj hne hx hSy
          · exact spansDisjoint_elim hMF1 (hm.inSpan_sub (by decide) hM) hP
          · exact spansDisjoint_elim h12 hP (PflMutableFootprint.subset_pfl hf2 (syncLegFootprint_sub_pflMut hf2 hIdx2 hSy))
  have hMemSymm : memEqOutside s'.mem s.mem (MemStackOr (BilateralReduceFootprint mData fSData fLData slotS slotL)) :=
    memEqOutside_weaken hPost.memOut fun _ hm2 => hm2.elim Or.inl fun h => by
      rcases h with a | a | a | a | a | a | a | a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr a)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))
  have hCohSlot : ∀ {fX} {slotX redX : Ptr} (hIdxX : slotX.toNat < 8)
      (hActEq : s'.readU8 (Program.legPtrAt fX slotX + LegOff.active) = s.readU8 (Program.legPtrAt fX slotX + LegOff.active))
      (hMktEq : readPubkey s' (Program.legPtrAt fX slotX + LegOff.market) = readPubkey s (Program.legPtrAt fX slotX + LegOff.market))
      (hR' : s'.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) = s.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) - redX)
      (hS' : s'.readU8 (Program.legPtrAt fX slotX + LegOff.side) =
        if s.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) - redX == 0 then SIDE_FLAT else s.readU8 (Program.legPtrAt fX slotX + LegOff.side))
      (hRedLe : redX.toNat ≤ (s.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis)).toNat)
      (hC : SvmPflMktCoherent mktI fX s) (hA' : s'.readU8 (Program.legPtrAt fX slotX + LegOff.active) ≠ 0)
      (hM' : readPubkey s' (Program.legPtrAt fX slotX + LegOff.market) = mktI),
      (s'.readU8 (Program.legPtrAt fX slotX + LegOff.side) = SIDE_FLAT ∧ s'.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) = 0) ∨
      ((s'.readU8 (Program.legPtrAt fX slotX + LegOff.side) = SIDE_LONG ∨ s'.readU8 (Program.legPtrAt fX slotX + LegOff.side) = SIDE_SHORT) ∧
        0 < (s'.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis)).toNat) :=
    fun {fX slotX redX} hIdxX hActEq hMktEq hR' hS' hRedLe hC hA' hM' => by
      have hOld := hC slotX.toNat hIdxX (by rw [UInt64.ofNat_toNat, ← hActEq]; exact hA') (by rw [UInt64.ofNat_toNat]; exact hMktEq ▸ hM')
      rw [UInt64.ofNat_toNat] at hOld; rw [hS', hR']
      by_cases hz : (s.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) - redX == 0) = true
      · simp only [hz, ↓reduceIte, true_and]; exact Or.inl (beq_iff_eq.mp hz)
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        have hSubPos : 0 < (s.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) - redX).toNat :=
          Nat.pos_of_ne_zero fun h => hz (beq_iff_eq.mpr (UInt64.toNat_inj.mp h))
        have hPos : (s.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis)).toNat ≠ 0 := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hRedLe)] at hSubPos; omega
        rcases hOld with ⟨_, h0⟩ | ⟨hLS', _⟩
        · exact absurd (by rw [h0]; rfl) hPos
        · exact Or.inr ⟨hLS', hSubPos⟩
  exact ⟨⟨OtherPubkeyCohPres.of_slotUntouched hIdxL (hDisjSide hfL hfS hIdxL hIdxS hMFL hLS hPost.memOut) hPreL
            (by by_cases hA : s'.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = 0; exact Or.inl hA; exact Or.inr (by rw [hML]; exact hPreL (by rwa [← hPost.idL'.1])))
            (hCohSlot hIdxL hPost.idL'.1 hML hPost.rLegL' hPost.sideL' hPost.redLLeLeg),
          OtherPubkeyCohPres.of_slotUntouched hIdxS (hDisjSide hfS hfL hIdxS hIdxL hMFS (spansDisjoint_symm hLS) hMemSymm) hPreS
            (by by_cases hA : s'.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = 0; exact Or.inl hA; exact Or.inr (by rw [hMS]; exact hPreS (by rwa [← hPost.idS'.1])))
            (hCohSlot hIdxS hPost.idS'.1 hMS hPost.rLegS' hPost.sideS' hPost.redSLeLeg)⟩, hPost.st⟩

private theorem otherPubkeyCohPres_store_mkt {mktI : Pubkey} {mData fLData fSData : Ptr}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    {o v : UInt64} (ho : o.toNat + 8 ≤ MktOff.size.toNat) (s : SvmState) :
    OCohPair mktI fLData fSData s (s.writeU64 (mData + o) v) := by
  have hMem : memEqOutside (s.writeU64 (mData + o) v).mem s.mem (MemStackOr fun x => inSpan (mData + o) 8 x) :=
    fun x hx => mem_writeU64_outside_span s _ x v (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun h => hx (Or.inr h)
  exact ⟨OtherPubkeyCohPres.of_memEqOutside_legs hfL hMem fun x hx h => spansDisjoint_elim hMFL (hm.inSpan_sub ho h) (hfL.inSpan_sub (by decide) hx),
         OtherPubkeyCohPres.of_memEqOutside_legs hfS hMem fun x hx h => spansDisjoint_elim hMFS (hm.inSpan_sub ho h) (hfS.inSpan_sub (by decide) hx)⟩

private theorem debitLegRaw_slot_coh {mktI : Pubkey} {mData fData slotIdx rawSub curSlot : Ptr} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 40)
    (hLe : rawSub.toNat ≤ (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hok : Program.debitLegRaw mData fData slotIdx rawSub curSlot s = .ok () s') :
    SvmPflMktCoherent mktI fData s → s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 →
    readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) = mktI →
    (s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∧
      s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0) ∨
    ((s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_LONG ∨
      s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_SHORT) ∧
      0 < (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat) := by
  intro hC hA' hM'
  have ⟨_, _, hR', hS', _, _, hAct', _, _, _⟩ := kernel_debitLegRaw_spec mData fData slotIdx rawSub curSlot s s' hm hf hIdx hMF hSp hok
  have hMktEq := debitLegRaw_preserves_market hm hf hIdx hMF hSp hok
  have hOld := hC slotIdx.toNat hIdx (by rw [UInt64.ofNat_toNat, ← hAct']; exact hA') (by rw [UInt64.ofNat_toNat]; exact hMktEq ▸ hM')
  rw [UInt64.ofNat_toNat] at hOld; rw [hS', hR']
  by_cases hz : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) - rawSub == 0) = true
  · simp only [hz, ↓reduceIte, true_and]; exact Or.inl (beq_iff_eq.mp hz)
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hSubPos : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) - rawSub).toNat :=
      Nat.pos_of_ne_zero fun h => hz (beq_iff_eq.mpr (UInt64.toNat_inj.mp h))
    have hPos : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ≠ 0 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)] at hSubPos; omega
    rcases hOld with ⟨_, h0⟩ | ⟨hLS', _⟩
    · exact absurd (by rw [h0]; rfl) hPos
    · exact Or.inr ⟨hLS', hSubPos⟩

private theorem creditLegRaw_slot_coh {mktI : Pubkey} {mData fData slotIdx : Ptr} {targetSide : UInt8}
    {rawAdd curSlot : Ptr} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 40)
    (hTgtLS : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hCurSide : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∨
      s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = targetSide)
    (hPos : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat + rawAdd.toNat)
    (hok : Program.creditLegRaw mData fData slotIdx targetSide rawAdd curSlot s = .ok () s') :
    SvmPflMktCoherent mktI fData s → s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 →
    readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) = mktI →
    (s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∧
      s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0) ∨
    ((s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_LONG ∨
      s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_SHORT) ∧
      0 < (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat) := by
  intro _ _ _
  have ⟨_, _, hR', hS', _, _, _, _, _, _⟩ := kernel_creditLegRaw_spec mData fData slotIdx targetSide rawAdd curSlot s s' hm hf hIdx hMF hSp hok
  refine Or.inr ⟨?_, by omega⟩
  rw [hS']; rcases hCurSide with hFl | hT
  · simp [hFl]; exact hTgtLS
  · rw [hT]; rcases hTgtLS with rfl | rfl <;> simp

private theorem storeMkt6_coh_and_legs (mktI : Pubkey) {mData fLData fSData slotL slotS : Ptr}
    {oiL' oiS' rL' rS' adlL' adlS' : UInt64} {s14 s15 : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hW6 : (do storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
               storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
               storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS') s14 = .ok () s15) :
    OCohPair mktI fLData fSData s14 s15 ∧ Leg5FieldsEq fLData s14 s15 slotL.toNat ∧
    Leg5FieldsEq fSData s14 s15 slotS.toNat ∧ s15.stackSp = s14.stackSp := by
  have hok := bind_storeU64_ok hW6; have hok := bind_storeU64_ok hok; have hok := bind_storeU64_ok hok
  have hok := bind_storeU64_ok hok; have hok := bind_storeU64_ok hok; rw [storeU64_ok_iff] at hok
  let s14a := s14.writeU64 (mData + MktOff.oiLong) oiL'
  let s14b := s14a.writeU64 (mData + MktOff.oiShort) oiS'
  let s14c := s14b.writeU64 (mData + MktOff.rawBasisLong) rL'
  let s14d := s14c.writeU64 (mData + MktOff.rawBasisShort) rS'
  let s14e := s14d.writeU64 (mData + MktOff.adlLong) adlL'
  have hC : OCohPair mktI fLData fSData s14 s15 := by
    rw [hok]
    exact (otherPubkeyCohPres_store_mkt (mktI := mktI) hm hfL hfS hMFL hMFS (o := MktOff.oiLong) (v := oiL') (by decide) s14).trans <|
      (otherPubkeyCohPres_store_mkt (mktI := mktI) hm hfL hfS hMFL hMFS (o := MktOff.oiShort) (v := oiS') (by decide) s14a).trans <|
      (otherPubkeyCohPres_store_mkt (mktI := mktI) hm hfL hfS hMFL hMFS (o := MktOff.rawBasisLong) (v := rL') (by decide) s14b).trans <|
      (otherPubkeyCohPres_store_mkt (mktI := mktI) hm hfL hfS hMFL hMFS (o := MktOff.rawBasisShort) (v := rS') (by decide) s14c).trans <|
      (otherPubkeyCohPres_store_mkt (mktI := mktI) hm hfL hfS hMFL hMFS (o := MktOff.adlLong) (v := adlL') (by decide) s14d).trans
      (otherPubkeyCohPres_store_mkt (mktI := mktI) hm hfL hfS hMFL hMFS (o := MktOff.adlShort) (v := adlS') (by decide) s14e)
  have hLeg : ∀ {fX slotX : Ptr} (hfX : PflPtrValid fX) (hIdxX : slotX.toNat < 8)
      (hMFX : spansDisjoint mData MktOff.size fX PflOff.size), Leg5FieldsEq fX s14 s15 slotX.toNat := fun {fX slotX} hfX hIdxX hMFX => by
    have hSt1 : ∀ (o v : UInt64), o.toNat + 8 ≤ MktOff.size.toNat → ∀ (st : SvmState),
        Leg5FieldsEq fX st (st.writeU64 (mData + o) v) slotX.toNat := fun o v ho st =>
      legSlot5_of_memEq hfX hIdxX fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
        fun hM => spansDisjoint_elim hMFX (hm.inSpan_sub ho hM) (legPtrAt_inSpan_pfl hfX (ofNat_lt8 hIdxX) hx)
    have q1 := hSt1 MktOff.oiLong oiL' (by decide) s14
    have q2 := hSt1 MktOff.oiShort oiS' (by decide) s14a
    have q3 := hSt1 MktOff.rawBasisLong rL' (by decide) s14b
    have q4 := hSt1 MktOff.rawBasisShort rS' (by decide) s14c
    have q5 := hSt1 MktOff.adlLong adlL' (by decide) s14d
    have q6 := hSt1 MktOff.adlShort adlS' (by decide) s14e
    rw [hok]
    exact ⟨q6.1.trans (q5.1.trans (q4.1.trans (q3.1.trans (q2.1.trans q1.1)))),
      q6.2.1.trans (q5.2.1.trans (q4.2.1.trans (q3.2.1.trans (q2.2.1.trans q1.2.1)))),
      q6.2.2.1.trans (q5.2.2.1.trans (q4.2.2.1.trans (q3.2.2.1.trans (q2.2.2.1.trans q1.2.2.1)))),
      q6.2.2.2.1.trans (q5.2.2.2.1.trans (q4.2.2.2.1.trans (q3.2.2.2.1.trans (q2.2.2.2.1.trans q1.2.2.2.1)))),
      q6.2.2.2.2.trans (q5.2.2.2.2.trans (q4.2.2.2.2.trans (q3.2.2.2.2.trans (q2.2.2.2.2.trans q1.2.2.2.2))))⟩
  exact ⟨hC, hLeg hfL hIdxL hMFL, hLeg hfS hIdxS hMFS, by rw [hok]; rfl⟩

private theorem accMemUnchanged_stackWrite64 (b o v : UInt64) (st : SvmState)
    (hb : b.toNat + 40 ≤ STACK_MEM_HI.toNat) (ho : o.toNat + 8 ≤ 40) :
    AccMemUnchanged st (st.writeU64 (b + o) v) := fun x hx =>
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  mem_writeU64_outside_span st (b + o) x v (by rw [u64_add_toNat_noWrap (by omega)]; omega)
    fun hIn => by unfold inSpan at hIn; rw [u64_add_toNat_noWrap (by omega), h8] at hIn; omega

private theorem accMemUnchanged_stackWrite8 (b o : UInt64) (v : UInt8) (st : SvmState)
    (hb : b.toNat + 40 ≤ STACK_MEM_HI.toNat) (ho : o.toNat + 1 ≤ 40) :
    AccMemUnchanged st (st.writeU8 (b + o) v) := fun x hx =>
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  mem_writeU8_ne st (b + o) x v fun he => by
    have := congrArg UInt64.toNat he; rw [u64_add_toNat_noWrap (by omega)] at this; omega

private theorem readU8_writeU64_same_c (s : SvmState) (p v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).readU8 p = v.toUInt8 := by
  have hNe : ∀ k : UInt64, 0 < k.toNat → k.toNat < 8 → p + k ≠ p := fun k hk1 hk2 heq => by
    have hAdd : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hNat := congrArg UInt64.toNat heq; rw [hAdd] at hNat; omega
  have hNe41 : p + 4 + 1 ≠ p := by rw [UInt64.add_assoc]; exact hNe 5 (by decide) (by decide)
  have hNe42 : p + 4 + 2 ≠ p := by rw [UInt64.add_assoc]; exact hNe 6 (by decide) (by decide)
  have hNe421 : p + 4 + 2 + 1 ≠ p := by rw [UInt64.add_assoc, UInt64.add_assoc]; exact hNe 7 (by decide) (by decide)
  have hNe21 : p + 2 + 1 ≠ p := by rw [UInt64.add_assoc]; exact hNe 3 (by decide) (by decide)
  unfold SvmState.readU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [beq_eq_false_iff_ne.mpr (hNe 1 (by decide) (by decide)).symm, beq_eq_false_iff_ne.mpr (hNe 2 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 4 (by decide) (by decide)).symm, beq_eq_false_iff_ne.mpr hNe41.symm,
    beq_eq_false_iff_ne.mpr hNe42.symm, beq_eq_false_iff_ne.mpr hNe421.symm,
    beq_eq_false_iff_ne.mpr hNe21.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  apply UInt8.toNat_inj.mp; change ((v.toNat % 2 ^ 32) % 2 ^ 16) % 2 ^ 8 = v.toNat % 2 ^ 8
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 16), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32)]

private theorem legSlot5_of_memEqOut {fData slotIdx : Ptr} {s s' : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (fData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → ¬ R x) :
    Leg5FieldsEq fData s s' slotIdx.toNat :=
  legSlot5_of_memEq hf hIdx fun x hx =>
    hMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hf.1 (legPtrAt_inSpan_pfl hf (ofNat_lt8 hIdx) hx).1; omega)
      (hDisj x (legPtrAt_inSpan_legs hf (ofNat_lt8 hIdx) hx))

theorem otherPubkeyCohPres_tradeCore (mktI : Pubkey) {dData mData fLData fSData argsPtr : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size) (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hmNW : (s.readU64 (argsPtr + 0)).toNat + 32 ≤ 2 ^ 64) (hMkHi : STACK_MEM_HI.toNat ≤ (s.readU64 (argsPtr + 0)).toNat)
    (hDisjMKL : spansDisjoint fLData PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKS : spansDisjoint fSData PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (hMktI : readPubkey s (s.readU64 (argsPtr + 0)) = mktI)
    (hSp : StackRoom s (tradeCoreStackNeed (s.readU8 (argsPtr + 8))))
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    OCohPair mktI fLData fSData s s' := by
  let mktKeyPtr := s.readU64 (argsPtr + 0); let mode := s.readU8 (argsPtr + 8)
  let allowWideClose := s.readU8 (argsPtr + 9); let qty := s.readU64 (argsPtr + 16)
  let execPrice := s.readU64 (argsPtr + 24); let freshCtx := s.readU64 (argsPtr + 32)
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have hNeedGe41 : 41 ≤ tradeCoreStackNeed (s.readU8 (argsPtr + 8)) := by unfold tradeCoreStackNeed; split <;> omega
  have ⟨_, hAccClk, hStClk⟩ := getClockSlot_step curSlot s sClk (hSp.mono hNeedGe41) hClk
  have hC_clk := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAccClk
  have hSpClkRaw : StackRoom sClk (tradeCoreStackNeed (s.readU8 (argsPtr + 8)) - 40) :=
    hStClk.room_after (need := tradeCoreStackNeed (s.readU8 (argsPtr + 8)) - 40) (hSp.mono (by omega))
  have hok := bind_loadU64_ok hok
  have hMktI' : readPubkey sClk mktKeyPtr = mktI :=
    (readPubkey_eq_of_memEqRange hmNW fun x hx => hAccClk x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans hMktI
  have hLegEqSpread : ∀ {fA fB slotX : Ptr} {sa sb : SvmState} (hfA : PflPtrValid fA) (hfB : PflPtrValid fB)
      (hAB : spansDisjoint fA PflOff.size fB PflOff.size) (hIdxX : slotX.toNat < 8)
      (hM : memEqOutside sb.mem sa.mem (MemStackOr (ApplySpreadFootprint fA fB))),
      Leg5FieldsEq fA sa sb slotX.toNat ∧ Leg5FieldsEq fB sa sb slotX.toNat := fun hfA hfB hAB hIdxX hM =>
    ⟨legSlot5_of_memEqOut hfA hIdxX hM fun x hx h => h.elim (otherPubkeyCohPres_hdr_disj hfA (by decide) · hx)
       (fun hB => spansDisjoint_elim hAB (hfA.inSpan_sub (by decide) hx) (hfB.inSpan_sub (by decide) hB)),
     legSlot5_of_memEqOut hfB hIdxX hM fun x hx h => h.elim (fun hA => spansDisjoint_elim hAB (hfA.inSpan_sub (by decide) hA) (hfB.inSpan_sub (by decide) hx))
       (otherPubkeyCohPres_hdr_disj hfB (by decide) · hx)⟩
  by_cases hM0 : (s.readU8 (argsPtr + 8) == 0) = true
  · have hM0Eq : s.readU8 (argsPtr + 8) = 0 := beq_iff_eq.mp hM0
    have hSpClk : StackRoom sClk 696 := hSpClkRaw.mono (by unfold tradeCoreStackNeed; simp [hM0Eq])
    simp only [hM0, ↓reduceIte] at hok; have ⟨_, hok⟩ := bind_require_ok hok
    rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hok with ⟨_, _, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨slotL, s1, hAL, hok⟩
    have ⟨hIdxL, hMktL1, hC01, hSpEq1⟩ := otherPubkeyCohPres_findOrAlloc hfL hfS hLS hmNW hDisjMKL hMktI' hAL
    have hMktI1 : readPubkey s1 mktKeyPtr = mktI := by
      have hSpecL := findOrAllocLegSlot_spec fLData mktKeyPtr _ slotL sClk s1 hfL hAL
      exact (readPubkey_eq_of_memEqRange hmNW fun x hx => hSpecL.2.2 x fun hIn =>
        spansDisjoint_elim hDisjMKL (legPtrAt_inSpan_pfl hfL hIdxL hIn) hx).trans hMktI'
    rw [bind_ok_iff] at hok; rcases hok with ⟨slotS, s2, hAS, hok⟩
    have ⟨hIdxS, hMktS2, hC12', hSpEq2⟩ := otherPubkeyCohPres_findOrAlloc hfS hfL (spansDisjoint_symm hLS) hmNW hDisjMKS hMktI1 hAS
    have hC12 := hC12'.symm; have hMktL2 := hC12.1.slot_active_mkt hIdxL (fun _ => hMktL1)
    have hSpecS := findOrAllocLegSlot_spec fSData mktKeyPtr _ slotS s1 s2 hfS hAS
    have hLEq12 : Leg5FieldsEq fLData s1 s2 slotL.toNat := legSlot5_of_memEqOut hfL hIdxL (memEqOutside_weaken hSpecS.2.2 fun _ h => Or.inr h)
      fun x hx hIn => spansDisjoint_elim hLS (hfL.inSpan_sub (by decide) hx) (legPtrAt_inSpan_pfl hfS hIdxS hIn)
    have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
    have ⟨hReqSL, hok⟩ := bind_require_ok hok; have ⟨hReqSS, hok⟩ := bind_require_ok hok
    have hSideL2 : s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_FLAT ∨
        s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hReqSL; exact hReqSL
    have hSideS2 : s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_FLAT ∨
        s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hReqSS; exact hReqSS
    have hSp2 : StackRoom s2 696 := by unfold StackRoom at hSpClk ⊢; rwa [hSpEq2, hSpEq1]
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hSL, hok⟩
    have ⟨hC23, hSt23⟩ := otherPubkeyCohPres_settle hd hm hfL hfS hIdxL hDM hDFL hDFS hMFL hMFS hLS (hSp2.mono (by omega)) hMktL2 hSL
    have hSp3 := hSt23.room_after (need := 640) hSp2; have hMktS3 := hC23.2.slot_active_mkt hIdxS (fun _ => hMktS2)
    have hSlotL23 := settleAndRefreshLeg_preserves_slot_fields hd hm hfL hIdxL hDM hDFL hMFL (hSp2.mono (by omega)) hSL
    have hSpecSL := kernel_settleAndRefreshLeg_spec dData mData fLData slotL curSlot _ false s2 s3 hd hm hfL hIdxL hDM hDFL hMFL (hSp2.mono (by omega)) hSL
    have hSlotS23 : Leg5FieldsEq fSData s2 s3 slotS.toNat := legSlot5_of_memEqOut hfS hIdxS hSpecSL.1 fun x hx hSF =>
      spansDisjoint_elim hLS (PflMutableFootprint.subset_pfl hfL (syncLegFootprint_sub_pflMut hfL hIdxL
        (settleRefresh_in_sync hd hm hfS hDFS hMFS (hfS.inSpan_sub (by decide) hx) hSF))) (hfS.inSpan_sub (by decide) hx)
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hSS, hok⟩
    have ⟨hC34', hSt34⟩ := otherPubkeyCohPres_settle hd hm hfS hfL hIdxS hDM hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) (hSp3.mono (by omega)) hMktS3 hSS
    have hC34 := hC34'.symm; have hSp4 := hSt34.room_after (need := 584) hSp3
    have hSlotS34 := settleAndRefreshLeg_preserves_slot_fields hd hm hfS hIdxS hDM hDFS hMFS (hSp3.mono (by omega)) hSS
    have hSpecSS := kernel_settleAndRefreshLeg_spec dData mData fSData slotS curSlot _ false s3 s4 hd hm hfS hIdxS hDM hDFS hMFS (hSp3.mono (by omega)) hSS
    have hSlotL34 : Leg5FieldsEq fLData s3 s4 slotL.toNat := legSlot5_of_memEqOut hfL hIdxL hSpecSS.1 fun x hx hSF =>
      spansDisjoint_elim hLS (hfL.inSpan_sub (by decide) hx) (PflMutableFootprint.subset_pfl hfS (syncLegFootprint_sub_pflMut hfS hIdxS
        (settleRefresh_in_sync hd hm hfL hDFL hMFL (hfL.inSpan_sub (by decide) hx) hSF)))
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s5, hSpr, hok⟩
    have ⟨hC45, hSt45⟩ := otherPubkeyCohPres_spread (mktI := mktI) hfL hfS hLS (hSp4.mono (by omega)) hSpr
    have hSp5 := hSt45.room_after (need := 568) hSp4
    have hMSpr := (kernel_applyExecSpread_spec mData fLData fSData qty execPrice true s4 s5 hfL hfS hLS (hSp4.mono (by omega)) hSpr).1
    have hL45 := (hLegEqSpread hfL hfS hLS hIdxL hMSpr).1; have hS45 := (hLegEqSpread hfL hfS hLS hIdxS hMSpr).2
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨oiL', _, hok⟩; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨oiS', _, hok⟩
    have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s6, hOpenNot, hok⟩
    have ⟨_, _, _, _, _, hSt6, hAcc6m, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ POS_SCALE _ s5 s6 (hSp5.mono (by omega)) hOpenNot
    have hAcc6 : AccMemUnchanged s5 s6 := fun x hx => hAcc6m x fun hlt => by
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have hC56 := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc6; have hSp6 := hSt6.room_after (need := 560) hSp5
    have ⟨_, hok⟩ := bind_require_ok hok; rw [bind_ok_iff] at hok; rcases hok with ⟨rawAddL, s7, hPostL, hok⟩
    have ⟨hAcc7, hSt7, _⟩ := postAdlRawAddU64_spec qty _ _ rawAddL s6 s7 (hSp6.mono (by omega)) hPostL
    have hC67 := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc7; have hSp7 := hSt7.room_after (need := 552) hSp6
    rw [bind_ok_iff] at hok; rcases hok with ⟨rawAddS, s8, hPostS, hok⟩
    have ⟨hAcc8, hSt8, _⟩ := postAdlRawAddU64_spec qty _ _ rawAddS s7 s8 (hSp7.mono (by omega)) hPostS
    have hC78 := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc8; have hSp8 := hSt8.room_after (need := 544) hSp7
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨rL', _, hok⟩; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨rS', _, hok⟩
    have ⟨_, hok⟩ := bind_require_ok hok; rw [bind_ok_iff] at hok; rcases hok with ⟨adlL', s9, hDerL, hok⟩
    have ⟨_, hAcc9, hSt9⟩ := deriveAdlU64_spec oiL' rL' adlL' s8 s9 (hSp8.mono (by omega)) hDerL
    have hC89 := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc9; have hSp9 := hSt9.room_after (need := 536) hSp8
    rw [bind_ok_iff] at hok; rcases hok with ⟨adlS', s10, hDerS, hok⟩
    have ⟨_, hAcc10, hSt10⟩ := deriveAdlU64_spec oiS' rS' adlS' s9 s10 (hSp9.mono (by omega)) hDerS
    have hC910 := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc10; have hSp10 := hSt10.room_after (need := 528) hSp9
    have hok := bind_loadU64_ok hok; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨newRawL, hAddRL, hok⟩
    have hok := bind_loadU64_ok hok; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨newRawS, hAddRS, hok⟩
    rw [checkedAdd64_ok_iff] at hAddRL hAddRS
    rw [bind_ok_iff] at hok; rcases hok with ⟨m1, s11, hMd1, hok⟩
    have ⟨_, _, hM1Mul, _, hSt11, hAcc11m, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawL adlL' ADL_ONE m1 s10 s11 (hSp10.mono (by omega)) hMd1
    have hAcc11 : AccMemUnchanged s10 s11 := fun x hx => hAcc11m x fun hlt => by
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have hC1011 := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc11; have hSp11 := hSt11.room_after (need := 520) hSp10
    rw [bind_ok_iff] at hok; rcases hok with ⟨m2, s12, hMd2, hok⟩
    have ⟨_, _, hM2Mul, _, hSt12, hAcc12m, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawS adlS' ADL_ONE m2 s11 s12 (hSp11.mono (by omega)) hMd2
    have hAcc12 : AccMemUnchanged s11 s12 := fun x hx => hAcc12m x fun hlt => by
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have hC1112 := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc12; have hSp12 := hSt12.room_after (need := 512) hSp11
    have ⟨hM12Pos, hok⟩ := bind_require_ok hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hM12Pos
    have hNewLPos : 0 < newRawL.toNat := Nat.pos_of_ne_zero fun hz => by
      have hm1 := UInt64.lt_iff_toNat_lt.mp hM12Pos.1; rw [hz, Nat.zero_mul] at hM1Mul
      have : m1.toNat * ADL_ONE.toNat = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with h0 | h0
      · omega
      · exact absurd h0 (by decide)
    have hNewSPos : 0 < newRawS.toNat := Nat.pos_of_ne_zero fun hz => by
      have hm2 := UInt64.lt_iff_toNat_lt.mp hM12Pos.2; rw [hz, Nat.zero_mul] at hM2Mul
      have : m2.toNat * ADL_ONE.toNat = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with h0 | h0
      · omega
      · exact absurd h0 (by decide)
    have hok := bind_loadU64_ok hok; rw [bind_ok_iff] at hok; rcases hok with ⟨fee, s13, hFee, hok⟩
    have ⟨_, hAcc13, hSt13⟩ := computeMarginReq_spec qty _ _ fee s12 s13 (hSp12.mono (by omega)) hFee
    have hC1213 := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc13; have hSp13 := hSt13.room_after (need := 496) hSp12
    have hAcc513 := ((((hAcc6.trans hAcc7).trans hAcc8).trans hAcc9).trans hAcc10).trans ((hAcc11.trans hAcc12).trans hAcc13)
    have hL513 := legSlot5_of_memEqOut hfL hIdxL hAcc513.to_memStackOr (fun _ _ h => h)
    have hS513 := legSlot5_of_memEqOut hfS hIdxS hAcc513.to_memStackOr (fun _ _ h => h)
    have hAcc510 := (((hAcc6.trans hAcc7).trans hAcc8).trans hAcc9).trans hAcc10
    have hL510 := legSlot5_of_memEqOut hfL hIdxL hAcc510.to_memStackOr (fun _ _ h => h)
    have hS510 := legSlot5_of_memEqOut hfS hIdxS hAcc510.to_memStackOr (fun _ _ h => h)
    have hAfterFee0 : ∀ s14, OCohPair mktI fLData fSData s13 s14 → StackRoom s14 496 →
        Leg5FieldsEq fLData s13 s14 slotL.toNat → Leg5FieldsEq fSData s13 s14 slotS.toNat →
        (do storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
            storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
            storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
            Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
            Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
            Program.requirePortfolioIm fLData freshCtx curSlot
            Program.requirePortfolioIm fSData freshCtx curSlot) s14 = .ok () s' →
        OCohPair mktI fLData fSData s s' := fun s14 hC1314 hSp14 hL1314 hS1314 hok => by
      have hok := bind_storeU64_ok hok; have hok := bind_storeU64_ok hok; have hok := bind_storeU64_ok hok
      have hok := bind_storeU64_ok hok; have hok := bind_storeU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s15, hW6, hok⟩
      have ⟨hC1415, hL1415, hS1415, hSpEq15⟩ := storeMkt6_coh_and_legs mktI hm hfL hfS hIdxL hIdxS hMFL hMFS hW6
      have hSp15 : StackRoom s15 496 := by unfold StackRoom at hSp14 ⊢; rwa [hSpEq15]
      have hC1_15 := (((((((((((hC12.trans hC23).trans hC34).trans hC45).trans hC56).trans hC67).trans hC78).trans hC89).trans hC910).trans hC1011).trans hC1112).trans hC1213).trans (hC1314.trans hC1415)
      have hMktL15 := hC1_15.1.slot_active_mkt hIdxL (fun _ => hMktL1)
      have hMktS15 := (((((((((((hC23.trans hC34).trans hC45).trans hC56).trans hC67).trans hC78).trans hC89).trans hC910).trans hC1011).trans hC1112).trans hC1213).trans (hC1314.trans hC1415)).2.slot_active_mkt hIdxS (fun _ => hMktS2)
      have hSideL15 : s15.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_FLAT ∨
          s15.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG := by
        dsimp only [Leg5FieldsEq] at hL1415 hL1314 hL513 hL45 hSlotL34
        rw [UInt64.ofNat_toNat] at hL1415 hL1314 hL513 hL45 hSlotL34
        rw [hL1415.2.1, hL1314.2.1, hL513.2.1, hL45.2.1, hSlotL34.2.1, hSlotL23.2.1]; exact hSideL2
      have hRawL15_10 : s15.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) =
          s10.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) := by
        dsimp only [Leg5FieldsEq] at hL1415 hL1314 hL513 hL510
        rw [UInt64.ofNat_toNat] at hL1415 hL1314 hL513 hL510
        rw [hL1415.2.2.2.1, hL1314.2.2.2.1, hL513.2.2.2.1, ← hL510.2.2.2.1]
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s16, hCrL, hok⟩
      have ⟨hMCrL, hStCrL, _, _, _, _, hActCrL, _, _, _⟩ := kernel_creditLegRaw_spec mData fLData slotL SIDE_LONG rawAddL curSlot s15 s16 hm hfL hIdxL hMFL (hSp15.mono (by omega)) hCrL
      have hC1516 := otherPubkeyCohPres_legRaw_common hm hfL hfS hIdxL hMFL hMFS hLS hMCrL hMktL15
        (by by_cases hA : s15.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = 0
            · exact Or.inl (by rw [hActCrL, hA])
            · exact Or.inr ((creditLegRaw_preserves_market hm hfL hIdxL hMFL (hSp15.mono (by omega)) hCrL).trans (hMktL15 hA)))
        (creditLegRaw_slot_coh hm hfL hIdxL hMFL (hSp15.mono (by omega)) (Or.inl rfl) hSideL15
          (by rw [hRawL15_10, ← hAddRL.2.2.1]; exact hNewLPos) hCrL)
      have hSp16 := hStCrL.room_after (need := 456) hSp15; have hMktS16 := hC1516.2.slot_active_mkt hIdxS hMktS15
      have hS1516 : Leg5FieldsEq fSData s15 s16 slotS.toNat := legSlot5_of_memEqOut hfS hIdxS hMCrL fun x hx hLR =>
        hLR.elim (fun hM => spansDisjoint_elim hMFS (hm.inSpan_sub (by decide) hM) (hfS.inSpan_sub (by decide) hx))
          (fun hSy => spansDisjoint_elim hLS (PflMutableFootprint.subset_pfl hfL (syncLegFootprint_sub_pflMut hfL hIdxL hSy)) (hfS.inSpan_sub (by decide) hx))
      have hSideS16 : s16.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_FLAT ∨
          s16.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT := by
        dsimp only [Leg5FieldsEq] at hS1516 hS1415 hS1314 hS513 hS45 hSlotS23
        rw [UInt64.ofNat_toNat] at hS1516 hS1415 hS1314 hS513 hS45 hSlotS23
        rw [hS1516.2.1, hS1415.2.1, hS1314.2.1, hS513.2.1, hS45.2.1, hSlotS34.2.1, hSlotS23.2.1]; exact hSideS2
      have hRawS16_10 : s16.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) =
          s10.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) := by
        dsimp only [Leg5FieldsEq] at hS1516 hS1415 hS1314 hS513 hS510
        rw [UInt64.ofNat_toNat] at hS1516 hS1415 hS1314 hS513 hS510
        rw [hS1516.2.2.2.1, hS1415.2.2.2.1, hS1314.2.2.2.1, hS513.2.2.2.1, ← hS510.2.2.2.1]
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s17, hCrS, hok⟩
      have ⟨hMCrS, hStCrS, _, _, _, _, hActCrS, _, _, _⟩ := kernel_creditLegRaw_spec mData fSData slotS SIDE_SHORT rawAddS curSlot s16 s17 hm hfS hIdxS hMFS (hSp16.mono (by omega)) hCrS
      have hC1617 := (otherPubkeyCohPres_legRaw_common hm hfS hfL hIdxS hMFS hMFL (spansDisjoint_symm hLS) hMCrS hMktS16
        (by by_cases hA : s16.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = 0
            · exact Or.inl (by rw [hActCrS, hA])
            · exact Or.inr ((creditLegRaw_preserves_market hm hfS hIdxS hMFS (hSp16.mono (by omega)) hCrS).trans (hMktS16 hA)))
        (creditLegRaw_slot_coh hm hfS hIdxS hMFS (hSp16.mono (by omega)) (Or.inr rfl) hSideS16
          (by rw [hRawS16_10, ← hAddRS.2.2.1]; exact hNewSPos) hCrS)).symm
      have hSp17 := hStCrS.room_after (need := 416) hSp16
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s18, hImL, hImS⟩
      have ⟨hAcc18, hSt18, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s17 s18 hfL (hSp17.mono (by omega)) hImL
      have ⟨hAcc19, _, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s18 s' hfS ((hSt18.room_after (need := 224) hSp17).mono (by omega)) hImS
      exact hC_clk.trans (hC01.trans (hC1_15.trans (hC1516.trans (hC1617.trans ((otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc18).trans (otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc19))))))
    rcases ite_sol_cases hok with hF | hNF
    · have hF := bind_loadU64_ok hF; have hF := bind_loadU64_ok hF; have ⟨_, hF⟩ := bind_require_ok hF
      have hF := bind_storeU64_ok hF; have hF := bind_storeU64_ok hF
      rcases bind_pureM_ok (PureM.checkedAdd64 fee fee) hF with ⟨fee2, _, hF⟩
      rw [bind_ok_iff] at hF; rcases hF with ⟨_, s14, hCred, hRest⟩
      have ⟨hMC, hSpC, _⟩ := kernel_creditTradeFee_spec dData mData fee2 _ s14 hd hm hDM hCred
      have hMem : memEqOutside s14.mem s13.mem (MemStackOr fun x => CreditTradeFeeFootprint dData mData x ∨
          inSpan (fLData + PflOff.capital) 8 x ∨ inSpan (fSData + PflOff.capital) 8 x) := fun x hx =>
        (hMC x (fun h => hx (Or.inr (Or.inl h)))).trans
        ((mem_writeU64_outside_span _ _ x _ (hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr h))))).trans
        (mem_writeU64_outside_span _ _ x _ (hfL.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inl h))))))
      have hDisjL : ∀ x, inSpan (fLData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x →
          ¬ (CreditTradeFeeFootprint dData mData x ∨ inSpan (fLData + PflOff.capital) 8 x ∨ inSpan (fSData + PflOff.capital) 8 x) := fun x hx h => by
        have hSub := hfL.inSpan_sub (by decide) hx
        rcases h with (h | h | h) | h | h
        · exact spansDisjoint_elim hDFL (hd.inSpan_sub (by decide) h) hSub
        · exact spansDisjoint_elim hDFL (hd.inSpan_sub (by decide) h) hSub
        · exact spansDisjoint_elim hMFL (hm.inSpan_sub (by decide) h) hSub
        · exact otherPubkeyCohPres_hdr_disj hfL (by decide) h hx
        · exact spansDisjoint_elim hLS hSub (hfS.inSpan_sub (by decide) h)
      have hDisjS : ∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x →
          ¬ (CreditTradeFeeFootprint dData mData x ∨ inSpan (fLData + PflOff.capital) 8 x ∨ inSpan (fSData + PflOff.capital) 8 x) := fun x hx h => by
        have hSub := hfS.inSpan_sub (by decide) hx
        rcases h with (h | h | h) | h | h
        · exact spansDisjoint_elim hDFS (hd.inSpan_sub (by decide) h) hSub
        · exact spansDisjoint_elim hDFS (hd.inSpan_sub (by decide) h) hSub
        · exact spansDisjoint_elim hMFS (hm.inSpan_sub (by decide) h) hSub
        · exact spansDisjoint_elim hLS (hfL.inSpan_sub (by decide) h) hSub
        · exact otherPubkeyCohPres_hdr_disj hfS (by decide) h hx
      exact hAfterFee0 s14 ⟨OtherPubkeyCohPres.of_memEqOutside_legs hfL hMem hDisjL, OtherPubkeyCohPres.of_memEqOutside_legs hfS hMem hDisjS⟩
        (by unfold StackRoom at hSp13 ⊢; rw [hSpC]; exact hSp13) (legSlot5_of_memEqOut hfL hIdxL hMem hDisjL) (legSlot5_of_memEqOut hfS hIdxS hMem hDisjS) hRest
    · exact hAfterFee0 s13 (OCohPair.refl _ _ _ _) hSp13 ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ hNF
  · simp only [hM0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hM1 : (s.readU8 (argsPtr + 8) == 1) = true
    · have hM0Ne : s.readU8 (argsPtr + 8) ≠ 0 := fun h => hM0 (beq_iff_eq.mpr h)
      have hSpClk : StackRoom sClk 664 := hSpClkRaw.mono (by unfold tradeCoreStackNeed; split; exact absurd ‹_› hM0Ne; omega)
      simp only [hM1, ↓reduceIte] at hok; have ⟨_, hok⟩ := bind_require_ok hok
      rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hok with ⟨slotL, hFL, hok⟩
      rcases bind_pureM_ok (findLegLoop_pure fSData _ 0) hok with ⟨slotS, hFS, hok⟩
      have ⟨hSl, hok⟩ := bind_require_ok hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hSl
      have hIdxL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSl.1; have hIdxS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSl.2
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, hEqL, hok⟩
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, hEqS, hok⟩
      have hMktL0 : readPubkey sClk (Program.legPtrAt fLData slotL + LegOff.market) = mktI := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hEqL).1.symm.trans hMktI'
      have hMktS0 : readPubkey sClk (Program.legPtrAt fSData slotS + LegOff.market) = mktI := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hEqS).1.symm.trans hMktI'
      have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok; have ⟨_, hok⟩ := bind_require_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hSL, hok⟩
      have ⟨hC01, hSt01⟩ := otherPubkeyCohPres_settle hd hm hfL hfS hIdxL hDM hDFL hDFS hMFL hMFS hLS (hSpClk.mono (by omega)) (fun _ => hMktL0) hSL
      have hSp1 := hSt01.room_after (need := 552) (hSpClk.mono (by omega)); have hMktS1 := hC01.2.slot_active_mkt hIdxS (fun _ => hMktS0)
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hSS, hok⟩
      have ⟨hC12', hSt12⟩ := otherPubkeyCohPres_settle hd hm hfS hfL hIdxS hDM hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) (hSp1.mono (by omega)) hMktS1 hSS
      have hC12 := hC12'.symm; have hSp2 := hSt12.room_after (need := 496) hSp1
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨redL, s3, hRL, hok⟩
      have ⟨hAcc3, hSt3, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redL s2 s3 (hSp2.mono (by omega)) hRL
      have hC23 := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc3; have hSp3 := hSt3.room_after (need := 480) hSp2
      rw [bind_ok_iff] at hok; rcases hok with ⟨redS, s4, hRS, hok⟩
      have ⟨hAcc4, hSt4, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redS s3 s4 (hSp3.mono (by omega)) hRS
      have hC34 := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc4; have hSp4 := hSt4.room_after (need := 464) hSp3
      have hC04 := ((hC01.trans hC12).trans hC23).trans hC34
      have hMktL4 := hC04.1.slot_active_mkt hIdxL (fun _ => hMktL0); have hMktS4 := hC04.2.slot_active_mkt hIdxS (fun _ => hMktS0)
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s5, hBi, hok⟩
      have ⟨hC45, hSt5⟩ := otherPubkeyCohPres_bilateral hm hfL hfS hIdxL hIdxS hMFL hMFS hLS (hSp4.mono (by omega)) hMktL4 hMktS4 hBi
      have hSp5 := hSt5.room_after (need := 352) hSp4
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s6, hSpr, hok⟩
      have ⟨hC56', hSt56⟩ := otherPubkeyCohPres_spread (mktI := mktI) hfS hfL (spansDisjoint_symm hLS) (hSp5.mono (by omega)) hSpr
      have hC56 := hC56'.symm; have hSp6 := hSt56.room_after (need := 336) hSp5; have hok := bind_loadU64_ok hok
      have ⟨s7, hC67, hok⟩ : ∃ s7, OCohPair mktI fLData fSData s6 s7 ∧ (do Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS) s7 = .ok () s' := by
        rcases ite_sol_cases hok with hP | hNP
        · rcases ite_sol_cases hP with hG | hL
          · rw [bind_ok_iff] at hG; rcases hG with ⟨_, s7, hImS, hTail⟩; have ⟨hAcc, _, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s6 s7 hfS (hSp6.mono (by omega)) hImS
            exact ⟨s7, otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc, hTail⟩
          · rw [bind_ok_iff] at hL; rcases hL with ⟨_, s7, hImL, hTail⟩; have ⟨hAcc, _, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s6 s7 hfL (hSp6.mono (by omega)) hImL
            exact ⟨s7, otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc, hTail⟩
        · exact ⟨s6, OCohPair.refl _ _ _ _, hNP⟩
      have hC07 := ((hC04.trans hC45).trans hC56).trans hC67
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s8, hFL, hFS⟩
      have hC78 := otherPubkeyCohPres_free hfL hfS hIdxL hLS (hC07.1.slot_active_mkt hIdxL (fun _ => hMktL0)) hFL
      have hC89 := (otherPubkeyCohPres_free hfS hfL hIdxS (spansDisjoint_symm hLS) (hC78.2.slot_active_mkt hIdxS (hC07.2.slot_active_mkt hIdxS (fun _ => hMktS0))) hFS).symm
      exact hC_clk.trans (hC07.trans (hC78.trans hC89))
    · simp only [hM1, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hM23 : (s.readU8 (argsPtr + 8) == 2 || s.readU8 (argsPtr + 8) == 3) = true
      · have hM0Ne : s.readU8 (argsPtr + 8) ≠ 0 := fun h => hM0 (beq_iff_eq.mpr h)
        have hSpClk : StackRoom sClk 664 := hSpClkRaw.mono (by unfold tradeCoreStackNeed; split; exact absurd ‹_› hM0Ne; omega)
        simp only [hM23, ↓reduceIte] at hok; have ⟨_, hok⟩ := bind_require_ok hok
        have hok : (do
            let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
            let oiSide ← loadU64 mData (if mode == 2 then MktOff.oiLong else MktOff.oiShort)
            let rMktSide ← loadU64 mData (if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort)
            SolanaM.require (oiSide > 0 && qty ≤ oiSide) PErr.invalidParams
            let slotSell ← Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0
            SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
            Program.requireKeyEq mktKeyPtr (Program.legPtrAt fLData slotSell + LegOff.market) PErr.marketMismatch
            SolanaM.require ((← loadU8 (Program.legPtrAt fLData slotSell) LegOff.side) == targetSide) PErr.invalidSide
            let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr (sClk.readU64 (mData + MktOff.marketId))
            let sBuy ← loadU8 (Program.legPtrAt fSData slotBuy) LegOff.side
            SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
            let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false
            let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false
            let rSell ← loadU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis
            let rawXfer ← Program.sideCapAndRedU64 oiSide rMktSide rSell qty
            let rSell' := rSell - rawXfer
            if rSell' > 0 then
              let adlSide ← loadU64 mData (if mode == 2 then MktOff.adlLong else MktOff.adlShort)
              SolanaM.require ((← Math.mulDiv64 rSell' adlSide ADL_ONE) > 0) PErr.invalidParams
            Program.debitLegRaw mData fLData slotSell rawXfer curSlot
            if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
            let markP ← loadU64 mData MktOff.markPrice
            let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
            if fee > 0 then
              let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy ≥ fee) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee
            Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot
            Program.requirePortfolioIm fSData freshCtx curSlot
            if execPrice != 0 && execPrice != markP then
              let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
              if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
            Program.freeLegIfEmpty fLData slotSell) sClk = .ok () s' := by
          rcases ite_sol_cases hok with hF | hNF
          · rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hF with ⟨_, _, hT⟩; exact hT
          · exact hNF
        have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have ⟨_, hok⟩ := bind_require_ok hok
        rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hok with ⟨slotSell, _, hok⟩
        have ⟨hSlLt, hok⟩ := bind_require_ok hok; have hIdxSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlLt)
        rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, hEqSell, hok⟩
        have hMktSell0 : readPubkey sClk (Program.legPtrAt fLData slotSell + LegOff.market) = mktI := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hEqSell).1.symm.trans hMktI'
        have hok := bind_loadU8_ok hok; have ⟨_, hok⟩ := bind_require_ok hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨slotBuy, s1, hAB, hok⟩
        have ⟨hIdxBuy, hMktBuy1, hC01', hSpEq1⟩ := otherPubkeyCohPres_findOrAlloc hfS hfL (spansDisjoint_symm hLS) hmNW hDisjMKS hMktI' hAB
        have hC01 := hC01'.symm; have hSp1 : StackRoom s1 664 := by unfold StackRoom at hSpClk ⊢; rwa [hSpEq1]
        have hMktSell1 := hC01.1.slot_active_mkt hIdxSell (fun _ => hMktSell0)
        have hok := bind_loadU8_ok hok; have ⟨hReqBuy, hok⟩ := bind_require_ok hok
        let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
        have hTgtLS : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT := by dsimp only [targetSide]; split; exact Or.inl rfl; exact Or.inr rfl
        have hSideBuy1 : s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = SIDE_FLAT ∨
            s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hReqBuy
          rcases hReqBuy with h | h; exact Or.inl h; exact Or.inr (by dsimp only [targetSide]; simpa [beq_iff_eq] using h)
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hSSell, hok⟩
        have ⟨hC12, hSt12⟩ := otherPubkeyCohPres_settle hd hm hfL hfS hIdxSell hDM hDFL hDFS hMFL hMFS hLS (hSp1.mono (by omega)) hMktSell1 hSSell
        have hSp2 := hSt12.room_after (need := 608) hSp1; have hMktBuy2 := hC12.2.slot_active_mkt hIdxBuy (fun _ => hMktBuy1)
        have hSpecSell := kernel_settleAndRefreshLeg_spec dData mData fLData slotSell curSlot _ false s1 s2 hd hm hfL hIdxSell hDM hDFL hMFL (hSp1.mono (by omega)) hSSell
        have hBuy12 : Leg5FieldsEq fSData s1 s2 slotBuy.toNat := legSlot5_of_memEqOut hfS hIdxBuy hSpecSell.1 fun x hx hSF =>
          spansDisjoint_elim hLS (PflMutableFootprint.subset_pfl hfL (syncLegFootprint_sub_pflMut hfL hIdxSell
            (settleRefresh_in_sync hd hm hfS hDFS hMFS (hfS.inSpan_sub (by decide) hx) hSF))) (hfS.inSpan_sub (by decide) hx)
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hSBuy, hok⟩
        have ⟨hC23', hSt23⟩ := otherPubkeyCohPres_settle hd hm hfS hfL hIdxBuy hDM hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) (hSp2.mono (by omega)) hMktBuy2 hSBuy
        have hC23 := hC23'.symm; have hSp3 := hSt23.room_after (need := 552) hSp2
        have hSlotBuy23 := settleAndRefreshLeg_preserves_slot_fields hd hm hfS hIdxBuy hDM hDFS hMFS (hSp2.mono (by omega)) hSBuy
        have hok := bind_loadU64_ok hok; rw [bind_ok_iff] at hok; rcases hok with ⟨rawXfer, s4, hSCap, hok⟩
        have ⟨hAcc4, hSt4, _, _, _, hRawPos, hRawLe3, _, _, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty rawXfer s3 s4 (hSp3.mono (by omega)) hSCap
        have hC34 := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc4; have hSp4 := hSt4.room_after (need := 536) hSp3
        have hBuy34 := legSlot5_of_memEqOut hfS hIdxBuy hAcc4.to_memStackOr (fun _ _ h => h)
        have hAfter7 : ∀ s7, OCohPair mktI fLData fSData s4 s7 → StackRoom s7 472 →
            Leg5FieldsEq fSData s4 s7 slotBuy.toNat →
            (do let markP ← loadU64 mData MktOff.markPrice; let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
                if fee > 0 then
                  let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy ≥ fee) PErr.insufficientFunds
                  storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee
                Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
                if execPrice != 0 && execPrice != markP then
                  let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                  if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
                Program.freeLegIfEmpty fLData slotSell) s7 = .ok () s' →
            OCohPair mktI fLData fSData s s' := fun s7 hC47 hSp7 hBuy47 hok => by
          have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
          rw [bind_ok_iff] at hok; rcases hok with ⟨fee, s8, hFee, hok⟩
          have ⟨_, hAcc8, hSt8⟩ := computeMarginReq_spec qty _ _ fee s7 s8 (hSp7.mono (by omega)) hFee
          have hC78 := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc8; have hSp8 := hSt8.room_after (need := 456) hSp7
          have hBuy78 := legSlot5_of_memEqOut hfS hIdxBuy hAcc8.to_memStackOr (fun _ _ h => h)
          have hAfter8' : ∀ s9, OCohPair mktI fLData fSData s8 s9 → StackRoom s9 424 →
              Leg5FieldsEq fSData s8 s9 slotBuy.toNat →
              (do Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
                  if execPrice != 0 && execPrice != s7.readU64 (mData + MktOff.markPrice) then
                    let sellerPaid := (mode == 2 && execPrice < s7.readU64 (mData + MktOff.markPrice)) || (mode == 3 && execPrice > s7.readU64 (mData + MktOff.markPrice))
                    if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
                  Program.freeLegIfEmpty fLData slotSell) s9 = .ok () s' →
              OCohPair mktI fLData fSData s s' := fun s9 hC89 hSp9 hBuy89 hok => by
            have hC29 := ((((hC23.trans hC34).trans hC47).trans hC78).trans hC89)
            have hMktBuy9 := hC29.2.slot_active_mkt hIdxBuy hMktBuy2
            have hMktSell9 := hC29.1.slot_active_mkt hIdxSell (hC12.1.slot_active_mkt hIdxSell hMktSell1)
            have hSideBuy9 : s9.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = SIDE_FLAT ∨
                s9.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide := by
              dsimp only [Leg5FieldsEq] at hBuy89 hBuy78 hBuy47 hBuy34 hBuy12 hSlotBuy23
              have hSB : UInt64.ofNat slotBuy.toNat = slotBuy := UInt64.ofNat_toNat
              rw [← hSB, hBuy89.2.1, hBuy78.2.1, hBuy47.2.1, hBuy34.2.1, hSB, hSlotBuy23.2.1, ← hSB, hBuy12.2.1, hSB]; exact hSideBuy1
            rw [bind_ok_iff] at hok; rcases hok with ⟨_, s10, hCrBuy, hok⟩
            have ⟨hMCr, hStCr, _, _, _, _, hActCr, _, _, _⟩ := kernel_creditLegRaw_spec mData fSData slotBuy _ rawXfer curSlot s9 s10 hm hfS hIdxBuy hMFS (hSp9.mono (by omega)) hCrBuy
            have hC910 := (otherPubkeyCohPres_legRaw_common hm hfS hfL hIdxBuy hMFS hMFL (spansDisjoint_symm hLS) hMCr hMktBuy9
              (by by_cases hA : s9.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) = 0
                  · exact Or.inl (by rw [hActCr, hA])
                  · exact Or.inr ((creditLegRaw_preserves_market hm hfS hIdxBuy hMFS (hSp9.mono (by omega)) hCrBuy).trans (hMktBuy9 hA)))
              (creditLegRaw_slot_coh hm hfS hIdxBuy hMFS (hSp9.mono (by omega)) hTgtLS hSideBuy9 (by omega) hCrBuy)).symm
            have hSp10 := hStCr.room_after (need := 384) hSp9; rw [bind_ok_iff] at hok; rcases hok with ⟨_, s11, hImS, hok⟩
            have ⟨hAcc11, hSt11, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s10 s11 hfS (hSp10.mono (by omega)) hImS
            have hC1011 := otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc11; have hSp11 := hSt11.room_after (need := 192) hSp10
            have hAfter11 : ∀ s12, OCohPair mktI fLData fSData s11 s12 → Program.freeLegIfEmpty fLData slotSell s12 = .ok () s' → OCohPair mktI fLData fSData s s' := fun s12 hC1112 hFree =>
              have hC912 := (hC910.trans hC1011).trans hC1112
              hC_clk.trans (hC01.trans (hC12.trans (hC29.trans (hC912.trans (otherPubkeyCohPres_free hfL hfS hIdxSell hLS (hC912.1.slot_active_mkt hIdxSell hMktSell9) hFree)))))
            rcases ite_sol_cases hok with h1 | h0
            · rcases ite_sol_cases h1 with hI | h0'
              · rw [bind_ok_iff] at hI; rcases hI with ⟨_, s12, hImL, hTail⟩; have ⟨hAcc, _, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s11 s12 hfL hSp11 hImL
                exact hAfter11 s12 (otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc) hTail
              · exact hAfter11 s11 (OCohPair.refl _ _ _ _) h0'
            · exact hAfter11 s11 (OCohPair.refl _ _ _ _) h0
          rcases ite_sol_cases hok with hPos | hZ
          · have hPos := bind_loadU64_ok hPos; have ⟨_, hPos⟩ := bind_require_ok hPos; have hPos := bind_storeU64_ok hPos
            rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s9, hCr, hRest⟩
            have ⟨hMC, hSpC, _⟩ := kernel_creditTradeFee_spec dData mData fee _ s9 hd hm hDM hCr
            have hMem : memEqOutside s9.mem s8.mem (MemStackOr fun x => CreditTradeFeeFootprint dData mData x ∨ inSpan (fSData + PflOff.capital) 8 x) :=
              fun x hx => (hMC x (fun h => hx (Or.inr (Or.inl h)))).trans
                (mem_writeU64_outside_span s8 _ x _ (hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1 fun h => hx (Or.inr (Or.inr h)))
            have hDisjL : ∀ x, inSpan (fLData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x →
                ¬ (CreditTradeFeeFootprint dData mData x ∨ inSpan (fSData + PflOff.capital) 8 x) := fun x hx h => by
              have hSub := hfL.inSpan_sub (by decide) hx
              rcases h with (h | h | h) | h
              · exact spansDisjoint_elim hDFL (hd.inSpan_sub (by decide) h) hSub
              · exact spansDisjoint_elim hDFL (hd.inSpan_sub (by decide) h) hSub
              · exact spansDisjoint_elim hMFL (hm.inSpan_sub (by decide) h) hSub
              · exact spansDisjoint_elim hLS hSub (hfS.inSpan_sub (by decide) h)
            have hDisjS : ∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x →
                ¬ (CreditTradeFeeFootprint dData mData x ∨ inSpan (fSData + PflOff.capital) 8 x) := fun x hx h => by
              have hSub := hfS.inSpan_sub (by decide) hx
              rcases h with (h | h | h) | h
              · exact spansDisjoint_elim hDFS (hd.inSpan_sub (by decide) h) hSub
              · exact spansDisjoint_elim hDFS (hd.inSpan_sub (by decide) h) hSub
              · exact spansDisjoint_elim hMFS (hm.inSpan_sub (by decide) h) hSub
              · exact otherPubkeyCohPres_hdr_disj hfS (by decide) h hx
            exact hAfter8' s9 ⟨OtherPubkeyCohPres.of_memEqOutside_legs hfL hMem hDisjL, OtherPubkeyCohPres.of_memEqOutside_legs hfS hMem hDisjS⟩
              (by unfold StackRoom at hSp8 ⊢; rw [hSpC]; exact ⟨Nat.le_trans (by omega) hSp8.1, hSp8.2⟩) (legSlot5_of_memEqOut hfS hIdxBuy hMem hDisjS) hRest
          · exact hAfter8' s8 (OCohPair.refl _ _ _ _) (hSp8.mono (by omega)) ⟨rfl, rfl, rfl, rfl, rfl⟩ hZ
        have hAfter5 : ∀ s5, OCohPair mktI fLData fSData s4 s5 → StackRoom s5 528 →
            Leg5FieldsEq fSData s4 s5 slotBuy.toNat → (s5.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)).toNat = (s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)).toNat →
            (do Program.debitLegRaw mData fLData slotSell rawXfer curSlot
                if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
                let markP ← loadU64 mData MktOff.markPrice; let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
                if fee > 0 then
                  let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy ≥ fee) PErr.insufficientFunds
                  storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee
                Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
                if execPrice != 0 && execPrice != markP then
                  let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                  if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
                Program.freeLegIfEmpty fLData slotSell) s5 = .ok () s' →
            OCohPair mktI fLData fSData s s' := fun s5 hC45 hSp5 hBuy45 hSellR5 hok => by
          have hC15 := ((hC12.trans hC23).trans hC34).trans hC45; have hMktSell5 := hC15.1.slot_active_mkt hIdxSell hMktSell1
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, s6, hDeb, hok⟩
          have ⟨hMDeb, hStDeb, _, _, _, _, hActDeb, _, _, _⟩ := kernel_debitLegRaw_spec mData fLData slotSell rawXfer curSlot s5 s6 hm hfL hIdxSell hMFL (hSp5.mono (by omega)) hDeb
          have hC56 := otherPubkeyCohPres_legRaw_common hm hfL hfS hIdxSell hMFL hMFS hLS hMDeb hMktSell5
            (by by_cases hA : s5.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) = 0
                · exact Or.inl (by rw [hActDeb, hA])
                · exact Or.inr ((debitLegRaw_preserves_market hm hfL hIdxSell hMFL (hSp5.mono (by omega)) hDeb).trans (hMktSell5 hA)))
            (debitLegRaw_slot_coh hm hfL hIdxSell hMFL (hSp5.mono (by omega)) (by omega) hDeb)
          have hSp6 := hStDeb.room_after (need := 488) hSp5
          have hBuy56 : Leg5FieldsEq fSData s5 s6 slotBuy.toNat := legSlot5_of_memEqOut hfS hIdxBuy hMDeb fun x hx hLR =>
            hLR.elim (fun hM => spansDisjoint_elim hMFS (hm.inSpan_sub (by decide) hM) (hfS.inSpan_sub (by decide) hx))
              (fun hSy => spansDisjoint_elim hLS (PflMutableFootprint.subset_pfl hfL (syncLegFootprint_sub_pflMut hfL hIdxSell hSy)) (hfS.inSpan_sub (by decide) hx))
          have hBuy46 : Leg5FieldsEq fSData s4 s6 slotBuy.toNat :=
            ⟨hBuy56.1.trans hBuy45.1, hBuy56.2.1.trans hBuy45.2.1, hBuy56.2.2.1.trans hBuy45.2.2.1, hBuy56.2.2.2.1.trans hBuy45.2.2.2.1, hBuy56.2.2.2.2.trans hBuy45.2.2.2.2⟩
          rcases ite_sol_cases hok with h2 | h3
          · rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s7, hSpr, hTail⟩
            have ⟨hC', hSt⟩ := otherPubkeyCohPres_spread (mktI := mktI) hfS hfL (spansDisjoint_symm hLS) (hSp6.mono (by omega)) hSpr
            have hM7 := (kernel_applyExecSpread_spec mData fSData fLData qty execPrice true s6 s7 hfS hfL (spansDisjoint_symm hLS) (hSp6.mono (by omega)) hSpr).1
            have hBuy67 := (hLegEqSpread hfS hfL (spansDisjoint_symm hLS) hIdxBuy hM7).1
            exact hAfter7 s7 ((hC45.trans hC56).trans hC'.symm) (hSt.room_after (need := 472) hSp6)
              ⟨hBuy67.1.trans hBuy46.1, hBuy67.2.1.trans hBuy46.2.1, hBuy67.2.2.1.trans hBuy46.2.2.1, hBuy67.2.2.2.1.trans hBuy46.2.2.2.1, hBuy67.2.2.2.2.trans hBuy46.2.2.2.2⟩ hTail
          · rw [bind_ok_iff] at h3; rcases h3 with ⟨_, s7, hSpr, hTail⟩
            have ⟨hC, hSt⟩ := otherPubkeyCohPres_spread (mktI := mktI) hfL hfS hLS (hSp6.mono (by omega)) hSpr
            have hM7 := (kernel_applyExecSpread_spec mData fLData fSData qty execPrice true s6 s7 hfL hfS hLS (hSp6.mono (by omega)) hSpr).1
            have hBuy67 := (hLegEqSpread hfL hfS hLS hIdxBuy hM7).2
            exact hAfter7 s7 ((hC45.trans hC56).trans hC) (hSt.room_after (need := 472) hSp6)
              ⟨hBuy67.1.trans hBuy46.1, hBuy67.2.1.trans hBuy46.2.1, hBuy67.2.2.1.trans hBuy46.2.2.1, hBuy67.2.2.2.1.trans hBuy46.2.2.2.1, hBuy67.2.2.2.2.trans hBuy46.2.2.2.2⟩ hTail
        have hSellR4 : (s4.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)).toNat = (s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)).toNat := by
          have h := legSlot5_of_memEqOut hfL hIdxSell hAcc4.to_memStackOr (fun _ _ h => h)
          dsimp only [Leg5FieldsEq] at h; rw [UInt64.ofNat_toNat] at h; rw [h.2.2.2.1]
        rcases ite_sol_cases hok with hPos | hZero
        · have hPos := bind_loadU64_ok hPos; rw [bind_ok_iff] at hPos; rcases hPos with ⟨v, s5, hMd, hPos⟩
          have ⟨_, _, _, _, hSt5, hAcc5m, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE v s4 s5 (hSp4.mono (by omega)) hMd
          have hAcc5 : AccMemUnchanged s4 s5 := hAcc5m
          have hBuy45 := legSlot5_of_memEqOut hfS hIdxBuy hAcc5.to_memStackOr (fun _ _ h => h)
          have hSell45 := legSlot5_of_memEqOut hfL hIdxSell hAcc5.to_memStackOr (fun _ _ h => h)
          dsimp only [Leg5FieldsEq] at hSell45; rw [UInt64.ofNat_toNat] at hSell45
          exact hAfter5 s5 (otherPubkeyCohPres_accMem (mktI := mktI) hfL hfS hAcc5) (hSt5.room_after (need := 528) hSp4) hBuy45 (by rw [hSell45.2.2.2.1, hSellR4]) (bind_require_ok hPos).2
        · exact hAfter5 s4 (OCohPair.refl _ _ _ _) (hSp4.mono (by omega)) ⟨rfl, rfl, rfl, rfl, rfl⟩ hSellR4 hZero
      · simp only [hM23, Bool.false_eq_true, ↓reduceIte] at hok; simp [SolanaM.fail] at hok

private theorem tradeCoreFootprint_sub_spans {dData mData fLData fSData x : Ptr}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (h : TradeCoreFootprint dData mData fLData fSData x) :
    inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨
    inSpan fLData PflOff.size x ∨ inSpan fSData PflOff.size x := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inr (Or.inl (h.subset_pfl hfL)))
  · exact Or.inr (Or.inr (Or.inr (h.subset_pfl hfS)))

private theorem cf_legCloseCapU64_l {mD fD mid : UInt64} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (hok : Program.legCloseCapU64 mD fD mid side s = .ok r s') :
    CallerFramePres 8 s s' := by
  unfold Program.legCloseCapU64 at hok
  rcases bind_pureM_ok (findLegLoop_pure fD mid 0) hok with ⟨slot, _, hok⟩
  rcases ite_sol_cases hok with hGe | hLt
  · rw [pure_ok_iff] at hGe; rcases hGe with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · have hok := bind_loadU8_ok hLt
    rcases ite_sol_cases hok with hNe | hEq
    · rw [pure_ok_iff] at hNe; rcases hNe with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
    · have hok := bind_loadU64_ok hEq
      rcases ite_sol_cases hok with hZ | hNZ
      · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
      · have hok := bind_loadU64_ok hNZ; have hok := bind_loadU64_ok hok
        rcases ite_sol_cases hok with hZ2 | hNZ2
        · rw [pure_ok_iff] at hZ2; rcases hZ2 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
        · rcases ite_sol_cases hNZ2 with hEq2 | hNe2
          · rw [pure_ok_iff] at hEq2; rcases hEq2 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
          · rw [bind_ok_iff] at hNe2; rcases hNe2 with ⟨q, s1, hM, hR⟩
            rw [pure_ok_iff] at hR; rcases hR with ⟨_, hs'⟩; subst s'
            have ⟨_, _, hsp1, hmem1⟩ := Math.mulDiv64_ok_spec _ _ _ q s s1 hSp.1 hM
            exact ⟨StackStep.of_mulDiv hSp hsp1, fun x hx _ => hmem1 x (Or.inr hx)⟩

theorem otherPubkeyCohPres_tradeNettedCore (mktI : Pubkey) {dData mData fB fS argsPtr : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfB : PflPtrValid fB) (hfS : PflPtrValid fS)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fB PflOff.size) (hDFS : spansDisjoint dData DexOff.size fS PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fB PflOff.size) (hMFS : spansDisjoint mData MktOff.size fS PflOff.size)
    (hBS : spansDisjoint fB PflOff.size fS PflOff.size)
    (hmNW : (s.readU64 (argsPtr + 0)).toNat + 32 ≤ 2 ^ 64) (hMkHi : STACK_MEM_HI.toNat ≤ (s.readU64 (argsPtr + 0)).toNat)
    (hDisjMKD : spansDisjoint dData DexOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKM : spansDisjoint mData MktOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKB : spansDisjoint fB PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKS : spansDisjoint fS PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (hMktI : readPubkey s (s.readU64 (argsPtr + 0)) = mktI) (hSp : StackRoom s 2232)
    (hok : Program.tradeNettedCore dData mData fB fS argsPtr s = .ok () s') :
    OCohPair mktI fB fS s s' := by
  let mktKeyPtr := s.readU64 (argsPtr + 0); let qty := s.readU64 (argsPtr + 16)
  let allowWide := s.readU8 (argsPtr + 9); let execPrice := s.readU64 (argsPtr + 24); let freshCtx := s.readU64 (argsPtr + 32)
  unfold Program.tradeNettedCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeB, s1, hCapB, hok⟩
  have ⟨hAcc1, hSt1⟩ := kernel_legCloseCapU64_spec mData fB _ SIDE_SHORT closeB s s1 (hSp.mono (by omega)) hCapB
  have hC01 := otherPubkeyCohPres_accMem (mktI := mktI) hfB hfS hAcc1; have hSp1 := hSt1.room_after (need := 2224) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCapS, hok⟩
  have ⟨hAcc2, hSt2⟩ := kernel_legCloseCapU64_spec mData fS _ SIDE_LONG closeS s1 s2 (hSp1.mono (by omega)) hCapS
  have hC12 := otherPubkeyCohPres_accMem (mktI := mktI) hfB hfS hAcc2; have hSp2 := hSt2.room_after (need := 2216) hSp1
  rw [bind_ok_iff] at hok; rcases hok with ⟨subArgs, s2a, hAlloc, hok⟩; rw [stackAlloc_ok_iff] at hAlloc; rcases hAlloc with ⟨hSubEq, hS2a⟩
  have hSubNat : subArgs.toNat = s2.stackSp.toNat - 40 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [hSubEq, show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 from by decide, u64_sub_toNat_noWrap (by rw [h40]; have := hSp2.1; omega), h40]
  have hSubBound : 40 ≤ s2.stackSp.toNat ∧ subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := ⟨by have := hSp2.1; omega, by have := hSp2.2; rw [hSubNat]; have := hSp2.1; omega⟩
  have hSt2a : s2a.stackSp = subArgs ∧ s2a.mem = s2.mem := by rw [hS2a]; exact ⟨rfl, rfl⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
  have hA23_1 : AccMemUnchanged s2 s3b := by
    rw [hW1]; exact fun x hx => (accMemUnchanged_stackWrite64 subArgs 0 mktKeyPtr s2a hSubBound.2 (by decide) x hx).trans (congrFun hSt2a.2 x)
  have hA23_2 : AccMemUnchanged s3b s3c := by rw [hW2]; exact accMemUnchanged_stackWrite64 subArgs 24 execPrice s3b hSubBound.2 (by decide)
  have hA23_3 : AccMemUnchanged s3c s3 := by rw [hW3]; exact accMemUnchanged_stackWrite64 subArgs 32 freshCtx s3c hSubBound.2 (by decide)
  have hA23 : AccMemUnchanged s2 s3 := hA23_1.trans (hA23_2.trans hA23_3)
  have hC23 := otherPubkeyCohPres_accMem (mktI := mktI) hfB hfS hA23
  have hSpEq3 : s3.stackSp = subArgs := by rw [hW3, hW2, hW1]; change s2a.stackSp = subArgs; exact hSt2a.1
  have hSt23 : StackStep s2 s3 40 := by unfold StackStep; rw [hSpEq3, hSubNat]; have := hSp2.1; omega
  have hSp3 := hSt23.room_after (need := 2176) hSp2
  have hSubSp3 : s3.stackSp.toNat ≤ subArgs.toNat := by rw [hSpEq3]; exact Nat.le_refl _
  have hHi := STACK_MEM_HI.toNat_lt
  have h0 : (0 : UInt64).toNat = 0 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
  have hAdd0 : (subArgs + 0).toNat = subArgs.toNat := by rw [u64_add_toNat_noWrap (by omega), h0]; omega
  have hNW0 : (subArgs + 0).toNat + 8 ≤ 2 ^ 64 := by rw [hAdd0]; omega
  have hReadSub0_s3 : s3.readU64 (subArgs + 0) = mktKeyPtr := by
    have hNW24 : (subArgs + 24).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega), h24]; omega
    have hNW32 : (subArgs + 32).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega), h32]; omega
    have hD24 : ∀ x, inSpan (subArgs + 0) 8 x → ¬ inSpan (subArgs + 24) 8 x := fun x hx hy => by
      unfold inSpan at hx hy; rw [hAdd0, h8] at hx; rw [u64_add_toNat_noWrap (by omega), h24, h8] at hy; omega
    have hD32 : ∀ x, inSpan (subArgs + 0) 8 x → ¬ inSpan (subArgs + 32) 8 x := fun x hx hy => by
      unfold inSpan at hx hy; rw [hAdd0, h8] at hx; rw [u64_add_toNat_noWrap (by omega), h32, h8] at hy; omega
    rw [hW3, readU64_eq_of_memEqRange hNW0 (fun x hx => mem_writeU64_outside_span _ _ x _ hNW32 (hD32 x hx))]
    rw [hW2, readU64_eq_of_memEqRange hNW0 (fun x hx => mem_writeU64_outside_span _ _ x _ hNW24 (hD24 x hx))]
    rw [hW1]; exact readU64_writeU64_same' _ _ _
  have hMktKey_s3 : readPubkey s3 mktKeyPtr = mktI :=
    (readPubkey_eq_of_memEqRange hmNW fun x hx => (hAcc1.trans (hAcc2.trans hA23)) x fun hlt => by have := Nat.le_trans hMkHi hx.1; omega).trans hMktI
  have hSub0_inv : ∀ {st : SvmState} {o v : UInt64}, st.readU64 (subArgs + 0) = mktKeyPtr → o = 8 ∨ o = 16 →
      (st.writeU64 (subArgs + o) v).readU64 (subArgs + 0) = mktKeyPtr := fun {st o v} hPre ho => by
    have hNWO : (subArgs + o).toNat + 8 ≤ 2 ^ 64 := by
      rcases ho with rfl | rfl; rw [u64_add_toNat_noWrap (by omega), h8]; omega; rw [u64_add_toNat_noWrap (by omega), h16]; omega
    have hDisj : ∀ x, inSpan (subArgs + 0) 8 x → ¬ inSpan (subArgs + o) 8 x := fun x hx hy => by
      rcases ho with rfl | rfl; unfold inSpan at hx hy; rw [hAdd0, h8] at hx; rw [u64_add_toNat_noWrap (by omega), h8] at hy; omega
      unfold inSpan at hx hy; rw [hAdd0, h8] at hx; rw [u64_add_toNat_noWrap (by omega), h16] at hy; omega
    rw [readU64_eq_of_memEqRange hNW0 (fun x hx => mem_writeU64_outside_span _ _ x _ hNWO (hDisj x hx)), hPre]
  have hSt64 : ∀ {st st' : SvmState} {o v : UInt64}, o = 8 ∨ o = 16 →
      st.readU64 (subArgs + 0) = mktKeyPtr → storeU64 subArgs o v st = .ok () st' →
      AccMemUnchanged st st' ∧ st'.stackSp = st.stackSp ∧ st'.readU64 (subArgs + 0) = mktKeyPtr ∧
      (o = 8 → st'.readU8 (subArgs + 8) = v.toUInt8) ∧ (o = 16 → st'.readU8 (subArgs + 8) = st.readU8 (subArgs + 8)) := by
    intro st st' o v ho hPre hw; rw [storeU64_ok_iff] at hw; subst st'
    have hNW8 : (subArgs + 8).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega), h8]; omega
    have hNW16 : (subArgs + 16).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega), h16]; omega
    refine ⟨accMemUnchanged_stackWrite64 subArgs o v st hSubBound.2 (by rcases ho with rfl | rfl <;> decide), rfl, hSub0_inv hPre ho,
      (fun h => by subst h; exact readU8_writeU64_same_c st (subArgs + 8) v hNW8),
      (fun h => by
        subst h; exact mem_writeU64_outside_span _ _ _ v hNW16 fun hIn => by
          unfold inSpan at hIn; rw [u64_add_toNat_noWrap (by omega), h16] at hIn; rw [u64_add_toNat_noWrap (by omega), h8] at hIn; omega)⟩
  have hSt8 : ∀ {st st' : SvmState} {v : UInt8},
      st.readU64 (subArgs + 0) = mktKeyPtr → storeU8 subArgs 9 v st = .ok () st' →
      AccMemUnchanged st st' ∧ st'.stackSp = st.stackSp ∧ st'.readU64 (subArgs + 0) = mktKeyPtr ∧
      st'.readU8 (subArgs + 8) = st.readU8 (subArgs + 8) := by
    intro st st' v hPre hw; rw [storeU8_ok_iff] at hw; subst st'
    have hDisj0 : ∀ x, inSpan (subArgs + 0) 8 x → x ≠ subArgs + 9 := fun x hx he => by
      unfold inSpan at hx; rw [hAdd0, h8] at hx; rw [he, u64_add_toNat_noWrap (by omega), h9] at hx; omega
    refine ⟨accMemUnchanged_stackWrite8 subArgs 9 v st hSubBound.2 (by decide), rfl,
      (by rw [readU64_eq_of_memEqRange hNW0 (fun x hx => mem_writeU8_ne _ _ x _ (hDisj0 x hx)), hPre]),
      mem_writeU8_ne _ _ _ v fun he => by have := congrArg UInt64.toNat he; rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), h8, h9] at this; omega⟩
  have hCallTC : ∀ {nNeed : Nat} {f1 f2 : Ptr} (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
      (hDF1 : spansDisjoint dData DexOff.size f1 PflOff.size) (hDF2 : spansDisjoint dData DexOff.size f2 PflOff.size)
      (hMF1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hMF2 : spansDisjoint mData MktOff.size f2 PflOff.size)
      (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hDMK1 : spansDisjoint f1 PflOff.size mktKeyPtr 32) (hDMK2 : spansDisjoint f2 PflOff.size mktKeyPtr 32)
      {sa sb : SvmState} (hNeed : tradeCoreStackNeed (sa.readU8 (subArgs + 8)) ≤ nNeed) (hSpA : StackRoom sa nNeed)
      (hSubLe : sa.stackSp.toNat ≤ subArgs.toNat) (hS0 : sa.readU64 (subArgs + 0) = mktKeyPtr) (hMkA : readPubkey sa mktKeyPtr = mktI)
      (hRun : Program.tradeCore dData mData f1 f2 subArgs sa = .ok () sb),
      OCohPair mktI f1 f2 sa sb ∧ StackStep sa sb nNeed ∧ sb.stackSp.toNat ≤ subArgs.toNat ∧ sb.readU64 (subArgs + 0) = mktKeyPtr ∧ readPubkey sb mktKeyPtr = mktI := by
    intro nNeed f1 f2 hf1 hf2 hDF1 hDF2 hMF1 hMF2 h12 hDMK1 hDMK2 sa sb hNeed hSpA hSubLe hS0 hMkA hRun
    have hC := otherPubkeyCohPres_tradeCore mktI hd hm hf1 hf2 hDM hDF1 hDF2 hMF1 hMF2 h12
      (by rw [hS0]; exact hmNW) (by rw [hS0]; exact hMkHi) (by rw [hS0]; exact hDMK1) (by rw [hS0]; exact hDMK2) (by rw [hS0]; exact hMkA) (hSpA.mono hNeed) hRun
    have hCore := (kernel_tradeCore_core_spec dData mData f1 f2 subArgs sa sb hd hm hf1 hf2 hDM hDF1 hDF2 hMF1 hMF2 h12 (hSpA.mono hNeed) hRun).mono hNeed
    have hCF := (cf_tradeCore hd hm hf1 hf2 (hSpA.mono hNeed) hRun).mono hNeed
    have hS0' : sb.readU64 (subArgs + 0) = mktKeyPtr := by
      rw [← hS0]; exact readU64_eq_of_memEqRange hNW0 fun x hx =>
        hCF.2 x (by unfold inSpan at hx; rw [hAdd0] at hx; omega) (by unfold inSpan at hx; rw [hAdd0, h8] at hx; omega)
    have hMkB : readPubkey sb mktKeyPtr = mktI := (readPubkey_eq_of_memEqRange hmNW fun x hx =>
      hCore.memOut x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega) fun hTC => by
        rcases tradeCoreFootprint_sub_spans hd hm hf1 hf2 hTC with h | h | h | h
        · exact spansDisjoint_elim hDisjMKD h hx
        · exact spansDisjoint_elim hDisjMKM h hx
        · exact spansDisjoint_elim hDMK1 h hx
        · exact spansDisjoint_elim hDMK2 h hx).trans hMkA
    exact ⟨hC, hCore.st, Nat.le_trans hCore.st.2 hSubLe, hS0', hMkB⟩
  let cBoth := if qty < (if closeB < closeS then closeB else closeS) then qty else (if closeB < closeS then closeB else closeS)
  let rem1 := qty - cBoth
  let ph3Body : UInt64 → SolanaM Unit := fun rem2 =>
    if rem2 > 0 then do storeU64 subArgs 8 0; storeU64 subArgs 16 rem2; Program.tradeCore dData mData fB fS subArgs else pure ()
  have hPh3 : ∀ (rem2 : UInt64) (s4 st : SvmState), OCohPair mktI fB fS s3 s4 → OCohPair mktI fB fS s4 st →
      StackRoom st 736 → st.stackSp.toNat ≤ subArgs.toNat → st.readU64 (subArgs + 0) = mktKeyPtr → readPubkey st mktKeyPtr = mktI →
      ph3Body rem2 st = .ok () s' → OCohPair mktI fB fS s s' := fun rem2 s4 st hC34 hC4st hSpSt hSubSt hS0St hMkSt hTail => by
    have hC0st := ((hC01.trans hC12).trans (hC23.trans hC34)).trans hC4st
    rcases ite_sol_cases hTail with hP | hNP
    · rw [bind_ok_iff] at hP; rcases hP with ⟨_, sa1, hW1, hP⟩; have ⟨hA1, hSpEq1, hS01, hM1, _⟩ := hSt64 (Or.inl rfl) hS0St hW1
      rw [bind_ok_iff] at hP; rcases hP with ⟨_, sa2, hW2, hP⟩; have ⟨hA2, hSpEq2, hS02, _, hM2⟩ := hSt64 (Or.inr rfl) hS01 hW2
      have hAccW := hA1.trans hA2; have hMkw := (readPubkey_eq_of_memEqRange hmNW fun x hx => hAccW x fun hlt => by have := Nat.le_trans hMkHi hx.1; omega).trans hMkSt
      have hSpSa2 : StackRoom sa2 736 := by unfold StackRoom at hSpSt ⊢; rwa [hSpEq2, hSpEq1]
      have hSubSa2 : sa2.stackSp.toNat ≤ subArgs.toNat := by rw [hSpEq2, hSpEq1]; exact hSubSt
      have hNeed0 : tradeCoreStackNeed (sa2.readU8 (subArgs + 8)) ≤ 736 := by unfold tradeCoreStackNeed; rw [hM2 rfl, hM1 rfl]; decide
      have ⟨hCt, _, _, _, _⟩ := hCallTC hfB hfS hDFB hDFS hMFB hMFS hBS hDisjMKB hDisjMKS hNeed0 hSpSa2 hSubSa2 hS02 hMkw hP
      exact hC0st.trans ((otherPubkeyCohPres_accMem (mktI := mktI) hfB hfS hAccW).trans hCt)
    · rw [pure_ok_iff] at hNP; rcases hNP with ⟨_, hs'⟩; subst s'; exact hC0st
  have hAfterPh1 : ∀ (s4 : SvmState), OCohPair mktI fB fS s3 s4 → StackRoom s4 1472 →
      s4.stackSp.toNat ≤ subArgs.toNat → s4.readU64 (subArgs + 0) = mktKeyPtr → readPubkey s4 mktKeyPtr = mktI →
      (if rem1 > 0 then do
         let remS ← Program.legCloseCapU64 mData fS (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
         let remB ← Program.legCloseCapU64 mData fB (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
         if remS > 0 then
           let cHo := if rem1 < remS then rem1 else remS
           storeU64 subArgs 8 2; storeU64 subArgs 16 cHo; Program.tradeCore dData mData fS fB subArgs; ph3Body (rem1 - cHo)
         else if remB > 0 then
           let cHo := if rem1 < remB then rem1 else remB
           storeU64 subArgs 8 3; storeU64 subArgs 16 cHo; Program.tradeCore dData mData fB fS subArgs; ph3Body (rem1 - cHo)
         else ph3Body rem1
       else ph3Body rem1) s4 = .ok () s' → OCohPair mktI fB fS s s' := fun s4 hC34 hSp4 hSub4 hS0_4 hMk4 hok1 => by
    rcases ite_sol_cases hok1 with hR1 | hNR1
    · rw [bind_ok_iff] at hR1; rcases hR1 with ⟨remS, s4a, hRS, hR1⟩
      have ⟨hAccA, hStA⟩ := kernel_legCloseCapU64_spec mData fS _ SIDE_LONG remS s4 s4a (hSp4.mono (by omega)) hRS
      have hCfA := cf_legCloseCapU64_l (hSp4.mono (by omega)) hRS; have hSp4a := hStA.room_after (need := 1464) hSp4
      rw [bind_ok_iff] at hR1; rcases hR1 with ⟨remB, s4b, hRB, hR1⟩
      have ⟨hAccB, hStB⟩ := kernel_legCloseCapU64_spec mData fB _ SIDE_SHORT remB s4a s4b (hSp4a.mono (by omega)) hRB
      have hCfB := cf_legCloseCapU64_l (hSp4a.mono (by omega)) hRB; have hSp4b := hStB.room_after (need := 1456) hSp4a
      have hSub4a : s4a.stackSp.toNat ≤ subArgs.toNat := Nat.le_trans hStA.2 hSub4
      have hSub4b : s4b.stackSp.toNat ≤ subArgs.toNat := Nat.le_trans hStB.2 hSub4a
      have hC4b := otherPubkeyCohPres_accMem (mktI := mktI) hfB hfS (hAccA.trans hAccB)
      have hS04a : s4a.readU64 (subArgs + 0) = mktKeyPtr := (readU64_eq_of_memEqRange hNW0 fun x hx =>
        hCfA.2 x (by unfold inSpan at hx; rw [hAdd0] at hx; omega) (by unfold inSpan at hx; rw [hAdd0, h8] at hx; omega)).trans hS0_4
      have hS04b : s4b.readU64 (subArgs + 0) = mktKeyPtr := (readU64_eq_of_memEqRange hNW0 fun x hx =>
        hCfB.2 x (by unfold inSpan at hx; rw [hAdd0] at hx; omega) (by unfold inSpan at hx; rw [hAdd0, h8] at hx; omega)).trans hS04a
      have hMk4b := (readPubkey_eq_of_memEqRange hmNW fun x hx => (hAccA.trans hAccB) x fun hlt => by have := Nat.le_trans hMkHi hx.1; omega).trans hMk4
      rcases ite_sol_cases hR1 with hS | hNS
      · rw [bind_ok_iff] at hS; rcases hS with ⟨_, sb1, hW1, hS⟩; have ⟨hA1, hSp1e, hS01, hM1, _⟩ := hSt64 (Or.inl rfl) hS04b hW1
        rw [bind_ok_iff] at hS; rcases hS with ⟨_, sb2, hW2, hS⟩; have ⟨hA2, hSp2e, hS02, _, hM2⟩ := hSt64 (Or.inr rfl) hS01 hW2
        rw [bind_ok_iff] at hS; rcases hS with ⟨_, s5, hTC, hTail⟩
        have hAccW := hA1.trans hA2; have hMkw := (readPubkey_eq_of_memEqRange hmNW fun x hx => hAccW x fun hlt => by have := Nat.le_trans hMkHi hx.1; omega).trans hMk4b
        have hSpSb2 : StackRoom sb2 1456 := by unfold StackRoom at hSp4b ⊢; rwa [hSp2e, hSp1e]
        have hSubSb2 : sb2.stackSp.toNat ≤ subArgs.toNat := by rw [hSp2e, hSp1e]; exact hSub4b
        have hNeed2 : tradeCoreStackNeed (sb2.readU8 (subArgs + 8)) ≤ 704 := by unfold tradeCoreStackNeed; rw [hM2 rfl, hM1 rfl]; decide
        have ⟨hCt, hSt5, hSub5, hS05, hMk5⟩ := hCallTC hfS hfB hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) hDisjMKS hDisjMKB hNeed2 (hSpSb2.mono (by omega)) hSubSb2 hS02 hMkw hTC
        exact hPh3 _ s4 s5 hC34 (hC4b.trans ((otherPubkeyCohPres_accMem (mktI := mktI) hfB hfS hAccW).trans hCt.symm))
          (hSt5.room_after (need := 736) (hSpSb2.mono (by omega))) hSub5 hS05 hMk5 hTail
      · rcases ite_sol_cases hNS with hB | hNB
        · rw [bind_ok_iff] at hB; rcases hB with ⟨_, sb1, hW1, hB⟩; have ⟨hA1, hSp1e, hS01, hM1, _⟩ := hSt64 (Or.inl rfl) hS04b hW1
          rw [bind_ok_iff] at hB; rcases hB with ⟨_, sb2, hW2, hB⟩; have ⟨hA2, hSp2e, hS02, _, hM2⟩ := hSt64 (Or.inr rfl) hS01 hW2
          rw [bind_ok_iff] at hB; rcases hB with ⟨_, s5, hTC, hTail⟩
          have hAccW := hA1.trans hA2; have hMkw := (readPubkey_eq_of_memEqRange hmNW fun x hx => hAccW x fun hlt => by have := Nat.le_trans hMkHi hx.1; omega).trans hMk4b
          have hSpSb2 : StackRoom sb2 1456 := by unfold StackRoom at hSp4b ⊢; rwa [hSp2e, hSp1e]
          have hSubSb2 : sb2.stackSp.toNat ≤ subArgs.toNat := by rw [hSp2e, hSp1e]; exact hSub4b
          have hNeed3 : tradeCoreStackNeed (sb2.readU8 (subArgs + 8)) ≤ 704 := by unfold tradeCoreStackNeed; rw [hM2 rfl, hM1 rfl]; decide
          have ⟨hCt, hSt5, hSub5, hS05, hMk5⟩ := hCallTC hfB hfS hDFB hDFS hMFB hMFS hBS hDisjMKB hDisjMKS hNeed3 (hSpSb2.mono (by omega)) hSubSb2 hS02 hMkw hTC
          exact hPh3 _ s4 s5 hC34 (hC4b.trans ((otherPubkeyCohPres_accMem (mktI := mktI) hfB hfS hAccW).trans hCt))
            (hSt5.room_after (need := 736) (hSpSb2.mono (by omega))) hSub5 hS05 hMk5 hTail
        · exact hPh3 _ s4 s4b hC34 hC4b (hSp4b.mono (by omega)) hSub4b hS04b hMk4b hNB
    · exact hPh3 _ s4 s4 hC34 (OCohPair.refl _ _ _ _) (hSp4.mono (by omega)) hSub4 hS0_4 hMk4 hNR1
  rcases ite_sol_cases hok with hPos | hZ
  · rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sa1, hW1, hPos⟩; have ⟨hA1, hSp1e, hS01, hM1, _⟩ := hSt64 (Or.inl rfl) hReadSub0_s3 hW1
    rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sa2, hW2, hPos⟩; have ⟨hA2, hSp2e, hS02, hM2⟩ := hSt8 hS01 hW2
    rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sa3, hW3, hPos⟩; have ⟨hA3, hSp3e, hS03, _, hM3⟩ := hSt64 (Or.inr rfl) hS02 hW3
    rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s4, hTC, hTail⟩
    have hAccW := hA1.trans (hA2.trans hA3)
    have hMkw := (readPubkey_eq_of_memEqRange hmNW fun x hx => hAccW x fun hlt => by have := Nat.le_trans hMkHi hx.1; omega).trans hMktKey_s3
    have hSpSa3 : StackRoom sa3 2176 := by unfold StackRoom at hSp3 ⊢; rwa [hSp3e, hSp2e, hSp1e]
    have hSubSa3 : sa3.stackSp.toNat ≤ subArgs.toNat := by rw [hSp3e, hSp2e, hSp1e]; exact hSubSp3
    have hNeed1 : tradeCoreStackNeed (sa3.readU8 (subArgs + 8)) ≤ 704 := by unfold tradeCoreStackNeed; rw [hM3 rfl, hM2, hM1 rfl]; decide
    have ⟨hCt, hSt4, hSub4, hS04, hMk4⟩ := hCallTC hfS hfB hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) hDisjMKS hDisjMKB hNeed1 (hSpSa3.mono (by omega)) hSubSa3 hS03 hMkw hTC
    exact hAfterPh1 s4 ((otherPubkeyCohPres_accMem (mktI := mktI) hfB hfS hAccW).trans hCt.symm)
      (hSt4.room_after (need := 1472) hSpSa3) hSub4 hS04 hMk4 hTail
  · exact hAfterPh1 s3 (OCohPair.refl _ _ _ _) (hSp3.mono (by omega)) hSubSp3 hReadSub0_s3 hMktKey_s3 hZ

theorem OtherPubkeyCohPres.preserves_legs_for_other_mkt {mktI mktKey : Pubkey} {fData : Ptr} {s s' : SvmState}
    (h : OtherPubkeyCohPres mktI fData s s') (hNe : mktKey ≠ mktI) :
    ∀ j < 8, let lp := Program.legPtrAt fData (UInt64.ofNat j)
      ((s.readU8 (lp + LegOff.active) ≠ 0 ∧ readPubkey s (lp + LegOff.market) = mktKey) ∨
       (s'.readU8 (lp + LegOff.active) ≠ 0 ∧ readPubkey s' (lp + LegOff.market) = mktKey)) →
      Leg5FieldsEq fData s s' j := fun j hj hOr => by
  rcases hOr with ⟨hA, hM⟩ | ⟨hA', hM'⟩
  · exact (h.other j hj).1 hA (by rw [hM]; exact hNe)
  · rcases (h.other j hj).2 with h0 | hMI | hEq
    · exact absurd h0 hA'
    · exact absurd (hM'.symm.trans hMI) hNe
    · exact hEq

/-! ===========================================================================
    SECTION 2: `sanitizeState` & `SimAgree` SINGLE-MARKET COHERENCE TRANSPORT
    =========================================================================== -/

private def slotBad (mktK : Pubkey) (fData : Ptr) (s : SvmState) (j : Nat) : Prop :=
  let lp := Program.legPtrAt fData (UInt64.ofNat j)
  s.readU8 (lp + LegOff.active) ≠ 0 ∧ readPubkey s (lp + LegOff.market) ≠ mktK ∧
  ¬ ((s.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ s.readU64 (lp + LegOff.rawBasis) = 0) ∨
     ((s.readU8 (lp + LegOff.side) = SIDE_LONG ∨ s.readU8 (lp + LegOff.side) = SIDE_SHORT) ∧
       0 < (s.readU64 (lp + LegOff.rawBasis)).toNat))

private def BadAddr (mktK : Pubkey) (f1 f2 : Ptr) (s : SvmState) (x : Ptr) : Prop :=
  (∃ j < 8, slotBad mktK f1 s j ∧ let lp := Program.legPtrAt f1 (UInt64.ofNat j); inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) ∨
  (∃ j < 8, slotBad mktK f2 s j ∧ let lp := Program.legPtrAt f2 (UInt64.ofNat j); inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.rawBasis) 8 x)

private noncomputable def sanitizeState (mktK : Pubkey) (f1 f2 : Ptr) (s : SvmState) : SvmState :=
  { s with mem := fun x => @ite _ (BadAddr mktK f1 f2 s x) (Classical.propDecidable _) 0 (s.mem x) }

private theorem badAddr_sub_pfls {mktK : Pubkey} {f1 f2 : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) {x : Ptr} (h : BadAddr mktK f1 f2 s0 x) :
    inSpan f1 PflOff.size x ∨ inSpan f2 PflOff.size x := by
  have hSub : ∀ {f : Ptr} (hf : PflPtrValid f) {j : Nat} (hj : j < 8),
      (inSpan (Program.legPtrAt f (UInt64.ofNat j) + LegOff.side) 1 x ∨
       inSpan (Program.legPtrAt f (UInt64.ofNat j) + LegOff.rawBasis) 8 x) →
      inSpan f PflOff.size x := fun {f} hf {j} hj hIn => by
    have hLp := legPtrAt_spanValid hf (ofNat_lt8 hj)
    rcases hIn with hS | hR
    · exact legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) (hLp.inSpan_sub (by decide) hS)
    · exact legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) (hLp.inSpan_sub (by decide) hR)
  rcases h with ⟨j, hj, _, hIn⟩ | ⟨j, hj, _, hIn⟩
  · exact Or.inl (hSub hf1 hj hIn)
  · exact Or.inr (hSub hf2 hj hIn)

private theorem badAddr_disj_span {mktK : Pubkey} {f1 f2 p w : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h1 : spansDisjoint p w f1 PflOff.size) (h2 : spansDisjoint p w f2 PflOff.size)
    {x : Ptr} (hx : inSpan p w x) : ¬ BadAddr mktK f1 f2 s0 x := fun hB => by
  rcases badAddr_sub_pfls hf1 hf2 hB with h | h
  · exact spansDisjoint_elim h1 hx h
  · exact spansDisjoint_elim h2 hx h

private theorem badAddr_disj_hdr {mktK : Pubkey} {f1 f2 : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    {x : Ptr} (hx : inSpan f1 PflOff.headerSize x) : ¬ BadAddr mktK f1 f2 s0 x := fun hB => by
  have hSub : ∀ {f : Ptr} (hf : PflPtrValid f) {j : Nat} (hj : j < 8),
      (inSpan (Program.legPtrAt f (UInt64.ofNat j) + LegOff.side) 1 x ∨
       inSpan (Program.legPtrAt f (UInt64.ofNat j) + LegOff.rawBasis) 8 x) →
      inSpan (f + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x := fun {f} hf {j} hj hIn => by
    have hLp := legPtrAt_spanValid hf (ofNat_lt8 hj)
    rcases hIn with hS | hR
    · exact legPtrAt_inSpan_legs hf (ofNat_lt8 hj) (hLp.inSpan_sub (by decide) hS)
    · exact legPtrAt_inSpan_legs hf (ofNat_lt8 hj) (hLp.inSpan_sub (by decide) hR)
  have hx0 : inSpan (f1 + 0) PflOff.headerSize x := by rwa [u64_add_0]
  rcases hB with ⟨j, hj, _, hIn⟩ | ⟨j, hj, _, hIn⟩
  · exact otherPubkeyCohPres_hdr_disj hf1 (by decide) hx0 (hSub hf1 hj hIn)
  · exact spansDisjoint_elim h12 (hf1.inSpan_sub (off := 0) (w := PflOff.headerSize) (by decide) hx0)
      (hf2.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) (hSub hf2 hj hIn))

private theorem badAddr_disj_other_field {mktK : Pubkey} {f1 f2 : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    {j : Nat} (hj : j < 8) {o w : UInt64} (ho : o.toNat + w.toNat ≤ 104)
    (hDisjS : o.toNat + w.toNat ≤ 1 ∨ 2 ≤ o.toNat) (hDisjR : o.toNat + w.toNat ≤ 48 ∨ 56 ≤ o.toNat)
    {x : Ptr} (hx : inSpan (Program.legPtrAt f1 (UInt64.ofNat j) + o) w x) :
    ¬ BadAddr mktK f1 f2 s0 x := fun hB => by
  have hLp1 := legPtrAt_spanValid hf1 (ofNat_lt8 hj)
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hx1 := hLp1.inSpan_sub (off := o) (w := w) (by rw [hStr]; exact ho) hx
  have hFD : ∀ {o2 w2 : UInt64}, o2.toNat + w2.toNat ≤ 104 →
      (o.toNat + w.toNat ≤ o2.toNat ∨ o2.toNat + w2.toNat ≤ o.toNat) →
      ¬ inSpan (Program.legPtrAt f1 (UInt64.ofNat j) + o2) w2 x := fun {o2 w2} ho2 hDj h2 => by
    have hb2 := hLp1.2
    have hnw1 := u64_add_toNat_noWrap (a := Program.legPtrAt f1 (UInt64.ofNat j)) (b := o) (by rw [hStr] at hb2; omega)
    have hnw2 := u64_add_toNat_noWrap (a := Program.legPtrAt f1 (UInt64.ofNat j)) (b := o2) (by rw [hStr] at hb2; omega)
    unfold inSpan at hx h2; rw [hnw1] at hx; rw [hnw2] at h2; omega
  have hSideN : LegOff.side.toNat = 1 := rfl
  have hRbN : LegOff.rawBasis.toNat = 48 := rfl
  have h1N : (1 : UInt64).toNat = 1 := rfl
  have h8N : (8 : UInt64).toNat = 8 := rfl
  rcases hB with ⟨j', hj', _, hIn⟩ | ⟨j', hj', _, hIn⟩
  · have hLp' := legPtrAt_spanValid hf1 (ofNat_lt8 hj')
    by_cases he : j = j'
    · subst he
      rcases hIn with hS | hR
      · exact hFD (o2 := LegOff.side) (w2 := 1) (by decide) (by rw [hSideN, h1N]; omega) hS
      · exact hFD (o2 := LegOff.rawBasis) (w2 := 8) (by decide) (by rw [hRbN, h8N]; omega) hR
    · have hDisjJ := legPtrAt_disj_slots hf1 (ofNat_lt8 hj) (ofNat_lt8 hj') fun hEq => he (by
        have := congrArg UInt64.toNat hEq; rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this)
      rcases hIn with hS | hR
      · exact spansDisjoint_elim hDisjJ hx1 (hLp'.inSpan_sub (by decide) hS)
      · exact spansDisjoint_elim hDisjJ hx1 (hLp'.inSpan_sub (by decide) hR)
  · have hLp' := legPtrAt_spanValid hf2 (ofNat_lt8 hj')
    have hxP1 := legPtrAt_inSpan_pfl hf1 (ofNat_lt8 hj) hx1
    rcases hIn with hS | hR
    · exact spansDisjoint_elim h12 hxP1 (legPtrAt_inSpan_pfl hf2 (ofNat_lt8 hj') (hLp'.inSpan_sub (by decide) hS))
    · exact spansDisjoint_elim h12 hxP1 (legPtrAt_inSpan_pfl hf2 (ofNat_lt8 hj') (hLp'.inSpan_sub (by decide) hR))

private theorem badAddr_disj_nonBad_slot {mktK : Pubkey} {f1 f2 : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    {j : Nat} (hj : j < 8) (hOk : ¬ slotBad mktK f1 s0 j)
    {x : Ptr} (hx : inSpan (Program.legPtrAt f1 (UInt64.ofNat j)) PflOff.legStride x) :
    ¬ BadAddr mktK f1 f2 s0 x := fun hB => by
  have hxP1 := legPtrAt_inSpan_pfl hf1 (ofNat_lt8 hj) hx
  rcases hB with ⟨j', hj', hBad', hIn⟩ | ⟨j', hj', _, hIn⟩
  · have hLp' := legPtrAt_spanValid hf1 (ofNat_lt8 hj')
    have hne : j ≠ j' := fun he => hOk (he ▸ hBad')
    have hDisjJ := legPtrAt_disj_slots hf1 (ofNat_lt8 hj) (ofNat_lt8 hj') fun hEq => hne (by
      have := congrArg UInt64.toNat hEq; rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this)
    rcases hIn with hS | hR
    · exact spansDisjoint_elim hDisjJ hx (hLp'.inSpan_sub (by decide) hS)
    · exact spansDisjoint_elim hDisjJ hx (hLp'.inSpan_sub (by decide) hR)
  · have hLp' := legPtrAt_spanValid hf2 (ofNat_lt8 hj')
    rcases hIn with hS | hR
    · exact spansDisjoint_elim h12 hxP1 (legPtrAt_inSpan_pfl hf2 (ofNat_lt8 hj') (hLp'.inSpan_sub (by decide) hS))
    · exact spansDisjoint_elim h12 hxP1 (legPtrAt_inSpan_pfl hf2 (ofNat_lt8 hj') (hLp'.inSpan_sub (by decide) hR))

private structure SimAgree (Bad : UInt64 → Prop) (stackHi : Ptr) (s t : SvmState) : Prop where
  mem : ∀ x : UInt64, stackHi.toNat ≤ x.toNat → ¬ Bad x → t.mem x = s.mem x
  badZ : ∀ x : UInt64, Bad x → t.mem x = 0
  spGe : s.stackSp.toNat ≤ t.stackSp.toNat
  spHi : t.stackSp.toNat ≤ stackHi.toNat
  slot : t.slot = s.slot

private theorem SimAgree.of_sanitize {mktK : Pubkey} {f1 f2 stackHi : Ptr} {s : SvmState}
    (hSp : s.stackSp.toNat ≤ stackHi.toNat) :
    SimAgree (BadAddr mktK f1 f2 s) stackHi s (sanitizeState mktK f1 f2 s) :=
  ⟨fun x _ hNB => by unfold sanitizeState; simp [hNB],
   fun x hB => by unfold sanitizeState; simp [hB],
   Nat.le_refl _, hSp, rfl⟩

private theorem SimAgree.mono {Bad : UInt64 → Prop} {hi1 hi2 : Ptr} {s t : SvmState}
    (h : SimAgree Bad hi1 s t) (hle : hi1.toNat ≤ hi2.toNat) (ht : t.stackSp.toNat ≤ hi2.toNat) :
    SimAgree Bad hi2 s t :=
  { h with mem := fun x hx hNB => h.mem x (by omega) hNB, spHi := ht }

private theorem SimAgree.room {Bad : UInt64 → Prop} {stackHi : Ptr} {s t : SvmState} {n : Nat}
    (hSim : SimAgree Bad stackHi s t) (hHi : stackHi.toNat ≤ STACK_MEM_HI.toNat) (hSp : StackRoom s n) :
    StackRoom t n := ⟨Nat.le_trans hSp.1 hSim.spGe, Nat.le_trans hSim.spHi hHi⟩

private theorem SimAgree.readU8_eq {Bad : UInt64 → Prop} {stackHi p : Ptr} {s t : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hp : stackHi.toNat ≤ p.toNat) (hNB : ¬ Bad p) :
    t.readU8 p = s.readU8 p := hSim.mem p hp hNB

private theorem SimAgree.readU16_eq {Bad : UInt64 → Prop} {stackHi p : Ptr} {s t : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hp1 : stackHi.toNat ≤ p.toNat) (hp2 : p.toNat + 2 ≤ 2 ^ 64)
    (hNB : ∀ x, inSpan p 2 x → ¬ Bad x) : t.readU16 p = s.readU16 p := by
  have h1 : (1 : UInt64).toNat = 1 := rfl; have h2 : (2 : UInt64).toNat = 2 := rfl
  have e0 : t.mem p = s.mem p := hSim.mem p hp1 (hNB p ⟨Nat.le_refl _, by rw [h2]; omega⟩)
  have e1 : t.mem (p + 1) = s.mem (p + 1) := hSim.mem (p + 1)
    (by rw [u64_add_toNat_noWrap (by omega), h1]; omega)
    (hNB (p + 1) ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega), h1, h2]; omega⟩)
  unfold SvmState.readU16; rw [e0, e1]

private theorem SimAgree.readU64_eq {Bad : UInt64 → Prop} {stackHi p : Ptr} {s t : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hp1 : stackHi.toNat ≤ p.toNat) (hp2 : p.toNat + 8 ≤ 2 ^ 64)
    (hNB : ∀ x, inSpan p 8 x → ¬ Bad x) : t.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hp2 fun x hx => hSim.mem x (Nat.le_trans hp1 hx.1) (hNB x hx)

private theorem SimAgree.readPubkey_eq {Bad : UInt64 → Prop} {stackHi p : Ptr} {s t : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hp1 : stackHi.toNat ≤ p.toNat) (hp2 : p.toNat + 32 ≤ 2 ^ 64)
    (hNB : ∀ x, inSpan p 32 x → ¬ Bad x) : readPubkey t p = readPubkey s p :=
  readPubkey_eq_of_memEqRange hp2 fun x hx => hSim.mem x (Nat.le_trans hp1 hx.1) (hNB x hx)

private theorem bind_ok_mpr {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {b : β} {s s1 s2 : SvmState}
    (h1 : m s = .ok a s1) (h2 : f a s1 = .ok b s2) : (m >>= f) s = .ok b s2 :=
  (bind_ok_iff ..).mpr ⟨a, s1, h1, h2⟩

private theorem require_unit_ok {c : Bool} {err : UInt64} {s : SvmState} (hc : c = true) :
    SolanaM.require c err s = .ok () s :=
  (require_ok_iff ..).mpr ⟨hc, rfl⟩

private theorem sim_loadU8 {Bad : UInt64 → Prop} {stackHi p off : Ptr} {s t s' : SvmState} {v : UInt8}
    (hSim : SimAgree Bad stackHi s t) (hp1 : stackHi.toNat ≤ (p + off).toNat)
    (hNB : ¬ Bad (p + off)) (h : loadU8 p off s = .ok v s') :
    loadU8 p off t = .ok v t ∧ SimAgree Bad stackHi s' t := by
  rw [loadU8_ok_iff] at h; rcases h with ⟨hv, rfl⟩
  exact ⟨(loadU8_ok_iff ..).mpr ⟨hv.trans (hSim.readU8_eq hp1 hNB).symm, rfl⟩, hSim⟩

private theorem sim_loadU16 {Bad : UInt64 → Prop} {stackHi p off : Ptr} {s t s' : SvmState} {v : UInt16}
    (hSim : SimAgree Bad stackHi s t) (hp1 : stackHi.toNat ≤ (p + off).toNat) (hp2 : (p + off).toNat + 2 ≤ 2 ^ 64)
    (hNB : ∀ x, inSpan (p + off) 2 x → ¬ Bad x) (h : loadU16 p off s = .ok v s') :
    loadU16 p off t = .ok v t ∧ SimAgree Bad stackHi s' t := by
  unfold loadU16 rawLoadU16 at h ⊢; cases h; rw [hSim.readU16_eq hp1 hp2 hNB]; exact ⟨rfl, hSim⟩

private theorem sim_loadU64 {Bad : UInt64 → Prop} {stackHi p off : Ptr} {s t s' : SvmState} {v : UInt64}
    (hSim : SimAgree Bad stackHi s t) (hp1 : stackHi.toNat ≤ (p + off).toNat) (hp2 : (p + off).toNat + 8 ≤ 2 ^ 64)
    (hNB : ∀ x, inSpan (p + off) 8 x → ¬ Bad x) (h : loadU64 p off s = .ok v s') :
    loadU64 p off t = .ok v t ∧ SimAgree Bad stackHi s' t := by
  rw [loadU64_ok_iff] at h; rcases h with ⟨hv, rfl⟩
  exact ⟨(loadU64_ok_iff ..).mpr ⟨hv.trans (hSim.readU64_eq hp1 hp2 hNB).symm, rfl⟩, hSim⟩

private theorem badAddr_hi {mktK : Pubkey} {f1 f2 stackHi : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h1 : stackHi.toNat ≤ f1.toNat) (h2 : stackHi.toNat ≤ f2.toNat) :
    ∀ x, BadAddr mktK f1 f2 s0 x → stackHi.toNat ≤ x.toNat := fun x hB => by
  rcases badAddr_sub_pfls hf1 hf2 hB with h | h <;> exact Nat.le_trans (by first | exact h1 | exact h2) h.1

private theorem sim_storeU8 {Bad : UInt64 → Prop} {stackHi p off : Ptr} {v : UInt8} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hNB : ¬ Bad (p + off)) (h : storeU8 p off v s = .ok () s') :
    ∃ t', storeU8 p off v t = .ok () t' ∧ SimAgree Bad stackHi s' t' := by
  rw [storeU8_ok_iff] at h; subst s'
  refine ⟨t.writeU8 (p + off) v, (storeU8_ok_iff ..).mpr rfl, { hSim with
    mem := fun x hx hNBx => by
      by_cases he : x = p + off
      · subst he; rw [mem_writeU8_same, mem_writeU8_same]
      · rw [mem_writeU8_ne _ _ x v he, mem_writeU8_ne _ _ x v he]; exact hSim.mem x hx hNBx
    badZ := fun x hB => by
      have hne : x ≠ p + off := fun he => hNB (he ▸ hB)
      rw [mem_writeU8_ne _ _ x v hne]; exact hSim.badZ x hB }⟩

private theorem sim_storeU64 {Bad : UInt64 → Prop} {stackHi p off v : Ptr} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hp2 : (p + off).toNat + 8 ≤ 2 ^ 64)
    (hNB : ∀ x, inSpan (p + off) 8 x → ¬ Bad x) (h : storeU64 p off v s = .ok () s') :
    ∃ t', storeU64 p off v t = .ok () t' ∧ SimAgree Bad stackHi s' t' := by
  rw [storeU64_ok_iff] at h; subst s'
  refine ⟨t.writeU64 (p + off) v, (storeU64_ok_iff ..).mpr rfl, { hSim with
    mem := fun x hx hNBx => by
      by_cases hin : inSpan (p + off) 8 x
      · rcases hin with ⟨h1, h2⟩
        have hOff : ∃ b : Nat, b < 8 ∧ x = (p + off) + UInt64.ofNat b :=
          ⟨x.toNat - (p + off).toNat, by have : (8 : UInt64).toNat = 8 := rfl; omega, UInt64.toNat_inj.mp (by
            rw [u64_add_ofNat_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; omega)⟩
        rcases hOff with ⟨b, hb, rfl⟩
        have hbCases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
        rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          · unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
            simp [u64_add_assoc]
      · rw [mem_writeU64_outside_span _ _ x v hp2 hin, mem_writeU64_outside_span _ _ x v hp2 hin]
        exact hSim.mem x hx hNBx
    badZ := fun x hB => by
      have hin : ¬ inSpan (p + off) 8 x := fun h => hNB x h hB
      rw [mem_writeU64_outside_span _ _ x v hp2 hin]; exact hSim.badZ x hB }⟩

private theorem sim_addU64At {Bad : UInt64 → Prop} {stackHi p off delta : Ptr} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hp1 : stackHi.toNat ≤ (p + off).toNat) (hp2 : (p + off).toNat + 8 ≤ 2 ^ 64)
    (hNB : ∀ x, inSpan (p + off) 8 x → ¬ Bad x) (h : Program.addU64At p off delta s = .ok () s') :
    ∃ t', Program.addU64At p off delta t = .ok () t' ∧ SimAgree Bad stackHi s' t' := by
  unfold Program.addU64At at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨cur, s1, hLd, h⟩
  have ⟨hLdT, hSim1⟩ := sim_loadU64 hSim hp1 hp2 hNB hLd
  rw [bind_ok_iff] at h; rcases h with ⟨nv, s2, hAdd, hSt⟩
  unfold checkedAdd64 at hAdd; have ⟨hC, hP⟩ := bind_require_ok hAdd; rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, rfl⟩
  have hAddT : checkedAdd64 cur delta t = .ok (cur + delta) t := by
    unfold checkedAdd64; exact bind_ok_mpr (require_unit_ok hC) rfl
  obtain ⟨t', hStT, hSim'⟩ := sim_storeU64 hSim1 hp2 hNB hSt
  exact ⟨t', bind_ok_mpr hLdT (bind_ok_mpr hAddT hStT), hSim'⟩

private theorem sim_subU64At {Bad : UInt64 → Prop} {stackHi p off delta : Ptr} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hp1 : stackHi.toNat ≤ (p + off).toNat) (hp2 : (p + off).toNat + 8 ≤ 2 ^ 64)
    (hNB : ∀ x, inSpan (p + off) 8 x → ¬ Bad x) (h : Program.subU64At p off delta s = .ok () s') :
    ∃ t', Program.subU64At p off delta t = .ok () t' ∧ SimAgree Bad stackHi s' t' := by
  unfold Program.subU64At at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨cur, s1, hLd, h⟩
  have ⟨hLdT, hSim1⟩ := sim_loadU64 hSim hp1 hp2 hNB hLd
  rw [bind_ok_iff] at h; rcases h with ⟨nv, s2, hSub, hSt⟩
  unfold checkedSub64 at hSub; have ⟨hC, hP⟩ := bind_require_ok hSub; rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, rfl⟩
  have hSubT : checkedSub64 cur delta Err.arithmeticOverflow t = .ok (cur - delta) t := by
    unfold checkedSub64; exact bind_ok_mpr (require_unit_ok hC) rfl
  obtain ⟨t', hStT, hSim'⟩ := sim_storeU64 hSim1 hp2 hNB hSt
  exact ⟨t', bind_ok_mpr hLdT (bind_ok_mpr hSubT hStT), hSim'⟩

private theorem sim_getClockSlot {Bad : UInt64 → Prop} {stackHi : Ptr} {s t s' : SvmState} {curSlot : UInt64}
    (hSim : SimAgree Bad stackHi s t) (hHi : stackHi.toNat ≤ STACK_MEM_HI.toNat)
    (hBadHi : ∀ x, Bad x → stackHi.toNat ≤ x.toNat) (hSp : StackRoom s 41)
    (h : Program.getClockSlot s = .ok curSlot s') :
    ∃ t', Program.getClockSlot t = .ok curSlot t' ∧ SimAgree Bad stackHi s' t' := by
  have h40u : (40 : UInt64).toNat = 40 := rfl
  have hSpS41 : 40 < s.stackSp.toNat := hSp.1
  have hSpT41 : 40 < t.stackSp.toNat := Nat.lt_of_lt_of_le hSpS41 hSim.spGe
  have hSpS40 : 40 ≤ s.stackSp.toNat := Nat.le_of_lt hSpS41
  have hSpT40 : 40 ≤ t.stackSp.toNat := Nat.le_of_lt hSpT41
  have hSubS : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by rw [h40u]; exact hSpS40)
  have hSubT : (t.stackSp - 40).toNat = t.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by rw [h40u]; exact hSpT40)
  have hNeS : s.stackSp - 40 ≠ 0 := fun h0 => by
    have hZ : (s.stackSp - 40).toNat = 0 := by simp [h0]
    rw [hSubS] at hZ; omega
  have hNeT : t.stackSp - 40 ≠ 0 := fun h0 => by
    have hZ : (t.stackSp - 40).toNat = 0 := by simp [h0]
    rw [hSubT] at hZ; omega
  have hS := (prog_getClockSlot_ok_iff_leanSVM curSlot s s').mp h
  have ⟨hCur, hSpS', hMemS⟩ := getClockSlot_ok_spec curSlot s s' hSpS40 hNeS hS; subst hCur
  have hSlotS' : s'.slot = s.slot := (do_getSlot_ok hSpS41 hSp.2 hS).2.1
  rcases getClockSlot_succeeds t hSpT40 hNeT with ⟨t', hOkT, hSpT', hMemT⟩
  have hSlotT' : t'.slot = t.slot := (do_getSlot_ok hSpT41 (Nat.le_trans hSim.spHi hHi) hOkT).2.1
  refine ⟨t', (prog_getClockSlot_ok_iff_leanSVM s.slot t t').mpr (by rw [← hSim.slot]; exact hOkT),
    ⟨fun x hx hNB => by
      have hNS : ¬ inSpan (s.stackSp - 40) 40 x := fun hin => by
        unfold inSpan at hin; rw [hSubS, h40u] at hin; have := hSim.spGe; have := hSim.spHi; omega
      have hNT : ¬ inSpan (t.stackSp - 40) 40 x := fun hin => by
        unfold inSpan at hin; rw [hSubT, h40u] at hin; have := hSim.spHi; omega
      rw [hMemT x hNT, hMemS x hNS]; exact hSim.mem x hx hNB,
     fun x hB => by
      have hNT : ¬ inSpan (t.stackSp - 40) 40 x := fun hin => by
        unfold inSpan at hin; rw [hSubT, h40u] at hin; have := hSim.spHi; have := hBadHi x hB; omega
      rw [hMemT x hNT]; exact hSim.badZ x hB,
     by rw [hSpS', hSpT', hSubS, hSubT]; have := hSim.spGe; omega,
     by rw [hSpT', hSubT]; exact Nat.le_trans (Nat.sub_le _ _) hSim.spHi,
     hSlotT'.trans (hSim.slot.trans hSlotS'.symm)⟩⟩

private theorem bool_rec_split_sp {P : Prop} {α : Type}
    (f : Bool.Reflects false P → α) (t : Bool.Reflects true P → α)
    (b : Bool) (hb : b.Reflects P) (Q : α → Prop)
    (hf : ∀ h, Q (f h)) (ht : ∀ h, Q (t h)) :
    Q (Bool.rec (motive := fun x => x.Reflects P → α) f t b hb) := by
  cases b
  · exact hf hb
  · exact ht hb

private theorem mulDiv64_slow_stackSp (a b denom q : UInt64) (s s' : SvmState)
    (hnz : ¬ (a == 0 || b == 0) = true) (hsm : ¬ (a ||| b) ≤ 0xFFFFFFFF)
    (h : Math.mulDiv64 a b denom s = .ok q s') : s'.stackSp = s.stackSp - 8 := by
  unfold Math.mulDiv64 at h
  by_cases hd : (denom != 0) = true
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, hd, ↓reduceIte, SolanaM.pure, hnz, Bool.false_eq_true, hsm] at h
    have hAlign : ((8 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 8 := by decide
    unfold stackAlloc rawStackAlloc rawLoadU64 at h
    dsimp only [SolanaM.bind] at h; rw [hAlign] at h
    split at h
    · rename_i u st heq
      conv at heq => lhs; whnf
      cases h; revert heq
      refine bool_rec_split_sp (α := SolanaM Unit)
        (Q := fun m => m { s with stackSp := s.stackSp - 8 } = SvmStep.ok u s' → s'.stackSp = s.stackSp - 8) _ _ _ _ ?_ ?_
      · intro _ heq
        simp only [Bind.bind, SolanaM.bind, SolanaM.require] at heq
        split at heq
        · rename_i u1 st1 hreq
          split at hreq
          · cases hreq; cases heq; rfl
          · cases hreq
        · cases heq
      · intro _ heq; cases heq; rfl
    · cases h
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, hd, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h

private theorem mulDiv64_preserves_spEq {a b denom q : UInt64} {s t s' t' : SvmState}
    (hs : Math.mulDiv64 a b denom s = .ok q s') (ht : Math.mulDiv64 a b denom t = .ok q t')
    (hEq : t.stackSp = s.stackSp) : t'.stackSp = s'.stackSp := by
  by_cases hFast : a = 0 ∨ b = 0 ∨ (a ||| b) ≤ 0xFFFFFFFF
  · rw [MathSpecs.mulDiv64_fast_preserves_state _ _ _ q s s' hFast hs,
        MathSpecs.mulDiv64_fast_preserves_state _ _ _ q t t' hFast ht]; exact hEq
  · have hnz : ¬ (a == 0 || b == 0) = true := fun hc => hFast (by
      simp only [Bool.or_eq_true, beq_iff_eq] at hc; rcases hc with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
    have hsm : ¬ (a ||| b) ≤ 0xFFFFFFFF := fun hc => hFast (Or.inr (Or.inr hc))
    rw [mulDiv64_slow_stackSp a b denom q s s' hnz hsm hs,
        mulDiv64_slow_stackSp a b denom q t t' hnz hsm ht, hEq]

private theorem sim_mulDiv64 {Bad : UInt64 → Prop} {stackHi a b denom q : UInt64} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hBadHi : ∀ x, Bad x → stackHi.toNat ≤ x.toNat)
    (hSp : StackRoom s 8) (h : Math.mulDiv64 a b denom s = .ok q s') :
    ∃ t', Math.mulDiv64 a b denom t = .ok q t' ∧ SimAgree Bad stackHi s' t' := by
  have ⟨hdPos, hq, _, hMemS⟩ := Math.mulDiv64_ok_spec a b denom q s s' (by have := hSp.1; omega) h
  have hdNe : denom ≠ 0 := fun h0 => by subst h0; exact Nat.lt_irrefl 0 hdPos
  have hNoOv : a.toNat * b.toNat / denom.toNat < 2 ^ 64 := by rw [← hq]; exact q.toNat_lt
  have hSpT8 : 8 ≤ t.stackSp.toNat := Nat.le_trans hSp.1 hSim.spGe
  rcases Math.mulDiv64_succeeds a b denom t hdNe hNoOv hSpT8 with ⟨qt, t', hOkT, hqt, hSpT, hMemT⟩
  have hEqQ : qt = q := UInt64.toNat_inj.mp (hqt.trans hq.symm); subst hEqQ
  have hMS := MathSpecs.mulDiv64_preservesMeta a b denom s qt s' h
  have hMT := MathSpecs.mulDiv64_preservesMeta a b denom t qt t' hOkT
  have h8u : (8 : UInt64).toNat = 8 := rfl
  have hSpGe' : s'.stackSp.toNat ≤ t'.stackSp.toNat := by
    by_cases hFast : a = 0 ∨ b = 0 ∨ (a ||| b) ≤ 0xFFFFFFFF
    · rw [MathSpecs.mulDiv64_fast_preserves_state _ _ _ qt s s' hFast h,
          MathSpecs.mulDiv64_fast_preserves_state _ _ _ qt t t' hFast hOkT]; exact hSim.spGe
    · have hnz : ¬ (a == 0 || b == 0) = true := fun hc => hFast (by
        simp only [Bool.or_eq_true, beq_iff_eq] at hc; rcases hc with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      have hsm : ¬ (a ||| b) ≤ 0xFFFFFFFF := fun hc => hFast (Or.inr (Or.inr hc))
      rw [mulDiv64_slow_stackSp a b denom qt s s' hnz hsm h,
          mulDiv64_slow_stackSp a b denom qt t t' hnz hsm hOkT,
          u64_sub_toNat_noWrap (by rw [h8u]; exact hSp.1),
          u64_sub_toNat_noWrap (by rw [h8u]; exact hSpT8), h8u]
      have := hSim.spGe; omega
  have hSpHi' : t'.stackSp.toNat ≤ stackHi.toNat := by
    rcases hSpT with hTEq | hTSub
    · rw [hTEq]; exact hSim.spHi
    · rw [hTSub, u64_sub_toNat_noWrap (by rw [h8u]; exact hSpT8), h8u]; have := hSim.spHi; omega
  refine ⟨t', hOkT, ⟨fun x hx hNB => by
    rw [hMemT x (Or.inr (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hSim.spHi hx))),
        hMemS x (Or.inr (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_trans hSim.spGe hSim.spHi) hx)))]
    exact hSim.mem x hx hNB,
    fun x hB => by
      rw [hMemT x (Or.inr (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hSim.spHi (hBadHi x hB))))]
      exact hSim.badZ x hB,
    hSpGe', hSpHi', hMT.1.trans (hSim.slot.trans hMS.1.symm)⟩⟩

private theorem sim_mulDiv64_stack {Bad : UInt64 → Prop} {a b denom q : UInt64} {s t s' : SvmState}
    (hSim : SimAgree Bad s.stackSp s t) (hEqSp : t.stackSp = s.stackSp)
    (hBadHi : ∀ x, Bad x → s.stackSp.toNat ≤ x.toNat)
    (hSp : StackRoom s 8) (h : Math.mulDiv64 a b denom s = .ok q s') :
    ∃ t', Math.mulDiv64 a b denom t = .ok q t' ∧ SimAgree Bad s'.stackSp s' t' ∧ StackStep s s' 8 ∧ t'.stackSp = s'.stackSp := by
  obtain ⟨t', hOkT, hSim'⟩ := sim_mulDiv64 hSim hBadHi hSp h
  have hEqSp'' := mulDiv64_preserves_spEq h hOkT hEqSp
  have ⟨_, _, _, _, hSt, _, _, _⟩ := MathSpecs.mulDiv64_full_spec a b denom q s s' hSp h
  refine ⟨t', hOkT, ?_, hSt, hEqSp''⟩
  by_cases hFast : a = 0 ∨ b = 0 ∨ (a ||| b) ≤ 0xFFFFFFFF
  · rw [MathSpecs.mulDiv64_fast_preserves_state _ _ _ q s s' hFast h,
        MathSpecs.mulDiv64_fast_preserves_state _ _ _ q t t' hFast hOkT]
    exact hSim
  · have hnz : ¬ (a == 0 || b == 0) = true := fun hc => hFast (by
      simp only [Bool.or_eq_true, beq_iff_eq] at hc; rcases hc with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
    have hsm : ¬ (a ||| b) ≤ 0xFFFFFFFF := fun hc => hFast (Or.inr (Or.inr hc))
    have hSpS' := mulDiv64_slow_stackSp a b denom q s s' hnz hsm h
    have hSpT' := mulDiv64_slow_stackSp a b denom q t t' hnz hsm hOkT
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub8 := u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) (by rw [h8]; exact hSp.1)
    have hNeS : s' ≠ s := fun h0 => by
      have := congrArg (fun u : SvmState => u.stackSp.toNat) h0; rw [hSpS', hSub8, h8] at this; have := hSp.1; omega
    have hNeT : t' ≠ t := fun h0 => by
      have hSub := u64_sub_toNat_noWrap (a := t.stackSp) (b := 8) (by rw [h8, hEqSp]; exact hSp.1)
      have hT0 := congrArg (fun u : SvmState => u.stackSp.toNat) h0
      have hEqSpN := congrArg UInt64.toNat hEqSp
      rw [hSpT', hSub, h8, hEqSpN] at hT0; have := hSp.1; omega
    have hEqS := (MathSpecs.mulDiv64_state_eq a b denom q s s' h).resolve_left hNeS
    have hEqT := (MathSpecs.mulDiv64_state_eq a b denom q t t' hOkT).resolve_left hNeT
    have hNW8 : (s.stackSp - 8).toNat + 8 ≤ 2 ^ 64 := by
      rw [hSub8, h8]; have := s.stackSp.toNat_lt; omega
    refine { hSim' with spHi := by rw [hEqSp'']; exact Nat.le_refl _, mem := fun x hx hNB => ?_ }
    by_cases hIn : inSpan (s.stackSp - 8) 8 x
    · have hOff : ∃ b : Nat, b < 8 ∧ x = (s.stackSp - 8) + UInt64.ofNat b :=
        ⟨x.toNat - (s.stackSp - 8).toNat, by unfold inSpan at hIn; rw [h8] at hIn; omega, UInt64.toNat_inj.mp (by
          unfold inSpan at hIn; rw [u64_add_ofNat_toNat_noWrap (by rw [h8] at hIn; omega)]; omega)⟩
      rcases hOff with ⟨b, hb, rfl⟩
      rw [hEqS, hEqT, hEqSp]
      have hbCases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
      rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
          simp [u64_add_assoc]
    · have hGeS : s.stackSp.toNat ≤ x.toNat := by
        unfold inSpan at hIn; rw [hSpS', hSub8, h8] at hx; rw [h8] at hIn; omega
      have hOutS : s'.mem x = s.mem x := by
        rw [hEqS]; exact mem_writeU64_outside_span _ _ x q hNW8 hIn
      have hOutT : t'.mem x = t.mem x := by
        rw [hEqT, hEqSp]; exact mem_writeU64_outside_span _ _ x q hNW8 hIn
      rw [hOutT, hOutS]; exact hSim.mem x hGeS hNB

private theorem sim_mulDiv64Ceil {Bad : UInt64 → Prop} {stackHi a b denom q : UInt64} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hBadHi : ∀ x, Bad x → stackHi.toNat ≤ x.toNat)
    (hSp : StackRoom s 8) (h : Math.mulDiv64Ceil a b denom s = .ok q s') :
    ∃ t', Math.mulDiv64Ceil a b denom t = .ok q t' ∧ SimAgree Bad stackHi s' t' := by
  unfold Math.mulDiv64Ceil at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨_, s0, hReq, h⟩; rw [require_ok_iff] at hReq; rcases hReq with ⟨hD, rfl⟩
  have hReqT : SolanaM.require (denom != 0) Err.arithmeticOverflow t = .ok () t := (require_ok_iff ..).mpr ⟨hD, rfl⟩
  by_cases hz : (a == 0 || b == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨t, bind_ok_mpr hReqT (by simp only [hz, ↓reduceIte]; rfl), hSim⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    rw [bind_ok_iff] at h; rcases h with ⟨q0, s1, hMd, hRest⟩
    obtain ⟨t1, hMdT, hSim1⟩ := sim_mulDiv64 hSim hBadHi hSp hMd
    by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
    · simp only [hsm, ↓reduceIte] at hRest
      by_cases hm : (a * b) % denom == 0
      · simp only [hm, ↓reduceIte, pure_ok_iff] at hRest; rcases hRest with ⟨hq, rfl⟩
        exact ⟨t1, bind_ok_mpr hReqT (by simp only [hz, Bool.false_eq_true, ↓reduceIte]
                                         exact bind_ok_mpr hMdT (by simp only [hsm, ↓reduceIte, hm]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩)), hSim1⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hRest
        unfold checkedAdd64 at hRest; rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s2, hOv, hP⟩
        rw [require_ok_iff] at hOv; rcases hOv with ⟨hOvC, rfl⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨hq, rfl⟩
        exact ⟨t1, bind_ok_mpr hReqT (by simp only [hz, Bool.false_eq_true, ↓reduceIte]
                                         exact bind_ok_mpr hMdT (by simp only [hsm, ↓reduceIte, hm, Bool.false_eq_true]
                                                                    unfold checkedAdd64; exact bind_ok_mpr (require_unit_ok hOvC) ((pure_ok_iff ..).mpr ⟨hq, rfl⟩))), hSim1⟩
    · simp only [hsm, ↓reduceIte] at hRest
      by_cases hm : q0 * denom == a * b
      · simp only [hm, ↓reduceIte, pure_ok_iff] at hRest; rcases hRest with ⟨hq, rfl⟩
        exact ⟨t1, bind_ok_mpr hReqT (by simp only [hz, Bool.false_eq_true, ↓reduceIte]
                                         exact bind_ok_mpr hMdT (by simp only [hsm, ↓reduceIte, hm]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩)), hSim1⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hRest
        unfold checkedAdd64 at hRest; rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s2, hOv, hP⟩
        rw [require_ok_iff] at hOv; rcases hOv with ⟨hOvC, rfl⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨hq, rfl⟩
        exact ⟨t1, bind_ok_mpr hReqT (by simp only [hz, Bool.false_eq_true, ↓reduceIte]
                                         exact bind_ok_mpr hMdT (by simp only [hsm, ↓reduceIte, hm, Bool.false_eq_true]
                                                                    unfold checkedAdd64; exact bind_ok_mpr (require_unit_ok hOvC) ((pure_ok_iff ..).mpr ⟨hq, rfl⟩))), hSim1⟩

private theorem sim_mulDiv64Sat {Bad : UInt64 → Prop} {stackHi a b denom q : UInt64} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hBadHi : ∀ x, Bad x → stackHi.toNat ≤ x.toNat)
    (hSp : StackRoom s 8) (h : Program.mulDiv64Sat a b denom s = .ok q s') :
    ∃ t', Program.mulDiv64Sat a b denom t = .ok q t' ∧ SimAgree Bad stackHi s' t' := by
  unfold Program.mulDiv64Sat at h ⊢
  by_cases hc : Program.mulHi64 a b ≥ denom
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; rcases h with ⟨rfl, rfl⟩; exact ⟨t, ⟨rfl, rfl⟩, hSim⟩
  · simp only [hc, ↓reduceIte] at h ⊢; exact sim_mulDiv64 hSim hBadHi hSp h

private theorem sim_mulDiv64CeilSat {Bad : UInt64 → Prop} {stackHi a b denom q : UInt64} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hBadHi : ∀ x, Bad x → stackHi.toNat ≤ x.toNat)
    (hSp : StackRoom s 8) (h : Program.mulDiv64CeilSat a b denom s = .ok q s') :
    ∃ t', Program.mulDiv64CeilSat a b denom t = .ok q t' ∧ SimAgree Bad stackHi s' t' := by
  unfold Program.mulDiv64CeilSat at h ⊢
  by_cases hc : Program.mulHi64 a b ≥ denom
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; rcases h with ⟨rfl, rfl⟩; exact ⟨t, ⟨rfl, rfl⟩, hSim⟩
  · simp only [hc, ↓reduceIte] at h ⊢; rw [bind_ok_iff] at h; rcases h with ⟨q0, s1, hmd, hRest⟩
    obtain ⟨t1, hMdT, hSim1⟩ := sim_mulDiv64 hSim hBadHi hSp hmd
    by_cases hM : q0 == 0xFFFFFFFFFFFFFFFF
    · simp only [hM, ↓reduceIte, pure_ok_iff] at hRest; rcases hRest with ⟨hq, rfl⟩
      exact ⟨t1, bind_ok_mpr hMdT (by simp only [hM, ↓reduceIte]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩), hSim1⟩
    · simp only [hM, Bool.false_eq_true, ↓reduceIte] at hRest
      by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
      · simp only [hsm, ↓reduceIte] at hRest
        by_cases hm : (a * b) % denom == 0
        · simp only [hm, ↓reduceIte, pure_ok_iff] at hRest; rcases hRest with ⟨hq, rfl⟩
          exact ⟨t1, bind_ok_mpr hMdT (by simp only [hM, Bool.false_eq_true, ↓reduceIte, hsm, hm]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩), hSim1⟩
        · simp only [hm, ↓reduceIte, Bool.false_eq_true, pure_ok_iff] at hRest; rcases hRest with ⟨hq, rfl⟩
          exact ⟨t1, bind_ok_mpr hMdT (by simp only [hM, Bool.false_eq_true, ↓reduceIte, hsm, hm]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩), hSim1⟩
      · simp only [hsm, ↓reduceIte] at hRest
        by_cases hm : q0 * denom == a * b
        · simp only [hm, ↓reduceIte, pure_ok_iff] at hRest; rcases hRest with ⟨hq, rfl⟩
          exact ⟨t1, bind_ok_mpr hMdT (by simp only [hM, Bool.false_eq_true, ↓reduceIte, hsm, hm]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩), hSim1⟩
        · simp only [hm, ↓reduceIte, Bool.false_eq_true, pure_ok_iff] at hRest; rcases hRest with ⟨hq, rfl⟩
          exact ⟨t1, bind_ok_mpr hMdT (by simp only [hM, Bool.false_eq_true, ↓reduceIte, hsm, hm]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩), hSim1⟩

private theorem sim_computeMarginReq {Bad : UInt64 → Prop} {stackHi eff mark bps q : UInt64} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hBadHi : ∀ x, Bad x → stackHi.toNat ≤ x.toNat)
    (hSp : StackRoom s 16) (h : Program.computeMarginReq eff mark bps s = .ok q s') :
    ∃ t', Program.computeMarginReq eff mark bps t = .ok q t' ∧ SimAgree Bad stackHi s' t' := by
  unfold Program.computeMarginReq at h ⊢
  by_cases hz : (eff == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h ⊢; rcases h with ⟨rfl, rfl⟩; exact ⟨t, ⟨rfl, rfl⟩, hSim⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨r1, s1, h1, h2⟩
    have ⟨_, _, _, _, _, hSt1, _, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ _ r1 s s1 (hSp.mono (by omega)) h1
    obtain ⟨t1, h1T, hSim1⟩ := sim_mulDiv64Ceil hSim hBadHi (hSp.mono (by omega)) h1
    obtain ⟨t2, h2T, hSim2⟩ := sim_mulDiv64Ceil hSim1 hBadHi (hSt1.room_after (need := 8) hSp) h2
    exact ⟨t2, bind_ok_mpr h1T h2T, hSim2⟩

private theorem sim_computeMarginWithFloor {Bad : UInt64 → Prop} {stackHi eff mark bps fl q : UInt64} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hBadHi : ∀ x, Bad x → stackHi.toNat ≤ x.toNat)
    (hSp : StackRoom s 16) (h : Program.computeMarginWithFloor eff mark bps fl s = .ok q s') :
    ∃ t', Program.computeMarginWithFloor eff mark bps fl t = .ok q t' ∧ SimAgree Bad stackHi s' t' := by
  unfold Program.computeMarginWithFloor at h ⊢
  by_cases hz : (eff == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h ⊢; rcases h with ⟨rfl, rfl⟩; exact ⟨t, ⟨rfl, rfl⟩, hSim⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨r, s1, hC, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨hq, rfl⟩
    obtain ⟨t1, hCT, hSim1⟩ := sim_computeMarginReq hSim hBadHi hSp hC
    exact ⟨t1, bind_ok_mpr hCT ((pure_ok_iff ..).mpr ⟨hq, rfl⟩), hSim1⟩

private theorem sim_postAdlRawAddU64 {Bad : UInt64 → Prop} {stackHi qty oiSide rawSide q : UInt64} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hBadHi : ∀ x, Bad x → stackHi.toNat ≤ x.toNat)
    (hSp : StackRoom s 8) (h : Program.postAdlRawAddU64 qty oiSide rawSide s = .ok q s') :
    ∃ t', Program.postAdlRawAddU64 qty oiSide rawSide t = .ok q t' ∧ SimAgree Bad stackHi s' t' := by
  unfold Program.postAdlRawAddU64 at h ⊢
  by_cases h0 : (rawSide == 0) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at h ⊢; rcases h with ⟨rfl, rfl⟩; exact ⟨t, ⟨rfl, rfl⟩, hSim⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have ⟨hOi, h⟩ := bind_require_ok h
    by_cases hEq : (oiSide == rawSide) = true
    · simp only [hEq, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨t, bind_ok_mpr (require_unit_ok hOi) (by simp only [hEq, ↓reduceIte]; rfl), hSim⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have ⟨hLt, h⟩ := bind_require_ok h
      rw [bind_ok_iff] at h; rcases h with ⟨r, s1, hMd, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨hq, rfl⟩
      obtain ⟨t1, hMdT, hSim1⟩ := sim_mulDiv64 hSim hBadHi hSp hMd
      exact ⟨t1, bind_ok_mpr (require_unit_ok hOi)
                    (bind_ok_mpr (require_unit_ok hLt)
                      (bind_ok_mpr hMdT ((pure_ok_iff ..).mpr ⟨hq, rfl⟩))), hSim1⟩

private theorem sim_deriveAdlU64 {Bad : UInt64 → Prop} {stackHi oi rawBasis q : UInt64} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hBadHi : ∀ x, Bad x → stackHi.toNat ≤ x.toNat)
    (hSp : StackRoom s 8) (h : Program.deriveAdlU64 oi rawBasis s = .ok q s') :
    ∃ t', Program.deriveAdlU64 oi rawBasis t = .ok q t' ∧ SimAgree Bad stackHi s' t' := by
  unfold Program.deriveAdlU64 at h ⊢
  by_cases h0 : (rawBasis == 0 || oi ≥ rawBasis) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at h ⊢; rcases h with ⟨rfl, rfl⟩; exact ⟨t, ⟨rfl, rfl⟩, hSim⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact sim_mulDiv64 hSim hBadHi hSp h

private theorem sim_proportionalRawRedU64 {Bad : UInt64 → Prop} {stackHi qty rLeg rSide oiSide q : UInt64} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hBadHi : ∀ x, Bad x → stackHi.toNat ≤ x.toNat)
    (hSp : StackRoom s 8) (h : Program.proportionalRawRedU64 qty rLeg rSide oiSide s = .ok q s') :
    ∃ t', Program.proportionalRawRedU64 qty rLeg rSide oiSide t = .ok q t' ∧ SimAgree Bad stackHi s' t' := by
  unfold Program.proportionalRawRedU64 at h ⊢
  by_cases h0 : (oiSide == 0 || rSide == 0) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at h ⊢; rcases h with ⟨rfl, rfl⟩; exact ⟨t, ⟨rfl, rfl⟩, hSim⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hEq : (oiSide == rSide) = true
    · simp only [hEq, ↓reduceIte, pure_ok_iff] at h ⊢; rcases h with ⟨rfl, rfl⟩; exact ⟨t, ⟨rfl, rfl⟩, hSim⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [bind_ok_iff] at h; rcases h with ⟨c, s1, hMd, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨hq, rfl⟩
      obtain ⟨t1, hMdT, hSim1⟩ := sim_mulDiv64Ceil hSim hBadHi hSp hMd
      exact ⟨t1, bind_ok_mpr hMdT ((pure_ok_iff ..).mpr ⟨hq, rfl⟩), hSim1⟩

private theorem sim_sideCapAndRedU64 {Bad : UInt64 → Prop} {stackHi oiS rMktS rLeg qty q : UInt64} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t) (hBadHi : ∀ x, Bad x → stackHi.toNat ≤ x.toNat)
    (hSp : StackRoom s 16) (h : Program.sideCapAndRedU64 oiS rMktS rLeg qty s = .ok q s') :
    ∃ t', Program.sideCapAndRedU64 oiS rMktS rLeg qty t = .ok q t' ∧ SimAgree Bad stackHi s' t' := by
  unfold Program.sideCapAndRedU64 at h ⊢
  have ⟨hReq1, h⟩ := bind_require_ok h
  dsimp only at h
  have ⟨cap, s1, t1, hCapT, hRest, hSim1, hSp1⟩ : ∃ cap s1 t1,
      (if oiS == rMktS then pure (if rLeg < oiS then rLeg else oiS) else do let q ← Math.mulDiv64 rLeg oiS rMktS; pure (if q < oiS then q else oiS)) t = .ok cap t1 ∧
      (do SolanaM.require (qty ≤ cap) PErr.invalidParams; let red0 ← Program.proportionalRawRedU64 qty rLeg rMktS oiS; let red := if qty == cap then rLeg else red0; SolanaM.require (red > 0 && rLeg ≥ red && rMktS ≥ red) PErr.invalidParams; pure red) s1 = .ok q s' ∧
      SimAgree Bad stackHi s1 t1 ∧ StackRoom s1 8 := by
    by_cases hEq : (oiS == rMktS) = true
    · simp only [hEq, ↓reduceIte] at h
      rw [bind_ok_iff] at h; rcases h with ⟨cap, s1, hC, hR⟩; rw [pure_ok_iff] at hC; rcases hC with ⟨rfl, hS1Eq⟩
      cases hS1Eq
      exact ⟨_, s, t, by simp only [hEq, ↓reduceIte]; rfl, hR, hSim, hSp.mono (by omega)⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      rw [bind_ok_iff] at h; rcases h with ⟨qq, s0, hMd, h⟩
      rw [bind_ok_iff] at h; rcases h with ⟨cap, s1, hC, hR⟩; rw [pure_ok_iff] at hC; rcases hC with ⟨rfl, hS1Eq⟩
      cases hS1Eq
      have ⟨_, _, _, _, hSt0, _, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ qq s s0 (hSp.mono (by omega)) hMd
      obtain ⟨t0, hMdT, hSim0⟩ := sim_mulDiv64 hSim hBadHi (hSp.mono (by omega)) hMd
      exact ⟨_, s0, t0, by simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact bind_ok_mpr hMdT rfl,
        hR, hSim0, hSt0.room_after (need := 8) hSp⟩
  have ⟨hReq2, hRest⟩ := bind_require_ok hRest
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨red0, s2, hPr, hRest⟩
  obtain ⟨t2, hPrT, hSim2⟩ := sim_proportionalRawRedU64 hSim1 hBadHi hSp1 hPr
  have ⟨hReq3, hP⟩ := bind_require_ok hRest; rw [pure_ok_iff] at hP; rcases hP with ⟨hq, rfl⟩
  refine ⟨t2, bind_ok_mpr (require_unit_ok hReq1) ?_, hSim2⟩
  dsimp only
  have hTail : (do SolanaM.require (qty ≤ cap) PErr.invalidParams; let red0 ← Program.proportionalRawRedU64 qty rLeg rMktS oiS; let red := if qty == cap then rLeg else red0; SolanaM.require (red > 0 && rLeg ≥ red && rMktS ≥ red) PErr.invalidParams; pure red) t1 = .ok q t2 :=
    bind_ok_mpr (require_unit_ok hReq2)
      (bind_ok_mpr hPrT (bind_ok_mpr (require_unit_ok hReq3) ((pure_ok_iff ..).mpr ⟨hq, rfl⟩)))
  by_cases hEq : (oiS == rMktS) = true
  · simp only [hEq, ↓reduceIte] at hCapT ⊢; exact bind_ok_mpr hCapT hTail
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hCapT ⊢; rw [bind_ok_iff] at hCapT; rcases hCapT with ⟨qq, t0, hMdT, hP⟩
    rw [pure_ok_iff] at hP; rcases hP with ⟨hCapEq, rfl⟩
    exact bind_ok_mpr hMdT (bind_ok_mpr ((pure_ok_iff ..).mpr ⟨hCapEq, rfl⟩) hTail)

private theorem sim_findLegLoop {mktK : Pubkey} {fData f1 f2 stackHi mid idx : Ptr} {s0 s t : SvmState}
    (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hF : fData = f1 ∨ fData = f2) (hLo : stackHi.toNat ≤ fData.toNat) (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t)
    {slot : UInt64} {s' : SvmState} (h : Program.findLegLoop fData mid idx s = .ok slot s') :
    Program.findLegLoop fData mid idx t = .ok slot t ∧ s' = s := by
  suffices ∀ n : Nat, ∀ i : Ptr, (MAX_LEGS - i).toNat = n →
      ∀ s : SvmState, SimAgree (BadAddr mktK f1 f2 s0) stackHi s t →
      Program.findLegLoop fData mid i s = .ok slot s' →
      Program.findLegLoop fData mid i t = .ok slot t ∧ s' = s from
    this (MAX_LEGS - idx).toNat idx rfl s hSim h
  intro n; induction n with
  | zero =>
    intro i hn s hSim h
    unfold Program.findLegLoop at h ⊢
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte] at h ⊢; rw [pure_ok_iff] at h; rcases h with ⟨hSlot, rfl⟩
      exact ⟨(pure_ok_iff ..).mpr ⟨hSlot, rfl⟩, rfl⟩
    · exfalso
      have hlt : i.toNat < 8 := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
      have hmax : MAX_LEGS.toNat = 8 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax] at hn; omega
  | succ n ih =>
    intro i hn s hSim h
    unfold Program.findLegLoop at h ⊢
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte] at h ⊢; rw [pure_ok_iff] at h; rcases h with ⟨hSlot, rfl⟩
      exact ⟨(pure_ok_iff ..).mpr ⟨hSlot, rfl⟩, rfl⟩
    · simp only [hge, ↓reduceDIte] at h ⊢
      have hlt : i.toNat < 8 := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
      have hmax : MAX_LEGS.toNat = 8 := rfl; have h1u : (1 : UInt64).toNat = 1 := rfl
      have hn1 : (MAX_LEGS - (i + 1)).toNat = n := by
        have hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1u]; exact Nat.mod_eq_of_lt (by omega)
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax, hadd]
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax] at hn
        omega
      have hLpV := legPtrAt_spanValid hf hlt
      have hU : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
      have hNB0 : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ 104 → (o.toNat + w.toNat ≤ 1 ∨ 2 ≤ o.toNat) → (o.toNat + w.toNat ≤ 48 ∨ 56 ≤ o.toNat) →
          ∀ {x}, inSpan (Program.legPtrAt fData i + o) w x → ¬ BadAddr mktK f1 f2 s0 x := fun {o w} ho hS hR {_} hx => by
        rw [← hU] at hx
        rcases hF with rfl | rfl
        · exact badAddr_disj_other_field hf1 hf2 h12 hlt ho hS hR hx
        · exact fun hB => badAddr_disj_other_field hf2 hf1 (spansDisjoint_symm h12) hlt ho hS hR hx (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
      have hLGe : stackHi.toNat ≤ (Program.legPtrAt fData i).toNat :=
        Nat.le_trans hLo (legPtrAt_inSpan_pfl hf hlt ⟨Nat.le_refl _, by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩).1
      have hNW8 : (Program.legPtrAt fData i + LegOff.marketId).toNat + 8 ≤ 2 ^ 64 :=
        (hLpV.off_noWrap (off := LegOff.marketId) (w := 8) (by decide) (by decide)).2.1
      have hActOff : LegOff.active = 0 := rfl
      have hMidNW : (Program.legPtrAt fData i + LegOff.marketId).toNat = (Program.legPtrAt fData i).toNat + LegOff.marketId.toNat :=
        u64_add_toNat_noWrap (by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; have : LegOff.marketId.toNat = 8 := rfl; omega)
      have hActEq : t.readU8 (Program.legPtrAt fData i + LegOff.active) = s.readU8 (Program.legPtrAt fData i + LegOff.active) :=
        hSim.readU8_eq (by rw [hActOff, u64_add_0]; exact hLGe)
          (hNB0 (o := LegOff.active) (w := 1) (by decide) (by decide) (by decide) ⟨Nat.le_refl _, by have := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩)
      have hMidEq : t.readU64 (Program.legPtrAt fData i + LegOff.marketId) = s.readU64 (Program.legPtrAt fData i + LegOff.marketId) :=
        hSim.readU64_eq (by rw [hMidNW]; omega) hNW8 (fun x hx => hNB0 (o := LegOff.marketId) (w := 8) (by decide) (by decide) (by decide) hx)
      rw [bind_ok_iff] at h; rcases h with ⟨act, s1, hL1, h⟩; rw [loadU8_ok_iff] at hL1; rcases hL1 with ⟨hAct, hEqS1⟩; cases hEqS1
      have hLdT : loadU8 (Program.legPtrAt fData i) LegOff.active t = .ok act t :=
        (loadU8_ok_iff ..).mpr ⟨hAct.trans hActEq.symm, rfl⟩
      by_cases ha : (act != 0) = true
      · simp only [ha, ↓reduceIte] at h
        rw [bind_ok_iff] at h; rcases h with ⟨lmid, s2, hL2, h⟩; rw [loadU64_ok_iff] at hL2; rcases hL2 with ⟨hMid, hEqS2⟩; cases hEqS2
        have hMidT : loadU64 (Program.legPtrAt fData i) LegOff.marketId t = .ok lmid t :=
          (loadU64_ok_iff ..).mpr ⟨hMid.trans hMidEq.symm, rfl⟩
        by_cases hm : (lmid == mid) = true
        · simp only [hm, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨hSlot, rfl⟩
          exact ⟨bind_ok_mpr hLdT (by simp only [ha, ↓reduceIte]; exact bind_ok_mpr hMidT (by simp only [hm, ↓reduceIte]; exact (pure_ok_iff ..).mpr ⟨hSlot, rfl⟩)), rfl⟩
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
          have ⟨hRec, rfl⟩ := ih (i + 1) hn1 s hSim h
          exact ⟨bind_ok_mpr hLdT (by simp only [ha, ↓reduceIte]; exact bind_ok_mpr hMidT (by simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact hRec)), rfl⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        have ⟨hRec, rfl⟩ := ih (i + 1) hn1 s hSim h
        exact ⟨bind_ok_mpr hLdT (by simp only [ha, Bool.false_eq_true, ↓reduceIte]; exact hRec), rfl⟩

private theorem sim_findEmptySlotLoop {mktK : Pubkey} {fData f1 f2 stackHi idx : Ptr} {s0 s t : SvmState}
    (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hF : fData = f1 ∨ fData = f2) (hLo : stackHi.toNat ≤ fData.toNat) (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t)
    {slot : UInt64} {s' : SvmState} (h : Program.findEmptySlotLoop fData idx s = .ok slot s') :
    Program.findEmptySlotLoop fData idx t = .ok slot t ∧ s' = s := by
  suffices ∀ n : Nat, ∀ i : Ptr, (MAX_LEGS - i).toNat = n →
      ∀ s : SvmState, SimAgree (BadAddr mktK f1 f2 s0) stackHi s t →
      Program.findEmptySlotLoop fData i s = .ok slot s' →
      Program.findEmptySlotLoop fData i t = .ok slot t ∧ s' = s from
    this (MAX_LEGS - idx).toNat idx rfl s hSim h
  intro n; induction n with
  | zero =>
    intro i hn s hSim h
    unfold Program.findEmptySlotLoop at h ⊢
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte] at h ⊢; rw [pure_ok_iff] at h; rcases h with ⟨hSlot, rfl⟩
      exact ⟨(pure_ok_iff ..).mpr ⟨hSlot, rfl⟩, rfl⟩
    · exfalso
      have hlt : i.toNat < 8 := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
      have hmax : MAX_LEGS.toNat = 8 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax] at hn; omega
  | succ n ih =>
    intro i hn s hSim h
    unfold Program.findEmptySlotLoop at h ⊢
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte] at h ⊢; rw [pure_ok_iff] at h; rcases h with ⟨hSlot, rfl⟩
      exact ⟨(pure_ok_iff ..).mpr ⟨hSlot, rfl⟩, rfl⟩
    · simp only [hge, ↓reduceDIte] at h ⊢
      have hlt : i.toNat < 8 := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
      have hmax : MAX_LEGS.toNat = 8 := rfl; have h1u : (1 : UInt64).toNat = 1 := rfl
      have hn1 : (MAX_LEGS - (i + 1)).toNat = n := by
        have hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1u]; exact Nat.mod_eq_of_lt (by omega)
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax, hadd]
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax] at hn
        omega
      have hLpV := legPtrAt_spanValid hf hlt
      have hU : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
      have hActOff : LegOff.active = 0 := rfl
      have hNB0 : ¬ BadAddr mktK f1 f2 s0 (Program.legPtrAt fData i + LegOff.active) := by
        have hx : inSpan (Program.legPtrAt fData (UInt64.ofNat i.toNat) + LegOff.active) 1 (Program.legPtrAt fData i + LegOff.active) := by
          rw [hU]; exact ⟨Nat.le_refl _, by have := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩
        rcases hF with rfl | rfl
        · exact badAddr_disj_other_field hf1 hf2 h12 hlt (o := LegOff.active) (w := 1) (by decide) (by decide) (by decide) hx
        · exact fun hB => badAddr_disj_other_field hf2 hf1 (spansDisjoint_symm h12) hlt (o := LegOff.active) (w := 1) (by decide) (by decide) (by decide) hx (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
      have hLGe : stackHi.toNat ≤ (Program.legPtrAt fData i).toNat :=
        Nat.le_trans hLo (legPtrAt_inSpan_pfl hf hlt ⟨Nat.le_refl _, by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩).1
      have hActEq := hSim.readU8_eq (by rw [hActOff, u64_add_0]; exact hLGe) hNB0
      rw [bind_ok_iff] at h; rcases h with ⟨act, s1, hL1, h⟩; rw [loadU8_ok_iff] at hL1; rcases hL1 with ⟨hAct, hEqS1⟩; cases hEqS1
      have hLdT : loadU8 (Program.legPtrAt fData i) LegOff.active t = .ok act t :=
        (loadU8_ok_iff ..).mpr ⟨hAct.trans hActEq.symm, rfl⟩
      by_cases ha : (act == 0) = true
      · simp only [ha, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨hSlot, rfl⟩
        exact ⟨bind_ok_mpr hLdT (by simp only [ha, ↓reduceIte]; exact (pure_ok_iff ..).mpr ⟨hSlot, rfl⟩), rfl⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        have ⟨hRec, rfl⟩ := ih (i + 1) hn1 s hSim h
        exact ⟨bind_ok_mpr hLdT (by simp only [ha, Bool.false_eq_true, ↓reduceIte]; exact hRec), rfl⟩

private theorem sim_pubkeyCopy {Bad : UInt64 → Prop} {stackHi dst src : Ptr} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t)
    (hs1 : stackHi.toNat ≤ src.toNat) (hs2 : src.toNat + 32 ≤ 2 ^ 64) (hsNB : ∀ x, inSpan src 32 x → ¬ Bad x)
    (hd1 : stackHi.toNat ≤ dst.toNat) (hd2 : dst.toNat + 32 ≤ 2 ^ 64) (hdNB : ∀ x, inSpan dst 32 x → ¬ Bad x)
    (h : pubkeyCopy dst src s = .ok () s') :
    ∃ t', pubkeyCopy dst src t = .ok () t' ∧ SimAgree Bad stackHi s' t' := by
  unfold pubkeyCopy at h ⊢
  have mkR : ∀ {p o : Ptr}, o.toNat + 8 ≤ 32 → stackHi.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      (∀ x, inSpan p 32 x → ¬ Bad x) →
      stackHi.toNat ≤ (p + o).toNat ∧ (p + o).toNat + 8 ≤ 2 ^ 64 ∧ (∀ x, inSpan (p + o) 8 x → ¬ Bad x) := by
    intro p o ho hp1 hp2 hNB
    have hnw : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact ⟨by rw [hnw]; omega, by rw [hnw]; omega, fun x hx => by
      apply hNB x; unfold inSpan at hx ⊢; rw [hnw] at hx
      have : (8 : UInt64).toNat = 8 := rfl; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩⟩
  have hS0 := mkR (p := src) (o := 0) (by decide) hs1 hs2 hsNB; have hD0 := mkR (p := dst) (o := 0) (by decide) hd1 hd2 hdNB
  rw [u64_add_0] at hS0 hD0
  have hS8 := mkR (p := src) (o := 8) (by decide) hs1 hs2 hsNB; have hD8 := mkR (p := dst) (o := 8) (by decide) hd1 hd2 hdNB
  have hS16 := mkR (p := src) (o := 16) (by decide) hs1 hs2 hsNB; have hD16 := mkR (p := dst) (o := 16) (by decide) hd1 hd2 hdNB
  have hS24 := mkR (p := src) (o := 24) (by decide) hs1 hs2 hsNB; have hD24 := mkR (p := dst) (o := 24) (by decide) hd1 hd2 hdNB
  have rwL : ∀ p, rawLoadU64 p = loadU64 p 0 := fun p => by unfold loadU64; rw [u64_add_0]
  have rwS : ∀ p v, rawStoreU64 p v = storeU64 p 0 v := fun p v => by unfold storeU64; rw [u64_add_0]
  simp only [rwL, rwS] at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨w0, s1, hL0, h⟩
  have ⟨hL0T, hSim1⟩ := sim_loadU64 hSim (by rw [u64_add_0]; exact hS0.1) (by rw [u64_add_0]; exact hS0.2.1) (by rw [u64_add_0]; exact hS0.2.2) hL0
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, hW0, h⟩
  obtain ⟨t2, hW0T, hSim2⟩ := sim_storeU64 hSim1 (by rw [u64_add_0]; exact hD0.2.1) (by rw [u64_add_0]; exact hD0.2.2) hW0
  rw [bind_ok_iff] at h; rcases h with ⟨w1, s3, hL1, h⟩
  have ⟨hL1T, hSim3⟩ := sim_loadU64 hSim2 (by rw [u64_add_0]; exact hS8.1) (by rw [u64_add_0]; exact hS8.2.1) (by rw [u64_add_0]; exact hS8.2.2) hL1
  rw [bind_ok_iff] at h; rcases h with ⟨_, s4, hW1, h⟩
  obtain ⟨t4, hW1T, hSim4⟩ := sim_storeU64 hSim3 (by rw [u64_add_0]; exact hD8.2.1) (by rw [u64_add_0]; exact hD8.2.2) hW1
  rw [bind_ok_iff] at h; rcases h with ⟨w2, s5, hL2, h⟩
  have ⟨hL2T, hSim5⟩ := sim_loadU64 hSim4 (by rw [u64_add_0]; exact hS16.1) (by rw [u64_add_0]; exact hS16.2.1) (by rw [u64_add_0]; exact hS16.2.2) hL2
  rw [bind_ok_iff] at h; rcases h with ⟨_, s6, hW2, h⟩
  obtain ⟨t6, hW2T, hSim6⟩ := sim_storeU64 hSim5 (by rw [u64_add_0]; exact hD16.2.1) (by rw [u64_add_0]; exact hD16.2.2) hW2
  rw [bind_ok_iff] at h; rcases h with ⟨w3, s7, hL3, hW3⟩
  have ⟨hL3T, hSim7⟩ := sim_loadU64 hSim6 (by rw [u64_add_0]; exact hS24.1) (by rw [u64_add_0]; exact hS24.2.1) (by rw [u64_add_0]; exact hS24.2.2) hL3
  obtain ⟨t8, hW3T, hSim8⟩ := sim_storeU64 hSim7 (by rw [u64_add_0]; exact hD24.2.1) (by rw [u64_add_0]; exact hD24.2.2) hW3
  exact ⟨t8, bind_ok_mpr hL0T (bind_ok_mpr hW0T (bind_ok_mpr hL1T (bind_ok_mpr hW1T
    (bind_ok_mpr hL2T (bind_ok_mpr hW2T (bind_ok_mpr hL3T hW3T)))))), hSim8⟩

private theorem sim_zeroWordsLoop {Bad : UInt64 → Prop} {stackHi base off nWords : Ptr} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t)
    (hp2 : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64)
    (hNB : ∀ x : UInt64, (base + off).toNat ≤ x.toNat → x.toNat < (base + off).toNat + nWords.toNat * 8 → ¬ Bad x)
    (h : Program.zeroWordsLoop base off nWords s = .ok () s') :
    ∃ t', Program.zeroWordsLoop base off nWords t = .ok () t' ∧ SimAgree Bad stackHi s' t' := by
  suffices ∀ n : Nat, ∀ off nWords : Ptr, nWords.toNat = n →
      ∀ s t : SvmState, SimAgree Bad stackHi s t →
      (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64 →
      (∀ x : UInt64, (base + off).toNat ≤ x.toNat → x.toNat < (base + off).toNat + nWords.toNat * 8 → ¬ Bad x) →
      Program.zeroWordsLoop base off nWords s = .ok () s' →
      ∃ t', Program.zeroWordsLoop base off nWords t = .ok () t' ∧ SimAgree Bad stackHi s' t' from
    this nWords.toNat off nWords rfl s t hSim hp2 hNB h
  intro n; induction n with
  | zero =>
    intro off nWords hn s t hSim _ _ h
    have hn0 : nWords = 0 := UInt64.toNat_inj.mp (by rw [hn]; rfl)
    unfold Program.zeroWordsLoop at h ⊢
    simp only [hn0, beq_self_eq_true, ↓reduceDIte] at h ⊢
    rw [pure_ok_iff] at h; rcases h with ⟨_, rfl⟩; exact ⟨t, rfl, hSim⟩
  | succ n ih =>
    intro off nWords hn s t hSim hp2 hNB h
    have hNe : ¬ (nWords == 0) = true := fun hc => by
      have : nWords = 0 := eq_of_beq hc
      have : nWords.toNat = 0 := by rw [this]; rfl
      omega
    have hFalse : (nWords == 0) = false := Bool.eq_false_iff.mpr hNe
    unfold Program.zeroWordsLoop at h ⊢
    simp only [hFalse, Bool.false_eq_true, ↓reduceDIte] at h ⊢
    have hNW8 : (base + off).toNat + 8 ≤ 2 ^ 64 := by omega
    have hNB8 : ∀ x, inSpan (base + off) 8 x → ¬ Bad x := fun x hx =>
      hNB x hx.1 (by have : (8 : UInt64).toNat = 8 := rfl; exact Nat.lt_of_lt_of_le hx.2 (by omega))
    rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hSt, hRec⟩
    obtain ⟨t1, hStT, hSim1⟩ := sim_storeU64 hSim hNW8 hNB8 hSt
    have h1u : (1 : UInt64).toNat = 1 := rfl; have h8u : (8 : UInt64).toNat = 8 := rfl
    have hSub : (nWords - 1).toNat = n := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1u]; omega
    rcases Nat.eq_zero_or_pos n with rfl | hnPos
    · have hp2' : (base + (off + 8)).toNat + (nWords - 1).toNat * 8 ≤ 2 ^ 64 := by
        rw [hSub]; exact Nat.le_of_lt (UInt64.toNat_lt _)
      have hNB' : ∀ x : UInt64, (base + (off + 8)).toNat ≤ x.toNat → x.toNat < (base + (off + 8)).toNat + (nWords - 1).toNat * 8 → ¬ Bad x :=
        fun _ hx1 hx2 => by rw [hSub] at hx2; omega
      obtain ⟨t', hRecT, hSim'⟩ := ih (off + 8) (nWords - 1) hSub s1 t1 hSim1 hp2' hNB' hRec
      exact ⟨t', bind_ok_mpr hStT hRecT, hSim'⟩
    · have hAdd8 : (base + (off + 8)).toNat = (base + off).toNat + 8 := by
        rw [← u64_add_assoc, u64_add_toNat_noWrap (by rw [h8u]; omega), h8u]
      have hp2' : (base + (off + 8)).toNat + (nWords - 1).toNat * 8 ≤ 2 ^ 64 := by rw [hAdd8, hSub]; omega
      have hNB' : ∀ x : UInt64, (base + (off + 8)).toNat ≤ x.toNat → x.toNat < (base + (off + 8)).toNat + (nWords - 1).toNat * 8 → ¬ Bad x := fun x hx1 hx2 => by
        rw [hAdd8] at hx1 hx2; rw [hSub] at hx2; exact hNB x (by omega) (by omega)
      obtain ⟨t', hRecT, hSim'⟩ := ih (off + 8) (nWords - 1) hSub s1 t1 hSim1 hp2' hNB' hRec
      exact ⟨t', bind_ok_mpr hStT hRecT, hSim'⟩

private theorem sim_findOrAllocLegSlot {mktK : Pubkey} {fData f1 f2 mktKey stackHi mid : Ptr} {s0 s t : SvmState}
    (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hF : fData = f1 ∨ fData = f2) (hLo : stackHi.toNat ≤ fData.toNat)
    (hm1 : stackHi.toNat ≤ mktKey.toNat) (hm2 : mktKey.toNat + 32 ≤ 2 ^ 64)
    (hmNB : ∀ x, inSpan mktKey 32 x → ¬ BadAddr mktK f1 f2 s0 x)
    (hZeroAct : ∀ j < 8, slotBad mktK fData s0 j → s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) ≠ 0)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t)
    {slot : UInt64} {s' : SvmState} (h : Program.findOrAllocLegSlot fData mktKey mid s = .ok slot s') :
    ∃ t', Program.findOrAllocLegSlot fData mktKey mid t = .ok slot t' ∧ SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧
      slot.toNat < 8 ∧ (s.readU8 (Program.legPtrAt fData slot + LegOff.active) = 0 ∨ readPubkey s (Program.legPtrAt fData slot + LegOff.market) = readPubkey s mktKey) := by
  unfold Program.findOrAllocLegSlot at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨ex, s1, hFL, h⟩
  obtain ⟨hFLT, hEqS1⟩ := sim_findLegLoop hf hf1 hf2 h12 hF hLo hSim hFL
  cases hEqS1
  by_cases hEx : ex < MAX_LEGS
  · simp only [hEx, ↓reduceIte] at h
    have hlt : ex.toNat < 8 := hEx
    have hLpV := legPtrAt_spanValid hf hlt
    have hU : UInt64.ofNat ex.toNat = ex := UInt64.ofNat_toNat
    have hNW32 := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
    have hMktNW : (Program.legPtrAt fData ex + LegOff.market).toNat = (Program.legPtrAt fData ex).toNat + LegOff.market.toNat :=
      u64_add_toNat_noWrap (by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; have : LegOff.market.toNat = 16 := rfl; omega)
    have hMktGe : stackHi.toNat ≤ (Program.legPtrAt fData ex + LegOff.market).toNat :=
      Nat.le_trans hLo (by rw [hMktNW]; have hIn := (legPtrAt_inSpan_pfl hf hlt ⟨Nat.le_refl _, by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩).1; omega)
    have hNBm : ∀ x, inSpan (Program.legPtrAt fData ex + LegOff.market) 32 x → ¬ BadAddr mktK f1 f2 s0 x := fun _ hx => by
      rw [← hU] at hx
      rcases hF with rfl | rfl
      · exact badAddr_disj_other_field hf1 hf2 h12 hlt (o := LegOff.market) (w := 32) (by decide) (by decide) (by decide) hx
      · exact fun hB => badAddr_disj_other_field hf2 hf1 (spansDisjoint_symm h12) hlt (o := LegOff.market) (w := 32) (by decide) (by decide) (by decide) hx (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
    have hEqP : readPubkey t (Program.legPtrAt fData ex + LegOff.market) = readPubkey s (Program.legPtrAt fData ex + LegOff.market) :=
      hSim.readPubkey_eq hMktGe hNW32 hNBm
    have hEqK : readPubkey t mktKey = readPubkey s mktKey := hSim.readPubkey_eq hm1 hm2 hmNB
    rw [bind_ok_iff] at h; rcases h with ⟨_, s2, hReq, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨hSlEq, rfl⟩
    rw [prog_requireKeyEq_ok_iff] at hReq; rcases hReq with ⟨hK, rfl⟩
    have hReqT : Program.requireKeyEq mktKey (Program.legPtrAt fData ex + LegOff.market) PErr.marketMismatch t = .ok () t :=
      (prog_requireKeyEq_ok_iff ..).mpr ⟨by rw [hEqK, hEqP]; exact hK, rfl⟩
    exact ⟨t, bind_ok_mpr hFLT (by simp only [hEx, ↓reduceIte]; exact bind_ok_mpr hReqT ((pure_ok_iff ..).mpr ⟨hSlEq, rfl⟩)),
      hSim, hSlEq ▸ hlt, Or.inr (hSlEq ▸ hK.symm)⟩
  · simp only [hEx, ↓reduceIte] at h
    rw [bind_ok_iff] at h; rcases h with ⟨emp, s1, hFE, h⟩
    obtain ⟨hFET, hEqS1⟩ := sim_findEmptySlotLoop hf hf1 hf2 h12 hF hLo hSim hFE
    cases hEqS1
    have ⟨hEmpLt, h⟩ := bind_require_ok h
    have hlt : emp.toNat < 8 := of_decide_eq_true hEmpLt
    have hLpV := legPtrAt_spanValid hf hlt
    have hU : UInt64.ofNat emp.toNat = emp := UInt64.ofNat_toNat
    have hAct0 : s.readU8 (Program.legPtrAt fData emp + LegOff.active) = 0 :=
      (findEmptySlotLoop_found fData 0 emp s s hFE hlt).2
    have hNotBad : ¬ slotBad mktK fData s0 emp.toNat := fun hb => hZeroAct emp.toNat hlt hb (hU.symm ▸ hAct0)
    have hNBslot : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ 104 → ∀ {x}, inSpan (Program.legPtrAt fData emp + o) w x → ¬ BadAddr mktK f1 f2 s0 x := fun {o w} ho {_} hx => by
      have hxFull := hLpV.inSpan_sub ho hx
      rw [← hU] at hxFull
      rcases hF with rfl | rfl
      · exact badAddr_disj_nonBad_slot hf1 hf2 h12 hlt hNotBad hxFull
      · exact fun hB => badAddr_disj_nonBad_slot hf2 hf1 (spansDisjoint_symm h12) hlt hNotBad hxFull (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
    have hActNW := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).2.1
    have hSideNW := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).2.1
    have hNBact : ¬ BadAddr mktK f1 f2 s0 (Program.legPtrAt fData emp + LegOff.active) :=
      hNBslot (o := LegOff.active) (w := 1) (by decide) ⟨Nat.le_refl _, by rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩
    have hNBside : ¬ BadAddr mktK f1 f2 s0 (Program.legPtrAt fData emp + LegOff.side) :=
      hNBslot (o := LegOff.side) (w := 1) (by decide) ⟨Nat.le_refl _, by rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hS1, h⟩; obtain ⟨t1, hT1, hSim1⟩ := sim_storeU8 hSim hNBact hS1
    rw [bind_ok_iff] at h; rcases h with ⟨_, s2, hS2, h⟩; obtain ⟨t2, hT2, hSim2⟩ := sim_storeU8 hSim1 hNBside hS2
    rw [bind_ok_iff] at h; rcases h with ⟨_, s3, hS3, h⟩; obtain ⟨t3, hT3, hSim3⟩ := sim_storeU64 hSim2 (hLpV.off_noWrap (off := LegOff.marketId) (w := 8) (by decide) (by decide)).2.1 (fun _ hx => hNBslot (o := LegOff.marketId) (w := 8) (by decide) hx) hS3
    rw [bind_ok_iff] at h; rcases h with ⟨_, s4, hS4, h⟩
    have hNW32 := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
    have hMktNW : (Program.legPtrAt fData emp + LegOff.market).toNat = (Program.legPtrAt fData emp).toNat + LegOff.market.toNat :=
      u64_add_toNat_noWrap (by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; have : LegOff.market.toNat = 16 := rfl; omega)
    have hMktGe : stackHi.toNat ≤ (Program.legPtrAt fData emp + LegOff.market).toNat :=
      Nat.le_trans hLo (by rw [hMktNW]; have hIn := (legPtrAt_inSpan_pfl hf hlt ⟨Nat.le_refl _, by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩).1; omega)
    obtain ⟨t4, hT4, hSim4⟩ := sim_pubkeyCopy hSim3 hm1 hm2 hmNB hMktGe hNW32 (fun _ hx => hNBslot (o := LegOff.market) (w := 32) (by decide) hx) hS4
    rw [bind_ok_iff] at h; rcases h with ⟨_, s5, hS5, h⟩; obtain ⟨t5, hT5, hSim5⟩ := sim_storeU64 hSim4 (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 (fun _ hx => hNBslot (o := LegOff.rawBasis) (w := 8) (by decide) hx) hS5
    rw [bind_ok_iff] at h; rcases h with ⟨_, s6, hS6, h⟩; obtain ⟨t6, hT6, hSim6⟩ := sim_storeU64 hSim5 (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 (fun _ hx => hNBslot (o := LegOff.entryK) (w := 8) (by decide) hx) hS6
    rw [bind_ok_iff] at h; rcases h with ⟨_, s7, hS7, h⟩; obtain ⟨t7, hT7, hSim7⟩ := sim_storeU64 hSim6 (hLpV.off_noWrap (off := LegOff.posPnl) (w := 8) (by decide) (by decide)).2.1 (fun _ hx => hNBslot (o := LegOff.posPnl) (w := 8) (by decide) hx) hS7
    rw [bind_ok_iff] at h; rcases h with ⟨_, s8, hS8, h⟩; obtain ⟨t8, hT8, hSim8⟩ := sim_storeU64 hSim7 (hLpV.off_noWrap (off := LegOff.cachedMm) (w := 8) (by decide) (by decide)).2.1 (fun _ hx => hNBslot (o := LegOff.cachedMm) (w := 8) (by decide) hx) hS8
    rw [bind_ok_iff] at h; rcases h with ⟨_, s9, hS9, h⟩; obtain ⟨t9, hT9, hSim9⟩ := sim_storeU64 hSim8 (hLpV.off_noWrap (off := LegOff.cachedIm) (w := 8) (by decide) (by decide)).2.1 (fun _ hx => hNBslot (o := LegOff.cachedIm) (w := 8) (by decide) hx) hS9
    rw [bind_ok_iff] at h; rcases h with ⟨_, s10, hS10, h⟩; obtain ⟨t10, hT10, hSim10⟩ := sim_storeU64 hSim9 (hLpV.off_noWrap (off := LegOff.lastRefreshSlot) (w := 8) (by decide) (by decide)).2.1 (fun _ hx => hNBslot (o := LegOff.lastRefreshSlot) (w := 8) (by decide) hx) hS10
    rw [bind_ok_iff] at h; rcases h with ⟨_, s11, hS11, hP⟩; obtain ⟨t11, hT11, hSim11⟩ := sim_storeU64 hSim10 (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1 (fun _ hx => hNBslot (o := LegOff.lockedMm) (w := 8) (by decide) hx) hS11
    rw [pure_ok_iff] at hP; rcases hP with ⟨hSlEq, rfl⟩
    refine ⟨t11, bind_ok_mpr hFLT ?_, hSim11, hSlEq ▸ hlt, Or.inl (hSlEq ▸ hAct0)⟩
    · simp only [hEx, ↓reduceIte]
      refine bind_ok_mpr hFET (bind_ok_mpr (require_unit_ok hEmpLt) ?_)
      refine bind_ok_mpr hT1 (bind_ok_mpr hT2 (bind_ok_mpr hT3 (bind_ok_mpr hT4 ?_)))
      refine bind_ok_mpr hT5 (bind_ok_mpr hT6 (bind_ok_mpr hT7 (bind_ok_mpr hT8 ?_)))
      exact bind_ok_mpr hT9 (bind_ok_mpr hT10 (bind_ok_mpr hT11 ((pure_ok_iff ..).mpr ⟨hSlEq, rfl⟩)))

private theorem sim_freeLegIfEmpty {mktK : Pubkey} {fData f1 f2 stackHi slotIdx : Ptr} {s0 s t : SvmState}
    (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hF : fData = f1 ∨ fData = f2) (hLo : stackHi.toNat ≤ fData.toNat) (hlt : slotIdx.toNat < 8)
    (hOk : ¬ slotBad mktK fData s0 slotIdx.toNat) (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t)
    {s' : SvmState} (h : Program.freeLegIfEmpty fData slotIdx s = .ok () s') :
    ∃ t', Program.freeLegIfEmpty fData slotIdx t = .ok () t' ∧ SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' := by
  have hLpV := legPtrAt_spanValid hf hlt
  have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  have hNB : ∀ x, inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx => by
    rw [← hU] at hx
    rcases hF with rfl | rfl
    · exact badAddr_disj_nonBad_slot hf1 hf2 h12 hlt hOk hx
    · exact fun hB => badAddr_disj_nonBad_slot hf2 hf1 (spansDisjoint_symm h12) hlt hOk hx (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
  have hLGe : stackHi.toNat ≤ (Program.legPtrAt fData slotIdx).toNat :=
    Nat.le_trans hLo (legPtrAt_inSpan_pfl hf hlt ⟨Nat.le_refl _, by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩).1
  have hLdF : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ 104 →
      stackHi.toNat ≤ (Program.legPtrAt fData slotIdx + o).toNat ∧ (Program.legPtrAt fData slotIdx + o).toNat + w.toNat ≤ 2 ^ 64 ∧
      (∀ x, inSpan (Program.legPtrAt fData slotIdx + o) w x → ¬ BadAddr mktK f1 f2 s0 x) := fun {o w} ho =>
    have hnw : (Program.legPtrAt fData slotIdx + o).toNat = (Program.legPtrAt fData slotIdx).toNat + o.toNat :=
      u64_add_toNat_noWrap (by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega)
    ⟨by rw [hnw]; omega, by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; rw [hnw]; omega,
     fun x hx => hNB x (hLpV.inSpan_sub (by have : PflOff.legStride.toNat = 104 := rfl; omega) hx)⟩
  unfold Program.freeLegIfEmpty at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨act, s1, hL1, h⟩
  have hF0 := hLdF (o := LegOff.active) (w := 1) (by decide)
  have ⟨hL1T, hSim1⟩ := sim_loadU8 hSim hF0.1 (hF0.2.2 _ ⟨Nat.le_refl _, by have := hF0.2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩) hL1
  by_cases ha : (act != 0) = true
  · simp only [ha, ↓reduceIte] at h
    rw [bind_ok_iff] at h; rcases h with ⟨side, s2, hL2, h⟩
    have hF1 := hLdF (o := LegOff.side) (w := 1) (by decide)
    have ⟨hL2T, hSim2⟩ := sim_loadU8 hSim1 hF1.1 (hF1.2.2 _ ⟨Nat.le_refl _, by have := hF1.2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩) hL2
    rw [bind_ok_iff] at h; rcases h with ⟨rawB, s3, hL3, h⟩
    have hF2 := hLdF (o := LegOff.rawBasis) (w := 8) (by decide)
    have ⟨hL3T, hSim3⟩ := sim_loadU64 hSim2 hF2.1 hF2.2.1 hF2.2.2 hL3
    rw [bind_ok_iff] at h; rcases h with ⟨pnl, s4, hL4, h⟩
    have hF3 := hLdF (o := LegOff.posPnl) (w := 8) (by decide)
    have ⟨hL4T, hSim4⟩ := sim_loadU64 hSim3 hF3.1 hF3.2.1 hF3.2.2 hL4
    rw [bind_ok_iff] at h; rcases h with ⟨lock, s5, hL5, h⟩
    have hF4 := hLdF (o := LegOff.lockedMm) (w := 8) (by decide)
    have ⟨hL5T, hSim5⟩ := sim_loadU64 hSim4 hF4.1 hF4.2.1 hF4.2.2 hL5
    by_cases hz : (side == SIDE_FLAT && rawB == 0 && pnl == 0 && lock == 0) = true
    · simp only [hz, ↓reduceIte] at h
      have hCnt : (PflOff.legStride >>> 3).toNat * 8 = 104 := by decide
      obtain ⟨t', hZT, hSim'⟩ := sim_zeroWordsLoop hSim5 (by rw [u64_add_0]; have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega)
        (fun x hx1 hx2 => hNB x ⟨by rw [u64_add_0] at hx1; exact hx1, by rw [u64_add_0, hCnt] at hx2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩) h
      exact ⟨t', bind_ok_mpr hL1T (by simp only [ha, ↓reduceIte]; exact bind_ok_mpr hL2T (bind_ok_mpr hL3T
        (bind_ok_mpr hL4T (bind_ok_mpr hL5T (by simp only [hz, ↓reduceIte]; exact hZT))))), hSim'⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨_, rfl⟩
      exact ⟨t, bind_ok_mpr hL1T (by simp only [ha, ↓reduceIte]; exact bind_ok_mpr hL2T (bind_ok_mpr hL3T
        (bind_ok_mpr hL4T (bind_ok_mpr hL5T (by simp only [hz, Bool.false_eq_true, ↓reduceIte]; rfl))))), hSim5⟩
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨_, rfl⟩
    exact ⟨t, bind_ok_mpr hL1T (by simp only [ha, Bool.false_eq_true, ↓reduceIte]; rfl), hSim1⟩

private theorem sim_legCloseCapU64 {mktK : Pubkey} {mData fData f1 f2 stackHi mid : Ptr} {targetSide : UInt8}
    {s0 s t : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size)
    (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size) (hF : fData = f1 ∨ fData = f2)
    (hLoM : stackHi.toNat ≤ mData.toNat) (hLoF : stackHi.toNat ≤ fData.toNat)
    (hBadHi : ∀ x, BadAddr mktK f1 f2 s0 x → stackHi.toNat ≤ x.toNat)
    (hTarget : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hBadStill : ∀ j < 8, slotBad mktK fData s0 j →
      let lp := Program.legPtrAt fData (UInt64.ofNat j)
      s.readU8 (lp + LegOff.side) = s0.readU8 (lp + LegOff.side) ∧
      s.readU64 (lp + LegOff.rawBasis) = s0.readU64 (lp + LegOff.rawBasis))
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 8)
    {q : UInt64} {s' : SvmState} (h : Program.legCloseCapU64 mData fData mid targetSide s = .ok q s') :
    ∃ t', Program.legCloseCapU64 mData fData mid targetSide t = .ok q t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 8 ∧
      (t.stackSp = s.stackSp → t'.stackSp = s'.stackSp ∧ (stackHi = s.stackSp → SimAgree (BadAddr mktK f1 f2 s0) s'.stackSp s' t')) := by
  have hZeroSt : ∀ st : SvmState, StackStep st st 8 := fun st => by unfold StackStep; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
  unfold Program.legCloseCapU64 at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨slot, s1, hFL, h⟩
  obtain ⟨hFLT, hEqS⟩ := sim_findLegLoop hf hf1 hf2 h12 hF hLoF hSim hFL
  cases hEqS
  by_cases hGe : slot ≥ MAX_LEGS
  · simp only [hGe, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨hq, hEqS'⟩; subst s'
    exact ⟨t, bind_ok_mpr hFLT (by simp only [hGe, ↓reduceIte]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩), hSim, hZeroSt s, fun hE => ⟨hE, fun he => he ▸ hSim⟩⟩
  · simp only [hGe, ↓reduceIte] at h
    have hlt : slot.toNat < 8 := Nat.lt_of_not_ge fun hc => hGe (UInt64.le_iff_toNat_le.mpr hc)
    have hLpV := legPtrAt_spanValid hf hlt
    have hU : UInt64.ofNat slot.toNat = slot := UInt64.ofNat_toNat
    have hLGe : stackHi.toNat ≤ (Program.legPtrAt fData slot).toNat :=
      Nat.le_trans hLoF (legPtrAt_inSpan_pfl hf hlt ⟨Nat.le_refl _, by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩).1
    by_cases hBad : slotBad mktK fData s0 slot.toNat
    · have hBA : ∀ {o w : UInt64}, (o = LegOff.side ∧ w = 1 ∨ o = LegOff.rawBasis ∧ w = 8) →
          ∀ x, inSpan (Program.legPtrAt fData slot + o) w x → BadAddr mktK f1 f2 s0 x := fun hMem x hx => by
        rw [← hU] at hx
        rcases hF with rfl | rfl
        · exact Or.inl ⟨slot.toNat, hlt, hBad, by rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl hx; exact Or.inr hx⟩
        · exact Or.inr ⟨slot.toNat, hlt, hBad, by rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl hx; exact Or.inr hx⟩
      have hSideZ : t.readU8 (Program.legPtrAt fData slot + LegOff.side) = 0 :=
        hSim.badZ _ (hBA (Or.inl ⟨rfl, rfl⟩) _ ⟨Nat.le_refl _, by have := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩)
      have hTne : ((0 : UInt8) != targetSide) = true := by rcases hTarget with rfl | rfl <;> decide
      have hEqQ : q = 0 ∧ s' = s := by
        have hbS := hBadStill slot.toNat hlt hBad
        have hBad' : ¬ ((s.readU8 (Program.legPtrAt fData slot + LegOff.side) = SIDE_FLAT ∧ s.readU64 (Program.legPtrAt fData slot + LegOff.rawBasis) = 0) ∨
                        ((s.readU8 (Program.legPtrAt fData slot + LegOff.side) = SIDE_LONG ∨ s.readU8 (Program.legPtrAt fData slot + LegOff.side) = SIDE_SHORT) ∧
                         0 < (s.readU64 (Program.legPtrAt fData slot + LegOff.rawBasis)).toNat)) := by
          have := hBad.2.2; rw [hU] at this
          have hs1 : s.readU8 (Program.legPtrAt fData slot + LegOff.side) = s0.readU8 (Program.legPtrAt fData slot + LegOff.side) := by
            have := hbS.1; rwa [hU] at this
          have hs2 : s.readU64 (Program.legPtrAt fData slot + LegOff.rawBasis) = s0.readU64 (Program.legPtrAt fData slot + LegOff.rawBasis) := by
            have := hbS.2; rwa [hU] at this
          rwa [hs1, hs2]
        rw [bind_ok_iff] at h; rcases h with ⟨sd, s2, hL1, h⟩; rw [loadU8_ok_iff] at hL1; rcases hL1 with ⟨hSd, hEqS2⟩; cases hEqS2
        by_cases hNeS : (sd != targetSide) = true
        · simp only [hNeS, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
        · simp only [hNeS, Bool.false_eq_true, ↓reduceIte] at h
          have hSdEq : s.readU8 (Program.legPtrAt fData slot + LegOff.side) = targetSide := by
            have hT : sd = targetSide := by revert hNeS; simp
            exact hSd.symm.trans hT
          have hRb0 : s.readU64 (Program.legPtrAt fData slot + LegOff.rawBasis) = 0 := by
            have hT : s.readU8 (Program.legPtrAt fData slot + LegOff.side) = SIDE_LONG ∨ s.readU8 (Program.legPtrAt fData slot + LegOff.side) = SIDE_SHORT :=
              hSdEq ▸ hTarget
            exact Classical.byContradiction fun hnz =>
              hBad' (Or.inr ⟨hT, Nat.pos_of_ne_zero fun hz0 => hnz (UInt64.toNat_inj.mp (by rw [hz0]; rfl))⟩)
          rw [bind_ok_iff] at h; rcases h with ⟨rb, s3, hL2, h⟩; rw [loadU64_ok_iff] at hL2; rcases hL2 with ⟨hRb, hEqS3⟩; cases hEqS3
          have hRb' : rb = 0 := hRb.trans hRb0
          rw [hRb'] at h; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      rcases hEqQ with ⟨rfl, hEqS'⟩; cases hEqS'
      refine ⟨t, bind_ok_mpr hFLT ?_, hSim, hZeroSt s, fun hE => ⟨hE, fun he => he ▸ hSim⟩⟩
      · simp only [hGe, ↓reduceIte]
        have hLdZ : loadU8 (Program.legPtrAt fData slot) LegOff.side t = .ok 0 t := (loadU8_ok_iff ..).mpr ⟨hSideZ.symm, rfl⟩
        exact bind_ok_mpr hLdZ (by simp only [hTne, ↓reduceIte]; rfl)
    · have hNBf : ∀ x, inSpan (Program.legPtrAt fData slot) PflOff.legStride x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx => by
        rw [← hU] at hx
        rcases hF with rfl | rfl
        · exact badAddr_disj_nonBad_slot hf1 hf2 h12 hlt hBad hx
        · exact fun hB => badAddr_disj_nonBad_slot hf2 hf1 (spansDisjoint_symm h12) hlt hBad hx (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
      have hNBm : ∀ x, inSpan mData MktOff.size x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx => badAddr_disj_span hf1 hf2 hm1 hm2 hx
      have hSdNW : (Program.legPtrAt fData slot + LegOff.side).toNat + 1 ≤ 2 ^ 64 := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).2.1
      have hRbNW : (Program.legPtrAt fData slot + LegOff.rawBasis).toNat + 8 ≤ 2 ^ 64 := (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
      have hSdGe : stackHi.toNat ≤ (Program.legPtrAt fData slot + LegOff.side).toNat := by
        rw [u64_add_toNat_noWrap (by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; have : LegOff.side.toNat = 1 := rfl; omega)]; omega
      have hRbGe : stackHi.toNat ≤ (Program.legPtrAt fData slot + LegOff.rawBasis).toNat := by
        rw [u64_add_toNat_noWrap (by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; have : LegOff.rawBasis.toNat = 48 := rfl; omega)]; omega
      rw [bind_ok_iff] at h; rcases h with ⟨sd, s2, hL1, h⟩
      have ⟨hL1T, hSim2⟩ := sim_loadU8 hSim hSdGe
        (hNBf _ (hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide) ⟨Nat.le_refl _, by rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩)) hL1
      have hS2Eq : s2 = s := ((loadU8_ok_iff ..).mp hL1).2
      by_cases hNe : (sd != targetSide) = true
      · simp only [hNe, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨hq, hEqS'⟩
        have hStEq : s' = s := hEqS'.trans hS2Eq
        subst s'; cases hS2Eq
        refine ⟨t, bind_ok_mpr hFLT ?_, hSim2, hZeroSt s, fun hE => ⟨hE, fun he => he ▸ hSim2⟩⟩
        · simp only [hGe, ↓reduceIte]; exact bind_ok_mpr hL1T (by simp only [hNe, ↓reduceIte]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩)
      · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at h
        rw [bind_ok_iff] at h; rcases h with ⟨rLeg, s3, hL2, h⟩
        have ⟨hL2T, hSim3⟩ := sim_loadU64 hSim2 hRbGe hRbNW (fun x hx => hNBf x (hLpV.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) hx)) hL2
        have hS3Eq : s3 = s := ((loadU64_ok_iff ..).mp hL2).2.trans hS2Eq
        by_cases hr0 : (rLeg == 0) = true
        · simp only [hr0, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨hq, hEqS'⟩
          have hStEq : s' = s := hEqS'.trans hS3Eq
          subst s'; cases hS3Eq
          refine ⟨t, bind_ok_mpr hFLT ?_, hSim3, hZeroSt s, fun hE => ⟨hE, fun he => he ▸ hSim3⟩⟩
          · simp only [hGe, ↓reduceIte]
            refine bind_ok_mpr hL1T ?_
            simp only [hNe, Bool.false_eq_true, ↓reduceIte]
            refine bind_ok_mpr hL2T ?_
            simp only [hr0, ↓reduceIte]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩
        · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at h
          have mkM : ∀ {o : UInt64}, o.toNat + 8 ≤ MktOff.size.toNat →
              stackHi.toNat ≤ (mData + o).toNat ∧ (mData + o).toNat + 8 ≤ 2 ^ 64 ∧ (∀ x, inSpan (mData + o) 8 x → ¬ BadAddr mktK f1 f2 s0 x) := fun {o} ho =>
            have hnw : (mData + o).toNat = mData.toNat + o.toNat := u64_add_toNat_noWrap (by have := hm.2; omega)
            ⟨by rw [hnw]; omega, by have := hm.2; rw [hnw]; omega, fun x hx => hNBm x (hm.inSpan_sub ho hx)⟩
          have hM1 := mkM (o := if targetSide == SIDE_LONG then MktOff.oiLong else MktOff.oiShort) (by by_cases hTL : (targetSide == SIDE_LONG) = true <;> simp only [hTL, ↓reduceIte, Bool.false_eq_true] <;> decide)
          have hM2 := mkM (o := if targetSide == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort) (by by_cases hTL : (targetSide == SIDE_LONG) = true <;> simp only [hTL, ↓reduceIte, Bool.false_eq_true] <;> decide)
          rw [bind_ok_iff] at h; rcases h with ⟨oiS, s4, hL3, h⟩
          have ⟨hL3T, hSim4⟩ := sim_loadU64 hSim3 hM1.1 hM1.2.1 hM1.2.2 hL3
          rw [bind_ok_iff] at h; rcases h with ⟨rawS, s5, hL4, h⟩
          have ⟨hL4T, hSim5⟩ := sim_loadU64 hSim4 hM2.1 hM2.2.1 hM2.2.2 hL4
          have hS5Eq : s5 = s := ((loadU64_ok_iff ..).mp hL4).2.trans (((loadU64_ok_iff ..).mp hL3).2.trans hS3Eq)
          cases hS5Eq
          have hSp5 : StackRoom s 8 := hSp
          by_cases hoz : (oiS == 0 || rawS == 0) = true
          · simp only [hoz, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨hq, hEqS'⟩
            subst s'
            refine ⟨t, bind_ok_mpr hFLT ?_, hSim5, hZeroSt s, fun hE => ⟨hE, fun he => he ▸ hSim5⟩⟩
            · simp only [hGe, ↓reduceIte]
              refine bind_ok_mpr hL1T ?_
              simp only [hNe, Bool.false_eq_true, ↓reduceIte]
              refine bind_ok_mpr hL2T ?_
              simp only [hr0, Bool.false_eq_true, ↓reduceIte]
              refine bind_ok_mpr hL3T (bind_ok_mpr hL4T ?_)
              simp only [hoz, ↓reduceIte]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩
          · simp only [hoz, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hoe : (oiS == rawS) = true
            · simp only [hoe, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨hq, hEqS'⟩
              subst s'
              refine ⟨t, bind_ok_mpr hFLT ?_, hSim5, hZeroSt s, fun hE => ⟨hE, fun he => he ▸ hSim5⟩⟩
              · simp only [hGe, ↓reduceIte]
                refine bind_ok_mpr hL1T ?_
                simp only [hNe, Bool.false_eq_true, ↓reduceIte]
                refine bind_ok_mpr hL2T ?_
                simp only [hr0, Bool.false_eq_true, ↓reduceIte]
                refine bind_ok_mpr hL3T (bind_ok_mpr hL4T ?_)
                simp only [hoz, Bool.false_eq_true, ↓reduceIte, hoe]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩
            · simp only [hoe, Bool.false_eq_true, ↓reduceIte] at h
              rw [bind_ok_iff] at h; rcases h with ⟨q0, s6, hMd, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨hq, hEqS'⟩
              subst s'
              have hOkMd := MathSpecs.mulDiv64_full_spec rLeg oiS rawS q0 s s6 hSp5 hMd
              by_cases hSpEqHi : t.stackSp = s.stackSp ∧ stackHi = s.stackSp
              · have hSim5' : SimAgree (BadAddr mktK f1 f2 s0) s.stackSp s t := by rw [← hSpEqHi.2]; exact hSim5
                have hBadHi5 : ∀ x, BadAddr mktK f1 f2 s0 x → s.stackSp.toNat ≤ x.toNat := by rw [← hSpEqHi.2]; exact hBadHi
                obtain ⟨t6, hMdT, hSim6S, _, hEq6⟩ := sim_mulDiv64_stack hSim5' hSpEqHi.1 hBadHi5 hSp5 hMd
                have hLe1 : s6.stackSp.toNat ≤ stackHi.toNat := by rw [hSpEqHi.2]; exact hOkMd.2.2.2.2.1.2
                have hSim6 : SimAgree (BadAddr mktK f1 f2 s0) stackHi s6 t6 :=
                  hSim6S.mono hLe1 (by rw [hEq6]; exact hLe1)
                refine ⟨t6, bind_ok_mpr hFLT ?_, hSim6, hOkMd.2.2.2.2.1, fun _ => ⟨hEq6, fun _ => hSim6S⟩⟩
                · simp only [hGe, ↓reduceIte]
                  refine bind_ok_mpr hL1T ?_
                  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
                  refine bind_ok_mpr hL2T ?_
                  simp only [hr0, Bool.false_eq_true, ↓reduceIte]
                  refine bind_ok_mpr hL3T (bind_ok_mpr hL4T ?_)
                  simp only [hoz, Bool.false_eq_true, ↓reduceIte, hoe]
                  exact bind_ok_mpr hMdT ((pure_ok_iff ..).mpr ⟨hq, rfl⟩)
              · obtain ⟨t6, hMdT, hSim6⟩ := sim_mulDiv64 hSim5 hBadHi hSp5 hMd
                refine ⟨t6, bind_ok_mpr hFLT ?_, hSim6, hOkMd.2.2.2.2.1, fun hE => ⟨mulDiv64_preserves_spEq hMd hMdT hE, fun hc => absurd ⟨hE, hc⟩ hSpEqHi⟩⟩
                · simp only [hGe, ↓reduceIte]
                  refine bind_ok_mpr hL1T ?_
                  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
                  refine bind_ok_mpr hL2T ?_
                  simp only [hr0, Bool.false_eq_true, ↓reduceIte]
                  refine bind_ok_mpr hL3T (bind_ok_mpr hL4T ?_)
                  simp only [hoz, Bool.false_eq_true, ↓reduceIte, hoe]
                  exact bind_ok_mpr hMdT ((pure_ok_iff ..).mpr ⟨hq, rfl⟩)

/-! ### Section 2b: `BadSlotPres`, Mid-Level Helpers, `FreshCtxSafe`, `sim_tradeCore`, `sim_tradeNettedCore` -/

private def BadSlotAddr (mktK : Pubkey) (f1 f2 : Ptr) (s0 : SvmState) (x : UInt64) : Prop :=
  (∃ j < 8, slotBad mktK f1 s0 j ∧ inSpan (Program.legPtrAt f1 (UInt64.ofNat j)) PflOff.legStride x) ∨
  (∃ j < 8, slotBad mktK f2 s0 j ∧ inSpan (Program.legPtrAt f2 (UInt64.ofNat j)) PflOff.legStride x)

private def BadSlotPres (mktK : Pubkey) (f1 f2 : Ptr) (s0 s s' : SvmState) : Prop :=
  ∀ x : UInt64, BadSlotAddr mktK f1 f2 s0 x → s'.mem x = s.mem x

private theorem BadSlotPres.refl {mktK : Pubkey} {f1 f2 : Ptr} {s0 s : SvmState} :
    BadSlotPres mktK f1 f2 s0 s s := fun _ _ => rfl

private theorem BadSlotPres.trans {mktK : Pubkey} {f1 f2 : Ptr} {s0 s1 s2 s3 : SvmState}
    (h1 : BadSlotPres mktK f1 f2 s0 s1 s2) (h2 : BadSlotPres mktK f1 f2 s0 s2 s3) :
    BadSlotPres mktK f1 f2 s0 s1 s3 := fun x hx => (h2 x hx).trans (h1 x hx)

private theorem badSlotAddr_sub_pfls {mktK : Pubkey} {f1 f2 : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) {x : Ptr} (h : BadSlotAddr mktK f1 f2 s0 x) :
    inSpan f1 PflOff.size x ∨ inSpan f2 PflOff.size x := by
  rcases h with ⟨j, hj, _, hIn⟩ | ⟨j, hj, _, hIn⟩
  · exact Or.inl (legPtrAt_inSpan_pfl hf1 (ofNat_lt8 hj) hIn)
  · exact Or.inr (legPtrAt_inSpan_pfl hf2 (ofNat_lt8 hj) hIn)

private theorem badSlotAddr_disj_span {mktK : Pubkey} {f1 f2 p w : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h1 : spansDisjoint p w f1 PflOff.size) (h2 : spansDisjoint p w f2 PflOff.size)
    {x : Ptr} (hx : inSpan p w x) : ¬ BadSlotAddr mktK f1 f2 s0 x := fun hB => by
  rcases badSlotAddr_sub_pfls hf1 hf2 hB with h | h
  · exact spansDisjoint_elim h1 hx h
  · exact spansDisjoint_elim h2 hx h

private theorem badSlotAddr_disj_hdr {mktK : Pubkey} {f1 f2 : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    {x : Ptr} (hx : inSpan f1 PflOff.headerSize x) : ¬ BadSlotAddr mktK f1 f2 s0 x := fun hB => by
  have hx0 : inSpan (f1 + 0) PflOff.headerSize x := by rwa [u64_add_0]
  rcases hB with ⟨j, hj, _, hIn⟩ | ⟨j, hj, _, hIn⟩
  · exact otherPubkeyCohPres_hdr_disj hf1 (by decide) hx0 (legPtrAt_inSpan_legs hf1 (ofNat_lt8 hj) hIn)
  · exact spansDisjoint_elim h12 (hf1.inSpan_sub (off := 0) (w := PflOff.headerSize) (by decide) hx0)
      (legPtrAt_inSpan_pfl hf2 (ofNat_lt8 hj) hIn)

private theorem badSlotAddr_disj_nonBad_slot {mktK : Pubkey} {f1 f2 : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    {j : Nat} (hj : j < 8) (hOk : ¬ slotBad mktK f1 s0 j)
    {x : Ptr} (hx : inSpan (Program.legPtrAt f1 (UInt64.ofNat j)) PflOff.legStride x) :
    ¬ BadSlotAddr mktK f1 f2 s0 x := fun hB => by
  rcases hB with ⟨j', hj', hBad', hIn⟩ | ⟨j', hj', _, hIn⟩
  · have hne : j ≠ j' := fun he => hOk (he ▸ hBad')
    have hDisjJ := legPtrAt_disj_slots hf1 (ofNat_lt8 hj) (ofNat_lt8 hj') fun hEq => hne (by
      have := congrArg UInt64.toNat hEq
      rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this)
    exact spansDisjoint_elim hDisjJ hx hIn
  · exact spansDisjoint_elim h12 (legPtrAt_inSpan_pfl hf1 (ofNat_lt8 hj) hx) (legPtrAt_inSpan_pfl hf2 (ofNat_lt8 hj') hIn)

private theorem badSlotAddr_stackHi {mktK : Pubkey} {f1 f2 : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) {x : UInt64} (h : BadSlotAddr mktK f1 f2 s0 x) :
    STACK_MEM_HI.toNat ≤ x.toNat := by
  rcases badSlotAddr_sub_pfls hf1 hf2 h with hx | hx
  · exact Nat.le_trans hf1.1 hx.1
  · exact Nat.le_trans hf2.1 hx.1

private theorem badSlotPres_of_writeU8 {mktK : Pubkey} {f1 f2 p : Ptr} {v : UInt8} {s0 s s' : SvmState}
    (hNB : ¬ BadSlotAddr mktK f1 f2 s0 p) (h : s' = s.writeU8 p v) : BadSlotPres mktK f1 f2 s0 s s' :=
  fun x hx => by rw [h]; exact mem_writeU8_ne s p x v (fun he => hNB (he ▸ hx))

private theorem badSlotPres_of_writeU64 {mktK : Pubkey} {f1 f2 p v : Ptr} {s0 s s' : SvmState}
    (hp2 : p.toNat + 8 ≤ 2 ^ 64) (hNB : ∀ x, inSpan p 8 x → ¬ BadSlotAddr mktK f1 f2 s0 x)
    (h : s' = s.writeU64 p v) : BadSlotPres mktK f1 f2 s0 s s' :=
  fun x hx => by rw [h]; exact mem_writeU64_outside_span s p x v hp2 (fun hin => hNB x hin hx)

private theorem badSlotPres_of_stackOnly {mktK : Pubkey} {f1 f2 : Ptr} {s0 s s' : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hMem : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) :
    BadSlotPres mktK f1 f2 s0 s s' := fun x hx => hMem x (badSlotAddr_stackHi hf1 hf2 hx)

private theorem badSlotPres_to_hZeroAct {mktK : Pubkey} {f1 f2 fData : Ptr} {s0 s : SvmState}
    (hf : PflPtrValid fData) (hF : fData = f1 ∨ fData = f2) (hP : BadSlotPres mktK f1 f2 s0 s0 s) :
    ∀ j < 8, slotBad mktK fData s0 j → s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) ≠ 0 :=
  fun j hj hBad => by
    have hLpV := legPtrAt_spanValid hf (ofNat_lt8 hj)
    have hIn := hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide)
      ⟨Nat.le_refl _, by have := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩
    have hEq : s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) =
        s0.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) :=
      hP _ (by rcases hF with rfl | rfl; exact Or.inl ⟨j, hj, hBad, hIn⟩; exact Or.inr ⟨j, hj, hBad, hIn⟩)
    rw [hEq]; exact hBad.1

private theorem badSlotPres_to_hBadStill {mktK : Pubkey} {f1 f2 fData : Ptr} {s0 s : SvmState}
    (hf : PflPtrValid fData) (hF : fData = f1 ∨ fData = f2) (hP : BadSlotPres mktK f1 f2 s0 s0 s) :
    ∀ j < 8, slotBad mktK fData s0 j →
      let lp := Program.legPtrAt fData (UInt64.ofNat j)
      s.readU8 (lp + LegOff.side) = s0.readU8 (lp + LegOff.side) ∧
      s.readU64 (lp + LegOff.rawBasis) = s0.readU64 (lp + LegOff.rawBasis) := fun j hj hBad => by
  have hLpV := legPtrAt_spanValid hf (ofNat_lt8 hj)
  have hBS : ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x → s.mem x = s0.mem x := fun x hx =>
    hP x (by rcases hF with rfl | rfl; exact Or.inl ⟨j, hj, hBad, hx⟩; exact Or.inr ⟨j, hj, hBad, hx⟩)
  exact ⟨hBS _ (hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide)
      ⟨Nat.le_refl _, by have := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩),
    readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hBS x (hLpV.inSpan_sub (by decide) hx)⟩

private theorem badSlotPres_not_bad_of_alloc {mktK : Pubkey} {f1 f2 fData : Ptr} {s0 s : SvmState} {slot : UInt64}
    (hf : PflPtrValid fData) (hF : fData = f1 ∨ fData = f2) (hP : BadSlotPres mktK f1 f2 s0 s0 s)
    (hlt : slot.toNat < 8)
    (hAl : s.readU8 (Program.legPtrAt fData slot + LegOff.active) = 0 ∨ readPubkey s (Program.legPtrAt fData slot + LegOff.market) = mktK) :
    ¬ slotBad mktK fData s0 slot.toNat := fun hBad => by
  have hLpV := legPtrAt_spanValid hf hlt
  have hU : UInt64.ofNat slot.toNat = slot := UInt64.ofNat_toNat
  have hBS : ∀ x, inSpan (Program.legPtrAt fData slot) PflOff.legStride x → s.mem x = s0.mem x := fun x hx =>
    hP x (by rw [← hU] at hx; rcases hF with rfl | rfl; exact Or.inl ⟨slot.toNat, hlt, hBad, hx⟩; exact Or.inr ⟨slot.toNat, hlt, hBad, hx⟩)
  rcases hAl with h0 | hM
  · have hEq : s.readU8 (Program.legPtrAt fData slot + LegOff.active) = s0.readU8 (Program.legPtrAt fData slot + LegOff.active) :=
      hBS _ (hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide)
        ⟨Nat.le_refl _, by have := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩)
    unfold slotBad at hBad; rw [hU] at hBad; rw [h0] at hEq; exact hBad.1 hEq.symm
  · have hEq : readPubkey s (Program.legPtrAt fData slot + LegOff.market) = readPubkey s0 (Program.legPtrAt fData slot + LegOff.market) :=
      readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
        fun x hx => hBS x (hLpV.inSpan_sub (by decide) hx)
    unfold slotBad at hBad; rw [hU] at hBad; rw [hM] at hEq; exact hBad.2.1 hEq.symm

private theorem badSlotPres_findOrAllocLegSlot {mktK : Pubkey} {fData f1 f2 mktKey mid slot : Ptr} {s0 s s' : SvmState}
    (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hF : fData = f1 ∨ fData = f2)
    (hP : BadSlotPres mktK f1 f2 s0 s0 s) (h : Program.findOrAllocLegSlot fData mktKey mid s = .ok slot s') :
    BadSlotPres mktK f1 f2 s0 s s' := by
  unfold Program.findOrAllocLegSlot at h
  rw [bind_ok_iff] at h; rcases h with ⟨ex, s1, hFL, h⟩
  rw [findLegLoop_pure fData mid 0 s ex s1 hFL] at h
  by_cases hEx : ex < MAX_LEGS
  · simp only [hEx, ↓reduceIte] at h
    rw [bind_ok_iff] at h; rcases h with ⟨_, s2, hReq, hP'⟩
    rw [prog_requireKeyEq_ok_iff] at hReq; rcases hReq with ⟨_, rfl⟩
    rw [pure_ok_iff] at hP'; rcases hP' with ⟨_, rfl⟩; exact BadSlotPres.refl
  · simp only [hEx, ↓reduceIte] at h
    rw [bind_ok_iff] at h; rcases h with ⟨emp, s1, hFE, h⟩
    rw [findEmptySlotLoop_pure fData 0 s emp s1 hFE] at h
    have ⟨hEmpLt, h⟩ := bind_require_ok h
    have hlt : emp.toNat < 8 := of_decide_eq_true hEmpLt
    have hAct0 : s.readU8 (Program.legPtrAt fData emp + LegOff.active) = 0 :=
      (findEmptySlotLoop_found fData 0 emp s s (by rwa [findEmptySlotLoop_pure fData 0 s emp s1 hFE] at hFE) hlt).2
    have hNotBad : ¬ slotBad mktK fData s0 emp.toNat := fun hb => by
      have hA : s.readU8 (Program.legPtrAt fData (UInt64.ofNat emp.toNat) + LegOff.active) = 0 := by rwa [UInt64.ofNat_toNat]
      exact badSlotPres_to_hZeroAct hf hF hP emp.toNat hlt hb hA
    have hLpV := legPtrAt_spanValid hf hlt
    have hU : UInt64.ofNat emp.toNat = emp := UInt64.ofNat_toNat
    have hNBslot : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ 104 → ∀ {x}, inSpan (Program.legPtrAt fData emp + o) w x →
        ¬ BadSlotAddr mktK f1 f2 s0 x := fun {o w} ho {_} hx => by
      have hxFull := hLpV.inSpan_sub ho hx; rw [← hU] at hxFull
      rcases hF with rfl | rfl
      · exact badSlotAddr_disj_nonBad_slot hf1 hf2 h12 hlt hNotBad hxFull
      · exact fun hB => badSlotAddr_disj_nonBad_slot hf2 hf1 (spansDisjoint_symm h12) hlt hNotBad hxFull
          (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
    have hW64 : ∀ {o : UInt64} (ho : o.toNat + 8 ≤ 104) {v : Ptr} {sa sb : SvmState},
        storeU64 (Program.legPtrAt fData emp) o v sa = .ok () sb → BadSlotPres mktK f1 f2 s0 sa sb := fun {o} ho {v} {sa} {sb} hw =>
      badSlotPres_of_writeU64 (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 (fun _ hx => hNBslot ho hx) ((storeU64_ok_iff ..).mp hw)
    have hW8 : ∀ {o : UInt64} (ho : o.toNat + 1 ≤ 104) {v : UInt8} {sa sb : SvmState},
        storeU8 (Program.legPtrAt fData emp) o v sa = .ok () sb → BadSlotPres mktK f1 f2 s0 sa sb := fun {o} ho {v} {sa} {sb} hw =>
      badSlotPres_of_writeU8 (hNBslot ho ⟨Nat.le_refl _, by have := (hLpV.off_noWrap (off := o) (w := 1) ho (by decide)).2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩) ((storeU8_ok_iff ..).mp hw)
    rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, s2, h2, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, s3, h3, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, s4, h4, h⟩
    have hp4 : BadSlotPres mktK f1 f2 s0 s3 s4 := fun x hx => by
      have hNW32 := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      have hMktNW : (Program.legPtrAt fData emp + LegOff.market).toNat = (Program.legPtrAt fData emp).toNat + LegOff.market.toNat :=
        u64_add_toNat_noWrap (by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; have : LegOff.market.toNat = 16 := rfl; omega)
      have hNotIn : ¬ inSpan (Program.legPtrAt fData emp + LegOff.market) 32 x := fun hin => hNBslot (o := LegOff.market) (w := 32) (by decide) hin hx
      unfold pubkeyCopy at h4
      rw [bind_ok_iff] at h4; rcases h4 with ⟨v0, st0, hL0, h4⟩; rw [(rawLoadU64_ok_iff ..).mp hL0 |>.2] at h4
      rw [bind_ok_iff] at h4; rcases h4 with ⟨_, sa, hwa, h4⟩
      rw [bind_ok_iff] at h4; rcases h4 with ⟨v1, st1, hL1, h4⟩; rw [(rawLoadU64_ok_iff ..).mp hL1 |>.2] at h4
      rw [bind_ok_iff] at h4; rcases h4 with ⟨_, sb, hwb, h4⟩
      rw [bind_ok_iff] at h4; rcases h4 with ⟨v2, st2, hL2, h4⟩; rw [(rawLoadU64_ok_iff ..).mp hL2 |>.2] at h4
      rw [bind_ok_iff] at h4; rcases h4 with ⟨_, sc, hwc, h4⟩
      rw [bind_ok_iff] at h4; rcases h4 with ⟨v3, st3, hL3, hwd⟩; rw [(rawLoadU64_ok_iff ..).mp hL3 |>.2] at hwd
      rw [rawStoreU64_ok_iff] at hwa hwb hwc hwd
      have hW0 : ∀ (k : Nat) (hk : k + 8 ≤ 32) {stA stB : SvmState} (w : UInt64),
          stB = stA.writeU64 (Program.legPtrAt fData emp + LegOff.market + UInt64.ofNat k) w → stB.mem x = stA.mem x := fun k hk {stA} {stB} w he => by
        have hnwK : (Program.legPtrAt fData emp + LegOff.market + UInt64.ofNat k).toNat = (Program.legPtrAt fData emp + LegOff.market).toNat + k :=
          u64_add_ofNat_toNat_noWrap (by omega)
        rw [he]; exact mem_writeU64_outside_span _ _ x w (by rw [hnwK]; omega) fun hin => hNotIn (by
          unfold inSpan at hin ⊢; rw [hnwK] at hin; have : (8 : UInt64).toNat = 8 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega)
      have hwa0 : sa = s3.writeU64 (Program.legPtrAt fData emp + LegOff.market + UInt64.ofNat 0) v0 := by
        simpa [u64_add_0] using hwa
      rw [hW0 24 (by decide) _ hwd, hW0 16 (by decide) _ hwc, hW0 8 (by decide) _ hwb, hW0 0 (by decide) _ hwa0]
    rw [bind_ok_iff] at h; rcases h with ⟨_, s5, h5, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, s6, h6, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, s7, h7, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, s8, h8, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, s9, h9, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, s10, h10, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, s11, h11, hP'⟩
    rw [pure_ok_iff] at hP'; rcases hP' with ⟨_, rfl⟩
    exact ((((((((((hW8 (by decide) h1).trans (hW8 (by decide) h2)).trans (hW64 (by decide) h3)).trans hp4).trans
      (hW64 (by decide) h5)).trans (hW64 (by decide) h6)).trans (hW64 (by decide) h7)).trans (hW64 (by decide) h8)).trans
      (hW64 (by decide) h9)).trans (hW64 (by decide) h10)).trans (hW64 (by decide) h11)

private theorem badSlotPres_freeLegIfEmpty {mktK : Pubkey} {fData f1 f2 slotIdx : Ptr} {s0 s s' : SvmState}
    (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hF : fData = f1 ∨ fData = f2)
    (hlt : slotIdx.toNat < 8) (hNotBad : ¬ slotBad mktK fData s0 slotIdx.toNat)
    (h : Program.freeLegIfEmpty fData slotIdx s = .ok () s') : BadSlotPres mktK f1 f2 s0 s s' := by
  have hLpV := legPtrAt_spanValid hf hlt
  have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  have hNB : ∀ x, inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x → ¬ BadSlotAddr mktK f1 f2 s0 x := fun x hx => by
    rw [← hU] at hx
    rcases hF with rfl | rfl
    · exact badSlotAddr_disj_nonBad_slot hf1 hf2 h12 hlt hNotBad hx
    · exact fun hB => badSlotAddr_disj_nonBad_slot hf2 hf1 (spansDisjoint_symm h12) hlt hNotBad hx
        (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
  unfold Program.freeLegIfEmpty at h
  have h := bind_loadU8_ok h
  rcases ite_sol_cases h with hA | hNA
  · have hA := bind_loadU8_ok hA; have hA := bind_loadU64_ok hA; have hA := bind_loadU64_ok hA; have hA := bind_loadU64_ok hA
    rcases ite_sol_cases hA with hZ | hNZ
    · have hCnt : (PflOff.legStride >>> 3).toNat * 8 = 104 := by decide
      have hStr : PflOff.legStride.toNat = 104 := rfl
      have hNW1 : (Program.legPtrAt fData slotIdx + 0).toNat + (PflOff.legStride >>> 3).toNat * 8 ≤ 2 ^ 64 := by
        rw [u64_add_0, hCnt]; have := hLpV.2; omega
      have hNW2 : (0 : UInt64).toNat + (PflOff.legStride >>> 3).toNat * 8 < 2 ^ 64 := by rw [hCnt]; decide
      have hOut := zeroWordsLoop_writesWithin (Program.legPtrAt fData slotIdx) 0 (PflOff.legStride >>> 3) hNW1 hNW2 _ _ _ hZ
      exact fun x hx => hOut x (fun hin => hNB x (by
        unfold inSpan; unfold inSpanNat at hin; rw [u64_add_0, hCnt, ← hStr] at hin; exact hin) hx)
    · rw [pure_ok_iff] at hNZ; rcases hNZ with ⟨_, rfl⟩; exact BadSlotPres.refl
  · rw [pure_ok_iff] at hNA; rcases hNA with ⟨_, rfl⟩; exact BadSlotPres.refl

private theorem stackStep_of_spEq {s s' : SvmState} (h : s'.stackSp = s.stackSp) : StackStep s s' 0 := by
  unfold StackStep; rw [h]; exact ⟨Nat.le_refl _, by omega⟩

private def StackFramePres (s s' : SvmState) (n : Nat) : Prop :=
  StackStep s s' n ∧ (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧ s'.slot = s.slot

private theorem StackFramePres.refl (s : SvmState) (n : Nat) : StackFramePres s s n :=
  ⟨by unfold StackStep; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩, fun _ _ => rfl, rfl⟩

private theorem StackFramePres.mono {s s' : SvmState} {n m : Nat} (h : StackFramePres s s' n) (hle : n ≤ m) :
    StackFramePres s s' m := ⟨⟨Nat.le_trans (Nat.sub_le_sub_left hle _) h.1.1, h.1.2⟩, h.2.1, h.2.2⟩

private theorem StackFramePres.trans {s1 s2 s3 : SvmState} {n m : Nat}
    (h1 : StackFramePres s1 s2 n) (h2 : StackFramePres s2 s3 m) : StackFramePres s1 s3 (n + m) :=
  ⟨h1.1.trans h2.1, fun x hx => (h2.2.1 x (Nat.le_trans h1.1.2 hx)).trans (h1.2.1 x hx), h2.2.2.trans h1.2.2⟩

private theorem StackFramePres.hi {s s' : SvmState} {n : Nat} (h : StackFramePres s s' n)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x :=
  fun x hx => h.2.1 x (Nat.le_trans hHi hx)

private theorem sfp_mulDiv64 {a b denom q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64 a b denom s = .ok q s') : StackFramePres s s' 8 :=
  have ⟨_, _, _, hMem⟩ := Math.mulDiv64_ok_spec a b denom q s s' hSp.1 h
  have ⟨_, _, _, _, hSt, _, _, hSl⟩ := MathSpecs.mulDiv64_full_spec a b denom q s s' hSp h
  ⟨hSt, fun x hx => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr hx)), hSl⟩

private theorem sfp_mulDiv64Ceil {a b denom q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64Ceil a b denom s = .ok q s') : StackFramePres s s' 8 :=
  have ⟨_, _, _, hMem⟩ := Math.mulDiv64Ceil_ok_spec a b denom q s s' hSp.1 h
  have ⟨_, _, _, _, _, hSt, _, _, hSl⟩ := MathSpecs.mulDiv64Ceil_full_spec a b denom q s s' hSp h
  ⟨hSt, fun x hx => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr hx)), hSl⟩

private theorem sfp_mulDiv64Sat {a b denom q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.mulDiv64Sat a b denom s = .ok q s') : StackFramePres s s' 8 := by
  unfold Program.mulDiv64Sat at h
  rcases ite_sol_cases h with hSat | hMd
  · rw [pure_ok_iff] at hSat; rcases hSat with ⟨_, rfl⟩; exact StackFramePres.refl _ 8
  · exact sfp_mulDiv64 hSp hMd

private theorem sfp_mulDiv64CeilSat {a b denom q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.mulDiv64CeilSat a b denom s = .ok q s') : StackFramePres s s' 8 := by
  unfold Program.mulDiv64CeilSat at h
  rcases ite_sol_cases h with hSat | hMd
  · rw [pure_ok_iff] at hSat; rcases hSat with ⟨_, rfl⟩; exact StackFramePres.refl _ 8
  · rw [bind_ok_iff] at hMd; rcases hMd with ⟨q0, s1, h1, hP⟩
    have sf1 := sfp_mulDiv64 hSp h1
    rcases ite_sol_cases hP with hM | hR
    · rw [pure_ok_iff] at hM; rcases hM with ⟨_, rfl⟩; exact sf1
    · rcases ite_sol_cases hR with hSm | hBg <;>
      · rcases ite_sol_cases ‹_› with h0 | h1' <;>
        · rw [pure_ok_iff] at *; rcases ‹_› with ⟨_, rfl⟩; exact sf1

private theorem sfp_computeMarginWithFloor {eff mark bps fl q : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : Program.computeMarginWithFloor eff mark bps fl s = .ok q s') :
    StackFramePres s s' 16 := by
  unfold Program.computeMarginWithFloor Program.computeMarginReq at h
  rcases ite_sol_cases h with hZ | hNz
  · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact StackFramePres.refl _ 16
  · rw [bind_ok_iff] at hNz; rcases hNz with ⟨r, s1, hC, hP⟩
    rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
    rcases ite_sol_cases hC with hZ' | hNz'
    · rw [pure_ok_iff] at hZ'; rcases hZ' with ⟨_, rfl⟩; exact StackFramePres.refl _ 16
    · rw [bind_ok_iff] at hNz'; rcases hNz' with ⟨r1, s1', h1, h2⟩
      have sf1 := sfp_mulDiv64Ceil (hSp.mono (by omega)) h1
      have sf2 := sfp_mulDiv64Ceil (sf1.1.room_after (need := 8) hSp) h2
      exact sf1.trans sf2

private theorem sfp_proportionalRawRedU64 {qty rLeg rSide oiSide q : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Program.proportionalRawRedU64 qty rLeg rSide oiSide s = .ok q s') : StackFramePres s s' 8 := by
  unfold Program.proportionalRawRedU64 at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, rfl⟩; exact StackFramePres.refl _ 8
  · rcases ite_sol_cases hNz with hEq | hNe
    · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, rfl⟩; exact StackFramePres.refl _ 8
    · rw [bind_ok_iff] at hNe; rcases hNe with ⟨c, s2', hMd, hP⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
      exact sfp_mulDiv64Ceil hSp hMd

private theorem sfp_sideCapAndRedU64 {oiS rMktS rLeg qty q : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : Program.sideCapAndRedU64 oiS rMktS rLeg qty s = .ok q s') :
    StackFramePres s s' 16 := by
  unfold Program.sideCapAndRedU64 at h
  have ⟨_, h⟩ := bind_require_ok h
  dsimp only at h
  have ⟨cap, s1, sf1, h⟩ : ∃ cap s1, StackFramePres s s1 8 ∧
      (do SolanaM.require (decide (qty ≤ cap)) PErr.invalidParams
          let red0 ← Program.proportionalRawRedU64 qty rLeg rMktS oiS
          have red : UInt64 := if (qty == cap) = true then rLeg else red0
          SolanaM.require (decide (red > 0) && decide (rLeg ≥ red) && decide (rMktS ≥ red)) PErr.invalidParams
          pure red) s1 = .ok q s' := by
    by_cases hEq : (oiS == rMktS) = true
    · simp only [hEq, ↓reduceIte] at h
      rw [bind_ok_iff] at h; rcases h with ⟨cap, s1, hC, hR⟩; rw [pure_ok_iff] at hC; rcases hC with ⟨rfl, hS1Eq⟩; cases hS1Eq
      exact ⟨_, s, StackFramePres.refl _ 8, hR⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      rw [bind_ok_iff] at h; rcases h with ⟨qq, s0, hMd, h⟩
      rw [bind_ok_iff] at h; rcases h with ⟨cap, s1, hC, hR⟩; rw [pure_ok_iff] at hC; rcases hC with ⟨rfl, hS1Eq⟩; cases hS1Eq
      exact ⟨_, s0, sfp_mulDiv64 (hSp.mono (by omega)) hMd, hR⟩
  have hSp1 := sf1.1.room_after (need := 8) hSp
  have ⟨_, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨red0, s2, hPr, h⟩
  have sf2 := sfp_proportionalRawRedU64 hSp1 hPr
  have ⟨_, hP⟩ := bind_require_ok h; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
  exact sf1.trans sf2

private theorem sim_legEffectiveQty {mktK : Pubkey} {mData fData f1 f2 stackHi slotIdx : Ptr} {s0 s t : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size)
    (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size) (hF : fData = f1 ∨ fData = f2)
    (hLoM : stackHi.toNat ≤ mData.toNat) (hLoF : stackHi.toNat ≤ fData.toNat)
    (hBadHi : ∀ x, BadAddr mktK f1 f2 s0 x → stackHi.toNat ≤ x.toNat)
    (hlt : slotIdx.toNat < 8) (hNotBad : ¬ slotBad mktK fData s0 slotIdx.toNat)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 8)
    {q : UInt64} {s' : SvmState} (h : Program.legEffectiveQty mData (Program.legPtrAt fData slotIdx) s = .ok q s') :
    ∃ t', Program.legEffectiveQty mData (Program.legPtrAt fData slotIdx) t = .ok q t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackFramePres s s' 8 := by
  have hLpV := legPtrAt_spanValid hf hlt
  have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  have hNBf : ∀ x, inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx => by
    rw [← hU] at hx; rcases hF with rfl | rfl
    · exact badAddr_disj_nonBad_slot hf1 hf2 h12 hlt hNotBad hx
    · exact fun hB => badAddr_disj_nonBad_slot hf2 hf1 (spansDisjoint_symm h12) hlt hNotBad hx (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
  have hNBm : ∀ x, inSpan mData MktOff.size x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx => badAddr_disj_span hf1 hf2 hm1 hm2 hx
  have hLGe : stackHi.toNat ≤ (Program.legPtrAt fData slotIdx).toNat :=
    Nat.le_trans hLoF (legPtrAt_inSpan_pfl hf hlt ⟨Nat.le_refl _, by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩).1
  have hF1 : stackHi.toNat ≤ (Program.legPtrAt fData slotIdx + LegOff.side).toNat := by
    rw [u64_add_toNat_noWrap (by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; have : LegOff.side.toNat = 1 := rfl; omega)]; omega
  have hF8 : stackHi.toNat ≤ (Program.legPtrAt fData slotIdx + LegOff.rawBasis).toNat := by
    rw [u64_add_toNat_noWrap (by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; have : LegOff.rawBasis.toNat = 48 := rfl; omega)]; omega
  unfold Program.legEffectiveQty at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨sd, s1, hL1, h⟩
  have ⟨hL1T, hSim1⟩ := sim_loadU8 hSim hF1 (hNBf _ (hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide) ⟨Nat.le_refl _, by have := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).2.1; rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩)) hL1
  rw [bind_ok_iff] at h; rcases h with ⟨rb, s2, hL2, h⟩
  have ⟨hL2T, hSim2⟩ := sim_loadU64 hSim1 hF8 (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
    (fun x hx => hNBf x (hLpV.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) hx)) hL2
  have hS2Eq : s2 = s := ((loadU64_ok_iff ..).mp hL2).2.trans ((loadU8_ok_iff ..).mp hL1).2
  by_cases hz : (sd == SIDE_FLAT || rb == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨hq, hEq⟩
    have hSs : s' = s := hEq.trans hS2Eq; subst hSs
    refine ⟨t, bind_ok_mpr hL1T (bind_ok_mpr hL2T (by simp only [hz, ↓reduceIte]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩)), hS2Eq ▸ hSim2, StackFramePres.refl _ 8⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    have mkM : ∀ {o : UInt64}, o.toNat + 8 ≤ MktOff.size.toNat →
        stackHi.toNat ≤ (mData + o).toNat ∧ (mData + o).toNat + 8 ≤ 2 ^ 64 ∧ (∀ x, inSpan (mData + o) 8 x → ¬ BadAddr mktK f1 f2 s0 x) := fun {o} ho =>
      have hnw : (mData + o).toNat = mData.toNat + o.toNat := u64_add_toNat_noWrap (by have := hm.2; omega)
      ⟨by rw [hnw]; omega, by have := hm.2; rw [hnw]; omega, fun x hx => hNBm x (hm.inSpan_sub ho hx)⟩
    have hM := mkM (o := if sd == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) (by by_cases hl : (sd == SIDE_LONG) = true <;> simp [hl] <;> decide)
    rw [bind_ok_iff] at h; rcases h with ⟨adl, s3, hL3, hMd⟩
    have ⟨hL3T, hSim3⟩ := sim_loadU64 hSim2 hM.1 hM.2.1 hM.2.2 hL3
    have hS3Eq : s3 = s := ((loadU64_ok_iff ..).mp hL3).2.trans hS2Eq
    obtain ⟨t', hMdT, hSim'⟩ := sim_mulDiv64 hSim3 hBadHi (hS3Eq ▸ hSp) hMd
    refine ⟨t', bind_ok_mpr hL1T (bind_ok_mpr hL2T ?_), hSim', hS3Eq ▸ sfp_mulDiv64 (hS3Eq ▸ hSp) hMd⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]; exact bind_ok_mpr hL3T hMdT

private theorem stackStep_mono {s s' : SvmState} {n m : Nat} (h : StackStep s s' n) (hle : n ≤ m) :
    StackStep s s' m := ⟨Nat.le_trans (Nat.sub_le_sub_left hle _) h.1, h.2⟩

private theorem badSlotAddr_of_badAddr {mktK : Pubkey} {f1 f2 : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) {x : Ptr} (h : BadAddr mktK f1 f2 s0 x) :
    BadSlotAddr mktK f1 f2 s0 x := by
  have sub1 : ∀ {f : Ptr}, PflPtrValid f → ∀ (j : Nat), j < 8 →
      (inSpan (Program.legPtrAt f (UInt64.ofNat j) + LegOff.side) 1 x ∨
       inSpan (Program.legPtrAt f (UInt64.ofNat j) + LegOff.rawBasis) 8 x) →
      inSpan (Program.legPtrAt f (UInt64.ofNat j)) PflOff.legStride x := fun hf j hj hx => by
    have hLp := legPtrAt_spanValid hf (ofNat_lt8 hj)
    rcases hx with hS | hR
    · exact hLp.inSpan_sub (by decide) hS
    · exact hLp.inSpan_sub (by decide) hR
  rcases h with ⟨j, hj, hb, hx⟩ | ⟨j, hj, hb, hx⟩
  · exact Or.inl ⟨j, hj, hb, sub1 hf1 j hj hx⟩
  · exact Or.inr ⟨j, hj, hb, sub1 hf2 j hj hx⟩

private theorem mkD8 (mktK : Pubkey) {dData f1 f2 stackHi : Ptr} (s0 : SvmState)
    (hd : DexPtrValid dData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hd1 : spansDisjoint dData DexOff.size f1 PflOff.size) (hd2 : spansDisjoint dData DexOff.size f2 PflOff.size)
    (hLoD : stackHi.toNat ≤ dData.toNat) {o : UInt64} (ho : o.toNat + 8 ≤ DexOff.size.toNat) :
    stackHi.toNat ≤ (dData + o).toNat ∧ (dData + o).toNat + 8 ≤ 2 ^ 64 ∧
    (∀ x, inSpan (dData + o) 8 x → ¬ BadSlotAddr mktK f1 f2 s0 x) ∧
    (∀ x, inSpan (dData + o) 8 x → ¬ BadAddr mktK f1 f2 s0 x) :=
  have hnw : (dData + o).toNat = dData.toNat + o.toNat := u64_add_toNat_noWrap (by have := hd.2; omega)
  have hNBS : ∀ x, inSpan (dData + o) 8 x → ¬ BadSlotAddr mktK f1 f2 s0 x := fun x hx =>
    badSlotAddr_disj_span hf1 hf2 hd1 hd2 (hd.inSpan_sub ho hx)
  ⟨by rw [hnw]; omega, by have := hd.2; rw [hnw]; omega, hNBS, fun x hx hB => hNBS x hx (badSlotAddr_of_badAddr hf1 hf2 hB)⟩

private theorem mkM_sub (mktK : Pubkey) {mData f1 f2 stackHi : Ptr} (s0 : SvmState)
    (hm : MktPtrValid mData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hLoM : stackHi.toNat ≤ mData.toNat) {o w : UInt64} (ho : o.toNat + w.toNat ≤ MktOff.size.toNat) :
    stackHi.toNat ≤ (mData + o).toNat ∧ (mData + o).toNat + w.toNat ≤ 2 ^ 64 ∧
    (∀ x, inSpan (mData + o) w x → ¬ BadSlotAddr mktK f1 f2 s0 x) ∧
    (∀ x, inSpan (mData + o) w x → ¬ BadAddr mktK f1 f2 s0 x) :=
  have hnw : (mData + o).toNat = mData.toNat + o.toNat := u64_add_toNat_noWrap (by have := hm.2; omega)
  have hNBS : ∀ x, inSpan (mData + o) w x → ¬ BadSlotAddr mktK f1 f2 s0 x := fun x hx =>
    badSlotAddr_disj_span hf1 hf2 hm1 hm2 (hm.inSpan_sub ho hx)
  ⟨by rw [hnw]; omega, by have := hm.2; rw [hnw]; omega, hNBS, fun x hx hB => hNBS x hx (badSlotAddr_of_badAddr hf1 hf2 hB)⟩

private theorem mkM1 (mktK : Pubkey) {mData f1 f2 stackHi : Ptr} (s0 : SvmState)
    (hm : MktPtrValid mData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hLoM : stackHi.toNat ≤ mData.toNat) {o : UInt64} (ho : o.toNat + 1 ≤ MktOff.size.toNat) :
    stackHi.toNat ≤ (mData + o).toNat ∧ ¬ BadSlotAddr mktK f1 f2 s0 (mData + o) ∧ ¬ BadAddr mktK f1 f2 s0 (mData + o) := by
  have h := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := o) (w := 1) (by rw [show (1 : UInt64).toNat = 1 from rfl]; exact ho)
  have hIn : inSpan (mData + o) 1 (mData + o) := ⟨Nat.le_refl _, by rw [show (1 : UInt64).toNat = 1 from rfl]; have := h.2.1; omega⟩
  exact ⟨h.1, h.2.2.1 _ hIn, h.2.2.2 _ hIn⟩

private theorem mkF8 (mktK : Pubkey) {fData f1 f2 stackHi : Ptr} (s0 : SvmState)
    (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hF : fData = f1 ∨ fData = f2)
    (hLoF : stackHi.toNat ≤ fData.toNat) {o : UInt64} (ho : o.toNat + 8 ≤ PflOff.headerSize.toNat) :
    stackHi.toNat ≤ (fData + o).toNat ∧ (fData + o).toNat + 8 ≤ 2 ^ 64 ∧
    (∀ x, inSpan (fData + o) 8 x → ¬ BadSlotAddr mktK f1 f2 s0 x) ∧
    (∀ x, inSpan (fData + o) 8 x → ¬ BadAddr mktK f1 f2 s0 x) :=
  have hnw : (fData + o).toNat = fData.toNat + o.toNat :=
    u64_add_toNat_noWrap (by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
  have hNBS : ∀ x, inSpan (fData + o) 8 x → ¬ BadSlotAddr mktK f1 f2 s0 x := fun x hx => by
    have hSub := (pfl_hdrValid hf).inSpan_sub (off := o) (w := 8) ho hx
    rcases hF with rfl | rfl
    · exact badSlotAddr_disj_hdr hf1 hf2 h12 hSub
    · exact fun hB => badSlotAddr_disj_hdr hf2 hf1 (spansDisjoint_symm h12) hSub (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
  ⟨by rw [hnw]; omega, by rw [hnw]; have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega,
   hNBS, fun x hx hB => hNBS x hx (badSlotAddr_of_badAddr hf1 hf2 hB)⟩

private theorem mkL8 (mktK : Pubkey) {fData f1 f2 stackHi slotIdx : Ptr} (s0 : SvmState)
    (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hF : fData = f1 ∨ fData = f2)
    (hLoF : stackHi.toNat ≤ fData.toNat) (hlt : slotIdx.toNat < 8) (hNotBad : ¬ slotBad mktK fData s0 slotIdx.toNat)
    {o : UInt64} (ho : o.toNat + 8 ≤ 104) :
    stackHi.toNat ≤ (Program.legPtrAt fData slotIdx + o).toNat ∧
    (Program.legPtrAt fData slotIdx + o).toNat + 8 ≤ 2 ^ 64 ∧
    (∀ x, inSpan (Program.legPtrAt fData slotIdx + o) 8 x → ¬ BadSlotAddr mktK f1 f2 s0 x) ∧
    (∀ x, inSpan (Program.legPtrAt fData slotIdx + o) 8 x → ¬ BadAddr mktK f1 f2 s0 x) :=
  have hLpV := legPtrAt_spanValid hf hlt
  have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  have hnw : (Program.legPtrAt fData slotIdx + o).toNat = (Program.legPtrAt fData slotIdx).toNat + o.toNat :=
    u64_add_toNat_noWrap (by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega)
  have hLGe : stackHi.toNat ≤ (Program.legPtrAt fData slotIdx).toNat :=
    Nat.le_trans hLoF (legPtrAt_inSpan_pfl hf hlt ⟨Nat.le_refl _, by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩).1
  have hNBS : ∀ x, inSpan (Program.legPtrAt fData slotIdx + o) 8 x → ¬ BadSlotAddr mktK f1 f2 s0 x := fun x hx => by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub := hLpV.inSpan_sub (off := o) (w := 8) (by have : PflOff.legStride.toNat = 104 := rfl; omega) hx
    have hSub' : inSpan (Program.legPtrAt fData (UInt64.ofNat slotIdx.toNat)) PflOff.legStride x := by rwa [hU]
    rcases hF with rfl | rfl
    · exact badSlotAddr_disj_nonBad_slot hf1 hf2 h12 hlt hNotBad hSub'
    · exact fun hB => badSlotAddr_disj_nonBad_slot hf2 hf1 (spansDisjoint_symm h12) hlt hNotBad hSub'
        (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
  ⟨by rw [hnw]; omega, (hLpV.off_noWrap (off := o) (w := 8) (by have : PflOff.legStride.toNat = 104 := rfl; omega) (by decide)).2.1,
   hNBS, fun x hx hB => hNBS x hx (badSlotAddr_of_badAddr hf1 hf2 hB)⟩

private theorem mkL1 (mktK : Pubkey) {fData f1 f2 stackHi slotIdx : Ptr} (s0 : SvmState)
    (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hF : fData = f1 ∨ fData = f2)
    (hLoF : stackHi.toNat ≤ fData.toNat) (hlt : slotIdx.toNat < 8) (hNotBad : ¬ slotBad mktK fData s0 slotIdx.toNat)
    {o : UInt64} (ho : o.toNat + 1 ≤ 104) :
    stackHi.toNat ≤ (Program.legPtrAt fData slotIdx + o).toNat ∧
    ¬ BadSlotAddr mktK f1 f2 s0 (Program.legPtrAt fData slotIdx + o) ∧
    ¬ BadAddr mktK f1 f2 s0 (Program.legPtrAt fData slotIdx + o) :=
  have hLpV := legPtrAt_spanValid hf hlt
  have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  have hnw : (Program.legPtrAt fData slotIdx + o).toNat = (Program.legPtrAt fData slotIdx).toNat + o.toNat :=
    u64_add_toNat_noWrap (by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega)
  have hLGe : stackHi.toNat ≤ (Program.legPtrAt fData slotIdx).toNat :=
    Nat.le_trans hLoF (legPtrAt_inSpan_pfl hf hlt ⟨Nat.le_refl _, by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩).1
  have hIn : inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride (Program.legPtrAt fData slotIdx + o) := by
    have h1 : (1 : UInt64).toNat = 1 := rfl
    exact hLpV.inSpan_sub (off := o) (w := 1) (by have : PflOff.legStride.toNat = 104 := rfl; omega)
      ⟨Nat.le_refl _, by have := (hLpV.off_noWrap (off := o) (w := 1) (by have : PflOff.legStride.toNat = 104 := rfl; omega) (by decide)).2.1; omega⟩
  have hNBS : ¬ BadSlotAddr mktK f1 f2 s0 (Program.legPtrAt fData slotIdx + o) := by
    have hIn' : inSpan (Program.legPtrAt fData (UInt64.ofNat slotIdx.toNat)) PflOff.legStride (Program.legPtrAt fData slotIdx + o) := by rwa [hU]
    rcases hF with rfl | rfl
    · exact badSlotAddr_disj_nonBad_slot hf1 hf2 h12 hlt hNotBad hIn'
    · exact fun hB => badSlotAddr_disj_nonBad_slot hf2 hf1 (spansDisjoint_symm h12) hlt hNotBad hIn'
        (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
  ⟨by rw [hnw]; omega, hNBS, fun hB => hNBS (badSlotAddr_of_badAddr hf1 hf2 hB)⟩

private theorem sim_storeU8_bsp {mktK : Pubkey} {f1 f2 stackHi p off : Ptr} {v : UInt8} {s0 s t s' : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hNBS : ¬ BadSlotAddr mktK f1 f2 s0 (p + off))
    (h : storeU8 p off v s = .ok () s') :
    ∃ t', storeU8 p off v t = .ok () t' ∧ SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧
      StackStep s s' 0 ∧ BadSlotPres mktK f1 f2 s0 s s' :=
  have hNB : ¬ BadAddr mktK f1 f2 s0 (p + off) := fun hB => hNBS (badSlotAddr_of_badAddr hf1 hf2 hB)
  have ⟨t', hT, hSim'⟩ := sim_storeU8 hSim hNB h
  have hEq := (storeU8_ok_iff ..).mp h
  ⟨t', hT, hSim', stackStep_of_spEq (hEq ▸ rfl), badSlotPres_of_writeU8 hNBS hEq⟩

private theorem sim_storeU64_bsp {mktK : Pubkey} {f1 f2 stackHi p off v : Ptr} {s0 s t s' : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hp2 : (p + off).toNat + 8 ≤ 2 ^ 64)
    (hNBS : ∀ x, inSpan (p + off) 8 x → ¬ BadSlotAddr mktK f1 f2 s0 x)
    (h : storeU64 p off v s = .ok () s') :
    ∃ t', storeU64 p off v t = .ok () t' ∧ SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧
      StackStep s s' 0 ∧ BadSlotPres mktK f1 f2 s0 s s' :=
  have hNB : ∀ x, inSpan (p + off) 8 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx hB => hNBS x hx (badSlotAddr_of_badAddr hf1 hf2 hB)
  have ⟨t', hT, hSim'⟩ := sim_storeU64 hSim hp2 hNB h
  have hEq := (storeU64_ok_iff ..).mp h
  ⟨t', hT, hSim', stackStep_of_spEq (hEq ▸ rfl), badSlotPres_of_writeU64 hp2 hNBS hEq⟩

private theorem sim_addU64At_bsp {mktK : Pubkey} {f1 f2 stackHi p off delta : Ptr} {s0 s t s' : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hp1 : stackHi.toNat ≤ (p + off).toNat)
    (hp2 : (p + off).toNat + 8 ≤ 2 ^ 64) (hNBS : ∀ x, inSpan (p + off) 8 x → ¬ BadSlotAddr mktK f1 f2 s0 x)
    (h : Program.addU64At p off delta s = .ok () s') :
    ∃ t', Program.addU64At p off delta t = .ok () t' ∧ SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧
      StackStep s s' 0 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hNB : ∀ x, inSpan (p + off) 8 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx hB => hNBS x hx (badSlotAddr_of_badAddr hf1 hf2 hB)
  obtain ⟨t', hT, hSim'⟩ := sim_addU64At hSim hp1 hp2 hNB h
  unfold Program.addU64At at h
  rw [bind_ok_iff] at h; rcases h with ⟨cur, s1, hLd, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨nv, s2, hAdd, hSt⟩
  unfold checkedAdd64 at hAdd; have ⟨_, hP⟩ := bind_require_ok hAdd; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
  have hEq : s' = s.writeU64 (p + off) nv := by rw [(storeU64_ok_iff ..).mp hSt, ((loadU64_ok_iff ..).mp hLd).2]
  exact ⟨t', hT, hSim', stackStep_of_spEq (hEq ▸ rfl), badSlotPres_of_writeU64 hp2 hNBS hEq⟩

private theorem sim_subU64At_bsp {mktK : Pubkey} {f1 f2 stackHi p off delta : Ptr} {s0 s t s' : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hp1 : stackHi.toNat ≤ (p + off).toNat)
    (hp2 : (p + off).toNat + 8 ≤ 2 ^ 64) (hNBS : ∀ x, inSpan (p + off) 8 x → ¬ BadSlotAddr mktK f1 f2 s0 x)
    (h : Program.subU64At p off delta s = .ok () s') :
    ∃ t', Program.subU64At p off delta t = .ok () t' ∧ SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧
      StackStep s s' 0 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hNB : ∀ x, inSpan (p + off) 8 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx hB => hNBS x hx (badSlotAddr_of_badAddr hf1 hf2 hB)
  obtain ⟨t', hT, hSim'⟩ := sim_subU64At hSim hp1 hp2 hNB h
  unfold Program.subU64At at h
  rw [bind_ok_iff] at h; rcases h with ⟨cur, s1, hLd, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨nv, s2, hSub, hSt⟩
  unfold checkedSub64 at hSub; have ⟨_, hP⟩ := bind_require_ok hSub; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
  have hEq : s' = s.writeU64 (p + off) nv := by rw [(storeU64_ok_iff ..).mp hSt, ((loadU64_ok_iff ..).mp hLd).2]
  exact ⟨t', hT, hSim', stackStep_of_spEq (hEq ▸ rfl), badSlotPres_of_writeU64 hp2 hNBS hEq⟩

private theorem sim_syncLegMargins {mktK : Pubkey} {mData fData f1 f2 stackHi slotIdx curSlot : Ptr} {s0 s t : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size)
    (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size) (hF : fData = f1 ∨ fData = f2)
    (hLoM : stackHi.toNat ≤ mData.toNat) (hLoF : stackHi.toNat ≤ fData.toNat)
    (hBadHi : ∀ x, BadAddr mktK f1 f2 s0 x → stackHi.toNat ≤ x.toNat)
    (hlt : slotIdx.toNat < 8) (hNotBad : ¬ slotBad mktK fData s0 slotIdx.toNat)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 40)
    {s' : SvmState} (h : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    ∃ t', Program.syncLegMargins mData fData slotIdx curSlot t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 40 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hB := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.cachedMm) (by decide)
  have hB2 := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.cachedIm) (by decide)
  have hB3 := mkL1 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.side) (by decide)
  have hB4 := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.rawBasis) (by decide)
  have hB3' := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.lastRefreshSlot) (by decide)
  have hB4' := mkL1 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.bankruptMark) (by decide)
  have hB5' := mkL1 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.postOracle) (by decide)
  have hB6' := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.lockedMm) (by decide)
  have hF1 := mkF8 mktK s0 hf hf1 hf2 h12 hF hLoF (o := PflOff.totalMm) (by decide)
  have hF2 := mkF8 mktK s0 hf hf1 hf2 h12 hF hLoF (o := PflOff.totalIm) (by decide)
  have hF3 := mkF8 mktK s0 hf hf1 hf2 h12 hF hLoF (o := PflOff.totalLockedMm) (by decide)
  have hF4 := mkF8 mktK s0 hf hf1 hf2 h12 hF hLoF (o := PflOff.capital) (by decide)
  have hM1 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.markPrice) (w := 8) (by decide)
  have hM2 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.minMm) (w := 8) (by decide)
  have hM3 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.mmBps) (w := 8) (by decide)
  have hM4 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.imBps) (w := 8) (by decide)
  have hM5 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.lastOracleSlot) (w := 8) (by decide)
  unfold Program.syncLegMargins at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨oldMm, s1, hL1, h⟩; have ⟨hL1T, hSim1⟩ := sim_loadU64 hSim hB.1 hB.2.1 hB.2.2.2 hL1
  rw [bind_ok_iff] at h; rcases h with ⟨oldIm, s2, hL2, h⟩; have ⟨hL2T, hSim2⟩ := sim_loadU64 hSim1 hB2.1 hB2.2.1 hB2.2.2.2 hL2
  rw [bind_ok_iff] at h; rcases h with ⟨side, s3, hL3, h⟩; have ⟨hL3T, hSim3⟩ := sim_loadU8 hSim2 hB3.1 hB3.2.2 hL3
  rw [bind_ok_iff] at h; rcases h with ⟨rawB, s4, hL4, h⟩; have ⟨hL4T, hSim4⟩ := sim_loadU64 hSim3 hB4.1 hB4.2.1 hB4.2.2.2 hL4
  have hS4Eq : s4 = s := ((loadU64_ok_iff ..).mp hL4).2.trans (((loadU8_ok_iff ..).mp hL3).2.trans (((loadU64_ok_iff ..).mp hL2).2.trans ((loadU64_ok_iff ..).mp hL1).2))
  have hSp4 : StackRoom s4 40 := hS4Eq ▸ hSp
  rw [bind_ok_iff] at h; rcases h with ⟨eff, s5, hEff, h⟩
  obtain ⟨t5, hEffT, hSim5, sf5⟩ := sim_legEffectiveQty hm hf hf1 hf2 h12 hm1 hm2 hF hLoM hLoF hBadHi hlt hNotBad hSim4 (hSp4.mono (by omega)) hEff
  have hSp5 : StackRoom s5 32 := sf5.1.room_after (need := 32) hSp4
  rw [bind_ok_iff] at h; rcases h with ⟨markP, s6, hL5, h⟩; have ⟨hL5T, hSim6⟩ := sim_loadU64 hSim5 hM1.1 hM1.2.1 hM1.2.2.2 hL5
  rw [bind_ok_iff] at h; rcases h with ⟨minMm, s7, hL6, h⟩; have ⟨hL6T, hSim7⟩ := sim_loadU64 hSim6 hM2.1 hM2.2.1 hM2.2.2.2 hL6
  rw [bind_ok_iff] at h; rcases h with ⟨mmBps, s8, hL7, h⟩; have ⟨hL7T, hSim8⟩ := sim_loadU64 hSim7 hM3.1 hM3.2.1 hM3.2.2.2 hL7
  have hS8Eq : s8 = s5 := ((loadU64_ok_iff ..).mp hL7).2.trans (((loadU64_ok_iff ..).mp hL6).2.trans ((loadU64_ok_iff ..).mp hL5).2)
  have hSp8 : StackRoom s8 32 := hS8Eq ▸ hSp5
  rw [bind_ok_iff] at h; rcases h with ⟨newMm0, s9, hMm, h⟩
  obtain ⟨t9, hMmT, hSim9⟩ := sim_computeMarginWithFloor hSim8 hBadHi (hSp8.mono (by omega)) hMm
  have sf9 := sfp_computeMarginWithFloor (hSp8.mono (by omega)) hMm
  have hSp9 : StackRoom s9 16 := sf9.1.room_after (need := 16) hSp8
  rw [bind_ok_iff] at h; rcases h with ⟨imBps, s10, hL8, h⟩; have ⟨hL8T, hSim10⟩ := sim_loadU64 hSim9 hM4.1 hM4.2.1 hM4.2.2.2 hL8
  have hS10Eq : s10 = s9 := ((loadU64_ok_iff ..).mp hL8).2
  have hSp10 : StackRoom s10 16 := hS10Eq ▸ hSp9
  rw [bind_ok_iff] at h; rcases h with ⟨newIm0, s11, hIm, h⟩
  obtain ⟨t11, hImT, hSim11⟩ := sim_computeMarginWithFloor hSim10 hBadHi hSp10 hIm
  have sf11 := sfp_computeMarginWithFloor hSp10 hIm
  have sfAll : StackFramePres s s11 40 := (hS4Eq ▸ sf5).trans ((hS8Eq ▸ sf9).trans (hS10Eq ▸ sf11))
  have hBsp11 : BadSlotPres mktK f1 f2 s0 s s11 := badSlotPres_of_stackOnly hf1 hf2 (sfAll.hi hSp.2)
  rw [bind_ok_iff] at h; rcases h with ⟨totMm, s12, hL9, h⟩; have ⟨hL9T, hSim12⟩ := sim_loadU64 hSim11 hF1.1 hF1.2.1 hF1.2.2.2 hL9
  rw [bind_ok_iff] at h; rcases h with ⟨totIm, s13, hL10, h⟩; have ⟨hL10T, hSim13⟩ := sim_loadU64 hSim12 hF2.1 hF2.2.1 hF2.2.2.2 hL10
  rw [bind_ok_iff] at h; rcases h with ⟨newTotMm, s14, hCA1, h⟩
  unfold checkedAdd64 at hCA1; have ⟨hCA1c, hCA1p⟩ := bind_require_ok hCA1; rw [pure_ok_iff] at hCA1p; rcases hCA1p with ⟨rfl, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨newTotIm, s15, hCA2, h⟩
  unfold checkedAdd64 at hCA2; have ⟨hCA2c, hCA2p⟩ := bind_require_ok hCA2; rw [pure_ok_iff] at hCA2p; rcases hCA2p with ⟨rfl, rfl⟩
  have hS15Eq : s15 = s11 := ((loadU64_ok_iff ..).mp hL10).2.trans ((loadU64_ok_iff ..).mp hL9).2
  rw [bind_ok_iff] at h; rcases h with ⟨_, s16, hW1, h⟩; obtain ⟨t16, hW1T, hSim16, hSt16, hBp16⟩ := sim_storeU64_bsp hf1 hf2 hSim13 hF1.2.1 hF1.2.2.1 hW1
  rw [bind_ok_iff] at h; rcases h with ⟨_, s17, hW2, h⟩; obtain ⟨t17, hW2T, hSim17, hSt17, hBp17⟩ := sim_storeU64_bsp hf1 hf2 hSim16 hF2.2.1 hF2.2.2.1 hW2
  rw [bind_ok_iff] at h; rcases h with ⟨_, s18, hW3, h⟩; obtain ⟨t18, hW3T, hSim18, hSt18, hBp18⟩ := sim_storeU64_bsp hf1 hf2 hSim17 hB.2.1 hB.2.2.1 hW3
  rw [bind_ok_iff] at h; rcases h with ⟨_, s19, hW4, h⟩; obtain ⟨t19, hW4T, hSim19, hSt19, hBp19⟩ := sim_storeU64_bsp hf1 hf2 hSim18 hB2.2.1 hB2.2.2.1 hW4
  rw [bind_ok_iff] at h; rcases h with ⟨_, s20, hW5, h⟩; obtain ⟨t20, hW5T, hSim20, hSt20, hBp20⟩ := sim_storeU64_bsp hf1 hf2 hSim19 hB3'.2.1 hB3'.2.2.1 hW5
  rw [bind_ok_iff] at h; rcases h with ⟨_, s21, hW6, h⟩; obtain ⟨t21, hW6T, hSim21, hSt21, hBp21⟩ := sim_storeU8_bsp hf1 hf2 hSim20 hB4'.2.1 hW6
  rw [bind_ok_iff] at h; rcases h with ⟨lastOr, s22, hL11, h⟩; have ⟨hL11T, hSim22⟩ := sim_loadU64 hSim21 hM5.1 hM5.2.1 hM5.2.2.2 hL11
  rw [bind_ok_iff] at h; rcases h with ⟨_, s23, hW7, h⟩; obtain ⟨t23, hW7T, hSim23, hSt23, hBp23⟩ := sim_storeU8_bsp hf1 hf2 hSim22 hB5'.2.1 hW7
  rw [bind_ok_iff] at h; rcases h with ⟨oldLock, s24, hL12, hTail⟩; have ⟨hL12T, hSim24⟩ := sim_loadU64 hSim23 hB6'.1 hB6'.2.1 hB6'.2.2.2 hL12
  have hS24Eq : s24 = s23 := ((loadU64_ok_iff ..).mp hL12).2
  have hS22Eq : s22 = s21 := ((loadU64_ok_iff ..).mp hL11).2
  have hSt24 : StackStep s s24 40 := by
    have h0 := ((((hSt16.trans hSt17).trans hSt18).trans hSt19).trans hSt20).trans hSt21
    have h1 := (hS15Eq ▸ h0).trans (hS22Eq ▸ hSt23)
    exact hS24Eq ▸ (sfAll.1.trans h1)
  have hBp24 : BadSlotPres mktK f1 f2 s0 s s24 :=
    hS24Eq ▸ ((hS15Eq ▸ hBsp11).trans (((((((hBp16.trans hBp17).trans hBp18).trans hBp19).trans hBp20).trans hBp21).trans (hS22Eq ▸ hBp23))))
  have hCA1T : checkedAdd64 (if totMm >= oldMm then totMm - oldMm else 0) (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) t11 =
      .ok ((if totMm >= oldMm then totMm - oldMm else 0) + (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0)) t11 := by
    unfold checkedAdd64; exact bind_ok_mpr (require_unit_ok hCA1c) rfl
  have hCA2T : checkedAdd64 (if totIm >= oldIm then totIm - oldIm else 0) (if (side != SIDE_FLAT && rawB > 0) && newIm0 < minMm then minMm else newIm0) t11 =
      .ok ((if totIm >= oldIm then totIm - oldIm else 0) + (if (side != SIDE_FLAT && rawB > 0) && newIm0 < minMm then minMm else newIm0)) t11 := by
    unfold checkedAdd64; exact bind_ok_mpr (require_unit_ok hCA2c) rfl
  obtain ⟨t', hTailT, hSim', hStT, hBpT⟩ : ∃ t',
      (if oldLock > (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) then do
        storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0)
        Program.subU64At fData PflOff.totalLockedMm (oldLock - if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0)
        Program.addU64At fData PflOff.capital (oldLock - if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0)
       else if (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) > oldLock then do
        let freeCap ← loadU64 fData PflOff.capital
        if (if (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) - oldLock < freeCap then (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) - oldLock else freeCap) > 0 then do
          storeU64 fData PflOff.capital (freeCap - if (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) - oldLock < freeCap then (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) - oldLock else freeCap)
          Program.addU64At fData PflOff.totalLockedMm (if (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) - oldLock < freeCap then (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) - oldLock else freeCap)
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (oldLock + if (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) - oldLock < freeCap then (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) - oldLock else freeCap)
        else pure ()
       else pure ()) t23 = .ok () t' ∧ SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s24 s' 0 ∧ BadSlotPres mktK f1 f2 s0 s24 s' := by
    by_cases hGt : (oldLock > if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0)
    · simp only [hGt, ↓reduceIte] at hTail ⊢
      rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s25, hw8, hS⟩
      obtain ⟨t25, hw8T, hSim25, hSt25, hBp25⟩ := sim_storeU64_bsp hf1 hf2 hSim24 hB6'.2.1 hB6'.2.2.1 hw8
      rw [bind_ok_iff] at hS; rcases hS with ⟨_, s26, hSub, hAdd⟩
      obtain ⟨t26, hSubT, hSim26, hSt26, hBp26⟩ := sim_subU64At_bsp hf1 hf2 hSim25 hF3.1 hF3.2.1 hF3.2.2.1 hSub
      obtain ⟨t', hAddT, hSim', hSt', hBp'⟩ := sim_addU64At_bsp hf1 hf2 hSim26 hF4.1 hF4.2.1 hF4.2.2.1 hAdd
      exact ⟨t', bind_ok_mpr hw8T (bind_ok_mpr hSubT hAddT), hSim', (hSt25.trans hSt26).trans hSt', (hBp25.trans hBp26).trans hBp'⟩
    · simp only [hGt, ↓reduceIte] at hTail ⊢
      by_cases hLt : ((if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) > oldLock)
      · simp only [hLt, ↓reduceIte] at hTail ⊢
        rw [bind_ok_iff] at hTail; rcases hTail with ⟨freeCap, s25, hLf, hS⟩
        have ⟨hLfT, hSim25⟩ := sim_loadU64 hSim24 hF4.1 hF4.2.1 hF4.2.2.2 hLf
        have hS25Eq : s25 = s24 := ((loadU64_ok_iff ..).mp hLf).2
        by_cases hPos : ((if (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) - oldLock < freeCap then (if (side != SIDE_FLAT && rawB > 0) && newMm0 < minMm then minMm else newMm0) - oldLock else freeCap) > 0)
        · simp only [hPos, ↓reduceIte] at hS ⊢
          rw [bind_ok_iff] at hS; rcases hS with ⟨_, s26, hw8, hS⟩
          obtain ⟨t26, hw8T, hSim26, hSt26, hBp26⟩ := sim_storeU64_bsp hf1 hf2 hSim25 hF4.2.1 hF4.2.2.1 hw8
          rw [bind_ok_iff] at hS; rcases hS with ⟨_, s27, hAdd, hw9⟩
          obtain ⟨t27, hAddT, hSim27, hSt27, hBp27⟩ := sim_addU64At_bsp hf1 hf2 hSim26 hF3.1 hF3.2.1 hF3.2.2.1 hAdd
          obtain ⟨t', hw9T, hSim', hSt', hBp'⟩ := sim_storeU64_bsp hf1 hf2 hSim27 hB6'.2.1 hB6'.2.2.1 hw9
          exact ⟨t', bind_ok_mpr hLfT (by simp only [hPos, ↓reduceIte]; exact bind_ok_mpr hw8T (bind_ok_mpr hAddT hw9T)),
            hSim', hS25Eq ▸ ((hSt26.trans hSt27).trans hSt'), hS25Eq ▸ ((hBp26.trans hBp27).trans hBp')⟩
        · simp only [hPos, ↓reduceIte] at hS ⊢; rw [pure_ok_iff] at hS; rcases hS with ⟨_, rfl⟩
          exact ⟨t23, bind_ok_mpr hLfT (by simp only [hPos, ↓reduceIte]; rfl), hS25Eq ▸ hSim25, stackStep_of_spEq (hS25Eq ▸ rfl), hS25Eq ▸ BadSlotPres.refl⟩
      · simp only [hLt, ↓reduceIte] at hTail ⊢; rw [pure_ok_iff] at hTail; rcases hTail with ⟨_, rfl⟩
        exact ⟨t23, rfl, hSim24, StackStep.refl _ 0, BadSlotPres.refl⟩
  refine ⟨t', ?_, hSim', hSt24.trans hStT, hBp24.trans hBpT⟩
  refine bind_ok_mpr hL1T (bind_ok_mpr hL2T (bind_ok_mpr hL3T (bind_ok_mpr hL4T (bind_ok_mpr hEffT ?_))))
  refine bind_ok_mpr hL5T (bind_ok_mpr hL6T (bind_ok_mpr hL7T (bind_ok_mpr hMmT (bind_ok_mpr hL8T (bind_ok_mpr hImT ?_)))))
  refine bind_ok_mpr hL9T (bind_ok_mpr hL10T (bind_ok_mpr hCA1T (bind_ok_mpr hCA2T ?_)))
  exact bind_ok_mpr hW1T (bind_ok_mpr hW2T (bind_ok_mpr hW3T (bind_ok_mpr hW4T (bind_ok_mpr hW5T (bind_ok_mpr hW6T (bind_ok_mpr hL11T (bind_ok_mpr hW7T (bind_ok_mpr hL12T hTailT))))))))

private theorem sim_creditMarketFromLoser {mktK : Pubkey} {dData mData f1 f2 stackHi capDeb : Ptr} {s0 s t s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hd1 : spansDisjoint dData DexOff.size f1 PflOff.size) (hd2 : spansDisjoint dData DexOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hLoD : stackHi.toNat ≤ dData.toNat) (hLoM : stackHi.toNat ≤ mData.toNat)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t)
    (h : Program.creditMarketFromLoser dData mData capDeb s = .ok () s') :
    ∃ t', Program.creditMarketFromLoser dData mData capDeb t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 0 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hM1 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.insFronted) (w := 8) (by decide)
  have hM2 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.insurance) (w := 8) (by decide)
  have hM3 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.cumRepaid) (w := 8) (by decide)
  have hM4 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.realizedPool) (w := 8) (by decide)
  have hD1 := mkD8 mktK s0 hd hf1 hf2 hd1 hd2 hLoD (o := DexOff.totalInsurance) (by decide)
  have hD2 := mkD8 mktK s0 hd hf1 hf2 hd1 hd2 hLoD (o := DexOff.totalResidual) (by decide)
  unfold Program.creditMarketFromLoser at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨fronted, s1, hL1, h⟩
  have ⟨hL1T, hSim1⟩ := sim_loadU64 hSim hM1.1 hM1.2.1 hM1.2.2.2 hL1
  have hS1Eq : s1 = s := ((loadU64_ok_iff ..).mp hL1).2
  have finToR : ∀ {sa ta : SvmState}, SimAgree (BadAddr mktK f1 f2 s0) stackHi sa ta →
      (if capDeb - (if capDeb < fronted then capDeb else fronted) > 0 then do Program.addU64At mData MktOff.realizedPool (capDeb - (if capDeb < fronted then capDeb else fronted)); Program.addU64At dData DexOff.totalResidual (capDeb - (if capDeb < fronted then capDeb else fronted)) else pure ()) sa = .ok () s' →
      ∃ tb, (if capDeb - (if capDeb < fronted then capDeb else fronted) > 0 then do Program.addU64At mData MktOff.realizedPool (capDeb - (if capDeb < fronted then capDeb else fronted)); Program.addU64At dData DexOff.totalResidual (capDeb - (if capDeb < fronted then capDeb else fronted)) else pure ()) ta = .ok () tb ∧
        SimAgree (BadAddr mktK f1 f2 s0) stackHi s' tb ∧ StackStep sa s' 0 ∧ BadSlotPres mktK f1 f2 s0 sa s' := by
    intro sa ta hSimA hIf2
    by_cases htr : (capDeb - (if capDeb < fronted then capDeb else fronted) > 0)
    · simp only [htr, ↓reduceIte] at hIf2 ⊢
      rw [bind_ok_iff] at hIf2; rcases hIf2 with ⟨_, s3, ha4, ha5⟩
      obtain ⟨t3, ha4T, hSim3, hSt3, hBp3⟩ := sim_addU64At_bsp hf1 hf2 hSimA hM4.1 hM4.2.1 hM4.2.2.1 ha4
      obtain ⟨t', ha5T, hSim', hSt4, hBp4⟩ := sim_addU64At_bsp hf1 hf2 hSim3 hD2.1 hD2.2.1 hD2.2.2.1 ha5
      exact ⟨t', bind_ok_mpr ha4T ha5T, hSim', hSt3.trans hSt4, hBp3.trans hBp4⟩
    · simp only [htr, ↓reduceIte] at hIf2 ⊢; rw [pure_ok_iff] at hIf2; rcases hIf2 with ⟨_, rfl⟩
      exact ⟨ta, rfl, hSimA, StackStep.refl _ 0, BadSlotPres.refl⟩
  by_cases hp : ((if capDeb < fronted then capDeb else fronted) > 0)
  · simp only [hp, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨_, sa1, ha1, h⟩; obtain ⟨ta1, ha1T, hSimA1, hSt1, hBp1⟩ := sim_subU64At_bsp hf1 hf2 hSim1 hM1.1 hM1.2.1 hM1.2.2.1 ha1
    rw [bind_ok_iff] at h; rcases h with ⟨_, sa2, ha2, h⟩; obtain ⟨ta2, ha2T, hSimA2, hSt2, hBp2⟩ := sim_addU64At_bsp hf1 hf2 hSimA1 hM2.1 hM2.2.1 hM2.2.2.1 ha2
    rw [bind_ok_iff] at h; rcases h with ⟨_, sa3, ha3, h⟩; obtain ⟨ta3, ha3T, hSimA3, hSt3, hBp3⟩ := sim_addU64At_bsp hf1 hf2 hSimA2 hD1.1 hD1.2.1 hD1.2.2.1 ha3
    rw [bind_ok_iff] at h; rcases h with ⟨cr, sa4, hlcr, h⟩; have ⟨hlcrT, hSimA4⟩ := sim_loadU64 hSimA3 hM3.1 hM3.2.1 hM3.2.2.2 hlcr
    have hS4Eq : sa4 = sa3 := ((loadU64_ok_iff ..).mp hlcr).2
    rw [bind_ok_iff] at h; rcases h with ⟨_, sa5, hwcr, hIf2⟩
    obtain ⟨ta5, hwcrT, hSimA5, hSt4, hBp4⟩ := sim_storeU64_bsp hf1 hf2 hSimA4 hM3.2.1 hM3.2.2.1 hwcr
    obtain ⟨t', hIf2T, hSim', hSt5, hBp5⟩ := finToR hSimA5 hIf2
    refine ⟨t', bind_ok_mpr hL1T ?_, hSim', hS1Eq ▸ ((((hSt1.trans hSt2).trans hSt3).trans (hS4Eq ▸ hSt4)).trans hSt5), hS1Eq ▸ ((((hBp1.trans hBp2).trans hBp3).trans (hS4Eq ▸ hBp4)).trans hBp5)⟩
    simp only [hp, ↓reduceIte]; exact bind_ok_mpr ha1T (bind_ok_mpr ha2T (bind_ok_mpr ha3T (bind_ok_mpr hlcrT (bind_ok_mpr hwcrT hIf2T))))
  · simp only [hp, ↓reduceIte] at h ⊢
    obtain ⟨t', hIf2T, hSim', hSt5, hBp5⟩ := finToR hSim1 h
    refine ⟨t', bind_ok_mpr hL1T ?_, hSim', hS1Eq ▸ hSt5, hS1Eq ▸ hBp5⟩
    simp only [hp, ↓reduceIte]; exact hIf2T

private theorem sim_realizeFrontedPnl {mktK : Pubkey} {dData mData fData f1 f2 stackHi posPnl rPool totPnl availIns q : Ptr}
    {s0 s t s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hd1 : spansDisjoint dData DexOff.size f1 PflOff.size) (hd2 : spansDisjoint dData DexOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hF : fData = f1 ∨ fData = f2) (hLoD : stackHi.toNat ≤ dData.toNat) (hLoM : stackHi.toNat ≤ mData.toNat)
    (hLoF : stackHi.toNat ≤ fData.toNat) (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t)
    (h : Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns s = .ok q s') :
    ∃ t', Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns t = .ok q t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 0 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hM1 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.realizedPool) (w := 8) (by decide)
  have hM2 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.insurance) (w := 8) (by decide)
  have hM3 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.insFronted) (w := 8) (by decide)
  have hM4 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.cumFronted) (w := 8) (by decide)
  have hM5 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.totalPosPnl) (w := 8) (by decide)
  have hD1 := mkD8 mktK s0 hd hf1 hf2 hd1 hd2 hLoD (o := DexOff.totalResidual) (by decide)
  have hD2 := mkD8 mktK s0 hd hf1 hf2 hd1 hd2 hLoD (o := DexOff.totalInsurance) (by decide)
  have hD3 := mkD8 mktK s0 hd hf1 hf2 hd1 hd2 hLoD (o := DexOff.totalCapital) (by decide)
  have hF1 := mkF8 mktK s0 hf hf1 hf2 h12 hF hLoF (o := PflOff.capital) (by decide)
  unfold Program.realizeFrontedPnl at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨totAvail, s1, hCA, h⟩
  unfold checkedAdd64 at hCA; have ⟨hCAc, hCAp⟩ := bind_require_ok hCA; rw [pure_ok_iff] at hCAp; rcases hCAp with ⟨rfl, rfl⟩
  have hCAT : checkedAdd64 rPool availIns t = .ok (rPool + availIns) t := by unfold checkedAdd64; exact bind_ok_mpr (require_unit_ok hCAc) rfl
  by_cases hc : (rPool + availIns >= totPnl && posPnl <= totPnl) = true
  · simp only [hc, ↓reduceIte] at h ⊢
    have finTail : ∀ {sa ta : SvmState}, SimAgree (BadAddr mktK f1 f2 s0) stackHi sa ta →
        (do
          Program.addU64At fData PflOff.capital posPnl
          Program.addU64At dData DexOff.totalCapital posPnl
          Program.subU64At mData MktOff.totalPosPnl posPnl
          return (0 : UInt64)) sa = .ok q s' →
        ∃ tb, (do
          Program.addU64At fData PflOff.capital posPnl
          Program.addU64At dData DexOff.totalCapital posPnl
          Program.subU64At mData MktOff.totalPosPnl posPnl
          return (0 : UInt64)) ta = .ok q tb ∧
          SimAgree (BadAddr mktK f1 f2 s0) stackHi s' tb ∧ StackStep sa s' 0 ∧ BadSlotPres mktK f1 f2 s0 sa s' := by
      intro sa ta hSimA hT
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa1, hA1, hT⟩; obtain ⟨ta1, hA1T, hSimA1, hSt1, hBp1⟩ := sim_addU64At_bsp hf1 hf2 hSimA hF1.1 hF1.2.1 hF1.2.2.1 hA1
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa2, hA2, hT⟩; obtain ⟨ta2, hA2T, hSimA2, hSt2, hBp2⟩ := sim_addU64At_bsp hf1 hf2 hSimA1 hD3.1 hD3.2.1 hD3.2.2.1 hA2
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa3, hA3, hP⟩; obtain ⟨tb, hA3T, hSimB, hSt3, hBp3⟩ := sim_subU64At_bsp hf1 hf2 hSimA2 hM5.1 hM5.2.1 hM5.2.2.1 hA3
      rw [pure_ok_iff] at hP; rcases hP with ⟨hq, rfl⟩
      have hSt := (hSt1.trans hSt2).trans hSt3; have hBp := (hBp1.trans hBp2).trans hBp3
      exact ⟨tb, bind_ok_mpr hA1T (bind_ok_mpr hA2T (bind_ok_mpr hA3T ((pure_ok_iff ..).mpr ⟨hq, rfl⟩))), hSimB, hSt, hBp⟩
    have doIns : ∀ {sa ta : SvmState}, SimAgree (BadAddr mktK f1 f2 s0) stackHi sa ta →
        (if posPnl - (if posPnl < rPool then posPnl else rPool) > 0 then do
            Program.subU64At mData MktOff.insurance (posPnl - (if posPnl < rPool then posPnl else rPool))
            Program.subU64At dData DexOff.totalInsurance (posPnl - (if posPnl < rPool then posPnl else rPool))
            Program.addU64At mData MktOff.insFronted (posPnl - (if posPnl < rPool then posPnl else rPool))
            storeU64 mData MktOff.cumFronted ((← loadU64 mData MktOff.cumFronted) + (posPnl - (if posPnl < rPool then posPnl else rPool)))
            Program.addU64At fData PflOff.capital posPnl
            Program.addU64At dData DexOff.totalCapital posPnl
            Program.subU64At mData MktOff.totalPosPnl posPnl
            return (0 : UInt64)
          else do
            Program.addU64At fData PflOff.capital posPnl
            Program.addU64At dData DexOff.totalCapital posPnl
            Program.subU64At mData MktOff.totalPosPnl posPnl
            return (0 : UInt64)) sa = .ok q s' →
        ∃ tb, (if posPnl - (if posPnl < rPool then posPnl else rPool) > 0 then do
            Program.subU64At mData MktOff.insurance (posPnl - (if posPnl < rPool then posPnl else rPool))
            Program.subU64At dData DexOff.totalInsurance (posPnl - (if posPnl < rPool then posPnl else rPool))
            Program.addU64At mData MktOff.insFronted (posPnl - (if posPnl < rPool then posPnl else rPool))
            storeU64 mData MktOff.cumFronted ((← loadU64 mData MktOff.cumFronted) + (posPnl - (if posPnl < rPool then posPnl else rPool)))
            Program.addU64At fData PflOff.capital posPnl
            Program.addU64At dData DexOff.totalCapital posPnl
            Program.subU64At mData MktOff.totalPosPnl posPnl
            return (0 : UInt64)
          else do
            Program.addU64At fData PflOff.capital posPnl
            Program.addU64At dData DexOff.totalCapital posPnl
            Program.subU64At mData MktOff.totalPosPnl posPnl
            return (0 : UInt64)) ta = .ok q tb ∧
          SimAgree (BadAddr mktK f1 f2 s0) stackHi s' tb ∧ StackStep sa s' 0 ∧ BadSlotPres mktK f1 f2 s0 sa s' := by
      intro sa ta hSimA hI; by_cases hi : (posPnl - (if posPnl < rPool then posPnl else rPool) > 0)
      · simp only [hi, ↓reduceIte] at hI ⊢
        rw [bind_ok_iff] at hI; rcases hI with ⟨_, sa1, ha1, hI⟩; obtain ⟨ta1, ha1T, hSimA1, hSt1, hBp1⟩ := sim_subU64At_bsp hf1 hf2 hSimA hM2.1 hM2.2.1 hM2.2.2.1 ha1
        rw [bind_ok_iff] at hI; rcases hI with ⟨_, sa2, ha2, hI⟩; obtain ⟨ta2, ha2T, hSimA2, hSt2, hBp2⟩ := sim_subU64At_bsp hf1 hf2 hSimA1 hD2.1 hD2.2.1 hD2.2.2.1 ha2
        rw [bind_ok_iff] at hI; rcases hI with ⟨_, sa3, ha3, hI⟩; obtain ⟨ta3, ha3T, hSimA3, hSt3, hBp3⟩ := sim_addU64At_bsp hf1 hf2 hSimA2 hM3.1 hM3.2.1 hM3.2.2.1 ha3
        rw [bind_ok_iff] at hI; rcases hI with ⟨cf, sa4, hlcf, hI⟩; have ⟨hlcfT, hSimA4⟩ := sim_loadU64 hSimA3 hM4.1 hM4.2.1 hM4.2.2.2 hlcf
        have hS4Eq : sa4 = sa3 := ((loadU64_ok_iff ..).mp hlcf).2
        rw [bind_ok_iff] at hI; rcases hI with ⟨_, sa5, hwcf, hRest⟩
        obtain ⟨ta5, hwcfT, hSimA5, hSt4, hBp4⟩ := sim_storeU64_bsp hf1 hf2 hSimA4 hM4.2.1 hM4.2.2.1 hwcf
        obtain ⟨tb, hRestT, hSimB, hSt5, hBp5⟩ := finTail hSimA5 hRest
        have hStA : StackStep sa s' 0 := (((hSt1.trans hSt2).trans hSt3).trans (hS4Eq ▸ hSt4)).trans hSt5
        have hBpA : BadSlotPres mktK f1 f2 s0 sa s' := (((hBp1.trans hBp2).trans hBp3).trans (hS4Eq ▸ hBp4)).trans hBp5
        exact ⟨tb, bind_ok_mpr ha1T (bind_ok_mpr ha2T (bind_ok_mpr ha3T (bind_ok_mpr hlcfT (bind_ok_mpr hwcfT hRestT)))), hSimB, hStA, hBpA⟩
      · simp only [hi, ↓reduceIte] at hI ⊢; exact finTail hSimA hI
    by_cases hr : ((if posPnl < rPool then posPnl else rPool) > 0)
    · simp only [hr, ↓reduceIte] at h
      rw [bind_ok_iff] at h; rcases h with ⟨_, sa1, ha1, h⟩; obtain ⟨ta1, ha1T, hSimA1, hSt1, hBp1⟩ := sim_subU64At_bsp hf1 hf2 hSim hM1.1 hM1.2.1 hM1.2.2.1 ha1
      rw [bind_ok_iff] at h; rcases h with ⟨_, sa2, ha2, hI⟩; obtain ⟨ta2, ha2T, hSimA2, hSt2, hBp2⟩ := sim_subU64At_bsp hf1 hf2 hSimA1 hD1.1 hD1.2.1 hD1.2.2.1 ha2
      obtain ⟨t', hIT, hSim', hSt3, hBp3⟩ := doIns hSimA2 hI
      exact ⟨t', bind_ok_mpr hCAT (by simp only [hc, ↓reduceIte, hr]; exact bind_ok_mpr ha1T (bind_ok_mpr ha2T hIT)),
        hSim', (hSt1.trans hSt2).trans hSt3, (hBp1.trans hBp2).trans hBp3⟩
    · simp only [hr, ↓reduceIte] at h
      obtain ⟨t', hIT, hSim', hSt3, hBp3⟩ := doIns hSim h
      exact ⟨t', bind_ok_mpr hCAT (by simp only [hc, ↓reduceIte, hr]; exact hIT), hSim', hSt3, hBp3⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [pure_ok_iff] at h; rcases h with ⟨hq, rfl⟩
    exact ⟨t, bind_ok_mpr hCAT (by simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩), hSim, StackStep.refl _ 0, BadSlotPres.refl⟩

private theorem sim_realizeWinnerPnl {mktK : Pubkey} {dData mData fData f1 f2 stackHi posPnl q : Ptr}
    {s0 s t s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hd1 : spansDisjoint dData DexOff.size f1 PflOff.size) (hd2 : spansDisjoint dData DexOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hF : fData = f1 ∨ fData = f2) (hLoD : stackHi.toNat ≤ dData.toNat) (hLoM : stackHi.toNat ≤ mData.toNat)
    (hLoF : stackHi.toNat ≤ fData.toNat) (hBadHi : ∀ x, BadAddr mktK f1 f2 s0 x → stackHi.toNat ≤ x.toNat)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 8)
    (h : Program.realizeWinnerPnl dData mData fData posPnl s = .ok q s') :
    ∃ t', Program.realizeWinnerPnl dData mData fData posPnl t = .ok q t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 8 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hM1 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.realizedPool) (w := 8) (by decide)
  have hM2 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.totalPosPnl) (w := 8) (by decide)
  have hM3 := mkM1 mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.status) (by decide)
  have hM4 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.maxFrontBps) (w := 2) (by decide)
  have hM5 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.insurance) (w := 8) (by decide)
  have hM6 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.insFronted) (w := 8) (by decide)
  have hD1 := mkD8 mktK s0 hd hf1 hf2 hd1 hd2 hLoD (o := DexOff.totalResidual) (by decide)
  have hD2 := mkD8 mktK s0 hd hf1 hf2 hd1 hd2 hLoD (o := DexOff.totalCapital) (by decide)
  have hF1 := mkF8 mktK s0 hf hf1 hf2 h12 hF hLoF (o := PflOff.capital) (by decide)
  unfold Program.realizeWinnerPnl at h ⊢
  by_cases hz : (posPnl == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h ⊢; rcases h with ⟨hq, rfl⟩
    exact ⟨t, ⟨hq, rfl⟩, hSim, StackStep.refl _ 8, BadSlotPres.refl⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨rPool, s1, hL1, h⟩; have ⟨hL1T, hSim1⟩ := sim_loadU64 hSim hM1.1 hM1.2.1 hM1.2.2.2 hL1
    rw [bind_ok_iff] at h; rcases h with ⟨totPnl, s2, hL2, h⟩; have ⟨hL2T, hSim2⟩ := sim_loadU64 hSim1 hM2.1 hM2.2.1 hM2.2.2.2 hL2
    rw [bind_ok_iff] at h; rcases h with ⟨st, s3, hL3, h⟩; have ⟨hL3T, hSim3⟩ := sim_loadU8 hSim2 hM3.1 hM3.2.2 hL3
    have hS3Eq : s3 = s := ((loadU8_ok_iff ..).mp hL3).2.trans (((loadU64_ok_iff ..).mp hL2).2.trans ((loadU64_ok_iff ..).mp hL1).2)
    by_cases hst : (st != STATUS_ACTIVE) = true
    · simp only [hst, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨hq, hEq⟩
      have hSs : s' = s := hEq.trans hS3Eq; subst hSs
      exact ⟨t, bind_ok_mpr hL1T (bind_ok_mpr hL2T (bind_ok_mpr hL3T (by simp only [hst, ↓reduceIte]; exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩))),
        hS3Eq ▸ hSim3, StackStep.refl _ 8, BadSlotPres.refl⟩
    · simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hrp : (rPool >= totPnl && totPnl > 0) = true
      · simp only [hrp, ↓reduceIte] at h
        rw [bind_ok_iff] at h; rcases h with ⟨_, s4, ha1, h⟩; obtain ⟨t4, ha1T, hSim4, hSt4, hBp4⟩ := sim_subU64At_bsp hf1 hf2 hSim3 hM1.1 hM1.2.1 hM1.2.2.1 ha1
        rw [bind_ok_iff] at h; rcases h with ⟨_, s5, ha2, h⟩; obtain ⟨t5, ha2T, hSim5, hSt5, hBp5⟩ := sim_subU64At_bsp hf1 hf2 hSim4 hD1.1 hD1.2.1 hD1.2.2.1 ha2
        rw [bind_ok_iff] at h; rcases h with ⟨_, s6, ha3, h⟩; obtain ⟨t6, ha3T, hSim6, hSt6, hBp6⟩ := sim_addU64At_bsp hf1 hf2 hSim5 hF1.1 hF1.2.1 hF1.2.2.1 ha3
        rw [bind_ok_iff] at h; rcases h with ⟨_, s7, ha4, h⟩; obtain ⟨t7, ha4T, hSim7, hSt7, hBp7⟩ := sim_addU64At_bsp hf1 hf2 hSim6 hD2.1 hD2.2.1 hD2.2.2.1 ha4
        rw [bind_ok_iff] at h; rcases h with ⟨_, s8, ha5, hP⟩; obtain ⟨t8, ha5T, hSim8, hSt8, hBp8⟩ := sim_subU64At_bsp hf1 hf2 hSim7 hM2.1 hM2.2.1 hM2.2.2.1 ha5
        rw [pure_ok_iff] at hP; rcases hP with ⟨hq, rfl⟩
        refine ⟨t8, ?_, hSim8, stackStep_mono (hS3Eq ▸ ((((hSt4.trans hSt5).trans hSt6).trans hSt7).trans hSt8)) (by omega),
          hS3Eq ▸ ((((hBp4.trans hBp5).trans hBp6).trans hBp7).trans hBp8)⟩
        refine bind_ok_mpr hL1T (bind_ok_mpr hL2T (bind_ok_mpr hL3T ?_))
        simp only [hst, Bool.false_eq_true, ↓reduceIte, hrp]
        exact bind_ok_mpr ha1T (bind_ok_mpr ha2T (bind_ok_mpr ha3T (bind_ok_mpr ha4T (bind_ok_mpr ha5T ((pure_ok_iff ..).mpr ⟨hq, rfl⟩)))))
      · simp only [hrp, Bool.false_eq_true, ↓reduceIte] at h
        rw [bind_ok_iff] at h; rcases h with ⟨maxFrontBps, s4, hL4, h⟩
        have ⟨hL4T, hSim4⟩ := sim_loadU16 hSim3 hM4.1 hM4.2.1 hM4.2.2.2 hL4
        have hS4Eq : s4 = s := (by unfold loadU16 rawLoadU16 at hL4; cases hL4; rfl : s4 = s3).trans hS3Eq
        by_cases hmfb : (maxFrontBps > 0 && totPnl > 0) = true
        · simp only [hmfb, ↓reduceIte] at h
          rw [bind_ok_iff] at h; rcases h with ⟨ins, s5, hL5, h⟩; have ⟨hL5T, hSim5⟩ := sim_loadU64 hSim4 hM5.1 hM5.2.1 hM5.2.2.2 hL5
          rw [bind_ok_iff] at h; rcases h with ⟨fronted, s6, hL6, h⟩; have ⟨hL6T, hSim6⟩ := sim_loadU64 hSim5 hM6.1 hM6.2.1 hM6.2.2.2 hL6
          rw [bind_ok_iff] at h; rcases h with ⟨nav, s7, hCA, h⟩
          unfold checkedAdd64 at hCA; have ⟨hCAc, hCAp⟩ := bind_require_ok hCA; rw [pure_ok_iff] at hCAp; rcases hCAp with ⟨hNav, hS7⟩; rw [hNav, hS7] at h
          have hCAT : checkedAdd64 ins fronted t = .ok (ins + fronted) t := by unfold checkedAdd64; exact bind_ok_mpr (require_unit_ok hCAc) rfl
          have hS6Eq : s6 = s := ((loadU64_ok_iff ..).mp hL6).2.trans (((loadU64_ok_iff ..).mp hL5).2.trans hS4Eq)
          have hSp6 : StackRoom s6 8 := hS6Eq ▸ hSp
          by_cases hden : (maxFrontBps.toUInt64 == BPS_DEN) = true
          · simp only [hden, ↓reduceIte] at h ⊢
            obtain ⟨t', hRlT, hSim', hSt', hBp'⟩ := sim_realizeFrontedPnl hd hm hf hf1 hf2 h12 hd1 hd2 hm1 hm2 hF hLoD hLoM hLoF hSim6 h
            refine ⟨t', ?_, hSim', stackStep_mono (hS6Eq ▸ hSt') (by omega), hS6Eq ▸ hBp'⟩
            refine bind_ok_mpr hL1T (bind_ok_mpr hL2T (bind_ok_mpr hL3T ?_))
            simp only [hst, Bool.false_eq_true, ↓reduceIte, hrp]
            refine bind_ok_mpr hL4T ?_; simp only [hmfb, ↓reduceIte]
            exact bind_ok_mpr hL5T (bind_ok_mpr hL6T (bind_ok_mpr hCAT (by simp only [hden, ↓reduceIte]; exact hRlT)))
          · simp only [hden, Bool.false_eq_true, ↓reduceIte] at h ⊢
            rw [bind_ok_iff] at h; rcases h with ⟨capIns, s8, hMd, hRl⟩
            obtain ⟨t8, hMdT, hSim8⟩ := sim_mulDiv64 hSim6 hBadHi hSp6 hMd
            have sf8 := sfp_mulDiv64 hSp6 hMd
            obtain ⟨t', hRlT, hSim', hSt', hBp'⟩ := sim_realizeFrontedPnl hd hm hf hf1 hf2 h12 hd1 hd2 hm1 hm2 hF hLoD hLoM hLoF hSim8 hRl
            refine ⟨t', ?_, hSim', stackStep_mono (hS6Eq ▸ (sf8.1.trans hSt')) (by omega), (hS6Eq ▸ badSlotPres_of_stackOnly hf1 hf2 (sf8.hi hSp6.2)).trans hBp'⟩
            refine bind_ok_mpr hL1T (bind_ok_mpr hL2T (bind_ok_mpr hL3T ?_))
            simp only [hst, Bool.false_eq_true, ↓reduceIte, hrp]
            refine bind_ok_mpr hL4T ?_; simp only [hmfb, ↓reduceIte]
            exact bind_ok_mpr hL5T (bind_ok_mpr hL6T (bind_ok_mpr hCAT (by simp only [hden, Bool.false_eq_true, ↓reduceIte]; exact bind_ok_mpr hMdT hRlT)))
        · simp only [hmfb, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨hq, hEq⟩
          have hSs : s' = s := hEq.trans hS4Eq; subst hSs
          refine ⟨t, ?_, hS4Eq ▸ hSim4, StackStep.refl _ 8, BadSlotPres.refl⟩
          refine bind_ok_mpr hL1T (bind_ok_mpr hL2T (bind_ok_mpr hL3T ?_))
          simp only [hst, Bool.false_eq_true, ↓reduceIte, hrp]
          refine bind_ok_mpr hL4T ?_; simp only [hmfb, Bool.false_eq_true, ↓reduceIte]
          exact (pure_ok_iff ..).mpr ⟨hq, rfl⟩

private theorem sim_creditSatGain {mktK : Pubkey} {mData f1 f2 stackHi posPnl rawGain q : Ptr} {s0 s t s' : SvmState}
    (hm : MktPtrValid mData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hLoM : stackHi.toNat ≤ mData.toNat) (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t)
    (h : Program.creditSatGain mData posPnl rawGain s = .ok q s') :
    ∃ t', Program.creditSatGain mData posPnl rawGain t = .ok q t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 0 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hM := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.totalPosPnl) (w := 8) (by decide)
  unfold Program.creditSatGain at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨curTotPnl, s1, hL, h⟩
  have ⟨hLT, hSim1⟩ := sim_loadU64 hSim hM.1 hM.2.1 hM.2.2.2 hL
  have hS1Eq : s1 = s := ((loadU64_ok_iff ..).mp hL).2
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, hw, hP⟩
  rw [pure_ok_iff] at hP; rcases hP with ⟨hq, rfl⟩
  obtain ⟨t', hwT, hSim', hSt, hBp⟩ := sim_storeU64_bsp hf1 hf2 hSim1 hM.2.1 hM.2.2.1 hw
  exact ⟨t', bind_ok_mpr hLT (bind_ok_mpr hwT ((pure_ok_iff ..).mpr ⟨hq, rfl⟩)), hSim', hS1Eq ▸ hSt, hS1Eq ▸ hBp⟩

private theorem sim_settleFirewallLoss_noBk {mktK : Pubkey} {dData mData fData f1 f2 stackHi slotIdx posPnl loss q1 q2 : Ptr}
    {s0 s t s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hd1 : spansDisjoint dData DexOff.size f1 PflOff.size) (hd2 : spansDisjoint dData DexOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hF : fData = f1 ∨ fData = f2) (hLoD : stackHi.toNat ≤ dData.toNat) (hLoM : stackHi.toNat ≤ mData.toNat)
    (hLoF : stackHi.toNat ≤ fData.toNat) (hlt : slotIdx.toNat < 8) (hNotBad : ¬ slotBad mktK fData s0 slotIdx.toNat)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t)
    (h : Program.settleFirewallLoss dData mData fData (Program.legPtrAt fData slotIdx) posPnl loss false s = .ok (q1, q2) s') :
    q2 = 0 ∧ ∃ t', Program.settleFirewallLoss dData mData fData (Program.legPtrAt fData slotIdx) posPnl loss false t = .ok (q1, q2) t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 0 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hM := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.totalPosPnl) (w := 8) (by decide)
  have hD := mkD8 mktK s0 hd hf1 hf2 hd1 hd2 hLoD (o := DexOff.totalCapital) (by decide)
  have hF1 := mkF8 mktK s0 hf hf1 hf2 h12 hF hLoF (o := PflOff.capital) (by decide)
  have hF2 := mkF8 mktK s0 hf hf1 hf2 h12 hF hLoF (o := PflOff.totalLockedMm) (by decide)
  have hL := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.lockedMm) (by decide)
  unfold Program.settleFirewallLoss at h ⊢
  have finRest : ∀ {sa ta : SvmState}, SimAgree (BadAddr mktK f1 f2 s0) stackHi sa ta →
      (do
        let freeCap ← loadU64 fData PflOff.capital
        let freeDeb := if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap
        if freeDeb > 0 then storeU64 fData PflOff.capital (freeCap - freeDeb)
        let rem2 := (loss - (if loss < posPnl then loss else posPnl)) - freeDeb
        let legLock ← loadU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm
        let lockDeb := if rem2 < legLock then rem2 else legLock
        if lockDeb > 0 then
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - lockDeb)
          Program.subU64At fData PflOff.totalLockedMm lockDeb
        let sf ← Program.writeOffShortfall dData mData (rem2 - lockDeb) false
        let capDeb := freeDeb + lockDeb
        if capDeb > 0 then
          Program.subU64At dData DexOff.totalCapital capDeb
          Program.creditMarketFromLoser dData mData capDeb
        return (posPnl - (if loss < posPnl then loss else posPnl), sf)) sa = .ok (q1, q2) s' →
      q2 = 0 ∧ ∃ tb, (do
        let freeCap ← loadU64 fData PflOff.capital
        let freeDeb := if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap
        if freeDeb > 0 then storeU64 fData PflOff.capital (freeCap - freeDeb)
        let rem2 := (loss - (if loss < posPnl then loss else posPnl)) - freeDeb
        let legLock ← loadU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm
        let lockDeb := if rem2 < legLock then rem2 else legLock
        if lockDeb > 0 then
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - lockDeb)
          Program.subU64At fData PflOff.totalLockedMm lockDeb
        let sf ← Program.writeOffShortfall dData mData (rem2 - lockDeb) false
        let capDeb := freeDeb + lockDeb
        if capDeb > 0 then
          Program.subU64At dData DexOff.totalCapital capDeb
          Program.creditMarketFromLoser dData mData capDeb
        return (posPnl - (if loss < posPnl then loss else posPnl), sf)) ta = .ok (q1, q2) tb ∧ SimAgree (BadAddr mktK f1 f2 s0) stackHi s' tb ∧ StackStep sa s' 0 ∧ BadSlotPres mktK f1 f2 s0 sa s' := by
    intro sa ta hSimA hA
    rw [bind_ok_iff] at hA; rcases hA with ⟨freeCap, s2, hLf, hA⟩; have ⟨hLfT, hSim2⟩ := sim_loadU64 hSimA hF1.1 hF1.2.1 hF1.2.2.2 hLf
    have hS2Eq : s2 = sa := ((loadU64_ok_iff ..).mp hLf).2
    have finLock : ∀ {sb tb : SvmState}, SimAgree (BadAddr mktK f1 f2 s0) stackHi sb tb →
        (do
          let legLock ← loadU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm
          let lockDeb := if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock
          if lockDeb > 0 then
            storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - lockDeb)
            Program.subU64At fData PflOff.totalLockedMm lockDeb
          let sf ← Program.writeOffShortfall dData mData (((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) - lockDeb) false
          let capDeb := (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap) + lockDeb
          if capDeb > 0 then
            Program.subU64At dData DexOff.totalCapital capDeb
            Program.creditMarketFromLoser dData mData capDeb
          return (posPnl - (if loss < posPnl then loss else posPnl), sf)) sb = .ok (q1, q2) s' →
        q2 = 0 ∧ ∃ tb', (do
          let legLock ← loadU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm
          let lockDeb := if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock
          if lockDeb > 0 then
            storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - lockDeb)
            Program.subU64At fData PflOff.totalLockedMm lockDeb
          let sf ← Program.writeOffShortfall dData mData (((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) - lockDeb) false
          let capDeb := (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap) + lockDeb
          if capDeb > 0 then
            Program.subU64At dData DexOff.totalCapital capDeb
            Program.creditMarketFromLoser dData mData capDeb
          return (posPnl - (if loss < posPnl then loss else posPnl), sf)) tb = .ok (q1, q2) tb' ∧ SimAgree (BadAddr mktK f1 f2 s0) stackHi s' tb' ∧ StackStep sb s' 0 ∧ BadSlotPres mktK f1 f2 s0 sb s' := by
      intro sb tb hSimB hB
      rw [bind_ok_iff] at hB; rcases hB with ⟨legLock, s4, hLl, hB⟩; have ⟨hLlT, hSim4⟩ := sim_loadU64 hSimB hL.1 hL.2.1 hL.2.2.2 hLl
      have hS4Eq : s4 = sb := ((loadU64_ok_iff ..).mp hLl).2
      have finCap : ∀ {sc tc : SvmState}, SimAgree (BadAddr mktK f1 f2 s0) stackHi sc tc →
          (do
            let sf ← Program.writeOffShortfall dData mData (((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) - (if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock)) false
            if (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap) + (if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock) > 0 then
              Program.subU64At dData DexOff.totalCapital ((if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap) + (if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock))
              Program.creditMarketFromLoser dData mData ((if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap) + (if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock))
            return (posPnl - (if loss < posPnl then loss else posPnl), sf)) sc = .ok (q1, q2) s' →
          q2 = 0 ∧ ∃ tc', (do
            let sf ← Program.writeOffShortfall dData mData (((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) - (if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock)) false
            if (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap) + (if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock) > 0 then
              Program.subU64At dData DexOff.totalCapital ((if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap) + (if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock))
              Program.creditMarketFromLoser dData mData ((if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap) + (if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock))
            return (posPnl - (if loss < posPnl then loss else posPnl), sf)) tc = .ok (q1, q2) tc' ∧ SimAgree (BadAddr mktK f1 f2 s0) stackHi s' tc' ∧ StackStep sc s' 0 ∧ BadSlotPres mktK f1 f2 s0 sc s' := by
        intro sc tc hSimC hC
        rw [bind_ok_iff] at hC; rcases hC with ⟨sf, s6, hWO, hC⟩
        unfold Program.writeOffShortfall at hWO
        have hSfZ : ((((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) - (if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock)) == 0) = true := by
          by_cases hz : (((((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) - (if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock)) == 0) = true)
          · exact hz
          · exfalso; simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hWO
            rcases (bind_ok_iff ..).mp hWO with ⟨_, _, hFail, _⟩; cases hFail
        simp only [hSfZ, ↓reduceIte, pure_ok_iff] at hWO; rcases hWO with ⟨rfl, rfl⟩
        have hWOT : Program.writeOffShortfall dData mData (((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) - (if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock)) false tc = .ok 0 tc := by
          unfold Program.writeOffShortfall; simp only [hSfZ, ↓reduceIte]; rfl
        by_cases hcd : (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap) + (if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock) > 0
        · simp only [hcd, ↓reduceIte] at hC
          rw [bind_ok_iff] at hC; rcases hC with ⟨_, sc1, ha1, hC⟩
          obtain ⟨tc1, ha1T, hSimC1, hSt1, hBp1⟩ := sim_subU64At_bsp hf1 hf2 hSimC hD.1 hD.2.1 hD.2.2.1 ha1
          rw [bind_ok_iff] at hC; rcases hC with ⟨_, sc2, ha2, hP⟩
          obtain ⟨tc', ha2T, hSim', hSt2, hBp2⟩ := sim_creditMarketFromLoser hd hm hf1 hf2 hd1 hd2 hm1 hm2 hLoD hLoM hSimC1 ha2
          rw [pure_ok_iff] at hP; rcases hP with ⟨hPair, rfl⟩
          exact ⟨(Prod.mk.inj hPair).2, tc', bind_ok_mpr hWOT (by simp only [hcd, ↓reduceIte]; exact bind_ok_mpr ha1T (bind_ok_mpr ha2T ((pure_ok_iff ..).mpr ⟨hPair, rfl⟩))),
            hSim', hSt1.trans hSt2, hBp1.trans hBp2⟩
        · simp only [hcd, ↓reduceIte] at hC; rw [pure_ok_iff] at hC; rcases hC with ⟨hPair, rfl⟩
          exact ⟨(Prod.mk.inj hPair).2, tc, bind_ok_mpr hWOT (by simp only [hcd, ↓reduceIte]; exact (pure_ok_iff ..).mpr ⟨hPair, rfl⟩), hSimC, StackStep.refl _ 0, BadSlotPres.refl⟩
      by_cases hld : (if ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) < legLock then ((loss - (if loss < posPnl then loss else posPnl)) - (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap)) else legLock) > 0
      · simp only [hld, ↓reduceIte] at hB
        rw [bind_ok_iff] at hB; rcases hB with ⟨_, sb1, ha1, hB⟩; obtain ⟨tb1, ha1T, hSimB1, hSt1, hBp1⟩ := sim_storeU64_bsp hf1 hf2 hSim4 hL.2.1 hL.2.2.1 ha1
        rw [bind_ok_iff] at hB; rcases hB with ⟨_, sb2, ha2, hC⟩; obtain ⟨tb2, ha2T, hSimB2, hSt2, hBp2⟩ := sim_subU64At_bsp hf1 hf2 hSimB1 hF2.1 hF2.2.1 hF2.2.2.1 ha2
        obtain ⟨hq2, tb', hCT, hSim', hSt3, hBp3⟩ := finCap hSimB2 hC
        exact ⟨hq2, tb', bind_ok_mpr hLlT (by simp only [hld, ↓reduceIte]; exact bind_ok_mpr ha1T (bind_ok_mpr ha2T hCT)),
          hSim', hS4Eq ▸ ((hSt1.trans hSt2).trans hSt3), hS4Eq ▸ ((hBp1.trans hBp2).trans hBp3)⟩
      · simp only [hld, ↓reduceIte] at hB
        obtain ⟨hq2, tb', hCT, hSim', hSt3, hBp3⟩ := finCap hSim4 hB
        exact ⟨hq2, tb', bind_ok_mpr hLlT (by simp only [hld, ↓reduceIte]; exact hCT), hSim', hS4Eq ▸ hSt3, hS4Eq ▸ hBp3⟩
    by_cases hfdeb : (if (loss - (if loss < posPnl then loss else posPnl)) < freeCap then (loss - (if loss < posPnl then loss else posPnl)) else freeCap) > 0
    · simp only [hfdeb, ↓reduceIte] at hA
      rw [bind_ok_iff] at hA; rcases hA with ⟨_, sa1, ha1, hB⟩; obtain ⟨ta1, ha1T, hSimA1, hSt1, hBp1⟩ := sim_storeU64_bsp hf1 hf2 hSim2 hF1.2.1 hF1.2.2.1 ha1
      obtain ⟨hq2, tb', hBT, hSim', hSt2, hBp2⟩ := finLock hSimA1 hB
      exact ⟨hq2, tb', bind_ok_mpr hLfT (by simp only [hfdeb, ↓reduceIte]; exact bind_ok_mpr ha1T hBT),
        hSim', hS2Eq ▸ (hSt1.trans hSt2), hS2Eq ▸ (hBp1.trans hBp2)⟩
    · simp only [hfdeb, ↓reduceIte] at hA
      obtain ⟨hq2, tb', hBT, hSim', hSt2, hBp2⟩ := finLock hSim2 hA
      exact ⟨hq2, tb', bind_ok_mpr hLfT (by simp only [hfdeb, ↓reduceIte]; exact hBT), hSim', hS2Eq ▸ hSt2, hS2Eq ▸ hBp2⟩
  by_cases hp : (if loss < posPnl then loss else posPnl) > 0
  · simp only [hp, ↓reduceIte] at h
    rw [bind_ok_iff] at h; rcases h with ⟨_, s1, ha1, hR⟩; obtain ⟨t1, ha1T, hSim1, hSt1, hBp1⟩ := sim_subU64At_bsp hf1 hf2 hSim hM.1 hM.2.1 hM.2.2.1 ha1
    obtain ⟨hq2, t', hRT, hSim', hSt2, hBp2⟩ := finRest hSim1 hR
    exact ⟨hq2, t', by simp only [hp, ↓reduceIte]; exact bind_ok_mpr ha1T hRT, hSim', hSt1.trans hSt2, hBp1.trans hBp2⟩
  · simp only [hp, ↓reduceIte] at h
    obtain ⟨hq2, t', hRT, hSim', hSt2, hBp2⟩ := finRest hSim h
    exact ⟨hq2, t', by simp only [hp, ↓reduceIte]; exact hRT, hSim', hSt2, hBp2⟩

private theorem sim_settleAndRefreshLeg_noBk {mktK : Pubkey} {dData mData fData f1 f2 stackHi slotIdx curSlot q : Ptr}
    {s0 s t s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hd1 : spansDisjoint dData DexOff.size f1 PflOff.size) (hd2 : spansDisjoint dData DexOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hF : fData = f1 ∨ fData = f2) (hLoD : stackHi.toNat ≤ dData.toNat) (hLoM : stackHi.toNat ≤ mData.toNat)
    (hLoF : stackHi.toNat ≤ fData.toNat) (hBadHi : ∀ x, BadAddr mktK f1 f2 s0 x → stackHi.toNat ≤ x.toNat)
    (hlt : slotIdx.toNat < 8) (hNotBad : ¬ slotBad mktK fData s0 slotIdx.toNat)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 56)
    (h : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false s = .ok q s') :
    ∃ t', Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false t = .ok q t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 56 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hL1 := mkL1 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.side) (by decide)
  have hL2 := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.rawBasis) (by decide)
  have hL3 := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.posPnl) (by decide)
  have hL4 := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.entryK) (by decide)
  have hM1 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.kLong) (w := 8) (by decide)
  have hM2 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.kShort) (w := 8) (by decide)
  unfold Program.settleAndRefreshLeg at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨side, s1, hl1, h⟩; have ⟨hl1T, hSim1⟩ := sim_loadU8 hSim hL1.1 hL1.2.2 hl1
  rw [bind_ok_iff] at h; rcases h with ⟨rawB, s2, hl2, h⟩; have ⟨hl2T, hSim2⟩ := sim_loadU64 hSim1 hL2.1 hL2.2.1 hL2.2.2.2 hl2
  rw [bind_ok_iff] at h; rcases h with ⟨posPnl, s3, hl3, h⟩; have ⟨hl3T, hSim3⟩ := sim_loadU64 hSim2 hL3.1 hL3.2.1 hL3.2.2.2 hl3
  have hS3Eq : s3 = s := ((loadU64_ok_iff ..).mp hl3).2.trans (((loadU64_ok_iff ..).mp hl2).2.trans ((loadU8_ok_iff ..).mp hl1).2)
  have finish : ∀ {posPnl1 sh1 : UInt64} {sa ta : SvmState},
      SimAgree (BadAddr mktK f1 f2 s0) stackHi sa ta → StackRoom sa 48 →
      (do let pp2 ← Program.realizeWinnerPnl dData mData fData posPnl1
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl pp2
          Program.syncLegMargins mData fData slotIdx curSlot
          pure sh1) sa = .ok q s' →
      ∃ t', (do let pp2 ← Program.realizeWinnerPnl dData mData fData posPnl1
                storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl pp2
                Program.syncLegMargins mData fData slotIdx curSlot
                pure sh1) ta = .ok q t' ∧
        SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep sa s' 48 ∧ BadSlotPres mktK f1 f2 s0 sa s' := by
    intro posPnl1 sh1 sa ta hSimA hSpA hA
    rw [bind_ok_iff] at hA; rcases hA with ⟨pp2, sa1, hRw, hA⟩
    obtain ⟨ta1, hRwT, hSimA1, hSt1, hBp1⟩ := sim_realizeWinnerPnl hd hm hf hf1 hf2 h12 hd1 hd2 hm1 hm2 hF hLoD hLoM hLoF hBadHi hSimA (hSpA.mono (by omega)) hRw
    have hSpA1 : StackRoom sa1 40 := hSt1.room_after (need := 40) hSpA
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, sa2, hWp, hA⟩
    obtain ⟨ta2, hWpT, hSimA2, hSt2, hBp2⟩ := sim_storeU64_bsp hf1 hf2 hSimA1 hL3.2.1 hL3.2.2.1 hWp
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, sa3, hSy, hP⟩
    rw [pure_ok_iff] at hP; rcases hP with ⟨hq, rfl⟩
    obtain ⟨t', hSyT, hSim', hSt3, hBp3⟩ := sim_syncLegMargins hm hf hf1 hf2 h12 hm1 hm2 hF hLoM hLoF hBadHi hlt hNotBad hSimA2 (hSt2.room_after hSpA1) hSy
    exact ⟨t', bind_ok_mpr hRwT (bind_ok_mpr hWpT (bind_ok_mpr hSyT ((pure_ok_iff ..).mpr ⟨hq, rfl⟩))),
      hSim', stackStep_mono ((hSt1.trans hSt2).trans hSt3) (by omega), (hBp1.trans hBp2).trans hBp3⟩
  by_cases ha : (side != SIDE_FLAT && rawB > 0) = true
  · simp only [ha, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨kSide, s4, hl4, h⟩
    have hMk : stackHi.toNat ≤ (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat ∧
        (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat + 8 ≤ 2 ^ 64 ∧
        (∀ x, inSpan (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)) 8 x → ¬ BadAddr mktK f1 f2 s0 x) := by
      by_cases hsl : (side == SIDE_LONG) = true
      · simp only [hsl, ↓reduceIte]; exact ⟨hM1.1, hM1.2.1, hM1.2.2.2⟩
      · simp only [hsl, Bool.false_eq_true, ↓reduceIte]; exact ⟨hM2.1, hM2.2.1, hM2.2.2.2⟩
    have ⟨hl4T, hSim4⟩ := sim_loadU64 hSim3 hMk.1 hMk.2.1 hMk.2.2 hl4
    rw [bind_ok_iff] at h; rcases h with ⟨entryK, s5, hl5, h⟩
    have ⟨hl5T, hSim5⟩ := sim_loadU64 hSim4 hL4.1 hL4.2.1 hL4.2.2.2 hl5
    have hS5Eq : s5 = s := ((loadU64_ok_iff ..).mp hl5).2.trans (((loadU64_ok_iff ..).mp hl4).2.trans hS3Eq)
    have hSp5 : StackRoom s5 56 := hS5Eq ▸ hSp
    by_cases hgt : kSide > entryK
    · simp only [hgt, ↓reduceIte] at h ⊢
      rw [bind_ok_iff] at h; rcases h with ⟨rawGain, s6, hMd, h⟩
      obtain ⟨t6, hMdT, hSim6⟩ := sim_mulDiv64Sat hSim5 hBadHi (hSp5.mono (by omega)) hMd
      have sf6 := sfp_mulDiv64Sat (hSp5.mono (by omega)) hMd
      have hSp6 : StackRoom s6 48 := sf6.1.room_after (need := 48) hSp5
      rw [bind_ok_iff] at h; rcases h with ⟨pp1, s7, hCr, h⟩
      obtain ⟨t7, hCrT, hSim7, hSt7, hBp7⟩ := sim_creditSatGain hm hf1 hf2 hm1 hm2 hLoM hSim6 hCr
      rw [bind_ok_iff] at h; rcases h with ⟨_, s8, hWe, hFin⟩
      obtain ⟨t8, hWeT, hSim8, hSt8, hBp8⟩ := sim_storeU64_bsp hf1 hf2 hSim7 hL4.2.1 hL4.2.2.1 hWe
      obtain ⟨t', hFinT, hSim', hStF, hBpF⟩ := finish hSim8 (hSt8.room_after (hSt7.room_after hSp6)) hFin
      refine ⟨t', ?_, hSim', hS5Eq ▸ (((sf6.1.trans hSt7).trans hSt8).trans hStF),
        ((hS5Eq ▸ badSlotPres_of_stackOnly hf1 hf2 (sf6.hi hSp5.2)).trans hBp7).trans (hBp8.trans hBpF)⟩
      refine bind_ok_mpr hl1T (bind_ok_mpr hl2T (bind_ok_mpr hl3T ?_))
      simp only [ha, ↓reduceIte]
      refine bind_ok_mpr hl4T (bind_ok_mpr hl5T ?_); simp only [hgt, ↓reduceIte]
      exact bind_ok_mpr hMdT (bind_ok_mpr hCrT (bind_ok_mpr hWeT hFinT))
    · simp only [hgt, ↓reduceIte] at h ⊢
      by_cases hltK : entryK > kSide
      · simp only [hltK, ↓reduceIte] at h ⊢
        rw [bind_ok_iff] at h; rcases h with ⟨loss, s6, hMd, h⟩
        obtain ⟨t6, hMdT, hSim6⟩ := sim_mulDiv64CeilSat hSim5 hBadHi (hSp5.mono (by omega)) hMd
        have sf6 := sfp_mulDiv64CeilSat (hSp5.mono (by omega)) hMd
        have hSp6 : StackRoom s6 48 := sf6.1.room_after (need := 48) hSp5
        rw [bind_ok_iff] at h; rcases h with ⟨⟨pp', sf'⟩, s7, hFw, h⟩
        obtain ⟨hSfZ, t7, hFwT, hSim7, hSt7, hBp7⟩ := sim_settleFirewallLoss_noBk hd hm hf hf1 hf2 h12 hd1 hd2 hm1 hm2 hF hLoD hLoM hLoF hlt hNotBad hSim6 hFw
        subst sf'
        have hIfZ : ((0 : UInt64) > 0) = False := by decide
        simp only [hIfZ, ↓reduceIte] at h
        rw [bind_ok_iff] at h; rcases h with ⟨_, s8, hWe, hFin⟩
        obtain ⟨t8, hWeT, hSim8, hSt8, hBp8⟩ := sim_storeU64_bsp hf1 hf2 hSim7 hL4.2.1 hL4.2.2.1 hWe
        obtain ⟨t', hFinT, hSim', hStF, hBpF⟩ := finish hSim8 (hSt8.room_after (hSt7.room_after hSp6)) hFin
        refine ⟨t', ?_, hSim', hS5Eq ▸ (((sf6.1.trans hSt7).trans hSt8).trans hStF),
          ((hS5Eq ▸ badSlotPres_of_stackOnly hf1 hf2 (sf6.hi hSp5.2)).trans hBp7).trans (hBp8.trans hBpF)⟩
        refine bind_ok_mpr hl1T (bind_ok_mpr hl2T (bind_ok_mpr hl3T ?_))
        simp only [ha, ↓reduceIte]
        refine bind_ok_mpr hl4T (bind_ok_mpr hl5T ?_); simp only [hgt, ↓reduceIte, hltK]
        refine bind_ok_mpr hMdT (bind_ok_mpr hFwT ?_); simp only [hIfZ, ↓reduceIte]
        exact bind_ok_mpr hWeT hFinT
      · simp only [hltK, ↓reduceIte] at h ⊢
        rw [bind_ok_iff] at h; rcases h with ⟨_, s6, hWe, hFin⟩
        obtain ⟨t6, hWeT, hSim6, hSt6, hBp6⟩ := sim_storeU64_bsp hf1 hf2 hSim5 hL4.2.1 hL4.2.2.1 hWe
        obtain ⟨t', hFinT, hSim', hStF, hBpF⟩ := finish hSim6 (hSt6.room_after (hSp5.mono (by omega))) hFin
        refine ⟨t', ?_, hSim', stackStep_mono (hS5Eq ▸ (hSt6.trans hStF)) (by omega), hS5Eq ▸ (hBp6.trans hBpF)⟩
        refine bind_ok_mpr hl1T (bind_ok_mpr hl2T (bind_ok_mpr hl3T ?_))
        simp only [ha, ↓reduceIte]
        refine bind_ok_mpr hl4T (bind_ok_mpr hl5T ?_); simp only [hgt, ↓reduceIte, hltK]
        exact bind_ok_mpr hWeT hFinT
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨t', hFinT, hSim', hStF, hBpF⟩ := finish hSim3 (hS3Eq ▸ (hSp.mono (by omega))) h
    refine ⟨t', ?_, hSim', stackStep_mono (hS3Eq ▸ hStF) (by omega), hS3Eq ▸ hBpF⟩
    refine bind_ok_mpr hl1T (bind_ok_mpr hl2T (bind_ok_mpr hl3T ?_))
    simp only [ha, Bool.false_eq_true, ↓reduceIte]; exact hFinT

private theorem sim_applyExecSpread {mktK : Pubkey} {mData fLData fSData f1 f2 stackHi qty execPrice : Ptr}
    {clampSpread : Bool} {s0 s t s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hFL : fLData = f1 ∨ fLData = f2) (hFS : fSData = f1 ∨ fSData = f2)
    (hLoM : stackHi.toNat ≤ mData.toNat) (hLoFL : stackHi.toNat ≤ fLData.toNat) (hLoFS : stackHi.toNat ≤ fSData.toNat)
    (hBadHi : ∀ x, BadAddr mktK f1 f2 s0 x → stackHi.toNat ≤ x.toNat)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 16)
    (h : Program.applyExecSpread mData fLData fSData qty execPrice clampSpread s = .ok () s') :
    ∃ t', Program.applyExecSpread mData fLData fSData qty execPrice clampSpread t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 16 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hM1 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.markPrice) (w := 8) (by decide)
  have hM2 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.imBps) (w := 8) (by decide)
  have hM3 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.mmBps) (w := 8) (by decide)
  have hFLc := mkF8 mktK s0 hfL hf1 hf2 h12 hFL hLoFL (o := PflOff.capital) (by decide)
  have hFSc := mkF8 mktK s0 hfS hf1 hf2 h12 hFS hLoFS (o := PflOff.capital) (by decide)
  unfold Program.applyExecSpread at h ⊢
  by_cases hz : (execPrice == 0) = true
  · simp only [hz, ↓reduceIte] at h ⊢; rw [pure_ok_iff] at h; rcases h with ⟨_, rfl⟩
    exact ⟨t, rfl, hSim, StackStep.refl _ 16, BadSlotPres.refl⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨markP, s1, hl1, h⟩; have ⟨hl1T, hSim1⟩ := sim_loadU64 hSim hM1.1 hM1.2.1 hM1.2.2.2 hl1
    have hS1Eq : s1 = s := ((loadU64_ok_iff ..).mp hl1).2
    by_cases heq : (execPrice == markP) = true
    · simp only [heq, ↓reduceIte] at h ⊢; rw [pure_ok_iff] at h; rcases h with ⟨_, rfl⟩
      exact ⟨t, bind_ok_mpr hl1T (by simp only [heq, ↓reduceIte]; rfl), hS1Eq ▸ hSim1, stackStep_mono (stackStep_of_spEq (hS1Eq ▸ rfl)) (by omega), hS1Eq ▸ BadSlotPres.refl⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      let diff := if execPrice > markP then execPrice - markP else markP - execPrice
      have finSpr : ∀ {sa ta : SvmState}, SimAgree (BadAddr mktK f1 f2 s0) stackHi sa ta → StackRoom sa 8 →
          (do
            let spread ← Math.mulDiv64Ceil qty diff POS_SCALE
            if spread > 0 then
              if execPrice > markP then
                let cL ← loadU64 fLData PflOff.capital
                SolanaM.require (cL >= spread) PErr.insufficientFunds
                storeU64 fLData PflOff.capital (cL - spread)
                Program.addU64At fSData PflOff.capital spread
              else
                let cS ← loadU64 fSData PflOff.capital
                SolanaM.require (cS >= spread) PErr.insufficientFunds
                storeU64 fSData PflOff.capital (cS - spread)
                Program.addU64At fLData PflOff.capital spread) sa = .ok () s' →
          ∃ tb, (do
            let spread ← Math.mulDiv64Ceil qty diff POS_SCALE
            if spread > 0 then
              if execPrice > markP then
                let cL ← loadU64 fLData PflOff.capital
                SolanaM.require (cL >= spread) PErr.insufficientFunds
                storeU64 fLData PflOff.capital (cL - spread)
                Program.addU64At fSData PflOff.capital spread
              else
                let cS ← loadU64 fSData PflOff.capital
                SolanaM.require (cS >= spread) PErr.insufficientFunds
                storeU64 fSData PflOff.capital (cS - spread)
                Program.addU64At fLData PflOff.capital spread) ta = .ok () tb ∧
            SimAgree (BadAddr mktK f1 f2 s0) stackHi s' tb ∧ StackStep sa s' 8 ∧ BadSlotPres mktK f1 f2 s0 sa s' := by
        intro sa ta hSimA hSpA hA
        rw [bind_ok_iff] at hA; rcases hA with ⟨spread, s3, hSpr, hA⟩
        obtain ⟨t3, hSprT, hSim3⟩ := sim_mulDiv64Ceil hSimA hBadHi hSpA hSpr
        have sf3 := sfp_mulDiv64Ceil hSpA hSpr
        have hBp3 : BadSlotPres mktK f1 f2 s0 sa s3 := badSlotPres_of_stackOnly hf1 hf2 (sf3.hi hSpA.2)
        by_cases hspPos : spread > 0
        · simp only [hspPos, ↓reduceIte] at hA ⊢
          by_cases hgt : execPrice > markP
          · simp only [hgt, ↓reduceIte] at hA ⊢
            rw [bind_ok_iff] at hA; rcases hA with ⟨cL, s4, hlcl, hA⟩; have ⟨hlclT, hSim4⟩ := sim_loadU64 hSim3 hFLc.1 hFLc.2.1 hFLc.2.2.2 hlcl
            have ⟨hReqc, hA⟩ := bind_require_ok hA
            have hS4Eq : s4 = s3 := ((loadU64_ok_iff ..).mp hlcl).2
            rw [bind_ok_iff] at hA; rcases hA with ⟨_, s5, hw, hadd⟩
            obtain ⟨t5, hwT, hSim5, hSt5, hBp5⟩ := sim_storeU64_bsp hf1 hf2 hSim4 hFLc.2.1 hFLc.2.2.1 hw
            obtain ⟨t', haddT, hSim', hSt6, hBp6⟩ := sim_addU64At_bsp hf1 hf2 hSim5 hFSc.1 hFSc.2.1 hFSc.2.2.1 hadd
            refine ⟨t', bind_ok_mpr hSprT ?_, hSim', sf3.1.trans (hS4Eq ▸ (hSt5.trans hSt6)), hBp3.trans (hS4Eq ▸ (hBp5.trans hBp6))⟩
            simp only [hspPos, ↓reduceIte]
            exact bind_ok_mpr hlclT (bind_ok_mpr (require_unit_ok hReqc) (bind_ok_mpr hwT haddT))
          · simp only [hgt, ↓reduceIte] at hA ⊢
            rw [bind_ok_iff] at hA; rcases hA with ⟨cS, s4, hlcs, hA⟩; have ⟨hlcsT, hSim4⟩ := sim_loadU64 hSim3 hFSc.1 hFSc.2.1 hFSc.2.2.2 hlcs
            have ⟨hReqc, hA⟩ := bind_require_ok hA
            have hS4Eq : s4 = s3 := ((loadU64_ok_iff ..).mp hlcs).2
            rw [bind_ok_iff] at hA; rcases hA with ⟨_, s5, hw, hadd⟩
            obtain ⟨t5, hwT, hSim5, hSt5, hBp5⟩ := sim_storeU64_bsp hf1 hf2 hSim4 hFSc.2.1 hFSc.2.2.1 hw
            obtain ⟨t', haddT, hSim', hSt6, hBp6⟩ := sim_addU64At_bsp hf1 hf2 hSim5 hFLc.1 hFLc.2.1 hFLc.2.2.1 hadd
            refine ⟨t', bind_ok_mpr hSprT ?_, hSim', sf3.1.trans (hS4Eq ▸ (hSt5.trans hSt6)), hBp3.trans (hS4Eq ▸ (hBp5.trans hBp6))⟩
            simp only [hspPos, ↓reduceIte]
            exact bind_ok_mpr hlcsT (bind_ok_mpr (require_unit_ok hReqc) (bind_ok_mpr hwT haddT))
        · simp only [hspPos, ↓reduceIte] at hA ⊢; rw [pure_ok_iff] at hA; rcases hA with ⟨_, rfl⟩
          exact ⟨t3, bind_ok_mpr hSprT (by simp only [hspPos, ↓reduceIte]; rfl), hSim3, sf3.1, hBp3⟩
      cases clampSpread
      · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨t', hSprT, hSim', hSt', hBp'⟩ := finSpr hSim1 (hS1Eq ▸ (hSp.mono (by omega))) h
        exact ⟨t', bind_ok_mpr hl1T (by simp only [heq, Bool.false_eq_true, ↓reduceIte]; exact hSprT), hSim', stackStep_mono (hS1Eq ▸ hSt') (by omega), hS1Eq ▸ hBp'⟩
      · simp only [↓reduceIte] at h ⊢
        rw [bind_ok_iff] at h; rcases h with ⟨imBps, sa1, hli, h⟩; have ⟨hliT, hSimA1⟩ := sim_loadU64 hSim1 hM2.1 hM2.2.1 hM2.2.2.2 hli
        rw [bind_ok_iff] at h; rcases h with ⟨mmBps, sa2, hlm, h⟩; have ⟨hlmT, hSimA2⟩ := sim_loadU64 hSimA1 hM3.1 hM3.2.1 hM3.2.2.2 hlm
        have hSa2Eq : sa2 = s := ((loadU64_ok_iff ..).mp hlm).2.trans (((loadU64_ok_iff ..).mp hli).2.trans hS1Eq)
        rw [bind_ok_iff] at h; rcases h with ⟨maxSlip, sa3, hMd, h⟩
        obtain ⟨ta3, hMdT, hSimA3⟩ := sim_mulDiv64 hSimA2 hBadHi (hSa2Eq ▸ (hSp.mono (by omega))) hMd
        have sf3 := sfp_mulDiv64 (hSa2Eq ▸ (hSp.mono (by omega))) hMd
        have ⟨hReq, hA⟩ := bind_require_ok h
        obtain ⟨t', hSprT, hSim', hSt', hBp'⟩ := finSpr hSimA3 (sf3.1.room_after (need := 8) (hSa2Eq ▸ hSp)) hA
        refine ⟨t', ?_, hSim', hSa2Eq ▸ (sf3.1.trans hSt'), (hSa2Eq ▸ badSlotPres_of_stackOnly hf1 hf2 (sf3.hi (hSa2Eq ▸ hSp.2))).trans hBp'⟩
        refine bind_ok_mpr hl1T ?_; simp only [heq, Bool.false_eq_true, ↓reduceIte]
        exact bind_ok_mpr hliT (bind_ok_mpr hlmT (bind_ok_mpr hMdT (bind_ok_mpr (require_unit_ok hReq) hSprT)))

private theorem sim_creditTradeFee {mktK : Pubkey} {dData mData f1 f2 stackHi totalFee : Ptr} {s0 s t s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hd1 : spansDisjoint dData DexOff.size f1 PflOff.size) (hd2 : spansDisjoint dData DexOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hLoD : stackHi.toNat ≤ dData.toNat) (hLoM : stackHi.toNat ≤ mData.toNat)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t)
    (h : Program.creditTradeFee dData mData totalFee s = .ok () s') :
    ∃ t', Program.creditTradeFee dData mData totalFee t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 0 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hD1 := mkD8 mktK s0 hd hf1 hf2 hd1 hd2 hLoD (o := DexOff.totalCapital) (by decide)
  have hM1 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.rewardAccrued) (w := 8) (by decide)
  have hD2 := mkD8 mktK s0 hd hf1 hf2 hd1 hd2 hLoD (o := DexOff.totalRewards) (by decide)
  unfold Program.creditTradeFee at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h⟩; obtain ⟨t1, h1T, hSim1, hSt1, hBp1⟩ := sim_subU64At_bsp hf1 hf2 hSim hD1.1 hD1.2.1 hD1.2.2.1 h1
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, h2, h3⟩; obtain ⟨t2, h2T, hSim2, hSt2, hBp2⟩ := sim_addU64At_bsp hf1 hf2 hSim1 hM1.1 hM1.2.1 hM1.2.2.1 h2
  obtain ⟨t', h3T, hSim', hSt3, hBp3⟩ := sim_addU64At_bsp hf1 hf2 hSim2 hD2.1 hD2.2.1 hD2.2.2.1 h3
  exact ⟨t', bind_ok_mpr h1T (bind_ok_mpr h2T h3T), hSim', (hSt1.trans hSt2).trans hSt3, (hBp1.trans hBp2).trans hBp3⟩

private theorem sim_creditLegRaw {mktK : Pubkey} {mData fData f1 f2 stackHi slotIdx : Ptr} {targetSide : UInt8}
    {rawAdd curSlot : Ptr} {s0 s t s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size)
    (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size) (hF : fData = f1 ∨ fData = f2)
    (hLoM : stackHi.toNat ≤ mData.toNat) (hLoF : stackHi.toNat ≤ fData.toNat)
    (hBadHi : ∀ x, BadAddr mktK f1 f2 s0 x → stackHi.toNat ≤ x.toNat)
    (hlt : slotIdx.toNat < 8) (hNotBad : ¬ slotBad mktK fData s0 slotIdx.toNat)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 40)
    (h : Program.creditLegRaw mData fData slotIdx targetSide rawAdd curSlot s = .ok () s') :
    ∃ t', Program.creditLegRaw mData fData slotIdx targetSide rawAdd curSlot t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 40 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hL1 := mkL1 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.side) (by decide)
  have hL2 := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.entryK) (by decide)
  have hL3 := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.rawBasis) (by decide)
  have hM1 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.kLong) (w := 8) (by decide)
  have hM2 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.kShort) (w := 8) (by decide)
  have hM3 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.activeLegs) (w := 8) (by decide)
  unfold Program.creditLegRaw at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨curSide, s1, hl1, h⟩; have ⟨hl1T, hSim1⟩ := sim_loadU8 hSim hL1.1 hL1.2.2 hl1
  have hS1Eq : s1 = s := ((loadU8_ok_iff ..).mp hl1).2
  have finAdd : ∀ {sa ta : SvmState}, SimAgree (BadAddr mktK f1 f2 s0) stackHi sa ta → StackRoom sa 40 →
      (do Program.addU64At (Program.legPtrAt fData slotIdx) LegOff.rawBasis rawAdd; Program.syncLegMargins mData fData slotIdx curSlot) sa = .ok () s' →
      ∃ t', (do Program.addU64At (Program.legPtrAt fData slotIdx) LegOff.rawBasis rawAdd; Program.syncLegMargins mData fData slotIdx curSlot) ta = .ok () t' ∧
        SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep sa s' 40 ∧ BadSlotPres mktK f1 f2 s0 sa s' := by
    intro sa ta hSimA hSpA hA
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, s3, haR, hSy⟩
    obtain ⟨t3, haRT, hSim3, hSt3, hBp3⟩ := sim_addU64At_bsp hf1 hf2 hSimA hL3.1 hL3.2.1 hL3.2.2.1 haR
    have hSp3 : StackRoom s3 40 := hSt3.room_after hSpA
    obtain ⟨t', hSyT, hSim', hSt4, hBp4⟩ := sim_syncLegMargins hm hf hf1 hf2 h12 hm1 hm2 hF hLoM hLoF hBadHi hlt hNotBad hSim3 hSp3 hSy
    exact ⟨t', bind_ok_mpr haRT hSyT, hSim', hSt3.trans hSt4, hBp3.trans hBp4⟩
  by_cases hf0 : (curSide == SIDE_FLAT) = true
  · simp only [hf0, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨_, sa1, hw1, h⟩
    obtain ⟨ta1, hw1T, hSimA1, hSt1, hBp1⟩ := sim_storeU8_bsp hf1 hf2 hSim1 hL1.2.1 hw1
    rw [bind_ok_iff] at h; rcases h with ⟨kVal, sa2, hlk, h⟩
    have hMk : stackHi.toNat ≤ (mData + (if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat ∧
        (mData + (if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat + 8 ≤ 2 ^ 64 ∧
        (∀ x, inSpan (mData + (if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort)) 8 x → ¬ BadAddr mktK f1 f2 s0 x) := by
      by_cases htl : (targetSide == SIDE_LONG) = true
      · simp only [htl, ↓reduceIte]; exact ⟨hM1.1, hM1.2.1, hM1.2.2.2⟩
      · simp only [htl, Bool.false_eq_true, ↓reduceIte]; exact ⟨hM2.1, hM2.2.1, hM2.2.2.2⟩
    have ⟨hlkT, hSimA2⟩ := sim_loadU64 hSimA1 hMk.1 hMk.2.1 hMk.2.2 hlk
    have hSa2Eq : sa2 = sa1 := ((loadU64_ok_iff ..).mp hlk).2
    rw [bind_ok_iff] at h; rcases h with ⟨_, sa3, hw2, h⟩
    obtain ⟨ta3, hw2T, hSimA3, hSt2, hBp2⟩ := sim_storeU64_bsp hf1 hf2 hSimA2 hL2.2.1 hL2.2.2.1 hw2
    rw [bind_ok_iff] at h; rcases h with ⟨_, sa4, ha3, hAdd⟩
    obtain ⟨ta4, ha3T, hSimA4, hSt3, hBp3⟩ := sim_addU64At_bsp hf1 hf2 hSimA3 hM3.1 hM3.2.1 hM3.2.2.1 ha3
    have hStPre : StackStep s sa4 0 := hS1Eq ▸ ((hSt1.trans (hSa2Eq ▸ hSt2)).trans hSt3)
    have hBpPre : BadSlotPres mktK f1 f2 s0 s sa4 := hS1Eq ▸ ((hBp1.trans (hSa2Eq ▸ hBp2)).trans hBp3)
    obtain ⟨t', hAddT, hSim', hSt4, hBp4⟩ := finAdd hSimA4 (hStPre.room_after hSp) hAdd
    refine ⟨t', bind_ok_mpr hl1T (by simp only [hf0, ↓reduceIte]; exact bind_ok_mpr hw1T (bind_ok_mpr hlkT (bind_ok_mpr hw2T (bind_ok_mpr ha3T hAddT)))),
      hSim', hStPre.trans hSt4, hBpPre.trans hBp4⟩
  · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨t', hAddT, hSim', hSt4, hBp4⟩ := finAdd hSim1 (hS1Eq ▸ hSp) h
    exact ⟨t', bind_ok_mpr hl1T (by simp only [hf0, Bool.false_eq_true, ↓reduceIte]; exact hAddT), hSim', hS1Eq ▸ hSt4, hS1Eq ▸ hBp4⟩

private theorem sim_debitLegRaw {mktK : Pubkey} {mData fData f1 f2 stackHi slotIdx rawSub curSlot : Ptr} {s0 s t s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size)
    (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size) (hF : fData = f1 ∨ fData = f2)
    (hLoM : stackHi.toNat ≤ mData.toNat) (hLoF : stackHi.toNat ≤ fData.toNat)
    (hBadHi : ∀ x, BadAddr mktK f1 f2 s0 x → stackHi.toNat ≤ x.toNat)
    (hlt : slotIdx.toNat < 8) (hNotBad : ¬ slotBad mktK fData s0 slotIdx.toNat)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 40)
    (h : Program.debitLegRaw mData fData slotIdx rawSub curSlot s = .ok () s') :
    ∃ t', Program.debitLegRaw mData fData slotIdx rawSub curSlot t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 40 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hL1 := mkL1 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.side) (by decide)
  have hL3 := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.rawBasis) (by decide)
  have hM3 := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.activeLegs) (w := 8) (by decide)
  unfold Program.debitLegRaw at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨rCur, s1, hl1, h⟩; have ⟨hl1T, hSim1⟩ := sim_loadU64 hSim hL3.1 hL3.2.1 hL3.2.2.2 hl1
  have hS1Eq : s1 = s := ((loadU64_ok_iff ..).mp hl1).2
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, hw1, h⟩; obtain ⟨t2, hw1T, hSim2, hSt2, hBp2⟩ := sim_storeU64_bsp hf1 hf2 hSim1 hL3.2.1 hL3.2.2.1 hw1
  by_cases hz : (rCur - rawSub == 0) = true
  · simp only [hz, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨_, sa1, hws, h⟩
    obtain ⟨ta1, hwsT, hSimA1, hStA1, hBpA1⟩ := sim_storeU8_bsp hf1 hf2 hSim2 hL1.2.1 hws
    rw [bind_ok_iff] at h; rcases h with ⟨_, s3, hsub, hSy⟩
    obtain ⟨t3, hsubT, hSim3, hStA2, hBpA2⟩ := sim_subU64At_bsp hf1 hf2 hSimA1 hM3.1 hM3.2.1 hM3.2.2.1 hsub
    have hSp3 : StackRoom s3 40 := (hS1Eq ▸ ((hSt2.trans hStA1).trans hStA2)).room_after hSp
    obtain ⟨t', hSyT, hSim', hSt4, hBp4⟩ := sim_syncLegMargins hm hf hf1 hf2 h12 hm1 hm2 hF hLoM hLoF hBadHi hlt hNotBad hSim3 hSp3 hSy
    exact ⟨t', bind_ok_mpr hl1T (bind_ok_mpr hw1T (by simp only [hz, ↓reduceIte]; exact bind_ok_mpr hwsT (bind_ok_mpr hsubT hSyT))),
      hSim', hS1Eq ▸ (((hSt2.trans hStA1).trans hStA2).trans hSt4), hS1Eq ▸ (((hBp2.trans hBpA1).trans hBpA2).trans hBp4)⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hSp2 : StackRoom s2 40 := (hS1Eq ▸ hSt2).room_after hSp
    obtain ⟨t', hSyT, hSim', hSt4, hBp4⟩ := sim_syncLegMargins hm hf hf1 hf2 h12 hm1 hm2 hF hLoM hLoF hBadHi hlt hNotBad hSim2 hSp2 h
    exact ⟨t', bind_ok_mpr hl1T (bind_ok_mpr hw1T (by simp only [hz, Bool.false_eq_true, ↓reduceIte]; exact hSyT)),
      hSim', hS1Eq ▸ (hSt2.trans hSt4), hS1Eq ▸ (hBp2.trans hBp4)⟩

private theorem sfp_deriveAdlU64 {oi rawBasis q : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Program.deriveAdlU64 oi rawBasis s = .ok q s') : StackFramePres s s' 8 := by
  unfold Program.deriveAdlU64 at h
  rcases ite_sol_cases h with h0 | hNe
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, rfl⟩; exact StackFramePres.refl _ 8
  · exact sfp_mulDiv64 hSp hNe

private theorem sim_bilateralReduceCore {mktK : Pubkey} {mData fLData fSData f1 f2 stackHi slotL slotS qty redL redS curSlot : Ptr}
    {requirePosRemEff : Bool} {s0 s t s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hFL : fLData = f1 ∨ fLData = f2) (hFS : fSData = f1 ∨ fSData = f2)
    (hLoM : stackHi.toNat ≤ mData.toNat) (hLoFL : stackHi.toNat ≤ fLData.toNat) (hLoFS : stackHi.toNat ≤ fSData.toNat)
    (hBadHi : ∀ x, BadAddr mktK f1 f2 s0 x → stackHi.toNat ≤ x.toNat)
    (hltL : slotL.toNat < 8) (hltS : slotS.toNat < 8)
    (hNotBadL : ¬ slotBad mktK fLData s0 slotL.toNat) (hNotBadS : ¬ slotBad mktK fSData s0 slotS.toNat)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 112)
    (h : Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot requirePosRemEff s = .ok () s') :
    ∃ t', Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot requirePosRemEff t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 112 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hMoL := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.oiLong) (w := 8) (by decide)
  have hMoS := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.oiShort) (w := 8) (by decide)
  have hMrL := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.rawBasisLong) (w := 8) (by decide)
  have hMrS := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.rawBasisShort) (w := 8) (by decide)
  have hMaL := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.adlLong) (w := 8) (by decide)
  have hMaS := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.adlShort) (w := 8) (by decide)
  have hLL := mkL8 mktK s0 hfL hf1 hf2 h12 hFL hLoFL hltL hNotBadL (o := LegOff.rawBasis) (by decide)
  have hLS := mkL8 mktK s0 hfS hf1 hf2 h12 hFS hLoFS hltS hNotBadS (o := LegOff.rawBasis) (by decide)
  unfold Program.bilateralReduceCore at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨oiL, s1, h1, h⟩; have ⟨h1T, hSim1⟩ := sim_loadU64 hSim hMoL.1 hMoL.2.1 hMoL.2.2.2 h1
  rw [bind_ok_iff] at h; rcases h with ⟨oiS, s2, h2, h⟩; have ⟨h2T, hSim2⟩ := sim_loadU64 hSim1 hMoS.1 hMoS.2.1 hMoS.2.2.2 h2
  rw [bind_ok_iff] at h; rcases h with ⟨rMktL, s3, h3, h⟩; have ⟨h3T, hSim3⟩ := sim_loadU64 hSim2 hMrL.1 hMrL.2.1 hMrL.2.2.2 h3
  rw [bind_ok_iff] at h; rcases h with ⟨rMktS, s4, h4, h⟩; have ⟨h4T, hSim4⟩ := sim_loadU64 hSim3 hMrS.1 hMrS.2.1 hMrS.2.2.2 h4
  have ⟨hRq1, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨rLegL, s5, h5, h⟩; have ⟨h5T, hSim5⟩ := sim_loadU64 hSim4 hLL.1 hLL.2.1 hLL.2.2.2 h5
  rw [bind_ok_iff] at h; rcases h with ⟨rLegS, s6, h6, h⟩; have ⟨h6T, hSim6⟩ := sim_loadU64 hSim5 hLS.1 hLS.2.1 hLS.2.2.2 h6
  have ⟨hRq2, h⟩ := bind_require_ok h
  have ⟨hRq3, h⟩ := bind_require_ok h
  have hS6Eq : s6 = s := ((loadU64_ok_iff ..).mp h6).2.trans (((loadU64_ok_iff ..).mp h5).2.trans
    (((loadU64_ok_iff ..).mp h4).2.trans (((loadU64_ok_iff ..).mp h3).2.trans (((loadU64_ok_iff ..).mp h2).2.trans ((loadU64_ok_iff ..).mp h1).2))))
  have hSp6 : StackRoom s6 112 := hS6Eq ▸ hSp
  rw [bind_ok_iff] at h; rcases h with ⟨adlL', s7, hAdl1, h⟩
  obtain ⟨t7, hAdl1T, hSim7⟩ := sim_deriveAdlU64 hSim6 hBadHi (hSp6.mono (by omega)) hAdl1
  have sf7 := sfp_deriveAdlU64 (hSp6.mono (by omega)) hAdl1
  have hSp7 : StackRoom s7 104 := sf7.1.room_after (need := 104) hSp6
  rw [bind_ok_iff] at h; rcases h with ⟨adlS', s8, hAdl2, h⟩
  obtain ⟨t8, hAdl2T, hSim8⟩ := sim_deriveAdlU64 hSim7 hBadHi (hSp7.mono (by omega)) hAdl2
  have sf8 := sfp_deriveAdlU64 (hSp7.mono (by omega)) hAdl2
  have hSp8 : StackRoom s8 96 := sf8.1.room_after (need := 96) hSp7
  let rLegL' := rLegL - redL
  let rLegS' := rLegS - redS
  have finWrite : ∀ {sa ta : SvmState}, SimAgree (BadAddr mktK f1 f2 s0) stackHi sa ta → StackRoom sa 80 →
      (do
        storeU64 mData MktOff.oiLong (oiL - qty)
        storeU64 mData MktOff.oiShort (oiS - qty)
        storeU64 mData MktOff.rawBasisLong (rMktL - redL)
        storeU64 mData MktOff.rawBasisShort (rMktS - redS)
        storeU64 mData MktOff.adlLong adlL'
        storeU64 mData MktOff.adlShort adlS'
        Program.debitLegRaw mData fLData slotL redL curSlot
        Program.debitLegRaw mData fSData slotS redS curSlot) sa = .ok () s' →
      ∃ t', (do
        storeU64 mData MktOff.oiLong (oiL - qty)
        storeU64 mData MktOff.oiShort (oiS - qty)
        storeU64 mData MktOff.rawBasisLong (rMktL - redL)
        storeU64 mData MktOff.rawBasisShort (rMktS - redS)
        storeU64 mData MktOff.adlLong adlL'
        storeU64 mData MktOff.adlShort adlS'
        Program.debitLegRaw mData fLData slotL redL curSlot
        Program.debitLegRaw mData fSData slotS redS curSlot) ta = .ok () t' ∧
        SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep sa s' 80 ∧ BadSlotPres mktK f1 f2 s0 sa s' := by
    intro sa ta hSimA hSpA hW
    rw [bind_ok_iff] at hW; rcases hW with ⟨_, s10, hw1, hW⟩; obtain ⟨t10, hw1T, hSim10, hSt10, hBp10⟩ := sim_storeU64_bsp hf1 hf2 hSimA hMoL.2.1 hMoL.2.2.1 hw1
    rw [bind_ok_iff] at hW; rcases hW with ⟨_, s11, hw2, hW⟩; obtain ⟨t11, hw2T, hSim11, hSt11, hBp11⟩ := sim_storeU64_bsp hf1 hf2 hSim10 hMoS.2.1 hMoS.2.2.1 hw2
    rw [bind_ok_iff] at hW; rcases hW with ⟨_, s12, hw3, hW⟩; obtain ⟨t12, hw3T, hSim12, hSt12, hBp12⟩ := sim_storeU64_bsp hf1 hf2 hSim11 hMrL.2.1 hMrL.2.2.1 hw3
    rw [bind_ok_iff] at hW; rcases hW with ⟨_, s13, hw4, hW⟩; obtain ⟨t13, hw4T, hSim13, hSt13, hBp13⟩ := sim_storeU64_bsp hf1 hf2 hSim12 hMrS.2.1 hMrS.2.2.1 hw4
    rw [bind_ok_iff] at hW; rcases hW with ⟨_, s14, hw5, hW⟩; obtain ⟨t14, hw5T, hSim14, hSt14, hBp14⟩ := sim_storeU64_bsp hf1 hf2 hSim13 hMaL.2.1 hMaL.2.2.1 hw5
    rw [bind_ok_iff] at hW; rcases hW with ⟨_, s15, hw6, hW⟩; obtain ⟨t15, hw6T, hSim15, hSt15, hBp15⟩ := sim_storeU64_bsp hf1 hf2 hSim14 hMaS.2.1 hMaS.2.2.1 hw6
    have hStW : StackStep sa s15 0 := ((((hSt10.trans hSt11).trans hSt12).trans hSt13).trans hSt14).trans hSt15
    have hBpW : BadSlotPres mktK f1 f2 s0 sa s15 := ((((hBp10.trans hBp11).trans hBp12).trans hBp13).trans hBp14).trans hBp15
    rw [bind_ok_iff] at hW; rcases hW with ⟨_, s16, hDL, hDS⟩
    obtain ⟨t16, hDLT, hSim16, hStDL, hBpDL⟩ := sim_debitLegRaw hm hfL hf1 hf2 h12 hm1 hm2 hFL hLoM hLoFL hBadHi hltL hNotBadL hSim15 (hStW.room_after (need := 40) (hSpA.mono (by omega))) hDL
    obtain ⟨t', hDST, hSim', hStDS, hBpDS⟩ := sim_debitLegRaw hm hfS hf1 hf2 h12 hm1 hm2 hFS hLoM hLoFS hBadHi hltS hNotBadS hSim16 (hStDL.room_after (need := 40) (hStW.room_after (need := 80) hSpA)) hDS
    exact ⟨t', bind_ok_mpr hw1T (bind_ok_mpr hw2T (bind_ok_mpr hw3T (bind_ok_mpr hw4T (bind_ok_mpr hw5T (bind_ok_mpr hw6T (bind_ok_mpr hDLT hDST)))))),
      hSim', hStW.trans (hStDL.trans hStDS), hBpW.trans (hBpDL.trans hBpDS)⟩
  have hStPre : StackStep s s8 16 := hS6Eq ▸ (sf7.1.trans sf8.1)
  have hBpPre : BadSlotPres mktK f1 f2 s0 s s8 := hS6Eq ▸ ((badSlotPres_of_stackOnly hf1 hf2 (sf7.hi hSp6.2)).trans (badSlotPres_of_stackOnly hf1 hf2 (sf8.hi hSp7.2)))
  cases requirePosRemEff
  · simp only [Bool.false_eq_true] at h
    obtain ⟨t', hWT, hSim', hStW, hBpW⟩ := finWrite hSim8 (hSp8.mono (by omega)) h
    exact ⟨t', bind_ok_mpr h1T (bind_ok_mpr h2T (bind_ok_mpr h3T (bind_ok_mpr h4T (bind_ok_mpr (require_unit_ok hRq1)
      (bind_ok_mpr h5T (bind_ok_mpr h6T (bind_ok_mpr (require_unit_ok hRq2) (bind_ok_mpr (require_unit_ok hRq3)
        (bind_ok_mpr hAdl1T (bind_ok_mpr hAdl2T (by simp only [Bool.false_eq_true]; exact hWT))))))))))),
      hSim', stackStep_mono (hStPre.trans hStW) (by omega), hBpPre.trans hBpW⟩
  · simp only [↓reduceIte] at h
    have finS : ∀ {sa ta : SvmState}, SimAgree (BadAddr mktK f1 f2 s0) stackHi sa ta → StackRoom sa 88 →
        (do
          if rLegS - redS > 0 then
            let q ← Math.mulDiv64 (rLegS - redS) adlS' ADL_ONE
            SolanaM.require (q > 0) PErr.invalidParams
          storeU64 mData MktOff.oiLong (oiL - qty)
          storeU64 mData MktOff.oiShort (oiS - qty)
          storeU64 mData MktOff.rawBasisLong (rMktL - redL)
          storeU64 mData MktOff.rawBasisShort (rMktS - redS)
          storeU64 mData MktOff.adlLong adlL'
          storeU64 mData MktOff.adlShort adlS'
          Program.debitLegRaw mData fLData slotL redL curSlot
          Program.debitLegRaw mData fSData slotS redS curSlot) sa = .ok () s' →
        ∃ t', (do
          if rLegS - redS > 0 then
            let q ← Math.mulDiv64 (rLegS - redS) adlS' ADL_ONE
            SolanaM.require (q > 0) PErr.invalidParams
          storeU64 mData MktOff.oiLong (oiL - qty)
          storeU64 mData MktOff.oiShort (oiS - qty)
          storeU64 mData MktOff.rawBasisLong (rMktL - redL)
          storeU64 mData MktOff.rawBasisShort (rMktS - redS)
          storeU64 mData MktOff.adlLong adlL'
          storeU64 mData MktOff.adlShort adlS'
          Program.debitLegRaw mData fLData slotL redL curSlot
          Program.debitLegRaw mData fSData slotS redS curSlot) ta = .ok () t' ∧
          SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep sa s' 88 ∧ BadSlotPres mktK f1 f2 s0 sa s' := by
      intro sa ta hSimA hSpA hS; by_cases hpS : rLegS - redS > 0
      · simp only [hpS, ↓reduceIte] at hS ⊢
        rw [bind_ok_iff] at hS; rcases hS with ⟨q0, sa1, hmd, hS⟩
        obtain ⟨ta1, hmdT, hSimA1⟩ := sim_mulDiv64 hSimA hBadHi (hSpA.mono (by omega)) hmd
        have sf1 := sfp_mulDiv64 (hSpA.mono (by omega)) hmd
        have ⟨hreq, hW⟩ := bind_require_ok hS
        obtain ⟨t', hWT, hSim', hStW, hBpW⟩ := finWrite hSimA1 (sf1.1.room_after (need := 80) hSpA) hW
        exact ⟨t', bind_ok_mpr hmdT (bind_ok_mpr (require_unit_ok hreq) hWT), hSim', sf1.1.trans hStW, (badSlotPres_of_stackOnly hf1 hf2 (sf1.hi hSpA.2)).trans hBpW⟩
      · simp only [hpS, ↓reduceIte] at hS ⊢
        obtain ⟨t', hWT, hSim', hStW, hBpW⟩ := finWrite hSimA (hSpA.mono (by omega)) hS
        exact ⟨t', hWT, hSim', stackStep_mono hStW (by omega), hBpW⟩
    by_cases hpL : rLegL - redL > 0
    · simp only [hpL, ↓reduceIte] at h
      rw [bind_ok_iff] at h; rcases h with ⟨q0, sa1, hmd, h⟩
      obtain ⟨ta1, hmdT, hSimA1⟩ := sim_mulDiv64 hSim8 hBadHi (hSp8.mono (by omega)) hmd
      have sf1 := sfp_mulDiv64 (hSp8.mono (by omega)) hmd
      have ⟨hreq, hS⟩ := bind_require_ok h
      obtain ⟨t', hST, hSim', hStS, hBpS⟩ := finS hSimA1 (sf1.1.room_after (need := 88) hSp8) hS
      exact ⟨t', bind_ok_mpr h1T (bind_ok_mpr h2T (bind_ok_mpr h3T (bind_ok_mpr h4T (bind_ok_mpr (require_unit_ok hRq1)
        (bind_ok_mpr h5T (bind_ok_mpr h6T (bind_ok_mpr (require_unit_ok hRq2) (bind_ok_mpr (require_unit_ok hRq3)
          (bind_ok_mpr hAdl1T (bind_ok_mpr hAdl2T (by simp only [↓reduceIte, hpL]; exact bind_ok_mpr hmdT (bind_ok_mpr (require_unit_ok hreq) hST)))))))))))),
        hSim', hStPre.trans (sf1.1.trans hStS), hBpPre.trans ((badSlotPres_of_stackOnly hf1 hf2 (sf1.hi hSp8.2)).trans hBpS)⟩
    · simp only [hpL, ↓reduceIte] at h
      obtain ⟨t', hST, hSim', hStS, hBpS⟩ := finS hSim8 (hSp8.mono (by omega)) h
      exact ⟨t', bind_ok_mpr h1T (bind_ok_mpr h2T (bind_ok_mpr h3T (bind_ok_mpr h4T (bind_ok_mpr (require_unit_ok hRq1)
        (bind_ok_mpr h5T (bind_ok_mpr h6T (bind_ok_mpr (require_unit_ok hRq2) (bind_ok_mpr (require_unit_ok hRq3)
          (bind_ok_mpr hAdl1T (bind_ok_mpr hAdl2T (by simp only [↓reduceIte, hpL]; exact hST))))))))))),
        hSim', stackStep_mono (hStPre.trans hStS) (by omega), hBpPre.trans hBpS⟩

/-! ### Chunk B: Leaf/MetaPres Helpers, Freshness Simulation, `sim_tradeCore`, `sim_tradeNettedCore` -/

private theorem sfp_computeMarginReq {eff mark bps q : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : Program.computeMarginReq eff mark bps s = .ok q s') : StackFramePres s s' 16 := by
  unfold Program.computeMarginReq at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, rfl⟩; exact StackFramePres.refl _ 16
  · rw [bind_ok_iff] at hNz; rcases hNz with ⟨r1, s1, h1, h2⟩
    have sf1 := sfp_mulDiv64Ceil (hSp.mono (by omega)) h1
    exact sf1.trans (sfp_mulDiv64Ceil (sf1.1.room_after (need := 8) hSp) h2)

private theorem sfp_postAdlRawAddU64 {qty oiSide rawSide q : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Program.postAdlRawAddU64 qty oiSide rawSide s = .ok q s') : StackFramePres s s' 8 := by
  unfold Program.postAdlRawAddU64 at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, rfl⟩; exact StackFramePres.refl _ 8
  · have ⟨_, hNz⟩ := bind_require_ok hNz
    rcases ite_sol_cases hNz with hEq | hNe
    · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, rfl⟩; exact StackFramePres.refl _ 8
    · have ⟨_, hNe⟩ := bind_require_ok hNe
      rw [bind_ok_iff] at hNe; rcases hNe with ⟨_, s1, hMd, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
      exact sfp_mulDiv64 hSp hMd

private theorem sfp_getClockSlot {curSlot : UInt64} {s s' : SvmState} (hSp : StackRoom s 41)
    (h : Program.getClockSlot s = .ok curSlot s') : StackFramePres s s' 40 := by
  have h40u : (40 : UInt64).toNat = 40 := rfl
  have h40 : 40 ≤ s.stackSp.toNat := by have := hSp.1; omega
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by rw [h40u]; exact h40)
  have hNe : s.stackSp - 40 ≠ 0 := fun h0 => by
    have : (s.stackSp - 40).toNat = 0 := by rw [h0]; rfl
    have := hSp.1; omega
  have hS := (prog_getClockSlot_ok_iff_leanSVM curSlot s s').mp h
  have ⟨_, hSp', hMem⟩ := getClockSlot_ok_spec curSlot s s' h40 hNe hS
  have hSl : s'.slot = s.slot := (do_getSlot_ok (by have := hSp.1; omega) hSp.2 hS).2.1
  exact ⟨by unfold StackStep; rw [hSp', hSubNat]; omega,
    fun x hx => hMem x (fun hin => by unfold inSpan at hin; rw [hSubNat, h40u] at hin; omega), hSl⟩

private theorem sim_loadU32 {Bad : UInt64 → Prop} {stackHi p off : Ptr} {s t s' : SvmState} {v : UInt32}
    (hSim : SimAgree Bad stackHi s t) (hp1 : stackHi.toNat ≤ (p + off).toNat) (hp2 : (p + off).toNat + 4 ≤ 2 ^ 64)
    (hNB : ∀ x, inSpan (p + off) 4 x → ¬ Bad x) (h : loadU32 p off s = .ok v s') :
    loadU32 p off t = .ok v t ∧ SimAgree Bad stackHi s' t := by
  rw [loadU32_ok_iff] at h; rcases h with ⟨hv, rfl⟩
  have hE := readU32_eq_of_memEqRange hp2 fun x hx => hSim.mem x (Nat.le_trans hp1 hx.1) (hNB x hx)
  exact ⟨(loadU32_ok_iff ..).mpr ⟨hv.trans hE.symm, rfl⟩, hSim⟩

private theorem sim_rawLoadU8 {Bad : UInt64 → Prop} {stackHi p : Ptr} {s t s' : SvmState} {v : UInt8}
    (hSim : SimAgree Bad stackHi s t) (hp1 : stackHi.toNat ≤ p.toNat) (hNB : ¬ Bad p)
    (h : rawLoadU8 p s = .ok v s') : rawLoadU8 p t = .ok v t ∧ s' = s := by
  rw [rawLoadU8_ok_iff] at h; rcases h with ⟨hv, rfl⟩
  exact ⟨(rawLoadU8_ok_iff ..).mpr ⟨hv.trans (hSim.readU8_eq hp1 hNB).symm, rfl⟩, rfl⟩

private theorem sim_rawLoadU64 {Bad : UInt64 → Prop} {stackHi p : Ptr} {s t s' : SvmState} {v : UInt64}
    (hSim : SimAgree Bad stackHi s t) (hp1 : stackHi.toNat ≤ p.toNat) (hp2 : p.toNat + 8 ≤ 2 ^ 64)
    (hNB : ∀ x, inSpan p 8 x → ¬ Bad x) (h : rawLoadU64 p s = .ok v s') :
    rawLoadU64 p t = .ok v t ∧ s' = s := by
  rw [rawLoadU64_ok_iff] at h; rcases h with ⟨hv, rfl⟩
  exact ⟨(rawLoadU64_ok_iff ..).mpr ⟨hv.trans (hSim.readU64_eq hp1 hp2 hNB).symm, rfl⟩, rfl⟩

private theorem sim_pubkeyEq {Bad : UInt64 → Prop} {stackHi p1 p2 : Ptr} {s t s' : SvmState} {b : Bool}
    (hSim : SimAgree Bad stackHi s t)
    (h1a : stackHi.toNat ≤ p1.toNat) (h1b : p1.toNat + 32 ≤ 2 ^ 64) (h1NB : ∀ x, inSpan p1 32 x → ¬ Bad x)
    (h2a : stackHi.toNat ≤ p2.toNat) (h2b : p2.toNat + 32 ≤ 2 ^ 64) (h2NB : ∀ x, inSpan p2 32 x → ¬ Bad x)
    (h : pubkeyEq p1 p2 s = .ok b s') : pubkeyEq p1 p2 t = .ok b t ∧ s' = s := by
  rw [pubkeyEq_ok_iff] at h ⊢; rcases h with ⟨hb, rfl⟩
  rw [hSim.readPubkey_eq h1a h1b h1NB, hSim.readPubkey_eq h2a h2b h2NB]; exact ⟨⟨hb, rfl⟩, rfl⟩

private theorem sim_progRequireKeyEq {Bad : UInt64 → Prop} {stackHi p1 p2 err : Ptr} {s t s' : SvmState}
    (hSim : SimAgree Bad stackHi s t)
    (h1a : stackHi.toNat ≤ p1.toNat) (h1b : p1.toNat + 32 ≤ 2 ^ 64) (h1NB : ∀ x, inSpan p1 32 x → ¬ Bad x)
    (h2a : stackHi.toNat ≤ p2.toNat) (h2b : p2.toNat + 32 ≤ 2 ^ 64) (h2NB : ∀ x, inSpan p2 32 x → ¬ Bad x)
    (h : Program.requireKeyEq p1 p2 err s = .ok () s') : Program.requireKeyEq p1 p2 err t = .ok () t ∧ s' = s := by
  rw [prog_requireKeyEq_ok_iff] at h ⊢; rcases h with ⟨hk, rfl⟩
  rw [hSim.readPubkey_eq h1a h1b h1NB, hSim.readPubkey_eq h2a h2b h2NB]; exact ⟨⟨hk, rfl⟩, rfl⟩

private theorem sim_checkOracleFresh {Bad : UInt64 → Prop} {stackHi mData curSlot : Ptr} {s t s' : SvmState}
    (hm : MktPtrValid mData) (hLoM : stackHi.toNat ≤ mData.toNat) (hNB : ∀ x, inSpan mData MktOff.size x → ¬ Bad x)
    (hSim : SimAgree Bad stackHi s t) (h : Program.checkOracleFresh mData curSlot s = .ok () s') :
    Program.checkOracleFresh mData curSlot t = .ok () t ∧ s' = s := by
  have mkM : ∀ {o : UInt64}, o.toNat + 8 ≤ MktOff.size.toNat →
      stackHi.toNat ≤ (mData + o).toNat ∧ (mData + o).toNat + 8 ≤ 2 ^ 64 ∧ (∀ x, inSpan (mData + o) 8 x → ¬ Bad x) := fun {o} ho =>
    ⟨by rw [u64_add_toNat_noWrap (by have := hm.2; omega)]; omega,
     by have := hm.2; rw [u64_add_toNat_noWrap (by omega)]; omega, fun x hx => hNB x (hm.inSpan_sub ho hx)⟩
  have hM1 := mkM (o := MktOff.lastOracleSlot) (by decide)
  have hM2 := mkM (o := MktOff.maxStaleness) (by decide)
  unfold Program.checkOracleFresh at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨ls, s1, h1, h⟩; have ⟨h1T, _⟩ := sim_loadU64 hSim hM1.1 hM1.2.1 hM1.2.2 h1
  have hS1Eq : s1 = s := ((loadU64_ok_iff ..).mp h1).2
  rw [bind_ok_iff] at h; rcases h with ⟨ms, s2, h2, hReq⟩; have ⟨h2T, _⟩ := sim_loadU64 (hS1Eq ▸ hSim) hM2.1 hM2.2.1 hM2.2.2 h2
  have hS2Eq : s2 = s := ((loadU64_ok_iff ..).mp h2).2.trans hS1Eq
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hc, hEq⟩
  exact ⟨bind_ok_mpr h1T (bind_ok_mpr h2T (require_unit_ok hc)), hEq.trans hS2Eq⟩

def DataSpan (dData mData f1 f2 x : Ptr) : Prop :=
  inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan f1 PflOff.size x ∨ inSpan f2 PflOff.size x

private def MetaPres (dData mData f1 f2 : Ptr) (s s' : SvmState) : Prop :=
  s'.stackSp.toNat ≤ s.stackSp.toNat ∧
  ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → ¬ DataSpan dData mData f1 f2 x → s'.mem x = s.mem x

private theorem MetaPres.refl (dData mData f1 f2 : Ptr) (s : SvmState) : MetaPres dData mData f1 f2 s s :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

private theorem MetaPres.trans {dData mData f1 f2 : Ptr} {s1 s2 s3 : SvmState}
    (h1 : MetaPres dData mData f1 f2 s1 s2) (h2 : MetaPres dData mData f1 f2 s2 s3) :
    MetaPres dData mData f1 f2 s1 s3 :=
  ⟨Nat.le_trans h2.1 h1.1, fun x hx hND => (h2.2 x (Nat.le_trans h1.1 hx) hND).trans (h1.2 x hx hND)⟩

private theorem MetaPres.of_sfp (dData mData : Ptr) {f1 f2 : Ptr} {s s' : SvmState} {n : Nat}
    (h : StackFramePres s s' n) : MetaPres dData mData f1 f2 s s' := ⟨h.1.2, fun x hx _ => h.2.1 x hx⟩

private theorem addU64At_stackSp {p off delta : Ptr} {s s' : SvmState}
    (h : Program.addU64At p off delta s = .ok () s') : s'.stackSp = s.stackSp := by
  unfold Program.addU64At at h; rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, h2, h3⟩; unfold checkedAdd64 at h2
  have ⟨_, hP⟩ := bind_require_ok h2; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
  rw [(storeU64_ok_iff ..).mp h3, ((loadU64_ok_iff ..).mp h1).2]; rfl

private theorem subU64At_stackSp {p off delta : Ptr} {s s' : SvmState}
    (h : Program.subU64At p off delta s = .ok () s') : s'.stackSp = s.stackSp := by
  unfold Program.subU64At at h; rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, h2, h3⟩; unfold checkedSub64 at h2
  have ⟨_, hP⟩ := bind_require_ok h2; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
  rw [(storeU64_ok_iff ..).mp h3, ((loadU64_ok_iff ..).mp h1).2]; rfl

private theorem MetaPres.of_writeU8 {dData mData f1 f2 p : Ptr} {v : UInt8} {s s' : SvmState}
    (hIn : DataSpan dData mData f1 f2 p) (h : s' = s.writeU8 p v) : MetaPres dData mData f1 f2 s s' :=
  ⟨by rw [h]; exact Nat.le_refl _, fun x _ hND => by rw [h]; exact mem_writeU8_ne s p x v (fun he => hND (he ▸ hIn))⟩

private theorem MetaPres.of_writeU64 {dData mData f1 f2 p v : Ptr} {s s' : SvmState}
    (hp2 : p.toNat + 8 ≤ 2 ^ 64) (hIn : ∀ x, inSpan p 8 x → DataSpan dData mData f1 f2 x)
    (h : s' = s.writeU64 p v) : MetaPres dData mData f1 f2 s s' :=
  ⟨by rw [h]; exact Nat.le_refl _, fun x _ hND => by rw [h]; exact mem_writeU64_outside_span s p x v hp2 (fun hin => hND (hIn x hin))⟩

private theorem mp_storeU8 {dData mData f1 f2 p off : Ptr} {v : UInt8} {s s' : SvmState}
    (hIn : DataSpan dData mData f1 f2 (p + off)) (h : storeU8 p off v s = .ok () s') :
    MetaPres dData mData f1 f2 s s' := MetaPres.of_writeU8 hIn ((storeU8_ok_iff ..).mp h)

private theorem mp_storeU64 {dData mData f1 f2 p off v : Ptr} {s s' : SvmState}
    (hp2 : (p + off).toNat + 8 ≤ 2 ^ 64) (hIn : ∀ x, inSpan (p + off) 8 x → DataSpan dData mData f1 f2 x)
    (h : storeU64 p off v s = .ok () s') : MetaPres dData mData f1 f2 s s' :=
  MetaPres.of_writeU64 hp2 hIn ((storeU64_ok_iff ..).mp h)

private theorem mp_addU64At {dData mData f1 f2 p off delta : Ptr} {s s' : SvmState}
    (hp2 : (p + off).toNat + 8 ≤ 2 ^ 64) (hIn : ∀ x, inSpan (p + off) 8 x → DataSpan dData mData f1 f2 x)
    (h : Program.addU64At p off delta s = .ok () s') : MetaPres dData mData f1 f2 s s' := by
  unfold Program.addU64At at h; rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨nv, s2, h2, h3⟩; unfold checkedAdd64 at h2
  have ⟨_, hP⟩ := bind_require_ok h2; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
  exact MetaPres.of_writeU64 hp2 hIn (by rw [(storeU64_ok_iff ..).mp h3, ((loadU64_ok_iff ..).mp h1).2])

private theorem mp_subU64At {dData mData f1 f2 p off delta : Ptr} {s s' : SvmState}
    (hp2 : (p + off).toNat + 8 ≤ 2 ^ 64) (hIn : ∀ x, inSpan (p + off) 8 x → DataSpan dData mData f1 f2 x)
    (h : Program.subU64At p off delta s = .ok () s') : MetaPres dData mData f1 f2 s s' := by
  unfold Program.subU64At at h; rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨nv, s2, h2, h3⟩; unfold checkedSub64 at h2
  have ⟨_, hP⟩ := bind_require_ok h2; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
  exact MetaPres.of_writeU64 hp2 hIn (by rw [(storeU64_ok_iff ..).mp h3, ((loadU64_ok_iff ..).mp h1).2])

private theorem dataSpanD {dData mData f1 f2 : Ptr} (hd : DexPtrValid dData) {o w : UInt64}
    (ho : o.toNat + w.toNat ≤ DexOff.size.toNat) {x : Ptr} (hx : inSpan (dData + o) w x) :
    DataSpan dData mData f1 f2 x := Or.inl (hd.inSpan_sub ho hx)

private theorem dataSpanM {dData mData f1 f2 : Ptr} (hm : MktPtrValid mData) {o w : UInt64}
    (ho : o.toNat + w.toNat ≤ MktOff.size.toNat) {x : Ptr} (hx : inSpan (mData + o) w x) :
    DataSpan dData mData f1 f2 x := Or.inr (Or.inl (hm.inSpan_sub ho hx))

private theorem dataSpanF {dData mData fData f1 f2 : Ptr} (hf : PflPtrValid fData) (hF : fData = f1 ∨ fData = f2)
    {o w : UInt64} (ho : o.toNat + w.toNat ≤ PflOff.size.toNat) {x : Ptr} (hx : inSpan (fData + o) w x) :
    DataSpan dData mData f1 f2 x :=
  by rcases hF with rfl | rfl; exact Or.inr (Or.inr (Or.inl (hf.inSpan_sub ho hx))); exact Or.inr (Or.inr (Or.inr (hf.inSpan_sub ho hx)))

private theorem dataSpanL {dData mData fData f1 f2 slotIdx : Ptr} (hf : PflPtrValid fData) (hF : fData = f1 ∨ fData = f2)
    (hlt : slotIdx.toNat < 8) {o w : UInt64} (ho : o.toNat + w.toNat ≤ 104) {x : Ptr}
    (hx : inSpan (Program.legPtrAt fData slotIdx + o) w x) : DataSpan dData mData f1 f2 x :=
  have hSub := legPtrAt_inSpan_pfl hf hlt ((legPtrAt_spanValid hf hlt).inSpan_sub (by have : PflOff.legStride.toNat = 104 := rfl; omega) hx)
  by rcases hF with rfl | rfl; exact Or.inr (Or.inr (Or.inl hSub)); exact Or.inr (Or.inr (Or.inr hSub))

private theorem in1_self {p : Ptr} (_hp : p.toNat + 1 ≤ 2 ^ 64) : inSpan p 1 p :=
  ⟨Nat.le_refl _, by rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩

private theorem mp_legEffectiveQty {mData lp : Ptr} {q : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Program.legEffectiveQty mData lp s = .ok q s') : StackFramePres s s' 8 := by
  unfold Program.legEffectiveQty at h; have h := bind_loadU8_ok h; have h := bind_loadU64_ok h
  rcases ite_sol_cases h with hZ | hNz
  · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact StackFramePres.refl _ 8
  · have hNz := bind_loadU64_ok hNz; exact sfp_mulDiv64 hSp hNz

private theorem mp_syncLegMargins {dData mData fData f1 f2 slotIdx curSlot : Ptr} {s s' : SvmState}
    (hf : PflPtrValid fData) (hF : fData = f1 ∨ fData = f2) (hlt : slotIdx.toNat < 8) (hSp : StackRoom s 40)
    (h : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    MetaPres dData mData f1 f2 s s' ∧ StackStep s s' 40 := by
  have hLpV := legPtrAt_spanValid hf hlt
  have h1L := fun {o : UInt64} (ho : o.toNat + 1 ≤ 104) =>
    in1_self (hLpV.off_noWrap (off := o) (w := 1) (by have : PflOff.legStride.toNat = 104 := rfl; omega) (by decide)).2.1
  have hNW8L := fun {o : UInt64} (ho : o.toNat + 8 ≤ 104) =>
    (hLpV.off_noWrap (off := o) (w := 8) (by have : PflOff.legStride.toNat = 104 := rfl; omega) (by decide)).2.1
  have hNW8F := fun {o : UInt64} (ho : o.toNat + 8 ≤ PflOff.size.toNat) => (hf.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  unfold Program.syncLegMargins at h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU8_ok h; have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨eff, s1, hE, h⟩; have sf1 := mp_legEffectiveQty (hSp.mono (by omega)) hE
  have hSp1 := sf1.1.room_after (need := 32) hSp
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨nm0, s2, hMm, h⟩; have sf2 := sfp_computeMarginWithFloor (hSp1.mono (by omega)) hMm
  have hSp2 := sf2.1.room_after (need := 16) hSp1
  have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨ni0, s3, hIm, h⟩; have sf3 := sfp_computeMarginWithFloor hSp2 hIm
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, sa1, w1, h⟩; have m1 : MetaPres dData mData f1 f2 s3 sa1 := mp_storeU64 (hNW8F (by decide)) (fun _ hx => dataSpanF hf hF (by decide) hx) w1
  rw [bind_ok_iff] at h; rcases h with ⟨_, sa2, w2, h⟩; have m2 : MetaPres dData mData f1 f2 sa1 sa2 := mp_storeU64 (hNW8F (by decide)) (fun _ hx => dataSpanF hf hF (by decide) hx) w2
  rw [bind_ok_iff] at h; rcases h with ⟨_, sa3, w3, h⟩; have m3 : MetaPres dData mData f1 f2 sa2 sa3 := mp_storeU64 (hNW8L (by decide)) (fun _ hx => dataSpanL hf hF hlt (by decide) hx) w3
  rw [bind_ok_iff] at h; rcases h with ⟨_, sa4, w4, h⟩; have m4 : MetaPres dData mData f1 f2 sa3 sa4 := mp_storeU64 (hNW8L (by decide)) (fun _ hx => dataSpanL hf hF hlt (by decide) hx) w4
  rw [bind_ok_iff] at h; rcases h with ⟨_, sa5, w5, h⟩; have m5 : MetaPres dData mData f1 f2 sa4 sa5 := mp_storeU64 (hNW8L (by decide)) (fun _ hx => dataSpanL hf hF hlt (by decide) hx) w5
  rw [bind_ok_iff] at h; rcases h with ⟨_, sa6, w6, h⟩; have m6 : MetaPres dData mData f1 f2 sa5 sa6 := mp_storeU8 (dataSpanL hf hF hlt (by decide) (h1L (by decide))) w6
  have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨_, sa7, w7, h⟩; have m7 : MetaPres dData mData f1 f2 sa6 sa7 := mp_storeU8 (dataSpanL hf hF hlt (by decide) (h1L (by decide))) w7
  have h := bind_loadU64_ok h
  have m8 : MetaPres dData mData f1 f2 sa7 s' ∧ s'.stackSp = sa7.stackSp := by
    rcases ite_sol_cases h with hGt | hNg
    · rw [bind_ok_iff] at hGt; rcases hGt with ⟨_, sb1, wB1, h⟩; rw [bind_ok_iff] at h; rcases h with ⟨_, sb2, aB2, aB3⟩
      exact ⟨(mp_storeU64 (hNW8L (by decide)) (fun _ hx => dataSpanL hf hF hlt (by decide) hx) wB1).trans
        ((mp_subU64At (hNW8F (by decide)) (fun _ hx => dataSpanF hf hF (by decide) hx) aB2).trans
         (mp_addU64At (hNW8F (by decide)) (fun _ hx => dataSpanF hf hF (by decide) hx) aB3)),
        by have hwsp : sb1.stackSp = sa7.stackSp := by rw [(storeU64_ok_iff ..).mp wB1]; rfl
           rw [addU64At_stackSp aB3, subU64At_stackSp aB2, hwsp]⟩
    · rcases ite_sol_cases hNg with hLt | hNo
      · have hLt := bind_loadU64_ok hLt
        rcases ite_sol_cases hLt with hTop | hNop
        · rw [bind_ok_iff] at hTop; rcases hTop with ⟨_, sb1, wB1, h⟩; rw [bind_ok_iff] at h; rcases h with ⟨_, sb2, aB2, wB3⟩
          exact ⟨(mp_storeU64 (hNW8F (by decide)) (fun _ hx => dataSpanF hf hF (by decide) hx) wB1).trans
            ((mp_addU64At (hNW8F (by decide)) (fun _ hx => dataSpanF hf hF (by decide) hx) aB2).trans
             (mp_storeU64 (hNW8L (by decide)) (fun _ hx => dataSpanL hf hF hlt (by decide) hx) wB3)),
            by have h3sp : s'.stackSp = sb2.stackSp := by rw [(storeU64_ok_iff ..).mp wB3]; rfl
               have h1sp : sb1.stackSp = sa7.stackSp := by rw [(storeU64_ok_iff ..).mp wB1]; rfl
               rw [h3sp, addU64At_stackSp aB2, h1sp]⟩
        · rw [pure_ok_iff] at hNop; rcases hNop with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., rfl⟩
      · rw [pure_ok_iff] at hNo; rcases hNo with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., rfl⟩
  have hsEq : sa7.stackSp = s3.stackSp := by
    rw [(storeU8_ok_iff ..).mp w7, (storeU8_ok_iff ..).mp w6, (storeU64_ok_iff ..).mp w5, (storeU64_ok_iff ..).mp w4, (storeU64_ok_iff ..).mp w3, (storeU64_ok_iff ..).mp w2, (storeU64_ok_iff ..).mp w1]; rfl
  have hStAll : StackStep s s' 40 := by
    have hst := (sf1.1.trans sf2.1).trans sf3.1; unfold StackStep at hst ⊢; rw [m8.2, hsEq]; exact hst
  exact ⟨(((MetaPres.of_sfp dData mData sf1).trans (MetaPres.of_sfp dData mData sf2)).trans (MetaPres.of_sfp dData mData sf3)).trans
    (((((((m1.trans m2).trans m3).trans m4).trans m5).trans m6).trans m7).trans m8.1), hStAll⟩

private theorem mp_creditMarketFromLoser {dData mData f1 f2 capDeb : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (h : Program.creditMarketFromLoser dData mData capDeb s = .ok () s') :
    MetaPres dData mData f1 f2 s s' ∧ s'.stackSp = s.stackSp := by
  have hNWD := fun {o : UInt64} (ho : o.toNat + 8 ≤ DexOff.size.toNat) => (hd.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNWM := fun {o : UInt64} (ho : o.toNat + 8 ≤ MktOff.size.toNat) => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  unfold Program.creditMarketFromLoser at h; have h := bind_loadU64_ok h
  rcases do_if3_bind_jp_ok h with ⟨s1, hPre, hB⟩
  have ⟨mA, sA⟩ : MetaPres dData mData f1 f2 s s1 ∧ s1.stackSp = s.stackSp := by
    rcases ite_sol_cases hPre with hP | hZ
    · rw [bind_ok_iff] at hP; rcases hP with ⟨_, sa1, a1, hP⟩; rw [bind_ok_iff] at hP; rcases hP with ⟨_, sa2, a2, hP⟩
      rw [bind_ok_iff] at hP; rcases hP with ⟨_, sa3, a3, hP⟩; have hP := bind_loadU64_ok hP
      exact ⟨((mp_subU64At (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) a1).trans
        (mp_addU64At (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) a2)).trans
        ((mp_addU64At (hNWD (by decide)) (fun _ hx => dataSpanD hd (by decide) hx) a3).trans
         (mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) hP)),
        by have hw4sp : s1.stackSp = sa3.stackSp := by rw [(storeU64_ok_iff ..).mp hP]; rfl
           rw [hw4sp, addU64At_stackSp a3, addU64At_stackSp a2, subU64At_stackSp a1]⟩
    · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., rfl⟩
  rcases ite_sol_cases hB with hTr | hNz
  · rw [bind_ok_iff] at hTr; rcases hTr with ⟨_, s2, a1, a2⟩
    exact ⟨mA.trans ((mp_addU64At (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) a1).trans
      (mp_addU64At (hNWD (by decide)) (fun _ hx => dataSpanD hd (by decide) hx) a2)),
      by rw [addU64At_stackSp a2, addU64At_stackSp a1, sA]⟩
  · rw [pure_ok_iff] at hNz; rcases hNz with ⟨_, rfl⟩; exact ⟨mA, sA⟩

private theorem mp_realizeWinnerPnl {dData mData fData f1 f2 posPnl q : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hF : fData = f1 ∨ fData = f2)
    (hSp : StackRoom s 8) (h : Program.realizeWinnerPnl dData mData fData posPnl s = .ok q s') :
    MetaPres dData mData f1 f2 s s' ∧ StackStep s s' 8 := by
  have hNWD := fun {o : UInt64} (ho : o.toNat + 8 ≤ DexOff.size.toNat) => (hd.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNWM := fun {o : UInt64} (ho : o.toNat + 8 ≤ MktOff.size.toNat) => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNWF := fun {o : UInt64} (ho : o.toNat + 8 ≤ PflOff.size.toNat) => (hf.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have mpRF : ∀ {pp rp tp av : UInt64} {sa sb : SvmState},
      Program.realizeFrontedPnl dData mData fData pp rp tp av sa = .ok q sb →
      MetaPres dData mData f1 f2 sa sb ∧ sb.stackSp = sa.stackSp := fun {pp rp tp av sa sb} hr => by
    unfold Program.realizeFrontedPnl at hr
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hr with ⟨_, _, hr⟩
    rcases ite_sol_cases hr with hT | hF'
    · rcases do_if2_jp_ok hT with ⟨s1, hPre1, hT⟩
      have ⟨m1, sp1⟩ : MetaPres dData mData f1 f2 sa s1 ∧ s1.stackSp = sa.stackSp := by
        rcases ite_sol_cases hPre1 with hR | hZ
        · rw [bind_ok_iff] at hR; rcases hR with ⟨_, sa1, a1, a2⟩
          exact ⟨(mp_subU64At (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) a1).trans
            (mp_subU64At (hNWD (by decide)) (fun _ hx => dataSpanD hd (by decide) hx) a2),
            by rw [subU64At_stackSp a2, subU64At_stackSp a1]⟩
        · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., rfl⟩
      dsimp only at hT
      rcases do_if3_bind_jp_ok hT with ⟨s2, hPre2, hT⟩
      have ⟨m2, sp2⟩ : MetaPres dData mData f1 f2 s1 s2 ∧ s2.stackSp = s1.stackSp := by
        rcases ite_sol_cases hPre2 with hIns | hZ
        · rw [bind_ok_iff] at hIns; rcases hIns with ⟨_, sa1, a1, hIns⟩; rw [bind_ok_iff] at hIns; rcases hIns with ⟨_, sa2, a2, hIns⟩
          rw [bind_ok_iff] at hIns; rcases hIns with ⟨_, sa3, a3, hIns⟩; have hIns := bind_loadU64_ok hIns
          exact ⟨((mp_subU64At (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) a1).trans
            (mp_subU64At (hNWD (by decide)) (fun _ hx => dataSpanD hd (by decide) hx) a2)).trans
            ((mp_addU64At (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) a3).trans
             (mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) hIns)),
            by have hw4sp : s2.stackSp = sa3.stackSp := by rw [(storeU64_ok_iff ..).mp hIns]; rfl
               rw [hw4sp, addU64At_stackSp a3, subU64At_stackSp a2, subU64At_stackSp a1]⟩
        · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., rfl⟩
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, s3, a1, hT⟩; rw [bind_ok_iff] at hT; rcases hT with ⟨_, s4, a2, hT⟩
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, s5, a3, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
      exact ⟨m1.trans (m2.trans ((mp_addU64At (hNWF (by decide)) (fun _ hx => dataSpanF hf hF (by decide) hx) a1).trans
        ((mp_addU64At (hNWD (by decide)) (fun _ hx => dataSpanD hd (by decide) hx) a2).trans
         (mp_subU64At (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) a3)))),
        by rw [subU64At_stackSp a3, addU64At_stackSp a2, addU64At_stackSp a1, sp2, sp1]⟩
    · rw [pure_ok_iff] at hF'; rcases hF' with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., rfl⟩
  unfold Program.realizeWinnerPnl at h
  rcases ite_sol_cases h with hZ | hNz
  · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., StackStep.refl _ 8⟩
  · have hNz := bind_loadU64_ok hNz; have hNz := bind_loadU64_ok hNz; have hNz := bind_loadU8_ok hNz
    rcases ite_sol_cases hNz with hSt | hAct
    · rw [pure_ok_iff] at hSt; rcases hSt with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., StackStep.refl _ 8⟩
    · rcases ite_sol_cases hAct with hRp | hNoRp
      · rw [bind_ok_iff] at hRp; rcases hRp with ⟨_, s1, a1, hRp⟩; rw [bind_ok_iff] at hRp; rcases hRp with ⟨_, s2, a2, hRp⟩
        rw [bind_ok_iff] at hRp; rcases hRp with ⟨_, s3, a3, hRp⟩; rw [bind_ok_iff] at hRp; rcases hRp with ⟨_, s4, a4, hRp⟩
        rw [bind_ok_iff] at hRp; rcases hRp with ⟨_, s5, a5, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
        have mAll := (mp_subU64At (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) a1).trans
          ((mp_subU64At (hNWD (by decide)) (fun _ hx => dataSpanD hd (by decide) hx) a2).trans
          ((mp_addU64At (hNWF (by decide)) (fun _ hx => dataSpanF hf hF (by decide) hx) a3).trans
          ((mp_addU64At (hNWD (by decide)) (fun _ hx => dataSpanD hd (by decide) hx) a4).trans
           (mp_subU64At (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) a5))))
        exact ⟨mAll, stackStep_mono (stackStep_of_spEq (by rw [subU64At_stackSp a5, addU64At_stackSp a4, addU64At_stackSp a3, subU64At_stackSp a2, subU64At_stackSp a1])) (by omega)⟩
      · have hNoRp := bind_loadU16_ok hNoRp
        rcases ite_sol_cases hNoRp with hMfb | hZ'
        · have hMfb := bind_loadU64_ok hMfb; have hMfb := bind_loadU64_ok hMfb
          rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMfb with ⟨_, _, hMfb⟩
          rcases ite_sol_cases hMfb with hDen | hNden
          · have ⟨mR, spR⟩ := mpRF hDen; exact ⟨mR, stackStep_mono (stackStep_of_spEq spR) (by omega)⟩
          · rw [bind_ok_iff] at hNden; rcases hNden with ⟨_, s1, hMd, hRf⟩
            have sf1 := sfp_mulDiv64 hSp hMd; have ⟨mR, spR⟩ := mpRF hRf
            exact ⟨(MetaPres.of_sfp dData mData sf1).trans mR, ⟨by rw [spR]; exact sf1.1.1, by rw [spR]; exact sf1.1.2⟩⟩
        · rw [pure_ok_iff] at hZ'; rcases hZ' with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., StackStep.refl _ 8⟩

private theorem mp_settleAndRefreshLeg_noBk {dData mData fData f1 f2 slotIdx curSlot q : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hF : fData = f1 ∨ fData = f2)
    (hlt : slotIdx.toNat < 8) (hSp : StackRoom s 56)
    (h : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false s = .ok q s') :
    MetaPres dData mData f1 f2 s s' ∧ StackStep s s' 56 := by
  have hLpV := legPtrAt_spanValid hf hlt
  have hNWD := fun {o : UInt64} (ho : o.toNat + 8 ≤ DexOff.size.toNat) => (hd.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNWM := fun {o : UInt64} (ho : o.toNat + 8 ≤ MktOff.size.toNat) => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNWF := fun {o : UInt64} (ho : o.toNat + 8 ≤ PflOff.size.toNat) => (hf.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNWL := fun {o : UInt64} (ho : o.toNat + 8 ≤ 104) => (hLpV.off_noWrap (off := o) (w := 8) (by have : PflOff.legStride.toNat = 104 := rfl; omega) (by decide)).2.1
  have fin : ∀ {pp sh : UInt64} {sa : SvmState}, StackRoom sa 48 →
      (do let pp2 ← Program.realizeWinnerPnl dData mData fData pp; storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl pp2
          Program.syncLegMargins mData fData slotIdx curSlot; pure sh) sa = .ok q s' →
      MetaPres dData mData f1 f2 sa s' ∧ StackStep sa s' 48 := fun {_ _ sa} hSpa hA => by
    have hSpa40 : StackRoom sa 40 := hSpa.mono (by omega)
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, s1, hRw, hA⟩
    obtain ⟨m1, st1⟩ := mp_realizeWinnerPnl hd hm hf hF (hSpa.mono (by omega)) hRw
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, s2, hw, hA⟩; have m2 : MetaPres dData mData f1 f2 s1 s2 := mp_storeU64 (hNWL (by decide)) (fun _ hx => dataSpanL hf hF hlt (by decide) hx) hw
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, s3, hSy, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
    have hwsp : s2.stackSp = s1.stackSp := by rw [(storeU64_ok_iff ..).mp hw]; rfl
    have hSp2 : StackRoom s2 40 := by
      have hR := st1.room_after (need := 40) (hSpa.mono (by omega : 40 + 8 ≤ 48))
      unfold StackRoom at hR ⊢; rwa [hwsp]
    obtain ⟨m3, st3⟩ := mp_syncLegMargins hf hF hlt hSp2 hSy
    exact ⟨m1.trans (m2.trans m3), stackStep_mono ((st1.trans (stackStep_of_spEq hwsp)).trans st3) (by omega)⟩
  unfold Program.settleAndRefreshLeg at h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases ite_sol_cases h with hA | hF'
  · have hA := bind_loadU64_ok hA; have hA := bind_loadU64_ok hA
    rcases ite_sol_cases hA with hG | hNg
    · rw [bind_ok_iff] at hG; rcases hG with ⟨_, s1, hMd, hG⟩; have sf1 := sfp_mulDiv64Sat (hSp.mono (by omega)) hMd
      rw [bind_ok_iff] at hG; rcases hG with ⟨_, s2, hCr, hG⟩
      have mCr : MetaPres dData mData f1 f2 s1 s2 ∧ s2.stackSp = s1.stackSp := by
        unfold Program.creditSatGain at hCr; have hCr := bind_loadU64_ok hCr; rw [bind_ok_iff] at hCr; rcases hCr with ⟨_, s2', hW, hP⟩
        rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact ⟨mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) hW, (storeU64_ok_iff ..).mp hW ▸ rfl⟩
      rw [bind_ok_iff] at hG; rcases hG with ⟨_, s3, hWe, hFin⟩
      have mWe : MetaPres dData mData f1 f2 s2 s3 := mp_storeU64 (hNWL (by decide)) (fun _ hx => dataSpanL hf hF hlt (by decide) hx) hWe
      have hwsp3 : s3.stackSp = s2.stackSp := by rw [(storeU64_ok_iff ..).mp hWe]; rfl
      have hSp3 : StackRoom s3 48 := by
        have hR := sf1.1.room_after (need := 48) hSp
        unfold StackRoom at hR ⊢; rwa [hwsp3, mCr.2]
      obtain ⟨mF, stF⟩ := fin hSp3 hFin
      exact ⟨((MetaPres.of_sfp dData mData sf1).trans mCr.1).trans (mWe.trans mF),
        sf1.1.trans ((stackStep_of_spEq (mCr.2.symm ▸ (storeU64_ok_iff ..).mp hWe ▸ rfl)).trans stF)⟩
    · rcases ite_sol_cases hNg with hLt | hEq
      · rw [bind_ok_iff] at hLt; rcases hLt with ⟨_, s1, hMd, hLt⟩; have sf1 := sfp_mulDiv64CeilSat (hSp.mono (by omega)) hMd
        rw [bind_ok_iff] at hLt; rcases hLt with ⟨⟨pp', sf'⟩, s2, hFw, hLt⟩
        have mFw : sf' = 0 ∧ MetaPres dData mData f1 f2 s1 s2 ∧ s2.stackSp = s1.stackSp := by
          unfold Program.settleFirewallLoss at hFw
          rcases do_if_jp_ok hFw with ⟨sa1, hS1, hFw⟩
          have ⟨ma1, spa1⟩ : MetaPres dData mData f1 f2 s1 sa1 ∧ sa1.stackSp = s1.stackSp := by
            rcases ite_sol_cases hS1 with hR | hZ
            · exact ⟨mp_subU64At (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) hR, subU64At_stackSp hR⟩
            · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., rfl⟩
          dsimp only at hFw; have hFw := bind_loadU64_ok hFw
          rcases do_if_jp_ok hFw with ⟨sa2, hS2, hFw⟩
          have ⟨ma2, spa2⟩ : MetaPres dData mData f1 f2 sa1 sa2 ∧ sa2.stackSp = sa1.stackSp := by
            rcases ite_sol_cases hS2 with hR | hZ
            · exact ⟨mp_storeU64 (hNWF (by decide)) (fun _ hx => dataSpanF hf hF (by decide) hx) hR, by rw [(storeU64_ok_iff ..).mp hR]; rfl⟩
            · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., rfl⟩
          have hFw := bind_loadU64_ok hFw
          rcases do_if2_jp_ok hFw with ⟨sa3, hS3, hFw⟩
          have ⟨ma3, spa3⟩ : MetaPres dData mData f1 f2 sa2 sa3 ∧ sa3.stackSp = sa2.stackSp := by
            rcases ite_sol_cases hS3 with hR | hZ
            · rw [bind_ok_iff] at hR; rcases hR with ⟨_, sa2', hw, hs⟩
              exact ⟨(mp_storeU64 (hNWL (by decide)) (fun _ hx => dataSpanL hf hF hlt (by decide) hx) hw).trans
                (mp_subU64At (hNWF (by decide)) (fun _ hx => dataSpanF hf hF (by decide) hx) hs),
                by rw [subU64At_stackSp hs, (storeU64_ok_iff ..).mp hw]; rfl⟩
            · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., rfl⟩
          rw [bind_ok_iff] at hFw; rcases hFw with ⟨sf'', sa4, hWo, hFw⟩
          unfold Program.writeOffShortfall at hWo
          have hWoZ : sf'' = 0 ∧ sa4 = sa3 := by
            rcases ite_sol_cases hWo with h0 | hF''
            · rw [pure_ok_iff] at h0; exact ⟨h0.1, h0.2⟩
            · exfalso; rcases (bind_ok_iff ..).mp hF'' with ⟨_, _, hFail, _⟩; cases hFail
          rcases hWoZ with ⟨hSfZ, hSa4⟩; subst sf''; subst sa4
          rcases do_if2_jp_ok hFw with ⟨sa5, hS4, hP⟩
          have ⟨ma5, spa5⟩ : MetaPres dData mData f1 f2 sa3 sa5 ∧ sa5.stackSp = sa3.stackSp := by
            rcases ite_sol_cases hS4 with hR | hZ
            · rw [bind_ok_iff] at hR; rcases hR with ⟨_, sa4', hSd, hCr⟩
              obtain ⟨mCr, spCr⟩ := mp_creditMarketFromLoser (f1 := f1) (f2 := f2) hd hm hCr
              exact ⟨(mp_subU64At (hNWD (by decide)) (fun _ hx => dataSpanD hd (by decide) hx) hSd).trans mCr,
                by rw [spCr, subU64At_stackSp hSd]⟩
            · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., rfl⟩
          rw [pure_ok_iff] at hP; rcases hP with ⟨hPr, rfl⟩
          exact ⟨(Prod.mk.inj hPr).2, ma1.trans (ma2.trans (ma3.trans ma5)), by rw [spa5, spa3, spa2, spa1]⟩
        rcases mFw with ⟨rfl, mF1, spF1⟩
        simp only [show ((0 : UInt64) > 0) = False from by decide, ↓reduceIte] at hLt
        rw [bind_ok_iff] at hLt; rcases hLt with ⟨_, s3, hWe, hFin⟩
        have mWe : MetaPres dData mData f1 f2 s2 s3 := mp_storeU64 (hNWL (by decide)) (fun _ hx => dataSpanL hf hF hlt (by decide) hx) hWe
        have hSp1_48 : StackRoom s1 48 := sf1.1.room_after (need := 48) hSp
        have hSp2_48 : StackRoom s2 48 := by unfold StackRoom at *; rw [spF1]; exact hSp1_48
        have hwsp : s3.stackSp = s2.stackSp := by rw [(storeU64_ok_iff ..).mp hWe]; rfl
        have hSp3 : StackRoom s3 48 := by unfold StackRoom at *; rw [hwsp]; exact hSp2_48
        obtain ⟨mF, stF⟩ := fin hSp3 hFin
        exact ⟨((MetaPres.of_sfp dData mData sf1).trans mF1).trans (mWe.trans mF),
          sf1.1.trans ((stackStep_of_spEq (hwsp.trans spF1)).trans stF)⟩
      · rw [bind_ok_iff] at hEq; rcases hEq with ⟨_, s1, hWe, hFin⟩
        have mWe : MetaPres dData mData f1 f2 s s1 := mp_storeU64 (hNWL (by decide)) (fun _ hx => dataSpanL hf hF hlt (by decide) hx) hWe
        have hwsp : s1.stackSp = s.stackSp := by rw [(storeU64_ok_iff ..).mp hWe]; rfl
        have hSp48 : StackRoom s 48 := hSp.mono (by omega)
        have hSp1 : StackRoom s1 48 := by unfold StackRoom at *; rw [hwsp]; exact hSp48
        obtain ⟨mF, stF⟩ := fin hSp1 hFin
        exact ⟨mWe.trans mF, stackStep_mono ((stackStep_of_spEq hwsp).trans stF) (by omega)⟩
  · obtain ⟨mF, stF⟩ := fin (hSp.mono (by omega)) hF'
    exact ⟨mF, stackStep_mono stF (by omega)⟩

private theorem mp_applyExecSpread {dData mData fLData fSData f1 f2 qty execPrice : Ptr} {clampSpread : Bool} {s s' : SvmState}
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hFL : fLData = f1 ∨ fLData = f2) (hFS : fSData = f1 ∨ fSData = f2)
    (hSp : StackRoom s 16) (h : Program.applyExecSpread mData fLData fSData qty execPrice clampSpread s = .ok () s') :
    MetaPres dData mData f1 f2 s s' ∧ StackStep s s' 16 := by
  have hNWL := (hfL.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  have hNWS := (hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  have finSpr : ∀ {diff markP : UInt64} {sa : SvmState}, StackRoom sa 8 →
      (do let spread ← Math.mulDiv64Ceil qty diff POS_SCALE
          if spread > 0 then
            if execPrice > markP then do
              let cL ← loadU64 fLData PflOff.capital; SolanaM.require (cL >= spread) PErr.insufficientFunds
              storeU64 fLData PflOff.capital (cL - spread); Program.addU64At fSData PflOff.capital spread
            else do
              let cS ← loadU64 fSData PflOff.capital; SolanaM.require (cS >= spread) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cS - spread); Program.addU64At fLData PflOff.capital spread
          else pure ()) sa = .ok () s' → MetaPres dData mData f1 f2 sa s' ∧ StackStep sa s' 8 := fun hSpa hA => by
    rw [bind_ok_iff] at hA; rcases hA with ⟨spread, s1, hMd, hA⟩; have sf1 := sfp_mulDiv64Ceil hSpa hMd
    rcases ite_sol_cases hA with hP | hZ
    · rcases ite_sol_cases hP with hG | hNg
      · have hG := bind_loadU64_ok hG; have ⟨_, hG⟩ := bind_require_ok hG
        rw [bind_ok_iff] at hG; rcases hG with ⟨_, s2, hw, ha⟩
        exact ⟨(MetaPres.of_sfp dData mData sf1).trans ((mp_storeU64 hNWL (fun _ hx => dataSpanF hfL hFL (by decide) hx) hw).trans
                 (mp_addU64At hNWS (fun _ hx => dataSpanF hfS hFS (by decide) hx) ha)),
               sf1.1.trans (stackStep_of_spEq (by rw [addU64At_stackSp ha, (storeU64_ok_iff ..).mp hw]; rfl))⟩
      · have hNg := bind_loadU64_ok hNg; have ⟨_, hNg⟩ := bind_require_ok hNg
        rw [bind_ok_iff] at hNg; rcases hNg with ⟨_, s2, hw, ha⟩
        exact ⟨(MetaPres.of_sfp dData mData sf1).trans ((mp_storeU64 hNWS (fun _ hx => dataSpanF hfS hFS (by decide) hx) hw).trans
                 (mp_addU64At hNWL (fun _ hx => dataSpanF hfL hFL (by decide) hx) ha)),
               sf1.1.trans (stackStep_of_spEq (by rw [addU64At_stackSp ha, (storeU64_ok_iff ..).mp hw]; rfl))⟩
    · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact ⟨MetaPres.of_sfp dData mData sf1, sf1.1⟩
  unfold Program.applyExecSpread at h
  rcases ite_sol_cases h with hZ | hNz
  · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., StackStep.refl _ 16⟩
  · rw [bind_ok_iff] at hNz; rcases hNz with ⟨markP, s0, hL0, hNz⟩; rw [loadU64_ok_iff] at hL0; rcases hL0 with ⟨rfl, rfl⟩
    rcases ite_sol_cases hNz with hEq | hNe
    · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, rfl⟩; exact ⟨MetaPres.refl .., StackStep.refl _ 16⟩
    · cases clampSpread
      · simp only [Bool.false_eq_true, ↓reduceIte] at hNe; obtain ⟨m, st⟩ := finSpr (hSp.mono (by omega)) hNe
        exact ⟨m, stackStep_mono st (by omega)⟩
      · simp only [↓reduceIte] at hNe; have hNe := bind_loadU64_ok hNe; have hNe := bind_loadU64_ok hNe
        rw [bind_ok_iff] at hNe; rcases hNe with ⟨_, s1, hMd, hNe⟩; have sf1 := sfp_mulDiv64 (hSp.mono (by omega)) hMd
        have ⟨_, hNe⟩ := bind_require_ok hNe; obtain ⟨m, st⟩ := finSpr (sf1.1.room_after (need := 8) hSp) hNe
        exact ⟨(MetaPres.of_sfp dData mData sf1).trans m, sf1.1.trans st⟩

private theorem mp_creditTradeFee {dData mData f1 f2 fee : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (h : Program.creditTradeFee dData mData fee s = .ok () s') :
    MetaPres dData mData f1 f2 s s' ∧ s'.stackSp = s.stackSp := by
  have hNWD := fun {o : UInt64} (ho : o.toNat + 8 ≤ DexOff.size.toNat) => (hd.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNWM := fun {o : UInt64} (ho : o.toNat + 8 ≤ MktOff.size.toNat) => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  unfold Program.creditTradeFee at h; rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, h2, h3⟩
  exact ⟨(mp_subU64At (hNWD (by decide)) (fun _ hx => dataSpanD hd (by decide) hx) h1).trans
    ((mp_addU64At (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) h2).trans
     (mp_addU64At (hNWD (by decide)) (fun _ hx => dataSpanD hd (by decide) hx) h3)),
    by rw [addU64At_stackSp h3, addU64At_stackSp h2, subU64At_stackSp h1]⟩

private theorem mp_creditLegRaw {dData mData fData f1 f2 slotIdx : Ptr} {targetSide : UInt8} {rawAdd curSlot : Ptr} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hF : fData = f1 ∨ fData = f2) (hlt : slotIdx.toNat < 8) (hSp : StackRoom s 40)
    (h : Program.creditLegRaw mData fData slotIdx targetSide rawAdd curSlot s = .ok () s') :
    MetaPres dData mData f1 f2 s s' ∧ StackStep s s' 40 := by
  have hLpV := legPtrAt_spanValid hf hlt
  have h1L := fun {o : UInt64} (ho : o.toNat + 1 ≤ 104) =>
    in1_self (hLpV.off_noWrap (off := o) (w := 1) (by have : PflOff.legStride.toNat = 104 := rfl; omega) (by decide)).2.1
  have hNW8L := fun {o : UInt64} (ho : o.toNat + 8 ≤ 104) =>
    (hLpV.off_noWrap (off := o) (w := 8) (by have : PflOff.legStride.toNat = 104 := rfl; omega) (by decide)).2.1
  have hNWM := fun {o : UInt64} (ho : o.toNat + 8 ≤ MktOff.size.toNat) => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have fin : ∀ {sa : SvmState}, StackRoom sa 40 →
      (do Program.addU64At (Program.legPtrAt fData slotIdx) LegOff.rawBasis rawAdd; Program.syncLegMargins mData fData slotIdx curSlot) sa = .ok () s' →
      MetaPres dData mData f1 f2 sa s' ∧ StackStep sa s' 40 := fun {sa} hSpa hA => by
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, s1, ha, hSy⟩
    have ma : MetaPres dData mData f1 f2 sa s1 := mp_addU64At (hNW8L (by decide)) (fun _ hx => dataSpanL hf hF hlt (by decide) hx) ha
    have hSp1 : StackRoom s1 40 := by unfold StackRoom at *; rw [addU64At_stackSp ha]; exact hSpa
    obtain ⟨mSy, stSy⟩ := mp_syncLegMargins hf hF hlt hSp1 hSy
    exact ⟨ma.trans mSy, stackStep_mono ((stackStep_of_spEq (addU64At_stackSp ha)).trans stSy) (by omega)⟩
  unfold Program.creditLegRaw at h; have h := bind_loadU8_ok h
  rcases ite_sol_cases h with hFl | hO
  · rw [bind_ok_iff] at hFl; rcases hFl with ⟨_, s1, hw1, hFl⟩; have hFl := bind_loadU64_ok hFl
    rw [bind_ok_iff] at hFl; rcases hFl with ⟨_, s2, hw2, hFl⟩; rw [bind_ok_iff] at hFl; rcases hFl with ⟨_, s3, ha3, hFin⟩
    have spEq3 : s3.stackSp = s.stackSp := by rw [addU64At_stackSp ha3, (storeU64_ok_iff ..).mp hw2, (storeU8_ok_iff ..).mp hw1]; rfl
    obtain ⟨mF, stF⟩ := fin (by unfold StackRoom at hSp ⊢; rwa [spEq3]) hFin
    exact ⟨((mp_storeU8 (dataSpanL hf hF hlt (by decide) (h1L (by decide))) hw1).trans
            ((mp_storeU64 (hNW8L (by decide)) (fun _ hx => dataSpanL hf hF hlt (by decide) hx) hw2).trans
             (mp_addU64At (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) ha3))).trans mF,
      stackStep_mono ((stackStep_of_spEq spEq3).trans stF) (by omega)⟩
  · exact fin hSp hO

private theorem mp_debitLegRaw {dData mData fData f1 f2 slotIdx rawSub curSlot : Ptr} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hF : fData = f1 ∨ fData = f2) (hlt : slotIdx.toNat < 8) (hSp : StackRoom s 40)
    (h : Program.debitLegRaw mData fData slotIdx rawSub curSlot s = .ok () s') :
    MetaPres dData mData f1 f2 s s' ∧ StackStep s s' 40 := by
  have hLpV := legPtrAt_spanValid hf hlt
  have h1L := fun {o : UInt64} (ho : o.toNat + 1 ≤ 104) =>
    in1_self (hLpV.off_noWrap (off := o) (w := 1) (by have : PflOff.legStride.toNat = 104 := rfl; omega) (by decide)).2.1
  have hNW8L := fun {o : UInt64} (ho : o.toNat + 8 ≤ 104) =>
    (hLpV.off_noWrap (off := o) (w := 8) (by have : PflOff.legStride.toNat = 104 := rfl; omega) (by decide)).2.1
  have hNWM := fun {o : UInt64} (ho : o.toNat + 8 ≤ MktOff.size.toNat) => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  unfold Program.debitLegRaw at h; have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hw1, h⟩
  have m1 : MetaPres dData mData f1 f2 s s1 := mp_storeU64 (hNW8L (by decide)) (fun _ hx => dataSpanL hf hF hlt (by decide) hx) hw1
  have hSp1 : StackRoom s1 40 := by unfold StackRoom at *; rw [(storeU64_ok_iff ..).mp hw1]; exact hSp
  rcases ite_sol_cases h with hZ | hNz
  · rw [bind_ok_iff] at hZ; rcases hZ with ⟨_, s2, hw2, hZ⟩; rw [bind_ok_iff] at hZ; rcases hZ with ⟨_, s3, ha3, hSy⟩
    have hSp3 : StackRoom s3 40 := by unfold StackRoom at *; rw [subU64At_stackSp ha3, (storeU8_ok_iff ..).mp hw2]; exact hSp1
    obtain ⟨mSy, stSy⟩ := mp_syncLegMargins hf hF hlt hSp3 hSy
    exact ⟨m1.trans ((mp_storeU8 (dataSpanL hf hF hlt (by decide) (h1L (by decide))) hw2).trans
             ((mp_subU64At (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) ha3).trans mSy)),
      stackStep_mono ((stackStep_of_spEq (by rw [subU64At_stackSp ha3, (storeU8_ok_iff ..).mp hw2, (storeU64_ok_iff ..).mp hw1]; rfl)).trans stSy) (by omega)⟩
  · obtain ⟨mSy, stSy⟩ := mp_syncLegMargins hf hF hlt hSp1 hNz
    exact ⟨m1.trans mSy, stackStep_mono ((stackStep_of_spEq (by rw [(storeU64_ok_iff ..).mp hw1]; rfl)).trans stSy) (by omega)⟩

private theorem mp_bilateralReduceCore {dData mData fLData fSData f1 f2 slotL slotS qty redL redS curSlot : Ptr}
    {req : Bool} {s s' : SvmState} (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hFL : fLData = f1 ∨ fLData = f2) (hFS : fSData = f1 ∨ fSData = f2)
    (hltL : slotL.toNat < 8) (hltS : slotS.toNat < 8) (hSp : StackRoom s 112)
    (h : Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot req s = .ok () s') :
    MetaPres dData mData f1 f2 s s' ∧ StackStep s s' 112 := by
  have hNWM := fun {o : UInt64} (ho : o.toNat + 8 ≤ MktOff.size.toNat) => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have finW : ∀ {a b c d e f : UInt64} {sa : SvmState}, StackRoom sa 80 →
      (do storeU64 mData MktOff.oiLong a; storeU64 mData MktOff.oiShort b; storeU64 mData MktOff.rawBasisLong c
          storeU64 mData MktOff.rawBasisShort d; storeU64 mData MktOff.adlLong e; storeU64 mData MktOff.adlShort f
          Program.debitLegRaw mData fLData slotL redL curSlot; Program.debitLegRaw mData fSData slotS redS curSlot) sa = .ok () s' →
      MetaPres dData mData f1 f2 sa s' ∧ StackStep sa s' 80 := fun {_ _ _ _ _ _ sa} hSpa hW => by
    rw [bind_ok_iff] at hW; rcases hW with ⟨_, s1, w1, hW⟩; rw [bind_ok_iff] at hW; rcases hW with ⟨_, s2, w2, hW⟩
    rw [bind_ok_iff] at hW; rcases hW with ⟨_, s3, w3, hW⟩; rw [bind_ok_iff] at hW; rcases hW with ⟨_, s4, w4, hW⟩
    rw [bind_ok_iff] at hW; rcases hW with ⟨_, s5, w5, hW⟩; rw [bind_ok_iff] at hW; rcases hW with ⟨_, s6, w6, hW⟩
    rw [bind_ok_iff] at hW; rcases hW with ⟨_, s7, hDL, hDS⟩
    have sp6 : s6.stackSp = sa.stackSp := by
      have hw6sp : s6.stackSp = s5.stackSp := by rw [(storeU64_ok_iff ..).mp w6]; rfl
      have hw5sp : s5.stackSp = s4.stackSp := by rw [(storeU64_ok_iff ..).mp w5]; rfl
      have hw4sp : s4.stackSp = s3.stackSp := by rw [(storeU64_ok_iff ..).mp w4]; rfl
      have hw3sp : s3.stackSp = s2.stackSp := by rw [(storeU64_ok_iff ..).mp w3]; rfl
      have hw2sp : s2.stackSp = s1.stackSp := by rw [(storeU64_ok_iff ..).mp w2]; rfl
      have hw1sp : s1.stackSp = sa.stackSp := by rw [(storeU64_ok_iff ..).mp w1]; rfl
      rw [hw6sp, hw5sp, hw4sp, hw3sp, hw2sp, hw1sp]
    have hSp6 : StackRoom s6 80 := by unfold StackRoom at hSpa ⊢; rw [sp6]; exact hSpa
    obtain ⟨mDL, stDL⟩ := mp_debitLegRaw hm hfL hFL hltL (hSp6.mono (by omega)) hDL
    obtain ⟨mDS, stDS⟩ := mp_debitLegRaw hm hfS hFS hltS (stDL.room_after (need := 40) hSp6) hDS
    have mW : MetaPres dData mData f1 f2 sa s6 :=
      (mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w1).trans
      ((mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w2).trans
      ((mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w3).trans
      ((mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w4).trans
      ((mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w5).trans
       (mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w6)))))
    exact ⟨mW.trans (mDL.trans mDS), (stackStep_of_spEq sp6).trans (stDL.trans stDS)⟩
  unfold Program.bilateralReduceCore at h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have ⟨_, h⟩ := bind_require_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have ⟨_, h⟩ := bind_require_ok h; have ⟨_, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨adlL', s1, ha1, h⟩; have sf1 := sfp_deriveAdlU64 (hSp.mono (by omega)) ha1
  have hSp1 := sf1.1.room_after (need := 104) hSp
  rw [bind_ok_iff] at h; rcases h with ⟨adlS', s2, ha2, h⟩; have sf2 := sfp_deriveAdlU64 (hSp1.mono (by omega)) ha2
  have mPre : MetaPres dData mData f1 f2 s s2 := (MetaPres.of_sfp dData mData sf1).trans (MetaPres.of_sfp dData mData sf2)
  have stPre := sf1.1.trans sf2.1
  cases req
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨mW, stW⟩ := finW (sf2.1.room_after (need := 96) hSp1 |>.mono (by omega)) h
    exact ⟨mPre.trans mW, stackStep_mono (stPre.trans stW) (by omega)⟩
  · simp only [↓reduceIte] at h
    have hSp2 := sf2.1.room_after (need := 96) hSp1
    have runS : ∀ {sa : SvmState}, StackRoom sa 88 →
        (if (s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS) > 0 then do
          let __do_lift ← Math.mulDiv64 (s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS) adlS' ADL_ONE
          let __r ← SolanaM.require (__do_lift > 0) PErr.invalidParams
          storeU64 mData MktOff.oiLong (s.readU64 (mData + MktOff.oiLong) - qty)
          storeU64 mData MktOff.oiShort (s.readU64 (mData + MktOff.oiShort) - qty)
          storeU64 mData MktOff.rawBasisLong (s.readU64 (mData + MktOff.rawBasisLong) - redL)
          storeU64 mData MktOff.rawBasisShort (s.readU64 (mData + MktOff.rawBasisShort) - redS)
          storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
          Program.debitLegRaw mData fLData slotL redL curSlot; Program.debitLegRaw mData fSData slotS redS curSlot
         else do
          storeU64 mData MktOff.oiLong (s.readU64 (mData + MktOff.oiLong) - qty)
          storeU64 mData MktOff.oiShort (s.readU64 (mData + MktOff.oiShort) - qty)
          storeU64 mData MktOff.rawBasisLong (s.readU64 (mData + MktOff.rawBasisLong) - redL)
          storeU64 mData MktOff.rawBasisShort (s.readU64 (mData + MktOff.rawBasisShort) - redS)
          storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
          Program.debitLegRaw mData fLData slotL redL curSlot; Program.debitLegRaw mData fSData slotS redS curSlot) sa = .ok () s' →
        MetaPres dData mData f1 f2 sa s' ∧ StackStep sa s' 88 := fun hSpa hs => by
      by_cases hRS : (s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS) > 0
      · simp only [hRS, ↓reduceIte] at hs; rw [bind_ok_iff] at hs; rcases hs with ⟨_, s3, hmd, hs⟩
        have ⟨_, hs⟩ := bind_require_ok hs; have sf := sfp_mulDiv64 (hSpa.mono (by omega)) hmd
        obtain ⟨mW, stW⟩ := finW (sf.1.room_after (need := 80) hSpa) hs
        exact ⟨(MetaPres.of_sfp dData mData sf).trans mW, sf.1.trans stW⟩
      · simp only [hRS, ↓reduceIte] at hs; obtain ⟨mW, stW⟩ := finW (hSpa.mono (by omega)) hs
        exact ⟨mW, stackStep_mono stW (by omega)⟩
    by_cases hRL : (s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL) > 0
    · simp only [hRL, ↓reduceIte] at h; rw [bind_ok_iff] at h; rcases h with ⟨_, s3, hmd, h⟩
      have ⟨_, h⟩ := bind_require_ok h; have sf := sfp_mulDiv64 (hSp2.mono (by omega)) hmd
      obtain ⟨mS, stS⟩ := runS (sf.1.room_after (need := 88) hSp2) h
      exact ⟨mPre.trans ((MetaPres.of_sfp dData mData sf).trans mS), stPre.trans (sf.1.trans stS)⟩
    · simp only [hRL, ↓reduceIte] at h; obtain ⟨mS, stS⟩ := runS (hSp2.mono (by omega)) h
      exact ⟨mPre.trans mS, stackStep_mono (stPre.trans stS) (by omega)⟩

private theorem mp_findOrAllocLegSlot {dData mData fData f1 f2 mktKey mid slot : Ptr} {s s' : SvmState}
    (hf : PflPtrValid fData) (hF : fData = f1 ∨ fData = f2) (h : Program.findOrAllocLegSlot fData mktKey mid s = .ok slot s') :
    MetaPres dData mData f1 f2 s s' ∧ s'.stackSp = s.stackSp := by
  have ⟨hlt, hSpEq, hMem⟩ := findOrAllocLegSlot_spec fData mktKey mid slot s s' hf h
  exact ⟨⟨by rw [hSpEq]; exact Nat.le_refl _, fun x _ hND => hMem x fun hin => hND (by
    have hSub := legPtrAt_inSpan_pfl hf hlt hin
    rcases hF with rfl | rfl; exact Or.inr (Or.inr (Or.inl hSub)); exact Or.inr (Or.inr (Or.inr hSub)))⟩, hSpEq⟩

private theorem mp_freeLegIfEmpty {dData mData fData f1 f2 slotIdx : Ptr} {s s' : SvmState}
    (hf : PflPtrValid fData) (hF : fData = f1 ∨ fData = f2) (hlt : slotIdx.toNat < 8)
    (h : Program.freeLegIfEmpty fData slotIdx s = .ok () s') : MetaPres dData mData f1 f2 s s' ∧ s'.stackSp = s.stackSp := by
  have ⟨hMem, hSpEq, _, _⟩ := kernel_freeLegIfEmpty_spec fData slotIdx s s' hf hlt h
  exact ⟨⟨by rw [hSpEq]; exact Nat.le_refl _, fun x _ hND => hMem x fun hin => hND (by
    have hSub := legPtrAt_inSpan_pfl hf hlt hin
    rcases hF with rfl | rfl; exact Or.inr (Or.inr (Or.inl hSub)); exact Or.inr (Or.inr (Or.inr hSub)))⟩, hSpEq⟩

private def MktViewSafe (stackHi : Ptr) (mktK : Pubkey) (f1 f2 : Ptr) (s0 s : SvmState) (m : Ptr) : Prop :=
  stackHi.toNat ≤ m.toNat ∧ m.toNat + 88 ≤ 2 ^ 64 ∧ (∀ x, inSpan m 88 x → ¬ BadAddr mktK f1 f2 s0 x) ∧
  (s.readU64 (m + ABI.accDataLenOffset) = MktOff.size →
    m.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (m + ABI.accDataOffset) MktOff.size x → ¬ BadAddr mktK f1 f2 s0 x)

def TrailSafe (stackHi dData mData f1 f2 : Ptr) (s : SvmState) (cur rem : UInt64) : Prop :=
  if _h : rem > 0 then
    stackHi.toNat ≤ cur.toNat ∧ cur.toNat + 8 ≤ 2 ^ 64 ∧
    (∀ x, inSpan cur 8 x → ¬ DataSpan dData mData f1 f2 x) ∧
    (s.readU8 cur = ABI.nonDupMarker →
      cur.toNat + 88 ≤ 2 ^ 64 ∧
      (∀ x, inSpan cur 88 x → ¬ DataSpan dData mData f1 f2 x) ∧
      (s.readU64 (cur + ABI.accDataLenOffset) = MktOff.size →
        cur.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 ∧
        ∀ x, inSpan (cur + ABI.accDataOffset) MktOff.size x → ¬ inSpan f1 PflOff.size x ∧ ¬ inSpan f2 PflOff.size x)) ∧
    let nxt := if s.readU8 cur == ABI.nonDupMarker then
      cur + ((s.readU64 (cur + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask) else cur + 8
    TrailSafe stackHi dData mData f1 f2 s nxt (rem - 1)
  else True
termination_by rem.toNat
decreasing_by
  have hpos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega

def ArrSafe (stackHi dData mData f1 f2 : Ptr) (s : SvmState) (mktArr nArr : Ptr) : Prop :=
  stackHi.toNat ≤ mktArr.toNat ∧ nArr.toNat * 8 ≤ 64 ∧ mktArr.toNat + nArr.toNat * 8 ≤ 2 ^ 64 ∧
  (∀ x, inSpan mktArr (UInt64.ofNat (nArr.toNat * 8)) x → ¬ DataSpan dData mData f1 f2 x) ∧
  ∀ i : Nat, i < nArr.toNat →
    let m := s.readU64 (mktArr + UInt64.ofNat (i * 8))
    stackHi.toNat ≤ m.toNat ∧ m.toNat + 88 ≤ 2 ^ 64 ∧
    (∀ x, inSpan m 88 x → ¬ DataSpan dData mData f1 f2 x) ∧
    (s.readU64 (m + ABI.accDataLenOffset) = MktOff.size →
      m.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 ∧
      ∀ x, inSpan (m + ABI.accDataOffset) MktOff.size x → ¬ inSpan f1 PflOff.size x ∧ ¬ inSpan f2 PflOff.size x)

def FreshCtxSafe (stackHi dData mData f1 f2 : Ptr) (s : SvmState) (freshCtx : Ptr) : Prop :=
  freshCtx = 0 ∨
  (stackHi.toNat ≤ freshCtx.toNat ∧ freshCtx.toNat + 40 ≤ 2 ^ 64 ∧
   (∀ x, inSpan freshCtx 40 x → ¬ DataSpan dData mData f1 f2 x) ∧
   let progId := s.readU64 (freshCtx + 0)
   let mktArr := s.readU64 (freshCtx + 8)
   let nArr := s.readU64 (freshCtx + 16)
   let trailStart := s.readU64 (freshCtx + 24)
   let trailCnt := s.readU64 (freshCtx + 32)
   stackHi.toNat ≤ progId.toNat ∧ progId.toNat + 32 ≤ 2 ^ 64 ∧
   (∀ x, inSpan progId 32 x → ¬ DataSpan dData mData f1 f2 x) ∧
   (nArr > 0 → ArrSafe stackHi dData mData f1 f2 s mktArr nArr) ∧
   (trailCnt > 0 → TrailSafe stackHi dData mData f1 f2 s trailStart trailCnt))

private theorem trailSafe_of_memEq {stackHi dData mData f1 f2 : Ptr} {sa sb : SvmState} {cur rem : UInt64}
    (hMem : ∀ x : UInt64, stackHi.toNat ≤ x.toNat → ¬ DataSpan dData mData f1 f2 x → sb.mem x = sa.mem x)
    (hT : TrailSafe stackHi dData mData f1 f2 sa cur rem) :
    TrailSafe stackHi dData mData f1 f2 sb cur rem := by
  suffices ∀ n : Nat, ∀ cur rem : UInt64, rem.toNat = n →
      TrailSafe stackHi dData mData f1 f2 sa cur rem → TrailSafe stackHi dData mData f1 f2 sb cur rem from
    this rem.toNat cur rem rfl hT
  intro n; induction n with
  | zero =>
    intro cur rem hn _; unfold TrailSafe
    have h0 : ¬ (rem > 0) := fun hc => by have := UInt64.lt_iff_toNat_lt.mp hc; omega
    simp only [h0, ↓reduceDIte]
  | succ n ih =>
    intro cur rem hn hT
    have h0n : (0 : UInt64).toNat = 0 := rfl
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hpos : rem > 0 := UInt64.lt_iff_toNat_lt.mpr (by omega)
    unfold TrailSafe at hT ⊢; simp only [hpos, ↓reduceDIte] at hT ⊢
    rcases hT with ⟨hc1, hc2, hND8, hNdImpl, hRec⟩
    have h8 : ∀ x, inSpan cur 8 x → sb.mem x = sa.mem x := fun x hx => hMem x (Nat.le_trans hc1 hx.1) (hND8 x hx)
    have hU8 : sb.readU8 cur = sa.readU8 cur := h8 cur ⟨Nat.le_refl _, by rw [show (8 : UInt64).toNat = 8 from rfl]; omega⟩
    rw [hU8]
    have hSub : (rem - 1).toNat = n := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1n]; omega
    by_cases hNdC : sa.readU8 cur = ABI.nonDupMarker
    · obtain ⟨hc88, hND88, hSz⟩ := hNdImpl hNdC
      have h88 : ∀ x, inSpan cur 88 x → sb.mem x = sa.mem x := fun x hx => hMem x (Nat.le_trans hc1 hx.1) (hND88 x hx)
      have hU64 : sb.readU64 (cur + ABI.accDataLenOffset) = sa.readU64 (cur + ABI.accDataLenOffset) := by
        have h80n : ABI.accDataLenOffset.toNat = 80 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
        have hnw : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 := u64_add_toNat_noWrap (by omega)
        exact readU64_eq_of_memEqRange (by rw [hnw]; omega) fun x hx => h88 x (by unfold inSpan at hx ⊢; rw [hnw, show (88 : UInt64).toNat = 88 from rfl] at *; omega)
      rw [hU64]
      exact ⟨hc1, hc2, hND8, fun _ => ⟨hc88, hND88, fun hL => hSz hL⟩, ih _ (rem - 1) hSub hRec⟩
    · have hF : (sa.readU8 cur == ABI.nonDupMarker) = false := beq_false_of_ne hNdC
      simp only [hF, Bool.false_eq_true, ↓reduceIte] at hRec ⊢
      exact ⟨hc1, hc2, hND8, fun h => absurd h hNdC, ih _ (rem - 1) hSub hRec⟩

private theorem freshCtxSafe_of_metaPres {stackHi dData mData f1 f2 freshCtx : Ptr} {sa sb : SvmState}
    (hHi : sa.stackSp.toNat ≤ stackHi.toNat) (hMp : MetaPres dData mData f1 f2 sa sb)
    (hF : FreshCtxSafe stackHi dData mData f1 f2 sa freshCtx) :
    FreshCtxSafe stackHi dData mData f1 f2 sb freshCtx := by
  rcases hF with rfl | ⟨hf1, hf2, hNDf, hp1, hp2, hNDp, hArr, hTr⟩
  · exact Or.inl rfl
  · right
    have hMem : ∀ x : UInt64, stackHi.toNat ≤ x.toNat → ¬ DataSpan dData mData f1 f2 x → sb.mem x = sa.mem x :=
      fun x hx hND => hMp.2 x (Nat.le_trans hHi hx) hND
    have hRd40 : ∀ {o : UInt64}, o.toNat + 8 ≤ 40 → sb.readU64 (freshCtx + o) = sa.readU64 (freshCtx + o) := fun {o} ho => by
      have h40n : (40 : UInt64).toNat = 40 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
      have hnw : (freshCtx + o).toNat = freshCtx.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
      exact readU64_eq_of_memEqRange (by rw [hnw]; omega) fun x hx =>
        hMem x (by unfold inSpan at hx; rw [hnw] at hx; omega) (hNDf x (by unfold inSpan at hx ⊢; rw [hnw, h40n] at *; omega))
    have hRdArr : ∀ {mktArr nArr : Ptr} {i : Nat}, i < nArr.toNat → nArr.toNat * 8 ≤ 64 →
        stackHi.toNat ≤ mktArr.toNat → mktArr.toNat + nArr.toNat * 8 ≤ 2 ^ 64 →
        (∀ x, inSpan mktArr (UInt64.ofNat (nArr.toNat * 8)) x → ¬ DataSpan dData mData f1 f2 x) →
        sb.readU64 (mktArr + UInt64.ofNat (i * 8)) = sa.readU64 (mktArr + UInt64.ofNat (i * 8)) := fun {mA nA i} hi hn hm1 hm2 hNDA => by
      have h8n : (8 : UInt64).toNat = 8 := rfl
      have hMod : (UInt64.ofNat (nA.toNat * 8)).toNat = nA.toNat * 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hnw : (mA + UInt64.ofNat (i * 8)).toNat = mA.toNat + i * 8 := u64_add_ofNat_toNat_noWrap (by omega)
      exact readU64_eq_of_memEqRange (by rw [hnw]; omega) fun x hx =>
        hMem x (by unfold inSpan at hx; rw [hnw] at hx; omega) (hNDA x (by unfold inSpan at hx ⊢; rw [hnw, hMod] at *; omega))
    have hRdLen : ∀ {m : Ptr}, stackHi.toNat ≤ m.toNat → m.toNat + 88 ≤ 2 ^ 64 →
        (∀ x, inSpan m 88 x → ¬ DataSpan dData mData f1 f2 x) →
        sb.readU64 (m + ABI.accDataLenOffset) = sa.readU64 (m + ABI.accDataLenOffset) := fun {m} hm1 hm2 hNDm => by
      have h80n : ABI.accDataLenOffset.toNat = 80 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
      have hnw : (m + ABI.accDataLenOffset).toNat = m.toNat + 80 := u64_add_toNat_noWrap (by omega)
      exact readU64_eq_of_memEqRange (by rw [hnw]; omega) fun x hx =>
        hMem x (by unfold inSpan at hx; rw [hnw] at hx; omega) (hNDm x (by unfold inSpan at hx ⊢; rw [hnw, show (88 : UInt64).toNat = 88 from rfl] at *; omega))
    rw [hRd40 (o := 0) (by decide), hRd40 (o := 8) (by decide), hRd40 (o := 16) (by decide), hRd40 (o := 24) (by decide), hRd40 (o := 32) (by decide)]
    refine ⟨hf1, hf2, hNDf, hp1, hp2, hNDp, fun hna => ?_, fun htc => trailSafe_of_memEq hMem (hTr htc)⟩
    obtain ⟨hmA1, hnA8, hmA2, hNDA, hMkts⟩ := hArr hna
    refine ⟨hmA1, hnA8, hmA2, hNDA, fun i hi => ?_⟩
    rw [hRdArr hi hnA8 hmA1 hmA2 hNDA]
    obtain ⟨hm1, hm2, hNDm, hSz⟩ := hMkts i hi
    exact ⟨hm1, hm2, hNDm, fun hL => hSz (by rw [← hRdLen hm1 hm2 hNDm]; exact hL)⟩

private theorem badAddr_of_inSpan_dataSpan {mktK : Pubkey} {dData mData f1 f2 x : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hND : ¬ DataSpan dData mData f1 f2 x) : ¬ BadAddr mktK f1 f2 s0 x := fun hB => by
  rcases badAddr_sub_pfls hf1 hf2 hB with h | h
  · exact hND (Or.inr (Or.inr (Or.inl h)))
  · exact hND (Or.inr (Or.inr (Or.inr h)))

private theorem sim_findMktInArrLoop {mktK : Pubkey} {dData mData f1 f2 stackHi mktArr lpKey nArr : Ptr} {s0 s t : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hArr : ArrSafe stackHi dData mData f1 f2 s mktArr nArr)
    (hL1 : stackHi.toNat ≤ lpKey.toNat) (hL2 : lpKey.toNat + 32 ≤ 2 ^ 64) (hLNB : ∀ x, inSpan lpKey 32 x → ¬ BadAddr mktK f1 f2 s0 x)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t)
    {idx mFound : Ptr} {s' : SvmState} (h : Program.findMktInArrLoop mktArr lpKey idx nArr s = .ok mFound s') :
    Program.findMktInArrLoop mktArr lpKey idx nArr t = .ok mFound t ∧ s' = s ∧
      (mFound ≠ 0 → MktViewSafe stackHi mktK f1 f2 s0 s mFound) := by
  suffices ∀ n : Nat, ∀ i : Ptr, (nArr.toNat - i.toNat) = n →
      Program.findMktInArrLoop mktArr lpKey i nArr s = .ok mFound s' →
      Program.findMktInArrLoop mktArr lpKey i nArr t = .ok mFound t ∧ s' = s ∧
        (mFound ≠ 0 → MktViewSafe stackHi mktK f1 f2 s0 s mFound) from
    this (nArr.toNat - idx.toNat) idx rfl h
  intro n; induction n with
  | zero =>
    intro i hn h
    have hGe : ¬ (i < nArr) := fun hc => by have := UInt64.lt_iff_toNat_lt.mp hc; omega
    unfold Program.findMktInArrLoop at h ⊢; simp only [hGe, ↓reduceDIte] at h ⊢
    rw [pure_ok_iff] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, fun hc => absurd rfl hc⟩
  | succ n ih =>
    intro i hn h
    have hlt : i < nArr := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hiN : i.toNat < nArr.toNat := UInt64.lt_iff_toNat_lt.mp hlt
    obtain ⟨hmA1, hnA8, hmA2, hNDA, hMkts⟩ := hArr
    have hMod8 : (UInt64.ofNat (nArr.toNat * 8)).toNat = nArr.toNat * 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hi8 : (i * 8).toNat = i.toNat * 8 := by rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hi8Eq : i * 8 = UInt64.ofNat (i.toNat * 8) := UInt64.toNat_inj.mp (by rw [hi8, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
    have hAddA : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by
      rw [u64_add_toNat_noWrap (by rw [hi8]; omega), hi8]
    have hNBA : ∀ x, inSpan (mktArr + i * 8) 8 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx hB => by
      have h8n : (8 : UInt64).toNat = 8 := rfl
      have hxA : inSpan mktArr (UInt64.ofNat (nArr.toNat * 8)) x := by unfold inSpan at hx ⊢; rw [hAddA, hMod8] at *; omega
      exact hNDA x hxA (by rcases badAddr_sub_pfls hf1 hf2 hB with hb | hb; exact Or.inr (Or.inr (Or.inl hb)); exact Or.inr (Or.inr (Or.inr hb)))
    unfold Program.findMktInArrLoop at h ⊢; simp only [hlt, ↓reduceDIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨m, s1, hL, h⟩
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have ⟨hLT, _⟩ := sim_loadU64 hSim (by rw [hAddA]; omega) (by rw [hAddA]; omega) hNBA hL
    have hmEq : m = s.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) := by rw [(loadU64_ok_iff ..).mp hL |>.1, hi8Eq]
    have hS1Eq : s1 = s := ((loadU64_ok_iff ..).mp hL).2; subst s1
    obtain ⟨hm1, hm2, hNDm, hSz⟩ := hmEq ▸ hMkts i.toNat hiN
    have hMView : MktViewSafe stackHi mktK f1 f2 s0 s m :=
      ⟨hm1, hm2, fun x hx hB => hNDm x hx (by rcases badAddr_sub_pfls hf1 hf2 hB with hb | hb; exact Or.inr (Or.inr (Or.inl hb)); exact Or.inr (Or.inr (Or.inr hb))),
       fun hL' => have ⟨hb1, hb2⟩ := hSz hL'; ⟨hb1, fun x hx hB => by
         rcases badAddr_sub_pfls hf1 hf2 hB with h | h; exact (hb2 x hx).1 h; exact (hb2 x hx).2 h⟩⟩
    have h8k : ABI.accKeyOffset.toNat = 8 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl; have h88n : (88 : UInt64).toNat = 88 := rfl
    have hKnw : (AccountView.keyPtr m).toNat = m.toNat + 8 := by unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by omega), h8k]
    have hKNB : ∀ x, inSpan (AccountView.keyPtr m) 32 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx =>
      hMView.2.2.1 x (by unfold inSpan at hx ⊢; rw [hKnw, h88n] at *; omega)
    rw [bind_ok_iff] at h; rcases h with ⟨eqB, s2, hP, h⟩
    obtain ⟨hPT, hS2Eq⟩ := sim_pubkeyEq hSim (by rw [hKnw]; omega) (by rw [hKnw]; omega) hKNB hL1 hL2 hLNB hP; subst s2
    by_cases he : eqB = true
    · simp only [he, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨bind_ok_mpr hLT (bind_ok_mpr hPT (by simp only [he, ↓reduceIte]; rfl)), rfl, fun _ => hMView⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      have hAdd1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by have := nArr.toNat_lt; omega)]
      obtain ⟨hRecT, hSEq, hV⟩ := ih (i + 1) (by rw [hAdd1]; omega) h
      exact ⟨bind_ok_mpr hLT (bind_ok_mpr hPT (by simp only [he, Bool.false_eq_true, ↓reduceIte]; exact hRecT)), hSEq, hV⟩

private theorem sim_findMktInTrailLoop {mktK : Pubkey} {dData mData f1 f2 stackHi trailStart lpKey trailCnt : Ptr} {s0 s t : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (hTr : TrailSafe stackHi dData mData f1 f2 s trailStart trailCnt)
    (hL1 : stackHi.toNat ≤ lpKey.toNat) (hL2 : lpKey.toNat + 32 ≤ 2 ^ 64) (hLNB : ∀ x, inSpan lpKey 32 x → ¬ BadAddr mktK f1 f2 s0 x)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t)
    {mFound : Ptr} {s' : SvmState} (h : Program.findMktInTrailLoop trailStart lpKey trailCnt s = .ok mFound s') :
    Program.findMktInTrailLoop trailStart lpKey trailCnt t = .ok mFound t ∧ s' = s ∧
      (mFound ≠ 0 → MktViewSafe stackHi mktK f1 f2 s0 s mFound) := by
  suffices ∀ n : Nat, ∀ cur rem : Ptr, rem.toNat = n →
      TrailSafe stackHi dData mData f1 f2 s cur rem →
      Program.findMktInTrailLoop cur lpKey rem s = .ok mFound s' →
      Program.findMktInTrailLoop cur lpKey rem t = .ok mFound t ∧ s' = s ∧
        (mFound ≠ 0 → MktViewSafe stackHi mktK f1 f2 s0 s mFound) from
    this trailCnt.toNat trailStart trailCnt rfl hTr h
  intro n; induction n with
  | zero =>
    intro cur rem hn _ h
    have hGe : ¬ (rem > 0) := fun hc => by have := UInt64.lt_iff_toNat_lt.mp hc; omega
    unfold Program.findMktInTrailLoop at h ⊢; simp only [hGe, ↓reduceDIte] at h ⊢
    rw [pure_ok_iff] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, fun hc => absurd rfl hc⟩
  | succ n ih =>
    intro cur rem hn hTr h
    have h0n : (0 : UInt64).toNat = 0 := rfl
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have h88n : (88 : UInt64).toNat = 88 := rfl
    have hpos : rem > 0 := UInt64.lt_iff_toNat_lt.mpr (by omega)
    unfold TrailSafe at hTr; simp only [hpos, ↓reduceDIte] at hTr
    rcases hTr with ⟨hc1, hc2, hND8, hNdImpl, hRecTr⟩
    have hCurNB1 : ¬ BadAddr mktK f1 f2 s0 cur := fun hB =>
      hND8 cur ⟨Nat.le_refl _, by rw [show (8 : UInt64).toNat = 8 from rfl]; omega⟩
        (by rcases badAddr_sub_pfls hf1 hf2 hB with hb | hb; exact Or.inr (Or.inr (Or.inl hb)); exact Or.inr (Or.inr (Or.inr hb)))
    unfold Program.findMktInTrailLoop at h ⊢; simp only [hpos, ↓reduceDIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨tag, s1, hL, h⟩
    have ⟨hLT, _⟩ := sim_rawLoadU8 hSim hc1 hCurNB1 hL
    subst s1
    have hSub : (rem - 1).toNat = n := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1n]; omega
    by_cases hnd : (tag == ABI.nonDupMarker) = true
    · simp only [hnd, ↓reduceIte] at h
      have hTagNd : s.readU8 cur = ABI.nonDupMarker := ((rawLoadU8_ok_iff ..).mp hL).1 ▸ beq_iff_eq.mp hnd
      obtain ⟨hc88, hND88, hSz⟩ := hNdImpl hTagNd
      have hCurNB : ∀ x, inSpan cur 88 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx hB =>
        hND88 x hx (by rcases badAddr_sub_pfls hf1 hf2 hB with hb | hb; exact Or.inr (Or.inr (Or.inl hb)); exact Or.inr (Or.inr (Or.inr hb)))
      have hCView : MktViewSafe stackHi mktK f1 f2 s0 s cur :=
        ⟨hc1, hc88, hCurNB, fun hL => have ⟨hb1, hb2⟩ := hSz hL; ⟨hb1, fun x hx hB => by
          rcases badAddr_sub_pfls hf1 hf2 hB with hb | hb; exact (hb2 x hx).1 hb; exact (hb2 x hx).2 hb⟩⟩
      have hNC : ∃ nxt, AccountView.nextCursor cur s = .ok nxt s ∧ AccountView.nextCursor cur t = .ok nxt t := by
        have h88 : ∀ x, inSpan cur 88 x → t.mem x = s.mem x := fun x hx => hSim.mem x (Nat.le_trans hc1 hx.1) (hCurNB x hx)
        have hU8 : t.readU8 cur = s.readU8 cur := h88 cur ⟨Nat.le_refl _, by rw [h88n]; omega⟩
        have hU64 : t.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) := by
          have h80n : ABI.accDataLenOffset.toNat = 80 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
          have hnw : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 := u64_add_toNat_noWrap (by omega)
          exact readU64_eq_of_memEqRange (by rw [hnw]; omega) fun x hx => h88 x (by unfold inSpan at hx ⊢; rw [hnw, h88n] at *; omega)
        refine ⟨_, (nextCursor_ok_iff ..).mpr ⟨rfl, rfl⟩, (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩⟩; rw [hU8, hU64]
      have h8k : ABI.accKeyOffset.toNat = 8 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
      have hKnw : (AccountView.keyPtr cur).toNat = cur.toNat + 8 := by unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by omega), h8k]
      have hKNB : ∀ x, inSpan (AccountView.keyPtr cur) 32 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx =>
        hCurNB x (by unfold inSpan at hx ⊢; rw [hKnw, h88n] at *; omega)
      rw [bind_ok_iff] at h; rcases h with ⟨eqB, s2, hP, h⟩
      obtain ⟨hPT, hS2Eq⟩ := sim_pubkeyEq hSim (by rw [hKnw]; omega) (by rw [hKnw]; omega) hKNB hL1 hL2 hLNB hP; subst s2
      by_cases he : eqB = true
      · simp only [he, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨bind_ok_mpr hLT (by simp only [hnd, ↓reduceIte]; exact bind_ok_mpr hPT (by simp only [he, ↓reduceIte]; rfl)), rfl, fun _ => hCView⟩
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        rw [bind_ok_iff] at h; rcases h with ⟨nxt, s3, hNxt, h⟩
        rcases hNC with ⟨nxt', hNS, hNT⟩; have ⟨hS3Eq, hNEq⟩ := (nextCursor_ok_iff ..).mp hNxt
        have hNEq2 : nxt = nxt' := hNEq.trans ((nextCursor_ok_iff ..).mp hNS).2.symm; subst s3; subst hNEq2
        have hNxtEq : nxt = if s.readU8 cur == ABI.nonDupMarker then
            cur + ((s.readU64 (cur + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask) else cur + 8 := ((nextCursor_ok_iff ..).mp hNS).2
        obtain ⟨hRecT, hSEq, hV⟩ := ih nxt (rem - 1) hSub (hNxtEq ▸ hRecTr) h
        exact ⟨bind_ok_mpr hLT (by simp only [hnd, ↓reduceIte]; exact bind_ok_mpr hPT (by simp only [he, Bool.false_eq_true, ↓reduceIte]; exact bind_ok_mpr hNT hRecT)), hSEq, hV⟩
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
      have hTagNe : s.readU8 cur ≠ ABI.nonDupMarker := ((rawLoadU8_ok_iff ..).mp hL).1 ▸ fun he => hnd (beq_iff_eq.mpr he)
      have hU8 : t.readU8 cur = s.readU8 cur := hSim.mem cur hc1 hCurNB1
      have hNC : AccountView.nextCursor cur s = .ok (cur + 8) s ∧ AccountView.nextCursor cur t = .ok (cur + 8) t := by
        have hB : (s.readU8 cur == ABI.nonDupMarker) = false := beq_false_of_ne hTagNe
        exact ⟨(nextCursor_ok_iff ..).mpr ⟨rfl, by simp [hB]⟩, (nextCursor_ok_iff ..).mpr ⟨rfl, by rw [hU8]; simp [hB]⟩⟩
      rw [bind_ok_iff] at h; rcases h with ⟨nxt, s3, hNxt, h⟩
      have ⟨hS3Eq, hNEq⟩ := (nextCursor_ok_iff ..).mp hNxt
      have hNEq2 : nxt = cur + 8 := hNEq.trans ((nextCursor_ok_iff ..).mp hNC.1).2.symm; subst s3; subst hNEq2
      have hNxtEq : cur + 8 = if s.readU8 cur == ABI.nonDupMarker then
          cur + ((s.readU64 (cur + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask) else cur + 8 := by
        simp [beq_false_of_ne hTagNe]
      obtain ⟨hRecT, hSEq, hV⟩ := ih (cur + 8) (rem - 1) hSub (hNxtEq ▸ hRecTr) h
      exact ⟨bind_ok_mpr hLT (by simp only [hnd, Bool.false_eq_true, ↓reduceIte]; exact bind_ok_mpr hNC.2 hRecT), hSEq, hV⟩

private theorem sim_verifyLegFreshAgainstMkt_locked {mktK : Pubkey} {fData f1 f2 stackHi slotIdx mkt progId curSlot : Ptr} {s0 s t s' : SvmState}
    (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hF : fData = f1 ∨ fData = f2) (hLoF : stackHi.toNat ≤ fData.toNat) (hLo1 : stackHi.toNat ≤ f1.toNat) (hLo2 : stackHi.toNat ≤ f2.toNat)
    (hlt : slotIdx.toNat < 8) (hNotBad : ¬ slotBad mktK fData s0 slotIdx.toNat)
    (hMkt : MktViewSafe stackHi mktK f1 f2 s0 s mkt)
    (hP1 : stackHi.toNat ≤ progId.toNat) (hP2 : progId.toNat + 32 ≤ 2 ^ 64) (hPNB : ∀ x, inSpan progId 32 x → ¬ BadAddr mktK f1 f2 s0 x)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 24)
    (h : Program.verifyLegFreshAgainstMkt fData (Program.legPtrAt fData slotIdx) mkt progId curSlot true s = .ok () s') :
    ∃ t', Program.verifyLegFreshAgainstMkt fData (Program.legPtrAt fData slotIdx) mkt progId curSlot true t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 24 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hBadHi := badAddr_hi (mktK := mktK) (s0 := s0) hf1 hf2 hLo1 hLo2
  have hOwnNW : (AccountView.ownerPtr mkt).toNat = mkt.toNat + 40 := by
    unfold AccountView.ownerPtr; rw [u64_add_toNat_noWrap (by have := hMkt.2.1; have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)]; rfl
  have hOwnNB : ∀ x, inSpan (AccountView.ownerPtr mkt) 32 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx =>
    hMkt.2.2.1 x (by unfold inSpan at hx ⊢; rw [hOwnNW] at hx; have : (32 : UInt64).toNat = 32 := rfl; have : (88 : UInt64).toNat = 88 := rfl; omega)
  have hDLnw : (mkt + ABI.accDataLenOffset).toNat = mkt.toNat + 80 := u64_add_toNat_noWrap (by have := hMkt.2.1; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hDLNB : ∀ x, inSpan (mkt + ABI.accDataLenOffset) 8 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx =>
    hMkt.2.2.1 x (by unfold inSpan at hx ⊢; rw [hDLnw] at hx; have : (8 : UInt64).toNat = 8 := rfl; have : (88 : UInt64).toNat = 88 := rfl; omega)
  have hL := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.rawBasis) (by decide)
  have hLc := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.cachedMm) (by decide)
  have hLe := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.entryK) (by decide)
  have hLs := mkL1 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.side) (by decide)
  have hLb := mkL1 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.bankruptMark) (by decide)
  have hLp := mkL1 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hNotBad (o := LegOff.postOracle) (by decide)
  unfold Program.verifyLegFreshAgainstMkt at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨_, s0a, hKe, h⟩
  obtain ⟨hKeT, hs0a⟩ := sim_progRequireKeyEq hSim (by rw [hOwnNW]; have := hMkt.1; omega) (by rw [hOwnNW]; have := hMkt.2.1; have : (32 : UInt64).toNat = 32 := rfl; omega) hOwnNB hP1 hP2 hPNB hKe
  subst s0a
  rw [bind_ok_iff] at h; rcases h with ⟨dl, s0b, hDL, h⟩
  have ⟨hDLT, hs0b⟩ := sim_rawLoadU64 hSim (by rw [hDLnw]; have := hMkt.1; omega) (by rw [hDLnw]; have := hMkt.2.1; have : (8 : UInt64).toNat = 8 := rfl; omega) hDLNB hDL
  subst s0b
  have ⟨hDLEq, h⟩ := bind_require_ok h
  have hDLEqS : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size :=
    ((rawLoadU64_ok_iff ..).mp hDL).1.symm.trans (beq_iff_eq.mp hDLEq)
  have hMData := hMkt.2.2.2 hDLEqS
  have hDataNw : (AccountView.dataPtr mkt).toNat = mkt.toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by have := hMData.1; have : MktOff.size.toNat = 464 := rfl; have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
  have hM8 : ∀ {o : UInt64}, o.toNat + 8 ≤ MktOff.size.toNat →
      stackHi.toNat ≤ (AccountView.dataPtr mkt + o).toNat ∧ (AccountView.dataPtr mkt + o).toNat + 8 ≤ 2 ^ 64 ∧
      (∀ x, inSpan (AccountView.dataPtr mkt + o) 8 x → ¬ BadAddr mktK f1 f2 s0 x) := fun {o} ho => by
    have h464 : MktOff.size.toNat = 464 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAccNw : (mkt + ABI.accDataOffset).toNat = mkt.toNat + 88 := hDataNw
    have hnw : (AccountView.dataPtr mkt + o).toNat = mkt.toNat + 88 + o.toNat := by
      rw [u64_add_toNat_noWrap (by have := hMData.1; omega), hDataNw]
    refine ⟨by have := hMkt.1; omega, by have := hMData.1; omega, fun x hx => hMData.2 x ?_⟩
    unfold inSpan at hx ⊢; rw [hnw] at hx; rw [hAccNw]; exact ⟨by omega, by omega⟩
  have hMag : stackHi.toNat ≤ (AccountView.dataPtr mkt + MktOff.magic).toNat ∧ (AccountView.dataPtr mkt + MktOff.magic).toNat + 4 ≤ 2 ^ 64 ∧
      (∀ x, inSpan (AccountView.dataPtr mkt + MktOff.magic) 4 x → ¬ BadAddr mktK f1 f2 s0 x) := by
    have h464 : MktOff.size.toNat = 464 := rfl; have h4 : (4 : UInt64).toNat = 4 := rfl
    have h0m : MktOff.magic.toNat = 0 := rfl
    have hAccNw : (mkt + ABI.accDataOffset).toNat = mkt.toNat + 88 := hDataNw
    have hnw : (AccountView.dataPtr mkt + MktOff.magic).toNat = mkt.toNat + 88 := by
      rw [u64_add_toNat_noWrap (by rw [hDataNw]; have := hMData.1; omega), hDataNw, h0m]
    refine ⟨by have := hMkt.1; omega, by have := hMData.1; omega, fun x hx => hMData.2 x ?_⟩
    unfold inSpan at hx ⊢; rw [hnw] at hx; rw [hAccNw]; exact ⟨by omega, by omega⟩
  rw [bind_ok_iff] at h; rcases h with ⟨mag, s0c, hMg, h⟩
  have ⟨hMgT, _⟩ := sim_loadU32 hSim hMag.1 hMag.2.1 hMag.2.2 hMg
  have hS0c : s0c = s := ((loadU32_ok_iff ..).mp hMg).2; subst s0c
  have ⟨hMgReq, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨side, s1, hLs1, h⟩; have ⟨hLs1T, _⟩ := sim_loadU8 hSim hLs.1 hLs.2.2 hLs1
  have hS1Eq : s1 = s := ((loadU8_ok_iff ..).mp hLs1).2; subst s1
  have hMk : stackHi.toNat ≤ (AccountView.dataPtr mkt + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort).toNat ∧
      (AccountView.dataPtr mkt + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort).toNat + 8 ≤ 2 ^ 64 ∧
      (∀ x, inSpan (AccountView.dataPtr mkt + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort) 8 x → ¬ BadAddr mktK f1 f2 s0 x) := by
    by_cases hsl : (side == SIDE_LONG) = true
    · simp only [hsl, ↓reduceIte]; exact hM8 (by decide)
    · simp only [hsl, Bool.false_eq_true, ↓reduceIte]; exact hM8 (by decide)
  rw [bind_ok_iff] at h; rcases h with ⟨kS, s2, hLk, h⟩; have ⟨hLkT, _⟩ := sim_loadU64 hSim hMk.1 hMk.2.1 hMk.2.2 hLk
  have hS2Eq : s2 = s := ((loadU64_ok_iff ..).mp hLk).2; subst s2
  rw [bind_ok_iff] at h; rcases h with ⟨eK, s3, hLe3, h⟩; have ⟨hLe3T, _⟩ := sim_loadU64 hSim hLe.1 hLe.2.1 hLe.2.2.2 hLe3
  have hS3Eq : s3 = s := ((loadU64_ok_iff ..).mp hLe3).2; subst s3
  rw [bind_ok_iff] at h; rcases h with ⟨bk, s4, hLb4, h⟩; have ⟨hLb4T, _⟩ := sim_loadU8 hSim hLb.1 hLb.2.2 hLb4
  have hS4Eq : s4 = s := ((loadU8_ok_iff ..).mp hLb4).2; subst s4
  simp only [Bool.or_true, ↓reduceIte] at h ⊢
  have ⟨hBk0, h⟩ := bind_require_ok h; have ⟨hEkK, h⟩ := bind_require_ok h
  have hMOr := hM8 (o := MktOff.lastOracleSlot) (by decide)
  rw [bind_ok_iff] at h; rcases h with ⟨lo, s5, hLo5, h⟩; have ⟨hLo5T, _⟩ := sim_loadU64 hSim hMOr.1 hMOr.2.1 hMOr.2.2 hLo5
  have hS5Eq : s5 = s := ((loadU64_ok_iff ..).mp hLo5).2; subst s5
  rw [bind_ok_iff] at h; rcases h with ⟨po, s6, hLp6, h⟩; have ⟨hLp6T, _⟩ := sim_loadU8 hSim hLp.1 hLp.2.2 hLp6
  have hS6Eq : s6 = s := ((loadU8_ok_iff ..).mp hLp6).2; subst s6
  have ⟨hPoReq, h⟩ := bind_require_ok h
  have hMrb := hL
  have hMadl := hM8 (o := if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
    (by by_cases hsl : (side == SIDE_LONG) = true
        · simp only [hsl, ↓reduceIte]; decide
        · simp only [hsl, Bool.false_eq_true, ↓reduceIte]; decide)
  have hMmp := hM8 (o := MktOff.markPrice) (by decide)
  have hMmm := hM8 (o := MktOff.mmBps) (by decide)
  have hMmin := hM8 (o := MktOff.minMm) (by decide)
  rw [bind_ok_iff] at h; rcases h with ⟨rawB, s7, hRb, h⟩; have ⟨hRbT, _⟩ := sim_loadU64 hSim hMrb.1 hMrb.2.1 hMrb.2.2.2 hRb
  have hS7Eq : s7 = s := ((loadU64_ok_iff ..).mp hRb).2; subst s7
  rw [bind_ok_iff] at h; rcases h with ⟨adlS, s8, hAdl, h⟩; have ⟨hAdlT, _⟩ := sim_loadU64 hSim hMadl.1 hMadl.2.1 hMadl.2.2 hAdl
  have hS8Eq : s8 = s := ((loadU64_ok_iff ..).mp hAdl).2; subst s8
  rw [bind_ok_iff] at h; rcases h with ⟨markP, s9, hMp, h⟩; have ⟨hMpT, _⟩ := sim_loadU64 hSim hMmp.1 hMmp.2.1 hMmp.2.2 hMp
  have hS9Eq : s9 = s := ((loadU64_ok_iff ..).mp hMp).2; subst s9
  rw [bind_ok_iff] at h; rcases h with ⟨mmBps, s10, hMm, h⟩; have ⟨hMmT, _⟩ := sim_loadU64 hSim hMmm.1 hMmm.2.1 hMmm.2.2 hMm
  have hS10Eq : s10 = s := ((loadU64_ok_iff ..).mp hMm).2; subst s10
  rw [bind_ok_iff] at h; rcases h with ⟨minMm, s11, hMn, h⟩; have ⟨hMnT, _⟩ := sim_loadU64 hSim hMmin.1 hMmin.2.1 hMmin.2.2 hMn
  have hS11Eq : s11 = s := ((loadU64_ok_iff ..).mp hMn).2; subst s11
  rw [bind_ok_iff] at h; rcases h with ⟨effRaw, s12, hMul, h⟩
  obtain ⟨t12, hMulT, hSim12⟩ := sim_mulDiv64 hSim hBadHi (hSp.mono (by omega)) hMul
  have sf12 := sfp_mulDiv64 (hSp.mono (by omega)) hMul
  have hSp12 : StackRoom s12 16 := sf12.1.room_after (need := 16) hSp
  rw [bind_ok_iff] at h; rcases h with ⟨expMm0, s13, hCmw, h⟩
  obtain ⟨t13, hCmwT, hSim13⟩ := sim_computeMarginWithFloor hSim12 hBadHi hSp12 hCmw
  have sf13 := sfp_computeMarginWithFloor hSp12 hCmw
  rw [bind_ok_iff] at h; rcases h with ⟨cm, s14, hLc14, hReqEnd⟩
  have ⟨hLc14T, _⟩ := sim_loadU64 hSim13 hLc.1 hLc.2.1 hLc.2.2.2 hLc14
  have hS14Eq : s14 = s13 := ((loadU64_ok_iff ..).mp hLc14).2; rw [hS14Eq] at hReqEnd
  rw [require_ok_iff] at hReqEnd; rcases hReqEnd with ⟨hCmOk, rfl⟩
  have sfAll := (sf12.trans sf13).mono (by omega : 8 + 16 ≤ 24)
  refine ⟨t13, ?_, hSim13, sfAll.1, badSlotPres_of_stackOnly hf1 hf2 (sfAll.hi hSp.2)⟩
  refine bind_ok_mpr hKeT (bind_ok_mpr hDLT (bind_ok_mpr (require_unit_ok hDLEq) (bind_ok_mpr hMgT (bind_ok_mpr (require_unit_ok hMgReq)
    (bind_ok_mpr hLs1T (bind_ok_mpr hLkT (bind_ok_mpr hLe3T (bind_ok_mpr hLb4T ?_))))))))
  exact bind_ok_mpr (require_unit_ok hBk0) (bind_ok_mpr (require_unit_ok hEkK) (bind_ok_mpr hLo5T (bind_ok_mpr hLp6T
    (bind_ok_mpr (require_unit_ok hPoReq) (bind_ok_mpr hRbT (bind_ok_mpr hAdlT (bind_ok_mpr hMpT (bind_ok_mpr hMmT
      (bind_ok_mpr hMnT (bind_ok_mpr hMulT (bind_ok_mpr hCmwT (bind_ok_mpr hLc14T (require_unit_ok hCmOk)))))))))))))

private theorem sfp_verifyLegFreshAgainstMkt_locked {fData lp mkt progId curSlot : Ptr} {s s' : SvmState}
    (hSp : StackRoom s 24) (h : Program.verifyLegFreshAgainstMkt fData lp mkt progId curSlot true s = .ok () s') :
    StackFramePres s s' 24 := by
  unfold Program.verifyLegFreshAgainstMkt at h
  rcases bind_pureM_ok (PureM.requireKeyEq _ _ _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (PureM.dataLen _) h with ⟨_, _, h⟩
  have ⟨_, h⟩ := bind_require_ok h; have h := bind_loadU32_ok h; have ⟨_, h⟩ := bind_require_ok h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU8_ok h
  simp only [Bool.or_true, ↓reduceIte] at h
  have ⟨_, h⟩ := bind_require_ok h; have ⟨_, h⟩ := bind_require_ok h; have h := bind_loadU64_ok h
  have h := bind_loadU8_ok h; have ⟨_, h⟩ := bind_require_ok h; have h := bind_loadU64_ok h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h⟩; have sf1 := sfp_mulDiv64 (hSp.mono (by omega)) h1
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, h2, h⟩; have sf2 := sfp_computeMarginWithFloor (sf1.1.room_after (need := 16) hSp) h2
  have h := bind_loadU64_ok h; rw [require_ok_iff] at h; rcases h with ⟨_, rfl⟩
  exact (sf1.trans sf2).mono (by omega)

private theorem sfp_verifyLegMktFresh_locked {fData lp freshCtx curSlot : Ptr} {s s' : SvmState}
    (hSp : StackRoom s 24) (h : Program.verifyLegMktFresh fData lp freshCtx curSlot true s = .ok () s') :
    StackFramePres s s' 24 := by
  unfold Program.verifyLegMktFresh at h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases do_if_val_jp_ok h with ⟨m1, s1, hM1, h⟩
  have hs1 : s1 = s := by
    rcases ite_sol_cases hM1 with hNa | hZ
    · exact findMktInArrLoop_pure _ _ _ _ s m1 s1 hNa
    · exact (pure_ok_iff ..).mp hZ |>.2
  subst s1; dsimp only at h
  have hTail : ∃ mFound, (SolanaM.require (mFound != 0) PErr.stalePortfolioLeg >>= fun _ =>
      Program.verifyLegFreshAgainstMkt fData lp mFound (s.readU64 (freshCtx + 0)) curSlot true) s = .ok () s' := by
    rcases ite_sol_cases h with hP | hE
    · rw [bind_ok_iff] at hP; rcases hP with ⟨mF, sa, hPa, hT⟩; rw [pure_ok_iff] at hPa; rcases hPa with ⟨_, rfl⟩; exact ⟨mF, hT⟩
    · rcases ite_sol_cases hE with hTr | hZ
      · rw [bind_ok_iff] at hTr; rcases hTr with ⟨mF, sa, hF, hT⟩
        have hs2 : sa = s := findMktInTrailLoop_pure _ _ _ s mF sa hF; subst sa; exact ⟨mF, hT⟩
      · rw [bind_ok_iff] at hZ; rcases hZ with ⟨mF, sa, hPa, hT⟩; rw [pure_ok_iff] at hPa; rcases hPa with ⟨_, rfl⟩; exact ⟨mF, hT⟩
  rcases hTail with ⟨mFound, h⟩; have ⟨_, h⟩ := bind_require_ok h
  exact sfp_verifyLegFreshAgainstMkt_locked hSp h

private theorem sim_verifyLegMktFresh_locked {mktK : Pubkey} {dData mData fData f1 f2 stackHi freshHi slotIdx freshCtx curSlot : Ptr}
    {s0 s t s' : SvmState} (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hF : fData = f1 ∨ fData = f2)
    (hLoF : stackHi.toNat ≤ fData.toNat) (hLo1 : stackHi.toNat ≤ f1.toNat) (hLo2 : stackHi.toNat ≤ f2.toNat)
    (hFHi : stackHi.toNat ≤ freshHi.toNat) (hlt : slotIdx.toNat < 8) (hNotBad : ¬ slotBad mktK fData s0 slotIdx.toNat)
    (hFcNz : freshCtx ≠ 0) (hFresh : FreshCtxSafe freshHi dData mData f1 f2 s freshCtx)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 24)
    (h : Program.verifyLegMktFresh fData (Program.legPtrAt fData slotIdx) freshCtx curSlot true s = .ok () s') :
    ∃ t', Program.verifyLegMktFresh fData (Program.legPtrAt fData slotIdx) freshCtx curSlot true t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 24 ∧ BadSlotPres mktK f1 f2 s0 s s' ∧
      StackFramePres s s' 24 := by
  rcases hFresh with rfl | ⟨hf1', hf2', hNDf, hp1, hp2, hNDp, hArr, hTr⟩
  · exact absurd rfl hFcNz
  · have mkF : ∀ {o : UInt64}, o.toNat + 8 ≤ 40 →
        stackHi.toNat ≤ (freshCtx + o).toNat ∧ (freshCtx + o).toNat + 8 ≤ 2 ^ 64 ∧
        (∀ x, inSpan (freshCtx + o) 8 x → ¬ BadAddr mktK f1 f2 s0 x) := fun {o} ho => by
      have hnw : (freshCtx + o).toNat = freshCtx.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
      refine ⟨by omega, by omega, fun x hx hB => hNDf x (by
        unfold inSpan at hx ⊢; rw [hnw, show (8 : UInt64).toNat = 8 from rfl, show (40 : UInt64).toNat = 40 from rfl] at *; omega)
        (by rcases badAddr_sub_pfls hf1 hf2 hB with hb | hb; exact Or.inr (Or.inr (Or.inl hb)); exact Or.inr (Or.inr (Or.inr hb)))⟩
    have hF0 := mkF (o := 0) (by decide); have hF8 := mkF (o := 8) (by decide); have hF16 := mkF (o := 16) (by decide)
    have hF24 := mkF (o := 24) (by decide); have hF32 := mkF (o := 32) (by decide)
    have hPNB : ∀ x, inSpan (s.readU64 (freshCtx + 0)) 32 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx hB =>
      hNDp x hx (by rcases badAddr_sub_pfls hf1 hf2 hB with hb | hb; exact Or.inr (Or.inr (Or.inl hb)); exact Or.inr (Or.inr (Or.inr hb)))
    have hLpV := legPtrAt_spanValid hf hlt
    have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
    have hMktK1 : stackHi.toNat ≤ (Program.legPtrAt fData slotIdx + LegOff.market).toNat := by
      have hnw := u64_add_toNat_noWrap (by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; have : LegOff.market.toNat = 16 := rfl; omega :
        (Program.legPtrAt fData slotIdx).toNat + LegOff.market.toNat < 2 ^ 64)
      have hIn := (legPtrAt_inSpan_pfl hf hlt ⟨Nat.le_refl _, by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩).1; omega
    have hMktK2 : (Program.legPtrAt fData slotIdx + LegOff.market).toNat + 32 ≤ 2 ^ 64 :=
      (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
    have hMktKNB : ∀ x, inSpan (Program.legPtrAt fData slotIdx + LegOff.market) 32 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx => by
      have hxFull := hLpV.inSpan_sub (off := LegOff.market) (w := 32) (by decide) hx
      rw [← hU] at hxFull
      rcases hF with rfl | rfl
      · exact badAddr_disj_nonBad_slot hf1 hf2 h12 hlt hNotBad hxFull
      · exact fun hB => badAddr_disj_nonBad_slot hf2 hf1 (spansDisjoint_symm h12) hlt hNotBad hxFull
          (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
    unfold Program.verifyLegMktFresh at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨progId, s1, hL0, h⟩; have ⟨hL0T, _⟩ := sim_loadU64 hSim hF0.1 hF0.2.1 hF0.2.2 hL0
    have hS1Eq : s1 = s := ((loadU64_ok_iff ..).mp hL0).2; subst s1
    rw [bind_ok_iff] at h; rcases h with ⟨mktArr, s2, hL8, h⟩; have ⟨hL8T, _⟩ := sim_loadU64 hSim hF8.1 hF8.2.1 hF8.2.2 hL8
    have hS2Eq : s2 = s := ((loadU64_ok_iff ..).mp hL8).2; subst s2
    rw [bind_ok_iff] at h; rcases h with ⟨nArr, s3, hL16, h⟩; have ⟨hL16T, _⟩ := sim_loadU64 hSim hF16.1 hF16.2.1 hF16.2.2 hL16
    have hS3Eq : s3 = s := ((loadU64_ok_iff ..).mp hL16).2; subst s3
    rw [bind_ok_iff] at h; rcases h with ⟨trailStart, s4, hL24, h⟩; have ⟨hL24T, _⟩ := sim_loadU64 hSim hF24.1 hF24.2.1 hF24.2.2 hL24
    have hS4Eq : s4 = s := ((loadU64_ok_iff ..).mp hL24).2; subst s4
    rw [bind_ok_iff] at h; rcases h with ⟨trailCnt, s5, hL32, h⟩; have ⟨hL32T, _⟩ := sim_loadU64 hSim hF32.1 hF32.2.1 hF32.2.2 hL32
    have hP_eq : progId = s.readU64 (freshCtx + 0) := ((loadU64_ok_iff ..).mp hL0).1
    have hMA_eq : mktArr = s.readU64 (freshCtx + 8) := ((loadU64_ok_iff ..).mp hL8).1
    have hNA_eq : nArr = s.readU64 (freshCtx + 16) := ((loadU64_ok_iff ..).mp hL16).1
    have hTS_eq : trailStart = s.readU64 (freshCtx + 24) := ((loadU64_ok_iff ..).mp hL24).1
    have hTC_eq : trailCnt = s.readU64 (freshCtx + 32) := ((loadU64_ok_iff ..).mp hL32).1
    have hS5Eq : s5 = s := ((loadU64_ok_iff ..).mp hL32).2; subst s5
    have runCont : ∀ {m1 : Ptr}, (m1 ≠ 0 → MktViewSafe stackHi mktK f1 f2 s0 s m1) →
        ((fun m1 =>
          have __do_jp := fun mFound => do
            SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
            Program.verifyLegFreshAgainstMkt fData (Program.legPtrAt fData slotIdx) mFound progId curSlot true;
          if (m1 != 0) = true then do let mFound ← pure m1; __do_jp mFound
          else if trailCnt > 0 then do
            let mFound ← Program.findMktInTrailLoop trailStart (Program.legPtrAt fData slotIdx + LegOff.market) trailCnt
            __do_jp mFound
          else do let mFound ← pure 0; __do_jp mFound) m1) s = .ok () s' →
        ∃ t', ((fun m1 =>
          have __do_jp := fun mFound => do
            SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
            Program.verifyLegFreshAgainstMkt fData (Program.legPtrAt fData slotIdx) mFound progId curSlot true;
          if (m1 != 0) = true then do let mFound ← pure m1; __do_jp mFound
          else if trailCnt > 0 then do
            let mFound ← Program.findMktInTrailLoop trailStart (Program.legPtrAt fData slotIdx + LegOff.market) trailCnt
            __do_jp mFound
          else do let mFound ← pure 0; __do_jp mFound) m1) t = .ok () t' ∧
          SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 24 ∧ BadSlotPres mktK f1 f2 s0 s s' ∧
          StackFramePres s s' 24 := fun {m1} hm1V h => by
      dsimp only at h ⊢
      have finish : ∀ {mFound : Ptr}, (mFound ≠ 0 → MktViewSafe stackHi mktK f1 f2 s0 s mFound) →
          (SolanaM.require (mFound != 0) PErr.stalePortfolioLeg >>= fun _ =>
            Program.verifyLegFreshAgainstMkt fData (Program.legPtrAt fData slotIdx) mFound progId curSlot true) s = .ok () s' →
          ∃ t', (SolanaM.require (mFound != 0) PErr.stalePortfolioLeg >>= fun _ =>
            Program.verifyLegFreshAgainstMkt fData (Program.legPtrAt fData slotIdx) mFound progId curSlot true) t = .ok () t' ∧
            SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 24 ∧ BadSlotPres mktK f1 f2 s0 s s' ∧
            StackFramePres s s' 24 := fun {mFound} hMfV hTail => by
        have ⟨hMfNz, hVer⟩ := bind_require_ok hTail
        have hV := hMfV (by revert hMfNz; simp)
        obtain ⟨t', hVerT, hSim', hSt, hBp⟩ := sim_verifyLegFreshAgainstMkt_locked hf hf1 hf2 h12 hF hLoF hLo1 hLo2 hlt hNotBad hV
          (by rw [hP_eq]; exact Nat.le_trans hFHi hp1) (by rw [hP_eq]; exact hp2) (by rw [hP_eq]; exact hPNB) hSim hSp hVer
        exact ⟨t', bind_ok_mpr (require_unit_ok hMfNz) hVerT, hSim', hSt, hBp, sfp_verifyLegFreshAgainstMkt_locked hSp hVer⟩
      by_cases hm1 : (m1 != 0) = true
      · simp only [hm1, ↓reduceIte] at h; rw [bind_ok_iff] at h; rcases h with ⟨mF, s7, hP, hT⟩
        rw [pure_ok_iff] at hP; rcases hP with ⟨hmEq, hsEq⟩; cases hsEq; cases hmEq
        obtain ⟨t', hFinT, hRest⟩ := finish hm1V hT
        refine ⟨t', ?_, hRest⟩
        simp only [hm1, ↓reduceIte]; exact bind_ok_mpr rfl hFinT
      · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
        by_cases htc : trailCnt > 0
        · simp only [htc, ↓reduceIte] at h; rw [bind_ok_iff] at h; rcases h with ⟨mF, s7, hTrL, hT⟩
          have hTrS := hTr (hTC_eq ▸ htc); rw [← hTS_eq, ← hTC_eq] at hTrS
          have hTrS' : TrailSafe stackHi dData mData f1 f2 s trailStart trailCnt := by
            suffices ∀ n : Nat, ∀ cur rem : Ptr, rem.toNat = n →
                TrailSafe freshHi dData mData f1 f2 s cur rem → TrailSafe stackHi dData mData f1 f2 s cur rem from
              this trailCnt.toNat trailStart trailCnt rfl hTrS
            intro n; induction n with
            | zero => intro cur rem hn _; unfold TrailSafe; have h0 : ¬ (rem > 0) := fun hc => by have := UInt64.lt_iff_toNat_lt.mp hc; omega
                      simp only [h0, ↓reduceDIte]
            | succ n ih =>
              intro cur rem hn ht
              have h0n : (0 : UInt64).toNat = 0 := rfl
              have h1n : (1 : UInt64).toNat = 1 := rfl
              have hpos : rem > 0 := UInt64.lt_iff_toNat_lt.mpr (by omega)
              unfold TrailSafe at ht ⊢; simp only [hpos, ↓reduceDIte] at ht ⊢
              have hSub : (rem - 1).toNat = n := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1n]; omega
              exact ⟨Nat.le_trans hFHi ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ih _ (rem - 1) hSub ht.2.2.2.2⟩
          obtain ⟨hTrT, hs7, hV⟩ := sim_findMktInTrailLoop hf1 hf2 hTrS' hMktK1 hMktK2 hMktKNB hSim hTrL
          subst s7; obtain ⟨t', hFinT, hRest⟩ := finish hV hT
          refine ⟨t', ?_, hRest⟩
          simp only [hm1, Bool.false_eq_true, ↓reduceIte, htc]; exact bind_ok_mpr hTrT hFinT
        · simp only [htc, ↓reduceIte] at h; rw [bind_ok_iff] at h; rcases h with ⟨mF, s7, hP, hT⟩
          rw [pure_ok_iff] at hP; rcases hP with ⟨hm0, rfl⟩
          obtain ⟨t', hFinT, hRest⟩ := finish (fun hc => absurd hm0 hc) hT
          refine ⟨t', ?_, hRest⟩
          simp only [hm1, Bool.false_eq_true, ↓reduceIte, htc]; exact bind_ok_mpr (by rw [hm0]; rfl) hFinT
    by_cases hna : nArr > 0
    · simp only [hna, ↓reduceIte] at h; rw [bind_ok_iff] at h; rcases h with ⟨m1, s6, hM1, h⟩
      have hArrS := hArr (hNA_eq ▸ hna); rw [← hMA_eq, ← hNA_eq] at hArrS
      have hArrS' : ArrSafe stackHi dData mData f1 f2 s mktArr nArr := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hArrS
        exact ⟨Nat.le_trans hFHi a1, a2, a3, a4, fun i hi =>
          ⟨Nat.le_trans hFHi (a5 i hi).1, (a5 i hi).2.1, (a5 i hi).2.2.1, (a5 i hi).2.2.2⟩⟩
      obtain ⟨hM1T, hs6, hm1V⟩ := sim_findMktInArrLoop hf1 hf2 hArrS' hMktK1 hMktK2 hMktKNB hSim hM1
      subst s6; obtain ⟨t', hCT, hSim', hSt, hBp, sfVer⟩ := runCont hm1V h
      refine ⟨t', bind_ok_mpr hL0T (bind_ok_mpr hL8T (bind_ok_mpr hL16T (bind_ok_mpr hL24T (bind_ok_mpr hL32T ?_)))),
        hSim', hSt, hBp, sfVer⟩
      simp only [hna, ↓reduceIte]; exact bind_ok_mpr hM1T hCT
    · simp only [hna, ↓reduceIte] at h; rw [bind_ok_iff] at h; rcases h with ⟨m1, s6, hM1, h⟩
      rw [pure_ok_iff] at hM1; rcases hM1 with ⟨hm0, rfl⟩
      obtain ⟨t', hCT, hSim', hSt, hBp, sfVer⟩ := runCont (fun hc => absurd hm0 hc) h
      refine ⟨t', bind_ok_mpr hL0T (bind_ok_mpr hL8T (bind_ok_mpr hL16T (bind_ok_mpr hL24T (bind_ok_mpr hL32T ?_)))),
        hSim', hSt, hBp, sfVer⟩
      simp only [hna, ↓reduceIte]; exact bind_ok_mpr (by rw [hm0]; rfl) hCT

private theorem sim_checkAllLegsFreshLoop_locked {mktK : Pubkey} {dData mData fData f1 f2 stackHi freshHi freshCtx curSlot : Ptr}
    {s0 s t s' : SvmState} (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hF : fData = f1 ∨ fData = f2)
    (hLoF : stackHi.toNat ≤ fData.toNat) (hLo1 : stackHi.toNat ≤ f1.toNat) (hLo2 : stackHi.toNat ≤ f2.toNat)
    (hFHi : stackHi.toNat ≤ freshHi.toNat) (hBadP : BadSlotPres mktK f1 f2 s0 s0 s)
    (hFresh : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s freshCtx)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (idx : Ptr)
    (hSp : StackRoom s ((MAX_LEGS - idx).toNat * 24))
    (h : Program.checkAllLegsFreshLoop fData freshCtx curSlot idx true s = .ok () s') :
    ∃ t', Program.checkAllLegsFreshLoop fData freshCtx curSlot idx true t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' ((MAX_LEGS - idx).toNat * 24) ∧
      BadSlotPres mktK f1 f2 s0 s s' ∧ MetaPres dData mData f1 f2 s s' := by
  unfold Program.checkAllLegsFreshLoop at h
  by_cases hGe : idx ≥ MAX_LEGS
  · simp only [hGe, ↓reduceDIte, pure_ok_iff] at h
    rcases h with ⟨_, rfl⟩
    refine ⟨t, ?_, hSim, StackStep.refl _ _, BadSlotPres.refl, MetaPres.refl ..⟩
    unfold Program.checkAllLegsFreshLoop; simp only [hGe, ↓reduceDIte]; rfl
  · simp only [hGe, ↓reduceDIte] at h
    have hlt : idx.toNat < 8 := Nat.lt_of_not_ge fun hc => hGe (UInt64.le_iff_toNat_le.mpr (by have : MAX_LEGS.toNat = 8 := rfl; omega))
    have hmax : MAX_LEGS.toNat = 8 := rfl
    have hSub : (MAX_LEGS - idx).toNat = 8 - idx.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax]
    have hAdd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hSubNxt : (MAX_LEGS - (idx + 1)).toNat = 8 - (idx.toNat + 1) := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax, hAdd]
    have hSp24 : StackRoom s 24 := hSp.mono (by omega)
    have hLpV := legPtrAt_spanValid hf hlt
    have hU : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
    have mkAny1 : ∀ {o : UInt64}, o.toNat + 1 ≤ 104 → (o.toNat + 1 ≤ 1 ∨ 2 ≤ o.toNat) →
        (o.toNat + 1 ≤ 48 ∨ 56 ≤ o.toNat) →
        stackHi.toNat ≤ (Program.legPtrAt fData idx + o).toNat ∧
        (¬ BadAddr mktK f1 f2 s0 (Program.legPtrAt fData idx + o)) := fun {o} ho hS hR => by
      have hnw : (Program.legPtrAt fData idx + o).toNat = (Program.legPtrAt fData idx).toNat + o.toNat :=
        u64_add_toNat_noWrap (by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega)
      have hIn := (legPtrAt_inSpan_pfl hf hlt ⟨Nat.le_refl _, by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩).1
      have h1P : inSpan (Program.legPtrAt fData (UInt64.ofNat idx.toNat) + o) 1 (Program.legPtrAt fData idx + o) := by
        rw [hU]; exact in1_self (hLpV.off_noWrap (off := o) (w := 1) (by have : PflOff.legStride.toNat = 104 := rfl; omega) (by decide)).2.1
      refine ⟨by omega, ?_⟩
      rcases hF with rfl | rfl
      · exact badAddr_disj_other_field hf1 hf2 h12 hlt ho hS hR h1P
      · exact fun hB => badAddr_disj_other_field hf2 hf1 (spansDisjoint_symm h12) hlt ho hS hR h1P
          (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
    have hActSpan := mkAny1 (o := LegOff.active) (by decide) (by decide) (by decide)
    rw [bind_ok_iff] at h; rcases h with ⟨act, sA, hActL, h⟩
    have ⟨hActLT, _⟩ := sim_loadU8 hSim hActSpan.1 hActSpan.2 hActL
    have hSAEq : sA = s := ((loadU8_ok_iff ..).mp hActL).2; subst sA
    have hOne : ∃ s1 t1, SimAgree (BadAddr mktK f1 f2 s0) stackHi s1 t1 ∧ StackStep s s1 24 ∧
        BadSlotPres mktK f1 f2 s0 s s1 ∧ MetaPres dData mData f1 f2 s s1 ∧
        Program.checkAllLegsFreshLoop fData freshCtx curSlot (idx + 1) true s1 = .ok () s' ∧
        (∀ t', Program.checkAllLegsFreshLoop fData freshCtx curSlot (idx + 1) true t1 = .ok () t' →
          Program.checkAllLegsFreshLoop fData freshCtx curSlot idx true t = .ok () t') := by
      by_cases hAct : (act != 0) = true
      · simp only [hAct, ↓reduceIte] at h
        by_cases hBad : slotBad mktK fData s0 idx.toNat
        · have hBadSide : BadAddr mktK f1 f2 s0 (Program.legPtrAt fData idx + LegOff.side) := by
            have h1P : inSpan (Program.legPtrAt fData (UInt64.ofNat idx.toNat) + LegOff.side) 1 (Program.legPtrAt fData idx + LegOff.side) := by
              rw [hU]; exact in1_self (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).2.1
            rcases hF with rfl | rfl
            · exact Or.inl ⟨idx.toNat, hlt, hBad, Or.inl h1P⟩
            · exact Or.inr ⟨idx.toNat, hlt, hBad, Or.inl h1P⟩
          have hTSideZ : t.readU8 (Program.legPtrAt fData idx + LegOff.side) = 0 := hSim.badZ _ hBadSide
          have hLdTZ : loadU8 (Program.legPtrAt fData idx) LegOff.side t = .ok 0 t := (loadU8_ok_iff ..).mpr ⟨hTSideZ.symm, rfl⟩
          have hFlT : ((0 : UInt8) != SIDE_FLAT) = false := by decide
          rw [bind_ok_iff] at h; rcases h with ⟨sd, sS, hSdL, h⟩
          have hSSEq : sS = s := ((loadU8_ok_iff ..).mp hSdL).2; subst sS
          have ⟨s1, sf1, hRec⟩ : ∃ s1, StackFramePres s s1 24 ∧
              Program.checkAllLegsFreshLoop fData freshCtx curSlot (idx + 1) true s1 = .ok () s' := by
            by_cases hSd : (sd != SIDE_FLAT) = true
            · simp only [hSd, ↓reduceIte] at h
              have h := bind_loadU64_ok h; have ⟨_, h⟩ := bind_require_ok h
              have h := bind_loadU8_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
              have ⟨_, h⟩ := bind_require_ok h
              by_cases hFC : (freshCtx != 0) = true
              · simp only [hFC, ↓reduceIte] at h; rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hVer, hRec⟩
                exact ⟨s1, sfp_verifyLegMktFresh_locked hSp24 hVer, hRec⟩
              · simp only [hFC, Bool.false_eq_true, ↓reduceIte] at h
                exact ⟨s, StackFramePres.refl _ 24, h⟩
            · simp only [hSd, Bool.false_eq_true, ↓reduceIte] at h
              exact ⟨s, StackFramePres.refl _ 24, h⟩
          have hSim1 : SimAgree (BadAddr mktK f1 f2 s0) stackHi s1 t :=
            ⟨fun x hx hNB => (hSim.mem x hx hNB).trans (sf1.2.1 x (Nat.le_trans hSim.spGe (Nat.le_trans hSim.spHi hx))).symm,
             hSim.badZ, Nat.le_trans sf1.1.2 hSim.spGe, hSim.spHi, hSim.slot.trans sf1.2.2.symm⟩
          have hBp1 : BadSlotPres mktK f1 f2 s0 s s1 := fun x hx =>
            sf1.2.1 x (Nat.le_trans hSim.spGe (Nat.le_trans hSim.spHi (by
              rcases badSlotAddr_sub_pfls hf1 hf2 hx with hx1 | hx2
              · exact Nat.le_trans hLo1 hx1.1
              · exact Nat.le_trans hLo2 hx2.1)))
          refine ⟨s1, t, hSim1, sf1.1, hBp1, MetaPres.of_sfp dData mData sf1, hRec, fun t' hRecT => ?_⟩
          unfold Program.checkAllLegsFreshLoop; simp only [hGe, ↓reduceDIte]
          refine bind_ok_mpr hActLT ?_; simp only [hAct, ↓reduceIte]
          exact bind_ok_mpr hLdTZ (by simp only [hFlT, Bool.false_eq_true, ↓reduceIte]; exact hRecT)
        · have hL1 := mkL1 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hBad (o := LegOff.side) (by decide)
          have hL8 := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hBad (o := LegOff.lastRefreshSlot) (by decide)
          have hLb := mkL1 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hBad (o := LegOff.bankruptMark) (by decide)
          have hLlk := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hBad (o := LegOff.lockedMm) (by decide)
          have hLcm := mkL8 mktK s0 hf hf1 hf2 h12 hF hLoF hlt hBad (o := LegOff.cachedMm) (by decide)
          rw [bind_ok_iff] at h; rcases h with ⟨sd, sS, hSdL, h⟩
          have ⟨hSdLT, _⟩ := sim_loadU8 hSim hL1.1 hL1.2.2 hSdL
          have hSSEq : sS = s := ((loadU8_ok_iff ..).mp hSdL).2; subst sS
          by_cases hSd : (sd != SIDE_FLAT) = true
          · simp only [hSd, ↓reduceIte] at h
            rw [bind_ok_iff] at h; rcases h with ⟨rs, sR, hRsL, h⟩
            have ⟨hRsLT, _⟩ := sim_loadU64 hSim hL8.1 hL8.2.1 hL8.2.2.2 hRsL
            have hSREq : sR = s := ((loadU64_ok_iff ..).mp hRsL).2; subst sR
            have ⟨hRsReq, h⟩ := bind_require_ok h
            rw [bind_ok_iff] at h; rcases h with ⟨bm, sB, hBmL, h⟩
            have ⟨hBmLT, _⟩ := sim_loadU8 hSim hLb.1 hLb.2.2 hBmL
            have hSBEq : sB = s := ((loadU8_ok_iff ..).mp hBmL).2; subst sB
            rw [bind_ok_iff] at h; rcases h with ⟨lk, sLk, hLkL, h⟩
            have ⟨hLkLT, _⟩ := sim_loadU64 hSim hLlk.1 hLlk.2.1 hLlk.2.2.2 hLkL
            have hSLkEq : sLk = s := ((loadU64_ok_iff ..).mp hLkL).2; subst sLk
            rw [bind_ok_iff] at h; rcases h with ⟨cm, sCm, hCmL, h⟩
            have ⟨hCmLT, _⟩ := sim_loadU64 hSim hLcm.1 hLcm.2.1 hLcm.2.2.2 hCmL
            have hSCmEq : sCm = s := ((loadU64_ok_iff ..).mp hCmL).2; subst sCm
            have ⟨hLockReq, h⟩ := bind_require_ok h
            by_cases hFC : (freshCtx != 0) = true
            · simp only [hFC, ↓reduceIte] at h
              rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hVer, hRec⟩
              have hFcNz : freshCtx ≠ 0 := by revert hFC; simp
              obtain ⟨t1, hVerT, hSim1, hSt1, hBp1, sfVer⟩ :=
                sim_verifyLegMktFresh_locked hf hf1 hf2 h12 hF hLoF hLo1 hLo2 hFHi hlt hBad hFcNz (hFresh hFcNz) hSim hSp24 hVer
              refine ⟨s1, t1, hSim1, hSt1, hBp1, MetaPres.of_sfp dData mData sfVer, hRec, fun t' hRecT => ?_⟩
              unfold Program.checkAllLegsFreshLoop; simp only [hGe, ↓reduceDIte]
              refine bind_ok_mpr hActLT ?_; simp only [hAct, ↓reduceIte]
              refine bind_ok_mpr hSdLT ?_; simp only [hSd, ↓reduceIte]
              refine bind_ok_mpr hRsLT (bind_ok_mpr (require_unit_ok hRsReq) ?_)
              refine bind_ok_mpr hBmLT (bind_ok_mpr hLkLT (bind_ok_mpr hCmLT (bind_ok_mpr (require_unit_ok hLockReq) ?_)))
              simp only [hFC, ↓reduceIte]; exact bind_ok_mpr hVerT hRecT
            · simp only [hFC, Bool.false_eq_true, ↓reduceIte] at h
              refine ⟨s, t, hSim, StackStep.refl _ 24, BadSlotPres.refl, MetaPres.refl .., h, fun t' hRecT => ?_⟩
              unfold Program.checkAllLegsFreshLoop; simp only [hGe, ↓reduceDIte]
              refine bind_ok_mpr hActLT ?_; simp only [hAct, ↓reduceIte]
              refine bind_ok_mpr hSdLT ?_; simp only [hSd, ↓reduceIte]
              refine bind_ok_mpr hRsLT (bind_ok_mpr (require_unit_ok hRsReq) ?_)
              refine bind_ok_mpr hBmLT (bind_ok_mpr hLkLT (bind_ok_mpr hCmLT (bind_ok_mpr (require_unit_ok hLockReq) ?_)))
              simp only [hFC, Bool.false_eq_true, ↓reduceIte]; exact hRecT
          · simp only [hSd, Bool.false_eq_true, ↓reduceIte] at h
            refine ⟨s, t, hSim, StackStep.refl _ 24, BadSlotPres.refl, MetaPres.refl .., h, fun t' hRecT => ?_⟩
            unfold Program.checkAllLegsFreshLoop; simp only [hGe, ↓reduceDIte]
            refine bind_ok_mpr hActLT ?_; simp only [hAct, ↓reduceIte]
            exact bind_ok_mpr hSdLT (by simp only [hSd, Bool.false_eq_true, ↓reduceIte]; exact hRecT)
      · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at h
        refine ⟨s, t, hSim, StackStep.refl _ 24, BadSlotPres.refl, MetaPres.refl .., h, fun t' hRecT => ?_⟩
        unfold Program.checkAllLegsFreshLoop; simp only [hGe, ↓reduceDIte]
        exact bind_ok_mpr hActLT (by simp only [hAct, Bool.false_eq_true, ↓reduceIte]; exact hRecT)
    rcases hOne with ⟨s1, t1, hSim1, hSt1, hBp1, hMp1, hRecS, hWrapT⟩
    have hSp1 : StackRoom s1 ((MAX_LEGS - (idx + 1)).toNat * 24) :=
      hSt1.room_after (need := (MAX_LEGS - (idx + 1)).toNat * 24) (hSp.mono (by omega))
    have hFresh1 : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s1 freshCtx := fun hNz =>
      freshCtxSafe_of_metaPres (Nat.le_trans hSim.spGe (Nat.le_trans hSim.spHi hFHi)) hMp1 (hFresh hNz)
    obtain ⟨t', hRecT, hSim', hSt2, hBp2, hMp2⟩ := sim_checkAllLegsFreshLoop_locked hf hf1 hf2 h12 hF hLoF hLo1 hLo2 hFHi
      (hBadP.trans hBp1) hFresh1 hSim1 (idx + 1) hSp1 hRecS
    exact ⟨t', hWrapT t' hRecT, hSim', stackStep_mono (hSt1.trans hSt2) (by omega), hBp1.trans hBp2, hMp1.trans hMp2⟩
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have _ : idx.toNat < 8 := Nat.lt_of_not_ge fun hc => hGe (UInt64.le_iff_toNat_le.mpr (by have : MAX_LEGS.toNat = 8 := rfl; omega))
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]; omega

private theorem sim_requirePortfolioIm {mktK : Pubkey} {dData mData fData f1 f2 stackHi freshHi freshCtx curSlot : Ptr}
    {s0 s t s' : SvmState} (hf : PflPtrValid fData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size) (hF : fData = f1 ∨ fData = f2)
    (hLoF : stackHi.toNat ≤ fData.toNat) (hLo1 : stackHi.toNat ≤ f1.toNat) (hLo2 : stackHi.toNat ≤ f2.toNat)
    (hFHi : stackHi.toNat ≤ freshHi.toNat) (hBadP : BadSlotPres mktK f1 f2 s0 s0 s)
    (hFresh : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s freshCtx)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 192)
    (h : Program.requirePortfolioIm fData freshCtx curSlot s = .ok () s') :
    ∃ t', Program.requirePortfolioIm fData freshCtx curSlot t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 192 ∧
      BadSlotPres mktK f1 f2 s0 s s' ∧ MetaPres dData mData f1 f2 s s' := by
  have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
  have mkF : ∀ {o : UInt64}, o.toNat + 8 ≤ PflOff.headerSize.toNat →
      stackHi.toNat ≤ (fData + o).toNat ∧ (fData + o).toNat + 8 ≤ 2 ^ 64 ∧
      (∀ x, inSpan (fData + o) 8 x → ¬ BadAddr mktK f1 f2 s0 x) := fun {o} ho => by
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h976 : PflOff.size.toNat = 976 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hnw : (fData + o).toNat = fData.toNat + o.toNat := u64_add_toNat_noWrap (by have := hf.2; omega)
    have hHdrV : SpanValid fData PflOff.headerSize := ⟨hf.1, by have := hf.2; omega⟩
    refine ⟨by omega, by have := hf.2; omega, fun x hx => ?_⟩
    have hxH := hHdrV.inSpan_sub (by rw [h8n]; exact ho) hx
    rcases hF with rfl | rfl
    · exact badAddr_disj_hdr hf1 hf2 h12 hxH
    · exact fun hB => badAddr_disj_hdr hf2 hf1 (spansDisjoint_symm h12) hxH (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
  have hFc := mkF (o := PflOff.capital) (by decide)
  have hFl := mkF (o := PflOff.totalLockedMm) (by decide)
  have hFi := mkF (o := PflOff.totalIm) (by decide)
  unfold Program.requirePortfolioIm at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hLoop, h⟩
  obtain ⟨t1, hLoopT, hSim1, hSt1, hBp1, hMp1⟩ := sim_checkAllLegsFreshLoop_locked hf hf1 hf2 h12 hF hLoF hLo1 hLo2 hFHi
    hBadP hFresh hSim 0 (by rw [h192]; exact hSp) hLoop
  rw [h192] at hSt1
  rw [bind_ok_iff] at h; rcases h with ⟨cap, s2, hL1, h⟩; have ⟨hL1T, _⟩ := sim_loadU64 hSim1 hFc.1 hFc.2.1 hFc.2.2 hL1
  have hS2Eq : s2 = s1 := ((loadU64_ok_iff ..).mp hL1).2; rw [hS2Eq] at h
  rw [bind_ok_iff] at h; rcases h with ⟨lck, s3, hL2, h⟩; have ⟨hL2T, _⟩ := sim_loadU64 hSim1 hFl.1 hFl.2.1 hFl.2.2 hL2
  have hS3Eq : s3 = s1 := ((loadU64_ok_iff ..).mp hL2).2; rw [hS3Eq] at h
  rw [bind_ok_iff] at h; rcases h with ⟨totCap, s4, hCA, h⟩
  unfold checkedAdd64 at hCA; have ⟨hCAc, hCAp⟩ := bind_require_ok hCA; rw [pure_ok_iff] at hCAp; rcases hCAp with ⟨hTotEq, hS4⟩; subst totCap; subst s4
  rw [bind_ok_iff] at h; rcases h with ⟨tim, s5, hL3, hReq⟩; have ⟨hL3T, _⟩ := sim_loadU64 hSim1 hFi.1 hFi.2.1 hFi.2.2 hL3
  have hS5Eq : s5 = s1 := ((loadU64_ok_iff ..).mp hL3).2; rw [hS5Eq] at hReq
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hReqOk, rfl⟩
  refine ⟨t1, bind_ok_mpr hLoopT (bind_ok_mpr hL1T (bind_ok_mpr hL2T (bind_ok_mpr ?_ (bind_ok_mpr hL3T (require_unit_ok hReqOk))))),
    hSim1, hSt1, hBp1, hMp1⟩
  unfold checkedAdd64; exact bind_ok_mpr (require_unit_ok hCAc) rfl

private theorem checkedAdd64_state_eq {a b r : UInt64} {s : SvmState} (t : SvmState)
    (h : checkedAdd64 a b s = .ok r s) : checkedAdd64 a b t = .ok r t := by
  rcases (checkedAdd64_ok_iff ..).mp h with ⟨h1, h2, h3, _⟩
  exact (checkedAdd64_ok_iff ..).mpr ⟨h1, h2, h3, rfl⟩

private theorem SimAgree.weaken_hi {Bad : UInt64 → Prop} {h1 h2 : Ptr} {s t : SvmState}
    (hle : h1.toNat ≤ h2.toNat) (h : SimAgree Bad h1 s t) : SimAgree Bad h2 s t :=
  ⟨fun x hx => h.mem x (Nat.le_trans hle hx), h.badZ, h.spGe, Nat.le_trans h.spHi hle, h.slot⟩

private theorem sfp_legCloseCapU64 {mD fD mid : UInt64} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Program.legCloseCapU64 mD fD mid side s = .ok r s') :
    StackFramePres s s' 8 := by
  unfold Program.legCloseCapU64 at h
  rcases bind_pureM_ok (findLegLoop_pure fD mid 0) h with ⟨_, _, h⟩
  rcases ite_sol_cases h with h1 | h1
  · rw [pure_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩; exact StackFramePres.refl _ 8
  · have h1 := bind_loadU8_ok h1
    rcases ite_sol_cases h1 with h2 | h2
    · rw [pure_ok_iff] at h2; rcases h2 with ⟨_, rfl⟩; exact StackFramePres.refl _ 8
    · have h2 := bind_loadU64_ok h2
      rcases ite_sol_cases h2 with h3 | h3
      · rw [pure_ok_iff] at h3; rcases h3 with ⟨_, rfl⟩; exact StackFramePres.refl _ 8
      · have h3 := bind_loadU64_ok h3; have h3 := bind_loadU64_ok h3
        rcases ite_sol_cases h3 with h4 | h4
        · rw [pure_ok_iff] at h4; rcases h4 with ⟨_, rfl⟩; exact StackFramePres.refl _ 8
        · rcases ite_sol_cases h4 with h5 | h5
          · rw [pure_ok_iff] at h5; rcases h5 with ⟨_, rfl⟩; exact StackFramePres.refl _ 8
          · rw [bind_ok_iff] at h5; rcases h5 with ⟨_, sa, hMd, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
            exact sfp_mulDiv64 hSp hMd

private theorem sim_tradeCore_mode0_fin {mktK : Pubkey}
    {dData mData fLData fSData f1 f2 stackHi freshHi freshCtx curSlot slotL slotS oiL' oiS' rL' rS' adlL' adlS' rawAddL rawAddS : Ptr}
    {s0 s t s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hFL : fLData = f1 ∨ fLData = f2) (hFS : fSData = f1 ∨ fSData = f2)
    (hLoM : stackHi.toNat ≤ mData.toNat) (hLo1 : stackHi.toNat ≤ f1.toNat) (hLo2 : stackHi.toNat ≤ f2.toNat)
    (hFHi : stackHi.toNat ≤ freshHi.toNat) (hLtL : slotL.toNat < 8) (hLtS : slotS.toNat < 8)
    (hNotBadL : ¬ slotBad mktK fLData s0 slotL.toNat) (hNotBadS : ¬ slotBad mktK fSData s0 slotS.toNat)
    (hBp0A : BadSlotPres mktK f1 f2 s0 s0 s) (hFreshA : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s freshCtx)
    (hSimA : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSpA : StackRoom s 472)
    (hA : (do
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
      Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
      Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot) s = .ok () s') :
    ∃ t', (do
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
      Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
      Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot) t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 472 ∧ BadSlotPres mktK f1 f2 s0 s s' ∧
      MetaPres dData mData f1 f2 s s' := by
  have hBadHi := badAddr_hi (mktK := mktK) (s0 := s0) hf1 hf2 hLo1 hLo2
  have hLoFL : stackHi.toNat ≤ fLData.toNat := by rcases hFL with rfl | rfl; exact hLo1; exact hLo2
  have hLoFS : stackHi.toNat ≤ fSData.toNat := by rcases hFS with rfl | rfl; exact hLo1; exact hLo2
  have hMoL := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.oiLong) (w := 8) (by decide)
  have hMoS := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.oiShort) (w := 8) (by decide)
  have hMrL := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.rawBasisLong) (w := 8) (by decide)
  have hMrS := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.rawBasisShort) (w := 8) (by decide)
  have hMaL := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.adlLong) (w := 8) (by decide)
  have hMaS := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.adlShort) (w := 8) (by decide)
  have hNWM := fun {o : UInt64} (ho : o.toNat + 8 ≤ MktOff.size.toNat) => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  rw [bind_ok_iff] at hA; rcases hA with ⟨_, sa1, w1, hA⟩; obtain ⟨ta1, w1T, hSimA1, hSt1, hBpA1⟩ := sim_storeU64_bsp hf1 hf2 hSimA hMoL.2.1 hMoL.2.2.1 w1
  rw [bind_ok_iff] at hA; rcases hA with ⟨_, sa2, w2, hA⟩; obtain ⟨ta2, w2T, hSimA2, hSt2, hBpA2⟩ := sim_storeU64_bsp hf1 hf2 hSimA1 hMoS.2.1 hMoS.2.2.1 w2
  rw [bind_ok_iff] at hA; rcases hA with ⟨_, sa3, w3, hA⟩; obtain ⟨ta3, w3T, hSimA3, hSt3, hBpA3⟩ := sim_storeU64_bsp hf1 hf2 hSimA2 hMrL.2.1 hMrL.2.2.1 w3
  rw [bind_ok_iff] at hA; rcases hA with ⟨_, sa4, w4, hA⟩; obtain ⟨ta4, w4T, hSimA4, hSt4, hBpA4⟩ := sim_storeU64_bsp hf1 hf2 hSimA3 hMrS.2.1 hMrS.2.2.1 w4
  rw [bind_ok_iff] at hA; rcases hA with ⟨_, sa5, w5, hA⟩; obtain ⟨ta5, w5T, hSimA5, hSt5, hBpA5⟩ := sim_storeU64_bsp hf1 hf2 hSimA4 hMaL.2.1 hMaL.2.2.1 w5
  rw [bind_ok_iff] at hA; rcases hA with ⟨_, s11, w6, hA⟩; obtain ⟨t11, w6T, hSim11, hSt6, hBpA6⟩ := sim_storeU64_bsp hf1 hf2 hSimA5 hMaS.2.1 hMaS.2.2.1 w6
  have hStW : StackStep s s11 0 := ((((hSt1.trans hSt2).trans hSt3).trans hSt4).trans hSt5).trans hSt6
  have hBpW : BadSlotPres mktK f1 f2 s0 s s11 := ((((hBpA1.trans hBpA2).trans hBpA3).trans hBpA4).trans hBpA5).trans hBpA6
  have hMpW : MetaPres dData mData f1 f2 s s11 :=
    (mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w1).trans
    ((mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w2).trans
    ((mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w3).trans
    ((mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w4).trans
    ((mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w5).trans
     (mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w6)))))
  have hSp11 : StackRoom s11 472 := hStW.room_after hSpA
  rw [bind_ok_iff] at hA; rcases hA with ⟨_, s12, hCrL, hA⟩
  obtain ⟨t12, hCrLT, hSim12, hSt12, hBp12⟩ := sim_creditLegRaw hm hfL hf1 hf2 h12 hm1 hm2 hFL hLoM hLoFL hBadHi hLtL hNotBadL hSim11 (hSp11.mono (by omega)) hCrL
  have ⟨hMp12, _⟩ := mp_creditLegRaw (dData := dData) hm hfL hFL hLtL (hSp11.mono (by omega)) hCrL
  have hSp12 : StackRoom s12 432 := hSt12.room_after (need := 432) hSp11
  rw [bind_ok_iff] at hA; rcases hA with ⟨_, s13, hCrS, hA⟩
  obtain ⟨t13, hCrST, hSim13, hSt13, hBp13⟩ := sim_creditLegRaw hm hfS hf1 hf2 h12 hm1 hm2 hFS hLoM hLoFS hBadHi hLtS hNotBadS hSim12 (hSp12.mono (by omega)) hCrS
  have ⟨hMp13, _⟩ := mp_creditLegRaw (dData := dData) hm hfS hFS hLtS (hSp12.mono (by omega)) hCrS
  have hSp13 : StackRoom s13 392 := hSt13.room_after (need := 392) hSp12
  have hFresh13 : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s13 freshCtx := fun hNz =>
    freshCtxSafe_of_metaPres (Nat.le_trans hSimA.spGe (Nat.le_trans hSimA.spHi hFHi))
      (hMpW.trans (hMp12.trans hMp13)) (hFreshA hNz)
  rw [bind_ok_iff] at hA; rcases hA with ⟨_, s14, hImL, hImS⟩
  obtain ⟨t14, hImLT, hSim14, hSt14, hBp14, hMp14⟩ := sim_requirePortfolioIm hfL hf1 hf2 h12 hFL hLoFL hLo1 hLo2 hFHi
    ((hBp0A.trans hBpW).trans (hBp12.trans hBp13)) hFresh13 hSim13 (hSp13.mono (by omega)) hImL
  have hSp14 : StackRoom s14 200 := hSt14.room_after (need := 200) hSp13
  have hFresh14 : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s14 freshCtx := fun hNz =>
    freshCtxSafe_of_metaPres (Nat.le_trans hSim13.spGe (Nat.le_trans hSim13.spHi hFHi)) hMp14 (hFresh13 hNz)
  obtain ⟨t', hImST, hSim', hSt15, hBp15, hMp15⟩ := sim_requirePortfolioIm hfS hf1 hf2 h12 hFS hLoFS hLo1 hLo2 hFHi
    (((hBp0A.trans hBpW).trans (hBp12.trans hBp13)).trans hBp14) hFresh14 hSim14 (hSp14.mono (by omega)) hImS
  exact ⟨t', bind_ok_mpr w1T (bind_ok_mpr w2T (bind_ok_mpr w3T (bind_ok_mpr w4T (bind_ok_mpr w5T (bind_ok_mpr w6T
    (bind_ok_mpr hCrLT (bind_ok_mpr hCrST (bind_ok_mpr hImLT hImST)))))))),
    hSim', stackStep_mono (hStW.trans ((hSt12.trans hSt13).trans (hSt14.trans hSt15))) (by omega),
    (hBpW.trans (hBp12.trans hBp13)).trans (hBp14.trans hBp15), (hMpW.trans (hMp12.trans hMp13)).trans (hMp14.trans hMp15)⟩

private theorem sim_tradeCore_mode0 {mktK : Pubkey}
    {dData mData fLData fSData f1 f2 stackHi freshHi mktKeyPtr qty execPrice freshCtx curSlot mid : Ptr}
    {st : UInt8} {s0 s t s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hd1 : spansDisjoint dData DexOff.size f1 PflOff.size) (hd2 : spansDisjoint dData DexOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hFL : fLData = f1 ∨ fLData = f2) (hFS : fSData = f1 ∨ fSData = f2)
    (hLoD : stackHi.toNat ≤ dData.toNat) (hLoM : stackHi.toNat ≤ mData.toNat)
    (hLo1 : stackHi.toNat ≤ f1.toNat) (hLo2 : stackHi.toNat ≤ f2.toNat) (hFHi : stackHi.toNat ≤ freshHi.toNat)
    (hMK1 : stackHi.toNat ≤ mktKeyPtr.toNat) (hMK2 : mktKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hMKND : ∀ x, inSpan mktKeyPtr 32 x → ¬ DataSpan dData mData f1 f2 x) (hMKVal : readPubkey s mktKeyPtr = mktK)
    (hBp0 : BadSlotPres mktK f1 f2 s0 s0 s)
    (hFresh : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s freshCtx)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 696)
    (h : (do
      SolanaM.require (st == STATUS_ACTIVE) PErr.invalidStatus
      Program.checkOracleFresh mData curSlot
      let slotL ← Program.findOrAllocLegSlot fLData mktKeyPtr mid
      let slotS ← Program.findOrAllocLegSlot fSData mktKeyPtr mid
      let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS
      let sL ← loadU8 lpL LegOff.side; let sS ← loadU8 lpS LegOff.side
      SolanaM.require (sL == SIDE_FLAT || sL == SIDE_LONG) PErr.invalidSide
      SolanaM.require (sS == SIDE_FLAT || sS == SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false
      Program.applyExecSpread mData fLData fSData qty execPrice
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
      let maxOi ← loadU64 mData MktOff.maxOi
      let oiL' ← checkedAdd64 oiL qty; let oiS' ← checkedAdd64 oiS qty
      SolanaM.require (oiL' <= maxOi && oiS' <= maxOi) PErr.oiLimitExceeded
      let markP ← loadU64 mData MktOff.markPrice
      let openNot ← Math.mulDiv64Ceil (if oiL' > oiS' then oiL' else oiS') markP POS_SCALE
      SolanaM.require (openNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let rawAddL ← Program.postAdlRawAddU64 qty oiL rL; let rawAddS ← Program.postAdlRawAddU64 qty oiS rS
      let rL' ← checkedAdd64 rL rawAddL; let rS' ← checkedAdd64 rS rawAddS
      SolanaM.require (rL' <= MAX_RAW && rS' <= MAX_RAW && oiL' <= rL' && oiS' <= rS') PErr.oiLimitExceeded
      let adlL' ← Program.deriveAdlU64 oiL' rL'; let adlS' ← Program.deriveAdlU64 oiS' rS'
      let newRawL ← checkedAdd64 (← loadU64 lpL LegOff.rawBasis) rawAddL
      let newRawS ← checkedAdd64 (← loadU64 lpS LegOff.rawBasis) rawAddS
      SolanaM.require ((← Math.mulDiv64 newRawL adlL' ADL_ONE) > 0 && (← Math.mulDiv64 newRawS adlS' ADL_ONE) > 0) PErr.invalidParams
      let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then
        let cL ← loadU64 fLData PflOff.capital; let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee); storeU64 fSData PflOff.capital (cS - fee)
        Program.creditTradeFee dData mData (← checkedAdd64 fee fee)
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
      Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
      Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot) s = .ok () s') :
    ∃ t', (do
      SolanaM.require (st == STATUS_ACTIVE) PErr.invalidStatus
      Program.checkOracleFresh mData curSlot
      let slotL ← Program.findOrAllocLegSlot fLData mktKeyPtr mid
      let slotS ← Program.findOrAllocLegSlot fSData mktKeyPtr mid
      let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS
      let sL ← loadU8 lpL LegOff.side; let sS ← loadU8 lpS LegOff.side
      SolanaM.require (sL == SIDE_FLAT || sL == SIDE_LONG) PErr.invalidSide
      SolanaM.require (sS == SIDE_FLAT || sS == SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false
      Program.applyExecSpread mData fLData fSData qty execPrice
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
      let maxOi ← loadU64 mData MktOff.maxOi
      let oiL' ← checkedAdd64 oiL qty; let oiS' ← checkedAdd64 oiS qty
      SolanaM.require (oiL' <= maxOi && oiS' <= maxOi) PErr.oiLimitExceeded
      let markP ← loadU64 mData MktOff.markPrice
      let openNot ← Math.mulDiv64Ceil (if oiL' > oiS' then oiL' else oiS') markP POS_SCALE
      SolanaM.require (openNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let rawAddL ← Program.postAdlRawAddU64 qty oiL rL; let rawAddS ← Program.postAdlRawAddU64 qty oiS rS
      let rL' ← checkedAdd64 rL rawAddL; let rS' ← checkedAdd64 rS rawAddS
      SolanaM.require (rL' <= MAX_RAW && rS' <= MAX_RAW && oiL' <= rL' && oiS' <= rS') PErr.oiLimitExceeded
      let adlL' ← Program.deriveAdlU64 oiL' rL'; let adlS' ← Program.deriveAdlU64 oiS' rS'
      let newRawL ← checkedAdd64 (← loadU64 lpL LegOff.rawBasis) rawAddL
      let newRawS ← checkedAdd64 (← loadU64 lpS LegOff.rawBasis) rawAddS
      SolanaM.require ((← Math.mulDiv64 newRawL adlL' ADL_ONE) > 0 && (← Math.mulDiv64 newRawS adlS' ADL_ONE) > 0) PErr.invalidParams
      let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then
        let cL ← loadU64 fLData PflOff.capital; let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee); storeU64 fSData PflOff.capital (cS - fee)
        Program.creditTradeFee dData mData (← checkedAdd64 fee fee)
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
      Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
      Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot) t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 696 ∧ BadSlotPres mktK f1 f2 s0 s s' ∧
      MetaPres dData mData f1 f2 s s' := by
  have hBadHi := badAddr_hi (mktK := mktK) (s0 := s0) hf1 hf2 hLo1 hLo2
  have hLoFL : stackHi.toNat ≤ fLData.toNat := by rcases hFL with rfl | rfl; exact hLo1; exact hLo2
  have hLoFS : stackHi.toNat ≤ fSData.toNat := by rcases hFS with rfl | rfl; exact hLo1; exact hLo2
  have hMKNB : ∀ x, inSpan mktKeyPtr 32 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx hB =>
    hMKND x hx (by rcases badAddr_sub_pfls hf1 hf2 hB with hb | hb; exact Or.inr (Or.inr (Or.inl hb)); exact Or.inr (Or.inr (Or.inr hb)))
  have hMNB : ∀ x, inSpan mData MktOff.size x → ¬ BadAddr mktK f1 f2 s0 x := fun _ hx => badAddr_disj_span hf1 hf2 hm1 hm2 hx
  have ⟨hStAct, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s0a, hOra, h⟩
  obtain ⟨hOraT, hS0a⟩ := sim_checkOracleFresh hm hLoM hMNB hSim hOra; subst s0a
  rw [bind_ok_iff] at h; rcases h with ⟨slotL, s1, hFL1, h⟩
  have hZaL := badSlotPres_to_hZeroAct hfL hFL hBp0
  obtain ⟨t1, hFLT, hSim1, hLtL, hAlL⟩ := sim_findOrAllocLegSlot hfL hf1 hf2 h12 hFL hLoFL hMK1 hMK2 hMKNB hZaL hSim hFL1
  have hBp1 := badSlotPres_findOrAllocLegSlot hfL hf1 hf2 h12 hFL hBp0 hFL1
  have ⟨hMp1, hSp1Eq⟩ := mp_findOrAllocLegSlot (dData := dData) (mData := mData) hfL hFL hFL1
  have hNotBadL : ¬ slotBad mktK fLData s0 slotL.toNat :=
    badSlotPres_not_bad_of_alloc hfL hFL hBp0 hLtL (hAlL.imp id fun hm => hm.trans hMKVal)
  rw [bind_ok_iff] at h; rcases h with ⟨slotS, s2, hFS2, h⟩
  have hBp01 : BadSlotPres mktK f1 f2 s0 s0 s1 := hBp0.trans hBp1
  have hZaS := badSlotPres_to_hZeroAct hfS hFS hBp01
  obtain ⟨t2, hFST, hSim2, hLtS, hAlS⟩ := sim_findOrAllocLegSlot hfS hf1 hf2 h12 hFS hLoFS hMK1 hMK2 hMKNB hZaS hSim1 hFS2
  have hBp2 := badSlotPres_findOrAllocLegSlot hfS hf1 hf2 h12 hFS hBp01 hFS2
  have ⟨hMp2, hSp2Eq⟩ := mp_findOrAllocLegSlot (dData := dData) (mData := mData) hfS hFS hFS2
  have hMKVal1 : readPubkey s1 mktKeyPtr = mktK := (readPubkey_eq_of_memEqRange hMK2 fun x hx =>
    hMp1.2 x (Nat.le_trans hSim.spGe (Nat.le_trans hSim.spHi (Nat.le_trans hMK1 hx.1))) (hMKND x hx)).trans hMKVal
  have hNotBadS : ¬ slotBad mktK fSData s0 slotS.toNat :=
    badSlotPres_not_bad_of_alloc hfS hFS hBp01 hLtS (hAlS.imp id fun hm => hm.trans hMKVal1)
  have hLsL := mkL1 mktK s0 hfL hf1 hf2 h12 hFL hLoFL hLtL hNotBadL (o := LegOff.side) (by decide)
  have hLsS := mkL1 mktK s0 hfS hf1 hf2 h12 hFS hLoFS hLtS hNotBadS (o := LegOff.side) (by decide)
  have hLrL := mkL8 mktK s0 hfL hf1 hf2 h12 hFL hLoFL hLtL hNotBadL (o := LegOff.rawBasis) (by decide)
  have hLrS := mkL8 mktK s0 hfS hf1 hf2 h12 hFS hLoFS hLtS hNotBadS (o := LegOff.rawBasis) (by decide)
  rw [bind_ok_iff] at h; rcases h with ⟨sL, s2a, hLsL', h⟩
  have ⟨hLsLT, hSim2a⟩ := sim_loadU8 hSim2 hLsL.1 hLsL.2.2 hLsL'
  have hs2a : s2a = s2 := ((loadU8_ok_iff ..).mp hLsL').2; subst s2a
  rw [bind_ok_iff] at h; rcases h with ⟨sS, s2b, hLsS', h⟩
  have ⟨hLsST, hSim2b⟩ := sim_loadU8 hSim2a hLsS.1 hLsS.2.2 hLsS'
  have hs2b : s2b = s2 := ((loadU8_ok_iff ..).mp hLsS').2; subst s2b
  have ⟨hReqL, h⟩ := bind_require_ok h; have ⟨hReqS, h⟩ := bind_require_ok h
  have hSp2 : StackRoom s2 696 := by unfold StackRoom at hSp ⊢; rwa [hSp2Eq, hSp1Eq]
  rw [bind_ok_iff] at h; rcases h with ⟨_, s3, hSetL, h⟩
  obtain ⟨t3, hSetLT, hSim3, hSt3, hBp3⟩ := sim_settleAndRefreshLeg_noBk hd hm hfL hf1 hf2 h12 hd1 hd2 hm1 hm2 hFL hLoD hLoM hLoFL hBadHi hLtL hNotBadL hSim2b (hSp2.mono (by omega)) hSetL
  have ⟨hMp3, _⟩ := mp_settleAndRefreshLeg_noBk hd hm hfL hFL hLtL (hSp2.mono (by omega)) hSetL
  have hSp3 : StackRoom s3 640 := hSt3.room_after (need := 640) hSp2
  rw [bind_ok_iff] at h; rcases h with ⟨_, s4, hSetS, h⟩
  obtain ⟨t4, hSetST, hSim4, hSt4, hBp4⟩ := sim_settleAndRefreshLeg_noBk hd hm hfS hf1 hf2 h12 hd1 hd2 hm1 hm2 hFS hLoD hLoM hLoFS hBadHi hLtS hNotBadS hSim3 (hSp3.mono (by omega)) hSetS
  have ⟨hMp4, _⟩ := mp_settleAndRefreshLeg_noBk hd hm hfS hFS hLtS (hSp3.mono (by omega)) hSetS
  have hSp4 : StackRoom s4 584 := hSt4.room_after (need := 584) hSp3
  rw [bind_ok_iff] at h; rcases h with ⟨_, s5, hSpr, h⟩
  obtain ⟨t5, hSprT, hSim5, hSt5, hBp5⟩ := sim_applyExecSpread hm hfL hfS hf1 hf2 h12 hm1 hm2 hFL hFS hLoM hLoFL hLoFS hBadHi hSim4 (hSp4.mono (by omega)) hSpr
  have ⟨hMp5, _⟩ := mp_applyExecSpread (dData := dData) hfL hfS hFL hFS (hSp4.mono (by omega)) hSpr
  have hSp5 : StackRoom s5 568 := hSt5.room_after (need := 568) hSp4
  have hMoL := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.oiLong) (w := 8) (by decide)
  have hMoS := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.oiShort) (w := 8) (by decide)
  have hMrL := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.rawBasisLong) (w := 8) (by decide)
  have hMrS := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.rawBasisShort) (w := 8) (by decide)
  have hMmx := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.maxOi) (w := 8) (by decide)
  have hMmp := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.markPrice) (w := 8) (by decide)
  have hMaL := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.adlLong) (w := 8) (by decide)
  have hMaS := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.adlShort) (w := 8) (by decide)
  have hMtf := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.tradeFeeBps) (w := 8) (by decide)
  rw [bind_ok_iff] at h; rcases h with ⟨oiL, sa1, hl1, h⟩; have ⟨hl1T, hSima1⟩ := sim_loadU64 hSim5 hMoL.1 hMoL.2.1 hMoL.2.2.2 hl1; cases ((loadU64_ok_iff ..).mp hl1).2
  rw [bind_ok_iff] at h; rcases h with ⟨oiS, sa2, hl2, h⟩; have ⟨hl2T, hSima2⟩ := sim_loadU64 hSima1 hMoS.1 hMoS.2.1 hMoS.2.2.2 hl2; cases ((loadU64_ok_iff ..).mp hl2).2
  rw [bind_ok_iff] at h; rcases h with ⟨rL, sa3, hl3, h⟩; have ⟨hl3T, hSima3⟩ := sim_loadU64 hSima2 hMrL.1 hMrL.2.1 hMrL.2.2.2 hl3; cases ((loadU64_ok_iff ..).mp hl3).2
  rw [bind_ok_iff] at h; rcases h with ⟨rS, sa4, hl4, h⟩; have ⟨hl4T, hSima4⟩ := sim_loadU64 hSima3 hMrS.1 hMrS.2.1 hMrS.2.2.2 hl4; cases ((loadU64_ok_iff ..).mp hl4).2
  rw [bind_ok_iff] at h; rcases h with ⟨maxOi, sa5, hl5, h⟩; have ⟨hl5T, hSima5⟩ := sim_loadU64 hSima4 hMmx.1 hMmx.2.1 hMmx.2.2.2 hl5; cases ((loadU64_ok_iff ..).mp hl5).2
  rcases bind_pureM_ok (PureM.checkedAdd64 oiL qty) h with ⟨oiL', hCa1, h⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 oiS qty) h with ⟨oiS', hCa2, h⟩
  have ⟨hReqOi, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨markP, sa6, hl6, h⟩; have ⟨hl6T, hSima6⟩ := sim_loadU64 hSima5 hMmp.1 hMmp.2.1 hMmp.2.2.2 hl6; cases ((loadU64_ok_iff ..).mp hl6).2
  rw [bind_ok_iff] at h; rcases h with ⟨openNot, s6, hOn, h⟩
  obtain ⟨t6, hOnT, hSim6⟩ := sim_mulDiv64Ceil hSima6 hBadHi (hSp5.mono (by omega)) hOn
  have sf6 := sfp_mulDiv64Ceil (hSp5.mono (by omega)) hOn
  have hSp6 : StackRoom s6 560 := sf6.1.room_after (need := 560) hSp5
  have ⟨hReqOn, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨rawAddL, s7, hRal, h⟩
  obtain ⟨t7, hRalT, hSim7⟩ := sim_postAdlRawAddU64 hSim6 hBadHi (hSp6.mono (by omega)) hRal
  have sf7 := sfp_postAdlRawAddU64 (hSp6.mono (by omega)) hRal
  have hSp7 : StackRoom s7 552 := sf7.1.room_after (need := 552) hSp6
  rw [bind_ok_iff] at h; rcases h with ⟨rawAddS, s8, hRas, h⟩
  obtain ⟨t8, hRasT, hSim8⟩ := sim_postAdlRawAddU64 hSim7 hBadHi (hSp7.mono (by omega)) hRas
  have sf8 := sfp_postAdlRawAddU64 (hSp7.mono (by omega)) hRas
  have hSp8 : StackRoom s8 544 := sf8.1.room_after (need := 544) hSp7
  rcases bind_pureM_ok (PureM.checkedAdd64 rL rawAddL) h with ⟨rL', hCa3, h⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 rS rawAddS) h with ⟨rS', hCa4, h⟩
  have ⟨hReqR, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨adlL', s8a, hDl, h⟩
  obtain ⟨t8a, hDlT, hSim8a⟩ := sim_deriveAdlU64 hSim8 hBadHi (hSp8.mono (by omega)) hDl
  have sf8a := sfp_deriveAdlU64 (hSp8.mono (by omega)) hDl
  have hSp8a : StackRoom s8a 536 := sf8a.1.room_after (need := 536) hSp8
  rw [bind_ok_iff] at h; rcases h with ⟨adlS', s8b, hDs, h⟩
  obtain ⟨t8b, hDsT, hSim8b⟩ := sim_deriveAdlU64 hSim8a hBadHi (hSp8a.mono (by omega)) hDs
  have sf8b := sfp_deriveAdlU64 (hSp8a.mono (by omega)) hDs
  have hSp8b : StackRoom s8b 528 := sf8b.1.room_after (need := 528) hSp8a
  rw [bind_ok_iff] at h; rcases h with ⟨rlB, sb1, hLb1, h⟩; have ⟨hLb1T, hSimb1⟩ := sim_loadU64 hSim8b hLrL.1 hLrL.2.1 hLrL.2.2.2 hLb1; cases ((loadU64_ok_iff ..).mp hLb1).2
  rcases bind_pureM_ok (PureM.checkedAdd64 rlB rawAddL) h with ⟨newRawL, hCa5, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨rsB, sb2, hLb2, h⟩; have ⟨hLb2T, hSimb2⟩ := sim_loadU64 hSimb1 hLrS.1 hLrS.2.1 hLrS.2.2.2 hLb2; cases ((loadU64_ok_iff ..).mp hLb2).2
  rcases bind_pureM_ok (PureM.checkedAdd64 rsB rawAddS) h with ⟨newRawS, hCa6, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨eL, s8c, hEl, h⟩
  obtain ⟨t8c, hElT, hSim8c⟩ := sim_mulDiv64 hSimb2 hBadHi (hSp8b.mono (by omega)) hEl
  have sf8c := sfp_mulDiv64 (hSp8b.mono (by omega)) hEl
  have hSp8c : StackRoom s8c 520 := sf8c.1.room_after (need := 520) hSp8b
  rw [bind_ok_iff] at h; rcases h with ⟨eS, s8d, hEs, h⟩
  obtain ⟨t8d, hEsT, hSim8d⟩ := sim_mulDiv64 hSim8c hBadHi (hSp8c.mono (by omega)) hEs
  have sf8d := sfp_mulDiv64 (hSp8c.mono (by omega)) hEs
  have hSp8d : StackRoom s8d 512 := sf8d.1.room_after (need := 512) hSp8c
  have ⟨hReqE, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨tfBps, sb3, hTf, h⟩; have ⟨hTfT, hSimb3⟩ := sim_loadU64 hSim8d hMtf.1 hMtf.2.1 hMtf.2.2.2 hTf; cases ((loadU64_ok_iff ..).mp hTf).2
  rw [bind_ok_iff] at h; rcases h with ⟨fee, s9, hFee, h⟩
  obtain ⟨t9, hFeeT, hSim9⟩ := sim_computeMarginReq hSimb3 hBadHi (hSp8d.mono (by omega)) hFee
  have sf9 := sfp_computeMarginReq (hSp8d.mono (by omega)) hFee
  have hSp9 : StackRoom s9 496 := sf9.1.room_after (need := 496) hSp8d
  have stA1 := stackStep_mono ((hSt3.trans hSt4).trans hSt5) (by omega : 56 + 56 + 16 ≤ 128)
  have stA2 := stackStep_mono ((sf6.1.trans sf7.1).trans sf8.1) (by omega : 8 + 8 + 8 ≤ 24)
  have stA3 := stackStep_mono ((((sf8a.1.trans sf8b.1).trans sf8c.1).trans sf8d.1).trans sf9.1) (by omega : 8 + 8 + 8 + 8 + 16 ≤ 48)
  have hStPre : StackStep s s9 200 :=
    stackStep_mono (((stackStep_of_spEq (hSp2Eq.trans hSp1Eq)).trans stA1).trans (stA2.trans stA3)) (by omega)
  have hBpPre : BadSlotPres mktK f1 f2 s0 s s9 :=
    have bpB1 : BadSlotPres mktK f1 f2 s0 s5 s8 :=
      ((badSlotPres_of_stackOnly hf1 hf2 (sf6.hi hSp5.2)).trans (badSlotPres_of_stackOnly hf1 hf2 (sf7.hi hSp6.2))).trans
      (badSlotPres_of_stackOnly hf1 hf2 (sf8.hi hSp7.2))
    have bpB2 : BadSlotPres mktK f1 f2 s0 s8 s9 :=
      ((((badSlotPres_of_stackOnly hf1 hf2 (sf8a.hi hSp8.2)).trans (badSlotPres_of_stackOnly hf1 hf2 (sf8b.hi hSp8a.2))).trans
        (badSlotPres_of_stackOnly hf1 hf2 (sf8c.hi hSp8b.2))).trans (badSlotPres_of_stackOnly hf1 hf2 (sf8d.hi hSp8c.2))).trans
        (badSlotPres_of_stackOnly hf1 hf2 (sf9.hi hSp8d.2))
    ((hBp1.trans hBp2).trans ((hBp3.trans hBp4).trans hBp5)).trans (bpB1.trans bpB2)
  have mpA : MetaPres dData mData f1 f2 s s5 := (hMp1.trans hMp2).trans ((hMp3.trans hMp4).trans hMp5)
  have mpB1 : MetaPres dData mData f1 f2 s5 s8 :=
    ((MetaPres.of_sfp dData mData sf6).trans (MetaPres.of_sfp dData mData sf7)).trans (MetaPres.of_sfp dData mData sf8)
  have mpB2 : MetaPres dData mData f1 f2 s8 s9 :=
    ((((MetaPres.of_sfp dData mData sf8a).trans (MetaPres.of_sfp dData mData sf8b)).trans
      (MetaPres.of_sfp dData mData sf8c)).trans (MetaPres.of_sfp dData mData sf8d)).trans (MetaPres.of_sfp dData mData sf9)
  have hMpPre : MetaPres dData mData f1 f2 s s9 := mpA.trans (mpB1.trans mpB2)
  have hFLc := mkF8 mktK s0 hfL hf1 hf2 h12 hFL hLoFL (o := PflOff.capital) (by decide)
  have hFSc := mkF8 mktK s0 hfS hf1 hf2 h12 hFS hLoFS (o := PflOff.capital) (by decide)
  have finAfterFee : ∀ {sa ta : SvmState},
      SimAgree (BadAddr mktK f1 f2 s0) stackHi sa ta → StackRoom sa 472 →
      BadSlotPres mktK f1 f2 s0 s0 sa → (freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 sa freshCtx) →
      (do
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
        Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
        Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
        Program.requirePortfolioIm fLData freshCtx curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot) sa = .ok () s' →
      ∃ t', (do
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
        Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
        Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
        Program.requirePortfolioIm fLData freshCtx curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot) ta = .ok () t' ∧
        SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep sa s' 472 ∧ BadSlotPres mktK f1 f2 s0 sa s' ∧
        MetaPres dData mData f1 f2 sa s' := fun {sa ta} hSimA hSpA hBp0A hFreshA hA => by
    have hNWM := fun {o : UInt64} (ho : o.toNat + 8 ≤ MktOff.size.toNat) => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, sa1, w1, hA⟩; obtain ⟨ta1, w1T, hSimA1, hSt1, hBpA1⟩ := sim_storeU64_bsp hf1 hf2 hSimA hMoL.2.1 hMoL.2.2.1 w1
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, sa2, w2, hA⟩; obtain ⟨ta2, w2T, hSimA2, hSt2, hBpA2⟩ := sim_storeU64_bsp hf1 hf2 hSimA1 hMoS.2.1 hMoS.2.2.1 w2
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, sa3, w3, hA⟩; obtain ⟨ta3, w3T, hSimA3, hSt3, hBpA3⟩ := sim_storeU64_bsp hf1 hf2 hSimA2 hMrL.2.1 hMrL.2.2.1 w3
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, sa4, w4, hA⟩; obtain ⟨ta4, w4T, hSimA4, hSt4, hBpA4⟩ := sim_storeU64_bsp hf1 hf2 hSimA3 hMrS.2.1 hMrS.2.2.1 w4
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, sa5, w5, hA⟩; obtain ⟨ta5, w5T, hSimA5, hSt5, hBpA5⟩ := sim_storeU64_bsp hf1 hf2 hSimA4 hMaL.2.1 hMaL.2.2.1 w5
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, s11, w6, hA⟩; obtain ⟨t11, w6T, hSim11, hSt6, hBpA6⟩ := sim_storeU64_bsp hf1 hf2 hSimA5 hMaS.2.1 hMaS.2.2.1 w6
    have hStW : StackStep sa s11 0 := ((((hSt1.trans hSt2).trans hSt3).trans hSt4).trans hSt5).trans hSt6
    have hBpW : BadSlotPres mktK f1 f2 s0 sa s11 := ((((hBpA1.trans hBpA2).trans hBpA3).trans hBpA4).trans hBpA5).trans hBpA6
    have hMpW : MetaPres dData mData f1 f2 sa s11 :=
      (mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w1).trans
      ((mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w2).trans
      ((mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w3).trans
      ((mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w4).trans
      ((mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w5).trans
       (mp_storeU64 (hNWM (by decide)) (fun _ hx => dataSpanM hm (by decide) hx) w6)))))
    have hSp11 : StackRoom s11 472 := hStW.room_after hSpA
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, s12, hCrL, hA⟩
    obtain ⟨t12, hCrLT, hSim12, hSt12, hBp12⟩ := sim_creditLegRaw hm hfL hf1 hf2 h12 hm1 hm2 hFL hLoM hLoFL hBadHi hLtL hNotBadL hSim11 (hSp11.mono (by omega)) hCrL
    have ⟨hMp12, _⟩ := mp_creditLegRaw (dData := dData) hm hfL hFL hLtL (hSp11.mono (by omega)) hCrL
    have hSp12 : StackRoom s12 432 := hSt12.room_after (need := 432) hSp11
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, s13, hCrS, hA⟩
    obtain ⟨t13, hCrST, hSim13, hSt13, hBp13⟩ := sim_creditLegRaw hm hfS hf1 hf2 h12 hm1 hm2 hFS hLoM hLoFS hBadHi hLtS hNotBadS hSim12 (hSp12.mono (by omega)) hCrS
    have ⟨hMp13, _⟩ := mp_creditLegRaw (dData := dData) hm hfS hFS hLtS (hSp12.mono (by omega)) hCrS
    have hSp13 : StackRoom s13 392 := hSt13.room_after (need := 392) hSp12
    have hFresh13 : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s13 freshCtx := fun hNz =>
      freshCtxSafe_of_metaPres (Nat.le_trans hSimA.spGe (Nat.le_trans hSimA.spHi hFHi))
        (hMpW.trans (hMp12.trans hMp13)) (hFreshA hNz)
    rw [bind_ok_iff] at hA; rcases hA with ⟨_, s14, hImL, hImS⟩
    obtain ⟨t14, hImLT, hSim14, hSt14, hBp14, hMp14⟩ := sim_requirePortfolioIm hfL hf1 hf2 h12 hFL hLoFL hLo1 hLo2 hFHi
      ((hBp0A.trans hBpW).trans (hBp12.trans hBp13)) hFresh13 hSim13 (hSp13.mono (by omega)) hImL
    have hSp14 : StackRoom s14 200 := hSt14.room_after (need := 200) hSp13
    have hFresh14 : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s14 freshCtx := fun hNz =>
      freshCtxSafe_of_metaPres (Nat.le_trans hSim13.spGe (Nat.le_trans hSim13.spHi hFHi)) hMp14 (hFresh13 hNz)
    obtain ⟨t', hImST, hSim', hSt15, hBp15, hMp15⟩ := sim_requirePortfolioIm hfS hf1 hf2 h12 hFS hLoFS hLo1 hLo2 hFHi
      (((hBp0A.trans hBpW).trans (hBp12.trans hBp13)).trans hBp14) hFresh14 hSim14 (hSp14.mono (by omega)) hImS
    refine ⟨t', bind_ok_mpr w1T (bind_ok_mpr w2T (bind_ok_mpr w3T (bind_ok_mpr w4T (bind_ok_mpr w5T (bind_ok_mpr w6T
      (bind_ok_mpr hCrLT (bind_ok_mpr hCrST (bind_ok_mpr hImLT hImST)))))))),
      hSim', stackStep_mono (hStW.trans ((hSt12.trans hSt13).trans (hSt14.trans hSt15))) (by omega),
      (hBpW.trans (hBp12.trans hBp13)).trans (hBp14.trans hBp15), (hMpW.trans (hMp12.trans hMp13)).trans (hMp14.trans hMp15)⟩
  have hFresh9 : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s9 freshCtx := fun hNz =>
    freshCtxSafe_of_metaPres (Nat.le_trans hSim.spGe (Nat.le_trans hSim.spHi hFHi)) hMpPre (hFresh hNz)
  have hBp09 : BadSlotPres mktK f1 f2 s0 s0 s9 := hBp0.trans hBpPre
  have finAfterFee : ∀ {sa ta : SvmState},
      SimAgree (BadAddr mktK f1 f2 s0) stackHi sa ta → StackRoom sa 472 →
      BadSlotPres mktK f1 f2 s0 s0 sa → (freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 sa freshCtx) →
      (do
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
        Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
        Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
        Program.requirePortfolioIm fLData freshCtx curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot) sa = .ok () s' →
      ∃ t', (do
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
        Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
        Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
        Program.requirePortfolioIm fLData freshCtx curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot) ta = .ok () t' ∧
        SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep sa s' 472 ∧ BadSlotPres mktK f1 f2 s0 sa s' ∧
        MetaPres dData mData f1 f2 sa s' := fun hSimA hSpA hBp0A hFreshA hA =>
    sim_tradeCore_mode0_fin hm hfL hfS hf1 hf2 h12 hm1 hm2 hFL hFS hLoM hLo1 hLo2 hFHi
      hLtL hLtS hNotBadL hNotBadS hBp0A hFreshA hSimA hSpA hA
  have hTailPair : ∃ t', (if fee > 0 then do
        let cL ← loadU64 fLData PflOff.capital; let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee); storeU64 fSData PflOff.capital (cS - fee)
        Program.creditTradeFee dData mData (← checkedAdd64 fee fee)
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
        Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
        Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
        Program.requirePortfolioIm fLData freshCtx curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot
      else do
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
        Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
        Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
        Program.requirePortfolioIm fLData freshCtx curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot) t9 = .ok () t' ∧
        SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s9 s' 496 ∧
        BadSlotPres mktK f1 f2 s0 s9 s' ∧ MetaPres dData mData f1 f2 s9 s' := by
    by_cases hFeePos : fee > 0
    · simp only [hFeePos, ↓reduceIte] at h ⊢
      rw [bind_ok_iff] at h; rcases h with ⟨cL, sa1, hcL, h⟩; have ⟨hcLT, hSima1⟩ := sim_loadU64 hSim9 hFLc.1 hFLc.2.1 hFLc.2.2.2 hcL; cases ((loadU64_ok_iff ..).mp hcL).2
      rw [bind_ok_iff] at h; rcases h with ⟨cS, sa2, hcS, h⟩; have ⟨hcST, hSima2⟩ := sim_loadU64 hSima1 hFSc.1 hFSc.2.1 hFSc.2.2.2 hcS; cases ((loadU64_ok_iff ..).mp hcS).2
      have ⟨hReqF, h⟩ := bind_require_ok h
      rw [bind_ok_iff] at h; rcases h with ⟨_, sa3, hwL, h⟩; obtain ⟨ta3, hwLT, hSima3, hStL, hBpL⟩ := sim_storeU64_bsp hf1 hf2 hSima2 hFLc.2.1 hFLc.2.2.1 hwL
      rw [bind_ok_iff] at h; rcases h with ⟨_, sa4, hwS, h⟩; obtain ⟨ta4, hwST, hSima4, hStS, hBpS⟩ := sim_storeU64_bsp hf1 hf2 hSima3 hFSc.2.1 hFSc.2.2.1 hwS
      rcases bind_pureM_ok (PureM.checkedAdd64 fee fee) h with ⟨totFee, hCaF, h⟩
      rw [bind_ok_iff] at h; rcases h with ⟨_, s10, hCrF, hRest⟩
      obtain ⟨t10, hCrFT, hSim10, hStF, hBpF⟩ := sim_creditTradeFee hd hm hf1 hf2 hd1 hd2 hm1 hm2 hLoD hLoM hSima4 hCrF
      have ⟨hMpF, _⟩ := mp_creditTradeFee (f1 := f1) (f2 := f2) hd hm hCrF
      have hMpFee : MetaPres dData mData f1 f2 s9 s10 :=
        (mp_storeU64 hFLc.2.1 (fun _ hx => dataSpanF hfL hFL (by decide) hx) hwL).trans
        ((mp_storeU64 hFSc.2.1 (fun _ hx => dataSpanF hfS hFS (by decide) hx) hwS).trans hMpF)
      have hStFee : StackStep s9 s10 0 := (hStL.trans hStS).trans hStF
      have hBpFee : BadSlotPres mktK f1 f2 s0 s9 s10 := (hBpL.trans hBpS).trans hBpF
      have hFresh10 : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s10 freshCtx := fun hNz =>
        freshCtxSafe_of_metaPres (Nat.le_trans hSim9.spGe (Nat.le_trans hSim9.spHi hFHi)) hMpFee (hFresh9 hNz)
      obtain ⟨t', hFinT, hSim', hStFin, hBpFin, hMpFin⟩ := finAfterFee hSim10 (hStFee.room_after (need := 472) (hSp9.mono (by omega)))
        (hBp09.trans hBpFee) hFresh10 hRest
      exact ⟨t', bind_ok_mpr hcLT (bind_ok_mpr hcST (bind_ok_mpr (require_unit_ok hReqF) (bind_ok_mpr hwLT (bind_ok_mpr hwST
        (bind_ok_mpr (checkedAdd64_state_eq _ hCaF) (bind_ok_mpr hCrFT hFinT)))))),
        hSim', stackStep_mono (hStFee.trans hStFin) (by omega), hBpFee.trans hBpFin, hMpFee.trans hMpFin⟩
    · simp only [hFeePos, ↓reduceIte] at h ⊢
      obtain ⟨t', hFinT, hSim', hStFin, hBpFin, hMpFin⟩ := finAfterFee hSim9 (hSp9.mono (by omega)) hBp09 hFresh9 h
      exact ⟨t', hFinT, hSim', stackStep_mono hStFin (by omega), hBpFin, hMpFin⟩
  obtain ⟨t', h9T, hSim', hStFin, hBpFin, hMpFin⟩ := hTailPair
  have h8bT : (do
      let rlB ← loadU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis
      let newRawL ← checkedAdd64 rlB rawAddL
      let rsB ← loadU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis
      let newRawS ← checkedAdd64 rsB rawAddS
      SolanaM.require ((← Math.mulDiv64 newRawL adlL' ADL_ONE) > 0 && (← Math.mulDiv64 newRawS adlS' ADL_ONE) > 0) PErr.invalidParams
      let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then
        let cL ← loadU64 fLData PflOff.capital; let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee); storeU64 fSData PflOff.capital (cS - fee)
        Program.creditTradeFee dData mData (← checkedAdd64 fee fee)
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
      Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
      Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot) t8b = .ok () t' :=
    bind_ok_mpr hLb1T (bind_ok_mpr (checkedAdd64_state_eq _ hCa5) (bind_ok_mpr hLb2T (bind_ok_mpr (checkedAdd64_state_eq _ hCa6)
      (bind_ok_mpr hElT (bind_ok_mpr hEsT (bind_ok_mpr (require_unit_ok hReqE) (bind_ok_mpr hTfT (bind_ok_mpr hFeeT h9T))))))))
  have h5T : (do
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
      let maxOi ← loadU64 mData MktOff.maxOi
      let oiL' ← checkedAdd64 oiL qty; let oiS' ← checkedAdd64 oiS qty
      SolanaM.require (oiL' <= maxOi && oiS' <= maxOi) PErr.oiLimitExceeded
      let markP ← loadU64 mData MktOff.markPrice
      let openNot ← Math.mulDiv64Ceil (if oiL' > oiS' then oiL' else oiS') markP POS_SCALE
      SolanaM.require (openNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let rawAddL ← Program.postAdlRawAddU64 qty oiL rL; let rawAddS ← Program.postAdlRawAddU64 qty oiS rS
      let rL' ← checkedAdd64 rL rawAddL; let rS' ← checkedAdd64 rS rawAddS
      SolanaM.require (rL' <= MAX_RAW && rS' <= MAX_RAW && oiL' <= rL' && oiS' <= rS') PErr.oiLimitExceeded
      let adlL' ← Program.deriveAdlU64 oiL' rL'; let adlS' ← Program.deriveAdlU64 oiS' rS'
      let newRawL ← checkedAdd64 (← loadU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis) rawAddL
      let newRawS ← checkedAdd64 (← loadU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis) rawAddS
      SolanaM.require ((← Math.mulDiv64 newRawL adlL' ADL_ONE) > 0 && (← Math.mulDiv64 newRawS adlS' ADL_ONE) > 0) PErr.invalidParams
      let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then
        let cL ← loadU64 fLData PflOff.capital; let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee); storeU64 fSData PflOff.capital (cS - fee)
        Program.creditTradeFee dData mData (← checkedAdd64 fee fee)
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
      Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
      Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot) t5 = .ok () t' :=
    bind_ok_mpr hl1T (bind_ok_mpr hl2T (bind_ok_mpr hl3T (bind_ok_mpr hl4T (bind_ok_mpr hl5T
      (bind_ok_mpr (checkedAdd64_state_eq _ hCa1) (bind_ok_mpr (checkedAdd64_state_eq _ hCa2)
        (bind_ok_mpr (require_unit_ok hReqOi) (bind_ok_mpr hl6T (bind_ok_mpr hOnT (bind_ok_mpr (require_unit_ok hReqOn)
          (bind_ok_mpr hRalT (bind_ok_mpr hRasT (bind_ok_mpr (checkedAdd64_state_eq _ hCa3)
            (bind_ok_mpr (checkedAdd64_state_eq _ hCa4) (bind_ok_mpr (require_unit_ok hReqR)
              (bind_ok_mpr hDlT (bind_ok_mpr hDsT h8bT)))))))))))))))))
  exact ⟨t', bind_ok_mpr (require_unit_ok hStAct) (bind_ok_mpr hOraT (bind_ok_mpr hFLT (bind_ok_mpr hFST
      (bind_ok_mpr hLsLT (bind_ok_mpr hLsST (bind_ok_mpr (require_unit_ok hReqL) (bind_ok_mpr (require_unit_ok hReqS)
        (bind_ok_mpr hSetLT (bind_ok_mpr hSetST (bind_ok_mpr hSprT h5T)))))))))),
    hSim', stackStep_mono (hStPre.trans hStFin) (by omega), hBpPre.trans hBpFin, hMpPre.trans hMpFin⟩

private theorem sim_tradeCore_mode1 {mktK : Pubkey}
    {dData mData fLData fSData f1 f2 stackHi freshHi mktKeyPtr qty execPrice freshCtx curSlot mid : Ptr}
    {st allowWideClose : UInt8} {s0 s t s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hd1 : spansDisjoint dData DexOff.size f1 PflOff.size) (hd2 : spansDisjoint dData DexOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hFL : fLData = f1 ∨ fLData = f2) (hFS : fSData = f1 ∨ fSData = f2)
    (hLoD : stackHi.toNat ≤ dData.toNat) (hLoM : stackHi.toNat ≤ mData.toNat)
    (hLo1 : stackHi.toNat ≤ f1.toNat) (hLo2 : stackHi.toNat ≤ f2.toNat) (hFHi : stackHi.toNat ≤ freshHi.toNat)
    (hMK1 : stackHi.toNat ≤ mktKeyPtr.toNat) (hMK2 : mktKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hMKND : ∀ x, inSpan mktKeyPtr 32 x → ¬ DataSpan dData mData f1 f2 x) (hMKVal : readPubkey s mktKeyPtr = mktK)
    (hBp0 : BadSlotPres mktK f1 f2 s0 s0 s)
    (hFresh : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s freshCtx)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 664)
    (h : (do
      SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
      let slotL ← Program.findLegLoop fLData mid 0
      let slotS ← Program.findLegLoop fSData mid 0
      SolanaM.require (slotL < MAX_LEGS && slotS < MAX_LEGS) PErr.legNotFound
      let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS
      Program.requireKeyEq mktKeyPtr (lpL + LegOff.market) PErr.marketMismatch
      Program.requireKeyEq mktKeyPtr (lpS + LegOff.market) PErr.marketMismatch
      SolanaM.require ((← loadU8 lpL LegOff.side) == SIDE_LONG && (← loadU8 lpS LegOff.side) == SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rLegL ← loadU64 lpL LegOff.rawBasis; let rLegS ← loadU64 lpS LegOff.rawBasis
      let rMktL ← loadU64 mData MktOff.rawBasisLong; let rMktS ← loadU64 mData MktOff.rawBasisShort
      let redL ← Program.sideCapAndRedU64 oiL rMktL rLegL qty
      let redS ← Program.sideCapAndRedU64 oiS rMktS rLegS qty
      Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot true
      Program.applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
      let markP ← loadU64 mData MktOff.markPrice
      if execPrice != 0 && execPrice != markP then
        if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot
        else Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS) s = .ok () s') :
    ∃ t', (do
      SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
      let slotL ← Program.findLegLoop fLData mid 0
      let slotS ← Program.findLegLoop fSData mid 0
      SolanaM.require (slotL < MAX_LEGS && slotS < MAX_LEGS) PErr.legNotFound
      let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS
      Program.requireKeyEq mktKeyPtr (lpL + LegOff.market) PErr.marketMismatch
      Program.requireKeyEq mktKeyPtr (lpS + LegOff.market) PErr.marketMismatch
      SolanaM.require ((← loadU8 lpL LegOff.side) == SIDE_LONG && (← loadU8 lpS LegOff.side) == SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rLegL ← loadU64 lpL LegOff.rawBasis; let rLegS ← loadU64 lpS LegOff.rawBasis
      let rMktL ← loadU64 mData MktOff.rawBasisLong; let rMktS ← loadU64 mData MktOff.rawBasisShort
      let redL ← Program.sideCapAndRedU64 oiL rMktL rLegL qty
      let redS ← Program.sideCapAndRedU64 oiS rMktS rLegS qty
      Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot true
      Program.applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
      let markP ← loadU64 mData MktOff.markPrice
      if execPrice != 0 && execPrice != markP then
        if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot
        else Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS) t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 664 ∧ BadSlotPres mktK f1 f2 s0 s s' ∧
      MetaPres dData mData f1 f2 s s' := by
  have hBadHi := badAddr_hi (mktK := mktK) (s0 := s0) hf1 hf2 hLo1 hLo2
  have hLoFL : stackHi.toNat ≤ fLData.toNat := by rcases hFL with rfl | rfl; exact hLo1; exact hLo2
  have hLoFS : stackHi.toNat ≤ fSData.toNat := by rcases hFS with rfl | rfl; exact hLo1; exact hLo2
  have hMKNB : ∀ x, inSpan mktKeyPtr 32 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx hB =>
    hMKND x hx (by rcases badAddr_sub_pfls hf1 hf2 hB with hb | hb; exact Or.inr (Or.inr (Or.inl hb)); exact Or.inr (Or.inr (Or.inr hb)))
  have ⟨hStAct, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨slotL, s1, hFL1, h⟩
  obtain ⟨hFLT, hS1Eq⟩ := sim_findLegLoop hfL hf1 hf2 h12 hFL hLoFL hSim hFL1; subst s1
  rw [bind_ok_iff] at h; rcases h with ⟨slotS, s2, hFS2, h⟩
  obtain ⟨hFST, hS2Eq⟩ := sim_findLegLoop hfS hf1 hf2 h12 hFS hLoFS hSim hFS2; subst s2
  have ⟨hSlotsOk, h⟩ := bind_require_ok h
  have hSlotsOkB := hSlotsOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSlotsOk
  have hLtL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlotsOk.1
  have hLtS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlotsOk.2
  have mkMktField : ∀ {fData : Ptr} {slot : UInt64}, PflPtrValid fData → (fData = f1 ∨ fData = f2) →
      stackHi.toNat ≤ fData.toNat → slot.toNat < 8 →
      stackHi.toNat ≤ (Program.legPtrAt fData slot + LegOff.market).toNat ∧
      (Program.legPtrAt fData slot + LegOff.market).toNat + 32 ≤ 2 ^ 64 ∧
      (∀ x, inSpan (Program.legPtrAt fData slot + LegOff.market) 32 x → ¬ BadAddr mktK f1 f2 s0 x) := fun {fData} {slot} hf hF hLoF hlt => by
    have hLpV := legPtrAt_spanValid hf hlt
    have hU : UInt64.ofNat slot.toNat = slot := UInt64.ofNat_toNat
    have hnw := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide))
    refine ⟨Nat.le_trans hLoF (Nat.le_trans (legPtrAt_inSpan_pfl hf hlt ⟨Nat.le_refl _, by have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩).1 (by rw [hnw.1]; omega)),
      hnw.2.1, fun x hx => ?_⟩
    rw [← hU] at hx
    rcases hF with rfl | rfl
    · exact badAddr_disj_other_field hf1 hf2 h12 hlt (by decide) (by decide) (by decide) hx
    · exact fun hB => badAddr_disj_other_field hf2 hf1 (spansDisjoint_symm h12) hlt (by decide) (by decide) (by decide) hx (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
  have hMF_L := mkMktField hfL hFL hLoFL hLtL
  have hMF_S := mkMktField hfS hFS hLoFS hLtS
  rw [bind_ok_iff] at h; rcases h with ⟨_, sa1, hRkL, h⟩
  obtain ⟨hRkLT, hSa1⟩ := sim_progRequireKeyEq hSim hMK1 hMK2 hMKNB hMF_L.1 hMF_L.2.1 hMF_L.2.2 hRkL; subst sa1
  rw [bind_ok_iff] at h; rcases h with ⟨_, sa2, hRkS, h⟩
  obtain ⟨hRkST, hSa2⟩ := sim_progRequireKeyEq hSim hMK1 hMK2 hMKNB hMF_S.1 hMF_S.2.1 hMF_S.2.2 hRkS; subst sa2
  have hEqMkL : readPubkey s (Program.legPtrAt fLData slotL + LegOff.market) = mktK :=
    ((prog_requireKeyEq_ok_iff ..).mp hRkL).1.symm.trans hMKVal
  have hEqMkS : readPubkey s (Program.legPtrAt fSData slotS + LegOff.market) = mktK :=
    ((prog_requireKeyEq_ok_iff ..).mp hRkS).1.symm.trans hMKVal
  have hNotBadL : ¬ slotBad mktK fLData s0 slotL.toNat :=
    badSlotPres_not_bad_of_alloc hfL hFL hBp0 hLtL (Or.inr hEqMkL)
  have hNotBadS : ¬ slotBad mktK fSData s0 slotS.toNat :=
    badSlotPres_not_bad_of_alloc hfS hFS hBp0 hLtS (Or.inr hEqMkS)
  have hLsL := mkL1 mktK s0 hfL hf1 hf2 h12 hFL hLoFL hLtL hNotBadL (o := LegOff.side) (by decide)
  have hLsS := mkL1 mktK s0 hfS hf1 hf2 h12 hFS hLoFS hLtS hNotBadS (o := LegOff.side) (by decide)
  have hLrL := mkL8 mktK s0 hfL hf1 hf2 h12 hFL hLoFL hLtL hNotBadL (o := LegOff.rawBasis) (by decide)
  have hLrS := mkL8 mktK s0 hfS hf1 hf2 h12 hFS hLoFS hLtS hNotBadS (o := LegOff.rawBasis) (by decide)
  rw [bind_ok_iff] at h; rcases h with ⟨sdL, sb1, hLsL', h⟩
  have ⟨hLsLT, hSimb1⟩ := sim_loadU8 hSim hLsL.1 hLsL.2.2 hLsL'
  cases ((loadU8_ok_iff ..).mp hLsL').2
  rw [bind_ok_iff] at h; rcases h with ⟨sdS, sb2, hLsS', h⟩
  have ⟨hLsST, hSimb2⟩ := sim_loadU8 hSimb1 hLsS.1 hLsS.2.2 hLsS'
  cases ((loadU8_ok_iff ..).mp hLsS').2
  have ⟨hSideOk, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s3, hSetL, h⟩
  obtain ⟨t3, hSetLT, hSim3, hSt3, hBp3⟩ := sim_settleAndRefreshLeg_noBk hd hm hfL hf1 hf2 h12 hd1 hd2 hm1 hm2 hFL hLoD hLoM hLoFL hBadHi hLtL hNotBadL hSimb2 (hSp.mono (by omega)) hSetL
  have ⟨hMp3, _⟩ := mp_settleAndRefreshLeg_noBk hd hm hfL hFL hLtL (hSp.mono (by omega)) hSetL
  have hSp3 : StackRoom s3 608 := hSt3.room_after (need := 608) hSp
  rw [bind_ok_iff] at h; rcases h with ⟨_, s4, hSetS, h⟩
  obtain ⟨t4, hSetST, hSim4, hSt4, hBp4⟩ := sim_settleAndRefreshLeg_noBk hd hm hfS hf1 hf2 h12 hd1 hd2 hm1 hm2 hFS hLoD hLoM hLoFS hBadHi hLtS hNotBadS hSim3 (hSp3.mono (by omega)) hSetS
  have ⟨hMp4, _⟩ := mp_settleAndRefreshLeg_noBk hd hm hfS hFS hLtS (hSp3.mono (by omega)) hSetS
  have hSp4 : StackRoom s4 552 := hSt4.room_after (need := 552) hSp3
  have hMoL := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.oiLong) (w := 8) (by decide)
  have hMoS := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.oiShort) (w := 8) (by decide)
  have hMrL := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.rawBasisLong) (w := 8) (by decide)
  have hMrS := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.rawBasisShort) (w := 8) (by decide)
  have hMmp := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.markPrice) (w := 8) (by decide)
  rw [bind_ok_iff] at h; rcases h with ⟨oiL, sc1, hl1, h⟩; have ⟨hl1T, hSimc1⟩ := sim_loadU64 hSim4 hMoL.1 hMoL.2.1 hMoL.2.2.2 hl1; cases ((loadU64_ok_iff ..).mp hl1).2
  rw [bind_ok_iff] at h; rcases h with ⟨oiS, sc2, hl2, h⟩; have ⟨hl2T, hSimc2⟩ := sim_loadU64 hSimc1 hMoS.1 hMoS.2.1 hMoS.2.2.2 hl2; cases ((loadU64_ok_iff ..).mp hl2).2
  rw [bind_ok_iff] at h; rcases h with ⟨rLegL, sc3, hl3, h⟩; have ⟨hl3T, hSimc3⟩ := sim_loadU64 hSimc2 hLrL.1 hLrL.2.1 hLrL.2.2.2 hl3; cases ((loadU64_ok_iff ..).mp hl3).2
  rw [bind_ok_iff] at h; rcases h with ⟨rLegS, sc4, hl4, h⟩; have ⟨hl4T, hSimc4⟩ := sim_loadU64 hSimc3 hLrS.1 hLrS.2.1 hLrS.2.2.2 hl4; cases ((loadU64_ok_iff ..).mp hl4).2
  rw [bind_ok_iff] at h; rcases h with ⟨rMktL, sc5, hl5, h⟩; have ⟨hl5T, hSimc5⟩ := sim_loadU64 hSimc4 hMrL.1 hMrL.2.1 hMrL.2.2.2 hl5; cases ((loadU64_ok_iff ..).mp hl5).2
  rw [bind_ok_iff] at h; rcases h with ⟨rMktS, sc6, hl6, h⟩; have ⟨hl6T, hSimc6⟩ := sim_loadU64 hSimc5 hMrS.1 hMrS.2.1 hMrS.2.2.2 hl6; cases ((loadU64_ok_iff ..).mp hl6).2
  rw [bind_ok_iff] at h; rcases h with ⟨redL, s5, hRL, h⟩
  obtain ⟨t5, hRLT, hSim5⟩ := sim_sideCapAndRedU64 hSimc6 hBadHi (hSp4.mono (by omega)) hRL
  have sf5 := sfp_sideCapAndRedU64 (hSp4.mono (by omega)) hRL; have hSp5 : StackRoom s5 536 := sf5.1.room_after (need := 536) hSp4
  rw [bind_ok_iff] at h; rcases h with ⟨redS, s6, hRS, h⟩
  obtain ⟨t6, hRST, hSim6⟩ := sim_sideCapAndRedU64 hSim5 hBadHi (hSp5.mono (by omega)) hRS
  have sf6 := sfp_sideCapAndRedU64 (hSp5.mono (by omega)) hRS; have hSp6 : StackRoom s6 520 := sf6.1.room_after (need := 520) hSp5
  rw [bind_ok_iff] at h; rcases h with ⟨_, s7, hBR, h⟩
  obtain ⟨t7, hBRT, hSim7, hSt7, hBp7⟩ := sim_bilateralReduceCore hm hfL hfS hf1 hf2 h12 hm1 hm2 hFL hFS hLoM hLoFL hLoFS hBadHi
    hLtL hLtS hNotBadL hNotBadS hSim6 (hSp6.mono (by omega)) hBR
  have ⟨hMp7, _⟩ := mp_bilateralReduceCore (dData := dData) hm hfL hfS hFL hFS hLtL hLtS (hSp6.mono (by omega)) hBR
  have hSp7 : StackRoom s7 408 := hSt7.room_after (need := 408) hSp6
  rw [bind_ok_iff] at h; rcases h with ⟨_, s8, hSpr, h⟩
  obtain ⟨t8, hSprT, hSim8, hSt8, hBp8⟩ := sim_applyExecSpread hm hfS hfL hf1 hf2 h12 hm1 hm2 hFS hFL hLoM hLoFS hLoFL hBadHi hSim7 (hSp7.mono (by omega)) hSpr
  have ⟨hMp8, _⟩ := mp_applyExecSpread (dData := dData) hfS hfL hFS hFL (hSp7.mono (by omega)) hSpr
  have hSp8 : StackRoom s8 392 := hSt8.room_after (need := 392) hSp7
  rw [bind_ok_iff] at h; rcases h with ⟨markP, sd1, hMp, h⟩
  have ⟨hMpT, hSimd1⟩ := sim_loadU64 hSim8 hMmp.1 hMmp.2.1 hMmp.2.2.2 hMp; cases ((loadU64_ok_iff ..).mp hMp).2
  have hStPre : StackStep s s8 272 :=
    stackStep_mono (((((hSt3.trans hSt4).trans sf5.1).trans sf6.1).trans hSt7).trans hSt8) (by omega)
  have hBpPre : BadSlotPres mktK f1 f2 s0 s s8 :=
    ((((hBp3.trans hBp4).trans (badSlotPres_of_stackOnly hf1 hf2 (sf5.hi hSp4.2))).trans
      (badSlotPres_of_stackOnly hf1 hf2 (sf6.hi hSp5.2))).trans hBp7).trans hBp8
  have hMpPre : MetaPres dData mData f1 f2 s s8 :=
    ((((hMp3.trans hMp4).trans (MetaPres.of_sfp dData mData sf5)).trans
      (MetaPres.of_sfp dData mData sf6)).trans hMp7).trans hMp8
  have hFresh8 : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s8 freshCtx := fun hNz =>
    freshCtxSafe_of_metaPres (Nat.le_trans hSim.spGe (Nat.le_trans hSim.spHi hFHi)) hMpPre (hFresh hNz)
  have hBp08 : BadSlotPres mktK f1 f2 s0 s0 s8 := hBp0.trans hBpPre
  have hImPair : ∃ t', (if execPrice != 0 && execPrice != markP then
        if execPrice > markP then do Program.requirePortfolioIm fSData freshCtx curSlot; Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS
        else do Program.requirePortfolioIm fLData freshCtx curSlot; Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS
      else do Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS) t8 = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s8 s' 192 ∧
      BadSlotPres mktK f1 f2 s0 s8 s' ∧ MetaPres dData mData f1 f2 s8 s' := by
    have finFr : ∀ {sa ta : SvmState}, SimAgree (BadAddr mktK f1 f2 s0) stackHi sa ta →
        (do Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS) sa = .ok () s' →
        ∃ t', (do Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS) ta = .ok () t' ∧
          SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep sa s' 0 ∧
          BadSlotPres mktK f1 f2 s0 sa s' ∧ MetaPres dData mData f1 f2 sa s' := fun hSa hFr => by
      rw [bind_ok_iff] at hFr; rcases hFr with ⟨_, s10, hFrL, hFrS⟩
      obtain ⟨t10, hFrLT, hSim10⟩ := sim_freeLegIfEmpty hfL hf1 hf2 h12 hFL hLoFL hLtL hNotBadL hSa hFrL
      have hBp10 := badSlotPres_freeLegIfEmpty hfL hf1 hf2 h12 hFL hLtL hNotBadL hFrL
      have ⟨hMp10, hSp10⟩ := mp_freeLegIfEmpty (dData := dData) (mData := mData) hfL hFL hLtL hFrL
      obtain ⟨t', hFrST, hSim'⟩ := sim_freeLegIfEmpty hfS hf1 hf2 h12 hFS hLoFS hLtS hNotBadS hSim10 hFrS
      have hBp11 := badSlotPres_freeLegIfEmpty hfS hf1 hf2 h12 hFS hLtS hNotBadS hFrS
      have ⟨hMp11, hSp11⟩ := mp_freeLegIfEmpty (dData := dData) (mData := mData) hfS hFS hLtS hFrS
      exact ⟨t', bind_ok_mpr hFrLT hFrST, hSim', stackStep_of_spEq (hSp11.trans hSp10), hBp10.trans hBp11, hMp10.trans hMp11⟩
    by_cases h1 : (execPrice != 0 && execPrice != markP) = true
    · simp only [h1, ↓reduceIte] at h ⊢
      by_cases h2 : execPrice > markP
      · simp only [h2, ↓reduceIte] at h ⊢
        rw [bind_ok_iff] at h; rcases h with ⟨_, s9, hIm, hFr⟩
        obtain ⟨t9, hImT, hSim9, hSt9, hBp9, hMp9⟩ := sim_requirePortfolioIm hfS hf1 hf2 h12 hFS hLoFS hLo1 hLo2 hFHi hBp08 hFresh8 hSimd1 (hSp8.mono (by omega)) hIm
        obtain ⟨t', hFrT, hSim', hSt10, hBp10, hMp10⟩ := finFr hSim9 hFr
        exact ⟨t', bind_ok_mpr hImT hFrT, hSim', stackStep_mono (hSt9.trans hSt10) (by omega), hBp9.trans hBp10, hMp9.trans hMp10⟩
      · simp only [h2, ↓reduceIte] at h ⊢
        rw [bind_ok_iff] at h; rcases h with ⟨_, s9, hIm, hFr⟩
        obtain ⟨t9, hImT, hSim9, hSt9, hBp9, hMp9⟩ := sim_requirePortfolioIm hfL hf1 hf2 h12 hFL hLoFL hLo1 hLo2 hFHi hBp08 hFresh8 hSimd1 (hSp8.mono (by omega)) hIm
        obtain ⟨t', hFrT, hSim', hSt10, hBp10, hMp10⟩ := finFr hSim9 hFr
        exact ⟨t', bind_ok_mpr hImT hFrT, hSim', stackStep_mono (hSt9.trans hSt10) (by omega), hBp9.trans hBp10, hMp9.trans hMp10⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨t', hFrT, hSim', hSt10, hBp10, hMp10⟩ := finFr hSimd1 h
      exact ⟨t', hFrT, hSim', stackStep_mono hSt10 (by omega), hBp10, hMp10⟩
  rcases hImPair with ⟨t', hFinT, hSim', hStFin, hBpFin, hMpFin⟩
  let lpL := Program.legPtrAt fLData slotL
  let lpS := Program.legPtrAt fSData slotS
  have hMidT : (do
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rLegL ← loadU64 lpL LegOff.rawBasis; let rLegS ← loadU64 lpS LegOff.rawBasis
      let rMktL ← loadU64 mData MktOff.rawBasisLong; let rMktS ← loadU64 mData MktOff.rawBasisShort
      let redL ← Program.sideCapAndRedU64 oiL rMktL rLegL qty
      let redS ← Program.sideCapAndRedU64 oiS rMktS rLegS qty
      Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot true
      Program.applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
      let markP ← loadU64 mData MktOff.markPrice
      if execPrice != 0 && execPrice != markP then
        if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot
        else Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS) t4 = .ok () t' :=
    bind_ok_mpr hl1T (bind_ok_mpr hl2T (bind_ok_mpr hl3T (bind_ok_mpr hl4T (bind_ok_mpr hl5T (bind_ok_mpr hl6T
      (bind_ok_mpr hRLT (bind_ok_mpr hRST (bind_ok_mpr hBRT (bind_ok_mpr hSprT (bind_ok_mpr hMpT hFinT))))))))))
  exact ⟨t', bind_ok_mpr (require_unit_ok hStAct) (bind_ok_mpr hFLT (bind_ok_mpr hFST (bind_ok_mpr (require_unit_ok hSlotsOkB)
    (bind_ok_mpr hRkLT (bind_ok_mpr hRkST (bind_ok_mpr hLsLT (bind_ok_mpr hLsST (bind_ok_mpr (require_unit_ok hSideOk)
      (bind_ok_mpr hSetLT (bind_ok_mpr hSetST hMidT)))))))))),
    hSim', stackStep_mono (hStPre.trans hStFin) (by omega), hBpPre.trans hBpFin, hMpPre.trans hMpFin⟩

private theorem sim_tradeCore_mode23_fin {mktK : Pubkey}
    {dData mData fLData fSData f1 f2 stackHi freshHi execPrice markP freshCtx curSlot slotBuy slotSell rawXfer : Ptr}
    {mode targetSide : UInt8} {s0 s t s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hFL : fLData = f1 ∨ fLData = f2) (hFS : fSData = f1 ∨ fSData = f2)
    (hLoM : stackHi.toNat ≤ mData.toNat) (hLo1 : stackHi.toNat ≤ f1.toNat) (hLo2 : stackHi.toNat ≤ f2.toNat)
    (hFHi : stackHi.toNat ≤ freshHi.toNat) (hLtS : slotSell.toNat < 8) (hLtB : slotBuy.toNat < 8)
    (hNotBadS : ¬ slotBad mktK fLData s0 slotSell.toNat) (hNotBadB : ¬ slotBad mktK fSData s0 slotBuy.toNat)
    (hBp0 : BadSlotPres mktK f1 f2 s0 s0 s) (hFresh : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s freshCtx)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 432)
    (h : (do
      Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot
      if execPrice != 0 && execPrice != markP then
        if (mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP)) then
          Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotSell) s = .ok () s') :
    ∃ t', (do
      Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot
      if execPrice != 0 && execPrice != markP then
        if (mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP)) then
          Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotSell) t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 432 ∧ BadSlotPres mktK f1 f2 s0 s s' ∧
      MetaPres dData mData f1 f2 s s' := by
  have hBadHi := badAddr_hi (mktK := mktK) (s0 := s0) hf1 hf2 hLo1 hLo2
  have hLoFL : stackHi.toNat ≤ fLData.toNat := by rcases hFL with rfl | rfl; exact hLo1; exact hLo2
  have hLoFS : stackHi.toNat ≤ fSData.toNat := by rcases hFS with rfl | rfl; exact hLo1; exact hLo2
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hCr, h⟩
  obtain ⟨t1, hCrT, hSim1, hSt1, hBp1⟩ := sim_creditLegRaw hm hfS hf1 hf2 h12 hm1 hm2 hFS hLoM hLoFS hBadHi hLtB hNotBadB hSim (hSp.mono (by omega)) hCr
  have ⟨hMp1, _⟩ := mp_creditLegRaw (dData := dData) hm hfS hFS hLtB (hSp.mono (by omega)) hCr
  have hSp1 : StackRoom s1 392 := hSt1.room_after (need := 392) hSp
  have hFresh1 : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s1 freshCtx := fun hNz =>
    freshCtxSafe_of_metaPres (Nat.le_trans hSim.spGe (Nat.le_trans hSim.spHi hFHi)) hMp1 (hFresh hNz)
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, hImS, h⟩
  obtain ⟨t2, hImST, hSim2, hSt2, hBp2, hMp2⟩ := sim_requirePortfolioIm hfS hf1 hf2 h12 hFS hLoFS hLo1 hLo2 hFHi
    (hBp0.trans hBp1) hFresh1 hSim1 (hSp1.mono (by omega)) hImS
  have hSp2 : StackRoom s2 200 := hSt2.room_after (need := 200) hSp1
  have hFresh2 : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s2 freshCtx := fun hNz =>
    freshCtxSafe_of_metaPres (Nat.le_trans hSim1.spGe (Nat.le_trans hSim1.spHi hFHi)) hMp2 (hFresh1 hNz)
  have hBp02 : BadSlotPres mktK f1 f2 s0 s0 s2 := (hBp0.trans hBp1).trans hBp2
  have hImLPair : ∃ t',
      (if execPrice != 0 && execPrice != markP then
        if (mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP)) then do
          Program.requirePortfolioIm fLData freshCtx curSlot; Program.freeLegIfEmpty fLData slotSell
        else Program.freeLegIfEmpty fLData slotSell
      else Program.freeLegIfEmpty fLData slotSell) t2 = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s2 s' 192 ∧
      BadSlotPres mktK f1 f2 s0 s2 s' ∧ MetaPres dData mData f1 f2 s2 s' := by
    have finFr : ∀ {sa ta : SvmState}, SimAgree (BadAddr mktK f1 f2 s0) stackHi sa ta →
        Program.freeLegIfEmpty fLData slotSell sa = .ok () s' →
        ∃ t', Program.freeLegIfEmpty fLData slotSell ta = .ok () t' ∧
          SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep sa s' 0 ∧
          BadSlotPres mktK f1 f2 s0 sa s' ∧ MetaPres dData mData f1 f2 sa s' := fun hSa hFr => by
      obtain ⟨t', hFrT, hSim'⟩ := sim_freeLegIfEmpty hfL hf1 hf2 h12 hFL hLoFL hLtS hNotBadS hSa hFr
      have hBp4 := badSlotPres_freeLegIfEmpty hfL hf1 hf2 h12 hFL hLtS hNotBadS hFr
      have ⟨hMp4, hSp4⟩ := mp_freeLegIfEmpty (dData := dData) (mData := mData) hfL hFL hLtS hFr
      exact ⟨t', hFrT, hSim', stackStep_of_spEq hSp4, hBp4, hMp4⟩
    by_cases h1 : (execPrice != 0 && execPrice != markP) = true
    · simp only [h1, ↓reduceIte] at h ⊢
      by_cases h2 : ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true
      · simp only [h2, ↓reduceIte] at h ⊢
        rw [bind_ok_iff] at h; rcases h with ⟨_, s3, hImL, hFr⟩
        obtain ⟨t3, hImLT, hSim3, hSt3, hBp3, hMp3⟩ := sim_requirePortfolioIm hfL hf1 hf2 h12 hFL hLoFL hLo1 hLo2 hFHi hBp02 hFresh2 hSim2 (hSp2.mono (by omega)) hImL
        obtain ⟨t', hFrT, hSim', hSt4, hBp4, hMp4⟩ := finFr hSim3 hFr
        exact ⟨t', bind_ok_mpr hImLT hFrT, hSim', stackStep_mono (hSt3.trans hSt4) (by omega), hBp3.trans hBp4, hMp3.trans hMp4⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨t', hFrT, hSim', hSt4, hBp4, hMp4⟩ := finFr hSim2 h
        exact ⟨t', hFrT, hSim', stackStep_mono hSt4 (by omega), hBp4, hMp4⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨t', hFrT, hSim', hSt4, hBp4, hMp4⟩ := finFr hSim2 h
      exact ⟨t', hFrT, hSim', stackStep_mono hSt4 (by omega), hBp4, hMp4⟩
  rcases hImLPair with ⟨t', hFinT, hSim', hSt3, hBp3, hMp3⟩
  exact ⟨t', bind_ok_mpr hCrT (bind_ok_mpr hImST hFinT),
    hSim', stackStep_mono ((hSt1.trans hSt2).trans hSt3) (by omega),
    (hBp1.trans hBp2).trans hBp3, (hMp1.trans hMp2).trans hMp3⟩

private theorem sim_tradeCore_mode23 {mktK : Pubkey}
    {dData mData fLData fSData f1 f2 stackHi freshHi mktKeyPtr qty execPrice freshCtx curSlot mid : Ptr}
    {st mode : UInt8} {s0 s t s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hd1 : spansDisjoint dData DexOff.size f1 PflOff.size) (hd2 : spansDisjoint dData DexOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hFL : fLData = f1 ∨ fLData = f2) (hFS : fSData = f1 ∨ fSData = f2)
    (hLoD : stackHi.toNat ≤ dData.toNat) (hLoM : stackHi.toNat ≤ mData.toNat)
    (hLo1 : stackHi.toNat ≤ f1.toNat) (hLo2 : stackHi.toNat ≤ f2.toNat) (hFHi : stackHi.toNat ≤ freshHi.toNat)
    (hMK1 : stackHi.toNat ≤ mktKeyPtr.toNat) (hMK2 : mktKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hMKND : ∀ x, inSpan mktKeyPtr 32 x → ¬ DataSpan dData mData f1 f2 x) (hMKVal : readPubkey s mktKeyPtr = mktK)
    (hBp0 : BadSlotPres mktK f1 f2 s0 s0 s)
    (hFresh : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s freshCtx)
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s 664)
    (hMode23 : mode = 2 ∨ mode = 3)
    (h : (do
      SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
      if st == STATUS_ACTIVE then Program.checkOracleFresh mData curSlot
      let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
      let oiSide ← loadU64 mData (if mode == 2 then MktOff.oiLong else MktOff.oiShort)
      let rMktSide ← loadU64 mData (if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort)
      SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
      let slotSell ← Program.findLegLoop fLData mid 0
      SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
      let lpSell := Program.legPtrAt fLData slotSell
      Program.requireKeyEq mktKeyPtr (lpSell + LegOff.market) PErr.marketMismatch
      SolanaM.require ((← loadU8 lpSell LegOff.side) == targetSide) PErr.invalidSide
      let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr mid
      let lpBuy := Program.legPtrAt fSData slotBuy
      let sBuy ← loadU8 lpBuy LegOff.side
      SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false
      let rSell ← loadU64 lpSell LegOff.rawBasis
      let rawXfer ← Program.sideCapAndRedU64 oiSide rMktSide rSell qty
      let rSell' := rSell - rawXfer
      if rSell' > 0 then
        let adlSide ← loadU64 mData (if mode == 2 then MktOff.adlLong else MktOff.adlShort)
        SolanaM.require ((← Math.mulDiv64 rSell' adlSide ADL_ONE) > 0) PErr.invalidParams
      Program.debitLegRaw mData fLData slotSell rawXfer curSlot
      if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice
      else Program.applyExecSpread mData fLData fSData qty execPrice
      let markP ← loadU64 mData MktOff.markPrice
      let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then
        let cBuy ← loadU64 fSData PflOff.capital
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee)
        Program.creditTradeFee dData mData fee
      Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot
      if execPrice != 0 && execPrice != markP then
        let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
        if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotSell) s = .ok () s') :
    ∃ t', (do
      SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
      if st == STATUS_ACTIVE then Program.checkOracleFresh mData curSlot
      let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
      let oiSide ← loadU64 mData (if mode == 2 then MktOff.oiLong else MktOff.oiShort)
      let rMktSide ← loadU64 mData (if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort)
      SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
      let slotSell ← Program.findLegLoop fLData mid 0
      SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
      let lpSell := Program.legPtrAt fLData slotSell
      Program.requireKeyEq mktKeyPtr (lpSell + LegOff.market) PErr.marketMismatch
      SolanaM.require ((← loadU8 lpSell LegOff.side) == targetSide) PErr.invalidSide
      let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr mid
      let lpBuy := Program.legPtrAt fSData slotBuy
      let sBuy ← loadU8 lpBuy LegOff.side
      SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false
      let rSell ← loadU64 lpSell LegOff.rawBasis
      let rawXfer ← Program.sideCapAndRedU64 oiSide rMktSide rSell qty
      let rSell' := rSell - rawXfer
      if rSell' > 0 then
        let adlSide ← loadU64 mData (if mode == 2 then MktOff.adlLong else MktOff.adlShort)
        SolanaM.require ((← Math.mulDiv64 rSell' adlSide ADL_ONE) > 0) PErr.invalidParams
      Program.debitLegRaw mData fLData slotSell rawXfer curSlot
      if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice
      else Program.applyExecSpread mData fLData fSData qty execPrice
      let markP ← loadU64 mData MktOff.markPrice
      let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then
        let cBuy ← loadU64 fSData PflOff.capital
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee)
        Program.creditTradeFee dData mData fee
      Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot
      if execPrice != 0 && execPrice != markP then
        let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
        if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotSell) t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s s' 664 ∧ BadSlotPres mktK f1 f2 s0 s s' ∧
      MetaPres dData mData f1 f2 s s' := by
  have hBadHi := badAddr_hi (mktK := mktK) (s0 := s0) hf1 hf2 hLo1 hLo2
  have hLoFL : stackHi.toNat ≤ fLData.toNat := by rcases hFL with rfl | rfl; exact hLo1; exact hLo2
  have hLoFS : stackHi.toNat ≤ fSData.toNat := by rcases hFS with rfl | rfl; exact hLo1; exact hLo2
  have hMKNB : ∀ x, inSpan mktKeyPtr 32 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx hB =>
    hMKND x hx (by rcases badAddr_sub_pfls hf1 hf2 hB with hb | hb; exact Or.inr (Or.inr (Or.inl hb)); exact Or.inr (Or.inr (Or.inr hb)))
  have hMNB : ∀ x, inSpan mData MktOff.size x → ¬ BadAddr mktK f1 f2 s0 x := fun _ hx => badAddr_disj_span hf1 hf2 hm1 hm2 hx
  have ⟨hStAct, h⟩ := bind_require_ok h
  have hOraPair : ((st == STATUS_ACTIVE) = true → Program.checkOracleFresh mData curSlot t = .ok () t) ∧
      (do
        let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
        let oiSide ← loadU64 mData (if mode == 2 then MktOff.oiLong else MktOff.oiShort)
        let rMktSide ← loadU64 mData (if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort)
        SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
        let slotSell ← Program.findLegLoop fLData mid 0
        SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
        let lpSell := Program.legPtrAt fLData slotSell
        Program.requireKeyEq mktKeyPtr (lpSell + LegOff.market) PErr.marketMismatch
        SolanaM.require ((← loadU8 lpSell LegOff.side) == targetSide) PErr.invalidSide
        let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr mid
        let lpBuy := Program.legPtrAt fSData slotBuy
        let sBuy ← loadU8 lpBuy LegOff.side
        SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
        let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false
        let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false
        let rSell ← loadU64 lpSell LegOff.rawBasis
        let rawXfer ← Program.sideCapAndRedU64 oiSide rMktSide rSell qty
        let rSell' := rSell - rawXfer
        if rSell' > 0 then
          let adlSide ← loadU64 mData (if mode == 2 then MktOff.adlLong else MktOff.adlShort)
          SolanaM.require ((← Math.mulDiv64 rSell' adlSide ADL_ONE) > 0) PErr.invalidParams
        Program.debitLegRaw mData fLData slotSell rawXfer curSlot
        if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice
        else Program.applyExecSpread mData fLData fSData qty execPrice
        let markP ← loadU64 mData MktOff.markPrice
        let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
        if fee > 0 then
          let cBuy ← loadU64 fSData PflOff.capital
          SolanaM.require (cBuy >= fee) PErr.insufficientFunds
          storeU64 fSData PflOff.capital (cBuy - fee)
          Program.creditTradeFee dData mData fee
        Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot
        if execPrice != 0 && execPrice != markP then
          let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
          if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
        Program.freeLegIfEmpty fLData slotSell) s = .ok () s' := by
    by_cases ha : (st == STATUS_ACTIVE) = true
    · simp only [ha, ↓reduceIte] at h
      rw [bind_ok_iff] at h; rcases h with ⟨_, s0a, hOra, hR⟩
      obtain ⟨hOraT, hS0a⟩ := sim_checkOracleFresh hm hLoM hMNB hSim hOra; subst s0a
      exact ⟨fun _ => hOraT, hR⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨fun hC => absurd hC ha, h⟩
  rcases hOraPair with ⟨hOraT, h⟩
  have hMo := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := if mode == 2 then MktOff.oiLong else MktOff.oiShort) (w := 8)
    (by rcases hMode23 with rfl | rfl <;> decide)
  have hMr := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort) (w := 8)
    (by rcases hMode23 with rfl | rfl <;> decide)
  have hMa := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := if mode == 2 then MktOff.adlLong else MktOff.adlShort) (w := 8)
    (by rcases hMode23 with rfl | rfl <;> decide)
  have hMmp := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.markPrice) (w := 8) (by decide)
  have hMtf := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.tradeFeeBps) (w := 8) (by decide)
  rw [bind_ok_iff] at h; rcases h with ⟨oiSide, sa1, hMo1, h⟩
  have ⟨hMo1T, hSima1⟩ := sim_loadU64 hSim hMo.1 hMo.2.1 hMo.2.2.2 hMo1; cases ((loadU64_ok_iff ..).mp hMo1).2
  rw [bind_ok_iff] at h; rcases h with ⟨rMktSide, sa2, hMr1, h⟩
  have ⟨hMr1T, hSima2⟩ := sim_loadU64 hSima1 hMr.1 hMr.2.1 hMr.2.2.2 hMr1; cases ((loadU64_ok_iff ..).mp hMr1).2
  have ⟨hOiOk, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨slotSell, s1, hFL1, h⟩
  obtain ⟨hFLT, hS1Eq⟩ := sim_findLegLoop hfL hf1 hf2 h12 hFL hLoFL hSima2 hFL1; subst s1
  have ⟨hSlOk, h⟩ := bind_require_ok h
  have hLtS : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlOk)
  have hLpVS := legPtrAt_spanValid hfL hLtS
  have hMktS : stackHi.toNat ≤ (Program.legPtrAt fLData slotSell + LegOff.market).toNat ∧
      (Program.legPtrAt fLData slotSell + LegOff.market).toNat + 32 ≤ 2 ^ 64 ∧
      (∀ x, inSpan (Program.legPtrAt fLData slotSell + LegOff.market) 32 x → ¬ BadAddr mktK f1 f2 s0 x) := by
    have hU : UInt64.ofNat slotSell.toNat = slotSell := UInt64.ofNat_toNat
    have hnw := hLpVS.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)
    refine ⟨Nat.le_trans hLoFL (Nat.le_trans (legPtrAt_inSpan_pfl hfL hLtS ⟨Nat.le_refl _, by have := hLpVS.2; have : PflOff.legStride.toNat = 104 := rfl; omega⟩).1 (by rw [hnw.1]; omega)),
      hnw.2.1, fun x hx => ?_⟩
    rw [← hU] at hx
    rcases hFL with rfl | rfl
    · exact badAddr_disj_other_field hf1 hf2 h12 hLtS (by decide) (by decide) (by decide) hx
    · exact fun hB => badAddr_disj_other_field hf2 hf1 (spansDisjoint_symm h12) hLtS (by decide) (by decide) (by decide) hx (by rcases hB with a | a; exact Or.inr a; exact Or.inl a)
  rw [bind_ok_iff] at h; rcases h with ⟨_, sa3, hRk, h⟩
  obtain ⟨hRkT, hSa3⟩ := sim_progRequireKeyEq hSima2 hMK1 hMK2 hMKNB hMktS.1 hMktS.2.1 hMktS.2.2 hRk; subst sa3
  have hEqMk : readPubkey s (Program.legPtrAt fLData slotSell + LegOff.market) = mktK :=
    ((prog_requireKeyEq_ok_iff ..).mp hRk).1.symm.trans hMKVal
  have hNotBadS : ¬ slotBad mktK fLData s0 slotSell.toNat :=
    badSlotPres_not_bad_of_alloc hfL hFL hBp0 hLtS (Or.inr hEqMk)
  have hLsS := mkL1 mktK s0 hfL hf1 hf2 h12 hFL hLoFL hLtS hNotBadS (o := LegOff.side) (by decide)
  have hLrS := mkL8 mktK s0 hfL hf1 hf2 h12 hFL hLoFL hLtS hNotBadS (o := LegOff.rawBasis) (by decide)
  rw [bind_ok_iff] at h; rcases h with ⟨sdSell, sa4, hLsS', h⟩
  have ⟨hLsST, hSima4⟩ := sim_loadU8 hSima2 hLsS.1 hLsS.2.2 hLsS'; cases ((loadU8_ok_iff ..).mp hLsS').2
  have ⟨hSideSOk, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨slotBuy, s2, hFS2, h⟩
  have hZaB := badSlotPres_to_hZeroAct hfS hFS hBp0
  obtain ⟨t2, hFST, hSim2, hLtB, hAlB⟩ := sim_findOrAllocLegSlot hfS hf1 hf2 h12 hFS hLoFS hMK1 hMK2 hMKNB hZaB hSima4 hFS2
  have hBp2 := badSlotPres_findOrAllocLegSlot hfS hf1 hf2 h12 hFS hBp0 hFS2
  have ⟨hMp2, hSp2Eq⟩ := mp_findOrAllocLegSlot (dData := dData) (mData := mData) hfS hFS hFS2
  have hNotBadB : ¬ slotBad mktK fSData s0 slotBuy.toNat :=
    badSlotPres_not_bad_of_alloc hfS hFS hBp0 hLtB (hAlB.imp id fun hm => hm.trans hMKVal)
  have hLsB := mkL1 mktK s0 hfS hf1 hf2 h12 hFS hLoFS hLtB hNotBadB (o := LegOff.side) (by decide)
  rw [bind_ok_iff] at h; rcases h with ⟨sBuy, sb1, hLsB', h⟩
  have ⟨hLsBT, hSimb1⟩ := sim_loadU8 hSim2 hLsB.1 hLsB.2.2 hLsB'; cases ((loadU8_ok_iff ..).mp hLsB').2
  have ⟨hSideBOk, h⟩ := bind_require_ok h
  have hSp2 : StackRoom s2 664 := by unfold StackRoom at hSp ⊢; rwa [hSp2Eq]
  rw [bind_ok_iff] at h; rcases h with ⟨_, s3, hSetS, h⟩
  obtain ⟨t3, hSetST, hSim3, hSt3, hBp3⟩ := sim_settleAndRefreshLeg_noBk hd hm hfL hf1 hf2 h12 hd1 hd2 hm1 hm2 hFL hLoD hLoM hLoFL hBadHi hLtS hNotBadS hSimb1 (hSp2.mono (by omega)) hSetS
  have ⟨hMp3, _⟩ := mp_settleAndRefreshLeg_noBk hd hm hfL hFL hLtS (hSp2.mono (by omega)) hSetS
  have hSp3 : StackRoom s3 608 := hSt3.room_after (need := 608) hSp2
  rw [bind_ok_iff] at h; rcases h with ⟨_, s4, hSetB, h⟩
  obtain ⟨t4, hSetBT, hSim4, hSt4, hBp4⟩ := sim_settleAndRefreshLeg_noBk hd hm hfS hf1 hf2 h12 hd1 hd2 hm1 hm2 hFS hLoD hLoM hLoFS hBadHi hLtB hNotBadB hSim3 (hSp3.mono (by omega)) hSetB
  have ⟨hMp4, _⟩ := mp_settleAndRefreshLeg_noBk hd hm hfS hFS hLtB (hSp3.mono (by omega)) hSetB
  have hSp4 : StackRoom s4 552 := hSt4.room_after (need := 552) hSp3
  rw [bind_ok_iff] at h; rcases h with ⟨rSell, sc1, hlRS, h⟩
  have ⟨hlRST, hSimc1⟩ := sim_loadU64 hSim4 hLrS.1 hLrS.2.1 hLrS.2.2.2 hlRS; cases ((loadU64_ok_iff ..).mp hlRS).2
  rw [bind_ok_iff] at h; rcases h with ⟨rawXfer, s5, hSC, h⟩
  obtain ⟨t5, hSCT, hSim5⟩ := sim_sideCapAndRedU64 hSimc1 hBadHi (hSp4.mono (by omega)) hSC
  have sf5 := sfp_sideCapAndRedU64 (hSp4.mono (by omega)) hSC; have hSp5 : StackRoom s5 536 := sf5.1.room_after (need := 536) hSp4
  have hEffPair : ∃ (adlSide s6 t6 : _) , (rSell - rawXfer > 0 →
        loadU64 mData (if mode == 2 then MktOff.adlLong else MktOff.adlShort) s5 = .ok adlSide s5 ∧
        loadU64 mData (if mode == 2 then MktOff.adlLong else MktOff.adlShort) t5 = .ok adlSide t5 ∧
        (∃ e, Math.mulDiv64 (rSell - rawXfer) adlSide ADL_ONE s5 = .ok e s6 ∧
              Math.mulDiv64 (rSell - rawXfer) adlSide ADL_ONE t5 = .ok e t6 ∧
              decide (e > 0) = true)) ∧
      (¬ (rSell - rawXfer > 0) → s6 = s5 ∧ t6 = t5) ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s6 t6 ∧ StackStep s5 s6 8 ∧
      BadSlotPres mktK f1 f2 s0 s5 s6 ∧ MetaPres dData mData f1 f2 s5 s6 ∧
      (do
        Program.debitLegRaw mData fLData slotSell rawXfer curSlot
        if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice
        else Program.applyExecSpread mData fLData fSData qty execPrice
        let markP ← loadU64 mData MktOff.markPrice
        let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
        if fee > 0 then
          let cBuy ← loadU64 fSData PflOff.capital
          SolanaM.require (cBuy >= fee) PErr.insufficientFunds
          storeU64 fSData PflOff.capital (cBuy - fee)
          Program.creditTradeFee dData mData fee
        Program.creditLegRaw mData fSData slotBuy (if mode == 2 then SIDE_LONG else SIDE_SHORT) rawXfer curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot
        if execPrice != 0 && execPrice != markP then
          if (mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP)) then
            Program.requirePortfolioIm fLData freshCtx curSlot
        Program.freeLegIfEmpty fLData slotSell) s6 = .ok () s' := by
    by_cases hrp : rSell - rawXfer > 0
    · simp only [hrp, ↓reduceIte] at h
      rw [bind_ok_iff] at h; rcases h with ⟨adlSide, sc2, hMa1, h⟩
      have ⟨hMa1T, hSimc2⟩ := sim_loadU64 hSim5 hMa.1 hMa.2.1 hMa.2.2.2 hMa1; cases ((loadU64_ok_iff ..).mp hMa1).2
      rw [bind_ok_iff] at h; rcases h with ⟨e, s6, hMd, h⟩
      have ⟨hReqE, hRest⟩ := bind_require_ok h
      obtain ⟨t6, hMdT, hSim6⟩ := sim_mulDiv64 hSimc2 hBadHi (hSp5.mono (by omega)) hMd
      have sf6 := sfp_mulDiv64 (hSp5.mono (by omega)) hMd
      exact ⟨adlSide, s6, t6, fun _ => ⟨hMa1, hMa1T, e, hMd, hMdT, hReqE⟩, fun hne => absurd hrp hne,
        hSim6, sf6.1, badSlotPres_of_stackOnly hf1 hf2 (sf6.hi hSp5.2), MetaPres.of_sfp dData mData sf6, hRest⟩
    · simp only [hrp, ↓reduceIte] at h
      exact ⟨0, s5, t5, fun hp => absurd hp hrp, fun _ => ⟨rfl, rfl⟩,
        hSim5, StackStep.refl _ 8, BadSlotPres.refl, MetaPres.refl dData mData f1 f2 s5, h⟩
  rcases hEffPair with ⟨adlSide, s6, t6, hEffPos, hEffNeg, hSim6, hSt6, hBp6, hMp6, h⟩
  have hSp6 : StackRoom s6 528 := hSt6.room_after (need := 528) hSp5
  rw [bind_ok_iff] at h; rcases h with ⟨_, s7, hDeb, h⟩
  obtain ⟨t7, hDebT, hSim7, hSt7, hBp7⟩ := sim_debitLegRaw hm hfL hf1 hf2 h12 hm1 hm2 hFL hLoM hLoFL hBadHi hLtS hNotBadS hSim6 (hSp6.mono (by omega)) hDeb
  have ⟨hMp7, _⟩ := mp_debitLegRaw (dData := dData) hm hfL hFL hLtS (hSp6.mono (by omega)) hDeb
  have hSp7 : StackRoom s7 488 := hSt7.room_after (need := 488) hSp6
  have hSprPair : ∃ s8 t8, (if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice
        else Program.applyExecSpread mData fLData fSData qty execPrice) s7 = .ok () s8 ∧
      (if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice
        else Program.applyExecSpread mData fLData fSData qty execPrice) t7 = .ok () t8 ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s8 t8 ∧ StackStep s7 s8 16 ∧
      BadSlotPres mktK f1 f2 s0 s7 s8 ∧ MetaPres dData mData f1 f2 s7 s8 ∧
      (do
        let markP ← loadU64 mData MktOff.markPrice
        let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
        if fee > 0 then
          let cBuy ← loadU64 fSData PflOff.capital
          SolanaM.require (cBuy >= fee) PErr.insufficientFunds
          storeU64 fSData PflOff.capital (cBuy - fee)
          Program.creditTradeFee dData mData fee
        Program.creditLegRaw mData fSData slotBuy (if mode == 2 then SIDE_LONG else SIDE_SHORT) rawXfer curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot
        if execPrice != 0 && execPrice != markP then
          if (mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP)) then
            Program.requirePortfolioIm fLData freshCtx curSlot
        Program.freeLegIfEmpty fLData slotSell) s8 = .ok () s' := by
    by_cases hm2b : (mode == 2) = true
    · simp only [hm2b, ↓reduceIte] at h ⊢
      rw [bind_ok_iff] at h; rcases h with ⟨_, s8, hSpr, hR⟩
      obtain ⟨t8, hSprT, hSim8, hSt8, hBp8⟩ := sim_applyExecSpread hm hfS hfL hf1 hf2 h12 hm1 hm2 hFS hFL hLoM hLoFS hLoFL hBadHi hSim7 (hSp7.mono (by omega)) hSpr
      have ⟨hMp8, _⟩ := mp_applyExecSpread (dData := dData) hfS hfL hFS hFL (hSp7.mono (by omega)) hSpr
      exact ⟨s8, t8, hSpr, hSprT, hSim8, hSt8, hBp8, hMp8, hR⟩
    · simp only [hm2b, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [bind_ok_iff] at h; rcases h with ⟨_, s8, hSpr, hR⟩
      obtain ⟨t8, hSprT, hSim8, hSt8, hBp8⟩ := sim_applyExecSpread hm hfL hfS hf1 hf2 h12 hm1 hm2 hFL hFS hLoM hLoFL hLoFS hBadHi hSim7 (hSp7.mono (by omega)) hSpr
      have ⟨hMp8, _⟩ := mp_applyExecSpread (dData := dData) hfL hfS hFL hFS (hSp7.mono (by omega)) hSpr
      exact ⟨s8, t8, hSpr, hSprT, hSim8, hSt8, hBp8, hMp8, hR⟩
  rcases hSprPair with ⟨s8, t8, _, hSprT, hSim8, hSt8, hBp8, hMp8, h⟩
  have hSp8 : StackRoom s8 472 := hSt8.room_after (need := 472) hSp7
  rw [bind_ok_iff] at h; rcases h with ⟨markP, sd1, hMp, h⟩
  have ⟨hMpT, hSimd1⟩ := sim_loadU64 hSim8 hMmp.1 hMmp.2.1 hMmp.2.2.2 hMp; cases ((loadU64_ok_iff ..).mp hMp).2
  rw [bind_ok_iff] at h; rcases h with ⟨tfBps, sd2, hTf, h⟩
  have ⟨hTfT, hSimd2⟩ := sim_loadU64 hSimd1 hMtf.1 hMtf.2.1 hMtf.2.2.2 hTf; cases ((loadU64_ok_iff ..).mp hTf).2
  rw [bind_ok_iff] at h; rcases h with ⟨fee, s9, hFee, h⟩
  obtain ⟨t9, hFeeT, hSim9⟩ := sim_computeMarginReq hSimd2 hBadHi (hSp8.mono (by omega)) hFee
  have sf9 := sfp_computeMarginReq (hSp8.mono (by omega)) hFee
  have hSp9 : StackRoom s9 456 := sf9.1.room_after (need := 456) hSp8
  have hStPre : StackStep s s9 208 := by
    have st1 := stackStep_mono (((hSt3.trans hSt4).trans sf5.1).trans hSt6) (by omega : 56 + 56 + 16 + 8 ≤ 136)
    have st2 := stackStep_mono ((hSt7.trans hSt8).trans sf9.1) (by omega : 40 + 16 + 16 ≤ 72)
    exact stackStep_mono ((stackStep_of_spEq hSp2Eq).trans (st1.trans st2)) (by omega)
  have hBpPre : BadSlotPres mktK f1 f2 s0 s s9 :=
    (((hBp2.trans hBp3).trans hBp4).trans ((badSlotPres_of_stackOnly hf1 hf2 (sf5.hi hSp4.2)).trans hBp6)).trans
    ((hBp7.trans hBp8).trans (badSlotPres_of_stackOnly hf1 hf2 (sf9.hi hSp8.2)))
  have hMpPre : MetaPres dData mData f1 f2 s s9 :=
    (((hMp2.trans hMp3).trans hMp4).trans ((MetaPres.of_sfp dData mData sf5).trans hMp6)).trans
    ((hMp7.trans hMp8).trans (MetaPres.of_sfp dData mData sf9))
  have hFresh9 : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s9 freshCtx := fun hNz =>
    freshCtxSafe_of_metaPres (Nat.le_trans hSim.spGe (Nat.le_trans hSim.spHi hFHi)) hMpPre (hFresh hNz)
  have hBp09 : BadSlotPres mktK f1 f2 s0 s0 s9 := hBp0.trans hBpPre
  have hFBc := mkF8 mktK s0 hfS hf1 hf2 h12 hFS hLoFS (o := PflOff.capital) (by decide)
  have hFeeTail : ∃ t', (if fee > 0 then do
        let cBuy ← loadU64 fSData PflOff.capital
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee)
        Program.creditTradeFee dData mData fee
        Program.creditLegRaw mData fSData slotBuy (if mode == 2 then SIDE_LONG else SIDE_SHORT) rawXfer curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot
        if execPrice != 0 && execPrice != markP then
          if (mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP)) then
            Program.requirePortfolioIm fLData freshCtx curSlot
        Program.freeLegIfEmpty fLData slotSell
      else do
        Program.creditLegRaw mData fSData slotBuy (if mode == 2 then SIDE_LONG else SIDE_SHORT) rawXfer curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot
        if execPrice != 0 && execPrice != markP then
          if (mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP)) then
            Program.requirePortfolioIm fLData freshCtx curSlot
        Program.freeLegIfEmpty fLData slotSell) t9 = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧ StackStep s9 s' 456 ∧
      BadSlotPres mktK f1 f2 s0 s9 s' ∧ MetaPres dData mData f1 f2 s9 s' := by
    by_cases hFeePos : fee > 0
    · simp only [hFeePos, ↓reduceIte] at h ⊢
      rw [bind_ok_iff] at h; rcases h with ⟨cBuy, se1, hcB, h⟩
      have ⟨hcBT, hSime1⟩ := sim_loadU64 hSim9 hFBc.1 hFBc.2.1 hFBc.2.2.2 hcB; cases ((loadU64_ok_iff ..).mp hcB).2
      have ⟨hReqF, h⟩ := bind_require_ok h
      rw [bind_ok_iff] at h; rcases h with ⟨_, se2, hwB, h⟩
      obtain ⟨te2, hwBT, hSime2, hStB, hBpB⟩ := sim_storeU64_bsp hf1 hf2 hSime1 hFBc.2.1 hFBc.2.2.1 hwB
      rw [bind_ok_iff] at h; rcases h with ⟨_, s10, hCrF, hRest⟩
      obtain ⟨t10, hCrFT, hSim10, hStF, hBpF⟩ := sim_creditTradeFee hd hm hf1 hf2 hd1 hd2 hm1 hm2 hLoD hLoM hSime2 hCrF
      have ⟨hMpF, _⟩ := mp_creditTradeFee (f1 := f1) (f2 := f2) hd hm hCrF
      have hMpFee : MetaPres dData mData f1 f2 s9 s10 :=
        (mp_storeU64 hFBc.2.1 (fun _ hx => dataSpanF hfS hFS (by decide) hx) hwB).trans hMpF
      have hStFee : StackStep s9 s10 0 := hStB.trans hStF
      have hBpFee : BadSlotPres mktK f1 f2 s0 s9 s10 := hBpB.trans hBpF
      have hFresh10 : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s10 freshCtx := fun hNz =>
        freshCtxSafe_of_metaPres (Nat.le_trans hSim9.spGe (Nat.le_trans hSim9.spHi hFHi)) hMpFee (hFresh9 hNz)
      obtain ⟨t', hFinT, hSim', hStFin, hBpFin, hMpFin⟩ :=
        sim_tradeCore_mode23_fin hm hfL hfS hf1 hf2 h12 hm1 hm2 hFL hFS hLoM hLo1 hLo2 hFHi
          hLtS hLtB hNotBadS hNotBadB (hBp09.trans hBpFee) hFresh10 hSim10 (hStFee.room_after (need := 432) (hSp9.mono (by omega))) hRest
      exact ⟨t', bind_ok_mpr hcBT (bind_ok_mpr (require_unit_ok hReqF) (bind_ok_mpr hwBT (bind_ok_mpr hCrFT hFinT))),
        hSim', stackStep_mono (hStFee.trans hStFin) (by omega), hBpFee.trans hBpFin, hMpFee.trans hMpFin⟩
    · simp only [hFeePos, ↓reduceIte] at h ⊢
      obtain ⟨t', hFinT, hSim', hStFin, hBpFin, hMpFin⟩ :=
        sim_tradeCore_mode23_fin hm hfL hfS hf1 hf2 h12 hm1 hm2 hFL hFS hLoM hLo1 hLo2 hFHi
          hLtS hLtB hNotBadS hNotBadB hBp09 hFresh9 hSim9 (hSp9.mono (by omega)) h
      exact ⟨t', hFinT, hSim', stackStep_mono hStFin (by omega), hBpFin, hMpFin⟩
  rcases hFeeTail with ⟨t', h9T, hSim', hStFin, hBpFin, hMpFin⟩
  let lpSell := Program.legPtrAt fLData slotSell
  let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
  have hMidT : (do
      Program.debitLegRaw mData fLData slotSell rawXfer curSlot
      if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice
      else Program.applyExecSpread mData fLData fSData qty execPrice
      let markP ← loadU64 mData MktOff.markPrice
      let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then
        let cBuy ← loadU64 fSData PflOff.capital
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee)
        Program.creditTradeFee dData mData fee
      Program.creditLegRaw mData fSData slotBuy (if mode == 2 then SIDE_LONG else SIDE_SHORT) rawXfer curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot
      if execPrice != 0 && execPrice != markP then
        if (mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP)) then
          Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotSell) t6 = .ok () t' := by
    by_cases hm2b : (mode == 2) = true
    · simp only [hm2b, ↓reduceIte] at hSprT h9T ⊢
      exact bind_ok_mpr hDebT (bind_ok_mpr hSprT (bind_ok_mpr hMpT (bind_ok_mpr hTfT (bind_ok_mpr hFeeT h9T))))
    · simp only [hm2b, Bool.false_eq_true, ↓reduceIte] at hSprT h9T ⊢
      exact bind_ok_mpr hDebT (bind_ok_mpr hSprT (bind_ok_mpr hMpT (bind_ok_mpr hTfT (bind_ok_mpr hFeeT h9T))))
  refine ⟨t', bind_ok_mpr (require_unit_ok hStAct) ?_,
    hSim', stackStep_mono (hStPre.trans hStFin) (by omega), hBpPre.trans hBpFin, hMpPre.trans hMpFin⟩
  have hTailM : (do
      let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
      let oiSide ← loadU64 mData (if mode == 2 then MktOff.oiLong else MktOff.oiShort)
      let rMktSide ← loadU64 mData (if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort)
      SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
      let slotSell ← Program.findLegLoop fLData mid 0
      SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
      let lpSell := Program.legPtrAt fLData slotSell
      Program.requireKeyEq mktKeyPtr (lpSell + LegOff.market) PErr.marketMismatch
      SolanaM.require ((← loadU8 lpSell LegOff.side) == targetSide) PErr.invalidSide
      let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr mid
      let lpBuy := Program.legPtrAt fSData slotBuy
      let sBuy ← loadU8 lpBuy LegOff.side
      SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false
      let rSell ← loadU64 lpSell LegOff.rawBasis
      let rawXfer ← Program.sideCapAndRedU64 oiSide rMktSide rSell qty
      let rSell' := rSell - rawXfer
      if rSell' > 0 then
        let adlSide ← loadU64 mData (if mode == 2 then MktOff.adlLong else MktOff.adlShort)
        SolanaM.require ((← Math.mulDiv64 rSell' adlSide ADL_ONE) > 0) PErr.invalidParams
      Program.debitLegRaw mData fLData slotSell rawXfer curSlot
      if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice
      else Program.applyExecSpread mData fLData fSData qty execPrice
      let markP ← loadU64 mData MktOff.markPrice
      let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then
        let cBuy ← loadU64 fSData PflOff.capital
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee)
        Program.creditTradeFee dData mData fee
      Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot
      if execPrice != 0 && execPrice != markP then
        let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
        if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotSell) t = .ok () t' := by
    refine bind_ok_mpr hMo1T (bind_ok_mpr hMr1T (bind_ok_mpr (require_unit_ok hOiOk)
      (bind_ok_mpr hFLT (bind_ok_mpr (require_unit_ok hSlOk) (bind_ok_mpr hRkT (bind_ok_mpr hLsST
        (bind_ok_mpr (require_unit_ok hSideSOk) (bind_ok_mpr hFST (bind_ok_mpr hLsBT
          (bind_ok_mpr (require_unit_ok hSideBOk) (bind_ok_mpr hSetST (bind_ok_mpr hSetBT
            (bind_ok_mpr hlRST (bind_ok_mpr hSCT ?_))))))))))))))
    split
    · rename_i hrp
      obtain ⟨_, hMaT, e, _, hMdT, hReqE⟩ := hEffPos hrp
      exact bind_ok_mpr hMaT (bind_ok_mpr hMdT (bind_ok_mpr (require_unit_ok hReqE) hMidT))
    · rename_i hrp
      obtain ⟨_, ht6eq⟩ := hEffNeg hrp
      rw [ht6eq] at hMidT
      exact hMidT
  by_cases ha : (st == STATUS_ACTIVE) = true
  · rw [ite_eq_left_of_eq_true (h := eq_true ha)]
    exact bind_ok_mpr (hOraT ha) hTailM
  · rw [ite_eq_right_of_eq_false (h := eq_false ha)]
    exact hTailM

private theorem sim_tradeCore {mktK : Pubkey}
    {dData mData fLData fSData f1 f2 stackHi freshHi argsPtr : Ptr} {s0 s t s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hd1 : spansDisjoint dData DexOff.size f1 PflOff.size) (hd2 : spansDisjoint dData DexOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hFL : fLData = f1 ∨ fLData = f2) (hFS : fSData = f1 ∨ fSData = f2)
    (hLoD : stackHi.toNat ≤ dData.toNat) (hLoM : stackHi.toNat ≤ mData.toNat)
    (hLo1 : stackHi.toNat ≤ f1.toNat) (hLo2 : stackHi.toNat ≤ f2.toNat) (hFHi : stackHi.toNat ≤ freshHi.toNat)
    (hHi : stackHi.toNat ≤ STACK_MEM_HI.toNat)
    (hArgs2 : argsPtr.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hArgsEq : ∀ x, inSpan argsPtr 40 x → t.mem x = s.mem x)
    (hMK1 : stackHi.toNat ≤ (s.readU64 (argsPtr + 0)).toNat) (hMK2 : (s.readU64 (argsPtr + 0)).toNat + 32 ≤ 2 ^ 64)
    (hMKND : ∀ x, inSpan (s.readU64 (argsPtr + 0)) 32 x → ¬ DataSpan dData mData f1 f2 x)
    (hMKVal : readPubkey s (s.readU64 (argsPtr + 0)) = mktK)
    (hBp0 : BadSlotPres mktK f1 f2 s0 s0 s)
    (hFresh : s.readU64 (argsPtr + 32) ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s (s.readU64 (argsPtr + 32)))
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) stackHi s t) (hSp : StackRoom s (tradeCoreStackNeed (s.readU8 (argsPtr + 8))))
    (h : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    ∃ t', Program.tradeCore dData mData fLData fSData argsPtr t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) stackHi s' t' ∧
      StackStep s s' (tradeCoreStackNeed (s.readU8 (argsPtr + 8))) ∧
      BadSlotPres mktK f1 f2 s0 s s' ∧ MetaPres dData mData f1 f2 s s' := by
  have hBadHi := badAddr_hi (mktK := mktK) (s0 := s0) hf1 hf2 hLo1 hLo2
  have hHiLt := STACK_MEM_HI.toNat_lt
  have h40u : (40 : UInt64).toNat = 40 := rfl; have h8u : (8 : UInt64).toNat = 8 := rfl; have h1u : (1 : UInt64).toNat = 1 := rfl
  have h0u : (0 : UInt64).toNat = 0 := rfl; have h9u : (9 : UInt64).toNat = 9 := rfl
  have h16u : (16 : UInt64).toNat = 16 := rfl; have h24u : (24 : UInt64).toNat = 24 := rfl; have h32u : (32 : UInt64).toNat = 32 := rfl
  have hArgsAdd : ∀ {o : UInt64}, o.toNat + 8 ≤ 40 →
      (argsPtr + o).toNat = argsPtr.toNat + o.toNat ∧ (argsPtr + o).toNat + 8 ≤ 2 ^ 64 := fun ho =>
    ⟨u64_add_toNat_noWrap (by omega), by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
  have hRd64A : ∀ {o : UInt64} (ho : o.toNat + 8 ≤ 40), t.readU64 (argsPtr + o) = s.readU64 (argsPtr + o) := fun {o} ho =>
    readU64_eq_of_memEqRange (hArgsAdd ho).2 fun x hx => hArgsEq x (by
      unfold inSpan at hx ⊢; rw [(hArgsAdd ho).1] at hx; omega)
  have hRd8A : ∀ {o : UInt64} (ho : o.toNat + 1 ≤ 40), t.readU8 (argsPtr + o) = s.readU8 (argsPtr + o) := fun {o} ho =>
    hArgsEq _ ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
  have mkLoad64 : ∀ {o : UInt64} (ho : o.toNat + 8 ≤ 40),
      loadU64 argsPtr o s = .ok (s.readU64 (argsPtr + o)) s ∧ loadU64 argsPtr o t = .ok (s.readU64 (argsPtr + o)) t := fun ho =>
    ⟨(loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩, (loadU64_ok_iff ..).mpr ⟨(hRd64A ho).symm, rfl⟩⟩
  have mkLoad8 : ∀ {o : UInt64} (ho : o.toNat + 1 ≤ 40),
      loadU8 argsPtr o s = .ok (s.readU8 (argsPtr + o)) s ∧ loadU8 argsPtr o t = .ok (s.readU8 (argsPtr + o)) t := fun ho =>
    ⟨(loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩, (loadU8_ok_iff ..).mpr ⟨(hRd8A ho).symm, rfl⟩⟩
  have hA0 := mkLoad64 (o := 0) (by decide); have hA8 := mkLoad8 (o := 8) (by decide); have hA9 := mkLoad8 (o := 9) (by decide)
  have hA16 := mkLoad64 (o := 16) (by decide); have hA24 := mkLoad64 (o := 24) (by decide); have hA32 := mkLoad64 (o := 32) (by decide)
  unfold Program.tradeCore at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨mktKeyPtr, sa0, hL0, h⟩; rw [loadU64_ok_iff] at hL0; rcases hL0 with ⟨hMK_eq, hsa0⟩; subst sa0; subst mktKeyPtr
  rw [bind_ok_iff] at h; rcases h with ⟨mode, sa1, hL8, h⟩; rw [loadU8_ok_iff] at hL8; rcases hL8 with ⟨hMd_eq, hsa1⟩; subst sa1; subst mode
  rw [bind_ok_iff] at h; rcases h with ⟨allowWideClose, sa2, hL9, h⟩; rw [loadU8_ok_iff] at hL9; rcases hL9 with ⟨hAw_eq, hsa2⟩; subst sa2; subst allowWideClose
  rw [bind_ok_iff] at h; rcases h with ⟨qty, sa3, hL16, h⟩; rw [loadU64_ok_iff] at hL16; rcases hL16 with ⟨hQty_eq, hsa3⟩; subst sa3; subst qty
  rw [bind_ok_iff] at h; rcases h with ⟨execPrice, sa4, hL24, h⟩; rw [loadU64_ok_iff] at hL24; rcases hL24 with ⟨hEx_eq, hsa4⟩; subst sa4; subst execPrice
  rw [bind_ok_iff] at h; rcases h with ⟨freshCtx, sa5, hL32, h⟩; rw [loadU64_ok_iff] at hL32; rcases hL32 with ⟨hFr_eq, hsa5⟩; subst sa5; subst freshCtx
  have ⟨hQtyOk, h⟩ := bind_require_ok h
  have hMst := mkM1 mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.status) (by decide)
  have hMmid := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hLoM (o := MktOff.marketId) (w := 8) (by decide)
  rw [bind_ok_iff] at h; rcases h with ⟨st, sb1, hStL, h⟩
  have ⟨hStLT, hSimb1⟩ := sim_loadU8 hSim hMst.1 hMst.2.2 hStL; cases ((loadU8_ok_iff ..).mp hStL).2
  have hNeedGe41 : 41 ≤ tradeCoreStackNeed (s.readU8 (argsPtr + 8)) := by unfold tradeCoreStackNeed; split <;> omega
  rw [bind_ok_iff] at h; rcases h with ⟨curSlot, sClk, hClk, h⟩
  obtain ⟨tClk, hClkT, hSimClk⟩ := sim_getClockSlot hSimb1 hHi hBadHi (hSp.mono hNeedGe41) hClk
  have sfClk := sfp_getClockSlot (hSp.mono hNeedGe41) hClk
  have hBpClk := badSlotPres_of_stackOnly (mktK := mktK) (s0 := s0) hf1 hf2 (sfClk.hi hSp.2)
  have hMpClk := MetaPres.of_sfp dData mData (f1 := f1) (f2 := f2) sfClk
  have hFreshClk : s.readU64 (argsPtr + 32) ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 sClk (s.readU64 (argsPtr + 32)) := fun hNz =>
    freshCtxSafe_of_metaPres (Nat.le_trans hSim.spGe (Nat.le_trans hSim.spHi hFHi)) hMpClk (hFresh hNz)
  have hMKValClk : readPubkey sClk (s.readU64 (argsPtr + 0)) = mktK := (readPubkey_eq_of_memEqRange hMK2 fun x hx =>
    hMpClk.2 x (Nat.le_trans hSim.spGe (Nat.le_trans hSim.spHi (Nat.le_trans hMK1 hx.1))) (hMKND x hx)).trans hMKVal
  rw [bind_ok_iff] at h; rcases h with ⟨mid, sc1, hMid, h⟩
  have ⟨hMidT, hSimc1⟩ := sim_loadU64 hSimClk hMmid.1 hMmid.2.1 hMmid.2.2.2 hMid; cases ((loadU64_ok_iff ..).mp hMid).2
  by_cases hm0 : (s.readU8 (argsPtr + 8) == 0) = true
  · have hm0Eq : s.readU8 (argsPtr + 8) = 0 := beq_iff_eq.mp hm0
    have hNeed : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) = 736 := by unfold tradeCoreStackNeed; rw [hm0Eq]; rfl
    have hSpClk : StackRoom sClk 696 := sfClk.1.room_after (need := 696) (hSp.mono (by rw [hNeed]; omega))
    simp only [hm0, ↓reduceIte] at h
    obtain ⟨t', hBodyT, hSim', hStB, hBpB, hMpB⟩ := sim_tradeCore_mode0 hd hm hfL hfS hf1 hf2 h12 hd1 hd2 hm1 hm2
      hFL hFS hLoD hLoM hLo1 hLo2 hFHi hMK1 hMK2 hMKND hMKValClk (hBp0.trans hBpClk) hFreshClk hSimc1 hSpClk h
    exact ⟨t', bind_ok_mpr hA0.2 (bind_ok_mpr hA8.2 (bind_ok_mpr hA9.2 (bind_ok_mpr hA16.2 (bind_ok_mpr hA24.2 (bind_ok_mpr hA32.2
      (bind_ok_mpr (require_unit_ok hQtyOk) (bind_ok_mpr hStLT (bind_ok_mpr hClkT (bind_ok_mpr hMidT (by
        simp only [hm0, ↓reduceIte]; exact hBodyT)))))))))), hSim',
      by rw [hNeed]; exact stackStep_mono (sfClk.1.trans hStB) (by omega),
      hBpClk.trans hBpB, hMpClk.trans hMpB⟩
  · have hmNe0 : s.readU8 (argsPtr + 8) ≠ 0 := fun he => hm0 (beq_iff_eq.mpr he)
    have hNeed : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) = 704 := by unfold tradeCoreStackNeed; simp [hmNe0]
    have hSpClk : StackRoom sClk 664 := sfClk.1.room_after (need := 664) (hSp.mono (by rw [hNeed]; omega))
    simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hm1b : (s.readU8 (argsPtr + 8) == 1) = true
    · simp only [hm1b, ↓reduceIte] at h
      obtain ⟨t', hBodyT, hSim', hStB, hBpB, hMpB⟩ := sim_tradeCore_mode1 hd hm hfL hfS hf1 hf2 h12 hd1 hd2 hm1 hm2
        hFL hFS hLoD hLoM hLo1 hLo2 hFHi hMK1 hMK2 hMKND hMKValClk (hBp0.trans hBpClk) hFreshClk hSimc1 hSpClk h
      exact ⟨t', bind_ok_mpr hA0.2 (bind_ok_mpr hA8.2 (bind_ok_mpr hA9.2 (bind_ok_mpr hA16.2 (bind_ok_mpr hA24.2 (bind_ok_mpr hA32.2
        (bind_ok_mpr (require_unit_ok hQtyOk) (bind_ok_mpr hStLT (bind_ok_mpr hClkT (bind_ok_mpr hMidT (by
          simp only [hm0, Bool.false_eq_true, ↓reduceIte, hm1b]; exact hBodyT)))))))))), hSim',
        by rw [hNeed]; exact stackStep_mono (sfClk.1.trans hStB) (by omega),
        hBpClk.trans hBpB, hMpClk.trans hMpB⟩
    · simp only [hm1b, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hm23b : (s.readU8 (argsPtr + 8) == 2 || s.readU8 (argsPtr + 8) == 3) = true
      · simp only [hm23b, ↓reduceIte] at h
        have hm23 : s.readU8 (argsPtr + 8) = 2 ∨ s.readU8 (argsPtr + 8) = 3 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hm23b; exact hm23b
        obtain ⟨t', hBodyT, hSim', hStB, hBpB, hMpB⟩ := sim_tradeCore_mode23 hd hm hfL hfS hf1 hf2 h12 hd1 hd2 hm1 hm2
          hFL hFS hLoD hLoM hLo1 hLo2 hFHi hMK1 hMK2 hMKND hMKValClk (hBp0.trans hBpClk) hFreshClk hSimc1 hSpClk hm23 h
        exact ⟨t', bind_ok_mpr hA0.2 (bind_ok_mpr hA8.2 (bind_ok_mpr hA9.2 (bind_ok_mpr hA16.2 (bind_ok_mpr hA24.2 (bind_ok_mpr hA32.2
          (bind_ok_mpr (require_unit_ok hQtyOk) (bind_ok_mpr hStLT (bind_ok_mpr hClkT (bind_ok_mpr hMidT (by
            simp only [hm0, Bool.false_eq_true, ↓reduceIte, hm1b, hm23b]; exact hBodyT)))))))))), hSim',
          by rw [hNeed]; exact stackStep_mono (sfClk.1.trans hStB) (by omega),
          hBpClk.trans hBpB, hMpClk.trans hMpB⟩
      · simp only [hm23b, Bool.false_eq_true, ↓reduceIte] at h; unfold SolanaM.fail at h; cases h

private theorem mem_writeU64_inside (sa ta : SvmState) (a x v : UInt64)
    (hNW : a.toNat + 8 ≤ 2 ^ 64) (hin : inSpan a 8 x) :
    (sa.writeU64 a v).mem x = (ta.writeU64 a v).mem x := by
  have h1 : (1 : UInt64).toNat = 1 := rfl; have h2 : (2 : UInt64).toNat = 2 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have n4 : (a + 4).toNat = a.toNat + 4 := u64_add_toNat_noWrap (by omega)
  have n2 : (a + 2).toNat = a.toNat + 2 := u64_add_toNat_noWrap (by omega)
  have n1 : (a + 1).toNat = a.toNat + 1 := u64_add_toNat_noWrap (by omega)
  have n41 : (a + 4 + 1).toNat = a.toNat + 5 := by rw [u64_add_toNat_noWrap (by omega), n4, h1]
  have n42 : (a + 4 + 2).toNat = a.toNat + 6 := by rw [u64_add_toNat_noWrap (by omega), n4, h2]
  have n421 : (a + 4 + 2 + 1).toNat = a.toNat + 7 := by rw [u64_add_toNat_noWrap (by omega), n42, h1]
  have n21 : (a + 2 + 1).toNat = a.toNat + 3 := by rw [u64_add_toNat_noWrap (by omega), n2, h1]
  have step8 : ∀ {s1 s2 : SvmState} (p : Ptr) (b : UInt8), (x ≠ p → s1.mem x = s2.mem x) →
      (s1.writeU8 p b).mem x = (s2.writeU8 p b).mem x := fun p b h => by
    by_cases hx : x = p
    · subst hx; rw [mem_writeU8_same, mem_writeU8_same]
    · rw [mem_writeU8_ne _ _ _ _ hx, mem_writeU8_ne _ _ _ _ hx]; exact h hx
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16
  refine step8 _ _ fun c7 => step8 _ _ fun c6 => step8 _ _ fun c5 => step8 _ _ fun c4 =>
    step8 _ _ fun c3 => step8 _ _ fun c2 => step8 _ _ fun c1 => step8 _ _ fun c0 => ?_
  exfalso
  unfold inSpan at hin
  have hne : ∀ {y : UInt64}, x ≠ y → x.toNat ≠ y.toNat := fun h e => h (UInt64.toNat_inj.mp e)
  have k7 := hne c7; have k6 := hne c6; have k5 := hne c5; have k4 := hne c4
  have k3 := hne c3; have k2 := hne c2; have k1 := hne c1; have k0 := hne c0
  omega

private theorem readU8_writeU64_same_b (s : SvmState) (p v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).readU8 p = v.toUInt8 := by
  have hNe : ∀ k : UInt64, 0 < k.toNat → k.toNat < 8 → p + k ≠ p := fun k hk1 hk2 heq => by
    have hAdd : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hNat := congrArg UInt64.toNat heq; rw [hAdd] at hNat; omega
  have hNe41 : p + 4 + 1 ≠ p := by have h41 : p + 4 + 1 = p + 5 := UInt64.add_assoc p 4 1; rw [h41]; exact hNe 5 (by decide) (by decide)
  have hNe42 : p + 4 + 2 ≠ p := by have h42 : p + 4 + 2 = p + 6 := UInt64.add_assoc p 4 2; rw [h42]; exact hNe 6 (by decide) (by decide)
  have hNe421 : p + 4 + 2 + 1 ≠ p := by
    have h421 : p + 4 + 2 + 1 = p + 7 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    rw [h421]; exact hNe 7 (by decide) (by decide)
  have hNe21 : p + 2 + 1 ≠ p := by have h21 : p + 2 + 1 = p + 3 := UInt64.add_assoc p 2 1; rw [h21]; exact hNe 3 (by decide) (by decide)
  unfold SvmState.readU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [beq_eq_false_iff_ne.mpr (hNe 1 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 2 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 4 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr hNe41.symm, beq_eq_false_iff_ne.mpr hNe42.symm,
    beq_eq_false_iff_ne.mpr hNe421.symm, beq_eq_false_iff_ne.mpr hNe21.symm,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  apply UInt8.toNat_inj.mp
  change ((v.toNat % 2 ^ 32) % 2 ^ 16) % 2 ^ 8 = v.toNat % 2 ^ 8
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 16), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32)]

private theorem sim_tradeNettedCore {mktK : Pubkey}
    {dData mData fBuyer fSeller f1 f2 freshHi argsPtr : Ptr} {s0 s t s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hd1 : spansDisjoint dData DexOff.size f1 PflOff.size) (hd2 : spansDisjoint dData DexOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hFB : fBuyer = f1 ∨ fBuyer = f2) (hFS : fSeller = f1 ∨ fSeller = f2)
    (hLoD : STACK_MEM_HI.toNat ≤ dData.toNat) (hLoM : STACK_MEM_HI.toNat ≤ mData.toNat)
    (hLo1 : STACK_MEM_HI.toNat ≤ f1.toNat) (hLo2 : STACK_MEM_HI.toNat ≤ f2.toNat)
    (hFHi : s.stackSp.toNat ≤ freshHi.toNat)
    (hArgs1 : s.stackSp.toNat ≤ argsPtr.toNat) (hArgs2 : argsPtr.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hMK1 : STACK_MEM_HI.toNat ≤ (s.readU64 (argsPtr + 0)).toNat) (hMK2 : (s.readU64 (argsPtr + 0)).toNat + 32 ≤ 2 ^ 64)
    (hMKND : ∀ x, inSpan (s.readU64 (argsPtr + 0)) 32 x → ¬ DataSpan dData mData f1 f2 x)
    (hMKVal : readPubkey s (s.readU64 (argsPtr + 0)) = mktK)
    (hBp0 : BadSlotPres mktK f1 f2 s0 s0 s)
    (hFresh : s.readU64 (argsPtr + 32) ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s (s.readU64 (argsPtr + 32)))
    (hSim : SimAgree (BadAddr mktK f1 f2 s0) s.stackSp s t) (hSpEq : t.stackSp = s.stackSp) (hSp : StackRoom s 2232)
    (h : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    ∃ t', Program.tradeNettedCore dData mData fBuyer fSeller argsPtr t = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) STACK_MEM_HI s' t' ∧
      StackStep s s' 2232 ∧ BadSlotPres mktK f1 f2 s0 s s' := by
  have hSLeHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSp.2
  have hSLeD : s.stackSp.toNat ≤ dData.toNat := Nat.le_trans hSLeHi hLoD
  have hSLeM : s.stackSp.toNat ≤ mData.toNat := Nat.le_trans hSLeHi hLoM
  have hSLe1 : s.stackSp.toNat ≤ f1.toNat := Nat.le_trans hSLeHi hLo1
  have hSLe2 : s.stackSp.toNat ≤ f2.toNat := Nat.le_trans hSLeHi hLo2
  have hSLeB : s.stackSp.toNat ≤ fBuyer.toNat := by rcases hFB with rfl | rfl; exact hSLe1; exact hSLe2
  have hSLeS : s.stackSp.toNat ≤ fSeller.toNat := by rcases hFS with rfl | rfl; exact hSLe1; exact hSLe2
  have hSLeMK : s.stackSp.toNat ≤ (s.readU64 (argsPtr + 0)).toNat := Nat.le_trans hSLeHi hMK1
  have hBadHiS : ∀ x, BadAddr mktK f1 f2 s0 x → s.stackSp.toNat ≤ x.toNat := fun x hB =>
    Nat.le_trans hSLeHi (badAddr_hi hf1 hf2 hLo1 hLo2 x hB)
  have hHiLt := STACK_MEM_HI.toNat_lt
  have h40u : (40 : UInt64).toNat = 40 := rfl; have h8u : (8 : UInt64).toNat = 8 := rfl; have h1u : (1 : UInt64).toNat = 1 := rfl
  have h0u : (0 : UInt64).toNat = 0 := rfl; have h9u : (9 : UInt64).toNat = 9 := rfl
  have h16u : (16 : UInt64).toNat = 16 := rfl; have h24u : (24 : UInt64).toNat = 24 := rfl; have h32u : (32 : UInt64).toNat = 32 := rfl
  have hArgsAdd : ∀ {o : UInt64}, o.toNat + 8 ≤ 40 →
      (argsPtr + o).toNat = argsPtr.toNat + o.toNat ∧ (argsPtr + o).toNat + 8 ≤ 2 ^ 64 := fun ho =>
    ⟨u64_add_toNat_noWrap (by omega), by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
  have hArgsNB : ∀ x, inSpan argsPtr 40 x → ¬ BadAddr mktK f1 f2 s0 x := fun x hx hB => by
    have := badAddr_hi hf1 hf2 hLo1 hLo2 x hB; unfold inSpan at hx; omega
  have hRd64A : ∀ {o : UInt64} (ho : o.toNat + 8 ≤ 40), t.readU64 (argsPtr + o) = s.readU64 (argsPtr + o) := fun {o} ho =>
    hSim.readU64_eq (Nat.le_trans hArgs1 (by rw [(hArgsAdd ho).1]; omega)) (hArgsAdd ho).2 fun x hx =>
      hArgsNB x (by unfold inSpan at hx ⊢; rw [(hArgsAdd ho).1] at hx; omega)
  have hRd8A : ∀ {o : UInt64} (ho : o.toNat + 1 ≤ 40), t.readU8 (argsPtr + o) = s.readU8 (argsPtr + o) := fun {o} ho =>
    hSim.readU8_eq (Nat.le_trans hArgs1 (by rw [u64_add_toNat_noWrap (by omega)]; omega))
      (hArgsNB _ ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩)
  have mkLoad64 : ∀ {o : UInt64} (ho : o.toNat + 8 ≤ 40),
      loadU64 argsPtr o s = .ok (s.readU64 (argsPtr + o)) s ∧ loadU64 argsPtr o t = .ok (s.readU64 (argsPtr + o)) t := fun ho =>
    ⟨(loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩, (loadU64_ok_iff ..).mpr ⟨(hRd64A ho).symm, rfl⟩⟩
  have mkLoad8 : ∀ {o : UInt64} (ho : o.toNat + 1 ≤ 40),
      loadU8 argsPtr o s = .ok (s.readU8 (argsPtr + o)) s ∧ loadU8 argsPtr o t = .ok (s.readU8 (argsPtr + o)) t := fun ho =>
    ⟨(loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩, (loadU8_ok_iff ..).mpr ⟨(hRd8A ho).symm, rfl⟩⟩
  have hA0 := mkLoad64 (o := 0) (by decide); have hA9 := mkLoad8 (o := 9) (by decide)
  have hA16 := mkLoad64 (o := 16) (by decide); have hA24 := mkLoad64 (o := 24) (by decide); have hA32 := mkLoad64 (o := 32) (by decide)
  have hMmid := mkM_sub mktK s0 hm hf1 hf2 hm1 hm2 hSLeM (o := MktOff.marketId) (w := 8) (by decide)
  unfold Program.tradeNettedCore at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨mktKeyPtr, sa0, hL0, h⟩; rw [loadU64_ok_iff] at hL0; rcases hL0 with ⟨hMK_eq, hsa0⟩; subst sa0; subst mktKeyPtr
  rw [bind_ok_iff] at h; rcases h with ⟨allowWideClose, sa1, hL9, h⟩; rw [loadU8_ok_iff] at hL9; rcases hL9 with ⟨hAw_eq, hsa1⟩; subst sa1; subst allowWideClose
  rw [bind_ok_iff] at h; rcases h with ⟨qty, sa2, hL16, h⟩; rw [loadU64_ok_iff] at hL16; rcases hL16 with ⟨hQty_eq, hsa2⟩; subst sa2; subst qty
  rw [bind_ok_iff] at h; rcases h with ⟨execPrice, sa3, hL24, h⟩; rw [loadU64_ok_iff] at hL24; rcases hL24 with ⟨hEx_eq, hsa3⟩; subst sa3; subst execPrice
  rw [bind_ok_iff] at h; rcases h with ⟨freshCtx, sa4, hL32, h⟩; rw [loadU64_ok_iff] at hL32; rcases hL32 with ⟨hFr_eq, hsa4⟩; subst sa4; subst freshCtx
  have ⟨hQtyOk, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨mid, sm1, hMid, h⟩
  have ⟨hMidT, _⟩ := sim_loadU64 hSim hMmid.1 hMmid.2.1 hMmid.2.2.2 hMid
  rw [loadU64_ok_iff] at hMid; rcases hMid with ⟨hMidEq, hSm1⟩; subst sm1; cases hMidEq
  rw [bind_ok_iff] at h; rcases h with ⟨closeB, s1, hCB, h⟩
  obtain ⟨t1, hCBT, hSim1, hSt1, hEq1⟩ := sim_legCloseCapU64 hm hfB hf1 hf2 h12 hm1 hm2 hFB hSLeM hSLeB hBadHiS
    (Or.inr rfl) (badSlotPres_to_hBadStill hfB hFB hBp0) hSim (hSp.mono (by omega)) hCB
  have ⟨hSp1Eq, hSim1Sp⟩ := hEq1 hSpEq; have hSim1S := hSim1Sp rfl
  have hBadHi1 : ∀ x, BadAddr mktK f1 f2 s0 x → s1.stackSp.toNat ≤ x.toNat := fun x hB => Nat.le_trans hSt1.2 (hBadHiS x hB)
  have hSp1 : StackRoom s1 2224 := hSt1.room_after (need := 2224) hSp
  have hSLe1_M : s1.stackSp.toNat ≤ mData.toNat := Nat.le_trans hSt1.2 hSLeM
  have hSLe1_S : s1.stackSp.toNat ≤ fSeller.toNat := Nat.le_trans hSt1.2 hSLeS
  rw [bind_ok_iff] at h; rcases h with ⟨closeS, s2, hCS, h⟩
  have hSfpCB := sfp_legCloseCapU64 (hSp.mono (by omega)) hCB
  have hBp1 := badSlotPres_of_stackOnly (mktK := mktK) (s0 := s0) hf1 hf2 (hSfpCB.hi hSp.2)
  obtain ⟨t2, hCST, hSim2, hSt2, hEq2⟩ := sim_legCloseCapU64 hm hfS hf1 hf2 h12 hm1 hm2 hFS hSLe1_M hSLe1_S hBadHi1
    (Or.inl rfl) (badSlotPres_to_hBadStill hfS hFS (hBp0.trans hBp1)) hSim1S (hSp1.mono (by omega)) hCS
  have hSfpCS := sfp_legCloseCapU64 (hSp1.mono (by omega)) hCS
  have ⟨hSp2Eq, _⟩ := hEq2 hSp1Eq
  have hSp2 : StackRoom s2 2216 := hSt2.room_after (need := 2216) hSp1
  have hS2Hi : s2.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSp2.2
  have hSim2B : SimAgree (BadAddr mktK f1 f2 s0) s.stackSp s2 t2 :=
    ⟨fun x hx hNB => hSim2.mem x (Nat.le_trans hSt1.2 hx) hNB, hSim2.badZ, hSim2.spGe, by rw [hSp2Eq]; exact Nat.le_trans hSt2.2 hSt1.2, hSim2.slot⟩
  rw [bind_ok_iff] at h; rcases h with ⟨subArgs, s3a, hAl, h⟩
  rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨hSubEq, hs3a⟩; subst s3a
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign40] at hSubEq; subst hSubEq
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSubNat : (s2.stackSp - 40).toNat = s2.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by have := hSp2.1; omega)
  have hSubLeHi : (s2.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hSp2.1; have := hSp2.2; omega
  have hSubLeS : (s2.stackSp - 40).toNat + 40 ≤ s.stackSp.toNat := by have := hSp2.1; have := hSt1.2; have := hSt2.2; omega
  have hAlT : stackAlloc 40 t2 = .ok (s2.stackSp - 40) { t2 with stackSp := s2.stackSp - 40 } := by
    rw [stackAlloc_ok_iff]; exact ⟨by rw [hSp2Eq, hAlign40], rfl⟩
  let s3a : SvmState := { s2 with stackSp := s2.stackSp - 40 }
  let t3a : SvmState := { t2 with stackSp := s2.stackSp - 40 }
  have hSim3a : SimAgree (BadAddr mktK f1 f2 s0) s.stackSp s3a t3a :=
    ⟨hSim2B.mem, hSim2B.badZ, Nat.le_refl _, by change (s2.stackSp - 40).toNat ≤ s.stackSp.toNat; omega, hSim2B.slot⟩
  have hSubNB : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ 40 →
      ∀ x, inSpan (s2.stackSp - 40 + o) w x → ¬ BadAddr mktK f1 f2 s0 x := fun {o} {w} ho x hx hB => by
    have := badAddr_hi hf1 hf2 hLo1 hLo2 x hB
    have hnw := u64_add_toNat_noWrap (a := s2.stackSp - 40) (b := o) (by omega)
    unfold inSpan at hx; rw [hnw] at hx; omega
  have hSubAdd : ∀ {o : UInt64}, o.toNat + 8 ≤ 40 →
      (s2.stackSp - 40 + o).toNat = (s2.stackSp - 40).toNat + o.toNat ∧ (s2.stackSp - 40 + o).toNat + 8 ≤ 2 ^ 64 := fun {o} ho =>
    ⟨u64_add_toNat_noWrap (by omega), by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
  have simW64Sub : ∀ {o v : UInt64} {sa ta sb : SvmState}, o.toNat + 8 ≤ 40 →
      SimAgree (BadAddr mktK f1 f2 s0) s.stackSp sa ta →
      storeU64 (s2.stackSp - 40) o v sa = .ok () sb →
      ∃ tb, storeU64 (s2.stackSp - 40) o v ta = .ok () tb ∧ SimAgree (BadAddr mktK f1 f2 s0) s.stackSp sb tb ∧
        (∀ x, (s2.stackSp - 40 + o).toNat ≤ x.toNat → x.toNat < (s2.stackSp - 40 + o).toNat + 8 → tb.mem x = sb.mem x) ∧
        (∀ x, (x.toNat < (s2.stackSp - 40 + o).toNat ∨ (s2.stackSp - 40 + o).toNat + 8 ≤ x.toNat) → sb.mem x = sa.mem x ∧ tb.mem x = ta.mem x) ∧
        sb.stackSp = sa.stackSp ∧ tb.stackSp = ta.stackSp := fun {o v sa ta sb} ho hSa hw => by
    rw [storeU64_ok_iff] at hw; subst sb
    refine ⟨ta.writeU64 (s2.stackSp - 40 + o) v, (storeU64_ok_iff ..).mpr rfl,
      ⟨fun x hx hNB => by
        rw [mem_writeU64_outside_span _ _ _ v (hSubAdd ho).2 (fun hin => by unfold inSpan at hin; rw [(hSubAdd ho).1] at hin; omega),
            mem_writeU64_outside_span _ _ _ v (hSubAdd ho).2 (fun hin => by unfold inSpan at hin; rw [(hSubAdd ho).1] at hin; omega)]
        exact hSa.mem x hx hNB,
       fun x hB => by
        rw [mem_writeU64_outside_span _ _ _ v (hSubAdd ho).2 (fun hin => hSubNB ho x hin hB)]
        exact hSa.badZ x hB,
       hSa.spGe, hSa.spHi, hSa.slot⟩,
      fun x hx1 hx2 => by
        have hin : inSpan (s2.stackSp - 40 + o) 8 x := ⟨hx1, by have : (8 : UInt64).toNat = 8 := rfl; omega⟩
        exact (mem_writeU64_inside ta sa _ x v (hSubAdd ho).2 hin),
      fun x hx => by
        have hout : ¬ inSpan (s2.stackSp - 40 + o) 8 x := by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega
        exact ⟨mem_writeU64_outside_span _ _ _ v (hSubAdd ho).2 hout, mem_writeU64_outside_span _ _ _ v (hSubAdd ho).2 hout⟩,
      rfl, rfl⟩
  have simW8Sub : ∀ {o : UInt64} {v : UInt8} {sa ta sb : SvmState}, o.toNat + 1 ≤ 40 →
      SimAgree (BadAddr mktK f1 f2 s0) s.stackSp sa ta →
      storeU8 (s2.stackSp - 40) o v sa = .ok () sb →
      ∃ tb, storeU8 (s2.stackSp - 40) o v ta = .ok () tb ∧ SimAgree (BadAddr mktK f1 f2 s0) s.stackSp sb tb ∧
        tb.mem (s2.stackSp - 40 + o) = sb.mem (s2.stackSp - 40 + o) ∧
        (∀ x, x ≠ s2.stackSp - 40 + o → sb.mem x = sa.mem x ∧ tb.mem x = ta.mem x) ∧
        sb.stackSp = sa.stackSp ∧ tb.stackSp = ta.stackSp := fun {o v sa ta sb} ho hSa hw => by
    rw [storeU8_ok_iff] at hw; subst sb
    refine ⟨ta.writeU8 (s2.stackSp - 40 + o) v, (storeU8_ok_iff ..).mpr rfl,
      ⟨fun x hx hNB => by
        have hne : x ≠ s2.stackSp - 40 + o := fun he => by subst he; rw [u64_add_toNat_noWrap (by omega)] at hx; omega
        rw [mem_writeU8_ne _ _ x v hne, mem_writeU8_ne _ _ x v hne]; exact hSa.mem x hx hNB,
       fun x hB => by
        have h1u : (1 : UInt64).toNat = 1 := rfl
        have hne : x ≠ s2.stackSp - 40 + o := fun he => hSubNB (w := 1) ho x (by subst he; exact ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩) hB
        rw [mem_writeU8_ne _ _ x v hne]; exact hSa.badZ x hB,
       hSa.spGe, hSa.spHi, hSa.slot⟩,
      by rw [mem_writeU8_same, mem_writeU8_same],
      fun x hne => ⟨mem_writeU8_ne _ _ x v hne, mem_writeU8_ne _ _ x v hne⟩, rfl, rfl⟩
  have hSubSpSt : StackStep s2 s3a 40 := ⟨by change s2.stackSp.toNat - 40 ≤ (s2.stackSp - 40).toNat; omega,
    by change (s2.stackSp - 40).toNat ≤ s2.stackSp.toNat; omega⟩
  have hBp2 := badSlotPres_of_stackOnly (mktK := mktK) (s0 := s0) hf1 hf2 (hSfpCS.hi hSp1.2)
  have hBp03a : BadSlotPres mktK f1 f2 s0 s s3a := (hBp1.trans hBp2).trans (badSlotPres_of_stackOnly hf1 hf2 fun _ _ => rfl)
  rw [bind_ok_iff] at h; rcases h with ⟨_, s3b, hW0, h⟩
  obtain ⟨t3b, hW0T, hSim3b, hEq0, _, hSp3b, hTp3b⟩ := simW64Sub (by decide) hSim3a hW0
  rw [bind_ok_iff] at h; rcases h with ⟨_, s3c, hW24, h⟩
  obtain ⟨t3c, hW24T, hSim3c, hEq24, hOut24, hSp3c, hTp3c⟩ := simW64Sub (by decide) hSim3b hW24
  rw [bind_ok_iff] at h; rcases h with ⟨_, s3, hW32, h⟩
  obtain ⟨t3, hW32T, hSim3, hEq32, hOut32, hSp3, hTp3⟩ := simW64Sub (by decide) hSim3c hW32
  have hSp3Eq : s3.stackSp = s2.stackSp - 40 := hSp3.trans (hSp3c.trans hSp3b)
  have hTp3Eq : t3.stackSp = s2.stackSp - 40 := hTp3.trans (hTp3c.trans hTp3b)
  have hS3SubAgr : ∀ x, inSpan (s2.stackSp - 40) 40 x → ¬ inSpan (s2.stackSp - 40 + 8) 16 x → t3.mem x = s3.mem x := fun x hx hNot => by
    unfold inSpan at hx hNot
    have h40u : (40 : UInt64).toNat = 40 := rfl; have h16u : (16 : UInt64).toNat = 16 := rfl
    have h8u : (8 : UInt64).toNat = 8 := rfl
    rw [(hSubAdd (o := 8) (by decide)).1] at hNot
    rcases (show x.toNat < (s2.stackSp - 40).toNat + 8 ∨ (s2.stackSp - 40).toNat + 24 ≤ x.toNat by omega) with hLo | hHi
    · have o1 := hOut32 x (by rw [(hSubAdd (o := 32) (by decide)).1]; omega)
      have o2 := hOut24 x (by rw [(hSubAdd (o := 24) (by decide)).1]; omega)
      rw [o1.2, o2.2, o1.1, o2.1]; exact hEq0 x (by rw [u64_add_0]; exact hx.1) (by rw [u64_add_0]; exact hLo)
    · rcases (show x.toNat < (s2.stackSp - 40).toNat + 32 ∨ (s2.stackSp - 40).toNat + 32 ≤ x.toNat by omega) with hMid | hTop
      · have o1 := hOut32 x (by rw [(hSubAdd (o := 32) (by decide)).1]; omega)
        rw [o1.2, o1.1]; exact hEq24 x (by rw [(hSubAdd (o := 24) (by decide)).1]; exact hHi) (by rw [(hSubAdd (o := 24) (by decide)).1]; exact hMid)
      · exact hEq32 x (by rw [(hSubAdd (o := 32) (by decide)).1]; exact hTop) (by rw [(hSubAdd (o := 32) (by decide)).1]; omega)
  have hMp03 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s3.mem x = s.mem x := fun x hx => by
    have o32 := (hOut32 x (by rw [(hSubAdd (o := 32) (by decide)).1]; omega)).1
    have o24 := (hOut24 x (by rw [(hSubAdd (o := 24) (by decide)).1]; omega)).1
    have o0 : s3b.mem x = s3a.mem x := by
      rw [(storeU64_ok_iff ..).mp hW0]; exact mem_writeU64_outside_span _ _ x _ (hSubAdd (o := 0) (by decide)).2 (fun hi => by unfold inSpan at hi; rw [(hSubAdd (o := 0) (by decide)).1] at hi; omega)
    have e2 : s2.mem x = s1.mem x := hSfpCS.2.1 x (Nat.le_trans hSt1.2 hx)
    have e1 : s1.mem x = s.mem x := hSfpCB.2.1 x hx
    exact o32.trans (o24.trans (o0.trans (e2.trans e1)))
  have hBp03 : BadSlotPres mktK f1 f2 s0 s s3 := hBp03a.trans (badSlotPres_of_stackOnly hf1 hf2 fun x hx => by
    have o32 := (hOut32 x (by rw [(hSubAdd (o := 32) (by decide)).1]; omega)).1
    have o24 := (hOut24 x (by rw [(hSubAdd (o := 24) (by decide)).1]; omega)).1
    have o0 : s3b.mem x = s3a.mem x := by
      rw [(storeU64_ok_iff ..).mp hW0]; exact mem_writeU64_outside_span _ _ x _ (hSubAdd (o := 0) (by decide)).2 (fun hi => by unfold inSpan at hi; rw [(hSubAdd (o := 0) (by decide)).1] at hi; omega)
    exact o32.trans (o24.trans o0))
  have hMpPre : MetaPres dData mData f1 f2 s s3 := ⟨by rw [hSp3Eq]; omega, fun x hx _ => hMp03 x hx⟩
  have hSp3R : StackRoom s3 2176 := by unfold StackRoom at hSp2 ⊢; rw [hSp3Eq]; omega
  -- Helper for running each `storeU64 8; (optional storeU8 9); storeU64 16; tradeCore` sub-step
  have hS3Arg0 : s3.readU64 (s2.stackSp - 40 + 0) = s.readU64 (argsPtr + 0) := by
    have o32 : ∀ x, inSpan (s2.stackSp - 40 + 0) 8 x → s3.mem x = s3c.mem x := fun x hx =>
      (hOut32 x (by unfold inSpan at hx; rw [(hSubAdd (o := 0) (by decide)).1] at hx; rw [(hSubAdd (o := 32) (by decide)).1]; omega)).1
    have o24 : ∀ x, inSpan (s2.stackSp - 40 + 0) 8 x → s3c.mem x = s3b.mem x := fun x hx =>
      (hOut24 x (by unfold inSpan at hx; rw [(hSubAdd (o := 0) (by decide)).1] at hx; rw [(hSubAdd (o := 24) (by decide)).1]; omega)).1
    rw [readU64_eq_of_memEqRange (hSubAdd (o := 0) (by decide)).2 o32, readU64_eq_of_memEqRange (hSubAdd (o := 0) (by decide)).2 o24, (storeU64_ok_iff ..).mp hW0]
    exact SvmState.readU64_writeU64_same ..
  have hS3Arg32 : s3.readU64 (s2.stackSp - 40 + 32) = s.readU64 (argsPtr + 32) := by
    rw [(storeU64_ok_iff ..).mp hW32]; exact SvmState.readU64_writeU64_same ..
  have runSubTail : ∀ {nNeed : Nat} {fL fS : Ptr} (hfL' : PflPtrValid fL) (hfS' : PflPtrValid fS)
      (hFL' : fL = f1 ∨ fL = f2) (hFS' : fS = f1 ∨ fS = f2)
      {sc2 tc2 : SvmState} (hScLe : sc2.stackSp.toNat ≤ (s2.stackSp - 40).toNat)
      (hTcLe : tc2.stackSp.toNat ≤ (s2.stackSp - 40).toNat)
      (hSubAgr2 : ∀ x, inSpan (s2.stackSp - 40) 40 x → ¬ inSpan (s2.stackSp - 40 + 16) 8 x → tc2.mem x = sc2.mem x)
      (hScArg0 : sc2.readU64 (s2.stackSp - 40 + 0) = s.readU64 (argsPtr + 0))
      (hScArg32 : sc2.readU64 (s2.stackSp - 40 + 32) = s.readU64 (argsPtr + 32))
      (hNeedBd : tradeCoreStackNeed (sc2.readU8 (s2.stackSp - 40 + 8)) ≤ nNeed)
      (hSima : SimAgree (BadAddr mktK f1 f2 s0) s.stackSp sc2 tc2) (hSpa : StackRoom sc2 nNeed)
      (hBpa : BadSlotPres mktK f1 f2 s0 s0 sc2) (hMpa : MetaPres dData mData f1 f2 s sc2)
      (qtyV : UInt64) {sb : SvmState}
      (hRun : (do storeU64 (s2.stackSp - 40) 16 qtyV; Program.tradeCore dData mData fL fS (s2.stackSp - 40)) sc2 = .ok () sb),
      ∃ tb, (do storeU64 (s2.stackSp - 40) 16 qtyV; Program.tradeCore dData mData fL fS (s2.stackSp - 40)) tc2 = .ok () tb ∧
        SimAgree (BadAddr mktK f1 f2 s0) s.stackSp sb tb ∧ StackStep sc2 sb nNeed ∧
        BadSlotPres mktK f1 f2 s0 sc2 sb ∧ MetaPres dData mData f1 f2 s sb ∧
        sb.stackSp.toNat ≤ (s2.stackSp - 40).toNat ∧ tb.stackSp.toNat ≤ (s2.stackSp - 40).toNat ∧
        (∀ x, inSpan (s2.stackSp - 40) 40 x → ¬ inSpan (s2.stackSp - 40 + 8) 16 x → tb.mem x = sb.mem x) ∧
        sb.readU64 (s2.stackSp - 40 + 0) = s.readU64 (argsPtr + 0) ∧
        sb.readU64 (s2.stackSp - 40 + 32) = s.readU64 (argsPtr + 32) := by
    intro nNeed fL fS hfL' hfS' hFL' hFS' sc2 tc2 hScLe hTcLe hSubAgr2 hScArg0 hScArg32 hNeedBd hSima hSpa hBpa hMpa qtyV sb hRun
    rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, sc3, w3, hTC⟩
    obtain ⟨tc3, w3T, hSimc3, hEq16, hOut16, hSpc3, hTpc3⟩ := simW64Sub (by decide) hSima w3
    have hSubFull : ∀ x, inSpan (s2.stackSp - 40) 40 x → tc3.mem x = sc3.mem x := fun x hx => by
      by_cases hin16 : inSpan (s2.stackSp - 40 + 16) 8 x
      · exact hEq16 x hin16.1 (by have := hin16.2; have : (8 : UInt64).toNat = 8 := rfl; omega)
      · have hout := hOut16 x (by unfold inSpan at hin16; rw [(hSubAdd (o := 16) (by decide)).1] at hin16 ⊢; have : (8 : UInt64).toNat = 8 := rfl; omega)
        rw [hout.2, hout.1]; exact hSubAgr2 x hx hin16
    have hSc3Out16 : ∀ {o : UInt64}, (o = 0 ∨ o = 8 ∨ o = 32) → ∀ x, inSpan (s2.stackSp - 40 + o) 8 x → sc3.mem x = sc2.mem x := fun {o} ho x hx =>
      (hOut16 x (by
        unfold inSpan at hx; rcases ho with rfl | rfl | rfl <;>
        · rw [(hSubAdd (o := _) (by decide)).1] at hx; rw [(hSubAdd (o := 16) (by decide)).1]; have : (8 : UInt64).toNat = 8 := rfl; omega)).1
    have hSc3Arg0 : sc3.readU64 (s2.stackSp - 40 + 0) = s.readU64 (argsPtr + 0) :=
      (readU64_eq_of_memEqRange (hSubAdd (o := 0) (by decide)).2 (hSc3Out16 (Or.inl rfl))).trans hScArg0
    have hSc3Arg32 : sc3.readU64 (s2.stackSp - 40 + 32) = s.readU64 (argsPtr + 32) :=
      (readU64_eq_of_memEqRange (hSubAdd (o := 32) (by decide)).2 (hSc3Out16 (Or.inr (Or.inr rfl)))).trans hScArg32
    have hModeRd3 : sc3.readU8 (s2.stackSp - 40 + 8) = sc2.readU8 (s2.stackSp - 40 + 8) :=
      (hSc3Out16 (Or.inr (Or.inl rfl)) _ ⟨Nat.le_refl _, by rw [(hSubAdd (o := 8) (by decide)).1]; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
    have hNeedLe : tradeCoreStackNeed (sc3.readU8 (s2.stackSp - 40 + 8)) ≤ nNeed := by rw [hModeRd3]; exact hNeedBd
    have hSpc3' : StackRoom sc3 nNeed := by unfold StackRoom at hSpa ⊢; rw [hSpc3]; exact hSpa
    have hSc3Le : sc3.stackSp.toNat ≤ (s2.stackSp - 40).toNat := by rw [hSpc3]; exact hScLe
    have hTc3Le : tc3.stackSp.toNat ≤ (s2.stackSp - 40).toNat := by rw [hTpc3]; exact hTcLe
    have hBp3 : BadSlotPres mktK f1 f2 s0 sc2 sc3 := badSlotPres_of_stackOnly hf1 hf2 fun x hx =>
      (hOut16 x (by rw [(hSubAdd (o := 16) (by decide)).1]; omega)).1
    have hMp3 : MetaPres dData mData f1 f2 s sc3 :=
      ⟨Nat.le_trans hSc3Le (by omega), fun x hx hND =>
        (hOut16 x (by rw [(hSubAdd (o := 16) (by decide)).1]; omega)).1.trans (hMpa.2 x hx hND)⟩
    have hFresh3 : sc3.readU64 (s2.stackSp - 40 + 32) ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 sc3 (sc3.readU64 (s2.stackSp - 40 + 32)) := fun hNz => by
      rw [hSc3Arg32] at hNz ⊢; exact freshCtxSafe_of_metaPres hFHi hMp3 (hFresh hNz)
    have hMKVal3 : readPubkey sc3 (sc3.readU64 (s2.stackSp - 40 + 0)) = mktK := by
      rw [hSc3Arg0]
      exact (readPubkey_eq_of_memEqRange hMK2 fun x hx =>
        hMp3.2 x (Nat.le_trans hSLeMK hx.1) (hMKND x hx)).trans hMKVal
    obtain ⟨tb, hTCT, hSimb, hStB, hBpB, hMpB⟩ := sim_tradeCore hd hm hfL' hfS' hf1 hf2 h12 hd1 hd2 hm1 hm2 hFL' hFS'
      hSLeD hSLeM hSLe1 hSLe2 hFHi hSLeHi hSubLeHi hSubFull (by rw [hSc3Arg0]; exact hSLeMK) (by rw [hSc3Arg0]; exact hMK2)
      (by rw [hSc3Arg0]; exact hMKND) hMKVal3 (hBpa.trans hBp3) hFresh3 hSimc3 (hSpc3'.mono hNeedLe) hTC
    have hCfS := cf_tradeCore hd hm hfL' hfS' (hSpc3'.mono hNeedLe) hTC
    have hTcSp : StackRoom tc3 (tradeCoreStackNeed (tc3.readU8 (s2.stackSp - 40 + 8))) := by
      have hMdEq : tc3.readU8 (s2.stackSp - 40 + 8) = sc3.readU8 (s2.stackSp - 40 + 8) :=
        hSubFull _ ⟨by rw [(hSubAdd (o := 8) (by decide)).1]; omega, by rw [(hSubAdd (o := 8) (by decide)).1]; have : (40 : UInt64).toNat = 40 := rfl; omega⟩
      rw [hMdEq]; exact hSimc3.room hSLeHi (hSpc3'.mono hNeedLe)
    have hCfT := cf_tradeCore hd hm hfL' hfS' hTcSp hTCT
    have hPresS : ∀ x, inSpan (s2.stackSp - 40) 40 x → sb.mem x = sc3.mem x := fun x hx =>
      hCfS.2 x (Nat.le_trans hSc3Le hx.1) (by have := hx.2; have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hPresT : ∀ x, inSpan (s2.stackSp - 40) 40 x → tb.mem x = tc3.mem x := fun x hx =>
      hCfT.2 x (Nat.le_trans hTc3Le hx.1) (by have := hx.2; have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hSubO : ∀ {o : UInt64}, o.toNat + 8 ≤ 40 → ∀ x, inSpan (s2.stackSp - 40 + o) 8 x → inSpan (s2.stackSp - 40) 40 x := fun {o} ho x hx => by
      unfold inSpan at hx ⊢
      rw [(hSubAdd ho).1] at hx
      have : (8 : UInt64).toNat = 8 := rfl; have : (40 : UInt64).toNat = 40 := rfl
      omega
    refine ⟨tb, bind_ok_mpr w3T hTCT, hSimb, stackStep_mono ((stackStep_of_spEq hSpc3).trans hStB) (by omega),
      hBp3.trans hBpB, hMp3.trans hMpB, Nat.le_trans hCfS.1.2 hSc3Le, Nat.le_trans hCfT.1.2 hTc3Le,
      fun x hx _ => (hPresT x hx).trans ((hSubFull x hx).trans (hPresS x hx).symm),
      (readU64_eq_of_memEqRange (hSubAdd (o := 0) (by decide)).2 fun x hx => hPresS x (hSubO (by decide) x hx)).trans hSc3Arg0,
      (readU64_eq_of_memEqRange (hSubAdd (o := 32) (by decide)).2 fun x hx => hPresS x (hSubO (by decide) x hx)).trans hSc3Arg32⟩
  have runSubNoAw : ∀ {nNeed : Nat} {fL fS : Ptr} (hfL' : PflPtrValid fL) (hfS' : PflPtrValid fS)
      (hFL' : fL = f1 ∨ fL = f2) (hFS' : fS = f1 ∨ fS = f2)
      {sa ta : SvmState} (hSaLe : sa.stackSp.toNat ≤ (s2.stackSp - 40).toNat)
      (hTaLe : ta.stackSp.toNat ≤ (s2.stackSp - 40).toNat)
      (hSubAgr : ∀ x, inSpan (s2.stackSp - 40) 40 x → ¬ inSpan (s2.stackSp - 40 + 8) 16 x → ta.mem x = sa.mem x)
      (hSaArg0 : sa.readU64 (s2.stackSp - 40 + 0) = s.readU64 (argsPtr + 0))
      (hSaArg32 : sa.readU64 (s2.stackSp - 40 + 32) = s.readU64 (argsPtr + 32))
      (hSima : SimAgree (BadAddr mktK f1 f2 s0) s.stackSp sa ta) (hSpa : StackRoom sa nNeed)
      (hBpa : BadSlotPres mktK f1 f2 s0 s0 sa) (hMpa : MetaPres dData mData f1 f2 s sa)
      (modeB : UInt8) (hNeedMB : tradeCoreStackNeed modeB ≤ nNeed) (qtyV : UInt64) {sb : SvmState}
      (hRun : (do storeU64 (s2.stackSp - 40) 8 modeB.toUInt64; storeU64 (s2.stackSp - 40) 16 qtyV
                  Program.tradeCore dData mData fL fS (s2.stackSp - 40)) sa = .ok () sb),
      ∃ tb, (do storeU64 (s2.stackSp - 40) 8 modeB.toUInt64; storeU64 (s2.stackSp - 40) 16 qtyV
                Program.tradeCore dData mData fL fS (s2.stackSp - 40)) ta = .ok () tb ∧
        SimAgree (BadAddr mktK f1 f2 s0) s.stackSp sb tb ∧ StackStep sa sb nNeed ∧
        BadSlotPres mktK f1 f2 s0 sa sb ∧ MetaPres dData mData f1 f2 s sb ∧
        sb.stackSp.toNat ≤ (s2.stackSp - 40).toNat ∧ tb.stackSp.toNat ≤ (s2.stackSp - 40).toNat ∧
        (∀ x, inSpan (s2.stackSp - 40) 40 x → ¬ inSpan (s2.stackSp - 40 + 8) 16 x → tb.mem x = sb.mem x) ∧
        sb.readU64 (s2.stackSp - 40 + 0) = s.readU64 (argsPtr + 0) ∧
        sb.readU64 (s2.stackSp - 40 + 32) = s.readU64 (argsPtr + 32) := by
    intro nNeed fL fS hfL' hfS' hFL' hFS' sa ta hSaLe hTaLe hSubAgr hSaArg0 hSaArg32 hSima hSpa hBpa hMpa modeB hNeedMB qtyV sb hRun
    rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, sc2, w1, hRun⟩
    obtain ⟨tc2, w1T, hSimc2, hEq8, hOut8, hSpc2, hTpc2⟩ := simW64Sub (by decide) hSima w1
    have hSubAgr2 : ∀ x, inSpan (s2.stackSp - 40) 40 x → ¬ inSpan (s2.stackSp - 40 + 16) 8 x → tc2.mem x = sc2.mem x := fun x hx hNot16 => by
      by_cases hIn8 : inSpan (s2.stackSp - 40 + 8) 8 x
      · exact hEq8 x hIn8.1 (by have := hIn8.2; have : (8 : UInt64).toNat = 8 := rfl; omega)
      · have hNot : ¬ inSpan (s2.stackSp - 40 + 8) 16 x := fun hi => by
          unfold inSpan at hi hIn8 hNot16
          rw [(hSubAdd (o := 8) (by decide)).1] at hi hIn8
          rw [(hSubAdd (o := 16) (by decide)).1] at hNot16
          have : (8 : UInt64).toNat = 8 := rfl; have : (16 : UInt64).toNat = 16 := rfl; omega
        have ho := hOut8 x (by unfold inSpan at hIn8; rw [(hSubAdd (o := 8) (by decide)).1] at hIn8 ⊢; have : (8 : UInt64).toNat = 8 := rfl; omega)
        rw [ho.2, ho.1]; exact hSubAgr x hx hNot
    have hScOut8 : ∀ {o : UInt64}, (o = 0 ∨ o = 32) → ∀ x, inSpan (s2.stackSp - 40 + o) 8 x → sc2.mem x = sa.mem x := fun {o} ho x hx =>
      (hOut8 x (by unfold inSpan at hx; rcases ho with rfl | rfl <;> · rw [(hSubAdd (o := _) (by decide)).1] at hx; rw [(hSubAdd (o := 8) (by decide)).1]; have : (8 : UInt64).toNat = 8 := rfl; omega)).1
    have hScArg0 := (readU64_eq_of_memEqRange (hSubAdd (o := 0) (by decide)).2 (hScOut8 (Or.inl rfl))).trans hSaArg0
    have hScArg32 := (readU64_eq_of_memEqRange (hSubAdd (o := 32) (by decide)).2 (hScOut8 (Or.inr rfl))).trans hSaArg32
    have hNeedSc2 : tradeCoreStackNeed (sc2.readU8 (s2.stackSp - 40 + 8)) ≤ nNeed := by
      have hRd8 : sc2.readU8 (s2.stackSp - 40 + 8) = modeB := by
        rw [(storeU64_ok_iff ..).mp w1]; change (sa.writeU64 (s2.stackSp - 40 + 8) modeB.toUInt64).readU8 (s2.stackSp - 40 + 8) = modeB
        rw [readU8_writeU64_same_b _ _ _ (hSubAdd (o := 8) (by decide)).2]
        apply UInt8.toNat_inj.mp; change (modeB.toNat % 2 ^ 8) = modeB.toNat; exact Nat.mod_eq_of_lt modeB.toNat_lt
      rw [hRd8]; exact hNeedMB
    have hBp2 : BadSlotPres mktK f1 f2 s0 sa sc2 := badSlotPres_of_stackOnly hf1 hf2 fun x hx =>
      (hOut8 x (by rw [(hSubAdd (o := 8) (by decide)).1]; omega)).1
    have hMp2 : MetaPres dData mData f1 f2 s sc2 :=
      ⟨Nat.le_trans (by rw [hSpc2]; exact hSaLe) (by omega), fun x hx hND =>
        (hOut8 x (by rw [(hSubAdd (o := 8) (by decide)).1]; omega)).1.trans (hMpa.2 x hx hND)⟩
    obtain ⟨tb, hTailT, hSimb, hStB, hBpB, hMpB, hSbLe, hTbLe, hSubB, hSb0, hSb32⟩ := runSubTail hfL' hfS' hFL' hFS'
      (by rw [hSpc2]; exact hSaLe) (by rw [hTpc2]; exact hTaLe) hSubAgr2 hScArg0 hScArg32 hNeedSc2 hSimc2
      (by unfold StackRoom at hSpa ⊢; rw [hSpc2]; exact hSpa) (hBpa.trans hBp2) hMp2 qtyV hRun
    exact ⟨tb, bind_ok_mpr w1T hTailT, hSimb, stackStep_mono ((stackStep_of_spEq hSpc2).trans hStB) (by omega),
      hBp2.trans hBpB, hMpB, hSbLe, hTbLe, hSubB, hSb0, hSb32⟩
  have hPhase3 : ∀ (rem2 : UInt64) {st tt : SvmState},
      st.stackSp.toNat ≤ (s2.stackSp - 40).toNat → tt.stackSp.toNat ≤ (s2.stackSp - 40).toNat →
      (∀ x, inSpan (s2.stackSp - 40) 40 x → ¬ inSpan (s2.stackSp - 40 + 8) 16 x → tt.mem x = st.mem x) →
      st.readU64 (s2.stackSp - 40 + 0) = s.readU64 (argsPtr + 0) →
      st.readU64 (s2.stackSp - 40 + 32) = s.readU64 (argsPtr + 32) →
      SimAgree (BadAddr mktK f1 f2 s0) s.stackSp st tt → StackRoom st 736 →
      BadSlotPres mktK f1 f2 s0 s0 st → MetaPres dData mData f1 f2 s st →
      (if rem2 > 0 then do
        storeU64 (s2.stackSp - 40) 8 0; storeU64 (s2.stackSp - 40) 16 rem2
        Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40) else pure ()) st = .ok () s' →
      ∃ t', (if rem2 > 0 then do
        storeU64 (s2.stackSp - 40) 8 0; storeU64 (s2.stackSp - 40) 16 rem2
        Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40) else pure ()) tt = .ok () t' ∧
        SimAgree (BadAddr mktK f1 f2 s0) s.stackSp s' t' ∧ StackStep st s' 736 ∧ BadSlotPres mktK f1 f2 s0 st s' := by
    intro rem2 st tt hStLe hTtLe hSubAgr h0 h32 hSimSt hSpSt hBpSt hMpSt hStep
    by_cases hPos : rem2 > 0
    · simp only [hPos, ↓reduceIte] at hStep ⊢
      obtain ⟨t', hT, hSim', hSt', hBp', _⟩ := runSubNoAw hfB hfS hFB hFS hStLe hTtLe hSubAgr h0 h32 hSimSt hSpSt hBpSt hMpSt 0 (by decide) rem2 hStep
      exact ⟨t', hT, hSim', hSt', hBp'⟩
    · simp only [hPos, ↓reduceIte] at hStep ⊢; rw [pure_ok_iff] at hStep; rcases hStep with ⟨_, rfl⟩
      exact ⟨tt, rfl, hSimSt, StackStep.refl _ 736, BadSlotPres.refl⟩
  have hPhase2 : ∀ (rem1 : UInt64) {st tt : SvmState},
      st.stackSp.toNat ≤ (s2.stackSp - 40).toNat → tt.stackSp.toNat ≤ (s2.stackSp - 40).toNat →
      (∀ x, inSpan (s2.stackSp - 40) 40 x → ¬ inSpan (s2.stackSp - 40 + 8) 16 x → tt.mem x = st.mem x) →
      st.readU64 (s2.stackSp - 40 + 0) = s.readU64 (argsPtr + 0) →
      st.readU64 (s2.stackSp - 40 + 32) = s.readU64 (argsPtr + 32) →
      SimAgree (BadAddr mktK f1 f2 s0) s.stackSp st tt → StackRoom st 1456 →
      BadSlotPres mktK f1 f2 s0 s0 st → MetaPres dData mData f1 f2 s st →
      (do
        let mut rem2 := rem1
        if rem1 > 0 then
          let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
          let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
          if remS > 0 then
            let cHo := if rem1 < remS then rem1 else remS
            storeU64 (s2.stackSp - 40) 8 2
            storeU64 (s2.stackSp - 40) 16 cHo
            Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40)
            rem2 := rem1 - cHo
          else if remB > 0 then
            let cHo := if rem1 < remB then rem1 else remB
            storeU64 (s2.stackSp - 40) 8 3
            storeU64 (s2.stackSp - 40) 16 cHo
            Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
            rem2 := rem1 - cHo
        if rem2 > 0 then
          storeU64 (s2.stackSp - 40) 8 0
          storeU64 (s2.stackSp - 40) 16 rem2
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)) st = .ok () s' →
      ∃ t', (do
        let mut rem2 := rem1
        if rem1 > 0 then
          let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
          let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
          if remS > 0 then
            let cHo := if rem1 < remS then rem1 else remS
            storeU64 (s2.stackSp - 40) 8 2
            storeU64 (s2.stackSp - 40) 16 cHo
            Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40)
            rem2 := rem1 - cHo
          else if remB > 0 then
            let cHo := if rem1 < remB then rem1 else remB
            storeU64 (s2.stackSp - 40) 8 3
            storeU64 (s2.stackSp - 40) 16 cHo
            Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
            rem2 := rem1 - cHo
        if rem2 > 0 then
          storeU64 (s2.stackSp - 40) 8 0
          storeU64 (s2.stackSp - 40) 16 rem2
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)) tt = .ok () t' ∧
        SimAgree (BadAddr mktK f1 f2 s0) s.stackSp s' t' ∧ StackStep st s' 1456 ∧ BadSlotPres mktK f1 f2 s0 st s' := by
    intro rem1 st tt hStLe hTtLe hSubAgr h0 h32 hSimSt hSpSt hBpSt hMpSt hStep
    by_cases hPos1 : rem1 > 0
    · simp only [hPos1, ↓reduceIte] at hStep ⊢
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨remS, sa, hRS, hStep⟩
      obtain ⟨ta, hRST, hSima, hSta, _⟩ := sim_legCloseCapU64 hm hfS hf1 hf2 h12 hm1 hm2 hFS hSLeM hSLeS hBadHiS
        (Or.inl rfl) (badSlotPres_to_hBadStill hfS hFS hBpSt) hSimSt (hSpSt.mono (by omega)) hRS
      have hCfaS := sfp_legCloseCapU64 (hSpSt.mono (by omega)) hRS
      have hSpa : StackRoom sa 1448 := hSta.room_after (need := 1448) hSpSt
      have hCfaT := sfp_legCloseCapU64 ((hSimSt.room hSLeHi hSpSt).mono (by omega)) hRST
      have hPresA : ∀ x, inSpan (s2.stackSp - 40) 40 x → sa.mem x = st.mem x ∧ ta.mem x = tt.mem x := fun x hx =>
        ⟨hCfaS.2.1 x (Nat.le_trans hStLe hx.1), hCfaT.2.1 x (Nat.le_trans hTtLe hx.1)⟩
      have hBpA := badSlotPres_of_stackOnly (mktK := mktK) (s0 := s0) hf1 hf2 (hCfaS.hi hSpSt.2)
      have hMpA : MetaPres dData mData f1 f2 s sa :=
        ⟨Nat.le_trans hSta.2 hMpSt.1, fun x hx hND => (hCfaS.2.1 x (Nat.le_trans hMpSt.1 hx)).trans (hMpSt.2 x hx hND)⟩
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨remB, sb, hRB, hStep⟩
      obtain ⟨tb, hRBT, hSimb, hStb, _⟩ := sim_legCloseCapU64 hm hfB hf1 hf2 h12 hm1 hm2 hFB hSLeM hSLeB hBadHiS
        (Or.inr rfl) (badSlotPres_to_hBadStill hfB hFB (hBpSt.trans hBpA)) hSima (hSpa.mono (by omega)) hRB
      have hCfbS := sfp_legCloseCapU64 (hSpa.mono (by omega)) hRB
      have hSpb : StackRoom sb 1440 := hStb.room_after (need := 1440) hSpa
      have hCfbT := sfp_legCloseCapU64 ((hSima.room hSLeHi hSpa).mono (by omega)) hRBT
      have hPresB : ∀ x, inSpan (s2.stackSp - 40) 40 x → sb.mem x = st.mem x ∧ tb.mem x = tt.mem x := fun x hx =>
        ⟨(hCfbS.2.1 x (Nat.le_trans (Nat.le_trans hCfaS.1.2 hStLe) hx.1)).trans (hPresA x hx).1,
         (hCfbT.2.1 x (Nat.le_trans (Nat.le_trans hCfaT.1.2 hTtLe) hx.1)).trans (hPresA x hx).2⟩
      have hSubO : ∀ {o : UInt64}, o.toNat + 8 ≤ 40 → ∀ x, inSpan (s2.stackSp - 40 + o) 8 x → inSpan (s2.stackSp - 40) 40 x := fun {o} ho x hx => by
        unfold inSpan at hx ⊢; rw [(hSubAdd ho).1] at hx
        have : (8 : UInt64).toNat = 8 := rfl; have : (40 : UInt64).toNat = 40 := rfl; omega
      have hSb0 := (readU64_eq_of_memEqRange (hSubAdd (o := 0) (by decide)).2 fun x hx => (hPresB x (hSubO (by decide) x hx)).1).trans h0
      have hSb32 := (readU64_eq_of_memEqRange (hSubAdd (o := 32) (by decide)).2 fun x hx => (hPresB x (hSubO (by decide) x hx)).1).trans h32
      have hSubAgrB : ∀ x, inSpan (s2.stackSp - 40) 40 x → ¬ inSpan (s2.stackSp - 40 + 8) 16 x → tb.mem x = sb.mem x := fun x hx hN => by
        rw [(hPresB x hx).2, (hPresB x hx).1]; exact hSubAgr x hx hN
      have hBpB := badSlotPres_of_stackOnly (mktK := mktK) (s0 := s0) hf1 hf2 (hCfbS.hi hSpa.2)
      have hSbLe : sb.stackSp.toNat ≤ (s2.stackSp - 40).toNat := Nat.le_trans hCfbS.1.2 (Nat.le_trans hCfaS.1.2 hStLe)
      have hTbLe : tb.stackSp.toNat ≤ (s2.stackSp - 40).toNat := Nat.le_trans hCfbT.1.2 (Nat.le_trans hCfaT.1.2 hTtLe)
      have hSt0b : StackStep st sb 16 := stackStep_mono (hSta.trans hStb) (by omega)
      have hBp0b : BadSlotPres mktK f1 f2 s0 st sb := hBpA.trans hBpB
      have hMp0b : MetaPres dData mData f1 f2 s sb :=
        ⟨Nat.le_trans hStb.2 hMpA.1, fun x hx hND => (hCfbS.2.1 x (Nat.le_trans hSta.2 (Nat.le_trans hMpSt.1 hx))).trans (hMpA.2 x hx hND)⟩
      by_cases hS : remS > 0
      · simp only [hS, ↓reduceIte] at hStep ⊢
        rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s1', w1, hStep⟩
        rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s2', w2, hStep⟩
        rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sc, hTC, hTail⟩
        have hRun : (do
            storeU64 (s2.stackSp - 40) 8 (2 : UInt8).toUInt64
            storeU64 (s2.stackSp - 40) 16 (if rem1 < remS then rem1 else remS)
            Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40)) sb = .ok () sc :=
          bind_ok_mpr w1 (bind_ok_mpr w2 hTC)
        obtain ⟨tc, hTcT, hSimc, hStc, hBpc, hMpc, hScLe, hTcLe, hSubAgrC, hSc0, hSc32⟩ := runSubNoAw (nNeed := 704) hfS hfB hFS hFB
          hSbLe hTbLe hSubAgrB hSb0 hSb32 hSimb (hSpb.mono (by omega)) (hBpSt.trans hBp0b) hMp0b 2 (by decide) _ hRun
        obtain ⟨t', hTailT, hSim', hSt3', hBp3'⟩ := hPhase3 _ hScLe hTcLe hSubAgrC hSc0 hSc32 hSimc
          (hStc.room_after (need := 736) (hSpb.mono (by omega))) (hBpSt.trans (hBp0b.trans hBpc)) hMpc hTail
        rw [bind_ok_iff] at hTcT; rcases hTcT with ⟨_, tc1, hw1T, hTcT⟩
        rw [bind_ok_iff] at hTcT; rcases hTcT with ⟨_, tc2, hw2T, hTcT⟩
        exact ⟨t', bind_ok_mpr hRST (bind_ok_mpr hRBT (by simp only [hS, ↓reduceIte]; exact bind_ok_mpr hw1T (bind_ok_mpr hw2T (bind_ok_mpr hTcT hTailT)))),
          hSim', stackStep_mono (hSt0b.trans (hStc.trans hSt3')) (by omega), hBp0b.trans (hBpc.trans hBp3')⟩
      · simp only [hS, ↓reduceIte] at hStep ⊢
        by_cases hB : remB > 0
        · simp only [hB, ↓reduceIte] at hStep ⊢
          rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s1', w1, hStep⟩
          rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s2', w2, hStep⟩
          rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sc, hTC, hTail⟩
          have hRun : (do
              storeU64 (s2.stackSp - 40) 8 (3 : UInt8).toUInt64
              storeU64 (s2.stackSp - 40) 16 (if rem1 < remB then rem1 else remB)
              Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)) sb = .ok () sc :=
            bind_ok_mpr w1 (bind_ok_mpr w2 hTC)
          obtain ⟨tc, hTcT, hSimc, hStc, hBpc, hMpc, hScLe, hTcLe, hSubAgrC, hSc0, hSc32⟩ := runSubNoAw (nNeed := 704) hfB hfS hFB hFS
            hSbLe hTbLe hSubAgrB hSb0 hSb32 hSimb (hSpb.mono (by omega)) (hBpSt.trans hBp0b) hMp0b 3 (by decide) _ hRun
          obtain ⟨t', hTailT, hSim', hSt3', hBp3'⟩ := hPhase3 _ hScLe hTcLe hSubAgrC hSc0 hSc32 hSimc
            (hStc.room_after (need := 736) (hSpb.mono (by omega))) (hBpSt.trans (hBp0b.trans hBpc)) hMpc hTail
          rw [bind_ok_iff] at hTcT; rcases hTcT with ⟨_, tc1, hw1T, hTcT⟩
          rw [bind_ok_iff] at hTcT; rcases hTcT with ⟨_, tc2, hw2T, hTcT⟩
          exact ⟨t', bind_ok_mpr hRST (bind_ok_mpr hRBT (by simp only [hS, hB, ↓reduceIte]; exact bind_ok_mpr hw1T (bind_ok_mpr hw2T (bind_ok_mpr hTcT hTailT)))),
            hSim', stackStep_mono (hSt0b.trans (hStc.trans hSt3')) (by omega), hBp0b.trans (hBpc.trans hBp3')⟩
        · simp only [hB, ↓reduceIte] at hStep ⊢
          have hp3 := hPhase3 rem1 hSbLe hTbLe hSubAgrB hSb0 hSb32 hSimb
            (hSpb.mono (by omega)) (hBpSt.trans hBp0b) hMp0b
          simp only [hPos1, ↓reduceIte] at hp3
          obtain ⟨t', hTailT, hSim', hSt3', hBp3'⟩ := hp3 hStep
          exact ⟨t', bind_ok_mpr hRST (bind_ok_mpr hRBT (by simp only [hS, hB, ↓reduceIte]; exact hTailT)),
            hSim', stackStep_mono (hSt0b.trans hSt3') (by omega), hBp0b.trans hBp3'⟩
    · simp only [hPos1, ↓reduceIte] at hStep ⊢
      have hp3 := hPhase3 rem1 hStLe hTtLe hSubAgr h0 h32 hSimSt
        (hSpSt.mono (by omega)) hBpSt hMpSt
      simp only [hPos1, ↓reduceIte] at hp3
      obtain ⟨t', hTailT, hSim', hSt3', hBp3'⟩ := hp3 hStep
      exact ⟨t', hTailT, hSim', stackStep_mono hSt3' (by omega), hBp3'⟩
  have hMainPair : ∃ t', (do
        let minCS := if closeB < closeS then closeB else closeS
        let cBoth := if s.readU64 (argsPtr + 16) < minCS then s.readU64 (argsPtr + 16) else minCS
        if cBoth > 0 then
          storeU64 (s2.stackSp - 40) 8 1
          storeU8 (s2.stackSp - 40) 9 (s.readU8 (argsPtr + 9))
          storeU64 (s2.stackSp - 40) 16 cBoth
          Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40)
        let rem1 := s.readU64 (argsPtr + 16) - cBoth
        let mut rem2 := rem1
        if rem1 > 0 then
          let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
          let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
          if remS > 0 then
            let cHo := if rem1 < remS then rem1 else remS
            storeU64 (s2.stackSp - 40) 8 2
            storeU64 (s2.stackSp - 40) 16 cHo
            Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40)
            rem2 := rem1 - cHo
          else if remB > 0 then
            let cHo := if rem1 < remB then rem1 else remB
            storeU64 (s2.stackSp - 40) 8 3
            storeU64 (s2.stackSp - 40) 16 cHo
            Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
            rem2 := rem1 - cHo
        if rem2 > 0 then
          storeU64 (s2.stackSp - 40) 8 0
          storeU64 (s2.stackSp - 40) 16 rem2
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)) t3 = .ok () t' ∧
      SimAgree (BadAddr mktK f1 f2 s0) s.stackSp s' t' ∧ StackStep s3 s' 2176 ∧ BadSlotPres mktK f1 f2 s0 s3 s' := by
    let minCS := if closeB < closeS then closeB else closeS
    let cBoth := if s.readU64 (argsPtr + 16) < minCS then s.readU64 (argsPtr + 16) else minCS
    by_cases hBPos : cBoth > 0
    · rw [ite_eq_left_of_eq_true (h := eq_true hBPos)] at ⊢
      have hBPos' : cBoth > 0 := hBPos
      dsimp only [cBoth, minCS] at hBPos'
      rw [ite_eq_left_of_eq_true (h := eq_true hBPos')] at h
      rw [bind_ok_iff] at h; rcases h with ⟨_, sc1, w1, h⟩
      obtain ⟨tc1, w1T, hSimc1, hEq8, hOut8, hSpc1, hTpc1⟩ := simW64Sub (by decide) hSim3 w1
      rw [bind_ok_iff] at h; rcases h with ⟨_, sc2, w2, h⟩
      obtain ⟨tc2, w2T, hSimc2, hEq9, hOut9, hSpc2, hTpc2⟩ := simW8Sub (by decide) hSimc1 w2
      rw [bind_ok_iff] at h; rcases h with ⟨_, sc3, w3, h⟩
      rw [bind_ok_iff] at h; rcases h with ⟨_, s4, hTC1, hTail2⟩
      have hSubAgr2 : ∀ x, inSpan (s2.stackSp - 40) 40 x → ¬ inSpan (s2.stackSp - 40 + 16) 8 x → tc2.mem x = sc2.mem x := fun x hx hNot16 => by
        by_cases hx9 : x = s2.stackSp - 40 + 9
        · subst hx9; exact hEq9
        · rw [(hOut9 x hx9).2, (hOut9 x hx9).1]
          by_cases hIn8 : inSpan (s2.stackSp - 40 + 8) 8 x
          · exact hEq8 x hIn8.1 (by have := hIn8.2; have : (8 : UInt64).toNat = 8 := rfl; omega)
          · have hNot : ¬ inSpan (s2.stackSp - 40 + 8) 16 x := fun hi => by
              unfold inSpan at hi hIn8 hNot16
              rw [(hSubAdd (o := 8) (by decide)).1] at hi hIn8
              rw [(hSubAdd (o := 16) (by decide)).1] at hNot16
              have : (8 : UInt64).toNat = 8 := rfl; have : (16 : UInt64).toNat = 16 := rfl; omega
            have ho := hOut8 x (by unfold inSpan at hIn8; rw [(hSubAdd (o := 8) (by decide)).1] at hIn8 ⊢; have : (8 : UInt64).toNat = 8 := rfl; omega)
            rw [ho.2, ho.1]; exact hS3SubAgr x hx hNot
      have hScOut89 : ∀ {o : UInt64}, (o = 0 ∨ o = 32) → ∀ x, inSpan (s2.stackSp - 40 + o) 8 x → sc2.mem x = s3.mem x := fun {o} ho x hx => by
        have hx9 : x ≠ s2.stackSp - 40 + 9 := fun he => by
          subst he; unfold inSpan at hx; rcases ho with rfl | rfl <;> · rw [(hSubAdd (o := _) (by decide)).1, (hSubAdd (o := 9) (by decide)).1] at hx; omega
        rw [(hOut9 x hx9).1]
        exact (hOut8 x (by unfold inSpan at hx; rcases ho with rfl | rfl <;> · rw [(hSubAdd (o := _) (by decide)).1] at hx; rw [(hSubAdd (o := 8) (by decide)).1]; have : (8 : UInt64).toNat = 8 := rfl; omega)).1
      have hSc2Arg0 := (readU64_eq_of_memEqRange (hSubAdd (o := 0) (by decide)).2 (hScOut89 (Or.inl rfl))).trans hS3Arg0
      have hSc2Arg32 := (readU64_eq_of_memEqRange (hSubAdd (o := 32) (by decide)).2 (hScOut89 (Or.inr rfl))).trans hS3Arg32
      have hNeed1Sc2 : tradeCoreStackNeed (sc2.readU8 (s2.stackSp - 40 + 8)) ≤ 704 := by
        have hx9 : s2.stackSp - 40 + 8 ≠ s2.stackSp - 40 + 9 := fun he => by
          have := congrArg UInt64.toNat he; rw [(hSubAdd (o := 8) (by decide)).1, (hSubAdd (o := 9) (by decide)).1] at this; omega
        have hM1 : sc2.readU8 (s2.stackSp - 40 + 8) = 1 := by
          change sc2.mem (s2.stackSp - 40 + 8) = 1
          rw [(hOut9 _ hx9).1, (storeU64_ok_iff ..).mp w1]
          change (s3.writeU64 (s2.stackSp - 40 + 8) 1).readU8 (s2.stackSp - 40 + 8) = 1
          rw [readU8_writeU64_same_b _ _ _ (hSubAdd (o := 8) (by decide)).2]; rfl
        rw [hM1]; decide
      have hBp12 : BadSlotPres mktK f1 f2 s0 s3 sc2 := by
        have bp1 : BadSlotPres mktK f1 f2 s0 s3 sc1 := badSlotPres_of_stackOnly hf1 hf2 fun x hx =>
          (hOut8 x (by rw [(hSubAdd (o := 8) (by decide)).1]; omega)).1
        have bp2 : BadSlotPres mktK f1 f2 s0 sc1 sc2 := badSlotPres_of_stackOnly hf1 hf2 fun x hx =>
          (hOut9 x (fun he => by subst he; rw [(hSubAdd (o := 9) (by decide)).1] at hx; omega)).1
        exact bp1.trans bp2
      have hMp12 : MetaPres dData mData f1 f2 s sc2 :=
        ⟨Nat.le_trans (by rw [hSpc2, hSpc1, hSp3Eq]; exact Nat.le_refl _) (by omega), fun x hx hND =>
          ((hOut9 x (fun he => by subst he; rw [(hSubAdd (o := 9) (by decide)).1] at hx; omega)).1.trans
            (hOut8 x (by rw [(hSubAdd (o := 8) (by decide)).1]; omega)).1).trans (hMpPre.2 x hx hND)⟩
      have hSpSc2 : StackRoom sc2 2176 := by unfold StackRoom at hSp3R ⊢; rw [hSpc2, hSpc1]; exact hSp3R
      have hRun1 : (do storeU64 (s2.stackSp - 40) 16 cBoth; Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40)) sc2 = .ok () s4 :=
        bind_ok_mpr w3 hTC1
      obtain ⟨t4, hTc1T, hSim4, hSt4, hBp4, hMp4, hS4Le, hT4Le, hSubAgr4, hS4_0, hS4_32⟩ := runSubTail hfS hfB hFS hFB
        (by rw [hSpc2, hSpc1, hSp3Eq]; exact Nat.le_refl _) (by rw [hTpc2, hTpc1, hTp3Eq]; exact Nat.le_refl _)
        hSubAgr2 hSc2Arg0 hSc2Arg32 hNeed1Sc2 hSimc2 (hSpSc2.mono (by omega))
        ((hBp0.trans hBp03).trans hBp12) hMp12 cBoth hRun1
      obtain ⟨t', hP2T, hSim', hSt2', hBp2'⟩ := hPhase2 (s.readU64 (argsPtr + 16) - cBoth) hS4Le hT4Le hSubAgr4 hS4_0 hS4_32 hSim4
        (hSt4.room_after (need := 1456) (hSpSc2.mono (by omega)))
        (((hBp0.trans hBp03).trans hBp12).trans hBp4) hMp4 hTail2
      rw [bind_ok_iff] at hTc1T; rcases hTc1T with ⟨_, tc3, hw3T, hTc1T⟩
      exact ⟨t', bind_ok_mpr w1T (bind_ok_mpr w2T (bind_ok_mpr hw3T (bind_ok_mpr hTc1T hP2T))),
        hSim', stackStep_mono ((stackStep_of_spEq (hSpc2.trans hSpc1)).trans (hSt4.trans hSt2')) (by omega),
        (hBp12.trans hBp4).trans hBp2'⟩
    · rw [ite_eq_right_of_eq_false (h := eq_false hBPos)] at ⊢
      have hBPos' : ¬ (cBoth > 0) := hBPos
      dsimp only [cBoth, minCS] at hBPos'
      rw [ite_eq_right_of_eq_false (h := eq_false hBPos')] at h
      obtain ⟨t', hP2T, hSim', hSt2', hBp2'⟩ := hPhase2 (s.readU64 (argsPtr + 16) - cBoth) (by rw [hSp3Eq]; exact Nat.le_refl _) (by rw [hTp3Eq]; exact Nat.le_refl _)
        hS3SubAgr hS3Arg0 hS3Arg32 hSim3 (hSp3R.mono (by omega)) (hBp0.trans hBp03) hMpPre h
      exact ⟨t', hP2T, hSim', stackStep_mono hSt2' (by omega), hBp2'⟩
  rcases hMainPair with ⟨t', hMainT, hSim', hStMain, hBpMain⟩
  have hS2to3 : StackStep s2 s3 40 := ⟨by rw [hSp3Eq]; exact hSubSpSt.1, by rw [hSp3Eq]; exact hSubSpSt.2⟩
  exact ⟨t', bind_ok_mpr hA0.2 (bind_ok_mpr hA9.2 (bind_ok_mpr hA16.2 (bind_ok_mpr hA24.2 (bind_ok_mpr hA32.2
    (bind_ok_mpr (require_unit_ok hQtyOk) (bind_ok_mpr hMidT (bind_ok_mpr hCBT (bind_ok_mpr hCST (bind_ok_mpr hAlT
      (bind_ok_mpr hW0T (bind_ok_mpr hW24T (bind_ok_mpr hW32T hMainT)))))))))))),
    hSim'.weaken_hi hSLeHi, stackStep_mono ((hSt1.trans hSt2).trans (hS2to3.trans hStMain)) (by decide),
    hBp03.trans hBpMain⟩

/-! ===========================================================================
    SECTION 2c: `sanitizeState` PROPERTIES & SINGLE-COHERENCE WRAPPERS
    =========================================================================== -/

private theorem badAddr_disj_active_market {mktK : Pubkey} {f1 f2 f : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hF : f = f1 ∨ f = f2) {j : Nat} (hj : j < 8) :
    let lp := Program.legPtrAt f (UInt64.ofNat j)
    ¬ BadAddr mktK f1 f2 s0 (lp + LegOff.active) ∧
    (∀ x, inSpan (lp + LegOff.market) 32 x → ¬ BadAddr mktK f1 f2 s0 x) := by
  have hAux : ∀ {fA fB : Ptr}, PflPtrValid fA → PflPtrValid fB → spansDisjoint fA PflOff.size fB PflOff.size →
      ¬ BadAddr mktK fA fB s0 (Program.legPtrAt fA (UInt64.ofNat j) + LegOff.active) ∧
      (∀ x, inSpan (Program.legPtrAt fA (UInt64.ofNat j) + LegOff.market) 32 x → ¬ BadAddr mktK fA fB s0 x) :=
    fun {fA fB} hfA hfB hAB =>
      ⟨badAddr_disj_other_field hfA hfB hAB hj (o := LegOff.active) (w := 1) (by decide) (by decide) (by decide)
         ⟨Nat.le_refl _, by
           have hLp := legPtrAt_spanValid hfA (ofNat_lt8 hj)
           have := (hLp.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).2.1
           have h1 : (1 : UInt64).toNat = 1 := rfl; omega⟩,
       fun _ hx => badAddr_disj_other_field hfA hfB hAB hj (o := LegOff.market) (w := 32) (by decide) (by decide) (by decide) hx⟩
  rcases hF with rfl | rfl
  · exact hAux hf1 hf2 h12
  · have ⟨hA, hM⟩ := hAux hf2 hf1 (spansDisjoint_symm h12)
    have hSym : ∀ x, BadAddr mktK f1 f s0 x → BadAddr mktK f f1 s0 x := fun _ h => by rcases h with a | a; exact Or.inr a; exact Or.inl a
    exact ⟨fun h => hA (hSym _ h), fun x hx h => hM x hx (hSym _ h)⟩

private theorem badAddr_disj_nonBad_slot' {mktK : Pubkey} {f1 f2 f : Ptr} {s0 : SvmState}
    (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2) (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hF : f = f1 ∨ f = f2) {j : Nat} (hj : j < 8) (hOk : ¬ slotBad mktK f s0 j)
    {x : Ptr} (hx : inSpan (Program.legPtrAt f (UInt64.ofNat j)) PflOff.legStride x) :
    ¬ BadAddr mktK f1 f2 s0 x := by
  have toSlot : BadAddr mktK f1 f2 s0 x → BadSlotAddr mktK f1 f2 s0 x := by
    rintro (⟨j', hj', hb', hI⟩ | ⟨j', hj', hb', hI⟩)
    · have hLp' := legPtrAt_spanValid hf1 (ofNat_lt8 hj')
      exact Or.inl ⟨j', hj', hb', by rcases hI with hs | hr; exact hLp'.inSpan_sub (by decide) hs; exact hLp'.inSpan_sub (by decide) hr⟩
    · have hLp' := legPtrAt_spanValid hf2 (ofNat_lt8 hj')
      exact Or.inr ⟨j', hj', hb', by rcases hI with hs | hr; exact hLp'.inSpan_sub (by decide) hs; exact hLp'.inSpan_sub (by decide) hr⟩
  rcases hF with rfl | rfl
  · exact fun hB => badSlotAddr_disj_nonBad_slot hf1 hf2 h12 hj hOk hx (toSlot hB)
  · have hNB := badSlotAddr_disj_nonBad_slot hf2 hf1 (spansDisjoint_symm h12) hj hOk hx
    exact fun hB => hNB (by rcases toSlot hB with a | a; exact Or.inr a; exact Or.inl a)

private theorem readU64_zero_of_all_zero {s : SvmState} {p : Ptr}
    (hZ : ∀ b : UInt64, b.toNat < 8 → s.mem (p + b) = 0) : s.readU64 p = 0 := by
  have h0 : s.mem p = 0 := by have := hZ 0 (by decide); rwa [u64_add_0] at this
  have h1 : s.mem (p + 1) = 0 := hZ 1 (by decide)
  have h2 : s.mem (p + 2) = 0 := hZ 2 (by decide)
  have h3 : s.mem (p + 3) = 0 := hZ 3 (by decide)
  have h4 : s.mem (p + 4) = 0 := hZ 4 (by decide)
  have h5 : s.mem (p + 4 + 1) = 0 := by rw [UInt64.add_assoc]; exact hZ 5 (by decide)
  have h6 : s.mem (p + 4 + 2) = 0 := by rw [UInt64.add_assoc]; exact hZ 6 (by decide)
  have h7 : s.mem (p + 4 + 3) = 0 := by rw [UInt64.add_assoc]; exact hZ 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]; decide

private theorem slot5_of_memEq' {fData slotIdx : Ptr} {s s' : SvmState}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMem : ∀ x, inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x → s'.mem x = s.mem x) :
    let lp := Program.legPtrAt fData slotIdx
    s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
    s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
    readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
    s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
    s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) := by
  have hLpV := legPtrAt_spanValid hf hIdx
  have h1N : (1 : UInt64).toNat = 1 := rfl
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hLp2 : (Program.legPtrAt fData slotIdx).toNat + 104 < 2 ^ 64 := by have := hLpV.2; rw [hStr] at this; exact this
  have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 →
      inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride (Program.legPtrAt fData slotIdx + o) := fun o ho =>
    hLpV.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
  exact ⟨hMem _ (hIn1 LegOff.active (by decide)), hMem _ (hIn1 LegOff.side (by decide)),
    readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      (fun x hx => hMem x (hLpV.inSpan_sub (w := 32) (by decide) hx)),
    readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
      (fun x hx => hMem x (hLpV.inSpan_sub (w := 8) (by decide) hx)),
    readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1
      (fun x hx => hMem x (hLpV.inSpan_sub (w := 8) (by decide) hx))⟩

private theorem leg_noSatLoss_of_eq' {mktKey : Pubkey} {mData fData : Ptr} {s s' : SvmState} {j : Nat}
    (hKL : s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong))
    (hKS : s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort))
    (hEq : let lp := Program.legPtrAt fData (UInt64.ofNat j)
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK))
    (hNS : SvmLegNoSatLoss mktKey mData fData s j) : SvmLegNoSatLoss mktKey mData fData s' j := fun hA' hM' hS' hR' hK' => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hEq
  have hk : s'.readU64 (mData + if s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) =
      s.readU64 (mData + if s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by
    split <;> assumption
  have hNSj := hNS (by rwa [← h1]) (by rwa [← h3]) (by rwa [← h2]) (by rwa [← h4])
  rw [h2, h4, h5, hk]; rw [h2, h5, hk] at hK'; exact hNSj hK'

private theorem mktFields_eq_of_memEq {mData : Ptr} (hm : MktPtrValid mData) {s1 s2 : SvmState}
    (hMem : ∀ x, inSpan mData MktOff.size x → s1.mem x = s2.mem x) :
    s1.readU8 (mData + MktOff.status) = s2.readU8 (mData + MktOff.status) ∧
    s1.readU64 (mData + MktOff.kLong) = s2.readU64 (mData + MktOff.kLong) ∧
    s1.readU64 (mData + MktOff.kShort) = s2.readU64 (mData + MktOff.kShort) ∧
    s1.readU64 (mData + MktOff.marketId) = s2.readU64 (mData + MktOff.marketId) ∧
    s1.readU64 (mData + MktOff.oiLong) = s2.readU64 (mData + MktOff.oiLong) ∧
    s1.readU64 (mData + MktOff.oiShort) = s2.readU64 (mData + MktOff.oiShort) ∧
    s1.readU64 (mData + MktOff.rawBasisLong) = s2.readU64 (mData + MktOff.rawBasisLong) ∧
    s1.readU64 (mData + MktOff.rawBasisShort) = s2.readU64 (mData + MktOff.rawBasisShort) ∧
    s1.readU64 (mData + MktOff.adlLong) = s2.readU64 (mData + MktOff.adlLong) ∧
    s1.readU64 (mData + MktOff.adlShort) = s2.readU64 (mData + MktOff.adlShort) ∧
    svmMktPoolNetInt mData s1 = svmMktPoolNetInt mData s2 := by
  have r8 : ∀ o : UInt64, o.toNat + 1 ≤ MktOff.size.toNat → s1.readU8 (mData + o) = s2.readU8 (mData + o) := fun o ho =>
    hMem _ (hm.inSpan_sub (w := 1) ho ⟨Nat.le_refl _, by
      have hNW := hm.off_noWrap (off := o) (w := 1) ho (by decide)
      have h1 : (1 : UInt64).toNat = 1 := rfl; rw [hNW.1, h1]; exact Nat.lt_succ_self _⟩)
  have r64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s1.readU64 (mData + o) = s2.readU64 (mData + o) := fun o ho =>
    readU64_eq_of_memEqRange (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx => hMem x (hm.inSpan_sub ho hx)
  refine ⟨r8 MktOff.status (by decide), r64 MktOff.kLong (by decide), r64 MktOff.kShort (by decide),
    r64 MktOff.marketId (by decide), r64 MktOff.oiLong (by decide), r64 MktOff.oiShort (by decide),
    r64 MktOff.rawBasisLong (by decide), r64 MktOff.rawBasisShort (by decide), r64 MktOff.adlLong (by decide),
    r64 MktOff.adlShort (by decide), ?_⟩
  unfold svmMktPoolNetInt
  rw [r64 MktOff.realizedPool (by decide), r64 MktOff.totalPosPnl (by decide), r64 MktOff.insFronted (by decide)]

private theorem sanitize_coherence_and_mktK {mktK : Pubkey} {mData f1 f2 f : Ptr} {s0 sA sB : SvmState}
    (hm : MktPtrValid mData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hF : f = f1 ∨ f = f2) (hLoM : STACK_MEM_HI.toNat ≤ mData.toNat)
    (hAgree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ BadAddr mktK f1 f2 s0 x → sB.mem x = sA.mem x)
    (hBadA : ∀ j < 8, slotBad mktK f s0 j →
      let lp := Program.legPtrAt f (UInt64.ofNat j)
      sA.readU8 (lp + LegOff.active) ≠ 0 → readPubkey sA (lp + LegOff.market) ≠ mktK)
    (hBadB : ∀ j < 8, slotBad mktK f s0 j →
      let lp := Program.legPtrAt f (UInt64.ofNat j)
      sB.readU8 (lp + LegOff.active) ≠ 0 → readPubkey sB (lp + LegOff.market) ≠ mktK) :
    (SvmPflMktCoherent mktK f sA → SvmPflMktCoherent mktK f sB) ∧
    (SvmMktNoSatLoss mktK mData f sA → SvmMktNoSatLoss mktK mData f sB) ∧
    (∀ sd, svmPflSideRaw mktK sd f sB = svmPflSideRaw mktK sd f sA) ∧
    (∀ sd kSide, svmPflSideUnreal mktK sd kSide f sB = svmPflSideUnreal mktK sd kSide f sA) := by
  have hf : PflPtrValid f := by rcases hF with rfl | rfl; exact hf1; exact hf2
  have hMktMem : ∀ x, inSpan mData MktOff.size x → sB.mem x = sA.mem x := fun x hx =>
    hAgree x (Nat.le_trans hLoM hx.1) (badAddr_disj_span hf1 hf2 hm1 hm2 hx)
  have hMktEq := mktFields_eq_of_memEq hm hMktMem
  have hSlotMem : ∀ {j : Nat} (hj : j < 8), ¬ slotBad mktK f s0 j →
      ∀ x, inSpan (Program.legPtrAt f (UInt64.ofNat j)) PflOff.legStride x → sB.mem x = sA.mem x := fun hj hOk x hx =>
    hAgree x (Nat.le_trans hf.1 (legPtrAt_inSpan_pfl hf (ofNat_lt8 hj) hx).1)
      (badAddr_disj_nonBad_slot' hf1 hf2 h12 hF hj hOk hx)
  have hDead : ∀ {st : SvmState} {j : Nat} (_ : j < 8),
      (st.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) ≠ 0 →
        readPubkey st (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) ≠ mktK) →
      ∀ sd, (st.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) != 0 &&
        readPubkey st (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) == mktK &&
        st.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.side) == sd) = false := fun {st j} _ hD sd => by
    by_cases hA : st.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) = 0
    · simp [hA]
    · simp [beq_false_of_ne (hD hA)]
  refine ⟨fun hC j hj hAct hMkt => ?_, fun hNS j hj hAct hMkt hSide hRaw hK => ?_,
      fun sd => sumN_congr _ _ 8 fun j hj => ?_, fun sd kSide => svmPflSideUnreal_congr fun j hj => ?_⟩
  · by_cases hB : slotBad mktK f s0 j
    · exact absurd hMkt (hBadB j hj hB hAct)
    · obtain ⟨h1, h2, h3, h4, _⟩ := slot5_of_memEq' hf (ofNat_lt8 hj) (hSlotMem hj hB)
      rw [h2, h4]; exact hC j hj (by rwa [← h1]) (by rwa [← h3])
  · by_cases hB : slotBad mktK f s0 j
    · exact absurd hMkt (hBadB j hj hB hAct)
    · have hEq5 := slot5_of_memEq' hf (ofNat_lt8 hj) (hSlotMem hj hB)
      exact leg_noSatLoss_of_eq' hMktEq.2.1 hMktEq.2.2.1 hEq5 (hNS j hj) hAct hMkt hSide hRaw hK
  · by_cases hB : slotBad mktK f s0 j
    · unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only
      rw [hDead hj (hBadB j hj hB), hDead hj (hBadA j hj hB)]; rfl
    · obtain ⟨h1, h2, h3, h4, _⟩ := slot5_of_memEq' hf (ofNat_lt8 hj) (hSlotMem hj hB)
      unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4]
  · by_cases hB : slotBad mktK f s0 j
    · unfold svmLegSideUnreal; dsimp only
      rw [hDead hj (hBadB j hj hB), hDead hj (hBadA j hj hB)]; rfl
    · obtain ⟨h1, h2, h3, h4, h5⟩ := slot5_of_memEq' hf (ofNat_lt8 hj) (hSlotMem hj hB)
      unfold svmLegSideUnreal; dsimp only; rw [h1, h2, h3, h4, h5]

private theorem sanitizeState_props {mktK : Pubkey} {dData mData f1 f2 freshCtx freshHi : Ptr} {s0 : SvmState}
    (hm : MktPtrValid mData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h12 : spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hm1 : spansDisjoint mData MktOff.size f1 PflOff.size) (hm2 : spansDisjoint mData MktOff.size f2 PflOff.size)
    (hLoM : STACK_MEM_HI.toNat ≤ mData.toNat) (hFHi : s0.stackSp.toNat ≤ freshHi.toNat)
    (hCoh1 : SvmPflMktCoherent mktK f1 s0) (hCoh2 : SvmPflMktCoherent mktK f2 s0)
    (hFresh : freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 s0 freshCtx) :
    let t0 := sanitizeState mktK f1 f2 s0
    t0.stackSp = s0.stackSp ∧
    SimAgree (BadAddr mktK f1 f2 s0) s0.stackSp s0 t0 ∧
    (∀ m, SvmPflMktCoherent m f1 t0) ∧ (∀ m, SvmPflMktCoherent m f2 t0) ∧
    (freshCtx ≠ 0 → FreshCtxSafe freshHi dData mData f1 f2 t0 freshCtx) ∧
    (∀ {f}, (f = f1 ∨ f = f2) →
      (SvmMktNoSatLoss mktK mData f s0 → SvmMktNoSatLoss mktK mData f t0) ∧
      (∀ sd, svmPflSideRaw mktK sd f t0 = svmPflSideRaw mktK sd f s0) ∧
      (∀ sd kSide, svmPflSideUnreal mktK sd kSide f t0 = svmPflSideUnreal mktK sd kSide f s0)) ∧
    (∀ x, ¬ BadAddr mktK f1 f2 s0 x → t0.mem x = s0.mem x) := by
  intro t0
  have hAgree : ∀ x, ¬ BadAddr mktK f1 f2 s0 x → t0.mem x = s0.mem x := fun x hNB => by
    change @ite _ (BadAddr mktK f1 f2 s0 x) (Classical.propDecidable _) 0 (s0.mem x) = s0.mem x
    exact ite_eq_right (fun h => absurd h hNB)
  have hMp0 : MetaPres dData mData f1 f2 s0 t0 :=
    ⟨Nat.le_refl _, fun x _ hND => hAgree x (badAddr_of_inSpan_dataSpan hf1 hf2 hND)⟩
  have hSim0 : SimAgree (BadAddr mktK f1 f2 s0) s0.stackSp s0 t0 := SimAgree.of_sanitize (Nat.le_refl _)
  have hCohAux : ∀ {fA fB : Ptr}, PflPtrValid fA → PflPtrValid fB → spansDisjoint fA PflOff.size fB PflOff.size →
      (fA = f1 ∧ fB = f2 ∨ fA = f2 ∧ fB = f1) → SvmPflMktCoherent mktK fA s0 →
      ∀ m, SvmPflMktCoherent m fA t0 := fun {fA fB} hfA _ _ hPair hCA m j hj hAct hMkt => by
    have hF : fA = f1 ∨ fA = f2 := by rcases hPair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have ⟨hActNB, hMktNB⟩ := badAddr_disj_active_market (mktK := mktK) (s0 := s0) hf1 hf2 h12 hF hj
    have hLp := legPtrAt_spanValid hfA (ofNat_lt8 hj)
    have hActEq : t0.readU8 (Program.legPtrAt fA (UInt64.ofNat j) + LegOff.active) =
        s0.readU8 (Program.legPtrAt fA (UInt64.ofNat j) + LegOff.active) := hAgree _ hActNB
    have hMktEq : readPubkey t0 (Program.legPtrAt fA (UInt64.ofNat j) + LegOff.market) =
        readPubkey s0 (Program.legPtrAt fA (UInt64.ofNat j) + LegOff.market) :=
      readPubkey_eq_of_memEqRange (hLp.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
        fun x hx => hAgree x (hMktNB x hx)
    by_cases hBad : slotBad mktK fA s0 j
    · have hSideZ : t0.readU8 (Program.legPtrAt fA (UInt64.ofNat j) + LegOff.side) = SIDE_FLAT := by
        have hInS : inSpan (Program.legPtrAt fA (UInt64.ofNat j) + LegOff.side) 1
            (Program.legPtrAt fA (UInt64.ofNat j) + LegOff.side) :=
          ⟨Nat.le_refl _, by have := (hLp.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).2.1; have h1 : (1 : UInt64).toNat = 1 := rfl; omega⟩
        exact hSim0.badZ _ (by
          rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨j, hj, hBad, Or.inl hInS⟩
          · exact Or.inr ⟨j, hj, hBad, Or.inl hInS⟩)
      have hRbZ : t0.readU64 (Program.legPtrAt fA (UInt64.ofNat j) + LegOff.rawBasis) = 0 := by
        refine readU64_zero_of_all_zero fun b hb => hSim0.badZ _ ?_
        have hNW := (hLp.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
        have h8n : (8 : UInt64).toNat = 8 := rfl
        have hAddB := u64_add_toNat_noWrap (a := Program.legPtrAt fA (UInt64.ofNat j) + LegOff.rawBasis) (b := b) (by omega)
        have hInR : inSpan (Program.legPtrAt fA (UInt64.ofNat j) + LegOff.rawBasis) 8
            (Program.legPtrAt fA (UInt64.ofNat j) + LegOff.rawBasis + b) :=
          ⟨hAddB ▸ Nat.le_add_right _ _, by rw [hAddB]; omega⟩
        rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨j, hj, hBad, Or.inr hInR⟩
        · exact Or.inr ⟨j, hj, hBad, Or.inr hInR⟩
      exact Or.inl ⟨hSideZ, hRbZ⟩
    · have hSlotEq : ∀ x, inSpan (Program.legPtrAt fA (UInt64.ofNat j)) PflOff.legStride x → t0.mem x = s0.mem x := fun x hx =>
        hAgree x (badAddr_disj_nonBad_slot' hf1 hf2 h12 hF hj hBad hx)
      obtain ⟨_, hS, _, hR, _⟩ := slot5_of_memEq' hfA (ofNat_lt8 hj) hSlotEq
      rw [hS, hR]
      by_cases hmK : readPubkey s0 (Program.legPtrAt fA (UInt64.ofNat j) + LegOff.market) = mktK
      · exact hCA j hj (by rwa [← hActEq]) hmK
      · exact Classical.byContradiction fun hNot => hBad ⟨by rwa [← hActEq], hmK, hNot⟩
  have hSanPre : ∀ {f : Ptr}, (f = f1 ∨ f = f2) →
      (SvmMktNoSatLoss mktK mData f s0 → SvmMktNoSatLoss mktK mData f t0) ∧
      (∀ sd, svmPflSideRaw mktK sd f t0 = svmPflSideRaw mktK sd f s0) ∧
      (∀ sd kSide, svmPflSideUnreal mktK sd kSide f t0 = svmPflSideUnreal mktK sd kSide f s0) := fun {f} hF => by
    have hf : PflPtrValid f := by rcases hF with rfl | rfl; exact hf1; exact hf2
    have hBadA : ∀ j < 8, slotBad mktK f s0 j →
        let lp := Program.legPtrAt f (UInt64.ofNat j)
        s0.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s0 (lp + LegOff.market) ≠ mktK := fun _ _ hB _ => hB.2.1
    have hBadB : ∀ j < 8, slotBad mktK f s0 j →
        let lp := Program.legPtrAt f (UInt64.ofNat j)
        t0.readU8 (lp + LegOff.active) ≠ 0 → readPubkey t0 (lp + LegOff.market) ≠ mktK := fun j hj hB _ => by
      have ⟨_, hMktNB⟩ := badAddr_disj_active_market (mktK := mktK) (s0 := s0) hf1 hf2 h12 hF hj
      have hLp := legPtrAt_spanValid hf (ofNat_lt8 hj)
      have hMktEq : readPubkey t0 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) =
          readPubkey s0 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) :=
        readPubkey_eq_of_memEqRange (hLp.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
          fun x hx => hAgree x (hMktNB x hx)
      rw [hMktEq]; exact hB.2.1
    have hRes := sanitize_coherence_and_mktK hm hf1 hf2 h12 hm1 hm2 hF hLoM (fun x _ hNB => hAgree x hNB) hBadA hBadB
    exact ⟨hRes.2.1, hRes.2.2.1, hRes.2.2.2⟩
  exact ⟨rfl, hSim0, hCohAux hf1 hf2 h12 (Or.inl ⟨rfl, rfl⟩) hCoh1,
    hCohAux hf2 hf1 (spansDisjoint_symm h12) (Or.inr ⟨rfl, rfl⟩) hCoh2,
    fun hNz => freshCtxSafe_of_metaPres hFHi hMp0 (hFresh hNz), hSanPre, hAgree⟩

private theorem transport_mktK_post {mktK : Pubkey} {mData fLData fSData : Ptr} {s0 t0 s' t' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hLoM : STACK_MEM_HI.toNat ≤ mData.toNat)
    (hSim : SimAgree (BadAddr mktK fLData fSData s0) STACK_MEM_HI s' t')
    (hBp : BadSlotPres mktK fLData fSData s0 s0 s')
    (hOthL : OtherPubkeyLegsEq mktK fLData t0 t') (hOthS : OtherPubkeyLegsEq mktK fSData t0 t')
    (hT0Bad : ∀ {f}, (f = fLData ∨ f = fSData) → ∀ j < 8, slotBad mktK f s0 j →
      let lp := Program.legPtrAt f (UInt64.ofNat j)
      t0.readU8 (lp + LegOff.active) ≠ 0 ∧ readPubkey t0 (lp + LegOff.market) ≠ mktK) :
    (s'.readU8 (mData + MktOff.status) = t'.readU8 (mData + MktOff.status) ∧
     s'.readU64 (mData + MktOff.kLong) = t'.readU64 (mData + MktOff.kLong) ∧
     s'.readU64 (mData + MktOff.kShort) = t'.readU64 (mData + MktOff.kShort) ∧
     s'.readU64 (mData + MktOff.marketId) = t'.readU64 (mData + MktOff.marketId) ∧
     s'.readU64 (mData + MktOff.oiLong) = t'.readU64 (mData + MktOff.oiLong) ∧
     s'.readU64 (mData + MktOff.oiShort) = t'.readU64 (mData + MktOff.oiShort) ∧
     s'.readU64 (mData + MktOff.rawBasisLong) = t'.readU64 (mData + MktOff.rawBasisLong) ∧
     s'.readU64 (mData + MktOff.rawBasisShort) = t'.readU64 (mData + MktOff.rawBasisShort) ∧
     s'.readU64 (mData + MktOff.adlLong) = t'.readU64 (mData + MktOff.adlLong) ∧
     s'.readU64 (mData + MktOff.adlShort) = t'.readU64 (mData + MktOff.adlShort) ∧
     svmMktPoolNetInt mData s' = svmMktPoolNetInt mData t') ∧
    (∀ {f}, (f = fLData ∨ f = fSData) →
      (SvmPflMktCoherent mktK f t' → SvmPflMktCoherent mktK f s') ∧
      (SvmMktNoSatLoss mktK mData f t' → SvmMktNoSatLoss mktK mData f s') ∧
      (∀ sd, svmPflSideRaw mktK sd f s' = svmPflSideRaw mktK sd f t') ∧
      (∀ sd kSide, svmPflSideUnreal mktK sd kSide f s' = svmPflSideUnreal mktK sd kSide f t')) := by
  have hMktMem : ∀ x, inSpan mData MktOff.size x → s'.mem x = t'.mem x := fun x hx =>
    (hSim.mem x (Nat.le_trans hLoM hx.1) (badAddr_disj_span hfL hfS hMFL hMFS hx)).symm
  refine ⟨mktFields_eq_of_memEq hm hMktMem, fun {f} hF => ?_⟩
  have hf : PflPtrValid f := by rcases hF with rfl | rfl; exact hfL; exact hfS
  have hOth : OtherPubkeyLegsEq mktK f t0 t' := by rcases hF with rfl | rfl; exact hOthL; exact hOthS
  have hBadT' : ∀ j < 8, slotBad mktK f s0 j →
      let lp := Program.legPtrAt f (UInt64.ofNat j)
      t'.readU8 (lp + LegOff.active) ≠ 0 → readPubkey t' (lp + LegOff.market) ≠ mktK := fun j hj hB _ => by
    have ⟨hA0, hM0⟩ := hT0Bad hF j hj hB
    have ⟨_, _, hMeq, _, _⟩ := (hOth j hj).1 hA0 hM0
    rw [hMeq]; exact hM0
  have hBadS' : ∀ j < 8, slotBad mktK f s0 j →
      let lp := Program.legPtrAt f (UInt64.ofNat j)
      s'.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s' (lp + LegOff.market) ≠ mktK := fun j hj hB _ => by
    have hLp := legPtrAt_spanValid hf (ofNat_lt8 hj)
    have hEq : ∀ x, inSpan (Program.legPtrAt f (UInt64.ofNat j)) PflOff.legStride x → s'.mem x = s0.mem x := fun x hx =>
      hBp x (by rcases hF with rfl | rfl; exact Or.inl ⟨j, hj, hB, hx⟩; exact Or.inr ⟨j, hj, hB, hx⟩)
    have hMeq := readPubkey_eq_of_memEqRange (hLp.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hEq x (hLp.inSpan_sub (by decide) hx)
    rw [hMeq]; exact hB.2.1
  exact sanitize_coherence_and_mktK hm hfL hfS hLS hMFL hMFS hF hLoM (fun x hx hNB => (hSim.mem x hx hNB).symm) hBadT' hBadS'

theorem tradeCore_preserves_svmPnlSolvent_singleCoh (dData mData fLData fSData argsPtr : UInt64)
    (mktK : Pubkey) (freshHi : Ptr) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size) (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hmNW : (s.readU64 (argsPtr + 0)).toNat + 32 ≤ 2 ^ 64) (hMkHi : STACK_MEM_HI.toNat ≤ (s.readU64 (argsPtr + 0)).toNat)
    (hDisjMKD : spansDisjoint dData DexOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKM : spansDisjoint mData MktOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKL : spansDisjoint fLData PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKS : spansDisjoint fSData PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (_hArgs1 : s.stackSp.toNat ≤ argsPtr.toNat) (hArgs2 : argsPtr.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hFHi : s.stackSp.toNat ≤ freshHi.toNat)
    (hFresh : s.readU64 (argsPtr + 32) ≠ 0 → FreshCtxSafe freshHi dData mData fLData fSData s (s.readU64 (argsPtr + 32)))
    (hMktK : readPubkey s (s.readU64 (argsPtr + 0)) = mktK)
    (hStAct : s.readU8 (mData + MktOff.status) = STATUS_ACTIVE)
    (hOiEq : (s.readU64 (mData + MktOff.oiLong)).toNat = (s.readU64 (mData + MktOff.oiShort)).toNat)
    (hOiL : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat)
    (hOiS : (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hAdlL : (s.readU64 (mData + MktOff.rawBasisLong)).toNat * (s.readU64 (mData + MktOff.adlLong)).toNat ≤ (s.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat)
    (hAdlS : (s.readU64 (mData + MktOff.rawBasisShort)).toNat * (s.readU64 (mData + MktOff.adlShort)).toNat ≤ (s.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat)
    (hCohL : SvmPflMktCoherent mktK fLData s) (hCohS : SvmPflMktCoherent mktK fSData s)
    (hNSL : SvmMktNoSatLoss mktK mData fLData s) (hNSS : SvmMktNoSatLoss mktK mData fSData s)
    (hSp : StackRoom s 736) (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) ∧ StackStep s s' 736 ∧
    s'.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧
    s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong) ∧
    s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort) ∧
    s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
    (s'.readU64 (mData + MktOff.oiLong)).toNat = (s'.readU64 (mData + MktOff.oiShort)).toNat ∧
    (s'.readU64 (mData + MktOff.oiLong)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
    (s'.readU64 (mData + MktOff.oiShort)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisLong)).toNat * (s'.readU64 (mData + MktOff.adlLong)).toNat ≤ (s'.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisShort)).toNat * (s'.readU64 (mData + MktOff.adlShort)).toNat ≤ (s'.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktK SIDE_LONG fLData s + svmPflSideRaw mktK SIDE_LONG fSData s =
      (s.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktK SIDE_LONG fLData s' + svmPflSideRaw mktK SIDE_LONG fSData s' ∧
    (s'.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktK SIDE_SHORT fLData s + svmPflSideRaw mktK SIDE_SHORT fSData s =
      (s.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktK SIDE_SHORT fLData s' + svmPflSideRaw mktK SIDE_SHORT fSData s' ∧
    svmMktPoolNetInt mData s' + svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fLData s' +
      svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fSData s' +
      svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fLData s' +
      svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fSData s' ≥
    svmMktPoolNetInt mData s + svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fLData s +
      svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fSData s +
      svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fLData s +
      svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fSData s ∧
    SvmPflMktCoherent mktK fLData s' ∧ SvmPflMktCoherent mktK fSData s' ∧
    SvmMktNoSatLoss mktK mData fLData s' ∧ SvmMktNoSatLoss mktK mData fSData s' ∧
    OCohPair mktK fLData fSData s s' := by
  have hNeedLe : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) ≤ 736 := by unfold tradeCoreStackNeed; split <;> omega
  have hK := kernel_tradeCore_spec dData mData fLData fSData argsPtr s s' hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp hok
  have hOC := otherPubkeyCohPres_tradeCore mktK hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hmNW hMkHi hDisjMKL hDisjMKS hMktK (hSp.mono hNeedLe) hok
  have hSLeHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSp.2
  have hLoD : s.stackSp.toNat ≤ dData.toNat := Nat.le_trans hSLeHi hd.1
  have hLoM : s.stackSp.toNat ≤ mData.toNat := Nat.le_trans hSLeHi hm.1
  have hLoL : s.stackSp.toNat ≤ fLData.toNat := Nat.le_trans hSLeHi hfL.1
  have hLoS : s.stackSp.toNat ≤ fSData.toNat := Nat.le_trans hSLeHi hfS.1
  have hMKND : ∀ x, inSpan (s.readU64 (argsPtr + 0)) 32 x → ¬ DataSpan dData mData fLData fSData x := fun x hx hD => by
    rcases hD with h | h | h | h
    · exact spansDisjoint_elim hDisjMKD h hx
    · exact spansDisjoint_elim hDisjMKM h hx
    · exact spansDisjoint_elim hDisjMKL h hx
    · exact spansDisjoint_elim hDisjMKS h hx
  have ⟨ht0Sp, hSim0, hCohT0L, hCohT0S, hFreshT0, hSanPre, hAgree0⟩ := sanitizeState_props hm hfL hfS hLS hMFL hMFS hm.1 hFHi hCohL hCohS hFresh
  let t0 := sanitizeState mktK fLData fSData s
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hArgsEq : ∀ x, inSpan argsPtr 40 x → t0.mem x = s.mem x := fun x hx =>
    hAgree0 x fun hB => by have := badAddr_hi hfL hfS hfL.1 hfS.1 x hB; unfold inSpan at hx; omega
  have hArgs0Eq : t0.readU64 (argsPtr + 0) = s.readU64 (argsPtr + 0) :=
    readU64_eq_of_memEqRange (by rw [u64_add_0]; omega) fun x hx => by
      rw [u64_add_0] at hx; unfold inSpan at hx; exact hArgsEq x ⟨hx.1, by omega⟩
  have hArgs8Eq : t0.readU8 (argsPtr + 8) = s.readU8 (argsPtr + 8) :=
    hArgsEq _ ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega,
               by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
  have hMktMem0 : ∀ x, inSpan mData MktOff.size x → t0.mem x = s.mem x := fun x hx =>
    hAgree0 x (badAddr_disj_span hfL hfS hMFL hMFS hx)
  have hMktPre := mktFields_eq_of_memEq hm hMktMem0
  have hMKValT0 : readPubkey t0 (t0.readU64 (argsPtr + 0)) = mktK := by
    rw [hArgs0Eq]
    exact (readPubkey_eq_of_memEqRange hmNW fun x hx => hAgree0 x fun hB => by
      rcases badAddr_sub_pfls hfL hfS hB with h | h
      · exact spansDisjoint_elim hDisjMKL h hx
      · exact spansDisjoint_elim hDisjMKS h hx).trans hMktK
  obtain ⟨t', hRunT0, hSim', _, hBp', _⟩ := sim_tradeCore hd hm hfL hfS hfL hfS hLS hDFL hDFS hMFL hMFS
    (Or.inl rfl) (Or.inr rfl) hLoD hLoM hLoL hLoS hFHi hSLeHi hArgs2 hArgsEq
    (Nat.le_trans hSLeHi hMkHi) hmNW hMKND hMktK BadSlotPres.refl hFresh hSim0 (hSp.mono hNeedLe) hok
  have hSpT0 : StackRoom t0 736 := ⟨by rw [ht0Sp]; exact hSp.1, by rw [ht0Sp]; exact hSp.2⟩
  have hKT0 := PnlSolventKernels.tradeCore_preserves_svmPnlSolvent dData mData fLData fSData argsPtr mktK t0 t'
    hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS
    (by rw [hArgs0Eq]; exact hmNW) (by rw [hArgs0Eq]; exact hMkHi)
    (by rw [hArgs0Eq]; exact hDisjMKL) (by rw [hArgs0Eq]; exact hDisjMKS) hMKValT0
    (by rw [hMktPre.1]; exact hStAct) (by rw [hMktPre.2.2.2.2.1, hMktPre.2.2.2.2.2.1]; exact hOiEq)
    (by rw [hMktPre.2.2.2.2.1, hMktPre.2.2.2.2.2.2.1]; exact hOiL)
    (by rw [hMktPre.2.2.2.2.2.1, hMktPre.2.2.2.2.2.2.2.1]; exact hOiS)
    (by rw [hMktPre.2.2.2.2.2.2.1, hMktPre.2.2.2.2.2.2.2.2.1, hMktPre.2.2.2.2.1]; exact hAdlL)
    (by rw [hMktPre.2.2.2.2.2.2.2.1, hMktPre.2.2.2.2.2.2.2.2.2.1, hMktPre.2.2.2.2.2.1]; exact hAdlS)
    hCohT0L hCohT0S ((hSanPre (Or.inl rfl)).1 hNSL) ((hSanPre (Or.inr rfl)).1 hNSS) hSpT0 hRunT0
  have hT0Bad : ∀ {f}, (f = fLData ∨ f = fSData) → ∀ j < 8, slotBad mktK f s j →
      let lp := Program.legPtrAt f (UInt64.ofNat j)
      t0.readU8 (lp + LegOff.active) ≠ 0 ∧ readPubkey t0 (lp + LegOff.market) ≠ mktK := fun {f} hF j hj hB => by
    have hf : PflPtrValid f := by rcases hF with rfl | rfl; exact hfL; exact hfS
    have ⟨hActNB, hMktNB⟩ := badAddr_disj_active_market (mktK := mktK) (s0 := s) hfL hfS hLS hF hj
    have hLp := legPtrAt_spanValid hf (ofNat_lt8 hj)
    have hAeq : t0.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) =
        s.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) := hAgree0 _ hActNB
    have hMeq : readPubkey t0 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) =
        readPubkey s (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) :=
      readPubkey_eq_of_memEqRange (hLp.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
        fun x hx => hAgree0 x (hMktNB x hx)
    dsimp only; rw [hAeq, hMeq]; exact ⟨hB.1, hB.2.1⟩
  rcases hKT0 with ⟨_, _, hStT', hKLT', hKST', hMidT', hOiEq', hOiL', hOiS', hAdlL', hAdlS', hSumL', hSumS', hPnl', hCohL', hCohS', hNSL', hNSS', hOthL', hOthS'⟩
  have ⟨hMktPost, hPflPost⟩ := transport_mktK_post hm hfL hfS hMFL hMFS hLS hm.1
    (hSim'.weaken_hi hSLeHi) hBp' hOthL' hOthS' hT0Bad
  rcases hMktPre with ⟨_, hPreKL, hPreKS, hPreMid, _, _, hPreRBL, hPreRBS, _, _, hPrePool⟩
  rcases hMktPost with ⟨hPostSt, hPostKL, hPostKS, hPostMid, hPostOiL, hPostOiS, hPostRBL, hPostRBS, hPostAdlL, hPostAdlS, hPostPool⟩
  have hPreL := hSanPre (Or.inl rfl); have hPreS := hSanPre (Or.inr rfl)
  have hPostL := hPflPost (Or.inl rfl); have hPostS := hPflPost (Or.inr rfl)
  refine ⟨hK.core.memOut, hK.core.st, hPostSt.trans hStT',
    hPostKL.trans (hKLT'.trans hPreKL), hPostKS.trans (hKST'.trans hPreKS), hPostMid.trans (hMidT'.trans hPreMid),
    by rw [hPostOiL, hPostOiS]; exact hOiEq',
    by rw [hPostOiL, hPostRBL]; exact hOiL',
    by rw [hPostOiS, hPostRBS]; exact hOiS',
    by rw [hPostRBL, hPostAdlL, hPostOiL]; exact hAdlL',
    by rw [hPostRBS, hPostAdlS, hPostOiS]; exact hAdlS',
    by rw [hPostRBL, ← hPreRBL, hPostL.2.2.1, hPostS.2.2.1, ← hPreL.2.1, ← hPreS.2.1]; exact hSumL',
    by rw [hPostRBS, ← hPreRBS, hPostL.2.2.1, hPostS.2.2.1, ← hPreL.2.1, ← hPreS.2.1]; exact hSumS',
    ?_, hPostL.1 (hCohL' mktK), hPostS.1 (hCohS' mktK), hPostL.2.1 hNSL', hPostS.2.1 hNSS', hOC⟩
  rw [hPostPool, hPostKL, hPostKS, hPostL.2.2.2 SIDE_LONG, hPostS.2.2.2 SIDE_LONG,
      hPostL.2.2.2 SIDE_SHORT, hPostS.2.2.2 SIDE_SHORT,
      ← hPrePool, ← hPreKL, ← hPreKS, ← hPreL.2.2 SIDE_LONG, ← hPreS.2.2 SIDE_LONG,
      ← hPreL.2.2 SIDE_SHORT, ← hPreS.2.2 SIDE_SHORT]
  exact hPnl'

theorem tradeNettedCore_preserves_svmPnlSolvent_singleCoh (dData mData fBuyer fSeller argsPtr : UInt64)
    (mktK : Pubkey) (freshHi : Ptr) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size) (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hmNW : (s.readU64 (argsPtr + 0)).toNat + 32 ≤ 2 ^ 64) (hMkHi : STACK_MEM_HI.toNat ≤ (s.readU64 (argsPtr + 0)).toNat)
    (hDisjMKD : spansDisjoint dData DexOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKM : spansDisjoint mData MktOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKB : spansDisjoint fBuyer PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKS : spansDisjoint fSeller PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (hArgs1 : s.stackSp.toNat ≤ argsPtr.toNat) (hArgs2 : argsPtr.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hFHi : s.stackSp.toNat ≤ freshHi.toNat)
    (hFresh : s.readU64 (argsPtr + 32) ≠ 0 → FreshCtxSafe freshHi dData mData fBuyer fSeller s (s.readU64 (argsPtr + 32)))
    (hMktK : readPubkey s (s.readU64 (argsPtr + 0)) = mktK)
    (hStAct : s.readU8 (mData + MktOff.status) = STATUS_ACTIVE)
    (hOiEq : (s.readU64 (mData + MktOff.oiLong)).toNat = (s.readU64 (mData + MktOff.oiShort)).toNat)
    (hOiL : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat)
    (hOiS : (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hAdlL : (s.readU64 (mData + MktOff.rawBasisLong)).toNat * (s.readU64 (mData + MktOff.adlLong)).toNat ≤ (s.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat)
    (hAdlS : (s.readU64 (mData + MktOff.rawBasisShort)).toNat * (s.readU64 (mData + MktOff.adlShort)).toNat ≤ (s.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat)
    (hCohB : SvmPflMktCoherent mktK fBuyer s) (hCohS : SvmPflMktCoherent mktK fSeller s)
    (hNSB : SvmMktNoSatLoss mktK mData fBuyer s) (hNSS : SvmMktNoSatLoss mktK mData fSeller s)
    (hSp : StackRoom s 2232) (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fBuyer fSeller)) ∧ StackStep s s' 2232 ∧
    s'.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧
    s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong) ∧
    s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort) ∧
    s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
    (s'.readU64 (mData + MktOff.oiLong)).toNat = (s'.readU64 (mData + MktOff.oiShort)).toNat ∧
    (s'.readU64 (mData + MktOff.oiLong)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
    (s'.readU64 (mData + MktOff.oiShort)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisLong)).toNat * (s'.readU64 (mData + MktOff.adlLong)).toNat ≤ (s'.readU64 (mData + MktOff.oiLong)).toNat * ADL_ONE.toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisShort)).toNat * (s'.readU64 (mData + MktOff.adlShort)).toNat ≤ (s'.readU64 (mData + MktOff.oiShort)).toNat * ADL_ONE.toNat ∧
    (s'.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktK SIDE_LONG fBuyer s + svmPflSideRaw mktK SIDE_LONG fSeller s =
      (s.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktK SIDE_LONG fBuyer s' + svmPflSideRaw mktK SIDE_LONG fSeller s' ∧
    (s'.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktK SIDE_SHORT fBuyer s + svmPflSideRaw mktK SIDE_SHORT fSeller s =
      (s.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktK SIDE_SHORT fBuyer s' + svmPflSideRaw mktK SIDE_SHORT fSeller s' ∧
    svmMktPoolNetInt mData s' + svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fBuyer s' +
      svmPflSideUnreal mktK SIDE_LONG (s'.readU64 (mData + MktOff.kLong)).toNat fSeller s' +
      svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fBuyer s' +
      svmPflSideUnreal mktK SIDE_SHORT (s'.readU64 (mData + MktOff.kShort)).toNat fSeller s' ≥
    svmMktPoolNetInt mData s + svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fBuyer s +
      svmPflSideUnreal mktK SIDE_LONG (s.readU64 (mData + MktOff.kLong)).toNat fSeller s +
      svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fBuyer s +
      svmPflSideUnreal mktK SIDE_SHORT (s.readU64 (mData + MktOff.kShort)).toNat fSeller s ∧
    SvmPflMktCoherent mktK fBuyer s' ∧ SvmPflMktCoherent mktK fSeller s' ∧
    SvmMktNoSatLoss mktK mData fBuyer s' ∧ SvmMktNoSatLoss mktK mData fSeller s' ∧
    OCohPair mktK fBuyer fSeller s s' := by
  have hK := kernel_tradeNettedCore_spec dData mData fBuyer fSeller argsPtr s s' hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSp hok
  have hOC := otherPubkeyCohPres_tradeNettedCore mktK hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hmNW hMkHi hDisjMKD hDisjMKM hDisjMKB hDisjMKS hMktK hSp hok
  have hSLeHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSp.2
  have hMKND : ∀ x, inSpan (s.readU64 (argsPtr + 0)) 32 x → ¬ DataSpan dData mData fBuyer fSeller x := fun x hx hD => by
    rcases hD with h | h | h | h
    · exact spansDisjoint_elim hDisjMKD h hx
    · exact spansDisjoint_elim hDisjMKM h hx
    · exact spansDisjoint_elim hDisjMKB h hx
    · exact spansDisjoint_elim hDisjMKS h hx
  have ⟨ht0Sp, hSim0, hCohT0B, hCohT0S, hFreshT0, hSanPre, hAgree0⟩ := sanitizeState_props hm hfB hfS hBS hMFB hMFS hm.1 hFHi hCohB hCohS hFresh
  let t0 := sanitizeState mktK fBuyer fSeller s
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hArgsEq : ∀ x, inSpan argsPtr 40 x → t0.mem x = s.mem x := fun x hx =>
    hAgree0 x fun hB => by have := badAddr_hi hfB hfS hfB.1 hfS.1 x hB; unfold inSpan at hx; omega
  have hArgs0Eq : t0.readU64 (argsPtr + 0) = s.readU64 (argsPtr + 0) :=
    readU64_eq_of_memEqRange (by rw [u64_add_0]; omega) fun x hx => by
      rw [u64_add_0] at hx; unfold inSpan at hx; exact hArgsEq x ⟨hx.1, by omega⟩
  have hMktMem0 : ∀ x, inSpan mData MktOff.size x → t0.mem x = s.mem x := fun x hx =>
    hAgree0 x (badAddr_disj_span hfB hfS hMFB hMFS hx)
  have hMktPre := mktFields_eq_of_memEq hm hMktMem0
  have hMKValT0 : readPubkey t0 (t0.readU64 (argsPtr + 0)) = mktK := by
    rw [hArgs0Eq]
    exact (readPubkey_eq_of_memEqRange hmNW fun x hx => hAgree0 x fun hB => by
      rcases badAddr_sub_pfls hfB hfS hB with h | h
      · exact spansDisjoint_elim hDisjMKB h hx
      · exact spansDisjoint_elim hDisjMKS h hx).trans hMktK
  obtain ⟨t', hRunT0, hSim', _, hBp'⟩ := sim_tradeNettedCore hd hm hfB hfS hfB hfS hBS hDFB hDFS hMFB hMFS
    (Or.inl rfl) (Or.inr rfl) hd.1 hm.1 hfB.1 hfS.1 hFHi hArgs1 hArgs2 hMkHi hmNW hMKND hMktK
    BadSlotPres.refl hFresh hSim0 ht0Sp hSp hok
  have hSpT0 : StackRoom t0 2232 := ⟨by rw [ht0Sp]; exact hSp.1, by rw [ht0Sp]; exact hSp.2⟩
  have hKT0 := PnlSolventKernels.tradeNettedCore_preserves_svmPnlSolvent dData mData fBuyer fSeller argsPtr mktK t0 t'
    hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS
    (by rw [hArgs0Eq]; exact hmNW) (by rw [hArgs0Eq]; exact hMkHi)
    (by rw [hArgs0Eq]; exact hDisjMKD) (by rw [hArgs0Eq]; exact hDisjMKM)
    (by rw [hArgs0Eq]; exact hDisjMKB) (by rw [hArgs0Eq]; exact hDisjMKS) hMKValT0
    (by rw [hMktPre.1]; exact hStAct) (by rw [hMktPre.2.2.2.2.1, hMktPre.2.2.2.2.2.1]; exact hOiEq)
    (by rw [hMktPre.2.2.2.2.1, hMktPre.2.2.2.2.2.2.1]; exact hOiL)
    (by rw [hMktPre.2.2.2.2.2.1, hMktPre.2.2.2.2.2.2.2.1]; exact hOiS)
    (by rw [hMktPre.2.2.2.2.2.2.1, hMktPre.2.2.2.2.2.2.2.2.1, hMktPre.2.2.2.2.1]; exact hAdlL)
    (by rw [hMktPre.2.2.2.2.2.2.2.1, hMktPre.2.2.2.2.2.2.2.2.2.1, hMktPre.2.2.2.2.2.1]; exact hAdlS)
    hCohT0B hCohT0S ((hSanPre (Or.inl rfl)).1 hNSB) ((hSanPre (Or.inr rfl)).1 hNSS) hSpT0 hRunT0
  have hT0Bad : ∀ {f}, (f = fBuyer ∨ f = fSeller) → ∀ j < 8, slotBad mktK f s j →
      let lp := Program.legPtrAt f (UInt64.ofNat j)
      t0.readU8 (lp + LegOff.active) ≠ 0 ∧ readPubkey t0 (lp + LegOff.market) ≠ mktK := fun {f} hF j hj hB => by
    have hf : PflPtrValid f := by rcases hF with rfl | rfl; exact hfB; exact hfS
    have ⟨hActNB, hMktNB⟩ := badAddr_disj_active_market (mktK := mktK) (s0 := s) hfB hfS hBS hF hj
    have hLp := legPtrAt_spanValid hf (ofNat_lt8 hj)
    have hAeq : t0.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) =
        s.readU8 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.active) := hAgree0 _ hActNB
    have hMeq : readPubkey t0 (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) =
        readPubkey s (Program.legPtrAt f (UInt64.ofNat j) + LegOff.market) :=
      readPubkey_eq_of_memEqRange (hLp.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
        fun x hx => hAgree0 x (hMktNB x hx)
    dsimp only; rw [hAeq, hMeq]; exact ⟨hB.1, hB.2.1⟩
  rcases hKT0 with ⟨_, _, hStT', hKLT', hKST', hMidT', hOiEq', hOiL', hOiS', hAdlL', hAdlS', hSumL', hSumS', hPnl', hCohB', hCohS', hNSB', hNSS', hOthB', hOthS'⟩
  have ⟨hMktPost, hPflPost⟩ := transport_mktK_post hm hfB hfS hMFB hMFS hBS hm.1
    hSim' hBp' hOthB' hOthS' hT0Bad
  rcases hMktPre with ⟨_, hPreKL, hPreKS, hPreMid, _, _, hPreRBL, hPreRBS, _, _, hPrePool⟩
  rcases hMktPost with ⟨hPostSt, hPostKL, hPostKS, hPostMid, hPostOiL, hPostOiS, hPostRBL, hPostRBS, hPostAdlL, hPostAdlS, hPostPool⟩
  have hPreB := hSanPre (Or.inl rfl); have hPreS := hSanPre (Or.inr rfl)
  have hPostB := hPflPost (Or.inl rfl); have hPostS := hPflPost (Or.inr rfl)
  refine ⟨hK.core.memOut, hK.core.st, hPostSt.trans hStT',
    hPostKL.trans (hKLT'.trans hPreKL), hPostKS.trans (hKST'.trans hPreKS), hPostMid.trans (hMidT'.trans hPreMid),
    by rw [hPostOiL, hPostOiS]; exact hOiEq',
    by rw [hPostOiL, hPostRBL]; exact hOiL',
    by rw [hPostOiS, hPostRBS]; exact hOiS',
    by rw [hPostRBL, hPostAdlL, hPostOiL]; exact hAdlL',
    by rw [hPostRBS, hPostAdlS, hPostOiS]; exact hAdlS',
    by rw [hPostRBL, ← hPreRBL, hPostB.2.2.1, hPostS.2.2.1, ← hPreB.2.1, ← hPreS.2.1]; exact hSumL',
    by rw [hPostRBS, ← hPreRBS, hPostB.2.2.1, hPostS.2.2.1, ← hPreB.2.1, ← hPreS.2.1]; exact hSumS',
    ?_, hPostB.1 (hCohB' mktK), hPostS.1 (hCohS' mktK), hPostB.2.1 hNSB', hPostS.2.1 hNSS', hOC⟩
  rw [hPostPool, hPostKL, hPostKS, hPostB.2.2.2 SIDE_LONG, hPostS.2.2.2 SIDE_LONG,
      hPostB.2.2.2 SIDE_SHORT, hPostS.2.2.2 SIDE_SHORT,
      ← hPrePool, ← hPreKL, ← hPreKS, ← hPreB.2.2 SIDE_LONG, ← hPreS.2.2 SIDE_LONG,
      ← hPreB.2.2 SIDE_SHORT, ← hPreS.2.2 SIDE_SHORT]
  exact hPnl'

/-! ===========================================================================
    SECTION 3: OP 23 EXECUTION PREFIX, `SettleLoopFootprint`, & `commitTx` HELPERS
    =========================================================================== -/

private theorem prepMatcherOffersLoop_spec
    {sOrig : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput sOrig ACC_MEM_LO specs ixLen)
    (dex : AccountView) (progId ixPtr mktArr reqBuf ctxBuf k curSlot : Ptr)
    (hK : k.toNat ≤ 8) (hLen : 6 + k.toNat ≤ specs.length)
    (hMktArrLo : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hReqBufLo : reqBuf.toNat + 416 ≤ STACK_MEM_HI.toNat)
    (hCtxLo : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hDisjCM : ctxBuf.toNat + 56 ≤ mktArr.toNat ∨ mktArr.toNat + 64 ≤ ctxBuf.toNat)
    (hDisjCR : ctxBuf.toNat + 56 ≤ reqBuf.toNat ∨ reqBuf.toNat + 416 ≤ ctxBuf.toNat)
    (hDisjMR : mktArr.toNat + 64 ≤ reqBuf.toNat ∨ reqBuf.toNat + 416 ≤ mktArr.toNat)
    (i : UInt64) (hi : i.toNat ≤ k.toNat) (ret : Ptr) (s s' : SvmState)
    (hAccEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = sOrig.mem x)
    (hCtx0 : s.readU64 (ctxBuf + 0) = AccountView.keyPtr dex)
    (hCtx8 : s.readU64 (ctxBuf + 8) = progId)
    (hCtx16 : s.readU64 (ctxBuf + 16) = ixPtr)
    (hCtx24 : s.readU64 (ctxBuf + 24) = mktArr)
    (hCtx32 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx40 : s.readU64 (ctxBuf + 40) = k)
    (hCtx48 : s.readU64 (ctxBuf + 48) = curSlot)
    (hIxOk : ACC_MEM_LO.toNat ≤ ixPtr.toNat ∧ ixPtr.toNat + 2 + k.toNat * 18 < 2 ^ 64)
    (hProgOk : ACC_MEM_LO.toNat ≤ progId.toNat ∧ progId.toNat + 32 ≤ 2 ^ 64)
    (hDexOk : ACC_MEM_LO.toNat ≤ dex.toNat ∧ dex.toNat + 88 ≤ 2 ^ 64)
    (hPrev : ∀ j0 : Nat, j0 < i.toNat →
      let m0 := accPtr ACC_MEM_LO specs (6 + j0)
      s.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = m0 ∧
      ACC_MEM_LO.toNat ≤ m0.toNat ∧ m0.toNat + 88 + MktOff.size.toNat < 2 ^ 64)
    (hok : Program.prepMatcherOffersLoop (accPtr ACC_MEM_LO specs (6 + i.toNat)) ctxBuf i s = .ok ret s') :
    ret = accPtr ACC_MEM_LO specs (6 + k.toNat) ∧
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    AccMemUnchanged s s' ∧
    (∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) →
      (x.toNat < mktArr.toNat + i.toNat * 8 ∨ mktArr.toNat + 64 ≤ x.toNat) → s'.mem x = s.mem x) ∧
    (∀ x : UInt64, ctxBuf.toNat ≤ x.toNat → x.toNat < ctxBuf.toNat + 56 → s'.mem x = s.mem x) ∧
    (∀ j : Nat, i.toNat ≤ j → (hj : j < k.toNat) →
      let m := accPtr ACC_MEM_LO specs (6 + j)
      let hjS : 6 + j < specs.length := by omega
      (specs[6 + j]'hjS).isDup = false ∧
      (specs[6 + j]'hjS).isWritable ≠ 0 ∧
      accOwner sOrig m = readPubkey sOrig progId ∧
      sOrig.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
      sOrig.readU32 (AccountView.dataPtr m + 0) = MAGIC_MARKET ∧
      readPubkey sOrig (AccountView.dataPtr m + MktOff.dex) = accKey sOrig dex ∧
      s'.readU64 (mktArr + UInt64.ofNat (j * 8)) = m ∧
      (let mode := sOrig.readU8 (ixPtr + UInt64.ofNat (2 + j * 18))
       (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧
       0 < (sOrig.readU64 (ixPtr + UInt64.ofNat (2 + j * 18) + 2)).toNat) ∧
      (∀ j0 : Nat, j0 < j →
        sOrig.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j0)) + MktOff.marketId) ≠
        sOrig.readU64 (AccountView.dataPtr m + MktOff.marketId))) := by
  have hHiLt := STACK_MEM_HI.toNat_lt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold Program.prepMatcherOffersLoop at hok
  by_cases hLt8 : i < MAX_LEGS
  · simp only [hLt8, ↓reduceDIte] at hok
    have hok := bind_loadU64_ok hok; rw [hCtx40] at hok
    by_cases hLtK : i < k
    · simp only [hLtK, ↓reduceIte] at hok
      have hiLtK : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hLtK
      have hiS : 6 + i.toNat < specs.length := by omega
      let m := accPtr ACC_MEM_LO specs (6 + i.toNat)
      have hok := bind_loadU64_ok hok; rw [hCtx0] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx8] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx16] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx24] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx32] at hok
      have hok := bind_rawLoadU8_ok hok
      have ⟨hNdB, hok⟩ := bind_require_ok hok
      have hSlotLo : ACC_MEM_LO.toNat ≤ m.toNat := by rw [hv.accPtr_toNat (Nat.le_of_lt hiS)]; have := hv.aboveAccLo; omega
      have hNd : (specs[6 + i.toNat]'hiS).isDup = false :=
        nonDup_of_marker_on_validInput hv hiS (by rw [← hAccEq m hSlotLo]; exact beq_iff_eq.mp hNdB)
      have hV := hv.slotsValid (6 + i.toNat) hiS
      unfold ValidAccSlot at hV; simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hV
      obtain ⟨_, _, hSlotNW⟩ := validSlot_nonDup_bounds hv hiS hNd
      change m.toNat + 88 + (specs[6 + i.toNat]'hiS).dataLen.toNat + 10240 < 2 ^ 64 at hSlotNW
      have hEqRd64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → s.readU64 p = sOrig.readU64 p :=
        fun p h1 h2 => readU64_eq_of_memEqRange h2 fun x hx => hAccEq x (by unfold inSpan at hx; omega)
      have hEqPk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey s p = readPubkey sOrig p :=
        fun p h1 h2 => readPubkey_eq_of_memEqRange h2 fun x hx => hAccEq x (by unfold inSpan at hx; omega)
      rcases bind_pureM_ok (pureM_prog_requireWritable _) hok with ⟨_, hWrtOk, hok⟩
      have hWrt : (specs[6 + i.toNat]'hiS).isWritable ≠ 0 := fun h0 => by
        have hW := ((prog_requireWritable_ok_iff _ _ _).mp hWrtOk).1
        have h2 : (m + ABI.accIsWritableOffset).toNat = m.toNat + 2 := u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
        exact hW ((hAccEq (m + ABI.accIsWritableOffset) (by omega)).trans (hV.2.2.1.trans h0))
      rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hok with ⟨_, hCh, hok⟩
      rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp hCh with ⟨hOwnS, hLenS, hMagS, _⟩
      have hOwnPtr : (AccountView.ownerPtr m).toNat = m.toNat + 40 := ownerPtr_toNat_of_lt (by omega)
      have hDL80 : (m + ABI.accDataLenOffset).toNat = m.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hDP88 : (AccountView.dataPtr m).toNat = m.toNat + 88 := dataPtr_toNat_of_lt (by omega)
      have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hOwnEq : accOwner sOrig m = readPubkey sOrig progId := by
        unfold accOwner; rw [← hEqPk (AccountView.ownerPtr m) (by omega) (by omega)]; exact hOwnS.trans (hEqPk _ hProgOk.1 hProgOk.2)
      have hLenEq : sOrig.readU64 (m + ABI.accDataLenOffset) = MktOff.size := by rw [← hEqRd64 _ (by omega) (by omega)]; exact hLenS
      have hMagEq : sOrig.readU32 (AccountView.dataPtr m + 0) = MAGIC_MARKET := by
        rw [← readU32_eq_of_memEqRange (s1 := s) (s2 := sOrig) (by rw [u64_add_0]; omega) fun x hx =>
          hAccEq x (by unfold inSpan at hx; rw [u64_add_0] at hx; omega)]; exact hMagS
      have hSpecDL : (specs[6 + i.toNat]'hiS).dataLen = MktOff.size := by rw [← hV.2.2.2.2.2.2.2.1]; exact hLenEq
      have hMktNW : m.toNat + 88 + MktOff.size.toNat < 2 ^ 64 := by rw [← hSpecDL]; omega
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, hDexOkM, hok⟩
      have hDexEq : readPubkey sOrig (AccountView.dataPtr m + MktOff.dex) = accKey sOrig dex := by
        have hS := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hDexOkM).1
        have hKD : (AccountView.keyPtr dex).toNat = dex.toNat + 8 := keyPtr_toNat_of_lt (by omega)
        have hMD : (AccountView.dataPtr m + MktOff.dex).toNat = m.toNat + 88 + MktOff.dex.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hDP88]; have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 464 := rfl; omega), hDP88]
        unfold accKey
        rw [← hEqPk _ (by omega) (by have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 464 := rfl; omega), ← hS, hEqPk _ (by omega) (by omega)]
      have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sDist, hDistOk, hok⟩
      have ⟨_, hDistMid⟩ := checkDistinctMarketIdLoop_spec mktArr _ 0 i s sDist (by omega) hDistOk
      subst sDist
      have hDistMidOrig : ∀ j0 : Nat, j0 < i.toNat →
          sOrig.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j0)) + MktOff.marketId) ≠
          sOrig.readU64 (AccountView.dataPtr m + MktOff.marketId) := fun j0 hj0 => by
        have ⟨hArr0, hLo0, hNW0⟩ := hPrev j0 hj0
        have hNeS := hDistMid j0 (Nat.zero_le _) hj0; rw [hArr0] at hNeS
        have hMktSz : MktOff.size.toNat = 464 := rfl; have hMidOff : MktOff.marketId.toNat = 8 := rfl
        have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs (6 + j0)) (by omega)
        have hDPi := dataPtr_toNat_of_lt (a := m) (by omega)
        have hM0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j0)) + MktOff.marketId).toNat = (accPtr ACC_MEM_LO specs (6 + j0)).toNat + 88 + 8 := by
          rw [u64_add_toNat_noWrap (by rw [hDP0]; omega), hDP0, hMidOff]
        have hMi : (AccountView.dataPtr m + MktOff.marketId).toNat = m.toNat + 88 + 8 := by
          rw [u64_add_toNat_noWrap (by rw [hDPi]; omega), hDPi, hMidOff]
        rw [← hEqRd64 _ (by omega) (by omega), ← hEqRd64 _ (by omega) (by omega)]; exact hNeS
      have hi8 : (i * 8).toNat = i.toNat * 8 := by
        rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hMktI : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by rw [u64_add_toNat_noWrap (by rw [hi8]; omega), hi8]
      obtain ⟨s1, hok, sp1, cp1, id1, rMktI, mMktI⟩ := storeU64_bind_step (by omega) hok
      have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have ⟨hModeQty, hok⟩ := bind_require_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have hi48 : (i * 48).toNat = i.toNat * 48 := by
        rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hROff : (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 := by
        have h32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
        rw [u64_add_toNat_noWrap (by omega), h32, hi48]
      have hROffAdd : ∀ c : UInt64, c.toNat ≤ 48 → (reqBuf + 32 + i * 48 + c).toNat = reqBuf.toNat + 32 + i.toNat * 48 + c.toNat :=
        fun c hc => by rw [u64_add_toNat_noWrap (by omega), hROff]
      obtain ⟨s2, hok, sp2, cp2, id2, _, m2⟩ := storeU8_bind_step hok
      obtain ⟨s3, hok, sp3, cp3, id3, _, m3⟩ := storeU8_bind_step hok
      obtain ⟨s4, hok, sp4, cp4, id4, _, m4⟩ := storeU8_bind_step hok
      obtain ⟨s5, hok, sp5, cp5, id5, _, m5⟩ := storeU64_bind_step (by rw [hROffAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega) hok
      obtain ⟨s6, hok, sp6, cp6, id6, _, m6⟩ := storeU64_bind_step (by rw [hROffAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega) hok
      obtain ⟨s7, hok, sp7, cp7, id7, _, m7⟩ := storeU64_bind_step (by rw [hROffAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) hok
      have hok := bind_loadU64_ok hok
      obtain ⟨s8, hok, sp8, cp8, id8, _, m8⟩ := storeU64_bind_step (by rw [hROffAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      obtain ⟨s9, hok, sp9, cp9, id9, _, m9⟩ := storeU64_bind_step (by rw [hROffAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) hok
      have hS9Frame : ∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) → s9.mem x = s1.mem x := fun x hx => by
        have h0n : (0 : UInt64).toNat = 0 := rfl; have h1n : (1 : UInt64).toNat = 1 := rfl
        have h2n : (2 : UInt64).toNat = 2 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
        have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
        have h32n : (32 : UInt64).toNat = 32 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl
        rw [m9 x (by unfold inSpanNat; rw [hROffAdd 40 (by decide)]; omega),
            m8 x (by unfold inSpanNat; rw [hROffAdd 32 (by decide)]; omega),
            m7 x (by unfold inSpanNat; rw [hROffAdd 24 (by decide)]; omega),
            m6 x (by unfold inSpanNat; rw [hROffAdd 16 (by decide)]; omega),
            m5 x (by unfold inSpanNat; rw [hROffAdd 8 (by decide)]; omega),
            m4 x (fun h => by have := congrArg UInt64.toNat h; rw [hROffAdd 2 (by decide)] at this; omega),
            m3 x (fun h => by have := congrArg UInt64.toNat h; rw [hROffAdd 1 (by decide)] at this; omega),
            m2 x (fun h => by have := congrArg UInt64.toNat h; rw [hROffAdd 0 (by decide)] at this; omega)]
      have hS9Acc : AccMemUnchanged s s9 := fun x hx => by rw [hS9Frame x (Or.inr (by omega)), mMktI x (by unfold inSpanNat; omega)]
      have hS9Orig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s9.mem x = sOrig.mem x := fun x hx => (hS9Acc x (by omega)).trans (hAccEq x hx)
      rw [bind_ok_iff] at hok; rcases hok with ⟨nxt, s10, hNxt, hok⟩
      have hs10 : s10 = s9 := PureM.nextCursor m s9 nxt s10 hNxt; subst s10
      have hNxtEq : nxt = accPtr ACC_MEM_LO specs (6 + (i + 1).toNat) := by
        have hNxtOrig : AccountView.nextCursor m sOrig = .ok (accPtr ACC_MEM_LO specs (6 + i.toNat + 1)) sOrig := hv.nextCursor_at hiS
        rw [nextCursor_ok_iff] at hNxt hNxtOrig
        have hEqU8 : s9.readU8 m = sOrig.readU8 m := hS9Orig m hSlotLo
        have hEqDL : s9.readU64 (m + ABI.accDataLenOffset) = sOrig.readU64 (m + ABI.accDataLenOffset) := readU64_eq_of_mem_eq fun o ho => by
          have h80 : (m + ABI.accDataLenOffset).toNat = m.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
          exact hS9Orig _ (by rw [u64_add_ofNat_toNat_noWrap (by omega), h80]; omega)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
        rw [hi1, ← Nat.add_assoc, hNxt.2, hEqU8, hEqDL, ← hNxtOrig.2]
      subst hNxtEq
      have hS9Ctx : ∀ x : UInt64, ctxBuf.toNat ≤ x.toNat → x.toNat < ctxBuf.toNat + 56 → s9.mem x = s.mem x := fun x hx1 hx2 => by
        rw [hS9Frame x (by rcases hDisjCR with h | h <;> omega), mMktI x (by unfold inSpanNat; rcases hDisjCM with h | h <;> omega)]
      have hCtxRd : ∀ o : UInt64, o.toNat + 8 ≤ 56 → s9.readU64 (ctxBuf + o) = s.readU64 (ctxBuf + o) := fun o ho =>
        readU64_eq_of_mem_eq fun b hb => hS9Ctx _ (by rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega)
          (by rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      have hPrev9 : ∀ j0 : Nat, j0 < (i + 1).toNat →
          let m0 := accPtr ACC_MEM_LO specs (6 + j0)
          s9.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = m0 ∧
          ACC_MEM_LO.toNat ≤ m0.toNat ∧ m0.toNat + 88 + MktOff.size.toNat < 2 ^ 64 := fun j0 hj0 => by
        by_cases hEqJ : j0 = i.toNat
        · subst hEqJ
          have hOf : UInt64.ofNat (i.toNat * 8) = i * 8 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hi8])
          have hRd9 : s9.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = m := by
            rw [hOf]; exact (readU64_eq_of_mem_eq fun b hb => hS9Frame _ (by rw [u64_add_ofNat_toNat_noWrap (by omega), hMktI]; rcases hDisjMR with h | h <;> omega)).trans rMktI
          exact ⟨hRd9, hSlotLo, hMktNW⟩
        · have hj0Lt : j0 < i.toNat := by omega
          have ⟨hArr0, hLo0, hNW0⟩ := hPrev j0 hj0Lt
          have hRd9 : s9.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = s.readU64 (mktArr + UInt64.ofNat (j0 * 8)) := readU64_eq_of_mem_eq fun b hb => by
            have hA : (mktArr + UInt64.ofNat (j0 * 8) + UInt64.ofNat b).toNat = mktArr.toNat + j0 * 8 + b := by
              rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega), u64_add_ofNat_toNat_noWrap (by omega)]
            rw [hS9Frame _ (by rcases hDisjMR with h | h <;> omega), mMktI _ (by unfold inSpanNat; omega)]
          exact ⟨hRd9.trans hArr0, hLo0, hNW0⟩
      have hRec := prepMatcherOffersLoop_spec hv dex progId ixPtr mktArr reqBuf ctxBuf k curSlot
        hK hLen hMktArrLo hReqBufLo hCtxLo hDisjCM hDisjCR hDisjMR
        (i + 1) (by omega) ret s9 s' hS9Orig
        ((hCtxRd 0 (by decide)).trans hCtx0) ((hCtxRd 8 (by decide)).trans hCtx8)
        ((hCtxRd 16 (by decide)).trans hCtx16) ((hCtxRd 24 (by decide)).trans hCtx24)
        ((hCtxRd 32 (by decide)).trans hCtx32) ((hCtxRd 40 (by decide)).trans hCtx40)
        ((hCtxRd 48 (by decide)).trans hCtx48) hIxOk hProgOk hDexOk hPrev9 hok
      rcases hRec with ⟨hRet, hSpR, hCpR, hIdR, hAccR, hReqR, hCtxR, hAllR⟩
      have hSp9 : s9.stackSp = s.stackSp := sp9.trans (sp8.trans (sp7.trans (sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1)))))))
      have hCp9 : s9.cpiHandler = s.cpiHandler := cp9.trans (cp8.trans (cp7.trans (cp6.trans (cp5.trans (cp4.trans (cp3.trans (cp2.trans cp1)))))))
      have hId9 : s9.callerProgramId = s.callerProgramId := id9.trans (id8.trans (id7.trans (id6.trans (id5.trans (id4.trans (id3.trans (id2.trans id1)))))))
      refine ⟨hRet, hSpR.trans hSp9, hCpR.trans hCp9, hIdR.trans hId9,
        fun x hx => (hAccR x hx).trans (hS9Acc x hx),
        fun x hx1 hx2 => (hReqR x hx1 (by rw [hi1]; omega)).trans ((hS9Frame x hx1).trans (mMktI x (by unfold inSpanNat; omega))),
        fun x hx1 hx2 => (hCtxR x hx1 hx2).trans (hS9Ctx x hx1 hx2), fun j hj1 hj2 => ?_⟩
      by_cases hEqJ : j = i.toNat
      · subst hEqJ
        have hMktEq : s'.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = m := by
          have hOf : UInt64.ofNat (i.toNat * 8) = i * 8 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hi8])
          rw [hOf]
          have hRd9 : s9.readU64 (mktArr + i * 8) = m :=
            (readU64_eq_of_mem_eq fun b hb => hS9Frame _ (by rw [u64_add_ofNat_toNat_noWrap (by omega), hMktI]; rcases hDisjMR with h | h <;> omega)).trans rMktI
          have hRdS' : s'.readU64 (mktArr + i * 8) = s9.readU64 (mktArr + i * 8) := readU64_eq_of_mem_eq fun b hb => by
            have hA : (mktArr + i * 8 + UInt64.ofNat b).toNat = mktArr.toNat + i.toNat * 8 + b := by rw [u64_add_ofNat_toNat_noWrap (by omega), hMktI]
            exact hReqR _ (by rcases hDisjMR with h | h <;> omega) (Or.inl (by rw [hi1]; omega))
          exact hRdS'.trans hRd9
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hModeQty
        have hIxOff : (2 + i * 18).toNat = 2 + i.toNat * 18 := by
          have h18 : (i * 18).toNat = i.toNat * 18 := by rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega), show (2 : UInt64).toNat = 2 from rfl, h18]
        have hIxOf : UInt64.ofNat (2 + i.toNat * 18) = 2 + i * 18 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hIxOff])
        have hModeOrig : sOrig.readU8 (ixPtr + UInt64.ofNat (2 + i.toNat * 18)) = s1.readU8 (ixPtr + (2 + i * 18)) := by
          rw [hIxOf]; unfold SvmState.readU8
          have hP : (ixPtr + (2 + i * 18)).toNat = ixPtr.toNat + 2 + i.toNat * 18 := by rw [u64_add_toNat_noWrap (by omega), hIxOff]; omega
          rw [mMktI _ (by unfold inSpanNat; omega), hAccEq _ (by omega)]
        have hQtyOrig : sOrig.readU64 (ixPtr + UInt64.ofNat (2 + i.toNat * 18) + 2) = s1.readU64 (ixPtr + (2 + i * 18 + 2)) := by
          rw [hIxOf, u64_add_assoc]
          have hP : (ixPtr + (2 + i * 18 + 2)).toNat = ixPtr.toNat + 2 + i.toNat * 18 + 2 := by
            have hA : (2 + i * 18 + 2).toNat = 2 + i.toNat * 18 + 2 := by
              rw [u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega), hIxOff, show (2 : UInt64).toNat = 2 from rfl]
            rw [u64_add_toNat_noWrap (by omega), hA]; omega
          apply readU64_eq_of_mem_eq; intro b hb
          have hB : (ixPtr + (2 + i * 18 + 2) + UInt64.ofNat b).toNat = ixPtr.toNat + 2 + i.toNat * 18 + 2 + b := by rw [u64_add_ofNat_toNat_noWrap (by omega), hP]
          rw [mMktI _ (by unfold inSpanNat; omega), hAccEq _ (by omega)]
        refine ⟨hNd, hWrt, hOwnEq, hLenEq, hMagEq, hDexEq, hMktEq, ⟨?_, ?_⟩, hDistMidOrig⟩
        · rw [hModeOrig]; rcases hModeQty.1 with (h0 | h1') | h4; exact Or.inl h0; exact Or.inr (Or.inl h1'); exact Or.inr (Or.inr h4)
        · rw [hQtyOrig]; exact UInt64.lt_iff_toNat_lt.mp hModeQty.2
      · exact hAllR j (by rw [hi1]; omega) hj2
    · simp only [hLtK, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
      have hEqIK : i.toNat = k.toNat := by have hNotLt : ¬ i.toNat < k.toNat := fun h => hLtK (UInt64.lt_iff_toNat_lt.mpr h); omega
      rw [hEqIK]; exact ⟨rfl, rfl, rfl, rfl, memEqOutside_refl _ _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun j hj1 hj2 => by omega⟩
  · simp only [hLt8, ↓reduceDIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    have hEqIK : i.toNat = k.toNat := by have hNotLt : ¬ i.toNat < 8 := fun h => hLt8 (UInt64.lt_iff_toNat_lt.mpr h); omega
    rw [hEqIK]; exact ⟨rfl, rfl, rfl, rfl, memEqOutside_refl _ _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun j hj1 hj2 => by omega⟩
termination_by (MAX_LEGS.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hLt8
  have h8 : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  have _hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem op23_post_cpi_setup
    {sCpi sPost : SvmState} {mcData pidPtr mktArr ixPtr ctxBuf k afterMkt trailCnt dData fT fL expSeq : Ptr}
    (hCtxBufVal : ctxBuf = STACK_MEM_HI - 576)
    (hCpiSp : sCpi.stackSp = ctxBuf - 256)
    (hRest : (do
      Program.validateMatcherHeader mcData expSeq
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pidPtr; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 k
      storeU64 freshCtx 24 afterMkt; storeU64 freshCtx 32 trailCnt
      let argsBuf ← stackAlloc 40; storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 ixPtr; storeU64 ctxBuf 8 mktArr; storeU64 ctxBuf 16 mcData
      storeU64 ctxBuf 24 k; storeU64 ctxBuf 32 argsBuf
      Program.settleMatcherOffersLoop dData fT fL ctxBuf 0) sCpi = .ok () sPost) :
    ∃ sf13 : SvmState,
      sCpi.readU32 (mcData + 0) = MAGIC_MRET ∧
      sf13.stackSp = STACK_MEM_HI - 912 ∧
      (∀ x : UInt64, 0x300000000 - 520 ≤ x.toNat → sf13.mem x = sCpi.mem x) ∧
      sf13.readU64 (ctxBuf + 0) = ixPtr ∧ sf13.readU64 (ctxBuf + 8) = mktArr ∧
      sf13.readU64 (ctxBuf + 16) = mcData ∧ sf13.readU64 (ctxBuf + 24) = k ∧
      sf13.readU64 (ctxBuf + 32) = STACK_MEM_HI - 912 ∧
      sf13.readU64 ((STACK_MEM_HI - 912) + 32) = STACK_MEM_HI - 872 ∧
      sf13.readU64 ((STACK_MEM_HI - 872) + 0) = pidPtr ∧
      sf13.readU64 ((STACK_MEM_HI - 872) + 8) = mktArr ∧
      sf13.readU64 ((STACK_MEM_HI - 872) + 16) = k ∧
      sf13.readU64 ((STACK_MEM_HI - 872) + 24) = afterMkt ∧
      sf13.readU64 ((STACK_MEM_HI - 872) + 32) = trailCnt ∧
      Program.settleMatcherOffersLoop dData fT fL ctxBuf 0 sf13 = .ok () sPost := by
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sVal, hValH, hRest⟩
  rcases kernel_validateMatcherHeader_spec _ _ sCpi sVal hValH with ⟨hsVal, hMcMagCpi, _, _⟩; subst sVal
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨freshCtx, sf1, hAf1, hRest⟩
  rw [stackAlloc_ok_iff] at hAf1; rcases hAf1 with ⟨hFreshEq, hsf1⟩
  have hFreshVal : freshCtx = STACK_MEM_HI - 872 := by rw [hFreshEq, hCpiSp, hCtxBufVal]; decide
  have hFreshNat : freshCtx.toNat = 0x300000000 - 872 := by rw [hFreshVal]; decide
  have hCtxNat : ctxBuf.toNat = 0x300000000 - 576 := by rw [hCtxBufVal]; decide
  have hFreshAdd : ∀ c : UInt64, c.toNat ≤ 40 → (freshCtx + c).toNat = (0x300000000 - 872) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hFreshNat]
  have hCtxAdd : ∀ c : UInt64, c.toNat ≤ 56 → (ctxBuf + c).toNat = (0x300000000 - 576) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hCtxNat]
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf2, hf2, hRest⟩; rw [storeU64_ok_iff] at hf2
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf3, hf3, hRest⟩; rw [storeU64_ok_iff] at hf3
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf4, hf4, hRest⟩; rw [storeU64_ok_iff] at hf4
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf5, hf5, hRest⟩; rw [storeU64_ok_iff] at hf5
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf6, hf6, hRest⟩; rw [storeU64_ok_iff] at hf6
  have hSf6Sp : sf6.stackSp = freshCtx := by rw [hf6, hf5, hf4, hf3, hf2, hsf1]; rfl
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨argsBuf, sf7, hAf7, hRest⟩
  rw [stackAlloc_ok_iff] at hAf7; rcases hAf7 with ⟨hArgsEq, hsf7⟩
  have hArgsVal : argsBuf = STACK_MEM_HI - 912 := by rw [hArgsEq, hSf6Sp, hFreshVal]; decide
  have hArgsNat : argsBuf.toNat = 0x300000000 - 912 := by rw [hArgsVal]; decide
  have hArgsAdd : ∀ c : UInt64, c.toNat ≤ 40 → (argsBuf + c).toNat = (0x300000000 - 912) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hArgsNat]
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf8, hf8, hRest⟩; rw [storeU64_ok_iff] at hf8
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf9, hf9, hRest⟩; rw [storeU64_ok_iff] at hf9
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf10, hf10, hRest⟩; rw [storeU64_ok_iff] at hf10
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf11, hf11, hRest⟩; rw [storeU64_ok_iff] at hf11
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf12, hf12, hRest⟩; rw [storeU64_ok_iff] at hf12
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf13, hf13, hRest⟩; rw [storeU64_ok_iff] at hf13
  have hW64O : ∀ {st st' : SvmState} (base o v : UInt64), (base + o).toNat + 8 ≤ 2 ^ 64 → st' = st.writeU64 (base + o) v →
      ∀ x : UInt64, (x.toNat < (base + o).toNat ∨ (base + o).toNat + 8 ≤ x.toNat) → st'.mem x = st.mem x := fun base o v hnw h x hx => by
    rw [h]; exact mem_writeU64_outside_span _ _ x _ hnw (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hCtxM : ∀ (stA stB : SvmState) (o v x : UInt64), o.toNat ≤ 48 → stB = stA.writeU64 (ctxBuf + o) v →
      (x.toNat < 0x300000000 - 576 + o.toNat ∨ 0x300000000 - 576 + o.toNat + 8 ≤ x.toNat) → stB.mem x = stA.mem x := fun stA stB o v x ho h hx =>
    hW64O ctxBuf o v (by rw [hCtxAdd o (by omega)]; omega) h x (by rw [hCtxAdd o (by omega)]; omega)
  have hFreshM : ∀ (stA stB : SvmState) (o v x : UInt64), o.toNat ≤ 32 → stB = stA.writeU64 (freshCtx + o) v →
      (x.toNat < 0x300000000 - 872 + o.toNat ∨ 0x300000000 - 872 + o.toNat + 8 ≤ x.toNat) → stB.mem x = stA.mem x := fun stA stB o v x ho h hx =>
    hW64O freshCtx o v (by rw [hFreshAdd o (by omega)]; omega) h x (by rw [hFreshAdd o (by omega)]; omega)
  have hRdRange : ∀ (base o : UInt64) (_ : (base + o).toNat + 8 ≤ 2 ^ 64) (stA stB : SvmState),
      (∀ x : UInt64, (base + o).toNat ≤ x.toNat → x.toNat < (base + o).toNat + 8 → stA.mem x = stB.mem x) →
      stA.readU64 (base + o) = stB.readU64 (base + o) := fun base o hnw _ _ hEq =>
    readU64_eq_of_memEqRange hnw fun x hx => hEq x hx.1 (by have := hx.2; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hCtxRd := fun o ho => hRdRange ctxBuf o (by rw [hCtxAdd o (by omega)]; omega)
  have hArgs32Eq : sf13.readU64 (argsBuf + 32) = freshCtx := by
    refine (hRdRange argsBuf 32 (by rw [hArgsAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) _ sf8 fun x hx1 hx2 => ?_).trans (by rw [hf8]; exact SvmState.readU64_writeU64_same ..)
    rw [hArgsAdd 32 (by decide)] at hx1 hx2; have : (32 : UInt64).toNat = 32 := rfl
    rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega),
        hCtxM _ _ 16 _ x (by decide) hf11 (by omega), hCtxM _ _ 8 _ x (by decide) hf10 (by omega),
        hCtxM _ _ 0 _ x (by decide) hf9 (by omega)]
  have hFreshRd : ∀ (o v : UInt64) (ho : o.toNat ≤ 32) (stPrev stWrite : SvmState),
      stWrite = stPrev.writeU64 (freshCtx + o) v →
      (∀ x : UInt64, (freshCtx + o).toNat ≤ x.toNat → x.toNat < (freshCtx + o).toNat + 8 → sf13.mem x = stWrite.mem x) →
      sf13.readU64 (freshCtx + o) = v := fun o v ho _ _ hw hEq =>
    (hRdRange freshCtx o (by rw [hFreshAdd o (by omega)]; omega) _ _ hEq).trans (by rw [hw]; exact SvmState.readU64_writeU64_same ..)
  have hSf13ToSf6 : ∀ x : UInt64, 0x300000000 - 872 ≤ x.toNat → x.toNat < 0x300000000 - 576 → sf13.mem x = sf6.mem x := fun x hx1 hx2 => by
    have h32n : (32 : UInt64).toNat = 32 := rfl
    rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega),
        hCtxM _ _ 16 _ x (by decide) hf11 (by omega), hCtxM _ _ 8 _ x (by decide) hf10 (by omega),
        hCtxM _ _ 0 _ x (by decide) hf9 (by omega),
        hW64O argsBuf 32 _ (by rw [hArgsAdd 32 (by decide)]; omega) hf8 x (by rw [hArgsAdd 32 (by decide)]; omega),
        show sf7.mem = sf6.mem from by rw [hsf7]]
  have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  have hF0 : sf13.readU64 (freshCtx + 0) = pidPtr := by
    refine hFreshRd 0 pidPtr (by decide) sf1 sf2 hf2 fun x hx1 hx2 => ?_
    rw [hFreshAdd 0 (by decide)] at hx1 hx2
    rw [hSf13ToSf6 x (by omega) (by omega), hFreshM _ _ 32 _ x (by decide) hf6 (by omega), hFreshM _ _ 24 _ x (by decide) hf5 (by omega),
        hFreshM _ _ 16 _ x (by decide) hf4 (by omega), hFreshM _ _ 8 _ x (by decide) hf3 (by omega)]
  have hF8 : sf13.readU64 (freshCtx + 8) = mktArr := by
    refine hFreshRd 8 mktArr (by decide) sf2 sf3 hf3 fun x hx1 hx2 => ?_
    rw [hFreshAdd 8 (by decide)] at hx1 hx2
    rw [hSf13ToSf6 x (by omega) (by omega), hFreshM _ _ 32 _ x (by decide) hf6 (by omega), hFreshM _ _ 24 _ x (by decide) hf5 (by omega),
        hFreshM _ _ 16 _ x (by decide) hf4 (by omega)]
  have hF16 : sf13.readU64 (freshCtx + 16) = k := by
    refine hFreshRd 16 k (by decide) sf3 sf4 hf4 fun x hx1 hx2 => ?_
    rw [hFreshAdd 16 (by decide)] at hx1 hx2
    rw [hSf13ToSf6 x (by omega) (by omega), hFreshM _ _ 32 _ x (by decide) hf6 (by omega), hFreshM _ _ 24 _ x (by decide) hf5 (by omega)]
  have hF24 : sf13.readU64 (freshCtx + 24) = afterMkt := by
    refine hFreshRd 24 afterMkt (by decide) sf4 sf5 hf5 fun x hx1 hx2 => ?_
    rw [hFreshAdd 24 (by decide)] at hx1 hx2
    rw [hSf13ToSf6 x (by omega) (by omega), hFreshM _ _ 32 _ x (by decide) hf6 (by omega)]
  have hF32 : sf13.readU64 (freshCtx + 32) = trailCnt := by
    refine hFreshRd 32 trailCnt (by decide) sf5 sf6 hf6 fun x hx1 hx2 => ?_
    rw [hFreshAdd 32 (by decide)] at hx1 hx2; exact hSf13ToSf6 x (by omega) (by omega)
  refine ⟨sf13, hMcMagCpi, by rw [hf13, hf12, hf11, hf10, hf9, hf8, hsf7]; exact hArgsVal, (fun x hx => by
    have h7m : sf7.mem = sf6.mem := by rw [hsf7]
    have h1m : sf1.mem = sCpi.mem := by rw [hsf1]
    rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega),
        hCtxM _ _ 16 _ x (by decide) hf11 (by omega), hCtxM _ _ 8 _ x (by decide) hf10 (by omega),
        hCtxM _ _ 0 _ x (by decide) hf9 (by omega), hW64O argsBuf 32 _ (by rw [hArgsAdd 32 (by decide)]; omega) hf8 x (by rw [hArgsAdd 32 (by decide)]; omega),
        h7m, hFreshM _ _ 32 _ x (by decide) hf6 (by omega), hFreshM _ _ 24 _ x (by decide) hf5 (by omega),
        hFreshM _ _ 16 _ x (by decide) hf4 (by omega), hFreshM _ _ 8 _ x (by decide) hf3 (by omega),
        hFreshM _ _ 0 _ x (by decide) hf2 (by omega), h1m]),
    (hCtxRd 0 (by decide) _ sf9 fun x hx1 hx2 => by rw [hCtxAdd 0 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega), hCtxM _ _ 16 _ x (by decide) hf11 (by omega), hCtxM _ _ 8 _ x (by decide) hf10 (by omega)]).trans (by rw [hf9]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd 8 (by decide) _ sf10 fun x hx1 hx2 => by rw [hCtxAdd 8 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega), hCtxM _ _ 16 _ x (by decide) hf11 (by omega)]).trans (by rw [hf10]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd 16 (by decide) _ sf11 fun x hx1 hx2 => by rw [hCtxAdd 16 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega)]).trans (by rw [hf11]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd 24 (by decide) _ sf12 fun x hx1 hx2 => by rw [hCtxAdd 24 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega)]).trans (by rw [hf12]; exact SvmState.readU64_writeU64_same ..),
    by rw [hf13, SvmState.readU64_writeU64_same, hArgsVal],
    by rw [← hArgsVal, hArgs32Eq, hFreshVal],
    by rw [← hFreshVal]; exact hF0,
    by rw [← hFreshVal]; exact hF8,
    by rw [← hFreshVal]; exact hF16,
    by rw [← hFreshVal]; exact hF24,
    by rw [← hFreshVal]; exact hF32,
    hRest⟩

private theorem op23_req_ctx_setup {α : Type}
    {s sClk sPost : SvmState} {hCpi : VerifyCpiHandler}
    {k8 : UInt8} {k curSlot lpData reqSeq dexKeyPtr pidPtr ixPtr : Ptr} {cont : Ptr → Ptr → Ptr → SolanaM α} {r : α}
    (hClkSp : sClk.stackSp = STACK_MEM_HI - 40) (hClkCpi : sClk.cpiHandler = hCpi)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = s.mem x)
    (hOk : (do
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2
      storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← loadU64 lpData PflOff.capital)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 reqSeq
      storeU64 ctxBuf 0 dexKeyPtr
      storeU64 ctxBuf 8 pidPtr
      storeU64 ctxBuf 16 ixPtr
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k
      storeU64 ctxBuf 48 curSlot
      cont mktArr reqBuf ctxBuf) sClk = .ok r sPost) :
    let mktArr : Ptr := STACK_MEM_HI - 104
    let reqBuf : Ptr := STACK_MEM_HI - 520
    let ctxBuf : Ptr := STACK_MEM_HI - 576
    ∃ st12 : SvmState,
      st12.stackSp = ctxBuf ∧ st12.cpiHandler = hCpi ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = s.mem x) ∧
      st12.mem reqBuf = 2 ∧
      st12.readU64 (ctxBuf + 0) = dexKeyPtr ∧ st12.readU64 (ctxBuf + 8) = pidPtr ∧
      st12.readU64 (ctxBuf + 16) = ixPtr ∧ st12.readU64 (ctxBuf + 24) = mktArr ∧
      st12.readU64 (ctxBuf + 32) = reqBuf ∧ st12.readU64 (ctxBuf + 40) = k ∧
      st12.readU64 (ctxBuf + 48) = curSlot ∧ cont mktArr reqBuf ctxBuf st12 = .ok r sPost := by
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨mktArr, sa1, hA1, hOk⟩; rw [stackAlloc_ok_iff] at hA1; rcases hA1 with ⟨hMktArrEq, hsa1⟩
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨reqBuf, sa2, hA2, hOk⟩; rw [stackAlloc_ok_iff] at hA2; rcases hA2 with ⟨hReqBufEq, hsa2⟩
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨ctxBuf, sa3, hA3, hOk⟩; rw [stackAlloc_ok_iff] at hA3; rcases hA3 with ⟨hCtxBufEq, hsa3⟩
  have hMktArrVal : mktArr = STACK_MEM_HI - 104 := by rw [hMktArrEq, hClkSp]; decide
  have hReqBufVal : reqBuf = STACK_MEM_HI - 520 := by rw [hReqBufEq, hsa1]; dsimp only; rw [hMktArrVal]; decide
  have hCtxBufVal : ctxBuf = STACK_MEM_HI - 576 := by rw [hCtxBufEq, hsa2]; dsimp only; rw [hReqBufVal]; decide
  subst hMktArrVal hReqBufVal hCtxBufVal
  have hReqBufNat : (STACK_MEM_HI - 520).toNat = 0x300000000 - 520 := by decide
  have hCtxBufNat : (STACK_MEM_HI - 576).toNat = 0x300000000 - 576 := by decide
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hReqAdd : ∀ c : UInt64, c.toNat ≤ 32 → (STACK_MEM_HI - 520 + c).toNat = (0x300000000 - 520) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hReqBufNat]
  have hCtxAdd : ∀ c : UInt64, c.toNat ≤ 56 → (STACK_MEM_HI - 576 + c).toNat = (0x300000000 - 576) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hCtxBufNat]
  have hW64O : ∀ {st st' : SvmState} (base o v : UInt64), (base + o).toNat + 8 ≤ 2 ^ 64 → st' = st.writeU64 (base + o) v →
      ∀ x : UInt64, (x.toNat < (base + o).toNat ∨ (base + o).toNat + 8 ≤ x.toNat) → st'.mem x = st.mem x := fun base o v hnw h x hx => by
    rw [h]; exact mem_writeU64_outside_span _ _ x _ hnw (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st1, h1, hOk⟩; rw [storeU8_ok_iff] at h1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st2, h2, hOk⟩; rw [storeU8_ok_iff] at h2
  have hOk := bind_loadU64_ok hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st3, h3, hOk⟩; rw [storeU64_ok_iff] at h3
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st4, h4, hOk⟩; rw [storeU64_ok_iff] at h4
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st5, h5, hOk⟩; rw [storeU64_ok_iff] at h5
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st6, h6, hOk⟩; rw [storeU64_ok_iff] at h6
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st7, h7, hOk⟩; rw [storeU64_ok_iff] at h7
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st8, h8, hOk⟩; rw [storeU64_ok_iff] at h8
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st9, h9, hOk⟩; rw [storeU64_ok_iff] at h9
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st10, h10, hOk⟩; rw [storeU64_ok_iff] at h10
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st11, h11, hOk⟩; rw [storeU64_ok_iff] at h11
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st12, h12, hOk⟩; rw [storeU64_ok_iff] at h12
  have h0n : (0 : UInt64).toNat = 0 := rfl; have h1n : (1 : UInt64).toNat = 1 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl; have h48n : (48 : UInt64).toNat = 48 := rfl
  have hCtxM : ∀ (stA stB : SvmState) (o v x : UInt64), o.toNat ≤ 48 → stB = stA.writeU64 (STACK_MEM_HI - 576 + o) v →
      (x.toNat < 0x300000000 - 576 + o.toNat ∨ 0x300000000 - 576 + o.toNat + 8 ≤ x.toNat) → stB.mem x = stA.mem x := fun stA stB o v x ho h hx =>
    hW64O _ o v (by rw [hCtxAdd o (by omega)]; omega) h x (by rw [hCtxAdd o (by omega)]; omega)
  have hReqM : ∀ (stA stB : SvmState) (o v x : UInt64), o.toNat ≤ 24 → stB = stA.writeU64 (STACK_MEM_HI - 520 + o) v →
      (x.toNat < 0x300000000 - 520 + o.toNat ∨ 0x300000000 - 520 + o.toNat + 8 ≤ x.toNat) → stB.mem x = stA.mem x := fun stA stB o v x ho h hx =>
    hW64O _ o v (by rw [hReqAdd o (by omega)]; omega) h x (by rw [hReqAdd o (by omega)]; omega)
  have hSt12Ge520 : ∀ x : UInt64, 0x300000000 - 520 ≤ x.toNat → st12.mem x = st5.mem x := fun x hx => by
    rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega),
        hCtxM _ _ 32 _ x (by decide) h10 (by omega), hCtxM _ _ 24 _ x (by decide) h9 (by omega),
        hCtxM _ _ 16 _ x (by decide) h8 (by omega), hCtxM _ _ 8 _ x (by decide) h7 (by omega), hCtxM _ _ 0 _ x (by decide) h6 (by omega)]
  have hCtxRd12 : ∀ o : UInt64, o.toNat ≤ 48 → ∀ stA stB : SvmState,
      (∀ x : UInt64, (STACK_MEM_HI - 576 + o).toNat ≤ x.toNat → x.toNat < (STACK_MEM_HI - 576 + o).toNat + 8 → stA.mem x = stB.mem x) →
      stA.readU64 (STACK_MEM_HI - 576 + o) = stB.readU64 (STACK_MEM_HI - 576 + o) := fun o ho _ _ hEq =>
    readU64_eq_of_mem_eq fun b hb => hEq _ (by rw [u64_add_ofNat_toNat_noWrap (by rw [hCtxAdd o (by omega)]; omega)]; omega)
      (by rw [u64_add_ofNat_toNat_noWrap (by rw [hCtxAdd o (by omega)]; omega)]; omega)
  refine ⟨st12, by rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, hsa3]; rfl,
    by rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, hsa3, hsa2, hsa1]; exact hClkCpi,
    fun x hx => by
      rw [hSt12Ge520 x (by omega), hReqM _ _ 24 _ x (by decide) h5 (by omega), hReqM _ _ 16 _ x (by decide) h4 (by omega),
          hReqM _ _ 8 _ x (by decide) h3 (by omega), h2, mem_writeU8_ne _ _ x _ (fun he => by have := congrArg UInt64.toNat he; rw [hReqAdd 1 (by decide)] at this; omega),
          h1, mem_writeU8_ne _ _ x _ (fun he => by have := congrArg UInt64.toNat he; rw [hReqAdd 0 (by decide)] at this; omega), hsa3, hsa2, hsa1]; exact hClkAcc x hx,
    by rw [hSt12Ge520 _ (by omega), hReqM _ _ 24 _ _ (by decide) h5 (by omega), hReqM _ _ 16 _ _ (by decide) h4 (by omega),
          hReqM _ _ 8 _ _ (by decide) h3 (by omega), h2, mem_writeU8_ne _ _ _ _ (fun he => by have := congrArg UInt64.toNat he; rw [hReqAdd 1 (by decide), hReqBufNat] at this; omega),
          h1, u64_add_0, mem_writeU8_same],
    (hCtxRd12 0 (by decide) _ st6 fun x hx1 hx2 => by rw [hCtxAdd 0 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega), hCtxM _ _ 32 _ x (by decide) h10 (by omega), hCtxM _ _ 24 _ x (by decide) h9 (by omega), hCtxM _ _ 16 _ x (by decide) h8 (by omega), hCtxM _ _ 8 _ x (by decide) h7 (by omega)]).trans (by rw [h6]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 8 (by decide) _ st7 fun x hx1 hx2 => by rw [hCtxAdd 8 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega), hCtxM _ _ 32 _ x (by decide) h10 (by omega), hCtxM _ _ 24 _ x (by decide) h9 (by omega), hCtxM _ _ 16 _ x (by decide) h8 (by omega)]).trans (by rw [h7]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 16 (by decide) _ st8 fun x hx1 hx2 => by rw [hCtxAdd 16 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega), hCtxM _ _ 32 _ x (by decide) h10 (by omega), hCtxM _ _ 24 _ x (by decide) h9 (by omega)]).trans (by rw [h8]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 24 (by decide) _ st9 fun x hx1 hx2 => by rw [hCtxAdd 24 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega), hCtxM _ _ 32 _ x (by decide) h10 (by omega)]).trans (by rw [h9]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 32 (by decide) _ st10 fun x hx1 hx2 => by rw [hCtxAdd 32 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega)]).trans (by rw [h10]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 40 (by decide) _ st11 fun x hx1 hx2 => by rw [hCtxAdd 40 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega)]).trans (by rw [h11]; exact SvmState.readU64_writeU64_same ..),
    by rw [h12]; exact SvmState.readU64_writeU64_same .., hOk⟩

private def op23_tail_body (specs : List SerializedAccSpec) (ixLen k reqSeq : UInt64) : SolanaM Unit := do
  let afterMkts ← Program.prepMatcherOffersLoop (accPtr ACC_MEM_LO specs 6) (STACK_MEM_HI - 576) 0
  if UInt64.ofNat specs.length ≥ 7 + k then do
    SolanaM.require ((← rawLoadU8 afterMkts) == ABI.nonDupMarker) PErr.aliasedAccounts
    Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) afterMkts (accPtr ACC_MEM_LO specs 3)
      (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 3)
  else
    Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0
      (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 1)
  Program.validateMatcherHeader (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)) reqSeq
  let trailCnt := if UInt64.ofNat specs.length > 6 + k then UInt64.ofNat specs.length - (6 + k) else 0
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen)
  storeU64 freshCtx 8 (STACK_MEM_HI - 104); storeU64 freshCtx 16 k
  storeU64 freshCtx 24 afterMkts; storeU64 freshCtx 32 trailCnt
  let argsBuf ← stackAlloc 40; storeU64 argsBuf 32 freshCtx
  storeU64 (STACK_MEM_HI - 576) 0 (afterAccsPtr ACC_MEM_LO specs + 8)
  storeU64 (STACK_MEM_HI - 576) 8 (STACK_MEM_HI - 104)
  storeU64 (STACK_MEM_HI - 576) 16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
  storeU64 (STACK_MEM_HI - 576) 24 k; storeU64 (STACK_MEM_HI - 576) 32 argsBuf
  Program.settleMatcherOffersLoop (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
    (STACK_MEM_HI - 576) 0

private theorem op23_parse_prefix_spec
    {progId : Pubkey} {hCpi : VerifyCpiHandler}
    {s sPost : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (hCpiEq : s.cpiHandler = hCpi)
    (hProgIdEq : readPubkey s (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) = progId)
    (hSpEq : s.stackSp = STACK_MEM_HI)
    (hOk : Program.handleTradeWithMatcher ACC_MEM_LO s = .ok () sPost) :
    ∃ (k : UInt64),
      k = (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64 ∧
      1 ≤ k.toNat ∧ k.toNat ≤ 8 ∧ ∃ (hLen6k : 6 + k.toNat ≤ specs.length),
      2 + k.toNat * 18 ≤ ixLen.toNat ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false ∧ (specs[3]'(by omega)).isDup = false ∧
      (specs[4]'(by omega)).isDup = false ∧ (specs[5]'(by omega)).isDup = false ∧
      s.readU8 (accPtr ACC_MEM_LO specs 2 + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (accPtr ACC_MEM_LO specs 0 + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (accPtr ACC_MEM_LO specs 1 + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (accPtr ACC_MEM_LO specs 3 + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (accPtr ACC_MEM_LO specs 5 + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s (accPtr ACC_MEM_LO specs 0) = progId ∧
      s.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) = MAGIC_DEX ∧
      accOwner s (accPtr ACC_MEM_LO specs 1) = progId ∧
      s.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + 0) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0) ∧
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.owner) = accKey s (accPtr ACC_MEM_LO specs 2) ∧
      accOwner s (accPtr ACC_MEM_LO specs 3) = progId ∧
      s.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 0) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0) ∧
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.matcherCtx) ≠ Pubkey.zero ∧
      accKey s (accPtr ACC_MEM_LO specs 5) = readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.matcherCtx) ∧
      accOwner s (accPtr ACC_MEM_LO specs 5) = accKey s (accPtr ACC_MEM_LO specs 4) ∧
      accKey s (accPtr ACC_MEM_LO specs 4) ≠ progId ∧
      16 + k.toNat * 16 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat ∧
      ∃ curSlot st12,
        st12.stackSp = STACK_MEM_HI - 576 ∧ st12.cpiHandler = hCpi ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = s.mem x) ∧
        st12.mem (STACK_MEM_HI - 520) = 2 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 0) = AccountView.keyPtr (accPtr ACC_MEM_LO specs 0) ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 8) = afterAccsPtr ACC_MEM_LO specs + 8 + ixLen ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 16) = afterAccsPtr ACC_MEM_LO specs + 8 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 24) = STACK_MEM_HI - 104 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 32) = STACK_MEM_HI - 520 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 40) = k ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 48) = curSlot ∧
        op23_tail_body specs ixLen k (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 8) + 1) st12 = .ok () sPost := by
  unfold Program.handleTradeWithMatcher at hOk
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨n, dex, ix, progIdPtr⟩, s0, hP, hOk⟩
  rw [hv.parseIxOnly_valid] at hP; cases hP; dsimp only at hOk
  have ⟨hN7Ix20, hOk⟩ := bind_require_ok hOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hN7Ix20
  have hOk := bind_loadU8_ok hOk
  let k : UInt64 := (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64
  have ⟨hkBnd, hOk⟩ := bind_require_ok hOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hkBnd
  have hkPos : 1 ≤ k.toNat := by have : (1 : UInt64).toNat = 1 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.1
  have hkLe : k.toNat ≤ 8 := by have : MAX_LEGS.toNat = 8 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.2
  have ⟨hNGe, hOk⟩ := bind_require_ok hOk; simp only [decide_eq_true_eq] at hNGe
  have ⟨hIxGe, hOk⟩ := bind_require_ok hOk; simp only [decide_eq_true_eq] at hIxGe
  have hLen6k : 6 + k.toNat ≤ specs.length := by
    have h6k : (6 + k).toNat = 6 + k.toNat := u64_add_toNat_noWrap (by have : (6 : UInt64).toNat = 6 := rfl; omega)
    have hOf : (UInt64.ofNat specs.length).toNat = specs.length := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
    have hLe := UInt64.le_iff_toNat_le.mp hNGe; rw [h6k, hOf] at hLe; omega
  have hIx2k : 2 + k.toNat * 18 ≤ ixLen.toNat := by
    have h18 : (k * 18).toNat = k.toNat * 18 := by rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h2 : (2 + k * 18).toNat = 2 + k.toNat * 18 := by rw [u64_add_toNat_noWrap (by rw [h18]; have : (2 : UInt64).toNat = 2 := rfl; omega), h18]; rfl
    have hLe := UInt64.le_iff_toNat_le.mp hIxGe; rw [h2] at hLe; omega
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN0, hOk⟩; rw [hv.nextCursor_at (by omega), show (0 + 1 : Nat) = 1 from rfl] at hN0; cases hN0
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN1, hOk⟩; rw [hv.nextCursor_at (by omega), show (1 + 1 : Nat) = 2 from rfl] at hN1; cases hN1
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN2, hOk⟩; rw [hv.nextCursor_at (by omega), show (2 + 1 : Nat) = 3 from rfl] at hN2; cases hN2
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN3, hOk⟩; rw [hv.nextCursor_at (by omega), show (3 + 1 : Nat) = 4 from rfl] at hN3; cases hN3
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN4, hOk⟩; rw [hv.nextCursor_at (by omega), show (4 + 1 : Nat) = 5 from rfl] at hN4; cases hN4
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN5, hOk⟩; rw [hv.nextCursor_at (by omega), show (5 + 1 : Nat) = 6 from rfl] at hN5; cases hN5
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd0Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd1Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd2Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd4Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd5Ok, hOk⟩
  have hNd0 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd0Ok).1
  have hNd1 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd1Ok).1
  have hNd2 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd2Ok).1
  have hNd3 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd3Ok).1
  have hNd4 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd4Ok).1
  have hNd5 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd5Ok).1
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hOk with ⟨_, hSig2Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt0Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt1Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt5Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hOk with ⟨_, _, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm0, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm1, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm3, hOk⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm0 with ⟨hOwn0P, hLen0, hMag0, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm1 with ⟨hOwn1P, hLen1, hMag1, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm3 with ⟨hOwn3P, hLen3, hMag3, _⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hDex1Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hDex3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hOwn1KOk, hOk⟩
  rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hOk with ⟨_, hPzOk, hOk⟩
  have ⟨hNotZ, hOk⟩ := bind_require_ok hOk
  have hMcNz3 : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.matcherCtx) ≠ Pubkey.zero := by
    have hPz := ((prog_pubkeyIsZero_ok_iff ..).mp hPzOk).1; rw [hPz] at hNotZ; simpa using hNotZ
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hMcEqOk, hOk⟩
  rcases bind_pureM_ok (PureM.isExecutable _) hOk with ⟨_, _, hOk⟩; have ⟨_, hOk⟩ := bind_require_ok hOk
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hOk with ⟨_, hMpNeOk, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hOwn5Ok, hOk⟩
  rcases bind_pureM_ok (PureM.dataLen _) hOk with ⟨mcDL, hMcDLOk, hOk⟩
  have hMcDLEq : mcDL = s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) := by unfold AccountView.dataLen rawLoadU64 at hMcDLOk; cases hMcDLOk; rfl
  have ⟨hMcLenGe, hOk⟩ := bind_require_ok hOk; simp only [decide_eq_true_eq] at hMcLenGe
  have hMcLenNat : 16 + k.toNat * 16 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat := by
    rw [hMcDLEq] at hMcLenGe
    have h16k : (k * 16).toNat = k.toNat * 16 := by rw [UInt64.toNat_mul, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h16 : (16 + k * 16).toNat = 16 + k.toNat * 16 := by rw [u64_add_toNat_noWrap (by rw [h16k]; have : (16 : UInt64).toNat = 16 := rfl; omega), h16k]; rfl
    have hLe := UInt64.le_iff_toNat_le.mp hMcLenGe; rw [h16] at hLe; omega
  have hOk := bind_loadU64_ok hOk
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨curSlot, sClk, hClk, hOk⟩
  have ⟨hClkSp, hClkCpi, hClkAcc⟩ := prog_getClockSlot_full hSpEq hClk
  obtain ⟨st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0, hC0, hC8, hC16, hC24, hC32, hC40, hC48, hOk⟩ :=
    op23_req_ctx_setup (s := s) hClkSp (hClkCpi.trans hCpiEq) hClkAcc hOk
  exact ⟨k, rfl, hkPos, hkLe, hLen6k, hIx2k, hNd0, hNd1, hNd2, hNd3, hNd4, hNd5,
    ((prog_requireSigner_ok_iff ..).mp hSig2Ok).1, ((prog_requireWritable_ok_iff ..).mp hWrt0Ok).1,
    ((prog_requireWritable_ok_iff ..).mp hWrt1Ok).1, ((prog_requireWritable_ok_iff ..).mp hWrt3Ok).1,
    ((prog_requireWritable_ok_iff ..).mp hWrt5Ok).1, hOwn0P.trans hProgIdEq, hLen0, hMag0,
    hOwn1P.trans hProgIdEq, hLen1, hMag1, ((prog_requireKeyEq_ok_iff ..).mp hDex1Ok).1.symm,
    ((prog_requireKeyEq_ok_iff ..).mp hOwn1KOk).1.symm, hOwn3P.trans hProgIdEq, hLen3, hMag3,
    ((prog_requireKeyEq_ok_iff ..).mp hDex3Ok).1.symm, hMcNz3, ((prog_requireKeyEq_ok_iff ..).mp hMcEqOk).1,
    ((prog_requireKeyEq_ok_iff ..).mp hOwn5Ok).1, by rw [← hProgIdEq]; exact ((prog_requireKeyNe_ok_iff ..).mp hMpNeOk).1,
    hMcLenNat, curSlot, st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0, hC0, hC8, hC16, hC24, hC32, hC40, hC48, hOk⟩

private theorem coh_mkt_of_svm {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hND : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p p' : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLive : isLivePflAcct df.percProgId p)
    {sPost : SvmState}
    (hByte' : ∀ i < p.data.size, byteArrayRead p'.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hU64' : ∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 p'.data off = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hPk' : ∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey p'.data off = readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    {mktKey : Pubkey} (hSvmCoh : SvmPflMktCoherent mktKey (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sPost) :
    ∀ slotIdx < MAX_LEGS.toNat, acctLegActive p' slotIdx ≠ 0 → acctLegMarket p' slotIdx = mktKey →
      ((acctLegSide p' slotIdx = SIDE_FLAT ∧ acctLegRawBasis p' slotIdx = 0) ∨
       ((acctLegSide p' slotIdx = SIDE_LONG ∨ acctLegSide p' slotIdx = SIDE_SHORT) ∧ 0 < (acctLegRawBasis p' slotIdx).toNat)) := fun slotIdx hi hAct hMkt => by
  have hi8 : slotIdx < 8 := hi; have hf := txSlot_spanValid df.percProgId hB hj hND hGet (sz := PflOff.size) hLive.2.1
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
  have hSzP : p.data.size = 976 := hLive.2.1; have hMO : LegOff.market.toNat = 16 := rfl
  have hA : acctLegActive p' slotIdx = sPost.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotIdx) + LegOff.active) := by
    unfold acctLegActive; have : LegOff.active.toNat = 0 := rfl; rw [hByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; omega), txSlot_legOff_eq hf hi8 (by decide)]; rfl
  have hS : acctLegSide p' slotIdx = sPost.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotIdx) + LegOff.side) := by
    unfold acctLegSide; have : LegOff.side.toNat = 1 := rfl; rw [hByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 1 < _; omega), txSlot_legOff_eq hf hi8 (by decide)]; rfl
  have hM : acctLegMarket p' slotIdx = readPubkey sPost (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotIdx) + LegOff.market) := by
    unfold acctLegMarket; rw [hPk' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP, hMO]; omega), txSlot_legOff_eq hf hi8 (by decide)]
  have hR : acctLegRawBasis p' slotIdx = sPost.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotIdx) + LegOff.rawBasis) := by
    unfold acctLegRawBasis; rw [hU64' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 48 + 8 ≤ _; omega), txSlot_legOff_eq hf hi8 (by decide)]
  rw [hS, hR]; exact hSvmCoh slotIdx hi8 (by rwa [← hA]) (by rwa [← hM])

private theorem raw_step_2 {s s' r r' u1 u1' u2 u2' : Nat} (h0 : r = s) (hSum : s' + u1 + u2 = s + u1' + u2') (hD : r' + u1 + u2 = r + u1' + u2') : r' = s' := by omega

private theorem slack_step_2 {a a' b b' p p' qPos qNeg qPos' qNeg' u1 u1' u2 u2' v1 v1' v2 v2' : Int} (h0 : qPos + a + b ≥ qNeg)
    (hq : qPos - qNeg = p) (hq' : qPos' - qNeg' = p') (hu : a' - (u1' + u2') = a - (u1 + u2)) (hv : b' - (v1' + v2') = b - (v1 + v2))
    (hs : p' + u1' + u2' + v1' + v2' ≥ p + u1 + u2 + v1 + v2) : qPos' + a' + b' ≥ qNeg' := by omega

private theorem trailSafe_of_validInput
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix)
    {dData mData f1 f2 : Ptr} {s0 s : SvmState}
    (startIdx : Nat) (hLe : startIdx ≤ metas.length)
    (hMem : ∀ (idx : Nat) (hi : idx < metas.length), startIdx ≤ idx →
      let specs := txAccSpecs c metas signers
      let p := accPtr ACC_MEM_LO specs idx
      ((specs[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = true → ∀ x, inSpanNat p 8 x → s.mem x = s0.mem x) ∧
      ((specs[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false → ∀ x, inSpanNat p 88 x → s.mem x = s0.mem x))
    (hBase : s0 = serializeTxWithCpi c metas signers ix pid hCpi)
    (hDisjD : ∀ (idx : Nat) (hi : idx < metas.length), startIdx ≤ idx →
      let specs := txAccSpecs c metas signers
      ((specs[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        (∀ x, inSpan (accPtr ACC_MEM_LO specs idx) 88 x → ¬ DataSpan dData mData f1 f2 x) ∧
        (∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) MktOff.size x → ¬ inSpan f1 PflOff.size x ∧ ¬ inSpan f2 PflOff.size x)) ∧
      ((specs[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = true →
        ∀ x, inSpan (accPtr ACC_MEM_LO specs idx) 8 x → ¬ DataSpan dData mData f1 f2 x)) :
    let specs := txAccSpecs c metas signers
    TrailSafe (STACK_MEM_HI - 872) dData mData f1 f2 s
      (accPtr ACC_MEM_LO specs startIdx) (UInt64.ofNat (metas.length - startIdx)) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix pid hCpi hB
  rw [← hBase] at hv
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hSep : (STACK_MEM_HI - 872).toNat ≤ ACC_MEM_LO.toNat := by decide
  suffices ∀ rem idx, startIdx ≤ idx → idx + rem = metas.length → idx ≤ metas.length →
      TrailSafe (STACK_MEM_HI - 872) dData mData f1 f2 s
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (UInt64.ofNat rem) from
    this (metas.length - startIdx) startIdx (Nat.le_refl _) (Nat.add_sub_of_le hLe) hLe
  intro rem; induction rem with
  | zero =>
    intro idx _ _ _
    have hZ : ¬ ((0 : UInt64) > 0) := by decide
    unfold TrailSafe; simp only [show (UInt64.ofNat 0) = 0 from rfl, hZ, ↓reduceDIte]
  | succ r ih =>
    intro idx hGeStart hSum hIdxLe
    have hLt : idx < metas.length := by omega
    have hLtS : idx < (txAccSpecs c metas signers).length := by rw [hSL]; exact hLt
    have hLt64 : r + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) hv.lenLt64
    have hPos : UInt64.ofNat (r + 1) > 0 :=
      UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64, show (0 : UInt64).toNat = 0 from rfl]; omega)
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx
    have hNoW := hv.noWrap; unfold totalAccsBytes at hNoW
    have hp := hv.accPtr_toNat (Nat.le_of_lt hLtS)
    have hTot := accOffsetNat_add_stride_le_total hLtS
    unfold totalAccsBytes at hTot
    have hLoP : ACC_MEM_LO.toNat ≤ p.toNat := by
      have := hv.aboveAccLo
      rw [show p = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx from rfl, hp]
      omega
    have hV := hv.slotsValid idx hLtS
    have hStrideBnd : 8 ≤ ((txAccSpecs c metas signers)[idx]'hLtS).stride.toNat := by
      cases hD : ((txAccSpecs c metas signers)[idx]'hLtS).isDup
      · have hV' := hV; unfold ValidAccSlot at hV'; simp only [hD, Bool.false_eq_true, ↓reduceIte] at hV'
        have hBnd := accStride_bounds ((txAccSpecs c metas signers)[idx]'hLtS).dataLen hV'.2.2.2.2.2.2.2.2
        have hSt : ((txAccSpecs c metas signers)[idx]'hLtS).stride = (((txAccSpecs c metas signers)[idx]'hLtS).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
          unfold SerializedAccSpec.stride; simp [hD]
        rw [hSt]; omega
      · have hSt : ((txAccSpecs c metas signers)[idx]'hLtS).stride = 8 := by unfold SerializedAccSpec.stride; simp [hD]
        rw [hSt]; decide
    have hP8 : p.toNat + 8 ≤ 2 ^ 64 := by
      rw [show p = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx from rfl, hp]
      omega
    have hEqU8 : s.readU8 p = s0.readU8 p := by
      unfold SvmState.readU8; dsimp only [p]
      cases hD : ((txAccSpecs c metas signers)[idx]'hLtS).isDup
      · exact (hMem idx hLt hGeStart).2 hD (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)
          (by unfold inSpanNat; omega)
      · exact (hMem idx hLt hGeStart).1 hD (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)
          (by unfold inSpanNat; omega)
    have hNxtRec : (if s.readU8 p == ABI.nonDupMarker then
        p + ((s.readU64 (p + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask) else p + 8) =
        accPtr ACC_MEM_LO (txAccSpecs c metas signers) (idx + 1) := by
      have hNC := hv.nextCursor_at hLtS
      rw [nextCursor_ok_iff] at hNC
      rw [hEqU8]
      cases hD : ((txAccSpecs c metas signers)[idx]'hLtS).isDup
      · have hV' := hV; unfold ValidAccSlot at hV'; simp only [hD, Bool.false_eq_true, ↓reduceIte] at hV'
        have h88 : p.toNat + 88 ≤ 2 ^ 64 := by
          have hBnd := accStride_bounds ((txAccSpecs c metas signers)[idx]'hLtS).dataLen hV'.2.2.2.2.2.2.2.2
          have hSt : ((txAccSpecs c metas signers)[idx]'hLtS).stride = (((txAccSpecs c metas signers)[idx]'hLtS).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
            unfold SerializedAccSpec.stride; simp [hD]
          rw [hSt] at hTot
          dsimp only [p]; rw [hp]; omega
        have hDL : s.readU64 (p + ABI.accDataLenOffset) = s0.readU64 (p + ABI.accDataLenOffset) := by
          have h80n : ABI.accDataLenOffset.toNat = 80 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
          have hnw : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by omega)
          exact readU64_eq_of_memEqRange (by rw [hnw]; omega) fun x hx => by
            have hx' : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) 88 x := by
              unfold inSpan at hx; unfold inSpanNat; rw [hnw] at hx; dsimp only [p] at hx ⊢; omega
            exact (hMem idx hLt hGeStart).2 hD x hx'
        rw [hDL]; exact hNC.2.symm
      · have hV' := hV; unfold ValidAccSlot at hV'; simp only [hD, ↓reduceIte] at hV'
        have hB1 : (s0.readU8 p == ABI.nonDupMarker) = false := by
          dsimp only [p]; rw [hV'.1]; exact beq_false_of_ne hV'.2
        dsimp only [p] at hB1 ⊢
        have hN2 := hNC.2
        rw [hB1] at hN2
        simp only [hB1, Bool.false_eq_true, ↓reduceIte] at hN2 ⊢
        exact hN2.symm
    have hSub : UInt64.ofNat (r + 1) - 1 = UInt64.ofNat r := by
      apply UInt64.toNat_inj.mp
      have h1n : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64]; omega)),
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h1n]; omega
    unfold TrailSafe; simp only [hPos, ↓reduceDIte]
    refine ⟨by omega, hP8, ?_, ?_, ?_⟩
    · intro x hx
      cases hD : ((txAccSpecs c metas signers)[idx]'hLtS).isDup
      · exact ((hDisjD idx hLt hGeStart).1 hD).1 x (by unfold inSpan at hx ⊢; have : (8 : UInt64).toNat = 8 := rfl; have : (88 : UInt64).toNat = 88 := rfl; omega)
      · exact (hDisjD idx hLt hGeStart).2 hD x hx
    · intro hTagNd
      cases hD : ((txAccSpecs c metas signers)[idx]'hLtS).isDup
      · have hV' := hV; unfold ValidAccSlot at hV'; simp only [hD, Bool.false_eq_true, ↓reduceIte] at hV'
        have hBnd := accStride_bounds ((txAccSpecs c metas signers)[idx]'hLtS).dataLen hV'.2.2.2.2.2.2.2.2
        have hSt : ((txAccSpecs c metas signers)[idx]'hLtS).stride = (((txAccSpecs c metas signers)[idx]'hLtS).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
          unfold SerializedAccSpec.stride; simp [hD]
        rw [hSt] at hTot
        have hP88 : p.toNat + 88 + ((txAccSpecs c metas signers)[idx]'hLtS).dataLen.toNat ≤ 2 ^ 64 := by
          dsimp only [p]; rw [hp]; omega
        refine ⟨by omega, ((hDisjD idx hLt hGeStart).1 hD).1, fun hLen => ?_⟩
        have hDL : s.readU64 (p + ABI.accDataLenOffset) = s0.readU64 (p + ABI.accDataLenOffset) := by
          have h80n : ABI.accDataLenOffset.toNat = 80 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
          have hnw : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by omega)
          exact readU64_eq_of_memEqRange (by rw [hnw]; omega) fun x hx => by
            have hx' : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) 88 x := by
              unfold inSpan at hx; unfold inSpanNat; rw [hnw] at hx; dsimp only [p] at hx ⊢; omega
            exact (hMem idx hLt hGeStart).2 hD x hx'
        rw [hDL, hV'.2.2.2.2.2.2.2.1] at hLen
        refine ⟨by rw [← hLen]; exact hP88, ?_⟩
        simpa [AccountView.dataPtr] using ((hDisjD idx hLt hGeStart).1 hD).2
      · have hV' := hV; unfold ValidAccSlot at hV'; simp only [hD, ↓reduceIte] at hV'
        rw [hEqU8] at hTagNd; dsimp only [p] at hTagNd; rw [hV'.1] at hTagNd; exact absurd hTagNd hV'.2
    · rw [hNxtRec, hSub]; exact ih (idx + 1) (by omega) (by omega) (by omega)

private structure Op23SetupProp (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (hCpi : VerifyCpiHandler)
    (kCnt : Nat) (sf13 : SvmState) (dPre p1Pre p3Pre : ChainAcct) : Prop where
  hkPos : 1 ≤ kCnt
  hkLe : kCnt ≤ 8
  hLen : 6 + kCnt ≤ metas.length
  hIxLen : 2 + kCnt * 18 ≤ ix.size
  hNd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false
  hNd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; omega)).isDup = false
  hNd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; omega)).isDup = false
  hNd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; omega)).isDup = false
  hNd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; omega)).isDup = false
  hNd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; omega)).isDup = false
  hWrt0 : metaIsWritable metas (metas[0]'(by omega)).key = true
  hWrt1 : metaIsWritable metas (metas[1]'(by omega)).key = true
  hWrt3 : metaIsWritable metas (metas[3]'(by omega)).key = true
  hWrt5 : metaIsWritable metas (metas[5]'(by omega)).key = true
  hDGet : c.accts (metas[0]'(by omega)).key = some dPre
  hLiveD : isLiveDexAcct df.percProgId dPre
  hP1Get : c.accts (metas[1]'(by omega)).key = some p1Pre
  hLiveP1 : isLivePflAcct df.percProgId p1Pre
  hDexP1 : acctPflDex p1Pre = (metas[0]'(by omega)).key
  hP3Get : c.accts (metas[3]'(by omega)).key = some p3Pre
  hLiveP3 : isLivePflAcct df.percProgId p3Pre
  hDexP3 : acctPflDex p3Pre = (metas[0]'(by omega)).key
  hOwn5Ne : (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ df.percProgId
  hMktNd : ∀ j (hj : j < kCnt), ((txAccSpecs c metas signers)[6 + j]'(by rw [txAccSpecs_length]; omega)).isDup = false
  hMktWrt : ∀ j (hj : j < kCnt), metaIsWritable metas (metas[6 + j]'(by omega)).key = true
  hMktPre : ∀ j (hj : j < kCnt), ∃ m, c.accts (metas[6 + j]'(by omega)).key = some m ∧
    isLiveMktAcct df.percProgId m ∧ acctMktDex m = (metas[0]'(by omega)).key
  hMktMidNe : ∀ j1 j2, j1 < j2 → j2 < kCnt →
    (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j1)) + MktOff.marketId) ≠
    (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j2)) + MktOff.marketId)
  hMcLen : 16 + kCnt * 16 ≤ (c.acctOrEmpty (metas[5]'(by omega)).key).data.size
  hSf13Sp : sf13.stackSp = STACK_MEM_HI - 912
  hSf13CpiAcc : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
    ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ a.toNat ∧
       a.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) →
    sf13.mem a = (serializeTxWithCpi c metas signers ix df.percProgId hCpi).mem a
  hSf13McMag : sf13.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 0) = MAGIC_MRET
  hSf13Ctx0 : sf13.readU64 ((STACK_MEM_HI - 576) + 0) = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8
  hSf13Ctx8 : sf13.readU64 ((STACK_MEM_HI - 576) + 8) = STACK_MEM_HI - 104
  hSf13Ctx16 : sf13.readU64 ((STACK_MEM_HI - 576) + 16) = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
  hSf13Ctx24 : sf13.readU64 ((STACK_MEM_HI - 576) + 24) = UInt64.ofNat kCnt
  hSf13Ctx32 : sf13.readU64 ((STACK_MEM_HI - 576) + 32) = STACK_MEM_HI - 912
  hSf13Args32 : sf13.readU64 ((STACK_MEM_HI - 912) + 32) = STACK_MEM_HI - 872
  hSf13Fresh0 : sf13.readU64 ((STACK_MEM_HI - 872) + 0) = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size
  hSf13Fresh8 : sf13.readU64 ((STACK_MEM_HI - 872) + 8) = STACK_MEM_HI - 104
  hSf13Fresh16 : sf13.readU64 ((STACK_MEM_HI - 872) + 16) = UInt64.ofNat kCnt
  hSf13Fresh24 : sf13.readU64 ((STACK_MEM_HI - 872) + 24) = accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + kCnt)
  hSf13Fresh32 : sf13.readU64 ((STACK_MEM_HI - 872) + 32) = UInt64.ofNat (metas.length - (6 + kCnt))
  hSf13MktArr : ∀ j, j < kCnt → sf13.readU64 ((STACK_MEM_HI - 104) + UInt64.ofNat (j * 8)) = accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)
  hSf13Modes : ∀ j, j < kCnt →
    let m := sf13.readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + UInt64.ofNat (2 + j * 18))
    m = 0 ∨ m = 1 ∨ m = 4
  hLoop : Program.settleMatcherOffersLoop
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
    (STACK_MEM_HI - 576) 0 sf13 = .ok () sPost

private theorem op23_setup
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyAgave df.percProgId hCpi) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ∃ kCnt sf13 dPre p1Pre p3Pre, Op23SetupProp df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre := by
  let s := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  let specs := txAccSpecs c metas signers
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hSL : specs.length = metas.length := txAccSpecs_length c metas signers
  have hPid : readPubkey s (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId := by
    dsimp only [s, specs]; rw [serializeTxWithCpi_readPubkey]; exact serializeTx_progId_eq c metas signers ix df.percProgId hB
  have hNdNe : ∀ i j (hi : i < specs.length) (hj : j < specs.length), i ≠ j →
      (specs[i]'hi).isDup = false → (specs[j]'hj).isDup = false →
      accKey s (accPtr ACC_MEM_LO specs i) ≠ accKey s (accPtr ACC_MEM_LO specs j) := by
    intro i j hi hj hne hni hnj
    have hiM : i < metas.length := by omega
    have hjM : j < metas.length := by omega
    have hKi : accKey s (accPtr ACC_MEM_LO specs i) = (metas[i]'hiM).key := by
      unfold accKey; dsimp only [s, specs]; rw [serializeTxWithCpi_readPubkey]
      exact (serializeTx_slot_info c metas signers ix df.percProgId hB hiM hni).2.2.2.1
    have hKj : accKey s (accPtr ACC_MEM_LO specs j) = (metas[j]'hjM).key := by
      unfold accKey; dsimp only [s, specs]; rw [serializeTxWithCpi_readPubkey]
      exact (serializeTx_slot_info c metas signers ix df.percProgId hB hjM hnj).2.2.2.1
    rw [hKi, hKj]; exact txAccSpecs_nonDup_key_ne c metas signers hiM hjM hne hni hnj
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨k, _, hkPos, hkLe, hLen6k, hIx2k, hNd0, hNd1, hNd2, hNd3, hNd4, hNd5,
    _, hWrt0, hWrt1, hWrt3, hWrt5, hOwn0, hLen0, hMag0, hOwn1, hLen1, hMag1, hDex1, _,
    hOwn3, hLen3, hMag3, hDex3, _, _, hOwn5, hMpNeProg, hMcLenNat,
    curSlot, st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0,
    hC12_0, hC12_8, hC12_16, hC12_24, hC12_32, hC12_40, hC12_48, hOk⟩ :=
    op23_parse_prefix_spec hv rfl hPid rfl hOk
  unfold op23_tail_body at hOk
  let mktArr : Ptr := STACK_MEM_HI - 104
  let reqBuf : Ptr := STACK_MEM_HI - 520
  let ctxBuf : Ptr := STACK_MEM_HI - 576
  have hMktArrNat : mktArr.toNat = 0x300000000 - 104 := by decide
  have hReqBufNat : reqBuf.toNat = 0x300000000 - 520 := by decide
  have hCtxBufNat : ctxBuf.toNat = 0x300000000 - 576 := by decide
  have hB3 := hB.2.2; unfold totalAccsBytes at hB3
  have hIxMod : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hIx2k' : 2 + k.toNat * 18 ≤ ix.size := by rwa [← hIxMod]
  have hNoW := hv.noWrap; unfold totalAccsBytes at hNoW
  have hSpecsEq : specs = txAccSpecs c metas signers := rfl
  have hAfterNat : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length :=
    hv.accPtr_toNat (Nat.le_refl (txAccSpecs c metas signers).length)
  have hIxPtrNat : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = ACC_MEM_LO.toNat + 16 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := by
    have : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by rw [hAfterNat]; omega), hAfterNat]; omega
  have hProgPtrNat : (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat =
      ACC_MEM_LO.toNat + 16 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length + ix.size := by
    rw [u64_add_toNat_noWrap (by rw [hIxPtrNat, hIxMod]; omega), hIxPtrNat, hIxMod]
  have hIxOk : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8).toNat ∧
      (afterAccsPtr ACC_MEM_LO specs + 8).toNat + 2 + k.toNat * 18 < 2 ^ 64 := ⟨by omega, by omega⟩
  have hProgOk : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat ∧
      (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64 := ⟨by omega, by omega⟩
  obtain ⟨hLo0, _, _⟩ := validSlot_nonDup_bounds hv (by omega) hNd0
  obtain ⟨_, hDL5, _⟩ := validSlot_nonDup_bounds hv (by omega) hNd5
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨afterMkts, sPrep, hPrep, hOk⟩
  have hPrepS := prepMatcherOffersLoop_spec hv (accPtr ACC_MEM_LO specs 0)
    (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
    (afterAccsPtr ACC_MEM_LO specs + 8) mktArr reqBuf ctxBuf k curSlot hkLe hLen6k
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
    0 (Nat.zero_le _) afterMkts st12 sPrep hSt12Acc hC12_0 hC12_8 hC12_16 hC12_24 hC12_32 hC12_40 hC12_48
    hIxOk hProgOk ⟨hLo0, by dsimp only [specs] at hLo0 ⊢; omega⟩ (fun _ h => by have : (0 : UInt64).toNat = 0 := rfl; omega) hPrep
  rcases hPrepS with ⟨hAfterEq, hPrepSp, hPrepCpi, _, hPrepAcc, hPrepFrame, _, hPrepMkts⟩
  have hPrepSpEq : sPrep.stackSp = ctxBuf := hPrepSp.trans hSt12Sp
  have hPrepCpiEq : sPrep.cpiHandler = hCpi := hPrepCpi.trans hSt12Cpi
  have hPrepAccOrig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx =>
    (hPrepAcc x (by omega)).trans (hSt12Acc x hx)
  have hPrepReq0 : sPrep.mem reqBuf = 2 := by
    rw [hPrepFrame reqBuf (Or.inl (by omega)) (Or.inl (by omega))]; exact hSt12Req0
  rw [hAfterEq] at hOk
  obtain ⟨sCpi, _, hCpiSp, hCpiStk, hCpiAcc, hRest⟩ :=
    op23_cpi_phase_spec hPol hv hNdNe hkPos hkLe hLen6k hNd3 hNd4 hNd5 hMpNeProg hPrepSpEq hPrepCpiEq hPrepAccOrig hPrepReq0 hOk
  obtain ⟨sf13, hMcMagCpi, hSf13Sp, hSf13Out, hSf13Ctx0, hSf13Ctx8, hSf13Ctx16, hSf13Ctx24, hSf13Ctx32,
    hSf13Args32, hSf13Fresh0, hSf13Fresh8, hSf13Fresh16, hSf13Fresh24, hSf13Fresh32, hLoop⟩ :=
    op23_post_cpi_setup rfl hCpiSp hRest
  have hKeyAt : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false),
      accKey s (accPtr ACC_MEM_LO specs idx) = (metas[idx]'hi).key := fun idx hi hnd => by
    unfold accKey; dsimp only [s, specs]; rw [serializeTxWithCpi_readPubkey]
    exact (serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd).2.2.2.1
  have hLenM : 6 + k.toNat ≤ metas.length := by rw [← hSL]; exact hLen6k
  obtain ⟨dPre, hDGet, hDOwn, hDSz, hDMag⟩ := liveKind_of_slot_check hB (j := 0) (by omega) hNd0 (by decide) hOwn0 hLen0 hMag0
  obtain ⟨p1Pre, hP1Get, hP1Own, hP1Sz, hP1Mag⟩ := liveKind_of_slot_check hB (j := 1) (by omega) hNd1 (by decide) hOwn1 hLen1 hMag1
  obtain ⟨p3Pre, hP3Get, hP3Own, hP3Sz, hP3Mag⟩ := liveKind_of_slot_check hB (j := 3) (by omega) hNd3 (by decide) hOwn3 hLen3 hMag3
  have hSlotRdPk : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (a : ChainAcct) (_ : c.accts (metas[idx]'hi).key = some a) (o : UInt64) (_ : o.toNat + 32 ≤ a.data.size),
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + o) = byteArrayReadPubkey a.data o.toNat := fun idx hi hnd a ha o ho => by
    have h := serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hi hnd ha o ho
    dsimp only [s, specs]; rw [serializeTxWithCpi_readPubkey]; exact h
  have hDexP1 : acctPflDex p1Pre = (metas[0]'(by omega)).key := by
    unfold acctPflDex; rw [← hSlotRdPk 1 (by omega) hNd1 p1Pre hP1Get PflOff.dex (by rw [hP1Sz]; decide)]
    exact hDex1.trans (hKeyAt 0 (by omega) hNd0)
  have hDexP3 : acctPflDex p3Pre = (metas[0]'(by omega)).key := by
    unfold acctPflDex; rw [← hSlotRdPk 3 (by omega) hNd3 p3Pre hP3Get PflOff.dex (by rw [hP3Sz]; decide)]
    exact hDex3.trans (hKeyAt 0 (by omega) hNd0)
  have hOwn5Ne : (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ df.percProgId := by
    have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 5) (by omega) hNd5
    have hO : accOwner s (accPtr ACC_MEM_LO specs 5) = (c.acctOrEmpty (metas[5]'(by omega)).key).owner := by
      unfold accOwner; dsimp only [s, specs]; rw [serializeTxWithCpi_readPubkey]; exact hI5.2.2.2.2.1
    rw [← hO, hOwn5]; exact hMpNeProg
  have hDL5Eq : s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[5]'(by omega)).key).data.size := by
    have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 5) (by omega) hNd5
    dsimp only [s, specs]; rw [serializeTxWithCpi_readU64]; exact hI5.2.2.2.2.2.2.1
  have hMod5 : (UInt64.ofNat (c.acctOrEmpty (metas[5]'(by omega)).key).data.size).toNat =
      (c.acctOrEmpty (metas[5]'(by omega)).key).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 (metas[5]'(by omega)) (List.getElem_mem (by omega))))]
  have hMcLen : 16 + k.toNat * 16 ≤ (c.acctOrEmpty (metas[5]'(by omega)).key).data.size := by
    rw [hDL5Eq, hMod5] at hMcLenNat; exact hMcLenNat
  have hWrtSlot : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false),
      s.readU8 (accPtr ACC_MEM_LO specs idx + ABI.accIsWritableOffset) ≠ 0 →
      metaIsWritable metas (metas[idx]'hi).key = true := fun idx hi hnd hw =>
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hi hnd (by
      rw [serializeTxWithCpi_readU8] at hw; exact hw)
  have hMktNd : ∀ j (hj : j < k.toNat), (specs[6 + j]'(by rw [hSL]; omega)).isDup = false :=
    fun j hj => (hPrepMkts j (Nat.zero_le _) hj).1
  have hMktWrt : ∀ j (hj : j < k.toNat), metaIsWritable metas (metas[6 + j]'(by omega)).key = true := fun j hj => by
    have hV := hv.slotsValid (6 + j) (by rw [hSL]; omega)
    have hNdJ : ((txAccSpecs c metas signers)[6 + j]'(by rw [hSL]; omega)).isDup = false := hMktNd j hj
    unfold ValidAccSlot at hV; simp only [hNdJ, Bool.false_eq_true, ↓reduceIte] at hV
    exact hWrtSlot (6 + j) (by omega) hNdJ (by rw [hV.2.2.1]; exact (hPrepMkts j (Nat.zero_le _) hj).2.1)
  have hMktPre : ∀ j (hj : j < k.toNat), ∃ m, c.accts (metas[6 + j]'(by omega)).key = some m ∧
      isLiveMktAcct df.percProgId m ∧ acctMktDex m = (metas[0]'(by omega)).key := fun j hj => by
    have hp := hPrepMkts j (Nat.zero_le _) hj
    obtain ⟨m, hGet, hOwn, hSz, hMag⟩ := liveKind_of_slot_check hB (j := 6 + j) (by omega) (hMktNd j hj) (by decide)
      (hp.2.2.1.trans hPid) hp.2.2.2.1 hp.2.2.2.2.1
    have hDex : acctMktDex m = (metas[0]'(by omega)).key := by
      unfold acctMktDex; rw [← hSlotRdPk (6 + j) (by omega) (hMktNd j hj) m hGet MktOff.dex (by rw [hSz]; decide)]
      exact hp.2.2.2.2.2.1.trans (hKeyAt 0 (by omega) hNd0)
    exact ⟨m, hGet, ⟨hOwn, hSz, hMag⟩, hDex⟩
  have hTrailEq : (if UInt64.ofNat specs.length > 6 + k then UInt64.ofNat specs.length - (6 + k) else 0) =
      UInt64.ofNat (metas.length - (6 + k.toNat)) := by
    have h6k : (6 + k).toNat = 6 + k.toNat := u64_add_toNat_noWrap (by have : (6 : UInt64).toNat = 6 := rfl; omega)
    have hML2 : metas.length < 2 ^ 64 := Nat.lt_of_le_of_lt hB.1 (by decide)
    have hSLU : (UInt64.ofNat specs.length).toNat = metas.length := by
      have hL2 : specs.length < 2 ^ 64 := by rw [hSL]; exact hML2
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hL2]; exact hSL
    by_cases hGt : UInt64.ofNat specs.length > 6 + k
    · simp only [hGt, ↓reduceIte]; apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hGt)), hSLU, h6k, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    · simp only [hGt, ↓reduceIte]; have hNot : ¬ (6 + k.toNat < metas.length) := fun hc => hGt (UInt64.lt_iff_toNat_lt.mpr (by rw [hSLU, h6k]; exact hc))
      have hZ : metas.length - (6 + k.toNat) = 0 := by omega
      rw [hZ]; rfl
  have hAfterEq' : afterMkts = accPtr ACC_MEM_LO specs (6 + k.toNat) := hAfterEq
  have hKOf : UInt64.ofNat k.toNat = k := UInt64.ofNat_toNat
  have hBnd5 := validSlot_nonDup_bounds hv (by omega) hNd5
  have hB5Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 5).toNat := hBnd5.1
  have hB5Hi : (accPtr ACC_MEM_LO specs 5).toNat + 88 + (txAccSpecs c metas signers)[5].dataLen.toNat + 10240 < 2 ^ 64 := hBnd5.2.2
  have hDP5 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 5) (by omega)
  have hMcMagSf13 : sf13.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0) = MAGIC_MRET := by
    have hEq : sf13.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0) =
        sCpi.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0) :=
      readU32_eq_of_mem_eq fun b hb => by
        have hB' : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0 + UInt64.ofNat b).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 88 + b := by
          rw [u64_add_0, u64_add_ofNat_toNat_noWrap (by rw [hDP5]; omega), hDP5]
        have h520Nat : (0x300000000 - 520 : Nat) < ACC_MEM_LO.toNat := by decide
        exact hSf13Out _ (by rw [hB']; omega)
    rw [hEq]; exact hMcMagCpi
  have h576Nat : (STACK_MEM_HI - 576).toNat = 0x300000000 - 576 := by decide
  have hSf13MktArr : ∀ j, j < k.toNat → sf13.readU64 ((STACK_MEM_HI - 104) + UInt64.ofNat (j * 8)) = accPtr ACC_MEM_LO specs (6 + j) := fun j hj => by
    have hRd : sf13.readU64 (mktArr + UInt64.ofNat (j * 8)) = sPrep.readU64 (mktArr + UInt64.ofNat (j * 8)) :=
      readU64_eq_of_mem_eq fun b hb => by
        have hp : (mktArr + UInt64.ofNat (j * 8)).toNat = (0x300000000 - 104) + j * 8 := by
          rw [u64_add_ofNat_toNat_noWrap (by rw [hMktArrNat]; omega), hMktArrNat]
        have hpb : (mktArr + UInt64.ofNat (j * 8) + UInt64.ofNat b).toNat = (0x300000000 - 104) + j * 8 + b := by
          rw [u64_add_ofNat_toNat_noWrap (by rw [hp]; omega), hp]
        exact (hSf13Out _ (by rw [hpb]; omega)).trans (hCpiStk _ (by rw [hpb, h576Nat]; omega) (by rw [hpb]; omega))
    rw [hRd]; exact (hPrepMkts j (Nat.zero_le _) hj).2.2.2.2.2.2.1
  have hSf13IxEq : ∀ x : UInt64,
      (afterAccsPtr ACC_MEM_LO specs + 8).toNat ≤ x.toNat → x.toNat < (afterAccsPtr ACC_MEM_LO specs + 8).toNat + 2 + k.toNat * 18 →
      sf13.mem x = s.mem x := fun x hx1 hx2 => by
    have hSlot5Lt : (accPtr ACC_MEM_LO specs 5).toNat + 88 + (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat + 10240 ≤
        (afterAccsPtr ACC_MEM_LO specs + 8).toNat := by
      have hV5 := hv.slotsValid 5 (by rw [hSL]; omega); unfold ValidAccSlot at hV5; simp only [hNd5, Bool.false_eq_true, ↓reduceIte] at hV5
      have hB5 := accStride_bounds (txAccSpecs c metas signers)[5].dataLen hV5.2.2.2.2.2.2.2.2
      have hS5 : (txAccSpecs c metas signers)[5].stride = ((txAccSpecs c metas signers)[5].dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        unfold SerializedAccSpec.stride; simp [hNd5]
      have hp5 := hv.accPtr_toNat (show 5 ≤ (txAccSpecs c metas signers).length by rw [hSL]; omega)
      have hTot := accOffsetNat_add_stride_le_total (show 5 < (txAccSpecs c metas signers).length by rw [hSL]; omega)
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hB5' : 88 + (txAccSpecs c metas signers)[5].dataLen.toNat + 10240 ≤ (txAccSpecs c metas signers)[5].stride.toNat := by
        rw [hS5]; have := hB5.1; omega
      unfold totalAccsBytes at hTot
      have hIxPtrNat' : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
          ACC_MEM_LO.toNat + 16 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := by
        dsimp only [specs] at hIxPtrNat; exact hIxPtrNat
      have hDL5' : (s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)).toNat =
          (txAccSpecs c metas signers)[5].dataLen.toNat := by dsimp only [s, specs] at hDL5 ⊢; rw [hDL5]
      dsimp only [specs]; rw [hDL5']; omega
    have hDPLo5 : (accPtr ACC_MEM_LO specs 5).toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)).toNat := by
      dsimp only [specs] at hDP5 ⊢; omega
    dsimp only [s, specs] at hSlot5Lt ⊢
    dsimp only [specs] at hx1 hx2
    exact (hSf13Out x (by omega)).trans (hCpiAcc x (by omega) (by omega))
  have hSf13Modes : ∀ j, j < k.toNat →
      let m := sf13.readU8 ((afterAccsPtr ACC_MEM_LO specs + 8) + UInt64.ofNat (2 + j * 18))
      m = 0 ∨ m = 1 ∨ m = 4 := fun j hj => by
    have hEq : sf13.readU8 ((afterAccsPtr ACC_MEM_LO specs + 8) + UInt64.ofNat (2 + j * 18)) =
        s.readU8 ((afterAccsPtr ACC_MEM_LO specs + 8) + UInt64.ofNat (2 + j * 18)) :=
      hSf13IxEq _ (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)
    rw [hEq]; exact (hPrepMkts j (Nat.zero_le _) hj).2.2.2.2.2.2.2.1.1
  exact ⟨k.toNat, sf13, dPre, p1Pre, p3Pre, {
    hkPos := hkPos, hkLe := hkLe, hLen := hLenM, hIxLen := hIx2k',
    hNd0 := hNd0, hNd1 := hNd1, hNd2 := hNd2, hNd3 := hNd3, hNd4 := hNd4, hNd5 := hNd5,
    hWrt0 := hWrtSlot 0 (by omega) hNd0 hWrt0, hWrt1 := hWrtSlot 1 (by omega) hNd1 hWrt1,
    hWrt3 := hWrtSlot 3 (by omega) hNd3 hWrt3, hWrt5 := hWrtSlot 5 (by omega) hNd5 hWrt5,
    hDGet := hDGet, hLiveD := ⟨hDOwn, hDSz, hDMag⟩,
    hP1Get := hP1Get, hLiveP1 := ⟨hP1Own, hP1Sz, hP1Mag⟩, hDexP1 := hDexP1,
    hP3Get := hP3Get, hLiveP3 := ⟨hP3Own, hP3Sz, hP3Mag⟩, hDexP3 := hDexP3,
    hOwn5Ne := hOwn5Ne, hMktNd := hMktNd, hMktWrt := hMktWrt, hMktPre := hMktPre,
    hMktMidNe := fun j1 j2 h12 hj2 => (hPrepMkts j2 (Nat.zero_le _) hj2).2.2.2.2.2.2.2.2 j1 h12,
    hMcLen := hMcLen, hSf13Sp := hSf13Sp,
    hSf13CpiAcc := fun a ha hNot5 => hSf13Out a (by omega) |>.trans (hCpiAcc a ha (by rw [hDL5Eq, hMod5]; exact hNot5)),
    hSf13McMag := hMcMagSf13,
    hSf13Ctx0 := hSf13Ctx0, hSf13Ctx8 := hSf13Ctx8, hSf13Ctx16 := hSf13Ctx16,
    hSf13Ctx24 := by rw [hKOf]; exact hSf13Ctx24, hSf13Ctx32 := hSf13Ctx32,
    hSf13Args32 := hSf13Args32, hSf13Fresh0 := hSf13Fresh0, hSf13Fresh8 := hSf13Fresh8,
    hSf13Fresh16 := by rw [hKOf]; exact hSf13Fresh16,
    hSf13Fresh24 := hSf13Fresh24,
    hSf13Fresh32 := by rw [← hTrailEq]; exact hSf13Fresh32,
    hSf13MktArr := hSf13MktArr, hSf13Modes := hSf13Modes, hLoop := hLoop
  }⟩

private theorem slot_stride_bounds_of_nonDup {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {idx : Nat} (hi : idx < metas.length)
    (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) :
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 88 ∧
    88 + (c.acctOrEmpty (metas[idx]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤
      ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).stride.toNat ∧
    ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).stride.toNat ≤
      (c.acctOrEmpty (metas[idx]'hi).key).data.size + ABI.accStrideRoundAdd.toNat := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hV := hv.slotsValid idx (by rw [hSL]; exact hi); unfold ValidAccSlot at hV; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hV
  have hB' := accStride_bounds (txAccSpecs c metas signers)[idx].dataLen hV.2.2.2.2.2.2.2.2
  have hS : (txAccSpecs c metas signers)[idx].stride = ((txAccSpecs c metas signers)[idx].dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hnd]
  have hMod : (UInt64.ofNat (c.acctOrEmpty (metas[idx]'hi).key).data.size).toNat = (c.acctOrEmpty (metas[idx]'hi).key).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 (metas[idx]'hi) (List.getElem_mem hi)))]
  have hDL : (txAccSpecs c metas signers)[idx].dataLen = UInt64.ofNat (c.acctOrEmpty (metas[idx]'hi).key).data.size := by
    rw [← hV.2.2.2.2.2.2.2.1, serializeTxWithCpi_readU64, hI.2.2.2.2.2.2.1]
  have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hI.2.1; omega)
  rw [hS]
  exact ⟨hDP, by rw [← hMod, ← hDL]; exact hB'.1, by rw [← hMod, ← hDL]; exact hB'.2⟩

private theorem slotsDisjoint_data_of_ne {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {idx1 idx2 : Nat} (h1 : idx1 < metas.length) (h2 : idx2 < metas.length) (hne : idx1 ≠ idx2)
    (hnd1 : ((txAccSpecs c metas signers)[idx1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    {sz1 : UInt64} (hFit1 : sz1.toNat ≤ (c.acctOrEmpty (metas[idx1]'h1).key).data.size) :
    let specs := txAccSpecs c metas signers
    let p2 := accPtr ACC_MEM_LO specs idx2
    spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx1)) sz1 p2 (specs[idx2]'(by rw [txAccSpecs_length]; exact h2)).stride ∧
    (∀ x, inSpan p2 (specs[idx2]'(by rw [txAccSpecs_length]; exact h2)).stride x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx1)) sz1 x) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hDJ := hv.slots_disjoint (i := idx1) (j := idx2) (by rw [hSL]; exact h1) (by rw [hSL]; exact h2) hne
  have ⟨hDP1, hB1Lo, _⟩ := slot_stride_bounds_of_nonDup (progId := progId) (hCpi := hCpi) hB h1 hnd1
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSub : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx1).toNat + 88 + sz1.toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx1).toNat + (txAccSpecs c metas signers)[idx1].stride.toNat := by omega
  have hDisj : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx1)) sz1
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx2) (txAccSpecs c metas signers)[idx2].stride := by
    unfold spansDisjoint at hDJ ⊢; rcases hDJ with h | h; left; omega; right; omega
  exact ⟨hDisj, fun x hx hIn => spansDisjoint_elim hDisj hIn hx⟩

private theorem slot_gt5_after_slot5_cpi {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {idx : Nat} (hLt : idx < metas.length) (hGt5 : 5 < idx)
    (hNd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; omega)).isDup = false) :
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240 ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hp5 := hv.accPtr_toNat (k := 5) (by rw [hSL]; omega)
  have hpi := hv.accPtr_toNat (k := idx) (by rw [hSL]; omega)
  have hMono := accOffsetNat_mono (accs := txAccSpecs c metas signers) (i := 6) (j := idx) (by omega) (by rw [hSL]; exact Nat.le_of_lt hLt)
  rw [accOffsetNat_succ (by rw [hSL]; omega)] at hMono
  have ⟨_, hB5Lo, _⟩ := slot_stride_bounds_of_nonDup (progId := progId) (hCpi := hCpi) hB (idx := 5) (by omega) hNd5
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

private theorem op23_freshCtxSafe
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {kCnt : Nat} {sf13 : SvmState} {dPre p1Pre p3Pre : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix)
    (hS : Op23SetupProp df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre)
    {i : Nat} (hi : i < kCnt) {sa5 : SvmState} {f1 f2 : Ptr}
    (hPair : (f1 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) ∧
              f2 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) ∨
             (f1 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ∧
              f2 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hStk : ∀ x : UInt64, (STACK_MEM_HI - 872).toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → sa5.mem x = sf13.mem x)
    (hAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SettleLoopFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
          (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 i x →
      sa5.mem x = sf13.mem x) :
    FreshCtxSafe (STACK_MEM_HI - 872) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) f1 f2 sa5 (STACK_MEM_HI - 872) := by
  let s0 := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let mDataI := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))
  let fT := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fL := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hL := hS.hLen; have hKLe := hS.hkLe
  have hDexSz : DexOff.size.toNat = 136 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hMktSz : MktOff.size.toNat = 464 := rfl
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hF872 : (STACK_MEM_HI - 872).toNat = 0x300000000 - 872 := by decide
  have hF104 : (STACK_MEM_HI - 104).toNat = 0x300000000 - 104 := by decide
  have hdV : DexPtrValid dData := by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 0) (by omega) hS.hNd0
    have hOr : (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hS.hDGet]; exact hS.hLiveD.2.1
    have hI2 := hI.2.1; rw [hOr] at hI2
    have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    dsimp only [dData]; exact ⟨by have := hI.1; omega, by omega⟩
  have hfTV : PflPtrValid fT := by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 1) (by omega) hS.hNd1
    have hOr : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hS.hP1Get]; exact hS.hLiveP1.2.1
    have hI2 := hI.2.1; rw [hOr] at hI2
    have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by omega)
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    dsimp only [fT]; exact ⟨by have := hI.1; omega, by omega⟩
  have hfLV : PflPtrValid fL := by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 3) (by omega) hS.hNd3
    have hOr : (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hS.hP3Get]; exact hS.hLiveP3.2.1
    have hI2 := hI.2.1; rw [hOr] at hI2
    have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by omega)
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    dsimp only [fL]; exact ⟨by have := hI.1; omega, by omega⟩
  have hMktV : ∀ j, j < kCnt → MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))) := fun j hj => by
    obtain ⟨m, hGet, hLive, _⟩ := hS.hMktPre j hj
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 6 + j) (by omega) (hS.hMktNd j hj)
    have hOr : (c.acctOrEmpty (metas[6 + j]'(by omega)).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hGet]; exact hLive.2.1
    have hI2 := hI.2.1; rw [hOr] at hI2
    have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) (by omega)
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    exact ⟨by have := hI.1; omega, by omega⟩
  have hDataLo : ∀ x : UInt64, DataSpan dData mDataI f1 f2 x → ACC_MEM_LO.toNat ≤ x.toNat := fun x hD => by
    have hDLo : ACC_MEM_LO.toNat ≤ dData.toNat := by
      have hI := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 0) (by omega) hS.hNd0
      have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI.2.1; omega)
      dsimp only [dData]; have := hI.1; omega
    have hMLo : ACC_MEM_LO.toNat ≤ mDataI.toNat := by
      have hI := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 6 + i) (by omega) (hS.hMktNd i hi)
      have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) (by have := hI.2.1; omega)
      dsimp only [mDataI]; have := hI.1; omega
    have hTLo : ACC_MEM_LO.toNat ≤ fT.toNat := by
      have hI := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 1) (by omega) hS.hNd1
      have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI.2.1; omega)
      dsimp only [fT]; have := hI.1; omega
    have hLLo : ACC_MEM_LO.toNat ≤ fL.toNat := by
      have hI := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 3) (by omega) hS.hNd3
      have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by have := hI.2.1; omega)
      dsimp only [fL]; have := hI.1; omega
    rcases hD with h | h | h | h
    · exact Nat.le_trans hDLo h.1
    · exact Nat.le_trans hMLo h.1
    · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Nat.le_trans hTLo h.1
      · exact Nat.le_trans hLLo h.1
    · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Nat.le_trans hLLo h.1
      · exact Nat.le_trans hTLo h.1
  have hRd40 : ∀ o : UInt64, o.toNat + 8 ≤ 40 → sa5.readU64 ((STACK_MEM_HI - 872) + o) = sf13.readU64 ((STACK_MEM_HI - 872) + o) := fun o ho =>
    readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega), hF872]; omega) fun x hx =>
      hStk x (by unfold inSpan at hx; rw [u64_add_toNat_noWrap (by omega), hF872] at hx; omega)
        (by unfold inSpan at hx; rw [u64_add_toNat_noWrap (by omega), hF872] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hRdArr : ∀ j : Nat, j < kCnt → sa5.readU64 ((STACK_MEM_HI - 104) + UInt64.ofNat (j * 8)) = sf13.readU64 ((STACK_MEM_HI - 104) + UInt64.ofNat (j * 8)) := fun j hj =>
    readU64_eq_of_memEqRange (by rw [u64_add_ofNat_toNat_noWrap (by rw [hF104]; omega), hF104]; omega) fun x hx =>
      hStk x (by unfold inSpan at hx; rw [u64_add_ofNat_toNat_noWrap (by rw [hF104]; omega), hF104] at hx; omega)
        (by unfold inSpan at hx; rw [u64_add_ofNat_toNat_noWrap (by rw [hF104]; omega), hF104] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hB3 := hB.2.2; unfold totalAccsBytes at hB3
  have hNoW := hv.noWrap; unfold totalAccsBytes at hNoW
  have hAfterNat : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length :=
    hv.accPtr_toNat (Nat.le_refl (txAccSpecs c metas signers).length)
  have hIxMod : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hPidNat : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length + 8 + ix.size := by
    have : (8 : UInt64).toNat = 8 := rfl
    have hIxNat : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length + 8 := by
      rw [u64_add_toNat_noWrap (by rw [hAfterNat]; omega), hAfterNat, this]
    rw [u64_add_toNat_noWrap (by rw [hIxNat, hIxMod]; omega), hIxNat, hIxMod]
  have hPidDisjSlot : ∀ (idx : Nat) (hi' : idx < metas.length) (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi')).isDup = false)
      (sz : UInt64) (_ : sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi').key).data.size) (x : UInt64),
      inSpan (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) 32 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) sz x := fun idx hi' hnd sz hfit x hx hIn => by
    have hTot := accOffsetNat_add_stride_le_total (k := idx) (by rw [hSL]; exact hi')
    unfold totalAccsBytes at hTot
    have ⟨hDP, hBLo, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hi' hnd
    have hpi := hv.accPtr_toNat (k := idx) (by rw [hSL]; exact Nat.le_of_lt hi')
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold inSpan at hx hIn; rw [hPidNat] at hx; rw [hDP] at hIn; omega
  have hPairDisj : ∀ (idx : Nat) (hi' : idx < metas.length) (hne1 : idx ≠ 1) (hne3 : idx ≠ 3)
      (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi')).isDup = false) {sz : UInt64}
      (_ : sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi').key).data.size) (x : UInt64),
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) sz x →
      ¬ inSpan f1 PflOff.size x ∧ ¬ inSpan f2 PflOff.size x := fun idx hi' hne1 hne3 hnd {sz} hfit x hx => by
    have hD1 := slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (idx1 := 1) (idx2 := idx) (by omega) hi' hne1.symm hS.hNd1 (sz1 := PflOff.size) (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide)
    have hD3 := slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (idx1 := 3) (idx2 := idx) (by omega) hi' hne3.symm hS.hNd3 (sz1 := PflOff.size) (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide)
    have hInS : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (txAccSpecs c metas signers)[idx].stride x := by
      have ⟨hDP, hBLo, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hi' hnd
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      unfold inSpan at hx ⊢; omega
    rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h => hD1.2 x hInS h, fun h => hD3.2 x hInS h⟩
    · exact ⟨fun h => hD3.2 x hInS h, fun h => hD1.2 x hInS h⟩
  have hSlotNotLoop : ∀ (idx : Nat) (hi' : idx < metas.length) (hne0 : idx ≠ 0) (hne1 : idx ≠ 1) (hne3 : idx ≠ 3)
      (hMktNe : ∀ j, j < i → idx ≠ 6 + j) (x : UInt64),
      inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (txAccSpecs c metas signers)[idx].stride x →
      ¬ SettleLoopFootprint dData fT fL (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 i x := fun idx hi' hne0 hne1 hne3 hMktNe x hx hL => by
    rcases hL with hD | hT | hL' | ⟨j, _, hj, hM⟩
    · exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi' (Ne.symm hne0) hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide)).2 x hx (dexTradeMutable_subset hdV hD)
    · exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi' (Ne.symm hne1) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide)).2 x hx (hT.subset_pfl hfTV)
    · exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi' (Ne.symm hne3) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide)).2 x hx (hL'.subset_pfl hfLV)
    · obtain ⟨m, hmGet, hmLive, _⟩ := hS.hMktPre j (Nat.lt_trans hj hi)
      exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi' (Ne.symm (hMktNe j hj)) (hS.hMktNd j (Nat.lt_trans hj hi))
        (by unfold Chain.acctOrEmpty; rw [hmGet, hmLive.2.1]; decide)).2 x hx (mktTradeMutable_subset (hMktV j (Nat.lt_trans hj hi)) hM)
  have hSlotNotData : ∀ (idx : Nat) (hi' : idx < metas.length) (hne0 : idx ≠ 0) (hne1 : idx ≠ 1) (hne3 : idx ≠ 3)
      (hMktNe : idx ≠ 6 + i) (x : UInt64),
      inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (txAccSpecs c metas signers)[idx].stride x → ¬ DataSpan dData mDataI f1 f2 x := fun idx hi' hne0 hne1 hne3 hMktNe x hx hD => by
    rcases hD with h | h | h | h
    · exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi' (Ne.symm hne0) hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide)).2 x hx h
    · obtain ⟨mi, hmiG, hmiL, _⟩ := hS.hMktPre i hi
      exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi' (Ne.symm hMktNe) (hS.hMktNd i hi) (by unfold Chain.acctOrEmpty; rw [hmiG, hmiL.2.1]; decide)).2 x hx h
    · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi' (Ne.symm hne1) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide)).2 x hx h
      · exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi' (Ne.symm hne3) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide)).2 x hx h
    · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi' (Ne.symm hne3) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide)).2 x hx h
      · exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) hi' (Ne.symm hne1) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide)).2 x hx h
  have hNonDupHdrSub : ∀ (idx : Nat) (hi' : idx < metas.length) (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi')).isDup = false)
      (x : UInt64), inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) 88 x → inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (txAccSpecs c metas signers)[idx].stride x := fun idx hi' hnd x hx => by
    have hV := hv.slotsValid idx (by rw [hSL]; exact hi'); unfold ValidAccSlot at hV; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hV
    have hB' := accStride_bounds (txAccSpecs c metas signers)[idx].dataLen hV.2.2.2.2.2.2.2.2
    have hS' : (txAccSpecs c metas signers)[idx].stride = ((txAccSpecs c metas signers)[idx].dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      unfold SerializedAccSpec.stride; simp [hnd]
    unfold inSpan at hx ⊢; have : (88 : UInt64).toNat = 88 := rfl; rw [hS']; omega
  have h40n : (40 : UInt64).toNat = 40 := rfl
  right
  refine ⟨by omega, by omega, fun x hx => fun hD => by have := hDataLo x hD; unfold inSpan at hx; omega, ?_⟩
  rw [hRd40 0 (by decide), hRd40 8 (by decide), hRd40 16 (by decide), hRd40 24 (by decide), hRd40 32 (by decide),
      hS.hSf13Fresh0, hS.hSf13Fresh8, hS.hSf13Fresh16, hS.hSf13Fresh24, hS.hSf13Fresh32]
  have hKMod : (UInt64.ofNat kCnt).toNat = kCnt := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hPidLo : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat := by
    rw [hPidNat]; omega
  refine ⟨by omega, by omega, fun x hx hD => ?_, fun _ => ?_, fun _ => ?_⟩
  · have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      unfold inSpan at hx; rw [hPidNat] at hx; omega
    rcases hD with h | h | h | h
    · exact hPidDisjSlot 0 (by omega) hS.hNd0 DexOff.size (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) x hx h
    · obtain ⟨m, hmGet, hmLive, _⟩ := hS.hMktPre i hi
      exact hPidDisjSlot (6 + i) (by omega) (hS.hMktNd i hi) MktOff.size (by unfold Chain.acctOrEmpty; rw [hmGet, hmLive.2.1]; decide) x hx h
    · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hPidDisjSlot 1 (by omega) hS.hNd1 PflOff.size (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) x hx h
      · exact hPidDisjSlot 3 (by omega) hS.hNd3 PflOff.size (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide) x hx h
    · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hPidDisjSlot 3 (by omega) hS.hNd3 PflOff.size (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide) x hx h
      · exact hPidDisjSlot 1 (by omega) hS.hNd1 PflOff.size (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) x hx h
  · have hK8Mod : (UInt64.ofNat (kCnt * 8)).toNat = kCnt * 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by rw [hKMod]; omega, by rw [hKMod]; omega, fun x hx hD => by have := hDataLo x hD; unfold inSpan at hx; rw [hKMod, hK8Mod] at hx; omega, fun j hj => ?_⟩
    rw [hKMod] at hj; rw [hRdArr j hj, hS.hSf13MktArr j hj]
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 6 + j) (by omega) (hS.hMktNd j hj)
    obtain ⟨mJ, hmJGet, hmJLive, _⟩ := hS.hMktPre j hj
    have hOrJ : (c.acctOrEmpty (metas[6 + j]'(by omega)).key).data.size = 464 := by unfold Chain.acctOrEmpty; rw [hmJGet, hmJLive.2.1]; rfl
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hDPJ := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) (by have := hIj.2.1; omega)
    have h88 : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 88 x → ¬ DataSpan dData mDataI f1 f2 x := fun x hx hD => by
      have hxS := hNonDupHdrSub (6 + j) (by omega) (hS.hMktNd j hj) x hx
      rcases hD with h | h | h | h
      · exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) (by omega) (by omega) hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide)).2 x hxS h
      · by_cases hij : j = i
        · subst hij; unfold inSpan at hx h; rw [hDPJ] at h; have : (88 : UInt64).toNat = 88 := rfl; omega
        · obtain ⟨mi, hmiG, hmiL, _⟩ := hS.hMktPre i hi
          exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) (by omega) (by omega) (hS.hMktNd i hi) (by unfold Chain.acctOrEmpty; rw [hmiG, hmiL.2.1]; decide)).2 x hxS h
      · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) (by omega) (by omega) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide)).2 x hxS h
        · exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) (by omega) (by omega) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide)).2 x hxS h
      · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) (by omega) (by omega) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide)).2 x hxS h
        · exact (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB (by omega) (by omega) (by omega) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide)).2 x hxS h
    refine ⟨by have := hIj.1; omega, by have := hIj.2.1; omega, h88, fun _ => ⟨by have := hIj.2.1; rw [hOrJ] at this; omega, ?_⟩⟩
    exact hPairDisj (6 + j) (by omega) (by omega) (by omega) (hS.hMktNd j hj) (by rw [hOrJ]; decide)
  · have hT := trailSafe_of_validInput (pid := df.percProgId) (hCpi := hCpi) (dData := dData) (mData := mDataI) (f1 := f1) (f2 := f2)
      (s0 := s0) (s := sa5) hB (6 + kCnt) hL ?_ rfl ?_
    exact hT
    · intro idx hi' hGe
      refine ⟨fun hD x hx => ?_, fun hND x hx => ?_⟩
      · have hNot5 : ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) := by
          have := slot_gt5_after_slot5_cpi (progId := df.percProgId) (hCpi := hCpi) hB hi' (by omega) hS.hNd5
          unfold inSpanNat at hx; omega
        have hSt : (txAccSpecs c metas signers)[idx].stride = 8 := by unfold SerializedAccSpec.stride; simp [hD]
        have hxS : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (txAccSpecs c metas signers)[idx].stride x := by unfold inSpan; rw [hSt]; unfold inSpanNat at hx; exact hx
        have hLoX : ACC_MEM_LO.toNat ≤ x.toNat := by have := (hv.accPtr_toNat (k := idx) (by rw [hSL]; exact Nat.le_of_lt hi')); have := hv.aboveAccLo; unfold inSpanNat at hx; omega
        exact (hAcc x hLoX (hSlotNotLoop idx hi' (by omega) (by omega) (by omega) (fun j hj => by omega) x hxS)).trans (hS.hSf13CpiAcc x hLoX hNot5)
      · have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hi' hND
        have ⟨_, hBLo, hBHi⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hi' hND
        have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        have hNot5 : ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) := by
          have := slot_gt5_after_slot5_cpi (progId := df.percProgId) (hCpi := hCpi) hB hi' (by omega) hS.hNd5
          unfold inSpanNat at hx; omega
        have hxS : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (txAccSpecs c metas signers)[idx].stride x := by
          unfold inSpan; unfold inSpanNat at hx; omega
        have hLoX : ACC_MEM_LO.toNat ≤ x.toNat := by have := hI.1; unfold inSpanNat at hx; omega
        exact (hAcc x hLoX (hSlotNotLoop idx hi' (by omega) (by omega) (by omega) (fun j hj => by omega) x hxS)).trans (hS.hSf13CpiAcc x hLoX hNot5)
    · intro idx hi' hGe
      refine ⟨fun hND => ⟨fun x hx => hSlotNotData idx hi' (by omega) (by omega) (by omega) (by omega) x (hNonDupHdrSub idx hi' hND x hx), fun x hx => ?_⟩,
              fun hD x hx => ?_⟩
      · by_cases hSzFit : MktOff.size.toNat ≤ (c.acctOrEmpty (metas[idx]'hi').key).data.size
        · exact hPairDisj idx hi' (by omega) (by omega) hND hSzFit x hx
        · have ⟨hDP, hBLo, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hi' hND
          have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          have hxS : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (txAccSpecs c metas signers)[idx].stride x := by
            unfold inSpan at hx ⊢; omega
          have hDisjSlotP : ∀ {jP : Nat} (hjP : jP < metas.length) (hne : jP ≠ idx) (hndP : ((txAccSpecs c metas signers)[jP]'(by rw [hSL]; exact hjP)).isDup = false)
              (pP : ChainAcct) (_ : c.accts (metas[jP]'hjP).key = some pP) (_ : pP.data.size = PflOff.size.toNat),
              ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) PflOff.size x := fun {jP} hjP hne hndP pP hpG hpSz hy => by
            have hInP : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) (txAccSpecs c metas signers)[jP].stride x := by
              have ⟨hDPP, hBPLo, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hjP hndP
              have hOrP : (c.acctOrEmpty (metas[jP]'hjP).key).data.size = 976 := by unfold Chain.acctOrEmpty; rw [hpG, hpSz]; rfl
              unfold inSpan at hy ⊢; omega
            exact spansDisjoint_elim (hv.slots_disjoint (i := jP) (j := idx) (by rw [hSL]; exact hjP) (by rw [hSL]; exact hi') hne) hInP hxS
          rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hDisjSlotP (by omega) (by omega) hS.hNd1 p1Pre hS.hP1Get hS.hLiveP1.2.1,
                   hDisjSlotP (by omega) (by omega) hS.hNd3 p3Pre hS.hP3Get hS.hLiveP3.2.1⟩
          · exact ⟨hDisjSlotP (by omega) (by omega) hS.hNd3 p3Pre hS.hP3Get hS.hLiveP3.2.1,
                   hDisjSlotP (by omega) (by omega) hS.hNd1 p1Pre hS.hP1Get hS.hLiveP1.2.1⟩
      · have hSt : (txAccSpecs c metas signers)[idx].stride = 8 := by unfold SerializedAccSpec.stride; simp [hD]
        exact hSlotNotData idx hi' (by omega) (by omega) (by omega) (by omega) x (by unfold inSpan at hx ⊢; rw [hSt]; exact hx)

private theorem op23_settle_step_decomp
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {kCnt : Nat} {sf13 : SvmState} {dPre p1Pre p3Pre : ChainAcct}
    (hS : Op23SetupProp df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre)
    {i : Nat} (hi : i < kCnt) {s_i : SvmState}
    (hSpLe : s_i.stackSp.toNat ≤ (STACK_MEM_HI - 912).toNat)
    (hRoom : StackRoom s_i ((kCnt - i) * 2232))
    (hStk : ∀ x : UInt64, (STACK_MEM_HI - 880).toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → s_i.mem x = sf13.mem x)
    (hLoopI : Program.settleMatcherOffersLoop
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
      (STACK_MEM_HI - 576) (UInt64.ofNat i) s_i = .ok () sPost) :
    let specs := txAccSpecs c metas signers
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
    let fT := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
    let fL := AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)
    let mDataI := AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + i))
    let argsBuf := STACK_MEM_HI - 912
    ∃ (mode : UInt8) (sa5 sNext : SvmState) (fLData fSData : Ptr),
      ((fLData = fT ∧ fSData = fL) ∨ (fLData = fL ∧ fSData = fT)) ∧
      sa5.stackSp = s_i.stackSp ∧
      StackRoom sa5 2232 ∧
      (∀ x : UInt64, (x.toNat < (STACK_MEM_HI - 912).toNat ∨ (STACK_MEM_HI - 880).toNat ≤ x.toNat) → sa5.mem x = s_i.mem x) ∧
      sa5.readU64 (argsBuf + 0) = AccountView.keyPtr (accPtr ACC_MEM_LO specs (6 + i)) ∧
      sa5.readU64 (argsBuf + 32) = STACK_MEM_HI - 872 ∧
      ((mode = 4 ∧ Program.tradeNettedCore dData mDataI fLData fSData argsBuf sa5 = .ok () sNext) ∨
       (mode ≠ 4 ∧ Program.tradeCore dData mDataI fLData fSData argsBuf sa5 = .ok () sNext)) ∧
      Program.settleMatcherOffersLoop dData fT fL (STACK_MEM_HI - 576) (UInt64.ofNat (i + 1)) sNext = .ok () sPost := by
  let specs := txAccSpecs c metas signers
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let fT := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fL := AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)
  let ctxBuf := STACK_MEM_HI - 576
  let mktArr := STACK_MEM_HI - 104
  let argsBuf := STACK_MEM_HI - 912
  let ixPtr := afterAccsPtr ACC_MEM_LO specs + 8
  have hKLe := hS.hkLe; have hLen := hS.hLen
  have hModI : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hModK : (UInt64.ofNat kCnt).toNat = kCnt := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLt8 : UInt64.ofNat i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by rw [hModI]; change _ < 8; omega)
  have hLtK : UInt64.ofNat i < UInt64.ofNat kCnt := UInt64.lt_iff_toNat_lt.mpr (by rw [hModI, hModK]; exact hi)
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hCtxNat : ctxBuf.toNat = 0x300000000 - 576 := by decide
  have hMktNat : mktArr.toNat = 0x300000000 - 104 := by decide
  have hArgsNat : argsBuf.toNat = 0x300000000 - 912 := by decide
  have h880Nat : (STACK_MEM_HI - 880).toNat = 0x300000000 - 880 := by decide
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl
  have hRdStk64 : ∀ base o : UInt64, (STACK_MEM_HI - 880).toNat ≤ (base + o).toNat →
      (base + o).toNat + 8 ≤ STACK_MEM_HI.toNat → s_i.readU64 (base + o) = sf13.readU64 (base + o) := fun base o h1 h2 =>
    readU64_eq_of_memEqRange (Nat.le_trans h2 (Nat.le_of_lt STACK_MEM_HI.toNat_lt)) fun x hx =>
      hStk x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; omega)
  have hCtxRd : ∀ c : UInt64, c.toNat ≤ 32 → s_i.readU64 (ctxBuf + c) = sf13.readU64 (ctxBuf + c) := fun c hc => by
    have hNW : (ctxBuf + c).toNat = ctxBuf.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact hRdStk64 ctxBuf c (by rw [hNW]; omega) (by rw [hNW]; omega)
  have hCtx0 : s_i.readU64 (ctxBuf + 0) = ixPtr := (hCtxRd 0 (by decide)).trans hS.hSf13Ctx0
  have hCtx8 : s_i.readU64 (ctxBuf + 8) = mktArr := (hCtxRd 8 (by decide)).trans hS.hSf13Ctx8
  have hCtx16 : s_i.readU64 (ctxBuf + 16) = AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) := (hCtxRd 16 (by decide)).trans hS.hSf13Ctx16
  have hCtx24 : s_i.readU64 (ctxBuf + 24) = UInt64.ofNat kCnt := (hCtxRd 24 (by decide)).trans hS.hSf13Ctx24
  have hCtx32 : s_i.readU64 (ctxBuf + 32) = argsBuf := (hCtxRd 32 (by decide)).trans hS.hSf13Ctx32
  have hArgs32 : s_i.readU64 (argsBuf + 32) = STACK_MEM_HI - 872 :=
    (hRdStk64 argsBuf 32 (by rw [u64_add_toNat_noWrap (by omega), hArgsNat, h32n]; omega)
      (by rw [u64_add_toNat_noWrap (by omega), hArgsNat, h32n]; omega)).trans hS.hSf13Args32
  have hi8 : UInt64.ofNat i * 8 = UInt64.ofNat (i * 8) := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_mul, hModI, h8n, UInt64.toNat_ofNat'])
  have hMktI : s_i.readU64 (mktArr + UInt64.ofNat i * 8) = accPtr ACC_MEM_LO specs (6 + i) := by
    rw [hi8]
    have hNW : (mktArr + UInt64.ofNat (i * 8)).toNat = mktArr.toNat + i * 8 :=
      u64_add_ofNat_toNat_noWrap (by rw [hMktNat]; omega)
    exact (hRdStk64 mktArr (UInt64.ofNat (i * 8)) (by rw [hNW]; omega) (by rw [hNW]; omega)).trans (hS.hSf13MktArr i hi)
  have hI1Eq : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, hModI, show (1 : UInt64).toNat = 1 from rfl, UInt64.toNat_ofNat'])
  unfold Program.settleMatcherOffersLoop at hLoopI
  simp only [hLt8, ↓reduceDIte] at hLoopI
  have hLoopI := bind_loadU64_ok hLoopI; rw [hCtx24] at hLoopI
  simp only [hLtK, ↓reduceIte] at hLoopI
  have hLoopI := bind_loadU64_ok hLoopI; rw [hCtx0] at hLoopI
  have hLoopI := bind_loadU64_ok hLoopI; rw [hCtx8] at hLoopI
  have hLoopI := bind_loadU64_ok hLoopI; rw [hCtx16] at hLoopI
  have hLoopI := bind_loadU64_ok hLoopI; rw [hCtx32] at hLoopI
  have hLoopI := bind_loadU64_ok hLoopI; rw [hMktI] at hLoopI
  have hLoopI := bind_loadU8_ok hLoopI; have hLoopI := bind_loadU8_ok hLoopI
  have hLoopI := bind_loadU64_ok hLoopI; have hLoopI := bind_loadU64_ok hLoopI
  rw [bind_ok_iff] at hLoopI; rcases hLoopI with ⟨⟨execPrice, fillQty⟩, sVal, hVal, hLoopI⟩
  have hValS := kernel_validateMatcherLeg_spec _ _ _ execPrice fillQty _ s_i sVal hVal
  have hsValEq : s_i = sVal := hValS.1.symm; rw [← hsValEq] at hLoopI
  have hArgsNat : argsBuf.toNat = 0x300000000 - 912 := by decide
  have h912Nat : (STACK_MEM_HI - 912).toNat = 0x300000000 - 912 := by decide
  have hAOff : ∀ c : UInt64, c.toNat ≤ 32 → (argsBuf + c).toNat = (0x300000000 - 912) + c.toNat := fun c hc => by
    rw [u64_add_toNat_noWrap (by rw [hArgsNat]; omega), hArgsNat]
  have hA0 : (argsBuf + 0).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 0 (by decide), show (0 : UInt64).toNat = 0 from rfl]; omega
  have hA8 : (argsBuf + 8).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hA16 : (argsBuf + 16).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega
  have hA24 : (argsBuf + 24).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega
  obtain ⟨sa1, hLoopI, sp1, _, _, rA0, ma1⟩ := storeU64_bind_step hA0 hLoopI
  obtain ⟨sa2, hLoopI, sp2, _, _, _, ma2⟩ := storeU64_bind_step hA8 hLoopI
  obtain ⟨sa3, hLoopI, sp3, _, _, _, ma3⟩ := storeU8_bind_step hLoopI
  obtain ⟨sa4, hLoopI, sp4, _, _, _, ma4⟩ := storeU64_bind_step hA16 hLoopI
  obtain ⟨sa5, hLoopI, sp5, _, _, _, ma5⟩ := storeU64_bind_step hA24 hLoopI
  have hSaSp : sa5.stackSp = s_i.stackSp := sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1)))
  have hSaOut : ∀ x : UInt64, (x.toNat < (STACK_MEM_HI - 912).toNat ∨ (STACK_MEM_HI - 880).toNat ≤ x.toNat) → sa5.mem x = s_i.mem x := fun x hx => by
    have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have h9n : (9 : UInt64).toNat = 9 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
    have h24n : (24 : UInt64).toNat = 24 := rfl
    rw [ma5 x (by unfold inSpanNat; rw [hAOff 24 (by decide)]; omega),
        ma4 x (by unfold inSpanNat; rw [hAOff 16 (by decide)]; omega),
        ma3 x (fun h => by have := congrArg UInt64.toNat h; rw [hAOff 9 (by decide)] at this; omega),
        ma2 x (by unfold inSpanNat; rw [hAOff 8 (by decide)]; omega),
        ma1 x (by unfold inSpanNat; rw [hAOff 0 (by decide)]; omega)]
  have hSaA0 : sa5.readU64 (argsBuf + 0) = AccountView.keyPtr (accPtr ACC_MEM_LO specs (6 + i)) := by
    have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have h9n : (9 : UInt64).toNat = 9 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
    have h24n : (24 : UInt64).toNat = 24 := rfl
    refine (readU64_eq_of_memEqRange hA0 fun x hx => ?_).trans rA0
    have hX : argsBuf.toNat ≤ x.toNat ∧ x.toNat < argsBuf.toNat + 8 := by unfold inSpan at hx; rw [hAOff 0 (by decide), h0n] at hx; rw [hArgsNat]; exact hx
    rw [ma5 x (by unfold inSpanNat; rw [hAOff 24 (by decide)]; omega),
        ma4 x (by unfold inSpanNat; rw [hAOff 16 (by decide)]; omega),
        ma3 x (fun h => by have := congrArg UInt64.toNat h; rw [hAOff 9 (by decide)] at this; omega),
        ma2 x (by unfold inSpanNat; rw [hAOff 8 (by decide)]; omega)]
  have hSaA32 : sa5.readU64 (argsBuf + 32) = STACK_MEM_HI - 872 := by
    have h32n : (32 : UInt64).toNat = 32 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have hNW32 : (argsBuf + 32).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 32 (by decide)]; omega
    refine (readU64_eq_of_memEqRange hNW32 fun x hx => hSaOut x (Or.inr (by
      unfold inSpan at hx; rw [hAOff 32 (by decide)] at hx; omega))).trans hArgs32
  have hSaRoom : StackRoom sa5 2232 := by
    have h2232 : 2232 ≤ (kCnt - i) * 2232 := Nat.le_mul_of_pos_left 2232 (by omega)
    exact ⟨by rw [hSaSp]; have := hRoom.1; omega, by rw [hSaSp]; exact hRoom.2⟩
  let mode := s_i.readU8 (ixPtr + (2 + UInt64.ofNat i * 18))
  let tLong := s_i.readU8 (ixPtr + (2 + UInt64.ofNat i * 18 + 1))
  let fLData := if tLong != 0 then fT else fL
  let fSData := if tLong != 0 then fL else fT
  have hPair : (fLData = fT ∧ fSData = fL) ∨ (fLData = fL ∧ fSData = fT) := by
    by_cases htl : (tLong != 0) = true
    · left; exact ⟨by simp [fLData, htl], by simp [fSData, htl]⟩
    · right; exact ⟨by simp [fLData, htl], by simp [fSData, htl]⟩
  by_cases hM4 : (mode == 4) = true
  · have hM4Eq : mode = 4 := beq_iff_eq.mp hM4
    have hM4' : (s_i.readU8 (ixPtr + (2 + UInt64.ofNat i * 18)) == 4) = true := hM4
    simp only [hM4', ↓reduceIte] at hLoopI
    rw [bind_ok_iff] at hLoopI; rcases hLoopI with ⟨_, sNext, hCore, hRest⟩
    rw [hI1Eq] at hRest
    exact ⟨mode, sa5, sNext, fLData, fSData, hPair, hSaSp, hSaRoom, hSaOut, hSaA0, hSaA32, Or.inl ⟨hM4Eq, hCore⟩, hRest⟩
  · have hM4Ne : mode ≠ 4 := fun he => hM4 (beq_iff_eq.mpr he)
    have hM4' : (s_i.readU8 (ixPtr + (2 + UInt64.ofNat i * 18)) == 4) = false := Bool.eq_false_iff.mpr hM4
    simp only [hM4', Bool.false_eq_true, ↓reduceIte] at hLoopI
    rw [bind_ok_iff] at hLoopI; rcases hLoopI with ⟨_, sNext, hCore, hRest⟩
    rw [hI1Eq] at hRest
    exact ⟨mode, sa5, sNext, fLData, fSData, hPair, hSaSp, hSaRoom, hSaOut, hSaA0, hSaA32, Or.inr ⟨hM4Ne, hCore⟩, hRest⟩

private theorem svm_coh_of_commitTx
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hND : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p p' : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLive : isLivePflAcct df.percProgId p)
    {s : SvmState} (hCommit : (commitTx c metas signers s).accts (metas[j]'hj).key = some p')
    (hLive' : isLivePflAcct df.percProgId p') (hDex' : acctPflDex p' = df.dexKey)
    (hByte' : ∀ i < p.data.size, byteArrayRead p'.data i = s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hU64' : ∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 p'.data off = s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hPk' : ∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey p'.data off = readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    {mktKey : Pubkey} (hCoh : ChainMktLegCoherent df (commitTx c metas signers s) mktKey) :
    SvmPflMktCoherent mktKey (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) s := fun slotIdx hi hAct hMkt => by
  have hi8 : slotIdx < 8 := hi; have hf := txSlot_spanValid df.percProgId hB hj hND hGet (sz := PflOff.size) hLive.2.1
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
  have hSzP : p.data.size = 976 := hLive.2.1; have hMO : LegOff.market.toNat = 16 := rfl
  have hA : acctLegActive p' slotIdx = s.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotIdx) + LegOff.active) := by
    unfold acctLegActive; have : LegOff.active.toNat = 0 := rfl; rw [hByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; omega), txSlot_legOff_eq hf hi8 (by decide)]; rfl
  have hS : acctLegSide p' slotIdx = s.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotIdx) + LegOff.side) := by
    unfold acctLegSide; have : LegOff.side.toNat = 1 := rfl; rw [hByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 1 < _; omega), txSlot_legOff_eq hf hi8 (by decide)]; rfl
  have hM : acctLegMarket p' slotIdx = readPubkey s (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotIdx) + LegOff.market) := by
    unfold acctLegMarket; rw [hPk' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP, hMO]; omega), txSlot_legOff_eq hf hi8 (by decide)]
  have hR : acctLegRawBasis p' slotIdx = s.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotIdx) + LegOff.rawBasis) := by
    unfold acctLegRawBasis; rw [hU64' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 48 + 8 ≤ _; omega), txSlot_legOff_eq hf hi8 (by decide)]
  rw [← hS, ← hR]; exact hCoh (metas[j]'hj).key p' slotIdx hCommit hLive' hDex' hi (by rwa [hA]) (by rwa [hM])

private theorem kSide_ite_nat' {mData : Ptr} {s : SvmState} {kl ks : UInt64} {sd : UInt8}
    (hKL : s.readU64 (mData + MktOff.kLong) = kl) (hKS : s.readU64 (mData + MktOff.kShort) = ks) :
    (s.readU64 (mData + if sd == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat =
      if sd == SIDE_LONG then kl.toNat else ks.toNat := by
  by_cases hL : (sd == SIDE_LONG) = true <;> simp [hL, hKL, hKS]

private theorem svm_noSatLoss_of_commitTx
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {jM jP : Nat} (_hjM : jM < metas.length) (hjP : jP < metas.length)
    (hNDP : ((txAccSpecs c metas signers)[jP]'(by rw [txAccSpecs_length]; exact hjP)).isDup = false)
    {mktKey : Pubkey} {m m' p p' : ChainAcct} {s : SvmState}
    (hLiveM : isLiveMktAcct df.percProgId m)
    (hPGet : c.accts (metas[jP]'hjP).key = some p) (hLiveP : isLivePflAcct df.percProgId p)
    (hMCommit : (commitTx c metas signers s).accts mktKey = some m')
    (hLiveM' : isLiveMktAcct df.percProgId m') (hDexM' : acctMktDex m' = df.dexKey) (hStM' : acctMktStatus m' = STATUS_ACTIVE)
    (hPCommit : (commitTx c metas signers s).accts (metas[jP]'hjP).key = some p')
    (hLiveP' : isLivePflAcct df.percProgId p') (hDexP' : acctPflDex p' = df.dexKey)
    (hMU64' : ∀ off, off + 8 ≤ m.data.size → byteArrayReadU64 m'.data off = s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + UInt64.ofNat off))
    (hPByte' : ∀ i < p.data.size, byteArrayRead p'.data i = s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat i))
    (hPU64' : ∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 p'.data off = s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat off))
    (hPPk' : ∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey p'.data off = readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat off))
    (hNS : ChainMktNoSatLoss df (commitTx c metas signers s) mktKey) :
    SvmMktNoSatLoss mktKey (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) s := fun slotIdx hi hAct hMkt hSide hRaw hK => by
  have hi8 : slotIdx < 8 := hi; have hf := txSlot_spanValid df.percProgId hB hjP hNDP hPGet (sz := PflOff.size) hLiveP.2.1
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
  have hSzP : p.data.size = 976 := hLiveP.2.1; have hMO : LegOff.market.toNat = 16 := rfl
  have hSzM : m.data.size = 464 := hLiveM.2.1
  have hKL : acctMktKLong m' = s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.kLong) := by
    unfold acctMktKLong; rw [hMU64' MktOff.kLong.toNat (by rw [hSzM]; decide), UInt64.ofNat_toNat]
  have hKS : acctMktKShort m' = s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.kShort) := by
    unfold acctMktKShort; rw [hMU64' MktOff.kShort.toNat (by rw [hSzM]; decide), UInt64.ofNat_toNat]
  have hA : acctLegActive p' slotIdx = s.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) (UInt64.ofNat slotIdx) + LegOff.active) := by
    unfold acctLegActive; have : LegOff.active.toNat = 0 := rfl; rw [hPByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; omega), txSlot_legOff_eq hf hi8 (by decide)]; rfl
  have hS : acctLegSide p' slotIdx = s.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) (UInt64.ofNat slotIdx) + LegOff.side) := by
    unfold acctLegSide; have : LegOff.side.toNat = 1 := rfl; rw [hPByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 1 < _; omega), txSlot_legOff_eq hf hi8 (by decide)]; rfl
  have hM : acctLegMarket p' slotIdx = readPubkey s (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) (UInt64.ofNat slotIdx) + LegOff.market) := by
    unfold acctLegMarket; rw [hPPk' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP, hMO]; omega), txSlot_legOff_eq hf hi8 (by decide)]
  have hR : acctLegRawBasis p' slotIdx = s.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) (UInt64.ofNat slotIdx) + LegOff.rawBasis) := by
    unfold acctLegRawBasis; rw [hPU64' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 48 + 8 ≤ _; omega), txSlot_legOff_eq hf hi8 (by decide)]
  have hE : acctLegEntryK p' slotIdx = s.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) (UInt64.ofNat slotIdx) + LegOff.entryK) := by
    unfold acctLegEntryK; rw [hPU64' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 56 + 8 ≤ _; omega), txSlot_legOff_eq hf hi8 (by decide)]
  have hk := kSide_ite_nat' hKL.symm hKS.symm (sd := acctLegSide p' slotIdx)
  have hNSj := hNS m' hMCommit hLiveM' hDexM' hStM' (metas[jP]'hjP).key p' slotIdx hPCommit hLiveP' hDexP' hi (by rwa [hA]) (by rwa [hM]) (by rwa [hS]) (by rwa [hR])
  rw [← hS, ← hE] at hK; rw [← hS, ← hR, ← hE]; rw [hk] at hK; rw [hk]; exact hNSj hK

theorem otherPubkeyCohPres_legChainEq
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hND : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p p1 p2 : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLive : isLivePflAcct df.percProgId p)
    {s1 s2 : SvmState}
    (hCom1 : (commitTx c metas signers s1).accts (metas[j]'hj).key = some p1)
    (hSz1 : p1.data.size = p.data.size) (hLive1 : isLivePflAcct df.percProgId p1) (hDex1 : acctPflDex p1 = df.dexKey)
    (hByte1 : ∀ i < p.data.size, byteArrayRead p1.data i = s1.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hU64_1 : ∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 p1.data off = s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hPk1 : ∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey p1.data off = readPubkey s1 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hCom2 : (commitTx c metas signers s2).accts (metas[j]'hj).key = some p2)
    (hSz2 : p2.data.size = p.data.size) (hLive2 : isLivePflAcct df.percProgId p2) (hDex2 : acctPflDex p2 = df.dexKey)
    (hByte2 : ∀ i < p.data.size, byteArrayRead p2.data i = s2.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hU64_2 : ∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 p2.data off = s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hPk2 : ∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey p2.data off = readPubkey s2 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    {mktI mktKey : Pubkey} (hne : mktI ≠ mktKey)
    (hOC : OtherPubkeyCohPres mktI (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) s1 s2) :
    ∀ sd slotIdx, slotIdx < MAX_LEGS.toNat →
      legSideRawBasis df (commitTx c metas signers s2) mktKey sd (metas[j]'hj).key slotIdx =
        legSideRawBasis df (commitTx c metas signers s1) mktKey sd (metas[j]'hj).key slotIdx ∧
      legSideEntryK df (commitTx c metas signers s2) mktKey sd (metas[j]'hj).key slotIdx =
        legSideEntryK df (commitTx c metas signers s1) mktKey sd (metas[j]'hj).key slotIdx := by
  intro sd slotIdx hi
  have hP1 := commitTx_pfl_unreal_post hB hj hND hGet hLive hCom1 hSz1 hByte1 hU64_1 hPk1 hLive1 hDex1
  have hP2 := commitTx_pfl_unreal_post hB hj hND hGet hLive hCom2 hSz2 hByte2 hU64_2 hPk2 hLive2 hDex2
  rw [hP2.1 mktKey sd slotIdx hi, hP2.2.1 mktKey sd slotIdx hi, hP1.1 mktKey sd slotIdx hi, hP1.2.1 mktKey sd slotIdx hi]
  let fD := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
  let lp := Program.legPtrAt fD (UInt64.ofNat slotIdx)
  rcases (hOC.other slotIdx hi).2 with h0 | hMI | ⟨h1, h2, h3, h4, h5⟩
  · have hZ1 : ∀ {st : SvmState},
        st.readU8 (Program.legPtrAt fD (UInt64.ofNat slotIdx) + LegOff.active) = 0 ∨
        readPubkey st (Program.legPtrAt fD (UInt64.ofNat slotIdx) + LegOff.market) = mktI →
        svmLegSideRaw mktKey sd fD st slotIdx = 0 ∧ svmLegSideEntryK mktKey sd fD st slotIdx = 0 := by
      rintro st (ha | hm)
      · exact ⟨by unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; simp [ha],
               by unfold svmLegSideEntryK; dsimp only; simp [ha]⟩
      · exact ⟨by unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; simp [hm, beq_false_of_ne hne],
               by unfold svmLegSideEntryK; dsimp only; simp [hm, beq_false_of_ne hne]⟩
    have hZ2 := hZ1 (Or.inl h0)
    by_cases ha1 : s1.readU8 (lp + LegOff.active) = 0
    · have z1 := hZ1 (Or.inl ha1); exact ⟨hZ2.1.trans z1.1.symm, hZ2.2.trans z1.2.symm⟩
    · by_cases hm1 : readPubkey s1 (lp + LegOff.market) = mktI
      · have z1 := hZ1 (Or.inr hm1); exact ⟨hZ2.1.trans z1.1.symm, hZ2.2.trans z1.2.symm⟩
      · obtain ⟨h1', h2', h3', h4', h5'⟩ := (hOC.other slotIdx hi).1 ha1 hm1
        exact ⟨by unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [h1', h2', h3', h4'],
               by unfold svmLegSideEntryK; dsimp only; rw [h1', h2', h3', h5']⟩
  · have hZ1 : ∀ {st : SvmState},
        st.readU8 (Program.legPtrAt fD (UInt64.ofNat slotIdx) + LegOff.active) = 0 ∨
        readPubkey st (Program.legPtrAt fD (UInt64.ofNat slotIdx) + LegOff.market) = mktI →
        svmLegSideRaw mktKey sd fD st slotIdx = 0 ∧ svmLegSideEntryK mktKey sd fD st slotIdx = 0 := by
      rintro st (ha | hm)
      · exact ⟨by unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; simp [ha],
               by unfold svmLegSideEntryK; dsimp only; simp [ha]⟩
      · exact ⟨by unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; simp [hm, beq_false_of_ne hne],
               by unfold svmLegSideEntryK; dsimp only; simp [hm, beq_false_of_ne hne]⟩
    have hZ2 := hZ1 (Or.inr hMI)
    by_cases ha1 : s1.readU8 (lp + LegOff.active) = 0
    · have z1 := hZ1 (Or.inl ha1); exact ⟨hZ2.1.trans z1.1.symm, hZ2.2.trans z1.2.symm⟩
    · by_cases hm1 : readPubkey s1 (lp + LegOff.market) = mktI
      · have z1 := hZ1 (Or.inr hm1); exact ⟨hZ2.1.trans z1.1.symm, hZ2.2.trans z1.2.symm⟩
      · obtain ⟨h1', h2', h3', h4', h5'⟩ := (hOC.other slotIdx hi).1 ha1 hm1
        exact ⟨by unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [h1', h2', h3', h4'],
               by unfold svmLegSideEntryK; dsimp only; rw [h1', h2', h3', h5']⟩
  · exact ⟨by unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4],
           by unfold svmLegSideEntryK; dsimp only; rw [h1, h2, h3, h5]⟩

theorem otherPubkeyCohPres_preserves_chainNoSatLoss_slot
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hND : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p p1 p2 m' : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLive : isLivePflAcct df.percProgId p)
    {s1 s2 : SvmState}
    (hCom1 : (commitTx c metas signers s1).accts (metas[j]'hj).key = some p1)
    (hLive1 : isLivePflAcct df.percProgId p1) (hDex1 : acctPflDex p1 = df.dexKey)
    (hByte1 : ∀ i < p.data.size, byteArrayRead p1.data i = s1.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hU64_1 : ∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 p1.data off = s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hPk1 : ∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey p1.data off = readPubkey s1 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hByte2 : ∀ i < p.data.size, byteArrayRead p2.data i = s2.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hU64_2 : ∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 p2.data off = s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hPk2 : ∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey p2.data off = readPubkey s2 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    {mktI mktKey : Pubkey} (hne : mktI ≠ mktKey)
    (hM1 : (commitTx c metas signers s1).accts mktKey = some m')
    (hLM' : isLiveMktAcct df.percProgId m') (hDM' : acctMktDex m' = df.dexKey) (hStM' : acctMktStatus m' = STATUS_ACTIVE)
    (hOC : OtherPubkeyCohPres mktI (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) s1 s2)
    (hNS1 : ChainMktNoSatLoss df (commitTx c metas signers s1) mktKey) :
    ∀ slotIdx < MAX_LEGS.toNat, acctLegActive p2 slotIdx ≠ 0 → acctLegMarket p2 slotIdx = mktKey →
      let side := acctLegSide p2 slotIdx; let rawB := (acctLegRawBasis p2 slotIdx).toNat
      let entryK := (acctLegEntryK p2 slotIdx).toNat
      let kSide := if side == SIDE_LONG then (acctMktKLong m').toNat else (acctMktKShort m').toNat
      side ≠ SIDE_FLAT → 0 < rawB → kSide < entryK → rawB * (entryK - kSide) ≤ (UInt64.size - 1) * D_PNL := fun slotIdx hi hAct hMkt hSide hRaw hK => by
  have hi8 : slotIdx < 8 := hi; have hf := txSlot_spanValid df.percProgId hB hj hND hGet (sz := PflOff.size) hLive.2.1
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
  have hSzP : p.data.size = 976 := hLive.2.1; have hMO : LegOff.market.toNat = 16 := rfl
  have hRd : ∀ {st : SvmState} {pa : ChainAcct},
      (∀ i < p.data.size, byteArrayRead pa.data i = st.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i)) →
      (∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 pa.data off = st.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off)) →
      (∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey pa.data off = readPubkey st (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off)) →
      let lp := Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotIdx)
      acctLegActive pa slotIdx = st.readU8 (lp + LegOff.active) ∧ acctLegSide pa slotIdx = st.readU8 (lp + LegOff.side) ∧
      acctLegMarket pa slotIdx = readPubkey st (lp + LegOff.market) ∧ acctLegRawBasis pa slotIdx = st.readU64 (lp + LegOff.rawBasis) ∧
      acctLegEntryK pa slotIdx = st.readU64 (lp + LegOff.entryK) := fun {st pa} hB' hU' hP' =>
    ⟨by unfold acctLegActive; have : LegOff.active.toNat = 0 := rfl; rw [hB' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; omega), txSlot_legOff_eq hf hi8 (by decide)]; rfl,
     by unfold acctLegSide; have : LegOff.side.toNat = 1 := rfl; rw [hB' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 1 < _; omega), txSlot_legOff_eq hf hi8 (by decide)]; rfl,
     by unfold acctLegMarket; rw [hP' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP, hMO]; omega), txSlot_legOff_eq hf hi8 (by decide)],
     by unfold acctLegRawBasis; rw [hU' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 48 + 8 ≤ _; omega), txSlot_legOff_eq hf hi8 (by decide)],
     by unfold acctLegEntryK; rw [hU' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 56 + 8 ≤ _; omega), txSlot_legOff_eq hf hi8 (by decide)]⟩
  obtain ⟨hA1, hS1, hM1', hR1, hE1⟩ := hRd hByte1 hU64_1 hPk1
  obtain ⟨hA2, hS2, hM2, hR2, hE2⟩ := hRd hByte2 hU64_2 hPk2
  rcases (hOC.other slotIdx hi8).2 with h0 | hMI | ⟨ha, hs, hm, hr, he⟩
  · rw [hA2] at hAct; exact absurd h0 hAct
  · rw [hM2] at hMkt; exact absurd (hMI.symm.trans hMkt) hne
  · have hNSj := hNS1 m' hM1 hLM' hDM' hStM' (metas[j]'hj).key p1 slotIdx hCom1 hLive1 hDex1 hi8
      (by rwa [hA1, ← ha, ← hA2]) (by rwa [hM1', ← hm, ← hM2]) (by rwa [hS1, ← hs, ← hS2]) (by rwa [hR1, ← hr, ← hR2])
    rw [hS2, hs, ← hS1, hR2, hr, ← hR1, hE2, he, ← hE1]; rw [hS2, hs, ← hS1, hE2, he, ← hE1] at hK; exact hNSj hK

/-! ===========================================================================
    SECTION 4: `Op23LoopInv`, LOOP STEP INDUCTION, & CHAIN SOLVENCY LIFT
    =========================================================================== -/

private theorem pfl_immutable_not_mut {fData : Ptr} (hf : PflPtrValid fData) :
    (∀ b : Nat, b < 4 → ¬ PflMutableFootprint fData (fData + UInt64.ofNat b)) ∧
    (∀ b : Nat, b < 32 → ¬ PflMutableFootprint fData (fData + PflOff.dex + UInt64.ofNat b)) := by
  have hSz : PflOff.size.toNat = 976 := rfl
  have h16 : PflOff.totalLockedMm.toNat = 16 := rfl; have h24 : PflOff.dex.toNat = 24 := rfl
  have h88 : PflOff.capital.toNat = 88 := rfl; have h96 : PflOff.totalMm.toNat = 96 := rfl
  have h104 : PflOff.totalIm.toNat = 104 := rfl; have h144 : PflOff.headerSize.toNat = 144 := rfl
  have hRem : (PflOff.size - PflOff.headerSize).toNat = 832 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hF := hf.2
  have hOff : ∀ o : UInt64, o.toNat ≤ 144 → (fData + o).toNat = fData.toNat + o.toNat := fun o ho =>
    u64_add_toNat_noWrap (by omega)
  refine ⟨fun b hb hM => ?_, fun b hb hM => ?_⟩
  · have hA : (fData + UInt64.ofNat b).toNat = fData.toNat + b := by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
    rcases hM with h | h | h | h | h <;> unfold inSpan at h <;>
      first | (rw [hOff _ (by omega)] at h; omega) | (rw [hOff _ (by omega), hRem] at h; omega)
  · have hD : (fData + PflOff.dex).toNat = fData.toNat + 24 := by rw [hOff _ (by omega), h24]
    have hA : (fData + PflOff.dex + UInt64.ofNat b).toNat = fData.toNat + 24 + b := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [hD]; omega), hD]
    rcases hM with h | h | h | h | h <;> unfold inSpan at h <;>
      first | (rw [hOff _ (by omega)] at h; omega) | (rw [hOff _ (by omega), hRem] at h; omega)

private theorem mkt_immutable_not_mut {mData : Ptr} (hm : MktPtrValid mData)
    {off len : Nat} (hDisj : off + len ≤ 176 ∨ (256 ≤ off ∧ off + len ≤ 272)) :
    ∀ b : Nat, b < len → ¬ MktTradeMutableFootprint mData (mData + UInt64.ofNat (off + b)) := fun b hb hM => by
  have hSz : MktOff.size.toNat = 464 := rfl
  have hM2 := hm.2
  have hA : (mData + UInt64.ofNat (off + b)).toNat = mData.toNat + (off + b) :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hOff : ∀ o : UInt64, o.toNat ≤ 456 → (mData + o).toNat = mData.toNat + o.toNat := fun o ho =>
    u64_add_toNat_noWrap (by omega)
  have hIns : MktOff.insurance.toNat = 184 := rfl; have hFr : MktOff.insFronted.toNat = 360 := rfl
  have hRp : MktOff.realizedPool.toNat = 176 := rfl; have hTp : MktOff.totalPosPnl.toNat = 192 := rfl
  have hOL : MktOff.oiLong.toNat = 208 := rfl; have hOS : MktOff.oiShort.toNat = 216 := rfl
  have hRL : MktOff.rawBasisLong.toNat = 224 := rfl; have hRS : MktOff.rawBasisShort.toNat = 232 := rfl
  have hAL : MktOff.adlLong.toNat = 240 := rfl; have hAS : MktOff.adlShort.toNat = 248 := rfl
  have hAct : MktOff.activeLegs.toNat = 288 := rfl; have hRew : MktOff.rewardAccrued.toNat = 304 := rfl
  have hCF : MktOff.cumFronted.toNat = 440 := rfl; have hCR : MktOff.cumRepaid.toNat = 448 := rfl
  rcases hM with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    unfold inSpan at h <;> rw [hOff _ (by omega)] at h <;> omega

private structure CoreSlotEnv (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (hCpi : VerifyCpiHandler)
    (kCnt : Nat) (sf13 : SvmState) (dPre p1Pre p3Pre : ChainAcct) : Prop where
  hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
  hfTV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
  hfLV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
  hMktV : ∀ j, j < kCnt → MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)))
  hDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) PflOff.size
  hDFL : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) PflOff.size
  hTL : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) PflOff.size
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) PflOff.size
  hDMi : ∀ j, j < kCnt → spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))) MktOff.size
  hMiT : ∀ j, j < kCnt → spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))) MktOff.size
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) PflOff.size
  hMiL : ∀ j, j < kCnt → spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))) MktOff.size
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) PflOff.size
  hMiMj : ∀ j1 j2, j1 < kCnt → j2 < kCnt → j1 ≠ j2 →
    spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j1))) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j2))) MktOff.size

private theorem mkCoreSlotEnv
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {kCnt : Nat} {sf13 : SvmState} {dPre p1Pre p3Pre : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix)
    (hS : Op23SetupProp df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre) :
    CoreSlotEnv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre := by
  have hL := hS.hLen; have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have mkV : ∀ {idx : Nat} (hi : idx < metas.length)
      (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).isDup = false)
      {sz : UInt64} (hFit : sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size),
      SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) sz := fun {idx} hi hnd {sz} hFit => by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
    have ⟨hDP, _, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hi hnd
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    exact ⟨by have := hI.1; omega, by have := hI.2.1; omega⟩
  have mkDisj : ∀ {i1 i2 : Nat} (hi1 : i1 < metas.length) (hi2 : i2 < metas.length) (hne : i1 ≠ i2)
      (hnd1 : ((txAccSpecs c metas signers)[i1]'(by rw [hSL]; exact hi1)).isDup = false)
      (hnd2 : ((txAccSpecs c metas signers)[i2]'(by rw [hSL]; exact hi2)).isDup = false)
      {sz1 sz2 : UInt64}
      (hf1 : sz1.toNat ≤ (c.acctOrEmpty (metas[i1]'hi1).key).data.size)
      (hf2 : sz2.toNat ≤ (c.acctOrEmpty (metas[i2]'hi2).key).data.size),
      spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i1)) sz1
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i2)) sz2 := fun {i1 i2} hi1 hi2 hne hnd1 hnd2 {sz1 sz2} hf1 hf2 => by
    have hSD := (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB hi1 hi2 hne hnd1 hf1).1
    have ⟨hDP2, hBLo2, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hi2 hnd2
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold spansDisjoint at hSD ⊢; rcases hSD with h | h; left; omega; right; omega
  have hS0 : (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; rfl
  have hS1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 976 := by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; rfl
  have hS3 : (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = 976 := by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; rfl
  have hSM : ∀ j (hj : j < kCnt), (c.acctOrEmpty (metas[6 + j]'(by omega)).key).data.size = 464 := fun j hj => by
    obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre j hj; unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; rfl
  exact {
    hdV := mkV (by omega) hS.hNd0 (by rw [hS0]; decide)
    hfTV := mkV (by omega) hS.hNd1 (by rw [hS1]; decide)
    hfLV := mkV (by omega) hS.hNd3 (by rw [hS3]; decide)
    hMktV := fun j hj => mkV (by omega) (hS.hMktNd j hj) (by rw [hSM j hj]; decide)
    hDM := mkDisj (by omega) (by omega) (by omega) hS.hNd0 hS.hNd1 (by rw [hS0]; decide) (by rw [hS1]; decide)
    hDFL := mkDisj (by omega) (by omega) (by omega) hS.hNd0 hS.hNd3 (by rw [hS0]; decide) (by rw [hS3]; decide)
    hTL := mkDisj (by omega) (by omega) (by omega) hS.hNd1 hS.hNd3 (by rw [hS1]; decide) (by rw [hS3]; decide)
    hDMi := fun j hj => mkDisj (by omega) (by omega) (by omega) hS.hNd0 (hS.hMktNd j hj) (by rw [hS0]; decide) (by rw [hSM j hj]; decide)
    hMiT := fun j hj => mkDisj (by omega) (by omega) (by omega) (hS.hMktNd j hj) hS.hNd1 (by rw [hSM j hj]; decide) (by rw [hS1]; decide)
    hMiL := fun j hj => mkDisj (by omega) (by omega) (by omega) (hS.hMktNd j hj) hS.hNd3 (by rw [hSM j hj]; decide) (by rw [hS3]; decide)
    hMiMj := fun j1 j2 h1 h2 hne => mkDisj (by omega) (by omega) (by omega) (hS.hMktNd j1 h1) (hS.hMktNd j2 h2) (by rw [hSM j1 h1]; decide) (by rw [hSM j2 h2]; decide)
  }

private def Op23DirtyAll (metas : List TxAccMeta) (kCnt : Nat) (hLen : 6 + kCnt ≤ metas.length) (k : Pubkey) : Prop :=
  k = (metas[0]'(by omega)).key ∨ k = (metas[1]'(by omega)).key ∨
  k = (metas[3]'(by omega)).key ∨ k = (metas[5]'(by omega)).key ∨
  ∃ j : Fin kCnt, k = (metas[6 + j.val]'(by have := j.isLt; omega)).key

private theorem settleLoop_clean_and_slots
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {kCnt : Nat} {sf13 : SvmState} {dPre p1Pre p3Pre : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix)
    (hS : Op23SetupProp df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre)
    (hEnv : CoreSlotEnv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre)
    {i : Nat} (hiLe : i ≤ kCnt) {st : SvmState}
    (hAccOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SettleLoopFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
          (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 i x →
      st.mem x = sf13.mem x) :
    let specs := txAccSpecs c metas signers
    let c' := commitTx c metas signers st
    let k0 := (metas[0]'(by have := hS.hLen; omega)).key
    let k1 := (metas[1]'(by have := hS.hLen; omega)).key
    let k3 := (metas[3]'(by have := hS.hLen; omega)).key
    let k5 := (metas[5]'(by have := hS.hLen; omega)).key
    ((∀ k a, ¬ Op23DirtyAll metas kCnt hS.hLen k → c.accts k = some a → c'.accts k = some a) ∧
     (∀ k p, ¬ Op23DirtyAll metas kCnt hS.hLen k → c'.accts k = some p → 0 < p.data.size → c.accts k = some p)) ∧
    (∀ a', c'.accts k0 = some a' → ¬ isLiveMktAcct df.percProgId a' ∧ ¬ isLivePflAcct df.percProgId a') ∧
    (∀ a', c'.accts k5 = some a' → ¬ isLiveMktAcct df.percProgId a' ∧ ¬ isLivePflAcct df.percProgId a') ∧
    (∃ p1, c'.accts k1 = some p1 ∧ isLivePflAcct df.percProgId p1 ∧ acctPflDex p1 = k0 ∧ p1.data.size = 976 ∧
      (∀ o < 976, byteArrayRead p1.data o = st.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat o)) ∧
      (∀ off, off + 8 ≤ 976 → byteArrayReadU64 p1.data off = st.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat off)) ∧
      (∀ off, off + 32 ≤ 976 → byteArrayReadPubkey p1.data off = readPubkey st (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat off))) ∧
    (∃ p3, c'.accts k3 = some p3 ∧ isLivePflAcct df.percProgId p3 ∧ acctPflDex p3 = k0 ∧ p3.data.size = 976 ∧
      (∀ o < 976, byteArrayRead p3.data o = st.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + UInt64.ofNat o)) ∧
      (∀ off, off + 8 ≤ 976 → byteArrayReadU64 p3.data off = st.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + UInt64.ofNat off)) ∧
      (∀ off, off + 32 ≤ 976 → byteArrayReadPubkey p3.data off = readPubkey st (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + UInt64.ofNat off))) ∧
    (∀ j (hj : j < kCnt), ∃ m mPre, c.accts (metas[6 + j]'(by have := hS.hLen; omega)).key = some mPre ∧
      c'.accts (metas[6 + j]'(by have := hS.hLen; omega)).key = some m ∧
      isLiveMktAcct df.percProgId mPre ∧ isLiveMktAcct df.percProgId m ∧ acctMktDex m = k0 ∧ m.data.size = 464 ∧
      acctMktStatus m = st.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + MktOff.status) ∧
      acctMktKLong m = st.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + MktOff.kLong) ∧
      acctMktKShort m = st.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + MktOff.kShort) ∧
      (∀ o, o + 8 ≤ 464 → byteArrayReadU64 m.data o = st.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + UInt64.ofNat o))) := by
  have hLen := hS.hLen; have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  let s0 := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let fT := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fL := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
  have hSlotMem : ∀ (idx : Nat) (hi : idx < metas.length)
      (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (hne0 : idx ≠ 0) (hne1 : idx ≠ 1) (hne3 : idx ≠ 3)
      (hne5 : idx ≠ 5) (hMktNe : ∀ j, j < i → idx ≠ 6 + j) (x : UInt64),
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (c.acctOrEmpty (metas[idx]'hi).key).data.size x →
      st.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun idx hi hnd hne0 hne1 hne3 hne5 hMktNe x hx => by
    have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 5) (by omega) hS.hNd5
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hNot5 : ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) := fun h5 =>
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 5) (j := idx) (by omega) hi hne5.symm hS.hNd5 hnd (x := x) hx
        (by unfold inSlotFull inSpanNat; omega)
    have hNotLoop : ¬ SettleLoopFootprint dData fT fL (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 i x := by
      have hDisjData : ∀ {j0 : Nat} (hj0 : j0 < metas.length) (hne : j0 ≠ idx)
          (hnd0 : ((txAccSpecs c metas signers)[j0]'(by rw [hSL]; exact hj0)).isDup = false)
          {sz0 : UInt64} (_ : sz0.toNat ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size),
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0)) sz0 x := fun {j0} hj0 hne hnd0 {sz0} hfit0 hIn => by
        have ⟨hDP0, hBLo0, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hj0 hnd0
        exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj0 hi hne hnd0 hnd (x := x) hx
          (by unfold inSlotFull inSpanNat; unfold inSpan at hIn; omega)
      rintro (hD | hT | hL' | ⟨j, _, hj, hM⟩)
      · exact hDisjData (by omega) hne0.symm hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) (dexTradeMutable_subset hEnv.hdV hD)
      · exact hDisjData (by omega) hne1.symm hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) (hT.subset_pfl hEnv.hfTV)
      · exact hDisjData (by omega) hne3.symm hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide) (hL'.subset_pfl hEnv.hfLV)
      · obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre j (Nat.lt_of_lt_of_le hj hiLe)
        exact hDisjData (by omega) (Ne.symm (hMktNe j hj)) (hS.hMktNd j (Nat.lt_of_lt_of_le hj hiLe)) (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide)
          (mktTradeMutable_subset (hEnv.hMktV j (Nat.lt_of_lt_of_le hj hiLe)) hM)
    have hLoX : ACC_MEM_LO.toNat ≤ x.toNat := by
      have := hv.accPtr_toNat (k := idx) (by rw [hSL]; exact Nat.le_of_lt hi)
      have := hv.aboveAccLo; unfold inSlotFull inSpanNat at hx; omega
    exact ((hAccOut x hLoX hNotLoop).trans (hS.hSf13CpiAcc x hLoX hNot5)).trans (congrFun (serializeTxWithCpi_mem ..) x)
  have hClean : (∀ k a, ¬ Op23DirtyAll metas kCnt hLen k → c.accts k = some a → (commitTx c metas signers st).accts k = some a) ∧
      (∀ k p, ¬ Op23DirtyAll metas kCnt hLen k → (commitTx c metas signers st).accts k = some p → 0 < p.data.size → c.accts k = some p) := by
    apply commitTx_clean_accts_of_mem_outside (df := df) hB (Op23DirtyAll metas kCnt hLen)
    intro idx hi hNDt hnd _ x hx
    have hne0 : idx ≠ 0 := fun h => hNDt (Or.inl (by subst h; rfl))
    have hne1 : idx ≠ 1 := fun h => hNDt (Or.inr (Or.inl (by subst h; rfl)))
    have hne3 : idx ≠ 3 := fun h => hNDt (Or.inr (Or.inr (Or.inl (by subst h; rfl))))
    have hne5 : idx ≠ 5 := fun h => hNDt (Or.inr (Or.inr (Or.inr (Or.inl (by subst h; rfl)))))
    have hMktNe : ∀ j, j < i → idx ≠ 6 + j := fun j hj h => hNDt (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨j, Nat.lt_of_lt_of_le hj hiLe⟩, by subst h; rfl⟩))))
    exact hSlotMem idx hi hnd hne0 hne1 hne3 hne5 hMktNe x (by
      unfold inSlotFull inSpanNat at *; have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have h40n : (40 : UInt64).toNat = 40 := rfl
      have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + 40).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 40 :=
        u64_add_toNat_noWrap (by have := hI.2.1; omega)
      rw [h40] at hx; omega)
  have hCoreHdrEq : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).isDup = false),
      idx ≠ 5 →
      (∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + 40) 32 x →
        st.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + 80) 8 x →
        st.mem x = (serializeTx c metas signers ix df.percProgId).mem x) := fun idx hi hnd hne5 => by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
    have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 5) (by omega) hS.hNd5
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h80n : (80 : UInt64).toNat = 80 := rfl
    have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + 40).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 40 :=
      u64_add_toNat_noWrap (by have := hI.2.1; omega)
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + 80).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 80 :=
      u64_add_toNat_noWrap (by have := hI.2.1; omega)
    have hRun : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 40 ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 88 →
        st.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x h1 h2 => by
      have hNot5 : ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ x.toNat ∧
          x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) := fun h5 =>
        inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 5) (j := idx) (by omega) hi hne5.symm hS.hNd5 hnd (x := x)
          (by unfold inSlotFull inSpanNat; have := hI.2.1; omega) (by unfold inSlotFull inSpanNat; omega)
      have hNotData : ∀ {j0 : Nat} (hj0 : j0 < metas.length) (hnd0 : ((txAccSpecs c metas signers)[j0]'(by rw [hSL]; exact hj0)).isDup = false)
          {sz0 : UInt64} (_ : sz0.toNat ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size),
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0)) sz0 x := fun {j0} hj0 hnd0 {sz0} hfit0 hIn => by
        by_cases hEq : j0 = idx
        · subst hEq; have ⟨hDP, _, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hj0 hnd0
          unfold inSpan at hIn; omega
        · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj0 hi hEq hnd0 hnd (x := x)
            (by unfold inSlotFull inSpanNat; have := hI.2.1; omega) (by
              have ⟨hDP, _, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hj0 hnd0
              unfold inSlotFull inSpanNat; unfold inSpan at hIn; omega)
      have hNotLoop : ¬ SettleLoopFootprint dData fT fL (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 i x := by
        rintro (hD | hT | hL' | ⟨j, _, hj, hM⟩)
        · exact hNotData (by omega) hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) (dexTradeMutable_subset hEnv.hdV hD)
        · exact hNotData (by omega) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) (hT.subset_pfl hEnv.hfTV)
        · exact hNotData (by omega) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide) (hL'.subset_pfl hEnv.hfLV)
        · obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre j (Nat.lt_of_lt_of_le hj hiLe)
          exact hNotData (by omega) (hS.hMktNd j (Nat.lt_of_lt_of_le hj hiLe)) (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide)
            (mktTradeMutable_subset (hEnv.hMktV j (Nat.lt_of_lt_of_le hj hiLe)) hM)
      exact ((hAccOut x (by have := hI.1; omega) hNotLoop).trans (hS.hSf13CpiAcc x (by have := hI.1; omega) hNot5)).trans (congrFun (serializeTxWithCpi_mem ..) x)
    exact ⟨fun x hx => hRun x (by unfold inSpanNat at hx; rw [h40] at hx; omega) (by unfold inSpanNat at hx; rw [h40] at hx; omega),
           fun x hx => hRun x (by unfold inSpanNat at hx; rw [h80] at hx; omega) (by unfold inSpanNat at hx; rw [h80] at hx; omega)⟩
  have hPostDataNonMut : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (hne5 : idx ≠ 5) (a : ChainAcct) (_ : c.accts (metas[idx]'hi).key = some a)
      {off len : Nat} (hFit : off + len ≤ a.data.size)
      (hNMut : ∀ b : Nat, b < len → ¬ SettleLoopFootprint dData fT fL (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 i
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat (off + b))),
      ∀ b : Nat, b < len → st.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat (off + b)) =
        (serializeTx c metas signers ix df.percProgId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat (off + b)) := by
    intro idx hi hnd hne5 a ha off len hFit hNMut b hb
    have ⟨hDP, _, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hi hnd
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
    have hOr : (c.acctOrEmpty (metas[idx]'hi).key).data.size = a.data.size := by unfold Chain.acctOrEmpty; rw [ha]
    have hAdd : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat (off + b)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 88 + (off + b) := by
      rw [u64_add_ofNat_toNat_noWrap (by have := hI.2.1; omega), hDP]
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hNot5 : ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat (off + b)).toNat ∧
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat (off + b)).toNat <
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) := fun h5 =>
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 5) (j := idx) (by omega) hi hne5.symm hS.hNd5 hnd
        (x := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat (off + b))
        (by unfold inSlotFull inSpanNat; rw [hAdd, hOr]; have := hI.2.1; omega) (by unfold inSlotFull inSpanNat; omega)
    have hLoX : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat (off + b)).toNat := by
      have := hI.1; rw [hAdd]; omega
    exact ((hAccOut _ hLoX (hNMut b hb)).trans (hS.hSf13CpiAcc _ hLoX hNot5)).trans (congrFun (serializeTxWithCpi_mem ..) _)
  have hNotPerc0 : ∀ a', (commitTx c metas signers st).accts (metas[0]'(by omega)).key = some a' →
      ¬ isLiveMktAcct df.percProgId a' ∧ ¬ isLivePflAcct df.percProgId a' := fun a' ha' => by
    have ⟨hO, hL⟩ := hCoreHdrEq 0 (by omega) hS.hNd0 (by omega)
    obtain ⟨_, hC0, _, hSz0, _, _, _, _, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId st _ dPre hB hS.hDGet 0 (by omega) rfl hS.hNd0 hS.hWrt0 hO hL
    rw [hC0] at ha'; cases ha'; have hDS := hSz0.trans hS.hLiveD.2.1
    exact ⟨fun hm => absurd (hDS.symm.trans hm.2.1) (by decide), fun hp => absurd (hDS.symm.trans hp.2.1) (by decide)⟩
  have hNotPerc5 : ∀ a', (commitTx c metas signers st).accts (metas[5]'(by omega)).key = some a' →
      ¬ isLiveMktAcct df.percProgId a' ∧ ¬ isLivePflAcct df.percProgId a' := fun a' ha' => by
    rw [commitTx_writable_at_slot c metas signers st hS.hWrt5 (j := 5) (by omega) rfl hS.hNd5] at ha'; cases ha'
    have hMag4 : (readChainAcctFromSlot st (metas[5]'(by omega)).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (c.acctOrEmpty (metas[5]'(by omega)).key).executable).data.size = 464 ∨
        (readChainAcctFromSlot st (metas[5]'(by omega)).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (c.acctOrEmpty (metas[5]'(by omega)).key).executable).data.size = 976 →
        acctMagic (readChainAcctFromSlot st (metas[5]'(by omega)).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (c.acctOrEmpty (metas[5]'(by omega)).key).executable) = MAGIC_MRET := fun hSz => by
      let a5 := readChainAcctFromSlot st (metas[5]'(by omega)).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (c.acctOrEmpty (metas[5]'(by omega)).key).executable
      have hBnd5 := hS.hMcLen; have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 5) (by omega) hS.hNd5
      have ⟨hDP5, _, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB (idx := 5) (by omega) hS.hNd5
      have hMax5 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hDLen5 : (st.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)).toNat = a5.data.size := by
        simp [a5, readChainAcctFromSlot, readByteArray_size]
      have h4 : 4 ≤ a5.data.size := by rcases hSz with h | h <;> rw [h] <;> decide
      have h976 : a5.data.size ≤ 976 := by rcases hSz with h | h <;> rw [h] <;> decide
      have hNW5 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat +
          (st.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
        rw [hDLen5, hDP5]; have := hI5.2.1; omega
      have hU32_1 : byteArrayReadU32 a5.data 0 = st.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) := by
        have := readChainAcctFromSlot_readU32 st (metas[5]'(by omega)).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
          (c.acctOrEmpty (metas[5]'(by omega)).key).executable 0 (by rw [hDLen5]; omega) hNW5
        rwa [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0] at this
      have hSt5 : ∀ b : Nat, b < 4 → st.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat b) =
          sf13.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat b) := fun b hb => by
        have hAdd : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat b).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + b := by
          rw [u64_add_ofNat_toNat_noWrap (by have := hI5.2.1; omega), hDP5]
        have hNL : ¬ SettleLoopFootprint dData fT fL (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 i
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat b) := by
          have hDisj5 : ∀ {j0 : Nat} (hj0 : j0 < metas.length) (hne : j0 ≠ 5)
              (hnd0 : ((txAccSpecs c metas signers)[j0]'(by rw [hSL]; exact hj0)).isDup = false)
              {sz0 : UInt64} (_ : sz0.toNat ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size),
              ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0)) sz0
                (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat b) := fun {j0} hj0 hne hnd0 {sz0} _ hIn => by
            have ⟨hDP0, _, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hj0 hnd0
            exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj0 (by omega) hne hnd0 hS.hNd5
              (x := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat b)
              (by unfold inSlotFull inSpanNat; rw [hAdd]; have := hBnd5; omega) (by unfold inSlotFull inSpanNat; unfold inSpan at hIn; omega)
          rintro (hD | hT | hL' | ⟨j, _, hj, hM⟩)
          · exact hDisj5 (by omega) (by omega) hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) (dexTradeMutable_subset hEnv.hdV hD)
          · exact hDisj5 (by omega) (by omega) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) (hT.subset_pfl hEnv.hfTV)
          · exact hDisj5 (by omega) (by omega) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide) (hL'.subset_pfl hEnv.hfLV)
          · obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre j (Nat.lt_of_lt_of_le hj hiLe)
            exact hDisj5 (by omega) (by omega) (hS.hMktNd j (Nat.lt_of_lt_of_le hj hiLe)) (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide)
              (mktTradeMutable_subset (hEnv.hMktV j (Nat.lt_of_lt_of_le hj hiLe)) hM)
        exact hAccOut _ (by have := hI5.1; rw [hAdd]; omega) hNL
      have hU32_2 : st.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) =
          sf13.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) :=
        readU32_eq_of_memEqRange (s2 := sf13) (by rw [hDP5]; have := hI5.2.1; omega) fun x hx => by
          unfold inSpan at hx; have h32 : (4 : UInt64).toNat = 4 := rfl
          have hSub : x.toNat - (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat < 4 := by omega
          have hEqX : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) +
              UInt64.ofNat (x.toNat - (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat) = x := by
            apply UInt64.toNat_inj.mp; rw [u64_add_ofNat_toNat_noWrap (by rw [hDP5]; have := hI5.2.1; omega)]; omega
          rw [← hEqX]
          exact hSt5 _ hSub
      unfold acctMagic; rw [hU32_1, hU32_2]; have hMag := hS.hSf13McMag; rw [u64_add_0] at hMag; exact hMag
    exact ⟨fun hm => absurd ((hMag4 (Or.inl hm.2.1)).symm.trans hm.2.2) (by decide),
           fun hp => absurd ((hMag4 (Or.inr hp.2.1)).symm.trans hp.2.2) (by decide)⟩
  have mkPfl : ∀ {jP : Nat} (hjP : jP < metas.length) (hndP : ((txAccSpecs c metas signers)[jP]'(by rw [hSL]; exact hjP)).isDup = false)
      (hwP : metaIsWritable metas (metas[jP]'hjP).key = true) (hne0 : jP ≠ 0) (hne5 : jP ≠ 5) (hP13 : jP = 1 ∨ jP = 3)
      {pPre : ChainAcct} (hGet : c.accts (metas[jP]'hjP).key = some pPre) (hLive : isLivePflAcct df.percProgId pPre)
      (hDex : acctPflDex pPre = (metas[0]'(by omega)).key),
      ∃ p', (commitTx c metas signers st).accts (metas[jP]'hjP).key = some p' ∧
        isLivePflAcct df.percProgId p' ∧ acctPflDex p' = (metas[0]'(by omega)).key ∧ p'.data.size = 976 ∧
        (∀ o < 976, byteArrayRead p'.data o = st.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat o)) ∧
        (∀ off, off + 8 ≤ 976 → byteArrayReadU64 p'.data off = st.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat off)) ∧
        (∀ off, off + 32 ≤ 976 → byteArrayReadPubkey p'.data off = readPubkey st (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat off)) := by
    intro jP hjP hndP hwP hne0 hne5 hP13 pPre hGet hLive hDex
    have ⟨hO, hL⟩ := hCoreHdrEq jP hjP hndP hne5
    obtain ⟨p', hC, hOwn, hSz, _, hB', _, hU32', hU64', hPk'⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId st _ pPre hB hGet jP hjP rfl hndP hwP hO hL
    have hDisjNM : ∀ {off len : Nat} (_ : off + len ≤ 976)
        (hfP : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)))
        (hNM : ∀ b < len, ¬ PflMutableFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat (off + b))),
        ∀ b < len, ¬ SettleLoopFootprint dData fT fL (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 i
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat (off + b)) := fun {off len} hfit hfP hNM b hb => by
      have hInP : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) PflOff.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat (off + b)) :=
        hfP.inSpan_sub (off := UInt64.ofNat (off + b)) (w := 1) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; change _ + 1 ≤ 976; omega)
          (by unfold inSpan; exact ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩)
      rintro (hD | hT | hL' | ⟨j, _, hj, hM⟩)
      · rcases hP13 with rfl | rfl
        · exact spansDisjoint_elim hEnv.hDM (dexTradeMutable_subset hEnv.hdV hD) hInP
        · exact spansDisjoint_elim hEnv.hDFL (dexTradeMutable_subset hEnv.hdV hD) hInP
      · rcases hP13 with rfl | rfl
        · exact hNM b hb hT
        · exact spansDisjoint_elim hEnv.hTL (hT.subset_pfl hEnv.hfTV) hInP
      · rcases hP13 with rfl | rfl
        · exact spansDisjoint_elim (spansDisjoint_symm hEnv.hTL) (hL'.subset_pfl hEnv.hfLV) hInP
        · exact hNM b hb hL'
      · obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre j (Nat.lt_of_lt_of_le hj hiLe)
        have hmV := hEnv.hMktV j (Nat.lt_of_lt_of_le hj hiLe)
        rcases hP13 with rfl | rfl
        · exact spansDisjoint_elim (hEnv.hMiT j (Nat.lt_of_lt_of_le hj hiLe)) (mktTradeMutable_subset hmV hM) hInP
        · exact spansDisjoint_elim (hEnv.hMiL j (Nat.lt_of_lt_of_le hj hiLe)) (mktTradeMutable_subset hmV hM) hInP
    have hfP : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) := by
      rcases hP13 with rfl | rfl; exact hEnv.hfTV; exact hEnv.hfLV
    have hMag : acctMagic p' = MAGIC_PORTFOLIO := by
      unfold acctMagic
      rw [hU32' 0 (by rw [hLive.2.1]; decide), show (UInt64.ofNat 0 : UInt64) = 0 from rfl]
      rw [readU32_eq_of_mem_eq (s2 := serializeTx c metas signers ix df.percProgId) fun b hb => by
        rw [u64_add_0, ← Nat.zero_add b]
        exact hPostDataNonMut jP hjP hndP hne5 pPre hGet (off := 0) (len := 4) (by rw [hLive.2.1]; decide)
          (hDisjNM (off := 0) (len := 4) (by decide) hfP fun b' hb' => by rw [Nat.zero_add]; exact (pfl_immutable_not_mut hfP).1 b' hb') b hb]
      rw [serializeTx_slot_readU32_at c metas signers ix df.percProgId hB hjP hndP hGet 0 (by rw [hLive.2.1]; decide)]
      exact hLive.2.2
    have hDex' : acctPflDex p' = (metas[0]'(by omega)).key := by
      unfold acctPflDex; rw [hPk' PflOff.dex.toNat (by rw [hLive.2.1]; decide), UInt64.ofNat_toNat]
      have hNWd : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + PflOff.dex).toNat + 32 ≤ 2 ^ 64 :=
        (hfP.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
      have h32n : (32 : UInt64).toNat = 32 := rfl
      have hPflSz : PflOff.size.toNat = 976 := rfl
      have h24 : PflOff.dex.toNat = 24 := rfl
      have hPd : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + PflOff.dex).toNat =
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)).toNat + 24 :=
        u64_add_toNat_noWrap (by have := hfP.2; omega)
      rw [readPubkey_eq_of_memEqRange (s2 := serializeTx c metas signers ix df.percProgId) hNWd fun x hx => by
        have hx' : ∃ b < 32, x = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + PflOff.dex + UInt64.ofNat b := by
          unfold inSpan at hx; refine ⟨x.toNat - (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + PflOff.dex).toNat, by omega, ?_⟩
          apply UInt64.toNat_inj.mp; rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
        rcases hx' with ⟨b, hb, rfl⟩
        have hEqOff : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + PflOff.dex + UInt64.ofNat b =
            AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat (24 + b) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by rw [hPd]; omega), hPd, u64_add_ofNat_toNat_noWrap (by have := hfP.2; omega)]; omega
        rw [hEqOff]
        exact hPostDataNonMut jP hjP hndP hne5 pPre hGet (off := 24) (len := 32) (by rw [hLive.2.1]; decide)
          (hDisjNM (off := 24) (len := 32) (by decide) hfP fun b' hb' => by
            have hEq' : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + UInt64.ofNat (24 + b') =
                AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + PflOff.dex + UInt64.ofNat b' := by
              apply UInt64.toNat_inj.mp
              rw [u64_add_ofNat_toNat_noWrap (by have := hfP.2; omega), u64_add_ofNat_toNat_noWrap (by rw [hPd]; omega), hPd]; omega
            rw [hEq']; exact (pfl_immutable_not_mut hfP).2 b' hb') b hb]
      rw [serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hjP hndP hGet PflOff.dex (by rw [hLive.2.1]; decide)]
      exact hDex
    have hSz976 := hSz.trans hLive.2.1
    refine ⟨p', hC, ⟨hOwn.trans hLive.1, hSz976, hMag⟩, hDex', hSz976,
      fun o ho => hB' o (by rw [hLive.2.1]; exact ho),
      fun off ho => hU64' off (by rw [hLive.2.1]; exact ho),
      fun off ho => hPk' off (by rw [hLive.2.1]; exact ho)⟩
  have hMktAll : ∀ j (hj : j < kCnt), ∃ m mPre, c.accts (metas[6 + j]'(by omega)).key = some mPre ∧
      (commitTx c metas signers st).accts (metas[6 + j]'(by omega)).key = some m ∧
      isLiveMktAcct df.percProgId mPre ∧ isLiveMktAcct df.percProgId m ∧ acctMktDex m = (metas[0]'(by omega)).key ∧ m.data.size = 464 ∧
      acctMktStatus m = st.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) + MktOff.status) ∧
      acctMktKLong m = st.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) + MktOff.kLong) ∧
      acctMktKShort m = st.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) + MktOff.kShort) ∧
      (∀ o, o + 8 ≤ 464 → byteArrayReadU64 m.data o = st.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) + UInt64.ofNat o)) := by
    intro j hj
    obtain ⟨mPre, hmG, hmL, hmD⟩ := hS.hMktPre j hj
    have ⟨hO, hL⟩ := hCoreHdrEq (6 + j) (by omega) (hS.hMktNd j hj) (by omega)
    obtain ⟨m, hC, hOwn, hSz, _, hB', _, hU32', hU64', hPk'⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId st _ mPre hB hmG (6 + j) (by omega) rfl (hS.hMktNd j hj) (hS.hMktWrt j hj) hO hL
    have hmV := hEnv.hMktV j hj
    have hDisjM : ∀ {off len : Nat} (_ : off + len ≤ 464)
        (hNM : ∀ b < len, ¬ MktTradeMutableFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) + UInt64.ofNat (off + b))),
        ∀ b < len, ¬ SettleLoopFootprint dData fT fL (fun j' => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j')) 0 i
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) + UInt64.ofNat (off + b)) := fun {off len} hfit hNM b hb => by
      have hInM : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))) MktOff.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) + UInt64.ofNat (off + b)) :=
        hmV.inSpan_sub (off := UInt64.ofNat (off + b)) (w := 1) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; change _ + 1 ≤ 464; omega)
          (by unfold inSpan; exact ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩)
      rintro (hD | hT | hL' | ⟨j', _, hj', hM⟩)
      · exact spansDisjoint_elim (hEnv.hDMi j hj) (dexTradeMutable_subset hEnv.hdV hD) hInM
      · exact spansDisjoint_elim (hEnv.hMiT j hj) hInM (hT.subset_pfl hEnv.hfTV)
      · exact spansDisjoint_elim (hEnv.hMiL j hj) hInM (hL'.subset_pfl hEnv.hfLV)
      · by_cases hEq : j' = j
        · subst hEq; exact hNM b hb hM
        · exact spansDisjoint_elim (hEnv.hMiMj j' j (Nat.lt_of_lt_of_le hj' hiLe) hj hEq) (mktTradeMutable_subset (hEnv.hMktV j' (Nat.lt_of_lt_of_le hj' hiLe)) hM) hInM
    have hMag : acctMagic m = MAGIC_MARKET := by
      unfold acctMagic
      rw [hU32' 0 (by rw [hmL.2.1]; decide), show (UInt64.ofNat 0 : UInt64) = 0 from rfl]
      rw [readU32_eq_of_mem_eq (s2 := serializeTx c metas signers ix df.percProgId) fun b hb => by
        rw [u64_add_0, ← Nat.zero_add b]
        exact hPostDataNonMut (6 + j) (by omega) (hS.hMktNd j hj) (by omega) mPre hmG (off := 0) (len := 4) (by rw [hmL.2.1]; decide)
          (hDisjM (off := 0) (len := 4) (by decide) (mkt_immutable_not_mut hmV (Or.inl (by decide)))) b hb]
      rw [serializeTx_slot_readU32_at c metas signers ix df.percProgId hB (by omega) (hS.hMktNd j hj) hmG 0 (by rw [hmL.2.1]; decide)]
      exact hmL.2.2
    have hDex' : acctMktDex m = (metas[0]'(by omega)).key := by
      unfold acctMktDex; rw [hPk' MktOff.dex.toNat (by rw [hmL.2.1]; decide), UInt64.ofNat_toNat]
      have hNWd : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) + MktOff.dex).toNat + 32 ≤ 2 ^ 64 :=
        (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
      have h32n : (32 : UInt64).toNat = 32 := rfl
      have hMktSz : MktOff.size.toNat = 464 := rfl
      have h16 : MktOff.dex.toNat = 16 := rfl
      have hMd : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) + MktOff.dex).toNat =
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))).toNat + 16 :=
        u64_add_toNat_noWrap (by have := hmV.2; omega)
      rw [readPubkey_eq_of_memEqRange (s2 := serializeTx c metas signers ix df.percProgId) hNWd fun x hx => by
        have hx' : ∃ b < 32, x = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) + MktOff.dex + UInt64.ofNat b := by
          unfold inSpan at hx; refine ⟨x.toNat - (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) + MktOff.dex).toNat, by omega, ?_⟩
          apply UInt64.toNat_inj.mp; rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
        rcases hx' with ⟨b, hb, rfl⟩
        have hEqOff : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) + MktOff.dex + UInt64.ofNat b =
            AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) + UInt64.ofNat (16 + b) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by rw [hMd]; omega), hMd, u64_add_ofNat_toNat_noWrap (by have := hmV.2; omega)]; omega
        rw [hEqOff]
        exact hPostDataNonMut (6 + j) (by omega) (hS.hMktNd j hj) (by omega) mPre hmG (off := 16) (len := 32) (by rw [hmL.2.1]; decide)
          (hDisjM (off := 16) (len := 32) (by decide) (mkt_immutable_not_mut hmV (Or.inl (by decide)))) b hb]
      rw [serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB (by omega) (hS.hMktNd j hj) hmG MktOff.dex (by rw [hmL.2.1]; decide)]
      exact hmD
    have hSz464 := hSz.trans hmL.2.1
    refine ⟨m, mPre, hmG, hC, hmL, ⟨hOwn.trans hmL.1, hSz464, hMag⟩, hDex', hSz464,
      by unfold acctMktStatus; have := hB' MktOff.status.toNat (by rw [hmL.2.1]; decide); rwa [UInt64.ofNat_toNat] at this,
      by unfold acctMktKLong; have := hU64' MktOff.kLong.toNat (by rw [hmL.2.1]; decide); rwa [UInt64.ofNat_toNat] at this,
      by unfold acctMktKShort; have := hU64' MktOff.kShort.toNat (by rw [hmL.2.1]; decide); rwa [UInt64.ofNat_toNat] at this,
      fun o ho => hU64' o (by rw [hmL.2.1]; exact ho)⟩
  refine ⟨hClean, hNotPerc0, hNotPerc5,
    mkPfl (by omega) hS.hNd1 hS.hWrt1 (by omega) (by omega) (Or.inl rfl) hS.hP1Get hS.hLiveP1 hS.hDexP1,
    mkPfl (by omega) hS.hNd3 hS.hWrt3 (by omega) (by omega) (Or.inr rfl) hS.hP3Get hS.hLiveP3 hS.hDexP3,
    hMktAll⟩

private structure Op23LoopInv (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (hCpi : VerifyCpiHandler)
    (kCnt : Nat) (sf13 : SvmState) (dPre p1Pre p3Pre : ChainAcct)
    (mktKey : Pubkey) (pflKeys : List Pubkey) (i : Nat) (s_i : SvmState) : Prop where
  hiLe : i ≤ kCnt
  hSpLe : s_i.stackSp.toNat ≤ (STACK_MEM_HI - 912).toNat
  hRoom : StackRoom s_i ((kCnt - i) * 2232)
  hStk : ∀ x : UInt64, (STACK_MEM_HI - 880).toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → s_i.mem x = sf13.mem x
  hAccOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ SettleLoopFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
        (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 i x →
    s_i.mem x = sf13.mem x
  hInv : ChainMktPnlSolventInv df (commitTx c metas signers s_i) mktKey pflKeys
  hCoh : ChainMktLegCoherent df (commitTx c metas signers s_i) mktKey
  hNoSat : ChainMktNoSatLoss df (commitTx c metas signers s_i) mktKey
  hLoop : Program.settleMatcherOffersLoop
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
    (STACK_MEM_HI - 576) (UInt64.ofNat i) s_i = .ok () sPost

private theorem op23_loop_inv_base
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {kCnt : Nat} {sf13 : SvmState} {dPre p1Pre p3Pre : ChainAcct}
    {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hS : Op23SetupProp df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre)
    (hEnv : CoreSlotEnv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCoh : ChainMktLegCoherent df c mktKey)
    (hNoSat : ChainMktNoSatLoss df c mktKey) :
    Op23LoopInv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre mktKey pflKeys 0 sf13 := by
  have hLen := hS.hLen; have hKLe := hS.hkLe
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hSpLo : STACK_MEM_LO.toNat = 0x200000000 := rfl
  have h912Nat : (STACK_MEM_HI - 912).toNat = 0x300000000 - 912 := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  let k5 := (metas[5]'(by omega)).key
  have hClean5 : (∀ k a, k ≠ k5 → c.accts k = some a → (commitTx c metas signers sf13).accts k = some a) ∧
      (∀ k p, k ≠ k5 → (commitTx c metas signers sf13).accts k = some p → 0 < p.data.size → c.accts k = some p) := by
    apply commitTx_clean_accts_of_mem_outside (df := df) hB (fun k => k = k5)
    intro j hj hk5 hnd _ x hx
    have hjNe5 : j ≠ 5 := fun h => hk5 (by subst h; rfl)
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 := u64_add_toNat_noWrap (by have := hI.2.1; omega)
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hNot5 : ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240) := fun h5 =>
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj hjNe5.symm hS.hNd5 hnd (x := x)
        (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [h40] at hx; have := hI.2.1; omega)
        (by dsimp only [k5] at h5; unfold inSlotFull inSpanNat; omega)
    exact (hS.hSf13CpiAcc x (by unfold inSpanNat at hx; have := hI.1; rw [h40] at hx; omega) hNot5).trans (congrFun (serializeTxWithCpi_mem ..) x)
  have ⟨_, _, hNotPerc5, _, _, _⟩ := settleLoop_clean_and_slots hB hS hEnv (i := 0) (Nat.zero_le _) (fun _ _ _ => rfl)
  have h5NotC : ∀ a, c.accts k5 = some a → ¬ isLiveMktAcct df.percProgId a ∧ ¬ isLivePflAcct df.percProgId a := fun a ha => by
    have hOr : (c.acctOrEmpty k5).owner = a.owner := by unfold Chain.acctOrEmpty; rw [ha]
    have hNe := hS.hOwn5Ne; rw [hOr] at hNe
    exact ⟨fun hm => hNe hm.1, fun hp => hNe hp.1⟩
  have hBack : ∀ k a', (commitTx c metas signers sf13).accts k = some a' →
      ((isLiveMktAcct df.percProgId a' ∧ acctMktDex a' = df.dexKey) ∨
       (isLivePflAcct df.percProgId a' ∧ acctPflDex a' = df.dexKey)) → c.accts k = some a' := fun k a' hC' hL => by
    by_cases hk5 : k = k5
    · subst hk5; rcases hL with ⟨hm, _⟩ | ⟨hp, _⟩
      · exact False.elim ((hNotPerc5 a' hC').1 hm)
      · exact False.elim ((hNotPerc5 a' hC').2 hp)
    · exact hClean5.2 k a' hk5 hC' (by rcases hL with ⟨hm, _⟩ | ⟨hp, _⟩; rw [hm.2.1]; decide; rw [hp.2.1]; decide)
  have hKeep : ∀ k a, c.accts k = some a →
      ((isLiveMktAcct df.percProgId a ∧ acctMktDex a = df.dexKey) ∨
       (isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey)) → (commitTx c metas signers sf13).accts k = some a := fun k a hC hL => by
    by_cases hk5 : k = k5
    · subst hk5; rcases hL with ⟨hm, _⟩ | ⟨hp, _⟩
      · exact False.elim ((h5NotC a hC).1 hm)
      · exact False.elim ((h5NotC a hC).2 hp)
    · exact hClean5.1 k a hk5 hC
  have hCover' : ∀ pKey p, (commitTx c metas signers sf13).accts pKey = some p →
      isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys := fun pKey p hp hpL hpD =>
    hInv.2.1 pKey p (hBack pKey p hp (Or.inr ⟨hpL, hpD⟩)) hpL hpD
  have hInv0 : ChainMktPnlSolventInv df (commitTx c metas signers sf13) mktKey pflKeys := by
    apply pnlSolventInv_preserved_by_frame hInv hCover'
    · intro pK _ idx _
      by_cases hC : ∃ a, c.accts pK = some a ∧ isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey
      · rcases hC with ⟨a, ha, haL, haD⟩
        unfold legSideRawBasis legSideEntryK; rw [ha, hKeep pK a ha (Or.inr ⟨haL, haD⟩)]; exact ⟨rfl, rfl, rfl, rfl⟩
      · have hNL : ∀ a, c.accts pK = some a → isLiveDexPflBool df a = false := fun a ha =>
          Bool.eq_false_iff.mpr fun hT => let hP := isLiveDexPflBool_eq_true_iff.mp hT; hC ⟨a, ha, hP.1, hP.2⟩
        have hNL' : ∀ a', (commitTx c metas signers sf13).accts pK = some a' → isLiveDexPflBool df a' = false := fun a' ha' =>
          Bool.eq_false_iff.mpr fun hT => let hP := isLiveDexPflBool_eq_true_iff.mp hT; hC ⟨a', hBack pK a' ha' (Or.inr hP), hP.1, hP.2⟩
        cases hP1 : c.accts pK <;> cases hP2 : (commitTx c metas signers sf13).accts pK <;>
          unfold legSideRawBasis legSideEntryK <;> rw [hP1, hP2]
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · dsimp only; rw [hNL' _ hP2]; simp
        · dsimp only; rw [hNL _ hP1]; simp
        · dsimp only; rw [hNL _ hP1, hNL' _ hP2]; simp
    · exact fun m' hm' hmL hmD hmA => ⟨m', hBack mktKey m' hm' (Or.inl ⟨hmL, hmD⟩), hmL, hmD, hmA,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hCoh0 : ChainMktLegCoherent df (commitTx c metas signers sf13) mktKey := fun pK p slotIdx hp hpL hpD hi hAct hMkt =>
    hCoh pK p slotIdx (hBack pK p hp (Or.inr ⟨hpL, hpD⟩)) hpL hpD hi hAct hMkt
  have hNS0 : ChainMktNoSatLoss df (commitTx c metas signers sf13) mktKey := fun m hm hmL hmD hmSt pK p slotIdx hp hpL hpD hi hAct hMkt =>
    hNoSat m (hBack mktKey m hm (Or.inl ⟨hmL, hmD⟩)) hmL hmD hmSt pK p slotIdx (hBack pK p hp (Or.inr ⟨hpL, hpD⟩)) hpL hpD hi hAct hMkt
  exact {
    hiLe := Nat.zero_le _
    hSpLe := by rw [hS.hSf13Sp]; exact Nat.le_refl _
    hRoom := ⟨by rw [hS.hSf13Sp]; have := hKLe; omega, by rw [hS.hSf13Sp]; omega⟩
    hStk := fun _ _ _ => rfl
    hAccOut := fun _ _ _ => rfl
    hInv := hInv0
    hCoh := hCoh0
    hNoSat := hNS0
    hLoop := hS.hLoop
  }

private theorem op23_loop_step
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {kCnt : Nat} {sf13 : SvmState} {dPre p1Pre p3Pre : ChainAcct}
    {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hS : Op23SetupProp df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre)
    (hEnv : CoreSlotEnv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre)
    {i : Nat} (hi : i < kCnt) {s_i : SvmState}
    (hInvI : Op23LoopInv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre mktKey pflKeys i s_i) :
    ∃ sNext, Op23LoopInv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre mktKey pflKeys (i + 1) sNext := by
  have hLen := hS.hLen; have hKLe := hS.hkLe
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  obtain ⟨mode, sa5, sNext, fLData, fSData, hPair, hSaSp, hSaRoom, hSaOut, hSaA0, hSaA32, hCore, hRest⟩ :=
    op23_settle_step_decomp hS hi hInvI.hSpLe hInvI.hRoom hInvI.hStk hInvI.hLoop
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let fT := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fL := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
  let mDataI := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))
  let argsBuf := STACK_MEM_HI - 912
  let k0 := (metas[0]'(by omega)).key
  let k1 := (metas[1]'(by omega)).key
  let k3 := (metas[3]'(by omega)).key
  let k5 := (metas[5]'(by omega)).key
  let mkts := fun j (hj : j < kCnt) => (metas[6 + j]'(by omega)).key
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h912Nat : (STACK_MEM_HI - 912).toNat = 0x300000000 - 912 := by decide
  have h880Nat : (STACK_MEM_HI - 880).toNat = 0x300000000 - 880 := by decide
  have h872Nat : (STACK_MEM_HI - 872).toNat = 0x300000000 - 872 := by decide
  have hSzP1 : p1Pre.data.size = 976 := hS.hLiveP1.2.1
  have hSzP3 : p3Pre.data.size = 976 := hS.hLiveP3.2.1
  have hSaUnch : AccMemUnchanged s_i sa5 := fun x hx =>
    hSaOut x (Or.inr (by dsimp only at hx; have : (STACK_MEM_HI - 880).toNat ≤ STACK_MEM_HI.toNat := (by decide); omega))
  have hSaAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sa5.mem x = s_i.mem x := fun x hx =>
    hSaOut x (Or.inr (by omega))
  have hSaAccOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SettleLoopFootprint dData fT fL (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 i x →
      sa5.mem x = sf13.mem x := fun x hx hNL => (hSaAcc x hx).trans (hInvI.hAccOut x hx hNL)
  have hfLV' : PflPtrValid fLData := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hfTV; exact hEnv.hfLV
  have hfSV' : PflPtrValid fSData := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hfLV; exact hEnv.hfTV
  have hCoreSpec : memEqOutside sNext.mem sa5.mem (MemStackOr (TradeCoreFootprint dData mDataI fLData fSData)) ∧
      CallerFramePres 2232 sa5 sNext ∧
      sNext.readU8 (mDataI + MktOff.status) = sa5.readU8 (mDataI + MktOff.status) := by
    have hDFL' : spansDisjoint dData DexOff.size fLData PflOff.size := by
      rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hDM; exact hEnv.hDFL
    have hDFS' : spansDisjoint dData DexOff.size fSData PflOff.size := by
      rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hDFL; exact hEnv.hDM
    have hMFL' : spansDisjoint mDataI MktOff.size fLData PflOff.size := by
      rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hMiT i hi; exact hEnv.hMiL i hi
    have hMFS' : spansDisjoint mDataI MktOff.size fSData PflOff.size := by
      rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hMiL i hi; exact hEnv.hMiT i hi
    have hLS' : spansDisjoint fLData PflOff.size fSData PflOff.size := by
      rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hTL; exact spansDisjoint_symm hEnv.hTL
    rcases hCore with ⟨_, hN⟩ | ⟨_, hC⟩
    · have hK := kernel_tradeNettedCore_spec dData mDataI fLData fSData argsBuf sa5 sNext
        hEnv.hdV (hEnv.hMktV i hi) hfLV' hfSV' (hEnv.hDMi i hi) hDFL' hDFS' hMFL' hMFS' hLS' hSaRoom hN
      exact ⟨hK.core.memOut, hK.cf, hK.core.statusEq⟩
    · have hK := kernel_tradeCore_spec dData mDataI fLData fSData argsBuf sa5 sNext
        hEnv.hdV (hEnv.hMktV i hi) hfLV' hfSV' (hEnv.hDMi i hi) hDFL' hDFS' hMFL' hMFS' hLS' (hSaRoom.mono (by decide)) hC
      exact ⟨hK.core.memOut, hK.cf.mono (by decide), hK.core.statusEq⟩
  have hNextAccOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SettleLoopFootprint dData fT fL (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 (i + 1) x →
      sNext.mem x = sf13.mem x := fun x hx hNL => by
    have hNotTC : ¬ MemStackOr (TradeCoreFootprint dData mDataI fLData fSData) x := by
      rintro (hStk | hTC)
      · have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
        omega
      · apply hNL
        rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact tradeCoreFootprint_to_settleLoop (i := 0) (j := i) (k := i + 1) (Nat.zero_le _) (Nat.lt_succ_self i) hTC
        · exact tradeCoreFootprint_to_settleLoop (i := 0) (j := i) (k := i + 1) (Nat.zero_le _) (Nat.lt_succ_self i) hTC.symm_pfl
    have hNL_i : ¬ SettleLoopFootprint dData fT fL (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 i x := fun h => by
      apply hNL
      rcases h with h1 | h2 | h3 | ⟨j, h0j, hj, hM⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨j, h0j, Nat.lt_succ_of_lt hj, hM⟩))
    exact (hCoreSpec.1 x hNotTC).trans (hSaAccOut x hx hNL_i)
  have hNextSpLe : sNext.stackSp.toNat ≤ (STACK_MEM_HI - 912).toNat := by
    have h1 := hCoreSpec.2.1.1.2; rw [hSaSp] at h1; exact Nat.le_trans h1 hInvI.hSpLe
  have hNextRoom : StackRoom sNext ((kCnt - (i + 1)) * 2232) := by
    have hR := hInvI.hRoom
    have hMul : (kCnt - i) * 2232 = (kCnt - (i + 1)) * 2232 + 2232 := by
      have : kCnt - i = (kCnt - (i + 1)) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    have hR0 : StackRoom sa5 ((kCnt - (i + 1)) * 2232 + 2232) := by
      unfold StackRoom at hR ⊢; rw [hSaSp, ← hMul]; exact hR
    exact hCoreSpec.2.1.1.room_after (need := (kCnt - (i + 1)) * 2232) hR0
  have hNextStk : ∀ x : UInt64, (STACK_MEM_HI - 880).toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → sNext.mem x = sf13.mem x := fun x hx1 hx2 => by
    have hCF := hCoreSpec.2.1.2 x (by rw [hSaSp]; exact Nat.le_trans hInvI.hSpLe (by omega)) hx2
    rw [hCF, hSaOut x (Or.inr hx1)]; exact hInvI.hStk x hx1 hx2
  -- KeyPtr properties for slot `6 + i`
  have hKpFacts : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))).toNat + 32 ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))).toNat ∧
      spansDisjoint dData DexOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 ∧
      spansDisjoint mDataI MktOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 ∧
      spansDisjoint fT PflOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 ∧
      spansDisjoint fL PflOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 ∧
      readPubkey sa5 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) = mkts i hi := by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 6 + i) (by omega) (hS.hMktNd i hi)
    have hKp := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) (by have := hI.2.1; omega)
    have ⟨hDP, hBLo, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB (idx := 6 + i) (by omega) (hS.hMktNd i hi)
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have h32n : (32 : UInt64).toNat = 32 := rfl
    have mkKeyDisj : ∀ {j0 : Nat} (hj0 : j0 < metas.length) (hne : j0 ≠ 6 + i)
        (hnd0 : ((txAccSpecs c metas signers)[j0]'(by rw [hSL]; exact hj0)).isDup = false)
        {sz0 : UInt64} (_ : sz0.toNat ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size),
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0)) sz0
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 := fun {j0} hj0 hne hnd0 {sz0} hfit0 => by
      have hSD := (slotsDisjoint_data_of_ne (progId := df.percProgId) (hCpi := hCpi) hB hj0 (by omega) hne hnd0 hfit0).1
      unfold spansDisjoint at hSD ⊢; rcases hSD with h | h; left; omega; right; omega
    have hD_k : spansDisjoint dData DexOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 :=
      mkKeyDisj (by omega) (by omega) hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide)
    have hT_k : spansDisjoint fT PflOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 :=
      mkKeyDisj (by omega) (by omega) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide)
    have hL_k : spansDisjoint fL PflOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 :=
      mkKeyDisj (by omega) (by omega) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide)
    have hM_k : spansDisjoint mDataI MktOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 := by
      dsimp only [mDataI]; unfold spansDisjoint; right; omega
    have hRdK : readPubkey sa5 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) = mkts i hi := by
      have hNWk : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))).toNat + 32 ≤ 2 ^ 64 := by omega
      refine (readPubkey_eq_of_memEqRange (s2 := serializeTx c metas signers ix df.percProgId) hNWk fun x hx => ?_).trans ?_
      · have hNotL : ¬ SettleLoopFootprint dData fT fL (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 i x := by
          rintro (hD | hT | hL' | ⟨j, _, hj, hM⟩)
          · exact spansDisjoint_elim hD_k (dexTradeMutable_subset hEnv.hdV hD) hx
          · exact spansDisjoint_elim hT_k (hT.subset_pfl hEnv.hfTV) hx
          · exact spansDisjoint_elim hL_k (hL'.subset_pfl hEnv.hfLV) hx
          · obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre j (Nat.lt_trans hj hi)
            have hDk := mkKeyDisj (j0 := 6 + j) (sz0 := MktOff.size) (by omega) (by omega) (hS.hMktNd j (Nat.lt_trans hj hi)) (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide)
            exact spansDisjoint_elim hDk (mktTradeMutable_subset (hEnv.hMktV j (Nat.lt_trans hj hi)) hM) hx
        have hLoX : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpan at hx; have := hI.1; omega
        have hNot5 : ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ x.toNat ∧
            x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240) := by
          have := slot_gt5_after_slot5_cpi (progId := df.percProgId) (hCpi := hCpi) hB (idx := 6 + i) (by omega) (by omega) hS.hNd5
          unfold inSpan at hx; dsimp only [k5]; omega
        exact ((hSaAccOut x hLoX hNotL).trans (hS.hSf13CpiAcc x hLoX hNot5)).trans (congrFun (serializeTxWithCpi_mem ..) x)
      · exact hI.2.2.2.1
    exact ⟨by omega, by have := hI.1; omega, hD_k, hM_k, hT_k, hL_k, hRdK⟩
  -- Slot facts for `c_i` and `c_{i+1}`
  have hFactsI := settleLoop_clean_and_slots hB hS hEnv hInvI.hiLe hInvI.hAccOut
  have hFactsNext := settleLoop_clean_and_slots hB hS hEnv (i := i + 1) (by omega) hNextAccOut
  rcases hFactsI with ⟨hCleanI, hNotPerc0I, hNotPerc5I, ⟨p1I, hP1I, hP1IL, hP1ID, hP1ISz, hP1IB, hP1IU, hP1IP⟩,
    ⟨p3I, hP3I, hP3IL, hP3ID, hP3ISz, hP3IB, hP3IU, hP3IP⟩, hMktI⟩
  rcases hFactsNext with ⟨hCleanN, hNotPerc0N, hNotPerc5N, ⟨p1N, hP1N, hP1NL, hP1ND, hP1NSz, hP1NB, hP1NU, hP1NP⟩,
    ⟨p3N, hP3N, hP3NL, hP3ND, hP3NSz, hP3NB, hP3NU, hP3NP⟩, hMktN⟩
  -- For `j ≠ i` (`j < kCnt`), `c_{i+1}.accts (mkts j hj) = c_i.accts (mkts j hj)`!
  have hMktNeUnch : ∀ j (hj : j < kCnt), j ≠ i →
      (commitTx c metas signers sNext).accts (mkts j hj) = (commitTx c metas signers s_i).accts (mkts j hj) := fun j hj hne => by
    rw [commitTx_writable_at_slot c metas signers sNext (hS.hMktWrt j hj) (j := 6 + j) (by omega) rfl (hS.hMktNd j hj),
        commitTx_writable_at_slot c metas signers s_i (hS.hMktWrt j hj) (j := 6 + j) (by omega) rfl (hS.hMktNd j hj)]
    congr 1
    obtain ⟨_, _, _, hJCom, _, _, _, hJSz, _, _, _, _⟩ := hMktI j hj
    have hSzOr : (c.acctOrEmpty (mkts j hj)).data.size = 464 := by
      have hmPre := (hS.hMktPre j hj); rcases hmPre with ⟨mp, hmpG, hmpL, _⟩; unfold Chain.acctOrEmpty; rw [hmpG, hmpL.2.1]; rfl
    have hLenI : (s_i.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j) + ABI.accDataLenOffset)).toNat = 464 := by
      rw [commitTx_writable_at_slot c metas signers s_i (hS.hMktWrt j hj) (j := 6 + j) (by omega) rfl (hS.hMktNd j hj)] at hJCom
      cases hJCom; simpa [readChainAcctFromSlot_size] using hJSz
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 6 + j) (by omega) (hS.hMktNd j hj)
    have ⟨hDP, hBLo, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB (idx := 6 + j) (by omega) (hS.hMktNd j hj)
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hMemJ : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)).toNat + 40 ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)).toNat + 88 + 464 → sNext.mem x = s_i.mem x := fun x hx1 hx2 => by
      have hNotTC : ¬ MemStackOr (TradeCoreFootprint dData mDataI fLData fSData) x := by
        rintro (hStk | hTC)
        · have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
          have := hI.1; omega
        · have hNotData : ∀ {j0 : Nat} (hj0 : j0 < metas.length) (hne0 : j0 ≠ 6 + j)
              (hnd0 : ((txAccSpecs c metas signers)[j0]'(by rw [hSL]; exact hj0)).isDup = false)
              {sz0 : UInt64} (_ : sz0.toNat ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size),
              ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0)) sz0 x := fun {j0} hj0 hne0 hnd0 {sz0} _ hIn => by
            have ⟨hDP0, _, _⟩ := slot_stride_bounds_of_nonDup (progId := df.percProgId) (hCpi := hCpi) hB hj0 hnd0
            exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj0 (by omega) hne0 hnd0 (hS.hMktNd j hj) (x := x)
              (by unfold inSlotFull inSpanNat; have := hI.2.1; omega) (by unfold inSlotFull inSpanNat; unfold inSpan at hIn; omega)
          rcases tradeCoreFootprint_sub_spans hEnv.hdV (hEnv.hMktV i hi) hfLV' hfSV' hTC with h | h | h | h
          · exact hNotData (by omega) (by omega) hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) h
          · exact hNotData (by omega) (by omega) (hS.hMktNd i hi) (by obtain ⟨mi, hmiG, hmiL, _⟩ := hS.hMktPre i hi; unfold Chain.acctOrEmpty; rw [hmiG, hmiL.2.1]; decide) h
          · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hNotData (by omega) (by omega) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) h
            · exact hNotData (by omega) (by omega) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide) h
          · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hNotData (by omega) (by omega) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide) h
            · exact hNotData (by omega) (by omega) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) h
      exact (hCoreSpec.1 x hNotTC).trans (hSaAcc x (by have := hI.1; omega))
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h32n : (32 : UInt64).toNat = 32 := rfl
    have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j) + 40).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)).toNat + 40 :=
      u64_add_toNat_noWrap (by have := hI.2.1; omega)
    have h72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j) + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; have := hI.2.1; omega)
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j) + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)).toNat + 80 :=
      u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; have := hI.2.1; omega)
    have hOwnEq : readPubkey sNext (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))) =
        readPubkey s_i (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))) :=
      readPubkey_eq_of_memEqRange (by rw [show AccountView.ownerPtr _ = _ + 40 from rfl, h40]; have := hI.2.1; omega) fun x hx =>
        hMemJ x (by unfold inSpan at hx; rw [show AccountView.ownerPtr _ = _ + 40 from rfl, h40] at hx; omega)
          (by unfold inSpan at hx; rw [show AccountView.ownerPtr _ = _ + 40 from rfl, h40] at hx; omega)
    have hLampEq : sNext.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j) + ABI.accLamportsOffset) =
        s_i.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j) + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by rw [h72]; have := hI.2.1; omega) fun x hx =>
        hMemJ x (by unfold inSpan at hx; rw [h72] at hx; omega) (by unfold inSpan at hx; rw [h72] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hDLenEq : sNext.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j) + ABI.accDataLenOffset) =
        s_i.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j) + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by rw [h80]; have := hI.2.1; omega) fun x hx =>
        hMemJ x (by unfold inSpan at hx; rw [h80] at hx; omega) (by unfold inSpan at hx; rw [h80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hDataEq : readByteArray sNext (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))) 464 =
        readByteArray s_i (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))) 464 := by
      refine byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size]) fun b hb => ?_
      rw [readByteArray_size] at hb
      rw [byteArrayRead_readByteArray sNext _ 464 b hb, byteArrayRead_readByteArray s_i _ 464 b hb]
      have hAdd := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))) (k := b) (by rw [hDP]; have := hI.2.1; omega)
      exact hMemJ _ (by rw [hAdd, hDP]; omega) (by rw [hAdd, hDP]; omega)
    unfold readChainAcctFromSlot; rw [hOwnEq, hLampEq, hDLenEq, hLenI]
    exact chainAcct_ext rfl rfl rfl hDataEq rfl
  -- Helper: clean / non-`(k1, k3)` keys in `c_{i+1}` equal `c_i` for live DEX portfolios & other accounts
  have hNonPflBack : ∀ k a', (commitTx c metas signers sNext).accts k = some a' →
      k ≠ k1 → k ≠ k3 → isLivePflAcct df.percProgId a' → (commitTx c metas signers s_i).accts k = some a' := fun k a' hN hk1 hk3 ha' => by
    by_cases hk0 : k = k0
    · subst hk0; exact absurd ha' (hNotPerc0N a' hN).2
    by_cases hk5 : k = k5
    · subst hk5; exact absurd ha' (hNotPerc5N a' hN).2
    by_cases hkM : ∃ j : Fin kCnt, k = mkts j.val j.isLt
    · rcases hkM with ⟨j, rfl⟩; obtain ⟨m, _, _, hmC, _, _, _, hmSz, _⟩ := hMktN j.val j.isLt
      rw [hmC] at hN; cases hN; exact absurd (hmSz.symm.trans ha'.2.1) (by decide)
    · have hNDt : ¬ Op23DirtyAll metas kCnt hLen k := by rintro (h | h | h | h | ⟨j, h⟩) <;> first | exact hk0 h | exact hk1 h | exact hk3 h | exact hk5 h | exact hkM ⟨j, h⟩
      exact hCleanI.1 k a' hNDt (hCleanN.2 k a' hNDt hN (by rw [ha'.2.1]; decide))
  have hNonPflKeep : ∀ k a, (commitTx c metas signers s_i).accts k = some a →
      k ≠ k1 → k ≠ k3 → isLivePflAcct df.percProgId a → (commitTx c metas signers sNext).accts k = some a := fun k a hI hk1 hk3 ha => by
    by_cases hk0 : k = k0
    · subst hk0; exact absurd ha (hNotPerc0I a hI).2
    by_cases hk5 : k = k5
    · subst hk5; exact absurd ha (hNotPerc5I a hI).2
    by_cases hkM : ∃ j : Fin kCnt, k = mkts j.val j.isLt
    · rcases hkM with ⟨j, rfl⟩; obtain ⟨m, _, _, hmC, _, _, _, hmSz, _⟩ := hMktI j.val j.isLt
      rw [hmC] at hI; cases hI; exact absurd (hmSz.symm.trans ha.2.1) (by decide)
    · have hNDt : ¬ Op23DirtyAll metas kCnt hLen k := by rintro (h | h | h | h | ⟨j, h⟩) <;> first | exact hk0 h | exact hk1 h | exact hk3 h | exact hk5 h | exact hkM ⟨j, h⟩
      exact hCleanN.1 k a hNDt (hCleanI.2 k a hNDt hI (by rw [ha.2.1]; decide))
  have hCoverNext : ∀ pKey p, (commitTx c metas signers sNext).accts pKey = some p →
      isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys := fun pKey p hN hL hD => by
    by_cases hk1 : pKey = k1
    · subst hk1; rw [hP1N] at hN; cases hN; exact hInvI.hInv.2.1 k1 p1I hP1I hP1IL (hP1ID.trans (hP1ND.symm.trans hD))
    by_cases hk3 : pKey = k3
    · subst hk3; rw [hP3N] at hN; cases hN; exact hInvI.hInv.2.1 k3 p3I hP3I hP3IL (hP3ID.trans (hP3ND.symm.trans hD))
    · exact hInvI.hInv.2.1 pKey p (hNonPflBack pKey p hN hk1 hk3 hL) hL hD
  -- Helper: compute `OCohPair (mkts i hi) fLData fSData sa5 sNext` cleanly (shared by Case B and Case C!)
  have hGetOC : OCohPair (mkts i hi) fLData fSData sa5 sNext := by
    have hfLV' : PflPtrValid fLData := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hfTV; exact hEnv.hfLV
    have hfSV' : PflPtrValid fSData := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hfLV; exact hEnv.hfTV
    have hDFL' : spansDisjoint dData DexOff.size fLData PflOff.size := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hDM; exact hEnv.hDFL
    have hDFS' : spansDisjoint dData DexOff.size fSData PflOff.size := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hDFL; exact hEnv.hDM
    have hMFL' : spansDisjoint mDataI MktOff.size fLData PflOff.size := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hMiT i hi; exact hEnv.hMiL i hi
    have hMFS' : spansDisjoint mDataI MktOff.size fSData PflOff.size := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hMiL i hi; exact hEnv.hMiT i hi
    have hLS' : spansDisjoint fLData PflOff.size fSData PflOff.size := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hTL; exact spansDisjoint_symm hEnv.hTL
    have hMKL' : spansDisjoint fLData PflOff.size (sa5.readU64 (argsBuf + 0)) 32 := by rw [hSaA0]; rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hKpFacts.2.2.2.2.1; exact hKpFacts.2.2.2.2.2.1
    have hMKS' : spansDisjoint fSData PflOff.size (sa5.readU64 (argsBuf + 0)) 32 := by rw [hSaA0]; rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hKpFacts.2.2.2.2.2.1; exact hKpFacts.2.2.2.2.1
    have hMkHi' : STACK_MEM_HI.toNat ≤ (sa5.readU64 (argsBuf + 0)).toNat := by rw [hSaA0]; exact hKpFacts.2.1
    have hmNW' : (sa5.readU64 (argsBuf + 0)).toNat + 32 ≤ 2 ^ 64 := by rw [hSaA0]; exact hKpFacts.1
    have hMktI' : readPubkey sa5 (sa5.readU64 (argsBuf + 0)) = mkts i hi := by rw [hSaA0]; exact hKpFacts.2.2.2.2.2.2
    rcases hCore with ⟨_, hN⟩ | ⟨_, hC⟩
    · exact otherPubkeyCohPres_tradeNettedCore (mkts i hi) hEnv.hdV (hEnv.hMktV i hi) hfLV' hfSV' (hEnv.hDMi i hi)
        hDFL' hDFS' hMFL' hMFS' hLS' hmNW' hMkHi' (by rw [hSaA0]; exact hKpFacts.2.2.1) (by rw [hSaA0]; exact hKpFacts.2.2.2.1) hMKL' hMKS' hMktI' hSaRoom hN
    · exact otherPubkeyCohPres_tradeCore (mkts i hi) hEnv.hdV (hEnv.hMktV i hi) hfLV' hfSV' (hEnv.hDMi i hi)
        hDFL' hDFS' hMFL' hMFS' hLS' hmNW' hMkHi' hMKL' hMKS' hMktI' (hSaRoom.mono (by unfold tradeCoreStackNeed; split <;> omega)) hC
  have hOCT : OtherPubkeyCohPres (mkts i hi) fT s_i sNext := by
    have hT0 : OtherPubkeyCohPres (mkts i hi) fT sa5 sNext := by
      rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGetOC.1; exact hGetOC.2
    exact (otherPubkeyCohPres_accMem hEnv.hfTV hEnv.hfLV hSaUnch).1.trans hT0
  have hOCL : OtherPubkeyCohPres (mkts i hi) fL s_i sNext := by
    have hL0 : OtherPubkeyCohPres (mkts i hi) fL sa5 sNext := by
      rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGetOC.2; exact hGetOC.1
    exact (otherPubkeyCohPres_accMem hEnv.hfTV hEnv.hfLV hSaUnch).2.trans hL0
  -- Split on `k0 = df.dexKey` vs `k0 ≠ df.dexKey`
  by_cases hDex : k0 = df.dexKey
  · by_cases hMktEq : mkts i hi = mktKey
    · -- `mkts i hi = mktKey`
      by_cases hAct : s_i.readU8 (mDataI + MktOff.status) = STATUS_ACTIVE
      · -- Case D: target market, ACTIVE!
        have hP1ID' : acctPflDex p1I = df.dexKey := hP1ID.trans hDex
        have hP3ID' : acctPflDex p3I = df.dexKey := hP3ID.trans hDex
        have hP1ND' : acctPflDex p1N = df.dexKey := hP1ND.trans hDex
        have hP3ND' : acctPflDex p3N = df.dexKey := hP3ND.trans hDex
        obtain ⟨mI, mIPre, _, hmIC, hmILPre, hmIL, hmID, _, hmISt, hmIKL, hmIKS, hmIU64⟩ := hMktI i hi
        obtain ⟨mN, _, _, hmNC, _, hmNL, hmND, _, hmNSt, hmNKL, hmNKS, hmNU64⟩ := hMktN i hi
        have hSzMi : mIPre.data.size = 464 := hmILPre.2.1
        have hmIC' : (commitTx c metas signers s_i).accts mktKey = some mI := by rwa [← hMktEq]
        have hmNC' : (commitTx c metas signers sNext).accts mktKey = some mN := by rwa [← hMktEq]
        have hmID' : acctMktDex mI = df.dexKey := hmID.trans hDex
        have hmND' : acctMktDex mN = df.dexKey := hmND.trans hDex
        have hmIAct : acctMktStatus mI = STATUS_ACTIVE := hmISt.trans hAct
        have hCi1 := commitTx_pfl_unreal_post hB (by omega) hS.hNd1 hS.hP1Get hS.hLiveP1 hP1I (hP1ISz.trans hS.hLiveP1.2.1.symm)
          (fun o ho => hP1IB o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IU o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IP o (by rw [← hSzP1]; exact ho)) hP1IL hP1ID'
        have hCi3 := commitTx_pfl_unreal_post hB (by omega) hS.hNd3 hS.hP3Get hS.hLiveP3 hP3I (hP3ISz.trans hS.hLiveP3.2.1.symm)
          (fun o ho => hP3IB o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IU o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IP o (by rw [← hSzP3]; exact ho)) hP3IL hP3ID'
        have hCn1 := commitTx_pfl_unreal_post hB (by omega) hS.hNd1 hS.hP1Get hS.hLiveP1 hP1N (hP1NSz.trans hS.hLiveP1.2.1.symm)
          (fun o ho => hP1NB o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1NU o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1NP o (by rw [← hSzP1]; exact ho)) hP1NL hP1ND'
        have hCn3 := commitTx_pfl_unreal_post hB (by omega) hS.hNd3 hS.hP3Get hS.hLiveP3 hP3N (hP3NSz.trans hS.hLiveP3.2.1.symm)
          (fun o ho => hP3NB o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3NU o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3NP o (by rw [← hSzP3]; exact ho)) hP3NL hP3ND'
        have hCohT_si := svm_coh_of_commitTx hB (by omega) hS.hNd1 hS.hP1Get hS.hLiveP1 hP1I hP1IL hP1ID'
          (fun o ho => hP1IB o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IU o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IP o (by rw [← hSzP1]; exact ho)) hInvI.hCoh
        have hCohL_si := svm_coh_of_commitTx hB (by omega) hS.hNd3 hS.hP3Get hS.hLiveP3 hP3I hP3IL hP3ID'
          (fun o ho => hP3IB o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IU o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IP o (by rw [← hSzP3]; exact ho)) hInvI.hCoh
        have hNST_si := svm_noSatLoss_of_commitTx hB (jM := 6 + i) (jP := 1) (by omega) (by omega) hS.hNd1 hmILPre hS.hP1Get hS.hLiveP1
          hmIC' hmIL hmID' hmIAct hP1I hP1IL hP1ID' (fun o ho => hmIU64 o (by rw [← hSzMi]; exact ho))
          (fun o ho => hP1IB o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IU o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IP o (by rw [← hSzP1]; exact ho)) hInvI.hNoSat
        have hNSL_si := svm_noSatLoss_of_commitTx hB (jM := 6 + i) (jP := 3) (by omega) (by omega) hS.hNd3 hmILPre hS.hP3Get hS.hLiveP3
          hmIC' hmIL hmID' hmIAct hP3I hP3IL hP3ID' (fun o ho => hmIU64 o (by rw [← hSzMi]; exact ho))
          (fun o ho => hP3IB o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IU o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IP o (by rw [← hSzP3]; exact ho)) hInvI.hNoSat
        have hSaMkt : ∀ x, inSpan mDataI MktOff.size x → sa5.mem x = s_i.mem x := fun x hx =>
          hSaUnch x (by unfold inSpan at hx; dsimp only [mDataI] at hx; have := (hEnv.hMktV i hi).1; omega)
        have hSaCohT := (otherPubkeyCohPres_accMem (mktI := mktKey) hEnv.hfTV hEnv.hfLV hSaUnch).1.preserves_coh hCohT_si
        have hSaCohL := (otherPubkeyCohPres_accMem (mktI := mktKey) hEnv.hfTV hEnv.hfLV hSaUnch).2.preserves_coh hCohL_si
        have h1n : (1 : UInt64).toNat = 1 := rfl
        have hSaMktKs : (sa5.readU64 (mDataI + MktOff.kLong)) = (s_i.readU64 (mDataI + MktOff.kLong)) ∧
            (sa5.readU64 (mDataI + MktOff.kShort)) = (s_i.readU64 (mDataI + MktOff.kShort)) :=
          ⟨readU64_eq_of_memEqRange ((hEnv.hMktV i hi).off_noWrap (off := MktOff.kLong) (w := 8) (by decide) (by decide)).2.1
             fun x hx => hSaMkt x ((hEnv.hMktV i hi).inSpan_sub (by decide) hx),
           readU64_eq_of_memEqRange ((hEnv.hMktV i hi).off_noWrap (off := MktOff.kShort) (w := 8) (by decide) (by decide)).2.1
             fun x hx => hSaMkt x ((hEnv.hMktV i hi).inSpan_sub (by decide) hx)⟩
        have hSaLegFields : ∀ {f : Ptr} (hf : PflPtrValid f) {idx : Nat}, idx < 8 →
            sa5.readU8 (Program.legPtrAt f (UInt64.ofNat idx) + LegOff.active) = s_i.readU8 (Program.legPtrAt f (UInt64.ofNat idx) + LegOff.active) ∧
            sa5.readU8 (Program.legPtrAt f (UInt64.ofNat idx) + LegOff.side) = s_i.readU8 (Program.legPtrAt f (UInt64.ofNat idx) + LegOff.side) ∧
            readPubkey sa5 (Program.legPtrAt f (UInt64.ofNat idx) + LegOff.market) = readPubkey s_i (Program.legPtrAt f (UInt64.ofNat idx) + LegOff.market) ∧
            sa5.readU64 (Program.legPtrAt f (UInt64.ofNat idx) + LegOff.rawBasis) = s_i.readU64 (Program.legPtrAt f (UInt64.ofNat idx) + LegOff.rawBasis) ∧
            sa5.readU64 (Program.legPtrAt f (UInt64.ofNat idx) + LegOff.entryK) = s_i.readU64 (Program.legPtrAt f (UInt64.ofNat idx) + LegOff.entryK) := fun {f} hf {idx} hi8 => by
          have hLpv := legPtrAt_spanValid hf (ofNat_lt8 hi8)
          have hIn : ∀ x, inSpan (Program.legPtrAt f (UInt64.ofNat idx)) PflOff.legStride x → sa5.mem x = s_i.mem x := fun x hx =>
            hSaUnch x (by unfold inSpan at hx; have := hLpv.1; omega)
          exact ⟨hIn _ (hLpv.inSpan_sub (off := LegOff.active) (w := 1) (by decide) (by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)),
                 hIn _ (hLpv.inSpan_sub (off := LegOff.side) (w := 1) (by decide) (by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)),
                 readPubkey_eq_of_memEqRange (hLpv.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1 fun x hx => hIn x (hLpv.inSpan_sub (by decide) hx),
                 readU64_eq_of_memEqRange (hLpv.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 fun x hx => hIn x (hLpv.inSpan_sub (by decide) hx),
                 readU64_eq_of_memEqRange (hLpv.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 fun x hx => hIn x (hLpv.inSpan_sub (by decide) hx)⟩
        have hSaNST : SvmMktNoSatLoss mktKey mDataI fT sa5 := fun idx hi8 hA hM hSd hRw hK => by
          obtain ⟨hA', hS', hM', hR', hE'⟩ := hSaLegFields hEnv.hfTV hi8
          have hKSide : (sa5.readU64 (mDataI + if sa5.readU8 (Program.legPtrAt fT (UInt64.ofNat idx) + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) =
              (s_i.readU64 (mDataI + if s_i.readU8 (Program.legPtrAt fT (UInt64.ofNat idx) + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) := by
            rw [hS']; split
            · exact hSaMktKs.1
            · exact hSaMktKs.2
          rw [hKSide, hR', hE']; rw [hKSide, hE'] at hK; exact hNST_si idx hi8 (by rwa [← hA']) (by rwa [← hM']) (by rwa [← hS']) (by rwa [← hR']) hK
        have hSaNSL : SvmMktNoSatLoss mktKey mDataI fL sa5 := fun idx hi8 hA hM hSd hRw hK => by
          obtain ⟨hA', hS', hM', hR', hE'⟩ := hSaLegFields hEnv.hfLV hi8
          have hKSide : (sa5.readU64 (mDataI + if sa5.readU8 (Program.legPtrAt fL (UInt64.ofNat idx) + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) =
              (s_i.readU64 (mDataI + if s_i.readU8 (Program.legPtrAt fL (UInt64.ofNat idx) + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) := by
            rw [hS']; split
            · exact hSaMktKs.1
            · exact hSaMktKs.2
          rw [hKSide, hR', hE']; rw [hKSide, hE'] at hK; exact hNSL_si idx hi8 (by rwa [← hA']) (by rwa [← hM']) (by rwa [← hS']) (by rwa [← hR']) hK
        obtain ⟨hOiEq0, hSumL0, hSumS0, _, _, _, _, hSolv0⟩ := hInvI.hInv.2.2 mI hmIC' hmIL hmID' hmIAct
        have hMPreRd : ∀ off : UInt64, off.toNat + 8 ≤ 464 → sa5.readU64 (mDataI + off) = byteArrayReadU64 mI.data off.toNat := fun off ho => by
          have hMktSz : MktOff.size.toNat = 464 := rfl
          have h8n : (8 : UInt64).toNat = 8 := rfl
          have hNWa := ((hEnv.hMktV i hi).off_noWrap (off := off) (w := 8) (by omega) (by decide)).2.1
          have hRd := readU64_eq_of_memEqRange (s2 := s_i) hNWa fun x hx => hSaMkt x ((hEnv.hMktV i hi).inSpan_sub (by omega) hx)
          rw [hRd, hmIU64 off.toNat ho, UInt64.ofNat_toNat]
        have hMNPostRd : ∀ off : UInt64, off.toNat + 8 ≤ 464 → byteArrayReadU64 mN.data off.toNat = sNext.readU64 (mDataI + off) := fun off ho => by
          have := hmNU64 off.toNat ho; rwa [UInt64.ofNat_toNat] at this
        have hDelta : sNext.readU8 (mDataI + MktOff.status) = STATUS_ACTIVE ∧
            sNext.readU64 (mDataI + MktOff.kLong) = sa5.readU64 (mDataI + MktOff.kLong) ∧
            sNext.readU64 (mDataI + MktOff.kShort) = sa5.readU64 (mDataI + MktOff.kShort) ∧
            (sNext.readU64 (mDataI + MktOff.oiLong)).toNat = (sNext.readU64 (mDataI + MktOff.oiShort)).toNat ∧
            (sNext.readU64 (mDataI + MktOff.oiLong)).toNat ≤ (sNext.readU64 (mDataI + MktOff.rawBasisLong)).toNat ∧
            (sNext.readU64 (mDataI + MktOff.oiShort)).toNat ≤ (sNext.readU64 (mDataI + MktOff.rawBasisShort)).toNat ∧
            (sNext.readU64 (mDataI + MktOff.rawBasisLong)).toNat * (sNext.readU64 (mDataI + MktOff.adlLong)).toNat ≤ (sNext.readU64 (mDataI + MktOff.oiLong)).toNat * ADL_ONE.toNat ∧
            (sNext.readU64 (mDataI + MktOff.rawBasisShort)).toNat * (sNext.readU64 (mDataI + MktOff.adlShort)).toNat ≤ (sNext.readU64 (mDataI + MktOff.oiShort)).toNat * ADL_ONE.toNat ∧
            ((sNext.readU64 (mDataI + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktKey SIDE_LONG fLData sa5 + svmPflSideRaw mktKey SIDE_LONG fSData sa5 =
              (sa5.readU64 (mDataI + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktKey SIDE_LONG fLData sNext + svmPflSideRaw mktKey SIDE_LONG fSData sNext) ∧
            ((sNext.readU64 (mDataI + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktKey SIDE_SHORT fLData sa5 + svmPflSideRaw mktKey SIDE_SHORT fSData sa5 =
              (sa5.readU64 (mDataI + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktKey SIDE_SHORT fLData sNext + svmPflSideRaw mktKey SIDE_SHORT fSData sNext) ∧
            (svmMktPoolNetInt mDataI sNext + svmPflSideUnreal mktKey SIDE_LONG (sNext.readU64 (mDataI + MktOff.kLong)).toNat fLData sNext +
              svmPflSideUnreal mktKey SIDE_LONG (sNext.readU64 (mDataI + MktOff.kLong)).toNat fSData sNext +
              svmPflSideUnreal mktKey SIDE_SHORT (sNext.readU64 (mDataI + MktOff.kShort)).toNat fLData sNext +
              svmPflSideUnreal mktKey SIDE_SHORT (sNext.readU64 (mDataI + MktOff.kShort)).toNat fSData sNext ≥
             svmMktPoolNetInt mDataI sa5 + svmPflSideUnreal mktKey SIDE_LONG (sa5.readU64 (mDataI + MktOff.kLong)).toNat fLData sa5 +
              svmPflSideUnreal mktKey SIDE_LONG (sa5.readU64 (mDataI + MktOff.kLong)).toNat fSData sa5 +
              svmPflSideUnreal mktKey SIDE_SHORT (sa5.readU64 (mDataI + MktOff.kShort)).toNat fLData sa5 +
              svmPflSideUnreal mktKey SIDE_SHORT (sa5.readU64 (mDataI + MktOff.kShort)).toNat fSData sa5) ∧
            SvmPflMktCoherent mktKey fLData sNext ∧ SvmPflMktCoherent mktKey fSData sNext ∧
            SvmMktNoSatLoss mktKey mDataI fLData sNext ∧ SvmMktNoSatLoss mktKey mDataI fSData sNext := by
          have hFreshFn : sa5.readU64 (argsBuf + 32) ≠ 0 → FreshCtxSafe (STACK_MEM_HI - 872) dData mDataI fLData fSData sa5 (sa5.readU64 (argsBuf + 32)) := fun _ => by
            rw [hSaA32]
            exact op23_freshCtxSafe hB hS hi hPair (fun x hx1 hx2 => by rw [hSaOut x (Or.inr (by omega))]; exact hInvI.hStk x (by omega) hx2) hSaAccOut
          have hDFL' : spansDisjoint dData DexOff.size fLData PflOff.size := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hDM; exact hEnv.hDFL
          have hDFS' : spansDisjoint dData DexOff.size fSData PflOff.size := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hDFL; exact hEnv.hDM
          have hMFL' : spansDisjoint mDataI MktOff.size fLData PflOff.size := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hMiT i hi; exact hEnv.hMiL i hi
          have hMFS' : spansDisjoint mDataI MktOff.size fSData PflOff.size := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hMiL i hi; exact hEnv.hMiT i hi
          have hLS' : spansDisjoint fLData PflOff.size fSData PflOff.size := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEnv.hTL; exact spansDisjoint_symm hEnv.hTL
          have hMKL' : spansDisjoint fLData PflOff.size (sa5.readU64 (argsBuf + 0)) 32 := by rw [hSaA0]; rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hKpFacts.2.2.2.2.1; exact hKpFacts.2.2.2.2.2.1
          have hMKS' : spansDisjoint fSData PflOff.size (sa5.readU64 (argsBuf + 0)) 32 := by rw [hSaA0]; rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hKpFacts.2.2.2.2.2.1; exact hKpFacts.2.2.2.2.1
          have hCohL' : SvmPflMktCoherent mktKey fLData sa5 := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hSaCohT; exact hSaCohL
          have hCohS' : SvmPflMktCoherent mktKey fSData sa5 := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hSaCohL; exact hSaCohT
          have hNSL' : SvmMktNoSatLoss mktKey mDataI fLData sa5 := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hSaNST; exact hSaNSL
          have hNSS' : SvmMktNoSatLoss mktKey mDataI fSData sa5 := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hSaNSL; exact hSaNST
          have hStActSa : sa5.readU8 (mDataI + MktOff.status) = STATUS_ACTIVE := by
            have hM : sa5.mem (mDataI + MktOff.status) = s_i.mem (mDataI + MktOff.status) :=
              hSaMkt _ ((hEnv.hMktV i hi).inSpan_sub (off := MktOff.status) (w := 1) (by decide) (by unfold inSpan; dsimp only [mDataI]; exact ⟨Nat.le_refl _, by omega⟩))
            change sa5.mem _ = _; rw [hM]; exact hAct
          have hMktK' : readPubkey sa5 (sa5.readU64 (argsBuf + 0)) = mktKey := by rw [hSaA0, hKpFacts.2.2.2.2.2.2]; exact hMktEq
          have hArgs1 : sa5.stackSp.toNat ≤ argsBuf.toNat := by rw [hSaSp]; exact hInvI.hSpLe
          have hArgs2 : argsBuf.toNat + 40 ≤ STACK_MEM_HI.toNat := by dsimp only [argsBuf]; omega
          have hFHi : sa5.stackSp.toNat ≤ (STACK_MEM_HI - 872).toNat := by rw [hSaSp]; exact Nat.le_trans hInvI.hSpLe (by omega)
          rcases hCore with ⟨_, hN⟩ | ⟨_, hC⟩
          · have hRes := tradeNettedCore_preserves_svmPnlSolvent_singleCoh dData mDataI fLData fSData argsBuf mktKey (STACK_MEM_HI - 872) sa5 sNext
              hEnv.hdV (hEnv.hMktV i hi) hfLV' hfSV' (hEnv.hDMi i hi) hDFL' hDFS' hMFL' hMFS' hLS'
              (by rw [hSaA0]; exact hKpFacts.1) (by rw [hSaA0]; exact hKpFacts.2.1) (by rw [hSaA0]; exact hKpFacts.2.2.1) (by rw [hSaA0]; exact hKpFacts.2.2.2.1)
              hMKL' hMKS' hArgs1 hArgs2 hFHi hFreshFn hMktK' hStActSa
              (by rw [hMPreRd MktOff.oiLong (by decide), hMPreRd MktOff.oiShort (by decide)]; exact hOiEq0)
              (by rw [hMPreRd MktOff.oiLong (by decide), hMPreRd MktOff.rawBasisLong (by decide)]; exact hInvI.hInv.2.2 mI hmIC' hmIL hmID' hmIAct |>.2.2.2.1)
              (by rw [hMPreRd MktOff.oiShort (by decide), hMPreRd MktOff.rawBasisShort (by decide)]; exact hInvI.hInv.2.2 mI hmIC' hmIL hmID' hmIAct |>.2.2.2.2.1)
              (by rw [hMPreRd MktOff.rawBasisLong (by decide), hMPreRd MktOff.adlLong (by decide), hMPreRd MktOff.oiLong (by decide)]; exact hInvI.hInv.2.2 mI hmIC' hmIL hmID' hmIAct |>.2.2.2.2.2.1)
              (by rw [hMPreRd MktOff.rawBasisShort (by decide), hMPreRd MktOff.adlShort (by decide), hMPreRd MktOff.oiShort (by decide)]; exact hInvI.hInv.2.2 mI hmIC' hmIL hmID' hmIAct |>.2.2.2.2.2.2.1)
              hCohL' hCohS' hNSL' hNSS' hSaRoom hN
            exact ⟨hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.1,
              hRes.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.1,
              hRes.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          · have hRes := tradeCore_preserves_svmPnlSolvent_singleCoh dData mDataI fLData fSData argsBuf mktKey (STACK_MEM_HI - 872) sa5 sNext
              hEnv.hdV (hEnv.hMktV i hi) hfLV' hfSV' (hEnv.hDMi i hi) hDFL' hDFS' hMFL' hMFS' hLS'
              (by rw [hSaA0]; exact hKpFacts.1) (by rw [hSaA0]; exact hKpFacts.2.1) (by rw [hSaA0]; exact hKpFacts.2.2.1) (by rw [hSaA0]; exact hKpFacts.2.2.2.1)
              hMKL' hMKS' hArgs1 hArgs2 hFHi hFreshFn hMktK' hStActSa
              (by rw [hMPreRd MktOff.oiLong (by decide), hMPreRd MktOff.oiShort (by decide)]; exact hOiEq0)
              (by rw [hMPreRd MktOff.oiLong (by decide), hMPreRd MktOff.rawBasisLong (by decide)]; exact hInvI.hInv.2.2 mI hmIC' hmIL hmID' hmIAct |>.2.2.2.1)
              (by rw [hMPreRd MktOff.oiShort (by decide), hMPreRd MktOff.rawBasisShort (by decide)]; exact hInvI.hInv.2.2 mI hmIC' hmIL hmID' hmIAct |>.2.2.2.2.1)
              (by rw [hMPreRd MktOff.rawBasisLong (by decide), hMPreRd MktOff.adlLong (by decide), hMPreRd MktOff.oiLong (by decide)]; exact hInvI.hInv.2.2 mI hmIC' hmIL hmID' hmIAct |>.2.2.2.2.2.1)
              (by rw [hMPreRd MktOff.rawBasisShort (by decide), hMPreRd MktOff.adlShort (by decide), hMPreRd MktOff.oiShort (by decide)]; exact hInvI.hInv.2.2 mI hmIC' hmIL hmID' hmIAct |>.2.2.2.2.2.2.1)
              hCohL' hCohS' hNSL' hNSS' (hSaRoom.mono (by decide)) hC
            exact ⟨hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.1,
              hRes.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.1,
              hRes.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        have hSaPflEq : ∀ {f : Ptr} (hf : PflPtrValid f),
            (∀ sd, svmPflSideRaw mktKey sd f sa5 = svmPflSideRaw mktKey sd f s_i) ∧
            (∀ sd kSide, svmPflSideUnreal mktKey sd kSide f sa5 = svmPflSideUnreal mktKey sd kSide f s_i) := fun {f} hf =>
          ⟨fun sd => sumN_congr _ _ MAX_LEGS.toNat fun idx hi8 => by
             obtain ⟨hA', hS', hM', hR', _⟩ := hSaLegFields hf hi8
             unfold svmLegSideRaw ProofC_WindDownLiveness.svmLegSideRaw; dsimp only; rw [hA', hM', hS', hR'],
           fun sd kSide => sumListInt_congr _ _ (List.range MAX_LEGS.toNat) fun idx hi8 => by
             obtain ⟨hA', hS', hM', hR', hE'⟩ := hSaLegFields hf (List.mem_range.mp hi8)
             unfold svmLegSideUnreal; dsimp only; rw [hA', hM', hS', hR', hE']⟩
        have hKL_eq := hSaMktKs.1
        have hKS_eq := hSaMktKs.2
        have hPoolPre : ((acctMktRealizedPool mI).toNat : Int) * D_PNL - (((acctMktTotalPosPnl mI).toNat : Int) + (acctMktInsFronted mI).toNat) * D_PNL =
            svmMktPoolNetInt mDataI sa5 := by
          unfold acctMktRealizedPool acctMktTotalPosPnl acctMktInsFronted svmMktPoolNetInt
          rw [hMPreRd MktOff.realizedPool (by decide), hMPreRd MktOff.totalPosPnl (by decide), hMPreRd MktOff.insFronted (by decide)]
        have hPoolPost : ((acctMktRealizedPool mN).toNat : Int) * D_PNL - (((acctMktTotalPosPnl mN).toNat : Int) + (acctMktInsFronted mN).toNat) * D_PNL =
            svmMktPoolNetInt mDataI sNext := by
          unfold acctMktRealizedPool acctMktTotalPosPnl acctMktInsFronted svmMktPoolNetInt
          rw [hMNPostRd MktOff.realizedPool (by decide), hMNPostRd MktOff.totalPosPnl (by decide), hMNPostRd MktOff.insFronted (by decide)]
        have hKLEq : acctMktKLong mN = acctMktKLong mI := by
          unfold acctMktKLong; rw [hMNPostRd MktOff.kLong (by decide), ← hMPreRd MktOff.kLong (by decide)]; exact hDelta.2.1
        have hKSEq : acctMktKShort mN = acctMktKShort mI := by
          unfold acctMktKShort; rw [hMNPostRd MktOff.kShort (by decide), ← hMPreRd MktOff.kShort (by decide)]; exact hDelta.2.2.1
        have hNe13 : k1 ≠ k3 := txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by omega) hS.hNd1 hS.hNd3
        have hOthPflRaw : ∀ k ∈ pflKeys, k ≠ k1 → k ≠ k3 → ∀ sd idx, idx < MAX_LEGS.toNat →
            legSideRawBasis df (commitTx c metas signers sNext) mktKey sd k idx =
              legSideRawBasis df (commitTx c metas signers s_i) mktKey sd k idx ∧
            legSideEntryK df (commitTx c metas signers sNext) mktKey sd k idx =
              legSideEntryK df (commitTx c metas signers s_i) mktKey sd k idx := fun k _ hk1 hk3 sd idx _ => by
          by_cases hL : ∃ a, (commitTx c metas signers s_i).accts k = some a ∧ isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey
          · rcases hL with ⟨a, ha, haL, _⟩; unfold legSideRawBasis legSideEntryK; rw [ha, hNonPflKeep k a ha hk1 hk3 haL]; exact ⟨rfl, rfl⟩
          · have hNL_i : ∀ a, (commitTx c metas signers s_i).accts k = some a → isLiveDexPflBool df a = false := fun a ha =>
              Bool.eq_false_iff.mpr fun hT => let hP := isLiveDexPflBool_eq_true_iff.mp hT; hL ⟨a, ha, hP.1, hP.2⟩
            have hNL_n : ∀ a', (commitTx c metas signers sNext).accts k = some a' → isLiveDexPflBool df a' = false := fun a' ha' =>
              Bool.eq_false_iff.mpr fun hT => let hP := isLiveDexPflBool_eq_true_iff.mp hT; hL ⟨a', hNonPflBack k a' ha' hk1 hk3 hP.1, hP.1, hP.2⟩
            cases ha1 : (commitTx c metas signers s_i).accts k <;> cases ha2 : (commitTx c metas signers sNext).accts k <;>
              unfold legSideRawBasis legSideEntryK <;> rw [ha1, ha2]
            · exact ⟨rfl, rfl⟩
            · dsimp only; rw [hNL_n _ ha2]; simp
            · dsimp only; rw [hNL_i _ ha1]; simp
            · dsimp only; rw [hNL_i _ ha1, hNL_n _ ha2]; simp
        have hSumRaw : ∀ sd, sumChainLegs (legSideRawBasis df (commitTx c metas signers sNext) mktKey sd) MAX_LEGS.toNat pflKeys +
              svmPflSideRaw mktKey sd fT s_i + svmPflSideRaw mktKey sd fL s_i =
            sumChainLegs (legSideRawBasis df (commitTx c metas signers s_i) mktKey sd) MAX_LEGS.toNat pflKeys +
              svmPflSideRaw mktKey sd fT sNext + svmPflSideRaw mktKey sd fL sNext := fun sd => by
          have hS' := sumChainLegs_update_two_distinct_keys (legSideRawBasis df (commitTx c metas signers s_i) mktKey sd)
            (legSideRawBasis df (commitTx c metas signers sNext) mktKey sd) MAX_LEGS.toNat pflKeys k1 k3
            hInvI.hInv.1 (hInvI.hInv.2.1 k1 p1I hP1I hP1IL hP1ID') (hInvI.hInv.2.1 k3 p3I hP3I hP3IL hP3ID') hNe13
            fun k hk hk1 hk3 idx hi => (hOthPflRaw k hk hk1 hk3 sd idx hi).1
          change _ + sumN (legSideRawBasis df (commitTx c metas signers s_i) mktKey sd k1) MAX_LEGS.toNat +
              sumN (legSideRawBasis df (commitTx c metas signers s_i) mktKey sd k3) MAX_LEGS.toNat =
            _ + sumN (legSideRawBasis df (commitTx c metas signers sNext) mktKey sd k1) MAX_LEGS.toNat +
              sumN (legSideRawBasis df (commitTx c metas signers sNext) mktKey sd k3) MAX_LEGS.toNat at hS'
          dsimp only [fT, fL, k1, k3] at hS' ⊢
          rw [hCi1.2.2.2.2 mktKey sd, hCi3.2.2.2.2 mktKey sd, hCn1.2.2.2.2 mktKey sd, hCn3.2.2.2.2 mktKey sd] at hS'; exact hS'
        have hUnUp : ∀ sd kSide,
            sumChainLegsInt (legSideUnrealInt df (commitTx c metas signers sNext) mktKey sd kSide) MAX_LEGS.toNat pflKeys -
              (svmPflSideUnreal mktKey sd kSide fT sNext + svmPflSideUnreal mktKey sd kSide fL sNext) =
            sumChainLegsInt (legSideUnrealInt df (commitTx c metas signers s_i) mktKey sd kSide) MAX_LEGS.toNat pflKeys -
              (svmPflSideUnreal mktKey sd kSide fT s_i + svmPflSideUnreal mktKey sd kSide fL s_i) := fun sd kSide => by
          let fRow : Pubkey → Int := fun k => sumListInt (legSideUnrealInt df (commitTx c metas signers s_i) mktKey sd kSide k) (List.range MAX_LEGS.toNat)
          let gRow : Pubkey → Int := fun k => sumListInt (legSideUnrealInt df (commitTx c metas signers sNext) mktKey sd kSide k) (List.range MAX_LEGS.toNat)
          let midRow : Pubkey → Int := fun k => if k = k1 then gRow k1 else fRow k
          have h1 := sumListInt_update_one fRow midRow pflKeys k1 hInvI.hInv.1 (hInvI.hInv.2.1 k1 p1I hP1I hP1IL hP1ID') fun k _ hk => by simp [midRow, hk]
          have h2 := sumListInt_update_one midRow gRow pflKeys k3 hInvI.hInv.1 (hInvI.hInv.2.1 k3 p3I hP3I hP3IL hP3ID') fun k hk hk3 => by
            by_cases hk1 : k = k1; · subst hk1; simp [midRow]
            · simp only [midRow, hk1, ↓reduceIte]; exact sumListInt_congr _ _ (List.range MAX_LEGS.toNat) fun idx hIdx => by
                have ho := hOthPflRaw k hk hk1 hk3 sd idx (List.mem_range.mp hIdx)
                rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, ho.1, ho.2]
          have hMid1 : midRow k1 = gRow k1 := by simp [midRow]
          have hMid2 : midRow k3 = fRow k3 := by simp [midRow, hNe13.symm]
          change sumListInt gRow pflKeys - (svmPflSideUnreal mktKey sd kSide fT sNext + svmPflSideUnreal mktKey sd kSide fL sNext) =
            sumListInt fRow pflKeys - (svmPflSideUnreal mktKey sd kSide fT s_i + svmPflSideUnreal mktKey sd kSide fL s_i)
          dsimp only [fRow, gRow, k1, k3, fT, fL] at h1 h2 hMid1 hMid2 ⊢
          rw [hCi1.2.2.2.1 mktKey sd kSide] at h1; rw [hCn1.2.2.2.1 mktKey sd kSide] at hMid1
          rw [hCi3.2.2.2.1 mktKey sd kSide] at hMid2; rw [hCn3.2.2.2.1 mktKey sd kSide] at h2; omega
        have hKLPost : (acctMktKLong mN).toNat = (sNext.readU64 (mDataI + MktOff.kLong)).toNat := by
          unfold acctMktKLong; rw [hMNPostRd MktOff.kLong (by decide)]
        have hKLPre : (acctMktKLong mI).toNat = (sa5.readU64 (mDataI + MktOff.kLong)).toNat := by
          unfold acctMktKLong; rw [hMPreRd MktOff.kLong (by decide)]
        have hKSPost : (acctMktKShort mN).toNat = (sNext.readU64 (mDataI + MktOff.kShort)).toNat := by
          unfold acctMktKShort; rw [hMNPostRd MktOff.kShort (by decide)]
        have hKSPre : (acctMktKShort mI).toNat = (sa5.readU64 (mDataI + MktOff.kShort)).toNat := by
          unfold acctMktKShort; rw [hMPreRd MktOff.kShort (by decide)]
        have hUL := hUnUp SIDE_LONG (acctMktKLong mI).toNat; have hUS := hUnUp SIDE_SHORT (acctMktKShort mI).toNat
        have hInvN : ChainMktPnlSolventInv df (commitTx c metas signers sNext) mktKey pflKeys := by
          refine ⟨hInvI.hInv.1, hCoverNext, fun m' hM' _ _ _ => ?_⟩; rw [hmNC'] at hM'; cases hM'
          have hSumL' : (sNext.readU64 (mDataI + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktKey SIDE_LONG fT s_i + svmPflSideRaw mktKey SIDE_LONG fL s_i =
              (sa5.readU64 (mDataI + MktOff.rawBasisLong)).toNat + svmPflSideRaw mktKey SIDE_LONG fT sNext + svmPflSideRaw mktKey SIDE_LONG fL sNext := by
            have hD' := hDelta.2.2.2.2.2.2.2.2.1
            have hPreL : svmPflSideRaw mktKey SIDE_LONG fLData sa5 + svmPflSideRaw mktKey SIDE_LONG fSData sa5 =
                svmPflSideRaw mktKey SIDE_LONG fT s_i + svmPflSideRaw mktKey SIDE_LONG fL s_i := by
              rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [(hSaPflEq hEnv.hfTV).1 SIDE_LONG, (hSaPflEq hEnv.hfLV).1 SIDE_LONG]
              · rw [(hSaPflEq hEnv.hfLV).1 SIDE_LONG, (hSaPflEq hEnv.hfTV).1 SIDE_LONG, Nat.add_comm]
            have hPostL : svmPflSideRaw mktKey SIDE_LONG fLData sNext + svmPflSideRaw mktKey SIDE_LONG fSData sNext =
                svmPflSideRaw mktKey SIDE_LONG fT sNext + svmPflSideRaw mktKey SIDE_LONG fL sNext := by
              rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact Nat.add_comm _ _
            omega
          have hSumS' : (sNext.readU64 (mDataI + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktKey SIDE_SHORT fT s_i + svmPflSideRaw mktKey SIDE_SHORT fL s_i =
              (sa5.readU64 (mDataI + MktOff.rawBasisShort)).toNat + svmPflSideRaw mktKey SIDE_SHORT fT sNext + svmPflSideRaw mktKey SIDE_SHORT fL sNext := by
            have hD' := hDelta.2.2.2.2.2.2.2.2.2.1
            have hPreS : svmPflSideRaw mktKey SIDE_SHORT fLData sa5 + svmPflSideRaw mktKey SIDE_SHORT fSData sa5 =
                svmPflSideRaw mktKey SIDE_SHORT fT s_i + svmPflSideRaw mktKey SIDE_SHORT fL s_i := by
              rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [(hSaPflEq hEnv.hfTV).1 SIDE_SHORT, (hSaPflEq hEnv.hfLV).1 SIDE_SHORT]
              · rw [(hSaPflEq hEnv.hfLV).1 SIDE_SHORT, (hSaPflEq hEnv.hfTV).1 SIDE_SHORT, Nat.add_comm]
            have hPostS : svmPflSideRaw mktKey SIDE_SHORT fLData sNext + svmPflSideRaw mktKey SIDE_SHORT fSData sNext =
                svmPflSideRaw mktKey SIDE_SHORT fT sNext + svmPflSideRaw mktKey SIDE_SHORT fL sNext := by
              rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact Nat.add_comm _ _
            omega
          have hSlk := hDelta.2.2.2.2.2.2.2.2.2.2.1
          rw [← hKLPost, ← hKLPre, ← hKSPost, ← hKSPre, hKLEq, hKSEq] at hSlk
          have hSlk' : svmMktPoolNetInt mDataI sNext +
              svmPflSideUnreal mktKey SIDE_LONG (acctMktKLong mI).toNat fT sNext +
              svmPflSideUnreal mktKey SIDE_LONG (acctMktKLong mI).toNat fL sNext +
              svmPflSideUnreal mktKey SIDE_SHORT (acctMktKShort mI).toNat fT sNext +
              svmPflSideUnreal mktKey SIDE_SHORT (acctMktKShort mI).toNat fL sNext ≥
              svmMktPoolNetInt mDataI sa5 +
              svmPflSideUnreal mktKey SIDE_LONG (acctMktKLong mI).toNat fT s_i +
              svmPflSideUnreal mktKey SIDE_LONG (acctMktKLong mI).toNat fL s_i +
              svmPflSideUnreal mktKey SIDE_SHORT (acctMktKShort mI).toNat fT s_i +
              svmPflSideUnreal mktKey SIDE_SHORT (acctMktKShort mI).toNat fL s_i := by
            rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [(hSaPflEq hEnv.hfTV).2 SIDE_LONG, (hSaPflEq hEnv.hfLV).2 SIDE_LONG,
                  (hSaPflEq hEnv.hfTV).2 SIDE_SHORT, (hSaPflEq hEnv.hfLV).2 SIDE_SHORT] at hSlk
              exact hSlk
            · rw [(hSaPflEq hEnv.hfLV).2 SIDE_LONG, (hSaPflEq hEnv.hfTV).2 SIDE_LONG,
                  (hSaPflEq hEnv.hfLV).2 SIDE_SHORT, (hSaPflEq hEnv.hfTV).2 SIDE_SHORT] at hSlk
              have hSwap : ∀ p a b c d : Int, p + b + a + d + c = p + a + b + c + d := fun p a b c d => by omega
              rw [hSwap, hSwap (svmMktPoolNetInt mDataI sa5)] at hSlk
              exact hSlk
          refine ⟨by unfold acctMktOiLong acctMktOiShort; rw [hMNPostRd MktOff.oiLong (by decide), hMNPostRd MktOff.oiShort (by decide)]; exact hDelta.2.2.2.1,
            by unfold acctMktRawBasisLong at hSumL0 ⊢; rw [hMNPostRd MktOff.rawBasisLong (by decide)]; exact raw_step_2 hSumL0 (hSumRaw SIDE_LONG) (by rw [← hMPreRd MktOff.rawBasisLong (by decide)]; exact hSumL'),
            by unfold acctMktRawBasisShort at hSumS0 ⊢; rw [hMNPostRd MktOff.rawBasisShort (by decide)]; exact raw_step_2 hSumS0 (hSumRaw SIDE_SHORT) (by rw [← hMPreRd MktOff.rawBasisShort (by decide)]; exact hSumS'),
            by unfold acctMktOiLong acctMktRawBasisLong; rw [hMNPostRd MktOff.oiLong (by decide), hMNPostRd MktOff.rawBasisLong (by decide)]; exact hDelta.2.2.2.2.1,
            by unfold acctMktOiShort acctMktRawBasisShort; rw [hMNPostRd MktOff.oiShort (by decide), hMNPostRd MktOff.rawBasisShort (by decide)]; exact hDelta.2.2.2.2.2.1,
            by unfold acctMktRawBasisLong acctMktAdlLong acctMktOiLong; rw [hMNPostRd MktOff.rawBasisLong (by decide), hMNPostRd MktOff.adlLong (by decide), hMNPostRd MktOff.oiLong (by decide)]; exact hDelta.2.2.2.2.2.2.1,
            by unfold acctMktRawBasisShort acctMktAdlShort acctMktOiShort; rw [hMNPostRd MktOff.rawBasisShort (by decide), hMNPostRd MktOff.adlShort (by decide), hMNPostRd MktOff.oiShort (by decide)]; exact hDelta.2.2.2.2.2.2.2.1,
            by rw [hKLEq, hKSEq]; exact slack_step_2 hSolv0 hPoolPre hPoolPost hUL hUS hSlk'⟩
        have hCohT_next : SvmPflMktCoherent mktKey fT sNext := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hDelta.2.2.2.2.2.2.2.2.2.2.2.1; exact hDelta.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hCohL_next : SvmPflMktCoherent mktKey fL sNext := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hDelta.2.2.2.2.2.2.2.2.2.2.2.2.1; exact hDelta.2.2.2.2.2.2.2.2.2.2.2.1
        have hNST_next : SvmMktNoSatLoss mktKey mDataI fT sNext := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hDelta.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact hDelta.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hNSL_next : SvmMktNoSatLoss mktKey mDataI fL sNext := by rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hDelta.2.2.2.2.2.2.2.2.2.2.2.2.2.2; exact hDelta.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hCohN : ChainMktLegCoherent df (commitTx c metas signers sNext) mktKey := fun pK p slotIdx hP' hLP' hDP' hi8 hActP hMktP => by
          by_cases hk1 : pK = k1
          · subst hk1; rw [hP1N] at hP'; cases hP'
            exact coh_mkt_of_svm hB (by omega) hS.hNd1 hS.hP1Get hS.hLiveP1 (fun o ho => hP1NB o (by rw [← hSzP1]; exact ho))
              (fun o ho => hP1NU o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1NP o (by rw [← hSzP1]; exact ho)) hCohT_next slotIdx hi8 hActP hMktP
          by_cases hk3 : pK = k3
          · subst hk3; rw [hP3N] at hP'; cases hP'
            exact coh_mkt_of_svm hB (by omega) hS.hNd3 hS.hP3Get hS.hLiveP3 (fun o ho => hP3NB o (by rw [← hSzP3]; exact ho))
              (fun o ho => hP3NU o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3NP o (by rw [← hSzP3]; exact ho)) hCohL_next slotIdx hi8 hActP hMktP
          · exact hInvI.hCoh pK p slotIdx (hNonPflBack pK p hP' hk1 hk3 hLP') hLP' hDP' hi8 hActP hMktP
        have hNSN : ChainMktNoSatLoss df (commitTx c metas signers sNext) mktKey := fun m' hM' hLM' hDM' hStM' pK p slotIdx hP' hLP' hDP' hi8 hActP hMktP => by
          rw [hmNC'] at hM'; cases hM'
          by_cases hk1 : pK = k1
          · subst hk1; rw [hP1N] at hP'; cases hP'
            exact commitTx_leg_noSatLoss_post hB (by omega) hS.hNd1 hS.hP1Get hS.hLiveP1
              (fun o ho => hP1NB o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1NU o (by rw [← hSzP1]; exact ho))
              (fun o ho => hP1NP o (by rw [← hSzP1]; exact ho)) hmNKL hmNKS hNST_next slotIdx hi8 hActP hMktP
          by_cases hk3 : pK = k3
          · subst hk3; rw [hP3N] at hP'; cases hP'
            exact commitTx_leg_noSatLoss_post hB (by omega) hS.hNd3 hS.hP3Get hS.hLiveP3
              (fun o ho => hP3NB o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3NU o (by rw [← hSzP3]; exact ho))
              (fun o ho => hP3NP o (by rw [← hSzP3]; exact ho)) hmNKL hmNKS hNSL_next slotIdx hi8 hActP hMktP
          · have hPre := hInvI.hNoSat mI hmIC' hmIL hmID' hmIAct pK p slotIdx (hNonPflBack pK p hP' hk1 hk3 hLP') hLP' hDP' hi8 hActP hMktP
            rwa [hKLEq, hKSEq]
        exact ⟨sNext, ⟨by omega, hNextSpLe, hNextRoom, hNextStk, hNextAccOut, hInvN, hCohN, hNSN, hRest⟩⟩
      · -- Case C: target market, NOT ACTIVE!
        obtain ⟨mN, _, _, hmNC, _, _, _, _, hmNSt, _, _, _⟩ := hMktN i hi
        have hmNC' : (commitTx c metas signers sNext).accts mktKey = some mN := by rwa [← hMktEq]
        have hNotActN : acctMktStatus mN ≠ STATUS_ACTIVE := by
          have hStLo := ((hEnv.hMktV i hi).off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).2.2
          have hM : sa5.readU8 (mDataI + MktOff.status) = s_i.readU8 (mDataI + MktOff.status) :=
            hSaUnch _ (by dsimp only [mDataI] at hStLo ⊢; omega)
          rw [hmNSt, hCoreSpec.2.2, hM]; exact hAct
        have hInvN : ChainMktPnlSolventInv df (commitTx c metas signers sNext) mktKey pflKeys :=
          pnlSolventInv_preserved_by_non_active_transition hInvI.hInv hCoverNext fun m' hM' _ _ hAct' => by
            rw [hmNC'] at hM'; cases hM'; exact hNotActN hAct'
        have hCohT_si := svm_coh_of_commitTx hB (by omega) hS.hNd1 hS.hP1Get hS.hLiveP1 hP1I hP1IL (hP1ID.trans hDex)
          (fun o ho => hP1IB o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IU o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IP o (by rw [← hSzP1]; exact ho)) hInvI.hCoh
        have hCohL_si := svm_coh_of_commitTx hB (by omega) hS.hNd3 hS.hP3Get hS.hLiveP3 hP3I hP3IL (hP3ID.trans hDex)
          (fun o ho => hP3IB o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IU o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IP o (by rw [← hSzP3]; exact ho)) hInvI.hCoh
        have hCohT_next := (by rwa [hMktEq] at hOCT : OtherPubkeyCohPres mktKey fT s_i sNext).preserves_coh hCohT_si
        have hCohL_next := (by rwa [hMktEq] at hOCL : OtherPubkeyCohPres mktKey fL s_i sNext).preserves_coh hCohL_si
        have hCohN : ChainMktLegCoherent df (commitTx c metas signers sNext) mktKey := fun pK p slotIdx hP' hLP' hDP' hi8 hActP hMktP => by
          by_cases hk1 : pK = k1
          · subst hk1; rw [hP1N] at hP'; cases hP'
            exact coh_mkt_of_svm hB (by omega) hS.hNd1 hS.hP1Get hS.hLiveP1 (fun o ho => hP1NB o (by rw [← hSzP1]; exact ho))
              (fun o ho => hP1NU o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1NP o (by rw [← hSzP1]; exact ho)) hCohT_next slotIdx hi8 hActP hMktP
          by_cases hk3 : pK = k3
          · subst hk3; rw [hP3N] at hP'; cases hP'
            exact coh_mkt_of_svm hB (by omega) hS.hNd3 hS.hP3Get hS.hLiveP3 (fun o ho => hP3NB o (by rw [← hSzP3]; exact ho))
              (fun o ho => hP3NU o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3NP o (by rw [← hSzP3]; exact ho)) hCohL_next slotIdx hi8 hActP hMktP
          · exact hInvI.hCoh pK p slotIdx (hNonPflBack pK p hP' hk1 hk3 hLP') hLP' hDP' hi8 hActP hMktP
        have hNSN : ChainMktNoSatLoss df (commitTx c metas signers sNext) mktKey := fun m' hM' _ _ hAct' => by
          rw [hmNC'] at hM'; cases hM'; exact absurd hAct' hNotActN
        exact ⟨sNext, ⟨by omega, hNextSpLe, hNextRoom, hNextStk, hNextAccOut, hInvN, hCohN, hNSN, hRest⟩⟩
    · -- Case B: `k0 = df.dexKey` and `mkts i hi ≠ mktKey`
      have hMktSame : ∀ m', (commitTx c metas signers sNext).accts mktKey = some m' →
          isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
          (commitTx c metas signers s_i).accts mktKey = some m' := fun m' hM' hmL _ => by
        by_cases hk0 : mktKey = k0
        · subst hk0; exact absurd hmL (hNotPerc0N m' hM').1
        by_cases hk1 : mktKey = k1
        · subst hk1; rw [hP1N] at hM'; cases hM'; exact absurd (hP1NSz.symm.trans hmL.2.1) (by decide)
        by_cases hk3 : mktKey = k3
        · subst hk3; rw [hP3N] at hM'; cases hM'; exact absurd (hP3NSz.symm.trans hmL.2.1) (by decide)
        by_cases hk5 : mktKey = k5
        · subst hk5; exact absurd hmL (hNotPerc5N m' hM').1
        by_cases hkM : ∃ j : Fin kCnt, mktKey = mkts j.val j.isLt
        · rcases hkM with ⟨j, hEq⟩
          have hjNe : j.val ≠ i := fun h => hMktEq (by subst h; exact hEq.symm)
          rw [hEq] at hM' ⊢; rwa [← hMktNeUnch j.val j.isLt hjNe]
        · have hNDt : ¬ Op23DirtyAll metas kCnt hLen mktKey := by
            rintro (h | h | h | h | ⟨j, h⟩) <;> first | exact hk0 h | exact hk1 h | exact hk3 h | exact hk5 h | exact hkM ⟨j, h⟩
          exact hCleanI.1 mktKey m' hNDt (hCleanN.2 mktKey m' hNDt hM' (by rw [hmL.2.1]; decide))
      have hP1Eq := otherPubkeyCohPres_legChainEq hB (j := 1) (by omega) hS.hNd1 hS.hP1Get hS.hLiveP1 hP1I (hP1ISz.trans hS.hLiveP1.2.1.symm) hP1IL (hP1ID.trans hDex)
        (fun o ho => hP1IB o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IU o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IP o (by rw [← hSzP1]; exact ho))
        hP1N (hP1NSz.trans hS.hLiveP1.2.1.symm) hP1NL (hP1ND.trans hDex)
        (fun o ho => hP1NB o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1NU o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1NP o (by rw [← hSzP1]; exact ho))
        hMktEq hOCT
      have hP3Eq := otherPubkeyCohPres_legChainEq hB (j := 3) (by omega) hS.hNd3 hS.hP3Get hS.hLiveP3 hP3I (hP3ISz.trans hS.hLiveP3.2.1.symm) hP3IL (hP3ID.trans hDex)
        (fun o ho => hP3IB o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IU o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IP o (by rw [← hSzP3]; exact ho))
        hP3N (hP3NSz.trans hS.hLiveP3.2.1.symm) hP3NL (hP3ND.trans hDex)
        (fun o ho => hP3NB o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3NU o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3NP o (by rw [← hSzP3]; exact ho))
        hMktEq hOCL
      have hInvN : ChainMktPnlSolventInv df (commitTx c metas signers sNext) mktKey pflKeys := by
        apply pnlSolventInv_preserved_by_frame hInvI.hInv hCoverNext
        · intro k _ idx hi8
          by_cases hk1 : k = k1
          · subst hk1; exact ⟨(hP1Eq SIDE_LONG idx hi8).1, (hP1Eq SIDE_SHORT idx hi8).1, (hP1Eq SIDE_LONG idx hi8).2, (hP1Eq SIDE_SHORT idx hi8).2⟩
          by_cases hk3 : k = k3
          · subst hk3; exact ⟨(hP3Eq SIDE_LONG idx hi8).1, (hP3Eq SIDE_SHORT idx hi8).1, (hP3Eq SIDE_LONG idx hi8).2, (hP3Eq SIDE_SHORT idx hi8).2⟩
          · by_cases hL : ∃ a, (commitTx c metas signers s_i).accts k = some a ∧ isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey
            · rcases hL with ⟨a, ha, haL, _⟩; unfold legSideRawBasis legSideEntryK; rw [ha, hNonPflKeep k a ha hk1 hk3 haL]; exact ⟨rfl, rfl, rfl, rfl⟩
            · have hNL_i : ∀ a, (commitTx c metas signers s_i).accts k = some a → isLiveDexPflBool df a = false := fun a ha =>
                Bool.eq_false_iff.mpr fun hT => let hP := isLiveDexPflBool_eq_true_iff.mp hT; hL ⟨a, ha, hP.1, hP.2⟩
              have hNL_n : ∀ a', (commitTx c metas signers sNext).accts k = some a' → isLiveDexPflBool df a' = false := fun a' ha' =>
                Bool.eq_false_iff.mpr fun hT => let hP := isLiveDexPflBool_eq_true_iff.mp hT; hL ⟨a', hNonPflBack k a' ha' hk1 hk3 hP.1, hP.1, hP.2⟩
              cases ha1 : (commitTx c metas signers s_i).accts k <;> cases ha2 : (commitTx c metas signers sNext).accts k <;>
                unfold legSideRawBasis legSideEntryK <;> rw [ha1, ha2]
              · exact ⟨rfl, rfl, rfl, rfl⟩
              · dsimp only; rw [hNL_n _ ha2]; simp
              · dsimp only; rw [hNL_i _ ha1]; simp
              · dsimp only; rw [hNL_i _ ha1, hNL_n _ ha2]; simp
        · exact fun m' hM' hmL hmD hmSt => ⟨m', hMktSame m' hM' hmL hmD, hmL, hmD, hmSt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hCohT_si := svm_coh_of_commitTx hB (by omega) hS.hNd1 hS.hP1Get hS.hLiveP1 hP1I hP1IL (hP1ID.trans hDex)
        (fun o ho => hP1IB o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IU o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IP o (by rw [← hSzP1]; exact ho)) hInvI.hCoh
      have hCohL_si := svm_coh_of_commitTx hB (by omega) hS.hNd3 hS.hP3Get hS.hLiveP3 hP3I hP3IL (hP3ID.trans hDex)
        (fun o ho => hP3IB o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IU o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IP o (by rw [← hSzP3]; exact ho)) hInvI.hCoh
      have hCohN : ChainMktLegCoherent df (commitTx c metas signers sNext) mktKey := fun pK p slotIdx hP' hLP' hDP' hi8 hActP hMktP => by
        by_cases hk1 : pK = k1
        · subst hk1; rw [hP1N] at hP'; cases hP'
          exact coh_mkt_of_svm hB (by omega) hS.hNd1 hS.hP1Get hS.hLiveP1 (fun o ho => hP1NB o (by rw [← hSzP1]; exact ho))
            (fun o ho => hP1NU o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1NP o (by rw [← hSzP1]; exact ho)) (hOCT.preserves_coh hCohT_si) slotIdx hi8 hActP hMktP
        by_cases hk3 : pK = k3
        · subst hk3; rw [hP3N] at hP'; cases hP'
          exact coh_mkt_of_svm hB (by omega) hS.hNd3 hS.hP3Get hS.hLiveP3 (fun o ho => hP3NB o (by rw [← hSzP3]; exact ho))
            (fun o ho => hP3NU o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3NP o (by rw [← hSzP3]; exact ho)) (hOCL.preserves_coh hCohL_si) slotIdx hi8 hActP hMktP
        · exact hInvI.hCoh pK p slotIdx (hNonPflBack pK p hP' hk1 hk3 hLP') hLP' hDP' hi8 hActP hMktP
      have hNSN : ChainMktNoSatLoss df (commitTx c metas signers sNext) mktKey := fun m' hM' hmL hmD hmSt pK p slotIdx hP' hLP' hDP' hi8 hActP hMktP => by
        have hMi := hMktSame m' hM' hmL hmD
        by_cases hk1 : pK = k1
        · subst hk1; rw [hP1N] at hP'; cases hP'
          exact otherPubkeyCohPres_preserves_chainNoSatLoss_slot hB (j := 1) (by omega) hS.hNd1 hS.hP1Get hS.hLiveP1 hP1I hP1IL (hP1ID.trans hDex)
            (fun o ho => hP1IB o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IU o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1IP o (by rw [← hSzP1]; exact ho))
            (fun o ho => hP1NB o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1NU o (by rw [← hSzP1]; exact ho)) (fun o ho => hP1NP o (by rw [← hSzP1]; exact ho))
            hMktEq hMi hmL hmD hmSt hOCT hInvI.hNoSat slotIdx hi8 hActP hMktP
        by_cases hk3 : pK = k3
        · subst hk3; rw [hP3N] at hP'; cases hP'
          exact otherPubkeyCohPres_preserves_chainNoSatLoss_slot hB (j := 3) (by omega) hS.hNd3 hS.hP3Get hS.hLiveP3 hP3I hP3IL (hP3ID.trans hDex)
            (fun o ho => hP3IB o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IU o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3IP o (by rw [← hSzP3]; exact ho))
            (fun o ho => hP3NB o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3NU o (by rw [← hSzP3]; exact ho)) (fun o ho => hP3NP o (by rw [← hSzP3]; exact ho))
            hMktEq hMi hmL hmD hmSt hOCL hInvI.hNoSat slotIdx hi8 hActP hMktP
        · exact hInvI.hNoSat m' hMi hmL hmD hmSt pK p slotIdx (hNonPflBack pK p hP' hk1 hk3 hLP') hLP' hDP' hi8 hActP hMktP
      exact ⟨sNext, ⟨by omega, hNextSpLe, hNextRoom, hNextStk, hNextAccOut, hInvN, hCohN, hNSN, hRest⟩⟩
  · -- Case A: `k0 ≠ df.dexKey`! None of `Op23DirtyAll` are live dex/mkt accounts in `df` in `c_i` or `c_{i+1}`!
    have hBackA : ∀ k a', (commitTx c metas signers sNext).accts k = some a' →
        ((isLiveMktAcct df.percProgId a' ∧ acctMktDex a' = df.dexKey) ∨
         (isLivePflAcct df.percProgId a' ∧ acctPflDex a' = df.dexKey)) → (commitTx c metas signers s_i).accts k = some a' := fun k a' hN hL => by
      by_cases hk0 : k = k0
      · subst hk0; rcases hL with ⟨hm, _⟩ | ⟨hp, _⟩
        · exact False.elim ((hNotPerc0N a' hN).1 hm)
        · exact False.elim ((hNotPerc0N a' hN).2 hp)
      by_cases hk1 : k = k1
      · subst hk1; rw [hP1N] at hN; cases hN; rcases hL with ⟨hm, _⟩ | ⟨_, hD⟩
        · exact absurd (hP1NSz.symm.trans hm.2.1) (by decide)
        · exact False.elim (hDex (hP1ND.symm.trans hD))
      by_cases hk3 : k = k3
      · subst hk3; rw [hP3N] at hN; cases hN; rcases hL with ⟨hm, _⟩ | ⟨_, hD⟩
        · exact absurd (hP3NSz.symm.trans hm.2.1) (by decide)
        · exact False.elim (hDex (hP3ND.symm.trans hD))
      by_cases hk5 : k = k5
      · subst hk5; rcases hL with ⟨hm, _⟩ | ⟨hp, _⟩
        · exact False.elim ((hNotPerc5N a' hN).1 hm)
        · exact False.elim ((hNotPerc5N a' hN).2 hp)
      by_cases hkM : ∃ j : Fin kCnt, k = mkts j.val j.isLt
      · rcases hkM with ⟨j, rfl⟩; obtain ⟨m, _, _, hmC, _, _, hmD, hmSz, _⟩ := hMktN j.val j.isLt
        rw [hmC] at hN; cases hN; rcases hL with ⟨_, hD⟩ | ⟨hp, _⟩
        · exact False.elim (hDex (hmD.symm.trans hD))
        · exact absurd (hmSz.symm.trans hp.2.1) (by decide)
      · have hNDt : ¬ Op23DirtyAll metas kCnt hLen k := by
          rintro (h | h | h | h | ⟨j, h⟩) <;> first | exact hk0 h | exact hk1 h | exact hk3 h | exact hk5 h | exact hkM ⟨j, h⟩
        exact hCleanI.1 k a' hNDt (hCleanN.2 k a' hNDt hN (by rcases hL with ⟨hm, _⟩ | ⟨hp, _⟩; rw [hm.2.1]; decide; rw [hp.2.1]; decide))
    have hKeepA : ∀ k a, (commitTx c metas signers s_i).accts k = some a →
        ((isLiveMktAcct df.percProgId a ∧ acctMktDex a = df.dexKey) ∨
         (isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey)) → (commitTx c metas signers sNext).accts k = some a := fun k a hI hL => by
      by_cases hk0 : k = k0
      · subst hk0; rcases hL with ⟨hm, _⟩ | ⟨hp, _⟩
        · exact False.elim ((hNotPerc0I a hI).1 hm)
        · exact False.elim ((hNotPerc0I a hI).2 hp)
      by_cases hk1 : k = k1
      · subst hk1; rw [hP1I] at hI; cases hI; rcases hL with ⟨hm, _⟩ | ⟨_, hD⟩
        · exact absurd (hP1ISz.symm.trans hm.2.1) (by decide)
        · exact False.elim (hDex (hP1ID.symm.trans hD))
      by_cases hk3 : k = k3
      · subst hk3; rw [hP3I] at hI; cases hI; rcases hL with ⟨hm, _⟩ | ⟨_, hD⟩
        · exact absurd (hP3ISz.symm.trans hm.2.1) (by decide)
        · exact False.elim (hDex (hP3ID.symm.trans hD))
      by_cases hk5 : k = k5
      · subst hk5; rcases hL with ⟨hm, _⟩ | ⟨hp, _⟩
        · exact False.elim ((hNotPerc5I a hI).1 hm)
        · exact False.elim ((hNotPerc5I a hI).2 hp)
      by_cases hkM : ∃ j : Fin kCnt, k = mkts j.val j.isLt
      · rcases hkM with ⟨j, rfl⟩; obtain ⟨m, _, _, hmC, _, _, hmD, hmSz, _⟩ := hMktI j.val j.isLt
        rw [hmC] at hI; cases hI; rcases hL with ⟨_, hD⟩ | ⟨hp, _⟩
        · exact False.elim (hDex (hmD.symm.trans hD))
        · exact absurd (hmSz.symm.trans hp.2.1) (by decide)
      · have hNDt : ¬ Op23DirtyAll metas kCnt hLen k := by
          rintro (h | h | h | h | ⟨j, h⟩) <;> first | exact hk0 h | exact hk1 h | exact hk3 h | exact hk5 h | exact hkM ⟨j, h⟩
        exact hCleanN.1 k a hNDt (hCleanI.2 k a hNDt hI (by rcases hL with ⟨hm, _⟩ | ⟨hp, _⟩; rw [hm.2.1]; decide; rw [hp.2.1]; decide))
    have hCoverA : ∀ pKey p, (commitTx c metas signers sNext).accts pKey = some p →
        isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys := fun pKey p hp hpL hpD =>
      hInvI.hInv.2.1 pKey p (hBackA pKey p hp (Or.inr ⟨hpL, hpD⟩)) hpL hpD
    have hInvN : ChainMktPnlSolventInv df (commitTx c metas signers sNext) mktKey pflKeys := by
      apply pnlSolventInv_preserved_by_frame hInvI.hInv hCoverA
      · intro pK _ idx _
        by_cases hC : ∃ a, (commitTx c metas signers s_i).accts pK = some a ∧ isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey
        · rcases hC with ⟨a, ha, haL, haD⟩
          unfold legSideRawBasis legSideEntryK; rw [ha, hKeepA pK a ha (Or.inr ⟨haL, haD⟩)]; exact ⟨rfl, rfl, rfl, rfl⟩
        · have hNL : ∀ a, (commitTx c metas signers s_i).accts pK = some a → isLiveDexPflBool df a = false := fun a ha =>
            Bool.eq_false_iff.mpr fun hT => let hP := isLiveDexPflBool_eq_true_iff.mp hT; hC ⟨a, ha, hP.1, hP.2⟩
          have hNL' : ∀ a', (commitTx c metas signers sNext).accts pK = some a' → isLiveDexPflBool df a' = false := fun a' ha' =>
            Bool.eq_false_iff.mpr fun hT => let hP := isLiveDexPflBool_eq_true_iff.mp hT; hC ⟨a', hBackA pK a' ha' (Or.inr hP), hP.1, hP.2⟩
          cases hP1 : (commitTx c metas signers s_i).accts pK <;> cases hP2 : (commitTx c metas signers sNext).accts pK <;>
            unfold legSideRawBasis legSideEntryK <;> rw [hP1, hP2]
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · dsimp only; rw [hNL' _ hP2]; simp
          · dsimp only; rw [hNL _ hP1]; simp
          · dsimp only; rw [hNL _ hP1, hNL' _ hP2]; simp
      · exact fun m' hm' hmL hmD hmA => ⟨m', hBackA mktKey m' hm' (Or.inl ⟨hmL, hmD⟩), hmL, hmD, hmA,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hCohN : ChainMktLegCoherent df (commitTx c metas signers sNext) mktKey := fun pK p slotIdx hp hpL hpD hi8 hActP hMktP =>
      hInvI.hCoh pK p slotIdx (hBackA pK p hp (Or.inr ⟨hpL, hpD⟩)) hpL hpD hi8 hActP hMktP
    have hNSN : ChainMktNoSatLoss df (commitTx c metas signers sNext) mktKey := fun m hm hmL hmD hmSt pK p slotIdx hp hpL hpD hi8 hActP hMktP =>
      hInvI.hNoSat m (hBackA mktKey m hm (Or.inl ⟨hmL, hmD⟩)) hmL hmD hmSt pK p slotIdx (hBackA pK p hp (Or.inr ⟨hpL, hpD⟩)) hpL hpD hi8 hActP hMktP
    exact ⟨sNext, ⟨by omega, hNextSpLe, hNextRoom, hNextStk, hNextAccOut, hInvN, hCohN, hNSN, hRest⟩⟩

private theorem op23_loop_preserves
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {kCnt : Nat} {sf13 : SvmState} {dPre p1Pre p3Pre : ChainAcct}
    {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hS : Op23SetupProp df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre)
    (hEnv : CoreSlotEnv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre) :
    ∀ rem i, i + rem = kCnt → ∀ s_i,
      Op23LoopInv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre mktKey pflKeys i s_i →
      Op23LoopInv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre mktKey pflKeys kCnt sPost := by
  intro rem; induction rem with
  | zero =>
    intro i hSum s_i hInvI
    have hiEq : i = kCnt := by omega
    subst hiEq
    have hKLe := hS.hkLe
    have hMLn : MAX_LEGS.toNat = 8 := rfl
    have hLoop := hInvI.hLoop
    unfold Program.settleMatcherOffersLoop at hLoop
    by_cases hi8 : i < 8
    · have hLt8 : UInt64.ofNat i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
      have hNotLt : ¬ UInt64.ofNat i < UInt64.ofNat i := fun h => absurd (UInt64.lt_iff_toNat_lt.mp h) (Nat.lt_irrefl _)
      have hCtx24 : s_i.readU64 ((STACK_MEM_HI - 576) + 24) = UInt64.ofNat i := by
        have hNW : ((STACK_MEM_HI - 576) + 24).toNat = (STACK_MEM_HI - 576).toNat + 24 := by decide
        have hLo : (STACK_MEM_HI - 880).toNat ≤ ((STACK_MEM_HI - 576) + 24).toNat := by decide
        have hHi : ((STACK_MEM_HI - 576) + 24).toNat + 8 ≤ STACK_MEM_HI.toNat := by decide
        have h8n : (8 : UInt64).toNat = 8 := rfl
        have hRd := readU64_eq_of_memEqRange (Nat.le_trans hHi (Nat.le_of_lt STACK_MEM_HI.toNat_lt)) fun x hx =>
          hInvI.hStk x (by unfold inSpan at hx; rw [hNW] at hx; omega) (by unfold inSpan at hx; rw [hNW] at hx; omega)
        exact hRd.trans hS.hSf13Ctx24
      simp only [hLt8, ↓reduceDIte] at hLoop
      have hLoop := bind_loadU64_ok hLoop; rw [hCtx24] at hLoop
      simp only [hNotLt, ↓reduceIte] at hLoop
      cases hLoop; exact hInvI
    · have hNotLt8 : ¬ (UInt64.ofNat i < MAX_LEGS) := fun h => by
        have h1 := UInt64.lt_iff_toNat_lt.mp h
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hMLn] at h1
        omega
      simp only [hNotLt8, ↓reduceDIte] at hLoop
      cases hLoop; exact hInvI
  | succ r ih =>
    intro i hSum s_i hInvI
    obtain ⟨sNext, hInvNext⟩ := op23_loop_step hB hS hEnv (i := i) (by omega) hInvI
    exact ih (i + 1) (by omega) sNext hInvNext

/-! ===========================================================================
    SECTION 5: PUBLIC UNIFORM PRESERVATION THEOREM (`Op 23 TradeWithMatcher`)
    =========================================================================== -/

/-- **Uniform P&L-Solvency Preservation (`op23_tradeWithMatcher_preserves_pnlSolvent`)**:
    For `Op 23` (`Program.handleTradeWithMatcher`) executed under `AgaveTxBounds` and
    enforced W2 `CpiPolicyAgave`, both `ChainMktPnlSolventInv` and `ChainMktLegCoherent`
    are preserved across the matcher CPI and all `k ∈ 1..8` settlement loop iterations
    for every live market `mktKey` of deployment `df`. -/
theorem op23_tradeWithMatcher_preserves_pnlSolvent
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleTradeWithMatcher ACC_MEM_LO
             (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCoh : ChainMktLegCoherent df c mktKey)
    (hNoSat : ChainMktNoSatLoss df c mktKey) :
    ∃ pflKeys',
      ChainMktPnlSolventInv df (commitTx c metas signers sPost) mktKey pflKeys' ∧
      ChainMktLegCoherent df (commitTx c metas signers sPost) mktKey := by
  obtain ⟨kCnt, sf13, dPre, p1Pre, p3Pre, hSetup⟩ := op23_setup hPol hB hOk
  have hEnv := mkCoreSlotEnv hB hSetup
  have hBase := op23_loop_inv_base hB hSetup hEnv hInv hCoh hNoSat
  have hFinal := op23_loop_preserves hB hSetup hEnv kCnt 0 (Nat.zero_add kCnt) sf13 hBase
  exact ⟨pflKeys, hFinal.hInv, hFinal.hCoh⟩

end Percolator.Verify.PnlSolventDispatchC
