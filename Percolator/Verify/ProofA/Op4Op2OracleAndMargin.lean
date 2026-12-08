/-
  Percolator.Verify.ProofA.Op4Op2OracleAndMargin — Proof A Rules 1 & 7 (`Op 4` oracle direction
  + external funding cap via `T5OracleAuth`, & `Op 2` margin rules → 5-move keeper window).
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import Percolator.Verify.ProofA.Shared
import Percolator.Verify.T5OracleAuth
import Percolator.Verify.T7BlackoutAndT8AmmEdge
import Percolator.Verify.KeeperTraceAlgebra

namespace Percolator.Verify.ProofA_ExactRules

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs

open Percolator.Verify.ProofA.Shared

private theorem pubkeyCopy_stackSp {dst src : Ptr} {s s' : SvmState} (h : pubkeyCopy dst src s = .ok () s') :
    s'.stackSp = s.stackSp := by
  unfold pubkeyCopy at h
  rcases (bind_ok_iff ..).mp h with ⟨_, _, hl0, k0⟩; rcases (rawLoadU64_ok_iff ..).mp hl0 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp k0 with ⟨_, s1, hs1, k1⟩; rw [rawStoreU64_ok_iff] at hs1
  rcases (bind_ok_iff ..).mp k1 with ⟨_, _, hl1, k2⟩; rcases (rawLoadU64_ok_iff ..).mp hl1 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp k2 with ⟨_, s2, hs2, k3⟩; rw [rawStoreU64_ok_iff] at hs2
  rcases (bind_ok_iff ..).mp k3 with ⟨_, _, hl2, k4⟩; rcases (rawLoadU64_ok_iff ..).mp hl2 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp k4 with ⟨_, s3, hs3, k5⟩; rw [rawStoreU64_ok_iff] at hs3
  rcases (bind_ok_iff ..).mp k5 with ⟨_, _, hl3, k6⟩; rcases (rawLoadU64_ok_iff ..).mp hl3 with ⟨rfl, rfl⟩
  rw [rawStoreU64_ok_iff] at k6; subst k6 hs3 hs2 hs1; rfl


local macro "stepPure " h:ident m:term : tactic => `(tactic| rcases bind_pureM_ok $m $h with ⟨_, _, $h⟩)
local macro "stepReq " h:ident : tactic => `(tactic| have ⟨_, $h⟩ := bind_require_ok $h)

private theorem do_if_req_pure_req_jp_ok {α β : Type} {c : Prop} [Decidable c]
    {m1 : SolanaM Unit} {m2 : SolanaM β} {m3 : β → SolanaM Unit} {jp : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h1 : PureM m1) (h2 : PureM m2) (h3 : ∀ b, PureM (m3 b))
    (h : (if c then (m1 >>= fun _ => m2 >>= fun b => m3 b >>= jp) else jp ()) s = .ok r s') : jp () s = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · rcases bind_pureM_ok h1 h with ⟨_, _, h⟩; rcases bind_pureM_ok h2 h with ⟨b, _, h⟩; rcases bind_pureM_ok (h3 b) h with ⟨_, _, h⟩; exact h
  · exact h


/-! ## Section 4: Rule 1 — `Op 4` Oracle Direction + External Funding Cap (`T5OracleAuth`) -/



private theorem mkt_field_in_data4 {mData off x : UInt64} (hm : MktPtrValid mData)
    (h4 : 4 ≤ off.toNat) (ho : off.toNat + 8 ≤ MktOff.size.toNat) (hx : inSpan (mData + off) 8 x) :
    inSpanNat (mData + 4) (MktOff.size.toNat - 4) x := by
  have hO := (hm.off_noWrap (off := off) (w := 8) ho (by decide)).1
  have h4n : (4 : UInt64).toNat = 4 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl; have hSz : MktOff.size.toNat = 464 := rfl
  have hM4 : (mData + 4).toNat = mData.toNat + 4 := u64_add_toNat_noWrap (by have := hm.2; omega)
  unfold inSpan at hx; unfold inSpanNat; rw [hM4]; omega

private theorem writeMkt4_preserves {s : SvmState} {mData off v x : UInt64} (hm : MktPtrValid mData)
    (h4 : 4 ≤ off.toNat) (ho : off.toNat + 8 ≤ MktOff.size.toNat)
    (hN4 : ¬ inSpanNat (mData + 4) (MktOff.size.toNat - 4) x) : (s.writeU64 (mData + off) v).mem x = s.mem x :=
  mem_writeU64_outside_span _ _ _ _ (hm.off_noWrap (off := off) (w := 8) ho (by decide)).2.1 (fun h => hN4 (mkt_field_in_data4 hm h4 ho h))

private theorem handleUpdateOracle_preserves_outside_data4 {input : Ptr} {s s' : SvmState}
    {mkt oracleAuth : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hSp : StackRoom s 400) (hParse : parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s)
    (hm : MktPtrValid (AccountView.dataPtr mkt)) (hCall : Program.handleUpdateOracle input s = .ok () s') :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr mkt + 4) (MktOff.size.toNat - 4) x → s'.mem x = s.mem x := by
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hmHi : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat := by have := hm.1; omega
  have hApply4 : ∀ (sA sB : SvmState) (wl : Bool) (d : UInt64), StackRoom sA 16 →
      Program.applySidePay (AccountView.dataPtr mkt) wl d sA = .ok () sB →
      StackStep sA sB 16 ∧
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr mkt + 4) (MktOff.size.toNat - 4) x →
        sB.mem x = sA.mem x := fun sA sB wl d hSpA hA => by
    have hSpec := T5.applySidePay_ok_spec (AccountView.dataPtr mkt) wl d sA sB hmHi hm.2 hSpA hA
    exact ⟨hSpec.1, fun x hx hN4 => hSpec.2.1 x fun h => by
      rcases h with hS | hKL | hKS
      · omega
      · exact hN4 (mkt_field_in_data4 hm (by decide) (by decide) hKL)
      · exact hN4 (mkt_field_in_data4 hm (by decide) (by decide) hKS)⟩
  unfold Program.handleUpdateOracle at hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, s0, hP0, hCall⟩; rw [hParse] at hP0; cases hP0
  stepReq hCall; stepPure hCall (pureM_prog_requireSigner _); stepPure hCall (pureM_prog_requireWritable _); stepPure hCall (pureM_prog_checkOwnedMagic _ _ _ _)
  have hCall := bind_loadU8_ok hCall; stepReq hCall; stepPure hCall (pureM_prog_requireKeyEq _ _ _)
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨curSlot, sCk, hCk, hCall⟩
  have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot s sCk (hSp.mono (by omega)) hCk
  have hSpCk : StackRoom sCk 360 := hStCk.room_after (need := 360) (hSp.mono (by omega))
  stepLoad64 hCall; stepReq hCall; stepLoad64 hCall; have hCall := bind_loadU8_ok hCall; stepLoad64 hCall; stepReq hCall
  stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall
  let np := sCk.readU64 (ix.ptr + 1); let fs := sCk.readU8 (ix.ptr + 9); let fe := sCk.readU64 (ix.ptr + 10)
  let op := sCk.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)
  let dP := if np ≥ op then np - op else op - np
  let maxOi := if sCk.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) > sCk.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)
      then sCk.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) else sCk.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)
  have hEmpStep : ∃ sE : SvmState, StackRoom sE 160 ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sE.mem x = s.mem x) ∧
      (do
        if maxOi > 0 then do
          let curNot ← Math.mulDiv64Ceil maxOi np POS_SCALE
          SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
        if np > op then Program.applySidePay (AccountView.dataPtr mkt) true dP
        else if op > np then Program.applySidePay (AccountView.dataPtr mkt) false dP
        if fe > 0 then Program.applySidePay (AccountView.dataPtr mkt) (fs != 0) fe
        storeU64 (AccountView.dataPtr mkt) MktOff.markPrice np
        storeU64 (AccountView.dataPtr mkt) MktOff.lastOracleSlot curSlot) sE = .ok () s' := by
    by_cases hIsEmp : (sCk.readU64 (mkt.dataPtr + MktOff.oiLong) == 0 && sCk.readU64 (mkt.dataPtr + MktOff.oiShort) == 0 &&
        sCk.readU64 (mkt.dataPtr + MktOff.rawBasisLong) == 0 && sCk.readU64 (mkt.dataPtr + MktOff.rawBasisShort) == 0) = true
    · simp only [hIsEmp, ↓reduceIte] at hCall
      stepReq hCall; exact ⟨sCk, hSpCk.mono (by omega), fun x hx => hAccCk x (by omega), hCall⟩
    · simp only [hIsEmp, Bool.false_eq_true, ↓reduceIte] at hCall
      stepLoad64 hCall
      rw [bind_ok_iff] at hCall; rcases hCall with ⟨maxAll, sM1, hMul1, hCall⟩
      have ⟨_, _, _, _, hSt1, hFr1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hSpCk.mono (by omega)) hMul1
      have hSp1 := hSt1.room_after (need := 320) (hSpCk.mono (by omega))
      stepReq hCall; stepLoad64 hCall
      by_cases hCfg0 : (sM1.readU64 (mkt.dataPtr + MktOff.fundingCfg) == 0) = true
      · simp only [hCfg0, ↓reduceIte] at hCall; stepReq hCall
        exact ⟨sM1, hSp1.mono (by omega), fun x hx => (hFr1 x (by omega)).trans (hAccCk x (by omega)), hCall⟩
      · simp only [hCfg0, Bool.false_eq_true, ↓reduceIte] at hCall
        rcases do_if_val_jp_ok hCall with ⟨maxFd, sM2, hFd, hCall⟩
        have ⟨hFr2, hSt2⟩ : (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM2.mem x = sM1.mem x) ∧ StackStep sM1 sM2 32 := by
          rcases ite_sol_cases hFd with hZ | hM
          · rw [pure_ok_iff] at hZ; rw [hZ.2]; exact ⟨fun _ _ => rfl, StackStep.refl _ 32⟩
          · have ⟨_, _, _, _, hS, hF, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hSp1.mono (by omega)) hM
            have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
            exact ⟨fun x hx => hF x (by omega), ⟨by have := hS.1; omega, hS.2⟩⟩
        have hSp2 := hSt2.room_after (need := 160) (hSp1.mono (by omega))
        stepReq hCall
        exact ⟨sM2, hSp2, fun x hx => (hFr2 x hx).trans ((hFr1 x (by omega)).trans (hAccCk x (by omega))), hCall⟩
  rcases hEmpStep with ⟨sE, hSpE, hAccE, hTail⟩
  have ⟨s1, hAcc1, hSt1, hTail⟩ : ∃ s1 : SvmState, AccMemUnchanged sE s1 ∧ StackStep sE s1 32 ∧
      (do
        if np > op then Program.applySidePay (AccountView.dataPtr mkt) true dP
        else if op > np then Program.applySidePay (AccountView.dataPtr mkt) false dP
        if fe > 0 then Program.applySidePay (AccountView.dataPtr mkt) (fs != 0) fe
        storeU64 (AccountView.dataPtr mkt) MktOff.markPrice np
        storeU64 (AccountView.dataPtr mkt) MktOff.lastOracleSlot curSlot) s1 = .ok () s' := by
    by_cases hgt : maxOi > 0
    · simp only [hgt, ↓reduceIte] at hTail
      rw [bind_ok_iff] at hTail; rcases hTail with ⟨cn, sb, hC, hTail⟩
      stepReq hTail
      have ⟨_, _, _, _, _, hS, hF, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ _ _ _ _ (hSpE.mono (by omega)) hC
      exact ⟨sb, hF, ⟨by have := hS.1; omega, hS.2⟩, hTail⟩
    · simp only [hgt, ↓reduceIte] at hTail
      exact ⟨sE, AccMemUnchanged.refl _, StackStep.refl _ 32, hTail⟩
  have hSp1 := hSt1.room_after (need := 120) (hSpE.mono (by omega))
  have ⟨s2, hSt2, hOut2, hTail⟩ : ∃ s2 : SvmState, StackStep s1 s2 16 ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr mkt + 4) (MktOff.size.toNat - 4) x → s2.mem x = s1.mem x) ∧
      (do
        if fe > 0 then Program.applySidePay (AccountView.dataPtr mkt) (fs != 0) fe
        storeU64 (AccountView.dataPtr mkt) MktOff.markPrice np
        storeU64 (AccountView.dataPtr mkt) MktOff.lastOracleSlot curSlot) s2 = .ok () s' := by
    by_cases hup : np > op
    · simp only [hup, ↓reduceIte] at hTail; rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s2, hP, hTail⟩
      have hA := hApply4 s1 s2 true dP (hSp1.mono (by omega)) hP
      exact ⟨s2, hA.1, hA.2, hTail⟩
    · simp only [hup, ↓reduceIte] at hTail
      by_cases hdn : op > np
      · simp only [hdn, ↓reduceIte] at hTail; rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s2, hP, hTail⟩
        have hA := hApply4 s1 s2 false dP (hSp1.mono (by omega)) hP
        exact ⟨s2, hA.1, hA.2, hTail⟩
      · simp only [hdn, ↓reduceIte] at hTail
        exact ⟨s1, StackStep.refl _ 16, fun _ _ _ => rfl, hTail⟩
  have hSp2 := hSt2.room_after (need := 100) (hSp1.mono (by omega))
  have ⟨s3, hOut3, hTail⟩ : ∃ s3 : SvmState,
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr mkt + 4) (MktOff.size.toNat - 4) x → s3.mem x = s2.mem x) ∧
      (do
        storeU64 (AccountView.dataPtr mkt) MktOff.markPrice np
        storeU64 (AccountView.dataPtr mkt) MktOff.lastOracleSlot curSlot) s3 = .ok () s' := by
    by_cases hfe : fe > 0
    · simp only [hfe, ↓reduceIte] at hTail; rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, hF, hTail⟩
      have hA := hApply4 s2 s3 (fs != 0) fe (hSp2.mono (by omega)) hF
      exact ⟨s3, hA.2, hTail⟩
    · simp only [hfe, ↓reduceIte] at hTail
      exact ⟨s2, fun _ _ _ => rfl, hTail⟩
  stepStore64 hTail; rw [storeU64_ok_iff] at hTail; subst s'
  intro x hx hN4
  have hAccLo2 : STACK_MEM_HI.toNat ≤ x.toNat := by omega
  rw [writeMkt4_preserves hm (by decide) (by decide) hN4, writeMkt4_preserves hm (by decide) (by decide) hN4,
      hOut3 x hx hN4, hOut2 x hx hN4, hAcc1 x (fun _ => by omega), hAccE x hx]

/-- **Proof A, Rule 1 (`proofA_op4_oracle_direction_chain_exact`)**:
    Directly on compiled Phase 1 `Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost`
    with `cPost := commitTx c metas signers sPost` and `newPrice / fundSign / fundE6` pinned directly to `ix` bytes:
    1. Pins `m1 = c.accts metas[0].key`, `m2 = cPost.accts metas[0].key` (live Markets), and `(metas[1].key ∈ signers ∧ metas[1].key = acctMktOracleAuth m1)`,
    2. Empty-market snap (`oiL = 0 ∧ oiS = 0 ∧ rL = 0 ∧ rS = 0`): requires `fundSign = 0 ∧ fundE6 = 0`,
    3. Non-empty market:
       - `acctMktFundingCfg m1 = 0` → `fundSign = 0 ∧ fundE6 = 0 ∧ diff ≤ maxAllowed`,
       - `acctMktFundingCfg m1 ≠ 0` → `fundSign ≤ 1 ∧ diff + fundE6 ≤ maxAllowed ∧ fundE6 ≤ floor(oldPrice * maxFundBps * dtCap / (10000 * SLOTS_PER_8H))`,
       - Exact `kLong'` & `kShort'` equations, pure-price sign (`fundE6 = 0`), and pure-funding sign (`0 < fundE6 ∧ newPrice = oldPrice`) on `(m1, m2)`. -/
theorem proofA_op4_oracle_direction_chain_exact
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let cPost := commitTx c metas signers sPost
    let newPrice := byteArrayReadU64 ix 1
    let fundSign := byteArrayRead ix 9
    let fundE6   := byteArrayReadU64 ix 10
    2 ≤ metas.length ∧ 18 ≤ ix.size ∧
    ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length),
      ∃ (m1 m2 : ChainAcct),
        c.accts (metas[0]'h0).key = some m1 ∧ cPost.accts (metas[0]'h0).key = some m2 ∧
      isLiveMktAcct df.percProgId m1 ∧ isLiveMktAcct df.percProgId m2 ∧
      (metas[1]'h1).key ∈ signers ∧ (metas[1]'h1).key = acctMktOracleAuth m1 ∧
      0 < newPrice.toNat ∧ newPrice.toNat ≤ MAX_PRICE.toNat ∧
      acctMktStatus m1 = STATUS_ACTIVE ∧ (acctMktLastOracleSlot m1).toNat < c.slot.toNat ∧
      acctMktMarkPrice m2 = newPrice ∧ acctMktLastOracleSlot m2 = c.slot ∧
      ((acctMktOiLong m1 = 0 ∧ acctMktOiShort m1 = 0 ∧
        acctMktRawBasisLong m1 = 0 ∧ acctMktRawBasisShort m1 = 0) →
        fundSign = 0 ∧ fundE6 = 0) ∧
      ((0 < (acctMktOiLong m1).toNat ∨ 0 < (acctMktOiShort m1).toNat ∨
        0 < (acctMktRawBasisLong m1).toNat ∨ 0 < (acctMktRawBasisShort m1).toNat) →
        let oldPrice := acctMktMarkPrice m1; let lastSlot := acctMktLastOracleSlot m1
        let rawMaxMove := acctMktMaxMoveBps m1
        let effMaxMove := if c.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
        let maxAllowed := mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat
        let diff := natAbsDiff newPrice.toNat oldPrice.toNat
        let oiL := (acctMktOiLong m1).toNat; let oiS := (acctMktOiShort m1).toNat
        let rL := (acctMktRawBasisLong m1).toNat; let rS := (acctMktRawBasisShort m1).toNat
        let adlL := (acctMktAdlLong m1).toNat; let adlS := (acctMktAdlShort m1).toNat
        let kL := (acctMktKLong m1).toNat; let kS := (acctMktKShort m1).toNat
        let kL' := (acctMktKLong m2).toNat; let kS' := (acctMktKShort m2).toNat
        let pGainL := if oldPrice.toNat < newPrice.toNat then T5.oracleWinDelta adlL diff else 0
        let pLossL := if newPrice.toNat < oldPrice.toNat then T5.oracleLoseDelta oiL rL diff else 0
        let pGainS := if newPrice.toNat < oldPrice.toNat then T5.oracleWinDelta adlS diff else 0
        let pLossS := if oldPrice.toNat < newPrice.toNat then T5.oracleLoseDelta oiS rS diff else 0
        let fGainL := if 0 < fundE6.toNat ∧ fundSign ≠ 0 then T5.oracleWinDelta adlL fundE6.toNat else 0
        let fLossL := if 0 < fundE6.toNat ∧ fundSign = 0 then T5.oracleLoseDelta oiL rL fundE6.toNat else 0
        let fGainS := if 0 < fundE6.toNat ∧ fundSign = 0 then T5.oracleWinDelta adlS fundE6.toNat else 0
        let fLossS := if 0 < fundE6.toNat ∧ fundSign ≠ 0 then T5.oracleLoseDelta oiS rS fundE6.toNat else 0
        diff + fundE6.toNat ≤ maxAllowed ∧
        kL' + pLossL + fLossL = kL + pGainL + fGainL ∧ kS' + pLossS + fLossS = kS + pGainS + fGainS ∧
        (fundE6 = 0 → oldPrice.toNat ≤ newPrice.toNat →
          kL ≤ kL' ∧ kL' = kL + T5.oracleWinDelta adlL (newPrice.toNat - oldPrice.toNat) ∧
          kS' ≤ kS ∧ kS' + T5.oracleLoseDelta oiS rS (newPrice.toNat - oldPrice.toNat) = kS) ∧
        (fundE6 = 0 → newPrice.toNat ≤ oldPrice.toNat →
          kL' ≤ kL ∧ kL' + T5.oracleLoseDelta oiL rL (oldPrice.toNat - newPrice.toNat) = kL ∧
          kS ≤ kS' ∧ kS' = kS + T5.oracleWinDelta adlS (oldPrice.toNat - newPrice.toNat)) ∧
        (0 < fundE6.toNat → newPrice = oldPrice →
          (fundSign = 0 → kL' ≤ kL ∧ kL' + T5.oracleLoseDelta oiL rL fundE6.toNat = kL ∧ kS ≤ kS' ∧ kS' = kS + T5.oracleWinDelta adlS fundE6.toNat) ∧
          (fundSign ≠ 0 → kS' ≤ kS ∧ kS' + T5.oracleLoseDelta oiS rS fundE6.toNat = kS ∧ kL ≤ kL' ∧ kL' = kL + T5.oracleWinDelta adlL fundE6.toNat)) ∧
        (acctMktFundingCfg m1 = 0 → fundSign = 0 ∧ fundE6 = 0 ∧ diff ≤ maxAllowed) ∧
        (acctMktFundingCfg m1 ≠ 0 →
          let maxFundBps := ((acctMktFundingCfg m1 >>> 32) &&& 0xFFFF).toNat
          let dtCap := min (c.slot.toNat - lastSlot.toNat) (SLOTS_PER_8H.toNat * 10)
          fundSign.toNat ≤ 1 ∧ fundE6.toNat ≤ maxAllowed - diff ∧
          fundE6.toNat ≤ (oldPrice.toNat * maxFundBps * dtCap) / (BPS_DEN.toNat * SLOTS_PER_8H.toNat))) := by
  intro cPost newPriceIx fundSignIx fundE6Ix
  let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId; have hSz64 : UInt64.size = 2 ^ 64 := rfl
  obtain ⟨mkt, oracleAuth, ixS, progId, newPrice, effFundSign, effFundE6, hP2, hSigByte, hAuthRaw, hMain⟩ :=
    T5.op4_updateOracle_exact_k_direction_and_funding (by change 104 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hCall
  rcases hv.parseStrict2_ok hP2 with ⟨_, hLenSpecs, rfl, rfl, rfl, rfl, hnd0, hnd1⟩
  have hLen2 : 2 ≤ metas.length := by rw [txAccSpecs_length] at hLenSpecs; exact hLenSpecs
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have hPeel := hCall; unfold Program.handleUpdateOracle at hPeel
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, s0, hP0, hPeel⟩; rw [hP2] at hP0; cases hP0
  have ⟨hIx18B, hPeel⟩ := bind_require_ok hPeel
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hPeel with ⟨_, _, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk0, hPeel⟩
  have hPeel := bind_loadU8_ok hPeel
  have ⟨hStB, hPeel⟩ := bind_require_ok hPeel
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, _, hPeel⟩
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨curSlot, sCk, hCk, hPeel⟩
  have hSpPre : StackRoom sPre 400 := ⟨by change 400 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  have ⟨hSlotCk, hAccCk, _⟩ := getClockSlot_step curSlot sPre sCk (hSpPre.mono (by omega)) hCk
  have hPeel := bind_loadU64_ok hPeel; have ⟨hSlotGtB, hPeel⟩ := bind_require_ok hPeel
  have hPeel := bind_loadU64_ok hPeel; have hPeel := bind_loadU8_ok hPeel; have hPeel := bind_loadU64_ok hPeel
  have ⟨hPriceB, _⟩ := bind_require_ok hPeel
  have hIx18 : 18 ≤ ix.size := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx18B); rw [UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)] at hGe; exact hGe
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWr0).1
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  obtain ⟨m1, hM1, hmOwn, hmSz, hmMag, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hmSpan.1, hmSpan.2⟩
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = m1 := by unfold Chain.acctOrEmpty; rw [hM1]
  have hAuthEq : (metas[1]'h1).key = acctMktOracleAuth m1 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h0 hnd0 MktOff.oracleAuth.toNat (by rw [hOr0, hmSz]; decide)
    rw [hOr0, UInt64.ofNat_toNat] at hR; unfold acctMktOracleAuth; rw [← hR, ← hAuthRaw]; exact hI1.2.2.2.1.symm
  have hC2M := commitTx_writable_at_slot c metas signers sPost hWrt0 h0 rfl hnd0
  let m2 := readChainAcctFromSlot sPost (metas[0]'h0).key (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty (metas[0]'h0).key).executable
  have hOut4 := handleUpdateOracle_preserves_outside_data4 hSpPre hP2 hmV hCall
  have hP88 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 :=
    ptr_add_nat ABI.accDataOffset 88 (by dsimp only [specs]; have := hI0.2.1; omega) rfl
  have hEq92 : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO specs 0) 92 x → sPost.mem x = sPre.mem x := fun x hx => by
    have hDp4 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 4).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 92 := by
      rw [u64_add_toNat_noWrap (by rw [hP88]; have : (4 : UInt64).toNat = 4 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; dsimp only [specs]; have := hI0.2.1; omega), hP88]; rfl
    exact hOut4 x (by unfold inSpanNat at hx; dsimp only [specs] at hx; have := hI0.1; omega) (by unfold inSpanNat at hx ⊢; rw [hDp4]; omega)
  have hLiveM2 : isLiveMktAcct df.percProgId m2 := by
    have hHdr := readChainAcct_live_pres_of_hdr_agree hB h0 hnd0 hM1 hmSz fun x hLo hHi =>
      hEq92 x ⟨hLo, by rw [hP88] at hHi; omega⟩
    have hM464 : MktOff.size.toNat = 464 := rfl
    have hMag2 : acctMagic m2 = MAGIC_MARKET := by
      unfold acctMagic
      rw [readChainAcctFromSlot_readU32 _ _ _ _ 0 (by rw [hHdr.2.2.1]; decide) (by rw [hHdr.2.2.1]; exact hHdr.2.2.2)]
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
      have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h0 hnd0 (off := 0) (by rw [hOr0, hmSz]; decide)
      rw [hOr0] at hR; change _ = acctMagic m1 at hR
      have hZ : UInt64.ofNat 0 = 0 := rfl
      rw [hZ, u64_add_0] at hR
      dsimp only [sPre, specs] at hR hmV ⊢
      have hMagEq := readU32_eq_of_mem_agree (p := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (s1 := sPost) (s2 := serializeTx c metas signers ix df.percProgId)
        (by have := hmV.2; have : MktOff.size.toNat = 464 := rfl; omega) fun x hx =>
        hEq92 x (by unfold inSpanNat at hx ⊢; dsimp only [specs] at hP88 ⊢; rw [hP88] at hx; omega)
      rw [hMagEq, hR, hmMag]
    exact ⟨hmOwn.symm ▸ hHdr.1, hHdr.2.1, hMag2⟩
  have hIx18 : 18 ≤ ix.size := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx18B)
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)] at hGe
  have hIxB := ixPtr_bounds (progId := df.percProgId) hB
  have hIxHi : STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat :=
    Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hIxB.1
  have hIxNW : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 18 < 2 ^ 64 := by have := hIxB.2; omega
  have hRdPre : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + off) = byteArrayReadU64 m1.data off.toNat := fun off ho =>
    slot_rdU64 hB h0 hnd0 hM1 off (by rw [hmSz]; exact ho)
  have hRdPost : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + off) = byteArrayReadU64 m2.data off.toNat := fun off ho => by
    have hSzPost : (sPost.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
      have hR := readChainAcct_live_pres_of_hdr_agree hB h0 hnd0 hM1 hmSz fun x hLo hHi => hEq92 x ⟨hLo, by rw [hP88] at hHi; omega⟩
      exact hR.2.2.1
    have hM464 : MktOff.size.toNat = 464 := rfl
    have hR := readChainAcctFromSlot_readU64 sPost (metas[0]'h0).key (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty (metas[0]'h0).key).executable
      off.toNat (by rw [hSzPost]; exact ho) (by have := (hmV.off_noWrap (off := off) (w := 8) ho (by decide)).2.1; rw [u64_add_toNat_noWrap (by have := hmV.2; omega)] at this; exact this)
    dsimp only [m2]; rw [UInt64.ofNat_toNat] at hR; exact hR.symm
  have hIx1Eq : (serializeTx c metas signers ix df.percProgId).readU64 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 1) = newPriceIx := by
    simpa [newPriceIx] using serializeTx_ix_readU64 c metas signers ix df.percProgId hB 1 (by omega)
  have hIx9Eq : (serializeTx c metas signers ix df.percProgId).readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 9) = fundSignIx := by
    simpa [fundSignIx] using serializeTx_ix_readU8 c metas signers ix df.percProgId hB 9 (by omega)
  have hIx10Eq : (serializeTx c metas signers ix df.percProgId).readU64 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 10) = fundE6Ix := by
    simpa [fundE6Ix] using serializeTx_ix_readU64 c metas signers ix df.percProgId hB 10 (by omega)
  have hStPre : acctMktStatus m1 = STATUS_ACTIVE := by
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h0 hnd0 (off := MktOff.status.toNat) (by rw [hOr0, hmSz]; decide)
    rw [hOr0] at hR; unfold acctMktStatus; rw [← hR]; exact beq_iff_eq.mp hStB
  have hSlotPre : (acctMktLastOracleSlot m1).toNat < c.slot.toNat := by
    have hR := hRdPre MktOff.lastOracleSlot (by decide)
    have hCkR : sCk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.lastOracleSlot) =
        sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.lastOracleSlot) :=
      hmV.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccCk fun _ h => Or.inl h) fun _ _ h => h
    have hLt := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotGtB)
    rw [hSlotCk, hCkR, hR] at hLt; exact hLt
  have hNpBounds : 0 < newPriceIx.toNat ∧ newPriceIx.toNat ≤ MAX_PRICE.toNat := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPriceB
    have h1u : (1 : UInt64).toNat = 1 := rfl
    have hCk1 : sCk.readU64 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 1) = newPriceIx := by
      rw [← hIx1Eq]
      exact readU64_eq_of_mem_agree (by have := hIxB.2; rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx =>
        hAccCk x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by have := hIxB.2; omega)] at hx; have := hIxB.1; omega)
    rw [hCk1] at hPriceB
    exact ⟨UInt64.lt_iff_toNat_lt.mp hPriceB.1, UInt64.le_iff_toNat_le.mp hPriceB.2⟩
  -- Empty-market fast snap
  have hEmptyRes : (acctMktOiLong m1 = 0 ∧ acctMktOiShort m1 = 0 ∧
      acctMktRawBasisLong m1 = 0 ∧ acctMktRawBasisShort m1 = 0) → fundSignIx = 0 ∧ fundE6Ix = 0 := by
    intro hEmp
    obtain ⟨mE, oE, ixE, pE, hPE, hEmptyFn⟩ := T5.op4_updateOracle_empty_zero_funding (by change 64 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hCall
    rw [hP2] at hPE; cases hPE
    have hFn := hEmptyFn hmSpan.1 hmSpan.2 hIxHi hIxNW ⟨by rw [hRdPre MktOff.oiLong (by decide)]; exact congrArg UInt64.toNat hEmp.1,
      by rw [hRdPre MktOff.oiShort (by decide)]; exact congrArg UInt64.toNat hEmp.2.1,
      by rw [hRdPre MktOff.rawBasisLong (by decide)]; exact congrArg UInt64.toNat hEmp.2.2.1,
      by rw [hRdPre MktOff.rawBasisShort (by decide)]; exact congrArg UInt64.toNat hEmp.2.2.2⟩
    rw [hIx9Eq, hIx10Eq] at hFn; exact hFn
  -- Non-empty market facts from `op4_updateOracle_exact_k_direction_and_funding` + cfg0/nz lemmas
  have hMainNE := fun hNE => hMain hmSpan.1 hmSpan.2 hIxHi hIxNW hNE
  have ⟨hMp2', hSlot2⟩ : acctMktMarkPrice m2 = newPriceIx ∧ acctMktLastOracleSlot m2 = c.slot := by
    by_cases hNE : (0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.oiLong)).toNat ∨
        0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.oiShort)).toNat ∨
        0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.rawBasisLong)).toNat ∨
        0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.rawBasisShort)).toNat)
    · have ⟨hNpEq, hMpPost, hSlPost, _⟩ := hMainNE hNE
      dsimp only [specs] at hRdPost
      rw [hIx1Eq] at hNpEq; rw [← hNpEq, ← hMpPost]
      exact ⟨(hRdPost MktOff.markPrice (by decide)).symm,
        by unfold acctMktLastOracleSlot; rw [← hRdPost MktOff.lastOracleSlot (by decide), hSlPost]; rfl⟩
    · -- Even on empty market, `storeU64 mData MktOff.markPrice np; storeU64 mData MktOff.lastOracleSlot csE` sets both
      dsimp only [specs] at hNE
      have hCallE := hCall; unfold Program.handleUpdateOracle at hCallE
      rw [bind_ok_iff] at hCallE; rcases hCallE with ⟨_, _, hP0E, hCallE⟩; rw [hP2] at hP0E; cases hP0E
      stepReq hCallE; stepPure hCallE (pureM_prog_requireSigner _); stepPure hCallE (pureM_prog_requireWritable _); stepPure hCallE (pureM_prog_checkOwnedMagic _ _ _ _)
      have hCallE := bind_loadU8_ok hCallE; stepReq hCallE; stepPure hCallE (pureM_prog_requireKeyEq _ _ _)
      rw [bind_ok_iff] at hCallE; rcases hCallE with ⟨csE, sCkE, hCkE, hCallE⟩
      have ⟨hSlE, hAccE, hStE⟩ := getClockSlot_step csE sPre sCkE (hSpPre.mono (by omega)) hCkE
      have hSpCkE := hStE.room_after (need := 320) (hSpPre.mono (by omega))
      stepLoad64 hCallE; stepReq hCallE; stepLoad64 hCallE; have hCallE := bind_loadU8_ok hCallE; stepLoad64 hCallE; stepReq hCallE
      stepLoad64 hCallE; stepLoad64 hCallE; stepLoad64 hCallE; stepLoad64 hCallE; stepLoad64 hCallE
      have hZ0 : (0 : UInt64).toNat = 0 := rfl
      have hRdCk : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          sCkE.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + o) =
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + o) := fun o ho =>
        hmV.memEqOutside_readU64 (R := fun _ => False) ho (memEqOutside_weaken hAccE fun _ h => Or.inl h) fun _ _ h => h
      have hEmpB : (sCkE.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.oiLong) == 0 &&
          sCkE.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.oiShort) == 0 &&
          sCkE.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.rawBasisLong) == 0 &&
          sCkE.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.rawBasisShort) == 0) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]
        refine ⟨⟨⟨UInt64.toNat_inj.mp (by rw [hRdCk MktOff.oiLong (by decide), hZ0]; omega),
          UInt64.toNat_inj.mp (by rw [hRdCk MktOff.oiShort (by decide), hZ0]; omega)⟩,
          UInt64.toNat_inj.mp (by rw [hRdCk MktOff.rawBasisLong (by decide), hZ0]; omega)⟩,
          UInt64.toNat_inj.mp (by rw [hRdCk MktOff.rawBasisShort (by decide), hZ0]; omega)⟩
      rw [hEmpB] at hCallE; simp only [↓reduceIte] at hCallE; stepReq hCallE
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
      have hCkNp : sCkE.readU64 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 1) = newPriceIx := by
        rw [← hIx1Eq]
        have hPtr18 : ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 1).toNat + 8 ≤ 2 ^ 64 := by
          have h1u : (1 : UInt64).toNat = 1 := rfl
          rw [u64_add_toNat_noWrap (by have := hIxB.2; omega)]; have := hIxB.2; omega
        exact readU64_eq_of_mem_agree hPtr18 fun x hx => by
          unfold inSpanNat at hx
          have h1u : (1 : UInt64).toNat = 1 := rfl
          have hAdd1 : ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 1).toNat =
              (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 1 :=
            u64_add_toNat_noWrap (by have := hIxB.2; omega)
          exact hAccE x (by rw [hAdd1] at hx; have := hIxB.1; omega)
      have hCkFs : sCkE.readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 9) = fundSignIx := by
        rw [← hIx9Eq]
        have hAdd9 : ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 9).toNat =
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 9 := by
          have h9u : (9 : UInt64).toNat = 9 := rfl
          exact u64_add_toNat_noWrap (by have := hIxB.2; omega)
        exact hAccE _ (fun hLt => by dsimp only at hLt; rw [hAdd9] at hLt; have := hIxB.1; omega)
      have hCkFe : sCkE.readU64 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 10) = fundE6Ix := by
        rw [← hIx10Eq]
        have hPtr10 : ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 10).toNat + 8 ≤ 2 ^ 64 := by
          have h10u : (10 : UInt64).toNat = 10 := rfl
          rw [u64_add_toNat_noWrap (by have := hIxB.2; omega)]; have := hIxB.2; omega
        exact readU64_eq_of_mem_agree hPtr10 fun x hx => by
          unfold inSpanNat at hx
          have h10u : (10 : UInt64).toNat = 10 := rfl
          have hAdd10 : ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 10).toNat =
              (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 10 :=
            u64_add_toNat_noWrap (by have := hIxB.2; omega)
          exact hAccE x (fun hLt => by rw [hAdd10] at hx; have := hIxB.1; omega)
      rw [hCkNp, hCkFs, hCkFe] at hCallE
      have hMpS1 : sPost.readU64 (mData + MktOff.markPrice) = newPriceIx ∧ sPost.readU64 (mData + MktOff.lastOracleSlot) = csE := by
        have hFinish3 : ∀ (s3E : SvmState),
            (do storeU64 mData MktOff.markPrice newPriceIx; storeU64 mData MktOff.lastOracleSlot csE) s3E = .ok () sPost →
            sPost.readU64 (mData + MktOff.markPrice) = newPriceIx ∧ sPost.readU64 (mData + MktOff.lastOracleSlot) = csE := fun s3E h3 => by
          stepStore64 h3; rw [storeU64_ok_iff] at h3; subst sPost
          have hNW_MP := (hmV.off_noWrap (off := MktOff.markPrice) (w := 8) (by decide) (by decide)).2.1
          have hDisjMS : ∀ x, inSpan (mData + MktOff.markPrice) 8 x → ¬ inSpan (mData + MktOff.lastOracleSlot) 8 x :=
            fun x hx => spanValid_field_disj hmV (by decide) (by decide) (by decide) hx
          exact ⟨by rw [readU64_eq_of_mem_agree hNW_MP (fun x hx => mem_writeU64_outside_span _ _ x _
                (hmV.off_noWrap (off := MktOff.lastOracleSlot) (w := 8) (by decide) (by decide)).2.1 (hDisjMS x hx)),
              SvmState.readU64_writeU64_same], SvmState.readU64_writeU64_same _ _ _⟩
        have hFinish2 : ∀ (s2E : SvmState),
            (do if fundE6Ix > 0 then Program.applySidePay mData (fundSignIx != 0) fundE6Ix
                storeU64 mData MktOff.markPrice newPriceIx
                storeU64 mData MktOff.lastOracleSlot csE) s2E = .ok () sPost →
            sPost.readU64 (mData + MktOff.markPrice) = newPriceIx ∧ sPost.readU64 (mData + MktOff.lastOracleSlot) = csE := fun s2E h2 => by
          by_cases hfe : fundE6Ix > 0
          · simp only [hfe, ↓reduceIte] at h2; rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s3E, _, h3⟩
            exact hFinish3 s3E h3
          · simp only [hfe, ↓reduceIte] at h2; exact hFinish3 s2E h2
        have hFinish1 : ∀ (s1E : SvmState), StackRoom s1E 120 →
            (do if newPriceIx > sCkE.readU64 (mData + MktOff.markPrice) then
                  Program.applySidePay mData true (if newPriceIx ≥ sCkE.readU64 (mData + MktOff.markPrice) then newPriceIx - sCkE.readU64 (mData + MktOff.markPrice) else sCkE.readU64 (mData + MktOff.markPrice) - newPriceIx)
                else if sCkE.readU64 (mData + MktOff.markPrice) > newPriceIx then
                  Program.applySidePay mData false (if newPriceIx ≥ sCkE.readU64 (mData + MktOff.markPrice) then newPriceIx - sCkE.readU64 (mData + MktOff.markPrice) else sCkE.readU64 (mData + MktOff.markPrice) - newPriceIx)
                if fundE6Ix > 0 then Program.applySidePay mData (fundSignIx != 0) fundE6Ix
                storeU64 mData MktOff.markPrice newPriceIx
                storeU64 mData MktOff.lastOracleSlot csE) s1E = .ok () sPost →
            sPost.readU64 (mData + MktOff.markPrice) = newPriceIx ∧ sPost.readU64 (mData + MktOff.lastOracleSlot) = csE := fun s1E hSp1E h1 => by
          by_cases hup : newPriceIx > sCkE.readU64 (mData + MktOff.markPrice)
          · simp only [hup, ↓reduceIte] at h1; rw [bind_ok_iff] at h1; rcases h1 with ⟨_, s2E, hP, h2⟩
            exact hFinish2 s2E h2
          · simp only [hup, ↓reduceIte] at h1
            by_cases hdn : sCkE.readU64 (mData + MktOff.markPrice) > newPriceIx
            · simp only [hdn, ↓reduceIte] at h1; rw [bind_ok_iff] at h1; rcases h1 with ⟨_, s2E, hP, h2⟩
              exact hFinish2 s2E h2
            · simp only [hdn, ↓reduceIte] at h1; exact hFinish2 s1E h1
        by_cases hgt : (if sCkE.readU64 (mData + MktOff.oiLong) > sCkE.readU64 (mData + MktOff.oiShort)
            then sCkE.readU64 (mData + MktOff.oiLong) else sCkE.readU64 (mData + MktOff.oiShort)) > 0
        · have hgtB : ((if sCkE.readU64 (mData + MktOff.oiLong) > sCkE.readU64 (mData + MktOff.oiShort)
              then sCkE.readU64 (mData + MktOff.oiLong) else sCkE.readU64 (mData + MktOff.oiShort)) > 0) := hgt
          rw [ite_eq_left_of_eq_true _ _ (eq_true hgtB)] at hCallE
          rw [bind_ok_iff] at hCallE; rcases hCallE with ⟨_, s1E, hC, hCallE⟩
          stepReq hCallE
          have ⟨_, _, _, _, _, hS, _, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ _ _ _ _ (hSpCkE.mono (by omega)) hC
          exact hFinish1 s1E (hS.room_after (need := 120) (hSpCkE.mono (by omega))) hCallE
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at hCallE
          exact hFinish1 sCkE (hSpCkE.mono (by omega)) hCallE
      dsimp only [specs] at hRdPost
      unfold acctMktMarkPrice acctMktLastOracleSlot
      rw [← hRdPost MktOff.markPrice (by decide), ← hRdPost MktOff.lastOracleSlot (by decide)]
      exact ⟨hMpS1.1, by rw [hMpS1.2, hSlE]; rfl⟩
  refine ⟨hLen2, hIx18, fun _ _ => ⟨m1, m2, hM1, hC2M, ⟨hmOwn, hmSz, hmMag⟩, hLiveM2,
    (hI1.2.2.2.2.2.2.2.1.mp hSigByte), hAuthEq, hNpBounds.1, hNpBounds.2, hStPre, hSlotPre, hMp2', hSlot2, hEmptyRes, fun hNE => ?_⟩⟩
  have hNE' : 0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.oiLong)).toNat ∨
      0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.oiShort)).toNat ∨
      0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.rawBasisLong)).toNat ∨
      0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.rawBasisShort)).toNat := by
    rw [hRdPre MktOff.oiLong (by decide), hRdPre MktOff.oiShort (by decide), hRdPre MktOff.rawBasisLong (by decide), hRdPre MktOff.rawBasisShort (by decide)]
    exact hNE
  have hM := hMainNE hNE'
  dsimp only at hM
  rcases hM with ⟨hNpEq, _, _, hComb, hEqL, hEqS, hEqLInt, hEqSInt, hUp, hDn, hFun, hCfgNz, hCfg0⟩
  have hCfg0Res : acctMktFundingCfg m1 = 0 → fundSignIx = 0 ∧ fundE6Ix = 0 ∧
      natAbsDiff newPriceIx.toNat (acctMktMarkPrice m1).toNat ≤
        mulDivNat (acctMktMarkPrice m1).toNat
          (if c.slot == acctMktLastOracleSlot m1 + 1 && acctMktMaxMoveBps m1 > 1
           then acctMktMaxMoveBps m1 >>> 1 else acctMktMaxMoveBps m1).toNat BPS_DEN.toNat := by
    intro hC0
    obtain ⟨mC0, oC0, ixC0, pC0, hPC0, hFn0⟩ :=
      T5.op4_updateOracle_nonempty_cfg0_zero_funding (by change 64 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hCall
    have hC0S : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.fundingCfg) = 0 := by
      rw [hRdPre MktOff.fundingCfg (by decide)]; exact hC0
    have hZ0 := hCfg0 hC0S
    dsimp only [sPre, specs] at hZ0 hComb hNpEq hC0S
    try rw [hIx1Eq] at hNpEq
    try rw [hIx10Eq] at hZ0
    rw [hRdPre MktOff.markPrice (by decide), hRdPre MktOff.lastOracleSlot (by decide), hRdPre MktOff.maxMoveBps (by decide)] at hZ0
    try rw [hRdPre MktOff.markPrice (by decide)] at hComb
    try rw [hRdPre MktOff.lastOracleSlot (by decide)] at hComb
    try rw [hRdPre MktOff.maxMoveBps (by decide)] at hComb
    try rw [hRdPre MktOff.markPrice (by decide)] at hNpEq
    rw [hP2] at hPC0; cases hPC0
    have hF0 := hFn0 hmSpan.1 hmSpan.2 hIxHi hIxNW hNE' hC0S
    rw [hIx9Eq, hIx10Eq] at hF0
    exact ⟨hF0.1, hF0.2.1, by change _ ≤ _; unfold mulDivNat; rw [← hNpEq]; exact hZ0.2.2.2.1⟩
  have hEffEq : effFundSign = fundSignIx ∧ effFundE6 = fundE6Ix := by
    by_cases hC0 : acctMktFundingCfg m1 = 0
    · have hS0 : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.fundingCfg) = 0 := by
        rw [hRdPre MktOff.fundingCfg (by decide)]; exact hC0
      have ⟨_, hEfs0, hEfe0, _⟩ := hCfg0 hS0
      have hF0 := hCfg0Res hC0
      rw [hEfs0, hEfe0, hF0.1, hF0.2.1]; exact ⟨rfl, rfl⟩
    · have hSNz : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.fundingCfg) ≠ 0 := by
        rw [hRdPre MktOff.fundingCfg (by decide)]; exact hC0
      have ⟨hFs, hFe, _⟩ := hCfgNz hSNz
      rw [hFs, hFe, hIx9Eq, hIx10Eq]; exact ⟨rfl, rfl⟩
  dsimp only [sPre, specs] at hNpEq hComb hEqL hEqS hUp hDn hFun hRdPre hRdPost
  rw [hIx1Eq] at hNpEq; rw [hNpEq] at hComb hEqL hEqS hUp hDn hFun
  rw [hEffEq.1] at hEqL hEqS hFun
  rw [hEffEq.2] at hComb hEqL hEqS hUp hDn hFun
  try rw [hRdPre MktOff.lastOracleSlot (by decide)] at hComb
  try rw [hRdPre MktOff.maxMoveBps (by decide)] at hComb
  try rw [hRdPre MktOff.markPrice (by decide)] at hComb hEqL hEqS hUp hDn hFun
  try rw [hRdPre MktOff.oiLong (by decide)] at hEqL hDn hFun
  try rw [hRdPre MktOff.oiShort (by decide)] at hEqS hUp hFun
  try rw [hRdPre MktOff.rawBasisLong (by decide)] at hEqL hDn hFun
  try rw [hRdPre MktOff.rawBasisShort (by decide)] at hEqS hUp hFun
  try rw [hRdPre MktOff.adlLong (by decide)] at hEqL hUp hFun
  try rw [hRdPre MktOff.adlShort (by decide)] at hEqS hDn hFun
  try rw [hRdPre MktOff.kLong (by decide)] at hEqL hUp hDn hFun
  try rw [hRdPre MktOff.kShort (by decide)] at hEqS hUp hDn hFun
  try rw [hRdPost MktOff.kLong (by decide)] at hEqL hUp hDn hFun
  try rw [hRdPost MktOff.kShort (by decide)] at hEqS hUp hDn hFun
  refine ⟨hComb, hEqL, hEqS, hUp, hDn, hFun, hCfg0Res, fun hCNz => ?_⟩
  obtain ⟨mNz, oNz, ixNz, pNz, hPNz, hNzFn⟩ :=
    T5.op4_updateOracle_nonempty_cfg_nz_budget (by change 64 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hCall
  rw [hP2] at hPNz; cases hPNz
  have hSNz : (serializeTx c metas signers ix df.percProgId).readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.fundingCfg) ≠ 0 := by
    rw [hRdPre MktOff.fundingCfg (by decide)]; exact hCNz
  have hNz := hNzFn hmSpan.1 hmSpan.2 hIxHi hIxNW hNE' hSNz
  have hMpPost : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.markPrice) = newPriceIx := by
    rw [hRdPost MktOff.markPrice (by decide)]; exact hMp2'
  rw [hRdPre MktOff.markPrice (by decide), hRdPre MktOff.lastOracleSlot (by decide),
      hRdPre MktOff.maxMoveBps (by decide), hRdPre MktOff.fundingCfg (by decide)] at hNz
  refine ⟨by rw [← hIx9Eq]; exact hNz.1, ?_, ?_⟩
  · have := hNz.2.1; dsimp only at this
    rw [hMpPost, hIx10Eq] at this
    have hSlotEq : (serializeTx c metas signers ix df.percProgId).slot = c.slot := rfl
    rw [hSlotEq] at this
    unfold acctMktMarkPrice acctMktLastOracleSlot acctMktMaxMoveBps
    unfold mulDivNat at ⊢
    simp only [T5.natAbsDiff, natAbsDiff] at this ⊢
    omega
  · have := hNz.2.2.2; dsimp only at this
    rw [hIx10Eq] at this
    exact this


/-! ## Section 6: Rule 7 — `Op 2 CreateMarket` Margin Rules + 5-Move Keeper Window -/

private theorem writesWithin_mkt_sub (mData : Ptr) (hm : MktPtrValid mData)
    {off w : UInt64} {lo : Nat} (hLo : lo ≤ off.toNat) (hHi : off.toNat + w.toNat ≤ MktOff.size.toNat)
    {x : UInt64} (hx : inSpan (mData + off) w x) : inSpanNat (mData + UInt64.ofNat lo) (MktOff.size.toNat - lo) x := by
  have hSz : MktOff.size.toNat = 464 := rfl
  have hL : (mData + UInt64.ofNat lo).toNat = mData.toNat + lo := u64_add_ofNat_toNat_noWrap (by have := hm.2; omega)
  have hO : (mData + off).toNat = mData.toNat + off.toNat := u64_add_toNat_noWrap (by have := hm.2; omega)
  unfold inSpan at hx; unfold inSpanNat; rw [hL]; rw [hO] at hx; omega

/-- **Proof A, Rule 7 Part 1 (`proofA_op2_createMarket_exports_margin_rules`)**:
    Directly on compiled Phase 1 `Program.handleCreateMarket` (`parseStrict4`, Cut 8 no creator signer,
    1-arg `checkFundingCfg`, no `log64`) + `cPost := commitTx c metas signers sPost`:
    enforces all margin/fee inequalities on `ix` bytes AND exports `KeeperTraceAlgebra.ChainMktCreationRules`
    directly on `cPost.accts (metas[1]).key` (`k5MoveBps + liqAtP5 ≤ mmBps`, `5 * maxMoveBps + liqFeeBps ≤ mmBps`,
    `mmBps + maxMoveBps ≤ imBps`, `maxMoveBps ≤ 1500`, `tradeFeeBps ≤ 1000`, and `T7T8.issue20_openSpreadCapBps_bounds`). -/
theorem proofA_op2_createMarket_exports_margin_rules
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let cPost := commitTx c metas signers sPost
    let imBps := (byteArrayReadU64 ix 9).toNat
    let mmBps := (byteArrayReadU64 ix 17).toNat
    let liqFeeBps := (byteArrayReadU64 ix 25).toNat
    let tradeFeeBps := (byteArrayReadU64 ix 33).toNat
    let maxMoveBps := (byteArrayReadU64 ix 41).toNat
    let k5MoveBps := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
    let liqAtP5 := liqFeeBps + (liqFeeBps * k5MoveBps + 9999) / 10000
    4 ≤ metas.length ∧ 81 ≤ ix.size ∧
    0 < mmBps ∧ mmBps < imBps ∧ imBps ≤ BPS_DEN.toNat ∧
    liqFeeBps ≤ mmBps ∧ maxMoveBps ≤ 1500 ∧ tradeFeeBps ≤ 1000 ∧
    k5MoveBps + liqAtP5 ≤ mmBps ∧ 5 * maxMoveBps + liqFeeBps ≤ mmBps ∧ mmBps + maxMoveBps ≤ imBps ∧
    (let cap := imBps - mmBps; maxMoveBps ≤ cap ∧ mmBps + cap ≤ imBps) ∧
    ∀ (h1 : 1 < metas.length),
      ∃ (m2 : ChainAcct),
        cPost.accts (metas[1]'h1).key = some m2 ∧
      KeeperTraceAlgebra.ChainMktCreationRules df cPost (metas[1]'h1).key ∧
      (acctMktImBps m2).toNat = imBps ∧ (acctMktMmBps m2).toNat = mmBps ∧
      (acctMktLiqFeeBps m2).toNat = liqFeeBps ∧ (acctMktTradeFeeBps m2).toNat = tradeFeeBps ∧
      (acctMktMaxMoveBps m2).toNat = maxMoveBps := by
  intro cPost imBpsN mmBpsN liqFeeBpsN tradeFeeBpsN maxMoveBpsN k5MoveBpsN liqAtP5N
  let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  have hPeel := hCall; unfold Program.handleCreateMarket at hPeel
  rcases bind_pureM_ok (PureM.parseStrict4 _ _) hPeel with ⟨⟨dex, mkt, mint, oracleAuth, ixS, progId⟩, hP4, hPeel⟩
  rcases hv.parseStrict4_ok hP4 with ⟨_, hLen4, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3⟩
  rw [txAccSpecs_length] at hLen4
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have ⟨hIx81B, hPeel⟩ := bind_require_ok hPeel
  have hIx81 : 81 ≤ ix.size := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx81B)
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)] at hGe
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, _, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk0, hPeel⟩
  have hFreshPure : PureM (Program.checkFreshAccount (accPtr ACC_MEM_LO specs 1)
      (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) MktOff.size) := by
    unfold Program.checkFreshAccount
    exact PureM.bind (pureM_prog_requireWritable _) fun _ => PureM.bind (pureM_prog_requireKeyEq _ _ _) fun _ =>
      PureM.bind (PureM.dataLen _) fun _ => PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU32 _ _) fun _ => PureM.require _ _
  rcases bind_pureM_ok hFreshPure hPeel with ⟨_, hFr1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, _, hPeel⟩
  obtain ⟨dAcct1, hd1, _, hdSz, _, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  -- Unpack `checkFreshAccount` on slot 1 (`mkt`)
  have hFrUnpack := hFr1
  unfold Program.checkFreshAccount at hFrUnpack
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hFrUnpack with ⟨_, hWr1, hFrUnpack⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hFrUnpack with ⟨_, hOwn1, hFrUnpack⟩
  rcases bind_pureM_ok (PureM.dataLen _) hFrUnpack with ⟨dl1, hDl1, hFrUnpack⟩
  have ⟨hDlEqB, hFrUnpack⟩ := bind_require_ok hFrUnpack
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hWr1).1
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hOwn1Eq : (c.acctOrEmpty (metas[1]'h1).key).owner = df.percProgId := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sPre sPre).mp hOwn1).1
    have hPid := serializeTx_progId_eq c metas signers ix df.percProgId hB
    rw [← hI1.2.2.2.2.1, hEq, hPid]
  have hSz1Eq : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by
    have hDlPre : dl1 = sPre.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset) := by
      unfold AccountView.dataLen at hDl1; exact (do_readU64_ok hDl1).1
    have hDlSz := hI1.2.2.2.2.2.2.1
    rw [beq_iff_eq.mp hDlEqB] at hDlPre; rw [← hDlPre] at hDlSz
    have hB1 := hB.2.1 (metas[1]'h1) (List.getElem_mem h1)
    have h10343 : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    have := congrArg UInt64.toNat hDlSz
    rw [UInt64.toNat_ofNat_of_lt' (by omega)] at this; exact this.symm
  have hM1Span : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat ∧
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + MktOff.size.toNat < 2 ^ 64 := by
    have hLoStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hM464 : MktOff.size.toNat = 464 := rfl
    have hI1B := hI1.2.1; have hI1Lo := hI1.1
    have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 :=
      ptr_add_nat ABI.accDataOffset 88 (by rw [hSz1Eq] at hI1B; omega) h88
    dsimp only [specs]; rw [hDP]; rw [hSz1Eq] at hI1B; exact ⟨by omega, by omega⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := hM1Span
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hdSpan.1, hdSpan.2⟩
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dAcct1 := by unfold Chain.acctOrEmpty; rw [hd1]
  have hDM := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hSz1Eq]; exact Nat.le_refl _)
  -- Peel `loadU64` ix bytes
  stepLoad64 hPeel; stepLoad64 hPeel; stepLoad64 hPeel; stepLoad64 hPeel; stepLoad64 hPeel
  stepLoad64 hPeel; stepLoad64 hPeel; stepLoad64 hPeel; stepLoad64 hPeel
  have hFcPure : PureM (if UInt64.ofNat ix.size ≥ 121 then loadU64 (afterAccsPtr ACC_MEM_LO specs + 8) 113 else pure (0 : UInt64)) := by
    split; exact PureM.loadU64 _ _; exact PureM.pure _
  have hMfPure : PureM (if UInt64.ofNat ix.size ≥ 123 then loadU16 (afterAccsPtr ACC_MEM_LO specs + 8) 121 else pure (0 : UInt16)) := by
    split; exact PureM.loadU16 _ _; exact PureM.pure _
  rcases do_if_val_jp_ok hPeel with ⟨fCfgVal, sFc, hFc, hPeel⟩; have := hFcPure _ _ _ hFc; subst sFc
  have hFcEq : fCfgVal = if UInt64.ofNat ix.size ≥ 121 then sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 113) else 0 := by
    by_cases h121 : UInt64.ofNat ix.size ≥ 121
    · simp only [h121, ↓reduceIte, loadU64_ok_iff] at hFc ⊢; exact hFc.1
    · simp only [h121, ↓reduceIte, pure_ok_iff] at hFc ⊢; exact hFc.1
  subst fCfgVal
  rcases do_if_val_jp_ok hPeel with ⟨_, sMf, hMf, hPeel⟩; have := hMfPure _ _ _ hMf; subst sMf
  stepReq hPeel; stepReq hPeel
  have hPzPure : PureM (Program.pubkeyIsZero ((afterAccsPtr ACC_MEM_LO specs + 8) + 81)) := by
    unfold Program.pubkeyIsZero
    exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
      PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.pure _
  have hPeel := do_if_req_pure_req_jp_ok (PureM.require _ _) hPzPure (fun _ => PureM.require _ _) hPeel
  stepReq hPeel; stepReq hPeel
  have ⟨hMmImB, hPeel⟩ := bind_require_ok hPeel
  have ⟨hLiqMmB, hPeel⟩ := bind_require_ok hPeel
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hPeel with ⟨sumK5, hSumK5, hPeel⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hPeel with ⟨sumMm, hSumMm, hPeel⟩
  have ⟨hRuleB, hPeel⟩ := bind_require_ok hPeel
  have ⟨hTfMaxB, hPeel⟩ := bind_require_ok hPeel
  -- Check rules arithmetic on `sPre.readU64 (ixPtr + ...)` = `byteArrayReadU64 ix ...`
  have hImEq : sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 9) = byteArrayReadU64 ix 9 :=
    serializeTx_ix_readU64 c metas signers ix df.percProgId hB 9 (by omega)
  have hMmEq : sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 17) = byteArrayReadU64 ix 17 :=
    serializeTx_ix_readU64 c metas signers ix df.percProgId hB 17 (by omega)
  have hLiqEq : sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 25) = byteArrayReadU64 ix 25 :=
    serializeTx_ix_readU64 c metas signers ix df.percProgId hB 25 (by omega)
  have hTfEq : sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 33) = byteArrayReadU64 ix 33 :=
    serializeTx_ix_readU64 c metas signers ix df.percProgId hB 33 (by omega)
  have hMvEq : sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 41) = byteArrayReadU64 ix 41 :=
    serializeTx_ix_readU64 c metas signers ix df.percProgId hB 41 (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hMmImB hLiqMmB hRuleB hTfMaxB
  rw [hImEq, hMmEq] at hMmImB
  rw [hLiqEq, hMmEq, hMvEq] at hLiqMmB
  rw [hTfEq] at hTfMaxB
  have hMmPos : 0 < mmBpsN := UInt64.lt_iff_toNat_lt.mp hMmImB.1.1
  have hMmLtIm : mmBpsN < imBpsN := UInt64.lt_iff_toNat_lt.mp hMmImB.1.2
  have hImLe : imBpsN ≤ BPS_DEN.toNat := UInt64.le_iff_toNat_le.mp hMmImB.2
  have hLiqLe : liqFeeBpsN ≤ mmBpsN := UInt64.le_iff_toNat_le.mp hLiqMmB.1
  have hMaxM : maxMoveBpsN ≤ 1500 := UInt64.le_iff_toNat_le.mp hLiqMmB.2
  have hTfLe : tradeFeeBpsN ≤ 1000 := UInt64.le_iff_toNat_le.mp hTfMaxB.1.1
  let mU := byteArrayReadU64 ix 41; let fU := byteArrayReadU64 ix 25
  have hMaxM' : mU.toNat ≤ 1500 := hMaxM; have hLiqLe' : fU.toNat ≤ mmBpsN := hLiqLe
  have hK5Eq : (5 * mU + (mU * mU * 12 + 9999) / 10000).toNat = k5MoveBpsN := by
    have hM2 := Nat.mul_le_mul hMaxM' hMaxM'
    have h5n : (5 : UInt64).toNat = 5 := rfl; have h12n : (12 : UInt64).toNat = 12 := rfl
    have h9n : (9999 : UInt64).toNat = 9999 := rfl; have h10kn : (10000 : UInt64).toNat = 10000 := rfl
    have h5m : (5 * mU).toNat = 5 * mU.toNat := by rw [UInt64.toNat_mul, h5n, Nat.mod_eq_of_lt (by omega)]
    have hmm : (mU * mU).toNat = mU.toNat * mU.toNat := by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hmm12 : (mU * mU * 12).toNat = mU.toNat * mU.toNat * 12 := by rw [UInt64.toNat_mul, hmm, h12n, Nat.mod_eq_of_lt (by omega)]
    have hNum : (mU * mU * 12 + 9999).toNat = mU.toNat * mU.toNat * 12 + 9999 := by rw [u64_add_toNat_noWrap (by rw [hmm12, h9n]; omega), hmm12, h9n]
    have hDiv : ((mU * mU * 12 + 9999) / 10000).toNat = (mU.toNat * mU.toNat * 12 + 9999) / 10000 := by rw [UInt64.toNat_div, hNum, h10kn]
    rw [u64_add_toNat_noWrap (by rw [h5m, hDiv]; omega), h5m, hDiv]
  have hK5Le : (5 * mU + (mU * mU * 12 + 9999) / 10000).toNat ≤ 10200 := by
    rw [hK5Eq]; change 5 * mU.toNat + (mU.toNat * mU.toNat * 12 + 9999) / 10000 ≤ 10200
    have hM2_12 : mU.toNat * mU.toNat * 12 ≤ 27000000 :=
      Nat.le_trans (Nat.mul_le_mul_right 12 (Nat.mul_le_mul hMaxM' hMaxM')) (by decide)
    have hDivLe : (mU.toNat * mU.toNat * 12 + 9999) / 10000 ≤ 2700 := by
      apply Nat.le_of_lt_succ
      apply Nat.div_lt_of_lt_mul
      have : 10000 * 2701 = 27010000 := rfl
      omega
    omega
  have hLiq5Eq : (fU + (fU * (5 * mU + (mU * mU * 12 + 9999) / 10000) + 9999) / 10000).toNat = liqAtP5N := by
    have h9n : (9999 : UInt64).toNat = 9999 := rfl; have h10kn : (10000 : UInt64).toNat = 10000 := rfl
    have hBps : BPS_DEN.toNat = 10000 := rfl
    have hF10k : fU.toNat ≤ 10000 := Nat.le_trans hLiqLe' (by omega)
    have hProd : fU.toNat * k5MoveBpsN ≤ 10000 * 10200 := Nat.mul_le_mul hF10k (by rwa [← hK5Eq])
    have hMul : (fU * (5 * mU + (mU * mU * 12 + 9999) / 10000)).toNat = fU.toNat * k5MoveBpsN := by
      rw [UInt64.toNat_mul, hK5Eq, Nat.mod_eq_of_lt (by omega)]
    have hNum : (fU * (5 * mU + (mU * mU * 12 + 9999) / 10000) + 9999).toNat = fU.toNat * k5MoveBpsN + 9999 := by
      rw [u64_add_toNat_noWrap (by rw [hMul, h9n]; omega), hMul, h9n]
    have hDiv : ((fU * (5 * mU + (mU * mU * 12 + 9999) / 10000) + 9999) / 10000).toNat = (fU.toNat * k5MoveBpsN + 9999) / 10000 := by
      rw [UInt64.toNat_div, hNum, h10kn]
    have hDivLe : (fU.toNat * k5MoveBpsN + 9999) / 10000 ≤ (10000 * 10200 + 9999) / 10000 :=
      Nat.div_le_div_right (by omega)
    rw [u64_add_toNat_noWrap (by rw [hDiv]; omega), hDiv]
  have hK5SumLe : k5MoveBpsN + liqAtP5N ≤ mmBpsN := by
    have hLe := UInt64.le_iff_toNat_le.mp hRuleB.1; rw [((checkedAdd64_ok_iff ..).mp hSumK5).2.2.1, hMvEq, hLiqEq] at hLe
    rw [hMmEq] at hLe; change (5 * mU + (mU * mU * 12 + 9999) / 10000).toNat + _ ≤ _ at hLe
    rwa [hK5Eq, hLiq5Eq] at hLe
  have hImGap : mmBpsN + maxMoveBpsN ≤ imBpsN := by
    have hLe := UInt64.le_iff_toNat_le.mp hRuleB.2; rw [((checkedAdd64_ok_iff ..).mp hSumMm).2.2.1, hMmEq, hMvEq, hImEq] at hLe; exact hLe
  have h5Sum : 5 * maxMoveBpsN + liqFeeBpsN ≤ mmBpsN := by dsimp only [k5MoveBpsN, liqAtP5N] at hK5SumLe; omega
  -- Peel `checkFundingCfg`, `mulDiv64Ceil`, `nextMarketId` update, `zeroWordsLoop`, and `mkt` stores!
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sCfc, hChkF, hPeel⟩
  have ⟨hsCfc, _⟩ := kernel_checkFundingCfg_spec _ sPre sCfc hChkF; subst sCfc
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨initNot, sNot, hNot, hPeel⟩
  have hSpPre : StackRoom sPre 4096 := ⟨by change 4096 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  have ⟨_, _, _, _, _, hStNot, hAccNot, _, _⟩ :=
    MathSpecs.mulDiv64Ceil_full_spec _ _ POS_SCALE initNot sPre sNot (hSpPre.mono (by omega)) hNot
  have hSpNot := hStNot.room_after (need := 100) (hSpPre.mono (by omega))
  stepReq hPeel
  stepLoad64 hPeel
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hPeel with ⟨nxtMid, _, hPeel⟩
  stepStore64 hPeel
  let sAfterDex := sNot.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextMarketId) nxtMid
  -- Remaining program (`zeroWordsLoop` + stores) writes strictly inside `mData + [0, MktOff.size)`!
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  have hNW_M : ∀ off w : UInt64, off.toNat + w.toNat ≤ MktOff.size.toNat → (mData + off).toNat + w.toNat ≤ 2 ^ 64 := fun off w ho => by
    dsimp only [mData]
    have hO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + off).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + off.toNat :=
      u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) ho) _) hmV.2)
    rw [hO, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left ho _) (Nat.le_of_lt hmV.2)
  have hMSub : ∀ (off w : UInt64), off.toNat + w.toNat ≤ MktOff.size.toNat →
      ∀ x, inSpan (mData + off) w x → inSpanNat mData MktOff.size.toNat x := fun off w ho x hx =>
    hmV.inSpan_sub ho hx
  have hMSub168 : ∀ (off w : UInt64), 168 ≤ off.toNat → off.toNat + w.toNat ≤ MktOff.size.toNat →
      ∀ x, inSpan (mData + off) w x → inSpanNat (mData + 168) (MktOff.size.toNat - 168) x := fun off w hlo hhi x hx =>
    writesWithin_mkt_sub mData hmV hlo hhi hx
  have hMSub4 : ∀ (off w : UInt64), 4 ≤ off.toNat → off.toNat + w.toNat ≤ MktOff.size.toNat →
      ∀ x, inSpan (mData + off) w x → inSpanNat (mData + 4) (MktOff.size.toNat - 4) x := fun off w hlo hhi x hx =>
    writesWithin_mkt_sub mData hmV hlo hhi hx
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sZ, hZ, hPeel⟩
  have hZW := zeroWordsLoop_writesWithin mData 0 (MktOff.size >>> 3)
    (by dsimp only [mData]; rw [u64_add_0, show (MktOff.size >>> 3).toNat = 58 by decide]; exact Nat.le_of_lt hmV.2)
    (by decide) sAfterDex () sZ hZ
  have hAccAfterDex : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat mData MktOff.size.toNat x → sZ.mem x = sAfterDex.mem x := fun x _ hNotM =>
    hZW x fun hin => hNotM (by
      dsimp only [mData] at *
      unfold inSpanNat at hin ⊢; rw [u64_add_0] at hin
      have h58 : (MktOff.size >>> 3).toNat = 58 := by decide
      have h464 : MktOff.size.toNat = 464 := rfl; have := hmV.2; omega)
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sMag, hMagSt, hPeel⟩
  rw [storeU32_ok_iff] at hMagSt; subst sMag
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sSt, hSt, hPeel⟩; rw [storeU8_ok_iff] at hSt
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sMf2, hMf2, hPeel⟩; rw [storeU16_ok_iff] at hMf2
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sMid, hMid, hPeel⟩; rw [storeU64_ok_iff] at hMid
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sPk1, hPk1, hPeel⟩
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sPk2, hPk2, hPeel⟩
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sMp, hMp, hPeel⟩; rw [storeU64_ok_iff] at hMp
  rcases (bind_ok_iff ..).mp hPeel with ⟨cs2, sCk2, hCk2, hPeel⟩
  have hSpZ : StackRoom sZ 80 := by
    have hSpEqZ := zeroWordsLoop_stackSp mData 0 (MktOff.size >>> 3) sAfterDex sZ hZ
    unfold StackRoom at hSpNot ⊢; rw [hSpEqZ, writeU64_stackSp]
    exact ⟨Nat.le_trans (by decide) hSpNot.1, hSpNot.2⟩
  have hSpMp : StackRoom sMp 80 := by
    have hW1 : sPk1.stackSp = sMid.stackSp := pubkeyCopy_stackSp hPk1
    have hW2 : sPk2.stackSp = sPk1.stackSp := pubkeyCopy_stackSp hPk2
    unfold StackRoom at hSpZ ⊢
    rw [hMp]; simp only [writeU64_stackSp]
    rw [hW2, hW1, hMid, writeU64_stackSp, hMf2, writeU16_stackSp, hSt, writeU8_stackSp]; exact hSpZ
  have ⟨_, hAccCk2, _⟩ := getClockSlot_step cs2 sMp sCk2 (hSpMp.mono (by omega)) hCk2
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sLs, hLs, hPeel⟩; rw [storeU64_ok_iff] at hLs
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sMs, hMs, hPeel⟩; rw [storeU64_ok_iff] at hMs
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sIm, hIm, hPeel⟩; rw [storeU64_ok_iff] at hIm
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sMm, hMm, hPeel⟩; rw [storeU64_ok_iff] at hMm
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sLf, hLf, hPeel⟩; rw [storeU64_ok_iff] at hLf
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sTf, hTf, hPeel⟩; rw [storeU64_ok_iff] at hTf
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sMv, hMv, hPeel⟩; rw [storeU64_ok_iff] at hMv
  have hMktSz : MktOff.size.toNat = 464 := rfl
  have hmV2 : mData.toNat + 464 < 2 ^ 64 := hmV.2
  have hPeelOutside : ∀ (st1 st2 : SvmState) (off w : UInt64), 168 ≤ off.toNat → off.toNat + w.toNat ≤ 464 →
      memEqOutside st2.mem st1.mem (inSpan (mData + off) w) →
      memEqOutside st2.mem st1.mem (inSpanNat (mData + 168) (464 - 168)) := fun _ _ off w hlo hhi hEq x hx =>
    hEq x (fun hin => hx (hMSub168 off w hlo hhi x hin))
  have hMvOut : memEqOutside sPost.mem sMv.mem (inSpanNat (mData + 168) (MktOff.size.toNat - 168)) := by
    rw [hMktSz]
    rcases (bind_ok_iff ..).mp hPeel with ⟨_, s1, hs1, hP⟩; rw [storeU64_ok_iff] at hs1
    rcases (bind_ok_iff ..).mp hP with ⟨_, s2, hs2, hP⟩; rw [storeU64_ok_iff] at hs2
    rcases (bind_ok_iff ..).mp hP with ⟨_, s3, hs3, hP⟩; rw [storeU64_ok_iff] at hs3
    rcases (bind_ok_iff ..).mp hP with ⟨_, s4, hs4, hP⟩; rw [storeU64_ok_iff] at hs4
    rcases (bind_ok_iff ..).mp hP with ⟨_, s5, hs5, hP⟩; rw [storeU64_ok_iff] at hs5
    rcases (bind_ok_iff ..).mp hP with ⟨_, s6, hs6, hP⟩; rw [storeU64_ok_iff] at hs6
    have h1 : memEqOutside s6.mem sMv.mem (inSpanNat (mData + 168) (464 - 168)) := fun x hx => by
      have hSub : ∀ off : UInt64, 168 ≤ off.toNat → off.toNat + 8 ≤ 464 →
          ∀ (st : SvmState) v, (st.writeU64 (mData + off) v).mem x = st.mem x := fun off hlo hhi st v =>
        mem_writeU64_outside_span _ _ x _ (hNW_M off 8 hhi) (fun hin => hx (hMSub168 off 8 hlo hhi x hin))
      rw [hs6, hSub MktOff.minMm (by decide) (by decide),
          hs5, hSub MktOff.kShort (by decide) (by decide),
          hs4, hSub MktOff.kLong (by decide) (by decide),
          hs3, hSub MktOff.adlShort (by decide) (by decide),
          hs2, hSub MktOff.adlLong (by decide) (by decide),
          hs1, hSub MktOff.maxOi (by decide) (by decide)]
    have h113 : ∃ s7, (do
        storeU64 mData MktOff.fundingCfg (if UInt64.ofNat ix.size ≥ 121 then sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 113) else 0)
        if UInt64.ofNat ix.size ≥ 155 then pubkeyCopy (mData + MktOff.insuranceAuth) ((afterAccsPtr ACC_MEM_LO specs + 8) + 123) else pure ()
        if UInt64.ofNat ix.size ≥ 187 then pubkeyCopy (mData + MktOff.bufferAuth) ((afterAccsPtr ACC_MEM_LO specs + 8) + 155) else pure ()) s7 = .ok () sPost ∧
        memEqOutside s7.mem s6.mem (inSpanNat (mData + 168) (464 - 168)) := by
      by_cases hc : UInt64.ofNat ix.size ≥ 113
      · rw [ite_eq_left hc] at hP
        rcases (bind_ok_iff ..).mp hP with ⟨_, s7, hs7, hP2⟩
        exact ⟨s7, hP2, hPeelOutside _ _ MktOff.rewardRecipient 32 (by decide) (by decide)
          (WritesWithin.pubkeyCopy _ _ (hNW_M MktOff.rewardRecipient 32 (by decide)) _ () s7 hs7)⟩
      · rw [ite_eq_right hc] at hP
        exact ⟨s6, hP, fun _ _ => rfl⟩
    rcases h113 with ⟨s7, hP, h2⟩
    rcases (bind_ok_iff ..).mp hP with ⟨_, s8, hs8, hP⟩; rw [storeU64_ok_iff] at hs8
    have h3 : memEqOutside s8.mem s7.mem (inSpanNat (mData + 168) (464 - 168)) := fun x hx => by
      rw [hs8]; exact mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.fundingCfg 8 (by decide))
        (fun hin => hx (hMSub168 MktOff.fundingCfg 8 (by decide) (by decide) x hin))
    have h155 : ∃ s9, (if UInt64.ofNat ix.size ≥ 187 then pubkeyCopy (mData + MktOff.bufferAuth) ((afterAccsPtr ACC_MEM_LO specs + 8) + 155) else pure ()) s9 = .ok () sPost ∧
        memEqOutside s9.mem s8.mem (inSpanNat (mData + 168) (464 - 168)) := by
      by_cases hc : UInt64.ofNat ix.size ≥ 155
      · rw [ite_eq_left hc] at hP
        rcases (bind_ok_iff ..).mp hP with ⟨_, s9, hs9, hP2⟩
        exact ⟨s9, hP2, hPeelOutside _ _ MktOff.insuranceAuth 32 (by decide) (by decide)
          (WritesWithin.pubkeyCopy _ _ (hNW_M MktOff.insuranceAuth 32 (by decide)) _ () s9 hs9)⟩
      · rw [ite_eq_right hc] at hP
        exact ⟨s8, hP, fun _ _ => rfl⟩
    rcases h155 with ⟨s9, hP, h4⟩
    have h5 : memEqOutside sPost.mem s9.mem (inSpanNat (mData + 168) (464 - 168)) := by
      by_cases hc : UInt64.ofNat ix.size ≥ 187
      · rw [ite_eq_left hc] at hP
        exact hPeelOutside _ _ MktOff.bufferAuth 32 (by decide) (by decide)
          (WritesWithin.pubkeyCopy _ _ (hNW_M MktOff.bufferAuth 32 (by decide)) _ () sPost hP)
      · rw [ite_eq_right hc] at hP
        rw [pure_ok_iff] at hP; rw [hP.2]; exact fun _ _ => rfl
    intro x hx
    rw [h5 x hx, h4 x hx, h3 x hx, h2 x hx, h1 x hx]
  have hPk1W := WritesWithin.pubkeyCopy (mData + MktOff.dex) (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0))
    (hNW_M MktOff.dex 32 (by decide)) _ () sPk1 hPk1
  have hPk2W := WritesWithin.pubkeyCopy (mData + MktOff.oracleAuth) (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3))
    (hNW_M MktOff.oracleAuth 32 (by decide)) sPk1 () sPk2 hPk2
  have hM4n : (4 : UInt64).toNat = 4 := rfl
  have hM168n : (168 : UInt64).toNat = 168 := rfl
  have hM4 : (mData + 4).toNat = mData.toNat + 4 := by
    have := u64_add_toNat_noWrap (a := mData) (b := 4) (by rw [hM4n]; exact Nat.lt_trans (Nat.add_lt_add_left (by decide) _) hmV2)
    rwa [hM4n] at this
  have hM168 : (mData + 168).toNat = mData.toNat + 168 := by
    have := u64_add_toNat_noWrap (a := mData) (b := 168) (by rw [hM168n]; exact Nat.lt_trans (Nat.add_lt_add_left (by decide) _) hmV2)
    rwa [hM168n] at this
  have hOutsideDM : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size x →
      ¬ inSpanNat mData MktOff.size.toNat x → sPost.mem x = sPre.mem x := fun x hx hNotD hNotM => by
    have hN4 : ¬ inSpanNat (mData + 4) (MktOff.size.toNat - 4) x := fun h => hNotM (by
      unfold inSpanNat at h ⊢; rw [hM4] at h; rw [hMktSz] at h ⊢; omega)
    have hN168 : ¬ inSpanNat (mData + 168) (MktOff.size.toNat - 168) x := fun h => hNotM (by
      unfold inSpanNat at h ⊢; rw [hM168] at h; rw [hMktSz] at h ⊢; omega)
    have hN0 : ¬ inSpan mData 4 x := fun h => hNotM (hmV.inSpan_sub (off := 0) (w := 4) (by decide) (by rwa [u64_add_0]))
    have hW64 : ∀ (st : SvmState) (off v : UInt64), 4 ≤ off.toNat → off.toNat + 8 ≤ MktOff.size.toNat →
        (st.writeU64 (mData + off) v).mem x = st.mem x := fun st off v ho hhi =>
      mem_writeU64_outside_span _ _ x _ (hNW_M off 8 hhi) fun hin => hN4 (hMSub4 off 8 ho hhi x hin)
    rw [hMvOut x hN168, hMv, hW64 _ MktOff.maxMoveBps _ (by decide) (by decide),
        hTf, hW64 _ MktOff.tradeFeeBps _ (by decide) (by decide),
        hLf, hW64 _ MktOff.liqFeeBps _ (by decide) (by decide),
        hMm, hW64 _ MktOff.mmBps _ (by decide) (by decide),
        hIm, hW64 _ MktOff.imBps _ (by decide) (by decide),
        hMs, hW64 _ MktOff.maxStaleness _ (by decide) (by decide),
        hLs, hW64 _ MktOff.lastOracleSlot _ (by decide) (by decide),
        hAccCk2 x (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx))),
        hMp, hW64 _ MktOff.markPrice _ (by decide) (by decide),
        hPk2W x (fun hin => hN4 (hMSub4 MktOff.oracleAuth 32 (by decide) (by decide) x hin)),
        hPk1W x (fun hin => hN4 (hMSub4 MktOff.dex 32 (by decide) (by decide) x hin)),
        hMid, hW64 _ MktOff.marketId _ (by decide) (by decide),
        hMf2, mem_writeU16_outside _ _ x _ (hNW_M MktOff.maxFrontBps 2 (by decide)) (fun hin => hN4 (hMSub4 MktOff.maxFrontBps 2 (by decide) (by decide) x hin)),
        hSt, mem_writeU8_outside _ _ x _ (fun hin => hN4 (hMSub4 MktOff.status 1 (by decide) (by decide) x hin)),
        mem_writeU32_outside _ _ x _ (hNW_M MktOff.magic 4 (by decide))
          (by rw [show MktOff.magic = 0 from rfl, u64_add_0]; exact hN0),
        hAccAfterDex x hx hNotM]
    dsimp only [sAfterDex]
    rw [mem_writeU64_outside_span _ _ x _ (hdV.off_noWrap (off := DexOff.nextMarketId) (w := 8) (by decide) (by decide)).2.1
      (fun hin => hNotD (hdV.inSpan_sub (by decide) hin)),
      hAccNot x (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx)))]
  have hI1B : (accPtr ACC_MEM_LO specs 1).toNat + 88 + MktOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have := hI1.2.1; rwa [hSz1Eq] at this
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hP40 : (AccountView.ownerPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 40 :=
    ptr_add_nat ABI.accOwnerOffset 40 (by omega) h40
  have hP80 : (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 80 :=
    ptr_add_nat ABI.accDataLenOffset 80 (by omega) h80
  have hDP1 : mData.toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 :=
    ptr_add_nat ABI.accDataOffset 88 (by omega) h88
  have hHdrEq1 : ∀ x : UInt64, (accPtr ACC_MEM_LO specs 1).toNat ≤ x.toNat → x.toNat < mData.toNat → sPost.mem x = sPre.mem x := by
    intro x hLo hHi
    exact hOutsideDM x (Nat.le_trans hI1.1 hLo)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h0 hnd1 hnd0 (by rw [hOr0, hdSz]; decide) hLo hHi)
      (by unfold inSpanNat; exact fun hin => Nat.not_lt_of_ge hin.1 hHi)
  have hC2M := commitTx_writable_at_slot c metas signers sPost hWrt1 h1 rfl hnd1
  let m2 := readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty (metas[1]'h1).key).executable
  have hOwn2 : m2.owner = df.percProgId := by
    change readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO specs 1)) = df.percProgId
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hP40]; omega)
        (fun x hx => hHdrEq1 x (by unfold inSpanNat at hx; rw [hP40] at hx; omega) (by unfold inSpanNat at hx; rw [hP40] at hx; omega)),
      hI1.2.2.2.2.1, hOwn1Eq]
  have hDLen2 : (sPost.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
    have hR := readU64_eq_of_mem_agree (s1 := sPost) (s2 := sPre) (p := accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset)
      (by rw [hP80]; omega)
      (fun x hx => hHdrEq1 x (by unfold inSpanNat at hx; rw [hP80] at hx; omega) (by unfold inSpanNat at hx; rw [hP80] at hx; omega))
    rw [hR, hI1.2.2.2.2.2.2.1, hSz1Eq, UInt64.toNat_ofNat_of_lt' (by decide)]
  have hSz2 : m2.data.size = MktOff.size.toNat := by rw [readChainAcctFromSlot_size, hDLen2]
  have hMag2 : acctMagic m2 = MAGIC_MARKET := by
    unfold acctMagic
    rw [readChainAcctFromSlot_readU32 _ _ _ _ 0 (by rw [hDLen2]; decide) (by rw [hDLen2]; exact hmV.2)]
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
    have hNW_M0 : mData.toNat + 4 ≤ 2 ^ 64 := by omega
    have hR0 : sPost.readU32 mData = sMv.readU32 mData :=
      readU32_eq_of_mem_agree hNW_M0 fun x hx =>
        hMvOut x (fun hin => by
          unfold inSpanNat at hx hin
          rw [hM168] at hin; omega)
    have hDisj0 : ∀ (off w : UInt64), 4 ≤ off.toNat → off.toNat + w.toNat ≤ MktOff.size.toNat →
        ∀ x, inSpan mData 4 x → ¬ inSpan (mData + off) w x := fun off w ho hhi x hx hin => by
      have h4n : (4 : UInt64).toNat = 4 := rfl
      unfold inSpan at hx hin
      have hOffNW : (mData + off).toNat = mData.toNat + off.toNat := u64_add_toNat_noWrap (by rw [hMktSz] at hhi; omega)
      rw [hOffNW] at hin; omega
    have hW64_0 : ∀ (st : SvmState) (off v : UInt64), 4 ≤ off.toNat → off.toNat + 8 ≤ MktOff.size.toNat →
        (st.writeU64 (mData + off) v).readU32 mData = st.readU32 mData := fun st off v ho hhi =>
      readU32_eq_of_mem_agree hNW_M0 fun x hx =>
        mem_writeU64_outside_span _ _ x _ (hNW_M off 8 hhi) (hDisj0 off 8 ho hhi x hx)
    rw [hR0, hMv, hW64_0 _ MktOff.maxMoveBps _ (by decide) (by decide),
        hTf, hW64_0 _ MktOff.tradeFeeBps _ (by decide) (by decide),
        hLf, hW64_0 _ MktOff.liqFeeBps _ (by decide) (by decide),
        hMm, hW64_0 _ MktOff.mmBps _ (by decide) (by decide),
        hIm, hW64_0 _ MktOff.imBps _ (by decide) (by decide),
        hMs, hW64_0 _ MktOff.maxStaleness _ (by decide) (by decide),
        hLs, hW64_0 _ MktOff.lastOracleSlot _ (by decide) (by decide)]
    rw [readU32_eq_of_mem_agree hNW_M0 fun x hx =>
          hAccCk2 x (fun h => by have := hmV.1; unfold inSpanNat at hx; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans this hx.1)))]
    rw [hMp, hW64_0 _ MktOff.markPrice _ (by decide) (by decide),
        readU32_eq_of_mem_agree hNW_M0 (fun x hx =>
          hPk2W x (hDisj0 MktOff.oracleAuth 32 (by decide) (by decide) x ⟨hx.1, hx.2⟩)),
        readU32_eq_of_mem_agree hNW_M0 (fun x hx =>
          hPk1W x (hDisj0 MktOff.dex 32 (by decide) (by decide) x ⟨hx.1, hx.2⟩)),
        hMid, hW64_0 _ MktOff.marketId _ (by decide) (by decide),
        hMf2, readU32_eq_of_mem_agree hNW_M0 (fun x hx =>
          mem_writeU16_outside _ _ x _ (hNW_M MktOff.maxFrontBps 2 (by decide)) (hDisj0 MktOff.maxFrontBps 2 (by decide) (by decide) x ⟨hx.1, hx.2⟩)),
        hSt, readU32_eq_of_mem_agree hNW_M0 (fun x hx =>
          mem_writeU8_outside _ _ x _ (hDisj0 MktOff.status 1 (by decide) (by decide) x ⟨hx.1, hx.2⟩)),
        show mData = mData + MktOff.magic from (u64_add_0 mData).symm, readU32_writeU32_same]
  have hPost128 : ∀ (off : UInt64), off.toNat + 8 ≤ 168 → sPost.readU64 (mData + off) = sMv.readU64 (mData + off) := fun off ho =>
    readU64_eq_of_mem_agree (hNW_M off 8 (by have h8n : (8 : UInt64).toNat = 8 := rfl; rw [hMktSz]; omega)) fun x hx =>
      hMvOut x (fun hin => by
        have hO := (hmV.off_noWrap (off := off) (w := 8) (by have h8n : (8 : UInt64).toNat = 8 := rfl; rw [hMktSz]; omega) (by decide)).1
        unfold inSpanNat at hx hin; rw [hM168] at hin; rw [hO] at hx; dsimp only [mData] at hin
        exact Nat.not_lt_of_ge (Nat.add_le_add_left ho _) (Nat.lt_of_le_of_lt hin.1 hx.2))
  have hM2_64 : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 m2.data off.toNat = sPost.readU64 (mData + off) := fun off ho => by
    have hSumLt : mData.toNat + off.toNat < 2 ^ 64 := by rw [hMktSz] at ho; omega
    have hM : (mData + off).toNat = mData.toNat + off.toNat := u64_add_toNat_noWrap hSumLt
    have := readChainAcctFromSlot_readU64 sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable off.toNat (by rw [hDLen2]; exact ho)
      (by rw [hMktSz] at ho; exact by omega)
    simpa [UInt64.ofNat_toNat] using this
  have hDjM : ∀ (st : SvmState) (o1 o2 v : UInt64), o1.toNat + 8 ≤ MktOff.size.toNat → o2.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o1, size := 8 } : FieldSpan).disjoint { off := o2, size := 8 } = true →
      (st.writeU64 (mData + o2) v).readU64 (mData + o1) = st.readU64 (mData + o1) := fun st o1 o2 v h1' h2' hdj =>
    readU64_eq_of_mem_agree (hNW_M o1 8 h1') fun x hx =>
      mem_writeU64_outside_span _ _ x _ (hNW_M o2 8 h2') (spanValid_field_disj hmV h1' h2' hdj hx)
  have hMv2 : acctMktMaxMoveBps m2 = byteArrayReadU64 ix 41 := by
    rw [acctMktMaxMoveBps, hM2_64 MktOff.maxMoveBps (by decide), hPost128 MktOff.maxMoveBps (by decide),
        hMv, SvmState.readU64_writeU64_same]; exact hMvEq
  have hTf2 : acctMktTradeFeeBps m2 = byteArrayReadU64 ix 33 := by
    rw [acctMktTradeFeeBps, hM2_64 MktOff.tradeFeeBps (by decide), hPost128 MktOff.tradeFeeBps (by decide),
        hMv, hDjM _ MktOff.tradeFeeBps MktOff.maxMoveBps _ (by decide) (by decide) (by decide),
        hTf, SvmState.readU64_writeU64_same]; exact hTfEq
  have hLf2 : acctMktLiqFeeBps m2 = byteArrayReadU64 ix 25 := by
    rw [acctMktLiqFeeBps, hM2_64 MktOff.liqFeeBps (by decide), hPost128 MktOff.liqFeeBps (by decide),
        hMv, hDjM _ MktOff.liqFeeBps MktOff.maxMoveBps _ (by decide) (by decide) (by decide),
        hTf, hDjM _ MktOff.liqFeeBps MktOff.tradeFeeBps _ (by decide) (by decide) (by decide),
        hLf, SvmState.readU64_writeU64_same]; exact hLiqEq
  have hMm2 : acctMktMmBps m2 = byteArrayReadU64 ix 17 := by
    rw [acctMktMmBps, hM2_64 MktOff.mmBps (by decide), hPost128 MktOff.mmBps (by decide),
        hMv, hDjM _ MktOff.mmBps MktOff.maxMoveBps _ (by decide) (by decide) (by decide),
        hTf, hDjM _ MktOff.mmBps MktOff.tradeFeeBps _ (by decide) (by decide) (by decide),
        hLf, hDjM _ MktOff.mmBps MktOff.liqFeeBps _ (by decide) (by decide) (by decide),
        hMm, SvmState.readU64_writeU64_same]; exact hMmEq
  have hIm2 : acctMktImBps m2 = byteArrayReadU64 ix 9 := by
    rw [acctMktImBps, hM2_64 MktOff.imBps (by decide), hPost128 MktOff.imBps (by decide),
        hMv, hDjM _ MktOff.imBps MktOff.maxMoveBps _ (by decide) (by decide) (by decide),
        hTf, hDjM _ MktOff.imBps MktOff.tradeFeeBps _ (by decide) (by decide) (by decide),
        hLf, hDjM _ MktOff.imBps MktOff.liqFeeBps _ (by decide) (by decide) (by decide),
        hMm, hDjM _ MktOff.imBps MktOff.mmBps _ (by decide) (by decide) (by decide),
        hIm, SvmState.readU64_writeU64_same]; exact hImEq
  have hRules2 : KeeperTraceAlgebra.ChainMktCreationRules df cPost (metas[1]'h1).key :=
    ⟨m2, hC2M, ⟨hOwn2, hSz2, hMag2⟩, by rw [hMv2, hMm2]; exact by omega,
      by rw [hMm2, hMv2, hIm2]; exact hImGap, by rw [hMv2]; exact hMaxM⟩
  refine ⟨hLen4, hIx81, hMmPos, hMmLtIm, hImLe, hLiqLe, hMaxM, hTfLe, hK5SumLe, h5Sum, hImGap,
    T7T8.issue20_openSpreadCapBps_bounds imBpsN mmBpsN maxMoveBpsN hImGap, fun _ => ⟨m2, hC2M, hRules2,
    congrArg UInt64.toNat hIm2, congrArg UInt64.toNat hMm2, congrArg UInt64.toNat hLf2,
    congrArg UInt64.toNat hTf2, congrArg UInt64.toNat hMv2⟩⟩

private theorem bernoulli_sub_pow (D m : Nat) : ∀ n : Nat, n * m ≤ D → D ^ n * (D - n * m) ≤ D * (D - m) ^ n := by
  intro n; induction n with
  | zero => intro _; simp
  | succ k ih =>
    intro hkm; have hkm' : k * m ≤ D := by rw [Nat.succ_mul] at hkm; omega
    have hQuad : D * (D - (k + 1) * m) ≤ (D - k * m) * (D - m) := by
      have h1 : D * ((k + 1) * m) = k * m * D + D * m := by rw [Nat.succ_mul, Nat.mul_add, Nat.mul_comm D (k * m)]
      have h2 : (D - k * m) * (D - m) = D * D - k * m * D - (D * m - k * m * m) := by rw [Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.sub_mul]
      have := Nat.mul_le_mul_right D hkm'; have := Nat.mul_le_mul_right m hkm'
      have : k * m * D + D * m ≤ D * D := by have := Nat.mul_le_mul_right D hkm; rw [Nat.succ_mul, Nat.add_mul, Nat.mul_comm m D] at this; exact this
      rw [Nat.mul_sub_left_distrib, h1, h2]; omega
    calc D ^ (k + 1) * (D - (k + 1) * m) = D ^ k * (D * (D - (k + 1) * m)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ D ^ k * ((D - k * m) * (D - m)) := Nat.mul_le_mul_left _ hQuad
      _ = (D ^ k * (D - k * m)) * (D - m) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (D * (D - m) ^ k) * (D - m) := Nat.mul_le_mul_right _ (ih hkm')
      _ = D * (D - m) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem pow5_add_expand (a b : Nat) :
    (a + b) ^ 5 = a ^ 5 + 5 * a ^ 4 * b + 10 * a ^ 3 * (b * b) + 10 * a ^ 2 * (b * b * b) + 5 * a * (b * b * b * b) + b * b * b * b * b := by
  have h2 : (a + b) ^ 2 = a * a + 2 * (a * b) + b * b := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; have : b * a = a * b := Nat.mul_comm b a; omega
  have h3 : (a + b) ^ 3 = a * a * a + 3 * (a * a * b) + 3 * (a * b * b) + b * b * b := by
    rw [Nat.pow_succ, h2, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have : 2 * (a * b) * a = 2 * (a * a * b) := by ac_rfl
    have : 2 * (a * b) * b = 2 * (a * b * b) := by ac_rfl
    have : b * b * a = a * b * b := by ac_rfl
    omega
  have h4 : (a + b) ^ 4 = a * a * a * a + 4 * (a * a * a * b) + 6 * (a * a * b * b) + 4 * (a * b * b * b) + b * b * b * b := by
    rw [Nat.pow_succ, h3, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have : 3 * (a * a * b) * a = 3 * (a * a * a * b) := by ac_rfl
    have : 3 * (a * a * b) * b = 3 * (a * a * b * b) := by ac_rfl
    have : 3 * (a * b * b) * a = 3 * (a * a * b * b) := by ac_rfl
    have : 3 * (a * b * b) * b = 3 * (a * b * b * b) := by ac_rfl
    have : b * b * b * a = a * b * b * b := by ac_rfl
    omega
  rw [Nat.pow_succ, h4, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have hA5 : a * a * a * a * a = a ^ 5 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hA4 : a * a * a * a * b = a ^ 4 * b := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have : 4 * (a * a * a * b) * a = 4 * (a ^ 4 * b) := by rw [← hA4]; ac_rfl
  have : 5 * a ^ 4 * b = 5 * (a ^ 4 * b) := Nat.mul_assoc _ _ _
  have : 4 * (a * a * a * b) * b = 4 * (a ^ 3 * (b * b)) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have : 6 * (a * a * b * b) * a = 6 * (a ^ 3 * (b * b)) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have : 10 * a ^ 3 * (b * b) = 10 * (a ^ 3 * (b * b)) := Nat.mul_assoc _ _ _
  have : 6 * (a * a * b * b) * b = 6 * (a ^ 2 * (b * b * b)) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have : 4 * (a * b * b * b) * a = 4 * (a ^ 2 * (b * b * b)) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have : 10 * a ^ 2 * (b * b * b) = 10 * (a ^ 2 * (b * b * b)) := Nat.mul_assoc _ _ _
  have : 4 * (a * b * b * b) * b = 4 * (a * (b * b * b * b)) := by ac_rfl
  have : b * b * b * b * a = a * (b * b * b * b) := by ac_rfl
  have : 5 * a * (b * b * b * b) = 5 * (a * (b * b * b * b)) := Nat.mul_assoc _ _ _; omega

/-- **Proof A, Rule 7 Part 2 (`proofA_creation_rules_imply_five_move_keeper_window`)**:
    For EVERY market passing `handleCreateMarket`'s margin rules, universal upward & downward
    5-move compounded domination holds and ANY 5 clamped moves + post-jump `liqFee` stay inside `eq₀`. -/
theorem proofA_creation_rules_imply_five_move_keeper_window
    (P : Nat → Nat) (qty m f mmBps eq₀ liqFee : Nat)
    (hmLe : m ≤ 1500) (hfLe : f ≤ mmBps) (hmmLe : mmBps ≤ BPS_DEN.toNat)
    (hK5 : let k5 := 5 * m + (m * m * 12 + 9999) / 10000; k5 + (f + (f * k5 + 9999) / 10000) ≤ mmBps)
    (hStep : ∀ i, MathSpecs.natAbsDiff (P (i + 1)) (P i) ≤ (P i * m) / BPS_DEN.toNat)
    (hMm : (T7T8.ceilDiv (qty * P 0) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat ≤ eq₀)
    (hFee : liqFee ≤ ((qty * P 5) / POS_SCALE.toNat * f) / BPS_DEN.toNat) :
    (BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f) ≤ BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat + mmBps) ∧
    BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - mmBps) ≤ (BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f) ∧
    let loss₅ := (qty * MathSpecs.natAbsDiff (P 5) (P 0)) / POS_SCALE.toNat
    loss₅ ≤ eq₀ ∧ loss₅ + liqFee ≤ eq₀ := by
  have hDVal : BPS_DEN.toNat = 10000 := rfl; let k5 := 5 * m + (m * m * 12 + 9999) / 10000; let l5 := f + (f * k5 + 9999) / 10000
  have hBpsPos : 0 < BPS_DEN.toNat := by decide
  have hScalePos : 0 < POS_SCALE.toNat := by decide
  have hPowPos : 0 < BPS_DEN.toNat ^ 5 := Nat.pow_pos hBpsPos
  have hPow5Up : (BPS_DEN.toNat + m) ^ 5 ≤ BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat + k5) := by
    have hCeil1 : m * m * 12 ≤ 10000 * ((m * m * 12 + 9999) / 10000) := by omega
    have hM3 : m * m * m ≤ 1500 * (m * m) := by rw [Nat.mul_comm 1500]; exact Nat.mul_le_mul_left _ hmLe
    have hM4 : m * m * m * m ≤ 2250000 * (m * m) := by calc m * m * m * m = (m * m) * (m * m) := by ac_rfl
      _ ≤ (1500 * 1500) * (m * m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hmLe hmLe)
    have hM5 : m * m * m * m * m ≤ 3375000000 * (m * m) := by calc m * m * m * m * m = (m * m * m) * (m * m) := by ac_rfl
      _ ≤ (1500 * 1500 * 1500) * (m * m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hmLe hmLe) hmLe)
    have hBound2 : 10 * 10000 ^ 3 * (m * m) + 10 * 10000 ^ 2 * (m * m * m) + 5 * 10000 * (m * m * m * m) + m * m * m * m * m ≤ 12 * 10000 ^ 3 * (m * m) := by
      have := Nat.mul_le_mul_left (10 * 10000 ^ 2) hM3; have := Nat.mul_le_mul_left (5 * 10000) hM4; omega
    have hCeilScaled : 12 * 10000 ^ 3 * (m * m) ≤ 10000 ^ 4 * ((m * m * 12 + 9999) / 10000) := by
      calc 12 * 10000 ^ 3 * (m * m) = 10000 ^ 3 * (m * m * 12) := by ac_rfl
        _ ≤ 10000 ^ 3 * (10000 * ((m * m * 12 + 9999) / 10000)) := Nat.mul_le_mul_left _ hCeil1
        _ = 10000 ^ 4 * ((m * m * 12 + 9999) / 10000) := by rw [← Nat.mul_assoc]
    rw [hDVal, pow5_add_expand 10000 m]; dsimp only [k5]; rw [Nat.mul_add, Nat.mul_add]
    have : (10000 : Nat) ^ 4 * (5 * m) = 5 * 10000 ^ 4 * m := by ac_rfl
    omega
  have hUpPoly : (BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f) ≤ BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat + mmBps) := by
    have hCeil2 : f * k5 ≤ 10000 * ((f * k5 + 9999) / 10000) := by omega
    have hProd : (10000 + k5) * (10000 + f) ≤ 10000 * (10000 + mmBps) := by
      have : (10000 + k5) * (10000 + f) = 10000 * 10000 + 10000 * f + k5 * 10000 + k5 * f := by simp only [Nat.add_mul, Nat.mul_add]; omega
      have : 10000 * (10000 + (k5 + l5)) = 10000 * 10000 + 10000 * k5 + 10000 * f + 10000 * ((f * k5 + 9999) / 10000) := by dsimp only [l5]; simp only [Nat.mul_add]; omega
      have := Nat.mul_le_mul_left 10000 (show 10000 + (k5 + l5) ≤ 10000 + mmBps by dsimp only [k5, l5] at hK5 ⊢; omega)
      have : k5 * 10000 = 10000 * k5 := Nat.mul_comm _ _; have : k5 * f = f * k5 := Nat.mul_comm _ _; omega
    calc (BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f) ≤ BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat + k5) * (BPS_DEN.toNat + f) := Nat.mul_le_mul_right _ hPow5Up
      _ = BPS_DEN.toNat ^ 4 * ((BPS_DEN.toNat + k5) * (BPS_DEN.toNat + f)) := Nat.mul_assoc _ _ _
      _ ≤ BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat * (BPS_DEN.toNat + mmBps)) := Nat.mul_le_mul_left _ (by rw [hDVal]; exact hProd)
      _ = BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat + mmBps) := by rw [← Nat.mul_assoc, ← Nat.pow_succ]
  have hDnPoly : BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - mmBps) ≤ (BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f) := by
    have h5mf : 5 * m + f ≤ mmBps := by dsimp only [k5, l5] at hK5; omega
    have hBern' : BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat - 5 * m) ≤ (BPS_DEN.toNat - m) ^ 5 := by
      apply Nat.le_of_mul_le_mul_left _ hBpsPos
      calc BPS_DEN.toNat * (BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat - 5 * m)) = BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - 5 * m) := by rw [← Nat.mul_assoc, Nat.mul_comm BPS_DEN.toNat (BPS_DEN.toNat ^ 4), ← Nat.pow_succ]
        _ ≤ BPS_DEN.toNat * (BPS_DEN.toNat - m) ^ 5 := bernoulli_sub_pow BPS_DEN.toNat m 5 (by omega)
    have hQuad : BPS_DEN.toNat * (BPS_DEN.toNat - (5 * m + f)) ≤ (BPS_DEN.toNat - 5 * m) * (BPS_DEN.toNat - f) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.sub_mul]
      have := Nat.mul_le_mul_right BPS_DEN.toNat (show 5 * m ≤ BPS_DEN.toNat by omega); have := Nat.mul_le_mul_right f (show 5 * m ≤ BPS_DEN.toNat by omega)
      have : BPS_DEN.toNat * (5 * m + f) = 5 * m * BPS_DEN.toNat + BPS_DEN.toNat * f := by rw [Nat.mul_add, Nat.mul_comm BPS_DEN.toNat (5 * m)]
      omega
    calc BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - mmBps) ≤ BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - (5 * m + f)) := Nat.mul_le_mul_left _ (by omega)
      _ = BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat * (BPS_DEN.toNat - (5 * m + f))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ BPS_DEN.toNat ^ 4 * ((BPS_DEN.toNat - 5 * m) * (BPS_DEN.toNat - f)) := Nat.mul_le_mul_left _ hQuad
      _ = (BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat - 5 * m)) * (BPS_DEN.toNat - f) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f) := Nat.mul_le_mul_right _ hBern'
  refine ⟨hUpPoly, hDnPoly, ?_⟩
  let loss₅ := (qty * MathSpecs.natAbsDiff (P 5) (P 0)) / POS_SCALE.toNat
  let not₀ := T7T8.ceilDiv (qty * P 0) POS_SCALE.toNat
  have hNot0 : qty * P 0 ≤ not₀ * POS_SCALE.toNat := by
    dsimp only [not₀, T7T8.ceilDiv]; unfold MathSpecs.ceilDiv
    cases Nat.eq_zero_or_pos (qty * P 0) with
    | inl hz => simp [hz]
    | inr hp =>
      have hDM := Nat.div_add_mod (qty * P 0 + POS_SCALE.toNat - 1) POS_SCALE.toNat
      have hLt := Nat.mod_lt (qty * P 0 + POS_SCALE.toNat - 1) hScalePos
      have hC : ((qty * P 0 + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * POS_SCALE.toNat =
          POS_SCALE.toNat * ((qty * P 0 + POS_SCALE.toNat - 1) / POS_SCALE.toNat) := Nat.mul_comm _ _
      omega
  have hSumLe : (loss₅ + liqFee) * BPS_DEN.toNat * POS_SCALE.toNat * BPS_DEN.toNat ^ 5 ≤ not₀ * mmBps * POS_SCALE.toNat * BPS_DEN.toNat ^ 5 := by
    have hLossLe : loss₅ * BPS_DEN.toNat * POS_SCALE.toNat ≤ qty * MathSpecs.natAbsDiff (P 5) (P 0) * BPS_DEN.toNat := by
      calc loss₅ * BPS_DEN.toNat * POS_SCALE.toNat = (loss₅ * POS_SCALE.toNat) * BPS_DEN.toNat := by ac_rfl
        _ ≤ (qty * MathSpecs.natAbsDiff (P 5) (P 0)) * BPS_DEN.toNat := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have hFeeLe : liqFee * BPS_DEN.toNat * POS_SCALE.toNat ≤ qty * P 5 * f := by
      calc liqFee * BPS_DEN.toNat * POS_SCALE.toNat ≤ ((qty * P 5) / POS_SCALE.toNat * f) * POS_SCALE.toNat :=
            Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ hFee) (Nat.div_mul_le_self _ _))
        _ = ((qty * P 5) / POS_SCALE.toNat * POS_SCALE.toNat) * f := by ac_rfl
        _ ≤ (qty * P 5) * f := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have hMain : (qty * MathSpecs.natAbsDiff (P 5) (P 0) * BPS_DEN.toNat + qty * P 5 * f) * BPS_DEN.toNat ^ 5 ≤ qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 := by
      by_cases hDir : P 0 ≤ P 5
      · have hDiff : MathSpecs.natAbsDiff (P 5) (P 0) = P 5 - P 0 := by unfold MathSpecs.natAbsDiff; simp [hDir]
        have hUp5 : P 5 * BPS_DEN.toNat ^ 5 ≤ P 0 * (BPS_DEN.toNat + m) ^ 5 := T7T8.oracle_clamp_step_compound P m (fun i => by
          have hi := hStep i; by_cases hge : P (i + 1) ≥ P i
          · have hd : MathSpecs.natAbsDiff (P (i + 1)) (P i) = P (i + 1) - P i := by unfold MathSpecs.natAbsDiff; simp [hge]
            rw [hd] at hi; have h1 := Nat.mul_le_mul_right BPS_DEN.toNat hi; have := Nat.div_mul_le_self (P i * m) BPS_DEN.toNat
            rw [Nat.sub_mul] at h1; rw [Nat.mul_add]; omega
          · have : P (i + 1) ≤ P i := by omega
            have := Nat.mul_le_mul_right BPS_DEN.toNat this; rw [Nat.mul_add]; omega) 5
        have hSub : qty * (P 5 - P 0) * BPS_DEN.toNat + qty * P 5 * f = qty * P 5 * (BPS_DEN.toNat + f) - qty * P 0 * BPS_DEN.toNat := by
          rw [Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.mul_add]; have := Nat.mul_le_mul_right BPS_DEN.toNat (Nat.mul_le_mul_left qty hDir); omega
        rw [hDiff, hSub, Nat.sub_mul]
        have : qty * P 5 * (BPS_DEN.toNat + f) * BPS_DEN.toNat ^ 5 ≤ qty * P 0 * ((BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f)) := by
          calc qty * P 5 * (BPS_DEN.toNat + f) * BPS_DEN.toNat ^ 5 = qty * (P 5 * BPS_DEN.toNat ^ 5) * (BPS_DEN.toNat + f) := by ac_rfl
            _ ≤ qty * (P 0 * (BPS_DEN.toNat + m) ^ 5) * (BPS_DEN.toNat + f) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hUp5)
            _ = qty * P 0 * ((BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f)) := by ac_rfl
        have := Nat.mul_le_mul_left (qty * P 0) hUpPoly
        have : qty * P 0 * (BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat + mmBps)) = qty * P 0 * BPS_DEN.toNat * BPS_DEN.toNat ^ 5 + qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 := by rw [Nat.mul_add, Nat.mul_add]; ac_rfl
        omega
      · have hLt : P 5 < P 0 := Nat.lt_of_not_ge hDir
        have hDiff : MathSpecs.natAbsDiff (P 5) (P 0) = P 0 - P 5 := by
          unfold MathSpecs.natAbsDiff; by_cases hge : P 5 ≥ P 0
          · omega
          · simp [hge]
        have hDn5 : P 0 * (BPS_DEN.toNat - m) ^ 5 ≤ P 5 * BPS_DEN.toNat ^ 5 := T7T8.oracle_clamp_down_compound P m (fun i => by
          have hi := hStep i; by_cases hle : P (i + 1) ≤ P i
          · have hd : MathSpecs.natAbsDiff (P (i + 1)) (P i) = P i - P (i + 1) := by
              unfold MathSpecs.natAbsDiff; by_cases hge : P (i + 1) ≥ P i
              · simp [hge]; omega
              · simp [hge]
            rw [hd] at hi; have h1 := Nat.mul_le_mul_right BPS_DEN.toNat hi; have := Nat.div_mul_le_self (P i * m) BPS_DEN.toNat
            rw [Nat.sub_mul] at h1; have := Nat.mul_le_mul_right BPS_DEN.toNat hle; rw [Nat.mul_sub_left_distrib]; omega
          · have := Nat.mul_le_mul_right BPS_DEN.toNat (show P i ≤ P (i + 1) by omega)
            have := Nat.mul_le_mul_left (P i) (Nat.sub_le BPS_DEN.toNat m); omega) 5
        have hSub : qty * (P 0 - P 5) * BPS_DEN.toNat + qty * P 5 * f = qty * P 0 * BPS_DEN.toNat - qty * P 5 * (BPS_DEN.toNat - f) := by
          rw [Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.mul_sub_left_distrib]
          have := Nat.mul_le_mul_left (qty * P 5) (show f ≤ BPS_DEN.toNat by omega)
          have := Nat.mul_le_mul_right BPS_DEN.toNat (Nat.mul_le_mul_left qty (Nat.le_of_lt hLt)); omega
        rw [hDiff, hSub, Nat.sub_mul]; have := Nat.mul_le_mul_left (qty * P 0) hDnPoly
        have : qty * P 0 * ((BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f)) ≤ qty * P 5 * (BPS_DEN.toNat - f) * BPS_DEN.toNat ^ 5 := by
          calc qty * P 0 * ((BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f)) = qty * (P 0 * (BPS_DEN.toNat - m) ^ 5) * (BPS_DEN.toNat - f) := by ac_rfl
            _ ≤ qty * (P 5 * BPS_DEN.toNat ^ 5) * (BPS_DEN.toNat - f) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDn5)
            _ = qty * P 5 * (BPS_DEN.toNat - f) * BPS_DEN.toNat ^ 5 := by ac_rfl
        have : qty * P 0 * (BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - mmBps)) = qty * P 0 * BPS_DEN.toNat * BPS_DEN.toNat ^ 5 - qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; ac_rfl
        have : qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 ≤ qty * P 0 * BPS_DEN.toNat * BPS_DEN.toNat ^ 5 := by
          calc qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 = qty * P 0 * BPS_DEN.toNat ^ 5 * mmBps := by ac_rfl
            _ ≤ qty * P 0 * BPS_DEN.toNat ^ 5 * BPS_DEN.toNat := Nat.mul_le_mul_left _ hmmLe
            _ = qty * P 0 * BPS_DEN.toNat * BPS_DEN.toNat ^ 5 := by ac_rfl
        omega
    calc (loss₅ + liqFee) * BPS_DEN.toNat * POS_SCALE.toNat * BPS_DEN.toNat ^ 5
        = (loss₅ * BPS_DEN.toNat * POS_SCALE.toNat + liqFee * BPS_DEN.toNat * POS_SCALE.toNat) * BPS_DEN.toNat ^ 5 := by rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      _ ≤ (qty * MathSpecs.natAbsDiff (P 5) (P 0) * BPS_DEN.toNat + qty * P 5 * f) * BPS_DEN.toNat ^ 5 := Nat.mul_le_mul_right _ (Nat.add_le_add hLossLe hFeeLe)
      _ ≤ qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 := hMain
      _ ≤ not₀ * POS_SCALE.toNat * mmBps * BPS_DEN.toNat ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hNot0)
      _ = not₀ * mmBps * POS_SCALE.toNat * BPS_DEN.toNat ^ 5 := by ac_rfl
  have hMulBps : (loss₅ + liqFee) * BPS_DEN.toNat ≤ not₀ * mmBps := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hScalePos hPowPos)
    calc (loss₅ + liqFee) * BPS_DEN.toNat * (POS_SCALE.toNat * BPS_DEN.toNat ^ 5)
        = (loss₅ + liqFee) * BPS_DEN.toNat * POS_SCALE.toNat * BPS_DEN.toNat ^ 5 := by ac_rfl
      _ ≤ not₀ * mmBps * POS_SCALE.toNat * BPS_DEN.toNat ^ 5 := hSumLe
      _ = (not₀ * mmBps) * (POS_SCALE.toNat * BPS_DEN.toNat ^ 5) := by ac_rfl
  have hFinal : loss₅ + liqFee ≤ eq₀ :=
    Nat.le_trans ((Nat.le_div_iff_mul_le hBpsPos).mpr hMulBps) hMm
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) hFinal, hFinal⟩


end Percolator.Verify.ProofA_ExactRules
