/-
  Percolator.Verify.ProofA.Op11Op23Trade — Proof A Rule 4 (`Op 11` & `Op 23` user limit price,
  fill qty, & Cut 9a `openSpreadCapBps = imBps - mmBps`).
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import Percolator.Verify.ProofA.Shared
import Percolator.Verify.T7BlackoutAndT8AmmEdge

namespace Percolator.Verify.ProofA_ExactRules

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs

open Percolator.Verify.ProofA.Shared

private theorem serializeTx_nonDup_end_le_afterAccsPtr
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let specs := txAccSpecs c metas signers
    let p := accPtr ACC_MEM_LO specs j
    p.toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤
      (afterAccsPtr ACC_MEM_LO specs).toNat := by
  intro specs p
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId hB
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hp : p.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) j := by
    dsimp only [p, specs]; exact hv.accPtr_toNat (Nat.le_of_lt hj')
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    unfold afterAccsPtr; exact hv.accPtr_toNat (Nat.le_refl _)
  have hTot := accOffsetNat_add_stride_le_total hj'
  have hS := hv.slotsValid j hj'; unfold ValidAccSlot at hS; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hS
  have hStr : ((txAccSpecs c metas signers)[j]'hj').stride =
      (((txAccSpecs c metas signers)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hnd]
  have hBnd := accStride_bounds ((txAccSpecs c metas signers)[j]'hj').dataLen hS.2.2.2.2.2.2.2.2
  rw [← hStr] at hBnd
  have hF := txAccSpecs_nonDup_fields c metas signers hj hnd
  have hSz := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hDN : ((txAccSpecs c metas signers)[j]'hj').dataLen.toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [hF.2.2.2.2.2.2, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  dsimp only [specs]; omega


/-! ## Section 3: Rule 4 — `Op 11` & `Op 23` User Limit Price & Cut 9a (`openCapBps = imBps - mmBps`) -/

private theorem inSpan_self_one (p : Ptr) : inSpan p 1 p :=
  ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩

private theorem bind_rawLoadU8_ok {α : Type} {p : Ptr} {k : UInt8 → SolanaM α}
    {s s' : SvmState} {r : α} (h : (rawLoadU8 p >>= k) s = .ok r s') :
    k (s.mem p) s = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨v, s1, hv, hk⟩
  rcases (rawLoadU8_ok_iff p _ s s1).mp hv with ⟨rfl, rfl⟩; exact hk

private theorem readU8_writeU64_same_b (s : SvmState) (p v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).readU8 p = v.toUInt8 := by
  have hNe : ∀ k : UInt64, 0 < k.toNat → k.toNat < 8 → p + k ≠ p := fun k hk1 hk2 heq => by
    have hAdd : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hNat := congrArg UInt64.toNat heq; rw [hAdd] at hNat; omega
  have hNe41 : p + 4 + 1 ≠ p := by
    have : p + 4 + 1 = p + 5 := by rw [UInt64.add_assoc]; rfl
    rw [this]; exact hNe 5 (by decide) (by decide)
  have hNe42 : p + 4 + 2 ≠ p := by
    have : p + 4 + 2 = p + 6 := by rw [UInt64.add_assoc]; rfl
    rw [this]; exact hNe 6 (by decide) (by decide)
  have hNe421 : p + 4 + 2 + 1 ≠ p := by
    have : p + 4 + 2 + 1 = p + 7 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    rw [this]; exact hNe 7 (by decide) (by decide)
  have hNe21 : p + 2 + 1 ≠ p := by
    have : p + 2 + 1 = p + 3 := by rw [UInt64.add_assoc]; rfl
    rw [this]; exact hNe 3 (by decide) (by decide)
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

private theorem op11_dispatch_core_step
    (input mktPtr ownSRawPtr ixPtr ixLen pidPtr dData mData fLData fSData : Ptr)
    (sPre sPost : SvmState)
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfLV : PflPtrValid fLData) (hfSV : PflPtrValid fSData)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDisjDS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hDisjML : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hDisjMS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hDisjLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpPre : StackRoom sPre 4096)
    (hBody : (do
      let mode ← loadU8 ixPtr 1
      let qty  ← loadU64 ixPtr 2
      let execPrice ← if ixLen >= 18 then loadU64 ixPtr 10 else pure 0
      SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
      let nAccs ← Input.numAccounts input
      let trailCnt := if nAccs > 6 then nAccs - 6 else 0
      let trailStart ← if trailCnt > 0 then AccountView.nextCursor ownSRawPtr else pure 0
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mktPtr
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pidPtr
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 trailStart
      storeU64 freshCtx 32 trailCnt
      let args ← stackAlloc 40
      storeU64 args 0 (AccountView.keyPtr mktPtr)
      storeU64 args 8 mode.toUInt64
      storeU8  args 9 1
      storeU64 args 16 qty
      storeU64 args 24 execPrice
      storeU64 args 32 freshCtx
      if mode == 4 then
        Program.tradeNettedCore dData mData fLData fSData args
      else
        Program.tradeCore dData mData fLData fSData args) sPre = .ok () sPost) :
    let mode := sPre.readU8 (ixPtr + 1)
    let qty := sPre.readU64 (ixPtr + 2)
    let execPrice := if ixLen >= 18 then sPre.readU64 (ixPtr + 10) else 0
    0 < qty.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
    (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
    memEqOutside sPost.mem sPre.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) ∧
    ((mode = 0 ∨ mode = 2 ∨ mode = 3) → execPrice.toNat ≠ 0 →
      natAbsDiff execPrice.toNat (sPre.readU64 (mData + MktOff.markPrice)).toNat ≤
        mulDivNat (sPre.readU64 (mData + MktOff.markPrice)).toNat
          (svmMktOpenSpreadCapBps mData sPre).toNat BPS_DEN.toNat) := by
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hR25 := bind_loadU8_ok hBody
  have hR26 := bind_loadU64_ok hR25
  let mode := sPre.readU8 (ixPtr + 1)
  let qty  := sPre.readU64 (ixPtr + 2)
  rcases do_if_val_jp_ok hR26 with ⟨execPrice, sEP, hEP, hR27⟩
  have hExecEq : sEP = sPre ∧ execPrice = (if ixLen >= 18 then sPre.readU64 (ixPtr + 10) else 0) := by
    by_cases h18 : ixLen >= 18
    · simp only [h18, ↓reduceIte] at hEP ⊢
      rw [loadU64_ok_iff] at hEP; exact ⟨hEP.2, hEP.1⟩
    · simp only [h18, ↓reduceIte] at hEP ⊢
      rw [pure_ok_iff] at hEP; exact ⟨hEP.2, hEP.1⟩
  rcases hExecEq with ⟨hsEP, hExecVal⟩
  subst sEP
  rcases bind_require_ok hR27 with ⟨hMaxB, hR28⟩
  have hExecMax : execPrice.toNat ≤ MAX_PRICE.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hMaxB)
  rw [bind_ok_iff] at hR28; rcases hR28 with ⟨nAccs, sNA, hNA, hR29⟩
  have hsNA : sNA = sPre := by unfold Input.numAccounts rawLoadU64 at hNA; cases hNA; rfl
  subst sNA
  rcases do_if_val_jp_ok hR29 with ⟨trailStart, sTS, hTS, hR30⟩
  have hsTS : sTS = sPre := by
    rcases ite_sol_cases hTS with h | h
    · exact PureM.nextCursor _ sPre trailStart sTS h
    · rw [pure_ok_iff] at h; exact h.2
  subst sTS
  have hStackWrite : ∀ (base off w : UInt64) (sz : Nat),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + w.toNat ≤ sz → 0 < w.toNat →
      ∀ x : UInt64, inSpan (base + off) w x → x.toNat < STACK_MEM_HI.toNat := by
    intro base off w sz hSub hFit hw x hx
    have hHi := STACK_MEM_HI.toNat_lt
    have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    unfold inSpan at hx; rw [hAdd] at hx; omega
  have hStackStore64 : ∀ (base off v : UInt64) (sz : Nat) (st : SvmState),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + 8 ≤ sz →
      AccMemUnchanged st (st.writeU64 (base + off) v) := by
    intro base off v sz st hSub hFit x hx
    have hHi := STACK_MEM_HI.toNat_lt
    have hNW : (base + off).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    exact mem_writeU64_outside_span st (base + off) x v hNW fun hin => hx (hStackWrite base off 8 sz hSub hFit (by decide) x hin)
  have hStackStore8 : ∀ (base off : UInt64) (v : UInt8) (sz : Nat) (st : SvmState),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + 1 ≤ sz →
      AccMemUnchanged st (st.writeU8 (base + off) v) := by
    intro base off v sz st hSub hFit x hx
    exact mem_writeU8_outside st (base + off) x v fun hin => hx (hStackWrite base off 1 sz hSub hFit (by decide) x hin)
  have h8u : (8 : UInt64).toNat = 8 := rfl
  have h40u : (40 : UInt64).toNat = 40 := rfl
  have hAlign8  : ((8  : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8  := by decide
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [bind_ok_iff] at hR30; rcases hR30 with ⟨mktArr, sM1, hAl1, hR31⟩
  rw [stackAlloc_ok_iff] at hAl1; rcases hAl1 with ⟨hMktArrEq, hsM1⟩; rw [hAlign8] at hMktArrEq
  have hGePre8 : (8 : UInt64).toNat ≤ sPre.stackSp.toNat := by have := hSpPre.1; omega
  have hMktArr8 : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat := by
    rw [hMktArrEq, u64_sub_toNat_noWrap hGePre8, h8u]; have := hSpPre.1; have := hSpPre.2; omega
  rw [bind_ok_iff] at hR31; rcases hR31 with ⟨_, sM2, hStM0, hR32⟩; rw [storeU64_ok_iff] at hStM0
  rw [bind_ok_iff] at hR32; rcases hR32 with ⟨freshCtx, sF0, hAl2, hR33⟩
  rw [stackAlloc_ok_iff] at hAl2; rcases hAl2 with ⟨hFreshEq, hsF0⟩; rw [hAlign40] at hFreshEq
  have hSpM2 : StackRoom sM2 4088 := by
    have hEqSp : sM2.stackSp = sPre.stackSp - 8 := by rw [hStM0, hsM1]; simp only [writeU64_stackSp]; exact hMktArrEq
    exact ⟨by rw [hEqSp, u64_sub_toNat_noWrap hGePre8, h8u]; have := hSpPre.1; omega,
           by rw [hEqSp, u64_sub_toNat_noWrap hGePre8, h8u]; have := hSpPre.2; omega⟩
  have hGeM2_40 : (40 : UInt64).toNat ≤ sM2.stackSp.toNat := by have := hSpM2.1; omega
  have hFresh40 : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [hFreshEq, u64_sub_toNat_noWrap hGeM2_40, h40u]; have := hSpM2.1; have := hSpM2.2; omega
  rw [bind_ok_iff] at hR33; rcases hR33 with ⟨_, sF1, hStF0, hR34⟩; rw [storeU64_ok_iff] at hStF0
  rw [bind_ok_iff] at hR34; rcases hR34 with ⟨_, sF2, hStF1, hR35⟩; rw [storeU64_ok_iff] at hStF1
  rw [bind_ok_iff] at hR35; rcases hR35 with ⟨_, sF3, hStF2, hR36⟩; rw [storeU64_ok_iff] at hStF2
  rw [bind_ok_iff] at hR36; rcases hR36 with ⟨_, sF4, hStF3, hR37⟩; rw [storeU64_ok_iff] at hStF3
  rw [bind_ok_iff] at hR37; rcases hR37 with ⟨_, sF5, hStF4, hR38⟩; rw [storeU64_ok_iff] at hStF4
  rw [bind_ok_iff] at hR38; rcases hR38 with ⟨args, sA0, hAl3, hR39⟩
  rw [stackAlloc_ok_iff] at hAl3; rcases hAl3 with ⟨hArgsEq, hsA0⟩; rw [hAlign40] at hArgsEq
  have hSpF5 : StackRoom sF5 4048 := by
    have hEqSp : sF5.stackSp = sM2.stackSp - 40 := by
      rw [hStF4, hStF3, hStF2, hStF1, hStF0, hsF0]; simp only [writeU64_stackSp]; exact hFreshEq
    exact ⟨by rw [hEqSp, u64_sub_toNat_noWrap hGeM2_40, h40u]; have := hSpM2.1; omega,
           by rw [hEqSp, u64_sub_toNat_noWrap hGeM2_40, h40u]; have := hSpM2.2; omega⟩
  have hGeF5_40 : (40 : UInt64).toNat ≤ sF5.stackSp.toNat := by have := hSpF5.1; omega
  have hArgs40 : args.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [hArgsEq, u64_sub_toNat_noWrap hGeF5_40, h40u]; have := hSpF5.1; have := hSpF5.2; omega
  rw [bind_ok_iff] at hR39; rcases hR39 with ⟨_, sA1, hStA0, hR40⟩; rw [storeU64_ok_iff] at hStA0
  rw [bind_ok_iff] at hR40; rcases hR40 with ⟨_, sA2, hStA1, hR41⟩; rw [storeU64_ok_iff] at hStA1
  rw [bind_ok_iff] at hR41; rcases hR41 with ⟨_, sA3, hStA2, hR42⟩; rw [storeU8_ok_iff] at hStA2
  rw [bind_ok_iff] at hR42; rcases hR42 with ⟨_, sA4, hStA3, hR43⟩; rw [storeU64_ok_iff] at hStA3
  rw [bind_ok_iff] at hR43; rcases hR43 with ⟨_, sA5, hStA4, hR44⟩; rw [storeU64_ok_iff] at hStA4
  rw [bind_ok_iff] at hR44; rcases hR44 with ⟨_, sArgs, hStA5, hCore⟩; rw [storeU64_ok_iff] at hStA5
  have hAccArgs : AccMemUnchanged sPre sArgs := by
    have h01 : AccMemUnchanged sPre sM1 := fun _ _ => by rw [hsM1]
    have h12 : AccMemUnchanged sM1 sM2 := by rw [hStM0]; exact hStackStore64 mktArr 0 _ 8 sM1 hMktArr8 (by decide)
    have h2f : AccMemUnchanged sM2 sF0 := fun _ _ => by rw [hsF0]
    have hf1 : AccMemUnchanged sF0 sF1 := by rw [hStF0]; exact hStackStore64 freshCtx 0 _ 40 sF0 hFresh40 (by decide)
    have hf2 : AccMemUnchanged sF1 sF2 := by rw [hStF1]; exact hStackStore64 freshCtx 8 _ 40 sF1 hFresh40 (by decide)
    have hf3 : AccMemUnchanged sF2 sF3 := by rw [hStF2]; exact hStackStore64 freshCtx 16 _ 40 sF2 hFresh40 (by decide)
    have hf4 : AccMemUnchanged sF3 sF4 := by rw [hStF3]; exact hStackStore64 freshCtx 24 _ 40 sF3 hFresh40 (by decide)
    have hf5 : AccMemUnchanged sF4 sF5 := by rw [hStF4]; exact hStackStore64 freshCtx 32 _ 40 sF4 hFresh40 (by decide)
    have h5a : AccMemUnchanged sF5 sA0 := fun _ _ => by rw [hsA0]
    have ha1 : AccMemUnchanged sA0 sA1 := by rw [hStA0]; exact hStackStore64 args 0 _ 40 sA0 hArgs40 (by decide)
    have ha2 : AccMemUnchanged sA1 sA2 := by rw [hStA1]; exact hStackStore64 args 8 _ 40 sA1 hArgs40 (by decide)
    have ha3 : AccMemUnchanged sA2 sA3 := by rw [hStA2]; exact hStackStore8 args 9 _ 40 sA2 hArgs40 (by decide)
    have ha4 : AccMemUnchanged sA3 sA4 := by rw [hStA3]; exact hStackStore64 args 16 _ 40 sA3 hArgs40 (by decide)
    have ha5 : AccMemUnchanged sA4 sA5 := by rw [hStA4]; exact hStackStore64 args 24 _ 40 sA4 hArgs40 (by decide)
    have ha6 : AccMemUnchanged sA5 sArgs := by rw [hStA5]; exact hStackStore64 args 32 _ 40 sA5 hArgs40 (by decide)
    exact (((((((((((((h01.trans h12).trans h2f).trans hf1).trans hf2).trans hf3).trans hf4).trans hf5).trans h5a).trans ha1).trans ha2).trans ha3).trans ha4).trans ha5).trans ha6
  have hSpArgs : StackRoom sArgs 4008 := by
    have hEqSp : sArgs.stackSp = sF5.stackSp - 40 := by
      rw [hStA5, hStA4, hStA3, hStA2, hStA1, hStA0, hsA0]; simp only [writeU64_stackSp, writeU8_stackSp]; exact hArgsEq
    exact ⟨by rw [hEqSp, u64_sub_toNat_noWrap hGeF5_40, h40u]; have := hSpF5.1; omega,
           by rw [hEqSp, u64_sub_toNat_noWrap hGeF5_40, h40u]; have := hSpF5.2; omega⟩
  have hArgsNW : ∀ o : UInt64, o.toNat + 8 ≤ 40 → (args + o).toNat = args.toNat + o.toNat ∧ (args + o).toNat + 8 ≤ 2 ^ 64 := by
    intro o ho; have hHi := STACK_MEM_HI.toNat_lt
    have h1 : (args + o).toNat = args.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact ⟨h1, by omega⟩
  have hArgsDisj : ∀ o1 w1 o2 w2 : UInt64, o1.toNat + w1.toNat ≤ 40 → o2.toNat + w2.toNat ≤ 40 →
      (o1.toNat + w1.toNat ≤ o2.toNat ∨ o2.toNat + w2.toNat ≤ o1.toNat) →
      ∀ x, inSpan (args + o1) w1 x → ¬ inSpan (args + o2) w2 x := by
    intro o1 w1 o2 w2 h1 h2 hd x hx1 hx2
    have hHi := STACK_MEM_HI.toNat_lt
    have ha1 : (args + o1).toNat = args.toNat + o1.toNat := u64_add_toNat_noWrap (by omega)
    have ha2 : (args + o2).toNat = args.toNat + o2.toNat := u64_add_toNat_noWrap (by omega)
    unfold inSpan at hx1 hx2; rw [ha1] at hx1; rw [ha2] at hx2; omega
  have hArgsQty : sArgs.readU64 (args + 16) = qty := by
    have hEq := readU64_eq_of_memEqRange (s1 := sArgs) (s2 := sA4) (hArgsNW 16 (by decide)).2 fun x hx => by
      rw [hStA5, mem_writeU64_outside_span _ _ x _ (hArgsNW 32 (by decide)).2 (hArgsDisj 16 8 32 8 (by decide) (by decide) (by decide) x hx),
          hStA4, mem_writeU64_outside_span _ _ x _ (hArgsNW 24 (by decide)).2 (hArgsDisj 16 8 24 8 (by decide) (by decide) (by decide) x hx)]
    rw [hEq, hStA3, SvmState.readU64_writeU64_same]
  have hArgsExec : sArgs.readU64 (args + 24) = execPrice := by
    have hEq := readU64_eq_of_memEqRange (s1 := sArgs) (s2 := sA5) (hArgsNW 24 (by decide)).2 fun x hx => by
      rw [hStA5, mem_writeU64_outside_span _ _ x _ (hArgsNW 32 (by decide)).2 (hArgsDisj 24 8 32 8 (by decide) (by decide) (by decide) x hx)]
    rw [hEq, hStA4, SvmState.readU64_writeU64_same]
  have hArgsAllow : sArgs.readU8 (args + 9) = 1 := by
    change sArgs.mem (args + 9) = 1
    rw [hStA5, mem_writeU64_outside_span _ _ _ _ (hArgsNW 32 (by decide)).2 (hArgsDisj 9 1 32 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
        hStA4, mem_writeU64_outside_span _ _ _ _ (hArgsNW 24 (by decide)).2 (hArgsDisj 9 1 24 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
        hStA3, mem_writeU64_outside_span _ _ _ _ (hArgsNW 16 (by decide)).2 (hArgsDisj 9 1 16 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
        hStA2, mem_writeU8_same]
  have hArgsMode : sArgs.readU8 (args + 8) = mode := by
    have hEq : sArgs.readU8 (args + 8) = sA2.readU8 (args + 8) := by
      change sArgs.mem (args + 8) = sA2.mem (args + 8)
      rw [hStA5, mem_writeU64_outside_span _ _ _ _ (hArgsNW 32 (by decide)).2 (hArgsDisj 8 1 32 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
          hStA4, mem_writeU64_outside_span _ _ _ _ (hArgsNW 24 (by decide)).2 (hArgsDisj 8 1 24 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
          hStA3, mem_writeU64_outside_span _ _ _ _ (hArgsNW 16 (by decide)).2 (hArgsDisj 8 1 16 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
          hStA2, mem_writeU8_ne _ _ _ _ fun hEq' => hArgsDisj 8 1 9 1 (by decide) (by decide) (by decide) _ (inSpan_self_one _) (by rw [← hEq']; exact inSpan_self_one _)]
    rw [hEq, hStA1, readU8_writeU64_same_b sA1 (args + 8) mode.toUInt64 (hArgsNW 8 (by decide)).2]
    exact UInt8.toNat_inj.mp (by rw [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt mode.toNat_lt])
  have hMktEqArgs : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sArgs.readU64 (mData + o) = sPre.readU64 (mData + o) := fun o ho =>
    hmV.memEqOutside_readU64 ho (memEqOutside_weaken hAccArgs fun _ h => Or.inl h) (fun _ _ h => h)
  have hCapEqArgs : svmMktOpenSpreadCapBps mData sArgs = svmMktOpenSpreadCapBps mData sPre := by
    unfold svmMktOpenSpreadCapBps
    rw [hMktEqArgs MktOff.imBps (by decide), hMktEqArgs MktOff.mmBps (by decide)]
  have hPostArgs : TradeCorePost dData mData fLData fSData 2232 mode qty.toNat execPrice.toNat 1 sArgs sPost := by
    by_cases hM4 : (mode == 4) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hM4)] at hCore
      have hM4Eq : mode = 4 := beq_iff_eq.mp hM4
      have hPost := kernel_tradeNettedCore_spec dData mData fLData fSData args sArgs sPost
        hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS (hSpArgs.mono (by omega)) hCore
      rw [hArgsQty, hArgsExec, hArgsAllow] at hPost
      rw [hM4Eq]; exact hPost
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hM4)] at hCore
      have hPost := kernel_tradeCore_spec dData mData fLData fSData args sArgs sPost
        hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS (hSpArgs.mono (by omega)) hCore
      rw [hArgsMode, hArgsQty, hArgsExec, hArgsAllow] at hPost
      exact hPost.mono (by omega)
  have hMemOut : memEqOutside sPost.mem sPre.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := by
    intro x hx
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
    exact (hPostArgs.core.memOut x hx).trans (hAccArgs x (by omega))
  refine ⟨hPostArgs.cap.1, by rw [← hExecVal]; exact hExecMax, hPostArgs.cap.2.1, hMemOut, fun hm => ?_⟩
  have hCl := hPostArgs.cap.2.2.1 (Or.inl hm)
  rw [hMktEqArgs MktOff.markPrice (by decide), hCapEqArgs, hExecVal] at hCl
  exact hCl

/-- **Proof A, Rule 4 (`Op 11` `handleTrade` Exec-Price Clamp & Cut 9a `openCapBps`)**:
    For EVERY succeeding `Program.handleTrade` transaction on `(c, metas, signers, ix)` directly
    on the pre-state `c` and post-state `commitTx c metas signers sPost`:
    - reads `(mode, qty, execPrice)` directly from `ix` bytes (`execPrice = 0` when `ix.size < 18`),
    - enforces `0 < qty`, `execPrice ≤ MAX_PRICE`, `mode ∈ {0,1,2,3,4}`, distinct portfolios `metas[2].key ≠ metas[4].key`,
      and both owner signers `metas[3].key, metas[5].key ∈ signers`,
    - preserves live market `metas[1]` (`markPrice, imBps, mmBps, maxMoveBps`) and pins Cut 9a
      `openCapBps = imBps - mmBps` (`issue20_openSpreadCapBps_bounds`),
    - clamps `|execPrice - markPrice| ≤ ⌊markPrice * openCapBps / 10_000⌋` whenever opening/increasing
      (`mode ∈ {0, 2, 3}`) with nonzero `execPrice`. -/
theorem proofA_op11_chain_trade_exec_price_exact
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    6 ≤ metas.length ∧ 10 ≤ ix.size ∧
    let mode := byteArrayRead ix 1
    let qty := byteArrayReadU64 ix 2
    let execPrice := if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0
    0 < qty.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
    (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
    ∀ (_h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
      (h3 : 3 < metas.length) (h4 : 4 < metas.length) (h5 : 5 < metas.length),
      (metas[2]'h2).key ≠ (metas[4]'h4).key ∧
      (metas[3]'h3).key ∈ signers ∧ (metas[5]'h5).key ∈ signers ∧
      ∃ mAcct1 mAcct2 : ChainAcct,
        c.accts (metas[1]'h1).key = some mAcct1 ∧
        (commitTx c metas signers sPost).accts (metas[1]'h1).key = some mAcct2 ∧
        isLiveMktAcct df.percProgId mAcct1 ∧ isLiveMktAcct df.percProgId mAcct2 ∧
        acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
        acctMktImBps mAcct2 = acctMktImBps mAcct1 ∧
        acctMktMmBps mAcct2 = acctMktMmBps mAcct1 ∧
        acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 ∧
        ((acctMktMmBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
          (acctMktOpenSpreadCapBps mAcct1).toNat =
            (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat ∧
          ((acctMktMmBps mAcct1).toNat + (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
            (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktOpenSpreadCapBps mAcct1).toNat ∧
            (acctMktMmBps mAcct1).toNat + (acctMktOpenSpreadCapBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat)) ∧
        ((mode = 0 ∨ mode = 2 ∨ mode = 3) → execPrice.toNat ≠ 0 →
          natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
            mulDivNat (acctMktMarkPrice mAcct1).toNat
              (acctMktOpenSpreadCapBps mAcct1).toNat BPS_DEN.toNat) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hProgIdEq : readPubkey sPre (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId :=
    serializeTx_progId_eq c metas signers ix df.percProgId hB
  unfold Program.handleTrade at hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ixSl, pidPtr⟩, sP0, hP0, hCall⟩
  obtain ⟨rfl, h6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv.parse6_ok hP0
  rw [txAccSpecs_length] at h6
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd0Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd1Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd2Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd3Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd4Ok, hCall⟩
  have hnd0 := nonDup_of_requireNonDup hB (by omega) hNd0Ok
  have hnd1 := nonDup_of_requireNonDup hB (by omega) hNd1Ok
  have hnd2 := nonDup_of_requireNonDup hB (by omega) hNd2Ok
  have hnd3 := nonDup_of_requireNonDup hB (by omega) hNd3Ok
  have hnd4 := nonDup_of_requireNonDup hB (by omega) hNd4Ok
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨ownerS, sRs, hRs, hCall⟩
  obtain ⟨hsRs, o5Idx, ho5Lt, _, hO5Eq, hndO5, ho5Key⟩ :=
    resolveDup_txAccSpecs_ok hB (progId := df.percProgId) (k := 5) (prev := 3) rfl (by omega) (by omega) hRs
  subst ownerS sRs
  have ⟨hIx10B, hCall⟩ := bind_require_ok hCall
  have hIx10 : 10 ≤ ix.size := by
    have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx10B)
    have h10n : (10 : UInt64).toNat = 10 := rfl
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    have hSz : (UInt64.ofNat ix.size).toNat = ix.size := by have := hB.2.2; exact UInt64.toNat_ofNat_of_lt' (by omega)
    rw [hSz, h10n] at hLe; exact hLe
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, hSig3Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, hSig5Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrt0Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrt1Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrt2Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrt4Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hCall with ⟨_, hNe24Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm0Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm1Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm2Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm4Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  have hSig3 := ((prog_requireSigner_ok_iff ..).mp hSig3Ok).1
  have hSig5 := ((prog_requireSigner_ok_iff ..).mp hSig5Ok).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (by omega) hnd1
    ((prog_requireWritable_ok_iff ..).mp hWrt1Ok).1
  have hK24 : (metas[2]'(by omega)).key ≠ (metas[4]'(by omega)).key := by
    have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd2
    have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd4
    have hNe := ((prog_requireKeyNe_ok_iff ..).mp hNe24Ok).1
    rw [hI2.2.2.2.1, hI4.2.2.2.1] at hNe; exact hNe
  have hInSig3 : (metas[3]'(by omega)).key ∈ signers :=
    (serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd3).2.2.2.2.2.2.2.1.mp hSig3
  have hInSig5 : (metas[5]'(by omega)).key ∈ signers := by
    rw [← ho5Key]
    exact (serializeTx_slot_info c metas signers ix df.percProgId hB ho5Lt hndO5).2.2.2.2.2.2.2.1.mp hSig5
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm0Ok with ⟨hOwn0, hLen0, hMag0, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm1Ok with ⟨hOwn1, hLen1, hMag1, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm2Ok with ⟨hOwn2, hLen2, hMag2, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm4Ok with ⟨hOwn4, hLen4, hMag4, _⟩
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd2
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd4
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSz64 : UInt64.size = 2 ^ 64 := rfl
  have hOr0 : (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = DexOff.size.toNat := by
    have h := congrArg UInt64.toNat (hI0.2.2.2.2.2.2.1.symm.trans hLen0)
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI0.2.1; omega)] at h
  have hOr1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = MktOff.size.toNat := by
    have h := congrArg UInt64.toNat (hI1.2.2.2.2.2.2.1.symm.trans hLen1)
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI1.2.1; omega)] at h
  have hOr2 : (c.acctOrEmpty (metas[2]'(by omega)).key).data.size = PflOff.size.toNat := by
    have h := congrArg UInt64.toNat (hI2.2.2.2.2.2.2.1.symm.trans hLen2)
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI2.2.1; omega)] at h
  have hOr4 : (c.acctOrEmpty (metas[4]'(by omega)).key).data.size = PflOff.size.toNat := by
    have h := congrArg UInt64.toNat (hI4.2.2.2.2.2.2.1.symm.trans hLen4)
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI4.2.1; omega)] at h
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; rw [h10k] at this; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; rw [h10k] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; rw [h10k] at this; omega)
  have hDP4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (by have := hI4.2.1; rw [h10k] at this; omega)
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) :=
    ⟨by rw [hDP0]; have := hI0.1; omega, by rw [hDP0]; have h := hI0.2.1; rw [hOr0] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) :=
    ⟨by rw [hDP1]; have := hI1.1; omega, by rw [hDP1]; have h := hI1.2.1; rw [hOr1] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hfLV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) :=
    ⟨by rw [hDP2]; have := hI2.1; omega, by rw [hDP2]; have h := hI2.2.1; rw [hOr2] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hfSV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) :=
    ⟨by rw [hDP4]; have := hI4.1; omega, by rw [hDP4]; have h := hI4.2.1; rw [hOr4] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hSpPre : StackRoom sPre 4096 := by unfold StackRoom; rw [hRes.1]; decide
  have hCore := op11_dispatch_core_step ACC_MEM_LO (accPtr ACC_MEM_LO specs 1) (accPtr ACC_MEM_LO specs 5)
    (afterAccsPtr ACC_MEM_LO specs + 8) (UInt64.ofNat ix.size) (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4))
    sPre sPost hdV hmV hfLV hfSV
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd0 hnd2 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd0 hnd4 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr4]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd1 hnd2 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd1 hnd4 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr4]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd2 hnd4 (by rw [hOr2]; exact Nat.le_refl _) (by rw [hOr4]; exact Nat.le_refl _))
    hSpPre hCall
  rcases hCore with ⟨hQtyPos, hExecMax, hModeValid, hMemOut, hClamp⟩
  have hIxMode : sPre.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = byteArrayRead ix 1 :=
    serializeTx_ix_readU8 c metas signers ix df.percProgId hB 1 (by omega)
  have hIxQty : sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 2) = byteArrayReadU64 ix 2 :=
    serializeTx_ix_readU64 c metas signers ix df.percProgId hB 2 (by omega)
  have hIx18Iff : (UInt64.ofNat ix.size >= 18) ↔ 18 ≤ ix.size := by
    have hSzIx : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)
    constructor
    · intro h; exact (UInt64.le_iff_toNat_le.mp h) |> fun h' => by rwa [hSzIx] at h'
    · intro h; exact UInt64.le_iff_toNat_le.mpr (by rw [hSzIx]; exact h)
  have hIxExec : (if UInt64.ofNat ix.size >= 18 then sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 10) else 0) =
      (if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0) := by
    by_cases h18 : 18 ≤ ix.size
    · have h18U : UInt64.ofNat ix.size >= 18 := hIx18Iff.mpr h18
      simp only [h18, h18U, ↓reduceIte]
      exact serializeTx_ix_readU64 c metas signers ix df.percProgId hB 10 (by omega)
    · have hn18U : ¬ (UInt64.ofNat ix.size >= 18) := fun h => h18 (hIx18Iff.mp h)
      simp only [h18, hn18U, ↓reduceIte]
  rw [hIxQty] at hQtyPos
  rw [hIxExec] at hExecMax
  rw [hIxMode] at hModeValid
  rw [hIxMode, hIxExec] at hClamp
  refine ⟨h6, hIx10, hQtyPos, hExecMax, hModeValid, fun h0 h1 h2 h3 h4 h5 => ⟨hK24, hInSig3, hInSig5, ?_⟩⟩
  have hPreM1 : ∃ mAcct1 : ChainAcct, c.accts (metas[1]'h1).key = some mAcct1 ∧ isLiveMktAcct df.percProgId mAcct1 := by
    have hMktSzPos : 0 < (c.acctOrEmpty (metas[1]'h1).key).data.size := by rw [hOr1]; decide
    obtain ⟨mAcct1, hm1⟩ : ∃ mAcct1 : ChainAcct, c.accts (metas[1]'h1).key = some mAcct1 := by
      cases hc : c.accts (metas[1]'h1).key with
      | none => exfalso; have : (c.acctOrEmpty (metas[1]'h1).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hc]; rfl
                omega
      | some a => exact ⟨a, rfl⟩
    have hOr1Eq : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
    have hm1Sz : mAcct1.data.size = MktOff.size.toNat := by rw [← hOr1Eq]; exact hOr1
    have hOwn1Eq : mAcct1.owner = df.percProgId := by
      unfold accOwner at hOwn1
      have := hI1.2.2.2.2.1; rw [hOr1Eq] at this; rw [← this, hOwn1, hProgIdEq]
    have hMag1Eq : acctMagic mAcct1 = MAGIC_MARKET := by
      have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h1 hnd1 (off := 0) (by rw [hOr1Eq, hm1Sz]; decide)
      rw [hOr1Eq] at hR; unfold acctMagic; rw [← hR]; simpa [u64_add_0] using hMag1
    exact ⟨mAcct1, hm1, hOwn1Eq, hm1Sz, hMag1Eq⟩
  rcases hPreM1 with ⟨mAcct1, hm1, hLiveM1⟩
  have hC2M := commitTx_writable_at_slot c metas signers sPost hWrt1 h1 rfl hnd1
  let mAcct2 := readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty (metas[1]'h1).key).executable
  have hDisjSlot1 : ∀ {i : Nat} (hi : i < metas.length) (_hne : i ≠ 1)
      (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) {sz : UInt64},
      sz.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size →
      ∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) sz x := fun hi _ hnd sz hsz x hxLo hxHi =>
    slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 hi hnd1 hnd hsz hxLo hxHi
  have hHdr1Eq : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat → sPost.mem x = sPre.mem x := fun x hxLo hxHi => by
    apply hMemOut x; rintro (hSt | hFt)
    · have := hI1.1; have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    · rcases hFt with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact hDisjSlot1 h0 (by decide) hnd0 (by rw [hOr0]; exact Nat.le_refl _) x hxLo hxHi (hdV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact hDisjSlot1 h0 (by decide) hnd0 (by rw [hOr0]; exact Nat.le_refl _) x hxLo hxHi (hdV.inSpan_sub (by decide) h)
      · exact hDisjSlot1 h0 (by decide) hnd0 (by rw [hOr0]; exact Nat.le_refl _) x hxLo hxHi (hdV.inSpan_sub (by decide) h)
      · exact hDisjSlot1 h0 (by decide) hnd0 (by rw [hOr0]; exact Nat.le_refl _) x hxLo hxHi (hdV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact hDisjSlot1 h2 (by decide) hnd2 (by rw [hOr2]; exact Nat.le_refl _) x hxLo hxHi (h.subset_pfl hfLV)
      · exact hDisjSlot1 h4 (by decide) hnd4 (by rw [hOr4]; exact Nat.le_refl _) x hxLo hxHi (h.subset_pfl hfSV)
  have hM2Own : mAcct2.owner = df.percProgId := by
    have h40n : ABI.accOwnerOffset.toNat = 40 := rfl
    have hOwnPtr : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 40 :=
      ownerPtr_toNat_of_lt (by have := hI1.2.1; rw [h10k] at this; omega)
    have hEqO := readPubkey_eq_of_mem_agree (by rw [hOwnPtr]; omega) fun x hx =>
      hHdr1Eq x (by unfold inSpanNat at hx; rw [hOwnPtr] at hx; omega) (by unfold inSpanNat at hx; rw [hOwnPtr] at hx; rw [hDP1]; omega)
    change readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) = df.percProgId
    unfold accOwner at hOwn1; dsimp only [specs] at hOwn1 hProgIdEq
    rw [hEqO, hOwn1, hProgIdEq]
  have hM2DL : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
    have h80n : ABI.accDataLenOffset.toNat = 80 := rfl
    have hDL : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hI1.2.1; rw [h10k] at this; omega) h80n
    have hEqDL := readU64_eq_of_mem_agree (by rw [hDL]; omega) fun x hx =>
      hHdr1Eq x (by unfold inSpanNat at hx; rw [hDL] at hx; omega) (by unfold inSpanNat at hx; rw [hDL] at hx; rw [hDP1]; omega)
    rw [hEqDL, hI1.2.2.2.2.2.2.1, hOr1, UInt64.toNat_ofNat_of_lt' (by decide)]
  have hM2Sz : mAcct2.data.size = MktOff.size.toNat := by
    have hS := readChainAcctFromSlot_size sPost (metas[1]'h1).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable
    change mAcct2.data.size = (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accDataLenOffset)).toNat at hS
    rw [hS, hM2DL]
  have hDisjDM := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by decide) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)
  have hDisjML := slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by decide) hnd1 hnd2 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hDisjMS := slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h4 (by decide) hnd1 hnd4 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr4]; exact Nat.le_refl _)
  have hM2Mag : acctMagic mAcct2 = MAGIC_MARKET := by
    unfold acctMagic
    have hR := readChainAcctFromSlot_readU32 sPost (metas[1]'h1).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable 0 (by rw [hM2DL]; decide) (by have := hI1.2.1; rw [h10k] at this; omega)
    change byteArrayReadU32 mAcct2.data 0 = sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) at hR
    have hEq32 : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) =
        sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) := by
      have hNW := (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
      refine readU32_eq_of_mem_agree hNW fun x hx => hMemOut x ?_
      have hxM4 : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) 4 x := by
        unfold inSpanNat at hx; rw [u64_add_0] at hx; unfold inSpan; have : (4 : UInt64).toNat = 4 := rfl; omega
      have hxM : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x :=
        hmV.inSpan_sub (off := 0) (w := 4) (by decide) (by simpa [u64_add_0] using hxM4)
      have hGe4 : ∀ {off : UInt64}, off.toNat + 8 ≤ MktOff.size.toNat → 4 ≤ off.toNat →
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + off) 8 x := fun {off} hFit hGe => by
        intro hIn
        unfold inSpan at hIn hxM4; have hN := (hmV.off_noWrap (off := off) (w := 8) hFit (by decide)).1
        have : (4 : UInt64).toNat = 4 := rfl; rw [hN] at hIn; omega
      rintro (hSt | hFt)
      · have := hmV.1; unfold inSpan at hxM; omega
      · rcases hFt with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hDisjDM hxM (hdV.inSpan_sub (by decide) h)
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact not_inSpan_of_spansDisjoint hDisjDM hxM (hdV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjDM hxM (hdV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjDM hxM (hdV.inSpan_sub (by decide) h)
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact not_inSpan_of_spansDisjoint hDisjML (h.subset_pfl hfLV) hxM
        · exact not_inSpan_of_spansDisjoint hDisjMS (h.subset_pfl hfSV) hxM
    rw [hR, hEq32]; simpa [u64_add_0] using hMag1
  have hPreMktRd : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + o) = byteArrayReadU64 mAcct1.data o.toNat :=
    fun o ho => slot_rdU64 (progId := df.percProgId) hB h1 hnd1 hm1 o (by rw [hLiveM1.2.1]; exact ho)
  have hPostMktRd : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 mAcct2.data o.toNat = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + o) := fun o ho => by
    have hR := readChainAcctFromSlot_readU64 sPost (metas[1]'h1).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable o.toNat (by rw [hM2DL]; exact ho) (by have := hI1.2.1; rw [h10k] at this; omega)
    simpa [UInt64.ofNat_toNat] using hR
  have hMpEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 :=
    (hPostMktRd MktOff.markPrice (by decide)).trans
      ((TradeCoreFootprint.preserves_mkt_readU64 hdV hmV hfLV hfSV hDisjDM hDisjML hDisjMS (by decide) (by decide) hMemOut).trans
        (hPreMktRd MktOff.markPrice (by decide)))
  have hImEq : acctMktImBps mAcct2 = acctMktImBps mAcct1 :=
    (hPostMktRd MktOff.imBps (by decide)).trans
      ((TradeCoreFootprint.preserves_mkt_readU64 hdV hmV hfLV hfSV hDisjDM hDisjML hDisjMS (by decide) (by decide) hMemOut).trans
        (hPreMktRd MktOff.imBps (by decide)))
  have hMmEq : acctMktMmBps mAcct2 = acctMktMmBps mAcct1 :=
    (hPostMktRd MktOff.mmBps (by decide)).trans
      ((TradeCoreFootprint.preserves_mkt_readU64 hdV hmV hfLV hfSV hDisjDM hDisjML hDisjMS (by decide) (by decide) hMemOut).trans
        (hPreMktRd MktOff.mmBps (by decide)))
  have hMaxMvEq : acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 :=
    (hPostMktRd MktOff.maxMoveBps (by decide)).trans
      ((TradeCoreFootprint.preserves_mkt_readU64 hdV hmV hfLV hfSV hDisjDM hDisjML hDisjMS (by decide) (by decide) hMemOut).trans
        (hPreMktRd MktOff.maxMoveBps (by decide)))
  refine ⟨mAcct1, mAcct2, hm1, hC2M, hLiveM1, ⟨hM2Own, hM2Sz, hM2Mag⟩, hMpEq, hImEq, hMmEq, hMaxMvEq, ?_, ?_⟩
  · intro hMmLe
    have hCapNat : (acctMktOpenSpreadCapBps mAcct1).toNat = (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat := by
      unfold acctMktOpenSpreadCapBps openExecSpreadCapBps
      exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hMmLe)
    refine ⟨hCapNat, fun hGap => ?_⟩
    rw [hCapNat]
    exact T7T8.issue20_openSpreadCapBps_bounds _ _ _ hGap
  · intro hm0 hEpNz
    have hPreCap : (svmMktOpenSpreadCapBps (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) sPre).toNat =
        (acctMktOpenSpreadCapBps mAcct1).toNat := by
      unfold svmMktOpenSpreadCapBps acctMktOpenSpreadCapBps openExecSpreadCapBps
      rw [hPreMktRd MktOff.imBps (by decide), hPreMktRd MktOff.mmBps (by decide)]; rfl
    have hC := hClamp hm0 hEpNz
    rwa [hPreMktRd MktOff.markPrice (by decide), hPreCap] at hC

private theorem op23_checkDistinctMkt_eq (mktArr mid j k : UInt64) (s s' : SvmState)
    (h : Program.checkDistinctMarketIdLoop mktArr mid j k s = .ok () s') : s' = s := by
  unfold Program.checkDistinctMarketIdLoop at h
  by_cases hj : j < k
  · simp only [hj, ↓reduceDIte] at h
    have h := bind_loadU64_ok (bind_loadU64_ok h)
    have ⟨_, h⟩ := bind_require_ok h
    exact op23_checkDistinctMkt_eq mktArr mid (j + 1) k s s' h
  · simp only [hj, ↓reduceDIte] at h
    rw [pure_ok_iff] at h; exact h.2
termination_by (k.toNat - j.toNat)
decreasing_by
  have hlt : j.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hj
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)]
  omega

private theorem op23_prepLoop_rule4_spec
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (dex pidPtr ixPtr mktArr reqBuf ctxBuf k curSlot : Ptr)
    (hK : k.toNat ≤ 8) (hLen : 6 + k.toNat ≤ metas.length)
    (hMktArrLo : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hReqBufLo : reqBuf.toNat + 416 ≤ STACK_MEM_HI.toNat)
    (hCtxLo : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hDisjCM : ctxBuf.toNat + 56 ≤ mktArr.toNat ∨ mktArr.toNat + 64 ≤ ctxBuf.toNat)
    (hDisjCR : ctxBuf.toNat + 56 ≤ reqBuf.toNat ∨ reqBuf.toNat + 416 ≤ ctxBuf.toNat)
    (hDisjMR : mktArr.toNat + 64 ≤ reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ mktArr.toNat)
    (i : UInt64) (hi : i.toNat ≤ k.toNat)
    (ret : Ptr) (s s' : SvmState)
    (hAccEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (serializeTx c metas signers ix progId).mem x)
    (hCtx0 : s.readU64 (ctxBuf + 0) = AccountView.keyPtr dex)
    (hCtx8 : s.readU64 (ctxBuf + 8) = pidPtr)
    (hCtx16 : s.readU64 (ctxBuf + 16) = ixPtr)
    (hCtx24 : s.readU64 (ctxBuf + 24) = mktArr)
    (hCtx32 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx40 : s.readU64 (ctxBuf + 40) = k)
    (hCtx48 : s.readU64 (ctxBuf + 48) = curSlot)
    (hIxOk : ACC_MEM_LO.toNat ≤ ixPtr.toNat ∧ ixPtr.toNat + 2 + k.toNat * 18 < 2 ^ 64)
    (hProgOk : ACC_MEM_LO.toNat ≤ pidPtr.toNat ∧ pidPtr.toNat + 32 ≤ 2 ^ 64)
    (hDexOk : ACC_MEM_LO.toNat ≤ dex.toNat ∧ dex.toNat + 88 ≤ 2 ^ 64)
    (hPrev : ∀ j0 : Nat, j0 < i.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j0))
    (hok : Program.prepMatcherOffersLoop (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i.toNat)) ctxBuf i s = .ok ret s') :
    ret = accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + k.toNat) ∧
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    AccMemUnchanged s s' ∧
    (∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) →
      (x.toNat < mktArr.toNat + i.toNat * 8 ∨ mktArr.toNat + 64 ≤ x.toNat) → s'.mem x = s.mem x) ∧
    (∀ x : UInt64, ctxBuf.toNat ≤ x.toNat → x.toNat < ctxBuf.toNat + 56 → s'.mem x = s.mem x) ∧
    (∀ (j : Nat) (_hj1 : i.toNat ≤ j) (hj2 : j < k.toNat),
      let sOrig := serializeTx c metas signers ix progId
      let specs := txAccSpecs c metas signers
      let m := accPtr ACC_MEM_LO specs (6 + j)
      ((specs[6 + j]'(by rw [txAccSpecs_length]; omega)).isDup = false) ∧
      sOrig.mem (m + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey sOrig (AccountView.ownerPtr m) = readPubkey sOrig pidPtr ∧
      sOrig.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
      sOrig.readU32 (AccountView.dataPtr m + 0) = MAGIC_MARKET ∧
      s'.readU64 (mktArr + UInt64.ofNat (j * 8)) = m ∧
      (let mode := sOrig.readU8 (ixPtr + UInt64.ofNat (2 + j * 18))
       (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧
       0 < (sOrig.readU64 (ixPtr + UInt64.ofNat (2 + j * 18) + 2)).toNat)) := by
  let sOrig := serializeTx c metas signers ix progId
  let specs := txAccSpecs c metas signers
  have hv := hB.valid_input progId
  have hHiLt := STACK_MEM_HI.toNat_lt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold Program.prepMatcherOffersLoop at hok
  by_cases hLt8 : i < MAX_LEGS
  · simp only [hLt8, ↓reduceDIte] at hok
    have hok := bind_loadU64_ok hok; rw [hCtx40] at hok
    by_cases hLtK : i < k
    · simp only [hLtK, ↓reduceIte] at hok
      have hiLtK : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hLtK
      have hiM : 6 + i.toNat < metas.length := by omega
      let m := accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i.toNat)
      have hok := bind_loadU64_ok hok; rw [hCtx0] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx8] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx16] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx24] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx32] at hok
      have hok := bind_rawLoadU8_ok hok
      have ⟨hNdB, hok⟩ := bind_require_ok hok
      have hSlotLo : ACC_MEM_LO.toNat ≤ m.toNat := by
        dsimp only [m]
        rw [hv.accPtr_toNat (by rw [txAccSpecs_length]; omega)]; have := hv.aboveAccLo; omega
      have hNd : ((txAccSpecs c metas signers)[6 + i.toNat]'(by rw [txAccSpecs_length]; exact hiM)).isDup = false :=
        nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact hiM)
          (by rw [← hAccEq (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i.toNat)) (by dsimp only [m] at hSlotLo; exact hSlotLo)]
              exact beq_iff_eq.mp hNdB)
      have hInfoM := serializeTx_slot_info c metas signers ix progId hB hiM hNd
      have hmDefNat : m.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i.toNat)).toNat := rfl
      have hMktSz : MktOff.size.toNat = 464 := rfl
      have h464Le : MktOff.size.toNat ≤ (c.acctOrEmpty (metas[6 + i.toNat]'hiM).key).data.size ∨ True := Or.inr trivial
      have hEqRd64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → s.readU64 p = sOrig.readU64 p :=
        fun p h1 h2 => readU64_eq_of_mem_agree h2 fun x hx => hAccEq x (by unfold inSpanNat at hx; omega)
      have hEqPk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey s p = readPubkey sOrig p :=
        fun p h1 h2 => readPubkey_eq_of_mem_agree h2 fun x hx => hAccEq x (by unfold inSpanNat at hx; omega)
      rcases bind_pureM_ok (pureM_prog_requireWritable _) hok with ⟨_, hWrtOk, hok⟩
      have hWrtOrig : sOrig.mem (m + ABI.accIsWritableOffset) ≠ 0 := by
        have hW := ((prog_requireWritable_ok_iff ..).mp hWrtOk).1
        have h2 : (m + ABI.accIsWritableOffset).toNat = m.toNat + 2 :=
          ptr_add_nat ABI.accIsWritableOffset 2 (by rw [hmDefNat]; have := hInfoM.2.1; rw [hMax10k] at this; omega) rfl
        rwa [← hAccEq (m + ABI.accIsWritableOffset) (by omega)]
      rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hok with ⟨_, hCh, hok⟩
      rcases (prog_checkOwnedMagic_ok_iff ..).mp hCh with ⟨hOwnS, hLenS, hMagS, _⟩
      have hOwnPtr : (AccountView.ownerPtr m).toNat = m.toNat + 40 :=
        ownerPtr_toNat_of_lt (by rw [hmDefNat]; have := hInfoM.2.1; rw [hMax10k] at this; omega)
      have hDL80 : (m + ABI.accDataLenOffset).toNat = m.toNat + 80 :=
        ptr_add_nat ABI.accDataLenOffset 80 (by rw [hmDefNat]; have := hInfoM.2.1; rw [hMax10k] at this; omega) rfl
      have hOwnOrig : readPubkey sOrig (AccountView.ownerPtr m) = readPubkey sOrig pidPtr := by
        rw [← hEqPk (AccountView.ownerPtr m) (by omega) (by rw [hmDefNat] at hOwnPtr; have := hInfoM.2.1; rw [hMax10k] at this; omega)]
        exact hOwnS.trans (hEqPk _ hProgOk.1 hProgOk.2)
      have hLenOrig : sOrig.readU64 (m + ABI.accDataLenOffset) = MktOff.size := by
        rw [← hEqRd64 _ (by omega) (by rw [hmDefNat] at hDL80; have := hInfoM.2.1; rw [hMax10k] at this; omega)]; exact hLenS
      have hMagOrig : sOrig.readU32 (AccountView.dataPtr m + 0) = MAGIC_MARKET := by
        have hDP_m : (AccountView.dataPtr m).toNat = m.toNat + 88 :=
          dataPtr_toNat_of_lt (by rw [hmDefNat]; have := hInfoM.2.1; rw [hMax10k] at this; omega)
        rw [← readU32_eq_of_mem_agree (s1 := s) (s2 := sOrig) (by rw [u64_add_0, hDP_m, hmDefNat]; have := hInfoM.2.1; rw [hMax10k] at this; omega)
          fun x hx => hAccEq x (by unfold inSpanNat at hx; rw [u64_add_0, hDP_m] at hx; omega)]; exact hMagS
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, _, hok⟩
      have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sDist, hDistOk, hok⟩
      have hDistEq := op23_checkDistinctMkt_eq mktArr _ 0 i s sDist hDistOk
      subst sDist
      have hi8 : (i * 8).toNat = i.toNat * 8 := by
        rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hMktI : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by
        rw [u64_add_toNat_noWrap (by rw [hi8]; omega), hi8]
      have hMktNW : (mktArr + i * 8).toNat + 8 ≤ 2 ^ 64 := by rw [hMktI]; omega
      stepStore64 hok
      let s1 := s.writeU64 (mktArr + i * 8) m
      have mMktI : ∀ x : UInt64, ¬ inSpan (mktArr + i * 8) 8 x → s1.mem x = s.mem x := fun x hx =>
        mem_writeU64_outside_span _ _ x _ hMktNW hx
      have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have ⟨hModeQty, hok⟩ := bind_require_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have hi48 : (i * 48).toNat = i.toNat * 48 := by
        rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hROff : (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 := by
        have h32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 :=
          u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
        rw [u64_add_toNat_noWrap (by omega), h32, hi48]
      have hROffAdd : ∀ c : UInt64, c.toNat ≤ 48 →
          (reqBuf + 32 + i * 48 + c).toNat = reqBuf.toNat + 32 + i.toNat * 48 + c.toNat :=
        fun c hc => by rw [u64_add_toNat_noWrap (by omega), hROff]
      have hStoreU8 : ∀ (st : SvmState) (off : UInt64) (v : UInt8), off.toNat < 48 →
          let st' := st.writeU8 (reqBuf + 32 + i * 48 + off) v
          st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧
          ∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) → st'.mem x = st.mem x := by
        intro st off v hoff; refine ⟨rfl, rfl, fun x hx => ?_⟩
        exact mem_writeU8_ne _ _ x _ fun he => by
          have := congrArg UInt64.toNat he; rw [hROffAdd off (by omega)] at this; omega
      have hStoreU64 : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 48 →
          let st' := st.writeU64 (reqBuf + 32 + i * 48 + off) v
          st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧
          ∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) → st'.mem x = st.mem x := by
        intro st off v hoff
        have hNW : (reqBuf + 32 + i * 48 + off).toNat + 8 ≤ 2 ^ 64 := by rw [hROffAdd off (by omega)]; omega
        refine ⟨rfl, rfl, fun x hx => mem_writeU64_outside_span _ _ x _ hNW fun hin => ?_⟩
        unfold inSpan at hin; rw [hROffAdd off (by omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hs2, hok⟩; rw [storeU8_ok_iff] at hs2
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hs3, hok⟩; rw [storeU8_ok_iff] at hs3
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hs4, hok⟩; rw [storeU8_ok_iff] at hs4
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s5, hs5, hok⟩; rw [storeU64_ok_iff] at hs5
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s6, hs6, hok⟩; rw [storeU64_ok_iff] at hs6
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s7, hs7, hok⟩; rw [storeU64_ok_iff] at hs7
      have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s8, hs8, hok⟩; rw [storeU64_ok_iff] at hs8
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s9, hs9, hok⟩; rw [storeU64_ok_iff] at hs9
      have hR8_0 := hStoreU8 s1 0
      have hR8_1 := hStoreU8 s2 1
      have hR8_2 := hStoreU8 s3 2
      have hR64_8 := hStoreU64 s4 8
      have hR64_16 := hStoreU64 s5 16
      have hR64_24 := hStoreU64 s6 24
      have hR64_32 := hStoreU64 s7 32
      have hR64_40 := hStoreU64 s8 40
      have hS9Frame : ∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) → s9.mem x = s1.mem x := fun x hx => by
        rw [hs9, (hR64_40 _ (by decide)).2.2 x hx, hs8, (hR64_32 _ (by decide)).2.2 x hx,
            hs7, (hR64_24 _ (by decide)).2.2 x hx, hs6, (hR64_16 _ (by decide)).2.2 x hx,
            hs5, (hR64_8 _ (by decide)).2.2 x hx, hs4, (hR8_2 _ (by decide)).2.2 x hx,
            hs3, (hR8_1 _ (by decide)).2.2 x hx, hs2, (hR8_0 _ (by decide)).2.2 x hx]
      have hS9Sp : s9.stackSp = s.stackSp := by rw [hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]; rfl
      have hS9Cpi : s9.cpiHandler = s.cpiHandler := by rw [hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]; rfl
      have mMktI_out : ∀ x : UInt64, (x.toNat < mktArr.toNat + i.toNat * 8 ∨ mktArr.toNat + i.toNat * 8 + 8 ≤ x.toNat) →
          s1.mem x = s.mem x := fun x hx => mMktI x fun hin => by unfold inSpan at hin; rw [hMktI] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
      have hS9Acc : AccMemUnchanged s s9 := fun x hx => by
        rw [hS9Frame x (Or.inr (by omega)), mMktI_out x (Or.inr (by omega))]
      have hS9Orig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s9.mem x = sOrig.mem x := fun x hx =>
        (hS9Acc x (by omega)).trans (hAccEq x hx)
      rw [bind_ok_iff] at hok; rcases hok with ⟨nxt, s10, hNxt, hok⟩
      have hs10 : s10 = s9 := PureM.nextCursor m s9 nxt s10 hNxt
      subst s10
      have hNxtEq : nxt = accPtr ACC_MEM_LO specs (6 + (i + 1).toNat) := by
        have hNxtOrig : AccountView.nextCursor m sOrig = .ok (accPtr ACC_MEM_LO specs (6 + i.toNat + 1)) sOrig :=
          hv.nextCursor_at (k := 6 + i.toNat) (by rw [txAccSpecs_length]; exact hiM)
        rw [nextCursor_ok_iff] at hNxt hNxtOrig
        have hEqU8 : s9.readU8 m = sOrig.readU8 m := hS9Orig m hSlotLo
        have hEqDL : s9.readU64 (m + ABI.accDataLenOffset) = sOrig.readU64 (m + ABI.accDataLenOffset) :=
          readU64_eq_of_mem_agree (by rw [hDL80]; omega) fun x hx => hS9Orig x (by unfold inSpanNat at hx; rw [hDL80] at hx; omega)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
        rw [hi1, ← Nat.add_assoc, hNxt.2, hEqU8, hEqDL, ← hNxtOrig.2]
      subst hNxtEq
      have hS9Ctx : ∀ x : UInt64, ctxBuf.toNat ≤ x.toNat → x.toNat < ctxBuf.toNat + 56 → s9.mem x = s.mem x := fun x hx1 hx2 => by
        rw [hS9Frame x (by rcases hDisjCR with h | h <;> omega),
            mMktI_out x (by rcases hDisjCM with h | h <;> omega)]
      have hCtxRd : ∀ o : UInt64, o.toNat + 8 ≤ 56 → s9.readU64 (ctxBuf + o) = s.readU64 (ctxBuf + o) := fun o ho =>
        readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx =>
          hS9Ctx x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by omega)] at hx; omega)
            (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by omega)] at hx; omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      have hOf : UInt64.ofNat (i.toNat * 8) = i * 8 :=
        UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hi8])
      have hPrev9 : ∀ j0 : Nat, j0 < (i + 1).toNat →
          s9.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = accPtr ACC_MEM_LO specs (6 + j0) := fun j0 hj0 => by
        by_cases hEqJ : j0 = i.toNat
        · subst hEqJ
          have hRd9 : s9.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = s1.readU64 (mktArr + i * 8) := by
            rw [hOf]; apply readU64_eq_of_mem_agree hMktNW; intro x hx
            exact hS9Frame x (by unfold inSpanNat at hx; rw [hMktI] at hx; rcases hDisjMR with h | h <;> omega)
          exact hRd9.trans (by dsimp only [s1]; exact SvmState.readU64_writeU64_same _ _ _)
        · have hj0Lt : j0 < i.toNat := by omega
          have hRd9 : s9.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = s.readU64 (mktArr + UInt64.ofNat (j0 * 8)) := by
            have hA : (mktArr + UInt64.ofNat (j0 * 8)).toNat = mktArr.toNat + j0 * 8 := u64_add_ofNat_toNat_noWrap (by omega)
            apply readU64_eq_of_mem_agree (by rw [hA]; omega); intro x hx
            unfold inSpanNat at hx; rw [hA] at hx
            rw [hS9Frame x (by rcases hDisjMR with h | h <;> omega), mMktI_out x (by omega)]
          exact hRd9.trans (hPrev j0 hj0Lt)
      have hRec := op23_prepLoop_rule4_spec hB dex pidPtr ixPtr mktArr reqBuf ctxBuf k curSlot
        hK hLen hMktArrLo hReqBufLo hCtxLo hDisjCM hDisjCR hDisjMR
        (i + 1) (by omega) ret s9 s' hS9Orig
        ((hCtxRd 0 (by decide)).trans hCtx0) ((hCtxRd 8 (by decide)).trans hCtx8)
        ((hCtxRd 16 (by decide)).trans hCtx16) ((hCtxRd 24 (by decide)).trans hCtx24)
        ((hCtxRd 32 (by decide)).trans hCtx32) ((hCtxRd 40 (by decide)).trans hCtx40)
        ((hCtxRd 48 (by decide)).trans hCtx48) hIxOk hProgOk hDexOk hPrev9 hok
      rcases hRec with ⟨hRet, hSpR, hCpR, hAccR, hReqR, hCtxR, hAllR⟩
      refine ⟨hRet, hSpR.trans hS9Sp, hCpR.trans hS9Cpi,
        fun x hx => (hAccR x hx).trans (hS9Acc x hx),
        fun x hx1 hx2 => (hReqR x hx1 (by rw [hi1]; omega)).trans ((hS9Frame x hx1).trans (mMktI_out x (by omega))),
        fun x hx1 hx2 => (hCtxR x hx1 hx2).trans (hS9Ctx x hx1 hx2),
        fun j hj1 hj2 => ?_⟩
      by_cases hEqJ : j = i.toNat
      · subst hEqJ
        have hMktEq : s'.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = m := by
          have hA : (mktArr + UInt64.ofNat (i.toNat * 8)).toNat = mktArr.toNat + i.toNat * 8 := u64_add_ofNat_toNat_noWrap (by omega)
          have hRd9 : s9.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = m := by
            rw [hOf]
            exact (readU64_eq_of_mem_agree hMktNW fun x hx =>
              hS9Frame x (by unfold inSpanNat at hx; rw [hMktI] at hx; rcases hDisjMR with h | h <;> omega)).trans
                (by dsimp only [s1]; exact SvmState.readU64_writeU64_same _ _ _)
          have hRdS' : s'.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = s9.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) :=
            readU64_eq_of_mem_agree (by rw [hA]; omega) fun x hx => by
              unfold inSpanNat at hx; rw [hA] at hx
              exact hReqR x (by rcases hDisjMR with h | h <;> omega) (Or.inl (by rw [hi1]; omega))
          exact hRdS'.trans hRd9
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hModeQty
        have hIxOff : (2 + i * 18).toNat = 2 + i.toNat * 18 := by
          have h18 : (i * 18).toNat = i.toNat * 18 := by
            rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega), show (2 : UInt64).toNat = 2 from rfl, h18]
        have hIxOf : UInt64.ofNat (2 + i.toNat * 18) = 2 + i * 18 :=
          UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hIxOff])
        have hModeOrig : sOrig.readU8 (ixPtr + UInt64.ofNat (2 + i.toNat * 18)) = s1.readU8 (ixPtr + (2 + i * 18)) := by
          rw [hIxOf]; unfold SvmState.readU8
          have hP : (ixPtr + (2 + i * 18)).toNat = ixPtr.toNat + 2 + i.toNat * 18 := by
            rw [u64_add_toNat_noWrap (by rw [hIxOff]; omega), hIxOff]; omega
          rw [mMktI_out _ (by omega), hAccEq _ (by omega)]
        have hQtyOrig : sOrig.readU64 (ixPtr + UInt64.ofNat (2 + i.toNat * 18) + 2) = s1.readU64 (ixPtr + (2 + i * 18 + 2)) := by
          rw [hIxOf, u64_add_assoc]
          have hA2 : (2 + i * 18 + 2).toNat = 2 + i.toNat * 18 + 2 := by
            rw [u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega), hIxOff, show (2 : UInt64).toNat = 2 from rfl]
          have hP : (ixPtr + (2 + i * 18 + 2)).toNat = ixPtr.toNat + 2 + i.toNat * 18 + 2 := by
            rw [u64_add_toNat_noWrap (by omega), hA2]; omega
          exact (readU64_eq_of_mem_agree (by rw [hP]; omega) fun x hx => by
            unfold inSpanNat at hx; rw [hP] at hx
            exact (hAccEq x (by omega)).symm.trans (mMktI_out x (by omega)).symm)
        refine ⟨hNd, hWrtOrig, hOwnOrig, hLenOrig, hMagOrig, hMktEq, ?_, ?_⟩
        · rw [hModeOrig]; rcases hModeQty.1 with (h0 | h1') | h4
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1')
          · exact Or.inr (Or.inr h4)
        · rw [hQtyOrig]; exact UInt64.lt_iff_toNat_lt.mp hModeQty.2
      · exact hAllR j (by rw [hi1]; omega) hj2
    · simp only [hLtK, ↓reduceIte, pure_ok_iff] at hok
      rcases hok with ⟨rfl, hs'⟩; subst s'
      have hEqIK : i.toNat = k.toNat := by
        have hNotLt : ¬ i.toNat < k.toNat := fun h => hLtK (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      rw [hEqIK]
      exact ⟨rfl, rfl, rfl, AccMemUnchanged.refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun j hj1 hj2 => by omega⟩
  · simp only [hLt8, ↓reduceDIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, hs'⟩; subst s'
    have hEqIK : i.toNat = k.toNat := by
      have hNotLt : ¬ i.toNat < 8 := fun h => hLt8 (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    rw [hEqIK]
    exact ⟨rfl, rfl, rfl, AccMemUnchanged.refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun j hj1 hj2 => by omega⟩
termination_by (MAX_LEGS.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hLt8
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have _hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem op23_cpi_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    (matcherProg matcherCtx extraAcc lpPfl reqPtr : Ptr) (packedMeta : UInt64) (s s' : SvmState)
    (hCpiEq : s.cpiHandler = hCpi)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNInfos : (packedMeta &&& 3) = 1 ∨ (packedMeta &&& 3) = 3)
    (hReqOp : s.mem reqPtr = 2) (hReqHi : s.stackSp.toNat ≤ reqPtr.toNat)
    (hNotSelf : readPubkey s (AccountView.keyPtr matcherProg) ≠ progId)
    (hMpOk : ACC_MEM_LO.toNat ≤ matcherProg.toNat ∧ matcherProg.toNat + 88 ≤ 2 ^ 64)
    (hMcOk : ACC_MEM_LO.toNat ≤ matcherCtx.toNat ∧
      matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hExtra3 : (packedMeta &&& 3) = 3 →
      ACC_MEM_LO.toNat ≤ extraAcc.toNat ∧ extraAcc.toNat + 88 ≤ 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ lpPfl.toNat ∧ lpPfl.toNat + 88 ≤ 2 ^ 64 ∧
      readPubkey s (AccountView.keyPtr extraAcc) ≠ readPubkey s (AccountView.keyPtr matcherCtx) ∧
      readPubkey s (AccountView.keyPtr lpPfl) ≠ readPubkey s (AccountView.keyPtr matcherCtx))
    (hok : Program.cpiCallMatcher matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s = .ok () s') :
    s'.stackSp = s.stackSp - 256 ∧
    (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = s.mem a) ∧
    (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ (matcherCtx.toNat + 40 ≤ a.toNat ∧
         a.toNat < matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) →
      s'.mem a = s.mem a) := by
  have hHiLt := STACK_MEM_HI.toNat_lt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold Program.cpiCallMatcher at hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨buf, s0, hAl, hok⟩
  rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨hBufEq, hs0⟩; subst s0
  have hAlign256 : ((256 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 256 := by decide
  rw [hAlign256] at hBufEq; subst hBufEq
  let buf : Ptr := s.stackSp - 256
  have hBufN : buf.toNat = s.stackSp.toNat - 256 := u64_sub_toNat_noWrap (by have : (256 : UInt64).toNat = 256 := rfl; omega)
  have hBOff : ∀ c : UInt64, c.toNat ≤ 256 → (buf + c).toNat = buf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hBAdd : ∀ a b : UInt64, a.toNat + b.toNat ≤ 256 → (buf + a + b).toNat = buf.toNat + a.toNat + b.toNat := by
    intro a b hab; rw [u64_add_assoc, hBOff (a + b) (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega
  have h40n : (40 : UInt64).toNat = 40 := rfl; have h88n : (88 : UInt64).toNat = 88 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  have h56n : (56 : UInt64).toNat = 56 := rfl; have h112n : (112 : UInt64).toNat = 112 := rfl
  have hB40 := hBOff 40 (by decide); have hB88 := hBOff 88 (by decide)
  have hB56 := hBAdd 40 16 (by decide); have hB72 := hBAdd 40 32 (by decide)
  have hB144 := hBAdd 88 56 (by decide); have hB200 := hBAdd 88 112 (by decide)
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hM0, hok⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hI0, hok⟩
  have hM0s := writeMeta_ok_spec (buf + 40) matcherCtx 1 0 _ s1 (by omega) hM0
  have hI0s := writeAccountInfo_ok_spec (buf + 88) matcherCtx s1 s2 (by omega) hI0
  have h2Out : ∀ x : UInt64, x.toNat < buf.toNat + 40 ∨ buf.toNat + 50 ≤ x.toNat ∧ x.toNat < buf.toNat + 88 ∨ buf.toNat + 139 ≤ x.toNat → s2.mem x = s.mem x :=
    fun x hx => (hI0s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (hM0s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega))
  have hTail : ∀ (nInfos : UInt64) (sMid : SvmState),
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sMid.mem x = s.mem x) →
      sMid.stackSp = buf → sMid.cpiHandler = hCpi →
      (∀ c : UInt64, c.toNat + 8 ≤ 51 → memReadU64 sMid.mem (buf + 88 + c) = s2.readU64 (buf + 88 + c)) →
      sMid.readU64 buf = AccountView.keyPtr matcherProg →
      sMid.readU64 (buf + 8) = buf + 40 → sMid.readU64 (buf + 16) = nInfos → sMid.readU64 (buf + 24) = reqPtr →
      (let inv := decodeCpiInvocation sMid.mem buf (buf + 88) nInfos 0 0 sMid.callerProgramId sMid.txDataAllocated
       (∀ idx info, cpiCalleeIsSigner sMid.mem inv idx info = false) ∧
       (∀ info ∈ inv.infos, cpiMetaAllowsWrite sMid.mem inv info = true →
         info = { infoPtr := buf + 88, keyPtr := memReadU64 sMid.mem (buf + 88),
                  lamportsPtr := memReadU64 sMid.mem (buf + 88 + 8), dataLen := memReadU64 sMid.mem (buf + 88 + 16),
                  dataPtr := memReadU64 sMid.mem (buf + 88 + 24), ownerPtr := memReadU64 sMid.mem (buf + 88 + 32),
                  isSigner := sMid.mem (buf + 88 + 48) != 0, isWritable := sMid.mem (buf + 88 + 49) != 0 })) →
      sysInvokeSignedC buf (buf + 88) nInfos 0 0 sMid = .ok 0 s' →
      s'.stackSp = s.stackSp - 256 ∧
      (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = s.mem a) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ (matcherCtx.toNat + 40 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) →
        s'.mem a = s.mem a) := by
    intro nInfos sMid hMidOut hMidSp hMidCpi hMidI0Rd64 hIx0 hIx8 hIx16 hIx24 ⟨hNoSig, hOnlyWrt⟩ hSys
    let inv := decodeCpiInvocation sMid.mem buf (buf + 88) nInfos 0 0 sMid.callerProgramId sMid.txDataAllocated
    have hInvProg : inv.progKeyPtr = AccountView.keyPtr matcherProg := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIx0
    have hInvDP : inv.dataPtr = reqPtr := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIx24
    have hNe1 : sMid.mem inv.dataPtr ≠ 1 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have hNe18 : sMid.mem inv.dataPtr ≠ 18 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have hDL80n : ABI.accDataLenOffset.toNat = 80 := rfl
    have hMidMcDL : sMid.readU64 (matcherCtx + ABI.accDataLenOffset) = s.readU64 (matcherCtx + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx =>
        hMidOut x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by omega)] at hx; omega)
    have hMpEq : readPubkey sMid (AccountView.keyPtr matcherProg) = readPubkey s (AccountView.keyPtr matcherProg) := by
      have hKp := keyPtr_toNat_of_lt (a := matcherProg) (by omega)
      exact readPubkey_eq_of_mem_agree (by omega) fun x hx => hMidOut x (by unfold inSpanNat at hx; omega)
    have hF := cpiPolicyAgave_single_writable_no_signer_frame hPol hMidCpi hSys hInvProg hNe1 hNe18 hNoSig
      (by rw [hMpEq]; exact hNotSelf) hOnlyWrt
      (by exact (hMidI0Rd64 32 (by decide)).trans hI0s.2.2.2.2.2.2.2.2.1)
      (by exact (hMidI0Rd64 8 (by decide)).trans hI0s.2.2.2.2.2.1)
      (by rw [hMidI0Rd64 16 (by decide), hI0s.2.2.2.2.2.2.1, hMidMcDL]
          exact readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by omega)]; omega)
            fun x hx => hM0s.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; rw [hB40]; rw [u64_add_toNat_noWrap (by omega)] at hx; omega))
      (by exact (hMidI0Rd64 24 (by decide)).trans hI0s.2.2.2.2.2.2.2.1)
      (callerStackHi := s.stackSp) (by dsimp only; omega) (by omega) hMcOk.1 (by rw [hMidMcDL]; exact hMcOk.2)
    rw [hMidSp, hMidMcDL] at hF
    exact ⟨hF.2.2.1, fun a ha1 ha2 => (hF.2.2.2.1 a ha1 ha2).trans (hMidOut a ha1),
      fun a ha1 ha2 => (hF.2.2.2.2 a ha1 ha2).trans (hMidOut a (by omega))⟩
  rcases hNInfos with hN1 | hN3
  · rw [hN1] at hok
    rw [ite_eq_right (fun h => absurd h (by decide : ¬ ((1 : UInt64) ≥ 2)))] at hok; dsimp only at hok
    rw [ite_eq_right (fun h => absurd h (by decide : ¬ ((1 : UInt64) == 3) = true))] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sMid, hIx, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨rc, sSys, hSys, hReq⟩
    rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, hs'⟩; subst sSys; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
    have hIxs := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) 1 reqPtr (packedMeta >>> 8) s2 sMid (by omega) hIx
    have hM0Sig : sMid.mem (buf + 40 + 9) = 0 := by
      have hB49 := hBAdd 40 9 (by decide); have : (9 : UInt64).toNat = 9 := rfl
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM0s.2.2.2.2.2.2.1
    apply hTail 1 sMid
      (fun x hx => (hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (h2Out x (Or.inr (Or.inr (by omega)))))
      (hIxs.1.trans (hI0s.1.trans hM0s.1)) ((hIxs.2.1.trans (hI0s.2.1.trans hM0s.2.1)).trans hCpiEq)
      (fun c hc => by
        rw [memReadU64_eq_readU64]; apply readU64_eq_of_mem_agree (by rw [hBAdd 88 c (by omega)]; omega); intro x hx
        exact hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; rw [hBAdd 88 c (by omega)] at hx; omega))
      hIxs.2.2.2.2.1 hIxs.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.2.1 ⟨?_, ?_⟩ hSys
    · intro idx info; unfold cpiCalleeIsSigner
      have hMP : (decodeCpiInvocation sMid.mem buf (buf + 88) 1 0 0 sMid.callerProgramId sMid.txDataAllocated).metasPtr = buf + 40 := by
        dsimp only [decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.1
      have hML : (decodeCpiInvocation sMid.mem buf (buf + 88) 1 0 0 sMid.callerProgramId sMid.txDataAllocated).metasLen = 1 := by
        dsimp only [decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.1
      split; · rfl
      · rw [hMP, hML, show (1 : UInt64).toNat = 1 from rfl]; unfold decodeCpiMetas decodeCpiMetas
        cases idx with | zero => simp [hM0Sig] | succ _ => rfl
    · intro info hMem _; dsimp only [decodeCpiInvocation] at hMem
      rw [show (1 : UInt64).toNat = 1 from rfl] at hMem; unfold decodeCpiInfos decodeCpiInfos at hMem
      exact List.mem_singleton.mp hMem
  · have ⟨hExLo, hExNW, hLpLo, hLpNW, hExNe, hLpNe⟩ := hExtra3 hN3
    rw [hN3] at hok; simp only [show (3 : UInt64) ≥ 2 by decide, show ((3 : UInt64) == 3) = true by decide, ↓reduceIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hM1, hok⟩; rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hI1, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s5, hM2, hok⟩; rw [bind_ok_iff] at hok; rcases hok with ⟨_, s6, hI2, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sMid, hIx, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨rc, sSys, hSys, hReq⟩
    rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, hs'⟩; subst sSys; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
    have hM1s := writeMeta_ok_spec (buf + 40 + 16) extraAcc 0 0 s2 s3 (by omega) hM1
    have hI1s := writeAccountInfo_ok_spec (buf + 88 + 56) extraAcc s3 s4 (by omega) hI1
    have hM2s := writeMeta_ok_spec (buf + 40 + 32) lpPfl 0 0 s4 s5 (by omega) hM2
    have hI2s := writeAccountInfo_ok_spec (buf + 88 + 112) lpPfl s5 s6 (by omega) hI2
    have hIxs := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) 3 reqPtr (packedMeta >>> 8) s6 sMid (by omega) hIx
    have hMidOut : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
      (hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans ((hI2s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans
      ((hM2s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans ((hI1s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans
      ((hM1s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (h2Out x (Or.inr (Or.inr (by omega))))))))
    have hSt_s2 : ∀ x : UInt64, buf.toNat + 40 ≤ x.toNat → x.toNat < buf.toNat + 56 ∨ (buf.toNat + 88 ≤ x.toNat ∧ x.toNat < buf.toNat + 144) → sMid.mem x = s2.mem x := fun x hx1 hx2 => by
      rw [hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
          hM2s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
          hM1s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)]
    have hM0_p : memReadU64 sMid.mem (buf + 40) = AccountView.keyPtr matcherCtx := by
      rw [memReadU64_eq_readU64]; exact (readU64_eq_of_mem_agree (by rw [hB40]; omega) fun x hx => by
        unfold inSpanNat at hx; rw [hB40] at hx
        exact (hSt_s2 x (by omega) (Or.inl (by omega))).trans (hI0s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega))).trans hM0s.2.2.2.2.1
    have hM0_sg : sMid.mem (buf + 40 + 9) = 0 := by
      have hA := hBAdd 40 9 (by decide); have : (9 : UInt64).toNat = 9 := rfl
      rw [hSt_s2 _ (by omega) (Or.inl (by omega)), hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM0s.2.2.2.2.2.2.1
    have hM1_w : sMid.mem (buf + 40 + 16 + 8) = 0 := by
      have hA : (buf + 40 + 16 + 8).toNat = buf.toNat + 64 := by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), hB56]; have : (8 : UInt64).toNat = 8 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM1s.2.2.2.2.2.1
    have hM1_sg : sMid.mem (buf + 40 + 16 + 9) = 0 := by
      have hA : (buf + 40 + 16 + 9).toNat = buf.toNat + 65 := by rw [u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl; omega), hB56]; have : (9 : UInt64).toNat = 9 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM1s.2.2.2.2.2.2.1
    have hM2_w : sMid.mem (buf + 40 + 32 + 8) = 0 := by
      have hA : (buf + 40 + 32 + 8).toNat = buf.toNat + 80 := by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), hB72]; have : (8 : UInt64).toNat = 8 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM2s.2.2.2.2.2.1
    have hM2_sg : sMid.mem (buf + 40 + 32 + 9) = 0 := by
      have hA : (buf + 40 + 32 + 9).toNat = buf.toNat + 81 := by rw [u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl; omega), hB72]; have : (9 : UInt64).toNat = 9 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM2s.2.2.2.2.2.2.1
    have hI1K : memReadU64 sMid.mem (buf + 88 + 56) = AccountView.keyPtr extraAcc := by
      rw [memReadU64_eq_readU64]; exact (readU64_eq_of_mem_agree (by rw [hB144]; omega) fun x hx => by
        unfold inSpanNat at hx; rw [hB144] at hx
        rw [hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
            hM2s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)]).trans hI1s.2.2.2.2.1
    have hI2K : memReadU64 sMid.mem (buf + 88 + 112) = AccountView.keyPtr lpPfl := by
      rw [memReadU64_eq_readU64]; exact (readU64_eq_of_mem_agree (by rw [hB200]; omega) fun x hx => by
        unfold inSpanNat at hx; rw [hB200] at hx
        exact hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans hI2s.2.2.2.2.1
    have hMidKeyEq : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 ≤ 2 ^ 64 →
        readPubkey sMid (AccountView.keyPtr acc) = readPubkey s (AccountView.keyPtr acc) := fun acc hLo hNW => by
      have hKp := keyPtr_toNat_of_lt (a := acc) (by omega)
      exact readPubkey_eq_of_mem_agree (by omega) fun x hx => hMidOut x (by unfold inSpanNat at hx; omega)
    let inv := decodeCpiInvocation sMid.mem buf (buf + 88) 3 0 0 sMid.callerProgramId sMid.txDataAllocated
    have hMetas3 : decodeCpiMetas sMid.mem inv.metasPtr inv.metasLen.toNat =
        [{ pubkeyPtr := memReadU64 sMid.mem (buf + 40), isWritable := sMid.mem (buf + 40 + 8) != 0, isSigner := sMid.mem (buf + 40 + 9) != 0 },
         { pubkeyPtr := memReadU64 sMid.mem (buf + 40 + 16), isWritable := sMid.mem (buf + 40 + 16 + 8) != 0, isSigner := sMid.mem (buf + 40 + 16 + 9) != 0 },
         { pubkeyPtr := memReadU64 sMid.mem (buf + 40 + 32), isWritable := sMid.mem (buf + 40 + 32 + 8) != 0, isSigner := sMid.mem (buf + 40 + 32 + 9) != 0 }] := by
      have hMP : inv.metasPtr = buf + 40 := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.1
      have hML : inv.metasLen = 3 := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.1
      rw [hMP, hML, show (3 : UInt64).toNat = 3 from rfl]
      unfold decodeCpiMetas decodeCpiMetas decodeCpiMetas decodeCpiMetas; rw [show buf + 40 + 16 + 16 = buf + 40 + 32 by rw [u64_add_assoc]; rfl]
    apply hTail 3 sMid hMidOut
      (hIxs.1.trans (hI2s.1.trans (hM2s.1.trans (hI1s.1.trans (hM1s.1.trans (hI0s.1.trans hM0s.1))))))
      ((hIxs.2.1.trans (hI2s.2.1.trans (hM2s.2.1.trans (hI1s.2.1.trans (hM1s.2.1.trans (hI0s.2.1.trans hM0s.2.1)))))).trans hCpiEq)
      (fun c hc => by
        rw [memReadU64_eq_readU64]; apply readU64_eq_of_mem_agree (by rw [hBAdd 88 c (by omega)]; omega); intro x hx
        unfold inSpanNat at hx; rw [hBAdd 88 c (by omega)] at hx
        exact hSt_s2 x (by omega) (Or.inr (by omega)))
      hIxs.2.2.2.2.1 hIxs.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.2.1 ⟨?_, ?_⟩ hSys
    · intro idx info; unfold cpiCalleeIsSigner; split; · rfl
      · rw [hMetas3]; cases idx with | zero => simp [hM0_sg] | succ k => cases k with | zero => simp [hM1_sg] | succ k => cases k with | zero => simp [hM2_sg] | succ _ => rfl
    · intro info hMem hW
      have hDis : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 ≤ 2 ^ 64 →
          readPubkey s (AccountView.keyPtr acc) ≠ readPubkey s (AccountView.keyPtr matcherCtx) →
          info.keyPtr = AccountView.keyPtr acc → False := fun acc hLo hNW hNe hK => by
        unfold cpiMetaAllowsWrite at hW; split at hW; · cases hW
        · rw [hMetas3] at hW; simp only [List.any_cons, List.any_nil, Bool.or_false] at hW
          rw [hM0_p, hM1_w, hM2_w, hK] at hW; simp only [bne_self_eq_false, Bool.false_and, Bool.or_false, Bool.and_eq_true] at hW
          have hEq := (memEq32_iff_readPubkey sMid _ _).mp hW.2
          rw [hMidKeyEq acc hLo hNW, hMidKeyEq matcherCtx hMcOk.1 (by omega)] at hEq; exact hNe hEq
      dsimp only [decodeCpiInvocation] at hMem; rw [show (3 : UInt64).toNat = 3 from rfl] at hMem
      unfold decodeCpiInfos decodeCpiInfos decodeCpiInfos decodeCpiInfos at hMem
      rw [show buf + 88 + 56 + 56 = buf + 88 + 112 by rw [u64_add_assoc]; rfl] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · rfl
      · exact False.elim (hDis extraAcc hExLo hExNW hExNe hI1K)
      · exact False.elim (hDis lpPfl hLpLo hLpNW hLpNe hI2K)

private theorem op23_req_ctx_setup {α : Type}
    {s sClk sPost : SvmState} {hCpi : VerifyCpiHandler}
    {k8 : UInt8} {k curSlot lpData reqSeq dexKeyPtr pidPtr ixPtr : Ptr} {cont : Ptr → Ptr → Ptr → SolanaM α} {r : α}
    (hClkSp : sClk.stackSp = STACK_MEM_HI - 40) (hClkCpi : sClk.cpiHandler = hCpi)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = s.mem x)
    (hOk : (do
      let mktArr ← stackAlloc 64; let reqBuf ← stackAlloc 416; let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2; storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← loadU64 lpData PflOff.capital)
      storeU64 reqBuf 16 curSlot; storeU64 reqBuf 24 reqSeq
      storeU64 ctxBuf 0 dexKeyPtr; storeU64 ctxBuf 8 pidPtr
      storeU64 ctxBuf 16 ixPtr; storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf; storeU64 ctxBuf 40 k; storeU64 ctxBuf 48 curSlot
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
    readU64_eq_of_mem_agree (by rw [hCtxAdd o (by omega)]; omega) fun x hx =>
      hEq x (by unfold inSpanNat at hx; rw [hCtxAdd o (by omega)] at hx ⊢; omega)
        (by unfold inSpanNat at hx; rw [hCtxAdd o (by omega)] at hx ⊢; omega)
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
      sf13.stackSp = STACK_MEM_HI - 912 ∧
      (∀ x : UInt64, 0x300000000 - 520 ≤ x.toNat → sf13.mem x = sCpi.mem x) ∧
      sf13.readU64 (ctxBuf + 0) = ixPtr ∧ sf13.readU64 (ctxBuf + 8) = mktArr ∧
      sf13.readU64 (ctxBuf + 16) = mcData ∧ sf13.readU64 (ctxBuf + 24) = k ∧
      sf13.readU64 (ctxBuf + 32) = STACK_MEM_HI - 912 ∧
      Program.settleMatcherOffersLoop dData fT fL ctxBuf 0 sf13 = .ok () sPost := by
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sVal, hValH, hRest⟩
  rcases kernel_validateMatcherHeader_spec _ _ sCpi sVal hValH with ⟨hsVal, _, _, _⟩; subst sVal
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
      (0x300000000 - 520 ≤ x.toNat) → stB.mem x = stA.mem x := fun stA stB o v x ho h hx =>
    hW64O freshCtx o v (by rw [hFreshAdd o (by omega)]; omega) h x (by rw [hFreshAdd o (by omega)]; omega)
  have hCtxRd : ∀ (o : UInt64) (_ : o.toNat ≤ 48) (stA stB : SvmState),
      (∀ x : UInt64, (ctxBuf + o).toNat ≤ x.toNat → x.toNat < (ctxBuf + o).toNat + 8 → stA.mem x = stB.mem x) →
      stA.readU64 (ctxBuf + o) = stB.readU64 (ctxBuf + o) := fun o ho _ _ hEq =>
    readU64_eq_of_mem_agree (by rw [hCtxAdd o (by omega)]; omega) fun x hx =>
      hEq x (by unfold inSpanNat at hx; rw [hCtxAdd o (by omega)] at hx ⊢; omega)
        (by unfold inSpanNat at hx; rw [hCtxAdd o (by omega)] at hx ⊢; omega)
  have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  refine ⟨sf13, by rw [hf13, hf12, hf11, hf10, hf9, hf8, hsf7]; exact hArgsVal, fun x hx => by
    have h7m : sf7.mem = sf6.mem := by rw [hsf7]
    have h1m : sf1.mem = sCpi.mem := by rw [hsf1]
    rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega),
        hCtxM _ _ 16 _ x (by decide) hf11 (by omega), hCtxM _ _ 8 _ x (by decide) hf10 (by omega),
        hCtxM _ _ 0 _ x (by decide) hf9 (by omega), hW64O argsBuf 32 _ (by rw [hArgsAdd 32 (by decide)]; omega) hf8 x (by rw [hArgsAdd 32 (by decide)]; omega),
        h7m, hFreshM _ _ 32 _ x (by decide) hf6 hx, hFreshM _ _ 24 _ x (by decide) hf5 hx,
        hFreshM _ _ 16 _ x (by decide) hf4 hx, hFreshM _ _ 8 _ x (by decide) hf3 hx, hFreshM _ _ 0 _ x (by decide) hf2 hx, h1m],
    (hCtxRd 0 (by decide) _ sf9 fun x hx1 hx2 => by rw [hCtxAdd 0 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega), hCtxM _ _ 16 _ x (by decide) hf11 (by omega), hCtxM _ _ 8 _ x (by decide) hf10 (by omega)]).trans (by rw [hf9]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd 8 (by decide) _ sf10 fun x hx1 hx2 => by rw [hCtxAdd 8 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega), hCtxM _ _ 16 _ x (by decide) hf11 (by omega)]).trans (by rw [hf10]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd 16 (by decide) _ sf11 fun x hx1 hx2 => by rw [hCtxAdd 16 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega)]).trans (by rw [hf11]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd 24 (by decide) _ sf12 fun x hx1 hx2 => by rw [hCtxAdd 24 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega)]).trans (by rw [hf12]; exact SvmState.readU64_writeU64_same ..),
    by rw [hf13, SvmState.readU64_writeU64_same, hArgsVal], hRest⟩

private def op23_rule4_mktFootprint (mktAt : Nat → AccountView) (i k : Nat) (x : UInt64) : Prop :=
  ∃ j, i ≤ j ∧ j < k ∧
    (inSpan (AccountView.dataPtr (mktAt j) + MktOff.insurance) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.insFronted) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.realizedPool) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.totalPosPnl) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.oiLong) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.oiShort) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.rawBasisLong) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.rawBasisShort) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.adlLong) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.adlShort) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.activeLegs) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.rewardAccrued) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.cumFronted) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.cumRepaid) 8 x)

private theorem op23_rule4_tradeFootprint_sub {dData mD f1 f2 : Ptr} {x : UInt64}
    (hd : DexPtrValid dData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h : TradeCoreFootprint dData mD f1 f2 x) :
    inSpan dData DexOff.size x ∨ inSpan f1 PflOff.size x ∨ inSpan f2 PflOff.size x ∨
      (inSpan (mD + MktOff.insurance) 8 x ∨ inSpan (mD + MktOff.insFronted) 8 x ∨
       inSpan (mD + MktOff.realizedPool) 8 x ∨ inSpan (mD + MktOff.totalPosPnl) 8 x ∨
       inSpan (mD + MktOff.oiLong) 8 x ∨ inSpan (mD + MktOff.oiShort) 8 x ∨
       inSpan (mD + MktOff.rawBasisLong) 8 x ∨ inSpan (mD + MktOff.rawBasisShort) 8 x ∨
       inSpan (mD + MktOff.adlLong) 8 x ∨ inSpan (mD + MktOff.adlShort) 8 x ∨
       inSpan (mD + MktOff.activeLegs) 8 x ∨ inSpan (mD + MktOff.rewardAccrued) 8 x ∨
       inSpan (mD + MktOff.cumFronted) 8 x ∨ inSpan (mD + MktOff.cumRepaid) 8 x) := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))))
  · exact Or.inr (Or.inl (h.subset_pfl hf1))
  · exact Or.inr (Or.inr (Or.inl (h.subset_pfl hf2)))

private theorem op23_rule4_mktFootprint_sub {mktAt : Nat → AccountView} {i k : Nat} {x : UInt64}
    (hMktV : ∀ j, j < k → MktPtrValid (AccountView.dataPtr (mktAt j)))
    (h : op23_rule4_mktFootprint mktAt i k x) :
    ∃ j, i ≤ j ∧ j < k ∧ inSpan (AccountView.dataPtr (mktAt j)) MktOff.size x := by
  rcases h with ⟨j, hj1, hj2, hm⟩
  have hMV := hMktV j hj2
  refine ⟨j, hj1, hj2, ?_⟩
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact hMV.inSpan_sub (by decide) h

private theorem op23_settleLoop_rule4_spec
    (dData takerData lpData ixPtr mktArr mcData argsBuf ctxBuf k : Ptr)
    (mktAt : Nat → AccountView)
    (hK : k.toNat ≤ 8)
    (hd : DexPtrValid dData) (hfT : PflPtrValid takerData) (hfL : PflPtrValid lpData)
    (hDT : spansDisjoint dData DexOff.size takerData PflOff.size)
    (hDL : spansDisjoint dData DexOff.size lpData PflOff.size)
    (hTL : spansDisjoint takerData PflOff.size lpData PflOff.size)
    (hMktV : ∀ j, j < k.toNat → MktPtrValid (AccountView.dataPtr (mktAt j)))
    (hDM : ∀ j, j < k.toNat → spansDisjoint dData DexOff.size (AccountView.dataPtr (mktAt j)) MktOff.size)
    (hMT : ∀ j, j < k.toNat → spansDisjoint (AccountView.dataPtr (mktAt j)) MktOff.size takerData PflOff.size)
    (hML : ∀ j, j < k.toNat → spansDisjoint (AccountView.dataPtr (mktAt j)) MktOff.size lpData PflOff.size)
    (hMM : ∀ j1 j2, j1 < k.toNat → j2 < k.toNat → j1 ≠ j2 →
      spansDisjoint (AccountView.dataPtr (mktAt j1)) MktOff.size (AccountView.dataPtr (mktAt j2)) MktOff.size)
    (hCtxLo : ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hMktArrLo : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hArgsLo : argsBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hDisjAC : argsBuf.toNat + 40 ≤ ctxBuf.toNat ∨ ctxBuf.toNat + 40 ≤ argsBuf.toNat)
    (hDisjAM : argsBuf.toNat + 40 ≤ mktArr.toNat ∨ mktArr.toNat + 64 ≤ argsBuf.toNat)
    (hIxAcc : ACC_MEM_LO.toNat ≤ ixPtr.toNat ∧ ixPtr.toNat + 2 + k.toNat * 18 < 2 ^ 64)
    (hIxDisjD : spansDisjoint ixPtr (UInt64.ofNat (2 + k.toNat * 18)) dData DexOff.size)
    (hIxDisjT : spansDisjoint ixPtr (UInt64.ofNat (2 + k.toNat * 18)) takerData PflOff.size)
    (hIxDisjL : spansDisjoint ixPtr (UInt64.ofNat (2 + k.toNat * 18)) lpData PflOff.size)
    (hIxDisjM : ∀ j, j < k.toNat → spansDisjoint ixPtr (UInt64.ofNat (2 + k.toNat * 18)) (AccountView.dataPtr (mktAt j)) MktOff.size)
    (hMcAcc : ACC_MEM_LO.toNat ≤ mcData.toNat ∧ mcData.toNat + 16 + k.toNat * 16 < 2 ^ 64)
    (hMcDisjD : spansDisjoint mcData (UInt64.ofNat (16 + k.toNat * 16)) dData DexOff.size)
    (hMcDisjT : spansDisjoint mcData (UInt64.ofNat (16 + k.toNat * 16)) takerData PflOff.size)
    (hMcDisjL : spansDisjoint mcData (UInt64.ofNat (16 + k.toNat * 16)) lpData PflOff.size)
    (hMcDisjM : ∀ j, j < k.toNat → spansDisjoint mcData (UInt64.ofNat (16 + k.toNat * 16)) (AccountView.dataPtr (mktAt j)) MktOff.size)
    (i : UInt64) (hi : i.toNat ≤ k.toNat) (s s' : SvmState)
    (hSp : StackRoom s ((k.toNat - i.toNat) * 2232))
    (hSpBelowC : s.stackSp.toNat ≤ ctxBuf.toNat)
    (hSpBelowM : s.stackSp.toNat ≤ mktArr.toNat)
    (hSpBelowA : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx0 : s.readU64 (ctxBuf + 0) = ixPtr)
    (hCtx8 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx16 : s.readU64 (ctxBuf + 16) = mcData)
    (hCtx24 : s.readU64 (ctxBuf + 24) = k)
    (hCtx32 : s.readU64 (ctxBuf + 32) = argsBuf)
    (hMktArr : ∀ j, i.toNat ≤ j → j < k.toNat → s.readU64 (mktArr + UInt64.ofNat (j * 8)) = mktAt j)
    (hModes : ∀ j, i.toNat ≤ j → j < k.toNat →
      let m := s.readU8 (ixPtr + UInt64.ofNat (2 + j * 18))
      m = 0 ∨ m = 1 ∨ m = 4)
    (hok : Program.settleMatcherOffersLoop dData takerData lpData ctxBuf i s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (fun x =>
      inSpan dData DexOff.size x ∨ inSpan takerData PflOff.size x ∨
      inSpan lpData PflOff.size x ∨ op23_rule4_mktFootprint mktAt i.toNat k.toNat x)) ∧
    StackStep s s' ((k.toNat - i.toNat) * 2232) ∧
    (∀ j, i.toNat ≤ j → j < k.toNat →
      let mode := s.readU8 (ixPtr + UInt64.ofNat (2 + j * 18))
      let tLong := s.readU8 (ixPtr + UInt64.ofNat (2 + j * 18 + 1))
      let maxQty := s.readU64 (ixPtr + UInt64.ofNat (2 + j * 18 + 2))
      let lim := s.readU64 (ixPtr + UInt64.ofNat (2 + j * 18 + 10))
      let ep := s.readU64 (mcData + UInt64.ofNat (16 + j * 16))
      let fq := s.readU64 (mcData + UInt64.ofNat (16 + j * 16 + 8))
      let mD := AccountView.dataPtr (mktAt j)
      let takerBuys := (mode ≠ 1 ∧ tLong ≠ 0) ∨ (mode = 1 ∧ tLong = 0)
      0 < ep.toNat ∧ ep.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧ fq.toNat ≤ maxQty.toNat ∧
      (lim ≠ 0 →
        (takerBuys → ep.toNat ≤ lim.toNat) ∧ (¬ takerBuys → lim.toNat ≤ ep.toNat)) ∧
      ((mode = 0 ∨ lim = 0) →
        natAbsDiff ep.toNat (s.readU64 (mD + MktOff.markPrice)).toNat ≤
          mulDivNat (s.readU64 (mD + MktOff.markPrice)).toNat
            (svmMktOpenSpreadCapBps mD s).toNat BPS_DEN.toNat)) := by
  have hHiLt := STACK_MEM_HI.toNat_lt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  by_cases hLt8 : i < MAX_LEGS
  · by_cases hLtK : i < k
    · have hiLtK : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hLtK
      have hMI := hMktV i.toNat hiLtK
      have hDMI := hDM i.toNat hiLtK
      have hMTI := hMT i.toNat hiLtK
      have hMLI := hML i.toNat hiLtK
      have hI1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      unfold Program.settleMatcherOffersLoop at hok
      simp only [hLt8, ↓reduceDIte] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx24] at hok
      simp only [hLtK, ↓reduceIte] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx0] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx8] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx16] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx32] at hok
      have hi8 : i * 8 = UInt64.ofNat (i.toNat * 8) := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      have hok := bind_loadU64_ok hok; rw [hi8, hMktArr i.toNat (Nat.le_refl _) hiLtK] at hok
      have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      let modeI := s.readU8 (ixPtr + (2 + i * 18))
      let tLongI := s.readU8 (ixPtr + (2 + i * 18 + 1))
      let maxQtyI := s.readU64 (ixPtr + (2 + i * 18 + 2))
      let limI := s.readU64 (ixPtr + (2 + i * 18 + 10))
      let allowWideI : UInt8 := if limI != 0 then 1 else 0
      have hIxOffI : 2 + i * 18 = UInt64.ofNat (2 + i.toNat * 18) := UInt64.toNat_inj.mp (by
        have h18 : (i * 18).toNat = i.toNat * 18 := by
          rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by rw [h18]; have : (2 : UInt64).toNat = 2 := rfl; omega),
            show (2 : UInt64).toNat = 2 from rfl, h18, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      have hIxAdd : ∀ c : UInt64, c.toNat ≤ 18 → 2 + i * 18 + c = UInt64.ofNat (2 + i.toNat * 18 + c.toNat) := fun c hc =>
        UInt64.toNat_inj.mp (by
          rw [u64_add_toNat_noWrap (by rw [hIxOffI, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
              hIxOffI, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      have hIx1 := hIxAdd 1 (by decide)
      have hIx2 := hIxAdd 2 (by decide)
      have hIx10 := hIxAdd 10 (by decide)
      have hMc16 : 16 + i * 16 = UInt64.ofNat (16 + i.toNat * 16) := UInt64.toNat_inj.mp (by
        have h16 : (i * 16).toNat = i.toNat * 16 := by
          rw [UInt64.toNat_mul, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by rw [h16]; have : (16 : UInt64).toNat = 16 := rfl; omega),
            show (16 : UInt64).toNat = 16 from rfl, h16, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      have hModeI : modeI = 0 ∨ modeI = 1 ∨ modeI = 4 := by
        dsimp only [modeI]; rw [hIxOffI]; exact hModes i.toNat (Nat.le_refl _) hiLtK
      rw [bind_ok_iff] at hok; rcases hok with ⟨⟨execPrice, fillQty⟩, sVal, hVal, hok⟩
      have hValS := kernel_validateMatcherLeg_spec _ _ _ execPrice fillQty _ s sVal hVal
      rcases hValS with ⟨hsVal, hEpVal, hFqVal, hEpPos, hEpMax, hFqPos, hFqMax, hLim⟩
      subst sVal
      have hEpEq : execPrice = s.readU64 (mcData + UInt64.ofNat (16 + i.toNat * 16)) := by
        rw [hEpVal, u64_add_0, u64_add_assoc, hMc16]
      have hFqEq : fillQty = s.readU64 (mcData + UInt64.ofNat (16 + i.toNat * 16 + 8)) := by
        have hMc8 : 16 + i * 16 + 8 = UInt64.ofNat (16 + i.toNat * 16 + 8) := UInt64.toNat_inj.mp (by
          have h8n : (8 : UInt64).toNat = 8 := rfl
          have h16n : (16 : UInt64).toNat = 16 := rfl
          rw [u64_add_toNat_noWrap (by rw [hMc16, h8n, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
              hMc16, h8n, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
        rw [hFqVal, u64_add_assoc mcData 16 (i * 16), u64_add_assoc mcData (16 + i * 16) 8, hMc8]
      have hAOff : ∀ c : UInt64, c.toNat ≤ 40 → (argsBuf + c).toNat = argsBuf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
      have hA0 : (argsBuf + 0).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 0 (by decide), show (0 : UInt64).toNat = 0 from rfl]; omega
      have hA8 : (argsBuf + 8).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega
      have hA16 : (argsBuf + 16).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega
      have hA24 : (argsBuf + 24).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega
      rcases (bind_ok_iff ..).mp hok with ⟨_, sa1, hsa1, hok⟩; rw [storeU64_ok_iff] at hsa1
      rcases (bind_ok_iff ..).mp hok with ⟨_, sa2, hsa2, hok⟩; rw [storeU64_ok_iff] at hsa2
      rcases (bind_ok_iff ..).mp hok with ⟨_, sa3, hsa3, hok⟩; rw [storeU8_ok_iff] at hsa3
      rcases (bind_ok_iff ..).mp hok with ⟨_, sa4, hsa4, hok⟩; rw [storeU64_ok_iff] at hsa4
      rcases (bind_ok_iff ..).mp hok with ⟨_, sa5, hsa5, hok⟩; rw [storeU64_ok_iff] at hsa5
      have hSaSp : sa5.stackSp = s.stackSp := by rw [hsa5, hsa4, hsa3, hsa2, hsa1]; rfl
      have hSaOut : ∀ x : UInt64, (x.toNat < argsBuf.toNat ∨ argsBuf.toNat + 40 ≤ x.toNat) → sa5.mem x = s.mem x := fun x hx => by
        have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
        have h9n : (9 : UInt64).toNat = 9 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
        rw [hsa5, mem_writeU64_outside_span _ _ x _ hA24 (by unfold inSpan; rw [hAOff 24 (by decide)]; omega),
            hsa4, mem_writeU64_outside_span _ _ x _ hA16 (by unfold inSpan; rw [hAOff 16 (by decide)]; omega),
            hsa3, mem_writeU8_ne _ _ x _ (fun he => by have := congrArg UInt64.toNat he; rw [hAOff 9 (by decide)] at this; omega),
            hsa2, mem_writeU64_outside_span _ _ x _ hA8 (by unfold inSpan; rw [hAOff 8 (by decide)]; omega),
            hsa1, mem_writeU64_outside_span _ _ x _ hA0 (by unfold inSpan; rw [hAOff 0 (by decide)]; omega)]
      have hSaAcc : AccMemUnchanged s sa5 := fun x hx => hSaOut x (Or.inr (by omega))
      have hSa5_aw : sa5.readU8 (argsBuf + 9) = allowWideI := by
        have h9n : (9 : UInt64).toNat = 9 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
        unfold SvmState.readU8
        rw [hsa5, mem_writeU64_outside_span _ _ _ _ hA24 (by unfold inSpan; rw [hAOff 9 (by decide), hAOff 24 (by decide)]; omega),
            hsa4, mem_writeU64_outside_span _ _ _ _ hA16 (by unfold inSpan; rw [hAOff 9 (by decide), hAOff 16 (by decide)]; omega),
            hsa3, mem_writeU8_same]
      have hSa5_ep : sa5.readU64 (argsBuf + 24) = execPrice := by rw [hsa5]; exact SvmState.readU64_writeU64_same _ _ _
      have hSa5_mode : sa5.readU8 (argsBuf + 8) = modeI := by
        have h8n : (8 : UInt64).toNat = 8 := rfl
        have h65n : (65 : UInt64).toNat = 65 := rfl; have h9n : (9 : UInt64).toNat = 9 := rfl
        have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
        have hEq2 : sa5.readU8 (argsBuf + 8) = sa2.readU8 (argsBuf + 8) := by
          unfold SvmState.readU8
          rw [hsa5, mem_writeU64_outside_span _ _ _ _ hA24 (by unfold inSpan; rw [hAOff 8 (by decide), hAOff 24 (by decide)]; omega),
              hsa4, mem_writeU64_outside_span _ _ _ _ hA16 (by unfold inSpan; rw [hAOff 8 (by decide), hAOff 16 (by decide)]; omega),
              hsa3, mem_writeU8_ne _ _ _ _ (fun he => by have := congrArg UInt64.toNat he; rw [hAOff 8 (by decide), hAOff 9 (by decide)] at this; omega)]
        rw [hEq2, hsa2, readU8_writeU64_same_b _ _ _ hA8]
        exact UInt8.toNat_inj.mp (by simp only [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]; rfl)
      have hSpA : StackRoom sa5 2232 := by
        have h : StackRoom s 2232 := hSp.mono (Nat.le_mul_of_pos_left 2232 (by omega))
        unfold StackRoom at h ⊢; rw [hSaSp]; exact h
      let mD := AccountView.dataPtr (mktAt i.toNat)
      have hMktEqSa : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sa5.readU64 (mD + o) = s.readU64 (mD + o) := fun o ho =>
        hMI.memEqOutside_readU64 ho (memEqOutside_weaken hSaAcc fun _ h => Or.inl h) (fun _ _ h => h)
      have hCapEqSa : svmMktOpenSpreadCapBps mD sa5 = svmMktOpenSpreadCapBps mD s := by
        unfold svmMktOpenSpreadCapBps
        rw [hMktEqSa MktOff.imBps (by decide), hMktEqSa MktOff.mmBps (by decide)]
      have hCoreStep : ∃ s1,
          memEqOutside s1.mem sa5.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan takerData PflOff.size x ∨ inSpan lpData PflOff.size x ∨ op23_rule4_mktFootprint mktAt i.toNat (i.toNat + 1) x)) ∧
          CallerFramePres 2232 sa5 s1 ∧
          (((modeI = 0 ∨ modeI = 2 ∨ modeI = 3) ∨ ((modeI = 1 ∨ modeI = 4) ∧ allowWideI = 0)) →
            execPrice.toNat ≠ 0 →
            natAbsDiff execPrice.toNat (s.readU64 (mD + MktOff.markPrice)).toNat ≤
              mulDivNat (s.readU64 (mD + MktOff.markPrice)).toNat
                (svmMktOpenSpreadCapBps mD s).toNat BPS_DEN.toNat) ∧
          Program.settleMatcherOffersLoop dData takerData lpData ctxBuf (i + 1) s1 = .ok () s' := by
        have liftMem : ∀ {f1 f2 : Ptr} (_ : f1 = takerData ∧ f2 = lpData ∨ f1 = lpData ∧ f2 = takerData) {s1 : SvmState},
            memEqOutside s1.mem sa5.mem (MemStackOr (TradeCoreFootprint dData mD f1 f2)) →
            memEqOutside s1.mem sa5.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan takerData PflOff.size x ∨ inSpan lpData PflOff.size x ∨ op23_rule4_mktFootprint mktAt i.toNat (i.toNat + 1) x)) := by
          intro f1 f2 hf s1 hOut x hx
          refine hOut x fun h => hx ?_
          rcases h with hSt | hFt
          · exact Or.inl hSt
          · refine Or.inr ?_
            rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases op23_rule4_tradeFootprint_sub hd hfT hfL hFt with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr ⟨i.toNat, Nat.le_refl _, by omega, h⟩))
            · rcases op23_rule4_tradeFootprint_sub hd hfL hfT hFt with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inr ⟨i.toNat, Nat.le_refl _, by omega, h⟩))
        by_cases hM4 : (modeI == 4) = true
        · have hM4Eq : modeI = 4 := beq_iff_eq.mp hM4
          simp only [show (s.readU8 (ixPtr + (2 + i * 18)) == 4) = true from hM4, ↓reduceIte] at hok
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hNet, hRest⟩
          by_cases hTLg : (s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) = true
          · simp only [hTLg, ↓reduceIte] at hNet
            have hE := kernel_tradeNettedCore_spec dData mD takerData lpData argsBuf sa5 s1
              hd hMI hfT hfL hDMI hDT hDL hMTI hMLI hTL hSpA hNet
            have hCl := hE.cap.2.2.1; rw [hSa5_ep, hSa5_aw, hMktEqSa MktOff.markPrice (by decide), hCapEqSa] at hCl
            exact ⟨s1, liftMem (Or.inl ⟨rfl, rfl⟩) hE.core.memOut, hE.cf,
              fun hC => hCl (by
                rcases hC with h | h
                · rw [hM4Eq] at h; exact absurd h (by decide)
                · exact Or.inr (Or.inl ⟨Or.inr rfl, h.2⟩)), hRest⟩
          · simp only [hTLg, Bool.false_eq_true, ↓reduceIte] at hNet
            have hE := kernel_tradeNettedCore_spec dData mD lpData takerData argsBuf sa5 s1
              hd hMI hfL hfT hDMI hDL hDT hMLI hMTI (spansDisjoint_symm hTL) hSpA hNet
            have hCl := hE.cap.2.2.1; rw [hSa5_ep, hSa5_aw, hMktEqSa MktOff.markPrice (by decide), hCapEqSa] at hCl
            exact ⟨s1, liftMem (Or.inr ⟨rfl, rfl⟩) hE.core.memOut, hE.cf,
              fun hC => hCl (by
                rcases hC with h | h
                · rw [hM4Eq] at h; exact absurd h (by decide)
                · exact Or.inr (Or.inl ⟨Or.inr rfl, h.2⟩)), hRest⟩
        · simp only [show (s.readU8 (ixPtr + (2 + i * 18)) == 4) = false from Bool.eq_false_iff.mpr hM4, Bool.false_eq_true, ↓reduceIte] at hok
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hCore, hRest⟩
          by_cases hTLg : (s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) = true
          · simp only [hTLg, ↓reduceIte] at hCore
            have hE := (kernel_tradeCore_spec dData mD takerData lpData argsBuf sa5 s1
              hd hMI hfT hfL hDMI hDT hDL hMTI hMLI hTL (hSpA.mono (by omega)) hCore).mono (n2 := 2232) (by omega)
            have hCl := hE.cap.2.2.1; rw [hSa5_mode, hSa5_ep, hSa5_aw, hMktEqSa MktOff.markPrice (by decide), hCapEqSa] at hCl
            exact ⟨s1, liftMem (Or.inl ⟨rfl, rfl⟩) hE.core.memOut, hE.cf,
              fun h => hCl (h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))), hRest⟩
          · simp only [hTLg, Bool.false_eq_true, ↓reduceIte] at hCore
            have hE := ((kernel_tradeCore_spec dData mD lpData takerData argsBuf sa5 s1
              hd hMI hfL hfT hDMI hDL hDT hMLI hMTI (spansDisjoint_symm hTL) (hSpA.mono (by omega)) hCore).mono (n2 := 2232) (by omega))
            have hCl := hE.cap.2.2.1; rw [hSa5_mode, hSa5_ep, hSa5_aw, hMktEqSa MktOff.markPrice (by decide), hCapEqSa] at hCl
            exact ⟨s1, liftMem (Or.inr ⟨rfl, rfl⟩) hE.core.memOut, hE.cf,
              fun h => hCl (h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))), hRest⟩
      rcases hCoreStep with ⟨s1, hS1Mem, hS1Cf, hClampI, hRest⟩
      have hMktVi1 : ∀ j, j < i.toNat + 1 → MktPtrValid (AccountView.dataPtr (mktAt j)) := fun j hj => hMktV j (by omega)
      have hStep1Mem : memEqOutside s1.mem s.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan takerData PflOff.size x ∨ inSpan lpData PflOff.size x ∨ op23_rule4_mktFootprint mktAt i.toNat (i.toNat + 1) x)) := by
        intro x hx
        have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
        exact (hS1Mem x hx).trans (hSaAcc x (by omega))
      have hStep1Sp : StackStep s s1 2232 := ⟨hSaSp ▸ hS1Cf.1.1, hSaSp ▸ hS1Cf.1.2⟩
      have hSp1 : StackRoom s1 ((k.toNat - (i + 1).toNat) * 2232) :=
        hStep1Sp.room_after (need := (k.toNat - (i + 1).toNat) * 2232) (hSp.mono (by rw [hI1]; omega))
      have hStep1StackOut : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat →
          (x.toNat < argsBuf.toNat ∨ argsBuf.toNat + 40 ≤ x.toNat) → s1.mem x = s.mem x := fun x hx1 hx2 hxA =>
        (hS1Cf.2 x (by rw [hSaSp]; exact hx1) hx2).trans (hSaOut x hxA)
      have hCtxRd64 : ∀ c : UInt64, c.toNat + 8 ≤ 40 → s1.readU64 (ctxBuf + c) = s.readU64 (ctxBuf + c) := fun c hc =>
        readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx => by
          unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by omega)] at hx
          exact hStep1StackOut x (by omega) (by omega) (by rcases hDisjAC with h | h <;> omega)
      have hMktArr1 : ∀ j, (i + 1).toNat ≤ j → j < k.toNat → s1.readU64 (mktArr + UInt64.ofNat (j * 8)) = mktAt j := fun j hj1 hj2 => by
        rw [← hMktArr j (by omega) hj2]
        have hA : (mktArr + UInt64.ofNat (j * 8)).toNat = mktArr.toNat + j * 8 := u64_add_ofNat_toNat_noWrap (by omega)
        exact readU64_eq_of_mem_agree (by rw [hA]; omega) fun x hx => by
          unfold inSpanNat at hx; rw [hA] at hx
          exact hStep1StackOut x (by omega) (by omega) (by rcases hDisjAM with h | h <;> omega)
      have hNotInIx : ∀ o : Nat, o < 2 + k.toNat * 18 →
          s1.mem (ixPtr + UInt64.ofNat o) = s.mem (ixPtr + UInt64.ofNat o) := fun o ho => by
        have hInIx : inSpan ixPtr (UInt64.ofNat (2 + k.toNat * 18)) (ixPtr + UInt64.ofNat o) := by
          unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
        refine hStep1Mem _ ?_; rintro (hSt | hD | hT | hL | hM)
        · rw [u64_add_ofNat_toNat_noWrap (by omega)] at hSt; omega
        · exact not_inSpan_of_spansDisjoint hIxDisjD hD hInIx
        · exact not_inSpan_of_spansDisjoint hIxDisjT hT hInIx
        · exact not_inSpan_of_spansDisjoint hIxDisjL hL hInIx
        · rcases op23_rule4_mktFootprint_sub hMktVi1 hM with ⟨j, _, hj2, hMJ⟩
          exact not_inSpan_of_spansDisjoint (hIxDisjM j (by omega)) hMJ hInIx
      have hNotInMc : ∀ o : Nat, o < 16 + k.toNat * 16 →
          s1.mem (mcData + UInt64.ofNat o) = s.mem (mcData + UInt64.ofNat o) := fun o ho => by
        have hInMc : inSpan mcData (UInt64.ofNat (16 + k.toNat * 16)) (mcData + UInt64.ofNat o) := by
          unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
        refine hStep1Mem _ ?_; rintro (hSt | hD | hT | hL | hM)
        · rw [u64_add_ofNat_toNat_noWrap (by omega)] at hSt; omega
        · exact not_inSpan_of_spansDisjoint hMcDisjD hD hInMc
        · exact not_inSpan_of_spansDisjoint hMcDisjT hT hInMc
        · exact not_inSpan_of_spansDisjoint hMcDisjL hL hInMc
        · rcases op23_rule4_mktFootprint_sub hMktVi1 hM with ⟨j, _, hj2, hMJ⟩
          exact not_inSpan_of_spansDisjoint (hMcDisjM j (by omega)) hMJ hInMc
      have hNotInMktGt : ∀ j, (i + 1).toNat ≤ j → j < k.toNat →
          ∀ x, inSpan (AccountView.dataPtr (mktAt j)) MktOff.size x → s1.mem x = s.mem x := fun j hj1 hj2 x hx => by
        have hjV := hMktV j hj2
        refine hStep1Mem x ?_; rintro (hSt | hD | hT | hL | hM)
        · have := hjV.1; unfold inSpan at hx; omega
        · exact not_inSpan_of_spansDisjoint (hDM j hj2) hx hD
        · exact not_inSpan_of_spansDisjoint (hMT j hj2) hT hx
        · exact not_inSpan_of_spansDisjoint (hML j hj2) hL hx
        · rcases op23_rule4_mktFootprint_sub hMktVi1 hM with ⟨j0, hj0_1, hj0_2, hMJ0⟩
          have hne : j ≠ j0 := by rw [hI1] at hj1; omega
          exact not_inSpan_of_spansDisjoint (hMM j j0 hj2 (by omega) hne) hMJ0 hx
      have hIxRd8_1 : ∀ j (hj1 : (i + 1).toNat ≤ j) (hj2 : j < k.toNat) (o : Nat), o < 18 →
          s1.readU8 (ixPtr + UInt64.ofNat (2 + j * 18 + o)) = s.readU8 (ixPtr + UInt64.ofNat (2 + j * 18 + o)) := fun j _ hj2 o ho =>
        have hJ18 : j * 18 + 18 ≤ k.toNat * 18 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 18 hj2
        hNotInIx (2 + j * 18 + o) (by omega)
      have hIxRd64_1 : ∀ j (hj1 : (i + 1).toNat ≤ j) (hj2 : j < k.toNat) (o : Nat), o + 8 ≤ 18 →
          s1.readU64 (ixPtr + UInt64.ofNat (2 + j * 18 + o)) = s.readU64 (ixPtr + UInt64.ofNat (2 + j * 18 + o)) := fun j _ hj2 o ho => by
        have hJ18 : j * 18 + 18 ≤ k.toNat * 18 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 18 hj2
        have hP := u64_add_ofNat_toNat_noWrap (a := ixPtr) (k := 2 + j * 18 + o) (by omega)
        refine readU64_eq_of_mem_agree (by rw [hP]; omega) fun x hx => ?_
        unfold inSpanNat at hx; rw [hP] at hx
        have hEq : x = ixPtr + UInt64.ofNat (x.toNat - ixPtr.toNat) := UInt64.toNat_inj.mp (by
          rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)
        rw [hEq]; exact hNotInIx _ (by omega)
      have hMcRd64_1 : ∀ j (hj1 : (i + 1).toNat ≤ j) (hj2 : j < k.toNat) (o : Nat), o + 8 ≤ 16 →
          s1.readU64 (mcData + UInt64.ofNat (16 + j * 16 + o)) = s.readU64 (mcData + UInt64.ofNat (16 + j * 16 + o)) := fun j _ hj2 o ho => by
        have hJ16 : j * 16 + 16 ≤ k.toNat * 16 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 16 hj2
        have hP := u64_add_ofNat_toNat_noWrap (a := mcData) (k := 16 + j * 16 + o) (by omega)
        refine readU64_eq_of_mem_agree (by rw [hP]; omega) fun x hx => ?_
        unfold inSpanNat at hx; rw [hP] at hx
        have hEq : x = mcData + UInt64.ofNat (x.toNat - mcData.toNat) := UInt64.toNat_inj.mp (by
          rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)
        rw [hEq]; exact hNotInMc _ (by omega)
      have hMktRd64_1 : ∀ j (hj1 : (i + 1).toNat ≤ j) (hj2 : j < k.toNat) (o : UInt64), o.toNat + 8 ≤ MktOff.size.toNat →
          s1.readU64 (AccountView.dataPtr (mktAt j) + o) = s.readU64 (AccountView.dataPtr (mktAt j) + o) := fun j hj1 hj2 o ho =>
        readU64_eq_of_memEqRange ((hMktV j hj2).off_noWrap (off := o) (w := 8) ho (by decide)).2.1
          fun x hx => hNotInMktGt j hj1 hj2 x ((hMktV j hj2).inSpan_sub ho hx)
      have hModes1 : ∀ j, (i + 1).toNat ≤ j → j < k.toNat →
          let m := s1.readU8 (ixPtr + UInt64.ofNat (2 + j * 18)); m = 0 ∨ m = 1 ∨ m = 4 := fun j hj1 hj2 => by
        dsimp only
        have hEqM := hIxRd8_1 j hj1 hj2 0 (by decide)
        rw [Nat.add_zero] at hEqM; rw [hEqM]
        exact hModes j (by omega) hj2
      have hRec := op23_settleLoop_rule4_spec dData takerData lpData ixPtr mktArr mcData argsBuf ctxBuf k mktAt
        hK hd hfT hfL hDT hDL hTL hMktV hDM hMT hML hMM
        hCtxLo hMktArrLo hArgsLo hDisjAC hDisjAM
        hIxAcc hIxDisjD hIxDisjT hIxDisjL hIxDisjM
        hMcAcc hMcDisjD hMcDisjT hMcDisjL hMcDisjM
        (i + 1) (by omega) s1 s' hSp1
        (Nat.le_trans hStep1Sp.2 hSpBelowC) (Nat.le_trans hStep1Sp.2 hSpBelowM) (Nat.le_trans hStep1Sp.2 hSpBelowA)
        ((hCtxRd64 0 (by decide)).trans hCtx0) ((hCtxRd64 8 (by decide)).trans hCtx8)
        ((hCtxRd64 16 (by decide)).trans hCtx16) ((hCtxRd64 24 (by decide)).trans hCtx24)
        ((hCtxRd64 32 (by decide)).trans hCtx32) hMktArr1 hModes1 hRest
      rcases hRec with ⟨hRecMem, hRecSp, hRecPost⟩
      refine ⟨?_, ?_, fun j hj1 hj2 => ?_⟩
      · intro x hOut
        have hNot1 : ¬ MemStackOr (fun y => inSpan dData DexOff.size y ∨ inSpan takerData PflOff.size y ∨ inSpan lpData PflOff.size y ∨ op23_rule4_mktFootprint mktAt i.toNat (i.toNat + 1) y) x := by
          rintro (hSt | hD | hT | hL | ⟨j, hj1', hj2', hm⟩)
          · exact hOut (Or.inl hSt)
          · exact hOut (Or.inr (Or.inl hD))
          · exact hOut (Or.inr (Or.inr (Or.inl hT)))
          · exact hOut (Or.inr (Or.inr (Or.inr (Or.inl hL))))
          · exact hOut (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj1', by omega, hm⟩))))
        have hNotR : ¬ MemStackOr (fun y => inSpan dData DexOff.size y ∨ inSpan takerData PflOff.size y ∨ inSpan lpData PflOff.size y ∨ op23_rule4_mktFootprint mktAt (i + 1).toNat k.toNat y) x := by
          rintro (hSt | hD | hT | hL | ⟨j, hj1', hj2', hm⟩)
          · exact hOut (Or.inl hSt)
          · exact hOut (Or.inr (Or.inl hD))
          · exact hOut (Or.inr (Or.inr (Or.inl hT)))
          · exact hOut (Or.inr (Or.inr (Or.inr (Or.inl hL))))
          · exact hOut (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, hj2', hm⟩))))
        exact (hRecMem x hNotR).trans (hStep1Mem x hNot1)
      · have hSum : 2232 + (k.toNat - (i + 1).toNat) * 2232 = (k.toNat - i.toNat) * 2232 := by rw [hI1]; omega
        exact hSum ▸ hStep1Sp.trans hRecSp
      · by_cases hEqJ : j = i.toNat
        · subst j
          dsimp only
          have hIx1' : (ixPtr + UInt64.ofNat (2 + i.toNat * 18 + 1)) = ixPtr + (2 + i * 18 + 1) := by
            have h := hIxAdd 1 (by decide)
            rw [show (1 : UInt64).toNat = 1 from rfl] at h
            rw [← h]
          have hIx2' : (ixPtr + UInt64.ofNat (2 + i.toNat * 18 + 2)) = ixPtr + (2 + i * 18 + 2) := by
            have h := hIxAdd 2 (by decide)
            rw [show (2 : UInt64).toNat = 2 from rfl] at h
            rw [← h]
          have hIx10' : (ixPtr + UInt64.ofNat (2 + i.toNat * 18 + 10)) = ixPtr + (2 + i * 18 + 10) := by
            have h := hIxAdd 10 (by decide)
            rw [show (10 : UInt64).toNat = 10 from rfl] at h
            rw [← h]
          rw [← hIxOffI, hIx1', hIx2', hIx10', ← hEpEq, ← hFqEq]
          refine ⟨hEpPos, hEpMax, hFqPos, hFqMax, fun hLimNz => ?_, fun hm0 => ?_⟩
          · have ⟨hBuy, hSell⟩ := hLim hLimNz
            have hTbIff : ((if (modeI != 1 && tLongI != 0) || (modeI == 1 && tLongI == 0) then (1 : UInt8) else 0) ≠ 0) ↔
                ((modeI ≠ 1 ∧ tLongI ≠ 0) ∨ (modeI = 1 ∧ tLongI = 0)) := by
              by_cases h1 : modeI = 1 <;> by_cases h2 : tLongI = 0 <;> simp [h1, h2]
            exact ⟨fun hT => hBuy (hTbIff.mpr hT), fun hF => hSell (Classical.not_not.mp (mt hTbIff.mp hF))⟩
          · have hCond : (modeI = 0 ∨ modeI = 2 ∨ modeI = 3) ∨ ((modeI = 1 ∨ modeI = 4) ∧ allowWideI = 0) := by
              rcases hm0 with h0 | hL0
              · exact Or.inl (Or.inl h0)
              · rcases hModeI with h0 | h1 | h4
                · exact Or.inl (Or.inl h0)
                · exact Or.inr ⟨Or.inl h1, by simp only [allowWideI, limI, hL0]; decide⟩
                · exact Or.inr ⟨Or.inr h4, by simp only [allowWideI, limI, hL0]; decide⟩
            exact hClampI hCond (by omega)
        · have hjGt : (i + 1).toNat ≤ j := by omega
          have hP := hRecPost j hjGt hj2
          dsimp only at hP ⊢
          have hIx0 := hIxRd8_1 j hjGt hj2 0 (by decide); rw [Nat.add_zero] at hIx0
          have hMc0 := hMcRd64_1 j hjGt hj2 0 (by decide); rw [Nat.add_zero] at hMc0
          rw [hIx0, hIxRd8_1 j hjGt hj2 1 (by decide),
              hIxRd64_1 j hjGt hj2 2 (by decide), hIxRd64_1 j hjGt hj2 10 (by decide),
              hMc0, hMcRd64_1 j hjGt hj2 8 (by decide),
              hMktRd64_1 j hjGt hj2 MktOff.markPrice (by decide)] at hP
          have hCapEq1 : svmMktOpenSpreadCapBps (AccountView.dataPtr (mktAt j)) s1 =
              svmMktOpenSpreadCapBps (AccountView.dataPtr (mktAt j)) s := by
            unfold svmMktOpenSpreadCapBps
            rw [hMktRd64_1 j hjGt hj2 MktOff.imBps (by decide), hMktRd64_1 j hjGt hj2 MktOff.mmBps (by decide)]
          rwa [hCapEq1] at hP
    · unfold Program.settleMatcherOffersLoop at hok
      simp only [hLt8, ↓reduceDIte] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx24] at hok
      simp only [hLtK, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
      have hNotLt : ¬ i.toNat < k.toNat := fun h => hLtK (UInt64.lt_iff_toNat_lt.mpr h)
      have hEqIK : i.toNat = k.toNat := by omega
      rw [hEqIK]
      exact ⟨memEqOutside_refl _ _, StackStep.refl _ _, fun j hj1 hj2 => by omega⟩
  · unfold Program.settleMatcherOffersLoop at hok
    simp only [hLt8, ↓reduceDIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    have hNotLt : ¬ i.toNat < 8 := fun h => hLt8 (UInt64.lt_iff_toNat_lt.mpr h)
    have hEqIK : i.toNat = k.toNat := by omega
    rw [hEqIK]
    exact ⟨memEqOutside_refl _ _, StackStep.refl _ _, fun j hj1 hj2 => by omega⟩
termination_by (MAX_LEGS.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hLt8
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have _hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem op23_parse_prefix_spec
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    let s := serializeTxWithCpi c metas signers ix progId hCpi
    let specs := txAccSpecs c metas signers
    ∃ (k : UInt64),
      k = (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64 ∧
      1 ≤ k.toNat ∧ k.toNat ≤ 8 ∧ ∃ (_ : 6 + k.toNat ≤ metas.length), 2 + k.toNat * 18 ≤ ix.size ∧
      (specs[0]'(by rw [txAccSpecs_length]; omega)).isDup = false ∧
      (specs[1]'(by rw [txAccSpecs_length]; omega)).isDup = false ∧
      (specs[2]'(by rw [txAccSpecs_length]; omega)).isDup = false ∧
      (specs[3]'(by rw [txAccSpecs_length]; omega)).isDup = false ∧
      (specs[4]'(by rw [txAccSpecs_length]; omega)).isDup = false ∧
      (specs[5]'(by rw [txAccSpecs_length]; omega)).isDup = false ∧
      s.mem (accPtr ACC_MEM_LO specs 5 + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) = PflOff.size ∧
      readPubkey s (AccountView.ownerPtr (accPtr ACC_MEM_LO specs 5)) =
        readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) ∧
      readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) ≠ progId ∧
      16 + k.toNat * 16 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat ∧
      ∃ curSlot st12,
        st12.stackSp = STACK_MEM_HI - 576 ∧ st12.cpiHandler = hCpi ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = s.mem x) ∧
        st12.mem (STACK_MEM_HI - 520) = 2 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 0) = AccountView.keyPtr (accPtr ACC_MEM_LO specs 0) ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 8) = afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 16) = afterAccsPtr ACC_MEM_LO specs + 8 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 24) = STACK_MEM_HI - 104 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 32) = STACK_MEM_HI - 520 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 40) = k ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 48) = curSlot ∧
        (do
          let afterMkts ← Program.prepMatcherOffersLoop (accPtr ACC_MEM_LO specs 6) (STACK_MEM_HI - 576) 0
          let reqLen := 32 + k * 48
          if UInt64.ofNat metas.length >= 7 + k then do
            SolanaM.require ((← rawLoadU8 afterMkts) == ABI.nonDupMarker) PErr.aliasedAccounts
            Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) afterMkts
              (accPtr ACC_MEM_LO specs 3) (STACK_MEM_HI - 520) ((reqLen <<< 8) ||| 3)
          else
            Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0
              (STACK_MEM_HI - 520) ((reqLen <<< 8) ||| 1)
          Program.validateMatcherHeader (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
            (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 8) + 1)
          let trailCnt := if UInt64.ofNat metas.length > 6 + k then UInt64.ofNat metas.length - (6 + k) else 0
          let freshCtx ← stackAlloc 40
          storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
          storeU64 freshCtx 8 (STACK_MEM_HI - 104); storeU64 freshCtx 16 k
          storeU64 freshCtx 24 afterMkts; storeU64 freshCtx 32 trailCnt
          let argsBuf ← stackAlloc 40; storeU64 argsBuf 32 freshCtx
          storeU64 (STACK_MEM_HI - 576) 0 (afterAccsPtr ACC_MEM_LO specs + 8)
          storeU64 (STACK_MEM_HI - 576) 8 (STACK_MEM_HI - 104)
          storeU64 (STACK_MEM_HI - 576) 16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
          storeU64 (STACK_MEM_HI - 576) 24 k; storeU64 (STACK_MEM_HI - 576) 32 argsBuf
          Program.settleMatcherOffersLoop (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
            (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
            (STACK_MEM_HI - 576) 0) st12 = .ok () sPost := by
  let s := serializeTxWithCpi c metas signers ix progId hCpi
  let specs := txAccSpecs c metas signers
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hSpEq : s.stackSp = STACK_MEM_HI := hRes.1
  have hCpiEq : s.cpiHandler = hCpi := rfl
  have hSz64 : UInt64.size = 2 ^ 64 := rfl
  have hProgIdEq : readPubkey s (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = progId := by
    have hno := hB.2.2
    have hAft : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length :=
      hv.accPtr_toNat (Nat.le_refl _)
    have hTot : accOffsetNat specs specs.length ≤ totalAccsBytes specs := accOffsetNat_le_total (Nat.le_refl _)
    dsimp only [specs] at hAft hTot
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hIxU : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' (by omega)
    have hP1 : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length + 8 := by
      dsimp only [specs]
      rw [u64_add_toNat_noWrap (by rw [hAft, h8n]; omega), hAft, h8n]
    have hP2 : (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64 := by
      dsimp only [specs] at hP1 ⊢
      rw [u64_add_toNat_noWrap (by rw [hP1, hIxU]; omega), hP1, hIxU]; omega
    exact (readPubkey_eq_of_mem_agree (s1 := s) (s2 := serializeTx c metas signers ix progId) hP2
      (fun x _ => congrFun (serializeTxWithCpi_mem c metas signers ix progId hCpi) x)).trans
        (serializeTx_progId_eq c metas signers ix progId hB)
  have hLenMetas : specs.length = metas.length := txAccSpecs_length c metas signers
  have hIxU : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)
  have hMetasU : (UInt64.ofNat metas.length).toNat = metas.length := by
    rw [← hLenMetas, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
  unfold Program.handleTradeWithMatcher at hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨⟨n, dex, ixSl, progIdPtr⟩, s0, hP, hCall⟩
  rw [hv.parseIxOnly_valid] at hP; cases hP; dsimp only at hCall
  have ⟨hN7Ix20, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU8_ok hCall
  let k : UInt64 := (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64
  have ⟨hkBnd, hCall⟩ := bind_require_ok hCall
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkBnd
  have hkPos : 1 ≤ k.toNat := by have : (1 : UInt64).toNat = 1 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.1
  have hkLe : k.toNat ≤ 8 := by have : MAX_LEGS.toNat = 8 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.2
  have ⟨hNGe, hCall⟩ := bind_require_ok hCall; simp only [decide_eq_true_eq] at hNGe
  have ⟨hIxGe, hCall⟩ := bind_require_ok hCall; simp only [decide_eq_true_eq] at hIxGe
  have hLen6k : 6 + k.toNat ≤ metas.length := by
    have h6k : (6 + k).toNat = 6 + k.toNat := u64_add_toNat_noWrap (by have : (6 : UInt64).toNat = 6 := rfl; omega)
    have hLe := UInt64.le_iff_toNat_le.mp hNGe
    rw [txAccSpecs_length] at hLe
    rw [h6k, hMetasU] at hLe; exact hLe
  have hIx2k : 2 + k.toNat * 18 ≤ ix.size := by
    have h18 : (k * 18).toNat = k.toNat * 18 := by rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h2 : (2 + k * 18).toNat = 2 + k.toNat * 18 := by rw [u64_add_toNat_noWrap (by rw [h18]; have : (2 : UInt64).toNat = 2 := rfl; omega), h18]; rfl
    have hLe := UInt64.le_iff_toNat_le.mp hIxGe; rw [h2, hIxU] at hLe; exact hLe
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, _, hN0, hCall⟩; rw [hv.nextCursor_at (by rw [hLenMetas]; omega), show (0 + 1 : Nat) = 1 from rfl] at hN0; cases hN0
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, _, hN1, hCall⟩; rw [hv.nextCursor_at (by rw [hLenMetas]; omega), show (1 + 1 : Nat) = 2 from rfl] at hN1; cases hN1
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, _, hN2, hCall⟩; rw [hv.nextCursor_at (by rw [hLenMetas]; omega), show (2 + 1 : Nat) = 3 from rfl] at hN2; cases hN2
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, _, hN3, hCall⟩; rw [hv.nextCursor_at (by rw [hLenMetas]; omega), show (3 + 1 : Nat) = 4 from rfl] at hN3; cases hN3
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, _, hN4, hCall⟩; rw [hv.nextCursor_at (by rw [hLenMetas]; omega), show (4 + 1 : Nat) = 5 from rfl] at hN4; cases hN4
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, _, hN5, hCall⟩; rw [hv.nextCursor_at (by rw [hLenMetas]; omega), show (5 + 1 : Nat) = 6 from rfl] at hN5; cases hN5
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd0Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd1Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd2Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd3Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd4Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd5Ok, hCall⟩
  have hNd0 := nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; omega) ((prog_requireNonDup_ok_iff ..).mp hNd0Ok).1
  have hNd1 := nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; omega) ((prog_requireNonDup_ok_iff ..).mp hNd1Ok).1
  have hNd2 := nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; omega) ((prog_requireNonDup_ok_iff ..).mp hNd2Ok).1
  have hNd3 := nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; omega) ((prog_requireNonDup_ok_iff ..).mp hNd3Ok).1
  have hNd4 := nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; omega) ((prog_requireNonDup_ok_iff ..).mp hNd4Ok).1
  have hNd5 := nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; omega) ((prog_requireNonDup_ok_iff ..).mp hNd5Ok).1
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrt5Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm0, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm1, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm3, hCall⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm0 with ⟨_, hLen0, _, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm1 with ⟨_, hLen1, _, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm3 with ⟨_, hLen3, _, _⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hCall with ⟨_, _, hCall⟩
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (PureM.isExecutable _) hCall with ⟨_, _, hCall⟩; have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hCall with ⟨_, hMpNeOk, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, hOwn5Ok, hCall⟩
  rcases bind_pureM_ok (PureM.dataLen _) hCall with ⟨mcDL, hMcDLOk, hCall⟩
  have hMcDLEq : mcDL = s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) := by unfold AccountView.dataLen rawLoadU64 at hMcDLOk; cases hMcDLOk; rfl
  have ⟨hMcLenGe, hCall⟩ := bind_require_ok hCall; simp only [decide_eq_true_eq] at hMcLenGe
  have hMcLenNat : 16 + k.toNat * 16 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat := by
    rw [hMcDLEq] at hMcLenGe
    have h16k : (k * 16).toNat = k.toNat * 16 := by rw [UInt64.toNat_mul, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h16 : (16 + k * 16).toNat = 16 + k.toNat * 16 := by rw [u64_add_toNat_noWrap (by rw [h16k]; have : (16 : UInt64).toNat = 16 := rfl; omega), h16k]; rfl
    have hLe := UInt64.le_iff_toNat_le.mp hMcLenGe; rw [h16] at hLe; exact hLe
  have hCall := bind_loadU64_ok hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨curSlot, sClk, hClk, hCall⟩
  have hClkEq : LeanSVM.getClockSlot s = .ok curSlot sClk := by
    unfold Program.getClockSlot at hClk; unfold LeanSVM.getClockSlot LeanSVM.getClock
    simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at hClk ⊢
    exact hClk
  have h40 : 40 ≤ s.stackSp.toNat := by rw [hSpEq]; decide
  have hNe : s.stackSp - 40 ≠ 0 := by rw [hSpEq]; decide
  have ⟨_, hClkSp, hClkMem⟩ := getClockSlot_ok_spec curSlot s sClk h40 hNe hClkEq
  have hClkCpi : sClk.cpiHandler = s.cpiHandler := by
    unfold LeanSVM.getClockSlot at hClkEq
    simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff] at hClkEq
    rcases hClkEq with ⟨buf, s1, ⟨hbuf, rfl⟩, rc, s2, hclk, _, s3, ⟨_, rfl⟩, _, rfl⟩
    have hAlign : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
    rw [hAlign] at hbuf; subst hbuf; unfold getClock sysGetClock at hclk
    have hne : (s.stackSp - 40 == 0) = false := beq_false_of_ne hNe
    rw [hne] at hclk; simp only [Bool.false_eq_true, ↓reduceIte] at hclk; cases hclk; rfl
  have hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = s.mem x := fun x hx =>
    hClkMem x (fun hin => by
      unfold inSpan at hin; rw [hSpEq] at hin
      have h1 : (STACK_MEM_HI - 40).toNat = 0x300000000 - 40 := by decide
      have h2 : (40 : UInt64).toNat = 40 := rfl; have h3 : ACC_MEM_LO.toNat = 0x400000000 := rfl; omega)
  obtain ⟨st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0, hC0, hC8, hC16, hC24, hC32, hC40, hC48, hCall⟩ :=
    op23_req_ctx_setup (s := s) (by rw [hClkSp, hSpEq]) (hClkCpi.trans hCpiEq) hClkAcc hCall
  have hMpNe : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) ≠ progId := by
    have h := ((prog_requireKeyNe_ok_iff ..).mp hMpNeOk).1
    change readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) ≠
      readPubkey s (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) at h
    rwa [hProgIdEq] at h
  refine ⟨k, rfl, hkPos, hkLe, hLen6k, hIx2k, hNd0, hNd1, hNd2, hNd3, hNd4, hNd5,
    ((prog_requireWritable_ok_iff ..).mp hWrt5Ok).1, hLen0, hLen1, hLen3,
    ((prog_requireKeyEq_ok_iff ..).mp hOwn5Ok).1, hMpNe,
    hMcLenNat, curSlot, st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0, hC0, hC8, hC16, hC24, hC32, hC40, hC48, ?_⟩
  simpa only [specs, txAccSpecs_length] using hCall

private theorem op23_rule4_leg_post_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (k : UInt64)
    (hLen6k : 6 + k.toNat ≤ metas.length) (hIx2k : 2 + k.toNat * 18 ≤ ix.size)
    (i : Nat) (hiK : i < k.toNat) (hSlot : 6 + i < metas.length) (hMcSlot : 5 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact hMcSlot)).isDup = false)
    (hWrt5Orig : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accIsWritableOffset) ≠ 0)
    (hMktNd : ∀ j (hj : j < k.toNat),
      ((txAccSpecs c metas signers)[6 + j]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hMktOr : ∀ j (hj : j < k.toNat),
      (c.acctOrEmpty (metas[6 + j]'(by omega)).key).data.size = MktOff.size.toNat)
    (hMktV : ∀ j (hj : j < k.toNat),
      MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))))
    (hOr0 : (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = DexOff.size.toNat)
    (hOr1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PflOff.size.toNat)
    (hOr3 : (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = PflOff.size.toNat)
    (hMcSzGe : 16 + k.toNat * 16 ≤ (c.acctOrEmpty (metas[5]'hMcSlot).key).data.size)
    (hIxPtrNat : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      ACC_MEM_LO.toNat + 16 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length)
    (hIxOk : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat ∧
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 2 + k.toNat * 18 < 2 ^ 64)
    (hProgIdEq : readPubkey (serializeTx c metas signers ix df.percProgId)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = df.percProgId)
    (sf13 sPost : SvmState)
    (hSf13CpiAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ x.toNat ∧
         x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 +
           (c.acctOrEmpty (metas[5]'hMcSlot).key).data.size + 10240) →
      sf13.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hSf13IxEq : ∀ x : UInt64, inSpan (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (UInt64.ofNat (2 + k.toNat * 18)) x →
      sf13.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hSf13SlotEq : ∀ {idx : Nat} (hi : idx < metas.length), idx ≠ 5 →
      ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false → ∀ {sz : UInt64},
      sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) sz x →
      sf13.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hLoopMem : memEqOutside sPost.mem sf13.mem (MemStackOr (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) PflOff.size x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) PflOff.size x ∨
      op23_rule4_mktFootprint (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 k.toNat x)))
    (hModeSf13 :
      let m := sf13.readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + UInt64.ofNat (2 + i * 18))
      m = 0 ∨ m = 1 ∨ m = 4)
    (hMktWrtOrig : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i) + ABI.accIsWritableOffset) ≠ 0)
    (hMktOwnOrig : readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) =
      readPubkey (serializeTx c metas signers ix df.percProgId)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size))
    (hMktMagOrig : (serializeTx c metas signers ix df.percProgId).readU32
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + 0) = MAGIC_MARKET)
    (hP :
      let ixPtr := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8
      let mcData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      let mode := sf13.readU8 (ixPtr + UInt64.ofNat (2 + i * 18))
      let tLong := sf13.readU8 (ixPtr + UInt64.ofNat (2 + i * 18 + 1))
      let maxQty := sf13.readU64 (ixPtr + UInt64.ofNat (2 + i * 18 + 2))
      let lim := sf13.readU64 (ixPtr + UInt64.ofNat (2 + i * 18 + 10))
      let ep := sf13.readU64 (mcData + UInt64.ofNat (16 + i * 16))
      let fq := sf13.readU64 (mcData + UInt64.ofNat (16 + i * 16 + 8))
      let mD := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))
      let takerBuys := (mode ≠ 1 ∧ tLong ≠ 0) ∨ (mode = 1 ∧ tLong = 0)
      0 < ep.toNat ∧ ep.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧ fq.toNat ≤ maxQty.toNat ∧
      (lim ≠ 0 →
        (takerBuys → ep.toNat ≤ lim.toNat) ∧ (¬ takerBuys → lim.toNat ≤ ep.toNat)) ∧
      ((mode = 0 ∨ lim = 0) →
        natAbsDiff ep.toNat (sf13.readU64 (mD + MktOff.markPrice)).toNat ≤
          mulDivNat (sf13.readU64 (mD + MktOff.markPrice)).toNat
            (svmMktOpenSpreadCapBps mD sf13).toNat BPS_DEN.toNat)) :
    let mode := byteArrayRead ix (2 + i * 18)
    let takerIsLong := byteArrayRead ix (2 + i * 18 + 1)
    let maxQty := byteArrayReadU64 ix (2 + i * 18 + 2)
    let limitPrice := byteArrayReadU64 ix (2 + i * 18 + 10)
    let takerBuys := (mode ≠ 1 ∧ takerIsLong ≠ 0) ∨ (mode = 1 ∧ takerIsLong = 0)
    let mcData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
    let execPrice := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16))
    let fillQty := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16 + 8))
    (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty.toNat ∧
    0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
    0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
    (0 < limitPrice.toNat →
      (takerBuys → execPrice.toNat ≤ limitPrice.toNat) ∧
      (¬ takerBuys → limitPrice.toNat ≤ execPrice.toNat)) ∧
    ∃ (mcAcct2 mAcct1 mAcct2 : ChainAcct),
      (commitTx c metas signers sPost).accts (metas[5]'hMcSlot).key = some mcAcct2 ∧
      (16 + (i + 1) * 16 ≤ mcAcct2.data.size →
        byteArrayReadU64 mcAcct2.data (16 + i * 16) = execPrice ∧
        byteArrayReadU64 mcAcct2.data (16 + i * 16 + 8) = fillQty) ∧
      c.accts (metas[6 + i]'hSlot).key = some mAcct1 ∧
      (commitTx c metas signers sPost).accts (metas[6 + i]'hSlot).key = some mAcct2 ∧
      isLiveMktAcct df.percProgId mAcct1 ∧ isLiveMktAcct df.percProgId mAcct2 ∧
      acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktImBps mAcct2 = acctMktImBps mAcct1 ∧
      acctMktMmBps mAcct2 = acctMktMmBps mAcct1 ∧
      acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 ∧
      ((acctMktMmBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
        (acctMktOpenSpreadCapBps mAcct1).toNat =
          (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat ∧
        ((acctMktMmBps mAcct1).toNat + (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
          (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktOpenSpreadCapBps mAcct1).toNat ∧
          (acctMktMmBps mAcct1).toNat + (acctMktOpenSpreadCapBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat)) ∧
      ((mode = 0 ∨ limitPrice = 0) →
        natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
          mulDivNat (acctMktMarkPrice mAcct1).toNat
            (acctMktOpenSpreadCapBps mAcct1).toNat BPS_DEN.toNat) := by
  let sOrig := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSz64 : UInt64.size = 2 ^ 64 := rfl
  have hLenMetas : specs.length = metas.length := txAccSpecs_length c metas signers
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB hMcSlot hnd5
  have hDP5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hI5.2.1; rw [hMax10k] at this; omega)
  have hno := hB.2.2
  have hMcSize : 16 + (i + 1) * 16 ≤ 16 + k.toNat * 16 := by
    have hMul : (i + 1) * 16 ≤ k.toNat * 16 := Nat.mul_le_mul_right 16 hiK
    omega
  have hMcNotInLoop : ∀ o : Nat, o + 8 ≤ 16 →
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat (16 + i * 16 + o)) =
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat (16 + i * 16 + o)) := fun o ho => by
    have hP5 := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) (k := 16 + i * 16 + o) (by rw [hDP5]; have := hI5.2.1; rw [hMax10k] at this; omega)
    refine readU64_eq_of_mem_agree (by rw [hP5]; rw [hDP5]; have := hI5.2.1; rw [hMax10k] at this; omega) fun x hx => ?_
    unfold inSpanNat at hx; rw [hP5] at hx
    have hIn5 : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) (UInt64.ofNat (16 + k.toNat * 16)) x := by
      unfold inSpan; rw [hDP5, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    refine hLoopMem x ?_; rintro (hSt | hD | hT | hL | hM)
    · have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have := hI5.1; rw [hDP5] at hx; omega
    · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) (li := UInt64.ofNat (16 + k.toNat * 16)) hB (by omega) (by omega) (by decide) hnd5 hnd0 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hOr0]; exact Nat.le_refl _)) hD hIn5
    · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) (li := UInt64.ofNat (16 + k.toNat * 16)) hB (by omega) (by omega) (by decide) hnd5 hnd1 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hOr1]; exact Nat.le_refl _)) hT hIn5
    · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) (li := UInt64.ofNat (16 + k.toNat * 16)) hB (by omega) (by omega) (by decide) hnd5 hnd3 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hOr3]; exact Nat.le_refl _)) hL hIn5
    · rcases op23_rule4_mktFootprint_sub hMktV hM with ⟨j, _, hj2, hMJ⟩
      exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) (li := UInt64.ofNat (16 + k.toNat * 16)) hB (by omega) (by omega) (by omega) hnd5 (hMktNd j hj2) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hMktOr j hj2]; exact Nat.le_refl _)) hMJ hIn5
  have hEpPost : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat (16 + i * 16)) =
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat (16 + i * 16)) := hMcNotInLoop 0 (by decide)
  have hFqPost : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat (16 + i * 16 + 8)) =
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat (16 + i * 16 + 8)) := hMcNotInLoop 8 (by decide)
  have hIxSize : 2 + (i + 1) * 18 ≤ ix.size := by
    have hMul : (i + 1) * 18 ≤ k.toNat * 18 := Nat.mul_le_mul_right 18 hiK
    omega
  have ⟨hIxLo64, hIxHi64⟩ := hIxOk
  have hIxEq8 : ∀ o : Nat, o < 18 →
      sf13.readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + UInt64.ofNat (2 + i * 18 + o)) = byteArrayRead ix (2 + i * 18 + o) := fun o ho => by
    have hIn : inSpan (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (UInt64.ofNat (2 + k.toNat * 18))
        ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + UInt64.ofNat (2 + i * 18 + o)) := by
      have hMul : (i + 1) * 18 ≤ k.toNat * 18 := Nat.mul_le_mul_right 18 hiK
      rw [Nat.add_mul, Nat.one_mul] at hMul
      unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    exact (hSf13IxEq _ hIn).trans (serializeTx_ix_readU8 c metas signers ix df.percProgId hB (2 + i * 18 + o) (by omega))
  have hIxEq64 : ∀ o : Nat, o + 8 ≤ 18 →
      sf13.readU64 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + UInt64.ofNat (2 + i * 18 + o)) = byteArrayReadU64 ix (2 + i * 18 + o) := fun o ho => by
    have hMul : (i + 1) * 18 ≤ k.toNat * 18 := Nat.mul_le_mul_right 18 hiK
    rw [Nat.add_mul, Nat.one_mul] at hMul
    have hP0 := u64_add_ofNat_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (k := 2 + i * 18 + o) (by omega)
    have hEq := readU64_eq_of_mem_agree (s1 := sf13) (s2 := sOrig) (by rw [hP0]; omega) fun x hx => by
      unfold inSpanNat at hx; rw [hP0] at hx
      exact hSf13IxEq x (by unfold inSpan; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
    exact hEq.trans (serializeTx_ix_readU64 c metas signers ix df.percProgId hB (2 + i * 18 + o) (by omega))
  have hModeB : byteArrayRead ix (2 + i * 18) = 0 ∨ byteArrayRead ix (2 + i * 18) = 1 ∨ byteArrayRead ix (2 + i * 18) = 4 := by
    rw [show (2 + i * 18 : Nat) = 2 + i * 18 + 0 from rfl, ← hIxEq8 0 (by decide)]; exact hModeSf13
  have hMaxQtyPos : 0 < (byteArrayReadU64 ix (2 + i * 18 + 2)).toNat := by
    rw [← hIxEq64 2 (by decide)]; exact Nat.lt_of_lt_of_le hP.2.2.1 hP.2.2.2.1
  have hPreMkt : ∃ mAcct1 : ChainAcct, c.accts (metas[6 + i]'hSlot).key = some mAcct1 ∧ isLiveMktAcct df.percProgId mAcct1 := by
    have hSzPos : 0 < (c.acctOrEmpty (metas[6 + i]'hSlot).key).data.size := by rw [hMktOr i hiK]; decide
    obtain ⟨mAcct1, hm1⟩ : ∃ mAcct1 : ChainAcct, c.accts (metas[6 + i]'hSlot).key = some mAcct1 := by
      cases hc : c.accts (metas[6 + i]'hSlot).key with
      | none => exfalso; have : (c.acctOrEmpty (metas[6 + i]'hSlot).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hc]; rfl
                omega
      | some a => exact ⟨a, rfl⟩
    have hOrEq : c.acctOrEmpty (metas[6 + i]'hSlot).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
    have hmSz : mAcct1.data.size = MktOff.size.toNat := by rw [← hOrEq]; exact hMktOr i hiK
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hSlot (hMktNd i hiK)
    have hOwnEq : mAcct1.owner = df.percProgId := by
      have := hI.2.2.2.2.1; rw [hOrEq] at this
      have hOw := hMktOwnOrig
      change readPubkey sOrig (AccountView.ownerPtr (accPtr ACC_MEM_LO specs (6 + i))) = readPubkey sOrig (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) at hOw
      rw [← this, hOw, hProgIdEq]
    have hMagEq : acctMagic mAcct1 = MAGIC_MARKET := by
      have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hSlot (hMktNd i hiK) (off := 0) (by rw [hOrEq, hmSz]; decide)
      rw [hOrEq] at hR; unfold acctMagic; rw [← hR]
      simpa [u64_add_0] using hMktMagOrig
    exact ⟨mAcct1, hm1, hOwnEq, hmSz, hMagEq⟩
  rcases hPreMkt with ⟨mAcct1, hm1, hLiveM1⟩
  have hWrtM : metaIsWritable metas (metas[6 + i]'hSlot).key = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hSlot (hMktNd i hiK) hMktWrtOrig
  have hWrt5 : metaIsWritable metas (metas[5]'hMcSlot).key = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hMcSlot hnd5 hWrt5Orig
  have hC2M := commitTx_writable_at_slot c metas signers sPost hWrtM hSlot rfl (hMktNd i hiK)
  have hC2Mc := commitTx_writable_at_slot c metas signers sPost hWrt5 hMcSlot rfl hnd5
  let mcAcct2 := readChainAcctFromSlot sPost (metas[5]'hMcSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (c.acctOrEmpty (metas[5]'hMcSlot).key).executable
  let mAcct2 := readChainAcctFromSlot sPost (metas[6 + i]'hSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) (c.acctOrEmpty (metas[6 + i]'hSlot).key).executable
  have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hSlot (hMktNd i hiK)
  have hDPj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) (by have := hIj.2.1; rw [hMax10k] at this; omega)
  have hHdrEq : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))).toNat → sPost.mem x = sOrig.mem x := fun x hxLo hxHi => by
    have hNot5 : ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty (metas[5]'hMcSlot).key).data.size + 10240) := by
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hSlot hMcSlot (by omega) (hMktNd i hiK) hnd5
      rw [hDPj] at hxHi; rcases hD with h | h <;> omega
    have hSf13H : sf13.mem x = sOrig.mem x := hSf13CpiAcc x (by have := hIj.1; omega) hNot5
    have hDisjH : ∀ {idx : Nat} (hi : idx < metas.length) (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hLenMetas]; exact hi)).isDup = false) {sz : UInt64},
        sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) sz x := fun {idx} hi hnd {sz} hsz =>
      slot_hdr_disj_dataPtr (progId := df.percProgId) (lj := sz) hB hSlot hi (hMktNd i hiK) hnd hsz hxLo hxHi
    refine (hLoopMem x ?_).trans hSf13H
    rintro (hSt | hD | hT | hL | hM)
    · have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have := hIj.1; omega
    · exact hDisjH (by omega) hnd0 (by rw [hOr0]; exact Nat.le_refl _) hD
    · exact hDisjH (by omega) hnd1 (by rw [hOr1]; exact Nat.le_refl _) hT
    · exact hDisjH (by omega) hnd3 (by rw [hOr3]; exact Nat.le_refl _) hL
    · rcases op23_rule4_mktFootprint_sub hMktV hM with ⟨j, _, hj2, hMJ⟩
      exact hDisjH (by omega) (hMktNd j hj2) (by rw [hMktOr j hj2]; exact Nat.le_refl _) hMJ
  have hM2Own : mAcct2.owner = df.percProgId := by
    have h40n : ABI.accOwnerOffset.toNat = 40 := rfl
    have hOwnPtr : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)).toNat + 40 :=
      ownerPtr_toNat_of_lt (by have := hIj.2.1; rw [hMax10k] at this; omega)
    have hEqO := readPubkey_eq_of_mem_agree (by rw [hOwnPtr]; omega) fun x hx =>
      hHdrEq x (by unfold inSpanNat at hx; rw [hOwnPtr] at hx; omega) (by unfold inSpanNat at hx; rw [hOwnPtr] at hx; rw [hDPj]; omega)
    change readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) = df.percProgId
    have hOw := hMktOwnOrig
    change readPubkey sOrig (AccountView.ownerPtr (accPtr ACC_MEM_LO specs (6 + i))) =
      readPubkey sOrig (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) at hOw
    dsimp only [specs] at hOw
    rw [hEqO, hOw, hProgIdEq]
  have hM2DL : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i) + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
    have h80n : ABI.accDataLenOffset.toNat = 80 := rfl
    have hDL : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i) + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hIj.2.1; rw [hMax10k] at this; omega) h80n
    have hEqDL := readU64_eq_of_mem_agree (by rw [hDL]; omega) fun x hx =>
      hHdrEq x (by unfold inSpanNat at hx; rw [hDL] at hx; omega) (by unfold inSpanNat at hx; rw [hDL] at hx; rw [hDPj]; omega)
    rw [hEqDL, hIj.2.2.2.2.2.2.1, hMktOr i hiK, UInt64.toNat_ofNat_of_lt' (by decide)]
  have hM2Sz : mAcct2.data.size = MktOff.size.toNat := by
    have hS := readChainAcctFromSlot_size sPost (metas[6 + i]'hSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))
      (c.acctOrEmpty (metas[6 + i]'hSlot).key).executable
    change mAcct2.data.size = (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i) + ABI.accDataLenOffset)).toNat at hS
    rw [hS, hM2DL]
  have hMktLt176Mem : ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 176 x →
      sPost.mem x = sOrig.mem x := fun x hx => by
    have hInM : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) MktOff.size x :=
      (hMktV i hiK).inSpan_sub (off := 0) (w := 176) (by decide) (by simpa [u64_add_0] using hx)
    have hSf := hSf13SlotEq hSlot (by omega) (hMktNd i hiK) (by rw [hMktOr i hiK]; exact Nat.le_refl _) x hInM
    refine (hLoopMem x ?_).trans hSf
    rintro (hSt | hD | hT | hL | ⟨j, _, hj2, hMJ⟩)
    · have := (hMktV i hiK).1; unfold inSpan at hInM; omega
    · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) hB hSlot (by omega) (by omega) (hMktNd i hiK) hnd0 (by rw [hMktOr i hiK]; exact Nat.le_refl _) (by rw [hOr0]; exact Nat.le_refl _)) hD hInM
    · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) hB hSlot (by omega) (by omega) (hMktNd i hiK) hnd1 (by rw [hMktOr i hiK]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)) hT hInM
    · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) hB hSlot (by omega) (by omega) (hMktNd i hiK) hnd3 (by rw [hMktOr i hiK]; exact Nat.le_refl _) (by rw [hOr3]; exact Nat.le_refl _)) hL hInM
    · by_cases hij : i = j
      · subst j
        have h176 : (176 : UInt64).toNat = 176 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hMV := hMktV i hiK
        have hNWF : ∀ {o : UInt64}, o.toNat + 8 ≤ MktOff.size.toNat → (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o).toNat =
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))).toNat + o.toNat := fun {o} ho =>
          (hMV.off_noWrap (off := o) (w := 8) ho (by decide)).1
        unfold inSpan at hx
        have hGe176 : ∀ {off : UInt64}, off.toNat + 8 ≤ MktOff.size.toNat → 176 ≤ off.toNat →
            ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + off) 8 x := fun {off} ho hge h => by
          unfold inSpan at h; rw [hNWF ho] at h; omega
        rcases hMJ with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          exact hGe176 (by decide) (by decide) h
      · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) hSlot (by omega) (hMktNd j hj2) (hMktNd i hiK)
          (by rw [hMktOr j hj2]; exact Nat.le_refl _) (by rw [hMktOr i hiK]; exact Nat.le_refl _)) hInM (by
            rcases hMJ with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> exact (hMktV j hj2).inSpan_sub (by decide) h)
  have hMktLt176Pres : ∀ o : UInt64, o.toNat + 8 ≤ 176 →
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) =
      sOrig.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) := fun o ho => by
    have h176V : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 176 :=
      ⟨(hMktV i hiK).1, by have := (hMktV i hiK).2; have : MktOff.size.toNat = 464 := rfl; have : (176 : UInt64).toNat = 176 := rfl; omega⟩
    exact readU64_eq_of_memEqRange ((hMktV i hiK).off_noWrap (off := o) (w := 8) (by have : MktOff.size.toNat = 464 := rfl; omega) (by decide)).2.1
      fun x hx => hMktLt176Mem x (h176V.inSpan_sub (off := o) (w := 8) (by have : (176 : UInt64).toNat = 176 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) hx)
  have hM2Mag : acctMagic mAcct2 = MAGIC_MARKET := by
    unfold acctMagic
    have hSzEq := hMktOr i hiK
    have hR := readChainAcctFromSlot_readU32 sPost (metas[6 + i]'hSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))
      (c.acctOrEmpty (metas[6 + i]'hSlot).key).executable 0 (by rw [hM2DL]; decide)
      (by have := hIj.2.1; rw [hMax10k] at this; have : MktOff.size.toNat = 464 := rfl; rw [hDPj]; omega)
    change byteArrayReadU32 mAcct2.data 0 = sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + 0) at hR
    have hNW := ((hMktV i hiK).off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
    have h176V : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 176 :=
      ⟨(hMktV i hiK).1, by have := (hMktV i hiK).2; have : MktOff.size.toNat = 464 := rfl; have : (176 : UInt64).toNat = 176 := rfl; omega⟩
    have hEq32 : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + 0) =
        sOrig.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + 0) :=
      readU32_eq_of_memEqRange hNW fun x hx =>
        hMktLt176Mem x (h176V.inSpan_sub (off := 0) (w := 4) (by decide) (by simpa [u64_add_0] using hx))
    rw [hR, hEq32]; exact hMktMagOrig
  have hPreMktRd : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sOrig.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) = byteArrayReadU64 mAcct1.data o.toNat :=
    fun o ho => slot_rdU64 (progId := df.percProgId) hB hSlot (hMktNd i hiK) hm1 o (by rw [hLiveM1.2.1]; exact ho)
  have hPostMktRd : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 mAcct2.data o.toNat = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) := fun o ho => by
    have hSzEq := hMktOr i hiK
    have hR := readChainAcctFromSlot_readU64 sPost (metas[6 + i]'hSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))
      (c.acctOrEmpty (metas[6 + i]'hSlot).key).executable o.toNat (by rw [hM2DL]; exact ho)
      (by have := hIj.2.1; rw [hMax10k] at this; have : MktOff.size.toNat = 464 := rfl; rw [hDPj]; omega)
    simpa [UInt64.ofNat_toNat] using hR
  have hEqField : ∀ o : UInt64, o.toNat + 8 ≤ 176 → byteArrayReadU64 mAcct2.data o.toNat = byteArrayReadU64 mAcct1.data o.toNat := fun o ho =>
    (hPostMktRd o (by have : MktOff.size.toNat = 464 := rfl; omega)).trans ((hMktLt176Pres o ho).trans (hPreMktRd o (by have : MktOff.size.toNat = 464 := rfl; omega)))
  have hSf13MktRd : ∀ o : UInt64, o.toNat + 8 ≤ 176 →
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) = byteArrayReadU64 mAcct1.data o.toNat := fun o ho => by
    have h464 : MktOff.size.toNat = 464 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNW := ((hMktV i hiK).off_noWrap (off := o) (w := 8) (by omega) (by decide)).2.1
    have hEqS : sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) =
        sOrig.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) :=
      readU64_eq_of_memEqRange hNW fun x hx =>
        hSf13SlotEq hSlot (by omega) (hMktNd i hiK) (by rw [hMktOr i hiK]; exact Nat.le_refl _) x ((hMktV i hiK).inSpan_sub (by omega) hx)
    exact hEqS.trans (hPreMktRd o (by omega))
  refine ⟨hModeB, hMaxQtyPos, ?_, ?_, ?_, ?_, ?_, mcAcct2, mAcct1, mAcct2, hC2Mc, ?_, hm1, hC2M, hLiveM1,
    ⟨hM2Own, hM2Sz, hM2Mag⟩, hEqField MktOff.markPrice (by decide), hEqField MktOff.imBps (by decide),
    hEqField MktOff.mmBps (by decide), hEqField MktOff.maxMoveBps (by decide), ?_, ?_⟩
  · rw [hEpPost]; exact hP.1
  · rw [hEpPost]; exact hP.2.1
  · rw [hFqPost]; exact hP.2.2.1
  · rw [hFqPost, ← hIxEq64 2 (by decide)]; exact hP.2.2.2.1
  · intro hLimNz
    have hLimNzSf : byteArrayReadU64 ix (2 + i * 18 + 10) ≠ 0 := fun h0 => absurd hLimNz (by rw [h0]; decide)
    rw [← hIxEq64 10 (by decide)] at hLimNzSf
    have hL := hP.2.2.2.2.1 hLimNzSf
    have hIxEq8_0 : sf13.readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + UInt64.ofNat (2 + i * 18)) = byteArrayRead ix (2 + i * 18) :=
      hIxEq8 0 (by decide)
    rw [← hEpPost, hIxEq8_0, hIxEq8 1 (by decide), hIxEq64 10 (by decide)] at hL
    exact hL
  · intro hMcFit
    have hMcDL : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)).toNat = mcAcct2.data.size :=
      (readChainAcctFromSlot_size sPost (metas[5]'hMcSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        (c.acctOrEmpty (metas[5]'hMcSlot).key).executable).symm
    have hMcFitDL : 16 + (i + 1) * 16 ≤ (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)).toNat := by
      rwa [hMcDL]
    have hNW1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat + (16 + i * 16) + 8 ≤ 2 ^ 64 := by
      rw [hDP5]; have := hI5.2.1; rw [hMax10k] at this; omega
    have hNW2 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat + (16 + i * 16 + 8) + 8 ≤ 2 ^ 64 := by
      rw [hDP5]; have := hI5.2.1; rw [hMax10k] at this; omega
    have hR1 := readChainAcctFromSlot_readU64 sPost (metas[5]'hMcSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      (c.acctOrEmpty (metas[5]'hMcSlot).key).executable (16 + i * 16) (by omega) hNW1
    have hR2 := readChainAcctFromSlot_readU64 sPost (metas[5]'hMcSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      (c.acctOrEmpty (metas[5]'hMcSlot).key).executable (16 + i * 16 + 8) (by omega) hNW2
    exact ⟨hR1, hR2⟩
  · intro hMmLe
    have hCapNat : (acctMktOpenSpreadCapBps mAcct1).toNat = (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat := by
      unfold acctMktOpenSpreadCapBps openExecSpreadCapBps
      exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hMmLe)
    refine ⟨hCapNat, fun hGap => ?_⟩
    rw [hCapNat]
    exact T7T8.issue20_openSpreadCapBps_bounds _ _ _ hGap
  · intro hm0
    have hIxEq8_0 : sf13.readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + UInt64.ofNat (2 + i * 18)) = byteArrayRead ix (2 + i * 18) :=
      hIxEq8 0 (by decide)
    have hSfCl := hP.2.2.2.2.2 (by
      rcases hm0 with h0 | hL0
      · exact Or.inl (by rw [hIxEq8_0]; exact h0)
      · exact Or.inr (by rw [hIxEq64 10 (by decide)]; exact hL0))
    have hCapEq : (svmMktOpenSpreadCapBps (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + i))) sf13).toNat =
        (acctMktOpenSpreadCapBps mAcct1).toNat := by
      unfold svmMktOpenSpreadCapBps acctMktOpenSpreadCapBps openExecSpreadCapBps
      rw [hSf13MktRd MktOff.imBps (by decide), hSf13MktRd MktOff.mmBps (by decide)]; rfl
    rw [hEpPost]; rw [hSf13MktRd MktOff.markPrice (by decide), hCapEq] at hSfCl
    exact hSfCl

/-- **Proof A, Rule 4 (`Op 23` `handleTradeWithMatcher` User Limit Price + Cut 9a `openCapBps`)**:
    For EVERY succeeding `Program.handleTradeWithMatcher` transaction under ANY Agave-compliant
    matcher CPI policy `CpiPolicyAgave df.percProgId hCpi` on `(c, metas, signers, ix)` directly:
    - pins `k := (byteArrayRead ix 1).toNat` (`1 ≤ k ≤ 8`), `6 + k ≤ metas.length`, `2 + k * 18 ≤ ix.size`,
    - for EVERY leg `i < k`, reading `(mode, takerIsLong, maxQty, limitPrice)` directly from `ix` bytes
      `2 + i * 18` and `(execPrice, fillQty)` directly from `matcherCtx` (`slot 5`) at offset `16 + i * 16`:
      * enforces `mode ∈ {0, 1, 4}`, `0 < maxQty`, `0 < execPrice ≤ MAX_PRICE`, `0 < fillQty ≤ maxQty`,
      * enforces **User Limit Price**: `0 < limitPrice → (takerBuys → execPrice ≤ limitPrice) ∧ (¬ takerBuys → limitPrice ≤ execPrice)`
        where `takerBuys := (mode ≠ 1 ∧ takerIsLong ≠ 0) ∨ (mode = 1 ∧ takerIsLong = 0)`,
      * pins committed `mcAcct2` at `metas[5].key` and live market `mAcct1`/`mAcct2` at `metas[6+i].key`
        (`markPrice, imBps, mmBps, maxMoveBps` preserved, Cut 9a `openCapBps = imBps - mmBps` &
        `issue20_openSpreadCapBps_bounds`), and enforces `|execPrice - markPrice| ≤ ⌊markPrice * openCapBps / 10_000⌋`
        whenever `mode = 0 ∨ limitPrice = 0`. -/
theorem proofA_op23_chain_limit_price_exact
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState)
    (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let k := (byteArrayRead ix 1).toNat
    1 ≤ k ∧ k ≤ MAX_LEGS.toNat ∧ 6 + k ≤ metas.length ∧ 2 + k * 18 ≤ ix.size ∧
    ∀ (i : Nat) (_hiK : i < k) (hSlot : 6 + i < metas.length) (hMcSlot : 5 < metas.length),
      let mode := byteArrayRead ix (2 + i * 18)
      let takerIsLong := byteArrayRead ix (2 + i * 18 + 1)
      let maxQty := byteArrayReadU64 ix (2 + i * 18 + 2)
      let limitPrice := byteArrayReadU64 ix (2 + i * 18 + 10)
      let takerBuys := (mode ≠ 1 ∧ takerIsLong ≠ 0) ∨ (mode = 1 ∧ takerIsLong = 0)
      let mcData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      let execPrice := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16))
      let fillQty := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16 + 8))
      (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty.toNat ∧
      0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
      0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
      (0 < limitPrice.toNat →
        (takerBuys → execPrice.toNat ≤ limitPrice.toNat) ∧
        (¬ takerBuys → limitPrice.toNat ≤ execPrice.toNat)) ∧
      ∃ (mcAcct2 mAcct1 mAcct2 : ChainAcct),
        (commitTx c metas signers sPost).accts (metas[5]'hMcSlot).key = some mcAcct2 ∧
        (16 + (i + 1) * 16 ≤ mcAcct2.data.size →
          byteArrayReadU64 mcAcct2.data (16 + i * 16) = execPrice ∧
          byteArrayReadU64 mcAcct2.data (16 + i * 16 + 8) = fillQty) ∧
        c.accts (metas[6 + i]'hSlot).key = some mAcct1 ∧
        (commitTx c metas signers sPost).accts (metas[6 + i]'hSlot).key = some mAcct2 ∧
        isLiveMktAcct df.percProgId mAcct1 ∧ isLiveMktAcct df.percProgId mAcct2 ∧
        acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
        acctMktImBps mAcct2 = acctMktImBps mAcct1 ∧
        acctMktMmBps mAcct2 = acctMktMmBps mAcct1 ∧
        acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 ∧
        ((acctMktMmBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
          (acctMktOpenSpreadCapBps mAcct1).toNat =
            (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat ∧
          ((acctMktMmBps mAcct1).toNat + (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
            (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktOpenSpreadCapBps mAcct1).toNat ∧
            (acctMktMmBps mAcct1).toNat + (acctMktOpenSpreadCapBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat)) ∧
        ((mode = 0 ∨ limitPrice = 0) →
          natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
            mulDivNat (acctMktMarkPrice mAcct1).toNat
              (acctMktOpenSpreadCapBps mAcct1).toNat BPS_DEN.toNat) := by
  let s := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  let sOrig := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hMemEqOrig : s.mem = sOrig.mem := serializeTxWithCpi_mem c metas signers ix df.percProgId hCpi
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hLenMetas : specs.length = metas.length := txAccSpecs_length c metas signers
  obtain ⟨k, hkEq, hkPos, hkLe, hLen6k, hIx2k, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5,
    hWrt5Mem, hLen0, hLen1, hLen3, hOwn5, hMpNeProg, hMcLenNat,
    curSlot, st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0,
    hC12_0, hC12_8, hC12_16, hC12_24, hC12_32, hC12_40, hC12_48, hRest⟩ :=
    op23_parse_prefix_spec hB hCall
  have hKByte : k.toNat = (byteArrayRead ix 1).toNat := by
    have h1 : s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = byteArrayRead ix 1 := by
      unfold SvmState.readU8
      rw [congrFun hMemEqOrig _]
      exact serializeTx_ix_readU8 c metas signers ix df.percProgId hB 1 (by omega)
    rw [hkEq, h1, UInt8.toNat_toUInt64]
  have hProgIdEq : readPubkey sOrig (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId :=
    serializeTx_progId_eq c metas signers ix df.percProgId hB
  have hno := hB.2.2
  have hSz64 : UInt64.size = 2 ^ 64 := rfl
  have hTot : accOffsetNat specs specs.length ≤ totalAccsBytes specs := accOffsetNat_le_total (Nat.le_refl _)
  have hAfterNat : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length := by
    unfold afterAccsPtr; exact hv.accPtr_toNat (Nat.le_refl _)
  dsimp only [specs] at hTot hAfterNat
  have hIxPtrNat : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = ACC_MEM_LO.toNat + 16 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := by
    have h8n : (8 : UInt64).toNat = 8 := rfl
    dsimp only [specs]; rw [u64_add_toNat_noWrap (by rw [hAfterNat, h8n]; omega), hAfterNat, h8n]; omega
  have hProgPtrNat : (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat =
      ACC_MEM_LO.toNat + 16 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length + ix.size := by
    have hIxU : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' (by omega)
    dsimp only [specs] at hIxPtrNat ⊢
    rw [u64_add_toNat_noWrap (by rw [hIxPtrNat, hIxU]; omega), hIxPtrNat, hIxU]
  have hIxOk : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8).toNat ∧
      (afterAccsPtr ACC_MEM_LO specs + 8).toNat + 2 + k.toNat * 18 < 2 ^ 64 := by
    dsimp only [specs] at hIxPtrNat ⊢; rw [hIxPtrNat]; exact ⟨by omega, by omega⟩
  have hProgOk : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat ∧
      (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64 := by
    dsimp only [specs] at hProgPtrNat ⊢; rw [hProgPtrNat]; exact ⟨by omega, by omega⟩
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd1
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd4
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd5
  have hOr0 : (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = DexOff.size.toNat := by
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hI0.2.1; rw [hMax10k] at this; omega) rfl
    have hEq := readU64_eq_of_mem_agree (s1 := s) (s2 := sOrig)
      (p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)
      (by rw [h80]; have := hI0.2.1; rw [hMax10k] at this; omega)
      (fun x _ => congrFun hMemEqOrig x)
    have h := congrArg UInt64.toNat (hI0.2.2.2.2.2.2.1.symm.trans (hEq.symm.trans hLen0))
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI0.2.1; omega)] at h
  have hOr1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PflOff.size.toNat := by
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hI1.2.1; rw [hMax10k] at this; omega) rfl
    have hEq := readU64_eq_of_mem_agree (s1 := s) (s2 := sOrig)
      (p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accDataLenOffset)
      (by rw [h80]; have := hI1.2.1; rw [hMax10k] at this; omega)
      (fun x _ => congrFun hMemEqOrig x)
    have h := congrArg UInt64.toNat (hI1.2.2.2.2.2.2.1.symm.trans (hEq.symm.trans hLen1))
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI1.2.1; omega)] at h
  have hOr3 : (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = PflOff.size.toNat := by
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hI3.2.1; rw [hMax10k] at this; omega) rfl
    have hEq := readU64_eq_of_mem_agree (s1 := s) (s2 := sOrig)
      (p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset)
      (by rw [h80]; have := hI3.2.1; rw [hMax10k] at this; omega)
      (fun x _ => congrFun hMemEqOrig x)
    have h := congrArg UInt64.toNat (hI3.2.2.2.2.2.2.1.symm.trans (hEq.symm.trans hLen3))
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI3.2.1; omega)] at h
  have hMcSzGe : 16 + k.toNat * 16 ≤ (c.acctOrEmpty (metas[5]'(by omega)).key).data.size := by
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hI5.2.1; rw [hMax10k] at this; omega) rfl
    have hEq := readU64_eq_of_mem_agree (s1 := s) (s2 := sOrig)
      (p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)
      (by rw [h80]; have := hI5.2.1; rw [hMax10k] at this; omega)
      (fun x _ => congrFun hMemEqOrig x)
    have h := congrArg UInt64.toNat (hI5.2.2.2.2.2.2.1.symm.trans hEq.symm)
    rw [UInt64.toNat_ofNat_of_lt' (by have := hI5.2.1; omega)] at h
    rw [h]; exact hMcLenNat
  let mktArr : Ptr := STACK_MEM_HI - 104
  let reqBuf : Ptr := STACK_MEM_HI - 520
  let ctxBuf : Ptr := STACK_MEM_HI - 576
  have hMktArrNat : mktArr.toNat = 0x300000000 - 104 := by decide
  have hReqBufNat : reqBuf.toNat = 0x300000000 - 520 := by decide
  have hCtxBufNat : ctxBuf.toNat = 0x300000000 - 576 := by decide
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨afterMkts, sPrep, hPrep, hRest⟩
  have hSt12Orig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = sOrig.mem x := fun x hx =>
    (hSt12Acc x hx).trans (congrFun hMemEqOrig x)
  dsimp only [specs] at hIxOk hProgOk
  have hPrepS := op23_prepLoop_rule4_spec (progId := df.percProgId) hB (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) mktArr reqBuf ctxBuf k curSlot
    hkLe hLen6k (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
    0 (Nat.zero_le _) afterMkts st12 sPrep hSt12Orig hC12_0 hC12_8 hC12_16 hC12_24 hC12_32 hC12_40 hC12_48
    hIxOk hProgOk ⟨hI0.1, by have := hI0.2.1; omega⟩ (fun _ h => by have : (0 : UInt64).toNat = 0 := rfl; omega) hPrep
  rcases hPrepS with ⟨rfl, hPrepSp, hPrepCpi, hPrepAcc, hPrepReq, hPrepCtx, hPrepMkts⟩
  have hPrepSpEq : sPrep.stackSp = ctxBuf := hPrepSp.trans hSt12Sp
  have hPrepCpiEq : sPrep.cpiHandler = hCpi := hPrepCpi.trans hSt12Cpi
  have hPrepAccOrig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx =>
    (hPrepAcc x (by omega)).trans (hSt12Acc x hx)
  have hPrepReq0 : sPrep.mem reqBuf = 2 := by
    rw [hPrepReq reqBuf (Or.inl (by omega)) (Or.inl (by omega))]; exact hSt12Req0
  have hShiftMask : (((32 + k * 48) <<< 8) ||| 1) &&& 3 = 1 ∧ (((32 + k * 48) <<< 8) ||| 3) &&& 3 = 3 := by
    have hk8 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
      have h1 : k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 := by omega
      rcases h1 with h | h | h | h | h | h | h | h <;> first
        | exact Or.inl (UInt64.toNat_inj.mp h) | exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
        | exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))) | exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))))))
    rcases hk8 with h | h | h | h | h | h | h | h <;> (rw [h]; decide)
  have hPrepRdPk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey sPrep p = readPubkey sOrig p :=
    fun p hp1 hp2 => readPubkey_eq_of_mem_agree hp2 fun x hx =>
      (hPrepAccOrig x (by unfold inSpanNat at hx; omega)).trans (by rw [hMemEqOrig])
  have hPrepDL5 : sPrep.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) =
      sOrig.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) := by
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hI5.2.1; rw [hMax10k] at this; omega) rfl
    exact readU64_eq_of_mem_agree (by rw [h80]; have := hI5.2.1; rw [hMax10k] at this; omega)
      fun x hx => (hPrepAccOrig x (by unfold inSpanNat at hx; rw [h80] at hx; omega)).trans (by rw [hMemEqOrig])
  have hNotSelfPrep : readPubkey sPrep (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) ≠ df.percProgId := by
    have hKp := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (by have := hI4.2.1; rw [hMax10k] at this; omega)
    have hEqS : readPubkey sOrig (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) =
        readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) :=
      readPubkey_eq_of_mem_agree (by rw [hKp]; omega) (fun x _ => (congrFun hMemEqOrig x).symm)
    rw [hPrepRdPk _ (by rw [hKp]; have := hI4.1; omega) (by rw [hKp]; omega), hEqS]; exact hMpNeProg
  have hCpiOut : ∃ sCpi,
      sCpi.stackSp = ctxBuf - 256 ∧
      (∀ a : UInt64, ctxBuf.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → sCpi.mem a = sPrep.mem a) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ ((accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ a.toNat ∧
           a.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) →
        sCpi.mem a = sOrig.mem a) ∧
      (do
        Program.validateMatcherHeader (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
          (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 8) + 1)
        let trailCnt := if UInt64.ofNat metas.length > 6 + k then UInt64.ofNat metas.length - (6 + k) else 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
        storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 k
        storeU64 freshCtx 24 (accPtr ACC_MEM_LO specs (6 + k.toNat)); storeU64 freshCtx 32 trailCnt
        let argsBuf ← stackAlloc 40; storeU64 argsBuf 32 freshCtx
        storeU64 ctxBuf 0 (afterAccsPtr ACC_MEM_LO specs + 8); storeU64 ctxBuf 8 mktArr
        storeU64 ctxBuf 16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
        storeU64 ctxBuf 24 k; storeU64 ctxBuf 32 argsBuf
        Program.settleMatcherOffersLoop (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
          ctxBuf 0) sCpi = .ok () sPost := by
    have hMcLenOf : (sOrig.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (metas[5]'(by omega)).key).data.size := by
      have h := congrArg UInt64.toNat hI5.2.2.2.2.2.2.1
      change (sOrig.readU64 _).toNat = _ at h
      rwa [UInt64.toNat_ofNat_of_lt' (by have := hI5.2.1; omega)] at h
    by_cases hN7k : UInt64.ofNat metas.length ≥ 7 + k
    · simp only [hN7k, ↓reduceIte] at hRest
      have hLen7k : 6 + k.toNat < metas.length := by
        have h7k : (7 + k).toNat = 7 + k.toNat := u64_add_toNat_noWrap (by have : (7 : UInt64).toNat = 7 := rfl; omega)
        have hMetasU : (UInt64.ofNat metas.length).toNat = metas.length := by
          rw [← hLenMetas, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
        have hLe := UInt64.le_iff_toNat_le.mp hN7k; rw [h7k, hMetasU] at hLe; omega
      have ⟨hNdExB, hRest⟩ := bind_require_ok (bind_rawLoadU8_ok hRest)
      have hNdEx : (specs[6 + k.toNat]'(by rw [hLenMetas]; exact hLen7k)).isDup = false := by
        have hLoEx : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs (6 + k.toNat)).toNat := by
          rw [hv.accPtr_toNat (by rw [hLenMetas]; exact Nat.le_of_lt hLen7k)]; have := hv.aboveAccLo; omega
        exact nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; exact hLen7k)
          (by rw [← hPrepAccOrig _ hLoEx]; exact beq_iff_eq.mp hNdExB)
      have hIEx := serializeTx_slot_info c metas signers ix df.percProgId hB hLen7k hNdEx
      rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sCpi, hCpiCall, hRest⟩
      have hKeyNe : ∀ idx (hi : idx < metas.length) (hne : idx ≠ 5)
          (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hLenMetas]; exact hi)).isDup = false)
          (hI : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat ∧
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 88 + (c.acctOrEmpty (metas[idx]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64),
          readPubkey sPrep (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) ≠
          readPubkey sPrep (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) := fun idx hi hne hnd hI => by
        have hK1 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hI.2; rw [hMax10k] at this; omega)
        have hK5 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hI5.2.1; rw [hMax10k] at this; omega)
        rw [hPrepRdPk _ (by rw [hK1]; omega) (by rw [hK1]; omega),
            hPrepRdPk _ (by rw [hK5]; omega) (by rw [hK5]; omega)]
        have hIidx := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
        rw [show readPubkey sOrig (AccountView.keyPtr _) = (metas[idx]'hi).key from hIidx.2.2.2.1,
            show readPubkey sOrig (AccountView.keyPtr _) = (metas[5]'(by omega)).key from hI5.2.2.2.1]
        exact txAccSpecs_nonDup_key_ne c metas signers hi (by omega) hne hnd hnd5
      dsimp only [specs] at hIEx hMcLenOf
      have hF := op23_cpi_frame hPol (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5)
        (accPtr ACC_MEM_LO specs (6 + k.toNat)) (accPtr ACC_MEM_LO specs 3) reqBuf (((32 + k * 48) <<< 8) ||| 3) sPrep sCpi
        hPrepCpiEq (by rw [hPrepSpEq, hCtxBufNat]; omega) (by rw [hPrepSpEq, hCtxBufNat]; omega) (Or.inr hShiftMask.2)
        hPrepReq0 (by rw [hPrepSpEq]; omega) hNotSelfPrep
        ⟨hI4.1, by dsimp only [specs]; have := hI4.2.1; rw [hMax10k] at this; omega⟩
        ⟨hI5.1, by dsimp only [specs] at hPrepDL5 ⊢; rw [hPrepDL5, hMcLenOf]; have := hI5.2.1; rw [hMax10k] at this; omega⟩
        (fun _ => ⟨hIEx.1, by dsimp only [specs]; have := hIEx.2.1; rw [hMax10k] at this; omega,
          hI3.1, by dsimp only [specs]; have := hI3.2.1; rw [hMax10k] at this; omega,
          hKeyNe (6 + k.toNat) hLen7k (by omega) hNdEx ⟨hIEx.1, hIEx.2.1⟩,
          hKeyNe 3 (by omega) (by decide) hnd3 ⟨hI3.1, hI3.2.1⟩⟩) hCpiCall
      dsimp only [specs] at hF hPrepDL5
      rw [hPrepSpEq, hPrepDL5, hMcLenOf] at hF
      exact ⟨sCpi, hF.1, hF.2.1, fun a ha1 ha2 => (hF.2.2 a ha1 ha2).trans ((hPrepAccOrig a ha1).trans (by rw [hMemEqOrig])), hRest⟩
    · simp only [hN7k, ↓reduceIte] at hRest
      rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sCpi, hCpiCall, hRest⟩
      have hMask1 := hShiftMask.1
      dsimp only [specs] at hMcLenOf
      have hF := op23_cpi_frame hPol (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0
        reqBuf (((32 + k * 48) <<< 8) ||| 1) sPrep sCpi
        hPrepCpiEq (by rw [hPrepSpEq, hCtxBufNat]; omega) (by rw [hPrepSpEq, hCtxBufNat]; omega) (Or.inl hMask1)
        hPrepReq0 (by rw [hPrepSpEq]; omega) hNotSelfPrep
        ⟨hI4.1, by dsimp only [specs]; have := hI4.2.1; rw [hMax10k] at this; omega⟩
        ⟨hI5.1, by dsimp only [specs] at hPrepDL5 ⊢; rw [hPrepDL5, hMcLenOf]; have := hI5.2.1; rw [hMax10k] at this; omega⟩
        (fun h3 => absurd (hMask1.symm.trans h3) (by decide)) hCpiCall
      dsimp only [specs] at hF hPrepDL5
      rw [hPrepSpEq, hPrepDL5, hMcLenOf] at hF
      exact ⟨sCpi, hF.1, hF.2.1, fun a ha1 ha2 => (hF.2.2 a ha1 ha2).trans ((hPrepAccOrig a ha1).trans (by rw [hMemEqOrig])), hRest⟩
  rcases hCpiOut with ⟨sCpi, hCpiSp, hCpiStk, hCpiAcc, hRest⟩
  obtain ⟨sf13, hSf13Sp, hSf13Out, hSf13Ctx0, hSf13Ctx8, hSf13Ctx16, hSf13Ctx24, hSf13Ctx32, hRest⟩ :=
    op23_post_cpi_setup rfl hCpiSp hRest
  have hSf13MktArr : ∀ j, 0 ≤ j → j < k.toNat → sf13.readU64 (mktArr + UInt64.ofNat (j * 8)) = accPtr ACC_MEM_LO specs (6 + j) := fun j _ hj => by
    have hRd : sf13.readU64 (mktArr + UInt64.ofNat (j * 8)) = sPrep.readU64 (mktArr + UInt64.ofNat (j * 8)) :=
      readU64_eq_of_mem_agree (by rw [u64_add_ofNat_toNat_noWrap (by omega), hMktArrNat]; omega) fun x hx => by
        unfold inSpanNat at hx; rw [u64_add_ofNat_toNat_noWrap (by omega), hMktArrNat] at hx
        exact (hSf13Out x (by omega)).trans (hCpiStk x (by omega) (by omega))
    exact hRd.trans (hPrepMkts j (Nat.zero_le _) hj).2.2.2.2.2.1
  have hSlotDisjCpi5 : ∀ {idx : Nat} (hi : idx < metas.length) (hne5 : idx ≠ 5)
      (hnd : (specs[idx]'(by rw [hLenMetas]; exact hi)).isDup = false) {sz : UInt64},
      sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) sz x →
        ¬ ((accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ x.toNat ∧
           x.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) := by
    intro idx hi hne5 hnd sz hsz x hx
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hi (by omega) hne5 hnd hnd5
    have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
    have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hIi.2.1; rw [hMax10k] at this; omega)
    dsimp only [specs] at hx ⊢
    unfold inSpan at hx; rw [hDP] at hx; rcases hD with h | h <;> omega
  have hIxDisjCpi5 : ∀ x : UInt64, inSpan (afterAccsPtr ACC_MEM_LO specs + 8) (UInt64.ofNat (2 + k.toNat * 18)) x →
      ¬ ((accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ x.toNat ∧
         x.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) := by
    intro x hx
    have hE5 := serializeTx_nonDup_end_le_afterAccsPtr c metas signers ix df.percProgId hB (by omega) hnd5
    have hTotEq : totalAccsBytes (txAccSpecs c metas signers) = accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := rfl
    have hAft5 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := by
      unfold afterAccsPtr; exact (serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB).accPtr_toNat (Nat.le_refl _)
    dsimp only [specs] at hE5 hIxPtrNat hx ⊢
    unfold inSpan at hx; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hIxPtrNat] at hx
    omega
  have hSf13IxEq : ∀ x : UInt64, inSpan (afterAccsPtr ACC_MEM_LO specs + 8) (UInt64.ofNat (2 + k.toNat * 18)) x →
      sf13.mem x = sOrig.mem x := fun x hx =>
    (hSf13Out x (by dsimp only [specs] at hx; unfold inSpan at hx; rw [hIxPtrNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hx; omega)).trans
      (hCpiAcc x (by dsimp only [specs] at hx; unfold inSpan at hx; rw [hIxPtrNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hx; omega) (hIxDisjCpi5 x hx))
  have hSf13SlotEq : ∀ {idx : Nat} (hi : idx < metas.length) (hne5 : idx ≠ 5)
      (hnd : (specs[idx]'(by rw [hLenMetas]; exact hi)).isDup = false) {sz : UInt64},
      sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) sz x → sf13.mem x = sOrig.mem x := by
    intro idx hi hne5 hnd sz hsz x hx
    exact (hSf13Out x (by
        have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
        have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hIi.2.1; rw [hMax10k] at this; omega)
        dsimp only [specs] at hx; unfold inSpan at hx; rw [hDP] at hx; omega)).trans
        (hCpiAcc x (by
          have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
          have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hIi.2.1; rw [hMax10k] at this; omega)
          dsimp only [specs] at hx; unfold inSpan at hx; rw [hDP] at hx; omega) (hSlotDisjCpi5 hi hne5 hnd hsz x hx))
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; rw [hMax10k] at this; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; rw [hMax10k] at this; omega)
  have hDP3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by have := hI3.2.1; rw [hMax10k] at this; omega)
  have hDP5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hI5.2.1; rw [hMax10k] at this; omega)
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) :=
    ⟨by dsimp only [specs]; rw [hDP0]; have := hI0.1; omega, by dsimp only [specs]; rw [hDP0]; have h := hI0.2.1; rw [hOr0] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hfTV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) :=
    ⟨by dsimp only [specs]; rw [hDP1]; have := hI1.1; omega, by dsimp only [specs]; rw [hDP1]; have h := hI1.2.1; rw [hOr1] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hfLV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) :=
    ⟨by dsimp only [specs]; rw [hDP3]; have := hI3.1; omega, by dsimp only [specs]; rw [hDP3]; have h := hI3.2.1; rw [hOr3] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hMktNd : ∀ j (hj : j < k.toNat), (specs[6 + j]'(by rw [hLenMetas]; omega)).isDup = false :=
    fun j hj => (hPrepMkts j (Nat.zero_le _) hj).1
  have hMktOr : ∀ j (hj : j < k.toNat), (c.acctOrEmpty (metas[6 + j]'(by omega)).key).data.size = MktOff.size.toNat := fun j hj => by
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) (hMktNd j hj)
    have h := congrArg UInt64.toNat (hIj.2.2.2.2.2.2.1.symm.trans (show sOrig.readU64 _ = _ from (hPrepMkts j (Nat.zero_le _) hj).2.2.2.1))
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hIj.2.1; omega)] at h
  have hMktV : ∀ j (hj : j < k.toNat), MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) := fun j hj => by
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) (hMktNd j hj)
    have hDPj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) (by have := hIj.2.1; rw [hMax10k] at this; omega)
    exact ⟨by dsimp only [specs]; rw [hDPj]; have := hIj.1; omega, by dsimp only [specs]; rw [hDPj]; have h := hIj.2.1; rw [hMktOr j hj] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hIxDisjSlot : ∀ {idx : Nat} (hi : idx < metas.length)
      (hnd : (specs[idx]'(by rw [hLenMetas]; exact hi)).isDup = false) {sz : UInt64},
      sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size →
      spansDisjoint (afterAccsPtr ACC_MEM_LO specs + 8) (UInt64.ofNat (2 + k.toNat * 18))
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) sz := by
    intro idx hi hnd sz hsz
    have hE := serializeTx_nonDup_end_le_afterAccsPtr c metas signers ix df.percProgId hB hi hnd
    have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
    have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hIi.2.1; rw [hMax10k] at this; omega)
    have hAftIdx : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := by
      unfold afterAccsPtr; exact (serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB).accPtr_toNat (Nat.le_refl _)
    dsimp only [specs] at hE hDP hIxPtrNat ⊢
    unfold spansDisjoint; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hDP, hIxPtrNat]; omega
  have hSf13Modes : ∀ j, 0 ≤ j → j < k.toNat →
      let m := sf13.readU8 ((afterAccsPtr ACC_MEM_LO specs + 8) + UInt64.ofNat (2 + j * 18))
      m = 0 ∨ m = 1 ∨ m = 4 := fun j _ hj => by
    have hIn : inSpan (afterAccsPtr ACC_MEM_LO specs + 8) (UInt64.ofNat (2 + k.toNat * 18))
        ((afterAccsPtr ACC_MEM_LO specs + 8) + UInt64.ofNat (2 + j * 18)) := by
      have hMul : (j + 1) * 18 ≤ k.toNat * 18 := Nat.mul_le_mul_right 18 hj
      rw [Nat.add_mul, Nat.one_mul] at hMul
      unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    dsimp only; unfold SvmState.readU8; rw [hSf13IxEq _ hIn]
    exact (hPrepMkts j (Nat.zero_le _) hj).2.2.2.2.2.2.1
  have hSf13SpNat : (STACK_MEM_HI - 912).toNat = 0x300000000 - 912 := by decide
  have hLoop := op23_settleLoop_rule4_spec
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
    (afterAccsPtr ACC_MEM_LO specs + 8) mktArr
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)) (STACK_MEM_HI - 912) ctxBuf k
    (fun j => accPtr ACC_MEM_LO specs (6 + j)) hkLe hdV hfTV hfLV
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd0 hnd3 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr3]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd1 hnd3 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr3]; exact Nat.le_refl _))
    hMktV
    (fun j hj => slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by omega) hnd0 (hMktNd j hj) (by rw [hOr0]; exact Nat.le_refl _) (by rw [hMktOr j hj]; exact Nat.le_refl _))
    (fun j hj => slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by omega) (hMktNd j hj) hnd1 (by rw [hMktOr j hj]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _))
    (fun j hj => slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by omega) (hMktNd j hj) hnd3 (by rw [hMktOr j hj]; exact Nat.le_refl _) (by rw [hOr3]; exact Nat.le_refl _))
    (fun j1 j2 hj1 hj2 hne => slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by omega) (hMktNd j1 hj1) (hMktNd j2 hj2) (by rw [hMktOr j1 hj1]; exact Nat.le_refl _) (by rw [hMktOr j2 hj2]; exact Nat.le_refl _))
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    hIxOk
    (hIxDisjSlot (by omega) hnd0 (by rw [hOr0]; exact Nat.le_refl _))
    (hIxDisjSlot (by omega) hnd1 (by rw [hOr1]; exact Nat.le_refl _))
    (hIxDisjSlot (by omega) hnd3 (by rw [hOr3]; exact Nat.le_refl _))
    (fun j hj => hIxDisjSlot (by omega) (hMktNd j hj) (by rw [hMktOr j hj]; exact Nat.le_refl _))
    ⟨by dsimp only [specs]; rw [hDP5]; have := hI5.1; omega, by dsimp only [specs]; rw [hDP5]; have := hI5.2.1; rw [hMax10k] at this; omega⟩
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd5 hnd0 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hOr0]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd5 hnd1 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hOr1]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd5 hnd3 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hOr3]; exact Nat.le_refl _))
    (fun j hj => slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by omega) hnd5 (hMktNd j hj) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hMktOr j hj]; exact Nat.le_refl _))
    0 (Nat.zero_le _) sf13 sPost
    (by unfold StackRoom; rw [hSf13Sp]; omega)
    (by rw [hSf13Sp]; omega) (by rw [hSf13Sp]; omega) (by rw [hSf13Sp]; omega)
    hSf13Ctx0 hSf13Ctx8 hSf13Ctx16 hSf13Ctx24 hSf13Ctx32 hSf13MktArr hSf13Modes hRest
  rcases hLoop with ⟨hLoopMem, _, hLoopPost⟩
  rw [← hKByte]
  refine ⟨hkPos, hkLe, hLen6k, hIx2k, fun i hiK hSlot hMcSlot => ?_⟩
  exact op23_rule4_leg_post_step df c metas signers ix hB k hLen6k hIx2k i hiK hSlot hMcSlot
    hnd0 hnd1 hnd3 hnd5
    (by rw [← hMemEqOrig]; exact hWrt5Mem)
    hMktNd hMktOr hMktV hOr0 hOr1 hOr3 hMcSzGe hIxPtrNat hIxOk hProgIdEq sf13 sPost
    (fun x hx hNot5 => (hSf13Out x (Nat.le_trans (by decide : 12884901888 - 520 ≤ ACC_MEM_LO.toNat) hx)).trans (hCpiAcc x hx hNot5))
    hSf13IxEq hSf13SlotEq hLoopMem
    (hSf13Modes i (Nat.zero_le _) hiK)
    (hPrepMkts i (Nat.zero_le _) hiK).2.1
    (hPrepMkts i (Nat.zero_le _) hiK).2.2.1
    (hPrepMkts i (Nat.zero_le _) hiK).2.2.2.2.1
    (hLoopPost i (Nat.zero_le _) hiK)

/-- **Proof A, Rule 4 Unified (`proofA_op11_op23_user_limit_price_exact`)**:
    Unifies Issue `#20` / Cut 9a (`openCapBps = imBps - mmBps`, `maxMoveBps ≤ openCapBps`,
    `mmBps + openCapBps ≤ imBps`) with BOTH compiled chain-level handlers directly on
    `(c, commitTx c …)` and `ix` bytes:
    1. `Program.handleTrade` (`Op 11`): exact `execPrice` spread clamp on opening/increasing fills,
    2. `Program.handleTradeWithMatcher` (`Op 23`): exact per-leg `limitPrice` enforcement
       (`limitPrice > 0 → (takerBuys → execPrice ≤ limitPrice) ∧ (¬ takerBuys → limitPrice ≤ execPrice)`)
       and opening spread clamp across all `k ∈ [1..8]` fill legs under ANY `CpiPolicyAgave`. -/
theorem proofA_op11_op23_user_limit_price_exact :
    (∀ imBps mmBps maxMoveBps : Nat,
      mmBps + maxMoveBps ≤ imBps →
      let cap := imBps - mmBps
      maxMoveBps ≤ cap ∧ mmBps + cap ≤ imBps) ∧
    (∀ (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (sPost : SvmState),
      AgaveTxBounds c metas signers ix →
      Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost →
      6 ≤ metas.length ∧ 10 ≤ ix.size ∧
      let mode := byteArrayRead ix 1
      let qty := byteArrayReadU64 ix 2
      let execPrice := if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0
      0 < qty.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
      (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
      ∀ (_h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
        (h3 : 3 < metas.length) (h4 : 4 < metas.length) (h5 : 5 < metas.length),
        (metas[2]'h2).key ≠ (metas[4]'h4).key ∧
        (metas[3]'h3).key ∈ signers ∧ (metas[5]'h5).key ∈ signers ∧
        ∃ mAcct1 mAcct2 : ChainAcct,
          c.accts (metas[1]'h1).key = some mAcct1 ∧
          (commitTx c metas signers sPost).accts (metas[1]'h1).key = some mAcct2 ∧
          isLiveMktAcct df.percProgId mAcct1 ∧ isLiveMktAcct df.percProgId mAcct2 ∧
          acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
          acctMktImBps mAcct2 = acctMktImBps mAcct1 ∧
          acctMktMmBps mAcct2 = acctMktMmBps mAcct1 ∧
          acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 ∧
          ((acctMktMmBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
            (acctMktOpenSpreadCapBps mAcct1).toNat =
              (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat ∧
            ((acctMktMmBps mAcct1).toNat + (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
              (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktOpenSpreadCapBps mAcct1).toNat ∧
              (acctMktMmBps mAcct1).toNat + (acctMktOpenSpreadCapBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat)) ∧
          ((mode = 0 ∨ mode = 2 ∨ mode = 3) → execPrice.toNat ≠ 0 →
            natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
              mulDivNat (acctMktMarkPrice mAcct1).toNat
                (acctMktOpenSpreadCapBps mAcct1).toNat BPS_DEN.toNat)) ∧
    (∀ (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (sPost : SvmState),
      CpiPolicyAgave df.percProgId hCpi →
      AgaveTxBounds c metas signers ix →
      Program.handleTradeWithMatcher ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost →
      let k := (byteArrayRead ix 1).toNat
      1 ≤ k ∧ k ≤ MAX_LEGS.toNat ∧ 6 + k ≤ metas.length ∧ 2 + k * 18 ≤ ix.size ∧
      ∀ (i : Nat) (_hiK : i < k) (hSlot : 6 + i < metas.length) (hMcSlot : 5 < metas.length),
        let mode := byteArrayRead ix (2 + i * 18)
        let takerIsLong := byteArrayRead ix (2 + i * 18 + 1)
        let maxQty := byteArrayReadU64 ix (2 + i * 18 + 2)
        let limitPrice := byteArrayReadU64 ix (2 + i * 18 + 10)
        let takerBuys := (mode ≠ 1 ∧ takerIsLong ≠ 0) ∨ (mode = 1 ∧ takerIsLong = 0)
        let mcData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        let execPrice := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16))
        let fillQty := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16 + 8))
        (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty.toNat ∧
        0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
        0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
        (0 < limitPrice.toNat →
          (takerBuys → execPrice.toNat ≤ limitPrice.toNat) ∧
          (¬ takerBuys → limitPrice.toNat ≤ execPrice.toNat)) ∧
        ∃ (mcAcct2 mAcct1 mAcct2 : ChainAcct),
          (commitTx c metas signers sPost).accts (metas[5]'hMcSlot).key = some mcAcct2 ∧
          (16 + (i + 1) * 16 ≤ mcAcct2.data.size →
            byteArrayReadU64 mcAcct2.data (16 + i * 16) = execPrice ∧
            byteArrayReadU64 mcAcct2.data (16 + i * 16 + 8) = fillQty) ∧
          c.accts (metas[6 + i]'hSlot).key = some mAcct1 ∧
          (commitTx c metas signers sPost).accts (metas[6 + i]'hSlot).key = some mAcct2 ∧
          isLiveMktAcct df.percProgId mAcct1 ∧ isLiveMktAcct df.percProgId mAcct2 ∧
          acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
          acctMktImBps mAcct2 = acctMktImBps mAcct1 ∧
          acctMktMmBps mAcct2 = acctMktMmBps mAcct1 ∧
          acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 ∧
          ((acctMktMmBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
            (acctMktOpenSpreadCapBps mAcct1).toNat =
              (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat ∧
            ((acctMktMmBps mAcct1).toNat + (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
              (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktOpenSpreadCapBps mAcct1).toNat ∧
              (acctMktMmBps mAcct1).toNat + (acctMktOpenSpreadCapBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat)) ∧
          ((mode = 0 ∨ limitPrice = 0) →
            natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
              mulDivNat (acctMktMarkPrice mAcct1).toNat
                (acctMktOpenSpreadCapBps mAcct1).toNat BPS_DEN.toNat)) :=
  ⟨fun imBps mmBps maxMoveBps hGap => T7T8.issue20_openSpreadCapBps_bounds imBps mmBps maxMoveBps hGap,
   fun df c metas signers ix sPost hB hCall =>
     proofA_op11_chain_trade_exec_price_exact df c metas signers ix sPost hB hCall,
   fun df c metas signers ix hCpi sPost hPol hB hCall =>
     proofA_op23_chain_limit_price_exact df c metas signers ix hCpi sPost hPol hB hCall⟩


end Percolator.Verify.ProofA_ExactRules
