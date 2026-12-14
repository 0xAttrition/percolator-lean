import Percolator.Verify.TypedAuthenticModuleCpiWithdraw

/-!
General layout and 7-slot table readback helpers derived directly from 10 non-dup
`ValidSerializedInput` slots (used by both Deposit and Withdraw authentic CPI derivations).
-/
namespace Percolator.Verify.TypedAuthenticModuleLayout

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedInsuranceSpecs

/-- Any two distinct non-dup slots in `txAccSpecs` have distinct pubkeys. -/
theorem nonDup_keys_ne {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hNdi : ((txAccSpecs c metas sg)[i]'(txAccSpecs_length c metas sg ▸ hi)).isDup = false)
    (hNdj : ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false) :
    ((txAccSpecs c metas sg)[i]'(txAccSpecs_length c metas sg ▸ hi)).key ≠
      ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).key := by
  have hfi := (txAccSpecs_nonDup_fields c metas sg hi hNdi).1
  have hfj := (txAccSpecs_nonDup_fields c metas sg hj hNdj).1
  change ((txAccSpecs c metas sg)[i]'(txAccSpecs_length c metas sg ▸ hi)).key = (metas[i]'hi).key at hfi
  change ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).key = (metas[j]'hj).key at hfj
  rw [hfi, hfj]
  exact txAccSpecs_nonDup_key_ne c metas sg hi hj hne hNdi hNdj

/-- Every non-dup slot `k ≠ m` satisfies `accSlotDisjointFrom` against any subspan inside slot `m`'s data. -/
theorem accSlotDisjointFrom_of_slots {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) {k m : Nat}
    (hk : k < specs.length) (hm : m < specs.length) (hne : k ≠ m)
    (hNdk : (specs[k]'hk).isDup = false) (hNdm : (specs[m]'hm).isDup = false)
    {off : UInt64} {w : Nat} (hFit : off.toNat + w ≤ (specs[m]'hm).dataLen.toNat) :
    accSlotDisjointFrom s (accPtr ACC_MEM_LO specs k)
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs m) + off) w := by
  have hbK := nonDup_slot_bounds hv hk hNdk
  have hbM := nonDup_slot_bounds hv hm hNdm
  have hD := slot_disj_other hv hk hm hne
  dsimp only at hbK hbM
  have hDlK := hbK.2.2.1
  rw [hDlK] at hbK
  rw [hbM.2.2.1] at hbM
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hMD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs m)).toNat = (accPtr ACC_MEM_LO specs m).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hMO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs m) + off).toNat =
      (accPtr ACC_MEM_LO specs m).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hMD]
  unfold accSlotDisjointFrom
  dsimp only
  rw [hDlK, hMO]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- General `LiquidityLayout` derived directly from 10 non-dup `ValidSerializedInput` slots. -/
theorem liquidityLayout_of_ten_slots {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId : Pubkey} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le k.isLt hLen)).isDup = false)
    (hSz0 : InsPoolOff.size.toNat ≤ ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le (by decide : 0 < 10) hLen)).dataLen.toNat)
    (hSz1 : InsRecOff.size.toNat ≤ ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le (by decide : 1 < 10) hLen)).dataLen.toNat)
    (hSz4 : MktOff.size.toNat ≤ ((txAccSpecs c metas sg)[4]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le (by decide : 4 < 10) hLen)).dataLen.toNat)
    {pIdx rIdx : List (Fin 10)} (hp : ∀ k ∈ pIdx, k.val ≠ 0) (hr : ∀ k ∈ rIdx, k.val ≠ 1) :
    let s := serializeTxWithCpi c metas sg ix modId hCpi
    let specs := txAccSpecs c metas sg
    let p (k : Fin 10) : AccountView := accPtr ACC_MEM_LO specs k.val
    LiquidityLayout s (p 0) (p 1) (p 3) (p 4) (p 9) (pIdx.map p) (rIdx.map p) := by
  intro s specs p
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId hCpi bounds
  have hSL : 10 ≤ (txAccSpecs c metas sg).length := by
    rw [txAccSpecs_length]
    exact hLen
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hb (k : Fin 10) := nonDup_slot_bounds hv (k := k.val) (Nat.lt_of_lt_of_le k.isLt hSL) (hNd k)
  have hb0 := nonDup_slot_bounds hv (k := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL) (hNd 0)
  have hb1 := nonDup_slot_bounds hv (k := 1) (Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL) (hNd 1)
  have hb4 := nonDup_slot_bounds hv (k := 4) (Nat.lt_of_lt_of_le (by decide : 4 < 10) hSL) (hNd 4)
  have hb9 := nonDup_slot_bounds hv (k := 9) (Nat.lt_of_lt_of_le (by decide : 9 < 10) hSL) (hNd 9)
  dsimp only at hb0 hb1 hb4 hb9
  have hDl4 := hb4.2.2.1
  rw [hb0.2.2.1] at hb0
  rw [hb1.2.2.1] at hb1
  rw [hDl4] at hb4
  rw [hb9.2.2.1] at hb9
  have hD (i j : Fin 10) (hne : i.val ≠ j.val) :=
    slot_disj_other hv (i := i.val) (j := j.val) (Nat.lt_of_lt_of_le i.isLt hSL)
      (Nat.lt_of_lt_of_le j.isLt hSL) hne
  have hDat (k : Fin 10) : (AccountView.dataPtr (p k)).toNat = (p k).toNat + 88 := by
    have hk := hb k
    dsimp only at hk
    rw [hk.2.2.1] at hk
    dsimp only [p, specs]
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hDisjData (i j : Fin 10) (wi wj : UInt64) (hne : i.val ≠ j.val)
      (hwi : wi.toNat ≤ (specs[i.val]'(Nat.lt_of_lt_of_le i.isLt hSL)).dataLen.toNat)
      (hwj : wj.toNat ≤ (specs[j.val]'(Nat.lt_of_lt_of_le j.isLt hSL)).dataLen.toNat) :
      spansDisjoint (AccountView.dataPtr (p i)) wi (AccountView.dataPtr (p j)) wj := by
    have hi := hb i
    have hj := hb j
    have hd := hD i j hne
    dsimp only at hi hj
    rw [hi.2.2.1] at hi
    rw [hj.2.2.1] at hj
    unfold spansDisjoint
    rw [hDat i, hDat j]
    dsimp only [p, specs] at hwi hwj ⊢
    omega
  have hDisjHdr (i j : Fin 10) (wj : UInt64) (hne : i.val ≠ j.val)
      (hwj : wj.toNat ≤ (specs[j.val]'(Nat.lt_of_lt_of_le j.isLt hSL)).dataLen.toNat) :
      spansDisjoint (p i) 88 (AccountView.dataPtr (p j)) wj := by
    have hi := hb i
    have hj := hb j
    have hd := hD i j hne
    dsimp only at hi hj
    rw [hi.2.2.1] at hi
    rw [hj.2.2.1] at hj
    unfold spansDisjoint
    rw [hDat j, h88]
    dsimp only [p, specs] at hwj ⊢
    omega
  have hKeyEq (k : Fin 10) : accKey s (p k) = (specs[k.val]'(Nat.lt_of_lt_of_le k.isLt hSL)).key := by
    have hs := hv.slotsValid k.val (Nat.lt_of_lt_of_le k.isLt hSL)
    simp only [ValidAccSlot, hNd k, Bool.false_eq_true, ↓reduceIte] at hs
    exact hs.2.2.2.2.1
  have hMktDlNW : (s.readU64 (p 4 + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    change ((serializeTxWithCpi c metas sg ix modId hCpi).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
    rw [hDl4]
    exact hb4.2.2.2.1
  have hp0 : inAccMem (p 0) (88 + InsPoolOff.size.toNat) := by
    change inAccMem (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) (88 + InsPoolOff.size.toNat)
    exact ⟨by omega, by omega⟩
  have hp1 : inAccMem (p 1) (88 + InsRecOff.size.toNat) := by
    change inAccMem (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) (88 + InsRecOff.size.toNat)
    exact ⟨by omega, by omega⟩
  have hp4 : inAccMem (p 4) (88 + MktOff.size.toNat) := by
    change inAccMem (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) (88 + MktOff.size.toNat)
    exact ⟨by omega, by omega⟩
  have hp9 : inAccMem (p 9) 88 := by
    change inAccMem (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9) 88
    exact ⟨by omega, by omega⟩
  refine ⟨hp0, hp1, hp4, hp9, hMktDlNW,
    hDisjData 1 0 _ _ (by decide) hSz1 hSz0, hDisjData 1 4 _ _ (by decide) hSz1 hSz4,
    hDisjData 0 4 _ _ (by decide) hSz0 hSz4, hDisjHdr 9 0 _ (by decide) hSz0,
    hDisjHdr 9 1 _ (by decide) hSz1, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact accSlotDisjointFrom_of_slots hv (Nat.lt_of_lt_of_le k.isLt hSL)
      (Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL) (hp k hk) (hNd k) (hNd 0)
      (off := InsPoolOff.totalShares) (w := 8) (by
        have h24 : InsPoolOff.totalShares.toNat + 8 ≤ InsPoolOff.size.toNat := by decide
        omega)
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    have h0 : (AccountView.dataPtr (p 1) + 0) = AccountView.dataPtr (p 1) := u64_add_0 _
    rw [← h0]
    exact accSlotDisjointFrom_of_slots hv (Nat.lt_of_lt_of_le k.isLt hSL)
      (Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL) (hr k hk) (hNd k) (hNd 1)
      (off := 0) (w := InsRecOff.size.toNat) (by
        have h0n : (0 : UInt64).toNat = 0 := rfl
        omega)
  · rw [hKeyEq 3, hKeyEq 4]
    exact nonDup_keys_ne (Nat.lt_of_lt_of_le (by decide : 3 < 10) hLen)
      (Nat.lt_of_lt_of_le (by decide : 4 < 10) hLen) (by decide) (hNd 3) (hNd 4)

/-- Reads of the 7-slot pointer table written by `stackAlloc 56` and 7 `storeU64` calls. -/
theorem accs7_table_reads {v0 v1 v2 v3 v4 v5 v6 accs : UInt64} {s t : SvmState}
    (hRoom : 56 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : (do
      let accs7 ← stackAlloc 56
      storeU64 accs7 0 v0
      storeU64 accs7 8 v1
      storeU64 accs7 16 v2
      storeU64 accs7 24 v3
      storeU64 accs7 32 v4
      storeU64 accs7 40 v5
      storeU64 accs7 48 v6
      pure accs7) s = .ok accs t) :
    t.readU64 (accs + 0) = v0 ∧ t.readU64 (accs + 8) = v1 ∧ t.readU64 (accs + 16) = v2 ∧
    t.readU64 (accs + 24) = v3 ∧ t.readU64 (accs + 32) = v4 ∧ t.readU64 (accs + 40) = v5 ∧
    t.readU64 (accs + 48) = v6 := by
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAlign56 : ((56 : UInt64) + 7 &&& 18446744073709551608) = 56 := by decide
  simp only [stackAlloc, storeU64, rawStoreU64, Bind.bind, SolanaM.bind, Pure.pure,
    SolanaM.pure] at hRun
  cases hRun
  simp only [hAlign56]
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have hLe56 : (56 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr (by omega)
  have hBase : (s.stackSp - 56).toNat = s.stackSp.toNat - 56 := by
    rw [UInt64.toNat_sub_of_le s.stackSp 56 hLe56, h56]
  have hOff (c : UInt64) (hc : c.toNat + 8 ≤ 56) :
      (s.stackSp - 56 + c).toNat = (s.stackSp - 56).toNat + c.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hRd (st : SvmState) (c d : UInt64) (v : UInt64) (hc : c.toNat + 8 ≤ 56) (hd : d.toNat + 8 ≤ 56)
      (hSep : c.toNat + 8 ≤ d.toNat ∨ d.toNat + 8 ≤ c.toNat) :
      (st.writeU64 (s.stackSp - 56 + d) v).readU64 (s.stackSp - 56 + c) =
        st.readU64 (s.stackSp - 56 + c) := by
    have hpc := hOff c hc
    have hpd := hOff d hd
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact readU64_eq_of_memEqRange (by omega) fun y hy => by
      refine mem_writeU64_outside_span st (s.stackSp - 56 + d) y v (by omega) ?_
      unfold inSpan at hy ⊢
      omega
  have hSame (st : SvmState) (c v : UInt64) :
      (st.writeU64 (s.stackSp - 56 + c) v).readU64 (s.stackSp - 56 + c) = v :=
    readU64_writeU64_same' st (s.stackSp - 56 + c) v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRd _ 0 48 _ (by decide) (by decide) (by decide), hRd _ 0 40 _ (by decide) (by decide) (by decide),
      hRd _ 0 32 _ (by decide) (by decide) (by decide), hRd _ 0 24 _ (by decide) (by decide) (by decide),
      hRd _ 0 16 _ (by decide) (by decide) (by decide), hRd _ 0 8 _ (by decide) (by decide) (by decide),
      hSame _ 0 _]
  · rw [hRd _ 8 48 _ (by decide) (by decide) (by decide), hRd _ 8 40 _ (by decide) (by decide) (by decide),
      hRd _ 8 32 _ (by decide) (by decide) (by decide), hRd _ 8 24 _ (by decide) (by decide) (by decide),
      hRd _ 8 16 _ (by decide) (by decide) (by decide), hSame _ 8 _]
  · rw [hRd _ 16 48 _ (by decide) (by decide) (by decide), hRd _ 16 40 _ (by decide) (by decide) (by decide),
      hRd _ 16 32 _ (by decide) (by decide) (by decide), hRd _ 16 24 _ (by decide) (by decide) (by decide),
      hSame _ 16 _]
  · rw [hRd _ 24 48 _ (by decide) (by decide) (by decide), hRd _ 24 40 _ (by decide) (by decide) (by decide),
      hRd _ 24 32 _ (by decide) (by decide) (by decide), hSame _ 24 _]
  · rw [hRd _ 32 48 _ (by decide) (by decide) (by decide), hRd _ 32 40 _ (by decide) (by decide) (by decide),
      hSame _ 32 _]
  · rw [hRd _ 40 48 _ (by decide) (by decide) (by decide), hSame _ 40 _]
  · exact hSame _ 48 _

/-- A `SymFrame (fun _ => False)` preserves every byte at or above `STACK_MEM_HI`. -/
theorem symFrame_mem_above {s t : SvmState} (h : SymExec.SymFrame (fun _ => False) s t)
    {x : Ptr} (hx : STACK_MEM_HI.toNat ≤ x.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    t.mem x = s.mem x :=
  h.mem x fun hOr => hOr.elim (fun hLt => by omega) False.elim

/-- `MemStackOr s t W` preserves any `readU64` above `STACK_MEM_HI` disjoint from `W`. -/
theorem memStackOr_readU64_outside {s t : SvmState} {W : Ptr → Prop}
    (h : MemStackOr s t W) {p : Ptr} (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hOut : ∀ y, inSpan p 8 y → ¬ W y) : t.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hNW fun y hy => h y fun hOr => hOr.elim (fun hLt => by
    unfold inSpan at hy
    omega) (hOut y hy)

/-- `MemStackOr s t W` preserves any `readPubkey` above `STACK_MEM_HI` disjoint from `W`. -/
theorem memStackOr_readPubkey_outside {s t : SvmState} {W : Ptr → Prop}
    (h : MemStackOr s t W) {p : Ptr} (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hOut : ∀ y, inSpan p 32 y → ¬ W y) : readPubkey t p = readPubkey s p := by
  have hW (c : UInt64) (hc : c.toNat + 8 ≤ 32) : t.readU64 (p + c) = s.readU64 (p + c) := by
    have hpc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    refine memStackOr_readU64_outside h (by omega) (by omega) fun y hy => hOut y ?_
    unfold inSpan at hy ⊢
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    omega
  have h0 : t.readU64 p = s.readU64 p := by simpa only [u64_add_0] using hW 0 (by decide)
  unfold readPubkey
  simp only [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]

/-- `peekPoolKind` never modifies VM state. -/
theorem peekPoolKind_ro {input : Ptr} {s u : SvmState} {kind : UInt8}
    (h : peekPoolKind input s = .ok kind u) : u = s := by
  unfold peekPoolKind at h
  svm_symexec +split h
  all_goals exact hpost

#print axioms nonDup_keys_ne
#print axioms liquidityLayout_of_ten_slots
#print axioms accs7_table_reads

end Percolator.Verify.TypedAuthenticModuleLayout

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleLayout."