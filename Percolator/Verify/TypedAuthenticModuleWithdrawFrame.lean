import Percolator.Verify.TypedAuthenticModuleWithdrawStage

/-!
Memory-frame and 7-slot table readback lemmas for `wdBurnWrites` and `wdCpiPrep`,
plus slot-header disjointness from pool/receipt data regions.
-/
namespace Percolator.Verify.TypedAuthenticModuleWithdrawFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticModuleLayout Percolator.Verify.TypedAuthenticModuleWithdrawStage
open Percolator.Verify.TypedModuleMathAndIns

private theorem writeU64_out_region {s : SvmState} {base off v : UInt64} {sz : UInt64} {x : Ptr}
    (hSp : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat) (hOut : ¬ inSpan base sz x) :
    (s.writeU64 (base + off) v).mem x = s.mem x := by
  have h1 := hSp.1
  have h2 := hSp.2
  have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  refine mem_writeU64_outside_span s (base + off) x v (by omega) ?_
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at hOut ⊢
  omega

/-- `wdBurnWrites` preserves `stackSp` and every byte outside pool/receipt data. -/
theorem wdBurnWrites_frame {a : InsLiquidityAccounts} {b c t d k : UInt64} {s u : SvmState}
    (hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size)
    (hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size)
    (hRun : wdBurnWrites a b c t d k s = .ok () u) :
    u.stackSp = s.stackSp ∧
    MemStackOr s u (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
      inSpan a.receipt.dataPtr InsRecOff.size x) := by
  have hOutMem (st : SvmState) (off v : UInt64) (hF : off.toNat + 8 ≤ InsRecOff.size.toNat) (x : Ptr)
      (hO : ¬ (inSpan a.pool.dataPtr InsPoolOff.size x ∨ inSpan a.receipt.dataPtr InsRecOff.size x)) :
      (st.writeU64 (a.receipt.dataPtr + off) v).mem x = st.mem x :=
    writeU64_out_region hRecSp hF fun hIn => hO (Or.inr hIn)
  have hOutPool (st : SvmState) (off v : UInt64) (hF : off.toNat + 8 ≤ InsPoolOff.size.toNat) (x : Ptr)
      (hO : ¬ (inSpan a.pool.dataPtr InsPoolOff.size x ∨ inSpan a.receipt.dataPtr InsRecOff.size x)) :
      (st.writeU64 (a.pool.dataPtr + off) v).mem x = st.mem x :=
    writeU64_out_region hPoolSp hF fun hIn => hO (Or.inl hIn)
  unfold wdBurnWrites at hRun
  have hSplit : ((do
      let pData := AccountView.dataPtr a.pool
      let rData := AccountView.dataPtr a.receipt
      let newRecSh := c - b
      let newTotSh := t - b
      storeU64 rData InsRecOff.shares newRecSh
      let oldMin ← loadU64 rData InsRecOff.minShares
      let newMin := if newRecSh == 0 then 0 else if oldMin <= newRecSh then oldMin else newRecSh
      storeU64 rData InsRecOff.minShares newMin
      storeU64 pData InsPoolOff.totalShares newTotSh) >>= fun _ =>
      commitExitQueue (AccountView.dataPtr a.receipt) d b k) s = .ok () u := by
    simpa only [bind_assoc] using hRun
  obtain ⟨⟨⟩, s1, h1, h2⟩ := (bind_ok_iff ..).mp hSplit
  have hS1 : s1.stackSp = s.stackSp ∧
      MemStackOr s s1 (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
        inSpan a.receipt.dataPtr InsRecOff.size x) := by
    simp only [storeU64, rawStoreU64, loadU64, rawLoadU64, Bind.bind, SolanaM.bind] at h1
    cases h1
    refine ⟨rfl, fun x hx => ?_⟩
    have hO : ¬ (inSpan a.pool.dataPtr InsPoolOff.size x ∨ inSpan a.receipt.dataPtr InsRecOff.size x) :=
      fun hIn => hx (Or.inr hIn)
    rw [hOutPool _ _ _ (by decide) x hO, hOutMem _ _ _ (by decide) x hO, hOutMem _ _ _ (by decide) x hO]
  have hS2 : u.stackSp = s1.stackSp ∧
      MemStackOr s1 u (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
        inSpan a.receipt.dataPtr InsRecOff.size x) := by
    unfold commitExitQueue at h2
    by_cases hd : d > 0
    · simp only [hd, ↓reduceIte, storeU64, rawStoreU64, loadU64, rawLoadU64, Bind.bind, SolanaM.bind] at h2
      split at h2
      · cases h2
        refine ⟨rfl, fun x hx => ?_⟩
        have hO : ¬ (inSpan a.pool.dataPtr InsPoolOff.size x ∨ inSpan a.receipt.dataPtr InsRecOff.size x) :=
          fun hIn => hx (Or.inr hIn)
        rw [hOutMem _ _ _ (by decide) x hO, hOutMem _ _ _ (by decide) x hO,
          hOutMem _ _ _ (by decide) x hO, hOutMem _ _ _ (by decide) x hO]
      · cases h2
        refine ⟨rfl, fun x hx => ?_⟩
        have hO : ¬ (inSpan a.pool.dataPtr InsPoolOff.size x ∨ inSpan a.receipt.dataPtr InsRecOff.size x) :=
          fun hIn => hx (Or.inr hIn)
        rw [hOutMem _ _ _ (by decide) x hO, hOutMem _ _ _ (by decide) x hO]
    · simp only [hd, ↓reduceIte, Pure.pure, SolanaM.pure] at h2
      cases h2
      exact ⟨rfl, MemStackOr.refl _ _⟩
  exact ⟨hS2.1.trans hS1.1, hS1.2.trans_same hS2.2⟩

/-- `wdCpiPrep` shifts `stackSp` by 56, preserves memory above stack, and populates the 7-slot table. -/
theorem wdCpiPrep_frame {a : InsLiquidityAccounts} {accs : Ptr} {bump : UInt8}
    {s u : SvmState} (hRoom : 56 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : wdCpiPrep a s = .ok (accs, bump) u) :
    StackStep s u 56 ∧ MemStackOr s u (fun _ => False) ∧
    u.readU64 (accs + 0) = a.dex ∧ u.readU64 (accs + 8) = a.market ∧
    u.readU64 (accs + 16) = a.pool ∧ u.readU64 (accs + 24) = a.token ∧
    u.readU64 (accs + 32) = a.mint ∧ u.readU64 (accs + 40) = a.vault ∧
    u.readU64 (accs + 48) = a.tokenProgram := by
  unfold wdCpiPrep at hRun
  have hSplit : ((do
      SolanaM.require (← AccountView.isWritable a.dex) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable a.market) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable a.token) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable a.vault) Err.invalidAccountData
      LeanSVM.Token2022.checkTokenOr2022ProgWithErr a.tokenProgram PErr.invalidTokenProg) >>= fun _ =>
      (do
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 a.dex
        storeU64 accs7 8 a.market
        storeU64 accs7 16 a.pool
        storeU64 accs7 24 a.token
        storeU64 accs7 32 a.mint
        storeU64 accs7 40 a.vault
        storeU64 accs7 48 a.tokenProgram
        pure accs7) >>= fun accs7 => do
      let bump ← loadU8 (AccountView.dataPtr a.pool) InsPoolOff.bump
      pure (accs7, bump)) s = .ok (accs, bump) u := by
    simpa only [bind_assoc, pure_bind] using hRun
  obtain ⟨⟨⟩, sChk, hChk, hRest⟩ := (bind_ok_iff ..).mp hSplit
  have hChkEq : sChk = s := by
    svm_symexec hChk
    unfold LeanSVM.Token2022.checkTokenOr2022ProgWithErr at hChk
    svm_symexec hChk
    exact hpost
  rw [hChkEq] at hRest
  obtain ⟨accs0, sTab, hTab, hLd⟩ := (bind_ok_iff ..).mp hRest
  simp only [loadU8, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hLd
  have hInj := SvmStep.ok.inj hLd
  obtain ⟨rfl, _⟩ := Prod.mk.inj hInj.1
  cases hInj.2
  have hTbl := accs7_table_reads hRoom hHi hTab
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAlign56 : ((56 : UInt64) + 7 &&& 18446744073709551608) = 56 := by decide
  simp only [stackAlloc, storeU64, rawStoreU64, Bind.bind, SolanaM.bind, Pure.pure,
    SolanaM.pure] at hTab
  cases hTab
  simp only [hAlign56] at hTbl ⊢
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have hLe56 : (56 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr (by omega)
  have hBase : (s.stackSp - 56).toNat = s.stackSp.toNat - 56 := by
    rw [UInt64.toNat_sub_of_le s.stackSp 56 hLe56, h56]
  have hWOut (st : SvmState) (c v : UInt64) (hc : c.toNat + 8 ≤ 56) (x : Ptr) (hx : s.stackSp.toNat ≤ x.toNat) :
      (st.writeU64 (s.stackSp - 56 + c) v).mem x = st.mem x := by
    have hpc : (s.stackSp - 56 + c).toNat = (s.stackSp - 56).toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    refine mem_writeU64_outside_span st (s.stackSp - 56 + c) x v (by omega) ?_
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan
    omega
  have hSpStep : StackStep s
      (((((((({ s with stackSp := s.stackSp - 56 }.writeU64 (s.stackSp - 56 + 0) a.dex).writeU64
        (s.stackSp - 56 + 8) a.market).writeU64 (s.stackSp - 56 + 16) a.pool).writeU64
        (s.stackSp - 56 + 24) a.token).writeU64 (s.stackSp - 56 + 32) a.mint).writeU64
        (s.stackSp - 56 + 40) a.vault).writeU64 (s.stackSp - 56 + 48) a.tokenProgram)) 56 := by
    change s.stackSp.toNat - 56 ≤ (s.stackSp - 56).toNat ∧ (s.stackSp - 56).toNat ≤ s.stackSp.toNat
    omega
  refine ⟨hSpStep, fun x hx => ?_, hTbl⟩
  have hGe : s.stackSp.toNat ≤ x.toNat := by
    have hNot : ¬ x.toNat < STACK_MEM_HI.toNat := fun hLt => hx (Or.inl hLt)
    omega
  rw [hWOut _ 48 _ (by decide) x hGe, hWOut _ 40 _ (by decide) x hGe,
    hWOut _ 32 _ (by decide) x hGe, hWOut _ 24 _ (by decide) x hGe,
    hWOut _ 16 _ (by decide) x hGe, hWOut _ 8 _ (by decide) x hGe,
    hWOut _ 0 _ (by decide) x hGe]

/-- Any header subspan `[accPtr k + off, accPtr k + off + w)` (`off + w ≤ 88`) is disjoint
    from both slot 0 (`pool`) and slot 1 (`receipt`) data regions. -/
theorem slot_hdr_disj_pool_rec {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) (hSL : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(Nat.lt_of_lt_of_le k.isLt hSL)).isDup = false)
    (hSz0 : InsPoolOff.size.toNat ≤ (specs[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL)).dataLen.toNat)
    (hSz1 : InsRecOff.size.toNat ≤ (specs[1]'(Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL)).dataLen.toNat)
    {k : Nat} (hk : k < 10) {off w : UInt64} (hFit : off.toNat + w.toNat ≤ 88) :
    ∀ y, inSpan (accPtr ACC_MEM_LO specs k + off) w y →
      ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) InsPoolOff.size y ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) InsRecOff.size y) := by
  intro y hy hIn
  have hb (i : Nat) (hi : i < 10) := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le hi hSL) (hNd ⟨i, hi⟩)
  have hbk := hb k hk
  dsimp only at hbk
  rw [hbk.2.2.1] at hbk
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hAdd : (accPtr ACC_MEM_LO specs k + off).toNat = (accPtr ACC_MEM_LO specs k).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  rcases hIn with hP | hR
  · have hb0 := hb 0 (by decide)
    dsimp only at hb0
    rw [hb0.2.2.1] at hb0
    have hD0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 := by
      rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
    unfold inSpan at hy hP
    by_cases hk0 : k = 0
    · subst hk0
      omega
    · have hd := slot_disj_other hv (Nat.lt_of_lt_of_le hk hSL) (Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL) hk0
      omega
  · have hb1 := hb 1 (by decide)
    dsimp only at hb1
    rw [hb1.2.2.1] at hb1
    have hD1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 := by
      rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
    unfold inSpan at hy hR
    by_cases hk1 : k = 1
    · subst hk1
      omega
    · have hd := slot_disj_other hv (Nat.lt_of_lt_of_le hk hSL) (Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL) hk1
      omega

#print axioms wdBurnWrites_frame
#print axioms wdCpiPrep_frame
#print axioms slot_hdr_disj_pool_rec

end Percolator.Verify.TypedAuthenticModuleWithdrawFrame

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleWithdrawFrame."