import Percolator.Verify.TypedRewardDbCpiInv

/-!
Default-handler inversion for `RewardModule.tokenBurnSigned`: excludes Token-2022, extracts
canonical SPL mint ownership and sizes, and proves exact byte-level framing outside the two
debited `UInt64` words.
-/
namespace Percolator.Verify.TypedRewardDbBurnInv

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbClosureFinal
open Percolator.Verify.TypedRewardAccountDbLiveness (settlementBurnMem)
open Percolator.Verify.TypedRewardDbFrame

private theorem settlementBurnMem_outside {mem : UInt64 → UInt8} {src mint : CpiAccountInfo}
    {amt x : UInt64}
    (h1 : ¬ inSpan (src.dataPtr + 64) 8 x) (h2 : ¬ inSpan (mint.dataPtr + 36) 8 x)
    (hs : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hm : (mint.dataPtr + 36).toNat + 8 ≤ 2 ^ 64) :
    settlementBurnMem mem src mint amt x = mem x := by
  unfold settlementBurnMem
  rw [memWriteU64_outside _ _ _ _ hm h2, memWriteU64_outside _ _ _ _ hs h1]

theorem tokenBurnSigned_default_ok {tp esc tm au : AccountView}
    {amt : UInt64} {cfgKey : Ptr} {bump : UInt8} {s t : SvmState}
    (room : StackRoom s 345)
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hTp : accKey s tp = splTokenProgId ∨ accKey s tp = splToken2022ProgId)
    (hTpLo : ACC_MEM_LO.toNat ≤ tp.toNat) (hTpNW : tp.toNat + 88 < 2 ^ 64)
    (hEscLo : ACC_MEM_LO.toNat ≤ esc.toNat) (hEscNW : esc.toNat + 88 + 165 < 2 ^ 64)
    (hTmLo : ACC_MEM_LO.toNat ≤ tm.toNat) (hTmNW : tm.toNat + 88 + 82 < 2 ^ 64)
    (hAuLo : ACC_MEM_LO.toNat ≤ au.toNat) (hAuNW : au.toNat + 88 < 2 ^ 64)
    (hNoDel : s.readU32 (esc.dataPtr + 72) = 0)
    (run : tokenBurnSigned tp esc tm au amt cfgKey bump s = .ok () t) :
    t.stackSp = s.stackSp - 344 ∧
    accOwner s tm = splTokenProgId ∧ s.readU64 (tm + 80) = 82 ∧ s.readU64 (esc + 80) = 165 ∧
    ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (esc.dataPtr + 64) 8 x → ¬ inSpan (tm.dataPtr + 36) 8 x →
      t.mem x = s.mem x := by
  let buf := s.stackSp - 344
  let L := metasFirstLayout buf [(esc, 1, 0), (tm, 1, 0), (au, 0, 1)] [esc, tm, au]
    (buf + 272 + 56) 1
  have bg : CpiScratchBudget s 344 buf :=
    ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr room.1, rfl⟩
  have h3a : L.entries.length ≤ 255 := by
    change 3 ≤ 255
    decide
  have h3b : L.views.length ≤ 255 := by
    change 3 ≤ 255
    decide
  have hFitSum : 40 + 16 * L.entries.length + 56 * L.views.length ≤ 344 := by
    change 40 + 16 * 3 + 56 * 3 ≤ 344
    decide
  have fits : L.Fits buf s.stackSp := bg.fits_metasFirst hFitSum h3a h3b
  have hAccLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have mems : ∀ a ∈ L.views, WireAuto.CpiBufAuto.inAccMem a 88 := by
    intro a ha
    change a ∈ [esc, tm, au] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, _, sc, _, me, inf, hd, br, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 88) (kd := 256) tp 8 amt bg fits mems
      rfl rfl rfl (by decide)
      (by
        change 40 + 16 * 3 ≤ 256
        decide)
      (by
        change 88 + 56 * 3 ≤ 256
        decide)
      (by decide)
  have hPre : (do
      storeU8 (buf + 256) 0 8
      storeU64 (buf + 256) 1 amt
      writeMetasList (buf + 40) [(esc, 1, 0), (tm, 1, 0), (au, 0, 1)]
      writeInfosList (buf + 88) [esc, tm, au]
      CPI.writeInstruction buf tp.keyPtr (buf + 40) 3 (buf + 256) 9)
      { s with stackSp := buf } = .ok () u := by
    obtain ⟨_, v', h1, h2⟩ := (bind_ok_iff ..).mp hOp
    exact (bind_ok_iff ..).mpr ⟨(), v', h1, (bind_ok_iff ..).mpr ⟨(), s2, h2,
      (bind_ok_iff ..).mpr ⟨(), sM, hM, (bind_ok_iff ..).mpr ⟨(), sI, hI, hX⟩⟩⟩⟩
  have hSplit : tokenBurnSigned tp esc tm au amt cfgKey bump = (do
      let b ← stackAlloc 344
      (do
        storeU8 (b + 256) 0 8
        storeU64 (b + 256) 1 amt
        writeMetasList (b + 40) [(esc, 1, 0), (tm, 1, 0), (au, 0, 1)]
        writeInfosList (b + 88) [esc, tm, au]
        CPI.writeInstruction b tp.keyPtr (b + 40) 3 (b + 256) 9)
      let groups ← CPI.writePdaSigner3 (b + 272) TAG_REW_AUTH cfgKey bump
      let rc ← sysInvokeSignedC b (b + 88) 3 groups 1
      SolanaM.require (rc == 0) rc) := by
    have hrew : ∀ p, writeRewPdaSeeds p cfgKey bump =
        CPI.writePdaSigner3 p TAG_REW_AUTH cfgKey bump := fun _ => rfl
    unfold tokenBurnSigned
    simp only [hrew, writeMetasList, writeInfosList, bind_assoc, pure_bind,
      u64_add_assoc, UInt64.reduceAdd]
  rw [hSplit] at run
  obtain ⟨b, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hb, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [show (((344 : UInt64) + 7) &&& 0xfffffffffffffff8) = 344 by decide] at hb
  subst b
  obtain ⟨_, u', hPre', run⟩ := (bind_ok_iff ..).mp run
  cases hPre'.symm.trans hPre
  obtain ⟨groups, w, hSeed, run⟩ := (bind_ok_iff ..).mp run
  have hB0 : buf.toNat + 344 = s.stackSp.toNat := by
    have := bg.bNat
    have := room.1
    have h344 : (344 : UInt64).toNat = 344 := rfl
    omega
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hSpHi := room.2
  have h272 : (buf + 272).toNat = buf.toNat + 272 := by
    have : (272 : UInt64).toNat = 272 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  obtain ⟨hGrp, sp, hand, caller, tx, sl, _, out, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 272) TAG_REW_AUTH cfgKey bump u w groups
      (by omega) hSeed
  subst groups
  have htr : w.cpiTrace = u.cpiTrace := by
    cases hSeed
    rfl
  have hpr : w.callerSlotPrivileges = u.callerSlotPrivileges := by
    cases hSeed
    rfl
  have scW := sc.stepSpan (by omega) sp hand caller tx sl htr hpr out
  have h40 : (buf + 40).toNat = buf.toNat + 40 := by
    have : (40 : UInt64).toNat = 40 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have h88 : (buf + 88).toNat = buf.toNat + 88 := by
    have : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have h256 : (buf + 256).toNat = buf.toNat + 256 := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hdW : IxHdrReady w buf tp.keyPtr (buf + 40) 3 (buf + 256) 9 :=
    hd.preserve out (by
      intro x hx
      unfold inSpanNat at hx ⊢
      omega)
  have meW : MetasReady w (buf + 40) L.entries :=
    me.preserve out (by
      intro x hx
      change inSpanNat (buf + 40) 48 x at hx
      unfold inSpanNat at hx ⊢
      omega)
  have infW : InfosReady s w (buf + 88) L.views :=
    inf.preserve out (by
      intro x hx
      change inSpanNat (buf + 88) 168 x at hx
      unfold inSpanNat at hx ⊢
      omega)
  have brLen : ([8] ++ u64ToLeBytes amt).length = 9 := by simp [u64ToLeBytes]
  have brW : BytesReady w (buf + 256) ([8] ++ u64ToLeBytes amt) :=
    br.preserve out (by
      intro x hx
      rw [brLen] at hx
      unfold inSpanNat at hx ⊢
      omega)
  have specW : CpiInvokeSpec s w L.call tp ⟨buf + 256, 9⟩ L.entries L.views :=
    CpiInvokeSpec.of_slices scW meW infW hdW
  have hSigned : SignedCpiCallSpec L.call w t := signedCall_of_checked run
  have hWMem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → w.mem x = s.mem x :=
    fun x hx => scW.outside x (Or.inr (by omega))
  have hProgKey : readPubkey w (L.call.inv w).progKeyPtr = accKey s tp := by
    rw [specW.programPtr]
    have h8 : (tp + 8).toNat = tp.toNat + 8 := by
      have : (8 : UInt64).toNat = 8 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    apply readPubkey_eq_of_mem_agree (by
      change (tp + 8).toNat + 32 ≤ 2 ^ 64
      omega)
    intro x hx
    unfold inSpanNat at hx
    change (tp + 8).toNat ≤ x.toNat ∧ x.toNat < (tp + 8).toNat + 32 at hx
    exact hWMem x (by omega)
  have hWHand : w.cpiHandler = defaultCpiHandler := scW.handler.trans hHand
  have hOk := hSigned.success
  rw [hWHand] at hOk
  rcases hTp with hSpl | h22
  · have hSplInv : isSplTokenV1Inv w.mem (L.call.inv w) :=
      (isSplTokenV1Inv_iff_readPubkey w _).mpr (hProgKey.trans hSpl)
    have hOpByte : w.mem (L.call.inv w).dataPtr = 8 := by
      rw [specW.dataPtr]
      have h9 : memReadBytes w.mem (buf + 256) 9 = [8] ++ u64ToLeBytes amt := by
        have h := brW.2
        rw [brLen] at h
        exact h
      have hhd := congrArg List.head? h9
      simp [memReadBytes] at hhd
      exact hhd
    have hInfos : (L.call.inv w).infos =
        [expectedCpiInfo s (buf + 88) esc, expectedCpiInfo s (buf + 88 + 56) tm,
         expectedCpiInfo s (buf + 88 + 56 + 56) au] := by
      have h := specW.infos
      simp only [L, metasFirstLayout, CpiBufLayout.call, expectedCpiInfosList] at h ⊢
      exact h
    have h88e : (esc + 88).toNat = esc.toNat + 88 := by
      have : (88 : UInt64).toNat = 88 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    have hNdW : memReadU32 w.mem ((expectedCpiInfo s (buf + 88) esc).dataPtr + 72) = 0 := by
      change memReadU32 w.mem (esc.dataPtr + 72) = 0
      rw [memReadU32_eq_readU32]
      have h72e : (esc.dataPtr + 72).toNat = esc.toNat + 88 + 72 := by
        have : (72 : UInt64).toNat = 72 := rfl
        change ((esc + 88) + 72).toNat = _
        rw [u64_add_toNat_noWrap (by omega), h88e, this]
      apply (readU32_eq_of_mem_agree (by omega) ?_).trans hNoDel
      intro x hx
      unfold inSpanNat at hx
      exact hWMem x (by omega)
    obtain ⟨hTmOwnW, hTmLen, hEscLen, hProp⟩ :=
      burnInv hSplInv specW.dataLen hOpByte hInfos hNdW hOk
    have hTmOwn : accOwner s tm = splTokenProgId := by
      have hEq := (memEq32_iff_readPubkey w _ _).mp hTmOwnW
      have h40 : (tm + 40).toNat = tm.toNat + 40 := by
        have : (40 : UInt64).toNat = 40 := rfl
        rw [u64_add_toNat_noWrap (by omega), this]
      have hTmO : readPubkey w tm.ownerPtr = accOwner s tm := by
        apply readPubkey_eq_of_mem_agree (by
          change (tm + 40).toNat + 32 ≤ 2 ^ 64
          omega)
        intro x hx
        unfold inSpanNat at hx
        change (tm + 40).toNat ≤ x.toNat ∧ x.toNat < (tm + 40).toNat + 32 at hx
        exact hWMem x (by omega)
      exact hTmO.symm.trans (hEq.trans (hProgKey.trans hSpl))
    have hSpEq : t.stackSp = s.stackSp - 344 := by
      have h1 := hSigned.frame.stack.1
      have h2 := hSigned.frame.stack.2
      have htw : t.stackSp = w.stackSp := UInt64.toNat_inj.mp (by omega)
      exact htw.trans scW.sp
    refine ⟨hSpEq, hTmOwn, hTmLen, hEscLen, ?_⟩
    intro x hx hNotEsc hNotTm
    have hWb := hSigned.writeback x
    rw [hProp] at hWb
    have h88m : (tm + 88).toNat = tm.toNat + 88 := by
      have : (88 : UInt64).toNat = 88 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    have h64e : (esc.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by
      have : (64 : UInt64).toNat = 64 := rfl
      change ((esc + 88) + 64).toNat + 8 ≤ 2 ^ 64
      rw [u64_add_toNat_noWrap (by omega), h88e, this]
      omega
    have h36m : (tm.dataPtr + 36).toNat + 8 ≤ 2 ^ 64 := by
      have : (36 : UInt64).toNat = 36 := rfl
      change ((tm + 88) + 36).toNat + 8 ≤ 2 ^ 64
      rw [u64_add_toNat_noWrap (by omega), h88m, this]
      omega
    have hOut := settlementBurnMem_outside (mem := w.mem)
      (src := expectedCpiInfo s (buf + 88) esc) (mint := expectedCpiInfo s (buf + 88 + 56) tm)
      (amt := memReadU64 w.mem ((L.call.inv w).dataPtr + 1)) hNotEsc hNotTm h64e h36m
    rw [hWb, hOut, ite_self]
    exact hWMem x hx
  · exact False.elim (no2022 (hProgKey.trans h22) hOk)

end Percolator.Verify.TypedRewardDbBurnInv

#print axioms Percolator.Verify.TypedRewardDbBurnInv.tokenBurnSigned_default_ok
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbBurnInv."
