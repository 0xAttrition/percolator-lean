import Percolator.Verify.TypedRewardDbLocal

/-!
Token-2022 impossibility lemmas for `CPI.tokenTransferChecked` and
`CPI.tokenTransferCheckedSigned` under `defaultCpiHandler`.
-/
namespace Percolator.Verify.TypedRewardDbCpiInv

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardDbFrame

private theorem tcBody_eq (tok : AccountView) (accs4 signers : Ptr) (amt : UInt64) (dec : UInt8)
    (s : SvmState) :
    SplTokenSpecs.mirrorExecTransferChecked tok accs4 amt dec signers s =
      (do
        let buf ← stackAlloc 344
        bidTransferMarshal buf tok (s.readU64 (accs4 + 0)) (s.readU64 (accs4 + 8))
          (s.readU64 (accs4 + 16)) (s.readU64 (accs4 + 24)) amt dec
        let rc ← sysInvokeSignedC buf (buf + 104) 4 signers (if signers == 0 then 0 else 1)
        SolanaM.require (rc == 0) rc) s := by
  unfold SplTokenSpecs.mirrorExecTransferChecked
  rw [bind_load64, bind_load64, bind_load64, bind_load64]
  simp only [bidTransferMarshal, bidTransferEntries, writeMetasList, writeInfosList,
    bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

private theorem mirrorExecTransferChecked_not_2022 {tok : AccountView} {accs4 signers : Ptr}
    {amt : UInt64} {dec : UInt8} {s t : SvmState}
    (room : StackRoom s 345) (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat)
    (hTokNW : tok.toNat + 88 < 2 ^ 64)
    (hMems : ∀ a ∈ [s.readU64 (accs4 + 0), s.readU64 (accs4 + 8),
        s.readU64 (accs4 + 16), s.readU64 (accs4 + 24)],
      WireAuto.CpiBufAuto.inAccMem a 88)
    (hHand : s.cpiHandler = defaultCpiHandler)
    (h22 : accKey s tok = splToken2022ProgId)
    (run : SplTokenSpecs.mirrorExecTransferChecked tok accs4 amt dec signers s = .ok () t) :
    False := by
  rw [tcBody_eq] at run
  let src := s.readU64 (accs4 + 0)
  let mint := s.readU64 (accs4 + 8)
  let dst := s.readU64 (accs4 + 16)
  let auth := s.readU64 (accs4 + 24)
  let buf := s.stackSp - 344
  let L := metasFirstLayout buf (bidTransferEntries src mint dst auth) [src, mint, dst, auth]
    signers (if signers == 0 then 0 else 1)
  have bg : CpiScratchBudget s 344 buf :=
    ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr room.1, rfl⟩
  have h4a : L.entries.length ≤ 255 := by
    change 4 ≤ 255
    decide
  have h4b : L.views.length ≤ 255 := by
    change 4 ≤ 255
    decide
  have hSum : 40 + 16 * L.entries.length + 56 * L.views.length ≤ 344 := by
    change 40 + 16 * 4 + 56 * 4 ≤ 344
    decide
  have fits : L.Fits buf s.stackSp := bg.fits_metasFirst hSum h4a h4b
  obtain ⟨b, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hb, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [show (((344 : UInt64) + 7) &&& 0xfffffffffffffff8) = 344 by decide] at hb
  subst b
  obtain ⟨_, u, marshal, run⟩ := (bind_ok_iff ..).mp run
  unfold bidTransferMarshal at marshal
  obtain ⟨_, s1, op, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨_, s2, ha, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨_, s3, hd, marshal⟩ := (bind_ok_iff ..).mp marshal
  have sc0 : CpiScratchFrame buf s.stackSp s { s with stackSp := buf } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have bounds := bg.fit0 (by decide : 344 ≤ 344)
  have b328 := bg.off_toNat (k := 328) (by decide)
  have b329 := bg.off_toNat (k := 329) (by decide)
  have b337 := bg.off_toNat (k := 337) (by decide)
  change (buf + 328).toNat = buf.toNat + 328 at b328
  change (buf + 329).toNat = buf.toNat + 329 at b329
  change (buf + 337).toNat = buf.toNat + 337 at b337
  have sc1 := sc0.step_storeU8 (by
    change buf.toNat ≤ (buf + 328 + 0).toNat ∧ (buf + 328 + 0).toNat + 1 ≤ s.stackSp.toNat
    simp only [UInt64.add_zero, b328]
    omega) op
  have sc2 := sc1.step_storeU64 (by
    change buf.toNat ≤ (buf + 328 + 1).toNat ∧ (buf + 328 + 1).toNat + 8 ≤ s.stackSp.toNat
    simp only [u64_add_assoc, UInt64.reduceAdd, b329]
    omega) ha
  have sc3 := sc2.step_storeU8 (by
    change buf.toNat ≤ (buf + 328 + 9).toNat ∧ (buf + 328 + 9).toNat + 1 ≤ s.stackSp.toNat
    simp only [u64_add_assoc, UInt64.reduceAdd, b337]
    omega) hd
  have staged : marshalLayout .metasFirst L tok ⟨buf + 328, 10⟩ s3 = .ok () u := marshal
  obtain ⟨wire, _⟩ := marshalLayout_spec fits sc3 (by omega)
    (fun a ha => AccWindow.of_inAccMem88 (hMems a ha)) staged
  have signed : SignedCpiCallSpec L.call u t := signedCall_of_checked run
  have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSpHi := room.2
  have h8 : (tok + 8).toNat = tok.toNat + 8 := by
    have : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hKeyU : readPubkey u (L.call.inv u).progKeyPtr = splToken2022ProgId := by
    rw [wire.programPtr]
    have hEq : readPubkey u tok.keyPtr = readPubkey s tok.keyPtr := by
      apply readPubkey_eq_of_mem_agree (by
        change (tok + 8).toNat + 32 ≤ 2 ^ 64
        omega)
      intro x hx
      unfold inSpanNat at hx
      change (tok + 8).toNat ≤ x.toNat ∧ x.toNat < (tok + 8).toNat + 32 at hx
      exact wire.above x (by omega)
    exact hEq.trans h22
  have hOk := signed.success
  rw [wire.handler, hHand] at hOk
  exact no2022 hKeyU hOk

theorem tokenTransferChecked_not_2022 {tok src mint dst auth : AccountView}
    {amt : UInt64} {dec : UInt8} {s t : SvmState}
    (room : StackRoom s 377) (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat)
    (hTokNW : tok.toNat + 88 < 2 ^ 64)
    (hMems : ∀ a ∈ [src, mint, dst, auth], WireAuto.CpiBufAuto.inAccMem a 88)
    (hHand : s.cpiHandler = defaultCpiHandler)
    (h22 : accKey s tok = splToken2022ProgId)
    (run : CPI.tokenTransferChecked tok src mint dst auth amt dec s = .ok () t) : False := by
  have hDef : CPI.tokenTransferChecked tok src mint dst auth amt dec s =
      (do
        let a ← stackAlloc 32
        storeU64 a 0 src
        storeU64 a 8 mint
        storeU64 a 16 dst
        storeU64 a 24 auth
        SplTokenSpecs.mirrorExecTransferChecked tok a amt dec 0) s := rfl
  rw [hDef] at run
  svm_symexec run 5
  have hSp : StackStep s s₅ 32 := by svm_pres_close
  have hHd : s₅.cpiHandler = defaultCpiHandler := by
    have hEq : s₅.cpiHandler = s.cpiHandler := by svm_pres_close
    exact hEq.trans hHand
  have hKey : accKey s₅ tok = splToken2022ProgId := by
    have hEq : readPubkey s₅ tok.keyPtr = readPubkey s tok.keyPtr := by svm_pres_close
    exact hEq.trans h22
  have a0 : s₅.readU64 (a + 0) = src := by svm_pres_close
  have a1 : s₅.readU64 (a + 8) = mint := by svm_pres_close
  have a2 : s₅.readU64 (a + 16) = dst := by svm_pres_close
  have a3 : s₅.readU64 (a + 24) = auth := by svm_pres_close
  exact mirrorExecTransferChecked_not_2022 (hSp.room_after room) hTokLo hTokNW
    (by
      rw [a0, a1, a2, a3]
      exact hMems) hHd hKey run

theorem tokenTransferCheckedSigned_not_2022 {tok src mint dst auth : AccountView}
    {amt : UInt64} {dec : UInt8} {tag : UInt32} {seed : Ptr} {bump : UInt8} {s t : SvmState}
    (room : StackRoom s 449) (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat)
    (hTokNW : tok.toNat + 88 < 2 ^ 64)
    (hMems : ∀ a ∈ [src, mint, dst, auth], WireAuto.CpiBufAuto.inAccMem a 88)
    (hHand : s.cpiHandler = defaultCpiHandler)
    (h22 : accKey s tok = splToken2022ProgId)
    (run : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag seed bump s =
      .ok () t) : False := by
  have hDef : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag seed bump s =
      (do
        let sbuf ← stackAlloc 104
        storeU64 sbuf 0 src
        storeU64 sbuf 8 mint
        storeU64 sbuf 16 dst
        storeU64 sbuf 24 auth
        storeU32 (sbuf + 32) 0 tag
        storeU8 (sbuf + 32) 4 bump
        storeU64 (sbuf + 40) 0 (sbuf + 32)
        storeU64 (sbuf + 40) 8 4
        storeU64 (sbuf + 40) 16 seed
        storeU64 (sbuf + 40) 24 32
        storeU64 (sbuf + 40) 32 (sbuf + 32 + 4)
        storeU64 (sbuf + 40) 40 1
        storeU64 (sbuf + 88) 0 (sbuf + 40)
        storeU64 (sbuf + 88) 8 3
        SplTokenSpecs.mirrorExecTransferChecked tok sbuf amt dec (sbuf + 88)) s := rfl
  rw [hDef] at run
  svm_symexec run 15
  have hSp : StackStep s s₁₅ 104 := by svm_pres_close
  have hHd : s₁₅.cpiHandler = defaultCpiHandler := by
    have hEq : s₁₅.cpiHandler = s.cpiHandler := by svm_pres_close
    exact hEq.trans hHand
  have hKey : accKey s₁₅ tok = splToken2022ProgId := by
    have hEq : readPubkey s₁₅ tok.keyPtr = readPubkey s tok.keyPtr := by svm_pres_close
    exact hEq.trans h22
  have a0 : s₁₅.readU64 (sbuf + 0) = src := by svm_pres_close
  have a1 : s₁₅.readU64 (sbuf + 8) = mint := by svm_pres_close
  have a2 : s₁₅.readU64 (sbuf + 16) = dst := by svm_pres_close
  have a3 : s₁₅.readU64 (sbuf + 24) = auth := by svm_pres_close
  exact mirrorExecTransferChecked_not_2022 (hSp.room_after room) hTokLo hTokNW
    (by
      rw [a0, a1, a2, a3]
      exact hMems) hHd hKey run

end Percolator.Verify.TypedRewardDbCpiInv

#print axioms Percolator.Verify.TypedRewardDbCpiInv.tokenTransferChecked_not_2022
#print axioms Percolator.Verify.TypedRewardDbCpiInv.tokenTransferCheckedSigned_not_2022
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbCpiInv."
