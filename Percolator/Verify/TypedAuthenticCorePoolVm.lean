import Percolator.Verify.TypedAuthenticCorePoolHelpers

/-!
Slot-1 market postconditions for compiled Core pool handlers (`handleDepositInsurance`,
`handleDepositBuffer`, `handleWithdrawInsurance`, `handleWithdrawBuffer`) on any
`ValidSerializedInput cs ACC_MEM_LO specs 9` state with `cs.stackSp = STACK_MEM_HI`.
-/
namespace Percolator.Verify.TypedAuthenticCorePoolVm

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.Verify.PeelFrameAuto Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers

private theorem checkDexVaultAndMint_pure {d : Ptr} {m v t : AccountView} {s s' : SvmState}
    (h : Kernels.checkDexVaultAndMint d m v t s = .ok () s') : s' = s := by
  unfold Kernels.checkDexVaultAndMint Kernels.checkTokenProg at h
  svm_symexec h
  exact hpost

private theorem pubkeyIsZero_pure {p : Ptr} {b : Bool} {s s' : SvmState}
    (h : Kernels.pubkeyIsZero p s = .ok b s') : s' = s := by
  unfold Kernels.pubkeyIsZero at h
  svm_symexec h
  exact hpost

private theorem deposit_body {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hSp : cs.stackSp = STACK_MEM_HI) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hSz0 : DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
    (hSz1 : MktOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat)
    {mOff dOff : UInt64} (hmB : mOff.toNat + 8 ≤ MktOff.size.toNat)
    (hmF : mOff.toNat + 8 ≤ MktOff.insFronted.toNat ∨ MktOff.insFronted.toNat + 8 ≤ mOff.toNat)
    (hmS : 5 ≤ mOff.toNat) (hdB : dOff.toNat + 8 ≤ DexOff.size.toNat)
    (hRun : (Kernels.checkDexVaultAndMint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 6) >>= fun _ =>
      requireKeyNe (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3))
        (AccountView.keyPtr (accPtr ACC_MEM_LO specs 5)) PErr.aliasedAccounts >>= fun _ =>
      Market.get_status (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) >>= fun st =>
      SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus >>= fun _ =>
      loadU64 (afterAccsPtr ACC_MEM_LO specs + 8) 1 >>= fun amt =>
      SolanaM.require (amt > 0) PErr.invalidParams >>= fun _ =>
      Dex.get_decimals (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) >>= fun dec =>
      CPI.tokenTransferChecked (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 3)
        (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 2) amt dec >>= fun _ =>
      addU64AtErr (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) mOff amt Err.arithmeticOverflow >>= fun _ =>
      addU64AtErr (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) dOff amt Err.arithmeticOverflow >>= fun _ =>
      addU64AtErr (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBalance amt Err.arithmeticOverflow >>=
      fun _ => pure ()) cs = .ok () cs') :
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
    let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
    let cash := cs.readU64 (mData + mOff)
    cash.toNat + amt.toNat < 2 ^ 64 ∧ cs'.readU64 (mData + mOff) = cash + amt ∧
    cs'.readU64 (mData + MktOff.insFronted) = cs.readU64 (mData + MktOff.insFronted) ∧
    cs'.mem (mData + MktOff.status) = cs.mem (mData + MktOff.status) := by
  have hStHi : 376 ≤ STACK_MEM_HI.toNat := by decide
  obtain ⟨⟨⟩, s0, hVm, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases checkDexVaultAndMint_pure hVm
  obtain ⟨-, hRun⟩ := bind_requireKeyNe_ok hRun
  svm_symexec hRun 5
  obtain ⟨_, t, hXfer, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hSp1 : 376 ≤ cs.stackSp.toNat ∧ cs.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSp]
    omega
  have hX := tokenTransferChecked_preserves_slot1 hv hLen hNd (jSrc := ⟨3, by decide⟩) (jMint := ⟨4, by decide⟩)
    (jDst := ⟨5, by decide⟩) (jAuth := ⟨2, by decide⟩) (by decide) (by decide) (by decide) (by decide) hSp1 hXfer
  obtain ⟨r1, _, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hOv, hr1, -, rfl⟩ := (addU64AtErr_ok_iff ..).mp h1
  obtain ⟨r2, _, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff ..).mp h2
  obtain ⟨r3, _, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff ..).mp h3
  obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hRun
  have hIFB : MktOff.insFronted.toNat + 8 ≤ MktOff.size.toNat := by decide
  have eM := slot1_read_eq hv hLen (hNd ⟨1, by decide⟩) hX (off := mOff) (by omega)
  have eF := slot1_read_eq hv hLen (hNd ⟨1, by decide⟩) hX (off := MktOff.insFronted) (by omega)
  have tr := trio_write_reads hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hSz0 hSz1
    (t := t) (mOff := mOff) (dOff := dOff) (vM := r1) (vD := r2) (vV := r3) hmB hmF hmS hdB
  exact ⟨eM.1 ▸ hOv, (tr.1.trans hr1).trans (by rw [eM.1]), tr.2.1.trans eF.1, tr.2.2.1.trans eM.2⟩

private theorem withdraw_body {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hSp : cs.stackSp = STACK_MEM_HI) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hSz0 : DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
    (hSz1 : MktOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat)
    {authPtr mOff dOff : UInt64} (hmB : mOff.toNat + 8 ≤ MktOff.size.toNat)
    (hmF : mOff.toNat + 8 ≤ MktOff.insFronted.toNat ∨ MktOff.insFronted.toNat + 8 ≤ mOff.toNat)
    (hmS : 5 ≤ mOff.toNat) (hdB : dOff.toNat + 8 ≤ DexOff.size.toNat)
    (hRun : (Kernels.pubkeyIsZero authPtr >>= fun z =>
      SolanaM.require (!z) PErr.unauthorized >>= fun _ =>
      requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO specs 2)) authPtr PErr.unauthorized >>= fun _ =>
      Kernels.checkDexVaultAndMint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 6) >>= fun _ =>
      requireKeyNe (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3))
        (AccountView.keyPtr (accPtr ACC_MEM_LO specs 5)) PErr.aliasedAccounts >>= fun _ =>
      loadU64 (afterAccsPtr ACC_MEM_LO specs + 8) 1 >>= fun amt =>
      SolanaM.require (amt > 0) PErr.invalidParams >>= fun _ =>
      loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) mOff >>= fun cash =>
      SolanaM.require (amt <= cash) PErr.insufficientFunds >>= fun _ =>
      subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) mOff amt Err.arithmeticOverflow >>= fun _ =>
      subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) dOff amt Err.arithmeticOverflow >>= fun _ =>
      subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBalance amt Err.arithmeticOverflow >>=
      fun _ => do
        let dec ← Dex.get_decimals (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        let bump ← Dex.get_vaultBump (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 5)
          (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 3) (accPtr ACC_MEM_LO specs 5)
          amt dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) bump) cs = .ok () cs') :
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
    let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
    let cash := cs.readU64 (mData + mOff)
    amt.toNat ≤ cash.toNat ∧ cs'.readU64 (mData + mOff) = cash - amt ∧
    cs'.readU64 (mData + MktOff.insFronted) = cs.readU64 (mData + MktOff.insFronted) ∧
    cs'.mem (mData + MktOff.status) = cs.mem (mData + MktOff.status) := by
  have hStHi : 448 ≤ STACK_MEM_HI.toNat := by decide
  obtain ⟨_, s0, hPz, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases pubkeyIsZero_pure hPz
  obtain ⟨-, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨-, hRun⟩ := bind_requireKeyEq_ok hRun
  obtain ⟨⟨⟩, s1, hVm, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases checkDexVaultAndMint_pure hVm
  obtain ⟨-, hRun⟩ := bind_requireKeyNe_ok hRun
  svm_symexec hRun 4
  obtain ⟨r1, _, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hLe, hr1, -, rfl⟩ := (subU64At_ok_iff ..).mp h1
  obtain ⟨r2, _, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp h2
  obtain ⟨r3, _, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp h3
  svm_symexec hRun 2
  have tr := trio_write_reads hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hSz0 hSz1
    (t := cs) (mOff := mOff) (dOff := dOff) (vM := r1) (vD := r2) (vV := r3) hmB hmF hmS hdB
  let s3 := ((cs.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + mOff) r1).writeU64
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff) r2).writeU64
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) r3
  have hSp3 : 448 ≤ s3.stackSp.toNat ∧ s3.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have hEq : s3.stackSp = STACK_MEM_HI := hSp
    rw [hEq]
    omega
  have hX := tokenTransferCheckedSigned_preserves_slot1 hv hLen hNd
    (fun k hk => (tr.2.2.2 k hk (hNd k)).trans (nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)).2.2.1)
    (jSrc := ⟨5, by decide⟩) (jMint := ⟨4, by decide⟩) (jDst := ⟨3, by decide⟩) (jAuth := ⟨5, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) hSp3 hRun
  have hIFB : MktOff.insFronted.toNat + 8 ≤ MktOff.size.toNat := by decide
  have eM := slot1_read_eq hv hLen (hNd ⟨1, by decide⟩) hX (off := mOff) (by omega)
  have eF := slot1_read_eq hv hLen (hNd ⟨1, by decide⟩) hX (off := MktOff.insFronted) (by omega)
  exact ⟨hLe, (eM.1.trans tr.1).trans hr1, eF.1.trans tr.2.1, eM.2.trans tr.2.2.1⟩

/-- Slot-1 VM postcondition for `handleDepositInsurance` (`false`) and `handleDepositBuffer` (`true`). -/
theorem deposit_vm_post {cs cs' : SvmState} {specs : List SerializedAccSpec} {isBuf : Bool}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hSp : cs.stackSp = STACK_MEM_HI)
    (hRun : (if isBuf then handleDepositBuffer else handleDepositInsurance) ACC_MEM_LO cs = .ok () cs') :
    ∃ (hLen : 7 ≤ specs.length), (specs[1]'(by omega)).isDup = false ∧
      (specs[1]'(by omega)).isWritable ≠ 0 ∧
      (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ∧
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
      let off := if isBuf then MktOff.buffer else MktOff.insurance
      let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
      let cash := cs.readU64 (mData + off)
      cash.toNat + amt.toNat < 2 ^ 64 ∧ cs'.readU64 (mData + off) = cash + amt ∧
      cs'.readU64 (mData + MktOff.insFronted) = cs.readU64 (mData + MktOff.insFronted) ∧
      cs'.mem (mData + MktOff.status) = cs.mem (mData + MktOff.status) := by
  cases isBuf
  · simp only [Bool.false_eq_true, ↓reduceIte] at hRun ⊢
    unfold handleDepositInsurance at hRun
    obtain ⟨_, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, hLen, rfl, hNd⟩ := unpack7_valid hv hU
    obtain ⟨hW1, hO1, hS0, hS1, hRun⟩ := peel_common_header hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hRun
    exact ⟨hLen, hNd ⟨1, by decide⟩, hW1, hO1, deposit_body hv hSp hLen hNd hS0 hS1
      (by decide) (by decide) (by decide) (by decide) hRun⟩
  · simp only [↓reduceIte] at hRun ⊢
    unfold handleDepositBuffer at hRun
    obtain ⟨_, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, hLen, rfl, hNd⟩ := unpack7_valid hv hU
    obtain ⟨hW1, hO1, hS0, hS1, hRun⟩ := peel_common_header hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hRun
    exact ⟨hLen, hNd ⟨1, by decide⟩, hW1, hO1, deposit_body hv hSp hLen hNd hS0 hS1
      (by decide) (by decide) (by decide) (by decide) hRun⟩

/-- Slot-1 VM postcondition for `handleWithdrawInsurance` (`false`) and `handleWithdrawBuffer` (`true`). -/
theorem withdraw_vm_post {cs cs' : SvmState} {specs : List SerializedAccSpec} {isBuf : Bool}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hSp : cs.stackSp = STACK_MEM_HI)
    (hRun : (if isBuf then handleWithdrawBuffer else handleWithdrawInsurance) ACC_MEM_LO cs = .ok () cs') :
    ∃ (hLen : 7 ≤ specs.length), (specs[1]'(by omega)).isDup = false ∧
      (specs[1]'(by omega)).isWritable ≠ 0 ∧
      (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ∧
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
      let off := if isBuf then MktOff.buffer else MktOff.insurance
      let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
      let cash := cs.readU64 (mData + off)
      amt.toNat ≤ cash.toNat ∧ cs'.readU64 (mData + off) = cash - amt ∧
      cs'.readU64 (mData + MktOff.insFronted) = cs.readU64 (mData + MktOff.insFronted) ∧
      cs'.mem (mData + MktOff.status) = cs.mem (mData + MktOff.status) := by
  cases isBuf
  · simp only [Bool.false_eq_true, ↓reduceIte] at hRun ⊢
    unfold handleWithdrawInsurance at hRun
    obtain ⟨_, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, hLen, rfl, hNd⟩ := unpack7_valid hv hU
    obtain ⟨hW1, hO1, hS0, hS1, hRun⟩ := peel_common_header hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hRun
    exact ⟨hLen, hNd ⟨1, by decide⟩, hW1, hO1, withdraw_body hv hSp hLen hNd hS0 hS1
      (by decide) (by decide) (by decide) (by decide) hRun⟩
  · simp only [↓reduceIte] at hRun ⊢
    unfold handleWithdrawBuffer at hRun
    obtain ⟨_, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, hLen, rfl, hNd⟩ := unpack7_valid hv hU
    obtain ⟨hW1, hO1, hS0, hS1, hRun⟩ := peel_common_header hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hRun
    exact ⟨hLen, hNd ⟨1, by decide⟩, hW1, hO1, withdraw_body hv hSp hLen hNd hS0 hS1
      (by decide) (by decide) (by decide) (by decide) hRun⟩

/-- Read the 8-byte `UInt64` payload at offset 1 of a 9-byte marshaled CPI instruction. -/
theorem marshal_ix_u64_at1 {pid : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs : SvmState} (hM : marshalCpiCalleeState pid mem inv = some cs)
    (hDl : inv.dataLen = 9) (hSrcNW : inv.dataPtr.toNat + 9 ≤ 2 ^ 64) :
    cs.readU64 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1) =
      memReadU64 mem (inv.dataPtr + 1) := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hAfter : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) := hv.accPtr_toNat (Nat.le_refl _)
  have hNoW := hv.noWrap
  have hDlN : inv.dataLen.toNat = 9 := congrArg UInt64.toNat hDl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hA8 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 := by
    rw [u64_add_toNat_noWrap (by omega), hAfter, h8]
  have hA9 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 9 := by
    rw [u64_add_toNat_noWrap (by omega), hA8, h1]
  have hD1 : (inv.dataPtr + 1).toNat = inv.dataPtr.toNat + 1 := by
    rw [u64_add_toNat_noWrap (by omega), h1]
  let dstP := afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1
  let srcP := inv.dataPtr + 1
  have hDstP : dstP.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 9 := hA9
  have hSrcP : srcP.toNat = inv.dataPtr.toNat + 1 := hD1
  have hB (k : Nat) (hk : k < 8) : cs.mem (dstP + UInt64.ofNat k) = mem (srcP + UInt64.ofNat k) := by
    have hL : dstP + UInt64.ofNat k =
        afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat (1 + k) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega), hDstP, hA8]
      omega
    have hR : srcP + UInt64.ofNat k = inv.dataPtr + UInt64.ofNat (1 + k) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega), hSrcP]
      omega
    rw [hL, hR]
    exact marshalCpiCalleeState_ix_byte hM (by omega)
  have b0 : cs.mem dstP = mem srcP := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hB 0 (by decide)
  have b1 : cs.mem (dstP + 1) = mem (srcP + 1) := hB 1 (by decide)
  have b2 : cs.mem (dstP + 2) = mem (srcP + 2) := hB 2 (by decide)
  have b3 : cs.mem (dstP + 3) = mem (srcP + 3) := hB 3 (by decide)
  have b4 : cs.mem (dstP + 4) = mem (srcP + 4) := hB 4 (by decide)
  have b5 : cs.mem (dstP + 4 + 1) = mem (srcP + 4 + 1) := by
    rw [u64_add_assoc dstP 4 1, u64_add_assoc srcP 4 1]
    exact hB 5 (by decide)
  have b6 : cs.mem (dstP + 4 + 2) = mem (srcP + 4 + 2) := by
    rw [u64_add_assoc dstP 4 2, u64_add_assoc srcP 4 2]
    exact hB 6 (by decide)
  have b7 : cs.mem (dstP + 4 + 3) = mem (srcP + 4 + 3) := by
    rw [u64_add_assoc dstP 4 3, u64_add_assoc srcP 4 3]
    exact hB 7 (by decide)
  change cs.readU64 dstP = memReadU64 mem srcP
  unfold SvmState.readU64 SvmState.readU32 memReadU64 memReadU32
  dsimp only
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

#print axioms deposit_vm_post
#print axioms withdraw_vm_post
#print axioms marshal_ix_u64_at1

end Percolator.Verify.TypedAuthenticCorePoolVm

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticCorePoolVm."
