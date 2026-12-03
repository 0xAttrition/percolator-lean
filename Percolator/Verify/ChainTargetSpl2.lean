import Percolator.Verify.ChainTargetSpl
import Percolator.Verify.ChainOpInsSwaps
import Percolator.Verify.ChainOp12Swap
import Percolator.Verify.T4InsReceiptTrace
import Percolator.Verify.T2OutflowAuth

/-!
# Target-Tx Preservation for Remaining 3 SPL-CPI Opcodes (Ops 8, 9, 12)

Proves `ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost)` directly on
`serializeTx c metas signers ix df.percProgId` under `defaultCpiHandler` (with ZERO assumed
CPI laws and ZERO `sorry`) for:
- **Op 8** (`DepositInsurance`, `targetTx_op8_ok`)
- **Op 9** (`WithdrawInsurance`, `targetTx_op9_ok`, with `0 < chainMktTotalInsShares c' mKey`)
- **Op 12** (`Liquidate`, `targetTx_op12_ok`, both `mode = 0` and `mode = 1`)
-/

namespace Percolator.Verify.ChainTargetSpl2

open LeanSVM LeanSVM.Verify Percolator Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainSplCpi Percolator.Verify.ChainSplLaws
open Percolator.Verify.ChainOpSwap Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainOpInsSwaps Percolator.Verify.ChainOp12Swap
open Percolator.Verify.ChainCommit Percolator.Verify.ChainTargetPure
open Percolator.Verify.ChainTargetSpl

/-! ===========================================================================
    SECTION 0: TINY CPI-SWAP, WRITABLE-EXTRACTION & MARKET-NAV HELPERS
    =========================================================================== -/

theorem readU8_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    ({ s with cpiHandler := h }).readU8 p = s.readU8 p := rfl

theorem readU16_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    ({ s with cpiHandler := h }).readU16 p = s.readU16 p := rfl

theorem mktIns_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    UserSecurity.mktIns { s with cpiHandler := h } p = UserSecurity.mktIns s p := rfl

theorem dataPtr_toNat {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) :
    (AccountView.dataPtr a).toNat = a.toNat + 88 := by
  unfold AccountView.dataPtr; exact u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)

theorem keyPtr_toNat {a : AccountView} (h : a.toNat + 8 < 2 ^ 64) :
    (AccountView.keyPtr a).toNat = a.toNat + 8 := by
  unfold AccountView.keyPtr; exact u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)

theorem ownerPtr_toNat {a : AccountView} (h : a.toNat + 40 < 2 ^ 64) :
    (AccountView.ownerPtr a).toNat = a.toNat + 40 := by
  unfold AccountView.ownerPtr; exact u64_add_toNat_noWrap (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)

theorem readPubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 32 < 2 ^ 64)
    (hEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat p 32 x → s1.mem x = s2.mem x) :
    LeanSVM.Verify.readPubkey s1 p = LeanSVM.Verify.readPubkey s2 p := by
  have hU64 : ∀ (off : UInt64), off.toNat + 8 ≤ 32 → s1.readU64 (p + off) = s2.readU64 (p + off) := fun off hoff => by
    have hpo := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
    exact readU64_eq_of_memEqRange (by rw [hpo]; omega) fun x hx =>
      hEq x (by unfold inSpan at hx; rw [hpo] at hx; omega)
        (by unfold inSpan at hx; unfold inSpanNat; rw [hpo] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  unfold LeanSVM.Verify.readPubkey
  have h0 : s1.readU64 p = s2.readU64 p := by
    have h := hU64 0 (by decide); rwa [u64_add_0] at h
  rw [h0, hU64 8 (by decide), hU64 16 (by decide), hU64 24 (by decide)]

private theorem readU32_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 4 < 2 ^ 64)
    (hEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat p 4 x → s1.mem x = s2.mem x) :
    s1.readU32 p = s2.readU32 p := by
  have hB : ∀ (i : UInt64), i.toNat < 4 → s1.mem (p + i) = s2.mem (p + i) := fun i hi => by
    have hpi := u64_add_toNat_noWrap (a := p) (b := i) (by omega)
    exact hEq (p + i) (by rw [hpi]; omega) (by unfold inSpanNat; rw [hpi]; omega)
  unfold SvmState.readU32
  have h0 : s1.mem p = s2.mem p := by have h := hB 0 (by decide); rwa [u64_add_0] at h
  rw [h0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]

private theorem mem_writeU64_of_not_inSpan' (s : SvmState) (p v x : UInt64)
    (hp : p.toNat + 8 < 2 ^ 64) (hNot : ¬ UserSecurity.inSpan p 8 x) :
    (s.writeU64 p v).mem x = s.mem x :=
  UserSecurity.mem_writeU64_outside_pure s p x v hp (fun h => hNot (by unfold UserSecurity.inSpan; have : (8 : UInt64).toNat = 8 := rfl; exact h))

theorem cursorReachableN_det {a : AccountView} {s : SvmState} :
    ∀ {k : Nat} {b1 b2 : AccountView},
      UserSecurity.CursorReachableN a s k b1 →
      UserSecurity.CursorReachableN a s k b2 → b1 = b2
  | 0, _, _, .zero, .zero => rfl
  | _ + 1, _, _, .next r1 h1, .next r2 h2 => by
    have hEq := cursorReachableN_det r1 r2; subst hEq; rw [h1] at h2; cases h2; rfl

theorem parseIxOnly_progPtr_info
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {n : UInt64} {acc0 : AccountView} {ixS : LeanSVM.ByteSlice} {progPtr : Ptr}
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n, acc0, ixS, progPtr) (serializeTx c metas signers ix progId)) :
    ACC_MEM_LO.toNat ≤ progPtr.toNat ∧ progPtr.toNat + 32 < 2 ^ 64 ∧
    (∀ j (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 ≤ progPtr.toNat) := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hP := ChainDispatch.ValidSerializedInput.parseIxOnly_valid hv
  have hEq := hP.symm.trans h0; injection hEq with hTup
  have hPid : progPtr = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size := (congrArg (fun t => t.2.2.2) hTup).symm
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    unfold afterAccsPtr; exact hv.accPtr_toNat (Nat.le_refl _)
  have hNo : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64 := hB.2.2
  have hP1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAft]; have : (8 : UInt64).toNat = 8 := rfl; omega), hAft]; rfl
  have hPT : progPtr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size := by
    rw [hPid, u64_add_toNat_noWrap (by rw [hP1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega), hP1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega, fun j hj hnd => ?_⟩
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hp := hv.accPtr_toNat (Nat.le_of_lt hj')
  have hslot := hv.slotsValid j hj'; unfold ValidAccSlot at hslot; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hslot
  have hFlds := txAccSpecs_nonDup_fields c metas signers hj hnd
  have hTot := accOffsetNat_add_stride_le_total hj'
  have hStr : ((txAccSpecs c metas signers)[j]'hj').stride = (((txAccSpecs c metas signers)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hnd]
  have hBnd := accStride_bounds ((txAccSpecs c metas signers)[j]'hj').dataLen hslot.2.2.2.2.2.2.2.2
  rw [← hStr] at hBnd
  have hSizeLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hDlen : ((txAccSpecs c metas signers)[j]'hj').dataLen.toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [hFlds.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {b : β} {s s' : SvmState}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | err e => rw [hm] at h; cases h
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩

theorem perc_requireNonDup_ok {a : AccountView} {s s' : SvmState}
    (h : Program.requireNonDup a s = .ok () s') :
    s.mem a = ABI.nonDupMarker ∧ s' = s := by
  rw [prog_requireNonDup_ok_iff] at h; exact h

/-- Extract `dex` and `vaultPda` writable flags from Op 8 (`handleDepositInsurance`) under `defaultCpiHandler`. -/
private theorem op8_dex_and_vault_writable
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hSlotDisj : ∀ n acc0 ix progId, Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s →
      ∀ a b, UserSecurity.AccInTx n acc0 s a → UserSecurity.AccInTx n acc0 s b →
        s.mem b = ABI.nonDupMarker → a ≠ b →
        ACC_MEM_LO.toNat ≤ a.toNat ∧
        (a.toNat < b.toNat ∨ b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ a.toNat))
    (hCall : Program.handleDepositInsurance input s = .ok () s') :
    ∃ (dex mkt receipt lp lpTok mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parse8 input s = .ok (dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (dex + ABI.accIsWritableOffset) ≠ 0 ∧
      s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0 ∧
      (((if ix.len ≥ 10 then s.readU8 (ix.ptr + 9) else 0) = 0) → s.mem receipt = ABI.nonDupMarker) := by
  unfold Program.handleDepositInsurance at hCall
  obtain ⟨⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parse8_ok_pure h0; subst s0
  obtain ⟨n, hP0, _, _, _, hRRec, hRLp, hRLT, hRMint, hRVp, hRTok⟩ := UserSecurity.parse8_reach h0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := perc_requireNonDup_ok h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := perc_requireNonDup_ok h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨ndLp, _⟩ := perc_requireNonDup_ok h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨ndLT, _⟩ := perc_requireNonDup_ok h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨ndMint, _⟩ := perc_requireNonDup_ok h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨ndVp, _⟩ := perc_requireNonDup_ok h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨ndTok, _⟩ := perc_requireNonDup_ok h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, _⟩ := UserSecurity.require_ok_elim h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨hDWrt, _⟩ := requireWritable_mem_ne_zero h10; subst s10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have _ := UserSecurity.requireWritable_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h14; subst s14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨_, hTokK, _, _⟩ := UserSecurity.checkDexVaultAndMint_ok_pure h15; subst s15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h16; subst s16
  obtain ⟨_, s17, h17, k17⟩ := bind_ok_elim k16; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h17; subst s17
  obtain ⟨_, s18, h18, k18⟩ := bind_ok_elim k17; have ⟨_, _⟩ := UserSecurity.require_ok_elim h18; subst s18
  obtain ⟨amt, s19, h19, k19⟩ := bind_ok_elim k18; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h19; subst s19
  obtain ⟨_, s20, h20, k20⟩ := bind_ok_elim k19; have ⟨_, _⟩ := UserSecurity.require_ok_elim h20; subst s20
  have hPeelDon : ∀ (jp : UInt8 → SolanaM Unit),
      (if ix.len >= 10 then (do let d ← loadU8 ix.ptr 9; jp d) else (do let d ← pure 0; jp d)) s = .ok () s' →
      ∃ donate : UInt8, donate = (if ix.len >= 10 then s.readU8 (ix.ptr + 9) else 0) ∧ jp donate s = .ok () s' := by
    intro jp hIf; by_cases h10 : ix.len >= 10
    · simp only [h10, ↓reduceIte] at hIf ⊢
      obtain ⟨d, sd, hd, kd⟩ := bind_ok_elim hIf; have ⟨hv, hs⟩ := UserSecurity.loadU8_ok_pure hd; subst sd
      exact ⟨d, hv, kd⟩
    · simp only [h10, ↓reduceIte] at hIf ⊢
      obtain ⟨d, sd, hd, kd⟩ := bind_ok_elim hIf; cases hd; exact ⟨0, rfl, kd⟩
  obtain ⟨donate, hDonEq, k21⟩ := hPeelDon _ k20
  obtain ⟨dec, s22, h22, k22⟩ := bind_ok_elim k21; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h22; subst s22
  have ⟨hLpLo, hLpHi⟩ := (hWf n dex ix progId hP0).1 lp hRLp ndLp
  have ⟨hLTLo, hLTHi⟩ := (hWf n dex ix progId hP0).1 lpTok hRLT ndLT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hTokEq : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId :=
    congrArg (fun k => (⟨k.w0, k.w1, k.w2, k.w3⟩ : Pubkey)) hTokK
  have ⟨hVpWrt, hNdRecOf0⟩ : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0 ∧ (donate = 0 → s.mem receipt = ABI.nonDupMarker) := by
    by_cases hDon : (donate != 0) = true
    · simp only [hDon, ↓reduceIte] at k22
      obtain ⟨_, sX, hX, _⟩ := bind_ok_elim k22
      exact ⟨defaultCpi_tokenTransferChecked_dst_writable tokProg lpTok mint vaultPda lp amt dec s sX
          hCpi (by omega) hSpHi hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokEq hX,
        fun h0 => absurd h0 (bne_iff_ne.mp hDon)⟩
    · simp only [hDon, Bool.false_eq_true, ↓reduceIte] at k22
      obtain ⟨totSh, a1, ha1, k⟩ := bind_ok_elim k22; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha1; subst a1
      obtain ⟨ins, a2, ha2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha2; subst a2
      obtain ⟨_, a3, ha3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha3; subst a3
      obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha4; subst a4
      obtain ⟨_, a5, ha5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha5; subst a5
      obtain ⟨_, a6, ha6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha6; subst a6
      have hPeelFr : ∀ (b : Bool) (jp : UInt64 → SolanaM Unit),
          (if b then (do let f ← pure 0; jp f) else (do let f ← loadU64 (AccountView.dataPtr mkt) MktOff.insFronted; jp f)) s = .ok () s' →
          ∃ f : UInt64, jp f s = .ok () s' := by
        intro b jp hIf; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hIf
          obtain ⟨f, sf, hf, kf⟩ := bind_ok_elim hIf; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure hf; subst sf; exact ⟨f, kf⟩
        · simp only [↓reduceIte] at hIf
          obtain ⟨f, sf, hf, kf⟩ := bind_ok_elim hIf; cases hf; exact ⟨0, kf⟩
      obtain ⟨_, k⟩ := hPeelFr _ _ k
      obtain ⟨_, a8, ha8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha8; subst a8
      obtain ⟨_, a9, ha9, k⟩ := bind_ok_elim k; have ⟨ndRec, _⟩ := perc_requireNonDup_ok ha9; subst a9
      obtain ⟨_, a10, ha10, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure ha10; subst a10
      obtain ⟨_, a11, ha11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure ha11; subst a11
      obtain ⟨rLen, a12, ha12, k⟩ := bind_ok_elim k; have ⟨hrLenV, _⟩ := UserSecurity.loadU64_ok_pure ha12; subst a12
      obtain ⟨_, a13, ha13, k⟩ := bind_ok_elim k; have ⟨hrLenB, _⟩ := UserSecurity.require_ok_elim ha13; subst a13
      have hRecLen : s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size := by rw [← hrLenV]; exact beq_iff_eq.mp hrLenB
      obtain ⟨mid, a14, ha14, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha14; subst a14
      obtain ⟨rMag, a15, ha15, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU32_ok_pure ha15; subst a15
      have ⟨hRecLo, hRecHi⟩ := (hWf n dex ix progId hP0).1 receipt hRRec ndRec
      have hRD := dataPtr_toNat (a := receipt) (by omega)
      have hRNW : (AccountView.dataPtr receipt).toNat + InsOff.size.toNat < 2 ^ 64 := by rw [hRD]; rw [hRecLen] at hRecHi; omega
      let Rr : UInt64 → Prop := inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat
      have hPeelMag : ∀ (jp : Unit → SolanaM Unit),
          (if rMag == 0 then
            (do Program.zeroWordsLoop (AccountView.dataPtr receipt) 0 (InsOff.size >>> 3)
                storeU32 (AccountView.dataPtr receipt) InsOff.magic MAGIC_INSURANCE
                storeU64 (AccountView.dataPtr receipt) InsOff.marketId mid
                pubkeyCopy (AccountView.dataPtr receipt + InsOff.owner) (AccountView.keyPtr lp)
                let r ← pubkeyCopy (AccountView.dataPtr receipt + InsOff.market) (AccountView.keyPtr mkt)
                jp r)
          else
            (do let m2 ← loadU32 (AccountView.dataPtr receipt) InsOff.magic
                SolanaM.require (m2 == MAGIC_INSURANCE) PErr.invalidMagic
                Program.requireKeyEq (AccountView.keyPtr lp) (AccountView.dataPtr receipt + InsOff.owner) PErr.ownerMismatch
                Program.requireKeyEq (AccountView.keyPtr mkt) (AccountView.dataPtr receipt + InsOff.market) PErr.marketMismatch
                let mid2 ← loadU64 (AccountView.dataPtr receipt) InsOff.marketId
                let r ← SolanaM.require (mid2 == mid) PErr.marketMismatch
                jp r)) s = .ok () s' →
          ∃ sR0 : SvmState, sR0.cpiHandler = s.cpiHandler ∧ sR0.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
            2048 ≤ sR0.stackSp.toNat ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ Rr x → sR0.mem x = s.mem x) ∧
            jp () sR0 = .ok () s' := by
        intro jp hIf
        by_cases hM0 : (rMag == 0) = true
        · simp only [hM0, ↓reduceIte] at hIf
          obtain ⟨_, r1, hr1, hIf⟩ := bind_ok_elim hIf
          obtain ⟨_, r2, hr2, hIf⟩ := bind_ok_elim hIf
          obtain ⟨_, r3, hr3, hIf⟩ := bind_ok_elim hIf
          obtain ⟨_, r4, hr4, hIf⟩ := bind_ok_elim hIf
          obtain ⟨_, r5, hr5, kJp⟩ := bind_ok_elim hIf
          have q1 := (cfs_zeroWordsLoop_in (R := Rr) (sz := InsOff.size.toNat) (by omega) (fun _ h => h) 11 0 (InsOff.size >>> 3) (by decide) (by decide)).2 s () r1 (by omega) hSpHi hr1
          have q2 := (cfs_storeU32_in (R := Rr) (sz := InsOff.size.toNat) (by omega) (by decide) (fun _ h => h)).2 r1 () r2 (by omega) (Nat.le_trans q1.2.2.1 hSpHi) hr2
          have q3 := (cfs_storeU64_in (R := Rr) (sz := InsOff.size.toNat) (by omega) (by decide) (fun _ h => h)).2 r2 () r3 (by omega) (Nat.le_trans q2.2.2.1 (Nat.le_trans q1.2.2.1 hSpHi)) hr3
          have q4 := (cfs_pubkeyCopy_in (R := Rr) (sz := InsOff.size.toNat) (by omega) (by decide) (fun _ h => h)).2 r3 () r4 (by omega) (Nat.le_trans q3.2.2.1 (Nat.le_trans q2.2.2.1 (Nat.le_trans q1.2.2.1 hSpHi))) hr4
          have q5 := (cfs_pubkeyCopy_in (R := Rr) (sz := InsOff.size.toNat) (by omega) (by decide) (fun _ h => h)).2 r4 () r5 (by omega) (Nat.le_trans q4.2.2.1 (Nat.le_trans q3.2.2.1 (Nat.le_trans q2.2.2.1 (Nat.le_trans q1.2.2.1 hSpHi)))) hr5
          refine ⟨r5, q5.1.trans (q4.1.trans (q3.1.trans (q2.1.trans q1.1))),
            Nat.le_trans q5.2.2.1 (Nat.le_trans q4.2.2.1 (Nat.le_trans q3.2.2.1 (Nat.le_trans q2.2.2.1 (Nat.le_trans q1.2.2.1 hSpHi)))),
            by have := q1.2.2.2.1; have := q2.2.2.2.1; have := q3.2.2.2.1; have := q4.2.2.2.1; have := q5.2.2.2.1; omega,
            fun x hx hNR => (q5.2.2.2.2 x hx hNR).trans ((q4.2.2.2.2 x hx hNR).trans ((q3.2.2.2.2 x hx hNR).trans ((q2.2.2.2.2 x hx hNR).trans (q1.2.2.2.2 x hx hNR)))),
            kJp⟩
        · simp only [hM0, Bool.false_eq_true, ↓reduceIte] at hIf
          obtain ⟨_, r1, hr1, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU32_ok_pure hr1; subst r1
          obtain ⟨_, r2, hr2, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim hr2; subst r2
          obtain ⟨_, r3, hr3, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure hr3; subst r3
          obtain ⟨_, r4, hr4, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure hr4; subst r4
          obtain ⟨_, r5, hr5, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hr5; subst r5
          obtain ⟨_, r6, hr6, kJp⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim hr6; subst r6
          exact ⟨s, rfl, hSpHi, hSpLo, fun _ _ _ => rfl, kJp⟩
      obtain ⟨sR0, hCpi0, hSpHi0, hSpLo0, hMem0, kR0⟩ := hPeelMag _ k
      have hPeelMint : ∀ (jp : UInt64 → SolanaM Unit),
          (if totSh == 0 then
            (do SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams
                let m ← pure amt
                jp m)
          else
            (do SolanaM.require (ins > 0) PErr.nonzeroState
                let m ← Math.mulDiv64 amt totSh ins
                jp m)) sR0 = .ok () s' →
          ∃ (minted : UInt64) (sR1 : SvmState), sR1.cpiHandler = sR0.cpiHandler ∧
            sR1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ 2000 ≤ sR1.stackSp.toNat ∧
            (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sR1.mem x = sR0.mem x) ∧ jp minted sR1 = .ok () s' := by
        intro jp hIf
        by_cases hT0 : (totSh == 0) = true
        · simp only [hT0, ↓reduceIte] at hIf
          obtain ⟨_, m1, hm1, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim hm1; subst m1
          obtain ⟨m, m2, hm2, kJp⟩ := bind_ok_elim hIf; cases hm2
          exact ⟨amt, sR0, rfl, hSpHi0, by omega, fun _ _ => rfl, kJp⟩
        · simp only [hT0, Bool.false_eq_true, ↓reduceIte] at hIf
          obtain ⟨_, m1, hm1, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim hm1; subst m1
          obtain ⟨m, m2, hm2, kJp⟩ := bind_ok_elim hIf
          have qm := (cfs_mulDiv64 (R := fun _ => False) amt totSh ins).2 sR0 m m2 (by omega) hSpHi0 hm2
          exact ⟨m, m2, qm.1, Nat.le_trans qm.2.2.1 hSpHi0, by have := qm.2.2.2.1; omega, fun x hx => qm.2.2.2.2 x hx id, kJp⟩
      obtain ⟨minted, sR1, hCpi1, hSpHi1, hSpLo1, hMem1, kR1⟩ := hPeelMint _ kR0
      obtain ⟨_, sR2, hR2, kR2⟩ := bind_ok_elim kR1; have ⟨_, _⟩ := UserSecurity.require_ok_elim hR2; subst sR2
      obtain ⟨_, sX, hX, _⟩ := bind_ok_elim kR2
      have hCpiR : sR1.cpiHandler = s.cpiHandler := hCpi1.trans hCpi0
      have hSpLoR : 2000 ≤ sR1.stackSp.toNat := hSpLo1
      have hSpHiR : sR1.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSpHi1
      have hMemR : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ Rr x → sR1.mem x = s.mem x := fun x hx hNR =>
        (hMem1 x hx).trans (hMem0 x hx hNR)
      have hHdrOut : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
          ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 → ACC_MEM_LO.toNat ≤ x.toNat ∧ ¬ Rr x := fun a hRa ndA x hx1 hx2 => by
        have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a hRa ndA
        refine ⟨by omega, fun hin => ?_⟩
        unfold Rr inSpanNat at hin; rw [hRD] at hin
        by_cases hEq : a = receipt
        · subst hEq; omega
        · have ⟨_, hD1⟩ := hSlotDisj n dex ix progId hP0 a receipt hRa hRRec ndRec hEq
          have ⟨_, hD2⟩ := hSlotDisj n dex ix progId hP0 receipt a hRRec hRa ndA (Ne.symm hEq)
          rw [hRecLen] at hD1; have : InsOff.size.toNat = 88 := rfl
          rcases hD1 with d1 | d1 <;> rcases hD2 with d2 | d2 <;> omega
      have hTokK2 := keyPtr_toNat (a := tokProg) (by omega)
      have hTokEqR : LeanSVM.Verify.readPubkey sR1 (AccountView.keyPtr tokProg) = splTokenProgId := by
        rw [readPubkey_eq_of_mem_agree (s1 := sR1) (s2 := s) (by rw [hTokK2]; omega) (by rw [hTokK2]; omega) fun x _ hx => by
          unfold inSpanNat at hx; rw [hTokK2] at hx
          have ⟨hLo, hNot⟩ := hHdrOut tokProg hRTok ndTok x (by omega) (by omega)
          exact hMemR x hLo hNot]
        exact hTokEq
      have hVpWrtR := defaultCpi_tokenTransferChecked_dst_writable tokProg lpTok mint vaultPda lp amt dec sR1 sX
        (hCpiR.trans hCpi) (by omega) hSpHiR hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokEqR hX
      have hV2 : (vaultPda + ABI.accIsWritableOffset).toNat = vaultPda.toNat + 2 :=
        u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
      have ⟨hVLo, hVNot⟩ := hHdrOut vaultPda hRVp ndVp (vaultPda + ABI.accIsWritableOffset) (by rw [hV2]; omega) (by rw [hV2]; omega)
      rw [hMemR _ hVLo hVNot] at hVpWrtR
      exact ⟨hVpWrtR, fun _ => ndRec⟩
  exact ⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId, h0, hDWrt, hVpWrt, fun h0 => hNdRecOf0 (hDonEq.trans h0)⟩

/-- Direct spec for Op 8 donate branch (`donate ≠ 0`) under `SplTokenV1RuntimeLaw`:
    ZERO `receipt` nonDup requirement, exact `dexFiveSum' = V' ≤ SPL'` + `I_m' = I_m + amt` + `S_m' = S_m` + frame! -/
private theorem op8_donate_spec {input : Ptr} {s s' : SvmState}
    {dex mkt receipt lp lpTok mint vaultPda tokProg : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hSplLaw : UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler)
    (hP8 : Input.parse8 input s = .ok (dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId) s)
    (hDon : (if ix.len ≥ 10 then s.readU8 (ix.ptr + 9) else 0) ≠ 0)
    (hCall : Program.handleDepositInsurance input s = .ok () s') :
    ∃ amt : UInt64,
      0 < amt.toNat ∧
      UserSecurity.SplTokAcc s lpTok ∧ UserSecurity.SplTokAcc s vaultPda ∧
      (UserSecurity.ValidAccBuf dex DexOff.size → UserSecurity.ValidAccBuf mkt MktOff.size →
       UserSecurity.ValidAccBuf vaultPda UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.ValidAccBuf lpTok UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
       UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr lpTok) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr lpTok) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.splBalance s' vaultPda = UserSecurity.splBalance s vaultPda + amt.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat + amt.toNat ∧
       UserSecurity.dexFiveSum s' (AccountView.dataPtr dex) = UserSecurity.dexFiveSum s (AccountView.dataPtr dex) + amt.toNat ∧
       s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
       UserSecurity.readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda) = UserSecurity.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
       UserSecurity.MktMetaEq (AccountView.dataPtr mkt) s s' ∧
       s'.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps) = s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps) ∧
       UserSecurity.mktIns s' (AccountView.dataPtr mkt) = UserSecurity.mktIns s (AccountView.dataPtr mkt) + amt.toNat ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares) = s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares) ∧
       (∀ a : UInt64, UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ UserSecurity.inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
         ¬ UserSecurity.inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
         ¬ UserSecurity.inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
         ¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 a →
         ¬ UserSecurity.inSpan (AccountView.dataPtr lpTok + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 a →
         ¬ UserSecurity.inSpan (AccountView.dataPtr lpTok + 72) 57 a →
         s'.mem a = s.mem a)) := by
  unfold Program.handleDepositInsurance at hCall
  obtain ⟨_, s0, h0, k0⟩ := bind_ok_elim hCall; rw [hP8] at h0; cases h0
  obtain ⟨_, s1, h1, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := perc_requireNonDup_ok h1; subst s1
  obtain ⟨_, s2, h2, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := perc_requireNonDup_ok h2; subst s2
  obtain ⟨_, s3, h3, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := perc_requireNonDup_ok h3; subst s3
  obtain ⟨_, s4, h4, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := perc_requireNonDup_ok h4; subst s4
  obtain ⟨_, s5, h5, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := perc_requireNonDup_ok h5; subst s5
  obtain ⟨_, s6, h6, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := perc_requireNonDup_ok h6; subst s6
  obtain ⟨_, s7, h7, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := perc_requireNonDup_ok h7; subst s7
  obtain ⟨_, s8, h8, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h8; subst s8
  obtain ⟨_, s9, h9, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k0⟩ := bind_ok_elim k0; have _ := UserSecurity.requireWritable_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k0⟩ := bind_ok_elim k0; have _ := UserSecurity.requireWritable_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k0⟩ := bind_ok_elim k0; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k0⟩ := bind_ok_elim k0; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h14; subst s14
  obtain ⟨_, s15, h15, k0⟩ := bind_ok_elim k0; have ⟨_, hTokK, _, _⟩ := UserSecurity.checkDexVaultAndMint_ok_pure h15; subst s15
  obtain ⟨_, s16, h16, k0⟩ := bind_ok_elim k0; have ⟨_, hLTNeVpK⟩ := UserSecurity.requireKeyNe_ok_pure h16; subst s16
  obtain ⟨_, s17, h17, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h17; subst s17
  obtain ⟨_, s18, h18, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h18; subst s18
  obtain ⟨amt, s19, h19, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h19; subst s19
  obtain ⟨_, s20, h20, k0⟩ := bind_ok_elim k0; have ⟨hAmtB, _⟩ := UserSecurity.require_ok_elim h20; subst s20
  have hAmtPos : 0 < amt.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtB)
  have hPeelDon : ∀ (jp : UInt8 → SolanaM Unit),
      (if ix.len >= 10 then (do let d ← loadU8 ix.ptr 9; jp d) else (do let d ← pure 0; jp d)) s = .ok () s' →
      ∃ donate : UInt8, donate = (if ix.len >= 10 then s.readU8 (ix.ptr + 9) else 0) ∧ jp donate s = .ok () s' := by
    intro jp hIf; by_cases h10 : ix.len >= 10
    · simp only [h10, ↓reduceIte] at hIf ⊢
      obtain ⟨d, sd, hd, kd⟩ := bind_ok_elim hIf; have ⟨hv, hs⟩ := UserSecurity.loadU8_ok_pure hd; subst sd
      exact ⟨d, hv, kd⟩
    · simp only [h10, ↓reduceIte] at hIf ⊢
      obtain ⟨d, sd, hd, kd⟩ := bind_ok_elim hIf; cases hd; exact ⟨0, rfl, kd⟩
  obtain ⟨donate, hDonEq, k0⟩ := hPeelDon _ k0
  obtain ⟨dec, s22, h22, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h22; subst s22
  have hDonB : (donate != 0) = true := bne_iff_ne.mpr (hDonEq.symm ▸ hDon)
  simp only [hDonB, ↓reduceIte] at k0
  obtain ⟨_, sX, hX, k1⟩ := bind_ok_elim k0
  have hLTNeVp : lpTok ≠ vaultPda := fun h => hLTNeVpK (by rw [h])
  have ⟨_, hTokLT, hTokVp, _, _, _, hXNe, _⟩ := hSplLaw.1 tokProg lpTok mint vaultPda lp amt dec s sX rfl hTokK hX
  have ⟨_, hVpBalX, hXFrame⟩ := hXNe hLTNeVp
  obtain ⟨_, s1, ha1, k2⟩ := bind_ok_elim k1; have ⟨hNo1, hs1⟩ := UserSecurity.addU64At_ok_pure ha1
  obtain ⟨_, s2, ha2, k3⟩ := bind_ok_elim k2; have ⟨hNo2, hs2⟩ := UserSecurity.addU64At_ok_pure ha2
  have ⟨hNo3, hs3⟩ := UserSecurity.addU64At_ok_pure k3
  refine ⟨amt, hAmtPos, hTokLT, hTokVp, fun hBD hBM hBV hBLT hDM hDV hDLT hMV hMLT => ?_⟩
  have hDD := UserSecurity.validAccBuf_dataPtr hBD
  have hMD := UserSecurity.validAccBuf_dataPtr hBM
  have hVD := UserSecurity.validAccBuf_dataPtr hBV
  have hLTD := UserSecurity.validAccBuf_dataPtr hBLT
  have h160D := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultBalance (by have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
  have h176D := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.totalInsurance (by have : DexOff.totalInsurance.toNat = 176 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
  have h160M := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.insurance (by have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
  have hFr : ∀ a : UInt64, UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ UserSecurity.inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr lpTok + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr lpTok + 72) 57 a →
      s'.mem a = s.mem a := fun a hLo h1 h2 h3 h4 h5 h6 => by
    have hM3 : s'.mem a = s2.mem a := by rw [hs3]; exact mem_writeU64_of_not_inSpan' _ _ _ a (by rw [h160M]; have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) h3
    have hM2 : s2.mem a = s1.mem a := by rw [hs2]; exact mem_writeU64_of_not_inSpan' _ _ _ a (by rw [h176D]; have : DexOff.totalInsurance.toNat = 176 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) h2
    have hM1 : s1.mem a = sX.mem a := by rw [hs1]; exact mem_writeU64_of_not_inSpan' _ _ _ a (by rw [h160D]; have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) h1
    rw [hM3, hM2, hM1]; exact hXFrame a hLo h5 h4 (Or.inr h6)
  have hDSubDisj : ∀ (off len : UInt64), off.toNat + len.toNat ≤ DexOff.size.toNat →
      ∀ (base sz : UInt64), base.toNat + sz.toNat < 2 ^ 64 →
      UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size base sz →
      ∀ (o2 l2 : UInt64), o2.toNat + l2.toNat ≤ sz.toNat →
      ∀ x, UserSecurity.inSpan (AccountView.dataPtr dex + off) len x → ¬ UserSecurity.inSpan (base + o2) l2 x := by
    intro off len hf1 base sz hBsz hdisj o2 l2 hf2 x hx1 hx2
    have h1 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) off (by omega)
    have h2 := UserSecurity.u64_add_toNat_noWrap base o2 (by omega)
    unfold UserSecurity.inSpan at hx1 hx2; unfold UserSecurity.spansDisjoint at hdisj
    rw [h1] at hx1; rw [h2] at hx2; rcases hdisj with d | d <;> omega
  have hMSubDisj : ∀ (off len : UInt64), off.toNat + len.toNat ≤ MktOff.size.toNat →
      ∀ (base sz : UInt64), base.toNat + sz.toNat < 2 ^ 64 →
      UserSecurity.spansDisjoint (AccountView.dataPtr mkt) MktOff.size base sz →
      ∀ (o2 l2 : UInt64), o2.toNat + l2.toNat ≤ sz.toNat →
      ∀ x, UserSecurity.inSpan (AccountView.dataPtr mkt + off) len x → ¬ UserSecurity.inSpan (base + o2) l2 x := by
    intro off len hf1 base sz hBsz hdisj o2 l2 hf2 x hx1 hx2
    have h1 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) off (by omega)
    have h2 := UserSecurity.u64_add_toNat_noWrap base o2 (by omega)
    unfold UserSecurity.inSpan at hx1 hx2; unfold UserSecurity.spansDisjoint at hdisj
    rw [h1] at hx1; rw [h2] at hx2; rcases hdisj with d | d <;> omega
  have hDexX : ∀ (off len : UInt64), off.toNat + len.toNat ≤ DexOff.size.toNat →
      ∀ x, UserSecurity.inSpan (AccountView.dataPtr dex + off) len x → sX.mem x = s.mem x := fun off len hf x hx => by
    have h1 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) off (by omega)
    have hLo : UserSecurity.ACC_MEM_LO.toNat ≤ x.toNat := by unfold UserSecurity.inSpan at hx; rw [h1] at hx; omega
    exact hXFrame x hLo
      (hDSubDisj off len hf _ _ hLTD.2.2 hDLT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) x hx)
      (hDSubDisj off len hf _ _ hVD.2.2 hDV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) x hx)
      (Or.inr (hDSubDisj off len hf _ _ hLTD.2.2 hDLT 72 57 (by decide) x hx))
  have hMktX : ∀ (off len : UInt64), off.toNat + len.toNat ≤ MktOff.size.toNat →
      ∀ x, UserSecurity.inSpan (AccountView.dataPtr mkt + off) len x → sX.mem x = s.mem x := fun off len hf x hx => by
    have h1 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) off (by omega)
    have hLo : UserSecurity.ACC_MEM_LO.toNat ≤ x.toNat := by unfold UserSecurity.inSpan at hx; rw [h1] at hx; omega
    exact hXFrame x hLo
      (hMSubDisj off len hf _ _ hLTD.2.2 hMLT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) x hx)
      (hMSubDisj off len hf _ _ hVD.2.2 hMV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) x hx)
      (Or.inr (hMSubDisj off len hf _ _ hLTD.2.2 hMLT 72 57 (by decide) x hx))
  have hDexFieldUnch : ∀ (off len : UInt64), off.toNat + len.toNat ≤ DexOff.size.toNat →
      (off.toNat + len.toNat ≤ 160 ∨ 168 ≤ off.toNat) → (off.toNat + len.toNat ≤ 176 ∨ 184 ≤ off.toNat) →
      ∀ x, UserSecurity.inSpan (AccountView.dataPtr dex + off) len x → s'.mem x = s.mem x := fun off len hf h1 h2 x hx => by
    have hpo := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) off (by omega)
    exact hFr x (by unfold UserSecurity.inSpan at hx; rw [hpo] at hx; omega)
      (fun hin => by unfold UserSecurity.inSpan at hx hin; rw [hpo] at hx; rw [h160D] at hin; have : DexOff.vaultBalance.toNat = 160 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (fun hin => by unfold UserSecurity.inSpan at hx hin; rw [hpo] at hx; rw [h176D] at hin; have : DexOff.totalInsurance.toNat = 176 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (hDSubDisj off len hf _ _ hMD.2.2 hDM MktOff.insurance 8 (by decide) x hx)
      (hDSubDisj off len hf _ _ hVD.2.2 hDV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) x hx)
      (hDSubDisj off len hf _ _ hLTD.2.2 hDLT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) x hx)
      (hDSubDisj off len hf _ _ hLTD.2.2 hDLT 72 57 (by decide) x hx)
  have hMktFieldUnch : ∀ (off len : UInt64), off.toNat + len.toNat ≤ MktOff.size.toNat →
      (off.toNat + len.toNat ≤ MktOff.insurance.toNat ∨ MktOff.insurance.toNat + 8 ≤ off.toNat) →
      ∀ x, UserSecurity.inSpan (AccountView.dataPtr mkt + off) len x → s'.mem x = s.mem x := fun off len hf h1 x hx => by
    have hpo := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) off (by omega)
    exact hFr x (by unfold UserSecurity.inSpan at hx; rw [hpo] at hx; omega)
      (hMSubDisj off len hf _ _ hDD.2.2 (by unfold UserSecurity.spansDisjoint at hDM ⊢; exact hDM.symm) DexOff.vaultBalance 8 (by decide) x hx)
      (hMSubDisj off len hf _ _ hDD.2.2 (by unfold UserSecurity.spansDisjoint at hDM ⊢; exact hDM.symm) DexOff.totalInsurance 8 (by decide) x hx)
      (fun hin => by unfold UserSecurity.inSpan at hx hin; rw [hpo] at hx; rw [h160M] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (hMSubDisj off len hf _ _ hVD.2.2 hMV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) x hx)
      (hMSubDisj off len hf _ _ hLTD.2.2 hMLT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) x hx)
      (hMSubDisj off len hf _ _ hLTD.2.2 hMLT 72 57 (by decide) x hx)
  have hVpBal' : UserSecurity.splBalance s' vaultPda = UserSecurity.splBalance s vaultPda + amt.toNat := by
    have hV64 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_AMOUNT_OFF
      (by have : UserSecurity.SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; have : UserSecurity.SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
    have hEq : s'.readU64 (AccountView.dataPtr vaultPda + UserSecurity.SPL_TOKEN_AMOUNT_OFF) =
        sX.readU64 (AccountView.dataPtr vaultPda + UserSecurity.SPL_TOKEN_AMOUNT_OFF) :=
      readU64_eq_of_memEqRange (by rw [hV64]; have : UserSecurity.SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; have : UserSecurity.SPL_TOKEN_SIZE.toNat = 165 := rfl; omega) fun x hx => by
        have hNotD : ∀ (off : UInt64), off.toNat + 8 ≤ DexOff.size.toNat → ¬ UserSecurity.inSpan (AccountView.dataPtr dex + off) 8 x := fun off hf hin =>
          hDSubDisj off 8 hf _ _ hVD.2.2 hDV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) x hin hx
        have hNotM : ¬ UserSecurity.inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 x := fun hin =>
          hMSubDisj MktOff.insurance 8 (by decide) _ _ hVD.2.2 hMV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) x hin hx
        rw [hs3, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h160M]; have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) hNotM,
            hs2, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h176D]; have : DexOff.totalInsurance.toNat = 176 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) (hNotD DexOff.totalInsurance (by decide)),
            hs1, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h160D]; have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) (hNotD DexOff.vaultBalance (by decide))]
    unfold UserSecurity.splBalance; rw [hEq]; exact hVpBalX
  have hVbX : sX.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) :=
    readU64_eq_of_memEqRange (by rw [h160D]; have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
      (hDexX DexOff.vaultBalance 8 (by decide))
  have hVb' : (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
      (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat + amt.toNat := by
    have hEq1 : s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = s1.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) :=
      readU64_eq_of_memEqRange (by rw [h160D]; have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) fun x hx => by
        rw [hs3, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h160M]; have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) (hDSubDisj DexOff.vaultBalance 8 (by decide) _ _ hMD.2.2 hDM MktOff.insurance 8 (by decide) x hx),
            hs2, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h176D]; have : DexOff.totalInsurance.toNat = 176 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) (fun hin => by unfold inSpan at hx; unfold UserSecurity.inSpan at hin; rw [h160D] at hx; rw [h176D] at hin; have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalInsurance.toNat = 176 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)]
    rw [hEq1, hs1, SvmState.readU64_writeU64_same, u64_add_toNat_noWrap (by omega), hVbX]
  have hIns' : (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat =
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + amt.toNat := by
    have hInsS1 : s1.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) = s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) :=
      readU64_eq_of_memEqRange (by rw [h176D]; have : DexOff.totalInsurance.toNat = 176 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) fun x hx => by
        rw [hs1, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h160D]; have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) (fun hin => by unfold inSpan at hx; unfold UserSecurity.inSpan at hin; rw [h176D] at hx; rw [h160D] at hin; have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalInsurance.toNat = 176 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)]
        exact hDexX DexOff.totalInsurance 8 (by decide) x hx
    have hEq2 : s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) = s2.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) :=
      readU64_eq_of_memEqRange (by rw [h176D]; have : DexOff.totalInsurance.toNat = 176 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) fun x hx => by
        rw [hs3, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h160M]; have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) (hDSubDisj DexOff.totalInsurance 8 (by decide) _ _ hMD.2.2 hDM MktOff.insurance 8 (by decide) x hx)]
    rw [hEq2, hs2, SvmState.readU64_writeU64_same, u64_add_toNat_noWrap (by omega), hInsS1]
  have hMIns' : UserSecurity.mktIns s' (AccountView.dataPtr mkt) = UserSecurity.mktIns s (AccountView.dataPtr mkt) + amt.toNat := by
    have hMIS2 : s2.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) :=
      readU64_eq_of_memEqRange (by rw [h160M]; have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) fun x hx => by
        rw [hs2, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h176D]; have : DexOff.totalInsurance.toNat = 176 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) (hMSubDisj MktOff.insurance 8 (by decide) _ _ hDD.2.2 (by unfold UserSecurity.spansDisjoint at hDM ⊢; exact hDM.symm) DexOff.totalInsurance 8 (by decide) x hx),
            hs1, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h160D]; have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) (hMSubDisj MktOff.insurance 8 (by decide) _ _ hDD.2.2 (by unfold UserSecurity.spansDisjoint at hDM ⊢; exact hDM.symm) DexOff.vaultBalance 8 (by decide) x hx)]
        exact hMktX MktOff.insurance 8 (by decide) x hx
    unfold UserSecurity.mktIns
    rw [hs3, SvmState.readU64_writeU64_same, u64_add_toNat_noWrap (by omega), hMIS2]
  have hDU64 : ∀ (off : UInt64), off.toNat + 8 ≤ DexOff.size.toNat →
      (off.toNat + 8 ≤ 160 ∨ 168 ≤ off.toNat) → (off.toNat + 8 ≤ 176 ∨ 184 ≤ off.toNat) →
      s'.readU64 (AccountView.dataPtr dex + off) = s.readU64 (AccountView.dataPtr dex + off) := fun off hf h1 h2 =>
    readU64_eq_of_memEqRange (by rw [UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) off (by omega)]; omega)
      (hDexFieldUnch off 8 hf h1 h2)
  have hMU64 : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
      (off.toNat + 8 ≤ MktOff.insurance.toNat ∨ MktOff.insurance.toNat + 8 ≤ off.toNat) →
      s'.readU64 (AccountView.dataPtr mkt + off) = s.readU64 (AccountView.dataPtr mkt + off) := fun off hf h1 =>
    readU64_eq_of_memEqRange (by rw [UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) off (by omega)]; omega)
      (hMktFieldUnch off 8 hf h1)
  have hAccLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  refine ⟨hVpBal', hVb', ?_, ?_, ?_, ?_, ?_, hMIns', hMU64 MktOff.totalInsShares (by decide) (by decide), hFr⟩
  · unfold UserSecurity.dexFiveSum
    rw [hDU64 DexOff.totalCapital (by decide) (by decide) (by decide), hIns',
        hDU64 DexOff.totalResidual (by decide) (by decide) (by decide),
        hDU64 DexOff.totalSurplus (by decide) (by decide) (by decide),
        hDU64 DexOff.totalRewards (by decide) (by decide) (by decide)]; omega
  · have h0 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.magic (by have : DexOff.magic.toNat = 0 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
    exact readU32_eq_of_mem_agree (by rw [h0]; have : DexOff.magic.toNat = 0 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
      (by rw [h0]; have : DexOff.magic.toNat = 0 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
      fun x _ hx => hDexFieldUnch DexOff.magic 4 (by decide) (by decide) (by decide) x (by unfold UserSecurity.inSpan; unfold inSpanNat at hx; have : (4 : UInt64).toNat = 4 := rfl; exact hx)
  · have h72 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultPda (by have : DexOff.vaultPda.toNat = 72 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
    have hEq := readPubkey_eq_of_mem_agree (s1 := s') (s2 := s) (by rw [h72]; have : DexOff.vaultPda.toNat = 72 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
      (by rw [h72]; have : DexOff.vaultPda.toNat = 72 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
      fun x _ hx => hDexFieldUnch DexOff.vaultPda 32 (by decide) (by decide) (by decide) x (by unfold UserSecurity.inSpan; unfold inSpanNat at hx; have : (32 : UInt64).toNat = 32 := rfl; exact hx)
    exact congrArg (fun k => (⟨k.w0, k.w1, k.w2, k.w3⟩ : UserSecurity.Pubkey)) hEq
  · refine ⟨?_, ?_, ?_, hMU64 MktOff.rewardBps (by decide) (by decide)⟩
    · have h0 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.magic (by have : MktOff.magic.toNat = 0 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
      exact readU32_eq_of_mem_agree (by rw [h0]; have : MktOff.magic.toNat = 0 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
        (by rw [h0]; have : MktOff.magic.toNat = 0 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
        fun x _ hx => hMktFieldUnch MktOff.magic 4 (by decide) (by decide) x (by unfold UserSecurity.inSpan; unfold inSpanNat at hx; have : (4 : UInt64).toNat = 4 := rfl; exact hx)
    · unfold SvmState.readU8
      exact hMktFieldUnch MktOff.status 1 (by decide) (by decide) _ (by unfold UserSecurity.inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)
    · have h16 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.dex (by have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
      have hEq := readPubkey_eq_of_mem_agree (s1 := s') (s2 := s) (by rw [h16]; have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
        (by rw [h16]; have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
        fun x _ hx => hMktFieldUnch MktOff.dex 32 (by decide) (by decide) x (by unfold UserSecurity.inSpan; unfold inSpanNat at hx; have : (32 : UInt64).toNat = 32 := rfl; exact hx)
      exact congrArg (fun k => (⟨k.w0, k.w1, k.w2, k.w3⟩ : UserSecurity.Pubkey)) hEq
  · have h6 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.maxFrontBps (by have : MktOff.maxFrontBps.toNat = 6 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
    have h7 := u64_add_toNat_noWrap (a := AccountView.dataPtr mkt + MktOff.maxFrontBps) (b := 1) (by rw [h6]; have : MktOff.maxFrontBps.toNat = 6 := rfl; have : MktOff.size.toNat = 416 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
    unfold SvmState.readU16
    rw [hMktFieldUnch MktOff.maxFrontBps 2 (by decide) (by decide) _ (by unfold UserSecurity.inSpan; have : (2 : UInt64).toNat = 2 := rfl; omega),
        hMktFieldUnch MktOff.maxFrontBps 2 (by decide) (by decide) _ (by unfold UserSecurity.inSpan; rw [h7]; have : (1 : UInt64).toNat = 1 := rfl; have : (2 : UInt64).toNat = 2 := rfl; omega)]

/-- Extract `dex` writable from Op 9 (`handleWithdrawInsurance`). -/
private theorem op9_dex_writable {input : Ptr} {s s' : SvmState}
    (hCall : Program.handleWithdrawInsurance input s = .ok () s') :
    ∃ (dex mkt receipt lp destTok mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict8 input PErr.aliasedAccounts s = .ok (dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (dex + ABI.accIsWritableOffset) ≠ 0 := by
  unfold Program.handleWithdrawInsurance at hCall
  obtain ⟨⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseStrict8_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, _⟩ := bind_ok_elim k2; have ⟨hDWrt, _⟩ := requireWritable_mem_ne_zero h3
  exact ⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId, h0, hDWrt⟩

/-- Extract `dex` writable from Op 12 (`handleLiquidate`). -/
theorem op12_dex_writable {input : Ptr} {s s' : SvmState}
    (hCall : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      s.mem (dex + ABI.accIsWritableOffset) ≠ 0 := by
  unfold Program.handleLiquidate at hCall
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have _ := UserSecurity.nextCursor_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have _ := UserSecurity.nextCursor_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have _ := UserSecurity.nextCursor_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have _ := UserSecurity.nextCursor_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have _ := UserSecurity.nextCursor_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have _ := UserSecurity.nextCursor_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, _⟩ := perc_requireNonDup_ok h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, _⟩ := perc_requireNonDup_ok h9; subst s9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, _⟩ := perc_requireNonDup_ok h10; subst s10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, _⟩ := perc_requireNonDup_ok h11; subst s11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, _⟩ := perc_requireNonDup_ok h12; subst s12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨_, _⟩ := perc_requireNonDup_ok h13; subst s13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨_, _⟩ := perc_requireNonDup_ok h14; subst s14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have _ := UserSecurity.loadOptU8_ok_pure h15; subst s15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨_, _⟩ := UserSecurity.require_ok_elim h16; subst s16
  obtain ⟨_, s17, h17, k17⟩ := bind_ok_elim k16; have _ := UserSecurity.loadOptU64_ok_pure h17; subst s17
  obtain ⟨_, s18, h18, _⟩ := bind_ok_elim k17; have ⟨hDWrt, _⟩ := requireWritable_mem_ne_zero h18
  exact ⟨n, dex, ix, progId, h0, hDWrt⟩

/-- Shared `ChainMktInsOk` + NAV monotonicity bridge for a market `mKey` when `MktMetaEq` and
    `I_m' > 0`, `S_m' > 0`, `maxFrontBps' = maxFrontBps`, and `I_m * S_m' ≤ I_m' * S_m` hold at slot `jm`. -/
theorem commitTx_mkt_ins_of_nav
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    (hMkt0 : ChainMktInsOk df mKey c)
    {jm : Nat} (hjm : jm < metas.length) (hHitM : (metas[jm]'hjm).key = mKey)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hHdrM :
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm + 40) 32 x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm + 80) 8 x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x))
    (hMeta : UserSecurity.MktMetaEq (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (serializeTx c metas signers ix df.percProgId) sPost)
    (hFbEq : sPost.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.maxFrontBps) =
      (serializeTx c metas signers ix df.percProgId).readU16
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.maxFrontBps))
    (hNavM : UserSecurity.mktIns (serializeTx c metas signers ix df.percProgId)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) *
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares)).toNat ≤
      UserSecurity.mktIns sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) *
      ((serializeTx c metas signers ix df.percProgId).readU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares)).toNat)
    (hShPosPost : metaIsWritable metas mKey = true →
      0 < (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares)).toNat) :
    ChainMktInsOk df mKey (commitTx c metas signers sPost) ∧
    chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤
      chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
  obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩ := hMkt0
  by_cases hWrtM : metaIsWritable metas mKey
  · obtain ⟨mA', hM', hMO, hMSzPost, hMByte, hMU16, hMU32, hMU64, hMPk⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost mKey mA hB hMAcc jm hjm hHitM hndM hWrtM hHdrM.1 hHdrM.2
    have hOrM : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hHitM, hMAcc]
    have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM
    rw [hOrM, hMSz0] at hIm
    have hPreMag := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjm hndM MktOff.magic.toNat (by rw [hOrM, hMSz0]; decide)
    have hPreDex := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjm hndM MktOff.dex.toNat (by rw [hOrM, hMSz0]; decide)
    have hPreFb := serializeTx_slot_readU16 c metas signers ix df.percProgId hB hjm hndM MktOff.maxFrontBps.toNat (by rw [hOrM, hMSz0]; decide)
    have hPreIns := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.insurance.toNat (by rw [hOrM, hMSz0]; decide)
    have hPreSh := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.totalInsShares.toNat (by rw [hOrM, hMSz0]; decide)
    have hPreSt := hIm.2.2.2.2.2.2.2.2 MktOff.status.toNat (by decide)
    rw [hOrM, show UInt64.ofNat MktOff.magic.toNat = MktOff.magic from rfl] at hPreMag
    rw [hOrM, show UInt64.ofNat MktOff.dex.toNat = MktOff.dex from rfl] at hPreDex
    rw [hOrM, show UInt64.ofNat MktOff.maxFrontBps.toNat = MktOff.maxFrontBps from rfl] at hPreFb
    rw [hOrM, show UInt64.ofNat MktOff.insurance.toNat = MktOff.insurance from rfl] at hPreIns
    rw [hOrM, show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl] at hPreSh
    rw [show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at hPreSt
    have hShPos' := hShPosPost hWrtM
    have hInsPos' : 0 < (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.insurance)).toNat := by
      unfold UserSecurity.mktIns at hNavM; rw [hPreIns, hPreSh] at hNavM
      exact Nat.pos_of_ne_zero fun h0 => by
        rw [h0, Nat.zero_mul] at hNavM; have hPos := Nat.mul_pos hMInsPos hShPos'; omega
    have hNavOut : chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤
        chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
      unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty
      rw [hM', hMAcc, hMU64 MktOff.insurance.toNat (by rw [hMSz0]; decide),
          hMU64 MktOff.totalInsShares.toNat (by rw [hMSz0]; decide),
          show UInt64.ofNat MktOff.insurance.toNat = MktOff.insurance from rfl,
          show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl]
      unfold UserSecurity.mktIns at hNavM; rw [hPreIns, hPreSh] at hNavM; exact hNavM
    refine ⟨⟨mA', hM', hMO.trans hMOwn, hMSzPost.trans hMSz0, ?_, ?_, ?_, ?_, ?_, ?_⟩, hNavOut⟩
    · rw [hMU32 MktOff.magic.toNat (by rw [hMSz0]; decide), show UInt64.ofNat MktOff.magic.toNat = MktOff.magic from rfl, hMeta.1, hPreMag]; exact hMMag
    · rw [hMPk MktOff.dex.toNat (by rw [hMSz0]; decide), show UInt64.ofNat MktOff.dex.toNat = MktOff.dex from rfl, readPubkey_eq_of_user hMeta.2.2.1, hPreDex]; exact hMDex
    · rw [hMByte MktOff.status.toNat (by rw [hMSz0]; decide), show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl]
      have hStEq : sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status) =
          (serializeTx c metas signers ix df.percProgId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status) := hMeta.2.1
      rw [hStEq, hPreSt]; exact hMSt
    · rw [hMU16 MktOff.maxFrontBps.toNat (by rw [hMSz0]; decide), show UInt64.ofNat MktOff.maxFrontBps.toNat = MktOff.maxFrontBps from rfl, hFbEq, hPreFb]; exact hMFb
    · rw [hMU64 MktOff.insurance.toNat (by rw [hMSz0]; decide), show UInt64.ofNat MktOff.insurance.toNat = MktOff.insurance from rfl]; exact hInsPos'
    · rw [hMU64 MktOff.totalInsShares.toNat (by rw [hMSz0]; decide), show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl]; exact hShPos'
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrtM)
    exact ⟨⟨mA, by rw [hRO]; exact hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩,
      by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hRO]; exact Nat.le_refl _⟩

/-! ===========================================================================
    SECTION 1: OP 8 (`DepositInsurance`)
    =========================================================================== -/

/-- **Op 8 (`DepositInsurance`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op8_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleDepositInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, mkt, receipt, lp, lpTok, vaultPda, ixS, progPtr, h0,
    hRD, hRM, hRR, hRL, hRLT, hRV, ndD, ndM, ndL, ndLT, ndV,
    hLSig, hDLen, hMLen, hMMagPre, hP8Ex, hMktDex, hVpLink, hLTOwnPre, hVpOwnPre, hLTOwnPost, hVpOwnPost,
    hLTAuth, hSwap, hGenOrRec, hVpCredit⟩ :=
    op8_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jl, hjl, hLEq, _, hndLFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRL
  obtain ⟨jlt, hjlt, hLTEq, _, hndLTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLT
  obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndL := hndLFn ndL
  have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
  subst hDEq; subst hMEq; subst hLEq; subst hLTEq; subst hVEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hInv0 := hInv
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have hFrame5 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt) 253 x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) 253 x →
      (∀ jr (hjr : jr < metas.length) (hndR : ((txAccSpecs c metas signers)[jr]'(by rw [txAccSpecs_length]; exact hjr)).isDup = false),
        accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr = receipt →
        (c.acctOrEmpty (metas[jr]'hjr).key).data.size = InsOff.size.toNat →
        (sPre.readU32 (AccountView.dataPtr receipt) = 0 ∨
          LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr receipt + InsOff.market) =
            LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))) →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x) →
      sPost.mem x = sPre.mem x := fun x hLo h1 h2 h3 h4 h5 => by
    rcases hGenOrRec with hGen | ⟨ndR, hRLen, hRPre, hGenR⟩
    · exact hGen x hLo h1 h2 h3 h4
    · obtain ⟨jr, hjr, hREq, _, hndRFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRR
      have hndR := hndRFn ndR
      have hRSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr hndR (hREq ▸ hRLen)
      exact hGenR x hLo h1 h2 (by rw [hREq]; exact h5 jr hjr hndR hREq.symm hRSz hRPre) h3 h4
  have hHdrUnch_notTok : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ jlt → j ≠ jv →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd h1 h2 => by
    have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = sPre.mem x := fun x hx => by
      have hb := hNB x hx
      apply hFrame5 x hb.1
      · by_cases h : j = jd
        · subst h; rw [← hDSz]; exact hb.2.2.2.1
        · have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h'
      · by_cases h : j = jm
        · subst h; intro hin; exact hb.2.2.2.1 (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega)
        · have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h hnd hndM x (by omega) (by omega)).1
          intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega)
      · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt h1 hnd hndLT x (by omega) (by omega)).2.2.1
      · exact (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv h2 hnd hndV x (by omega) (by omega)).2.2.1
      · intro jr hjr hndR _ hRSz _
        by_cases h : j = jr
        · subst h; rw [← hRSz]; exact hb.2.2.2.1
        · have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr h hnd hndR x (by omega) (by omega)).1; rw [hRSz] at h'; exact h'
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  -- `ChainDexMktRewBpsLe` holds UNIVERSALLY for BOTH Branch A and Branch B!
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hLT : j = jlt
      · subst hLT; exact absurd (spl_slot_not_perc_mkt df c metas signers sPost hj hLTOwnPost hOwn) id
      · by_cases hV : j = jv
        · subst hV; exact absurd (spl_slot_not_perc_mkt df c metas signers sPost hj hVpOwnPost hOwn) id
        · have ⟨hO, hL⟩ := hHdrUnch_notTok j hj hnd hLT hV
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
          have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
          have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size := by
            rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1]
          have hJSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := by
            unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz
            have hTN : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size).toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := Nat.mod_eq_of_lt (by omega)
            rw [hTN] at hSz; exact hSz
          have hNeD : j ≠ jd := fun h => by subst h; rw [hDSz] at hJSz; exact absurd hJSz (by decide)
          by_cases hM : j = jm
          · subst hM
            have hPDm := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
            have hRewEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) =
                sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) := by
              have h352 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps).toNat =
                  (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 352 := by
                rw [u64_add_toNat_noWrap (by rw [hPDm]; have : MktOff.rewardBps.toNat = 352 := rfl; have : MktOff.size.toNat = 416 := rfl; omega), hPDm]; rfl
              exact readU64_eq_of_memEqRange (by rw [h352]; have : MktOff.size.toNat = 416 := rfl; omega) fun x hx => by
                unfold inSpan at hx; rw [h352] at hx; have : (8 : UInt64).toNat = 8 := rfl
                have hInJ : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
                  unfold inSpanNat; rw [hPDm, hJSz]; have : MktOff.size.toNat = 416 := rfl; omega
                have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hInJ
                exact hFrame5 x hb.1
                  (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
                  (fun hin => by unfold inSpanNat at hin; rw [hPDm] at hin; omega)
                  (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt hLT hnd hndLT x (by omega) (by omega)).2.2.1
                  (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hV hnd hndV x (by omega) (by omega)).2.2.1
                  fun jr hjr hndR _ hRSz _ => by
                    have hNeR : j ≠ jr := fun h => by subst h; rw [hJSz] at hRSz; exact absurd hRSz (by decide)
                    have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR x (by omega) (by omega)).1; rw [hRSz] at h'; exact h'
            exact mkt_slot_rewBps_preserved df c metas signers ix sPost hB hRew0 hj hkj hnd hWrt hJSz hO hL hMMagPre hRewEq hOwn
          · have hD : ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
                sPost.mem x = sPre.mem x := fun x hx => by
              have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx
              exact hFrame5 x hb.1
                (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
                (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hM hnd hndM x (by omega) (by omega)).1
                    intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
                (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt hLT hnd hndLT x (by omega) (by omega)).2.2.1
                (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hV hnd hndV x (by omega) (by omega)).2.2.1
                fun jr hjr hndR _ hRSz _ => by
                  have hNeR : j ≠ jr := fun h => by subst h; rw [hJSz] at hRSz; exact absurd hRSz (by decide)
                  have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR x (by omega) (by omega)).1; rw [hRSz] at h'; exact h'
            exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
              ⟨hO, hL, fun x hx => hD x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  -- `pKey` is ALWAYS untouched (`976 ≠ 208, 416, 88` and `owner = df.percProgId ≠ splTokenProgId`)!
  obtain ⟨pA, hPAcc, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMCtx, hPLegs⟩ := hUsr0
  obtain ⟨pA', hP', hPO, hPD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey pA hB hPAcc
    fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPAcc]
      have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
      have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
      have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide)
      have hNeLT : j ≠ jlt := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hPOwn)).symm.trans hLTOwnPre)
      have hNeV : j ≠ jv := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hPOwn)).symm.trans hVpOwnPre)
      have ⟨hO, hL⟩ := hHdrUnch_notTok j hj hnd hNeLT hNeV
      refine ⟨hO, hL, fun x hx => ?_⟩
      have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
      exact hFrame5 x hb.1
        (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
        (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by omega)).1
            intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt hNeLT hnd hndLT x (by omega) (by omega)).2.2.1
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNeV hnd hndV x (by omega) (by omega)).2.2.1
        fun jr hjr hndR _ hRSz _ => by
          have hNeR : j ≠ jr := fun h => by subst h; rw [hOr, hPSz0] at hRSz; exact absurd hRSz (by decide)
          have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR x (by omega) (by omega)).1; rw [hRSz] at h'; exact h'
  have hUsrPost : ChainIdleUserOk df u pKey (commitTx c metas signers sPost) :=
    ⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
     by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMCtx,
     fun idx hlt => by rw [hPD]; exact hPLegs idx hlt⟩
  have hCapLe : chainPflCapital c pKey ≤ chainPflCapital (commitTx c metas signers sPost) pKey := by
    unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPAcc, hPD]; exact Nat.le_refl _
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey`
    obtain ⟨hVpKey, hVSz, hVpNat0, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    have hSwapCall := hSwap df.dexKey df.vaultPdaKey hVpNat0
    obtain ⟨mint0, tp0, hP8_0⟩ := hP8Ex
    obtain ⟨d2, m2, r2, l2, lt2, mi2, vp2, tp2, ix2, pid2, hP8b, hDWrtM, hVpWrtM, hNdRecOf0⟩ :=
      op8_dex_and_vault_writable hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf
        (serializeTx_slotDisj c metas signers ix df.percProgId hB) hCall
    rw [hP8_0] at hP8b; cases hP8b
    have hWrtD : metaIsWritable metas df.dexKey := by
      rw [← hDexEq]; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjd hndD hDWrtM
    have hWrtV : metaIsWritable metas df.vaultTokKey := by
      rw [← hVpKey]; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjv hndV hVpWrtM
    have hDNeM : jd ≠ jm := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
    have hDNeV : jd ≠ jv := fun h => by subst h; rw [hDSz] at hVSz; exact absurd hVSz (by decide)
    have hMNeV : jm ≠ jv := fun h => by subst h; rw [hMSz] at hVSz; exact absurd hVSz (by decide)
    have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd hndD (sz := DexOff.size) (by rw [hDSz]; decide)
    have hVBM := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide)
    have hVBV := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv hndV (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz]; decide)
    -- Case-split on donate mode vs LP mode (`(if ixS.len ≥ 10 then sPre.readU8 (ixS.ptr + 9) else 0) ≠ 0`)!
    by_cases hDon : (if ixS.len ≥ 10 then sPre.readU8 (ixS.ptr + 9) else 0) ≠ 0
    · -- SUB-BRANCH A1: Donate mode (`donate ≠ 0`) → `op8_donate_spec` directly!
      have hP8Swap : Input.parse8 ACC_MEM_LO { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } =
          .ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd, accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm,
               receipt, accPtr ACC_MEM_LO (txAccSpecs c metas signers) jl, accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt,
               mint0, accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv, tp0, ixS, progPtr)
              { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } :=
        (ChainOpFrames.cfs_parse8 (R := fun _ => False) ACC_MEM_LO).1 (safeSplCpiHandler df.dexKey df.vaultPdaKey) sPre sPre _ hP8_0
      obtain ⟨amt, hAmtPos, ⟨_, hLTSZ⟩, _, hBodyDon⟩ :=
        op8_donate_spec (safeSplLaw df.dexKey df.vaultPdaKey) hP8Swap hDon hSwapCall
      rw [readU64_with_cpi] at hLTSZ
      have hLTSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlt hndLT hLTSZ
      have hDNeLT : jd ≠ jlt := fun h => by subst h; rw [hDSz] at hLTSz; exact absurd hLTSz (by decide)
      have hMNeLT : jm ≠ jlt := fun h => by subst h; rw [hMSz] at hLTSz; exact absurd hLTSz (by decide)
      have hVBLT := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjlt hndLT (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hLTSz]; decide)
      obtain ⟨hSpl', hVb', hFive', hDMag', hDVp', hMeta', hFbEq', hMIns', hMShEq', hFrame'⟩ :=
        hBodyDon hVBD hVBM hVBV hVBLT
          (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjm hDNeM hndD hndM (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm))
          (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjv hDNeV hndD hndV (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hVSz.symm))
          (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjlt hDNeLT hndD hndLT (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hLTSz.symm))
          (slot_disj_data_pair c metas signers ix df.percProgId hB hjm hjv hMNeV hndM hndV (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hVSz.symm))
          (slot_disj_data_pair c metas signers ix df.percProgId hB hjm hjlt hMNeLT hndM hndLT (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hLTSz.symm))
      unfold UserSecurity.MktMetaEq at hMeta'
      simp only [readU64_with_cpi, readU32_with_cpi, readU16_with_cpi, readU8_with_cpi, user_readPubkey_with_cpi, splBalance_with_cpi, dexFiveSum_with_cpi, mktIns_with_cpi] at hSpl' hVb' hFive' hDMag' hDVp' hMeta' hFbEq' hMIns' hMShEq' hFrame'
      have hLTNeV : jlt ≠ jv := fun h => by
        subst h
        have hC0 := hCall; unfold Program.handleDepositInsurance at hC0
        obtain ⟨_, sa, ha, ka⟩ := bind_ok_elim hC0; rw [hP8_0] at ha; cases ha
        obtain ⟨_, s1, h1, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h1; subst s1
        obtain ⟨_, s2, h2, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h2; subst s2
        obtain ⟨_, s3, h3, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h3; subst s3
        obtain ⟨_, s4, h4, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h4; subst s4
        obtain ⟨_, s5, h5, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h5; subst s5
        obtain ⟨_, s6, h6, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h6; subst s6
        obtain ⟨_, s7, h7, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h7; subst s7
        obtain ⟨_, s8, h8, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := UserSecurity.require_ok_elim h8; subst s8
        obtain ⟨_, s9, h9, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h9; subst s9
        obtain ⟨_, s10, h10, ka⟩ := bind_ok_elim ka; have _ := UserSecurity.requireWritable_ok_pure h10; subst s10
        obtain ⟨_, s11, h11, ka⟩ := bind_ok_elim ka; have _ := UserSecurity.requireWritable_ok_pure h11; subst s11
        obtain ⟨_, s12, h12, ka⟩ := bind_ok_elim ka; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h12; subst s12
        obtain ⟨_, s13, h13, ka⟩ := bind_ok_elim ka; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h13; subst s13
        obtain ⟨_, s14, h14, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h14; subst s14
        obtain ⟨_, s15, h15, ka⟩ := bind_ok_elim ka; have ⟨_, _, _, _⟩ := UserSecurity.checkDexVaultAndMint_ok_pure h15; subst s15
        obtain ⟨_, s16, h16, _⟩ := bind_ok_elim ka; have ⟨_, hNe⟩ := UserSecurity.requireKeyNe_ok_pure h16
        exact hNe rfl
      have hNotField : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
          (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
          (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
          ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
          x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
          (j ≠ k ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) →
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun j hj hnd k hk hndK off len hfit x hx1 hx2 hDisj hin => by
        have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
        have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
        have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
        unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin
        rcases hDisj with hjk | hHdr
        · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hjk hnd hndK; rcases hD with d | d <;> omega
        · by_cases hjk : j = k
          · subst hjk; omega
          · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hjk hnd hndK; rcases hD with d | d <;> omega
      have hHdrAll : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
        have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
        have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
            sPost.mem x = sPre.mem x := fun x hx => by
          have hb := hNB x hx
          have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
          exact hFrame' x (by omega)
            (hNotField j hj hnd jd hjd hndD DexOff.vaultBalance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
            (hNotField j hj hnd jd hjd hndD DexOff.totalInsurance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
            (hNotField j hj hnd jm hjm hndM MktOff.insurance 8 (by rw [hMSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
            (hNotField j hj hnd jv hjv hndV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
            (hNotField j hj hnd jlt hjlt hndLT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
            (hNotField j hj hnd jlt hjlt hndLT 72 57 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
        exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
      have hVNonAmt : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) 165 x →
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 64) 8 x →
          sPost.mem x = sPre.mem x := fun x hx hNot64 => by
        have hIv := slotInfo c metas signers ix df.percProgId hB hjv hndV
        have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) (by omega)
        unfold inSpanNat at hx; rw [hPDv] at hx
        have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
        exact hFrame' x (by omega)
          (hNotField jv hjv hndV jd hjd hndD DexOff.vaultBalance 8 (by rw [hDSz]; decide) x (by omega) (by rw [hVSz]; omega) (Or.inl hDNeV.symm))
          (hNotField jv hjv hndV jd hjd hndD DexOff.totalInsurance 8 (by rw [hDSz]; decide) x (by omega) (by rw [hVSz]; omega) (Or.inl hDNeV.symm))
          (hNotField jv hjv hndV jm hjm hndM MktOff.insurance 8 (by rw [hMSz]; decide) x (by omega) (by rw [hVSz]; omega) (Or.inl hMNeV.symm))
          hNot64
          (hNotField jv hjv hndV jlt hjlt hndLT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSz]; decide) x (by omega) (by rw [hVSz]; omega) (Or.inl hLTNeV.symm))
          (hNotField jv hjv hndV jlt hjlt hndLT 72 57 (by rw [hLTSz]; decide) x (by omega) (by rw [hVSz]; omega) (Or.inl hLTNeV.symm))
      have hBalRel : UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) =
          (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ∧
          (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ≤
          UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) := by
        obtain ⟨dexA, vA, _, hDAcc, hVAcc, _, hDSz0, _, _, hVInit, _, _, _, hFive0, hBack0⟩ := hDex0
        have hOrD : c.acctOrEmpty (metas[jd]'hjd).key = dexA := by unfold Chain.acctOrEmpty; rw [hDexEq, hDAcc]
        have hOrV : c.acctOrEmpty (metas[jv]'hjv).key = vA := by unfold Chain.acctOrEmpty; rw [hVpKey, hVAcc]
        have hRdD := fun (off : UInt64) (hf : off.toNat + 8 ≤ DexOff.size.toNat) => by
          have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjd hndD off.toNat (by rw [hOrD, hDSz0]; exact hf)
          rw [hOrD, UInt64.ofNat_toNat] at h; exact h
        have hFivePre : UserSecurity.dexFiveSum sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) =
            (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat := by
          unfold UserSecurity.dexFiveSum
          rw [hRdD DexOff.totalCapital (by decide), hRdD DexOff.totalInsurance (by decide),
              hRdD DexOff.totalResidual (by decide), hRdD DexOff.totalSurplus (by decide),
              hRdD DexOff.totalRewards (by decide), hRdD DexOff.vaultBalance (by decide)]; exact hFive0
        have hBackPre : (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ≤
            UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) := by
          rw [hRdD DexOff.vaultBalance (by decide)]
          have hSplPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjv hndV 64 (by rw [hOrV, hVInit.2.1]; decide)
          rw [hOrV, show UInt64.ofNat 64 = (64 : UInt64) from rfl] at hSplPre
          unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [hSplPre]; exact hBack0
        dsimp only [sPre] at hFivePre hBackPre hFive' hVb' hSpl'
        exact ⟨by rw [hFive', hVb', hFivePre], by rw [hVb', hSpl']; omega⟩
      have hDexPost := commitTx_dex_vault_pair_conserved df c metas signers ix sPost hB hDex0 hjd hjv hndD hndV hDexEq hVpKey
        hWrtD (Or.inl hWrtV) (hHdrAll jd hjd hndD) (hHdrAll jv hjv hndV) hVNonAmt hDMag' hDVp' hBalRel
      -- `rKey` is untouched in donate mode (`88 ≠ 208, 416, 165`)!
      obtain ⟨rA, hRAcc, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
      obtain ⟨rA', hR', hRO, hRD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost rKey rA hB hRAcc
        fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = rA := by unfold Chain.acctOrEmpty; rw [hkj, hRAcc]
          have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hRSz0] at hDSz; exact absurd hDSz (by decide)
          have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hRSz0] at hMSz; exact absurd hMSz (by decide)
          have hNeV : j ≠ jv := fun h => by subst h; rw [hOr, hRSz0] at hVSz; exact absurd hVSz (by decide)
          have hNeLT : j ≠ jlt := fun h => by subst h; rw [hOr, hRSz0] at hLTSz; exact absurd hLTSz (by decide)
          have ⟨hO, hL⟩ := hHdrAll j hj hnd
          refine ⟨hO, hL, fun x hx => ?_⟩
          have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
          have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
          exact hFrame' x (by omega)
            (hNotField j hj hnd jd hjd hndD DexOff.vaultBalance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inl hNeD))
            (hNotField j hj hnd jd hjd hndD DexOff.totalInsurance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inl hNeD))
            (hNotField j hj hnd jm hjm hndM MktOff.insurance 8 (by rw [hMSz]; decide) x (by omega) (by omega) (Or.inl hNeM))
            (hNotField j hj hnd jv hjv hndV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz]; decide) x (by omega) (by omega) (Or.inl hNeV))
            (hNotField j hj hnd jlt hjlt hndLT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inl hNeLT))
            (hNotField j hj hnd jlt hjlt hndLT 72 57 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inl hNeLT))
      -- `mKey`: either `jm = mKey` (`I_m' = I_m + amt`, `S_m' = S_m`) or `jm ≠ mKey` (untouched!)
      have ⟨hMktPost, hNav⟩ : ChainMktInsOk df mKey (commitTx c metas signers sPost) ∧
          chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤
            chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
        by_cases hHitM : (metas[jm]'hjm).key = mKey
        · obtain ⟨mA, hMAcc, _, hMSz0, _, _, _, _, _, hMShPos⟩ := hMkt0
          have hOrM : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hHitM, hMAcc]
          have hPreSh := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.totalInsShares.toNat (by rw [hOrM, hMSz0]; decide)
          rw [hOrM, show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl] at hPreSh
          dsimp only [sPre] at hMIns' hMShEq' hPreSh
          exact commitTx_mkt_ins_of_nav df c metas signers ix sPost mKey hB hInv0.2.2.1 hjm hHitM hndM
            (hHdrAll jm hjm hndM) hMeta' hFbEq'
            (by rw [hMIns', hMShEq']; exact Nat.mul_le_mul_right _ (by omega))
            (fun _ => by rw [hMShEq', hPreSh]; exact hMShPos)
        · obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩ := hMkt0
          obtain ⟨mA', hM', hMO, hMD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc
            fun j hj hkj hnd => by
              have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
              have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide)
              have hNeM : j ≠ jm := fun h => by subst h; exact hHitM hkj
              have hNeV : j ≠ jv := fun h => by subst h; rw [hOr, hMSz0] at hVSz; exact absurd hVSz (by decide)
              have hNeLT : j ≠ jlt := fun h => by subst h; rw [hOr, hMSz0] at hLTSz; exact absurd hLTSz (by decide)
              have ⟨hO, hL⟩ := hHdrAll j hj hnd
              refine ⟨hO, hL, fun x hx => ?_⟩
              have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
              have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
              exact hFrame' x (by omega)
                (hNotField j hj hnd jd hjd hndD DexOff.vaultBalance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inl hNeD))
                (hNotField j hj hnd jd hjd hndD DexOff.totalInsurance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inl hNeD))
                (hNotField j hj hnd jm hjm hndM MktOff.insurance 8 (by rw [hMSz]; decide) x (by omega) (by omega) (Or.inl hNeM))
                (hNotField j hj hnd jv hjv hndV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz]; decide) x (by omega) (by omega) (Or.inl hNeV))
                (hNotField j hj hnd jlt hjlt hndLT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inl hNeLT))
                (hNotField j hj hnd jlt hjlt hndLT 72 57 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inl hNeLT))
          exact ⟨⟨mA', hM', hMO.trans hMOwn, by rw [hMD]; exact hMSz0, by rw [hMD]; exact hMMag,
            by rw [hMD]; exact hMDex, by rw [hMD]; exact hMSt, by rw [hMD]; exact hMFb,
            by rw [hMD]; exact hMInsPos, by rw [hMD]; exact hMShPos⟩,
            by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMAcc, hMD]; exact Nat.le_refl _⟩
      exact ⟨⟨hDexPost, hUsrPost, hMktPost,
        ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
         by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩, hRewOut⟩,
        hCapLe, hNav, by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hRAcc, hRD]⟩
    · -- SUB-BRANCH A2: LP mode (`donate = 0`) → `receipt` is nonDup + `compiled_op8_depositInsurance_spec_ext` + `op8_donate_frame_or_owner_signer`!
      have hDon0 : (if ixS.len ≥ 10 then sPre.readU8 (ixS.ptr + 9) else 0) = 0 := Classical.not_not.mp hDon
      have ndR : sPre.mem receipt = ABI.nonDupMarker := hNdRecOf0 hDon0
      obtain ⟨jr, hjr, hREq, _, hndRFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRR
      have hndR := hndRFn ndR
      subst hREq
      obtain ⟨dex', mkt', rec', lp', lt', mint', vp', tp', ix', pid', amt, donate, hP8, hLpSig',
        _, hDLen', _, _, hMLen', _, _, _, _, hVpLink', hLTNeVpK, hAmtPos, hRecDon, hTokAcc, hBody⟩ :=
        UserSecurity.compiled_op8_depositInsurance_spec_ext (safeSplLaw df.dexKey df.vaultPdaKey)
          (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
      have hEqP8 : Input.parse8 ACC_MEM_LO sPre = .ok (dex', mkt', rec', lp', lt', mint', vp', tp', ix', pid') sPre := by
        have hC := (ChainOpFrames.cfs_parse8 (R := fun _ => False) ACC_MEM_LO).1 defaultCpiHandler
          { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey }
          { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } _ hP8
        rwa [with_cpi_default hRes.2.2.1] at hC
      rw [hP8_0] at hEqP8; cases hEqP8
      obtain ⟨_, h0', _, _, _, _, _, _, _, _, hRT'⟩ := UserSecurity.parse8_reach hP8_0
      have ndT' : sPre.mem tp0 = ABI.nonDupMarker := by
        have hC0 := hCall; unfold Program.handleDepositInsurance at hC0
        obtain ⟨_, sa, ha, ka⟩ := bind_ok_elim hC0; rw [hP8_0] at ha; cases ha
        obtain ⟨_, s1, h1, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h1; subst s1
        obtain ⟨_, s2, h2, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h2; subst s2
        obtain ⟨_, s3, h3, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h3; subst s3
        obtain ⟨_, s4, h4, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h4; subst s4
        obtain ⟨_, s5, h5, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h5; subst s5
        obtain ⟨_, s6, h6, ka⟩ := bind_ok_elim ka; have ⟨_, _⟩ := perc_requireNonDup_ok h6; subst s6
        obtain ⟨_, s7, h7, _⟩ := bind_ok_elim ka; exact (perc_requireNonDup_ok h7).1
      obtain ⟨jt, hjt, hTEq, _, hndTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRT'
      have hndT := hndTFn ndT'; subst hTEq
      have hRSzOf : donate = 0 → (c.acctOrEmpty (metas[jr]'hjr).key).data.size = InsOff.size.toNat := fun hd0 => by
        have hRL := (hRecDon hd0).2.1; rw [readU64_with_cpi] at hRL
        exact slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr hndR hRL
      have hVBT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjt hndT (sz := 0) (Nat.zero_le _)
      have hVBV0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv hndV (sz := 0) (Nat.zero_le _)
      have hVBLT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjlt hndLT (sz := 0) (Nat.zero_le _)
      have ⟨⟨_, hLTSZ⟩, _⟩ := hTokAcc hVBT0 hVBV0 hVBLT0 fun hd0 =>
        let hRSz := hRSzOf hd0
        ⟨serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjr hndR (sz := InsOff.size) (by rw [hRSz]; decide),
         slot_hdrDisj_any c metas signers ix df.percProgId hB hjt hjr hndT hndR (Nat.le_of_eq hRSz.symm),
         slot_hdrDisj_any c metas signers ix df.percProgId hB hjv hjr hndV hndR (Nat.le_of_eq hRSz.symm),
         slot_hdrDisj_any c metas signers ix df.percProgId hB hjlt hjr hndLT hndR (Nat.le_of_eq hRSz.symm)⟩
      rw [readU64_with_cpi] at hLTSZ
      have hLTSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlt hndLT hLTSZ
      have hDNeLT : jd ≠ jlt := fun h => by subst h; rw [hDSz] at hLTSz; exact absurd hLTSz (by decide)
      have hMNeLT : jm ≠ jlt := fun h => by subst h; rw [hMSz] at hLTSz; exact absurd hLTSz (by decide)
      simp only [user_readPubkey_with_cpi] at hLTNeVpK
      have hLTNeV : jlt ≠ jv := fun h => by subst h; exact hLTNeVpK rfl
      have hVBLT := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjlt hndLT (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hLTSz]; decide)
      obtain ⟨hSpl', hVb', _, hMIns', hFive', _, _, _, _, hDMag', _, hDVp', _, hMeta', _, _, _, _, _, hFrame', hNav8⟩ :=
        hBody hVBD hVBM hVBV hVBLT hVBT0
          (fun hd0 =>
            let hRSz := hRSzOf hd0
            have hRNeD : jr ≠ jd := fun h => by subst h; rw [hRSz] at hDSz; exact absurd hDSz (by decide)
            have hRNeM : jr ≠ jm := fun h => by subst h; rw [hRSz] at hMSz; exact absurd hMSz (by decide)
            have hRNeV : jr ≠ jv := fun h => by subst h; rw [hRSz] at hVSz; exact absurd hVSz (by decide)
            have hRNeLT : jr ≠ jlt := fun h => by subst h; rw [hRSz] at hLTSz; exact absurd hLTSz (by decide)
            ⟨serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjr hndR (sz := InsOff.size) (by rw [hRSz]; decide),
             slot_disj_data_pair c metas signers ix df.percProgId hB hjr hjd hRNeD hndR hndD (Nat.le_of_eq hRSz.symm) (Nat.le_of_eq hDSz.symm),
             slot_disj_data_pair c metas signers ix df.percProgId hB hjr hjm hRNeM hndR hndM (Nat.le_of_eq hRSz.symm) (Nat.le_of_eq hMSz.symm),
             slot_disj_data_pair c metas signers ix df.percProgId hB hjr hjv hRNeV hndR hndV (Nat.le_of_eq hRSz.symm) (Nat.le_of_eq hVSz.symm),
             slot_disj_data_pair c metas signers ix df.percProgId hB hjr hjlt hRNeLT hndR hndLT (Nat.le_of_eq hRSz.symm) (Nat.le_of_eq hLTSz.symm),
             slot_dataDisj_key_any c metas signers ix df.percProgId hB hjr hjt hndR hndT (Nat.le_of_eq hRSz.symm)⟩)
          (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjm hDNeM hndD hndM (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm))
          (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjv hDNeV hndD hndV (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hVSz.symm))
          (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjlt hDNeLT hndD hndLT (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hLTSz.symm))
          (slot_disj_data_pair c metas signers ix df.percProgId hB hjm hjv hMNeV hndM hndV (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hVSz.symm))
          (slot_disj_data_pair c metas signers ix df.percProgId hB hjm hjlt hMNeLT hndM hndLT (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hLTSz.symm))
      unfold UserSecurity.MktMetaEq at hMeta'
      unfold UserSecurity.MktInsOp8Nav at hNav8
      simp only [readU64_with_cpi, readU32_with_cpi, readU16_with_cpi, readU8_with_cpi, user_readPubkey_with_cpi, splBalance_with_cpi, dexFiveSum_with_cpi, mktIns_with_cpi] at hSpl' hVb' hMIns' hFive' hDMag' hDVp' hMeta' hFrame' hNav8
      have hNotField : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
          (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
          (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
          ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
          x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
          (j ≠ k ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) →
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun j hj hnd k hk hndK off len hfit x hx1 hx2 hDisj hin => by
        have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
        have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
        have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
        unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin
        rcases hDisj with hjk | hHdr
        · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hjk hnd hndK; rcases hD with d | d <;> omega
        · by_cases hjk : j = k
          · subst hjk; omega
          · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hjk hnd hndK; rcases hD with d | d <;> omega
      have hHdrAll : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
        have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
        have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
            sPost.mem x = sPre.mem x := fun x hx => by
          have hb := hNB x hx
          have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
          exact hFrame' x (by omega)
            (hNotField j hj hnd jd hjd hndD DexOff.vaultBalance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
            (hNotField j hj hnd jd hjd hndD DexOff.totalInsurance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
            (hNotField j hj hnd jm hjm hndM MktOff.insurance 8 (by rw [hMSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
            (hNotField j hj hnd jm hjm hndM MktOff.totalInsShares 8 (by rw [hMSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
            (hNotField j hj hnd jv hjv hndV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
            (hNotField j hj hnd jlt hjlt hndLT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
            (Or.inr (hNotField j hj hnd jlt hjlt hndLT 72 57 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1)))
            (if hd0 : donate = 0 then Or.inr (by
              have hRSz := hRSzOf hd0
              have h0 := hNotField j hj hnd jr hjr hndR 0 InsOff.size (by rw [hRSz]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1)
              rwa [u64_add_0] at h0) else Or.inl hd0)
        exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
      have hVNonAmt : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) 165 x →
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 64) 8 x →
          sPost.mem x = sPre.mem x := fun x hx hNot64 => by
        have hIv := slotInfo c metas signers ix df.percProgId hB hjv hndV
        have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) (by omega)
        unfold inSpanNat at hx; rw [hPDv] at hx
        have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
        exact hFrame' x (by omega)
          (hNotField jv hjv hndV jd hjd hndD DexOff.vaultBalance 8 (by rw [hDSz]; decide) x (by omega) (by rw [hVSz]; omega) (Or.inl hDNeV.symm))
          (hNotField jv hjv hndV jd hjd hndD DexOff.totalInsurance 8 (by rw [hDSz]; decide) x (by omega) (by rw [hVSz]; omega) (Or.inl hDNeV.symm))
          (hNotField jv hjv hndV jm hjm hndM MktOff.insurance 8 (by rw [hMSz]; decide) x (by omega) (by rw [hVSz]; omega) (Or.inl hMNeV.symm))
          (hNotField jv hjv hndV jm hjm hndM MktOff.totalInsShares 8 (by rw [hMSz]; decide) x (by omega) (by rw [hVSz]; omega) (Or.inl hMNeV.symm))
          hNot64
          (hNotField jv hjv hndV jlt hjlt hndLT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSz]; decide) x (by omega) (by rw [hVSz]; omega) (Or.inl hLTNeV.symm))
          (Or.inr (hNotField jv hjv hndV jlt hjlt hndLT 72 57 (by rw [hLTSz]; decide) x (by omega) (by rw [hVSz]; omega) (Or.inl hLTNeV.symm)))
          (if hd0 : donate = 0 then Or.inr (by
            have hRSz := hRSzOf hd0
            have hVNeR : jv ≠ jr := fun h => by subst h; rw [hRSz] at hVSz; exact absurd hVSz (by decide)
            have h0 := hNotField jv hjv hndV jr hjr hndR 0 InsOff.size (by rw [hRSz]; decide) x (by omega) (by rw [hVSz]; omega) (Or.inl hVNeR)
            rwa [u64_add_0] at h0) else Or.inl hd0)
      have hBalRel : UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) =
          (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ∧
          (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ≤
          UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) := by
        obtain ⟨dexA, vA, _, hDAcc, hVAcc, _, hDSz0, _, _, hVInit, _, _, _, hFive0, hBack0⟩ := hDex0
        have hOrD : c.acctOrEmpty (metas[jd]'hjd).key = dexA := by unfold Chain.acctOrEmpty; rw [hDexEq, hDAcc]
        have hOrV : c.acctOrEmpty (metas[jv]'hjv).key = vA := by unfold Chain.acctOrEmpty; rw [hVpKey, hVAcc]
        have hRdD := fun (off : UInt64) (hf : off.toNat + 8 ≤ DexOff.size.toNat) => by
          have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjd hndD off.toNat (by rw [hOrD, hDSz0]; exact hf)
          rw [hOrD, UInt64.ofNat_toNat] at h; exact h
        have hFivePre : UserSecurity.dexFiveSum sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) =
            (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat := by
          unfold UserSecurity.dexFiveSum
          rw [hRdD DexOff.totalCapital (by decide), hRdD DexOff.totalInsurance (by decide),
              hRdD DexOff.totalResidual (by decide), hRdD DexOff.totalSurplus (by decide),
              hRdD DexOff.totalRewards (by decide), hRdD DexOff.vaultBalance (by decide)]; exact hFive0
        have hBackPre : (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ≤
            UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) := by
          rw [hRdD DexOff.vaultBalance (by decide)]
          have hSplPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjv hndV 64 (by rw [hOrV, hVInit.2.1]; decide)
          rw [hOrV, show UInt64.ofNat 64 = (64 : UInt64) from rfl] at hSplPre
          unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [hSplPre]; exact hBack0
        dsimp only [sPre] at hFivePre hBackPre hFive' hVb' hSpl'
        exact ⟨by rw [hFive', hVb', hFivePre], by rw [hVb', hSpl']; omega⟩
      have hDexPost := commitTx_dex_vault_pair_conserved df c metas signers ix sPost hB hDex0 hjd hjv hndD hndV hDexEq hVpKey
        hWrtD (Or.inl hWrtV) (hHdrAll jd hjd hndD) (hHdrAll jv hjv hndV) hVNonAmt hDMag' hDVp' hBalRel
      -- `rKey` is untouched via `T4InsReceipt.op8_donate_frame_or_owner_signer` on `hSwapCall`!
      obtain ⟨rA, hRAcc, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
      have hRUnch : ∃ rA', (commitTx c metas signers sPost).accts rKey = some rA' ∧ rA'.owner = rA.owner ∧ rA'.data = rA.data := by
        obtain ⟨d3, m3, r3, l3, lt3, mi3, vp3, tp3, ix3, pid3, hP8_3, hLpSig3, _, _, _, _, hDonOrOwn⟩ :=
          T4InsReceipt.op8_donate_frame_or_owner_signer (safeSplLaw df.dexKey df.vaultPdaKey) hSwapCall
        have hEq3 : Input.parse8 ACC_MEM_LO sPre = .ok (d3, m3, r3, l3, lt3, mi3, vp3, tp3, ix3, pid3) sPre := by
          have hC := (ChainOpFrames.cfs_parse8 (R := fun _ => False) ACC_MEM_LO).1 defaultCpiHandler
            { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey }
            { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } _ hP8_3
          rwa [with_cpi_default hRes.2.2.1] at hC
        rw [hP8_0] at hEq3; cases hEq3
        obtain ⟨rA', hR', hRO, hRD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost rKey rA hB hRAcc
          fun j hj hkj hnd => by
            have hOr : c.acctOrEmpty (metas[j]'hj).key = rA := by unfold Chain.acctOrEmpty; rw [hkj, hRAcc]
            have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hRSz0] at hDSz; exact absurd hDSz (by decide)
            have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hRSz0] at hMSz; exact absurd hMSz (by decide)
            have hNeV : j ≠ jv := fun h => by subst h; rw [hOr, hRSz0] at hVSz; exact absurd hVSz (by decide)
            have hNeLT : j ≠ jlt := fun h => by subst h; rw [hOr, hRSz0] at hLTSz; exact absurd hLTSz (by decide)
            have ⟨hO, hL⟩ := hHdrAll j hj hnd
            refine ⟨hO, hL, fun x hx => ?_⟩
            have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
            have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
            rcases hDonOrOwn with ⟨hDonFr, hTokPair⟩ | hOwnEqFn
            · exact hDonFr ⟨hTokPair.1, hTokPair.2, hVBD⟩ hVBM x (by omega)
                (hNotField j hj hnd jd hjd hndD DexOff.vaultBalance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inl hNeD))
                (hNotField j hj hnd jd hjd hndD DexOff.totalInsurance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inl hNeD))
                (hNotField j hj hnd jm hjm hndM MktOff.insurance 8 (by rw [hMSz]; decide) x (by omega) (by omega) (Or.inl hNeM))
                (hNotField j hj hnd jlt hjlt hndLT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inl hNeLT))
                (hNotField j hj hnd jv hjv hndV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz]; decide) x (by omega) (by omega) (Or.inl hNeV))
                (hNotField j hj hnd jlt hjlt hndLT 72 57 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inl hNeLT))
            · have hNeR : j ≠ jr := fun h => by
                subst h
                have hPreRMag := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd InsOff.magic.toNat (by rw [hOr, hRSz0]; decide)
                dsimp only at hPreRMag; rw [hOr] at hPreRMag
                have hZ : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat InsOff.magic.toNat =
                    AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) := by
                  rw [show UInt64.ofNat InsOff.magic.toNat = (0 : UInt64) from rfl]; exact u64_add_0 _
                rw [hZ] at hPreRMag
                have hOwnEq := hOwnEqFn (hPreRMag.trans hRMag)
                simp only [user_readPubkey_with_cpi] at hOwnEq
                have hIl := slotInfo c metas signers ix df.percProgId hB hjl hndL
                have hInSig : (metas[jl]'hjl).key ∈ signers := hIl.2.2.2.2.2.2.2.1.mp hLpSig3
                have hPreROwn := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hj hnd InsOff.owner.toNat (by rw [hOr, hRSz0]; decide)
                rw [hOr, show UInt64.ofNat InsOff.owner.toNat = InsOff.owner from rfl] at hPreROwn
                have hEqU : (metas[jl]'hjl).key = u := by rw [← hIl.2.2.2.1, readPubkey_eq_of_user hOwnEq, hPreROwn]; exact hROwner
                exact hNotSig (hEqU ▸ hInSig)
              exact hFrame' x (by omega)
                (hNotField j hj hnd jd hjd hndD DexOff.vaultBalance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inl hNeD))
                (hNotField j hj hnd jd hjd hndD DexOff.totalInsurance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inl hNeD))
                (hNotField j hj hnd jm hjm hndM MktOff.insurance 8 (by rw [hMSz]; decide) x (by omega) (by omega) (Or.inl hNeM))
                (hNotField j hj hnd jm hjm hndM MktOff.totalInsShares 8 (by rw [hMSz]; decide) x (by omega) (by omega) (Or.inl hNeM))
                (hNotField j hj hnd jv hjv hndV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz]; decide) x (by omega) (by omega) (Or.inl hNeV))
                (hNotField j hj hnd jlt hjlt hndLT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inl hNeLT))
                (Or.inr (hNotField j hj hnd jlt hjlt hndLT 72 57 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inl hNeLT)))
                (if hd0 : donate = 0 then Or.inr (by
                  have hRSz := hRSzOf hd0
                  have h0 := hNotField j hj hnd jr hjr hndR 0 InsOff.size (by rw [hRSz]; decide) x (by omega) (by omega) (Or.inl hNeR)
                  rwa [u64_add_0] at h0) else Or.inl hd0)
        exact ⟨rA', hR', hRO, hRD⟩
      obtain ⟨rA', hR', hRO, hRD⟩ := hRUnch
      -- `mKey`: either `jm = mKey` (`MktInsOp8Nav`!) or `jm ≠ mKey` (untouched!)
      have ⟨hMktPost, hNav⟩ : ChainMktInsOk df mKey (commitTx c metas signers sPost) ∧
          chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤
            chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
        by_cases hHitM : (metas[jm]'hjm).key = mKey
        · obtain ⟨mA, hMAcc, _, hMSz0, _, _, _, _, _, hMShPos⟩ := hMkt0
          have hOrM : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hHitM, hMAcc]
          have hPreSh := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.totalInsShares.toNat (by rw [hOrM, hMSz0]; decide)
          rw [hOrM, show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl] at hPreSh
          have hShPosPre : 0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares)).toNat := by
            rw [hPreSh]; exact hMShPos
          have ⟨hShLe, hNavM⟩ := hNav8.2 hShPosPre
          dsimp only [sPre] at hPreSh hShPosPre hShLe hNavM hNav8
          exact commitTx_mkt_ins_of_nav df c metas signers ix sPost mKey hB hInv0.2.2.1 hjm hHitM hndM
            (hHdrAll jm hjm hndM) hMeta' hNav8.1 hNavM (fun _ => by omega)
        · obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩ := hMkt0
          obtain ⟨mA', hM', hMO, hMD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc
            fun j hj hkj hnd => by
              have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
              have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide)
              have hNeM : j ≠ jm := fun h => by subst h; exact hHitM hkj
              have hNeV : j ≠ jv := fun h => by subst h; rw [hOr, hMSz0] at hVSz; exact absurd hVSz (by decide)
              have hNeLT : j ≠ jlt := fun h => by subst h; rw [hOr, hMSz0] at hLTSz; exact absurd hLTSz (by decide)
              have ⟨hO, hL⟩ := hHdrAll j hj hnd
              refine ⟨hO, hL, fun x hx => ?_⟩
              have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
              have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
              exact hFrame' x (by omega)
                (hNotField j hj hnd jd hjd hndD DexOff.vaultBalance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inl hNeD))
                (hNotField j hj hnd jd hjd hndD DexOff.totalInsurance 8 (by rw [hDSz]; decide) x (by omega) (by omega) (Or.inl hNeD))
                (hNotField j hj hnd jm hjm hndM MktOff.insurance 8 (by rw [hMSz]; decide) x (by omega) (by omega) (Or.inl hNeM))
                (hNotField j hj hnd jm hjm hndM MktOff.totalInsShares 8 (by rw [hMSz]; decide) x (by omega) (by omega) (Or.inl hNeM))
                (hNotField j hj hnd jv hjv hndV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz]; decide) x (by omega) (by omega) (Or.inl hNeV))
                (hNotField j hj hnd jlt hjlt hndLT UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inl hNeLT))
                (Or.inr (hNotField j hj hnd jlt hjlt hndLT 72 57 (by rw [hLTSz]; decide) x (by omega) (by omega) (Or.inl hNeLT)))
                (if hd0 : donate = 0 then Or.inr (by
                  have hRSz := hRSzOf hd0
                  have hNeR : j ≠ jr := fun h => by subst h; rw [hOr, hMSz0] at hRSz; exact absurd hRSz (by decide)
                  have h0 := hNotField j hj hnd jr hjr hndR 0 InsOff.size (by rw [hRSz]; decide) x (by omega) (by omega) (Or.inl hNeR)
                  rwa [u64_add_0] at h0) else Or.inl hd0)
          exact ⟨⟨mA', hM', hMO.trans hMOwn, by rw [hMD]; exact hMSz0, by rw [hMD]; exact hMMag,
            by rw [hMD]; exact hMDex, by rw [hMD]; exact hMSt, by rw [hMD]; exact hMFb,
            by rw [hMD]; exact hMInsPos, by rw [hMD]; exact hMShPos⟩,
            by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMAcc, hMD]; exact Nat.le_refl _⟩
      exact ⟨⟨hDexPost, hUsrPost, hMktPost,
        ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
         by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩, hRewOut⟩,
        hCapLe, hNav, by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hRAcc, hRD]⟩
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`)
    obtain ⟨dexA, vA, hVpEq, hDAcc, hVAcc, hDOwn, hDSz0, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat, hFive, hBacked⟩ := hDex0
    obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩ := hMkt0
    obtain ⟨rA, hRAcc, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
    have hLTNeV : (metas[jlt]'hjlt).key ≠ df.vaultTokKey := fun hEq => by
      have hOrV : c.acctOrEmpty (metas[jlt]'hjlt).key = vA := by unfold Chain.acctOrEmpty; rw [hEq, hVAcc]
      have hIlt := slotInfo c metas signers ix df.percProgId hB hjlt hndLT
      have hLenNe : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt + ABI.accDataLenOffset) ≠ InsOff.size := by
        rw [hIlt.2.2.2.2.2.2.1, hOrV, hVInit.2.1]; decide
      exact foreign_vault_not_user_src df tcb c metas signers ix hSign hB hInv0.1 hjlt hjl hndLT hndL hLSig (hLTAuth hLenNe) hEq
    have hMktNeM : (metas[jm]'hjm).key ≠ mKey := fun hEq => by
      have hOrM : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hEq, hMAcc]
      have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
      have h16 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjm hndM MktOff.dex.toNat (by rw [hOrM, hMSz0]; decide)
      rw [hOrM, show UInt64.ofNat MktOff.dex.toNat = MktOff.dex from rfl] at h16
      exact hDexEq (hId.2.2.2.1.symm.trans (hMktDex.symm.trans (h16.trans hMDex)))
    obtain ⟨dexA', hD', hDO, hDD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost df.dexKey dexA hB hDAcc
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = dexA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hNeD : j ≠ jd := fun h => by subst h; exact hDexEq hkj
        have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hDSz0] at hMSz; exact absurd hMSz (by decide)
        have hNeLT : j ≠ jlt := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hDOwn)).symm.trans hLTOwnPre)
        have hNeV : j ≠ jv := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hDOwn)).symm.trans hVpOwnPre)
        have ⟨hO, hL⟩ := hHdrUnch_notTok j hj hnd hNeLT hNeV
        refine ⟨hO, hL, fun x hx => ?_⟩
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
        exact hFrame5 x hb.1
          (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
          (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by omega)).1
              intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt hNeLT hnd hndLT x (by omega) (by omega)).2.2.1
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNeV hnd hndV x (by omega) (by omega)).2.2.1
          fun jr hjr hndR _ hRSz _ => by
            have hNeR : j ≠ jr := fun h => by subst h; rw [hOr, hDSz0] at hRSz; exact absurd hRSz (by decide)
            have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR x (by omega) (by omega)).1; rw [hRSz] at h'; exact h'
    obtain ⟨mA', hM', hMO, hMD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide)
        have hNeM : j ≠ jm := fun h => by subst h; exact hMktNeM hkj
        have hNeLT : j ≠ jlt := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hMOwn)).symm.trans hLTOwnPre)
        have hNeV : j ≠ jv := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hMOwn)).symm.trans hVpOwnPre)
        have ⟨hO, hL⟩ := hHdrUnch_notTok j hj hnd hNeLT hNeV
        refine ⟨hO, hL, fun x hx => ?_⟩
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
        exact hFrame5 x hb.1
          (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
          (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by omega)).1
              intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt hNeLT hnd hndLT x (by omega) (by omega)).2.2.1
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNeV hnd hndV x (by omega) (by omega)).2.2.1
          fun jr hjr hndR _ hRSz _ => by
            have hNeR : j ≠ jr := fun h => by subst h; rw [hOr, hMSz0] at hRSz; exact absurd hRSz (by decide)
            have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR x (by omega) (by omega)).1; rw [hRSz] at h'; exact h'
    obtain ⟨rA', hR', hRO, hRD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost rKey rA hB hRAcc
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = rA := by unfold Chain.acctOrEmpty; rw [hkj, hRAcc]
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hRSz0] at hDSz; exact absurd hDSz (by decide)
        have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hRSz0] at hMSz; exact absurd hMSz (by decide)
        have hNeLT : j ≠ jlt := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hROwn)).symm.trans hLTOwnPre)
        have hNeV : j ≠ jv := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hROwn)).symm.trans hVpOwnPre)
        have ⟨hO, hL⟩ := hHdrUnch_notTok j hj hnd hNeLT hNeV
        refine ⟨hO, hL, fun x hx => ?_⟩
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
        exact hFrame5 x hb.1
          (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
          (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by omega)).1
              intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt hNeLT hnd hndLT x (by omega) (by omega)).2.2.1
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNeV hnd hndV x (by omega) (by omega)).2.2.1
          fun jr hjr hndR hREq hRSz hRPre => by
            have hNeR : j ≠ jr := fun h => by
              subst h; rw [← hREq] at hRPre
              rcases hRPre with hMag0 | hRM
              · have hPreMag := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 0 (by rw [hOr, hRSz0]; decide)
                dsimp only at hPreMag; rw [hOr] at hPreMag
                have hZ : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat 0 =
                    AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) := by
                  rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl]; exact u64_add_0 _
                rw [hZ] at hPreMag
                exact absurd (hRMag.symm.trans (hPreMag.symm.trans hMag0)) (by decide)
              · have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM
                have hPreRM := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hj hnd InsOff.market.toNat (by rw [hOr, hRSz0]; decide)
                rw [hOr, show UInt64.ofNat InsOff.market.toNat = InsOff.market from rfl] at hPreRM
                exact hMktNeM (hIm.2.2.2.1.symm.trans (hRM.symm.trans (hPreRM.trans hRMkt)))
            have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR x (by omega) (by omega)).1; rw [hRSz] at h'; exact h'
    have hVaultPost : ∃ vA', (commitTx c metas signers sPost).accts df.vaultTokKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = vA.splDelegateOpt ∧
        vA'.splIsNative = vA.splIsNative ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat := by
      apply commitTx_spl_credit_preserves c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVAcc hVInit
      intro j hj hkj hnd
      have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
      have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
      have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hVInit.2.1] at hMSz; exact absurd hMSz (by decide)
      have hNeLT : j ≠ jlt := fun h => by subst h; exact hLTNeV hkj
      by_cases hEqV : j = jv
      · subst hEqV
        have hNat0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 109) = 0 := by
          have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide)
          rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at h; exact h.trans hVNat
        have hVpNeD : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd := fun h => by
          have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
          have h2 := (slotInfo c metas signers ix df.percProgId hB hjd hndD).2.2.2.1
          rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjd hNeD hnd hndD h1.symm
        have hVpNeM : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm := fun h => by
          have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
          have h2 := (slotInfo c metas signers ix df.percProgId hB hjm hndM).2.2.2.1
          rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjm hNeM hnd hndM h1.symm
        exact hVpCredit hNat0 hVpNeD hVpNeM fun hRLen hEq => by
          rw [← hEq] at hRLen
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
          rw [hI.2.2.2.2.2.2.1, hOr, hVInit.2.1] at hRLen; exact absurd hRLen (by decide)
      · have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hVInit.2.1] at hI
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 64 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; rfl
        have hAll253 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = sPre.mem x := fun x hx => by
          unfold inSpanNat at hx
          exact hFrame5 x (by omega)
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hDSz] at h'; exact h')
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1
                intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt hNeLT hnd hndLT x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hEqV hnd hndV x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
            fun jr hjr hndR _ hRSz _ => by
              have hNeR : j ≠ jr := fun h => by subst h; rw [hOr, hVInit.2.1] at hRSz; exact absurd hRSz (by decide)
              have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hRSz] at h'; exact h'
        refine ⟨by unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => hAll253 x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)]; exact Nat.le_refl _, fun x hx _ => hAll253 x hx⟩
    obtain ⟨vA', hV', hVInit', hVOwn', hVDel', hVNat', hVAmtLe⟩ := hVaultPost
    exact ⟨⟨⟨dexA', vA', hVpEq, hD', hV', hDO.trans hDOwn, by rw [hDD]; exact hDSz0, by rw [hDD]; exact hDMag,
        by rw [hDD]; exact hDVp, hVInit', hVOwn'.trans hVOwn, hVDel'.trans hVDel, hVNat'.trans hVNat,
        by rw [hDD]; exact hFive, by rw [hDD]; exact Nat.le_trans hBacked hVAmtLe⟩,
      hUsrPost,
      ⟨mA', hM', hMO.trans hMOwn, by rw [hMD]; exact hMSz0, by rw [hMD]; exact hMMag,
       by rw [hMD]; exact hMDex, by rw [hMD]; exact hMSt, by rw [hMD]; exact hMFb,
       by rw [hMD]; exact hMInsPos, by rw [hMD]; exact hMShPos⟩,
      ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
       by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩, hRewOut⟩,
      hCapLe,
      by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMAcc, hMD]; exact Nat.le_refl _,
      by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hRAcc, hRD]⟩

/-! ===========================================================================
    SECTION 2: OP 9 (`WithdrawInsurance`)
    =========================================================================== -/

/-- **Op 9 (`WithdrawInsurance`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op9_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hPosShares : 0 < chainMktTotalInsShares (commitTx c metas signers sPost) mKey)
    (hCall : Program.handleWithdrawInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, mkt, receipt, destTok, vaultPda, ixS, progPtr, h0,
    hRD, hRM, hRR, hRDT, hRV, ndD, ndM, ndR, ndDT, ndV,
    hDLen, hMLen, hMMagPre, hRLen, hMktDex, hRecMkt, hVpLink, hSwap, hNoCpiOrCpi⟩ :=
    op9_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jr, hjr, hREq, _, hndRFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRR
  obtain ⟨jdt, hjdt, hDTEq, _, hndDTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDT
  obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndR := hndRFn ndR
  have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
  subst hDEq; subst hMEq; subst hREq; subst hDTEq; subst hVEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hRSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr hndR hRLen
  have hInv0 := hInv
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  -- Unified frame helper covering BOTH `payout = 0` and `payout > 0`!
  have hFrame5 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x →
      (LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
       LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt)) = splTokenProgId →
       ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) 253 x ∧
       ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt) 253 x) →
      sPost.mem x = sPre.mem x := fun x hLo h1 h2 h3 h4 => by
    rcases hNoCpiOrCpi with hNo | ⟨hVpO, hDTO, _, _, _, hCpiFr, _⟩
    · exact hNo x hLo h1 h2 h3
    · have ⟨hNV, hNDT⟩ := h4 hVpO hDTO
      exact hCpiFr x hLo h1 h2 h3 hNV hNDT
  -- `ChainDexMktRewBpsLe` holds UNIVERSALLY for BOTH Branch A and Branch B!
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      have hNonTok : ∀ (hVpO : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId)
          (hDTO : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt)) = splTokenProgId)
          (hVpPost : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId)
          (hDTPost : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt)) = splTokenProgId),
          j ≠ jv ∧ j ≠ jdt := fun _ _ hVpP hDTP =>
        ⟨fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hVpP hOwn,
         fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hDTP hOwn⟩
      have hHdrJ : (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := by
        have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
        have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
            sPost.mem x = sPre.mem x := fun x hx => by
          have hb := hNB x hx
          rcases hNoCpiOrCpi with hNo | ⟨hVpO, hDTO, hVpP, hDTP, _, hCpiFr, _⟩
          · exact hNo x hb.1
              (if h : j = jd then by subst h; rw [← hDSz]; exact hb.2.2.2.1 else by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
              (if h : j = jm then by subst h; intro hin; exact hb.2.2.2.1 (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega) else by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h hnd hndM x (by omega) (by omega)).1; intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
              (if h : j = jr then by subst h; rw [← hRSz]; exact hb.2.2.2.1 else by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr h hnd hndR x (by omega) (by omega)).1; rw [hRSz] at h'; exact h')
          · have ⟨hNV, hNDT⟩ := hNonTok hVpO hDTO hVpP hDTP
            exact hCpiFr x hb.1
              (if h : j = jd then by subst h; rw [← hDSz]; exact hb.2.2.2.1 else by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
              (if h : j = jm then by subst h; intro hin; exact hb.2.2.2.1 (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega) else by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h hnd hndM x (by omega) (by omega)).1; intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
              (if h : j = jr then by subst h; rw [← hRSz]; exact hb.2.2.2.1 else by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr h hnd hndR x (by omega) (by omega)).1; rw [hRSz] at h'; exact h')
              (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNV hnd hndV x (by omega) (by omega)).2.2.1
              (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt hNDT hnd hndDT x (by omega) (by omega)).2.2.1
        exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
      have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
      have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size := by
        rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hHdrJ.2 x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hI.2.2.2.2.2.2.1]
      have hJSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := by
        unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [ChainCommit.readByteArray_size, hLenEq] at hSz
        have hTN : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size).toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := Nat.mod_eq_of_lt (by omega)
        rw [hTN] at hSz; exact hSz
      have hNeD : j ≠ jd := fun h => by subst h; rw [hDSz] at hJSz; exact absurd hJSz (by decide)
      have hNeR : j ≠ jr := fun h => by subst h; rw [hRSz] at hJSz; exact absurd hJSz (by decide)
      have hOwnPreEq : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := by
        have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accOwnerOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 := u64_add_toNat_noWrap (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)
        unfold readChainAcctFromSlot at hOwn; dsimp only at hOwn
        have hEq := readPubkey_eq_of_mem_agree (s1 := sPost) (s2 := sPre) (p := AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
          (by rw [ownerPtr_toNat (by omega)]; omega) (by rw [ownerPtr_toNat (by omega)]; omega) fun x _ hx => hHdrJ.1 x (by unfold AccountView.ownerPtr at hx; exact hx)
        exact hEq.symm.trans hOwn
      by_cases hM : j = jm
      · subst hM
        have hPDm := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have hRewEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) =
            sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) := by
          have h352 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 352 := by
            rw [u64_add_toNat_noWrap (by rw [hPDm]; have : MktOff.rewardBps.toNat = 352 := rfl; have : MktOff.size.toNat = 416 := rfl; omega), hPDm]; rfl
          exact readU64_eq_of_memEqRange (by rw [h352]; have : MktOff.size.toNat = 416 := rfl; omega) fun x hx => by
            unfold inSpan at hx; rw [h352] at hx; have : (8 : UInt64).toNat = 8 := rfl
            have hInJ : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
              unfold inSpanNat; rw [hPDm, hJSz]; have : MktOff.size.toNat = 416 := rfl; omega
            have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hInJ
            exact hFrame5 x hb.1
              (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
              (fun hin => by unfold inSpanNat at hin; rw [hPDm] at hin; omega)
              (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR x (by omega) (by omega)).1; rw [hRSz] at h'; exact h')
              fun hVpO hDTO =>
                ⟨(slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => by subst h; exact df.percProgNeSpl (hOwnPreEq.symm.trans hVpO)) hnd hndV x (by omega) (by omega)).2.2.1,
                 (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt (fun h => by subst h; exact df.percProgNeSpl (hOwnPreEq.symm.trans hDTO)) hnd hndDT x (by omega) (by omega)).2.2.1⟩
        exact mkt_slot_rewBps_preserved df c metas signers ix sPost hB hRew0 hj hkj hnd hWrt hJSz hHdrJ.1 hHdrJ.2 hMMagPre hRewEq hOwn
      · have hD : ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
            sPost.mem x = sPre.mem x := fun x hx => by
          have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx
          exact hFrame5 x hb.1
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hM hnd hndM x (by omega) (by omega)).1
                intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR x (by omega) (by omega)).1; rw [hRSz] at h'; exact h')
            fun hVpO hDTO =>
              ⟨(slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => by subst h; exact df.percProgNeSpl (hOwnPreEq.symm.trans hVpO)) hnd hndV x (by omega) (by omega)).2.2.1,
               (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt (fun h => by subst h; exact df.percProgNeSpl (hOwnPreEq.symm.trans hDTO)) hnd hndDT x (by omega) (by omega)).2.2.1⟩
        exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd
          ⟨hHdrJ.1, hHdrJ.2, fun x hx => hD x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  -- Helper: any `df.percProgId`-owned account distinct from `jd, jm, jr` (by key or size) is untouched!
  have hPercUnch : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.owner = df.percProgId →
      (∀ j (hj : j < metas.length), (metas[j]'hj).key = k → j ≠ jd ∧ j ≠ jm ∧ j ≠ jr) →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNe3 => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have ⟨hNeD, hNeM, hNeR⟩ := hNe3 j hj hkj
        have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
        have hOwnPre : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId :=
          hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)
        have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
            sPost.mem x = sPre.mem x := fun x hx => by
          have hb := hNB x hx
          exact hFrame5 x hb.1
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by omega)).1
                intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR x (by omega) (by omega)).1; rw [hRSz] at h'; exact h')
            fun hVpO hDTO =>
              ⟨(slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hVpO)) hnd hndV x (by omega) (by omega)).2.2.1,
               (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt (fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hDTO)) hnd hndDT x (by omega) (by omega)).2.2.1⟩
        refine ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx), fun x hx => ?_⟩
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
        exact hFrame5 x hb.1
          (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at h'; exact h')
          (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by omega)).1
              intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
          (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR x (by omega) (by omega)).1; rw [hRSz] at h'; exact h')
          fun hVpO hDTO =>
            ⟨(slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hVpO)) hnd hndV x (by omega) (by omega)).2.2.1,
             (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt (fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hDTO)) hnd hndDT x (by omega) (by omega)).2.2.1⟩
    exact ⟨a', hA', hO, hD⟩
  -- `pKey` is ALWAYS untouched (`976 ≠ 208, 416, 88`)!
  obtain ⟨pA, hPAcc, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMCtx, hPLegs⟩ := hUsr0
  obtain ⟨pA', hP', hPO, hPD⟩ := hPercUnch pKey pA hPAcc hPOwn fun j hj hkj =>
    have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPAcc]
    ⟨fun h => by subst h; rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide),
     fun h => by subst h; rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide),
     fun h => by subst h; rw [hOr, hPSz0] at hRSz; exact absurd hRSz (by decide)⟩
  have hUsrPost : ChainIdleUserOk df u pKey (commitTx c metas signers sPost) :=
    ⟨pA', hP', hPO.trans hPOwn, by rw [hPD]; exact hPSz0, by rw [hPD]; exact hPMag,
     by rw [hPD]; exact hPDex, by rw [hPD]; exact hPOwner, by rw [hPD]; exact hPMCtx,
     fun idx hlt => by rw [hPD]; exact hPLegs idx hlt⟩
  have hCapLe : chainPflCapital c pKey ≤ chainPflCapital (commitTx c metas signers sPost) pKey := by
    unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPAcc, hPD]; exact Nat.le_refl _
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey` → swap to `safeSplCpiHandler`, apply `compiled_op9_withdrawInsurance_spec_ext`!
    obtain ⟨hVpKey, hVSz, hVpNat0, hVpOwn32, hVpDel72⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
    have hSwapCall := hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72
    obtain ⟨dex', mkt', rec', lp', dt', mint', vp', tp', ix', pid', payout, hP8, hLpSig',
      _, hDLen', _, _, hMLen', _, _, hRLen', _, _, _, hVpLink', hDTNeVpK, hLpOwn', hTokAcc, hBody⟩ :=
      UserSecurity.compiled_op9_withdrawInsurance_spec_ext (safeSplLaw df.dexKey df.vaultPdaKey)
        (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
    have hEqP8 : Input.parseStrict8 ACC_MEM_LO PErr.aliasedAccounts sPre = .ok (dex', mkt', rec', lp', dt', mint', vp', tp', ix', pid') sPre := by
      have hC := (ChainOpFrames.cfs_parseStrict8 (R := fun _ => False) ACC_MEM_LO PErr.aliasedAccounts).1 defaultCpiHandler
        { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey }
        { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } _ hP8
      rwa [with_cpi_default hRes.2.2.1] at hC
    obtain ⟨d2, m2, r2, l2, dt2, mi2, vp2, tp2, ix2, pid2, hP8b, hDWrtM⟩ := op9_dex_writable hCall
    rw [hEqP8] at hP8b; cases hP8b
    obtain ⟨n', h0', hRD', hRM', hRR', hRL', hRDT', _, hRV', hRT'⟩ := UserSecurity.parseStrict8_reach hEqP8
    have ⟨ndD', ndM', ndR', ndL', ndDT', _, ndV', ndT'⟩ :
        sPre.mem dex' = ABI.nonDupMarker ∧ sPre.mem mkt' = ABI.nonDupMarker ∧
        sPre.mem rec' = ABI.nonDupMarker ∧ sPre.mem lp' = ABI.nonDupMarker ∧
        sPre.mem dt' = ABI.nonDupMarker ∧ sPre.mem mint' = ABI.nonDupMarker ∧
        sPre.mem vp' = ABI.nonDupMarker ∧ sPre.mem tp' = ABI.nonDupMarker := by
      unfold Input.parseStrict8 at hEqP8
      obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, sa, _, ka⟩ := bind_ok_elim hEqP8
      obtain ⟨_, sb, hb, kb⟩ := bind_ok_elim ka; rw [AccountView.requireNonDup_ok_iff] at hb; rcases hb with ⟨d0, rfl⟩
      obtain ⟨_, sc, hc, kc⟩ := bind_ok_elim kb; rw [AccountView.requireNonDup_ok_iff] at hc; rcases hc with ⟨d1, rfl⟩
      obtain ⟨_, sd, hd, kd⟩ := bind_ok_elim kc; rw [AccountView.requireNonDup_ok_iff] at hd; rcases hd with ⟨d2, rfl⟩
      obtain ⟨_, se, he, ke⟩ := bind_ok_elim kd; rw [AccountView.requireNonDup_ok_iff] at he; rcases he with ⟨d3, rfl⟩
      obtain ⟨_, sf, hf, kf⟩ := bind_ok_elim ke; rw [AccountView.requireNonDup_ok_iff] at hf; rcases hf with ⟨d4, rfl⟩
      obtain ⟨_, sg, hg, kg⟩ := bind_ok_elim kf; rw [AccountView.requireNonDup_ok_iff] at hg; rcases hg with ⟨d5, rfl⟩
      obtain ⟨_, sh, hh, kh⟩ := bind_ok_elim kg; rw [AccountView.requireNonDup_ok_iff] at hh; rcases hh with ⟨d6, rfl⟩
      obtain ⟨_, si, hi, ki⟩ := bind_ok_elim kh; rw [AccountView.requireNonDup_ok_iff] at hi; rcases hi with ⟨d7, rfl⟩
      cases ki; exact ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩
    obtain ⟨jd', hjd', hDEq', _, hndDFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRD'
    obtain ⟨jm', hjm', hMEq', _, hndMFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRM'
    obtain ⟨jr', hjr', hREq', _, hndRFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRR'
    obtain ⟨jl', hjl', hLEq', _, hndLFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRL'
    obtain ⟨jdt', hjdt', hDTEq', _, hndDTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRDT'
    obtain ⟨jv', hjv', hVEq', _, hndVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRV'
    obtain ⟨jt', hjt', hTEq', _, hndTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRT'
    have hndD' := hndDFn' ndD'; have hndM' := hndMFn' ndM'; have hndR' := hndRFn' ndR'; have hndL' := hndLFn' ndL'
    have hndDT' := hndDTFn' ndDT'; have hndV' := hndVFn' ndV'; have hndT' := hndTFn' ndT'
    subst hDEq'; subst hMEq'; subst hREq'; subst hLEq'; subst hDTEq'; subst hVEq'; subst hTEq'
    rw [readU64_with_cpi] at hDLen' hMLen' hRLen'
    simp only [user_readPubkey_with_cpi] at hVpLink' hDTNeVpK hLpOwn'
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'
    have hMSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm' hndM' hMLen'
    have hRSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr' hndR' hRLen'
    have hEq0 := h0.symm.trans h0'; injection hEq0 with hTup
    have hDexPtrEq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd :=
      (congrArg (fun t => t.2.1) hTup).symm
    have hDexEq' : (metas[jd']'hjd').key = df.dexKey := by
      have hId' := slotInfo c metas signers ix df.percProgId hB hjd' hndD'
      rw [← hId'.2.2.2.1, hDexPtrEq, hId.2.2.2.1]; exact hDexEq
    have hVpL := readPubkey_eq_of_user hVpLink'
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpL
    have hDNeM : jd' ≠ jm' := fun h => by subst h; rw [hDSz'] at hMSz'; exact absurd hMSz' (by decide)
    have hDNeR : jd' ≠ jr' := fun h => by subst h; rw [hDSz'] at hRSz'; exact absurd hRSz' (by decide)
    have hMNeR : jm' ≠ jr' := fun h => by subst h; rw [hMSz'] at hRSz'; exact absurd hRSz' (by decide)
    have hDNeV : jd' ≠ jv' := fun h => by subst h; rw [hDSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hMNeV : jm' ≠ jv' := fun h => by subst h; rw [hMSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hRNeV : jr' ≠ jv' := fun h => by subst h; rw [hRSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hDTNeV : jdt' ≠ jv' := fun h => by subst h; exact hDTNeVpK rfl
    have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide)
    have hVBM := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm' hndM' (sz := MktOff.size) (by rw [hMSz']; decide)
    have hVBR := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjr' hndR' (sz := InsOff.size) (by rw [hRSz']; decide)
    have hVBT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjt' hndT' (sz := 0) (Nat.zero_le _)
    have hVBV0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := 0) (Nat.zero_le _)
    have hVBDT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := 0) (Nat.zero_le _)
    have hDTSzOf : payout > 0 → (c.acctOrEmpty (metas[jdt']'hjdt').key).data.size = 165 := fun hPos => by
      have ⟨_, ⟨_, hDTSZ⟩⟩ := hTokAcc hPos hVBD hVBM hVBR hVBT0 hVBV0 hVBDT0
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjr' hndT' hndR' (Nat.le_of_eq hRSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjd' hndV' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjm' hndV' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjr' hndV' hndR' (Nat.le_of_eq hRSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjd' hndDT' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjm' hndDT' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjr' hndDT' hndR' (Nat.le_of_eq hRSz'.symm))
      rw [readU64_with_cpi] at hDTSZ
      exact slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjdt' hndDT' hDTSZ
    obtain ⟨hSplIf, hPayLeVb, _, _, hVb', _, _, hFive', _, _, _, _, hDMag', _, hDVp', _, hMeta', _, _, _, _, _, hFrame', hNav9⟩ :=
      hBody hVBD hVBM hVBR hVBT0
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjm' hDNeM hndD' hndM' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hMSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjr' hDNeR hndD' hndR' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hRSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjm' hjr' hMNeR hndM' hndR' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hRSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjr' hndT' hndR' (Nat.le_of_eq hRSz'.symm))
        fun hPos =>
          let hDTSz' := hDTSzOf hPos
          have hDNeDT : jd' ≠ jdt' := fun h => by subst h; rw [hDSz'] at hDTSz'; exact absurd hDTSz' (by decide)
          have hMNeDT : jm' ≠ jdt' := fun h => by subst h; rw [hMSz'] at hDTSz'; exact absurd hDTSz' (by decide)
          have hRNeDT : jr' ≠ jdt' := fun h => by subst h; rw [hRSz'] at hDTSz'; exact absurd hDTSz' (by decide)
          ⟨serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide),
           serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hDTSz']; decide),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjdt' hDNeDT hndD' hndDT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hDTSz'.symm),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjm' hjv' hMNeV hndM' hndV' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hVSz'.symm),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjm' hjdt' hMNeDT hndM' hndDT' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hDTSz'.symm),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjr' hjv' hRNeV hndR' hndV' (Nat.le_of_eq hRSz'.symm) (Nat.le_of_eq hVSz'.symm),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjr' hjdt' hRNeDT hndR' hndDT' (Nat.le_of_eq hRSz'.symm) (Nat.le_of_eq hDTSz'.symm)⟩
    unfold UserSecurity.MktMetaEq at hMeta'
    unfold UserSecurity.MktInsOp9Nav at hNav9
    simp only [readU64_with_cpi, readU32_with_cpi, readU16_with_cpi, readU8_with_cpi, user_readPubkey_with_cpi, splBalance_with_cpi, dexFiveSum_with_cpi, mktIns_with_cpi] at hSplIf hPayLeVb hVb' hFive' hDMag' hDVp' hMeta' hFrame' hNav9
    have hNotField : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
        (k : Nat) (hk : k < metas.length) (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
        (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
        ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
        (j ≠ k ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := fun j hj hnd k hk hndK off len hfit x hx1 hx2 hDisj hin => by
      have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
      have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
      have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
      unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin
      rcases hDisj with hjk | hHdr
      · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hjk hnd hndK; rcases hD with d | d <;> omega
      · by_cases hjk : j = k
        · subst hjk; omega
        · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hk hjk hnd hndK; rcases hD with d | d <;> omega
    have hHdrAll : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
        (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
        (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
      have hNB := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1
      have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
          sPost.mem x = sPre.mem x := fun x hx => by
        have hb := hNB x hx
        have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
        exact hFrame' x (by omega)
          (hNotField j hj hnd jd' hjd' hndD' DexOff.vaultBalance 8 (by rw [hDSz']; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
          (hNotField j hj hnd jd' hjd' hndD' DexOff.totalInsurance 8 (by rw [hDSz']; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
          (hNotField j hj hnd jm' hjm' hndM' MktOff.insurance 8 (by rw [hMSz']; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
          (hNotField j hj hnd jm' hjm' hndM' MktOff.totalInsShares 8 (by rw [hMSz']; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
          (hNotField j hj hnd jr' hjr' hndR' InsOff.shares 8 (by rw [hRSz']; decide) x (by omega) (by omega) (Or.inr hb.2.2.1))
          (if hp0 : payout = 0 then Or.inl hp0 else
            have hPos : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hp0 (UInt64.toNat_inj.mp h))
            Or.inr ⟨hNotField j hj hnd jv' hjv' hndV' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide) x (by omega) (by omega) (Or.inr hb.2.2.1),
                    hNotField j hj hnd jdt' hjdt' hndDT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSzOf hPos]; decide) x (by omega) (by omega) (Or.inr hb.2.2.1)⟩)
      exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
    have hVNonAmt : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) 165 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64) 8 x →
        sPost.mem x = sPre.mem x := fun x hx hNot64 => by
      have hIv := slotInfo c metas signers ix df.percProgId hB hjv' hndV'
      have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') (by omega)
      unfold inSpanNat at hx; rw [hPDv] at hx
      have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      exact hFrame' x (by omega)
        (hNotField jv' hjv' hndV' jd' hjd' hndD' DexOff.vaultBalance 8 (by rw [hDSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hDNeV.symm))
        (hNotField jv' hjv' hndV' jd' hjd' hndD' DexOff.totalInsurance 8 (by rw [hDSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hDNeV.symm))
        (hNotField jv' hjv' hndV' jm' hjm' hndM' MktOff.insurance 8 (by rw [hMSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hMNeV.symm))
        (hNotField jv' hjv' hndV' jm' hjm' hndM' MktOff.totalInsShares 8 (by rw [hMSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hMNeV.symm))
        (hNotField jv' hjv' hndV' jr' hjr' hndR' InsOff.shares 8 (by rw [hRSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hRNeV.symm))
        (if hp0 : payout = 0 then Or.inl hp0 else
          have hPos : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hp0 (UInt64.toNat_inj.mp h))
          Or.inr ⟨hNot64, hNotField jv' hjv' hndV' jdt' hjdt' hndDT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSzOf hPos]; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hDTNeV.symm)⟩)
    have hWrtD : metaIsWritable metas df.dexKey := by
      rw [← hDexEq']; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjd' hndD' hDWrtM
    have hBalRel : UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd')) =
        (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat ∧
        (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat ≤
        UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') := by
      obtain ⟨dexA, vA, _, hDAcc, hVAcc, _, hDSz0, _, _, hVInit, _, _, _, hFive0, hBack0⟩ := hDex0
      have hOrD : c.acctOrEmpty (metas[jd']'hjd').key = dexA := by unfold Chain.acctOrEmpty; rw [hDexEq', hDAcc]
      have hOrV : c.acctOrEmpty (metas[jv']'hjv').key = vA := by unfold Chain.acctOrEmpty; rw [hVpKey', hVAcc]
      have hRdD := fun (off : UInt64) (hf : off.toNat + 8 ≤ DexOff.size.toNat) => by
        have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjd' hndD' off.toNat (by rw [hOrD, hDSz0]; exact hf)
        rw [hOrD, UInt64.ofNat_toNat] at h; exact h
      have hFivePre : UserSecurity.dexFiveSum sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd')) =
          (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat := by
        unfold UserSecurity.dexFiveSum
        rw [hRdD DexOff.totalCapital (by decide), hRdD DexOff.totalInsurance (by decide),
            hRdD DexOff.totalResidual (by decide), hRdD DexOff.totalSurplus (by decide),
            hRdD DexOff.totalRewards (by decide), hRdD DexOff.vaultBalance (by decide)]; exact hFive0
      have hBackPre : (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd') + DexOff.vaultBalance)).toNat ≤
          UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') := by
        rw [hRdD DexOff.vaultBalance (by decide)]
        have hSplPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjv' hndV' 64 (by rw [hOrV, hVInit.2.1]; decide)
        rw [hOrV, show UInt64.ofNat 64 = (64 : UInt64) from rfl] at hSplPre
        unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [hSplPre]; exact hBack0
      dsimp only [sPre] at hFivePre hBackPre
      refine ⟨by rw [hFive', hVb', hFivePre], ?_⟩
      by_cases hp0 : payout = 0
      · have hP0 : payout.toNat = 0 := by rw [hp0]; rfl
        have hSplEq : UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') =
            UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') := by
          have hIv := slotInfo c metas signers ix df.percProgId hB hjv' hndV'
          have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') (by omega)
          have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv').toNat + 88 + 64 := by
            rw [u64_add_toNat_noWrap (by rw [hPDv]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPDv]; rfl
          unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF
          rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => by
            unfold inSpan at hx; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl
            have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
            exact hFrame' x (by omega)
              (hNotField jv' hjv' hndV' jd' hjd' hndD' DexOff.vaultBalance 8 (by rw [hDSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hDNeV.symm))
              (hNotField jv' hjv' hndV' jd' hjd' hndD' DexOff.totalInsurance 8 (by rw [hDSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hDNeV.symm))
              (hNotField jv' hjv' hndV' jm' hjm' hndM' MktOff.insurance 8 (by rw [hMSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hMNeV.symm))
              (hNotField jv' hjv' hndV' jm' hjm' hndM' MktOff.totalInsShares 8 (by rw [hMSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hMNeV.symm))
              (hNotField jv' hjv' hndV' jr' hjr' hndR' InsOff.shares 8 (by rw [hRSz']; decide) x (by omega) (by rw [hVSz']; omega) (Or.inl hRNeV.symm))
              (Or.inl hp0)]
        rw [hVb', hP0, Nat.sub_zero, hSplEq]; exact hBackPre
      · have hPos : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hp0 (UInt64.toNat_inj.mp h))
        have ⟨_, hSpl', _⟩ := hSplIf hPos
        rw [hVb', hSpl']; omega
    have hDexPost := commitTx_dex_vault_pair_conserved df c metas signers ix sPost hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpKey'
      hWrtD (Or.inr (by rw [hVb']; omega)) (hHdrAll jd' hjd' hndD') (hHdrAll jv' hjv' hndV') hVNonAmt hDMag' hDVp' hBalRel
    -- `rKey ≠ receipt'` because `lp'` signed with `lp'.key = receipt'.owner` and `u ∉ signers`!
    obtain ⟨rA, hRAcc, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
    have hRecNeR : (metas[jr']'hjr').key ≠ rKey := fun hEq => by
      have hOrR : c.acctOrEmpty (metas[jr']'hjr').key = rA := by unfold Chain.acctOrEmpty; rw [hEq, hRAcc]
      have hIl := slotInfo c metas signers ix df.percProgId hB hjl' hndL'
      have hInSig : (metas[jl']'hjl').key ∈ signers := hIl.2.2.2.2.2.2.2.1.mp hLpSig'
      have hPreROwn := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjr' hndR' InsOff.owner.toNat (by rw [hOrR, hRSz0]; decide)
      rw [hOrR, show UInt64.ofNat InsOff.owner.toNat = InsOff.owner from rfl] at hPreROwn
      have hEqU : (metas[jl']'hjl').key = u := by rw [← hIl.2.2.2.1, readPubkey_eq_of_user hLpOwn', hPreROwn]; exact hROwner
      exact hNotSig (hEqU ▸ hInSig)
    obtain ⟨rA', hR', hRO, hRD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost rKey rA hB hRAcc
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = rA := by unfold Chain.acctOrEmpty; rw [hkj, hRAcc]
        have hNeD : j ≠ jd' := fun h => by subst h; rw [hOr, hRSz0] at hDSz'; exact absurd hDSz' (by decide)
        have hNeM : j ≠ jm' := fun h => by subst h; rw [hOr, hRSz0] at hMSz'; exact absurd hMSz' (by decide)
        have hNeR : j ≠ jr' := fun h => by subst h; exact hRecNeR hkj
        have hNeV : j ≠ jv' := fun h => by subst h; rw [hOr, hRSz0] at hVSz'; exact absurd hVSz' (by decide)
        have ⟨hO, hL⟩ := hHdrAll j hj hnd
        refine ⟨hO, hL, fun x hx => ?_⟩
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
        have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
        exact hFrame' x (by omega)
          (hNotField j hj hnd jd' hjd' hndD' DexOff.vaultBalance 8 (by rw [hDSz']; decide) x (by omega) (by omega) (Or.inl hNeD))
          (hNotField j hj hnd jd' hjd' hndD' DexOff.totalInsurance 8 (by rw [hDSz']; decide) x (by omega) (by omega) (Or.inl hNeD))
          (hNotField j hj hnd jm' hjm' hndM' MktOff.insurance 8 (by rw [hMSz']; decide) x (by omega) (by omega) (Or.inl hNeM))
          (hNotField j hj hnd jm' hjm' hndM' MktOff.totalInsShares 8 (by rw [hMSz']; decide) x (by omega) (by omega) (Or.inl hNeM))
          (hNotField j hj hnd jr' hjr' hndR' InsOff.shares 8 (by rw [hRSz']; decide) x (by omega) (by omega) (Or.inl hNeR))
          (if hp0 : payout = 0 then Or.inl hp0 else
            have hPos : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hp0 (UInt64.toNat_inj.mp h))
            have hDTSz' := hDTSzOf hPos
            have hNeDT : j ≠ jdt' := fun h => by subst h; rw [hOr, hRSz0] at hDTSz'; exact absurd hDTSz' (by decide)
            Or.inr ⟨hNotField j hj hnd jv' hjv' hndV' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide) x (by omega) (by omega) (Or.inl hNeV),
                    hNotField j hj hnd jdt' hjdt' hndDT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide) x (by omega) (by omega) (Or.inl hNeDT)⟩)
    -- `mKey`: either `jm' = mKey` (`MktInsOp9Nav` + `hPosShares`!) or `jm' ≠ mKey` (untouched!)
    have ⟨hMktPost, hNav⟩ : ChainMktInsOk df mKey (commitTx c metas signers sPost) ∧
        chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤
          chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
      by_cases hHitM : (metas[jm']'hjm').key = mKey
      · obtain ⟨mA, hMAcc, _, hMSz0, _, _, _, _, _, _⟩ := hMkt0
        exact commitTx_mkt_ins_of_nav df c metas signers ix sPost mKey hB hInv0.2.2.1 hjm' hHitM hndM'
          (hHdrAll jm' hjm' hndM') hMeta' hNav9.1 hNav9.2 fun hWrtM => by
            obtain ⟨mA', hM', _, _, _, _, _, hMU64, _⟩ :=
              commitTx_writable_slot_read c metas signers ix df.percProgId sPost mKey mA hB hMAcc jm' hjm' hHitM hndM' hWrtM
                (hHdrAll jm' hjm' hndM').1 (hHdrAll jm' hjm' hndM').2
            unfold chainMktTotalInsShares Chain.acctOrEmpty at hPosShares
            rw [hM', hMU64 MktOff.totalInsShares.toNat (by rw [hMSz0]; decide),
                show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl] at hPosShares
            exact hPosShares
      · obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩ := hMkt0
        obtain ⟨mA', hM', hMO, hMD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc
          fun j hj hkj hnd => by
            have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
            have hNeD : j ≠ jd' := fun h => by subst h; rw [hOr, hMSz0] at hDSz'; exact absurd hDSz' (by decide)
            have hNeM : j ≠ jm' := fun h => by subst h; exact hHitM hkj
            have hNeR : j ≠ jr' := fun h => by subst h; rw [hOr, hMSz0] at hRSz'; exact absurd hRSz' (by decide)
            have hNeV : j ≠ jv' := fun h => by subst h; rw [hOr, hMSz0] at hVSz'; exact absurd hVSz' (by decide)
            have ⟨hO, hL⟩ := hHdrAll j hj hnd
            refine ⟨hO, hL, fun x hx => ?_⟩
            have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
            have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
            exact hFrame' x (by omega)
              (hNotField j hj hnd jd' hjd' hndD' DexOff.vaultBalance 8 (by rw [hDSz']; decide) x (by omega) (by omega) (Or.inl hNeD))
              (hNotField j hj hnd jd' hjd' hndD' DexOff.totalInsurance 8 (by rw [hDSz']; decide) x (by omega) (by omega) (Or.inl hNeD))
              (hNotField j hj hnd jm' hjm' hndM' MktOff.insurance 8 (by rw [hMSz']; decide) x (by omega) (by omega) (Or.inl hNeM))
              (hNotField j hj hnd jm' hjm' hndM' MktOff.totalInsShares 8 (by rw [hMSz']; decide) x (by omega) (by omega) (Or.inl hNeM))
              (hNotField j hj hnd jr' hjr' hndR' InsOff.shares 8 (by rw [hRSz']; decide) x (by omega) (by omega) (Or.inl hNeR))
              (if hp0 : payout = 0 then Or.inl hp0 else
                have hPos : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hp0 (UInt64.toNat_inj.mp h))
                have hDTSz' := hDTSzOf hPos
                have hNeDT : j ≠ jdt' := fun h => by subst h; rw [hOr, hMSz0] at hDTSz'; exact absurd hDTSz' (by decide)
                Or.inr ⟨hNotField j hj hnd jv' hjv' hndV' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide) x (by omega) (by omega) (Or.inl hNeV),
                        hNotField j hj hnd jdt' hjdt' hndDT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide) x (by omega) (by omega) (Or.inl hNeDT)⟩)
        exact ⟨⟨mA', hM', hMO.trans hMOwn, by rw [hMD]; exact hMSz0, by rw [hMD]; exact hMMag,
          by rw [hMD]; exact hMDex, by rw [hMD]; exact hMSt, by rw [hMD]; exact hMFb,
          by rw [hMD]; exact hMInsPos, by rw [hMD]; exact hMShPos⟩,
          by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMAcc, hMD]; exact Nat.le_refl _⟩
    exact ⟨⟨hDexPost, hUsrPost, hMktPost,
      ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
       by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩, hRewOut⟩,
      hCapLe, hNav, by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hRAcc, hRD]⟩
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`)
    obtain ⟨dexA, vA, hVpEq, hDAcc, hVAcc, hDOwn, hDSz0, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat, hFive, hBacked⟩ := hDex0
    obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩ := hMkt0
    obtain ⟨rA, hRAcc, hROwn, hRSz0, hRMag, hROwner, hRMkt⟩ := hRec0
    have hMktNeM : (metas[jm]'hjm).key ≠ mKey := fun hEq => by
      have hOrM : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hEq, hMAcc]
      have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
      have h16 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjm hndM MktOff.dex.toNat (by rw [hOrM, hMSz0]; decide)
      rw [hOrM, show UInt64.ofNat MktOff.dex.toNat = MktOff.dex from rfl] at h16
      exact hDexEq (hId.2.2.2.1.symm.trans (hMktDex.symm.trans (h16.trans hMDex)))
    have hRecNeR : (metas[jr]'hjr).key ≠ rKey := fun hEq => by
      have hOrR : c.acctOrEmpty (metas[jr]'hjr).key = rA := by unfold Chain.acctOrEmpty; rw [hEq, hRAcc]
      have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM
      have hRM := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjr hndR InsOff.market.toNat (by rw [hOrR, hRSz0]; decide)
      rw [hOrR, show UInt64.ofNat InsOff.market.toNat = InsOff.market from rfl] at hRM
      exact hMktNeM (hIm.2.2.2.1.symm.trans (hRecMkt.symm.trans (hRM.trans hRMkt)))
    obtain ⟨dexA', hD', hDO, hDD⟩ := hPercUnch df.dexKey dexA hDAcc hDOwn fun j hj hkj =>
      have hOr : c.acctOrEmpty (metas[j]'hj).key = dexA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
      ⟨fun h => by subst h; exact hDexEq hkj,
       fun h => by subst h; rw [hOr, hDSz0] at hMSz; exact absurd hMSz (by decide),
       fun h => by subst h; rw [hOr, hDSz0] at hRSz; exact absurd hRSz (by decide)⟩
    obtain ⟨mA', hM', hMO, hMD⟩ := hPercUnch mKey mA hMAcc hMOwn fun j hj hkj =>
      have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
      ⟨fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide),
       fun h => by subst h; exact hMktNeM hkj,
       fun h => by subst h; rw [hOr, hMSz0] at hRSz; exact absurd hRSz (by decide)⟩
    obtain ⟨rA', hR', hRO, hRD⟩ := hPercUnch rKey rA hRAcc hROwn fun j hj hkj =>
      have hOr : c.acctOrEmpty (metas[j]'hj).key = rA := by unfold Chain.acctOrEmpty; rw [hkj, hRAcc]
      ⟨fun h => by subst h; rw [hOr, hRSz0] at hDSz; exact absurd hDSz (by decide),
       fun h => by subst h; rw [hOr, hRSz0] at hMSz; exact absurd hMSz (by decide),
       fun h => by subst h; exact hRecNeR hkj⟩
    have hVaultPost : ∃ vA', (commitTx c metas signers sPost).accts df.vaultTokKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = vA.splDelegateOpt ∧
        vA'.splIsNative = vA.splIsNative ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat := by
      apply commitTx_spl_credit_preserves c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVAcc hVInit
      intro j hj hkj hnd
      have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
      have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
      have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hVInit.2.1] at hMSz; exact absurd hMSz (by decide)
      have hNeR : j ≠ jr := fun h => by subst h; rw [hOr, hVInit.2.1] at hRSz; exact absurd hRSz (by decide)
      rcases hNoCpiOrCpi with hNo | ⟨_, _, _, _, hTcb, hCpiFr, hDTCredit⟩
      · have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hVInit.2.1] at hI
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 64 := by
          rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; rfl
        have hAll253 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = sPre.mem x := fun x hx => by
          unfold inSpanNat at hx
          exact hNo x (by omega)
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hDSz] at h'; exact h')
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1
                intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
            (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hRSz] at h'; exact h')
        refine ⟨by unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => hAll253 x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)]; exact Nat.le_refl _, fun x hx _ => hAll253 x hx⟩
      · have hVpNeV : (metas[jv]'hjv).key ≠ df.vaultTokKey :=
          foreign_vault_not_pda_src df tcb c metas signers ix hSign hB hInv0.1 hjd hjv hndD hndV hDexEq
            (hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb)
        have hNeV : j ≠ jv := fun h => by subst h; exact hVpNeV hkj
        by_cases hEqDT : j = jdt
        · subst hEqDT
          have hNat0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 109) = 0 := by
            have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide)
            rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at h; exact h.trans hVNat
          have hDTNeD : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd := fun h => by
            have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
            have h2 := (slotInfo c metas signers ix df.percProgId hB hjd hndD).2.2.2.1
            rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjd hNeD hnd hndD h1.symm
          have hDTNeM : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm := fun h => by
            have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
            have h2 := (slotInfo c metas signers ix df.percProgId hB hjm hndM).2.2.2.1
            rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjm hNeM hnd hndM h1.symm
          have hDTNeR : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr := fun h => by
            have h1 := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.1
            have h2 := (slotInfo c metas signers ix df.percProgId hB hjr hndR).2.2.2.1
            rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hj hjr hNeR hnd hndR h1.symm
          exact hDTCredit hNat0 hDTNeD hDTNeM hDTNeR
        · have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hVInit.2.1] at hI
          have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
          have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 64 := by
            rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; rfl
          have hAll253 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = sPre.mem x := fun x hx => by
            unfold inSpanNat at hx
            exact hCpiFr x (by omega)
              (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hDSz] at h'; exact h')
              (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1
                  intro hin; exact h' (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega))
              (by have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR x (by omega) (by rw [hOr, hVInit.2.1]; omega)).1; rw [hRSz] at h'; exact h')
              (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNeV hnd hndV x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
              (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt hEqDT hnd hndDT x (by omega) (by rw [hOr, hVInit.2.1]; omega)).2.2.1
          refine ⟨by unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => hAll253 x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)]; exact Nat.le_refl _, fun x hx _ => hAll253 x hx⟩
    obtain ⟨vA', hV', hVInit', hVOwn', hVDel', hVNat', hVAmtLe⟩ := hVaultPost
    exact ⟨⟨⟨dexA', vA', hVpEq, hD', hV', hDO.trans hDOwn, by rw [hDD]; exact hDSz0, by rw [hDD]; exact hDMag,
        by rw [hDD]; exact hDVp, hVInit', hVOwn'.trans hVOwn, hVDel'.trans hVDel, hVNat'.trans hVNat,
        by rw [hDD]; exact hFive, by rw [hDD]; exact Nat.le_trans hBacked hVAmtLe⟩,
      hUsrPost,
      ⟨mA', hM', hMO.trans hMOwn, by rw [hMD]; exact hMSz0, by rw [hMD]; exact hMMag,
       by rw [hMD]; exact hMDex, by rw [hMD]; exact hMSt, by rw [hMD]; exact hMFb,
       by rw [hMD]; exact hMInsPos, by rw [hMD]; exact hMShPos⟩,
      ⟨rA', hR', hRO.trans hROwn, by rw [hRD]; exact hRSz0, by rw [hRD]; exact hRMag,
       by rw [hRD]; exact hROwner, by rw [hRD]; exact hRMkt⟩, hRewOut⟩,
      hCapLe,
      by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMAcc, hMD]; exact Nat.le_refl _,
      by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hRAcc, hRD]⟩


end Percolator.Verify.ChainTargetSpl2
