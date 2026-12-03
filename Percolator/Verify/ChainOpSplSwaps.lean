/-
  Percolator.Verify.ChainOpSplSwaps
  CPI-Handler Swap & General `defaultCpiHandler` Frame Specs for SPL-Transferring Opcodes
  (`Op 6 DepositCollateral`, `Op 7 WithdrawCollateral`, `Op 20 SweepSurplus`, `Op 21 ClaimReward`),
  plus shared pointer, `nonAlias`, and SPL-transfer helpers imported by `ChainOpInsSwaps`, `ChainOp12Swap`, etc.
  Strictly pure kernel Lean 4: 0 `sorry`, 0 `bv_decide`, 0 `maxHeartbeats` bumps, 0 warnings.
-/
import Percolator.Verify.ChainOpFrames

namespace Percolator.Verify.ChainOpSplSwaps

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify Percolator Percolator.Program Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainDispatch Percolator.Verify.ChainSplCpi
open Percolator.Verify.ChainSplLaws Percolator.Verify.ChainOpSwap Percolator.Verify.ChainOpFrames

/-! ### Section 1: Public Pointer, `nonAlias`, Parse, & Utility Lemmas -/

theorem keyPtr_toNat {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) : (AccountView.keyPtr a).toNat = a.toNat + 8 := by
  unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)]; rfl
theorem ownerPtr_toNat {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) : (AccountView.ownerPtr a).toNat = a.toNat + 40 := by
  unfold AccountView.ownerPtr; rw [u64_add_toNat_noWrap (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)]; rfl
theorem dataPtr_toNat {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) : (AccountView.dataPtr a).toNat = a.toNat + 88 := by
  unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl

theorem not_inSpanNat_data_of_ne_acc {s : SvmState} {input : Ptr} {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b)
    (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker) (hne : a ≠ b)
    {sz : UInt64} (hLen : s.readU64 (b + ABI.accDataLenOffset) = sz) (x : UInt64) (hx : inSpanNat a 253 x) :
    ¬ inSpanNat (AccountView.dataPtr b) sz.toNat x := by
  have ⟨_, hAHi⟩ := (hWf n acc0 ix progId hP0).1 a ha nda; have ⟨_, hBHi⟩ := (hWf n acc0 ix progId hP0).1 b hb ndb
  have hDisj := ((hWf n acc0 ix progId hP0).2 a b ha hb nda ndb hne).2; have hBD := dataPtr_toNat (a := b) (by omega)
  rw [hLen] at hDisj hBHi; intro hin; unfold inSpanNat at hx hin; rw [hBD] at hin; rcases hDisj with h1 | h2 <;> omega

theorem readPubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 32 ≤ 2 ^ 64)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat p 32 x → s1.mem x = s2.mem x) :
    LeanSVM.Verify.readPubkey s1 p = LeanSVM.Verify.readPubkey s2 p :=
  readPubkey_eq_of_memEqRange hHi fun x hx => by
    have hxN : inSpanNat p 32 x := by unfold inSpan at hx; unfold inSpanNat; have : (32 : UInt64).toNat = 32 := rfl; omega
    exact hMem x (by unfold inSpanNat at hxN; omega) hxN

theorem readU32_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 4 ≤ 2 ^ 64)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat p 4 x → s1.mem x = s2.mem x) : s1.readU32 p = s2.readU32 p :=
  readU32_eq_of_memEqRange hHi fun x hx => by
    have hxN : inSpanNat p 4 x := by unfold inSpan at hx; unfold inSpanNat; have : (4 : UInt64).toNat = 4 := rfl; omega
    exact hMem x (by unfold inSpanNat at hxN; omega) hxN

theorem splBalance_eq_of_mem_agree {s1 s2 : SvmState} {a : AccountView}
    (hLo : ACC_MEM_LO.toNat ≤ a.toNat) (hHi : a.toNat + 253 ≤ 2 ^ 64)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat a 253 x → s1.mem x = s2.mem x) :
    UserSecurity.splBalance s1 a = UserSecurity.splBalance s2 a := by
  unfold UserSecurity.splBalance; have hD := dataPtr_toNat (a := a) (by omega)
  have h64 : (AccountView.dataPtr a + UserSecurity.SPL_TOKEN_AMOUNT_OFF).toNat = a.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by rw [hD]; have : UserSecurity.SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega), hD]; rfl
  exact congrArg UInt64.toNat (readU64_eq_of_memEqRange (by rw [h64]; omega) fun x hx => by
    have hxA : inSpanNat a 253 x := by unfold inSpan at hx; unfold inSpanNat; have h8 : (8 : UInt64).toNat = 8 := rfl; rw [h64, h8] at hx; omega
    exact hMem x (by unfold inSpanNat at hxA; omega) hxA)

theorem nonAlias_of_wf {s : SvmState} {input : Ptr} {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b)
    (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker) (hne : a ≠ b) :
    LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) ≠ LeanSVM.Verify.readPubkey s (AccountView.keyPtr b) ∧
    ((AccountView.dataPtr a).toNat + 129 ≤ (AccountView.dataPtr b).toNat + 64 ∨ (AccountView.dataPtr b).toNat + 72 ≤ (AccountView.dataPtr a).toNat + 64) := by
  have ⟨_, hAHi⟩ := (hWf n acc0 ix progId hP0).1 a ha nda; have ⟨_, hBHi⟩ := (hWf n acc0 ix progId hP0).1 b hb ndb
  have ⟨hK, hDisj⟩ := (hWf n acc0 ix progId hP0).2 a b ha hb nda ndb hne
  have hAD := dataPtr_toNat (a := a) (by omega); have hBD := dataPtr_toNat (a := b) (by omega)
  exact ⟨hK, by rw [hAD, hBD]; exact hDisj.elim (fun h1 => Or.inl (by omega)) (fun h2 => Or.inr (by omega))⟩

theorem nonAlias_of_wf_mem {s sM : SvmState} {input : Ptr} {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b)
    (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker) (hne : a ≠ b)
    (hKa : LeanSVM.Verify.readPubkey sM (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a))
    (hKb : LeanSVM.Verify.readPubkey sM (AccountView.keyPtr b) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr b)) :
    LeanSVM.Verify.readPubkey sM (AccountView.keyPtr a) ≠ LeanSVM.Verify.readPubkey sM (AccountView.keyPtr b) ∧
    ((AccountView.dataPtr a).toNat + 129 ≤ (AccountView.dataPtr b).toNat + 64 ∨ (AccountView.dataPtr b).toNat + 72 ≤ (AccountView.dataPtr a).toNat + 64) := by
  have ⟨hK, hSp⟩ := nonAlias_of_wf hWf hP0 ha hb nda ndb hne; rw [hKa, hKb]; exact ⟨hK, hSp⟩

theorem findOrAllocLegSlot_lt_max {pflData mktKey mid : Ptr} {s s' : SvmState} {slot : UInt64}
    (h : Program.findOrAllocLegSlot pflData mktKey mid s = .ok slot s') : slot.toNat < MAX_LEGS.toNat := by
  unfold Program.findOrAllocLegSlot at h; obtain ⟨existing, _, _, k1⟩ := bind_ok_elim h
  by_cases hlt : existing < MAX_LEGS
  · simp only [hlt, ↓reduceIte] at k1; obtain ⟨_, _, _, k2⟩ := bind_ok_elim k1; cases k2; exact UInt64.lt_iff_toNat_lt.mp hlt
  · simp only [hlt, ↓reduceIte] at k1
    obtain ⟨_, _, _, k1⟩ := bind_ok_elim k1; obtain ⟨empty, _, _, k1⟩ := bind_ok_elim k1; obtain ⟨_, _, h4, k1⟩ := bind_ok_elim k1
    have hEmpLt : empty.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (UserSecurity.require_ok_elim h4).1)
    repeat (obtain ⟨_, _, _, k1⟩ := bind_ok_elim k1)
    cases k1; exact hEmpLt

theorem perc_requireNonDup_ok {a : AccountView} {s s' : SvmState}
    (h : Program.requireNonDup a s = .ok () s') : s.mem a = ABI.nonDupMarker ∧ s' = s := by
  unfold Program.requireNonDup rawLoadU8 SolanaM.require at h
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.fail, SvmState.readU8] at h
  by_cases hb : (s.mem a == ABI.nonDupMarker) = true
  · simp only [hb, ↓reduceIte] at h; cases h; exact ⟨beq_iff_eq.mp hb, rfl⟩
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem requireKeyEq_ok {a b err : Ptr} {s s' : SvmState}
    (h : Program.requireKeyEq a b err s = .ok () s') : s' = s ∧ LeanSVM.Verify.readPubkey s a = LeanSVM.Verify.readPubkey s b := by
  have ⟨hs', hUs⟩ := UserSecurity.requireKeyEq_ok_pure h; subst hs'
  exact ⟨rfl, toUsPubkey_inj (by rw [← usReadPubkey_eq, ← usReadPubkey_eq]; exact hUs)⟩

theorem requireKeyNe_ok {a b err : Ptr} {s s' : SvmState}
    (h : Program.requireKeyNe a b err s = .ok () s') : s' = s ∧ LeanSVM.Verify.readPubkey s a ≠ LeanSVM.Verify.readPubkey s b := by
  have ⟨hs', hUs⟩ := UserSecurity.requireKeyNe_ok_pure h; subst hs'
  exact ⟨rfl, fun hEq => hUs (by rw [usReadPubkey_eq, usReadPubkey_eq, hEq])⟩

theorem checkDexVaultAndMint_ok {dData : Ptr} {mint vaultPda tokProg : AccountView} {s s' : SvmState}
    (h : Program.checkDexVaultAndMint dData mint vaultPda tokProg s = .ok () s') :
    s' = s ∧ LeanSVM.Verify.readPubkey s (AccountView.keyPtr mint) = LeanSVM.Verify.readPubkey s (dData + DexOff.quoteMint) ∧
    LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (dData + DexOff.vaultPda) ∧
    LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId := by
  unfold Program.checkDexVaultAndMint at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.rawLoadU8_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.require_ok_elim h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, _⟩ := UserSecurity.rawLoadU8_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, _⟩ := UserSecurity.require_ok_elim h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, _⟩ := UserSecurity.rawLoadU8_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, _⟩ := UserSecurity.require_ok_elim h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hTokUs⟩ := UserSecurity.percCheckTokenProg_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hM⟩ := requireKeyEq_ok h8; subst s8; have ⟨_, hV⟩ := requireKeyEq_ok k8; subst s'
  exact ⟨rfl, hM, hV, toUsPubkey_inj (by rw [← usReadPubkey_eq, ← usSplTokenProgId_eq]; exact hTokUs)⟩

theorem bind_ok_intro {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {a : α} {b : β} {s1 s2 s3 : SvmState}
    (hm : m s1 = .ok a s2) (hk : k a s2 = .ok b s3) : (m >>= k) s1 = .ok b s3 := by
  change SolanaM.bind m k s1 = .ok b s3; unfold SolanaM.bind; rw [hm]; exact hk

theorem cfs_subU64At_exact {base off amt : UInt64} (hNW : base.toNat + off.toNat + 8 ≤ 2 ^ 64) :
    CpiFreeSpec (inSpanNat (base + off) 8) 0 (Program.subU64At base off amt) := by
  unfold Program.subU64At
  exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedSub64 _ _ _) fun nv =>
    cfs_rawStoreU64 (base + off) nv (by rw [u64_add_toNat_noWrap (by omega)]; omega) (fun _ _ h => h)

theorem defaultCpi_tokenTransferCheckedSigned_hdr_preserved
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokHi : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcHi : src.toNat + 253 ≤ 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 ≤ 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstHi : dst.toNat + 253 ≤ 2 ^ 64)
    (hPdaLo : ACC_MEM_LO.toNat ≤ pda.toNat) (hPdaHi : pda.toNat + 88 ≤ 2 ^ 64)
    (hTokProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId)
    (hCall : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x → ¬ inSpan (src + 72) 8 x → ¬ inSpan (dst + 72) 8 x → s'.mem x = s.mem x := by
  obtain ⟨sMid, _, hMidCpi, _, _, _, hInvoke, _, hDec⟩ := tokenTransferCheckedSigned_decode tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s s' hCall
  have hSub : (s.stackSp - 448).toNat = s.stackSp.toNat - 448 := u64_sub_toNat_noWrap (by have : (448 : UInt64).toNat = 448 := rfl; omega)
  have hSM : STACK_MEM_HI.toNat + 552 ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨_, _, hSignLen1, hMemAcc, hProgKey, _, _, _, hDLen, hOp12, _, _, _, _, _, _, _, _, _, _, _, hInfosFn⟩ := hDec (by omega)
  rw [hSignLen1] at hInvoke; obtain ⟨_, _, _, propMem, hPropCall, _, _, _, _, hMem'⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hInvoke
  rw [hMidCpi, hCpi] at hPropCall
  let inv := decodeCpiInvocation sMid.mem (s.stackSp - 448) (s.stackSp - 448 + 104) 4 (s.stackSp - 104 + 88) 1 sMid.callerProgramId sMid.txDataAllocated
  have hKTok : (AccountView.keyPtr tokProg).toNat = tokProg.toNat + 8 := by unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)]; rfl
  have hDSrc := dataPtr_toNat (a := src) (by omega); have hDDst := dataPtr_toNat (a := dst) (by omega)
  have hTokInv : isSplTokenV1Inv sMid.mem inv := isSplTokenV1Inv_of_readPubkey sMid inv <| by
    rw [hProgKey, readPubkey_eq_of_mem_agree (s1 := sMid) (s2 := s) (by rw [hKTok]; exact Nat.le_trans hTokLo (Nat.le_add_right _ _))
      (by rw [hKTok, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (show 8 + 32 ≤ 88 by decide) tokProg.toNat) hTokHi) (fun x hxLo _ => hMemAcc x hxLo)]; exact hTokProg
  have h64 : (64 : UInt64).toNat = 64 := rfl; have h72 : (72 : UInt64).toNat = 72 := rfl
  have hGen := defaultCpiHandler_splTransferChecked_general_frame sMid.mem propMem inv _ _ _ _ [] hTokInv (by rw [hDLen]; decide) hOp12
    (hInfosFn hSrcLo (by omega) hMintLo hMintHi hDstLo (by omega) hPdaLo hPdaHi) hPropCall
    (by dsimp only; rw [u64_add_toNat_noWrap (by rw [hDSrc]; omega)]; omega) (by dsimp only; rw [u64_add_toNat_noWrap (by rw [hDDst]; omega)]; omega)
    (by dsimp only; change (src + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by omega)]; omega)
    (by dsimp only; change (dst + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by omega)]; omega)
  intro x hxLo h1 h2 h3 h4; rw [hMem' x, hGen.2.2 x h1 h2 h3 h4]; split <;> exact hMemAcc x hxLo

theorem legPtrAt_in_pfl_op12 {pflData idx : Ptr}
    (hNW : pflData.toNat + PflOff.size.toNat < 2 ^ 64) (hIdx : idx.toNat < MAX_LEGS.toNat) :
    (Program.legPtrAt pflData idx).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 ∧
    (∀ x, inSpanNat (Program.legPtrAt pflData idx) PflOff.legStride.toNat x → inSpanNat pflData PflOff.size.toNat x) := by
  have hM : MAX_LEGS.toNat = 8 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl
  have hS : PflOff.legStride.toNat = 104 := rfl; have hSz : PflOff.size.toNat = 976 := rfl
  have hMul : (idx * PflOff.legStride).toNat = idx.toNat * 104 := by rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
  have h1 : (pflData + PflOff.headerSize).toNat = pflData.toNat + 144 := u64_add_toNat_noWrap (by omega)
  have h2 : (Program.legPtrAt pflData idx).toNat = pflData.toNat + 144 + idx.toNat * 104 := by unfold Program.legPtrAt; rw [u64_add_toNat_noWrap (by rw [h1, hMul]; omega), h1, hMul]
  refine ⟨by rw [hS, h2]; omega, fun x hx => ?_⟩; unfold inSpanNat at hx ⊢; rw [hS, h2] at hx; rw [hSz]; exact ⟨by omega, by omega⟩

/-! ### Section 2: CPS Peeling, `TxSlotsWellFormed` & Shared Signed-Transfer Combinators -/

private abbrev Sw {β : Type} (m : SolanaM β) (s s' : SvmState) (b : β) (P : UserSecurity.CpiHandler → Prop) :=
  ∀ h2, m { s with cpiHandler := h2 } = .ok b { s' with cpiHandler := h2 } → P h2
private abbrev P1 {α : Type} (m : SolanaM α) (Q : SvmState → α → Prop) :=
  ∀ {β : Type} {b : β} {s s' : SvmState} {P : UserSecurity.CpiHandler → Prop} {k : α → SolanaM β},
    Sw (m >>= k) s s' b P → (m >>= k) s = .ok b s' → ∃ a, Q s a ∧ k a s = .ok b s' ∧ Sw (k a) s s' b P

section Peel
variable {α β : Type} {b : β} {s s' : SvmState} {P : UserSecurity.CpiHandler → Prop}
private theorem peel_bind {m : SolanaM α} {k : α → SolanaM β} (w : Sw (m >>= k) s s' b P) (hm : CpiFree m) (h : (m >>= k) s = .ok b s') :
    ∃ a s1, m s = .ok a s1 ∧ k a s1 = .ok b s' ∧ Sw (k a) s1 s' b P := by
  obtain ⟨a, s1, h1, hk⟩ := bind_ok_elim h; exact ⟨a, s1, h1, hk, fun h2 hk2 => w h2 (bind_ok_intro (hm h2 s s1 a h1) hk2)⟩
private theorem pp {m : SolanaM α} {k : α → SolanaM β} {Q : α → Prop}
    (w : Sw (m >>= k) s s' b P) (hm : CpiFree m) (hS : ∀ a s1, m s = .ok a s1 → Q a ∧ s1 = s) (h : (m >>= k) s = .ok b s') :
    ∃ a, Q a ∧ k a s = .ok b s' ∧ Sw (k a) s s' b P := by
  obtain ⟨a, s1, h1, hk, w'⟩ := peel_bind w hm h; obtain ⟨hQ, rfl⟩ := hS a s1 h1; exact ⟨a, hQ, hk, w'⟩
private theorem peel_cfs {m : SolanaM α} {k : α → SolanaM β} {R : UInt64 → Prop} {d : Nat}
    (w : Sw (m >>= k) s s' b P) (hm : CpiFreeSpec R d m) (hLo : d ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : (m >>= k) s = .ok b s') :
    ∃ a s1, s1.cpiHandler = s.cpiHandler ∧ s1.callerProgramId = s.callerProgramId ∧ s1.stackSp.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ s1.stackSp.toNat + d ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s1.mem x = s.mem x) ∧ k a s1 = .ok b s' ∧ Sw (k a) s1 s' b P := by
  obtain ⟨a, s1, h1, hk, w'⟩ := peel_bind w hm.1 h; have ⟨hC, hP, hLe, hDr, hM⟩ := hm.2 s a s1 hLo hHi h1; exact ⟨a, s1, hC, hP, hLe, hDr, hM, hk, w'⟩
private theorem peel_cfs0 {m : SolanaM α} {k : α → SolanaM β} {R : UInt64 → Prop}
    (w : Sw (m >>= k) s s' b P) (hm : CpiFreeSpec R 0 m) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : (m >>= k) s = .ok b s') :
    ∃ a s1, s1.cpiHandler = s.cpiHandler ∧ s1.callerProgramId = s.callerProgramId ∧ s1.stackSp = s.stackSp ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s1.mem x = s.mem x) ∧ k a s1 = .ok b s' ∧ Sw (k a) s1 s' b P := by
  obtain ⟨a, s1, hC, hP, hLe, hDr, hM, hk, w'⟩ := peel_cfs w hm (Nat.zero_le _) hHi h; exact ⟨a, s1, hC, hP, UInt64.toNat_inj.mp (by omega), hM, hk, w'⟩
private theorem peel_ite_pure {c : Prop} [Decidable c] {m1 m2 : SolanaM α} {jp : α → SolanaM β}
    (w : Sw (if c then m1 >>= jp else m2 >>= jp) s s' b P) (h : (if c then m1 >>= jp else m2 >>= jp) s = .ok b s')
    (h1 : c → ∀ k, Sw (m1 >>= k) s s' b P → (m1 >>= k) s = .ok b s' → ∃ a, k a s = .ok b s' ∧ Sw (k a) s s' b P)
    (h2 : ¬ c → ∀ k, Sw (m2 >>= k) s s' b P → (m2 >>= k) s = .ok b s' → ∃ a, k a s = .ok b s' ∧ Sw (k a) s s' b P) :
    ∃ a, jp a s = .ok b s' ∧ Sw (jp a) s s' b P := by
  by_cases hc : c <;> (simp only [hc, ↓reduceIte] at h w; first | exact h1 hc jp w h | exact h2 hc jp w h)
private theorem p_req {c e} : P1 (SolanaM.require c e) (fun _ _ => c = true) := fun w h => pp w (cpiFree_require c e) (fun _ _ => UserSecurity.require_ok_elim) h
private theorem p_sig {a} : P1 (Program.requireSigner a) (fun s _ => s.mem (a + ABI.accIsSignerOffset) ≠ 0) := fun w h => pp w (cfs_requireSigner (R := fun _ => False) a).1 (fun _ _ h => let ⟨a, b⟩ := UserSecurity.requireSigner_ok_pure h; ⟨b, a⟩) h
private theorem p_wr {a} : P1 (Program.requireWritable a) (fun _ _ => True) := fun w h => pp w (cfs_requireWritable (R := fun _ => False) a).1 (fun _ _ h => ⟨trivial, UserSecurity.requireWritable_ok_pure h⟩) h
private theorem p_cm {a pid sz mag} : P1 (Program.checkOwnedMagic a pid sz mag) (fun s _ => s.readU64 (a + ABI.accDataLenOffset) = sz ∧ s.readU32 (AccountView.dataPtr a) = mag) := fun w h => pp w (cfs_checkOwnedMagic (R := fun _ => False) a pid sz mag).1 (fun _ _ h => let ⟨hs, _, hL, hM⟩ := UserSecurity.checkOwnedMagic_ok_pure h; ⟨⟨hL, hM⟩, hs⟩) h
private theorem p_keq {a b0 err} : P1 (Program.requireKeyEq a b0 err) (fun s _ => LeanSVM.Verify.readPubkey s a = LeanSVM.Verify.readPubkey s b0) := fun w h => pp w (cfs_requireKeyEq (R := fun _ => False) a b0 err).1 (fun _ _ h => let ⟨hs, hq⟩ := requireKeyEq_ok h; ⟨hq, hs⟩) h
private theorem p_kne {a b0 err} : P1 (Program.requireKeyNe a b0 err) (fun s _ => LeanSVM.Verify.readPubkey s a ≠ LeanSVM.Verify.readPubkey s b0) := fun w h => pp w (cfs_requireKeyNe (R := fun _ => False) a b0 err).1 (fun _ _ h => let ⟨hs, hq⟩ := requireKeyNe_ok h; ⟨hq, hs⟩) h
private theorem p_dvm {dData mint vp tok} : P1 (Program.checkDexVaultAndMint dData mint vp tok) (fun s _ => LeanSVM.Verify.readPubkey s (AccountView.keyPtr vp) = LeanSVM.Verify.readPubkey s (dData + DexOff.vaultPda) ∧ LeanSVM.Verify.readPubkey s (AccountView.keyPtr tok) = splTokenProgId) := fun w h => pp w (cfs_checkDexVaultAndMint (R := fun _ => False) dData mint vp tok).1 (fun _ _ h => let ⟨hs, _, hV, hT⟩ := checkDexVaultAndMint_ok h; ⟨⟨hV, hT⟩, hs⟩) h
private theorem p_u8 {p off} : P1 (loadU8 p off) (fun s v => v = s.readU8 (p + off)) := fun w h => pp w (cpiFree_loadU8 p off) (fun _ _ => UserSecurity.loadU8_ok_pure) h
private theorem p_u64 {p off} : P1 (loadU64 p off) (fun s v => v = s.readU64 (p + off)) := fun w h => pp w (cpiFree_loadU64 p off) (fun _ _ => UserSecurity.loadU64_ok_pure) h
private theorem p_piz {p} : P1 (pubkeyIsZero p) (fun _ _ => True) := fun w h => pp w (cfs_pubkeyIsZero (R := fun _ => False) p).1 (fun _ _ h => ⟨trivial, UserSecurity.pubkeyIsZero_ok_pure h⟩) h
private theorem p_sub64 {a b0 err} : P1 (checkedSub64 a b0 err) (fun _ _ => True) := fun w h => pp w (cfs_checkedSub64 (R := fun _ => False) a b0 err).1 (fun _ _ h => by obtain ⟨_, _, _, _⟩ := UserSecurity.checkedSub64_ok_pure h; subst_vars; exact ⟨trivial, rfl⟩) h
private theorem p_add64 {a b0} : P1 (checkedAdd64 a b0) (fun _ _ => True) := fun w h => pp w (cfs_checkedAdd64 (R := fun _ => False) a b0).1 (fun _ _ h => by obtain ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure h; subst_vars; exact ⟨trivial, rfl⟩) h
private theorem p_nc {a} : P1 (AccountView.nextCursor a) (fun _ _ => True) := fun w h => pp w (cfs_nextCursor (R := fun _ => False) a).1 (fun _ _ h => ⟨trivial, UserSecurity.nextCursor_ok_pure h⟩) h
private theorem p_pure {a : α} : P1 (pure a) (fun _ v => v = a) := fun w h => pp w (cpiFree_pure a) (fun _ _ h => by cases h; exact ⟨rfl, rfl⟩) h
end Peel

private theorem nd_step {β : Type} {res : β} {a : AccountView} {err : UInt64} {k : Unit → SolanaM β} {s1 s : SvmState}
    (h : (AccountView.requireNonDup a err >>= k) s1 = .ok res s) : s1.mem a = ABI.nonDupMarker ∧ k () s1 = .ok res s := by
  obtain ⟨_, _, hnd, hk⟩ := bind_ok_elim h; rw [AccountView.requireNonDup_ok_iff] at hnd; rcases hnd with ⟨hnd, rfl⟩; exact ⟨hnd, hk⟩
private theorem parseStrict6_nonDup {input err : UInt64} {a0 a1 a2 a3 a4 a5 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict6 input err s = .ok (a0, a1, a2, a3, a4, a5, ix, progId) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker ∧
    s.mem a3 = ABI.nonDupMarker ∧ s.mem a4 = ABI.nonDupMarker ∧ s.mem a5 = ABI.nonDupMarker := by
  unfold parseStrict6 at h; obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, h⟩ := bind_ok_elim h
  obtain ⟨h0, h⟩ := nd_step h; obtain ⟨h1, h⟩ := nd_step h; obtain ⟨h2, h⟩ := nd_step h; obtain ⟨h3, h⟩ := nd_step h; obtain ⟨h4, h⟩ := nd_step h; obtain ⟨h5, h⟩ := nd_step h; cases h; exact ⟨h0, h1, h2, h3, h4, h5⟩
private theorem parseStrict7_nonDup {input err : UInt64} {a0 a1 a2 a3 a4 a5 a6 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict7 input err s = .ok (a0, a1, a2, a3, a4, a5, a6, ix, progId) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker ∧
    s.mem a3 = ABI.nonDupMarker ∧ s.mem a4 = ABI.nonDupMarker ∧ s.mem a5 = ABI.nonDupMarker ∧ s.mem a6 = ABI.nonDupMarker := by
  unfold parseStrict7 at h; obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, h⟩ := bind_ok_elim h
  obtain ⟨h0, h⟩ := nd_step h; obtain ⟨h1, h⟩ := nd_step h; obtain ⟨h2, h⟩ := nd_step h; obtain ⟨h3, h⟩ := nd_step h; obtain ⟨h4, h⟩ := nd_step h; obtain ⟨h5, h⟩ := nd_step h; obtain ⟨h6, h⟩ := nd_step h; cases h; exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private theorem dataOff_toNat {a off : UInt64} (h : a.toNat + 88 + off.toNat < 2 ^ 64) : (AccountView.dataPtr a + off).toNat = a.toNat + 88 + off.toNat := by
  have hD := dataPtr_toNat (a := a) (by omega); rw [u64_add_toNat_noWrap (by rw [hD]; omega), hD]
private theorem readKey_of_hdr {s1 s2 : SvmState} {a : AccountView} (hLo : ACC_MEM_LO.toNat ≤ a.toNat) (hHi : a.toNat + 88 < 2 ^ 64) (hMem : ∀ x, inSpanNat a 88 x → s1.mem x = s2.mem x) :
    LeanSVM.Verify.readPubkey s1 (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s2 (AccountView.keyPtr a) := by
  have hK := keyPtr_toNat (a := a) hHi; exact readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x _ hx => hMem x (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega)
private theorem readOwn_of_hdr {s1 s2 : SvmState} {a : AccountView} (hLo : ACC_MEM_LO.toNat ≤ a.toNat) (hHi : a.toNat + 88 < 2 ^ 64) (hMem : ∀ x, inSpanNat a 88 x → s1.mem x = s2.mem x) :
    LeanSVM.Verify.readPubkey s1 (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s2 (AccountView.ownerPtr a) := by
  have hO := ownerPtr_toNat (a := a) hHi; exact readPubkey_eq_of_mem_agree (by rw [hO]; omega) (by rw [hO]; omega) fun x _ hx => hMem x (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega)
private theorem fit_off8 {b off : UInt64} {sz : Nat} (hNW : (AccountView.dataPtr b).toNat + sz ≤ 2 ^ 64) (hF : off.toNat + 8 ≤ sz) {x : UInt64}
    (hx : inSpanNat (AccountView.dataPtr b + off) 8 x) : inSpanNat (AccountView.dataPtr b) sz x := by
  have hbo := u64_add_toNat_noWrap (a := AccountView.dataPtr b) (b := off) (by omega); unfold inSpanNat at hx ⊢; rw [hbo] at hx; exact ⟨by omega, by omega⟩

section Wf
variable {s : SvmState} {input : Ptr} {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
private theorem not_data_of_hdr (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b) (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker)
    {sz : UInt64} (hBLen : s.readU64 (b + ABI.accDataLenOffset) = sz) {x : UInt64} (hx : inSpanNat a 88 x) : ¬ inSpanNat (AccountView.dataPtr b) sz.toNat x := by
  have ⟨_, hAHi⟩ := (hWf n acc0 ix progId hP0).1 a ha nda; have ⟨_, hBHi⟩ := (hWf n acc0 ix progId hP0).1 b hb ndb
  have hBD := dataPtr_toNat (a := b) (by omega); intro hin; unfold inSpanNat at hx hin; rw [hBD] at hin
  by_cases heq : a = b
  · subst heq; omega
  · have hDisj := ((hWf n acc0 ix progId hP0).2 a b ha hb nda ndb heq).2; rw [hBLen] at hDisj; rcases hDisj with h1 | h2 <;> omega
private theorem not_off8_of_safe (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b) (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker)
    {sz : UInt64} (hBLen : s.readU64 (b + ABI.accDataLenOffset) = sz) {off : UInt64} (hfit : off.toNat + 8 ≤ sz.toNat) (hoff : off.toNat = 88 ∨ 160 ≤ off.toNat)
    {x : UInt64} (hx : inSpanNat a 88 x ∨ inSpanNat (AccountView.dataPtr a + 32) 44 x ∨ inSpanNat (AccountView.dataPtr a + 109) 4 x) :
    ¬ inSpanNat (AccountView.dataPtr b + off) 8 x := fun hin => by
  have ⟨_, hAHi⟩ := (hWf n acc0 ix progId hP0).1 a ha nda; have ⟨_, hBHi⟩ := (hWf n acc0 ix progId hP0).1 b hb ndb
  have h32 : (32 : UInt64).toNat = 32 := rfl; have h109 : (109 : UInt64).toNat = 109 := rfl
  have hA32 := dataOff_toNat (a := a) (off := 32) (by omega); have hA109 := dataOff_toNat (a := a) (off := 109) (by omega)
  have hBO := dataOff_toNat (a := b) (off := off) (by rw [hBLen] at hBHi; omega); unfold inSpanNat at hx hin; rw [hBO] at hin; rw [hA32, hA109] at hx
  by_cases heq : a = b
  · subst heq; rcases hx with h | h | h <;> omega
  · have hDisj := ((hWf n acc0 ix progId hP0).2 a b ha hb nda ndb heq).2; rw [hBLen] at hDisj; rcases hDisj with d | d <;> rcases hx with h | h | h <;> omega
private theorem wf_not_253 (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b) (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker) (hne : a ≠ b)
    (x : UInt64) (hxA : inSpanNat a 253 x) : ¬ inSpanNat b 253 x := fun hxB => by
  have hDisj := ((hWf n acc0 ix progId hP0).2 a b ha hb nda ndb hne).2; unfold inSpanNat at hxA hxB; rcases hDisj with h1 | h2 <;> omega
end Wf

/-- Shared post-`tokenTransferCheckedSigned` extraction for Ops 7, 20, and 21 (all have 0-write, 0-stack suffix `suf`). -/
private theorem signed_after_transfer
    {input : Ptr} {n : UInt64} {dex mint vaultPda dst tokProg : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {amt : UInt64} {dec bump : UInt8} {s sM s' : SvmState} {Rpre RpreE : UInt64 → Prop} {suf : SolanaM Unit} {P : UserSecurity.CpiHandler → Prop}
    (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, dex, ix, progId) s)
    (hRDex : UserSecurity.AccInTx n dex s dex) (hRMint : UserSecurity.AccInTx n dex s mint) (hRVp : UserSecurity.AccInTx n dex s vaultPda)
    (hRDst : UserSecurity.AccInTx n dex s dst) (hRTok : UserSecurity.AccInTx n dex s tokProg)
    (ndDex : s.mem dex = ABI.nonDupMarker) (ndMint : s.mem mint = ABI.nonDupMarker) (ndVp : s.mem vaultPda = ABI.nonDupMarker)
    (ndDst : s.mem dst = ABI.nonDupMarker) (ndTok : s.mem tokProg = ABI.nonDupMarker)
    (hTokKey : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId) (hDstNeVp : dst ≠ vaultPda)
    (hCpiM : sM.cpiHandler = defaultCpiHandler) (hCallM : sM.callerProgramId = s.callerProgramId)
    (hSpMLo : 512 ≤ sM.stackSp.toNat) (hSpMHi : sM.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMemE : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ RpreE x → sM.mem x = s.mem x) (hSub : ∀ x, RpreE x → Rpre x)
    (hDisjSafe : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      ∀ x, (inSpanNat a 88 x ∨ inSpanNat (AccountView.dataPtr a + 32) 44 x ∨ inSpanNat (AccountView.dataPtr a + 109) 4 x) → ¬ RpreE x)
    (hSuf : CpiFreeSpec (fun _ => False) 0 suf)
    (hOk : (CPI.tokenTransferCheckedSigned tokProg vaultPda mint dst vaultPda amt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump >>= fun _ => suf) sM = .ok () s')
    (hSw : Sw (CPI.tokenTransferCheckedSigned tokProg vaultPda mint dst vaultPda amt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump >>= fun _ => suf) sM s' () P) :
    LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s (AccountView.ownerPtr dst) = splTokenProgId ∧
    LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr dst) = splTokenProgId ∧
    (∀ (percProgId dexKey vaultPdaKey : LeanSVM.Verify.Pubkey) (vaultBump : UInt8), PercolatorTCB percProgId dexKey vaultPdaKey vaultBump → s.callerProgramId = pubkeyToBytes percProgId →
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey → s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
      s.mem (vaultPda + ABI.accIsSignerOffset) = 0 → LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey) ∧
    (∀ dexKey vaultPdaKey, LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey → s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey → s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 → P (safeSplCpiHandler dexKey vaultPdaKey)) ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ Rpre x → ¬ inSpanNat vaultPda 253 x → ¬ inSpanNat dst 253 x → s'.mem x = s.mem x) ∧
    (s.readU32 (AccountView.dataPtr dst + 109) = 0 → (∀ x, inSpanNat dst 253 x → ¬ Rpre x) →
      UserSecurity.splBalance s dst ≤ UserSecurity.splBalance s' dst ∧ (∀ x, inSpanNat dst 253 x → ¬ inSpan (AccountView.dataPtr dst + 64) 8 x → s'.mem x = s.mem x)) := by
  obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim hOk
  have hMemM : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ Rpre x → sM.mem x = s.mem x := fun x hx hNR => hMemE x hx fun h => hNR (hSub x h)
  have hSafe : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      ∀ x, (inSpanNat a 88 x ∨ inSpanNat (AccountView.dataPtr a + 32) 44 x ∨ inSpanNat (AccountView.dataPtr a + 109) 4 x) → sM.mem x = s.mem x := fun a ha nda x hx => by
    have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; have : (32 : UInt64).toNat = 32 := rfl; have : (109 : UInt64).toNat = 109 := rfl
    have hA32 := dataOff_toNat (a := a) (off := 32) (by omega); have hA109 := dataOff_toNat (a := a) (off := 109) (by omega)
    exact hMemE x (by unfold inSpanNat at hx; rw [hA32, hA109] at hx; rcases hx with h | h | h <;> omega) (hDisjSafe a ha nda x hx)
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex; have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp; have ⟨hDstLo, hDstHi⟩ := (hWf n dex ix progId hP0).1 dst hRDst ndDst
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hKeyM : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → LeanSVM.Verify.readPubkey sM (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) :=
    fun a ha nda => have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; readKey_of_hdr hLo (by omega) fun x hx => hSafe a ha nda x (Or.inl hx)
  have hOwnM : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → LeanSVM.Verify.readPubkey sM (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) :=
    fun a ha nda => have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; readOwn_of_hdr hLo (by omega) fun x hx => hSafe a ha nda x (Or.inl hx)
  have hU109 : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → sM.readU32 (AccountView.dataPtr a + 109) = s.readU32 (AccountView.dataPtr a + 109) := fun a ha nda => by
    have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; have : (109 : UInt64).toNat = 109 := rfl; have h109 := dataOff_toNat (a := a) (off := 109) (by omega)
    exact readU32_eq_of_mem_agree (by rw [h109]; omega) (by rw [h109]; omega) fun x _ hx => hSafe a ha nda x (Or.inr (Or.inr hx))
  have h32c : (32 : UInt64).toNat = 32 := rfl; have h72c : (72 : UInt64).toNat = 72 := rfl
  have hVp32 := dataOff_toNat (a := vaultPda) (off := 32) (by omega); have hVp72 := dataOff_toNat (a := vaultPda) (off := 72) (by omega)
  have hVp32Eq : LeanSVM.Verify.readPubkey sM (AccountView.dataPtr vaultPda + 32) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) :=
    readPubkey_eq_of_mem_agree (by rw [hVp32]; omega) (by rw [hVp32]; omega) fun x _ hx => hSafe vaultPda hRVp ndVp x (Or.inr (Or.inl (by unfold inSpanNat at hx ⊢; rw [hVp32] at hx ⊢; omega)))
  have hVp72Eq : sM.readU32 (AccountView.dataPtr vaultPda + 72) = s.readU32 (AccountView.dataPtr vaultPda + 72) :=
    readU32_eq_of_mem_agree (by rw [hVp72]; omega) (by rw [hVp72]; omega) fun x _ hx => hSafe vaultPda hRVp ndVp x (Or.inr (Or.inl (by unfold inSpanNat at hx ⊢; rw [hVp72] at hx; rw [hVp32]; omega)))
  have hVpSigEq : sM.mem (vaultPda + ABI.accIsSignerOffset) = s.mem (vaultPda + ABI.accIsSignerOffset) :=
    hSafe vaultPda hRVp ndVp _ (Or.inl (by have h1 : (vaultPda + ABI.accIsSignerOffset).toNat = vaultPda.toNat + 1 := u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega); unfold inSpanNat; rw [h1]; omega))
  have hDK := keyPtr_toNat (a := dex) (by omega); have hTokM := (hKeyM tokProg hRTok ndTok).trans hTokKey
  have hGen := defaultCpi_tokenTransferCheckedSigned_general_ok tokProg vaultPda mint dst vaultPda amt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump sM sX hCpiM hSpMLo hSpMHi
    hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDstLo (by omega) hVpLo (by omega) (by rw [hDK]; omega) (by rw [hDK]; omega) hTokM hX
  have hSub448 : (sM.stackSp - 448).toNat = sM.stackSp.toNat - 448 := u64_sub_toNat_noWrap (by have : (448 : UInt64).toNat = 448 := rfl; omega)
  have ⟨_, _, _, _, hSufM⟩ := hSuf.2 sX () s' (Nat.zero_le _) (by rw [hGen.2.2.1, hSub448]; omega) kX
  have hLenM : ∀ c, UserSecurity.AccInTx n dex s c → s.mem c = ABI.nonDupMarker → sM.readU64 (c + ABI.accDataLenOffset) = s.readU64 (c + ABI.accDataLenOffset) := fun c hc ndc => by
    have ⟨_, hHi⟩ := (hWf n dex ix progId hP0).1 c hc ndc; have h80 : (c + ABI.accDataLenOffset).toNat = c.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    exact readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx => hSafe c hc ndc x (Or.inl (by unfold inSpan at hx; unfold inSpanNat; rw [h80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
  have ⟨hVpOwnX, hDstOwnX⟩ := defaultCpi_tokenTransferCheckedSigned_post_owners tokProg vaultPda mint dst vaultPda amt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump sM sX hCpiM hSpMLo hSpMHi
    hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDstLo (by omega) hVpLo (by omega) hTokM
    (fun hne => by rw [hLenM vaultPda hRVp ndVp, hLenM dst hRDst ndDst]; exact (((hWf n dex ix progId hP0).2 vaultPda dst hRVp hRDst ndVp ndDst hne).2).elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 10240) h)) (fun h => Or.inr (Nat.le_trans (Nat.le_add_right _ 10240) h))) hX
  have hPostOwn : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + 88 < 2 ^ 64 → LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) :=
    fun a hLo hHi => readOwn_of_hdr hLo hHi fun x hx => hSufM x (by unfold inSpanNat at hx; omega) id
  have hNA : vaultPda ≠ dst → _ := fun hne => nonAlias_of_wf_mem hWf hP0 hRVp hRDst ndVp ndDst hne (hKeyM vaultPda hRVp ndVp) (hKeyM dst hRDst ndDst)
  refine ⟨(hOwnM vaultPda hRVp ndVp).symm.trans hGen.2.2.2.1, (hOwnM dst hRDst ndDst).symm.trans hGen.2.2.2.2.1,
    (hPostOwn vaultPda hVpLo (by omega)).trans hVpOwnX, (hPostOwn dst hDstLo (by omega)).trans hDstOwnX,
    fun percProgId dexKey vaultPdaKey vaultBump tcb hCaller hOwn hDel hSig => by
      rw [← hKeyM dex hRDex ndDex]; exact hGen.2.2.2.2.2.1 percProgId dexKey vaultPdaKey vaultBump tcb (hCallM.trans hCaller) rfl (hVp32Eq.trans hOwn) (hVp72Eq.trans hDel) (hVpSigEq.trans hSig),
    fun dexKey vaultPdaKey hDexK hVpNat _ hVpDel => have hVpNatM := (hU109 vaultPda hRVp ndVp).trans hVpNat; hSw _ (bind_ok_intro
      (tokenTransferCheckedSigned_swap_to_safe dexKey vaultPdaKey tokProg vaultPda mint dst vaultPda amt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump sM sX hCpiM hSpMLo hSpMHi
        hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDstLo (by omega) hVpLo (by omega) (by rw [hDK]; omega) (by rw [hDK]; omega)
        hTokM hVpNatM (hGen.2.2.2.2.2.2.2.1.mp hVpNatM) (hVp72Eq.trans hVpDel) (fun _ => (hKeyM dex hRDex ndDex).trans hDexK) hNA hX) (hSuf.1 _ sX s' () kX)),
    fun x hxLo hNR hNVp hNDst => by rw [hSufM x hxLo id, hGen.2.2.2.2.2.2.1 x hxLo hNVp hNDst, hMemM x hxLo hNR],
    fun hDstNat hNotRDst => by
      have ⟨hBalLe, hDstM⟩ := hGen.2.2.2.2.2.2.2.2 ((hU109 dst hRDst ndDst).trans hDstNat) hNA
      have hBalPre := splBalance_eq_of_mem_agree (s1 := sM) (s2 := s) hDstLo (by omega) fun x hxLo hx => hMemM x hxLo (hNotRDst x hx)
      have hBalPost := splBalance_eq_of_mem_agree (s1 := s') (s2 := sX) hDstLo (by omega) fun x hxLo _ => hSufM x hxLo id
      refine ⟨by rw [hBalPost, ← hBalPre]; exact hBalLe, fun x hxDst hNotAmt => ?_⟩
      rw [hSufM x (by unfold inSpanNat at hxDst; omega) id, hDstM x hxDst hNotAmt (Or.inr (wf_not_253 hWf hP0 hRDst hRVp ndDst ndVp hDstNeVp x hxDst)), hMemM x (by unfold inSpanNat at hxDst; omega) (hNotRDst x hxDst)]⟩

/-! ### Section 3: Op 6 (`handleDepositCollateral`) -/

theorem op6_swap_or_general
    {input : Ptr} {s s' : SvmState} (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleDepositCollateral input s = .ok () s') :
    ∃ (n : UInt64) (dex pfl owner ownerTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s pfl ∧ UserSecurity.AccInTx n dex s owner ∧ UserSecurity.AccInTx n dex s ownerTok ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧ s.mem owner = ABI.nonDupMarker ∧ s.mem ownerTok = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.mem (owner + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧ s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr pfl + PflOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr ownerTok) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr ownerTok) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      (LeanSVM.Verify.readPubkey s (AccountView.dataPtr ownerTok + 32) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr owner) ∨ s.readU32 (AccountView.dataPtr ownerTok + 72) = 1) ∧
      (∀ dexKey vaultPdaKey, s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        Program.handleDepositCollateral input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } = .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → ¬ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x →
        ¬ inSpanNat ownerTok 253 x → ¬ inSpanNat vaultPda 253 x → s'.mem x = s.mem x) ∧
      (s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 → vaultPda ≠ dex → vaultPda ≠ pfl →
        UserSecurity.splBalance s vaultPda ≤ UserSecurity.splBalance s' vaultPda ∧
        (∀ x : UInt64, inSpanNat vaultPda 253 x → ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x → s'.mem x = s.mem x)) := by
  have hSw : Sw (Program.handleDepositCollateral input) s s' () (fun h2 => Program.handleDepositCollateral input { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := fun _ h => h
  unfold Program.handleDepositCollateral at hCall hSw
  obtain ⟨⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId⟩, h0, k, hSw⟩ := pp (Q := fun r => parseStrict7 input PErr.aliasedAccounts s = .ok r s) hSw (cfs_parseStrict7 (R := fun _ => False) input PErr.aliasedAccounts).1 (fun _ _ h => let hs := UserSecurity.parseStrict7_ok_pure h; ⟨hs ▸ h, hs⟩) hCall
  have ⟨ndDex, ndPfl, ndOwn, ndOT, ndMint, ndVp, ndTok⟩ := parseStrict7_nonDup h0
  obtain ⟨n, hP0, hRDex, hRPfl, hROwn, hROT, hRMint, hRVp, hRTok⟩ := UserSecurity.parseStrict7_reach h0
  obtain ⟨_, _, k, hSw⟩ := p_req hSw k; obtain ⟨_, hOwnSig, k, hSw⟩ := p_sig hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k
  obtain ⟨_, ⟨hDexLen, _⟩, k, hSw⟩ := p_cm hSw k; obtain ⟨_, ⟨hPflLen, _⟩, k, hSw⟩ := p_cm hSw k; obtain ⟨_, hPflDex, k, hSw⟩ := p_keq hSw k
  obtain ⟨_, ⟨hVpKey, hTokKey⟩, k, hSw⟩ := p_dvm hSw k; obtain ⟨_, hOTNeVpK, k, hSw⟩ := p_kne hSw k
  obtain ⟨amt, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_req hSw k; obtain ⟨dec, _, k, hSw⟩ := p_u8 hSw k
  obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim k
  have ⟨_, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex; have ⟨_, hPflHi⟩ := (hWf n dex ix progId hP0).1 pfl hRPfl ndPfl
  have ⟨hOwnLo, hOwnHi⟩ := (hWf n dex ix progId hP0).1 owner hROwn ndOwn; have ⟨hOTLo, hOTHi⟩ := (hWf n dex ix progId hP0).1 ownerTok hROT ndOT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint; have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp; have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [dataPtr_toNat (a := dex) (by omega)]; rw [hDexLen] at hDexHi; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat ≤ 2 ^ 64 := by rw [dataPtr_toNat (a := pfl) (by omega)]; rw [hPflLen] at hPflHi; omega
  let R6 : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x
  have hGen := defaultCpi_tokenTransferChecked_general_ok tokProg ownerTok mint vaultPda owner amt dec s sX hCpi (by omega) hSpHi hTokLo (by omega) hOTLo (by omega) hMintLo (by omega) hVpLo (by omega) hOwnLo (by omega) hTokKey hX
  have hSub376 : (s.stackSp - 376).toNat = s.stackSp.toNat - 376 := u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
  have hSuf : CpiFreeSpec R6 0 (do addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt; addU64At (AccountView.dataPtr dex) DexOff.totalCapital amt; addU64At (AccountView.dataPtr pfl) PflOff.capital amt; log64 EvtTag.deposit (← loadU64 (AccountView.dataPtr pfl) PflOff.portfolioId) amt (← loadU64 (AccountView.dataPtr pfl) PflOff.capital) 0) :=
    cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) fun _ => cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) fun _ =>
    cfs_bind0 (cfs_addU64At_in (sz := PflOff.size.toNat) hPNW (by decide) fun _ => Or.inr) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_log64 _ _ _ _ _
  have ⟨_, _, _, _, hSufM⟩ := hSuf.2 sX () s' (Nat.zero_le _) (by rw [hGen.2.2.1, hSub376]; omega) kX
  have ⟨hOTOwnX, hVpOwnX, _⟩ := defaultCpi_tokenTransferChecked_post_owners tokProg ownerTok mint vaultPda owner amt dec s sX hCpi (by omega) hSpHi hTokLo (by omega) hOTLo (by omega) hMintLo (by omega) hVpLo (by omega) hOwnLo (by omega) hTokKey
    (fun hne => (((hWf n dex ix progId hP0).2 ownerTok vaultPda hROT hRVp ndOT ndVp hne).2).elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 10240) h)) (fun h => Or.inr (Nat.le_trans (Nat.le_add_right _ 10240) h))) hX
  have hPostOwn : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) :=
    fun a ha nda => have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      readOwn_of_hdr hALo (by omega) fun x hx => hSufM x (by unfold inSpanNat at hx; omega) fun hIn => hIn.elim (not_data_of_hdr hWf hP0 ha hRDex nda ndDex hDexLen hx) (not_data_of_hdr hWf hP0 ha hRPfl nda ndPfl hPflLen hx)
  have hNA : ownerTok ≠ vaultPda → _ := fun hne => nonAlias_of_wf hWf hP0 hROT hRVp ndOT ndVp hne
  exact ⟨n, dex, pfl, owner, ownerTok, vaultPda, ix, progId, hP0, hRDex, hRPfl, hROwn, hROT, hRVp, ndDex, ndPfl, ndOwn, ndOT, ndVp, hOwnSig, hDexLen, hPflLen, hPflDex.symm, hVpKey,
    hGen.2.2.2.1, hGen.2.2.2.2.1, (hPostOwn ownerTok hROT ndOT).trans hOTOwnX, (hPostOwn vaultPda hRVp ndVp).trans hVpOwnX, hGen.2.2.2.2.2.2.1,
    fun dexKey vaultPdaKey hVpNat => hSw _ (bind_ok_intro (tokenTransferChecked_swap_to_safe dexKey vaultPdaKey tokProg ownerTok mint vaultPda owner amt dec s sX hCpi (by omega) hSpHi hTokLo (by omega) hOTLo (by omega) hMintLo (by omega) hVpLo (by omega) hOwnLo (by omega) hTokKey (hGen.2.2.2.2.2.2.2.2.1.mpr hVpNat) hVpNat hNA hX) (hSuf.1 _ sX s' () kX)),
    fun x hxLo hND hNP hNOT hNVp => by rw [hSufM x hxLo (fun h => h.elim hND hNP), hGen.2.2.2.2.2.2.2.1 x hxLo hNOT hNVp],
    fun hVpNat hVpNeD hVpNeP => by
      have ⟨hBalLe, hVpM⟩ := hGen.2.2.2.2.2.2.2.2.2 hVpNat hNA
      have hNotR6 : ∀ x, inSpanNat vaultPda 253 x → ¬ R6 x := fun x hx hIn => hIn.elim (not_inSpanNat_data_of_ne_acc hWf hP0 hRVp hRDex ndVp ndDex hVpNeD hDexLen x hx) (not_inSpanNat_data_of_ne_acc hWf hP0 hRVp hRPfl ndVp ndPfl hVpNeP hPflLen x hx)
      have hBalEq := splBalance_eq_of_mem_agree (s1 := s') (s2 := sX) hVpLo (by omega) fun x hxLo hxVp => hSufM x hxLo (hNotR6 x hxVp)
      refine ⟨by rw [hBalEq]; exact hBalLe, fun x hxVp hNotAmt => ?_⟩
      rw [hSufM x (by unfold inSpanNat at hxVp; omega) (hNotR6 x hxVp), hVpM x hxVp hNotAmt (Or.inr (wf_not_253 hWf hP0 hRVp hROT ndVp ndOT (fun heq => hOTNeVpK (by rw [heq])) x hxVp))]⟩

/-! ### Section 4: Op 7 (`handleWithdrawCollateral`) -/

theorem op7_swap_or_general
    {input : Ptr} {s s' : SvmState} (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleWithdrawCollateral input s = .ok () s') :
    ∃ (n : UInt64) (dex pfl destTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s pfl ∧ UserSecurity.AccInTx n dex s destTok ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧ s.mem destTok = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧ s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr pfl + PflOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s (AccountView.ownerPtr destTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr destTok) = splTokenProgId ∧
      (∀ (percProgId dexKey vaultPdaKey : LeanSVM.Verify.Pubkey) (vaultBump : UInt8),
        PercolatorTCB percProgId dexKey vaultPdaKey vaultBump → s.callerProgramId = pubkeyToBytes percProgId →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey → s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        s.mem (vaultPda + ABI.accIsSignerOffset) = 0 → LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey) ∧
      (∀ dexKey vaultPdaKey, LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey → s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey → s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        Program.handleWithdrawCollateral input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } = .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → ¬ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x →
        ¬ inSpanNat vaultPda 253 x → ¬ inSpanNat destTok 253 x → s'.mem x = s.mem x) ∧
      (s.readU32 (AccountView.dataPtr destTok + 109) = 0 → destTok ≠ dex → destTok ≠ pfl →
        UserSecurity.splBalance s destTok ≤ UserSecurity.splBalance s' destTok ∧
        (∀ x : UInt64, inSpanNat destTok 253 x → ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x)) := by
  have hSw : Sw (Program.handleWithdrawCollateral input) s s' () (fun h2 => Program.handleWithdrawCollateral input { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := fun _ h => h
  unfold Program.handleWithdrawCollateral at hCall hSw
  obtain ⟨⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId⟩, h0, k, hSw⟩ := pp (Q := fun r => parseStrict7 input PErr.aliasedAccounts s = .ok r s) hSw (cfs_parseStrict7 (R := fun _ => False) input PErr.aliasedAccounts).1 (fun _ _ h => let hs := UserSecurity.parseStrict7_ok_pure h; ⟨hs ▸ h, hs⟩) hCall
  have ⟨ndDex, ndPfl, _, ndDT, ndMint, ndVp, ndTok⟩ := parseStrict7_nonDup h0
  obtain ⟨n, hP0, hRDex, hRPfl, _, hRDT, hRMint, hRVp, hRTok⟩ := UserSecurity.parseStrict7_reach h0
  obtain ⟨_, _, k, hSw⟩ := p_req hSw k; obtain ⟨_, _, k, hSw⟩ := p_sig hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k
  obtain ⟨_, ⟨hDexLen, _⟩, k, hSw⟩ := p_cm hSw k; obtain ⟨_, ⟨hPflLen, _⟩, k, hSw⟩ := p_cm hSw k; obtain ⟨_, hPflDex, k, hSw⟩ := p_keq hSw k
  obtain ⟨_, _, k, hSw⟩ := p_keq hSw k; obtain ⟨_, ⟨hVpKey, hTokKey⟩, k, hSw⟩ := p_dvm hSw k; obtain ⟨_, hDTNeVpK, k, hSw⟩ := p_kne hSw k
  obtain ⟨amt, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_req hSw k
  obtain ⟨curSlot, p1, c1, p1C, le1, dr1, m1, k, hSw⟩ := peel_cfs hSw (cfs_getClockSlot (R := fun _ => False)) (by omega) hSpHi k
  obtain ⟨nAccs, p2, c2, p2C, sp2, m2, k, hSw⟩ := peel_cfs0 hSw (cfs_numAccounts (R := fun _ => False) input) (Nat.le_trans le1 hSpHi) k
  obtain ⟨trailStart, k, hSw⟩ := peel_ite_pure hSw k (fun _ _ w h => let ⟨v, _, hk, w⟩ := p_nc w h; ⟨v, hk, w⟩) (fun _ _ w h => let ⟨v, _, hk, w⟩ := p_pure w h; ⟨v, hk, w⟩)
  obtain ⟨freshCtx, p4, hp4, k, hSw⟩ := peel_bind hSw (cpiFree_stackAlloc 40) k
  have ⟨hCtxEq, hp4Eq⟩ : freshCtx = p2.stackSp - 40 ∧ p4 = { p2 with stackSp := p2.stackSp - 40 } := by
    have hAl : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
    unfold stackAlloc rawStackAlloc at hp4; rw [hAl] at hp4; cases hp4; exact ⟨rfl, rfl⟩
  have hSp2Hi : p2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [sp2]; exact Nat.le_trans le1 hSpHi
  have hSub40 : (p2.stackSp - 40).toNat = p2.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; rw [sp2]; omega)
  have hSp4Hi : p4.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hp4Eq]; dsimp only; rw [hSub40]; omega
  have hSM : STACK_MEM_HI.toNat + 1024 < ACC_MEM_LO.toNat := by decide
  have hSt : ∀ (off v : UInt64), off.toNat + 8 ≤ 40 → CpiFreeSpec (fun _ => False) 0 (storeU64 freshCtx off v) := fun off v hf =>
    cfs_storeU64_stack (base := freshCtx) (off := off) (v := v) (by rw [hCtxEq, hSub40]; omega)
  obtain ⟨_, p5, c5, p5C, sp5, m5, k, hSw⟩ := peel_cfs0 hSw (hSt 0 progId (by decide)) hSp4Hi k
  obtain ⟨_, p6, c6, p6C, sp6, m6, k, hSw⟩ := peel_cfs0 hSw (hSt 8 0 (by decide)) (by rw [sp5]; exact hSp4Hi) k
  obtain ⟨_, p7, c7, p7C, sp7, m7, k, hSw⟩ := peel_cfs0 hSw (hSt 16 0 (by decide)) (by rw [sp6, sp5]; exact hSp4Hi) k
  obtain ⟨_, p8, c8, p8C, sp8, m8, k, hSw⟩ := peel_cfs0 hSw (hSt 24 trailStart (by decide)) (by rw [sp7, sp6, sp5]; exact hSp4Hi) k
  obtain ⟨_, p9, c9, p9C, sp9, m9, k, hSw⟩ := peel_cfs0 hSw (hSt 32 _ (by decide)) (by rw [sp8, sp7, sp6, sp5]; exact hSp4Hi) k
  have hSp9Eq : p9.stackSp = p4.stackSp := sp9.trans (sp8.trans (sp7.trans (sp6.trans sp5)))
  obtain ⟨_, p10, c10, p10C, le10, dr10, m10, k, hSw⟩ := peel_cfs hSw (cfs_checkAllLegsFreshLoop (R := fun _ => False) (AccountView.dataPtr pfl) freshCtx curSlot true 8 0 (by decide))
    (by rw [hSp9Eq, hp4Eq]; dsimp only; rw [hSub40, sp2]; omega) (by rw [hSp9Eq]; exact hSp4Hi) k
  obtain ⟨_, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨remFree, _, k, hSw⟩ := p_sub64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_u64 hSw k
  obtain ⟨_, _, k, hSw⟩ := p_add64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_req hSw k
  have ⟨_, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex; have ⟨_, hPflHi⟩ := (hWf n dex ix progId hP0).1 pfl hRPfl ndPfl
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [dataPtr_toNat (a := dex) (by omega)]; rw [hDexLen] at hDexHi; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat ≤ 2 ^ 64 := by rw [dataPtr_toNat (a := pfl) (by omega)]; rw [hPflLen] at hPflHi; omega
  let R7 : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x
  let R7e : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr pfl + PflOff.capital) 8 x ∨ inSpanNat (AccountView.dataPtr dex + DexOff.totalCapital) 8 x ∨ inSpanNat (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x
  have hSp10Hi : p10.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans le10 (by rw [hSp9Eq]; exact hSp4Hi)
  obtain ⟨_, p17, c17, p17C, sp17, m17, k, hSw⟩ := peel_cfs0 hSw (cfs_rawStoreU64 (R := R7e) (AccountView.dataPtr pfl + PflOff.capital) remFree (by have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; rw [dataOff_toNat (by rw [hPflLen] at hPflHi; omega)]; rw [hPflLen] at hPflHi; omega) (fun _ _ => Or.inl)) hSp10Hi k
  obtain ⟨_, p18, c18, p18C, sp18, m18, k, hSw⟩ := peel_cfs0 hSw ((cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.totalCapital) (by have : DexOff.totalCapital.toNat = 168 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).mono (fun _ h => Or.inr (Or.inl h)) (Nat.le_refl _)) (by rw [sp17]; exact hSp10Hi) k
  obtain ⟨_, p19, c19, p19C, sp19, m19, k, hSw⟩ := peel_cfs0 hSw ((cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.vaultBalance) (by have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).mono (fun _ h => Or.inr (Or.inr h)) (Nat.le_refl _)) (by rw [sp18, sp17]; exact hSp10Hi) k
  obtain ⟨dec, _, k, hSw⟩ := p_u8 hSw k; obtain ⟨bump, _, k, hSw⟩ := p_u8 hSw k
  have ⟨hO1, hO2, hO3, hO4, hTcb, hSwap, hFr, hCr⟩ := signed_after_transfer (Rpre := R7) (RpreE := R7e)
    hWf hP0 hRDex hRMint hRVp hRDT hRTok ndDex ndMint ndVp ndDT ndTok hTokKey (fun heq => hDTNeVpK (by rw [heq]))
    (by rw [c19, c18, c17, c10, c9, c8, c7, c6, c5, hp4Eq]; dsimp only; rw [c2, c1, hCpi])
    (by rw [p19C, p18C, p17C, p10C, p9C, p8C, p7C, p6C, p5C, hp4Eq]; dsimp only; rw [p2C, p1C])
    (by rw [sp19, sp18, sp17]; rw [hSp9Eq, hp4Eq] at dr10; dsimp only at dr10; rw [hSub40, sp2] at dr10; omega) (by rw [sp19, sp18, sp17]; exact hSp10Hi)
    (fun x hx hNR => by rw [m19 x hx hNR, m18 x hx hNR, m17 x hx hNR, m10 x hx id, m9 x hx id, m8 x hx id, m7 x hx id, m6 x hx id, m5 x hx id, hp4Eq]; dsimp only; rw [m2 x hx id, m1 x hx id])
    (fun _ h => h.elim (fun h1 => Or.inr (fit_off8 hPNW (by decide) h1)) fun h' => h'.elim (fun h2 => Or.inl (fit_off8 hDNW (by decide) h2)) (fun h3 => Or.inl (fit_off8 hDNW (by decide) h3)))
    (fun a ha nda _ hx h => h.elim (not_off8_of_safe hWf hP0 ha hRPfl nda ndPfl hPflLen (by decide) (by decide) hx) fun h' => h'.elim (not_off8_of_safe hWf hP0 ha hRDex nda ndDex hDexLen (by decide) (by decide) hx) (not_off8_of_safe hWf hP0 ha hRDex nda ndDex hDexLen (by decide) (by decide) hx))
    (cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_log64 _ _ _ _ _) k hSw
  exact ⟨n, dex, pfl, destTok, vaultPda, ix, progId, hP0, hRDex, hRPfl, hRDT, hRVp, ndDex, ndPfl, ndDT, ndVp, hDexLen, hPflLen, hPflDex.symm, hVpKey,
    hO1, hO2, hO3, hO4, hTcb, hSwap, fun x hxLo hND hNP hNVp hNDT => hFr x hxLo (fun h => h.elim hND hNP) hNVp hNDT,
    fun hDTNat hDTNeD hDTNeP => hCr hDTNat fun x hx h => h.elim (not_inSpanNat_data_of_ne_acc hWf hP0 hRDT hRDex ndDT ndDex hDTNeD hDexLen x hx) (not_inSpanNat_data_of_ne_acc hWf hP0 hRDT hRPfl ndDT ndPfl hDTNeP hPflLen x hx)⟩

/-! ### Section 5: Op 20 (`handleSweepSurplus`) & Op 21 (`handleClaimReward`) -/

theorem op20_swap_or_general
    {input : Ptr} {s s' : SvmState} (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleSweepSurplus input s = .ok () s') :
    ∃ (n : UInt64) (dex feeVaultTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s feeVaultTok ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem feeVaultTok = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s (AccountView.ownerPtr feeVaultTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr feeVaultTok) = splTokenProgId ∧
      (∀ (percProgId dexKey vaultPdaKey : LeanSVM.Verify.Pubkey) (vaultBump : UInt8),
        PercolatorTCB percProgId dexKey vaultPdaKey vaultBump → s.callerProgramId = pubkeyToBytes percProgId →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey → s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        s.mem (vaultPda + ABI.accIsSignerOffset) = 0 → LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey) ∧
      (∀ dexKey vaultPdaKey, LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey → s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey → s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        Program.handleSweepSurplus input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } = .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpanNat vaultPda 253 x → ¬ inSpanNat feeVaultTok 253 x → s'.mem x = s.mem x) ∧
      (s.readU32 (AccountView.dataPtr feeVaultTok + 109) = 0 → feeVaultTok ≠ dex →
        UserSecurity.splBalance s feeVaultTok ≤ UserSecurity.splBalance s' feeVaultTok ∧
        (∀ x : UInt64, inSpanNat feeVaultTok 253 x → ¬ inSpan (AccountView.dataPtr feeVaultTok + 64) 8 x → s'.mem x = s.mem x)) := by
  have hSw : Sw (Program.handleSweepSurplus input) s s' () (fun h2 => Program.handleSweepSurplus input { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := fun _ h => h
  unfold Program.handleSweepSurplus at hCall hSw
  obtain ⟨⟨dex, caller, mint, vaultPda, feeVaultTok, tokProg, ix, progId⟩, h0, k, hSw⟩ := pp (Q := fun r => parseStrict6 input PErr.aliasedAccounts s = .ok r s) hSw (cfs_parseStrict6 (R := fun _ => False) input PErr.aliasedAccounts).1 (fun _ _ h => let hs := UserSecurity.parseStrict6_ok_pure h; ⟨hs ▸ h, hs⟩) hCall
  have ⟨ndDex, _, ndMint, ndVp, ndFV, ndTok⟩ := parseStrict6_nonDup h0
  obtain ⟨n, hP0, hRDex, _, hRMint, hRVp, hRFV, hRTok⟩ := UserSecurity.parseStrict6_reach h0
  obtain ⟨_, _, k, hSw⟩ := p_req hSw k; obtain ⟨_, _, k, hSw⟩ := p_sig hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k
  obtain ⟨_, _, k, hSw⟩ := p_wr hSw k; obtain ⟨_, ⟨hDexLen, _⟩, k, hSw⟩ := p_cm hSw k; obtain ⟨_, ⟨hVpKey, hTokKey⟩, k, hSw⟩ := p_dvm hSw k
  obtain ⟨_, _, k, hSw⟩ := p_keq hSw k; obtain ⟨_, hFVNeVpK, k, hSw⟩ := p_kne hSw k
  obtain ⟨_, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_req hSw k
  have ⟨_, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [dataPtr_toNat (a := dex) (by omega)]; rw [hDexLen] at hDexHi; omega
  let R20e : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex + DexOff.totalSurplus) 8 x ∨ inSpanNat (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x
  obtain ⟨_, p1, c1, p1C, sp1, m1, k, hSw⟩ := peel_cfs0 hSw ((cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.totalSurplus) (by have : DexOff.totalSurplus.toNat = 192 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).mono (fun _ => Or.inl) (Nat.le_refl _)) hSpHi k
  obtain ⟨_, p2, c2, p2C, sp2, m2, k, hSw⟩ := peel_cfs0 hSw ((cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.vaultBalance) (by have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).mono (fun _ => Or.inr) (Nat.le_refl _)) (by rw [sp1]; exact hSpHi) k
  obtain ⟨dec, _, k, hSw⟩ := p_u8 hSw k; obtain ⟨bump, _, k, hSw⟩ := p_u8 hSw k
  have ⟨hO1, hO2, hO3, hO4, hTcb, hSwap, hFr, hCr⟩ := signed_after_transfer (Rpre := inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat) (RpreE := R20e)
    hWf hP0 hRDex hRMint hRVp hRFV hRTok ndDex ndMint ndVp ndFV ndTok hTokKey (fun heq => hFVNeVpK (by rw [heq]; exact hVpKey))
    (c2.trans (c1.trans hCpi)) (p2C.trans p1C) (by rw [sp2, sp1]; omega) (by rw [sp2, sp1]; exact hSpHi)
    (fun x hx hNR => (m2 x hx hNR).trans (m1 x hx hNR)) (fun _ h => h.elim (fit_off8 hDNW (by decide)) (fit_off8 hDNW (by decide)))
    (fun a ha nda _ hx h => h.elim (not_off8_of_safe hWf hP0 ha hRDex nda ndDex hDexLen (by decide) (by decide) hx) (not_off8_of_safe hWf hP0 ha hRDex nda ndDex hDexLen (by decide) (by decide) hx))
    (cfs_log64 _ _ _ _ _) k hSw
  exact ⟨n, dex, feeVaultTok, vaultPda, ix, progId, hP0, hRDex, hRFV, hRVp, ndDex, ndFV, ndVp, hDexLen, hVpKey,
    hO1, hO2, hO3, hO4, hTcb, hSwap, hFr, fun hFVNat hFVNeD => hCr hFVNat (not_inSpanNat_data_of_ne_acc hWf hP0 hRFV hRDex ndFV ndDex hFVNeD hDexLen)⟩

theorem op21_swap_or_general
    {input : Ptr} {s s' : SvmState} (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleClaimReward input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt destTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧ UserSecurity.AccInTx n dex s destTok ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem destTok = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧ s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr mkt + MktOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s (AccountView.ownerPtr destTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr destTok) = splTokenProgId ∧
      (∀ (percProgId dexKey vaultPdaKey : LeanSVM.Verify.Pubkey) (vaultBump : UInt8),
        PercolatorTCB percProgId dexKey vaultPdaKey vaultBump → s.callerProgramId = pubkeyToBytes percProgId →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey → s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        s.mem (vaultPda + ABI.accIsSignerOffset) = 0 → LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey) ∧
      (∀ dexKey vaultPdaKey, LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey → s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey → s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        Program.handleClaimReward input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } = .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 x → ¬ inSpanNat vaultPda 253 x → ¬ inSpanNat destTok 253 x → s'.mem x = s.mem x) ∧
      (s.readU32 (AccountView.dataPtr destTok + 109) = 0 → destTok ≠ dex → destTok ≠ mkt →
        UserSecurity.splBalance s destTok ≤ UserSecurity.splBalance s' destTok ∧
        (∀ x : UInt64, inSpanNat destTok 253 x → ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x)) := by
  have hSw : Sw (Program.handleClaimReward input) s s' () (fun h2 => Program.handleClaimReward input { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := fun _ h => h
  unfold Program.handleClaimReward at hCall hSw
  obtain ⟨⟨dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix, progId⟩, h0, k, hSw⟩ := pp (Q := fun r => parseStrict7 input PErr.aliasedAccounts s = .ok r s) hSw (cfs_parseStrict7 (R := fun _ => False) input PErr.aliasedAccounts).1 (fun _ _ h => let hs := UserSecurity.parseStrict7_ok_pure h; ⟨hs ▸ h, hs⟩) hCall
  have ⟨ndDex, ndMkt, _, ndMint, ndVp, ndDT, ndTok⟩ := parseStrict7_nonDup h0
  obtain ⟨n, hP0, hRDex, hRMkt, _, hRMint, hRVp, hRDT, hRTok⟩ := UserSecurity.parseStrict7_reach h0
  obtain ⟨_, _, k, hSw⟩ := p_req hSw k; obtain ⟨_, _, k, hSw⟩ := p_sig hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k
  obtain ⟨_, _, k, hSw⟩ := p_wr hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k; obtain ⟨_, ⟨hDexLen, _⟩, k, hSw⟩ := p_cm hSw k; obtain ⟨_, ⟨hMktLen, _⟩, k, hSw⟩ := p_cm hSw k
  obtain ⟨_, hMktDex, k, hSw⟩ := p_keq hSw k; obtain ⟨_, ⟨hVpKey, hTokKey⟩, k, hSw⟩ := p_dvm hSw k; obtain ⟨_, hDTNeVpK, k, hSw⟩ := p_kne hSw k
  obtain ⟨_, _, k, hSw⟩ := p_piz hSw k; obtain ⟨_, _, k, hSw⟩ := p_req hSw k; obtain ⟨_, _, k, hSw⟩ := p_keq hSw k
  obtain ⟨_, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_req hSw k
  have ⟨_, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex; have ⟨_, hMktHi⟩ := (hWf n dex ix progId hP0).1 mkt hRMkt ndMkt
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [dataPtr_toNat (a := dex) (by omega)]; rw [hDexLen] at hDexHi; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [dataPtr_toNat (a := mkt) (by omega)]; rw [hMktLen] at hMktHi; omega
  let R21 : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 x
  let R21e : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 x ∨ inSpanNat (AccountView.dataPtr dex + DexOff.totalRewards) 8 x ∨ inSpanNat (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x
  obtain ⟨_, p1, c1, p1C, sp1, m1, k, hSw⟩ := peel_cfs0 hSw ((cfs_subU64At_exact (base := AccountView.dataPtr mkt) (off := MktOff.rewardAccrued) (by have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)).mono (fun _ => Or.inl) (Nat.le_refl _)) hSpHi k
  obtain ⟨_, p2, c2, p2C, sp2, m2, k, hSw⟩ := peel_cfs0 hSw ((cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.totalRewards) (by have : DexOff.totalRewards.toNat = 200 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).mono (fun _ h => Or.inr (Or.inl h)) (Nat.le_refl _)) (by rw [sp1]; exact hSpHi) k
  obtain ⟨_, p3, c3, p3C, sp3, m3, k, hSw⟩ := peel_cfs0 hSw ((cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.vaultBalance) (by have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).mono (fun _ h => Or.inr (Or.inr h)) (Nat.le_refl _)) (by rw [sp2, sp1]; exact hSpHi) k
  obtain ⟨dec, _, k, hSw⟩ := p_u8 hSw k; obtain ⟨bump, _, k, hSw⟩ := p_u8 hSw k
  have ⟨hO1, hO2, hO3, hO4, hTcb, hSwap, hFr, hCr⟩ := signed_after_transfer (Rpre := R21) (RpreE := R21e)
    hWf hP0 hRDex hRMint hRVp hRDT hRTok ndDex ndMint ndVp ndDT ndTok hTokKey (fun heq => hDTNeVpK (by rw [heq]; exact hVpKey))
    (c3.trans (c2.trans (c1.trans hCpi))) (p3C.trans (p2C.trans p1C)) (by rw [sp3, sp2, sp1]; omega) (by rw [sp3, sp2, sp1]; exact hSpHi)
    (fun x hx hNR => (m3 x hx hNR).trans ((m2 x hx hNR).trans (m1 x hx hNR)))
    (fun _ h => h.elim Or.inr fun h' => h'.elim (fun h2 => Or.inl (fit_off8 hDNW (by decide) h2)) (fun h3 => Or.inl (fit_off8 hDNW (by decide) h3)))
    (fun a ha nda _ hx h => h.elim (not_off8_of_safe hWf hP0 ha hRMkt nda ndMkt hMktLen (by decide) (by decide) hx) fun h' => h'.elim (not_off8_of_safe hWf hP0 ha hRDex nda ndDex hDexLen (by decide) (by decide) hx) (not_off8_of_safe hWf hP0 ha hRDex nda ndDex hDexLen (by decide) (by decide) hx))
    (cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_log64 _ _ _ _ _) k hSw
  exact ⟨n, dex, mkt, destTok, vaultPda, ix, progId, hP0, hRDex, hRMkt, hRDT, hRVp, ndDex, ndMkt, ndDT, ndVp, hDexLen, hMktLen, hMktDex.symm, hVpKey,
    hO1, hO2, hO3, hO4, hTcb, hSwap, fun x hxLo hND hNM hNVp hNDT => hFr x hxLo (fun h => h.elim hND hNM) hNVp hNDT,
    fun hDTNat hDTNeD hDTNeM => hCr hDTNat fun x hx h => h.elim (not_inSpanNat_data_of_ne_acc hWf hP0 hRDT hRDex ndDT ndDex hDTNeD hDexLen x hx) (fun h360 => not_inSpanNat_data_of_ne_acc hWf hP0 hRDT hRMkt ndDT ndMkt hDTNeM hMktLen x hx (fit_off8 hMNW (by decide) h360))⟩

end Percolator.Verify.ChainOpSplSwaps
