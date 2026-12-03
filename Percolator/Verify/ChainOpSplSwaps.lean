/-
  Percolator.Verify.ChainOpSplSwaps
  **CPI-Handler Swap & General `defaultCpiHandler` Frame Specs for All 7 SPL-Transferring Opcodes**
  (`Op 6 DepositCollateral`, `Op 7 WithdrawCollateral`, `Op 8 DepositInsurance`,
   `Op 9 WithdrawInsurance`, `Op 12 Liquidate`, `Op 20 SweepSurplus`, `Op 21 ClaimReward`):

  For every one of the 7 SPL-transferring opcodes under `defaultCpiHandler`:
    1. **Swap to `safeSplCpiHandler df.dexKey df.vaultPdaKey`** whenever the tx targets `df.dexKey`
       with a non-native SPL `vaultPda` (`is_native = 0`, and for PDA-signed ops `owner = df.vaultPdaKey`,
       `delOpt = 0`), immediately unlocking the existing `compiled_op*_spec` conservation / non-signer /
       insurance / receipt theorems with ZERO assumed CPI laws!
    2. **General `defaultCpiHandler` frame + authorization / PDA-seed uniqueness + non-native credit**
       when the tx targets ANY other / fake DEX (`dex.key ≠ df.dexKey`, including wrapped-SOL DEXes),
       proving every watched account (`df.dexKey, df.vaultTokKey, pKey, mKey, rKey`) is untouched or
       (for `df.vaultTokKey` as transfer destination) strictly non-decreasing in SPL balance!

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainOpFrames

namespace Percolator.Verify.ChainOpSplSwaps

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open Percolator
open Percolator.Program
open Percolator.Verify
open Percolator.Verify.ChainCpi
open Percolator.Verify.ChainDispatch
open Percolator.Verify.ChainSplCpi
open Percolator.Verify.ChainSplLaws
open Percolator.Verify.ChainOpSwap
open Percolator.Verify.ChainOpFrames

/-! ===========================================================================
    SECTION 1: SMALL POINTER & `nonAlias` HELPERS
    =========================================================================== -/

theorem keyPtr_toNat {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) :
    (AccountView.keyPtr a).toNat = a.toNat + 8 := by
  unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)]; rfl

theorem ownerPtr_toNat {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) :
    (AccountView.ownerPtr a).toNat = a.toNat + 40 := by
  unfold AccountView.ownerPtr; rw [u64_add_toNat_noWrap (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)]; rfl

theorem dataPtr_toNat {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) :
    (AccountView.dataPtr a).toNat = a.toNat + 88 := by
  unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl

theorem not_inSpanNat_data_of_ne_acc {s : SvmState} {input : Ptr} {n : UInt64}
    {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b)
    (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker) (hne : a ≠ b)
    {sz : UInt64} (hLen : s.readU64 (b + ABI.accDataLenOffset) = sz)
    (x : UInt64) (hx : inSpanNat a 253 x) :
    ¬ inSpanNat (AccountView.dataPtr b) sz.toNat x := by
  have ⟨_, hAHi⟩ := (hWf n acc0 ix progId hP0).1 a ha nda
  have ⟨_, hBHi⟩ := (hWf n acc0 ix progId hP0).1 b hb ndb
  have hDisj := ((hWf n acc0 ix progId hP0).2 a b ha hb nda ndb hne).2
  have hBD := dataPtr_toNat (a := b) (by omega)
  rw [hLen] at hDisj hBHi
  intro hin; unfold inSpanNat at hx hin; rw [hBD] at hin
  rcases hDisj with h1 | h2 <;> omega

theorem readPubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 32 ≤ 2 ^ 64)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat p 32 x → s1.mem x = s2.mem x) :
    LeanSVM.Verify.readPubkey s1 p = LeanSVM.Verify.readPubkey s2 p :=
  readPubkey_eq_of_memEqRange hHi fun x hx => by
    have hxN : inSpanNat p 32 x := by unfold inSpan at hx; unfold inSpanNat; have : (32 : UInt64).toNat = 32 := rfl; omega
    exact hMem x (by unfold inSpanNat at hxN; omega) hxN

theorem readU32_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 4 ≤ 2 ^ 64)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat p 4 x → s1.mem x = s2.mem x) :
    s1.readU32 p = s2.readU32 p :=
  readU32_eq_of_memEqRange hHi fun x hx => by
    have hxN : inSpanNat p 4 x := by unfold inSpan at hx; unfold inSpanNat; have : (4 : UInt64).toNat = 4 := rfl; omega
    exact hMem x (by unfold inSpanNat at hxN; omega) hxN

theorem splBalance_eq_of_mem_agree {s1 s2 : SvmState} {a : AccountView}
    (hLo : ACC_MEM_LO.toNat ≤ a.toNat) (hHi : a.toNat + 253 ≤ 2 ^ 64)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat a 253 x → s1.mem x = s2.mem x) :
    UserSecurity.splBalance s1 a = UserSecurity.splBalance s2 a := by
  unfold UserSecurity.splBalance
  have hD := dataPtr_toNat (a := a) (by omega)
  have h64 : (AccountView.dataPtr a + UserSecurity.SPL_TOKEN_AMOUNT_OFF).toNat = a.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by rw [hD]; have : UserSecurity.SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega), hD]; rfl
  exact congrArg UInt64.toNat (readU64_eq_of_memEqRange (by rw [h64]; omega) fun x hx => by
    have hxA : inSpanNat a 253 x := by unfold inSpan at hx; unfold inSpanNat; have h8 : (8 : UInt64).toNat = 8 := rfl; rw [h64, h8] at hx; omega
    exact hMem x (by unfold inSpanNat at hxA; omega) hxA)

theorem nonAlias_of_wf {s : SvmState} {input : Ptr} {n : UInt64}
    {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b)
    (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker) (hne : a ≠ b) :
    LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) ≠ LeanSVM.Verify.readPubkey s (AccountView.keyPtr b) ∧
    ((AccountView.dataPtr a).toNat + 129 ≤ (AccountView.dataPtr b).toNat + 64 ∨
     (AccountView.dataPtr b).toNat + 72 ≤ (AccountView.dataPtr a).toNat + 64) := by
  have ⟨_, hAHi⟩ := (hWf n acc0 ix progId hP0).1 a ha nda
  have ⟨_, hBHi⟩ := (hWf n acc0 ix progId hP0).1 b hb ndb
  have ⟨hK, hDisj⟩ := (hWf n acc0 ix progId hP0).2 a b ha hb nda ndb hne
  have hAD := dataPtr_toNat (a := a) (by omega)
  have hBD := dataPtr_toNat (a := b) (by omega)
  refine ⟨hK, ?_⟩
  rw [hAD, hBD]; rcases hDisj with h1 | h2
  · left; omega
  · right; omega

theorem nonAlias_of_wf_mem {s sM : SvmState} {input : Ptr} {n : UInt64}
    {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b)
    (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker) (hne : a ≠ b)
    (hKa : LeanSVM.Verify.readPubkey sM (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a))
    (hKb : LeanSVM.Verify.readPubkey sM (AccountView.keyPtr b) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr b)) :
    LeanSVM.Verify.readPubkey sM (AccountView.keyPtr a) ≠ LeanSVM.Verify.readPubkey sM (AccountView.keyPtr b) ∧
    ((AccountView.dataPtr a).toNat + 129 ≤ (AccountView.dataPtr b).toNat + 64 ∨
     (AccountView.dataPtr b).toNat + 72 ≤ (AccountView.dataPtr a).toNat + 64) := by
  have ⟨hK, hSp⟩ := nonAlias_of_wf hWf hP0 ha hb nda ndb hne
  rw [hKa, hKb]; exact ⟨hK, hSp⟩

theorem findOrAllocLegSlot_lt_max {pflData mktKey mid : Ptr} {s s' : SvmState} {slot : UInt64}
    (h : Program.findOrAllocLegSlot pflData mktKey mid s = .ok slot s') :
    slot.toNat < MAX_LEGS.toNat := by
  unfold Program.findOrAllocLegSlot at h
  obtain ⟨existing, s1, h1, k1⟩ := bind_ok_elim h
  by_cases hlt : existing < MAX_LEGS
  · simp only [hlt, ↓reduceIte] at k1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; cases k2
    exact UInt64.lt_iff_toNat_lt.mp hlt
  · simp only [hlt, ↓reduceIte] at k1
    obtain ⟨_, s2, _, k2⟩ := bind_ok_elim k1
    obtain ⟨empty, s3, _, k3⟩ := bind_ok_elim k2
    obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3
    have ⟨hB, _⟩ := UserSecurity.require_ok_elim h4
    have hEmpLt : empty.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hB)
    obtain ⟨_, _, _, k4⟩ := bind_ok_elim k4; obtain ⟨_, _, _, k4⟩ := bind_ok_elim k4
    obtain ⟨_, _, _, k4⟩ := bind_ok_elim k4; obtain ⟨_, _, _, k4⟩ := bind_ok_elim k4
    obtain ⟨_, _, _, k4⟩ := bind_ok_elim k4; obtain ⟨_, _, _, k4⟩ := bind_ok_elim k4
    obtain ⟨_, _, _, k4⟩ := bind_ok_elim k4; obtain ⟨_, _, _, k4⟩ := bind_ok_elim k4
    obtain ⟨_, _, _, k4⟩ := bind_ok_elim k4; obtain ⟨_, _, _, k4⟩ := bind_ok_elim k4
    obtain ⟨_, _, _, k4⟩ := bind_ok_elim k4; obtain ⟨_, _, _, k4⟩ := bind_ok_elim k4
    cases k4; exact hEmpLt

private theorem parseStrict6_nonDup {input err : UInt64} {a0 a1 a2 a3 a4 a5 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict6 input err s = .ok (a0, a1, a2, a3, a4, a5, ix, progId) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker ∧
    s.mem a3 = ABI.nonDupMarker ∧ s.mem a4 = ABI.nonDupMarker ∧ s.mem a5 = ABI.nonDupMarker := by
  unfold parseStrict6 at h
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, s1, _, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨nd0, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨nd1, rfl⟩
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [AccountView.requireNonDup_ok_iff] at h4; rcases h4 with ⟨nd2, rfl⟩
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [AccountView.requireNonDup_ok_iff] at h5; rcases h5 with ⟨nd3, rfl⟩
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [AccountView.requireNonDup_ok_iff] at h6; rcases h6 with ⟨nd4, rfl⟩
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [AccountView.requireNonDup_ok_iff] at h7; rcases h7 with ⟨nd5, rfl⟩
  cases k7; exact ⟨nd0, nd1, nd2, nd3, nd4, nd5⟩

private theorem parseStrict7_nonDup {input err : UInt64} {a0 a1 a2 a3 a4 a5 a6 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict7 input err s = .ok (a0, a1, a2, a3, a4, a5, a6, ix, progId) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker ∧
    s.mem a3 = ABI.nonDupMarker ∧ s.mem a4 = ABI.nonDupMarker ∧ s.mem a5 = ABI.nonDupMarker ∧
    s.mem a6 = ABI.nonDupMarker := by
  unfold parseStrict7 at h
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, s1, _, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨nd0, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨nd1, rfl⟩
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [AccountView.requireNonDup_ok_iff] at h4; rcases h4 with ⟨nd2, rfl⟩
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [AccountView.requireNonDup_ok_iff] at h5; rcases h5 with ⟨nd3, rfl⟩
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [AccountView.requireNonDup_ok_iff] at h6; rcases h6 with ⟨nd4, rfl⟩
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [AccountView.requireNonDup_ok_iff] at h7; rcases h7 with ⟨nd5, rfl⟩
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [AccountView.requireNonDup_ok_iff] at h8; rcases h8 with ⟨nd6, rfl⟩
  cases k8; exact ⟨nd0, nd1, nd2, nd3, nd4, nd5, nd6⟩

private theorem parseStrict8_nonDup {input err : UInt64} {a0 a1 a2 a3 a4 a5 a6 a7 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict8 input err s = .ok (a0, a1, a2, a3, a4, a5, a6, a7, ix, progId) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker ∧
    s.mem a3 = ABI.nonDupMarker ∧ s.mem a4 = ABI.nonDupMarker ∧ s.mem a5 = ABI.nonDupMarker ∧
    s.mem a6 = ABI.nonDupMarker ∧ s.mem a7 = ABI.nonDupMarker := by
  unfold parseStrict8 at h
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, s1, _, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨nd0, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨nd1, rfl⟩
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [AccountView.requireNonDup_ok_iff] at h4; rcases h4 with ⟨nd2, rfl⟩
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [AccountView.requireNonDup_ok_iff] at h5; rcases h5 with ⟨nd3, rfl⟩
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [AccountView.requireNonDup_ok_iff] at h6; rcases h6 with ⟨nd4, rfl⟩
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [AccountView.requireNonDup_ok_iff] at h7; rcases h7 with ⟨nd5, rfl⟩
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [AccountView.requireNonDup_ok_iff] at h8; rcases h8 with ⟨nd6, rfl⟩
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; rw [AccountView.requireNonDup_ok_iff] at h9; rcases h9 with ⟨nd7, rfl⟩
  cases k9; exact ⟨nd0, nd1, nd2, nd3, nd4, nd5, nd6, nd7⟩

theorem perc_requireNonDup_ok {a : AccountView} {s s' : SvmState}
    (h : Program.requireNonDup a s = .ok () s') : s.mem a = ABI.nonDupMarker ∧ s' = s := by
  unfold Program.requireNonDup rawLoadU8 SolanaM.require at h
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.fail, SvmState.readU8] at h
  by_cases hb : (s.mem a == ABI.nonDupMarker) = true
  · simp only [hb, ↓reduceIte] at h; cases h; exact ⟨beq_iff_eq.mp hb, rfl⟩
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem requireKeyEq_ok {a b err : Ptr} {s s' : SvmState}
    (h : Program.requireKeyEq a b err s = .ok () s') :
    s' = s ∧ LeanSVM.Verify.readPubkey s a = LeanSVM.Verify.readPubkey s b := by
  have ⟨hs', hUs⟩ := UserSecurity.requireKeyEq_ok_pure h
  subst hs'; refine ⟨rfl, toUsPubkey_inj ?_⟩
  rw [← usReadPubkey_eq, ← usReadPubkey_eq]; exact hUs

theorem requireKeyNe_ok {a b err : Ptr} {s s' : SvmState}
    (h : Program.requireKeyNe a b err s = .ok () s') :
    s' = s ∧ LeanSVM.Verify.readPubkey s a ≠ LeanSVM.Verify.readPubkey s b := by
  have ⟨hs', hUs⟩ := UserSecurity.requireKeyNe_ok_pure h
  subst hs'; refine ⟨rfl, fun hEq => hUs ?_⟩
  rw [usReadPubkey_eq, usReadPubkey_eq, hEq]

theorem checkDexVaultAndMint_ok {dData : Ptr} {mint vaultPda tokProg : AccountView} {s s' : SvmState}
    (h : Program.checkDexVaultAndMint dData mint vaultPda tokProg s = .ok () s') :
    s' = s ∧
    LeanSVM.Verify.readPubkey s (AccountView.keyPtr mint) = LeanSVM.Verify.readPubkey s (dData + DexOff.quoteMint) ∧
    LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (dData + DexOff.vaultPda) ∧
    LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId := by
  unfold Program.checkDexVaultAndMint at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.rawLoadU8_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.require_ok_elim h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, _⟩ := UserSecurity.rawLoadU8_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, _⟩ := UserSecurity.require_ok_elim h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, _⟩ := UserSecurity.rawLoadU8_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, _⟩ := UserSecurity.require_ok_elim h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6
  have ⟨hs7, hTokUs⟩ := UserSecurity.percCheckTokenProg_ok_pure h7; subst s7
  have hTok : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId := by
    apply toUsPubkey_inj; rw [← usReadPubkey_eq, ← usSplTokenProgId_eq]; exact hTokUs
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hM⟩ := requireKeyEq_ok h8; subst s8
  have ⟨hs', hV⟩ := requireKeyEq_ok k8; subst s'
  exact ⟨rfl, hM, hV, hTok⟩

theorem bind_ok_intro {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    {a : α} {b : β} {s1 s2 s3 : SvmState}
    (hm : m s1 = .ok a s2) (hk : k a s2 = .ok b s3) :
    (m >>= k) s1 = .ok b s3 := by
  change SolanaM.bind m k s1 = .ok b s3; unfold SolanaM.bind; rw [hm]; exact hk

theorem cfs_subU64At_exact {base off amt : UInt64}
    (hNW : base.toNat + off.toNat + 8 ≤ 2 ^ 64) :
    CpiFreeSpec (inSpanNat (base + off) 8) 0 (Program.subU64At base off amt) := by
  unfold Program.subU64At
  apply cfs_bind0 (cfs_loadU64 _ _); intro v
  apply cfs_bind0 (cfs_checkedSub64 _ _ _); intro nv
  exact cfs_rawStoreU64 (base + off) nv (by rw [u64_add_toNat_noWrap (by omega)]; omega) (fun _ _ h => h)

theorem defaultCpi_tokenTransferCheckedSigned_hdr_preserved
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokHi : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcHi : src.toNat + 253 ≤ 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 ≤ 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstHi : dst.toNat + 253 ≤ 2 ^ 64)
    (hPdaLo : ACC_MEM_LO.toNat ≤ pda.toNat) (hPdaHi : pda.toNat + 88 ≤ 2 ^ 64)
    (hTokProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId)
    (hCall : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + 72) 8 x →
      ¬ inSpan (dst + 72) 8 x →
      s'.mem x = s.mem x := by
  obtain ⟨sMid, _, hMidCpi, _, _, _, hInvoke, _, hDec⟩ :=
    tokenTransferCheckedSigned_decode tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s s' hCall
  have hSub : (s.stackSp - 448).toNat = s.stackSp.toNat - 448 :=
    u64_sub_toNat_noWrap (by have : (448 : UInt64).toNat = 448 := rfl; omega)
  have hSM : STACK_MEM_HI.toNat + 552 ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨_, _, hSignLen1, hMemAcc, hProgKey, _, _, _, hDLen, hOp12, _, _, _, _, _, _, _, _, _, _, _, hInfosFn⟩ := hDec (by omega)
  rw [hSignLen1] at hInvoke
  have hInfos := hInfosFn hSrcLo (by omega) hMintLo hMintHi hDstLo (by omega) hPdaLo hPdaHi
  obtain ⟨_, _, _, propMem, hPropCall, _, _, _, _, hMem'⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hInvoke
  rw [hMidCpi, hCpi] at hPropCall
  let inv := decodeCpiInvocation sMid.mem (s.stackSp - 448) (s.stackSp - 448 + 104) 4 (s.stackSp - 104 + 88) 1
    sMid.callerProgramId sMid.txDataAllocated
  have hKTok : (AccountView.keyPtr tokProg).toNat = tokProg.toNat + 8 := by
    unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)]; rfl
  have hDSrc := dataPtr_toNat (a := src) (by omega)
  have hDDst := dataPtr_toNat (a := dst) (by omega)
  have hTokInv : isSplTokenV1Inv sMid.mem inv := by
    apply isSplTokenV1Inv_of_readPubkey sMid inv
    have hKMid : LeanSVM.Verify.readPubkey sMid (AccountView.keyPtr tokProg) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) :=
      readPubkey_eq_of_mem_agree
        (by rw [hKTok]; exact Nat.le_trans hTokLo (Nat.le_add_right _ _))
        (by rw [hKTok, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (show 8 + 32 ≤ 88 by decide) tokProg.toNat) hTokHi)
        (fun x hxLo _ => hMemAcc x hxLo)
    rw [hProgKey, hKMid]; exact hTokProg
  have hGen := defaultCpiHandler_splTransferChecked_general_frame sMid.mem propMem inv _ _ _ _ [] hTokInv
    (by rw [hDLen]; decide) hOp12 hInfos hPropCall
    (by dsimp only; rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (64 : UInt64).toNat = 64 := rfl; omega)]; have : (64 : UInt64).toNat = 64 := rfl; omega)
    (by dsimp only; rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (64 : UInt64).toNat = 64 := rfl; omega)]; have : (64 : UInt64).toNat = 64 := rfl; omega)
    (by dsimp only; change (src + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
    (by dsimp only; change (dst + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
  intro x hxLo h1 h2 h3 h4
  rw [hMem' x, hGen.2.2 x h1 h2 h3 h4]; split <;> exact hMemAcc x hxLo

theorem legPtrAt_in_pfl_op12 {pflData idx : Ptr}
    (hNW : pflData.toNat + PflOff.size.toNat < 2 ^ 64) (hIdx : idx.toNat < MAX_LEGS.toNat) :
    (Program.legPtrAt pflData idx).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 ∧
    (∀ x, inSpanNat (Program.legPtrAt pflData idx) PflOff.legStride.toNat x → inSpanNat pflData PflOff.size.toNat x) := by
  have hM : MAX_LEGS.toNat = 8 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl
  have hS : PflOff.legStride.toNat = 104 := rfl; have hSz : PflOff.size.toNat = 976 := rfl
  have hMul : (idx * PflOff.legStride).toNat = idx.toNat * 104 := by
    rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
  have h1 : (pflData + PflOff.headerSize).toNat = pflData.toNat + 144 := u64_add_toNat_noWrap (by omega)
  have h2 : (Program.legPtrAt pflData idx).toNat = pflData.toNat + 144 + idx.toNat * 104 := by
    unfold Program.legPtrAt; rw [u64_add_toNat_noWrap (by rw [h1, hMul]; omega), h1, hMul]
  refine ⟨by rw [hS, h2]; omega, fun x hx => ?_⟩
  unfold inSpanNat at hx ⊢; rw [hS, h2] at hx; rw [hSz]; exact ⟨by omega, by omega⟩

/-! ===========================================================================
    SECTION 2: OP 6 (`handleDepositCollateral`)
    =========================================================================== -/

theorem op6_swap_or_general
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hCall : Program.handleDepositCollateral input s = .ok () s') :
    ∃ (n : UInt64) (dex pfl owner ownerTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s pfl ∧
      UserSecurity.AccInTx n dex s owner ∧ UserSecurity.AccInTx n dex s ownerTok ∧
      UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧
      s.mem owner = ABI.nonDupMarker ∧ s.mem ownerTok = ABI.nonDupMarker ∧
      s.mem vaultPda = ABI.nonDupMarker ∧
      s.mem (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr pfl + PflOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr ownerTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr ownerTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      (LeanSVM.Verify.readPubkey s (AccountView.dataPtr ownerTok + 32) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr owner) ∨
        s.readU32 (AccountView.dataPtr ownerTok + 72) = 1) ∧
      (∀ dexKey vaultPdaKey, s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        Program.handleDepositCollateral input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } =
          .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x →
        ¬ inSpanNat ownerTok 253 x →
        ¬ inSpanNat vaultPda 253 x →
        s'.mem x = s.mem x) ∧
      (s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        vaultPda ≠ dex → vaultPda ≠ pfl →
        UserSecurity.splBalance s vaultPda ≤ UserSecurity.splBalance s' vaultPda ∧
        (∀ x : UInt64, inSpanNat vaultPda 253 x →
          ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x → s'.mem x = s.mem x)) := by
  have hCall0 := hCall
  unfold Program.handleDepositCollateral at hCall
  obtain ⟨⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have hs0 := UserSecurity.parseStrict7_ok_pure h0; subst s0
  have ⟨ndDex, ndPfl, ndOwn, ndOT, ndMint, ndVp, ndTok⟩ := parseStrict7_nonDup h0
  obtain ⟨n, hP0, hRDex, hRPfl, hROwn, hROT, hRMint, hRVp, hRTok⟩ := UserSecurity.parseStrict7_reach h0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hOwnSig⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, _, hPflLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hPflDex⟩ := requireKeyEq_ok h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, _, hVpKey, hTokKey⟩ := checkDexVaultAndMint_ok h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hOTNeVpK⟩ := requireKeyNe_ok h9; subst s9
  obtain ⟨amt, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, _⟩ := UserSecurity.require_ok_elim h11; subst s11
  obtain ⟨dec, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h12; subst s12
  obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim k12
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hPflLo, hPflHi⟩ := (hWf n dex ix progId hP0).1 pfl hRPfl ndPfl
  have ⟨hOwnLo, hOwnHi⟩ := (hWf n dex ix progId hP0).1 owner hROwn ndOwn
  have ⟨hOTLo, hOTHi⟩ := (hWf n dex ix progId hP0).1 ownerTok hROT ndOT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hOTNeVp : ownerTok ≠ vaultPda := fun heq => hOTNeVpK (by rw [heq])
  have hGen := defaultCpi_tokenTransferChecked_general_ok tokProg ownerTok mint vaultPda owner amt dec s sX
    hCpi (by omega) hSpHi hTokLo (by omega) hOTLo (by omega) hMintLo (by omega) hVpLo (by omega) hOwnLo (by omega) hTokKey hX
  have hSub376 : (s.stackSp - 376).toNat = s.stackSp.toNat - 376 :=
    u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
  let R6 : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x
  have hDD := dataPtr_toNat (a := dex) (by omega)
  have hPD := dataPtr_toNat (a := pfl) (by omega)
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat ≤ 2 ^ 64 := by rw [hPD]; rw [hPflLen] at hPflHi; omega
  have hSuf : CpiFreeSpec R6 0 (do
      addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
      addU64At (AccountView.dataPtr dex) DexOff.totalCapital amt
      addU64At (AccountView.dataPtr pfl) PflOff.capital      amt
      log64 EvtTag.deposit (← loadU64 (AccountView.dataPtr pfl) PflOff.portfolioId) amt (← loadU64 (AccountView.dataPtr pfl) PflOff.capital) 0) := by
    apply cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)); intro _
    apply cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)); intro _
    apply cfs_bind0 (cfs_addU64At_in (sz := PflOff.size.toNat) hPNW (by decide) (fun _ h => Or.inr h)); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _
    exact cfs_log64 _ _ _ _ _
  have ⟨_, _, _, _, hSufM⟩ := hSuf.2 sX () s' (Nat.zero_le _) (by rw [hGen.2.2.1, hSub376]; omega) kX
  have ⟨hOTOwnX, hVpOwnX, _⟩ := defaultCpi_tokenTransferChecked_post_owners tokProg ownerTok mint vaultPda owner amt dec s sX
    hCpi (by omega) hSpHi hTokLo (by omega) hOTLo (by omega) hMintLo (by omega) hVpLo (by omega) hOwnLo (by omega) hTokKey
    (fun hne => (((hWf n dex ix progId hP0).2 ownerTok vaultPda hROT hRVp ndOT ndVp hne).2).elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 10240) h)) (fun h => Or.inr (Nat.le_trans (Nat.le_add_right _ 10240) h))) hX
  have hPostOwn6 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) := fun a ha nda => by
    have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
    have hAO := ownerPtr_toNat (a := a) (by omega)
    exact readPubkey_eq_of_mem_agree (by rw [hAO]; omega) (by rw [hAO]; omega) fun x hxLo hx =>
      hSufM x hxLo fun hIn => by
        unfold inSpanNat at hx; rw [hAO] at hx
        rcases hIn with hD | hP
        · unfold inSpanNat at hD; rw [hDD] at hD
          by_cases heq : a = dex
          · subst heq; omega
          · have hDisj := ((hWf n dex ix progId hP0).2 a dex ha hRDex nda ndDex heq).2; rw [hDexLen] at hDisj; rcases hDisj with d | d <;> omega
        · unfold inSpanNat at hP; rw [hPD] at hP
          by_cases heq : a = pfl
          · subst heq; omega
          · have hDisj := ((hWf n dex ix progId hP0).2 a pfl ha hRPfl nda ndPfl heq).2; rw [hPflLen] at hDisj; rcases hDisj with d | d <;> omega
  refine ⟨n, dex, pfl, owner, ownerTok, vaultPda, ix, progId, hP0,
    hRDex, hRPfl, hROwn, hROT, hRVp, ndDex, ndPfl, ndOwn, ndOT, ndVp, hOwnSig, hDexLen, hPflLen, hPflDex.symm, hVpKey,
    hGen.2.2.2.1, hGen.2.2.2.2.1, (hPostOwn6 ownerTok hROT ndOT).trans hOTOwnX, (hPostOwn6 vaultPda hRVp ndVp).trans hVpOwnX, hGen.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro dexKey vaultPdaKey hVpNat
    have hOTNat : s.readU32 (AccountView.dataPtr ownerTok + 109) = 0 := hGen.2.2.2.2.2.2.2.2.1.mpr hVpNat
    -- Direct step-by-step replay on `{ s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }`:
    let hCpi2 := safeSplCpiHandler dexKey vaultPdaKey
    change Program.handleDepositCollateral input { s with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 }
    have hX2 := tokenTransferChecked_swap_to_safe dexKey vaultPdaKey tokProg ownerTok mint vaultPda owner amt dec s sX
      hCpi (by omega) hSpHi hTokLo (by omega) hOTLo (by omega) hMintLo (by omega) hVpLo (by omega) hOwnLo (by omega)
      hTokKey hOTNat hVpNat (fun hne => nonAlias_of_wf hWf hP0 hROT hRVp ndOT ndVp hne) hX
    have hX2' : CPI.tokenTransferChecked tokProg ownerTok mint vaultPda owner amt dec { s with cpiHandler := hCpi2 } =
        .ok () { sX with cpiHandler := hCpi2 } := hX2
    have hSuf2 := hSuf.1 hCpi2 sX s' () kX
    unfold Program.handleDepositCollateral
    refine bind_ok_intro ((cfs_parseStrict7 (R := fun _ => False) input PErr.aliasedAccounts).1 hCpi2 s s _ h0) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h1) ?_
    refine bind_ok_intro ((cfs_requireSigner (R := fun _ => False) owner).1 hCpi2 s s () h2) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) dex).1 hCpi2 s s () h3) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) pfl).1 hCpi2 s s () h4) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) dex progId DexOff.size MAGIC_DEX).1 hCpi2 s s () h5) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) pfl progId PflOff.size MAGIC_PORTFOLIO).1 hCpi2 s s () h6) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () h7) ?_
    refine bind_ok_intro ((cfs_checkDexVaultAndMint (R := fun _ => False) _ _ _ _).1 hCpi2 s s () h8) ?_
    refine bind_ok_intro ((cfs_requireKeyNe (R := fun _ => False) _ _ _).1 hCpi2 s s () h9) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s amt h10) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h11) ?_
    refine bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 s s dec h12) ?_
    exact bind_ok_intro hX2' hSuf2
  · intro x hxLo hND hNP hNOT hNVp
    rw [hSufM x hxLo (fun h => h.elim hND hNP), hGen.2.2.2.2.2.2.2.1 x hxLo hNOT hNVp]
  · intro hVpNat hVpNeD hVpNeP
    have ⟨hBalLe, hVpM⟩ := hGen.2.2.2.2.2.2.2.2.2 hVpNat (fun hne => nonAlias_of_wf hWf hP0 hROT hRVp ndOT ndVp hne)
    have hNotR6 : ∀ x, inSpanNat vaultPda 253 x → ¬ R6 x := fun x hx hIn =>
      hIn.elim (not_inSpanNat_data_of_ne_acc hWf hP0 hRVp hRDex ndVp ndDex hVpNeD hDexLen x hx)
               (not_inSpanNat_data_of_ne_acc hWf hP0 hRVp hRPfl ndVp ndPfl hVpNeP hPflLen x hx)
    have hBalEq : UserSecurity.splBalance s' vaultPda = UserSecurity.splBalance sX vaultPda :=
      splBalance_eq_of_mem_agree hVpLo (by omega) fun x hxLo hxVp => hSufM x hxLo (hNotR6 x hxVp)
    have hNotOT : ∀ x, inSpanNat vaultPda 253 x → ¬ inSpanNat ownerTok 253 x := fun x hxV hxO => by
      have hDisj := ((hWf n dex ix progId hP0).2 vaultPda ownerTok hRVp hROT ndVp ndOT hOTNeVp.symm).2
      unfold inSpanNat at hxV hxO; rcases hDisj with h1 | h2 <;> omega
    refine ⟨by rw [hBalEq]; exact hBalLe, fun x hxVp hNotAmt => ?_⟩
    rw [hSufM x (by unfold inSpanNat at hxVp; omega) (hNotR6 x hxVp),
        hVpM x hxVp hNotAmt (Or.inr (hNotOT x hxVp))]

/-! ===========================================================================
    SECTION 3: OP 7 (`handleWithdrawCollateral`)
    =========================================================================== -/

theorem op7_swap_or_general
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hCall : Program.handleWithdrawCollateral input s = .ok () s') :
    ∃ (n : UInt64) (dex pfl destTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s pfl ∧
      UserSecurity.AccInTx n dex s destTok ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧
      s.mem destTok = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr pfl + PflOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr destTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr destTok) = splTokenProgId ∧
      (∀ (percProgId dexKey vaultPdaKey : LeanSVM.Verify.Pubkey) (vaultBump : UInt8),
        PercolatorTCB percProgId dexKey vaultPdaKey vaultBump →
        s.callerProgramId = pubkeyToBytes percProgId →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey →
        s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        s.mem (vaultPda + ABI.accIsSignerOffset) = 0 →
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey) ∧
      (∀ dexKey vaultPdaKey,
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey →
        s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey →
        s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        Program.handleWithdrawCollateral input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } =
          .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x →
        ¬ inSpanNat vaultPda 253 x →
        ¬ inSpanNat destTok 253 x →
        s'.mem x = s.mem x) ∧
      (s.readU32 (AccountView.dataPtr destTok + 109) = 0 →
        destTok ≠ dex → destTok ≠ pfl →
        UserSecurity.splBalance s destTok ≤ UserSecurity.splBalance s' destTok ∧
        (∀ x : UInt64, inSpanNat destTok 253 x →
          ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x)) := by
  unfold Program.handleWithdrawCollateral at hCall
  obtain ⟨⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have hs0 := UserSecurity.parseStrict7_ok_pure h0; subst s0
  have ⟨ndDex, ndPfl, _, ndDT, ndMint, ndVp, ndTok⟩ := parseStrict7_nonDup h0
  obtain ⟨n, hP0, hRDex, hRPfl, _, hRDT, hRMint, hRVp, hRTok⟩ := UserSecurity.parseStrict7_reach h0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, _, hPflLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hPflDex⟩ := requireKeyEq_ok h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, _⟩ := requireKeyEq_ok h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, _, hVpKey, hTokKey⟩ := checkDexVaultAndMint_ok h9; subst s9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hDTNeVpK⟩ := requireKeyNe_ok h10; subst s10
  obtain ⟨amt, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, _⟩ := UserSecurity.require_ok_elim h12; subst s12
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hPflLo, hPflHi⟩ := (hWf n dex ix progId hP0).1 pfl hRPfl ndPfl
  have ⟨hDTLo, hDTHi⟩ := (hWf n dex ix progId hP0).1 destTok hRDT ndDT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hDD := dataPtr_toNat (a := dex) (by omega)
  have hPD := dataPtr_toNat (a := pfl) (by omega)
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat ≤ 2 ^ 64 := by rw [hPD]; rw [hPflLen] at hPflHi; omega
  let R7 : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x
  -- Peel `CpiFreeSpec` prefix down to `tokenTransferCheckedSigned`:
  obtain ⟨curSlot, p1, hp1, k12⟩ := bind_ok_elim k12
  have ⟨hC1, hP1, hLe1, hDr1, hM1⟩ := (cfs_getClockSlot (R := R7)).2 s curSlot p1 (by omega) hSpHi hp1
  obtain ⟨nAccs, p2, hp2, k12⟩ := bind_ok_elim k12
  have ⟨hC2, hP2, hLe2, hDr2, hM2⟩ := (cfs_numAccounts (R := R7) input).2 p1 nAccs p2 (Nat.zero_le _) (Nat.le_trans hLe1 hSpHi) hp2
  let trailCnt := if nAccs > 7 then nAccs - 7 else 0
  have hPeelTrail : ∀ (jp : Ptr → SolanaM Unit),
      (if trailCnt > 0 then (AccountView.nextCursor tokProg >>= jp) else (pure 0 >>= jp)) p2 = .ok () s' →
      ∃ trailStart : Ptr, jp trailStart p2 = .ok () s' ∧
        (∀ h2, jp trailStart { p2 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } →
          (if trailCnt > 0 then (AccountView.nextCursor tokProg >>= jp) else (pure 0 >>= jp)) { p2 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := by
    intro jp hIf
    by_cases hPos : trailCnt > 0
    · simp only [hPos, ↓reduceIte] at hIf
      obtain ⟨ts, p3, hp3, kJp⟩ := bind_ok_elim hIf
      have _ := UserSecurity.nextCursor_ok_pure hp3; subst p3
      refine ⟨ts, kJp, fun h2 hJp2 => ?_⟩
      simp only [hPos, ↓reduceIte, Bind.bind, SolanaM.bind, (cfs_nextCursor (R := fun _ => False) tokProg).1 h2 p2 p2 ts hp3]
      exact hJp2
    · simp only [hPos, ↓reduceIte] at hIf
      obtain ⟨ts, p3, hp3, kJp⟩ := bind_ok_elim hIf
      cases hp3
      refine ⟨0, kJp, fun h2 hJp2 => ?_⟩
      simp only [hPos, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]; exact hJp2
  obtain ⟨trailStart, k12, hSwapTr⟩ := hPeelTrail _ k12
  obtain ⟨freshCtx, p4, hp4, k12⟩ := bind_ok_elim k12
  have hAl40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have ⟨hCtxEq, hp4Eq⟩ : freshCtx = p2.stackSp - 40 ∧ p4 = { p2 with stackSp := p2.stackSp - 40 } := by
    unfold stackAlloc rawStackAlloc at hp4; rw [hAl40] at hp4; cases hp4; exact ⟨rfl, rfl⟩
  have hSp2Hi : p2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hLe2 (Nat.le_trans hLe1 hSpHi)
  have hSp2Lo : 1900 ≤ p2.stackSp.toNat := by omega
  have hSub40 : (p2.stackSp - 40).toNat = p2.stackSp.toNat - 40 :=
    u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hC4 : p4.cpiHandler = p2.cpiHandler := by rw [hp4Eq]
  have hP4 : p4.callerProgramId = p2.callerProgramId := by rw [hp4Eq]
  have hLe4 : p4.stackSp.toNat ≤ p2.stackSp.toNat := by rw [hp4Eq]; dsimp only; rw [hSub40]; omega
  have hDr4 : p2.stackSp.toNat - 40 ≤ p4.stackSp.toNat := by rw [hp4Eq]; dsimp only; rw [hSub40]; omega
  have hM4 : ∀ x, p4.mem x = p2.mem x := fun _ => by rw [hp4Eq]
  have hSp4Hi : p4.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hLe4 hSp2Hi
  have hCtxSp : freshCtx = p4.stackSp := by rw [hCtxEq, hp4Eq]
  have hSM : STACK_MEM_HI.toNat + 1024 < ACC_MEM_LO.toNat := by decide
  have hStOff : ∀ (off v : UInt64), off.toNat + 8 ≤ 40 →
      CpiFreeSpec R7 0 (storeU64 freshCtx off v) := fun off v hf =>
    cfs_storeU64_stack (base := freshCtx) (off := off) (v := v) (by rw [hCtxSp]; omega)
  obtain ⟨_, p5, hp5, k12⟩ := bind_ok_elim k12; have hF5 := (hStOff 0 progId (by decide)).2 p4 () p5 (Nat.zero_le _) hSp4Hi hp5
  obtain ⟨_, p6, hp6, k12⟩ := bind_ok_elim k12; have hF6 := (hStOff 8 0 (by decide)).2 p5 () p6 (Nat.zero_le _) (Nat.le_trans hF5.2.2.1 hSp4Hi) hp6
  obtain ⟨_, p7, hp7, k12⟩ := bind_ok_elim k12; have hF7 := (hStOff 16 0 (by decide)).2 p6 () p7 (Nat.zero_le _) (Nat.le_trans hF6.2.2.1 (Nat.le_trans hF5.2.2.1 hSp4Hi)) hp7
  obtain ⟨_, p8, hp8, k12⟩ := bind_ok_elim k12; have hF8 := (hStOff 24 trailStart (by decide)).2 p7 () p8 (Nat.zero_le _) (Nat.le_trans hF7.2.2.1 (Nat.le_trans hF6.2.2.1 (Nat.le_trans hF5.2.2.1 hSp4Hi))) hp8
  obtain ⟨_, p9, hp9, k12⟩ := bind_ok_elim k12; have hF9 := (hStOff 32 _ (by decide)).2 p8 () p9 (Nat.zero_le _) (Nat.le_trans hF8.2.2.1 (Nat.le_trans hF7.2.2.1 (Nat.le_trans hF6.2.2.1 (Nat.le_trans hF5.2.2.1 hSp4Hi)))) hp9
  have hSp9Hi : p9.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF9.2.2.1 (Nat.le_trans hF8.2.2.1 (Nat.le_trans hF7.2.2.1 (Nat.le_trans hF6.2.2.1 (Nat.le_trans hF5.2.2.1 hSp4Hi))))
  obtain ⟨_, p10, hp10, k12⟩ := bind_ok_elim k12
  have hF10 := (cfs_checkAllLegsFreshLoop (R := R7) (AccountView.dataPtr pfl) freshCtx curSlot true 8 0 (by decide)).2 p9 () p10 (by omega) hSp9Hi hp10
  have hSp10Hi : p10.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF10.2.2.1 hSp9Hi
  obtain ⟨freeCap, p11, hp11, k12⟩ := bind_ok_elim k12; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hp11; subst p11
  obtain ⟨remFree, p12, hp12, k12⟩ := bind_ok_elim k12; have ⟨_, _, _, _⟩ := UserSecurity.checkedSub64_ok_pure hp12; subst p12
  obtain ⟨lMm, p13, hp13, k12⟩ := bind_ok_elim k12; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hp13; subst p13
  obtain ⟨totCap, p14, hp14, k12⟩ := bind_ok_elim k12; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure hp14; subst p14
  obtain ⟨tIm, p15, hp15, k12⟩ := bind_ok_elim k12; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hp15; subst p15
  obtain ⟨_, p16, hp16, k12⟩ := bind_ok_elim k12; have ⟨_, _⟩ := UserSecurity.require_ok_elim hp16; subst p16
  obtain ⟨_, p17, hp17, k12⟩ := bind_ok_elim k12
  have hF17 := (cfs_storeU64_in (R := R7) (sz := PflOff.size.toNat) hPNW (by decide) (fun _ h => Or.inr h)).2 p10 () p17 (Nat.zero_le _) hSp10Hi hp17
  obtain ⟨_, p18, hp18, k12⟩ := bind_ok_elim k12
  have hF18 := (cfs_subU64At_in (R := R7) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)).2 p17 () p18 (Nat.zero_le _) (Nat.le_trans hF17.2.2.1 hSp10Hi) hp18
  obtain ⟨_, p19, hp19, k12⟩ := bind_ok_elim k12
  have hF19 := (cfs_subU64At_in (R := R7) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)).2 p18 () p19 (Nat.zero_le _) (Nat.le_trans hF18.2.2.1 (Nat.le_trans hF17.2.2.1 hSp10Hi)) hp19
  obtain ⟨dec, p20, hp20, k12⟩ := bind_ok_elim k12; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hp20; subst p20
  obtain ⟨bump, p21, hp21, k12⟩ := bind_ok_elim k12; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hp21; subst p21
  obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim k12
  -- Summarize prefix properties from `s` to `p19`:
  have hCpi19 : p19.cpiHandler = defaultCpiHandler := by
    rw [hF19.1, hF18.1, hF17.1, hF10.1, hF9.1, hF8.1, hF7.1, hF6.1, hF5.1, hC4, hC2, hC1, hCpi]
  have hCall19 : p19.callerProgramId = s.callerProgramId := by
    rw [hF19.2.1, hF18.2.1, hF17.2.1, hF10.2.1, hF9.2.1, hF8.2.1, hF7.2.1, hF6.2.1, hF5.2.1, hP4, hP2, hP1]
  have hSp19Hi : p19.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF19.2.2.1 (Nat.le_trans hF18.2.2.1 (Nat.le_trans hF17.2.2.1 hSp10Hi))
  have hSp19Lo : 1024 ≤ p19.stackSp.toNat := by
    have := hDr1; have := hDr2; have := hDr4
    have := hF5.2.2.2.1; have := hF6.2.2.2.1; have := hF7.2.2.2.1; have := hF8.2.2.2.1; have := hF9.2.2.2.1
    have := hF10.2.2.2.1; have := hF17.2.2.2.1; have := hF18.2.2.2.1; have := hF19.2.2.2.1; omega
  have hMem19 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R7 x → p19.mem x = s.mem x := fun x hx hNR => by
    rw [hF19.2.2.2.2 x hx hNR, hF18.2.2.2.2 x hx hNR, hF17.2.2.2.2 x hx hNR, hF10.2.2.2.2 x hx hNR,
        hF9.2.2.2.2 x hx hNR, hF8.2.2.2.2 x hx hNR, hF7.2.2.2.2 x hx hNR, hF6.2.2.2.2 x hx hNR,
        hF5.2.2.2.2 x hx hNR, hM4 x, hM2 x hx hNR, hM1 x hx hNR]
  -- Helper: header bytes (`[a, a+88)`) of ANY account `a` in tx are outside `R7`, AND non-`dex/pfl` accounts are wholly outside `R7`!
  have hHdrNotR7 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      ∀ x : UInt64, inSpanNat a 88 x → ¬ R7 x := fun a ha nda x hx hIn => by
    have ⟨_, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
    rcases hIn with hD | hP
    · by_cases heq : a = dex
      · subst heq; unfold inSpanNat at hx hD; rw [hDD] at hD; omega
      · have hDisj := ((hWf n dex ix progId hP0).2 a dex ha hRDex nda ndDex heq).2
        rw [hDexLen] at hDisj; unfold inSpanNat at hx hD; rw [hDD] at hD; rcases hDisj with h1 | h2 <;> omega
    · by_cases heq : a = pfl
      · subst heq; unfold inSpanNat at hx hP; rw [hPD] at hP; omega
      · have hDisj := ((hWf n dex ix progId hP0).2 a pfl ha hRPfl nda ndPfl heq).2
        rw [hPflLen] at hDisj; unfold inSpanNat at hx hP; rw [hPD] at hP; rcases hDisj with h1 | h2 <;> omega
  have hKeyEq19 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      LeanSVM.Verify.readPubkey p19 (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) := fun a ha nda => by
    have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
    have hK := keyPtr_toNat (a := a) (by omega)
    exact readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x hxLo hx =>
      hMem19 x hxLo (hHdrNotR7 a ha nda x (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega))
  have hOwnEq19 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      LeanSVM.Verify.readPubkey p19 (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => by
    have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
    have hO := ownerPtr_toNat (a := a) (by omega)
    exact readPubkey_eq_of_mem_agree (by rw [hO]; omega) (by rw [hO]; omega) fun x hxLo hx =>
      hMem19 x hxLo (hHdrNotR7 a ha nda x (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega))
  have hTokKey19 : LeanSVM.Verify.readPubkey p19 (AccountView.keyPtr tokProg) = splTokenProgId :=
    (hKeyEq19 tokProg hRTok ndTok).trans hTokKey
  have hDK := keyPtr_toNat (a := dex) (by omega)
  have hGen := defaultCpi_tokenTransferCheckedSigned_general_ok tokProg vaultPda mint destTok vaultPda amt dec
    TAG_DEX_VAULT (AccountView.keyPtr dex) bump p19 sX hCpi19 (by omega) hSp19Hi
    hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega)
    (by rw [hDK]; omega) (by rw [hDK]; omega) hTokKey19 hX
  -- Suffix: `log64 EvtTag.withdraw (← loadU64 fData PflOff.portfolioId) amt remFree 0` (0 writes, 0 stack!)
  have hSuf : CpiFreeSpec (fun _ => False) 0 (do
      log64 EvtTag.withdraw (← loadU64 (AccountView.dataPtr pfl) PflOff.portfolioId) amt remFree 0) :=
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_log64 _ _ _ _ _
  have hSub448 : (p19.stackSp - 448).toNat = p19.stackSp.toNat - 448 :=
    u64_sub_toNat_noWrap (by have : (448 : UInt64).toNat = 448 := rfl; omega)
  have ⟨_, _, _, _, hSufM⟩ := hSuf.2 sX () s' (Nat.zero_le _) (by rw [hGen.2.2.1, hSub448]; omega) kX
  -- `p17` writes `pfl.capital` (`+88..+96`), `p18` writes `dex.totalCapital` (`+168..+176`), `p19` writes `dex.vaultBalance` (`+160..+168`):
  -- ALL THREE are 100% disjoint from `[+32..+76)` and `[+109..+113)`!
  have hMem19_safe : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      ∀ x : UInt64, (inSpanNat (AccountView.dataPtr a + 32) 44 x ∨ inSpanNat (AccountView.dataPtr a + 109) 4 x) →
      p19.mem x = s.mem x := fun a ha nda x hx => by
    have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
    have hAD := dataPtr_toNat (a := a) (by omega)
    have hA32 : (AccountView.dataPtr a + 32).toNat = a.toNat + 120 := by
      rw [u64_add_toNat_noWrap (by rw [hAD]; have : (32 : UInt64).toNat = 32 := rfl; omega), hAD]; rfl
    have hA109 : (AccountView.dataPtr a + 109).toNat = a.toNat + 197 := by
      rw [u64_add_toNat_noWrap (by rw [hAD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hAD]; rfl
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      rcases hx with h | h
      · unfold inSpanNat at h; rw [hA32] at h; omega
      · unfold inSpanNat at h; rw [hA109] at h; omega
    have hPre10 : p10.mem x = s.mem x := by
      have hStOff0 : ∀ (off v : UInt64), off.toNat + 8 ≤ 40 →
          CpiFreeSpec (fun _ => False) 0 (storeU64 freshCtx off v) := fun off v hf =>
        cfs_storeU64_stack (base := freshCtx) (off := off) (v := v) (by rw [hCtxSp]; omega)
      have h01 := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot p1 (by omega) hSpHi hp1
      have h02 := (cfs_numAccounts (R := fun _ => False) input).2 p1 nAccs p2 (Nat.zero_le _) (Nat.le_trans hLe1 hSpHi) hp2
      have h05 := (hStOff0 0 progId (by decide)).2 p4 () p5 (Nat.zero_le _) hSp4Hi hp5
      have h06 := (hStOff0 8 0 (by decide)).2 p5 () p6 (Nat.zero_le _) (Nat.le_trans hF5.2.2.1 hSp4Hi) hp6
      have h07 := (hStOff0 16 0 (by decide)).2 p6 () p7 (Nat.zero_le _) (Nat.le_trans hF6.2.2.1 (Nat.le_trans hF5.2.2.1 hSp4Hi)) hp7
      have h08 := (hStOff0 24 trailStart (by decide)).2 p7 () p8 (Nat.zero_le _) (Nat.le_trans hF7.2.2.1 (Nat.le_trans hF6.2.2.1 (Nat.le_trans hF5.2.2.1 hSp4Hi))) hp8
      have h09 := (hStOff0 32 _ (by decide)).2 p8 () p9 (Nat.zero_le _) (Nat.le_trans hF8.2.2.1 (Nat.le_trans hF7.2.2.1 (Nat.le_trans hF6.2.2.1 (Nat.le_trans hF5.2.2.1 hSp4Hi)))) hp9
      have h10' := (cfs_checkAllLegsFreshLoop (R := fun _ => False) (AccountView.dataPtr pfl) freshCtx curSlot true 8 0 (by decide)).2 p9 () p10 (by omega) hSp9Hi hp10
      rw [h10'.2.2.2.2 x hxLo id, h09.2.2.2.2 x hxLo id, h08.2.2.2.2 x hxLo id, h07.2.2.2.2 x hxLo id,
          h06.2.2.2.2 x hxLo id, h05.2.2.2.2 x hxLo id, hM4 x, h02.2.2.2.2 x hxLo id, h01.2.2.2.2 x hxLo id]
    have hNotP88 : ¬ inSpanNat (AccountView.dataPtr pfl + PflOff.capital) 8 x := by
      have h88 : (AccountView.dataPtr pfl + PflOff.capital).toNat = pfl.toNat + 176 := by
        rw [u64_add_toNat_noWrap (by rw [hPD]; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; omega), hPD]; rfl
      intro hin; unfold inSpanNat at hin; rw [h88] at hin
      by_cases heq : a = pfl
      · subst heq
        rcases hx with h | h
        · unfold inSpanNat at h; rw [hA32] at h; omega
        · unfold inSpanNat at h; rw [hA109] at h; omega
      · have hDisj := ((hWf n dex ix progId hP0).2 a pfl ha hRPfl nda ndPfl heq).2
        rw [hPflLen] at hDisj
        rcases hx with h | h
        · unfold inSpanNat at h; rw [hA32] at h; rcases hDisj with h1 | h2 <;> omega
        · unfold inSpanNat at h; rw [hA109] at h; rcases hDisj with h1 | h2 <;> omega
    have hNotD168 : ¬ inSpanNat (AccountView.dataPtr dex + DexOff.totalCapital) 8 x := by
      have h168 : (AccountView.dataPtr dex + DexOff.totalCapital).toNat = dex.toNat + 256 := by
        rw [u64_add_toNat_noWrap (by rw [hDD]; have : DexOff.totalCapital.toNat = 168 := rfl; have : DexOff.size.toNat = 208 := rfl; omega), hDD]; rfl
      intro hin; unfold inSpanNat at hin; rw [h168] at hin
      by_cases heq : a = dex
      · subst heq
        rcases hx with h | h
        · unfold inSpanNat at h; rw [hA32] at h; omega
        · unfold inSpanNat at h; rw [hA109] at h; omega
      · have hDisj := ((hWf n dex ix progId hP0).2 a dex ha hRDex nda ndDex heq).2
        rw [hDexLen] at hDisj
        rcases hx with h | h
        · unfold inSpanNat at h; rw [hA32] at h; rcases hDisj with h1 | h2 <;> omega
        · unfold inSpanNat at h; rw [hA109] at h; rcases hDisj with h1 | h2 <;> omega
    have hNotD160 : ¬ inSpanNat (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x := by
      have h160 : (AccountView.dataPtr dex + DexOff.vaultBalance).toNat = dex.toNat + 248 := by
        rw [u64_add_toNat_noWrap (by rw [hDD]; have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega), hDD]; rfl
      intro hin; unfold inSpanNat at hin; rw [h160] at hin
      by_cases heq : a = dex
      · subst heq
        rcases hx with h | h
        · unfold inSpanNat at h; rw [hA32] at h; omega
        · unfold inSpanNat at h; rw [hA109] at h; omega
      · have hDisj := ((hWf n dex ix progId hP0).2 a dex ha hRDex nda ndDex heq).2
        rw [hDexLen] at hDisj
        rcases hx with h | h
        · unfold inSpanNat at h; rw [hA32] at h; rcases hDisj with h1 | h2 <;> omega
        · unfold inSpanNat at h; rw [hA109] at h; rcases hDisj with h1 | h2 <;> omega
    have h17' := (cfs_rawStoreU64 (R := inSpanNat (AccountView.dataPtr pfl + PflOff.capital) 8)
      (AccountView.dataPtr pfl + PflOff.capital) remFree
      (by rw [u64_add_toNat_noWrap (by have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)]; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
      (fun _ _ h => h)).2 p10 () p17 (Nat.zero_le _) hSp10Hi hp17
    have h18' := (cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.totalCapital)
      (by have : DexOff.totalCapital.toNat = 168 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).2 p17 () p18 (Nat.zero_le _) (Nat.le_trans hF17.2.2.1 hSp10Hi) hp18
    have h19' := (cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.vaultBalance)
      (by have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).2 p18 () p19 (Nat.zero_le _) (Nat.le_trans hF18.2.2.1 (Nat.le_trans hF17.2.2.1 hSp10Hi)) hp19
    rw [h19'.2.2.2.2 x hxLo hNotD160, h18'.2.2.2.2 x hxLo hNotD168, h17'.2.2.2.2 x hxLo hNotP88, hPre10]
  have hVpD := dataPtr_toNat (a := vaultPda) (by omega)
  have hVp32Eq : LeanSVM.Verify.readPubkey p19 (AccountView.dataPtr vaultPda + 32) =
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) := by
    have h32 : (AccountView.dataPtr vaultPda + 32).toNat = vaultPda.toNat + 120 := by
      rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (32 : UInt64).toNat = 32 := rfl; omega), hVpD]; rfl
    exact readPubkey_eq_of_mem_agree (by rw [h32]; omega) (by rw [h32]; omega) fun x _ hx =>
      hMem19_safe vaultPda hRVp ndVp x (Or.inl (by unfold inSpanNat at hx ⊢; rw [h32] at hx ⊢; omega))
  have hVp72Eq : p19.readU32 (AccountView.dataPtr vaultPda + 72) = s.readU32 (AccountView.dataPtr vaultPda + 72) := by
    have h72 : (AccountView.dataPtr vaultPda + 72).toNat = vaultPda.toNat + 160 := by
      rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (72 : UInt64).toNat = 72 := rfl; omega), hVpD]; rfl
    have h32 : (AccountView.dataPtr vaultPda + 32).toNat = vaultPda.toNat + 120 := by
      rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (32 : UInt64).toNat = 32 := rfl; omega), hVpD]; rfl
    exact readU32_eq_of_mem_agree (by rw [h72]; omega) (by rw [h72]; omega) fun x _ hx =>
      hMem19_safe vaultPda hRVp ndVp x (Or.inl (by unfold inSpanNat at hx ⊢; rw [h72] at hx; rw [h32]; omega))
  have hVp109Eq : p19.readU32 (AccountView.dataPtr vaultPda + 109) = s.readU32 (AccountView.dataPtr vaultPda + 109) := by
    have h109 : (AccountView.dataPtr vaultPda + 109).toNat = vaultPda.toNat + 197 := by
      rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hVpD]; rfl
    exact readU32_eq_of_mem_agree (by rw [h109]; omega) (by rw [h109]; omega) fun x _ hx =>
      hMem19_safe vaultPda hRVp ndVp x (Or.inr hx)
  have hVpSigEq : p19.mem (vaultPda + ABI.accIsSignerOffset) = s.mem (vaultPda + ABI.accIsSignerOffset) := by
    have h1 : (vaultPda + ABI.accIsSignerOffset).toNat = vaultPda.toNat + 1 := by
      rw [u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]; rfl
    exact hMem19 _ (by rw [h1]; omega) (hHdrNotR7 vaultPda hRVp ndVp _ (by unfold inSpanNat; rw [h1]; omega))
  have ⟨hVpOwnX, hDTOwnX⟩ := defaultCpi_tokenTransferCheckedSigned_post_owners tokProg vaultPda mint destTok vaultPda amt dec
    TAG_DEX_VAULT (AccountView.keyPtr dex) bump p19 sX hCpi19 (by omega) hSp19Hi
    hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega) hTokKey19
    (fun hne => by
      have hVp80 : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hDT80 : (destTok + ABI.accDataLenOffset).toNat = destTok.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      rw [readU64_eq_of_memEqRange (s2 := s) (by rw [hVp80]; omega) (fun x hx => hMem19 x (by unfold inSpan at hx; rw [hVp80] at hx; omega) (hHdrNotR7 vaultPda hRVp ndVp x (by unfold inSpan at hx; unfold inSpanNat; rw [hVp80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))),
          readU64_eq_of_memEqRange (s2 := s) (by rw [hDT80]; omega) (fun x hx => hMem19 x (by unfold inSpan at hx; rw [hDT80] at hx; omega) (hHdrNotR7 destTok hRDT ndDT x (by unfold inSpan at hx; unfold inSpanNat; rw [hDT80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)))]
      exact (((hWf n dex ix progId hP0).2 vaultPda destTok hRVp hRDT ndVp ndDT hne).2).elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 10240) h)) (fun h => Or.inr (Nat.le_trans (Nat.le_add_right _ 10240) h))) hX
  have hPostOwn7 : ∀ (a : AccountView), ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + 88 < 2 ^ 64 →
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) := fun a hALo hAHi => by
    have hAO := ownerPtr_toNat (a := a) (by omega)
    exact readPubkey_eq_of_mem_agree (by rw [hAO]; omega) (by rw [hAO]; omega) fun x hxLo _ => hSufM x hxLo id
  refine ⟨n, dex, pfl, destTok, vaultPda, ix, progId, hP0,
    hRDex, hRPfl, hRDT, hRVp, ndDex, ndPfl, ndDT, ndVp, hDexLen, hPflLen, hPflDex.symm, hVpKey,
    (hOwnEq19 vaultPda hRVp ndVp).symm.trans hGen.2.2.2.1,
    (hOwnEq19 destTok hRDT ndDT).symm.trans hGen.2.2.2.2.1,
    (hPostOwn7 vaultPda hVpLo (by omega)).trans hVpOwnX,
    (hPostOwn7 destTok hDTLo (by omega)).trans hDTOwnX, ?_, ?_, ?_, ?_⟩
  · intro percProgId dexKey vaultPdaKey vaultBump tcb hCaller hOwn hDel hSig
    rw [← hKeyEq19 dex hRDex ndDex]
    exact hGen.2.2.2.2.2.1 percProgId dexKey vaultPdaKey vaultBump tcb
      (hCall19.trans hCaller) rfl (hVp32Eq.trans hOwn) (hVp72Eq.trans hDel) (hVpSigEq.trans hSig)
  · intro dexKey vaultPdaKey hDexK hVpNat _ hVpDel
    let hCpi2 := safeSplCpiHandler dexKey vaultPdaKey
    change Program.handleWithdrawCollateral input { s with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 }
    have hDTNat19 : p19.readU32 (AccountView.dataPtr destTok + 109) = 0 :=
      hGen.2.2.2.2.2.2.2.1.mp (hVp109Eq.trans hVpNat)
    have hX2 := tokenTransferCheckedSigned_swap_to_safe dexKey vaultPdaKey tokProg vaultPda mint destTok vaultPda amt dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump p19 sX hCpi19 (by omega) hSp19Hi
      hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega)
      (by rw [hDK]; omega) (by rw [hDK]; omega) hTokKey19 (hVp109Eq.trans hVpNat) hDTNat19 (hVp72Eq.trans hVpDel)
      (fun _ => (hKeyEq19 dex hRDex ndDex).trans hDexK)
      (fun hne => nonAlias_of_wf_mem hWf hP0 hRVp hRDT ndVp ndDT hne (hKeyEq19 vaultPda hRVp ndVp) (hKeyEq19 destTok hRDT ndDT)) hX
    have hX2' : CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amt dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump { p19 with cpiHandler := hCpi2 } =
        .ok () { sX with cpiHandler := hCpi2 } := hX2
    have hSuf2 := hSuf.1 hCpi2 sX s' () kX
    unfold Program.handleWithdrawCollateral
    refine bind_ok_intro ((cfs_parseStrict7 (R := fun _ => False) input PErr.aliasedAccounts).1 hCpi2 s s _ h0) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h1) ?_
    refine bind_ok_intro ((cfs_requireSigner (R := fun _ => False) owner).1 hCpi2 s s () h2) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) dex).1 hCpi2 s s () h3) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) pfl).1 hCpi2 s s () h4) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) dex progId DexOff.size MAGIC_DEX).1 hCpi2 s s () h5) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) pfl progId PflOff.size MAGIC_PORTFOLIO).1 hCpi2 s s () h6) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () h7) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () h8) ?_
    refine bind_ok_intro ((cfs_checkDexVaultAndMint (R := fun _ => False) _ _ _ _).1 hCpi2 s s () h9) ?_
    refine bind_ok_intro ((cfs_requireKeyNe (R := fun _ => False) _ _ _).1 hCpi2 s s () h10) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s amt h11) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h12) ?_
    refine bind_ok_intro ((cfs_getClockSlot (R := R7)).1 hCpi2 s p1 curSlot hp1) ?_
    refine bind_ok_intro ((cfs_numAccounts (R := R7) input).1 hCpi2 p1 p2 nAccs hp2) ?_
    apply hSwapTr hCpi2
    refine bind_ok_intro (cpiFree_stackAlloc 40 hCpi2 p2 p4 freshCtx hp4) ?_
    refine bind_ok_intro ((hStOff 0 progId (by decide)).1 hCpi2 p4 p5 () hp5) ?_
    refine bind_ok_intro ((hStOff 8 0 (by decide)).1 hCpi2 p5 p6 () hp6) ?_
    refine bind_ok_intro ((hStOff 16 0 (by decide)).1 hCpi2 p6 p7 () hp7) ?_
    refine bind_ok_intro ((hStOff 24 trailStart (by decide)).1 hCpi2 p7 p8 () hp8) ?_
    refine bind_ok_intro ((hStOff 32 _ (by decide)).1 hCpi2 p8 p9 () hp9) ?_
    refine bind_ok_intro ((cfs_checkAllLegsFreshLoop (R := R7) (AccountView.dataPtr pfl) freshCtx curSlot true 8 0 (by decide)).1 hCpi2 p9 p10 () hp10) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 p10 p10 freeCap hp11) ?_
    refine bind_ok_intro ((cfs_checkedSub64 (R := R7) _ _ _).1 hCpi2 p10 p10 remFree hp12) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 p10 p10 lMm hp13) ?_
    refine bind_ok_intro ((cfs_checkedAdd64 (R := R7) _ _).1 hCpi2 p10 p10 totCap hp14) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 p10 p10 tIm hp15) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 p10 p10 () hp16) ?_
    refine bind_ok_intro (cpiFree_storeU64 _ _ _ hCpi2 p10 p17 () hp17) ?_
    refine bind_ok_intro ((cfs_subU64At_in (R := R7) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)).1 hCpi2 p17 p18 () hp18) ?_
    refine bind_ok_intro ((cfs_subU64At_in (R := R7) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)).1 hCpi2 p18 p19 () hp19) ?_
    refine bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 p19 p19 dec hp20) ?_
    refine bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 p19 p19 bump hp21) ?_
    exact bind_ok_intro hX2' hSuf2
  · intro x hxLo hND hNP hNVp hNDT
    rw [hSufM x hxLo id, hGen.2.2.2.2.2.2.1 x hxLo hNVp hNDT, hMem19 x hxLo (fun h => h.elim hND hNP)]
  · intro hDTNat hDTNeD hDTNeP
    have hDTD := dataPtr_toNat (a := destTok) (by omega)
    have hDT109 : p19.readU32 (AccountView.dataPtr destTok + 109) = 0 := by
      have h109 : (AccountView.dataPtr destTok + 109).toNat = destTok.toNat + 197 := by
        rw [u64_add_toNat_noWrap (by rw [hDTD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hDTD]; rfl
      rw [readU32_eq_of_mem_agree (s2 := s) (by rw [h109]; omega) (by rw [h109]; omega) fun x _ hx =>
        hMem19_safe destTok hRDT ndDT x (Or.inr hx)]
      exact hDTNat
    have ⟨hBalLe, hDTM⟩ := hGen.2.2.2.2.2.2.2.2 hDT109
      (fun hne => nonAlias_of_wf_mem hWf hP0 hRVp hRDT ndVp ndDT hne (hKeyEq19 vaultPda hRVp ndVp) (hKeyEq19 destTok hRDT ndDT))
    have hNotR7DT : ∀ x, inSpanNat destTok 253 x → ¬ R7 x := fun x hx hIn =>
      hIn.elim (not_inSpanNat_data_of_ne_acc hWf hP0 hRDT hRDex ndDT ndDex hDTNeD hDexLen x hx)
               (not_inSpanNat_data_of_ne_acc hWf hP0 hRDT hRPfl ndDT ndPfl hDTNeP hPflLen x hx)
    have hBalPre : UserSecurity.splBalance p19 destTok = UserSecurity.splBalance s destTok :=
      splBalance_eq_of_mem_agree hDTLo (by omega) fun x hxLo hxDT => hMem19 x hxLo (hNotR7DT x hxDT)
    have hBalPost : UserSecurity.splBalance s' destTok = UserSecurity.splBalance sX destTok :=
      splBalance_eq_of_mem_agree hDTLo (by omega) fun x hxLo _ => hSufM x hxLo id
    have hDTNeVp : destTok ≠ vaultPda := fun heq => hDTNeVpK (by rw [heq])
    have hNotVp : ∀ x, inSpanNat destTok 253 x → ¬ inSpanNat vaultPda 253 x := fun x hxD hxV => by
      have hDisj := ((hWf n dex ix progId hP0).2 destTok vaultPda hRDT hRVp ndDT ndVp hDTNeVp).2
      unfold inSpanNat at hxD hxV; rcases hDisj with h1 | h2 <;> omega
    refine ⟨by rw [hBalPost, ← hBalPre]; exact hBalLe, fun x hxDT hNotAmt => ?_⟩
    rw [hSufM x (by unfold inSpanNat at hxDT; omega) id,
        hDTM x hxDT hNotAmt (Or.inr (hNotVp x hxDT)),
        hMem19 x (by unfold inSpanNat at hxDT; omega) (hNotR7DT x hxDT)]

/-! ===========================================================================
    SECTION 4: OP 20 (`handleSweepSurplus`) & OP 21 (`handleClaimReward`)
    =========================================================================== -/

theorem op20_swap_or_general
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hCall : Program.handleSweepSurplus input s = .ok () s') :
    ∃ (n : UInt64) (dex feeVaultTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s feeVaultTok ∧
      UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem feeVaultTok = ABI.nonDupMarker ∧
      s.mem vaultPda = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr feeVaultTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr feeVaultTok) = splTokenProgId ∧
      (∀ (percProgId dexKey vaultPdaKey : LeanSVM.Verify.Pubkey) (vaultBump : UInt8),
        PercolatorTCB percProgId dexKey vaultPdaKey vaultBump →
        s.callerProgramId = pubkeyToBytes percProgId →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey →
        s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        s.mem (vaultPda + ABI.accIsSignerOffset) = 0 →
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey) ∧
      (∀ dexKey vaultPdaKey,
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey →
        s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey →
        s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        Program.handleSweepSurplus input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } =
          .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpanNat vaultPda 253 x →
        ¬ inSpanNat feeVaultTok 253 x →
        s'.mem x = s.mem x) ∧
      (s.readU32 (AccountView.dataPtr feeVaultTok + 109) = 0 →
        feeVaultTok ≠ dex →
        UserSecurity.splBalance s feeVaultTok ≤ UserSecurity.splBalance s' feeVaultTok ∧
        (∀ x : UInt64, inSpanNat feeVaultTok 253 x →
          ¬ inSpan (AccountView.dataPtr feeVaultTok + 64) 8 x → s'.mem x = s.mem x)) := by
  unfold Program.handleSweepSurplus at hCall
  obtain ⟨⟨dex, caller, mint, vaultPda, feeVaultTok, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have hs0 := UserSecurity.parseStrict6_ok_pure h0; subst s0
  have ⟨ndDex, _, ndMint, ndVp, ndFV, ndTok⟩ := parseStrict6_nonDup h0
  obtain ⟨n, hP0, hRDex, _, hRMint, hRVp, hRFV, hRTok⟩ := UserSecurity.parseStrict6_reach h0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have _ := UserSecurity.requireWritable_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, _, hVpKey, hTokKey⟩ := checkDexVaultAndMint_ok h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, _⟩ := requireKeyEq_ok h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hFVNeVpK⟩ := requireKeyNe_ok h9; subst s9
  obtain ⟨reqAmt, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h10; subst s10
  obtain ⟨avail, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, _⟩ := UserSecurity.require_ok_elim h12; subst s12
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hFVLo, hFVHi⟩ := (hWf n dex ix progId hP0).1 feeVaultTok hRFV ndFV
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hDD := dataPtr_toNat (a := dex) (by omega)
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; omega
  let R20 : UInt64 → Prop := inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat
  obtain ⟨_, p1, hp1, k12⟩ := bind_ok_elim k12
  have hF1 := (cfs_subU64At_in (R := R20) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => h)).2 s () p1 (Nat.zero_le _) hSpHi hp1
  obtain ⟨_, p2, hp2, k12⟩ := bind_ok_elim k12
  have hF2 := (cfs_subU64At_in (R := R20) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => h)).2 p1 () p2 (Nat.zero_le _) (Nat.le_trans hF1.2.2.1 hSpHi) hp2
  obtain ⟨dec, p3, hp3, k12⟩ := bind_ok_elim k12; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hp3; subst p3
  obtain ⟨bump, p4, hp4, k12⟩ := bind_ok_elim k12; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hp4; subst p4
  obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim k12
  have hCpi2 : p2.cpiHandler = defaultCpiHandler := hF2.1.trans (hF1.1.trans hCpi)
  have hCall2 : p2.callerProgramId = s.callerProgramId := hF2.2.1.trans hF1.2.1
  have hSp2Hi : p2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF2.2.2.1 (Nat.le_trans hF1.2.2.1 hSpHi)
  have hSp2Lo : 1024 ≤ p2.stackSp.toNat := by have := hF1.2.2.2.1; have := hF2.2.2.2.1; omega
  have hMem2 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R20 x → p2.mem x = s.mem x := fun x hx hNR =>
    (hF2.2.2.2.2 x hx hNR).trans (hF1.2.2.2.2 x hx hNR)
  have hMem2_lt160 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      ∀ x : UInt64, inSpanNat a 248 x → p2.mem x = s.mem x := fun a ha nda x hx => by
    have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
    have hNot192 : ¬ inSpanNat (AccountView.dataPtr dex + DexOff.totalSurplus) 8 x := by
      have h192 : (AccountView.dataPtr dex + DexOff.totalSurplus).toNat = dex.toNat + 280 := by
        rw [u64_add_toNat_noWrap (by rw [hDD]; have : DexOff.totalSurplus.toNat = 192 := rfl; have : DexOff.size.toNat = 208 := rfl; omega), hDD]; rfl
      intro hin; unfold inSpanNat at hx hin; rw [h192] at hin
      by_cases heq : a = dex
      · subst heq; omega
      · have hDisj := ((hWf n dex ix progId hP0).2 a dex ha hRDex nda ndDex heq).2
        rw [hDexLen] at hDisj; rcases hDisj with h1 | h2 <;> omega
    have hNot160 : ¬ inSpanNat (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x := by
      have h160 : (AccountView.dataPtr dex + DexOff.vaultBalance).toNat = dex.toNat + 248 := by
        rw [u64_add_toNat_noWrap (by rw [hDD]; have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega), hDD]; rfl
      intro hin; unfold inSpanNat at hx hin; rw [h160] at hin
      by_cases heq : a = dex
      · subst heq; omega
      · have hDisj := ((hWf n dex ix progId hP0).2 a dex ha hRDex nda ndDex heq).2
        rw [hDexLen] at hDisj; rcases hDisj with h1 | h2 <;> omega
    have h1' := (cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.totalSurplus)
      (by have : DexOff.totalSurplus.toNat = 192 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).2 s () p1 (Nat.zero_le _) hSpHi hp1
    have h2' := (cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.vaultBalance)
      (by have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).2 p1 () p2 (Nat.zero_le _) (Nat.le_trans hF1.2.2.1 hSpHi) hp2
    rw [h2'.2.2.2.2 x hxLo hNot160, h1'.2.2.2.2 x hxLo hNot192]
  have hKeyEq2 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      LeanSVM.Verify.readPubkey p2 (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) := fun a ha nda => by
    have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
    have hK := keyPtr_toNat (a := a) (by omega)
    exact readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x _ hx =>
      hMem2_lt160 a ha nda x (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega)
  have hOwnEq2 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      LeanSVM.Verify.readPubkey p2 (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => by
    have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
    have hO := ownerPtr_toNat (a := a) (by omega)
    exact readPubkey_eq_of_mem_agree (by rw [hO]; omega) (by rw [hO]; omega) fun x _ hx =>
      hMem2_lt160 a ha nda x (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega)
  have hDK := keyPtr_toNat (a := dex) (by omega)
  have hGen := defaultCpi_tokenTransferCheckedSigned_general_ok tokProg vaultPda mint feeVaultTok vaultPda _ dec
    TAG_DEX_VAULT (AccountView.keyPtr dex) bump p2 sX hCpi2 (by omega) hSp2Hi
    hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hFVLo (by omega) hVpLo (by omega)
    (by rw [hDK]; omega) (by rw [hDK]; omega) ((hKeyEq2 tokProg hRTok ndTok).trans hTokKey) hX
  have hSuf := cfs_log64 (R := fun _ => False) EvtTag.sweepSurplus (if reqAmt == 0 then avail else reqAmt) (avail - (if reqAmt == 0 then avail else reqAmt)) 0 0
  have hSub448 : (p2.stackSp - 448).toNat = p2.stackSp.toNat - 448 :=
    u64_sub_toNat_noWrap (by have : (448 : UInt64).toNat = 448 := rfl; omega)
  have ⟨_, _, _, _, hSufM⟩ := hSuf.2 sX () s' (Nat.zero_le _) (by rw [hGen.2.2.1, hSub448]; omega) kX
  have hVpD := dataPtr_toNat (a := vaultPda) (by omega)
  have hVp32Eq : LeanSVM.Verify.readPubkey p2 (AccountView.dataPtr vaultPda + 32) =
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) := by
    have h32 : (AccountView.dataPtr vaultPda + 32).toNat = vaultPda.toNat + 120 := by
      rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (32 : UInt64).toNat = 32 := rfl; omega), hVpD]; rfl
    exact readPubkey_eq_of_mem_agree (by rw [h32]; omega) (by rw [h32]; omega) fun x _ hx =>
      hMem2_lt160 vaultPda hRVp ndVp x (by unfold inSpanNat at hx ⊢; rw [h32] at hx; omega)
  have hVp72Eq : p2.readU32 (AccountView.dataPtr vaultPda + 72) = s.readU32 (AccountView.dataPtr vaultPda + 72) := by
    have h72 : (AccountView.dataPtr vaultPda + 72).toNat = vaultPda.toNat + 160 := by
      rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (72 : UInt64).toNat = 72 := rfl; omega), hVpD]; rfl
    exact readU32_eq_of_mem_agree (by rw [h72]; omega) (by rw [h72]; omega) fun x _ hx =>
      hMem2_lt160 vaultPda hRVp ndVp x (by unfold inSpanNat at hx ⊢; rw [h72] at hx; omega)
  have hVp109Eq : p2.readU32 (AccountView.dataPtr vaultPda + 109) = s.readU32 (AccountView.dataPtr vaultPda + 109) := by
    have h109 : (AccountView.dataPtr vaultPda + 109).toNat = vaultPda.toNat + 197 := by
      rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hVpD]; rfl
    exact readU32_eq_of_mem_agree (by rw [h109]; omega) (by rw [h109]; omega) fun x _ hx =>
      hMem2_lt160 vaultPda hRVp ndVp x (by unfold inSpanNat at hx ⊢; rw [h109] at hx; omega)
  have hVpSigEq : p2.mem (vaultPda + ABI.accIsSignerOffset) = s.mem (vaultPda + ABI.accIsSignerOffset) := by
    have h1 : (vaultPda + ABI.accIsSignerOffset).toNat = vaultPda.toNat + 1 := by
      rw [u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]; rfl
    exact hMem2_lt160 vaultPda hRVp ndVp _ (by unfold inSpanNat; rw [h1]; omega)
  have ⟨hVpOwnX, hFVOwnX⟩ := defaultCpi_tokenTransferCheckedSigned_post_owners tokProg vaultPda mint feeVaultTok vaultPda _ dec
    TAG_DEX_VAULT (AccountView.keyPtr dex) bump p2 sX hCpi2 (by omega) hSp2Hi
    hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hFVLo (by omega) hVpLo (by omega) ((hKeyEq2 tokProg hRTok ndTok).trans hTokKey)
    (fun hne => by
      have hVp80 : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hFV80 : (feeVaultTok + ABI.accDataLenOffset).toNat = feeVaultTok.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      rw [readU64_eq_of_memEqRange (s2 := s) (by rw [hVp80]; omega) (fun x hx => hMem2_lt160 vaultPda hRVp ndVp x (by unfold inSpan at hx; unfold inSpanNat; rw [hVp80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)),
          readU64_eq_of_memEqRange (s2 := s) (by rw [hFV80]; omega) (fun x hx => hMem2_lt160 feeVaultTok hRFV ndFV x (by unfold inSpan at hx; unfold inSpanNat; rw [hFV80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))]
      exact (((hWf n dex ix progId hP0).2 vaultPda feeVaultTok hRVp hRFV ndVp ndFV hne).2).elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 10240) h)) (fun h => Or.inr (Nat.le_trans (Nat.le_add_right _ 10240) h))) hX
  have hPostOwn20 : ∀ (a : AccountView), ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + 88 < 2 ^ 64 →
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) := fun a hALo hAHi => by
    have hAO := ownerPtr_toNat (a := a) (by omega)
    exact readPubkey_eq_of_mem_agree (by rw [hAO]; omega) (by rw [hAO]; omega) fun x hxLo _ => hSufM x hxLo id
  refine ⟨n, dex, feeVaultTok, vaultPda, ix, progId, hP0,
    hRDex, hRFV, hRVp, ndDex, ndFV, ndVp, hDexLen, hVpKey,
    (hOwnEq2 vaultPda hRVp ndVp).symm.trans hGen.2.2.2.1,
    (hOwnEq2 feeVaultTok hRFV ndFV).symm.trans hGen.2.2.2.2.1,
    (hPostOwn20 vaultPda hVpLo (by omega)).trans hVpOwnX,
    (hPostOwn20 feeVaultTok hFVLo (by omega)).trans hFVOwnX, ?_, ?_, ?_, ?_⟩
  · intro percProgId dexKey vaultPdaKey vaultBump tcb hCaller hOwn hDel hSig
    rw [← hKeyEq2 dex hRDex ndDex]
    exact hGen.2.2.2.2.2.1 percProgId dexKey vaultPdaKey vaultBump tcb
      (hCall2.trans hCaller) rfl (hVp32Eq.trans hOwn) (hVp72Eq.trans hDel) (hVpSigEq.trans hSig)
  · intro dexKey vaultPdaKey hDexK hVpNat _ hVpDel
    let hCpiNew := safeSplCpiHandler dexKey vaultPdaKey
    change Program.handleSweepSurplus input { s with cpiHandler := hCpiNew } = .ok () { s' with cpiHandler := hCpiNew }
    have hFVNat2 : p2.readU32 (AccountView.dataPtr feeVaultTok + 109) = 0 :=
      hGen.2.2.2.2.2.2.2.1.mp (hVp109Eq.trans hVpNat)
    have hX2 := tokenTransferCheckedSigned_swap_to_safe dexKey vaultPdaKey tokProg vaultPda mint feeVaultTok vaultPda _ dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump p2 sX hCpi2 (by omega) hSp2Hi
      hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hFVLo (by omega) hVpLo (by omega)
      (by rw [hDK]; omega) (by rw [hDK]; omega) ((hKeyEq2 tokProg hRTok ndTok).trans hTokKey)
      (hVp109Eq.trans hVpNat) hFVNat2 (hVp72Eq.trans hVpDel)
      (fun _ => (hKeyEq2 dex hRDex ndDex).trans hDexK)
      (fun hne => nonAlias_of_wf_mem hWf hP0 hRVp hRFV ndVp ndFV hne (hKeyEq2 vaultPda hRVp ndVp) (hKeyEq2 feeVaultTok hRFV ndFV)) hX
    have hX2' : CPI.tokenTransferCheckedSigned tokProg vaultPda mint feeVaultTok vaultPda _ dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump { p2 with cpiHandler := hCpiNew } =
        .ok () { sX with cpiHandler := hCpiNew } := hX2
    have hSuf2 := hSuf.1 hCpiNew sX s' () kX
    unfold Program.handleSweepSurplus
    refine bind_ok_intro ((cfs_parseStrict6 (R := fun _ => False) input PErr.aliasedAccounts).1 hCpiNew s s _ h0) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpiNew s s () h1) ?_
    refine bind_ok_intro ((cfs_requireSigner (R := fun _ => False) caller).1 hCpiNew s s () h2) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) dex).1 hCpiNew s s () h3) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) vaultPda).1 hCpiNew s s () h4) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) feeVaultTok).1 hCpiNew s s () h5) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) dex progId DexOff.size MAGIC_DEX).1 hCpiNew s s () h6) ?_
    refine bind_ok_intro ((cfs_checkDexVaultAndMint (R := fun _ => False) _ _ _ _).1 hCpiNew s s () h7) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpiNew s s () h8) ?_
    refine bind_ok_intro ((cfs_requireKeyNe (R := fun _ => False) _ _ _).1 hCpiNew s s () h9) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpiNew s s reqAmt h10) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpiNew s s avail h11) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpiNew s s () h12) ?_
    refine bind_ok_intro ((cfs_subU64At_in (R := R20) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => h)).1 hCpiNew s p1 () hp1) ?_
    refine bind_ok_intro ((cfs_subU64At_in (R := R20) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => h)).1 hCpiNew p1 p2 () hp2) ?_
    refine bind_ok_intro (cpiFree_loadU8 _ _ hCpiNew p2 p2 dec hp3) ?_
    refine bind_ok_intro (cpiFree_loadU8 _ _ hCpiNew p2 p2 bump hp4) ?_
    exact bind_ok_intro hX2' hSuf2
  · intro x hxLo hND hNVp hNFV
    rw [hSufM x hxLo id, hGen.2.2.2.2.2.2.1 x hxLo hNVp hNFV, hMem2 x hxLo hND]
  · intro hFVNat hFVNeD
    have hFVD := dataPtr_toNat (a := feeVaultTok) (by omega)
    have hFV109 : p2.readU32 (AccountView.dataPtr feeVaultTok + 109) = 0 := by
      have h109 : (AccountView.dataPtr feeVaultTok + 109).toNat = feeVaultTok.toNat + 197 := by
        rw [u64_add_toNat_noWrap (by rw [hFVD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hFVD]; rfl
      rw [readU32_eq_of_mem_agree (s2 := s) (by rw [h109]; omega) (by rw [h109]; omega) fun x _ hx =>
        hMem2_lt160 feeVaultTok hRFV ndFV x (by unfold inSpanNat at hx ⊢; rw [h109] at hx; omega)]
      exact hFVNat
    have ⟨hBalLe, hFVM⟩ := hGen.2.2.2.2.2.2.2.2 hFV109
      (fun hne => nonAlias_of_wf_mem hWf hP0 hRVp hRFV ndVp ndFV hne (hKeyEq2 vaultPda hRVp ndVp) (hKeyEq2 feeVaultTok hRFV ndFV))
    have hNotR20FV : ∀ x, inSpanNat feeVaultTok 253 x → ¬ R20 x :=
      not_inSpanNat_data_of_ne_acc hWf hP0 hRFV hRDex ndFV ndDex hFVNeD hDexLen
    have hBalPre : UserSecurity.splBalance p2 feeVaultTok = UserSecurity.splBalance s feeVaultTok :=
      splBalance_eq_of_mem_agree hFVLo (by omega) fun x hxLo hxFV => hMem2 x hxLo (hNotR20FV x hxFV)
    have hBalPost : UserSecurity.splBalance s' feeVaultTok = UserSecurity.splBalance sX feeVaultTok :=
      splBalance_eq_of_mem_agree hFVLo (by omega) fun x hxLo _ => hSufM x hxLo id
    have hFVNeVp : feeVaultTok ≠ vaultPda := fun heq => hFVNeVpK (by rw [heq]; exact hVpKey)
    have hNotVp : ∀ x, inSpanNat feeVaultTok 253 x → ¬ inSpanNat vaultPda 253 x := fun x hxF hxV => by
      have hDisj := ((hWf n dex ix progId hP0).2 feeVaultTok vaultPda hRFV hRVp ndFV ndVp hFVNeVp).2
      unfold inSpanNat at hxF hxV; rcases hDisj with h1 | h2 <;> omega
    refine ⟨by rw [hBalPost, ← hBalPre]; exact hBalLe, fun x hxFV hNotAmt => ?_⟩
    rw [hSufM x (by unfold inSpanNat at hxFV; omega) id,
        hFVM x hxFV hNotAmt (Or.inr (hNotVp x hxFV)),
        hMem2 x (by unfold inSpanNat at hxFV; omega) (hNotR20FV x hxFV)]

theorem op21_swap_or_general
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hCall : Program.handleClaimReward input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt destTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧
      UserSecurity.AccInTx n dex s destTok ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧
      s.mem destTok = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr mkt + MktOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr destTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr destTok) = splTokenProgId ∧
      (∀ (percProgId dexKey vaultPdaKey : LeanSVM.Verify.Pubkey) (vaultBump : UInt8),
        PercolatorTCB percProgId dexKey vaultPdaKey vaultBump →
        s.callerProgramId = pubkeyToBytes percProgId →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey →
        s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        s.mem (vaultPda + ABI.accIsSignerOffset) = 0 →
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey) ∧
      (∀ dexKey vaultPdaKey,
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey →
        s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey →
        s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        Program.handleClaimReward input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } =
          .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 x →
        ¬ inSpanNat vaultPda 253 x →
        ¬ inSpanNat destTok 253 x →
        s'.mem x = s.mem x) ∧
      (s.readU32 (AccountView.dataPtr destTok + 109) = 0 →
        destTok ≠ dex → destTok ≠ mkt →
        UserSecurity.splBalance s destTok ≤ UserSecurity.splBalance s' destTok ∧
        (∀ x : UInt64, inSpanNat destTok 253 x →
          ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x)) := by
  unfold Program.handleClaimReward at hCall
  obtain ⟨⟨dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have hs0 := UserSecurity.parseStrict7_ok_pure h0; subst s0
  have ⟨ndDex, ndMkt, _, ndMint, ndVp, ndDT, ndTok⟩ := parseStrict7_nonDup h0
  obtain ⟨n, hP0, hRDex, hRMkt, _, hRMint, hRVp, hRDT, hRTok⟩ := UserSecurity.parseStrict7_reach h0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have _ := UserSecurity.requireWritable_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have _ := UserSecurity.requireWritable_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, _, hMktLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hMktDex⟩ := requireKeyEq_ok h9; subst s9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, _, hVpKey, hTokKey⟩ := checkDexVaultAndMint_ok h10; subst s10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, hDTNeVpK⟩ := requireKeyNe_ok h11; subst s11
  obtain ⟨isZ, s12, h12, k12⟩ := bind_ok_elim k11; have _ := UserSecurity.pubkeyIsZero_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨_, _⟩ := UserSecurity.require_ok_elim h13; subst s13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨_, _⟩ := requireKeyEq_ok h14; subst s14
  obtain ⟨reqAmt, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h15; subst s15
  obtain ⟨avail, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h16; subst s16
  obtain ⟨_, s17, h17, k17⟩ := bind_ok_elim k16; have ⟨_, _⟩ := UserSecurity.require_ok_elim h17; subst s17
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hMktLo, hMktHi⟩ := (hWf n dex ix progId hP0).1 mkt hRMkt ndMkt
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hDTLo, hDTHi⟩ := (hWf n dex ix progId hP0).1 destTok hRDT ndDT
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hDD := dataPtr_toNat (a := dex) (by omega)
  have hMD := dataPtr_toNat (a := mkt) (by omega)
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [hMD]; rw [hMktLen] at hMktHi; omega
  let R21 : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 x
  obtain ⟨_, p1, hp1, k17⟩ := bind_ok_elim k17
  have hF1 := ((cfs_subU64At_exact (base := AccountView.dataPtr mkt) (off := MktOff.rewardAccrued) (amt := if reqAmt == 0 then avail else reqAmt)
    (by have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)).mono (R2 := R21) (fun _ h => Or.inr h) (Nat.le_refl _)).2 s () p1 (Nat.zero_le _) hSpHi hp1
  obtain ⟨_, p2, hp2, k17⟩ := bind_ok_elim k17
  have hF2 := (cfs_subU64At_in (R := R21) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)).2 p1 () p2 (Nat.zero_le _) (Nat.le_trans hF1.2.2.1 hSpHi) hp2
  obtain ⟨_, p3, hp3, k17⟩ := bind_ok_elim k17
  have hF3 := (cfs_subU64At_in (R := R21) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)).2 p2 () p3 (Nat.zero_le _) (Nat.le_trans hF2.2.2.1 (Nat.le_trans hF1.2.2.1 hSpHi)) hp3
  obtain ⟨dec, p4, hp4, k17⟩ := bind_ok_elim k17; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hp4; subst p4
  obtain ⟨bump, p5, hp5, k17⟩ := bind_ok_elim k17; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hp5; subst p5
  obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim k17
  have hCpi3 : p3.cpiHandler = defaultCpiHandler := hF3.1.trans (hF2.1.trans (hF1.1.trans hCpi))
  have hCall3 : p3.callerProgramId = s.callerProgramId := hF3.2.1.trans (hF2.2.1.trans hF1.2.1)
  have hSp3Hi : p3.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF3.2.2.1 (Nat.le_trans hF2.2.2.1 (Nat.le_trans hF1.2.2.1 hSpHi))
  have hSp3Lo : 1024 ≤ p3.stackSp.toNat := by have := hF1.2.2.2.1; have := hF2.2.2.2.1; have := hF3.2.2.2.1; omega
  have hMem3 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R21 x → p3.mem x = s.mem x := fun x hx hNR =>
    (hF3.2.2.2.2 x hx hNR).trans ((hF2.2.2.2.2 x hx hNR).trans (hF1.2.2.2.2 x hx hNR))
  -- All 3 writes (`mkt.rewardAccrued` @ `88+360=448`, `dex.totalRewards` @ `88+200=288`, `dex.vaultBalance` @ `88+160=248`) are `≥ a.toNat + 248`!
  have hMem3_lt248 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      ∀ x : UInt64, inSpanNat a 248 x → p3.mem x = s.mem x := fun a ha nda x hx => by
    have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
    have hNot360 : ¬ inSpanNat (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 x := by
      have h360 : (AccountView.dataPtr mkt + MktOff.rewardAccrued).toNat = mkt.toNat + 448 := by
        rw [u64_add_toNat_noWrap (by rw [hMD]; have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega), hMD]; rfl
      intro hin; unfold inSpanNat at hx hin; rw [h360] at hin
      by_cases heq : a = mkt
      · subst heq; omega
      · have hDisj := ((hWf n dex ix progId hP0).2 a mkt ha hRMkt nda ndMkt heq).2
        rw [hMktLen] at hDisj; rcases hDisj with h1 | h2 <;> omega
    have hNot200 : ¬ inSpanNat (AccountView.dataPtr dex + DexOff.totalRewards) 8 x := by
      have h200 : (AccountView.dataPtr dex + DexOff.totalRewards).toNat = dex.toNat + 288 := by
        rw [u64_add_toNat_noWrap (by rw [hDD]; have : DexOff.totalRewards.toNat = 200 := rfl; have : DexOff.size.toNat = 208 := rfl; omega), hDD]; rfl
      intro hin; unfold inSpanNat at hx hin; rw [h200] at hin
      by_cases heq : a = dex
      · subst heq; omega
      · have hDisj := ((hWf n dex ix progId hP0).2 a dex ha hRDex nda ndDex heq).2
        rw [hDexLen] at hDisj; rcases hDisj with h1 | h2 <;> omega
    have hNot160 : ¬ inSpanNat (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x := by
      have h160 : (AccountView.dataPtr dex + DexOff.vaultBalance).toNat = dex.toNat + 248 := by
        rw [u64_add_toNat_noWrap (by rw [hDD]; have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega), hDD]; rfl
      intro hin; unfold inSpanNat at hx hin; rw [h160] at hin
      by_cases heq : a = dex
      · subst heq; omega
      · have hDisj := ((hWf n dex ix progId hP0).2 a dex ha hRDex nda ndDex heq).2
        rw [hDexLen] at hDisj; rcases hDisj with h1 | h2 <;> omega
    have h1' := (cfs_subU64At_exact (base := AccountView.dataPtr mkt) (off := MktOff.rewardAccrued)
      (by have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)).2 s () p1 (Nat.zero_le _) hSpHi hp1
    have h2' := (cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.totalRewards)
      (by have : DexOff.totalRewards.toNat = 200 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).2 p1 () p2 (Nat.zero_le _) (Nat.le_trans hF1.2.2.1 hSpHi) hp2
    have h3' := (cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.vaultBalance)
      (by have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).2 p2 () p3 (Nat.zero_le _) (Nat.le_trans hF2.2.2.1 (Nat.le_trans hF1.2.2.1 hSpHi)) hp3
    rw [h3'.2.2.2.2 x hxLo hNot160, h2'.2.2.2.2 x hxLo hNot200, h1'.2.2.2.2 x hxLo hNot360]
  have hKeyEq3 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      LeanSVM.Verify.readPubkey p3 (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) := fun a ha nda => by
    have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
    have hK := keyPtr_toNat (a := a) (by omega)
    exact readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x _ hx =>
      hMem3_lt248 a ha nda x (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega)
  have hOwnEq3 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      LeanSVM.Verify.readPubkey p3 (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => by
    have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
    have hO := ownerPtr_toNat (a := a) (by omega)
    exact readPubkey_eq_of_mem_agree (by rw [hO]; omega) (by rw [hO]; omega) fun x _ hx =>
      hMem3_lt248 a ha nda x (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega)
  have hDK := keyPtr_toNat (a := dex) (by omega)
  have hGen := defaultCpi_tokenTransferCheckedSigned_general_ok tokProg vaultPda mint destTok vaultPda _ dec
    TAG_DEX_VAULT (AccountView.keyPtr dex) bump p3 sX hCpi3 (by omega) hSp3Hi
    hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega)
    (by rw [hDK]; omega) (by rw [hDK]; omega) ((hKeyEq3 tokProg hRTok ndTok).trans hTokKey) hX
  have hSuf : CpiFreeSpec (fun _ => False) 0 (do
      let mid ← loadU64 (AccountView.dataPtr mkt) MktOff.marketId
      log64 EvtTag.claimReward mid (if reqAmt == 0 then avail else reqAmt) (avail - (if reqAmt == 0 then avail else reqAmt)) 0) :=
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_log64 _ _ _ _ _
  have hSub448 : (p3.stackSp - 448).toNat = p3.stackSp.toNat - 448 :=
    u64_sub_toNat_noWrap (by have : (448 : UInt64).toNat = 448 := rfl; omega)
  have ⟨_, _, _, _, hSufM⟩ := hSuf.2 sX () s' (Nat.zero_le _) (by rw [hGen.2.2.1, hSub448]; omega) kX
  have hVpD := dataPtr_toNat (a := vaultPda) (by omega)
  have hVp32Eq : LeanSVM.Verify.readPubkey p3 (AccountView.dataPtr vaultPda + 32) =
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) := by
    have h32 : (AccountView.dataPtr vaultPda + 32).toNat = vaultPda.toNat + 120 := by
      rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (32 : UInt64).toNat = 32 := rfl; omega), hVpD]; rfl
    exact readPubkey_eq_of_mem_agree (by rw [h32]; omega) (by rw [h32]; omega) fun x _ hx =>
      hMem3_lt248 vaultPda hRVp ndVp x (by unfold inSpanNat at hx ⊢; rw [h32] at hx; omega)
  have hVp72Eq : p3.readU32 (AccountView.dataPtr vaultPda + 72) = s.readU32 (AccountView.dataPtr vaultPda + 72) := by
    have h72 : (AccountView.dataPtr vaultPda + 72).toNat = vaultPda.toNat + 160 := by
      rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (72 : UInt64).toNat = 72 := rfl; omega), hVpD]; rfl
    exact readU32_eq_of_mem_agree (by rw [h72]; omega) (by rw [h72]; omega) fun x _ hx =>
      hMem3_lt248 vaultPda hRVp ndVp x (by unfold inSpanNat at hx ⊢; rw [h72] at hx; omega)
  have hVp109Eq : p3.readU32 (AccountView.dataPtr vaultPda + 109) = s.readU32 (AccountView.dataPtr vaultPda + 109) := by
    have h109 : (AccountView.dataPtr vaultPda + 109).toNat = vaultPda.toNat + 197 := by
      rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hVpD]; rfl
    exact readU32_eq_of_mem_agree (by rw [h109]; omega) (by rw [h109]; omega) fun x _ hx =>
      hMem3_lt248 vaultPda hRVp ndVp x (by unfold inSpanNat at hx ⊢; rw [h109] at hx; omega)
  have hVpSigEq : p3.mem (vaultPda + ABI.accIsSignerOffset) = s.mem (vaultPda + ABI.accIsSignerOffset) := by
    have h1 : (vaultPda + ABI.accIsSignerOffset).toNat = vaultPda.toNat + 1 := by
      rw [u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]; rfl
    exact hMem3_lt248 vaultPda hRVp ndVp _ (by unfold inSpanNat; rw [h1]; omega)
  have ⟨hVpOwnX, hDTOwnX⟩ := defaultCpi_tokenTransferCheckedSigned_post_owners tokProg vaultPda mint destTok vaultPda _ dec
    TAG_DEX_VAULT (AccountView.keyPtr dex) bump p3 sX hCpi3 (by omega) hSp3Hi
    hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega) ((hKeyEq3 tokProg hRTok ndTok).trans hTokKey)
    (fun hne => by
      have hVp80 : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hDT80 : (destTok + ABI.accDataLenOffset).toNat = destTok.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      rw [readU64_eq_of_memEqRange (s2 := s) (by rw [hVp80]; omega) (fun x hx => hMem3_lt248 vaultPda hRVp ndVp x (by unfold inSpan at hx; unfold inSpanNat; rw [hVp80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)),
          readU64_eq_of_memEqRange (s2 := s) (by rw [hDT80]; omega) (fun x hx => hMem3_lt248 destTok hRDT ndDT x (by unfold inSpan at hx; unfold inSpanNat; rw [hDT80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))]
      exact (((hWf n dex ix progId hP0).2 vaultPda destTok hRVp hRDT ndVp ndDT hne).2).elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 10240) h)) (fun h => Or.inr (Nat.le_trans (Nat.le_add_right _ 10240) h))) hX
  have hPostOwn21 : ∀ (a : AccountView), ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + 88 < 2 ^ 64 →
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) := fun a hALo hAHi => by
    have hAO := ownerPtr_toNat (a := a) (by omega)
    exact readPubkey_eq_of_mem_agree (by rw [hAO]; omega) (by rw [hAO]; omega) fun x hxLo _ => hSufM x hxLo id
  refine ⟨n, dex, mkt, destTok, vaultPda, ix, progId, hP0,
    hRDex, hRMkt, hRDT, hRVp, ndDex, ndMkt, ndDT, ndVp, hDexLen, hMktLen, hMktDex.symm, hVpKey,
    (hOwnEq3 vaultPda hRVp ndVp).symm.trans hGen.2.2.2.1,
    (hOwnEq3 destTok hRDT ndDT).symm.trans hGen.2.2.2.2.1,
    (hPostOwn21 vaultPda hVpLo (by omega)).trans hVpOwnX,
    (hPostOwn21 destTok hDTLo (by omega)).trans hDTOwnX, ?_, ?_, ?_, ?_⟩
  · intro percProgId dexKey vaultPdaKey vaultBump tcb hCaller hOwn hDel hSig
    rw [← hKeyEq3 dex hRDex ndDex]
    exact hGen.2.2.2.2.2.1 percProgId dexKey vaultPdaKey vaultBump tcb
      (hCall3.trans hCaller) rfl (hVp32Eq.trans hOwn) (hVp72Eq.trans hDel) (hVpSigEq.trans hSig)
  · intro dexKey vaultPdaKey hDexK hVpNat _ hVpDel
    let hCpi2 := safeSplCpiHandler dexKey vaultPdaKey
    change Program.handleClaimReward input { s with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 }
    have hDTNat3 : p3.readU32 (AccountView.dataPtr destTok + 109) = 0 :=
      hGen.2.2.2.2.2.2.2.1.mp (hVp109Eq.trans hVpNat)
    have hX2 := tokenTransferCheckedSigned_swap_to_safe dexKey vaultPdaKey tokProg vaultPda mint destTok vaultPda _ dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump p3 sX hCpi3 (by omega) hSp3Hi
      hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega)
      (by rw [hDK]; omega) (by rw [hDK]; omega) ((hKeyEq3 tokProg hRTok ndTok).trans hTokKey)
      (hVp109Eq.trans hVpNat) hDTNat3 (hVp72Eq.trans hVpDel)
      (fun _ => (hKeyEq3 dex hRDex ndDex).trans hDexK)
      (fun hne => nonAlias_of_wf_mem hWf hP0 hRVp hRDT ndVp ndDT hne (hKeyEq3 vaultPda hRVp ndVp) (hKeyEq3 destTok hRDT ndDT)) hX
    have hX2' : CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda _ dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump { p3 with cpiHandler := hCpi2 } =
        .ok () { sX with cpiHandler := hCpi2 } := hX2
    have hSuf2 := hSuf.1 hCpi2 sX s' () kX
    unfold Program.handleClaimReward
    refine bind_ok_intro ((cfs_parseStrict7 (R := fun _ => False) input PErr.aliasedAccounts).1 hCpi2 s s _ h0) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h1) ?_
    refine bind_ok_intro ((cfs_requireSigner (R := fun _ => False) rewAuth).1 hCpi2 s s () h2) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) dex).1 hCpi2 s s () h3) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) mkt).1 hCpi2 s s () h4) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) vaultPda).1 hCpi2 s s () h5) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) destTok).1 hCpi2 s s () h6) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) dex progId DexOff.size MAGIC_DEX).1 hCpi2 s s () h7) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) mkt progId MktOff.size MAGIC_MARKET).1 hCpi2 s s () h8) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () h9) ?_
    refine bind_ok_intro ((cfs_checkDexVaultAndMint (R := fun _ => False) _ _ _ _).1 hCpi2 s s () h10) ?_
    refine bind_ok_intro ((cfs_requireKeyNe (R := fun _ => False) _ _ _).1 hCpi2 s s () h11) ?_
    refine bind_ok_intro ((cfs_pubkeyIsZero (R := fun _ => False) _).1 hCpi2 s s isZ h12) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h13) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () h14) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s reqAmt h15) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s avail h16) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h17) ?_
    refine bind_ok_intro ((cfs_subU64At_exact (base := AccountView.dataPtr mkt) (off := MktOff.rewardAccrued) (amt := if reqAmt == 0 then avail else reqAmt)
      (by have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)).1 hCpi2 s p1 () hp1) ?_
    refine bind_ok_intro ((cfs_subU64At_in (R := R21) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)).1 hCpi2 p1 p2 () hp2) ?_
    refine bind_ok_intro ((cfs_subU64At_in (R := R21) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)).1 hCpi2 p2 p3 () hp3) ?_
    refine bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 p3 p3 dec hp4) ?_
    refine bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 p3 p3 bump hp5) ?_
    exact bind_ok_intro hX2' hSuf2
  · intro x hxLo hND hNM hNVp hNDT
    rw [hSufM x hxLo id, hGen.2.2.2.2.2.2.1 x hxLo hNVp hNDT, hMem3 x hxLo (fun h => h.elim hND hNM)]
  · intro hDTNat hDTNeD hDTNeM
    have hDTD := dataPtr_toNat (a := destTok) (by omega)
    have hDT109 : p3.readU32 (AccountView.dataPtr destTok + 109) = 0 := by
      have h109 : (AccountView.dataPtr destTok + 109).toNat = destTok.toNat + 197 := by
        rw [u64_add_toNat_noWrap (by rw [hDTD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hDTD]; rfl
      rw [readU32_eq_of_mem_agree (s2 := s) (by rw [h109]; omega) (by rw [h109]; omega) fun x _ hx =>
        hMem3_lt248 destTok hRDT ndDT x (by unfold inSpanNat at hx ⊢; rw [h109] at hx; omega)]
      exact hDTNat
    have ⟨hBalLe, hDTM⟩ := hGen.2.2.2.2.2.2.2.2 hDT109
      (fun hne => nonAlias_of_wf_mem hWf hP0 hRVp hRDT ndVp ndDT hne (hKeyEq3 vaultPda hRVp ndVp) (hKeyEq3 destTok hRDT ndDT))
    have hNotR21DT : ∀ x, inSpanNat destTok 253 x → ¬ R21 x := fun x hx hIn =>
      hIn.elim (not_inSpanNat_data_of_ne_acc hWf hP0 hRDT hRDex ndDT ndDex hDTNeD hDexLen x hx)
               (fun h360 => not_inSpanNat_data_of_ne_acc hWf hP0 hRDT hRMkt ndDT ndMkt hDTNeM hMktLen x hx
                 (by unfold inSpanNat at h360 ⊢; rw [u64_add_toNat_noWrap (by have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)] at h360; have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega))
    have hBalPre : UserSecurity.splBalance p3 destTok = UserSecurity.splBalance s destTok :=
      splBalance_eq_of_mem_agree hDTLo (by omega) fun x hxLo hxDT => hMem3 x hxLo (hNotR21DT x hxDT)
    have hBalPost : UserSecurity.splBalance s' destTok = UserSecurity.splBalance sX destTok :=
      splBalance_eq_of_mem_agree hDTLo (by omega) fun x hxLo _ => hSufM x hxLo id
    have hDTNeVp : destTok ≠ vaultPda := fun heq => hDTNeVpK (by rw [heq]; exact hVpKey)
    have hNotVp : ∀ x, inSpanNat destTok 253 x → ¬ inSpanNat vaultPda 253 x := fun x hxD hxV => by
      have hDisj := ((hWf n dex ix progId hP0).2 destTok vaultPda hRDT hRVp ndDT ndVp hDTNeVp).2
      unfold inSpanNat at hxD hxV; rcases hDisj with h1 | h2 <;> omega
    refine ⟨by rw [hBalPost, ← hBalPre]; exact hBalLe, fun x hxDT hNotAmt => ?_⟩
    rw [hSufM x (by unfold inSpanNat at hxDT; omega) id,
        hDTM x hxDT hNotAmt (Or.inr (hNotVp x hxDT)),
        hMem3 x (by unfold inSpanNat at hxDT; omega) (hNotR21DT x hxDT)]

end Percolator.Verify.ChainOpSplSwaps
