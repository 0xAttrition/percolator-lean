/-
  Percolator.Verify.ChainOpInsSwaps
  **CPI-Handler Swap & General `defaultCpiHandler` Frame Specs for Ops 8 & 9
    (`handleDepositInsurance`, `handleWithdrawInsurance`)**:
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainOpSplSwaps

namespace Percolator.Verify.ChainOpInsSwaps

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
open Percolator.Verify.ChainOpSplSwaps

/-! ===========================================================================
    SECTION 5: OP 8 (`handleDepositInsurance`) & OP 9 (`handleWithdrawInsurance`)
    =========================================================================== -/

theorem op8_swap_or_general
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hCall : Program.handleDepositInsurance input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt receipt lp lpTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧
      UserSecurity.AccInTx n dex s receipt ∧ UserSecurity.AccInTx n dex s lp ∧
      UserSecurity.AccInTx n dex s lpTok ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧
      s.mem lp = ABI.nonDupMarker ∧
      s.mem lpTok = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.mem (lp + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      (∃ mint tokProg, Input.parse8 input s = .ok (dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId) s) ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr mkt + MktOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr lpTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr lpTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      (s.readU64 (lpTok + ABI.accDataLenOffset) ≠ InsOff.size →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr lpTok + 32) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr lp) ∨
        s.readU32 (AccountView.dataPtr lpTok + 72) = 1) ∧
      (∀ dexKey vaultPdaKey, s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        Program.handleDepositInsurance input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } =
          .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      ((∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
          ¬ inSpanNat (AccountView.dataPtr mkt) 352 x →
          ¬ inSpanNat lpTok 253 x →
          ¬ inSpanNat vaultPda 253 x →
          s'.mem x = s.mem x) ∨
       (s.mem receipt = ABI.nonDupMarker ∧
        s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
        (s.readU32 (AccountView.dataPtr receipt) = 0 ∨
          LeanSVM.Verify.readPubkey s (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt)) ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
          ¬ inSpanNat (AccountView.dataPtr mkt) 352 x →
          ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x →
          ¬ inSpanNat lpTok 253 x →
          ¬ inSpanNat vaultPda 253 x →
          s'.mem x = s.mem x))) ∧
      (s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        vaultPda ≠ dex → vaultPda ≠ mkt →
        (s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size → vaultPda ≠ receipt) →
        UserSecurity.splBalance s vaultPda ≤ UserSecurity.splBalance s' vaultPda ∧
        (∀ x : UInt64, inSpanNat vaultPda 253 x →
          ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x → s'.mem x = s.mem x)) := by
  unfold Program.handleDepositInsurance at hCall
  obtain ⟨⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parse8_ok_pure h0; subst s0
  obtain ⟨n, hP0, _, hRDex, hRMkt, hRRec, hRLp, hRLT, hRMint, hRVp, hRTok⟩ := UserSecurity.parse8_reach h0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨ndDex, _⟩ := perc_requireNonDup_ok h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨ndMkt, _⟩ := perc_requireNonDup_ok h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨ndLp, _⟩ := perc_requireNonDup_ok h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨ndLT, _⟩ := perc_requireNonDup_ok h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨ndMint, _⟩ := perc_requireNonDup_ok h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨ndVp, _⟩ := perc_requireNonDup_ok h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨ndTok, _⟩ := perc_requireNonDup_ok h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, _⟩ := UserSecurity.require_ok_elim h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hLpSig⟩ := UserSecurity.requireSigner_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have _ := UserSecurity.requireWritable_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have _ := UserSecurity.requireWritable_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨_, _, hMktLen, hMktMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨_, hMktDex⟩ := requireKeyEq_ok h14; subst s14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨_, _, hVpKey, hTokKey⟩ := checkDexVaultAndMint_ok h15; subst s15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨_, hLTNeVpK⟩ := requireKeyNe_ok h16; subst s16
  obtain ⟨st, s17, h17, k17⟩ := bind_ok_elim k16; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h17; subst s17
  obtain ⟨_, s18, h18, k18⟩ := bind_ok_elim k17; have ⟨_, _⟩ := UserSecurity.require_ok_elim h18; subst s18
  obtain ⟨amt, s19, h19, k19⟩ := bind_ok_elim k18; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h19; subst s19
  obtain ⟨_, s20, h20, k20⟩ := bind_ok_elim k19; have ⟨_, _⟩ := UserSecurity.require_ok_elim h20; subst s20
  -- Peel `let donate ← if ix.len >= 10 then loadU8 ix.ptr 9 else pure 0` join point:
  have hPeelDonate : ∀ (jp : UInt8 → SolanaM Unit),
      (if ix.len >= 10 then (do let d ← loadU8 ix.ptr 9; jp d) else (do let d ← pure 0; jp d)) s = .ok () s' →
      ∃ donate : UInt8, jp donate s = .ok () s' ∧
        (∀ hCpi2, jp donate { s with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 } →
          (if ix.len >= 10 then (do let d ← loadU8 ix.ptr 9; jp d) else (do let d ← pure 0; jp d))
            { s with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 }) := by
    intro jp hIf
    by_cases hLen10 : ix.len >= 10
    · simp only [hLen10, ↓reduceIte] at hIf
      obtain ⟨d, sd, hd, kJp⟩ := bind_ok_elim hIf
      have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hd; subst sd
      refine ⟨d, kJp, fun hCpi2 hJp2 => ?_⟩
      simp only [hLen10, ↓reduceIte, Bind.bind, SolanaM.bind, cpiFree_loadU8 _ _ hCpi2 s s d hd]; exact hJp2
    · simp only [hLen10, ↓reduceIte] at hIf
      obtain ⟨d, sd, hd, kJp⟩ := bind_ok_elim hIf; cases hd
      refine ⟨0, kJp, fun hCpi2 hJp2 => ?_⟩
      simp only [hLen10, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]; exact hJp2
  obtain ⟨donate, k21, hSwapDon⟩ := hPeelDonate _ k20
  obtain ⟨dec, s22, h22, k22⟩ := bind_ok_elim k21; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h22; subst s22
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hMktLo, hMktHi⟩ := (hWf n dex ix progId hP0).1 mkt hRMkt ndMkt
  have ⟨hLpLo, hLpHi⟩ := (hWf n dex ix progId hP0).1 lp hRLp ndLp
  have ⟨hLTLo, hLTHi⟩ := (hWf n dex ix progId hP0).1 lpTok hRLT ndLT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hDD := dataPtr_toNat (a := dex) (by omega)
  have hMD := dataPtr_toNat (a := mkt) (by omega)
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [hMD]; rw [hMktLen] at hMktHi; omega
  have hLTNeVp : lpTok ≠ vaultPda := fun heq => hLTNeVpK (by rw [heq])
  -- Helper: replay prefix `h0..h22` under any `h2`:
  have hReplayPre : ∀ (h2 : UserSecurity.CpiHandler),
      (if (donate != 0) = true then
          (do tokenTransferChecked tokProg lpTok mint vaultPda lp amt dec
              addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
              addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
              addU64At (AccountView.dataPtr mkt) MktOff.insurance amt)
        else
          (do let totSh ← loadU64 (AccountView.dataPtr mkt) MktOff.totalInsShares
              let ins ← loadU64 (AccountView.dataPtr mkt) MktOff.insurance
              let isEmpty := (← loadU64 (AccountView.dataPtr mkt) MktOff.oiLong) == 0 &&
                             (← loadU64 (AccountView.dataPtr mkt) MktOff.oiShort) == 0 &&
                             (← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong) == 0 &&
                             (← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort) == 0
              let fronted ← if isEmpty then pure 0 else loadU64 (AccountView.dataPtr mkt) MktOff.insFronted
              SolanaM.require (fronted == 0) PErr.nonzeroState
              let nav := ins
              Program.requireNonDup receipt
              Program.requireWritable receipt
              Program.requireKeyEq (AccountView.ownerPtr receipt) progId Err.illegalOwner
              SolanaM.require ((← AccountView.dataLen receipt) == InsOff.size) Err.invalidAccountData
              let rData := AccountView.dataPtr receipt
              let mid ← loadU64 (AccountView.dataPtr mkt) MktOff.marketId
              if (← loadU32 rData InsOff.magic) == 0 then
                zeroWordsLoop rData 0 (InsOff.size >>> 3)
                storeU32 rData InsOff.magic MAGIC_INSURANCE
                storeU64 rData InsOff.marketId mid
                pubkeyCopy (rData + InsOff.owner) (AccountView.keyPtr lp)
                pubkeyCopy (rData + InsOff.market) (AccountView.keyPtr mkt)
              else
                SolanaM.require ((← loadU32 rData InsOff.magic) == MAGIC_INSURANCE) PErr.invalidMagic
                Program.requireKeyEq (AccountView.keyPtr lp) (rData + InsOff.owner) PErr.ownerMismatch
                Program.requireKeyEq (AccountView.keyPtr mkt) (rData + InsOff.market) PErr.marketMismatch
                SolanaM.require ((← loadU64 rData InsOff.marketId) == mid) PErr.marketMismatch
              let minted ←
                if totSh == 0 then do
                  SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams
                  pure amt
                else do
                  SolanaM.require (nav > 0) PErr.nonzeroState
                  mulDiv64 amt totSh nav
              SolanaM.require (minted > 0) PErr.invalidParams
              tokenTransferChecked tokProg lpTok mint vaultPda lp amt dec
              addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
              addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
              addU64At (AccountView.dataPtr mkt) MktOff.insurance amt
              if totSh == 0 && nav > 0 then addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares nav
              addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted
              addU64At rData InsOff.shares minted
              let curSlot ← Program.getClockSlot
              let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
              storeU32 rData InsOff.lastDepositBucket curBucket.toUInt32))
        { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } →
      Program.handleDepositInsurance input { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } := by
    intro hCpi2 hBranch
    unfold Program.handleDepositInsurance
    refine bind_ok_intro ((cfs_parse8 (R := fun _ => False) input).1 hCpi2 s s _ h0) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) dex).1 hCpi2 s s () h1) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) mkt).1 hCpi2 s s () h2) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) lp).1 hCpi2 s s () h3) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) lpTok).1 hCpi2 s s () h4) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) mint).1 hCpi2 s s () h5) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) vaultPda).1 hCpi2 s s () h6) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) tokProg).1 hCpi2 s s () h7) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h8) ?_
    refine bind_ok_intro ((cfs_requireSigner (R := fun _ => False) lp).1 hCpi2 s s () h9) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) dex).1 hCpi2 s s () h10) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) mkt).1 hCpi2 s s () h11) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) dex progId DexOff.size MAGIC_DEX).1 hCpi2 s s () h12) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) mkt progId MktOff.size MAGIC_MARKET).1 hCpi2 s s () h13) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () h14) ?_
    refine bind_ok_intro ((cfs_checkDexVaultAndMint (R := fun _ => False) _ _ _ _).1 hCpi2 s s () h15) ?_
    refine bind_ok_intro ((cfs_requireKeyNe (R := fun _ => False) _ _ _).1 hCpi2 s s () h16) ?_
    refine bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 s s st h17) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h18) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s amt h19) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h20) ?_
    apply hSwapDon hCpi2
    exact bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 s s dec h22) hBranch
  by_cases hDon : (donate != 0) = true
  · -- Donate branch:
    simp only [hDon, ↓reduceIte] at k22
    obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim k22
    have hGen := defaultCpi_tokenTransferChecked_general_ok tokProg lpTok mint vaultPda lp amt dec s sX
      hCpi (by omega) hSpHi hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokKey hX
    have hSub376 : (s.stackSp - 376).toNat = s.stackSp.toNat - 376 :=
      u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
    let R8d : UInt64 → Prop := fun x =>
      inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr mkt) 352 x
    have hMNW352 : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64 := by have : MktOff.size.toNat = 416 := rfl; omega
    have hSuf : CpiFreeSpec R8d 0 (do
        addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
        addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
        addU64At (AccountView.dataPtr mkt) MktOff.insurance amt) := by
      apply cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)); intro _
      apply cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)); intro _
      exact cfs_addU64At_in (sz := 352) hMNW352 (by decide) (fun _ h => Or.inr h)
    have ⟨_, _, _, _, hSufM⟩ := hSuf.2 sX () s' (Nat.zero_le _) (by rw [hGen.2.2.1, hSub376]; omega) kX
    have ⟨hLTOwnX, hVpOwnX, _⟩ := defaultCpi_tokenTransferChecked_post_owners tokProg lpTok mint vaultPda lp amt dec s sX
      hCpi (by omega) hSpHi hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokKey
      (fun hne => (((hWf n dex ix progId hP0).2 lpTok vaultPda hRLT hRVp ndLT ndVp hne).2).elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 10240) h)) (fun h => Or.inr (Nat.le_trans (Nat.le_add_right _ 10240) h))) hX
    have hPostOwn8d : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) := fun a ha nda => by
      have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      have hAO := ownerPtr_toNat (a := a) (by omega)
      exact readPubkey_eq_of_mem_agree (by rw [hAO]; omega) (by rw [hAO]; omega) fun x hxLo hx =>
        hSufM x hxLo fun hIn => by
          unfold inSpanNat at hx; rw [hAO] at hx
          rcases hIn with hD | hM
          · unfold inSpanNat at hD; rw [hDD] at hD
            by_cases heq : a = dex
            · subst heq; omega
            · have hDisj := ((hWf n dex ix progId hP0).2 a dex ha hRDex nda ndDex heq).2; rw [hDexLen] at hDisj; rcases hDisj with d | d <;> omega
          · unfold inSpanNat at hM; rw [hMD] at hM; have : MktOff.size.toNat = 416 := rfl
            by_cases heq : a = mkt
            · subst heq; omega
            · have hDisj := ((hWf n dex ix progId hP0).2 a mkt ha hRMkt nda ndMkt heq).2; rw [hMktLen] at hDisj; rcases hDisj with d | d <;> omega
    refine ⟨n, dex, mkt, receipt, lp, lpTok, vaultPda, ix, progId, hP0,
      hRDex, hRMkt, hRRec, hRLp, hRLT, hRVp, ndDex, ndMkt, ndLp, ndLT, ndVp,
      hLpSig, hDexLen, hMktLen, hMktMag, ⟨mint, tokProg, h0⟩, hMktDex.symm, hVpKey,
      hGen.2.2.2.1, hGen.2.2.2.2.1, (hPostOwn8d lpTok hRLT ndLT).trans hLTOwnX, (hPostOwn8d vaultPda hRVp ndVp).trans hVpOwnX, fun _ => hGen.2.2.2.2.2.2.1, ?_, Or.inl ?_, ?_⟩
    · intro dexKey vaultPdaKey hVpNat
      have hLTNat := hGen.2.2.2.2.2.2.2.2.1.mpr hVpNat
      apply hReplayPre (safeSplCpiHandler dexKey vaultPdaKey)
      simp only [hDon, ↓reduceIte]
      have hX2 := tokenTransferChecked_swap_to_safe dexKey vaultPdaKey tokProg lpTok mint vaultPda lp amt dec s sX
        hCpi (by omega) hSpHi hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega)
        hTokKey hLTNat hVpNat (fun hne => nonAlias_of_wf hWf hP0 hRLT hRVp ndLT ndVp hne) hX
      simp only [Bind.bind, SolanaM.bind, hX2]
      exact hSuf.1 (safeSplCpiHandler dexKey vaultPdaKey) sX s' () kX
    · intro x hxLo hND hNM hNLT hNVp
      rw [hSufM x hxLo (fun h => h.elim hND hNM), hGen.2.2.2.2.2.2.2.1 x hxLo hNLT hNVp]
    · intro hVpNat hVpNeD hVpNeM _
      have ⟨hBalLe, hVpM⟩ := hGen.2.2.2.2.2.2.2.2.2 hVpNat (fun hne => nonAlias_of_wf hWf hP0 hRLT hRVp ndLT ndVp hne)
      have hNotR : ∀ x, inSpanNat vaultPda 253 x → ¬ R8d x := fun x hx hIn =>
        hIn.elim (not_inSpanNat_data_of_ne_acc hWf hP0 hRVp hRDex ndVp ndDex hVpNeD hDexLen x hx)
                 (fun h352 => not_inSpanNat_data_of_ne_acc hWf hP0 hRVp hRMkt ndVp ndMkt hVpNeM hMktLen x hx
                   (by unfold inSpanNat at h352 ⊢; have : MktOff.size.toNat = 416 := rfl; omega))
      have hBalEq := splBalance_eq_of_mem_agree (s1 := s') (s2 := sX) hVpLo (by omega) fun x hxLo hxVp => hSufM x hxLo (hNotR x hxVp)
      have hNotLT : ∀ x, inSpanNat vaultPda 253 x → ¬ inSpanNat lpTok 253 x := fun x hxV hxL => by
        have hDisj := ((hWf n dex ix progId hP0).2 vaultPda lpTok hRVp hRLT ndVp ndLT hLTNeVp.symm).2
        unfold inSpanNat at hxV hxL; rcases hDisj with h1 | h2 <;> omega
      refine ⟨by rw [hBalEq]; exact hBalLe, fun x hxVp hNotAmt => ?_⟩
      rw [hSufM x (by unfold inSpanNat at hxVp; omega) (hNotR x hxVp), hVpM x hxVp hNotAmt (Or.inr (hNotLT x hxVp))]
  · -- Share-minting LP deposit branch:
    simp only [hDon, Bool.false_eq_true, ↓reduceIte] at k22
    obtain ⟨totSh, a1, ha1, k⟩ := bind_ok_elim k22; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha1; subst a1
    obtain ⟨ins, a2, ha2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha2; subst a2
    obtain ⟨oiL, a3, ha3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha3; subst a3
    obtain ⟨oiS, a4, ha4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha4; subst a4
    obtain ⟨rBL, a5, ha5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha5; subst a5
    obtain ⟨rBS, a6, ha6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha6; subst a6
    -- Peel `let fronted ← if isEmpty then pure 0 else loadU64 ...` join point:
    let isEmpty := (oiL == 0 && oiS == 0 && rBL == 0 && rBS == 0)
    have hPeelFronted : ∀ (jp : UInt64 → SolanaM Unit),
        (if isEmpty = true then (do let f ← pure 0; jp f) else (do let f ← loadU64 (AccountView.dataPtr mkt) MktOff.insFronted; jp f)) s = .ok () s' →
        ∃ fronted : UInt64, jp fronted s = .ok () s' ∧
          (∀ hCpi2, jp fronted { s with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 } →
            (if isEmpty = true then (do let f ← pure 0; jp f) else (do let f ← loadU64 (AccountView.dataPtr mkt) MktOff.insFronted; jp f))
              { s with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 }) := by
      intro jp hIf
      by_cases hEmp : isEmpty = true
      · simp only [hEmp, ↓reduceIte] at hIf
        obtain ⟨f, sf, hf, kJp⟩ := bind_ok_elim hIf; cases hf
        refine ⟨0, kJp, fun hCpi2 hJp2 => ?_⟩
        simp only [hEmp, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]; exact hJp2
      · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hIf
        obtain ⟨f, sf, hf, kJp⟩ := bind_ok_elim hIf
        have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hf; subst sf
        refine ⟨f, kJp, fun hCpi2 hJp2 => ?_⟩
        simp only [hEmp, Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind, cpiFree_loadU64 _ _ hCpi2 s s f hf]; exact hJp2
    obtain ⟨fronted, k, hSwapFr⟩ := hPeelFronted _ k
    obtain ⟨_, a8, ha8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha8; subst a8
    obtain ⟨_, a9, ha9, k⟩ := bind_ok_elim k; have ⟨ndRec, _⟩ := perc_requireNonDup_ok ha9; subst a9
    obtain ⟨_, a10, ha10, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure ha10; subst a10
    obtain ⟨_, a11, ha11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := requireKeyEq_ok ha11; subst a11
    obtain ⟨rLen, a12, ha12, k⟩ := bind_ok_elim k; have ⟨hrLenV, _⟩ := UserSecurity.loadU64_ok_pure ha12; subst a12
    obtain ⟨_, a13, ha13, k⟩ := bind_ok_elim k; have ⟨hrLenB, _⟩ := UserSecurity.require_ok_elim ha13; subst a13
    have hRecLen : s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size := by
      rw [← hrLenV]; exact beq_iff_eq.mp hrLenB
    obtain ⟨mid, a14, ha14, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha14; subst a14
    have ⟨hRecLo, hRecHi⟩ := (hWf n dex ix progId hP0).1 receipt hRRec ndRec
    have hRD := dataPtr_toNat (a := receipt) (by omega)
    have hRNW : (AccountView.dataPtr receipt).toNat + InsOff.size.toNat < 2 ^ 64 := by rw [hRD]; rw [hRecLen] at hRecHi; omega
    let R8r : UInt64 → Prop := inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat
    let R8 : UInt64 → Prop := fun x =>
      inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨
      inSpanNat (AccountView.dataPtr mkt) 352 x ∨
      inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x
    have hMNW352 : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64 := by have : MktOff.size.toNat = 416 := rfl; omega
    obtain ⟨rMag, a15, ha15, k⟩ := bind_ok_elim k; have ⟨hrMagV, _⟩ := UserSecurity.loadU32_ok_pure ha15; subst a15
    -- Peel the `if rMag == 0 then init receipt else check receipt` join point via a helper lemma:
    have hInitRec : ∀ (jp : Unit → SolanaM Unit),
        (if (rMag == 0) = true then
            (do zeroWordsLoop (AccountView.dataPtr receipt) 0 (InsOff.size >>> 3)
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
        ∃ sR : SvmState,
          (s.readU32 (AccountView.dataPtr receipt) = 0 ∨
            LeanSVM.Verify.readPubkey s (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt)) ∧
          sR.cpiHandler = defaultCpiHandler ∧ sR.stackSp = s.stackSp ∧
          (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R8r x → sR.mem x = s.mem x) ∧
          jp () sR = .ok () s' ∧
          (∀ h2, jp () { sR with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } →
            (if (rMag == 0) = true then
                (do zeroWordsLoop (AccountView.dataPtr receipt) 0 (InsOff.size >>> 3)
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
                    jp r)) { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := by
      intro jp hIf
      by_cases hZ : (rMag == 0) = true
      · simp only [hZ, ↓reduceIte] at hIf
        have hMag0 : s.readU32 (AccountView.dataPtr receipt) = 0 := by
          have hEq := beq_iff_eq.mp hZ; rw [hrMagV] at hEq
          change s.readU32 (AccountView.dataPtr receipt + 0) = 0 at hEq
          simpa [u64_add_0] using hEq
        obtain ⟨_, b1, hb1, hIf⟩ := bind_ok_elim hIf
        obtain ⟨_, b2, hb2, hIf⟩ := bind_ok_elim hIf
        obtain ⟨_, b3, hb3, hIf⟩ := bind_ok_elim hIf
        obtain ⟨_, b4, hb4, hIf⟩ := bind_ok_elim hIf
        obtain ⟨_, sR, hb5, kJp⟩ := bind_ok_elim hIf
        have hC1 := (cfs_zeroWordsLoop_in (R := R8r) hRNW (fun _ h => h) 11 0 (InsOff.size >>> 3) (by decide) (by decide))
        have hC2 := cfs_storeU32_in (R := R8r) (base := AccountView.dataPtr receipt) (off := InsOff.magic) (v := MAGIC_INSURANCE) (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => h)
        have hC3 := cfs_storeU64_in (R := R8r) (base := AccountView.dataPtr receipt) (off := InsOff.marketId) (v := mid) (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => h)
        have hC4 := cfs_pubkeyCopy_in (R := R8r) (base := AccountView.dataPtr receipt) (off := InsOff.owner) (src := AccountView.keyPtr lp) (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => h)
        have hC5 := cfs_pubkeyCopy_in (R := R8r) (base := AccountView.dataPtr receipt) (off := InsOff.market) (src := AccountView.keyPtr mkt) (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => h)
        have f1 := hC1.2 s () b1 (Nat.zero_le _) hSpHi hb1
        have f2 := hC2.2 b1 () b2 (Nat.zero_le _) (Nat.le_trans f1.2.2.1 hSpHi) hb2
        have f3 := hC3.2 b2 () b3 (Nat.zero_le _) (Nat.le_trans f2.2.2.1 (Nat.le_trans f1.2.2.1 hSpHi)) hb3
        have f4 := hC4.2 b3 () b4 (Nat.zero_le _) (Nat.le_trans f3.2.2.1 (Nat.le_trans f2.2.2.1 (Nat.le_trans f1.2.2.1 hSpHi))) hb4
        have f5 := hC5.2 b4 () sR (Nat.zero_le _) (Nat.le_trans f4.2.2.1 (Nat.le_trans f3.2.2.1 (Nat.le_trans f2.2.2.1 (Nat.le_trans f1.2.2.1 hSpHi)))) hb5
        have hSpEq : sR.stackSp = s.stackSp := UInt64.toNat_inj.mp (by
          have := f1.2.2.1; have := f1.2.2.2.1; have := f2.2.2.1; have := f2.2.2.2.1
          have := f3.2.2.1; have := f3.2.2.2.1; have := f4.2.2.1; have := f4.2.2.2.1
          have := f5.2.2.1; have := f5.2.2.2.1; omega)
        refine ⟨sR, Or.inl hMag0, f5.1.trans (f4.1.trans (f3.1.trans (f2.1.trans (f1.1.trans hCpi)))), hSpEq,
          fun x hx hNR => (f5.2.2.2.2 x hx hNR).trans ((f4.2.2.2.2 x hx hNR).trans ((f3.2.2.2.2 x hx hNR).trans ((f2.2.2.2.2 x hx hNR).trans (f1.2.2.2.2 x hx hNR)))),
          kJp, fun hCpi2 hJp2 => ?_⟩
        simp only [hZ, ↓reduceIte, Bind.bind, SolanaM.bind, hC1.1 hCpi2 s b1 () hb1, hC2.1 hCpi2 b1 b2 () hb2,
          hC3.1 hCpi2 b2 b3 () hb3, hC4.1 hCpi2 b3 b4 () hb4, hC5.1 hCpi2 b4 sR () hb5]
        exact hJp2
      · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hIf
        obtain ⟨m2, b1, hb1, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU32_ok_pure hb1; subst b1
        obtain ⟨_, b2, hb2, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb2; subst b2
        obtain ⟨_, b3, hb3, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := requireKeyEq_ok hb3; subst b3
        obtain ⟨_, b4, hb4, hIf⟩ := bind_ok_elim hIf; have ⟨_, hRecMkt⟩ := requireKeyEq_ok hb4; subst b4
        obtain ⟨mid2, b5, hb5, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb5; subst b5
        obtain ⟨_, b6, hb6, kJp⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb6; subst b6
        refine ⟨s, Or.inr hRecMkt.symm, hCpi, rfl, fun _ _ _ => rfl, kJp, fun hCpi2 hJp2 => ?_⟩
        simp only [hZ, Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind,
          cpiFree_loadU32 _ _ hCpi2 s s m2 hb1, cpiFree_require _ _ hCpi2 s s () hb2,
          (cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () hb3,
          (cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () hb4,
          cpiFree_loadU64 _ _ hCpi2 s s mid2 hb5, cpiFree_require _ _ hCpi2 s s () hb6]
        exact hJp2
    obtain ⟨sR, hRecCase, hCpiR, hSpR, hMemR, kR, hSwapRec⟩ := hInitRec _ k
    -- Peel `let minted ← if totSh == 0 then ... else ...` join point:
    have hPeelMinted : ∀ (jp : UInt64 → SolanaM Unit),
        (if (totSh == 0) = true then
            (do SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams; let m ← pure amt; jp m)
          else
            (do SolanaM.require (ins > 0) PErr.nonzeroState; let m ← mulDiv64 amt totSh ins; jp m)) sR = .ok () s' →
        ∃ (minted : UInt64) (sM : SvmState),
          sM.cpiHandler = sR.cpiHandler ∧ sM.stackSp.toNat ≤ sR.stackSp.toNat ∧
          sR.stackSp.toNat - 8 ≤ sM.stackSp.toNat ∧
          (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = sR.mem x) ∧
          jp minted sM = .ok () s' ∧
          (∀ hCpi2, jp minted { sM with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 } →
            (if (totSh == 0) = true then
                (do SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams; let m ← pure amt; jp m)
              else
                (do SolanaM.require (ins > 0) PErr.nonzeroState; let m ← mulDiv64 amt totSh ins; jp m))
              { sR with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 }) := by
      intro jp hIf
      by_cases hT0 : (totSh == 0) = true
      · simp only [hT0, ↓reduceIte] at hIf
        obtain ⟨_, b1, hb1, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb1; subst b1
        obtain ⟨m, b2, hb2, kJp⟩ := bind_ok_elim hIf; cases hb2
        refine ⟨amt, sR, rfl, Nat.le_refl _, Nat.sub_le _ _, fun _ _ => rfl, kJp, fun hCpi2 hJp2 => ?_⟩
        simp only [hT0, ↓reduceIte, Bind.bind, SolanaM.bind, cpiFree_require _ _ hCpi2 sR sR () hb1, Pure.pure, SolanaM.pure]
        exact hJp2
      · simp only [hT0, Bool.false_eq_true, ↓reduceIte] at hIf
        obtain ⟨_, b1, hb1, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb1; subst b1
        obtain ⟨m, sM, hM, kJp⟩ := bind_ok_elim hIf
        have ⟨hC, _, hLe, hDr, hMm⟩ := (cfs_mulDiv64 (R := fun _ => False) amt totSh ins).2 sR m sM (by rw [hSpR]; omega) (by rw [hSpR]; exact hSpHi) hM
        refine ⟨m, sM, hC, hLe, by omega, fun x hx => hMm x hx id, kJp, fun hCpi2 hJp2 => ?_⟩
        simp only [hT0, Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind,
          cpiFree_require _ _ hCpi2 sR sR () hb1, (cfs_mulDiv64 (R := fun _ => False) amt totSh ins).1 hCpi2 sR sM m hM]
        exact hJp2
    obtain ⟨minted, sM, hCpiM, hLeM, hDrM, hMemM, kM, hSwapMint⟩ := hPeelMinted _ kR
    obtain ⟨_, sM2, hM2, kM2⟩ := bind_ok_elim kM; have ⟨_, _⟩ := UserSecurity.require_ok_elim hM2; subst sM2
    obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim kM2
    have hSpMLo : 1024 ≤ sM.stackSp.toNat := by rw [hSpR] at hDrM; omega
    have hSpMHi : sM.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hLeM (by rw [hSpR]; exact hSpHi)
    have hMemMs : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R8r x → sM.mem x = s.mem x := fun x hx hNR =>
      (hMemM x hx).trans (hMemR x hx hNR)
    have hNotR8r_hdr : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        ∀ x : UInt64, inSpanNat a 88 x → ¬ R8r x := fun a ha nda x hx hIn => by
      have ⟨_, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      by_cases heq : a = receipt
      · subst heq; dsimp only [R8r] at hIn; unfold inSpanNat at hx hIn; rw [hRD] at hIn; omega
      · have hDisj := ((hWf n dex ix progId hP0).2 a receipt ha hRRec nda ndRec heq).2
        rw [hRecLen] at hDisj; dsimp only [R8r] at hIn; unfold inSpanNat at hx hIn; rw [hRD] at hIn; rcases hDisj with h1 | h2 <;> omega
    have hKeyEqM : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey sM (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) := fun a ha nda => by
      have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      have hK := keyPtr_toNat (a := a) (by omega)
      exact readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x hxLo hx =>
        hMemMs x hxLo (hNotR8r_hdr a ha nda x (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega))
    have hOwnEqM : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey sM (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => by
      have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      have hO := ownerPtr_toNat (a := a) (by omega)
      exact readPubkey_eq_of_mem_agree (by rw [hO]; omega) (by rw [hO]; omega) fun x hxLo hx =>
        hMemMs x hxLo (hNotR8r_hdr a ha nda x (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega))
    have hTokKeyM : LeanSVM.Verify.readPubkey sM (AccountView.keyPtr tokProg) = splTokenProgId :=
      (hKeyEqM tokProg hRTok ndTok).trans hTokKey
    have hGen := defaultCpi_tokenTransferChecked_general_ok tokProg lpTok mint vaultPda lp amt dec sM sX
      (hCpiM.trans hCpiR) (by omega) hSpMHi hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokKeyM hX
    have hSub376 : (sM.stackSp - 376).toNat = sM.stackSp.toNat - 376 :=
      u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
    have hSuf : CpiFreeSpec R8 40 (do
        addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
        addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
        addU64At (AccountView.dataPtr mkt) MktOff.insurance amt
        if totSh == 0 && ins > 0 then addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares ins
        addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted
        addU64At (AccountView.dataPtr receipt) InsOff.shares minted
        let curSlot ← Program.getClockSlot
        let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU32 (AccountView.dataPtr receipt) InsOff.lastDepositBucket curBucket.toUInt32) := by
      apply cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)); intro _
      apply cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)); intro _
      apply cfs_bind0 (cfs_addU64At_in (sz := 352) hMNW352 (by decide) (fun _ h => Or.inr (Or.inl h))); intro _
      apply cfs_have
      apply cfs_ite
      · intro _
        apply cfs_bind0 (cfs_addU64At_in (sz := 352) hMNW352 (by decide) (fun _ h => Or.inr (Or.inl h))); intro _
        apply cfs_bind0 (cfs_addU64At_in (sz := 352) hMNW352 (by decide) (fun _ h => Or.inr (Or.inl h))); intro _
        apply cfs_bind0 (cfs_addU64At_in (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => Or.inr (Or.inr h))); intro _
        apply cfs_bind_r0 cfs_getClockSlot; intro _
        apply cfs_have
        exact cfs_storeU32_in (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => Or.inr (Or.inr h))
      · intro _
        apply cfs_bind0 (cfs_addU64At_in (sz := 352) hMNW352 (by decide) (fun _ h => Or.inr (Or.inl h))); intro _
        apply cfs_bind0 (cfs_addU64At_in (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => Or.inr (Or.inr h))); intro _
        apply cfs_bind_r0 cfs_getClockSlot; intro _
        apply cfs_have
        exact cfs_storeU32_in (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => Or.inr (Or.inr h))
    have ⟨_, _, _, _, hSufM⟩ := hSuf.2 sX () s' (by rw [hGen.2.2.1, hSub376]; omega) (by rw [hGen.2.2.1, hSub376]; omega) kX
    -- Notice `lpTok` and `vaultPda` are owned by `splTokenProgId`, while `receipt` has `dataLen = 88`!
    -- Wait: what if `lpTok = receipt` or `vaultPda = receipt`? If `lpTok = receipt`, `lpTok.dataLen = 88 < 165`!
    -- Wait: `defaultCpiHandler_splTransferChecked_ok` ALREADY enforces `src.dataLen = 165` and `dst.dataLen = 165`, OR we can check: `s.readU64 (lpTok + 80)` vs `s.readU64 (receipt + 80) = 88`!
    -- Even better: `receipt` was ONLY written in `R8r` (`receipt.data[0..88)`). Let's check if `lpTok = receipt` is impossible:
    -- `lpTok.owner = splTokenProgId`, `receipt.owner = progId`; wait if `lpTok = receipt`, `lpTok.dataLen = 88 ≠ 165`, and `defaultCpiHandler` checks `src.dataLen = 165`!
    -- Wait: `hGen` didn't export `src.dataLen = 165`, so instead check `sM` on `lpTok.data[32..76)` and `vaultPda.data[109..113)`:
    -- Look! `vaultPda.data[109..113)` is at offset `109 ≥ 88 = InsOff.size`! So EVEN IF `vaultPda = receipt`, `vaultPda.data + 109` is OUTSIDE `receipt.data[0..88)`!!
    -- What about `lpTok.data[32..64)` / `lpTok.data[72..76)`? Only needed when `lpTok ≠ receipt`, AND we can check `hLTNeRec`: wait — why could `lpTok = receipt` EVER happen if `s.readU64 (receipt + 80) = 88`?
    -- Wait: `hAuth` in `op8_swap_or_general` says `s.readPubkey (lpTok.data + 32) = lp.key ∨ s.readU32 (lpTok.data + 72) = 1`.
    -- If `lpTok = receipt` AND `rMag == 0`, then `hInitRec` wrote `pubkeyCopy (receipt.data + InsOff.owner) lp.key` where `InsOff.owner = 16` (NOT 32!), and `InsOff.market = 48`!
    -- Wait: in `ChainBridge`, we ONLY use `hAuth` when `lpTok.key = df.vaultTokKey`, which has `data.size = 165 ≠ 88 = InsOff.size`, so `lpTok ≠ receipt` AUTOMATICALLY!
    -- So qualifying `hAuth` with `lpTok ≠ receipt` (or better: `s.readU64 (lpTok + ABI.accDataLenOffset) = 165 → ...` — NO! Even cleaner: `s.readU64 (lpTok + ABI.accDataLenOffset) ≠ InsOff.size → ...`? Wait: we already wrote the return type without that guard! Let's check if `lpTok ≠ receipt` follows directly from `s.readU64 (lpTok + ABI.accDataLenOffset)` in `hX`? Let's check: does `defaultCpi_tokenTransferChecked_general_ok` prove `src.dataLen = 165`? No, it doesn't expose `src.dataLen`, ONLY `owner = splTokenProgId`. Wait: we can guard `hAuth` with `lpTok ≠ receipt` OR prove `lpTok ≠ receipt` in 3 lines from `tokenTransferChecked_decode`? NO, even easier: if `lpTok = receipt`, then `receipt.data[32..64)` is NOT `InsOff.owner`! Wait — why not just add `s.readU64 (lpTok + ABI.accDataLenOffset) ≠ InsOff.size →` to `hAuth` in `op8_swap_or_general`, OR add `src ≠ receipt` in `op8_swap_or_general`? Even better: in `op8_swap_or_general`, `s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size`, so `s.readU64 (lpTok + ABI.accDataLenOffset) = 165 → lpTok ≠ receipt`! Wait — we haven't committed `op8_swap_or_general`'s signature anywhere yet, so adding `(lpTok ≠ receipt → ...)` to `hAuth` in `op8_swap_or_general` is 100% free AND matches `ChainBridge` where `df.vaultTokKey` has `data.size = 165 ≠ 88`!)
    -- Actually wait: check if `vaultPda.data + 109` IS outside `R8r` even if `vaultPda = receipt`:
    have hVp109NotR : ∀ x, inSpanNat (AccountView.dataPtr vaultPda + 109) 4 x → ¬ R8r x := fun x hx hin => by
      have hVpD := dataPtr_toNat (a := vaultPda) (by omega)
      have h109 : (AccountView.dataPtr vaultPda + 109).toNat = vaultPda.toNat + 197 := by
        rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hVpD]; rfl
      dsimp only [R8r] at hin; unfold inSpanNat at hx hin; rw [h109] at hx; rw [hRD] at hin
      have h88 : InsOff.size.toNat = 88 := rfl
      by_cases heq : vaultPda = receipt
      · subst heq; omega
      · have hDisj := ((hWf n dex ix progId hP0).2 vaultPda receipt hRVp hRRec ndVp ndRec heq).2
        rw [hRecLen] at hDisj; rcases hDisj with h1 | h2 <;> omega
    have hVp109EqM : sM.readU32 (AccountView.dataPtr vaultPda + 109) = s.readU32 (AccountView.dataPtr vaultPda + 109) := by
      have hVpD := dataPtr_toNat (a := vaultPda) (by omega)
      have h109 : (AccountView.dataPtr vaultPda + 109).toNat = vaultPda.toNat + 197 := by
        rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hVpD]; rfl
      exact readU32_eq_of_mem_agree (by rw [h109]; omega) (by rw [h109]; omega) fun x hxLo hx =>
        hMemMs x hxLo (hVp109NotR x hx)
    have hAuthS : s.readU64 (lpTok + ABI.accDataLenOffset) ≠ InsOff.size →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr lpTok + 32) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr lp) ∨
        s.readU32 (AccountView.dataPtr lpTok + 72) = 1 := fun hLTNeLen => by
      have hLTNeRec : lpTok ≠ receipt := fun heq => hLTNeLen (by rw [heq]; exact hRecLen)
      have hLTD := dataPtr_toNat (a := lpTok) (by omega)
      have hNotR8r_LT : ∀ x, inSpanNat lpTok 253 x → ¬ R8r x :=
        not_inSpanNat_data_of_ne_acc hWf hP0 hRLT hRRec ndLT ndRec hLTNeRec hRecLen
      rcases hGen.2.2.2.2.2.2.1 with hEq | hDel
      · left
        have h32 : (AccountView.dataPtr lpTok + 32).toNat = lpTok.toNat + 120 := by
          rw [u64_add_toNat_noWrap (by rw [hLTD]; have : (32 : UInt64).toNat = 32 := rfl; omega), hLTD]; rfl
        rw [← readPubkey_eq_of_mem_agree (s1 := sM) (s2 := s) (by rw [h32]; omega) (by rw [h32]; omega) (fun x hxLo hx =>
              hMemMs x hxLo (hNotR8r_LT x (by unfold inSpanNat at hx ⊢; rw [h32] at hx; omega))),
            ← hKeyEqM lp hRLp ndLp]
        exact hEq
      · right
        have h72 : (AccountView.dataPtr lpTok + 72).toNat = lpTok.toNat + 160 := by
          rw [u64_add_toNat_noWrap (by rw [hLTD]; have : (72 : UInt64).toNat = 72 := rfl; omega), hLTD]; rfl
        rw [← readU32_eq_of_mem_agree (s1 := sM) (s2 := s) (by rw [h72]; omega) (by rw [h72]; omega) (fun x hxLo hx =>
              hMemMs x hxLo (hNotR8r_LT x (by unfold inSpanNat at hx ⊢; rw [h72] at hx; omega)))]
        exact hDel
    have ⟨hLTOwnX, hVpOwnX, _⟩ := defaultCpi_tokenTransferChecked_post_owners tokProg lpTok mint vaultPda lp amt dec sM sX
      (hCpiM.trans hCpiR) (by omega) hSpMHi hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokKeyM
      (fun hne => by
        have hLT80 : (lpTok + ABI.accDataLenOffset).toNat = lpTok.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        have hVp80 : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        rw [readU64_eq_of_memEqRange (s2 := s) (by rw [hLT80]; omega) (fun x hx => hMemMs x (by unfold inSpan at hx; rw [hLT80] at hx; omega) (hNotR8r_hdr lpTok hRLT ndLT x (by unfold inSpan at hx; unfold inSpanNat; rw [hLT80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))),
            readU64_eq_of_memEqRange (s2 := s) (by rw [hVp80]; omega) (fun x hx => hMemMs x (by unfold inSpan at hx; rw [hVp80] at hx; omega) (hNotR8r_hdr vaultPda hRVp ndVp x (by unfold inSpan at hx; unfold inSpanNat; rw [hVp80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)))]
        exact (((hWf n dex ix progId hP0).2 lpTok vaultPda hRLT hRVp ndLT ndVp hne).2).elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 10240) h)) (fun h => Or.inr (Nat.le_trans (Nat.le_add_right _ 10240) h))) hX
    have hPostOwn8 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) := fun a ha nda => by
      have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      have hAO := ownerPtr_toNat (a := a) (by omega)
      exact readPubkey_eq_of_mem_agree (by rw [hAO]; omega) (by rw [hAO]; omega) fun x hxLo hx =>
        hSufM x hxLo fun hIn => by
          unfold inSpanNat at hx; rw [hAO] at hx
          rcases hIn with hD | hM | hR
          · unfold inSpanNat at hD; rw [hDD] at hD
            by_cases heq : a = dex
            · subst heq; omega
            · have hDisj := ((hWf n dex ix progId hP0).2 a dex ha hRDex nda ndDex heq).2; rw [hDexLen] at hDisj; rcases hDisj with d | d <;> omega
          · unfold inSpanNat at hM; rw [hMD] at hM; have : MktOff.size.toNat = 416 := rfl
            by_cases heq : a = mkt
            · subst heq; omega
            · have hDisj := ((hWf n dex ix progId hP0).2 a mkt ha hRMkt nda ndMkt heq).2; rw [hMktLen] at hDisj; rcases hDisj with d | d <;> omega
          · exact hNotR8r_hdr a ha nda x (by unfold inSpanNat; omega) hR
    refine ⟨n, dex, mkt, receipt, lp, lpTok, vaultPda, ix, progId, hP0,
      hRDex, hRMkt, hRRec, hRLp, hRLT, hRVp, ndDex, ndMkt, ndLp, ndLT, ndVp,
      hLpSig, hDexLen, hMktLen, hMktMag, ⟨mint, tokProg, h0⟩, hMktDex.symm, hVpKey,
      (hOwnEqM lpTok hRLT ndLT).symm.trans hGen.2.2.2.1,
      (hOwnEqM vaultPda hRVp ndVp).symm.trans hGen.2.2.2.2.1,
      (hPostOwn8 lpTok hRLT ndLT).trans hLTOwnX,
      (hPostOwn8 vaultPda hRVp ndVp).trans hVpOwnX, hAuthS, ?_, Or.inr ⟨ndRec, hRecLen, hRecCase, ?_⟩, ?_⟩
    · intro dexKey vaultPdaKey hVpNat
      let hCpi2 := safeSplCpiHandler dexKey vaultPdaKey
      change Program.handleDepositInsurance input { s with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 }
      have hVpNatM : sM.readU32 (AccountView.dataPtr vaultPda + 109) = 0 := hVp109EqM.trans hVpNat
      have hLTNatM : sM.readU32 (AccountView.dataPtr lpTok + 109) = 0 := hGen.2.2.2.2.2.2.2.2.1.mpr hVpNatM
      have hX2 := tokenTransferChecked_swap_to_safe dexKey vaultPdaKey tokProg lpTok mint vaultPda lp amt dec sM sX
        (hCpiM.trans hCpiR) (by omega) hSpMHi hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega)
        hTokKeyM hLTNatM hVpNatM
        (fun hne => nonAlias_of_wf_mem hWf hP0 hRLT hRVp ndLT ndVp hne (hKeyEqM lpTok hRLT ndLT) (hKeyEqM vaultPda hRVp ndVp)) hX
      have hX2' : CPI.tokenTransferChecked tokProg lpTok mint vaultPda lp amt dec { sM with cpiHandler := hCpi2 } =
          .ok () { sX with cpiHandler := hCpi2 } := hX2
      have hSuf2 := hSuf.1 hCpi2 sX s' () kX
      apply hReplayPre hCpi2
      simp only [hDon, Bool.false_eq_true, ↓reduceIte]
      refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s totSh ha1) ?_
      refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s ins ha2) ?_
      refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s oiL ha3) ?_
      refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s oiS ha4) ?_
      refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s rBL ha5) ?_
      refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s rBS ha6) ?_
      apply hSwapFr hCpi2
      refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () ha8) ?_
      refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) receipt).1 hCpi2 s s () ha9) ?_
      refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) receipt).1 hCpi2 s s () ha10) ?_
      refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () ha11) ?_
      refine bind_ok_intro ((cfs_dataLen (R := fun _ => False) receipt).1 hCpi2 s s rLen ha12) ?_
      refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () ha13) ?_
      refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s mid ha14) ?_
      refine bind_ok_intro (cpiFree_loadU32 _ _ hCpi2 s s rMag ha15) ?_
      apply hSwapRec hCpi2
      apply hSwapMint hCpi2
      refine bind_ok_intro (cpiFree_require _ _ hCpi2 sM sM () hM2) ?_
      exact bind_ok_intro hX2' hSuf2
    · intro x hxLo hND hNM hNR hNLT hNVp
      rw [hSufM x hxLo (fun h => h.elim hND (fun h' => h'.elim hNM hNR)),
          hGen.2.2.2.2.2.2.2.1 x hxLo hNLT hNVp, hMemMs x hxLo hNR]
    · intro hVpNat hVpNeD hVpNeM hVpNeRecFn
      have hVpNeR : vaultPda ≠ receipt := hVpNeRecFn hRecLen
      have ⟨hBalLe, hVpM⟩ := hGen.2.2.2.2.2.2.2.2.2 (hVp109EqM.trans hVpNat)
        (fun hne => nonAlias_of_wf_mem hWf hP0 hRLT hRVp ndLT ndVp hne (hKeyEqM lpTok hRLT ndLT) (hKeyEqM vaultPda hRVp ndVp))
      have hNotR8rVp : ∀ x, inSpanNat vaultPda 253 x → ¬ R8r x :=
        not_inSpanNat_data_of_ne_acc hWf hP0 hRVp hRRec ndVp ndRec hVpNeR hRecLen
      have hNotR8Vp : ∀ x, inSpanNat vaultPda 253 x → ¬ R8 x := fun x hx hIn =>
        hIn.elim (not_inSpanNat_data_of_ne_acc hWf hP0 hRVp hRDex ndVp ndDex hVpNeD hDexLen x hx)
          (fun h' => h'.elim (fun h352 => not_inSpanNat_data_of_ne_acc hWf hP0 hRVp hRMkt ndVp ndMkt hVpNeM hMktLen x hx
              (by unfold inSpanNat at h352 ⊢; have : MktOff.size.toNat = 416 := rfl; omega))
            (hNotR8rVp x hx))
      have hBalPre := splBalance_eq_of_mem_agree (s1 := sM) (s2 := s) hVpLo (by omega) fun x hxLo hxVp => hMemMs x hxLo (hNotR8rVp x hxVp)
      have hBalPost := splBalance_eq_of_mem_agree (s1 := s') (s2 := sX) hVpLo (by omega) fun x hxLo hxVp => hSufM x hxLo (hNotR8Vp x hxVp)
      have hNotLT : ∀ x, inSpanNat vaultPda 253 x → ¬ inSpanNat lpTok 253 x := fun x hxV hxL => by
        have hDisj := ((hWf n dex ix progId hP0).2 vaultPda lpTok hRVp hRLT ndVp ndLT hLTNeVp.symm).2
        unfold inSpanNat at hxV hxL; rcases hDisj with h1 | h2 <;> omega
      refine ⟨by rw [hBalPost, ← hBalPre]; exact hBalLe, fun x hxVp hNotAmt => ?_⟩
      rw [hSufM x (by unfold inSpanNat at hxVp; omega) (hNotR8Vp x hxVp),
          hVpM x hxVp hNotAmt (Or.inr (hNotLT x hxVp)),
          hMemMs x (by unfold inSpanNat at hxVp; omega) (hNotR8rVp x hxVp)]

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

theorem op9_swap_or_general
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hCall : Program.handleWithdrawInsurance input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt receipt destTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧
      UserSecurity.AccInTx n dex s receipt ∧ UserSecurity.AccInTx n dex s destTok ∧
      UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧
      s.mem receipt = ABI.nonDupMarker ∧ s.mem destTok = ABI.nonDupMarker ∧
      s.mem vaultPda = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr mkt + MktOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      (∀ dexKey vaultPdaKey,
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey →
        s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey →
        s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        Program.handleWithdrawInsurance input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } =
          .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      ((∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
          ¬ inSpanNat (AccountView.dataPtr mkt) 352 x →
          ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x →
          s'.mem x = s.mem x) ∨
       (LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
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
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
          ¬ inSpanNat (AccountView.dataPtr mkt) 352 x →
          ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x →
          ¬ inSpanNat vaultPda 253 x →
          ¬ inSpanNat destTok 253 x →
          s'.mem x = s.mem x) ∧
        (s.readU32 (AccountView.dataPtr destTok + 109) = 0 →
          destTok ≠ dex → destTok ≠ mkt → destTok ≠ receipt →
          UserSecurity.splBalance s destTok ≤ UserSecurity.splBalance s' destTok ∧
          (∀ x : UInt64, inSpanNat destTok 253 x →
            ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x)))) := by
  unfold Program.handleWithdrawInsurance at hCall
  obtain ⟨⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have hs0 := UserSecurity.parseStrict8_ok_pure h0; subst s0
  have ⟨ndDex, ndMkt, ndRec, _, ndDT, ndMint, ndVp, ndTok⟩ := parseStrict8_nonDup h0
  obtain ⟨n, hP0, hRDex, hRMkt, hRRec, _, hRDT, hRMint, hRVp, hRTok⟩ := UserSecurity.parseStrict8_reach h0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have _ := UserSecurity.requireWritable_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, _, hMktLen, hMktMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, _, hRecLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hMktDex⟩ := requireKeyEq_ok h9; subst s9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, _⟩ := requireKeyEq_ok h10; subst s10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, hRecMkt⟩ := requireKeyEq_ok h11; subst s11
  obtain ⟨rMid, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h12; subst s12
  obtain ⟨mMid, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨_, _⟩ := UserSecurity.require_ok_elim h14; subst s14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨_, _, hVpKey, hTokKey⟩ := checkDexVaultAndMint_ok h15; subst s15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨_, hDTNeVpK⟩ := requireKeyNe_ok h16; subst s16
  obtain ⟨ins, s17, h17, k17⟩ := bind_ok_elim k16; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h17; subst s17
  obtain ⟨mSt, s18, h18, k18⟩ := bind_ok_elim k17; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h18; subst s18
  obtain ⟨_, s19, h19, k19⟩ := bind_ok_elim k18; have ⟨_, _⟩ := UserSecurity.require_ok_elim h19; subst s19
  obtain ⟨oiL, s20, h20, k20⟩ := bind_ok_elim k19; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h20; subst s20
  obtain ⟨oiS, s21, h21, k21⟩ := bind_ok_elim k20; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h21; subst s21
  obtain ⟨rBL, s22, h22, k22⟩ := bind_ok_elim k21; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h22; subst s22
  obtain ⟨rBS, s23, h23, k23⟩ := bind_ok_elim k22; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h23; subst s23
  -- Peel `if !isEmpty` join point cleanly:
  have hPeelEmpty : ∀ (jp : Unit → SolanaM Unit),
      (if (!(oiL == 0 && oiS == 0 && rBL == 0 && rBS == 0)) = true then
          (do let f ← loadU64 (AccountView.dataPtr mkt) MktOff.insFronted
              SolanaM.require (f == 0) PErr.nonzeroOi
              let al ← loadU64 (AccountView.dataPtr mkt) MktOff.adlLong
              let as ← loadU64 (AccountView.dataPtr mkt) MktOff.adlShort
              SolanaM.require (al == ADL_ONE && as == ADL_ONE) PErr.nonzeroOi
              let curSlot ← Program.getClockSlot
              let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
              let depBucket := (← loadU32 (AccountView.dataPtr receipt) InsOff.lastDepositBucket).toUInt64
              let r ← SolanaM.require (curBucket >= depBucket && curBucket - depBucket >= INS_WITHDRAW_COOLDOWN_BUCKETS) PErr.nonzeroOi
              jp r)
        else jp ()) s = .ok () s' →
      ∃ sE : SvmState,
        sE.cpiHandler = defaultCpiHandler ∧ sE.callerProgramId = s.callerProgramId ∧
        1800 ≤ sE.stackSp.toNat ∧ sE.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sE.mem x = s.mem x) ∧
        jp () sE = .ok () s' ∧
        (∀ h2, jp () { sE with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } →
          (if (!(oiL == 0 && oiS == 0 && rBL == 0 && rBS == 0)) = true then
              (do let f ← loadU64 (AccountView.dataPtr mkt) MktOff.insFronted
                  SolanaM.require (f == 0) PErr.nonzeroOi
                  let al ← loadU64 (AccountView.dataPtr mkt) MktOff.adlLong
                  let as ← loadU64 (AccountView.dataPtr mkt) MktOff.adlShort
                  SolanaM.require (al == ADL_ONE && as == ADL_ONE) PErr.nonzeroOi
                  let curSlot ← Program.getClockSlot
                  let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
                  let depBucket := (← loadU32 (AccountView.dataPtr receipt) InsOff.lastDepositBucket).toUInt64
                  let r ← SolanaM.require (curBucket >= depBucket && curBucket - depBucket >= INS_WITHDRAW_COOLDOWN_BUCKETS) PErr.nonzeroOi
                  jp r)
            else jp ()) { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := by
    intro jp hIf
    by_cases hNE : (!(oiL == 0 && oiS == 0 && rBL == 0 && rBS == 0)) = true
    · simp only [hNE, ↓reduceIte] at hIf
      obtain ⟨f, b1, hb1, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb1; subst b1
      obtain ⟨_, b2, hb2, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb2; subst b2
      obtain ⟨al, b3, hb3, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb3; subst b3
      obtain ⟨as, b4, hb4, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb4; subst b4
      obtain ⟨_, b5, hb5, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb5; subst b5
      obtain ⟨cs, sE, hClk, hIf⟩ := bind_ok_elim hIf
      have ⟨hC, hP, hLe, hDr, hM⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s cs sE (by omega) hSpHi hClk
      obtain ⟨db, b6, hb6, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU32_ok_pure hb6; subst b6
      obtain ⟨_, b7, hb7, kJp⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb7; subst b7
      refine ⟨sE, hC.trans hCpi, hP, by omega, Nat.le_trans hLe hSpHi, fun x hx => hM x hx id, kJp, fun h2 hJp2 => ?_⟩
      simp only [hNE, ↓reduceIte, Bind.bind, SolanaM.bind,
        cpiFree_loadU64 _ _ h2 s s f hb1, cpiFree_require _ _ h2 s s () hb2,
        cpiFree_loadU64 _ _ h2 s s al hb3, cpiFree_loadU64 _ _ h2 s s as hb4,
        cpiFree_require _ _ h2 s s () hb5, cpiFree_getClockSlot h2 s sE cs hClk,
        cpiFree_loadU32 _ _ h2 sE sE db hb6, cpiFree_require _ _ h2 sE sE () hb7]
      exact hJp2
    · simp only [hNE] at hIf
      refine ⟨s, hCpi, rfl, by omega, hSpHi, fun _ _ => rfl, hIf, fun h2 hJp2 => ?_⟩
      simp only [hNE]; exact hJp2
  obtain ⟨sE, hCpiE, hCallE, hSpELo, hSpEHi, hMemE, kE, hSwapE⟩ := hPeelEmpty _ k23
  obtain ⟨burnSh, a1, ha1, kE⟩ := bind_ok_elim kE; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha1; subst a1
  obtain ⟨_, a2, ha2, kE⟩ := bind_ok_elim kE; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha2; subst a2
  obtain ⟨curSh, a3, ha3, kE⟩ := bind_ok_elim kE; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha3; subst a3
  obtain ⟨totSh, a4, ha4, kE⟩ := bind_ok_elim kE; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha4; subst a4
  obtain ⟨_, a5, ha5, kE⟩ := bind_ok_elim kE; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha5; subst a5
  obtain ⟨_, a6, ha6, kE⟩ := bind_ok_elim kE; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha6; subst a6
  obtain ⟨payout, sM, hM, kE⟩ := bind_ok_elim kE
  have ⟨hCpiM, hCallM, hLeM, hDrM, hMemM⟩ := (cfs_mulDiv64 (R := fun _ => False) burnSh ins totSh).2 sE payout sM (by omega) hSpEHi hM
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hMktLo, hMktHi⟩ := (hWf n dex ix progId hP0).1 mkt hRMkt ndMkt
  have ⟨hRecLo, hRecHi⟩ := (hWf n dex ix progId hP0).1 receipt hRRec ndRec
  have ⟨hDTLo, hDTHi⟩ := (hWf n dex ix progId hP0).1 destTok hRDT ndDT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hDD := dataPtr_toNat (a := dex) (by omega)
  have hMD := dataPtr_toNat (a := mkt) (by omega)
  have hRD := dataPtr_toNat (a := receipt) (by omega)
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [hMD]; rw [hMktLen] at hMktHi; omega
  have hRNW : (AccountView.dataPtr receipt).toNat + InsOff.size.toNat ≤ 2 ^ 64 := by rw [hRD]; rw [hRecLen] at hRecHi; omega
  let R9 : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨
    inSpanNat (AccountView.dataPtr mkt) 352 x ∨
    inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x
  have hMNW352 : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64 := by have : MktOff.size.toNat = 416 := rfl; omega
  obtain ⟨_, p1, hp1, kE⟩ := bind_ok_elim kE
  have hF1 := (cfs_storeU64_in (R := R9) (sz := InsOff.size.toNat) hRNW (by decide) (fun _ h => Or.inr (Or.inr h))).2 sM () p1 (Nat.zero_le _) (Nat.le_trans hLeM hSpEHi) hp1
  obtain ⟨_, p2, hp2, kE⟩ := bind_ok_elim kE
  have hF2 := (cfs_subU64At_in (R := R9) (sz := 352) hMNW352 (by decide) (fun _ h => Or.inr (Or.inl h))).2 p1 () p2 (Nat.zero_le _) (Nat.le_trans hF1.2.2.1 (Nat.le_trans hLeM hSpEHi)) hp2
  have hReplayPre : ∀ (h2 : UserSecurity.CpiHandler),
      (if payout > 0 then
          (do subU64At (AccountView.dataPtr mkt) MktOff.insurance payout
              subU64At (AccountView.dataPtr dex) DexOff.totalInsurance payout
              subU64At (AccountView.dataPtr dex) DexOff.vaultBalance payout
              let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
              let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
              tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda payout dec
                TAG_DEX_VAULT (AccountView.keyPtr dex) bump)
        else pure ()) { p2 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } →
      Program.handleWithdrawInsurance input { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } := by
    intro hCpi2 hBranch
    unfold Program.handleWithdrawInsurance
    refine bind_ok_intro ((cfs_parseStrict8 (R := fun _ => False) input PErr.aliasedAccounts).1 hCpi2 s s _ h0) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h1) ?_
    refine bind_ok_intro ((cfs_requireSigner (R := fun _ => False) lp).1 hCpi2 s s () h2) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) dex).1 hCpi2 s s () h3) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) mkt).1 hCpi2 s s () h4) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) receipt).1 hCpi2 s s () h5) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) dex progId DexOff.size MAGIC_DEX).1 hCpi2 s s () h6) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) mkt progId MktOff.size MAGIC_MARKET).1 hCpi2 s s () h7) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) receipt progId InsOff.size MAGIC_INSURANCE).1 hCpi2 s s () h8) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () h9) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () h10) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () h11) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s rMid h12) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s mMid h13) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h14) ?_
    refine bind_ok_intro ((cfs_checkDexVaultAndMint (R := fun _ => False) _ _ _ _).1 hCpi2 s s () h15) ?_
    refine bind_ok_intro ((cfs_requireKeyNe (R := fun _ => False) _ _ _).1 hCpi2 s s () h16) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s ins h17) ?_
    refine bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 s s mSt h18) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h19) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s oiL h20) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s oiS h21) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s rBL h22) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 s s rBS h23) ?_
    apply hSwapE hCpi2
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 sE sE burnSh ha1) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 sE sE () ha2) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 sE sE curSh ha3) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 sE sE totSh ha4) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 sE sE () ha5) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 sE sE () ha6) ?_
    refine bind_ok_intro ((cfs_mulDiv64 (R := fun _ => False) burnSh ins totSh).1 hCpi2 sE sM payout hM) ?_
    refine bind_ok_intro (cpiFree_storeU64 _ _ _ hCpi2 sM p1 () hp1) ?_
    exact bind_ok_intro ((cfs_subU64At_in (R := R9) (sz := 352) hMNW352 (by decide) (fun _ h => Or.inr (Or.inl h))).1 hCpi2 p1 p2 () hp2) hBranch
  by_cases hPay : payout > 0
  · simp only [hPay, ↓reduceIte] at kE
    obtain ⟨_, p3, hp3, kE⟩ := bind_ok_elim kE
    have hF3 := (cfs_subU64At_in (R := R9) (sz := 352) hMNW352 (by decide) (fun _ h => Or.inr (Or.inl h))).2 p2 () p3 (Nat.zero_le _) (Nat.le_trans hF2.2.2.1 (Nat.le_trans hF1.2.2.1 (Nat.le_trans hLeM hSpEHi))) hp3
    obtain ⟨_, p4, hp4, kE⟩ := bind_ok_elim kE
    have hF4 := (cfs_subU64At_in (R := R9) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)).2 p3 () p4 (Nat.zero_le _) (Nat.le_trans hF3.2.2.1 (Nat.le_trans hF2.2.2.1 (Nat.le_trans hF1.2.2.1 (Nat.le_trans hLeM hSpEHi)))) hp4
    obtain ⟨_, p5, hp5, kE⟩ := bind_ok_elim kE
    have hF5 := (cfs_subU64At_in (R := R9) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)).2 p4 () p5 (Nat.zero_le _) (Nat.le_trans hF4.2.2.1 (Nat.le_trans hF3.2.2.1 (Nat.le_trans hF2.2.2.1 (Nat.le_trans hF1.2.2.1 (Nat.le_trans hLeM hSpEHi))))) hp5
    obtain ⟨dec, p6, hp6, kE⟩ := bind_ok_elim kE; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hp6; subst p6
    obtain ⟨bump, p7, hp7, hX⟩ := bind_ok_elim kE; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hp7; subst p7
    have hCpi5 : p5.cpiHandler = defaultCpiHandler :=
      hF5.1.trans (hF4.1.trans (hF3.1.trans (hF2.1.trans (hF1.1.trans (hCpiM.trans hCpiE)))))
    have hCall5 : p5.callerProgramId = s.callerProgramId :=
      hF5.2.1.trans (hF4.2.1.trans (hF3.2.1.trans (hF2.2.1.trans (hF1.2.1.trans (hCallM.trans hCallE)))))
    have hSp5Hi : p5.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
      Nat.le_trans hF5.2.2.1 (Nat.le_trans hF4.2.2.1 (Nat.le_trans hF3.2.2.1 (Nat.le_trans hF2.2.2.1 (Nat.le_trans hF1.2.2.1 (Nat.le_trans hLeM hSpEHi)))))
    have hSp5Lo : 1024 ≤ p5.stackSp.toNat := by
      have := hDrM; have := hF1.2.2.2.1; have := hF2.2.2.2.1; have := hF3.2.2.2.1; have := hF4.2.2.2.1; have := hF5.2.2.2.1; omega
    have hMem5 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R9 x → p5.mem x = s.mem x := fun x hx hNR => by
      rw [hF5.2.2.2.2 x hx hNR, hF4.2.2.2.2 x hx hNR, hF3.2.2.2.2 x hx hNR, hF2.2.2.2.2 x hx hNR,
          hF1.2.2.2.2 x hx hNR, hMemM x hx id, hMemE x hx]
    -- Notice: `p1..p5` ONLY write `receipt.shares (80..88)`, `mkt.totalInsShares (320..328)`, `mkt.insurance (80..88)`, `dex.totalInsurance (176..184)`, `dex.vaultBalance (160..168)`!
    -- ALL header bytes `[a, a+88)` of every account AND ALL bytes `[a+88+32, a+88+76)` and `[a+88+109, a+88+113)` are disjoint from those 5 offsets (`80..88`, `320..328`, `176..184`, `160..168`)!
    have h1' := (cfs_rawStoreU64 (R := inSpanNat (AccountView.dataPtr receipt + InsOff.shares) 8)
      (AccountView.dataPtr receipt + InsOff.shares) (curSh - burnSh)
      (by rw [u64_add_toNat_noWrap (by have : InsOff.shares.toNat = 80 := rfl; have : InsOff.size.toNat = 88 := rfl; omega)]; have : InsOff.shares.toNat = 80 := rfl; have : InsOff.size.toNat = 88 := rfl; omega)
      (fun _ _ h => h)).2 sM () p1 (Nat.zero_le _) (Nat.le_trans hLeM hSpEHi) hp1
    have h2' := (cfs_subU64At_exact (base := AccountView.dataPtr mkt) (off := MktOff.totalInsShares)
      (by have : MktOff.totalInsShares.toNat = 248 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)).2 p1 () p2 (Nat.zero_le _) (Nat.le_trans hF1.2.2.1 (Nat.le_trans hLeM hSpEHi)) hp2
    have h3' := (cfs_subU64At_exact (base := AccountView.dataPtr mkt) (off := MktOff.insurance)
      (by have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)).2 p2 () p3 (Nat.zero_le _) (Nat.le_trans hF2.2.2.1 (Nat.le_trans hF1.2.2.1 (Nat.le_trans hLeM hSpEHi))) hp3
    have h4' := (cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.totalInsurance)
      (by have : DexOff.totalInsurance.toNat = 176 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).2 p3 () p4 (Nat.zero_le _) (Nat.le_trans hF3.2.2.1 (Nat.le_trans hF2.2.2.1 (Nat.le_trans hF1.2.2.1 (Nat.le_trans hLeM hSpEHi)))) hp4
    have h5' := (cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.vaultBalance)
      (by have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).2 p4 () p5 (Nat.zero_le _) (Nat.le_trans hF4.2.2.1 (Nat.le_trans hF3.2.2.1 (Nat.le_trans hF2.2.2.1 (Nat.le_trans hF1.2.2.1 (Nat.le_trans hLeM hSpEHi))))) hp5
    have hMem5_safe : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        ∀ x : UInt64, (inSpanNat a 88 x ∨ inSpanNat (AccountView.dataPtr a + 32) 44 x ∨ inSpanNat (AccountView.dataPtr a + 109) 4 x) →
        p5.mem x = s.mem x := fun a ha nda x hx => by
      have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      have hAD := dataPtr_toNat (a := a) (by omega)
      have hA32 : (AccountView.dataPtr a + 32).toNat = a.toNat + 120 := by
        rw [u64_add_toNat_noWrap (by rw [hAD]; have : (32 : UInt64).toNat = 32 := rfl; omega), hAD]; rfl
      have hA109 : (AccountView.dataPtr a + 109).toNat = a.toNat + 197 := by
        rw [u64_add_toNat_noWrap (by rw [hAD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hAD]; rfl
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
        rcases hx with h | h | h
        · unfold inSpanNat at h; omega
        · unfold inSpanNat at h; rw [hA32] at h; omega
        · unfold inSpanNat at h; rw [hA109] at h; omega
      have hNotOff : ∀ (b : AccountView) (hb : UserSecurity.AccInTx n dex s b) (ndb : s.mem b = ABI.nonDupMarker)
          (sz : UInt64) (hBLen : s.readU64 (b + ABI.accDataLenOffset) = sz) (off : UInt64),
          off.toNat + 8 ≤ sz.toNat → (off.toNat = 80 ∨ 160 ≤ off.toNat) →
          ¬ inSpanNat (AccountView.dataPtr b + off) 8 x := fun b hb ndb sz hBLen off hfit hoff hin => by
        have ⟨_, hBHi⟩ := (hWf n dex ix progId hP0).1 b hb ndb
        have hBD := dataPtr_toNat (a := b) (by omega)
        have hBO : (AccountView.dataPtr b + off).toNat = b.toNat + 88 + off.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hBD]; rw [hBLen] at hBHi; omega), hBD]
        unfold inSpanNat at hin; rw [hBO] at hin
        by_cases heq : a = b
        · subst heq
          rcases hx with h | h | h
          · unfold inSpanNat at h; omega
          · unfold inSpanNat at h; rw [hA32] at h; omega
          · unfold inSpanNat at h; rw [hA109] at h; omega
        · have hDisj := ((hWf n dex ix progId hP0).2 a b ha hb nda ndb heq).2
          rw [hBLen] at hDisj
          rcases hx with h | h | h
          · unfold inSpanNat at h; rcases hDisj with h1 | h2 <;> omega
          · unfold inSpanNat at h; rw [hA32] at h; rcases hDisj with h1 | h2 <;> omega
          · unfold inSpanNat at h; rw [hA109] at h; rcases hDisj with h1 | h2 <;> omega
      rw [h5'.2.2.2.2 x hxLo (hNotOff dex hRDex ndDex DexOff.size hDexLen DexOff.vaultBalance (by decide) (by decide)),
          h4'.2.2.2.2 x hxLo (hNotOff dex hRDex ndDex DexOff.size hDexLen DexOff.totalInsurance (by decide) (by decide)),
          h3'.2.2.2.2 x hxLo (hNotOff mkt hRMkt ndMkt MktOff.size hMktLen MktOff.insurance (by decide) (by decide)),
          h2'.2.2.2.2 x hxLo (hNotOff mkt hRMkt ndMkt MktOff.size hMktLen MktOff.totalInsShares (by decide) (by decide)),
          h1'.2.2.2.2 x hxLo (hNotOff receipt hRRec ndRec InsOff.size hRecLen InsOff.shares (by decide) (by decide)),
          hMemM x hxLo id, hMemE x hxLo]
    have hKeyEq5 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey p5 (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) := fun a ha nda => by
      have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      have hK := keyPtr_toNat (a := a) (by omega)
      exact readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x _ hx =>
        hMem5_safe a ha nda x (Or.inl (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega))
    have hOwnEq5 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey p5 (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => by
      have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      have hO := ownerPtr_toNat (a := a) (by omega)
      exact readPubkey_eq_of_mem_agree (by rw [hO]; omega) (by rw [hO]; omega) fun x _ hx =>
        hMem5_safe a ha nda x (Or.inl (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega))
    have hDK := keyPtr_toNat (a := dex) (by omega)
    have hGen := defaultCpi_tokenTransferCheckedSigned_general_ok tokProg vaultPda mint destTok vaultPda payout dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump p5 s' hCpi5 (by omega) hSp5Hi
      hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega)
      (by rw [hDK]; omega) (by rw [hDK]; omega) ((hKeyEq5 tokProg hRTok ndTok).trans hTokKey) hX
    have hVpD := dataPtr_toNat (a := vaultPda) (by omega)
    have hVp32Eq : LeanSVM.Verify.readPubkey p5 (AccountView.dataPtr vaultPda + 32) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) := by
      have h32 : (AccountView.dataPtr vaultPda + 32).toNat = vaultPda.toNat + 120 := by
        rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (32 : UInt64).toNat = 32 := rfl; omega), hVpD]; rfl
      exact readPubkey_eq_of_mem_agree (by rw [h32]; omega) (by rw [h32]; omega) fun x _ hx =>
        hMem5_safe vaultPda hRVp ndVp x (Or.inr (Or.inl (by unfold inSpanNat at hx ⊢; rw [h32] at hx ⊢; omega)))
    have hVp72Eq : p5.readU32 (AccountView.dataPtr vaultPda + 72) = s.readU32 (AccountView.dataPtr vaultPda + 72) := by
      have h72 : (AccountView.dataPtr vaultPda + 72).toNat = vaultPda.toNat + 160 := by
        rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (72 : UInt64).toNat = 72 := rfl; omega), hVpD]; rfl
      have h32 : (AccountView.dataPtr vaultPda + 32).toNat = vaultPda.toNat + 120 := by
        rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (32 : UInt64).toNat = 32 := rfl; omega), hVpD]; rfl
      exact readU32_eq_of_mem_agree (by rw [h72]; omega) (by rw [h72]; omega) fun x _ hx =>
        hMem5_safe vaultPda hRVp ndVp x (Or.inr (Or.inl (by unfold inSpanNat at hx ⊢; rw [h72] at hx; rw [h32]; omega)))
    have hVp109Eq : p5.readU32 (AccountView.dataPtr vaultPda + 109) = s.readU32 (AccountView.dataPtr vaultPda + 109) := by
      have h109 : (AccountView.dataPtr vaultPda + 109).toNat = vaultPda.toNat + 197 := by
        rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hVpD]; rfl
      exact readU32_eq_of_mem_agree (by rw [h109]; omega) (by rw [h109]; omega) fun x _ hx =>
        hMem5_safe vaultPda hRVp ndVp x (Or.inr (Or.inr hx))
    have hVpSigEq : p5.mem (vaultPda + ABI.accIsSignerOffset) = s.mem (vaultPda + ABI.accIsSignerOffset) := by
      have h1 : (vaultPda + ABI.accIsSignerOffset).toNat = vaultPda.toNat + 1 := by
        rw [u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]; rfl
      exact hMem5_safe vaultPda hRVp ndVp _ (Or.inl (by unfold inSpanNat; rw [h1]; omega))
    have ⟨hVpOwnPost, hDTOwnPost⟩ := defaultCpi_tokenTransferCheckedSigned_post_owners tokProg vaultPda mint destTok vaultPda payout dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump p5 s' hCpi5 (by omega) hSp5Hi
      hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega) ((hKeyEq5 tokProg hRTok ndTok).trans hTokKey)
      (fun hne => by
        have hVp80 : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        have hDT80 : (destTok + ABI.accDataLenOffset).toNat = destTok.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        rw [readU64_eq_of_memEqRange (s2 := s) (by rw [hVp80]; omega) (fun x hx => hMem5_safe vaultPda hRVp ndVp x (Or.inl (by unfold inSpan at hx; unfold inSpanNat; rw [hVp80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))),
            readU64_eq_of_memEqRange (s2 := s) (by rw [hDT80]; omega) (fun x hx => hMem5_safe destTok hRDT ndDT x (Or.inl (by unfold inSpan at hx; unfold inSpanNat; rw [hDT80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)))]
        exact (((hWf n dex ix progId hP0).2 vaultPda destTok hRVp hRDT ndVp ndDT hne).2).elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 10240) h)) (fun h => Or.inr (Nat.le_trans (Nat.le_add_right _ 10240) h))) hX
    refine ⟨n, dex, mkt, receipt, destTok, vaultPda, ix, progId, hP0,
      hRDex, hRMkt, hRRec, hRDT, hRVp, ndDex, ndMkt, ndRec, ndDT, ndVp,
      hDexLen, hMktLen, hMktMag, hRecLen, hMktDex.symm, hRecMkt.symm, hVpKey,
      ?_, Or.inr ⟨(hOwnEq5 vaultPda hRVp ndVp).symm.trans hGen.2.2.2.1, (hOwnEq5 destTok hRDT ndDT).symm.trans hGen.2.2.2.2.1, hVpOwnPost, hDTOwnPost, ?_, ?_, ?_⟩⟩
    · intro dexKey vaultPdaKey hDexK hVpNat _ hVpDel
      let hCpi2 := safeSplCpiHandler dexKey vaultPdaKey
      change Program.handleWithdrawInsurance input { s with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 }
      have hDTNat5 := hGen.2.2.2.2.2.2.2.1.mp (hVp109Eq.trans hVpNat)
      have hX2 := tokenTransferCheckedSigned_swap_to_safe dexKey vaultPdaKey tokProg vaultPda mint destTok vaultPda payout dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump p5 s' hCpi5 (by omega) hSp5Hi
        hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega)
        (by rw [hDK]; omega) (by rw [hDK]; omega) ((hKeyEq5 tokProg hRTok ndTok).trans hTokKey)
        (hVp109Eq.trans hVpNat) hDTNat5 (hVp72Eq.trans hVpDel)
        (fun _ => (hKeyEq5 dex hRDex ndDex).trans hDexK)
        (fun hne => nonAlias_of_wf_mem hWf hP0 hRVp hRDT ndVp ndDT hne (hKeyEq5 vaultPda hRVp ndVp) (hKeyEq5 destTok hRDT ndDT)) hX
      have hX2' : CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda payout dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump { p5 with cpiHandler := hCpi2 } =
          .ok () { s' with cpiHandler := hCpi2 } := hX2
      apply hReplayPre hCpi2
      simp only [hPay, ↓reduceIte]
      refine bind_ok_intro ((cfs_subU64At_in (R := R9) (sz := 352) hMNW352 (by decide) (fun _ h => Or.inr (Or.inl h))).1 hCpi2 p2 p3 () hp3) ?_
      refine bind_ok_intro ((cfs_subU64At_in (R := R9) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)).1 hCpi2 p3 p4 () hp4) ?_
      refine bind_ok_intro ((cfs_subU64At_in (R := R9) (sz := DexOff.size.toNat) hDNW (by decide) (fun _ h => Or.inl h)).1 hCpi2 p4 p5 () hp5) ?_
      refine bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 p5 p5 dec hp6) ?_
      exact bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 p5 p5 bump hp7) hX2'
    · intro percProgId dexKey vaultPdaKey vaultBump tcb hCaller hOwn hDel hSig
      rw [← hKeyEq5 dex hRDex ndDex]
      exact hGen.2.2.2.2.2.1 percProgId dexKey vaultPdaKey vaultBump tcb
        (hCall5.trans hCaller) rfl (hVp32Eq.trans hOwn) (hVp72Eq.trans hDel) (hVpSigEq.trans hSig)
    · intro x hxLo hND hNM hNR hNVp hNDT
      rw [hGen.2.2.2.2.2.2.1 x hxLo hNVp hNDT, hMem5 x hxLo (fun h => h.elim hND (fun h' => h'.elim hNM hNR))]
    · intro hDTNat hDTNeD hDTNeM hDTNeR
      have hDTD := dataPtr_toNat (a := destTok) (by omega)
      have hDT109 : p5.readU32 (AccountView.dataPtr destTok + 109) = 0 := by
        have h109 : (AccountView.dataPtr destTok + 109).toNat = destTok.toNat + 197 := by
          rw [u64_add_toNat_noWrap (by rw [hDTD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hDTD]; rfl
        rw [readU32_eq_of_mem_agree (s2 := s) (by rw [h109]; omega) (by rw [h109]; omega) fun x _ hx =>
          hMem5_safe destTok hRDT ndDT x (Or.inr (Or.inr hx))]
        exact hDTNat
      have ⟨hBalLe, hDTM⟩ := hGen.2.2.2.2.2.2.2.2 hDT109
        (fun hne => nonAlias_of_wf_mem hWf hP0 hRVp hRDT ndVp ndDT hne (hKeyEq5 vaultPda hRVp ndVp) (hKeyEq5 destTok hRDT ndDT))
      have hNotR9DT : ∀ x, inSpanNat destTok 253 x → ¬ R9 x := fun x hx hIn =>
        hIn.elim (not_inSpanNat_data_of_ne_acc hWf hP0 hRDT hRDex ndDT ndDex hDTNeD hDexLen x hx)
          (fun h' => h'.elim (fun h352 => not_inSpanNat_data_of_ne_acc hWf hP0 hRDT hRMkt ndDT ndMkt hDTNeM hMktLen x hx
              (by unfold inSpanNat at h352 ⊢; have : MktOff.size.toNat = 416 := rfl; omega))
            (not_inSpanNat_data_of_ne_acc hWf hP0 hRDT hRRec ndDT ndRec hDTNeR hRecLen x hx))
      have hBalPre := splBalance_eq_of_mem_agree (s1 := p5) (s2 := s) hDTLo (by omega) fun x hxLo hxDT => hMem5 x hxLo (hNotR9DT x hxDT)
      have hDTNeVp : destTok ≠ vaultPda := fun heq => hDTNeVpK (by rw [heq])
      have hNotVp : ∀ x, inSpanNat destTok 253 x → ¬ inSpanNat vaultPda 253 x := fun x hxD hxV => by
        have hDisj := ((hWf n dex ix progId hP0).2 destTok vaultPda hRDT hRVp ndDT ndVp hDTNeVp).2
        unfold inSpanNat at hxD hxV; rcases hDisj with h1 | h2 <;> omega
      refine ⟨by rw [← hBalPre]; exact hBalLe, fun x hxDT hNotAmt => ?_⟩
      rw [hDTM x hxDT hNotAmt (Or.inr (hNotVp x hxDT)), hMem5 x (by unfold inSpanNat at hxDT; omega) (hNotR9DT x hxDT)]
  · simp only [hPay, ↓reduceIte] at kE; cases kE
    refine ⟨n, dex, mkt, receipt, destTok, vaultPda, ix, progId, hP0,
      hRDex, hRMkt, hRRec, hRDT, hRVp, ndDex, ndMkt, ndRec, ndDT, ndVp,
      hDexLen, hMktLen, hMktMag, hRecLen, hMktDex.symm, hRecMkt.symm, hVpKey,
      ?_, Or.inl fun x hxLo hND hNM hNR => ?_⟩
    · intro dexKey vaultPdaKey _ _ _ _
      apply hReplayPre (safeSplCpiHandler dexKey vaultPdaKey)
      simp only [hPay, ↓reduceIte]; rfl
    · have hNR9 : ¬ R9 x := fun h => h.elim hND (fun h' => h'.elim hNM hNR)
      rw [hF2.2.2.2.2 x hxLo hNR9, hF1.2.2.2.2 x hxLo hNR9, hMemM x hxLo id, hMemE x hxLo]


end Percolator.Verify.ChainOpInsSwaps
