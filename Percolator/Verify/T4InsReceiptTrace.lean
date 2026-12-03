/-
  Percolator.Verify.T4InsReceiptTrace
  **Prizes 1 & 2 Trace-Level `InsReceipt` Share-Count & Redemption-Value Protection**:

  Closes Re-check 4 Item (a) (`/tmp/perc.md` lines 69–82) directly on ALL 24 compiled opcodes
  of `Percolator.Program.dispatch` across arbitrary multi-tx `T3.NonSigningTrace u w₀ wₙ` AND
  `NonSigningPosSharesTrace u m.base w₀ wₙ`:

    1. **`op8_donate_frame_or_owner_signer`**:
       Directly on compiled `Program.handleDepositInsurance` (`Op 8`):
       - In the `donate ≠ 0` branch, `handleDepositInsurance` writes ONLY `dex.{vaultBalance, totalInsurance}`,
         `mkt.insurance`, `lpTok.{amount, delegate}`, and `vaultPda.amount` (NEVER touching any `InsReceipt`!);
       - In the `donate = 0` branch, whenever `receipt.magic = MAGIC_INSURANCE`, `lp` MUST sign
         AND `lp.key = receipt.owner`!
    2. **`insReceipt_nonsigner_percTx_step` (All 24 Compiled Opcodes)**:
       For ANY non-signing user `u` (`¬ signers u`) owning an active `MAGIC_INSURANCE` receipt
       `r` (`InsReceiptOwnedBy w r u mKey`), EVERY single one of the 24 compiled opcodes of
       `Program.dispatch` leaves `r.owner`, `r.dataLen`, and ALL 88 bytes of `r.data` 100%
       unchanged — hence `InsReceiptOwnedBy w' r u mKey` AND `worldInsReceiptShares w' r =
       worldInsReceiptShares w r`!
    3. **`insReceipt_nonsigner_trace_preserved` (`T3.NonSigningTrace u w₀ wₙ`)**:
       Lifts `insReceipt_nonsigner_percTx_step` across arbitrary multi-tx non-signing traces
       (all 24 `Program.dispatch` opcodes, external programs, donations, oracle feeds, and slot jumps).
    4. **`prizes_1_2_receipt_redemption_trace_monotone` (End-to-End Prizes 1 & 2 Trace Bound)**:
       Combines `insReceipt_nonsigner_trace_preserved` with `T4Ins.ins_pot_trace_monotone`
       (`maxFrontBps = 0`): across ANY finite multi-tx `NonSigningPosSharesTrace u m.base w₀ wₙ`,
       the honest LP's actual `InsReceipt` `r` stays active (`MAGIC_INSURANCE`), owned by `u`,
       bound to `m`, with exact share count `shₙ = sh₀`, AND its actual on-chain redemption value
       is strictly non-decreasing:
         `(sh₀ * worldMktInsurance w₀ m.base) / worldMktTotalInsShares w₀ m.base ≤
          (shₙ * worldMktInsurance wₙ m.base) / worldMktTotalInsShares wₙ m.base`!

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.T4InsTrace

namespace Percolator.Verify.T4InsReceipt

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.UserSecurity hiding Pubkey inSpan memEqRange SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF spansDisjoint u64_add_toNat_noWrap STACK_MEM_HI ACC_MEM_LO readPubkey
open Percolator.Verify
open Percolator.Verify.T4Ins

/-! ===========================================================================
    SECTION 1: `InsReceipt` WORLD STATE PREDICATE & `Op 8` DONATE/OWNER LEMMA
    =========================================================================== -/

/-- Active on-chain `MAGIC_INSURANCE` receipt `r` owned by user `u` for market key `mKey`. -/
def InsReceiptOwnedBy (w : World) (r : AccountView) (u mKey : UserSecurity.Pubkey) : Prop :=
  w.isAcctSlot r ∧
  InsOff.size.toNat ≤ (w.slotCap r).toNat ∧
  UserSecurity.readPubkey w.svm (AccountView.ownerPtr r) = w.percProg ∧
  w.svm.readU64 (r + ABI.accDataLenOffset) = InsOff.size ∧
  w.svm.readU32 (AccountView.dataPtr r) = MAGIC_INSURANCE ∧
  UserSecurity.readPubkey w.svm (AccountView.dataPtr r + InsOff.owner) = u ∧
  UserSecurity.readPubkey w.svm (AccountView.dataPtr r + InsOff.market) = mKey

/-- Exact on-chain LP share count stored in `InsReceipt` `r`. -/
def worldInsReceiptShares (w : World) (r : AccountView) : Nat :=
  (w.svm.readU64 (AccountView.dataPtr r + InsOff.shares)).toNat

/-- Non-lamport byte region of `InsReceipt` `r` (`owner[40..72)`, `dataLen[80..88)`, `data[88..176)`). -/
private def inReceiptNonLam (r x : UInt64) : Prop :=
  UserSecurity.inSpan (AccountView.ownerPtr r) 32 x ∨
  UserSecurity.inSpan (r + ABI.accDataLenOffset) 8 x ∨
  UserSecurity.inSpan (AccountView.dataPtr r) InsOff.size x

private theorem ite_loadU8_pure_bind_ok {c : Prop} [Decidable c] {base off : Ptr} {d0 : UInt8}
    {k : UInt8 → SolanaM Unit} {s s' : SvmState}
    (h : (if c then (do let v ← loadU8 base off; k v) else (do let v ← pure d0; k v)) s = .ok () s') :
    k (if c then s.readU8 (base + off) else d0) s = .ok () s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    obtain ⟨v, st, hv, hk⟩ := bind_ok_elim h; have ⟨hv', hst⟩ := loadU8_ok_pure hv; subst hv'; subst hst; exact hk
  · simp only [hc, ↓reduceIte] at h ⊢; exact h

private theorem ite_pure_loadU64_bind_ok {c : Bool} {base off : Ptr} {d0 : UInt64}
    {k : UInt64 → SolanaM Unit} {s s' : SvmState}
    (h : (if c = true then (do let v ← pure d0; k v) else (do let v ← loadU64 base off; k v)) s = .ok () s') :
    k (if c = true then d0 else s.readU64 (base + off)) s = .ok () s' := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨v, st, hv, hk⟩ := bind_ok_elim h; have ⟨hv', hst⟩ := loadU64_ok_pure hv; subst hv'; subst hst; exact hk
  · simp only [↓reduceIte] at h ⊢; exact h

/-- **Op 8 (`handleDepositInsurance`) Donate-Frame or Existing-Receipt Owner-Signer Lemma**:
    Directly on compiled `Program.handleDepositInsurance`:
      - If `donate ≠ 0`: writes ONLY `dex.{vaultBalance, totalInsurance}`, `mkt.insurance`,
        `lpTok.{amount, delegate}`, and `vaultPda.amount` (NEVER touches any `InsReceipt`!).
      - If `donate = 0`: whenever `receipt.magic = MAGIC_INSURANCE`, `lp` MUST sign AND
        `lp.key = receipt.owner`! -/
theorem op8_donate_frame_or_owner_signer {input : Ptr} {s s' : SvmState}
    (hSplLaw : SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler)
    (h : Program.handleDepositInsurance input s = .ok () s') :
    ∃ (dex mkt receipt lp lpTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parse8 input s = .ok (dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (lp + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      (((SplTokAcc s lpTok ∧ SplTokAcc s vaultPda ∧ ValidAccBuf dex DexOff.size →
        ValidAccBuf mkt MktOff.size →
        ∀ a : UInt64, UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ UserSecurity.inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr lpTok + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr lpTok + 72) 57 a →
          s'.mem a = s.mem a) ∧
        (SplTokAcc s lpTok ∧ SplTokAcc s vaultPda)) ∨
       (s.readU32 (AccountView.dataPtr receipt) = MAGIC_INSURANCE →
         UserSecurity.readPubkey s (AccountView.keyPtr lp) =
           UserSecurity.readPubkey s (AccountView.dataPtr receipt + InsOff.owner))) := by
  unfold Program.handleDepositInsurance at h
  obtain ⟨⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h
  have hs0 := parse8_ok_pure h0; subst s0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := require_ok_elim h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, hLpSig⟩ := requireSigner_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [requireWritable_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [requireWritable_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, _, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, _, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, _⟩ := requireKeyEq_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, hTokId, _, _⟩ := checkDexVaultAndMint_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, hLpNeVp⟩ := requireKeyNe_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := loadU8_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := require_ok_elim h1; subst st
  obtain ⟨amt, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := loadU64_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := require_ok_elim h1; subst st
  have k0 := ite_loadU8_pure_bind_ok k0
  generalize (if ix.len ≥ 10 then s.readU8 (ix.ptr + 9) else 0) = donate at k0
  obtain ⟨dec, st, hDec, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := loadU8_ok_pure hDec; subst st
  refine ⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId,
    h0, hLpSig, hDexLen, hDexMag, hMktLen, hMktMag, ?_⟩
  by_cases hDon : (donate != 0) = true
  · left
    simp -zeta only [hDon, ↓reduceIte] at k0
    obtain ⟨_, s1, hCpi, k0⟩ := bind_ok_elim k0
    obtain ⟨_, s2, hA1, k0⟩ := bind_ok_elim k0; rw [prog_addU64At_ok_iff] at hA1; rcases hA1 with ⟨_, rfl⟩
    obtain ⟨_, s3, hA2, hA3⟩ := bind_ok_elim k0; rw [prog_addU64At_ok_iff] at hA2; rcases hA2 with ⟨_, rfl⟩
    rw [prog_addU64At_ok_iff] at hA3; rcases hA3 with ⟨_, rfl⟩
    have hSplStep := hSplLaw.1 tokProg lpTok mint vaultPda lp amt dec s s1 rfl hTokId hCpi
    have hLtTok := hSplStep.2.1
    have hVpTok := hSplStep.2.2.1
    have hLtNeVp : lpTok ≠ vaultPda := fun heq => hLpNeVp (by rw [heq])
    have hCpiFrame := (hSplStep.2.2.2.2.2.2.1 hLtNeVp).2.2
    refine ⟨fun ⟨_, _, hDexBuf⟩ hMktBuf a haLo hDV hDI hMI hLtA hVpA hLtD => ?_, hLtTok, hVpTok⟩
    have hDD := validAccBuf_dataPtr hDexBuf
    have hMD := validAccBuf_dataPtr hMktBuf
    have hDV_NW : (AccountView.dataPtr dex + DexOff.vaultBalance).toNat + 8 ≤ 2 ^ 64 := by
      have hOff : DexOff.vaultBalance.toNat + 8 ≤ DexOff.size.toNat := by decide
      have hAdd := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultBalance (by omega)
      omega
    have hDI_NW : (AccountView.dataPtr dex + DexOff.totalInsurance).toNat + 8 ≤ 2 ^ 64 := by
      have hOff : DexOff.totalInsurance.toNat + 8 ≤ DexOff.size.toNat := by decide
      have hAdd := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.totalInsurance (by omega)
      omega
    have hMI_NW : (AccountView.dataPtr mkt + MktOff.insurance).toNat + 8 ≤ 2 ^ 64 := by
      have hOff : MktOff.insurance.toNat + 8 ≤ MktOff.size.toNat := by decide
      have hAdd := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.insurance (by omega)
      omega
    rw [mem_writeU64_outside_span _ _ a _ hMI_NW hMI,
        mem_writeU64_outside_span _ _ a _ hDI_NW hDI,
        mem_writeU64_outside_span _ _ a _ hDV_NW hDV]
    exact hCpiFrame a haLo hLtA hVpA (Or.inr hLtD)
  · right
    simp -zeta only [hDon, Bool.false_eq_true, ↓reduceIte] at k0
    intro hRecMag
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := loadU64_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := loadU64_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := loadU64_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := loadU64_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := loadU64_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := loadU64_ok_pure h1; subst st
    have k0 := ite_pure_loadU64_bind_ok k0
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := require_ok_elim h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [requireNonDup_ok_pure h1] at k0
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [requireWritable_ok_pure h1] at k0
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, _⟩ := requireKeyEq_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; unfold AccountView.dataLen at h1; have ⟨_, hst⟩ := rawLoadU64_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := require_ok_elim h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := loadU64_ok_pure h1; subst st
    obtain ⟨mag, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hmag, hst⟩ := loadU32_ok_pure h1; subst st
    have hMagEq : mag = MAGIC_INSURANCE := by
      rw [hmag, show InsOff.magic = 0 from rfl, UInt64.add_zero]; exact hRecMag
    have hNeZ : (mag == 0) = false := by rw [hMagEq]; decide
    simp -zeta only [hNeZ, Bool.false_eq_true, ↓reduceIte] at k0
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := loadU32_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := require_ok_elim h1; subst st
    obtain ⟨_, st, h1, _⟩ := bind_ok_elim k0; have ⟨_, hOwnEq⟩ := requireKeyEq_ok_pure h1
    exact hOwnEq

/-! ===========================================================================
    SECTION 2: ALL 24 OPCODES OF `Program.dispatch` PRESERVE NON-SIGNER `InsReceipt`
    =========================================================================== -/

private theorem userReadPubkey_eq_of_memEqRange {s1 s2 : SvmState} {base sz off : UInt64}
    (hEq : ∀ x, UserSecurity.inSpan base sz x → s1.mem x = s2.mem x)
    (hNoWrap : base.toNat + sz.toNat < 2 ^ 64)
    (hFit : off.toNat + 32 ≤ sz.toNat) :
    UserSecurity.readPubkey s1 (base + off) = UserSecurity.readPubkey s2 (base + off) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hbo : (base + off).toNat = base.toNat + off.toNat :=
    UserSecurity.u64_add_toNat_noWrap base off (by omega)
  have hStep : ∀ (k : UInt64), k.toNat + 8 ≤ 32 →
      s1.readU64 (base + off + k) = s2.readU64 (base + off + k) := by
    intro k hk
    have hEq' : base + off + k = base + (off + k) := by
      apply UInt64.toNat_inj.mp
      rw [UserSecurity.u64_add_toNat_noWrap (base + off) k (by rw [hbo]; omega), hbo,
          UserSecurity.u64_add_toNat_noWrap base (off + k)
            (by rw [UserSecurity.u64_add_toNat_noWrap off k (by omega)]; omega),
          UserSecurity.u64_add_toNat_noWrap off k (by omega)]
      omega
    rw [hEq']
    exact readU64_eq_of_memEqRange s1 s2 rfl rfl hEq hNoWrap
      (by rw [UserSecurity.u64_add_toNat_noWrap off k (by omega)]; omega)
  unfold UserSecurity.readPubkey
  have h0 := readU64_eq_of_memEqRange s1 s2 rfl rfl (base := base) (sz := sz) (off := off) hEq hNoWrap (by omega)
  have h1 := hStep 8 (by decide)
  have h2 := hStep 16 (by decide)
  have h3 := hStep 24 (by decide)
  rw [h0, h1, h2, h3]

private theorem receiptNonLam_preserves_owned {w w' : World} {r : AccountView} {u mKey : UserSecurity.Pubkey}
    (hInv  : WorldInv w)
    (hRec  : InsReceiptOwnedBy w r u mKey)
    (hCfg  : w'.percProg = w.percProg ∧ w'.isAcctSlot = w.isAcctSlot ∧ w'.slotCap = w.slotCap)
    (hEq   : ∀ x, inReceiptNonLam r x → w'.svm.mem x = w.svm.mem x) :
    InsReceiptOwnedBy w' r u mKey ∧ worldInsReceiptShares w' r = worldInsReceiptShares w r := by
  obtain ⟨hRSlot, hRCap, hROwn, hRLen, hRMag, hROwner, hRMkt⟩ := hRec
  have hRBuf : ValidAccBuf r InsOff.size := validAccBuf_le_cap (hInv.acctSlotValid r hRSlot) hRCap
  have hRD := validAccBuf_dataPtr hRBuf
  have hRO := validAccBuf_ownerPtr (hInv.acctSlotValid r hRSlot)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h80 : (r + ABI.accDataLenOffset).toNat = r.toNat + 80 := by
    have hO : ABI.accDataLenOffset.toNat = 80 := rfl
    rw [UserSecurity.u64_add_toNat_noWrap r ABI.accDataLenOffset (by have := hRBuf.2; omega), hO]
  have hROwn' : UserSecurity.readPubkey w'.svm (AccountView.ownerPtr r) = w'.percProg := by
    have hPk := userReadPubkey_eq_of_memEqRange (s1 := w'.svm) (s2 := w.svm)
      (base := AccountView.ownerPtr r) (sz := 32) (off := 0)
      (fun x hx => hEq x (Or.inl hx)) (by have := hRBuf.2; omega) (by decide)
    rw [UInt64.add_zero] at hPk; rw [hPk, hROwn, hCfg.1]
  have hRLen' : w'.svm.readU64 (r + ABI.accDataLenOffset) = InsOff.size := by
    have hR := readU64_eq_of_memEqRange w'.svm w.svm rfl rfl (base := r + ABI.accDataLenOffset) (sz := 8) (off := 0)
      (fun x hx => hEq x (Or.inr (Or.inl hx))) (by rw [h80]; have := hRBuf.2; omega) (by decide)
    rw [UInt64.add_zero] at hR; rw [hR, hRLen]
  have hRMag' : w'.svm.readU32 (AccountView.dataPtr r) = MAGIC_INSURANCE := by
    have hR := readU32_eq_of_memEqRange w'.svm w.svm rfl rfl (base := AccountView.dataPtr r) (sz := InsOff.size) (off := 0)
      (fun x hx => hEq x (Or.inr (Or.inr hx))) hRD.2.2 (by decide)
    rw [UInt64.add_zero] at hR; rw [hR, hRMag]
  have hROwner' : UserSecurity.readPubkey w'.svm (AccountView.dataPtr r + InsOff.owner) = u := by
    have hPk := userReadPubkey_eq_of_memEqRange (s1 := w'.svm) (s2 := w.svm)
      (base := AccountView.dataPtr r) (sz := InsOff.size) (off := InsOff.owner)
      (fun x hx => hEq x (Or.inr (Or.inr hx))) hRD.2.2 (by decide)
    rw [hPk, hROwner]
  have hRMkt' : UserSecurity.readPubkey w'.svm (AccountView.dataPtr r + InsOff.market) = mKey := by
    have hPk := userReadPubkey_eq_of_memEqRange (s1 := w'.svm) (s2 := w.svm)
      (base := AccountView.dataPtr r) (sz := InsOff.size) (off := InsOff.market)
      (fun x hx => hEq x (Or.inr (Or.inr hx))) hRD.2.2 (by decide)
    rw [hPk, hRMkt]
  have hRSh' : worldInsReceiptShares w' r = worldInsReceiptShares w r := by
    unfold worldInsReceiptShares
    have hR := readU64_eq_of_memEqRange w'.svm w.svm rfl rfl (base := AccountView.dataPtr r) (sz := InsOff.size) (off := InsOff.shares)
      (fun x hx => hEq x (Or.inr (Or.inr hx))) hRD.2.2 (by decide)
    rw [hR]
  exact ⟨⟨by rw [hCfg.2.1]; exact hRSlot, by rw [hCfg.2.2]; exact hRCap,
    hROwn', hRLen', hRMag', hROwner', hRMkt'⟩, hRSh'⟩

/-- **24-Opcode Single-Transaction Non-Signer `InsReceipt` Protection (`insReceipt_nonsigner_percTx_step`)**:
    Directly on ALL 24 compiled opcodes of `Percolator.Program.dispatch`:
    whenever user `u` does NOT sign (`¬ signers u`), EVERY byte of `u`'s `MAGIC_INSURANCE`
    receipt `r` (`owner`, `dataLen`, `magic`, `ownerField`, `market`, `shares`) is 100% unchanged! -/
theorem insReceipt_nonsigner_percTx_step
    {signers : UserSecurity.Pubkey → Prop} {input : Ptr} {w w' : World}
    {r : AccountView} {u mKey : UserSecurity.Pubkey}
    (hInv   : WorldInv w)
    (hRec   : InsReceiptOwnedBy w r u mKey)
    (hNoSig : ¬ signers u)
    (hTx    : PercTxStep signers input w w') :
    InsReceiptOwnedBy w' r u mKey ∧ worldInsReceiptShares w' r = worldInsReceiptShares w r := by
  have ⟨hRSlot, hRCap, hROwn, hRLen, hRMag, hROwner, _⟩ := hRec
  have hRBuf : ValidAccBuf r InsOff.size := validAccBuf_le_cap (hInv.acctSlotValid r hRSlot) hRCap
  have hRB := hInv.acctSlotValid r hRSlot
  have hRD := validAccBuf_dataPtr hRBuf
  have hRO := validAccBuf_ownerPtr hRB
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hInsSz : InsOff.size.toNat = 88 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl
  have hRDLenPtr : (r + ABI.accDataLenOffset).toNat = r.toNat + 80 := by
    rw [UserSecurity.u64_add_toNat_noWrap r ABI.accDataLenOffset (by have := hRB.2; omega), h80]
  have hRLamPtr : (r + ABI.accLamportsOffset).toNat = r.toNat + 72 := by
    rw [UserSecurity.u64_add_toNat_noWrap r ABI.accLamportsOffset (by have := hRB.2; omega), h72]
  have hCfg : w'.percProg = w.percProg ∧ w'.isAcctSlot = w.isAcctSlot ∧ w'.slotCap = w.slotCap :=
    ⟨hTx.sameConfig.1, hTx.sameConfig.2.2.2.2.2.2.2.1, hTx.sameConfig.2.2.2.2.2.2.2.2⟩
  have hDone : (∀ x, inReceiptNonLam r x → w'.svm.mem x = w.svm.mem x) →
      InsReceiptOwnedBy w' r u mKey ∧ worldInsReceiptShares w' r = worldInsReceiptShares w r :=
    receiptNonLam_preserves_owned hInv hRec hCfg
  -- Unpack `Program.dispatch`:
  have hDisp := hTx.dispatchOk
  unfold Program.dispatch at hDisp
  obtain ⟨⟨n, acc0, ix, progId⟩, s0, hP0, k0⟩ := bind_ok_elim hDisp
  have hs0 := parseIxOnly_ok_pure hP0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, hs1⟩ := require_ok_elim h1; subst s1
  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hop, hs2⟩ := loadU8_ok_pure h2; subst s2
  subst hop
  -- Reusable disjointness & non-aliasing helpers for `inReceiptNonLam r x`:
  have hBufValid := hTx.txBufValid n acc0 ix progId hP0
  have hProgEq : UserSecurity.readPubkey w.svm progId = w.percProg := hBufValid.2.2.1
  have hInTxEq : ∀ {n' a' ix' p'}, parseIxOnly input w.svm = .ok (n', a', ix', p') w.svm →
      n' = n ∧ a' = acc0 ∧ ix' = ix ∧ p' = progId := fun h' => by
    rw [hP0] at h'; injection h' with he _; rcases he with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  have hInTxSlot : ∀ a, AccInTx n acc0 w.svm a → w.isAcctSlot a := fun a ha => (hBufValid.2.2.2.2 a ha).1
  have hInTxLenLe : ∀ a, AccInTx n acc0 w.svm a → (w.svm.readU64 (a + ABI.accDataLenOffset)).toNat ≤ (w.slotCap a).toNat :=
    fun a ha => (hBufValid.2.2.2.2 a ha).2.1
  have hInTxSplCap : ∀ a, AccInTx n acc0 w.svm a → SPL_TOKEN_SIZE.toNat ≤ (w.slotCap a).toNat :=
    fun a ha => (hBufValid.2.2.2.2 a ha).2.2.1
  have hValidOf : ∀ {a : AccountView} {sz : UInt64}, w.isAcctSlot a → sz.toNat ≤ (w.slotCap a).toNat → ValidAccBuf a sz :=
    fun ha hsz => validAccBuf_le_cap (hInv.acctSlotValid _ ha) hsz
  have hDisjDataOfNe : ∀ {a b : AccountView} {lA lB : UInt64}, w.isAcctSlot a → w.isAcctSlot b → a ≠ b →
      lA.toNat ≤ (w.slotCap a).toNat → lB.toNat ≤ (w.slotCap b).toNat →
      UserSecurity.spansDisjoint (AccountView.dataPtr a) lA (AccountView.dataPtr b) lB := fun ha hb hne hca hcb =>
    slot_disj_data (hInv.acctSlotValid _ ha) (hInv.acctSlotValid _ hb) (hInv.acctSlotDisj _ _ ha hb hne) hca hcb
  have hXInSlot : ∀ x, inReceiptNonLam r x → r.toNat + 40 ≤ x.toNat ∧ x.toNat < r.toNat + 88 + InsOff.size.toNat := by
    intro x hx
    rcases hx with h1 | h2 | h3
    · unfold UserSecurity.inSpan at h1; omega
    · unfold UserSecurity.inSpan at h2; omega
    · unfold UserSecurity.inSpan at h3; omega
  have hXLo : ∀ x, inReceiptNonLam r x → UserSecurity.ACC_MEM_LO.toNat ≤ x.toNat := fun x hx => by
    have := hXInSlot x hx; have := hRB.1; omega
  have hNotR : ∀ (a : AccountView), w.isAcctSlot a → a ≠ r → ∀ (len : UInt64),
      len.toNat ≤ (w.slotCap a).toNat →
      ∀ x, inReceiptNonLam r x → ¬ UserSecurity.inSpan (AccountView.dataPtr a) len x := by
    intro a ha hne len hcap x hx hin
    have hD := hInv.acctSlotDisj r a hRSlot ha hne.symm
    have hAB := hInv.acctSlotValid a ha
    have hAD := validAccBuf_dataPtr (hValidOf ha hcap)
    have hcR := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap r) (by have := hRB.2; omega)
    have hcA := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap a) (by have := hAB.2; omega)
    have hXr := hXInSlot x hx
    unfold UserSecurity.spansDisjoint at hD; unfold UserSecurity.inSpan at hin
    rcases hD with d1 | d2 <;> omega
  have hNotRSub : ∀ (a : AccountView), w.isAcctSlot a → a ≠ r → ∀ (len off sub : UInt64),
      len.toNat ≤ (w.slotCap a).toNat → off.toNat + sub.toNat ≤ len.toNat →
      ∀ x, inReceiptNonLam r x → ¬ UserSecurity.inSpan (AccountView.dataPtr a + off) sub x := fun a ha hne len off sub hcap hfit x hx hin =>
    hNotR a ha hne len hcap x hx (inSpan_sub_offset (validAccBuf_dataPtr (hValidOf ha hcap)).2.2 hfit hin)
  have hNotRLam : ∀ (a : AccountView), w.isAcctSlot a →
      ∀ x, inReceiptNonLam r x → ¬ UserSecurity.inSpan (a + ABI.accLamportsOffset) 8 x := by
    intro a ha x hx hin
    by_cases hEq : a = r
    · subst hEq
      unfold UserSecurity.inSpan at hin
      rcases hx with h1 | h2 | h3 <;> (unfold UserSecurity.inSpan at *; omega)
    · have hD := hInv.acctSlotDisj r a hRSlot ha (Ne.symm hEq)
      have hAB := hInv.acctSlotValid a ha
      have hAL := validAccBuf_lamPtr hAB
      have hcR := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap r) (by have := hRB.2; omega)
      have hcA := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap a) (by have := hAB.2; omega)
      have hXr := hXInSlot x hx
      unfold UserSecurity.spansDisjoint at hD; unfold UserSecurity.inSpan at hin
      rcases hD with d1 | d2 <;> omega
  have hMagNeR : ∀ (a : AccountView) (mg : UInt32), w.svm.readU32 (AccountView.dataPtr a) = mg →
      mg ≠ MAGIC_INSURANCE → a ≠ r := fun a mg hmg hne heq => by
    rw [heq, hRMag] at hmg; exact hne hmg.symm
  have hLenNeR : ∀ (a : AccountView) (ln : UInt64), w.svm.readU64 (a + ABI.accDataLenOffset) = ln →
      ln ≠ InsOff.size → a ≠ r := fun a ln hln hne heq => by
    rw [heq, hRLen] at hln; exact hne hln.symm
  have hSplNeR : ∀ (a : AccountView), SplTokAcc w.svm a → a ≠ r := fun a htok =>
    splTokAcc_ne_perc hInv htok hROwn
  have hSignedNeR : ∀ (a signer : AccountView), w.isAcctSlot signer →
      w.svm.mem (signer + ABI.accIsSignerOffset) ≠ 0 →
      UserSecurity.readPubkey w.svm (AccountView.keyPtr signer) =
        UserSecurity.readPubkey w.svm (AccountView.dataPtr a + InsOff.owner) →
      a ≠ r := fun a signer hSS hSig hOwnEq heq => by
    subst heq; rw [hROwner] at hOwnEq
    have hSign := hTx.signerRule signer hSS hSig
    rw [hOwnEq] at hSign; exact hNoSig hSign
  -- Op 0: InitDex
  by_cases c0 : (w.svm.readU8 (ix.ptr + 0) == IxOp.initDex) = true
  · simp only [c0, ↓reduceIte] at k2
    obtain ⟨dex, admin, _mint, vaultPda, _feeVault, _tokProg, _sysProg, _ix0, _progId0,
      hP7, _, hDexLen, hDex0, hVpLen0, _, hFrame⟩ := compiled_op0_initDex_spec hTx.initDexCpiLaw k2
    obtain ⟨n0, hP0', hRDex, hRAdm, _, hRVp, _, _, _⟩ := parseStrict7_reach hP7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hAdmS := hInTxSlot admin hRAdm; have hVpS := hInTxSlot vaultPda hRVp
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hAdmDisjVpLen : UserSecurity.spansDisjoint (admin + ABI.accLamportsOffset) 8 (vaultPda + ABI.accDataLenOffset) 8 := by
      have hAB := hInv.acctSlotValid admin hAdmS; have hVB := hInv.acctSlotValid vaultPda hVpS
      have hAL := validAccBuf_lamPtr hAB
      have hVL : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 := by
        rw [UserSecurity.u64_add_toNat_noWrap vaultPda ABI.accDataLenOffset (by have := hVB.2; omega), h80]
      by_cases hEq : admin = vaultPda
      · subst hEq; exact Or.inl (by omega)
      · have hD := hInv.acctSlotDisj admin vaultPda hAdmS hVpS hEq
        have hcA := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap admin) (by have := hAB.2; omega)
        have hcV := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap vaultPda) (by have := hVB.2; omega)
        unfold UserSecurity.spansDisjoint at hD ⊢; rcases hD with d1 | d2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
    have hVpLenZero := hVpLen0 (hValidOf hVpS (Nat.zero_le _)) hAdmDisjVpLen
    have hDexNeR : dex ≠ r := hMagNeR dex 0 hDex0 (by decide)
    have hVpNeR : vaultPda ≠ r := hLenNeR vaultPda 0 hVpLenZero (by decide)
    have hVpCap := hInTxSplCap vaultPda hRVp
    have hDisjRV := hInv.acctSlotDisj r vaultPda hRSlot hVpS hVpNeR.symm
    have hVB := hInv.acctSlotValid vaultPda hVpS
    have hVO := validAccBuf_ownerPtr hVB
    have hVLenPtr : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 := by
      rw [UserSecurity.u64_add_toNat_noWrap vaultPda ABI.accDataLenOffset (by have := hVB.2; omega), h80]
    have hcR := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap r) (by have := hRB.2; omega)
    have hcV := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap vaultPda) (by have := hVB.2; omega)
    exact hDone fun x hx =>
      hFrame (hValidOf hDexS hDexCap) x (hXLo x hx)
        (hNotR dex hDexS hDexNeR DexOff.size hDexCap x hx)
        (hNotRLam admin hAdmS x hx)
        (hNotRLam vaultPda hVpS x hx)
        (fun hin => by have hXr := hXInSlot x hx; unfold UserSecurity.inSpan at hin; unfold UserSecurity.spansDisjoint at hDisjRV; have hV253 : ((88 : UInt64) + 165).toNat = 253 := rfl; rw [hV253] at hin; rw [hcR, hcV, h88] at hDisjRV; have hS165 : SPL_TOKEN_SIZE.toNat = 165 := rfl; rcases hDisjRV with d1 | d2 <;> omega)
        (fun hin => by have hXr := hXInSlot x hx; unfold UserSecurity.inSpan at hin; unfold UserSecurity.spansDisjoint at hDisjRV; rcases hDisjRV with d1 | d2 <;> omega)
        (hNotR vaultPda hVpS hVpNeR SPL_TOKEN_SIZE hVpCap x hx)
  simp only [c0, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 1: UpdateCreateFee (always fails!)
  by_cases c1 : (w.svm.readU8 (ix.ptr + 0) == IxOp.updateCreateFee) = true
  · simp only [c1, ↓reduceIte] at k2; exact absurd k2 (compiled_op1_updateCreateFee_fails input w.svm w'.svm)
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 2: CreateMarket
  by_cases c2 : (w.svm.readU8 (ix.ptr + 0) == IxOp.createMarket) = true
  · simp only [c2, ↓reduceIte] at k2
    obtain ⟨dex, mkt, _mint, _oracleAuth, _creatorRaw, creator, _cTok, _fvRaw, _fvTok, _tokProg,
      _ix0, _progId0, createFee, hP8, hResCr, hResFv, _, hDexOwn, hDexLen, hDexMag, _, hMktLen, hMkt0, _, hToks, hBody⟩ :=
      compiled_op2_createMarket_spec hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, hRDex, hRMkt, _, hROrac, hRCrR, hRCt, hRFvR, hRTk⟩ := parse8_reach hP8
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hRCr : AccInTx n0 dex w.svm creator := by rcases resolveDup_eq_or hResCr with rfl | rfl; exact hRCrR; exact hROrac
    have hRFv : AccInTx n0 dex w.svm _fvTok := by rcases resolveDup_eq_or hResFv with rfl | rfl; exact hRFvR; exact hRCt
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hCrS := hInTxSlot creator hRCr; have hCtS := hInTxSlot _cTok hRCt
    have hFvS := hInTxSlot _fvTok hRFv; have hTkS := hInTxSlot _tokProg hRTk
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hDexNeMkt : dex ≠ mkt := fun hEq => by rw [hEq, hMkt0] at hDexMag; exact absurd hDexMag (by decide)
    have hDisjDM : UserSecurity.spansDisjoint dex (88 + DexOff.size) mkt (88 + MktOff.size) := by
      have hD := hInv.acctSlotDisj dex mkt hDexS hMktS hDexNeMkt
      have hDB := hInv.acctSlotValid dex hDexS; have hMB := hInv.acctSlotValid mkt hMktS
      have h1 := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap dex) (by have := hDB.2; omega)
      have h2 := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap mkt) (by have := hMB.2; omega)
      have h3 := UserSecurity.u64_add_toNat_noWrap 88 DexOff.size (by have := hDB.2; omega)
      have h4 := UserSecurity.u64_add_toNat_noWrap 88 MktOff.size (by have := hMB.2; omega)
      unfold UserSecurity.spansDisjoint at hD ⊢; rcases hD with d1 | d2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hFeePre : createFee > 0 →
        ValidAccBuf _cTok SPL_TOKEN_SIZE ∧ ValidAccBuf _fvTok SPL_TOKEN_SIZE ∧
        UserSecurity.spansDisjoint (AccountView.dataPtr _cTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr dex) DexOff.size ∧
        UserSecurity.spansDisjoint (AccountView.dataPtr _fvTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr dex) DexOff.size ∧
        (w.svm.readU32 (AccountView.dataPtr _cTok + 72) = 0 ∨
          UserSecurity.spansDisjoint (AccountView.dataPtr _cTok + 72) 57 (AccountView.dataPtr dex) DexOff.size) ∧
        UserSecurity.spansDisjoint (AccountView.dataPtr _cTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.keyPtr dex) 32 ∧
        UserSecurity.spansDisjoint (AccountView.dataPtr _fvTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.keyPtr dex) 32 ∧
        (w.svm.readU32 (AccountView.dataPtr _cTok + 72) = 0 ∨
          UserSecurity.spansDisjoint (AccountView.dataPtr _cTok + 72) 57 (AccountView.keyPtr dex) 32) := by
      intro hPos
      have ⟨hCtTok, hFvTok⟩ := hToks hPos (hValidOf hTkS (Nat.zero_le _)) (hValidOf hCtS (Nat.zero_le _)) (hValidOf hFvS (Nat.zero_le _))
      have ⟨hCtCap, hCtBuf⟩ := splTokAcc_cap hInv hCtS hCtTok
      have ⟨hFvCap, hFvBuf⟩ := splTokAcc_cap hInv hFvS hFvTok
      have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
      have hSubDisj : ∀ (t off sz : UInt64), w.isAcctSlot t → SPL_TOKEN_SIZE.toNat ≤ (w.slotCap t).toNat →
          off.toNat + sz.toNat ≤ SPL_TOKEN_SIZE.toNat → t ≠ dex →
          UserSecurity.spansDisjoint (AccountView.dataPtr t + off) sz (AccountView.dataPtr dex) DexOff.size ∧
          UserSecurity.spansDisjoint (AccountView.dataPtr t + off) sz (AccountView.keyPtr dex) 32 := by
        intro t off sz htS htC hfit hne
        have hTD := validAccBuf_dataPtr (hValidOf htS htC)
        have hAdd := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr t) off (by omega)
        have hD1 := hDisjDataOfNe htS hDexS hne htC hDexCap
        have hD2 := (slot_disj_key_data hInv hDexS htS htC).symm
        refine ⟨?_, ?_⟩
        · unfold UserSecurity.spansDisjoint at hD1 ⊢; rcases hD1 with d1 | d2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · unfold UserSecurity.spansDisjoint at hD2 ⊢; rcases hD2 with d1 | d2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
      have ⟨a1, a2⟩ := hSubDisj _cTok SPL_TOKEN_AMOUNT_OFF 8 hCtS hCtCap (by decide) (splTokAcc_ne_perc hInv hCtTok hDexOwnP)
      have ⟨b1, b2⟩ := hSubDisj _fvTok SPL_TOKEN_AMOUNT_OFF 8 hFvS hFvCap (by decide) (splTokAcc_ne_perc hInv hFvTok hDexOwnP)
      have ⟨c1', c2'⟩ := hSubDisj _cTok 72 57 hCtS hCtCap (by decide) (splTokAcc_ne_perc hInv hCtTok hDexOwnP)
      exact ⟨hCtBuf, hFvBuf, a1, b1, Or.inr c1', a2, b2, Or.inr c2'⟩
    have ⟨_, _, _, _, _, _, _, _, _, _, hFrame⟩ := hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap)
      (hValidOf hTkS (Nat.zero_le _)) (hValidOf hCrS (Nat.zero_le _)) hDisjDM hFeePre
    apply hDone; intro x hx
    refine hFrame x (hXLo x hx)
      (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.nextMarketId 8 hDexCap (by decide) x hx)
      (hNotR mkt hMktS (hMagNeR mkt 0 hMkt0 (by decide)) MktOff.size hMktCap x hx) ?_
    by_cases hCf : createFee = 0
    · exact Or.inl hCf
    · have hPos : createFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h0 => hCf (UInt64.toNat_inj.mp h0))
      have ⟨hCtTok, hFvTok⟩ := hToks hPos (hValidOf hTkS (Nat.zero_le _)) (hValidOf hCtS (Nat.zero_le _)) (hValidOf hFvS (Nat.zero_le _))
      have ⟨hCtCap, _⟩ := splTokAcc_cap hInv hCtS hCtTok
      have ⟨hFvCap, _⟩ := splTokAcc_cap hInv hFvS hFvTok
      exact Or.inr ⟨hNotRSub _cTok hCtS (hSplNeR _cTok hCtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hCtCap (by decide) x hx,
        hNotRSub _fvTok hFvS (hSplNeR _fvTok hFvTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hFvCap (by decide) x hx,
        Or.inr (hNotRSub _cTok hCtS (hSplNeR _cTok hCtTok) SPL_TOKEN_SIZE 72 57 hCtCap (by decide) x hx)⟩
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 3: UpdateMarketAuth (always fails!)
  by_cases c3 : (w.svm.readU8 (ix.ptr + 0) == IxOp.updateMarketAuth) = true
  · simp only [c3, ↓reduceIte] at k2; exact absurd k2 (compiled_op3_updateMarketAuth_fails input w.svm w'.svm)
  simp only [c3, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 4: UpdateOracle
  by_cases c4 : (w.svm.readU8 (ix.ptr + 0) == IxOp.updateOracle) = true
  · simp only [c4, ↓reduceIte] at k2
    obtain ⟨mkt, _oAuth, _ix0, _progId0, hP2, _, _, hMktLen, hMktMag, _, _, hBody⟩ :=
      compiled_op4_updateOracle_spec_ext (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, hRMkt, _⟩ := parseStrict2_reach hP2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hMktS := hInTxSlot mkt hRMkt
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have ⟨_, _, _, _, _, _, hFrame, _⟩ := hBody (hValidOf hMktS hMktCap)
    exact hDone fun x hx =>
      hFrame x (hXLo x hx) (hNotR mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
  simp only [c4, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 5: InitPortfolio
  by_cases c5 : (w.svm.readU8 (ix.ptr + 0) == IxOp.initPortfolio) = true
  · simp only [c5, ↓reduceIte] at k2
    obtain ⟨dex, pfl, owner, _ix0, _progId0, hP3, _, _, hDexLen, hDexMag, _, hPflLen, hPfl0, hBody⟩ :=
      compiled_op5_initPortfolio_spec k2
    obtain ⟨n0, hP0', _, hNcOwn, hRDex, hRPfl, hROwn⟩ := parseStrict3_reach hP3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hPflS := hInTxSlot pfl hRPfl; have hOwnS := hInTxSlot owner hROwn
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have hDexNePfl : dex ≠ pfl := fun hEq => by rw [hEq, hPfl0] at hDexMag; exact absurd hDexMag (by decide)
    have hDisjFull : ∀ {a b lenA lenB : UInt64}, w.isAcctSlot a → w.isAcctSlot b → a ≠ b →
        lenA.toNat ≤ (w.slotCap a).toNat → lenB.toNat ≤ (w.slotCap b).toNat →
        UserSecurity.spansDisjoint a (88 + lenA) b (88 + lenB) := by
      intro a b lenA lenB ha hb hne hca hcb
      have hD := hInv.acctSlotDisj a b ha hb hne
      have hAB := hInv.acctSlotValid a ha; have hBB := hInv.acctSlotValid b hb
      have h1 := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap a) (by have := hAB.2; omega)
      have h2 := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap b) (by have := hBB.2; omega)
      have h3 := UserSecurity.u64_add_toNat_noWrap 88 lenA (by have := hAB.2; omega)
      have h4 := UserSecurity.u64_add_toNat_noWrap 88 lenB (by have := hBB.2; omega)
      unfold UserSecurity.spansDisjoint at hD ⊢; rcases hD with d1 | d2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hOwnNePfl : owner ≠ pfl := by
      intro heq; subst owner
      have hnc := hNcOwn
      unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hnc
      simp only [Bind.bind, SolanaM.bind, Pure.pure] at hnc
      split at hnc
      · simp only [SolanaM.bind, SolanaM.pure] at hnc; injection hnc with h1 _
        rw [hPflLen] at h1
        have hEq1 := congrArg UInt64.toNat h1
        have hC0 : ((PflOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 11312 := by decide
        rw [UInt64.toNat_add, hC0] at hEq1
        have hlt := pfl.toNat_lt; have hsz : UInt64.size = 2 ^ 64 := rfl; omega
      · simp only [SolanaM.pure] at hnc; injection hnc with h1 _
        have hEq1 := congrArg UInt64.toNat h1
        rw [UInt64.toNat_add, h8n] at hEq1
        have hlt := pfl.toNat_lt; have hsz : UInt64.size = 2 ^ 64 := rfl; omega
    have hFrame := (hBody (hValidOf hDexS hDexCap) (hValidOf hPflS hPflCap) (hValidOf hOwnS (Nat.zero_le _))
      (hDisjFull hDexS hPflS hDexNePfl hDexCap hPflCap)
      (hDisjFull (lenA := 0) hOwnS hPflS hOwnNePfl (Nat.zero_le _) hPflCap)
      (by
        have hK := slot_disj_key_data hInv hOwnS hDexS hDexCap
        have hDD := validAccBuf_dataPtr (hValidOf hDexS hDexCap)
        have hOff : DexOff.nextPortfolioId.toNat + 8 ≤ DexOff.size.toNat := by decide
        have hAdd := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.nextPortfolioId (by omega)
        unfold UserSecurity.spansDisjoint at hK ⊢; rcases hK with d1 | d2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))).2.2.2.2.2.2
    exact hDone fun x hx =>
      hFrame x (hXLo x hx)
        (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.nextPortfolioId 8 hDexCap (by decide) x hx)
        (hNotR pfl hPflS (hMagNeR pfl 0 hPfl0 (by decide)) PflOff.size hPflCap x hx)
  simp only [c5, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 6: DepositCollateral
  by_cases c6 : (w.svm.readU8 (ix.ptr + 0) == IxOp.depositCollateral) = true
  · simp only [c6, ↓reduceIte] at k2
    obtain ⟨dex, pfl, _owner, ownerTok, _mint, vaultPda, _tokProg, _ix0, _progId0, _amt,
      hP7, _, hDexOwn, hDexLen, hDexMag, hPflOwn, hPflLen, hPflMag, _, _, _, _, _, hOtTok, hVpTok, _, hBody⟩ :=
      compiled_op6_depositCollateral_spec hTx.splLaw k2
    obtain ⟨n0, hP0', hRDex, hRPfl, _, hROt, _, hRVp, _⟩ := parseStrict7_reach hP7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hPflS := hInTxSlot pfl hRPfl
    have hOtS := hInTxSlot ownerTok hROt; have hVpS := hInTxSlot vaultPda hRVp
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have ⟨hOtCap, _⟩ := splTokAcc_cap hInv hOtS hOtTok
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hPflOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr pfl) = w.percProg := by rw [← hProgEq]; exact hPflOwn
    have hFrame := (hBody (hValidOf hDexS hDexCap) (hValidOf hPflS hPflCap) (hValidOf hVpS hVpCap) (hValidOf hOtS hOtCap)
      (hDisjDataOfNe hDexS hPflS (fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hPflCap)
      (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
      (hDisjDataOfNe hDexS hOtS (splTokAcc_ne_perc hInv hOtTok hDexOwnP).symm hDexCap hOtCap)
      (hDisjDataOfNe hPflS hVpS (splTokAcc_ne_perc hInv hVpTok hPflOwnP).symm hPflCap hVpCap)
      (hDisjDataOfNe hPflS hOtS (splTokAcc_ne_perc hInv hOtTok hPflOwnP).symm hPflCap hOtCap)).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact hDone fun x hx =>
      hFrame x (hXLo x hx)
        (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
        (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalCapital 8 hDexCap (by decide) x hx)
        (hNotRSub pfl hPflS (hMagNeR pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size PflOff.capital 8 hPflCap (by decide) x hx)
        (hNotRSub vaultPda hVpS (hSplNeR vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
        (hNotRSub ownerTok hOtS (hSplNeR ownerTok hOtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hOtCap (by decide) x hx)
        (Or.inr (hNotRSub ownerTok hOtS (hSplNeR ownerTok hOtTok) SPL_TOKEN_SIZE 72 57 hOtCap (by decide) x hx))
  simp only [c6, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 7: WithdrawCollateral
  by_cases c7 : (w.svm.readU8 (ix.ptr + 0) == IxOp.withdrawCollateral) = true
  · simp only [c7, ↓reduceIte] at k2
    obtain ⟨dex, pfl, _owner, destTok, _mint, vaultPda, tokProg, _ix0, _progId0, _amt,
      hP7, _, hDexOwn, hDexLen, hDexMag, hPflOwn, hPflLen, hPflMag, _, _, _, _, _, _, hToks, hBody⟩ :=
      compiled_op7_withdrawCollateral_spec hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', hRDex, hRPfl, _, hRDt, _, hRVp, hRTk⟩ := parseStrict7_reach hP7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hPflS := hInTxSlot pfl hRPfl
    have hDtS := hInTxSlot destTok hRDt; have hVpS := hInTxSlot vaultPda hRVp; have hTkS := hInTxSlot tokProg hRTk
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have ⟨hVpTok, hDtTok⟩ := hToks (hValidOf hDexS hDexCap) (hValidOf hPflS hPflCap)
      (hValidOf hTkS (Nat.zero_le _)) (hValidOf hVpS (Nat.zero_le _)) (hValidOf hDtS (Nat.zero_le _))
      (hdrDisj_of_slot hInv hTkS hDexS hDexCap) (hdrDisj_of_slot hInv hTkS hPflS hPflCap)
      (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hPflS hPflCap)
      (hdrDisj_of_slot hInv hDtS hDexS hDexCap) (hdrDisj_of_slot hInv hDtS hPflS hPflCap)
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have ⟨hDtCap, _⟩ := splTokAcc_cap hInv hDtS hDtTok
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hPflOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr pfl) = w.percProg := by rw [← hProgEq]; exact hPflOwn
    have hFrame := (hBody (hValidOf hDexS hDexCap) (hValidOf hPflS hPflCap) (hValidOf hVpS hVpCap) (hValidOf hDtS hDtCap)
      (hValidOf hTkS (Nat.zero_le _))
      (hDisjDataOfNe hDexS hPflS (fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hPflCap)
      (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
      (hDisjDataOfNe hDexS hDtS (splTokAcc_ne_perc hInv hDtTok hDexOwnP).symm hDexCap hDtCap)
      (hDisjDataOfNe hPflS hVpS (splTokAcc_ne_perc hInv hVpTok hPflOwnP).symm hPflCap hVpCap)
      (hDisjDataOfNe hPflS hDtS (splTokAcc_ne_perc hInv hDtTok hPflOwnP).symm hPflCap hDtCap)
      (slot_disj_key_data hInv hTkS hDexS hDexCap) (slot_disj_key_data hInv hTkS hPflS hPflCap)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact hDone fun x hx =>
      hFrame x (hXLo x hx)
        (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
        (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalCapital 8 hDexCap (by decide) x hx)
        (hNotRSub pfl hPflS (hMagNeR pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size PflOff.capital 8 hPflCap (by decide) x hx)
        (hNotRSub vaultPda hVpS (hSplNeR vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
        (hNotRSub destTok hDtS (hSplNeR destTok hDtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hDtCap (by decide) x hx)
  simp only [c7, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 8: DepositInsurance (`op8_donate_frame_or_owner_signer`!)
  by_cases c8 : (w.svm.readU8 (ix.ptr + 0) == IxOp.depositInsurance) = true
  · simp only [c8, ↓reduceIte] at k2
    obtain ⟨dex', mkt', rec', lp', lpTok', _mint', vp', _tk', _ix0', _pid0',
      hP8', hLpSig', hDexLen', hDexMag', hMktLen', hMktMag', hDonOrOwn⟩ :=
      op8_donate_frame_or_owner_signer hTx.splLaw k2
    rcases hDonOrOwn with ⟨hDonFrame, hLtTok', hVpTok'⟩ | hOwn8
    · -- Donate branch (`donate ≠ 0`): never writes ANY `InsReceipt`!
      obtain ⟨n0, hP0', _, hRDex, hRMkt, _, _, hRLt, _, hRVp, _⟩ := parse8_reach hP8'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
      have hDexS := hInTxSlot dex' hRDex; have hMktS := hInTxSlot mkt' hRMkt
      have hLtS := hInTxSlot lpTok' hRLt; have hVpS := hInTxSlot vp' hRVp
      have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex').toNat := by have := hInTxLenLe dex' hRDex; rw [hDexLen'] at this; exact this
      have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt').toNat := by have := hInTxLenLe mkt' hRMkt; rw [hMktLen'] at this; exact this
      have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok'
      have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok'
      exact hDone fun x hx =>
        hDonFrame ⟨hLtTok', hVpTok', hValidOf hDexS hDexCap⟩ (hValidOf hMktS hMktCap) x (hXLo x hx)
          (hNotRSub dex' hDexS (hMagNeR dex' MAGIC_DEX hDexMag' (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
          (hNotRSub dex' hDexS (hMagNeR dex' MAGIC_DEX hDexMag' (by decide)) DexOff.size DexOff.totalInsurance 8 hDexCap (by decide) x hx)
          (hNotRSub mkt' hMktS (hMagNeR mkt' MAGIC_MARKET hMktMag' (by decide)) MktOff.size MktOff.insurance 8 hMktCap (by decide) x hx)
          (hNotRSub lpTok' hLtS (hSplNeR lpTok' hLtTok') SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hLtCap (by decide) x hx)
          (hNotRSub vp' hVpS (hSplNeR vp' hVpTok') SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
          (hNotRSub lpTok' hLtS (hSplNeR lpTok' hLtTok') SPL_TOKEN_SIZE 72 57 hLtCap (by decide) x hx)
    · -- Share-minting branch (`donate = 0`): `hOwn8` proves `rec' ≠ r`!
      obtain ⟨dex, mkt, receipt, lp, lpTok, _mint, vaultPda, tokProg, _ix0, _progId0, _amt, donate,
        hP8, _, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, _, _, _, _, _, _, hRecInfo, hToks, hBody⟩ :=
        compiled_op8_depositInsurance_spec_ext hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
      have hEq8 : (dex', mkt', rec', lp', lpTok', _mint', vp', _tk', _ix0', _pid0') =
          (dex, mkt, receipt, lp, lpTok, _mint, vaultPda, tokProg, _ix0, _progId0) := by
        rw [hP8] at hP8'; injection hP8' with hV _; exact hV.symm
      simp only [Prod.mk.injEq] at hEq8
      rcases hEq8 with ⟨_, _, hRecEq, hLpEq, _, _, _, _, _, _⟩
      rw [hRecEq, hLpEq] at hOwn8
      rw [hLpEq] at hLpSig'
      obtain ⟨n0, hP0', _, hRDex, hRMkt, hRRec, hRLp, hRLt, _, hRVp, hRTk⟩ := parse8_reach hP8
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
      have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt; have hRecS := hInTxSlot receipt hRRec
      have hLpS := hInTxSlot lp hRLp; have hLtS := hInTxSlot lpTok hRLt
      have hVpS := hInTxSlot vaultPda hRVp; have hTkS := hInTxSlot tokProg hRTk
      have hRecNeR : receipt ≠ r := fun hEq => by
        subst hEq; exact hSignedNeR receipt lp hLpS hLpSig' (hOwn8 hRMag) rfl
      have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
      have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
      have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
      have hMktOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr mkt) = w.percProg := by rw [← hProgEq]; exact hMktOwn
      have hRecCap : donate = 0 → InsOff.size.toNat ≤ (w.slotCap receipt).toNat := fun hd0 => by
        have := hInTxLenLe receipt hRRec; rw [(hRecInfo hd0).2.1] at this; exact this
      have ⟨hLtTok, hVpTok⟩ := hToks (hValidOf hTkS (Nat.zero_le _)) (hValidOf hVpS (Nat.zero_le _)) (hValidOf hLtS (Nat.zero_le _))
        (fun hd0 => ⟨hValidOf hRecS (hRecCap hd0),
          hdrDisj_of_slot hInv hTkS hRecS (hRecCap hd0),
          hdrDisj_of_slot hInv hVpS hRecS (hRecCap hd0),
          hdrDisj_of_slot hInv hLtS hRecS (hRecCap hd0)⟩)
      have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
      have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
      have hRes := hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap) (hValidOf hVpS hVpCap) (hValidOf hLtS hLtCap)
        (hValidOf hTkS (Nat.zero_le _))
        (fun hd0 =>
          let hRecOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr receipt) = w.percProg := by
            rw [← hProgEq]; exact (hRecInfo hd0).1
          ⟨hValidOf hRecS (hRecCap hd0),
           hDisjDataOfNe hRecS hDexS (fun hEq => by have hRL := (hRecInfo hd0).2.1; rw [hEq, hDexLen] at hRL; exact absurd hRL (by decide)) (hRecCap hd0) hDexCap,
           hDisjDataOfNe hRecS hMktS (fun hEq => by have hRL := (hRecInfo hd0).2.1; rw [hEq, hMktLen] at hRL; exact absurd hRL (by decide)) (hRecCap hd0) hMktCap,
           hDisjDataOfNe hRecS hVpS (splTokAcc_ne_perc hInv hVpTok hRecOwnP).symm (hRecCap hd0) hVpCap,
           hDisjDataOfNe hRecS hLtS (splTokAcc_ne_perc hInv hLtTok hRecOwnP).symm (hRecCap hd0) hLtCap,
           (slot_disj_key_data hInv hTkS hRecS (hRecCap hd0)).symm⟩)
        (hDisjDataOfNe hDexS hMktS (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hMktCap)
        (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
        (hDisjDataOfNe hDexS hLtS (splTokAcc_ne_perc hInv hLtTok hDexOwnP).symm hDexCap hLtCap)
        (hDisjDataOfNe hMktS hVpS (splTokAcc_ne_perc hInv hVpTok hMktOwnP).symm hMktCap hVpCap)
        (hDisjDataOfNe hMktS hLtS (splTokAcc_ne_perc hInv hLtTok hMktOwnP).symm hMktCap hLtCap)
      have hFrame := hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact hDone fun x hx =>
        hFrame x (hXLo x hx)
          (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
          (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalInsurance 8 hDexCap (by decide) x hx)
          (hNotRSub mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size MktOff.insurance 8 hMktCap (by decide) x hx)
          (hNotRSub mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size MktOff.totalInsShares 8 hMktCap (by decide) x hx)
          (hNotRSub vaultPda hVpS (hSplNeR vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
          (hNotRSub lpTok hLtS (hSplNeR lpTok hLtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hLtCap (by decide) x hx)
          (Or.inr (hNotRSub lpTok hLtS (hSplNeR lpTok hLtTok) SPL_TOKEN_SIZE 72 57 hLtCap (by decide) x hx))
          (if hd0 : donate = 0 then Or.inr (hNotR receipt hRecS hRecNeR InsOff.size (hRecCap hd0) x hx) else Or.inl hd0)
  simp only [c8, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 9: WithdrawInsurance (`lp` signed ∧ `lp.key = receipt.owner` ⇒ `receipt ≠ r`!)
  by_cases c9 : (w.svm.readU8 (ix.ptr + 0) == IxOp.withdrawInsurance) = true
  · simp only [c9, ↓reduceIte] at k2
    obtain ⟨dex, mkt, receipt, lp, destTok, _mint, vaultPda, tokProg, _ix0, _progId0, payout,
      hP8, hLpSig, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, hRecOwn, hRecLen, hRecMag, _, _, _, _, hLpOwn, hToks, hBody⟩ :=
      compiled_op9_withdrawInsurance_spec_ext hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', hRDex, hRMkt, hRRec, hRLp, hRDt, _, hRVp, hRTk⟩ := parseStrict8_reach hP8
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt; have hRecS := hInTxSlot receipt hRRec
    have hLpS := hInTxSlot lp hRLp; have hDtS := hInTxSlot destTok hRDt
    have hVpS := hInTxSlot vaultPda hRVp; have hTkS := hInTxSlot tokProg hRTk
    have hRecNeR : receipt ≠ r := hSignedNeR receipt lp hLpS hLpSig hLpOwn
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hRecCap : InsOff.size.toNat ≤ (w.slotCap receipt).toNat := by have := hInTxLenLe receipt hRRec; rw [hRecLen] at this; exact this
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hMktOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr mkt) = w.percProg := by rw [← hProgEq]; exact hMktOwn
    have hRecOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr receipt) = w.percProg := by rw [← hProgEq]; exact hRecOwn
    have hTokIf : payout > 0 → SplTokAcc w.svm vaultPda ∧ SplTokAcc w.svm destTok := fun hPos =>
      hToks hPos (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap) (hValidOf hRecS hRecCap)
        (hValidOf hTkS (Nat.zero_le _)) (hValidOf hVpS (Nat.zero_le _)) (hValidOf hDtS (Nat.zero_le _))
        (hdrDisj_of_slot hInv hTkS hDexS hDexCap) (hdrDisj_of_slot hInv hTkS hMktS hMktCap) (hdrDisj_of_slot hInv hTkS hRecS hRecCap)
        (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hMktS hMktCap) (hdrDisj_of_slot hInv hVpS hRecS hRecCap)
        (hdrDisj_of_slot hInv hDtS hDexS hDexCap) (hdrDisj_of_slot hInv hDtS hMktS hMktCap) (hdrDisj_of_slot hInv hDtS hRecS hRecCap)
    have hRes := hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap) (hValidOf hRecS hRecCap) (hValidOf hTkS (Nat.zero_le _))
      (hDisjDataOfNe hDexS hMktS (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hMktCap)
      (hDisjDataOfNe hDexS hRecS (fun hEq => by rw [hEq, hRecMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hRecCap)
      (hDisjDataOfNe hMktS hRecS (fun hEq => by rw [hEq, hRecMag] at hMktMag; exact absurd hMktMag (by decide)) hMktCap hRecCap)
      (slot_disj_key_data hInv hTkS hDexS hDexCap) (slot_disj_key_data hInv hTkS hMktS hMktCap) (slot_disj_key_data hInv hTkS hRecS hRecCap)
      (fun hPos =>
        let ⟨hVpTok, hDtTok⟩ := hTokIf hPos
        let ⟨hVpCap, hVpBuf⟩ := splTokAcc_cap hInv hVpS hVpTok
        let ⟨hDtCap, hDtBuf⟩ := splTokAcc_cap hInv hDtS hDtTok
        ⟨hVpBuf, hDtBuf,
         hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap,
         hDisjDataOfNe hDexS hDtS (splTokAcc_ne_perc hInv hDtTok hDexOwnP).symm hDexCap hDtCap,
         hDisjDataOfNe hMktS hVpS (splTokAcc_ne_perc hInv hVpTok hMktOwnP).symm hMktCap hVpCap,
         hDisjDataOfNe hMktS hDtS (splTokAcc_ne_perc hInv hDtTok hMktOwnP).symm hMktCap hDtCap,
         hDisjDataOfNe hRecS hVpS (splTokAcc_ne_perc hInv hVpTok hRecOwnP).symm hRecCap hVpCap,
         hDisjDataOfNe hRecS hDtS (splTokAcc_ne_perc hInv hDtTok hRecOwnP).symm hRecCap hDtCap⟩)
    have hFrame := hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply hDone; intro x hx
    refine hFrame x (hXLo x hx)
      (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
      (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalInsurance 8 hDexCap (by decide) x hx)
      (hNotRSub mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size MktOff.insurance 8 hMktCap (by decide) x hx)
      (hNotRSub mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size MktOff.totalInsShares 8 hMktCap (by decide) x hx)
      (hNotRSub receipt hRecS hRecNeR InsOff.size InsOff.shares 8 hRecCap (by decide) x hx) ?_
    by_cases hp0 : payout = 0
    · exact Or.inl hp0
    · have hPos : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h0 => hp0 (UInt64.toNat_inj.mp h0))
      have ⟨hVpTok, hDtTok⟩ := hTokIf hPos
      have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
      have ⟨hDtCap, _⟩ := splTokAcc_cap hInv hDtS hDtTok
      exact Or.inr ⟨hNotRSub vaultPda hVpS (hSplNeR vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx,
        hNotRSub destTok hDtS (hSplNeR destTok hDtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hDtCap (by decide) x hx⟩
  simp only [c9, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 10: RefreshLeg
  by_cases c10 : (w.svm.readU8 (ix.ptr + 0) == IxOp.refreshLeg) = true
  · simp only [c10, ↓reduceIte] at k2
    obtain ⟨n0, dex, mkt, pfl, _ix0, _progId0, _optFlag,
      hP0', hn3, hN1, hN2, _, hDexLen, hDexMag, _, hMktLen, hMktMag, _, hPflLen, hPflMag, _, _, _, hKR⟩ :=
      compiled_op10_refreshLeg_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have r1 : CursorReachableN dex w.svm 1 mkt := .next .zero hN1
    have r2 : CursorReachableN dex w.svm 2 pfl := .next r1 hN2
    have hDexS := hInTxSlot dex ⟨0, by omega, .zero⟩
    have hMktS := hInTxSlot mkt ⟨1, by omega, r1⟩
    have hPflS := hInTxSlot pfl ⟨2, by omega, r2⟩
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex ⟨0, by omega, .zero⟩; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt ⟨1, by omega, r1⟩; rw [hMktLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl ⟨2, by omega, r2⟩; rw [hPflLen] at this; exact this
    have hRel := hKR (validLayout1_of_slots hInv hDexS hDexCap hMktS hMktCap hPflS hPflCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hMktMag; exact absurd hMktMag (by decide)))
    exact hDone fun x hx =>
      hRel.memOutside x (hXLo x hx)
        (hNotR dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotR mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
        (hNotR pfl hPflS (hMagNeR pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size hPflCap x hx)
  simp only [c10, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 11: Trade
  by_cases c11 : (w.svm.readU8 (ix.ptr + 0) == IxOp.trade) = true
  · simp only [c11, ↓reduceIte] at k2
    obtain ⟨dex, mkt, pflL, _ownerL, pflS, _ownerSRaw, _ownerS, _ix0, _progId0,
      hP6, _, _, _, hPflNe, _, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag,
      _, hPLLen, hPLMag, _, hPSLen, hPSMag, _, _, _, _, _, hKR⟩ :=
      compiled_op11_trade_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', hRDex, hRMkt, hRPL, _, hRPS, _⟩ := parse6_reach hP6
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hPLS := hInTxSlot pflL hRPL; have hPSS := hInTxSlot pflS hRPS
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hPLCap : PflOff.size.toNat ≤ (w.slotCap pflL).toNat := by have := hInTxLenLe pflL hRPL; rw [hPLLen] at this; exact this
    have hPSCap : PflOff.size.toNat ≤ (w.slotCap pflS).toNat := by have := hInTxLenLe pflS hRPS; rw [hPSLen] at this; exact this
    have hRewLe := hInv.allMktRewBpsLe mkt hMktS (by rw [← hProgEq]; exact hMktOwn) hMktLen hMktMag
    have hRel := hKR (validLayout2_of_slots hInv hDexS hDexCap hMktS hMktCap hPLS hPLCap hPSS hPSCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPLMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPSMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPLMag] at hMktMag; exact absurd hMktMag (by decide))
      (fun hEq => by rw [hEq, hPSMag] at hMktMag; exact absurd hMktMag (by decide))
      (fun hEq => hPflNe (by rw [hEq]))) hRewLe
    exact hDone fun x hx =>
      hRel.memOutside x (hXLo x hx)
        (hNotR dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotR mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
        (hNotR pflL hPLS (hMagNeR pflL MAGIC_PORTFOLIO hPLMag (by decide)) PflOff.size hPLCap x hx)
        (hNotR pflS hPSS (hMagNeR pflS MAGIC_PORTFOLIO hPSMag (by decide)) PflOff.size hPSCap x hx)
  simp only [c11, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 12: Liquidate
  by_cases c12 : (w.svm.readU8 (ix.ptr + 0) == IxOp.liquidate) = true
  · simp only [c12, ↓reduceIte] at k2
    obtain ⟨n0, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, _ix0, progId0, mode, liqFee,
      hP0', hn7, hN1, hN2, hN3, hN4, hN5, hN6, hModeLe, _, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, hPflOwn, hPflLen, hPflMag,
      _, _, _, _, _, hBody⟩ :=
      compiled_op12_liquidate_spec_ext hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have r1 : CursorReachableN dex w.svm 1 mkt := .next .zero hN1
    have r2 : CursorReachableN dex w.svm 2 pfl := .next r1 hN2
    have r3 : CursorReachableN dex w.svm 3 liqTok := .next r2 hN3
    have r4 : CursorReachableN dex w.svm 4 mint := .next r3 hN4
    have r5 : CursorReachableN dex w.svm 5 vaultPda := .next r4 hN5
    have r6 : CursorReachableN dex w.svm 6 tokProg := .next r5 hN6
    have hDexS := hInTxSlot dex ⟨0, by omega, .zero⟩; have hMktS := hInTxSlot mkt ⟨1, by omega, r1⟩
    have hPflS := hInTxSlot pfl ⟨2, by omega, r2⟩; have hLtS := hInTxSlot liqTok ⟨3, by omega, r3⟩
    have hVpS := hInTxSlot vaultPda ⟨5, by omega, r5⟩; have hTkS := hInTxSlot tokProg ⟨6, by omega, r6⟩
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex ⟨0, by omega, .zero⟩; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt ⟨1, by omega, r1⟩; rw [hMktLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl ⟨2, by omega, r2⟩; rw [hPflLen] at this; exact this
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hMktOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr mkt) = w.percProg := by rw [← hProgEq]; exact hMktOwn
    have hPflOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr pfl) = w.percProg := by rw [← hProgEq]; exact hPflOwn
    have hDexNeMkt : dex ≠ mkt := fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)
    have hDexNePfl : dex ≠ pfl := fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide)
    have hMktNePfl : mkt ≠ pfl := fun hEq => by rw [hEq, hPflMag] at hMktMag; exact absurd hMktMag (by decide)
    have ⟨hTokAcc, hBody2⟩ := hBody
      (validLayout1_of_slots hInv hDexS hDexCap hMktS hMktCap hPflS hPflCap hDexNeMkt hDexNePfl hMktNePfl)
      (hValidOf hTkS (Nat.zero_le _))
      (slot_disj_key_data hInv hTkS hDexS hDexCap)
      (slot_disj_key_data hInv hTkS hMktS hMktCap)
      (slot_disj_key_data hInv hTkS hPflS hPflCap)
    have hTokIf : liqFee > 0 → SplTokAcc w.svm vaultPda ∧ SplTokAcc w.svm liqTok := fun hPos =>
      hTokAcc hPos (hValidOf hVpS (Nat.zero_le _)) (hValidOf hLtS (Nat.zero_le _))
        (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hMktS hMktCap) (hdrDisj_of_slot hInv hVpS hPflS hPflCap)
        (hdrDisj_of_slot hInv hLtS hDexS hDexCap) (hdrDisj_of_slot hInv hLtS hMktS hMktCap) (hdrDisj_of_slot hInv hLtS hPflS hPflCap)
    have hOp12 := hBody2 (fun hPos => by
      have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
      have ⟨hVpCap, hVpBuf⟩ := splTokAcc_cap hInv hVpS hVpTok
      have ⟨hLtCap, hLtBuf⟩ := splTokAcc_cap hInv hLtS hLtTok
      exact ⟨hVpBuf, hLtBuf,
        hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap,
        hDisjDataOfNe hDexS hLtS (splTokAcc_ne_perc hInv hLtTok hDexOwnP).symm hDexCap hLtCap,
        hDisjDataOfNe hMktS hVpS (splTokAcc_ne_perc hInv hVpTok hMktOwnP).symm hMktCap hVpCap,
        hDisjDataOfNe hMktS hLtS (splTokAcc_ne_perc hInv hLtTok hMktOwnP).symm hMktCap hLtCap,
        hDisjDataOfNe hPflS hVpS (splTokAcc_ne_perc hInv hVpTok hPflOwnP).symm hPflCap hVpCap,
        hDisjDataOfNe hPflS hLtS (splTokAcc_ne_perc hInv hLtTok hPflOwnP).symm hPflCap hLtCap⟩)
    have hTokDisjX : ∀ x, inReceiptNonLam r x →
        liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 x ∧
                      ¬ UserSecurity.inSpan (AccountView.dataPtr liqTok + SPL_TOKEN_AMOUNT_OFF) 8 x) := by
      intro x hx
      by_cases hf0 : liqFee = 0
      · exact Or.inl hf0
      · have hPos : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h0 => hf0 (UInt64.toNat_inj.mp h0))
        have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
        have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
        have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
        exact Or.inr ⟨hNotRSub vaultPda hVpS (hSplNeR vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx,
          hNotRSub liqTok hLtS (hSplNeR liqTok hLtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hLtCap (by decide) x hx⟩
    by_cases hm0 : mode = 0
    · have hFrame := (hOp12.1 hm0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact hDone fun x hx =>
        hFrame x (hXLo x hx)
          (hNotR dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
          (hNotR mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
          (hNotR pfl hPflS (hMagNeR pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size hPflCap x hx)
          (hTokDisjX x hx)
    · have hm1 : mode = 1 := by
        have hne0 : mode.toNat ≠ 0 := fun h0 => hm0 (by cases mode with | ofBitVec bv => congr 1; exact BitVec.eq_of_toNat_eq h0)
        have h1 : mode.toNat = 1 := by omega
        cases mode with | ofBitVec bv => congr 1; exact BitVec.eq_of_toNat_eq h1
      have ⟨hn9, liqPfl, liqOwner, hNcLp, hPre1, hBody1⟩ := hOp12.2 hm1
        (hdrDisj_of_slot hInv hTkS hDexS hDexCap)
        (hdrDisj_of_slot hInv hTkS hMktS hMktCap)
        (hdrDisj_of_slot hInv hTkS hPflS hPflCap)
        (fun hPos => by
          have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
          have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
          have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
          exact ⟨hdrDisj_of_slot hInv hTkS hVpS hVpCap, hdrDisj_of_slot hInv hTkS hLtS hLtCap⟩)
      have r7 : CursorReachableN dex w.svm 7 liqPfl := .next r6 hNcLp
      have hLpS := hInTxSlot liqPfl ⟨7, by omega, r7⟩
      have hProgDisj : ∀ (b sz : UInt64), w.isAcctSlot b → sz.toNat ≤ (w.slotCap b).toNat →
          ∀ a, UserSecurity.inSpan progId0 32 a → ¬ UserSecurity.inSpan (AccountView.dataPtr b) sz a := fun b sz hb hcap a ha hin => by
        have hd := hBufValid.2.2.2.1 b hb
        have hBD := validAccBuf_dataPtr (hValidOf hb hcap)
        have hBV := hInv.acctSlotValid b hb
        have h88Cap := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap b) (by have := hBV.2; omega)
        unfold UserSecurity.spansDisjoint at hd; unfold UserSecurity.inSpan at ha hin; rcases hd with d | d <;> omega
      have hKeyData : ∀ (k b sz : UInt64), w.isAcctSlot k → w.isAcctSlot b → sz.toNat ≤ (w.slotCap b).toNat →
          ∀ (a : UInt64), UserSecurity.inSpan (AccountView.keyPtr k) 32 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr b) sz a := fun k b sz hk hb hcap a hx hin => by
        have hd := slot_disj_key_data hInv hk hb hcap
        unfold UserSecurity.spansDisjoint at hd; unfold UserSecurity.inSpan at hx hin; rcases hd with d | d <;> omega
      have hDBuf := hInv.acctSlotValid dex hDexS; have hPBuf := hInv.acctSlotValid pfl hPflS
      have hKeyDisj : ∀ (a : UInt64), (UserSecurity.inSpan progId0 32 a ∨ UserSecurity.inSpan (AccountView.keyPtr dex) 32 a ∨ UserSecurity.inSpan (AccountView.keyPtr pfl) 32 a) →
          UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr pfl) PflOff.size a ∧
          (liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a ∧
                         ¬ UserSecurity.inSpan (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE a)) := fun a ha => by
        have hLo : UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat := by
          rcases ha with h | h | h
          · have := hBufValid.1; unfold UserSecurity.inSpan at h; omega
          · have := validAccBuf_keyPtr hDBuf; have := hDBuf.1; unfold UserSecurity.inSpan at h; omega
          · have := validAccBuf_keyPtr hPBuf; have := hPBuf.1; unfold UserSecurity.inSpan at h; omega
        refine ⟨hLo, ?_, ?_, ?_, ?_⟩
        · rcases ha with h | h | h
          · exact hProgDisj dex DexOff.size hDexS hDexCap a h
          · exact hKeyData dex dex DexOff.size hDexS hDexS hDexCap a h
          · exact hKeyData pfl dex DexOff.size hPflS hDexS hDexCap a h
        · rcases ha with h | h | h
          · exact hProgDisj mkt MktOff.size hMktS hMktCap a h
          · exact hKeyData dex mkt MktOff.size hDexS hMktS hMktCap a h
          · exact hKeyData pfl mkt MktOff.size hPflS hMktS hMktCap a h
        · rcases ha with h | h | h
          · exact hProgDisj pfl PflOff.size hPflS hPflCap a h
          · exact hKeyData dex pfl PflOff.size hDexS hPflS hPflCap a h
          · exact hKeyData pfl pfl PflOff.size hPflS hPflS hPflCap a h
        · by_cases hf0 : liqFee = 0
          · exact Or.inl hf0
          · have hPos : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h0 => hf0 (UInt64.toNat_inj.mp h0))
            have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
            have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
            have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
            refine Or.inr ⟨?_, ?_⟩
            · rcases ha with h | h | h
              · exact hProgDisj vaultPda SPL_TOKEN_SIZE hVpS hVpCap a h
              · exact hKeyData dex vaultPda SPL_TOKEN_SIZE hDexS hVpS hVpCap a h
              · exact hKeyData pfl vaultPda SPL_TOKEN_SIZE hPflS hVpS hVpCap a h
            · rcases ha with h | h | h
              · exact hProgDisj liqTok SPL_TOKEN_SIZE hLtS hLtCap a h
              · exact hKeyData dex liqTok SPL_TOKEN_SIZE hDexS hLtS hLtCap a h
              · exact hKeyData pfl liqTok SPL_TOKEN_SIZE hPflS hLtS hLtCap a h
      have hDKp := validAccBuf_keyPtr hDBuf; have hPKp := validAccBuf_keyPtr hPBuf
      have ⟨hNcLo, hPflNeLpK, hLpOwnRaw, hLpLen⟩ := hPre1
        (hValidOf hLpS (Nat.zero_le _))
        (hdrDisj_of_slot hInv hLpS hDexS hDexCap) (hdrDisj_of_slot hInv hLpS hMktS hMktCap) (hdrDisj_of_slot hInv hLpS hPflS hPflCap)
        (fun hPos => by
          have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
          have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
          have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
          exact ⟨hdrDisj_of_slot hInv hLpS hVpS hVpCap, hdrDisj_of_slot hInv hLpS hLtS hLtCap⟩)
        hBufValid.2.1 (by have := hPBuf.2; omega) (fun a ha => hKeyDisj a (by rcases ha with h | h; exact Or.inl h; exact Or.inr (Or.inr h)))
      have r8 : CursorReachableN dex w.svm 8 liqOwner := .next r7 hNcLo
      have hLoS := hInTxSlot liqOwner ⟨8, by omega, r8⟩
      have hLpCap : PflOff.size.toNat ≤ (w.slotCap liqPfl).toNat := by have := hInTxLenLe liqPfl ⟨7, by omega, r7⟩; rw [hLpLen] at this; exact this
      have hLpOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr liqPfl) = w.percProg := by rw [← hProgEq]; exact hLpOwnRaw
      have hM1 := hBody1 (hValidOf hLpS hLpCap)
        (hdrDisj_of_slot hInv hLpS hDexS hDexCap) (hdrDisj_of_slot hInv hLpS hMktS hMktCap) (hdrDisj_of_slot hInv hLpS hPflS hPflCap)
        (hDisjDataOfNe hLpS hDexS (fun hEq => by rw [hEq, hDexLen] at hLpLen; exact absurd hLpLen (by decide)) hLpCap hDexCap)
        (hDisjDataOfNe hLpS hMktS (fun hEq => by rw [hEq, hMktLen] at hLpLen; exact absurd hLpLen (by decide)) hLpCap hMktCap)
        (hDisjDataOfNe hLpS hPflS (fun hEq => hPflNeLpK (by rw [hEq])) hLpCap hPflCap)
        (hValidOf hLoS (Nat.zero_le _))
        (hdrDisj_of_slot hInv hLoS hDexS hDexCap) (hdrDisj_of_slot hInv hLoS hMktS hMktCap) (hdrDisj_of_slot hInv hLoS hPflS hPflCap)
        (fun hPos => by
          have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
          have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
          have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
          exact ⟨hdrDisj_of_slot hInv hLpS hVpS hVpCap, hdrDisj_of_slot hInv hLpS hLtS hLtCap,
            hDisjDataOfNe hLpS hVpS (splTokAcc_ne_perc hInv hVpTok hLpOwnP).symm hLpCap hVpCap,
            hDisjDataOfNe hLpS hLtS (splTokAcc_ne_perc hInv hLtTok hLpOwnP).symm hLpCap hLtCap,
            hdrDisj_of_slot hInv hLoS hVpS hVpCap, hdrDisj_of_slot hInv hLoS hLtS hLtCap⟩)
        hBufValid.2.1 (by have := hDBuf.2; omega) (by have := hPBuf.2; omega) hKeyDisj
      have hFrame := hM1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hLpNeR : liqPfl ≠ r := hLenNeR liqPfl PflOff.size hLpLen (by decide)
      exact hDone fun x hx =>
        hFrame x (hXLo x hx)
          (hNotR dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
          (hNotR mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
          (hNotR pfl hPflS (hMagNeR pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size hPflCap x hx)
          (hNotR liqPfl hLpS hLpNeR PflOff.size hLpCap x hx)
          (hTokDisjX x hx)
  simp only [c12, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 13: ClearDeadLeg
  by_cases c13 : (w.svm.readU8 (ix.ptr + 0) == IxOp.clearDeadLeg) = true
  · simp only [c13, ↓reduceIte] at k2
    obtain ⟨dex, mkt, pfl, _ix0, _progId0, hP3, _, hDexLen, hDexMag, _, hMktLen, hMktMag, _, hPflLen, hPflMag, _, _, hKR⟩ :=
      compiled_op13_clearDeadLeg_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, _, hRDex, hRMkt, hRPfl⟩ := parseStrict3_reach hP3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt; have hPflS := hInTxSlot pfl hRPfl
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have hRel := hKR (validLayout1_of_slots hInv hDexS hDexCap hMktS hMktCap hPflS hPflCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hMktMag; exact absurd hMktMag (by decide)))
    exact hDone fun x hx =>
      hRel.memOutside x (hXLo x hx)
        (hNotR dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotR mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
        (hNotR pfl hPflS (hMagNeR pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size hPflCap x hx)
  simp only [c13, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 14: StartWindDown
  by_cases c14 : (w.svm.readU8 (ix.ptr + 0) == IxOp.startWindDown) = true
  · simp only [c14, ↓reduceIte] at k2
    obtain ⟨mkt, _caller, _ix0, _progId0, hP2, _, _, hMktLen, hMktMag, _, hBody⟩ :=
      compiled_op14_startWindDown_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, hRMkt, _⟩ := parseStrict2_reach hP2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hMktS := hInTxSlot mkt hRMkt
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hFrame := (hBody (hValidOf hMktS hMktCap)).2.2.2.2.2.2.2.2.2
    have hMktNeR : mkt ≠ r := hMagNeR mkt MAGIC_MARKET hMktMag (by decide)
    exact hDone fun x hx =>
      hFrame x (hXLo x hx)
        (fun hEq => hNotRSub mkt hMktS hMktNeR MktOff.size MktOff.status 1 hMktCap (by decide) x hx
          (by rw [hEq]; unfold UserSecurity.inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega))
        (hNotRSub mkt hMktS hMktNeR MktOff.size MktOff.windDownSlot 8 hMktCap (by decide) x hx)
  simp only [c14, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 15: ForceClosePair
  by_cases c15 : (w.svm.readU8 (ix.ptr + 0) == IxOp.forceClosePair) = true
  · simp only [c15, ↓reduceIte] at k2
    obtain ⟨dex, mkt, pflL, pflS, _ix0, _progId0, hP4, hPLNePSk, _, hDexLen, hDexMag, _, hMktLen, hMktMag,
      _, hPLLen, hPLMag, _, hPSLen, hPSMag, _, _, _, hKR⟩ :=
      compiled_op15_forceClosePair_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', hRDex, hRMkt, hRPL, hRPS⟩ := parseStrict4_reach hP4
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hPLS := hInTxSlot pflL hRPL; have hPSS := hInTxSlot pflS hRPS
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hPLCap : PflOff.size.toNat ≤ (w.slotCap pflL).toNat := by have := hInTxLenLe pflL hRPL; rw [hPLLen] at this; exact this
    have hPSCap : PflOff.size.toNat ≤ (w.slotCap pflS).toNat := by have := hInTxLenLe pflS hRPS; rw [hPSLen] at this; exact this
    have hRel := hKR (validLayout2_of_slots hInv hDexS hDexCap hMktS hMktCap hPLS hPLCap hPSS hPSCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPLMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPSMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPLMag] at hMktMag; exact absurd hMktMag (by decide))
      (fun hEq => by rw [hEq, hPSMag] at hMktMag; exact absurd hMktMag (by decide))
      (fun hEq => hPLNePSk (by rw [hEq])))
    exact hDone fun x hx =>
      hRel.memOutside x (hXLo x hx)
        (hNotR dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotR mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
        (hNotR pflL hPLS (hMagNeR pflL MAGIC_PORTFOLIO hPLMag (by decide)) PflOff.size hPLCap x hx)
        (hNotR pflS hPSS (hMagNeR pflS MAGIC_PORTFOLIO hPSMag (by decide)) PflOff.size hPSCap x hx)
  simp only [c15, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 16: ResolveMarket
  by_cases c16 : (w.svm.readU8 (ix.ptr + 0) == IxOp.resolveMarket) = true
  · simp only [c16, ↓reduceIte] at k2
    obtain ⟨dex, mkt, _ix0, _progId0, hP2, _, hDexLen, hDexMag, _, hMktLen, hMktMag, _, _, _, _, hBody⟩ :=
      compiled_op16_resolveMarket_spec_ext k2
    obtain ⟨n0, hP0', _, hRDex, hRMkt⟩ := parseStrict2_reach hP2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have ⟨_, _, _, _, _, _, _, _, _, _, _, hFrame, _⟩ :=
      hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap)
        (hDisjDataOfNe hDexS hMktS (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hMktCap)
    exact hDone fun x hx =>
      hFrame x (hXLo x hx)
        (hNotR dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotR mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
  simp only [c16, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 17: ClaimResolved
  by_cases c17 : (w.svm.readU8 (ix.ptr + 0) == IxOp.claimResolved) = true
  · simp only [c17, ↓reduceIte] at k2
    obtain ⟨dex, mkt, pfl, _ix0, _progId0, hP3, _, hDexLen, hDexMag, _, hMktLen, hMktMag, _, hPflLen, hPflMag, _, _, _, hKR⟩ :=
      compiled_op17_claimResolved_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, _, hRDex, hRMkt, hRPfl⟩ := parseStrict3_reach hP3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt; have hPflS := hInTxSlot pfl hRPfl
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have hRel := hKR (validLayout1_of_slots hInv hDexS hDexCap hMktS hMktCap hPflS hPflCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hMktMag; exact absurd hMktMag (by decide)))
    exact hDone fun x hx =>
      hRel.memOutside x (hXLo x hx)
        (hNotR dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotR mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size hMktCap x hx)
        (hNotR pfl hPflS (hMagNeR pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size hPflCap x hx)
  simp only [c17, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 18: TombstoneMarket
  by_cases c18 : (w.svm.readU8 (ix.ptr + 0) == IxOp.tombstoneMarket) = true
  · simp only [c18, ↓reduceIte] at k2
    obtain ⟨mkt, _ix0, _progId0, hP1, _, hMktLen, hMktMag, _, _, _, _, _, _, hBody⟩ :=
      compiled_op18_tombstoneMarket_spec k2
    obtain ⟨n0, hP0', hRMkt⟩ := parseStrict1_reach hP1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hMktS := hInTxSlot mkt hRMkt
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hFrame := (hBody (hValidOf hMktS hMktCap)).2.2.2.2.2.2.2.2.2
    exact hDone fun x hx =>
      hFrame x (fun hEq => hNotRSub mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size MktOff.status 1 hMktCap (by decide) x hx
        (by rw [hEq]; unfold UserSecurity.inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega))
  simp only [c18, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 19: CloseAccount (`acc.magic = MAGIC_INSURANCE` ⇒ `auth` signed ∧ `auth.key = acc.owner` ⇒ `acc ≠ r`!)
  by_cases c19 : (w.svm.readU8 (ix.ptr + 0) == IxOp.closeAccount) = true
  · simp only [c19, ↓reduceIte] at k2
    obtain ⟨acc, auth, _destRaw, dest, _ix0, _progId0, sz, hP3, hResD, hAuthSig, _, hSzLe, hKind, hBody⟩ :=
      compiled_op19_closeAccount_spec k2
    obtain ⟨n0, hP0', _, _, hRAcc, hRAuth, hRDestR⟩ := parse3_reach hP3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hRDest : AccInTx n0 acc w.svm dest := by rcases resolveDup_eq_or hResD with rfl | rfl; exact hRDestR; exact hRAuth
    have hAccS := hInTxSlot acc hRAcc; have hAuthS := hInTxSlot auth hRAuth; have hDestS := hInTxSlot dest hRDest
    have hAccCap : sz.toNat ≤ (w.slotCap acc).toNat := Nat.le_trans hSzLe (hInTxLenLe acc hRAcc)
    have hAccNeR : acc ≠ r := by
      rcases hKind with ⟨hMag, _, _, _, _, _⟩ | ⟨_, _, hAuthOwn, _⟩ | ⟨hMag, _, _⟩
      · exact hMagNeR acc MAGIC_PORTFOLIO hMag (by decide)
      · exact hSignedNeR acc auth hAuthS hAuthSig hAuthOwn
      · exact hMagNeR acc MAGIC_MARKET hMag (by decide)
    have hFrame := (hBody (hValidOf hAccS hAccCap) (hValidOf hDestS (Nat.zero_le _))
      (slot_disj_data_lam hInv hAccS hDestS hAccCap)).2
    exact hDone fun x hx =>
      hFrame x (hNotR acc hAccS hAccNeR sz hAccCap x hx)
        (hNotRLam acc hAccS x hx)
        (hNotRLam dest hDestS x hx)
  simp only [c19, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 20: SweepSurplus
  by_cases c20 : (w.svm.readU8 (ix.ptr + 0) == IxOp.sweepSurplus) = true
  · simp only [c20, ↓reduceIte] at k2
    obtain ⟨dex, _caller, _mint, vaultPda, feeVaultTok, tokProg, _ix0, _progId0, _sweepAmt,
      hP6, _, hDexOwn, hDexLen, hDexMag, _, _, _, _, _, hToks, hBody⟩ :=
      compiled_op20_sweepSurplus_spec hTx.splLaw k2
    obtain ⟨n0, hP0', hRDex, _, _, hRVp, hRFv, hRTok⟩ := parseStrict6_reach hP6
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hVpS := hInTxSlot vaultPda hRVp
    have hFvS := hInTxSlot feeVaultTok hRFv; have hTkS := hInTxSlot tokProg hRTok
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have ⟨hVpTok, hFvTok⟩ := hToks (hValidOf hDexS hDexCap) (hValidOf hTkS (Nat.zero_le _))
      (hValidOf hVpS (Nat.zero_le _)) (hValidOf hFvS (Nat.zero_le _))
      (hdrDisj_of_slot hInv hTkS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hFvS hDexS hDexCap)
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have ⟨hFvCap, _⟩ := splTokAcc_cap hInv hFvS hFvTok
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ :=
      hBody (hValidOf hDexS hDexCap) (hValidOf hVpS hVpCap) (hValidOf hFvS hFvCap) (hValidOf hTkS (Nat.zero_le _))
        (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
        (hDisjDataOfNe hDexS hFvS (splTokAcc_ne_perc hInv hFvTok hDexOwnP).symm hDexCap hFvCap)
        (slot_disj_key_data hInv hTkS hDexS hDexCap)
    exact hDone fun x hx =>
      hFrame x (hXLo x hx)
        (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalSurplus 8 hDexCap (by decide) x hx)
        (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
        (hNotRSub vaultPda hVpS (hSplNeR vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
        (hNotRSub feeVaultTok hFvS (hSplNeR feeVaultTok hFvTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hFvCap (by decide) x hx)
  simp only [c20, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 21: ClaimReward
  by_cases c21 : (w.svm.readU8 (ix.ptr + 0) == IxOp.claimReward) = true
  · simp only [c21, ↓reduceIte] at k2
    obtain ⟨dex, mkt, _rewAuth, _mint, vaultPda, destTok, tokProg, _ix0, _progId0, _claimAmt,
      hP7, _, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, _, _, _, _, _, _, hToks, hBody⟩ :=
      compiled_op21_claimReward_spec hTx.splLaw k2
    obtain ⟨n0, hP0', hRDex, hRMkt, _, _, hRVp, hRDt, hRTok⟩ := parseStrict7_reach hP7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hVpS := hInTxSlot vaultPda hRVp; have hDtS := hInTxSlot destTok hRDt; have hTkS := hInTxSlot tokProg hRTok
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have ⟨hVpTok, hDtTok⟩ := hToks (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap)
      (hValidOf hTkS (Nat.zero_le _)) (hValidOf hVpS (Nat.zero_le _)) (hValidOf hDtS (Nat.zero_le _))
      (hdrDisj_of_slot hInv hTkS hDexS hDexCap) (hdrDisj_of_slot hInv hTkS hMktS hMktCap)
      (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hMktS hMktCap)
      (hdrDisj_of_slot hInv hDtS hDexS hDexCap) (hdrDisj_of_slot hInv hDtS hMktS hMktCap)
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have ⟨hDtCap, _⟩ := splTokAcc_cap hInv hDtS hDtTok
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hMktOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr mkt) = w.percProg := by rw [← hProgEq]; exact hMktOwn
    have hFrame := (hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap) (hValidOf hVpS hVpCap) (hValidOf hDtS hDtCap)
      (hValidOf hTkS (Nat.zero_le _))
      (hDisjDataOfNe hDexS hMktS (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hMktCap)
      (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
      (hDisjDataOfNe hDexS hDtS (splTokAcc_ne_perc hInv hDtTok hDexOwnP).symm hDexCap hDtCap)
      (hDisjDataOfNe hMktS hVpS (splTokAcc_ne_perc hInv hVpTok hMktOwnP).symm hMktCap hVpCap)
      (hDisjDataOfNe hMktS hDtS (splTokAcc_ne_perc hInv hDtTok hMktOwnP).symm hMktCap hDtCap)
      (slot_disj_key_data hInv hTkS hDexS hDexCap) (slot_disj_key_data hInv hTkS hMktS hMktCap)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact hDone fun x hx =>
      hFrame x (hXLo x hx)
        (hNotRSub mkt hMktS (hMagNeR mkt MAGIC_MARKET hMktMag (by decide)) MktOff.size MktOff.rewardAccrued 8 hMktCap (by decide) x hx)
        (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalRewards 8 hDexCap (by decide) x hx)
        (hNotRSub dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
        (hNotRSub vaultPda hVpS (hSplNeR vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
        (hNotRSub destTok hDtS (hSplNeR destTok hDtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hDtCap (by decide) x hx)
  simp only [c21, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 22: SetPortfolioMatcher
  by_cases c22 : (w.svm.readU8 (ix.ptr + 0) == IxOp.setPortfolioMatcher) = true
  · simp only [c22, ↓reduceIte] at k2
    obtain ⟨n0, pfl, _owner, _ix0, _progId0, hP0', _, _, _, _, hPflLen, hPflMag, _, hBody⟩ :=
      compiled_op22_setPortfolioMatcher_spec k2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hPflS := hInTxSlot pfl ⟨0, by omega, .zero⟩
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl ⟨0, by omega, .zero⟩; rw [hPflLen] at this; exact this
    have hFrame := (hBody (hValidOf hPflS hPflCap)).2.2
    exact hDone fun x hx =>
      hFrame x (hNotRSub pfl hPflS (hMagNeR pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size PflOff.matcherCtx 32 hPflCap (by decide) x hx)
  simp only [c22, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 23: TradeWithMatcher
  by_cases c23 : (w.svm.readU8 (ix.ptr + 0) == IxOp.tradeWithMatcher) = true
  · simp only [c23, ↓reduceIte] at k2
    obtain ⟨n0, k, dex, takerPfl, _takerOwner, lpPfl, matcherProg, matcherCtx, _ix0, _progId0, mkts,
      hP0', hN1, hN2, hN3, hN4, hN5, _hk1, _hk8, hnk, _hMLen, _, hTNeL,
      hDexOwn, hDexLen, hDexMag, hTpOwn, hTLen, hTMag, hLpOwn, hLLen, hLMag,
      _, _, _, _, hProgNe, hMcOwn, hMktReach, hMktValid, hBody23⟩ :=
      compiled_op23_tradeWithMatcher_spec_ext hTx.matcherCpiLaw hTx.stackFrameOk.1 hTx.stackFrameOk.2 k2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have r1 : CursorReachableN dex w.svm 1 takerPfl := .next .zero hN1
    have r2 : CursorReachableN dex w.svm 2 _takerOwner := .next r1 hN2
    have r3 : CursorReachableN dex w.svm 3 lpPfl := .next r2 hN3
    have r4 : CursorReachableN dex w.svm 4 matcherProg := .next r3 hN4
    have r5 : CursorReachableN dex w.svm 5 matcherCtx := .next r4 hN5
    have hDexS := hInTxSlot dex ⟨0, by omega, .zero⟩; have hTpS := hInTxSlot takerPfl ⟨1, by omega, r1⟩
    have hLpS := hInTxSlot lpPfl ⟨3, by omega, r3⟩; have hMpS := hInTxSlot matcherProg ⟨4, by omega, r4⟩
    have hMcS := hInTxSlot matcherCtx ⟨5, by omega, r5⟩
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex ⟨0, by omega, .zero⟩; rw [hDexLen] at this; exact this
    have hTpCap : PflOff.size.toNat ≤ (w.slotCap takerPfl).toNat := by have := hInTxLenLe takerPfl ⟨1, by omega, r1⟩; rw [hTLen] at this; exact this
    have hLpCap : PflOff.size.toNat ≤ (w.slotCap lpPfl).toNat := by have := hInTxLenLe lpPfl ⟨3, by omega, r3⟩; rw [hLLen] at this; exact this
    have hMcCap : (w.svm.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat ≤ (w.slotCap matcherCtx).toNat :=
      hInTxLenLe matcherCtx ⟨5, by omega, r5⟩
    have hReachFromMc : ∀ d a, d < k.toNat + 1 → CursorReachableN matcherCtx w.svm d a → AccInTx n0 dex w.svm a := by
      intro d a hd hr
      have hComb : ∀ d' a', CursorReachableN matcherCtx w.svm d' a' → CursorReachableN dex w.svm (5 + d') a' := by
        intro d' a' hr'
        induction hr' with
        | zero => exact r5
        | next _ hstep ih => exact .next ih hstep
      exact ⟨5 + d, by omega, hComb d a hr⟩
    have hMktR := hMktReach (fun d a hd hr => by
        have hS := hInTxSlot a (hReachFromMc d a hd hr); have hB := hInv.acctSlotValid a hS
        exact ⟨hB.1, by have := hB.2; omega⟩)
      (hValidOf hDexS hDexCap) hBufValid.1 hBufValid.2.1
    have hMktSlotCap : ∀ m0 ∈ mkts, w.isAcctSlot m0 ∧ MktOff.size.toNat ≤ (w.slotCap m0).toNat := fun m0 hm0 => by
      obtain ⟨d, hd, hrm, hmLen⟩ := hMktR m0 hm0
      have hIn := hReachFromMc (d + 1) m0 (by omega) hrm
      exact ⟨hInTxSlot m0 hIn, by have := hInTxLenLe m0 hIn; rw [hmLen] at this; exact this⟩
    have ⟨hMktMeta, _⟩ := hMktValid (hValidOf hDexS hDexCap) hBufValid.1 hBufValid.2.1
      (fun m0 hm0 => hValidOf (hMktSlotCap m0 hm0).1 (hMktSlotCap m0 hm0).2)
    have hMcNePerc : ∀ (a : AccountView), UserSecurity.readPubkey w.svm (AccountView.ownerPtr a) = w.percProg → matcherCtx ≠ a := by
      intro a ha hEq; subst hEq; rw [hMcOwn, ← hProgEq] at ha; exact hProgNe ha
    have hMpK := validAccBuf_keyPtr (hInv.acctSlotValid matcherProg hMpS)
    have hMpB := hInv.acctSlotValid matcherProg hMpS
    have hRel := hBody23 _ rfl (hValidOf hDexS hDexCap) (hValidOf hMcS hMcCap)
      (by have := hMpB.1; omega) (by have := hMpB.2; omega) hBufValid.1 hBufValid.2.1
      (fun m0 hm0 => hValidOf (hMktSlotCap m0 hm0).1 (hMktSlotCap m0 hm0).2)
      (fun m0 hm0 => by
        have ⟨hMS, hMC⟩ := hMktSlotCap m0 hm0
        have ⟨_, _, hMM, _⟩ := hMktMeta m0 hm0
        exact validLayout2_of_slots hInv hDexS hDexCap hMS hMC hTpS hTpCap hLpS hLpCap
          (fun hEq => by rw [hEq, hMM] at hDexMag; exact absurd hDexMag (by decide))
          (fun hEq => by rw [hEq, hTMag] at hDexMag; exact absurd hDexMag (by decide))
          (fun hEq => by rw [hEq, hLMag] at hDexMag; exact absurd hDexMag (by decide))
          (fun hEq => by rw [hEq, hTMag] at hMM; exact absurd hMM (by decide))
          (fun hEq => by rw [hEq, hLMag] at hMM; exact absurd hMM (by decide))
          (fun hEq => hTNeL (by rw [hEq])))
      (fun x hx y hy hxy => hDisjDataOfNe (hMktSlotCap x hx).1 (hMktSlotCap y hy).1 hxy (hMktSlotCap x hx).2 (hMktSlotCap y hy).2)
      (hDisjDataOfNe hMcS hDexS (hMcNePerc dex (by rw [← hProgEq]; exact hDexOwn)) hMcCap hDexCap)
      (hDisjDataOfNe hMcS hTpS (hMcNePerc takerPfl (by rw [← hProgEq]; exact hTpOwn)) hMcCap hTpCap)
      (hDisjDataOfNe hMcS hLpS (hMcNePerc lpPfl (by rw [← hProgEq]; exact hLpOwn)) hMcCap hLpCap)
      (fun m0 hm0 => by
        have ⟨hMS, hMC⟩ := hMktSlotCap m0 hm0
        have ⟨hMO, _, _, _⟩ := hMktMeta m0 hm0
        exact hDisjDataOfNe hMcS hMS (hMcNePerc m0 (by rw [← hProgEq]; exact hMO)) hMcCap hMC)
      (fun m0 hm0 => by
        have ⟨hMS, _⟩ := hMktSlotCap m0 hm0
        have ⟨hMO, hML, hMM, _⟩ := hMktMeta m0 hm0
        exact hInv.allMktRewBpsLe m0 hMS (by rw [← hProgEq]; exact hMO) hML hMM)
    have hFrame23 := hRel.2.1
    exact hDone fun x hx =>
      hFrame23 x (hXLo x hx)
        (hNotR dex hDexS (hMagNeR dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
        (hNotR takerPfl hTpS (hMagNeR takerPfl MAGIC_PORTFOLIO hTMag (by decide)) PflOff.size hTpCap x hx)
        (hNotR lpPfl hLpS (hMagNeR lpPfl MAGIC_PORTFOLIO hLMag (by decide)) PflOff.size hLpCap x hx)
        (fun m0 hm0 => hNotR m0 (hMktSlotCap m0 hm0).1 (hMagNeR m0 MAGIC_MARKET (hMktMeta m0 hm0).2.2.1 (by decide)) MktOff.size (hMktSlotCap m0 hm0).2 x hx)
        (hNotR matcherCtx hMcS (hMcNePerc r hROwn) (w.svm.readU64 (matcherCtx + ABI.accDataLenOffset)) hMcCap x hx)
  simp only [c23, Bool.false_eq_true, ↓reduceIte] at k2
  unfold SolanaM.fail at k2; cases k2

/-! ===========================================================================
    SECTION 3: MULTI-TX TRACE LIFTING & END-TO-END PRIZES 1 & 2 REDEMPTION BOUND
    =========================================================================== -/

private theorem insReceipt_otherProg_preserved {prog : UserSecurity.Pubkey} {w w' : World}
    {r : AccountView} {u mKey : UserSecurity.Pubkey}
    (hInv : WorldInv w) (hRec : InsReceiptOwnedBy w r u mKey)
    (hExt : OtherProgTxValid prog w w') :
    InsReceiptOwnedBy w' r u mKey ∧ worldInsReceiptShares w' r = worldInsReceiptShares w r := by
  obtain ⟨hRSlot, hRCap, hROwn, hRLen, hRMag, hROwner, hRMkt⟩ := hRec
  have hRBuf : ValidAccBuf r InsOff.size := validAccBuf_le_cap (hInv.acctSlotValid r hRSlot) hRCap
  have hRD := validAccBuf_dataPtr hRBuf
  have hUnch := (hExt.percOwnedUnch r hRSlot).1 hROwn
  have hTop := hExt.sameTopology
  have hDataEq : ∀ x, UserSecurity.inSpan (AccountView.dataPtr r) InsOff.size x → w'.svm.mem x = w.svm.mem x :=
    fun x hx => hUnch.2.2.2 x (by unfold UserSecurity.inSpan at hx ⊢; omega)
  refine ⟨⟨by rw [hTop.2.2.2.2.2.2.2.2.2.1]; exact hRSlot,
           by rw [hTop.2.2.2.2.2.2.2.2.2.2]; exact hRCap,
           by rw [hTop.1]; exact hUnch.2.1,
           hUnch.2.2.1.trans hRLen,
           by have hR := readU32_eq_of_memEqRange w'.svm w.svm rfl rfl (base := AccountView.dataPtr r) (sz := InsOff.size) (off := 0) hDataEq hRD.2.2 (by decide)
              rw [UInt64.add_zero] at hR; exact hR.trans hRMag,
           by have hP := userReadPubkey_eq_of_memEqRange (s1 := w'.svm) (s2 := w.svm) (base := AccountView.dataPtr r) (sz := InsOff.size) (off := InsOff.owner) hDataEq hRD.2.2 (by decide)
              exact hP.trans hROwner,
           by have hP := userReadPubkey_eq_of_memEqRange (s1 := w'.svm) (s2 := w.svm) (base := AccountView.dataPtr r) (sz := InsOff.size) (off := InsOff.market) hDataEq hRD.2.2 (by decide)
              exact hP.trans hRMkt⟩,
          by unfold worldInsReceiptShares
             have hR := readU64_eq_of_memEqRange w'.svm w.svm rfl rfl (base := AccountView.dataPtr r) (sz := InsOff.size) (off := InsOff.shares) hDataEq hRD.2.2 (by decide)
             rw [hR]⟩

/-- **MULTI-TX NON-SIGNING TRACE `InsReceipt` PROTECTION (`insReceipt_nonsigner_trace_preserved`)**:
    Across ANY finite multi-tx `T3.NonSigningTrace u w₀ wₙ` (all 24 `Program.dispatch` opcodes,
    external programs, donations, oracle feeds, and slot jumps), user `u`'s `MAGIC_INSURANCE`
    receipt `r` stays active (`MAGIC_INSURANCE`), owned by `u`, bound to `mKey`, with
    **EXACT share count preserved** (`worldInsReceiptShares wₙ r = worldInsReceiptShares w₀ r`)! -/
theorem insReceipt_nonsigner_trace_preserved {u mKey : UserSecurity.Pubkey} {r : AccountView}
    {w₀ wₙ : World}
    (hInv₀  : WorldInv w₀)
    (hRec₀  : InsReceiptOwnedBy w₀ r u mKey)
    (hTrace : T3.NonSigningTrace u w₀ wₙ) :
    InsReceiptOwnedBy wₙ r u mKey ∧ worldInsReceiptShares wₙ r = worldInsReceiptShares w₀ r := by
  induction hTrace with
  | refl _ => exact ⟨hRec₀, rfl⟩
  | @step w₁ w₂ w₃ hStep hRest ih =>
      have hInv₂ : WorldInv w₂ := T1.worldStep_preserves_Inv hInv₀ hStep.toWorldStep
      have ⟨hRec₂, hSh₁₂⟩ : InsReceiptOwnedBy w₂ r u mKey ∧ worldInsReceiptShares w₂ r = worldInsReceiptShares w₁ r := by
        cases hStep with
        | percTx signers input hNoSig hTx => exact insReceipt_nonsigner_percTx_step hInv₀ hRec₀ hNoSig hTx
        | otherProgTx _ _ hExt => exact insReceipt_otherProg_preserved hInv₀ hRec₀ hExt
        | tick newSlot _ => exact ⟨hRec₀, rfl⟩
        | oracleFeed _ hExt => exact insReceipt_otherProg_preserved hInv₀ hRec₀ hExt
      have ⟨hRecₙ, hSh₂ₙ⟩ := ih hInv₂ hRec₂
      exact ⟨hRecₙ, hSh₂ₙ.trans hSh₁₂⟩

/-- Single combined multi-tx trace where user `u` never signs AND market `mBase` retains positive
    total insurance shares along every step (guaranteed whenever `u`'s receipt holds `> 0` shares). -/
inductive NonSigningPosSharesTrace (u : UserSecurity.Pubkey) (mBase : Ptr) : World → World → Prop where
  | refl (w : World) (hPos : 0 < worldMktTotalInsShares w mBase) : NonSigningPosSharesTrace u mBase w w
  | step {w₁ w₂ w₃ : World}
      (hPos₁ : 0 < worldMktTotalInsShares w₁ mBase)
      (hStep : T3.NonSigningStep u w₁ w₂)
      (hRest : NonSigningPosSharesTrace u mBase w₂ w₃) :
      NonSigningPosSharesTrace u mBase w₁ w₃

theorem NonSigningPosSharesTrace.toNonSigningTrace {u : UserSecurity.Pubkey} {mBase : Ptr} {w₀ wₙ : World}
    (h : NonSigningPosSharesTrace u mBase w₀ wₙ) : T3.NonSigningTrace u w₀ wₙ := by
  induction h with
  | refl w _ => exact .refl w
  | step _ hStep _ ih => exact .step hStep ih

theorem NonSigningPosSharesTrace.toPosSharesTrace {u : UserSecurity.Pubkey} {mBase : Ptr} {w₀ wₙ : World}
    (h : NonSigningPosSharesTrace u mBase w₀ wₙ) : PosSharesTrace mBase w₀ wₙ := by
  induction h with
  | refl w hPos => exact .refl w hPos
  | step hPos hStep _ ih => exact .step hPos hStep.toWorldStep ih

/-- **END-TO-END PRIZES 1 & 2 RECEIPT REDEMPTION MONOTONICITY (`prizes_1_2_receipt_redemption_trace_monotone`)**:
    Closes Re-check 4 Item (a) completely!
    For ANY non-signing LP `u` holding an active `MAGIC_INSURANCE` receipt `r` for market `m ∈ w₀.markets`
    with `worldMktMaxFrontBps w₀ m.base = 0` and `0 < worldMktInsurance w₀ m.base`, across ANY finite
    multi-tx `NonSigningPosSharesTrace u m.base w₀ wₙ` (ALL 24 compiled opcodes of `Program.dispatch`,
    external programs, donations, oracle feeds, and slot jumps):
      1. Market `m ∈ wₙ.markets` stays open with `maxFrontBps = 0`, `0 < Iₙ`, `0 < Sₙ`,
      2. Receipt `r` stays active (`MAGIC_INSURANCE`), owned by `u`, bound to `m`,
      3. Receipt share count is **EXACTLY preserved**: `worldInsReceiptShares wₙ r = worldInsReceiptShares w₀ r`,
      4. **The receipt's actual on-chain redemption value is strictly non-decreasing**:
         `(worldInsReceiptShares w₀ r * worldMktInsurance w₀ m.base) / worldMktTotalInsShares w₀ m.base ≤
          (worldInsReceiptShares wₙ r * worldMktInsurance wₙ m.base) / worldMktTotalInsShares wₙ m.base`! -/
theorem prizes_1_2_receipt_redemption_trace_monotone
    {u : UserSecurity.Pubkey} {r : AccountView} {m : MarketRec} {w₀ wₙ : World}
    (hInv₀  : WorldInv w₀)
    (hm₀    : m ∈ w₀.markets)
    (hMfb₀  : worldMktMaxFrontBps w₀ m.base = 0)
    (hIPos₀ : 0 < worldMktInsurance w₀ m.base)
    (hRec₀  : InsReceiptOwnedBy w₀ r u (UserSecurity.readPubkey w₀.svm (AccountView.keyPtr m.base)))
    (hTr    : NonSigningPosSharesTrace u m.base w₀ wₙ) :
    m ∈ wₙ.markets ∧
    worldMktMaxFrontBps wₙ m.base = 0 ∧
    0 < worldMktInsurance wₙ m.base ∧
    0 < worldMktTotalInsShares wₙ m.base ∧
    InsReceiptOwnedBy wₙ r u (UserSecurity.readPubkey w₀.svm (AccountView.keyPtr m.base)) ∧
    worldInsReceiptShares wₙ r = worldInsReceiptShares w₀ r ∧
    (worldInsReceiptShares w₀ r * worldMktInsurance w₀ m.base) / worldMktTotalInsShares w₀ m.base ≤
      (worldInsReceiptShares wₙ r * worldMktInsurance wₙ m.base) / worldMktTotalInsShares wₙ m.base := by
  have ⟨hmₙ, hMfbₙ, hIPosₙ, hSPosₙ, _, hRed⟩ :=
    ins_pot_trace_monotone hInv₀ hm₀ hMfb₀ hIPos₀ hTr.toPosSharesTrace
  have ⟨hRecₙ, hShEq⟩ :=
    insReceipt_nonsigner_trace_preserved hInv₀ hRec₀ hTr.toNonSigningTrace
  refine ⟨hmₙ, hMfbₙ, hIPosₙ, hSPosₙ, hRecₙ, hShEq, ?_⟩
  rw [hShEq]
  exact hRed (worldInsReceiptShares w₀ r)

end Percolator.Verify.T4InsReceipt
