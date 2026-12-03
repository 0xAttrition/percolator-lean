/-
  Percolator.Verify.ChainDispatch
  **Derived `defaultCpiHandler` Specs for `LeanSVM.CPI` Helpers + `serializeTx` Layout Bridge**:

  Provides the exact bridge from `LeanSVM.Verify`'s persistent Account-Database serialization
  (`serializeTx`, `commitTx`, `defaultCpiHandler`) to `Percolator.Program.dispatch`:
    1. `serializeTx` slot/disjointness/cursor mapping (`serializeTx_parseIxOnly`,
       `serializeTx_accPtr_valid`, `serializeTx_nonDup_disjoint`, `commitTx_acct_unchanged_of_memEq`).
    2. Derived `defaultCpiHandler` specs for ALL 6 `LeanSVM.CPI` helpers used by `Program.dispatch`:
       - `defaultCpi_systemTransfer_ok`
       - `defaultCpi_systemAllocateSigned_ok`
       - `defaultCpi_systemAssignSigned_ok`
       - `defaultCpi_tokenInitializeAccount3_ok`
       - `defaultCpi_tokenTransferChecked_ok` (both general native/non-native frame & tight non-native frame)
       - `defaultCpi_tokenTransferCheckedSigned_ok` (plus bounded fixed-target PDA seed uniqueness
         `readPubkey s keySeed = df.dexKey` derived from `PercolatorTCB.vaultPdaBoundedUnique` +
         `offCurve_not_in_signers`!).
    3. `safeSplCpiHandler` + `CpiIndep` handler-swap toolkit allowing `Op 12 (Liquidate)` (when
       `dex.key = df.dexKey`) and other vault-scoped CPI ops to reuse `DispatchOps*` with ZERO
       assumed CPI laws!

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainCpi
import Percolator.Verify.T4InsReceiptTrace

namespace Percolator.Verify.ChainDispatch

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.ChainCpi

private theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {b : β} (h : (m >>= f) s = .ok b s') :
    ∃ a sm, m s = .ok a sm ∧ f a sm = .ok b s' :=
  (bind_ok_iff m f b s s').mp h

private theorem require_ok_elim {c : Bool} {e : UInt64} {s s' : SvmState}
    (h : SolanaM.require c e s = .ok () s') : c = true ∧ s' = s :=
  (require_ok_iff c e () s s').mp h

/-! ===========================================================================
    SECTION 1: `serializeTx` CURSOR, SLOT VALIDITY, & `commitTx` FRAME BRIDGE
    =========================================================================== -/

/-- Under `ValidSerializedInput`, `Input.parseIxOnly` succeeds with exact `(n, acc0, ixSlice, progId)`. -/
theorem ValidSerializedInput.parseIxOnly_valid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) :
    Input.parseIxOnly input s =
      .ok (UInt64.ofNat accs.length,
           accPtr input accs 0,
           { ptr := afterAccsPtr input accs + 8, len := ixLen },
           afterAccsPtr input accs + 8 + ixLen) s := by
  unfold Input.parseIxOnly Input.numAccounts
  simp only [bind_ok_iff, rawLoadU64_ok_iff, pure_ok_iff]
  have h0 : accPtr input accs 0 = Input.firstAccount input := by
    unfold accPtr Input.firstAccount
    have : accOffsetNat accs 0 = 0 := by cases accs <;> rfl
    rw [this]; exact u64_add_0 _
  refine ⟨UInt64.ofNat accs.length, s, ⟨hv.numAccsEq.symm, rfl⟩,
    afterAccsPtr input accs, s, by rw [← h0]; simpa using hv.skipAccounts_valid 0 (Nat.zero_le _),
    ixLen, s, ⟨hv.ixLenEq.symm, rfl⟩, ?_, rfl⟩
  rw [h0]

private theorem accOffsetNat_len_eq (specs : List SerializedAccSpec) :
    accOffsetNat specs specs.length = totalAccsBytes specs := by
  induction specs with
  | nil => rfl
  | cons a rest ih =>
    change a.stride.toNat + accOffsetNat rest rest.length = a.stride.toNat + totalAccsBytes rest
    rw [ih]

private theorem afterAccsPtr_toNat (specs : List SerializedAccSpec)
    (hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 < 2 ^ 64) :
    (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs := by
  unfold afterAccsPtr accPtr
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ha8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
  rw [accOffsetNat_len_eq, u64_add_ofNat_toNat_noWrap (by rw [ha8]; omega), ha8]

private theorem u64Byte_lo_eq (v : UInt64) (i : Nat) (hi : i < 4) :
    u64Byte v i = (v.toUInt32 >>> UInt32.ofNat (8 * i)).toUInt8 := by
  unfold u64Byte
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl <;>
    (apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj;
     simp [hj, show 8 + j < 32 by omega, show 16 + j < 32 by omega, show 24 + j < 32 by omega,
           show 8 + j < 64 by omega, show 16 + j < 64 by omega, show 24 + j < 64 by omega])

private theorem u64Byte_hi_eq (v : UInt64) (i : Nat) (hi : i < 4) :
    u64Byte v (4 + i) = ((v >>> 32).toUInt32 >>> UInt32.ofNat (8 * i)).toUInt8 := by
  unfold u64Byte
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl <;>
    (apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj;
     simp [hj, show 8 + j < 32 by omega, show 16 + j < 32 by omega, show 24 + j < 32 by omega,
           show 32 + j < 64 by omega, show 32 + (8 + j) = 40 + j by omega,
           show 32 + (16 + j) = 48 + j by omega, show 32 + (24 + j) = 56 + j by omega])

private theorem u32_from_shift_bytes (v : UInt32) :
    (v.toUInt8.toUInt32 ||| (v >>> 8).toUInt8.toUInt32 <<< 8 |||
     (v >>> 16).toUInt8.toUInt32 <<< 16 ||| (v >>> 24).toUInt8.toUInt32 <<< 24) = v := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have h4 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases h4 with hc | hc | hc | hc
  · simp [hc, hi, show i < 16 by omega, show i < 24 by omega]
  · simp [show ¬ (i < 8) by omega, show i < 16 by omega, show i < 24 by omega,
          show i - 8 < 8 by omega, hi, show 8 + (i - 8) = i by omega]
  · simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show i < 24 by omega,
          show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega, hi, show 16 + (i - 16) = i by omega]
  · simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega,
          show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
          show i - 24 < 8 by omega, hi, show 24 + (i - 24) = i by omega]

private theorem u64_reconstruct_from_bytes (w : UInt64) :
    (((u64Byte w 0).toUInt32 ||| (u64Byte w 1).toUInt32 <<< 8 |||
      (u64Byte w 2).toUInt32 <<< 16 ||| (u64Byte w 3).toUInt32 <<< 24).toUInt64 |||
     ((u64Byte w 4).toUInt32 ||| (u64Byte w 5).toUInt32 <<< 8 |||
      (u64Byte w 6).toUInt32 <<< 16 ||| (u64Byte w 7).toUInt32 <<< 24).toUInt64 <<< 32) = w := by
  have hLo : ((u64Byte w 0).toUInt32 ||| (u64Byte w 1).toUInt32 <<< 8 |||
      (u64Byte w 2).toUInt32 <<< 16 ||| (u64Byte w 3).toUInt32 <<< 24) = w.toUInt32 := by
    rw [show u64Byte w 0 = w.toUInt32.toUInt8 by simpa using u64Byte_lo_eq w 0 (by decide),
        u64Byte_lo_eq w 1 (by decide), u64Byte_lo_eq w 2 (by decide), u64Byte_lo_eq w 3 (by decide)]
    exact u32_from_shift_bytes w.toUInt32
  have hHi : ((u64Byte w 4).toUInt32 ||| (u64Byte w 5).toUInt32 <<< 8 |||
      (u64Byte w 6).toUInt32 <<< 16 ||| (u64Byte w 7).toUInt32 <<< 24) = (w >>> 32).toUInt32 := by
    rw [show u64Byte w 4 = (w >>> 32).toUInt32.toUInt8 by simpa using u64Byte_hi_eq w 0 (by decide),
        show u64Byte w 5 = ((w >>> 32).toUInt32 >>> 8).toUInt8 from u64Byte_hi_eq w 1 (by decide),
        show u64Byte w 6 = ((w >>> 32).toUInt32 >>> 16).toUInt8 from u64Byte_hi_eq w 2 (by decide),
        show u64Byte w 7 = ((w >>> 32).toUInt32 >>> 24).toUInt8 from u64Byte_hi_eq w 3 (by decide)]
    exact u32_from_shift_bytes (w >>> 32).toUInt32
  rw [hLo, hHi]
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases hlt : k < 32
  · simp [hk, hlt]
  · simp [hk, hlt, show k - 32 < 32 by omega, show 32 + (k - 32) = k by omega]

/-- `progIdPtr` of `serializeTx` holds `progId`! -/
theorem serializeTx_progId_eq (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) :
    let specs := txAccSpecs c metas signers
    let sPre := serializeTx c metas signers ix progId
    LeanSVM.Verify.readPubkey sPre (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = progId := by
  have hNoWrap := hB.2.2
  have hAfter := afterAccsPtr_toNat (txAccSpecs c metas signers) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIx8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  have hProgPtr : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [hIx8]; omega), hIx8]
  let p := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size
  have hpVal : p.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size := hProgPtr
  have hByte : ∀ k : Nat, k < 32 →
      (serializeTx c metas signers ix progId).mem (p + UInt64.ofNat k) = pubkeyByte progId k := by
    intro k hk
    have hpk : (p + UInt64.ofNat k).toNat = p.toNat + k :=
      u64_add_ofNat_toNat_noWrap (by omega)
    unfold serializeTx serializeMem
    dsimp only
    have hGe : ¬ ((p + UInt64.ofNat k).toNat < ACC_MEM_LO.toNat) := by omega
    have hr : (p + UInt64.ofNat k).toNat - ACC_MEM_LO.toNat =
        8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k := by omega
    simp only [hGe, ↓reduceIte, hr,
      show ¬ (8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k < 8) by omega,
      show ¬ (8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k <
        8 + totalAccsBytes (txAccSpecs c metas signers)) by omega,
      show ¬ (8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k <
        8 + totalAccsBytes (txAccSpecs c metas signers) + 8) by omega,
      show ¬ (8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k <
        8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size) by omega,
      show 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k <
        8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 by omega,
      show 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k -
        (8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size) = k by omega]
  have hWord : ∀ (off : Nat) (w : UInt64), off + 8 ≤ 32 →
      (∀ i < 8, pubkeyByte progId (off + i) = u64Byte w i) →
      (serializeTx c metas signers ix progId).readU64 (p + UInt64.ofNat off) = w := by
    intro off w hoff hw
    have ha : ∀ i : Nat, i < 8 → p + UInt64.ofNat off + UInt64.ofNat i = p + UInt64.ofNat (off + i) := by
      intro i hi; rw [u64_add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : off + i < 2 ^ 64)]
    unfold SvmState.readU64 SvmState.readU32
    rw [show p + UInt64.ofNat off + 4 + 1 = p + UInt64.ofNat off + UInt64.ofNat 5 by rw [u64_add_assoc]; rfl,
        show p + UInt64.ofNat off + 4 + 2 = p + UInt64.ofNat off + UInt64.ofNat 6 by rw [u64_add_assoc]; rfl,
        show p + UInt64.ofNat off + 4 + 3 = p + UInt64.ofNat off + UInt64.ofNat 7 by rw [u64_add_assoc]; rfl,
        show p + UInt64.ofNat off + 1 = p + UInt64.ofNat off + UInt64.ofNat 1 from rfl,
        show p + UInt64.ofNat off + 2 = p + UInt64.ofNat off + UInt64.ofNat 2 from rfl,
        show p + UInt64.ofNat off + 3 = p + UInt64.ofNat off + UInt64.ofNat 3 from rfl,
        show p + UInt64.ofNat off + 4 = p + UInt64.ofNat off + UInt64.ofNat 4 from rfl,
        ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide),
        ha 5 (by decide), ha 6 (by decide), ha 7 (by decide),
        hByte off (by omega), hByte (off + 1) (by omega), hByte (off + 2) (by omega), hByte (off + 3) (by omega),
        hByte (off + 4) (by omega), hByte (off + 5) (by omega), hByte (off + 6) (by omega), hByte (off + 7) (by omega),
        show pubkeyByte progId off = u64Byte w 0 from hw 0 (by decide),
        hw 1 (by decide), hw 2 (by decide), hw 3 (by decide),
        hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide)]
    exact u64_reconstruct_from_bytes w
  change LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) p = progId
  unfold LeanSVM.Verify.readPubkey
  rcases progId with ⟨w0, w1, w2, w3⟩
  have h0 := hWord 0 w0 (by decide) (fun i hi => by unfold pubkeyByte; simp [hi])
  have h1 := hWord 8 w1 (by decide) (fun i hi => by unfold pubkeyByte; simp [show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega])
  have h2 := hWord 16 w2 (by decide) (fun i hi => by unfold pubkeyByte; simp [show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega])
  have h3 := hWord 24 w3 (by decide) (fun i hi => by unfold pubkeyByte; simp [show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega])
  rw [show p + UInt64.ofNat 0 = p from u64_add_0 p] at h0
  rw [show p + 8 = p + UInt64.ofNat 8 from rfl,
      show p + 16 = p + UInt64.ofNat 16 from rfl,
      show p + 24 = p + UInt64.ofNat 24 from rfl,
      h0, h1, h2, h3]

/-- For any non-duplicate slot `j < metas.length` in `serializeTx`, `ValidAccBuf` holds AND
    `accPtr j` is disjoint from `progIdPtr`! -/
theorem serializeTx_slot_valid_and_disj_progId
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let specs := txAccSpecs c metas signers
    let p := accPtr ACC_MEM_LO specs j
    let dlen := (specs[j]'(by rw [txAccSpecs_length]; exact hj)).dataLen
    let progPtr := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size
    ACC_MEM_LO.toNat ≤ p.toNat ∧
    p.toNat + 88 + dlen.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
    spansDisjoint progPtr 32 p (88 + dlen) ∧
    UserSecurity.ValidAccBuf p dlen := by
  dsimp only
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hp := hv.accPtr_toNat (Nat.le_of_lt hj')
  have hslot := hv.slotsValid j hj'
  unfold ValidAccSlot at hslot
  simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hslot
  have hStr : ((txAccSpecs c metas signers)[j]'hj').stride =
      (((txAccSpecs c metas signers)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hnd]
  have hBnd := accStride_bounds ((txAccSpecs c metas signers)[j]'hj').dataLen hslot.2.2.2.2.2.2.2.2
  rw [← hStr] at hBnd
  have hTot := accOffsetNat_add_stride_le_total hj'
  have hno := hB.2.2
  have hAfter := afterAccsPtr_toNat (txAccSpecs c metas signers) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIx8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  have hProg : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [hIx8]; omega), hIx8]
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hAdd88 : (88 + ((txAccSpecs c metas signers)[j]'hj').dataLen).toNat =
      88 + ((txAccSpecs c metas signers)[j]'hj').dataLen.toNat := by
    rw [u64_add_toNat_noWrap (by omega), h88]
  have hLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat := by omega
  have hNoWrapP : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 +
      ((txAccSpecs c metas signers)[j]'hj').dataLen.toNat + 10240 < 2 ^ 64 := by omega
  refine ⟨hLo, by rw [h10k]; exact hNoWrapP, ?_, ⟨hLo, by omega⟩⟩
  unfold spansDisjoint
  right; rw [hAdd88, hProg, hp]; omega

/-- If two non-duplicate slots `i, j` in `serializeTx` have `i ≠ j`, their full `[p, p + 88 + dataLen)`
    spans are `spansDisjoint`, AND their keys are strictly distinct! -/
theorem serializeTx_nonDup_pair_disjoint
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let specs := txAccSpecs c metas signers
    let pi := accPtr ACC_MEM_LO specs i
    let pj := accPtr ACC_MEM_LO specs j
    let di := (specs[i]'(by rw [txAccSpecs_length]; exact hi)).dataLen
    let dj := (specs[j]'(by rw [txAccSpecs_length]; exact hj)).dataLen
    (metas[i]'hi).key ≠ (metas[j]'hj).key ∧
    spansDisjoint pi (88 + di) pj (88 + dj) ∧
    spansDisjoint (AccountView.dataPtr pi) di (AccountView.dataPtr pj) dj := by
  dsimp only
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hi' : i < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hi
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hDisj := hv.slots_disjoint hi' hj' hne
  have hsi := hv.slotsValid i hi'
  have hsj := hv.slotsValid j hj'
  unfold ValidAccSlot at hsi hsj
  simp only [hndi, hndj, Bool.false_eq_true, ↓reduceIte] at hsi hsj
  have hbi := accStride_bounds ((txAccSpecs c metas signers)[i]'hi').dataLen hsi.2.2.2.2.2.2.2.2
  have hbj := accStride_bounds ((txAccSpecs c metas signers)[j]'hj').dataLen hsj.2.2.2.2.2.2.2.2
  have hStrI : ((txAccSpecs c metas signers)[i]'hi').stride =
      (((txAccSpecs c metas signers)[i]'hi').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hndi]
  have hStrJ : ((txAccSpecs c metas signers)[j]'hj').stride =
      (((txAccSpecs c metas signers)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hndj]
  rw [← hStrI] at hbi; rw [← hStrJ] at hbj
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hpi := hv.accPtr_toNat (Nat.le_of_lt hi')
  have hpj := hv.accPtr_toNat (Nat.le_of_lt hj')
  have hTotI := accOffsetNat_add_stride_le_total hi'
  have hTotJ := accOffsetNat_add_stride_le_total hj'
  have hno := hB.2.2
  have hAddI : (88 + ((txAccSpecs c metas signers)[i]'hi').dataLen).toNat =
      88 + ((txAccSpecs c metas signers)[i]'hi').dataLen.toNat := by
    rw [u64_add_toNat_noWrap (by omega), h88]
  have hAddJ : (88 + ((txAccSpecs c metas signers)[j]'hj').dataLen).toNat =
      88 + ((txAccSpecs c metas signers)[j]'hj').dataLen.toNat := by
    rw [u64_add_toNat_noWrap (by omega), h88]
  have hdpi : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
  have hdpj : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
  refine ⟨txAccSpecs_nonDup_key_ne c metas signers hi hj hne hndi hndj, ?_, ?_⟩
  · unfold spansDisjoint at hDisj ⊢
    rw [hAddI, hAddJ]
    rcases hDisj with h1 | h2
    · left; omega
    · right; omega
  · unfold spansDisjoint at hDisj ⊢
    rw [hdpi, hdpj]
    rcases hDisj with h1 | h2
    · left; omega
    · right; omega

/-- If `sPost` agrees with `sPre = serializeTx c metas signers ix progId` on `[accPtr j + 40, +88 + dlen)`
    (owner, lamports, dataLen, data) whenever `k` is writable in `metas` at its unique non-dup slot `j`,
    then `commitTx c metas signers sPost` leaves `c.accts k` completely unchanged! -/
theorem commitTx_acct_eq_of_slot_unchanged
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (k : Pubkey) (oldAcct : ChainAcct)
    (hB : AgaveTxBounds c metas signers ix)
    (hOld : c.accts k = some oldAcct)
    (hUnch : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      ∀ x : UInt64,
        inSpanNat (p + 40) (48 + oldAcct.data.size) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.lamports = oldAcct.lamports ∧
      a'.data = oldAcct.data ∧ a'.executable = oldAcct.executable := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, hCommit⟩ := commitTx_writable_slot c metas signers sPost hWrt
    refine ⟨readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable, hCommit, ?_⟩
    have hMem := hUnch j hj hkj hnd
    let sPre := serializeTx c metas signers ix progId
    let specs := txAccSpecs c metas signers
    let p := accPtr ACC_MEM_LO specs j
    have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
    have hj' : j < specs.length := by rw [txAccSpecs_length]; exact hj
    have hp : p.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs j := hv.accPtr_toNat (Nat.le_of_lt hj')
    have hslot := hv.slotsValid j hj'
    unfold ValidAccSlot at hslot; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hslot
    have hFlds := txAccSpecs_nonDup_fields c metas signers hj hnd
    have hOrEmpty : c.acctOrEmpty k = oldAcct := by unfold Chain.acctOrEmpty; rw [hOld]
    have hOrEmptyJ : c.acctOrEmpty (metas[j]'hj).key = oldAcct := by rw [hkj]; exact hOrEmpty
    have hTot := accOffsetNat_add_stride_le_total hj'
    have hno := hB.2.2
    have hSizeLt64 : oldAcct.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
      have hm := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
      rwa [hOrEmptyJ] at hm
    have hStr : (specs[j]'hj').stride = ((specs[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      unfold SerializedAccSpec.stride; simp [specs, hnd]
    have hBnd := accStride_bounds (specs[j]'hj').dataLen hslot.2.2.2.2.2.2.2.2
    rw [← hStr] at hBnd
    have hDlenSpec : (specs[j]'hj').dataLen = UInt64.ofNat oldAcct.data.size := by
      have h1 := hFlds.2.2.2; rwa [hOrEmptyJ] at h1
    have hDlenNat : (specs[j]'hj').dataLen.toNat = oldAcct.data.size := by
      rw [hDlenSpec, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
    have hPNoWrap : p.toNat + 88 + oldAcct.data.size < 2 ^ 64 := by
      have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      rw [h10k] at hBnd
      have hTot' : accOffsetNat specs j + (specs[j]'hj').stride.toNat ≤ totalAccsBytes specs := hTot
      have hno' : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + ix.size + 32 < 2 ^ 64 := hno
      omega
    have hP40 : (p + 40).toNat = p.toNat + 40 := by
      rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
    have hP72 : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 := by
      rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
    have hP80 : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 := by
      rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
    have hP88 : (AccountView.dataPtr p).toNat = p.toNat + 88 := by
      unfold AccountView.dataPtr
      rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
    have hLamEq : sPost.readU64 (p + ABI.accLamportsOffset) = oldAcct.lamports := by
      have h1 : sPost.readU64 (p + ABI.accLamportsOffset) = sPre.readU64 (p + ABI.accLamportsOffset) :=
        readU64_eq_of_memEqRange (by rw [hP72]; omega) (fun x hx => by
          unfold inSpan at hx; rw [hP72] at hx; have h8 : (8 : UInt64).toNat = 8 := rfl
          exact hMem x ⟨by rw [hP40]; omega, by rw [hP40]; omega⟩)
      rw [h1, hslot.2.2.2.2.2.2.1, hFlds.2.2.1, hOrEmptyJ]
    have hOwnEq : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr p) = oldAcct.owner := by
      have hOwPtr : AccountView.ownerPtr p = p + 40 := rfl
      have h1 : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr p) =
          LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr p) :=
        readPubkey_eq_of_memEqRange (by rw [hOwPtr, hP40]; omega) (fun x hx => by
          unfold inSpan at hx; rw [hOwPtr, hP40] at hx; have h32 : (32 : UInt64).toNat = 32 := rfl
          exact hMem x ⟨by rw [hP40]; omega, by rw [hP40]; omega⟩)
      rw [h1, hslot.2.2.2.2.2.1, hFlds.2.1, hOrEmptyJ]
    have hDLenEq : sPost.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat oldAcct.data.size := by
      have h1 : sPost.readU64 (p + ABI.accDataLenOffset) = sPre.readU64 (p + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by rw [hP80]; omega) (fun x hx => by
          unfold inSpan at hx; rw [hP80] at hx; have h8 : (8 : UInt64).toNat = 8 := rfl
          exact hMem x ⟨by rw [hP40]; omega, by rw [hP40]; omega⟩)
      rw [h1, hslot.2.2.2.2.2.2.2.1, hDlenSpec]
    have hDataEq : readByteArray sPost (AccountView.dataPtr p) (sPost.readU64 (p + ABI.accDataLenOffset)).toNat =
        oldAcct.data := by
      have hN : (sPost.readU64 (p + ABI.accDataLenOffset)).toNat = oldAcct.data.size := by
        rw [hDLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
      rw [hN]
      apply ByteArray.ext
      apply Array.ext
      · change (readByteArray sPost (AccountView.dataPtr p) oldAcct.data.size).size = oldAcct.data.size
        exact readByteArray_size sPost (AccountView.dataPtr p) oldAcct.data.size
      · intro i hi1 hi2
        have hi : i < oldAcct.data.size := hi2
        have h1 := byteArrayRead_readByteArray sPost (AccountView.dataPtr p) oldAcct.data.size i hi
        have h2 := serializeTx_data_byte c metas signers ix progId hB.2.1 hB.2.2 hj hnd
          (show i < (c.acctOrEmpty (metas[j]'hj).key).data.size by rw [hOrEmptyJ]; exact hi)
        have hAddr : (AccountView.dataPtr p + UInt64.ofNat i).toNat = p.toNat + 88 + i := by
          rw [u64_add_ofNat_toNat_noWrap (by rw [hP88]; omega), hP88]
        have hm := hMem (AccountView.dataPtr p + UInt64.ofNat i) ⟨by rw [hP40]; omega, by rw [hP40]; omega⟩
        change (readByteArray sPost (AccountView.dataPtr p) oldAcct.data.size).data[i] = oldAcct.data.data[i]
        have hl : byteArrayRead (readByteArray sPost (AccountView.dataPtr p) oldAcct.data.size) i =
            (readByteArray sPost (AccountView.dataPtr p) oldAcct.data.size).data[i] := by
          unfold byteArrayRead
          have hsz : i < (readByteArray sPost (AccountView.dataPtr p) oldAcct.data.size).size := by
            rw [readByteArray_size]; exact hi
          simp [hsz]; rfl
        have hr : byteArrayRead oldAcct.data i = oldAcct.data.data[i] := by
          unfold byteArrayRead; simp [hi]; rfl
        have h2' : sPre.mem (AccountView.dataPtr p + UInt64.ofNat i) = byteArrayRead oldAcct.data i := by
          rw [hOrEmptyJ] at h2; exact h2
        rw [← hl, ← hr, h1, hm, h2']
    unfold readChainAcctFromSlot; dsimp only
    exact ⟨hOwnEq, hLamEq, hDataEq, by rw [hOrEmpty]⟩
  · have hF : metaIsWritable metas k = false := by cases hq : metaIsWritable metas k <;> simp [hq] at hWrt ⊢
    exact ⟨oldAcct, by rw [commitTx_readOnly_eq c metas signers sPost hF, hOld], rfl, rfl, rfl, rfl⟩

/-! ===========================================================================
    SECTION 2: DERIVED `defaultCpiHandler` SPECS FOR `LeanSVM.CPI` HELPERS
    =========================================================================== -/

private theorem decodeCpiInfos_1 (mem : UInt64 → UInt8) (p : UInt64) :
    decodeCpiInfos mem p 1 = [{
      infoPtr := p, keyPtr := memReadU64 mem p, lamportsPtr := memReadU64 mem (p + 8),
      dataLen := memReadU64 mem (p + 16), dataPtr := memReadU64 mem (p + 24),
      ownerPtr := memReadU64 mem (p + 32), isSigner := mem (p + 48) != 0,
      isWritable := mem (p + 49) != 0 }] := rfl

private theorem decodeCpiInfos_2 (mem : UInt64 → UInt8) (p : UInt64) :
    decodeCpiInfos mem p 2 =
      { infoPtr := p, keyPtr := memReadU64 mem p, lamportsPtr := memReadU64 mem (p + 8),
        dataLen := memReadU64 mem (p + 16), dataPtr := memReadU64 mem (p + 24),
        ownerPtr := memReadU64 mem (p + 32), isSigner := mem (p + 48) != 0,
        isWritable := mem (p + 49) != 0 } ::
      decodeCpiInfos mem (p + 56) 1 := rfl

private theorem decodeCpiInfos_4 (mem : UInt64 → UInt8) (p : UInt64) :
    decodeCpiInfos mem p 4 =
      { infoPtr := p, keyPtr := memReadU64 mem p, lamportsPtr := memReadU64 mem (p + 8),
        dataLen := memReadU64 mem (p + 16), dataPtr := memReadU64 mem (p + 24),
        ownerPtr := memReadU64 mem (p + 32), isSigner := mem (p + 48) != 0,
        isWritable := mem (p + 49) != 0 } ::
      decodeCpiInfos mem (p + 56) 3 := rfl

private theorem decodeCpiInfos_3 (mem : UInt64 → UInt8) (p : UInt64) :
    decodeCpiInfos mem p 3 =
      { infoPtr := p, keyPtr := memReadU64 mem p, lamportsPtr := memReadU64 mem (p + 8),
        dataLen := memReadU64 mem (p + 16), dataPtr := memReadU64 mem (p + 24),
        ownerPtr := memReadU64 mem (p + 32), isSigner := mem (p + 48) != 0,
        isWritable := mem (p + 49) != 0 } ::
      decodeCpiInfos mem (p + 56) 2 := rfl

/-- Helper: `storeU8/storeU32/storeU64` + `writeMeta` + `writeAccountInfo` + `writeInstruction`
    inside a stack buffer `[buf, buf + len)` (`buf + len ≤ STACK_MEM_HI < ACC_MEM_LO`)
    never modify ANY byte `x ≥ ACC_MEM_LO`! -/
private theorem stack_buf_disj_acc (buf x : UInt64) (len : Nat)
    (hHi : buf.toNat + len ≤ STACK_MEM_HI.toNat) (hx : ACC_MEM_LO.toNat ≤ x.toNat) :
    ¬ inSpanNat buf len x := by
  intro ⟨_, h2⟩
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  omega

private theorem mem_writeU8_other (s : SvmState) (p q : UInt64) (v : UInt8) (hne : q ≠ p) :
    (s.writeU8 p v).mem q = s.mem q := by
  unfold SvmState.writeU8; dsimp only; simp [hne]

private theorem mem_writeU32_outside_span (s : SvmState) (p x : UInt64) (v : UInt32)
    (hp : p.toNat + 4 ≤ 2 ^ 64) (hx : ¬ inSpanNat p 4 x) :
    (s.writeU32 p v).mem x = s.mem x := by
  unfold SvmState.writeU32 SvmState.writeU16; dsimp only
  have hne : ∀ c : UInt64, c.toNat < 4 → x ≠ p + c := fun c hc heq => by
    have hpc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact hx ⟨by rw [heq, hpc]; omega, by rw [heq, hpc]; omega⟩
  rw [show p + 2 + 1 = p + 3 by rw [u64_add_assoc]; rfl,
      mem_writeU8_other _ _ _ _ (hne 3 (by decide)),
      mem_writeU8_other _ _ _ _ (hne 2 (by decide)),
      mem_writeU8_other _ _ _ _ (hne 1 (by decide)),
      mem_writeU8_other _ _ _ _ (by rw [← u64_add_0 p]; exact hne 0 (by decide))]

/-- Helper: `pubkeyCopy dst src` preserves `stackSp`, `cpiHandler`, `callerProgramId`, `txDataAllocated`,
    writes `[dst, dst + 32)` and leaves every byte outside `[dst, dst + 32)` unchanged! -/
private theorem pubkeyCopy_frame (dst src : Ptr) (s s' : SvmState)
    (hNW : dst.toNat + 32 ≤ 2 ^ 64)
    (h : pubkeyCopy dst src s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    (∀ x : UInt64, ¬ inSpanNat dst 32 x → s'.mem x = s.mem x) := by
  unfold pubkeyCopy at h
  obtain ⟨w0, s1, h1, h⟩ := bind_ok_elim h; rw [rawLoadU64_ok_iff] at h1; rcases h1 with ⟨rfl, hs1⟩; rw [hs1] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [rawStoreU64_ok_iff] at h2
  obtain ⟨w1, s3, h3, h⟩ := bind_ok_elim h; rw [rawLoadU64_ok_iff] at h3; rcases h3 with ⟨rfl, hs3⟩; rw [hs3] at h
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h; rw [rawStoreU64_ok_iff] at h4
  obtain ⟨w2, s5, h5, h⟩ := bind_ok_elim h; rw [rawLoadU64_ok_iff] at h5; rcases h5 with ⟨rfl, hs5⟩; rw [hs5] at h
  obtain ⟨_, s6, h6, h⟩ := bind_ok_elim h; rw [rawStoreU64_ok_iff] at h6
  obtain ⟨w3, s7, h7, h⟩ := bind_ok_elim h; rw [rawLoadU64_ok_iff] at h7; rcases h7 with ⟨rfl, hs7⟩; rw [hs7] at h
  rw [rawStoreU64_ok_iff] at h
  have hF : ∀ (a b : SvmState) (off v : UInt64), b = a.writeU64 (dst + off) v → off.toNat + 8 ≤ 32 →
      b.stackSp = a.stackSp ∧ b.cpiHandler = a.cpiHandler ∧
      b.callerProgramId = a.callerProgramId ∧ b.txDataAllocated = a.txDataAllocated ∧
      (∀ x, ¬ inSpanNat dst 32 x → b.mem x = a.mem x) := by
    intro a b off v heq hoff; rw [heq]
    refine ⟨rfl, rfl, rfl, rfl, fun x hx => ?_⟩
    have hpo : (dst + off).toNat = dst.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact mem_writeU64_outside_span a (dst + off) x v (by omega)
      (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
  have f1 := hF s s2 0 _ (by rw [u64_add_0]; exact h2) (by decide)
  have f2 := hF s2 s4 8 _ h4 (by decide)
  have f3 := hF s4 s6 16 _ h6 (by decide)
  have f4 := hF s6 s' 24 _ h (by decide)
  exact ⟨f4.1.trans (f3.1.trans (f2.1.trans f1.1)),
    f4.2.1.trans (f3.2.1.trans (f2.2.1.trans f1.2.1)),
    f4.2.2.1.trans (f3.2.2.1.trans (f2.2.2.1.trans f1.2.2.1)),
    f4.2.2.2.1.trans (f3.2.2.2.1.trans (f2.2.2.2.1.trans f1.2.2.2.1)),
    fun x hx => (f4.2.2.2.2 x hx).trans ((f3.2.2.2.2 x hx).trans ((f2.2.2.2.2 x hx).trans (f1.2.2.2.2 x hx)))⟩

/-- Helper: `systemTransfer` under `defaultCpiHandler` only modifies `[fromAcc+72, +80)` and
    `[toAcc+72, +80)` above `ACC_MEM_LO`! -/
theorem defaultCpi_systemTransfer_ok
    (sysProg fromAcc toAcc : AccountView) (lamports : UInt64) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFromNW : fromAcc.toNat + 88 ≤ 2 ^ 64)
    (hToNW : toAcc.toNat + 88 ≤ 2 ^ 64)
    (h : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp = s.stackSp - 200 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (fromAcc + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (toAcc + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x) := by
  unfold CPI.systemTransfer at h
  have hAlign200 : ((200 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 200 := by decide
  obtain ⟨buf, s1, hAlloc, h⟩ := bind_ok_elim h
  unfold stackAlloc rawStackAlloc at hAlloc; dsimp only at hAlloc; rw [hAlign200] at hAlloc
  injection hAlloc with hBuf hs1; subst hBuf; subst hs1
  have hSub : (s.stackSp - 200).toNat = s.stackSp.toNat - 200 :=
    u64_sub_toNat_noWrap (by have : (200 : UInt64).toNat = 200 := rfl; omega)
  have hHi200 : (s.stackSp - 200).toNat + 200 ≤ STACK_MEM_HI.toNat := by omega
  have hNW200 : (s.stackSp - 200).toNat + 200 < 2 ^ 64 := by
    have hSM : STACK_MEM_HI.toNat + 200 < 2 ^ 64 := by decide
    omega
  have hBufOff : ∀ c : UInt64, c.toNat ≤ 200 → (s.stackSp - 200 + c).toNat = (s.stackSp - 200).toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [storeU32_ok_iff] at h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h
  obtain ⟨_, s5, h5, h⟩ := bind_ok_elim h
  obtain ⟨_, s6, h6, h⟩ := bind_ok_elim h
  obtain ⟨_, s7, h7, h⟩ := bind_ok_elim h
  obtain ⟨_, s8, h8, h⟩ := bind_ok_elim h
  obtain ⟨rc, s9, hCpiCall, hReq⟩ := bind_ok_elim h
  have ⟨hRcB, hs9'⟩ := require_ok_elim hReq; subst hs9'
  have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  have hSp8 := writeInstruction_ok_spec _ _ _ _ _ _ s7 s8 (by omega) h8
  have hSp7 := writeAccountInfo_ok_spec _ _ s6 s7 (by
    rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)]
    have : (128 : UInt64).toNat = 128 := rfl; omega) h7
  have hSp6 := writeAccountInfo_ok_spec _ _ s5 s6 (by
    rw [hBufOff 72 (by decide)]; have : (72 : UInt64).toNat = 72 := rfl; omega) h6
  have hSp5 := writeMeta_ok_spec _ _ _ _ s4 s5 (by
    rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hBufOff 56 (by decide)]
    have : (56 : UInt64).toNat = 56 := rfl; omega) h5
  have hSp4 := writeMeta_ok_spec _ _ _ _ s3 s4 (by
    rw [hBufOff 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) h4
  have hAccPre : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s8.mem x = s.mem x := by
    intro x hx
    have hNot : ¬ inSpanNat (s.stackSp - 200) 200 x := stack_buf_disj_acc _ x 200 hHi200 hx
    have hSubIn : ∀ off len : Nat, off + len ≤ 200 → ¬ inSpanNat (s.stackSp - 200 + UInt64.ofNat off) len x := fun off len hle ⟨ha, hb⟩ => by
      have ho : (s.stackSp - 200 + UInt64.ofNat off).toNat = (s.stackSp - 200).toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
      exact hNot ⟨by omega, by omega⟩
    have hm8 := hSp8.2.2.2.2.2.2.2.2.2 x (fun hin => hNot ⟨hin.1, by have := hin.2; omega⟩)
    have hm7 := hSp7.2.2.2.2.2.2.2.2.2.2.2 x (by rw [show s.stackSp - 200 + 72 + 56 = s.stackSp - 200 + UInt64.ofNat 128 by rw [u64_add_assoc]; rfl]; exact hSubIn 128 51 (by decide))
    have hm6 := hSp6.2.2.2.2.2.2.2.2.2.2.2 x (hSubIn 72 51 (by decide))
    have hm5 := hSp5.2.2.2.2.2.2.2 x (by rw [show s.stackSp - 200 + 40 + 16 = s.stackSp - 200 + UInt64.ofNat 56 by rw [u64_add_assoc]; rfl]; exact hSubIn 56 10 (by decide))
    have hm4 := hSp4.2.2.2.2.2.2.2 x (hSubIn 40 10 (by decide))
    have hm3 : s3.mem x = s2.mem x := by
      rw [h3]
      have hp : (s.stackSp - 200 + 184 + 4).toNat = (s.stackSp - 200).toNat + 188 := by
        rw [u64_add_assoc, show (184 : UInt64) + 4 = 188 from rfl, hBufOff 188 (by decide)]; rfl
      exact mem_writeU64_outside_span s2 _ x _ (by omega) (fun hin => hNot ⟨by have := hin.1; omega, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
    have hm2 : s2.mem x = s.mem x := by
      rw [h2]
      have hp : (s.stackSp - 200 + 184 + 0).toNat = (s.stackSp - 200).toNat + 184 := by
        rw [u64_add_0, hBufOff 184 (by decide)]; rfl
      exact mem_writeU32_outside_span _ _ x _ (by omega) (fun hin => hNot ⟨by have := hin.1; omega, by have := hin.2; omega⟩)
    exact hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2)))))
  have hSp8Sp : s8.stackSp = s.stackSp - 200 := by
    rw [hSp8.1, hSp7.1, hSp6.1, hSp5.1, hSp4.1, h3, h2]; rfl
  have hSp8Cpi : s8.cpiHandler = defaultCpiHandler := by
    rw [hSp8.2.1, hSp7.2.1, hSp6.2.1, hSp5.2.1, hSp4.2.1, h3, h2]; exact hCpi
  have hSp8Caller : s8.callerProgramId = s.callerProgramId := by
    rw [hSp8.2.2.1, hSp7.2.2.1, hSp6.2.2.1, hSp5.2.2.1, hSp4.2.2.1, h3, h2]; rfl
  -- Unpack `sysInvokeSignedC`:
  obtain ⟨_, _, _, propMem, hDef, hSp9, hCpi9, hCaller9, _, hMem9⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ s8 s' hCpiCall
  rw [hSp8Cpi] at hDef
  refine ⟨hCpi9.trans hSp8Cpi, hCaller9.trans hSp8Caller, hSp9.trans hSp8Sp, ?_⟩
  -- Use `sysInvokeSignedC_preserves_non_writable` / `defaultCpiHandler` on `[fromAcc+72, +80)` & `[toAcc+72, +80)`:
  -- Notice `inv.infos` has 2 entries (`fromAcc`, `toAcc`) with `lamportsPtr = fromAcc + 72` and `toAcc + 72`!
  -- Even simpler: `inv.dataPtr = buf + 184`, `inv.dataLen = 12`, `memReadU32 (buf + 184) = 2`,
  -- AND `mem (buf + 184) = 2`, so under `defaultCpiHandler`, ONLY System Transfer (op 2) can return `0`!
  have hIxData : (decodeCpiInvocation s8.mem (s.stackSp - 200) (s.stackSp - 200 + 72) 2 0 0
      s8.callerProgramId s8.txDataAllocated).dataPtr = s.stackSp - 200 + 184 := by
    unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hSp8.2.2.2.2.2.2.2.1
  have hIxDLen : (decodeCpiInvocation s8.mem (s.stackSp - 200) (s.stackSp - 200 + 72) 2 0 0
      s8.callerProgramId s8.txDataAllocated).dataLen = 12 := by
    unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hSp8.2.2.2.2.2.2.2.2.1
  have hOpVal : memReadU32 s8.mem (s.stackSp - 200 + 184) = 2 := by
    rw [ChainCpi.memReadU32_eq_readU32]
    have hDisjBuf : ∀ (p : UInt64) (len : Nat), p.toNat + len ≤ (s.stackSp - 200).toNat + 184 →
        ∀ x, inSpan (s.stackSp - 200 + 184) 4 x → ¬ inSpanNat p len x := by
      intro p len hle x hx hin
      have h184 : (s.stackSp - 200 + 184).toNat = (s.stackSp - 200).toNat + 184 :=
        u64_add_toNat_noWrap (by have : (184 : UInt64).toNat = 184 := rfl; omega)
      unfold inSpan at hx; unfold inSpanNat at hin; omega
    have hEq2 : s8.readU32 (s.stackSp - 200 + 184) = s2.readU32 (s.stackSp - 200 + 184) := by
      apply readU32_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by have : (184 : UInt64).toNat = 184 := rfl; omega)]; have : (184 : UInt64).toNat = 184 := rfl; omega)
      intro x hx
      have hm8 := hSp8.2.2.2.2.2.2.2.2.2 x (hDisjBuf _ 40 (by omega) x hx)
      have hm7 := hSp7.2.2.2.2.2.2.2.2.2.2.2 x (hDisjBuf _ 51 (by rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, u64_add_toNat_noWrap (by have : (128 : UInt64).toNat = 128 := rfl; omega)]; have : (128 : UInt64).toNat = 128 := rfl; omega) x hx)
      have hm6 := hSp6.2.2.2.2.2.2.2.2.2.2.2 x (hDisjBuf _ 51 (by rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega) x hx)
      have hm5 := hSp5.2.2.2.2.2.2.2 x (hDisjBuf _ 10 (by rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, u64_add_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl; omega)]; have : (56 : UInt64).toNat = 56 := rfl; omega) x hx)
      have hm4 := hSp4.2.2.2.2.2.2.2 x (hDisjBuf _ 10 (by rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; have : (40 : UInt64).toNat = 40 := rfl; omega) x hx)
      have hm3 : s3.mem x = s2.mem x := by
        rw [h3]
        have hp : (s.stackSp - 200 + 184 + 4).toNat = (s.stackSp - 200).toNat + 188 := by
          rw [u64_add_assoc, show (184 : UInt64) + 4 = 188 from rfl, u64_add_toNat_noWrap (by have : (188 : UInt64).toNat = 188 := rfl; omega)]; rfl
        have h184 : (s.stackSp - 200 + 184).toNat = (s.stackSp - 200).toNat + 184 :=
          u64_add_toNat_noWrap (by have : (184 : UInt64).toNat = 184 := rfl; omega)
        exact mem_writeU64_outside_span s2 _ x _ (by omega) (fun hin => by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; have := hin.1; omega)
      exact hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3))))
    rw [hEq2, h2, u64_add_0, readU32_writeU32_same]
  have hB0 : s8.mem (s.stackSp - 200 + 184) = 2 := by
    have h1 := congrArg UInt32.toUInt8 hOpVal
    rw [ChainCpi.memReadU32_eq_readU32] at h1
    unfold SvmState.readU32 at h1
    dsimp only at h1
    rw [u32_byte0] at h1
    exact h1
  -- Under `defaultCpiHandler`, `opSpl = 2 ∉ {3,7,8,12,18}` so `isSystem = true` is FORCED,
  -- and `opSys = 2` executes System Transfer which writes ONLY `i0.lamportsPtr` and `i1.lamportsPtr`!
  have hLam0 : memReadU64 s8.mem (s.stackSp - 200 + 72 + 8) = fromAcc + ABI.accLamportsOffset := by
    rw [memReadU64_eq_readU64]
    have hEq : s8.readU64 (s.stackSp - 200 + 72 + 8) = s6.readU64 (s.stackSp - 200 + 72 + 8) := by
      apply LeanSVM.Verify.readU64_eq_of_memEqRange (by rw [u64_add_assoc, show (72 : UInt64) + 8 = 80 from rfl, hBufOff 80 (by decide)]; have : (80 : UInt64).toNat = 80 := rfl; omega)
      intro x hx
      have h80 : (s.stackSp - 200 + 72 + 8).toNat = (s.stackSp - 200).toNat + 80 := by
        rw [u64_add_assoc, show (72 : UInt64) + 8 = 80 from rfl, hBufOff 80 (by decide)]; rfl
      have hm8 := hSp8.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)
      have hm7 := hSp7.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by
        unfold inSpan at hx; unfold inSpanNat at hin
        rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)] at hin
        have : (8 : UInt64).toNat = 8 := rfl; have : (128 : UInt64).toNat = 128 := rfl; omega)
      exact hm8.trans hm7
    rw [hEq]; exact hSp6.2.2.2.2.2.1
  have hLam1 : memReadU64 s8.mem (s.stackSp - 200 + 72 + 56 + 8) = toAcc + ABI.accLamportsOffset := by
    rw [memReadU64_eq_readU64]
    have hEq : s8.readU64 (s.stackSp - 200 + 72 + 56 + 8) = s7.readU64 (s.stackSp - 200 + 72 + 56 + 8) := by
      apply LeanSVM.Verify.readU64_eq_of_memEqRange (by rw [u64_add_assoc, u64_add_assoc, show (72 : UInt64) + (56 + 8) = 136 from rfl, hBufOff 136 (by decide)]; have : (136 : UInt64).toNat = 136 := rfl; omega)
      intro x hx
      have h136 : (s.stackSp - 200 + 72 + 56 + 8).toNat = (s.stackSp - 200).toNat + 136 := by
        rw [u64_add_assoc, u64_add_assoc, show (72 : UInt64) + (56 + 8) = 136 from rfl, hBufOff 136 (by decide)]; rfl
      exact hSp8.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)
    rw [hEq]; exact hSp7.2.2.2.2.2.1
  intro x hxLo hxFrom hxTo
  rw [hMem9 x]
  suffices hProp : propMem x = s8.mem x by rw [hProp]; split <;> exact hAccPre x hxLo
  let inv := decodeCpiInvocation s8.mem (s.stackSp - 200) (s.stackSp - 200 + 72) 2 0 0
    s8.callerProgramId s8.txDataAllocated
  have hInvData : inv.dataPtr = s.stackSp - 200 + 184 := hIxData
  have hInvDLen : inv.dataLen = 12 := hIxDLen
  change defaultCpiHandler s8.mem inv = (0, propMem) at hDef
  unfold defaultCpiHandler at hDef
  extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer opSys amtSys _ opSpl at hDef
  cases hSys : isSystem
  · simp -zeta only [hSys, Bool.false_eq_true, ↓reduceIte] at hDef
    cases hSpl : isSplTokenV1
    · simp -zeta only [hSpl, Bool.false_eq_true, ↓reduceIte] at hDef; cases hDef
    · have hOpSpl2 : opSpl = 2 := by change s8.mem inv.dataPtr = 2; rw [hInvData]; exact hB0
      simp -zeta only [hSpl, hInvDLen, show ¬ ((12 : UInt64) < 1) by decide, ↓reduceIte] at hDef
      rw [hOpSpl2] at hDef
      simp -zeta only [show ((2 : UInt8) == 3) = false by decide,
        show ((2 : UInt8) == 12) = false by decide,
        show ((2 : UInt8) == 7) = false by decide,
        show ((2 : UInt8) == 8) = false by decide,
        show ((2 : UInt8) == 18) = false by decide,
        Bool.false_eq_true, ↓reduceIte] at hDef
      cases hDef
  · have hOpSys2 : opSys = 2 := by change memReadU32 s8.mem inv.dataPtr = 2; rw [hInvData]; exact hOpVal
    simp -zeta only [hSys, hInvDLen, show ¬ ((12 : UInt64) < 4) by decide,
      show ¬ ((12 : UInt64) < 12) by decide, ↓reduceIte] at hDef
    rw [hOpSys2] at hDef
    simp -zeta only [show ((2 : UInt32) == 2) = true by decide, ↓reduceIte] at hDef
    have hInfos2 : inv.infos =
        [{ infoPtr := s.stackSp - 200 + 72,
           keyPtr := memReadU64 s8.mem (s.stackSp - 200 + 72),
           lamportsPtr := fromAcc + ABI.accLamportsOffset,
           dataLen := memReadU64 s8.mem (s.stackSp - 200 + 72 + 16),
           dataPtr := memReadU64 s8.mem (s.stackSp - 200 + 72 + 24),
           ownerPtr := memReadU64 s8.mem (s.stackSp - 200 + 72 + 32),
           isSigner := s8.mem (s.stackSp - 200 + 72 + 48) != 0,
           isWritable := s8.mem (s.stackSp - 200 + 72 + 49) != 0 },
         { infoPtr := s.stackSp - 200 + 72 + 56,
           keyPtr := memReadU64 s8.mem (s.stackSp - 200 + 72 + 56),
           lamportsPtr := toAcc + ABI.accLamportsOffset,
           dataLen := memReadU64 s8.mem (s.stackSp - 200 + 72 + 56 + 16),
           dataPtr := memReadU64 s8.mem (s.stackSp - 200 + 72 + 56 + 24),
           ownerPtr := memReadU64 s8.mem (s.stackSp - 200 + 72 + 56 + 32),
           isSigner := s8.mem (s.stackSp - 200 + 72 + 56 + 48) != 0,
           isWritable := s8.mem (s.stackSp - 200 + 72 + 56 + 49) != 0 }] := by
      unfold inv decodeCpiInvocation; dsimp only
      rw [show (2 : UInt64).toNat = 2 from rfl, decodeCpiInfos_2, decodeCpiInfos_1, hLam0, hLam1]
    rw [hInfos2] at hDef; dsimp -zeta only at hDef
    split at hDef
    · cases hDef
    · dsimp only at hDef
      split at hDef
      · cases hDef
      · split at hDef
        · cases hDef
        · injection hDef with _ hm; rw [← hm]
          have hFL : (fromAcc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
            rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega
          have hTL : (toAcc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
            rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega
          rw [memWriteU64_outside _ (toAcc + ABI.accLamportsOffset) x _ hTL hxTo,
              memWriteU64_outside s8.mem (fromAcc + ABI.accLamportsOffset) x _ hFL hxFrom]

/-- Helper: `writePdaSigner3` (inlined in `systemAllocateSigned` and `systemAssignSigned`) only writes
    inside `[sbuf, sbuf + 72)` and leaves `stackSp`, `cpiHandler`, `callerProgramId`, `txDataAllocated` unchanged. -/
private theorem store8_pda3_frame (sbuf : Ptr) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8)
    (s s' : SvmState) (hNW : sbuf.toNat + 72 ≤ 2 ^ 64)
    (h : (do
      storeU32 sbuf 0 tagU32
      storeU8  sbuf 4 bump
      storeU64 (sbuf + 8) 0  sbuf
      storeU64 (sbuf + 8) 8  4
      storeU64 (sbuf + 8) 16 keySeedPtr
      storeU64 (sbuf + 8) 24 32
      storeU64 (sbuf + 8) 32 (sbuf + 4)
      storeU64 (sbuf + 8) 40 1
      storeU64 (sbuf + 56) 0 (sbuf + 8)
      storeU64 (sbuf + 56) 8 3
      return (sbuf + 56)) s = .ok (sbuf + 56) s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) := by
  obtain ⟨_, s1, h1, h⟩ := bind_ok_elim h; rw [storeU32_ok_iff] at h1
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [storeU8_ok_iff] at h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h4
  obtain ⟨_, s5, h5, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h5
  obtain ⟨_, s6, h6, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h6
  obtain ⟨_, s7, h7, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h7
  obtain ⟨_, s8, h8, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h8
  obtain ⟨_, s9, h9, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h9
  obtain ⟨_, s10, h10, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h10
  have hRet : s' = s10 := by cases h; rfl
  rw [hRet]
  have h8Off : (sbuf + 8).toNat = sbuf.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have h56Off : (sbuf + 56).toNat = sbuf.toNat + 56 := u64_add_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl; omega)
  have hU64 : ∀ (a b : SvmState) (p : UInt64) (v : UInt64), b = a.writeU64 p v →
      sbuf.toNat ≤ p.toNat → p.toNat + 8 ≤ sbuf.toNat + 72 →
      b.stackSp = a.stackSp ∧ b.cpiHandler = a.cpiHandler ∧
      b.callerProgramId = a.callerProgramId ∧ b.txDataAllocated = a.txDataAllocated ∧
      (∀ x, ¬ inSpanNat sbuf 72 x → b.mem x = a.mem x) := by
    intro a b p v heq hlo hhi; rw [heq]
    refine ⟨rfl, rfl, rfl, rfl, fun x hx => mem_writeU64_outside_span a p x v (by omega)
      (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)⟩
  have f1 : s1.stackSp = s.stackSp ∧ s1.cpiHandler = s.cpiHandler ∧
      s1.callerProgramId = s.callerProgramId ∧ s1.txDataAllocated = s.txDataAllocated ∧
      (∀ x, ¬ inSpanNat sbuf 72 x → s1.mem x = s.mem x) := by
    rw [h1, u64_add_0]
    refine ⟨rfl, rfl, rfl, rfl, fun x hx => mem_writeU32_outside_span s sbuf x tagU32 (by omega)
      (fun hin => hx ⟨hin.1, by have := hin.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩)⟩
  have f2 : s2.stackSp = s1.stackSp ∧ s2.cpiHandler = s1.cpiHandler ∧
      s2.callerProgramId = s1.callerProgramId ∧ s2.txDataAllocated = s1.txDataAllocated ∧
      (∀ x, ¬ inSpanNat sbuf 72 x → s2.mem x = s1.mem x) := by
    rw [h2]
    refine ⟨rfl, rfl, rfl, rfl, fun x hx => mem_writeU8_ne s1 (sbuf + 4) x bump (fun heq => by
      subst heq; apply hx; unfold inSpanNat; rw [u64_add_toNat_noWrap (by have : (4 : UInt64).toNat = 4 := rfl; omega)]
      have : (4 : UInt64).toNat = 4 := rfl; exact ⟨by omega, by omega⟩)⟩
  have f3 := hU64 s2 s3 (sbuf + 8 + 0) sbuf h3 (by rw [u64_add_0, h8Off]; omega) (by rw [u64_add_0, h8Off]; omega)
  have f4 := hU64 s3 s4 (sbuf + 8 + 8) 4 h4 (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), h8Off]; omega)
    (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), h8Off]; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have f5 := hU64 s4 s5 (sbuf + 8 + 16) keySeedPtr h5 (by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega), h8Off]; omega)
    (by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega), h8Off]; have : (16 : UInt64).toNat = 16 := rfl; omega)
  have f6 := hU64 s5 s6 (sbuf + 8 + 24) 32 h6 (by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega), h8Off]; omega)
    (by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega), h8Off]; have : (24 : UInt64).toNat = 24 := rfl; omega)
  have f7 := hU64 s6 s7 (sbuf + 8 + 32) (sbuf + 4) h7 (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega), h8Off]; omega)
    (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega), h8Off]; have : (32 : UInt64).toNat = 32 := rfl; omega)
  have f8 := hU64 s7 s8 (sbuf + 8 + 40) 1 h8 (by rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega), h8Off]; omega)
    (by rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega), h8Off]; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have f9 := hU64 s8 s9 (sbuf + 56 + 0) (sbuf + 8) h9 (by rw [u64_add_0, h56Off]; omega) (by rw [u64_add_0, h56Off]; omega)
  have f10 := hU64 s9 s10 (sbuf + 56 + 8) 3 h10 (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), h56Off]; omega)
    (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), h56Off]; have : (8 : UInt64).toNat = 8 := rfl; omega)
  exact ⟨f10.1.trans (f9.1.trans (f8.1.trans (f7.1.trans (f6.1.trans (f5.1.trans (f4.1.trans (f3.1.trans (f2.1.trans f1.1)))))))),
    f10.2.1.trans (f9.2.1.trans (f8.2.1.trans (f7.2.1.trans (f6.2.1.trans (f5.2.1.trans (f4.2.1.trans (f3.2.1.trans (f2.2.1.trans f1.2.1)))))))),
    f10.2.2.1.trans (f9.2.2.1.trans (f8.2.2.1.trans (f7.2.2.1.trans (f6.2.2.1.trans (f5.2.2.1.trans (f4.2.2.1.trans (f3.2.2.1.trans (f2.2.2.1.trans f1.2.2.1)))))))),
    f10.2.2.2.1.trans (f9.2.2.2.1.trans (f8.2.2.2.1.trans (f7.2.2.2.1.trans (f6.2.2.2.1.trans (f5.2.2.2.1.trans (f4.2.2.2.1.trans (f3.2.2.2.1.trans (f2.2.2.2.1.trans f1.2.2.2.1)))))))),
    fun x hx => (f10.2.2.2.2 x hx).trans ((f9.2.2.2.2 x hx).trans ((f8.2.2.2.2 x hx).trans
      ((f7.2.2.2.2 x hx).trans ((f6.2.2.2.2 x hx).trans ((f5.2.2.2.2 x hx).trans
      ((f4.2.2.2.2 x hx).trans ((f3.2.2.2.2 x hx).trans ((f2.2.2.2.2 x hx).trans (f1.2.2.2.2 x hx)))))))))⟩

/-- Helper: `systemAllocateSigned` under `defaultCpiHandler` requires `pdaAcc` System-owned with `dataLen = 0`,
    and ONLY modifies `[pdaAcc + 80, pdaAcc + 88 + space)` above `ACC_MEM_LO`! -/
theorem defaultCpi_systemAllocateSigned_ok
    (sysProg pdaAcc : AccountView) (space : UInt64)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr sysProg) = ⟨0, 0, 0, 0⟩)
    (hSysLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr sysProg).toNat)
    (hSysNW : (AccountView.keyPtr sysProg).toNat + 32 ≤ 2 ^ 64)
    (hPdaLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat)
    (hPdaNW : pdaAcc.toNat + 88 + space.toNat < 2 ^ 64)
    (h : CPI.systemAllocateSigned sysProg pdaAcc space tagU32 keySeedPtr bump s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp = s.stackSp - 200 ∧
    LeanSVM.Verify.readPubkey s (AccountView.ownerPtr pdaAcc) = ⟨0, 0, 0, 0⟩ ∧
    s.readU64 (pdaAcc + ABI.accDataLenOffset) = 0 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (pdaAcc + 80) (8 + space.toNat) x →
      s'.mem x = s.mem x) := by
  unfold CPI.systemAllocateSigned at h
  have hAlign200 : ((200 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 200 := by decide
  obtain ⟨buf, s1, hAlloc, h⟩ := bind_ok_elim h
  unfold stackAlloc rawStackAlloc at hAlloc; dsimp only at hAlloc; rw [hAlign200] at hAlloc
  injection hAlloc with hBuf hs1; subst hBuf; subst hs1
  have hSub : (s.stackSp - 200).toNat = s.stackSp.toNat - 200 :=
    u64_sub_toNat_noWrap (by have : (200 : UInt64).toNat = 200 := rfl; omega)
  have hHi200 : (s.stackSp - 200).toNat + 200 ≤ STACK_MEM_HI.toNat := by omega
  have hNW200 : (s.stackSp - 200).toNat + 200 < 2 ^ 64 := by
    have hSM : STACK_MEM_HI.toNat + 200 < 2 ^ 64 := by decide
    omega
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hBufOff : ∀ c : UInt64, c.toNat ≤ 200 → (s.stackSp - 200 + c).toNat = (s.stackSp - 200).toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [storeU32_ok_iff] at h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h
  have hSp4 := writeMeta_ok_spec (s.stackSp - 200 + 40) pdaAcc 1 1 s3 s4 (by rw [hBufOff 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) h4
  obtain ⟨_, s5, h5, h⟩ := bind_ok_elim h
  have hSp5 := writeAccountInfo_ok_spec (s.stackSp - 200 + 56) pdaAcc s4 s5 (by rw [hBufOff 56 (by decide)]; have : (56 : UInt64).toNat = 56 := rfl; omega) h5
  obtain ⟨_, s6, h6, h⟩ := bind_ok_elim h
  have hSp6 := writeInstruction_ok_spec (s.stackSp - 200) (AccountView.keyPtr sysProg) (s.stackSp - 200 + 40) 1 (s.stackSp - 200 + 112) 12 s5 s6 (by omega) h6
  obtain ⟨signersArr, s7, h7, h⟩ := bind_ok_elim h
  have h7' : (do
      storeU32 (s.stackSp - 200 + 128) 0 tagU32
      storeU8  (s.stackSp - 200 + 128) 4 bump
      storeU64 (s.stackSp - 200 + 128 + 8) 0  (s.stackSp - 200 + 128)
      storeU64 (s.stackSp - 200 + 128 + 8) 8  4
      storeU64 (s.stackSp - 200 + 128 + 8) 16 keySeedPtr
      storeU64 (s.stackSp - 200 + 128 + 8) 24 32
      storeU64 (s.stackSp - 200 + 128 + 8) 32 (s.stackSp - 200 + 128 + 4)
      storeU64 (s.stackSp - 200 + 128 + 8) 40 1
      storeU64 (s.stackSp - 200 + 128 + 56) 0 (s.stackSp - 200 + 128 + 8)
      storeU64 (s.stackSp - 200 + 128 + 56) 8 3
      return (s.stackSp - 200 + 128 + 56)) s6 = .ok signersArr s7 := h7
  have hSignEq : signersArr = s.stackSp - 200 + 128 + 56 := by
    have h7c := h7'
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    cases h7c; rfl
  subst hSignEq
  have hSp7 := store8_pda3_frame (s.stackSp - 200 + 128) tagU32 keySeedPtr bump s6 s7
    (by rw [hBufOff 128 (by decide)]; have : (128 : UInt64).toNat = 128 := rfl; omega) h7'
  obtain ⟨rc, s8, h8, hReq⟩ := bind_ok_elim h
  have hRc : rc = 0 ∧ s' = s8 := by
    unfold SolanaM.require SolanaM.fail at hReq
    split at hReq
    · next hc => cases hReq; exact ⟨beq_iff_eq.mp hc, rfl⟩
    · cases hReq
  rcases hRc with ⟨rfl, rfl⟩
  have hAccPre : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s7.mem x = s.mem x := by
    intro x hx
    have hm7 := hSp7.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 128 (by decide)] at hin; have : (128 : UInt64).toNat = 128 := rfl; omega)
    have hm6 := hSp6.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)
    have hm5 := hSp5.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
    have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hm3 : s3.mem x = s2.mem x := by
      rw [h3]; apply mem_writeU64_outside_span s2 _ x space
      · rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)]; have : (116 : UInt64).toNat = 116 := rfl; omega
      · intro hin; unfold inSpan at hin; rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)] at hin
        have : (116 : UInt64).toNat = 116 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
    have hm2 : s2.mem x = s.mem x := by
      rw [h2, u64_add_0]; apply mem_writeU32_outside_span _ _ x 8
      · rw [hBufOff 112 (by decide)]; have : (112 : UInt64).toNat = 112 := rfl; omega
      · intro hin; unfold inSpanNat at hin; rw [hBufOff 112 (by decide)] at hin
        have : (112 : UInt64).toNat = 112 := rfl; omega
    exact hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))))
  have hCpi7 : s7.cpiHandler = defaultCpiHandler := by
    rw [hSp7.2.1, hSp6.2.1, hSp5.2.1, hSp4.2.1, h3, h2]; exact hCpi
  have hCall7 : s7.callerProgramId = s.callerProgramId := by
    rw [hSp7.2.2.1, hSp6.2.2.1, hSp5.2.2.1, hSp4.2.2.1, h3, h2]; rfl
  have hSp7Eq : s7.stackSp = s.stackSp - 200 := by
    rw [hSp7.1, hSp6.1, hSp5.1, hSp4.1, h3, h2]; rfl
  obtain ⟨_, _, _, propMem, hPropCall, hStack8, hCpi8, hCall8, _, hMem8⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ h8
  rw [hCpi7] at hPropCall
  have hEq76 : ∀ (p : UInt64) (len : Nat), p.toNat + len ≤ (s.stackSp - 200).toNat + 128 →
      ∀ x, inSpanNat p len x → s7.mem x = s6.mem x := fun p len hle x hx =>
    hSp7.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufOff 128 (by decide)] at hin; have : (128 : UInt64).toNat = 128 := rfl; omega)
  let inv := decodeCpiInvocation s7.mem (s.stackSp - 200) (s.stackSp - 200 + 56) 1
    (s.stackSp - 200 + 128 + 56) 1 s7.callerProgramId s7.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]
    rw [readU64_eq_of_memEqRange (by omega) (fun x hx => hEq76 (s.stackSp - 200) 8 (by omega) x ⟨hx.1, hx.2⟩)]
    exact hSp6.2.2.2.2.1
  have hInvData : inv.dataPtr = s.stackSp - 200 + 112 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]
    rw [readU64_eq_of_memEqRange (by rw [hBufOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega)
      (fun x hx => hEq76 (s.stackSp - 200 + 24) 8 (by rw [hBufOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) x ⟨hx.1, hx.2⟩)]
    exact hSp6.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 12 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]
    rw [readU64_eq_of_memEqRange (by rw [hBufOff 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
      (fun x hx => hEq76 (s.stackSp - 200 + 32) 8 (by rw [hBufOff 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) x ⟨hx.1, hx.2⟩)]
    exact hSp6.2.2.2.2.2.2.2.2.1
  have hInvSys : isSystemProgInv s7.mem inv := by
    have hSys7 : LeanSVM.Verify.readPubkey s7 (AccountView.keyPtr sysProg) = ⟨0, 0, 0, 0⟩ := by
      rw [readPubkey_eq_of_memEqRange hSysNW (fun x hx => hAccPre x (by unfold inSpan at hx; omega))]
      exact hSysProg
    exact isSystemProgInv_of_zero s7 inv (by rw [hInvProg]; exact hSys7)
  have hBuf56 : ∀ (off : UInt64), off.toNat + 8 ≤ 56 →
      s7.readU64 (s.stackSp - 200 + 56 + off) = s5.readU64 (s.stackSp - 200 + 56 + off) := by
    intro off hoff
    have hP : (s.stackSp - 200 + 56 + off).toNat = (s.stackSp - 200).toNat + 56 + off.toNat := by
      rw [u64_add_toNat_noWrap (by rw [hBufOff 56 (by decide)]; have : (56 : UInt64).toNat = 56 := rfl; omega), hBufOff 56 (by decide)]
      have : (56 : UInt64).toNat = 56 := rfl; omega
    apply readU64_eq_of_memEqRange (by omega)
    intro x hx
    have h1 := hEq76 (s.stackSp - 200 + 56 + off) 8 (by omega) x ⟨hx.1, hx.2⟩
    have h2 := hSp6.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)
    exact h1.trans h2
  have hDataEq : ∀ x, inSpanNat (s.stackSp - 200 + 112) 12 x → s7.mem x = s3.mem x := by
    intro x hx
    have h112 := hBufOff 112 (by decide)
    have h112N : (112 : UInt64).toNat = 112 := rfl
    have hm7 := hEq76 (s.stackSp - 200 + 112) 12 (by omega) x hx
    have hm6 := hSp6.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega)
    have hm5 := hSp5.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
    have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
    exact hm7.trans (hm6.trans (hm5.trans hm4))
  have hOp8 : memReadU32 s7.mem inv.dataPtr = 8 := by
    rw [hInvData, ChainCpi.memReadU32_eq_readU32]
    have h112 := hBufOff 112 (by decide); have h112N : (112 : UInt64).toNat = 112 := rfl
    have hEq : s7.readU32 (s.stackSp - 200 + 112) = s2.readU32 (s.stackSp - 200 + 112) := by
      apply readU32_eq_of_memEqRange (by omega)
      intro x hx
      have h73 := hDataEq x ⟨hx.1, by have := hx.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩
      have h32 : s3.mem x = s2.mem x := by
        rw [h3]
        have h116 : (s.stackSp - 200 + 112 + 4).toNat = (s.stackSp - 200).toNat + 116 := by
          rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)]; rfl
        exact mem_writeU64_outside_span s2 _ x space (by omega)
          (fun hin => by unfold inSpan at hx hin; have : (4 : UInt64).toNat = 4 := rfl; omega)
      exact h73.trans h32
    rw [hEq, h2, u64_add_0, readU32_writeU32_same]
  have hSpaceEq : memReadU64 s7.mem (inv.dataPtr + 4) = space := by
    rw [hInvData, memReadU64_eq_readU64]
    have h116 : (s.stackSp - 200 + 112 + 4).toNat = (s.stackSp - 200).toNat + 116 := by
      rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)]; rfl
    have hEq : s7.readU64 (s.stackSp - 200 + 112 + 4) = s3.readU64 (s.stackSp - 200 + 112 + 4) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hDataEq x ⟨by unfold inSpan at hx; rw [hBufOff 112 (by decide)]; have : (112 : UInt64).toNat = 112 := rfl; omega,
        by unfold inSpan at hx; rw [hBufOff 112 (by decide)]; have : (112 : UInt64).toNat = 112 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
    rw [hEq, h3, SvmState.readU64_writeU64_same]
  have hInfos1 : inv.infos =
      [{ infoPtr := s.stackSp - 200 + 56,
         keyPtr := AccountView.keyPtr pdaAcc,
         lamportsPtr := pdaAcc + ABI.accLamportsOffset,
         dataLen := s4.readU64 (pdaAcc + ABI.accDataLenOffset),
         dataPtr := AccountView.dataPtr pdaAcc,
         ownerPtr := AccountView.ownerPtr pdaAcc,
         isSigner := s7.mem (s.stackSp - 200 + 56 + 48) != 0,
         isWritable := s7.mem (s.stackSp - 200 + 56 + 49) != 0 }] := by
    unfold inv decodeCpiInvocation; dsimp only
    rw [show (1 : UInt64).toNat = 1 from rfl, decodeCpiInfos_1]
    simp only [memReadU64_eq_readU64]
    have h0 := hBuf56 0 (by decide); rw [u64_add_0] at h0
    rw [h0, hSp5.2.2.2.2.1, hBuf56 8 (by decide), hSp5.2.2.2.2.2.1,
        hBuf56 16 (by decide), hSp5.2.2.2.2.2.2.1,
        hBuf56 24 (by decide), hSp5.2.2.2.2.2.2.2.1,
        hBuf56 32 (by decide), hSp5.2.2.2.2.2.2.2.2.1]
  have hDlenS4 : s4.readU64 (pdaAcc + ABI.accDataLenOffset) = s.readU64 (pdaAcc + ABI.accDataLenOffset) := by
    have hP80 : (pdaAcc + ABI.accDataLenOffset).toNat = pdaAcc.toNat + 80 := by
      rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
    apply readU64_eq_of_memEqRange (by omega)
    intro x hx
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpan at hx; omega
    have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hm3 : s3.mem x = s2.mem x := by
      rw [h3]; apply mem_writeU64_outside_span s2 _ x space
      · rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)]; have : (116 : UInt64).toNat = 116 := rfl; omega
      · intro hin; unfold inSpan at hin; rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)] at hin
        have : (116 : UInt64).toNat = 116 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
    have hm2 : s2.mem x = s.mem x := by
      rw [h2, u64_add_0]; apply mem_writeU32_outside_span _ _ x 8
      · rw [hBufOff 112 (by decide)]; have : (112 : UInt64).toNat = 112 := rfl; omega
      · intro hin; unfold inSpanNat at hin; rw [hBufOff 112 (by decide)] at hin
        have : (112 : UInt64).toNat = 112 := rfl; omega
    exact hm4.trans (hm3.trans hm2)
  have hAllocOk := defaultCpiHandler_systemAllocate_ok s7.mem propMem inv _ [] hInvSys
    (by rw [hInvDLen]; decide) hOp8 hInfos1 hPropCall
  have hOwnZero : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr pdaAcc) = ⟨0, 0, 0, 0⟩ := by
    have hZ := hAllocOk.2.2.2.1
    unfold memIsZero32 at hZ
    simp only [memReadU64_eq_readU64, beq_iff_eq] at hZ
    have hor0 : ∀ a b : UInt64, (a ||| b) = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      constructor
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) hab
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa using this.1
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) hab
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa using this.2
    have h1 := hor0 _ _ hZ; have h2 := hor0 _ _ h1.1; have h3 := hor0 _ _ h2.1
    have hOw7 : LeanSVM.Verify.readPubkey s7 (AccountView.ownerPtr pdaAcc) = ⟨0, 0, 0, 0⟩ := by
      unfold LeanSVM.Verify.readPubkey; rw [h3.1, h3.2, h2.2, h1.2]
    have hOwNW : (AccountView.ownerPtr pdaAcc).toNat + 32 ≤ 2 ^ 64 := by
      change (pdaAcc + 40).toNat + 32 ≤ 2 ^ 64
      rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; have : (40 : UInt64).toNat = 40 := rfl; omega
    have hOwEq : LeanSVM.Verify.readPubkey s7 (AccountView.ownerPtr pdaAcc) =
        LeanSVM.Verify.readPubkey s (AccountView.ownerPtr pdaAcc) :=
      readPubkey_eq_of_memEqRange hOwNW (fun x hx => hAccPre x (by
        unfold inSpan at hx; change (pdaAcc + 40).toNat ≤ x.toNat ∧ _ at hx
        rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx
        have : (40 : UInt64).toNat = 40 := rfl; omega))
    exact hOwEq.symm.trans hOw7
  refine ⟨by rw [hCpi8, hCpi7], by rw [hCall8, hCall7], by rw [hStack8, hSp7Eq],
    hOwnZero, by rw [← hDlenS4]; exact hAllocOk.2.2.1, ?_⟩
  intro x hxLo hxOut
  rw [hMem8 x]
  suffices hProp : propMem x = s7.mem x by rw [hProp]; split <;> exact hAccPre x hxLo
  change defaultCpiHandler s7.mem inv = (0, propMem) at hPropCall
  unfold defaultCpiHandler at hPropCall
  have hSysT : ((memReadU64 s7.mem inv.progKeyPtr ||| memReadU64 s7.mem (inv.progKeyPtr + 8) |||
      memReadU64 s7.mem (inv.progKeyPtr + 16) ||| memReadU64 s7.mem (inv.progKeyPtr + 24)) == 0) = true := hInvSys
  simp only [hSysT, hInvDLen, hOp8, hInfos1, hSpaceEq, ↓reduceIte,
    show ¬ ((12 : UInt64) < 4) by decide, show ¬ ((12 : UInt64) < 12) by decide,
    show ((8 : UInt32) == 2) = false by decide, show ((8 : UInt32) == 8) = true by decide,
    Bool.false_eq_true] at hPropCall
  split at hPropCall
  · cases hPropCall
  · injection hPropCall with _ hm; rw [← hm]
    have hP80 : (pdaAcc + 80).toNat = pdaAcc.toNat + 80 :=
      u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    have hP88 : (AccountView.dataPtr pdaAcc).toNat = pdaAcc.toNat + 88 := by
      unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
    have hLam8 : pdaAcc + ABI.accLamportsOffset + 8 = pdaAcc + 80 := by
      rw [u64_add_assoc]; rfl
    rw [memZeroBytes_outside _ (AccountView.dataPtr pdaAcc) x space.toNat (by rw [hP88]; omega)
          (fun hin => hxOut ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩)]
    rw [hLam8, memWriteU64_outside _ (pdaAcc + 80) x space (by rw [hP80]; omega)
          (fun hin => hxOut ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)]
    have hInfo16 : (s.stackSp - 200 + 56 + 16).toNat = (s.stackSp - 200).toNat + 72 := by
      rw [u64_add_assoc, show (56 : UInt64) + 16 = 72 from rfl, hBufOff 72 (by decide)]; rfl
    exact memWriteU64_outside s7.mem (s.stackSp - 200 + 56 + 16) x space (by omega)
      (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)

/-- Helper: `systemAssignSigned` under `defaultCpiHandler` ONLY modifies `[ownerPtr pdaAcc, +32)` above `ACC_MEM_LO`! -/
theorem defaultCpi_systemAssignSigned_ok
    (sysProg pdaAcc : AccountView) (newOwnerKeyPtr : Ptr)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr sysProg) = ⟨0, 0, 0, 0⟩)
    (hSysLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr sysProg).toNat)
    (hSysNW : (AccountView.keyPtr sysProg).toNat + 32 ≤ 2 ^ 64)
    (hPdaNW : pdaAcc.toNat + 88 ≤ 2 ^ 64)
    (h : CPI.systemAssignSigned sysProg pdaAcc newOwnerKeyPtr tagU32 keySeedPtr bump s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp = s.stackSp - 224 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.ownerPtr pdaAcc) 32 x →
      s'.mem x = s.mem x) := by
  unfold CPI.systemAssignSigned at h
  have hAlign224 : ((224 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 224 := by decide
  obtain ⟨buf, s1, hAlloc, h⟩ := bind_ok_elim h
  unfold stackAlloc rawStackAlloc at hAlloc; dsimp only at hAlloc; rw [hAlign224] at hAlloc
  injection hAlloc with hBuf hs1; subst hBuf; subst hs1
  have hSub : (s.stackSp - 224).toNat = s.stackSp.toNat - 224 :=
    u64_sub_toNat_noWrap (by have : (224 : UInt64).toNat = 224 := rfl; omega)
  have hHi224 : (s.stackSp - 224).toNat + 224 ≤ STACK_MEM_HI.toNat := by omega
  have hNW224 : (s.stackSp - 224).toNat + 224 < 2 ^ 64 := by
    have hSM : STACK_MEM_HI.toNat + 224 < 2 ^ 64 := by decide
    omega
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hBufOff : ∀ c : UInt64, c.toNat ≤ 224 → (s.stackSp - 224 + c).toNat = (s.stackSp - 224).toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [storeU32_ok_iff] at h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h
  have hSp3 := pubkeyCopy_frame (s.stackSp - 224 + 112 + 4) newOwnerKeyPtr s2 s3
    (by rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)]; have : (116 : UInt64).toNat = 116 := rfl; omega) h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h
  have hSp4 := writeMeta_ok_spec (s.stackSp - 224 + 40) pdaAcc 1 1 s3 s4 (by rw [hBufOff 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) h4
  obtain ⟨_, s5, h5, h⟩ := bind_ok_elim h
  have hSp5 := writeAccountInfo_ok_spec (s.stackSp - 224 + 56) pdaAcc s4 s5 (by rw [hBufOff 56 (by decide)]; have : (56 : UInt64).toNat = 56 := rfl; omega) h5
  obtain ⟨_, s6, h6, h⟩ := bind_ok_elim h
  have hSp6 := writeInstruction_ok_spec (s.stackSp - 224) (AccountView.keyPtr sysProg) (s.stackSp - 224 + 40) 1 (s.stackSp - 224 + 112) 36 s5 s6 (by omega) h6
  obtain ⟨signersArr, s7, h7, h⟩ := bind_ok_elim h
  have h7' : (do
      storeU32 (s.stackSp - 224 + 152) 0 tagU32
      storeU8  (s.stackSp - 224 + 152) 4 bump
      storeU64 (s.stackSp - 224 + 152 + 8) 0  (s.stackSp - 224 + 152)
      storeU64 (s.stackSp - 224 + 152 + 8) 8  4
      storeU64 (s.stackSp - 224 + 152 + 8) 16 keySeedPtr
      storeU64 (s.stackSp - 224 + 152 + 8) 24 32
      storeU64 (s.stackSp - 224 + 152 + 8) 32 (s.stackSp - 224 + 152 + 4)
      storeU64 (s.stackSp - 224 + 152 + 8) 40 1
      storeU64 (s.stackSp - 224 + 152 + 56) 0 (s.stackSp - 224 + 152 + 8)
      storeU64 (s.stackSp - 224 + 152 + 56) 8 3
      return (s.stackSp - 224 + 152 + 56)) s6 = .ok signersArr s7 := h7
  have hSignEq : signersArr = s.stackSp - 224 + 152 + 56 := by
    have h7c := h7'
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    cases h7c; rfl
  subst hSignEq
  have hSp7 := store8_pda3_frame (s.stackSp - 224 + 152) tagU32 keySeedPtr bump s6 s7
    (by rw [hBufOff 152 (by decide)]; have : (152 : UInt64).toNat = 152 := rfl; omega) h7'
  obtain ⟨rc, s8, h8, hReq⟩ := bind_ok_elim h
  have hRc : rc = 0 ∧ s' = s8 := by
    unfold SolanaM.require SolanaM.fail at hReq
    split at hReq
    · next hc => cases hReq; exact ⟨beq_iff_eq.mp hc, rfl⟩
    · cases hReq
  rcases hRc with ⟨rfl, rfl⟩
  have hAccPre : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s7.mem x = s.mem x := by
    intro x hx
    have hm7 := hSp7.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 152 (by decide)] at hin; have : (152 : UInt64).toNat = 152 := rfl; omega)
    have hm6 := hSp6.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)
    have hm5 := hSp5.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
    have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hm3 := hSp3.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)] at hin; have : (116 : UInt64).toNat = 116 := rfl; omega)
    have hm2 : s2.mem x = s.mem x := by
      rw [h2, u64_add_0]; apply mem_writeU32_outside_span _ _ x 1
      · rw [hBufOff 112 (by decide)]; have : (112 : UInt64).toNat = 112 := rfl; omega
      · intro hin; unfold inSpanNat at hin; rw [hBufOff 112 (by decide)] at hin
        have : (112 : UInt64).toNat = 112 := rfl; omega
    exact hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))))
  have hCpi7 : s7.cpiHandler = defaultCpiHandler := by
    rw [hSp7.2.1, hSp6.2.1, hSp5.2.1, hSp4.2.1, hSp3.2.1, h2]; exact hCpi
  have hCall7 : s7.callerProgramId = s.callerProgramId := by
    rw [hSp7.2.2.1, hSp6.2.2.1, hSp5.2.2.1, hSp4.2.2.1, hSp3.2.2.1, h2]; rfl
  have hSp7Eq : s7.stackSp = s.stackSp - 224 := by
    rw [hSp7.1, hSp6.1, hSp5.1, hSp4.1, hSp3.1, h2]; rfl
  obtain ⟨_, _, _, propMem, hPropCall, hStack8, hCpi8, hCall8, _, hMem8⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ h8
  rw [hCpi7] at hPropCall
  have hEq76 : ∀ (p : UInt64) (len : Nat), p.toNat + len ≤ (s.stackSp - 224).toNat + 152 →
      ∀ x, inSpanNat p len x → s7.mem x = s6.mem x := fun p len hle x hx =>
    hSp7.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufOff 152 (by decide)] at hin; have : (152 : UInt64).toNat = 152 := rfl; omega)
  let inv := decodeCpiInvocation s7.mem (s.stackSp - 224) (s.stackSp - 224 + 56) 1
    (s.stackSp - 224 + 152 + 56) 1 s7.callerProgramId s7.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]
    rw [readU64_eq_of_memEqRange (by omega) (fun x hx => hEq76 (s.stackSp - 224) 8 (by omega) x ⟨hx.1, hx.2⟩)]
    exact hSp6.2.2.2.2.1
  have hInvData : inv.dataPtr = s.stackSp - 224 + 112 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]
    rw [readU64_eq_of_memEqRange (by rw [hBufOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega)
      (fun x hx => hEq76 (s.stackSp - 224 + 24) 8 (by rw [hBufOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) x ⟨hx.1, hx.2⟩)]
    exact hSp6.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 36 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]
    rw [readU64_eq_of_memEqRange (by rw [hBufOff 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
      (fun x hx => hEq76 (s.stackSp - 224 + 32) 8 (by rw [hBufOff 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) x ⟨hx.1, hx.2⟩)]
    exact hSp6.2.2.2.2.2.2.2.2.1
  have hInvSys : isSystemProgInv s7.mem inv := by
    have hSys7 : LeanSVM.Verify.readPubkey s7 (AccountView.keyPtr sysProg) = ⟨0, 0, 0, 0⟩ := by
      rw [readPubkey_eq_of_memEqRange hSysNW (fun x hx => hAccPre x (by unfold inSpan at hx; omega))]
      exact hSysProg
    exact isSystemProgInv_of_zero s7 inv (by rw [hInvProg]; exact hSys7)
  have hOp1 : memReadU32 s7.mem inv.dataPtr = 1 := by
    rw [hInvData, ChainCpi.memReadU32_eq_readU32]
    have h112 := hBufOff 112 (by decide); have h112N : (112 : UInt64).toNat = 112 := rfl
    have hEq : s7.readU32 (s.stackSp - 224 + 112) = s2.readU32 (s.stackSp - 224 + 112) := by
      apply readU32_eq_of_memEqRange (by omega)
      intro x hx
      have hm7 := hEq76 (s.stackSp - 224 + 112) 4 (by omega) x ⟨hx.1, hx.2⟩
      have hm6 := hSp6.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)
      have hm5 := hSp5.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; rw [hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
      have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
      have hm3 := hSp3.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)] at hin; have : (116 : UInt64).toNat = 116 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega)
      exact hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3)))
    rw [hEq, h2, u64_add_0, readU32_writeU32_same]
  have hOwnPtr : memReadU64 s7.mem (s.stackSp - 224 + 56 + 32) = AccountView.ownerPtr pdaAcc := by
    rw [memReadU64_eq_readU64]
    have h88 : (s.stackSp - 224 + 56 + 32).toNat = (s.stackSp - 224).toNat + 88 := by
      rw [u64_add_assoc, show (56 : UInt64) + 32 = 88 from rfl, hBufOff 88 (by decide)]; rfl
    rw [readU64_eq_of_memEqRange (by omega) (fun x hx =>
      (hEq76 (s.stackSp - 224 + 56 + 32) 8 (by omega) x ⟨hx.1, hx.2⟩).trans
      (hSp6.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)))]
    exact hSp5.2.2.2.2.2.2.2.2.1
  have hInfos1 : inv.infos =
      [{ infoPtr := s.stackSp - 224 + 56,
         keyPtr := memReadU64 s7.mem (s.stackSp - 224 + 56),
         lamportsPtr := memReadU64 s7.mem (s.stackSp - 224 + 56 + 8),
         dataLen := memReadU64 s7.mem (s.stackSp - 224 + 56 + 16),
         dataPtr := memReadU64 s7.mem (s.stackSp - 224 + 56 + 24),
         ownerPtr := AccountView.ownerPtr pdaAcc,
         isSigner := s7.mem (s.stackSp - 224 + 56 + 48) != 0,
         isWritable := s7.mem (s.stackSp - 224 + 56 + 49) != 0 }] := by
    unfold inv decodeCpiInvocation; dsimp only
    rw [show (1 : UInt64).toNat = 1 from rfl, decodeCpiInfos_1, hOwnPtr]
  refine ⟨by rw [hCpi8, hCpi7], by rw [hCall8, hCall7], by rw [hStack8, hSp7Eq], ?_⟩
  intro x hxLo hxOut
  rw [hMem8 x]
  suffices hProp : propMem x = s7.mem x by rw [hProp]; split <;> exact hAccPre x hxLo
  change defaultCpiHandler s7.mem inv = (0, propMem) at hPropCall
  unfold defaultCpiHandler at hPropCall
  have hSysT : ((memReadU64 s7.mem inv.progKeyPtr ||| memReadU64 s7.mem (inv.progKeyPtr + 8) |||
      memReadU64 s7.mem (inv.progKeyPtr + 16) ||| memReadU64 s7.mem (inv.progKeyPtr + 24)) == 0) = true := hInvSys
  simp only [hSysT, hInvDLen, hOp1, hInfos1, ↓reduceIte,
    show ¬ ((36 : UInt64) < 4) by decide, show ¬ ((36 : UInt64) < 36) by decide,
    show ((1 : UInt32) == 2) = false by decide, show ((1 : UInt32) == 8) = false by decide,
    show ((1 : UInt32) == 1) = true by decide, Bool.false_eq_true] at hPropCall
  split at hPropCall
  · injection hPropCall with _ hm; rw [← hm]
  · split at hPropCall
    · cases hPropCall
    · injection hPropCall with _ hm; rw [← hm]
      have hOwNW : (AccountView.ownerPtr pdaAcc).toNat + 32 ≤ 2 ^ 64 := by
        change (pdaAcc + 40).toNat + 32 ≤ 2 ^ 64
        rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; have : (40 : UInt64).toNat = 40 := rfl; omega
      exact memCopyBytes_outside s7.mem (AccountView.ownerPtr pdaAcc) (inv.dataPtr + 4) x 32 hOwNW hxOut

/-- Helper: `tokenInitializeAccount3` under `defaultCpiHandler` requires `acc` uninitialized (`state == 0`)
    and ONLY modifies `[dataPtr acc, +165)` above `ACC_MEM_LO`! -/
theorem defaultCpi_tokenInitializeAccount3_ok
    (tokProg acc mint : AccountView) (ownerKeyPtr : Ptr) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId)
    (hTokLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr tokProg).toNat)
    (hTokNW : (AccountView.keyPtr tokProg).toNat + 32 ≤ 2 ^ 64)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat)
    (hAccNW : acc.toNat + 88 + 165 ≤ 2 ^ 64)
    (h : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp = s.stackSp - 224 ∧
    s.readU64 (acc + ABI.accDataLenOffset) = 165 ∧
    s.readU8 (AccountView.dataPtr acc + 108) = 0 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr acc) 165 x →
      s'.mem x = s.mem x) := by
  unfold CPI.tokenInitializeAccount3 at h
  have hAlign224 : ((224 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 224 := by decide
  obtain ⟨buf, s1, hAlloc, h⟩ := bind_ok_elim h
  unfold stackAlloc rawStackAlloc at hAlloc; dsimp only at hAlloc; rw [hAlign224] at hAlloc
  injection hAlloc with hBuf hs1; subst hBuf; subst hs1
  have hSub : (s.stackSp - 224).toNat = s.stackSp.toNat - 224 :=
    u64_sub_toNat_noWrap (by have : (224 : UInt64).toNat = 224 := rfl; omega)
  have hHi224 : (s.stackSp - 224).toNat + 224 ≤ STACK_MEM_HI.toNat := by omega
  have hNW224 : (s.stackSp - 224).toNat + 224 < 2 ^ 64 := by
    have hSM : STACK_MEM_HI.toNat + 224 < 2 ^ 64 := by decide
    omega
  have hAccLoB : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hBufOff : ∀ c : UInt64, c.toNat ≤ 224 → (s.stackSp - 224 + c).toNat = (s.stackSp - 224).toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [storeU8_ok_iff] at h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h
  have hSp3 := pubkeyCopy_frame (s.stackSp - 224 + 184 + 1) ownerKeyPtr s2 s3
    (by rw [u64_add_assoc, show (184 : UInt64) + 1 = 185 from rfl, hBufOff 185 (by decide)]; have : (185 : UInt64).toNat = 185 := rfl; omega) h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h
  have hSp4 := writeMeta_ok_spec (s.stackSp - 224 + 40) acc 1 0 s3 s4 (by rw [hBufOff 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) h4
  obtain ⟨_, s5, h5, h⟩ := bind_ok_elim h
  have hSp5 := writeMeta_ok_spec (s.stackSp - 224 + 40 + 16) mint 0 0 s4 s5
    (by rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hBufOff 56 (by decide)]; have : (56 : UInt64).toNat = 56 := rfl; omega) h5
  obtain ⟨_, s6, h6, h⟩ := bind_ok_elim h
  have hSp6 := writeAccountInfo_ok_spec (s.stackSp - 224 + 72) acc s5 s6 (by rw [hBufOff 72 (by decide)]; have : (72 : UInt64).toNat = 72 := rfl; omega) h6
  obtain ⟨_, s7, h7, h⟩ := bind_ok_elim h
  have hSp7 := writeAccountInfo_ok_spec (s.stackSp - 224 + 72 + 56) mint s6 s7
    (by rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)]; have : (128 : UInt64).toNat = 128 := rfl; omega) h7
  obtain ⟨_, s8, h8, h⟩ := bind_ok_elim h
  have hSp8 := writeInstruction_ok_spec (s.stackSp - 224) (AccountView.keyPtr tokProg) (s.stackSp - 224 + 40) 2 (s.stackSp - 224 + 184) 33 s7 s8 (by omega) h8
  obtain ⟨rc, s9, h9, hReq⟩ := bind_ok_elim h
  have hRc : rc = 0 ∧ s' = s9 := by
    unfold SolanaM.require SolanaM.fail at hReq
    split at hReq
    · next hc => cases hReq; exact ⟨beq_iff_eq.mp hc, rfl⟩
    · cases hReq
  rcases hRc with ⟨rfl, rfl⟩
  have hAccPre : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s8.mem x = s.mem x := by
    intro x hx
    have hm8 := hSp8.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)
    have hm7 := hSp7.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)] at hin; have : (128 : UInt64).toNat = 128 := rfl; omega)
    have hm6 := hSp6.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 72 (by decide)] at hin; have : (72 : UInt64).toNat = 72 := rfl; omega)
    have hm5 := hSp5.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
    have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hm3 := hSp3.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (184 : UInt64) + 1 = 185 from rfl, hBufOff 185 (by decide)] at hin; have : (185 : UInt64).toNat = 185 := rfl; omega)
    have hm2 : s2.mem x = s.mem x := by
      rw [h2, u64_add_0]; exact mem_writeU8_ne _ _ x 18 (fun heq => by subst heq; rw [hBufOff 184 (by decide)] at hx; have : (184 : UInt64).toNat = 184 := rfl; omega)
    exact hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2)))))
  have hCpi8 : s8.cpiHandler = defaultCpiHandler := by
    rw [hSp8.2.1, hSp7.2.1, hSp6.2.1, hSp5.2.1, hSp4.2.1, hSp3.2.1, h2]; exact hCpi
  have hCall8 : s8.callerProgramId = s.callerProgramId := by
    rw [hSp8.2.2.1, hSp7.2.2.1, hSp6.2.2.1, hSp5.2.2.1, hSp4.2.2.1, hSp3.2.2.1, h2]; rfl
  have hSp8Eq : s8.stackSp = s.stackSp - 224 := by
    rw [hSp8.1, hSp7.1, hSp6.1, hSp5.1, hSp4.1, hSp3.1, h2]; rfl
  obtain ⟨_, _, _, propMem, hPropCall, hStack9, hCpi9, hCall9, _, hMem9⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ h9
  rw [hCpi8] at hPropCall
  let inv := decodeCpiInvocation s8.mem (s.stackSp - 224) (s.stackSp - 224 + 72) 2 0 0
    s8.callerProgramId s8.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hSp8.2.2.2.2.1
  have hInvData : inv.dataPtr = s.stackSp - 224 + 184 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hSp8.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 33 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hSp8.2.2.2.2.2.2.2.2.1
  have hInvTok : isSplTokenV1Inv s8.mem inv := by
    have hTok8 : LeanSVM.Verify.readPubkey s8 (AccountView.keyPtr tokProg) = splTokenProgId := by
      rw [readPubkey_eq_of_memEqRange hTokNW (fun x hx => hAccPre x (by unfold inSpan at hx; omega))]
      exact hTokProg
    exact isSplTokenV1Inv_of_readPubkey s8 inv (by rw [hInvProg]; exact hTok8)
  have hOp18 : s8.mem inv.dataPtr = 18 := by
    rw [hInvData]
    have h184 := hBufOff 184 (by decide); have h184N : (184 : UInt64).toNat = 184 := rfl
    have hm8 := hSp8.2.2.2.2.2.2.2.2.2 (s.stackSp - 224 + 184) (fun hin => by unfold inSpanNat at hin; omega)
    have hm7 := hSp7.2.2.2.2.2.2.2.2.2.2.2 (s.stackSp - 224 + 184) (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)] at hin; have : (128 : UInt64).toNat = 128 := rfl; omega)
    have hm6 := hSp6.2.2.2.2.2.2.2.2.2.2.2 (s.stackSp - 224 + 184) (fun hin => by unfold inSpanNat at hin; rw [hBufOff 72 (by decide)] at hin; have : (72 : UInt64).toNat = 72 := rfl; omega)
    have hm5 := hSp5.2.2.2.2.2.2.2 (s.stackSp - 224 + 184) (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
    have hm4 := hSp4.2.2.2.2.2.2.2 (s.stackSp - 224 + 184) (fun hin => by unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hm3 := hSp3.2.2.2.2 (s.stackSp - 224 + 184) (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (184 : UInt64) + 1 = 185 from rfl, hBufOff 185 (by decide)] at hin; have : (185 : UInt64).toNat = 185 := rfl; omega)
    rw [hm8, hm7, hm6, hm5, hm4, hm3, h2, u64_add_0]
    unfold SvmState.writeU8; simp
  have hDPtr : memReadU64 s8.mem (s.stackSp - 224 + 72 + 24) = AccountView.dataPtr acc := by
    rw [memReadU64_eq_readU64]
    have h96 : (s.stackSp - 224 + 72 + 24).toNat = (s.stackSp - 224).toNat + 96 := by
      rw [u64_add_assoc, show (72 : UInt64) + 24 = 96 from rfl, hBufOff 96 (by decide)]; rfl
    rw [readU64_eq_of_memEqRange (by omega) (fun x hx =>
      (hSp8.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)).trans
      (hSp7.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)] at hin; have : (128 : UInt64).toNat = 128 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)))]
    exact hSp6.2.2.2.2.2.2.2.1
  have hInfos2 : inv.infos =
      [{ infoPtr := s.stackSp - 224 + 72,
         keyPtr := memReadU64 s8.mem (s.stackSp - 224 + 72),
         lamportsPtr := memReadU64 s8.mem (s.stackSp - 224 + 72 + 8),
         dataLen := memReadU64 s8.mem (s.stackSp - 224 + 72 + 16),
         dataPtr := AccountView.dataPtr acc,
         ownerPtr := memReadU64 s8.mem (s.stackSp - 224 + 72 + 32),
         isSigner := s8.mem (s.stackSp - 224 + 72 + 48) != 0,
         isWritable := s8.mem (s.stackSp - 224 + 72 + 49) != 0 },
       { infoPtr := s.stackSp - 224 + 72 + 56,
         keyPtr := memReadU64 s8.mem (s.stackSp - 224 + 72 + 56),
         lamportsPtr := memReadU64 s8.mem (s.stackSp - 224 + 72 + 56 + 8),
         dataLen := memReadU64 s8.mem (s.stackSp - 224 + 72 + 56 + 16),
         dataPtr := memReadU64 s8.mem (s.stackSp - 224 + 72 + 56 + 24),
         ownerPtr := memReadU64 s8.mem (s.stackSp - 224 + 72 + 56 + 32),
         isSigner := s8.mem (s.stackSp - 224 + 72 + 56 + 48) != 0,
         isWritable := s8.mem (s.stackSp - 224 + 72 + 56 + 49) != 0 }] := by
    unfold inv decodeCpiInvocation; dsimp only
    rw [show (2 : UInt64).toNat = 2 from rfl, decodeCpiInfos_2, decodeCpiInfos_1, hDPtr]
  have hInitOk := defaultCpiHandler_splInitializeAccount3_ok s8.mem propMem inv _ _ [] hInvTok
    (by rw [hInvDLen]; decide) hOp18 hInfos2 hPropCall
  have hDataNW : (AccountView.dataPtr acc).toNat + 165 ≤ 2 ^ 64 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]
    have : ABI.accDataOffset.toNat = 88 := rfl; omega
  have hSt0 : s.readU8 (AccountView.dataPtr acc + 108) = 0 := by
    have h1 := hInitOk.2.2.2.2.2.1
    have h108Lo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr acc + 108).toNat := by
      rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]
      unfold AccountView.dataPtr
      rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]
      have : ABI.accDataOffset.toNat = 88 := rfl; have : (108 : UInt64).toNat = 108 := rfl; omega
    unfold SvmState.readU8; rw [← hAccPre _ h108Lo]; exact h1
  have hLen165 : s.readU64 (acc + ABI.accDataLenOffset) = 165 := by
    have h1 : memReadU64 s8.mem (s.stackSp - 224 + 72 + 16) = 165 := hInitOk.2.2.2.1
    rw [memReadU64_eq_readU64] at h1
    have h88 : (s.stackSp - 224 + 72 + 16).toNat = (s.stackSp - 224).toNat + 88 := by
      rw [u64_add_assoc, show (72 : UInt64) + 16 = 88 from rfl, hBufOff 88 (by decide)]; rfl
    have hEq6 : s8.readU64 (s.stackSp - 224 + 72 + 16) = s6.readU64 (s.stackSp - 224 + 72 + 16) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        (hSp8.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)).trans
        (hSp7.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)] at hin; have : (128 : UInt64).toNat = 128 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))
    have h5S : s5.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset) := by
      have h80 : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 :=
        u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      exact readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx => by
        have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpan at hx; rw [h80] at hx; omega
        have hm5 := hSp5.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
        have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
        have hm3 := hSp3.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (184 : UInt64) + 1 = 185 from rfl, hBufOff 185 (by decide)] at hin; have : (185 : UInt64).toNat = 185 := rfl; omega)
        have hm2 : s2.mem x = s.mem x := by
          rw [h2, u64_add_0]; exact mem_writeU8_ne _ _ x 18 (fun heq => by subst heq; rw [hBufOff 184 (by decide)] at hxLo; have : (184 : UInt64).toNat = 184 := rfl; omega)
        exact hm5.trans (hm4.trans (hm3.trans hm2))
    rw [← h5S, ← hSp6.2.2.2.2.2.2.1, ← hEq6]; exact h1
  refine ⟨by rw [hCpi9, hCpi8], by rw [hCall9, hCall8], by rw [hStack9, hSp8Eq], hLen165, hSt0, ?_⟩
  intro x hxLo hxOut
  rw [hMem9 x]
  have hFrame := (hInitOk.2.2.2.2.2.2.2.2 hDataNW).2.2.2.2.2.2 x hxOut
  rw [hFrame]; split <;> exact hAccPre x hxLo

end Percolator.Verify.ChainDispatch
