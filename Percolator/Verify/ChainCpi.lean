/-
  Percolator.Verify.ChainCpi
  **Derived `serializeTx` / `commitTx` / `defaultCpiHandler` Bridge for Account-Database `ChainStep`**:

  Bridges `LeanSVM.Verify`'s persistent Account-Database world (`Chain`, `serializeTx`, `commitTx`,
  `defaultCpiHandler`, `ChainStep`) directly to Percolator's compiled `CPI` helpers and account reads,
  with **ZERO** assumed CPI runtime laws (`SplTokenV1RuntimeLaw`, `PdaSeedUniqueLaw`,
  `InitDexCpiRuntimeLaw`, `AgaveMatcherCpiLaw`) and **ZERO** `hTargetCommit` assumptions:
    1. `AgaveTxBounds`, `commitTx_writable_slot`, `serializeTx_slot_reads_eq`,
       `readChainAcctFromSlot_reads_eq`, `serializeTx_accInTx_slot`.
    2. `defaultCpi_tokenTransferChecked_ok` & `defaultCpi_tokenTransferCheckedSigned_ok`:
       Derives SPL Token v1 `TransferChecked` balance conservation, non-native frame, authorization,
       AND bounded fixed-target PDA seed uniqueness (`keySeed = df.dexKey`) directly from
       `LeanSVM.Verify.defaultCpiHandler_splTransferChecked_ok` + `tcb.vaultPdaBoundedUnique` +
       `offCurve_not_in_signers`!
    3. `defaultCpi_systemTransfer_ok`, `defaultCpi_systemAllocateSigned_ok`,
       `defaultCpi_systemAssignSigned_ok`, `defaultCpi_tokenInitializeAccount3_ok`:
       Derives System & SPL `InitializeAccount3` frames directly from `LeanSVM.Verify`!
    4. `defaultCpi_cpiCallMatcher_fails_of_op23`:
       Proves `Op 23 (TradeWithMatcher)`'s `cpiCallMatcher` cannot succeed under `defaultCpiHandler`
       (since `reqBuf[0] = 2`, `reqBuf[1] = k ∈ [1..8]`), while `sysInvokeSignedC_preserves_foreign_account_data`
       already proves unconditional foreign-account isolation under ANY external matcher `cpiHandler`!

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions

namespace Percolator.Verify.ChainCpi

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: `AgaveTxBounds`, `commitTx_writable_slot`, & SERIALIZATION BRIDGES
    =========================================================================== -/

/-- Exact Agave sBPF v1 transaction input-buffer serialization bounds (the 3 hypotheses of
    `LeanSVM.Verify.serializeTx_valid_input`: ≤ 255 accounts, no per-account stride wrap,
    no total input-buffer wrap above `ACC_MEM_LO`). -/
def AgaveTxBounds (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Prop :=
  metas.length ≤ 255 ∧
  (∀ m ∈ metas, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64) ∧
  ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64

/-- Little-endian `UInt16` read from a `ByteArray` at byte offset `off`. -/
def byteArrayReadU16 (ba : ByteArray) (off : Nat) : UInt16 :=
  (byteArrayRead ba off).toUInt16 ||| ((byteArrayRead ba (off + 1)).toUInt16 <<< 8)

private theorem findKeyIdx_none_iff {k : Pubkey} {xs : List Pubkey} :
    findKeyIdx k xs = none ↔ k ∉ xs := by
  induction xs with
  | nil => simp [findKeyIdx]
  | cons x rest ih =>
    unfold findKeyIdx
    by_cases hx : x = k
    · subst hx; simp
    · have hne : (x == k) = false := beq_false_of_ne hx
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff, ih,
        List.mem_cons, not_or]
      exact ⟨fun h => ⟨Ne.symm hx, h⟩, fun h => h.2⟩

/-- First non-duplicate key uniqueness for `txAccSpecsAux`: if `specs[j].isDup = false`,
    then `ms[j].key` does not appear in `seenRev` or any earlier index `< j` in `ms`! -/
private theorem txAccSpecsAux_nonDup_all (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta) (j : Nat) (hj : j < ms.length),
      let specs := txAccSpecsAux c allMetas signers seenRev ms
      let spec := specs[j]'(by rw [txAccSpecsAux_length c allMetas signers ms seenRev]; exact hj)
      spec.isDup = false →
        (ms[j]'hj).key ∉ seenRev ∧
        (∀ i : Nat, (hi : i < j) → (ms[i]'(Nat.lt_trans hi hj)).key ≠ (ms[j]'hj).key) ∧
        spec.key = (ms[j]'hj).key ∧
        spec.owner = (c.acctOrEmpty (ms[j]'hj).key).owner ∧
        spec.isSigner = (if signers.contains (ms[j]'hj).key then 1 else 0) ∧
        spec.isWritable = (if metaIsWritable allMetas (ms[j]'hj).key then 1 else 0) ∧
        spec.isExecutable = (if (c.acctOrEmpty (ms[j]'hj).key).executable then 1 else 0) ∧
        spec.dataLen = UInt64.ofNat (c.acctOrEmpty (ms[j]'hj).key).data.size := by
  intro seenRev ms
  induction ms generalizing seenRev with
  | nil => intro j hj; simp at hj
  | cons m rest ih =>
    intro j hj
    cases j with
    | zero =>
      dsimp only [txAccSpecsAux, List.getElem_cons_zero]
      cases hf : findKeyIdx m.key seenRev.reverse with
      | some _ => intro h; cases h
      | none =>
        intro _
        have hNotRev : m.key ∉ seenRev.reverse := findKeyIdx_none_iff.mp hf
        refine ⟨fun hm => hNotRev (List.mem_reverse.mpr hm),
          fun i hi => absurd hi (Nat.not_lt_zero i),
          rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ j' =>
      have hj' : j' < rest.length := by simpa using hj
      dsimp only [txAccSpecsAux, List.getElem_cons_succ]
      intro hnd
      have hRec := ih (m.key :: seenRev) j' hj' hnd
      refine ⟨fun hm => hRec.1 (List.mem_cons_of_mem m.key hm), ?_, hRec.2.2⟩
      intro i hi
      cases i with
      | zero =>
        intro heq
        exact hRec.1 (List.mem_cons.mpr (Or.inl heq.symm))
      | succ i' =>
        exact hRec.2.1 i' (Nat.lt_of_succ_lt_succ hi)

private theorem txAccSpecsAux_nonDup_lamports (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta) (j : Nat) (hj : j < ms.length),
      let specs := txAccSpecsAux c allMetas signers seenRev ms
      let spec := specs[j]'(by rw [txAccSpecsAux_length c allMetas signers ms seenRev]; exact hj)
      spec.isDup = false →
      spec.lamports = (c.acctOrEmpty (ms[j]'hj).key).lamports := by
  intro seenRev ms
  induction ms generalizing seenRev with
  | nil => intro j hj; simp at hj
  | cons m rest ih =>
    intro j hj
    cases j with
    | zero =>
      dsimp only [txAccSpecsAux, List.getElem_cons_zero]
      cases hf : findKeyIdx m.key seenRev.reverse with
      | some _ => intro h; cases h
      | none => intro _; rfl
    | succ j' =>
      exact ih (m.key :: seenRev) j' (by simpa using hj)

/-- Exact field values of a non-duplicate slot in `txAccSpecs c metas signers`. -/
theorem txAccSpecs_nonDup_fields (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let spec := (txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)
    let acct := c.acctOrEmpty (metas[j]'hj).key
    spec.key = (metas[j]'hj).key ∧
    spec.owner = acct.owner ∧
    spec.lamports = acct.lamports ∧
    spec.dataLen = UInt64.ofNat acct.data.size := by
  have h := txAccSpecsAux_nonDup_all c metas signers [] metas j hj hnd
  have hl := txAccSpecsAux_nonDup_lamports c metas signers [] metas j hj hnd
  exact ⟨h.2.2.1, h.2.2.2.1, hl, h.2.2.2.2.2.2.2⟩

/-- Distinct non-duplicate indices in `txAccSpecs` have strictly distinct keys! -/
theorem txAccSpecs_nonDup_key_ne (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    (metas[i]'hi).key ≠ (metas[j]'hj).key := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact (txAccSpecsAux_nonDup_all c metas signers [] metas j hj hndj).2.1 i hlt
  · exact Ne.symm ((txAccSpecsAux_nonDup_all c metas signers [] metas i hi hndi).2.1 j hgt)

/-- Every key appearing in `metas` has a unique first non-duplicate index `j < metas.length`! -/
private theorem txAccSpecsAux_exists_first (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey)
    (k : Pubkey) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta),
      k ∉ seenRev →
      (∃ m ∈ ms, m.key = k) →
      ∃ (j : Nat) (hj : j < ms.length),
        (ms[j]'hj).key = k ∧
        ((txAccSpecsAux c allMetas signers seenRev ms)[j]'(by rw [txAccSpecsAux_length]; exact hj)).isDup = false := by
  intro seenRev ms
  induction ms generalizing seenRev with
  | nil => intro _ ⟨_, hm, _⟩; cases hm
  | cons m rest ih =>
    intro hNotSeen hEx
    by_cases hmk : m.key = k
    · refine ⟨0, Nat.zero_lt_succ _, hmk, ?_⟩
      dsimp only [txAccSpecsAux, List.getElem_cons_zero]
      have hNone : findKeyIdx m.key seenRev.reverse = none :=
        findKeyIdx_none_iff.mpr (fun hm => hNotSeen (hmk ▸ List.mem_reverse.mp hm))
      rw [hNone]; rfl
    · have hExRest : ∃ m' ∈ rest, m'.key = k := by
        obtain ⟨m', hm', hk⟩ := hEx
        rcases List.mem_cons.mp hm' with rfl | hmem
        · exact absurd hk hmk
        · exact ⟨m', hmem, hk⟩
      have hNotSeen' : k ∉ m.key :: seenRev := by
        intro hm; rcases List.mem_cons.mp hm with hEq | hIn
        · exact hmk hEq.symm
        · exact hNotSeen hIn
      obtain ⟨j', hj', hkj', hnd'⟩ := ih (m.key :: seenRev) hNotSeen' hExRest
      exact ⟨j' + 1, Nat.succ_lt_succ hj', hkj', hnd'⟩

/-- `commitAcctsGo` preserves `acc k` whenever every remaining `(m, spec)` with `m.key = k`
    has `spec.isDup = true`. -/
private theorem commitAcctsGo_eq_of_all_dup (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec)
    (sPost : SvmState) (k : Pubkey) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct)
      (hlen : ms.length = ss.length),
      (∀ (j : Nat) (hj : j < ms.length), (ms[j]'hj).key = k → (ss[j]'(by omega)).isDup = true) →
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc k = acc k := by
  intro idx ms
  induction ms generalizing idx with
  | nil => intro ss acc _ _; rfl
  | cons m ms' ih =>
    intro ss acc hlen hall
    cases ss with
    | nil => simp at hlen
    | cons sp ss' =>
      unfold commitAcctsGo
      have hlen' : ms'.length = ss'.length := by simpa using hlen
      rw [ih (idx + 1) ss' _ hlen' (fun j hj hk => hall (j + 1) (Nat.succ_lt_succ hj) hk)]
      by_cases hkm : k = m.key
      · subst hkm
        have hdup : sp.isDup = true := hall 0 (Nat.zero_lt_succ _) rfl
        simp [hdup]
      · split
        · dsimp only; simp [beq_false_of_ne hkm]
        · rfl

/-- Helper for `commitAcctsGo` at the unique non-duplicate occurrence of writable key `k`. -/
private theorem commitAcctsGo_writable_at (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec)
    (sPost : SvmState) (k : Pubkey) (hw : metaIsWritable allMetas k = true) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct) (j : Nat) (hj : j < ms.length)
      (hlen : ms.length = ss.length),
      (ms[j]'hj).key = k →
      (ss[j]'(by omega)).isDup = false →
      (∀ (i : Nat) (hi : i < ms.length), i ≠ j → (ms[i]'hi).key = k → (ss[i]'(by omega)).isDup = true) →
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc k =
        some (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO allSpecs (idx + j))
          ((ss[j]'(by omega)).isExecutable != 0)) := by
  intro idx ms
  induction ms generalizing idx with
  | nil => intro _ _ j hj; simp at hj
  | cons m ms' ih =>
    intro ss acc j hj hlen hkj hndj hall
    cases ss with
    | nil => simp at hlen
    | cons sp ss' =>
      have hlen' : ms'.length = ss'.length := by simpa using hlen
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hkj hndj ⊢
        subst hkj
        unfold commitAcctsGo
        have hAfter := commitAcctsGo_eq_of_all_dup allMetas allSpecs sPost m.key (idx + 1) ms' ss'
          (if metaIsWritable allMetas m.key && !sp.isDup then
            fun k' => if k' == m.key then
              some (readChainAcctFromSlot sPost m.key (accPtr ACC_MEM_LO allSpecs idx) (sp.isExecutable != 0))
            else acc k'
           else acc) hlen'
          (fun i hi hki => hall (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_ne_zero i) hki)
        rw [hAfter]
        simp [hw, hndj]
      | succ j' =>
        have hj' : j' < ms'.length := Nat.lt_of_succ_lt_succ hj
        unfold commitAcctsGo
        have hRec := ih (idx + 1) ss'
          (if metaIsWritable allMetas m.key && !sp.isDup then
            fun k' => if k' == m.key then
              some (readChainAcctFromSlot sPost m.key (accPtr ACC_MEM_LO allSpecs idx) (sp.isExecutable != 0))
            else acc k'
           else acc)
          j' hj' hlen' hkj hndj
          (fun i hi hne hki => hall (i + 1) (Nat.succ_lt_succ hi) (fun h => hne (Nat.succ.inj h)) hki)
        rw [show idx + 1 + j' = idx + (j' + 1) by omega] at hRec
        exact hRec

/-- **WRITABLE COMMIT CHARACTERIZATION (`commitTx_writable_slot`)**:
    For ANY writable account `k` (`metaIsWritable metas k = true`), there is a unique first
    non-duplicate slot `j < metas.length` with `metas[j].key = k` and `specs[j].isDup = false`,
    and `commitTx` writes `readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO specs j) exec` to `k`! -/
theorem commitTx_writable_slot (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) {k : Pubkey} (hw : metaIsWritable metas k = true) :
    ∃ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k ∧
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false ∧
      (commitTx c metas signers sPost).accts k =
        some (readChainAcctFromSlot sPost k
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
          (c.acctOrEmpty k).executable) := by
  have hEx : ∃ m ∈ metas, m.key = k := by
    unfold metaIsWritable at hw
    rcases List.any_eq_true.mp hw with ⟨m, hm, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨m, hm, hcond.1⟩
  obtain ⟨j, hj, hkj, hndj⟩ := txAccSpecsAux_exists_first c metas signers k [] metas (by simp) hEx
  have hLenEq : metas.length = (txAccSpecs c metas signers).length := (txAccSpecs_length c metas signers).symm
  have hAllOtherDup : ∀ (i : Nat) (hi : i < metas.length), i ≠ j → (metas[i]'hi).key = k →
      ((txAccSpecs c metas signers)[i]'(by omega)).isDup = true := by
    intro i hi hne hki
    cases hdi : ((txAccSpecs c metas signers)[i]'(by omega)).isDup with
    | true => rfl
    | false =>
      exact absurd (hki.trans hkj.symm)
        (txAccSpecs_nonDup_key_ne c metas signers hi hj hne hdi hndj)
  have hExec : (((txAccSpecs c metas signers)[j]'(by omega)).isExecutable != 0) =
      (c.acctOrEmpty k).executable := by
    have hF := (txAccSpecsAux_nonDup_all c metas signers [] metas j hj hndj).2.2.2.2.2.2.1
    rw [hkj] at hF
    change (((txAccSpecsAux c metas signers [] metas)[j]'(by rw [txAccSpecsAux_length]; exact hj)).isExecutable != 0) = _
    rw [hF]
    cases (c.acctOrEmpty k).executable <;> rfl
  refine ⟨j, hj, hkj, hndj, ?_⟩
  unfold commitTx; dsimp only
  have hAt := commitAcctsGo_writable_at metas (txAccSpecs c metas signers) sPost k hw 0 metas
    (txAccSpecs c metas signers) c.accts j hj hLenEq hkj hndj hAllOtherDup
  rw [Nat.zero_add, hExec] at hAt
  exact hAt

/-- `readByteArray` preserves exact length `len`. -/
theorem readByteArray_size (s : SvmState) (base : Ptr) (len : Nat) :
    (readByteArray s base len).size = len := by
  unfold readByteArray; simp [ByteArray.size]

/-- Reading a `UInt16` at byte offset `off` from `readByteArray s base len` equals `s.readU16 (base + off)`. -/
theorem byteArrayReadU16_readByteArray (s : SvmState) (base : Ptr) (len off : Nat)
    (hlen : off + 2 ≤ len) (hNW : base.toNat + off + 2 ≤ 2 ^ 64) :
    byteArrayReadU16 (readByteArray s base len) off = s.readU16 (base + UInt64.ofNat off) := by
  have hAdd1 : base + UInt64.ofNat (off + 1) = base + UInt64.ofNat off + 1 := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by omega),
        u64_add_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; exact (by have : (1 : UInt64).toNat = 1 := rfl; omega)),
        u64_add_ofNat_toNat_noWrap (by omega)]
    have : (1 : UInt64).toNat = 1 := rfl; omega
  have h0 := byteArrayRead_readByteArray s base len off (by omega)
  have h1 := byteArrayRead_readByteArray s base len (off + 1) (by omega)
  unfold byteArrayReadU16 SvmState.readU16
  rw [h0, h1, hAdd1]

/-- Reading a `UInt32` at byte offset `off` from `readByteArray s base len` equals `s.readU32 (base + off)`. -/
theorem byteArrayReadU32_readByteArray (s : SvmState) (base : Ptr) (len off : Nat)
    (hlen : off + 4 ≤ len) (hNW : base.toNat + off + 4 ≤ 2 ^ 64) :
    byteArrayReadU32 (readByteArray s base len) off = s.readU32 (base + UInt64.ofNat off) := by
  have hAdd : ∀ c : Nat, c < 4 → base + UInt64.ofNat (off + c) = base + UInt64.ofNat off + UInt64.ofNat c := by
    intro c hc
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by omega),
        u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
        u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have h0 := byteArrayRead_readByteArray s base len off (by omega)
  have h1 := byteArrayRead_readByteArray s base len (off + 1) (by omega)
  have h2 := byteArrayRead_readByteArray s base len (off + 2) (by omega)
  have h3 := byteArrayRead_readByteArray s base len (off + 3) (by omega)
  unfold byteArrayReadU32 SvmState.readU32
  rw [h0, h1, h2, h3, hAdd 1 (by decide), hAdd 2 (by decide), hAdd 3 (by decide)]
  rfl

/-- Reading a `Pubkey` at byte offset `off` from `readByteArray s base len` equals `readPubkey s (base + off)`. -/
theorem byteArrayReadPubkey_readByteArray (s : SvmState) (base : Ptr) (len off : Nat)
    (hlen : off + 32 ≤ len) (hNW : base.toNat + off + 32 ≤ 2 ^ 64) :
    byteArrayReadPubkey (readByteArray s base len) off = readPubkey s (base + UInt64.ofNat off) := by
  have hAdd : ∀ c : Nat, c ≤ 24 → base + UInt64.ofNat (off + c) = base + UInt64.ofNat off + UInt64.ofNat c := by
    intro c hc
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by omega),
        u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
        u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  unfold byteArrayReadPubkey readPubkey
  rw [byteArrayReadU64_readByteArray s base len off (by omega) (by omega),
      byteArrayReadU64_readByteArray s base len (off + 8) (by omega) (by omega),
      byteArrayReadU64_readByteArray s base len (off + 16) (by omega) (by omega),
      byteArrayReadU64_readByteArray s base len (off + 24) (by omega) (by omega),
      hAdd 8 (by decide), hAdd 16 (by decide), hAdd 24 (by decide)]
  rfl

/-- Pre-tx serialized data reads (`readU16`/`readU32`/`readU64`/`readPubkey`) at non-dup slot `k`
    equal the persistent `ChainAcct.data` reads! -/
theorem serializeTx_readU16 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {k : Nat} (hk : k < metas.length)
    (hnd : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
    {off : Nat} (hoff : off + 2 ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    let dp := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)
    (serializeTx c metas signers ix progId).readU16 (dp + UInt64.ofNat off) =
      byteArrayReadU16 (c.acctOrEmpty (metas[k]'hk).key).data off := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hk' : k < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hk
  have hTot := accOffsetNat_add_stride_le_total hk'
  have hFields := txAccSpecsAux_nonDup_all c metas signers [] metas k hk hnd
  have hDsz := hB.2.1 (metas[k]'hk) (List.getElem_mem hk)
  have hDlenNat : ((txAccSpecs c metas signers)[k]'hk').dataLen.toNat =
      (c.acctOrEmpty (metas[k]'hk).key).data.size := by
    change ((txAccSpecsAux c metas signers [] metas)[k]'(by rw [txAccSpecsAux_length]; exact hk)).dataLen.toNat = _
    rw [hFields.2.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hStrBd := accStride_bounds ((txAccSpecs c metas signers)[k]'hk').dataLen (by rw [hDlenNat]; exact hDsz)
  have hStrEq : ((txAccSpecs c metas signers)[k]'hk').stride =
      (((txAccSpecs c metas signers)[k]'hk').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hnd]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; have := hB.2.2; omega), h8]
  have hPk : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) k := by
    unfold accPtr; rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; have := hB.2.2; omega), hLo8]
  have hDp : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k).toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by rw [hPk, h88]; have := hB.2.2; rw [hStrEq] at hTot; omega), h88]
  have hAdd1 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + UInt64.ofNat off + 1 =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + UInt64.ofNat (off + 1) := by
    apply UInt64.toNat_inj.mp
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [u64_add_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by rw [hDp, hPk]; have := hB.2.2; rw [hStrEq] at hTot; omega), hDp, hPk, h1]; have := hB.2.2; rw [hStrEq] at hTot; omega),
        u64_add_ofNat_toNat_noWrap (by rw [hDp, hPk]; have := hB.2.2; rw [hStrEq] at hTot; omega),
        u64_add_ofNat_toNat_noWrap (by rw [hDp, hPk]; have := hB.2.2; rw [hStrEq] at hTot; omega), h1]
    omega
  have hb0 := serializeTx_data_byte c metas signers ix progId hB.2.1 hB.2.2 hk hnd (i := off) (by omega)
  have hb1 := serializeTx_data_byte c metas signers ix progId hB.2.1 hB.2.2 hk hnd (i := off + 1) (by omega)
  dsimp only; unfold SvmState.readU16 byteArrayReadU16
  rw [hAdd1, hb0, hb1]

theorem serializeTx_readU32 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {k : Nat} (hk : k < metas.length)
    (hnd : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
    {off : Nat} (hoff : off + 4 ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    let dp := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)
    (serializeTx c metas signers ix progId).readU32 (dp + UInt64.ofNat off) =
      byteArrayReadU32 (c.acctOrEmpty (metas[k]'hk).key).data off := by
  have hk' : k < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hk
  have hTot := accOffsetNat_add_stride_le_total hk'
  have hFields := txAccSpecsAux_nonDup_all c metas signers [] metas k hk hnd
  have hDsz := hB.2.1 (metas[k]'hk) (List.getElem_mem hk)
  have hDlenNat : ((txAccSpecs c metas signers)[k]'hk').dataLen.toNat =
      (c.acctOrEmpty (metas[k]'hk).key).data.size := by
    change ((txAccSpecsAux c metas signers [] metas)[k]'(by rw [txAccSpecsAux_length]; exact hk)).dataLen.toNat = _
    rw [hFields.2.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hStrBd := accStride_bounds ((txAccSpecs c metas signers)[k]'hk').dataLen (by rw [hDlenNat]; exact hDsz)
  have hStrEq : ((txAccSpecs c metas signers)[k]'hk').stride =
      (((txAccSpecs c metas signers)[k]'hk').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hnd]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; have := hB.2.2; omega), h8]
  have hPk : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) k := by
    unfold accPtr; rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; have := hB.2.2; omega), hLo8]
  have hDp : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k).toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by rw [hPk, h88]; have := hB.2.2; rw [hStrEq] at hTot; omega), h88]
  have hAdd : ∀ i : Nat, i < 4 →
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + UInt64.ofNat off + UInt64.ofNat i =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + UInt64.ofNat (off + i) := by
    intro i hi
    apply UInt64.toNat_inj.mp
    have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)).toNat + off + 4 ≤ 2 ^ 64 := by
      rw [hDp, hPk]; have := hB.2.2; rw [hStrEq] at hTot; omega
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
        u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hb0 := serializeTx_data_byte c metas signers ix progId hB.2.1 hB.2.2 hk hnd (i := off) (by omega)
  have hb1 := serializeTx_data_byte c metas signers ix progId hB.2.1 hB.2.2 hk hnd (i := off + 1) (by omega)
  have hb2 := serializeTx_data_byte c metas signers ix progId hB.2.1 hB.2.2 hk hnd (i := off + 2) (by omega)
  have hb3 := serializeTx_data_byte c metas signers ix progId hB.2.1 hB.2.2 hk hnd (i := off + 3) (by omega)
  dsimp only; unfold SvmState.readU32 byteArrayReadU32
  rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl,
      show (2 : UInt64) = UInt64.ofNat 2 from rfl,
      show (3 : UInt64) = UInt64.ofNat 3 from rfl,
      hAdd 1 (by decide), hAdd 2 (by decide), hAdd 3 (by decide), hb0, hb1, hb2, hb3]

theorem serializeTx_readU64 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {k : Nat} (hk : k < metas.length)
    (hnd : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
    {off : Nat} (hoff : off + 8 ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    let dp := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)
    (serializeTx c metas signers ix progId).readU64 (dp + UInt64.ofNat off) =
      byteArrayReadU64 (c.acctOrEmpty (metas[k]'hk).key).data off := by
  have hk' : k < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hk
  have hTot := accOffsetNat_add_stride_le_total hk'
  have hFields := txAccSpecsAux_nonDup_all c metas signers [] metas k hk hnd
  have hDsz := hB.2.1 (metas[k]'hk) (List.getElem_mem hk)
  have hDlenNat : ((txAccSpecs c metas signers)[k]'hk').dataLen.toNat =
      (c.acctOrEmpty (metas[k]'hk).key).data.size := by
    change ((txAccSpecsAux c metas signers [] metas)[k]'(by rw [txAccSpecsAux_length]; exact hk)).dataLen.toNat = _
    rw [hFields.2.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hStrBd := accStride_bounds ((txAccSpecs c metas signers)[k]'hk').dataLen (by rw [hDlenNat]; exact hDsz)
  have hStrEq : ((txAccSpecs c metas signers)[k]'hk').stride =
      (((txAccSpecs c metas signers)[k]'hk').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hnd]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; have := hB.2.2; omega), h8]
  have hPk : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) k := by
    unfold accPtr; rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; have := hB.2.2; omega), hLo8]
  have hDp : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k).toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by rw [hPk, h88]; have := hB.2.2; rw [hStrEq] at hTot; omega), h88]
  have hAdd4 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + UInt64.ofNat off + 4 =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + UInt64.ofNat (off + 4) := by
    apply UInt64.toNat_inj.mp
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)).toNat + off + 8 ≤ 2 ^ 64 := by
      rw [hDp, hPk]; have := hB.2.2; rw [hStrEq] at hTot; omega
    rw [u64_add_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega), h4]; omega),
        u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega), h4]
    omega
  dsimp only; unfold SvmState.readU64 byteArrayReadU64
  rw [hAdd4,
      serializeTx_readU32 c metas signers ix progId hB hk hnd (off := off) (by omega),
      serializeTx_readU32 c metas signers ix progId hB hk hnd (off := off + 4) (by omega)]

theorem serializeTx_readPubkey (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {k : Nat} (hk : k < metas.length)
    (hnd : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
    {off : Nat} (hoff : off + 32 ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    let dp := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)
    readPubkey (serializeTx c metas signers ix progId) (dp + UInt64.ofNat off) =
      byteArrayReadPubkey (c.acctOrEmpty (metas[k]'hk).key).data off := by
  have hk' : k < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hk
  have hTot := accOffsetNat_add_stride_le_total hk'
  have hFields := txAccSpecsAux_nonDup_all c metas signers [] metas k hk hnd
  have hDsz := hB.2.1 (metas[k]'hk) (List.getElem_mem hk)
  have hDlenNat : ((txAccSpecs c metas signers)[k]'hk').dataLen.toNat =
      (c.acctOrEmpty (metas[k]'hk).key).data.size := by
    change ((txAccSpecsAux c metas signers [] metas)[k]'(by rw [txAccSpecsAux_length]; exact hk)).dataLen.toNat = _
    rw [hFields.2.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hStrBd := accStride_bounds ((txAccSpecs c metas signers)[k]'hk').dataLen (by rw [hDlenNat]; exact hDsz)
  have hStrEq : ((txAccSpecs c metas signers)[k]'hk').stride =
      (((txAccSpecs c metas signers)[k]'hk').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hnd]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; have := hB.2.2; omega), h8]
  have hPk : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) k := by
    unfold accPtr; rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; have := hB.2.2; omega), hLo8]
  have hDp : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k).toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by rw [hPk, h88]; have := hB.2.2; rw [hStrEq] at hTot; omega), h88]
  have hAdd : ∀ i : Nat, i ≤ 24 →
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + UInt64.ofNat off + UInt64.ofNat i =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + UInt64.ofNat (off + i) := by
    intro i hi
    apply UInt64.toNat_inj.mp
    have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)).toNat + off + 32 ≤ 2 ^ 64 := by
      rw [hDp, hPk]; have := hB.2.2; rw [hStrEq] at hTot; omega
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
        u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  dsimp only; unfold readPubkey byteArrayReadPubkey
  rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl,
      show (16 : UInt64) = UInt64.ofNat 16 from rfl,
      show (24 : UInt64) = UInt64.ofNat 24 from rfl,
      hAdd 8 (by decide), hAdd 16 (by decide), hAdd 24 (by decide),
      serializeTx_readU64 c metas signers ix progId hB hk hnd (off := off) (by omega),
      serializeTx_readU64 c metas signers ix progId hB hk hnd (off := off + 8) (by omega),
      serializeTx_readU64 c metas signers ix progId hB hk hnd (off := off + 16) (by omega),
      serializeTx_readU64 c metas signers ix progId hB hk hnd (off := off + 24) (by omega)]

/-! ===========================================================================
    SECTION 2: DERIVED `defaultCpiHandler` SPECS FOR PERCOLATOR'S CPI CALLS
               (SPL `TransferChecked`, PDA-SIGNED `TransferChecked`, `InitDex`,
                AND `Op 23` `cpiCallMatcher` REJECTION!)
    =========================================================================== -/

private theorem mem_writeU8_other (s : SvmState) (p q : UInt64) (v : UInt8) (hne : q ≠ p) :
    (s.writeU8 p v).mem q = s.mem q := by
  unfold SvmState.writeU8; dsimp only; simp [beq_false_of_ne hne]

private theorem mem_writeU8_same (s : SvmState) (p : UInt64) (v : UInt8) :
    (s.writeU8 p v).mem p = v := by
  unfold SvmState.writeU8; dsimp only; simp

private theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {b : β} {s s' : SvmState}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' :=
  (bind_ok_iff m f b s s').mp h

private theorem require_ok_elim {c : Bool} {e : UInt64} {s s' : SvmState}
    (h : SolanaM.require c e s = .ok () s') : c = true ∧ s' = s :=
  (require_ok_iff c e () s s').mp h

/-- Helper: `writeMeta` writes ONLY `[metaPtr, metaPtr + 10)` and sets exact fields. -/
theorem writeMeta_ok_spec (metaPtr : Ptr) (acc : AccountView) (w sg : UInt8) (s s' : SvmState)
    (hNW : metaPtr.toNat + 16 ≤ 2 ^ 64)
    (h : CPI.writeMeta metaPtr acc w sg s = .ok () s') :
    s'.stackSp = s.stackSp ∧
    s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.txDataAllocated = s.txDataAllocated ∧
    s'.readU64 metaPtr = AccountView.keyPtr acc ∧
    s'.mem (metaPtr + 8) = w ∧
    s'.mem (metaPtr + 9) = sg ∧
    (∀ x : UInt64, ¬ inSpanNat metaPtr 10 x → s'.mem x = s.mem x) := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  simp only [Bind.bind, SolanaM.bind] at h; cases h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have hp8 : (metaPtr + 8).toNat = metaPtr.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hp9 : (metaPtr + 9).toNat = metaPtr.toNat + 9 := by rw [u64_add_toNat_noWrap (by omega), h9]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have hEq : ∀ i : Nat, i < 8 →
        (((s.writeU64 (metaPtr + 0) acc.keyPtr).writeU8 (metaPtr + 8) w).writeU8 (metaPtr + 9) sg).mem
          (metaPtr + UInt64.ofNat i) =
        (s.writeU64 (metaPtr + 0) acc.keyPtr).mem (metaPtr + UInt64.ofNat i) := by
      intro i hi
      have ha : (metaPtr + UInt64.ofNat i).toNat = metaPtr.toNat + i :=
        u64_add_ofNat_toNat_noWrap (by omega)
      have hne9 : metaPtr + UInt64.ofNat i ≠ metaPtr + 9 := fun heq => by
        have := congrArg UInt64.toNat heq; omega
      have hne8 : metaPtr + UInt64.ofNat i ≠ metaPtr + 8 := fun heq => by
        have := congrArg UInt64.toNat heq; omega
      rw [mem_writeU8_other _ _ _ _ hne9, mem_writeU8_other _ _ _ _ hne8]
    have hR : (((s.writeU64 (metaPtr + 0) acc.keyPtr).writeU8 (metaPtr + 8) w).writeU8 (metaPtr + 9) sg).readU64 metaPtr =
        (s.writeU64 (metaPtr + 0) acc.keyPtr).readU64 metaPtr := by
      apply readU64_eq_of_memEqRange (by omega)
      intro x hx
      have hxNat : x = metaPtr + UInt64.ofNat (x.toNat - metaPtr.toNat) := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_ofNat_toNat_noWrap (by unfold inSpan at hx; omega)]
        unfold inSpan at hx; omega
      rw [hxNat]
      exact hEq (x.toNat - metaPtr.toNat) (by unfold inSpan at hx; omega)
    rw [hR, u64_add_0, SvmState.readU64_writeU64_same]
  · have hne : metaPtr + 8 ≠ metaPtr + 9 := fun heq => by have := congrArg UInt64.toNat heq; omega
    rw [mem_writeU8_other _ _ _ _ hne, mem_writeU8_same]
  · exact mem_writeU8_same _ _ _
  · intro x hx
    have hne9 : x ≠ metaPtr + 9 := fun heq => hx ⟨by rw [heq, hp9]; omega, by rw [heq, hp9]; omega⟩
    have hne8 : x ≠ metaPtr + 8 := fun heq => hx ⟨by rw [heq, hp8]; omega, by rw [heq, hp8]; omega⟩
    have hout : ¬ inSpan (metaPtr + 0) 8 x := by
      rw [u64_add_0]; intro hin; exact hx ⟨hin.1, by have := hin.2; omega⟩
    rw [mem_writeU8_other _ _ _ _ hne9, mem_writeU8_other _ _ _ _ hne8,
        mem_writeU64_outside_span _ _ _ _ (by rw [u64_add_0]; omega) hout]

/-- Helper: `writeInstruction` writes ONLY `[ixPtr, ixPtr + 40)` and sets exact 5 fields. -/
theorem writeInstruction_ok_spec (ixPtr pk mp nm dp dl : UInt64) (s s' : SvmState)
    (hNW : ixPtr.toNat + 40 ≤ 2 ^ 64)
    (h : CPI.writeInstruction ixPtr pk mp nm dp dl s = .ok () s') :
    s'.stackSp = s.stackSp ∧
    s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.txDataAllocated = s.txDataAllocated ∧
    s'.readU64 ixPtr = pk ∧
    s'.readU64 (ixPtr + 8) = mp ∧
    s'.readU64 (ixPtr + 16) = nm ∧
    s'.readU64 (ixPtr + 24) = dp ∧
    s'.readU64 (ixPtr + 32) = dl ∧
    (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → s'.mem x = s.mem x) := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h; cases h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hp8  : (ixPtr + 8).toNat  = ixPtr.toNat + 8  := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hp16 : (ixPtr + 16).toNat = ixPtr.toNat + 16 := by rw [u64_add_toNat_noWrap (by omega), h16]
  have hp24 : (ixPtr + 24).toNat = ixPtr.toNat + 24 := by rw [u64_add_toNat_noWrap (by omega), h24]
  have hp32 : (ixPtr + 32).toNat = ixPtr.toNat + 32 := by rw [u64_add_toNat_noWrap (by omega), h32]
  have hDisj : ∀ a b : UInt64, a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat → spansDisjoint a 8 b 8 := by
    intro a b hab; unfold spansDisjoint; rcases hab with h1 | h2
    · exact Or.inl (by rw [h8]; exact h1)
    · exact Or.inr (by rw [h8]; exact h2)
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj _ _ (by omega)),
        u64_add_0, SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj _ _ (by omega)),
        SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj _ _ (by omega)),
        SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj _ _ (by omega)),
        SvmState.readU64_writeU64_same]
  · exact SvmState.readU64_writeU64_same _ _ _
  · intro x hx
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by rw [u64_add_0]; omega) (fun hin => by rw [u64_add_0] at hin; exact hx ⟨hin.1, by have := hin.2; omega⟩)]

/-- Helper: `writeAccountInfo` writes ONLY `[infoPtr, infoPtr + 51)` and matches `decodeCpiInfo`! -/
theorem writeAccountInfo_ok_spec (infoPtr : Ptr) (acc : AccountView) (s s' : SvmState)
    (hNW : infoPtr.toNat + 56 ≤ 2 ^ 64)
    (h : CPI.writeAccountInfo infoPtr acc s = .ok () s') :
    s'.stackSp = s.stackSp ∧
    s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.txDataAllocated = s.txDataAllocated ∧
    s'.readU64 infoPtr = AccountView.keyPtr acc ∧
    s'.readU64 (infoPtr + 8) = acc + ABI.accLamportsOffset ∧
    s'.readU64 (infoPtr + 16) = s.readU64 (acc + ABI.accDataLenOffset) ∧
    s'.readU64 (infoPtr + 24) = AccountView.dataPtr acc ∧
    s'.readU64 (infoPtr + 32) = AccountView.ownerPtr acc ∧
    s'.mem (infoPtr + 48) = s.mem (acc + ABI.accIsSignerOffset) ∧
    s'.mem (infoPtr + 49) = s.mem (acc + ABI.accIsWritableOffset) ∧
    (∀ x : UInt64, ¬ inSpanNat infoPtr 51 x → s'.mem x = s.mem x) := by
  unfold CPI.writeAccountInfo AccountView.dataLen at h
  obtain ⟨dlen, s1, h1, h⟩ := bind_ok_elim h; rw [rawLoadU64_ok_iff] at h1; rcases h1 with ⟨rfl, hs1⟩; rw [hs1] at h
  obtain ⟨sigB, s2, h2, h⟩ := bind_ok_elim h; rw [rawLoadU8_ok_iff] at h2; rcases h2 with ⟨rfl, hs2⟩; rw [hs2] at h
  obtain ⟨wrtB, s3, h3, h⟩ := bind_ok_elim h; rw [rawLoadU8_ok_iff] at h3; rcases h3 with ⟨rfl, hs3⟩; rw [hs3] at h
  obtain ⟨exeB, s4, h4, h⟩ := bind_ok_elim h; rw [rawLoadU8_ok_iff] at h4; rcases h4 with ⟨rfl, hs4⟩; rw [hs4] at h
  obtain ⟨_, s5, h5, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h5
  obtain ⟨_, s6, h6, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h6
  obtain ⟨_, s7, h7, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h7
  obtain ⟨_, s8, h8b, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h8b
  obtain ⟨_, s9, h9, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h9
  obtain ⟨_, s10, h10, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h10
  obtain ⟨_, s11, h11, h⟩ := bind_ok_elim h; rw [storeU8_ok_iff] at h11
  obtain ⟨_, s12, h12, h⟩ := bind_ok_elim h; rw [storeU8_ok_iff] at h12
  rw [storeU8_ok_iff] at h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h49 : (49 : UInt64).toNat = 49 := rfl
  have h50 : (50 : UInt64).toNat = 50 := rfl
  have hp8  : (infoPtr + 8).toNat  = infoPtr.toNat + 8  := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hp16 : (infoPtr + 16).toNat = infoPtr.toNat + 16 := by rw [u64_add_toNat_noWrap (by omega), h16]
  have hp24 : (infoPtr + 24).toNat = infoPtr.toNat + 24 := by rw [u64_add_toNat_noWrap (by omega), h24]
  have hp32 : (infoPtr + 32).toNat = infoPtr.toNat + 32 := by rw [u64_add_toNat_noWrap (by omega), h32]
  have hp40 : (infoPtr + 40).toNat = infoPtr.toNat + 40 := by rw [u64_add_toNat_noWrap (by omega), h40]
  have hp48 : (infoPtr + 48).toNat = infoPtr.toNat + 48 := by rw [u64_add_toNat_noWrap (by omega), h48]
  have hp49 : (infoPtr + 49).toNat = infoPtr.toNat + 49 := by rw [u64_add_toNat_noWrap (by omega), h49]
  have hp50 : (infoPtr + 50).toNat = infoPtr.toNat + 50 := by rw [u64_add_toNat_noWrap (by omega), h50]
  have hFrameU64 : ∀ (st st' : SvmState) (off v : UInt64), st' = st.writeU64 (infoPtr + off) v → off.toNat + 8 ≤ 51 →
      (∀ x, ¬ inSpanNat infoPtr 51 x → st'.mem x = st.mem x) := by
    intro st st' off v heq hoff x hx; rw [heq]
    have hpo : (infoPtr + off).toNat = infoPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact mem_writeU64_outside_span st (infoPtr + off) x v (by omega)
      (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; omega⟩)
  have hFrameU8 : ∀ (st st' : SvmState) (off : UInt64) (v : UInt8), st' = st.writeU8 (infoPtr + off) v → off.toNat < 51 →
      (∀ x, ¬ inSpanNat infoPtr 51 x → st'.mem x = st.mem x) := by
    intro st st' off v heq hoff x hx; rw [heq]
    have hpo : (infoPtr + off).toNat = infoPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact mem_writeU8_other st (infoPtr + off) x v (fun hxq => hx ⟨by rw [hxq, hpo]; omega, by rw [hxq, hpo]; omega⟩)
  have hDisj8 : ∀ a b : UInt64, a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat → spansDisjoint a 8 b 8 := by
    intro a b hab; unfold spansDisjoint; rcases hab with ha | hb
    · exact Or.inl (by rw [h8]; exact ha)
    · exact Or.inr (by rw [h8]; exact hb)
  have hU64AfterU8 : ∀ (st st' : SvmState) (p q : UInt64) (v : UInt8), st' = st.writeU8 q v →
      p.toNat + 8 ≤ 2 ^ 64 → (q.toNat < p.toNat ∨ p.toNat + 8 ≤ q.toNat) →
      st'.readU64 p = st.readU64 p := by
    intro st st' p q v heq hp hne; rw [heq]
    apply readU64_eq_of_memEqRange hp
    intro x hx
    exact mem_writeU8_other st q x v (fun hxq => by subst hxq; unfold inSpan at hx; omega)
  have hU64AfterU64 : ∀ (st st' : SvmState) (p q v : UInt64), st' = st.writeU64 q v →
      p.toNat + 8 ≤ 2 ^ 64 → q.toNat + 8 ≤ 2 ^ 64 → (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) →
      st'.readU64 p = st.readU64 p := by
    intro st st' p q v heq hp hq hdisj; rw [heq]
    exact readU64_writeU64_disjoint_span st q p v hq hp (hDisj8 q p hdisj.symm)
  have hMeta : ∀ (a b : SvmState) (p v : UInt64), b = a.writeU64 p v →
      b.stackSp = a.stackSp ∧ b.cpiHandler = a.cpiHandler ∧ b.callerProgramId = a.callerProgramId ∧ b.txDataAllocated = a.txDataAllocated :=
    fun _ _ _ _ heq => by rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hMeta8 : ∀ (a b : SvmState) (p : UInt64) (v : UInt8), b = a.writeU8 p v →
      b.stackSp = a.stackSp ∧ b.cpiHandler = a.cpiHandler ∧ b.callerProgramId = a.callerProgramId ∧ b.txDataAllocated = a.txDataAllocated :=
    fun _ _ _ _ heq => by rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hm5 := hMeta _ _ _ _ h5; have hm6 := hMeta _ _ _ _ h6; have hm7 := hMeta _ _ _ _ h7
  have hm8 := hMeta _ _ _ _ h8b; have hm9 := hMeta _ _ _ _ h9; have hm10 := hMeta _ _ _ _ h10
  have hm11 := hMeta8 _ _ _ _ h11; have hm12 := hMeta8 _ _ _ _ h12; have hm13 := hMeta8 _ _ _ _ h
  refine ⟨hm13.1.trans (hm12.1.trans (hm11.1.trans (hm10.1.trans (hm9.1.trans (hm8.1.trans (hm7.1.trans (hm6.1.trans hm5.1))))))),
    hm13.2.1.trans (hm12.2.1.trans (hm11.2.1.trans (hm10.2.1.trans (hm9.2.1.trans (hm8.2.1.trans (hm7.2.1.trans (hm6.2.1.trans hm5.2.1))))))),
    hm13.2.2.1.trans (hm12.2.2.1.trans (hm11.2.2.1.trans (hm10.2.2.1.trans (hm9.2.2.1.trans (hm8.2.2.1.trans (hm7.2.2.1.trans (hm6.2.2.1.trans hm5.2.2.1))))))),
    hm13.2.2.2.trans (hm12.2.2.2.trans (hm11.2.2.2.trans (hm10.2.2.2.trans (hm9.2.2.2.trans (hm8.2.2.2.trans (hm7.2.2.2.trans (hm6.2.2.2.trans hm5.2.2.2))))))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU64AfterU8 _ _ _ _ _ h (by omega) (by omega),
        hU64AfterU8 _ _ _ _ _ h12 (by omega) (by omega),
        hU64AfterU8 _ _ _ _ _ h11 (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h10 (by omega) (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h9 (by omega) (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h8b (by omega) (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h7 (by omega) (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h6 (by omega) (by omega) (by omega),
        h5, u64_add_0, SvmState.readU64_writeU64_same]
  · rw [hU64AfterU8 _ _ _ _ _ h (by omega) (by omega),
        hU64AfterU8 _ _ _ _ _ h12 (by omega) (by omega),
        hU64AfterU8 _ _ _ _ _ h11 (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h10 (by omega) (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h9 (by omega) (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h8b (by omega) (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h7 (by omega) (by omega) (by omega),
        h6, SvmState.readU64_writeU64_same]
  · rw [hU64AfterU8 _ _ _ _ _ h (by omega) (by omega),
        hU64AfterU8 _ _ _ _ _ h12 (by omega) (by omega),
        hU64AfterU8 _ _ _ _ _ h11 (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h10 (by omega) (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h9 (by omega) (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h8b (by omega) (by omega) (by omega),
        h7, SvmState.readU64_writeU64_same]
  · rw [hU64AfterU8 _ _ _ _ _ h (by omega) (by omega),
        hU64AfterU8 _ _ _ _ _ h12 (by omega) (by omega),
        hU64AfterU8 _ _ _ _ _ h11 (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h10 (by omega) (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h9 (by omega) (by omega) (by omega),
        h8b, SvmState.readU64_writeU64_same]
  · rw [hU64AfterU8 _ _ _ _ _ h (by omega) (by omega),
        hU64AfterU8 _ _ _ _ _ h12 (by omega) (by omega),
        hU64AfterU8 _ _ _ _ _ h11 (by omega) (by omega),
        hU64AfterU64 _ _ _ _ _ h10 (by omega) (by omega) (by omega),
        h9, SvmState.readU64_writeU64_same]
  · have hne50 : infoPtr + 48 ≠ infoPtr + 50 := fun heq => by have := congrArg UInt64.toNat heq; omega
    have hne49 : infoPtr + 48 ≠ infoPtr + 49 := fun heq => by have := congrArg UInt64.toNat heq; omega
    rw [h, mem_writeU8_other _ _ _ _ hne50, h12, mem_writeU8_other _ _ _ _ hne49, h11, mem_writeU8_same]; rfl
  · have hne50 : infoPtr + 49 ≠ infoPtr + 50 := fun heq => by have := congrArg UInt64.toNat heq; omega
    rw [h, mem_writeU8_other _ _ _ _ hne50, h12, mem_writeU8_same]; rfl
  · intro x hx
    exact (hFrameU8 _ _ 50 _ h (by decide) x hx).trans <|
      (hFrameU8 _ _ 49 _ h12 (by decide) x hx).trans <|
      (hFrameU8 _ _ 48 _ h11 (by decide) x hx).trans <|
      (hFrameU64 _ _ 40 _ h10 (by decide) x hx).trans <|
      (hFrameU64 _ _ 32 _ h9 (by decide) x hx).trans <|
      (hFrameU64 _ _ 24 _ h8b (by decide) x hx).trans <|
      (hFrameU64 _ _ 16 _ h7 (by decide) x hx).trans <|
      (hFrameU64 _ _ 8 _ h6 (by decide) x hx).trans
      (hFrameU64 _ _ 0 _ h5 (by decide) x hx)

private theorem defaultCpiHandler_rejects_op23 (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hB0 : mem inv.dataPtr = 2) (hB1 : mem (inv.dataPtr + 1) ≠ 0) :
    (defaultCpiHandler mem inv).1 ≠ 0 := by
  have hU32Ne : ∀ v : UInt32, v.toNat < 256 → memReadU32 mem inv.dataPtr ≠ v := by
    intro v hv heq
    have hShift : ((memReadU32 mem inv.dataPtr) >>> 8).toUInt8 = mem (inv.dataPtr + 1) := by
      unfold memReadU32
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show 8 + i < 32 by omega, show 8 + i < 16 by omega,
        show ¬ (8 + i < 8) by omega, show ¬ (24 ≤ 8 + i) by omega]
    have hv8 : (v >>> 8).toUInt8 = 0 := by
      apply UInt8.toNat_inj.mp
      have hsh : (v >>> 8).toNat = v.toNat / 256 := by
        rw [UInt32.toNat_shiftRight, show (8 : UInt32).toNat % 32 = 8 by decide, Nat.shiftRight_eq_div_pow]
      rw [UInt32.toNat_toUInt8, hsh, Nat.div_eq_of_lt hv]; rfl
    rw [heq, hv8] at hShift
    exact hB1 hShift.symm
  have hNe1 : (memReadU32 mem inv.dataPtr == 1) = false := beq_false_of_ne (hU32Ne 1 (by decide))
  have hNe2 : (memReadU32 mem inv.dataPtr == 2) = false := beq_false_of_ne (hU32Ne 2 (by decide))
  have hNe8 : (memReadU32 mem inv.dataPtr == 8) = false := beq_false_of_ne (hU32Ne 8 (by decide))
  unfold defaultCpiHandler
  extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer opSys _ _ opSpl
  cases isSystem
  · simp -zeta only [Bool.false_eq_true, ↓reduceIte]
    cases isSplTokenV1
    · simp -zeta only [Bool.false_eq_true, ↓reduceIte]; decide
    · simp -zeta only [↓reduceIte]
      by_cases hLen : inv.dataLen < 1
      · simp -zeta only [hLen, ↓reduceIte]; decide
      · simp -zeta only [hLen, ↓reduceIte]
        have hop : opSpl = 2 := hB0
        rw [hop]
        simp -zeta only [show ((2 : UInt8) == 3) = false from rfl,
          show ((2 : UInt8) == 12) = false from rfl,
          show ((2 : UInt8) == 7) = false from rfl,
          show ((2 : UInt8) == 8) = false from rfl,
          show ((2 : UInt8) == 18) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        decide
  · simp -zeta only [↓reduceIte]
    by_cases hLen : inv.dataLen < 4
    · simp -zeta only [hLen, ↓reduceIte]; decide
    · simp -zeta only [hLen, ↓reduceIte]
      have h1 : (opSys == 1) = false := hNe1
      have h2 : (opSys == 2) = false := hNe2
      have h8 : (opSys == 8) = false := hNe8
      rw [h2, h8, h1]
      simp -zeta only [Bool.false_eq_true, ↓reduceIte]
      decide

/-- **OP 23 `cpiCallMatcher` UNDER `defaultCpiHandler` REJECTION (`defaultCpi_cpiCallMatcher_fails_of_op23`)**:
    In `Op 23 (TradeWithMatcher)`, `reqBuf` has byte 0 = `2` and byte 1 = `k ∈ [1..8]`.
    Under `defaultCpiHandler` (which only implements System ops 1/2/8 and SPL Token v1 ops 3/7/8/12/18),
    `memReadU32 reqBuf` has byte 1 = `k ≥ 1` (so `≥ 256 ∉ {1, 2, 8}`) and `mem reqBuf = 2 ∉ {3, 7, 8, 12, 18}`,
    so `defaultCpiHandler` ALWAYS returns `(1, mem)` and `cpiCallMatcher` rejects!
    *(Note: for arbitrary custom external matchers with non-default `cpiHandler`,
    `sysInvokeSignedC_preserves_foreign_account_data` + `T1`/`T3`/`T4Ins`/`T4InsReceipt`
    unconditionally prove foreign-account isolation & safety!)* -/
theorem defaultCpi_cpiCallMatcher_fails_of_op23
    (matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta : UInt64) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hReqDisj : ∀ x : UInt64, inSpanNat (s.stackSp - 256) 256 x → ¬ inSpanNat reqPtr 4 x)
    (hReqNW : reqPtr.toNat + 4 ≤ 2 ^ 64)
    (hB0 : s.mem reqPtr = 2)
    (hB1 : s.mem (reqPtr + 1) ≠ 0) :
    Program.cpiCallMatcher matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s ≠ .ok () s' := by
  intro hCall
  unfold Program.cpiCallMatcher at hCall
  have hAlign256 : ((256 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 256 := by decide
  obtain ⟨buf, s1, hAlloc, hCall⟩ := bind_ok_elim hCall
  unfold stackAlloc rawStackAlloc at hAlloc; dsimp only at hAlloc; rw [hAlign256] at hAlloc
  injection hAlloc with hBufEq hs1Eq; subst hBufEq; subst hs1Eq
  have hSub256 : (s.stackSp - 256).toNat = s.stackSp.toNat - 256 :=
    u64_sub_toNat_noWrap (by have : (256 : UInt64).toNat = 256 := rfl; omega)
  have hNW256 : (s.stackSp - 256).toNat + 256 < 2 ^ 64 := by
    have : STACK_MEM_HI.toNat + 256 < 2 ^ 64 := by decide
    omega
  -- Track ONLY `s.cpiHandler = defaultCpiHandler` and `memEqRange` on `[reqPtr, reqPtr + 4)`!
  let Inv (st : SvmState) : Prop :=
    st.cpiHandler = defaultCpiHandler ∧
    st.mem reqPtr = 2 ∧
    st.mem (reqPtr + 1) = s.mem (reqPtr + 1)
  have hInvOf : ∀ (st1 st2 : SvmState) (off len : Nat),
      off + len ≤ 256 → Inv st1 → st2.cpiHandler = st1.cpiHandler →
      (∀ x, ¬ inSpanNat (s.stackSp - 256 + UInt64.ofNat off) len x → st2.mem x = st1.mem x) →
      Inv st2 := by
    intro st1 st2 off len hle ⟨hc, h0, h1⟩ hc2 hfr
    have hOff : (s.stackSp - 256 + UInt64.ofNat off).toNat = (s.stackSp - 256).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hNot0 : ¬ inSpanNat (s.stackSp - 256 + UInt64.ofNat off) len reqPtr := fun ⟨hi1, hi2⟩ =>
      hReqDisj reqPtr ⟨by omega, by omega⟩ ⟨Nat.le_refl _, by omega⟩
    have hNot1 : ¬ inSpanNat (s.stackSp - 256 + UInt64.ofNat off) len (reqPtr + 1) := fun ⟨hi1, hi2⟩ => by
      have hp1 : (reqPtr + 1).toNat = reqPtr.toNat + 1 := by
        rw [u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)]; rfl
      exact hReqDisj (reqPtr + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    exact ⟨hc2.trans hc, (hfr reqPtr hNot0).trans h0, (hfr (reqPtr + 1) hNot1).trans h1⟩
  have hInv1 : Inv { s with stackSp := s.stackSp - 256 } := ⟨hCpi, hB0, rfl⟩
  have hStepMeta : ∀ (st1 st2 : SvmState) (off : Nat) (acc : AccountView) (w sg : UInt8),
      off + 16 ≤ 256 → Inv st1 →
      CPI.writeMeta (s.stackSp - 256 + UInt64.ofNat off) acc w sg st1 = .ok () st2 → Inv st2 := by
    intro st1 st2 off acc w sg hle hI hw
    have hOff : (s.stackSp - 256 + UInt64.ofNat off).toNat = (s.stackSp - 256).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hSp := writeMeta_ok_spec _ acc w sg st1 st2 (by omega) hw
    exact hInvOf st1 st2 off 10 (by omega) hI hSp.2.1 hSp.2.2.2.2.2.2.2
  have hStepInfo : ∀ (st1 st2 : SvmState) (off : Nat) (acc : AccountView),
      off + 56 ≤ 256 → Inv st1 →
      CPI.writeAccountInfo (s.stackSp - 256 + UInt64.ofNat off) acc st1 = .ok () st2 → Inv st2 := by
    intro st1 st2 off acc hle hI hw
    have hOff : (s.stackSp - 256 + UInt64.ofNat off).toNat = (s.stackSp - 256).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at hw
    simp only [Bind.bind, SolanaM.bind] at hw; cases hw
    refine hInvOf st1 _ off 51 (by omega) hI rfl (fun x hx => ?_)
    have h48 : (48 : UInt64).toNat = 48 := rfl
    have h49 : (49 : UInt64).toNat = 49 := rfl
    have h50 : (50 : UInt64).toNat = 50 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hP : ∀ c : UInt64, c.toNat ≤ 50 → (s.stackSp - 256 + UInt64.ofNat off + c).toNat = (s.stackSp - 256).toNat + off + c.toNat := by
      intro c hc; rw [u64_add_toNat_noWrap (by omega), hOff]
    rw [mem_writeU8_other _ _ _ _ (fun heq => hx ⟨by rw [heq, hP 50 (by decide)]; omega, by rw [heq, hP 50 (by decide), h50]; omega⟩),
        mem_writeU8_other _ _ _ _ (fun heq => hx ⟨by rw [heq, hP 49 (by decide)]; omega, by rw [heq, hP 49 (by decide), h49]; omega⟩),
        mem_writeU8_other _ _ _ _ (fun heq => hx ⟨by rw [heq, hP 48 (by decide)]; omega, by rw [heq, hP 48 (by decide), h48]; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by rw [hP 40 (by decide), h40]; omega) (fun hin => hx ⟨by have := hin.1; rw [hP 40 (by decide), h40] at this; omega, by have := hin.2; rw [hP 40 (by decide), h40] at this; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by rw [hP 32 (by decide), h32]; omega) (fun hin => hx ⟨by have := hin.1; rw [hP 32 (by decide), h32] at this; omega, by have := hin.2; rw [hP 32 (by decide), h32] at this; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by rw [hP 24 (by decide), h24]; omega) (fun hin => hx ⟨by have := hin.1; rw [hP 24 (by decide), h24] at this; omega, by have := hin.2; rw [hP 24 (by decide), h24] at this; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by rw [hP 16 (by decide), h16]; omega) (fun hin => hx ⟨by have := hin.1; rw [hP 16 (by decide), h16] at this; omega, by have := hin.2; rw [hP 16 (by decide), h16] at this; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by rw [hP 8 (by decide), h8]; omega) (fun hin => hx ⟨by have := hin.1; rw [hP 8 (by decide), h8] at this; omega, by have := hin.2; rw [hP 8 (by decide), h8] at this; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by rw [u64_add_0]; omega) (fun hin => by rw [u64_add_0] at hin; exact hx ⟨hin.1, by have := hin.2; omega⟩)]
  obtain ⟨_, s2, hwm0, hCall⟩ := bind_ok_elim hCall
  have hInv2 := hStepMeta _ s2 40 matcherCtx 1 0 (by decide) hInv1 hwm0
  obtain ⟨_, s3, hwi0, hCall⟩ := bind_ok_elim hCall
  have hInv3 := hStepInfo _ s3 88 matcherCtx (by decide) hInv2 hwi0
  -- Peel the two optional branches (`nInfos >= 2` and `nInfos == 3`) without copying tail:
  have hPeel2 : ∀ (st : SvmState), Inv st →
      (do
        if (packedMeta &&& 3) ≥ 2 then
          CPI.writeMeta (s.stackSp - 256 + 40 + 16) extraAcc 0 0
          CPI.writeAccountInfo (s.stackSp - 256 + 88 + 56) extraAcc
        if (packedMeta &&& 3) == 3 then
          CPI.writeMeta (s.stackSp - 256 + 40 + 32) lpPfl 0 0
          CPI.writeAccountInfo (s.stackSp - 256 + 88 + 112) lpPfl
        CPI.writeInstruction (s.stackSp - 256) (AccountView.keyPtr matcherProg)
          (s.stackSp - 256 + 40) (packedMeta &&& 3) reqPtr (packedMeta >>> 8)
        let rc ← sysInvokeSignedC (s.stackSp - 256) (s.stackSp - 256 + 88) (packedMeta &&& 3) 0 0
        SolanaM.require (rc == 0) rc) st = .ok () s' → False := by
    have hFinal : ∀ (st : SvmState), Inv st →
        (do
          CPI.writeInstruction (s.stackSp - 256) (AccountView.keyPtr matcherProg)
            (s.stackSp - 256 + 40) (packedMeta &&& 3) reqPtr (packedMeta >>> 8)
          let rc ← sysInvokeSignedC (s.stackSp - 256) (s.stackSp - 256 + 88) (packedMeta &&& 3) 0 0
          SolanaM.require (rc == 0) rc) st = .ok () s' → False := by
      intro st hIst hF
      obtain ⟨_, sPre, hwix, hF⟩ := bind_ok_elim hF
      have hIxSp := writeInstruction_ok_spec _ _ _ _ _ _ st sPre (by omega) hwix
      have hInvPre := hInvOf st sPre 0 40 (by decide) hIst hIxSp.2.1 (by simpa [u64_add_0] using hIxSp.2.2.2.2.2.2.2.2.2)
      obtain ⟨rc, sPost, hCpiCall, hReq⟩ := bind_ok_elim hF
      have ⟨hRc0B, _⟩ := require_ok_elim hReq
      have hRc0 : rc = 0 := beq_iff_eq.mp hRc0B
      subst hRc0
      unfold sysInvokeSignedC at hCpiCall
      rw [hInvPre.1] at hCpiCall
      dsimp only at hCpiCall
      cases hDef : defaultCpiHandler sPre.mem
          (decodeCpiInvocation sPre.mem (s.stackSp - 256) (s.stackSp - 256 + 88) (packedMeta &&& 3) 0 0
            sPre.callerProgramId sPre.txDataAllocated) with
      | mk r m =>
        rw [hDef] at hCpiCall
        have hr0 : r = 0 := by
          split at hCpiCall
          · cases hCpiCall
          · split at hCpiCall
            · cases hCpiCall
            · split at hCpiCall
              · injection hCpiCall
              · rename_i hne0
                by_cases hr : r = 0
                · exact hr
                · exfalso; exact hne0 (by simp [bne_iff_ne, hr])
        have hDataPtr : (decodeCpiInvocation sPre.mem (s.stackSp - 256) (s.stackSp - 256 + 88) (packedMeta &&& 3) 0 0
            sPre.callerProgramId sPre.txDataAllocated).dataPtr = reqPtr := by
          unfold decodeCpiInvocation; dsimp only
          rw [memReadU64_eq_readU64]; exact hIxSp.2.2.2.2.2.2.2.1
        have hRej := defaultCpiHandler_rejects_op23 sPre.mem
          (decodeCpiInvocation sPre.mem (s.stackSp - 256) (s.stackSp - 256 + 88) (packedMeta &&& 3) 0 0
            sPre.callerProgramId sPre.txDataAllocated)
          (by rw [hDataPtr]; exact hInvPre.2.1)
          (by rw [hDataPtr, hInvPre.2.2]; exact hB1)
        rw [hDef] at hRej
        exact hRej hr0
    have hStep3 : ∀ (st : SvmState), Inv st →
        (do
          if (packedMeta &&& 3) == 3 then
            CPI.writeMeta (s.stackSp - 256 + 40 + 32) lpPfl 0 0
            CPI.writeAccountInfo (s.stackSp - 256 + 88 + 112) lpPfl
          CPI.writeInstruction (s.stackSp - 256) (AccountView.keyPtr matcherProg)
            (s.stackSp - 256 + 40) (packedMeta &&& 3) reqPtr (packedMeta >>> 8)
          let rc ← sysInvokeSignedC (s.stackSp - 256) (s.stackSp - 256 + 88) (packedMeta &&& 3) 0 0
          SolanaM.require (rc == 0) rc) st = .ok () s' → False := by
      intro st hIst h3
      by_cases hc3 : ((packedMeta &&& 3) == 3) = true
      · simp -zeta only [hc3, ↓reduceIte] at h3
        obtain ⟨_, sa, hwm2, h3⟩ := bind_ok_elim h3
        rw [show s.stackSp - 256 + 40 + 32 = s.stackSp - 256 + UInt64.ofNat 72 by rw [UInt64.add_assoc]; rfl] at hwm2
        have hIa := hStepMeta st sa 72 lpPfl 0 0 (by decide) hIst hwm2
        obtain ⟨_, sb, hwi2, h3⟩ := bind_ok_elim h3
        rw [show s.stackSp - 256 + 88 + 112 = s.stackSp - 256 + UInt64.ofNat 200 by rw [UInt64.add_assoc]; rfl] at hwi2
        exact hFinal sb (hStepInfo sa sb 200 lpPfl (by decide) hIa hwi2) h3
      · simp -zeta only [hc3, Bool.false_eq_true, ↓reduceIte] at h3
        exact hFinal st hIst h3
    intro st hIst h2
    by_cases hc2 : (packedMeta &&& 3) ≥ 2
    · simp -zeta only [hc2, ↓reduceIte] at h2
      obtain ⟨_, sa, hwm1, h2⟩ := bind_ok_elim h2
      rw [show s.stackSp - 256 + 40 + 16 = s.stackSp - 256 + UInt64.ofNat 56 by rw [UInt64.add_assoc]; rfl] at hwm1
      have hIa := hStepMeta st sa 56 extraAcc 0 0 (by decide) hIst hwm1
      obtain ⟨_, sb, hwi1, h2⟩ := bind_ok_elim h2
      rw [show s.stackSp - 256 + 88 + 56 = s.stackSp - 256 + UInt64.ofNat 144 by rw [UInt64.add_assoc]; rfl] at hwi1
      exact hStep3 sb (hStepInfo sa sb 144 extraAcc (by decide) hIa hwi1) h2
    · simp -zeta only [hc2, ↓reduceIte] at h2
      exact hStep3 st hIst h2
  exact hPeel2 s3 hInv3 hCall

/-! ===========================================================================
    SECTION 3: DERIVED `defaultCpiHandler` SPECS FOR `LeanSVM.CPI` HELPERS
    =========================================================================== -/

/-- Exact unpack of `sysInvokeSignedC ... s = .ok 0 s'`. -/
theorem sysInvokeSignedC_ok0_elim
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s') :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated
    ixPtr ≠ 0 ∧ infosLen ≤ 255 ∧
    cpiPrivilegesValid s.mem inv = true ∧
    ∃ proposedMem : UInt64 → UInt8,
      s.cpiHandler s.mem inv = (0, proposedMem) ∧
      s'.stackSp = s.stackSp ∧
      s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧
      s'.slot = s.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable s.mem proposedMem inv a then proposedMem a else s.mem a) := by
  unfold sysInvokeSignedC at h
  by_cases hBad : (ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255) = true
  · simp -zeta only [hBad, ↓reduceIte] at h; cases h
  · simp -zeta only [hBad, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hBad
    rcases hBad with ⟨⟨hIxNe, _⟩, hLenLe⟩
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated
    by_cases hPriv : (!cpiPrivilegesValid s.mem inv) = true
    · simp only [inv, hPriv, ↓reduceIte] at h; cases h
    · simp only [inv, hPriv, Bool.false_eq_true, ↓reduceIte] at h
      have hPrivT : cpiPrivilegesValid s.mem inv = true := by
        cases hpv : cpiPrivilegesValid s.mem inv <;> simp [hpv] at hPriv ⊢
      cases hCall : s.cpiHandler s.mem inv with
      | mk rc proposedMem =>
        simp only [inv, hCall] at h
        by_cases hRcNe : (rc != 0) = true
        · simp only [hRcNe, ↓reduceIte] at h
          injection h with hRc0 _; rw [hRc0] at hRcNe; cases hRcNe
        · simp only [hRcNe, Bool.false_eq_true, ↓reduceIte] at h
          have hRc0 : rc = 0 := by
            by_cases hr : rc = 0
            · exact hr
            · exfalso; exact hRcNe (by simp [bne_iff_ne, hr])
          subst hRc0
          by_cases hOv : (s.txDataAllocated + cpiTotalDataIncrease s.mem proposedMem inv inv.infos < s.txDataAllocated ||
              s.txDataAllocated + cpiTotalDataIncrease s.mem proposedMem inv inv.infos > MAX_TX_DATA_ALLOC) = true
          · simp only [inv, hOv, ↓reduceIte] at h; cases h
          · simp only [inv, hOv, Bool.false_eq_true, ↓reduceIte] at h
            injection h with _ hs'
            refine ⟨hIxNe, UInt64.not_lt.mp hLenLe, hPrivT, proposedMem, hCall, ?_, ?_, ?_, ?_, ?_⟩
            · rw [← hs']
            · rw [← hs']
            · rw [← hs']
            · rw [← hs']
            · intro a
              rw [← hs']; dsimp only
              rw [filterMap_any_contains_eq_cpiAddrWritable]
              rfl

/-- Exact handler-swap lemma for `sysInvokeSignedC`: if two CPI handlers agree on the concrete
    `(s.mem, inv)` invoked, `sysInvokeSignedC` produces the exact same output state modulo `cpiHandler`. -/
theorem sysInvokeSignedC_swap_handler
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (h2 : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8))
    (hAgree : s.cpiHandler s.mem
        (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
          s.callerProgramId s.txDataAllocated) =
      h2 s.mem
        (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
          s.callerProgramId s.txDataAllocated))
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen { s with cpiHandler := h2 } =
      .ok rc { s' with cpiHandler := h2 } := by
  unfold sysInvokeSignedC at h ⊢
  by_cases hBad : (ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255) = true
  · simp only [hBad, ↓reduceIte] at h ⊢; injection h with h1 h2'; subst h1; subst h2'; rfl
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at h ⊢
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated
    by_cases hPriv : (!cpiPrivilegesValid s.mem inv) = true
    · simp only [inv, hPriv, ↓reduceIte] at h ⊢; injection h with h1 h2'; subst h1; subst h2'; rfl
    · simp only [inv, hPriv, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hCall : s.cpiHandler s.mem inv with
      | mk rc0 proposedMem =>
        have hCall2 : h2 s.mem inv = (rc0, proposedMem) := hAgree.symm.trans hCall
        simp only [inv, hCall, hCall2] at h ⊢
        by_cases hRcNe : (rc0 != 0) = true
        · simp only [hRcNe, ↓reduceIte] at h ⊢; injection h with h1 h2'; subst h1; subst h2'; rfl
        · simp only [hRcNe, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hOv : (s.txDataAllocated + cpiTotalDataIncrease s.mem proposedMem inv inv.infos < s.txDataAllocated ||
              s.txDataAllocated + cpiTotalDataIncrease s.mem proposedMem inv inv.infos > MAX_TX_DATA_ALLOC) = true
          · simp only [inv, hOv, ↓reduceIte] at h ⊢; injection h with h1 h2'; subst h1; subst h2'; rfl
          · simp only [inv, hOv, Bool.false_eq_true, ↓reduceIte] at h ⊢
            injection h with h1 h2'; subst h1; subst h2'; rfl

/-- If `cpiCalleeIsWritable mem inv idx info = true`, then `cpiMetaAllowsWrite mem inv info = true`. -/
theorem cpiMetaAllowsWrite_of_calleeWritable (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (idx : Nat) (info : CpiAccountInfo)
    (h : cpiCalleeIsWritable mem inv idx info = true) :
    cpiMetaAllowsWrite mem inv info = true := by
  unfold cpiCalleeIsWritable at h
  unfold cpiMetaAllowsWrite
  split at h
  · cases h
  · rename_i hok
    simp only [hok, Bool.false_eq_true, ↓reduceIte]
    cases hm : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
    | none => rw [hm] at h; cases h
    | some m =>
      rw [hm] at h
      exact List.any_eq_true.mpr ⟨m, List.mem_of_getElem? hm, h⟩

/-- If `info ∈ inv.infos` is callee-writable and owned by `inv.progKeyPtr`, then every byte inside
    `[info.dataPtr, info.dataPtr + info.dataLen)` is writable in `cpiAddrWritable`! -/
theorem cpiAddrWritable_of_owned_data (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) (a : UInt64)
    (hMem : info ∈ inv.infos)
    (hWrt : cpiMetaAllowsWrite origMem inv info = true)
    (hOwn : memEq32 origMem info.ownerPtr inv.progKeyPtr = true)
    (hNWLen : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hIn : a - info.dataPtr < info.dataLen) :
    cpiAddrWritable origMem proposedMem inv a = true := by
  unfold cpiAddrWritable
  refine List.any_eq_true.mpr ⟨info, hMem, ?_⟩
  unfold cpiAccountWritable cpiWriteWindowOf
  simp only [hWrt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hOwn, CpiWriteWindow.contains]
  have hLe : info.dataLen ≤
      (if memReadU64 proposedMem (info.infoPtr + 16) > info.dataLen then
        if memReadU64 proposedMem (info.infoPtr + 16) ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE then
          memReadU64 proposedMem (info.infoPtr + 16)
        else info.dataLen + MAX_PERMITTED_DATA_INCREASE
      else info.dataLen) := by
    split
    · rename_i hgt
      split
      · exact UInt64.le_of_lt hgt
      · exact UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap hNWLen]; omega)
    · exact UInt64.le_refl _
  have hLt : a - info.dataPtr < _ := UInt64.lt_of_lt_of_le hIn hLe
  simp [hLt]

/-- If `info ∈ inv.infos` is callee-writable and owned by `inv.progKeyPtr`, then `[info.lamportsPtr + 8, +16)`
    (`dataLen`) is writable in `cpiAddrWritable`! -/
theorem cpiAddrWritable_of_owned_dataLen (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) (a : UInt64)
    (hMem : info ∈ inv.infos)
    (hWrt : cpiMetaAllowsWrite origMem inv info = true)
    (hOwn : memEq32 origMem info.ownerPtr inv.progKeyPtr = true)
    (hIn : a - (info.lamportsPtr + 8) < 8) :
    cpiAddrWritable origMem proposedMem inv a = true := by
  unfold cpiAddrWritable
  refine List.any_eq_true.mpr ⟨info, hMem, ?_⟩
  unfold cpiAccountWritable cpiWriteWindowOf
  simp [hWrt, hOwn, CpiWriteWindow.contains, hIn]

/-- `memEq32` equivalence with `LeanSVM.Verify.readPubkey` equality. -/
theorem memEq32_iff_readPubkey_eq (s : SvmState) (p q : UInt64) :
    memEq32 s.mem p q = true ↔ LeanSVM.Verify.readPubkey s p = LeanSVM.Verify.readPubkey s q := by
  unfold memEq32 LeanSVM.Verify.readPubkey
  simp only [memReadU64_eq_readU64, Bool.and_eq_true, beq_iff_eq, Pubkey.mk.injEq, and_assoc]

/-- Bridge between `isSplTokenV1Inv s.mem inv` and `LeanSVM.Verify.readPubkey s inv.progKeyPtr = splTokenProgId`. -/
theorem isSplTokenV1Inv_of_readPubkey (s : SvmState) (inv : CpiInvocation)
    (h : LeanSVM.Verify.readPubkey s inv.progKeyPtr = splTokenProgId) :
    isSplTokenV1Inv s.mem inv := by
  unfold isSplTokenV1Inv
  unfold LeanSVM.Verify.readPubkey splTokenProgId at h
  simp only [Pubkey.mk.injEq] at h
  rw [memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU64_eq_readU64]
  exact h

/-- `memReadU32` equals `SvmState.readU32`. -/
theorem memReadU32_eq_readU32 (s : SvmState) (p : UInt64) :
    memReadU32 s.mem p = s.readU32 p := rfl

/-- Helper: `isSystemProgInv` from `LeanSVM.Verify.readPubkey s inv.progKeyPtr = Pubkey.zero`. -/
theorem isSystemProgInv_of_zero (s : SvmState) (inv : CpiInvocation)
    (h : LeanSVM.Verify.readPubkey s inv.progKeyPtr = Pubkey.zero) :
    isSystemProgInv s.mem inv := by
  unfold isSystemProgInv memIsZero32
  unfold LeanSVM.Verify.readPubkey Pubkey.zero at h
  simp only [Pubkey.mk.injEq] at h
  rw [memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU64_eq_readU64,
      h.1, h.2.1, h.2.2.1, h.2.2.2]
  rfl

private theorem memReadBytes_add (mem : UInt64 → UInt8) (p : UInt64) (a b : Nat) :
    memReadBytes mem p (a + b) = memReadBytes mem p a ++ memReadBytes mem (p + UInt64.ofNat a) b := by
  induction a generalizing p with
  | zero => simp [memReadBytes]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    unfold memReadBytes
    simp only [List.cons_append, List.cons.injEq, true_and]
    rw [ih (p + 1), u64_add_assoc]
    have hEq : (1 : UInt64) + UInt64.ofNat a = UInt64.ofNat (a + 1) := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_comm]
    rw [hEq]; cases b <;> rfl

private theorem bv_getLsbD_of_ge {n : Nat} (v : BitVec n) (i : Nat) (hi : n ≤ i) :
    v.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hi))

theorem u32_byte0 (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24).toUInt8 = b0 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk]

private theorem u32_byte1 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) >>> 8).toUInt8 = b1 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk, show 8 + k < 32 by omega, show ¬ (8 + k < 8) by omega, show 8 + k < 16 by omega,
    show ¬ (24 ≤ 8 + k) by omega]

private theorem u32_byte2 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) >>> 16).toUInt8 = b2 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk, show 16 + k < 32 by omega, show ¬ (16 + k < 8) by omega, show ¬ (16 + k < 16) by omega,
    show 16 + k < 24 by omega,
    bv_getLsbD_of_ge b0.toBitVec (16 + k) (by omega),
    bv_getLsbD_of_ge b1.toBitVec (16 + k - 8) (by omega)]

private theorem u32_byte3 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) >>> 24).toUInt8 = b3 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk, show 24 + k < 32 by omega, show ¬ (24 + k < 8) by omega, show ¬ (24 + k < 16) by omega,
    show ¬ (24 + k < 24) by omega,
    bv_getLsbD_of_ge b0.toBitVec (24 + k) (by omega),
    bv_getLsbD_of_ge b1.toBitVec (24 + k - 8) (by omega),
    bv_getLsbD_of_ge b2.toBitVec (24 + k - 16) (by omega)]

private theorem u64_lo_byte (lo hi : UInt32) (sh : UInt64) (hsh : sh.toNat ≤ 24) :
    ((lo.toUInt64 ||| hi.toUInt64 <<< 32) >>> sh).toUInt8 =
      (lo >>> sh.toUInt32).toUInt8 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hsh64 : sh.toNat % 64 = sh.toNat := Nat.mod_eq_of_lt (by omega)
  have hsh32 : sh.toNat % 32 = sh.toNat := Nat.mod_eq_of_lt (by omega)
  simp [hk, hsh64, hsh32, show sh.toNat + k < 64 by omega, show sh.toNat + k < 32 by omega]

private theorem u64_hi_byte (lo hi : UInt32) (sh : UInt64) (hshLo : 32 ≤ sh.toNat) (hshHi : sh.toNat ≤ 56) :
    ((lo.toUInt64 ||| hi.toUInt64 <<< 32) >>> sh).toUInt8 =
      (hi >>> UInt32.ofNat (sh.toNat - 32)).toUInt8 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hsh64 : sh.toNat % 64 = sh.toNat := Nat.mod_eq_of_lt (by omega)
  have hmod : (sh.toNat - 32) % 32 = sh.toNat - 32 := Nat.mod_eq_of_lt (by omega)
  simp [hk, hsh64, hmod, show sh.toNat + k < 64 by omega, show ¬ (sh.toNat + k < 32) by omega,
    show sh.toNat - 32 + k < 32 by omega, show sh.toNat + k - 32 = sh.toNat - 32 + k by omega,
    bv_getLsbD_of_ge lo.toBitVec (sh.toNat + k) (by omega)]

/-- Bridge: `memReadBytes mem p 4 = u32ToLeBytes (s.readU32 p)`. -/
theorem memReadBytes_4_eq_u32ToLeBytes (s : SvmState) (p : UInt64) :
    memReadBytes s.mem p 4 = u32ToLeBytes (s.readU32 p) := by
  have h1 : p + 1 + 1 = p + 2 := u64_add_assoc p 1 1
  have h2 : p + 2 + 1 = p + 3 := u64_add_assoc p 2 1
  simp only [memReadBytes, u32ToLeBytes, SvmState.readU32, h1, h2, List.cons.injEq, and_true]
  exact ⟨(u32_byte0 _ _ _ _).symm, (u32_byte1 _ _ _ _).symm, (u32_byte2 _ _ _ _).symm, (u32_byte3 _ _ _ _).symm⟩

private theorem memReadBytes_8_eq_u64ToLeBytes (s : SvmState) (p : UInt64) :
    memReadBytes s.mem p 8 = u64ToLeBytes (s.readU64 p) := by
  have h1 : p + 1 + 1 = p + 2 := u64_add_assoc p 1 1
  have h2 : p + 2 + 1 = p + 3 := u64_add_assoc p 2 1
  have h3 : p + 3 + 1 = p + 4 := u64_add_assoc p 3 1
  have h4 : p + 4 + 1 = p + 5 := u64_add_assoc p 4 1
  have h5 : p + 5 + 1 = p + 6 := u64_add_assoc p 5 1
  have h6 : p + 6 + 1 = p + 7 := u64_add_assoc p 6 1
  have h42 : p + 4 + 2 = p + 6 := u64_add_assoc p 4 2
  have h43 : p + 4 + 3 = p + 7 := u64_add_assoc p 4 3
  simp only [memReadBytes, u64ToLeBytes, h1, h2, h3, h4, h5, h6, List.cons.injEq, and_true]
  unfold SvmState.readU64
  have hb0 : ((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32).toUInt8 = s.mem p := by
    have := u64_lo_byte (s.readU32 p) (s.readU32 (p + 4)) 0 (by decide)
    simp only [UInt64.shiftRight_zero, show (0 : UInt64).toUInt32 = 0 from rfl, UInt32.shiftRight_zero] at this
    rw [this]; unfold SvmState.readU32; exact u32_byte0 _ _ _ _
  have hb1 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 8).toUInt8 = s.mem (p + 1) := by
    rw [u64_lo_byte _ _ 8 (by decide)]; unfold SvmState.readU32; exact u32_byte1 _ _ _ _
  have hb2 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 16).toUInt8 = s.mem (p + 2) := by
    rw [u64_lo_byte _ _ 16 (by decide)]; unfold SvmState.readU32; exact u32_byte2 _ _ _ _
  have hb3 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 24).toUInt8 = s.mem (p + 3) := by
    rw [u64_lo_byte _ _ 24 (by decide)]; unfold SvmState.readU32; exact u32_byte3 _ _ _ _
  have hb4 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 32).toUInt8 = s.mem (p + 4) := by
    rw [u64_hi_byte _ _ 32 (by decide) (by decide)]; unfold SvmState.readU32
    simp only [show (32 : UInt64).toNat - 32 = 0 from rfl, show UInt32.ofNat 0 = 0 from rfl, UInt32.shiftRight_zero]
    exact u32_byte0 _ _ _ _
  have hb5 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 40).toUInt8 = s.mem (p + 5) := by
    rw [u64_hi_byte _ _ 40 (by decide) (by decide)]; unfold SvmState.readU32
    rw [h4, h42, h43]; exact u32_byte1 _ _ _ _
  have hb6 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 48).toUInt8 = s.mem (p + 6) := by
    rw [u64_hi_byte _ _ 48 (by decide) (by decide)]; unfold SvmState.readU32
    rw [h4, h42, h43]; exact u32_byte2 _ _ _ _
  have hb7 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 56).toUInt8 = s.mem (p + 7) := by
    rw [u64_hi_byte _ _ 56 (by decide) (by decide)]; unfold SvmState.readU32
    rw [h4, h42, h43]; exact u32_byte3 _ _ _ _
  exact ⟨hb0.symm, hb1.symm, hb2.symm, hb3.symm, hb4.symm, hb5.symm, hb6.symm, hb7.symm⟩

/-- Bridge: `memReadBytes mem p 32 = pubkeyToBytes (LeanSVM.Verify.readPubkey s p)`. -/
theorem memReadBytes_32_eq_pubkeyToBytes (s : SvmState) (p : UInt64) :
    memReadBytes s.mem p 32 = pubkeyToBytes (LeanSVM.Verify.readPubkey s p) := by
  have h32 : (32 : Nat) = 8 + (8 + (8 + 8)) := rfl
  rw [h32, memReadBytes_add, memReadBytes_add, memReadBytes_add,
      show p + UInt64.ofNat 8 = p + 8 from rfl,
      show p + 8 + UInt64.ofNat 8 = p + 16 by rw [u64_add_assoc]; rfl,
      show p + 16 + UInt64.ofNat 8 = p + 24 by rw [u64_add_assoc]; rfl,
      memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes,
      memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes]
  unfold pubkeyToBytes LeanSVM.Verify.readPubkey
  simp [List.append_assoc]

/-- Tight non-native `delOpt = 0` corollary of `defaultCpiHandler_splTransferChecked_ok`:
    when `memReadU32 mem (src.dataPtr + 72) = 0`, `isDelegate = false` so `m0 = mem`,
    meaning ONLY `[src.dataPtr + 64, +72)` and `[dst.dataPtr + 64, +72)` are modified! -/
theorem defaultCpiHandler_splTransferChecked_delZero_frame
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen ≥ 10)
    (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem'))
    (hDel0 : memReadU32 mem (src.dataPtr + 72) = 0)
    (hNonNat : memReadU32 mem (src.dataPtr + 109) = 0)
    (hSrcNW : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hDstNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64) :
    memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∧
    (∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
      mem' x = mem x) := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hLen1 : ¬ (inv.dataLen < 1) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
  have hLen10 : ¬ (inv.dataLen < 10) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
    show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
  by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
      mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
      !memEq32 mem src.dataPtr mint.keyPtr) = true
  · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
  · simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hAccBad : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
        cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
        memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
        (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
        memEq32 mem src.dataPtr dst.dataPtr)) = true
    · simp only [hAccBad, ↓reduceIte] at hOk; cases hOk
    · simp only [hAccBad, Bool.false_eq_true, ↓reduceIte, hNonNat, hDel0,
        show ((0 : UInt32) != 0) = false by decide,
        show ((0 : UInt32) == 1) = false by decide,
        Bool.and_false, Bool.false_and, Bool.not_false] at hOk
      by_cases hNatMis : (false != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
      · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
      · simp only [hNatMis, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hNotOwn : (!memEq32 mem (src.dataPtr + 32) auth.keyPtr && true) = true
        · simp only [hNotOwn, ↓reduceIte] at hOk; cases hOk
        · simp only [hNotOwn, Bool.false_eq_true, ↓reduceIte] at hOk
          have hOwnT : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true := by
            cases hq : memEq32 mem (src.dataPtr + 32) auth.keyPtr <;> simp [hq] at hNotOwn ⊢
          by_cases hBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
          · simp only [hBal, ↓reduceIte] at hOk; cases hOk
          · simp only [hBal, ↓reduceIte] at hOk
            by_cases hSelf : memEq32 mem src.keyPtr dst.keyPtr = true
            · simp only [hSelf, ↓reduceIte] at hOk; injection hOk with _ hm; subst hm
              exact ⟨hOwnT, fun _ _ _ => rfl⟩
            · simp only [hSelf, Bool.false_eq_true, ↓reduceIte] at hOk
              by_cases hOv : memReadU64 (memWriteU64 mem (src.dataPtr + 64)
                  (memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1))) (dst.dataPtr + 64) +
                  memReadU64 mem (inv.dataPtr + 1) <
                  memReadU64 (memWriteU64 mem (src.dataPtr + 64)
                    (memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1))) (dst.dataPtr + 64)
              · simp only [hOv, ↓reduceIte] at hOk; cases hOk
              · simp only [hOv, ↓reduceIte] at hOk
                injection hOk with _ hm; subst hm
                refine ⟨hOwnT, fun x hxS hxD => ?_⟩
                rw [memWriteU64_outside _ (dst.dataPtr + 64) x _ hDstNW hxD,
                    memWriteU64_outside mem (src.dataPtr + 64) x _ hSrcNW hxS]

/-- General frame of `defaultCpiHandler_splTransferChecked` (valid EVEN for native wSOL and
    delegated transfers!): ONLY `[src.dataPtr + 64, +129)`, `[dst.dataPtr + 64, +72)`,
    `[src.lamportsPtr, +8)`, and `[dst.lamportsPtr, +8)` can change, AND
    `(srcIsNative = 0) ↔ (dstIsNative = 0)` AND `(isOwner ∨ delOpt = 1)`! -/
theorem defaultCpiHandler_splTransferChecked_general_frame
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen ≥ 10)
    (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem'))
    (hSrcDNW : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64)
    (hDstDNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hSrcLNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDstLNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64) :
    ((memReadU32 mem (src.dataPtr + 109) != 0) = (memReadU32 mem (dst.dataPtr + 109) != 0)) ∧
    (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨ memReadU32 mem (src.dataPtr + 72) = 1) ∧
    (∀ x : UInt64,
      ¬ inSpan (src.dataPtr + 64) 65 x →
      ¬ inSpan (dst.dataPtr + 64) 8 x →
      ¬ inSpan src.lamportsPtr 8 x →
      ¬ inSpan dst.lamportsPtr 8 x →
      mem' x = mem x) := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hLen1 : ¬ (inv.dataLen < 1) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
  have hLen10 : ¬ (inv.dataLen < 10) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
    show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
  by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
      mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
      !memEq32 mem src.dataPtr mint.keyPtr) = true
  · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
  · simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hAccBad : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
        cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
        memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
        (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
        memEq32 mem src.dataPtr dst.dataPtr)) = true
    · simp only [hAccBad, ↓reduceIte] at hOk; cases hOk
    · simp only [hAccBad, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) !=
          (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
      · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
      · simp only [hNatMis, Bool.false_eq_true, ↓reduceIte] at hOk
        have hNatEq : (memReadU32 mem (src.dataPtr + 109) != 0) = (memReadU32 mem (dst.dataPtr + 109) != 0) := by
          cases ha : (memReadU32 mem (src.dataPtr + 109) != 0) <;>
          cases hb : (memReadU32 mem (dst.dataPtr + 109) != 0) <;> simp [ha, hb] at hNatMis ⊢
        by_cases hNoAuth : (!memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
            !(!memEq32 mem (src.dataPtr + 32) auth.keyPtr && (memReadU32 mem (src.dataPtr + 72) == 1) &&
              memEq32 mem (src.dataPtr + 76) auth.keyPtr &&
              decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1)))) = true
        · simp only [hNoAuth, ↓reduceIte] at hOk; cases hOk
        · simp only [hNoAuth, Bool.false_eq_true, ↓reduceIte] at hOk
          have hAuth : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨
              memReadU32 mem (src.dataPtr + 72) = 1 := by
            by_cases ho : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true
            · exact Or.inl ho
            · right
              have hoF : memEq32 mem (src.dataPtr + 32) auth.keyPtr = false := by
                cases hq : memEq32 mem (src.dataPtr + 32) auth.keyPtr <;> simp [hq] at ho ⊢
              simp only [hoF, Bool.not_false, Bool.true_and, Bool.not_eq_true'] at hNoAuth
              have hDelT : ((memReadU32 mem (src.dataPtr + 72) == 1) &&
                  memEq32 mem (src.dataPtr + 76) auth.keyPtr &&
                  decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))) = true := by
                cases hd : ((memReadU32 mem (src.dataPtr + 72) == 1) &&
                    memEq32 mem (src.dataPtr + 76) auth.keyPtr &&
                    decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1)))
                · exact absurd hd hNoAuth
                · rfl
              simp only [Bool.and_eq_true] at hDelT
              exact beq_iff_eq.mp hDelT.1.1
          refine ⟨hNatEq, hAuth, ?_⟩
          by_cases hBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
          · simp only [hBal, ↓reduceIte] at hOk; cases hOk
          · simp only [hBal, ↓reduceIte] at hOk
            by_cases hSelf : memEq32 mem src.keyPtr dst.keyPtr = true
            · simp only [hSelf, ↓reduceIte] at hOk; injection hOk with _ hm; subst hm
              intro _ _ _ _ _; rfl
            · simp only [hSelf, Bool.false_eq_true, ↓reduceIte] at hOk
              have hIn8 : ∀ x, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (src.dataPtr + 64) 8 x := by
                intro x hx hin; apply hx; unfold inSpan at hin ⊢
                have h8 : (8 : UInt64).toNat = 8 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl; omega
              have hSrc64_121 : src.dataPtr + 121 = (src.dataPtr + 64) + 57 := (u64_add_assoc src.dataPtr 64 57).symm
              have hSrc64_72 : src.dataPtr + 72 = (src.dataPtr + 64) + 8 := (u64_add_assoc src.dataPtr 64 8).symm
              have h121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by
                rw [hSrc64_121, u64_add_toNat_noWrap (by have : (57 : UInt64).toNat = 57 := rfl; omega)]
                have : (57 : UInt64).toNat = 57 := rfl; omega
              have h72NW : (src.dataPtr + 72).toNat + 36 ≤ 2 ^ 64 := by
                rw [hSrc64_72, u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]
                have : (8 : UInt64).toNat = 8 := rfl; omega
              have hM0Frame : ∀ (isDel : Bool) (newDel : UInt64) (x : UInt64),
                  ¬ inSpan (src.dataPtr + 64) 65 x →
                  (if isDel = true then
                    if (newDel == 0) = true then
                      memZeroBytes (memWriteU64 mem (src.dataPtr + 121) newDel) (src.dataPtr + 72) 36
                    else memWriteU64 mem (src.dataPtr + 121) newDel
                  else mem) x = mem x := by
                intro isDel newDel x hx
                have hx121 : ¬ inSpan (src.dataPtr + 121) 8 x := by
                  intro hin; apply hx; unfold inSpan at hin ⊢
                  rw [hSrc64_121, u64_add_toNat_noWrap (by have : (57 : UInt64).toNat = 57 := rfl; omega)] at hin
                  have : (8 : UInt64).toNat = 8 := rfl; have : (57 : UInt64).toNat = 57 := rfl; have : (65 : UInt64).toNat = 65 := rfl; omega
                have hx72 : ¬ inSpanNat (src.dataPtr + 72) 36 x := by
                  intro hin; apply hx; unfold inSpanNat at hin; unfold inSpan
                  rw [hSrc64_72, u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)] at hin
                  have : (8 : UInt64).toNat = 8 := rfl; have : (65 : UInt64).toNat = 65 := rfl; omega
                split
                · split
                  · rw [memZeroBytes_outside _ _ x 36 h72NW hx72, memWriteU64_outside mem _ x _ h121NW hx121]
                  · exact memWriteU64_outside mem _ x _ h121NW hx121
                · rfl
              let m0 :=
                if (!memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
                    (memReadU32 mem (src.dataPtr + 72) == 1) &&
                    memEq32 mem (src.dataPtr + 76) auth.keyPtr &&
                    decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))) = true then
                  if (memReadU64 mem (src.dataPtr + 121) - memReadU64 mem (inv.dataPtr + 1) == 0) = true then
                    memZeroBytes (memWriteU64 mem (src.dataPtr + 121)
                      (memReadU64 mem (src.dataPtr + 121) - memReadU64 mem (inv.dataPtr + 1)))
                      (src.dataPtr + 72) 36
                  else memWriteU64 mem (src.dataPtr + 121)
                    (memReadU64 mem (src.dataPtr + 121) - memReadU64 mem (inv.dataPtr + 1))
                else mem
              let m1 := memWriteU64 m0 (src.dataPtr + 64)
                (memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1))
              let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
              let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + memReadU64 mem (inv.dataPtr + 1))
              change (if dstAmt + memReadU64 mem (inv.dataPtr + 1) < dstAmt then (1, mem)
                else if (memReadU32 mem (src.dataPtr + 109) != 0) = true then
                  if (decide (memReadU64 m2 src.lamportsPtr < memReadU64 mem (inv.dataPtr + 1)) ||
                      decide (memReadU64 m2 dst.lamportsPtr + memReadU64 mem (inv.dataPtr + 1) <
                        memReadU64 m2 dst.lamportsPtr)) = true then (1, mem)
                  else (0, memWriteU64 (memWriteU64 m2 src.lamportsPtr
                    (memReadU64 m2 src.lamportsPtr - memReadU64 mem (inv.dataPtr + 1)))
                    dst.lamportsPtr (memReadU64 m2 dst.lamportsPtr + memReadU64 mem (inv.dataPtr + 1)))
                else (0, m2)) = (0, mem') at hOk
              by_cases hOv : dstAmt + memReadU64 mem (inv.dataPtr + 1) < dstAmt
              · simp -zeta only [hOv, ↓reduceIte] at hOk; cases hOk
              · simp -zeta only [hOv, ↓reduceIte] at hOk
                have hM2Frame : ∀ x, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
                    m2 x = mem x := by
                  intro x hxS hxD
                  dsimp only [m2, m1]
                  rw [memWriteU64_outside _ (dst.dataPtr + 64) x _ hDstDNW hxD,
                      memWriteU64_outside _ (src.dataPtr + 64) x _ (by omega) (hIn8 x hxS)]
                  exact hM0Frame _ _ x hxS
                by_cases hNat : (memReadU32 mem (src.dataPtr + 109) != 0) = true
                · simp -zeta only [hNat, ↓reduceIte] at hOk
                  by_cases hLamBad : (decide (memReadU64 m2 src.lamportsPtr < memReadU64 mem (inv.dataPtr + 1)) ||
                      decide (memReadU64 m2 dst.lamportsPtr + memReadU64 mem (inv.dataPtr + 1) <
                        memReadU64 m2 dst.lamportsPtr)) = true
                  · simp -zeta only [hLamBad, ↓reduceIte] at hOk; cases hOk
                  · simp -zeta only [hLamBad, Bool.false_eq_true, ↓reduceIte] at hOk
                    injection hOk with _ hm; subst hm
                    intro x hxS hxD hxSL hxDL
                    rw [memWriteU64_outside _ dst.lamportsPtr x _ hDstLNW hxDL,
                        memWriteU64_outside _ src.lamportsPtr x _ hSrcLNW hxSL]
                    exact hM2Frame x hxS hxD
                · simp -zeta only [hNat, Bool.false_eq_true, ↓reduceIte] at hOk
                  injection hOk with _ hm; subst hm
                  intro x hxS hxD _ _
                  exact hM2Frame x hxS hxD

end Percolator.Verify.ChainCpi
