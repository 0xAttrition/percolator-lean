import Percolator.Verify.TypedKernelSpecs
import Percolator.Layout
import LeanSVM.Verify
import Percolator.Core.VaultOps
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.TxCommitFrame
import LeanSVM.Verify.SvmPeel

namespace Percolator.Verify.TypedVaultSpecs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open Percolator.Core.VaultOps
open Percolator.Core.Kernels hiding getClockSlot

/-- The sum is in `Nat`, so conservation cannot hold by wrapping a bucket total. -/
def Conserves (d : Dex) : Prop :=
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat

private abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7

/-- Wire slots for the counterparty token account, quote mint, and vault. -/
structure TransferSlots where
  counterparty : Fin 7
  mint : Fin 7
  vault : Fin 7

def vaultSlots : TransferSlots := ⟨3, 4, 5⟩
def rewardSlots : TransferSlots := ⟨5, 3, 4⟩

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}

theorem kernel_checkToken_iff (tok : AccountView) (s s' : SvmState) :
    checkTokenProg tok s = .ok () s' ↔ accKey s tok = splTokenProgId ∧ s' = s := by
  unfold checkTokenProg accKey readPubkey splTokenProgId
  simp only [bind_ok_iff, loadU64_ok_iff, require_ok_iff, beq_iff_eq]
  have e0 : SPL_TOK_W0 = CPI.TOKEN_PROG_W0 := rfl
  have e1 : SPL_TOK_W1 = CPI.TOKEN_PROG_W1 := rfl
  have e2 : SPL_TOK_W2 = CPI.TOKEN_PROG_W2 := rfl
  have e3 : SPL_TOK_W3 = CPI.TOKEN_PROG_W3 := rfl
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨h0, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨h1, rfl⟩,
            _, _, ⟨rfl, rfl⟩, _, _, ⟨h2, rfl⟩, _, _, ⟨rfl, rfl⟩, h3, rfl⟩
    rw [u64_add_0] at h0; rw [h0, h1, h2, h3, e0, e1, e2, e3]; exact ⟨rfl, rfl⟩
  · rintro ⟨hEq, rfl⟩
    injection hEq with h0 h1 h2 h3
    exact ⟨_, _, ⟨rfl, rfl⟩, (), _, ⟨by rw [u64_add_0, h0, e0], rfl⟩,
      _, _, ⟨rfl, rfl⟩, (), _, ⟨by rw [h1, e1], rfl⟩,
      _, _, ⟨rfl, rfl⟩, (), _, ⟨by rw [h2, e2], rfl⟩,
      _, _, ⟨rfl, rfl⟩, by rw [h3, e3], rfl⟩

private theorem kernel_pubkeyIsZero_ok_iff (p : Ptr) (r : Bool) (s s' : SvmState) :
    pubkeyIsZero p s = .ok r s' ↔ r = decide (readPubkey s p = Pubkey.zero) ∧ s' = s := by
  unfold pubkeyIsZero
  simp only [bind_ok_iff, loadU64_ok_iff, pure_ok_iff]
  have hBool : ∀ st : SvmState,
      ((st.readU64 (p + 0) ||| st.readU64 (p + 8) ||| st.readU64 (p + 16) ||| st.readU64 (p + 24)) == 0) =
      decide (readPubkey st p = Pubkey.zero) := by
    intro st; have hMem := memIsZero32_iff_readPubkey st p
    unfold memIsZero32 memReadU64 at hMem; rw [u64_add_0]
    cases hb : ((st.readU64 p ||| st.readU64 (p + 8) ||| st.readU64 (p + 16) ||| st.readU64 (p + 24)) == 0)
    · symm; exact decide_eq_false fun hEq => by
        have := hMem.mpr hEq
        change ((st.readU64 p ||| st.readU64 (p + 8) ||| st.readU64 (p + 16) ||| st.readU64 (p + 24)) == 0) = true at this
        rw [hb] at this; cases this
    · symm; exact decide_eq_true (hMem.mp hb)
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨hBool s', rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, (hBool s').symm, rfl⟩

/-- `Kernels.getClockSlot` and `LeanSVM.getClockSlot` agree on every successful read.
    The error code differs, and that code is irrelevant once `sysGetClock` returns 0. -/
private theorem kernel_getClock_iff (slot : UInt64) (s s' : SvmState) :
    Percolator.Core.Kernels.getClockSlot s = .ok slot s' ↔
      LeanSVM.getClockSlot s = .ok slot s' :=
  by
    unfold Percolator.Core.Kernels.getClockSlot LeanSVM.getClockSlot LeanSVM.getClock loadU64
    simp only [bind_ok_iff, require_ok_iff, u64_add_0]

private theorem checkVault_ok {d mint vault tok : Ptr} {s s' : SvmState}
    (h : checkDexVaultAndMint d mint vault tok s = .ok () s') :
    accKey s tok = splTokenProgId ∧ accKey s mint = (Dex.read s d).quoteMint ∧
      accKey s vault = (Dex.read s d).vaultPda ∧ s' = s := by
  -- Each inlined `requireNonDup` is its own bind, and that bind's body is
  -- `rawLoadU8 >>= require`, so the marker check is one bind inside the outer one.
  unfold checkDexVaultAndMint AccountView.requireNonDup at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h0, h⟩
  rw [bind_ok_iff] at h0; rcases h0 with ⟨_, _, hL, hR⟩
  rcases (rawLoadU8_ok_iff ..).mp hL with ⟨rfl, rfl⟩
  rcases (require_ok_iff ..).mp hR with ⟨_, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h0, h⟩
  rw [bind_ok_iff] at h0; rcases h0 with ⟨_, _, hL, hR⟩
  rcases (rawLoadU8_ok_iff ..).mp hL with ⟨rfl, rfl⟩
  rcases (require_ok_iff ..).mp hR with ⟨_, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h0, h⟩
  rw [bind_ok_iff] at h0; rcases h0 with ⟨_, _, hL, hR⟩
  rcases (rawLoadU8_ok_iff ..).mp hL with ⟨rfl, rfl⟩
  rcases (require_ok_iff ..).mp hR with ⟨_, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨⟨⟩, _, hT, h⟩
  rcases (kernel_checkToken_iff ..).mp hT with ⟨ht, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨⟨⟩, _, hM, h⟩
  rcases (requireKeyEq_ok_iff ..).mp hM with ⟨hm, rfl⟩
  rcases (requireKeyEq_ok_iff ..).mp h with ⟨hv, rfl⟩
  refine ⟨ht, ?_, ?_, rfl⟩
  · unfold Dex.ptr_quoteMint at hm
    simpa only [accKey, Dex.read] using hm
  · unfold Dex.ptr_vaultPda at hv
    simpa only [accKey, Dex.read] using hv

/-- `LeanSVM.Verify.checkOwnedMagic` reads only memory and returns the start state. -/
private theorem verify_checkOwnedMagic_ok_iff (acc : AccountView) (progId exactLen : UInt64)
    (magic : UInt32) (err : UInt64) (s s' : SvmState) :
    checkOwnedMagic acc progId exactLen magic err s = .ok () s' ↔
      readPubkey s (AccountView.ownerPtr acc) = readPubkey s progId ∧
      s.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧
      s.readU32 (AccountView.dataPtr acc) = magic ∧ s' = s := by
  unfold checkOwnedMagic checkOwned checkMagic AccountView.dataLen AccountView.readDataU32
  constructor
  · intro h
    rw [bind_ok_iff] at h; rcases h with ⟨⟨⟩, s1, hOwned, h⟩
    rw [bind_ok_iff] at hOwned; rcases hOwned with ⟨⟨⟩, s0, hOwn, hLenChk⟩
    rcases (requireKeyEq_ok_iff ..).mp hOwn with ⟨hO, rfl⟩
    rw [bind_ok_iff] at hLenChk; rcases hLenChk with ⟨dlen, s2, hLen, hEq⟩
    rcases (rawLoadU64_ok_iff ..).mp hLen with ⟨rfl, rfl⟩
    rcases (require_ok_iff ..).mp hEq with ⟨hE, rfl⟩
    rw [bind_ok_iff] at h; rcases h with ⟨m, s3, hM, h⟩
    rcases (rawLoadU32_ok_iff ..).mp hM with ⟨rfl, rfl⟩
    rcases (require_ok_iff ..).mp h with ⟨hMag, rfl⟩
    exact ⟨hO, of_decide_eq_true (beq_iff_eq.mp hE), of_decide_eq_true (beq_iff_eq.mp hMag), rfl⟩
  · rintro ⟨hO, hE, hMag, rfl⟩
    rw [bind_ok_iff]
    refine ⟨(), s', ?_, ?_⟩
    · rw [bind_ok_iff]
      refine ⟨(), s', (requireKeyEq_ok_iff ..).mpr ⟨hO, rfl⟩, ?_⟩
      rw [bind_ok_iff]
      exact ⟨s'.readU64 (acc + ABI.accDataLenOffset), s', (rawLoadU64_ok_iff ..).mpr ⟨rfl, rfl⟩,
        (require_ok_iff ..).mpr ⟨beq_iff_eq.mpr hE, rfl⟩⟩
    · rw [bind_ok_iff]
      exact ⟨s'.readU32 (acc + (ABI.accDataOffset + 0)), s', (rawLoadU32_ok_iff ..).mpr ⟨rfl, rfl⟩,
        (require_ok_iff ..).mpr ⟨beq_iff_eq.mpr hMag, rfl⟩⟩

/-- A pure slot check on `serializeTxWithCpi` is the same check on `serializeTx`:
    both states share `.mem`, and the returned state keeps the caller handler. -/
private theorem signer_here {b : Slots c metas signers ix pid} {i : Fin 7}
    {err : UInt64} {s : SvmState} (nd : b.nonDup i = true)
    (h : checkSigner (b.slotPtr i.val) err (b.sPreCpi hCpi) = .ok () s) :
    b.key i ∈ signers ∧ s = b.sPreCpi hCpi := by
  unfold checkSigner at h
  rcases (requireSigner_ok_iff ..).mp h with ⟨hne, rfl⟩
  have hpre : checkSigner (b.slotPtr i.val) err b.sPre = .ok () b.sPre := by
    unfold checkSigner
    exact (requireSigner_ok_iff ..).mpr ⟨hne, rfl⟩
  exact ⟨(b.lift_checkSigner nd hpre).1, rfl⟩

private theorem writable_here {b : Slots c metas signers ix pid} {i : Fin 7}
    {err : UInt64} {s : SvmState} (nd : b.nonDup i = true)
    (h : checkWritable (b.slotPtr i.val) err (b.sPreCpi hCpi) = .ok () s) :
    metaIsWritable metas (b.key i) = true ∧ s = b.sPreCpi hCpi := by
  unfold checkWritable at h
  rcases (requireWritable_ok_iff ..).mp h with ⟨hne, rfl⟩
  have hpre : checkWritable (b.slotPtr i.val) err b.sPre = .ok () b.sPre := by
    unfold checkWritable
    exact (requireWritable_ok_iff ..).mpr ⟨hne, rfl⟩
  exact ⟨(b.lift_checkWritable nd hpre).1, rfl⟩


private theorem amount_read (b : Slots c metas signers ix pid)
    (h : 9 ≤ UInt64.ofNat ix.size) :
    (b.sPreCpi hCpi).readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 := by
  refine (b.sPreCpi_readU64 hCpi _).trans ?_
  have hr : readIxU64 ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ 1 Err.invalidInstructionData b.sPre =
      .ok (b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1)) b.sPre := by
    unfold readIxU64
    rw [bind_ok_iff]
    exact ⟨(), b.sPre, (require_ok_iff ..).mpr ⟨by exact decide_eq_true h, rfl⟩,
      (loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩⟩
  exact (readIxU64_pre b (off := 1) (by decide) hr).2.2

private theorem acct_eq {b : Slots c metas signers ix pid} {i : Fin 7} {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) : b.acct i = a := by
  unfold TxSlotBundle.acct Chain.acctOrEmpty
  rw [ha]

private theorem codec_pre {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) {i : Fin 7} {a : ChainAcct}
    (nd : b.nonDup i = true) (ha : c.accts (b.key i) = some a)
    (hv : SpanValid (b.dataPtr i.val) codec.size) (hs : codec.size.toNat ≤ a.data.size) :
    codec.readBytes a.data = codec.read b.sPre (b.dataPtr i.val) := by
  apply codec.readBytes_eq hv
  intro j hj
  have hi := b.slot_info nd
  change _ = b.sPre.mem (b.dataPtr i.val + UInt64.ofNat j)
  rw [← acct_eq ha]
  exact (hi.2.2.2.2.2.2.2.2.2 j (by rw [acct_eq ha]; omega)).symm

private theorem keep_read {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) {i : Fin 7} (nd : b.nonDup i = true)
    {s t : SvmState} {dirty : List Nat} (hf : MemStackOr s t (b.inDirtySlots dirty))
    (hc : i.val ∉ dirty) (hv : SpanValid (b.dataPtr i.val) codec.size)
    (hs : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) := by
  apply codec.read_local hv
  have hi := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  change (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at hi
  have hn : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact fun x hx => (b.slot_unchanged_of_memStackOr hf nd hc).2 x
    (by unfold inSpan at hx ⊢; rw [hn]; omega)

private theorem keep_after_write {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) {i j : Fin 7} (nd : b.nonDup i = true)
    {s t : SvmState} (hf : MemStackOr s t (b.inDirtyDataSlots [j.val]))
    (hne : i ≠ j) (hv : SpanValid (b.dataPtr i.val) codec.size)
    (hs : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  keep_read codec b nd (hf.weaken fun _ h => b.inDirtyDataSlots_sub_inDirtySlots h)
    (fun h => hne (Fin.ext (List.mem_singleton.mp h))) hv hs

private theorem widen_data (b : Slots c metas signers ix pid)
    {s t : SvmState} {xs ys : List Nat} (h : MemStackOr s t (b.inDirtyDataSlots xs))
    (hs : ∀ n ∈ xs, n ∈ ys) : MemStackOr s t (b.inDirtyDataSlots ys) :=
  h.weaken fun _ ⟨i, hi, hn, hx⟩ => ⟨i, hs _ hi, hn, hx⟩

/-- Scope of LeanSVM's balance readback for SPL Token v1 transfers. -/
structure StandardTransfer (b : Slots c metas signers ix pid) (src dst mint : Fin 7) : Prop where
  source : (b.acct src).isInitSplTokenV1
  destination : (b.acct dst).isInitSplTokenV1
  noDelegate : (b.acct src).splDelegateOpt = 0
  nonNative : (b.acct src).splIsNative = 0
  mintSize : 82 ≤ (b.acct mint).data.size

local macro "peel" h:ident " as " v:ident st:ident step:ident : tactic =>
  `(tactic| (replace $h := (bind_ok_iff ..).mp $h; rcases $h:term with ⟨$v, $st, $step, $h⟩))

local macro "guard" h:ident " as " fact:ident : tactic =>
  `(tactic| (replace $h := SvmPeel.bind_require_ok $h; rcases $h:term with ⟨$fact, $h⟩))

local macro "pure_step" h:ident " with " lemma:term " as " fact:ident : tactic =>
  `(tactic| (
    replace $h := (bind_ok_iff ..).mp $h
    rcases $h:term with ⟨⟨⟩, st, step, $h⟩
    obtain ⟨$fact, hstate⟩ := ($lemma).mp step
    clear step
    subst st))

local macro "read_step" h:ident " with " lemma:term : tactic =>
  `(tactic| (
    replace $h := (bind_ok_iff ..).mp $h
    rcases $h:term with ⟨val, st, step, $h⟩
    obtain ⟨hval, hstate⟩ := ($lemma).mp step
    clear step
    subst val st))

private theorem strict7_of_cpi (hB : AgaveTxBounds c metas signers ix)
    {dupErr : UInt64} {a0 a1 a2 a3 a4 a5 a6 : AccountView} {ixS : LeanSVM.ByteSlice} {p : Ptr}
    {s : SvmState}
    (h : unpack7 ACC_MEM_LO dupErr (serializeTxWithCpi c metas signers ix pid hCpi) =
      .ok (a0, a1, a2, a3, a4, a5, a6, ixS, p) s) :
    s = serializeTxWithCpi c metas signers ix pid hCpi ∧ ∃ b : Slots c metas signers ix pid,
      (∀ i, b.nonDup i = true) ∧ a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧
      a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧
      a5 = b.slotPtr 5 ∧ a6 = b.slotPtr 6 ∧
      ixS = ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ ∧ p = b.progIdPtr := by
  unfold unpack7 at h
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3, m4, m5, m6⟩ :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix pid hCpi hB).parseStrict7_ok h
  have hMeta : 7 ≤ metas.length := by rw [txAccSpecs_length] at hL; exact hL
  exact ⟨rfl, mkStrictBundle hB hMeta
    (fun | ⟨0, _⟩ => m0 | ⟨1, _⟩ => m1 | ⟨2, _⟩ => m2 | ⟨3, _⟩ => m3 |
      ⟨4, _⟩ => m4 | ⟨5, _⟩ => m5 | ⟨6, _⟩ => m6),
    fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ordinary_parse {a0 a1 a2 a3 a4 a5 a6 : AccountView}
    {ixS : LeanSVM.ByteSlice} {p : Ptr} {s : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (h : VaultTransferAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) =
      .ok (a0, a1, a2, a3, a4, a5, a6, ixS, p) s) :
    s = serializeTxWithCpi c metas signers ix pid hCpi ∧ ∃ b : Slots c metas signers ix pid,
      (∀ i, b.nonDup i = true) ∧ a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧
      a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧
      a5 = b.slotPtr 5 ∧ a6 = b.slotPtr 6 ∧
      ixS = ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ ∧ p = b.progIdPtr := by
  unfold VaultTransferAccs.unpack at h
  rw [bind_ok_iff] at h
  rcases h with ⟨⟨a0, a1, a2, a3, a4, a5, a6, ixS, p⟩, s1, hp, hret⟩
  rw [pure_ok_iff] at hret
  rcases hret with ⟨h1, rfl⟩
  cases h1
  exact strict7_of_cpi hB hp

private theorem agree_between (b : Slots c metas signers ix pid) {s t : SvmState}
    {dirty : List Nat} (hf : MemStackOr s t (b.inDirtyDataSlots dirty))
    {i : Fin 7} (nd : b.nonDup i = true) (hc : i.val ∉ dirty)
    {n : Nat} (hn : n ≤ 88 + (b.acct i).data.size) :
    ∀ x, inSpanNat (b.slotPtr i.val) n x → t.mem x = s.mem x := by
  have hi := b.slot_info nd
  have hlen : (UInt64.ofNat (88 + (b.acct i).data.size)).toNat = 88 + (b.acct i).data.size :=
    by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  intro x hx
  exact ((b.slot_unchanged_of_memStackOr
    (hf.weaken fun _ h => b.inDirtyDataSlots_sub_inDirtySlots h) nd hc).1 x
    (by unfold inSpanNat at hx; unfold inSpan; rw [hlen]; omega)).symm

private theorem span_add (b n : UInt64) (h : b.toNat + n.toNat < 2 ^ 64) :
    (b + n).toNat = b.toNat + n.toNat := u64_add_toNat_noWrap h

private abbrev AccountFrame (b : Slots c metas signers ix pid) (dirty : List Nat) (s t : SvmState) :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtyDataSlots dirty x → t.mem x = s.mem x

private theorem AccountFrame.ofWrites {b : Slots c metas signers ix pid} {dirty : List Nat}
    {s t : SvmState} (h : MemStackOr s t (b.inDirtyDataSlots dirty)) : AccountFrame b dirty s t :=
  fun x hx hn => h x (fun he => he.elim (fun hs => by
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega) hn)

/-- Common authority and account bindings recovered from a successful handler. -/
structure Authorization (b : Slots c metas signers ix pid) (slots : TransferSlots) : Prop where
  signer : b.key 2 ∈ signers
  tokenProgram : b.key 6 = splTokenProgId
  quoteMint : b.key slots.mint = (Dex.read b.sPre (b.dataPtr 0)).quoteMint
  vault : b.key slots.vault = (Dex.read b.sPre (b.dataPtr 0)).vaultPda
  distinctTokenAccounts : b.key slots.counterparty ≠ b.key slots.vault

/-- Record updates and token balances, read back from the successful transaction. -/
structure VaultPost {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (post : SvmState) : Prop where
  dex : Dex.read post (b.dataPtr 0) = dexUpdate (Dex.read b.sPre (b.dataPtr 0))
  state : codec.read post (b.dataPtr 1) = stateUpdate (codec.read b.sPre (b.dataPtr 1))
  conservation : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0))
  dexCommit : ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
    Dex.readBytes a.data = dexUpdate (Dex.readBytes (b.acct 0).data)
  conservationCommit : Conserves (Dex.readBytes (b.acct 0).data) →
    ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧ Conserves (Dex.readBytes a.data)
  stateCommit : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
    codec.readBytes a.data = stateUpdate (codec.readBytes (b.acct 1).data)
  debit : ∃ a, (commitTx c metas signers post).accts (b.key src) = some a ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a.splAmount = (b.acct src).splAmount - amount
  credit : ∃ a, (commitTx c metas signers post).accts (b.key dst) = some a ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧ a.splAmount = (b.acct dst).splAmount + amount
  untouched : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst →
    c.accts k = some a → (commitTx c metas signers post).accts k = some a

private structure StateSlot (b : Slots c metas signers ix pid) (i : Fin 7) (sz : UInt64) where
  acct : ChainAcct
  present : c.accts (b.key i) = some acct
  fits : sz.toNat ≤ acct.data.size
  span : SpanValid (b.dataPtr i.val) sz
  writable : metaIsWritable metas (b.key i) = true

private theorem StateSlot.fitsPre {b : Slots c metas signers ix pid} {i : Fin 7} {sz : UInt64}
    (h : StateSlot b i sz) : sz.toNat ≤ (b.acct i).data.size := by rw [acct_eq h.present]; exact h.fits

private theorem accKey_cpi (b : Slots c metas signers ix pid) (p : AccountView) :
    accKey (b.sPreCpi hCpi) p = accKey b.sPre p :=
  b.sPreCpi_readPubkey hCpi _

/-- Typed reads never see the CPI handler (stated for a generic state so `rfl` stays cheap). -/
private theorem dex_withCpi (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    Dex.read { s with cpiHandler := h } p = Dex.read s p := rfl

private theorem header_withCpi (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    PortfolioHeader.read { s with cpiHandler := h } p = PortfolioHeader.read s p := rfl

private theorem market_withCpi (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    Market.read { s with cpiHandler := h } p = Market.read s p := rfl

private theorem leg_withCpi (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    Leg.read { s with cpiHandler := h } p = Leg.read s p := rfl

private theorem cpi_leg (b : Slots c metas signers ix pid) (p : Ptr) :
    Leg.read (b.sPreCpi hCpi) p = Leg.read b.sPre p := leg_withCpi b.sPre hCpi p

private theorem cpi_dex (b : Slots c metas signers ix pid) (p : Ptr) :
    Dex.read (b.sPreCpi hCpi) p = Dex.read b.sPre p := dex_withCpi b.sPre hCpi p

private theorem cpi_header (b : Slots c metas signers ix pid) (p : Ptr) :
    PortfolioHeader.read (b.sPreCpi hCpi) p = PortfolioHeader.read b.sPre p :=
  header_withCpi b.sPre hCpi p

private theorem cpi_market (b : Slots c metas signers ix pid) (p : Ptr) :
    Market.read (b.sPreCpi hCpi) p = Market.read b.sPre p := market_withCpi b.sPre hCpi p

private theorem authorization {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    (slots : TransferSlots) (hs : b.key 2 ∈ signers)
    (ht : accKey b.sPre (b.slotPtr 6) = splTokenProgId)
    (hm : accKey b.sPre (b.slotPtr slots.mint.val) = (Dex.read b.sPre (b.dataPtr 0)).quoteMint)
    (hv : accKey b.sPre (b.slotPtr slots.vault.val) = (Dex.read b.sPre (b.dataPtr 0)).vaultPda)
    (hne : slots.counterparty ≠ slots.vault) : Authorization b slots :=
  ⟨hs, (b.lift_read_keyPtr (nd 6)).symm.trans ht,
    (b.lift_read_keyPtr (nd slots.mint)).symm.trans hm,
    (b.lift_read_keyPtr (nd slots.vault)).symm.trans hv,
    b.key_ne hne (nd slots.counterparty) (nd slots.vault)⟩

private theorem field_frame {b : Slots c metas signers ix pid} {i : Fin 7} {sz off : UInt64}
    (d : StateSlot b i sz) (nd : b.nonDup i = true)
    {s t : SvmState} (fit : off.toNat + 8 ≤ sz.toNat)
    (h : StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t) :
    MemStackOr s t (b.inDirtyDataSlots [i.val]) :=
  b.dirty_of_fieldWrite nd (by simp) d.span d.fitsPre fit h

private theorem writes_join {b : Slots c metas signers ix pid} {s t u : SvmState}
    {xs ys : List Nat} (h : MemStackOr s t (b.inDirtyDataSlots xs))
    (g : MemStackOr t u (b.inDirtyDataSlots ys)) :
    MemStackOr s u (b.inDirtyDataSlots (xs ++ ys)) :=
  (widen_data b h fun _ => List.mem_append_left _).trans_same
    (widen_data b g fun _ => List.mem_append_right _)

local macro "unpack_vault" h:ident " with " parse:term " as " b:ident nd:ident : tactic =>
  `(tactic| (
    replace $h := (bind_ok_iff ..).mp $h
    rcases $h:term with ⟨⟨a0, a1, a2, a3, a4, a5, a6, ixS, pid⟩, sp, hp, $h⟩
    obtain ⟨hs, $b, $nd, h0, h1, h2, h3, h4, h5, h6, hix, hpid⟩ := $parse hp
    subst sp a0 a1 a2 a3 a4 a5 a6 ixS pid
    try dsimp only at $h:ident))

private theorem claim_parse {a0 a1 a2 a3 a4 a5 a6 : AccountView}
    {ixS : LeanSVM.ByteSlice} {p : Ptr} {s : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (h : RewardTransferAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) =
      .ok (a0, a1, a2, a3, a4, a5, a6, ixS, p) s) :
    s = serializeTxWithCpi c metas signers ix pid hCpi ∧ ∃ b : Slots c metas signers ix pid,
      (∀ i, b.nonDup i = true) ∧ a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧
      a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧
      a5 = b.slotPtr 5 ∧ a6 = b.slotPtr 6 ∧
      ixS = ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ ∧ p = b.progIdPtr := by
  unfold RewardTransferAccs.unpack at h
  rw [bind_ok_iff] at h
  rcases h with ⟨⟨a0, a1, a2, a3, a4, a5, a6, ixS, p⟩, _, hp, hret⟩
  rw [pure_ok_iff] at hret
  rcases hret with ⟨h1, rfl⟩
  cases h1
  exact strict7_of_cpi hB hp

local macro "check_flags" h:ident _b:ident nd:ident " as " sig:ident wd:ident wa:ident : tactic =>
  `(tactic| (
    peel $h as ignored _st hsign
    cases ignored
    obtain ⟨$sig, hstate⟩ := signer_here ($nd 2) hsign
    subst _st
    peel $h as ignored _st hw0
    cases ignored
    obtain ⟨$wd, hstate⟩ := writable_here ($nd 0) hw0
    subst _st
    peel $h as ignored _st hw1
    cases ignored
    obtain ⟨$wa, hstate⟩ := writable_here ($nd 1) hw1
    subst _st))

local macro "check_transfer" h:ident b:ident nd:ident sig:ident sl:term " as " ha:ident : tactic =>
  `(tactic| (
    peel $h as ignored _st hv
    cases ignored
    obtain ⟨ht, hm, hVault, hstate⟩ := checkVault_ok hv
    subst _st
    let $ha := authorization (b := $b) $nd $sl $sig ((accKey_cpi $b _).symm.trans ht)
      ((accKey_cpi $b _).symm.trans (hm.trans (congrArg Dex.quoteMint (cpi_dex $b _))))
      ((accKey_cpi $b _).symm.trans (hVault.trans (congrArg Dex.vaultPda (cpi_dex $b _)))) (by decide)
    pure_step $h with requireKeyNe_ok_iff .. as _hne))

local macro "write_add" h:ident "(" nd:term ")" d:ident lemma:term " as " eq:ident nowrap:ident frame:ident : tactic =>
  `(tactic| (
    peel $h as r t hw
    obtain ⟨$eq, _, _, $nowrap, hw⟩ := ($lemma) _ _ r _ t (StateSlot.span $d) hw
    have $frame := field_frame $d $nd (by decide) hw))

private theorem add_totalCapital_conserves (d : Dex) (a : UInt64)
    (hd : d.totalCapital.toNat + a.toNat < 2 ^ 64) (hv : d.vaultBalance.toNat + a.toNat < 2 ^ 64)
    (h : Conserves d) :
    Conserves {d with totalCapital := d.totalCapital + a, vaultBalance := d.vaultBalance + a} := by
  change (d.totalCapital + a).toNat + d.totalInsurance.toNat + d.totalResidual.toNat + d.totalRewards.toNat + d.totalBuffer.toNat = (d.vaultBalance + a).toNat
  rw [u64_add_toNat_noWrap hd, u64_add_toNat_noWrap hv]
  unfold Conserves at h
  omega

private theorem add_totalInsurance_conserves (d : Dex) (a : UInt64)
    (hd : d.totalInsurance.toNat + a.toNat < 2 ^ 64) (hv : d.vaultBalance.toNat + a.toNat < 2 ^ 64)
    (h : Conserves d) :
    Conserves {d with totalInsurance := d.totalInsurance + a, vaultBalance := d.vaultBalance + a} := by
  change d.totalCapital.toNat + (d.totalInsurance + a).toNat + d.totalResidual.toNat + d.totalRewards.toNat + d.totalBuffer.toNat = (d.vaultBalance + a).toNat
  rw [u64_add_toNat_noWrap hd, u64_add_toNat_noWrap hv]
  unfold Conserves at h
  omega

private theorem add_totalBuffer_conserves (d : Dex) (a : UInt64)
    (hd : d.totalBuffer.toNat + a.toNat < 2 ^ 64) (hv : d.vaultBalance.toNat + a.toNat < 2 ^ 64)
    (h : Conserves d) :
    Conserves {d with totalBuffer := d.totalBuffer + a, vaultBalance := d.vaultBalance + a} := by
  change d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat + d.totalRewards.toNat + (d.totalBuffer + a).toNat = (d.vaultBalance + a).toNat
  rw [u64_add_toNat_noWrap hd, u64_add_toNat_noWrap hv]
  unfold Conserves at h
  omega

private theorem sub_totalInsurance_conserves (d : Dex) (a : UInt64)
    (hd : a.toNat ≤ d.totalInsurance.toNat) (hv : a.toNat ≤ d.vaultBalance.toNat)
    (h : Conserves d) :
    Conserves {d with totalInsurance := d.totalInsurance - a, vaultBalance := d.vaultBalance - a} := by
  change d.totalCapital.toNat + (d.totalInsurance - a).toNat + d.totalResidual.toNat + d.totalRewards.toNat + d.totalBuffer.toNat = (d.vaultBalance - a).toNat
  rw [u64_sub_toNat_noWrap hd, u64_sub_toNat_noWrap hv]
  unfold Conserves at h
  omega

private theorem sub_totalBuffer_conserves (d : Dex) (a : UInt64)
    (hd : a.toNat ≤ d.totalBuffer.toNat) (hv : a.toNat ≤ d.vaultBalance.toNat)
    (h : Conserves d) :
    Conserves {d with totalBuffer := d.totalBuffer - a, vaultBalance := d.vaultBalance - a} := by
  change d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat + d.totalRewards.toNat + (d.totalBuffer - a).toNat = (d.vaultBalance - a).toNat
  rw [u64_sub_toNat_noWrap hd, u64_sub_toNat_noWrap hv]
  unfold Conserves at h
  omega

private theorem sub_totalRewards_conserves (d : Dex) (a : UInt64)
    (hd : a.toNat ≤ d.totalRewards.toNat) (hv : a.toNat ≤ d.vaultBalance.toNat)
    (h : Conserves d) :
    Conserves {d with totalRewards := d.totalRewards - a, vaultBalance := d.vaultBalance - a} := by
  change d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat + (d.totalRewards - a).toNat + d.totalBuffer.toNat = (d.vaultBalance - a).toNat
  rw [u64_sub_toNat_noWrap hd, u64_sub_toNat_noWrap hv]
  unfold Conserves at h
  omega

private theorem sub_totalCapital_conserves (d : Dex) (a : UInt64)
    (hd : a.toNat ≤ d.totalCapital.toNat) (hv : a.toNat ≤ d.vaultBalance.toNat)
    (h : Conserves d) :
    Conserves {d with totalCapital := d.totalCapital - a, vaultBalance := d.vaultBalance - a} := by
  change (d.totalCapital - a).toNat + d.totalInsurance.toNat + d.totalResidual.toNat + d.totalRewards.toNat + d.totalBuffer.toNat = (d.vaultBalance - a).toNat
  rw [u64_sub_toNat_noWrap hd, u64_sub_toNat_noWrap hv]
  unfold Conserves at h
  omega

/-- Account bytes of `serializeTx` and `serializeTxWithCpi` are the same state. -/
private theorem preCpi_frame (b : Slots c metas signers ix pid) :
    MemStackOr b.sPre (b.sPreCpi hCpi) (b.inDirtyDataSlots []) :=
  fun _ _ => rfl

private theorem stack_lower {s : SvmState} (h : s.stackSp = STACK_MEM_HI) : 449 ≤ s.stackSp.toNat := by
  rw [h]
  decide

local macro "read_authority" h:ident " as " nonzero:ident keyEq:ident : tactic =>
  `(tactic| (
    read_step $h with kernel_pubkeyIsZero_ok_iff ..
    guard $h as hNonzero
    have $nonzero := of_decide_eq_false ((Bool.not_eq_true' _).mp hNonzero)
    pure_step $h with requireKeyEq_ok_iff .. as $keyEq))

private structure FreshFrame (n : Nat) (s t : SvmState) : Prop where
  stack : StackStep s t n
  cpi : t.cpiHandler = s.cpiHandler
  caller : t.callerProgramId = s.callerProgramId
  above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x

private theorem FreshFrame.refl (s : SvmState) (n : Nat) : FreshFrame n s s :=
  ⟨StackStep.refl s n, rfl, rfl, fun _ _ => rfl⟩

private theorem FreshFrame.trans {n m : Nat} {s t u : SvmState}
    (h : FreshFrame n s t) (g : FreshFrame m t u) : FreshFrame (n + m) s u :=
  ⟨h.stack.trans g.stack, g.cpi.trans h.cpi, g.caller.trans h.caller,
    fun x hx => (g.above x (Nat.le_trans h.stack.2 hx)).trans (h.above x hx)⟩

private theorem mathFrame {s t : SvmState} (hlo : 8 ≤ s.stackSp.toNat)
    (hs : t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8)
    (hc : t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId)
    (hm : ∀ x : Ptr, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → t.mem x = s.mem x) :
    FreshFrame 8 s t :=
  ⟨by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold StackStep
    rcases hs with hs | hs
    · rw [hs]; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
    · rw [hs, u64_sub_toNat_noWrap (by omega), h8]
      exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩,
    hc.1, hc.2, fun x hx => hm x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩

private theorem margin_frame {eff price bps floor result : UInt64} {s t : SvmState}
    (lo : 16 ≤ s.stackSp.toNat)
    (h : computeMarginWithFloor eff price bps floor s = .ok result t) : FreshFrame 16 s t := by
  unfold computeMarginWithFloor computeMarginReq at h
  by_cases hz : (eff == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h
    rcases h with ⟨_, hs⟩
    subst t
    exact FreshFrame.refl s _
  · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte] at h
    peel h as margin mid hm
    obtain ⟨_, hmid⟩ := (pure_ok_iff ..).mp h
    subst t
    rcases (bind_ok_iff ..).mp hm with ⟨notional, s1, h1, h2⟩
    obtain ⟨_, _, hs1, hm1⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ notional s s1 (by omega) h1
    have f1 := mathFrame (by omega) hs1 ⟨SvmCpiPres.mdc _ _ _ _ _ _ h1, SvmMetaPres.callerProgramId (SvmMetaPres.mdc _ _ _) h1⟩ hm1
    obtain ⟨_, _, hs2, hm2⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ margin s1 mid (by have := f1.stack.1; omega) h2
    exact f1.trans (mathFrame (by have := f1.stack.1; omega) hs2 ⟨SvmCpiPres.mdc _ _ _ _ _ _ h2, SvmMetaPres.callerProgramId (SvmMetaPres.mdc _ _ _) h2⟩ hm2)

private theorem marginAdl_frame {eff oi raw price bps floor result : UInt64} {s t : SvmState}
    (lo : 16 ≤ s.stackSp.toNat)
    (h : computeMarginWithAdlFloor eff oi raw price bps floor s = .ok result t) : FreshFrame 16 s t := by
  unfold computeMarginWithAdlFloor computeMarginReq at h
  by_cases hz : (eff == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h
    rcases h with ⟨_, hs⟩
    subst t
    exact FreshFrame.refl s _
  · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte] at h
    peel h as margin mid hm
    peel h as added mid2 hadd
    obtain ⟨_, hmid⟩ := (pure_ok_iff ..).mp h
    subst t
    obtain ⟨_, _, _, hEq⟩ := MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hadd
    subst mid2
    rcases (bind_ok_iff ..).mp hm with ⟨notional, s1, h1, h2⟩
    obtain ⟨_, _, hs1, hm1⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ notional s s1 (by omega) h1
    have f1 := mathFrame (by omega) hs1 ⟨SvmCpiPres.mdc _ _ _ _ _ _ h1, SvmMetaPres.callerProgramId (SvmMetaPres.mdc _ _ _) h1⟩ hm1
    obtain ⟨_, _, hs2, hm2⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ margin s1 mid (by have := f1.stack.1; omega) h2
    exact f1.trans (mathFrame (by have := f1.stack.1; omega) hs2 ⟨SvmCpiPres.mdc _ _ _ _ _ _ h2, SvmMetaPres.callerProgramId (SvmMetaPres.mdc _ _ _) h2⟩ hm2)

private theorem effQtyCeil_frame {rawB oi raw eff : UInt64} {s t : SvmState}
    (lo : 8 ≤ s.stackSp.toNat) (h : effQtyCeil rawB oi raw s = .ok eff t) : FreshFrame 8 s t := by
  unfold effQtyCeil at h
  by_cases hr : (raw == 0) = true
  · simp only [hr, ↓reduceIte, pure_ok_iff] at h
    obtain ⟨_, rfl⟩ := h
    exact FreshFrame.refl _ _
  · have hr' : (raw == 0) = false := by simpa using hr
    simp only [hr', Bool.false_eq_true, ↓reduceIte] at h
    by_cases hge : oi ≥ raw
    · simp only [hge, ↓reduceIte, pure_ok_iff] at h
      obtain ⟨_, rfl⟩ := h
      exact FreshFrame.refl _ _
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨_, _, hs1, hm1⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ eff s t lo h
      exact mathFrame lo hs1 ⟨SvmCpiPres.mdc _ _ _ _ _ _ h, SvmMetaPres.callerProgramId (SvmMetaPres.mdc _ _ _) h⟩ hm1

private theorem sideEffQty_frame {mData : Ptr} {side : UInt8} {rawB eff : UInt64} {s t : SvmState}
    (lo : 8 ≤ s.stackSp.toNat) (h : sideEffQty mData side rawB s = .ok eff t) : FreshFrame 8 s t := by
  unfold sideEffQty at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  exact effQtyCeil_frame lo h

/-- A checked open leg agrees with the live market's funding index and oracle slot. -/
def LiveLeg (l : Leg) (m : Market) (slot : UInt64) : Prop :=
  m.magic = MAGIC_MARKET ∧ l.bankruptMark = 0 ∧
  l.entryK = (if l.side == SIDE_LONG then m.kLong else m.kShort) ∧
  (m.lastOracleSlot ≠ slot ∨ l.postOracle = 1)

private theorem live_leg {f lp m pidPtr cur : Ptr} {s t : SvmState}
    (hlo : 24 ≤ s.stackSp.toNat)
    (h : verifyLegFreshAgainstMkt f lp m pidPtr cur true s = .ok () t) :
    FreshFrame 24 s t ∧ accOwner s m = readPubkey s pidPtr ∧
    s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur := by
  unfold verifyLegFreshAgainstMkt at h
  unfold Market.get_magic Leg.get_side Leg.get_entryK Leg.get_bankruptMark
    Market.get_lastOracleSlot Leg.get_postOracle Leg.get_rawBasis Market.get_markPrice
    Market.get_mmBps Market.get_minMm Leg.get_cachedMm at h
  pure_step h with requireKeyEq_ok_iff .. as howner
  unfold AccountView.dataLen at h
  read_step h with rawLoadU64_ok_iff ..
  guard h as hsize
  replace h := KernelSpecs.bind_loadU32_ok h
  guard h as hmagic
  repeat' first | replace h := bind_loadU8_ok h | replace h := SvmPeel.bind_loadU64_ok h
  simp only [Bool.or_true, ↓reduceIte] at h
  guard h as hbank
  guard h as hk
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := bind_loadU8_ok h
  guard h as horacle
  repeat' replace h := SvmPeel.bind_loadU64_ok h
  peel h as eff s1 hm
  peel h as margin s2 hmargin
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp h
  have f1 := effQtyCeil_frame (by omega) hm
  have f2 := marginAdl_frame (by have := f1.stack.1; omega) hmargin
  refine ⟨f1.trans f2, howner, beq_iff_eq.mp hsize, ?_⟩
  refine ⟨beq_iff_eq.mp hmagic, beq_iff_eq.mp hbank, ?_, ?_⟩
  · have hside : s.readU8 (lp + LegOff.side) = (Leg.read s lp).side := rfl
    rw [hside] at hk
    by_cases hs : ((Leg.read s lp).side == SIDE_LONG) = true
    · simp only [hs, ↓reduceIte] at hk ⊢
      exact beq_iff_eq.mp hk
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      exact beq_iff_eq.mp hk
  · exact ((Bool.or_eq_true _ _).mp horacle).imp bne_iff_ne.mp beq_iff_eq.mp

private theorem find_market {cur key count m : Ptr} {s t : SvmState}
    (h : findMktInTrailLoop cur key count s = .ok m t) (hn : m ≠ 0) :
    t = s ∧ accKey s m = readPubkey s key ∧ s.mem m = ABI.nonDupMarker := by
  unfold findMktInTrailLoop at h
  by_cases hp : 0 < count
  · simp only [hp, ↓reduceDIte] at h
    read_step h with rawLoadU8_ok_iff ..
    by_cases htag : (s.readU8 cur == ABI.nonDupMarker) = true
    · simp only [htag, ↓reduceIte] at h
      read_step h with pubkeyEq_ok_iff ..
      by_cases he : readPubkey s (AccountView.keyPtr cur) = readPubkey s key
      · simp only [he, decide_true, ↓reduceIte, pure_ok_iff] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, he, beq_iff_eq.mp htag⟩
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨nxt, _, h⟩ := bind_pureM_ok (PureM.nextCursor _) h
        exact find_market h hn
    · have hf := Bool.eq_false_iff.mpr htag
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨nxt, _, h⟩ := bind_pureM_ok (PureM.nextCursor _) h
      exact find_market h hn
  · simp only [hp, ↓reduceDIte, pure_ok_iff] at h
    exact (hn h.1).elim
termination_by count.toNat
decreasing_by
  all_goals
    have hp' := UInt64.lt_iff_toNat_lt.mp hp
    have : (1 : UInt64).toNat = 1 := rfl
    rw [u64_sub_toNat_noWrap (by omega)]
    omega

private structure TrailContext (s : SvmState) (ctx pidPtr start count : Ptr) : Prop where
  owner : s.readU64 (ctx + 0) = pidPtr
  noArray : s.readU64 (ctx + 16) = 0
  start : s.readU64 (ctx + 24) = start
  count : s.readU64 (ctx + 32) = count

private theorem read_above {s t : SvmState} {n : Nat} (f : FreshFrame n s t)
    {p : Ptr} (lo : s.stackSp.toNat ≤ p.toNat) (hi : p.toNat + 8 ≤ 2 ^ 64) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hi fun x hx => f.above x (Nat.le_trans lo hx.1)

private theorem TrailContext.keep {s t : SvmState} {ctx p start count : Ptr} {n : Nat}
    (h : TrailContext s ctx p start count) (f : FreshFrame n s t)
    (lo : s.stackSp.toNat ≤ ctx.toNat) (hi : ctx.toNat + 40 < 2 ^ 64) :
    TrailContext t ctx p start count := by
  have read (o : Ptr) (ho : o.toNat + 8 ≤ 40) : t.readU64 (ctx + o) = s.readU64 (ctx + o) := by
    have ha := span_add ctx o (by omega)
    apply read_above f <;> rw [ha] <;> omega
  exact ⟨(read 0 (by decide)).trans h.owner, (read 16 (by decide)).trans h.noArray,
    (read 24 (by decide)).trans h.start, (read 32 (by decide)).trans h.count⟩

/-- Evidence that the checked market was obtained by searching the serialized trailing accounts. -/
def TrailLeg (s : SvmState) (lp pidPtr start count cur : Ptr) : Prop :=
  ∃ m, m ≠ 0 ∧ findMktInTrailLoop start (lp + LegOff.market) count s = .ok m s ∧
    accKey s m = (Leg.read s lp).market ∧ s.mem m = ABI.nonDupMarker ∧
    accOwner s m = readPubkey s pidPtr ∧ s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur

private theorem trail_leg {f lp ctx pidPtr start count cur : Ptr} {s t : SvmState}
    (hc : TrailContext s ctx pidPtr start count) (lo : 24 ≤ s.stackSp.toNat)
    (h : verifyLegMktFresh f lp ctx cur true s = .ok () t) :
    FreshFrame 24 s t ∧ TrailLeg s lp pidPtr start count cur := by
  unfold verifyLegMktFresh at h
  unfold FreshCtx.get_progId FreshCtx.get_mktArr FreshCtx.get_nArr
    FreshCtx.get_trailStart FreshCtx.get_trailCnt at h
  repeat' replace h := SvmPeel.bind_loadU64_ok h
  rw [hc.noArray, hc.start, hc.count, hc.owner] at h
  simp only [show ¬ (0 : UInt64) > 0 by decide, ↓reduceIte] at h
  read_step h with pure_ok_iff ..
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hn : 0 < count
  · simp only [hn, ↓reduceIte] at h
    peel h as m sm hfind
    guard h as hnon
    have hne := bne_iff_ne.mp hnon
    obtain ⟨rfl, hk, hnd⟩ := find_market hfind hne
    obtain ⟨hf, ho, hs, hl⟩ := live_leg lo h
    exact ⟨hf, m, hne, hfind, hk, hnd, ho, hs, hl⟩
  · simp only [hn, ↓reduceIte] at h
    read_step h with pure_ok_iff ..
    guard h as hfalse
    cases hfalse

private theorem leg_kept {f : Ptr} {j : UInt64} {s t : SvmState} {n : Nat}
    (hf : SpanValid f portfolioLayout.totalSize) (hj : j.toNat < MAX_LEGS.toNat)
    (sp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : FreshFrame n s t) :
    Leg.read t (legPtrAt f j) = Leg.read s (legPtrAt f j) := by
  have hv := portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid hf) hj
  apply Leg.read_eq_of_mem_agree hv
  intro x hx
  exact (h.above x (Nat.le_trans sp (Nat.le_trans hv.1 hx.1))).symm

/-- Every active, nonflat slot supplies its own same-slot refresh and live market witness. -/
def SiblingsFresh (s : SvmState) (f pidPtr start count cur first : Ptr) : Prop :=
  ∀ j : UInt64, first ≤ j → j < MAX_LEGS →
    let lp := legPtrAt f j
    let leg := Leg.read s lp
    leg.active ≠ 0 → leg.side ≠ SIDE_FLAT →
      leg.lastRefreshSlot = cur ∧ leg.bankruptMark = 0 ∧ leg.cachedMm ≤ leg.lockedMm ∧
      ∃ checked : SvmState, Leg.read checked lp = leg ∧
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → checked.mem x = s.mem x) ∧
        TrailLeg checked lp pidPtr start count cur

private theorem all_fresh {f ctx pidPtr start count cur i : Ptr} {s t : SvmState}
    (hf : SpanValid f portfolioLayout.totalSize) (hc : TrailContext s ctx pidPtr start count)
    (hc0 : ctx ≠ 0) (hi : ctx.toNat + 40 < 2 ^ 64)
    (lo : (MAX_LEGS.toNat - i.toNat) * 24 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (ctxTop : s.stackSp.toNat ≤ ctx.toNat)
    (h : checkAllLegsFreshLoop f ctx cur i true s = .ok () t) :
    FreshFrame ((MAX_LEGS.toNat - i.toNat) * 24) s t ∧ SiblingsFresh s f pidPtr start count cur i := by
  unfold checkAllLegsFreshLoop at h
  unfold Leg.get_active Leg.get_side Leg.get_lastRefreshSlot Leg.get_bankruptMark
    Leg.get_lockedMm Leg.get_cachedMm at h
  by_cases hend : i ≥ MAX_LEGS
  · simp only [hend, ↓reduceDIte, pure_ok_iff] at h
    obtain ⟨_, hstate⟩ := h
    subst t
    refine ⟨FreshFrame.refl s _, ?_⟩
    intro j hj hk
    exact False.elim (by
      have h1 := UInt64.le_iff_toNat_le.mp hj
      have h2 := UInt64.lt_iff_toNat_lt.mp hk
      have h3 := UInt64.le_iff_toNat_le.mp hend
      omega)
  · simp only [hend, ↓reduceDIte] at h
    have hil : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr
      (Nat.lt_of_not_ge fun hn => hend (UInt64.le_iff_toNat_le.mpr hn))
    have hin := UInt64.lt_iff_toNat_lt.mp hil
    have hnext := u64_succ_toNat hil
    let l := Leg.read s (legPtrAt f i)
    let openLeg := l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT
    have one : ∃ mid, FreshFrame 24 s mid ∧
        (openLeg → l.lastRefreshSlot = cur ∧ l.bankruptMark = 0 ∧ l.cachedMm ≤ l.lockedMm ∧
          TrailLeg s (legPtrAt f i) pidPtr start count cur) ∧
        checkAllLegsFreshLoop f ctx cur (i + 1) true mid = .ok () t := by
      replace h := bind_loadU8_ok h
      have hact : s.readU8 (legPtrAt f i + LegOff.active) = l.active := rfl
      rw [hact] at h
      by_cases ha : l.active = 0
      · simp only [ha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨s, FreshFrame.refl s _, fun hl => (hl.1 ha).elim, h⟩
      · simp only [bne_iff_ne.mpr ha, ↓reduceIte] at h
        replace h := bind_loadU8_ok h
        have hside : s.readU8 (legPtrAt f i + LegOff.side) = l.side := rfl
        rw [hside] at h
        by_cases hs : l.side = SIDE_FLAT
        · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          exact ⟨s, FreshFrame.refl s _, fun hl => (hl.2 hs).elim, h⟩
        · simp only [bne_iff_ne.mpr hs, bne_iff_ne.mpr hc0, ↓reduceIte] at h
          replace h := SvmPeel.bind_loadU64_ok h
          guard h as hslot
          replace h := bind_loadU8_ok h
          replace h := SvmPeel.bind_loadU64_ok h
          replace h := SvmPeel.bind_loadU64_ok h
          guard h as hlock
          peel h as ignored mid hcheck
          cases ignored
          have ⟨f1, ht⟩ := trail_leg hc (by omega) hcheck
          obtain ⟨hb, hl⟩ := Bool.and_eq_true_iff.mp hlock
          exact ⟨mid, f1, fun _ => ⟨beq_iff_eq.mp hslot, beq_iff_eq.mp hb, of_decide_eq_true hl, ht⟩, h⟩
    obtain ⟨mid, f1, here, hrec⟩ := one
    have hmeasure : 24 + (MAX_LEGS.toNat - (i + 1).toNat) * 24 = (MAX_LEGS.toNat - i.toNat) * 24 := by omega
    have ⟨f2, tail⟩ := all_fresh hf (hc.keep f1 ctxTop hi) hc0 hi
      (by have := f1.stack.1; omega) (Nat.le_trans f1.stack.2 top) (Nat.le_trans f1.stack.2 ctxTop) hrec
    refine ⟨hmeasure ▸ f1.trans f2, ?_⟩
    intro j hj hjl
    dsimp only
    intro ha hs
    by_cases he : j = i
    · subst j
      obtain ⟨hr, hb, hl, ht⟩ := here ⟨ha, hs⟩
      exact ⟨hr, hb, hl, s, rfl, fun _ _ => rfl, ht⟩
    · have hjn : i.toNat ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj
      have hne : i.toNat ≠ j.toNat := fun h => he (UInt64.toNat_inj.mp h).symm
      have hj' : i + 1 ≤ j := UInt64.le_iff_toNat_le.mpr (by omega)
      have heq := leg_kept hf (UInt64.lt_iff_toNat_lt.mp hjl) top f1
      obtain ⟨hr, hb, hl, checked, hread, hmem, htrail⟩ := tail j hj' hjl
        (by rw [heq]; exact ha) (by rw [heq]; exact hs)
      rw [heq] at hr hb hl hread
      exact ⟨hr, hb, hl, checked, hread, fun x hx => (hmem x hx).trans
        (f1.above x (Nat.le_trans top (Nat.le_trans (by decide) hx))), htrail⟩
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by omega

private abbrev contextPtr : Ptr := STACK_MEM_HI - 80

private def contextState (s : SvmState) (pidPtr start count : Ptr) : SvmState :=
  ((((({ s with stackSp := contextPtr }).writeU64 (contextPtr + 0) pidPtr).writeU64
    (contextPtr + 8) 0).writeU64 (contextPtr + 16) 0).writeU64
      (contextPtr + 24) start).writeU64 (contextPtr + 32) count

private theorem contextWords (s : SvmState) (pidPtr start count : Ptr) :
    TrailContext (contextState s pidPtr start count) contextPtr pidPtr start count := by
  have read (st : SvmState) (o p v : UInt64)
      (ho : o = 0 ∨ o = 16 ∨ o = 24) (hp : p = 8 ∨ p = 16 ∨ p = 24 ∨ p = 32)
      (hne : o ≠ p) : (st.writeU64 (contextPtr + p) v).readU64 (contextPtr + o) =
        st.readU64 (contextPtr + o) := by
    rcases ho with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | exact readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (by unfold spansDisjoint; decide)
  constructor
  · unfold contextState
    rw [read _ 0 32 _ (by simp) (by simp) (by decide),
      read _ 0 24 _ (by simp) (by simp) (by decide),
      read _ 0 16 _ (by simp) (by simp) (by decide),
      read _ 0 8 _ (by simp) (by simp) (by decide), readU64_writeU64_same']
  · unfold contextState
    rw [read _ 16 32 _ (by simp) (by simp) (by decide),
      read _ 16 24 _ (by simp) (by simp) (by decide), readU64_writeU64_same']
  · unfold contextState
    rw [read _ 24 32 _ (by simp) (by simp) (by decide), readU64_writeU64_same']
  · exact readU64_writeU64_same' _ _ _

private theorem contextMemory (s : SvmState) (pidPtr start count : Ptr) (x : Ptr)
    (hx : STACK_MEM_HI.toNat ≤ x.toNat) : (contextState s pidPtr start count).mem x = s.mem x := by
  have keep (st : SvmState) (o v : Ptr) (ho : o ≤ 32) :
      (st.writeU64 (contextPtr + o) v).mem x = st.mem x := by
    have hn : o.toNat ≤ 32 := UInt64.le_iff_toNat_le.mp ho
    have hh : contextPtr.toNat + 40 ≤ STACK_MEM_HI.toNat := by decide
    have ha := span_add contextPtr o (by have := STACK_MEM_HI.toNat_lt; omega)
    apply mem_writeU64_outside_span _ _ _ _ (by have := STACK_MEM_HI.toNat_lt; omega)
    unfold inSpan
    rw [ha]
    have : (8 : UInt64).toNat = 8 := rfl
    omega
  unfold contextState
  rw [keep _ 32 _ (by decide), keep _ 24 _ (by decide), keep _ 16 _ (by decide),
    keep _ 8 _ (by decide), keep _ 0 _ (by decide)]

private theorem clock_context_frame {s0 s : SvmState} {slot : UInt64}
    (hSp : s0.stackSp = STACK_MEM_HI)
    (hClk : Percolator.Core.Kernels.getClockSlot s0 = .ok slot s) (p start count : Ptr) :
    FreshFrame 80 s0 (contextState s p start count) := by
  have h := (kernel_getClock_iff ..).mp hClk
  have ⟨_, _, hmem⟩ := getClockSlot_ok_spec _ _ _
    (by rw [hSp]; decide) (by rw [hSp]; change STACK_MEM_HI - 40 ≠ 0; decide) h
  refine ⟨⟨by rw [hSp]; change STACK_MEM_HI.toNat - 80 ≤ contextPtr.toNat; decide,
    by rw [hSp]; change contextPtr.toNat ≤ STACK_MEM_HI.toNat; decide⟩,
    SvmCpiPres.getClockSlot _ _ s h,
    (SvmMetaPres.getClockSlot.callerProgramId h : s.callerProgramId = s0.callerProgramId), ?_⟩
  intro x hx
  rw [hSp] at hx
  change STACK_MEM_HI.toNat ≤ x.toNat at hx
  rw [contextMemory _ _ _ _ _ hx]
  apply hmem x
  have hend : ((STACK_MEM_HI - 40 : UInt64).toNat + (40 : UInt64).toNat) = STACK_MEM_HI.toNat := by decide
  rw [hSp]
  change ¬ ((STACK_MEM_HI - 40 : UInt64).toNat ≤ x.toNat ∧
    x.toNat < (STACK_MEM_HI - 40 : UInt64).toNat + (40 : UInt64).toNat)
  rw [hend]
  omega

private theorem empty_frame_read {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} {i : Fin 7} {s t : SvmState}
    (h : MemStackOr s t (b.inDirtyDataSlots [])) (hv : SpanValid (b.dataPtr i.val) codec.size) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  codec.read_eq_of_memStackOr hv h fun _ _ ⟨_, hi, _, _⟩ => List.not_mem_nil hi

/-! ## General (native / delegated / any-state) SPL transfer layer -/

section Gen

/-- Memory agreement between `b.sPre` and a later state on any slot header (no size assumption). -/
private theorem hdr_mem {b : Slots c metas signers ix pid} {s : SvmState} {dirty : List Nat}
    (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty)) {i : Fin 7} (nd : b.nonDup i = true) :
    AccMemUnchanged b.sPre s (b.slotPtr i.val) 88 :=
  b.hdr_unchanged_of_inDirtyDataSlots pre nd

/-- Token-account reads of a clean slot in a later state equal the pre-state account bytes. -/
private theorem slot_u32 (b : Slots c metas signers ix pid) {i : Fin 7} (nd : b.nonDup i = true)
    {s : SvmState} (hs : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → s.mem x = b.sPre.mem x)
    (sz : (b.acct i).data.size = 165) (off : UInt64) (hof : off.toNat + 4 ≤ 165) :
    s.readU32 (b.dataPtr i.val + off) = byteArrayReadU32 (b.acct i).data off.toNat := by
  have hi := b.slot_info nd
  have spanI := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hp : (b.dataPtr i.val + off).toNat = (b.slotPtr i.val).toNat + 88 + off.toNat := by
    exact (span_add _ _ (by change (AccountView.dataPtr _).toNat + _ < _; omega)).trans
      (by change (AccountView.dataPtr _).toNat + _ = _; rw [spanI])
  rw [readU32_eq_of_memEqRange (s2 := b.sPre) (by omega)
    (fun x hx => hs x (by unfold inSpanNat; unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; omega))]
  have hr := serializeTx_slot_readU32 c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) off.toNat
    (show off.toNat + 4 ≤ (b.acct i).data.size by omega)
  rw [UInt64.ofNat_toNat] at hr
  exact hr

private theorem slot_u64 (b : Slots c metas signers ix pid) {i : Fin 7} (nd : b.nonDup i = true)
    {s : SvmState} (hs : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → s.mem x = b.sPre.mem x)
    (sz : (b.acct i).data.size = 165) (off : UInt64) (hof : off.toNat + 8 ≤ 165) :
    s.readU64 (b.dataPtr i.val + off) = byteArrayReadU64 (b.acct i).data off.toNat := by
  have hi := b.slot_info nd
  have spanI := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hp : (b.dataPtr i.val + off).toNat = (b.slotPtr i.val).toNat + 88 + off.toNat := by
    exact (span_add _ _ (by change (AccountView.dataPtr _).toNat + _ < _; omega)).trans
      (by change (AccountView.dataPtr _).toNat + _ = _; rw [spanI])
  rw [readU64_eq_of_memEqRange (s2 := b.sPre) (by omega)
    (fun x hx => hs x (by unfold inSpanNat; unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))]
  have hr := serializeTx_slot_readU64 c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) off.toNat
    (show off.toNat + 8 ≤ (b.acct i).data.size by omega)
  rw [UInt64.ofNat_toNat] at hr
  exact hr

private theorem slot_pubkey (b : Slots c metas signers ix pid) {i : Fin 7} (nd : b.nonDup i = true)
    {s : SvmState} (hs : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → s.mem x = b.sPre.mem x)
    (sz : (b.acct i).data.size = 165) (off : UInt64) (hof : off.toNat + 32 ≤ 165) :
    readPubkey s (b.dataPtr i.val + off) = byteArrayReadPubkey (b.acct i).data off.toNat := by
  have hi := b.slot_info nd
  have spanI := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hp : (b.dataPtr i.val + off).toNat = (b.slotPtr i.val).toNat + 88 + off.toNat := by
    exact (span_add _ _ (by change (AccountView.dataPtr _).toNat + _ < _; omega)).trans
      (by change (AccountView.dataPtr _).toNat + _ = _; rw [spanI])
  rw [readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega)
    (fun x hx => hs x (by unfold inSpanNat; unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega))]
  have hr := serializeTx_slot_readPubkey c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) off.toNat
    (show off.toNat + 32 ≤ (b.acct i).data.size by omega)
  rw [UInt64.ofNat_toNat] at hr
  exact hr

end Gen

section Gen2

/-- Model-free token effect of a successful `TransferChecked` between two serialized slots. -/
private structure TokenEffectGen (b : Slots c metas signers ix pid)
    (src dst mint auth : Fin 7) (amount : UInt64) (s t : SvmState) : Prop where
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → t.mem x = s.mem x
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  funded : amount.toNat ≤ (b.acct src).splAmount.toNat
  noOverflow : (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64
  srcWritable : metaIsWritable metas (b.key src) = true
  dstWritable : metaIsWritable metas (b.key dst) = true
  srcOwner : (b.acct src).owner = splTokenProgId
  dstOwner : (b.acct dst).owner = splTokenProgId
  debit : splBalance t (b.slotPtr src.val) = (b.acct src).splAmount - amount
  credit : splBalance t (b.slotPtr dst.val) = (b.acct dst).splAmount + amount
  srcMint : splMint t (b.slotPtr src.val) = b.key mint
  dstMint : splMint t (b.slotPtr dst.val) = b.key mint
  srcOwnerKeep : splOwner t (b.slotPtr src.val) = (b.acct src).splOwner
  dstOwnerKeep : splOwner t (b.slotPtr dst.val) = (b.acct dst).splOwner
  srcStateT : splState t (b.slotPtr src.val) = 1
  dstStateT : splState t (b.slotPtr dst.val) = 1
  srcDel : (b.acct src).splDelegateOpt = 0 → t.readU32 (b.dataPtr src.val + 72) = 0
  dstDel : t.readU32 (b.dataPtr dst.val + 72) = (b.acct dst).splDelegateOpt
  auth : (b.acct src).splOwner = b.key auth ∨ (b.acct src).splDelegateOpt = 1

/-- All 13 numeric preconditions of the general SPL transfer lemmas, derived from header agreement. -/
private theorem xfer_pre (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7}
    (hne : src ≠ dst) (htok : b.key 6 = splTokenProgId)
    {s : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty)) :
    let tokP := b.slotPtr 6; let srcP := b.slotPtr src.val; let dstP := b.slotPtr dst.val
    let mintP := b.slotPtr mint.val; let authP := b.slotPtr auth.val
    ACC_MEM_LO.toNat ≤ tokP.toNat ∧ tokP.toNat + 88 < 2 ^ 64 ∧ accKey s tokP = splTokenProgId ∧
    ACC_MEM_LO.toNat ≤ srcP.toNat ∧
    srcP.toNat + 88 + (s.readU64 (srcP + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ dstP.toNat ∧
    dstP.toNat + 88 + (s.readU64 (dstP + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ mintP.toNat ∧ mintP.toNat + 170 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ authP.toNat ∧ authP.toNat + 88 < 2 ^ 64 ∧
    accKey s srcP ≠ accKey s dstP ∧ spansDisjoint srcP 253 dstP 253 := by
  have info := fun i => b.slot_info (nd i)
  have is := info src
  have id := info dst
  have it := info 6
  have im := info mint
  have ia := info auth
  have slotHdr := fun i => b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hlen (i : Fin 7) : (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
    rw [(slotHdr i).2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    have := (info i).2.1
    omega
  have hkeys : accKey s (b.slotPtr src.val) ≠ accKey s (b.slotPtr dst.val) := by
    rw [(slotHdr src).1, (slotHdr dst).1]
    exact b.key_ne hne (nd src) (nd dst)
  have hdis : spansDisjoint (b.slotPtr src.val) 253 (b.slotPtr dst.val) 253 := by
    have hh := serializeTx_nonDup_disj_slots c metas signers ix pid b.hB
      (Nat.lt_of_lt_of_le src.isLt b.hLen) (Nat.lt_of_lt_of_le dst.isLt b.hLen)
      (fun h => hne (Fin.ext h)) (b.hNonDup src (nd src)) (b.hNonDup dst (nd dst))
    change _ ≤ (b.slotPtr dst.val).toNat ∨ _ ≤ (b.slotPtr src.val).toNat at hh
    change (b.slotPtr src.val).toNat + 88 + (b.acct src).data.size + _ ≤ _ ∨
      (b.slotPtr dst.val).toNat + 88 + (b.acct dst).data.size + _ ≤ _ at hh
    unfold spansDisjoint
    have : (253 : UInt64).toNat = 253 := rfl
    omega
  have itB : (b.slotPtr 6).toNat + 88 < 2 ^ 64 := by
    have := it.2.1; change (b.slotPtr 6).toNat + 88 + _ + _ < _ at this; omega
  refine ⟨it.1, itB, (slotHdr 6).1.trans htok, is.1, ?_, id.1, ?_, im.1,
    by have := im.2.1; omega, ia.1, by have := ia.2.1; omega, hkeys, hdis⟩
  · rw [hlen src]; have := is.2.1; omega
  · rw [hlen dst]; have := id.2.1; omega

/-- Core: the state-level transfer facts become `TokenEffectGen` over the pre-state `ChainAcct`s. -/
private theorem xfer_core (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7}
    {s t : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hsrc : src.val ∉ dirty) (hdst : dst.val ∉ dirty) {amount : UInt64}
    (hFunded : amount.toNat ≤ (splBalance s (b.slotPtr src.val)).toNat)
    (hNoOv : (splBalance s (b.slotPtr dst.val)).toNat + amount.toNat < 2 ^ 64)
    (hDebit : splBalance t (b.slotPtr src.val) = splBalance s (b.slotPtr src.val) - amount)
    (hCredit : splBalance t (b.slotPtr dst.val) = splBalance s (b.slotPtr dst.val) + amount)
    (hSO : accOwner s (b.slotPtr src.val) = splTokenProgId)
    (hDO : accOwner s (b.slotPtr dst.val) = splTokenProgId)
    (hSL : s.readU64 (b.slotPtr src.val + ABI.accDataLenOffset) = 165)
    (hDL : s.readU64 (b.slotPtr dst.val + ABI.accDataLenOffset) = 165)
    (hSM : splMint t (b.slotPtr src.val) = accKey s (b.slotPtr mint.val))
    (hDM : splMint t (b.slotPtr dst.val) = accKey s (b.slotPtr mint.val))
    (hAuthD : splOwner s (b.slotPtr src.val) = accKey s (b.slotPtr auth.val) ∨
      s.readU32 (AccountView.dataPtr (b.slotPtr src.val) + 72) = 1)
    (hSOw : splOwner t (b.slotPtr src.val) = splOwner s (b.slotPtr src.val))
    (hDOw : splOwner t (b.slotPtr dst.val) = splOwner s (b.slotPtr dst.val))
    (hSS : splState t (b.slotPtr src.val) = 1) (hDS : splState t (b.slotPtr dst.val) = 1)
    (hDDel : t.readU32 (AccountView.dataPtr (b.slotPtr dst.val) + 72) =
      s.readU32 (AccountView.dataPtr (b.slotPtr dst.val) + 72))
    (hSDel : s.readU32 (AccountView.dataPtr (b.slotPtr src.val) + 72) = 0 →
      t.readU32 (AccountView.dataPtr (b.slotPtr src.val) + 72) = 0)
    (hSW : s.mem (b.slotPtr src.val + ABI.accIsWritableOffset) ≠ 0)
    (hDW : s.mem (b.slotPtr dst.val + ABI.accIsWritableOffset) ≠ 0)
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → t.mem x = s.mem x) :
    TokenEffectGen b src dst mint auth amount s t := by
  have info := fun i => b.slot_info (nd i)
  have slotHdr := fun i => b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have szOf (i : Fin 7) (h : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165) :
      (b.acct i).data.size = 165 := by
    have h1 := (slotHdr i).2.2.1
    rw [h] at h1
    have h2 := congrArg UInt64.toNat h1
    have := (info i).2.1
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h2
    exact h2.symm
  have szS := szOf src hSL
  have szD := szOf dst hDL
  have hs := agree_between b pre (nd src) hsrc (n := 253) (by omega)
  have hd := agree_between b pre (nd dst) hdst (n := 253) (by omega)
  have bal (i : Fin 7) (sz : (b.acct i).data.size = 165)
      (ha : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → s.mem x = b.sPre.mem x) :
      splBalance s (b.slotPtr i.val) = (b.acct i).splAmount := by
    unfold splBalance
    change s.readU64 (b.dataPtr i.val + 64) = _
    exact slot_u64 b (nd i) ha sz 64 (by decide)
  have balS := bal src szS hs
  have balD := bal dst szD hd
  have writable (i : Fin 7) (ha : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → s.mem x = b.sPre.mem x)
      (hw : s.mem (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      metaIsWritable metas (b.key i) = true := by
    have hI := info i
    have hoff : ABI.accIsWritableOffset.toNat = 2 := rfl
    have hsz := (hI.2.1)
    rw [ha _ (by unfold inSpanNat; rw [span_add _ _ (by omega), hoff]; omega)] at hw
    exact hI.2.2.2.2.2.2.2.2.1.mp hw
  have ownerOf (i : Fin 7) (h : accOwner s (b.slotPtr i.val) = splTokenProgId) :
      (b.acct i).owner = splTokenProgId := (slotHdr i).2.1.symm.trans h
  have key (i : Fin 7) : accKey s (b.slotPtr i.val) = b.key i := (slotHdr i).1
  have pkOwner (i : Fin 7) (sz : (b.acct i).data.size = 165)
      (ha : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → s.mem x = b.sPre.mem x) :
      splOwner s (b.slotPtr i.val) = (b.acct i).splOwner := by
    unfold splOwner
    change readPubkey s (b.dataPtr i.val + 32) = _
    exact slot_pubkey b (nd i) ha sz 32 (by decide)
  have del (i : Fin 7) (sz : (b.acct i).data.size = 165)
      (ha : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → s.mem x = b.sPre.mem x) :
      s.readU32 (AccountView.dataPtr (b.slotPtr i.val) + 72) = (b.acct i).splDelegateOpt := by
    unfold ChainAcct.splDelegateOpt
    exact slot_u32 b (nd i) ha sz 72 (by decide)
  have delS := del src szS hs
  have delD := del dst szD hd
  have ownS := pkOwner src szS hs
  have ownD := pkOwner dst szD hd
  refine ⟨hFr, szS, szD, ?_, ?_, writable src hs hSW, writable dst hd hDW, ownerOf src hSO,
    ownerOf dst hDO, hDebit.trans (by rw [balS]), hCredit.trans (by rw [balD]),
    hSM.trans (key mint), hDM.trans (key mint), hSOw.trans ownS, hDOw.trans ownD, hSS, hDS,
    fun h => hSDel (delS.trans h), hDDel.trans delD, ?_⟩
  · rw [balS] at hFunded; exact hFunded
  · rw [balD] at hNoOv; exact hNoOv
  · rcases hAuthD with h | h
    · exact Or.inl (by rw [← ownS, h, key auth])
    · exact Or.inr (delS.symm.trans h)

end Gen2

section Gen3

private theorem signer_flag (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {s : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (i : Fin 7) :
    (s.mem (b.slotPtr i.val + ABI.accIsSignerOffset) ≠ 0 ↔ b.key i ∈ signers) := by
  have hI := b.slot_info (nd i)
  have hh := b.hdr_unchanged_of_inDirtyDataSlots pre (nd i)
  have hoff : ABI.accIsSignerOffset.toNat = 1 := rfl
  have hp := span_add (b.slotPtr i.val) ABI.accIsSignerOffset (by omega)
  have e := hh (b.slotPtr i.val + ABI.accIsSignerOffset)
    ⟨by rw [hp]; omega, by rw [hp, hoff]; have : (88 : UInt64).toNat = 88 := rfl; omega⟩
  rw [← e]
  exact hI.2.2.2.2.2.2.2.1

/-- User-signed `TransferChecked` between two clean slots: model-free effect and signer fact. -/
private theorem transfer_effect_user (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7}
    (hne : src ≠ dst) (htok : b.key 6 = splTokenProgId)
    {s t : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hsrc : src.val ∉ dirty) (hdst : dst.val ∉ dirty)
    (hPol : CpiPolicyAgave pid s.cpiHandler)
    (hlo : 449 ≤ s.stackSp.toNat) (hhi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {dec : UInt8}
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val)
             (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s = .ok () t) :
    TokenEffectGen b src dst mint auth amount s t ∧ b.key auth ∈ signers := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    xfer_pre b nd (mint := mint) (auth := auth) hne htok pre
  obtain ⟨_, _, _, _, hle, hov, hdebit, hcredit, hSO, hDO, hSL, hDL, hSM, hDM, hAuthD, hSOw, hDOw,
    hSS, hDS, _, _, _, hDDel, hSDel, hSW, hDW, hSig, hFr, _, hSO0, hDO0, hSL0, hDL0, _, _⟩ :=
    tokenTransferChecked_general_ok hPol rfl (by omega) hhi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 run
  exact ⟨xfer_core b nd pre hsrc hdst hle hov hdebit hcredit hSO0 hDO0 hSL0 hDL0 hSM hDM hAuthD hSOw hDOw
      hSS hDS hDDel hSDel hSW hDW hFr, (signer_flag b nd pre auth).mp hSig⟩

/-- PDA-signed `TransferChecked` between two clean slots: model-free effect and PDA derivation fact. -/
private theorem transfer_effect_signed (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7}
    (hne : src ≠ dst) (htok : b.key 6 = splTokenProgId)
    {s t : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hsrc : src.val ∉ dirty) (hdst : dst.val ∉ dirty)
    (hPol : CpiPolicyAgave pid s.cpiHandler) (hCaller : s.callerProgramId = pubkeyToBytes pid)
    (hlo : 449 ≤ s.stackSp.toNat) (hhi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {dec : UInt8} {bump : UInt8}
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val)
             (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val)
             amount dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump s = .ok () t) :
    TokenEffectGen b src dst mint auth amount s t ∧
    (b.key auth ∉ signers →
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey s (AccountView.keyPtr (b.slotPtr 0))) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key auth)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    xfer_pre b nd (mint := mint) (auth := auth) hne htok pre
  have info0 := b.slot_info (nd 0)
  have ik := b.keyPtr_spanValid (nd 0)
  have hk := keyPtr_toNat_of_lt (a := b.slotPtr (0 : Fin 7).val) (by have := info0.2.1; omega)
  have h0 := info0.1
  have slotHdr := fun i => b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  obtain ⟨_, _, _, _, hle, hov, hdebit, hcredit, hSO, hDO, hSL, hDL, hSM, hDM, hAuthD, hSOw, hDOw,
    hSS, hDS, _, _, _, hDDel, hSDel, hSW, hDW, hPda, hFr, _, hSO0, hDO0, hSL0, hDL0, _, _⟩ :=
    tokenTransferCheckedSigned_general_ok hPol rfl hlo hhi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      (by rw [hk]; omega) ik.2 h12 h13 run
  refine ⟨xfer_core b nd pre hsrc hdst hle hov hdebit hcredit hSO0 hDO0 hSL0 hDL0 hSM hDM hAuthD hSOw hDOw
      hSS hDS hDDel hSDel hSW hDW hFr, fun hNot => ?_⟩
  have hz : s.mem (b.slotPtr auth.val + ABI.accIsSignerOffset) = 0 :=
    Classical.byContradiction fun hne' => hNot ((signer_flag b nd pre auth).mp hne')
  have := hPda hz
  rw [hCaller, (slotHdr auth).1] at this
  exact this

end Gen3

section Gen4

/-- Pairwise disjointness of two distinct non-duplicate serialized slots (with realloc padding). -/
private theorem slots_disj (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {i j : Fin 7} (hne : i ≠ j) :
    (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 ≤ (b.slotPtr j.val).toNat ∨
    (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr i.val).toNat :=
  TxCommitFrame.slotDisjoint hne (nd i) (nd j)

/-- Byte ranges of a token slot touched by a transfer: lamports and `data[64..129)`, as `Nat` bounds. -/
private def FB (b : Slots c metas signers ix pid) (j : Fin 7) (x : UInt64) : Prop :=
  ((b.slotPtr j.val).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + 80) ∨
  ((b.slotPtr j.val).toNat + 152 ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + 217)

private theorem footGen_fb (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (src dst : Fin 7) {x : UInt64}
    (h : SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) :
    FB b src x ∨ FB b dst x := by
  obtain ⟨isLo, isB, -⟩ := b.slot_info (nd src)
  obtain ⟨idLo, idB, -⟩ := b.slot_info (nd dst)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hl : ABI.accLamportsOffset.toNat = 72 := rfl
  have dS := dataPtr_toNat_of_lt (a := b.slotPtr src.val) (by omega)
  have dD := dataPtr_toNat_of_lt (a := b.slotPtr dst.val) (by omega)
  have pS : (AccountView.dataPtr (b.slotPtr src.val) + 64).toNat = (b.slotPtr src.val).toNat + 152 := by
    rw [span_add (AccountView.dataPtr (b.slotPtr src.val)) 64 (by rw [h64]; omega), dS, h64]
  have pD : (AccountView.dataPtr (b.slotPtr dst.val) + 64).toNat = (b.slotPtr dst.val).toNat + 152 := by
    rw [span_add (AccountView.dataPtr (b.slotPtr dst.val)) 64 (by rw [h64]; omega), dD, h64]
  have lS : ((b.slotPtr src.val) + ABI.accLamportsOffset).toNat = (b.slotPtr src.val).toNat + 72 := by
    rw [span_add (b.slotPtr src.val) ABI.accLamportsOffset (by rw [hl]; omega), hl]
  have lD : ((b.slotPtr dst.val) + ABI.accLamportsOffset).toNat = (b.slotPtr dst.val).toNat + 72 := by
    rw [span_add (b.slotPtr dst.val) ABI.accLamportsOffset (by rw [hl]; omega), hl]
  unfold SplTransferFootprintGen inSpan at h
  unfold FB
  rw [pS, pD, lS, lD, h65, h8] at h
  omega

private theorem fb_sub_full (b : Slots c metas signers ix pid) {j : Fin 7}
    (hz : (b.acct j).data.size = 165) {x : UInt64} (h : FB b j x) :
    (b.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 := by
  unfold FB at h; omega

/-- A write footprint made of dirty data slots and the transfer footprint. -/
private abbrev FrameGen (b : Slots c metas signers ix pid) (src dst : Fin 7) (dirty : List Nat)
    (s t : SvmState) : Prop :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots dirty x ∨ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    t.mem x = s.mem x

private theorem FrameGen.ofPhases {b : Slots c metas signers ix pid} {src dst : Fin 7}
    {xs ys dirty : List Nat} {pre mid after post : SvmState}
    (before : MemStackOr pre mid (b.inDirtyDataSlots xs))
    (transfer : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → after.mem x = mid.mem x)
    (tail : MemStackOr after post (b.inDirtyDataSlots ys))
    (hDirty : ∀ n ∈ xs ++ ys, n ∈ dirty) : FrameGen b src dst dirty pre post := by
  intro x hlo hx
  have hClean : ¬ b.inDirtyDataSlots dirty x := fun h => hx (Or.inl h)
  apply Eq.trans (AccountFrame.ofWrites tail x hlo _)
    ((transfer x hlo (fun h => hx (Or.inr h))).trans (AccountFrame.ofWrites before x hlo _))
  · rintro ⟨i, hi, hnd, hIn⟩
    exact hClean ⟨i, hDirty _ (List.mem_append_right _ hi), hnd, hIn⟩
  · rintro ⟨i, hi, hnd, hIn⟩
    exact hClean ⟨i, hDirty _ (List.mem_append_left _ hi), hnd, hIn⟩

/-- Preserve a byte in a serialized slot if writes to that same slot exclude it. -/
private theorem keep_slot_byte (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {dirty : List Nat} {post : SvmState} (frame : FrameGen b src dst dirty b.sPre post)
    {x : UInt64} (hx : inSlotFull (b.slotPtr i.val) (b.acct i).data.size x)
    (hData : i.val ∉ dirty ∨ x.toNat < (b.slotPtr i.val).toNat + 88)
    (hToken : (i ≠ src ∧ i ≠ dst) ∨ ¬ FB b i x) : post.mem x = b.sPre.mem x := by
  have hInfo := b.slot_info (nd i)
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold inSlotFull inSpanNat at hx
  apply frame x (by omega)
  rintro (⟨j, hj, hnd, hIn⟩ | hCpi)
  · have hJ := (b.slot_info hnd).2.1
    have hp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr_toNat_of_lt (by omega)
    unfold inSpanNat at hIn
    rw [hp] at hIn
    by_cases he : j = i
    · subst j
      exact hData.elim (fun hn => hn hj) (by omega)
    · rcases slots_disj b nd he with h | h <;> omega
  · have excludes (j : Fin 7) (hSize : (b.acct j).data.size = 165)
        (hNe : i ≠ j ∨ ¬ FB b i x) (hIn : FB b j x) : False := by
      by_cases he : i = j
      · subst j
        exact hNe.elim (fun hn => hn rfl) (fun hn => hn hIn)
      · have hFull := fb_sub_full b hSize hIn
        rcases slots_disj b nd he with h | h <;> omega
    rcases footGen_fb b nd src dst hCpi with hs | hd
    · exact excludes src hS (hToken.imp And.left id) hs
    · exact excludes dst hD (hToken.imp And.right id) hd

private theorem hdr_gen (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {dirty : List Nat} {post : SvmState} (frame : FrameGen b src dst dirty b.sPre post) (i : Fin 7) :
    ∀ x, inSlotOwnerDataLen (b.slotPtr i.val) x → post.mem x = b.sPre.mem x := by
  intro x hx
  have hEnd := (b.slot_info (nd i)).2.1
  have h40 : (b.slotPtr i.val + 40).toNat = (b.slotPtr i.val).toNat + 40 :=
    span_add _ _ (by change (b.slotPtr i.val).toNat + 40 < 2 ^ 64; omega)
  have h80 : (b.slotPtr i.val + 80).toNat = (b.slotPtr i.val).toNat + 80 :=
    span_add _ _ (by change (b.slotPtr i.val).toNat + 80 < 2 ^ 64; omega)
  apply keep_slot_byte b nd hS hD frame (i := i)
  · exact inSlotHeaderOrData_sub_inSlotFull hEnd (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx)
  · right
    simp only [inSlotOwnerDataLen, inSpanNat, h40, h80] at hx
    omega
  · right
    simp only [inSlotOwnerDataLen, inSpanNat, h40, h80] at hx
    unfold FB
    omega

private theorem core_readback (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {dirty : List Nat} {post : SvmState} (frame : FrameGen b src dst dirty b.sPre post)
    (hSrc : i ≠ src) (hDst : i ≠ dst) (hw : metaIsWritable metas (b.key i) = true) :
    TxCommitFrame.SlotReadback b post i := by
  refine (TxCommitFrame.readback_of_header ⟨nd i, hw⟩ ?_).1
  intro x hx
  symm
  have h88 : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan at hx
  apply keep_slot_byte b nd hS hD frame (i := i)
  · unfold inSlotFull inSpanNat
    omega
  · exact Or.inr (by omega)
  · exact Or.inl ⟨hSrc, hDst⟩

end Gen4

section Gen5

/-- Data bytes `[0, 64)` of a token slot outside the dirty slots stay untouched by the frame. -/
private theorem low_gen (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {dirty : List Nat} {post : SvmState} (frame : FrameGen b src dst dirty b.sPre post)
    {i : Fin 7} (hi : i.val ∉ dirty) :
    ∀ x, inSpanNat (b.dataPtr i.val) 64 x → post.mem x = b.sPre.mem x := by
  intro x hx
  have hEnd := (b.slot_info (nd i)).2.1
  have hp : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold inSpanNat at hx
  rw [hp] at hx
  apply keep_slot_byte b nd hS hD frame (i := i)
  · unfold inSlotFull inSpanNat
    omega
  · exact Or.inl hi
  · right
    unfold FB
    omega

/-- Chain-level readback of a transferred token slot, expressed through the transfer's post state `t`. -/
private theorem tok_commit (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {dirty : List Nat} {post t : SvmState} (frame : FrameGen b src dst dirty b.sPre post)
    {i : Fin 7} (hz : (b.acct i).data.size = 165) (hi : i.val ∉ dirty)
    (hSame : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → post.mem x = t.mem x)
    (hw : metaIsWritable metas (b.key i) = true) (ha : c.accts (b.key i) = some (b.acct i)) :
    ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
      a'.owner = (b.acct i).owner ∧ a'.data.size = 165 ∧
      a'.splMint = splMint t (b.slotPtr i.val) ∧ a'.splOwner = splOwner t (b.slotPtr i.val) ∧
      a'.splAmount = splBalance t (b.slotPtr i.val) ∧
      a'.splDelegateOpt = t.readU32 (b.dataPtr i.val + 72) ∧
      a'.splState = splState t (b.slotPtr i.val) ∧
      byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct i).data 0 ∧
      a'.splMint = (b.acct i).splMint := by
  have hH := hdr_gen b nd hS hD frame i
  obtain ⟨a', hc, hown, hsz, -, hb, -, h32, h64, hpk⟩ :=
    b.commitTx_dirty_readback post (nd i) ha hw
      (fun x hx => hH x (Or.inl hx)) (fun x hx => hH x (Or.inr hx))
  have hLow := low_gen b nd hS hD frame hi
  obtain ⟨hLo, hB, -⟩ := b.slot_info (nd i)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have inSlot (off : Nat) (n : UInt64) (hn : off + n.toNat ≤ 165) {x : UInt64}
      (hx : inSpan (b.dataPtr i.val + UInt64.ofNat off) n x) :
      inSpanNat (b.slotPtr i.val) 253 x := by
    have hp : (b.dataPtr i.val + UInt64.ofNat off).toNat = (b.slotPtr i.val).toNat + 88 + off :=
      (u64_add_ofNat_toNat_noWrap (by change (AccountView.dataPtr _).toNat + _ < _; omega)).trans
        (by change (AccountView.dataPtr _).toNat + _ = _; rw [hPD])
    unfold inSpan at hx; unfold inSpanNat; omega
  have r64 (off : Nat) (h : off + 8 ≤ 165) :
      post.readU64 (b.dataPtr i.val + UInt64.ofNat off) = t.readU64 (b.dataPtr i.val + UInt64.ofNat off) := by
    have hp : (b.dataPtr i.val + UInt64.ofNat off).toNat = (b.slotPtr i.val).toNat + 88 + off :=
      (u64_add_ofNat_toNat_noWrap (by change (AccountView.dataPtr _).toNat + _ < _; omega)).trans
        (by change (AccountView.dataPtr _).toNat + _ = _; rw [hPD])
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hSame x (inSlot off 8 (by
      have : (8 : UInt64).toNat = 8 := rfl; omega) hx))
  have r32 (off : Nat) (h : off + 4 ≤ 165) :
      post.readU32 (b.dataPtr i.val + UInt64.ofNat off) = t.readU32 (b.dataPtr i.val + UInt64.ofNat off) := by
    have hp : (b.dataPtr i.val + UInt64.ofNat off).toNat = (b.slotPtr i.val).toNat + 88 + off :=
      (u64_add_ofNat_toNat_noWrap (by change (AccountView.dataPtr _).toNat + _ < _; omega)).trans
        (by change (AccountView.dataPtr _).toNat + _ = _; rw [hPD])
    exact readU32_eq_of_memEqRange (by omega) (fun x hx => hSame x (inSlot off 4 (by
      have : (4 : UInt64).toNat = 4 := rfl; omega) hx))
  have rpk (off : Nat) (h : off + 32 ≤ 165) :
      readPubkey post (b.dataPtr i.val + UInt64.ofNat off) = readPubkey t (b.dataPtr i.val + UInt64.ofNat off) := by
    have hp : (b.dataPtr i.val + UInt64.ofNat off).toNat = (b.slotPtr i.val).toNat + 88 + off :=
      (u64_add_ofNat_toNat_noWrap (by change (AccountView.dataPtr _).toNat + _ < _; omega)).trans
        (by change (AccountView.dataPtr _).toNat + _ = _; rw [hPD])
    exact readPubkey_eq_of_memEqRange (by omega) (fun x hx => hSame x (inSlot off 32 (by
      have : (32 : UInt64).toNat = 32 := rfl; omega) hx))
  rw [hz] at hb h32 h64 hpk
  refine ⟨a', hc, hown, hsz.trans hz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ChainAcct.splMint splMint
    exact (hpk 0 (by omega)).trans (rpk 0 (by omega))
  · unfold ChainAcct.splOwner splOwner
    exact (hpk 32 (by omega)).trans (rpk 32 (by omega))
  · unfold ChainAcct.splAmount splBalance
    exact (h64 64 (by omega)).trans (r64 64 (by omega))
  · unfold ChainAcct.splDelegateOpt
    exact (h32 72 (by omega)).trans (r32 72 (by omega))
  · unfold ChainAcct.splState splState
    have := hb 108 (by omega)
    exact this.trans (hSame _ (by
      have hp : (b.dataPtr i.val + UInt64.ofNat 108).toNat = (b.slotPtr i.val).toNat + 88 + 108 :=
        (u64_add_ofNat_toNat_noWrap (by change (AccountView.dataPtr _).toNat + _ < _; omega)).trans
          (by change (AccountView.dataPtr _).toNat + _ = _; rw [hPD])
      unfold inSpanNat; omega))
  · have e1 := h32 0 (by omega)
    have e2 := r32 0 (by omega)
    have e3 : byteArrayReadU32 (b.acct i).data 0 =
        b.sPre.readU32 (b.dataPtr i.val + UInt64.ofNat 0) := by
      have hr := serializeTx_slot_readU32 c metas signers ix pid b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) 0
        (show 0 + 4 ≤ (b.acct i).data.size by omega)
      exact hr.symm
    rw [e3, e1, e2]
    have hp0 : (b.dataPtr i.val + UInt64.ofNat 0).toNat = (b.slotPtr i.val).toNat + 88 := by
      have := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := 0)
        (by change (AccountView.dataPtr _).toNat + _ < _; omega)
      rw [this]; change (AccountView.dataPtr _).toNat + 0 = _; omega
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    rw [← readU32_eq_of_memEqRange (s1 := post) (s2 := b.sPre) (by omega)
      (fun x hx => hLow x (by
        unfold inSpan at hx; unfold inSpanNat
        have : (4 : UInt64).toNat = 4 := rfl
        have hp : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
          unfold TxSlotBundle.dataPtr; exact hPD
        rw [hp0] at hx; omega))]
    exact r32 0 (by omega) ▸ rfl
  · have e1 := hpk 0 (by omega)
    have e3 : byteArrayReadPubkey (b.acct i).data 0 =
        readPubkey b.sPre (b.dataPtr i.val + UInt64.ofNat 0) := by
      have hr := serializeTx_slot_readPubkey c metas signers ix pid b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) 0
        (show 0 + 32 ≤ (b.acct i).data.size by omega)
      exact hr.symm
    have hp0 : (b.dataPtr i.val + UInt64.ofNat 0).toNat = (b.slotPtr i.val).toNat + 88 := by
      have := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := 0)
        (by change (AccountView.dataPtr _).toNat + _ < _; omega)
      rw [this]; change (AccountView.dataPtr _).toNat + 0 = _; omega
    unfold ChainAcct.splMint
    rw [e3, e1]
    exact readPubkey_eq_of_memEqRange (by omega)
      (fun x hx => hLow x (by
        unfold inSpan at hx; unfold inSpanNat
        have : (32 : UInt64).toNat = 32 := rfl
        have hp : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
          unfold TxSlotBundle.dataPtr; exact hPD
        rw [hp0] at hx; omega))

end Gen5

section Gen6

/-- A serialized token slot of size 165 is the stored account. -/
private theorem exists_of_size {b : Slots c metas signers ix pid} {i : Fin 7}
    (h : (b.acct i).data.size = 165) : c.accts (b.key i) = some (b.acct i) := by
  cases he : c.accts (b.key i) with
  | some a => rw [acct_eq he]
  | none =>
    have ho : (b.acct i).data.size = 0 := by
      unfold TxSlotBundle.acct Chain.acctOrEmpty
      rw [he]
      rfl
    omega

/-- Full `checkOwnedMagic` facts on a serialized slot. -/
private theorem ownedMagicFull {b : Slots c metas signers ix pid} {i : Fin 7}
    {sz : UInt64} {magic : UInt32} {err : UInt64} {s : SvmState}
    (nd : b.nonDup i = true) (hsz : 4 ≤ sz.toNat)
    (h : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err (b.sPreCpi hCpi) = .ok () s) :
    s = b.sPreCpi hCpi ∧ ∃ a, c.accts (b.key i) = some a ∧ a.data.size = sz.toNat ∧
      a.owner = pid ∧ byteArrayReadU32 a.data 0 = magic ∧ SpanValid (b.dataPtr i.val) sz := by
  rcases (verify_checkOwnedMagic_ok_iff ..).mp h with ⟨hO, hE, hM, rfl⟩
  rw [b.sPreCpi_readPubkey, b.sPreCpi_readPubkey] at hO
  rw [b.sPreCpi_readU64] at hE
  rw [b.sPreCpi_readU32] at hM
  have hpre : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err b.sPre = .ok () b.sPre :=
    (verify_checkOwnedMagic_ok_iff ..).mpr ⟨hO, hE, hM, rfl⟩
  obtain ⟨_, a, ha, ho, hs, hmg, hv⟩ := b.lift_checkOwnedMagic nd hsz hpre
  exact ⟨rfl, a, ha, hs, ho, hmg, hv⟩

/-- Pre-state facts about the two state slots, common to all vault handlers. -/
structure PreGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (stSz : UInt64) (stMagic : UInt32) : Prop where
  dexOwner : (b.acct 0).owner = pid
  dexSize : (b.acct 0).data.size = Dex.size.toNat
  dexMagic : byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX
  dexRead : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0)
  stOwner : (b.acct 1).owner = pid
  stSize : (b.acct 1).data.size = stSz.toNat
  stMagic : byteArrayReadU32 (b.acct 1).data 0 = stMagic
  stRead : codec.readBytes (b.acct 1).data = codec.read b.sPre (b.dataPtr 1)
  dexPresent : c.accts (b.key 0) = some (b.acct 0)
  stPresent : c.accts (b.key 1) = some (b.acct 1)

/-- Post-state facts of a vault handler with an arbitrary (native / delegated / any) SPL transfer. -/
structure PostGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (post : SvmState) : Prop where
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcOwner : (b.acct src).owner = splTokenProgId
  dstOwner : (b.acct dst).owner = splTokenProgId
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
  dexCommit : ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
    a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧
    Dex.readBytes a.data = dexUpdate (Dex.readBytes (b.acct 0).data)
  conservationCommit : Conserves (Dex.readBytes (b.acct 0).data) →
    ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
      a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧ Conserves (Dex.readBytes a.data)
  stateCommit : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
    a.owner = (b.acct 1).owner ∧ a.data.size = (b.acct 1).data.size ∧
    codec.readBytes a.data = stateUpdate (codec.readBytes (b.acct 1).data)
  srcCommit : ∃ a', (commitTx c metas signers post).accts (b.key src) = some a' ∧
    a'.owner = (b.acct src).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct src).splOwner ∧ a'.splState = 1 ∧
    ((b.acct src).splDelegateOpt = 0 → a'.splDelegateOpt = 0) ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a'.splAmount = (b.acct src).splAmount - amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct src).data 0
  dstCommit : ∃ a', (commitTx c metas signers post).accts (b.key dst) = some a' ∧
    a'.owner = (b.acct dst).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct dst).splOwner ∧ a'.splState = 1 ∧
    a'.splDelegateOpt = (b.acct dst).splDelegateOpt ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧
    a'.splAmount = (b.acct dst).splAmount + amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct dst).data 0
  others : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = some a →
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data
  othersNone : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = none →
    ∀ a', (commitTx c metas signers post).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0

private abbrev VaultResult {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (post : SvmState) : Prop :=
  PostGen codec b src dst mint amount dexUpdate stateUpdate post ∧
    VaultPost codec b src dst amount dexUpdate stateUpdate post

/-- Every non-dirty serialized slot is disjoint from the dirty data slots and transfer footprint. -/
private theorem W_disj (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165) :
    ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ (metas[j]'hj).key = b.key 0 → ¬ (metas[j]'hj).key = b.key 1 →
      ¬ (metas[j]'hj).key = b.key src → ¬ (metas[j]'hj).key = b.key dst →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      ¬ (b.inDirtyDataSlots [0, 1] x ∨
        SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) := by
  intro j hj hnd h0 h1 hs hd x hx hW
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold inSlotFull inSpanNat at hx
  have sep (i : Fin 7) (hk : ¬ (metas[j]'hj).key = b.key i) :
      (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ∨
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 +
        (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 ≤ (b.slotPtr i.val).toNat := by
    have hne : i.val ≠ j := fun he => hk (by
      change (metas[j]'hj).key = (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key
      simp only [he])
    have hh := serializeTx_nonDup_disj_slots c metas signers ix pid b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hne (b.hNonDup i (nd i)) hnd
    change (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ∨
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 +
        (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (b.slotPtr i.val).toNat at hh
    omega
  rcases hW with ⟨i, hi, hndi, hIn⟩ | hF
  · obtain ⟨-, hB', -⟩ := b.slot_info hndi
    have hPD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have hp : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := hPD
    unfold inSpanNat at hIn
    have hi' : i = 0 ∨ i = 1 := by
      have : i.val = 0 ∨ i.val = 1 := by simpa using hi
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hk : ¬ (metas[j]'hj).key = b.key i := by
      rcases hi' with h | h
      · subst h; exact h0
      · subst h; exact h1
    rcases sep i hk with h | h <;> omega
  · rcases footGen_fb b nd src dst hF with hs' | hd'
    · have := fb_sub_full b hS hs'
      rcases sep src hs with h | h <;> omega
    · have := fb_sub_full b hD hd'
      rcases sep dst hd with h | h <;> omega

private theorem finalizeGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {src dst mint auth : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α} {post s t : SvmState}
    (eff : TokenEffectGen b src dst mint auth amount s t)
    (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (frame : FrameGen b src dst [0, 1] b.sPre post)
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (hc : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0)))
    (hSrcSame : ∀ x, inSpanNat (b.slotPtr src.val) 253 x → post.mem x = t.mem x)
    (hDstSame : ∀ x, inSpanNat (b.slotPtr dst.val) 253 x → post.mem x = t.mem x) :
    VaultResult codec b src dst mint amount du au post := by
  have dp := codec_pre (svm_codec Dex) b (nd 0) d.present d.span d.fits
  have ap := codec_pre codec b (nd 1) a.present a.span a.fits
  have different {i j : Fin 7} (hi : i.val ∈ [0, 1]) (hj : j.val ∉ [0, 1]) : i ≠ j :=
    fun h => hj (h ▸ hi)
  have rbD := core_readback b nd eff.srcSize eff.dstSize frame
    (different (i := 0) (by decide) hsrcN) (different (i := 0) (by decide) hdstN) d.writable
  have rbA := core_readback b nd eff.srcSize eff.dstSize frame
    (different (i := 1) (by decide) hsrcN) (different (i := 1) (by decide) hdstN) a.writable
  let d' := (commitTx c metas signers post).acctOrEmpty (b.key 0)
  let a' := (commitTx c metas signers post).acctOrEmpty (b.key 1)
  have hdr : Dex.readBytes d'.data = Dex.read post (b.dataPtr 0) :=
    rbD.readStruct (svm_codec Dex) d.fitsPre
  have har : codec.readBytes a'.data = codec.read post (b.dataPtr 1) := rbA.readStruct codec a.fitsPre
  obtain ⟨s', hsc, hso, hssz, hsm, hsw, hsa, hsd, hss, hsmg, hsmk⟩ := tok_commit b nd eff.srcSize eff.dstSize
    frame eff.srcSize hsrcN hSrcSame eff.srcWritable (exists_of_size eff.srcSize)
  obtain ⟨d2, hdc2, hdo2, hdsz2, hdm', hdw', hda', hdd', hds', hdmg, hdmk⟩ := tok_commit b nd eff.srcSize
    eff.dstSize frame eff.dstSize hdstN hDstSame eff.dstWritable (exists_of_size eff.dstSize)
  have hp : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) := by
    rw [acct_eq d.present]; exact dp
  have dexRead := hdr.trans (hd.trans (congrArg du hp.symm))
  have stRead : codec.readBytes a'.data = au (codec.readBytes (b.acct 1).data) := by
    rw [acct_eq a.present]
    exact har.trans (ha.trans (congrArg au ap.symm))
  have conRead (hOld : Conserves (Dex.readBytes (b.acct 0).data)) : Conserves (Dex.readBytes d'.data) :=
    by rw [hdr]; exact hc (hp ▸ hOld)
  have untouched : ∀ k old, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst →
      c.accts k = some old → (commitTx c metas signers post).accts k = some old := by
    intro k old h0 h1 hs hd hk
    apply commitTx_acct_unchanged_of_mem_agree c metas signers ix pid post k old b.hB hk
    intro j hj hkj hnd
    dsimp only
    intro x hx
    have hInfo := serializeTx_slot_info c metas signers ix pid b.hB hj hnd
    have hOld : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hk]
    let p := accPtr ACC_MEM_LO b.specs j
    have hEnd : p.toNat + 88 + old.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      rw [← hOld]
      exact hInfo.2.1
    change inSpanNat (p + 40) (48 + old.data.size) x at hx
    unfold inSpanNat at hx
    have h40 : (p + 40).toNat = p.toNat + 40 :=
      span_add _ _ (by change p.toNat + 40 < 2 ^ 64; omega)
    rw [h40] at hx
    have hLo : ACC_MEM_LO.toNat ≤ p.toNat := hInfo.1
    apply frame x (by omega)
    apply W_disj b nd eff.srcSize eff.dstSize j hj hnd (hkj ▸ h0) (hkj ▸ h1) (hkj ▸ hs) (hkj ▸ hd)
    change inSlotFull p _ x
    unfold inSlotFull inSpanNat
    rw [hOld]
    omega
  refine ⟨?_, hd, ha, hc, ⟨d', rbD.lookup, dexRead⟩, fun h => ⟨d', rbD.lookup, conRead h⟩, ⟨a', rbA.lookup, stRead⟩,
    ⟨s', hsc, eff.funded, hsa.trans eff.debit⟩, ⟨d2, hdc2, eff.noOverflow, hda'.trans eff.credit⟩,
    untouched⟩
  refine ⟨frame, eff.srcSize, eff.dstSize, eff.srcOwner, eff.dstOwner,
    hsmk.symm.trans (hsm.trans eff.srcMint), hdmk.symm.trans (hdm'.trans eff.dstMint),
    ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, dexRead⟩, fun h => ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, conRead h⟩,
    ⟨a', rbA.lookup, rbA.owner_eq, rbA.data_size_eq, stRead⟩,
    ⟨s', hsc, hso, hssz, hsm.trans eff.srcMint, hsw.trans eff.srcOwnerKeep, hss.trans eff.srcStateT,
      fun h0 => hsd.trans (eff.srcDel h0), eff.funded, hsa.trans eff.debit, hsmg⟩,
    ⟨d2, hdc2, hdo2, hdsz2, hdm'.trans eff.dstMint, hdw'.trans eff.dstOwnerKeep,
      hds'.trans eff.dstStateT, hdd'.trans eff.dstDel, eff.noOverflow, hda'.trans eff.credit, hdmg⟩,
    fun k old h0 h1 hs hd hk => ⟨old, untouched k old h0 h1 hs hd hk, rfl, rfl⟩, ?_⟩
  · intro k h0 h1 hs hd hk a' hk'
    exact commitTx_preserves_universal_acct_pred
      (fun k0 a => c.accts k0 = none → ¬ (k0 = b.key 0 ∨ k0 = b.key 1 ∨ k0 = b.key src ∨ k0 = b.key dst) →
        a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h hNone hCl => h hNone hCl)
      (fun _ _ => fun _ _ => ⟨rfl, rfl⟩)
      c metas signers ix pid defaultCpiHandler post
      (fun x => b.inDirtyDataSlots [0, 1] x ∨
        SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) b.hB
      (fun k0 _ hSome hNone => by rw [hSome] at hNone; cases hNone)
      (fun x hx hn => frame x hx hn)
      (fun k0 j hj hkj hnd _ ⟨x, hx, hW⟩ _ hCl0 => by
        subst hkj
        exact absurd hW (W_disj b nd eff.srcSize eff.dstSize j hj hnd
          (fun h => hCl0 (Or.inl h)) (fun h => hCl0 (Or.inr (Or.inl h)))
          (fun h => hCl0 (Or.inr (Or.inr (Or.inl h)))) (fun h => hCl0 (Or.inr (Or.inr (Or.inr h)))) x
          (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas signers ix pid b.hB hj hnd).2.1 hx)))
      k a' hk' hk (fun hh => hh.elim h0 fun hh => hh.elim h1 fun hh => hh.elim hs hd)

end Gen6

/-- Untouched typed read across a transfer footprint (slot disjoint from both token slots). -/
private theorem keep_xfer {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {k : Fin 7} (hk1 : k ≠ src) (hk2 : k ≠ dst) {s t : SvmState}
    (hf : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → t.mem x = s.mem x)
    (hv : SpanValid (b.dataPtr k.val) codec.size) (hs : codec.size.toNat ≤ (b.acct k).data.size) :
    codec.read t (b.dataPtr k.val) = codec.read s (b.dataPtr k.val) := by
  apply codec.read_local hv
  intro x hx
  obtain ⟨hLo, hB, -⟩ := b.slot_info (nd k)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
  unfold inSpan at hx
  have hp : (b.dataPtr k.val).toNat = (b.slotPtr k.val).toNat + 88 := by
    unfold TxSlotBundle.dataPtr; exact hPD
  refine (hf x (by omega) ?_).symm
  intro hF
  rcases footGen_fb b nd src dst hF with h1 | h2
  · have := fb_sub_full b hS h1
    have := slots_disj b nd hk1.symm
    omega
  · have := fb_sub_full b hD h2
    have := slots_disj b nd hk2.symm
    omega

local macro "check_state_full" h:ident b:ident nd:ident wd:ident wa:ident " as " d:ident a:ident
    fd:ident fa:ident : tactic =>
  `(tactic| (
    peel $h as ignored _st hdMagic
    cases ignored
    obtain ⟨hdState, da, hda, hds, hdo, hdm, hdv⟩ := ownedMagicFull ($nd 0) (by decide) hdMagic
    subst _st
    let $d : StateSlot $b 0 Dex.size := ⟨da, hda, (Nat.le_of_eq hds.symm), hdv, $wd⟩
    have $fd := And.intro hds (And.intro hdo hdm)
    peel $h as ignored _st haMagic
    cases ignored
    obtain ⟨haState, aa, haa, haz, hao, ham, hav⟩ := ownedMagicFull ($nd 1) (by decide) haMagic
    subst _st
    let $a : StateSlot $b 1 _ := ⟨aa, haa, (Nat.le_of_eq haz.symm), hav, $wa⟩
    have $fa := And.intro haz (And.intro hao ham)))

private theorem pre_gen {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {sz : UInt64} {magic : UInt32} (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    (hDex : d.acct.data.size = Dex.size.toNat ∧ d.acct.owner = pid ∧
      byteArrayReadU32 d.acct.data 0 = MAGIC_DEX)
    (hState : a.acct.data.size = sz.toNat ∧ a.acct.owner = pid ∧
      byteArrayReadU32 a.acct.data 0 = magic) : PreGen codec b sz magic := by
  have hd := acct_eq d.present
  have ha := acct_eq a.present
  have dr := codec_pre (svm_codec Dex) b (nd 0) d.present d.span d.fits
  have ar := codec_pre codec b (nd 1) a.present a.span a.fits
  exact ⟨hd.symm ▸ hDex.2.1, hd.symm ▸ hDex.1, hd.symm ▸ hDex.2.2, hd.symm ▸ dr,
    ha.symm ▸ hState.2.1, ha.symm ▸ hState.1, ha.symm ▸ hState.2.2, ha.symm ▸ ar,
    hd.symm ▸ d.present, ha.symm ▸ a.present⟩

set_option hygiene false in
local macro "prove_market_deposit" run:ident " with " op:ident bounds:ident policy:ident ix:ident
    post:ident " using " writeBucket:ident writeTotal:ident conserves:ident : tactic =>
  `(tactic| (
    unfold $op at $run:ident
    unpack_vault $run with (ordinary_parse $bounds) as b nd
    guard $run as len
    check_flags $run b nd as sig wd wa
    pure_step $run with requireWritable_ok_iff .. as _wsrc
    pure_step $run with requireWritable_ok_iff .. as _wvault
    check_state_full $run b nd wd wa as d a fd fa
    pure_step $run with requireKeyEq_ok_iff .. as hlink
    check_transfer $run b nd sig vaultSlots as auth
    read_step $run with Market.get_status_ok_iff ..
    guard $run as hstatus
    replace $run := SvmPeel.bind_loadU64_ok $run
    rw [amount_read b (of_decide_eq_true len)] at $run:ident
    guard $run as hpos
    read_step $run with Dex.get_decimals_ok_iff ..
    peel $run as ignored t hXfer
    cases ignored
    obtain ⟨eff, _⟩ := transfer_effect_user b nd (src := 3) (dst := 5) (mint := 4) (auth := 2) (by decide)
      auth.tokenProgram (preCpi_frame b) (by decide) (by decide)
      $policy (by change 449 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hXfer
    write_add $run (nd 1) a $writeBucket as ma _ovM fm
    write_add $run (nd 0) d $writeTotal as da ovD fd'
    write_add $run (nd 0) d Dex.read_after_add_vaultBalance as va ovV fv
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp $run
    have fdv := fd'.trans_same fv
    have frame := writes_join fm fdv
    have hfr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ SplTransferFootprintGen (b.slotPtr (3 : Fin 7).val) (b.slotPtr (5 : Fin 7).val) x →
        t.mem x = b.sPre.mem x := fun x hx hn => eff.frame x hx hn
    have preD := keep_xfer (svm_codec Dex) b nd eff.srcSize eff.dstSize (k := 0) (by decide) (by decide) hfr
        d.span d.fitsPre
    have preM := keep_xfer (svm_codec Market) b nd eff.srcSize eff.dstSize (k := 1) (by decide) (by decide) hfr
        a.span a.fitsPre
    change Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) at preD
    change Market.read t (b.dataPtr 1) = Market.read b.sPre (b.dataPtr 1) at preM
    have midD := keep_after_write (svm_codec Dex) b (nd 0) fm (by decide) d.span d.fitsPre
    have postM := keep_after_write (svm_codec Market) b (nd 1) fdv (by decide) a.span a.fitsPre
    change Dex.read _ (b.dataPtr 0) = Dex.read t (b.dataPtr 0) at midD
    change Market.read $post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
    simp only [Fin.val_zero, Fin.val_one] at va da ma ovV ovD
    have frameAll : FrameGen b 3 5 [0, 1] b.sPre $post :=
      FrameGen.ofPhases (preCpi_frame b) eff.frame frame (by intro n hn; simpa [or_comm] using hn)
    have hSrcSame := agree_between b frame (nd 3) (by decide) (n := 253) (by have := eff.srcSize; omega)
    have hDstSame := agree_between b frame (nd 5) (by decide) (n := 253) (by have := eff.dstSize; omega)
    have hlink' : (Market.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
      replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
        (Market.read b.sPre (b.dataPtr 1)).dex :=
        (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg Market.dex (cpi_market b _)))
      rw [← hlink]
      exact b.lift_read_keyPtr (i := 0) (nd 0)
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    refine ⟨b, auth, of_decide_eq_true hpos, hlink', ((Bool.or_eq_true _ _).mp hstatus).imp beq_iff_eq.mp beq_iff_eq.mp,
      eff.auth, hPre, ?_⟩
    refine finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
      hSrcSame hDstSame
    · rw [va, da, midD, preD]
    · change Market.read $post (b.dataPtr 1) = _
      rw [postM, ma, preM]
    · intro hCon
      rw [va, da, midD, preD]
      rw [da, midD, preD] at ovV
      rw [midD, preD] at ovD
      exact $conserves (Dex.read b.sPre (b.dataPtr 0)) (byteArrayReadU64 $ix 1) ovD ovV hCon))

private theorem handleDepositInsurance_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let m := Market.read b.sPre (b.dataPtr 1)
      Authorization b vaultSlots ∧ 0 < amount ∧ m.dex = b.key 0 ∧
      (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧
      ((b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧
      VaultResult (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalInsurance := d.totalInsurance + amount})
        (fun m => {m with insurance := m.insurance + amount}) post := by
  prove_market_deposit h with handleDepositInsurance hB hPol ix post using
    Market.read_after_add_insurance Dex.read_after_add_totalInsurance add_totalInsurance_conserves

/-- A direct insurance deposit credits the market bucket and its DEX total. -/
theorem handleDepositInsurance_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let m := Market.read b.sPre (b.dataPtr 1)
      Authorization b vaultSlots ∧ 0 < amount ∧ m.dex = b.key 0 ∧
      (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧
      (StandardTransfer b 3 5 4 →
        VaultPost (svm_codec Market) b 3 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalInsurance := d.totalInsurance + amount})
          (fun m => {m with insurance := m.insurance + amount}) post) := by
  obtain ⟨b, auth, pos, link, status, _, _, facts⟩ := handleDepositInsurance_complete hB hPol h
  exact ⟨b, auth, pos, link, status, fun _ => facts.2⟩

/-- Op 8 (general SPL): market insurance deposit, native / delegated / any token states. -/
theorem handleDepositInsurance_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let m := Market.read b.sPre (b.dataPtr 1)
      Authorization b vaultSlots ∧ 0 < amount ∧ m.dex = b.key 0 ∧
      (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧
      ((b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧
      PostGen (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalInsurance := d.totalInsurance + amount})
        (fun m => {m with insurance := m.insurance + amount}) post := by
  obtain ⟨b, auth, pos, link, status, transferAuth, pre, facts⟩ := handleDepositInsurance_complete hB hPol h
  exact ⟨b, auth, pos, link, status, transferAuth, pre, facts.1⟩

private theorem sub_runtime3 {base off amount err result : UInt64} {s t : SvmState}
    (h : LeanSVM.subU64At base off amount err s = .ok result t) :
    t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp ∧ t.callerProgramId = s.callerProgramId := by
  obtain ⟨_, _, _, rfl⟩ := (subU64At_ok_iff ..).mp h
  exact ⟨rfl, rfl, rfl⟩

local macro "subtract_field3" h:ident "(" nd:term ")" d:ident lemma:term
    " as " eq:ident bound:ident frame:ident runtime:ident : tactic =>
  `(tactic| (
    peel $h as r t hwrite
    have $runtime := sub_runtime3 hwrite
    obtain ⟨$eq, _, _, $bound, hw⟩ := ($lemma) _ _ _ r _ t (StateSlot.span $d) hwrite
    have $frame := field_frame $d $nd (by decide) hw))

-- Signed market debits share the DEX writes, PDA transfer, and database readback.
set_option hygiene false in
local macro "prove_market_debit" run:ident ix:ident handler:ident policy:ident post:ident
    " tokens " src:num dst:num mint:num " quantity " amount:term
    " using " writeBucket:ident writeTotal:ident conserves:ident authority:ident : tactic =>
  `(tactic| (
    subtract_field3 $run (nd 1) a $writeBucket as ma _leM fm rm
    subtract_field3 $run (nd 0) d $writeTotal as da leD fd' rd
    subtract_field3 $run (nd 0) d Dex.read_after_sub_vaultBalance as va leV fv rv
    read_step $run with Dex.get_decimals_ok_iff ..
    read_step $run with Dex.get_vaultBump_ok_iff ..
    have hXfer := $run
    have fdv := fd'.trans_same fv
    have fw := writes_join (preCpi_frame b) (writes_join fm fdv)
    have hsp : _ = STACK_MEM_HI := rv.2.1.trans (rd.2.1.trans rm.2.1)
    have hCaller0 : (b.sPreCpi $handler).callerProgramId = pubkeyToBytes pid :=
      (serializeTx_resets_runtime c metas signers $ix pid).2.2.2.2
    have ready := stack_lower hsp
    obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := $src) (dst := $dst) (mint := $mint) (auth := $src) (by decide)
      auth.tokenProgram fw (by decide) (by decide)
      (by rw [rv.1.trans (rd.1.trans rm.1)]; exact $policy)
      (rv.2.2.trans (rd.2.2.trans (rm.2.2.trans hCaller0)))
      ready (by rw [hsp]; exact Nat.le_refl _) hXfer
    have hfr := eff.frame
    have postD := keep_xfer (svm_codec Dex) b nd eff.srcSize eff.dstSize (k := 0) (by decide) (by decide) hfr
      d.span d.fitsPre
    have postM := keep_xfer (svm_codec Market) b nd eff.srcSize eff.dstSize (k := 1) (by decide) (by decide) hfr
      a.span a.fitsPre
    have midD := keep_after_write (svm_codec Dex) b (nd 0) fm (by decide) d.span d.fitsPre
    have midM := keep_after_write (svm_codec Market) b (nd 1) fdv (by decide) a.span a.fitsPre
    replace midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
      midD.trans (cpi_dex b _)
    change Market.read _ (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at midM
    change Dex.read $post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
    change Market.read $post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
    simp only [Fin.val_zero, Fin.val_one] at ma da va leD leV
    have frameAll : FrameGen b $src $dst [0, 1] b.sPre $post :=
      FrameGen.ofPhases (ys := []) fw eff.frame (fun _ _ => rfl)
      (by intro n hn; simpa [or_comm] using hn)
    have hlink' : (Market.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
      replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
        (Market.read b.sPre (b.dataPtr 1)).dex :=
        (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg Market.dex (cpi_market b _)))
      rw [← hlink]
      exact b.lift_read_keyPtr (i := 0) (nd 0)
    have hauth' : $authority (Market.read b.sPre (b.dataPtr 1)) = b.key 2 := by
      replace hauth : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) =
        $authority (Market.read b.sPre (b.dataPtr 1)) :=
        (b.sPreCpi_readPubkey _ _).symm.trans (hauth.trans (congrArg $authority (cpi_market b _)))
      rw [← hauth]
      exact b.lift_read_keyPtr (i := 2) (nd 2)
    have hpda' : ∃ bump : UInt8, b.key $src ∉ signers →
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
          pubkeyToBytes (b.key $src) := by
      by_cases hn : b.key $src ∈ signers
      · exact ⟨0, fun hNot => absurd hn hNot⟩
      · have := hpda hn
        rw [show readPubkey _ (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 from
          (b.slot_hdr_info_of_unchanged (nd 0) (b.hdr_unchanged_of_inDirtyDataSlots fw (nd 0))).1] at this
        exact ⟨_, fun _ => this⟩
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    have hleV' : ($amount).toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat := by
      have h1 := leV
      rw [da, midD] at h1
      rw [hPre.dexRead]; exact h1
    refine ⟨b, auth, hlink', hnon, hauth', of_decide_eq_true hpos, of_decide_eq_true hfund, hpda', hleV',
      hPre, ?_⟩
    refine finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · rw [postD, va, da, midD] <;> rfl
    · change Market.read $post (b.dataPtr 1) = _
      rw [postM, midM, ma, cpi_market b] <;> rfl
    · intro hCon
      rw [postD, va, da, midD]
      rw [da, midD] at leV
      rw [midD] at leD
      exact $conserves (Dex.read b.sPre (b.dataPtr 0)) $amount leD leV hCon))

set_option hygiene false in
local macro "prove_market_withdraw" run:ident " with " op:ident bounds:ident policy:ident ix:ident
    handler:ident post:ident " using " writeBucket:ident writeTotal:ident conserves:ident " reading " readBucket:ident " auth_field " authority:ident : tactic =>
  `(tactic| (
    unfold $op at $run:ident
    unpack_vault $run with (ordinary_parse $bounds) as b nd
    guard $run as len
    check_flags $run b nd as sig wd wa
    pure_step $run with requireWritable_ok_iff .. as _wsrc
    pure_step $run with requireWritable_ok_iff .. as _wvault
    check_state_full $run b nd wd wa as d a fd fa
    pure_step $run with requireKeyEq_ok_iff .. as hlink
    read_authority $run as hnon hauth
    rw [b.sPreCpi_readPubkey] at hnon
    check_transfer $run b nd sig vaultSlots as auth
    replace $run := SvmPeel.bind_loadU64_ok $run
    rw [amount_read b (of_decide_eq_true len)] at $run:ident
    guard $run as hpos
    read_step $run with $readBucket ..
    guard $run as hfund
    rw [cpi_market b] at hfund
    prove_market_debit $run $ix $handler $policy $post tokens 5 3 4
      quantity (byteArrayReadU64 $ix 1) using $writeBucket $writeTotal $conserves $authority))


private theorem handleWithdrawInsurance_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let m := Market.read b.sPre (b.dataPtr 1)
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ m.dex = b.key 0 ∧
      m.insuranceAuth ≠ Pubkey.zero ∧ m.insuranceAuth = b.key 2 ∧
      0 < amount ∧ amount ≤ m.insurance ∧
      (∃ bump : UInt8, b.key 5 ∉ signers →
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
          pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧
      VaultResult (svm_codec Market) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalInsurance := d.totalInsurance - amount})
        (fun m => {m with insurance := m.insurance - amount}) post := by
  prove_market_withdraw h with handleWithdrawInsurance hB hPol ix hCpi post using
    Market.read_after_sub_insurance Dex.read_after_sub_totalInsurance sub_totalInsurance_conserves
    reading Market.get_insurance_ok_iff auth_field Market.insuranceAuth

/-- A signed insurance debit reduces only its market bucket, DEX total, and vault. -/
theorem handleWithdrawInsurance_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let m := Market.read b.sPre (b.dataPtr 1)
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ m.dex = b.key 0 ∧
      m.insuranceAuth ≠ Pubkey.zero ∧ m.insuranceAuth = b.key 2 ∧
      0 < amount ∧ amount ≤ m.insurance ∧
      (StandardTransfer b 5 3 4 →
        VaultPost (svm_codec Market) b 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalInsurance := d.totalInsurance - amount})
          (fun m => {m with insurance := m.insurance - amount}) post) := by
  obtain ⟨b, auth, link, nonzero, authority, pos, funded, _, _, _, facts⟩ := handleWithdrawInsurance_complete hB hPol h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, fun _ => facts.2⟩

/-- Op 9 (general SPL): signed market insurance withdrawal, native / delegated / any token states. -/
theorem handleWithdrawInsurance_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let m := Market.read b.sPre (b.dataPtr 1)
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ m.dex = b.key 0 ∧
      m.insuranceAuth ≠ Pubkey.zero ∧ m.insuranceAuth = b.key 2 ∧
      0 < amount ∧ amount ≤ m.insurance ∧
      (∃ bump : UInt8, b.key 5 ∉ signers →
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
          pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧
      PostGen (svm_codec Market) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalInsurance := d.totalInsurance - amount})
        (fun m => {m with insurance := m.insurance - amount}) post := by
  obtain ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts⟩ := handleWithdrawInsurance_complete hB hPol h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts.1⟩

/-! ## Track A -/

private theorem handleDepositBuffer_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let m := Market.read b.sPre (b.dataPtr 1)
      Authorization b vaultSlots ∧ 0 < amount ∧ m.dex = b.key 0 ∧
      (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧
      ((b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧
      VaultResult (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
        (fun m => {m with buffer := m.buffer + amount}) post := by
  prove_market_deposit h with handleDepositBuffer hB hPol ix post using
    Market.read_after_add_buffer Dex.read_after_add_totalBuffer add_totalBuffer_conserves

/-- A direct buffer deposit credits the market bucket and its DEX total. -/
theorem handleDepositBuffer_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let m := Market.read b.sPre (b.dataPtr 1)
      Authorization b vaultSlots ∧ 0 < amount ∧ m.dex = b.key 0 ∧
      (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧
      (StandardTransfer b 3 5 4 →
        VaultPost (svm_codec Market) b 3 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
          (fun m => {m with buffer := m.buffer + amount}) post) := by
  obtain ⟨b, auth, pos, link, status, _, _, facts⟩ := handleDepositBuffer_complete hB hPol h
  exact ⟨b, auth, pos, link, status, fun _ => facts.2⟩

/-- Op 24 (general SPL): market buffer deposit, native / delegated / any token states. -/
theorem handleDepositBuffer_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let m := Market.read b.sPre (b.dataPtr 1)
      Authorization b vaultSlots ∧ 0 < amount ∧ m.dex = b.key 0 ∧
      (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧
      ((b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧
      PostGen (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
        (fun m => {m with buffer := m.buffer + amount}) post := by
  obtain ⟨b, auth, pos, link, status, transferAuth, pre, facts⟩ := handleDepositBuffer_complete hB hPol h
  exact ⟨b, auth, pos, link, status, transferAuth, pre, facts.1⟩

private theorem handleWithdrawBuffer_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let m := Market.read b.sPre (b.dataPtr 1)
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ m.dex = b.key 0 ∧
      m.bufferAuth ≠ Pubkey.zero ∧ m.bufferAuth = b.key 2 ∧
      0 < amount ∧ amount ≤ m.buffer ∧
      (∃ bump : UInt8, b.key 5 ∉ signers →
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
          pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧
      VaultResult (svm_codec Market) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalBuffer := d.totalBuffer - amount})
        (fun m => {m with buffer := m.buffer - amount}) post := by
  prove_market_withdraw h with handleWithdrawBuffer hB hPol ix hCpi post using
    Market.read_after_sub_buffer Dex.read_after_sub_totalBuffer sub_totalBuffer_conserves
    reading Market.get_buffer_ok_iff auth_field Market.bufferAuth

/-- A signed buffer debit reduces only its market bucket, DEX total, and vault. -/
theorem handleWithdrawBuffer_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let m := Market.read b.sPre (b.dataPtr 1)
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ m.dex = b.key 0 ∧
      m.bufferAuth ≠ Pubkey.zero ∧ m.bufferAuth = b.key 2 ∧
      0 < amount ∧ amount ≤ m.buffer ∧
      (StandardTransfer b 5 3 4 →
        VaultPost (svm_codec Market) b 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalBuffer := d.totalBuffer - amount})
          (fun m => {m with buffer := m.buffer - amount}) post) := by
  obtain ⟨b, auth, link, nonzero, authority, pos, funded, _, _, _, facts⟩ := handleWithdrawBuffer_complete hB hPol h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, fun _ => facts.2⟩

/-- Op 25 (general SPL): signed market buffer withdrawal, native / delegated / any token states. -/
theorem handleWithdrawBuffer_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let m := Market.read b.sPre (b.dataPtr 1)
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ m.dex = b.key 0 ∧
      m.bufferAuth ≠ Pubkey.zero ∧ m.bufferAuth = b.key 2 ∧
      0 < amount ∧ amount ≤ m.buffer ∧
      (∃ bump : UInt8, b.key 5 ∉ signers →
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
          pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧
      PostGen (svm_codec Market) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalBuffer := d.totalBuffer - amount})
        (fun m => {m with buffer := m.buffer - amount}) post := by
  obtain ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts⟩ := handleWithdrawBuffer_complete hB hPol h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts.1⟩

private theorem handleClaimReward_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let m := Market.read b.sPre (b.dataPtr 1)
      let amount := if byteArrayReadU64 ix 1 == 0 then m.rewardAccrued else byteArrayReadU64 ix 1
      Authorization b rewardSlots ∧ m.dex = b.key 0 ∧
      m.rewardRecipient ≠ Pubkey.zero ∧ m.rewardRecipient = b.key 2 ∧
      0 < amount ∧ amount ≤ m.rewardAccrued ∧
      (∃ bump : UInt8, b.key 4 ∉ signers →
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
          pubkeyToBytes (b.key 4)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧
      VaultResult (svm_codec Market) b 4 5 3 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount})
        (fun m => {m with rewardAccrued := m.rewardAccrued - amount}) post := by
  unfold handleClaimReward at h
  unpack_vault h with (claim_parse hB) as b nd
  guard h as len
  check_flags h b nd as sig wd wa
  pure_step h with requireWritable_ok_iff .. as _wsrc
  pure_step h with requireWritable_ok_iff .. as _wvault
  check_state_full h b nd wd wa as d a fd fa
  pure_step h with requireKeyEq_ok_iff .. as hlink
  check_transfer h b nd sig rewardSlots as auth
  read_authority h as hnon hauth
  rw [b.sPreCpi_readPubkey] at hnon
  replace h := SvmPeel.bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  read_step h with Market.get_rewardAccrued_ok_iff ..
  guard h as hb
  obtain ⟨hpos, hfund⟩ := (Bool.and_eq_true_iff).mp hb
  rw [cpi_market b] at hpos hfund h
  prove_market_debit h ix hCpi hPol post tokens 4 5 3
    quantity (if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued
      else byteArrayReadU64 ix 1)
    using Market.read_after_sub_rewardAccrued Dex.read_after_sub_totalRewards
      sub_totalRewards_conserves Market.rewardRecipient

/-- A signed rewardAccrued debit reduces only its market bucket, DEX total, and vault. -/
theorem handleClaimReward_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let m := Market.read b.sPre (b.dataPtr 1)
      let amount := if byteArrayReadU64 ix 1 == 0 then m.rewardAccrued else byteArrayReadU64 ix 1
      Authorization b rewardSlots ∧ m.dex = b.key 0 ∧
      m.rewardRecipient ≠ Pubkey.zero ∧ m.rewardRecipient = b.key 2 ∧
      0 < amount ∧ amount ≤ m.rewardAccrued ∧
      (StandardTransfer b 4 5 3 →
        VaultPost (svm_codec Market) b 4 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount})
          (fun m => {m with rewardAccrued := m.rewardAccrued - amount}) post) := by
  obtain ⟨b, auth, link, nonzero, authority, pos, funded, _, _, _, facts⟩ := handleClaimReward_complete hB hPol h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, fun _ => facts.2⟩

/-- Op 21 (general SPL): signed market reward claim, native / delegated / any token states. -/
theorem handleClaimReward_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let m := Market.read b.sPre (b.dataPtr 1)
      let amount := if byteArrayReadU64 ix 1 == 0 then m.rewardAccrued else byteArrayReadU64 ix 1
      Authorization b rewardSlots ∧ m.dex = b.key 0 ∧
      m.rewardRecipient ≠ Pubkey.zero ∧ m.rewardRecipient = b.key 2 ∧
      0 < amount ∧ amount ≤ m.rewardAccrued ∧
      (∃ bump : UInt8, b.key 4 ∉ signers →
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
          pubkeyToBytes (b.key 4)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧
      PostGen (svm_codec Market) b 4 5 3 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount})
        (fun m => {m with rewardAccrued := m.rewardAccrued - amount}) post := by
  obtain ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts⟩ := handleClaimReward_complete hB hPol h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts.1⟩

/-! ## Track B -/

/-! ### Portfolio leg-window frame (Op 6 / Op 7 reuse) -/

/-- Memory outside one 8-byte field write is unchanged. -/
private theorem pflB_field_keep {base : Ptr} {off : UInt64} {s t : SvmState}
    (hw : StructMemWrites base [⟨off, 8⟩] s t) (hnw : base.toNat + off.toNat + 8 < 2 ^ 64)
    {x : UInt64} (hlo : ACC_MEM_LO.toNat ≤ x.toNat)
    (hx : x.toNat < base.toNat + off.toNat ∨ base.toNat + off.toNat + 8 ≤ x.toNat) :
    t.mem x = s.mem x := by
  apply hw x
  rintro (h | ⟨f, hf, hin⟩)
  · have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega
  · simp only [List.mem_singleton] at hf
    subst hf
    unfold inFieldSpan inSpan at hin
    dsimp only at hin
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), h8] at hin
    omega

/-- The leg window `[data+144, data+976)` of the state slot (a portfolio account, slot 1). -/
def PflWinB (b : Slots c metas signers ix pid) (s t : SvmState) : Prop :=
  ∀ x : UInt64, (b.dataPtr 1).toNat + 144 ≤ x.toNat → x.toNat < (b.dataPtr 1).toNat + 976 →
    t.mem x = s.mem x

private theorem PflWinB.trans {b : Slots c metas signers ix pid} {s t u : SvmState}
    (h : PflWinB b s t) (g : PflWinB b t u) : PflWinB b s u :=
  fun x h1 h2 => (g x h1 h2).trans (h x h1 h2)

private theorem pfl_win_data (b : Slots c metas signers ix pid)
    (nd : b.nonDup 1 = true) (hsz : (b.acct 1).data.size = portfolioLayout.totalSize.toNat)
    {s t : SvmState} {dirty : List Nat} (hc : 1 ∉ dirty)
    (h : MemStackOr s t (b.inDirtyDataSlots dirty)) : PflWinB b s t := by
  have hData := (b.slot_unchanged_of_memStackOr
    (h.weaken fun _ hx => b.inDirtyDataSlots_sub_inDirtySlots hx) nd hc).2
  intro x hlo hhi
  apply (hData x ?_).symm
  rw [hsz]
  unfold inSpan
  change (b.dataPtr 1).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 1).toNat + 976
  exact ⟨by omega, hhi⟩

/-- A header field write in the portfolio slot leaves the portfolio leg window untouched. -/
private theorem pflB_win_self (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (hsz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat)
    {off : UInt64} (hfit : off.toNat + 8 ≤ PortfolioHeader.size.toNat)
    {s t : SvmState} (hw : StructMemWrites (b.dataPtr 1) [⟨off, 8⟩] s t) :
    PflWinB b s t := by
  intro x hx1 hx2
  have hJ := b.slot_info (nd 1)
  simp only [Fin.val_one] at hJ
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hT : portfolioLayout.totalSize.toNat = 976 := by decide
  have hH : PortfolioHeader.size.toNat = 144 := by decide
  rw [hT] at hsz1
  have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPj := dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hd1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := by
    unfold TxSlotBundle.dataPtr; exact hPj
  have hnw : (b.dataPtr 1).toNat + off.toNat + 8 < 2 ^ 64 := by have := hJ.2.1; omega
  have hlo : ACC_MEM_LO.toNat ≤ x.toNat := by omega
  exact pflB_field_keep hw hnw hlo (Or.inr (by omega))

/-- A transfer footprint (slots `src`, `dst`, both different from slot 1) leaves the leg window untouched. -/
private theorem pflB_win_xfer (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (h1s : (1 : Fin 7) ≠ src) (h1d : (1 : Fin 7) ≠ dst)
    (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    (hsz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat) {s t : SvmState}
    (hf : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → t.mem x = s.mem x) :
    PflWinB b s t := by
  intro x hx1 hx2
  have hJ := b.slot_info (nd 1)
  simp only [Fin.val_one] at hJ
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hT : portfolioLayout.totalSize.toNat = 976 := by decide
  rw [hT] at hsz1
  have hPj := dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hd1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := by
    unfold TxSlotBundle.dataPtr; exact hPj
  refine hf x (by omega) ?_
  intro hF
  rcases footGen_fb b nd src dst hF with h | h
  · have := fb_sub_full b hS h
    have := slots_disj b nd h1s
    simp only [Fin.val_one] at this
    omega
  · have := fb_sub_full b hD h
    have := slots_disj b nd h1d
    simp only [Fin.val_one] at this
    omega

/-- Exported account-level consequence: committed portfolio leg bytes equal the pre-state bytes. -/
def PflLegsB (b : Slots c metas signers ix pid) (post : SvmState) : Prop :=
  ∀ a', (commitTx c metas signers post).accts (b.key 1) = some a' →
    ∀ i, PortfolioHeader.size.toNat ≤ i → i < portfolioLayout.totalSize.toNat →
      byteArrayRead a'.data i = byteArrayRead (b.acct 1).data i

private theorem pflB_legs (b : Slots c metas signers ix pid) (nd : b.nonDup 1 = true)
    {post : SvmState} (rd : TxCommitFrame.SlotReadback b post 1)
    (hsz : (b.acct 1).data.size = portfolioLayout.totalSize.toNat)
    (win : PflWinB b b.sPre post) : PflLegsB b post := by
  intro a' hc i hlo hhi
  rw [rd.lookup] at hc
  cases hc
  have hi : i < (b.acct 1).data.size := by omega
  rw [rd.data_eq, byteArrayRead_readByteArray _ _ _ _ hi, ← (b.slot_info nd).2.2.2.2.2.2.2.2.2 i hi]
  have hx : (b.dataPtr 1 + UInt64.ofNat i).toNat = (b.dataPtr 1).toNat + i :=
    u64_add_ofNat_toNat_noWrap (by
      have hEnd : (b.dataPtr 1).toNat + (b.acct 1).data.size < 2 ^ 64 := rd.span_valid.2
      omega)
  have h144 : PortfolioHeader.size.toNat = 144 := rfl
  have h976 : portfolioLayout.totalSize.toNat = 976 := rfl
  apply win
  all_goals simp only [Fin.val_one, hx]; omega

local macro "write_add_hw" h:ident "(" nd:term ")" d:ident lemma:term " as " eq:ident nowrap:ident frame:ident hwn:ident : tactic =>
  `(tactic| (
    peel $h as r t hw
    obtain ⟨$eq, _, _, $nowrap, $hwn⟩ := ($lemma) _ _ r _ t (StateSlot.span $d) hw
    have $frame := field_frame $d $nd (by decide) $hwn))

private theorem handleDepositCollateral_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      ((b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) post ∧
      PflLegsB b post := by
  unfold handleDepositCollateral at h
  unpack_vault h with (ordinary_parse hB) as b nd
  guard h as len
  check_flags h b nd as sig wd wa
  check_state_full h b nd wd wa as d aFull fd fa
  let a : StateSlot b 1 PortfolioHeader.size :=
    ⟨aFull.acct, aFull.present, by have := aFull.fits; exact Nat.le_trans (by decide) this,
      (portfolioLayout.frame_of_spanValid aFull.span).hdr_spanValid, wa⟩
  pure_step h with requireKeyEq_ok_iff .. as hlink
  check_transfer h b nd sig vaultSlots as auth
  replace h := SvmPeel.bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  guard h as hpos
  read_step h with Dex.get_decimals_ok_iff ..
  peel h as ignored t hXfer
  cases ignored
  obtain ⟨eff, _⟩ := transfer_effect_user b nd (src := 3) (dst := 5) (mint := 4) (auth := 2) (by decide)
    auth.tokenProgram (preCpi_frame b) (by decide) (by decide)
    hPol (by change 449 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hXfer
  write_add_hw h (nd 0) d Dex.read_after_add_vaultBalance as vd ovV fv _hwv
  write_add_hw h (nd 0) d Dex.read_after_add_totalCapital as cd ovC fc _hwc
  write_add_hw h (nd 1) a PortfolioHeader.read_after_add_capital as pd _ovP fp hwp
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have hsz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat := by
    rw [acct_eq aFull.present]; exact fa.1
  have fdc := fv.trans_same fc
  have frame := writes_join fdc fp
  have hfr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr (3 : Fin 7).val) (b.slotPtr (5 : Fin 7).val) x →
      t.mem x = b.sPre.mem x := fun x hx hn => eff.frame x hx hn
  have preD := keep_xfer (svm_codec Dex) b nd eff.srcSize eff.dstSize (k := 0) (by decide) (by decide) hfr
      d.span d.fitsPre
  have preP := keep_xfer (svm_codec PortfolioHeader) b nd eff.srcSize eff.dstSize (k := 1) (by decide)
      (by decide) hfr a.span a.fitsPre
  change Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) at preD
  change PortfolioHeader.read t (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1) at preP
  have postD := keep_after_write (svm_codec Dex) b (nd 0) fp (by decide) d.span d.fitsPre
  have midP := keep_after_write (svm_codec PortfolioHeader) b (nd 1) fdc (by decide) a.span a.fitsPre
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change PortfolioHeader.read _ (b.dataPtr 1) = PortfolioHeader.read t (b.dataPtr 1) at midP
  simp only [Fin.val_zero, Fin.val_one] at vd cd pd ovV ovC
  have frameAll : FrameGen b 3 5 [0, 1] b.sPre post :=
    FrameGen.ofPhases (preCpi_frame b) eff.frame frame (by intro n hn; simpa [or_comm] using hn)
  have hSrcSame := agree_between b frame (nd 3) (by decide) (n := 253) (by have := eff.srcSize; omega)
  have hDstSame := agree_between b frame (nd 5) (by decide) (n := 253) (by have := eff.dstSize; omega)
  have hlink' : (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
    replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg PortfolioHeader.dex (cpi_header b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  have win : PflWinB b b.sPre post := by
    have w1 : PflWinB b b.sPre t := pflB_win_xfer b nd (by decide) (by decide) eff.srcSize eff.dstSize hsz1 hfr
    have w2 := pfl_win_data b (nd 1) hsz1 (by decide) fdc
    exact (w1.trans w2).trans (pflB_win_self b nd hsz1 (by decide) hwp)
  refine ⟨b, auth, of_decide_eq_true hpos, hlink', eff.auth, hPre, ?_, ?_⟩
  · refine finalizeGen (svm_codec PortfolioHeader) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
      hSrcSame hDstSame
    · rw [postD, cd, vd, preD]
    · change PortfolioHeader.read post (b.dataPtr 1) = _
      rw [pd, midP, preP]
    · intro hCon
      rw [postD, cd, vd, preD]
      rw [vd, preD] at ovC
      rw [preD] at ovV
      exact add_totalCapital_conserves (Dex.read b.sPre (b.dataPtr 0)) (byteArrayReadU64 ix 1) ovC ovV hCon
  · exact pflB_legs b (nd 1)
      (core_readback b nd eff.srcSize eff.dstSize frameAll (by decide) (by decide) wa) hsz1 win

/-- Op 6 credits the depositing portfolio, the capital bucket, and the vault. -/
theorem handleDepositCollateral_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (StandardTransfer b 3 5 4 →
        VaultPost (svm_codec PortfolioHeader) b 3 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
          (fun p => {p with capital := p.capital + amount}) post) := by
  obtain ⟨b, auth, pos, link, _, _, facts, _⟩ := handleDepositCollateral_complete hB hPol h
  exact ⟨b, auth, pos, link, fun _ => facts.2⟩

/-- Op 6 (general SPL): collateral deposit into a portfolio, native / delegated / any token states.
    Additionally exports that the committed portfolio's leg bytes are unchanged (`PflLegsB`). -/
theorem handleDepositCollateral_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      ((b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      PostGen (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) post ∧
      PflLegsB b post := by
  obtain ⟨b, auth, pos, link, transferAuth, pre, facts, legs⟩ := handleDepositCollateral_complete hB hPol h
  exact ⟨b, auth, pos, link, transferAuth, pre, facts.1, legs⟩

/-! ## Track C -/

section TrackC

/-- Track C: a trailing-bytes-only change of a portfolio account keeps every leg slot. -/
private theorem wcC_legs_of_bytes {a a' : ChainAcct}
    (h : ∀ k : Nat, PortfolioHeader.size.toNat ≤ k → k < portfolioLayout.totalSize.toNat →
      byteArrayRead a'.data k = byteArrayRead a.data k)
    {j : Nat} (hj : j < 8) :
    portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes a.data j := by
  have hH : portfolioLayout.hdr.size.toNat = PortfolioHeader.size.toNat := rfl
  have hS : portfolioLayout.stride.toNat = 104 := by decide
  have hC : portfolioLayout.count.toNat = 8 := by decide
  have hE : portfolioLayout.elem.size.toNat ≤ portfolioLayout.stride.toNat := portfolioLayout.hElemFit
  have hT := portfolioLayout.totalSize_toNat
  have hP : PortfolioHeader.size.toNat = 144 := by decide
  unfold TypedStructArray.readSlotBytes
  have hf : (fun i : Fin portfolioLayout.elem.size.toNat =>
        byteArrayRead a'.data (portfolioLayout.slotOffNat j + i.val)) =
      (fun i : Fin portfolioLayout.elem.size.toNat =>
        byteArrayRead a.data (portfolioLayout.slotOffNat j + i.val)) := by
    funext i
    have hi := i.isLt
    apply h
    · unfold TypedStructArray.slotOffNat; omega
    · unfold TypedStructArray.slotOffNat; rw [hT, hC, hS]; rw [hS] at hE; omega
  unfold sliceBytes
  rw [hf]

/-- Track C tail of Op 7 (general SPL): capital debit, DEX debit, PDA-signed transfer out of the vault. -/
private theorem wcC_tail (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) (d : StateSlot b 0 Dex.size)
    (a : StateSlot b 1 PortfolioHeader.size)
    (hsz : (b.acct 1).data.size = portfolioLayout.totalSize.toNat)
    (auth : Authorization b vaultSlots)
    {amount : UInt64} {fresh post : SvmState}
    (prep : MemStackOr b.sPre fresh (b.inDirtyDataSlots []))
    (hPolTail : CpiPolicyAgave pid fresh.cpiHandler)
    (hCaller : fresh.callerProgramId = pubkeyToBytes pid)
    (hLo : 449 ≤ fresh.stackSp.toNat) (hHi : fresh.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      let freeCap ← PortfolioHeader.get_capital (b.dataPtr 1)
      let remFree ← checkedSub64 freeCap amount PErr.insufficientFunds
      let totCap ← checkedAdd64 remFree (← PortfolioHeader.get_totalLockedMm (b.dataPtr 1))
      SolanaM.require (totCap >= (← PortfolioHeader.get_totalIm (b.dataPtr 1))) PErr.insufficientMargin
      PortfolioHeader.set_capital (b.dataPtr 1) remFree
      let _ ← Dex.sub_totalCapital (b.dataPtr 0) amount
      let _ ← Dex.sub_vaultBalance (b.dataPtr 0) amount
      let dec ← Dex.get_decimals (b.dataPtr 0)
      let bump ← Dex.get_vaultBump (b.dataPtr 0)
      CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4)
        (b.slotPtr 3) (b.slotPtr 5) amount dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump)
        fresh = .ok () post) :
    let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
    amount ≤ p.capital ∧ p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
    (∃ bump : UInt8, b.key 5 ∉ signers →
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key 5)) ∧
    amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
    VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount
      (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
      (fun p => {p with capital := p.capital - amount}) post ∧
    ∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
      ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a'.data j =
        portfolioLayout.readSlotBytes (b.acct 1).data j := by
  have preP := empty_frame_read (svm_codec PortfolioHeader) prep a.span
  have preD := empty_frame_read (svm_codec Dex) prep d.span
  change PortfolioHeader.read fresh (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1) at preP
  change Dex.read fresh (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) at preD
  read_step h with PortfolioHeader.get_capital_ok_iff ..
  peel h as rem ss hsub
  obtain ⟨hle, hrem, hremNat, hss⟩ := (checkedSub64_ok_iff ..).mp hsub
  subst ss
  read_step h with PortfolioHeader.get_totalLockedMm_ok_iff ..
  peel h as tot st htot
  obtain ⟨_hov, _htEq, htotNat, hst⟩ := (checkedAdd64_ok_iff ..).mp htot
  subst st
  read_step h with PortfolioHeader.get_totalIm_ok_iff ..
  guard h as him
  let hP (x : SvmState) := PortfolioHeader.read x (b.dataPtr 1)
  have hcap : amount ≤ (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital := by
    change (amount).toNat ≤ (hP fresh).capital.toNat at hle
    apply UInt64.le_iff_toNat_le.mpr
    simpa only [hP, preP] using hle
  have hmargin : (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalIm.toNat ≤
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital.toNat - amount.toNat +
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalLockedMm.toNat := by
    have hm := UInt64.le_iff_toNat_le.mp (of_decide_eq_true him)
    change (hP fresh).totalIm.toNat ≤ tot.toNat at hm
    rw [htotNat, hremNat] at hm
    simpa only [hP, preP] using hm
  peel h as ignored sp hset
  cases ignored
  have hpRun := PortfolioHeader.read_after_set_capital _ rem _ sp a.span hset
  have hmeta : sp.cpiHandler = fresh.cpiHandler ∧ sp.stackSp = fresh.stackSp ∧
      sp.callerProgramId = fresh.callerProgramId := by
    rw [(storeU64_ok_iff ..).mp hset]
    exact ⟨rfl, rfl, rfl⟩
  have fp := field_frame a (nd 1) (by decide) hpRun.2
  subtract_field3 h (nd 0) d Dex.read_after_sub_totalCapital as ca leD fd rd
  subtract_field3 h (nd 0) d Dex.read_after_sub_vaultBalance as va leV fv rv
  read_step h with Dex.get_decimals_ok_iff ..
  read_step h with Dex.get_vaultBump_ok_iff ..
  have hXfer := h
  have fdv := fd.trans_same fv
  have mid := writes_join fp fdv
  have fw := writes_join prep mid
  have hsp := rv.2.1.trans (rd.2.1.trans hmeta.2.1)
  have hCpiPres := (congrArg (CpiPolicyAgave pid) (rv.1.trans (rd.1.trans hmeta.1))).mpr hPolTail
  have hCallerS := rv.2.2.trans (rd.2.2.trans (hmeta.2.2.trans hCaller))
  obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide)
    auth.tokenProgram fw (by decide) (by decide) hCpiPres hCallerS
    (by rw [hsp]; exact hLo) (by rw [hsp]; exact hHi) hXfer
  have postD := keep_xfer (svm_codec Dex) b nd eff.srcSize eff.dstSize (k := 0) (by decide) (by decide)
    eff.frame d.span d.fitsPre
  have postP := keep_xfer (svm_codec PortfolioHeader) b nd eff.srcSize eff.dstSize (k := 1) (by decide)
    (by decide) eff.frame a.span a.fitsPre
  have midD := keep_after_write (svm_codec Dex) b (nd 0) fp (by decide) d.span d.fitsPre
  have midP := keep_after_write (svm_codec PortfolioHeader) b (nd 1) fdv (by decide) a.span a.fitsPre
  change Dex.read _ (b.dataPtr 0) = Dex.read fresh (b.dataPtr 0) at midD
  change PortfolioHeader.read _ (b.dataPtr 1) = PortfolioHeader.read _ (b.dataPtr 1) at midP
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change PortfolioHeader.read post (b.dataPtr 1) = PortfolioHeader.read _ (b.dataPtr 1) at postP
  have hpPost := hpRun.1
  simp only [Fin.val_zero, Fin.val_one] at ca va leD leV hpPost
  have frameAll : FrameGen b 5 3 [0, 1] b.sPre post :=
    FrameGen.ofPhases (ys := []) fw eff.frame (fun _ _ => rfl)
      (by intro n hn; simpa [or_comm] using hn)
  have hpda' : ∃ bump : UInt8, b.key 5 ∉ signers →
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key 5) := by
    by_cases hn : b.key 5 ∈ signers
    · exact ⟨0, fun h => absurd hn h⟩
    · have := hpda hn
      rw [show readPubkey _ (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 from
        (b.slot_hdr_info_of_unchanged (nd 0) (b.hdr_unchanged_of_inDirtyDataSlots fw (nd 0))).1] at this
      exact ⟨_, fun _ => this⟩
  have dp0 := codec_pre (svm_codec Dex) b (nd 0) d.present d.span d.fits
  have hleV' : amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat := by
    have h1 := leV
    rw [ca, midD, preD] at h1
    rw [acct_eq d.present, show Dex.readBytes d.acct.data = Dex.read b.sPre (b.dataPtr 0) from dp0]
    exact h1
  refine ⟨hcap, hmargin, hpda', hleV', ?_, ?_⟩
  · refine finalizeGen (svm_codec PortfolioHeader) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · rw [postD, va, ca, midD, preD]
    · change PortfolioHeader.read post (b.dataPtr 1) = _
      rw [postP, midP, hpPost]
      change rem = (PortfolioHeader.read fresh (b.dataPtr 1)).capital - amount at hrem
      rw [hrem, preP]
    · intro hCon
      rw [postD, va, ca, midD, preD]
      rw [ca, midD, preD] at leV
      rw [midD, preD] at leD
      exact sub_totalCapital_conserves (Dex.read b.sPre (b.dataPtr 0)) amount leD leV hCon
  · have rd := core_readback b nd eff.srcSize eff.dstSize frameAll
      (i := 1) (by decide) (by decide) a.writable
    have w1 := pfl_win_data b (nd 1) hsz (by decide) prep
    have w2 := pflB_win_self b nd hsz (by decide) hpRun.2
    have w3 := pfl_win_data b (nd 1) hsz (by decide) fdv
    have w4 := pflB_win_xfer b nd (by decide) (by decide) eff.srcSize eff.dstSize hsz eff.frame
    have bytes := pflB_legs b (nd 1) rd hsz (((w1.trans w2).trans w3).trans w4)
    exact ⟨_, rd.lookup, fun _ hj => wcC_legs_of_bytes (bytes _ rd.lookup) hj⟩

private theorem handleWithdrawCollateral_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ 0 < amount ∧ amount ≤ p.capital ∧
      (∃ bump : UInt8, b.key 5 ∉ signers →
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
          pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
        (fun p => {p with capital := p.capital - amount}) post ∧
      (∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a'.data j =
          portfolioLayout.readSlotBytes (b.acct 1).data j) ∧
      p.dex = b.key 0 ∧ p.owner = b.key 2 ∧
      p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 := by
  unfold handleWithdrawCollateral at h
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨a0, a1, a2, a3, a4, a5, a6, tr, cnt, ixS, ip⟩, sp, hp, h⟩
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := serializeTxWithCpi c metas signers ix pid hCpi) (progId := pid) hB rfl hp
  dsimp only at h
  guard h as len
  check_flags h b nd as sig wd wa
  check_state_full h b nd wd wa as d aFull fd fa
  let a : StateSlot b 1 PortfolioHeader.size :=
    ⟨aFull.acct, aFull.present, Nat.le_trans (by decide) aFull.fits,
      (portfolioLayout.frame_of_spanValid aFull.span).hdr_spanValid, wa⟩
  pure_step h with requireKeyEq_ok_iff .. as hLink
  pure_step h with requireKeyEq_ok_iff .. as hOwner
  check_transfer h b nd sig vaultSlots as auth
  replace h := SvmPeel.bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  guard h as hpos
  peel h as cur clk hClk
  have ⟨hSlot, hClkSp, hClkCpi, _, _⟩ := getClockSlot_full rfl
    ((kernel_getClock_iff ..).mp hClk)
  subst cur
  peel h as fc sa hAlloc
  obtain ⟨hfc, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  have hfcp : fc = contextPtr := by rw [hfc, hClkSp]; rfl
  clear hfc
  subst fc
  let count := UInt64.ofNat (b.specs.length - 7)
  let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
  unfold FreshCtx.set_progId FreshCtx.set_mktArr FreshCtx.set_nArr
    FreshCtx.set_trailStart FreshCtx.set_trailCnt at h
  iterate 5 replace h := SvmPeel.bind_storeU64_ok h
  peel h as ignored fresh hFresh
  cases ignored
  have ⟨ff, hfresh⟩ := all_fresh (f := b.dataPtr 1) (ctx := contextPtr) (i := 0)
    (cur := c.slot) (s := contextState clk b.progIdPtr start count)
    (show SpanValid (b.dataPtr 1) portfolioLayout.totalSize from aFull.span)
    (contextWords clk b.progIdPtr start count) (by decide) (by decide)
    (by change 192 ≤ contextPtr.toNat; decide)
    (by change contextPtr.toNat ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hFresh
  have setupFrame := clock_context_frame rfl hClk b.progIdPtr start count
  have prep : MemStackOr b.sPre fresh (b.inDirtyDataSlots []) :=
    fun x hx => ((setupFrame.trans ff).above x (Nat.le_of_not_gt fun hs => hx (Or.inl hs))).trans
      (congrFun (b.sPreCpi_mem _) x)
  have hLo := ff.stack.1
  have hHi := ff.stack.2
  change contextPtr.toNat - 192 ≤ fresh.stackSp.toNat at hLo
  change fresh.stackSp.toNat ≤ contextPtr.toNat at hHi
  have hBound : 449 ≤ contextPtr.toNat - 192 := by decide
  have hTop : contextPtr.toNat ≤ STACK_MEM_HI.toNat := by decide
  have hCaller0 : (b.sPreCpi hCpi).callerProgramId = pubkeyToBytes pid :=
    (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
  have hCallerF : fresh.callerProgramId = pubkeyToBytes pid :=
    ff.caller.trans (setupFrame.caller.trans hCaller0)
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  obtain ⟨hcap, hmargin, hpda, hleV, hpost, hlegs⟩ := wcC_tail b nd d a hPre.stSize auth
    (amount := byteArrayReadU64 ix 1) prep
    (by rw [ff.cpi.trans hClkCpi]; exact hPol) hCallerF (by omega) (by omega) h
  refine ⟨b, auth, of_decide_eq_true hpos, hcap, hpda, hleV,
    hPre, hpost, hlegs, ?_, ?_, hmargin, ?_⟩
  · replace hLink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hLink.trans (congrArg PortfolioHeader.dex (cpi_header b _)))
    rw [← hLink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  · replace hOwner : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) =
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).owner :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hOwner.trans (congrArg PortfolioHeader.owner (cpi_header b _)))
    rw [← hOwner]
    exact b.lift_read_keyPtr (i := 2) (nd 2)
  · intro j hj hjl
    dsimp only
    intro ha hs
    have eqLeg := leg_kept aFull.span (UInt64.lt_iff_toNat_lt.mp hjl) (Nat.le_refl _) setupFrame
    replace eqLeg : Leg.read (contextState clk b.progIdPtr start count) (legPtrAt (b.dataPtr 1) j) =
      Leg.read b.sPre (legPtrAt (b.dataPtr 1) j) := eqLeg.trans (cpi_leg b _)
    obtain ⟨hr, hb, hl, checked, he, hm, ht⟩ := hfresh j hj hjl
      (by rw [eqLeg]; exact ha) (by rw [eqLeg]; exact hs)
    rw [eqLeg] at hr hb hl he
    exact ⟨hr, hb, hl, checked, he, fun x hx =>
      (hm x hx).trans ((setupFrame.above x (Nat.le_trans (show STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat by decide) hx)).trans
        (congrFun (b.sPreCpi_mem _) x)), ht⟩

/-- Op 7 checks all open legs with the entire parsed trailing account list before debiting capital. -/
theorem handleWithdrawCollateral_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ p.dex = b.key 0 ∧ p.owner = b.key 2 ∧
      0 < amount ∧ amount ≤ p.capital ∧
      p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 ∧
      (StandardTransfer b 5 3 4 →
        VaultPost (svm_codec PortfolioHeader) b 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
          (fun p => {p with capital := p.capital - amount}) post) := by
  obtain ⟨b, auth, pos, funded, _, _, _, facts, _, link, owner, margin, fresh⟩ := handleWithdrawCollateral_complete hB hPol h
  exact ⟨b, auth, link, owner, pos, funded, margin, fresh, fun _ => facts.2⟩

/-- Op 7 (general SPL): signed collateral withdrawal, native / delegated / any token states.
    Exports the pre/post records, the PDA-derivation fact, and that the portfolio legs are untouched. -/
theorem handleWithdrawCollateral_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      Authorization b vaultSlots ∧ 0 < amount ∧ amount ≤ p.capital ∧
      (∃ bump : UInt8, b.key 5 ∉ signers →
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
          pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      PostGen (svm_codec PortfolioHeader) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
        (fun p => {p with capital := p.capital - amount}) post ∧
      ∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a'.data j =
          portfolioLayout.readSlotBytes (b.acct 1).data j := by
  obtain ⟨b, auth, pos, funded, pda, vaultFunds, pre, facts, legs, _, _, _, _⟩ := handleWithdrawCollateral_complete hB hPol h
  exact ⟨b, auth, pos, funded, pda, vaultFunds, pre, facts.1, legs⟩

end TrackC

end Percolator.Verify.TypedVaultSpecs
