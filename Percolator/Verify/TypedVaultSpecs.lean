import Percolator.Verify.TypedKernelSpecs
import Percolator.Layout
import LeanSVM.Verify
import Percolator.Core.VaultOps
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.TypedProgram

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

private theorem ownedMagic {b : Slots c metas signers ix pid} {i : Fin 7}
    {sz : UInt64} {magic : UInt32} {err : UInt64} {s : SvmState}
    (nd : b.nonDup i = true) (hsz : 4 ≤ sz.toNat)
    (h : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err (b.sPreCpi hCpi) = .ok () s) :
    s = b.sPreCpi hCpi ∧ ∃ a, c.accts (b.key i) = some a ∧ a.data.size = sz.toNat ∧
      SpanValid (b.dataPtr i.val) sz := by
  rcases (verify_checkOwnedMagic_ok_iff ..).mp h with ⟨hO, hE, hM, rfl⟩
  rw [b.sPreCpi_readPubkey, b.sPreCpi_readPubkey] at hO
  rw [b.sPreCpi_readU64] at hE
  rw [b.sPreCpi_readU32] at hM
  have hpre : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err b.sPre = .ok () b.sPre :=
    (verify_checkOwnedMagic_ok_iff ..).mpr ⟨hO, hE, hM, rfl⟩
  obtain ⟨_, a, ha, _, hs, _, hv⟩ := b.lift_checkOwnedMagic nd hsz hpre
  exact ⟨rfl, a, ha, hs, hv⟩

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

private theorem exists_token {b : Slots c metas signers ix pid} {i : Fin 7}
    (h : (b.acct i).isInitSplTokenV1) : c.accts (b.key i) = some (b.acct i) := by
  cases he : c.accts (b.key i) with
  | some a => rw [acct_eq he]
  | none =>
    have ho : (b.acct i).data.size = 0 := by
      unfold TxSlotBundle.acct Chain.acctOrEmpty
      rw [he]
      rfl
    have := h.2.1
    omega

local macro "peel" h:ident " as " v:ident st:ident step:ident : tactic =>
  `(tactic| (replace $h := (bind_ok_iff ..).mp $h; rcases $h:term with ⟨$v, $st, $step, $h⟩))

local macro "guard" h:ident " as " fact:ident : tactic =>
  `(tactic| (replace $h := bind_require_ok $h; rcases $h:term with ⟨$fact, $h⟩))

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

private theorem agree_slot (b : Slots c metas signers ix pid) {s : SvmState}
    {dirty : List Nat} (hf : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    {i : Fin 7} (nd : b.nonDup i = true) (hc : i.val ∉ dirty)
    {n : Nat} (hn : n ≤ 88 + (b.acct i).data.size) :
    ∀ x, inSpanNat (b.slotPtr i.val) n x → s.mem x = b.sPre.mem x := by
  have hi := b.slot_info nd
  have hlen : (UInt64.ofNat (88 + (b.acct i).data.size)).toNat = 88 + (b.acct i).data.size :=
    by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  intro x hx
  exact ((b.slot_unchanged_of_memStackOr
    (hf.weaken fun _ h => b.inDirtyDataSlots_sub_inDirtySlots h) nd hc).1 x
    (by unfold inSpanNat at hx; unfold inSpan; rw [hlen]; omega)).symm

private theorem span_add (b n : UInt64) (h : b.toNat + n.toNat < 2 ^ 64) :
    (b + n).toNat = b.toNat + n.toNat := u64_add_toNat_noWrap h

private theorem frame_token (b : Slots c metas signers ix pid) {i : Fin 7}
    (nd : b.nonDup i = true) (hsz : 72 ≤ (b.acct i).data.size) {dirty : List Nat}
    (hi : i.val ∈ dirty) {x : UInt64} (hx : inSpan (b.dataPtr i.val + 64) 8 x) :
    b.inDirtyDataSlots dirty x := by
  have hb := (b.slot_spanValid nd).1
  have hi' := b.slot_info nd
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hptr := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  change (b.dataPtr i.val).toNat = _ at hptr
  unfold inSpan at hx
  rw [span_add _ _ (by rw [hptr, h64]; omega), h64, h8] at hx
  exact ⟨i, hi, nd, by unfold inSpanNat; omega⟩

/-- Exact token movements and their write footprint in the serialized transaction. -/
private structure TokenEffect (b : Slots c metas signers ix pid)
    (src dst : Fin 7) (amount : UInt64) (s t : SvmState) : Prop where
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtyDataSlots [src.val, dst.val] x →
    t.mem x = s.mem x
  debit : splBalance t (b.slotPtr src.val) = (b.acct src).splAmount - amount
  credit : splBalance t (b.slotPtr dst.val) = (b.acct dst).splAmount + amount
  funded : amount.toNat ≤ (b.acct src).splAmount.toNat
  noOverflow : (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64
  sourceWritable : metaIsWritable metas (b.key src) = true
  destinationWritable : metaIsWritable metas (b.key dst) = true

private theorem transfer_effect (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7}
    (hne : src ≠ dst) (htok : b.key 6 = splTokenProgId)
    (model : StandardTransfer b src dst mint)
    {s t : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hsrc : src.val ∉ dirty) (hdst : dst.val ∉ dirty)
    (hPol : CpiPolicyAgave pid s.cpiHandler)
    (hlo : 449 ≤ s.stackSp.toNat) (hhi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {dec : UInt8}
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val)
             (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s = .ok () t ∨
      CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val)
             (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val)
             amount dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0))
               (Dex.read s (b.dataPtr 0)).vaultBump s = .ok () t) :
    TokenEffect b src dst amount s t := by
  have info := fun i => b.slot_info (nd i)
  have is := info src
  have id := info dst
  have it := info 6
  have im := info mint
  have ia := info auth
  have ik := b.keyPtr_spanValid (nd 0)
  have h0 := (info 0).1
  have hk := keyPtr_toNat_of_lt (a := b.slotPtr (0 : Fin 7).val) (by have := (info 0).2.1; omega)
  have szS := model.source.2.1
  have szD := model.destination.2.1
  have szM := model.mintSize
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hs := agree_slot b pre (nd src) hsrc (n := 253) (by omega)
  have hd := agree_slot b pre (nd dst) hdst (n := 253) (by omega)
  have slotHdr := fun i => b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  have ht := (slotHdr 6).1.trans htok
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
  have spanS := dataPtr_toNat_of_lt (a := b.slotPtr src.val) (by omega)
  have spanD := dataPtr_toNat_of_lt (a := b.slotPtr dst.val) (by omega)
  have read32 (off : UInt64) (hof : off.toNat + 4 ≤ 165) :
      s.readU32 (b.dataPtr src.val + off) = byteArrayReadU32 (b.acct src).data off.toNat := by
    have hp : (b.dataPtr src.val + off).toNat = (b.slotPtr src.val).toNat + 88 + off.toNat := by
      exact (span_add _ _ (by change (AccountView.dataPtr _).toNat + _ < _; omega)).trans
        (by change (AccountView.dataPtr _).toNat + _ = _; rw [spanS])
    rw [readU32_eq_of_memEqRange (s2 := b.sPre) (by omega)
      (fun x hx => hs x (by unfold inSpanNat; unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; omega))]
    have hr := serializeTx_slot_readU32 c metas signers ix pid b.hB
      (Nat.lt_of_lt_of_le src.isLt b.hLen) (b.hNonDup src (nd src)) off.toNat
      (show off.toNat + 4 ≤ (b.acct src).data.size by omega)
    rw [UInt64.ofNat_toNat] at hr
    exact hr
  have hdel : s.readU32 (b.dataPtr src.val + 72) = 0 := (read32 72 (by decide)).trans model.noDelegate
  have hnat : s.readU32 (b.dataPtr src.val + 109) = 0 := (read32 109 (by decide)).trans model.nonNative
  have extract :
      amount.toNat ≤ (splBalance s (b.slotPtr src.val)).toNat ∧
      (splBalance s (b.slotPtr dst.val)).toNat + amount.toNat < 2 ^ 64 ∧
      splBalance t (b.slotPtr src.val) = splBalance s (b.slotPtr src.val) - amount ∧
      splBalance t (b.slotPtr dst.val) = splBalance s (b.slotPtr dst.val) + amount ∧
      s.mem (b.slotPtr src.val + ABI.accIsWritableOffset) ≠ 0 ∧
      s.mem (b.slotPtr dst.val + ABI.accIsWritableOffset) ≠ 0 ∧
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ SplTransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x → t.mem x = s.mem x := by
    rcases run with h | h
    · obtain ⟨_, _, _, hle, hov, hdebit, hcredit, _, _, _, _, _, _, _, _, _, _, _, _, _, hsw, hdw, _, hfr⟩ :=
        tokenTransferChecked_ok hPol rfl (by omega) hhi it.1 (by have := it.2.1; omega) ht
          is.1 (by have := is.2.1; omega) id.1 (by have := id.2.1; omega)
          im.1 (by have := im.2.1; omega) ia.1 (by have := ia.2.1; omega) hkeys hdis hdel hnat h
      exact ⟨hle, hov, hdebit, hcredit, hsw, hdw, hfr⟩
    · obtain ⟨_, _, _, hle, hov, hdebit, hcredit, _, _, _, _, _, _, _, _, _, _, _, _, _, hsw, hdw, _, hfr⟩ :=
        tokenTransferCheckedSigned_ok hPol rfl hlo hhi it.1 (by have := it.2.1; omega) ht
          is.1 (by have := is.2.1; omega) id.1 (by have := id.2.1; omega)
          im.1 (by have := im.2.1; omega) ia.1 (by have := ia.2.1; omega)
          (by rw [hk]; omega) ik.2 hkeys hdis hdel hnat h
      exact ⟨hle, hov, hdebit, hcredit, hsw, hdw, hfr⟩
  obtain ⟨hle, hov, hdebit, hcredit, hsw, hdw, hfr⟩ := extract
  have balance (i : Fin 7) (sz : (b.acct i).data.size = 165)
      (ha : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → s.mem x = b.sPre.mem x) :
      splBalance s (b.slotPtr i.val) = (b.acct i).splAmount := by
    have hI := info i
    have hp := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hp' : (AccountView.dataPtr (b.slotPtr i.val) + 64).toNat = (b.slotPtr i.val).toNat + 152 := by
      rw [span_add _ _ (by omega), hp, h64]
    unfold splBalance
    change s.readU64 (AccountView.dataPtr (b.slotPtr i.val) + 64) = _
    rw [readU64_eq_of_memEqRange (s2 := b.sPre) (by omega)
      (fun x hx => ha x (by unfold inSpan at hx; unfold inSpanNat; omega))]
    exact serializeTx_slot_readU64 c metas signers ix pid b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen)
      (b.hNonDup i (nd i)) 64 (show 64 + 8 ≤ (b.acct i).data.size by omega)
  rw [balance src szS hs] at hle hdebit
  rw [balance dst szD hd] at hov hcredit
  have writable (i : Fin 7) (ha : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → s.mem x = b.sPre.mem x)
      (hw : s.mem (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      metaIsWritable metas (b.key i) = true := by
    have hI := info i
    have hoff : ABI.accIsWritableOffset.toNat = 2 := rfl
    rw [ha _ (by unfold inSpanNat; rw [span_add _ _ (by omega), hoff]; omega)] at hw
    exact hI.2.2.2.2.2.2.2.2.1.mp hw
  refine ⟨?_, hdebit, hcredit, hle, hov, writable src hs hsw, writable dst hd hdw⟩
  intro x hlo hx
  apply hfr x hlo
  rintro (h | h)
  · exact hx (frame_token b (nd src) (by omega) (by simp) h)
  · exact hx (frame_token b (nd dst) (by omega) (by simp) h)

/-- Serialized memory is the same whether or not the CPI handler is installed. -/
private theorem TokenEffect.toPre {b : Slots c metas signers ix pid} {src dst : Fin 7}
    {amount : UInt64} {t : SvmState} (e : TokenEffect b src dst amount (b.sPreCpi hCpi) t) :
    TokenEffect b src dst amount b.sPre t :=
  ⟨fun x hx hn => (e.frame x hx hn).trans (congrFun (b.sPreCpi_mem hCpi) x), e.debit, e.credit,
    e.funded, e.noOverflow, e.sourceWritable, e.destinationWritable⟩

private abbrev AccountFrame (b : Slots c metas signers ix pid) (dirty : List Nat) (s t : SvmState) :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtyDataSlots dirty x → t.mem x = s.mem x

private theorem AccountFrame.ofWrites {b : Slots c metas signers ix pid} {dirty : List Nat}
    {s t : SvmState} (h : MemStackOr s t (b.inDirtyDataSlots dirty)) : AccountFrame b dirty s t :=
  fun x hx hn => h x (fun he => he.elim (fun hs => by
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega) hn)

private theorem AccountFrame.thenWrites {b : Slots c metas signers ix pid} {xs ys : List Nat}
    {s t u : SvmState} (h : AccountFrame b xs s t) (g : AccountFrame b ys t u) :
    AccountFrame b (xs ++ ys) s u :=
  fun x hx hn => (g x hx (fun ⟨i, hi, he, hs⟩ => hn ⟨i, List.mem_append_right _ hi, he, hs⟩)).trans
    (h x hx (fun ⟨i, hi, he, hs⟩ => hn ⟨i, List.mem_append_left _ hi, he, hs⟩))

private theorem permute_frame {b : Slots c metas signers ix pid} {s t : SvmState}
    {xs ys : List Nat} (frame : AccountFrame b xs s t)
    (sub : ∀ n ∈ xs, n ∈ ys) : AccountFrame b ys s t :=
  fun x hx hn => frame x hx (fun ⟨i, hi, hd, hw⟩ => hn ⟨i, sub _ hi, hd, hw⟩)

private theorem commit_existing (b : Slots c metas signers ix pid) {dirty : List Nat} {t : SvmState}
    (frame : AccountFrame b dirty b.sPre t) (k : Pubkey) (a : ChainAcct)
    (clean : ∀ i : Fin 7, i.val ∈ dirty → b.key i ≠ k) (ha : c.accts k = some a) :
    (commitTx c metas signers t).accts k = some a := by
  apply commitTx_acct_unchanged_of_mem_agree c metas signers ix pid t k a b.hB ha
  intro j hj hkey hn _ x hx
  let p := accPtr ACC_MEM_LO b.specs j
  have inf := serializeTx_slot_info c metas signers ix pid b.hB hj hn
  have he : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkey, ha]
  have h40 : (p + 40).toNat = p.toNat + 40 := by
    apply span_add
    have hh := inf.2.1
    change p.toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hh
    have : (40 : UInt64).toNat = 40 := rfl
    omega
  change inSpanNat (p + 40) _ x at hx
  unfold inSpanNat at hx
  rw [h40] at hx
  apply frame x (by have hh : ACC_MEM_LO.toNat ≤ p.toNat := inf.1; omega)
  intro hd
  obtain ⟨i, hi, nd, hIn⟩ := b.inDirtyDataSlots_sub_inDirtySlots hd
  have hne : i.val ≠ j := fun e => clean i hi (by unfold TxSlotBundle.key TxSlotBundle.accMeta; simpa only [e] using hkey)
  exact inSlotFull_disjoint_of_ne c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hne (b.hNonDup i nd) hn
    (by change inSlotFull p _ x; unfold inSlotFull inSpanNat; rw [he]; omega) hIn

/-- Apply a frame on serialized account memory to any typed read or commit header read. -/
private def restrictMemory (s t : SvmState) : SvmState :=
  { t with mem := fun x => if ACC_MEM_LO.toNat ≤ x.toNat then t.mem x else s.mem x }

private theorem restrict_frame {b : Slots c metas signers ix pid} {dirty : List Nat} {s t : SvmState}
    (frame : AccountFrame b dirty s t) : MemStackOr s (restrictMemory s t) (b.inDirtyDataSlots dirty) := by
  intro x hx
  simp only [restrictMemory]
  split
  · exact frame x ‹_› (fun h => hx (Or.inr h))
  · rfl

private theorem keep_account_read {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) {i : Fin 7} (nd : b.nonDup i = true)
    {s t : SvmState} {dirty : List Nat} (hf : AccountFrame b dirty s t)
    (hc : i.val ∉ dirty) (hv : SpanValid (b.dataPtr i.val) codec.size)
    (hs : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) := by
  rw [← keep_read codec b nd ((restrict_frame hf).weaken
    fun _ h => b.inDirtyDataSlots_sub_inDirtySlots h) hc hv hs]
  apply codec.read_local hv
  intro x hx
  have hi := b.slot_info nd
  have hp := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  change (b.dataPtr i.val).toNat = _ at hp
  unfold inSpan at hx
  simp only [restrictMemory, ite_eq_left (show ACC_MEM_LO.toNat ≤ x.toNat by omega)]

private theorem commit_read (b : Slots c metas signers ix pid) {dirty : List Nat} {t : SvmState}
    (frame : AccountFrame b dirty b.sPre t) {i : Fin 7} (nd : b.nonDup i = true)
    {a : ChainAcct} (ha : c.accts (b.key i) = some a)
    (hw : metaIsWritable metas (b.key i) = true) :
    ∃ a', (commitTx c metas signers t).accts (b.key i) = some a' ∧
      (∀ j, j < a.data.size → byteArrayRead a'.data j = t.mem (b.dataPtr i.val + UInt64.ofNat j)) ∧
      (∀ j, j + 8 ≤ a.data.size → byteArrayReadU64 a'.data j = t.readU64 (b.dataPtr i.val + UInt64.ofNat j)) := by
  have hh := b.hdr_unchanged_of_inDirtyDataSlots (restrict_frame frame) nd
  have hi := b.slot_info nd
  have agree (off : Ptr) (n : Nat) (hf : off.toNat + n ≤ 88) :
      ∀ x, inSpanNat (b.slotPtr i.val + off) n x → t.mem x = b.sPre.mem x := by
    intro x hx
    unfold inSpanNat at hx
    rw [span_add _ _ (by omega)] at hx
    have hg := (hh x (by unfold inSpan; have : (88 : UInt64).toNat = 88 := rfl; omega)).symm
    simpa only [restrictMemory, ite_eq_left (show ACC_MEM_LO.toNat ≤ x.toNat by omega)] using hg
  obtain ⟨a', hc, _, _, _, hbytes, _, _, hu64, _⟩ :=
    b.commitTx_dirty_readback t nd ha hw (agree 40 32 (by decide)) (agree 80 8 (by decide))
  exact ⟨a', hc, hbytes, hu64⟩

private theorem typed_commit {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) {dirty : List Nat} {t : SvmState}
    (frame : AccountFrame b dirty b.sPre t) {i : Fin 7} (nd : b.nonDup i = true)
    {a : ChainAcct} (ha : c.accts (b.key i) = some a)
    (hw : metaIsWritable metas (b.key i) = true)
    (hv : SpanValid (b.dataPtr i.val) codec.size) (hs : codec.size.toNat ≤ a.data.size) :
    ∃ a', (commitTx c metas signers t).accts (b.key i) = some a' ∧
      codec.readBytes a'.data = codec.read t (b.dataPtr i.val) := by
  obtain ⟨a', hc, hbytes, _⟩ := commit_read b frame nd ha hw
  exact ⟨a', hc, codec.readBytes_eq hv (fun j hj => hbytes j (by omega))⟩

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

private theorem finalize {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {src dst mint : Fin 7} (model : StandardTransfer b src dst mint)
    {amount : UInt64} {du : Dex → Dex} {au : α → α} {post : SvmState}
    (frame : AccountFrame b [0, 1, src.val, dst.val] b.sPre post)
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (hc : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0)))
    {s t : SvmState} (token : TokenEffect b src dst amount s t)
    (hsrc : splBalance post (b.slotPtr src.val) = splBalance t (b.slotPtr src.val))
    (hdst : splBalance post (b.slotPtr dst.val) = splBalance t (b.slotPtr dst.val)) :
    VaultPost codec b src dst amount du au post := by
  have dp := codec_pre (svm_codec Dex) b (nd 0) d.present d.span d.fits
  have ap := codec_pre codec b (nd 1) a.present a.span a.fits
  obtain ⟨d', hdc, hdr⟩ := typed_commit (svm_codec Dex) b frame (nd 0) d.present d.writable d.span d.fits
  obtain ⟨a', hac, har⟩ := typed_commit codec b frame (nd 1) a.present a.writable a.span a.fits
  obtain ⟨src', hsc, _, hs⟩ := commit_read b frame (nd src) (exists_token model.source) token.sourceWritable
  obtain ⟨dst', htc, _, ht⟩ := commit_read b frame (nd dst) (exists_token model.destination) token.destinationWritable
  refine ⟨hd, ha, hc, ⟨d', hdc, ?_⟩, ?_, ⟨a', hac, ?_⟩,
    ⟨src', hsc, token.funded, ?_⟩, ⟨dst', htc, token.noOverflow, ?_⟩, ?_⟩
  · rw [acct_eq d.present]; exact hdr.trans (hd.trans (congrArg du dp.symm))
  · intro hOld
    have hp : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) := by
      rw [acct_eq d.present]
      exact dp
    change Dex.readBytes d'.data = Dex.read post (b.dataPtr 0) at hdr
    refine ⟨d', hdc, ?_⟩
    rw [hdr]
    exact hc (hp ▸ hOld)
  · rw [acct_eq a.present]; exact har.trans (ha.trans (congrArg au ap.symm))
  · exact (hs 64 (by rw [model.source.2.1]; decide)).trans (hsrc.trans token.debit)
  · exact (ht 64 (by rw [model.destination.2.1]; decide)).trans (hdst.trans token.credit)
  · intro k old h0 h1 hs hd hk
    apply commit_existing b frame k old _ hk
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h | h
    · exact (show i = 0 from Fin.ext h) ▸ h0.symm
    · exact (show i = 1 from Fin.ext h) ▸ h1.symm
    · exact (Fin.ext h : i = src) ▸ hs.symm
    · exact (Fin.ext h : i = dst) ▸ hd.symm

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

private theorem keep_balance_after_writes (b : Slots c metas signers ix pid) {i : Fin 7}
    (nd : b.nonDup i = true) {dirty : List Nat} {s t : SvmState}
    (hg : MemStackOr s t (b.inDirtyDataSlots dirty)) (hc : i.val ∉ dirty)
    (sz : (b.acct i).data.size = 165) :
    splBalance t (b.slotPtr i.val) = splBalance s (b.slotPtr i.val) := by
  -- The slot-only equality comes from the write frame between the two actual snapshots.
  have hs := (b.slot_unchanged_of_memStackOr
    (hg.weaken fun _ h => b.inDirtyDataSlots_sub_inDirtySlots h) nd hc).2
  have hv := (b.slot_spanValid nd).1
  rw [sz] at hv hs
  exact (hs.readU64 hv (off := 64) (by decide)).symm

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

local macro "check_state" h:ident b:ident nd:ident wd:ident wa:ident " as " d:ident a:ident : tactic =>
  `(tactic| (
    peel $h as ignored _st hdMagic
    cases ignored
    obtain ⟨hdState, da, hda, hds, hdv⟩ := ownedMagic ($nd 0) (by decide) hdMagic
    subst _st
    let $d : StateSlot $b 0 Dex.size := ⟨da, hda, (Nat.le_of_eq hds.symm), hdv, $wd⟩
    peel $h as ignored _st haMagic
    cases ignored
    obtain ⟨haState, aa, haa, haz, hav⟩ := ownedMagic ($nd 1) (by decide) haMagic
    subst _st
    let $a : StateSlot $b 1 _ := ⟨aa, haa, (Nat.le_of_eq haz.symm), hav, $wa⟩))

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
  unfold handleDepositCollateral at h
  unpack_vault h with (ordinary_parse hB) as b nd
  guard h as len
  check_flags h b nd as sig wd wa
  check_state h b nd wd wa as d aFull
  let a : StateSlot b 1 PortfolioHeader.size :=
    ⟨aFull.acct, aFull.present, by have := aFull.fits; exact Nat.le_trans (by decide) this,
      (portfolioLayout.frame_of_spanValid aFull.span).hdr_spanValid, wa⟩
  pure_step h with requireKeyEq_ok_iff .. as hlink
  check_transfer h b nd sig vaultSlots as auth
  replace h := bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  guard h as hpos
  read_step h with Dex.get_decimals_ok_iff ..
  peel h as ignored t hCpi
  cases ignored
  refine ⟨b, auth, ?_, ?_, ?_⟩
  · exact of_decide_eq_true hpos
  · replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg PortfolioHeader.dex (cpi_header b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  intro model
  have token := TokenEffect.toPre <| transfer_effect b nd (src := 3) (dst := 5) (mint := 4) (auth := 2) (by decide)
    auth.tokenProgram model (preCpi_frame b) (by decide) (by decide)
    hPol (by change 449 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) (Or.inl hCpi)
  write_add h (nd 0) d Dex.read_after_add_vaultBalance as vd ovV fv
  write_add h (nd 0) d Dex.read_after_add_totalCapital as cd ovC fc
  write_add h (nd 1) a PortfolioHeader.read_after_add_capital as pd _ovP fp
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have fd := fv.trans_same fc
  have frame := (writes_join fd fp)
  have preD := keep_account_read (svm_codec Dex) b (nd 0) token.frame (by decide) d.span d.fitsPre
  have preP := keep_account_read (svm_codec PortfolioHeader) b (nd 1) token.frame (by decide) a.span a.fitsPre
  have postD := keep_after_write (svm_codec Dex) b (nd 0) fp (by decide) d.span d.fitsPre
  have midP := keep_after_write (svm_codec PortfolioHeader) b (nd 1) fd (by decide) a.span a.fitsPre
  change Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) at preD
  change PortfolioHeader.read t (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1) at preP
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change PortfolioHeader.read _ (b.dataPtr 1) = PortfolioHeader.read t (b.dataPtr 1) at midP
  have hframe : AccountFrame b [0, 1, 3, 5] b.sPre post := by
    have f := AccountFrame.thenWrites token.frame (AccountFrame.ofWrites frame)
    exact permute_frame f (fun _ h => List.mem_append.mpr ((List.mem_append.mp h).symm))
  simp only [Fin.val_zero, Fin.val_one] at vd cd pd ovV ovC
  apply finalize (svm_codec PortfolioHeader) b nd d a model hframe _ _ _ token
    (keep_balance_after_writes b (nd 3) frame (by decide) model.source.2.1)
    (keep_balance_after_writes b (nd 5) frame (by decide) model.destination.2.1)
  · rw [postD, cd, vd, preD]
  · change PortfolioHeader.read post (b.dataPtr 1) = _
    rw [pd, midP, preP]
  · intro hCon
    rw [postD, cd, vd, preD]
    rw [vd, preD] at ovC
    rw [preD] at ovV
    exact add_totalCapital_conserves (Dex.read b.sPre (b.dataPtr 0)) (byteArrayReadU64 ix 1) ovC ovV hCon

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
  unfold handleDepositInsurance at h
  unpack_vault h with (ordinary_parse hB) as b nd
  guard h as len
  check_flags h b nd as sig wd wa
  pure_step h with requireWritable_ok_iff .. as _wsrc
  pure_step h with requireWritable_ok_iff .. as _wvault
  check_state h b nd wd wa as d a
  pure_step h with requireKeyEq_ok_iff .. as hlink
  check_transfer h b nd sig vaultSlots as auth
  read_step h with Market.get_status_ok_iff ..
  guard h as hstatus
  replace h := bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  guard h as hpos
  read_step h with Dex.get_decimals_ok_iff ..
  peel h as ignored t hCpi
  cases ignored
  refine ⟨b, auth, ?_, ?_, ?_, ?_⟩
  · exact of_decide_eq_true hpos
  · replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (Market.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg Market.dex (cpi_market b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  · exact ((Bool.or_eq_true _ _).mp hstatus).imp beq_iff_eq.mp beq_iff_eq.mp
  intro model
  have token := TokenEffect.toPre <| transfer_effect b nd (src := 3) (dst := 5) (mint := 4) (auth := 2) (by decide)
    auth.tokenProgram model (preCpi_frame b) (by decide) (by decide)
    hPol (by change 449 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) (Or.inl hCpi)
  write_add h (nd 1) a Market.read_after_add_insurance as ma _ovM fm
  write_add h (nd 0) d Dex.read_after_add_totalInsurance as da ovD fd
  write_add h (nd 0) d Dex.read_after_add_vaultBalance as va ovV fv
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have fdv := fd.trans_same fv
  have frame := writes_join fm fdv
  have preD := keep_account_read (svm_codec Dex) b (nd 0) token.frame (by decide) d.span d.fitsPre
  have preM := keep_account_read (svm_codec Market) b (nd 1) token.frame (by decide) a.span a.fitsPre
  have midD := keep_after_write (svm_codec Dex) b (nd 0) fm (by decide) d.span d.fitsPre
  have postM := keep_after_write (svm_codec Market) b (nd 1) fdv (by decide) a.span a.fitsPre
  change Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) at preD
  change Market.read t (b.dataPtr 1) = Market.read b.sPre (b.dataPtr 1) at preM
  change Dex.read _ (b.dataPtr 0) = Dex.read t (b.dataPtr 0) at midD
  change Market.read post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
  have hframe := AccountFrame.thenWrites token.frame (AccountFrame.ofWrites frame)
  simp only [Fin.val_zero, Fin.val_one] at va da ma ovV ovD
  change AccountFrame b [3, 5, 1, 0] b.sPre post at hframe
  have frameAll := permute_frame hframe (ys := [0, 1, 3, 5]) (by
    intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)
  apply finalize (svm_codec Market) b nd d a model frameAll _ _ _ token
    (keep_balance_after_writes b (nd 3) frame (by decide) model.source.2.1)
    (keep_balance_after_writes b (nd 5) frame (by decide) model.destination.2.1)
  · rw [va, da, midD, preD]
  · change Market.read post (b.dataPtr 1) = _
    rw [postM, ma, preM]
  · intro hCon
    rw [va, da, midD, preD]
    rw [da, midD, preD] at ovV
    rw [midD, preD] at ovD
    exact add_totalInsurance_conserves (Dex.read b.sPre (b.dataPtr 0)) (byteArrayReadU64 ix 1) ovD ovV hCon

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
  unfold handleDepositBuffer at h
  unpack_vault h with (ordinary_parse hB) as b nd
  guard h as len
  check_flags h b nd as sig wd wa
  pure_step h with requireWritable_ok_iff .. as _wsrc
  pure_step h with requireWritable_ok_iff .. as _wvault
  check_state h b nd wd wa as d a
  pure_step h with requireKeyEq_ok_iff .. as hlink
  check_transfer h b nd sig vaultSlots as auth
  read_step h with Market.get_status_ok_iff ..
  guard h as hstatus
  replace h := bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  guard h as hpos
  read_step h with Dex.get_decimals_ok_iff ..
  peel h as ignored t hCpi
  cases ignored
  refine ⟨b, auth, ?_, ?_, ?_, ?_⟩
  · exact of_decide_eq_true hpos
  · replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (Market.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg Market.dex (cpi_market b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  · exact ((Bool.or_eq_true _ _).mp hstatus).imp beq_iff_eq.mp beq_iff_eq.mp
  intro model
  have token := TokenEffect.toPre <| transfer_effect b nd (src := 3) (dst := 5) (mint := 4) (auth := 2) (by decide)
    auth.tokenProgram model (preCpi_frame b) (by decide) (by decide)
    hPol (by change 449 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) (Or.inl hCpi)
  write_add h (nd 1) a Market.read_after_add_buffer as ma _ovM fm
  write_add h (nd 0) d Dex.read_after_add_totalBuffer as da ovD fd
  write_add h (nd 0) d Dex.read_after_add_vaultBalance as va ovV fv
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have fdv := fd.trans_same fv
  have frame := writes_join fm fdv
  have preD := keep_account_read (svm_codec Dex) b (nd 0) token.frame (by decide) d.span d.fitsPre
  have preM := keep_account_read (svm_codec Market) b (nd 1) token.frame (by decide) a.span a.fitsPre
  have midD := keep_after_write (svm_codec Dex) b (nd 0) fm (by decide) d.span d.fitsPre
  have postM := keep_after_write (svm_codec Market) b (nd 1) fdv (by decide) a.span a.fitsPre
  change Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) at preD
  change Market.read t (b.dataPtr 1) = Market.read b.sPre (b.dataPtr 1) at preM
  change Dex.read _ (b.dataPtr 0) = Dex.read t (b.dataPtr 0) at midD
  change Market.read post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
  have hframe := AccountFrame.thenWrites token.frame (AccountFrame.ofWrites frame)
  simp only [Fin.val_zero, Fin.val_one] at va da ma ovV ovD
  change AccountFrame b [3, 5, 1, 0] b.sPre post at hframe
  have frameAll := permute_frame hframe (ys := [0, 1, 3, 5]) (by
    intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)
  apply finalize (svm_codec Market) b nd d a model frameAll _ _ _ token
    (keep_balance_after_writes b (nd 3) frame (by decide) model.source.2.1)
    (keep_balance_after_writes b (nd 5) frame (by decide) model.destination.2.1)
  · rw [va, da, midD, preD]
  · change Market.read post (b.dataPtr 1) = _
    rw [postM, ma, preM]
  · intro hCon
    rw [va, da, midD, preD]
    rw [da, midD, preD] at ovV
    rw [midD, preD] at ovD
    exact add_totalBuffer_conserves (Dex.read b.sPre (b.dataPtr 0)) (byteArrayReadU64 ix 1) ovD ovV hCon

private theorem stack_lower {s : SvmState} (h : s.stackSp = STACK_MEM_HI) : 449 ≤ s.stackSp.toNat := by
  rw [h]
  decide

private theorem sub_runtime {base off amount err result : UInt64} {s t : SvmState}
    (h : LeanSVM.subU64At base off amount err s = .ok result t) :
    t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp := by
  obtain ⟨_, _, _, rfl⟩ := (subU64At_ok_iff ..).mp h
  exact ⟨rfl, rfl⟩

local macro "subtract_field" h:ident "(" nd:term ")" d:ident lemma:term
    " as " eq:ident bound:ident frame:ident runtime:ident : tactic =>
  `(tactic| (
    peel $h as r t hwrite
    have $runtime := sub_runtime hwrite
    obtain ⟨$eq, _, _, $bound, hw⟩ := ($lemma) _ _ _ r _ t (StateSlot.span $d) hwrite
    have $frame := field_frame $d $nd (by decide) hw))

local macro "read_authority" h:ident " as " nonzero:ident keyEq:ident : tactic =>
  `(tactic| (
    read_step $h with kernel_pubkeyIsZero_ok_iff ..
    guard $h as hNonzero
    have $nonzero := of_decide_eq_false ((Bool.not_eq_true' _).mp hNonzero)
    pure_step $h with requireKeyEq_ok_iff .. as $keyEq))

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
  unfold handleWithdrawInsurance at h
  unpack_vault h with (ordinary_parse hB) as b nd
  guard h as len
  check_flags h b nd as sig wd wa
  pure_step h with requireWritable_ok_iff .. as _wsrc
  pure_step h with requireWritable_ok_iff .. as _wvault
  check_state h b nd wd wa as d a
  pure_step h with requireKeyEq_ok_iff .. as hlink
  read_authority h as hnon hauth
  rw [b.sPreCpi_readPubkey] at hnon
  check_transfer h b nd sig vaultSlots as auth
  replace h := bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  guard h as hpos
  read_step h with Market.get_insurance_ok_iff ..
  guard h as hfund
  rw [cpi_market b] at hfund
  refine ⟨b, auth, ?_, hnon, ?_, of_decide_eq_true hpos, of_decide_eq_true hfund, ?_⟩
  · replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (Market.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg Market.dex (cpi_market b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  · replace hauth : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) =
      (Market.read b.sPre (b.dataPtr 1)).insuranceAuth :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hauth.trans (congrArg Market.insuranceAuth (cpi_market b _)))
    rw [← hauth]
    exact b.lift_read_keyPtr (i := 2) (nd 2)
  intro model
  subtract_field h (nd 1) a Market.read_after_sub_insurance as ma _leM fm rm
  subtract_field h (nd 0) d Dex.read_after_sub_totalInsurance as da leD fd rd
  subtract_field h (nd 0) d Dex.read_after_sub_vaultBalance as va leV fv rv
  read_step h with Dex.get_decimals_ok_iff ..
  read_step h with Dex.get_vaultBump_ok_iff ..
  have hCpi := h
  have fdv := fd.trans_same fv
  have fw := writes_join (preCpi_frame b) (writes_join fm fdv)
  have hsp : _ = STACK_MEM_HI := rv.2.trans (rd.2.trans rm.2)
  have ready := stack_lower hsp
  have token := transfer_effect b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide)
    auth.tokenProgram model fw (by decide) (by decide) (by rw [rv.1.trans (rd.1.trans rm.1)]; exact hPol)
    ready (by rw [hsp]; exact Nat.le_refl _) (Or.inr hCpi)
  have midD := keep_after_write (svm_codec Dex) b (nd 0) fm (by decide) d.span d.fitsPre
  have midM := keep_after_write (svm_codec Market) b (nd 1) fdv (by decide) a.span a.fitsPre
  have postD := keep_account_read (svm_codec Dex) b (nd 0) token.frame (by decide) d.span d.fitsPre
  have postM := keep_account_read (svm_codec Market) b (nd 1) token.frame (by decide) a.span a.fitsPre
  replace midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    midD.trans (cpi_dex b _)
  change Market.read _ (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at midM
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change Market.read post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
  simp only [Fin.val_zero, Fin.val_one] at ma da va leD leV
  have tmp := AccountFrame.thenWrites (AccountFrame.ofWrites fw) token.frame
  change AccountFrame b [1, 0, 5, 3] b.sPre post at tmp
  have frame := permute_frame tmp (ys := [0, 1, 5, 3]) (by intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)
  apply finalize (svm_codec Market) b nd d a model frame _ _ _ token rfl rfl
  · rw [postD, va, da, midD]
  · change Market.read post (b.dataPtr 1) = _
    rw [postM, midM, ma, cpi_market b]
  · intro hCon
    rw [postD, va, da, midD]
    rw [da, midD] at leV
    rw [midD] at leD
    exact sub_totalInsurance_conserves (Dex.read b.sPre (b.dataPtr 0)) (byteArrayReadU64 ix 1) leD leV hCon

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
  unfold handleWithdrawBuffer at h
  unpack_vault h with (ordinary_parse hB) as b nd
  guard h as len
  check_flags h b nd as sig wd wa
  pure_step h with requireWritable_ok_iff .. as _wsrc
  pure_step h with requireWritable_ok_iff .. as _wvault
  check_state h b nd wd wa as d a
  pure_step h with requireKeyEq_ok_iff .. as hlink
  read_authority h as hnon hauth
  rw [b.sPreCpi_readPubkey] at hnon
  check_transfer h b nd sig vaultSlots as auth
  replace h := bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  guard h as hpos
  read_step h with Market.get_buffer_ok_iff ..
  guard h as hfund
  rw [cpi_market b] at hfund
  refine ⟨b, auth, ?_, hnon, ?_, of_decide_eq_true hpos, of_decide_eq_true hfund, ?_⟩
  · replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (Market.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg Market.dex (cpi_market b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  · replace hauth : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) =
      (Market.read b.sPre (b.dataPtr 1)).bufferAuth :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hauth.trans (congrArg Market.bufferAuth (cpi_market b _)))
    rw [← hauth]
    exact b.lift_read_keyPtr (i := 2) (nd 2)
  intro model
  subtract_field h (nd 1) a Market.read_after_sub_buffer as ma _leM fm rm
  subtract_field h (nd 0) d Dex.read_after_sub_totalBuffer as da leD fd rd
  subtract_field h (nd 0) d Dex.read_after_sub_vaultBalance as va leV fv rv
  read_step h with Dex.get_decimals_ok_iff ..
  read_step h with Dex.get_vaultBump_ok_iff ..
  have hCpi := h
  have fdv := fd.trans_same fv
  have fw := writes_join (preCpi_frame b) (writes_join fm fdv)
  have hsp : _ = STACK_MEM_HI := rv.2.trans (rd.2.trans rm.2)
  have ready := stack_lower hsp
  have token := transfer_effect b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide)
    auth.tokenProgram model fw (by decide) (by decide) (by rw [rv.1.trans (rd.1.trans rm.1)]; exact hPol)
    ready (by rw [hsp]; exact Nat.le_refl _) (Or.inr hCpi)
  have midD := keep_after_write (svm_codec Dex) b (nd 0) fm (by decide) d.span d.fitsPre
  have midM := keep_after_write (svm_codec Market) b (nd 1) fdv (by decide) a.span a.fitsPre
  have postD := keep_account_read (svm_codec Dex) b (nd 0) token.frame (by decide) d.span d.fitsPre
  have postM := keep_account_read (svm_codec Market) b (nd 1) token.frame (by decide) a.span a.fitsPre
  replace midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    midD.trans (cpi_dex b _)
  change Market.read _ (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at midM
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change Market.read post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
  simp only [Fin.val_zero, Fin.val_one] at ma da va leD leV
  have tmp := AccountFrame.thenWrites (AccountFrame.ofWrites fw) token.frame
  change AccountFrame b [1, 0, 5, 3] b.sPre post at tmp
  have frame := permute_frame tmp (ys := [0, 1, 5, 3]) (by intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)
  apply finalize (svm_codec Market) b nd d a model frame _ _ _ token rfl rfl
  · rw [postD, va, da, midD]
  · change Market.read post (b.dataPtr 1) = _
    rw [postM, midM, ma, cpi_market b]
  · intro hCon
    rw [postD, va, da, midD]
    rw [da, midD] at leV
    rw [midD] at leD
    exact sub_totalBuffer_conserves (Dex.read b.sPre (b.dataPtr 0)) (byteArrayReadU64 ix 1) leD leV hCon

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
  unfold handleClaimReward at h
  unpack_vault h with (claim_parse hB) as b nd
  guard h as len
  check_flags h b nd as sig wd wa
  pure_step h with requireWritable_ok_iff .. as _wsrc
  pure_step h with requireWritable_ok_iff .. as _wvault
  check_state h b nd wd wa as d a
  pure_step h with requireKeyEq_ok_iff .. as hlink
  check_transfer h b nd sig rewardSlots as auth
  read_authority h as hnon hauth
  rw [b.sPreCpi_readPubkey] at hnon
  replace h := bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  read_step h with Market.get_rewardAccrued_ok_iff ..
  guard h as hb
  obtain ⟨hpos, hfund⟩ := (Bool.and_eq_true_iff).mp hb
  rw [cpi_market b] at hpos hfund h
  refine ⟨b, auth, ?_, hnon, ?_, of_decide_eq_true hpos, of_decide_eq_true hfund, ?_⟩
  · replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (Market.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg Market.dex (cpi_market b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  · replace hauth : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) =
      (Market.read b.sPre (b.dataPtr 1)).rewardRecipient :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hauth.trans (congrArg Market.rewardRecipient (cpi_market b _)))
    rw [← hauth]
    exact b.lift_read_keyPtr (i := 2) (nd 2)
  intro model
  subtract_field h (nd 1) a Market.read_after_sub_rewardAccrued as ma _leM fm rm
  subtract_field h (nd 0) d Dex.read_after_sub_totalRewards as da leD fd rd
  subtract_field h (nd 0) d Dex.read_after_sub_vaultBalance as va leV fv rv
  read_step h with Dex.get_decimals_ok_iff ..
  read_step h with Dex.get_vaultBump_ok_iff ..
  have hCpi := h
  have fdv := fd.trans_same fv
  have fw := writes_join (preCpi_frame b) (writes_join fm fdv)
  have hsp : _ = STACK_MEM_HI := rv.2.trans (rd.2.trans rm.2)
  have ready := stack_lower hsp
  have token := transfer_effect b nd (src := 4) (dst := 5) (mint := 3) (auth := 4) (by decide)
    auth.tokenProgram model fw (by decide) (by decide) (by rw [rv.1.trans (rd.1.trans rm.1)]; exact hPol)
    ready (by rw [hsp]; exact Nat.le_refl _) (Or.inr hCpi)
  have midD := keep_after_write (svm_codec Dex) b (nd 0) fm (by decide) d.span d.fitsPre
  have midM := keep_after_write (svm_codec Market) b (nd 1) fdv (by decide) a.span a.fitsPre
  have postD := keep_account_read (svm_codec Dex) b (nd 0) token.frame (by decide) d.span d.fitsPre
  have postM := keep_account_read (svm_codec Market) b (nd 1) token.frame (by decide) a.span a.fitsPre
  replace midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    midD.trans (cpi_dex b _)
  change Market.read _ (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at midM
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change Market.read post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
  simp only [Fin.val_zero, Fin.val_one] at ma da va leD leV
  have tmp := AccountFrame.thenWrites (AccountFrame.ofWrites fw) token.frame
  change AccountFrame b [1, 0, 4, 5] b.sPre post at tmp
  have frame := permute_frame tmp (ys := [0, 1, 4, 5]) (by intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)
  apply finalize (svm_codec Market) b nd d a model frame _ _ _ token rfl rfl
  · rw [postD, va, da, midD]
    try rfl
  · change Market.read post (b.dataPtr 1) = _
    rw [postM, midM, ma, cpi_market b]
    try rfl
  · intro hCon
    rw [postD, va, da, midD]
    rw [da, midD] at leV
    rw [midD] at leD
    exact sub_totalRewards_conserves (Dex.read b.sPre (b.dataPtr 0))
      (if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued else byteArrayReadU64 ix 1)
      leD leV hCon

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
  replace h := bind_loadU64_ok h
  replace h := bind_loadU64_ok h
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
  repeat' first | replace h := bind_loadU8_ok h | replace h := bind_loadU64_ok h
  simp only [Bool.or_true, ↓reduceIte] at h
  guard h as hbank
  guard h as hk
  replace h := bind_loadU64_ok h
  replace h := bind_loadU8_ok h
  guard h as horacle
  repeat' replace h := bind_loadU64_ok h
  peel h as eff s1 hm
  peel h as margin s2 hmargin
  replace h := bind_loadU64_ok h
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
  repeat' replace h := bind_loadU64_ok h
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
          replace h := bind_loadU64_ok h
          guard h as hslot
          replace h := bind_loadU8_ok h
          replace h := bind_loadU64_ok h
          replace h := bind_loadU64_ok h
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

private theorem context_writes {s s1 s2 s3 s4 s5 : SvmState} {pidPtr start count : Ptr}
    (h1 : storeU64 contextPtr 0 pidPtr {s with stackSp := contextPtr} = .ok () s1)
    (h2 : storeU64 contextPtr 8 0 s1 = .ok () s2)
    (h3 : storeU64 contextPtr 16 0 s2 = .ok () s3)
    (h4 : storeU64 contextPtr 24 start s3 = .ok () s4)
    (h5 : storeU64 contextPtr 32 count s4 = .ok () s5) :
    s5 = contextState s pidPtr start count := by
  rw [(storeU64_ok_iff ..).mp h5, (storeU64_ok_iff ..).mp h4, (storeU64_ok_iff ..).mp h3,
    (storeU64_ok_iff ..).mp h2, (storeU64_ok_iff ..).mp h1]
  rfl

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

private theorem collateral_tail (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) (d : StateSlot b 0 Dex.size)
    (a : StateSlot b 1 PortfolioHeader.size) (auth : Authorization b vaultSlots)
    {amount : UInt64} {fresh post : SvmState}
    (prep : MemStackOr b.sPre fresh (b.inDirtyDataSlots []))
    (hPolTail : CpiPolicyAgave pid fresh.cpiHandler)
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
    (StandardTransfer b 5 3 4 →
      VaultPost (svm_codec PortfolioHeader) b 5 3 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
        (fun p => {p with capital := p.capital - amount}) post) := by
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
  refine ⟨?_, ?_, ?_⟩
  · change (amount).toNat ≤ (hP fresh).capital.toNat at hle
    apply UInt64.le_iff_toNat_le.mpr
    simpa only [hP, preP] using hle
  · have hm := UInt64.le_iff_toNat_le.mp (of_decide_eq_true him)
    change (hP fresh).totalIm.toNat ≤ tot.toNat at hm
    rw [htotNat, hremNat] at hm
    simpa only [hP, preP] using hm
  intro model
  peel h as ignored sp hset
  cases ignored
  have hpRun := PortfolioHeader.read_after_set_capital _ rem _ sp a.span hset
  have hmeta : sp.cpiHandler = fresh.cpiHandler ∧ sp.stackSp = fresh.stackSp := by
    rw [(storeU64_ok_iff ..).mp hset]
    exact ⟨rfl, rfl⟩
  have fp := field_frame a (nd 1) (by decide) hpRun.2
  subtract_field h (nd 0) d Dex.read_after_sub_totalCapital as ca leD fd rd
  subtract_field h (nd 0) d Dex.read_after_sub_vaultBalance as va leV fv rv
  read_step h with Dex.get_decimals_ok_iff ..
  read_step h with Dex.get_vaultBump_ok_iff ..
  have hCpi := h
  have fdv := fd.trans_same fv
  have mid := writes_join fp fdv
  have fw := writes_join prep mid
  have hsp := rv.2.trans (rd.2.trans hmeta.2)
  have hCpiPres := (congrArg (CpiPolicyAgave pid) (rv.1.trans (rd.1.trans hmeta.1))).mpr hPolTail
  have token := transfer_effect b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide)
    auth.tokenProgram model fw (by decide) (by decide) hCpiPres
    (by rw [hsp]; exact hLo) (by rw [hsp]; exact hHi) (Or.inr hCpi)
  have midD := keep_after_write (svm_codec Dex) b (nd 0) fp (by decide) d.span d.fitsPre
  have midP := keep_after_write (svm_codec PortfolioHeader) b (nd 1) fdv (by decide) a.span a.fitsPre
  have postD := keep_account_read (svm_codec Dex) b (nd 0) token.frame (by decide) d.span d.fitsPre
  have postP := keep_account_read (svm_codec PortfolioHeader) b (nd 1) token.frame (by decide) a.span a.fitsPre
  change Dex.read sp (b.dataPtr 0) = Dex.read fresh (b.dataPtr 0) at midD
  change PortfolioHeader.read _ (b.dataPtr 1) = PortfolioHeader.read sp (b.dataPtr 1) at midP
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change PortfolioHeader.read post (b.dataPtr 1) = PortfolioHeader.read _ (b.dataPtr 1) at postP
  have hpPost := hpRun.1
  simp only [Fin.val_zero, Fin.val_one] at ca va leD leV hpPost
  have frameTmp := AccountFrame.thenWrites (AccountFrame.ofWrites fw) token.frame
  change AccountFrame b [1, 0, 5, 3] b.sPre post at frameTmp
  have frame := permute_frame frameTmp (ys := [0, 1, 5, 3])
    (by intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)
  apply finalize (svm_codec PortfolioHeader) b nd d a model frame _ _ _ token rfl rfl
  · rw [postD, va, ca, midD, preD]
  · change PortfolioHeader.read post (b.dataPtr 1) = _
    rw [postP, midP, hpPost]
    change rem = (PortfolioHeader.read fresh (b.dataPtr 1)).capital - amount at hrem
    rw [hrem, preP]
  · intro hCon
    rw [postD, va, ca, midD, preD]
    rw [ca, midD, preD] at leV
    rw [midD, preD] at leD
    exact sub_totalCapital_conserves (Dex.read b.sPre (b.dataPtr 0)) (amount) leD leV hCon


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
  unfold handleWithdrawCollateral at h
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨a0, a1, a2, a3, a4, a5, a6, tr, cnt, ixS, ip⟩, sp, hp, h⟩
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := serializeTxWithCpi c metas signers ix pid hCpi) (progId := pid) hB rfl hp
  dsimp only at h
  guard h as len
  check_flags h b nd as sig wd wa
  check_state h b nd wd wa as d aFull
  let a : StateSlot b 1 PortfolioHeader.size :=
    ⟨aFull.acct, aFull.present, Nat.le_trans (by decide) aFull.fits,
      (portfolioLayout.frame_of_spanValid aFull.span).hdr_spanValid, wa⟩
  pure_step h with requireKeyEq_ok_iff .. as hLink
  pure_step h with requireKeyEq_ok_iff .. as hOwner
  check_transfer h b nd sig vaultSlots as auth
  replace h := bind_loadU64_ok h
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
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨⟩, s1, h1, h⟩
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨⟩, s2, h2, h⟩
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨⟩, s3, h3, h⟩
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨⟩, s4, h4, h⟩
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨⟩, s5, h5, h⟩
  have hes := context_writes (s := clk) (pidPtr := b.progIdPtr) (start := start) (count := count)
    h1 h2 h3 h4 h5
  rw [hes] at h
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
  obtain ⟨hcap, hmargin, hpost⟩ := collateral_tail b nd d a auth (amount := byteArrayReadU64 ix 1) prep
    (by rw [ff.cpi.trans hClkCpi]; exact hPol) (by omega) (by omega) h
  let hP (x : SvmState) := PortfolioHeader.read x (b.dataPtr 1)
  refine ⟨b, auth, ?_, ?_, of_decide_eq_true hpos, hcap, hmargin, ?_, hpost⟩
  · replace hLink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hLink.trans (congrArg PortfolioHeader.dex (cpi_header b _)))
    change (hP b.sPre).dex = _
    rw [← hLink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  · replace hOwner : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) =
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).owner :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hOwner.trans (congrArg PortfolioHeader.owner (cpi_header b _)))
    change (hP b.sPre).owner = _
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
  have hs := agree_slot b pre (nd src) hsrc (n := 253) (by omega)
  have hd := agree_slot b pre (nd dst) hdst (n := 253) (by omega)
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
    (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr i.val).toNat := by
  have hh := serializeTx_nonDup_disj_slots c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen)
    (fun h => hne (Fin.ext h)) (b.hNonDup i (nd i)) (b.hNonDup j (nd j))
  change (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (b.slotPtr j.val).toNat ∨
    (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (b.slotPtr i.val).toNat at hh
  have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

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

private theorem FrameGen.ofData {b : Slots c metas signers ix pid} {src dst : Fin 7} {dirty : List Nat}
    {s t : SvmState} (h : AccountFrame b dirty s t) : FrameGen b src dst dirty s t :=
  fun x hx hn => h x hx (fun hd => hn (Or.inl hd))

private theorem FrameGen.ofXfer {b : Slots c metas signers ix pid} {src dst : Fin 7}
    {s t : SvmState}
    (h : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → t.mem x = s.mem x) :
    FrameGen b src dst [] s t :=
  fun x hx hn => h x hx (fun hf => hn (Or.inr hf))

private theorem FrameGen.trans {b : Slots c metas signers ix pid} {src dst : Fin 7} {xs ys : List Nat}
    {s t u : SvmState} (h : FrameGen b src dst xs s t) (g : FrameGen b src dst ys t u) :
    FrameGen b src dst (xs ++ ys) s u :=
  fun x hx hn => (g x hx (fun hh => hn (hh.elim
      (fun ⟨i, hi, he, hs⟩ => Or.inl ⟨i, List.mem_append_right _ hi, he, hs⟩) Or.inr))).trans
    (h x hx (fun hh => hn (hh.elim
      (fun ⟨i, hi, he, hs⟩ => Or.inl ⟨i, List.mem_append_left _ hi, he, hs⟩) Or.inr)))

private theorem FrameGen.permute {b : Slots c metas signers ix pid} {src dst : Fin 7} {xs ys : List Nat}
    {s t : SvmState} (h : FrameGen b src dst xs s t) (sub : ∀ n ∈ xs, n ∈ ys) :
    FrameGen b src dst ys s t :=
  fun x hx hn => h x hx (fun hh => hn (hh.elim
    (fun ⟨i, hi, he, hs⟩ => Or.inl ⟨i, sub _ hi, he, hs⟩) Or.inr))

/-- Owner and data-length windows of every serialized slot are untouched by dirty data slots
    and by the transfer footprint. -/
private theorem hdr_gen (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {dirty : List Nat} {post : SvmState} (frame : FrameGen b src dst dirty b.sPre post) (i : Fin 7) :
    ∀ x, inSlotOwnerDataLen (b.slotPtr i.val) x → post.mem x = b.sPre.mem x := by
  intro x hx
  have hI := b.slot_info (nd i)
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have e40 : (b.slotPtr i.val + 40).toNat = (b.slotPtr i.val).toNat + 40 := span_add _ _ (by rw [h40]; omega)
  have e80 : (b.slotPtr i.val + 80).toNat = (b.slotPtr i.val).toNat + 80 := span_add _ _ (by rw [h80]; omega)
  have hx' : (b.slotPtr i.val).toNat + 40 ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 ∧
      ¬ ((b.slotPtr i.val).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 80) := by
    unfold inSlotOwnerDataLen inSpanNat at hx
    rw [e40, e80] at hx
    omega
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  apply frame x (by omega)
  rintro (⟨j, _, hjNd, hjIn⟩ | hF)
  · have hJ := b.slot_info hjNd
    have hPD := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    unfold TxSlotBundle.dataPtr inSpanNat at hjIn; rw [hPD] at hjIn
    by_cases hEq : j = i
    · subst hEq; omega
    · have := slots_disj b nd hEq
      omega
  · rcases footGen_fb b nd src dst hF with hs | hd
    · by_cases hEq : src = i
      · subst hEq; unfold FB at hs; omega
      · have := fb_sub_full b hS hs
        have := slots_disj b nd hEq
        omega
    · by_cases hEq : dst = i
      · subst hEq; unfold FB at hd; omega
      · have := fb_sub_full b hD hd
        have := slots_disj b nd hEq
        omega

end Gen4

section Gen5

/-- Data bytes `[0, 64)` of a token slot outside the dirty slots stay untouched by the frame. -/
private theorem low_gen (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {dirty : List Nat} {post : SvmState} (frame : FrameGen b src dst dirty b.sPre post)
    {i : Fin 7} (hi : i.val ∉ dirty) :
    ∀ x, inSpanNat (b.dataPtr i.val) 64 x → post.mem x = b.sPre.mem x := by
  intro x hx
  have hI := b.slot_info (nd i)
  obtain ⟨hLo, hB, -⟩ := hI
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  unfold TxSlotBundle.dataPtr inSpanNat at hx; rw [hPD] at hx
  apply frame x (by omega)
  rintro (⟨j, hj, hjNd, hjIn⟩ | hF)
  · have hJ := b.slot_info hjNd
    obtain ⟨-, hJB, -⟩ := hJ
    have hPDj := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    unfold TxSlotBundle.dataPtr inSpanNat at hjIn; rw [hPDj] at hjIn
    by_cases hEq : j = i
    · subst hEq; exact hi hj
    · have := slots_disj b nd hEq
      omega
  · rcases footGen_fb b nd src dst hF with hs | hd
    · by_cases hEq : src = i
      · subst hEq; unfold FB at hs; omega
      · have := fb_sub_full b hS hs
        have := slots_disj b nd hEq
        omega
    · by_cases hEq : dst = i
      · subst hEq; unfold FB at hd; omega
      · have := fb_sub_full b hD hd
        have := slots_disj b nd hEq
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

/-- `agree_slot` between two arbitrary states related by a data-slot write frame. -/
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

/-- Typed readback of a state slot through the general frame. -/
private theorem typed_commit_gen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {dirty : List Nat} {post : SvmState} (frame : FrameGen b src dst dirty b.sPre post)
    {i : Fin 7} {a : ChainAcct} (ha : c.accts (b.key i) = some a)
    (hw : metaIsWritable metas (b.key i) = true)
    (hv : SpanValid (b.dataPtr i.val) codec.size) (hs : codec.size.toNat ≤ a.data.size) :
    ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧ a'.owner = a.owner ∧
      a'.data.size = a.data.size ∧ codec.readBytes a'.data = codec.read post (b.dataPtr i.val) := by
  have hH := hdr_gen b nd hS hD frame i
  obtain ⟨a', hc, hown, hsz, -, hb, -⟩ :=
    b.commitTx_dirty_readback post (nd i) ha hw
      (fun x hx => hH x (Or.inl hx)) (fun x hx => hH x (Or.inr hx))
  exact ⟨a', hc, hown, hsz, codec.readBytes_eq hv (fun j hj => hb j (by omega))⟩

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

/-- Every non-dirty serialized slot is disjoint from the dirty data slots and transfer footprint. -/
private theorem W_disj (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165) :
    ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ (metas[j]'hj).key = b.key 0 → ¬ (metas[j]'hj).key = b.key 1 →
      ¬ (metas[j]'hj).key = b.key src → ¬ (metas[j]'hj).key = b.key dst →
      ∀ x, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      ¬ (b.inDirtyDataSlots [0, 1] x ∨
        SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) := by
  intro j hj hnd h0 h1 hs hd x hx hW
  have hIj := serializeTx_slot_info c metas signers ix pid b.hB hj hnd
  have hFull := inSlotHeaderOrData_sub_inSlotFull hIj.2.1 hx
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold inSlotFull inSpanNat at hFull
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
    PostGen codec b src dst mint amount du au post := by
  have dp := codec_pre (svm_codec Dex) b (nd 0) d.present d.span d.fits
  have ap := codec_pre codec b (nd 1) a.present a.span a.fits
  obtain ⟨d', hdc, hdo, hdsz, hdr⟩ := typed_commit_gen (svm_codec Dex) b nd eff.srcSize eff.dstSize frame
    d.present d.writable d.span d.fits
  obtain ⟨a', hac, hao, hasz, har⟩ := typed_commit_gen codec b nd eff.srcSize eff.dstSize frame
    a.present a.writable a.span a.fits
  obtain ⟨s', hsc, hso, hssz, hsm, hsw, hsa, hsd, hss, hsmg, hsmk⟩ := tok_commit b nd eff.srcSize eff.dstSize
    frame eff.srcSize hsrcN hSrcSame eff.srcWritable (exists_of_size eff.srcSize)
  obtain ⟨d2, hdc2, hdo2, hdsz2, hdm', hdw', hda', hdd', hds', hdmg, hdmk⟩ := tok_commit b nd eff.srcSize
    eff.dstSize frame eff.dstSize hdstN hDstSame eff.dstWritable (exists_of_size eff.dstSize)
  have hp : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) := by
    rw [acct_eq d.present]; exact dp
  have hdo' : d'.owner = (b.acct 0).owner := by rw [acct_eq d.present]; exact hdo
  have hdsz' : d'.data.size = (b.acct 0).data.size := by rw [acct_eq d.present]; exact hdsz
  have hao' : a'.owner = (b.acct 1).owner := by rw [acct_eq a.present]; exact hao
  have hasz' : a'.data.size = (b.acct 1).data.size := by rw [acct_eq a.present]; exact hasz
  refine ⟨fun x hx hn => frame x hx hn, eff.srcSize, eff.dstSize, eff.srcOwner, eff.dstOwner,
    hsmk.symm.trans (hsm.trans eff.srcMint), hdmk.symm.trans (hdm'.trans eff.dstMint),
    ⟨d', hdc, hdo', hdsz', ?_⟩, ?_, ⟨a', hac, hao', hasz', ?_⟩,
    ⟨s', hsc, hso, hssz, hsm.trans eff.srcMint, hsw.trans eff.srcOwnerKeep, hss.trans eff.srcStateT,
      fun h0 => hsd.trans (eff.srcDel h0), eff.funded, hsa.trans eff.debit, hsmg⟩,
    ⟨d2, hdc2, hdo2, hdsz2, hdm'.trans eff.dstMint, hdw'.trans eff.dstOwnerKeep,
      hds'.trans eff.dstStateT, hdd'.trans eff.dstDel, eff.noOverflow, hda'.trans eff.credit, hdmg⟩,
    ?_, ?_⟩
  · exact hdr.trans (hd.trans (congrArg du hp.symm))
  · intro hOld
    refine ⟨d', hdc, hdo', hdsz', ?_⟩
    have h1 : Dex.readBytes d'.data = Dex.read post (b.dataPtr 0) := hdr
    rw [h1]
    exact hc (hp ▸ hOld)
  · rw [acct_eq a.present]; exact har.trans (ha.trans (congrArg au ap.symm))
  · intro k a0 h0 h1 hs hd hk
    have hOr : ∀ j (hj : j < metas.length), (metas[j]'hj).key = k → c.acctOrEmpty (metas[j]'hj).key = a0 := by
      intro j hj hkj; unfold Chain.acctOrEmpty; rw [hkj, hk]
    obtain ⟨a', hc', hco, hcd, -⟩ := commitTx_preserves_acct_outside_written_slots c metas signers ix pid
      defaultCpiHandler post _ k a0 b.hB hk (fun x hx hn => frame x hx hn) (fun j hj hnd hkj x hx => by
        exact W_disj b nd eff.srcSize eff.dstSize j hj hnd (hkj ▸ h0) (hkj ▸ h1) (hkj ▸ hs) (hkj ▸ hd) x
          (by rw [hOr j hj hkj]; exact hx))
    exact ⟨a', hc', hco, hcd⟩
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
          (fun h => hCl0 (Or.inr (Or.inr (Or.inl h)))) (fun h => hCl0 (Or.inr (Or.inr (Or.inr h)))) x hx))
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
  unfold handleDepositInsurance at h
  unpack_vault h with (ordinary_parse hB) as b nd
  guard h as len
  check_flags h b nd as sig wd wa
  pure_step h with requireWritable_ok_iff .. as _wsrc
  pure_step h with requireWritable_ok_iff .. as _wvault
  check_state_full h b nd wd wa as d a fd fa
  pure_step h with requireKeyEq_ok_iff .. as hlink
  check_transfer h b nd sig vaultSlots as auth
  read_step h with Market.get_status_ok_iff ..
  guard h as hstatus
  replace h := bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  guard h as hpos
  read_step h with Dex.get_decimals_ok_iff ..
  peel h as ignored t hXfer
  cases ignored
  obtain ⟨eff, _⟩ := transfer_effect_user b nd (src := 3) (dst := 5) (mint := 4) (auth := 2) (by decide)
    auth.tokenProgram (preCpi_frame b) (by decide) (by decide)
    hPol (by change 449 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hXfer
  write_add h (nd 1) a Market.read_after_add_insurance as ma _ovM fm
  write_add h (nd 0) d Dex.read_after_add_totalInsurance as da ovD fd'
  write_add h (nd 0) d Dex.read_after_add_vaultBalance as va ovV fv
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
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
  change Market.read post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
  simp only [Fin.val_zero, Fin.val_one] at va da ma ovV ovD
  have f1 : FrameGen b 3 5 [] b.sPre (b.sPreCpi hCpi) :=
    FrameGen.ofData (AccountFrame.ofWrites (preCpi_frame b))
  have f2 : FrameGen b 3 5 [] (b.sPreCpi hCpi) t := FrameGen.ofXfer eff.frame
  have f3 := FrameGen.ofData (src := (3 : Fin 7)) (dst := (5 : Fin 7)) (AccountFrame.ofWrites frame)
  have frameAll : FrameGen b 3 5 [0, 1] b.sPre post :=
    (f1.trans (f2.trans f3)).permute (by
      intro n hn; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hn ⊢; omega)
  have hSrcSame := agree_between b frame (nd 3) (by decide) (n := 253) (by have := eff.srcSize; omega)
  have hDstSame := agree_between b frame (nd 5) (by decide) (n := 253) (by have := eff.dstSize; omega)
  have hlink' : (Market.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
    replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (Market.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg Market.dex (cpi_market b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  have dp0 := codec_pre (svm_codec Dex) b (nd 0) d.present d.span d.fits
  have ap0 := codec_pre (svm_codec Market) b (nd 1) a.present a.span a.fits
  refine ⟨b, auth, of_decide_eq_true hpos, hlink', ((Bool.or_eq_true _ _).mp hstatus).imp beq_iff_eq.mp beq_iff_eq.mp,
    eff.auth, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [acct_eq d.present]; exact fd.2.1
  · rw [acct_eq d.present]; exact fd.1
  · rw [acct_eq d.present]; exact fd.2.2
  · rw [acct_eq d.present]; exact dp0
  · rw [acct_eq a.present]; exact fa.2.1
  · rw [acct_eq a.present]; exact fa.1
  · rw [acct_eq a.present]; exact fa.2.2
  · rw [acct_eq a.present]; exact ap0
  · rw [acct_eq d.present]; exact d.present
  · rw [acct_eq a.present]; exact a.present
  refine finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
    hSrcSame hDstSame
  · rw [va, da, midD, preD]
  · change Market.read post (b.dataPtr 1) = _
    rw [postM, ma, preM]
  · intro hCon
    rw [va, da, midD, preD]
    rw [da, midD, preD] at ovV
    rw [midD, preD] at ovD
    exact add_totalInsurance_conserves (Dex.read b.sPre (b.dataPtr 0)) (byteArrayReadU64 ix 1) ovD ovV hCon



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
  unfold handleWithdrawInsurance at h
  unpack_vault h with (ordinary_parse hB) as b nd
  guard h as len
  check_flags h b nd as sig wd wa
  pure_step h with requireWritable_ok_iff .. as _wsrc
  pure_step h with requireWritable_ok_iff .. as _wvault
  check_state_full h b nd wd wa as d a fd fa
  pure_step h with requireKeyEq_ok_iff .. as hlink
  read_authority h as hnon hauth
  rw [b.sPreCpi_readPubkey] at hnon
  check_transfer h b nd sig vaultSlots as auth
  replace h := bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  guard h as hpos
  read_step h with Market.get_insurance_ok_iff ..
  guard h as hfund
  rw [cpi_market b] at hfund
  subtract_field3 h (nd 1) a Market.read_after_sub_insurance as ma _leM fm rm
  subtract_field3 h (nd 0) d Dex.read_after_sub_totalInsurance as da leD fd' rd
  subtract_field3 h (nd 0) d Dex.read_after_sub_vaultBalance as va leV fv rv
  read_step h with Dex.get_decimals_ok_iff ..
  read_step h with Dex.get_vaultBump_ok_iff ..
  have hXfer := h
  have fdv := fd'.trans_same fv
  have fw := writes_join (preCpi_frame b) (writes_join fm fdv)
  have hsp : _ = STACK_MEM_HI := rv.2.1.trans (rd.2.1.trans rm.2.1)
  have hCaller0 : (b.sPreCpi hCpi).callerProgramId = pubkeyToBytes pid :=
    (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
  have ready := stack_lower hsp
  obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide)
    auth.tokenProgram fw (by decide) (by decide)
    (by rw [rv.1.trans (rd.1.trans rm.1)]; exact hPol)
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
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change Market.read post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
  simp only [Fin.val_zero, Fin.val_one] at ma da va leD leV
  have f2 := FrameGen.ofData (src := (5 : Fin 7)) (dst := (3 : Fin 7)) (AccountFrame.ofWrites fw)
  have f3 : FrameGen b 5 3 [] _ post := FrameGen.ofXfer eff.frame
  have frameAll : FrameGen b 5 3 [0, 1] b.sPre post :=
    (f2.trans f3).permute (by
      intro n hn; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hn ⊢; omega)
  have hlink' : (Market.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
    replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (Market.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg Market.dex (cpi_market b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  have hauth' : (Market.read b.sPre (b.dataPtr 1)).insuranceAuth = b.key 2 := by
    replace hauth : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) =
      (Market.read b.sPre (b.dataPtr 1)).insuranceAuth :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hauth.trans (congrArg Market.insuranceAuth (cpi_market b _)))
    rw [← hauth]
    exact b.lift_read_keyPtr (i := 2) (nd 2)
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
  have ap0 := codec_pre (svm_codec Market) b (nd 1) a.present a.span a.fits
  have hleV' : (byteArrayReadU64 ix 1).toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat := by
    have h1 := leV
    rw [da, midD] at h1
    rw [acct_eq d.present]
    have h2 : Dex.readBytes d.acct.data = Dex.read b.sPre (b.dataPtr 0) := dp0
    rw [h2]; exact h1
  refine ⟨b, auth, hlink', hnon, hauth', of_decide_eq_true hpos, of_decide_eq_true hfund, hpda', hleV',
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [acct_eq d.present]; exact fd.2.1
  · rw [acct_eq d.present]; exact fd.1
  · rw [acct_eq d.present]; exact fd.2.2
  · rw [acct_eq d.present]; exact dp0
  · rw [acct_eq a.present]; exact fa.2.1
  · rw [acct_eq a.present]; exact fa.1
  · rw [acct_eq a.present]; exact fa.2.2
  · rw [acct_eq a.present]; exact ap0
  · rw [acct_eq d.present]; exact d.present
  · rw [acct_eq a.present]; exact a.present
  refine finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rw [postD, va, da, midD]
  · change Market.read post (b.dataPtr 1) = _
    rw [postM, midM, ma, cpi_market b]
  · intro hCon
    rw [postD, va, da, midD]
    rw [da, midD] at leV
    rw [midD] at leD
    exact sub_totalInsurance_conserves (Dex.read b.sPre (b.dataPtr 0)) (byteArrayReadU64 ix 1) leD leV hCon

/-! ## Track A -/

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
  unfold handleDepositBuffer at h
  unpack_vault h with (ordinary_parse hB) as b nd
  guard h as len
  check_flags h b nd as sig wd wa
  pure_step h with requireWritable_ok_iff .. as _wsrc
  pure_step h with requireWritable_ok_iff .. as _wvault
  check_state_full h b nd wd wa as d a fd fa
  pure_step h with requireKeyEq_ok_iff .. as hlink
  check_transfer h b nd sig vaultSlots as auth
  read_step h with Market.get_status_ok_iff ..
  guard h as hstatus
  replace h := bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  guard h as hpos
  read_step h with Dex.get_decimals_ok_iff ..
  peel h as ignored t hXfer
  cases ignored
  obtain ⟨eff, _⟩ := transfer_effect_user b nd (src := 3) (dst := 5) (mint := 4) (auth := 2) (by decide)
    auth.tokenProgram (preCpi_frame b) (by decide) (by decide)
    hPol (by change 449 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hXfer
  write_add h (nd 1) a Market.read_after_add_buffer as ma _ovM fm
  write_add h (nd 0) d Dex.read_after_add_totalBuffer as da ovD fd'
  write_add h (nd 0) d Dex.read_after_add_vaultBalance as va ovV fv
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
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
  change Market.read post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
  simp only [Fin.val_zero, Fin.val_one] at va da ma ovV ovD
  have f1 : FrameGen b 3 5 [] b.sPre (b.sPreCpi hCpi) :=
    FrameGen.ofData (AccountFrame.ofWrites (preCpi_frame b))
  have f2 : FrameGen b 3 5 [] (b.sPreCpi hCpi) t := FrameGen.ofXfer eff.frame
  have f3 := FrameGen.ofData (src := (3 : Fin 7)) (dst := (5 : Fin 7)) (AccountFrame.ofWrites frame)
  have frameAll : FrameGen b 3 5 [0, 1] b.sPre post :=
    (f1.trans (f2.trans f3)).permute (by
      intro n hn; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hn ⊢; omega)
  have hSrcSame := agree_between b frame (nd 3) (by decide) (n := 253) (by have := eff.srcSize; omega)
  have hDstSame := agree_between b frame (nd 5) (by decide) (n := 253) (by have := eff.dstSize; omega)
  have hlink' : (Market.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
    replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (Market.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg Market.dex (cpi_market b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  have dp0 := codec_pre (svm_codec Dex) b (nd 0) d.present d.span d.fits
  have ap0 := codec_pre (svm_codec Market) b (nd 1) a.present a.span a.fits
  refine ⟨b, auth, of_decide_eq_true hpos, hlink', ((Bool.or_eq_true _ _).mp hstatus).imp beq_iff_eq.mp beq_iff_eq.mp,
    eff.auth, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [acct_eq d.present]; exact fd.2.1
  · rw [acct_eq d.present]; exact fd.1
  · rw [acct_eq d.present]; exact fd.2.2
  · rw [acct_eq d.present]; exact dp0
  · rw [acct_eq a.present]; exact fa.2.1
  · rw [acct_eq a.present]; exact fa.1
  · rw [acct_eq a.present]; exact fa.2.2
  · rw [acct_eq a.present]; exact ap0
  · rw [acct_eq d.present]; exact d.present
  · rw [acct_eq a.present]; exact a.present
  refine finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
    hSrcSame hDstSame
  · rw [va, da, midD, preD]
  · change Market.read post (b.dataPtr 1) = _
    rw [postM, ma, preM]
  · intro hCon
    rw [va, da, midD, preD]
    rw [da, midD, preD] at ovV
    rw [midD, preD] at ovD
    exact add_totalBuffer_conserves (Dex.read b.sPre (b.dataPtr 0)) (byteArrayReadU64 ix 1) ovD ovV hCon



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
  unfold handleWithdrawBuffer at h
  unpack_vault h with (ordinary_parse hB) as b nd
  guard h as len
  check_flags h b nd as sig wd wa
  pure_step h with requireWritable_ok_iff .. as _wsrc
  pure_step h with requireWritable_ok_iff .. as _wvault
  check_state_full h b nd wd wa as d a fd fa
  pure_step h with requireKeyEq_ok_iff .. as hlink
  read_authority h as hnon hauth
  rw [b.sPreCpi_readPubkey] at hnon
  check_transfer h b nd sig vaultSlots as auth
  replace h := bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  guard h as hpos
  read_step h with Market.get_buffer_ok_iff ..
  guard h as hfund
  rw [cpi_market b] at hfund
  subtract_field3 h (nd 1) a Market.read_after_sub_buffer as ma _leM fm rm
  subtract_field3 h (nd 0) d Dex.read_after_sub_totalBuffer as da leD fd' rd
  subtract_field3 h (nd 0) d Dex.read_after_sub_vaultBalance as va leV fv rv
  read_step h with Dex.get_decimals_ok_iff ..
  read_step h with Dex.get_vaultBump_ok_iff ..
  have hXfer := h
  have fdv := fd'.trans_same fv
  have fw := writes_join (preCpi_frame b) (writes_join fm fdv)
  have hsp : _ = STACK_MEM_HI := rv.2.1.trans (rd.2.1.trans rm.2.1)
  have hCaller0 : (b.sPreCpi hCpi).callerProgramId = pubkeyToBytes pid :=
    (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
  have ready := stack_lower hsp
  obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide)
    auth.tokenProgram fw (by decide) (by decide)
    (by rw [rv.1.trans (rd.1.trans rm.1)]; exact hPol)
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
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change Market.read post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
  simp only [Fin.val_zero, Fin.val_one] at ma da va leD leV
  have f2 := FrameGen.ofData (src := (5 : Fin 7)) (dst := (3 : Fin 7)) (AccountFrame.ofWrites fw)
  have f3 : FrameGen b 5 3 [] _ post := FrameGen.ofXfer eff.frame
  have frameAll : FrameGen b 5 3 [0, 1] b.sPre post :=
    (f2.trans f3).permute (by
      intro n hn; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hn ⊢; omega)
  have hlink' : (Market.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
    replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (Market.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg Market.dex (cpi_market b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  have hauth' : (Market.read b.sPre (b.dataPtr 1)).bufferAuth = b.key 2 := by
    replace hauth : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) =
      (Market.read b.sPre (b.dataPtr 1)).bufferAuth :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hauth.trans (congrArg Market.bufferAuth (cpi_market b _)))
    rw [← hauth]
    exact b.lift_read_keyPtr (i := 2) (nd 2)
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
  have ap0 := codec_pre (svm_codec Market) b (nd 1) a.present a.span a.fits
  have hleV' : (byteArrayReadU64 ix 1).toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat := by
    have h1 := leV
    rw [da, midD] at h1
    rw [acct_eq d.present]
    have h2 : Dex.readBytes d.acct.data = Dex.read b.sPre (b.dataPtr 0) := dp0
    rw [h2]; exact h1
  refine ⟨b, auth, hlink', hnon, hauth', of_decide_eq_true hpos, of_decide_eq_true hfund, hpda', hleV',
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [acct_eq d.present]; exact fd.2.1
  · rw [acct_eq d.present]; exact fd.1
  · rw [acct_eq d.present]; exact fd.2.2
  · rw [acct_eq d.present]; exact dp0
  · rw [acct_eq a.present]; exact fa.2.1
  · rw [acct_eq a.present]; exact fa.1
  · rw [acct_eq a.present]; exact fa.2.2
  · rw [acct_eq a.present]; exact ap0
  · rw [acct_eq d.present]; exact d.present
  · rw [acct_eq a.present]; exact a.present
  refine finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rw [postD, va, da, midD]
  · change Market.read post (b.dataPtr 1) = _
    rw [postM, midM, ma, cpi_market b]
  · intro hCon
    rw [postD, va, da, midD]
    rw [da, midD] at leV
    rw [midD] at leD
    exact sub_totalBuffer_conserves (Dex.read b.sPre (b.dataPtr 0)) (byteArrayReadU64 ix 1) leD leV hCon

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
  replace h := bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  read_step h with Market.get_rewardAccrued_ok_iff ..
  guard h as hb
  obtain ⟨hpos, hfund⟩ := (Bool.and_eq_true_iff).mp hb
  rw [cpi_market b] at hpos hfund h
  subtract_field3 h (nd 1) a Market.read_after_sub_rewardAccrued as ma _leM fm rm
  subtract_field3 h (nd 0) d Dex.read_after_sub_totalRewards as da leD fd' rd
  subtract_field3 h (nd 0) d Dex.read_after_sub_vaultBalance as va leV fv rv
  read_step h with Dex.get_decimals_ok_iff ..
  read_step h with Dex.get_vaultBump_ok_iff ..
  have hXfer := h
  have fdv := fd'.trans_same fv
  have fw := writes_join (preCpi_frame b) (writes_join fm fdv)
  have hsp : _ = STACK_MEM_HI := rv.2.1.trans (rd.2.1.trans rm.2.1)
  have hCaller0 : (b.sPreCpi hCpi).callerProgramId = pubkeyToBytes pid :=
    (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
  have ready := stack_lower hsp
  obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := 4) (dst := 5) (mint := 3) (auth := 4) (by decide)
    auth.tokenProgram fw (by decide) (by decide)
    (by rw [rv.1.trans (rd.1.trans rm.1)]; exact hPol)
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
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change Market.read post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
  simp only [Fin.val_zero, Fin.val_one] at ma da va leD leV
  have f2 := FrameGen.ofData (src := (4 : Fin 7)) (dst := (5 : Fin 7)) (AccountFrame.ofWrites fw)
  have f3 : FrameGen b 4 5 [] _ post := FrameGen.ofXfer eff.frame
  have frameAll : FrameGen b 4 5 [0, 1] b.sPre post :=
    (f2.trans f3).permute (by
      intro n hn; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hn ⊢; omega)
  have hlink' : (Market.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
    replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (Market.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg Market.dex (cpi_market b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  have hauth' : (Market.read b.sPre (b.dataPtr 1)).rewardRecipient = b.key 2 := by
    replace hauth : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) =
      (Market.read b.sPre (b.dataPtr 1)).rewardRecipient :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hauth.trans (congrArg Market.rewardRecipient (cpi_market b _)))
    rw [← hauth]
    exact b.lift_read_keyPtr (i := 2) (nd 2)
  have hpda' : ∃ bump : UInt8, b.key 4 ∉ signers →
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key 4) := by
    by_cases hn : b.key 4 ∈ signers
    · exact ⟨0, fun h => absurd hn h⟩
    · have := hpda hn
      rw [show readPubkey _ (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 from
        (b.slot_hdr_info_of_unchanged (nd 0) (b.hdr_unchanged_of_inDirtyDataSlots fw (nd 0))).1] at this
      exact ⟨_, fun _ => this⟩
  have dp0 := codec_pre (svm_codec Dex) b (nd 0) d.present d.span d.fits
  have ap0 := codec_pre (svm_codec Market) b (nd 1) a.present a.span a.fits
  have hleV' : (if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued
      else byteArrayReadU64 ix 1).toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat := by
    have h1 := leV
    rw [da, midD] at h1
    rw [acct_eq d.present]
    have h2 : Dex.readBytes d.acct.data = Dex.read b.sPre (b.dataPtr 0) := dp0
    rw [h2]; exact h1
  refine ⟨b, auth, hlink', hnon, hauth', of_decide_eq_true hpos, of_decide_eq_true hfund, hpda', hleV',
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [acct_eq d.present]; exact fd.2.1
  · rw [acct_eq d.present]; exact fd.1
  · rw [acct_eq d.present]; exact fd.2.2
  · rw [acct_eq d.present]; exact dp0
  · rw [acct_eq a.present]; exact fa.2.1
  · rw [acct_eq a.present]; exact fa.1
  · rw [acct_eq a.present]; exact fa.2.2
  · rw [acct_eq a.present]; exact ap0
  · rw [acct_eq d.present]; exact d.present
  · rw [acct_eq a.present]; exact a.present
  refine finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rw [postD, va, da, midD]
    try rfl
  · change Market.read post (b.dataPtr 1) = _
    rw [postM, midM, ma, cpi_market b]
    try rfl
  · intro hCon
    rw [postD, va, da, midD]
    rw [da, midD] at leV
    rw [midD] at leD
    exact sub_totalRewards_conserves (Dex.read b.sPre (b.dataPtr 0))
      (if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued else byteArrayReadU64 ix 1)
      leD leV hCon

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

private theorem PflWinB.refl (b : Slots c metas signers ix pid) (s : SvmState) : PflWinB b s s :=
  fun _ _ _ => rfl

private theorem PflWinB.trans {b : Slots c metas signers ix pid} {s t u : SvmState}
    (h : PflWinB b s t) (g : PflWinB b t u) : PflWinB b s u :=
  fun x h1 h2 => (g x h1 h2).trans (h x h1 h2)

/-- A field write in another slot leaves the portfolio leg window untouched. -/
private theorem pflB_win_other (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {i : Fin 7} (hi1 : i ≠ 1) (hsz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat)
    {off : UInt64} (hfit : off.toNat + 8 ≤ (b.acct i).data.size)
    {s t : SvmState} (hw : StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t) :
    PflWinB b s t := by
  intro x hx1 hx2
  have hI := b.slot_info (nd i)
  have hJ := b.slot_info (nd 1)
  simp only [Fin.val_one] at hJ
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPi := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hPj := dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hd : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
    unfold TxSlotBundle.dataPtr; exact hPi
  have hd1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := by
    unfold TxSlotBundle.dataPtr; exact hPj
  have hT : portfolioLayout.totalSize.toNat = 976 := by decide
  rw [hT] at hsz1
  have hdis := slots_disj b nd hi1
  simp only [Fin.val_one] at hdis
  rw [hsz1] at hdis
  have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hnw : (b.dataPtr i.val).toNat + off.toNat + 8 < 2 ^ 64 := by have := hI.2.1; omega
  have hlo : ACC_MEM_LO.toNat ≤ x.toNat := by omega
  refine pflB_field_keep hw hnw hlo ?_
  rcases hdis with h | h <;> omega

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

private theorem pflB_legs (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {post : SvmState} (frame : FrameGen b src dst [0, 1] b.sPre post)
    (hsz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat)
    (hP1 : c.accts (b.key 1) = some (b.acct 1))
    (hW1 : metaIsWritable metas (b.key 1) = true)
    (win : PflWinB b b.sPre post) : PflLegsB b post := by
  intro a' hc i hi1 hi2
  have hH := hdr_gen b nd hS hD frame 1
  obtain ⟨a'', hc'', -, -, -, hb, -⟩ :=
    b.commitTx_dirty_readback post (nd 1) hP1 hW1
      (fun x hx => hH x (Or.inl hx)) (fun x hx => hH x (Or.inr hx))
  rw [hc''] at hc
  cases hc
  simp only [Fin.val_one] at hb
  have hI := b.slot_info (nd 1)
  simp only [Fin.val_one] at hI
  have hT : portfolioLayout.totalSize.toNat = 976 := by decide
  have hHs : PortfolioHeader.size.toNat = 144 := by decide
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPj := dataPtr_toNat_of_lt (a := b.slotPtr 1) (by have := hI.2.1; omega)
  have hd1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := by
    unfold TxSlotBundle.dataPtr; exact hPj
  have hlt : i < (b.acct 1).data.size := by omega
  have hx : (b.dataPtr 1 + UInt64.ofNat i).toNat = (b.dataPtr 1).toNat + i :=
    u64_add_ofNat_toNat_noWrap (by have := hI.2.1; omega)
  rw [hb i hlt, ← (hI.2.2.2.2.2.2.2.2.2 i hlt)]
  exact win _ (by omega) (by omega)

local macro "write_add_hw" h:ident "(" nd:term ")" d:ident lemma:term " as " eq:ident nowrap:ident frame:ident hwn:ident : tactic =>
  `(tactic| (
    peel $h as r t hw
    obtain ⟨$eq, _, _, $nowrap, $hwn⟩ := ($lemma) _ _ r _ t (StateSlot.span $d) hw
    have $frame := field_frame $d $nd (by decide) $hwn))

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
  replace h := bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  guard h as hpos
  read_step h with Dex.get_decimals_ok_iff ..
  peel h as ignored t hXfer
  cases ignored
  obtain ⟨eff, _⟩ := transfer_effect_user b nd (src := 3) (dst := 5) (mint := 4) (auth := 2) (by decide)
    auth.tokenProgram (preCpi_frame b) (by decide) (by decide)
    hPol (by change 449 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hXfer
  write_add_hw h (nd 0) d Dex.read_after_add_vaultBalance as vd ovV fv hwv
  write_add_hw h (nd 0) d Dex.read_after_add_totalCapital as cd ovC fc hwc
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
  have f1 : FrameGen b 3 5 [] b.sPre (b.sPreCpi hCpi) :=
    FrameGen.ofData (AccountFrame.ofWrites (preCpi_frame b))
  have f2 : FrameGen b 3 5 [] (b.sPreCpi hCpi) t := FrameGen.ofXfer eff.frame
  have f3 := FrameGen.ofData (src := (3 : Fin 7)) (dst := (5 : Fin 7)) (AccountFrame.ofWrites frame)
  have frameAll : FrameGen b 3 5 [0, 1] b.sPre post :=
    (f1.trans (f2.trans f3)).permute (by
      intro n hn; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hn ⊢; omega)
  have hSrcSame := agree_between b frame (nd 3) (by decide) (n := 253) (by have := eff.srcSize; omega)
  have hDstSame := agree_between b frame (nd 5) (by decide) (n := 253) (by have := eff.dstSize; omega)
  have hlink' : (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
    replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg PortfolioHeader.dex (cpi_header b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  have dp0 := codec_pre (svm_codec Dex) b (nd 0) d.present d.span d.fits
  have ap0 := codec_pre (svm_codec PortfolioHeader) b (nd 1) a.present a.span a.fits
  have win : PflWinB b b.sPre post := by
    have w1 : PflWinB b b.sPre t := pflB_win_xfer b nd (by decide) (by decide) eff.srcSize eff.dstSize hsz1 hfr
    have w2 := pflB_win_other b nd (i := 0) (by decide) hsz1 (Nat.le_trans (by decide) d.fitsPre) hwv
    have w3 := pflB_win_other b nd (i := 0) (by decide) hsz1 (Nat.le_trans (by decide) d.fitsPre) hwc
    have w4 := pflB_win_self b nd hsz1 (by decide) hwp
    exact ((w1.trans w2).trans w3).trans w4
  refine ⟨b, auth, of_decide_eq_true hpos, hlink', eff.auth, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [acct_eq d.present]; exact fd.2.1
  · rw [acct_eq d.present]; exact fd.1
  · rw [acct_eq d.present]; exact fd.2.2
  · rw [acct_eq d.present]; exact dp0
  · rw [acct_eq aFull.present]; exact fa.2.1
  · rw [acct_eq aFull.present]; exact fa.1
  · rw [acct_eq aFull.present]; exact fa.2.2
  · rw [acct_eq aFull.present]; exact ap0
  · rw [acct_eq d.present]; exact d.present
  · rw [acct_eq aFull.present]; exact aFull.present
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
  · have hp1 : c.accts (b.key 1) = some (b.acct 1) := by rw [acct_eq aFull.present]; exact aFull.present
    exact pflB_legs b nd eff.srcSize eff.dstSize frameAll hsz1 hp1 wa win


/-! ## Track C -/

section TrackC

/-- Track C: portfolio legs (`data[144, total)`) are untouched by the Op 7 write sequence
    (capital header field, DEX field writes, general SPL transfer footprint). -/
private theorem wcC_legs_mem (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {i src dst : Fin 7} (hi0 : i ≠ 0) (his : i ≠ src) (hid : i ≠ dst)
    (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    (hFit : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size)
    {fresh sp sp2 post : SvmState} {off : UInt64}
    (hoff : off.toNat + 8 ≤ PortfolioHeader.size.toNat)
    (prep : MemStackOr b.sPre fresh (b.inDirtyDataSlots []))
    (hcap : StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] fresh sp)
    (hdex : MemStackOr sp sp2 (b.inDirtyDataSlots [0]))
    (hfr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → post.mem x = sp2.mem x) :
    ∀ k : Nat, PortfolioHeader.size.toNat ≤ k → k < portfolioLayout.totalSize.toNat →
      post.mem (b.dataPtr i.val + UInt64.ofNat k) = b.sPre.mem (b.dataPtr i.val + UInt64.ofNat k) := by
  intro k hk1 hk2
  obtain ⟨hLo, hB, -⟩ := b.slot_info (nd i)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hp : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
    unfold TxSlotBundle.dataPtr; exact hPD
  have hx : (b.dataPtr i.val + UInt64.ofNat k).toNat = (b.dataPtr i.val).toNat + k :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hxlo : ACC_MEM_LO.toNat ≤ (b.dataPtr i.val + UInt64.ofNat k).toNat := by omega
  have e4 : fresh.mem (b.dataPtr i.val + UInt64.ofNat k) = b.sPre.mem (b.dataPtr i.val + UInt64.ofNat k) :=
    prep _ (fun he => he.elim (fun hs => by omega) (fun ⟨j, hj, _⟩ => absurd hj List.not_mem_nil))
  have e3 : sp.mem (b.dataPtr i.val + UInt64.ofNat k) = fresh.mem (b.dataPtr i.val + UInt64.ofNat k) :=
    hcap _ (fun he => he.elim (fun hs => by omega) (fun ⟨f, hf, hIn⟩ => by
      cases List.mem_singleton.mp hf
      unfold inFieldSpan inSpan at hIn
      dsimp only at hIn
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [span_add _ _ (by omega), h8] at hIn
      omega))
  have e2 : sp2.mem (b.dataPtr i.val + UInt64.ofNat k) = sp.mem (b.dataPtr i.val + UInt64.ofNat k) :=
    hdex _ (fun he => he.elim (fun hs => by omega) (fun ⟨j, hj, hnd, hIn⟩ => by
      have hj0 : j = 0 := Fin.ext (by simpa using hj)
      subst hj0
      obtain ⟨-, hBj, -⟩ := b.slot_info hnd
      have hPDj := dataPtr_toNat_of_lt (a := b.slotPtr (0 : Fin 7).val) (by omega)
      have hpj : (b.dataPtr (0 : Fin 7).val).toNat = (b.slotPtr (0 : Fin 7).val).toNat + 88 := by
        unfold TxSlotBundle.dataPtr; exact hPDj
      unfold inSpanNat at hIn
      have hd := slots_disj b nd hi0
      omega))
  have e1 : post.mem (b.dataPtr i.val + UInt64.ofNat k) = sp2.mem (b.dataPtr i.val + UInt64.ofNat k) :=
    hfr _ hxlo (fun hF => by
      have hxl : (b.slotPtr i.val).toNat + 88 ≤ (b.dataPtr i.val + UInt64.ofNat k).toNat := by omega
      rcases footGen_fb b nd src dst hF with h1 | h2
      · have h3 := fb_sub_full b hS h1
        have h4 := slots_disj b nd his
        unfold FB at h1
        omega
      · have h3 := fb_sub_full b hD h2
        have h4 := slots_disj b nd hid
        unfold FB at h2
        omega)
  rw [e1, e2, e3, e4]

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
    (hFit : portfolioLayout.totalSize.toNat ≤ (b.acct 1).data.size)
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
    PostGen (svm_codec PortfolioHeader) b 5 3 4 amount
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
  have f2 := FrameGen.ofData (src := (5 : Fin 7)) (dst := (3 : Fin 7)) (AccountFrame.ofWrites fw)
  have f3 : FrameGen b 5 3 [] _ post := FrameGen.ofXfer eff.frame
  have frameAll : FrameGen b 5 3 [0, 1] b.sPre post :=
    (f2.trans f3).permute (by
      intro n hn; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hn ⊢; omega)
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
    rw [acct_eq d.present]
    have h2 : Dex.readBytes d.acct.data = Dex.read b.sPre (b.dataPtr 0) := dp0
    rw [h2]; exact h1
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
  · -- legs are untouched: header-only change plus untouched trailing bytes
    have hH := hdr_gen b nd eff.srcSize eff.dstSize frameAll 1
    obtain ⟨a', hc, -, -, -, hb, -⟩ := b.commitTx_dirty_readback post (nd 1) a.present a.writable
      (fun x hx => hH x (Or.inl hx)) (fun x hx => hH x (Or.inr hx))
    refine ⟨a', hc, fun j hj => ?_⟩
    have hmem := wcC_legs_mem b nd (i := 1) (src := 5) (dst := 3) (by decide) (by decide) (by decide)
      eff.srcSize eff.dstSize hFit (sp := sp) (by decide)
      prep hpRun.2 fdv eff.frame
    refine wcC_legs_of_bytes (a := b.acct 1) ?_ hj
    intro k hk1 hk2
    have hI := b.slot_info (nd 1)
    have hA : b.acct 1 = a.acct := acct_eq a.present
    have hFit' : portfolioLayout.totalSize.toNat ≤ a.acct.data.size := hA ▸ hFit
    have e1 := hb k (by omega)
    have e2 := hI.2.2.2.2.2.2.2.2.2 k (by omega)
    rw [e1, ← e2]
    exact hmem k hk1 hk2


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
  pure_step h with requireKeyEq_ok_iff .. as _hLink
  pure_step h with requireKeyEq_ok_iff .. as _hOwner
  check_transfer h b nd sig vaultSlots as auth
  replace h := bind_loadU64_ok h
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
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨⟩, s1, h1, h⟩
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨⟩, s2, h2, h⟩
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨⟩, s3, h3, h⟩
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨⟩, s4, h4, h⟩
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨⟩, s5, h5, h⟩
  have hes := context_writes (s := clk) (pidPtr := b.progIdPtr) (start := start) (count := count)
    h1 h2 h3 h4 h5
  rw [hes] at h
  peel h as ignored fresh hFresh
  cases ignored
  have ⟨ff, _⟩ := all_fresh (f := b.dataPtr 1) (ctx := contextPtr) (i := 0)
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
  have hFit : portfolioLayout.totalSize.toNat ≤ (b.acct 1).data.size := by
    rw [acct_eq aFull.present]; exact aFull.fits
  obtain ⟨hcap, _, hpda, hleV, hpost, hlegs⟩ := wcC_tail b nd d a hFit auth
    (amount := byteArrayReadU64 ix 1) prep
    (by rw [ff.cpi.trans hClkCpi]; exact hPol) hCallerF (by omega) (by omega) h
  have dp0 := codec_pre (svm_codec Dex) b (nd 0) d.present d.span d.fits
  have ap0 := codec_pre (svm_codec PortfolioHeader) b (nd 1) a.present a.span a.fits
  refine ⟨b, auth, of_decide_eq_true hpos, hcap, hpda, hleV,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpost, hlegs⟩
  · rw [acct_eq d.present]; exact fd.2.1
  · rw [acct_eq d.present]; exact fd.1
  · rw [acct_eq d.present]; exact fd.2.2
  · rw [acct_eq d.present]; exact dp0
  · rw [acct_eq a.present]; exact fa.2.1
  · rw [acct_eq a.present]; exact fa.1
  · rw [acct_eq a.present]; exact fa.2.2
  · rw [acct_eq a.present]; exact ap0
  · rw [acct_eq d.present]; exact d.present
  · rw [acct_eq a.present]; exact a.present

end TrackC

end Percolator.Verify.TypedVaultSpecs
