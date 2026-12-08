/-
  Percolator.Verify.SvmProofKit — Shared low-level SVM memory, slot-geometry,
  CPI-handler preservation, and Op 23 setup/frame proof primitives.
  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import Percolator.Verify.KernelSpecs

namespace Percolator.Verify.SvmProofKit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs

/-! ### 1. Arithmetic, Spans, Memory Agreement, & Store/Bind Step Lemmas -/

theorem ite_sol_cases {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α} {s s' : SvmState} {r : α}
    (h : (if c then a else b) s = .ok r s') : a s = .ok r s' ∨ b s = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · exact Or.inl h
  · exact Or.inr h

theorem ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj

theorem spansDisjoint_elim {a la b lb x : UInt64} (hd : spansDisjoint a la b lb) (ha : inSpan a la x) (hb : inSpan b lb x) : False := by
  unfold spansDisjoint inSpan at *; omega

theorem pfl_hdrValid {fData : Ptr} (hf : PflPtrValid fData) : SpanValid fData PflOff.headerSize :=
  ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩

theorem readU32_eq_of_mem_eq {s1 s2 : SvmState} {p : Ptr}
    (h : ∀ k : Nat, k < 4 → s1.mem (p + UInt64.ofNat k) = s2.mem (p + UInt64.ofNat k)) : s1.readU32 p = s2.readU32 p := by
  have h0 : s1.mem p = s2.mem p := (by simpa [u64_add_0] using h 0 (by decide)); have h1 : s1.mem (p + 1) = s2.mem (p + 1) := h 1 (by decide); have h2 : s1.mem (p + 2) = s2.mem (p + 2) := h 2 (by decide); have h3 : s1.mem (p + 3) = s2.mem (p + 3) := h 3 (by decide)
  unfold SvmState.readU32; rw [h0, h1, h2, h3]

theorem readU64_eq_of_mem_eq {s1 s2 : SvmState} {p : Ptr}
    (h : ∀ k : Nat, k < 8 → s1.mem (p + UInt64.ofNat k) = s2.mem (p + UInt64.ofNat k)) : s1.readU64 p = s2.readU64 p := by
  have hLo := readU32_eq_of_mem_eq fun k hk => h k (by omega)
  have hHi := readU32_eq_of_mem_eq (s1 := s1) (s2 := s2) (p := p + 4) fun k hk => by
    have he : p + 4 + UInt64.ofNat k = p + UInt64.ofNat (4 + k) := by rw [u64_add_assoc]; congr 1; rcases k with _ | _ | _ | _ | _ <;> first | rfl | omega
    rw [he]; exact h (4 + k) (by omega)
  unfold SvmState.readU64; rw [hLo, hHi]

theorem bind_storeU64_ok {α : Type} {p off v : UInt64} {f : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h : (storeU64 p off v >>= f) s = .ok r s') : f () (s.writeU64 (p + off) v) = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hw, h⟩; rw [storeU64_ok_iff] at hw; subst s1; exact h

theorem bind_storeU8_ok {α : Type} {p off : UInt64} {v : UInt8} {f : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h : (storeU8 p off v >>= f) s = .ok r s') : f () (s.writeU8 (p + off) v) = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hw, h⟩; rw [storeU8_ok_iff] at hw; subst s1; exact h

theorem bind_rawLoadU8_ok {α : Type} {p : Ptr} {k : UInt8 → SolanaM α} {s s' : SvmState} {r : α}
    (h : (rawLoadU8 p >>= k) s = .ok r s') : k (s.mem p) s = .ok r s' := h

theorem storeU64_step {st st' : SvmState} {p o v : UInt64} (hNW : (p + o).toNat + 8 ≤ 2 ^ 64) (h : storeU64 p o v st = .ok () st') :
    st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧ st'.callerProgramId = st.callerProgramId ∧
    st'.readU64 (p + o) = v ∧ (∀ x : UInt64, x.toNat < (p + o).toNat ∨ (p + o).toNat + 8 ≤ x.toNat → st'.mem x = st.mem x) := by
  rw [storeU64_ok_iff] at h; subst st'
  exact ⟨rfl, rfl, rfl, SvmState.readU64_writeU64_same _ _ _, fun x hx => mem_writeU64_outside_span _ _ x _ hNW (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)⟩

theorem storeU8_step {st st' : SvmState} {p o : UInt64} {v : UInt8} (h : storeU8 p o v st = .ok () st') :
    st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧ st'.callerProgramId = st.callerProgramId ∧
    st'.mem (p + o) = v ∧ (∀ x : UInt64, x.toNat ≠ (p + o).toNat → st'.mem x = st.mem x) := by
  rw [storeU8_ok_iff] at h; subst st'
  exact ⟨rfl, rfl, rfl, mem_writeU8_same _ _ _, fun x hx => mem_writeU8_ne _ _ x _ (fun hEq => hx (congrArg UInt64.toNat hEq))⟩

theorem storeU64_bind_step {st st' : SvmState} {p o v : UInt64} {α : Type} {k : Unit → SolanaM α} {r : α}
    (hNW : (p + o).toNat + 8 ≤ 2 ^ 64) (h : (storeU64 p o v >>= k) st = .ok r st') :
    ∃ s1, k () s1 = .ok r st' ∧ s1.stackSp = st.stackSp ∧ s1.cpiHandler = st.cpiHandler ∧
      s1.callerProgramId = st.callerProgramId ∧ s1.readU64 (p + o) = v ∧ (∀ x : UInt64, ¬ inSpanNat (p + o) 8 x → s1.mem x = st.mem x) := by
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, hw, hk⟩; have ⟨sp, cp, id, rd, fr⟩ := storeU64_step hNW hw
  exact ⟨s1, hk, sp, cp, id, rd, fun x hx => fr x (by unfold inSpanNat at hx; omega)⟩

theorem storeU8_bind_step {st st' : SvmState} {p o : UInt64} {v : UInt8} {α : Type} {k : Unit → SolanaM α} {r : α}
    (h : (storeU8 p o v >>= k) st = .ok r st') :
    ∃ s1, k () s1 = .ok r st' ∧ s1.stackSp = st.stackSp ∧ s1.cpiHandler = st.cpiHandler ∧
      s1.callerProgramId = st.callerProgramId ∧ s1.mem (p + o) = v ∧ (∀ x : UInt64, x ≠ p + o → s1.mem x = st.mem x) := by
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, hw, hk⟩; have ⟨sp, cp, id, rd, fr⟩ := storeU8_step hw
  exact ⟨s1, hk, sp, cp, id, rd, fun x hx => fr x (fun hEq => hx (UInt64.toNat_inj.mp hEq))⟩

/-! ### 2. `serializeTxWithCpi` & `AgaveTxBounds` Slot Geometry & `getClockSlot` -/

theorem serializeTxWithCpi_readU8 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) : (serializeTxWithCpi c metas signers ix progId hCpi).readU8 p = (serializeTx c metas signers ix progId).readU8 p := by simp [SvmState.readU8, serializeTxWithCpi_mem]
theorem serializeTxWithCpi_readU16 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) : (serializeTxWithCpi c metas signers ix progId hCpi).readU16 p = (serializeTx c metas signers ix progId).readU16 p := by simp [SvmState.readU16, serializeTxWithCpi_mem]
theorem serializeTxWithCpi_readU32 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) : (serializeTxWithCpi c metas signers ix progId hCpi).readU32 p = (serializeTx c metas signers ix progId).readU32 p := by simp [SvmState.readU32, serializeTxWithCpi_mem]
theorem serializeTxWithCpi_readU64 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) : (serializeTxWithCpi c metas signers ix progId hCpi).readU64 p = (serializeTx c metas signers ix progId).readU64 p := by simp [SvmState.readU64, SvmState.readU32, serializeTxWithCpi_mem]
theorem serializeTxWithCpi_readPubkey (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) : readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) p = readPubkey (serializeTx c metas signers ix progId) p := by simp [readPubkey, SvmState.readU64, SvmState.readU32, serializeTxWithCpi_mem]
theorem serializeTxWithCpi_accOwner (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (acc : AccountView) : accOwner (serializeTxWithCpi c metas signers ix progId hCpi) acc = accOwner (serializeTx c metas signers ix progId) acc := serializeTxWithCpi_readPubkey c metas signers ix progId hCpi (AccountView.ownerPtr acc)

theorem txSlot_legOff_eq {fData : Ptr} (hf : PflPtrValid fData) {j : Nat} (hj : j < 8) {o : UInt64} (ho : o.toNat < 104) :
    Program.legPtrAt fData (UInt64.ofNat j) + o = fData + UInt64.ofNat (legOffNat j + o.toNat) := by
  have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
  have hf2 : fData.toNat + 976 < 2 ^ 64 := by have := hf.2; have : PflOff.size.toNat = 976 := rfl; omega
  have hLp : (Program.legPtrAt fData (UInt64.ofNat j)).toNat = fData.toNat + 144 + j * 104 := by
    have h := legPtrAt_toNat hf (ofNat_lt8 hj); rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
  apply UInt64.toNat_inj.mp; rw [u64_add_toNat_noWrap (by omega), hLp, u64_add_ofNat_toNat_noWrap (by unfold legOffNat; rw [hHdr, hStr]; omega)]
  unfold legOffNat; rw [hHdr, hStr]; omega

theorem validSlot_nonDup_bounds {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) {idx : Nat} (hi : idx < specs.length) (hnd : (specs[idx]'hi).isDup = false) :
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs idx).toNat ∧ s.readU64 (accPtr ACC_MEM_LO specs idx + ABI.accDataLenOffset) = (specs[idx]'hi).dataLen ∧
    (accPtr ACC_MEM_LO specs idx).toNat + 88 + (specs[idx]'hi).dataLen.toNat + 10240 < 2 ^ 64 := by
  have hV := hv.slotsValid idx hi; unfold ValidAccSlot at hV; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hV
  have hpk := hv.accPtr_toNat (Nat.le_of_lt hi); have hNoW := hv.noWrap; unfold totalAccsBytes at hNoW
  have hSucc : accOffsetNat specs (idx + 1) = accOffsetNat specs idx + (specs[idx]'hi).stride.toNat := accOffsetNat_succ hi
  have hMono : accOffsetNat specs (idx + 1) ≤ accOffsetNat specs specs.length := accOffsetNat_mono (Nat.succ_le_of_lt hi) (Nat.le_refl specs.length)
  have hBnd := accStride_bounds (specs[idx]'hi).dataLen hV.2.2.2.2.2.2.2.2
  have hStr : (specs[idx]'hi).stride = ((specs[idx]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by unfold SerializedAccSpec.stride; simp [hnd]
  rw [hStr] at hSucc; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; exact ⟨by have := hv.aboveAccLo; omega, hV.2.2.2.2.2.2.2.1, by omega⟩

theorem liveKind_of_slot_check {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {exactLen : UInt64} {magic : UInt32} (hLenGe4 : 4 ≤ exactLen.toNat)
    (hOwn : accOwner (serializeTxWithCpi c metas signers ix progId hCpi) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = progId)
    (hLen : (serializeTxWithCpi c metas signers ix progId hCpi).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = exactLen)
    (hMag : (serializeTxWithCpi c metas signers ix progId hCpi).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 0) = magic) :
    ∃ a, c.accts (metas[j]'hj).key = some a ∧ a.owner = progId ∧ a.data.size = exactLen.toNat ∧ acctMagic a = magic := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hMod : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size).toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 (metas[j]'hj) (List.getElem_mem hj)))]
  have hLen' := hLen; rw [serializeTxWithCpi_readU64, hI.2.2.2.2.2.2.1] at hLen'
  have hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = exactLen.toNat := by rw [← hMod]; exact congrArg UInt64.toNat hLen'
  cases hSome : c.accts (metas[j]'hj).key with
  | none => exfalso; have : (c.acctOrEmpty (metas[j]'hj).key).data.size = 0 := (by unfold Chain.acctOrEmpty; rw [hSome]; rfl); omega
  | some a =>
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hSome]
    have hOwnEq : a.owner = progId := by rw [serializeTxWithCpi_accOwner] at hOwn; unfold accOwner at hOwn; rw [hI.2.2.2.2.1, hOr] at hOwn; exact hOwn
    have hMagEq : acctMagic a = magic := by have hR := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd (off := 0) (by rw [hSz]; omega); rw [hOr] at hR; rw [serializeTxWithCpi_readU32] at hMag; exact hR.symm.trans hMag
    exact ⟨a, rfl, hOwnEq, by rw [← hOr, hSz], hMagEq⟩

theorem getClockSlot_min_spec {s sClk : SvmState} {curSlot : UInt64} (hSpLo : 41 ≤ s.stackSp.toNat) (_hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.getClockSlot s = .ok curSlot sClk) :
    sClk.stackSp = s.stackSp - 40 ∧ sClk.cpiHandler = s.cpiHandler ∧ ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = s.mem x := by
  have hL : LeanSVM.getClockSlot s = .ok curSlot sClk := by unfold Program.getClockSlot at h; unfold LeanSVM.getClockSlot LeanSVM.getClock; simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at h ⊢; exact h
  have h40 : (40 : UInt64).toNat = 40 := rfl; have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  have hNZ : s.stackSp - 40 ≠ 0 := fun h0 => by have := congrArg UInt64.toNat h0; rw [hSub] at this; have : (0 : UInt64).toNat = 0 := rfl; omega
  have ⟨_, hSp', hMem'⟩ := getClockSlot_ok_spec curSlot s sClk (by omega) hNZ hL
  have hCpi : sClk.cpiHandler = s.cpiHandler := by
    unfold LeanSVM.getClockSlot at hL; simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff] at hL
    rcases hL with ⟨buf, s1, ⟨hbuf, rfl⟩, rc, s2, hclk, _, s3, ⟨_, rfl⟩, _, rfl⟩
    rw [show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 by decide] at hbuf; subst hbuf; unfold getClock sysGetClock at hclk; simp only [beq_iff_eq, hNZ, ↓reduceIte] at hclk; cases hclk; rfl
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact ⟨hSp', hCpi, fun x hx => hMem' x fun hin => by unfold inSpan at hin; have h40 : (40 : UInt64).toNat = 40 := rfl; omega⟩

theorem prog_getClockSlot_full {r : UInt64} {s s' : SvmState} (hSp : s.stackSp = STACK_MEM_HI) (h : Program.getClockSlot s = .ok r s') :
    s'.stackSp = STACK_MEM_HI - 40 ∧ s'.cpiHandler = s.cpiHandler ∧ ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  have ⟨h1, h2, h3⟩ := getClockSlot_min_spec (by rw [hSp]; decide) (by rw [hSp]; exact Nat.le_refl _) h; exact ⟨by rw [h1, hSp], h2, h3⟩

/-! ### 3. `SvmCpiPres` (`cpiHandler` Preservation) & `settleAndRefreshLeg_cpiHandler` -/

def SvmCpiPres {α : Type} (m : SolanaM α) : Prop := ∀ s r s', m s = .ok r s' → s'.cpiHandler = s.cpiHandler
theorem SvmCpiPres.of_pm {α} {m : SolanaM α} (hp : PreservesMeta m) : SvmCpiPres m := fun s r s' h => (hp s r s' h).2.2.2.2.2.2.2
theorem SvmCpiPres.pure {α} (a : α) : SvmCpiPres (Pure.pure a) := fun _ _ _ h => by cases h; rfl
theorem SvmCpiPres.of_pureM {α} {m : SolanaM α} (hp : PureM m) : SvmCpiPres m := fun s r s' h => by rw [hp s r s' h]
theorem SvmCpiPres.bind {α β} {m : SolanaM α} {f : α → SolanaM β} (hm : SvmCpiPres m) (hf : ∀ a, SvmCpiPres (f a)) : SvmCpiPres (m >>= f) :=
  fun s b s' h => by rcases (bind_ok_iff ..).mp h with ⟨a, _, h1, h2⟩; exact (hf a _ _ _ h2).trans (hm _ _ _ h1)
theorem SvmCpiPres.ite {α} (p : Prop) [Decidable p] {a b : SolanaM α} (ha : SvmCpiPres a) (hb : SvmCpiPres b) : SvmCpiPres (if p then a else b) := by split <;> assumption
theorem SvmCpiPres.dite {α} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬p → SolanaM α} (ha : ∀ h, SvmCpiPres (a h)) (hb : ∀ h, SvmCpiPres (b h)) : SvmCpiPres (if h : p then a h else b h) := by split; exact ha ‹_›; exact hb ‹_›
theorem SvmCpiPres.st64 (p o v : UInt64) : SvmCpiPres (storeU64 p o v) := fun _ _ _ h => by cases h; rfl
theorem SvmCpiPres.st8 (p o : UInt64) (v : UInt8) : SvmCpiPres (storeU8 p o v) := fun _ _ _ h => by cases h; rfl
theorem SvmCpiPres.dlen (a : AccountView) : SvmCpiPres (AccountView.dataLen a) := fun _ _ _ h => by unfold AccountView.dataLen rawLoadU64 at h; cases h; rfl
theorem SvmCpiPres.ld64 (p o : UInt64) : SvmCpiPres (loadU64 p o) := SvmCpiPres.of_pureM (PureM.loadU64 p o)
theorem SvmCpiPres.ld32 (p o : UInt64) : SvmCpiPres (loadU32 p o) := SvmCpiPres.of_pureM (PureM.loadU32 p o)
theorem SvmCpiPres.ld16 (p o : UInt64) : SvmCpiPres (loadU16 p o) := SvmCpiPres.of_pureM (PureM.loadU16 p o)
theorem SvmCpiPres.ld8 (p o : UInt64) : SvmCpiPres (loadU8 p o) := SvmCpiPres.of_pureM (PureM.loadU8 p o)
theorem SvmCpiPres.req (c : Bool) (e : UInt64) : SvmCpiPres (SolanaM.require c e) := SvmCpiPres.of_pureM (PureM.require c e)
theorem SvmCpiPres.ca (a b : UInt64) : SvmCpiPres (checkedAdd64 a b) := SvmCpiPres.of_pureM (PureM.checkedAdd64 a b)
theorem SvmCpiPres.cs (a b : UInt64) : SvmCpiPres (checkedSub64 a b) := SvmCpiPres.of_pureM (PureM.checkedSub64 a b)
theorem SvmCpiPres.md (a b d : UInt64) : SvmCpiPres (Math.mulDiv64 a b d) := SvmCpiPres.of_pm (MathSpecs.mulDiv64_preservesMeta a b d)
theorem SvmCpiPres.mdc (a b d : UInt64) : SvmCpiPres (Math.mulDiv64Ceil a b d) := SvmCpiPres.of_pm (MathSpecs.mulDiv64Ceil_preservesMeta a b d)
theorem SvmCpiPres.add64 (b o d : UInt64) : SvmCpiPres (Program.addU64At b o d) := SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ca _ _) fun _ => SvmCpiPres.st64 _ _ _
theorem SvmCpiPres.sub64 (b o d : UInt64) : SvmCpiPres (Program.subU64At b o d) := SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.cs _ _) fun _ => SvmCpiPres.st64 _ _ _
theorem SvmCpiPres.cmf (e m b f : UInt64) : SvmCpiPres (Program.computeMarginWithFloor e m b f) := SvmCpiPres.ite _ (SvmCpiPres.pure _) <| SvmCpiPres.bind (SvmCpiPres.ite _ (SvmCpiPres.pure _) (SvmCpiPres.bind (SvmCpiPres.mdc _ _ _) fun _ => SvmCpiPres.mdc _ _ _)) fun _ => SvmCpiPres.pure _
theorem SvmCpiPres.mulSat (a b d : UInt64) : SvmCpiPres (Program.mulDiv64Sat a b d) := SvmCpiPres.ite _ (SvmCpiPres.pure _) (SvmCpiPres.md _ _ _)
theorem SvmCpiPres.mulCeilSat (a b d : UInt64) : SvmCpiPres (Program.mulDiv64CeilSat a b d) := SvmCpiPres.ite _ (SvmCpiPres.pure _) <| SvmCpiPres.bind (SvmCpiPres.md _ _ _) fun _ => SvmCpiPres.ite _ (SvmCpiPres.pure _) (SvmCpiPres.ite _ (SvmCpiPres.ite _ (SvmCpiPres.pure _) (SvmCpiPres.pure _)) (SvmCpiPres.ite _ (SvmCpiPres.pure _) (SvmCpiPres.pure _)))

theorem getClockSlot_cpiHandler {curSlot : UInt64} {s s' : SvmState} (h : Program.getClockSlot s = .ok curSlot s') : s'.cpiHandler = s.cpiHandler := by
  unfold Program.getClockSlot at h; rcases (bind_ok_iff ..).mp h with ⟨_, _, hAl, h⟩; rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨_, rfl⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, _, hSys, h⟩; rcases bind_require_ok h with ⟨_, hLd⟩; rw [loadU64_ok_iff] at hLd; rcases hLd with ⟨_, rfl⟩
  unfold sysGetClock at hSys; split at hSys <;> cases hSys <;> rfl

theorem settleAndRefreshLeg_cpiHandler (dData mData fData slotIdx curSlot sf : UInt64) (allowBankrupt : Bool) (s s' : SvmState)
    (h : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') : s'.cpiHandler = s.cpiHandler := by
  have hSync : SvmCpiPres (Program.syncLegMargins mData fData slotIdx curSlot) := by
    unfold Program.syncLegMargins Program.legEffectiveQty
    exact SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ld8 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.bind (SvmCpiPres.ld8 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.ite _ (SvmCpiPres.pure _) (SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.md _ _ _)) fun _ => SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.cmf _ _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.cmf _ _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ca _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ca _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.st64 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.st64 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.st64 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.st64 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.st64 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.st8 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.st8 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.ite _ (SvmCpiPres.bind (SvmCpiPres.st64 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.sub64 _ _ _) fun _ => SvmCpiPres.add64 _ _ _) (SvmCpiPres.ite _ (SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.ite _ (SvmCpiPres.bind (SvmCpiPres.st64 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.add64 _ _ _) fun _ => SvmCpiPres.st64 _ _ _) (SvmCpiPres.pure _)) (SvmCpiPres.pure _))
  have hCr : ∀ a, SvmCpiPres (Program.creditMarketFromLoser dData mData a) := fun a st r st' hr => by
    unfold Program.creditMarketFromLoser at hr; have hr := bind_loadU64_ok hr; dsimp only at hr
    have hA : ∀ s1 : SvmState, (let toR := a - (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted)); if toR > 0 then do Program.addU64At mData MktOff.realizedPool toR; Program.addU64At dData DexOff.totalResidual toR else pure ()) s1 = .ok r st' → st'.cpiHandler = s1.cpiHandler := fun _ ha => by dsimp only at ha; rcases ite_sol_cases ha with h1 | h0; rcases (bind_ok_iff ..).mp h1 with ⟨_, _, h1, h2⟩; exact (SvmCpiPres.add64 _ _ _ _ _ _ h2).trans (SvmCpiPres.add64 _ _ _ _ _ _ h1); rw [pure_ok_iff] at h0; rw [h0.2]
    rcases ite_sol_cases hr with hR | hNR; rcases (bind_ok_iff ..).mp hR with ⟨_, _, h1, hR⟩; rcases (bind_ok_iff ..).mp hR with ⟨_, _, h2, hR⟩; rcases (bind_ok_iff ..).mp hR with ⟨_, _, h3, hR⟩; rcases (bind_ok_iff ..).mp (bind_loadU64_ok hR) with ⟨_, s4, h4, ha⟩; exact (hA s4 ha).trans ((SvmCpiPres.st64 _ _ _ _ _ _ h4).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h3).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h2).trans (SvmCpiPres.sub64 _ _ _ _ _ _ h1)))); exact hA st hNR
  have hWo : ∀ u, SvmCpiPres (Program.writeOffShortfall dData mData u allowBankrupt) := fun u st r st' hr => by
    unfold Program.writeOffShortfall at hr; rcases ite_sol_cases hr with h0 | h1; rw [pure_ok_iff] at h0; rw [h0.2]; dsimp only at h1; rcases ite_sol_cases h1 with hF | hOk; rcases (bind_ok_iff ..).mp hF with ⟨_, _, hf, _⟩; exact False.elim (by cases hf); have hb := bind_loadU64_ok hOk; rcases ite_sol_cases hb with hc | hnc
    · rcases (bind_ok_iff ..).mp hc with ⟨_, _, ha, hc⟩; rcases (bind_ok_iff ..).mp hc with ⟨_, _, hb2, hc⟩; rcases (bind_ok_iff ..).mp (bind_loadU64_ok hc) with ⟨_, _, hc2, hc⟩; rcases (bind_ok_iff ..).mp hc with ⟨_, _, hd, hP⟩; rw [pure_ok_iff] at hP; rw [hP.2]; exact (hCr _ _ _ _ hd).trans ((SvmCpiPres.st64 _ _ _ _ _ _ hc2).trans ((SvmCpiPres.sub64 _ _ _ _ _ _ hb2).trans (SvmCpiPres.sub64 _ _ _ _ _ _ ha)))
    · rw [pure_ok_iff] at hnc; rw [hnc.2]
  have hFw : ∀ lp pp loss, SvmCpiPres (Program.settleFirewallLoss dData mData fData lp pp loss allowBankrupt) := fun lp pp loss st r st' hr => by
    unfold Program.settleFirewallLoss at hr; dsimp only at hr
    have hK3 : ∀ (pp1 capDeb sf' : UInt64) (s3 : SvmState), (if capDeb > 0 then (do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb; pure (pp1, sf')) else pure (pp1, sf')) s3 = .ok r st' → st'.cpiHandler = s3.cpiHandler := fun _ _ _ _ h3 => by rcases ite_sol_cases h3 with ha | hb; rcases (bind_ok_iff ..).mp ha with ⟨_, _, h1, ha⟩; rcases (bind_ok_iff ..).mp ha with ⟨_, _, h2, hP⟩; rw [pure_ok_iff] at hP; rw [hP.2]; exact (hCr _ _ _ _ h2).trans (SvmCpiPres.sub64 _ _ _ _ _ _ h1); rw [pure_ok_iff] at hb; rw [hb.2]
    have hK2 : ∀ (pp1 freeDeb rem2 legLock : UInt64) (s2 : SvmState), (let lockDeb := if rem2 < legLock then rem2 else legLock; (do
        if lockDeb > 0 then
          storeU64 lp LegOff.lockedMm (legLock - lockDeb)
          Program.subU64At fData PflOff.totalLockedMm lockDeb
        let sf ← Program.writeOffShortfall dData mData (rem2 - lockDeb) allowBankrupt; let capDeb := freeDeb + lockDeb
        if capDeb > 0 then
          Program.subU64At dData DexOff.totalCapital capDeb
          Program.creditMarketFromLoser dData mData capDeb
        pure (pp1, sf))) s2 = .ok r st' → st'.cpiHandler = s2.cpiHandler := fun pp1 freeDeb rem2 legLock s2 h2 => by
      dsimp only at h2
      have hAL : ∃ s3 : SvmState, s3.cpiHandler = s2.cpiHandler ∧ (do
          let sf ← Program.writeOffShortfall dData mData (rem2 - (if rem2 < legLock then rem2 else legLock)) allowBankrupt; let capDeb := freeDeb + (if rem2 < legLock then rem2 else legLock)
          if capDeb > 0 then
            Program.subU64At dData DexOff.totalCapital capDeb
            Program.creditMarketFromLoser dData mData capDeb
          pure (pp1, sf)) s3 = .ok r st' := by rcases ite_sol_cases h2 with ha | hb; rcases (bind_ok_iff ..).mp ha with ⟨_, _, h1, ha⟩; rcases (bind_ok_iff ..).mp ha with ⟨_, s3, h2', h3⟩; exact ⟨s3, (SvmCpiPres.sub64 _ _ _ _ _ _ h2').trans (SvmCpiPres.st64 _ _ _ _ _ _ h1), h3⟩; exact ⟨s2, rfl, hb⟩
      rcases hAL with ⟨s3, hC3, h3⟩; rcases (bind_ok_iff ..).mp h3 with ⟨sf', s4, hWos, hK⟩; exact (hK3 pp1 _ sf' s4 hK).trans ((hWo _ _ _ _ hWos).trans hC3)
    have hS1 : ∃ (pp1 freeDeb rem2 : UInt64) (s1 : SvmState), s1.cpiHandler = st.cpiHandler ∧ (do
        if freeDeb > 0 then storeU64 fData PflOff.capital (s1.readU64 (fData + PflOff.capital) - freeDeb)
        let legLock ← loadU64 lp LegOff.lockedMm; let lockDeb := if rem2 < legLock then rem2 else legLock
        if lockDeb > 0 then
          storeU64 lp LegOff.lockedMm (legLock - lockDeb)
          Program.subU64At fData PflOff.totalLockedMm lockDeb
        let sf ← Program.writeOffShortfall dData mData (rem2 - lockDeb) allowBankrupt; let capDeb := freeDeb + lockDeb
        if capDeb > 0 then
          Program.subU64At dData DexOff.totalCapital capDeb
          Program.creditMarketFromLoser dData mData capDeb
        pure (pp1, sf)) s1 = .ok r st' := by rcases ite_sol_cases hr with ha | hb; rcases (bind_ok_iff ..).mp ha with ⟨_, s1, h1, ha⟩; exact ⟨_, _, _, s1, SvmCpiPres.sub64 _ _ _ _ _ _ h1, bind_loadU64_ok ha⟩; exact ⟨_, _, _, st, rfl, bind_loadU64_ok hb⟩
    rcases hS1 with ⟨pp1, freeDeb, rem2, s1, hC1, hr1⟩; rcases ite_sol_cases hr1 with ha | hb; rcases (bind_ok_iff ..).mp ha with ⟨_, s2, h1, ha⟩; exact (hK2 pp1 freeDeb rem2 _ s2 (bind_loadU64_ok ha)).trans ((SvmCpiPres.st64 _ _ _ _ _ _ h1).trans hC1); exact (hK2 pp1 freeDeb rem2 _ s1 (bind_loadU64_ok hb)).trans hC1
  have hRf : ∀ pp rp tp av, SvmCpiPres (Program.realizeFrontedPnl dData mData fData pp rp tp av) := fun _ _ _ _ st r st' hr => by
    unfold Program.realizeFrontedPnl at hr; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hr with ⟨_, _, hr⟩; rcases ite_sol_cases hr with hDo | hRet
    · rcases ite_sol_cases hDo with hS | hN
      · rcases (bind_ok_iff ..).mp hS with ⟨_, _, h1, hS⟩; rcases (bind_ok_iff ..).mp hS with ⟨_, _, h2, hS⟩; rcases ite_sol_cases hS with hI | hN2
        · rcases (bind_ok_iff ..).mp hI with ⟨_, _, h3, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h4, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h5, hI⟩; have hI := bind_loadU64_ok hI; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h6, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h7, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h8, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h9, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact (SvmCpiPres.sub64 _ _ _ _ _ _ h9).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h8).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h7).trans ((SvmCpiPres.st64 _ _ _ _ _ _ h6).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h5).trans ((SvmCpiPres.sub64 _ _ _ _ _ _ h4).trans ((SvmCpiPres.sub64 _ _ _ _ _ _ h3).trans ((SvmCpiPres.sub64 _ _ _ _ _ _ h2).trans (SvmCpiPres.sub64 _ _ _ _ _ _ h1))))))))
        · rcases (bind_ok_iff ..).mp hN2 with ⟨_, _, h7, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h8, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h9, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact (SvmCpiPres.sub64 _ _ _ _ _ _ h9).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h8).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h7).trans ((SvmCpiPres.sub64 _ _ _ _ _ _ h2).trans (SvmCpiPres.sub64 _ _ _ _ _ _ h1))))
      · rcases ite_sol_cases hN with hI | hN2
        · rcases (bind_ok_iff ..).mp hI with ⟨_, _, h3, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h4, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h5, hI⟩; have hI := bind_loadU64_ok hI; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h6, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h7, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h8, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h9, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact (SvmCpiPres.sub64 _ _ _ _ _ _ h9).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h8).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h7).trans ((SvmCpiPres.st64 _ _ _ _ _ _ h6).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h5).trans ((SvmCpiPres.sub64 _ _ _ _ _ _ h4).trans (SvmCpiPres.sub64 _ _ _ _ _ _ h3))))))
        · rcases (bind_ok_iff ..).mp hN2 with ⟨_, _, h7, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h8, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, _, h9, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact (SvmCpiPres.sub64 _ _ _ _ _ _ h9).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h8).trans (SvmCpiPres.add64 _ _ _ _ _ _ h7))
    · rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩; rfl
  have hRw : ∀ pp, SvmCpiPres (Program.realizeWinnerPnl dData mData fData pp) := fun pp st r st' hr => by
    unfold Program.realizeWinnerPnl at hr; rcases ite_sol_cases hr with h0 | h1; rw [pure_ok_iff] at h0; rcases h0 with ⟨_, rfl⟩; rfl
    have h1 := bind_loadU64_ok h1; have h1 := bind_loadU64_ok h1; have h1 := bind_loadU8_ok h1; rcases ite_sol_cases h1 with hNA | hN; rw [pure_ok_iff] at hNA; rcases hNA with ⟨_, rfl⟩; rfl
    rcases ite_sol_cases hN with hF | hFr; rcases (bind_ok_iff ..).mp hF with ⟨_, _, ha, hF⟩; rcases (bind_ok_iff ..).mp hF with ⟨_, _, hb, hF⟩; rcases (bind_ok_iff ..).mp hF with ⟨_, _, hc, hF⟩; rcases (bind_ok_iff ..).mp hF with ⟨_, _, hd, hF⟩; rcases (bind_ok_iff ..).mp hF with ⟨_, _, he, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact (SvmCpiPres.sub64 _ _ _ _ _ _ he).trans ((SvmCpiPres.add64 _ _ _ _ _ _ hd).trans ((SvmCpiPres.add64 _ _ _ _ _ _ hc).trans ((SvmCpiPres.sub64 _ _ _ _ _ _ hb).trans (SvmCpiPres.sub64 _ _ _ _ _ _ ha))))
    have hFr := bind_loadU16_ok hFr; rcases ite_sol_cases hFr with hF2 | hPd
    · have hF2 := bind_loadU64_ok hF2; have hF2 := bind_loadU64_ok hF2; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hF2 with ⟨_, _, hF2⟩; rcases ite_sol_cases hF2 with hP0 | hMd; rw [bind_ok_iff] at hP0; rcases hP0 with ⟨_, _, hP, hRF⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact hRf _ _ _ _ _ _ _ hRF; rw [bind_ok_iff] at hMd; rcases hMd with ⟨_, _, hM, hRF⟩; exact (hRf _ _ _ _ _ _ _ hRF).trans (SvmCpiPres.md _ _ _ _ _ _ hM)
    · rw [pure_ok_iff] at hPd; rcases hPd with ⟨_, rfl⟩; rfl
  have hTail : ∀ pp sh : UInt64, SvmCpiPres (do let pp' ← Program.realizeWinnerPnl dData mData fData pp; storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl pp'; Program.syncLegMargins mData fData slotIdx curSlot; pure sh) := fun _ _ => SvmCpiPres.bind (hRw _) fun _ => SvmCpiPres.bind (SvmCpiPres.st64 _ _ _) fun _ => SvmCpiPres.bind hSync fun _ => SvmCpiPres.pure _
  unfold Program.settleAndRefreshLeg at h; have h := bind_loadU8_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; rcases ite_sol_cases h with hOpen | hSkip
  · have hOpen := bind_loadU64_ok hOpen; have hOpen := bind_loadU64_ok hOpen; dsimp only at hOpen; rcases ite_sol_cases hOpen with hWin | hNW
    · rcases (bind_ok_iff ..).mp hWin with ⟨_, _, hMul, hWin⟩; rcases (bind_ok_iff ..).mp hWin with ⟨_, _, hCg, hWin⟩; rcases (bind_ok_iff ..).mp hWin with ⟨_, _, hStoK, hT⟩; exact (hTail _ 0 _ _ _ hT).trans ((SvmCpiPres.st64 _ _ _ _ _ _ hStoK).trans (((SvmCpiPres.bind (SvmCpiPres.ld64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.st64 _ _ _) fun _ => SvmCpiPres.pure _) _ _ _ hCg).trans (SvmCpiPres.mulSat _ _ _ _ _ _ hMul)))
    · rcases ite_sol_cases hNW with hLoss | hEqK
      · rcases (bind_ok_iff ..).mp hLoss with ⟨_, _, hCeil, hLoss⟩; rcases (bind_ok_iff ..).mp hLoss with ⟨⟨pp', sf'⟩, s2, hF, hLoss⟩; have hAw : ∀ s3 : SvmState, (do storeU64 (Program.legPtrAt fData slotIdx) LegOff.entryK (s.readU64 (mData + if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)); let pp'' ← Program.realizeWinnerPnl dData mData fData pp'; storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl pp''; Program.syncLegMargins mData fData slotIdx curSlot; pure sf') s3 = .ok sf s' → s'.cpiHandler = s3.cpiHandler := fun _ h3 => by rcases (bind_ok_iff ..).mp h3 with ⟨_, _, hStoK, hT⟩; exact (hTail pp' sf' _ _ _ hT).trans (SvmCpiPres.st64 _ _ _ _ _ _ hStoK)
        rcases ite_sol_cases hLoss with hSf | hNoSf; have hSf := bind_loadU8_ok hSf; have hSf := bind_loadU64_ok hSf; rcases ite_sol_cases hSf with hWd | hNoWd; rcases (bind_ok_iff ..).mp hWd with ⟨_, s3, hStoWd, h3⟩; exact (hAw s3 h3).trans ((SvmCpiPres.st8 _ _ _ _ _ _ hStoWd).trans ((hFw _ _ _ _ _ _ hF).trans (SvmCpiPres.mulCeilSat _ _ _ _ _ _ hCeil))); exact (hAw s2 hNoWd).trans ((hFw _ _ _ _ _ _ hF).trans (SvmCpiPres.mulCeilSat _ _ _ _ _ _ hCeil)); exact (hAw s2 hNoSf).trans ((hFw _ _ _ _ _ _ hF).trans (SvmCpiPres.mulCeilSat _ _ _ _ _ _ hCeil))
      · rcases (bind_ok_iff ..).mp hEqK with ⟨_, _, hStoK, hT⟩; exact (hTail _ 0 _ _ _ hT).trans (SvmCpiPres.st64 _ _ _ _ _ _ hStoK)
  · exact hTail _ 0 _ _ _ hSkip

/-! ### 4. Shared Op 23 Footprints, Distinctness Loop, & Agave CPI/Stack Setup -/

def MktTradeMutableFootprint (mData : Ptr) : UInt64 → Prop := fun x =>
  inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨ inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨ inSpan (mData + MktOff.rawBasisLong) 8 x ∨
  inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨ inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (mData + MktOff.rewardAccrued) 8 x ∨ inSpan (mData + MktOff.cumFronted) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x

def DexTradeMutableFootprint (dData : Ptr) : UInt64 → Prop := fun x =>
  inSpan (dData + DexOff.totalInsurance) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (dData + DexOff.totalRewards) 8 x

def SettleLoopFootprint (dData takerData lpData : Ptr) (mktAt : Nat → AccountView) (i k : Nat) : UInt64 → Prop := fun x =>
  DexTradeMutableFootprint dData x ∨ PflMutableFootprint takerData x ∨ PflMutableFootprint lpData x ∨ (∃ j, i ≤ j ∧ j < k ∧ MktTradeMutableFootprint (AccountView.dataPtr (mktAt j)) x)

theorem mktTradeMutable_subset {mData x : Ptr} (hm : MktPtrValid mData) (h : MktTradeMutableFootprint mData x) : inSpan mData MktOff.size x := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> exact hm.inSpan_sub (by decide) h

theorem dexTradeMutable_subset {dData x : Ptr} (hd : DexPtrValid dData) (h : DexTradeMutableFootprint dData x) : inSpan dData DexOff.size x := by
  rcases h with h | h | h | h <;> exact hd.inSpan_sub (by decide) h

theorem tradeCoreFootprint_to_settleLoop {dData takerData lpData : Ptr} {mktAt : Nat → AccountView} {i j k : Nat} {x : UInt64}
    (hij : i ≤ j) (hjk : j < k) (h : TradeCoreFootprint dData (AccountView.dataPtr (mktAt j)) takerData lpData x) :
    SettleLoopFootprint dData takerData lpData mktAt i k x := by
  simp only [TradeCoreFootprint, SettleLoopFootprint, DexTradeMutableFootprint, MktTradeMutableFootprint] at h ⊢
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (first | exact Or.inl (by simp only [h, true_or, or_true]) | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr (Or.inl h)) | exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, by simp only [h, true_or, or_true]⟩)))

theorem checkDistinctMarketIdLoop_spec (mktArr : Ptr) (mid j count : UInt64) (s s' : SvmState) (hCnt : count.toNat ≤ 8)
    (hok : Program.checkDistinctMarketIdLoop mktArr mid j count s = .ok () s') :
    s' = s ∧ ∀ j0 : Nat, j.toNat ≤ j0 → j0 < count.toNat → s.readU64 (AccountView.dataPtr (s.readU64 (mktArr + UInt64.ofNat (j0 * 8))) + MktOff.marketId) ≠ mid := by
  unfold Program.checkDistinctMarketIdLoop at hok; by_cases hlt : j < count
  · simp only [hlt, ↓reduceDIte] at hok; have hltN : j.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have ⟨hNeB, hok⟩ := bind_require_ok hok
    have hNe : s.readU64 (AccountView.dataPtr (s.readU64 (mktArr + j * 8)) + MktOff.marketId) ≠ mid := by simpa using hNeB
    have h1 : (1 : UInt64).toNat = 1 := rfl; have hj1 : (j + 1).toNat = j.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    have ⟨hEqS, hRec⟩ := checkDistinctMarketIdLoop_spec mktArr mid (j + 1) count s s' hCnt hok
    refine ⟨hEqS, fun j0 hj01 hj02 => ?_⟩
    by_cases hEqJ : j0 = j.toNat
    · subst hEqJ; have hOf : UInt64.ofNat (j.toNat * 8) = j * 8 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)])
      rw [hOf]; exact hNe
    · exact hRec j0 (by rw [hj1]; omega) hj02
  · simp only [hlt, ↓reduceDIte, pure_ok_iff] at hok; have hNotLt : ¬ j.toNat < count.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
    exact ⟨hok.2, fun j0 hj1 hj2 => by omega⟩
termination_by (count.toNat - j.toNat)
decreasing_by
  have _ : j.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt; have _ : (j + 1).toNat = j.toNat + 1 := (by rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]); omega

theorem cpiCallMatcher_agave_frame {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    (matcherProg matcherCtx extraAcc lpPfl reqPtr : Ptr) (packedMeta : UInt64) (s s' : SvmState)
    (hCpiEq : s.cpiHandler = hCpi) (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNInfos : (packedMeta &&& 3) = 1 ∨ (packedMeta &&& 3) = 3) (hReqOp : s.mem reqPtr = 2) (hReqHi : s.stackSp.toNat ≤ reqPtr.toNat)
    (hNotSelf : accKey s matcherProg ≠ progId) (hMpOk : ACC_MEM_LO.toNat ≤ matcherProg.toNat ∧ matcherProg.toNat + 88 ≤ 2 ^ 64)
    (hMcOk : ACC_MEM_LO.toNat ≤ matcherCtx.toNat ∧ matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hExtra3 : (packedMeta &&& 3) = 3 → ACC_MEM_LO.toNat ≤ extraAcc.toNat ∧ extraAcc.toNat + 88 ≤ 2 ^ 64 ∧ ACC_MEM_LO.toNat ≤ lpPfl.toNat ∧ lpPfl.toNat + 88 ≤ 2 ^ 64 ∧ accKey s extraAcc ≠ accKey s matcherCtx ∧ accKey s lpPfl ≠ accKey s matcherCtx)
    (hok : Program.cpiCallMatcher matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s = .ok () s') :
    accKey s matcherProg ≠ splTokenProgId ∧ accKey s matcherProg ≠ systemProgId ∧ s'.stackSp = s.stackSp - 256 ∧
    (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = s.mem a) ∧
    (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → ¬ (matcherCtx.toNat + 40 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) → s'.mem a = s.mem a) := by
  have hHiLt := STACK_MEM_HI.toNat_lt; have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold Program.cpiCallMatcher at hok; rcases (bind_ok_iff ..).mp hok with ⟨buf, s0, hAl, hok⟩; rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨hBEq, hs0⟩; subst s0
  rw [show ((256 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 256 by decide] at hBEq; subst hBEq; let buf : Ptr := s.stackSp - 256
  have hBufN : buf.toNat = s.stackSp.toNat - 256 := u64_sub_toNat_noWrap (by have : (256 : UInt64).toNat = 256 := rfl; omega)
  have hBOff : ∀ c : UInt64, c.toNat ≤ 256 → (buf + c).toNat = buf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hBAdd : ∀ a b : UInt64, a.toNat + b.toNat ≤ 256 → (buf + a + b).toNat = buf.toNat + a.toNat + b.toNat := fun a b hab => by rw [u64_add_assoc, hBOff (a + b) (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega
  have h8n : (8 : UInt64).toNat = 8 := rfl; have h9n : (9 : UInt64).toNat = 9 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl; have h56n : (56 : UInt64).toNat = 56 := rfl; have h88n : (88 : UInt64).toNat = 88 := rfl; have h112n : (112 : UInt64).toNat = 112 := rfl
  have hB40 := hBOff 40 (by decide); have hB88 := hBOff 88 (by decide); have hB56 := hBAdd 40 16 (by decide); have hB72 := hBAdd 40 32 (by decide); have hB144 := hBAdd 88 56 (by decide); have hB200 := hBAdd 88 112 (by decide)
  rcases (bind_ok_iff ..).mp hok with ⟨_, s1, hM0, hok⟩; rcases (bind_ok_iff ..).mp hok with ⟨_, s2, hI0, hok⟩
  have hM0s := writeMeta_ok_spec (buf + 40) matcherCtx 1 0 _ s1 (by omega) hM0; have hI0s := writeAccountInfo_ok_spec (buf + 88) matcherCtx s1 s2 (by omega) hI0
  have h2Out : ∀ x : UInt64, x.toNat < buf.toNat + 40 ∨ buf.toNat + 50 ≤ x.toNat ∧ x.toNat < buf.toNat + 88 ∨ buf.toNat + 139 ≤ x.toNat → s2.mem x = s.mem x :=
    fun x hx => (hI0s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (hM0s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega))
  have hTail : ∀ (nInfos : UInt64) (sMid : SvmState), (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sMid.mem x = s.mem x) →
      sMid.stackSp = buf → sMid.cpiHandler = hCpi → (∀ c : UInt64, c.toNat + 8 ≤ 51 → memReadU64 sMid.mem (buf + 88 + c) = s2.readU64 (buf + 88 + c)) →
      sMid.readU64 buf = AccountView.keyPtr matcherProg → sMid.readU64 (buf + 8) = buf + 40 → sMid.readU64 (buf + 16) = nInfos → sMid.readU64 (buf + 24) = reqPtr →
      (let inv := decodeCpiInvocation sMid.mem buf (buf + 88) nInfos 0 0 sMid.callerProgramId sMid.txDataAllocated
       (∀ idx info, cpiCalleeIsSigner sMid.mem inv idx info = false) ∧ (∀ info ∈ inv.infos, cpiMetaAllowsWrite sMid.mem inv info = true →
         info = { infoPtr := buf + 88, keyPtr := memReadU64 sMid.mem (buf + 88), lamportsPtr := memReadU64 sMid.mem (buf + 88 + 8), dataLen := memReadU64 sMid.mem (buf + 88 + 16), dataPtr := memReadU64 sMid.mem (buf + 88 + 24), ownerPtr := memReadU64 sMid.mem (buf + 88 + 32), isSigner := sMid.mem (buf + 88 + 48) != 0, isWritable := sMid.mem (buf + 88 + 49) != 0 })) →
      sysInvokeSignedC buf (buf + 88) nInfos 0 0 sMid = .ok 0 s' →
      accKey s matcherProg ≠ splTokenProgId ∧ accKey s matcherProg ≠ systemProgId ∧ s'.stackSp = s.stackSp - 256 ∧
      (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = s.mem a) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → ¬ (matcherCtx.toNat + 40 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) → s'.mem a = s.mem a) := by
    intro nInfos sMid hMidOut hMidSp hMidCpi hMidI0Rd64 hIx0 hIx8 hIx16 hIx24 ⟨hNoSig, hOnlyWrt⟩ hSys
    let inv := decodeCpiInvocation sMid.mem buf (buf + 88) nInfos 0 0 sMid.callerProgramId sMid.txDataAllocated
    have hInvProg : inv.progKeyPtr = AccountView.keyPtr matcherProg := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIx0
    have hInvDP : inv.dataPtr = reqPtr := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIx24
    have hNe1 : sMid.mem inv.dataPtr ≠ 1 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have hNe18 : sMid.mem inv.dataPtr ≠ 18 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have h80 : (matcherCtx + ABI.accDataLenOffset).toNat = matcherCtx.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have hMidMcDL : sMid.readU64 (matcherCtx + ABI.accDataLenOffset) = s.readU64 (matcherCtx + ABI.accDataLenOffset) := readU64_eq_of_mem_eq fun b hb => hMidOut _ (by rw [u64_add_ofNat_toNat_noWrap (by omega), h80]; omega)
    have hMpEq : readPubkey sMid (AccountView.keyPtr matcherProg) = accKey s matcherProg := by have hKp := keyPtr_toNat_of_lt (a := matcherProg) (by omega); exact readPubkey_eq_of_memEqRange (by omega) fun x hx => hMidOut x (by unfold inSpan at hx; omega)
    have hF := cpiPolicyAgave_single_writable_no_signer_frame hPol hMidCpi hSys hInvProg hNe1 hNe18 hNoSig (by rw [hMpEq]; exact hNotSelf) hOnlyWrt ((hMidI0Rd64 32 (by decide)).trans hI0s.2.2.2.2.2.2.2.2.1) ((hMidI0Rd64 8 (by decide)).trans hI0s.2.2.2.2.2.1) (by rw [hMidI0Rd64 16 (by decide), hI0s.2.2.2.2.2.2.1, hMidMcDL]; exact readU64_eq_of_mem_eq fun b hb => hM0s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [u64_add_ofNat_toNat_noWrap (by omega), h80]; omega)) ((hMidI0Rd64 24 (by decide)).trans hI0s.2.2.2.2.2.2.2.1) (callerStackHi := s.stackSp) (by dsimp only; omega) (by omega) hMcOk.1 (by rw [hMidMcDL]; exact hMcOk.2)
    rw [hMpEq, hMidSp, hMidMcDL] at hF; exact ⟨hF.1, hF.2.1, hF.2.2.1, fun a ha1 ha2 => (hF.2.2.2.1 a ha1 ha2).trans (hMidOut a ha1), fun a ha1 ha2 => (hF.2.2.2.2 a ha1 ha2).trans (hMidOut a (by omega))⟩
  rcases hNInfos with hN1 | hN3
  · rw [hN1] at hok; rw [ite_eq_right (fun h => absurd h (by decide : ¬ ((1 : UInt64) ≥ 2)))] at hok; dsimp only at hok; rw [ite_eq_right (fun h => absurd h (by decide : ¬ ((1 : UInt64) == 3) = true))] at hok
    rcases (bind_ok_iff ..).mp hok with ⟨_, sMid, hIx, hok⟩; rcases (bind_ok_iff ..).mp hok with ⟨rc, sSys, hSys, hReq⟩; rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, hs'⟩; subst sSys; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
    have hIxs := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) 1 reqPtr (packedMeta >>> 8) s2 sMid (by omega) hIx
    have hM0Sig : sMid.mem (buf + 40 + 9) = 0 := by have hB49 := hBAdd 40 9 (by decide); rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM0s.2.2.2.2.2.2.1
    apply hTail 1 sMid (fun x hx => (hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (h2Out x (Or.inr (Or.inr (by omega))))) (hIxs.1.trans (hI0s.1.trans hM0s.1)) ((hIxs.2.1.trans (hI0s.2.1.trans hM0s.2.1)).trans hCpiEq)
      (fun c hc => by rw [memReadU64_eq_readU64]; exact readU64_eq_of_mem_eq fun b hb => hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [u64_add_ofNat_toNat_noWrap (by rw [hBAdd 88 c (by omega)]; omega), hBAdd 88 c (by omega)]; omega))
      hIxs.2.2.2.2.1 hIxs.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.2.1 ⟨?_, ?_⟩ hSys
    · intro idx info; unfold cpiCalleeIsSigner
      have hMP : (decodeCpiInvocation sMid.mem buf (buf + 88) 1 0 0 sMid.callerProgramId sMid.txDataAllocated).metasPtr = buf + 40 := by dsimp only [decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.1
      have hML : (decodeCpiInvocation sMid.mem buf (buf + 88) 1 0 0 sMid.callerProgramId sMid.txDataAllocated).metasLen = 1 := by dsimp only [decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.1
      split; rfl; rw [hMP, hML, show (1 : UInt64).toNat = 1 from rfl]; unfold decodeCpiMetas decodeCpiMetas; cases idx with | zero => simp [hM0Sig] | succ _ => rfl
    · intro info hMem _; dsimp only [decodeCpiInvocation] at hMem; rw [show (1 : UInt64).toNat = 1 from rfl] at hMem; unfold decodeCpiInfos decodeCpiInfos at hMem; exact List.mem_singleton.mp hMem
  · have ⟨hExLo, hExNW, hLpLo, hLpNW, hExNe, hLpNe⟩ := hExtra3 hN3
    rw [hN3] at hok; simp only [show (3 : UInt64) ≥ 2 by decide, show ((3 : UInt64) == 3) = true by decide, ↓reduceIte] at hok
    rcases (bind_ok_iff ..).mp hok with ⟨_, s3, hM1, hok⟩; rcases (bind_ok_iff ..).mp hok with ⟨_, s4, hI1, hok⟩; rcases (bind_ok_iff ..).mp hok with ⟨_, s5, hM2, hok⟩; rcases (bind_ok_iff ..).mp hok with ⟨_, s6, hI2, hok⟩; rcases (bind_ok_iff ..).mp hok with ⟨_, sMid, hIx, hok⟩; rcases (bind_ok_iff ..).mp hok with ⟨rc, sSys, hSys, hReq⟩
    rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, hs'⟩; subst sSys; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
    have hM1s := writeMeta_ok_spec (buf + 40 + 16) extraAcc 0 0 s2 s3 (by omega) hM1; have hI1s := writeAccountInfo_ok_spec (buf + 88 + 56) extraAcc s3 s4 (by omega) hI1
    have hM2s := writeMeta_ok_spec (buf + 40 + 32) lpPfl 0 0 s4 s5 (by omega) hM2; have hI2s := writeAccountInfo_ok_spec (buf + 88 + 112) lpPfl s5 s6 (by omega) hI2
    have hIxs := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) 3 reqPtr (packedMeta >>> 8) s6 sMid (by omega) hIx
    have hMidOut : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
      (hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans ((hI2s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans ((hM2s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans ((hI1s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans ((hM1s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (h2Out x (Or.inr (Or.inr (by omega))))))))
    have hSt_s2 : ∀ x : UInt64, buf.toNat + 40 ≤ x.toNat → x.toNat < buf.toNat + 56 ∨ (buf.toNat + 88 ≤ x.toNat ∧ x.toNat < buf.toNat + 144) → sMid.mem x = s2.mem x := fun x hx1 hx2 => by
      rw [hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hM2s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hM1s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)]
    have hM0_p : memReadU64 sMid.mem (buf + 40) = AccountView.keyPtr matcherCtx := by
      rw [memReadU64_eq_readU64]; refine (readU64_eq_of_mem_eq fun b hb => ?_).trans hM0s.2.2.2.2.1
      have hA : (buf + 40 + UInt64.ofNat b).toNat = buf.toNat + 40 + b := by rw [u64_add_ofNat_toNat_noWrap (by rw [hB40, h40n]; omega), hB40, h40n]
      exact (hSt_s2 _ (by rw [hA]; omega) (Or.inl (by rw [hA]; omega))).trans (hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega))
    have hM0_sg : sMid.mem (buf + 40 + 9) = 0 := by have hA := hBAdd 40 9 (by decide); rw [hSt_s2 _ (by omega) (Or.inl (by omega)), hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM0s.2.2.2.2.2.2.1
    have hM1_w : sMid.mem (buf + 40 + 16 + 8) = 0 := by have hA : (buf + 40 + 16 + 8).toNat = buf.toNat + 64 := (by rw [u64_add_toNat_noWrap (by rw [hB56, h40n, h16n, h8n]; omega), hB56, h40n, h16n, h8n]); rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM1s.2.2.2.2.2.1
    have hM1_sg : sMid.mem (buf + 40 + 16 + 9) = 0 := by have hA : (buf + 40 + 16 + 9).toNat = buf.toNat + 65 := (by rw [u64_add_toNat_noWrap (by rw [hB56, h40n, h16n, h9n]; omega), hB56, h40n, h16n, h9n]); rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM1s.2.2.2.2.2.2.1
    have hM2_w : sMid.mem (buf + 40 + 32 + 8) = 0 := by have hA : (buf + 40 + 32 + 8).toNat = buf.toNat + 80 := (by rw [u64_add_toNat_noWrap (by rw [hB72, h40n, h32n, h8n]; omega), hB72, h40n, h32n, h8n]); rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM2s.2.2.2.2.2.1
    have hM2_sg : sMid.mem (buf + 40 + 32 + 9) = 0 := by have hA : (buf + 40 + 32 + 9).toNat = buf.toNat + 81 := (by rw [u64_add_toNat_noWrap (by rw [hB72, h40n, h32n, h9n]; omega), hB72, h40n, h32n, h9n]); rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM2s.2.2.2.2.2.2.1
    have hI1K : memReadU64 sMid.mem (buf + 88 + 56) = AccountView.keyPtr extraAcc := by
      rw [memReadU64_eq_readU64]; refine (readU64_eq_of_mem_eq fun b hb => ?_).trans hI1s.2.2.2.2.1
      have hA : (buf + 88 + 56 + UInt64.ofNat b).toNat = buf.toNat + 144 + b := by rw [u64_add_ofNat_toNat_noWrap (by rw [hB144, h88n, h56n]; omega), hB144, h88n, h56n]
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]
    have hI2K : memReadU64 sMid.mem (buf + 88 + 112) = AccountView.keyPtr lpPfl := by
      rw [memReadU64_eq_readU64]; refine (readU64_eq_of_mem_eq fun b hb => ?_).trans hI2s.2.2.2.2.1
      have hA : (buf + 88 + 112 + UInt64.ofNat b).toNat = buf.toNat + 200 + b := by rw [u64_add_ofNat_toNat_noWrap (by rw [hB200, h88n, h112n]; omega), hB200, h88n, h112n]
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]
    have hMidKeyEq : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 ≤ 2 ^ 64 → readPubkey sMid (AccountView.keyPtr acc) = accKey s acc := fun acc hLo hNW => by have hKp := keyPtr_toNat_of_lt (a := acc) (by omega); exact readPubkey_eq_of_memEqRange (by omega) fun x hx => hMidOut x (by unfold inSpan at hx; omega)
    let inv := decodeCpiInvocation sMid.mem buf (buf + 88) 3 0 0 sMid.callerProgramId sMid.txDataAllocated
    have hMetas3 : decodeCpiMetas sMid.mem inv.metasPtr inv.metasLen.toNat = [{ pubkeyPtr := memReadU64 sMid.mem (buf + 40), isWritable := sMid.mem (buf + 40 + 8) != 0, isSigner := sMid.mem (buf + 40 + 9) != 0 }, { pubkeyPtr := memReadU64 sMid.mem (buf + 40 + 16), isWritable := sMid.mem (buf + 40 + 16 + 8) != 0, isSigner := sMid.mem (buf + 40 + 16 + 9) != 0 }, { pubkeyPtr := memReadU64 sMid.mem (buf + 40 + 32), isWritable := sMid.mem (buf + 40 + 32 + 8) != 0, isSigner := sMid.mem (buf + 40 + 32 + 9) != 0 }] := by
      have hMP : inv.metasPtr = buf + 40 := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.1
      have hML : inv.metasLen = 3 := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.1
      rw [hMP, hML, show (3 : UInt64).toNat = 3 from rfl]; unfold decodeCpiMetas decodeCpiMetas decodeCpiMetas decodeCpiMetas; rw [show buf + 40 + 16 + 16 = buf + 40 + 32 by rw [u64_add_assoc]; rfl]
    apply hTail 3 sMid hMidOut (hIxs.1.trans (hI2s.1.trans (hM2s.1.trans (hI1s.1.trans (hM1s.1.trans (hI0s.1.trans hM0s.1)))))) ((hIxs.2.1.trans (hI2s.2.1.trans (hM2s.2.1.trans (hI1s.2.1.trans (hM1s.2.1.trans (hI0s.2.1.trans hM0s.2.1)))))).trans hCpiEq)
      (fun c hc => by rw [memReadU64_eq_readU64]; apply readU64_eq_of_mem_eq; intro b hb; have hA : (buf + 88 + c + UInt64.ofNat b).toNat = buf.toNat + 88 + c.toNat + b := by rw [u64_add_ofNat_toNat_noWrap (by rw [hBAdd 88 c (by omega)]; omega), hBAdd 88 c (by omega)]; omega
                      exact hSt_s2 _ (by rw [hA]; omega) (Or.inr (by rw [hA]; omega)))
      hIxs.2.2.2.2.1 hIxs.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.2.1 ⟨?_, ?_⟩ hSys
    · intro idx info; unfold cpiCalleeIsSigner; split; rfl; rw [hMetas3]; cases idx with | zero => simp [hM0_sg] | succ k => cases k with | zero => simp [hM1_sg] | succ k => cases k with | zero => simp [hM2_sg] | succ _ => rfl
    · intro info hMem hW
      have hDis : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 ≤ 2 ^ 64 → accKey s acc ≠ accKey s matcherCtx → info.keyPtr = AccountView.keyPtr acc → False := fun acc hLo hNW hNe hK => by
        unfold cpiMetaAllowsWrite at hW; split at hW; cases hW
        rw [hMetas3] at hW; simp only [List.any_cons, List.any_nil, Bool.or_false] at hW; rw [hM0_p, hM1_w, hM2_w, hK] at hW; simp only [bne_self_eq_false, Bool.false_and, Bool.or_false, Bool.and_eq_true] at hW
        have hEq := (memEq32_iff_readPubkey sMid _ _).mp hW.2; rw [hMidKeyEq acc hLo hNW, hMidKeyEq matcherCtx hMcOk.1 (by omega)] at hEq; exact hNe hEq
      dsimp only [decodeCpiInvocation] at hMem; rw [show (3 : UInt64).toNat = 3 from rfl] at hMem; unfold decodeCpiInfos decodeCpiInfos decodeCpiInfos decodeCpiInfos at hMem
      rw [show buf + 88 + 56 + 56 = buf + 88 + 112 by rw [u64_add_assoc]; rfl] at hMem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl; rfl; exact False.elim (hDis extraAcc hExLo hExNW hExNe hI1K); exact False.elim (hDis lpPfl hLpLo hLpNW hLpNe hI2K)

theorem op23_cpi_phase_spec {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {s sPrep sPost : SvmState} {specs : List SerializedAccSpec} {ixLen k : UInt64} {kCont : SolanaM Unit}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (hNdNe : ∀ i j (hi : i < specs.length) (hj : j < specs.length), i ≠ j → (specs[i]'hi).isDup = false → (specs[j]'hj).isDup = false → accKey s (accPtr ACC_MEM_LO specs i) ≠ accKey s (accPtr ACC_MEM_LO specs j))
    (hkPos : 1 ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hLen6k : 6 + k.toNat ≤ specs.length) (hNd3 : (specs[3]'(by omega)).isDup = false) (hNd4 : (specs[4]'(by omega)).isDup = false) (hNd5 : (specs[5]'(by omega)).isDup = false)
    (hMpNeProg : accKey s (accPtr ACC_MEM_LO specs 4) ≠ progId) (hPrepSpEq : sPrep.stackSp = STACK_MEM_HI - 576) (hPrepCpiEq : sPrep.cpiHandler = hCpi)
    (hPrepAccOrig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x) (hPrepReq0 : sPrep.mem (STACK_MEM_HI - 520) = 2)
    (hOk : ((do
      if UInt64.ofNat specs.length ≥ 7 + k then do
        SolanaM.require ((← rawLoadU8 (accPtr ACC_MEM_LO specs (6 + k.toNat))) == ABI.nonDupMarker) PErr.aliasedAccounts
        Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs (6 + k.toNat)) (accPtr ACC_MEM_LO specs 3) (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 3)
      else Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0 (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 1)
      kCont) : SolanaM Unit) sPrep = .ok () sPost) :
    ∃ sCpi, accKey s (accPtr ACC_MEM_LO specs 4) ≠ splTokenProgId ∧ sCpi.stackSp = (STACK_MEM_HI - 576) - 256 ∧
      (∀ a : UInt64, (STACK_MEM_HI - 576).toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → sCpi.mem a = sPrep.mem a) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → ¬ ((accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ a.toNat ∧ a.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat + 10240) → sCpi.mem a = s.mem a) ∧
      kCont sCpi = .ok () sPost := by
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hReqBufNat : (STACK_MEM_HI - 520).toNat = 0x300000000 - 520 := by decide
  have hCtxBufNat : (STACK_MEM_HI - 576).toNat = 0x300000000 - 576 := by decide
  obtain ⟨hLo3, _, hNW3⟩ := validSlot_nonDup_bounds hv (by omega) hNd3; obtain ⟨hLo4, _, hNW4⟩ := validSlot_nonDup_bounds hv (by omega) hNd4; obtain ⟨hLo5, hDL5, hNW5⟩ := validSlot_nonDup_bounds hv (by omega) hNd5
  have hPrepAccKey : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 88 ≤ 2 ^ 64 → accKey sPrep p = accKey s p := fun p h1 h2 => readPubkey_eq_of_memEqRange (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx => hPrepAccOrig x (by unfold inSpan at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega)
  have hPrepDL5 : sPrep.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) = s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun x hx => hPrepAccOrig x (by unfold inSpan at hx; rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)] at hx; omega)
  have hShiftMask : (((32 + k * 48) <<< 8) ||| 1) &&& 3 = 1 ∧ (((32 + k * 48) <<< 8) ||| 3) &&& 3 = 3 := by
    rcases (show k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 by omega) with h | h | h | h | h | h | h | h <;> rw [show k = UInt64.ofNat k.toNat from UInt64.ofNat_toNat.symm, h] <;> decide
  by_cases hN7k : UInt64.ofNat specs.length ≥ 7 + k
  · simp only [hN7k, ↓reduceIte] at hOk
    have hLen7k : 6 + k.toNat < specs.length := by
      have h7k : (7 + k).toNat = 7 + k.toNat := u64_add_toNat_noWrap (by have : (7 : UInt64).toNat = 7 := rfl; omega)
      have hOf : (UInt64.ofNat specs.length).toNat = specs.length := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
      have hLe := UInt64.le_iff_toNat_le.mp hN7k; rw [h7k, hOf] at hLe; omega
    have ⟨hNdExB, hOk⟩ := bind_require_ok (bind_rawLoadU8_ok hOk)
    have hLoEx : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs (6 + k.toNat)).toNat := by rw [hv.accPtr_toNat (Nat.le_of_lt hLen7k)]; have := hv.aboveAccLo; omega
    have hNdEx : (specs[6 + k.toNat]'hLen7k).isDup = false := nonDup_of_marker_on_validInput hv hLen7k (by rw [← hPrepAccOrig _ hLoEx]; exact beq_iff_eq.mp hNdExB)
    obtain ⟨_, _, hNWEx⟩ := validSlot_nonDup_bounds hv hLen7k hNdEx; rcases (bind_ok_iff ..).mp hOk with ⟨_, sCpi, hCpiCall, hRest⟩
    have hF := cpiCallMatcher_agave_frame hPol (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs (6 + k.toNat)) (accPtr ACC_MEM_LO specs 3) (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 3) sPrep sCpi hPrepCpiEq (by rw [hPrepSpEq]; omega) (by rw [hPrepSpEq]; omega) (Or.inr hShiftMask.2) hPrepReq0 (by rw [hPrepSpEq]; omega) (by rw [hPrepAccKey _ hLo4 (by omega)]; exact hMpNeProg) ⟨hLo4, by omega⟩ ⟨hLo5, by rw [hPrepDL5, hDL5]; omega⟩ (fun _ => ⟨hLoEx, by omega, hLo3, by omega, by rw [hPrepAccKey _ hLoEx (by omega), hPrepAccKey _ hLo5 (by omega)]; exact hNdNe (6 + k.toNat) 5 hLen7k (by omega) (by omega) hNdEx hNd5, by rw [hPrepAccKey _ hLo3 (by omega), hPrepAccKey _ hLo5 (by omega)]; exact hNdNe 3 5 (by omega) (by omega) (by omega) hNd3 hNd5⟩) hCpiCall
    rw [hPrepAccKey _ hLo4 (by omega), hPrepSpEq, hPrepDL5] at hF; exact ⟨sCpi, hF.1, hF.2.2.1, hF.2.2.2.1, fun a ha1 ha2 => (hF.2.2.2.2 a ha1 ha2).trans (hPrepAccOrig a ha1), hRest⟩
  · simp only [hN7k, ↓reduceIte] at hOk; rcases (bind_ok_iff ..).mp hOk with ⟨_, sCpi, hCpiCall, hRest⟩; have hMask1 := hShiftMask.1
    have hF := cpiCallMatcher_agave_frame hPol (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0 (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 1) sPrep sCpi hPrepCpiEq (by rw [hPrepSpEq]; omega) (by rw [hPrepSpEq]; omega) (Or.inl hMask1) hPrepReq0 (by rw [hPrepSpEq]; omega) (by rw [hPrepAccKey _ hLo4 (by omega)]; exact hMpNeProg) ⟨hLo4, by omega⟩ ⟨hLo5, by rw [hPrepDL5, hDL5]; omega⟩ (fun h3 => absurd (hMask1.symm.trans h3) (by decide)) hCpiCall
    rw [hPrepAccKey _ hLo4 (by omega), hPrepSpEq, hPrepDL5] at hF; exact ⟨sCpi, hF.1, hF.2.2.1, hF.2.2.2.1, fun a ha1 ha2 => (hF.2.2.2.2 a ha1 ha2).trans (hPrepAccOrig a ha1), hRest⟩

end Percolator.Verify.SvmProofKit
