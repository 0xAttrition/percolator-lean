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

/-! ### 5. Shared SPL `tokenTransferChecked` / `tokenTransferCheckedSigned` Frame -/

def cpiExecTransferCheckedBodyC (tokProg : AccountView) (accs4Ptr : Ptr)
    (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source ← loadU64 accs4Ptr 0; let mint ← loadU64 accs4Ptr 8
  let dest ← loadU64 accs4Ptr 16; let auth ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344; let metas := buf + 40; let infos := buf + 104; let data := buf + 328
  storeU8 data 0 12; storeU64 data 1 amount; storeU8 data 9 decimals
  CPI.writeMeta metas source 1 0; CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0; CPI.writeMeta (metas + 48) auth 0 1
  CPI.writeAccountInfo infos source; CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest; CPI.writeAccountInfo (infos + 168) auth
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen
  SolanaM.require (rc == 0) rc

theorem tokenTransferChecked_eq_bodyC
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) :
    CPI.tokenTransferChecked tokProg src mint dst auth amt dec =
    (do
      let accs4 ← stackAlloc 32
      storeU64 accs4 0 src; storeU64 accs4 8 mint; storeU64 accs4 16 dst; storeU64 accs4 24 auth
      cpiExecTransferCheckedBodyC tokProg accs4 amt dec 0) := rfl

theorem tokenTransferCheckedSigned_eq_bodyC
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) :
    CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
    (do
      let sbuf ← stackAlloc 104
      storeU64 sbuf 0 src; storeU64 sbuf 8 mint; storeU64 sbuf 16 dst; storeU64 sbuf 24 pda
      let seedBuf := sbuf + 32; let seedsArr := sbuf + 40; let signersArr := sbuf + 88
      storeU32 seedBuf 0 tagU32; storeU8 seedBuf 4 bump
      storeU64 seedsArr 0 seedBuf; storeU64 seedsArr 8 4; storeU64 seedsArr 16 keySeedPtr
      storeU64 seedsArr 24 32; storeU64 seedsArr 32 (seedBuf + 4); storeU64 seedsArr 40 1
      storeU64 signersArr 0 seedsArr; storeU64 signersArr 8 3
      cpiExecTransferCheckedBodyC tokProg sbuf amt dec signersArr) := rfl

theorem memReadBytes_eq_of_mem_eq_c (m1 m2 : UInt64 → UInt8) (p : Ptr) (n : Nat)
    (hNW : p.toNat + n ≤ 2 ^ 64) (h : ∀ x : UInt64, inSpanNat p n x → m1 x = m2 x) :
    memReadBytes m1 p n = memReadBytes m2 p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold memReadBytes
    have h0 : m1 p = m2 p := h p ⟨Nat.le_refl _, by omega⟩
    cases k with
    | zero => simp [memReadBytes, h0]
    | succ _ =>
      have h1 : (p + 1).toNat = p.toNat + 1 := by have : (1 : UInt64).toNat = 1 := rfl; rw [u64_add_toNat_noWrap (by omega), this]
      rw [h0, ih (p + 1) (by omega) (fun x hx => h x (by unfold inSpanNat at hx ⊢; omega))]

theorem memReadBytes_u32_c (s : SvmState) (p : Ptr) (v : UInt32) (h : s.readU32 p = v) :
    memReadBytes s.mem p 4 = u32ToLeBytes v := by
  subst h; simp only [memReadBytes, u32ToLeBytes, SvmState.readU32, u64_add_assoc]
  have hb : ∀ (b0 b1 b2 b3 : UInt8),
      let w : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
      w.toUInt8 = b0 ∧ (w >>> 8).toUInt8 = b1 ∧ (w >>> 16).toUInt8 = b2 ∧ (w >>> 24).toUInt8 = b3 := fun b0 b1 b2 b3 => by
    dsimp only; refine ⟨u32_byte0 _ _ _ _, ?_, ?_, ?_⟩ <;> (
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk, show 8 + k < 16 by omega, show 8 + k < 24 by omega, show 8 + k < 32 by omega, show ¬ (8 + k < 8) by omega,
        show ¬ (16 + k < 8) by omega, show ¬ (16 + k < 16) by omega, show 16 + k < 24 by omega, show 16 + k < 32 by omega,
        show ¬ (24 + k < 8) by omega, show ¬ (24 + k < 16) by omega, show ¬ (24 + k < 24) by omega, show 24 + k < 32 by omega,
        BitVec.getLsbD_of_ge b0.toBitVec (16 + k) (by omega), BitVec.getLsbD_of_ge b1.toBitVec (16 + k - 8) (by omega),
        BitVec.getLsbD_of_ge b0.toBitVec (24 + k) (by omega), BitVec.getLsbD_of_ge b1.toBitVec (24 + k - 8) (by omega),
        BitVec.getLsbD_of_ge b2.toBitVec (24 + k - 16) (by omega)])
  have h4 := hb (s.mem p) (s.mem (p + 1)) (s.mem (p + 2)) (s.mem (p + 3))
  rw [show (1 : UInt64) + 1 = 2 from rfl, show (1 : UInt64) + 2 = 3 from rfl, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]

theorem memReadBytes_add_c (mem : UInt64 → UInt8) (p : Ptr) :
    ∀ n m : Nat, memReadBytes mem p (n + m) = memReadBytes mem p n ++ memReadBytes mem (p + UInt64.ofNat n) m
  | 0, m => by simp [memReadBytes]
  | n + 1, m => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [memReadBytes, List.cons_append, memReadBytes_add_c mem (p + 1) n m]
    congr 2; rw [u64_add_assoc]; congr 1
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega

theorem memReadBytes_pubkey_c (s : SvmState) (p : Ptr) :
    memReadBytes s.mem p 32 = pubkeyToBytes (readPubkey s p) := by
  have h8 : ∀ q : Ptr, memReadBytes s.mem q 8 = u64ToLeBytes (s.readU64 q) := fun q => by
    have hsp := memReadBytes_add_c s.mem q 4 4
    rw [show (4 : Nat) + 4 = 8 from rfl, show UInt64.ofNat 4 = 4 from rfl,
        memReadBytes_u32_c s q _ rfl, memReadBytes_u32_c s (q + 4) _ rfl] at hsp
    rw [hsp]; unfold u32ToLeBytes u64ToLeBytes SvmState.readU64; simp only [List.cons_append, List.nil_append]
    have hLo : ∀ a b : UInt32, (a.toUInt64 ||| b.toUInt64 <<< 32).toUInt8 = a.toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 8).toUInt8 = (a >>> 8).toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 16).toUInt8 = (a >>> 16).toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 24).toUInt8 = (a >>> 24).toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 32).toUInt8 = b.toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 40).toUInt8 = (b >>> 8).toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 48).toUInt8 = (b >>> 16).toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 56).toUInt8 = (b >>> 24).toUInt8 := fun a b => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
        apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp [hk, show k < 32 by omega, show k < 64 by omega, show 8 + k < 32 by omega, show 16 + k < 32 by omega,
          show 24 + k < 32 by omega, show 8 + k < 64 by omega, show 16 + k < 64 by omega, show 24 + k < 64 by omega,
          show 32 + k < 64 by omega, show 40 + k < 64 by omega, show 48 + k < 64 by omega, show 56 + k < 64 by omega,
          show ¬ (32 + k < 32) by omega, show ¬ (40 + k < 32) by omega, show ¬ (48 + k < 32) by omega, show ¬ (56 + k < 32) by omega,
          show 32 ≤ 40 + k by omega, show 32 ≤ 48 + k by omega, show 32 ≤ 56 + k by omega,
          show 40 + k - 32 = 8 + k by omega, show 48 + k - 32 = 16 + k by omega, show 56 + k - 32 = 24 + k by omega]; all_goals (try omega))
    rcases hLo (s.readU32 q) (s.readU32 (q + 4)) with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
  have s1 := memReadBytes_add_c s.mem p 8 24; have s2 := memReadBytes_add_c s.mem (p + 8) 8 16
  have s3 := memReadBytes_add_c s.mem (p + 16) 8 8
  simp only [show (8 : Nat) + 24 = 32 from rfl, show (8 : Nat) + 16 = 24 from rfl, show (8 : Nat) + 8 = 16 from rfl,
    show UInt64.ofNat 8 = 8 from rfl, u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl, show (16 : UInt64) + 8 = 24 from rfl] at s1 s2 s3
  rw [s1, s2, s3, h8 p, h8 (p + 8), h8 (p + 16), h8 (p + 24)]; simp only [pubkeyToBytes, readPubkey, List.append_assoc]

def pda3BufSpec (s : SvmState) (sbuf keySeedPtr : Ptr) (tagU32 : UInt32) (bump : UInt8) : Prop :=
  s.readU32 (sbuf + 32) = tagU32 ∧ s.mem (sbuf + 36) = bump ∧
  s.readU64 (sbuf + 40) = sbuf + 32 ∧ s.readU64 (sbuf + 48) = 4 ∧
  s.readU64 (sbuf + 56) = keySeedPtr ∧ s.readU64 (sbuf + 64) = 32 ∧
  s.readU64 (sbuf + 72) = sbuf + 36 ∧ s.readU64 (sbuf + 80) = 1 ∧
  s.readU64 (sbuf + 88) = sbuf + 40 ∧ s.readU64 (sbuf + 96) = 3

theorem stack_4u64_step {a v0 v1 v2 v3 : UInt64} {k : SolanaM Unit} {s1 sPost : SvmState}
    (haLt : a.toNat + 32 ≤ STACK_MEM_HI.toNat)
    (hOk : (do storeU64 a 0 v0; storeU64 a 8 v1; storeU64 a 16 v2; storeU64 a 24 v3; k) s1 = .ok () sPost) :
    ∃ sA, sA.stackSp = s1.stackSp ∧ sA.cpiHandler = s1.cpiHandler ∧ sA.callerProgramId = s1.callerProgramId ∧
      sA.readU64 a = v0 ∧ sA.readU64 (a + 8) = v1 ∧ sA.readU64 (a + 16) = v2 ∧ sA.readU64 (a + 24) = v3 ∧
      (∀ x : UInt64, x.toNat < a.toNat ∨ a.toNat + 32 ≤ x.toNat → sA.mem x = s1.mem x) ∧ k sA = .ok () sPost := by
  have h64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl
  have := u64_add_toNat_noWrap (a := a) (b := 8) (by omega); have := u64_add_toNat_noWrap (a := a) (b := 16) (by omega); have := u64_add_toNat_noWrap (a := a) (b := 24) (by omega)
  have hS : ∀ {off v : UInt64} {st st' : SvmState}, (a + off).toNat + 8 ≤ STACK_MEM_HI.toNat → storeU64 a off v st = .ok () st' →
      st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧ st'.callerProgramId = st.callerProgramId ∧
      st'.readU64 (a + off) = v ∧ ∀ x, ¬ inSpan (a + off) 8 x → st'.mem x = st.mem x := fun {off v st st'} hp h => by
    rw [storeU64_ok_iff] at h; subst st'; exact ⟨rfl, rfl, rfl, SvmState.readU64_writeU64_same _ _ _, fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) hx⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, _, w0, k1⟩; rcases hS (by rw [u64_add_0]; omega) w0 with ⟨p1, c1, i1, r0, m1⟩
  rcases (bind_ok_iff ..).mp k1 with ⟨_, _, w1, k2⟩; rcases hS (by omega) w1 with ⟨p2, c2, i2, r1, m2⟩
  rcases (bind_ok_iff ..).mp k2 with ⟨_, _, w2, k3⟩; rcases hS (by omega) w2 with ⟨p3, c3, i3, r2, m3⟩
  rcases (bind_ok_iff ..).mp k3 with ⟨_, sA, w3, hk⟩; rcases hS (by omega) w3 with ⟨p4, c4, i4, r3, m4⟩
  rw [u64_add_0] at r0 m1
  have hE : ∀ {st st' : SvmState} {q : UInt64}, (a + q).toNat ≤ STACK_MEM_HI.toNat →
      (∀ x, ¬ inSpan (a + q) 8 x → st'.mem x = st.mem x) → ∀ p : UInt64, p.toNat + 8 ≤ (a + q).toNat → st'.readU64 p = st.readU64 p :=
    fun hq hF p hp => readU64_eq_of_memEqRange (by omega) fun x hx => hF x (fun hin => by unfold inSpan at hx hin; omega)
  exact ⟨sA, by rw [p4, p3, p2, p1], by rw [c4, c3, c2, c1], by rw [i4, i3, i2, i1],
    by rw [hE (q := 24) (by omega) m4 a (by omega), hE (q := 16) (by omega) m3 a (by omega), hE (q := 8) (by omega) m2 a (by omega), r0],
    by rw [hE (q := 24) (by omega) m4 (a + 8) (by omega), hE (q := 16) (by omega) m3 (a + 8) (by omega), r1],
    by rw [hE (q := 24) (by omega) m4 (a + 16) (by omega), r2], r3,
    fun x hx => by rw [m4 x (by unfold inSpan; omega), m3 x (by unfold inSpan; omega), m2 x (by unfold inSpan; omega), m1 x (by unfold inSpan; omega)], hk⟩

theorem sbuf104_bind_spec
    {src mint dst pda keySeedPtr sbuf : Ptr} {tagU32 : UInt32} {bump : UInt8}
    {s s' : SvmState} {k : SolanaM Unit} (hNW : sbuf.toNat + 104 < 2 ^ 64)
    (hOk : (do
      storeU64 sbuf 0 src; storeU64 sbuf 8 mint; storeU64 sbuf 16 dst; storeU64 sbuf 24 pda
      storeU32 (sbuf + 32) 0 tagU32; storeU8 (sbuf + 32) 4 bump
      storeU64 (sbuf + 40) 0 (sbuf + 32); storeU64 (sbuf + 40) 8 4
      storeU64 (sbuf + 40) 16 keySeedPtr; storeU64 (sbuf + 40) 24 32
      storeU64 (sbuf + 40) 32 (sbuf + 32 + 4); storeU64 (sbuf + 40) 40 1
      storeU64 (sbuf + 88) 0 (sbuf + 40); storeU64 (sbuf + 88) 8 3; k) s = .ok () s') :
    ∃ st, st.stackSp = s.stackSp ∧ st.cpiHandler = s.cpiHandler ∧ st.callerProgramId = s.callerProgramId ∧
      st.txDataAllocated = s.txDataAllocated ∧
      st.readU64 sbuf = src ∧ st.readU64 (sbuf + 8) = mint ∧
      st.readU64 (sbuf + 16) = dst ∧ st.readU64 (sbuf + 24) = pda ∧
      pda3BufSpec st sbuf keySeedPtr tagU32 bump ∧
      (∀ x : UInt64, ¬ inSpanNat sbuf 104 x → st.mem x = s.mem x) ∧ k st = .ok () s' := by
  have hO : ∀ c : UInt64, c.toNat ≤ 104 → (sbuf + c).toNat = sbuf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s1, h1, hOk⟩; rw [storeU64_ok_iff] at h1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s2, h2, hOk⟩; rw [storeU64_ok_iff] at h2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s3, h3, hOk⟩; rw [storeU64_ok_iff] at h3
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s4, h4, hOk⟩; rw [storeU64_ok_iff] at h4
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s5, h5, hOk⟩; rw [storeU32_ok_iff] at h5
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s6, h6, hOk⟩; rw [storeU8_ok_iff] at h6
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s7, h7, hOk⟩; rw [storeU64_ok_iff] at h7
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s8, h8, hOk⟩; rw [storeU64_ok_iff] at h8
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s9, h9, hOk⟩; rw [storeU64_ok_iff] at h9
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s10, h10, hOk⟩; rw [storeU64_ok_iff] at h10
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s11, h11, hOk⟩; rw [storeU64_ok_iff] at h11
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s12, h12, hOk⟩; rw [storeU64_ok_iff] at h12
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s13, h13, hOk⟩; rw [storeU64_ok_iff] at h13
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st, h14, hK⟩; rw [storeU64_ok_iff] at h14
  simp only [u64_add_0, u64_add_assoc, show (32 : UInt64) + 4 = 36 from rfl, show (40 : UInt64) + 8 = 48 from rfl,
    show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 24 = 64 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 40 = 80 from rfl, show (88 : UInt64) + 8 = 96 from rfl] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have hM : ∀ (st0 : SvmState) (q v x : UInt64), q.toNat + 8 ≤ 104 → (x.toNat < sbuf.toNat + q.toNat ∨ sbuf.toNat + q.toNat + 8 ≤ x.toNat) →
      (st0.writeU64 (sbuf + q) v).mem x = st0.mem x := fun st0 q v x hq hx =>
    mem_writeU64_outside_span st0 _ x v (by rw [hO q (by omega)]; omega) fun hin => by
      unfold inSpan at hin; rw [hO q (by omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hD : ∀ (st0 : SvmState) (p q v : UInt64), p.toNat + 8 ≤ 104 → q.toNat + 8 ≤ 104 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → (st0.writeU64 (sbuf + q) v).readU64 (sbuf + p) = st0.readU64 (sbuf + p) :=
    fun st0 p q v hp hq _ => readU64_eq_of_memEqRange (by rw [hO p (by omega)]; omega) fun x hx =>
      hM st0 q v x hq (by unfold inSpan at hx; rw [hO p (by omega)] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hOut : ∀ (st0 : SvmState) (q v x : UInt64), q.toNat + 8 ≤ 104 → ¬ inSpanNat sbuf 104 x → (st0.writeU64 (sbuf + q) v).mem x = st0.mem x :=
    fun st0 q v x hq hx => hM st0 q v x hq (by unfold inSpanNat at hx; omega)
  have hS6_st : ∀ x : UInt64, x.toNat < sbuf.toNat + 40 → st.mem x = s6.mem x := fun x hx => by
    rw [h14, hM _ 96 _ x (by decide) (Or.inl (by have : (96 : UInt64).toNat = 96 := rfl; omega)),
        h13, hM _ 88 _ x (by decide) (Or.inl (by have : (88 : UInt64).toNat = 88 := rfl; omega)),
        h12, hM _ 80 _ x (by decide) (Or.inl (by have : (80 : UInt64).toNat = 80 := rfl; omega)),
        h11, hM _ 72 _ x (by decide) (Or.inl (by have : (72 : UInt64).toNat = 72 := rfl; omega)),
        h10, hM _ 64 _ x (by decide) (Or.inl (by have : (64 : UInt64).toNat = 64 := rfl; omega)),
        h9, hM _ 56 _ x (by decide) (Or.inl (by have : (56 : UInt64).toNat = 56 := rfl; omega)),
        h8, hM _ 48 _ x (by decide) (Or.inl (by have : (48 : UInt64).toNat = 48 := rfl; omega)),
        h7, hM _ 40 _ x (by decide) (Or.inl (by have : (40 : UInt64).toNat = 40 := rfl; omega))]
  have hS4_r64 : ∀ p : UInt64, p.toNat + 8 ≤ 32 → st.readU64 (sbuf + p) = s4.readU64 (sbuf + p) := fun p hp =>
    readU64_eq_of_memEqRange (by rw [hO p (by omega)]; omega) fun x hx => by
      unfold inSpan at hx; rw [hO p (by omega)] at hx; have : (8 : UInt64).toNat = 8 := rfl
      rw [hS6_st x (by omega), h6, mem_writeU8_ne _ _ x _ (fun heq => by subst heq; rw [hO 36 (by decide)] at hx; have : (36 : UInt64).toNat = 36 := rfl; omega),
          h5, mem_writeU32_outside _ _ x _ (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
            (fun hin => by unfold inSpan at hin; rw [hO 32 (by decide)] at hin; have : (32 : UInt64).toNat = 32 := rfl; omega)]
  refine ⟨st,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [show sbuf = sbuf + 0 from (u64_add_0 sbuf).symm, hS4_r64 0 (by decide), h4, hD _ 0 24 _ (by decide) (by decide) (by decide), h3, hD _ 0 16 _ (by decide) (by decide) (by decide), h2, hD _ 0 8 _ (by decide) (by decide) (by decide), u64_add_0, h1, SvmState.readU64_writeU64_same],
    by rw [hS4_r64 8 (by decide), h4, hD _ 8 24 _ (by decide) (by decide) (by decide), h3, hD _ 8 16 _ (by decide) (by decide) (by decide), h2, SvmState.readU64_writeU64_same],
    by rw [hS4_r64 16 (by decide), h4, hD _ 16 24 _ (by decide) (by decide) (by decide), h3, SvmState.readU64_writeU64_same],
    by rw [hS4_r64 24 (by decide), h4, SvmState.readU64_writeU64_same],
    ⟨by rw [readU32_eq_of_memEqRange (s2 := s5) (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) (fun x hx => by
            unfold inSpan at hx; rw [hO 32 (by decide)] at hx; have : (4 : UInt64).toNat = 4 := rfl; have : (32 : UInt64).toNat = 32 := rfl
            rw [hS6_st x (by omega), h6, mem_writeU8_ne _ _ x _ fun heq => by subst heq; rw [hO 36 (by decide)] at hx; have : (36 : UInt64).toNat = 36 := rfl; omega]),
          h5, readU32_writeU32_same],
     by have := hO 36 (by decide); have : (36 : UInt64).toNat = 36 := rfl; rw [hS6_st _ (by omega), h6, mem_writeU8_same],
     by rw [h14, hD _ 40 96 _ (by decide) (by decide) (by decide), h13, hD _ 40 88 _ (by decide) (by decide) (by decide), h12, hD _ 40 80 _ (by decide) (by decide) (by decide), h11, hD _ 40 72 _ (by decide) (by decide) (by decide), h10, hD _ 40 64 _ (by decide) (by decide) (by decide), h9, hD _ 40 56 _ (by decide) (by decide) (by decide), h8, hD _ 40 48 _ (by decide) (by decide) (by decide), h7, SvmState.readU64_writeU64_same],
     by rw [h14, hD _ 48 96 _ (by decide) (by decide) (by decide), h13, hD _ 48 88 _ (by decide) (by decide) (by decide), h12, hD _ 48 80 _ (by decide) (by decide) (by decide), h11, hD _ 48 72 _ (by decide) (by decide) (by decide), h10, hD _ 48 64 _ (by decide) (by decide) (by decide), h9, hD _ 48 56 _ (by decide) (by decide) (by decide), h8, SvmState.readU64_writeU64_same],
     by rw [h14, hD _ 56 96 _ (by decide) (by decide) (by decide), h13, hD _ 56 88 _ (by decide) (by decide) (by decide), h12, hD _ 56 80 _ (by decide) (by decide) (by decide), h11, hD _ 56 72 _ (by decide) (by decide) (by decide), h10, hD _ 56 64 _ (by decide) (by decide) (by decide), h9, SvmState.readU64_writeU64_same],
     by rw [h14, hD _ 64 96 _ (by decide) (by decide) (by decide), h13, hD _ 64 88 _ (by decide) (by decide) (by decide), h12, hD _ 64 80 _ (by decide) (by decide) (by decide), h11, hD _ 64 72 _ (by decide) (by decide) (by decide), h10, SvmState.readU64_writeU64_same],
     by rw [h14, hD _ 72 96 _ (by decide) (by decide) (by decide), h13, hD _ 72 88 _ (by decide) (by decide) (by decide), h12, hD _ 72 80 _ (by decide) (by decide) (by decide), h11, SvmState.readU64_writeU64_same],
     by rw [h14, hD _ 80 96 _ (by decide) (by decide) (by decide), h13, hD _ 80 88 _ (by decide) (by decide) (by decide), h12, SvmState.readU64_writeU64_same],
     by rw [h14, hD _ 88 96 _ (by decide) (by decide) (by decide), h13, SvmState.readU64_writeU64_same],
     by rw [h14, SvmState.readU64_writeU64_same]⟩,
    fun x hx => by
      rw [h14, hOut _ 96 _ x (by decide) hx, h13, hOut _ 88 _ x (by decide) hx, h12, hOut _ 80 _ x (by decide) hx,
          h11, hOut _ 72 _ x (by decide) hx, h10, hOut _ 64 _ x (by decide) hx, h9, hOut _ 56 _ x (by decide) hx,
          h8, hOut _ 48 _ x (by decide) hx, h7, hOut _ 40 _ x (by decide) hx,
          h6, mem_writeU8_ne _ _ x _ (fun heq => hx ⟨by rw [heq, hO 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega,
                                                     by rw [heq, hO 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega⟩),
          h5, mem_writeU32_outside _ _ x _ (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
            (fun hin => hx ⟨by unfold inSpan at hin; rw [hO 32 (by decide)] at hin; omega,
                            by unfold inSpan at hin; rw [hO 32 (by decide)] at hin; have : (4 : UInt64).toNat = 4 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega⟩),
          h4, hOut _ 24 _ x (by decide) hx, h3, hOut _ 16 _ x (by decide) hx, h2, hOut _ 8 _ x (by decide) hx,
          h1, mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)],
    hK⟩

theorem execTransferChecked_base_ok
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg src dst auth : AccountView} {mint a signersPtr amt loMem : UInt64} {dec : UInt8} {s0 sA sPost : SvmState}
    (hCpi0 : s0.cpiHandler = hCpi) (hCpiA : sA.cpiHandler = s0.cpiHandler)
    (hSpA : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hLoBnd : a.toNat ≤ loMem.toNat) (hLoAcc : loMem.toNat ≤ ACC_MEM_LO.toNat)
    (hAbv : ∀ x : UInt64, loMem.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = src) (hA1 : sA.readU64 (a + 8) = mint)
    (hA2 : sA.readU64 (a + 16) = dst) (hA3 : sA.readU64 (a + 24) = auth)
    (hTok : accKey s0 tokProg = splTokenProgId)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 ≤ 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 ≤ 2 ^ 64)
    (hExec : cpiExecTransferCheckedBodyC tokProg a amt dec signersPtr sA = .ok () sPost) :
    ∃ (sMid sI0 sI2 : SvmState) (proposedMem : UInt64 → UInt8),
      let b := a - 344
      let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
      let inv := decodeCpiInvocation sMid.mem b (b + 104) 4 signersPtr signersLen sMid.callerProgramId sMid.txDataAllocated
      sPost.stackSp = b ∧ sPost.cpiHandler = s0.cpiHandler ∧
      sMid.stackSp = b ∧ sMid.cpiHandler = hCpi ∧ sMid.callerProgramId = sA.callerProgramId ∧
      (∀ x : UInt64, a.toNat ≤ x.toNat → sMid.mem x = sA.mem x) ∧
      (∀ x : UInt64, loMem.toNat ≤ x.toNat → sMid.mem x = s0.mem x) ∧
      (∀ x : UInt64, loMem.toNat ≤ x.toNat → sI2.mem x = sA.mem x) ∧
      inv.progKeyPtr = AccountView.keyPtr tokProg ∧
      inv.dataPtr = b + 328 ∧ inv.dataLen = 10 ∧
      sMid.mem (b + 328) = 12 ∧ memReadU64 sMid.mem (b + 328 + 1) = amt ∧
      inv.infos = [
        { infoPtr := b + 104, keyPtr := AccountView.keyPtr src, lamportsPtr := src + ABI.accLamportsOffset,
          dataLen := s0.readU64 (src + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr src, ownerPtr := AccountView.ownerPtr src,
          isSigner := s0.mem (src + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (src + ABI.accIsWritableOffset) != 0 },
        { infoPtr := b + 160, keyPtr := AccountView.keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
          dataLen := sI0.readU64 (mint + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr mint, ownerPtr := AccountView.ownerPtr mint,
          isSigner := sI0.mem (mint + ABI.accIsSignerOffset) != 0, isWritable := sI0.mem (mint + ABI.accIsWritableOffset) != 0 },
        { infoPtr := b + 216, keyPtr := AccountView.keyPtr dst, lamportsPtr := dst + ABI.accLamportsOffset,
          dataLen := s0.readU64 (dst + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr dst, ownerPtr := AccountView.ownerPtr dst,
          isSigner := s0.mem (dst + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (dst + ABI.accIsWritableOffset) != 0 },
        { infoPtr := b + 272, keyPtr := AccountView.keyPtr auth, lamportsPtr := auth + ABI.accLamportsOffset,
          dataLen := sI2.readU64 (auth + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr auth, ownerPtr := AccountView.ownerPtr auth,
          isSigner := sI2.mem (auth + ABI.accIsSignerOffset) != 0, isWritable := sI2.mem (auth + ABI.accIsWritableOffset) != 0 }] ∧
      isSplTokenV1Inv sMid.mem inv ∧ defaultCpiHandler sMid.mem inv = (0, proposedMem) ∧
      (∀ x : UInt64, sPost.mem x = if cpiAddrWritable sMid.mem proposedMem inv x = true then proposedMem x else sMid.mem x) ∧
      accOwner s0 src = splTokenProgId ∧ accOwner s0 dst = splTokenProgId ∧
      s0.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dst + ABI.accDataLenOffset) = 165 := by
  have hHiLt := STACK_MEM_HI.toNat_lt
  have h1n : (1 : UInt64).toNat = 1 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h9n : (9 : UInt64).toNat = 9 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl
  have h344n : (344 : UInt64).toNat = 344 := rfl
  unfold cpiExecTransferCheckedBodyC at hExec
  have hExec := bind_loadU64_ok hExec; have hExec := bind_loadU64_ok hExec
  have hExec := bind_loadU64_ok hExec; have hExec := bind_loadU64_ok hExec
  rw [u64_add_0, hA0, hA1, hA2, hA3] at hExec
  rcases (bind_ok_iff ..).mp hExec with ⟨buf', sB, hAl2, hExec⟩
  rw [stackAlloc_ok_iff, show ((344 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 344 by decide] at hAl2
  rcases hAl2 with ⟨rfl, rfl⟩
  rw [hSpA] at hExec
  let buf : Ptr := a - 344
  have hBufN : buf.toNat = a.toNat - 344 := u64_sub_toNat_noWrap (by omega)
  have hBufO : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hBufLt : ∀ c : UInt64, ∀ len : Nat, c.toNat + len ≤ 344 → (buf + c).toNat + len ≤ 2 ^ 64 := fun c len hcl => by rw [hBufO c (by omega)]; omega
  rcases (bind_ok_iff ..).mp hExec with ⟨_, sD0, hD0, hExec⟩; rw [storeU8_ok_iff] at hD0
  rcases (bind_ok_iff ..).mp hExec with ⟨_, sD1, hD1, hExec⟩; rw [storeU64_ok_iff] at hD1
  rcases (bind_ok_iff ..).mp hExec with ⟨_, sD2, hD2, hExec⟩; rw [storeU8_ok_iff] at hD2
  rcases (bind_ok_iff ..).mp hExec with ⟨_, sM0, hM0, hExec⟩; rcases (bind_ok_iff ..).mp hExec with ⟨_, sM1, hM1, hExec⟩
  rcases (bind_ok_iff ..).mp hExec with ⟨_, sM2, hM2, hExec⟩; rcases (bind_ok_iff ..).mp hExec with ⟨_, sM3, hM3, hExec⟩
  rcases (bind_ok_iff ..).mp hExec with ⟨_, sI0, hI0, hExec⟩; rcases (bind_ok_iff ..).mp hExec with ⟨_, sI1, hI1, hExec⟩
  rcases (bind_ok_iff ..).mp hExec with ⟨_, sI2, hI2, hExec⟩; rcases (bind_ok_iff ..).mp hExec with ⟨_, sI3, hI3, hExec⟩
  rcases (bind_ok_iff ..).mp hExec with ⟨_, sMid, hIx, hExec⟩; rcases (bind_ok_iff ..).mp hExec with ⟨rc, sPost', hSys, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, rfl⟩; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 48 = 88 from rfl, show (104 : UInt64) + 56 = 160 from rfl,
    show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hM1 hM2 hM3 hI1 hI2 hI3
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (hBufLt 40 16 (by decide)) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (hBufLt 56 16 (by decide)) hM1
  have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (hBufLt 72 16 (by decide)) hM2
  have hS_M3 := writeMeta_ok_spec _ _ _ _ _ _ (hBufLt 88 16 (by decide)) hM3
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (hBufLt 104 56 (by decide)) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (hBufLt 160 56 (by decide)) hI1
  have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (hBufLt 216 56 (by decide)) hI2
  have hS_I3 := writeAccountInfo_ok_spec _ _ _ _ (hBufLt 272 56 (by decide)) hI3
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by change buf.toNat + 40 ≤ 2 ^ 64; omega) hIx
  have h328 : (buf + 328).toNat = buf.toNat + 328 := hBufO 328 (by decide)
  have h329 : (buf + 328 + 1).toNat = buf.toNat + 329 := by rw [u64_add_toNat_noWrap (by omega), h328]; omega
  have h337 : (buf + 328 + 9).toNat = buf.toNat + 337 := by rw [u64_add_toNat_noWrap (by omega), h328]; omega
  have hWData : ∀ x, ¬ inSpanNat (buf + 328) 10 x → sD2.mem x = sA.mem x := fun x hx => by
    rw [hD2, hD1, hD0, u64_add_0]; change (((sA.writeU8 (buf + 328) 12).writeU64 (buf + 328 + 1) amt).writeU8 (buf + 328 + 9) dec).mem x = sA.mem x
    rw [mem_writeU8_ne _ _ x _ (fun h => hx (by have := congrArg UInt64.toNat h; rw [h337] at this; unfold inSpanNat; rw [h328]; omega)),
        mem_writeU64_outside_span _ _ x _ (by rw [h329]; omega) (fun hin => hx (by unfold inSpan at hin; rw [h329] at hin; unfold inSpanNat; rw [h328]; omega)),
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by rw [h]; exact Nat.le_refl _, by rw [h]; change (buf + 328).toNat < (buf + 328).toNat + 10; omega⟩)]
  have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 344 → ¬ inSpanNat buf 344 x → ¬ inSpanNat (buf + c) len x :=
    fun c len x hcl hx hin => hx ⟨by have := hin.1; rw [hBufO c (by omega)] at this; omega, by have := hin.2; rw [hBufO c (by omega)] at this; omega⟩
  have hMidOutBuf : ∀ x, ¬ inSpanNat buf 344 x → sMid.mem x = sA.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 40 at hin; omega⟩),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hSub 272 51 x (by decide) hx), hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 216 51 x (by decide) hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 160 51 x (by decide) hx), hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 104 51 x (by decide) hx),
        hS_M3.2.2.2.2.2.2.2 x (hSub 88 10 x (by decide) hx), hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
        hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx), hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx), hWData x (hSub 328 10 x (by decide) hx)]
  have hMidOutA : ∀ x, a.toNat ≤ x.toNat → sMid.mem x = sA.mem x := fun x hx => hMidOutBuf x (fun hin => by unfold inSpanNat at hin; omega)
  have hMidOutLo : ∀ x, loMem.toNat ≤ x.toNat → sMid.mem x = s0.mem x := fun x hx => (hMidOutA x (by omega)).trans (hAbv x hx)
  have hStepLo : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 344 →
      (∀ x, ¬ inSpanNat (buf + c) len x → st2.mem x = st1.mem x) →
      (∀ x, loMem.toNat ≤ x.toNat → st1.mem x = s0.mem x) → (∀ x, loMem.toNat ≤ x.toNat → st2.mem x = s0.mem x) := fun _ _ c len hcl h1 h2 x hx => by
    rw [h1 x fun hin => by unfold inSpanNat at hin; rw [hBufO c (by omega)] at hin; omega]; exact h2 x hx
  have hLoD2 : ∀ x, loMem.toNat ≤ x.toNat → sD2.mem x = s0.mem x := fun x hx => (hWData x (fun hin => by unfold inSpanNat at hin; omega)).trans (hAbv x hx)
  have hLoM3 := hStepLo _ _ 88 10 (by decide) hS_M3.2.2.2.2.2.2.2 (hStepLo _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2 (hStepLo _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2 (hStepLo _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2 hLoD2)))
  have hLoI0 := hStepLo _ _ 104 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hLoM3
  have hLoI1 := hStepLo _ _ 160 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hLoI0
  have hLoI2 := hStepLo _ _ 216 51 (by decide) hS_I2.2.2.2.2.2.2.2.2.2.2.2 hLoI1
  have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat), c1.toNat + l1 ≤ 344 → c2.toNat + l2 ≤ 344 →
      (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) → ∀ x, inSpanNat (buf + c1) l1 x → ¬ inSpanNat (buf + c2) l2 x :=
    fun c1 l1 c2 l2 h1 h2 _ x hx hin => by unfold inSpanNat at hx hin; rw [hBufO c1 (by omega)] at hx; rw [hBufO c2 (by omega)] at hin; omega
  have hDataEq : ∀ x, inSpanNat (buf + 328) 10 x → sMid.mem x = sD2.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 216 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 160 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 104 51 (by decide) (by decide) (by decide) x hx),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 328 10 88 10 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 328 10 72 10 (by decide) (by decide) (by decide) x hx),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 328 10 56 10 (by decide) (by decide) (by decide) x hx),
        hS_M0.2.2.2.2.2.2.2 x (hRSub 328 10 40 10 (by decide) (by decide) (by decide) x hx)]
  have hOp12 : sMid.mem (buf + 328) = 12 := by
    rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩, hD2, hD1, hD0, u64_add_0]
    change (((sA.writeU8 (buf + 328) 12).writeU64 (buf + 328 + 1) amt).writeU8 (buf + 328 + 9) dec).mem (buf + 328) = 12
    rw [mem_writeU8_ne _ _ _ _ (fun h => by have := congrArg UInt64.toNat h; rw [h328, h337] at this; omega),
        mem_writeU64_outside_span _ _ _ _ (by rw [h329]; omega) (fun hin => by unfold inSpan at hin; rw [h329, h328] at hin; omega), mem_writeU8_same]
  have hAmt : memReadU64 sMid.mem (buf + 328 + 1) = amt := by
    rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s1 := sMid) (s2 := sD1) (by rw [h329]; omega) (fun x hx => by
      unfold inSpan at hx; rw [h329] at hx
      rw [hDataEq x (by unfold inSpanNat; rw [h328]; omega), hD2,
          mem_writeU8_ne _ _ x _ (fun h => by subst h; rw [h337] at hx; omega)]), hD1, SvmState.readU64_writeU64_same]
  have hDecInfo : ∀ (ptr : Ptr) (sI : SvmState) (acc : AccountView) (sPrev : SvmState),
      ptr.toNat + 51 < 2 ^ 64 → (∀ x, inSpanNat ptr 51 x → sMid.mem x = sI.mem x) →
      sI.readU64 ptr = AccountView.keyPtr acc → sI.readU64 (ptr + 8) = acc + ABI.accLamportsOffset →
      sI.readU64 (ptr + 16) = sPrev.readU64 (acc + ABI.accDataLenOffset) →
      sI.readU64 (ptr + 24) = AccountView.dataPtr acc → sI.readU64 (ptr + 32) = AccountView.ownerPtr acc →
      sI.mem (ptr + 48) = sPrev.mem (acc + ABI.accIsSignerOffset) → sI.mem (ptr + 49) = sPrev.mem (acc + ABI.accIsWritableOffset) →
      ({ infoPtr := ptr, keyPtr := memReadU64 sMid.mem ptr, lamportsPtr := memReadU64 sMid.mem (ptr + 8),
         dataLen := memReadU64 sMid.mem (ptr + 16), dataPtr := memReadU64 sMid.mem (ptr + 24),
         ownerPtr := memReadU64 sMid.mem (ptr + 32), isSigner := sMid.mem (ptr + 48) != 0,
         isWritable := sMid.mem (ptr + 49) != 0 } : CpiAccountInfo) =
      { infoPtr := ptr, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
        dataLen := sPrev.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc,
        ownerPtr := AccountView.ownerPtr acc, isSigner := sPrev.mem (acc + ABI.accIsSignerOffset) != 0,
        isWritable := sPrev.mem (acc + ABI.accIsWritableOffset) != 0 } := by
    intro ptr sI acc sPrev hNW hEq h0 h1 h2 h3 h4 h5 h6
    have hR64 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sMid.mem (ptr + off) = sI.readU64 (ptr + off) := fun off ho => by
      have := u64_add_toNat_noWrap (a := ptr) (b := off) (by omega); rw [memReadU64_eq_readU64]
      exact readU64_eq_of_memEqRange (by omega) fun x hx => hEq x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩
    have hR8 : ∀ off : UInt64, off.toNat < 51 → sMid.mem (ptr + off) = sI.mem (ptr + off) := fun off ho =>
      hEq _ ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
    rw [show memReadU64 sMid.mem ptr = sI.readU64 ptr from by simpa [u64_add_0] using hR64 0 (by decide),
        hR64 8 (by decide), hR64 16 (by decide), hR64 24 (by decide), hR64 32 (by decide), hR8 48 (by decide), hR8 49 (by decide), h0, h1, h2, h3, h4, h5, h6]
  have hInfo0 := hDecInfo (buf + 104) sI0 src sM3 (by rw [hBufO 104 (by decide)]; have : (104 : UInt64).toNat = 104 := rfl; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufO 104 (by decide)] at hx; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; have : (104 : UInt64).toNat = 104 := rfl; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 216 51 (by decide) (by decide) (by decide) x hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 160 51 (by decide) (by decide) (by decide) x hx)])
    hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.2.2.1
  have hInfo1 := hDecInfo (buf + 160) sI1 mint sI0 (by rw [hBufO 160 (by decide)]; have : (160 : UInt64).toNat = 160 := rfl; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufO 160 (by decide)] at hx; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; have : (160 : UInt64).toNat = 160 := rfl; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 216 51 (by decide) (by decide) (by decide) x hx)])
    hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.2.2.2.1
  have hInfo2 := hDecInfo (buf + 216) sI2 dst sI1 (by rw [hBufO 216 (by decide)]; have : (216 : UInt64).toNat = 216 := rfl; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufO 216 (by decide)] at hx; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; have : (216 : UInt64).toNat = 216 := rfl; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 216 51 272 51 (by decide) (by decide) (by decide) x hx)])
    hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.2.2.2.1
  have hInfo3 := hDecInfo (buf + 272) sI3 auth sI2 (by rw [hBufO 272 (by decide)]; have : (272 : UInt64).toNat = 272 := rfl; omega)
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufO 272 (by decide)] at hx; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; have : (272 : UInt64).toNat = 272 := rfl; omega))
    hS_I3.2.2.2.2.1 hS_I3.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.2.2.1
  have hMidSp : sMid.stackSp = buf := by rw [hS_Ix.1, hS_I3.1, hS_I2.1, hS_I1.1, hS_I0.1, hS_M3.1, hS_M2.1, hS_M1.1, hS_M0.1, hD2, hD1, hD0]; rfl
  have hMidCpi : sMid.cpiHandler = hCpi := by rw [hS_Ix.2.1, hS_I3.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M3.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1, hD2, hD1, hD0]; exact hCpiA.trans hCpi0
  have hMidCid : sMid.callerProgramId = sA.callerProgramId := by rw [hS_Ix.2.2.1, hS_I3.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M3.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1, hS_M0.2.2.1, hD2, hD1, hD0]; rfl
  obtain ⟨_, _, _, proposedMem, hHandCall, hSpPost, hHandPost, _, _, hMemPost⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sMid sPost hSys
  let inv := decodeCpiInvocation sMid.mem buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sMid.callerProgramId sMid.txDataAllocated
  have hEq0 : ∀ (acc : AccountView) (sPrev : SvmState), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 ≤ 2 ^ 64 →
      (∀ x, loMem.toNat ≤ x.toNat → sPrev.mem x = s0.mem x) →
      sPrev.readU64 (acc + ABI.accDataLenOffset) = s0.readU64 (acc + ABI.accDataLenOffset) ∧
      sPrev.mem (acc + ABI.accIsSignerOffset) = s0.mem (acc + ABI.accIsSignerOffset) ∧
      sPrev.mem (acc + ABI.accIsWritableOffset) = s0.mem (acc + ABI.accIsWritableOffset) := fun acc sPrev hLo hNW hEq => by
    have h80 := u64_add_toNat_noWrap (a := acc) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have h1 := u64_add_toNat_noWrap (a := acc) (b := ABI.accIsSignerOffset) (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)
    have h2 := u64_add_toNat_noWrap (a := acc) (b := ABI.accIsWritableOffset) (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
    have : ABI.accDataLenOffset.toNat = 80 := rfl; have : ABI.accIsSignerOffset.toNat = 1 := rfl; have : ABI.accIsWritableOffset.toNat = 2 := rfl
    exact ⟨readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx => hEq x (by unfold inSpan at hx; rw [h80] at hx; omega),
      hEq _ (by rw [h1]; omega), hEq _ (by rw [h2]; omega)⟩
  have hAI2 : ∀ x, loMem.toNat ≤ x.toNat → sI2.mem x = sA.mem x := fun x hx =>
    (hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufO 216 (by decide)] at hin; have : (216 : UInt64).toNat = 216 := rfl; omega)).trans
      ((hLoI1 x hx).trans (hAbv x hx).symm)
  have ⟨hDL0, hSg0, hWr0⟩ := hEq0 src sM3 hSrcOk.1 hSrcOk.2 hLoM3
  have ⟨hDL2, hSg2, hWr2⟩ := hEq0 dst sI1 hDstOk.1 hDstOk.2 hLoI1
  have hInvInfos : inv.infos = [
      { infoPtr := buf + 104, keyPtr := AccountView.keyPtr src, lamportsPtr := src + ABI.accLamportsOffset,
        dataLen := s0.readU64 (src + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr src, ownerPtr := AccountView.ownerPtr src,
        isSigner := s0.mem (src + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (src + ABI.accIsWritableOffset) != 0 },
      { infoPtr := buf + 160, keyPtr := AccountView.keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
        dataLen := sI0.readU64 (mint + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr mint, ownerPtr := AccountView.ownerPtr mint,
        isSigner := sI0.mem (mint + ABI.accIsSignerOffset) != 0, isWritable := sI0.mem (mint + ABI.accIsWritableOffset) != 0 },
      { infoPtr := buf + 216, keyPtr := AccountView.keyPtr dst, lamportsPtr := dst + ABI.accLamportsOffset,
        dataLen := s0.readU64 (dst + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr dst, ownerPtr := AccountView.ownerPtr dst,
        isSigner := s0.mem (dst + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (dst + ABI.accIsWritableOffset) != 0 },
      { infoPtr := buf + 272, keyPtr := AccountView.keyPtr auth, lamportsPtr := auth + ABI.accLamportsOffset,
        dataLen := sI2.readU64 (auth + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr auth, ownerPtr := AccountView.ownerPtr auth,
        isSigner := sI2.mem (auth + ABI.accIsSignerOffset) != 0, isWritable := sI2.mem (auth + ABI.accIsWritableOffset) != 0 }] := by
    show decodeCpiInfos sMid.mem (buf + 104) 4 = _
    rw [← hDL0, ← hSg0, ← hWr0, ← hDL2, ← hSg2, ← hWr2]
    unfold decodeCpiInfos; rw [hInfo0, show buf + 104 + 56 = buf + 160 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo1, show buf + 160 + 56 = buf + 216 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo2, show buf + 216 + 56 = buf + 272 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo3]; rfl
  have hPkAcc : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey sMid p = readPubkey s0 p :=
    fun p h1 h2 => readPubkey_eq_of_memEqRange h2 fun x hx => hMidOutLo x (by unfold inSpan at hx; omega)
  have hProgSpl : isSplTokenV1Inv sMid.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sMid inv, show inv.progKeyPtr = AccountView.keyPtr tokProg from hS_Ix.2.2.2.2.1]
    have := keyPtr_toNat_of_lt (a := tokProg) (by omega); exact (hPkAcc _ (by omega) (by omega)).trans hTok
  have hDefOk : defaultCpiHandler sMid.mem inv = (0, proposedMem) := by
    rw [hMidCpi] at hHandCall; exact (hPol.1 sMid.mem inv (Or.inl hProgSpl)).symm.trans hHandCall
  obtain ⟨_, _, _, hSrcOwn, _, hDstOwn, hSrcSz, hDstSz, _⟩ := defaultCpiHandler_splTransferChecked_ok sMid.mem proposedMem inv _ _ _ _ []
    hProgSpl (by rw [show inv.dataLen = 10 from hS_Ix.2.2.2.2.2.2.2.2.1]; decide)
    (by rw [show inv.dataPtr = buf + 328 from hS_Ix.2.2.2.2.2.2.2.1]; exact hOp12) hInvInfos hDefOk
  have hOwnEq : ∀ acc (_ho : ACC_MEM_LO.toNat ≤ acc.toNat ∧ acc.toNat + 88 ≤ 2 ^ 64),
      memEq32 sMid.mem (AccountView.ownerPtr acc) inv.progKeyPtr → accOwner s0 acc = splTokenProgId := fun acc ho hM => by
    have h1 : accOwner sMid acc = accKey sMid tokProg := by
      unfold accOwner accKey; rw [← show inv.progKeyPtr = AccountView.keyPtr tokProg from hS_Ix.2.2.2.2.1]; exact (memEq32_iff_readPubkey sMid _ _).mp hM
    have := ownerPtr_toNat_of_lt (a := acc) (by omega); have := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    unfold accOwner accKey at h1; rw [hPkAcc _ (by omega) (by omega), hPkAcc _ (by omega) (by omega)] at h1; exact h1.trans hTok
  exact ⟨sMid, sI0, sI2, proposedMem, hSpPost.trans hMidSp, hHandPost.trans (hMidCpi.trans hCpi0.symm),
    hMidSp, hMidCpi, hMidCid, hMidOutA, hMidOutLo, hAI2,
    hS_Ix.2.2.2.2.1, hS_Ix.2.2.2.2.2.2.2.1, hS_Ix.2.2.2.2.2.2.2.2.1, hOp12, hAmt, hInvInfos, hProgSpl, hDefOk, hMemPost,
    hOwnEq src hSrcOk hSrcOwn, hOwnEq dst hDstOk hDstOwn, hSrcSz, hDstSz⟩

theorem splTransfer_any_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg src dst auth : AccountView} {mint a signersPtr amt loMem : UInt64} {dec : UInt8} {s0 sA sPost : SvmState}
    (hCpi0 : s0.cpiHandler = hCpi) (hCpiA : sA.cpiHandler = s0.cpiHandler)
    (hSpA : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hLoBnd : a.toNat ≤ loMem.toNat) (hLoAcc : loMem.toNat ≤ ACC_MEM_LO.toNat)
    (hAbv : ∀ x : UInt64, loMem.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = src) (hA1 : sA.readU64 (a + 8) = mint)
    (hA2 : sA.readU64 (a + 16) = dst) (hA3 : sA.readU64 (a + 24) = auth)
    (hTok : accKey s0 tokProg = splTokenProgId)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 ≤ 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 ≤ 2 ^ 64)
    (hSrcCap : s0.readU64 (src + ABI.accDataLenOffset) = 165 → src.toNat + 88 + 165 ≤ 2 ^ 64)
    (hDstCap : s0.readU64 (dst + ABI.accDataLenOffset) = 165 → dst.toNat + 88 + 165 ≤ 2 ^ 64)
    (hExec : cpiExecTransferCheckedBodyC tokProg a amt dec signersPtr sA = .ok () sPost) :
    sPost.stackSp = a - 344 ∧ sPost.cpiHandler = s0.cpiHandler ∧
    accOwner s0 src = splTokenProgId ∧ accOwner s0 dst = splTokenProgId ∧
    s0.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    (∀ x : UInt64, loMem.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x → ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x → ¬ inSpan (dst + ABI.accLamportsOffset) 8 x → sPost.mem x = s0.mem x) := by
  obtain ⟨sMid, _, _, proposedMem, hSpPost, hHandPost, _, _, _, _, hMidLo, _, _, hInvDP, hInvDL, hOp12, _, hInvInfos, hProgSpl, hDefOk, hMemPost, hSrcOwn, hDstOwn, hSrcLen, hDstLen⟩ :=
    execTransferChecked_base_ok hPol hCpi0 hCpiA hSpA hALo hAHi hLoBnd hLoAcc hAbv hA0 hA1 hA2 hA3 hTok hTokOk hSrcOk hDstOk hExec
  have hSrc165 : src.toNat + 88 + 165 ≤ 2 ^ 64 := hSrcCap hSrcLen
  have hDst165 : dst.toNat + 88 + 165 ≤ 2 ^ 64 := hDstCap hDstLen
  have hSrcD := dataPtr_toNat_of_lt (a := src) (by omega); have hDstD := dataPtr_toNat_of_lt (a := dst) (by omega)
  have hS64 : (AccountView.dataPtr src + 64).toNat + 65 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hSrcD]; have : (64 : UInt64).toNat = 64 := rfl; omega
  have hD64 : (AccountView.dataPtr dst + 64).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hDstD]; have : (64 : UInt64).toNat = 64 := rfl; omega
  have hSLam : (src + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega
  have hDLam : (dst + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega
  have hGF := defaultCpiHandler_splTransferChecked_general_frame sMid.mem proposedMem _ _ _ _ _ [] hProgSpl
    (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInvInfos hDefOk hS64 hD64 hSLam hDLam
  exact ⟨hSpPost, hHandPost, hSrcOwn, hDstOwn, hSrcLen, hDstLen, fun x hx h1 h2 h3 h4 => by
    rw [hMemPost x]
    by_cases hcw : cpiAddrWritable sMid.mem proposedMem
        (decodeCpiInvocation sMid.mem (a - 344) (a - 344 + 104) 4 signersPtr
          (if signersPtr == 0 then 0 else 1) sMid.callerProgramId sMid.txDataAllocated) x = true
    · simp only [hcw, ↓reduceIte]; exact (hGF.2.2 x h1 h2 h3 h4).trans (hMidLo x hx)
    · simp only [hcw, Bool.false_eq_true, ↓reduceIte]; exact hMidLo x hx⟩

theorem splTransfer_checked_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest authority : AccountView} {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 88 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 88 + 10240 < 2 ^ 64)
    (_hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (_hMintNW : mint.toNat + 170 < 2 ^ 64)
    (_hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (_hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hOk : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 376 ∧ sPost.cpiHandler = s0.cpiHandler ∧
    s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr source + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dest + 64) 8 x → ¬ inSpan (source + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (dest + ABI.accLamportsOffset) 8 x → sPost.mem x = s0.mem x) := by
  rw [tokenTransferChecked_eq_bodyC] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨a, s1, hAl, hOk1⟩; rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨haEq, hs1⟩
  have h32 : (32 : UInt64).toNat = 32 := rfl; have hSL : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have haN : a.toNat + 32 = s0.stackSp.toNat := by rw [show a = s0.stackSp - 32 by rw [haEq]; rfl, u64_sub_toNat_noWrap (by omega), h32]; omega
  obtain ⟨sA, hsASp, hsAH, _, hA0, hA1, hA2, hA3, hMem1, hExec⟩ := stack_4u64_step (by omega) hOk1
  have hP := splTransfer_any_frame hPol hHand (by rw [hsAH, hs1]) (by rw [hsASp, hs1]) (by omega) (by omega) (by omega) (Nat.le_refl _)
    (fun x hx => (hMem1 x (Or.inr (by omega))).trans (by rw [hs1])) hA0 hA1 hA2 hA3 hTokId ⟨hTokLo, by omega⟩
    ⟨hSrcLo, by omega⟩ ⟨hDstLo, by omega⟩ (fun _ => by omega) (fun _ => by omega) hExec
  exact ⟨hP.1.trans (UInt64.toNat_inj.mp (by have : (344 : UInt64).toNat = 344 := rfl; have : (376 : UInt64).toNat = 376 := rfl; rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]; omega)), hP.2.1, hP.2.2.2.2⟩

theorem splTransfer_signed_frame_lo
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr loMem : Ptr} {bump : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 448 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoBnd : s0.stackSp.toNat ≤ loMem.toNat) (hLoAcc : loMem.toNat ≤ ACC_MEM_LO.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 ≤ 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 88 ≤ 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 88 ≤ 2 ^ 64)
    (hSrcCap : s0.readU64 (source + ABI.accDataLenOffset) = 165 → source.toNat + 88 + 165 ≤ 2 ^ 64)
    (hDstCap : s0.readU64 (dest + ABI.accDataLenOffset) = 165 → dest.toNat + 88 + 165 ≤ 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 448 ∧ sPost.cpiHandler = s0.cpiHandler ∧
    accOwner s0 source = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    (∀ x : UInt64, loMem.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr source + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dest + 64) 8 x → ¬ inSpan (source + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (dest + ABI.accLamportsOffset) 8 x → sPost.mem x = s0.mem x) := by
  have hHiLt := STACK_MEM_HI.toNat_lt; have h104 : (104 : UInt64).toNat = 104 := rfl
  rw [tokenTransferCheckedSigned_eq_bodyC] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨sbuf, sA, hAl, hOk1⟩
  rw [stackAlloc_ok_iff, show ((104 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 104 by decide] at hAl; rcases hAl with ⟨rfl, rfl⟩
  let sbuf : Ptr := s0.stackSp - 104
  have hSbufN : sbuf.toNat = s0.stackSp.toNat - 104 := u64_sub_toNat_noWrap (by omega)
  obtain ⟨sSbuf, hSpSb, hCpiSb, _, _, hR0, hR8, hR16, hR24, _, hSbOut, hExec⟩ :=
    sbuf104_bind_spec (by change sbuf.toNat + 104 < 2 ^ 64; omega) hOk1
  have hP := splTransfer_any_frame hPol hHand hCpiSb hSpSb (by rw [hSbufN]; omega) (by rw [hSbufN]; omega)
    (by rw [hSbufN]; omega) hLoAcc (fun x hx => hSbOut x (fun hin => by
      rw [show s0.stackSp - 104 = sbuf from rfl] at hin
      unfold inSpanNat at hin; omega))
    hR0 hR8 hR16 hR24 hTokId ⟨hTokLo, hTokNW⟩ ⟨hSrcLo, hSrcNW⟩ ⟨hDstLo, hDstNW⟩ hSrcCap hDstCap hExec
  have hSub344 : ((s0.stackSp - 104) - 344).toNat = (s0.stackSp - 448).toNat := by
    have : (344 : UInt64).toNat = 344 := rfl; have : (448 : UInt64).toNat = 448 := rfl
    rw [show (s0.stackSp - 104 : Ptr) = sbuf from rfl, u64_sub_toNat_noWrap (by rw [hSbufN]; omega), hSbufN, u64_sub_toNat_noWrap (by omega)]
    omega
  have hP1 : sPost.stackSp = s0.stackSp - 448 := by
    have h1 := hP.1; dsimp only at h1; exact h1.trans (UInt64.toNat_inj.mp hSub344)
  exact ⟨hP1, hP.2⟩

theorem splTransfer_signed_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 448 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 88 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 88 + 10240 < 2 ^ 64)
    (_hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (_hMintNW : mint.toNat + 170 < 2 ^ 64)
    (_hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuthority.toNat) (_hAuthNW : pdaAuthority.toNat + 88 < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 448 ∧ sPost.cpiHandler = s0.cpiHandler ∧
    s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr source + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dest + 64) 8 x → ¬ inSpan (source + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (dest + ABI.accLamportsOffset) 8 x → sPost.mem x = s0.mem x) := by
  have hSL : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hP := splTransfer_signed_frame_lo hPol hHand hSpLo hSpHi (by omega) (Nat.le_refl _)
    hTokLo (by omega) hTokId hSrcLo (by omega) hDstLo (by omega) (fun _ => by omega) (fun _ => by omega) hOk
  exact ⟨hP.1, hP.2.1, hP.2.2.2.2⟩

theorem tokenTransferCheckedSigned_perc_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hCpiEq : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok : accKey s tokProg = splTokenProgId)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 ≤ 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    s'.stackSp = s.stackSp - 448 ∧ s'.cpiHandler = s.cpiHandler ∧
    accOwner s src = splTokenProgId ∧ accOwner s dst = splTokenProgId ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x → ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x → ¬ inSpan (dst + ABI.accLamportsOffset) 8 x → s'.mem x = s.mem x) := by
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact splTransfer_signed_frame_lo hPol hCpiEq hSpLo hSpHi (by omega) (by omega)
    hTokOk.1 hTokOk.2 hTok hSrcOk.1 (by omega) hDstOk.1 (by omega)
    (fun h => by have := hSrcOk.2; rw [h, h165] at this; omega)
    (fun h => by have := hDstOk.2; rw [h, h165] at this; omega) hOk

end Percolator.Verify.SvmProofKit





