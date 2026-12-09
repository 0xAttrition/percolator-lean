/- Compiled insurance-handler contracts and their refinement into insurance pool traces. -/
import Percolator.Layout
import LeanSVM.Verify
import Percolator.InsuranceModule
import LeanSVM.Verify.TypedArrayExt
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedAccounts
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.ProRata
import LeanSVM.Verify.SharePool
import LeanSVM.Verify.MathSpecs
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.CalleeLink

namespace Percolator.Verify.TypedInsuranceSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule Percolator.Verify

/-! ### Handler execution lemmas -/

/-- Pointer range `[p, p + len)` resides in Agave account/input memory (`≥ STACK_MEM_HI`) without 64-bit wrap. -/
def inAccMem (p : Ptr) (len : Nat) : Prop :=
  STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + len < 2 ^ 64

theorem inAccMem_sub {p off : UInt64} {len w : Nat}
    (hM : inAccMem p len) (hFit : off.toNat + w ≤ len) : inAccMem (p + off) w := by
  have hAdd := u64_add_toNat_noWrap (a := p) (b := off) (by have := hM.2; omega)
  exact ⟨by have := hM.1; omega, by have := hM.2; omega⟩

private theorem stack_frame_readU64 {s t : SvmState} {p : Ptr}
    (hm : inAccMem p 8) (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_mem_eq_outside (Nat.le_of_lt hm.2) h (fun _ hx => by have := hm.1; exact Nat.not_lt.mpr (Nat.le_trans this hx.1))

private theorem stack_frame_readU32 {s t : SvmState} {p : Ptr}
    (hm : inAccMem p 4) (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    t.readU32 p = s.readU32 p :=
  readU32_eq_of_mem_eq_outside (Nat.le_of_lt hm.2) h (fun _ hx => by have := hm.1; exact Nat.not_lt.mpr (Nat.le_trans this hx.1))

private theorem stack_frame_readPubkey {s t : SvmState} {p : Ptr}
    (hm : inAccMem p 32) (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    readPubkey t p = readPubkey s p :=
  readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt hm.2) h (fun _ hx => by have := hm.1; exact Nat.not_lt.mpr (Nat.le_trans this hx.1))

private theorem peel_parseIx {β : Type} {input : Ptr} {f : _ → SolanaM β} {r : β} {s s' : SvmState}
    (h : (parseIxOnly input >>= f) s = .ok r s') :
    ∃ n acc0 ix progId, parseIxOnly input s = .ok (n, acc0, ix, progId) s ∧ f (n, acc0, ix, progId) s = .ok r s' := by
  rcases (do_bind_pure_ok_iff (PureM.parseIxOnly input) f r s s').mp h with ⟨⟨n, a, ix, p⟩, h1, k1⟩; exact ⟨n, a, ix, p, h1, k1⟩

private theorem peel_nonDup {β : Type} {a : AccountView} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (InsuranceModule.requireNonDup a >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩
  rcases (AccountView.requireNonDup_ok_iff a PErr.aliasedAccounts _ _).mp h1 with ⟨_, rfl⟩; exact k1

private theorem peel_signer {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isSigner a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ f () s = .ok r s' := by
  obtain ⟨hb, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_isSigner_ok h)
  exact ⟨bne_iff_ne.mp hb, h⟩

private theorem peel_writable {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isWritable a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧ f () s = .ok r s' := by
  obtain ⟨hb, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_isWritable_ok h)
  exact ⟨bne_iff_ne.mp hb, h⟩

private theorem peel_keyEq {β : Type} {a b err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pubkeyEq a b >>= fun eq => SolanaM.require eq err >>= f) s = .ok r s') :
    readPubkey s a = readPubkey s b ∧ f () s = .ok r s' := by
  obtain ⟨heq, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_pubkeyEq_ok h)
  exact ⟨of_decide_eq_true heq, h⟩

private theorem peel_checkInsPool {β : Type} {pool : AccountView} {progId : Ptr} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkInsPool pool progId >>= f) s = .ok r s') :
    accOwner s pool = readPubkey s progId ∧ InsPoolOff.size.toNat ≤ (s.readU64 (pool + ABI.accDataLenOffset)).toNat ∧
    s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; unfold checkInsPool AccountView.dataLen at h1
  have ⟨hOwn, h1⟩ := peel_keyEq h1; have ⟨hLenB, h1⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_rawLoadU64_ok h1)
  rcases (do_bind_ok_iff ..).mp h1 with ⟨_, _, hm, hr⟩
  rcases do_readU32_ok hm with ⟨rfl, rfl⟩; rcases (do_require_ok_iff ..).mp hr with ⟨hMagB, rfl⟩
  exact ⟨hOwn, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLenB), beq_iff_eq.mp hMagB, k1⟩

private theorem ins_getClockSlot_eq (r : UInt64) (s s' : SvmState)
    (h : InsuranceModule.getClockSlot s = .ok r s') : LeanSVM.getClockSlot s = .ok r s' := by
  unfold InsuranceModule.getClockSlot at h; unfold LeanSVM.getClockSlot LeanSVM.getClock
  simp only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at h ⊢; exact h

private theorem pubkeyCopy_stackSp (dst src : Ptr) (s s' : SvmState) (h : pubkeyCopy dst src s = .ok () s') : s'.stackSp = s.stackSp := by
  unfold pubkeyCopy at h; simp only [bind_ok_iff, rawLoadU64_ok_iff, rawStoreU64_ok_iff] at h
  rcases h with ⟨_, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, rfl⟩; rfl

private theorem pubkeyCopy_meta {dst src : Ptr} {s s' : SvmState}
    (h : pubkeyCopy dst src s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId := by
  unfold pubkeyCopy at h
  simp only [bind_ok_iff, rawLoadU64_ok_iff, rawStoreU64_ok_iff] at h
  rcases h with ⟨_, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, rfl⟩
  exact ⟨rfl, rfl⟩

private theorem zeroWords_stackSp (base off nWords : UInt64) (s s' : SvmState)
    (h : LeanSVM.CPI.zeroWords base off nWords s = .ok () s') : s'.stackSp = s.stackSp := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64), nw.toNat = n →
      ∀ s s', LeanSVM.CPI.zeroWords base o nw s = .ok () s' → s'.stackSp = s.stackSp from this nWords.toNat off nWords rfl s s' h
  intro n; induction n with
  | zero =>
    intro o nw hnw s s' hok; have h0 : nw = 0 := UInt64.toNat_inj.mp hnw; subst h0
    unfold LeanSVM.CPI.zeroWords at hok; simp only [beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at hok; exact congrArg SvmState.stackSp hok.2
  | succ k ih =>
    intro o nw hnw s s' hok; have hne : ¬ (nw == 0) = true := fun h0 => by have := beq_iff_eq.mp h0; subst this; simp at hnw
    unfold LeanSVM.CPI.zeroWords at hok; simp only [hne] at hok; have h1 : (1 : UInt64).toNat = 1 := rfl
    exact ih (o + 8) (nw - 1) (by rw [u64_sub_toNat_noWrap (by omega), h1]; omega) (s.writeU64 (base + o) 0) s' (SvmPeel.bind_storeU64_ok hok)

private theorem readBytes_eq_of_memEq {s1 s2 : SvmState} :
    ∀ (n : Nat) (p : UInt64), p.toNat + n ≤ 2 ^ 64 →
    (∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + n → s1.mem x = s2.mem x) → s1.readBytes p n = s2.readBytes p n
  | 0, _, _, _ => rfl
  | 1, p, _, hEq => by simp [SvmState.readBytes, SvmState.readU8, hEq p (Nat.le_refl _) (by omega)]
  | k + 2, p, hNW, hEq => by
    simp only [SvmState.readBytes, SvmState.readU8]; rw [hEq p (Nat.le_refl _) (by omega)]; congr 1
    have hP1 : (p + 1).toNat = p.toNat + 1 := by rw [u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)]; rfl
    exact readBytes_eq_of_memEq (k + 1) (p + 1) (by omega) (fun x hLo hHi => hEq x (by omega) (by omega))

private theorem cpiBuf_add {buf : UInt64} {sz : Nat}
    (hB : buf.toNat + sz ≤ STACK_MEM_HI.toNat) (k : UInt64) (kn : Nat) (hk : k.toNat = kn) (hle : kn ≤ sz) :
    (buf + k).toNat = buf.toNat + kn := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  rw [u64_add_toNat_noWrap (by omega), hk]

private theorem peel_writeMeta_s {β : Type} {ptr : Ptr} {acc : AccountView} {w sg : UInt8}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState} (hNW : ptr.toNat + 16 ≤ 2 ^ 64)
    (h : (CPI.writeMeta ptr acc w sg >>= f) s = .ok r s') :
    ∃ s1, s1.stackSp = s.stackSp ∧ s1.cpiHandler = s.cpiHandler ∧
      s1.callerProgramId = s.callerProgramId ∧ s1.txDataAllocated = s.txDataAllocated ∧
      s1.readU64 ptr = AccountView.keyPtr acc ∧ s1.mem (ptr + 8) = w ∧ s1.mem (ptr + 9) = sg ∧
      (∀ x : UInt64, ¬ inSpanNat ptr 10 x → s1.mem x = s.mem x) ∧ f () s1 = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, hW, k1⟩
  have hS := writeMeta_ok_spec ptr acc w sg s s1 hNW hW
  exact ⟨s1, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2, k1⟩

private theorem peel_writeAccInfo_s {β : Type} {ptr : Ptr} {acc : AccountView}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState} (hNW : ptr.toNat + 56 ≤ 2 ^ 64)
    (h : (CPI.writeAccountInfo ptr acc >>= f) s = .ok r s') :
    ∃ s1, s1.stackSp = s.stackSp ∧ s1.cpiHandler = s.cpiHandler ∧
      s1.callerProgramId = s.callerProgramId ∧ s1.txDataAllocated = s.txDataAllocated ∧
      s1.readU64 ptr = AccountView.keyPtr acc ∧ s1.readU64 (ptr + 8) = acc + ABI.accLamportsOffset ∧
      s1.readU64 (ptr + 16) = s.readU64 (acc + ABI.accDataLenOffset) ∧
      s1.readU64 (ptr + 24) = AccountView.dataPtr acc ∧ s1.readU64 (ptr + 32) = AccountView.ownerPtr acc ∧
      s1.mem (ptr + 48) = s.mem (acc + ABI.accIsSignerOffset) ∧
      s1.mem (ptr + 49) = s.mem (acc + ABI.accIsWritableOffset) ∧
      (∀ x : UInt64, ¬ inSpanNat ptr 51 x → s1.mem x = s.mem x) ∧ f () s1 = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, hW, k1⟩
  have hS := writeAccountInfo_ok_spec ptr acc s s1 hNW hW
  exact ⟨s1, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.2.2.2.2, k1⟩

private theorem peel_writeInst_s {β : Type} {ptr pk mp nm dp dl : UInt64}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState} (hNW : ptr.toNat + 40 ≤ 2 ^ 64)
    (h : (CPI.writeInstruction ptr pk mp nm dp dl >>= f) s = .ok r s') :
    ∃ s1, s1.stackSp = s.stackSp ∧ s1.cpiHandler = s.cpiHandler ∧
      s1.callerProgramId = s.callerProgramId ∧ s1.txDataAllocated = s.txDataAllocated ∧
      s1.readU64 ptr = pk ∧ s1.readU64 (ptr + 8) = mp ∧ s1.readU64 (ptr + 16) = nm ∧
      s1.readU64 (ptr + 24) = dp ∧ s1.readU64 (ptr + 32) = dl ∧
      (∀ x : UInt64, ¬ inSpanNat ptr 40 x → s1.mem x = s.mem x) ∧ f () s1 = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, hW, k1⟩
  have hS := writeInstruction_ok_spec ptr pk mp nm dp dl s s1 hNW hW
  exact ⟨s1, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2, k1⟩

private theorem writeInsPoolPdaSeeds_ok {sbuf mktKeyPtr cooldownPtr : Ptr} {bump : UInt8} {ret : Ptr} {s s' : SvmState}
    (hSbufNe : sbuf ≠ 0) (hB : sbuf.toNat + 96 ≤ STACK_MEM_HI.toNat)
    (hMktMem : inAccMem mktKeyPtr 32) (hCdMem : inAccMem cooldownPtr 8)
    (h : writeInsPoolPdaSeeds sbuf mktKeyPtr cooldownPtr bump s = .ok ret s') :
    ret = sbuf + 80 ∧ s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    (∀ x : UInt64, ¬ inSpanNat sbuf 96 x → s'.mem x = s.mem x) ∧
    s'.readU64 (sbuf + 80) = sbuf + 16 ∧ s'.readU64 (sbuf + 88) = 4 ∧
    decodeSignerSeedGroup s'.mem (sbuf + 16) 4 =
      some (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (readPubkey s mktKeyPtr) ++
        u64ToLeBytes (s.readU64 cooldownPtr) ++ [bump]) := by
  unfold writeInsPoolPdaSeeds at h
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU8_ok h
  iterate 10 replace h := SvmPeel.bind_storeU64_ok h
  simp only [u64_add_assoc, show (16 : UInt64) + 0 = 16 from rfl,
    show (16 : UInt64) + 8 = 24 from rfl, show (16 : UInt64) + 16 = 32 from rfl,
    show (16 : UInt64) + 24 = 40 from rfl, show (16 : UInt64) + 32 = 48 from rfl,
    show (16 : UInt64) + 40 = 56 from rfl, show (16 : UInt64) + 48 = 64 from rfl,
    show (16 : UInt64) + 56 = 72 from rfl, show (80 : UInt64) + 0 = 80 from rfl,
    show (80 : UInt64) + 8 = 88 from rfl] at h
  obtain ⟨rfl, rfl⟩ := (do_pure_ok_iff ..).mp h
  let sF := s.writeU64 (sbuf + 0) TAG_INS_POOL |>.writeU8 (sbuf + 8) bump
    |>.writeU64 (sbuf + 16) sbuf |>.writeU64 (sbuf + 24) 8
    |>.writeU64 (sbuf + 32) mktKeyPtr |>.writeU64 (sbuf + 40) 32
    |>.writeU64 (sbuf + 48) cooldownPtr |>.writeU64 (sbuf + 56) 8
    |>.writeU64 (sbuf + 64) (sbuf + 8) |>.writeU64 (sbuf + 72) 1
    |>.writeU64 (sbuf + 80) (sbuf + 16) |>.writeU64 (sbuf + 88) 4
  have hAdd : ∀ k : UInt64, k.toNat ≤ 96 → (sbuf + k).toNat = sbuf.toNat + k.toNat :=
    fun k hk => u64_add_toNat_noWrap (by omega)
  have hFlat : ∀ (st : SvmState) (k v : UInt64), k.toNat + 8 ≤ 96 →
      ∀ x : UInt64, ¬ inSpanNat sbuf 96 x → (st.writeU64 (sbuf + k) v).mem x = st.mem x :=
    fun st k v hk x hx => mem_writeU64_outside_span st _ x v (by rw [hAdd k (by omega)]; omega)
      (fun hin => hx ⟨by have := hin.1; rw [hAdd k (by omega)] at this; omega,
                      by have := hin.2; rw [hAdd k (by omega)] at this; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
  have hFlat8 : ∀ (st : SvmState) (k : UInt64) (v : UInt8), k.toNat < 96 →
      ∀ x : UInt64, ¬ inSpanNat sbuf 96 x → (st.writeU8 (sbuf + k) v).mem x = st.mem x :=
    fun st k v hk x hx => mem_writeU8_ne st _ x v (fun heq => hx ⟨by rw [heq, hAdd k (by omega)]; omega,
      by rw [heq, hAdd k (by omega)]; omega⟩)
  have hOut : ∀ x, ¬ inSpanNat sbuf 96 x → sF.mem x = s.mem x := by
    intro x hx
    dsimp only [sF]
    rw [hFlat _ 88 _ (by decide) x hx, hFlat _ 80 _ (by decide) x hx, hFlat _ 72 _ (by decide) x hx,
        hFlat _ 64 _ (by decide) x hx, hFlat _ 56 _ (by decide) x hx, hFlat _ 48 _ (by decide) x hx,
        hFlat _ 40 _ (by decide) x hx, hFlat _ 32 _ (by decide) x hx, hFlat _ 24 _ (by decide) x hx,
        hFlat _ 16 _ (by decide) x hx, hFlat8 _ 8 _ (by decide) x hx, hFlat _ 0 _ (by decide) x hx]
  have hRd64 : ∀ (st : SvmState) (k1 k2 v : UInt64), k1.toNat + 8 ≤ 96 → k2.toNat + 8 ≤ 96 →
      (k1.toNat + 8 ≤ k2.toNat ∨ k2.toNat + 8 ≤ k1.toNat) →
      (st.writeU64 (sbuf + k1) v).readU64 (sbuf + k2) = st.readU64 (sbuf + k2) := fun st k1 k2 v hk1 hk2 hD => by
    have h1 := hAdd k1 (by omega); have h2 := hAdd k2 (by omega)
    refine readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) ?_
    unfold spansDisjoint; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hRd8 : ∀ (st : SvmState) (k1 k2 : UInt64) (v : UInt64), k1.toNat + 8 ≤ 96 → k2.toNat < 96 →
      (k2.toNat < k1.toNat ∨ k1.toNat + 8 ≤ k2.toNat) →
      (st.writeU64 (sbuf + k1) v).mem (sbuf + k2) = st.mem (sbuf + k2) := fun st k1 k2 v hk1 hk2 hD => by
    have h1 := hAdd k1 (by omega); have h2 := hAdd k2 (by omega)
    refine mem_writeU64_outside_span st _ _ v (by omega) ?_
    unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hFields : sF.readU64 (sbuf + 80) = sbuf + 16 ∧ sF.readU64 (sbuf + 88) = 4 ∧
      sF.readU64 (sbuf + 16) = sbuf ∧ sF.readU64 (sbuf + 24) = 8 ∧
      sF.readU64 (sbuf + 32) = mktKeyPtr ∧ sF.readU64 (sbuf + 40) = 32 ∧
      sF.readU64 (sbuf + 48) = cooldownPtr ∧ sF.readU64 (sbuf + 56) = 8 ∧
      sF.readU64 (sbuf + 64) = sbuf + 8 ∧ sF.readU64 (sbuf + 72) = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      dsimp only [sF]; repeat rw [hRd64 _ _ _ _ (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _)
  have hTag : sF.readU64 sbuf = TAG_INS_POOL := by
    have hZ : sF.readU64 (sbuf + 0) = TAG_INS_POOL := by
      dsimp only [sF]; repeat rw [hRd64 _ _ _ _ (by decide) (by decide) (by decide)]
      rw [readU64_eq_of_memEqRange (s2 := s.writeU64 (sbuf + 0) TAG_INS_POOL) (by rw [u64_add_0]; omega)
        (fun x hx => mem_writeU8_ne _ _ x _ (fun heq => by
          unfold inSpan at hx; rw [heq, u64_add_0, hAdd 8 (by decide)] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)),
        SvmState.readU64_writeU64_same]
    rwa [u64_add_0] at hZ
  have hBump : sF.mem (sbuf + 8) = bump := by
    dsimp only [sF]; repeat rw [hRd8 _ _ _ _ (by decide) (by decide) (by decide)]
    exact mem_writeU8_same _ _ _
  have hMktBytes : memReadBytes sF.mem mktKeyPtr 32 = pubkeyToBytes (readPubkey s mktKeyPtr) := by
    have hEq : sF.readBytes mktKeyPtr 32 = s.readBytes mktKeyPtr 32 :=
      readBytes_eq_of_memEq 32 mktKeyPtr (Nat.le_of_lt hMktMem.2)
        (fun x hLo _ => hOut x (fun hin => by have := hMktMem.1; have := hin.2; omega))
    exact hEq.trans (memReadBytes_32_eq_pubkeyToBytes s mktKeyPtr)
  have hCdBytes : memReadBytes sF.mem cooldownPtr 8 = u64ToLeBytes (s.readU64 cooldownPtr) := by
    have hEq : sF.readU64 cooldownPtr = s.readU64 cooldownPtr :=
      readU64_eq_of_memEqRange (Nat.le_of_lt hCdMem.2)
        (fun x hx => hOut x (fun hin => by unfold inSpan at hx; have := hCdMem.1; have := hin.2; omega))
    rw [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64, hEq]
  have hTagBytes : memReadBytes sF.mem sbuf 8 = u64ToLeBytes TAG_INS_POOL := by
    rw [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64, hTag]
  have hBumpBytes : memReadBytes sF.mem (sbuf + 8) 1 = [bump] := by
    simp only [memReadBytes, hBump]
  have hSbufNe0 : (sbuf == 0) = false := beq_eq_false_iff_ne.mpr hSbufNe
  have hMktNe0 : (mktKeyPtr == 0) = false := beq_eq_false_iff_ne.mpr fun h0 => by
    have := hMktMem.1; rw [h0] at this; simp at this; omega
  have hCdNe0 : (cooldownPtr == 0) = false := beq_eq_false_iff_ne.mpr fun h0 => by
    have := hCdMem.1; rw [h0] at this; simp at this; omega
  have hSbuf8Ne0 : (sbuf + 8 == 0) = false := beq_eq_false_iff_ne.mpr fun h0 => by
    have := congrArg UInt64.toNat h0; rw [hAdd 8 (by decide)] at this; simp at this
  refine ⟨rfl, rfl, rfl, rfl, rfl, hOut, hFields.1, hFields.2.1, ?_⟩
  change decodeSignerSeedGroup sF.mem (sbuf + 16) 4 = _
  have hG0 : ((8 : UInt64) > MAX_PDA_SEED_LEN || ((8 : UInt64) != 0 && sbuf == 0)) = false := by
    rw [hSbufNe0]; decide
  have hG1 : ((32 : UInt64) > MAX_PDA_SEED_LEN || ((32 : UInt64) != 0 && mktKeyPtr == 0)) = false := by
    rw [hMktNe0]; decide
  have hG2 : ((8 : UInt64) > MAX_PDA_SEED_LEN || ((8 : UInt64) != 0 && cooldownPtr == 0)) = false := by
    rw [hCdNe0]; decide
  have hG3 : ((1 : UInt64) > MAX_PDA_SEED_LEN || ((1 : UInt64) != 0 && sbuf + 8 == 0)) = false := by
    rw [hSbuf8Ne0]; decide
  simp only [decodeSignerSeedGroup, memReadU64_eq_readU64, u64_add_assoc,
    show (16 : UInt64) + 8 = 24 from rfl, show (16 : UInt64) + 16 = 32 from rfl,
    show (32 : UInt64) + 8 = 40 from rfl, show (32 : UInt64) + 16 = 48 from rfl,
    show (48 : UInt64) + 8 = 56 from rfl, show (48 : UInt64) + 16 = 64 from rfl,
    show (64 : UInt64) + 8 = 72 from rfl,
    hFields.2.2.1, hFields.2.2.2.1, hFields.2.2.2.2.1, hFields.2.2.2.2.2.1,
    hFields.2.2.2.2.2.2.1, hFields.2.2.2.2.2.2.2.1,
    hFields.2.2.2.2.2.2.2.2.1, hFields.2.2.2.2.2.2.2.2.2,
    hG0, hG1, hG2, hG3, Bool.false_eq_true, ↓reduceIte,
    show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl,
    show (1 : UInt64).toNat = 1 from rfl,
    hTagBytes, hMktBytes, hCdBytes, hBumpBytes, List.append_nil, List.append_assoc]

private theorem writeInsPoolPdaSeeds5_ok {sbuf mktKeyPtr cooldownPtr delayPtr : Ptr} {bump : UInt8}
    {s s' : SvmState} (hSbufNe : sbuf ≠ 0) (hB : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat)
    (hMktMem : inAccMem mktKeyPtr 32) (hCdMem : inAccMem cooldownPtr 8) (hDelMem : inAccMem delayPtr 8)
    (h : writeInsPoolPdaSeeds5 sbuf mktKeyPtr cooldownPtr delayPtr bump s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    (∀ x : UInt64, ¬ inSpanNat sbuf 176 x → s'.mem x = s.mem x) ∧
    s'.readU64 (sbuf + 80) = sbuf + 96 ∧ s'.readU64 (sbuf + 88) = 5 ∧
    decodeSignerSeedGroup s'.mem (sbuf + 96) 5 =
      some (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (readPubkey s mktKeyPtr) ++
        u64ToLeBytes (s.readU64 cooldownPtr) ++ u64ToLeBytes (s.readU64 delayPtr) ++ [bump]) := by
  unfold writeInsPoolPdaSeeds5 at h
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU8_ok h
  iterate 11 replace h := SvmPeel.bind_storeU64_ok h
  have h' := (storeU64_ok_iff ..).mp h
  simp only [u64_add_assoc, show (96 : UInt64) + 0 = 96 from rfl,
    show (96 : UInt64) + 8 = 104 from rfl, show (96 : UInt64) + 16 = 112 from rfl,
    show (96 : UInt64) + 24 = 120 from rfl, show (96 : UInt64) + 32 = 128 from rfl,
    show (96 : UInt64) + 40 = 136 from rfl, show (96 : UInt64) + 48 = 144 from rfl,
    show (96 : UInt64) + 56 = 152 from rfl, show (96 : UInt64) + 64 = 160 from rfl,
    show (96 : UInt64) + 72 = 168 from rfl, show (80 : UInt64) + 0 = 80 from rfl,
    show (80 : UInt64) + 8 = 88 from rfl] at h'
  let sF := s.writeU64 (sbuf + 0) TAG_INS_POOL |>.writeU8 (sbuf + 8) bump
    |>.writeU64 (sbuf + 96) sbuf |>.writeU64 (sbuf + 104) 8
    |>.writeU64 (sbuf + 112) mktKeyPtr |>.writeU64 (sbuf + 120) 32
    |>.writeU64 (sbuf + 128) cooldownPtr |>.writeU64 (sbuf + 136) 8
    |>.writeU64 (sbuf + 144) delayPtr |>.writeU64 (sbuf + 152) 8
    |>.writeU64 (sbuf + 160) (sbuf + 8) |>.writeU64 (sbuf + 168) 1
    |>.writeU64 (sbuf + 80) (sbuf + 96) |>.writeU64 (sbuf + 88) 5
  have hs' : s' = sF := h'
  subst hs'
  have hAdd : ∀ k : UInt64, k.toNat ≤ 176 → (sbuf + k).toNat = sbuf.toNat + k.toNat :=
    fun k hk => u64_add_toNat_noWrap (by omega)
  have hFlat : ∀ (st : SvmState) (k v : UInt64), k.toNat + 8 ≤ 176 →
      ∀ x : UInt64, ¬ inSpanNat sbuf 176 x → (st.writeU64 (sbuf + k) v).mem x = st.mem x :=
    fun st k v hk x hx => mem_writeU64_outside_span st _ x v (by rw [hAdd k (by omega)]; omega)
      (fun hin => hx ⟨by have := hin.1; rw [hAdd k (by omega)] at this; omega,
                      by have := hin.2; rw [hAdd k (by omega)] at this; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
  have hFlat8 : ∀ (st : SvmState) (k : UInt64) (v : UInt8), k.toNat < 176 →
      ∀ x : UInt64, ¬ inSpanNat sbuf 176 x → (st.writeU8 (sbuf + k) v).mem x = st.mem x :=
    fun st k v hk x hx => mem_writeU8_ne st _ x v (fun heq => hx ⟨by rw [heq, hAdd k (by omega)]; omega,
      by rw [heq, hAdd k (by omega)]; omega⟩)
  have hOut : ∀ x, ¬ inSpanNat sbuf 176 x → sF.mem x = s.mem x := by
    intro x hx
    dsimp only [sF]
    rw [hFlat _ 88 _ (by decide) x hx, hFlat _ 80 _ (by decide) x hx, hFlat _ 168 _ (by decide) x hx,
        hFlat _ 160 _ (by decide) x hx, hFlat _ 152 _ (by decide) x hx, hFlat _ 144 _ (by decide) x hx,
        hFlat _ 136 _ (by decide) x hx, hFlat _ 128 _ (by decide) x hx, hFlat _ 120 _ (by decide) x hx,
        hFlat _ 112 _ (by decide) x hx, hFlat _ 104 _ (by decide) x hx, hFlat _ 96 _ (by decide) x hx,
        hFlat8 _ 8 _ (by decide) x hx, hFlat _ 0 _ (by decide) x hx]
  have hRd64 : ∀ (st : SvmState) (k1 k2 v : UInt64), k1.toNat + 8 ≤ 176 → k2.toNat + 8 ≤ 176 →
      (k1.toNat + 8 ≤ k2.toNat ∨ k2.toNat + 8 ≤ k1.toNat) →
      (st.writeU64 (sbuf + k1) v).readU64 (sbuf + k2) = st.readU64 (sbuf + k2) := fun st k1 k2 v hk1 hk2 hD => by
    have h1 := hAdd k1 (by omega); have h2 := hAdd k2 (by omega)
    refine readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) ?_
    unfold spansDisjoint; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hRd8 : ∀ (st : SvmState) (k1 k2 : UInt64) (v : UInt64), k1.toNat + 8 ≤ 176 → k2.toNat < 176 →
      (k2.toNat < k1.toNat ∨ k1.toNat + 8 ≤ k2.toNat) →
      (st.writeU64 (sbuf + k1) v).mem (sbuf + k2) = st.mem (sbuf + k2) := fun st k1 k2 v hk1 hk2 hD => by
    have h1 := hAdd k1 (by omega); have h2 := hAdd k2 (by omega)
    refine mem_writeU64_outside_span st _ _ v (by omega) ?_
    unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hFields : sF.readU64 (sbuf + 80) = sbuf + 96 ∧ sF.readU64 (sbuf + 88) = 5 ∧
      sF.readU64 (sbuf + 96) = sbuf ∧ sF.readU64 (sbuf + 104) = 8 ∧
      sF.readU64 (sbuf + 112) = mktKeyPtr ∧ sF.readU64 (sbuf + 120) = 32 ∧
      sF.readU64 (sbuf + 128) = cooldownPtr ∧ sF.readU64 (sbuf + 136) = 8 ∧
      sF.readU64 (sbuf + 144) = delayPtr ∧ sF.readU64 (sbuf + 152) = 8 ∧
      sF.readU64 (sbuf + 160) = sbuf + 8 ∧ sF.readU64 (sbuf + 168) = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      dsimp only [sF]; repeat rw [hRd64 _ _ _ _ (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _)
  have hTag : sF.readU64 sbuf = TAG_INS_POOL := by
    have hZ : sF.readU64 (sbuf + 0) = TAG_INS_POOL := by
      dsimp only [sF]; repeat rw [hRd64 _ _ _ _ (by decide) (by decide) (by decide)]
      rw [readU64_eq_of_memEqRange (s2 := s.writeU64 (sbuf + 0) TAG_INS_POOL) (by rw [u64_add_0]; omega)
        (fun x hx => mem_writeU8_ne _ _ x _ (fun heq => by
          unfold inSpan at hx; rw [heq, u64_add_0, hAdd 8 (by decide)] at hx
          have : (8 : UInt64).toNat = 8 := rfl; omega)),
        SvmState.readU64_writeU64_same]
    rwa [u64_add_0] at hZ
  have hBump : sF.mem (sbuf + 8) = bump := by
    dsimp only [sF]; repeat rw [hRd8 _ _ _ _ (by decide) (by decide) (by decide)]
    exact mem_writeU8_same _ _ _
  have hMktBytes : memReadBytes sF.mem mktKeyPtr 32 = pubkeyToBytes (readPubkey s mktKeyPtr) := by
    have hEq : sF.readBytes mktKeyPtr 32 = s.readBytes mktKeyPtr 32 :=
      readBytes_eq_of_memEq 32 mktKeyPtr (Nat.le_of_lt hMktMem.2)
        (fun x hLo _ => hOut x (fun hin => by have := hMktMem.1; have := hin.2; omega))
    exact hEq.trans (memReadBytes_32_eq_pubkeyToBytes s mktKeyPtr)
  have hU64Bytes : ∀ p : Ptr, inAccMem p 8 →
      memReadBytes sF.mem p 8 = u64ToLeBytes (s.readU64 p) := fun p hp => by
    have hEq : sF.readU64 p = s.readU64 p :=
      readU64_eq_of_memEqRange (Nat.le_of_lt hp.2)
        (fun x hx => hOut x (fun hin => by unfold inSpan at hx; have := hp.1; have := hin.2; omega))
    rw [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64, hEq]
  have hTagBytes : memReadBytes sF.mem sbuf 8 = u64ToLeBytes TAG_INS_POOL := by
    rw [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64, hTag]
  have hBumpBytes : memReadBytes sF.mem (sbuf + 8) 1 = [bump] := by
    simp only [memReadBytes, hBump]
  have hSbufNe0 : (sbuf == 0) = false := beq_eq_false_iff_ne.mpr hSbufNe
  have hNe0 : ∀ p : Ptr, inAccMem p 8 → (p == 0) = false := fun p hp =>
    beq_eq_false_iff_ne.mpr fun h0 => by have := hp.1; rw [h0] at this; simp at this; omega
  have hMktNe0 : (mktKeyPtr == 0) = false := beq_eq_false_iff_ne.mpr fun h0 => by
    have := hMktMem.1; rw [h0] at this; simp at this; omega
  have hSbuf8Ne0 : (sbuf + 8 == 0) = false := beq_eq_false_iff_ne.mpr fun h0 => by
    have := congrArg UInt64.toNat h0; rw [hAdd 8 (by decide)] at this; simp at this
  refine ⟨rfl, rfl, rfl, rfl, hOut, hFields.1, hFields.2.1, ?_⟩
  change decodeSignerSeedGroup sF.mem (sbuf + 96) 5 = _
  have hG0 : ((8 : UInt64) > MAX_PDA_SEED_LEN || ((8 : UInt64) != 0 && sbuf == 0)) = false := by
    rw [hSbufNe0]; decide
  have hG1 : ((32 : UInt64) > MAX_PDA_SEED_LEN || ((32 : UInt64) != 0 && mktKeyPtr == 0)) = false := by
    rw [hMktNe0]; decide
  have hG2 : ((8 : UInt64) > MAX_PDA_SEED_LEN || ((8 : UInt64) != 0 && cooldownPtr == 0)) = false := by
    rw [hNe0 _ hCdMem]; decide
  have hG3 : ((8 : UInt64) > MAX_PDA_SEED_LEN || ((8 : UInt64) != 0 && delayPtr == 0)) = false := by
    rw [hNe0 _ hDelMem]; decide
  have hG4 : ((1 : UInt64) > MAX_PDA_SEED_LEN || ((1 : UInt64) != 0 && sbuf + 8 == 0)) = false := by
    rw [hSbuf8Ne0]; decide
  simp only [decodeSignerSeedGroup, memReadU64_eq_readU64, u64_add_assoc,
    show (96 : UInt64) + 8 = 104 from rfl, show (96 : UInt64) + 16 = 112 from rfl,
    show (112 : UInt64) + 8 = 120 from rfl, show (112 : UInt64) + 16 = 128 from rfl,
    show (128 : UInt64) + 8 = 136 from rfl, show (128 : UInt64) + 16 = 144 from rfl,
    show (144 : UInt64) + 8 = 152 from rfl, show (144 : UInt64) + 16 = 160 from rfl,
    show (160 : UInt64) + 8 = 168 from rfl,
    hFields.2.2.1, hFields.2.2.2.1, hFields.2.2.2.2.1, hFields.2.2.2.2.2.1,
    hFields.2.2.2.2.2.2.1, hFields.2.2.2.2.2.2.2.1, hFields.2.2.2.2.2.2.2.2.1,
    hFields.2.2.2.2.2.2.2.2.2.1, hFields.2.2.2.2.2.2.2.2.2.2.1, hFields.2.2.2.2.2.2.2.2.2.2.2,
    hG0, hG1, hG2, hG3, hG4, Bool.false_eq_true, ↓reduceIte,
    show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl,
    show (1 : UInt64).toNat = 1 from rfl,
    hTagBytes, hMktBytes, hU64Bytes _ hCdMem, hU64Bytes _ hDelMem, hBumpBytes,
    List.append_nil, List.append_assoc]

private theorem writeInsPoolPdaSeedsD_ok {sbuf mktKeyPtr cooldownPtr delayPtr : Ptr} {bump : UInt8}
    {s s' : SvmState} (hSbufNe : sbuf ≠ 0) (hB : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat)
    (hMktMem : inAccMem mktKeyPtr 32) (hCdMem : inAccMem cooldownPtr 8) (hDelMem : inAccMem delayPtr 8)
    (h : writeInsPoolPdaSeedsD sbuf mktKeyPtr cooldownPtr delayPtr bump s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    (∀ x : UInt64, ¬ inSpanNat sbuf 176 x → s'.mem x = s.mem x) ∧
    ∃ sp n : UInt64, s'.readU64 (sbuf + 80) = sp ∧ s'.readU64 (sbuf + 88) = n ∧
      decodeSignerSeedGroup s'.mem sp n.toNat = some (u64ToLeBytes TAG_INS_POOL ++
        pubkeyToBytes (readPubkey s mktKeyPtr) ++ u64ToLeBytes (s.readU64 cooldownPtr) ++
        (if s.readU64 delayPtr = 0 then [] else u64ToLeBytes (s.readU64 delayPtr)) ++ [bump]) := by
  unfold writeInsPoolPdaSeedsD at h
  replace h := SvmPeel.bind_loadU64_ok h
  rw [u64_add_0] at h
  by_cases hd : s.readU64 delayPtr = 0
  · simp only [hd, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨ret, s1, h4, h⟩ := (do_bind_ok_iff ..).mp h
    obtain ⟨-, rfl⟩ := (do_pure_ok_iff ..).mp h
    have ⟨_, hSt, hCp, hCl, hTx, hOut, hSg, hLen, hDec⟩ :=
      writeInsPoolPdaSeeds_ok hSbufNe (by omega) hMktMem hCdMem h4
    refine ⟨hSt, hCp, hCl, hTx, fun x hx => hOut x (fun hin => hx (by unfold inSpanNat at hin ⊢; omega)),
      sbuf + 16, 4, hSg, hLen, ?_⟩
    change decodeSignerSeedGroup s'.mem (sbuf + 16) 4 = _
    simp only [hDec, hd, ↓reduceIte, List.append_nil]
  · have hb : (s.readU64 delayPtr == 0) = false := beq_eq_false_iff_ne.mpr hd
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    have ⟨hSt, hCp, hCl, hTx, hOut, hSg, hLen, hDec⟩ :=
      writeInsPoolPdaSeeds5_ok hSbufNe hB hMktMem hCdMem hDelMem h
    refine ⟨hSt, hCp, hCl, hTx, hOut, sbuf + 96, 5, hSg, hLen, ?_⟩
    change decodeSignerSeedGroup s'.mem (sbuf + 96) 5 = _
    simp only [hDec, hd, ↓reduceIte]

/-- Separate receipt initialization from pricing so both proofs use the same fresh-account frame. -/
private theorem peel_receipt {s s' : SvmState} {pool receipt owner : AccountView}
    {f : SolanaM Unit}
    (h : (do
      let rMagic ← loadU32 (AccountView.dataPtr receipt) InsRecOff.magic
      if rMagic == 0 then
        SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
        CPI.zeroWords (AccountView.dataPtr receipt) 0 (InsRecOff.size >>> 3)
        storeU32 (AccountView.dataPtr receipt) InsRecOff.magic MAGIC_INS_RECPT
        pubkeyCopy (AccountView.dataPtr receipt + InsRecOff.pool) (AccountView.keyPtr pool)
        pubkeyCopy (AccountView.dataPtr receipt + InsRecOff.owner) (AccountView.keyPtr owner)
      else
        SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (AccountView.dataPtr receipt + InsRecOff.pool)
          (AccountView.keyPtr pool)) IErr.poolMismatch
        SolanaM.require (← pubkeyEq (AccountView.dataPtr receipt + InsRecOff.owner)
          (AccountView.keyPtr owner)) PErr.ownerMismatch
      f) s = .ok () s') :
    let r := AccountView.dataPtr receipt
    ∃ sm, sm.stackSp = s.stackSp ∧ sm.cpiHandler = s.cpiHandler ∧
      (s.readU32 (r + InsRecOff.magic) = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧
      (inAccMem r InsRecOff.size.toNat →
        memEqOutside sm.mem s.mem (inSpan r InsRecOff.size) ∧
        sm.readU64 (r + InsRecOff.shares) =
          if s.readU32 (r + InsRecOff.magic) = 0 then 0 else s.readU64 (r + InsRecOff.shares)) ∧
      f sm = .ok () s' := by
  let r := AccountView.dataPtr receipt
  dsimp only
  replace h := SvmPeel.bind_loadU32_ok h
  by_cases hf : s.readU32 (r + InsRecOff.magic) = 0
  · simp only [r, hf, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨hs, h⟩ := peel_signer h
    obtain ⟨⟨⟩, sz, hz, h⟩ := (do_bind_ok_iff
      (CPI.zeroWords r 0 (InsRecOff.size >>> 3)) _ () s s').mp h
    obtain ⟨⟨⟩, sm, hm, hStore⟩ := (do_bind_ok_iff
      (storeU32 r InsRecOff.magic MAGIC_INS_RECPT) _ () sz s').mp h
    have hm' := (storeU32_ok_iff ..).mp hm
    subst sm
    obtain ⟨⟨⟩, sp, hp, hPool⟩ := (do_bind_ok_iff ..).mp hStore
    obtain ⟨⟨⟩, so, ho, hTail⟩ := (do_bind_ok_iff ..).mp hPool
    have hpStack := pubkeyCopy_stackSp _ _ _ _ hp
    change sp.stackSp = sz.stackSp at hpStack
    have hpHandler := (pubkeyCopy_meta hp).1
    change sp.cpiHandler = sz.cpiHandler at hpHandler
    exact ⟨so,
      (pubkeyCopy_stackSp _ _ _ _ ho).trans (hpStack.trans (zeroWords_stackSp _ _ _ _ _ hz)),
      (pubkeyCopy_meta ho).1.trans (hpHandler.trans ((zeroWords_metaPres _ _ _).cpiHandler hz)),
      fun _ => hs, fun hv => by
      have v : SpanValid r InsRecOff.size := hv
      have hv : r.toNat + InsRecOff.size.toNat < 2 ^ 64 := v.2
      have atField (off w : Ptr) (fit : off.toNat + w.toNat ≤ InsRecOff.size.toNat) :
          (r + off).toNat + w.toNat ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by omega)]
        omega
      have wMagic := WritesWithin.storeU32 r InsRecOff.magic MAGIC_INS_RECPT
        (atField _ 4 (by decide)) sz () _ hm
      have wPool := WritesWithin.pubkeyCopy (r + InsRecOff.pool) (AccountView.keyPtr pool)
        (atField _ 32 (by decide)) _ () sp hp
      have wOwner := WritesWithin.pubkeyCopy (r + InsRecOff.owner) (AccountView.keyPtr owner)
        (atField _ 32 (by decide)) sp () so ho
      have ⟨_, _, wZero⟩ := CPI.zeroWords_exact r 0 (InsRecOff.size >>> 3) s sz
        (show r.toNat + InsRecOff.size.toNat < 2 ^ 64 from hv) hz
      have liftFrame {m n : Ptr → UInt8} {o w : Ptr}
          (fit : o.toNat + w.toNat ≤ InsRecOff.size.toNat)
          (hw : memEqOutside m n (inSpan (r + o) w)) :
          memEqOutside m n (inSpan r InsRecOff.size) :=
        memEqOutside_weaken hw (fun _ => inSpan_sub_offset (base := r) (totalLen := InsRecOff.size) (by omega) fit)
      refine ⟨memEqOutside_trans (liftFrame (by decide) wOwner)
        (memEqOutside_trans (liftFrame (by decide) wPool)
          (memEqOutside_trans (liftFrame (by decide) wMagic) (fun x hx => wZero x (by
            change x.toNat < r.toNat ∨ r.toNat + 104 ≤ x.toNat
            change ¬ (r.toNat ≤ x.toNat ∧ x.toNat < r.toNat + 104) at hx
            omega)))), ?_⟩
      change so.readU64 (r + InsRecOff.shares) =
        (if s.readU32 (r + InsRecOff.magic) = 0 then 0 else s.readU64 (r + InsRecOff.shares))
      rw [ite_eq_left hf, readU64_after_write (StructMemWrites.pubkeyCopy (atField _ 32 (by decide)) ho) v
        (by decide) (by decide) (by decide : FieldSpan.disjoint ⟨InsRecOff.shares, 8⟩ ⟨InsRecOff.owner, 32⟩ = true),
        readU64_after_write (StructMemWrites.pubkeyCopy (atField _ 32 (by decide)) hp) v
          (by decide) (by decide) (by decide : FieldSpan.disjoint ⟨InsRecOff.shares, 8⟩ ⟨InsRecOff.pool, 32⟩ = true),
        readU64_after_write (StructMemWrites.storeU32 (atField _ 4 (by decide)) hm) v
          (by decide) (by decide) (by decide : FieldSpan.disjoint ⟨InsRecOff.shares, 8⟩ ⟨InsRecOff.magic, 4⟩ = true)]
      have hz' := (zeroWords_spec r (InsRecOff.size >>> 3) s sz
        (show r.toNat + InsRecOff.size.toNat < 2 ^ 64 from hv) hz).2.2.2.2.2.2.2.2.1 InsRecOff.shares (by decide)
      exact hz',
      hTail⟩
  · have hfalse : (s.readU32 (r + InsRecOff.magic) == 0) = false := beq_eq_false_iff_ne.mpr hf
    simp only [r, hfalse, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨_, h⟩ := peel_keyEq h
    obtain ⟨_, h⟩ := peel_keyEq h
    exact ⟨s, rfl, rfl, fun hh => (hf hh).elim,
      fun _ => ⟨memEqOutside_refl _ _, by rw [ite_eq_right hf]⟩, h⟩

private def DepositPricing (amount total nav minted newTotal : Nat) : Prop :=
  (total = 0 ∧ DEAD_INS_SHARES.toNat < amount ∧ minted = amount - DEAD_INS_SHARES.toNat ∧
    newTotal = nav + amount ∧ DEAD_INS_SHARES.toNat + minted ≤ newTotal) ∨
  (0 < total ∧ 0 < nav ∧ 0 < minted ∧ minted = (amount * total) / nav ∧ newTotal = total + minted)

private theorem peel_mint {amount total nav : UInt64} {s s' : SvmState}
    {f : UInt64 × UInt64 → SolanaM Unit} (hs : StackRoom s 8)
    (h : (do
      let mint ← if total == 0 then do
        SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
        let m := amount - DEAD_INS_SHARES
        let n ← checkedAdd64 nav amount
        pure (m, n)
      else do
        SolanaM.require (nav > 0) IErr.poolWipedOut
        let m ← Math.mulDiv64 amount total nav
        SolanaM.require (m > 0) PErr.invalidParams
        let n ← checkedAdd64 total m
        pure (m, n)
      f mint) s = .ok () s') :
    ∃ minted newTotal sm,
      StackStep s sm 8 ∧ sm.cpiHandler = s.cpiHandler ∧
      memEqOutside sm.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      DepositPricing amount.toNat total.toNat nav.toNat minted.toNat newTotal.toNat ∧
      f (minted, newTotal) sm = .ok () s' := by
  by_cases ht : total = 0
  · simp only [ht, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨ha, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨n, sn, hn, hAddTail⟩ := (do_bind_ok_iff (checkedAdd64 nav amount) _ () s s').mp h
    obtain ⟨_, _, hnPrice, hsn⟩ := checkedAdd64_exact_spec _ _ _ _ _ hn
    subst sn
    change f (amount - DEAD_INS_SHARES, n) s = .ok () s' at hAddTail
    have ha := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true ha)
    have hm := u64_sub_toNat_noWrap (Nat.le_of_lt ha)
    exact ⟨_, _, s, StackStep.refl _ _, rfl, memEqOutside_refl _ _,
      Or.inl ⟨by rw [ht]; rfl, ha, hm, hnPrice, by omega⟩, hAddTail⟩
  · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hNav, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨m, sm, hm, h⟩ := (do_bind_ok_iff ..).mp h
    obtain ⟨hn, hmPrice, _, _, hStep, hFrame, _, _⟩ := mulDiv64_full_spec _ _ _ _ _ _ hs hm
    obtain ⟨hmPos, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨n, sn, hAdd, hAddTail⟩ := (do_bind_ok_iff (checkedAdd64 total m) _ () sm s').mp h
    obtain ⟨_, _, hnTotal, hsn⟩ := checkedAdd64_exact_spec _ _ _ _ _ hAdd
    subst sn
    change f (m, n) sm = .ok () s' at hAddTail
    have htPos : 0 < total.toNat := Nat.pos_of_ne_zero (fun hz => ht (UInt64.toNat_inj.mp hz))
    exact ⟨m, n, sm, hStep, (mulDiv64_preservesMeta _ _ _ _ _ _ hm).2.2.2.2.2.2.2, hFrame,
      Or.inr ⟨htPos, hn, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hmPos), hmPrice, hnTotal⟩, hAddTail⟩

/-- The outlined deposit CPI invokes Core without a PDA signer group. -/
private theorem deposit_cpi_trace {core : AccountView} {accs amount : UInt64} {s s' : SvmState}
    (h : cpiDepositInsurance core accs amount s = .ok () s') :
    ∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7 := by
  unfold cpiDepositInsurance at h
  iterate 7 replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨buf, _, _, h⟩ := (do_bind_ok_iff ..).mp h
  -- Instruction bytes, seven metas, seven infos, and the instruction descriptor.
  iterate 17 obtain ⟨_, _, _, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨rc, post, hCall, hRequire⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨hRc, hPost⟩ := (do_require_ok_iff ..).mp hRequire
  subst post
  have hTrace := (sysInvokeSignedC_cpiTrace_spec _ _ _ _ _ _ _ _ hCall).1 (beq_iff_eq.mp hRc)
  rw [hTrace]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  exact ⟨_, rfl, rfl, rfl⟩

/-- An optional trailing `u64` instruction field (`len ≥ n`, else `0`) is only read; state unchanged. -/
theorem peel_optLoad {β : Type} {len n : UInt64} {p off : Ptr} {f : UInt64 → SolanaM β} {r : β}
    {s s' : SvmState}
    (h : (if len ≥ n then loadU64 p off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if len ≥ n then s.readU64 (p + off) else 0) s = .ok r s' := by
  by_cases hc : len ≥ n
  · simp only [hc, ↓reduceIte] at h ⊢
    exact SvmPeel.bind_loadU64_ok h
  · simp only [hc, ↓reduceIte] at h ⊢
    exact h

-- The pricing and refinement specs share the validated account and NAV prefix.
set_option hygiene false in
local macro "peel_deposit_checks" : tactic =>
  `(tactic| (
    unfold InsuranceModule.handleDeposit at h
    obtain ⟨n, pool, ix, progId, h0, h⟩ := peel_parseIx h
    have ⟨hNIxB, h⟩ := SvmPeel.bind_require_ok h
    have ⟨hNB, hIxB⟩ := (Bool.and_eq_true _ _).mp hNIxB
    obtain ⟨receipt, h1, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨owner, h2, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨dex, h3, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨mkt, h4, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨srcTok, h5, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨mint, h6, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨vaultPda, h7, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨tokProg, h8, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨percProg, h9, h⟩ := SvmPeel.bind_pureM_ok h
    iterate 10 replace h := peel_nonDup h
    iterate 2 obtain ⟨_, h⟩ := peel_writable h
    obtain ⟨hOwnSig, h⟩ := peel_signer h
    have ⟨_, h⟩ := peel_writable h
    have ⟨hMktWrt, h⟩ := peel_writable h
    have ⟨_, h⟩ := peel_writable h
    have ⟨_, h⟩ := peel_writable h
    have ⟨hPoolOwn, _, hPoolMag, h⟩ := peel_checkInsPool h
    rcases (do_bind_pure_ok_iff (PureM.checkTokenProg tokProg) _ _ s s').mp h with ⟨⟨⟩, _, h⟩
    have ⟨hAmtPosB, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU64_ok h)
    replace h := peel_optLoad h
    have ⟨hPP, h⟩ := peel_keyEq h
    have ⟨_, h⟩ := peel_keyEq h
    have ⟨hMk, h⟩ := peel_keyEq h
    have ⟨_, h⟩ := peel_keyEq h
    have ⟨hMkOwn, h⟩ := peel_keyEq h
    unfold AccountView.dataLen at h
    have ⟨hMktLenB, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_rawLoadU64_ok h)
    have ⟨hMkMagB, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU32_ok h)
    have ⟨hMkActB, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU8_ok h)
    iterate 2 replace h := SvmPeel.bind_loadU64_ok h
    obtain ⟨hNavNW, h⟩ := SvmPeel.bind_checkedAdd64_ok h
    have hNavNat := u64_add_toNat_noWrap hNavNW
    replace h := SvmPeel.bind_loadU16_ok h))

/-- Successful deposit checks the live NAV and fronting cap, requires a fresh
receipt's signature, and records a successful unsigned seven-account CPI. -/
theorem compiled_deposit_pricing_and_cpi {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok srcTok s ∧ AccountView.nextCursor srcTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧ s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
       s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
       (inAccMem receipt 88 → inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
        s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 →
        AccountView.isSigner receipt s = .ok true s) ∧
       0 < (s.readU64 (ix.ptr + 1)).toNat ∧
       (let amount := s.readU64 (ix.ptr + 1)
        let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
        let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
        let maxFrontBps := s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)
        ins.toNat + fronted.toNat < 2 ^ 64 ∧
        fronted.toNat * 10_000 ≤ (ins.toNat + fronted.toNat) * maxFrontBps.toNat ∧
        (inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
         let totSh := s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
         let nav := ins.toNat + fronted.toNat
         ∃ minted newTotSh : UInt64,
           ((totSh = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧
             minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧
             newTotSh.toNat = nav + amount.toNat ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ newTotSh.toNat) ∨
           (0 < totSh.toNat ∧ 0 < nav ∧ 0 < minted.toNat ∧
             minted.toNat = (amount.toNat * totSh.toNat) / nav ∧ newTotSh.toNat = totSh.toNat + minted.toNat)) ∧
           (17 ≤ ix.len.toNat → (s.readU64 (ix.ptr + 9)).toNat ≤ minted.toNat)) ∧
        ∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7) := by
  peel_deposit_checks
  rcases (do_bind_ok_iff ..).mp h with ⟨maxF, sCap, hMDCap, h⟩
  have ⟨_, hCapEq, hCapMul, _, hStepCap, hCapFrame, _, _⟩ :=
    MathSpecs.mulDiv64_full_spec _ _ _ maxF s sCap (hSp.mono (by decide)) hMDCap
  have ⟨hFrLeMaxB, h⟩ := SvmPeel.bind_require_ok h
  have hCapBound : (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat * 10_000 ≤
      ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat) *
        (s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)).toNat := by
    have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hFrLeMaxB)
    have hMulLe : (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
        maxF.toNat * BPS_DEN.toNat := Nat.mul_le_mul_right _ hLe
    have hNavEq : (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) +
        s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat =
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat := hNavNat
    have hBpsEq : BPS_DEN.toNat = 10_000 := rfl
    have hMaxBpsEq : (s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)).toUInt64.toNat =
        (s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)).toNat := rfl
    rw [hBpsEq] at hMulLe; rw [hBpsEq, hNavEq, hMaxBpsEq] at hCapMul; exact Nat.le_trans hMulLe hCapMul
  have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_rawLoadU64_ok h)
  let amount := s.readU64 (ix.ptr + 1)
  let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
  let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
  have hSpCap8 : MathSpecs.StackRoom sCap 8 := hStepCap.room_after (need := 8) hSp
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨minted, newTotSh, s2, _, _, hS2Frame, hMRes, h⟩ := peel_mint hSpCap8 h
  have ⟨hMinB, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨s1, hStack, _, hRecSig, _, hTail⟩ :=
    peel_receipt (pool := pool) (receipt := receipt) (owner := owner) h
  have hCpiTrace : ∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7 := by
    replace hTail := SvmPeel.bind_loadU64_ok hTail
    obtain ⟨_, _, _, hTail⟩ := (do_bind_ok_iff ..).mp hTail
    obtain ⟨_, _, _, hTail⟩ := (do_bind_ok_iff ..).mp hTail
    replace hTail := SvmPeel.bind_storeU64_ok hTail
    replace hTail := SvmPeel.bind_storeU64_ok hTail
    replace hTail := SvmPeel.bind_storeU32_ok hTail
    replace hTail := SvmPeel.bind_storeU64_ok hTail
    obtain ⟨_, _, _, hTail⟩ := (do_bind_ok_iff ..).mp hTail
    iterate 7 replace hTail := SvmPeel.bind_storeU64_ok hTail
    obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (do_bind_ok_iff ..).mp hTail
    unfold log64 sysLog64 at hLog
    injection hLog with hLog
    subst s'
    exact deposit_cpi_trace (s' := sCpi) hCpi
  rw [hNavNat] at hMRes
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, h0,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNB), UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIxB),
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hOwnSig, hPoolOwn, hPoolMag, hPP, hMk, hMkOwn, beq_iff_eq.mp hMkMagB,
    beq_iff_eq.mp hMkActB, fun hRecM hRDatM hR0 => ?_,
    UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPosB), hNavNW, hCapBound, (fun hPTotM => ?_), hCpiTrace⟩
  · have hMagM : inAccMem (AccountView.dataPtr receipt + InsRecOff.magic) 4 :=
      inAccMem_sub hRDatM (off := InsRecOff.magic) (w := 4) (by decide)
    have hSigM : inAccMem (receipt + ABI.accIsSignerOffset) 1 :=
      inAccMem_sub hRecM (off := ABI.accIsSignerOffset) (w := 1) (by decide)
    have hMagEq : s2.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) =
        s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) :=
      (readU32_eq_of_mem_eq_outside (Nat.le_of_lt hMagM.2) hS2Frame
        (fun x hx => by unfold inSpan at hx; have := hMagM.1; omega)).trans
      (readU32_eq_of_mem_eq_outside (Nat.le_of_lt hMagM.2) hCapFrame
        (fun x hx => by unfold inSpan at hx; have := hMagM.1; omega))
    have hSigEq : s2.readU8 (receipt + ABI.accIsSignerOffset) = s.readU8 (receipt + ABI.accIsSignerOffset) :=
      (hS2Frame _ (by have := hSigM.1; omega)).trans (hCapFrame _ (by have := hSigM.1; omega))
    change SvmStep.ok (s.readU8 (receipt + ABI.accIsSignerOffset) != 0) s = .ok true s
    rw [← hSigEq, bne_iff_ne.mpr (hRecSig (hMagEq.trans hR0))]
  · have hTotCap : sCap.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
        s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) :=
      readU64_eq_of_mem_eq_outside (Nat.le_of_lt hPTotM.2) hCapFrame
        (fun x hx => by unfold inSpan at hx; have := hPTotM.1; omega)
    rw [hTotCap] at hMRes
    refine ⟨minted, newTotSh, ?_, ?_⟩
    · rcases hMRes with ⟨hz, ha, hm, hn, hd⟩ | hPos
      · exact Or.inl ⟨UInt64.toNat_inj.mp hz, ha, hm, hn, hd⟩
      · exact Or.inr hPos
    · intro hLen
      have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hMinB)
      have hc : ix.len ≥ 17 := UInt64.le_iff_toNat_le.mpr (by have : (17 : UInt64).toNat = 17 := rfl; omega)
      simpa only [hc, ↓reduceIte] using hGe

theorem compiled_closeReceipt_auth {input : Ptr} {s s' : SvmState}
    (h : InsuranceModule.handleCloseReceipt input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = 0 ∧
      ((AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 →
       (owner + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 → (receipt + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 →
       spansDisjoint (owner + ABI.accLamportsOffset) 8 (AccountView.dataPtr receipt + InsRecOff.magic) 4 →
       spansDisjoint (receipt + ABI.accLamportsOffset) 8 (AccountView.dataPtr receipt + InsRecOff.magic) 4 →
       s'.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_CLOSED) := by
  unfold InsuranceModule.handleCloseReceipt at h
  rcases (do_bind_pure_ok_iff (PureM.parseStrict2 input PErr.aliasedAccounts) _ _ s s').mp h with ⟨⟨receipt, owner, ix, progId⟩, hP2, h⟩
  have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨hOwnSig, h⟩ := peel_signer h; have ⟨hRecOwn, h⟩ := peel_keyEq h
  unfold AccountView.dataLen at h; have ⟨_, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_rawLoadU64_ok h); have ⟨hRecMagB, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU32_ok h)
  have ⟨hRecUser, h⟩ := peel_keyEq h; have ⟨hSh0B, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU64_ok h)
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sZ, _, h⟩; replace h := SvmPeel.bind_storeU32_ok h
  unfold AccountView.lamports AccountView.setLamports at h; replace h := SvmPeel.bind_rawLoadU64_ok h; replace h := SvmPeel.bind_rawLoadU64_ok h
  rcases (do_bind_ok_iff ..).mp h with ⟨sumLam, _, hAdd, h⟩; rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, _, rfl⟩
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, hSetOwn, h⟩; rw [rawStoreU64_ok_iff] at hSetOwn; subst hSetOwn
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, hSetRec, hLog⟩; rw [rawStoreU64_ok_iff] at hSetRec; subst hSetRec
  unfold log64 sysLog64 at hLog; injection hLog with _ hs'; subst hs'
  refine ⟨receipt, owner, ix, progId, hP2, hOwnSig, hRecOwn, beq_iff_eq.mp hRecMagB, hRecUser, beq_iff_eq.mp hSh0B,
    fun hRNW hONW hRLNW hDisjO hDisjR => ?_⟩
  have hMNW : (AccountView.dataPtr receipt + InsRecOff.magic).toNat + 4 ≤ 2 ^ 64 := by
    rw [show InsRecOff.magic = 0 from rfl, u64_add_0]; have : InsRecOff.size.toNat = 104 := rfl; omega
  let s0 := sZ.writeU32 (AccountView.dataPtr receipt + InsRecOff.magic) MAGIC_CLOSED
  let s1 := s0.writeU64 (owner + ABI.accLamportsOffset) sumLam
  let s2 := s1.writeU64 (receipt + ABI.accLamportsOffset) 0
  have h1 : s2.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = s1.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) :=
    readU32_eq_of_mem_eq_outside hMNW (fun x hx => mem_writeU64_outside_span s1 _ x 0 hRLNW hx) (fun x hx => not_inSpan_of_spansDisjoint hDisjR hx)
  have h2 : s1.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = s0.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) :=
    readU32_eq_of_mem_eq_outside hMNW (fun x hx => mem_writeU64_outside_span s0 _ x sumLam hONW hx) (fun x hx => not_inSpan_of_spansDisjoint hDisjO hx)
  show s2.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_CLOSED; rw [h1, h2, readU32_writeU32_same]

theorem deposit_at_combined_nav_preserves_both (I F S amt : Nat) (hNav : 0 < I + F) (hS : 0 < S) :
    let minted := (amt * S) / (I + F)
    (I + F) * (S + minted) ≤ (I + F + amt) * S ∧ I * (S + minted) ≤ (I + amt) * S := by
  dsimp only
  have hComb : (I + F) * (S + (amt * S) / (I + F)) ≤ (I + F + amt) * S := SharePool.mint_nav_monotone amt S (I + F) hS hNav
  have hCash : I * (S + (amt * S) / (I + F)) ≤ (I + amt) * S := by
    have hMul : ((amt * S) / (I + F)) * (I + F) ≤ amt * S := SharePool.sharesOf_mul_le amt S (I + F)
    have hLe : I * ((amt * S) / (I + F)) ≤ (I + F) * ((amt * S) / (I + F)) := Nat.mul_le_mul_right _ (Nat.le_add_right I F)
    rw [Nat.mul_comm (I + F)] at hLe; rw [Nat.mul_add, Nat.add_mul]; omega
  exact ⟨hComb, hCash⟩

theorem withdraw_cash_only_preserves_both (I F S b : Nat) (hS : 0 < S) (hLe : b ≤ S) :
    let payout := (b * I) / S
    payout ≤ I ∧ I * (S - b) ≤ (I - payout) * S ∧
    (I + F) * (S - b) ≤ (I - payout + F) * S ∧ (0 < F → 0 < b → (I + F) * (S - b) < (I - payout + F) * S) := by
  dsimp only
  have hPayLe : (b * I) / S ≤ I := SharePool.redemptionOf_le_nav b S I hS hLe
  have hCash : I * (S - b) ≤ (I - (b * I) / S) * S := SharePool.burn_nav_monotone b S I hLe hS
  have hFLe : F * (S - b) ≤ F * S := Nat.mul_le_mul_left F (Nat.sub_le S b)
  refine ⟨hPayLe, hCash, by rw [Nat.add_mul, Nat.add_mul]; omega, fun hF hB => ?_⟩
  have hFLt : F * (S - b) < F * S := Nat.mul_lt_mul_of_pos_left (by omega) hF; rw [Nat.add_mul, Nat.add_mul]; omega

inductive InsPoolStep (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | deposit (I F S amt : Nat) (res : Bool) (hNav : 0 < I + F) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S + (amt * S) / (I + F), res)
  | donate (I F S amt : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S, res)
  | withdraw (I F S b : Nat) (res : Bool) (hLt : b < S) :
      InsPoolStep maxFrontBps (I, F, S, res) (I - (b * I) / S, F, S - b, res)
  | fronting (I F S fromIns : Nat) (hLe : fromIns ≤ I) (hCap : (F + fromIns) * 10_000 ≤ (I + F) * maxFrontBps) :
      InsPoolStep maxFrontBps (I, F, S, false) (I - fromIns, F + fromIns, S, false)
  | repay (I F S rep : Nat) (res : Bool) (hLe : rep ≤ F) : InsPoolStep maxFrontBps (I, F, S, res) (I + rep, F - rep, S, res)
  | resolveSweep (I F S : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I, 0, S, true)

/-- Reflexive-transitive trace of coupled Core + `InsuranceModule` transitions. -/
inductive InsPoolTrace (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | refl (st : Nat × Nat × Nat × Bool) : InsPoolTrace maxFrontBps st st
  | step {st0 st1 st2 : Nat × Nat × Nat × Bool} :
      InsPoolTrace maxFrontBps st0 st1 → InsPoolStep maxFrontBps st1 st2 → InsPoolTrace maxFrontBps st0 st2

theorem InsPoolTrace.single {maxFrontBps : Nat} {st1 st2 : Nat × Nat × Nat × Bool}
    (h : InsPoolStep maxFrontBps st1 st2) : InsPoolTrace maxFrontBps st1 st2 :=
  .step (.refl st1) h

/-- Transitive composition of two `InsPoolTrace` derivations. -/
theorem InsPoolTrace.trans {maxFrontBps : Nat} {st0 st1 st2 : Nat × Nat × Nat × Bool}
    (h1 : InsPoolTrace maxFrontBps st0 st1) (h2 : InsPoolTrace maxFrontBps st1 st2) :
    InsPoolTrace maxFrontBps st0 st2 := by
  induction h2 with
  | refl => exact h1
  | step _ hSt ih => exact .step ih hSt

/-- Core `Op 8 DepositInsurance` CPI semantics contract for `s.cpiHandler`:
    whenever a CPI targets `percProgId` with 9-byte instruction `[IxOp.depositInsurance, amt]`
    and `mktInfo` at account index 1 (`dataLen ≥ MktOff.size`), Core `Op 8` increments
    `mkt.insurance` by `amt` without overflow and preserves `mkt.insFronted` and `mkt.status`. -/
def CoreInsDepositCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  ∀ (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) (mktInfo : CpiAccountInfo),
    hCpi mem inv = (0, proposedMem) →
    isProgInv percProgId mem inv →
    inv.dataLen = 9 →
    mem inv.dataPtr = IxOp.depositInsurance →
    inv.infos[1]? = some mktInfo →
    MktOff.size.toNat ≤ mktInfo.dataLen.toNat →
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let ins := memReadU64 mem (mktInfo.dataPtr + MktOff.insurance)
    ins.toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insurance) = ins + amt ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insFronted) =
      memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) ∧
    proposedMem (mktInfo.dataPtr + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status)

/-- Core `Op 9 WithdrawInsurance` CPI semantics contract for `s.cpiHandler`:
    whenever a CPI targets `percProgId` with 9-byte instruction `[IxOp.withdrawInsurance, amt]`
    and `mktInfo` at account index 1 (`dataLen ≥ MktOff.size`), Core `Op 9` requires `amt ≤ mkt.insurance`,
    decrements `mkt.insurance` by `amt`, and preserves `mkt.insFronted` and `mkt.status`. -/
def CoreInsWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  ∀ (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) (mktInfo : CpiAccountInfo),
    hCpi mem inv = (0, proposedMem) →
    isProgInv percProgId mem inv →
    inv.dataLen = 9 →
    mem inv.dataPtr = IxOp.withdrawInsurance →
    inv.infos[1]? = some mktInfo →
    MktOff.size.toNat ≤ mktInfo.dataLen.toNat →
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let ins := memReadU64 mem (mktInfo.dataPtr + MktOff.insurance)
    amt.toNat ≤ ins.toNat ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insurance) = ins - amt ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insFronted) =
      memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) ∧
    proposedMem (mktInfo.dataPtr + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status)

/-- Agave account slot `[acc, acc + 88 + dataLen + MAX_PERMITTED_DATA_INCREASE)` resides in
    account memory (`≥ STACK_MEM_HI`, no 64-bit wrap) and is disjoint from `[p, p + w)`. -/
def accSlotDisjointFrom (s : SvmState) (acc : AccountView) (p : UInt64) (w : Nat) : Prop :=
  let dl := s.readU64 (acc + ABI.accDataLenOffset)
  STACK_MEM_HI.toNat ≤ acc.toNat ∧
  dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
  acc.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
  (acc.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ p.toNat ∨
   p.toNat + w ≤ acc.toNat)

/-- Agave non-overlapping account layout for `InsuranceModule.handleDeposit`'s 10 accounts
    (automatically satisfied by `ValidSerializedInput` / `serializeTx`). -/
structure InsDepositLayoutOk (s : SvmState)
    (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView) : Prop where
  poolMem : inAccMem pool (88 + InsPoolOff.size.toNat)
  recMem  : inAccMem receipt (88 + InsRecOff.size.toNat)
  mktMem  : inAccMem mkt (88 + MktOff.size.toNat)
  percMem : inAccMem percProg 88
  mktDlNW : (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  poolRecDisj : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr pool) InsPoolOff.size
  recMktDisj  : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr mkt) MktOff.size
  poolMktDisj : spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr mkt) MktOff.size
  percPoolDisj : spansDisjoint percProg 88 (AccountView.dataPtr pool) InsPoolOff.size
  percRecDisj  : spansDisjoint percProg 88 (AccountView.dataPtr receipt) InsRecOff.size
  cpiDisjPool : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr pool + InsPoolOff.totalShares) 8
  cpiDisjRec  : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr receipt) InsRecOff.size.toNat

/-- Agave non-overlapping account layout for `InsuranceModule.handleWithdraw`'s 10 accounts
    (automatically satisfied by `ValidSerializedInput` / `serializeTx` with distinct module/core programs). -/
structure InsWithdrawLayoutOk (s : SvmState)
    (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView) : Prop where
  poolMem : inAccMem pool (88 + InsPoolOff.size.toNat)
  recMem  : inAccMem receipt (88 + InsRecOff.size.toNat)
  mktMem  : inAccMem mkt (88 + MktOff.size.toNat)
  percMem : inAccMem percProg 88
  mktDlNW : (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  poolRecDisj : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr pool) InsPoolOff.size
  recMktDisj  : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr mkt) MktOff.size
  poolMktDisj : spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr mkt) MktOff.size
  percPoolDisj : spansDisjoint percProg 88 (AccountView.dataPtr pool) InsPoolOff.size
  percRecDisj  : spansDisjoint percProg 88 (AccountView.dataPtr receipt) InsRecOff.size
  poolNotCoreOwned : accOwner s pool ≠ accKey s percProg
  cpiDisjPool : ∀ a ∈ [dex, mkt, destTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr pool + InsPoolOff.totalShares) 8
  cpiDisjRec  : ∀ a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr receipt) InsRecOff.size.toNat

private theorem getClockSlot_meta {r : UInt64} {s s' : SvmState}
    (h : InsuranceModule.getClockSlot s = .ok r s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId := by
  have hClock := ins_getClockSlot_eq r s s' h
  exact ⟨SvmMetaPres.getClockSlot.cpiHandler hClock, SvmMetaPres.getClockSlot.callerProgramId hClock⟩

private theorem u64_sub_ge_of_disj {a p w : UInt64}
    (hp : p.toNat + w.toNat ≤ 2 ^ 64) (hD : a.toNat < p.toNat ∨ p.toNat + w.toNat ≤ a.toNat) :
    ¬ (a - p < w) := by
  intro hlt
  have hltN := UInt64.lt_iff_toNat_lt.mp hlt
  rcases hD with hLo | hHi
  · have ha := a.toNat_lt; have hpL := p.toNat_lt
    have hsub : (a - p).toNat = 2 ^ 64 - p.toNat + a.toNat := by
      rw [UInt64.toNat_sub]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  · rw [u64_sub_toNat_noWrap (by omega)] at hltN; omega

private theorem cpiAccountWritable_false_of_disj
    {origMem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} {acc : AccountView} {a p : UInt64} {w : Nat} {s : SvmState}
    (hDisj : accSlotDisjointFrom s acc p w)
    (hInfoStk : info.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hInfoFields : info.lamportsPtr = acc + ABI.accLamportsOffset ∧
      info.dataLen = s.readU64 (acc + ABI.accDataLenOffset) ∧
      info.dataPtr = AccountView.dataPtr acc ∧ info.ownerPtr = AccountView.ownerPtr acc)
    (hPa : p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + w)
    (hPGe : STACK_MEM_HI.toNat ≤ p.toNat) :
    cpiAccountWritable origMem proposedMem inv info a = false := by
  unfold cpiAccountWritable
  cases hw : cpiWriteWindowOf origMem proposedMem inv info with
  | none => rfl
  | some win =>
    unfold cpiWriteWindowOf at hw
    split at hw
    · cases hw
    · injection hw with hwin; subst hwin
      rcases hDisj with ⟨hAccGe, hDlNW, hAccHi, hOut⟩
      rcases hInfoFields with ⟨hLam, hDl, hDp, hOwn⟩
      have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
      have hLamNat : info.lamportsPtr.toNat = acc.toNat + 72 := by
        rw [hLam, u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
      have hLam8Nat : (info.lamportsPtr + 8).toNat = acc.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), hLamNat]; rfl
      have hOwnNat : info.ownerPtr.toNat = acc.toNat + 40 := by
        rw [hOwn]; change (acc + 40).toNat = acc.toNat + 40
        rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
      have hDpNat : info.dataPtr.toNat = acc.toNat + 88 := by
        rw [hDp]; change (acc + 88).toNat = acc.toNat + 88
        rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
      have hInfo16Nat : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := by
        rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)]; rfl
      have hNotLam : ¬ (a - info.lamportsPtr < 8) :=
        u64_sub_ge_of_disj (a := a) (p := info.lamportsPtr) (w := 8)
          (by have : (8 : UInt64).toNat = 8 := rfl; omega) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hNotOwn : ¬ (a - info.ownerPtr < 32) :=
        u64_sub_ge_of_disj (a := a) (p := info.ownerPtr) (w := 32)
          (by have : (32 : UInt64).toNat = 32 := rfl; omega) (by have : (32 : UInt64).toNat = 32 := rfl; omega)
      have hNotInfo16 : ¬ (a - (info.infoPtr + 16) < 8) :=
        u64_sub_ge_of_disj (a := a) (p := info.infoPtr + 16) (w := 8)
          (by have : (8 : UInt64).toNat = 8 := rfl; omega) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hNotLam8 : ¬ (a - (info.lamportsPtr + 8) < 8) :=
        u64_sub_ge_of_disj (a := a) (p := info.lamportsPtr + 8) (w := 8)
          (by have : (8 : UInt64).toNat = 8 := rfl; omega) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
      let maxL : UInt64 :=
        if !memEq32 origMem info.ownerPtr inv.progKeyPtr then (0 : UInt64)
        else if memReadU64 proposedMem (info.infoPtr + 16) > info.dataLen then
          if memReadU64 proposedMem (info.infoPtr + 16) ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE then
            memReadU64 proposedMem (info.infoPtr + 16)
          else info.dataLen + MAX_PERMITTED_DATA_INCREASE
        else info.dataLen
      have hMaxLe : maxL.toNat ≤ (s.readU64 (acc + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
        have hAddNat : (info.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat =
            (s.readU64 (acc + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
          rw [hDl, u64_add_toNat_noWrap hDlNW]
        dsimp only [maxL]
        split
        · simp
        · split
          · split
            · rename_i hle; have := UInt64.le_iff_toNat_le.mp hle; omega
            · omega
          · rw [hDl]; omega
      have hNotData : ¬ (a - info.dataPtr < maxL) :=
        u64_sub_ge_of_disj (a := a) (p := info.dataPtr) (w := maxL) (by omega) (by omega)
      simp only [CpiWriteWindow.contains, decide_eq_false hNotLam, decide_eq_false hNotOwn,
        decide_eq_false hNotInfo16, decide_eq_false hNotLam8]
      have hNotData' : decide (a - info.dataPtr < maxL) = false := decide_eq_false hNotData
      change ((_ && false) || (_ && (false || false || false || decide (a - info.dataPtr < maxL)))) = false
      rw [hNotData']; simp

private theorem cpiAccountWritable_false_of_not_owned_and_data
    {origMem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} {pool : AccountView} {a : UInt64}
    (hPoolMem : inAccMem pool (88 + InsPoolOff.size.toNat))
    (hLam : info.lamportsPtr = pool + ABI.accLamportsOffset)
    (hNotOwned : memEq32 origMem info.ownerPtr inv.progKeyPtr = false)
    (hInData : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat ≤ a.toNat ∧
               a.toNat < (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8) :
    cpiAccountWritable origMem proposedMem inv info a = false := by
  unfold cpiAccountWritable
  cases hw : cpiWriteWindowOf origMem proposedMem inv info with
  | none => rfl
  | some win =>
    unfold cpiWriteWindowOf at hw
    split at hw
    · cases hw
    · injection hw with hwin; subst hwin
      have hPSz : InsPoolOff.size.toNat = 160 := rfl
      have hLamNat : info.lamportsPtr.toNat = pool.toNat + 72 := by
        rw [hLam, u64_add_toNat_noWrap (by have := hPoolMem.2; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
      have hTotNat : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat = pool.toNat + 104 := by
        have hDP : (AccountView.dataPtr pool).toNat = pool.toNat + 88 := by
          change (pool + 88).toNat = pool.toNat + 88
          rw [u64_add_toNat_noWrap (by have := hPoolMem.2; have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
        rw [u64_add_toNat_noWrap (by have := hPoolMem.2; have : InsPoolOff.totalShares.toNat = 16 := rfl; omega), hDP]; rfl
      have hNotLam : ¬ (a - info.lamportsPtr < 8) :=
        u64_sub_ge_of_disj (a := a) (p := info.lamportsPtr) (w := 8)
          (by have := hPoolMem.2; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (by have : (8 : UInt64).toNat = 8 := rfl; omega)
      simp [CpiWriteWindow.contains, hNotOwned, hNotLam]

private theorem peel_accs7_alloc {β : Type} {a0 a1 a2 a3 a4 a5 a6 : AccountView}
    {f : Ptr → SolanaM β} {r : β} {s s' : SvmState}
    (hSpLo : 56 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      let accs7 ← stackAlloc 56
      storeU64 accs7 0  a0
      storeU64 accs7 8  a1
      storeU64 accs7 16 a2
      storeU64 accs7 24 a3
      storeU64 accs7 32 a4
      storeU64 accs7 40 a5
      storeU64 accs7 48 a6
      f accs7) s = .ok r s') :
    ∃ (accs7 : Ptr) (s1 : SvmState),
      accs7 = s.stackSp - 56 ∧ s1.stackSp = accs7 ∧ s1.stackSp.toNat = s.stackSp.toNat - 56 ∧
      s1.cpiHandler = s.cpiHandler ∧ s1.callerProgramId = s.callerProgramId ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x) ∧
      s1.readU64 (accs7 + 0) = a0 ∧ s1.readU64 (accs7 + 8) = a1 ∧
      s1.readU64 (accs7 + 16) = a2 ∧ s1.readU64 (accs7 + 24) = a3 ∧
      s1.readU64 (accs7 + 32) = a4 ∧ s1.readU64 (accs7 + 40) = a5 ∧
      s1.readU64 (accs7 + 48) = a6 ∧ f accs7 s1 = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨accs7, s0, hAl, h⟩
  rcases (stackAlloc_ok_iff 56 accs7 s s0).mp hAl with ⟨hEqA, hs0⟩
  have h56 : ((56 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 56 := by decide
  rw [h56] at hEqA; subst hs0
  have hANat : accs7.toNat = s.stackSp.toNat - 56 := by
    rw [hEqA, u64_sub_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl; omega)]; rfl
  have hAHi : accs7.toNat + 56 ≤ STACK_MEM_HI.toNat := by omega
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  svm_peel_all h
  have hAdd : ∀ k : UInt64, k.toNat ≤ 56 → (accs7 + k).toNat = accs7.toNat + k.toNat :=
    fun k hk => u64_add_toNat_noWrap (by omega)
  have hOut1 : ∀ (st : SvmState) (k v x : UInt64), k.toNat + 8 ≤ 56 → STACK_MEM_HI.toNat ≤ x.toNat →
      (st.writeU64 (accs7 + k) v).mem x = st.mem x := fun st k v x hk hx =>
    mem_writeU64_outside_span st _ x v (by rw [hAdd k (by omega)]; omega)
      (fun hin => by unfold inSpan at hin; rw [hAdd k (by omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hRd : ∀ (st : SvmState) (k1 k2 v : UInt64), k1.toNat + 8 ≤ 56 → k2.toNat + 8 ≤ 56 →
      (k1.toNat + 8 ≤ k2.toNat ∨ k2.toNat + 8 ≤ k1.toNat) →
      (st.writeU64 (accs7 + k1) v).readU64 (accs7 + k2) = st.readU64 (accs7 + k2) := fun st k1 k2 v hk1 hk2 hD =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hAdd k1 (by omega)]; omega) (by rw [hAdd k2 (by omega)]; omega)
      (by unfold spansDisjoint; rw [hAdd k1 (by omega), hAdd k2 (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega)
  let s1 := ((((((({ s with stackSp := accs7 }.writeU64 (accs7 + 0) a0).writeU64
    (accs7 + 8) a1).writeU64 (accs7 + 16) a2).writeU64 (accs7 + 24) a3).writeU64
    (accs7 + 32) a4).writeU64 (accs7 + 40) a5).writeU64 (accs7 + 48) a6)
  refine ⟨accs7, s1, hEqA, rfl, hANat, rfl, rfl, fun x hx => by
      dsimp only [s1]
      rw [hOut1 _ 48 _ x (by decide) hx, hOut1 _ 40 _ x (by decide) hx, hOut1 _ 32 _ x (by decide) hx,
          hOut1 _ 24 _ x (by decide) hx, hOut1 _ 16 _ x (by decide) hx, hOut1 _ 8 _ x (by decide) hx,
          hOut1 _ 0 _ x (by decide) hx],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, h⟩ <;> (
    dsimp only [s1]; repeat rw [hRd _ _ _ _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _)

private theorem expectedInfos_stack_frame {s t : SvmState}
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat))
    (accs : List AccountView) (p : Ptr) (hAcc : ∀ a ∈ accs, inAccMem a 88) :
    expectedCpiInfosList t p accs = expectedCpiInfosList s p accs := by
  induction accs generalizing p with
  | nil => rfl
  | cons a rest ih =>
    have ha := hAcc a List.mem_cons_self
    have hLen := stack_frame_readU64 (inAccMem_sub ha (off := ABI.accDataLenOffset) (by decide)) h
    have hSig := h (a + ABI.accIsSignerOffset) (Nat.not_lt.mpr
      (inAccMem_sub ha (off := ABI.accIsSignerOffset) (w := 1) (by decide)).1)
    have hWrt := h (a + ABI.accIsWritableOffset) (Nat.not_lt.mpr
      (inAccMem_sub ha (off := ABI.accIsWritableOffset) (w := 1) (by decide)).1)
    simp only [expectedCpiInfosList, expectedCpiInfo, hLen, hSig, hWrt,
      ih (p + 56) (fun x hx => hAcc x (List.mem_cons_of_mem a hx))]

private theorem writeInfos_stack (accs : List AccountView) {p : Ptr} {s t : SvmState}
    (hBound : p.toNat + 56 * accs.length ≤ STACK_MEM_HI.toNat)
    (hAcc : ∀ a ∈ accs, inAccMem a 88) (h : writeInfosList p accs s = .ok () t) :
    t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
    t.txDataAllocated = s.txDataAllocated ∧
    decodeCpiInfos t.mem p accs.length = expectedCpiInfosList s p accs ∧
    (∀ x, ¬ inSpanNat p (56 * accs.length) x → t.mem x = s.mem x) := by
  induction accs generalizing p s t with
  | nil =>
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons a rest ih =>
    have hTop : STACK_MEM_HI.toNat = 0x300000000 := rfl
    simp only [List.length_cons, Nat.mul_succ] at hBound
    have hp : (p + 56).toNat = p.toNat + 56 :=
      u64_add_toNat_noWrap (by change p.toNat + 56 < 2 ^ 64; omega)
    have hTailBound : (p + 56).toNat + 56 * rest.length ≤ STACK_MEM_HI.toNat := by omega
    have hRest : ∀ a ∈ rest, inAccMem a 88 := fun a ha => hAcc a (List.mem_cons_of_mem _ ha)
    unfold writeInfosList at h
    obtain ⟨mid, hSp, hCpi, hCaller, hAlloc, hk, hl, hd, hpData, ho, hs, hw, hHead, hTail⟩ :=
      peel_writeAccInfo_s (by omega) h
    obtain ⟨hSp', hCpi', hCaller', hAlloc', hDecoded, hOut⟩ := ih hTailBound hRest hTail
    have hOld := expectedInfos_stack_frame (s := s) (t := mid)
      (fun x hx => hHead x (fun hin => by unfold inSpanNat at hin; omega)) rest (p + 56) hRest
    have hHeadEq : decodeCpiInfos t.mem p 1 = decodeCpiInfos mid.mem p 1 := by
      apply decodeCpiInfos_congr p 1 (by omega)
      intro x hx
      exact hOut x (fun hin => by unfold inSpanNat at hx hin; omega)
    have hHd := congrArg List.head? hHeadEq
    simp only [decodeCpiInfos, List.head?_cons, Option.some.injEq, memReadU64_eq_readU64] at hHd
    refine ⟨hSp'.trans hSp, hCpi'.trans hCpi, hCaller'.trans hCaller, hAlloc'.trans hAlloc, ?_, ?_⟩
    · change _ :: decodeCpiInfos t.mem (p + 56) rest.length = _
      simp only [memReadU64_eq_readU64]
      rw [hHd, hDecoded, hOld]
      simp only [expectedCpiInfosList, expectedCpiInfo, hk, hl, hd, hpData, ho, hs, hw]
    · intro x hx
      simp only [List.length_cons, Nat.mul_succ] at hx
      exact (hOut x (fun hin => hx (by unfold inSpanNat at hin ⊢; omega))).trans
        (hHead x (fun hin => hx (by unfold inSpanNat at hin ⊢; omega)))

private def cpi7CoreSetup (buf : Ptr) (percProg a0 a1 a2 a3 a4 a5 a6 : AccountView)
    (op : UInt8) (amount : UInt64) : SolanaM Unit := do
  storeU8 (buf + 544) 0 op
  storeU64 (buf + 544) 1 amount
  CPI.writeMeta (buf + 40) a0 1 0
  CPI.writeMeta (buf + 56) a1 1 0
  writeMetasList (buf + 72) [(a2, 0, 1), (a3, 1, 0), (a4, 0, 0), (a5, 1, 0), (a6, 0, 0)]
  writeInfosList (buf + 152) [a0, a1, a2, a3, a4, a5, a6]
  CPI.writeInstruction buf (AccountView.keyPtr percProg) (buf + 40) 7 (buf + 544) 9

private abbrev mkAccInfo := expectedCpiInfo

private theorem cpi7CoreSetup_unfold {buf : Ptr} {percProg a0 a1 a2 a3 a4 a5 a6 : AccountView}
    {op : UInt8} {amount : UInt64} :
    cpi7CoreSetup buf percProg a0 a1 a2 a3 a4 a5 a6 op amount = (do
      let metas := buf + 40
      let infos := buf + 152
      let data := buf + 544
      storeU8 data 0 op
      storeU64 data 1 amount
      CPI.writeMeta metas a0 1 0
      CPI.writeMeta (metas + 16) a1 1 0
      CPI.writeMeta (metas + 32) a2 0 1
      CPI.writeMeta (metas + 48) a3 1 0
      CPI.writeMeta (metas + 64) a4 0 0
      CPI.writeMeta (metas + 80) a5 1 0
      CPI.writeMeta (metas + 96) a6 0 0
      CPI.writeAccountInfo infos a0
      CPI.writeAccountInfo (infos + 56) a1
      CPI.writeAccountInfo (infos + 112) a2
      CPI.writeAccountInfo (infos + 168) a3
      CPI.writeAccountInfo (infos + 224) a4
      CPI.writeAccountInfo (infos + 280) a5
      CPI.writeAccountInfo (infos + 336) a6
      CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9) := by
  simp only [cpi7CoreSetup, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc]
  rfl

private theorem cpi7CoreSetup_ok {β : Type} {buf : Ptr} {percProg a0 a1 a2 a3 a4 a5 a6 : AccountView}
    {op : UInt8} {amount : UInt64} {f : Unit → SolanaM β} {r : β} {s0 s' : SvmState}
    (hB : buf.toNat + 560 ≤ STACK_MEM_HI.toNat)
    (hAccMem : ∀ a ∈ [a0, a1, a2, a3, a4, a5, a6], inAccMem a 88)
    (h : (cpi7CoreSetup buf percProg a0 a1 a2 a3 a4 a5 a6 op amount >>= f) s0 = .ok r s') :
    ∃ s1, s1.stackSp = s0.stackSp ∧ s1.cpiHandler = s0.cpiHandler ∧
      s1.callerProgramId = s0.callerProgramId ∧ s1.txDataAllocated = s0.txDataAllocated ∧
      (∀ x : UInt64, ¬ inSpanNat buf 560 x → s1.mem x = s0.mem x) ∧
      s1.readU64 buf = AccountView.keyPtr percProg ∧ s1.readU64 (buf + 8) = buf + 40 ∧
      s1.readU64 (buf + 16) = 7 ∧ s1.readU64 (buf + 24) = buf + 544 ∧ s1.readU64 (buf + 32) = 9 ∧
      s1.mem (buf + 544) = op ∧ s1.readU64 (buf + 545) = amount ∧
      s1.readU64 (buf + 56) = AccountView.keyPtr a1 ∧ s1.mem (buf + 64) = 1 ∧
      decodeCpiInfos s1.mem (buf + 152) 7 =
        [mkAccInfo s0 (buf + 152) a0, mkAccInfo s0 (buf + 208) a1, mkAccInfo s0 (buf + 264) a2,
         mkAccInfo s0 (buf + 320) a3, mkAccInfo s0 (buf + 376) a4, mkAccInfo s0 (buf + 432) a5,
         mkAccInfo s0 (buf + 488) a6] ∧
      f () s1 = .ok r s' := by
  have hTop : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAdd (k : UInt64) (hk : k.toNat ≤ 560) : (buf + k).toNat = buf.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h40 : (buf + 40).toNat = buf.toNat + 40 := hAdd 40 (by decide)
  have h56 : (buf + 56).toNat = buf.toNat + 56 := hAdd 56 (by decide)
  have h64 : (buf + 64).toNat = buf.toNat + 64 := hAdd 64 (by decide)
  have h72 : (buf + 72).toNat = buf.toNat + 72 := hAdd 72 (by decide)
  have h152 : (buf + 152).toNat = buf.toNat + 152 := hAdd 152 (by decide)
  have h544 : (buf + 544).toNat = buf.toNat + 544 := hAdd 544 (by decide)
  have h545 : (buf + 545).toNat = buf.toNat + 545 := hAdd 545 (by decide)
  unfold cpi7CoreSetup at h
  simp only [bind_assoc] at h
  replace h := SvmPeel.bind_storeU8_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  simp only [u64_add_assoc, show (544 : UInt64) + 0 = 544 from rfl,
    show (544 : UInt64) + 1 = 545 from rfl] at h
  let sD := (s0.writeU8 (buf + 544) op).writeU64 (buf + 545) amount
  have hOutD : ∀ x, ¬ inSpanNat (buf + 544) 9 x → sD.mem x = s0.mem x := by
    intro x hx
    rw [mem_writeU64_outside_span _ _ x amount (by omega), mem_writeU8_ne _ _ x op]
    · intro he
      apply hx
      subst x
      exact ⟨Nat.le_refl _, by omega⟩
    · intro hin
      unfold inSpan at hin
      unfold inSpanNat at hx
      have : (8 : UInt64).toNat = 8 := rfl
      omega
  have hDOp : sD.mem (buf + 544) = op := by
    rw [mem_writeU64_outside_span _ _ _ amount (by omega), mem_writeU8_same]
    unfold inSpan
    omega
  obtain ⟨sM0, hs0, hc0, hp0, ht0, _, _, _, hOut0, h⟩ := peel_writeMeta_s (by omega) h
  obtain ⟨sM1, hs1, hc1, hp1, ht1, hMktKey, hMktW, _, hOut1, h⟩ := peel_writeMeta_s (by omega) h
  obtain ⟨⟨⟩, sM, hMetas, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hsM, hcM, hpM, htM, _, _, hOutM⟩ :=
    writeMetasList_ok_spec _ _ _ _ (by change (buf + 72).toNat + 80 < 2 ^ 64; omega) hMetas
  obtain ⟨⟨⟩, sI, hInfos, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hsI, hcI, hpI, htI, hDecoded, hOutI⟩ :=
    writeInfos_stack _ (by change (buf + 152).toNat + 392 ≤ STACK_MEM_HI.toNat; omega) hAccMem hInfos
  obtain ⟨s1, hs, hc, hp, ht, hPk, hMp, hNm, hDp, hDl, hOut, h⟩ := peel_writeInst_s (by omega) h
  change ∀ x, ¬ inSpanNat (buf + 72) 80 x → sM.mem x = sM1.mem x at hOutM
  change ∀ x, ¬ inSpanNat (buf + 152) 392 x → sI.mem x = sM.mem x at hOutI
  have hOutside {x : UInt64} (hx : ¬ inSpanNat buf 560 x) :
      s1.mem x = s0.mem x := by
    simp only [inSpanNat, h40, h56, h72, h152, h544] at hOut0 hOut1 hOutM hOutI hOutD hOut hx
    rw [hOut x (by omega), hOutI x (by omega), hOutM x (by omega), hOut1 x (by omega),
      hOut0 x (by omega), hOutD x (by omega)]
  have hAccountFrame : memEqOutside sM.mem s0.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
    intro x hx
    simp only [inSpanNat, h40, h56, h72, h544] at hOut0 hOut1 hOutM hOutD
    rw [hOutM x (by omega), hOut1 x (by omega), hOut0 x (by omega), hOutD x (by omega)]
  have hData {x : UInt64} (hx : buf.toNat + 544 ≤ x.toNat) : s1.mem x = sD.mem x := by
    simp only [inSpanNat, h40, h56, h72, h152] at hOut0 hOut1 hOutM hOutI hOut
    rw [hOut x (by omega), hOutI x (by omega), hOutM x (by omega), hOut1 x (by omega),
      hOut0 x (by omega)]
  have hMeta {x : UInt64} (hLo : buf.toNat + 56 ≤ x.toNat) (hHi : x.toNat < buf.toNat + 66) :
      s1.mem x = sM1.mem x := by
    simp only [inSpanNat, h72, h152] at hOutM hOutI hOut
    rw [hOut x (by omega), hOutI x (by omega), hOutM x (by omega)]
  refine ⟨s1, by rw [hs, hsI, hsM, hs1, hs0]; rfl,
    by rw [hc, hcI, hcM, hc1, hc0]; rfl, by rw [hp, hpI, hpM, hp1, hp0]; rfl,
    by rw [ht, htI, htM, ht1, ht0]; rfl, fun _ hx => hOutside hx, hPk, hMp, hNm, hDp, hDl, ?_, ?_, ?_, ?_, ?_, h⟩
  · exact (hData (by omega)).trans hDOp
  · exact (readU64_eq_of_memEqRange (s2 := sD) (by omega)
      (fun _ hx => hData (by unfold inSpan at hx; omega))).trans (SvmState.readU64_writeU64_same ..)
  · refine (readU64_eq_of_memEqRange (by omega) (fun _ hx => hMeta ?_ ?_)).trans hMktKey
    all_goals unfold inSpan at hx
    · omega
    · have : (8 : UInt64).toNat = 8 := rfl
      omega
  · exact (hMeta (by omega) (by omega)).trans (by
      rw [show buf + 64 = (buf + 56) + 8 by rw [u64_add_assoc]; rfl]
      exact hMktW)
  · change decodeCpiInfos sI.mem (buf + 152) 7 = _ at hDecoded
    rw [decodeCpiInfos_congr (m2 := sI.mem) (buf + 152) 7 (by omega) (fun x hx => hOut x (by
      unfold inSpanNat at hx ⊢; omega)), hDecoded,
      expectedInfos_stack_frame hAccountFrame _ _ hAccMem]
    simp only [expectedCpiInfosList, u64_add_assoc]
    rfl

private theorem cpi_mkt_readU64_eq_proposed {origMem proposedMem s'Mem : UInt64 → UInt8}
    {inv : CpiInvocation} {mkt : AccountView} {mktInfo : CpiAccountInfo} {off : UInt64}
    (hMem : mktInfo ∈ inv.infos) (hWrt : cpiMetaAllowsWrite origMem inv mktInfo = true)
    (hOwn : memEq32 origMem mktInfo.ownerPtr inv.progKeyPtr = true)
    (hDp : mktInfo.dataPtr = AccountView.dataPtr mkt)
    (hDlGe : MktOff.size.toNat ≤ mktInfo.dataLen.toNat)
    (hDlNW : mktInfo.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hMktMem : inAccMem mkt (88 + MktOff.size.toNat))
    (hOffFit : off.toNat + 8 ≤ MktOff.size.toNat)
    (hCommit : ∀ a : UInt64, s'Mem a = if cpiAddrWritable origMem proposedMem inv a then proposedMem a else origMem a) :
    memReadU64 s'Mem (AccountView.dataPtr mkt + off) = memReadU64 proposedMem (AccountView.dataPtr mkt + off) := by
  have hDP : (AccountView.dataPtr mkt).toNat = mkt.toNat + 88 := by
    change (mkt + 88).toNat = mkt.toNat + 88
    rw [u64_add_toNat_noWrap (by have := hMktMem.2; have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
  have hOffNat : (AccountView.dataPtr mkt + off).toNat = mkt.toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by have := hMktMem.2; omega), hDP]
  have hByte : ∀ x : UInt64, inSpan (AccountView.dataPtr mkt + off) 8 x → s'Mem x = proposedMem x := fun x hx => by
    unfold inSpan at hx; have h8 : (8 : UInt64).toNat = 8 := rfl
    have hIn : x - mktInfo.dataPtr < mktInfo.dataLen := by
      rw [UInt64.lt_iff_toNat_lt, hDp, u64_sub_toNat_noWrap (by omega), hDP]; omega
    rw [hCommit x, cpiAddrWritable_of_owned_data origMem proposedMem inv mktInfo x hMem hWrt hOwn hDlNW hIn]; rfl
  let sA : SvmState := { SvmState.empty with mem := s'Mem }
  let sB : SvmState := { SvmState.empty with mem := proposedMem }
  exact readU64_eq_of_memEqRange (s1 := sA) (s2 := sB) (by have := hMktMem.2; omega) hByte

private theorem cpi_mkt_readU8_eq_proposed {origMem proposedMem s'Mem : UInt64 → UInt8}
    {inv : CpiInvocation} {mkt : AccountView} {mktInfo : CpiAccountInfo} {off : UInt64}
    (hMem : mktInfo ∈ inv.infos) (hWrt : cpiMetaAllowsWrite origMem inv mktInfo = true)
    (hOwn : memEq32 origMem mktInfo.ownerPtr inv.progKeyPtr = true)
    (hDp : mktInfo.dataPtr = AccountView.dataPtr mkt)
    (hDlGe : MktOff.size.toNat ≤ mktInfo.dataLen.toNat)
    (hDlNW : mktInfo.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hMktMem : inAccMem mkt (88 + MktOff.size.toNat))
    (hOffFit : off.toNat < MktOff.size.toNat)
    (hCommit : ∀ a : UInt64, s'Mem a = if cpiAddrWritable origMem proposedMem inv a then proposedMem a else origMem a) :
    s'Mem (AccountView.dataPtr mkt + off) = proposedMem (AccountView.dataPtr mkt + off) := by
  have hDP : (AccountView.dataPtr mkt).toNat = mkt.toNat + 88 := by
    change (mkt + 88).toNat = mkt.toNat + 88
    rw [u64_add_toNat_noWrap (by have := hMktMem.2; have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
  have hOffNat : (AccountView.dataPtr mkt + off).toNat = mkt.toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by have := hMktMem.2; omega), hDP]
  have hIn : (AccountView.dataPtr mkt + off) - mktInfo.dataPtr < mktInfo.dataLen := by
    rw [UInt64.lt_iff_toNat_lt, hDp, u64_sub_toNat_noWrap (by omega), hDP]; omega
  rw [hCommit _, cpiAddrWritable_of_owned_data origMem proposedMem inv mktInfo _ hMem hWrt hOwn hDlNW hIn]; rfl

private theorem cpiMetaAllowsWrite_mkt_at_1 {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {buf : Ptr} {mkt : AccountView} {mktInfo : CpiAccountInfo}
    (hMp : inv.metasPtr = buf + 40) (hMl : inv.metasLen = 7) (hBuf40 : buf + 40 ≠ 0)
    (hMeta1Pk : memReadU64 mem (buf + 56) = AccountView.keyPtr mkt)
    (hMeta1W : mem (buf + 64) = 1) (hMktW : mktInfo.isWritable = true)
    (hMktK : mktInfo.keyPtr = AccountView.keyPtr mkt) :
    cpiMetaAllowsWrite mem inv mktInfo = true := by
  unfold cpiMetaAllowsWrite
  have hNotF : (!mktInfo.isWritable || inv.metasLen == 0 || inv.metasPtr == 0) = false := by
    rw [hMktW, hMl, hMp]; simp [beq_eq_false_iff_ne.mpr hBuf40]
  rw [hNotF]; simp only [Bool.false_eq_true, ↓reduceIte, hMl, hMp]
  rw [show (7 : UInt64).toNat = 7 from rfl]
  simp only [decodeCpiMetas, List.any_cons, Bool.or_eq_true, Bool.and_eq_true]
  right; left
  have h56 : buf + 40 + 16 = buf + 56 := by rw [u64_add_assoc]; rfl
  have h64 : buf + 40 + 16 + 8 = buf + 64 := by rw [u64_add_assoc, u64_add_assoc]; rfl
  rw [h64, h56, hMeta1W, hMeta1Pk, hMktK]
  exact ⟨by decide, memEq32_self mem _⟩

private theorem inAccMem_of_slotDisj {s : SvmState} {acc : AccountView} {p : UInt64} {w : Nat}
    (h : accSlotDisjointFrom s acc p w) : inAccMem acc 88 :=
  ⟨h.1, by have := h.2.2.1; omega⟩

private theorem account_field_mem {a off : Ptr} {size width : Nat}
    (h : inAccMem a (88 + size)) (hFit : off.toNat + width ≤ size) :
    inAccMem (AccountView.dataPtr a + off) width :=
  inAccMem_sub (inAccMem_sub h (off := 88) (w := size) (by change 88 + size ≤ 88 + size; exact Nat.le_refl _)) hFit

private theorem market_stack_reads {s t : SvmState} {mkt : AccountView}
    (hm : inAccMem mkt (88 + MktOff.size.toNat))
    (h : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) :
    t.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) ∧
    t.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) ∧
    t.readU8 (AccountView.dataPtr mkt + MktOff.status) =
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
  ⟨stack_frame_readU64 (account_field_mem hm (by decide)) (fun x hx => h x (Nat.le_of_not_gt hx)),
    stack_frame_readU64 (account_field_mem hm (by decide)) (fun x hx => h x (Nat.le_of_not_gt hx)),
    h _ (account_field_mem hm (off := MktOff.status) (width := 1) (by decide)).1⟩

private theorem cpiDepositInsurance_ok
    {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView}
    {accs7 : Ptr} {amount : UInt64} {s s' : SvmState}
    (hSpLo : 560 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA0 : s.readU64 (accs7 + 0) = dex) (hA1 : s.readU64 (accs7 + 8) = mkt)
    (hA2 : s.readU64 (accs7 + 16) = owner) (hA3 : s.readU64 (accs7 + 24) = srcTok)
    (hA4 : s.readU64 (accs7 + 32) = mint) (hA5 : s.readU64 (accs7 + 40) = vaultPda)
    (hA6 : s.readU64 (accs7 + 48) = tokProg)
    (hMktWrt : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hLayout : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
    (hCore : CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler)
    (h : cpiDepositInsurance percProg accs7 amount s = .ok () s') :
    (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat + amount.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) + amount ∧
    s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) ∧
    s'.readU8 (AccountView.dataPtr mkt + MktOff.status) =
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) ∧
    s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
    s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) := by
  unfold cpiDepositInsurance at h
  iterate 7 replace h := SvmPeel.bind_loadU64_ok h
  rw [hA0, hA1, hA2, hA3, hA4, hA5, hA6] at h
  rcases (do_bind_ok_iff ..).mp h with ⟨buf, s0, hAl, h⟩
  rcases (stackAlloc_ok_iff 560 buf s s0).mp hAl with ⟨hBufEq, hs0⟩
  have h560 : ((560 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 560 := by decide
  rw [h560] at hBufEq; subst hs0
  have hBufNat : buf.toNat = s.stackSp.toNat - 560 := by
    rw [hBufEq, u64_sub_toNat_noWrap (by have : (560 : UInt64).toNat = 560 := rfl; omega)]; rfl
  have hBufHi : buf.toNat + 560 ≤ STACK_MEM_HI.toNat := by omega
  have hAccMem7 : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg], inAccMem a 88 :=
    fun a ha => inAccMem_of_slotDisj (hLayout.cpiDisjPool a ha)
  have hSetup : (cpi7CoreSetup buf percProg dex mkt owner srcTok mint vaultPda tokProg IxOp.depositInsurance amount >>=
      fun _ => sysInvokeSignedC buf (buf + 152) 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc)
      { s with stackSp := buf } = .ok () s' := by
    simpa only [cpi7CoreSetup_unfold, bind_assoc] using h
  obtain ⟨s1, _, hCp1, _, _, h560Out, hPk1, hMp1, hNm1, hDp1, hDl1, hOp1, hAmt1, hM1Pk, hM1W, hInfos1, h⟩ :=
    cpi7CoreSetup_ok hBufHi hAccMem7 hSetup
  rcases (do_bind_ok_iff ..).mp h with ⟨rc, s2, hInv, hReq⟩
  rcases (do_require_ok_iff ..).mp hReq with ⟨hRc0B, rfl⟩
  have hRc0 : rc = 0 := beq_iff_eq.mp hRc0B; subst hRc0
  have hOutAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x := fun x hx =>
    h560Out x (fun hin => by have := hin.2; omega)
  obtain ⟨_, _, _, proposedMem, hCall, _, _, _, _, hCommit⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 152) 7 0 0 s1 s' hInv
  let inv := decodeCpiInvocation s1.mem buf (buf + 152) 7 0 0 s1.callerProgramId s1.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr percProg := hPk1
  have hInvMp : inv.metasPtr = buf + 40 := hMp1
  have hInvMl : inv.metasLen = 7 := hNm1
  have hInvDp : inv.dataPtr = buf + 544 := hDp1
  have hInvDl : inv.dataLen = 9 := hDl1
  have hInvInfos : inv.infos =
      [mkAccInfo s (buf + 152) dex, mkAccInfo s (buf + 208) mkt, mkAccInfo s (buf + 264) owner,
       mkAccInfo s (buf + 320) srcTok, mkAccInfo s (buf + 376) mint, mkAccInfo s (buf + 432) vaultPda,
       mkAccInfo s (buf + 488) tokProg] := by
    change decodeCpiInfos s1.mem (buf + 152) (7 : UInt64).toNat = _
    rw [show (7 : UInt64).toNat = 7 from rfl]; exact hInfos1
  have hPercKeyPres : readPubkey s1 (AccountView.keyPtr percProg) = accKey s percProg :=
    stack_frame_readPubkey (inAccMem_sub hLayout.percMem (off := ABI.accKeyOffset) (by decide))
      (fun x hx => hOutAcc x (Nat.le_of_not_gt hx))
  have hMktOwnPres : accOwner s1 mkt = accOwner s mkt :=
    stack_frame_readPubkey (inAccMem_sub hLayout.mktMem (off := ABI.accOwnerOffset) (by decide))
      (fun x hx => hOutAcc x (Nat.le_of_not_gt hx))
  have hProgInv : isProgInv (accKey s percProg) s1.mem inv :=
    (isProgInv_iff_readPubkey (accKey s percProg) s1 inv).mpr (by rw [hInvProg, hPercKeyPres])
  have hMktAt1 : inv.infos[1]? = some (mkAccInfo s (buf + 208) mkt) := by rw [hInvInfos]; rfl
  have hCoreRes := hCore s1.mem proposedMem inv (mkAccInfo s (buf + 208) mkt)
    (by rw [← hCp1]; exact hCall) hProgInv hInvDl (by rw [hInvDp]; exact hOp1) hMktAt1 hMktLen
  have hAmtRead : memReadU64 s1.mem (inv.dataPtr + 1) = amount := by
    rw [hInvDp, u64_add_assoc, show (544 : UInt64) + 1 = 545 from rfl]; exact hAmt1
  have ⟨hInsEq1, hFrEq1, hStEq1⟩ := market_stack_reads hLayout.mktMem hOutAcc
  have hBuf40Ne0 : buf + 40 ≠ 0 := fun h0 => by
    have h40 := cpiBuf_add hBufHi 40 40 rfl (by decide)
    have := congrArg UInt64.toNat h0; rw [h40] at this; simp at this
  have hMktMetaW : cpiMetaAllowsWrite s1.mem inv (mkAccInfo s (buf + 208) mkt) = true :=
    cpiMetaAllowsWrite_mkt_at_1 hInvMp hInvMl hBuf40Ne0 hM1Pk hM1W (bne_iff_ne.mpr hMktWrt) rfl
  have hMktOwned : memEq32 s1.mem (mkAccInfo s (buf + 208) mkt).ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_readPubkey s1 _ _).mpr (by rw [hInvProg, hPercKeyPres]; exact hMktOwnPres.trans hMktOwn)
  have hMktIn : mkAccInfo s (buf + 208) mkt ∈ inv.infos := by rw [hInvInfos]; simp
  have hPostIns := cpi_mkt_readU64_eq_proposed (off := MktOff.insurance) hMktIn hMktMetaW hMktOwned rfl
    hMktLen hLayout.mktDlNW hLayout.mktMem (by decide) hCommit
  have hPostFr := cpi_mkt_readU64_eq_proposed (off := MktOff.insFronted) hMktIn hMktMetaW hMktOwned rfl
    hMktLen hLayout.mktDlNW hLayout.mktMem (by decide) hCommit
  have hPostSt := cpi_mkt_readU8_eq_proposed (off := MktOff.status) hMktIn hMktMetaW hMktOwned rfl
    hMktLen hLayout.mktDlNW hLayout.mktMem (by decide) hCommit
  have hPresSpan : ∀ (p : UInt64), inAccMem p 8 →
      (∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg], accSlotDisjointFrom s a p 8) →
      s'.readU64 p = s.readU64 p := by
    intro p hpM hDisjAll
    refine readU64_eq_of_memEqRange (Nat.le_of_lt hpM.2) fun x hx => ?_
    have hxRange : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 := by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, by omega⟩
    have hCwFalse : cpiAddrWritable s1.mem proposedMem inv x = false := by
      unfold cpiAddrWritable; rw [hInvInfos]
      have hEach : ∀ (a : AccountView) (k : UInt64) (kn : Nat),
          a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg] → k.toNat = kn → kn + 56 ≤ 560 →
          cpiAccountWritable s1.mem proposedMem inv (mkAccInfo s (buf + k) a) x = false := fun a k kn ha hk hkn =>
        cpiAccountWritable_false_of_disj (hDisjAll a ha)
          (by dsimp only [mkAccInfo, expectedCpiInfo]; rw [cpiBuf_add hBufHi k kn hk (by omega)]; omega)
          ⟨rfl, rfl, rfl, rfl⟩ hxRange hpM.1
      simp only [List.any_cons, List.any_nil, Bool.or_false,
        hEach dex 152 152 (by simp) rfl (by decide), hEach mkt 208 208 (by simp) rfl (by decide),
        hEach owner 264 264 (by simp) rfl (by decide), hEach srcTok 320 320 (by simp) rfl (by decide),
        hEach mint 376 376 (by simp) rfl (by decide), hEach vaultPda 432 432 (by simp) rfl (by decide),
        hEach tokProg 488 488 (by simp) rfl (by decide)]
    rw [hCommit x, hCwFalse]; exact hOutAcc x (by have := hpM.1; omega)
  have hPoolTotMem : inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 :=
    account_field_mem hLayout.poolMem (off := InsPoolOff.totalShares) (width := 8) (by decide)
  have hRecShMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.shares) 8 :=
    account_field_mem hLayout.recMem (off := InsRecOff.shares) (width := 8) (by decide)
  rcases hCoreRes with ⟨hNW, hPropI, hPropF, hPropS⟩
  dsimp only [mkAccInfo, expectedCpiInfo] at hNW hPropI hPropF hPropS
  rw [hAmtRead, memReadU64_eq_readU64, hInsEq1] at hNW hPropI
  rw [memReadU64_eq_readU64, hFrEq1] at hPropF
  have hRecDisjSh : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
      accSlotDisjointFrom s a (AccountView.dataPtr receipt + InsRecOff.shares) 8 := fun a ha => by
    have ⟨h1, h2, h3, h4⟩ := hLayout.cpiDisjRec a ha
    have hRD : inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat :=
      inAccMem_sub hLayout.recMem (off := 88) (w := InsRecOff.size.toNat) (by decide)
    have hShNat : (AccountView.dataPtr receipt + InsRecOff.shares).toNat = (AccountView.dataPtr receipt).toNat + 8 := by
      rw [u64_add_toNat_noWrap (by have := hRD.2; have : InsRecOff.shares.toNat = 8 := rfl;
                                   have : InsRecOff.size.toNat = 104 := rfl; omega)]; rfl
    exact ⟨h1, h2, h3, by have : InsRecOff.size.toNat = 104 := rfl; omega⟩
  refine ⟨hNW, ?_, ?_, ?_, hPresSpan _ hPoolTotMem hLayout.cpiDisjPool, hPresSpan _ hRecShMem hRecDisjSh⟩
  · change memReadU64 s'.mem _ = _; rw [hPostIns, hPropI]
  · change memReadU64 s'.mem _ = _; rw [hPostFr, hPropF]
  · change s'.mem _ = _; rw [hPostSt, hPropS]; exact hStEq1

private theorem cpiWithdrawInsurance_ok
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
    {accs7 : Ptr} {payout : UInt64} {cooldownPtr delayPtr : Ptr} {bump : UInt8} {s s' : SvmState}
    (hSpLo : 736 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA0 : s.readU64 (accs7 + 0) = dex) (hA1 : s.readU64 (accs7 + 8) = mkt)
    (hA2 : s.readU64 (accs7 + 16) = pool) (hA3 : s.readU64 (accs7 + 24) = destTok)
    (hA4 : s.readU64 (accs7 + 32) = mint) (hA5 : s.readU64 (accs7 + 40) = vaultPda)
    (hA6 : s.readU64 (accs7 + 48) = tokProg)
    (hMktWrt : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hCdMem : inAccMem cooldownPtr 8) (hDelMem : inAccMem delayPtr 8)
    (hLayout : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hCore : CoreInsWithdrawCpiContract (accKey s percProg) s.cpiHandler)
    (h : cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt) cooldownPtr delayPtr bump s = .ok () s') :
    payout.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat ∧
    s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) - payout ∧
    s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) ∧
    s'.readU8 (AccountView.dataPtr mkt + MktOff.status) =
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) ∧
    s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
    s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) ∧
    (∃ (sCpi : SvmState) (inv : CpiInvocation),
      isProgInv (accKey s percProg) sCpi.mem inv ∧
      inv.dataLen = 9 ∧ sCpi.mem inv.dataPtr = IxOp.withdrawInsurance ∧
      memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧
      inv.seedsLen = 1 ∧
      decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr)
        (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
        some (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++
          u64ToLeBytes (s.readU64 cooldownPtr) ++
          (if s.readU64 delayPtr = 0 then [] else u64ToLeBytes (s.readU64 delayPtr)) ++ [bump])) := by
  unfold cpiWithdrawInsurance at h
  iterate 7 replace h := SvmPeel.bind_loadU64_ok h
  rw [hA0, hA1, hA2, hA3, hA4, hA5, hA6] at h
  rcases (do_bind_ok_iff ..).mp h with ⟨buf, s0, hAl, h⟩
  rcases (stackAlloc_ok_iff 736 buf s s0).mp hAl with ⟨hBufEq, hs0⟩
  have h656 : ((736 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 736 := by decide
  rw [h656] at hBufEq; subst hs0
  have hBufNat : buf.toNat = s.stackSp.toNat - 736 := by
    rw [hBufEq, u64_sub_toNat_noWrap (by have : (736 : UInt64).toNat = 736 := rfl; omega)]; rfl
  have hBufHi656 : buf.toNat + 736 ≤ STACK_MEM_HI.toNat := by omega
  have hBufHi560 : buf.toNat + 560 ≤ STACK_MEM_HI.toNat := by omega
  have hAccMem7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg], inAccMem a 88 :=
    fun a ha => inAccMem_of_slotDisj (hLayout.cpiDisjRec a ha)
  have hRecDisjSh : ∀ a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg],
      accSlotDisjointFrom s a (AccountView.dataPtr receipt + InsRecOff.shares) 8 := fun a ha => by
    have ⟨h1, h2, h3, h4⟩ := hLayout.cpiDisjRec a ha
    have hRD : inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat :=
      inAccMem_sub hLayout.recMem (off := 88) (w := InsRecOff.size.toNat) (by decide)
    have hShNat : (AccountView.dataPtr receipt + InsRecOff.shares).toNat =
        (AccountView.dataPtr receipt).toNat + 8 := by
      rw [u64_add_toNat_noWrap (by
        have := hRD.2; have : InsRecOff.shares.toNat = 8 := rfl
        have : InsRecOff.size.toNat = 104 := rfl; omega)]; rfl
    exact ⟨h1, h2, h3, by have : InsRecOff.size.toNat = 104 := rfl; omega⟩
  have hSetup : (cpi7CoreSetup buf percProg dex mkt pool destTok mint vaultPda tokProg IxOp.withdrawInsurance payout >>=
      fun _ => writeInsPoolPdaSeedsD (buf + 560) (AccountView.keyPtr mkt) cooldownPtr delayPtr bump >>=
      fun _ => sysInvokeSignedC buf (buf + 152) 7 (buf + 560 + 80) 1 >>= fun rc => SolanaM.require (rc == 0) rc)
      { s with stackSp := buf } = .ok () s' := by
    simpa only [cpi7CoreSetup_unfold, bind_assoc] using h
  obtain ⟨s1, _, hCp1, _, _, h560Out, hPk1, hMp1, hNm1, hDp1, hDl1, hOp1, hAmt1, hM1Pk, hM1W, hInfos1, h⟩ :=
    cpi7CoreSetup_ok hBufHi560 hAccMem7 hSetup
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s2, hSeeds, h⟩
  have h560Nat := cpiBuf_add hBufHi656 560 560 rfl (by decide)
  have hSbufNe0 : buf + 560 ≠ 0 := fun h0 => by
    have := congrArg UInt64.toNat h0; rw [h560Nat] at this; simp at this
  have hMktKeyMem : inAccMem (AccountView.keyPtr mkt) 32 := inAccMem_sub hLayout.mktMem (off := ABI.accKeyOffset) (w := 32) (by decide)
  have hCdMem1 : inAccMem cooldownPtr 8 := hCdMem
  have ⟨_, hCp2, _, _, h96Out, sgp, sgn, hSgPtr, hSgLen, hSeedGrp⟩ :=
    writeInsPoolPdaSeedsD_ok hSbufNe0 (by rw [h560Nat]; omega) hMktKeyMem hCdMem1 hDelMem hSeeds
  rcases (do_bind_ok_iff ..).mp h with ⟨rc, s3, hInv, hReq⟩
  rcases (do_require_ok_iff ..).mp hReq with ⟨hRc0B, rfl⟩
  have hRc0 : rc = 0 := beq_iff_eq.mp hRc0B; subst hRc0
  have hS2EqS1Low : ∀ x : UInt64, x.toNat < buf.toNat + 560 → s2.mem x = s1.mem x := fun x hx =>
    h96Out x (fun hin => by have := hin.1; rw [h560Nat] at this; omega)
  have hOutAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s.mem x := fun x hx => by
    rw [h96Out x (fun hin => by have := hin.2; rw [h560Nat] at this; omega),
        h560Out x (fun hin => by have := hin.2; omega)]
  have hLowU64 : ∀ (k : UInt64) (kn : Nat), k.toNat = kn → kn + 8 ≤ 560 → s2.readU64 (buf + k) = s1.readU64 (buf + k) := by
    intro k kn hk hkn
    have hK := cpiBuf_add hBufHi560 k kn hk (by omega)
    have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hS2EqS1Low x (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
  have hLowMem : ∀ (k : UInt64) (kn : Nat), k.toNat = kn → kn < 560 → s2.mem (buf + k) = s1.mem (buf + k) :=
    fun k kn hk hkn => hS2EqS1Low (buf + k) (by rw [cpiBuf_add hBufHi560 k kn hk (by omega)]; omega)
  obtain ⟨_, _, _, proposedMem, hCall, _, _, _, _, hCommit⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 152) 7 (buf + 560 + 80) 1 s2 s' hInv
  let inv := decodeCpiInvocation s2.mem buf (buf + 152) 7 (buf + 560 + 80) 1 s2.callerProgramId s2.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr percProg := by
    change s2.readU64 buf = _; rw [show buf = buf + 0 from (u64_add_0 buf).symm, hLowU64 0 0 rfl (by decide), u64_add_0]; exact hPk1
  have hInvMp : inv.metasPtr = buf + 40 := (hLowU64 8 8 rfl (by decide)).trans hMp1
  have hInvMl : inv.metasLen = 7 := (hLowU64 16 16 rfl (by decide)).trans hNm1
  have hInvDp : inv.dataPtr = buf + 544 := (hLowU64 24 24 rfl (by decide)).trans hDp1
  have hInvDl : inv.dataLen = 9 := (hLowU64 32 32 rfl (by decide)).trans hDl1
  have hInfos2 : decodeCpiInfos s2.mem (buf + 152) 7 = decodeCpiInfos s1.mem (buf + 152) 7 := by
    have h152 := cpiBuf_add hBufHi560 152 152 rfl (by decide)
    have hTop : STACK_MEM_HI.toNat = 0x300000000 := rfl
    apply decodeCpiInfos_congr _ _ (by omega)
    intro x hx
    apply hS2EqS1Low
    unfold inSpanNat at hx
    omega
  have hInvInfos : inv.infos =
      [mkAccInfo s (buf + 152) dex, mkAccInfo s (buf + 208) mkt, mkAccInfo s (buf + 264) pool,
       mkAccInfo s (buf + 320) destTok, mkAccInfo s (buf + 376) mint, mkAccInfo s (buf + 432) vaultPda,
       mkAccInfo s (buf + 488) tokProg] := by
    change decodeCpiInfos s2.mem (buf + 152) (7 : UInt64).toNat = _
    rw [show (7 : UInt64).toNat = 7 from rfl, hInfos2]; exact hInfos1
  have hPercKeyPres : readPubkey s2 (AccountView.keyPtr percProg) = accKey s percProg :=
    stack_frame_readPubkey (inAccMem_sub hLayout.percMem (off := ABI.accKeyOffset) (by decide))
      (fun x hx => hOutAcc x (Nat.le_of_not_gt hx))
  have hMktOwnPres : accOwner s2 mkt = accOwner s mkt :=
    stack_frame_readPubkey (inAccMem_sub hLayout.mktMem (off := ABI.accOwnerOffset) (by decide))
      (fun x hx => hOutAcc x (Nat.le_of_not_gt hx))
  have hPoolOwnPres : accOwner s2 pool = accOwner s pool :=
    stack_frame_readPubkey (inAccMem_sub hLayout.poolMem (off := ABI.accOwnerOffset) (by decide))
      (fun x hx => hOutAcc x (Nat.le_of_not_gt hx))
  have hMktKeyPres1 : readPubkey s1 (AccountView.keyPtr mkt) = accKey s mkt :=
    readPubkey_eq_of_mem_eq_outside (W := fun x => x.toNat < STACK_MEM_HI.toNat) (Nat.le_of_lt hMktKeyMem.2)
      (fun x hx => h560Out x (fun hin => by have := hin.2; have : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt hx; omega))
      (fun x hx => by unfold inSpan at hx; have := hMktKeyMem.1; omega)
  have hCdPres1 : s1.readU64 cooldownPtr = s.readU64 cooldownPtr :=
    readU64_eq_of_mem_eq_outside (W := fun x => x.toNat < STACK_MEM_HI.toNat) (Nat.le_of_lt hCdMem.2)
      (fun x hx => h560Out x (fun hin => by have := hin.2; have : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt hx; omega))
      (fun x hx => by unfold inSpan at hx; have := hCdMem.1; omega)
  have hDelPres1 : s1.readU64 delayPtr = s.readU64 delayPtr :=
    readU64_eq_of_mem_eq_outside (W := fun x => x.toNat < STACK_MEM_HI.toNat) (Nat.le_of_lt hDelMem.2)
      (fun x hx => h560Out x (fun hin => by
        have := hin.2; have : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt hx; omega))
      (fun x hx => by unfold inSpan at hx; have := hDelMem.1; omega)
  have hProgInv : isProgInv (accKey s percProg) s2.mem inv :=
    (isProgInv_iff_readPubkey (accKey s percProg) s2 inv).mpr (by rw [hInvProg, hPercKeyPres])
  have hMktAt1 : inv.infos[1]? = some (mkAccInfo s (buf + 208) mkt) := by rw [hInvInfos]; rfl
  have hOp2 : s2.mem inv.dataPtr = IxOp.withdrawInsurance := by rw [hInvDp, hLowMem 544 544 rfl (by decide)]; exact hOp1
  have hAmt2 : memReadU64 s2.mem (inv.dataPtr + 1) = payout := by
    rw [hInvDp, u64_add_assoc, show (544 : UInt64) + 1 = 545 from rfl, memReadU64_eq_readU64, hLowU64 545 545 rfl (by decide)]; exact hAmt1
  have hCoreRes := hCore s2.mem proposedMem inv (mkAccInfo s (buf + 208) mkt)
    (by rw [← hCp1, ← hCp2]; exact hCall) hProgInv hInvDl hOp2 hMktAt1 hMktLen
  have ⟨hInsEq2, hFrEq2, hStEq2⟩ := market_stack_reads hLayout.mktMem hOutAcc
  have hBuf40Ne0 : buf + 40 ≠ 0 := fun h0 => by
    have h40 := cpiBuf_add hBufHi560 40 40 rfl (by decide)
    have := congrArg UInt64.toNat h0; rw [h40] at this; simp at this
  have hMktMetaW : cpiMetaAllowsWrite s2.mem inv (mkAccInfo s (buf + 208) mkt) = true :=
    cpiMetaAllowsWrite_mkt_at_1 hInvMp hInvMl hBuf40Ne0 ((hLowU64 56 56 rfl (by decide)).trans hM1Pk)
      ((hLowMem 64 64 rfl (by decide)).trans hM1W) (bne_iff_ne.mpr hMktWrt) rfl
  have hMktOwned : memEq32 s2.mem (mkAccInfo s (buf + 208) mkt).ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_readPubkey s2 _ _).mpr (by rw [hInvProg, hPercKeyPres]; exact hMktOwnPres.trans hMktOwn)
  have hPoolNotOwned : memEq32 s2.mem (mkAccInfo s (buf + 264) pool).ownerPtr inv.progKeyPtr = false := by
    cases hEq : memEq32 s2.mem (mkAccInfo s (buf + 264) pool).ownerPtr inv.progKeyPtr with
    | false => rfl
    | true =>
      have hPk := (memEq32_iff_readPubkey s2 _ _).mp hEq
      rw [hInvProg, hPercKeyPres] at hPk
      exact absurd (hPoolOwnPres.symm.trans hPk) hLayout.poolNotCoreOwned
  have hMktIn : mkAccInfo s (buf + 208) mkt ∈ inv.infos := by rw [hInvInfos]; simp
  have hPostIns := cpi_mkt_readU64_eq_proposed (off := MktOff.insurance) hMktIn hMktMetaW hMktOwned rfl
    hMktLen hLayout.mktDlNW hLayout.mktMem (by decide) hCommit
  have hPostFr := cpi_mkt_readU64_eq_proposed (off := MktOff.insFronted) hMktIn hMktMetaW hMktOwned rfl
    hMktLen hLayout.mktDlNW hLayout.mktMem (by decide) hCommit
  have hPostSt := cpi_mkt_readU8_eq_proposed (off := MktOff.status) hMktIn hMktMetaW hMktOwned rfl
    hMktLen hLayout.mktDlNW hLayout.mktMem (by decide) hCommit
  have hPoolTotMem : inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 :=
    account_field_mem hLayout.poolMem (off := InsPoolOff.totalShares) (width := 8) (by decide)
  have hRecShMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.shares) 8 :=
    account_field_mem hLayout.recMem (off := InsRecOff.shares) (width := 8) (by decide)
  have hPoolPres : s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) := by
    refine readU64_eq_of_memEqRange (Nat.le_of_lt hPoolTotMem.2) fun x hx => ?_
    have hxRange : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 := by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, by omega⟩
    have hCwFalse : cpiAddrWritable s2.mem proposedMem inv x = false := by
      unfold cpiAddrWritable; rw [hInvInfos]
      have hEach : ∀ (a : AccountView) (k : UInt64) (kn : Nat),
          a ∈ [dex, mkt, destTok, mint, vaultPda, tokProg] → k.toNat = kn → kn + 56 ≤ 560 →
          cpiAccountWritable s2.mem proposedMem inv (mkAccInfo s (buf + k) a) x = false := fun a k kn ha hk hkn =>
        cpiAccountWritable_false_of_disj (hLayout.cpiDisjPool a ha)
          (by dsimp only [mkAccInfo, expectedCpiInfo]; rw [cpiBuf_add hBufHi560 k kn hk (by omega)]; omega)
          ⟨rfl, rfl, rfl, rfl⟩ hxRange hPoolTotMem.1
      have hPoolF : cpiAccountWritable s2.mem proposedMem inv (mkAccInfo s (buf + 264) pool) x = false :=
        cpiAccountWritable_false_of_not_owned_and_data hLayout.poolMem rfl hPoolNotOwned hxRange
      simp only [List.any_cons, List.any_nil, Bool.or_false, hPoolF,
        hEach dex 152 152 (by simp) rfl (by decide), hEach mkt 208 208 (by simp) rfl (by decide),
        hEach destTok 320 320 (by simp) rfl (by decide), hEach mint 376 376 (by simp) rfl (by decide),
        hEach vaultPda 432 432 (by simp) rfl (by decide), hEach tokProg 488 488 (by simp) rfl (by decide)]
    rw [hCommit x, hCwFalse]; exact hOutAcc x (by have := hPoolTotMem.1; omega)
  have hRecPres : s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) := by
    refine readU64_eq_of_memEqRange (Nat.le_of_lt hRecShMem.2) fun x hx => ?_
    have hxRange : (AccountView.dataPtr receipt + InsRecOff.shares).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr receipt + InsRecOff.shares).toNat + 8 := by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, by omega⟩
    have hCwFalse : cpiAddrWritable s2.mem proposedMem inv x = false := by
      unfold cpiAddrWritable; rw [hInvInfos]
      have hEach : ∀ (a : AccountView) (k : UInt64) (kn : Nat),
          a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg] → k.toNat = kn → kn + 56 ≤ 560 →
          cpiAccountWritable s2.mem proposedMem inv (mkAccInfo s (buf + k) a) x = false := fun a k kn ha hk hkn =>
        cpiAccountWritable_false_of_disj (hRecDisjSh a ha)
          (by dsimp only [mkAccInfo, expectedCpiInfo]; rw [cpiBuf_add hBufHi560 k kn hk (by omega)]; omega)
          ⟨rfl, rfl, rfl, rfl⟩ hxRange hRecShMem.1
      simp only [List.any_cons, List.any_nil, Bool.or_false,
        hEach dex 152 152 (by simp) rfl (by decide), hEach mkt 208 208 (by simp) rfl (by decide),
        hEach pool 264 264 (by simp) rfl (by decide), hEach destTok 320 320 (by simp) rfl (by decide),
        hEach mint 376 376 (by simp) rfl (by decide), hEach vaultPda 432 432 (by simp) rfl (by decide),
        hEach tokProg 488 488 (by simp) rfl (by decide)]
    rw [hCommit x, hCwFalse]; exact hOutAcc x (by have := hRecShMem.1; omega)
  rcases hCoreRes with ⟨hLe, hPropI, hPropF, hPropS⟩
  dsimp only [mkAccInfo, expectedCpiInfo] at hLe hPropI hPropF hPropS
  rw [hAmt2, memReadU64_eq_readU64, hInsEq2] at hLe hPropI
  rw [memReadU64_eq_readU64, hFrEq2] at hPropF
  refine ⟨hLe, ?_, ?_, ?_, hPoolPres, hRecPres, s2, inv, hProgInv, hInvDl, hOp2, hAmt2, rfl, ?_⟩
  · change memReadU64 s'.mem _ = _; rw [hPostIns, hPropI]
  · change memReadU64 s'.mem _ = _; rw [hPostFr, hPropF]
  · change s'.mem _ = _; rw [hPostSt, hPropS]; exact hStEq2
  · change decodeSignerSeedGroup s2.mem (s2.readU64 (buf + 560 + 80)) (s2.readU64 (buf + 560 + 80 + 8)).toNat = _
    rw [hSgPtr, u64_add_assoc (buf + 560) 80 8, show (80 : UInt64) + 8 = 88 from rfl, hSgLen,
      hSeedGrp, hMktKeyPres1, hCdPres1, hDelPres1]

private theorem log64_mem_eq {a b c d e : UInt64} {s s' : SvmState}
    (h : log64 a b c d e s = .ok () s') : s'.mem = s.mem := by
  unfold log64 sysLog64 at h; injection h with _ hs; subst hs; rfl

/-- The deposit handler credits cash and writes the exact priced shares. An initialized pool takes a deposit step. -/
theorem compiled_insDeposit_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok srcTok s ∧ AccountView.nextCursor srcTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      accOwner s mkt = accKey s percProg ∧
      s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      (InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
       CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler →
       ∃ minted newTotSh : UInt64,
       let amt  := (s.readU64 (ix.ptr + 1)).toNat
       let I    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S    := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res  := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       let I'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S'   := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       0 < amt ∧ I' = I + amt ∧ F' = F ∧ res' = res ∧ S' = newTotSh.toNat ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat =
         (if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
          else (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat) + minted.toNat ∧
       ((S = 0 ∧ DEAD_INS_SHARES.toNat < amt ∧ minted.toNat = amt - DEAD_INS_SHARES.toNat ∧
          S' = I + F + amt ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ S' ∧ 0 < S') ∨
        (0 < S ∧ 0 < I + F ∧ 0 < minted.toNat ∧
          minted.toNat = (amt * S) / (I + F) ∧ S' = S + minted.toNat ∧
          (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
          (I + F) * S' ≤ (I' + F') * S ∧ I * S' ≤ I' * S))) := by
  peel_deposit_checks
  rcases (do_bind_ok_iff ..).mp h with ⟨maxF, sCap, hMDCap, h⟩
  have hSpRoomCap : MathSpecs.StackRoom s 8 := ⟨by omega, hSpHi⟩
  have ⟨_, _, _, _, hStepCap, hCapFrame, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ maxF s sCap hSpRoomCap hMDCap
  have hMetaCap := MathSpecs.mulDiv64_preservesMeta _ _ _ s maxF sCap hMDCap
  have ⟨_, h⟩ := SvmPeel.bind_require_ok h
  have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_rawLoadU64_ok h)
  let amount := s.readU64 (ix.ptr + 1); let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
  let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
  -- Peel receipt init + share calculation + post-CPI tail together
  have hSpCapHi : sCap.stackSp.toNat ≤ STACK_MEM_HI.toNat := by have := hStepCap.2; omega
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨minted, newTotSh, s2, hMintStack, hCp2, hS2Frame, hMintInfo, h⟩ :=
    peel_mint ⟨by have := hStepCap.1; omega, hSpCapHi⟩ h
  rw [hNavNat] at hMintInfo
  have ⟨_, h⟩ := SvmPeel.bind_require_ok h
  have hSp2Lo : 656 < s2.stackSp.toNat := by have := hMintStack.1; have := hStepCap.1; omega
  have hSp2Hi : s2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hMintStack.2 hSpCapHi
  have hCp2 := hCp2.trans hMetaCap.2.2.2.2.2.2.2
  obtain ⟨s1, hSp1, hCp1, _, hS1Mem, h⟩ := peel_receipt (pool := pool) (receipt := receipt) (owner := owner) h
  have hCp1 := hCp1.trans hCp2
  have hSp1Lo : 656 < s1.stackSp.toNat := by rw [hSp1]; exact hSp2Lo
  have hSp1Hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSp1]; exact hSp2Hi
  replace h := SvmPeel.bind_loadU64_ok h
  rcases (do_bind_ok_iff ..).mp h with ⟨newRecSh, sR, hAddRec, h⟩
  rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAddRec with ⟨_, _, hNewRecNat, hSR⟩; subst sR
  rcases (do_bind_ok_iff ..).mp h with ⟨curSlot, sClk, hClk, h⟩
  have ⟨_, _, hSpClk, hClkFrame, _⟩ := do_getSlot_ok (by omega) hSp1Hi (ins_getClockSlot_eq curSlot s1 sClk hClk)
  have hClkMeta := getClockSlot_meta hClk
  iterate 2 replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU32_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  have hSpClkNat : sClk.stackSp.toNat = s1.stackSp.toNat - 40 := by
    rw [hSpClk, u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
  obtain ⟨accs7, sAccs, _, _, hSpAccsNat, hCpAccs, _, hAccsOut, hA0, hA1, hA2, hA3, hA4, hA5, hA6, h⟩ :=
    peel_accs7_alloc (by show 56 < sClk.stackSp.toNat; omega) (by show sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat; omega) h
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sPostCpi, hCpi, hLog⟩
  have hLogMem := log64_mem_eq hLog
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, h0,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNB), UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIxB),
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hOwnSig, hPoolOwn, hPoolMag, hPP, hMk, hMkOwn, beq_iff_eq.mp hMkMagB,
    fun hLayout hCore => ?_⟩
  -- Account memory preservation from s to sAccs outside receipt.data and pool.totalShares
  have hRecDatMem : inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat :=
    inAccMem_sub hLayout.recMem (off := 88) (w := InsRecOff.size.toNat) (by decide)
  have hPoolDatMem : inAccMem (AccountView.dataPtr pool) InsPoolOff.size.toNat :=
    inAccMem_sub hLayout.poolMem (off := 88) (w := InsPoolOff.size.toNat) (by decide)
  have hPoolTotMem : inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 :=
    inAccMem_sub hPoolDatMem (off := InsPoolOff.totalShares) (w := 8) (by decide)
  have hRecShMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.shares) 8 :=
    inAccMem_sub hRecDatMem (off := InsRecOff.shares) (w := 8) (by decide)
  have hRecBktMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) 4 :=
    inAccMem_sub hRecDatMem (off := InsRecOff.lastDepositBucket) (w := 4) (by decide)
  have hRecSlotMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) 8 :=
    inAccMem_sub hRecDatMem (off := InsRecOff.lastDepositSlot) (w := 8) (by decide)
  have hMktDatMem : inAccMem (AccountView.dataPtr mkt) MktOff.size.toNat :=
    inAccMem_sub hLayout.mktMem (off := 88) (w := MktOff.size.toNat) (by decide)
  have hInRecSlot : ∀ x, inSpan (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) 8 x →
      inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hRecDatMem.2; have : InsRecOff.lastDepositSlot.toNat = 80 := rfl;
                          have : InsRecOff.size.toNat = 104 := rfl; omega) (by decide) hin
  have hInRecBkt : ∀ x, inSpan (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) 4 x →
      inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hRecDatMem.2; have : InsRecOff.lastDepositBucket.toNat = 4 := rfl;
                          have : InsRecOff.size.toNat = 104 := rfl; omega) (by decide) hin
  have hInRecSh : ∀ x, inSpan (AccountView.dataPtr receipt + InsRecOff.shares) 8 x →
      inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hRecDatMem.2; have : InsRecOff.shares.toNat = 8 := rfl;
                          have : InsRecOff.size.toNat = 104 := rfl; omega) (by decide) hin
  have hInPoolTot : ∀ x, inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x →
      inSpan (AccountView.dataPtr pool) InsPoolOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hPoolDatMem.2; have : InsPoolOff.totalShares.toNat = 16 := rfl;
                          have : InsPoolOff.size.toNat = 160 := rfl; omega) (by decide) hin
  have ⟨hS1OutCap, hS1RecShCap⟩ := hS1Mem hRecDatMem
  have hS1AccOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x → s1.mem x = s.mem x := fun x hx hNotR =>
    (hS1OutCap x hNotR).trans ((hS2Frame x (by omega)).trans (hCapFrame x (by omega)))
  have hSClkAccOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x → sClk.mem x = s.mem x := fun x hx hNotR => by
    rw [hClkFrame x (by omega), hS1AccOut x hx hNotR]
  have hSAccsOutAll : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x →
      ¬ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x → sAccs.mem x = s.mem x := fun x hx hNotR hNotP => by
    rw [hAccsOut x hx,
        mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hRecSlotMem.2) (fun hin => hNotR (hInRecSlot x hin)),
        mem_writeU32_outside _ _ x _ (Nat.le_of_lt hRecBktMem.2) (fun hin => hNotR (hInRecBkt x hin)),
        mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hRecShMem.2) (fun hin => hNotR (hInRecSh x hin)),
        mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hPoolTotMem.2) hNotP,
        hSClkAccOut x hx hNotR]
  -- Exact reads at sAccs
  have hSAccsPoolTot : sAccs.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = newTotSh := by
    rw [readU64_eq_of_memEqRange (s2 := sClk.writeU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) newTotSh)
        (Nat.le_of_lt hPoolTotMem.2) (fun x hx => by
      rw [hAccsOut x (by unfold inSpan at hx; have := hPoolTotMem.1; omega)]
      have hNotR : ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x :=
        not_inSpan_of_spansDisjoint hLayout.poolRecDisj (hInPoolTot x hx)
      rw [mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hRecSlotMem.2) (fun hin => hNotR (hInRecSlot x hin)),
          mem_writeU32_outside _ _ x _ (Nat.le_of_lt hRecBktMem.2) (fun hin => hNotR (hInRecBkt x hin)),
          mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hRecShMem.2) (fun hin => hNotR (hInRecSh x hin))]),
      SvmState.readU64_writeU64_same]
  have hSAccsRecSh : sAccs.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = newRecSh := by
    have hSlotDisjSh : spansDisjoint (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) 8 (AccountView.dataPtr receipt + InsRecOff.shares) 8 := by
      unfold spansDisjoint
      rw [u64_add_toNat_noWrap (by have := hRecDatMem.2; have : InsRecOff.lastDepositSlot.toNat = 80 := rfl;
                                   have : InsRecOff.size.toNat = 104 := rfl; omega),
          u64_add_toNat_noWrap (by have := hRecDatMem.2; have : InsRecOff.shares.toNat = 8 := rfl;
                                   have : InsRecOff.size.toNat = 104 := rfl; omega)]
      right; have : InsRecOff.lastDepositSlot.toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl; have : InsRecOff.shares.toNat = 8 := rfl; omega
    have hBktDisjSh : spansDisjoint (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) 4 (AccountView.dataPtr receipt + InsRecOff.shares) 8 := by
      unfold spansDisjoint
      rw [u64_add_toNat_noWrap (by have := hRecDatMem.2; have : InsRecOff.lastDepositBucket.toNat = 4 := rfl;
                                   have : InsRecOff.size.toNat = 104 := rfl; omega),
          u64_add_toNat_noWrap (by have := hRecDatMem.2; have : InsRecOff.shares.toNat = 8 := rfl;
                                   have : InsRecOff.size.toNat = 104 := rfl; omega)]
      left; have : InsRecOff.lastDepositBucket.toNat = 4 := rfl; have : (4 : UInt64).toNat = 4 := rfl; have : InsRecOff.shares.toNat = 8 := rfl; omega
    rw [readU64_eq_of_memEqRange (s2 := (sClk.writeU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) newTotSh).writeU64 (AccountView.dataPtr receipt + InsRecOff.shares) newRecSh)
        (Nat.le_of_lt hRecShMem.2) (fun x hx => by
      rw [hAccsOut x (by unfold inSpan at hx; have := hRecShMem.1; omega),
          mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hRecSlotMem.2) (not_inSpan_of_spansDisjoint hSlotDisjSh hx),
          mem_writeU32_outside _ _ x _ (Nat.le_of_lt hRecBktMem.2) (not_inSpan_of_spansDisjoint hBktDisjSh hx)]),
      SvmState.readU64_writeU64_same]
  -- Lift account reads & layout to sAccs
  have hSlotMemEq : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
      ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat →
      sAccs.mem x = s.mem x := fun a ha x hxLo hxHi => by
    have ⟨hA1, _, _, hDisjP⟩ := hLayout.cpiDisjPool a ha
    have ⟨_, _, _, hDisjR⟩ := hLayout.cpiDisjRec a ha
    exact hSAccsOutAll x (by omega)
      (fun hin => by unfold inSpan at hin; omega)
      (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hDlPres : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
      sAccs.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun a ha => by
    have hAM := inAccMem_of_slotDisj (hLayout.cpiDisjPool a ha)
    have hDlM := inAccMem_sub hAM (off := ABI.accDataLenOffset) (w := 8) (by decide)
    have hDlNat : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := by
      rw [u64_add_toNat_noWrap (by have := hAM.2; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
    exact readU64_eq_of_memEqRange (Nat.le_of_lt hDlM.2) (fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
      exact hSlotMemEq a ha x (by omega) (by omega))
  have hLayoutAccs : InsDepositLayoutOk sAccs pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg :=
    { poolMem := hLayout.poolMem, recMem := hLayout.recMem, mktMem := hLayout.mktMem, percMem := hLayout.percMem
      mktDlNW := by rw [hDlPres mkt (by simp)]; exact hLayout.mktDlNW
      poolRecDisj := hLayout.poolRecDisj, recMktDisj := hLayout.recMktDisj, poolMktDisj := hLayout.poolMktDisj
      percPoolDisj := hLayout.percPoolDisj, percRecDisj := hLayout.percRecDisj
      cpiDisjPool := fun a ha => by
        have hD := hLayout.cpiDisjPool a ha; unfold accSlotDisjointFrom at hD ⊢; rw [hDlPres a ha]; exact hD
      cpiDisjRec := fun a ha => by
        have hD := hLayout.cpiDisjRec a ha; unfold accSlotDisjointFrom at hD ⊢; rw [hDlPres a ha]; exact hD }
  have hMktWrtAccs : sAccs.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 := by
    have hW := hSlotMemEq mkt (by simp) (mkt + ABI.accIsWritableOffset)
      (by rw [u64_add_toNat_noWrap (by have := hLayout.mktMem.2; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; omega)
      (by rw [u64_add_toNat_noWrap (by have := hLayout.mktMem.2; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
    change sAccs.mem _ ≠ 0; rw [hW]; exact hMktWrt
  have hPercKeyAccs : accKey sAccs percProg = accKey s percProg := by
    have hK : inAccMem (AccountView.keyPtr percProg) 32 := inAccMem_sub hLayout.percMem (off := ABI.accKeyOffset) (w := 32) (by decide)
    have hKP : (AccountView.keyPtr percProg).toNat = percProg.toNat + 8 := by
      change (percProg + 8).toNat = percProg.toNat + 8
      rw [u64_add_toNat_noWrap (by have := hLayout.percMem.2; have : (8 : UInt64).toNat = 8 := rfl; omega)]; rfl
    refine readPubkey_eq_of_mem_eq_outside (W := fun x => x.toNat < STACK_MEM_HI.toNat ∨
        inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x)
      (Nat.le_of_lt hK.2) (fun x hx => by
        simp only [not_or] at hx; exact hSAccsOutAll x (Nat.le_of_not_lt hx.1) hx.2.1 hx.2.2) (fun x hx => ?_)
    have hIn88 : inSpan percProg 88 x := inSpan_mono (by omega) (by have : (32 : UInt64).toNat = 32 := rfl; have : (88 : UInt64).toNat = 88 := rfl; omega) hx
    have hNotR : ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun hin =>
      not_inSpan_of_spansDisjoint hLayout.percRecDisj hin hIn88
    have hNotP : ¬ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x := fun hin =>
      not_inSpan_of_spansDisjoint hLayout.percPoolDisj (hInPoolTot x hin) hIn88
    simp only [not_or]; exact ⟨by unfold inSpan at hx; have := hK.1; omega, hNotR, hNotP⟩
  have hMktOwnAccs : accOwner sAccs mkt = accOwner s mkt := by
    have hO : inAccMem (AccountView.ownerPtr mkt) 32 := inAccMem_sub hLayout.mktMem (off := ABI.accOwnerOffset) (w := 32) (by decide)
    have hOP : (AccountView.ownerPtr mkt).toNat = mkt.toNat + 40 := by
      change (mkt + 40).toNat = mkt.toNat + 40
      rw [u64_add_toNat_noWrap (by have := hLayout.mktMem.2; have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
    exact readPubkey_eq_of_mem_eq_outside (W := fun x => ¬ (mkt.toNat ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat))
      (Nat.le_of_lt hO.2) (fun x hx => hSlotMemEq mkt (by simp) x (Classical.not_not.mp hx).1 (Classical.not_not.mp hx).2)
      (fun x hx => Classical.not_not.mpr (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))
  have hMktFieldAccs : ∀ (off w : UInt64), off.toNat + w.toNat ≤ MktOff.size.toNat →
      ∀ x : UInt64, inSpan (AccountView.dataPtr mkt + off) w x → sAccs.mem x = s.mem x := by
    intro off w hw x hx
    have hM := inAccMem_sub hMktDatMem (off := off) (w := w.toNat) hw
    have hInMkt : inSpan (AccountView.dataPtr mkt) MktOff.size x :=
      inSpan_sub_offset (by have := hMktDatMem.2; omega) hw hx
    have hNotR : ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x :=
      not_inSpan_of_spansDisjoint hLayout.recMktDisj hInMkt
    have hNotP : ¬ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x := fun hin =>
      not_inSpan_of_spansDisjoint hLayout.poolMktDisj hInMkt (hInPoolTot x hin)
    exact hSAccsOutAll x (by unfold inSpan at hx; have := hM.1; omega) hNotR hNotP
  have hInsAccs : sAccs.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = ins :=
    readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub hMktDatMem (off := MktOff.insurance) (w := 8) (by decide)).2)
      (hMktFieldAccs MktOff.insurance 8 (by decide))
  have hFrAccs : sAccs.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) = fronted :=
    readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub hMktDatMem (off := MktOff.insFronted) (w := 8) (by decide)).2)
      (hMktFieldAccs MktOff.insFronted 8 (by decide))
  have hStAccs : sAccs.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
    hMktFieldAccs MktOff.status 1 (by decide) (AccountView.dataPtr mkt + MktOff.status)
      (by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)
  have hMktLenS : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat :=
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hMktLenB)
  have hSpAccs' : sAccs.stackSp.toNat = sClk.stackSp.toNat - 56 := hSpAccsNat
  have ⟨hInsNW, hPostIns, hPostFr, hPostSt, hPostPool, hPostRec⟩ :=
    cpiDepositInsurance_ok (by omega) (by omega) hA0 hA1 hA2 hA3 hA4 hA5 hA6 hMktWrtAccs
      (by rw [hMktOwnAccs, hPercKeyAccs]; exact hMkOwn) (by rw [hDlPres mkt (by simp)]; exact hMktLenS)
      hLayoutAccs (by rw [hPercKeyAccs, hCpAccs]; exact (hClkMeta.1.trans hCp1) ▸ hCore) hCpi
  rw [hInsAccs] at hInsNW hPostIns; rw [hFrAccs] at hPostFr; rw [hStAccs] at hPostSt
  rw [hSAccsPoolTot] at hPostPool; rw [hSAccsRecSh] at hPostRec
  have hReadEqLog : ∀ p, s'.readU64 p = sPostCpi.readU64 p := fun p => by
    unfold SvmState.readU64 SvmState.readU32; simp only [hLogMem]
  have hRead8Log : ∀ p, s'.readU8 p = sPostCpi.readU8 p := fun p => congrFun hLogMem p
  have hTotS1 : sCap.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) :=
    readU64_eq_of_mem_eq_outside (Nat.le_of_lt hPoolTotMem.2) hCapFrame
      (fun x hx => by unfold inSpan at hx; have := hPoolTotMem.1; omega)
  have hCapRecMag : s2.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) =
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) := by
    have hM := inAccMem_sub hRecDatMem (off := InsRecOff.magic) (w := 4) (by decide)
    exact (readU32_eq_of_mem_eq_outside (Nat.le_of_lt hM.2) hS2Frame (fun x hx => by unfold inSpan at hx;
                                                                                     have := hM.1; omega)).trans
      (readU32_eq_of_mem_eq_outside (Nat.le_of_lt hM.2) hCapFrame (fun x hx => by unfold inSpan at hx; have := hM.1;
                                                                                  omega))
  have hCapRecSh : s2.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) :=
    (readU64_eq_of_mem_eq_outside (Nat.le_of_lt hRecShMem.2) hS2Frame (fun x hx => by unfold inSpan at hx;
                                                                                      have := hRecShMem.1; omega)).trans
      (readU64_eq_of_mem_eq_outside (Nat.le_of_lt hRecShMem.2) hCapFrame (fun x hx => by unfold inSpan at hx;
                                                                                         have := hRecShMem.1; omega))
  have hI'Eq : (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat = ins.toNat + amount.toNat := by
    rw [hReadEqLog, hPostIns, u64_add_toNat_noWrap hInsNW]
  have hF'Eq : (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat = fronted.toNat := by
    rw [hReadEqLog, hPostFr]
  have hSt'Eq : s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) := by
    rw [hRead8Log, hPostSt]
  have hS'Eq : (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat = newTotSh.toNat := by
    rw [hReadEqLog, hPostPool]
  have hRec'Eq : (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat =
      (if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
       else (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat) + minted.toNat := by
    rw [hReadEqLog, hPostRec, hNewRecNat, hS1RecShCap, hCapRecMag, hCapRecSh]
    split <;> rfl
  refine ⟨minted, newTotSh, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPosB), hI'Eq, hF'Eq, by rw [hSt'Eq], hS'Eq, hRec'Eq, ?_⟩
  rw [hTotS1] at hMintInfo
  rcases hMintInfo with ⟨hS0, hGtD, hMEq, hNTEq, hDead⟩ | ⟨hSPos, hNavPos, hMPos, hMEq, hNTEq⟩
  · left
    refine ⟨by exact hS0, hGtD, hMEq, hS'Eq.trans hNTEq, by omega, by have : DEAD_INS_SHARES.toNat = 1_000 := rfl; omega⟩
  · right
    have hS'Val : (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat =
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat + minted.toNat := hS'Eq.trans hNTEq
    have ⟨hComb, hCash⟩ := deposit_at_combined_nav_preserves_both ins.toNat fronted.toNat
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat amount.toNat hNavPos hSPos
    refine ⟨hSPos, hNavPos, hMPos, hMEq, hS'Val, fun maxFrontBps => ?_, ?_, ?_⟩
    · rw [hI'Eq, hF'Eq, hS'Val, hMEq, hSt'Eq]
      exact InsPoolStep.deposit ins.toNat fronted.toNat _ amount.toNat _ hNavPos
    · rw [hI'Eq, hF'Eq, hS'Val, hMEq]; simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hComb
    · rw [hI'Eq, hS'Val, hMEq]; exact hCash

private theorem peel_cooldown {K : Nat} {s s' : SvmState} {receipt : AccountView} {cd : UInt64}
    {f : SolanaM Unit} (hSpLo : K + 40 < s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      if cd > 0 then
        let curSlot ← InsuranceModule.getClockSlot
        let depSlot ← loadU64 (AccountView.dataPtr receipt) InsRecOff.lastDepositSlot
        let unlockSlot ← checkedAdd64 depSlot cd
        SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive
      f) s = .ok () s') :
    ∃ sm, K < sm.stackSp.toNat ∧ sm.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      sm.cpiHandler = s.cpiHandler ∧
      memEqOutside sm.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧ sm.slot = s.slot ∧
      (inAccMem receipt (88 + InsRecOff.size.toNat) → 0 < cd.toNat →
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat +
          cd.toNat ≤ s.slot.toNat) ∧ f sm = .ok () s' := by
  by_cases hCdPos : cd > 0
  · simp only [hCdPos, ↓reduceIte] at h
    rcases (do_bind_ok_iff InsuranceModule.getClockSlot _ () s s').mp h with ⟨curSlot, sC, hClk, h⟩
    have ⟨hSlotEq, hSlotPres, hSpC, hClkOut, _⟩ :=
      do_getSlot_ok (by omega) hSpHi (ins_getClockSlot_eq curSlot s sC hClk)
    have hClkMeta := getClockSlot_meta hClk
    subst hSlotEq; replace h := SvmPeel.bind_loadU64_ok h
    rcases (do_bind_ok_iff ..).mp h with ⟨unlockSlot, sU, hAdd, h⟩
    rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hUnlNat, hEqU⟩; subst sU
    have ⟨hGeB, h⟩ := SvmPeel.bind_require_ok h
    have hSpCNat : sC.stackSp.toNat = s.stackSp.toNat - 40 := by
      rw [hSpC, u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
    refine ⟨sC, by omega, by omega, hClkMeta.1, hClkOut, hSlotPres, fun hRecM _ => ?_, h⟩
    have hSlotMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) 8 :=
      inAccMem_sub (inAccMem_sub hRecM (off := 88) (w := InsRecOff.size.toNat) (by decide)) (off := InsRecOff.lastDepositSlot) (w := 8) (by decide)
    have hSlotEq : sC.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) = s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) :=
      stack_frame_readU64 hSlotMem hClkOut
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB); rw [hUnlNat, hSlotEq] at hGe; exact hGe
  · simp only [hCdPos, ↓reduceIte] at h
    exact ⟨s, by omega, hSpHi, rfl, memEqOutside_refl s.mem _, rfl,
      fun _ hGt => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hCdPos, h⟩

/-- The queued-withdrawal gate (only when `delay > 0`): pending shares cover the burn and the slot is unlocked. -/
private theorem peel_timer {K : Nat} {s s' : SvmState} {receipt : AccountView} {delay burn : UInt64}
    {f : SolanaM Unit} (hSpLo : K + 40 < s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      if delay > 0 then
        let pendingSh ← loadU64 (AccountView.dataPtr receipt) InsRecOff.pendingWithdrawShares
        let unlockSlot ← loadU64 (AccountView.dataPtr receipt) InsRecOff.withdrawUnlockSlot
        SolanaM.require (pendingSh > 0) IErr.withdrawNotRequested
        SolanaM.require (burn <= pendingSh) IErr.withdrawExceedsRequest
        let curSlot ← InsuranceModule.getClockSlot
        SolanaM.require (curSlot >= unlockSlot) IErr.withdrawTimerActive
      f) s = .ok () s') :
    ∃ sm, K < sm.stackSp.toNat ∧ sm.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      sm.cpiHandler = s.cpiHandler ∧
      memEqOutside sm.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat → 0 < delay.toNat →
        0 < (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat ∧
        burn.toNat ≤ (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat) ∧
      f sm = .ok () s' := by
  by_cases hD : delay > 0
  · simp only [hD, ↓reduceIte] at h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    have ⟨hPendB, h⟩ := SvmPeel.bind_require_ok h
    have ⟨hBurnB, h⟩ := SvmPeel.bind_require_ok h
    rcases (do_bind_ok_iff InsuranceModule.getClockSlot _ () s s').mp h with ⟨curSlot, sC, hClk, h⟩
    have ⟨hSlotEq, _, hSpC, hClkOut, _⟩ := do_getSlot_ok (by omega) hSpHi (ins_getClockSlot_eq curSlot s sC hClk)
    have hClkMeta := getClockSlot_meta hClk
    subst hSlotEq
    have ⟨hGeB, h⟩ := SvmPeel.bind_require_ok h
    have hSpCNat : sC.stackSp.toNat = s.stackSp.toNat - 40 := by
      rw [hSpC, u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB)
    exact ⟨sC, by omega, by omega, hClkMeta.1, hClkOut,
      fun _ _ => ⟨UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hPendB),
        UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBurnB), hGe⟩, h⟩
  · simp only [hD, ↓reduceIte] at h
    exact ⟨s, by omega, hSpHi, rfl, memEqOutside_refl s.mem _,
      fun _ hGt => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hD, h⟩

/-- Consuming the queued request: only the two timer slots of the receipt are written. -/
private theorem peel_timer_commit {s s' : SvmState} {rData : Ptr} {delay burn : UInt64}
    {f : SolanaM Unit}
    (h : (do
      if delay > 0 then
        let newPending := (← loadU64 rData InsRecOff.pendingWithdrawShares) - burn
        storeU64 rData InsRecOff.pendingWithdrawShares newPending
        if newPending == 0 then storeU64 rData InsRecOff.withdrawUnlockSlot 0
      f) s = .ok () s') :
    ∃ sm, sm.stackSp = s.stackSp ∧ sm.cpiHandler = s.cpiHandler ∧
      (inAccMem rData InsRecOff.size.toNat →
        ∀ x : UInt64, ¬ inSpan (rData + InsRecOff.pendingWithdrawShares) 8 x →
          ¬ inSpan (rData + InsRecOff.withdrawUnlockSlot) 8 x → sm.mem x = s.mem x) ∧
      f sm = .ok () s' := by
  by_cases hD : delay > 0
  · simp only [hD, ↓reduceIte] at h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_storeU64_ok h
    by_cases hZ : (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn == 0) = true
    · simp only [hZ, ↓reduceIte] at h
      replace h := SvmPeel.bind_storeU64_ok h
      refine ⟨((s.writeU64 (rData + InsRecOff.pendingWithdrawShares)
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn)).writeU64
        (rData + InsRecOff.withdrawUnlockSlot) 0), rfl, rfl, fun hM x hx1 hx2 => ?_, h⟩
      have hPM := inAccMem_sub hM (off := InsRecOff.pendingWithdrawShares) (w := 8) (by decide)
      have hUM := inAccMem_sub hM (off := InsRecOff.withdrawUnlockSlot) (w := 8) (by decide)
      rw [mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hUM.2) hx2,
        mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hPM.2) hx1]
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨s.writeU64 (rData + InsRecOff.pendingWithdrawShares)
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn), rfl, rfl, fun hM x hx1 _ => ?_, h⟩
      have hPM := inAccMem_sub hM (off := InsRecOff.pendingWithdrawShares) (w := 8) (by decide)
      rw [mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hPM.2) hx1]
  · simp only [hD, ↓reduceIte] at h
    exact ⟨s, rfl, rfl, fun _ _ _ _ => rfl, h⟩

private theorem peel_live_cash {s s1 s' : SvmState} {mkt percProg : AccountView}
    {f : UInt64 → SolanaM Unit} (hS1Out : memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat))
    (h : (do
      let ins ←
        if (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) &&
           (← AccountView.dataLen mkt) >= MktOff.size &&
           (← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET then
          loadU64 (AccountView.dataPtr mkt) MktOff.insurance
        else pure 0
      f ins) s1 = .ok () s') :
    ∃ ins, (inAccMem mkt (88 + MktOff.size.toNat) → inAccMem percProg 88 →
      accOwner s mkt = accKey s percProg →
      MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
      s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
      ins = s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)) ∧
      f ins s1 = .ok () s' := by
  obtain ⟨_, sa, hk, h⟩ := (do_bind_ok_iff (pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) _ () s1 s').mp h
  obtain ⟨rfl, hsa⟩ := (pubkeyEq_ok_iff ..).mp hk
  subst sa
  unfold AccountView.dataLen at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_loadU32_ok h
  by_cases hLive : (decide (readPubkey s1 (AccountView.ownerPtr mkt) = readPubkey s1 (AccountView.keyPtr percProg)) &&
      decide (s1.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) &&
      (s1.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET)) = true
  · simp only [hLive, ↓reduceIte] at h
    refine ⟨s1.readU64 (AccountView.dataPtr mkt + MktOff.insurance), fun hMktM _ _ _ _ => ?_, SvmPeel.bind_loadU64_ok h⟩
    have hIM : inAccMem (AccountView.dataPtr mkt + MktOff.insurance) 8 :=
      inAccMem_sub (inAccMem_sub hMktM (off := 88) (w := MktOff.size.toNat) (by decide)) (off := MktOff.insurance) (w := 8) (by decide)
    exact stack_frame_readU64 hIM hS1Out
  · simp only [hLive, Bool.false_eq_true, ↓reduceIte] at h
    change f 0 s1 = .ok () s' at h
    refine ⟨0, fun hMktM hPercM hOwn hLen hMag => ?_, h⟩
    exfalso; apply hLive
    have hOM : inAccMem (AccountView.ownerPtr mkt) 32 := inAccMem_sub hMktM (off := ABI.accOwnerOffset) (w := 32) (by decide)
    have hKM : inAccMem (AccountView.keyPtr percProg) 32 := inAccMem_sub hPercM (off := ABI.accKeyOffset) (w := 32) (by decide)
    have hDM : inAccMem (mkt + ABI.accDataLenOffset) 8 := inAccMem_sub hMktM (off := ABI.accDataLenOffset) (w := 8) (by decide)
    have hMM : inAccMem (AccountView.dataPtr mkt + MktOff.magic) 4 :=
      inAccMem_sub (inAccMem_sub hMktM (off := 88) (w := MktOff.size.toNat) (by decide)) (off := MktOff.magic) (w := 4) (by decide)
    have h1' : readPubkey s1 (AccountView.ownerPtr mkt) = readPubkey s1 (AccountView.keyPtr percProg) := by
      rw [stack_frame_readPubkey hOM hS1Out,
          stack_frame_readPubkey hKM hS1Out]
      exact hOwn
    have h2' : s1.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size := by
      rw [stack_frame_readU64 hDM hS1Out]
      exact UInt64.le_iff_toNat_le.mpr hLen
    have h3' : s1.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET := by
      rw [stack_frame_readU32 hMM hS1Out]
      exact hMag
    rw [show MktOff.magic = 0 from rfl, u64_add_0] at h3'
    simp [h1', h2', h3']

/-- The withdraw handler enforces the cooldown, burns exact shares, and pays cash only. A positive payout uses the pool PDA. -/
theorem compiled_insWithdraw_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 880 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (accOwner s mkt = accKey s percProg →
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       CoreInsWithdrawCpiContract (accKey s percProg) s.cpiHandler →
       ∃ payout : UInt64,
       let burn := (s.readU64 (ix.ptr + 1)).toNat
       let rSh  := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat
       let cd   := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat
       let I    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S    := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res  := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       let I'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S'   := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       0 < burn ∧ burn ≤ rSh ∧ rSh ≤ S ∧ 0 < S ∧
       (0 < cd → (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat + cd ≤ s.slot.toNat) ∧
       payout.toNat = mulDivNat burn I S ∧ payout.toNat ≤ I ∧
       I' = I - payout.toNat ∧ F' = F ∧ S' = S - burn ∧ res' = res ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = rSh - burn ∧
       (0 < payout.toNat →
         ∃ (sCpi : SvmState) (inv : CpiInvocation),
           isProgInv (accKey s percProg) sCpi.mem inv ∧
           inv.dataLen = 9 ∧ sCpi.mem inv.dataPtr = IxOp.withdrawInsurance ∧
           memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧
           inv.seedsLen = 1 ∧
           decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr)
             (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
             some (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++
               u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)) ++
               (if s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) = 0 then []
                else u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))) ++
               [s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)])) ∧
       (burn < S →
         (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
         I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S)) := by
  unfold InsuranceModule.handleWithdraw at h
  obtain ⟨n, pool, ix, progId, h0, h⟩ := peel_parseIx h
  have ⟨hNIxB, h⟩ := SvmPeel.bind_require_ok h; have ⟨hNB, hIxB⟩ := (Bool.and_eq_true _ _).mp hNIxB
  obtain ⟨receipt, h1, h⟩ := SvmPeel.bind_pureM_ok h; obtain ⟨owner, h2, h⟩ := SvmPeel.bind_pureM_ok h; obtain ⟨dex, h3, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨mkt, h4, h⟩ := SvmPeel.bind_pureM_ok h; obtain ⟨destTok, h5, h⟩ := SvmPeel.bind_pureM_ok h; obtain ⟨mint, h6, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨vaultPda, h7, h⟩ := SvmPeel.bind_pureM_ok h; obtain ⟨tokProg, h8, h⟩ := SvmPeel.bind_pureM_ok h; obtain ⟨percProg, h9, h⟩ := SvmPeel.bind_pureM_ok h
  replace h := peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨hOwnSig, h⟩ := peel_signer h
  have ⟨hPoolOwn, _, hPoolMag, h⟩ := peel_checkInsPool h
  have ⟨hPP, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; have ⟨hMk, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h
  have ⟨hRecOwn, h⟩ := peel_keyEq h; unfold AccountView.dataLen at h; have ⟨_, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_rawLoadU64_ok h)
  have ⟨hRecMagB, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU32_ok h); have ⟨hRecPool, h⟩ := peel_keyEq h; have ⟨hRecUser, h⟩ := peel_keyEq h
  have ⟨hBurnPosB, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU64_ok h); replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_loadU64_ok h
  have ⟨hCurLeTotB, h⟩ := SvmPeel.bind_require_ok h; have ⟨hBurnLeCurB, h⟩ := SvmPeel.bind_require_ok h; have ⟨_, h⟩ := SvmPeel.bind_require_ok h; replace h := SvmPeel.bind_loadU64_ok h
  let burnShares := s.readU64 (ix.ptr + 1)
  let curSh := s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)
  let totSh := s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
  let cd := s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)
  obtain ⟨s1c, hSp1cLo, hSp1cHi, hCp1c, hS1cOut, hSl1c, hCdOk, h⟩ :=
    peel_cooldown (K := 840) (receipt := receipt) (cd := cd) (by omega) hSpHi h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨s1, hSp1Lo, hSp1Hi, hCp1t, hS1tOut, hTimerOk, h⟩ :=
    peel_timer (K := 800) (receipt := receipt) (burn := burnShares) (by omega) hSp1cHi h
  have hCp1 : s1.cpiHandler = s.cpiHandler := hCp1t.trans hCp1c
  have hS1Out : memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
    memEqOutside_trans hS1tOut hS1cOut
  obtain ⟨ins, hInsLive, h⟩ := peel_live_cash (mkt := mkt) (percProg := percProg) hS1Out h
  rcases (do_bind_ok_iff ..).mp h with ⟨payout, s2, hMD, h⟩
  have hSpRoom1 : MathSpecs.StackRoom s1 8 := ⟨by omega, hSp1Hi⟩
  have ⟨hTotPos, hPayEq, _, _, hStep2, hS2Out, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ payout s1 s2 hSpRoom1 hMD
  have hMeta2 := MathSpecs.mulDiv64_preservesMeta burnShares ins totSh s1 payout s2 hMD
  svm_peel_all h
  obtain ⟨sPre, hSpPreEq, hCpPreEq, hPreFrame, h⟩ :=
    peel_timer_commit (rData := AccountView.dataPtr receipt) (burn := burnShares) h
  have hBurnPos := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hBurnPosB)
  have hCurLeTot := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hCurLeTotB)
  have hBurnLeCur := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBurnLeCurB)
  refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, h0,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNB), UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIxB),
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hOwnSig, hPoolOwn, hPoolMag, hPP, hMk, hRecOwn, beq_iff_eq.mp hRecMagB,
    hRecPool, hRecUser, fun hMktOwn hMktLen hMktMag hLayout hCore => ?_⟩
  have hInsEq : ins = s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) :=
    hInsLive hLayout.mktMem hLayout.percMem hMktOwn hMktLen hMktMag
  subst hInsEq
  have hPayNat : payout.toNat = mulDivNat burnShares.toNat (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat totSh.toNat := by
    rw [hPayEq, MathSpecs.floorMulDiv]; rfl
  have hPayLe : payout.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat := by
    rw [hPayEq, MathSpecs.floorMulDiv]; exact SharePool.redemptionOf_le_nav _ _ _ hTotPos (Nat.le_trans hBurnLeCur hCurLeTot)
  have hRecDatMem : inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat :=
    inAccMem_sub hLayout.recMem (off := 88) (w := InsRecOff.size.toNat) (by decide)
  have hPoolDatMem : inAccMem (AccountView.dataPtr pool) InsPoolOff.size.toNat :=
    inAccMem_sub hLayout.poolMem (off := 88) (w := InsPoolOff.size.toNat) (by decide)
  have hPoolTotMem : inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 :=
    inAccMem_sub hPoolDatMem (off := InsPoolOff.totalShares) (w := 8) (by decide)
  have hRecShMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.shares) 8 :=
    inAccMem_sub hRecDatMem (off := InsRecOff.shares) (w := 8) (by decide)
  have hMktDatMem : inAccMem (AccountView.dataPtr mkt) MktOff.size.toNat :=
    inAccMem_sub hLayout.mktMem (off := 88) (w := MktOff.size.toNat) (by decide)
  have hInRecShSub : ∀ x, inSpan (AccountView.dataPtr receipt + InsRecOff.shares) 8 x →
      inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hRecDatMem.2; have : InsRecOff.shares.toNat = 8 := rfl;
                          have : InsRecOff.size.toNat = 104 := rfl; omega) (by decide) hin
  have hInRecPend : ∀ x, inSpan (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) 8 x →
      inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hRecDatMem.2; have : InsRecOff.pendingWithdrawShares.toNat = 88 := rfl;
                          have : InsRecOff.size.toNat = 104 := rfl; omega) (by decide) hin
  have hInRecUnl : ∀ x, inSpan (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) 8 x →
      inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hRecDatMem.2; have : InsRecOff.withdrawUnlockSlot.toNat = 96 := rfl;
                          have : InsRecOff.size.toNat = 104 := rfl; omega) (by decide) hin
  -- Every receipt-side write lies in the receipt span, so frames are stated for the whole span.
  have hInRecSh : ∀ x, inSpan (AccountView.dataPtr receipt) InsRecOff.size x →
      inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun _ hin => hin
  have hInPoolTot : ∀ x, inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x →
      inSpan (AccountView.dataPtr pool) InsPoolOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hPoolDatMem.2; have : InsPoolOff.totalShares.toNat = 16 := rfl;
                          have : InsPoolOff.size.toNat = 160 := rfl; omega) (by decide) hin
  let sPre0 := (s2.writeU64 (AccountView.dataPtr receipt + InsRecOff.shares) (curSh - burnShares)).writeU64
    (AccountView.dataPtr pool + InsPoolOff.totalShares) (totSh - burnShares)
  have hPreFrame' : ∀ x : UInt64, ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x →
      sPre.mem x = sPre0.mem x :=
    fun x hx => hPreFrame hRecDatMem x (fun hin => hx (hInRecPend x hin)) (fun hin => hx (hInRecUnl x hin))
  have hSpPre : sPre.stackSp = s2.stackSp := hSpPreEq
  have hCpPre : sPre.cpiHandler = s2.cpiHandler := hCpPreEq
  have hSPreOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x →
      ¬ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x → sPre.mem x = s.mem x :=
    fun x hx hNotR hNotP => by
    rw [hPreFrame' x hNotR]
    dsimp only [sPre0]
    rw [mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hPoolTotMem.2) hNotP,
        mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hRecShMem.2) (fun hin => hNotR (hInRecShSub x hin)),
        hS2Out x (by omega), hS1Out x (by omega)]
  have hRecOff : ∀ k : UInt64, k.toNat + 8 ≤ 104 →
      (AccountView.dataPtr receipt + k).toNat = (AccountView.dataPtr receipt).toNat + k.toNat := fun k hk =>
    u64_add_toNat_noWrap (by have := hRecDatMem.2; have : InsRecOff.size.toNat = 104 := rfl; omega)
  have hSPrePool : sPre.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = totSh - burnShares := by
    rw [readU64_eq_of_memEqRange (s2 := sPre0) (Nat.le_of_lt hPoolTotMem.2)
      (fun x hx => hPreFrame' x
        (fun hin => not_inSpan_of_spansDisjoint hLayout.poolRecDisj (hInPoolTot x hx) hin))]
    exact SvmState.readU64_writeU64_same _ _ _
  have hSPreRec : sPre.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = curSh - burnShares := by
    have hRec0 : sPre0.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = curSh - burnShares := by
      dsimp only [sPre0]
      rw [readU64_eq_of_memEqRange
          (s2 := s2.writeU64 (AccountView.dataPtr receipt + InsRecOff.shares) (curSh - burnShares))
          (Nat.le_of_lt hRecShMem.2) (fun x hx => mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hPoolTotMem.2)
            (fun hin => not_inSpan_of_spansDisjoint hLayout.poolRecDisj (hInPoolTot x hin) (hInRecShSub x hx))),
          SvmState.readU64_writeU64_same]
    rw [readU64_eq_of_memEqRange (s2 := sPre0) (Nat.le_of_lt hRecShMem.2) (fun x hx => hPreFrame hRecDatMem x
      (fun hin => by
        unfold inSpan at hx hin
        rw [hRecOff _ (by decide)] at hx hin
        have : InsRecOff.shares.toNat = 8 := rfl; have : InsRecOff.pendingWithdrawShares.toNat = 88 := rfl
        have : (8 : UInt64).toNat = 8 := rfl; omega)
      (fun hin => by
        unfold inSpan at hx hin
        rw [hRecOff _ (by decide)] at hx hin
        have : InsRecOff.shares.toNat = 8 := rfl; have : InsRecOff.withdrawUnlockSlot.toNat = 96 := rfl
        have : (8 : UInt64).toNat = 8 := rfl; omega))]
    exact hRec0
  have hPostBranch :
      (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat =
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat - payout.toNat ∧
      (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat =
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat ∧
      (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat = totSh.toNat - burnShares.toNat ∧
      s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) ∧
      (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = curSh.toNat - burnShares.toNat ∧
      (0 < payout.toNat →
        ∃ (sCpi : SvmState) (inv : CpiInvocation),
          isProgInv (accKey s percProg) sCpi.mem inv ∧
          inv.dataLen = 9 ∧ sCpi.mem inv.dataPtr = IxOp.withdrawInsurance ∧
          memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧
          inv.seedsLen = 1 ∧
          decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr)
            (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
            some (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++
              u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)) ++
              (if s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) = 0 then []
               else u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))) ++
              [s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)])) := by
    by_cases hPayPos : payout > 0
    · simp only [hPayPos, ↓reduceIte] at h
      have ⟨_, h⟩ := peel_writable h; have ⟨hMktWrtPre, h⟩ := peel_writable h
      have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h
      rcases (do_bind_pure_ok_iff (PureM.checkTokenProg tokProg) _ _ sPre s').mp h with ⟨⟨⟩, _, h⟩
      have hSpPreLo : 56 < sPre.stackSp.toNat := by rw [hSpPre]; have := hStep2.1; omega
      have hSpPreHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSpPre]; have := hStep2.2; omega
      obtain ⟨accs7, sAccs, _, _, hSpAccsNat, hCpAccs, _, hAccsOut, hA0, hA1, hA2, hA3, hA4, hA5, hA6, h⟩ :=
        peel_accs7_alloc hSpPreLo hSpPreHi h
      replace h := SvmPeel.bind_loadU8_ok h
      rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sPostCpi, hCpi, hLog⟩
      have hLogMem := log64_mem_eq hLog
      have hSAccsOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
          ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x →
          ¬ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x → sAccs.mem x = s.mem x :=
        fun x hx hNR hNP => (hAccsOut x hx).trans (hSPreOut x hx hNR hNP)
      have hBumpMem : inAccMem (AccountView.dataPtr pool + InsPoolOff.bump) 1 :=
        inAccMem_sub hPoolDatMem (off := InsPoolOff.bump) (w := 1) (by decide)
      have hBumpEq : sAccs.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) = s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) := by
        have hBP : (AccountView.dataPtr pool + InsPoolOff.bump).toNat = (AccountView.dataPtr pool).toNat + 4 := by
          rw [u64_add_toNat_noWrap (by have := hPoolDatMem.2; have : InsPoolOff.bump.toNat = 4 := rfl;
                                       have : InsPoolOff.size.toNat = 160 := rfl; omega)]; rfl
        have hTP : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat = (AccountView.dataPtr pool).toNat + 16 := by
          rw [u64_add_toNat_noWrap (by have := hPoolDatMem.2; have : InsPoolOff.totalShares.toNat = 16 := rfl;
                                       have : InsPoolOff.size.toNat = 160 := rfl; omega)]; rfl
        have hInP : inSpan (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr pool + InsPoolOff.bump) := by
          unfold inSpan; have : InsPoolOff.size.toNat = 160 := rfl; omega
        exact hSAccsOut _ hBumpMem.1
          (fun hin => not_inSpan_of_spansDisjoint hLayout.poolRecDisj hInP (hInRecSh _ hin))
          (fun hin => by unfold inSpan at hin; omega)
      have hCdMem : inAccMem (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) 8 :=
        inAccMem_sub hPoolDatMem (off := InsPoolOff.cooldownSlots) (w := 8) (by decide)
      have hCdEq : sAccs.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) =
          s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) := by
        have hCP : (AccountView.dataPtr pool + InsPoolOff.cooldownSlots).toNat = (AccountView.dataPtr pool).toNat + 8 := by
          rw [u64_add_toNat_noWrap (by have := hPoolDatMem.2; have : InsPoolOff.cooldownSlots.toNat = 8 := rfl;
                                       have : InsPoolOff.size.toNat = 160 := rfl; omega)]; rfl
        have hTP : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat = (AccountView.dataPtr pool).toNat + 16 := by
          rw [u64_add_toNat_noWrap (by have := hPoolDatMem.2; have : InsPoolOff.totalShares.toNat = 16 := rfl;
                                       have : InsPoolOff.size.toNat = 160 := rfl; omega)]; rfl
        exact readU64_eq_of_memEqRange (Nat.le_of_lt hCdMem.2) fun x hx => by
          have hInP : inSpan (AccountView.dataPtr pool) InsPoolOff.size x :=
            inSpan_sub_offset (by have := hPoolDatMem.2; have : InsPoolOff.cooldownSlots.toNat = 8 := rfl;
                                  have : InsPoolOff.size.toNat = 160 := rfl; omega) (by decide) hx
          unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
          exact hSAccsOut x (by have := hCdMem.1; omega)
            (fun hin => not_inSpan_of_spansDisjoint hLayout.poolRecDisj hInP (hInRecSh x hin))
            (fun hin => by unfold inSpan at hin; omega)
      have hDelMem : inAccMem (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) 8 :=
        inAccMem_sub hPoolDatMem (off := InsPoolOff.withdrawDelaySlots) (w := 8) (by decide)
      have hDelEq : sAccs.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) =
          s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) := by
        have hDP : (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots).toNat =
            (AccountView.dataPtr pool).toNat + 152 := by
          rw [u64_add_toNat_noWrap (by
            have := hPoolDatMem.2; have : InsPoolOff.withdrawDelaySlots.toNat = 152 := rfl
            have : InsPoolOff.size.toNat = 160 := rfl; omega)]; rfl
        have hTP : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat =
            (AccountView.dataPtr pool).toNat + 16 := by
          rw [u64_add_toNat_noWrap (by
            have := hPoolDatMem.2; have : InsPoolOff.totalShares.toNat = 16 := rfl
            have : InsPoolOff.size.toNat = 160 := rfl; omega)]; rfl
        exact readU64_eq_of_memEqRange (Nat.le_of_lt hDelMem.2) fun x hx => by
          have hInP : inSpan (AccountView.dataPtr pool) InsPoolOff.size x :=
            inSpan_sub_offset (by
              have := hPoolDatMem.2; have : InsPoolOff.withdrawDelaySlots.toNat = 152 := rfl
              have : InsPoolOff.size.toNat = 160 := rfl; omega) (by decide) hx
          unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
          exact hSAccsOut x (by have := hDelMem.1; omega)
            (fun hin => not_inSpan_of_spansDisjoint hLayout.poolRecDisj hInP (hInRecSh x hin))
            (fun hin => by unfold inSpan at hin; omega)
      have hSlotMem6 : ∀ a ∈ [dex, mkt, destTok, mint, vaultPda, tokProg],
          ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat →
          sAccs.mem x = s.mem x := fun a ha x hxLo hxHi => by
        have ⟨hA1, _, _, hDisjP⟩ := hLayout.cpiDisjPool a ha
        have ⟨_, _, _, hDisjR⟩ := hLayout.cpiDisjRec a (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        exact hSAccsOut x (by omega)
          (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hDlPres6 : ∀ a ∈ [dex, mkt, destTok, mint, vaultPda, tokProg],
          sAccs.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun a ha => by
        have hAM := inAccMem_of_slotDisj (hLayout.cpiDisjPool a ha)
        have hDlM := inAccMem_sub hAM (off := ABI.accDataLenOffset) (w := 8) (by decide)
        have hDlNat : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := by
          rw [u64_add_toNat_noWrap (by have := hAM.2; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
        exact readU64_eq_of_memEqRange (Nat.le_of_lt hDlM.2) (fun x hx => by
          unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact hSlotMem6 a ha x (by omega) (by omega))
      have hPoolHdrOut : ∀ x : UInt64, pool.toNat ≤ x.toNat → x.toNat < pool.toNat + 88 → sAccs.mem x = s.mem x := fun x hxLo hxHi => by
        have hDP : (AccountView.dataPtr pool).toNat = pool.toNat + 88 := by
          change (pool + 88).toNat = pool.toNat + 88
          rw [u64_add_toNat_noWrap (by have := hLayout.poolMem.2; have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
        have hTP : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat = pool.toNat + 104 := by
          rw [u64_add_toNat_noWrap (by have := hPoolDatMem.2; have : InsPoolOff.totalShares.toNat = 16 := rfl;
                                       have : InsPoolOff.size.toNat = 160 := rfl; omega), hDP]; rfl
        have ⟨_, _, _, hDisjR⟩ := hLayout.cpiDisjRec pool (by simp)
        exact hSAccsOut x (by have := hLayout.poolMem.1; omega)
          (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (fun hin => by unfold inSpan at hin; omega)
      have hPoolDlPres : sAccs.readU64 (pool + ABI.accDataLenOffset) = s.readU64 (pool + ABI.accDataLenOffset) := by
        have hDlM := inAccMem_sub hLayout.poolMem (off := ABI.accDataLenOffset) (w := 8) (by decide)
        have hDlNat : (pool + ABI.accDataLenOffset).toNat = pool.toNat + 80 := by
          rw [u64_add_toNat_noWrap (by have := hLayout.poolMem.2; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
        exact readU64_eq_of_memEqRange (Nat.le_of_lt hDlM.2) (fun x hx => by
          unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact hPoolHdrOut x (by omega) (by omega))
      have hPoolOwnAccs : accOwner sAccs pool = accOwner s pool := by
        have hO : inAccMem (AccountView.ownerPtr pool) 32 := inAccMem_sub hLayout.poolMem (off := ABI.accOwnerOffset) (w := 32) (by decide)
        have hOP : (AccountView.ownerPtr pool).toNat = pool.toNat + 40 := by
          change (pool + 40).toNat = pool.toNat + 40
          rw [u64_add_toNat_noWrap (by have := hLayout.poolMem.2; have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
        exact readPubkey_eq_of_mem_eq_outside (W := fun x => ¬ (pool.toNat ≤ x.toNat ∧ x.toNat < pool.toNat + 88))
          (Nat.le_of_lt hO.2) (fun x hx => hPoolHdrOut x (Classical.not_not.mp hx).1 (Classical.not_not.mp hx).2)
          (fun x hx => Classical.not_not.mpr (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))
      have hPercKeyAccs : accKey sAccs percProg = accKey s percProg := by
        have hK : inAccMem (AccountView.keyPtr percProg) 32 := inAccMem_sub hLayout.percMem (off := ABI.accKeyOffset) (w := 32) (by decide)
        have hKP : (AccountView.keyPtr percProg).toNat = percProg.toNat + 8 := by
          change (percProg + 8).toNat = percProg.toNat + 8
          rw [u64_add_toNat_noWrap (by have := hLayout.percMem.2; have : (8 : UInt64).toNat = 8 := rfl; omega)]; rfl
        refine readPubkey_eq_of_mem_eq_outside (W := fun x => x.toNat < STACK_MEM_HI.toNat ∨
            inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
            inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x)
          (Nat.le_of_lt hK.2) (fun x hx => by
            simp only [not_or] at hx; exact hSAccsOut x (Nat.le_of_not_lt hx.1) hx.2.1 hx.2.2) (fun x hx => ?_)
        have hIn88 : inSpan percProg 88 x := inSpan_mono (by omega) (by have : (32 : UInt64).toNat = 32 := rfl; have : (88 : UInt64).toNat = 88 := rfl; omega) hx
        simp only [not_or]
        exact ⟨by unfold inSpan at hx; have := hK.1; omega,
          fun hin => not_inSpan_of_spansDisjoint hLayout.percRecDisj (hInRecSh x hin) hIn88,
          fun hin => not_inSpan_of_spansDisjoint hLayout.percPoolDisj (hInPoolTot x hin) hIn88⟩
      have hMktOwnAccs : accOwner sAccs mkt = accOwner s mkt := by
        have hO : inAccMem (AccountView.ownerPtr mkt) 32 := inAccMem_sub hLayout.mktMem (off := ABI.accOwnerOffset) (w := 32) (by decide)
        have hOP : (AccountView.ownerPtr mkt).toNat = mkt.toNat + 40 := by
          change (mkt + 40).toNat = mkt.toNat + 40
          rw [u64_add_toNat_noWrap (by have := hLayout.mktMem.2; have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
        exact readPubkey_eq_of_mem_eq_outside (W := fun x => ¬ (mkt.toNat ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat))
          (Nat.le_of_lt hO.2) (fun x hx => hSlotMem6 mkt (by simp) x (Classical.not_not.mp hx).1 (Classical.not_not.mp hx).2)
          (fun x hx => Classical.not_not.mpr (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))
      have hMktKeyAccs : accKey sAccs mkt = accKey s mkt := by
        have hK : inAccMem (AccountView.keyPtr mkt) 32 := inAccMem_sub hLayout.mktMem (off := ABI.accKeyOffset) (w := 32) (by decide)
        have hKP : (AccountView.keyPtr mkt).toNat = mkt.toNat + 8 := by
          change (mkt + 8).toNat = mkt.toNat + 8
          rw [u64_add_toNat_noWrap (by have := hLayout.mktMem.2; have : (8 : UInt64).toNat = 8 := rfl; omega)]; rfl
        exact readPubkey_eq_of_mem_eq_outside (W := fun x => ¬ (mkt.toNat ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat))
          (Nat.le_of_lt hK.2) (fun x hx => hSlotMem6 mkt (by simp) x (Classical.not_not.mp hx).1 (Classical.not_not.mp hx).2)
          (fun x hx => Classical.not_not.mpr (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))
      have hMktWrtAccs : sAccs.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 := by
        have hW : sAccs.mem (mkt + ABI.accIsWritableOffset) = sPre.mem (mkt + ABI.accIsWritableOffset) :=
          hAccsOut _ (inAccMem_sub hLayout.mktMem (off := ABI.accIsWritableOffset) (w := 1) (by decide)).1
        change sAccs.mem _ ≠ 0; rw [hW]; exact hMktWrtPre
      have hLayoutAccs : InsWithdrawLayoutOk sAccs pool receipt owner dex mkt destTok mint vaultPda tokProg percProg :=
        { poolMem := hLayout.poolMem, recMem := hLayout.recMem, mktMem := hLayout.mktMem, percMem := hLayout.percMem
          mktDlNW := by rw [hDlPres6 mkt (by simp)]; exact hLayout.mktDlNW
          poolRecDisj := hLayout.poolRecDisj, recMktDisj := hLayout.recMktDisj, poolMktDisj := hLayout.poolMktDisj
          percPoolDisj := hLayout.percPoolDisj, percRecDisj := hLayout.percRecDisj
          poolNotCoreOwned := by rw [hPoolOwnAccs, hPercKeyAccs]; exact hLayout.poolNotCoreOwned
          cpiDisjPool := fun a ha => by
            have hD := hLayout.cpiDisjPool a ha; unfold accSlotDisjointFrom at hD ⊢; rw [hDlPres6 a ha]; exact hD
          cpiDisjRec := fun a ha => by
            have hD := hLayout.cpiDisjRec a ha; unfold accSlotDisjointFrom at hD ⊢
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hDlPres6 a (by simp)]; exact hD
            · rw [hDlPres6 a (by simp)]; exact hD
            · rw [hPoolDlPres]; exact hD
            · rw [hDlPres6 a (by simp)]; exact hD
            · rw [hDlPres6 a (by simp)]; exact hD
            · rw [hDlPres6 a (by simp)]; exact hD
            · rw [hDlPres6 a (by simp)]; exact hD }
      have hMktFieldAccs : ∀ (off w : UInt64), off.toNat + w.toNat ≤ MktOff.size.toNat →
          ∀ x : UInt64, inSpan (AccountView.dataPtr mkt + off) w x → sAccs.mem x = s.mem x := by
        intro off w hw x hx
        have hM := inAccMem_sub hMktDatMem (off := off) (w := w.toNat) hw
        have hInMkt : inSpan (AccountView.dataPtr mkt) MktOff.size x := inSpan_sub_offset (by have := hMktDatMem.2; omega) hw hx
        exact hSAccsOut x (by unfold inSpan at hx; have := hM.1; omega)
          (fun hin => not_inSpan_of_spansDisjoint hLayout.recMktDisj hInMkt (hInRecSh x hin))
          (fun hin => not_inSpan_of_spansDisjoint hLayout.poolMktDisj hInMkt (hInPoolTot x hin))
      have hInsAccs : sAccs.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) :=
        readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub hMktDatMem (off := MktOff.insurance) (w := 8) (by decide)).2)
          (hMktFieldAccs MktOff.insurance 8 (by decide))
      have hFrAccs : sAccs.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) = s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) :=
        readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub hMktDatMem (off := MktOff.insFronted) (w := 8) (by decide)).2)
          (hMktFieldAccs MktOff.insFronted 8 (by decide))
      have hStAccs : sAccs.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
        hMktFieldAccs MktOff.status 1 (by decide) (AccountView.dataPtr mkt + MktOff.status)
          (by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)
      have hPoolTotAccs : sAccs.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = totSh - burnShares :=
        (readU64_eq_of_memEqRange (Nat.le_of_lt hPoolTotMem.2) (fun x hx => hAccsOut x (by unfold inSpan at hx; have := hPoolTotMem.1; omega))).trans hSPrePool
      have hRecShAccs : sAccs.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = curSh - burnShares :=
        (readU64_eq_of_memEqRange (Nat.le_of_lt hRecShMem.2) (fun x hx => hAccsOut x (by unfold inSpan at hx; have := hRecShMem.1; omega))).trans hSPreRec
      have hSpAccs' : sAccs.stackSp.toNat = s2.stackSp.toNat - 56 := by rw [hSpAccsNat, hSpPre]
      have hCpAccs' : sAccs.cpiHandler = s.cpiHandler := by
        rw [hCpAccs, hCpPre]; exact hMeta2.2.2.2.2.2.2.2.trans hCp1
      have ⟨_, hPostIns, hPostFr, hPostSt, hPostPool, hPostRec, hCpiWit⟩ :=
        cpiWithdrawInsurance_ok (by have := hStep2.1; omega) (by have := hStep2.2; omega)
          hA0 hA1 hA2 hA3 hA4 hA5 hA6 hMktWrtAccs (by rw [hMktOwnAccs, hPercKeyAccs]; exact hMktOwn)
          (by rw [hDlPres6 mkt (by simp)]; exact hMktLen) hCdMem hDelMem hLayoutAccs
          (by rw [hPercKeyAccs, hCpAccs']; exact hCore) hCpi
      rw [hInsAccs] at hPostIns; rw [hFrAccs] at hPostFr; rw [hStAccs] at hPostSt
      rw [hPoolTotAccs] at hPostPool; rw [hRecShAccs] at hPostRec
      have hReadEqLog : ∀ p, s'.readU64 p = sPostCpi.readU64 p := fun p => by
        unfold SvmState.readU64 SvmState.readU32; simp only [hLogMem]
      have hRead8Log : ∀ p, s'.readU8 p = sPostCpi.readU8 p := fun p => congrFun hLogMem p
      refine ⟨by rw [hReadEqLog, hPostIns, u64_sub_toNat_noWrap hPayLe],
        by rw [hReadEqLog, hPostFr],
        by rw [hReadEqLog, hPostPool, u64_sub_toNat_noWrap (Nat.le_trans hBurnLeCur hCurLeTot)],
        by rw [hRead8Log, hPostSt],
        by rw [hReadEqLog, hPostRec, u64_sub_toNat_noWrap hBurnLeCur],
        fun _ => ?_⟩
      rcases hCpiWit with ⟨sCpi, inv, hP, hDL, hOp, hAmt, hSL, hSG⟩
      rw [hPercKeyAccs] at hP; rw [hMktKeyAccs, hCdEq, hDelEq, hBumpEq] at hSG
      exact ⟨sCpi, inv, hP, hDL, hOp, hAmt, hSL, hSG⟩
    · simp only [hPayPos, ↓reduceIte] at h
      have hPay0 : payout.toNat = 0 := by
        have hLe0 : ¬ (0 < payout.toNat) := fun hgt => hPayPos ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hgt)
        omega
      have hLogMem : s'.mem = sPre.mem := log64_mem_eq h
      have hReadEqLog : ∀ p, s'.readU64 p = sPre.readU64 p := fun p => by
        unfold SvmState.readU64 SvmState.readU32; simp only [hLogMem]
      have hRead8Log : ∀ p, s'.readU8 p = sPre.readU8 p := fun p => congrFun hLogMem p
      have hMktFieldPre : ∀ (off w : UInt64), off.toNat + w.toNat ≤ MktOff.size.toNat →
          ∀ x : UInt64, inSpan (AccountView.dataPtr mkt + off) w x → sPre.mem x = s.mem x := by
        intro off w hw x hx
        have hM := inAccMem_sub hMktDatMem (off := off) (w := w.toNat) hw
        have hInMkt : inSpan (AccountView.dataPtr mkt) MktOff.size x := inSpan_sub_offset (by have := hMktDatMem.2; omega) hw hx
        exact hSPreOut x (by unfold inSpan at hx; have := hM.1; omega)
          (fun hin => not_inSpan_of_spansDisjoint hLayout.recMktDisj hInMkt (hInRecSh x hin))
          (fun hin => not_inSpan_of_spansDisjoint hLayout.poolMktDisj hInMkt (hInPoolTot x hin))
      have hInsPre : sPre.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) :=
        readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub hMktDatMem (off := MktOff.insurance) (w := 8) (by decide)).2)
          (hMktFieldPre MktOff.insurance 8 (by decide))
      have hFrPre : sPre.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) = s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) :=
        readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub hMktDatMem (off := MktOff.insFronted) (w := 8) (by decide)).2)
          (hMktFieldPre MktOff.insFronted 8 (by decide))
      have hStPre : sPre.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
        hMktFieldPre MktOff.status 1 (by decide) (AccountView.dataPtr mkt + MktOff.status)
          (by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)
      refine ⟨by rw [hReadEqLog, hInsPre, hPay0]; omega,
        by rw [hReadEqLog, hFrPre],
        by rw [hReadEqLog, hSPrePool, u64_sub_toNat_noWrap (Nat.le_trans hBurnLeCur hCurLeTot)],
        by rw [hRead8Log, hStPre],
        by rw [hReadEqLog, hSPreRec, u64_sub_toNat_noWrap hBurnLeCur],
        fun hPos => by omega⟩
  obtain ⟨hI'Eq, hF'Eq, hS'Eq, hSt'Eq, hRec'Eq, hCpiWit⟩ := hPostBranch
  refine ⟨payout, hBurnPos, hBurnLeCur, hCurLeTot, hTotPos, hCdOk hLayout.recMem, hPayNat, hPayLe,
    hI'Eq, hF'Eq, hS'Eq, by rw [hSt'Eq], hRec'Eq, hCpiWit, fun hBurnLt => ?_⟩
  have ⟨_, hCash, hComb, _⟩ := withdraw_cash_only_preserves_both
    (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
    (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
    totSh.toNat burnShares.toNat hTotPos (Nat.le_of_lt hBurnLt)
  refine ⟨fun maxFrontBps => ?_, ?_, ?_⟩
  · rw [hI'Eq, hF'Eq, hS'Eq, hSt'Eq, hPayNat]; unfold mulDivNat
    exact InsPoolStep.withdraw _ _ _ _ _ hBurnLt
  · rw [hI'Eq, hS'Eq, hPayNat]; unfold mulDivNat; exact hCash
  · rw [hI'Eq, hF'Eq, hS'Eq, hPayNat]; unfold mulDivNat; exact hComb

/-- With `withdrawDelaySlots > 0`, every successful compiled withdrawal burns at most a matured queued
request: `0 < burn ≤ pendingWithdrawShares` and `withdrawUnlockSlot ≤ current slot`. -/
theorem compiled_withdraw_timer_gate {input : Ptr} {s s' : SvmState}
    (hSpLo : 880 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem receipt (88 + InsRecOff.size.toNat) →
        0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
        0 < (s.readU64 (ix.ptr + 1)).toNat ∧
        (s.readU64 (ix.ptr + 1)).toNat ≤
          (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat) := by
  unfold InsuranceModule.handleWithdraw at h
  obtain ⟨n, pool, ix, progId, h0, h⟩ := peel_parseIx h
  have ⟨hNIxB, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨receipt, h1, h⟩ := SvmPeel.bind_pureM_ok h; obtain ⟨owner, h2, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨dex, h3, h⟩ := SvmPeel.bind_pureM_ok h; obtain ⟨mkt, h4, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨destTok, h5, h⟩ := SvmPeel.bind_pureM_ok h; obtain ⟨mint, h6, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨vaultPda, h7, h⟩ := SvmPeel.bind_pureM_ok h; obtain ⟨tokProg, h8, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨percProg, h9, h⟩ := SvmPeel.bind_pureM_ok h
  replace h := peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨hOwnSig, h⟩ := peel_signer h
  have ⟨_, _, _, h⟩ := peel_checkInsPool h
  have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h
  have ⟨_, h⟩ := peel_keyEq h
  have ⟨_, h⟩ := peel_keyEq h; unfold AccountView.dataLen at h
  have ⟨_, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_rawLoadU64_ok h)
  have ⟨_, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU32_ok h)
  have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h
  have ⟨hBurnPosB, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU64_ok h)
  replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_loadU64_ok h
  have ⟨_, h⟩ := SvmPeel.bind_require_ok h; have ⟨_, h⟩ := SvmPeel.bind_require_ok h
  have ⟨_, h⟩ := SvmPeel.bind_require_ok h; replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨s1c, _, hSp1cHi, _, hS1cOut, hSl1c, _, h⟩ :=
    peel_cooldown (K := 840) (receipt := receipt) (by omega) hSpHi h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨s1, _, _, _, hS1tOut, hTimerOk, _⟩ :=
    peel_timer (K := 800) (receipt := receipt) (burn := s.readU64 (ix.ptr + 1)) (by omega) hSp1cHi h
  refine ⟨n, pool, receipt, owner, ix, progId, h0, h1, h2, hOwnSig, fun hPoolM hRecM hDelPos => ?_⟩
  have hRecD : inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat :=
    inAccMem_sub hRecM (off := 88) (w := InsRecOff.size.toNat) (by decide)
  have hPoolD : inAccMem (AccountView.dataPtr pool) InsPoolOff.size.toNat :=
    inAccMem_sub hPoolM (off := 88) (w := InsPoolOff.size.toNat) (by decide)
  have hDelM : inAccMem (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) 8 :=
    inAccMem_sub hPoolD (off := InsPoolOff.withdrawDelaySlots) (w := 8) (by decide)
  have hDelEq : s1c.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) := stack_frame_readU64 hDelM hS1cOut
  have hRecC : s1c.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) :=
    stack_frame_readU64 (inAccMem_sub hRecD (off := InsRecOff.pendingWithdrawShares) (w := 8) (by decide)) hS1cOut
  have hUnlC : s1c.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) :=
    stack_frame_readU64 (inAccMem_sub hRecD (off := InsRecOff.withdrawUnlockSlot) (w := 8) (by decide)) hS1cOut
  rw [← hDelEq] at hDelPos
  have ⟨_, hLe, hSlot⟩ := hTimerOk hRecD hDelPos
  rw [hRecC, hUnlC, hSl1c] at *
  exact ⟨UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hBurnPosB), hLe, hSlot⟩

/-- `RequestWithdraw` verifies the owner signature, takes `0 < req ≤ shares` with no request pending, records
`unlock = slot + delay`, and leaves `pool.totalShares` and `receipt.shares` untouched (shares stay at risk). -/
theorem compiled_requestWithdraw_locks_timer {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict3 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, ix, progId) s ∧
      9 ≤ ix.len.toNat ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      0 < (s.readU64 (ix.ptr + 1)).toNat ∧
      (s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size
         (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = s.readU64 (ix.ptr + 1) ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat =
         s.slot.toNat + (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
       s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) := by
  unfold InsuranceModule.handleRequestWithdraw at h
  rcases (do_bind_pure_ok_iff (PureM.parseStrict3 input PErr.aliasedAccounts) _ _ s s').mp h with
    ⟨⟨pool, receipt, owner, ix, progId⟩, hP3, h⟩
  have ⟨hLenB, h⟩ := SvmPeel.bind_require_ok h
  have ⟨_, h⟩ := peel_writable h; have ⟨hOwnSig, h⟩ := peel_signer h
  have ⟨_, _, _, h⟩ := peel_checkInsPool h
  have ⟨_, h⟩ := peel_keyEq h; unfold AccountView.dataLen at h
  have ⟨_, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_rawLoadU64_ok h)
  have ⟨_, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU32_ok h)
  have ⟨hRecPool, h⟩ := peel_keyEq h; have ⟨hRecUser, h⟩ := peel_keyEq h
  have ⟨hReqPosB, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU64_ok h)
  replace h := SvmPeel.bind_loadU64_ok h
  have ⟨hReqLeB, h⟩ := SvmPeel.bind_require_ok h
  have ⟨hPend0B, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU64_ok h)
  replace h := SvmPeel.bind_loadU64_ok h
  rcases (do_bind_ok_iff InsuranceModule.getClockSlot _ () s s').mp h with ⟨curSlot, sC, hClk, h⟩
  have ⟨hSlotEq, _, hSpC, hClkOut, _⟩ := do_getSlot_ok hSpLo hSpHi (ins_getClockSlot_eq curSlot s sC hClk)
  subst hSlotEq
  rcases (do_bind_ok_iff ..).mp h with ⟨unlockSlot, sU, hAdd, h⟩
  rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hUnlNat, hEqU⟩; subst sU
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  have hLogMem := log64_mem_eq h
  refine ⟨pool, receipt, owner, ix, progId, hP3, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLenB), hOwnSig,
    hRecUser, hRecPool, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hReqPosB),
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hReqLeB), beq_iff_eq.mp hPend0B,
    fun hRecD hPoolT hDisj => ?_⟩
  have hPM := inAccMem_sub hRecD (off := InsRecOff.pendingWithdrawShares) (w := 8) (by decide)
  have hUM := inAccMem_sub hRecD (off := InsRecOff.withdrawUnlockSlot) (w := 8) (by decide)
  have hSM := inAccMem_sub hRecD (off := InsRecOff.shares) (w := 8) (by decide)
  have hOff : ∀ k : UInt64, k.toNat + 8 ≤ 104 →
      (AccountView.dataPtr receipt + k).toNat = (AccountView.dataPtr receipt).toNat + k.toNat := fun k hk =>
    u64_add_toNat_noWrap (by have := hRecD.2; have : InsRecOff.size.toNat = 104 := rfl; omega)
  have hReadLog : ∀ p, s'.readU64 p = ((sC.writeU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)
      (s.readU64 (ix.ptr + 1))).writeU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)
      unlockSlot).readU64 p := fun p => by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, hLogMem]
  have hDisjPU : spansDisjoint (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) 8
      (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) 8 := by
    unfold spansDisjoint; rw [hOff _ (by decide), hOff _ (by decide)]
    have : InsRecOff.withdrawUnlockSlot.toNat = 96 := rfl; have : InsRecOff.pendingWithdrawShares.toNat = 88 := rfl
    have : (8 : UInt64).toNat = 8 := rfl; omega
  have hDisjSU : spansDisjoint (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) 8
      (AccountView.dataPtr receipt + InsRecOff.shares) 8 := by
    unfold spansDisjoint; rw [hOff _ (by decide), hOff _ (by decide)]
    have : InsRecOff.withdrawUnlockSlot.toNat = 96 := rfl; have : InsRecOff.shares.toNat = 8 := rfl
    have : (8 : UInt64).toNat = 8 := rfl; omega
  have hDisjSP : spansDisjoint (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) 8
      (AccountView.dataPtr receipt + InsRecOff.shares) 8 := by
    unfold spansDisjoint; rw [hOff _ (by decide), hOff _ (by decide)]
    have : InsRecOff.pendingWithdrawShares.toNat = 88 := rfl; have : InsRecOff.shares.toNat = 8 := rfl
    have : (8 : UInt64).toNat = 8 := rfl; omega
  have hInPend : ∀ x, inSpan (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) 8 x →
      inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hRecD.2; have : InsRecOff.pendingWithdrawShares.toNat = 88 := rfl
                          have : InsRecOff.size.toNat = 104 := rfl; omega) (by decide) hin
  have hInUnl : ∀ x, inSpan (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) 8 x →
      inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hRecD.2; have : InsRecOff.withdrawUnlockSlot.toNat = 96 := rfl
                          have : InsRecOff.size.toNat = 104 := rfl; omega) (by decide) hin
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hReadLog, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hUM.2) (Nat.le_of_lt hPM.2) hDisjPU]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [hReadLog, SvmState.readU64_writeU64_same, hUnlNat]
  · rw [hReadLog, readU64_eq_of_memEqRange (s2 := sC) (Nat.le_of_lt hPoolT.2) (fun x hx => by
      have hxR := not_inSpan_of_spansDisjoint hDisj hx
      rw [mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hUM.2) (fun hin => hxR (hInUnl x hin)),
        mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hPM.2) (fun hin => hxR (hInPend x hin))])]
    exact stack_frame_readU64 hPoolT hClkOut
  · rw [hReadLog, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hUM.2) (Nat.le_of_lt hSM.2) hDisjSU,
      readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hPM.2) (Nat.le_of_lt hSM.2) hDisjSP]
    exact stack_frame_readU64 hSM hClkOut

theorem insPoolTrace_res_implies_f_zero
    {maxFrontBps I0 F0 S0 IN FN SN : Nat} {r0 rN : Bool}
    (hTr : InsPoolTrace maxFrontBps (I0, F0, S0, r0) (IN, FN, SN, rN))
    (hPre : r0 = true → F0 = 0)
    (hRes : rN = true) :
    FN = 0 := by
  have hInv : ∀ st, InsPoolTrace maxFrontBps (I0, F0, S0, r0) st →
      st.2.2.2 = true → st.2.1 = 0 := by
    intro st hT
    induction hT with
    | refl => exact fun hR => hPre hR
    | @step st1 st2 _ hStep ih =>
      intro hR
      cases hStep with
      | deposit _ _ _ _ _ _ => exact ih hR
      | donate _ _ _ _ _ => exact ih hR
      | withdraw _ _ _ _ _ _ => exact ih hR
      | fronting _ _ _ _ _ _ => cases hR
      | repay _ F _ rep _ hLe =>
        have hF : F = 0 := ih hR
        have hrep0 : rep = 0 := by omega
        rw [hrep0]
        exact hF
      | resolveSweep _ _ _ _ => rfl
  exact hInv (IN, FN, SN, rN) hTr hRes

/-! ### Persistent-account (`ChainAcct`) view of a market used by the Core insurance step law -/

def acctMagic (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 0
def isLiveMktAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = MktOff.size.toNat ∧ acctMagic a = MAGIC_MARKET
def acctMktStatus (a : ChainAcct) : UInt8 := byteArrayRead a.data MktOff.status.toNat
def acctMktMaxFrontBps (a : ChainAcct) : UInt16 := byteArrayReadU16 a.data MktOff.maxFrontBps.toNat
def acctMktInsurance (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.insurance.toNat
def acctMktInsFronted (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.insFronted.toNat
def acctMktInsuranceAuth (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.insuranceAuth.toNat

/-- **Core Insurance Custody & Origination-Cap Step Law (`MktInsStepLaw`)**:
    Captures EVERY possible Core transition `(I₁, F₁) → (I₂, F₂)` on a live market `a1 → a2`:
    - Status monotonicity on resolved: `acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED`.
    - Zero fronted on resolved: once resolved from non-resolved (or already `F₁ = 0`), `F₂ = 0`.
    - **Case 1 (No `Op 9` withdrawal)**:
      - If `acctMktStatus a2 ≠ STATUS_RESOLVED`:
        combined `I + F` never drops (`I₁ + F₁ ≤ I₂ + F₂`), AND either `(I₁ ≤ I₂ ∧ F₂ ≤ F₁)`
        (e.g., untouched / deposit / repayment — no spontaneous fronting) OR fronting ran
        (`I₂ + F₂ = I₁ + F₁ ∧ F₂ * BPS_DEN ≤ (I₂ + F₂) * maxFrontBps`).
      - If `acctMktStatus a2 = STATUS_RESOLVED`:
        whenever `acctMktInsuranceAuth a1 ≠ Pubkey.zero` (an authorized custodian exists),
        resolution/dust-sweep NEVER reduces liquid cash `I` (`I₁ ≤ I₂`; only `F` may be swept to `0`).
    - **Case 2 (`Op 9` withdrawal by `insuranceAuth`)**:
      `acctMktInsuranceAuth a1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth a1 ∈ signers ∧ F₂ = F₁ ∧ I₂ ≤ I₁`
      (withdraws ONLY up to unencumbered cash `I₁`, leaving `F` untouched!). -/
def MktInsStepLaw (progId : Pubkey) (signers : List Pubkey) (a1 a2 : ChainAcct) : Prop :=
  isLiveMktAcct progId a1 → isLiveMktAcct progId a2 →
    let I1 := (acctMktInsurance a1).toNat
    let F1 := (acctMktInsFronted a1).toNat
    let I2 := (acctMktInsurance a2).toNat
    let F2 := (acctMktInsFronted a2).toNat
    (acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED) ∧
    (acctMktStatus a2 = STATUS_RESOLVED → (acctMktStatus a1 ≠ STATUS_RESOLVED ∨ F1 = 0) → F2 = 0) ∧
    ((acctMktInsuranceAuth a1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth a1 ∈ signers ∧
      F2 = F1 ∧ I2 ≤ I1) ∨
     ((acctMktStatus a2 ≠ STATUS_RESOLVED →
        I1 + F1 ≤ I2 + F2 ∧
        ((I1 ≤ I2 ∧ F2 ≤ F1) ∨
          (I2 + F2 = I1 + F1 ∧ F2 * BPS_DEN.toNat ≤ (I2 + F2) * (acctMktMaxFrontBps a1).toNat))) ∧
      (acctMktStatus a2 = STATUS_RESOLVED →
        acctMktInsuranceAuth a1 ≠ Pubkey.zero → I1 ≤ I2)))

/-- A Core market transition with the pool authority absent from the signers refines to pool steps. -/
theorem core_mktInsStepLaw_refines_insPoolTrace
    {percProgId : Pubkey} {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat}
    (hLaw : MktInsStepLaw percProgId signers m1 m2)
    (hL1 : isLiveMktAcct percProgId m1) (hL2 : isLiveMktAcct percProgId m2)
    (hAuthNZ : acctMktInsuranceAuth m1 ≠ Pubkey.zero)
    (hNoSig : acctMktInsuranceAuth m1 ∉ signers)
    (hPreResF : acctMktStatus m1 = STATUS_RESOLVED → (acctMktInsFronted m1).toNat = 0) :
    InsPoolTrace (acctMktMaxFrontBps m1).toNat
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S,
        decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S,
        decide (acctMktStatus m2 = STATUS_RESOLVED)) := by
  let I1 := (acctMktInsurance m1).toNat
  let F1 := (acctMktInsFronted m1).toNat
  let I2 := (acctMktInsurance m2).toNat
  let F2 := (acctMktInsFronted m2).toNat
  let maxBps := (acctMktMaxFrontBps m1).toNat
  obtain ⟨hResMono, hB, hC⟩ := hLaw hL1 hL2
  have hResZeroF : acctMktStatus m2 = STATUS_RESOLVED → F2 = 0 := by
    intro hSt2
    by_cases hSt1 : acctMktStatus m1 = STATUS_RESOLVED
    · exact hB hSt2 (Or.inr (hPreResF hSt1))
    · exact hB hSt2 (Or.inl hSt1)
  rcases hC with ⟨_, hSig, _, _⟩ | ⟨hNonRes, hRes⟩
  · exact absurd hSig hNoSig
  · by_cases hSt2 : acctMktStatus m2 = STATUS_RESOLVED
    · have hCash : I1 ≤ I2 := hRes hSt2 hAuthNZ
      have hF20 : F2 = 0 := hResZeroF hSt2
      have hDec2 : decide (acctMktStatus m2 = STATUS_RESOLVED) = true := decide_eq_true hSt2
      change InsPoolTrace maxBps (I1, F1, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
        (I2, F2, S, decide (acctMktStatus m2 = STATUS_RESOLVED))
      rw [hDec2, hF20]
      have h1 : InsPoolStep maxBps (I1, F1, S, decide (acctMktStatus m1 = STATUS_RESOLVED)) (I1, 0, S, true) :=
        InsPoolStep.resolveSweep I1 F1 S _
      have h2 : InsPoolStep maxBps (I1, 0, S, true) (I1 + (I2 - I1), 0, S, true) :=
        InsPoolStep.donate I1 0 S (I2 - I1) true
      rw [show I1 + (I2 - I1) = I2 by omega] at h2
      exact InsPoolTrace.trans (InsPoolTrace.single h1) (InsPoolTrace.single h2)
    · have hSt1 : acctMktStatus m1 ≠ STATUS_RESOLVED := fun h1 => hSt2 (hResMono h1)
      have hDec1 : decide (acctMktStatus m1 = STATUS_RESOLVED) = false := decide_eq_false hSt1
      have hDec2 : decide (acctMktStatus m2 = STATUS_RESOLVED) = false := decide_eq_false hSt2
      change InsPoolTrace maxBps (I1, F1, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
        (I2, F2, S, decide (acctMktStatus m2 = STATUS_RESOLVED))

      rw [hDec1, hDec2]
      rcases hNonRes hSt2 with ⟨hSumLe, ⟨hILe, hFLe⟩ | ⟨hSumEq, hCap⟩⟩
      · have h1 : InsPoolStep maxBps (I1, F1, S, false) (I1 + (F1 - F2), F1 - (F1 - F2), S, false) :=
          InsPoolStep.repay I1 F1 S (F1 - F2) false (by omega)
        have h2 : InsPoolStep maxBps (I1 + (F1 - F2), F2, S, false) ((I1 + (F1 - F2)) + (I2 - (I1 + (F1 - F2))), F2, S, false) :=
          InsPoolStep.donate (I1 + (F1 - F2)) F2 S (I2 - (I1 + (F1 - F2))) false
        rw [show F1 - (F1 - F2) = F2 by omega] at h1
        rw [show (I1 + (F1 - F2)) + (I2 - (I1 + (F1 - F2))) = I2 by omega] at h2
        exact InsPoolTrace.trans (InsPoolTrace.single h1) (InsPoolTrace.single h2)
      · by_cases hI2Le : I2 ≤ I1
        · have hBpsEq : BPS_DEN.toNat = 10_000 := rfl
          have h1 : InsPoolStep maxBps (I1, F1, S, false) (I1 - (I1 - I2), F1 + (I1 - I2), S, false) :=
            InsPoolStep.fronting I1 F1 S (I1 - I2) (by omega) (by rw [show F1 + (I1 - I2) = F2 by omega, ← hSumEq]; rwa [hBpsEq] at hCap)
          rw [show I1 - (I1 - I2) = I2 by omega, show F1 + (I1 - I2) = F2 by omega] at h1
          exact InsPoolTrace.single h1
        · have h1 : InsPoolStep maxBps (I1, F1, S, false) (I1 + (F1 - F2), F1 - (F1 - F2), S, false) :=
            InsPoolStep.repay I1 F1 S (F1 - F2) false (by omega)
          rw [show I1 + (F1 - F2) = I2 by omega, show F1 - (F1 - F2) = F2 by omega] at h1
          exact InsPoolTrace.single h1

inductive CombinedInsStep (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {input : Ptr} {s s' : SvmState}
      {n : UInt64} {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView}
      {ix : LeanSVM.ByteSlice} {progId : Ptr}
      (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (hExec : InsuranceModule.handleDeposit input s = .ok () s')
      (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
      (hC1 : AccountView.nextCursor pool s = .ok receipt s)
      (hC2 : AccountView.nextCursor receipt s = .ok owner s)
      (hC3 : AccountView.nextCursor owner s = .ok dex s)
      (hC4 : AccountView.nextCursor dex s = .ok mkt s)
      (hC5 : AccountView.nextCursor mkt s = .ok srcTok s)
      (hC6 : AccountView.nextCursor srcTok s = .ok mint s)
      (hC7 : AccountView.nextCursor mint s = .ok vaultPda s)
      (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
      (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
      (hPoolKey : accKey s pool = poolKey)
      (hPercKey : accKey s percProg = percProgId)
      (hInit : 0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat)
      (hLayout : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
      (hCore : CoreInsDepositCpiContract percProgId s.cpiHandler) :
      CombinedInsStep percProgId poolKey maxFrontBps
        ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
        ((s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
  | modWithdraw {input : Ptr} {s s' : SvmState}
      {n : UInt64} {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
      {ix : LeanSVM.ByteSlice} {progId : Ptr}
      (hSpLo : 880 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (hExec : InsuranceModule.handleWithdraw input s = .ok () s')
      (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
      (hC1 : AccountView.nextCursor pool s = .ok receipt s)
      (hC2 : AccountView.nextCursor receipt s = .ok owner s)
      (hC3 : AccountView.nextCursor owner s = .ok dex s)
      (hC4 : AccountView.nextCursor dex s = .ok mkt s)
      (hC5 : AccountView.nextCursor mkt s = .ok destTok s)
      (hC6 : AccountView.nextCursor destTok s = .ok mint s)
      (hC7 : AccountView.nextCursor mint s = .ok vaultPda s)
      (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
      (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
      (hPoolKey : accKey s pool = poolKey)
      (hPercKey : accKey s percProg = percProgId)
      (hMktOwn : accOwner s mkt = percProgId)
      (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
      (hMktMag : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET)
      (hBurnLt : (s.readU64 (ix.ptr + 1)).toNat < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat)
      (hLayout : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
      (hCore : CoreInsWithdrawCpiContract percProgId s.cpiHandler) :
      CombinedInsStep percProgId poolKey maxFrontBps
        ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
        ((s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
  | coreMktStep {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat}
      (hLaw : MktInsStepLaw percProgId signers m1 m2)
      (hL1 : isLiveMktAcct percProgId m1) (hL2 : isLiveMktAcct percProgId m2)
      (hAuthEq : acctMktInsuranceAuth m1 = poolKey)
      (hPoolNZ : poolKey ≠ Pubkey.zero)
      (hNoSig : poolKey ∉ signers)
      (hMaxBps : (acctMktMaxFrontBps m1).toNat = maxFrontBps) :
      CombinedInsStep percProgId poolKey maxFrontBps
        ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S,
          decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S,
          decide (acctMktStatus m2 = STATUS_RESOLVED))

/-- Reflexive-transitive interleaved trace of Core market transitions and compiled `InsuranceModule`
    `Deposit` / `Withdraw` transitions. -/
inductive CombinedInsTrace (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | refl (st : Nat × Nat × Nat × Bool) : CombinedInsTrace percProgId poolKey maxFrontBps st st
  | step {st0 st1 st2 : Nat × Nat × Nat × Bool} :
      CombinedInsTrace percProgId poolKey maxFrontBps st0 st1 →
      CombinedInsStep percProgId poolKey maxFrontBps st1 st2 →
      CombinedInsTrace percProgId poolKey maxFrontBps st0 st2

/-- Each interleaved step refines to a pool trace. -/
theorem combinedInsStep_refines_insPoolTrace
    {percProgId poolKey : Pubkey} {maxFrontBps : Nat} {st1 st2 : Nat × Nat × Nat × Bool}
    (hStep : CombinedInsStep percProgId poolKey maxFrontBps st1 st2)
    (hPreResF : st1.2.2.2 = true → st1.2.1 = 0) :
    InsPoolTrace maxFrontBps st1 st2 := by
  cases hStep with
  | modDeposit hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 _ hPercKey hInit hLayout hCore =>
    obtain ⟨n', pool', receipt', owner', dex', mkt', srcTok', mint', vaultPda', tokProg', percProg',
      ix', progId', hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9',
      _, _, _, _, _, _, _, hRef⟩ := compiled_insDeposit_refines_insPoolStep hSpLo hSpHi hExec
    rw [hP0] at hP0'; cases hP0'
    rw [hC1] at hC1'; cases hC1'; rw [hC2] at hC2'; cases hC2'; rw [hC3] at hC3'; cases hC3'
    rw [hC4] at hC4'; cases hC4'; rw [hC5] at hC5'; cases hC5'; rw [hC6] at hC6'; cases hC6'
    rw [hC7] at hC7'; cases hC7'; rw [hC8] at hC8'; cases hC8'; rw [hC9] at hC9'; cases hC9'
    have ⟨_, _, _, _, _, _, _, _, hBr⟩ := hRef hLayout (by rw [hPercKey]; exact hCore)
    rcases hBr with ⟨h0, _⟩ | ⟨_, _, _, _, _, hSt, _, _⟩
    · omega
    · exact InsPoolTrace.single (hSt maxFrontBps)
  | modWithdraw hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 _ hPercKey hMktOwn hMktLen hMktMag hBurnLt hLayout hCore =>
    obtain ⟨n', pool', receipt', owner', dex', mkt', destTok', mint', vaultPda', tokProg', percProg',
      ix', progId', hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9',
      _, _, _, _, _, _, _, _, _, hRef⟩ := compiled_insWithdraw_refines_insPoolStep hSpLo hSpHi hExec
    rw [hP0] at hP0'; cases hP0'
    rw [hC1] at hC1'; cases hC1'; rw [hC2] at hC2'; cases hC2'; rw [hC3] at hC3'; cases hC3'
    rw [hC4] at hC4'; cases hC4'; rw [hC5] at hC5'; cases hC5'; rw [hC6] at hC6'; cases hC6'
    rw [hC7] at hC7'; cases hC7'; rw [hC8] at hC8'; cases hC8'; rw [hC9] at hC9'; cases hC9'
    obtain ⟨_, hRes⟩ := hRef (by rw [hPercKey]; exact hMktOwn) hMktLen hMktMag hLayout (by rw [hPercKey]; exact hCore)
    exact InsPoolTrace.single ((hRes.2.2.2.2.2.2.2.2.2.2.2.2.2 hBurnLt).1 maxFrontBps)
  | coreMktStep hLaw hL1 hL2 hAuthEq hPoolNZ hNoSig hMaxBps =>
    rw [← hMaxBps]
    exact core_mktInsStepLaw_refines_insPoolTrace hLaw hL1 hL2
      (by rw [hAuthEq]; exact hPoolNZ) (by rw [hAuthEq]; exact hNoSig)
      (fun hSt1 => hPreResF (decide_eq_true hSt1))

/-- Interleaved Core and module executions refine to the pool trace. -/
theorem combinedInsTrace_refines_insPoolTrace
    {percProgId poolKey : Pubkey} {maxFrontBps : Nat} {st0 stN : Nat × Nat × Nat × Bool}
    (hTr : CombinedInsTrace percProgId poolKey maxFrontBps st0 stN)
    (hPreResF : st0.2.2.2 = true → st0.2.1 = 0) :
    InsPoolTrace maxFrontBps st0 stN := by
  induction hTr with
  | refl => exact .refl _
  | @step st1 st2 _ hSt ih =>
    exact InsPoolTrace.trans ih
      (combinedInsStep_refines_insPoolTrace hSt (fun hR => insPoolTrace_res_implies_f_zero ih hPreResF hR))

end Percolator.Verify.TypedInsuranceSpecs
