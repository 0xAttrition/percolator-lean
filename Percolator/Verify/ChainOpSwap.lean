/-
  Percolator.Verify.ChainOpSwap
  **Compiled CPI-Opcode Handler Swap & General-Frame Theorems (Ops 0, 2, 6, 7, 8, 9, 12, 20, 21, 23)**:

  Bridges `defaultCpiHandler` (from `LeanSVM.Verify.serializeTx`) to `safeSplCpiHandler`
  (from `ChainSplLaws`, which satisfies `SplTokenV1RuntimeLaw` & `PdaSeedUniqueLaw`) across ALL
  CPI-invoking opcodes of `Percolator.Program.dispatch`.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainSplLaws

namespace Percolator.Verify.ChainOpSwap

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

/-! ===========================================================================
    SECTION 1: `CpiFreeSpec` COMBINATOR LIBRARY & `Program` HELPERS
    =========================================================================== -/

/-- Unified specification for CPI-free `SolanaM` computations:
    1. `CpiFree m` (invariant under arbitrary `s.cpiHandler := h2` swap),
    2. `s'.cpiHandler = s.cpiHandler`, `s'.callerProgramId = s.callerProgramId`,
    3. `s'.stackSp ≤ s.stackSp ≤ s'.stackSp + d` (exact stack drop bound `d`),
    4. For every `x ≥ ACC_MEM_LO` outside `R`, `s'.mem x = s.mem x`. -/
def CpiFreeSpec (R : UInt64 → Prop) (d : Nat) {α : Type} (m : SolanaM α) : Prop :=
  CpiFree m ∧
  ∀ s a s', d ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat → m s = .ok a s' →
    s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + d ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = s.mem x)

theorem CpiFreeSpec.mono {R1 R2 : UInt64 → Prop} {d1 d2 : Nat} {α : Type} {m : SolanaM α}
    (hm : CpiFreeSpec R1 d1 m) (hR : ∀ x, R1 x → R2 x) (hd : d1 ≤ d2) :
    CpiFreeSpec R2 d2 m :=
  ⟨hm.1, fun s a s' hLo hHi hOk =>
    let ⟨hC, hP, hLe, hDrop, hM⟩ := hm.2 s a s' (Nat.le_trans hd hLo) hHi hOk
    ⟨hC, hP, hLe, Nat.le_trans hDrop (Nat.add_le_add_left hd _),
      fun x hx hNot => hM x hx (fun h1 => hNot (hR x h1))⟩⟩

theorem cfs_le {R : UInt64 → Prop} {d1 d2 : Nat} {α : Type} {m : SolanaM α}
    (hd : d1 ≤ d2) (hm : CpiFreeSpec R d1 m) : CpiFreeSpec R d2 m :=
  hm.mono (fun _ h => h) hd

theorem cfs_pure {R : UInt64 → Prop} {α : Type} (v : α) : CpiFreeSpec R 0 (pure v) :=
  ⟨cpiFree_pure v, fun _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩⟩

theorem cfs_fail {R : UInt64 → Prop} {α : Type} (e : UInt64) : CpiFreeSpec R 0 (SolanaM.fail e : SolanaM α) :=
  ⟨cpiFree_fail e, fun _ _ _ _ _ h => by cases h⟩

theorem cfs_require {R : UInt64 → Prop} (c : Bool) (e : UInt64) : CpiFreeSpec R 0 (SolanaM.require c e) :=
  ⟨cpiFree_require c e, fun _ _ _ _ _ h => by
    unfold SolanaM.require at h; cases c
    · cases h
    · cases h; exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩⟩

theorem cfs_bind {R : UInt64 → Prop} {d1 d2 : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiFreeSpec R d1 m) (hf : ∀ a, CpiFreeSpec R d2 (f a)) :
    CpiFreeSpec R (d1 + d2) (m >>= f) :=
  ⟨cpiFree_bind hm.1 (fun a => (hf a).1), fun s b s'' hLo hHi hOk => by
    obtain ⟨a, s', h1, h2⟩ := bind_ok_elim hOk
    have ⟨hC1, hP1, hLe1, hDr1, hM1⟩ := hm.2 s a s' (by omega) hHi h1
    have ⟨hC2, hP2, hLe2, hDr2, hM2⟩ := (hf a).2 s' b s'' (by omega) (Nat.le_trans hLe1 hHi) h2
    exact ⟨hC2.trans hC1, hP2.trans hP1, Nat.le_trans hLe2 hLe1, by omega,
      fun x hx hNot => (hM2 x hx hNot).trans (hM1 x hx hNot)⟩⟩

theorem cfs_bind0 {R : UInt64 → Prop} {d : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiFreeSpec R 0 m) (hf : ∀ a, CpiFreeSpec R d (f a)) :
    CpiFreeSpec R d (m >>= f) := by
  have := cfs_bind hm hf; simpa only [Nat.zero_add] using this

theorem cfs_bind_r0 {R : UInt64 → Prop} {d : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiFreeSpec R d m) (hf : ∀ a, CpiFreeSpec R 0 (f a)) :
    CpiFreeSpec R d (m >>= f) := by
  have := cfs_bind hm hf; simpa only [Nat.add_zero] using this

theorem cfs_bind_le {R : UInt64 → Prop} {d d1 d2 : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hd : d1 + d2 ≤ d) (hm : CpiFreeSpec R d1 m) (hf : ∀ a, CpiFreeSpec R d2 (f a)) :
    CpiFreeSpec R d (m >>= f) :=
  cfs_le hd (cfs_bind hm hf)

theorem cfs_require_bind {R : UInt64 → Prop} {d : Nat} {α : Type}
    (c : Bool) (e : UInt64) {k : SolanaM α} (hk : c = true → CpiFreeSpec R d k) :
    CpiFreeSpec R d (SolanaM.require c e >>= fun _ => k) := by
  cases c
  · refine ⟨fun _ s s' a h => ?_, fun s a s' _ _ h => ?_⟩
    · obtain ⟨_, _, hr, _⟩ := bind_ok_elim h; unfold SolanaM.require at hr; cases hr
    · obtain ⟨_, _, hr, _⟩ := bind_ok_elim h; unfold SolanaM.require at hr; cases hr
  · refine ⟨fun h2 s s' a h => ?_, fun s a s' hLo hHi h => ?_⟩
    · obtain ⟨_, s1, hr, hk'⟩ := bind_ok_elim h
      unfold SolanaM.require at hr; simp only [↓reduceIte] at hr; cases hr
      have hExec := (hk rfl).1 h2 s s' a hk'
      change (do let _ ← SolanaM.require true e; k) { s with cpiHandler := h2 } = _
      simp only [Bind.bind, SolanaM.bind, SolanaM.require, ↓reduceIte, SolanaM.pure]; exact hExec
    · obtain ⟨_, s1, hr, hk'⟩ := bind_ok_elim h
      unfold SolanaM.require at hr; simp only [↓reduceIte] at hr; cases hr
      exact (hk rfl).2 s a s' hLo hHi hk'

theorem cfs_ite {R : UInt64 → Prop} {d : Nat} {α : Type} {c : Prop} [Decidable c]
    {m1 m2 : SolanaM α} (h1 : c → CpiFreeSpec R d m1) (h2 : ¬ c → CpiFreeSpec R d m2) :
    CpiFreeSpec R d (if c then m1 else m2) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1 hc
  · simp only [hc, ↓reduceIte]; exact h2 hc

/-- General `have` / join-point eliminator (works for arbitrary arity join points, ZERO blowup!). -/
theorem cfs_have_prop {R : UInt64 → Prop} {d : Nat} {α β : Type} {v : α} {f : α → SolanaM β}
    (P : α → Prop) (hv : P v) (hf : ∀ x, P x → CpiFreeSpec R d (f x)) :
    CpiFreeSpec R d (have x := v; f x) :=
  hf v hv

theorem cfs_have {R : UInt64 → Prop} {d : Nat} {α β : Type} {v : α} {f : α → SolanaM β}
    (hf : CpiFreeSpec R d (f v)) : CpiFreeSpec R d (have x := v; f x) :=
  hf

theorem cfs_jp1 {R : UInt64 → Prop} {d d2 : Nat} {α β : Type}
    {jp : α → SolanaM β} {body : (α → SolanaM β) → SolanaM β}
    (hjp : ∀ r, CpiFreeSpec R d2 (jp r))
    (hbody : ∀ f : α → SolanaM β, (∀ r, CpiFreeSpec R d2 (f r)) → CpiFreeSpec R d (body f)) :
    CpiFreeSpec R d (have f := jp; body f) :=
  hbody jp hjp

private theorem writeU8_mem_ne (s : SvmState) (p x : UInt64) (v : UInt8) (hne : x ≠ p) :
    (s.writeU8 p v).mem x = s.mem x := by
  unfold SvmState.writeU8; dsimp only
  have hb : (x == p) = false := beq_false_of_ne hne
  simp only [hb, Bool.false_eq_true, ↓reduceIte]

private theorem writeU32_mem_out (s : SvmState) (p x : UInt64) (v : UInt32)
    (hNW : p.toNat + 4 ≤ 2 ^ 64) (hOut : ¬ inSpanNat p 4 x) :
    (s.writeU32 p v).mem x = s.mem x := by
  unfold SvmState.writeU32 SvmState.writeU16
  have h1 : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)
  have h2 : (p + 2).toNat = p.toNat + 2 := u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega)
  have h3 : (p + 2 + 1).toNat = p.toNat + 3 := by
    rw [u64_add_toNat_noWrap (by rw [h2]; have : (1 : UInt64).toNat = 1 := rfl; omega), h2]; rfl
  rw [writeU8_mem_ne _ (p + 2 + 1) x _ (fun h => hOut ⟨by rw [h, h3]; omega, by rw [h, h3]; omega⟩),
      writeU8_mem_ne _ (p + 2) x _ (fun h => hOut ⟨by rw [h, h2]; omega, by rw [h, h2]; omega⟩),
      writeU8_mem_ne _ (p + 1) x _ (fun h => hOut ⟨by rw [h, h1]; omega, by rw [h, h1]; omega⟩),
      writeU8_mem_ne _ p x _ (fun h => hOut ⟨by rw [h]; omega, by rw [h]; omega⟩)]

private theorem writeU64_mem_out (s : SvmState) (p x : UInt64) (v : UInt64)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hOut : ¬ inSpanNat p 8 x) :
    (s.writeU64 p v).mem x = s.mem x := by
  unfold SvmState.writeU64
  have h4 : (p + 4).toNat = p.toNat + 4 := u64_add_toNat_noWrap (by have : (4 : UInt64).toNat = 4 := rfl; omega)
  rw [writeU32_mem_out _ (p + 4) x _ (by rw [h4]; omega) (fun hin => by unfold inSpanNat at hin; rw [h4] at hin; exact hOut ⟨by omega, by omega⟩),
      writeU32_mem_out _ p x _ (by omega) (fun hin => by unfold inSpanNat at hin; exact hOut ⟨by omega, by omega⟩)]

theorem cfs_loadU8 {R : UInt64 → Prop} (p off : Ptr) : CpiFreeSpec R 0 (loadU8 p off) :=
  ⟨cpiFree_loadU8 p off, fun _ _ _ _ _ h => by
    unfold loadU8 rawLoadU8 at h; cases h; exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩⟩

theorem cfs_loadU16 {R : UInt64 → Prop} (p off : Ptr) : CpiFreeSpec R 0 (loadU16 p off) :=
  ⟨cpiFree_loadU16 p off, fun _ _ _ _ _ h => by
    unfold loadU16 rawLoadU16 at h; cases h; exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩⟩

theorem cfs_loadU32 {R : UInt64 → Prop} (p off : Ptr) : CpiFreeSpec R 0 (loadU32 p off) :=
  ⟨cpiFree_loadU32 p off, fun _ _ _ _ _ h => by
    unfold loadU32 rawLoadU32 at h; cases h; exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩⟩

theorem cfs_loadU64 {R : UInt64 → Prop} (p off : Ptr) : CpiFreeSpec R 0 (loadU64 p off) :=
  ⟨cpiFree_loadU64 p off, fun _ _ _ _ _ h => by
    unfold loadU64 rawLoadU64 at h; cases h; exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩⟩

theorem cfs_rawLoadU8 {R : UInt64 → Prop} (p : Ptr) : CpiFreeSpec R 0 (rawLoadU8 p) :=
  ⟨fun _ _ _ _ h => by unfold rawLoadU8 at h ⊢; cases h; rfl,
   fun _ _ _ _ _ h => by unfold rawLoadU8 at h; cases h; exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩⟩

theorem cfs_rawLoadU64 {R : UInt64 → Prop} (p : Ptr) : CpiFreeSpec R 0 (rawLoadU64 p) :=
  ⟨fun _ _ _ _ h => by unfold rawLoadU64 at h ⊢; cases h; rfl,
   fun _ _ _ _ _ h => by unfold rawLoadU64 at h; cases h; exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩⟩

theorem cfs_rawStoreU8 {R : UInt64 → Prop} (p : Ptr) (v : UInt8)
    (hIn : ACC_MEM_LO.toNat ≤ p.toNat → R p) : CpiFreeSpec R 0 (rawStoreU8 p v) :=
  ⟨fun h2 s _ _ h => by unfold rawStoreU8 at h ⊢; cases h; rw [writeU8_with_cpi],
   fun s _ _ _ _ h => by
    unfold rawStoreU8 at h; cases h
    refine ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun x hx hNot => ?_⟩
    exact writeU8_mem_ne s p x v (fun heq => hNot (heq ▸ hIn (heq ▸ hx)))⟩

theorem cfs_rawStoreU16 {R : UInt64 → Prop} (p : Ptr) (v : UInt16)
    (hNW : p.toNat + 2 ≤ 2 ^ 64)
    (hIn : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat p 2 x → R x) : CpiFreeSpec R 0 (rawStoreU16 p v) :=
  ⟨fun h2 s _ _ h => by unfold rawStoreU16 at h ⊢; cases h; rw [writeU16_with_cpi],
   fun s _ _ _ _ h => by
    unfold rawStoreU16 at h; cases h
    refine ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun x hx hNot => ?_⟩
    have hOut : ¬ inSpanNat p 2 x := fun hin => hNot (hIn x hx hin)
    unfold SvmState.writeU16
    have h1 : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)
    rw [writeU8_mem_ne _ (p + 1) x _ (fun heq => hOut ⟨by rw [heq, h1]; omega, by rw [heq, h1]; omega⟩),
        writeU8_mem_ne _ p x _ (fun heq => hOut ⟨by rw [heq]; omega, by rw [heq]; omega⟩)]⟩

theorem cfs_rawStoreU32 {R : UInt64 → Prop} (p : Ptr) (v : UInt32)
    (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (hIn : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat p 4 x → R x) : CpiFreeSpec R 0 (rawStoreU32 p v) :=
  ⟨fun h2 s _ _ h => by unfold rawStoreU32 at h ⊢; cases h; rw [writeU32_with_cpi],
   fun s _ _ _ _ h => by
    unfold rawStoreU32 at h; cases h
    exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun x hx hNot =>
      writeU32_mem_out s p x v hNW (fun hin => hNot (hIn x hx hin))⟩⟩

theorem cfs_rawStoreU64 {R : UInt64 → Prop} (p v : Ptr)
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hIn : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat p 8 x → R x) : CpiFreeSpec R 0 (rawStoreU64 p v) :=
  ⟨fun h2 s _ _ h => by unfold rawStoreU64 at h ⊢; cases h; rw [writeU64_with_cpi],
   fun s _ _ _ _ h => by
    unfold rawStoreU64 at h; cases h
    exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun x hx hNot =>
      writeU64_mem_out s p x v hNW (fun hin => hNot (hIn x hx hin))⟩⟩

theorem cfs_storeU8_in {R : UInt64 → Prop} {base off : Ptr} {v : UInt8} {sz : Nat}
    (hNW : base.toNat + sz ≤ 2 ^ 64) (hFit : off.toNat + 1 ≤ sz)
    (hSub : ∀ x, inSpanNat base sz x → R x) : CpiFreeSpec R 0 (storeU8 base off v) :=
  cfs_rawStoreU8 (base + off) v fun _ => hSub (base + off) (by
    have hbo := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
    exact ⟨by rw [hbo]; omega, by rw [hbo]; omega⟩)

theorem cfs_storeU16_in {R : UInt64 → Prop} {base off : Ptr} {v : UInt16} {sz : Nat}
    (hNW : base.toNat + sz ≤ 2 ^ 64) (hFit : off.toNat + 2 ≤ sz)
    (hSub : ∀ x, inSpanNat base sz x → R x) : CpiFreeSpec R 0 (storeU16 base off v) := by
  have hbo := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  exact cfs_rawStoreU16 (base + off) v (by rw [hbo]; omega) fun x _ hx => by
    unfold inSpanNat at hx; rw [hbo] at hx; exact hSub x ⟨by omega, by omega⟩

theorem cfs_storeU32_in {R : UInt64 → Prop} {base off : Ptr} {v : UInt32} {sz : Nat}
    (hNW : base.toNat + sz ≤ 2 ^ 64) (hFit : off.toNat + 4 ≤ sz)
    (hSub : ∀ x, inSpanNat base sz x → R x) : CpiFreeSpec R 0 (storeU32 base off v) := by
  have hbo := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  exact cfs_rawStoreU32 (base + off) v (by rw [hbo]; omega) fun x _ hx => by
    unfold inSpanNat at hx; rw [hbo] at hx; exact hSub x ⟨by omega, by omega⟩

theorem cfs_storeU64_in {R : UInt64 → Prop} {base off v : Ptr} {sz : Nat}
    (hNW : base.toNat + sz ≤ 2 ^ 64) (hFit : off.toNat + 8 ≤ sz)
    (hSub : ∀ x, inSpanNat base sz x → R x) : CpiFreeSpec R 0 (storeU64 base off v) := by
  have hbo := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  exact cfs_rawStoreU64 (base + off) v (by rw [hbo]; omega) fun x _ hx => by
    unfold inSpanNat at hx; rw [hbo] at hx; exact hSub x ⟨by omega, by omega⟩

theorem cfs_storeU8_stack {R : UInt64 → Prop} {base off : Ptr} {v : UInt8}
    (hBelow : base.toNat + off.toNat + 1 ≤ ACC_MEM_LO.toNat) : CpiFreeSpec R 0 (storeU8 base off v) := by
  have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have hbo := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  exact cfs_rawStoreU8 (base + off) v fun hLo => absurd hLo (by rw [hbo]; omega)

theorem cfs_storeU64_stack {R : UInt64 → Prop} {base off v : Ptr}
    (hBelow : base.toNat + off.toNat + 8 ≤ ACC_MEM_LO.toNat) : CpiFreeSpec R 0 (storeU64 base off v) := by
  have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have hbo := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  exact cfs_rawStoreU64 (base + off) v (by rw [hbo]; omega) fun x hxLo hxIn => by
    unfold inSpanNat at hxIn; rw [hbo] at hxIn; omega

theorem cfs_stackAlloc {R : UInt64 → Prop} (n : UInt64) :
    CpiFreeSpec R (((n + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat) (stackAlloc n) :=
  ⟨cpiFree_stackAlloc n, fun s p s' hLo _ hOk => by
    unfold stackAlloc rawStackAlloc at hOk; cases hOk
    have hSub := u64_sub_toNat_noWrap (a := s.stackSp) (b := (n + 7) &&& 0xFFFFFFFFFFFFFFF8) hLo
    exact ⟨rfl, rfl, by rw [hSub]; omega, by rw [hSub]; omega, fun _ _ _ => rfl⟩⟩

theorem cfs_log64 {R : UInt64 → Prop} (a b c d e : UInt64) :
    CpiFreeSpec R 0 (log64 a b c d e) :=
  ⟨fun _ _ _ _ h => by unfold log64 sysLog64 at h ⊢; cases h; rfl,
   fun _ _ _ _ _ h => by unfold log64 sysLog64 at h; cases h; exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩⟩

theorem cfs_getClockSlot {R : UInt64 → Prop} : CpiFreeSpec R 40 Program.getClockSlot := by
  refine ⟨cpiFree_getClockSlot, fun s sl s' hLo hHi hOk => ?_⟩
  unfold Program.getClockSlot at hOk
  obtain ⟨buf, s1, h1, k1⟩ := bind_ok_elim hOk
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  unfold stackAlloc rawStackAlloc at h1; rw [hAlign40] at h1; cases h1
  have hSub40 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  obtain ⟨rc, s2, h2, k2⟩ := bind_ok_elim k1
  unfold sysGetClock at h2
  split at h2
  · cases h2; obtain ⟨_, s3, h3, _⟩ := bind_ok_elim k2
    unfold SolanaM.require at h3; simp at h3
  · cases h2
    obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2
    unfold SolanaM.require at h3; simp only [beq_self_eq_true, ↓reduceIte] at h3; cases h3
    unfold loadU64 rawLoadU64 at k3; cases k3
    have hSM : STACK_MEM_HI.toNat + 64 ≤ ACC_MEM_LO.toNat := by decide
    have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
    have hWriteOut : ∀ (st : SvmState) (off v x : UInt64),
        off.toNat + 8 ≤ 40 → ACC_MEM_LO.toNat ≤ x.toNat →
        (st.writeU64 (s.stackSp - 40 + off) v).mem x = st.mem x := by
      intro st off v x hoff hx
      have hbo := u64_add_toNat_noWrap (a := s.stackSp - 40) (b := off) (by omega)
      exact writeU64_mem_out st (s.stackSp - 40 + off) x v (by rw [hbo]; omega)
        (fun hin => by unfold inSpanNat at hin; rw [hbo] at hin; omega)
    refine ⟨rfl, rfl, ?_, ?_, fun x hx _ => ?_⟩
    · change (s.stackSp - 40).toNat ≤ s.stackSp.toNat; omega
    · change s.stackSp.toNat ≤ (s.stackSp - 40).toNat + 40; omega
    · rw [hWriteOut _ 32 _ x (by decide) hx, hWriteOut _ 24 _ x (by decide) hx,
          hWriteOut _ 16 _ x (by decide) hx, hWriteOut _ 8 _ x (by decide) hx]
      have h0 : s.stackSp - 40 = s.stackSp - 40 + 0 := (u64_add_0 _).symm
      rw [h0, hWriteOut _ 0 _ x (by decide) hx]

theorem cfs_checkedAdd64 {R : UInt64 → Prop} (a b : UInt64) : CpiFreeSpec R 0 (checkedAdd64 a b) := by
  unfold checkedAdd64; exact cfs_have (cfs_bind0 (cfs_require _ _) fun _ => cfs_pure _)

theorem cfs_checkedSub64 {R : UInt64 → Prop} (a b err : UInt64) : CpiFreeSpec R 0 (checkedSub64 a b err) := by
  unfold checkedSub64; exact cfs_bind0 (cfs_require _ _) fun _ => cfs_pure _

theorem cfs_addU64At_in {R : UInt64 → Prop} {base off delta : Ptr} {sz : Nat}
    (hNW : base.toNat + sz ≤ 2 ^ 64) (hFit : off.toNat + 8 ≤ sz)
    (hSub : ∀ x, inSpanNat base sz x → R x) : CpiFreeSpec R 0 (Program.addU64At base off delta) := by
  unfold Program.addU64At
  exact cfs_bind0 (cfs_loadU64 base off) fun _ =>
    cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => cfs_storeU64_in hNW hFit hSub

theorem cfs_subU64At_in {R : UInt64 → Prop} {base off delta : Ptr} {sz : Nat}
    (hNW : base.toNat + sz ≤ 2 ^ 64) (hFit : off.toNat + 8 ≤ sz)
    (hSub : ∀ x, inSpanNat base sz x → R x) : CpiFreeSpec R 0 (Program.subU64At base off delta) := by
  unfold Program.subU64At
  exact cfs_bind0 (cfs_loadU64 base off) fun _ =>
    cfs_bind0 (cfs_checkedSub64 _ _ _) fun _ => cfs_storeU64_in hNW hFit hSub

theorem cfs_pubkeyEq {R : UInt64 → Prop} (a b : Ptr) : CpiFreeSpec R 0 (pubkeyEq a b) := by
  unfold pubkeyEq
  exact cfs_bind0 (cfs_rawLoadU64 a) fun _ => cfs_bind0 (cfs_rawLoadU64 b) fun _ =>
    cfs_ite (fun _ => cfs_pure false) fun _ =>
      cfs_bind0 (cfs_loadU64 a 8) fun _ => cfs_bind0 (cfs_loadU64 b 8) fun _ =>
        cfs_ite (fun _ => cfs_pure false) fun _ =>
          cfs_bind0 (cfs_loadU64 a 16) fun _ => cfs_bind0 (cfs_loadU64 b 16) fun _ =>
            cfs_ite (fun _ => cfs_pure false) fun _ =>
              cfs_bind0 (cfs_loadU64 a 24) fun _ => cfs_bind0 (cfs_loadU64 b 24) fun _ => cfs_pure _

theorem cfs_pubkeyIsZero {R : UInt64 → Prop} (a : Ptr) : CpiFreeSpec R 0 (pubkeyIsZero a) := by
  unfold pubkeyIsZero
  exact cfs_bind0 (cfs_loadU64 a 0) fun _ => cfs_bind0 (cfs_loadU64 a 8) fun _ =>
    cfs_bind0 (cfs_loadU64 a 16) fun _ => cfs_bind0 (cfs_loadU64 a 24) fun _ => cfs_pure _

theorem cfs_pubkeyCopy_in {R : UInt64 → Prop} {base off src : Ptr} {sz : Nat}
    (hNW : base.toNat + sz ≤ 2 ^ 64) (hFit : off.toNat + 32 ≤ sz)
    (hSub : ∀ x, inSpanNat base sz x → R x) : CpiFreeSpec R 0 (pubkeyCopy (base + off) src) := by
  have hbo := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  have hSub2 : ∀ x, inSpanNat (base + off) 32 x → R x := fun x hx => by
    unfold inSpanNat at hx; rw [hbo] at hx; exact hSub x ⟨by omega, by omega⟩
  unfold pubkeyCopy
  exact cfs_bind0 (cfs_rawLoadU64 src) fun _ =>
    cfs_bind0 (cfs_rawStoreU64 (base + off) _ (by rw [hbo]; omega) (fun x _ hx => hSub2 x ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩)) fun _ =>
    cfs_bind0 (cfs_loadU64 src 8) fun _ => cfs_bind0 (cfs_storeU64_in (sz := 32) (by rw [hbo]; omega) (by decide) hSub2) fun _ =>
    cfs_bind0 (cfs_loadU64 src 16) fun _ => cfs_bind0 (cfs_storeU64_in (sz := 32) (by rw [hbo]; omega) (by decide) hSub2) fun _ =>
    cfs_bind0 (cfs_loadU64 src 24) fun _ => cfs_storeU64_in (sz := 32) (by rw [hbo]; omega) (by decide) hSub2

theorem cfs_zeroWordsLoop_in {R : UInt64 → Prop} {base : Ptr} {sz : Nat}
    (hNW : base.toNat + sz < 2 ^ 64) (hSub : ∀ x, inSpanNat base sz x → R x) :
    ∀ (n : Nat) (off nWords : UInt64), nWords.toNat = n →
      off.toNat + n * 8 ≤ sz →
      CpiFreeSpec R 0 (Program.zeroWordsLoop base off nWords) := by
  intro n
  induction n with
  | zero =>
    intro off nWords hn _
    have hz : nWords = 0 := UInt64.toNat_inj.mp hn
    rw [hz]; unfold Program.zeroWordsLoop; simp only [beq_self_eq_true, ↓reduceDIte]
    exact cfs_pure ()
  | succ k ih =>
    intro off nWords hn hFit
    have hne : (nWords == 0) = false := by
      cases hb : (nWords == 0)
      · rfl
      · have h0 := beq_iff_eq.mp hb; rw [h0] at hn; exact absurd hn (by simp)
    unfold Program.zeroWordsLoop; simp only [hne, Bool.false_eq_true, ↓reduceDIte]
    have hSub1 : (nWords - 1).toNat = k := by
      rw [u64_sub_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)]; have : (1 : UInt64).toNat = 1 := rfl; omega
    have hAdd8 : (off + 8).toNat = off.toNat + 8 :=
      u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
    exact cfs_bind0 (cfs_storeU64_in (Nat.le_of_lt hNW) (by omega) hSub) fun _ =>
      ih (off + 8) (nWords - 1) hSub1 (by rw [hAdd8]; omega)

theorem cfs_requireKeyEq {R : UInt64 → Prop} (a b err : Ptr) : CpiFreeSpec R 0 (Program.requireKeyEq a b err) := by
  unfold Program.requireKeyEq; exact cfs_bind0 (cfs_pubkeyEq a b) fun _ => cfs_require _ _

theorem cfs_requireKeyNe {R : UInt64 → Prop} (a b err : Ptr) : CpiFreeSpec R 0 (Program.requireKeyNe a b err) := by
  unfold Program.requireKeyNe; exact cfs_bind0 (cfs_pubkeyEq a b) fun _ => cfs_require _ _

theorem cfs_requireNonDup {R : UInt64 → Prop} (a : AccountView) : CpiFreeSpec R 0 (Program.requireNonDup a) := by
  unfold Program.requireNonDup; exact cfs_bind0 (cfs_rawLoadU8 a) fun _ => cfs_require _ _

theorem cfs_requireSigner {R : UInt64 → Prop} (a : AccountView) : CpiFreeSpec R 0 (Program.requireSigner a) := by
  unfold Program.requireSigner AccountView.isSigner
  exact cfs_bind0 (cfs_bind0 (cfs_loadU8 a ABI.accIsSignerOffset) fun _ => cfs_pure _) fun _ => cfs_require _ _

theorem cfs_requireWritable {R : UInt64 → Prop} (a : AccountView) : CpiFreeSpec R 0 (Program.requireWritable a) := by
  unfold Program.requireWritable AccountView.isWritable
  exact cfs_bind0 (cfs_bind0 (cfs_loadU8 a ABI.accIsWritableOffset) fun _ => cfs_pure _) fun _ => cfs_require _ _

theorem cfs_dataLen {R : UInt64 → Prop} (a : AccountView) : CpiFreeSpec R 0 (AccountView.dataLen a) :=
  cfs_loadU64 a ABI.accDataLenOffset

theorem cfs_lamports {R : UInt64 → Prop} (a : AccountView) : CpiFreeSpec R 0 (AccountView.lamports a) :=
  cfs_loadU64 a ABI.accLamportsOffset

theorem cfs_nextCursor {R : UInt64 → Prop} (a : AccountView) : CpiFreeSpec R 0 (AccountView.nextCursor a) := by
  unfold AccountView.nextCursor
  exact cfs_bind0 (cfs_rawLoadU8 a) fun _ =>
    cfs_ite (fun _ => cfs_bind0 (cfs_rawLoadU64 _) fun _ => cfs_pure _) (fun _ => cfs_pure _)

theorem cfs_skipAccounts {R : UInt64 → Prop} : ∀ (n : Nat) (cur rem : UInt64), rem.toNat = n →
    CpiFreeSpec R 0 (skipAccounts cur rem) := by
  intro n
  induction n with
  | zero =>
    intro cur rem hn
    have hz : rem = 0 := UInt64.toNat_inj.mp hn
    rw [hz]; unfold skipAccounts; simp only [↓reduceDIte]; exact cfs_pure cur
  | succ k ih =>
    intro cur rem hn
    have hne : rem ≠ 0 := fun h0 => by rw [h0] at hn; exact absurd hn (by simp)
    unfold skipAccounts; simp only [hne, ↓reduceDIte]
    have hSub1 : (rem - 1).toNat = k := by
      rw [u64_sub_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)]; have : (1 : UInt64).toNat = 1 := rfl; omega
    exact cfs_bind0 (cfs_nextCursor cur) fun nxt => ih nxt (rem - 1) hSub1

theorem cfs_numAccounts {R : UInt64 → Prop} (input : Ptr) : CpiFreeSpec R 0 (numAccounts input) :=
  cfs_rawLoadU64 input

theorem cfs_parseIxOnly {R : UInt64 → Prop} (input : Ptr) : CpiFreeSpec R 0 (parseIxOnly input) := by
  unfold parseIxOnly
  exact cfs_bind0 (cfs_numAccounts input) fun n =>
    cfs_bind0 (cfs_skipAccounts n.toNat _ n rfl) fun _ =>
      cfs_bind0 (cfs_rawLoadU64 _) fun _ => cfs_pure _

theorem cfs_checkTokenProg {R : UInt64 → Prop} (a : AccountView) : CpiFreeSpec R 0 (Program.checkTokenProg a) := by
  unfold Program.checkTokenProg
  exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_require _ _

theorem cfs_checkOwnedMagic {R : UInt64 → Prop} (acc : AccountView) (progId exactLen : Ptr) (magic : UInt32) :
    CpiFreeSpec R 0 (Program.checkOwnedMagic acc progId exactLen magic) := by
  unfold Program.checkOwnedMagic
  exact cfs_bind0 (cfs_requireKeyEq _ _ _) fun _ =>
    cfs_bind0 (cfs_dataLen acc) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
      cfs_bind0 (cfs_loadU32 _ _) fun _ => cfs_require _ _

theorem cfs_checkDexVaultAndMint {R : UInt64 → Prop} (dData : Ptr) (mint vaultPda tokProg : AccountView) :
    CpiFreeSpec R 0 (Program.checkDexVaultAndMint dData mint vaultPda tokProg) := by
  unfold Program.checkDexVaultAndMint
  exact cfs_bind0 (cfs_rawLoadU8 tokProg) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_bind0 (cfs_rawLoadU8 mint) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_bind0 (cfs_rawLoadU8 vaultPda) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_bind0 (cfs_checkTokenProg tokProg) fun _ =>
    cfs_bind0 (cfs_requireKeyEq _ _ _) fun _ => cfs_requireKeyEq _ _ _

theorem cfs_loadOptU8 {R : UInt64 → Prop} (p len off : UInt64) : CpiFreeSpec R 0 (Program.loadOptU8 p len off) := by
  unfold Program.loadOptU8; exact cfs_ite (fun _ => cfs_loadU8 p off) fun _ => cfs_pure 0

theorem cfs_loadOptU64 {R : UInt64 → Prop} (p len off : UInt64) : CpiFreeSpec R 0 (Program.loadOptU64 p len off) := by
  unfold Program.loadOptU64; exact cfs_ite (fun _ => cfs_loadU64 p off) fun _ => cfs_pure 0

theorem cfs_checkOracleFresh {R : UInt64 → Prop} (mData curSlot : UInt64) :
    CpiFreeSpec R 0 (Program.checkOracleFresh mData curSlot) := by
  unfold Program.checkOracleFresh
  exact cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_require _ _

private theorem bool_rec_step_eq {p : Prop} {f : false.Reflects p → SolanaM Unit}
    {t : true.Reflects p → SolanaM Unit} {b : Bool} {hr : b.Reflects p} {s : SvmState} {res : SvmStep Unit}
    (h : Bool.rec (motive := fun x => x.Reflects p → SolanaM Unit) f t b hr s = res) :
    (b = false ∧ ∃ h0, f h0 s = res) ∨ (b = true ∧ ∃ h1, t h1 s = res) := by
  cases b
  · exact Or.inl ⟨rfl, hr, h⟩
  · exact Or.inr ⟨rfl, hr, h⟩

theorem cfs_mulDiv64 {R : UInt64 → Prop} (a b denom : UInt64) : CpiFreeSpec R 8 (mulDiv64 a b denom) := by
  refine ⟨?_, ?_⟩
  · intro h2 s s' r h
    unfold mulDiv64 at h ⊢
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h
    have h1' := cpiFree_require (denom != 0) Err.arithmeticOverflow h2 s s1 () h1
    simp only [Bind.bind, SolanaM.bind, h1']
    by_cases h0 : (a == 0 || b == 0) = true
    · simp only [h0, ↓reduceIte] at k1 ⊢; cases k1; rfl
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at k1 ⊢
      by_cases hfast : (a ||| b) ≤ 0xFFFFFFFF
      · simp only [hfast, ↓reduceIte] at k1 ⊢; cases k1; rfl
      · simp only [hfast, ↓reduceIte] at k1 ⊢
        obtain ⟨outBuf, s2, h2a, k2⟩ := bind_ok_elim k1
        have h2a' := cpiFree_stackAlloc 8 h2 s1 s2 outBuf h2a
        simp only [SolanaM.bind, h2a']
        obtain ⟨⟨⟩, s3, h3, k3⟩ := bind_ok_elim k2
        conv at h3 => lhs; whnf
        rcases bool_rec_step_eq h3 with ⟨hc, _, hF⟩ | ⟨hc, _, hT⟩
        · dsimp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawStoreU64] at hF
          split at hF
          · rename_i _ s3a hReq
            split at hReq
            · rename_i hlt; cases hReq; cases hF
              split
              · rename_i _ s3' hSlow
                conv at hSlow => lhs; whnf
                rcases bool_rec_step_eq hSlow with ⟨_, _, hF'⟩ | ⟨hc', _, _⟩
                · dsimp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, rawStoreU64] at hF'
                  simp only [hlt, ↓reduceIte] at hF'; cases hF'
                  rw [writeU64_with_cpi]; generalize s2.writeU64 outBuf _ = st at k3 ⊢
                  unfold rawLoadU64 at k3 ⊢; cases k3; rfl
                · rw [hc] at hc'; cases hc'
              · rename_i _ _ hSlow
                conv at hSlow => lhs; whnf
                rcases bool_rec_step_eq hSlow with ⟨_, _, hF'⟩ | ⟨hc', _, _⟩
                · dsimp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, rawStoreU64] at hF'
                  simp only [hlt, ↓reduceIte] at hF'; cases hF'
                · rw [hc] at hc'; cases hc'
            · cases hReq
          · cases hF
        · dsimp only [rawStoreU64] at hT; cases hT
          split
          · rename_i _ s3' hSlow
            conv at hSlow => lhs; whnf
            rcases bool_rec_step_eq hSlow with ⟨hc', _, _⟩ | ⟨_, _, hT'⟩
            · rw [hc] at hc'; cases hc'
            · dsimp only [rawStoreU64] at hT'; cases hT'
              rw [writeU64_with_cpi]; generalize s2.writeU64 outBuf _ = st at k3 ⊢
              unfold rawLoadU64 at k3 ⊢; cases k3; rfl
          · rename_i _ _ hSlow
            conv at hSlow => lhs; whnf
            rcases bool_rec_step_eq hSlow with ⟨hc', _, _⟩ | ⟨_, _, hT'⟩
            · rw [hc] at hc'; cases hc'
            · dsimp only [rawStoreU64] at hT'; cases hT'
  · intro s r s' hLo hHi h
    have hCpi := UserSecurity.mulDiv64_cpiEq h
    have ⟨_, _, hSp, hMem⟩ := mulDiv64_ok_spec a b denom r s s' hLo h
    have hSM : STACK_MEM_HI.toNat + 64 ≤ ACC_MEM_LO.toNat := by decide
    have hSub8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
      u64_sub_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hCall : s'.callerProgramId = s.callerProgramId := by
      unfold mulDiv64 at h
      obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h
      unfold SolanaM.require at h1; split at h1
      · cases h1
        split at k1
        · cases k1; rfl
        · split at k1
          · cases k1; rfl
          · obtain ⟨outBuf, s2, h2a, k2⟩ := bind_ok_elim k1
            unfold stackAlloc rawStackAlloc at h2a; cases h2a
            obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2
            unfold rawLoadU64 at k3; cases k3
            conv at h3 => lhs; whnf
            rcases bool_rec_step_eq h3 with ⟨_, _, hF⟩ | ⟨_, _, hT⟩
            · dsimp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawStoreU64] at hF
              split at hF
              · rename_i _ _ hReq; split at hReq
                · cases hReq; cases hF; rfl
                · cases hReq
              · cases hF
            · dsimp only [rawStoreU64] at hT; cases hT; rfl
      · cases h1
    refine ⟨hCpi, hCall, ?_, ?_, fun x hx _ => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩
    · rcases hSp with hEq | hEq <;> rw [hEq] <;> omega
    · rcases hSp with hEq | hEq <;> rw [hEq] <;> omega

theorem cfs_mulDiv64Ceil {R : UInt64 → Prop} (a b denom : UInt64) : CpiFreeSpec R 8 (mulDiv64Ceil a b denom) := by
  unfold mulDiv64Ceil
  exact cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_ite (fun _ => cfs_le (by omega) (cfs_pure 0)) fun _ =>
      cfs_bind_r0 (cfs_mulDiv64 a b denom) fun _ =>
        cfs_ite (fun _ => cfs_ite (fun _ => cfs_pure _) fun _ => cfs_checkedAdd64 _ _)
                (fun _ => cfs_ite (fun _ => cfs_pure _) fun _ => cfs_checkedAdd64 _ _)

theorem cfs_mulDiv64Sat {R : UInt64 → Prop} (a b denom : UInt64) : CpiFreeSpec R 8 (Program.mulDiv64Sat a b denom) := by
  unfold Program.mulDiv64Sat
  exact cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)) fun _ => cfs_mulDiv64 a b denom

theorem cfs_mulDiv64CeilSat {R : UInt64 → Prop} (a b denom : UInt64) : CpiFreeSpec R 8 (Program.mulDiv64CeilSat a b denom) := by
  unfold Program.mulDiv64CeilSat
  exact cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)) fun _ =>
    cfs_bind_r0 (cfs_mulDiv64 a b denom) fun _ =>
      cfs_ite (fun _ => cfs_pure _) fun _ =>
        cfs_ite (fun _ => cfs_ite (fun _ => cfs_pure _) fun _ => cfs_pure _)
                (fun _ => cfs_ite (fun _ => cfs_pure _) fun _ => cfs_pure _)

theorem cfs_computeMarginReq {R : UInt64 → Prop} (eff markP bps : UInt64) :
    CpiFreeSpec R 16 (Program.computeMarginReq eff markP bps) := by
  unfold Program.computeMarginReq
  exact cfs_ite (fun _ => cfs_le (by omega) (cfs_pure 0)) fun _ =>
    cfs_bind (cfs_mulDiv64Ceil eff markP POS_SCALE) fun _ => cfs_mulDiv64Ceil _ bps BPS_DEN

theorem cfs_computeMarginWithFloor {R : UInt64 → Prop} (eff markP bps floor : UInt64) :
    CpiFreeSpec R 16 (Program.computeMarginWithFloor eff markP bps floor) := by
  unfold Program.computeMarginWithFloor
  exact cfs_ite (fun _ => cfs_le (by omega) (cfs_pure 0)) fun _ =>
    cfs_bind_r0 (cfs_computeMarginReq eff markP bps) fun _ => cfs_pure _

theorem cfs_deriveAdlU64 {R : UInt64 → Prop} (oi raw : UInt64) : CpiFreeSpec R 8 (Program.deriveAdlU64 oi raw) := by
  unfold Program.deriveAdlU64
  exact cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)) fun _ => cfs_mulDiv64 ADL_ONE oi raw

theorem cfs_haircutPayoutU64 {R : UInt64 → Prop} (p r t : UInt64) : CpiFreeSpec R 8 (Program.haircutPayoutU64 p r t) := by
  unfold Program.haircutPayoutU64
  exact cfs_ite (fun _ => cfs_le (by omega) (cfs_pure 0)) fun _ => cfs_mulDiv64 p _ t

theorem cfs_proportionalOiForRawU64 {R : UInt64 → Prop} (rc oi raw : UInt64) :
    CpiFreeSpec R 8 (Program.proportionalOiForRawU64 rc oi raw) := by
  unfold Program.proportionalOiForRawU64
  exact cfs_ite (fun _ => cfs_le (by omega) (cfs_pure 0)) fun _ =>
    cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)) fun _ =>
      cfs_bind_r0 (cfs_mulDiv64Ceil rc oi raw) fun _ => cfs_pure _

theorem cfs_legEffectiveQty {R : UInt64 → Prop} (mData lp : Ptr) :
    CpiFreeSpec R 8 (Program.legEffectiveQty mData lp) := by
  unfold Program.legEffectiveQty
  exact cfs_bind0 (cfs_loadU8 lp _) fun _ => cfs_bind0 (cfs_loadU64 lp _) fun _ =>
    cfs_ite (fun _ => cfs_le (by omega) (cfs_pure 0)) fun _ =>
      cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_mulDiv64 _ _ _

theorem cfs_findLegLoop {R : UInt64 → Prop} (pflData mid : UInt64) :
    ∀ (k : Nat) (idx : UInt64), (MAX_LEGS - idx).toNat = k →
      CpiFreeSpec R 0 (Program.findLegLoop pflData mid idx) := by
  intro k
  induction k with
  | zero =>
    intro idx hk; unfold Program.findLegLoop
    by_cases hge : idx >= MAX_LEGS
    · simp only [hge, ↓reduceDIte]; exact cfs_pure MAX_LEGS
    · exfalso; have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
      rw [u64_sub_toNat_noWrap (by omega)] at hk; omega
  | succ k ih =>
    intro idx hk; unfold Program.findLegLoop
    by_cases hge : idx >= MAX_LEGS
    · simp only [hge, ↓reduceDIte]; exact cfs_pure MAX_LEGS
    · simp only [hge, ↓reduceDIte]
      have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
      have hmax : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
      have hadd : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_noWrap (by omega)
      have hk' : (MAX_LEGS - (idx + 1)).toNat = k := by
        rw [u64_sub_toNat_noWrap (by omega)] at hk
        rw [u64_sub_toNat_noWrap (by rw [hadd]; omega), hadd]; omega
      exact cfs_bind0 (cfs_loadU8 _ _) fun _ =>
        cfs_ite (fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
          cfs_ite (fun _ => cfs_pure idx) fun _ => ih (idx + 1) hk')
          fun _ => ih (idx + 1) hk'

theorem cfs_findEmptySlotLoop {R : UInt64 → Prop} (pflData : UInt64) :
    ∀ (k : Nat) (idx : UInt64), (MAX_LEGS - idx).toNat = k →
      CpiFreeSpec R 0 (Program.findEmptySlotLoop pflData idx) := by
  intro k
  induction k with
  | zero =>
    intro idx hk; unfold Program.findEmptySlotLoop
    by_cases hge : idx >= MAX_LEGS
    · simp only [hge, ↓reduceDIte]; exact cfs_pure MAX_LEGS
    · exfalso; have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
      rw [u64_sub_toNat_noWrap (by omega)] at hk; omega
  | succ k ih =>
    intro idx hk; unfold Program.findEmptySlotLoop
    by_cases hge : idx >= MAX_LEGS
    · simp only [hge, ↓reduceDIte]; exact cfs_pure MAX_LEGS
    · simp only [hge, ↓reduceDIte]
      have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
      have hmax : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
      have hadd : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_noWrap (by omega)
      have hk' : (MAX_LEGS - (idx + 1)).toNat = k := by
        rw [u64_sub_toNat_noWrap (by omega)] at hk
        rw [u64_sub_toNat_noWrap (by rw [hadd]; omega), hadd]; omega
      exact cfs_bind0 (cfs_loadU8 _ _) fun _ => cfs_ite (fun _ => cfs_pure idx) fun _ => ih (idx + 1) hk'

theorem cfs_findMktInArrLoop {R : UInt64 → Prop} (mktArr lpKey count : UInt64) :
    ∀ (k : Nat) (i : UInt64), count.toNat - i.toNat = k →
      CpiFreeSpec R 0 (Program.findMktInArrLoop mktArr lpKey i count) := by
  intro k
  induction k with
  | zero =>
    intro i hk; unfold Program.findMktInArrLoop
    by_cases hlt : i < count
    · exfalso; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    · simp only [hlt, ↓reduceDIte]; exact cfs_pure 0
  | succ k ih =>
    intro i hk; unfold Program.findMktInArrLoop
    by_cases hlt : i < count
    · simp only [hlt, ↓reduceDIte]
      have hltN := UInt64.lt_iff_toNat_lt.mp hlt
      have hadd : (i + 1).toNat = i.toNat + 1 :=
        u64_add_toNat_noWrap (by have := count.toNat_lt; have : (1 : UInt64).toNat = 1 := rfl; omega)
      exact cfs_bind0 (cfs_loadU64 mktArr _) fun m =>
        cfs_bind0 (cfs_pubkeyEq (AccountView.keyPtr m) lpKey) fun _ =>
          cfs_ite (fun _ => cfs_pure m) fun _ => ih (i + 1) (by rw [hadd]; omega)
    · simp only [hlt, ↓reduceDIte]; exact cfs_pure 0

theorem cfs_findMktInTrailLoop {R : UInt64 → Prop} (lpKey : UInt64) :
    ∀ (k : Nat) (cur rem : UInt64), rem.toNat = k →
      CpiFreeSpec R 0 (Program.findMktInTrailLoop cur lpKey rem) := by
  intro k
  induction k with
  | zero =>
    intro cur rem hk; unfold Program.findMktInTrailLoop
    by_cases hgt : rem > 0
    · exfalso; have := UInt64.lt_iff_toNat_lt.mp hgt; have : (0 : UInt64).toNat = 0 := rfl; omega
    · simp only [hgt, ↓reduceDIte]; exact cfs_pure 0
  | succ k ih =>
    intro cur rem hk; unfold Program.findMktInTrailLoop
    by_cases hgt : rem > 0
    · simp only [hgt, ↓reduceDIte]
      have hSub1 : (rem - 1).toNat = k := by
        rw [u64_sub_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)]; have : (1 : UInt64).toNat = 1 := rfl; omega
      exact cfs_bind0 (cfs_rawLoadU8 cur) fun _ =>
        cfs_ite (fun _ => cfs_bind0 (cfs_pubkeyEq _ lpKey) fun _ =>
          cfs_ite (fun _ => cfs_pure cur) fun _ => cfs_bind0 (cfs_nextCursor cur) fun nxt => ih nxt (rem - 1) hSub1)
          fun _ => cfs_bind0 (cfs_nextCursor cur) fun nxt => ih nxt (rem - 1) hSub1
    · simp only [hgt, ↓reduceDIte]; exact cfs_pure 0

theorem cfs_verifyLegFreshAgainstMkt {R : UInt64 → Prop}
    (pflData lp mkt progId curSlot : UInt64) (requireLocked : Bool) :
    CpiFreeSpec R 24 (Program.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot requireLocked) := by
  unfold Program.verifyLegFreshAgainstMkt
  refine cfs_bind0 (cfs_requireKeyEq _ _ _) fun _ =>
    cfs_bind0 (cfs_dataLen mkt) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_bind0 (cfs_loadU32 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_bind0 (cfs_loadU8 lp _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
    cfs_bind0 (cfs_loadU64 lp _) fun _ => cfs_bind0 (cfs_loadU8 lp _) fun _ =>
    cfs_ite (fun _ => ?_) (fun _ => ?_)
  · refine cfs_bind0 (cfs_require _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_bind0 (cfs_loadU8 lp _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
      cfs_bind0 (cfs_loadU64 lp _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_bind (cfs_mulDiv64 _ _ _) fun _ =>
      cfs_bind_r0 (cfs_computeMarginWithFloor _ _ _ _) fun _ =>
      cfs_bind0 (cfs_loadU64 lp _) fun _ => cfs_require _ _
  · refine cfs_le (by omega) (cfs_bind0 (cfs_require _ _) fun _ => cfs_bind0 (cfs_loadU64 lp _) fun _ =>
      cfs_bind_r0 (cfs_mulDiv64CeilSat _ _ _) fun _ =>
      cfs_bind0 (cfs_loadU64 lp _) fun _ => cfs_bind0 (cfs_loadU64 pflData _) fun _ =>
      cfs_bind0 (cfs_checkedAdd64 _ _) fun _ =>
      cfs_bind0 (cfs_loadU64 lp _) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => cfs_require _ _)

theorem cfs_verifyLegMktFresh {R : UInt64 → Prop}
    (pflData lp freshCtx curSlot : UInt64) (requireLocked : Bool) :
    CpiFreeSpec R 24 (Program.verifyLegMktFresh pflData lp freshCtx curSlot requireLocked) := by
  unfold Program.verifyLegMktFresh
  refine cfs_bind0 (cfs_loadU64 freshCtx 0) fun _ =>
    cfs_bind0 (cfs_loadU64 freshCtx 8) fun _ =>
    cfs_bind0 (cfs_loadU64 freshCtx 16) fun nArr =>
    cfs_bind0 (cfs_loadU64 freshCtx 24) fun trailStart =>
    cfs_bind0 (cfs_loadU64 freshCtx 32) fun trailCnt =>
    cfs_have (cfs_jp1 (d2 := 24) (fun _ =>
      cfs_jp1 (d2 := 24) (fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
        cfs_verifyLegFreshAgainstMkt pflData lp _ _ curSlot requireLocked) fun _ hjp2 =>
      cfs_ite (fun _ => cfs_bind0 (cfs_pure _) hjp2) fun _ =>
        cfs_ite (fun _ => cfs_bind0 (cfs_findMktInTrailLoop _ trailCnt.toNat trailStart trailCnt rfl) hjp2)
          fun _ => cfs_bind0 (cfs_pure 0) hjp2) fun _ hjp1 =>
      cfs_ite (fun _ => cfs_bind0 (cfs_findMktInArrLoop _ _ nArr (nArr.toNat - 0) 0 rfl) hjp1)
        fun _ => cfs_bind0 (cfs_pure 0) hjp1)

theorem cfs_checkAllLegsFreshLoop {R : UInt64 → Prop}
    (pflData freshCtx curSlot : UInt64) (requireLocked : Bool) :
    ∀ (k : Nat) (idx : UInt64), (MAX_LEGS - idx).toNat = k →
      CpiFreeSpec R (k * 24) (Program.checkAllLegsFreshLoop pflData freshCtx curSlot idx requireLocked) := by
  intro k
  induction k with
  | zero =>
    intro idx hk; unfold Program.checkAllLegsFreshLoop
    by_cases hge : idx >= MAX_LEGS
    · simp only [hge, ↓reduceDIte]; exact cfs_pure ()
    · exfalso; have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
      rw [u64_sub_toNat_noWrap (by omega)] at hk; omega
  | succ k ih =>
    intro idx hk; unfold Program.checkAllLegsFreshLoop
    by_cases hge : idx >= MAX_LEGS
    · simp only [hge, ↓reduceDIte]; exact cfs_le (by omega) (cfs_pure ())
    · simp only [hge, ↓reduceDIte]
      have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
      have hmax : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
      have hadd : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_noWrap (by omega)
      have hk' : (MAX_LEGS - (idx + 1)).toNat = k := by
        rw [u64_sub_toNat_noWrap (by omega)] at hk
        rw [u64_sub_toNat_noWrap (by rw [hadd]; omega), hadd]; omega
      refine cfs_have (cfs_bind0 (cfs_loadU8 _ _) fun _ =>
        cfs_ite (fun _ =>
          cfs_bind0 (cfs_loadU8 _ _) fun _ =>
          cfs_ite (fun _ =>
            cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
            cfs_ite (fun _ =>
              cfs_bind0 (cfs_loadU8 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
              cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
              cfs_ite (fun _ => cfs_bind_le (d1 := 24) (d2 := k * 24) (by omega)
                (cfs_verifyLegMktFresh pflData _ freshCtx curSlot requireLocked) fun _ => ih (idx + 1) hk')
                fun _ => cfs_le (by omega) (ih (idx + 1) hk'))
              fun _ =>
                cfs_ite (fun _ => cfs_bind_le (d1 := 24) (d2 := k * 24) (by omega)
                  (cfs_verifyLegMktFresh pflData _ freshCtx curSlot requireLocked) fun _ => ih (idx + 1) hk')
                  fun _ => cfs_le (by omega) (ih (idx + 1) hk'))
            fun _ => cfs_le (by omega) (ih (idx + 1) hk'))
          fun _ => cfs_le (by omega) (ih (idx + 1) hk'))

theorem cfs_requirePortfolioIm {R : UInt64 → Prop} (pflData freshCtx curSlot : UInt64) :
    CpiFreeSpec R 192 (Program.requirePortfolioIm pflData freshCtx curSlot) := by
  unfold Program.requirePortfolioIm
  exact cfs_bind_r0 (cfs_checkAllLegsFreshLoop pflData freshCtx curSlot true 8 0 (by decide)) fun _ =>
    cfs_bind0 (cfs_loadU64 pflData _) fun _ => cfs_bind0 (cfs_loadU64 pflData _) fun _ =>
    cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => cfs_bind0 (cfs_loadU64 pflData _) fun _ => cfs_require _ _

private theorem legPtrAt_in_pfl {pflData idx : Ptr}
    (hNW : pflData.toNat + PflOff.size.toNat < 2 ^ 64) (hIdx : idx.toNat < MAX_LEGS.toNat) :
    (Program.legPtrAt pflData idx).toNat = pflData.toNat + PflOff.headerSize.toNat + idx.toNat * PflOff.legStride.toNat ∧
    (Program.legPtrAt pflData idx).toNat + PflOff.legStride.toNat ≤ pflData.toNat + PflOff.size.toNat ∧
    (∀ x, inSpanNat (Program.legPtrAt pflData idx) PflOff.legStride.toNat x → inSpanNat pflData PflOff.size.toNat x) := by
  have hM : MAX_LEGS.toNat = 8 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl
  have hS : PflOff.legStride.toNat = 104 := rfl; have hSz : PflOff.size.toNat = 976 := rfl
  have hMul : (idx * PflOff.legStride).toNat = idx.toNat * 104 := by
    rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
  have h1 : (pflData + PflOff.headerSize).toNat = pflData.toNat + 144 := u64_add_toNat_noWrap (by omega)
  have h2 : (Program.legPtrAt pflData idx).toNat = pflData.toNat + 144 + idx.toNat * 104 := by
    unfold Program.legPtrAt; rw [u64_add_toNat_noWrap (by rw [h1, hMul]; omega), h1, hMul]
  refine ⟨by rw [hH, hS]; exact h2, by rw [hS, hSz, h2]; omega, fun x hx => ?_⟩
  unfold inSpanNat at hx ⊢; rw [hS, h2] at hx; rw [hSz]; exact ⟨by omega, by omega⟩

theorem cfs_findOrAllocLegSlot_in {R : UInt64 → Prop} {pflData mktKey mid : Ptr}
    (hNW : pflData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hPfl : ∀ x, inSpanNat pflData PflOff.size.toNat x → R x) :
    CpiFreeSpec R 0 (Program.findOrAllocLegSlot pflData mktKey mid) := by
  unfold Program.findOrAllocLegSlot
  refine cfs_bind0 (cfs_findLegLoop pflData mid 8 0 (by decide)) fun existing =>
    cfs_ite (fun _ => cfs_bind0 (cfs_requireKeyEq _ _ _) fun _ => cfs_pure existing) fun _ =>
      cfs_bind0 (cfs_loadU8 pflData _) fun _ =>
      cfs_bind0 (cfs_findEmptySlotLoop pflData 8 0 (by decide)) fun empty =>
      cfs_require_bind _ _ fun hLtB => ?_
  have hLt : empty.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtB)
  have ⟨_, hEnd, hLegIn⟩ := legPtrAt_in_pfl hNW hLt
  have hLegR : ∀ x, inSpanNat (Program.legPtrAt pflData empty) PflOff.legStride.toNat x → R x :=
    fun x hx => hPfl x (hLegIn x hx)
  have hLegNW : (Program.legPtrAt pflData empty).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by omega
  exact cfs_have (cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_pubkeyCopy_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_storeU8_in (sz := PflOff.size.toNat) (Nat.le_of_lt hNW) (by decide) hPfl) fun _ => cfs_pure empty)

theorem cfs_freeLegIfEmpty_in {R : UInt64 → Prop} {pflData slotIdx : Ptr}
    (hNW : pflData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hPfl : ∀ x, inSpanNat pflData PflOff.size.toNat x → R x) :
    CpiFreeSpec R 0 (Program.freeLegIfEmpty pflData slotIdx) := by
  have ⟨_, hEnd, hLegIn⟩ := legPtrAt_in_pfl hNW hIdx
  have hLegR : ∀ x, inSpanNat (Program.legPtrAt pflData slotIdx) PflOff.legStride.toNat x → R x :=
    fun x hx => hPfl x (hLegIn x hx)
  have hLegNW : (Program.legPtrAt pflData slotIdx).toNat + PflOff.legStride.toNat < 2 ^ 64 := by omega
  unfold Program.freeLegIfEmpty
  exact cfs_have (cfs_bind0 (cfs_loadU8 _ _) fun _ =>
    cfs_ite (fun _ =>
      cfs_bind0 (cfs_loadU8 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_ite (fun _ =>
        cfs_bind0 (cfs_zeroWordsLoop_in hLegNW hLegR 13 0 (PflOff.legStride >>> 3) (by decide) (by decide)) fun _ =>
        cfs_bind0 (cfs_loadU8 pflData _) fun _ =>
        cfs_have (cfs_storeU8_in (sz := PflOff.size.toNat) (Nat.le_of_lt hNW) (by decide) hPfl)) fun _ => cfs_pure ())
      fun _ => cfs_pure ())

theorem cfs_syncLegMargins_in {R : UInt64 → Prop} {mData pflData slotIdx curSlot : Ptr}
    (hNW : pflData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hPfl : ∀ x, inSpanNat pflData PflOff.size.toNat x → R x) :
    CpiFreeSpec R 40 (Program.syncLegMargins mData pflData slotIdx curSlot) := by
  have ⟨_, hEnd, hLegIn⟩ := legPtrAt_in_pfl hNW hIdx
  have hLegR : ∀ x, inSpanNat (Program.legPtrAt pflData slotIdx) PflOff.legStride.toNat x → R x :=
    fun x hx => hPfl x (hLegIn x hx)
  have hLegNW : (Program.legPtrAt pflData slotIdx).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by omega
  unfold Program.syncLegMargins
  refine cfs_have (cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
    cfs_bind_le (d1 := 8) (d2 := 32) (by omega) (cfs_legEffectiveQty mData _) fun _ =>
    cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
    cfs_bind0 (cfs_loadU64 mData _) fun _ =>
    cfs_bind_le (d1 := 16) (d2 := 16) (by omega) (cfs_computeMarginWithFloor _ _ _ _) fun _ =>
    cfs_bind0 (cfs_loadU64 mData _) fun _ =>
    cfs_bind_r0 (cfs_computeMarginWithFloor _ _ _ _) fun _ =>
    cfs_bind0 (cfs_loadU64 pflData _) fun _ => cfs_bind0 (cfs_loadU64 pflData _) fun _ =>
    cfs_have (cfs_have (cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.size.toNat) (Nat.le_of_lt hNW) (by decide) hPfl) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.size.toNat) (Nat.le_of_lt hNW) (by decide) hPfl) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_loadU64 mData _) fun _ =>
    cfs_have (cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ =>
    cfs_ite (fun _ =>
      cfs_have (cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := PflOff.size.toNat) (Nat.le_of_lt hNW) (by decide) hPfl) fun _ =>
      cfs_addU64At_in (sz := PflOff.size.toNat) (Nat.le_of_lt hNW) (by decide) hPfl))
      fun _ => cfs_ite (fun _ =>
        cfs_have (cfs_bind0 (cfs_loadU64 pflData _) fun _ =>
        cfs_have (cfs_ite (fun _ =>
          cfs_bind0 (cfs_storeU64_in (sz := PflOff.size.toNat) (Nat.le_of_lt hNW) (by decide) hPfl) fun _ =>
          cfs_bind0 (cfs_addU64At_in (sz := PflOff.size.toNat) (Nat.le_of_lt hNW) (by decide) hPfl) fun _ =>
          cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR)
          fun _ => cfs_pure ())))
        fun _ => cfs_pure ()))))

theorem cfs_creditMarketFromLoser_in {R : UInt64 → Prop} {dData mData capDeb : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + 352 ≤ 2 ^ 64)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData 352 x → R x) :
    CpiFreeSpec R 0 (Program.creditMarketFromLoser dData mData capDeb) := by
  unfold Program.creditMarketFromLoser
  exact cfs_bind0 (cfs_loadU64 mData _) fun _ =>
    cfs_have (cfs_jp1 (d2 := 0) (fun _ => cfs_have (cfs_ite (fun _ =>
      cfs_bind0 (cfs_addU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ =>
      cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ => cfs_pure ())) fun _ hjp =>
    cfs_ite (fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ =>
      cfs_bind0 (cfs_addU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ =>
      cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) hjp)
      fun _ => hjp ())

theorem cfs_realizeFrontedPnl_in {R : UInt64 → Prop} {dData mData fData posPnl rPool totPnl availIns : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + 352 ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData 352 x → R x)
    (hPfl : ∀ x, inSpanNat fData PflOff.size.toNat x → R x) :
    CpiFreeSpec R 0 (Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns) := by
  unfold Program.realizeFrontedPnl
  refine cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => cfs_ite (fun _ => ?_) (fun _ => cfs_pure posPnl)
  exact cfs_have (cfs_have (cfs_jp1 (d2 := 0) (fun _ =>
    cfs_jp1 (d2 := 0) (fun _ =>
      cfs_bind0 (cfs_addU64At_in (sz := PflOff.size.toNat) hPNW (by decide) hPfl) fun _ =>
      cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ => cfs_pure 0) fun _ hjp2 =>
    cfs_ite (fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
      cfs_bind0 (cfs_addU64At_in (sz := 352) hMNW (by decide) hMkt) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
    cfs_ite (fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) hjp1) fun _ => hjp1 ()))

theorem cfs_realizeWinnerPnl_in {R : UInt64 → Prop} {dData mData fData posPnl curSlot : Ptr} (forceHaircut : Bool)
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + 352 ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData 352 x → R x)
    (hPfl : ∀ x, inSpanNat fData PflOff.size.toNat x → R x) :
    CpiFreeSpec R 8 (Program.realizeWinnerPnl dData mData fData posPnl curSlot forceHaircut) := by
  unfold Program.realizeWinnerPnl
  refine cfs_ite (fun _ => cfs_le (by omega) (cfs_pure 0)) fun _ =>
    cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
    cfs_bind0 (cfs_loadU8 mData _) fun _ => cfs_ite (fun _ => ?_) (fun _ => ?_)
  · refine cfs_bind0 (cfs_loadU64 mData _) fun _ =>
      cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_have (
      cfs_ite (fun _ => cfs_le (by omega) (cfs_pure posPnl)) fun _ =>
        cfs_bind_r0 (cfs_haircutPayoutU64 _ _ _) fun _ =>
        cfs_jp1 (d2 := 0) (fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ =>
          cfs_bind0 (cfs_loadU64 mData _) fun _ =>
          cfs_jp1 (d2 := 0) (fun _ => cfs_pure 0) fun _ hjp2 =>
            cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in (sz := 352) hMNW (by decide) hMkt) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
        cfs_ite (fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
          cfs_bind0 (cfs_addU64At_in (sz := PflOff.size.toNat) hPNW (by decide) hPfl) fun _ =>
          cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) hjp1) fun _ => hjp1 ())
  · refine cfs_ite (fun _ => ?_) (fun _ => ?_)
    · exact cfs_bind_r0 (cfs_haircutPayoutU64 _ _ _) fun _ =>
        cfs_jp1 (d2 := 0) (fun _ => cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ => cfs_pure 0) fun _ hjp1 =>
        cfs_ite (fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
          cfs_bind0 (cfs_addU64At_in (sz := PflOff.size.toNat) hPNW (by decide) hPfl) fun _ =>
          cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) hjp1) fun _ => hjp1 ()
    · exact cfs_bind0 (cfs_loadU16 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
        cfs_have (cfs_bind0 (cfs_loadU8 mData _) fun _ =>
        cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
        cfs_ite (fun _ =>
          cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
          cfs_bind0 (cfs_checkedAdd64 _ _) fun _ =>
          cfs_jp1 (d2 := 0) (fun _ => cfs_have (cfs_realizeFrontedPnl_in hDNW hMNW hPNW hDex hMkt hPfl)) fun _ hjp =>
          cfs_ite (fun _ => cfs_le (by omega) (cfs_bind0 (cfs_pure _) hjp)) fun _ =>
            cfs_bind_r0 (cfs_mulDiv64 _ _ _) hjp)
          fun _ => cfs_le (by omega) (cfs_pure posPnl))

theorem cfs_writeOffShortfall_in {R : UInt64 → Prop} {mData sf : Ptr} (allowBankrupt : Bool)
    (hMNW : mData.toNat + 352 ≤ 2 ^ 64)
    (hMkt : ∀ x, inSpanNat mData 352 x → R x) :
    CpiFreeSpec R 0 (Program.writeOffShortfall mData sf allowBankrupt) := by
  unfold Program.writeOffShortfall
  exact cfs_ite (fun _ => cfs_pure 0) fun _ =>
    cfs_jp1 (d2 := 0) (fun _ =>
      cfs_bind0 (cfs_loadU64 mData _) fun _ =>
      cfs_have (cfs_jp1 (d2 := 0) (fun _ =>
        cfs_have (cfs_jp1 (d2 := 0) (fun _ => cfs_pure _) fun _ hjp3 =>
          cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in (sz := 352) hMNW (by decide) hMkt) hjp3) fun _ => hjp3 ())) fun _ hjp2 =>
        cfs_ite (fun _ => cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) hjp2) fun _ => hjp2 ())) fun _ hjp1 =>
    cfs_ite (fun _ => cfs_bind0 (cfs_fail _) hjp1) fun _ => hjp1 ()

theorem cfs_creditSatGain_in {R : UInt64 → Prop} {mData posPnl rawGain : Ptr}
    (hMNW : mData.toNat + 352 ≤ 2 ^ 64)
    (hMkt : ∀ x, inSpanNat mData 352 x → R x) :
    CpiFreeSpec R 0 (Program.creditSatGain mData posPnl rawGain) := by
  unfold Program.creditSatGain
  exact cfs_bind0 (cfs_loadU64 mData _) fun _ =>
    cfs_have (cfs_bind0 (cfs_storeU64_in (sz := 352) hMNW (by decide) hMkt) fun _ => cfs_pure _)

theorem cfs_settleFirewallLoss_in {R : UInt64 → Prop} {dData mData fData slotIdx posPnl loss : Ptr}
    (allowBankrupt : Bool)
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + 352 ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData 352 x → R x)
    (hPfl : ∀ x, inSpanNat fData PflOff.size.toNat x → R x) :
    CpiFreeSpec R 0 (Program.settleFirewallLoss dData mData fData (Program.legPtrAt fData slotIdx) posPnl loss allowBankrupt) := by
  have ⟨_, hEnd, hLegIn⟩ := legPtrAt_in_pfl hPNW hIdx
  have hLegR : ∀ x, inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x → R x :=
    fun x hx => hPfl x (hLegIn x hx)
  have hLegNW : (Program.legPtrAt fData slotIdx).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by omega
  unfold Program.settleFirewallLoss
  exact cfs_have (cfs_have (cfs_jp1 (d2 := 0) (fun _ =>
    cfs_have (cfs_bind0 (cfs_loadU64 fData _) fun _ =>
    cfs_have (cfs_jp1 (d2 := 0) (fun _ =>
      cfs_have (cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_have (cfs_jp1 (d2 := 0) (fun _ =>
        cfs_bind0 (cfs_writeOffShortfall_in allowBankrupt hMNW hMkt) fun _ =>
        cfs_have (cfs_jp1 (d2 := 0) (fun _ => cfs_pure _) fun _ hjp4 =>
          cfs_ite (fun _ =>
            cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
            cfs_bind0 (cfs_creditMarketFromLoser_in hDNW hMNW hDex hMkt) hjp4) fun _ => hjp4 ())) fun _ hjp3 =>
        cfs_ite (fun _ =>
          cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR) fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) hPfl) hjp3) fun _ => hjp3 ()))) fun _ hjp2 =>
      cfs_ite (fun _ =>
        cfs_bind0 (cfs_storeU64_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) hPfl) hjp2) fun _ => hjp2 ()))) fun _ hjp1 =>
    cfs_ite (fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) hjp1) fun _ => hjp1 ()))

theorem cfs_settleAndRefreshLeg_in {R : UInt64 → Prop} {dData mData fData slotIdx curSlot : Ptr}
    (forceHaircut allowBankrupt : Bool)
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + 352 ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData 352 x → R x)
    (hPfl : ∀ x, inSpanNat fData PflOff.size.toNat x → R x) :
    CpiFreeSpec R 56 (Program.settleAndRefreshLeg dData mData fData slotIdx curSlot forceHaircut allowBankrupt) := by
  have ⟨_, hEnd, hLegIn⟩ := legPtrAt_in_pfl hPNW hIdx
  have hLegR : ∀ x, inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x → R x :=
    fun x hx => hPfl x (hLegIn x hx)
  have hLegNW : (Program.legPtrAt fData slotIdx).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by omega
  unfold Program.settleAndRefreshLeg
  apply cfs_have
  apply cfs_bind0 (cfs_loadU8 _ _); intro side
  apply cfs_bind0 (cfs_loadU64 _ _); intro rawB
  apply cfs_bind0 (cfs_loadU64 _ _); intro posPnl0
  have hTail : ∀ (p sf : UInt64), CpiFreeSpec R 48 (do
      let __x ← Program.realizeWinnerPnl dData mData fData p curSlot forceHaircut
      have posPnl : UInt64 := __x
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl posPnl
      Program.syncLegMargins mData fData slotIdx curSlot
      pure sf) := by
    intro p sf
    apply cfs_bind_le (d1 := 8) (d2 := 40) (by omega)
      (cfs_realizeWinnerPnl_in forceHaircut hDNW hMNW (Nat.le_of_lt hPNW) hDex hMkt hPfl)
    intro p'
    apply cfs_have
    apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR); intro _
    apply cfs_bind_r0 (cfs_syncLegMargins_in hPNW hIdx hPfl); intro _
    exact cfs_pure sf
  apply cfs_have
  apply cfs_ite
  · intro _
    apply cfs_bind0 (cfs_loadU64 mData _); intro kSide
    apply cfs_bind0 (cfs_loadU64 _ _); intro entryK
    have hInner : ∀ (p sf : UInt64), CpiFreeSpec R 48 (do
        let __r ← storeU64 (Program.legPtrAt fData slotIdx) LegOff.entryK kSide
        (fun __r posPnl shortfall => do
          let __x ← Program.realizeWinnerPnl dData mData fData posPnl curSlot forceHaircut
          have posPnl : UInt64 := __x
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl posPnl
          Program.syncLegMargins mData fData slotIdx curSlot
          pure shortfall) __r p sf) := by
      intro p sf
      apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLegR); intro _
      exact hTail p sf
    apply cfs_have
    apply cfs_ite
    · intro _
      apply cfs_bind_le (d1 := 8) (d2 := 48) (by omega) (cfs_mulDiv64Sat _ _ _); intro _
      apply cfs_bind0 (cfs_creditSatGain_in hMNW hMkt); intro p'
      apply cfs_have
      exact hInner p' 0
    · intro _
      apply cfs_ite
      · intro _
        apply cfs_bind_le (d1 := 8) (d2 := 48) (by omega) (cfs_mulDiv64CeilSat _ _ _); intro _
        apply cfs_bind0 (cfs_loadU64 mData _); intro _
        apply cfs_bind0 (cfs_settleFirewallLoss_in allowBankrupt hDNW hMNW hPNW hIdx hDex hMkt hPfl); intro pr
        apply cfs_bind0 (cfs_loadU64 mData _); intro _
        apply cfs_have
        apply cfs_ite
        · intro _
          apply cfs_bind0 (cfs_storeU64_in (base := mData) (off := MktOff.lastRampSlot) (sz := 352) hMNW (by decide) hMkt); intro _
          apply cfs_have; apply cfs_have; exact hInner pr.1 pr.2
        · intro _
          apply cfs_have; apply cfs_have; exact hInner pr.1 pr.2
      · intro _; exact cfs_le (by omega) (hInner posPnl0 0)
  · intro _; exact cfs_le (by omega) (hTail posPnl0 0)

end Percolator.Verify.ChainOpSwap
