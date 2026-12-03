/-
  Percolator.Verify.ChainOp12Swap
  **CPI-Handler Swap & General `defaultCpiHandler` Frame Spec for Op 12 (`handleLiquidate`)**:
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainOpSplSwaps

namespace Percolator.Verify.ChainOp12Swap

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify Percolator Percolator.Program Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainDispatch Percolator.Verify.ChainSplCpi
open Percolator.Verify.ChainSplLaws Percolator.Verify.ChainOpSwap Percolator.Verify.ChainOpFrames Percolator.Verify.ChainOpSplSwaps

private abbrev R12Span (dex mkt pfl : AccountView) (x : UInt64) : Prop :=
  inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr mkt) 352 x ∨ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x
private abbrev SlotDisj (s : SvmState) (input : Ptr) : Prop :=
  ∀ n' acc0 ix' progId', parseIxOnly input s = .ok (n', acc0, ix', progId') s →
    ∀ a b, UserSecurity.AccInTx n' acc0 s a → UserSecurity.AccInTx n' acc0 s b → s.mem b = ABI.nonDupMarker → a ≠ b →
      ACC_MEM_LO.toNat ≤ a.toNat ∧ (a.toNat < b.toNat ∨ b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ a.toNat)
private abbrev Rep (s s' : SvmState) (Q : UserSecurity.CpiHandler → Prop) (m : SolanaM Unit) : Prop :=
  ∀ h2, m { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } → Q h2

private theorem cfs_bind' {R : UInt64 → Prop} {d d1 : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiFreeSpec R d1 m) (hd : d1 ≤ d) (hf : ∀ a, CpiFreeSpec R (d - d1) (f a)) : CpiFreeSpec R d (m >>= f) := cfs_bind_le (by omega) hm hf
private theorem use_cfs {R : UInt64 → Prop} {d : Nat} {m : SolanaM Unit} {s s' : SvmState}
    (hLo : d ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hOk : m s = .ok () s') (hc : CpiFreeSpec R d m) :
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = s.mem x) ∧
    (∀ h2, m { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := ⟨(hc.2 s () s' hLo hHi hOk).2.2.2.2, fun h2 => hc.1 h2 s s' () hOk⟩
private theorem cfs_findOrAllocLegSlot_bind {R : UInt64 → Prop} {d : Nat} {α : Type} {pflData mktKey mid : UInt64}
    (hNW : pflData.toNat + PflOff.size.toNat < 2 ^ 64) (hIn : ∀ x, inSpanNat pflData PflOff.size.toNat x → R x)
    {f : UInt64 → SolanaM α} (hf : ∀ sl, sl.toNat < MAX_LEGS.toNat → CpiFreeSpec R d (f sl)) :
    CpiFreeSpec R d (Program.findOrAllocLegSlot pflData mktKey mid >>= f) := by
  have hC := cfs_findOrAllocLegSlot_in (R := R) (pflData := pflData) (mktKey := mktKey) (mid := mid) hNW hIn
  refine ⟨fun h2 s s' b hOk => by obtain ⟨sl, s1, h1, h2'⟩ := bind_ok_elim hOk; exact bind_ok_intro (hC.1 h2 s s1 sl h1) ((hf sl (findOrAllocLegSlot_lt_max h1)).1 h2 s1 s' b h2'),
    fun s b s' hLo hHi hOk => by
      obtain ⟨sl, s1, h1, h2'⟩ := bind_ok_elim hOk; have ⟨hC1, hP1, hLe1, hDr1, hM1⟩ := hC.2 s sl s1 (Nat.zero_le _) hHi h1
      have ⟨hC2, hP2, hLe2, hDr2, hM2⟩ := (hf sl (findOrAllocLegSlot_lt_max h1)).2 s1 b s' (by omega) (Nat.le_trans hLe1 hHi) h2'
      exact ⟨hC2.trans hC1, hP2.trans hP1, Nat.le_trans hLe2 hLe1, by omega, fun x hx hNR => (hM2 x hx hNR).trans (hM1 x hx hNR)⟩⟩
private theorem cfs_ite_1jp {R : UInt64 → Prop} {d : Nat} {α : Type} {c : Prop} [Decidable c] {m1 : SolanaM Unit} {jp : Unit → SolanaM α}
    (h1 : CpiFreeSpec R 0 m1) (hjp : ∀ u, CpiFreeSpec R d (jp u)) : CpiFreeSpec R d (if c then (m1 >>= jp) else jp ()) :=
  cfs_ite (fun _ => cfs_bind0 h1 hjp) (fun _ => hjp ())
private theorem cfs_ite_2jp {R : UInt64 → Prop} {d : Nat} {α : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM Unit} {jp : Unit → SolanaM α}
    (h1 : CpiFreeSpec R 0 m1) (h2 : CpiFreeSpec R 0 m2) (hjp : ∀ u, CpiFreeSpec R d (jp u)) :
    CpiFreeSpec R d (if c then (m1 >>= fun _ => m2 >>= jp) else jp ()) := cfs_ite (fun _ => cfs_bind0 h1 fun _ => cfs_bind0 h2 hjp) (fun _ => hjp ())
private theorem cfs_ite_4jp {R : UInt64 → Prop} {d : Nat} {α β : Type} {c : Prop} [Decidable c]
    {m1 : SolanaM Unit} {m2 : SolanaM β} {m3 : β → SolanaM Unit} {m4 : SolanaM Unit} {jp : Unit → SolanaM α}
    (h1 : CpiFreeSpec R 0 m1) (h2 : CpiFreeSpec R 0 m2) (h3 : ∀ b, CpiFreeSpec R 0 (m3 b)) (h4 : CpiFreeSpec R 0 m4) (hjp : ∀ u, CpiFreeSpec R d (jp u)) :
    CpiFreeSpec R d (if c then (m1 >>= fun _ => m2 >>= fun b => m3 b >>= fun _ => m4 >>= jp) else jp ()) :=
  cfs_ite (fun _ => cfs_bind0 h1 fun _ => cfs_bind0 h2 fun b => cfs_bind0 (h3 b) fun _ => cfs_bind0 h4 hjp) (fun _ => hjp ())

private def PeelsTo (R : UInt64 → Prop) (d : Nat) {α : Type} (m : SolanaM α) (P : SolanaM α → Prop) : Prop :=
  ∀ s a s', d ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat → m s = .ok a s' →
    ∃ s1 k, s1.cpiHandler = s.cpiHandler ∧ s1.callerProgramId = s.callerProgramId ∧ s1.stackSp.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ s1.stackSp.toNat + d ∧ (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s1.mem x = s.mem x) ∧
      P k ∧ k s1 = .ok a s' ∧ (∀ h2, k { s1 with cpiHandler := h2 } = .ok a { s' with cpiHandler := h2 } → m { s with cpiHandler := h2 } = .ok a { s' with cpiHandler := h2 })
private theorem peel_done {R : UInt64 → Prop} {d : Nat} {α : Type} {m : SolanaM α} {P : SolanaM α → Prop} (h : P m) : PeelsTo R d m P :=
  fun s _ _ _ _ hOk => ⟨s, m, rfl, rfl, Nat.le_refl _, Nat.le_add_right _ _, fun _ _ _ => rfl, h, hOk, fun _ hk => hk⟩
private theorem peel_le {R : UInt64 → Prop} {d1 d2 : Nat} {α : Type} {m : SolanaM α} {P : SolanaM α → Prop} (hd : d1 ≤ d2) (hm : PeelsTo R d1 m P) : PeelsTo R d2 m P :=
  fun s a s' hLo hHi hOk => let ⟨s1, k, hC, hP, hLe, hDr, hM, hPk, hk, hSw⟩ := hm s a s' (Nat.le_trans hd hLo) hHi hOk; ⟨s1, k, hC, hP, hLe, by omega, hM, hPk, hk, hSw⟩
private theorem peel_bind' {R : UInt64 → Prop} {d d1 : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {P : SolanaM β → Prop}
    (hm : CpiFreeSpec R d1 m) (hd : d1 ≤ d) (hf : ∀ a, PeelsTo R (d - d1) (f a) P) : PeelsTo R d (m >>= f) P := fun s b s' hLo hHi hOk => by
  obtain ⟨a, s1, h1, h2⟩ := bind_ok_elim hOk; have ⟨hC1, hP1, hLe1, hDr1, hM1⟩ := hm.2 s a s1 (by omega) hHi h1
  obtain ⟨s2, k, hC2, hP2, hLe2, hDr2, hM2, hPk, hk, hSw⟩ := (hf a) s1 b s' (by omega) (Nat.le_trans hLe1 hHi) h2
  exact ⟨s2, k, hC2.trans hC1, hP2.trans hP1, Nat.le_trans hLe2 hLe1, by omega, fun x hx hNR => (hM2 x hx hNR).trans (hM1 x hx hNR), hPk, hk,
    fun hC hK2 => bind_ok_intro (hm.1 hC s s1 a h1) (hSw hC hK2)⟩
private theorem peel_bind0 {R : UInt64 → Prop} {d : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {P : SolanaM β → Prop}
    (hm : CpiFreeSpec R 0 m) (hf : ∀ a, PeelsTo R d (f a) P) : PeelsTo R d (m >>= f) P := peel_bind' hm (Nat.zero_le _) (by simpa only [Nat.sub_zero] using hf)
private theorem peel_stackAlloc' {R : UInt64 → Prop} {d : Nat} {α : Type} (sz : UInt64) (szNat : Nat) (hSz : sz.toNat = szNat)
    (hAl : ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8) = sz) (hd : szNat ≤ d) {f : Ptr → SolanaM α} {P : SolanaM α → Prop}
    (hf : ∀ p : Ptr, p.toNat + szNat ≤ ACC_MEM_LO.toNat → PeelsTo R (d - szNat) (f p) P) : PeelsTo R d (stackAlloc sz >>= f) P := fun s b s' hLo hHi hOk => by
  obtain ⟨p, s1, h1, h2⟩ := bind_ok_elim hOk
  have ⟨hp, hs1⟩ : p = s.stackSp - sz ∧ s1 = { s with stackSp := s.stackSp - sz } := by unfold stackAlloc rawStackAlloc at h1; rw [hAl] at h1; cases h1; exact ⟨rfl, rfl⟩
  have hSub : (s.stackSp - sz).toNat = s.stackSp.toNat - szNat := by rw [← hSz]; exact u64_sub_toNat_noWrap (by omega)
  have hSM : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨s2, k, hC2, hP2, hLe2, hDr2, hM2, hPk, hk, hSw⟩ := (hf p (by rw [hp, hSub]; omega)) s1 b s' (by rw [hs1]; dsimp only; rw [hSub]; omega) (by rw [hs1]; dsimp only; rw [hSub]; omega) h2
  exact ⟨s2, k, hC2.trans (by rw [hs1]), hP2.trans (by rw [hs1]), Nat.le_trans hLe2 (by rw [hs1]; dsimp only; rw [hSub]; omega),
    by rw [hs1] at hDr2; dsimp only at hDr2; rw [hSub] at hDr2; omega, fun x hx hNR => (hM2 x hx hNR).trans (by rw [hs1]), hPk, hk,
    fun hC hK2 => bind_ok_intro (cpiFree_stackAlloc sz hC s s1 p h1) (hSw hC hK2)⟩
private theorem peel_require_bind {R : UInt64 → Prop} {d : Nat} {α : Type} (c : Bool) (e : UInt64) {k : SolanaM α} {P : SolanaM α → Prop}
    (hk : c = true → PeelsTo R d k P) : PeelsTo R d (SolanaM.require c e >>= fun _ => k) P := by
  cases c; · intro _ _ _ _ _ hOk; obtain ⟨_, _, hr, _⟩ := bind_ok_elim hOk; unfold SolanaM.require at hr; cases hr
  · exact peel_bind0 (cfs_require true e) (fun _ => hk rfl)
private theorem peel_ite {R : UInt64 → Prop} {d : Nat} {α : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α} {P : SolanaM α → Prop}
    (h1 : c → PeelsTo R d m1 P) (h2 : ¬ c → PeelsTo R d m2 P) : PeelsTo R d (if c then m1 else m2) P := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]; exact h1 hc; exact h2 hc
private theorem peel_have {R : UInt64 → Prop} {d : Nat} {α β : Type} {v : α} {f : α → SolanaM β} {P : SolanaM β → Prop}
    (hf : PeelsTo R d (f v) P) : PeelsTo R d (have x := v; f x) P := hf
private theorem peel_ite_1jp {R : UInt64 → Prop} {d : Nat} {α : Type} {c : Prop} [Decidable c] {m1 : SolanaM Unit} {jp : Unit → SolanaM α} {P : SolanaM α → Prop}
    (h1 : CpiFreeSpec R 0 m1) (hjp : ∀ u, PeelsTo R d (jp u) P) : PeelsTo R d (if c then (m1 >>= jp) else jp ()) P := peel_ite (fun _ => peel_bind0 h1 hjp) (fun _ => hjp ())
private theorem peel_ite_2jp {R : UInt64 → Prop} {d : Nat} {α : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM Unit} {jp : Unit → SolanaM α} {P : SolanaM α → Prop}
    (h1 : CpiFreeSpec R 0 m1) (h2 : CpiFreeSpec R 0 m2) (hjp : ∀ u, PeelsTo R d (jp u) P) :
    PeelsTo R d (if c then (m1 >>= fun _ => m2 >>= jp) else jp ()) P := peel_ite (fun _ => peel_bind0 h1 fun _ => peel_bind0 h2 hjp) (fun _ => hjp ())
private theorem peel_ite_rem {R : UInt64 → Prop} {d d3 d4 : Nat} {α : Type} {c : Prop} [Decidable c]
    {m1 m2 m3 m5 : SolanaM UInt64} {m4 : UInt64 → UInt64 → UInt64 → SolanaM UInt64} {m6 : UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit}
    {jp : Unit → SolanaM α} {P : SolanaM α → Prop} (h1 : CpiFreeSpec R 0 m1) (h2 : CpiFreeSpec R 0 m2) (h3 : CpiFreeSpec R d3 m3)
    (h4 : ∀ a b e, CpiFreeSpec R d4 (m4 a b e)) (h5 : CpiFreeSpec R 0 m5) (h6 : ∀ a e f g, CpiFreeSpec R 0 (m6 a e f g))
    (hd : d3 + d4 ≤ d) (hjp : ∀ u, PeelsTo R (d - d3 - d4) (jp u) P) :
    PeelsTo R d (if c then (m1 >>= fun a => m2 >>= fun b => m3 >>= fun e => m4 a b e >>= fun f => m5 >>= fun g => m6 a e f g >>= jp) else jp ()) P :=
  peel_ite (fun _ => peel_bind0 h1 fun a => peel_bind0 h2 fun b => peel_bind' h3 (by omega) fun e =>
    peel_bind' (h4 a b e) (by omega) fun f => peel_bind0 h5 fun g => peel_bind0 (h6 a e f g) hjp) (fun _ => peel_le (by omega) (hjp ()))
private theorem peel_trail {R : UInt64 → Prop} {d : Nat} {α : Type} {c1 c2 c3 : Prop} [Decidable c1] [Decidable c2] [Decidable c3]
    {r : SolanaM Unit} {n1 : SolanaM AccountView} {n2 : AccountView → SolanaM AccountView} {n3 : AccountView → SolanaM Ptr} {n4 : SolanaM Ptr}
    {tc1 tc2 : UInt64} {jp : Ptr × UInt64 → SolanaM α} {P : SolanaM α → Prop}
    (hr : CpiFreeSpec R 0 r) (h1 : CpiFreeSpec R 0 n1) (h2 : ∀ lp, CpiFreeSpec R 0 (n2 lp)) (h3 : ∀ lo, CpiFreeSpec R 0 (n3 lo)) (h4 : CpiFreeSpec R 0 n4)
    (hjp : ∀ x, PeelsTo R d (jp x) P) :
    PeelsTo R d (if c1 then r >>= fun _ => n1 >>= fun lp => n2 lp >>= fun lo =>
        if c2 then n3 lo >>= fun ts => pure (ts, tc1) >>= jp else pure (0 : Ptr) >>= fun ts => pure (ts, tc1) >>= jp
      else if c3 then n4 >>= fun ts => pure (ts, tc2) >>= jp else pure (0 : Ptr) >>= fun ts => pure (ts, tc2) >>= jp) P :=
  peel_ite (fun _ => peel_bind0 hr fun _ => peel_bind0 h1 fun lp => peel_bind0 (h2 lp) fun lo =>
      peel_ite (fun _ => peel_bind0 (h3 lo) fun _ => peel_bind0 (cfs_pure _) hjp) (fun _ => peel_bind0 (cfs_pure _) fun _ => peel_bind0 (cfs_pure _) hjp))
    (fun _ => peel_ite (fun _ => peel_bind0 h4 fun _ => peel_bind0 (cfs_pure _) hjp) (fun _ => peel_bind0 (cfs_pure _) fun _ => peel_bind0 (cfs_pure _) hjp))

private theorem step_eq {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {s s' : SvmState} {Q}
    (hc : CpiFree m) (hp : ∀ a s1, m s = .ok a s1 → s1 = s) (h : (m >>= f) s = .ok () s') (hr : Rep s s' Q (m >>= f)) :
    ∃ a, m s = .ok a s ∧ f a s = .ok () s' ∧ Rep s s' Q (f a) := by
  obtain ⟨a, s1, h1, h2⟩ := bind_ok_elim h; have := hp a s1 h1; subst s1; exact ⟨a, h1, h2, fun hC hF => hr hC (bind_ok_intro (hc hC s s a h1) hF)⟩
private theorem step_req {c : Bool} {e : UInt64} {f : Unit → SolanaM Unit} {s s' : SvmState} {Q} (h : (SolanaM.require c e >>= f) s = .ok () s') (hr : Rep s s' Q (SolanaM.require c e >>= f)) :
    c = true ∧ f () s = .ok () s' ∧ Rep s s' Q (f ()) :=
  let ⟨_, h1, h2, hR⟩ := step_eq (cpiFree_require c e) (fun _ _ h => (UserSecurity.require_ok_elim h).2) h hr; ⟨(UserSecurity.require_ok_elim h1).1, h2, hR⟩
private theorem step_next {a : AccountView} {f : AccountView → SolanaM Unit} {s s' : SvmState} {Q} (h : (AccountView.nextCursor a >>= f) s = .ok () s') (hr : Rep s s' Q (AccountView.nextCursor a >>= f)) :
    ∃ b, AccountView.nextCursor a s = .ok b s ∧ f b s = .ok () s' ∧ Rep s s' Q (f b) :=
  step_eq (cfs_nextCursor (R := fun _ => False) a).1 (fun _ _ => UserSecurity.nextCursor_ok_pure) h hr
private theorem step_nd {a : AccountView} {f : Unit → SolanaM Unit} {s s' : SvmState} {Q} (h : (Program.requireNonDup a >>= f) s = .ok () s') (hr : Rep s s' Q (Program.requireNonDup a >>= f)) :
    s.mem a = ABI.nonDupMarker ∧ f () s = .ok () s' ∧ Rep s s' Q (f ()) :=
  let ⟨_, h1, h2, hR⟩ := step_eq (cfs_requireNonDup (R := fun _ => False) a).1 (fun _ _ h => (perc_requireNonDup_ok h).2) h hr; ⟨(perc_requireNonDup_ok h1).1, h2, hR⟩
private theorem step_wr {a : AccountView} {f : Unit → SolanaM Unit} {s s' : SvmState} {Q} (h : (Program.requireWritable a >>= f) s = .ok () s') (hr : Rep s s' Q (Program.requireWritable a >>= f)) :
    f () s = .ok () s' ∧ Rep s s' Q (f ()) :=
  let ⟨_, _, h2, hR⟩ := step_eq (cfs_requireWritable (R := fun _ => False) a).1 (fun _ _ => UserSecurity.requireWritable_ok_pure) h hr; ⟨h2, hR⟩
private theorem step_magic {a : AccountView} {pid sz : UInt64} {mag : UInt32} {f : Unit → SolanaM Unit} {s s' : SvmState} {Q}
    (h : (Program.checkOwnedMagic a pid sz mag >>= f) s = .ok () s') (hr : Rep s s' Q (Program.checkOwnedMagic a pid sz mag >>= f)) :
    s.readU64 (a + ABI.accDataLenOffset) = sz ∧ s.readU32 (AccountView.dataPtr a) = mag ∧ f () s = .ok () s' ∧ Rep s s' Q (f ()) :=
  let ⟨_, h1, h2, hR⟩ := step_eq (cfs_checkOwnedMagic (R := fun _ => False) a pid sz mag).1 (fun _ _ h => (UserSecurity.checkOwnedMagic_ok_pure h).1) h hr
  let ⟨_, _, hL, hM⟩ := UserSecurity.checkOwnedMagic_ok_pure h1; ⟨hL, hM, h2, hR⟩
private theorem step_keq {a b e : UInt64} {f : Unit → SolanaM Unit} {s s' : SvmState} {Q} (h : (Program.requireKeyEq a b e >>= f) s = .ok () s') (hr : Rep s s' Q (Program.requireKeyEq a b e >>= f)) :
    LeanSVM.Verify.readPubkey s a = LeanSVM.Verify.readPubkey s b ∧ f () s = .ok () s' ∧ Rep s s' Q (f ()) :=
  let ⟨_, h1, h2, hR⟩ := step_eq (cfs_requireKeyEq (R := fun _ => False) a b e).1 (fun _ _ h => (requireKeyEq_ok h).1) h hr; ⟨(requireKeyEq_ok h1).2, h2, hR⟩
private theorem step_kne {a b e : UInt64} {f : Unit → SolanaM Unit} {s s' : SvmState} {Q} (h : (Program.requireKeyNe a b e >>= f) s = .ok () s') (hr : Rep s s' Q (Program.requireKeyNe a b e >>= f)) :
    LeanSVM.Verify.readPubkey s a ≠ LeanSVM.Verify.readPubkey s b ∧ f () s = .ok () s' ∧ Rep s s' Q (f ()) :=
  let ⟨_, h1, h2, hR⟩ := step_eq (cfs_requireKeyNe (R := fun _ => False) a b e).1 (fun _ _ h => (requireKeyNe_ok h).1) h hr; ⟨(requireKeyNe_ok h1).2, h2, hR⟩

/-! ### Op 12 Suffix Bodies, Shared Context & Modular CFS Specs -/

private structure Op12Ctx (s : SvmState) (input : Ptr) where
  (dex mkt pfl liqTok mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId n : UInt64)
  (hWf : TxSlotsWellFormed s input) (hSlotDisj : SlotDisj s input)
  (h0 : parseIxOnly input s = .ok (n, dex, ix, progId) s) (hReach6 : UserSecurity.CursorReachableN dex s 6 tokProg)
  (hRDex : UserSecurity.AccInTx n dex s dex) (hRMkt : UserSecurity.AccInTx n dex s mkt) (hRPfl : UserSecurity.AccInTx n dex s pfl)
  (hRLT : UserSecurity.AccInTx n dex s liqTok) (hRVp : UserSecurity.AccInTx n dex s vaultPda) (hRTok : UserSecurity.AccInTx n dex s tokProg)
  (ndDex : s.mem dex = ABI.nonDupMarker) (ndMkt : s.mem mkt = ABI.nonDupMarker) (ndPfl : s.mem pfl = ABI.nonDupMarker)
  (ndLT : s.mem liqTok = ABI.nonDupMarker) (ndVp : s.mem vaultPda = ABI.nonDupMarker) (ndTok : s.mem tokProg = ABI.nonDupMarker)
  (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size) (hMktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
  (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
  (hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64) (hMNW : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64)
  (hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64)

private def op12EndBody (mkt pfl : AccountView) (slotIdx mid curSlot rawClose remRaw liqFee shortfall : UInt64) (mode : UInt8) : SolanaM Unit := do
  storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.rawBasis remRaw
  if remRaw == 0 then storeU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.side SIDE_FLAT; subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
  Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot; Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
  log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall
private def op12Mode1Rest (dex mkt pfl liqPfl liqOwner : AccountView) (mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx : UInt64) (mode side : UInt8) : SolanaM Unit := do
  let lData := AccountView.dataPtr liqPfl; Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
  let oiSide ← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort); SolanaM.require (oiSide > 0) PErr.adlHaircutActive
  let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid; let liqLp := Program.legPtrAt lData liqSlot
  let liqSide ← loadU8 liqLp LegOff.side; SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
  let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) lData liqSlot curSlot false false
  if liqSide == SIDE_FLAT then
    storeU8 liqLp LegOff.side side; storeU64 liqLp LegOff.entryK (← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)); addU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
  addU64At liqLp LegOff.rawBasis rawClose; Program.syncLegMargins (AccountView.dataPtr mkt) lData liqSlot curSlot; Program.requirePortfolioIm lData freshCtx curSlot
  op12EndBody mkt pfl slotIdx mid curSlot rawClose remRaw liqFee shortfall mode
private def op12Mode0Post (mkt pfl : AccountView) (oiL oiS rL' rS' mid slotIdx curSlot rawClose remRaw liqFee shortfall eff : UInt64) (mode : UInt8) : SolanaM Unit := do
  let oiL' := oiL - eff; let oiS' := oiS - eff; SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
  storeU64 (AccountView.dataPtr mkt) MktOff.oiLong oiL'; storeU64 (AccountView.dataPtr mkt) MktOff.oiShort oiS'
  storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong rL'; storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort rS'
  storeU64 (AccountView.dataPtr mkt) MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 (AccountView.dataPtr mkt) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
  if rL' == 0 && rS' == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.totalPosPnl) == 0 then storeU8 (AccountView.dataPtr mkt) MktOff.deficitMode 0
  op12EndBody mkt pfl slotIdx mid curSlot rawClose remRaw liqFee shortfall mode
private def op12Mode0Rest (mkt pfl : AccountView) (mid slotIdx curSlot rawClose remRaw liqFee shortfall : UInt64) (mode side : UInt8) : SolanaM Unit := do
  let oiL ← loadU64 (AccountView.dataPtr mkt) MktOff.oiLong; let oiS ← loadU64 (AccountView.dataPtr mkt) MktOff.oiShort
  let rL ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong; let rS ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort
  let minOi := if oiL < oiS then oiL else oiS; let oiSide := if side == SIDE_LONG then oiL else oiS; let rawSide := if side == SIDE_LONG then rL else rS
  let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide; let mut eff := if effProp < minOi then effProp else minOi
  let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0); let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
  if eff < minOi then
    let remOi := minOi - eff
    if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then eff := minOi
  op12Mode0Post mkt pfl oiL oiS rL' rS' mid slotIdx curSlot rawClose remRaw liqFee shortfall eff mode
private def op12SuffixBody (dex mkt pfl tokProg : AccountView) (progId : Ptr)
    (n mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx : UInt64) (mode side : UInt8) : SolanaM Unit :=
  if mode == 1 then do
    SolanaM.require (shortfall == 0) PErr.insufficientMargin; SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    let liqPfl ← AccountView.nextCursor tokProg; let liqOwner ← AccountView.nextCursor liqPfl
    Program.requireNonDup liqPfl; Program.requireNonDup liqOwner; Program.requireSigner liqOwner; Program.requireWritable liqPfl
    Program.requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
    Program.checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO
    Program.requireKeyEq (AccountView.keyPtr dex) (AccountView.dataPtr liqPfl + PflOff.dex) PErr.dexMismatch
    op12Mode1Rest dex mkt pfl liqPfl liqOwner mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx mode side
  else op12Mode0Rest mkt pfl mid slotIdx curSlot rawClose remRaw liqFee shortfall mode side
private inductive Op12MidTarget {s : SvmState} {input : Ptr} (c : Op12Ctx s input) (mode : UInt8) : SolanaM Unit → Prop
  | withCpi (mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx : UInt64) (side dec bump : UInt8) (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat) :
      Op12MidTarget c mode (do
        tokenTransferCheckedSigned c.tokProg c.vaultPda c.mint c.liqTok c.vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr c.dex) bump
        op12SuffixBody c.dex c.mkt c.pfl c.tokProg c.progId c.n mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx mode side)
  | noCpi (mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx : UInt64) (side : UInt8) (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat) :
      Op12MidTarget c mode (op12SuffixBody c.dex c.mkt c.pfl c.tokProg c.progId c.n mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx mode side)

private theorem op12_end_cfs {R : UInt64 → Prop} (mkt pfl : AccountView) (slotIdx mid curSlot rawClose remRaw liqFee shortfall : UInt64) (mode : UInt8)
    (hMNW : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64) (hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64) (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hMIn : ∀ x, inSpanNat (AccountView.dataPtr mkt) 352 x → R x) (hPIn : ∀ x, inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x → R x) :
    CpiFreeSpec R 40 (op12EndBody mkt pfl slotIdx mid curSlot rawClose remRaw liqFee shortfall mode) := by
  have ⟨hLegNW, hLegInP⟩ := legPtrAt_in_pfl_op12 hPNW hSlotLt
  have hLIn : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat x → R x := fun x hx => hPIn x (hLegInP x hx)
  unfold op12EndBody; apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLIn); intro _; apply cfs_have
  apply cfs_ite_2jp (cfs_storeU8_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLIn) (cfs_subU64At_in (sz := 352) hMNW (by decide) hMIn); intro _
  exact cfs_bind_r0 (cfs_syncLegMargins_in hPNW hSlotLt hPIn) fun _ => cfs_bind0 (cfs_freeLegIfEmpty_in hPNW hSlotLt hPIn) fun _ => cfs_log64 _ _ _ _ _
private theorem op12_mode1_rest_cfs {R : UInt64 → Prop} (dex mkt pfl liqPfl liqOwner : AccountView) (mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx : UInt64) (mode side : UInt8)
    (hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64) (hMNW : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64)
    (hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64) (hLPNW : (AccountView.dataPtr liqPfl).toNat + PflOff.size.toNat < 2 ^ 64) (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hDIn : ∀ x, inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → R x) (hMIn : ∀ x, inSpanNat (AccountView.dataPtr mkt) 352 x → R x)
    (hPIn : ∀ x, inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x → R x) (hLPIn : ∀ x, inSpanNat (AccountView.dataPtr liqPfl) PflOff.size.toNat x → R x) :
    CpiFreeSpec R 328 (op12Mode1Rest dex mkt pfl liqPfl liqOwner mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx mode side) := by
  unfold op12Mode1Rest; apply cfs_have; apply cfs_bind0 (cfs_requireKeyEq _ _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_require _ _); intro _
  apply cfs_findOrAllocLegSlot_bind hLPNW hLPIn; intro liqSlot hLSLt; have ⟨hLLegNW, hLLegIn⟩ := legPtrAt_in_pfl_op12 hLPNW hLSLt
  have hInLLeg : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) PflOff.legStride.toNat x → R x := fun x hx => hLPIn x (hLLegIn x hx)
  apply cfs_have; apply cfs_bind0 (cfs_loadU8 _ _); intro _; apply cfs_bind0 (cfs_require _ _); intro _
  apply cfs_bind' (cfs_settleAndRefreshLeg_in false false hDNW hMNW hLPNW hLSLt hDIn hMIn hLPIn) (by omega); intro _; apply cfs_have
  apply cfs_ite_4jp (cfs_storeU8_in (sz := PflOff.legStride.toNat) hLLegNW (by decide) hInLLeg) (cfs_loadU64 _ _)
    (fun _ => cfs_storeU64_in (sz := PflOff.legStride.toNat) hLLegNW (by decide) hInLLeg) (cfs_addU64At_in (sz := 352) hMNW (by decide) hMIn); intro _
  apply cfs_bind0 (cfs_addU64At_in (sz := PflOff.legStride.toNat) hLLegNW (by decide) hInLLeg); intro _
  apply cfs_bind' (cfs_syncLegMargins_in hLPNW hLSLt hLPIn) (by omega); intro _; apply cfs_bind' (cfs_requirePortfolioIm _ _ _) (by omega); intro _
  exact op12_end_cfs mkt pfl slotIdx mid curSlot rawClose remRaw liqFee shortfall mode hMNW hPNW hSlotLt hMIn hPIn
private theorem op12_mode0_rest_cfs {R : UInt64 → Prop} (mkt pfl : AccountView) (mid slotIdx curSlot rawClose remRaw liqFee shortfall : UInt64) (mode side : UInt8)
    (hMNW : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64) (hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64) (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hMIn : ∀ x, inSpanNat (AccountView.dataPtr mkt) 352 x → R x) (hPIn : ∀ x, inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x → R x) :
    CpiFreeSpec R 88 (op12Mode0Rest mkt pfl mid slotIdx curSlot rawClose remRaw liqFee shortfall mode side) := by
  have hStM : ∀ off v, off.toNat + 8 ≤ 352 → CpiFreeSpec R 0 (storeU64 (AccountView.dataPtr mkt) off v) := fun _ _ hf => cfs_storeU64_in (sz := 352) hMNW hf hMIn
  unfold op12Mode0Rest
  apply cfs_bind0 (cfs_loadU64 _ _); intro oiL; apply cfs_bind0 (cfs_loadU64 _ _); intro oiS; apply cfs_bind0 (cfs_loadU64 _ _); intro rL; apply cfs_bind0 (cfs_loadU64 _ _); intro rS
  apply cfs_have; apply cfs_have; apply cfs_have; apply cfs_bind' (cfs_proportionalOiForRawU64 _ _ _) (by omega); intro _; apply cfs_have
  apply cfs_bind0 (cfs_checkedSub64 _ _ _); intro rL'; apply cfs_bind0 (cfs_checkedSub64 _ _ _); intro rS'
  have hPost : ∀ eff, CpiFreeSpec R 64 (op12Mode0Post mkt pfl oiL oiS rL' rS' mid slotIdx curSlot rawClose remRaw liqFee shortfall eff mode) := fun eff => by
    unfold op12Mode0Post; apply cfs_have; apply cfs_have; apply cfs_bind0 (cfs_require _ _); intro _
    apply cfs_bind0 (hStM _ _ (by decide)); intro _; apply cfs_bind0 (hStM _ _ (by decide)); intro _; apply cfs_bind0 (hStM _ _ (by decide)); intro _; apply cfs_bind0 (hStM _ _ (by decide)); intro _
    apply cfs_bind' (cfs_deriveAdlU64 _ _) (by omega); intro _; apply cfs_bind0 (hStM _ _ (by decide)); intro _
    apply cfs_bind' (cfs_deriveAdlU64 _ _) (by omega); intro _; apply cfs_bind0 (hStM _ _ (by decide)); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_have; apply cfs_ite_1jp (cfs_storeU8_in (sz := 352) hMNW (by decide) hMIn); intro _
    exact cfs_le (by omega) (op12_end_cfs mkt pfl slotIdx mid curSlot rawClose remRaw liqFee shortfall mode hMNW hPNW hSlotLt hMIn hPIn)
  apply cfs_have; apply cfs_ite
  · intro _; apply cfs_have; apply cfs_bind' (cfs_deriveAdlU64 _ _) (by omega); intro _; apply cfs_bind' (cfs_deriveAdlU64 _ _) (by omega); intro _
    apply cfs_ite <;> intro _; exact cfs_have (hPost _); exact hPost _
  · intro _; exact cfs_le (by omega) (hPost _)

private theorem op12_suffix_spec {input : Ptr} {s sA s' : SvmState} (c : Op12Ctx s input)
    {mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx : UInt64} {mode side : UInt8}
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat) (hALo : 1024 ≤ sA.stackSp.toNat) (hAHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12Span c.dex c.mkt c.pfl x →
      ¬ inSpan (AccountView.dataPtr c.vaultPda + 64) 65 x → ¬ inSpan (AccountView.dataPtr c.liqTok + 64) 8 x →
      ¬ inSpan (c.vaultPda + 72) 8 x → ¬ inSpan (c.liqTok + 72) 8 x → sA.mem x = s.mem x)
    (hTail : op12SuffixBody c.dex c.mkt c.pfl c.tokProg c.progId c.n mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx mode side sA = .ok () s') :
    ∃ mLiqPfl : Option AccountView,
      (∀ lp, mLiqPfl = some lp → UserSecurity.AccInTx c.n c.dex s lp ∧ s.mem lp = ABI.nonDupMarker ∧
        s.readU64 (lp + ABI.accDataLenOffset) = PflOff.size ∧
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr lp + PflOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr c.dex)) ∧
      (mode = 1 → ∃ lp lo, mLiqPfl = some lp ∧ UserSecurity.CursorReachableN c.dex s 7 lp ∧
        AccountView.nextCursor lp s = .ok lo s ∧ s.mem lp = ABI.nonDupMarker ∧ s.mem lo = ABI.nonDupMarker) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12Span c.dex c.mkt c.pfl x →
        (∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x) → s'.mem x = sA.mem x) ∧
      (∀ lp, mLiqPfl = some lp → c.liqTok ≠ lp → ∀ x, inSpanNat c.liqTok 253 x → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x) ∧
      (∀ h2, op12SuffixBody c.dex c.mkt c.pfl c.tokProg c.progId c.n mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx mode side { sA with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := by
  have hInD : ∀ x, inSpanNat (AccountView.dataPtr c.dex) DexOff.size.toNat x → R12Span c.dex c.mkt c.pfl x := fun _ => Or.inl
  have hInM : ∀ x, inSpanNat (AccountView.dataPtr c.mkt) 352 x → R12Span c.dex c.mkt c.pfl x := fun _ h => Or.inr (Or.inl h)
  have hInP : ∀ x, inSpanNat (AccountView.dataPtr c.pfl) PflOff.size.toNat x → R12Span c.dex c.mkt c.pfl x := fun _ h => Or.inr (Or.inr h)
  have ⟨hDexLo, hDexHi⟩ := (c.hWf c.n c.dex c.ix c.progId c.h0).1 c.dex c.hRDex c.ndDex
  have ⟨_, hMktHi⟩ := (c.hWf c.n c.dex c.ix c.progId c.h0).1 c.mkt c.hRMkt c.ndMkt; have ⟨_, hPflHi⟩ := (c.hWf c.n c.dex c.ix c.progId c.h0).1 c.pfl c.hRPfl c.ndPfl
  have ⟨_, hLTHi⟩ := (c.hWf c.n c.dex c.ix c.progId c.h0).1 c.liqTok c.hRLT c.ndLT; have ⟨_, hVpHi⟩ := (c.hWf c.n c.dex c.ix c.progId c.h0).1 c.vaultPda c.hRVp c.ndVp
  have hDD := dataPtr_toNat (a := c.dex) (by omega); have hMD := dataPtr_toNat (a := c.mkt) (by omega); have hPD := dataPtr_toNat (a := c.pfl) (by omega)
  have hVp64 : AccountView.dataPtr c.vaultPda + 64 = c.vaultPda + 152 := by unfold AccountView.dataPtr; rw [u64_add_assoc]; rfl
  have hLT64 : AccountView.dataPtr c.liqTok + 64 = c.liqTok + 152 := by unfold AccountView.dataPtr; rw [u64_add_assoc]; rfl
  have hNotSpl : ∀ (a b : AccountView) (ha : UserSecurity.AccInTx c.n c.dex s a) (hb : UserSecurity.AccInTx c.n c.dex s b)
      (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker) (x off len : UInt64),
      a.toNat ≤ x.toNat → x.toNat < a.toNat + 152 → ¬ (a.toNat + 72 ≤ x.toNat ∧ x.toNat < a.toNat + 80) →
      (off.toNat = 72 ∧ len.toNat = 8) ∨ (152 ≤ off.toNat ∧ off.toNat + len.toNat ≤ 253) → ¬ inSpan (b + off) len x :=
    fun a b ha hb nda ndb x off len hLoX hHiX hNo72 hOL hin => by
      have ⟨_, hBHi⟩ := (c.hWf c.n c.dex c.ix c.progId c.h0).1 b hb ndb; unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega)] at hin
      by_cases heq : a = b; · subst heq; omega
      · rcases ((c.hWf c.n c.dex c.ix c.progId c.h0).2 a b ha hb nda ndb heq).2 with h1 | h2 <;> omega
  have hSafeAcc : ∀ a, UserSecurity.AccInTx c.n c.dex s a → s.mem a = ABI.nonDupMarker → ∀ x : UInt64, (inSpanNat a 72 x ∨ inSpanNat (a + 80) 8 x) → sA.mem x = s.mem x := fun a ha nda x hx => by
    have ⟨hALo', hAHi'⟩ := (c.hWf c.n c.dex c.ix c.progId c.h0).1 a ha nda
    have hA80 : (a + 80).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    have hB : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 88 ∧ ¬ (a.toNat + 72 ≤ x.toNat ∧ x.toNat < a.toNat + 80) := by rcases hx with h | h <;> unfold inSpanNat at h; omega; rw [hA80] at h; omega
    have hND : ∀ b (hb : UserSecurity.AccInTx c.n c.dex s b) (ndb : s.mem b = ABI.nonDupMarker) sz, s.readU64 (b + ABI.accDataLenOffset) = sz → ¬ inSpanNat (AccountView.dataPtr b) sz.toNat x := fun b hb ndb sz hBLen hin => by
      have ⟨_, hBHi⟩ := (c.hWf c.n c.dex c.ix c.progId c.h0).1 b hb ndb; have hBD := dataPtr_toNat (a := b) (by omega); unfold inSpanNat at hin; rw [hBD] at hin
      by_cases heq : a = b; · subst heq; omega
      · have hD := ((c.hWf c.n c.dex c.ix c.progId c.h0).2 a b ha hb nda ndb heq).2; rw [hBLen] at hD; rcases hD with h1 | h2 <;> omega
    exact hAMem x (by omega) (fun hIn => hIn.elim (hND c.dex c.hRDex c.ndDex DexOff.size c.hDexLen) (fun h' => h'.elim
      (fun h352 => hND c.mkt c.hRMkt c.ndMkt MktOff.size c.hMktLen (by unfold inSpanNat at h352 ⊢; have : MktOff.size.toNat = 416 := rfl; omega)) (hND c.pfl c.hRPfl c.ndPfl PflOff.size c.hPflLen)))
      (by rw [hVp64]; exact hNotSpl a c.vaultPda ha c.hRVp nda c.ndVp x 152 65 hB.1 (by omega) hB.2.2 (by right; decide))
      (by rw [hLT64]; exact hNotSpl a c.liqTok ha c.hRLT nda c.ndLT x 152 8 hB.1 (by omega) hB.2.2 (by right; decide))
      (hNotSpl a c.vaultPda ha c.hRVp nda c.ndVp x 72 8 hB.1 (by omega) hB.2.2 (by left; decide)) (hNotSpl a c.liqTok ha c.hRLT nda c.ndLT x 72 8 hB.1 (by omega) hB.2.2 (by left; decide))
  unfold op12SuffixBody at hTail
  by_cases hMode1 : (mode == 1) = true
  · simp only [hMode1, ↓reduceIte] at hTail
    have hRep := fun h2 h => (show op12SuffixBody c.dex c.mkt c.pfl c.tokProg c.progId c.n mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx mode side
      { sA with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } by unfold op12SuffixBody; simp only [hMode1, ↓reduceIte]; exact h)
    obtain ⟨_, hTail, hRep⟩ := step_req hTail hRep; obtain ⟨hnGe9, hTail, hRep⟩ := step_req hTail hRep
    obtain ⟨liqPfl, hb3, hTail, hRep⟩ := step_next hTail hRep; obtain ⟨liqOwner, hb4, hTail, hRep⟩ := step_next hTail hRep
    obtain ⟨ndLP, hTail, hRep⟩ := step_nd hTail hRep; obtain ⟨ndLO, hTail, hRep⟩ := step_nd hTail hRep
    obtain ⟨_, _, hTail, hRep⟩ := step_eq (cfs_requireSigner (R := fun _ => False) liqOwner).1 (fun _ _ h => (UserSecurity.requireSigner_ok_pure h).1) hTail hRep
    obtain ⟨hTail, hRep⟩ := step_wr hTail hRep; obtain ⟨hPflNeLPK, hTail, hRep⟩ := step_kne hTail hRep
    obtain ⟨hLPLenA, _, hTail, hRep⟩ := step_magic hTail hRep; obtain ⟨hLPDexA, hTail, hRep⟩ := step_keq hTail hRep
    have hNextS : ∀ a b, UserSecurity.AccInTx c.n c.dex s a → s.mem a = ABI.nonDupMarker → AccountView.nextCursor a sA = .ok b sA → AccountView.nextCursor a s = .ok b s := fun a b ha nda hN => by
      have ⟨_, hAHi⟩ := (c.hWf c.n c.dex c.ix c.progId c.h0).1 a ha nda; have hDupEq : sA.mem a = s.mem a := hSafeAcc a ha nda a (Or.inl (by unfold inSpanNat; omega))
      have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hLenEq : sA.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx => hSafeAcc a ha nda x (Or.inr hx)
      unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hN ⊢; simp only [Bind.bind, SolanaM.bind, SvmState.readU8, hDupEq] at hN ⊢
      by_cases hnd : (s.mem a == ABI.nonDupMarker) = true <;> simp only [hnd, ↓reduceIte, Bool.false_eq_true, SolanaM.bind, hLenEq] at hN ⊢ <;> (cases hN; rfl)
    have hNonDupS : ∀ a, UserSecurity.AccInTx c.n c.dex s a → sA.mem a = ABI.nonDupMarker → s.mem a = ABI.nonDupMarker := fun a ha ndaA => by
      by_cases hE1 : a = c.dex; · rw [hE1]; exact c.ndDex
      by_cases hE2 : a = c.mkt; · rw [hE2]; exact c.ndMkt
      by_cases hE3 : a = c.pfl; · rw [hE3]; exact c.ndPfl
      by_cases hE4 : a = c.vaultPda; · rw [hE4]; exact c.ndVp
      by_cases hE5 : a = c.liqTok; · rw [hE5]; exact c.ndLT
      have h1 := c.hSlotDisj c.n c.dex c.ix c.progId c.h0 a c.dex ha c.hRDex c.ndDex hE1; rw [c.hDexLen] at h1
      have h2' := c.hSlotDisj c.n c.dex c.ix c.progId c.h0 a c.mkt ha c.hRMkt c.ndMkt hE2; rw [c.hMktLen] at h2'
      have h3' := c.hSlotDisj c.n c.dex c.ix c.progId c.h0 a c.pfl ha c.hRPfl c.ndPfl hE3; rw [c.hPflLen] at h3'
      have h4' := c.hSlotDisj c.n c.dex c.ix c.progId c.h0 a c.vaultPda ha c.hRVp c.ndVp hE4; have h5' := c.hSlotDisj c.n c.dex c.ix c.progId c.h0 a c.liqTok ha c.hRLT c.ndLT hE5
      have hNO : ∀ (b : AccountView) (off len : UInt64), b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 → off.toNat + len.toNat ≤ 253 →
          (a.toNat < b.toNat ∨ b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ a.toNat) → ¬ inSpan (b + off) len a :=
        fun b off len hBHi hOL hD h => by unfold inSpan at h; rw [u64_add_toNat_noWrap (by omega)] at h; rcases hD with d | d <;> omega
      rw [← hAMem a h1.1 (fun hIn => hIn.elim (fun h => by unfold inSpanNat at h; rw [hDD] at h; rcases h1.2 with d | d <;> omega)
        (fun h' => h'.elim (fun h => by unfold inSpanNat at h; rw [hMD] at h; rcases h2'.2 with d | d <;> omega) (fun h => by unfold inSpanNat at h; rw [hPD] at h; rcases h3'.2 with d | d <;> omega)))
        (by rw [hVp64]; exact hNO c.vaultPda 152 65 hVpHi (by decide) h4'.2) (by rw [hLT64]; exact hNO c.liqTok 152 8 hLTHi (by decide) h5'.2)
        (hNO c.vaultPda 72 8 hVpHi (by decide) h4'.2) (hNO c.liqTok 72 8 hLTHi (by decide) h5'.2)]; exact ndaA
    have hn9 : 9 ≤ c.n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnGe9)
    have hReach7 : UserSecurity.CursorReachableN c.dex s 7 liqPfl := .next c.hReach6 (hNextS c.tokProg liqPfl c.hRTok c.ndTok hb3)
    have hRLP : UserSecurity.AccInTx c.n c.dex s liqPfl := ⟨7, by omega, hReach7⟩
    have ndLPS := hNonDupS liqPfl hRLP ndLP; have ⟨hLPLo, hLPHi⟩ := (c.hWf c.n c.dex c.ix c.progId c.h0).1 liqPfl hRLP ndLPS
    have hLPLenS : s.readU64 (liqPfl + ABI.accDataLenOffset) = PflOff.size := by
      have h80 : (liqPfl + ABI.accDataLenOffset).toNat = liqPfl.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      rw [← readU64_eq_of_memEqRange (s1 := sA) (s2 := s) (by rw [h80]; omega) fun x hx => hSafeAcc liqPfl hRLP ndLPS x (Or.inr hx)]; exact hLPLenA
    have hLPNextS := hNextS liqPfl liqOwner hRLP ndLPS hb4; have ndLOS := hNonDupS liqOwner ⟨8, by omega, .next hReach7 hLPNextS⟩ ndLO
    have hLPD := dataPtr_toNat (a := liqPfl) (by omega); have hLPNW : (AccountView.dataPtr liqPfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hLPD]; rw [hLPLenS] at hLPHi; omega
    have hLPDexS : LeanSVM.Verify.readPubkey s (AccountView.dataPtr liqPfl + PflOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr c.dex) := by
      have hK := keyPtr_toNat (a := c.dex) (by omega)
      have hDexK : LeanSVM.Verify.readPubkey sA (AccountView.keyPtr c.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr c.dex) :=
        readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x _ hx => hSafeAcc c.dex c.hRDex c.ndDex x (Or.inl (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega))
      have hLP8 : (AccountView.dataPtr liqPfl + PflOff.dex).toNat = liqPfl.toNat + 112 := by rw [u64_add_toNat_noWrap (by rw [hLPD]; have : PflOff.dex.toNat = 24 := rfl; omega), hLPD]; rfl
      have hLP8Eq : LeanSVM.Verify.readPubkey sA (AccountView.dataPtr liqPfl + PflOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr liqPfl + PflOff.dex) :=
        readPubkey_eq_of_mem_agree (by rw [hLP8]; omega) (by rw [hLP8]; omega) fun x hxLo hx => by
          have hxB : liqPfl.toNat + 112 ≤ x.toNat ∧ x.toNat < liqPfl.toNat + 144 := by unfold inSpanNat at hx; rw [hLP8] at hx; omega
          have hx253 : inSpanNat liqPfl 253 x := by unfold inSpanNat; omega
          exact hAMem x hxLo (fun hIn => hIn.elim
            (not_inSpanNat_data_of_ne_acc c.hWf c.h0 hRLP c.hRDex ndLPS c.ndDex (fun heq => by rw [heq, c.hDexLen] at hLPLenS; cases hLPLenS) c.hDexLen x hx253)
            (fun h' => h'.elim (fun h352 => not_inSpanNat_data_of_ne_acc c.hWf c.h0 hRLP c.hRMkt ndLPS c.ndMkt (fun heq => by rw [heq, c.hMktLen] at hLPLenS; cases hLPLenS) c.hMktLen x hx253
                (by unfold inSpanNat at h352 ⊢; have : MktOff.size.toNat = 416 := rfl; omega))
              (not_inSpanNat_data_of_ne_acc c.hWf c.h0 hRLP c.hRPfl ndLPS c.ndPfl (fun heq => by subst heq; exact hPflNeLPK rfl) c.hPflLen x hx253)))
            (by rw [hVp64]; exact hNotSpl liqPfl c.vaultPda hRLP c.hRVp ndLPS c.ndVp x 152 65 (by omega) (by omega) (by omega) (by right; decide))
            (by rw [hLT64]; exact hNotSpl liqPfl c.liqTok hRLP c.hRLT ndLPS c.ndLT x 152 8 (by omega) (by omega) (by omega) (by right; decide))
            (hNotSpl liqPfl c.vaultPda hRLP c.hRVp ndLPS c.ndVp x 72 8 (by omega) (by omega) (by omega) (by left; decide))
            (hNotSpl liqPfl c.liqTok hRLP c.hRLT ndLPS c.ndLT x 72 8 (by omega) (by omega) (by omega) (by left; decide))
      rw [← hLP8Eq, ← hDexK]; exact hLPDexA.symm
    have ⟨hM1Mem, hM1Sw⟩ := use_cfs (by omega) hAHi hTail
      (op12_mode1_rest_cfs (R := fun x => R12Span c.dex c.mkt c.pfl x ∨ inSpanNat (AccountView.dataPtr liqPfl) PflOff.size.toNat x)
        c.dex c.mkt c.pfl liqPfl liqOwner mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx mode side
        c.hDNW c.hMNW c.hPNW hLPNW hSlotLt (fun x h => Or.inl (hInD x h)) (fun x h => Or.inl (hInM x h)) (fun x h => Or.inl (hInP x h)) (fun _ => Or.inr))
    exact ⟨some liqPfl, fun lp h => by cases h; exact ⟨hRLP, ndLPS, hLPLenS, hLPDexS⟩, fun _ => ⟨liqPfl, liqOwner, rfl, hReach7, hLPNextS, ndLPS, ndLOS⟩,
      fun x hxLo hNR hNLP => hM1Mem x hxLo (fun h => h.elim hNR (hNLP liqPfl rfl)),
      fun lp h hNe x hx => by cases h; exact not_inSpanNat_data_of_ne_acc c.hWf c.h0 c.hRLT hRLP c.ndLT ndLPS hNe hLPLenS x hx, fun h2 => hRep h2 (hM1Sw h2)⟩
  · simp only [hMode1, Bool.false_eq_true, ↓reduceIte] at hTail
    have ⟨hM0Mem, hM0Sw⟩ := use_cfs (by omega) hAHi hTail
      (op12_mode0_rest_cfs (R := R12Span c.dex c.mkt c.pfl) c.mkt c.pfl mid slotIdx curSlot rawClose remRaw liqFee shortfall mode side c.hMNW c.hPNW hSlotLt hInM hInP)
    exact ⟨none, (fun _ h => by cases h), (fun hm1 => absurd (beq_iff_eq.mpr hm1) hMode1), fun x hxLo hNR _ => hM0Mem x hxLo hNR, (fun _ h => by cases h),
      fun h2 => by unfold op12SuffixBody; simp only [hMode1, Bool.false_eq_true, ↓reduceIte]; exact hM0Sw h2⟩

theorem op12_swap_or_general
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 4096 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hSlotDisj : ∀ n acc0 ix progId, parseIxOnly input s = .ok (n, acc0, ix, progId) s →
      ∀ a b, UserSecurity.AccInTx n acc0 s a → UserSecurity.AccInTx n acc0 s b →
        s.mem b = ABI.nonDupMarker → a ≠ b →
        ACC_MEM_LO.toNat ≤ a.toNat ∧
        (a.toNat < b.toNat ∨ b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ a.toNat))
    (hCall : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl liqTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (mLiqPfl : Option AccountView),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧
      UserSecurity.AccInTx n dex s pfl ∧ UserSecurity.AccInTx n dex s liqTok ∧
      UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧
      s.mem pfl = ABI.nonDupMarker ∧ s.mem liqTok = ABI.nonDupMarker ∧
      s.mem vaultPda = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr mkt + MktOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr pfl + PflOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      (∀ lp, mLiqPfl = some lp →
        UserSecurity.AccInTx n dex s lp ∧ s.mem lp = ABI.nonDupMarker ∧
        s.readU64 (lp + ABI.accDataLenOffset) = PflOff.size ∧
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr lp + PflOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex)) ∧
      ((if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) = 1 →
        ∃ lp lo, mLiqPfl = some lp ∧ UserSecurity.CursorReachableN dex s 7 lp ∧
          AccountView.nextCursor lp s = .ok lo s ∧ s.mem lp = ABI.nonDupMarker ∧ s.mem lo = ABI.nonDupMarker) ∧
      (∀ dexKey vaultPdaKey,
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey →
        s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey →
        s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        vaultPda ≠ dex → vaultPda ≠ mkt → vaultPda ≠ pfl →
        Program.handleLiquidate input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } =
          .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      ((∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
          ¬ inSpanNat (AccountView.dataPtr mkt) 352 x →
          ¬ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x →
          (∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x) →
          s'.mem x = s.mem x) ∨
       (LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s (AccountView.ownerPtr liqTok) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr liqTok) = splTokenProgId ∧
        (∀ (percProgId dexKey vaultPdaKey : LeanSVM.Verify.Pubkey) (vaultBump : UInt8),
          PercolatorTCB percProgId dexKey vaultPdaKey vaultBump →
          s.callerProgramId = pubkeyToBytes percProgId →
          vaultPda ≠ dex → vaultPda ≠ mkt → vaultPda ≠ pfl →
          LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey →
          s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
          s.mem (vaultPda + ABI.accIsSignerOffset) = 0 →
          LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey) ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
          ¬ inSpanNat (AccountView.dataPtr mkt) 352 x →
          ¬ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x →
          (∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x) →
          ¬ inSpanNat vaultPda 253 x →
          ¬ inSpanNat liqTok 253 x →
          s'.mem x = s.mem x) ∧
        (s.readU32 (AccountView.dataPtr liqTok + 109) = 0 →
          liqTok ≠ dex → liqTok ≠ mkt → liqTok ≠ pfl →
          (∀ lp, mLiqPfl = some lp → liqTok ≠ lp) →
          UserSecurity.splBalance s liqTok ≤ UserSecurity.splBalance s' liqTok ∧
          (∀ x : UInt64, inSpanNat liqTok 253 x →
            ¬ inSpan (AccountView.dataPtr liqTok + 64) 8 x → s'.mem x = s.mem x)))) := by
  have hRep : Rep s s' (fun h2 => Program.handleLiquidate input { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) (Program.handleLiquidate input) := fun _ h => h
  unfold Program.handleLiquidate at hCall hRep
  obtain ⟨⟨n, dex, ix, progId⟩, h0, k, hRep⟩ := step_eq (cfs_parseIxOnly (R := fun _ => False) input).1 (fun _ _ => UserSecurity.parseIxOnly_ok_pure) hCall hRep
  obtain ⟨hnGe7, k, hRep⟩ := step_req k hRep
  obtain ⟨mkt, h2, k, hRep⟩ := step_next k hRep; obtain ⟨pfl, h3, k, hRep⟩ := step_next k hRep; obtain ⟨liqTok, h4, k, hRep⟩ := step_next k hRep
  obtain ⟨mint, h5, k, hRep⟩ := step_next k hRep; obtain ⟨vaultPda, h6, k, hRep⟩ := step_next k hRep; obtain ⟨tokProg, h7, k, hRep⟩ := step_next k hRep
  obtain ⟨ndDex, k, hRep⟩ := step_nd k hRep; obtain ⟨ndMkt, k, hRep⟩ := step_nd k hRep; obtain ⟨ndPfl, k, hRep⟩ := step_nd k hRep
  obtain ⟨ndLT, k, hRep⟩ := step_nd k hRep; obtain ⟨ndMint, k, hRep⟩ := step_nd k hRep; obtain ⟨ndVp, k, hRep⟩ := step_nd k hRep; obtain ⟨ndTok, k, hRep⟩ := step_nd k hRep
  obtain ⟨mode, ha8, k, hRep⟩ := step_eq (cfs_loadOptU8 (R := fun _ => False) ix.ptr ix.len 1).1
    (fun _ _ h => by unfold Program.loadOptU8 at h; split at h; exact (UserSecurity.loadU8_ok_pure h).2; simp only [Pure.pure, SolanaM.pure] at h; cases h; rfl) k hRep
  have hModeEqS : mode = if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0 := by
    unfold Program.loadOptU8 at ha8; by_cases hc : ix.len > 1 <;> simp only [hc, ↓reduceIte, Pure.pure, SolanaM.pure] at ha8 ⊢; exact (UserSecurity.loadU8_ok_pure ha8).1; cases ha8; rfl
  obtain ⟨_, k, hRep⟩ := step_req k hRep
  obtain ⟨_, _, k, hRep⟩ := step_eq (cfs_loadOptU64 (R := fun _ => False) ix.ptr ix.len 2).1
    (fun _ _ h => by unfold Program.loadOptU64 at h; split at h; exact (UserSecurity.loadU64_ok_pure h).2; simp only [Pure.pure, SolanaM.pure] at h; cases h; rfl) k hRep
  obtain ⟨k, hRep⟩ := step_wr k hRep; obtain ⟨k, hRep⟩ := step_wr k hRep; obtain ⟨k, hRep⟩ := step_wr k hRep
  obtain ⟨hDexLen, _, k, hRep⟩ := step_magic k hRep; obtain ⟨hMktLen, hMktMag, k, hRep⟩ := step_magic k hRep; obtain ⟨hPflLen, _, k, hRep⟩ := step_magic k hRep
  obtain ⟨hMktDex, k, hRep⟩ := step_keq k hRep; obtain ⟨hPflDex, k, hRep⟩ := step_keq k hRep
  obtain ⟨_, ha19, k, hRep⟩ := step_eq (cfs_checkDexVaultAndMint (R := fun _ => False) _ _ _ _).1 (fun _ _ h => (checkDexVaultAndMint_ok h).1) k hRep
  have ⟨_, _, hVpKey, hTokKey⟩ := checkDexVaultAndMint_ok ha19; obtain ⟨hLTNeVpK, k, hRep⟩ := step_kne k hRep
  have hn7 : 7 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnGe7)
  have hReach6 : UserSecurity.CursorReachableN dex s 6 tokProg := .next (.next (.next (.next (.next (.next .zero h2) h3) h4) h5) h6) h7
  have hRDex : UserSecurity.AccInTx n dex s dex := ⟨0, by omega, .zero⟩; have hRMkt : UserSecurity.AccInTx n dex s mkt := ⟨1, by omega, .next .zero h2⟩
  have hRPfl : UserSecurity.AccInTx n dex s pfl := ⟨2, by omega, .next (.next .zero h2) h3⟩; have hRLT : UserSecurity.AccInTx n dex s liqTok := ⟨3, by omega, .next (.next (.next .zero h2) h3) h4⟩
  have hRMint : UserSecurity.AccInTx n dex s mint := ⟨4, by omega, .next (.next (.next (.next .zero h2) h3) h4) h5⟩; have hRVp : UserSecurity.AccInTx n dex s vaultPda := ⟨5, by omega, .next (.next (.next (.next (.next .zero h2) h3) h4) h5) h6⟩; have hRTok : UserSecurity.AccInTx n dex s tokProg := ⟨6, by omega, hReach6⟩
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId h0).1 dex hRDex ndDex; have ⟨_, hMktHi⟩ := (hWf n dex ix progId h0).1 mkt hRMkt ndMkt; have ⟨_, hPflHi⟩ := (hWf n dex ix progId h0).1 pfl hRPfl ndPfl
  have ⟨hLTLo, hLTHi⟩ := (hWf n dex ix progId h0).1 liqTok hRLT ndLT; have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId h0).1 mint hRMint ndMint; have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId h0).1 vaultPda hRVp ndVp; have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId h0).1 tokProg hRTok ndTok
  have hDD := dataPtr_toNat (a := dex) (by omega); have hMD := dataPtr_toNat (a := mkt) (by omega); have hPD := dataPtr_toNat (a := pfl) (by omega)
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64 := by rw [hMD]; rw [hMktLen] at hMktHi; have : MktOff.size.toNat = 416 := rfl; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hPD]; rw [hPflLen] at hPflHi; omega
  let ctx : Op12Ctx s input := ⟨dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, n, hWf, hSlotDisj, h0, hReach6,
    hRDex, hRMkt, hRPfl, hRLT, hRVp, hRTok, ndDex, ndMkt, ndPfl, ndLT, ndVp, ndTok, hDexLen, hMktLen, hPflLen, hDNW, hMNW, hPNW⟩
  have hInD : ∀ x, inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → R12Span dex mkt pfl x := fun _ => Or.inl
  have hInM : ∀ x, inSpanNat (AccountView.dataPtr mkt) 352 x → R12Span dex mkt pfl x := fun _ h => Or.inr (Or.inl h)
  have hInP : ∀ x, inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x → R12Span dex mkt pfl x := fun _ h => Or.inr (Or.inr h)
  obtain ⟨sM, kM, hCpiM, hCallM, hSpLeM, hSpDrM, hMemM, hTarget, hkM, hRepM⟩ :=
    (show PeelsTo (R12Span dex mkt pfl) 1500 _ (Op12MidTarget ctx mode) by
      apply peel_bind0 (cfs_loadU8 _ _); intro _; apply peel_bind0 (cfs_require _ _); intro _; apply peel_bind' (cfs_getClockSlot (R := R12Span dex mkt pfl)) (by omega); intro curSlot
      apply peel_bind0 (cfs_checkOracleFresh _ _); intro _; apply peel_bind0 (cfs_loadU64 _ _); intro mid; apply peel_bind0 (cfs_findLegLoop _ _ 8 0 (by decide)); intro slotIdx
      apply peel_require_bind; intro hSlotB; have hSlotLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotB)
      have ⟨hLegNW, hLegInP⟩ := legPtrAt_in_pfl_op12 hPNW hSlotLt; have hInLeg : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat x → R12Span dex mkt pfl x := fun x hx => hInP x (hLegInP x hx)
      apply peel_bind0 (cfs_requireKeyEq _ _ _); intro _; apply peel_bind0 (cfs_loadU8 _ _); intro side; apply peel_bind0 (cfs_loadU64 _ _); intro _; apply peel_bind0 (cfs_require _ _); intro _
      apply peel_bind' (cfs_settleAndRefreshLeg_in false true hDNW hMNW hPNW hSlotLt hInD hInM hInP) (by omega); intro shortfall
      apply peel_bind0 (cfs_loadU64 _ _); intro _; apply peel_bind0 (cfs_loadU64 _ _); intro _; apply peel_bind0 (cfs_loadU64 _ _); intro _; apply peel_bind0 (cfs_loadU64 _ _); intro _
      apply peel_stackAlloc' 8 8 rfl (by decide) (by omega); intro mktArr hArr; apply peel_bind0 (cfs_storeU64_stack (by have : (0 : UInt64).toNat = 0 := rfl; omega)); intro _; apply peel_have
      apply peel_trail (cfs_require _ _) (cfs_nextCursor _) (fun _ => cfs_nextCursor _) (fun _ => cfs_nextCursor _) (cfs_nextCursor _); intro ⟨trailStart, trailCnt⟩
      apply peel_stackAlloc' 40 40 rfl (by decide) (by omega); intro freshCtx hCtx
      have hStCtx : ∀ off v, off.toNat + 8 ≤ 40 → CpiFreeSpec (R12Span dex mkt pfl) 0 (storeU64 freshCtx off v) := fun _ _ _ => cfs_storeU64_stack (by omega)
      apply peel_bind0 (hStCtx 0 progId (by decide)); intro _; apply peel_bind0 (hStCtx 8 mktArr (by decide)); intro _; apply peel_bind0 (hStCtx 16 1 (by decide)); intro _
      apply peel_bind0 (hStCtx 24 trailStart (by decide)); intro _; apply peel_bind0 (hStCtx 32 trailCnt (by decide)); intro _; apply peel_bind' (cfs_checkAllLegsFreshLoop _ _ _ false 8 0 (by decide)) (by omega); intro _
      apply peel_bind0 (cfs_checkedAdd64 _ _); intro _; apply peel_bind0 (cfs_checkedAdd64 _ _); intro _; apply peel_bind0 (cfs_require _ _); intro _; apply peel_bind0 (cfs_loadU64 _ _); intro _; apply peel_bind0 (cfs_loadU64 _ _); intro _
      apply peel_bind' (cfs_mulDiv64 _ _ _) (by omega); intro _; apply peel_bind' (cfs_mulDiv64Ceil _ _ _) (by omega); intro _; apply peel_bind0 (cfs_loadU64 _ _); intro _; apply peel_bind' (cfs_mulDiv64 _ _ _) (by omega); intro _; apply peel_have
      apply peel_ite_rem (cfs_loadU64 _ _) (cfs_loadU64 _ _) (cfs_mulDiv64 _ _ _) (fun _ _ _ => cfs_computeMarginWithFloor _ _ _ _) (cfs_checkedAdd64 _ _) (fun _ _ _ _ => cfs_require _ _) (by omega); intro _; apply peel_have; apply peel_ite <;> intro _
      · apply peel_have; apply peel_ite_1jp (cfs_storeU64_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) hInP); intro _
        apply peel_have; apply peel_ite_2jp (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hInLeg) (cfs_subU64At_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) hInP); intro _
        apply peel_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hInD); intro _; apply peel_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hInD); intro _
        apply peel_bind0 (cfs_loadU8 _ _); intro dec; apply peel_bind0 (cfs_loadU8 _ _); intro bump; exact peel_done (.withCpi mid slotIdx curSlot _ _ _ shortfall freshCtx side dec bump hSlotLt)
      · exact peel_done (.noCpi mid slotIdx curSlot _ _ _ shortfall freshCtx side hSlotLt)) s () s' (by omega) hSpHi k
  have hSpMHi : sM.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSpLeM hSpHi
  cases hTarget with
  | withCpi mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx side dec bump hSlotLt =>
    obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim hkM; have hCpiM' : sM.cpiHandler = defaultCpiHandler := hCpiM.trans hCpi
    have hHdrNotR12 : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → ∀ x : UInt64, inSpanNat a 88 x → ¬ R12Span dex mkt pfl x := fun a ha nda x hx hIn => by
      have ⟨_, _⟩ := (hWf n dex ix progId h0).1 a ha nda
      have hOne : ∀ b (hb : UserSecurity.AccInTx n dex s b) (ndb : s.mem b = ABI.nonDupMarker) sz, s.readU64 (b + ABI.accDataLenOffset) = sz → ¬ inSpanNat (AccountView.dataPtr b) sz.toNat x := fun b hb ndb sz hBLen hin => by
        have ⟨_, hBHi⟩ := (hWf n dex ix progId h0).1 b hb ndb; have hBD := dataPtr_toNat (a := b) (by omega); unfold inSpanNat at hx hin; rw [hBD] at hin
        by_cases heq : a = b; · subst heq; omega
        · have hD := ((hWf n dex ix progId h0).2 a b ha hb nda ndb heq).2; rw [hBLen] at hD; rcases hD with d | d <;> omega
      exact hIn.elim (hOne dex hRDex ndDex DexOff.size hDexLen) (fun h' => h'.elim (fun h352 => hOne mkt hRMkt ndMkt MktOff.size hMktLen (by unfold inSpanNat at h352 ⊢; have : MktOff.size.toNat = 416 := rfl; omega)) (hOne pfl hRPfl ndPfl PflOff.size hPflLen))
    have hHdrPkEq : ∀ a off, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → off.toNat + 32 ≤ 88 → LeanSVM.Verify.readPubkey sM (a + off) = LeanSVM.Verify.readPubkey s (a + off) := fun a off ha nda hOff => by
      have ⟨hLo, hHi⟩ := (hWf n dex ix progId h0).1 a ha nda; have hP : (a + off).toNat = a.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      exact readPubkey_eq_of_mem_agree (by rw [hP]; omega) (by rw [hP]; omega) fun x hxLo hx => hMemM x hxLo (hHdrNotR12 a ha nda x (by unfold inSpanNat at hx ⊢; rw [hP] at hx; omega))
    have hKeyEqM : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → LeanSVM.Verify.readPubkey sM (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) := fun a ha nda => hHdrPkEq a ABI.accKeyOffset ha nda (by decide)
    have hOwnEqM : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → LeanSVM.Verify.readPubkey sM (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => hHdrPkEq a ABI.accOwnerOffset ha nda (by decide)
    have hDK := keyPtr_toNat (a := dex) (by omega); have hTokKeyM := (hKeyEqM tokProg hRTok ndTok).trans hTokKey
    have hGen := defaultCpi_tokenTransferCheckedSigned_general_ok tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump sM sX hCpiM' (by omega) hSpMHi hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hLTLo (by omega) hVpLo (by omega) (by rw [hDK]; omega) (by rw [hDK]; omega) hTokKeyM hX
    have hLenEqM : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → sM.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun a ha nda => by
      have ⟨hLo, hHi⟩ := (hWf n dex ix progId h0).1 a ha nda; have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      exact readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx => hMemM x (by unfold inSpan at hx; rw [h80] at hx; omega) (hHdrNotR12 a ha nda x (by unfold inSpan at hx; unfold inSpanNat; rw [h80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
    have ⟨hVpOwnX, hLTOwnX⟩ := defaultCpi_tokenTransferCheckedSigned_post_owners tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump sM sX hCpiM' (by omega) hSpMHi hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hLTLo (by omega) hVpLo (by omega) hTokKeyM
      (fun hne => by rw [hLenEqM vaultPda hRVp ndVp, hLenEqM liqTok hRLT ndLT]; exact (((hWf n dex ix progId h0).2 vaultPda liqTok hRVp hRLT ndVp ndLT hne).2).elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 10240) h)) (fun h => Or.inr (Nat.le_trans (Nat.le_add_right _ 10240) h))) hX
    have hHdrX := defaultCpi_tokenTransferCheckedSigned_hdr_preserved tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump sM sX hCpiM' (by omega) hSpMHi hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hLTLo (by omega) hVpLo (by omega) hTokKeyM hX
    have hSub448 : (sM.stackSp - 448).toNat = sM.stackSp.toNat - 448 := u64_sub_toNat_noWrap (by have : (448 : UInt64).toNat = 448 := rfl; omega)
    obtain ⟨mLiqPfl, hLPInfo, hM1Info, hSufMem, hLPDisjLT, hSwapSuf⟩ := op12_suffix_spec ctx hSlotLt (by rw [hGen.2.2.1, hSub448]; omega) (by rw [hGen.2.2.1, hSub448]; omega) (fun x hxLo hNR h1 h2 h3 h4 => (hHdrX x hxLo h1 h2 h3 h4).trans (hMemM x hxLo hNR)) kX
    have hPostOwn : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) := fun a ha nda => by
      have ⟨hALo, hAHi⟩ := (hWf n dex ix progId h0).1 a ha nda; have hAO := ownerPtr_toNat (a := a) (by omega)
      exact readPubkey_eq_of_mem_agree (by rw [hAO]; omega) (by rw [hAO]; omega) fun x hxLo hx => hSufMem x hxLo (hHdrNotR12 a ha nda x (by unfold inSpanNat at hx ⊢; rw [hAO] at hx; omega)) fun lp hlp => by
        have ⟨hRLp, ndLp, hLpLen, _⟩ := hLPInfo lp hlp; have ⟨_, hLpHi⟩ := (hWf n dex ix progId h0).1 lp hRLp ndLp; have hLpD := dataPtr_toNat (a := lp) (by omega); intro hin; unfold inSpanNat at hx hin; rw [hAO] at hx; rw [hLpD] at hin
        by_cases heq : a = lp; · subst heq; omega
        · have hD := ((hWf n dex ix progId h0).2 a lp ha hRLp nda ndLp heq).2; rw [hLpLen] at hD; rcases hD with d | d <;> omega
    have hAccNotR12 : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → a ≠ dex → a ≠ mkt → a ≠ pfl → ∀ x, inSpanNat a 253 x → ¬ R12Span dex mkt pfl x :=
      fun a ha nda hD hM hP x hx hIn => hIn.elim (not_inSpanNat_data_of_ne_acc hWf h0 ha hRDex nda ndDex hD hDexLen x hx) (fun h' => h'.elim (fun h352 => not_inSpanNat_data_of_ne_acc hWf h0 ha hRMkt nda ndMkt hM hMktLen x hx (by unfold inSpanNat at h352 ⊢; have : MktOff.size.toNat = 416 := rfl; omega)) (not_inSpanNat_data_of_ne_acc hWf h0 ha hRPfl nda ndPfl hP hPflLen x hx))
    have hDataU32Eq : ∀ a off, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → off.toNat + 4 ≤ 165 → (∀ x, inSpanNat a 253 x → sM.mem x = s.mem x) → sM.readU32 (AccountView.dataPtr a + off) = s.readU32 (AccountView.dataPtr a + off) := fun a off ha nda hOff hEq => by
      have ⟨hLo, hHi⟩ := (hWf n dex ix progId h0).1 a ha nda; have hD := dataPtr_toNat (a := a) (by omega); have hP : (AccountView.dataPtr a + off).toNat = a.toNat + 88 + off.toNat := by rw [u64_add_toNat_noWrap (by rw [hD]; omega), hD]
      exact readU32_eq_of_mem_agree (by rw [hP]; omega) (by rw [hP]; omega) fun x _ hx => hEq x (by unfold inSpanNat at hx ⊢; rw [hP] at hx; omega)
    have hVpMemM : vaultPda ≠ dex → vaultPda ≠ mkt → vaultPda ≠ pfl → ∀ x, inSpanNat vaultPda 253 x → sM.mem x = s.mem x := fun hD hM hP x hx => hMemM x (by unfold inSpanNat at hx; omega) (hAccNotR12 vaultPda hRVp ndVp hD hM hP x hx)
    refine ⟨n, dex, mkt, pfl, liqTok, vaultPda, ix, progId, mLiqPfl, h0, hRDex, hRMkt, hRPfl, hRLT, hRVp, ndDex, ndMkt, ndPfl, ndLT, ndVp,
      hDexLen, hMktLen, hMktMag, hPflLen, hMktDex.symm, hPflDex.symm, hVpKey, hLPInfo, (fun h1 => hM1Info (hModeEqS.trans h1)), ?_,
      Or.inr ⟨(hOwnEqM vaultPda hRVp ndVp).symm.trans hGen.2.2.2.1, (hOwnEqM liqTok hRLT ndLT).symm.trans hGen.2.2.2.2.1, (hPostOwn vaultPda hRVp ndVp).trans hVpOwnX, (hPostOwn liqTok hRLT ndLT).trans hLTOwnX, ?_, ?_, ?_⟩⟩
    · intro dexKey vaultPdaKey hDexK hVpNat _ hVpDel hVpNeD hVpNeM hVpNeP
      let hCpi2 := safeSplCpiHandler dexKey vaultPdaKey; have hVpNatM := (hDataU32Eq vaultPda 109 hRVp ndVp (by decide) (hVpMemM hVpNeD hVpNeM hVpNeP)).trans hVpNat
      exact hRep hCpi2 (hRepM hCpi2 (bind_ok_intro (tokenTransferCheckedSigned_swap_to_safe dexKey vaultPdaKey tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump sM sX hCpiM' (by omega) hSpMHi hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hLTLo (by omega) hVpLo (by omega) (by rw [hDK]; omega) (by rw [hDK]; omega) hTokKeyM hVpNatM (hGen.2.2.2.2.2.2.2.1.mp hVpNatM) ((hDataU32Eq vaultPda 72 hRVp ndVp (by decide) (hVpMemM hVpNeD hVpNeM hVpNeP)).trans hVpDel) (fun _ => (hKeyEqM dex hRDex ndDex).trans hDexK) (fun hne => nonAlias_of_wf_mem hWf h0 hRVp hRLT ndVp ndLT hne (hKeyEqM vaultPda hRVp ndVp) (hKeyEqM liqTok hRLT ndLT)) hX) (hSwapSuf hCpi2)))
    · intro percProgId dexKey vaultPdaKey vaultBump tcb hCaller hVpNeD hVpNeM hVpNeP hOwn hDel hSig
      have hVpD := dataPtr_toNat (a := vaultPda) (by omega); have h32 : (AccountView.dataPtr vaultPda + 32).toNat = vaultPda.toNat + 120 := by rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (32 : UInt64).toNat = 32 := rfl; omega), hVpD]; rfl
      have h1 : (vaultPda + ABI.accIsSignerOffset).toNat = vaultPda.toNat + 1 := by rw [u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]; rfl
      rw [← hKeyEqM dex hRDex ndDex]; exact hGen.2.2.2.2.2.1 percProgId dexKey vaultPdaKey vaultBump tcb (hCallM.trans hCaller) rfl
        (by rw [readPubkey_eq_of_mem_agree (s2 := s) (by rw [h32]; omega) (by rw [h32]; omega) fun x _ hx => hVpMemM hVpNeD hVpNeM hVpNeP x (by unfold inSpanNat at hx ⊢; rw [h32] at hx; omega)]; exact hOwn)
        ((hDataU32Eq vaultPda 72 hRVp ndVp (by decide) (hVpMemM hVpNeD hVpNeM hVpNeP)).trans hDel) (by rw [hVpMemM hVpNeD hVpNeM hVpNeP _ (by unfold inSpanNat; rw [h1]; omega)]; exact hSig)
    · intro x hxLo hND hNM hNP hNLP hNVp hNLT
      have hNR : ¬ R12Span dex mkt pfl x := fun h => h.elim hND (fun h' => h'.elim hNM hNP); rw [hSufMem x hxLo hNR hNLP, hGen.2.2.2.2.2.2.1 x hxLo hNVp hNLT, hMemM x hxLo hNR]
    · intro hLTNat hLTNeD hLTNeM hLTNeP hLTNeLP
      have hLTNotR12 := hAccNotR12 liqTok hRLT ndLT hLTNeD hLTNeM hLTNeP; have hLTMemM : ∀ x, inSpanNat liqTok 253 x → sM.mem x = s.mem x := fun x hx => hMemM x (by unfold inSpanNat at hx; omega) (hLTNotR12 x hx)
      have ⟨hBalLe, hLTM⟩ := hGen.2.2.2.2.2.2.2.2 ((hDataU32Eq liqTok 109 hRLT ndLT (by decide) hLTMemM).trans hLTNat) (fun hne => nonAlias_of_wf_mem hWf h0 hRVp hRLT ndVp ndLT hne (hKeyEqM vaultPda hRVp ndVp) (hKeyEqM liqTok hRLT ndLT))
      have hBalPre := splBalance_eq_of_mem_agree (s1 := sM) (s2 := s) hLTLo (by omega) fun x _ hx => hLTMemM x hx
      have hBalPost := splBalance_eq_of_mem_agree (s1 := s') (s2 := sX) hLTLo (by omega) fun x hxLo hx => hSufMem x hxLo (hLTNotR12 x hx) (fun lp hlp => hLPDisjLT lp hlp (hLTNeLP lp hlp) x hx)
      have hNotVp : ∀ x, inSpanNat liqTok 253 x → ¬ inSpanNat vaultPda 253 x := fun x hxL hxV => by rcases ((hWf n dex ix progId h0).2 liqTok vaultPda hRLT hRVp ndLT ndVp (fun heq => hLTNeVpK (by rw [heq]))).2 with h1 | h2 <;> (unfold inSpanNat at hxL hxV; omega)
      refine ⟨by rw [hBalPost, ← hBalPre]; exact hBalLe, fun x hxLT hNotAmt => ?_⟩
      rw [hSufMem x (by unfold inSpanNat at hxLT; omega) (hLTNotR12 x hxLT) (fun lp hlp => hLPDisjLT lp hlp (hLTNeLP lp hlp) x hxLT), hLTM x hxLT hNotAmt (Or.inr (hNotVp x hxLT)), hLTMemM x hxLT]
  | noCpi mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx side hSlotLt =>
    obtain ⟨mLiqPfl, hLPInfo, hM1Info, hSufMem, _, hSwapSuf⟩ := op12_suffix_spec ctx hSlotLt (by omega) hSpMHi (fun x hxLo hNR _ _ _ _ => hMemM x hxLo hNR) hkM
    exact ⟨n, dex, mkt, pfl, liqTok, vaultPda, ix, progId, mLiqPfl, h0, hRDex, hRMkt, hRPfl, hRLT, hRVp, ndDex, ndMkt, ndPfl, ndLT, ndVp,
      hDexLen, hMktLen, hMktMag, hPflLen, hMktDex.symm, hPflDex.symm, hVpKey, hLPInfo, (fun h1 => hM1Info (hModeEqS.trans h1)),
      (fun _ _ _ _ _ _ _ _ _ => hRep _ (hRepM _ (hSwapSuf _))), Or.inl fun x hxLo hND hNM hNP hNLP => by
        have hNR : ¬ R12Span dex mkt pfl x := fun h => h.elim hND (fun h' => h'.elim hNM hNP); rw [hSufMem x hxLo hNR hNLP, hMemM x hxLo hNR]⟩

end Percolator.Verify.ChainOp12Swap
