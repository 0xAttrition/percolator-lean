/-
  Percolator.Verify.ChainOpInsSwaps
  CPI-Handler Swap & General `defaultCpiHandler` Frame Specs for Ops 8 & 9
  (`handleDepositInsurance`, `handleWithdrawInsurance`). Pure kernel Lean 4.
-/
import Percolator.Verify.ChainOpSplSwaps

namespace Percolator.Verify.ChainOpInsSwaps

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify Percolator Percolator.Program Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainDispatch Percolator.Verify.ChainSplCpi
open Percolator.Verify.ChainSplLaws Percolator.Verify.ChainOpSwap Percolator.Verify.ChainOpFrames Percolator.Verify.ChainOpSplSwaps

/-! ### Section 1: Peeling, CPI-Swap & `TxSlotsWellFormed` Helpers -/

private abbrev Sw {β : Type} (m : SolanaM β) (s s' : SvmState) (b : β) (P : UserSecurity.CpiHandler → Prop) :=
  ∀ h2, m { s with cpiHandler := h2 } = .ok b { s' with cpiHandler := h2 } → P h2

private abbrev P1 {α : Type} (m : SolanaM α) (Q : SvmState → α → Prop) :=
  ∀ {β : Type} {b : β} {s s' : SvmState} {P : UserSecurity.CpiHandler → Prop} {k : α → SolanaM β},
    Sw (m >>= k) s s' b P → (m >>= k) s = .ok b s' → ∃ a, Q s a ∧ k a s = .ok b s' ∧ Sw (k a) s s' b P

section Peel
variable {α β : Type} {b : β} {s s' : SvmState} {P : UserSecurity.CpiHandler → Prop}

private theorem peel_bind {m : SolanaM α} {k : α → SolanaM β} (w : Sw (m >>= k) s s' b P) (hm : CpiFree m) (h : (m >>= k) s = .ok b s') :
    ∃ a s1, m s = .ok a s1 ∧ k a s1 = .ok b s' ∧ Sw (k a) s1 s' b P := by
  obtain ⟨a, s1, h1, hk⟩ := bind_ok_elim h; exact ⟨a, s1, h1, hk, fun h2 hk2 => w h2 (bind_ok_intro (hm h2 s s1 a h1) hk2)⟩

private theorem pp {m : SolanaM α} {k : α → SolanaM β} {Q : α → Prop}
    (w : Sw (m >>= k) s s' b P) (hm : CpiFree m) (hS : ∀ a s1, m s = .ok a s1 → Q a ∧ s1 = s) (h : (m >>= k) s = .ok b s') :
    ∃ a, Q a ∧ k a s = .ok b s' ∧ Sw (k a) s s' b P := by
  obtain ⟨a, s1, h1, hk, w'⟩ := peel_bind w hm h; obtain ⟨hQ, rfl⟩ := hS a s1 h1; exact ⟨a, hQ, hk, w'⟩

private theorem peel_cfs {m : SolanaM α} {k : α → SolanaM β} {R : UInt64 → Prop} {d : Nat}
    (w : Sw (m >>= k) s s' b P) (hm : CpiFreeSpec R d m) (hLo : d ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : (m >>= k) s = .ok b s') :
    ∃ a s1, s1.cpiHandler = s.cpiHandler ∧ s1.callerProgramId = s.callerProgramId ∧ s1.stackSp.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ s1.stackSp.toNat + d ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s1.mem x = s.mem x) ∧ k a s1 = .ok b s' ∧ Sw (k a) s1 s' b P := by
  obtain ⟨a, s1, h1, hk, w'⟩ := peel_bind w hm.1 h; have ⟨hC, hP, hLe, hDr, hM⟩ := hm.2 s a s1 hLo hHi h1; exact ⟨a, s1, hC, hP, hLe, hDr, hM, hk, w'⟩

private theorem peel_cfs0 {m : SolanaM α} {k : α → SolanaM β} {R : UInt64 → Prop}
    (w : Sw (m >>= k) s s' b P) (hm : CpiFreeSpec R 0 m) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : (m >>= k) s = .ok b s') :
    ∃ a s1, s1.cpiHandler = s.cpiHandler ∧ s1.callerProgramId = s.callerProgramId ∧ s1.stackSp = s.stackSp ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s1.mem x = s.mem x) ∧ k a s1 = .ok b s' ∧ Sw (k a) s1 s' b P := by
  obtain ⟨a, s1, hC, hP, hLe, hDr, hM, hk, w'⟩ := peel_cfs w hm (Nat.zero_le _) hHi h; exact ⟨a, s1, hC, hP, UInt64.toNat_inj.mp (by omega), hM, hk, w'⟩

private theorem peel_ite_pure {c : Prop} [Decidable c] {m1 m2 : SolanaM α} {jp : α → SolanaM β}
    (w : Sw (if c then m1 >>= jp else m2 >>= jp) s s' b P) (h : (if c then m1 >>= jp else m2 >>= jp) s = .ok b s')
    (h1 : c → ∀ k, Sw (m1 >>= k) s s' b P → (m1 >>= k) s = .ok b s' → ∃ a, k a s = .ok b s' ∧ Sw (k a) s s' b P)
    (h2 : ¬ c → ∀ k, Sw (m2 >>= k) s s' b P → (m2 >>= k) s = .ok b s' → ∃ a, k a s = .ok b s' ∧ Sw (k a) s s' b P) :
    ∃ a, jp a s = .ok b s' ∧ Sw (jp a) s s' b P := by
  by_cases hc : c <;> (simp only [hc, ↓reduceIte] at h w; first | exact h1 hc jp w h | exact h2 hc jp w h)

private theorem peel_ite_2 {α1 α2 : Type} {c : Prop} [Decidable c] {m1a : SolanaM α1} {m1b : α1 → SolanaM α} {m2a : SolanaM α2} {m2b : α2 → SolanaM α} {jp : α → SolanaM β} {Q : α → SvmState → Prop}
    (w : Sw (if c then m1a >>= fun x => m1b x >>= jp else m2a >>= fun x => m2b x >>= jp) s s' b P) (h : (if c then m1a >>= fun x => m1b x >>= jp else m2a >>= fun x => m2b x >>= jp) s = .ok b s')
    (h1 : c → ∀ k, Sw (m1a >>= fun x => m1b x >>= k) s s' b P → (m1a >>= fun x => m1b x >>= k) s = .ok b s' → ∃ a s1, Q a s1 ∧ k a s1 = .ok b s' ∧ Sw (k a) s1 s' b P)
    (h2 : ¬ c → ∀ k, Sw (m2a >>= fun x => m2b x >>= k) s s' b P → (m2a >>= fun x => m2b x >>= k) s = .ok b s' → ∃ a s1, Q a s1 ∧ k a s1 = .ok b s' ∧ Sw (k a) s1 s' b P) :
    ∃ a s1, Q a s1 ∧ jp a s1 = .ok b s' ∧ Sw (jp a) s1 s' b P := by
  by_cases hc : c <;> (simp only [hc, ↓reduceIte] at h w; first | exact h1 hc jp w h | exact h2 hc jp w h)

private theorem peel_ite_56 {a1 a2 a3 a4 b1 b2 b3 b4 b5 : Type} {c : Prop} [Decidable c]
    {m1 : SolanaM a1} {m2 : a1 → SolanaM a2} {m3 : a1 → a2 → SolanaM a3} {m4 : a1 → a2 → a3 → SolanaM a4} {m5 : a1 → a2 → a3 → a4 → SolanaM α}
    {n1 : SolanaM b1} {n2 : b1 → SolanaM b2} {n3 : b1 → b2 → SolanaM b3} {n4 : b1 → b2 → b3 → SolanaM b4} {n5 : b1 → b2 → b3 → b4 → SolanaM b5} {n6 : b1 → b2 → b3 → b4 → b5 → SolanaM α}
    {jp : α → SolanaM β} {Q : α → SvmState → Prop}
    (w : Sw (if c then m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 => m4 x1 x2 x3 >>= fun x4 => m5 x1 x2 x3 x4 >>= jp else n1 >>= fun y1 => n2 y1 >>= fun y2 => n3 y1 y2 >>= fun y3 => n4 y1 y2 y3 >>= fun y4 => n5 y1 y2 y3 y4 >>= fun y5 => n6 y1 y2 y3 y4 y5 >>= jp) s s' b P)
    (h : (if c then m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 => m4 x1 x2 x3 >>= fun x4 => m5 x1 x2 x3 x4 >>= jp else n1 >>= fun y1 => n2 y1 >>= fun y2 => n3 y1 y2 >>= fun y3 => n4 y1 y2 y3 >>= fun y4 => n5 y1 y2 y3 y4 >>= fun y5 => n6 y1 y2 y3 y4 y5 >>= jp) s = .ok b s')
    (h1 : c → ∀ k, Sw (m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 => m4 x1 x2 x3 >>= fun x4 => m5 x1 x2 x3 x4 >>= k) s s' b P → (m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 => m4 x1 x2 x3 >>= fun x4 => m5 x1 x2 x3 x4 >>= k) s = .ok b s' → ∃ a s1, Q a s1 ∧ k a s1 = .ok b s' ∧ Sw (k a) s1 s' b P)
    (h2 : ¬ c → ∀ k, Sw (n1 >>= fun y1 => n2 y1 >>= fun y2 => n3 y1 y2 >>= fun y3 => n4 y1 y2 y3 >>= fun y4 => n5 y1 y2 y3 y4 >>= fun y5 => n6 y1 y2 y3 y4 y5 >>= k) s s' b P → (n1 >>= fun y1 => n2 y1 >>= fun y2 => n3 y1 y2 >>= fun y3 => n4 y1 y2 y3 >>= fun y4 => n5 y1 y2 y3 y4 >>= fun y5 => n6 y1 y2 y3 y4 y5 >>= k) s = .ok b s' → ∃ a s1, Q a s1 ∧ k a s1 = .ok b s' ∧ Sw (k a) s1 s' b P) :
    ∃ a s1, Q a s1 ∧ jp a s1 = .ok b s' ∧ Sw (jp a) s1 s' b P := by
  by_cases hc : c <;> (simp only [hc, ↓reduceIte] at h w; first | exact h1 hc jp w h | exact h2 hc jp w h)

private theorem peel_ite_80 {a1 a2 a3 a4 a5 a6 a7 : Type} {c : Prop} [Decidable c]
    {m1 : SolanaM a1} {m2 : a1 → SolanaM a2} {m3 : a1 → a2 → SolanaM a3} {m4 : a1 → a2 → a3 → SolanaM a4} {m5 : a1 → a2 → a3 → a4 → SolanaM a5}
    {m6 : a1 → a2 → a3 → a4 → a5 → SolanaM a6} {m7 : a1 → a2 → a3 → a4 → a5 → a6 → SolanaM a7} {m8 : a1 → a2 → a3 → a4 → a5 → a6 → a7 → SolanaM Unit}
    {jp : Unit → SolanaM β} {Q : SvmState → Prop}
    (w : Sw (if c then m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 => m4 x1 x2 x3 >>= fun x4 => m5 x1 x2 x3 x4 >>= fun x5 => m6 x1 x2 x3 x4 x5 >>= fun x6 => m7 x1 x2 x3 x4 x5 x6 >>= fun x7 => m8 x1 x2 x3 x4 x5 x6 x7 >>= jp else jp ()) s s' b P)
    (h : (if c then m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 => m4 x1 x2 x3 >>= fun x4 => m5 x1 x2 x3 x4 >>= fun x5 => m6 x1 x2 x3 x4 x5 >>= fun x6 => m7 x1 x2 x3 x4 x5 x6 >>= fun x7 => m8 x1 x2 x3 x4 x5 x6 x7 >>= jp else jp ()) s = .ok b s')
    (h1 : c → ∀ k, Sw (m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 => m4 x1 x2 x3 >>= fun x4 => m5 x1 x2 x3 x4 >>= fun x5 => m6 x1 x2 x3 x4 x5 >>= fun x6 => m7 x1 x2 x3 x4 x5 x6 >>= fun x7 => m8 x1 x2 x3 x4 x5 x6 x7 >>= k) s s' b P → (m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 => m4 x1 x2 x3 >>= fun x4 => m5 x1 x2 x3 x4 >>= fun x5 => m6 x1 x2 x3 x4 x5 >>= fun x6 => m7 x1 x2 x3 x4 x5 x6 >>= fun x7 => m8 x1 x2 x3 x4 x5 x6 x7 >>= k) s = .ok b s' → ∃ s1, Q s1 ∧ k () s1 = .ok b s' ∧ Sw (k ()) s1 s' b P)
    (h2 : ¬ c → Q s) : ∃ s1, Q s1 ∧ jp () s1 = .ok b s' ∧ Sw (jp ()) s1 s' b P := by
  by_cases hc : c <;> (simp only [hc, ↓reduceIte] at h w; first | exact h1 hc jp w h | exact ⟨s, h2 hc, h, w⟩)

private theorem p_nd {a} : P1 (Program.requireNonDup a) (fun s _ => s.mem a = ABI.nonDupMarker) := fun w h => pp w (cfs_requireNonDup (R := fun _ => False) a).1 (fun _ _ => perc_requireNonDup_ok) h
private theorem p_req {c e} : P1 (SolanaM.require c e) (fun _ _ => c = true) := fun w h => pp w (cpiFree_require c e) (fun _ _ => UserSecurity.require_ok_elim) h
private theorem p_sig {a} : P1 (Program.requireSigner a) (fun s _ => s.mem (a + ABI.accIsSignerOffset) ≠ 0) := fun w h => pp w (cfs_requireSigner (R := fun _ => False) a).1 (fun _ _ h => let ⟨a, b⟩ := UserSecurity.requireSigner_ok_pure h; ⟨b, a⟩) h
private theorem p_wr {a} : P1 (Program.requireWritable a) (fun _ _ => True) := fun w h => pp w (cfs_requireWritable (R := fun _ => False) a).1 (fun _ _ h => ⟨trivial, UserSecurity.requireWritable_ok_pure h⟩) h
private theorem p_cm {a pid sz mag} : P1 (Program.checkOwnedMagic a pid sz mag) (fun s _ => s.readU64 (a + ABI.accDataLenOffset) = sz ∧ s.readU32 (AccountView.dataPtr a) = mag) := fun w h => pp w (cfs_checkOwnedMagic (R := fun _ => False) a pid sz mag).1 (fun _ _ h => let ⟨hs, _, hL, hM⟩ := UserSecurity.checkOwnedMagic_ok_pure h; ⟨⟨hL, hM⟩, hs⟩) h
private theorem p_keq {a b0 err} : P1 (Program.requireKeyEq a b0 err) (fun s _ => LeanSVM.Verify.readPubkey s a = LeanSVM.Verify.readPubkey s b0) := fun w h => pp w (cfs_requireKeyEq (R := fun _ => False) a b0 err).1 (fun _ _ h => let ⟨hs, hq⟩ := requireKeyEq_ok h; ⟨hq, hs⟩) h
private theorem p_kne {a b0 err} : P1 (Program.requireKeyNe a b0 err) (fun s _ => LeanSVM.Verify.readPubkey s a ≠ LeanSVM.Verify.readPubkey s b0) := fun w h => pp w (cfs_requireKeyNe (R := fun _ => False) a b0 err).1 (fun _ _ h => let ⟨hs, hq⟩ := requireKeyNe_ok h; ⟨hq, hs⟩) h
private theorem p_dvm {dData mint vp tok} : P1 (Program.checkDexVaultAndMint dData mint vp tok) (fun s _ => LeanSVM.Verify.readPubkey s (AccountView.keyPtr vp) = LeanSVM.Verify.readPubkey s (dData + DexOff.vaultPda) ∧ LeanSVM.Verify.readPubkey s (AccountView.keyPtr tok) = splTokenProgId) := fun w h => pp w (cfs_checkDexVaultAndMint (R := fun _ => False) dData mint vp tok).1 (fun _ _ h => let ⟨hs, _, hV, hT⟩ := checkDexVaultAndMint_ok h; ⟨⟨hV, hT⟩, hs⟩) h
private theorem p_u8 {p off} : P1 (loadU8 p off) (fun s v => v = s.readU8 (p + off)) := fun w h => pp w (cpiFree_loadU8 p off) (fun _ _ => UserSecurity.loadU8_ok_pure) h
private theorem p_u32 {p off} : P1 (loadU32 p off) (fun s v => v = s.readU32 (p + off)) := fun w h => pp w (cpiFree_loadU32 p off) (fun _ _ => UserSecurity.loadU32_ok_pure) h
private theorem p_u64 {p off} : P1 (loadU64 p off) (fun s v => v = s.readU64 (p + off)) := fun w h => pp w (cpiFree_loadU64 p off) (fun _ _ => UserSecurity.loadU64_ok_pure) h
private theorem p_pure {a : α} : P1 (pure a) (fun _ v => v = a) := fun w h => pp w (cpiFree_pure a) (fun _ _ h => by cases h; exact ⟨rfl, rfl⟩) h
end Peel

private theorem parseStrict8_nonDup {input err : UInt64} {a0 a1 a2 a3 a4 a5 a6 a7 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict8 input err s = .ok (a0, a1, a2, a3, a4, a5, a6, a7, ix, progId) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker ∧ s.mem a3 = ABI.nonDupMarker ∧
    s.mem a4 = ABI.nonDupMarker ∧ s.mem a5 = ABI.nonDupMarker ∧ s.mem a6 = ABI.nonDupMarker ∧ s.mem a7 = ABI.nonDupMarker := by
  unfold parseStrict8 at h; obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _, _, h⟩ := bind_ok_elim h
  have st : ∀ {β : Type} {res : β} {a : AccountView} {k : Unit → SolanaM β} {s1 : SvmState}, (AccountView.requireNonDup a err >>= k) s1 = .ok res s → s1.mem a = ABI.nonDupMarker ∧ k () s1 = .ok res s := fun h0 => by
    obtain ⟨_, s2, hnd, hk⟩ := bind_ok_elim h0; rw [AccountView.requireNonDup_ok_iff] at hnd; rcases hnd with ⟨hnd, rfl⟩; exact ⟨hnd, hk⟩
  obtain ⟨h0, h⟩ := st h; obtain ⟨h1, h⟩ := st h; obtain ⟨h2, h⟩ := st h; obtain ⟨h3, h⟩ := st h
  obtain ⟨h4, h⟩ := st h; obtain ⟨h5, h⟩ := st h; obtain ⟨h6, h⟩ := st h; obtain ⟨h7, h⟩ := st h; cases h; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private theorem dataOff_toNat {a off : UInt64} (h : a.toNat + 88 + off.toNat < 2 ^ 64) : (AccountView.dataPtr a + off).toNat = a.toNat + 88 + off.toNat := by
  have hD := dataPtr_toNat (a := a) (by omega); rw [u64_add_toNat_noWrap (by rw [hD]; omega), hD]

private theorem readKey_of_hdr {s1 s2 : SvmState} {a : AccountView} (hLo : ACC_MEM_LO.toNat ≤ a.toNat) (hHi : a.toNat + 88 < 2 ^ 64) (hMem : ∀ x, inSpanNat a 88 x → s1.mem x = s2.mem x) :
    LeanSVM.Verify.readPubkey s1 (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s2 (AccountView.keyPtr a) := by
  have hK := keyPtr_toNat (a := a) hHi; exact readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x _ hx => hMem x (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega)

private theorem readOwn_of_hdr {s1 s2 : SvmState} {a : AccountView} (hLo : ACC_MEM_LO.toNat ≤ a.toNat) (hHi : a.toNat + 88 < 2 ^ 64) (hMem : ∀ x, inSpanNat a 88 x → s1.mem x = s2.mem x) :
    LeanSVM.Verify.readPubkey s1 (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s2 (AccountView.ownerPtr a) := by
  have hO := ownerPtr_toNat (a := a) hHi; exact readPubkey_eq_of_mem_agree (by rw [hO]; omega) (by rw [hO]; omega) fun x _ hx => hMem x (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega)

section Wf
variable {s : SvmState} {input : Ptr} {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}

private theorem not_data_of_hdr (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b) (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker)
    {sz : UInt64} (hBLen : s.readU64 (b + ABI.accDataLenOffset) = sz) {sz' : Nat} (hLe : sz' ≤ sz.toNat) {x : UInt64} (hx : inSpanNat a 88 x) : ¬ inSpanNat (AccountView.dataPtr b) sz' x := by
  have ⟨_, hAHi⟩ := (hWf n acc0 ix progId hP0).1 a ha nda; have ⟨_, hBHi⟩ := (hWf n acc0 ix progId hP0).1 b hb ndb
  have hBD := dataPtr_toNat (a := b) (by omega); intro hin; unfold inSpanNat at hx hin; rw [hBD] at hin
  by_cases heq : a = b
  · subst heq; omega
  · have hDisj := ((hWf n acc0 ix progId hP0).2 a b ha hb nda ndb heq).2; rw [hBLen] at hDisj; rcases hDisj with h1 | h2 <;> omega

private theorem not_data_253_of_ne (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b) (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker) (hne : a ≠ b)
    {sz : UInt64} (hBLen : s.readU64 (b + ABI.accDataLenOffset) = sz) {sz' : Nat} (hLe : sz' ≤ sz.toNat) (x : UInt64) (hx : inSpanNat a 253 x) : ¬ inSpanNat (AccountView.dataPtr b) sz' x :=
  fun hin => not_inSpanNat_data_of_ne_acc hWf hP0 ha hb nda ndb hne hBLen x hx (by unfold inSpanNat at hin ⊢; omega)

private theorem wf_disj_10240 {sM : SvmState} (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b) (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker)
    (hMa : ∀ x, inSpanNat a 88 x → sM.mem x = s.mem x) (hMb : ∀ x, inSpanNat b 88 x → sM.mem x = s.mem x) (hne : a ≠ b) :
    a.toNat + 88 + (sM.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨ b.toNat + 88 + (sM.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat := by
  have ⟨_, hAHi⟩ := (hWf n acc0 ix progId hP0).1 a ha nda; have ⟨_, hBHi⟩ := (hWf n acc0 ix progId hP0).1 b hb ndb
  have hLen : ∀ (c : AccountView), c.toNat + 88 < 2 ^ 64 → (∀ x, inSpanNat c 88 x → sM.mem x = s.mem x) → sM.readU64 (c + ABI.accDataLenOffset) = s.readU64 (c + ABI.accDataLenOffset) := fun c hHi hMc => by
    have h80 : (c + ABI.accDataLenOffset).toNat = c.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    exact readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx => hMc x (by unfold inSpan at hx; unfold inSpanNat; rw [h80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  rw [hLen a (by omega) hMa, hLen b (by omega) hMb]
  exact (((hWf n acc0 ix progId hP0).2 a b ha hb nda ndb hne).2).elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 10240) h)) (fun h => Or.inr (Nat.le_trans (Nat.le_add_right _ 10240) h))

private theorem wf_not_253 (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b) (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker) (hne : a ≠ b)
    (x : UInt64) (hxA : inSpanNat a 253 x) : ¬ inSpanNat b 253 x := fun hxB => by
  have hDisj := ((hWf n acc0 ix progId hP0).2 a b ha hb nda ndb hne).2; unfold inSpanNat at hxA hxB; rcases hDisj with h1 | h2 <;> omega

private theorem not_off8_of_safe (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b) (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker)
    {sz : UInt64} (hBLen : s.readU64 (b + ABI.accDataLenOffset) = sz) {off : UInt64} (hfit : off.toNat + 8 ≤ sz.toNat) (hoff : off.toNat = 80 ∨ 160 ≤ off.toNat)
    {x : UInt64} (hx : inSpanNat a 88 x ∨ inSpanNat (AccountView.dataPtr a + 32) 44 x ∨ inSpanNat (AccountView.dataPtr a + 109) 4 x) : ¬ inSpanNat (AccountView.dataPtr b + off) 8 x := fun hin => by
  have ⟨_, hAHi⟩ := (hWf n acc0 ix progId hP0).1 a ha nda; have ⟨_, hBHi⟩ := (hWf n acc0 ix progId hP0).1 b hb ndb
  have h32 : (32 : UInt64).toNat = 32 := rfl; have h109 : (109 : UInt64).toNat = 109 := rfl
  have hA32 := dataOff_toNat (a := a) (off := 32) (by omega); have hA109 := dataOff_toNat (a := a) (off := 109) (by omega)
  have hBO := dataOff_toNat (a := b) (off := off) (by rw [hBLen] at hBHi; omega)
  unfold inSpanNat at hx hin; rw [hBO] at hin; rw [hA32, hA109] at hx
  by_cases heq : a = b
  · subst heq; rcases hx with h | h | h <;> omega
  · have hDisj := ((hWf n acc0 ix progId hP0).2 a b ha hb nda ndb heq).2; rw [hBLen] at hDisj; rcases hDisj with d | d <;> rcases hx with h | h | h <;> omega
end Wf

/-! ### Section 2: Op 8 (`handleDepositInsurance`) -/

private theorem op8_after_transfer
    {input : Ptr} {n : UInt64} {dex lp lpTok mint vaultPda tokProg : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {amt : UInt64} {dec : UInt8} {s sM s' : SvmState} {Rpre Rsuf : UInt64 → Prop} {dsuf : Nat} {suf : SolanaM Unit} {P : UserSecurity.CpiHandler → Prop}
    (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, dex, ix, progId) s)
    (hRLp : UserSecurity.AccInTx n dex s lp) (hRLT : UserSecurity.AccInTx n dex s lpTok) (hRMint : UserSecurity.AccInTx n dex s mint) (hRVp : UserSecurity.AccInTx n dex s vaultPda) (hRTok : UserSecurity.AccInTx n dex s tokProg)
    (ndLp : s.mem lp = ABI.nonDupMarker) (ndLT : s.mem lpTok = ABI.nonDupMarker) (ndMint : s.mem mint = ABI.nonDupMarker) (ndVp : s.mem vaultPda = ABI.nonDupMarker) (ndTok : s.mem tokProg = ABI.nonDupMarker)
    (hTokKey : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId) (hLTNeVp : lpTok ≠ vaultPda)
    (hCpiM : sM.cpiHandler = defaultCpiHandler) (hSpMLo : 512 + dsuf ≤ sM.stackSp.toNat) (hSpMHi : sM.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMemMs : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ Rpre x → sM.mem x = s.mem x)
    (hNotPreHdr : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → ∀ x, inSpanNat a 88 x → ¬ Rpre x)
    (hNotSufHdr : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → ∀ x, inSpanNat a 88 x → ¬ Rsuf x)
    (hVp109Pre : ∀ x, inSpanNat (AccountView.dataPtr vaultPda + 109) 4 x → ¬ Rpre x) (hSuf : CpiFreeSpec Rsuf dsuf suf)
    (hOk : (CPI.tokenTransferChecked tokProg lpTok mint vaultPda lp amt dec >>= fun _ => suf) sM = .ok () s')
    (hSw : Sw (CPI.tokenTransferChecked tokProg lpTok mint vaultPda lp amt dec >>= fun _ => suf) sM s' () P) :
    LeanSVM.Verify.readPubkey s (AccountView.ownerPtr lpTok) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
    LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr lpTok) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
    (LeanSVM.Verify.readPubkey sM (AccountView.dataPtr lpTok + 32) = LeanSVM.Verify.readPubkey sM (AccountView.keyPtr lp) ∨ sM.readU32 (AccountView.dataPtr lpTok + 72) = 1) ∧
    (∀ dexKey vaultPdaKey, s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 → P (safeSplCpiHandler dexKey vaultPdaKey)) ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ Rpre x → ¬ Rsuf x → ¬ inSpanNat lpTok 253 x → ¬ inSpanNat vaultPda 253 x → s'.mem x = s.mem x) ∧
    (s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 → (∀ x, inSpanNat vaultPda 253 x → ¬ Rpre x) → (∀ x, inSpanNat vaultPda 253 x → ¬ Rsuf x) →
      UserSecurity.splBalance s vaultPda ≤ UserSecurity.splBalance s' vaultPda ∧ (∀ x, inSpanNat vaultPda 253 x → ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x → s'.mem x = s.mem x)) := by
  obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim hOk
  have ⟨hLpLo, hLpHi⟩ := (hWf n dex ix progId hP0).1 lp hRLp ndLp; have ⟨hLTLo, hLTHi⟩ := (hWf n dex ix progId hP0).1 lpTok hRLT ndLT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint; have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hHdrM : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → ∀ x, inSpanNat a 88 x → sM.mem x = s.mem x :=
    fun a ha nda x hx => have ⟨hALo, _⟩ := (hWf n dex ix progId hP0).1 a ha nda; hMemMs x (by unfold inSpanNat at hx; omega) (hNotPreHdr a ha nda x hx)
  have hTokKeyM := (readKey_of_hdr hTokLo (by omega) (hHdrM tokProg hRTok ndTok)).trans hTokKey
  have hGen := defaultCpi_tokenTransferChecked_general_ok tokProg lpTok mint vaultPda lp amt dec sM sX hCpiM (by omega) hSpMHi hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokKeyM hX
  have hSub376 : (sM.stackSp - 376).toNat = sM.stackSp.toNat - 376 := u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
  have ⟨_, _, _, _, hSufM⟩ := hSuf.2 sX () s' (by rw [hGen.2.2.1, hSub376]; omega) (by rw [hGen.2.2.1, hSub376]; omega) kX
  have ⟨hLTOwnX, hVpOwnX, _⟩ := defaultCpi_tokenTransferChecked_post_owners tokProg lpTok mint vaultPda lp amt dec sM sX hCpiM (by omega) hSpMHi hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokKeyM
    (wf_disj_10240 hWf hP0 hRLT hRVp ndLT ndVp (hHdrM lpTok hRLT ndLT) (hHdrM vaultPda hRVp ndVp)) hX
  have hPostOwn : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) :=
    fun a ha nda => have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; readOwn_of_hdr hALo (by omega) fun x hx => hSufM x (by unfold inSpanNat at hx; omega) (hNotSufHdr a ha nda x hx)
  have hVp109Eq : sM.readU32 (AccountView.dataPtr vaultPda + 109) = s.readU32 (AccountView.dataPtr vaultPda + 109) := by
    have : (109 : UInt64).toNat = 109 := rfl; have h109 := dataOff_toNat (a := vaultPda) (off := 109) (by omega)
    exact readU32_eq_of_mem_agree (by rw [h109]; omega) (by rw [h109]; omega) fun x hxLo hx => hMemMs x hxLo (hVp109Pre x hx)
  have hNA : lpTok ≠ vaultPda → _ := fun hne => nonAlias_of_wf_mem hWf hP0 hRLT hRVp ndLT ndVp hne (readKey_of_hdr hLTLo (by omega) (hHdrM lpTok hRLT ndLT)) (readKey_of_hdr hVpLo (by omega) (hHdrM vaultPda hRVp ndVp))
  refine ⟨(readOwn_of_hdr hLTLo (by omega) (hHdrM lpTok hRLT ndLT)).symm.trans hGen.2.2.2.1, (readOwn_of_hdr hVpLo (by omega) (hHdrM vaultPda hRVp ndVp)).symm.trans hGen.2.2.2.2.1,
    (hPostOwn lpTok hRLT ndLT).trans hLTOwnX, (hPostOwn vaultPda hRVp ndVp).trans hVpOwnX, hGen.2.2.2.2.2.2.1,
    fun dexKey vaultPdaKey hVpNat => have hVpNatM := hVp109Eq.trans hVpNat; hSw _ (bind_ok_intro (tokenTransferChecked_swap_to_safe dexKey vaultPdaKey tokProg lpTok mint vaultPda lp amt dec sM sX hCpiM (by omega) hSpMHi hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokKeyM (hGen.2.2.2.2.2.2.2.2.1.mpr hVpNatM) hVpNatM hNA hX) (hSuf.1 _ sX s' () kX)),
    fun x hxLo hNP hNS hNLT hNVp => by rw [hSufM x hxLo hNS, hGen.2.2.2.2.2.2.2.1 x hxLo hNLT hNVp, hMemMs x hxLo hNP],
    fun hVpNat hNPreVp hNSufVp => by
      have ⟨hBalLe, hVpM⟩ := hGen.2.2.2.2.2.2.2.2.2 (hVp109Eq.trans hVpNat) hNA
      have hBalPre := splBalance_eq_of_mem_agree (s1 := sM) (s2 := s) hVpLo (by omega) fun x hxLo hx => hMemMs x hxLo (hNPreVp x hx)
      have hBalPost := splBalance_eq_of_mem_agree (s1 := s') (s2 := sX) hVpLo (by omega) fun x hxLo hx => hSufM x hxLo (hNSufVp x hx)
      refine ⟨by rw [hBalPost, ← hBalPre]; exact hBalLe, fun x hxVp hNotAmt => ?_⟩
      rw [hSufM x (by unfold inSpanNat at hxVp; omega) (hNSufVp x hxVp), hVpM x hxVp hNotAmt (Or.inr (wf_not_253 hWf hP0 hRVp hRLT ndVp ndLT hLTNeVp.symm x hxVp)), hMemMs x (by unfold inSpanNat at hxVp; omega) (hNPreVp x hxVp)]⟩

theorem op8_swap_or_general
    {input : Ptr} {s s' : SvmState} (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleDepositInsurance input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt receipt lp lpTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧ UserSecurity.AccInTx n dex s receipt ∧ UserSecurity.AccInTx n dex s lp ∧ UserSecurity.AccInTx n dex s lpTok ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem lp = ABI.nonDupMarker ∧ s.mem lpTok = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧ s.mem (lp + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧ s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧ s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      (∃ mint tokProg, Input.parse8 input s = .ok (dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId) s) ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr mkt + MktOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr lpTok) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr lpTok) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      (s.readU64 (lpTok + ABI.accDataLenOffset) ≠ InsOff.size → LeanSVM.Verify.readPubkey s (AccountView.dataPtr lpTok + 32) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr lp) ∨ s.readU32 (AccountView.dataPtr lpTok + 72) = 1) ∧
      (∀ dexKey vaultPdaKey, s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 → Program.handleDepositInsurance input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } = .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      ((∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → ¬ inSpanNat (AccountView.dataPtr mkt) 352 x → ¬ inSpanNat lpTok 253 x → ¬ inSpanNat vaultPda 253 x → s'.mem x = s.mem x) ∨
       (s.mem receipt = ABI.nonDupMarker ∧ s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
        (s.readU32 (AccountView.dataPtr receipt) = 0 ∨ LeanSVM.Verify.readPubkey s (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt)) ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → ¬ inSpanNat (AccountView.dataPtr mkt) 352 x → ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x → ¬ inSpanNat lpTok 253 x → ¬ inSpanNat vaultPda 253 x → s'.mem x = s.mem x))) ∧
      (s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 → vaultPda ≠ dex → vaultPda ≠ mkt → (s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size → vaultPda ≠ receipt) →
        UserSecurity.splBalance s vaultPda ≤ UserSecurity.splBalance s' vaultPda ∧ (∀ x : UInt64, inSpanNat vaultPda 253 x → ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x → s'.mem x = s.mem x)) := by
  have hSw : Sw (Program.handleDepositInsurance input) s s' () (fun h2 => Program.handleDepositInsurance input { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := fun _ h => h
  unfold Program.handleDepositInsurance at hCall hSw
  obtain ⟨⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId⟩, h0, k, hSw⟩ := pp (Q := fun r => Input.parse8 input s = .ok r s) hSw (cfs_parse8 (R := fun _ => False) input).1 (fun _ _ h => let hs := UserSecurity.parse8_ok_pure h; ⟨hs ▸ h, hs⟩) hCall
  obtain ⟨n, hP0, _, hRDex, hRMkt, hRRec, hRLp, hRLT, hRMint, hRVp, hRTok⟩ := UserSecurity.parse8_reach h0
  obtain ⟨_, ndDex, k, hSw⟩ := p_nd hSw k; obtain ⟨_, ndMkt, k, hSw⟩ := p_nd hSw k; obtain ⟨_, ndLp, k, hSw⟩ := p_nd hSw k; obtain ⟨_, ndLT, k, hSw⟩ := p_nd hSw k
  obtain ⟨_, ndMint, k, hSw⟩ := p_nd hSw k; obtain ⟨_, ndVp, k, hSw⟩ := p_nd hSw k; obtain ⟨_, ndTok, k, hSw⟩ := p_nd hSw k; obtain ⟨_, _, k, hSw⟩ := p_req hSw k
  obtain ⟨_, hLpSig, k, hSw⟩ := p_sig hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k
  obtain ⟨_, ⟨hDexLen, _⟩, k, hSw⟩ := p_cm hSw k; obtain ⟨_, ⟨hMktLen, hMktMag⟩, k, hSw⟩ := p_cm hSw k; obtain ⟨_, hMktDex, k, hSw⟩ := p_keq hSw k
  obtain ⟨_, ⟨hVpKey, hTokKey⟩, k, hSw⟩ := p_dvm hSw k; obtain ⟨_, hLTNeVpK, k, hSw⟩ := p_kne hSw k; obtain ⟨_, _, k, hSw⟩ := p_u8 hSw k
  obtain ⟨_, _, k, hSw⟩ := p_req hSw k; obtain ⟨amt, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_req hSw k
  obtain ⟨donate, k, hSw⟩ := peel_ite_pure hSw k (fun _ _ w h => let ⟨v, _, hk, w⟩ := p_u8 w h; ⟨v, hk, w⟩) (fun _ _ w h => let ⟨v, _, hk, w⟩ := p_pure w h; ⟨v, hk, w⟩)
  obtain ⟨dec, _, k, hSw⟩ := p_u8 hSw k
  have ⟨_, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex; have ⟨_, hMktHi⟩ := (hWf n dex ix progId hP0).1 mkt hRMkt ndMkt
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [dataPtr_toNat (a := dex) (by omega)]; rw [hDexLen] at hDexHi; omega
  have hMNW352 : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64 := by rw [dataPtr_toNat (a := mkt) (by omega)]; rw [hMktLen] at hMktHi; have : MktOff.size.toNat = 416 := rfl; omega
  have hLTNeVp : lpTok ≠ vaultPda := fun heq => hLTNeVpK (by rw [heq])
  by_cases hDon : (donate != 0) = true
  · simp only [hDon, ↓reduceIte] at k hSw
    let R8d : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr mkt) 352 x
    have ⟨hO1, hO2, hO3, hO4, hAuth, hSw', hFr, hCr⟩ := op8_after_transfer (Rpre := fun _ => False) (Rsuf := R8d) (dsuf := 0)
      hWf hP0 hRLp hRLT hRMint hRVp hRTok ndLp ndLT ndMint ndVp ndTok hTokKey hLTNeVp hCpi (by omega) hSpHi (fun _ _ _ => rfl) (fun _ _ _ _ _ => id)
      (fun a ha nda x hx h => h.elim (not_data_of_hdr hWf hP0 ha hRDex nda ndDex hDexLen (Nat.le_refl _) hx) (not_data_of_hdr hWf hP0 ha hRMkt nda ndMkt hMktLen (by decide) hx)) (fun _ _ => id)
      (cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) fun _ => cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) fun _ => cfs_addU64At_in (sz := 352) hMNW352 (by decide) fun _ => Or.inr) k hSw
    exact ⟨n, dex, mkt, receipt, lp, lpTok, vaultPda, ix, progId, hP0, hRDex, hRMkt, hRRec, hRLp, hRLT, hRVp, ndDex, ndMkt, ndLp, ndLT, ndVp, hLpSig, hDexLen, hMktLen, hMktMag, ⟨mint, tokProg, h0⟩, hMktDex.symm, hVpKey,
      hO1, hO2, hO3, hO4, fun _ => hAuth, hSw', Or.inl fun x hxLo hND hNM hNLT hNVp => hFr x hxLo id (fun h => h.elim hND hNM) hNLT hNVp,
      fun hVpNat hVpNeD hVpNeM _ => hCr hVpNat (fun _ _ => id) fun x hx h => h.elim (not_data_253_of_ne hWf hP0 hRVp hRDex ndVp ndDex hVpNeD hDexLen (Nat.le_refl _) x hx) (not_data_253_of_ne hWf hP0 hRVp hRMkt ndVp ndMkt hVpNeM hMktLen (by decide) x hx)⟩
  · simp only [hDon, Bool.false_eq_true, ↓reduceIte] at k hSw
    obtain ⟨totSh, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨ins, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_u64 hSw k
    obtain ⟨_, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_u64 hSw k
    obtain ⟨_, k, hSw⟩ := peel_ite_pure hSw k (fun _ _ w h => let ⟨v, _, hk, w⟩ := p_pure w h; ⟨v, hk, w⟩) (fun _ _ w h => let ⟨v, _, hk, w⟩ := p_u64 w h; ⟨v, hk, w⟩)
    obtain ⟨_, _, k, hSw⟩ := p_req hSw k; obtain ⟨_, ndRec, k, hSw⟩ := p_nd hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k; obtain ⟨_, _, k, hSw⟩ := p_keq hSw k
    obtain ⟨rLen, hrLenV, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, hrLenB, k, hSw⟩ := p_req hSw k
    have hRecLen : s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size := by rw [← hrLenV]; exact beq_iff_eq.mp hrLenB
    obtain ⟨mid, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨rMag, hrMagV, k, hSw⟩ := p_u32 hSw k
    have ⟨_, hRecHi⟩ := (hWf n dex ix progId hP0).1 receipt hRRec ndRec; have hRD := dataPtr_toNat (a := receipt) (by omega)
    have hRNW : (AccountView.dataPtr receipt).toNat + InsOff.size.toNat < 2 ^ 64 := by rw [hRD]; rw [hRecLen] at hRecHi; omega
    let R8r : UInt64 → Prop := inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat
    let R8 : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr mkt) 352 x ∨ R8r x
    obtain ⟨_, sR, ⟨hRecCase, hCpiR, hSpR, hMemR⟩, k, hSw⟩ := peel_ite_56 (Q := fun _ sR =>
        (s.readU32 (AccountView.dataPtr receipt) = 0 ∨ LeanSVM.Verify.readPubkey s (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt)) ∧
        sR.cpiHandler = defaultCpiHandler ∧ sR.stackSp = s.stackSp ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R8r x → sR.mem x = s.mem x)) hSw k
      (fun hZ _ w hIf => by
        have hMag0 : s.readU32 (AccountView.dataPtr receipt) = 0 := by have hEq := beq_iff_eq.mp hZ; rw [hrMagV] at hEq; simpa [InsOff.magic, u64_add_0] using hEq
        obtain ⟨_, b1, c1, _, sp1, m1, hIf, w⟩ := peel_cfs0 w (cfs_zeroWordsLoop_in (R := R8r) hRNW (fun _ h => h) 11 0 _ (by decide) (by decide)) hSpHi hIf
        obtain ⟨_, b2, c2, _, sp2, m2, hIf, w⟩ := peel_cfs0 w (cfs_storeU32_in (R := R8r) (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => h)) (by rw [sp1]; exact hSpHi) hIf
        obtain ⟨_, b3, c3, _, sp3, m3, hIf, w⟩ := peel_cfs0 w (cfs_storeU64_in (R := R8r) (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => h)) (by rw [sp2, sp1]; exact hSpHi) hIf
        obtain ⟨_, b4, c4, _, sp4, m4, hIf, w⟩ := peel_cfs0 w (cfs_pubkeyCopy_in (R := R8r) (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => h)) (by rw [sp3, sp2, sp1]; exact hSpHi) hIf
        obtain ⟨_, sR, c5, _, sp5, m5, hIf, w⟩ := peel_cfs0 w (cfs_pubkeyCopy_in (R := R8r) (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => h)) (by rw [sp4, sp3, sp2, sp1]; exact hSpHi) hIf
        exact ⟨(), sR, ⟨Or.inl hMag0, c5.trans (c4.trans (c3.trans (c2.trans (c1.trans hCpi)))), sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))), fun x hx hNR => (m5 x hx hNR).trans ((m4 x hx hNR).trans ((m3 x hx hNR).trans ((m2 x hx hNR).trans (m1 x hx hNR))))⟩, hIf, w⟩)
      (fun _ _ w hIf => by
        obtain ⟨_, _, hIf, w⟩ := p_u32 w hIf; obtain ⟨_, _, hIf, w⟩ := p_req w hIf; obtain ⟨_, _, hIf, w⟩ := p_keq w hIf
        obtain ⟨_, hRecMkt, hIf, w⟩ := p_keq w hIf; obtain ⟨_, _, hIf, w⟩ := p_u64 w hIf; obtain ⟨_, _, hIf, w⟩ := p_req w hIf
        exact ⟨(), s, ⟨Or.inr hRecMkt.symm, hCpi, rfl, fun _ _ _ => rfl⟩, hIf, w⟩)
    obtain ⟨minted, sM, ⟨hCpiM, hSpMLo, hSpMHi, hMemM⟩, k, hSw⟩ := peel_ite_2 (Q := fun _ sM =>
        sM.cpiHandler = defaultCpiHandler ∧ 1024 ≤ sM.stackSp.toNat ∧ sM.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = sR.mem x)) hSw k
      (fun _ _ w hIf => by
        obtain ⟨_, _, hIf, w⟩ := p_req w hIf; obtain ⟨m, _, hIf, w⟩ := p_pure w hIf
        exact ⟨m, sR, ⟨hCpiR, by rw [hSpR]; omega, by rw [hSpR]; exact hSpHi, fun _ _ => rfl⟩, hIf, w⟩)
      (fun _ _ w hIf => by
        obtain ⟨_, _, hIf, w⟩ := p_req w hIf
        obtain ⟨m, sM, hC, _, hLe, hDr, hM, hIf, w⟩ := peel_cfs w (cfs_mulDiv64 (R := fun _ => False) amt totSh ins) (by rw [hSpR]; omega) (by rw [hSpR]; exact hSpHi) hIf
        exact ⟨m, sM, ⟨hC.trans hCpiR, by rw [hSpR] at hDr; omega, Nat.le_trans hLe (by rw [hSpR]; exact hSpHi), fun x hx => hM x hx id⟩, hIf, w⟩)
    obtain ⟨_, _, k, hSw⟩ := p_req hSw k
    have hMemMs : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R8r x → sM.mem x = s.mem x := fun x hx hNR => (hMemM x hx).trans (hMemR x hx hNR)
    have hSufTail : CpiFreeSpec R8 40 (do addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted; addU64At (AccountView.dataPtr receipt) InsOff.shares minted; let curSlot ← Program.getClockSlot; let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF; storeU32 (AccountView.dataPtr receipt) InsOff.lastDepositBucket curBucket.toUInt32) :=
      cfs_bind0 (cfs_addU64At_in (sz := 352) hMNW352 (by decide) fun _ h => Or.inr (Or.inl h)) fun _ =>
      cfs_bind0 (cfs_addU64At_in (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) fun _ h => Or.inr (Or.inr h)) fun _ =>
      cfs_bind_r0 cfs_getClockSlot fun _ => cfs_have (cfs_storeU32_in (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) fun _ h => Or.inr (Or.inr h))
    have hNotR8rHdr : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → ∀ x, inSpanNat a 88 x → ¬ R8r x := fun a ha nda _ hx => not_data_of_hdr hWf hP0 ha hRRec nda ndRec hRecLen (Nat.le_refl _) hx
    have ⟨hO1, hO2, hO3, hO4, hAuthM, hSw', hFr, hCr⟩ := op8_after_transfer (Rpre := R8r) (Rsuf := R8) (dsuf := 40)
      hWf hP0 hRLp hRLT hRMint hRVp hRTok ndLp ndLT ndMint ndVp ndTok hTokKey hLTNeVp hCpiM (by omega) hSpMHi hMemMs hNotR8rHdr
      (fun a ha nda x hx h => h.elim (not_data_of_hdr hWf hP0 ha hRDex nda ndDex hDexLen (Nat.le_refl _) hx) (fun h' => h'.elim (not_data_of_hdr hWf hP0 ha hRMkt nda ndMkt hMktLen (by decide) hx) (hNotR8rHdr a ha nda x hx)))
      (fun x hx hin => by
        have ⟨_, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp; have : (109 : UInt64).toNat = 109 := rfl; have h109 := dataOff_toNat (a := vaultPda) (off := 109) (by omega); have : InsOff.size.toNat = 88 := rfl
        dsimp only [R8r] at hin; unfold inSpanNat at hx hin; rw [h109] at hx; rw [hRD] at hin
        by_cases heq : vaultPda = receipt
        · subst heq; omega
        · have hDisj := ((hWf n dex ix progId hP0).2 vaultPda receipt hRVp hRRec ndVp ndRec heq).2; rw [hRecLen] at hDisj; rcases hDisj with h1 | h2 <;> omega)
      (cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) fun _ => cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) fun _ =>
       cfs_bind0 (cfs_addU64At_in (sz := 352) hMNW352 (by decide) fun _ h => Or.inr (Or.inl h)) fun _ =>
       cfs_have (cfs_ite (fun _ => cfs_bind0 (cfs_addU64At_in (sz := 352) hMNW352 (by decide) fun _ h => Or.inr (Or.inl h)) fun _ => hSufTail) fun _ => hSufTail)) k hSw
    have hAuthS : s.readU64 (lpTok + ABI.accDataLenOffset) ≠ InsOff.size → LeanSVM.Verify.readPubkey s (AccountView.dataPtr lpTok + 32) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr lp) ∨ s.readU32 (AccountView.dataPtr lpTok + 72) = 1 := fun hNeLen => by
      have ⟨hLTLo, hLTHi⟩ := (hWf n dex ix progId hP0).1 lpTok hRLT ndLT; have ⟨hLpLo, hLpHi⟩ := (hWf n dex ix progId hP0).1 lp hRLp ndLp
      have hNotLT := not_inSpanNat_data_of_ne_acc hWf hP0 hRLT hRRec ndLT ndRec (fun heq => hNeLen (by rw [heq]; exact hRecLen)) hRecLen
      rcases hAuthM with hEq | hDel
      · left; have : (32 : UInt64).toNat = 32 := rfl; have h32 := dataOff_toNat (a := lpTok) (off := 32) (by omega)
        rw [← readPubkey_eq_of_mem_agree (s1 := sM) (s2 := s) (by rw [h32]; omega) (by rw [h32]; omega) (fun x hxLo hx => hMemMs x hxLo (hNotLT x (by unfold inSpanNat at hx ⊢; rw [h32] at hx; omega))),
            ← readKey_of_hdr (s1 := sM) (s2 := s) hLpLo (by omega) (fun x hx => hMemMs x (by unfold inSpanNat at hx; omega) (hNotR8rHdr lp hRLp ndLp x hx))]; exact hEq
      · right; have : (72 : UInt64).toNat = 72 := rfl; have h72 := dataOff_toNat (a := lpTok) (off := 72) (by omega)
        rw [← readU32_eq_of_mem_agree (s1 := sM) (s2 := s) (by rw [h72]; omega) (by rw [h72]; omega) (fun x hxLo hx => hMemMs x hxLo (hNotLT x (by unfold inSpanNat at hx ⊢; rw [h72] at hx; omega)))]; exact hDel
    exact ⟨n, dex, mkt, receipt, lp, lpTok, vaultPda, ix, progId, hP0, hRDex, hRMkt, hRRec, hRLp, hRLT, hRVp, ndDex, ndMkt, ndLp, ndLT, ndVp, hLpSig, hDexLen, hMktLen, hMktMag, ⟨mint, tokProg, h0⟩, hMktDex.symm, hVpKey,
      hO1, hO2, hO3, hO4, hAuthS, hSw', Or.inr ⟨ndRec, hRecLen, hRecCase, fun x hxLo hND hNM hNR hNLT hNVp => hFr x hxLo hNR (fun h => h.elim hND (fun h' => h'.elim hNM hNR)) hNLT hNVp⟩,
      fun hVpNat hVpNeD hVpNeM hVpNeRFn => have hNR := not_inSpanNat_data_of_ne_acc hWf hP0 hRVp hRRec ndVp ndRec (hVpNeRFn hRecLen) hRecLen
        hCr hVpNat hNR fun x hx h => h.elim (not_data_253_of_ne hWf hP0 hRVp hRDex ndVp ndDex hVpNeD hDexLen (Nat.le_refl _) x hx) (fun h' => h'.elim (not_data_253_of_ne hWf hP0 hRVp hRMkt ndVp ndMkt hVpNeM hMktLen (by decide) x hx) (hNR x hx))⟩

/-! ### Section 3: Op 9 (`handleWithdrawInsurance`) -/

theorem op9_swap_or_general
    {input : Ptr} {s s' : SvmState} (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleWithdrawInsurance input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt receipt destTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧ UserSecurity.AccInTx n dex s receipt ∧ UserSecurity.AccInTx n dex s destTok ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem receipt = ABI.nonDupMarker ∧ s.mem destTok = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧ s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧ s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧ s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr mkt + MktOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      (∀ dexKey vaultPdaKey, LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey → s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey → s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        Program.handleWithdrawInsurance input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } = .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      ((∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → ¬ inSpanNat (AccountView.dataPtr mkt) 352 x → ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x → s'.mem x = s.mem x) ∨
       (LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s (AccountView.ownerPtr destTok) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧ LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr destTok) = splTokenProgId ∧
        (∀ (percProgId dexKey vaultPdaKey : LeanSVM.Verify.Pubkey) (vaultBump : UInt8), PercolatorTCB percProgId dexKey vaultPdaKey vaultBump → s.callerProgramId = pubkeyToBytes percProgId →
          LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey → s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 → s.mem (vaultPda + ABI.accIsSignerOffset) = 0 →
          LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey) ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → ¬ inSpanNat (AccountView.dataPtr mkt) 352 x → ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x → ¬ inSpanNat vaultPda 253 x → ¬ inSpanNat destTok 253 x → s'.mem x = s.mem x) ∧
        (s.readU32 (AccountView.dataPtr destTok + 109) = 0 → destTok ≠ dex → destTok ≠ mkt → destTok ≠ receipt →
          UserSecurity.splBalance s destTok ≤ UserSecurity.splBalance s' destTok ∧ (∀ x : UInt64, inSpanNat destTok 253 x → ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x)))) := by
  have hSw : Sw (Program.handleWithdrawInsurance input) s s' () (fun h2 => Program.handleWithdrawInsurance input { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := fun _ h => h
  unfold Program.handleWithdrawInsurance at hCall hSw
  obtain ⟨⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId⟩, h0, k, hSw⟩ := pp (Q := fun r => parseStrict8 input PErr.aliasedAccounts s = .ok r s) hSw (cfs_parseStrict8 (R := fun _ => False) input PErr.aliasedAccounts).1 (fun _ _ h => let hs := UserSecurity.parseStrict8_ok_pure h; ⟨hs ▸ h, hs⟩) hCall
  have ⟨ndDex, ndMkt, ndRec, _, ndDT, ndMint, ndVp, ndTok⟩ := parseStrict8_nonDup h0
  obtain ⟨n, hP0, hRDex, hRMkt, hRRec, _, hRDT, hRMint, hRVp, hRTok⟩ := UserSecurity.parseStrict8_reach h0
  obtain ⟨_, _, k, hSw⟩ := p_req hSw k; obtain ⟨_, _, k, hSw⟩ := p_sig hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k; obtain ⟨_, _, k, hSw⟩ := p_wr hSw k
  obtain ⟨_, _, k, hSw⟩ := p_wr hSw k; obtain ⟨_, ⟨hDexLen, _⟩, k, hSw⟩ := p_cm hSw k; obtain ⟨_, ⟨hMktLen, hMktMag⟩, k, hSw⟩ := p_cm hSw k; obtain ⟨_, ⟨hRecLen, _⟩, k, hSw⟩ := p_cm hSw k
  obtain ⟨_, hMktDex, k, hSw⟩ := p_keq hSw k; obtain ⟨_, _, k, hSw⟩ := p_keq hSw k; obtain ⟨_, hRecMkt, k, hSw⟩ := p_keq hSw k
  obtain ⟨_, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_req hSw k
  obtain ⟨_, ⟨hVpKey, hTokKey⟩, k, hSw⟩ := p_dvm hSw k; obtain ⟨_, hDTNeVpK, k, hSw⟩ := p_kne hSw k; obtain ⟨ins, _, k, hSw⟩ := p_u64 hSw k
  obtain ⟨_, _, k, hSw⟩ := p_u8 hSw k; obtain ⟨_, _, k, hSw⟩ := p_req hSw k
  obtain ⟨oiL, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨oiS, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨rBL, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨rBS, _, k, hSw⟩ := p_u64 hSw k
  obtain ⟨sE, ⟨hCpiE, hCallE, hSpELo, hSpEHi, hMemE⟩, k, hSw⟩ := peel_ite_80 (Q := fun sE =>
      sE.cpiHandler = defaultCpiHandler ∧ sE.callerProgramId = s.callerProgramId ∧ 1800 ≤ sE.stackSp.toNat ∧ sE.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sE.mem x = s.mem x)) hSw k
    (fun _ _ w hIf => by
      obtain ⟨_, _, hIf, w⟩ := p_u64 w hIf; obtain ⟨_, _, hIf, w⟩ := p_req w hIf; obtain ⟨_, _, hIf, w⟩ := p_u64 w hIf; obtain ⟨_, _, hIf, w⟩ := p_u64 w hIf; obtain ⟨_, _, hIf, w⟩ := p_req w hIf
      obtain ⟨_, sE, hC, hP, hLe, hDr, hM, hIf, w⟩ := peel_cfs w (cfs_getClockSlot (R := fun _ => False)) (by omega) hSpHi hIf
      obtain ⟨_, _, hIf, w⟩ := p_u32 w hIf; obtain ⟨_, _, hIf, w⟩ := p_req w hIf
      exact ⟨sE, ⟨hC.trans hCpi, hP, by omega, Nat.le_trans hLe hSpHi, fun x hx => hM x hx id⟩, hIf, w⟩)
    (fun _ => ⟨hCpi, rfl, by omega, hSpHi, fun _ _ => rfl⟩)
  obtain ⟨burnSh, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_req hSw k; obtain ⟨curSh, _, k, hSw⟩ := p_u64 hSw k
  obtain ⟨totSh, _, k, hSw⟩ := p_u64 hSw k; obtain ⟨_, _, k, hSw⟩ := p_req hSw k; obtain ⟨_, _, k, hSw⟩ := p_req hSw k
  obtain ⟨payout, sM, hCpiM, hCallM, hLeM, hDrM, hMemM, k, hSw⟩ := peel_cfs hSw (cfs_mulDiv64 (R := fun _ => False) burnSh ins totSh) (by omega) hSpEHi k
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex; have ⟨_, hMktHi⟩ := (hWf n dex ix progId hP0).1 mkt hRMkt ndMkt; have ⟨_, hRecHi⟩ := (hWf n dex ix progId hP0).1 receipt hRRec ndRec
  have ⟨hDTLo, hDTHi⟩ := (hWf n dex ix progId hP0).1 destTok hRDT ndDT; have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp; have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hDD := dataPtr_toNat (a := dex) (by omega); have hMD := dataPtr_toNat (a := mkt) (by omega); have hRD := dataPtr_toNat (a := receipt) (by omega)
  let R9 : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr mkt) 352 x ∨ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x
  let R9e : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr receipt + InsOff.shares) 8 x ∨ inSpanNat (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 x ∨
    inSpanNat (AccountView.dataPtr mkt + MktOff.insurance) 8 x ∨ inSpanNat (AccountView.dataPtr dex + DexOff.totalInsurance) 8 x ∨ inSpanNat (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64 := by rw [hMD]; rw [hMktLen] at hMktHi; have : MktOff.size.toNat = 416 := rfl; omega
  have hRNW : (AccountView.dataPtr receipt).toNat + InsOff.size.toNat ≤ 2 ^ 64 := by rw [hRD]; rw [hRecLen] at hRecHi; omega
  have hR9eSub : ∀ x, R9e x → R9 x := fun x h => by
    have hFit : ∀ (b off : UInt64) (sz : Nat), (AccountView.dataPtr b).toNat + sz ≤ 2 ^ 64 → off.toNat + 8 ≤ sz → inSpanNat (AccountView.dataPtr b + off) 8 x → inSpanNat (AccountView.dataPtr b) sz x := fun b off sz hNW hF hx => by
      have hbo := u64_add_toNat_noWrap (a := AccountView.dataPtr b) (b := off) (by omega); unfold inSpanNat at hx ⊢; rw [hbo] at hx; exact ⟨by omega, by omega⟩
    rcases h with h | h | h | h | h
    · exact Or.inr (Or.inr (hFit receipt InsOff.shares _ hRNW (by decide) h))
    · exact Or.inr (Or.inl (hFit mkt MktOff.totalInsShares 352 hMNW (by decide) h))
    · exact Or.inr (Or.inl (hFit mkt MktOff.insurance 352 hMNW (by decide) h))
    · exact Or.inl (hFit dex DexOff.totalInsurance _ hDNW (by decide) h)
    · exact Or.inl (hFit dex DexOff.vaultBalance _ hDNW (by decide) h)
  have hSpMHi : sM.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hLeM hSpEHi
  obtain ⟨_, p1, c1, p1C, sp1, m1, k, hSw⟩ := peel_cfs0 hSw (cfs_rawStoreU64 (R := R9e) (AccountView.dataPtr receipt + InsOff.shares) (curSh - burnSh) (by have : InsOff.shares.toNat = 80 := rfl; have : InsOff.size.toNat = 88 := rfl; rw [dataOff_toNat (by rw [hRecLen] at hRecHi; omega)]; rw [hRecLen] at hRecHi; omega) (fun _ _ => Or.inl)) hSpMHi k
  obtain ⟨_, p2, c2, p2C, sp2, m2, k, hSw⟩ := peel_cfs0 hSw ((cfs_subU64At_exact (base := AccountView.dataPtr mkt) (off := MktOff.totalInsShares) (by have : MktOff.totalInsShares.toNat = 248 := rfl; omega)).mono (fun _ h => Or.inr (Or.inl h)) (Nat.le_refl _)) (by rw [sp1]; exact hSpMHi) k
  by_cases hPay : payout > 0
  · simp only [hPay, ↓reduceIte] at k hSw
    obtain ⟨_, p3, c3, p3C, sp3, m3, k, hSw⟩ := peel_cfs0 hSw ((cfs_subU64At_exact (base := AccountView.dataPtr mkt) (off := MktOff.insurance) (by have : MktOff.insurance.toNat = 224 := rfl; omega)).mono (fun _ h => Or.inr (Or.inr (Or.inl h))) (Nat.le_refl _)) (by rw [sp2, sp1]; exact hSpMHi) k
    obtain ⟨_, p4, c4, p4C, sp4, m4, k, hSw⟩ := peel_cfs0 hSw ((cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.totalInsurance) (by have : DexOff.totalInsurance.toNat = 176 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).mono (fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))) (Nat.le_refl _)) (by rw [sp3, sp2, sp1]; exact hSpMHi) k
    obtain ⟨_, p5, c5, p5C, sp5, m5, k, hSw⟩ := peel_cfs0 hSw ((cfs_subU64At_exact (base := AccountView.dataPtr dex) (off := DexOff.vaultBalance) (by have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)).mono (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h)))) (Nat.le_refl _)) (by rw [sp4, sp3, sp2, sp1]; exact hSpMHi) k
    obtain ⟨dec, _, k, hSw⟩ := p_u8 hSw k; obtain ⟨bump, _, hX, hSw⟩ := p_u8 hSw k
    have hCpi5 : p5.cpiHandler = defaultCpiHandler := c5.trans (c4.trans (c3.trans (c2.trans (c1.trans (hCpiM.trans hCpiE)))))
    have hCall5 : p5.callerProgramId = s.callerProgramId := p5C.trans (p4C.trans (p3C.trans (p2C.trans (p1C.trans (hCallM.trans hCallE)))))
    have hSp5Eq : p5.stackSp = sM.stackSp := sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1)))
    have hMem5e : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R9e x → p5.mem x = s.mem x := fun x hx hNR => by rw [m5 x hx hNR, m4 x hx hNR, m3 x hx hNR, m2 x hx hNR, m1 x hx hNR, hMemM x hx id, hMemE x hx]
    have hMem5 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R9 x → p5.mem x = s.mem x := fun x hx hNR => hMem5e x hx (fun h => hNR (hR9eSub x h))
    have hSafe : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → ∀ x, (inSpanNat a 88 x ∨ inSpanNat (AccountView.dataPtr a + 32) 44 x ∨ inSpanNat (AccountView.dataPtr a + 109) 4 x) → p5.mem x = s.mem x := fun a ha nda x hx => by
      have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; have : (32 : UInt64).toNat = 32 := rfl; have : (109 : UInt64).toNat = 109 := rfl
      have hA32 := dataOff_toNat (a := a) (off := 32) (by omega); have hA109 := dataOff_toNat (a := a) (off := 109) (by omega)
      refine hMem5e x (by unfold inSpanNat at hx; rw [hA32, hA109] at hx; rcases hx with h | h | h <;> omega) fun h => ?_
      rcases h with h | h | h | h | h
      · exact not_off8_of_safe hWf hP0 ha hRRec nda ndRec hRecLen (by decide) (by decide) hx h
      · exact not_off8_of_safe hWf hP0 ha hRMkt nda ndMkt hMktLen (by decide) (by decide) hx h
      · exact not_off8_of_safe hWf hP0 ha hRMkt nda ndMkt hMktLen (by decide) (by decide) hx h
      · exact not_off8_of_safe hWf hP0 ha hRDex nda ndDex hDexLen (by decide) (by decide) hx h
      · exact not_off8_of_safe hWf hP0 ha hRDex nda ndDex hDexLen (by decide) (by decide) hx h
    have hKey5 : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → LeanSVM.Verify.readPubkey p5 (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) := fun a ha nda => have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; readKey_of_hdr hLo (by omega) fun x hx => hSafe a ha nda x (Or.inl hx)
    have hOwn5 : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → LeanSVM.Verify.readPubkey p5 (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; readOwn_of_hdr hLo (by omega) fun x hx => hSafe a ha nda x (Or.inl hx)
    have hU109 : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → p5.readU32 (AccountView.dataPtr a + 109) = s.readU32 (AccountView.dataPtr a + 109) := fun a ha nda => by
      have ⟨hLo, hHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; have : (109 : UInt64).toNat = 109 := rfl; have h109 := dataOff_toNat (a := a) (off := 109) (by omega)
      exact readU32_eq_of_mem_agree (by rw [h109]; omega) (by rw [h109]; omega) fun x _ hx => hSafe a ha nda x (Or.inr (Or.inr hx))
    have h32c : (32 : UInt64).toNat = 32 := rfl; have h72c : (72 : UInt64).toNat = 72 := rfl
    have hVp32 := dataOff_toNat (a := vaultPda) (off := 32) (by omega); have hVp72 := dataOff_toNat (a := vaultPda) (off := 72) (by omega)
    have hVp32Eq : LeanSVM.Verify.readPubkey p5 (AccountView.dataPtr vaultPda + 32) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) := readPubkey_eq_of_mem_agree (by rw [hVp32]; omega) (by rw [hVp32]; omega) fun x _ hx => hSafe vaultPda hRVp ndVp x (Or.inr (Or.inl (by unfold inSpanNat at hx ⊢; rw [hVp32] at hx ⊢; omega)))
    have hVp72Eq : p5.readU32 (AccountView.dataPtr vaultPda + 72) = s.readU32 (AccountView.dataPtr vaultPda + 72) := readU32_eq_of_mem_agree (by rw [hVp72]; omega) (by rw [hVp72]; omega) fun x _ hx => hSafe vaultPda hRVp ndVp x (Or.inr (Or.inl (by unfold inSpanNat at hx ⊢; rw [hVp72] at hx; rw [hVp32]; omega)))
    have hVpSigEq : p5.mem (vaultPda + ABI.accIsSignerOffset) = s.mem (vaultPda + ABI.accIsSignerOffset) := hSafe vaultPda hRVp ndVp _ (Or.inl (by have h1 : (vaultPda + ABI.accIsSignerOffset).toNat = vaultPda.toNat + 1 := u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega); unfold inSpanNat; rw [h1]; omega))
    have hDK := keyPtr_toNat (a := dex) (by omega)
    have hGen := defaultCpi_tokenTransferCheckedSigned_general_ok tokProg vaultPda mint destTok vaultPda payout dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump p5 s' hCpi5 (by rw [hSp5Eq]; omega) (by rw [hSp5Eq]; exact hSpMHi) hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega) (by rw [hDK]; omega) (by rw [hDK]; omega) ((hKey5 tokProg hRTok ndTok).trans hTokKey) hX
    have ⟨hVpOwnPost, hDTOwnPost⟩ := defaultCpi_tokenTransferCheckedSigned_post_owners tokProg vaultPda mint destTok vaultPda payout dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump p5 s' hCpi5 (by rw [hSp5Eq]; omega) (by rw [hSp5Eq]; exact hSpMHi) hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega) ((hKey5 tokProg hRTok ndTok).trans hTokKey) (wf_disj_10240 hWf hP0 hRVp hRDT ndVp ndDT (fun x hx => hSafe vaultPda hRVp ndVp x (Or.inl hx)) (fun x hx => hSafe destTok hRDT ndDT x (Or.inl hx))) hX
    have hNA : vaultPda ≠ destTok → _ := fun hne => nonAlias_of_wf_mem hWf hP0 hRVp hRDT ndVp ndDT hne (hKey5 vaultPda hRVp ndVp) (hKey5 destTok hRDT ndDT)
    exact ⟨n, dex, mkt, receipt, destTok, vaultPda, ix, progId, hP0, hRDex, hRMkt, hRRec, hRDT, hRVp, ndDex, ndMkt, ndRec, ndDT, ndVp, hDexLen, hMktLen, hMktMag, hRecLen, hMktDex.symm, hRecMkt.symm, hVpKey,
      fun dexKey vaultPdaKey hDexK hVpNat _ hVpDel => have hVpNat5 := (hU109 vaultPda hRVp ndVp).trans hVpNat; hSw _ (tokenTransferCheckedSigned_swap_to_safe dexKey vaultPdaKey tokProg vaultPda mint destTok vaultPda payout dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump p5 s' hCpi5 (by rw [hSp5Eq]; omega) (by rw [hSp5Eq]; exact hSpMHi) hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega) (by rw [hDK]; omega) (by rw [hDK]; omega) ((hKey5 tokProg hRTok ndTok).trans hTokKey) hVpNat5 (hGen.2.2.2.2.2.2.2.1.mp hVpNat5) (hVp72Eq.trans hVpDel) (fun _ => (hKey5 dex hRDex ndDex).trans hDexK) hNA hX),
      Or.inr ⟨(hOwn5 vaultPda hRVp ndVp).symm.trans hGen.2.2.2.1, (hOwn5 destTok hRDT ndDT).symm.trans hGen.2.2.2.2.1, hVpOwnPost, hDTOwnPost,
        fun percProgId dexKey vaultPdaKey vaultBump tcb hCaller hOwn hDel hSig => by rw [← hKey5 dex hRDex ndDex]; exact hGen.2.2.2.2.2.1 percProgId dexKey vaultPdaKey vaultBump tcb (hCall5.trans hCaller) rfl (hVp32Eq.trans hOwn) (hVp72Eq.trans hDel) (hVpSigEq.trans hSig),
        fun x hxLo hND hNM hNR hNVp hNDT => by rw [hGen.2.2.2.2.2.2.1 x hxLo hNVp hNDT, hMem5 x hxLo (fun h => h.elim hND (fun h' => h'.elim hNM hNR))],
        fun hDTNat hDTNeD hDTNeM hDTNeR => by
          have ⟨hBalLe, hDTM⟩ := hGen.2.2.2.2.2.2.2.2 ((hU109 destTok hRDT ndDT).trans hDTNat) hNA
          have hNotR9DT : ∀ x, inSpanNat destTok 253 x → ¬ R9 x := fun x hx h => h.elim (not_data_253_of_ne hWf hP0 hRDT hRDex ndDT ndDex hDTNeD hDexLen (Nat.le_refl _) x hx) (fun h' => h'.elim (not_data_253_of_ne hWf hP0 hRDT hRMkt ndDT ndMkt hDTNeM hMktLen (by decide) x hx) (not_data_253_of_ne hWf hP0 hRDT hRRec ndDT ndRec hDTNeR hRecLen (Nat.le_refl _) x hx))
          have hBalPre := splBalance_eq_of_mem_agree (s1 := p5) (s2 := s) hDTLo (by omega) fun x hxLo hx => hMem5 x hxLo (hNotR9DT x hx)
          refine ⟨by rw [← hBalPre]; exact hBalLe, fun x hxDT hNotAmt => ?_⟩
          rw [hDTM x hxDT hNotAmt (Or.inr (wf_not_253 hWf hP0 hRDT hRVp ndDT ndVp (fun heq => hDTNeVpK (by rw [heq])) x hxDT)), hMem5 x (by unfold inSpanNat at hxDT; omega) (hNotR9DT x hxDT)]⟩⟩
  · simp only [hPay, ↓reduceIte] at k hSw; cases k
    exact ⟨n, dex, mkt, receipt, destTok, vaultPda, ix, progId, hP0, hRDex, hRMkt, hRRec, hRDT, hRVp, ndDex, ndMkt, ndRec, ndDT, ndVp, hDexLen, hMktLen, hMktMag, hRecLen, hMktDex.symm, hRecMkt.symm, hVpKey,
      fun _ _ _ _ _ _ => hSw _ rfl, Or.inl fun x hxLo hND hNM hNR => by have hNR9e : ¬ R9e x := fun h => (hR9eSub x h).elim hND (fun h' => h'.elim hNM hNR); rw [m2 x hxLo hNR9e, m1 x hxLo hNR9e, hMemM x hxLo id, hMemE x hxLo]⟩

end Percolator.Verify.ChainOpInsSwaps
