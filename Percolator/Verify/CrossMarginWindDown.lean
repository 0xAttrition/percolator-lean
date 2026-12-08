/-
  Percolator.Verify.CrossMarginWindDown — General Cross-Margin Wind-Down Liveness (`#34.1`)

  Closes Issue `#34.1` generally over ALL cross-margin portfolios (ZERO changes to
  `Percolator/Program.lean`):
    1. **`op13_clearDeadLeg_crossMargin_trailing_succeeds`**:
       Compiled `Program.handleClearDeadLeg` / `Program.dispatch` succeeds on ANY cross-margin
       portfolio holding an unsettled OR bankrupt leg (`entryK ≠ kSide`, `sf > 0` allowed) on
       wind-down Market `A` alongside active legs on other markets `B_1, ..., B_m` (passed as
       trailing accounts after same-slot freshness, healthy or bankrupt-probed), decrements
       `activeLegs' = activeLegs - 1`, preserves 5-bucket conservation, and leaves other legs
       & trailing accounts untouched.
    2. **`CrossMarginWindDownReadyInv` & `crossMargin_winddown_joined_progress_and_termination`**:
       Drops `ProofC`'s `entryK = kSide ∨ noOtherActiveLegs` restriction and proves termination
       in `≤ activeLegs₀` `Op 13(trailing)` steps (hence `≤ 8 * activeLegs₀`) into `Op 16 ResolveMarket`.
    3. **`op10_probeBankrupt_succeeds`**:
       Permissionless `Op 10 RefreshLeg` (`optFlag = 2`) succeeds on ANY bankrupt leg even on
       stale or wind-down markets `B_j`, stamping `bankruptMark = 1, lastRefreshSlot = curSlot`.
-/
import LeanSVM.Verify.ChainLegSum
import LeanSVM.Verify.ProgramTrace
import Percolator.Verify.Spec
import Percolator.Verify.KernelSpecs
import Percolator.Verify.Liveness
import Percolator.Verify.ProofC_WindDownLiveness

namespace Percolator.Verify.CrossMarginWindDown

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness

/-! ### Section 1: Footprints, Step Helpers, & Wind-Down `syncLegMargins` / `settleAndRefreshLeg` -/

def CrossClearDexW (dData : Ptr) (x : UInt64) : Prop := inSpan (dData + 96) 40 x
def CrossClearMktW (mData : Ptr) (x : UInt64) : Prop :=
  inSpan (mData + 4) 1 x ∨ inSpan (mData + 176) 24 x ∨ inSpan (mData + 208) 48 x ∨
  inSpan (mData + 288) 8 x ∨ inSpan (mData + 360) 8 x ∨ inSpan (mData + 400) 8 x ∨ inSpan (mData + 440) 24 x
def CrossClearPflW (fData slotIdx : Ptr) (x : UInt64) : Prop :=
  inSpan (fData + 16) 8 x ∨ inSpan (fData + 88) 24 x ∨ inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x

def CrossClearMetaDisj (dex mkt pfl : AccountView) (progId slotIdx : Ptr) : Prop :=
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
  (∀ x, inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
        inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan progId 32 x ∨ x = pfl ∨ inSpan (pfl + ABI.accDataLenOffset) 8 x →
    STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ CrossClearDexW dData x ∧ ¬ CrossClearMktW mData x ∧ ¬ CrossClearPflW fData slotIdx x) ∧
  (AccountView.ownerPtr mkt).toNat + 32 ≤ 2 ^ 64 ∧ (mkt + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 ∧
  progId.toNat + 32 ≤ 2 ^ 64 ∧ (pfl + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64

private theorem crossClearDexW_sub {dData x : Ptr} (hd : DexPtrValid dData) (h : CrossClearDexW dData x) : inSpan dData DexOff.size x :=
  hd.inSpan_sub (by decide) h
private theorem crossClearMktW_sub {mData x : Ptr} (hm : MktPtrValid mData) (h : CrossClearMktW mData x) : inSpan mData MktOff.size x := by
  rcases h with h | h | h | h | h | h | h <;> exact hm.inSpan_sub (by decide) h
private theorem crossClearPflW_sub {fData slotIdx x : Ptr} (hf : PflPtrValid fData) (hSlot : slotIdx.toNat < 8) (h : CrossClearPflW fData slotIdx x) :
    inSpan fData PflOff.size x := by
  rcases h with h | h | h; exact hf.inSpan_sub (by decide) h; exact hf.inSpan_sub (by decide) h; exact hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hSlot h)

private theorem syncOrFree_sub_crossClearPflW {fData slotIdx x : Ptr} (hf : PflPtrValid fData) :
    (SyncLegFootprint fData slotIdx x → CrossClearPflW fData slotIdx x) ∧ (FreeLegFootprint fData slotIdx x → CrossClearPflW fData slotIdx x) := by
  have hSub : ∀ o : UInt64, 88 ≤ o.toNat → o.toNat + 8 ≤ 112 → inSpan (fData + o) 8 x → inSpan (fData + 88) 24 x := fun o _ _ hx => by
    have : (88 : UInt64).toNat = 88 := rfl; have : (24 : UInt64).toNat = 24 := rfl; have : (8 : UInt64).toNat = 8 := rfl
    have := hf.2; change fData.toNat + 976 < _ at this; unfold inSpan at hx ⊢
    rw [u64_add_toNat_noWrap (by omega)] at hx; rw [u64_add_toNat_noWrap (by omega)]; exact ⟨by omega, by omega⟩
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr h)⟩
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl (hSub PflOff.capital (by decide) (by decide) h))
  · exact Or.inl h
  · exact Or.inr (Or.inl (hSub PflOff.totalMm (by decide) (by decide) h))
  · exact Or.inr (Or.inl (hSub PflOff.totalIm (by decide) (by decide) h))
  · exact Or.inr (Or.inr h)

private theorem settleRefreshFootprint_sub_cross {dData mData fData slotIdx x : Ptr}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (h : SettleRefreshFootprint dData mData fData slotIdx true x) :
    CrossClearDexW dData x ∨ CrossClearMktW mData x ∨ CrossClearPflW fData slotIdx x := by
  have hSubD : ∀ o : UInt64, 96 ≤ o.toNat → o.toNat + 8 ≤ 136 → inSpan (dData + o) 8 x → CrossClearDexW dData x := fun o _ _ hx => by
    have : (96 : UInt64).toNat = 96 := rfl; have : (40 : UInt64).toNat = 40 := rfl; have : (8 : UInt64).toNat = 8 := rfl
    have := hd.2; change dData.toNat + 136 < _ at this; rw [show CrossClearDexW dData x = inSpan (dData + 96) 40 x from rfl]
    unfold inSpan at hx ⊢; rw [u64_add_toNat_noWrap (by omega)] at hx; rw [u64_add_toNat_noWrap (by omega)]; exact ⟨by omega, by omega⟩
  have hSubM : ∀ (b len o : UInt64), b.toNat ≤ o.toNat → o.toNat + 8 ≤ b.toNat + len.toNat → b.toNat + len.toNat ≤ 464 →
      inSpan (mData + o) 8 x → inSpan (mData + b) len x := fun b len o _ _ _ hx => by
    have : (8 : UInt64).toNat = 8 := rfl; have := hm.2; change mData.toNat + 464 < _ at this
    unfold inSpan at hx ⊢; rw [u64_add_toNat_noWrap (by omega)] at hx; rw [u64_add_toNat_noWrap (by omega)]; exact ⟨by omega, by omega⟩
  rcases h with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
  · exact Or.inl (hSubD DexOff.totalInsurance (by decide) (by decide) h)
  · exact Or.inr (Or.inl (Or.inr (Or.inl (hSubM 176 24 MktOff.insurance (by decide) (by decide) (by decide) h))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hSubM 360 8 MktOff.insFronted (by decide) (by decide) (by decide) h)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hSubM 440 24 MktOff.cumFronted (by decide) (by decide) (by decide) h))))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hSubM 440 24 MktOff.cumRepaid (by decide) (by decide) (by decide) h))))))))
  · exact Or.inl (hSubD DexOff.totalCapital (by decide) (by decide) h)
  · exact Or.inl (hSubD DexOff.totalResidual (by decide) (by decide) h)
  · exact Or.inr (Or.inl (Or.inr (Or.inl (hSubM 176 24 MktOff.realizedPool (by decide) (by decide) (by decide) h))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (hSubM 176 24 MktOff.totalPosPnl (by decide) (by decide) (by decide) h))))
  · rcases h with h | h | h | h
    · exact Or.inl (hSubD DexOff.totalBuffer (by decide) (by decide) h)
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hSubM 400 8 MktOff.buffer (by decide) (by decide) (by decide) h))))))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hSubM 440 24 MktOff.cumBadDebtPaid (by decide) (by decide) (by decide) h))))))))
    · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inr (Or.inr ((syncOrFree_sub_crossClearPflW hf).1 h))

private theorem step_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {b : β} {s s1 s' : SvmState}
    (hm : m s = .ok a s1) (hf : f a s1 = .ok b s') : (m >>= f) s = .ok b s' := (do_bind_ok_iff ..).mpr ⟨a, s1, hm, hf⟩
private theorem step_ld8 {β : Type} {p o : UInt64} {f : UInt8 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU8 (p + o)) s = .ok b s') : (loadU8 p o >>= f) s = .ok b s' := step_ok ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) hf
private theorem step_ld32 {β : Type} {p o : UInt64} {f : UInt32 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU32 (p + o)) s = .ok b s') : (loadU32 p o >>= f) s = .ok b s' := step_ok ((loadU32_ok_iff ..).mpr ⟨rfl, rfl⟩) hf
private theorem step_ld64 {β : Type} {p o : UInt64} {f : UInt64 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU64 (p + o)) s = .ok b s') : (loadU64 p o >>= f) s = .ok b s' := step_ok ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) hf
private theorem step_req {β : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hc : c = true) (hf : f () s = .ok b s') : (SolanaM.require c e >>= f) s = .ok b s' := (do_require_bind_ok ..).mpr ⟨hc, hf⟩
private theorem step_st8 {β : Type} {p o : UInt64} {v : UInt8} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU8 (p + o) v) = .ok b s') : (storeU8 p o v >>= f) s = .ok b s' := step_ok ((storeU8_ok_iff ..).mpr rfl) hf
private theorem step_st64 {β : Type} {p o v : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU64 (p + o) v) = .ok b s') : (storeU64 p o v >>= f) s = .ok b s' := step_ok ((storeU64_ok_iff ..).mpr rfl) hf
private theorem step_ite_unit {β : Type} {c : Prop} [Decidable c] {a : SolanaM Unit} {next : SolanaM β} {s s1 s2 : SvmState} {b : β}
    (ha : (if c then a else pure ()) s = .ok () s1) (hk : next s1 = .ok b s2) : (if c then (a >>= fun _ => next) else next) s = .ok b s2 := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at ha ⊢; exact step_ok ha hk; rcases (pure_ok_iff ..).mp ha with ⟨_, rfl⟩; exact hk
private theorem step_ite_pair {β : Type} {c : Prop} [Decidable c] {a1 a2 : SolanaM Unit} {next : SolanaM β} {s s1 s2 : SvmState} {b : β}
    (ha : (if c then (do a1; a2) else pure ()) s = .ok () s1) (hk : next s1 = .ok b s2) :
    (if c then (a1 >>= fun _ => a2 >>= fun _ => next) else next) s = .ok b s2 := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at ha ⊢; rcases (bind_ok_iff ..).mp ha with ⟨_, _, h1, h2⟩; exact step_ok h1 (step_ok h2 hk); rcases (pure_ok_iff ..).mp ha with ⟨_, rfl⟩; exact hk

private theorem readU64_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (heq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s1.mem x = s2.mem x) (hlo : lo.toNat ≤ p.toNat) (hnw : p.toNat + 8 ≤ 2 ^ 64) :
    s1.readU64 p = s2.readU64 p := readU64_eq_of_memEqRange hnw fun x hx => heq x (Nat.le_trans hlo hx.1)
private theorem eqHi_u64 {s1 s2 : SvmState} {b o n : UInt64} (heq : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s2.mem x)
    (hb : SpanValid b n) (ho : o.toNat + 8 ≤ n.toNat) : s1.readU64 (b + o) = s2.readU64 (b + o) :=
  readU64_of_eqHi heq (by rw [(hb.off_noWrap ho (by decide)).1]; exact Nat.le_trans hb.1 (Nat.le_add_right _ _)) (hb.off_noWrap ho (by decide)).2.1
private theorem eqHi_u8 {s1 s2 : SvmState} {b o n : UInt64} (heq : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s2.mem x)
    (hb : SpanValid b n) (ho : o.toNat < n.toNat) : s1.readU8 (b + o) = s2.readU8 (b + o) :=
  heq (b + o) (by rw [(hb.off_noWrap (w := 1) ho (by decide)).1]; exact Nat.le_trans hb.1 (Nat.le_add_right _ _))
private theorem eqHi_pk {s1 s2 : SvmState} {b o n : UInt64} (heq : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s2.mem x)
    (hb : SpanValid b n) (ho : o.toNat + 32 ≤ n.toNat) : readPubkey s1 (b + o) = readPubkey s2 (b + o) :=
  readPubkey_eq_of_memEqRange (hb.off_noWrap (w := 32) ho (by decide)).2.1 fun x hx =>
    heq x (Nat.le_trans (by rw [(hb.off_noWrap (w := 32) ho (by decide)).1]; exact Nat.le_trans hb.1 (Nat.le_add_right _ _)) hx.1)
private theorem wr64_disj {b sz w r v : UInt64} {s : SvmState} (hv : SpanValid b sz)
    (hw : w.toNat + 8 ≤ sz.toNat) (hr : r.toNat + 8 ≤ sz.toNat) (hsep : w.toNat + 8 ≤ r.toNat ∨ r.toNat + 8 ≤ w.toNat) :
    (s.writeU64 (b + w) v).readU64 (b + r) = s.readU64 (b + r) :=
  readU64_eq_of_memEqRange (hv.off_noWrap hr (by decide)).2.1 fun x hx => mem_writeU64_outside_span _ _ x _ (hv.off_noWrap hw (by decide)).2.1
    (spanValid_field_disj hv hr hw (by unfold FieldSpan.disjoint; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hsep.symm) hx)
private theorem wr64_other {b1 l1 b2 l2 w r v : UInt64} {s : SvmState} (h1 : SpanValid b1 l1) (h2 : SpanValid b2 l2)
    (hd : spansDisjoint b1 l1 b2 l2) (hw : w.toNat + 8 ≤ l1.toNat) (hr : r.toNat + 8 ≤ l2.toNat) :
    (s.writeU64 (b1 + w) v).readU64 (b2 + r) = s.readU64 (b2 + r) :=
  readU64_eq_of_memEqRange (h2.off_noWrap hr (by decide)).2.1 fun x hx => mem_writeU64_outside_span _ _ x _ (h1.off_noWrap hw (by decide)).2.1 fun hi =>
    not_inSpan_of_spansDisjoint hd (h2.inSpan_sub hr hx) (h1.inSpan_sub hw hi)

private theorem getClockSlot_succeeds_cm (s : SvmState) (hSpLo : 48 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ s', Program.getClockSlot s = .ok s.slot s' ∧ s'.stackSp = s.stackSp - 40 ∧ (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  have : (40 : UInt64).toNat = 40 := rfl; have := u64_sub_toNat_noWrap (by change (40 : UInt64).toNat ≤ s.stackSp.toNat; omega)
  obtain ⟨s', hL, hSp', _⟩ := LeanSVM.Verify.getClockSlot_succeeds s (by omega) fun hz => by have := congrArg UInt64.toNat hz; change (s.stackSp - 40).toNat = 0 at this; omega
  exact ⟨s', (prog_getClockSlot_ok_iff_leanSVM s.slot s s').mpr hL, hSp', fun x hx => (do_getSlot_ok (by omega) hSpHi hL).2.2.2.1 x (by omega)⟩

private theorem findLegLoop_eq_of_first_cm (fData mid slotIdx : UInt64) (s : SvmState) (hSlot : slotIdx.toNat < 8)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0) (hMid : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = mid)
    (hFirst : ∀ j : Nat, j < slotIdx.toNat → s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) = 0 ∨
      s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.marketId) ≠ mid) :
    Program.findLegLoop fData mid 0 s = .ok slotIdx s := by
  suffices ∀ n (i : UInt64), i.toNat ≤ slotIdx.toNat → slotIdx.toNat - i.toNat = n → Program.findLegLoop fData mid i s = .ok slotIdx s from
    this slotIdx.toNat 0 (Nat.zero_le _) (Nat.sub_zero _)
  intro n; induction n with
  | zero =>
    intro i _ _; have : i = slotIdx := UInt64.toNat_inj.mp (by omega); subst this; unfold Program.findLegLoop
    simp only [show ¬ (i ≥ MAX_LEGS) from fun h => by have := UInt64.le_iff_toNat_le.mp h; change 8 ≤ i.toNat at this; omega, ↓reduceDIte]
    exact step_ld8 (by simp only [bne_iff_ne.mpr hAct, ↓reduceIte]; exact step_ld64 (by simp only [beq_iff_eq.mpr hMid, ↓reduceIte]; rfl))
  | succ k ih =>
    intro i _ _; unfold Program.findLegLoop; have h1 : (1 : UInt64).toNat = 1 := rfl
    have hI1 : (i + 1).toNat = i.toNat + 1 := by rw [u64_add_toNat_noWrap (by rw [h1]; omega), h1]
    simp only [show ¬ (i ≥ MAX_LEGS) from fun h => by have := UInt64.le_iff_toNat_le.mp h; change 8 ≤ i.toNat at this; omega, ↓reduceDIte]
    refine step_ld8 ?_
    rcases hFirst i.toNat (by omega) with h0 | hne
    · rw [UInt64.ofNat_toNat] at h0; simp only [h0, show ((0 : UInt8) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact ih (i + 1) (by rw [hI1]; omega) (by rw [hI1]; omega)
    · by_cases ha : s.readU8 (Program.legPtrAt fData i + LegOff.active) = 0
      · simp only [ha, show ((0 : UInt8) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact ih (i + 1) (by rw [hI1]; omega) (by rw [hI1]; omega)
      · simp only [bne_iff_ne.mpr ha, ↓reduceIte]; refine step_ld64 ?_; rw [UInt64.ofNat_toNat] at hne; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact ih (i + 1) (by rw [hI1]; omega) (by rw [hI1]; omega)

private theorem parseStrict3_implies_ixOnly_cm {input : Ptr} {dupErr : UInt64} {s : SvmState}
    {a0 a1 a2 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr} (h : parseStrict3 input dupErr s = .ok (a0, a1, a2, ix, pid) s) :
    let n := s.readU64 input
    parseIxOnly input s = .ok (n, a0, ix, pid) s ∧ n ≥ 3 ∧ AccountView.nextCursor a0 s = .ok a1 s ∧
    AccountView.nextCursor a1 s = .ok a2 s ∧ Program.requireNonDup a0 s = .ok () s ∧
    Program.requireNonDup a1 s = .ok () s ∧ Program.requireNonDup a2 s = .ok () s ∧ ∃ after2, AccountView.nextCursor a2 s = .ok after2 s := by
  have ⟨_, hn, hm0, hm1, hm2⟩ := Input.parseStrict3_sound input dupErr s s a0 a1 a2 ix pid h
  unfold Input.parseStrict3 at h
  rcases (bind_ok_iff ..).mp h with ⟨⟨b0, b1, b2, bix, bpid⟩, s1, hp, hnd⟩; dsimp only at hnd
  rcases (bind_ok_iff ..).mp hnd with ⟨_, s2, hnd0, hnd1'⟩; rcases (AccountView.requireNonDup_ok_iff _ _ _ _).mp hnd0 with ⟨_, hs12⟩
  rcases (bind_ok_iff ..).mp hnd1' with ⟨_, s3, hnd1, hnd2'⟩; rcases (AccountView.requireNonDup_ok_iff _ _ _ _).mp hnd1 with ⟨_, hs23⟩
  rcases (bind_ok_iff ..).mp hnd2' with ⟨_, s4, hnd2, hret⟩; rcases (AccountView.requireNonDup_ok_iff _ _ _ _).mp hnd2 with ⟨_, hs34⟩
  rw [pure_ok_iff] at hret; rcases hret with ⟨hEq, hs4⟩; cases hEq; rw [← hs12, ← hs23, ← hs34, ← hs4] at hp
  unfold Input.parse3 at hp; rcases (bind_ok_iff ..).mp hp with ⟨_, _, hNum, hp⟩; unfold Input.numAccounts rawLoadU64 at hNum; cases hNum
  rcases (do_require_bind_ok ..).mp hp with ⟨_, hp⟩
  rcases (bind_ok_iff ..).mp hp with ⟨_, _, hN1, hp⟩; have hsC1 := PureM.nextCursor _ _ _ _ hN1; rw [hsC1] at hN1 hp
  rcases (bind_ok_iff ..).mp hp with ⟨_, _, hN2, hp⟩; have hsC2 := PureM.nextCursor _ _ _ _ hN2; rw [hsC2] at hN2 hp
  rcases (bind_ok_iff ..).mp hp with ⟨after2, _, hNA2, hp⟩; have hsA2 := PureM.nextCursor _ _ _ _ hNA2; rw [hsA2] at hNA2 hp
  rcases (bind_ok_iff ..).mp hp with ⟨after, _, hSk, hp⟩; have hsSk := Input.skipAccounts_preserves_state _ _ _ _ _ hSk; rw [hsSk] at hSk hp
  rcases (bind_ok_iff ..).mp hp with ⟨_, _, hLd, hRet⟩; unfold rawLoadU64 at hLd; cases hLd; rw [pure_ok_iff] at hRet; rcases hRet with ⟨hEq2, _⟩; cases hEq2
  have hnNat := UInt64.le_iff_toNat_le.mp hn; have : (0 : UInt64).toNat = 0 := rfl; have : (1 : UInt64).toNat = 1 := rfl; have : (3 : UInt64).toNat = 3 := rfl
  have hNe0 : s.readU64 input ≠ 0 := fun e => by rw [e] at hnNat; omega
  have hNe1 : s.readU64 input - 1 ≠ 0 := fun e => by have := congrArg UInt64.toNat e; rw [u64_sub_toNat_noWrap (by omega)] at this; omega
  have hNe2 : s.readU64 input - 1 - 1 ≠ 0 := fun e => by have := congrArg UInt64.toNat e; rw [u64_sub_toNat_noWrap (by rw [u64_sub_toNat_noWrap (by omega)]; omega), u64_sub_toNat_noWrap (by omega)] at this; omega
  have hSub3 : s.readU64 input - 1 - 1 - 1 = s.readU64 input - 3 := UInt64.toNat_inj.mp (by
    rw [u64_sub_toNat_noWrap (by rw [u64_sub_toNat_noWrap (by rw [u64_sub_toNat_noWrap (by omega)]; omega), u64_sub_toNat_noWrap (by omega)]; omega),
        u64_sub_toNat_noWrap (by rw [u64_sub_toNat_noWrap (by omega)]; omega), u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]; omega)
  have hIxOnly : parseIxOnly input s = .ok (s.readU64 input, Input.firstAccount input, { ptr := after + 8, len := s.readU64 after }, after + 8 + s.readU64 after) s := by
    unfold Input.parseIxOnly; refine step_ok (by unfold Input.numAccounts rawLoadU64; rfl) (step_ok ?_ (step_ok (by unfold rawLoadU64; rfl) rfl))
    unfold Input.skipAccounts; simp only [hNe0, ↓reduceDIte]; refine step_ok hN1 ?_
    unfold Input.skipAccounts; simp only [hNe1, ↓reduceDIte]; refine step_ok hN2 ?_
    unfold Input.skipAccounts; simp only [hNe2, ↓reduceDIte]; refine step_ok hNA2 ?_; rw [hSub3]; exact hSk
  have hND : ∀ a : AccountView, s.mem a = ABI.nonDupMarker → Program.requireNonDup a s = .ok () s := fun a ha => by
    unfold Program.requireNonDup rawLoadU8; exact step_ok rfl (by rw [show s.readU8 a = ABI.nonDupMarker from ha]; rfl)
  exact ⟨hIxOnly, hn, hN1, hN2, hND _ hm0, hND _ hm1, hND _ hm2, ⟨after2, hNA2⟩⟩

private theorem mulDiv64Sat_succeeds_cm (a b denom : UInt64) (s : SvmState) (hDen : 0 < denom.toNat) (hSp : StackRoom s 8) :
    ∃ r s', Program.mulDiv64Sat a b denom s = .ok r s' ∧ (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧ StackStep s s' 8 := by
  unfold Program.mulDiv64Sat; by_cases hHi : Program.mulHi64 a b ≥ denom
  · exact ⟨0xFFFFFFFFFFFFFFFF, s, by simp only [hHi, ↓reduceIte]; rfl, fun _ _ => rfl, StackStep.refl s 8⟩
  · have hHiLt : (a.toNat * b.toNat) / 2 ^ 64 < denom.toNat := by rw [← mulHi64_toNat]; exact Nat.lt_of_not_le fun h => hHi (UInt64.le_iff_toNat_le.mpr h)
    have hMulLt : a.toNat * b.toNat < denom.toNat * 2 ^ 64 := by have := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64); have := Nat.mod_lt (a.toNat * b.toNat) (by decide : 0 < 2 ^ 64); omega
    have h8 : (8 : UInt64).toNat = 8 := rfl
    obtain ⟨q, s', hOk, _, hsp, hFr⟩ := Math.mulDiv64_succeeds a b denom s (fun h => by subst h; cases hDen) (Nat.div_lt_of_lt_mul hMulLt) (by have := hSp.1; omega)
    have hSt : StackStep s s' 8 := by
      unfold StackStep; have := hSp.1; rcases hsp with he | he
      · rw [he]; omega
      · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    exact ⟨q, s', by simp only [hHi, ↓reduceIte]; exact hOk, fun x hx => hFr x (Or.inr (UInt64.le_iff_toNat_le.mpr hx)), hSt⟩

private theorem mulDiv64CeilSat_succeeds_cm (a b denom : UInt64) (s : SvmState) (hDen : 0 < denom.toNat) (hSp : StackRoom s 8) :
    ∃ r s', Program.mulDiv64CeilSat a b denom s = .ok r s' ∧ r.toNat = mulDivCeilSatNat a.toNat b.toNat denom.toNat ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧ StackStep s s' 8 := by
  unfold Program.mulDiv64CeilSat; by_cases hHi : Program.mulHi64 a b ≥ denom
  · have hDiv : 2 ^ 64 ≤ a.toNat * b.toNat / denom.toNat := (Nat.le_div_iff_mul_le hDen).mpr (Nat.le_trans (Nat.mul_le_mul_left _ (by rw [← mulHi64_toNat]; exact UInt64.le_iff_toNat_le.mp hHi)) (Nat.mul_div_le _ _))
    exact ⟨0xFFFFFFFFFFFFFFFF, s, by simp only [hHi, ↓reduceIte]; rfl, (Nat.min_eq_left (Nat.le_trans (by decide : 2 ^ 64 - 1 ≤ 2 ^ 64) (Nat.le_trans hDiv (mulDivNat_le_ceil _ _ _)))).symm, fun _ _ => rfl, StackStep.refl s 8⟩
  · have hHiLt : (a.toNat * b.toNat) / 2 ^ 64 < denom.toNat := by rw [← mulHi64_toNat]; exact Nat.lt_of_not_le fun h => hHi (UInt64.le_iff_toNat_le.mpr h)
    have hMulLt : a.toNat * b.toNat < denom.toNat * 2 ^ 64 := by have := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64); have := Nat.mod_lt (a.toNat * b.toNat) (by decide : 0 < 2 ^ 64); omega
    have h8 : (8 : UInt64).toNat = 8 := rfl
    obtain ⟨q, s', hOk, _, hsp, hFr⟩ := Math.mulDiv64_succeeds a b denom s (fun h => by subst h; cases hDen) (Nat.div_lt_of_lt_mul hMulLt) (by have := hSp.1; omega)
    have hSt : StackStep s s' 8 := by
      unfold StackStep; have := hSp.1; rcases hsp with he | he
      · rw [he]; omega
      · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    have hRes : Program.mulDiv64CeilSat a b denom s = .ok (if q == 0xFFFFFFFFFFFFFFFF then 0xFFFFFFFFFFFFFFFF else if (a ||| b) ≤ 0xFFFFFFFF then (if (a * b) % denom == 0 then q else q + 1) else if q * denom == a * b then q else q + 1) s' := by
      unfold Program.mulDiv64CeilSat; simp only [hHi, ↓reduceIte]; refine step_ok hOk ?_; split; rfl; split <;> split <;> rfl
    exact ⟨_, s', hRes, (mulDiv64CeilSat_spec a b denom _ s s' hSp hDen hRes).1, fun x hx => hFr x (Or.inr (UInt64.le_iff_toNat_le.mpr hx)), hSt⟩

private theorem computeMarginWithFloor_succeeds_cm (effRaw markP mmBps floor : UInt64) (s : SvmState) (hSp : StackRoom s 16)
    (hNoOv1 : (effRaw.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hNoOv2 : (((effRaw.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64) :
    ∃ r s', Program.computeMarginWithFloor effRaw markP mmBps floor s = .ok r s' ∧ r.toNat = specMarginWithFloor effRaw markP mmBps floor ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧ StackStep s s' 16 := by
  unfold Program.computeMarginWithFloor Program.computeMarginReq specMarginWithFloor; by_cases hz : effRaw == 0
  · exact ⟨0, s, by simp only [hz, ↓reduceIte, Pure.pure, SolanaM.pure], by simp [beq_iff_eq.mp hz], fun _ _ => rfl, StackStep.refl s 16⟩
  · have hzF := Bool.eq_false_iff.mpr hz; simp only [hzF, Bool.false_eq_true, ↓reduceIte]; have h8 : (8 : UInt64).toNat = 8 := rfl
    obtain ⟨n1, s1, hmd1, hn1, hsp1, hmem1⟩ := Math.mulDiv64Ceil_succeeds effRaw markP POS_SCALE s (by decide) hNoOv1 (by have := hSp.1; omega)
    have hSp1B : s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by have := hSp.1; rcases hsp1 with he | he; rw [he]; omega; rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    obtain ⟨r0, s2, hmd2, hr0, hsp2, hmem2⟩ := Math.mulDiv64Ceil_succeeds n1 mmBps BPS_DEN s1 (by decide) (by rw [hn1]; exact hNoOv2) (by have := hSp.1; omega)
    have hSp2B : s.stackSp.toNat - 16 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ s.stackSp.toNat := by have := hSp.1; rcases hsp2 with he | he; rw [he]; omega; rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    refine ⟨if r0 < floor then floor else r0, s2, step_ok (step_ok hmd1 hmd2) rfl, ?_,
      fun x hx => (hmem2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))).trans (hmem1 x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))), ⟨hSp2B.1, hSp2B.2⟩⟩
    by_cases hlt : r0 < floor <;> simp only [hlt, ↓reduceIte]
    · have h1 := UInt64.lt_iff_toNat_lt.mp hlt; rw [hr0, hn1] at h1; exact (Nat.max_eq_right (Nat.le_of_lt h1)).symm
    · have h1 := Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); rw [hr0, hn1] at h1 ⊢; exact (Nat.max_eq_left h1).symm

private theorem creditMarketFromLoser_ok_cm (dData mData capDeb : UInt64) {s : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hOvI : (s.readU64 (dData + DexOff.totalInsurance)).toNat + capDeb.toNat < 2 ^ 64)
    (hOvR : (s.readU64 (dData + DexOff.totalResidual)).toNat + capDeb.toNat < 2 ^ 64)
    (hOvMI : (s.readU64 (mData + MktOff.insurance)).toNat + capDeb.toNat < 2 ^ 64)
    (hOvMR : (s.readU64 (mData + MktOff.realizedPool)).toNat + capDeb.toNat < 2 ^ 64) :
    ∃ s', Program.creditMarketFromLoser dData mData capDeb s = .ok () s' := by
  let fronted := s.readU64 (mData + MktOff.insFronted); let repay := if capDeb < fronted then capDeb else fronted
  have hRF : repay.toNat ≤ fronted.toNat := by dsimp only [repay]; split; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›); exact Nat.le_refl _
  have hRC : repay.toNat ≤ capDeb.toNat := by dsimp only [repay]; split; exact Nat.le_refl _; exact Nat.le_of_not_lt fun h => ‹¬ capDeb < fronted› (UInt64.lt_iff_toNat_lt.mpr h)
  have hR : ∃ s1, (if repay > 0 then do { Program.subU64At mData MktOff.insFronted repay; Program.addU64At mData MktOff.insurance repay;
      Program.addU64At dData DexOff.totalInsurance repay; storeU64 mData MktOff.cumRepaid ((← loadU64 mData MktOff.cumRepaid) + repay) } else pure ()) s = .ok () s1 ∧
      s1.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) ∧ s1.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) := by
    by_cases hp : repay > 0
    · let s1 := s.writeU64 (mData + MktOff.insFronted) (fronted - repay); let s2 := s1.writeU64 (mData + MktOff.insurance) (s1.readU64 (mData + MktOff.insurance) + repay)
      have h1I := wr64_disj (w := MktOff.insFronted) (r := MktOff.insurance) (v := fronted - repay) (s := s) hm (by decide) (by decide) (by decide)
      have h2DI := wr64_other (w := MktOff.insurance) (r := DexOff.totalInsurance) (v := s1.readU64 (mData + MktOff.insurance) + repay) (s := s1) hm hd (spansDisjoint_symm hDM) (by decide) (by decide)
      have h1DI := wr64_other (w := MktOff.insFronted) (r := DexOff.totalInsurance) (v := fronted - repay) (s := s) hm hd (spansDisjoint_symm hDM) (by decide) (by decide)
      exact ⟨_, by simp only [hp, ↓reduceIte]; exact step_ok ((prog_subU64At_ok_iff ..).mpr ⟨hRF, rfl⟩) (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [h1I]; omega, rfl⟩) (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [h2DI, h1DI]; omega, rfl⟩) (step_ld64 (step_st64 rfl)))),
        (wr64_disj hm (by decide) (by decide) (by decide)).trans ((wr64_other hd hm hDM (by decide) (by decide)).trans ((wr64_disj hm (by decide) (by decide) (by decide)).trans (wr64_disj hm (by decide) (by decide) (by decide)))),
        (wr64_other hm hd (spansDisjoint_symm hDM) (by decide) (by decide)).trans ((wr64_disj hd (by decide) (by decide) (by decide)).trans ((wr64_other hm hd (spansDisjoint_symm hDM) (by decide) (by decide)).trans (wr64_other hm hd (spansDisjoint_symm hDM) (by decide) (by decide))))⟩
    · exact ⟨s, by simp only [hp, ↓reduceIte]; rfl, rfl, rfl⟩
  obtain ⟨s1, hR1, h1MR, h1DR⟩ := hR; let toR := capDeb - repay; have hToRL : toR.toNat ≤ capDeb.toNat := by rw [u64_sub_toNat_noWrap hRC]; omega
  have hR2 : ∃ s2, (if toR > 0 then do { Program.addU64At mData MktOff.realizedPool toR; Program.addU64At dData DexOff.totalResidual toR } else pure ()) s1 = .ok () s2 := by
    by_cases hp : toR > 0
    · let s2 := s1.writeU64 (mData + MktOff.realizedPool) (s1.readU64 (mData + MktOff.realizedPool) + toR)
      exact ⟨_, by simp only [hp, ↓reduceIte]; exact step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [h1MR]; omega, rfl⟩) ((prog_addU64At_ok_iff ..).mpr ⟨by rw [wr64_other hm hd (spansDisjoint_symm hDM) (by decide) (by decide) (s := s1), h1DR]; omega, rfl⟩)⟩
    · exact ⟨s1, by simp only [hp, ↓reduceIte]; rfl⟩
  obtain ⟨s2, hToR⟩ := hR2; refine ⟨s2, ?_⟩; unfold Program.creditMarketFromLoser; refine step_ld64 ?_
  by_cases hp : repay > 0 <;> simp only [fronted, repay, hp, ↓reduceIte] at hR1 ⊢
  · rcases (bind_ok_iff ..).mp hR1 with ⟨_, _, h1, hb⟩; rcases (bind_ok_iff ..).mp hb with ⟨_, _, h2, hc⟩
    rcases (bind_ok_iff ..).mp hc with ⟨_, _, h3, hd1⟩; rcases (bind_ok_iff ..).mp hd1 with ⟨_, _, h4, h5⟩; exact step_ok h1 (step_ok h2 (step_ok h3 (step_ok h4 (step_ok h5 hToR))))
  · rcases (pure_ok_iff ..).mp hR1 with ⟨_, rfl⟩; exact hToR

private theorem writeOffShortfall_succeeds_cm (dData mData sf : UInt64) {s : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hBGe : (s.readU64 (mData + MktOff.buffer)).toNat ≤ (s.readU64 (dData + DexOff.totalBuffer)).toNat)
    (hIGe : (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s.readU64 (dData + DexOff.totalInsurance)).toNat)
    (hRGe : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat)
    (h5Ov : (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
      (s.readU64 (dData + DexOff.totalBuffer)).toNat < 2 ^ 64) :
    ∃ s', Program.writeOffShortfall dData mData sf true s = .ok sf s' := by
  by_cases hz : sf = 0
  · exact ⟨s, by unfold Program.writeOffShortfall; simp only [hz]; rfl⟩
  · let buf := s.readU64 (mData + MktOff.buffer); let chg := if sf < buf then sf else buf
    have hChgLe : chg.toNat ≤ buf.toNat := by dsimp only [chg]; split; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›); exact Nat.le_refl _
    have hChgOk : ∃ s4, (if chg > 0 then do { Program.subU64At mData MktOff.buffer chg; Program.subU64At dData DexOff.totalBuffer chg;
        storeU64 mData MktOff.cumBadDebtPaid ((← loadU64 mData MktOff.cumBadDebtPaid) + chg); Program.creditMarketFromLoser dData mData chg } else pure ()) s = .ok () s4 := by
      by_cases hp : chg > 0
      · let sa := s.writeU64 (mData + MktOff.buffer) (buf - chg); let sb := sa.writeU64 (dData + DexOff.totalBuffer) (sa.readU64 (dData + DexOff.totalBuffer) - chg)
        let sc := sb.writeU64 (mData + MktOff.cumBadDebtPaid) (sb.readU64 (mData + MktOff.cumBadDebtPaid) + chg)
        have hDB := wr64_other (w := MktOff.buffer) (r := DexOff.totalBuffer) (v := buf - chg) (s := s) hm hd (spansDisjoint_symm hDM) (by decide) (by decide)
        have hM' : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 400 ∨ 408 ≤ o.toNat) → (o.toNat + 8 ≤ 456 ∨ 464 ≤ o.toNat) → sc.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hs1 hs2 => by
          rw [wr64_disj (w := MktOff.cumBadDebtPaid) (r := o) hm (by decide) ho (by rw [show MktOff.cumBadDebtPaid.toNat = 456 from rfl]; exact hs2.symm), wr64_other hd hm hDM (by decide) ho,
              wr64_disj (w := MktOff.buffer) (r := o) hm (by decide) ho (by rw [show MktOff.buffer.toNat = 400 from rfl]; exact hs1.symm)]
        have hD' : ∀ o : UInt64, o.toNat + 8 ≤ 136 → (o.toNat + 8 ≤ 128 ∨ 136 ≤ o.toNat) → sc.readU64 (dData + o) = s.readU64 (dData + o) := fun o ho hs => by
          rw [wr64_other hm hd (spansDisjoint_symm hDM) (by decide) ho, wr64_disj (w := DexOff.totalBuffer) (r := o) hd (by decide) ho (by rw [show DexOff.totalBuffer.toNat = 128 from rfl]; exact hs.symm),
              wr64_other hm hd (spansDisjoint_symm hDM) (by decide) ho]
        have hChgDB : chg.toNat ≤ (s.readU64 (dData + DexOff.totalBuffer)).toNat := Nat.le_trans hChgLe hBGe
        obtain ⟨s4, hCr⟩ := creditMarketFromLoser_ok_cm dData mData chg (s := sc) hd hm hDM
          (by rw [hD' DexOff.totalInsurance (by decide) (by decide)]; omega) (by rw [hD' DexOff.totalResidual (by decide) (by decide)]; omega)
          (by rw [hM' MktOff.insurance (by decide) (by decide) (by decide)]; omega) (by rw [hM' MktOff.realizedPool (by decide) (by decide) (by decide)]; omega)
        exact ⟨s4, by simp only [hp, ↓reduceIte]; exact step_ok ((prog_subU64At_ok_iff ..).mpr ⟨hChgLe, rfl⟩) (step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [hDB]; exact Nat.le_trans hChgLe hBGe, rfl⟩) (step_ld64 (step_st64 hCr)))⟩
      · exact ⟨s, by simp only [hp, ↓reduceIte]; rfl⟩
    obtain ⟨s4, hC⟩ := hChgOk; refine ⟨s4, ?_⟩; unfold Program.writeOffShortfall
    simp only [show (sf == 0) = false from beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    refine step_ld64 ?_
    by_cases hp : chg > 0
    · have hC' := hC; simp only [hp, ↓reduceIte] at hC'; dsimp only [buf, chg] at hp hC' ⊢; simp only [hp, ↓reduceIte]
      rcases (bind_ok_iff ..).mp hC' with ⟨_, _, h1, hb⟩; rcases (bind_ok_iff ..).mp hb with ⟨_, _, h2, hc⟩
      rcases (bind_ok_iff ..).mp hc with ⟨_, _, h3, hd1⟩; rcases (bind_ok_iff ..).mp hd1 with ⟨_, _, h4, h5⟩
      exact step_ok h1 (step_ok h2 (step_ok h3 (step_ok h4 (step_ok h5 rfl))))
    · have hC' := hC; simp only [hp, ↓reduceIte] at hC'; rcases (pure_ok_iff ..).mp hC' with ⟨_, rfl⟩
      dsimp only [buf, chg] at hp ⊢; simp only [hp, ↓reduceIte]; rfl

private theorem settleFirewall_credit_cm (dData mData fData lp capDeb : UInt64) {s : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hLpV : SpanValid lp PflOff.legStride)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hDisjDL : spansDisjoint dData DexOff.size lp PflOff.legStride)
    (hLpSub : ∀ x, inSpan lp PflOff.legStride x → inSpan fData PflOff.size x)
    (hCapLe : capDeb.toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat)
    (h5Ov : (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
      (s.readU64 (dData + DexOff.totalBuffer)).toNat < 2 ^ 64)
    (hRLe : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat)
    (hILe : (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s.readU64 (dData + DexOff.totalInsurance)).toNat) :
    ∃ s', (if capDeb > 0 then do { Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb } else pure ()) s = .ok () s' ∧
      s'.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) ∧
      s'.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) ∧
      s'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s'.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (dData + DexOff.totalInsurance)).toNat ∧
      s'.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) := by
  by_cases hp : capDeb > 0
  · let sa := s.writeU64 (dData + DexOff.totalCapital) (s.readU64 (dData + DexOff.totalCapital) - capDeb)
    have haD : ∀ o : UInt64, o.toNat + 8 ≤ 136 → (o.toNat + 8 ≤ 96 ∨ 104 ≤ o.toNat) → sa.readU64 (dData + o) = s.readU64 (dData + o) := fun o ho hs => wr64_disj hd (by decide) ho (by rw [show DexOff.totalCapital.toNat = 96 from rfl]; exact hs.symm)
    have haM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → sa.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho => wr64_other hd hm hDM (by decide) ho
    have hOvI : (sa.readU64 (dData + DexOff.totalInsurance)).toNat + capDeb.toNat < 2 ^ 64 := by rw [haD _ (by decide) (by decide)]; omega
    have hOvR : (sa.readU64 (dData + DexOff.totalResidual)).toNat + capDeb.toNat < 2 ^ 64 := by rw [haD _ (by decide) (by decide)]; omega
    have hOvMI : (sa.readU64 (mData + MktOff.insurance)).toNat + capDeb.toNat < 2 ^ 64 := by rw [haM _ (by decide)]; omega
    have hOvMR : (sa.readU64 (mData + MktOff.realizedPool)).toNat + capDeb.toNat < 2 ^ 64 := by rw [haM _ (by decide)]; omega
    obtain ⟨s', hCr⟩ := creditMarketFromLoser_ok_cm dData mData capDeb (s := sa) hd hm hDM hOvI hOvR hOvMI hOvMR
    obtain ⟨hOut, _, _, hMI, hDI, hMR, hDR, _⟩ := kernel_creditMarketFromLoser_spec dData mData capDeb sa s' hd hm hDM hCr
    have hDisjF : ∀ x, CreditLoserFootprint dData mData x → ¬ inSpan fData PflOff.size x := fun x hc hx => by
      rcases hc with h | h | h | h | h | h <;> first | exact not_inSpan_of_spansDisjoint hMF hx (hm.inSpan_sub (by decide) h) | exact not_inSpan_of_spansDisjoint hDF hx (hd.inSpan_sub (by decide) h)
    have hOut' : memEqOutside s'.mem sa.mem (MemStackOr (CreditLoserFootprint dData mData)) := memEqOutside_weaken hOut (fun _ h => Or.inr h)
    have hMR' : (s'.readU64 (mData + MktOff.realizedPool)).toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat +
        (capDeb.toNat - min capDeb.toNat (s.readU64 (mData + MktOff.insFronted)).toNat) := by
      rw [hMR, haM MktOff.realizedPool (by decide), haM MktOff.insFronted (by decide)]
    have hDR' : (s'.readU64 (dData + DexOff.totalResidual)).toNat = (s.readU64 (dData + DexOff.totalResidual)).toNat +
        (capDeb.toNat - min capDeb.toNat (s.readU64 (mData + MktOff.insFronted)).toNat) := by
      rw [hDR, haD DexOff.totalResidual (by decide) (by decide), haM MktOff.insFronted (by decide)]
    have hMI' : (s'.readU64 (mData + MktOff.insurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat +
        min capDeb.toNat (s.readU64 (mData + MktOff.insFronted)).toNat := by
      rw [hMI, haM MktOff.insurance (by decide), haM MktOff.insFronted (by decide)]
    have hDI' : (s'.readU64 (dData + DexOff.totalInsurance)).toNat = (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        min capDeb.toNat (s.readU64 (mData + MktOff.insFronted)).toNat := by
      rw [hDI, haD DexOff.totalInsurance (by decide) (by decide), haM MktOff.insFronted (by decide)]
    have hDisjM_TP : ∀ x, inSpan (mData + MktOff.totalPosPnl) 8 x → ¬ CreditLoserFootprint dData mData x := fun x hx hc => by
      have c8 : (8 : UInt64).toNat = 8 := rfl
      have mBad : ∀ o2 : UInt64, o2.toNat + 8 ≤ 464 → (o2.toNat + 8 ≤ 192 ∨ 200 ≤ o2.toNat) → inSpan (mData + o2) 8 x → False := fun o2 ho hs h =>
        spanValid_field_disj hm (by decide) ho (by unfold FieldSpan.disjoint; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, show MktOff.totalPosPnl.toNat = 192 from rfl, c8]; exact hs.symm) hx h
      have dBad : ∀ o2 : UInt64, o2.toNat + 8 ≤ 136 → inSpan (dData + o2) 8 x → False := fun o2 ho h =>
        not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) hx) (hd.inSpan_sub ho h)
      rcases hc with h | h | h | h | h | h
      · exact mBad _ (by decide) (Or.inr (by decide)) h
      · exact mBad _ (by decide) (Or.inl (by decide)) h
      · exact dBad _ (by decide) h
      · exact mBad _ (by decide) (Or.inr (by decide)) h
      · exact mBad _ (by decide) (Or.inl (by decide)) h
      · exact dBad _ (by decide) h
    exact ⟨s', by simp only [hp, ↓reduceIte]; exact step_ok ((prog_subU64At_ok_iff ..).mpr ⟨hCapLe, rfl⟩) hCr,
      (hf.memEqOutside_readU64 (by decide) hOut' fun x hx hc => hDisjF x hc (hf.inSpan_sub (by decide) hx)).trans (wr64_other (w := DexOff.totalCapital) (r := PflOff.capital) (s := s) hd hf hDF (by decide) (by decide)),
      (hLpV.memEqOutside_readU64 (by decide) hOut' fun x hx hc => hDisjF x hc (hLpSub x (hLpV.inSpan_sub (by decide) hx))).trans (wr64_other (w := DexOff.totalCapital) (r := LegOff.lockedMm) (s := s) hd hLpV hDisjDL (by decide) (by decide)),
      (hf.memEqOutside_readU64 (by decide) hOut' fun x hx hc => hDisjF x hc (hf.inSpan_sub (by decide) hx)).trans (wr64_other (w := DexOff.totalCapital) (r := PflOff.totalLockedMm) (s := s) hd hf hDF (by decide) (by decide)),
      by rw [hMR', hDR']; exact Nat.add_le_add_right hRLe _,
      by rw [hMI', hDI']; exact Nat.add_le_add_right hILe _,
      (hm.memEqOutside_readU64 (by decide) hOut' hDisjM_TP).trans (haM MktOff.totalPosPnl (by decide))⟩
  · exact ⟨s, by simp only [hp, ↓reduceIte]; rfl, rfl, rfl, rfl, hRLe, hILe, rfl⟩

private theorem settleFirewall_debits_cm (dData mData fData slotIdx posPnl loss : UInt64) {s : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hSlot : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hPnlLeT : posPnl.toNat ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat)
    (hLockLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hCapLeD : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat) :
    let lp := Program.legPtrAt fData slotIdx; let pnlBurned := if loss < posPnl then loss else posPnl; let rem1 := loss - pnlBurned
    ∃ freeCap freeDeb legLock lockDeb s1 s2 s3,
      let rem2 := rem1 - freeDeb
      freeDeb = (if rem1 < freeCap then rem1 else freeCap) ∧ lockDeb = (if rem2 < legLock then rem2 else legLock) ∧
      freeCap = s1.readU64 (fData + PflOff.capital) ∧ legLock = s2.readU64 (lp + LegOff.lockedMm) ∧
      (if pnlBurned > 0 then Program.subU64At mData MktOff.totalPosPnl pnlBurned else pure ()) s = .ok () s1 ∧
      (if freeDeb > 0 then storeU64 fData PflOff.capital (freeCap - freeDeb) else pure ()) s1 = .ok () s2 ∧
      (if lockDeb > 0 then do { storeU64 lp LegOff.lockedMm (legLock - lockDeb); Program.subU64At fData PflOff.totalLockedMm lockDeb } else pure ()) s2 = .ok () s3 ∧
      s3.readU64 (fData + PflOff.capital) = freeCap - freeDeb ∧ s3.readU64 (lp + LegOff.lockedMm) = legLock - lockDeb ∧
      (s3.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s3.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      freeDeb.toNat + lockDeb.toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 136 → s3.readU64 (dData + o) = s.readU64 (dData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 192 ∨ 200 ≤ o.toNat) → s3.readU64 (mData + o) = s.readU64 (mData + o)) ∧
      (s3.readU64 (mData + MktOff.totalPosPnl)).toNat + pnlBurned.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat := by
  intro lp pnlBurned rem1; have hLpV := legPtrAt_spanValid hf hSlot
  have hHdrV : SpanValid fData PflOff.headerSize := ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHL := legPtrAt_disj_hdr hf hSlot; have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hSlot
  have hDisjDL : spansDisjoint dData DexOff.size lp PflOff.legStride := by have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl; unfold spansDisjoint at hDF ⊢; rcases hDF with h | h <;> omega
  have hDisjML : spansDisjoint mData MktOff.size lp PflOff.legStride := by have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl; unfold spansDisjoint at hMF ⊢; rcases hMF with h | h <;> omega
  have hBurnLe : pnlBurned.toNat ≤ posPnl.toNat := by dsimp only [pnlBurned]; split; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›); exact Nat.le_refl _
  let s1 := if pnlBurned > 0 then s.writeU64 (mData + MktOff.totalPosPnl) (s.readU64 (mData + MktOff.totalPosPnl) - pnlBurned) else s
  have h1Ok : (if pnlBurned > 0 then Program.subU64At mData MktOff.totalPosPnl pnlBurned else pure ()) s = .ok () s1 := by
    by_cases hp : pnlBurned > 0 <;> simp only [s1, hp, ↓reduceIte]; exact (prog_subU64At_ok_iff ..).mpr ⟨by omega, rfl⟩; rfl
  have h1M : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 192 ∨ 200 ≤ o.toNat) → s1.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hs => by
    by_cases hp : pnlBurned > 0 <;> simp only [s1, hp, ↓reduceIte]; exact wr64_disj hm (by decide) ho (by rw [show MktOff.totalPosPnl.toNat = 192 from rfl]; exact hs.symm)
  have h1D : ∀ o : UInt64, o.toNat + 8 ≤ 136 → s1.readU64 (dData + o) = s.readU64 (dData + o) := fun o ho => by by_cases hp : pnlBurned > 0 <;> simp only [s1, hp, ↓reduceIte]; exact wr64_other hm hd (spansDisjoint_symm hDM) (by decide) ho
  have h1F : ∀ o : UInt64, o.toNat + 8 ≤ 976 → s1.readU64 (fData + o) = s.readU64 (fData + o) := fun o ho => by by_cases hp : pnlBurned > 0 <;> simp only [s1, hp, ↓reduceIte]; exact wr64_other hm hf hMF (by decide) ho
  have h1L : s1.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) := by by_cases hp : pnlBurned > 0 <;> simp only [s1, hp, ↓reduceIte]; exact wr64_other hm hLpV hDisjML (by decide) (by decide)
  have h1TP : (s1.readU64 (mData + MktOff.totalPosPnl)).toNat + pnlBurned.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat := by
    by_cases hp : pnlBurned > 0 <;> simp only [s1, hp, ↓reduceIte]
    · rw [SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap (by omega)]; omega
    · have : pnlBurned.toNat = 0 := by have : ¬ (0 < pnlBurned.toNat) := fun h => hp (UInt64.lt_iff_toNat_lt.mpr (by change (0 : UInt64).toNat < _; exact h)); omega
      omega
  let freeCap := s1.readU64 (fData + PflOff.capital); let freeDeb := if rem1 < freeCap then rem1 else freeCap
  have hFDLe : freeDeb.toNat ≤ freeCap.toNat := by dsimp only [freeDeb]; split; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›); exact Nat.le_refl _
  let s2 := if freeDeb > 0 then s1.writeU64 (fData + PflOff.capital) (freeCap - freeDeb) else s1
  have h2Ok : (if freeDeb > 0 then storeU64 fData PflOff.capital (freeCap - freeDeb) else pure ()) s1 = .ok () s2 := by by_cases hp : freeDeb > 0 <;> simp only [s2, hp, ↓reduceIte] <;> rfl
  have h2FC : s2.readU64 (fData + PflOff.capital) = freeCap - freeDeb := by
    by_cases hp : freeDeb > 0 <;> simp only [s2, hp, ↓reduceIte]; exact SvmState.readU64_writeU64_same _ _ _
    have : freeDeb = 0 := UInt64.toNat_inj.mp (by have h0N : (0 : UInt64).toNat = 0 := rfl; have : ¬ (0 < freeDeb.toNat) := fun h => hp (UInt64.lt_iff_toNat_lt.mpr (by rw [h0N]; exact h)); omega); rw [this, UInt64.sub_zero]
  have h2TL : s2.readU64 (fData + PflOff.totalLockedMm) = s1.readU64 (fData + PflOff.totalLockedMm) := by by_cases hp : freeDeb > 0 <;> simp only [s2, hp, ↓reduceIte]; exact wr64_disj hf (by decide) (by decide) (by decide)
  have h2L : s2.readU64 (lp + LegOff.lockedMm) = s1.readU64 (lp + LegOff.lockedMm) := by by_cases hp : freeDeb > 0 <;> simp only [s2, hp, ↓reduceIte]; exact wr64_other hHdrV hLpV hDisjHL (by decide) (by decide)
  have h2D : ∀ o : UInt64, o.toNat + 8 ≤ 136 → s2.readU64 (dData + o) = s1.readU64 (dData + o) := fun o ho => by by_cases hp : freeDeb > 0 <;> simp only [s2, hp, ↓reduceIte]; exact wr64_other hf hd (spansDisjoint_symm hDF) (by decide) ho
  have h2M : ∀ o : UInt64, o.toNat + 8 ≤ 464 → s2.readU64 (mData + o) = s1.readU64 (mData + o) := fun o ho => by by_cases hp : freeDeb > 0 <;> simp only [s2, hp, ↓reduceIte]; exact wr64_other hf hm (spansDisjoint_symm hMF) (by decide) ho
  let rem2 := rem1 - freeDeb; let legLock := s2.readU64 (lp + LegOff.lockedMm); let lockDeb := if rem2 < legLock then rem2 else legLock
  have hLDLe : lockDeb.toNat ≤ legLock.toNat := by dsimp only [lockDeb]; split; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›); exact Nat.le_refl _
  have hCapDebLe : freeDeb.toNat + lockDeb.toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat := by
    have hF' : freeDeb.toNat ≤ (s.readU64 (fData + PflOff.capital)).toNat := by have := hFDLe; dsimp only [freeCap] at this; rwa [h1F PflOff.capital (by decide)] at this
    have hL' : lockDeb.toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat := by have := hLDLe; dsimp only [legLock] at this; rw [h2L, h1L] at this; exact Nat.le_trans this hLockLe
    omega
  by_cases hp : lockDeb > 0
  · let s2a := s2.writeU64 (lp + LegOff.lockedMm) (legLock - lockDeb)
    have h2aTL : s2a.readU64 (fData + PflOff.totalLockedMm) = s2.readU64 (fData + PflOff.totalLockedMm) := wr64_other hLpV hHdrV (spansDisjoint_symm hDisjHL) (by decide) (by decide)
    have h2Le : legLock.toNat ≤ (s2.readU64 (fData + PflOff.totalLockedMm)).toNat := by dsimp only [legLock]; rw [h2L, h1L, h2TL, h1F PflOff.totalLockedMm (by decide)]; exact hLockLe
    let s3 := s2a.writeU64 (fData + PflOff.totalLockedMm) (s2a.readU64 (fData + PflOff.totalLockedMm) - lockDeb)
    exact ⟨freeCap, freeDeb, legLock, lockDeb, s1, s2, s3, rfl, rfl, rfl, rfl, h1Ok, h2Ok,
      by simp only [hp, ↓reduceIte]; exact step_st64 ((prog_subU64At_ok_iff ..).mpr ⟨by rw [h2aTL]; omega, rfl⟩),
      (wr64_disj hf (by decide) (by decide) (by decide)).trans ((wr64_other hLpV hHdrV (spansDisjoint_symm hDisjHL) (by decide) (by decide)).trans h2FC),
      (wr64_other hHdrV hLpV hDisjHL (by decide) (by decide)).trans (SvmState.readU64_writeU64_same _ _ _),
      by rw [(wr64_other hHdrV hLpV hDisjHL (by decide) (by decide)).trans (SvmState.readU64_writeU64_same _ _ _), SvmState.readU64_writeU64_same, h2aTL, u64_sub_toNat_noWrap hLDLe, u64_sub_toNat_noWrap (by omega)]; exact Nat.sub_le_sub_right h2Le _,
      hCapDebLe,
      fun o ho => (wr64_other hf hd (spansDisjoint_symm hDF) (by decide) ho).trans ((wr64_other hLpV hd (spansDisjoint_symm hDisjDL) (by decide) ho).trans ((h2D o ho).trans (h1D o ho))),
      fun o ho hs => (wr64_other hf hm (spansDisjoint_symm hMF) (by decide) ho).trans ((wr64_other hLpV hm (spansDisjoint_symm hDisjML) (by decide) ho).trans ((h2M o ho).trans (h1M o ho hs))),
      by rw [wr64_other hf hm (spansDisjoint_symm hMF) (by decide) (by decide), wr64_other hLpV hm (spansDisjoint_symm hDisjML) (by decide) (by decide), h2M MktOff.totalPosPnl (by decide), h1TP]⟩
  · have hZ : lockDeb = 0 := UInt64.toNat_inj.mp (by have h0N : (0 : UInt64).toNat = 0 := rfl; have : ¬ (0 < lockDeb.toNat) := fun h => hp (UInt64.lt_iff_toNat_lt.mpr (by rw [h0N]; exact h)); omega)
    exact ⟨freeCap, freeDeb, legLock, lockDeb, s1, s2, s2, rfl, rfl, rfl, rfl, h1Ok, h2Ok,
      by simp only [hp, ↓reduceIte]; rfl, h2FC, by rw [hZ, UInt64.sub_zero],
      by rw [h2L, h1L, h2TL, h1F PflOff.totalLockedMm (by decide)]; exact hLockLe, hCapDebLe,
      fun o ho => (h2D o ho).trans (h1D o ho), fun o ho hs => (h2M o ho).trans (h1M o ho hs),
      by rw [h2M MktOff.totalPosPnl (by decide), h1TP]⟩

private theorem settleFirewallLoss_seq_cm (dData mData fData lp posPnl loss freeCap freeDeb legLock lockDeb sf : UInt64)
    {s s1 s2 s3 s4 s5 : SvmState}
    (hFC : freeCap = s1.readU64 (fData + PflOff.capital))
    (hFD : freeDeb = if loss - (if loss < posPnl then loss else posPnl) < freeCap then loss - (if loss < posPnl then loss else posPnl) else freeCap)
    (hLL : legLock = s2.readU64 (lp + LegOff.lockedMm))
    (hLD : lockDeb = if loss - (if loss < posPnl then loss else posPnl) - freeDeb < legLock then loss - (if loss < posPnl then loss else posPnl) - freeDeb else legLock)
    (h1 : (if (if loss < posPnl then loss else posPnl) > 0 then Program.subU64At mData MktOff.totalPosPnl (if loss < posPnl then loss else posPnl) else pure ()) s = .ok () s1)
    (h2 : (if freeDeb > 0 then storeU64 fData PflOff.capital (freeCap - freeDeb) else pure ()) s1 = .ok () s2)
    (h3 : (if lockDeb > 0 then do storeU64 lp LegOff.lockedMm (legLock - lockDeb); Program.subU64At fData PflOff.totalLockedMm lockDeb else pure ()) s2 = .ok () s3)
    (h4 : Program.writeOffShortfall dData mData (loss - (if loss < posPnl then loss else posPnl) - freeDeb - lockDeb) true s3 = .ok sf s4)
    (h5 : (if freeDeb + lockDeb > 0 then do Program.subU64At dData DexOff.totalCapital (freeDeb + lockDeb); Program.creditMarketFromLoser dData mData (freeDeb + lockDeb) else pure ()) s4 = .ok () s5) :
    Program.settleFirewallLoss dData mData fData lp posPnl loss true s = .ok (posPnl - (if loss < posPnl then loss else posPnl), sf) s5 := by
  by_cases hp3 : lockDeb > 0 <;> by_cases hp5 : freeDeb + lockDeb > 0 <;> simp only [hp3, hp5, ↓reduceIte] at h3 h5
  · rcases (bind_ok_iff ..).mp h3 with ⟨_, s3a, h3a, h3b⟩; rcases (bind_ok_iff ..).mp h5 with ⟨_, s5a, h5a, h5b⟩
    subst hLD hLL hFD hFC; unfold Program.settleFirewallLoss
    exact step_ite_unit h1 (step_ld64 (step_ite_unit h2 (step_ld64 (by simp only [hp3, ↓reduceIte]; exact step_ok h3a (step_ok h3b (step_ok h4 (by simp only [hp5, ↓reduceIte]; exact step_ok h5a (step_ok h5b rfl))))))))
  · rcases (bind_ok_iff ..).mp h3 with ⟨_, s3a, h3a, h3b⟩; rcases (pure_ok_iff ..).mp h5 with ⟨_, rfl⟩
    subst hLD hLL hFD hFC; unfold Program.settleFirewallLoss
    exact step_ite_unit h1 (step_ld64 (step_ite_unit h2 (step_ld64 (by simp only [hp3, ↓reduceIte]; exact step_ok h3a (step_ok h3b (step_ok h4 (by simp only [hp5, ↓reduceIte]; rfl)))))))
  · rcases (bind_ok_iff ..).mp h5 with ⟨_, s5a, h5a, h5b⟩; rcases (pure_ok_iff ..).mp h3 with ⟨_, rfl⟩
    subst hLD hLL hFD hFC; unfold Program.settleFirewallLoss
    exact step_ite_unit h1 (step_ld64 (step_ite_unit h2 (step_ld64 (by simp only [hp3, ↓reduceIte]; exact step_ok h4 (by simp only [hp5, ↓reduceIte]; exact step_ok h5a (step_ok h5b rfl))))))
  · rcases (pure_ok_iff ..).mp h3 with ⟨_, rfl⟩; rcases (pure_ok_iff ..).mp h5 with ⟨_, rfl⟩
    subst hLD hLL hFD hFC; unfold Program.settleFirewallLoss
    exact step_ite_unit h1 (step_ld64 (step_ite_unit h2 (step_ld64 (by simp only [hp3, ↓reduceIte]; exact step_ok h4 (by simp only [hp5, ↓reduceIte]; rfl)))))

private theorem settleFirewallLoss_winddown_cm (dData mData fData slotIdx posPnl loss : UInt64) {s : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hSlot : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hPnlLeT : posPnl.toNat ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat)
    (hLockLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hCapLeD : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat)
    (hBGe : (s.readU64 (mData + MktOff.buffer)).toNat ≤ (s.readU64 (dData + DexOff.totalBuffer)).toNat)
    (hIGe : (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s.readU64 (dData + DexOff.totalInsurance)).toNat)
    (hRGe : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat)
    (h5Ov : (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat + (s.readU64 (dData + DexOff.totalBuffer)).toNat < 2 ^ 64) :
    let lp := Program.legPtrAt fData slotIdx
    ∃ posPnl' sf s', Program.settleFirewallLoss dData mData fData lp posPnl loss true s = .ok (posPnl', sf) s' ∧
      (sf > 0 → s'.readU64 (fData + PflOff.capital) = 0 ∧ s'.readU64 (lp + LegOff.lockedMm) = 0) ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s'.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (dData + DexOff.totalInsurance)).toNat ∧
      (s'.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl'.toNat := by
  intro lp; have hLpV := legPtrAt_spanValid hf hSlot
  have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hSlot
  have hDisjDL : spansDisjoint dData DexOff.size lp PflOff.legStride := by have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl; unfold spansDisjoint at hDF ⊢; rcases hDF with h | h <;> omega
  obtain ⟨freeCap, freeDeb, legLock, lockDeb, s1, s2, s3, hFDEq, hLDEq, hFCEq, hLLEq, h1Ok, h2Ok, h3Ok, h3FC, h3LL, h3LockLe, hCapDebLe, h3D, h3M, h3TP⟩ :=
    settleFirewall_debits_cm dData mData fData slotIdx posPnl loss hd hm hf hSlot hDM hDF hMF hPnlLeT hLockLe hCapLeD
  let pnlBurned := if loss < posPnl then loss else posPnl; let posPnl1 := posPnl - pnlBurned; let rem1 := loss - pnlBurned; let sfVal := rem1 - freeDeb - lockDeb
  have hBurnLe : pnlBurned.toNat ≤ posPnl.toNat := by dsimp only [pnlBurned]; split; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›); exact Nat.le_refl _
  obtain ⟨s4, h4Ok⟩ := writeOffShortfall_succeeds_cm dData mData sfVal hd hm hDM
    (by rw [h3M _ (by decide) (by decide), h3D _ (by decide)]; exact hBGe)
    (by rw [h3M _ (by decide) (by decide), h3D _ (by decide)]; exact hIGe)
    (by rw [h3M _ (by decide) (by decide), h3D _ (by decide)]; exact hRGe)
    (by rw [h3D _ (by decide), h3D _ (by decide), h3D _ (by decide), h3D _ (by decide), h3D _ (by decide)]; exact h5Ov)
  obtain ⟨h4Out, _, _, _, _, _, _, h4DIR, h4DIRB, h4MIF, h4DIF, h4MR, _⟩ := kernel_writeOffShortfall_spec dData mData sfVal sfVal true s3 s4 hd hm hDM h4Ok
  have h4DisjF : ∀ x, WriteOffShortfallFootprint dData mData true x → ¬ inSpan fData PflOff.size x := fun x ⟨_, hw⟩ hx => by
    have mBad : ∀ o : UInt64, o.toNat + 8 ≤ 464 → inSpan (mData + o) 8 x → False := fun o ho h => not_inSpan_of_spansDisjoint hMF hx (hm.inSpan_sub ho h)
    have dBad : ∀ o : UInt64, o.toNat + 8 ≤ 136 → inSpan (dData + o) 8 x → False := fun o ho h => not_inSpan_of_spansDisjoint hDF hx (hd.inSpan_sub ho h)
    rcases hw with h | h | h | h | h | h | h | h | h
    · exact mBad _ (by decide) h
    · exact dBad _ (by decide) h
    · exact mBad _ (by decide) h
    · exact mBad _ (by decide) h
    · exact mBad _ (by decide) h
    · exact dBad _ (by decide) h
    · exact mBad _ (by decide) h
    · exact mBad _ (by decide) h
    · exact dBad _ (by decide) h
  have h4Out' : memEqOutside s4.mem s3.mem (MemStackOr (WriteOffShortfallFootprint dData mData true)) := memEqOutside_weaken h4Out (fun _ h => Or.inr h)
  have h4FC : s4.readU64 (fData + PflOff.capital) = s3.readU64 (fData + PflOff.capital) := hf.memEqOutside_readU64 (by decide) h4Out' fun x hx hw => h4DisjF x hw (hf.inSpan_sub (by decide) hx)
  have h4TL : s4.readU64 (fData + PflOff.totalLockedMm) = s3.readU64 (fData + PflOff.totalLockedMm) := hf.memEqOutside_readU64 (by decide) h4Out' fun x hx hw => h4DisjF x hw (hf.inSpan_sub (by decide) hx)
  have h4LL : s4.readU64 (lp + LegOff.lockedMm) = s3.readU64 (lp + LegOff.lockedMm) := hLpV.memEqOutside_readU64 (by decide) h4Out' fun x hx hw => h4DisjF x hw (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (by decide) hx))
  have h4DDisj : ∀ o : UInt64, o.toNat + 8 ≤ 136 → (o.toNat + 8 ≤ 104 ∨ (120 ≤ o.toNat ∧ o.toNat + 8 ≤ 128)) → s4.readU64 (dData + o) = s3.readU64 (dData + o) := fun o ho hs =>
    hd.memEqOutside_readU64 ho h4Out' fun x hx ⟨_, hw⟩ => by
      have h8 : (8 : UInt64).toNat = 8 := rfl; have hI : DexOff.totalInsurance.toNat = 104 := rfl; have hR : DexOff.totalResidual.toNat = 112 := rfl; have hB : DexOff.totalBuffer.toNat = 128 := rfl
      have mBad : ∀ o2 : UInt64, o2.toNat + 8 ≤ 464 → inSpan (mData + o2) 8 x → False := fun o2 ho2 h => not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub ho2 h) (hd.inSpan_sub ho hx)
      have dBad : ∀ o2 : UInt64, o2.toNat + 8 ≤ 136 → 104 ≤ o2.toNat ∧ (o2.toNat + 8 ≤ 120 ∨ 128 ≤ o2.toNat) → inSpan (dData + o2) 8 x → False := fun o2 ho2 hs2 h =>
        spanValid_field_disj hd ho ho2 (by
          unfold FieldSpan.disjoint; simp only [Bool.or_eq_true, decide_eq_true_eq, h8]
          rcases hs with h1 | ⟨h1, h2⟩
          · exact Or.inl (by omega)
          · rcases hs2.2 with h3 | h3
            · exact Or.inr (by omega)
            · exact Or.inl (by omega)) hx h
      rcases hw with h | h | h | h | h | h | h | h | h
      · exact mBad _ (by decide) h
      · exact dBad _ (by decide) ⟨by decide, Or.inr (by decide)⟩ h
      · exact mBad _ (by decide) h
      · exact mBad _ (by decide) h
      · exact mBad _ (by decide) h
      · exact dBad _ (by decide) ⟨by decide, Or.inl (by decide)⟩ h
      · exact mBad _ (by decide) h
      · exact mBad _ (by decide) h
      · exact dBad _ (by decide) ⟨by decide, Or.inl (by decide)⟩ h
  let capDeb := freeDeb + lockDeb; have hCDN : capDeb.toNat = freeDeb.toNat + lockDeb.toNat := u64_add_toNat_noWrap (Nat.lt_of_le_of_lt hCapDebLe (s.readU64 _).toNat_lt)
  have h4MRLe : (s4.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s4.readU64 (dData + DexOff.totalResidual)).toNat := by
    rw [h3M MktOff.realizedPool (by decide) (by decide), h3M MktOff.insFronted (by decide) (by decide)] at h4MR
    rw [h3D DexOff.totalResidual (by decide), h3D DexOff.totalInsurance (by decide)] at h4DIR
    rw [h3D DexOff.totalInsurance (by decide), h3M MktOff.insFronted (by decide) (by decide)] at h4DIF; omega
  have h4MILe : (s4.readU64 (mData + MktOff.insurance)).toNat ≤ (s4.readU64 (dData + DexOff.totalInsurance)).toNat := by
    rw [h3M MktOff.insurance (by decide) (by decide), h3M MktOff.insFronted (by decide) (by decide)] at h4MIF
    rw [h3D DexOff.totalInsurance (by decide), h3M MktOff.insFronted (by decide) (by decide)] at h4DIF; omega
  have h4DC : s4.readU64 (dData + DexOff.totalCapital) = s.readU64 (dData + DexOff.totalCapital) :=
    (h4DDisj DexOff.totalCapital (by decide) (by decide)).trans (h3D DexOff.totalCapital (by decide))
  have h4Sum5 : (s4.readU64 (dData + DexOff.totalCapital)).toNat + (s4.readU64 (dData + DexOff.totalInsurance)).toNat + (s4.readU64 (dData + DexOff.totalResidual)).toNat + (s4.readU64 (dData + DexOff.totalRewards)).toNat + (s4.readU64 (dData + DexOff.totalBuffer)).toNat < 2 ^ 64 := by
    rw [h4DC, h4DDisj DexOff.totalRewards (by decide) (by decide), h3D DexOff.totalRewards (by decide)]
    rw [← h3D DexOff.totalInsurance (by decide), ← h3D DexOff.totalResidual (by decide), ← h3D DexOff.totalBuffer (by decide)] at h5Ov
    omega
  have h4MTP : s4.readU64 (mData + MktOff.totalPosPnl) = s3.readU64 (mData + MktOff.totalPosPnl) :=
    hm.memEqOutside_readU64 (by decide) h4Out' fun x hx ⟨_, hw⟩ => by
      have mBad : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 192 ∨ 200 ≤ o.toNat) → inSpan (mData + o) 8 x → False := fun o ho hs h =>
        spanValid_field_disj hm (by decide) ho (by unfold FieldSpan.disjoint; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, show MktOff.totalPosPnl.toNat = 192 from rfl, show (8 : UInt64).toNat = 8 from rfl]; exact hs.symm) hx h
      have dBad : ∀ o : UInt64, o.toNat + 8 ≤ 136 → inSpan (dData + o) 8 x → False := fun o ho h => not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) hx) (hd.inSpan_sub ho h)
      rcases hw with h | h | h | h | h | h | h | h | h
      · exact mBad _ (by decide) (Or.inr (by decide)) h
      · exact dBad _ (by decide) h
      · exact mBad _ (by decide) (Or.inr (by decide)) h
      · exact mBad _ (by decide) (Or.inr (by decide)) h
      · exact mBad _ (by decide) (Or.inl (by decide)) h
      · exact dBad _ (by decide) h
      · exact mBad _ (by decide) (Or.inr (by decide)) h
      · exact mBad _ (by decide) (Or.inl (by decide)) h
      · exact dBad _ (by decide) h
  obtain ⟨s5, h5Ok, h5FC, h5LL, h5TL, h5MR, h5MI, h5MTP⟩ := settleFirewall_credit_cm dData mData fData lp capDeb hd hm hf hLpV hDM hDF hMF hDisjDL
    (fun x hx => legPtrAt_inSpan_pfl hf hSlot hx) (by rw [h4DC, hCDN]; exact hCapDebLe) h4Sum5 h4MRLe h4MILe
  have hS5Ok : Program.settleFirewallLoss dData mData fData lp posPnl loss true s = .ok (posPnl1, sfVal) s5 :=
    settleFirewallLoss_seq_cm dData mData fData lp posPnl loss freeCap freeDeb legLock lockDeb sfVal
      hFCEq hFDEq hLLEq hLDEq h1Ok h2Ok h3Ok h4Ok h5Ok
  refine ⟨posPnl1, sfVal, s5, hS5Ok, fun hSfPos => ?_, h5MR, h5MI, by rw [h5LL, h4LL, h5TL, h4TL]; exact h3LockLe, ?_⟩
  · rw [h5FC, h4FC, h3FC, h5LL, h4LL, h3LL]
    have hPosN := UInt64.lt_iff_toNat_lt.mp hSfPos; dsimp only [sfVal] at hPosN
    have hLockEq : lockDeb = legLock := by
      by_cases h : rem1 - freeDeb < legLock
      · have hE : lockDeb = rem1 - freeDeb := by rw [hLDEq]; exact ite_eq_left h
        rw [hE, UInt64.sub_self] at hPosN; exact absurd hPosN (by decide)
      · rw [hLDEq]; exact ite_eq_right h
    have hRem2Pos : 0 < (rem1 - freeDeb).toNat := by
      rw [hLockEq] at hPosN; by_cases hle : legLock.toNat ≤ (rem1 - freeDeb).toNat
      · rw [u64_sub_toNat_noWrap hle] at hPosN; omega
      · have hLt : rem1 - freeDeb < legLock := UInt64.lt_iff_toNat_lt.mpr (by omega)
        have hE : lockDeb = rem1 - freeDeb := by rw [hLDEq]; exact ite_eq_left hLt
        rw [show sfVal = rem1 - freeDeb - lockDeb from rfl, hE, UInt64.sub_self] at hSfPos; exact absurd hSfPos (by decide)
    have hFreeEq : freeDeb = freeCap := by
      by_cases h : rem1 < freeCap
      · have hE : freeDeb = rem1 := by rw [hFDEq]; exact ite_eq_left h
        rw [hE, UInt64.sub_self] at hRem2Pos; exact absurd hRem2Pos (by decide)
      · rw [hFDEq]; exact ite_eq_right h
    rw [hFreeEq, hLockEq, UInt64.sub_self, UInt64.sub_self]; exact ⟨rfl, rfl⟩
  · dsimp only [posPnl1, pnlBurned] at hBurnLe ⊢; rw [h5MTP, h4MTP, ← h3TP, u64_sub_toNat_noWrap hBurnLe]; omega

private theorem syncLegMargins_rebalance_cm (fData slotIdx newMm : UInt64) {s10 : SvmState}
    (hf : PflPtrValid fData) (hSlot : slotIdx.toNat < 8)
    (hLockLe : (s10.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat ≤ (s10.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hCapLockOv : (s10.readU64 (fData + PflOff.capital)).toNat + (s10.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    let lp := Program.legPtrAt fData slotIdx; let oldLock := s10.readU64 (lp + LegOff.lockedMm)
    ∃ s', (if oldLock > newMm then do { let rel := oldLock - newMm; storeU64 lp LegOff.lockedMm newMm; Program.subU64At fData PflOff.totalLockedMm rel; Program.addU64At fData PflOff.capital rel }
      else if newMm > oldLock then do { let need := newMm - oldLock; let freeCap ← loadU64 fData PflOff.capital; let topUp := if need < freeCap then need else freeCap;
        if topUp > 0 then do { storeU64 fData PflOff.capital (freeCap - topUp); Program.addU64At fData PflOff.totalLockedMm topUp; storeU64 lp LegOff.lockedMm (oldLock + topUp) } else pure () }
      else pure ()) s10 = .ok () s' ∧ memEqOutside s'.mem s10.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (fData + PflOff.capital) 8 x) ∧
      (s'.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (s'.readU64 (fData + PflOff.capital) = 0 → s10.readU64 (fData + PflOff.capital) = 0 → s'.readU64 (lp + LegOff.lockedMm) ≤ oldLock) ∧
      (s10.readU64 (fData + PflOff.capital) = 0 → oldLock = 0 → s'.readU64 (fData + PflOff.capital) = 0 ∧ s'.readU64 (lp + LegOff.lockedMm) = 0) := by
  intro lp oldLock; have hLpV := legPtrAt_spanValid hf hSlot
  have hHdrV : SpanValid fData PflOff.headerSize := ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHL := legPtrAt_disj_hdr hf hSlot
  have hLk' : oldLock.toNat ≤ (s10.readU64 (fData + PflOff.totalLockedMm)).toNat := hLockLe
  by_cases hGt : oldLock > newMm
  · have hGtN := UInt64.lt_iff_toNat_lt.mp hGt; let rel := oldLock - newMm; have hRelN := u64_sub_toNat_noWrap (Nat.le_of_lt hGtN)
    let u1 := s10.writeU64 (lp + LegOff.lockedMm) newMm; let u2 := u1.writeU64 (fData + PflOff.totalLockedMm) (u1.readU64 (fData + PflOff.totalLockedMm) - rel); let u3 := u2.writeU64 (fData + PflOff.capital) (u2.readU64 (fData + PflOff.capital) + rel)
    have hu1TL : u1.readU64 (fData + PflOff.totalLockedMm) = s10.readU64 (fData + PflOff.totalLockedMm) := wr64_other hLpV hHdrV (spansDisjoint_symm hDisjHL) (by decide) (by decide)
    have hu2C : u2.readU64 (fData + PflOff.capital) = s10.readU64 (fData + PflOff.capital) :=
      (wr64_disj hHdrV (by decide) (by decide) (by decide) (s := u1)).trans (wr64_other hLpV hHdrV (spansDisjoint_symm hDisjHL) (by decide) (by decide))
    have hu3L : u3.readU64 (lp + LegOff.lockedMm) = newMm := (wr64_other hHdrV hLpV hDisjHL (by decide) (by decide)).trans ((wr64_other hHdrV hLpV hDisjHL (by decide) (by decide)).trans (SvmState.readU64_writeU64_same _ _ _))
    have hu3T : u3.readU64 (fData + PflOff.totalLockedMm) = s10.readU64 (fData + PflOff.totalLockedMm) - rel := (wr64_disj hHdrV (by decide) (by decide) (by decide)).trans ((SvmState.readU64_writeU64_same _ _ _).trans (by rw [hu1TL]))
    have hRelLe : rel.toNat ≤ (s10.readU64 (fData + PflOff.totalLockedMm)).toNat := by dsimp only [rel]; omega
    have hCapRel : (s10.readU64 (fData + PflOff.capital)).toNat + rel.toNat < 2 ^ 64 := by dsimp only [rel]; omega
    refine ⟨u3, by simp only [hGt, ↓reduceIte]; exact step_st64 (step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [hu1TL]; exact hRelLe, rfl⟩) ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hu2C]; exact hCapRel, rfl⟩)),
      fun x hx => (mem_writeU64_outside_span _ _ x _ (hHdrV.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr h)))).trans ((mem_writeU64_outside_span _ _ x _ (hHdrV.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inl h)))).trans (mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inl h)))),
      by rw [hu3L, hu3T, u64_sub_toNat_noWrap hRelLe]; dsimp only [rel] at *; omega, fun _ _ => by rw [hu3L]; exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hGtN), fun _ h0 => by exfalso; rw [h0] at hGtN; cases hGtN⟩
  · by_cases hLt : newMm > oldLock
    · let need := newMm - oldLock; let freeCap := s10.readU64 (fData + PflOff.capital); let topUp := if need < freeCap then need else freeCap
      have hTuLe : topUp.toNat ≤ freeCap.toNat := by dsimp only [topUp]; split; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›); exact Nat.le_refl _
      have hNdLe : topUp.toNat ≤ (newMm.toNat - oldLock.toNat) := by rw [← u64_sub_toNat_noWrap (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hLt))]; dsimp only [topUp]; split; exact Nat.le_refl _; exact Nat.le_of_not_lt fun h => ‹¬ need < freeCap› (UInt64.lt_iff_toNat_lt.mpr h)
      by_cases hPos : topUp > 0
      · let u1 := s10.writeU64 (fData + PflOff.capital) (freeCap - topUp); let u2 := u1.writeU64 (fData + PflOff.totalLockedMm) (u1.readU64 (fData + PflOff.totalLockedMm) + topUp); let u3 := u2.writeU64 (lp + LegOff.lockedMm) (oldLock + topUp)
        have hu1TL : u1.readU64 (fData + PflOff.totalLockedMm) = s10.readU64 (fData + PflOff.totalLockedMm) := wr64_disj hHdrV (by decide) (by decide) (by decide)
        have hu3T' : u3.readU64 (fData + PflOff.totalLockedMm) = s10.readU64 (fData + PflOff.totalLockedMm) + topUp :=
          (wr64_other hLpV hHdrV (spansDisjoint_symm hDisjHL) (by decide) (by decide)).trans ((SvmState.readU64_writeU64_same _ _ _).trans (by rw [hu1TL]))
        have hu3L := SvmState.readU64_writeU64_same u2 (lp + LegOff.lockedMm) (oldLock + topUp)
        dsimp only [freeCap] at hTuLe
        have hAddOk : (s10.readU64 (fData + PflOff.totalLockedMm)).toNat + topUp.toNat < 2 ^ 64 := by omega
        have hOldOk : oldLock.toNat + topUp.toNat < 2 ^ 64 := by have := UInt64.lt_iff_toNat_lt.mp hLt; omega
        have h0N : (0 : UInt64).toNat = 0 := rfl
        refine ⟨u3, (by simp only [hGt, hLt, ↓reduceIte]; refine step_ld64 ?_; dsimp only [need, freeCap, topUp] at hPos ⊢; simp only [hPos, ↓reduceIte]; exact step_st64 (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hu1TL]; exact hAddOk, rfl⟩) rfl)),
          fun x hx => (mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inl h))).trans ((mem_writeU64_outside_span _ _ x _ (hHdrV.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inl h)))).trans (mem_writeU64_outside_span _ _ x _ (hHdrV.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr h))))),
          by rw [hu3L, hu3T', u64_add_toNat_noWrap hOldOk, u64_add_toNat_noWrap hAddOk]; omega,
          fun _ hZ => by exfalso; rw [hZ, h0N] at hTuLe; have : 0 < topUp.toNat := UInt64.lt_iff_toNat_lt.mp hPos; omega,
          fun hZ _ => by exfalso; rw [hZ, h0N] at hTuLe; have : 0 < topUp.toNat := UInt64.lt_iff_toNat_lt.mp hPos; omega⟩
      · exact ⟨s10, by simp only [hGt, hLt, ↓reduceIte]; exact step_ld64 (by dsimp only [need, freeCap, topUp] at hPos ⊢; simp only [hPos, ↓reduceIte]; rfl), memEqOutside_refl _ _, hLockLe, fun _ _ => UInt64.le_refl _, fun h1 h2 => ⟨h1, h2⟩⟩
    · exact ⟨s10, by simp only [hGt, hLt, ↓reduceIte]; rfl, memEqOutside_refl _ _, hLockLe, fun _ _ => UInt64.le_refl _, fun h1 h2 => ⟨h1, h2⟩⟩

private theorem syncLegMargins_succeeds_cm {mData fData slotIdx curSlot rawMax : UInt64} {s : SvmState}
    (hSp : StackRoom s 40) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSlot : slotIdx.toNat < 8)
    (hRawLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ≤ rawMax.toNat)
    (hAdlLe : (s.readU64 (mData + if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hNotOv : (rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hMmOv : (((rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * (s.readU64 (mData + MktOff.mmBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hImOv : (((rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * (s.readU64 (mData + MktOff.imBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hBaseMmOv : (if s.readU64 (fData + PflOff.totalMm) ≥ s.readU64 (Program.legPtrAt fData slotIdx + LegOff.cachedMm)
                  then (s.readU64 (fData + PflOff.totalMm) - s.readU64 (Program.legPtrAt fData slotIdx + LegOff.cachedMm)).toNat else 0) +
                  specMarginUpper rawMax (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (mData + MktOff.mmBps)) (s.readU64 (mData + MktOff.minMm)) < 2 ^ 64)
    (hBaseImOv : (if s.readU64 (fData + PflOff.totalIm) ≥ s.readU64 (Program.legPtrAt fData slotIdx + LegOff.cachedIm)
                  then (s.readU64 (fData + PflOff.totalIm) - s.readU64 (Program.legPtrAt fData slotIdx + LegOff.cachedIm)).toNat else 0) +
                  specMarginUpper rawMax (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (mData + MktOff.imBps)) (s.readU64 (mData + MktOff.minMm)) < 2 ^ 64)
    (hLockLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hCapLockOv : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    let lp := Program.legPtrAt fData slotIdx
    let baseMm0 := if s.readU64 (fData + PflOff.totalMm) ≥ s.readU64 (lp + LegOff.cachedMm) then (s.readU64 (fData + PflOff.totalMm) - s.readU64 (lp + LegOff.cachedMm)).toNat else 0
    let baseIm0 := if s.readU64 (fData + PflOff.totalIm) ≥ s.readU64 (lp + LegOff.cachedIm) then (s.readU64 (fData + PflOff.totalIm) - s.readU64 (lp + LegOff.cachedIm)).toNat else 0
    ∃ s', Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s' ∧
      memEqOutside s'.mem s.mem (MemStackOr (SyncLegFootprint fData slotIdx)) ∧ StackStep s s' 40 ∧
      (if s'.readU64 (fData + PflOff.totalMm) ≥ s'.readU64 (lp + LegOff.cachedMm) then (s'.readU64 (fData + PflOff.totalMm) - s'.readU64 (lp + LegOff.cachedMm)).toNat else 0) = baseMm0 ∧
      (if s'.readU64 (fData + PflOff.totalIm) ≥ s'.readU64 (lp + LegOff.cachedIm) then (s'.readU64 (fData + PflOff.totalIm) - s'.readU64 (lp + LegOff.cachedIm)).toNat else 0) = baseIm0 ∧
      (s'.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      s'.readU8 (lp + LegOff.bankruptMark) = 0 ∧ s'.readU8 (lp + LegOff.postOracle) = (if s.readU64 (mData + MktOff.lastOracleSlot) == curSlot then 1 else 0) ∧
      s'.readU64 (lp + LegOff.lastRefreshSlot) = curSlot ∧ s'.readU64 (lp + LegOff.posPnl) = s.readU64 (lp + LegOff.posPnl) ∧
      readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      (s'.readU64 (fData + PflOff.capital) = 0 → s.readU64 (fData + PflOff.capital) = 0 → s'.readU64 (lp + LegOff.lockedMm) ≤ s.readU64 (lp + LegOff.lockedMm)) ∧
      (s.readU64 (fData + PflOff.capital) = 0 → s.readU64 (lp + LegOff.lockedMm) = 0 → s'.readU64 (fData + PflOff.capital) = 0 ∧ s'.readU64 (lp + LegOff.lockedMm) = 0) ∧
      ((s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0)) = true →
        (s'.readU64 (lp + LegOff.cachedMm)).toNat = max (Liveness.specMarginWithFloor (UInt64.ofNat ((s.readU64 (lp + LegOff.rawBasis)).toNat *
          (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat / ADL_ONE.toNat))
          (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (mData + MktOff.mmBps)) (s.readU64 (mData + MktOff.minMm))) (s.readU64 (mData + MktOff.minMm)).toNat) := by
  intro lp baseMm0 baseIm0; have hLpV := legPtrAt_spanValid hf hSlot
  have hHdrV : SpanValid fData PflOff.headerSize := ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHL := legPtrAt_disj_hdr hf hSlot; let markP := s.readU64 (mData + MktOff.markPrice); let minMm := s.readU64 (mData + MktOff.minMm)
  let mmBps := s.readU64 (mData + MktOff.mmBps); let imBps := s.readU64 (mData + MktOff.imBps)
  have hEff : ∃ eff s1, Program.legEffectiveQty mData lp s = .ok eff s1 ∧ eff.toNat ≤ (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
      ((s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0)) = true →
        eff.toNat = (s.readU64 (lp + LegOff.rawBasis)).toNat * (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat / ADL_ONE.toNat) ∧
      AccMemUnchanged s s1 ∧ StackStep s s1 8 := by
    unfold Program.legEffectiveQty; by_cases hF : (s.readU8 (lp + LegOff.side) == SIDE_FLAT || s.readU64 (lp + LegOff.rawBasis) == 0) = true
    · refine ⟨0, s, step_ld8 (step_ld64 (by simp only [hF, ↓reduceIte]; rfl)), Nat.zero_le _, fun hA => ?_, AccMemUnchanged.refl s, StackStep.refl s 8⟩
      exfalso; rcases Bool.or_eq_true_iff.mp hF with hS | hR; exact absurd (beq_iff_eq.mp hS) (bne_iff_ne.mp (Bool.and_eq_true_iff.mp hA).1)
      have := of_decide_eq_true (Bool.and_eq_true_iff.mp hA).2; rw [beq_iff_eq.mp hR] at this; revert this; decide
    · have hLe : (s.readU64 (lp + LegOff.rawBasis)).toNat * (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat / ADL_ONE.toNat ≤ (s.readU64 (lp + LegOff.rawBasis)).toNat :=
        MathSpecs.floorMulDiv_le_left _ _ _ hAdlLe
      obtain ⟨eff, s1, hM, hN, _, hSt, hFr, _⟩ := MathSpecs.mulDiv64_succeeds_full (s.readU64 (lp + LegOff.rawBasis)) _ ADL_ONE s (by decide)
        (by rw [MathSpecs.floorMulDiv_eq_mulDivNat]; exact Nat.lt_of_le_of_lt hLe (s.readU64 _).toNat_lt) (hSp.mono (by omega))
      rw [MathSpecs.floorMulDiv_eq_mulDivNat] at hN
      exact ⟨eff, s1, step_ld8 (step_ld64 (by simp only [Bool.eq_false_iff.mpr hF, Bool.false_eq_true, ↓reduceIte]; exact step_ld64 hM)), by rw [hN]; exact hLe, fun _ => hN, fun x hx => hFr x (by omega), hSt⟩
  obtain ⟨eff, s1, hEffOk, hEffLe, hEffAct, hAcc1, hSt1⟩ := hEff
  have hNotM : (eff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ (rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat :=
    Nat.div_le_div_right (by have := Nat.mul_le_mul_right markP.toNat (Nat.le_trans hEffLe hRawLe); omega)
  have hMmM : (((eff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ≤
      (((rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat := Nat.div_le_div_right (by have := Nat.mul_le_mul_right mmBps.toNat hNotM; omega)
  have hImM : (((eff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * imBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ≤
      (((rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * imBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat := Nat.div_le_div_right (by have := Nat.mul_le_mul_right imBps.toNat hNotM; omega)
  obtain ⟨newMm0, s2, hMmOk, hMmNat, hAcc2, hSt2⟩ := computeMarginWithFloor_succeeds_cm eff markP mmBps minMm s1 (hSt1.room_after (need := 16) (hSp.mono (by omega))) (Nat.lt_of_le_of_lt hNotM hNotOv) (Nat.lt_of_le_of_lt hMmM hMmOv)
  obtain ⟨newIm0, s3, hImOk, hImNat, hAcc3, hSt3⟩ := computeMarginWithFloor_succeeds_cm eff markP imBps minMm s2 (hSt2.room_after (need := 16) (hSt1.room_after (need := 32) hSp)) (Nat.lt_of_le_of_lt hNotM hNotOv) (Nat.lt_of_le_of_lt hImM hImOv)
  have hS1H : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x := fun x hx => hAcc1 x (Nat.not_lt_of_ge hx)
  have hS2H : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s1.mem x := fun x hx => hAcc2 x (by have := hSt1.2; have := hSp.2; omega)
  have hS3H : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s3.mem x = s2.mem x := fun x hx => hAcc3 x (by have := hSt2.2; have := hSt1.2; have := hSp.2; omega)
  have hAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s3.mem x = s.mem x := fun x hx => (hS3H x hx).trans ((hS2H x hx).trans (hS1H x hx))
  let isActivePos := s.readU8 (lp + LegOff.side) != SIDE_FLAT && s.readU64 (lp + LegOff.rawBasis) > 0
  let newMm := if isActivePos && newMm0 < minMm then minMm else newMm0; let newIm := if isActivePos && newIm0 < minMm then minMm else newIm0
  have hMmBnd : newMm.toNat ≤ specMarginUpper rawMax markP mmBps minMm := by
    have h0 : newMm0.toNat ≤ specMarginUpper rawMax markP mmBps minMm := by rw [hMmNat]; unfold specMarginWithFloor specMarginUpper; split; exact Nat.zero_le _; exact Nat.max_le.mpr ⟨Nat.le_trans hMmM (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    dsimp only [newMm]; split; exact Nat.le_max_right _ _; exact h0
  have hImBnd : newIm.toNat ≤ specMarginUpper rawMax markP imBps minMm := by
    have h0 : newIm0.toNat ≤ specMarginUpper rawMax markP imBps minMm := by rw [hImNat]; unfold specMarginWithFloor specMarginUpper; split; exact Nat.zero_le _; exact Nat.max_le.mpr ⟨Nat.le_trans hImM (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    dsimp only [newIm]; split; exact Nat.le_max_right _ _; exact h0
  let baseMm := if s.readU64 (fData + PflOff.totalMm) ≥ s.readU64 (lp + LegOff.cachedMm) then s.readU64 (fData + PflOff.totalMm) - s.readU64 (lp + LegOff.cachedMm) else 0
  let baseIm := if s.readU64 (fData + PflOff.totalIm) ≥ s.readU64 (lp + LegOff.cachedIm) then s.readU64 (fData + PflOff.totalIm) - s.readU64 (lp + LegOff.cachedIm) else 0
  have hBMmEq : baseMm.toNat = baseMm0 := by dsimp only [baseMm, baseMm0]; split <;> rfl
  have hBImEq : baseIm.toNat = baseIm0 := by dsimp only [baseIm, baseIm0]; split <;> rfl
  have hBMM : baseMm.toNat + newMm.toNat < 2 ^ 64 := by rw [hBMmEq]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hMmBnd _) hBaseMmOv
  have hBIM : baseIm.toNat + newIm.toNat < 2 ^ 64 := by rw [hBImEq]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hImBnd _) hBaseImOv
  let newTotMm := baseMm + newMm; let newTotIm := baseIm + newIm
  let s4 := s3.writeU64 (fData + PflOff.totalMm) newTotMm; let s5 := s4.writeU64 (fData + PflOff.totalIm) newTotIm
  let s6 := s5.writeU64 (lp + LegOff.cachedMm) newMm; let s7 := s6.writeU64 (lp + LegOff.cachedIm) newIm
  let s8 := s7.writeU64 (lp + LegOff.lastRefreshSlot) curSlot; let s9 := s8.writeU8 (lp + LegOff.bankruptMark) 0
  let postOrac : UInt8 := if s.readU64 (mData + MktOff.lastOracleSlot) == curSlot then 1 else 0; let s10 := s9.writeU8 (lp + LegOff.postOracle) postOrac
  have hOut10 : ∀ x, ¬ inSpan (fData + PflOff.totalMm) 8 x → ¬ inSpan (fData + PflOff.totalIm) 8 x → ¬ inSpan lp PflOff.legStride x → s10.mem x = s3.mem x := fun x h1 h2 h3 => by
    have hL := fun o w ho hin => h3 (hLpV.inSpan_sub (off := o) (w := w) ho hin)
    rw [mem_writeU8_outside _ _ x _ (hL LegOff.postOracle 1 (by decide)), mem_writeU8_outside _ _ x _ (hL LegOff.bankruptMark 1 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (hL LegOff.lastRefreshSlot 8 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (hL LegOff.cachedIm 8 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (hL LegOff.cachedMm 8 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hf.off_noWrap (by decide) (by decide)).2.1 h2, mem_writeU64_outside_span _ _ x _ (hf.off_noWrap (by decide) (by decide)).2.1 h1]
  have h10Hdr : ∀ o : UInt64, o.toNat + 8 ≤ 144 → (o.toNat + 8 ≤ 96 ∨ 112 ≤ o.toNat) → s10.readU64 (fData + o) = s.readU64 (fData + o) := fun o ho hs =>
    (readU64_eq_of_memEqRange (hHdrV.off_noWrap ho (by decide)).2.1 fun x hx => hOut10 x
      (spanValid_field_disj hHdrV ho (by decide) (by unfold FieldSpan.disjoint; simp only [Bool.or_eq_true, decide_eq_true_eq, show PflOff.totalMm.toNat = 96 from rfl, show (8 : UInt64).toNat = 8 from rfl]; rcases hs with h | h; exact Or.inl h; exact Or.inr (by omega)) hx)
      (spanValid_field_disj hHdrV ho (by decide) (by unfold FieldSpan.disjoint; simp only [Bool.or_eq_true, decide_eq_true_eq, show PflOff.totalIm.toNat = 104 from rfl, show (8 : UInt64).toNat = 8 from rfl]; rcases hs with h | h; exact Or.inl (by omega); exact Or.inr h) hx)
      (fun h => not_inSpan_of_spansDisjoint hDisjHL h (hHdrV.inSpan_sub ho hx))).trans (eqHi_u64 hAcc hf (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega))
  have h10M : s9.readU64 (mData + MktOff.lastOracleSlot) = s.readU64 (mData + MktOff.lastOracleSlot) := by
    refine (readU64_eq_of_memEqRange (hm.off_noWrap (by decide) (by decide)).2.1 fun x hx => ?_).trans (eqHi_u64 hAcc hm (by decide))
    have hL : ∀ (o w : UInt64), o.toNat + w.toNat ≤ 104 → inSpan (lp + o) w x → False := fun o w ho hin =>
      not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (off := o) (w := w) ho hin)) (hm.inSpan_sub (off := MktOff.lastOracleSlot) (w := 8) (by decide) hx)
    rw [mem_writeU8_outside _ _ x _ (hL LegOff.bankruptMark 1 (by decide)), mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (hL LegOff.lastRefreshSlot 8 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (hL LegOff.cachedIm 8 (by decide)), mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (hL LegOff.cachedMm 8 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hf.off_noWrap (by decide) (by decide)).2.1 (fun h => not_inSpan_of_spansDisjoint hDisjMF (hf.inSpan_sub (off := PflOff.totalIm) (w := 8) (by decide) h) (hm.inSpan_sub (off := MktOff.lastOracleSlot) (w := 8) (by decide) hx)),
        mem_writeU64_outside_span _ _ x _ (hf.off_noWrap (by decide) (by decide)).2.1 (fun h => not_inSpan_of_spansDisjoint hDisjMF (hf.inSpan_sub (off := PflOff.totalMm) (w := 8) (by decide) h) (hm.inSpan_sub (off := MktOff.lastOracleSlot) (w := 8) (by decide) hx))]
  have h10F : ∀ o : UInt64, o = PflOff.totalMm ∨ o = PflOff.totalIm → s10.readU64 (fData + o) = if o == PflOff.totalMm then newTotMm else newTotIm := fun o ho => by
    have hnL : ∀ x, inSpan (fData + o) 8 x → ¬ inSpan lp PflOff.legStride x := fun x hx h => not_inSpan_of_spansDisjoint hDisjHL h (hHdrV.inSpan_sub (by rcases ho with rfl | rfl <;> decide) hx)
    have hNW : (fData + o).toNat + 8 ≤ 2 ^ 64 := (hf.off_noWrap (by rcases ho with rfl | rfl <;> decide) (by decide)).2.1
    rcases ho with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]
      refine (readU64_eq_of_memEqRange hNW fun x hx => ?_).trans (SvmState.readU64_writeU64_same s3 _ _)
      rw [mem_writeU8_outside _ _ x _ (fun h => hnL x hx (hLpV.inSpan_sub (off := LegOff.postOracle) (w := 1) (by decide) h)),
          mem_writeU8_outside _ _ x _ (fun h => hnL x hx (hLpV.inSpan_sub (off := LegOff.bankruptMark) (w := 1) (by decide) h)),
          mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hnL x hx (hLpV.inSpan_sub (off := LegOff.lastRefreshSlot) (w := 8) (by decide) h)),
          mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hnL x hx (hLpV.inSpan_sub (off := LegOff.cachedIm) (w := 8) (by decide) h)),
          mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hnL x hx (hLpV.inSpan_sub (off := LegOff.cachedMm) (w := 8) (by decide) h)),
          mem_writeU64_outside_span _ _ x _ (hf.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)]
    · simp only [show (PflOff.totalIm == PflOff.totalMm) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine (readU64_eq_of_memEqRange hNW fun x hx => ?_).trans (SvmState.readU64_writeU64_same s4 _ _)
      rw [mem_writeU8_outside _ _ x _ (fun h => hnL x hx (hLpV.inSpan_sub (off := LegOff.postOracle) (w := 1) (by decide) h)),
          mem_writeU8_outside _ _ x _ (fun h => hnL x hx (hLpV.inSpan_sub (off := LegOff.bankruptMark) (w := 1) (by decide) h)),
          mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hnL x hx (hLpV.inSpan_sub (off := LegOff.lastRefreshSlot) (w := 8) (by decide) h)),
          mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hnL x hx (hLpV.inSpan_sub (off := LegOff.cachedIm) (w := 8) (by decide) h)),
          mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hnL x hx (hLpV.inSpan_sub (off := LegOff.cachedMm) (w := 8) (by decide) h))]
  have h10CM : s10.readU64 (lp + LegOff.cachedMm) = newMm := by
    refine (readU64_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1 fun x hx => ?_).trans (SvmState.readU64_writeU64_same s5 _ _)
    rw [mem_writeU8_outside _ _ x _ (fun h => spanValid_field_disj hLpV (w2 := 1) (by decide) (by decide) (by decide) hx h), mem_writeU8_outside _ _ x _ (fun h => spanValid_field_disj hLpV (w2 := 1) (by decide) (by decide) (by decide) hx h),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx), mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]
  have h10CI : s10.readU64 (lp + LegOff.cachedIm) = newIm := by
    refine (readU64_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1 fun x hx => ?_).trans (SvmState.readU64_writeU64_same s6 _ _)
    rw [mem_writeU8_outside _ _ x _ (fun h => spanValid_field_disj hLpV (w2 := 1) (by decide) (by decide) (by decide) hx h), mem_writeU8_outside _ _ x _ (fun h => spanValid_field_disj hLpV (w2 := 1) (by decide) (by decide) (by decide) hx h),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]
  have h10RS : s10.readU64 (lp + LegOff.lastRefreshSlot) = curSlot := by
    refine (readU64_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1 fun x hx => ?_).trans (SvmState.readU64_writeU64_same s7 _ _)
    rw [mem_writeU8_outside _ _ x _ (fun h => spanValid_field_disj hLpV (w2 := 1) (by decide) (by decide) (by decide) hx h), mem_writeU8_outside _ _ x _ (fun h => spanValid_field_disj hLpV (w2 := 1) (by decide) (by decide) (by decide) hx h)]
  have h10Bk : s10.readU8 (lp + LegOff.bankruptMark) = 0 := by
    refine (mem_writeU8_ne _ _ _ _ fun e => by have hE := congrArg UInt64.toNat e; have : LegOff.postOracle.toNat = 3 := rfl; have : LegOff.bankruptMark.toNat = 2 := rfl; rw [(hLpV.off_noWrap (off := LegOff.postOracle) (w := 1) (by decide) (by decide)).1, (hLpV.off_noWrap (off := LegOff.bankruptMark) (w := 1) (by decide) (by decide)).1] at hE; omega).trans ?_
    change (s8.writeU8 (lp + LegOff.bankruptMark) 0).mem _ = 0; simp [SvmState.writeU8]
  have h10PO : s10.readU8 (lp + LegOff.postOracle) = (if s.readU64 (mData + MktOff.lastOracleSlot) == curSlot then 1 else 0) := by
    change (s9.writeU8 (lp + LegOff.postOracle) postOrac).mem _ = _; simp only [SvmState.writeU8, beq_self_eq_true, ↓reduceIte]; rfl
  have h10OutL : ∀ (o w : UInt64), o.toNat + w.toNat ≤ 72 → 4 ≤ o.toNat → ∀ x, inSpan (lp + o) w x → s10.mem x = s.mem x := fun o w ho1 ho2 x hx => by
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl; have h80 : (80 : UInt64).toNat = 80 := rfl; have h88 : (88 : UInt64).toNat = 88 := rfl
    have hw1 : o.toNat + w.toNat ≤ 104 := by omega
    rw [mem_writeU8_outside _ _ x _ (fun h => spanValid_field_disj hLpV hw1 (w2 := 1) (by decide) (by unfold FieldSpan.disjoint; simp only [Bool.or_eq_true, decide_eq_true_eq, show LegOff.postOracle.toNat = 3 from rfl, h1]; exact Or.inr (by omega)) hx h),
        mem_writeU8_outside _ _ x _ (fun h => spanValid_field_disj hLpV hw1 (w2 := 1) (by decide) (by unfold FieldSpan.disjoint; simp only [Bool.or_eq_true, decide_eq_true_eq, show LegOff.bankruptMark.toNat = 2 from rfl, h1]; exact Or.inr (by omega)) hx h),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV hw1 (by decide) (by unfold FieldSpan.disjoint; simp only [Bool.or_eq_true, decide_eq_true_eq, show LegOff.lastRefreshSlot.toNat = 88 from rfl]; exact Or.inl (by omega)) hx),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV hw1 (by decide) (by unfold FieldSpan.disjoint; simp only [Bool.or_eq_true, decide_eq_true_eq, show LegOff.cachedIm.toNat = 80 from rfl]; exact Or.inl (by omega)) hx),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV hw1 (by decide) (by unfold FieldSpan.disjoint; simp only [Bool.or_eq_true, decide_eq_true_eq, show LegOff.cachedMm.toNat = 72 from rfl]; exact Or.inl (by omega)) hx),
        mem_writeU64_outside_span _ _ x _ (hf.off_noWrap (by decide) (by decide)).2.1 (fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub hw1 hx) (hHdrV.inSpan_sub (by decide) h)),
        mem_writeU64_outside_span _ _ x _ (hf.off_noWrap (by decide) (by decide)).2.1 (fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub hw1 hx) (hHdrV.inSpan_sub (by decide) h)),
        hAcc x (Nat.le_trans hLpV.1 (hLpV.inSpan_sub hw1 hx).1)]
  have h10Lk : s10.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) := by
    refine (readU64_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1 fun x hx => ?_).trans (eqHi_u64 hAcc hLpV (by decide))
    rw [mem_writeU8_outside _ _ x _ (fun h => spanValid_field_disj hLpV (w2 := 1) (by decide) (by decide) (by decide) hx h), mem_writeU8_outside _ _ x _ (fun h => spanValid_field_disj hLpV (w2 := 1) (by decide) (by decide) (by decide) hx h),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx), mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
        mem_writeU64_outside_span _ _ x _ (hf.off_noWrap (by decide) (by decide)).2.1 (fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)),
        mem_writeU64_outside_span _ _ x _ (hf.off_noWrap (by decide) (by decide)).2.1 (fun h => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h))]
  obtain ⟨sFin, hRebOk, hRebOut, hFinLkLe, hFinCapLk, hFinZ0⟩ := syncLegMargins_rebalance_cm fData slotIdx newMm hf hSlot
    (by rw [h10Lk, h10Hdr PflOff.totalLockedMm (by decide) (by decide)]; exact hLockLe)
    (by rw [h10Hdr PflOff.capital (by decide) (by decide), h10Hdr PflOff.totalLockedMm (by decide) (by decide)]; exact hCapLockOv)
  have hOk : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () sFin := by
    have hS1H' : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x := fun x hx => hAcc1 x (Nat.not_lt_of_ge hx)
    have hS2H' : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s.mem x := fun x hx => (hS2H x hx).trans (hS1H' x hx)
    unfold Program.syncLegMargins; refine step_ld64 (step_ld64 (step_ld8 (step_ld64 (step_ok hEffOk (step_ld64 (step_ld64 (step_ld64 ?_)))))))
    rw [eqHi_u64 hS1H' hm (by decide), eqHi_u64 hS1H' hm (by decide), eqHi_u64 hS1H' hm (by decide)]
    refine step_ok hMmOk (step_ld64 ?_); rw [eqHi_u64 hS2H' hm (by decide)]
    refine step_ok hImOk (step_ld64 (step_ld64 ?_))
    rw [eqHi_u64 hAcc hf (by decide), eqHi_u64 hAcc hf (by decide)]
    have hBMM'' := hBMM; have hBIM'' := hBIM
    dsimp only [baseMm, newMm, isActivePos] at hBMM''; dsimp only [baseIm, newIm, isActivePos] at hBIM''
    refine step_ok ((checkedAdd64_ok_iff ..).mpr ⟨hBMM'', rfl, u64_add_toNat_noWrap hBMM'', rfl⟩)
      (step_ok ((checkedAdd64_ok_iff ..).mpr ⟨hBIM'', rfl, u64_add_toNat_noWrap hBIM'', rfl⟩) (step_st64 (step_st64 (step_st64 (step_st64 (step_st64 (step_st8 (step_ld64 ?_))))))))
    rw [h10M]
    exact step_st8 (step_ld64 hRebOk)
  have ⟨hSpecOut, hSpecSt, hSpecCap⟩ := kernel_syncLegMargins_spec mData fData slotIdx curSlot s sFin hf hSlot hSp hOk
  have hwR : memEqOutside sFin.mem s10.mem (MemStackOr fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (fData + PflOff.capital) 8 x) :=
    memEqOutside_weaken hRebOut (fun _ h => Or.inr h)
  have hLKept : ∀ (o w : UInt64), o.toNat + w.toNat ≤ 96 → ∀ x, inSpan (lp + o) w x → ¬ (inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (fData + PflOff.capital) 8 x) := fun o w ho x hx hm => by
    have hLS : PflOff.legStride.toNat = 104 := rfl; have hHS : PflOff.headerSize.toNat = 144 := rfl; have c8 : (8 : UInt64).toNat = 8 := rfl
    rcases hm with h | h | h
    · exact spanValid_field_disj hLpV (w2 := 8) (by omega) (by decide) (by unfold FieldSpan.disjoint; rw [Bool.or_eq_true, decide_eq_true_eq]; dsimp only; rw [show LegOff.lockedMm.toNat = 96 from rfl, c8]; exact Or.inl ho) hx h
    · exact not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by omega) hx) (hHdrV.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by omega) hx) (hHdrV.inSpan_sub (by decide) h)
  have hFKept : ∀ (o : UInt64), 96 ≤ o.toNat → o.toNat + 8 ≤ 144 → ∀ x, inSpan (fData + o) 8 x → ¬ (inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (fData + PflOff.capital) 8 x) := fun o h1 h2 x hx hm => by
    have hHS : PflOff.headerSize.toNat = 144 := rfl; have c8 : (8 : UInt64).toNat = 8 := rfl
    rcases hm with h | h | h
    · exact not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by rw [hHS]; exact h2) hx)
    · exact spanValid_field_disj hHdrV (by rw [hHS]; exact h2) (by decide) (by unfold FieldSpan.disjoint; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; dsimp only; rw [show PflOff.totalLockedMm.toNat = 16 from rfl, c8]; exact Or.inr (by omega)) hx h
    · exact spanValid_field_disj hHdrV (by rw [hHS]; exact h2) (by decide) (by unfold FieldSpan.disjoint; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; dsimp only; rw [show PflOff.capital.toNat = 88 from rfl, c8]; exact Or.inr (by omega)) hx h
  have hFinTMM := (hHdrV.memEqOutside_readU64 (by decide) hwR (hFKept PflOff.totalMm (by decide) (by decide))).trans (h10F PflOff.totalMm (Or.inl rfl))
  have hFinTIM := (hHdrV.memEqOutside_readU64 (by decide) hwR (hFKept PflOff.totalIm (by decide) (by decide))).trans (h10F PflOff.totalIm (Or.inr rfl))
  have hFinCM := (hLpV.memEqOutside_readU64 (by decide) hwR (hLKept LegOff.cachedMm 8 (by decide))).trans h10CM
  have hFinCI := (hLpV.memEqOutside_readU64 (by decide) hwR (hLKept LegOff.cachedIm 8 (by decide))).trans h10CI
  have hFinRS := (hLpV.memEqOutside_readU64 (by decide) hwR (hLKept LegOff.lastRefreshSlot 8 (by decide))).trans h10RS
  have hFinBk := (hLpV.memEqOutside_readU8 (by decide) hwR (fun h => hLKept LegOff.bankruptMark 1 (by decide) _ ⟨Nat.le_refl _, by rw [(hLpV.off_noWrap (off := LegOff.bankruptMark) (w := 1) (by decide) (by decide)).1, show (1 : UInt64).toNat = 1 from rfl]; omega⟩ h)).trans h10Bk
  have hFinPO := (hLpV.memEqOutside_readU8 (by decide) hwR (fun h => hLKept LegOff.postOracle 1 (by decide) _ ⟨Nat.le_refl _, by rw [(hLpV.off_noWrap (off := LegOff.postOracle) (w := 1) (by decide) (by decide)).1, show (1 : UInt64).toNat = 1 from rfl]; omega⟩ h)).trans h10PO
  have hFinPnl := (hLpV.memEqOutside_readU64 (by decide) hwR (hLKept LegOff.posPnl 8 (by decide))).trans (readU64_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1 (h10OutL LegOff.posPnl 8 (by decide) (by decide)))
  have hFinMkt := (hLpV.memEqOutside_readPubkey (by decide) hwR (hLKept LegOff.market 32 (by decide))).trans (readPubkey_eq_of_memEqRange (hLpV.off_noWrap (w := 32) (by decide) (by decide)).2.1 (h10OutL LegOff.market 32 (by decide) (by decide)))
  refine ⟨sFin, hOk, hSpecOut, hSpecSt, ?_, ?_, hFinLkLe, hSpecCap, hFinBk, hFinPO, hFinRS, hFinPnl, hFinMkt,
    fun h1 h2 => by rw [h10Hdr PflOff.capital (by decide) (by decide), h10Lk] at hFinCapLk; exact hFinCapLk h1 h2,
    fun h1 h2 => by rw [h10Hdr PflOff.capital (by decide) (by decide), h10Lk] at hFinZ0; exact hFinZ0 h1 h2, fun hAct => ?_⟩
  · have hLe : newMm.toNat ≤ newTotMm.toNat := by dsimp only [newTotMm]; rw [u64_add_toNat_noWrap hBMM]; exact Nat.le_add_left _ _
    rw [hFinTMM, hFinCM]; simp only [beq_self_eq_true, ↓reduceIte] at *; rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr hLe), u64_sub_toNat_noWrap hLe]; dsimp only [newTotMm]; rw [u64_add_toNat_noWrap hBMM, hBMmEq]; omega
  · have hLe : newIm.toNat ≤ newTotIm.toNat := by dsimp only [newTotIm]; rw [u64_add_toNat_noWrap hBIM]; exact Nat.le_add_left _ _
    rw [hFinTIM, hFinCI]; simp only [show (PflOff.totalIm == PflOff.totalMm) = false from rfl, Bool.false_eq_true, ↓reduceIte] at *; rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr hLe), u64_sub_toNat_noWrap hLe]; dsimp only [newTotIm]; rw [u64_add_toNat_noWrap hBIM, hBImEq]; omega
  · have hEffEq : eff = UInt64.ofNat ((s.readU64 (lp + LegOff.rawBasis)).toNat * (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat / ADL_ONE.toNat) := by
      have hEffN := hEffAct hAct; have hEffLt : eff.toNat < 2 ^ 64 := eff.toNat_lt; rw [hEffN] at hEffLt
      exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hEffLt, ← hEffN])
    rw [hFinCM]; dsimp only [newMm, isActivePos]; simp only [hAct, Bool.true_and]; rw [← hEffEq, ← hMmNat]
    by_cases hlt : newMm0 < minMm
    · rw [ite_eq_left (decide_eq_true hlt)]; exact (Nat.max_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt))).symm
    · rw [ite_eq_right (by simp [hlt])]; exact (Nat.max_eq_left (Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))).symm

private theorem settleAndRefreshLeg_windDown_cm {dData mData fData slotIdx curSlot : UInt64} {s : SvmState}
    (hSp : StackRoom s 56) (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSlot : slotIdx.toNat < 8)
    (hWD : s.readU8 (mData + MktOff.status) = STATUS_WINDDOWN)
    (hSideNe : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT) (hRawPos : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hAdlLe : (s.readU64 (mData + if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hPnlLeT : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat)
    (hLockLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hCapLeD : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat)
    (hBGe : (s.readU64 (mData + MktOff.buffer)).toNat ≤ (s.readU64 (dData + DexOff.totalBuffer)).toNat)
    (hIGe : (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s.readU64 (dData + DexOff.totalInsurance)).toNat)
    (hRGe : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat)
    (hRewGe : (s.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (s.readU64 (dData + DexOff.totalRewards)).toNat)
    (h5Ov : (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat + (s.readU64 (dData + DexOff.totalBuffer)).toNat < 2 ^ 64)
    (hSyncB : Liveness.LegSyncBounds mData fData slotIdx (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)) s) :
    let lp := Program.legPtrAt fData slotIdx; let posPnl0 := s.readU64 (lp + LegOff.posPnl)
    let kSide := s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)
    ∃ sf s', Program.settleAndRefreshLeg dData mData fData slotIdx curSlot true s = .ok sf s' ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW dData x → ¬ CrossClearMktW mData x → ¬ CrossClearPflW fData slotIdx x → s'.mem x = s.mem x) ∧
      StackStep s s' 56 ∧ (sf > 0 → s'.readU64 (fData + PflOff.capital) = 0 ∧ s'.readU64 (lp + LegOff.lockedMm) = 0) ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat + (s'.readU64 (dData + DexOff.totalBuffer)).toNat =
        (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat + (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s'.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (dData + DexOff.totalInsurance)).toNat ∧
      (s'.readU64 (mData + MktOff.buffer)).toNat ≤ (s'.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (s'.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (s'.readU64 (dData + DexOff.totalRewards)).toNat ∧
      (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl0.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s'.readU64 (lp + LegOff.posPnl)).toNat ∧
      ((s.readU64 (dData + DexOff.totalCapital)).toNat - (s'.readU64 (dData + DexOff.totalCapital)).toNat =
        ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat) -
        ((s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat)) ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ≤ (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      s'.readU64 (lp + LegOff.entryK) = kSide ∧ s'.readU8 (lp + LegOff.bankruptMark) = 0 ∧
      s'.readU8 (lp + LegOff.postOracle) = (if s.readU64 (mData + MktOff.lastOracleSlot) == curSlot then 1 else 0) ∧
      s'.readU64 (lp + LegOff.lastRefreshSlot) = curSlot ∧
      (s'.readU64 (lp + LegOff.cachedMm)).toNat = max (Liveness.specMarginWithFloor (UInt64.ofNat ((s.readU64 (lp + LegOff.rawBasis)).toNat *
        (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat / ADL_ONE.toNat))
        (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (mData + MktOff.mmBps)) (s.readU64 (mData + MktOff.minMm))) (s.readU64 (mData + MktOff.minMm)).toNat ∧
      (s'.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧ s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧ readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      Liveness.LegSyncBounds mData fData slotIdx (s'.readU64 (lp + LegOff.rawBasis)) s' ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → s'.readU64 (mData + o) = s.readU64 (mData + o)) := by
  intro lp posPnl0 kSide; have hLpV := legPtrAt_spanValid hf hSlot
  have hHdrV : SpanValid fData PflOff.headerSize := ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHL := legPtrAt_disj_hdr hf hSlot; have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hSlot
  have hDisjDL : spansDisjoint dData DexOff.size lp PflOff.legStride := by have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl; unfold spansDisjoint at hDF ⊢; rcases hDF with h | h <;> omega
  have hDisjML : spansDisjoint mData MktOff.size lp PflOff.legStride := by have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl; unfold spansDisjoint at hMF ⊢; rcases hMF with h | h <;> omega
  let side := s.readU8 (lp + LegOff.side); let rawB := s.readU64 (lp + LegOff.rawBasis); let entryK := s.readU64 (lp + LegOff.entryK)
  have hOpenB : (side != SIDE_FLAT && decide (rawB > 0)) = true := Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hSideNe, decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by change (0 : UInt64).toNat < _; exact hRawPos))⟩
  have hMid : ∃ pp1 sf sMid,
      ((kSide > entryK ∧ ∃ rg s1, Program.mulDiv64Sat rawB (kSide - entryK) (POS_SCALE * K_SCALE) s = .ok rg s1 ∧ Program.creditSatGain mData posPnl0 rg s1 = .ok pp1 sMid ∧ sf = 0) ∨
       (kSide < entryK ∧ ∃ loss s1, Program.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE) s = .ok loss s1 ∧ Program.settleFirewallLoss dData mData fData lp posPnl0 loss true s1 = .ok (pp1, sf) sMid) ∨
       (¬ (kSide > entryK) ∧ ¬ (kSide < entryK) ∧ sMid = s ∧ pp1 = posPnl0 ∧ sf = 0)) ∧
      StackStep s sMid 8 ∧ (sf > 0 → sMid.readU64 (fData + PflOff.capital) = 0 ∧ sMid.readU64 (lp + LegOff.lockedMm) = 0) ∧
      (sMid.readU64 (mData + MktOff.realizedPool)).toNat ≤ (sMid.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (sMid.readU64 (lp + LegOff.lockedMm)).toNat ≤ (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (sMid.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl0.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat + pp1.toNat ∧
      (sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat ≤ (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      sMid.readU64 (fData + PflOff.totalMm) = s.readU64 (fData + PflOff.totalMm) ∧ sMid.readU64 (fData + PflOff.totalIm) = s.readU64 (fData + PflOff.totalIm) ∧
      sMid.readU64 (lp + LegOff.cachedMm) = s.readU64 (lp + LegOff.cachedMm) ∧ sMid.readU64 (lp + LegOff.cachedIm) = s.readU64 (lp + LegOff.cachedIm) ∧
      sMid.readU64 (lp + LegOff.rawBasis) = rawB ∧ sMid.readU8 (lp + LegOff.side) = side ∧ sMid.readU8 (mData + MktOff.status) = STATUS_WINDDOWN ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → sMid.readU64 (mData + o) = s.readU64 (mData + o)) ∧
      (sMid.readU64 (dData + DexOff.totalCapital)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
      ((s.readU64 (dData + DexOff.totalCapital)).toNat - (sMid.readU64 (dData + DexOff.totalCapital)).toNat =
        ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat) -
        ((sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat)) := by
    by_cases hGt : kSide > entryK
    · obtain ⟨rg, s1, hMul, h1Hi, hSt1⟩ := mulDiv64Sat_succeeds_cm rawB (kSide - entryK) (POS_SCALE * K_SCALE) s (by decide) (hSp.mono (by omega))
      have h1Hi' : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x := fun x hx => h1Hi x (by have := hSp.2; omega)
      let g := Program.satAddGain rg posPnl0 (s1.readU64 (mData + MktOff.totalPosPnl))
      let s2 := s1.writeU64 (mData + MktOff.totalPosPnl) (s1.readU64 (mData + MktOff.totalPosPnl) + g)
      have hSat : ∀ a b c : UInt64, (Program.satAddGain a b c).toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat - b.toNat ∧
          (Program.satAddGain a b c).toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat - c.toNat := fun a b c => by
        have hM : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
        have hB := u64_sub_toNat_noWrap (by have := b.toNat_lt; rw [hM]; omega : b.toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat)
        have hC := u64_sub_toNat_noWrap (by have := c.toNat_lt; rw [hM]; omega : c.toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat)
        let rb := 0xFFFFFFFFFFFFFFFF - b; let rc := 0xFFFFFFFFFFFFFFFF - c; let room := if rb < rc then rb else rc
        have hRoom : room.toNat ≤ rb.toNat ∧ room.toNat ≤ rc.toNat := by
          dsimp only [room]; by_cases h1 : rb < rc <;> simp only [h1, ↓reduceIte]
          · exact ⟨Nat.le_refl _, Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h1)⟩
          · exact ⟨Nat.le_of_not_lt fun h => h1 (UInt64.lt_iff_toNat_lt.mpr h), Nat.le_refl _⟩
        dsimp only [Program.satAddGain]; change (if a < room then a else room).toNat ≤ _ ∧ (if a < room then a else room).toNat ≤ _
        by_cases h2 : a < room <;> simp only [h2, ↓reduceIte]
        · have h2N := UInt64.lt_iff_toNat_lt.mp h2; rw [← hB, ← hC]; exact ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le h2N hRoom.1), Nat.le_of_lt (Nat.lt_of_lt_of_le h2N hRoom.2)⟩
        · rw [← hB, ← hC]; exact hRoom
      have hG := hSat rg posPnl0 (s1.readU64 (mData + MktOff.totalPosPnl)); have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
      have hG1 : (s1.readU64 (mData + MktOff.totalPosPnl)).toNat + g.toNat < 2 ^ 64 := by dsimp only [g]; rw [hMax] at hG; have := (s1.readU64 (mData + MktOff.totalPosPnl)).toNat_lt; omega
      have hG2 : posPnl0.toNat + g.toNat < 2 ^ 64 := by dsimp only [g]; rw [hMax] at hG; have := posPnl0.toNat_lt; omega
      have h2SideEq : s2.mem (lp + LegOff.side) = s.mem (lp + LegOff.side) :=
        (mem_writeU64_outside_span _ _ _ _ (hm.off_noWrap (by decide) (by decide)).2.1 fun hi =>
          not_inSpan_of_spansDisjoint hDisjML (hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide) ⟨Nat.le_refl _, by rw [(hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1, show (1 : UInt64).toNat = 1 from rfl]; omega⟩) (hm.inSpan_sub (off := MktOff.totalPosPnl) (w := 8) (by decide) hi)).trans (eqHi_u8 h1Hi' hLpV (by decide))
      have h2StEq : s2.mem (mData + MktOff.status) = STATUS_WINDDOWN :=
        (mem_writeU64_outside_span _ _ _ _ (hm.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hm (off1 := MktOff.status) (w1 := 1) (by decide) (by decide) (by decide) ⟨Nat.le_refl _, by rw [(hm.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).1, show (1 : UInt64).toNat = 1 from rfl]; omega⟩)).trans ((eqHi_u8 h1Hi' hm (by decide)).trans hWD)
      refine ⟨posPnl0 + g, 0, s2, Or.inl ⟨hGt, rg, s1, hMul, step_ld64 (step_st64 rfl), rfl⟩, hSt1, fun h => absurd h (by decide),
        by rw [wr64_disj hm (by decide) (by decide) (by decide), eqHi_u64 h1Hi' hm (by decide), wr64_other hm hd (spansDisjoint_symm hDM) (by decide) (by decide), eqHi_u64 h1Hi' hd (by decide)]; exact hRGe,
        by rw [wr64_other hm hLpV hDisjML (by decide) (by decide), eqHi_u64 h1Hi' hLpV (by decide), wr64_other hm hf hMF (by decide) (by decide), eqHi_u64 h1Hi' hf (by decide)]; exact hLockLe,
        by rw [SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hG1, u64_add_toNat_noWrap hG2, eqHi_u64 h1Hi' hm (by decide)]; omega,
        by rw [wr64_other hm hf hMF (by decide) (by decide), wr64_other hm hf hMF (by decide) (by decide), eqHi_u64 h1Hi' hf (by decide), eqHi_u64 h1Hi' hf (by decide)]; exact Nat.le_refl _,
        (wr64_other hm hf hMF (by decide) (by decide)).trans (eqHi_u64 h1Hi' hf (by decide)), (wr64_other hm hf hMF (by decide) (by decide)).trans (eqHi_u64 h1Hi' hf (by decide)),
        (wr64_other hm hLpV hDisjML (by decide) (by decide)).trans (eqHi_u64 h1Hi' hLpV (by decide)), (wr64_other hm hLpV hDisjML (by decide) (by decide)).trans (eqHi_u64 h1Hi' hLpV (by decide)),
        (wr64_other hm hLpV hDisjML (by decide) (by decide)).trans (eqHi_u64 h1Hi' hLpV (by decide)),
        h2SideEq, h2StEq,
        fun o ho hs => (wr64_disj hm (by decide) ho (by have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.totalPosPnl.toNat = 192 := rfl; rcases hs with h | ⟨h, _⟩; exact Or.inr (by omega); exact Or.inl (by omega))).trans (eqHi_u64 h1Hi' hm ho),
        by rw [wr64_other hm hd (spansDisjoint_symm hDM) (by decide) (by decide), eqHi_u64 h1Hi' hd (by decide)]; exact Nat.le_refl _,
        by rw [wr64_other hm hd (spansDisjoint_symm hDM) (by decide) (by decide), wr64_other hm hf hMF (by decide) (by decide), wr64_other hm hf hMF (by decide) (by decide), eqHi_u64 h1Hi' hd (by decide), eqHi_u64 h1Hi' hf (by decide), eqHi_u64 h1Hi' hf (by decide), Nat.sub_self, Nat.sub_self]⟩
    · by_cases hLt : entryK > kSide
      · obtain ⟨loss, s1, hCeil, _, h1Hi, hSt1⟩ := mulDiv64CeilSat_succeeds_cm rawB (entryK - kSide) (POS_SCALE * K_SCALE) s (by decide) (hSp.mono (by omega))
        have h1Hi' : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x := fun x hx => h1Hi x (by have := hSp.2; omega)
        obtain ⟨pp1, sf, s2, hSF, hSf0, h2MR, _, h2Lk, h2TP⟩ := settleFirewallLoss_winddown_cm dData mData fData slotIdx posPnl0 loss hd hm hf hSlot hDM hDF hMF
          (by rw [eqHi_u64 h1Hi' hm (by decide)]; exact hPnlLeT) (by rw [eqHi_u64 h1Hi' hLpV (by decide), eqHi_u64 h1Hi' hf (by decide)]; exact hLockLe)
          (by rw [eqHi_u64 h1Hi' hf (by decide), eqHi_u64 h1Hi' hf (by decide), eqHi_u64 h1Hi' hd (by decide)]; exact hCapLeD)
          (by rw [eqHi_u64 h1Hi' hm (by decide), eqHi_u64 h1Hi' hd (by decide)]; exact hBGe) (by rw [eqHi_u64 h1Hi' hm (by decide), eqHi_u64 h1Hi' hd (by decide)]; exact hIGe)
          (by rw [eqHi_u64 h1Hi' hm (by decide), eqHi_u64 h1Hi' hd (by decide)]; exact hRGe)
          (by rw [eqHi_u64 h1Hi' hd (by decide), eqHi_u64 h1Hi' hd (by decide), eqHi_u64 h1Hi' hd (by decide), eqHi_u64 h1Hi' hd (by decide), eqHi_u64 h1Hi' hd (by decide)]; exact h5Ov)
        have hSFSpec := kernel_settleFirewallLoss_spec dData mData fData lp posPnl0 loss pp1 sf true s1 s2 hd hm hf slotIdx hSlot rfl hDM hDF hMF hSF
        have hw2 := hSFSpec.1
        have hSFDisjM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → ∀ x, inSpan (mData + o) 8 x → ¬ SettleFirewallFootprint dData mData fData lp true x := fun o ho hs x hx hw => by
          have dD : ∀ o2 : UInt64, o2.toNat + 8 ≤ 136 → inSpan (dData + o2) 8 x → False := fun o2 ho2 h2 => not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub ho hx) (hd.inSpan_sub ho2 h2)
          have dF : ∀ o2 : UInt64, o2.toNat + 8 ≤ 976 → inSpan (fData + o2) 8 x → False := fun o2 ho2 h2 => not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub ho2 h2) (hm.inSpan_sub ho hx)
          have dL : ∀ o2 : UInt64, o2.toNat + 8 ≤ 104 → inSpan (lp + o2) 8 x → False := fun o2 ho2 h2 => not_inSpan_of_spansDisjoint hDisjML (hLpV.inSpan_sub ho2 h2) (hm.inSpan_sub ho hx)
          have c8 : (8 : UInt64).toNat = 8 := rfl
          have dM : ∀ o2 : UInt64, o2.toNat + 8 ≤ 464 → (176 ≤ o2.toNat ∧ o2.toNat + 8 ≤ 200 ∨ 360 ≤ o2.toNat) → inSpan (mData + o2) 8 x → False := fun o2 ho2 h2 hi =>
            spanValid_field_disj hm ho ho2 (by unfold FieldSpan.disjoint; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; dsimp only; rw [c8]; rcases hs with h1 | h1 <;> rcases h2 with h2 | h2; exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inr (by omega); exact Or.inl (by omega)) hx hi
          rcases hw with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h | h | h⟩
          · exact dD _ (by decide) h
          · exact dM _ (by decide) (Or.inl (by decide)) h
          · exact dM _ (by decide) (Or.inr (by decide)) h
          · exact dM _ (by decide) (Or.inr (by decide)) h
          · exact dF _ (by decide) h
          · exact dF _ (by decide) h
          · exact dL _ (by decide) h
          · exact dD _ (by decide) h
          · exact dD _ (by decide) h
          · exact dM _ (by decide) (Or.inl (by decide)) h
          · exact dM _ (by decide) (Or.inl (by decide)) h
          · exact dM _ (by decide) (Or.inr (by decide)) h
          · exact dD _ (by decide) h
          · exact dM _ (by decide) (Or.inr (by decide)) h
        have hSFDisjL : ∀ o : UInt64, o.toNat + 8 ≤ 96 → ∀ x, inSpan (lp + o) 8 x → ¬ SettleFirewallFootprint dData mData fData lp true x := fun o ho x hx hw => by
          have hLS : PflOff.legStride.toNat = 104 := rfl; have c8 : (8 : UInt64).toNat = 8 := rfl
          have dD : ∀ o2 : UInt64, o2.toNat + 8 ≤ 136 → inSpan (dData + o2) 8 x → False := fun o2 ho2 h2 => not_inSpan_of_spansDisjoint hDisjDL (hLpV.inSpan_sub (by omega) hx) (hd.inSpan_sub ho2 h2)
          have dM : ∀ o2 : UInt64, o2.toNat + 8 ≤ 464 → inSpan (mData + o2) 8 x → False := fun o2 ho2 h2 => not_inSpan_of_spansDisjoint hDisjML (hLpV.inSpan_sub (by omega) hx) (hm.inSpan_sub ho2 h2)
          have dF : ∀ o2 : UInt64, o2.toNat + 8 ≤ 144 → inSpan (fData + o2) 8 x → False := fun o2 ho2 h2 => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub (by omega) hx) (hHdrV.inSpan_sub ho2 h2)
          have dL : inSpan (lp + LegOff.lockedMm) 8 x → False := fun hi => spanValid_field_disj hLpV (by omega) (by decide) (by unfold FieldSpan.disjoint; rw [Bool.or_eq_true, decide_eq_true_eq, show LegOff.lockedMm.toNat = 96 from rfl, c8]; exact Or.inl ho) hx hi
          rcases hw with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h | h | h⟩
          · exact dD _ (by decide) h
          · exact dM _ (by decide) h
          · exact dM _ (by decide) h
          · exact dM _ (by decide) h
          · exact dF _ (by decide) h
          · exact dF _ (by decide) h
          · exact dL h
          · exact dD _ (by decide) h
          · exact dD _ (by decide) h
          · exact dM _ (by decide) h
          · exact dM _ (by decide) h
          · exact dM _ (by decide) h
          · exact dD _ (by decide) h
          · exact dM _ (by decide) h
        have hSFDisjF : ∀ o : UInt64, (o = PflOff.totalMm ∨ o = PflOff.totalIm) → ∀ x, inSpan (fData + o) 8 x → ¬ SettleFirewallFootprint dData mData fData lp true x := fun o hO x hx hw => by
          have ho : o.toNat + 8 ≤ 144 := by rcases hO with rfl | rfl <;> decide
          have dD : ∀ o2 : UInt64, o2.toNat + 8 ≤ 136 → inSpan (dData + o2) 8 x → False := fun o2 ho2 h2 => not_inSpan_of_spansDisjoint hDF (hHdrV.inSpan_sub ho hx |> fun ⟨h1, h2⟩ => ⟨h1, by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩) (hd.inSpan_sub ho2 h2)
          have dM : ∀ o2 : UInt64, o2.toNat + 8 ≤ 464 → inSpan (mData + o2) 8 x → False := fun o2 ho2 h2 => not_inSpan_of_spansDisjoint hMF (hHdrV.inSpan_sub ho hx |> fun ⟨h1, h2⟩ => ⟨h1, by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩) (hm.inSpan_sub ho2 h2)
          have dL : ∀ o2 : UInt64, o2.toNat + 8 ≤ 104 → inSpan (lp + o2) 8 x → False := fun o2 ho2 h2 => not_inSpan_of_spansDisjoint hDisjHL (hLpV.inSpan_sub ho2 h2) (hHdrV.inSpan_sub ho hx)
          have dF : ∀ o2 : UInt64, o2.toNat + 8 ≤ 144 → o2.toNat + 8 ≤ 96 → inSpan (fData + o2) 8 x → False := fun o2 ho2 ho2' hi => by
            have hHS : PflOff.headerSize.toNat = 144 := rfl
            have h8 : (8 : UInt64).toNat = 8 := rfl; have hTM : PflOff.totalMm.toNat = 96 := rfl; have hTI : PflOff.totalIm.toNat = 104 := rfl
            have hBnd : o2.toNat + (8 : UInt64).toNat ≤ o.toNat := by cases hO with | inl he => rw [he, hTM, h8]; exact ho2' | inr he => rw [he, hTI, h8]; omega
            exact spanValid_field_disj hHdrV (by rw [hHS]; exact ho) (by rw [hHS]; exact ho2) (by unfold FieldSpan.disjoint; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact Or.inr hBnd) hx hi
          rcases hw with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h | h | h⟩
          · exact dD _ (by decide) h
          · exact dM _ (by decide) h
          · exact dM _ (by decide) h
          · exact dM _ (by decide) h
          · exact dF _ (by decide) (by decide) h
          · exact dF _ (by decide) (by decide) h
          · exact dL _ (by decide) h
          · exact dD _ (by decide) h
          · exact dD _ (by decide) h
          · exact dM _ (by decide) h
          · exact dM _ (by decide) h
          · exact dM _ (by decide) h
          · exact dD _ (by decide) h
          · exact dM _ (by decide) h
        have hw2' : memEqOutside s2.mem s1.mem (MemStackOr (SettleFirewallFootprint dData mData fData lp true)) := memEqOutside_weaken hw2 (fun _ h => Or.inr h)
        have hSd : LegOff.side.toNat = 1 := rfl; have hSt : MktOff.status.toNat = 4 := rfl; have h8N : (8 : UInt64).toNat = 8 := rfl
        obtain ⟨_, hSFSp, hSDC, _, _, _, _, _, _, _, _, _, hSFC, _⟩ := hSFSpec
        refine ⟨pp1, sf, s2, Or.inr (Or.inl ⟨hLt, loss, s1, hCeil, hSF⟩), ⟨by rw [hSFSp]; exact hSt1.1, by rw [hSFSp]; exact hSt1.2⟩,
          hSf0, h2MR, h2Lk, by rw [h2TP, eqHi_u64 h1Hi' hm (by decide)],
          by rw [eqHi_u64 h1Hi' hf (o := PflOff.capital) (by decide), eqHi_u64 h1Hi' hf (o := PflOff.totalLockedMm) (by decide)] at hSFC; rw [← hSFC]; exact Nat.le_add_right _ _,
          (hHdrV.memEqOutside_readU64 (by decide) hw2' (hSFDisjF _ (Or.inl rfl))).trans (eqHi_u64 h1Hi' hf (by decide)),
          (hHdrV.memEqOutside_readU64 (by decide) hw2' (hSFDisjF _ (Or.inr rfl))).trans (eqHi_u64 h1Hi' hf (by decide)),
          (hLpV.memEqOutside_readU64 (by decide) hw2' (hSFDisjL _ (by decide))).trans (eqHi_u64 h1Hi' hLpV (by decide)),
          (hLpV.memEqOutside_readU64 (by decide) hw2' (hSFDisjL _ (by decide))).trans (eqHi_u64 h1Hi' hLpV (by decide)),
          (hLpV.memEqOutside_readU64 (by decide) hw2' (hSFDisjL _ (by decide))).trans (eqHi_u64 h1Hi' hLpV (by decide)),
          (hLpV.memEqOutside_readU8 (off := LegOff.side) (by decide) hw2' fun h => hSFDisjL 0 (by decide) (lp + LegOff.side) ⟨by dsimp only [lp]; rw [u64_add_0, (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1]; omega, by dsimp only [lp]; rw [u64_add_0, (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1, hSd, h8N]; omega⟩ h).trans (eqHi_u8 h1Hi' hLpV (by decide)),
          (hm.memEqOutside_readU8 (off := MktOff.status) (by decide) hw2' fun h => hSFDisjM 0 (by decide) (Or.inl (by decide)) (mData + MktOff.status) ⟨by rw [u64_add_0, (hm.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).1]; omega, by rw [u64_add_0, (hm.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).1, hSt, h8N]; omega⟩ h).trans ((eqHi_u8 h1Hi' hm (by decide)).trans hWD),
          fun o ho hs => (hm.memEqOutside_readU64 ho hw2' (hSFDisjM o ho hs)).trans (eqHi_u64 h1Hi' hm ho),
          by rw [eqHi_u64 h1Hi' hd (o := DexOff.totalCapital) (by decide)] at hSDC; rw [← hSDC]; exact Nat.le_add_right _ _,
          by have h1 : (s1.readU64 (dData + DexOff.totalCapital)).toNat - (s2.readU64 (dData + DexOff.totalCapital)).toNat =
               (s1.readU64 (fData + PflOff.capital)).toNat - (s2.readU64 (fData + PflOff.capital)).toNat +
               ((s1.readU64 (fData + PflOff.totalLockedMm)).toNat - (s2.readU64 (fData + PflOff.totalLockedMm)).toNat) :=
               Nat.sub_eq_of_eq_add (by rw [Nat.add_comm] at hSDC; exact hSDC.symm)
             have h2 : (s1.readU64 (fData + PflOff.capital)).toNat + (s1.readU64 (fData + PflOff.totalLockedMm)).toNat -
               ((s2.readU64 (fData + PflOff.capital)).toNat + (s2.readU64 (fData + PflOff.totalLockedMm)).toNat) =
               (s1.readU64 (fData + PflOff.capital)).toNat - (s2.readU64 (fData + PflOff.capital)).toNat +
               ((s1.readU64 (fData + PflOff.totalLockedMm)).toNat - (s2.readU64 (fData + PflOff.totalLockedMm)).toNat) :=
               Nat.sub_eq_of_eq_add (by rw [Nat.add_comm] at hSFC; exact hSFC.symm)
             rw [← eqHi_u64 h1Hi' hd (o := DexOff.totalCapital) (by decide), ← eqHi_u64 h1Hi' hf (o := PflOff.capital) (by decide), ← eqHi_u64 h1Hi' hf (o := PflOff.totalLockedMm) (by decide)]
             exact h1.trans h2.symm⟩
      · exact ⟨posPnl0, 0, s, Or.inr (Or.inr ⟨hGt, hLt, rfl, rfl, rfl⟩), StackStep.refl s 8, fun h => absurd h (by decide), hRGe, hLockLe, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, hWD, fun _ _ _ => rfl, Nat.le_refl _, by rw [Nat.sub_self, Nat.sub_self]⟩
  obtain ⟨pp1, sf, s2, hBr, hSt2, hSf0, h2MR, h2Lk, h2TP, h2FC, h2TMM, h2TIM, h2CM, h2CI, h2Raw, h2Side, h2WD, h2MKeep, h2DCLe, h2CapEq⟩ := hMid
  let s3 := s2.writeU64 (lp + LegOff.entryK) kSide
  have hS3Ok : storeU64 lp LegOff.entryK kSide s2 = .ok () s3 := rfl
  -- `realizeWinnerPnl` returns `pp1` unchanged since `status = STATUS_WINDDOWN ≠ STATUS_ACTIVE`
  have hS3St : s3.readU8 (mData + MktOff.status) = STATUS_WINDDOWN :=
    (mem_writeU64_outside_span _ _ _ _ (hLpV.off_noWrap (by decide) (by decide)).2.1 fun hi =>
      not_inSpan_of_spansDisjoint hDisjML (hLpV.inSpan_sub (off := LegOff.entryK) (w := 8) (by decide) hi) (hm.inSpan_sub (off := MktOff.status) (w := 1) (by decide) ⟨Nat.le_refl _, by rw [(hm.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).1, show (1 : UInt64).toNat = 1 from rfl]; omega⟩)).trans h2WD
  have hReal : Program.realizeWinnerPnl dData mData fData pp1 s3 = .ok pp1 s3 := by
    unfold Program.realizeWinnerPnl; by_cases hz : pp1 == 0
    · simp only [hz, ↓reduceIte]; rw [beq_iff_eq.mp hz]; rfl
    · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte]; exact step_ld64 (step_ld64 (step_ld8 (by rw [hS3St]; simp [STATUS_WINDDOWN, STATUS_ACTIVE])))
  let s4 := s3.writeU64 (lp + LegOff.posPnl) pp1
  have h34M : ∀ o : UInt64, o.toNat + 8 ≤ 464 → s4.readU64 (mData + o) = s2.readU64 (mData + o) := fun o ho =>
    (wr64_other hLpV hm (spansDisjoint_symm hDisjML) (by decide) ho).trans (wr64_other hLpV hm (spansDisjoint_symm hDisjML) (by decide) ho)
  have h34F : ∀ o : UInt64, o.toNat + 8 ≤ 144 → s4.readU64 (fData + o) = s2.readU64 (fData + o) := fun o ho =>
    (wr64_other hLpV hHdrV (spansDisjoint_symm hDisjHL) (by decide) ho).trans (wr64_other hLpV hHdrV (spansDisjoint_symm hDisjHL) (by decide) ho)
  have h34L : ∀ o : UInt64, o.toNat + 8 ≤ 104 → (o.toNat + 8 ≤ 56 ∨ (72 ≤ o.toNat ∧ o.toNat + 8 ≤ 104)) → s4.readU64 (lp + o) = s2.readU64 (lp + o) := fun o ho hs =>
    (wr64_disj hLpV (by decide) ho (by rcases hs with h | ⟨h, _⟩; exact Or.inr (by rw [show LegOff.posPnl.toNat = 64 from rfl]; omega); exact Or.inl (by rw [show LegOff.posPnl.toNat = 64 from rfl]; omega))).trans
    (wr64_disj hLpV (by decide) ho (by rcases hs with h | ⟨h, _⟩; exact Or.inr (by rw [show LegOff.entryK.toNat = 56 from rfl]; omega); exact Or.inl (by rw [show LegOff.entryK.toNat = 56 from rfl]; omega)))
  have h4Side : s4.readU8 (lp + LegOff.side) = side := by
    have hInS : inSpan (lp + LegOff.side) 1 (lp + LegOff.side) := ⟨Nat.le_refl _, by rw [(hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.lt_succ_self _⟩
    exact (mem_writeU64_outside_span _ _ _ _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV (w1 := 1) (by decide) (by decide) (by decide) hInS)).trans
      ((mem_writeU64_outside_span _ _ _ _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV (w1 := 1) (by decide) (by decide) (by decide) hInS)).trans h2Side)
  have h4Adl : (s4.readU64 (mData + if s4.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat := by
    rw [h4Side, h34M _ (by split <;> decide), h2MKeep _ (by split <;> decide) (by split <;> decide)]; exact hAdlLe
  have h4CapOv : (s4.readU64 (fData + PflOff.capital)).toNat + (s4.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
    rw [h34F PflOff.capital (by decide), h34F PflOff.totalLockedMm (by decide)]; have := (s.readU64 (dData + DexOff.totalCapital)).toNat_lt; omega
  have h4M_keep : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → s4.readU64 (mData + o) = s.readU64 (mData + o) :=
    fun o ho hs => (h34M o ho).trans (h2MKeep o ho hs)
  have h4TMM : s4.readU64 (fData + PflOff.totalMm) = s.readU64 (fData + PflOff.totalMm) := (h34F _ (by decide)).trans h2TMM
  have h4TIM : s4.readU64 (fData + PflOff.totalIm) = s.readU64 (fData + PflOff.totalIm) := (h34F _ (by decide)).trans h2TIM
  have h4CM : s4.readU64 (lp + LegOff.cachedMm) = s.readU64 (lp + LegOff.cachedMm) := (h34L _ (by decide) (by decide)).trans h2CM
  have h4CI : s4.readU64 (lp + LegOff.cachedIm) = s.readU64 (lp + LegOff.cachedIm) := (h34L _ (by decide) (by decide)).trans h2CI
  have h4Raw : s4.readU64 (lp + LegOff.rawBasis) = rawB := (h34L _ (by decide) (by decide)).trans h2Raw
  obtain ⟨sFin, hSyOk, hSyOut, hSySt, hSyBMm, hSyBIm, hSyLkLe, hSyCapEq, hSyBk, hSyPO, hSyRS, hSyPnl, hSyMkt, _, hSyZ0, hSyCM⟩ :=
    syncLegMargins_succeeds_cm (s := s4) ⟨by have := hSt2.1; have := hSp.1; change 40 ≤ s2.stackSp.toNat; omega, Nat.le_trans hSt2.2 hSp.2⟩ hm hf hMF hSlot
      (by rw [h4Raw]; exact Nat.le_refl _) h4Adl
      (by rw [h4M_keep MktOff.markPrice (by decide) (by decide)]; exact hSyncB.1)
      (by rw [h4M_keep MktOff.markPrice (by decide) (by decide), h4M_keep MktOff.mmBps (by decide) (by decide)]; exact hSyncB.2.1)
      (by rw [h4M_keep MktOff.markPrice (by decide) (by decide), h4M_keep MktOff.imBps (by decide) (by decide)]; exact hSyncB.2.2.1)
      (by rw [h4TMM, h4CM, h4M_keep MktOff.markPrice (by decide) (by decide), h4M_keep MktOff.mmBps (by decide) (by decide), h4M_keep MktOff.minMm (by decide) (by decide)]; exact hSyncB.2.2.2.1)
      (by rw [h4TIM, h4CI, h4M_keep MktOff.markPrice (by decide) (by decide), h4M_keep MktOff.imBps (by decide) (by decide), h4M_keep MktOff.minMm (by decide) (by decide)]; exact hSyncB.2.2.2.2.1)
      (by rw [h34L LegOff.lockedMm (by decide) (by decide), h34F PflOff.totalLockedMm (by decide)]; exact h2Lk) h4CapOv
  have hOk : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot true s = .ok sf sFin := by
    have hOpen' : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT && decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0)) = true := hOpenB
    have hTail : (do storeU64 lp LegOff.entryK kSide; let pp ← Program.realizeWinnerPnl dData mData fData pp1; storeU64 lp LegOff.posPnl pp; Program.syncLegMargins mData fData slotIdx curSlot; pure sf) s2 = .ok sf sFin :=
      step_st64 (step_ok hReal (step_st64 (step_ok hSyOk rfl)))
    unfold Program.settleAndRefreshLeg
    refine step_ld8 (step_ld64 (step_ld64 (by rw [ite_eq_left hOpen']; exact step_ld64 (step_ld64 (by
      rcases hBr with ⟨hGt, rg, s1, hM, hC, rfl⟩ | ⟨hLt, l, s1, hC, hSF⟩ | ⟨h1, h2, rfl, rfl, rfl⟩
      · rw [ite_eq_left hGt]; exact step_ok hM (step_ok hC hTail)
      · have hNGt : ¬ (kSide > entryK) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; have := UInt64.lt_iff_toNat_lt.mp hLt; omega
        have hStF : (s2.readU8 (mData + MktOff.status) == STATUS_ACTIVE) = false := by rw [h2WD]; decide
        rw [ite_eq_right hNGt, ite_eq_left hLt]; refine step_ok hC (step_ok hSF ?_); dsimp only
        by_cases hP : sf > 0
        · rw [ite_eq_left hP]; exact step_ld8 (step_ld64 (by simp only [hStF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hTail))
        · rw [ite_eq_right hP]; exact hTail
      · rw [ite_eq_right h1, ite_eq_right h2]; exact hTail)))))
  have hSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf true s sFin hd hm hf hSlot hDM hDF hMF hSp hOk
  have hCapK := kernel_settleAndRefreshLeg_cap_and_entryK dData mData fData slotIdx curSlot sf true s sFin hd hm hf hSlot hDM hDF hMF hSp hOk
  have hOut : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW dData x → ¬ CrossClearMktW mData x → ¬ CrossClearPflW fData slotIdx x → sFin.mem x = s.mem x :=
    fun x hx hd0 hm0 hp0 => hSpec.1 x fun h => by
      rcases h with hlt | hsr
      · exact Nat.not_lt_of_ge hx hlt
      · rcases settleRefreshFootprint_sub_cross hd hm hf (SettleRefreshFootprint.weaken_true hsr) with h1 | h2 | h3
        · exact hd0 h1
        · exact hm0 h2
        · exact hp0 h3
  have hSyDisjM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → sFin.readU64 (mData + o) = s4.readU64 (mData + o) := fun o ho =>
    hm.memEqOutside_readU64 ho hSyOut fun x hx h => not_inSpan_of_spansDisjoint hMF (crossClearPflW_sub hf hSlot ((syncOrFree_sub_crossClearPflW hf).1 h)) (hm.inSpan_sub ho hx)
  have hFinM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → sFin.readU64 (mData + o) = s.readU64 (mData + o) :=
    fun o ho hs => (hSyDisjM o ho).trans (h4M_keep o ho hs)
  have hSyDisjD : ∀ o : UInt64, o.toNat + 8 ≤ 136 → sFin.readU64 (dData + o) = s4.readU64 (dData + o) := fun o ho =>
    hd.memEqOutside_readU64 ho hSyOut fun x hx h => not_inSpan_of_spansDisjoint hDF (crossClearPflW_sub hf hSlot ((syncOrFree_sub_crossClearPflW hf).1 h)) (hd.inSpan_sub ho hx)
  have h4D_eq : s4.readU64 (dData + DexOff.totalCapital) = s2.readU64 (dData + DexOff.totalCapital) :=
    (wr64_other hLpV hd (spansDisjoint_symm hDisjDL) (by decide) (by decide)).trans (wr64_other hLpV hd (spansDisjoint_symm hDisjDL) (by decide) (by decide))
  have hFinRew : sFin.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) :=
    hd.memEqOutside_readU64 (by decide) hSpec.1 fun x hx hSR => by
      have c8 : (8 : UInt64).toNat = 8 := rfl
      have dD : ∀ o2 : UInt64, o2.toNat + 8 ≤ 136 → (o2.toNat + 8 ≤ 120 ∨ 128 ≤ o2.toNat) → inSpan (dData + o2) 8 x → False := fun o2 ho2 hs h2 =>
        spanValid_field_disj hd (by decide) ho2 (by unfold FieldSpan.disjoint; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, show DexOff.totalRewards.toNat = 120 from rfl, c8]; exact hs.symm) hx h2
      have dM : ∀ o2 w2 : UInt64, o2.toNat + w2.toNat ≤ 464 → inSpan (mData + o2) w2 x → False := fun o2 w2 ho2 h2 =>
        not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub ho2 h2) (hd.inSpan_sub (by decide) hx)
      rcases hSR with h | h | h | h | h | h | h | h | h | ⟨_, h | h | h | h⟩ | h
      · exact dD _ (by decide) (Or.inl (by decide)) h
      · exact dM _ 8 (by decide) h
      · exact dM _ 8 (by decide) h
      · exact dM _ 8 (by decide) h
      · exact dM _ 8 (by decide) h
      · exact dD _ (by decide) (Or.inl (by decide)) h
      · exact dD _ (by decide) (Or.inl (by decide)) h
      · exact dM _ 8 (by decide) h
      · exact dM _ 8 (by decide) h
      · exact dD _ (by decide) (Or.inr (by decide)) h
      · exact dM _ 8 (by decide) h
      · exact dM _ 8 (by decide) h
      · exact dM _ 1 (by decide) h
      · exact not_inSpan_of_spansDisjoint hDF (crossClearPflW_sub hf hSlot ((syncOrFree_sub_crossClearPflW hf).1 h)) (hd.inSpan_sub (by decide) hx)
  have hFinMRew : sFin.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued) :=
    readU64_eq_of_memEqRange (hm.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
      hOut x (Nat.le_trans hm.1 (hm.inSpan_sub (by decide) hx).1) (fun hd0 => not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) hx) (crossClearDexW_sub hd hd0))
        (fun hm0 => by rcases hm0 with h | h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
        (fun hp0 => not_inSpan_of_spansDisjoint hMF (crossClearPflW_sub hf hSlot hp0) (hm.inSpan_sub (by decide) hx))
  have hFinPnl : sFin.readU64 (lp + LegOff.posPnl) = pp1 := by rw [hSyPnl]; exact SvmState.readU64_writeU64_same _ _ _
  have ⟨_, _, hFinMkt, _⟩ := settleAndRefreshLeg_preserves_slot_fields hd hm hf hSlot hDM hDF hMF hSp hOk
  have hFinAct : sFin.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) := hCapK.2.2.1
  have hFinSide : sFin.readU8 (lp + LegOff.side) = side := hCapK.2.2.2.1
  have hFinRaw : sFin.readU64 (lp + LegOff.rawBasis) = rawB := hCapK.2.2.2.2.2
  have hFinSB : Liveness.LegSyncBounds mData fData slotIdx rawB sFin := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hSyLkLe, ?_⟩
    · rw [hFinM MktOff.markPrice (by decide) (by decide)]; exact hSyncB.1
    · rw [hFinM MktOff.markPrice (by decide) (by decide), hFinM MktOff.mmBps (by decide) (by decide)]; exact hSyncB.2.1
    · rw [hFinM MktOff.markPrice (by decide) (by decide), hFinM MktOff.imBps (by decide) (by decide)]; exact hSyncB.2.2.1
    · rw [hSyBMm, h4TMM, h4CM, hFinM MktOff.markPrice (by decide) (by decide), hFinM MktOff.mmBps (by decide) (by decide), hFinM MktOff.minMm (by decide) (by decide)]
      exact hSyncB.2.2.2.1
    · rw [hSyBIm, h4TIM, h4CI, hFinM MktOff.markPrice (by decide) (by decide), hFinM MktOff.imBps (by decide) (by decide), hFinM MktOff.minMm (by decide) (by decide)]
      exact hSyncB.2.2.2.2.1
    · rw [hSyCapEq, h34F PflOff.capital (by decide), h34F PflOff.totalLockedMm (by decide)]; omega
  have hFinZ0' : sf > 0 → sFin.readU64 (fData + PflOff.capital) = 0 ∧ sFin.readU64 (lp + LegOff.lockedMm) = 0 := fun hSf =>
    hSyZ0 ((h34F PflOff.capital (by decide)).trans (hSf0 hSf).1) ((h34L LegOff.lockedMm (by decide) (by decide)).trans (hSf0 hSf).2)
  have hFinMI : (sFin.readU64 (mData + MktOff.insurance)).toNat ≤ (sFin.readU64 (dData + DexOff.totalInsurance)).toNat := by
    have := hSpec.2.2.2.1.1; have := hSpec.2.2.2.1.2.1; omega
  have hFinMB : (sFin.readU64 (mData + MktOff.buffer)).toNat ≤ (sFin.readU64 (dData + DexOff.totalBuffer)).toNat := by
    have := hSpec.2.2.2.2.2.2.1; have := hSpec.2.2.2.2.2.2.2.1; omega
  have hFinOpen4 : (s4.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s4.readU64 (lp + LegOff.rawBasis) > 0)) = true := by
    rw [h4Side, h4Raw]; exact hOpenB
  have h4AdlEq : s4.readU64 (mData + if s4.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) =
      s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) := by
    rw [h4Side, h4M_keep _ (by split <;> decide) (by split <;> decide)]
  refine ⟨sf, sFin, hOk, hOut, hSpec.2.1, hFinZ0',
    by rw [hFinRew]; have := hSpec.2.2.1; omega,
    by rw [hSyDisjM MktOff.realizedPool (by decide), hSyDisjD DexOff.totalResidual (by decide),
           h34M MktOff.realizedPool (by decide), (wr64_other hLpV hd (spansDisjoint_symm hDisjDL) (by decide) (by decide)).trans (wr64_other hLpV hd (spansDisjoint_symm hDisjDL) (by decide) (by decide))]; exact h2MR,
    hFinMI, hFinMB, by rw [hFinMRew, hFinRew]; exact hRewGe,
    by rw [hSyDisjM MktOff.totalPosPnl (by decide), hFinPnl, h34M MktOff.totalPosPnl (by decide)]; exact h2TP,
    by rw [hSyDisjD DexOff.totalCapital (by decide), h4D_eq, hSyCapEq, h34F PflOff.capital (by decide), h34F PflOff.totalLockedMm (by decide)]; exact h2CapEq,
    by rw [hSyDisjD DexOff.totalCapital (by decide), h4D_eq]; exact h2DCLe,
    by rw [hSyCapEq, h34F PflOff.capital (by decide), h34F PflOff.totalLockedMm (by decide)]; exact h2FC,
    hCapK.2.1 hSideNe hRawPos, hSyBk,
    by rw [hSyPO, h4M_keep MktOff.lastOracleSlot (by decide) (by decide)],
    hSyRS,
    by rw [hSyCM hFinOpen4, h4Raw, h4AdlEq, h4M_keep MktOff.markPrice (by decide) (by decide), h4M_keep MktOff.mmBps (by decide) (by decide), h4M_keep MktOff.minMm (by decide) (by decide)],
    hSyLkLe, hFinAct, hFinSide, hFinRaw, hFinMkt, by rw [hFinRaw]; exact hFinSB, hFinM⟩

/-! ### Section 2: General Trailing Freshness Verification (`checkAllLegsFreshLoop`, `requireLocked = false`) -/

def CrossLegFreshAgainstMkt (s : SvmState) (fData lp : Ptr) (mkt : AccountView) (progId curSlot : UInt64) : Prop :=
  (s.mem (lp + LegOff.bankruptMark) = 0 ∧ Liveness.LegFreshAgainstMkt s lp mkt progId curSlot) ∨
  (s.mem (lp + LegOff.bankruptMark) ≠ 0 ∧
    accOwner s mkt = readPubkey s progId ∧ s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
    s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
    let side := s.mem (lp + LegOff.side)
    let kSide := s.readU64 (AccountView.dataPtr mkt + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
    let entryK := s.readU64 (lp + LegOff.entryK); let rawB := s.readU64 (lp + LegOff.rawBasis)
    kSide.toNat < entryK.toNat ∧
    (s.readU64 (lp + LegOff.posPnl)).toNat + (s.readU64 (fData + PflOff.capital)).toNat +
      (s.readU64 (lp + LegOff.lockedMm)).toNat < mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat)

def CrossLegsFresh (s : SvmState) (fData : Ptr) (mkt : AccountView) (progId curSlot : UInt64) (trailAccs : List AccountView) : Prop :=
  ∀ idx : Nat, idx < 8 →
    let lp := Program.legPtrAt fData (UInt64.ofNat idx)
    s.mem (lp + LegOff.active) ≠ 0 → s.mem (lp + LegOff.side) ≠ SIDE_FLAT →
      s.readU64 (lp + LegOff.lastRefreshSlot) = curSlot ∧
      (∃ m ∈ mkt :: trailAccs, m ≠ 0 ∧ accKey s m = readPubkey s (lp + LegOff.market)) ∧
      (∀ m ∈ mkt :: trailAccs, accKey s m = readPubkey s (lp + LegOff.market) → CrossLegFreshAgainstMkt s fData lp m progId curSlot)

def CrossOtherLegsFresh (s : SvmState) (fData slotIdx : Ptr) (mkt : AccountView) (progId curSlot : UInt64) (trailAccs : List AccountView) : Prop :=
  ∀ j : Nat, j < 8 → j ≠ slotIdx.toNat →
    let lp := Program.legPtrAt fData (UInt64.ofNat j)
    s.mem (lp + LegOff.active) ≠ 0 → s.mem (lp + LegOff.side) ≠ SIDE_FLAT →
      s.readU64 (lp + LegOff.lastRefreshSlot) = curSlot ∧
      (∃ m ∈ mkt :: trailAccs, m ≠ 0 ∧ accKey s m = readPubkey s (lp + LegOff.market)) ∧
      (∀ m ∈ mkt :: trailAccs, accKey s m = readPubkey s (lp + LegOff.market) → CrossLegFreshAgainstMkt s fData lp m progId curSlot)

private theorem verifyLegFreshAgainstMkt_cm_succeeds
    (pflData lp : Ptr) (mkt : AccountView) (progId curSlot : UInt64) (s : SvmState)
    (hf : PflPtrValid pflData) (hSp : StackRoom s 24)
    (hLpHi : s.stackSp.toNat ≤ lp.toNat) (hLpNW : lp.toNat + PflOff.legStride.toNat ≤ 2 ^ 64)
    (hFresh : CrossLegFreshAgainstMkt s pflData lp mkt progId curSlot) :
    ∃ s', Program.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot false s = .ok () s' ∧
      StackStep s s' 24 ∧ (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases hFresh with ⟨hBk0, hL⟩ | ⟨hBkNe, hOwn, hLen, hMag, hLt, hLossGt⟩
  · let side := s.mem (lp + LegOff.side); let rawB := s.readU64 (lp + LegOff.rawBasis)
    let adlSide := s.readU64 (AccountView.dataPtr mkt + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
    let markP := s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)
    let mmBps := s.readU64 (AccountView.dataPtr mkt + MktOff.mmBps); let minMm := s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)
    have hOrac : (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) != curSlot || s.mem (lp + LegOff.postOracle) == 1) = true :=
      hL.postOracOk.elim (fun hne => by simp [bne_iff_ne.mpr hne]) (fun hp => by simp [hp])
    obtain ⟨effRaw, s1, hmd, hEffNat, hsp1, hmem1⟩ :=
      Math.mulDiv64_succeeds rawB adlSide ADL_ONE s (by decide) hL.effRawNoOv (by have := hSp.1; omega)
    have hSp1B : s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by
      have := hSp.1; rcases hsp1 with he | he; rw [he]; omega; rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    have hEffEq : effRaw = UInt64.ofNat (rawB.toNat * adlSide.toNat / ADL_ONE.toNat) :=
      UInt64.toNat_inj.mp (by rw [hEffNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hL.effRawNoOv])
    have hNoOv1 := hL.marginNoOv1; have hNoOv2 := hL.marginNoOv2
    dsimp only [side, rawB, adlSide, markP, mmBps] at hNoOv1 hNoOv2 ⊢
    rw [← hEffEq] at hNoOv1 hNoOv2
    -- computeMarginWithFloor preserving stack above s1.stackSp
    obtain ⟨expMm0, s2, hcm, hExpNat, hSp2Lo, hSp2Hi, hFrame2⟩ :
        ∃ r s2, Program.computeMarginWithFloor effRaw markP mmBps minMm s1 = .ok r s2 ∧
          r.toNat = specMarginWithFloor effRaw markP mmBps minMm ∧
          s1.stackSp.toNat - 16 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ s1.stackSp.toNat ∧
          (∀ x : UInt64, s1.stackSp.toNat ≤ x.toNat → s2.mem x = s1.mem x) := by
      unfold Program.computeMarginWithFloor Program.computeMarginReq specMarginWithFloor
      by_cases hz : effRaw == 0
      · simp only [hz, ↓reduceIte, Pure.pure, SolanaM.pure]; exact ⟨0, s1, rfl, rfl, by omega, Nat.le_refl _, fun _ _ => rfl⟩
      · have hzF : (effRaw == 0) = false := Bool.eq_false_iff.mpr hz
        simp only [hzF, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨n1, sa, hmd1, hn1, hspa, hmema⟩ := Math.mulDiv64Ceil_succeeds effRaw markP POS_SCALE s1 (by decide) hNoOv1 (by have := hSp.1; omega)
        have hSaB : s1.stackSp.toNat - 8 ≤ sa.stackSp.toNat ∧ sa.stackSp.toNat ≤ s1.stackSp.toNat := by
          have := hSp.1; rcases hspa with he | he; rw [he]; omega; rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
        obtain ⟨r0, sb, hmd2, hr0, hspb, hmemb⟩ := Math.mulDiv64Ceil_succeeds n1 mmBps BPS_DEN sa (by decide) (by rw [hn1]; exact hNoOv2) (by have := hSp.1; omega)
        have hSbB : s1.stackSp.toNat - 16 ≤ sb.stackSp.toNat ∧ sb.stackSp.toNat ≤ s1.stackSp.toNat := by
          have := hSp.1; rcases hspb with he | he; rw [he]; omega; rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
        refine ⟨if r0 < minMm then minMm else r0, sb, step_ok (step_ok hmd1 hmd2) rfl, ?_, hSbB.1, hSbB.2,
          fun x hx => (hmemb x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))).trans (hmema x (Or.inr (UInt64.le_iff_toNat_le.mpr hx)))⟩
        by_cases hlt : r0 < minMm
        · simp only [hlt, ↓reduceIte]; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; rw [hr0, hn1] at h1; exact (Nat.max_eq_right (Nat.le_of_lt h1)).symm
        · simp only [hlt, ↓reduceIte]; have h1 := Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); rw [hr0, hn1] at h1 ⊢; exact (Nat.max_eq_left h1).symm
    have hFrame : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s2.mem x = s.mem x := fun x hx =>
      (hFrame2 x (by omega)).trans (hmem1 x (Or.inr (UInt64.le_iff_toNat_le.mpr hx)))
    let expMm := if rawB > 0 && expMm0 < minMm then minMm else expMm0
    have hCmNW : (lp + LegOff.cachedMm).toNat + 8 ≤ 2 ^ 64 := by
      have : LegOff.cachedMm.toNat = 72 := rfl; have : PflOff.legStride.toNat = 104 := rfl
      rw [u64_add_toNat_noWrap (by omega)]; omega
    have hExpEq : s2.readU64 (lp + LegOff.cachedMm) = expMm := by
      rw [readU64_of_eqHi hFrame (by have : LegOff.cachedMm.toNat = 72 := rfl; have : PflOff.legStride.toNat = 104 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega) hCmNW]
      apply UInt64.toNat_inj.mp
      have hM := hL.cachedMmMatch; dsimp only [side, rawB, adlSide, markP, mmBps, minMm] at hM ⊢; rw [← hEffEq, ← hExpNat] at hM; rw [hM]; dsimp only [expMm]
      by_cases hC : rawB.toNat > 0 ∧ expMm0.toNat < minMm.toNat
      · have hU : 0 < rawB ∧ expMm0 < minMm := ⟨UInt64.lt_iff_toNat_lt.mpr hC.1, UInt64.lt_iff_toNat_lt.mpr hC.2⟩
        dsimp only [rawB, minMm] at hC hU ⊢; simp [hC, hU]
      · have hU : ¬ (0 < rawB ∧ expMm0 < minMm) := fun ⟨h1, h2⟩ => hC ⟨UInt64.lt_iff_toNat_lt.mp h1, UInt64.lt_iff_toNat_lt.mp h2⟩
        dsimp only [rawB, minMm] at hC hU ⊢; simp [hC, hU]
    refine ⟨s2, ?_, ⟨by omega, by omega⟩, hFrame⟩
    unfold Program.verifyLegFreshAgainstMkt
    refine step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hL.mktOwner, rfl⟩)
      (step_ld64 (step_req (by rw [hL.mktDataLen]; rfl) (step_ld32 (step_req (by rw [hL.mktMagic]; rfl)
      (step_ld8 (step_ld64 (step_ld64 (step_ld8 ?_))))))))
    have hBkT : (s.readU8 (lp + LegOff.bankruptMark) == 0 || false) = true := by
      change (s.mem (lp + LegOff.bankruptMark) == 0 || false) = true; simp [hBk0]
    simp only [hBkT, ↓reduceIte]
    refine step_req (by change (s.mem (lp + LegOff.bankruptMark) == 0) = true; simp [hBk0])
      (step_req (by rw [hL.entryKEq]; exact beq_self_eq_true _)
      (step_ld64 (step_ld8 (step_req hOrac (step_ld64 (step_ld64 (step_ld64 (step_ld64 (step_ld64
      (step_ok hmd (step_ok hcm (step_ld64 ((require_ok_iff ..).mpr ⟨by rw [hExpEq]; exact beq_self_eq_true _, rfl⟩)))))))))))))
  · let side := s.mem (lp + LegOff.side)
    let kSide := s.readU64 (AccountView.dataPtr mkt + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
    let entryK := s.readU64 (lp + LegOff.entryK); let rawB := s.readU64 (lp + LegOff.rawBasis)
    have hGtK : entryK > kSide := UInt64.lt_iff_toNat_lt.mpr hLt
    have hSubK : (entryK - kSide).toNat = entryK.toNat - kSide.toNat := u64_sub_toNat_noWrap (Nat.le_of_lt hLt)
    have hDen : 0 < (POS_SCALE * K_SCALE).toNat := by decide
    have hLossOk : ∃ loss s1, Program.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE) s = .ok loss s1 ∧
        loss.toNat = mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat ∧
        StackStep s s1 8 ∧ (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s1.mem x = s.mem x) := by
      unfold Program.mulDiv64CeilSat
      by_cases hHi : Program.mulHi64 rawB (entryK - kSide) ≥ POS_SCALE * K_SCALE
      · have hHiGe : (POS_SCALE * K_SCALE).toNat ≤ (rawB.toNat * (entryK - kSide).toNat) / 2 ^ 64 := by
          rw [← mulHi64_toNat]; exact UInt64.le_iff_toNat_le.mp hHi
        have hDivGe : 2 ^ 64 ≤ (rawB.toNat * (entryK - kSide).toNat) / (POS_SCALE * K_SCALE).toNat :=
          (Nat.le_div_iff_mul_le hDen).mpr (Nat.le_trans (Nat.mul_le_mul_left _ hHiGe) (Nat.mul_div_le _ _))
        have hCeilGe : 2 ^ 64 ≤ mulDivCeilNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat := by
          rw [← hSubK]; exact Nat.le_trans hDivGe (mulDivNat_le_ceil _ _ _)
        refine ⟨0xFFFFFFFFFFFFFFFF, s, by simp only [hHi, ↓reduceIte]; rfl, ?_, StackStep.refl s 8, fun _ _ => rfl⟩
        unfold mulDivCeilSatNat; rw [show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 from rfl]
        exact (Nat.min_eq_left (Nat.le_trans (by decide : 2 ^ 64 - 1 ≤ 2 ^ 64) hCeilGe)).symm
      · have hHiLt : (rawB.toNat * (entryK - kSide).toNat) / 2 ^ 64 < (POS_SCALE * K_SCALE).toNat := by
          rw [← mulHi64_toNat]; exact Nat.lt_of_not_le fun h => hHi (UInt64.le_iff_toNat_le.mpr h)
        have hMulLt : rawB.toNat * (entryK - kSide).toNat < (POS_SCALE * K_SCALE).toNat * 2 ^ 64 := by
          have := Nat.div_add_mod (rawB.toNat * (entryK - kSide).toNat) (2 ^ 64)
          have := Nat.mod_lt (rawB.toNat * (entryK - kSide).toNat) (by decide : 0 < 2 ^ 64); omega
        have hNoOv : rawB.toNat * (entryK - kSide).toNat / (POS_SCALE * K_SCALE).toNat < 2 ^ 64 := Nat.div_lt_of_lt_mul hMulLt
        obtain ⟨q, s1, hmd, _, hsp1, hmem1⟩ := Math.mulDiv64_succeeds rawB (entryK - kSide) (POS_SCALE * K_SCALE) s (by decide) hNoOv (by have := hSp.1; omega)
        have hSp1B : s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by
          have := hSp.1; rcases hsp1 with he | he; rw [he]; omega; rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
        have hMem1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s1.mem x = s.mem x := fun x hx =>
          hmem1 x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))
        have hOkM : Program.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE) s =
            .ok (if q == 0xFFFFFFFFFFFFFFFF then 0xFFFFFFFFFFFFFFFF else if (rawB ||| entryK - kSide) ≤ 0xFFFFFFFF then (if (rawB * (entryK - kSide)) % (POS_SCALE * K_SCALE) == 0 then q else q + 1) else if q * (POS_SCALE * K_SCALE) == rawB * (entryK - kSide) then q else q + 1) s1 := by
          unfold Program.mulDiv64CeilSat; simp only [hHi, ↓reduceIte]; refine step_ok hmd ?_; split; rfl; split <;> split <;> rfl
        have ⟨hSpec, _, _⟩ := mulDiv64CeilSat_spec rawB (entryK - kSide) (POS_SCALE * K_SCALE) _ s s1 (hSp.mono (by omega)) hDen hOkM
        rw [hSubK] at hSpec
        exact ⟨_, s1, hOkM, hSpec, ⟨hSp1B.1, hSp1B.2⟩, hMem1⟩
    obtain ⟨loss, s1, hMulOk, hLossNat, hSt1, hAbv1⟩ := hLossOk
    dsimp only [rawB, entryK, kSide, side] at hLossNat
    have hPnlEq : s1.readU64 (lp + LegOff.posPnl) = s.readU64 (lp + LegOff.posPnl) :=
      readU64_of_eqHi hAbv1 (by have : LegOff.posPnl.toNat = 64 := rfl; have : PflOff.legStride.toNat = 104 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega)
        (by have : LegOff.posPnl.toNat = 64 := rfl; have : PflOff.legStride.toNat = 104 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega)
    have hCapEq : s1.readU64 (pflData + PflOff.capital) = s.readU64 (pflData + PflOff.capital) :=
      readU64_of_eqHi hAbv1 (by have := hf.1; have := hf.2; have := hSp.2; rw [(hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).1]; omega)
        (hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
    have hLkEq : s1.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
      readU64_of_eqHi hAbv1 (by have : LegOff.lockedMm.toNat = 96 := rfl; have : PflOff.legStride.toNat = 104 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega)
        (by have : LegOff.lockedMm.toNat = 96 := rfl; have : PflOff.legStride.toNat = 104 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega)
    have hOv1 : (s.readU64 (lp + LegOff.posPnl)).toNat + (s.readU64 (pflData + PflOff.capital)).toNat < 2 ^ 64 := by
      have := loss.toNat_lt; omega
    have hOv2 : (s.readU64 (lp + LegOff.posPnl) + s.readU64 (pflData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat < 2 ^ 64 := by
      rw [u64_add_toNat_noWrap hOv1]; have := loss.toNat_lt; omega
    have hGtL : loss > s.readU64 (lp + LegOff.posPnl) + s.readU64 (pflData + PflOff.capital) + s.readU64 (lp + LegOff.lockedMm) :=
      UInt64.lt_iff_toNat_lt.mpr (by rw [u64_add_toNat_noWrap hOv2, u64_add_toNat_noWrap hOv1]; omega)
    have hBkF : (s.readU8 (lp + LegOff.bankruptMark) == 0 || false) = false := by
      change (s.mem (lp + LegOff.bankruptMark) == 0 || false) = false; simp only [Bool.or_false, beq_eq_false_iff_ne]; exact hBkNe
    refine ⟨s1, ?_, ⟨by have := hSt1.1; omega, hSt1.2⟩, hAbv1⟩
    unfold Program.verifyLegFreshAgainstMkt
    refine step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩)
      (step_ld64 (step_req (by rw [hLen]; rfl) (step_ld32 (step_req (by rw [hMag]; rfl)
      (step_ld8 (step_ld64 (step_ld64 (step_ld8 ?_))))))))
    simp only [hBkF, Bool.false_eq_true, ↓reduceIte]
    refine step_req (decide_eq_true hGtK) (step_ld64 (step_ok hMulOk (step_ld64 (step_ld64 ?_))))
    rw [hPnlEq, hCapEq]
    refine step_ok ((checkedAdd64_ok_iff ..).mpr ⟨hOv1, rfl, u64_add_toNat_noWrap hOv1, rfl⟩) (step_ld64 ?_)
    rw [hLkEq]
    exact step_ok ((checkedAdd64_ok_iff ..).mpr ⟨hOv2, rfl, u64_add_toNat_noWrap hOv2, rfl⟩)
      ((require_ok_iff ..).mpr ⟨by simp [hGtL], rfl⟩)

private theorem findMktInArrLoop_one_cm (mktArr mkt lpKey : Ptr) (s : SvmState)
    (hLoad : s.readU64 (mktArr + 0) = mkt) :
    Program.findMktInArrLoop mktArr lpKey 0 1 s = .ok (if accKey s mkt == readPubkey s lpKey then mkt else 0) s := by
  unfold Program.findMktInArrLoop
  have h01 : (0 : UInt64) < 1 := by decide
  have h11 : ¬ ((0 : UInt64) + 1 < 1) := by decide
  simp only [h01, ↓reduceDIte, show (0 : UInt64) * 8 = 0 from rfl]
  refine step_ld64 ?_; rw [hLoad]
  by_cases hEq : accKey s mkt = readPubkey s lpKey
  · simp only [beq_iff_eq.mpr hEq, ↓reduceIte]; exact step_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hEq).symm, rfl⟩) rfl
  · have hEqF : (accKey s mkt == readPubkey s lpKey) = false := beq_false_of_ne hEq
    simp only [hEqF, Bool.false_eq_true, ↓reduceIte]
    refine step_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false hEq).symm, rfl⟩) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]; unfold Program.findMktInArrLoop; simp only [h11, ↓reduceDIte]; rfl

private theorem findMktInTrailLoop_cm_succeeds (s : SvmState) (start lpKey : Ptr) (trailAccs : List AccountView)
    (hChain : Liveness.TrailAccChain s start trailAccs) (hLenLt : trailAccs.length < 2 ^ 64)
    (hEx : ∃ m ∈ trailAccs, accKey s m = readPubkey s lpKey) (hAllNe0 : ∀ m ∈ trailAccs, m ≠ 0) :
    ∃ m ∈ trailAccs, m ≠ 0 ∧ accKey s m = readPubkey s lpKey ∧
      Program.findMktInTrailLoop start lpKey (UInt64.ofNat trailAccs.length) s = .ok m s := by
  induction hChain with
  | nil _ => rcases hEx with ⟨_, hm, _⟩; cases hm
  | cons a nxt rest hNonDup hNext _ ih =>
    have hLenRest : rest.length < 2 ^ 64 := by simp only [List.length_cons] at hLenLt; omega
    have hRemNat : (UInt64.ofNat (a :: rest).length).toNat = rest.length + 1 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt]; rfl
    have hRemGt0 : UInt64.ofNat (a :: rest).length > 0 := UInt64.lt_iff_toNat_lt.mpr (by rw [hRemNat]; change 0 < rest.length + 1; omega)
    have hSub1 : UInt64.ofNat (a :: rest).length - 1 = UInt64.ofNat rest.length := UInt64.toNat_inj.mp (by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [u64_sub_toNat_noWrap (by rw [hRemNat, h1]; omega), hRemNat, h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenRest]; omega)
    have hNd : (s.readU8 a == ABI.nonDupMarker) = true := by change (s.mem a == ABI.nonDupMarker) = true; rw [hNonDup]; rfl
    by_cases hEq : accKey s a = readPubkey s lpKey
    · refine ⟨a, List.mem_cons_self .., hAllNe0 a (List.mem_cons_self ..), hEq, ?_⟩
      unfold Program.findMktInTrailLoop; simp only [hRemGt0, ↓reduceDIte]
      exact step_ok ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) (by simp only [hNd, ↓reduceIte]; exact step_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hEq).symm, rfl⟩) rfl)
    · have hExRest : ∃ m ∈ rest, accKey s m = readPubkey s lpKey := by
        rcases hEx with ⟨m, hm, hmk⟩; rcases List.mem_cons.mp hm with rfl | hm'; exact absurd hmk hEq; exact ⟨m, hm', hmk⟩
      obtain ⟨m, hm, hmNe0, hmk, hRec⟩ := ih hLenRest hExRest (fun x hx => hAllNe0 x (List.mem_cons_of_mem a hx))
      refine ⟨m, List.mem_cons_of_mem a hm, hmNe0, hmk, ?_⟩
      unfold Program.findMktInTrailLoop; simp only [hRemGt0, ↓reduceDIte]
      exact step_ok ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) (by
        simp only [hNd, ↓reduceIte]; exact step_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false hEq).symm, rfl⟩)
          (by simp only [Bool.false_eq_true, ↓reduceIte]; exact step_ok hNext (by rw [hSub1]; exact hRec)))

private theorem crossLegFreshAgainstMkt_of_memEqHi {s1 s2 : SvmState} {fData lp : Ptr} {mkt : AccountView} {progId curSlot : UInt64}
    (hF : CrossLegFreshAgainstMkt s1 fData lp mkt progId curSlot)
    (hf : PflPtrValid fData) (hLpHi : STACK_MEM_HI.toNat ≤ lp.toNat) (hLpNW : lp.toNat + PflOff.legStride.toNat ≤ 2 ^ 64)
    (hMktHi : STACK_MEM_HI.toNat ≤ mkt.toNat) (hMktNW : mkt.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64)
    (hPidHi : STACK_MEM_HI.toNat ≤ progId.toNat) (hPidNW : progId.toNat + 32 ≤ 2 ^ 64)
    (hEq : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s1.mem x) :
    CrossLegFreshAgainstMkt s2 fData lp mkt progId curSlot := by
  have hLS : PflOff.legStride.toNat = 104 := rfl; have hMS : MktOff.size.toNat = 464 := rfl
  have hMD := dataPtr_toNat_of_lt (a := mkt) (by omega)
  have hU64 : ∀ (b off : UInt64), STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + off.toNat + 8 ≤ 2 ^ 64 → s2.readU64 (b + off) = s1.readU64 (b + off) :=
    fun b off hb hnw => readU64_of_eqHi hEq (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hU8 : ∀ (b off : UInt64), STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + off.toNat < 2 ^ 64 → s2.mem (b + off) = s1.mem (b + off) :=
    fun b off hb hnw => hEq (b + off) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hSide := hU8 lp LegOff.side hLpHi (by have : LegOff.side.toNat = 1 := rfl; omega)
  have hOwnEq : accOwner s1 mkt = readPubkey s1 progId → accOwner s2 mkt = readPubkey s2 progId := fun h => by
    unfold accOwner
    rw [readPubkey_eq_of_memEqRange (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (fun x hx => hEq x (by have := hx.1; rw [ownerPtr_toNat_of_lt (by omega)] at this; omega)),
        readPubkey_eq_of_memEqRange hPidNW (fun x hx => hEq x (Nat.le_trans hPidHi hx.1))]
    exact h
  have hLenEq : s1.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size → s2.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size := fun h =>
    (hU64 mkt ABI.accDataLenOffset hMktHi (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans h
  have hMagEq : s1.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET → s2.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET := fun h =>
    (readU32_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by have : MktOff.magic.toNat = 0 := rfl; omega)]; have : MktOff.magic.toNat = 0 := rfl; omega)
      (fun x hx => hEq x (by have := hx.1; rw [u64_add_toNat_noWrap (by have : MktOff.magic.toNat = 0 := rfl; omega)] at this; omega))).trans h
  have hKOff : (if s1.mem (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort).toNat + 8 ≤ 464 := by split <;> decide
  have hAOff : (if s1.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort).toNat + 8 ≤ 464 := by split <;> decide
  have hRawB := hU64 lp LegOff.rawBasis hLpHi (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega)
  have hEK := hU64 lp LegOff.entryK hLpHi (by have : LegOff.entryK.toNat + 8 ≤ 104 := (by decide); omega)
  have hKS := hU64 (AccountView.dataPtr mkt) (if s1.mem (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) (by omega) (by omega)
  rcases hF with ⟨hBk0, hL⟩ | ⟨hBkNe, hOw, hLn, hMg, hLt, hLg⟩
  · refine Or.inl ⟨(hU8 lp LegOff.bankruptMark hLpHi (by have : LegOff.bankruptMark.toNat < 104 := (by decide); omega)).trans hBk0,
      { mktOwner := hOwnEq hL.mktOwner, mktDataLen := hLenEq hL.mktDataLen, mktMagic := hMagEq hL.mktMagic
        notBankrupt := (hU8 lp LegOff.bankruptMark hLpHi (by have : LegOff.bankruptMark.toNat < 104 := (by decide); omega)).trans hL.notBankrupt
        entryKEq := by dsimp only; rw [hSide, hEK, hKS]; exact hL.entryKEq
        postOracOk := by rw [hU64 (AccountView.dataPtr mkt) MktOff.lastOracleSlot (by omega) (by have : MktOff.lastOracleSlot.toNat + 8 ≤ 464 := (by decide); omega), hU8 lp LegOff.postOracle hLpHi (by have : LegOff.postOracle.toNat < 104 := (by decide); omega)]; exact hL.postOracOk
        effRawNoOv := by dsimp only; rw [hSide, hRawB, hU64 (AccountView.dataPtr mkt) _ (by omega) (by omega)]; exact hL.effRawNoOv
        marginNoOv1 := by dsimp only; rw [hSide, hRawB, hU64 (AccountView.dataPtr mkt) _ (by omega) (by omega), hU64 (AccountView.dataPtr mkt) MktOff.markPrice (by omega) (by have : MktOff.markPrice.toNat + 8 ≤ 464 := (by decide); omega)]; exact hL.marginNoOv1
        marginNoOv2 := by dsimp only; rw [hSide, hRawB, hU64 (AccountView.dataPtr mkt) _ (by omega) (by omega), hU64 (AccountView.dataPtr mkt) MktOff.markPrice (by omega) (by have : MktOff.markPrice.toNat + 8 ≤ 464 := (by decide); omega), hU64 (AccountView.dataPtr mkt) MktOff.mmBps (by omega) (by have : MktOff.mmBps.toNat + 8 ≤ 464 := (by decide); omega)]; exact hL.marginNoOv2
        cachedMmMatch := by dsimp only; rw [hSide, hRawB, hU64 (AccountView.dataPtr mkt) _ (by omega) (by omega), hU64 (AccountView.dataPtr mkt) MktOff.markPrice (by omega) (by have : MktOff.markPrice.toNat + 8 ≤ 464 := (by decide); omega), hU64 (AccountView.dataPtr mkt) MktOff.mmBps (by omega) (by have : MktOff.mmBps.toNat + 8 ≤ 464 := (by decide); omega), hU64 (AccountView.dataPtr mkt) MktOff.minMm (by omega) (by have : MktOff.minMm.toNat + 8 ≤ 464 := (by decide); omega), hU64 lp LegOff.cachedMm hLpHi (by have : LegOff.cachedMm.toNat + 8 ≤ 104 := (by decide); omega)]; exact hL.cachedMmMatch }⟩
  · refine Or.inr ⟨by rw [hU8 lp LegOff.bankruptMark hLpHi (by have : LegOff.bankruptMark.toNat < 104 := (by decide); omega)]; exact hBkNe,
      hOwnEq hOw, hLenEq hLn, hMagEq hMg, ?_, ?_⟩
    · rw [hSide, hKS, hEK]; exact hLt
    · rw [hSide, hKS, hEK, hRawB,
        hU64 lp LegOff.posPnl hLpHi (by have : LegOff.posPnl.toNat + 8 ≤ 104 := (by decide); omega),
        hU64 fData PflOff.capital hf.1 (by have := hf.2; have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); have : PflOff.size.toNat = 976 := rfl; omega),
        hU64 lp LegOff.lockedMm hLpHi (by have : LegOff.lockedMm.toNat + 8 ≤ 104 := (by decide); omega)]
      exact hLg

private theorem trailAccChain_of_memEqHi_cm {s1 s2 : SvmState} {start : Ptr} {accs : List AccountView}
    (hChain : Liveness.TrailAccChain s1 start accs) (hAllHi : ∀ a ∈ accs, STACK_MEM_HI.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64)
    (hEq : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s1.mem x) : Liveness.TrailAccChain s2 start accs := by
  induction hChain with
  | nil p => exact .nil p
  | cons a nxt rest hND hNext _ ih =>
    have ha := hAllHi a (List.mem_cons_self ..); have c80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hNext2 : AccountView.nextCursor a s2 = .ok nxt s2 := by
      rw [nextCursor_ok_iff] at hNext ⊢; refine ⟨rfl, ?_⟩
      rw [show s2.readU8 a = s1.readU8 a from hEq a ha.1,
          readU64_of_eqHi hEq (by rw [u64_add_toNat_noWrap (by omega), c80]; omega) (by rw [u64_add_toNat_noWrap (by omega), c80]; omega)]
      exact hNext.2
    exact .cons a nxt rest ((hEq a ha.1).trans hND) hNext2 (ih fun x hx => hAllHi x (List.mem_cons_of_mem a hx))

private theorem checkAllLegsFreshLoop_cm_succeeds
    (fData freshCtx curSlot progId mktArr ts : UInt64) (mkt : AccountView) (trailAccs : List AccountView)
    (hf : PflPtrValid fData) (hCtxNe : freshCtx ≠ 0) (hCtxHi : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hMAHi : freshCtx.toNat + 40 ≤ mktArr.toNat) (hMANW : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat)
    (hPidHi : STACK_MEM_HI.toNat ≤ progId.toNat) (hPidNW : progId.toNat + 32 ≤ 2 ^ 64)
    (hMktHi : STACK_MEM_HI.toNat ≤ mkt.toNat) (hMktNW : mkt.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64) (hMktNe0 : mkt ≠ 0)
    (hTrHi : ∀ m ∈ trailAccs, STACK_MEM_HI.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 ∧ m ≠ 0)
    (hTrLen : trailAccs.length < 2 ^ 64) :
    ∀ k (idx : UInt64) (s : SvmState),
      idx.toNat ≤ 8 → 8 - idx.toNat = k →
      s.stackSp.toNat ≤ freshCtx.toNat → k * 24 ≤ s.stackSp.toNat →
      s.readU64 (freshCtx + 0) = progId → s.readU64 (freshCtx + 8) = mktArr →
      s.readU64 (freshCtx + 16) = 1 → s.readU64 (freshCtx + 24) = ts →
      s.readU64 (freshCtx + 32) = UInt64.ofNat trailAccs.length → s.readU64 (mktArr + 0) = mkt →
      Liveness.TrailAccChain s ts trailAccs → CrossLegsFresh s fData mkt progId curSlot trailAccs →
      ∃ s', Program.checkAllLegsFreshLoop fData freshCtx curSlot idx false s = .ok () s' ∧
        s.stackSp.toNat - k * 24 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
        (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  intro k; induction k with
  | zero =>
    intro idx s hle hk _ _ _ _ _ _ _ _ _ _
    have hGe : idx ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by change 8 ≤ idx.toNat; omega)
    exact ⟨s, by unfold Program.checkAllLegsFreshLoop; simp only [hGe, ↓reduceDIte]; rfl, by omega, Nat.le_refl _, fun _ _ => rfl⟩
  | succ k ih =>
    intro idx s hle hk hSpCtx hSpRoom hC0 hC8 hC16 hC24 hC32 hMA0 hChain hFresh
    have hLt8 : idx.toNat < 8 := by omega
    have hGeF : ¬ (idx ≥ MAX_LEGS) := fun h => by have := UInt64.le_iff_toNat_le.mp h; change 8 ≤ idx.toNat at this; omega
    have hI1 : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_noWrap (by change idx.toNat + 1 < _; omega)
    have hLpV := legPtrAt_spanValid hf (UInt64.lt_iff_toNat_lt.mpr (by change idx.toNat < 8; exact hLt8) : idx < 8)
    have hIdxEq : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
    have hCtxR : ∀ (o : UInt64) {s1 : SvmState}, (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s1.mem x = s.mem x) →
        o.toNat + 8 ≤ 40 → s1.readU64 (freshCtx + o) = s.readU64 (freshCtx + o) := fun o s1 hEq ho =>
      readU64_of_eqHi hEq (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
    by_cases hOpen : s.mem (Program.legPtrAt fData idx + LegOff.active) ≠ 0 ∧ s.mem (Program.legPtrAt fData idx + LegOff.side) ≠ SIDE_FLAT
    · obtain ⟨hRS, ⟨m0, hm0, _, hm0K⟩, hAllM⟩ := hFresh idx.toNat hLt8 (by rw [hIdxEq]; exact hOpen.1) (by rw [hIdxEq]; exact hOpen.2)
      rw [hIdxEq] at hRS hm0K hAllM
      let lp := Program.legPtrAt fData idx; let lpKey := lp + LegOff.market
      have hArr := findMktInArrLoop_one_cm mktArr mkt lpKey s hMA0
      have hVrf : ∃ s1, Program.verifyLegMktFresh fData lp freshCtx curSlot false s = .ok () s1 ∧
          s.stackSp.toNat - 24 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat ∧
          (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s1.mem x = s.mem x) := by
        by_cases hMktHit : accKey s mkt = readPubkey s lpKey
        · have hHitB : (accKey s mkt == readPubkey s lpKey) = true := beq_iff_eq.mpr hMktHit
          have hNe0 : (mkt != 0) = true := bne_iff_ne.mpr hMktNe0
          obtain ⟨s1, hVOk, hSt1, hEq1⟩ := verifyLegFreshAgainstMkt_cm_succeeds fData lp mkt progId curSlot s hf
            ⟨by omega, Nat.le_trans hSpCtx (by omega)⟩ (Nat.le_trans hSpCtx (Nat.le_trans (by omega) hLpV.1)) (Nat.le_of_lt hLpV.2)
            (hAllM mkt (List.mem_cons_self ..) hMktHit)
          refine ⟨s1, ?_, hSt1.1, hSt1.2, hEq1⟩
          unfold Program.verifyLegMktFresh
          refine step_ld64 (step_ld64 (step_ld64 (step_ld64 (step_ld64 ?_))))
          rw [hC0, hC8, hC16, hC24, hC32]
          simp only [show (1 : UInt64) > 0 from by decide, ↓reduceIte]
          refine step_ok (by rw [hArr, hHitB]) ?_
          simp only [hNe0, ↓reduceIte]
          exact step_ok (show (pure mkt : SolanaM AccountView) s = .ok mkt s from rfl) (step_req hNe0 hVOk)
        · have hHitF : (accKey s mkt == readPubkey s lpKey) = false := beq_false_of_ne hMktHit
          have hExTr : ∃ m ∈ trailAccs, accKey s m = readPubkey s lpKey := by
            rcases List.mem_cons.mp hm0 with rfl | hmTr; exact absurd hm0K hMktHit; exact ⟨m0, hmTr, hm0K⟩
          have hTrNe : trailAccs ≠ [] := by intro he; rw [he] at hExTr; rcases hExTr with ⟨_, hm, _⟩; cases hm
          have hTcGt0 : UInt64.ofNat trailAccs.length > 0 := UInt64.lt_iff_toNat_lt.mpr (by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hTrLen]; cases trailAccs; exact absurd rfl hTrNe; simp)
          obtain ⟨mF, hmF, hmFNe0, hmFK, hTrOk⟩ := findMktInTrailLoop_cm_succeeds s ts lpKey trailAccs hChain hTrLen hExTr (fun m hm => (hTrHi m hm).2.2)
          have hNe0 : (mF != 0) = true := bne_iff_ne.mpr hmFNe0
          obtain ⟨s1, hVOk, hSt1, hEq1⟩ := verifyLegFreshAgainstMkt_cm_succeeds fData lp mF progId curSlot s hf
            ⟨by omega, Nat.le_trans hSpCtx (by omega)⟩ (Nat.le_trans hSpCtx (Nat.le_trans (by omega) hLpV.1)) (Nat.le_of_lt hLpV.2)
            (hAllM mF (List.mem_cons_of_mem _ hmF) hmFK)
          refine ⟨s1, ?_, hSt1.1, hSt1.2, hEq1⟩
          unfold Program.verifyLegMktFresh
          refine step_ld64 (step_ld64 (step_ld64 (step_ld64 (step_ld64 ?_))))
          rw [hC0, hC8, hC16, hC24, hC32]
          simp only [show (1 : UInt64) > 0 from by decide, ↓reduceIte]
          refine step_ok (by rw [hArr, hHitF]) ?_
          simp only [show ((0 : UInt64) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hTcGt0]
          exact step_ok hTrOk (step_req hNe0 hVOk)
      obtain ⟨s1, hVrfOk, hSt1Lo, hSt1Hi, hEq1⟩ := hVrf
      have hEq1Hi : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x := fun x hx =>
        hEq1 x (Nat.le_trans hSpCtx (by omega))
      have hFresh1 : CrossLegsFresh s1 fData mkt progId curSlot trailAccs := fun j hj hA1 hS1 => by
        have hLpJ := legPtrAt_spanValid hf (UInt64.lt_iff_toNat_lt.mpr (by change (UInt64.ofNat j).toNat < 8; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj) : UInt64.ofNat j < 8)
        have hAJ : s.mem (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) ≠ 0 := by
          have := hEq1Hi (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active)
            (by rw [(hLpJ.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).1]; have := hLpJ.1; omega)
          rw [this] at hA1; exact hA1
        have hSJ : s.mem (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.side) ≠ SIDE_FLAT := by
          have := hEq1Hi (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.side)
            (by rw [(hLpJ.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1]; have := hLpJ.1; omega)
          rw [this] at hS1; exact hS1
        obtain ⟨hRSj, ⟨mj, hmj, hmj0, hmjK⟩, hAllJ⟩ := hFresh j hj hAJ hSJ
        have hMktNWj : (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.market).toNat + 32 ≤ 2 ^ 64 := by
          have := hLpJ.2; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl
          rw [(hLpJ.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).1]; omega
        have hMktEqj : readPubkey s1 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.market) = readPubkey s (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.market) :=
          readPubkey_eq_of_memEqRange hMktNWj fun x hx => hEq1Hi x (Nat.le_trans (by rw [(hLpJ.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).1]; have := hLpJ.1; omega) hx.1)
        have hAccK : ∀ m ∈ mkt :: trailAccs, accKey s1 m = accKey s m := fun m hm => by
          have hB : STACK_MEM_HI.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 := by
            rcases List.mem_cons.mp hm with rfl | hm'; exact ⟨hMktHi, hMktNW⟩; exact ⟨(hTrHi m hm').1, (hTrHi m hm').2.1⟩
          exact readPubkey_eq_of_memEqRange (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx =>
            hEq1Hi x (by have := hx.1; rw [keyPtr_toNat_of_lt (by omega)] at this; omega)
        refine ⟨(readU64_of_eqHi hEq1Hi (by rw [(hLpJ.off_noWrap (off := LegOff.lastRefreshSlot) (w := 8) (by decide) (by decide)).1]; have := hLpJ.1; omega)
            (hLpJ.off_noWrap (off := LegOff.lastRefreshSlot) (w := 8) (by decide) (by decide)).2.1).trans hRSj,
          ⟨mj, hmj, hmj0, by rw [hAccK mj hmj, hMktEqj]; exact hmjK⟩, fun m hm hEqK => ?_⟩
        have hB : STACK_MEM_HI.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 := by
          rcases List.mem_cons.mp hm with rfl | hm'; exact ⟨hMktHi, hMktNW⟩; exact ⟨(hTrHi m hm').1, (hTrHi m hm').2.1⟩
        rw [hAccK m hm, hMktEqj] at hEqK
        exact crossLegFreshAgainstMkt_of_memEqHi (hAllJ m hm hEqK) hf hLpJ.1 (Nat.le_of_lt hLpJ.2) hB.1 hB.2 hPidHi hPidNW hEq1Hi
      obtain ⟨s', hRec, hSt2Lo, hSt2Hi, hEq2⟩ := ih (idx + 1) s1 (by omega) (by omega) (by omega) (by omega)
        ((hCtxR 0 hEq1 (by decide)).trans hC0) ((hCtxR 8 hEq1 (by decide)).trans hC8)
        ((hCtxR 16 hEq1 (by decide)).trans hC16) ((hCtxR 24 hEq1 (by decide)).trans hC24)
        ((hCtxR 32 hEq1 (by decide)).trans hC32)
        ((readU64_of_eqHi hEq1 (by rw [u64_add_0]; omega) (by rw [u64_add_0]; omega)).trans hMA0)
        (trailAccChain_of_memEqHi_cm hChain (fun m hm => ⟨(hTrHi m hm).1, by have := (hTrHi m hm).2.1; have : MktOff.size.toNat = 464 := rfl; omega⟩) hEq1Hi)
        hFresh1
      refine ⟨s', ?_, by omega, by omega, fun x hx => (hEq2 x (by omega)).trans (hEq1 x hx)⟩
      unfold Program.checkAllLegsFreshLoop; simp only [hGeF, ↓reduceDIte]
      have hActT : (s.readU8 (Program.legPtrAt fData idx + LegOff.active) != 0) = true := bne_iff_ne.mpr hOpen.1
      have hSideT : (s.readU8 (Program.legPtrAt fData idx + LegOff.side) != SIDE_FLAT) = true := bne_iff_ne.mpr hOpen.2
      refine step_ld8 ?_; simp only [hActT, ↓reduceIte]
      refine step_ld8 ?_; simp only [hSideT, ↓reduceIte]
      refine step_ld64 (step_req (beq_iff_eq.mpr hRS) ?_)
      simp only [show (freshCtx != 0) = true from bne_iff_ne.mpr hCtxNe, ↓reduceIte]
      exact step_ok hVrfOk hRec
    · obtain ⟨s', hRec, hStLo, hStHi, hEq⟩ := ih (idx + 1) s (by omega) (by omega) hSpCtx (by omega) hC0 hC8 hC16 hC24 hC32 hMA0 hChain hFresh
      refine ⟨s', ?_, by omega, hStHi, hEq⟩
      unfold Program.checkAllLegsFreshLoop; simp only [hGeF, ↓reduceDIte]
      refine step_ld8 ?_
      by_cases hA : s.mem (Program.legPtrAt fData idx + LegOff.active) = 0
      · simp only [show (s.readU8 (Program.legPtrAt fData idx + LegOff.active) != 0) = false from by change (s.mem _ != 0) = false; rw [hA]; rfl, Bool.false_eq_true, ↓reduceIte]
        exact hRec
      · have hS : s.mem (Program.legPtrAt fData idx + LegOff.side) = SIDE_FLAT := by
          exact Classical.byContradiction fun hn => hOpen ⟨hA, hn⟩
        simp only [show (s.readU8 (Program.legPtrAt fData idx + LegOff.active) != 0) = true from bne_iff_ne.mpr hA, ↓reduceIte]
        refine step_ld8 ?_
        simp only [show (s.readU8 (Program.legPtrAt fData idx + LegOff.side) != SIDE_FLAT) = false from by change (s.mem _ != SIDE_FLAT) = false; rw [hS]; rfl, Bool.false_eq_true, ↓reduceIte]
        exact hRec

/-! ### Section 3: Cross-Margin `Op 13` Trailing Execution & `Op 10` (`probeBankrupt`) -/

private theorem freeLegIfEmpty_total_cm {fData slotIdx : UInt64} {s : SvmState}
    (hf : PflPtrValid fData) (hSlot : slotIdx.toNat < 8) :
    let lp := Program.legPtrAt fData slotIdx
    ∃ s', Program.freeLegIfEmpty fData slotIdx s = .ok () s' ∧
      (∀ x, ¬ inSpan lp PflOff.legStride x → s'.mem x = s.mem x) ∧
      (∀ x, ¬ CrossClearPflW fData slotIdx x → s'.mem x = s.mem x) ∧
      (s' = s ∨ (s.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ s.readU64 (lp + LegOff.rawBasis) = 0 ∧ s'.readU8 (lp + LegOff.active) = 0)) ∧
      (s.readU8 (lp + LegOff.active) ≠ 0 →
        (if s'.readU8 (lp + LegOff.active) = 0 then 0 else (s'.readU64 (lp + LegOff.posPnl)).toNat) = (s.readU64 (lp + LegOff.posPnl)).toNat) := by
  have hZ : ∀ k base off nWords st, nWords.toNat = k →
      base.toNat + off.toNat + 8 * k < 2 ^ 64 →
      ∃ st', Program.zeroWordsLoop base off nWords st = .ok () st' := by
    intro k; induction k with
    | zero =>
      intro base off nWords st hn _
      have hz : nWords = 0 := UInt64.toNat_inj.mp hn
      subst hz; unfold Program.zeroWordsLoop; simp only [beq_self_eq_true, ↓reduceDIte]; exact ⟨st, rfl⟩
    | succ k ih =>
      intro base off nWords st hn hNW
      have h1 : (1 : UInt64).toNat = 1 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
      have hne : (nWords == 0) = false := beq_eq_false_iff_ne.mpr fun hz => by subst hz; simp at hn
      have hSub : (nWords - 1).toNat = k := by rw [u64_sub_toNat_noWrap (by omega), hn, h1]; omega
      have hOff8 : (off + 8).toNat = off.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
      obtain ⟨s2, hRec⟩ := ih base (off + 8) (nWords - 1) (st.writeU64 (base + off) 0) hSub (by omega)
      exact ⟨s2, by unfold Program.zeroWordsLoop; simp only [hne, Bool.false_eq_true, ↓reduceDIte]; exact step_st64 hRec⟩
  have hLpV := legPtrAt_spanValid hf hSlot
  have hStrP : PflOff.legStride.toNat = 104 := rfl
  have hCall : ∃ s', Program.freeLegIfEmpty fData slotIdx s = .ok () s' := by
    unfold Program.freeLegIfEmpty
    by_cases hAct : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0) = true
    · by_cases hEmp : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT &&
                       s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 &&
                       s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 &&
                       s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = true
      · obtain ⟨s1, hZ1⟩ := hZ 13 (Program.legPtrAt fData slotIdx) 0 (PflOff.legStride >>> 3) s
          (by decide) (by have := hLpV.2; rw [show (0 : UInt64).toNat = 0 from rfl, hStrP] at *; omega)
        exact ⟨s1, step_ld8 (by simp only [hAct, ↓reduceIte]; exact step_ld8 (step_ld64 (step_ld64 (step_ld64 (by simp only [hEmp, ↓reduceIte]; exact hZ1)))))⟩
      · have hEmpF := Bool.eq_false_iff.mpr hEmp
        exact ⟨s, step_ld8 (by simp only [hAct, ↓reduceIte]; exact step_ld8 (step_ld64 (step_ld64 (step_ld64 (by simp only [hEmpF, Bool.false_eq_true, ↓reduceIte]; rfl)))))⟩
    · have hActF := Bool.eq_false_iff.mpr hAct
      exact ⟨s, step_ld8 (by simp only [hActF, Bool.false_eq_true, ↓reduceIte]; rfl)⟩
  obtain ⟨s', hOk⟩ := hCall
  obtain ⟨hOut, _⟩ := kernel_freeLegIfEmpty_spec fData slotIdx s s' hf hSlot hOk
  have hSt := kernel_freeLegIfEmpty_state fData slotIdx s s' hf hSlot hOk
  refine ⟨s', hOk, fun x hx => hOut x hx, fun x hx => hOut x (fun h => hx (Or.inr (Or.inr h))), hSt, fun hActNZ => ?_⟩
  rcases hSt with rfl | ⟨_, _, h0⟩
  · simp [hActNZ]
  · simp only [h0, ↓reduceIte]
    have hOk' := hOk; unfold Program.freeLegIfEmpty at hOk'
    have hActT : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0) = true := bne_iff_ne.mpr hActNZ
    have hOk' := bind_loadU8_ok hOk'; simp only [hActT, ↓reduceIte] at hOk'
    have hOk' := bind_loadU8_ok hOk'; have hOk' := bind_loadU64_ok hOk'; have hOk' := bind_loadU64_ok hOk'; have hOk' := bind_loadU64_ok hOk'
    split at hOk'
    · rename_i hEmp
      simp only [Bool.and_eq_true, beq_iff_eq] at hEmp
      have hP0 := hEmp.1.2; rw [hP0]; rfl
    · simp only [pure_ok_iff] at hOk'; rcases hOk' with ⟨_, rfl⟩; exact absurd h0 hActNZ

private theorem deriveAdlU64_cm (oi rawB : UInt64) (s : SvmState)
    (hSp : StackRoom s 8) :
    ∃ adl s', Program.deriveAdlU64 oi rawB s = .ok adl s' ∧
      adl.toNat ≤ ADL_ONE.toNat ∧ StackStep s s' 8 ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  unfold Program.deriveAdlU64
  by_cases hC : (rawB == 0 || decide (oi ≥ rawB)) = true
  · refine ⟨ADL_ONE, s, by simp only [hC, ↓reduceIte]; rfl, Nat.le_refl _, StackStep.refl s 8, fun _ _ => rfl⟩
  · have hCF := Bool.eq_false_iff.mpr hC
    have hRawNe : rawB ≠ 0 := fun h => by rw [h] at hCF; simp at hCF
    have hLt : oi.toNat < rawB.toNat := by
      have hNotGe : ¬ (oi ≥ rawB) := fun hge => by have : decide (oi ≥ rawB) = true := decide_eq_true hge; rw [this] at hCF; simp at hCF
      exact Nat.lt_of_not_ge fun h => hNotGe (UInt64.le_iff_toNat_le.mpr h)
    have hLeOne : ADL_ONE.toNat * oi.toNat / rawB.toNat ≤ ADL_ONE.toNat :=
      MathSpecs.floorMulDiv_le_left ADL_ONE.toNat oi.toNat rawB.toNat (Nat.le_of_lt hLt)
    obtain ⟨adl, s', hMd, hAdlN, hSp', hMem⟩ :=
      Math.mulDiv64_succeeds ADL_ONE oi rawB s hRawNe (Nat.lt_of_le_of_lt hLeOne ADL_ONE.toNat_lt) hSp.1
    exact ⟨adl, s', by simp only [hCF, Bool.false_eq_true, ↓reduceIte]; exact hMd,
      by rw [hAdlN]; exact hLeOne, StackStep.of_mulDiv hSp hSp',
      fun x hx => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSp.2; omega)))⟩

private theorem closeSingleLegSide_winddown_cm
    {mData oiOff rawOff adlOff rawB : UInt64} {s : SvmState}
    (hSp : StackRoom s 16) (hm : MktPtrValid mData)
    (hOiOff : 208 ≤ oiOff.toNat ∧ oiOff.toNat + 8 ≤ 256)
    (hROff : 208 ≤ rawOff.toNat ∧ rawOff.toNat + 8 ≤ 256)
    (hAdlOff : 208 ≤ adlOff.toNat ∧ adlOff.toNat + 8 ≤ 256)
    (hDisjOR : oiOff.toNat + 8 ≤ rawOff.toNat ∨ rawOff.toNat + 8 ≤ oiOff.toNat)
    (hDisjOA : oiOff.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ oiOff.toNat)
    (hDisjRA : rawOff.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ rawOff.toNat)
    (hRawPos : 0 < rawB.toNat)
    (hRawLe : rawB.toNat ≤ (s.readU64 (mData + rawOff)).toNat)
    (hOiLe : (s.readU64 (mData + oiOff)).toNat ≤ (s.readU64 (mData + rawOff)).toNat) :
    let oi0 := s.readU64 (mData + oiOff)
    let r0 := s.readU64 (mData + rawOff)
    let oiRedNat := if oi0.toNat = 0 ∨ r0.toNat = 0 then 0
                    else if rawB.toNat = r0.toNat then oi0.toNat
                    else mulDivNat rawB.toNat oi0.toNat r0.toNat
    ∃ s', Program.closeSingleLegSide mData oiOff rawOff adlOff rawB true s = .ok () s' ∧
      StackStep s s' 16 ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearMktW mData x → s'.mem x = s.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 →
        (o.toNat + 8 ≤ oiOff.toNat ∨ oiOff.toNat + 8 ≤ o.toNat) →
        (o.toNat + 8 ≤ rawOff.toNat ∨ rawOff.toNat + 8 ≤ o.toNat) →
        (o.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ o.toNat) →
        s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
      s'.readU64 (mData + rawOff) = r0 - rawB ∧
      (s'.readU64 (mData + oiOff)).toNat = oi0.toNat - oiRedNat ∧
      (s'.readU64 (mData + oiOff)).toNat ≤ (s'.readU64 (mData + rawOff)).toNat ∧
      (s'.readU64 (mData + adlOff)).toNat ≤ ADL_ONE.toNat ∧
      (rawB = r0 → (s'.readU64 (mData + oiOff)).toNat = 0 ∧ (s'.readU64 (mData + rawOff)).toNat = 0) := by
  intro oi0 r0 oiRedNat
  have hMSz : MktOff.size.toNat = 464 := rfl; have c8 : (8 : UInt64).toNat = 8 := rfl
  have hRPos : 0 < r0.toNat := Nat.lt_of_lt_of_le hRawPos hRawLe
  have hOiRedEqDiv : oiRedNat = (rawB.toNat * oi0.toNat) / r0.toNat := by
    dsimp only [oiRedNat]
    by_cases hZero : oi0.toNat = 0 ∨ r0.toNat = 0
    · simp only [hZero, ↓reduceIte]; rcases hZero with h0 | h0; rw [h0, Nat.mul_zero, Nat.zero_div]; omega
    · simp only [hZero, ↓reduceIte]; by_cases hEq : rawB.toNat = r0.toNat
      · simp only [hEq, ↓reduceIte]; rw [Nat.mul_comm, Nat.mul_div_cancel _ hRPos]
      · simp only [hEq, ↓reduceIte]; rfl
  have hOiRedLe : oiRedNat ≤ oi0.toNat := by rw [hOiRedEqDiv]; exact singleLegClose_cap_le_oi oi0.toNat rawB.toNat r0.toNat hRawLe
  have hOiRedStep : ∃ oiRed s1,
      (if oi0 == 0 || r0 == 0 then pure (0 : UInt64)
       else if rawB == r0 then pure oi0
       else Math.mulDiv64 rawB oi0 r0) s = .ok oiRed s1 ∧
      oiRed.toNat = oiRedNat ∧ StackStep s s1 8 ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x) := by
    by_cases hZ : (oi0 == 0 || r0 == 0) = true
    · have hOi0 : oi0.toNat = 0 := by
        rcases (Bool.or_eq_true _ _).mp hZ with h | h
        · rw [beq_iff_eq.mp h]; rfl
        · have : r0.toNat = 0 := by rw [beq_iff_eq.mp h]; rfl
          omega
      exact ⟨0, s, by simp only [hZ, ↓reduceIte]; rfl, by dsimp only [oiRedNat]; simp [hOi0], StackStep.refl s 8, fun _ _ => rfl⟩
    · have hZF := Bool.eq_false_iff.mpr hZ
      have hRNe : r0 ≠ 0 := fun h => hZ (by simp [h])
      have hNotZ : ¬ (oi0.toNat = 0 ∨ r0.toNat = 0) := fun h => hZ (by
        rcases h with h0 | h0
        · rw [UInt64.toNat_inj.mp (by rw [h0]; rfl : oi0.toNat = (0 : UInt64).toNat)]; simp
        · rw [UInt64.toNat_inj.mp (by rw [h0]; rfl : r0.toNat = (0 : UInt64).toNat)]; simp)
      by_cases hEq : (rawB == r0) = true
      · exact ⟨oi0, s, by simp only [hZF, Bool.false_eq_true, ↓reduceIte, hEq]; rfl,
          by dsimp only [oiRedNat]; simp [hNotZ, congrArg UInt64.toNat (beq_iff_eq.mp hEq)], StackStep.refl s 8, fun _ _ => rfl⟩
      · have hMdLe : (rawB.toNat * oi0.toNat) / r0.toNat ≤ oi0.toNat := singleLegClose_cap_le_oi oi0.toNat rawB.toNat r0.toNat hRawLe
        obtain ⟨oiRed, s1, hMd, hRedN, hSp1, hMem1⟩ := Math.mulDiv64_succeeds rawB oi0 r0 s hRNe (Nat.lt_of_le_of_lt hMdLe oi0.toNat_lt) (hSp.mono (by omega)).1
        exact ⟨oiRed, s1, by simp only [hZF, Bool.false_eq_true, ↓reduceIte, Bool.eq_false_iff.mpr hEq]; exact hMd,
          by rw [hRedN]; exact hOiRedEqDiv.symm, StackStep.of_mulDiv (hSp.mono (by omega)) hSp1,
          fun x hx => hMem1 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSp.2; omega)))⟩
  obtain ⟨oiRed, s1, hOiOk, hOiRedN, hSt1, hAbv1⟩ := hOiRedStep
  let r' := r0 - rawB; let oi' := oi0 - oiRed
  have hR'Nat : r'.toNat = r0.toNat - rawB.toNat := u64_sub_toNat_noWrap hRawLe
  have hOi'Nat : oi'.toNat = oi0.toNat - oiRedNat := by rw [← hOiRedN]; exact u64_sub_toNat_noWrap (by omega)
  have hOiLeR' : oi'.toNat ≤ r'.toNat := by
    rw [hOi'Nat, hR'Nat, hOiRedEqDiv]; exact singleLegClose_oi_le_raw oi0.toNat rawB.toNat r0.toNat hRawPos hRawLe hOiLe
  have hOiRedLeN : oiRed.toNat ≤ oi0.toNat := by omega
  let s3 := s1.writeU64 (mData + oiOff) oi'
  let s4 := s3.writeU64 (mData + rawOff) r'
  obtain ⟨adl, sAd, hAdlOk, hAdlLe, hSt2, hAbv2⟩ := deriveAdlU64_cm oi' r' s4 (hSt1.room_after (need := 8) hSp)
  let s5 := sAd.writeU64 (mData + adlOff) adl
  have hm2 : mData.toNat + 464 < 2 ^ 64 := by have := hm.2; rw [hMSz] at this; exact this
  have hSubR : (checkedSub64 r0 rawB) s = .ok r' s := (checkedSub64_ok_iff ..).mpr ⟨hRawLe, rfl, hR'Nat, rfl⟩
  have hSubOi : (checkedSub64 oi0 oiRed) s1 = .ok oi' s1 := (checkedSub64_ok_iff ..).mpr ⟨hOiRedLeN, rfl, u64_sub_toNat_noWrap hOiRedLeN, rfl⟩
  have hOk : Program.closeSingleLegSide mData oiOff rawOff adlOff rawB true s = .ok () s5 := by
    have hTail : (do storeU64 mData oiOff oi'; storeU64 mData rawOff r'; storeU64 mData adlOff (← Program.deriveAdlU64 oi' r')) s1 = .ok () s5 :=
      step_st64 (step_st64 (step_ok hAdlOk rfl))
    unfold Program.closeSingleLegSide; refine step_ld64 (step_ld64 ?_); simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine step_ok hSubR ?_
    dsimp only [oi0, r0] at hOiOk hSubOi ⊢
    by_cases hZ : (s.readU64 (mData + oiOff) == 0 || s.readU64 (mData + rawOff) == 0) = true
    · simp only [hZ, ↓reduceIte] at hOiOk ⊢; exact step_ok hOiOk (step_ok hSubOi hTail)
    · have hZF := Bool.eq_false_iff.mpr hZ; simp only [hZF, Bool.false_eq_true, ↓reduceIte] at hOiOk ⊢
      by_cases hEq : (rawB == s.readU64 (mData + rawOff)) = true
      · simp only [hEq, ↓reduceIte] at hOiOk ⊢; exact step_ok hOiOk (step_ok hSubOi hTail)
      · have hEqF := Bool.eq_false_iff.mpr hEq; simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at hOiOk ⊢; exact step_ok hOiOk (step_ok hSubOi hTail)
  have hAbvAdl : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sAd.mem x = s4.mem x := fun x hx => hAbv2 x hx
  have hKeep : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ oiOff.toNat ∨ oiOff.toNat + 8 ≤ o.toNat) →
      (o.toNat + 8 ≤ rawOff.toNat ∨ rawOff.toNat + 8 ≤ o.toNat) → (o.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ o.toNat) →
      s5.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho h1 h2 h3 => by
    rw [wr64_disj hm (by omega) ho h3.symm,
        readU64_of_eqHi hAbvAdl (by rw [u64_add_toNat_noWrap (by omega)]; have := hm.1; omega) (hm.off_noWrap ho (by decide)).2.1,
        wr64_disj hm (by omega) ho h2.symm, wr64_disj hm (by omega) ho h1.symm]
    exact readU64_of_eqHi hAbv1 (by rw [u64_add_toNat_noWrap (by omega)]; have := hm.1; omega) (hm.off_noWrap ho (by decide)).2.1
  have h5R : s5.readU64 (mData + rawOff) = r' := by
    rw [wr64_disj hm (by omega) (by omega) hDisjRA.symm,
        readU64_of_eqHi hAbvAdl (by rw [u64_add_toNat_noWrap (by omega)]; have := hm.1; omega) (hm.off_noWrap (by omega) (by decide)).2.1]
    exact SvmState.readU64_writeU64_same s3 _ _
  have h5Oi : s5.readU64 (mData + oiOff) = oi' := by
    rw [wr64_disj hm (by omega) (by omega) hDisjOA.symm,
        readU64_of_eqHi hAbvAdl (by rw [u64_add_toNat_noWrap (by omega)]; have := hm.1; omega) (hm.off_noWrap (by omega) (by decide)).2.1,
        wr64_disj hm (by omega) (by omega) hDisjOR.symm]
    exact SvmState.readU64_writeU64_same s1 _ _
  have h5Adl : s5.readU64 (mData + adlOff) = adl := SvmState.readU64_writeU64_same sAd _ _
  have hOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearMktW mData x → s5.mem x = s.mem x := fun x hx hnm => by
    have h208 : (208 : UInt64).toNat = 208 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl
    have hIn : ∀ off : UInt64, 208 ≤ off.toNat → off.toNat + 8 ≤ 256 → ¬ inSpan (mData + off) 8 x := fun off h1 h2 hi => by
      have ha := hi.1; have hb := hi.2; rw [u64_add_toNat_noWrap (by omega)] at ha hb
      exact hnm (Or.inr (Or.inr (Or.inl ⟨by rw [u64_add_toNat_noWrap (by omega), h208]; omega,
        by rw [u64_add_toNat_noWrap (by omega), h208, h48]; omega⟩)))
    exact (mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by omega) (by decide)).2.1 (hIn adlOff hAdlOff.1 hAdlOff.2)).trans
      ((hAbvAdl x hx).trans
      ((mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by omega) (by decide)).2.1 (hIn rawOff hROff.1 hROff.2)).trans
      ((mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by omega) (by decide)).2.1 (hIn oiOff hOiOff.1 hOiOff.2)).trans (hAbv1 x hx))))
  exact ⟨s5, hOk, hSt1.trans ⟨by have := hSt2.1; change (s1.writeU64 (mData + oiOff) oi').stackSp.toNat - 8 ≤ sAd.stackSp.toNat at this; exact this, by have := hSt2.2; exact this⟩,
    hOut, hKeep, h5R, by rw [h5Oi, hOi'Nat], by rw [h5Oi, h5R]; exact hOiLeR', by rw [h5Adl]; exact hAdlLe,
    fun hEq => by
      have h0 : r'.toNat = 0 := by rw [hR'Nat, hEq, Nat.sub_self]
      have hOi0' : (s5.readU64 (mData + oiOff)).toNat = 0 :=
        Nat.eq_zero_of_le_zero (by have := hOiLeR'; rw [← h5Oi, ← h5R] at this; rw [h5R, h0] at this; exact this)
      exact ⟨hOi0', by rw [h5R]; exact h0⟩⟩

private theorem trailAccChain_of_disj_cm {s1 s2 : SvmState} {start : Ptr} {accs : List AccountView}
    (hChain : Liveness.TrailAccChain s1 start accs)
    (hB : ∀ m ∈ accs, STACK_MEM_HI.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64)
    (hMem : ∀ m ∈ accs, ∀ x, inSpan m (88 + MktOff.size) x → s2.mem x = s1.mem x) :
    Liveness.TrailAccChain s2 start accs := by
  induction hChain with
  | nil p => exact .nil p
  | cons a nxt rest hND hNext _ ih =>
    have ha := hB a (List.mem_cons_self ..); have c80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hMSz : MktOff.size.toNat = 464 := rfl; have h88M : (88 + MktOff.size).toNat = 552 := by decide
    have c8 : (8 : UInt64).toNat = 8 := rfl
    have hIn0 : inSpan a (88 + MktOff.size) a := ⟨Nat.le_refl _, by rw [h88M]; omega⟩
    have hNext2 : AccountView.nextCursor a s2 = .ok nxt s2 := by
      rw [nextCursor_ok_iff] at hNext ⊢; refine ⟨rfl, ?_⟩
      rw [show s2.readU8 a = s1.readU8 a from hMem a (List.mem_cons_self ..) a hIn0,
          readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega), c80]; omega)
            (fun x hx => hMem a (List.mem_cons_self ..) x ⟨by have := hx.1; rw [u64_add_toNat_noWrap (by omega), c80] at this; omega,
              by have := hx.2; rw [u64_add_toNat_noWrap (by omega), c80] at this; rw [h88M, c8] at *; omega⟩)]
      exact hNext.2
    exact .cons a nxt rest ((hMem a (List.mem_cons_self ..) a hIn0).trans hND) hNext2
      (ih (fun x hx => hB x (List.mem_cons_of_mem a hx)) (fun x hx => hMem x (List.mem_cons_of_mem a hx)))

private theorem crossLegFreshAgainstMkt_of_fieldEq_cm {s1 s2 : SvmState} {fData lp : Ptr} {mkt : AccountView} {progId curSlot : UInt64}
    (hF : CrossLegFreshAgainstMkt s1 fData lp mkt progId curSlot)
    (hOwn : accOwner s2 mkt = readPubkey s2 progId)
    (hLen : s2.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMag : s2.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET)
    (hL8 : s2.mem (lp + LegOff.side) = s1.mem (lp + LegOff.side) ∧
           s2.mem (lp + LegOff.bankruptMark) = s1.mem (lp + LegOff.bankruptMark) ∧
           s2.mem (lp + LegOff.postOracle) = s1.mem (lp + LegOff.postOracle))
    (hL64 : ∀ o : UInt64, o.toNat + 8 ≤ 104 → s2.readU64 (lp + o) = s1.readU64 (lp + o))
    (hM64 : s2.readU64 (AccountView.dataPtr mkt + MktOff.kLong) = s1.readU64 (AccountView.dataPtr mkt + MktOff.kLong) ∧
            s2.readU64 (AccountView.dataPtr mkt + MktOff.kShort) = s1.readU64 (AccountView.dataPtr mkt + MktOff.kShort) ∧
            s2.readU64 (AccountView.dataPtr mkt + MktOff.adlLong) = s1.readU64 (AccountView.dataPtr mkt + MktOff.adlLong) ∧
            s2.readU64 (AccountView.dataPtr mkt + MktOff.adlShort) = s1.readU64 (AccountView.dataPtr mkt + MktOff.adlShort) ∧
            s2.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) = s1.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) ∧
            s2.readU64 (AccountView.dataPtr mkt + MktOff.markPrice) = s1.readU64 (AccountView.dataPtr mkt + MktOff.markPrice) ∧
            s2.readU64 (AccountView.dataPtr mkt + MktOff.mmBps) = s1.readU64 (AccountView.dataPtr mkt + MktOff.mmBps) ∧
            s2.readU64 (AccountView.dataPtr mkt + MktOff.minMm) = s1.readU64 (AccountView.dataPtr mkt + MktOff.minMm))
    (hCapLe : (s2.readU64 (fData + PflOff.capital)).toNat ≤ (s1.readU64 (fData + PflOff.capital)).toNat) :
    CrossLegFreshAgainstMkt s2 fData lp mkt progId curSlot := by
  have hK : s2.readU64 (AccountView.dataPtr mkt + if s1.mem (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) =
      s1.readU64 (AccountView.dataPtr mkt + if s1.mem (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by
    split; exact hM64.1; exact hM64.2.1
  have hA : s2.readU64 (AccountView.dataPtr mkt + if s1.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) =
      s1.readU64 (AccountView.dataPtr mkt + if s1.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) := by
    split; exact hM64.2.2.1; exact hM64.2.2.2.1
  rcases hF with ⟨hBk0, hL0⟩ | ⟨hBkNe, _, _, _, hLt, hLg⟩
  · refine Or.inl ⟨hL8.2.1.trans hBk0,
      { mktOwner := hOwn, mktDataLen := hLen, mktMagic := hMag, notBankrupt := hL8.2.1.trans hL0.notBankrupt
        entryKEq := by dsimp only; rw [hL8.1, hL64 LegOff.entryK (by decide), hK]; exact hL0.entryKEq
        postOracOk := by rw [hM64.2.2.2.2.1, hL8.2.2]; exact hL0.postOracOk
        effRawNoOv := by dsimp only; rw [hL8.1, hL64 LegOff.rawBasis (by decide), hA]; exact hL0.effRawNoOv
        marginNoOv1 := by dsimp only; rw [hL8.1, hL64 LegOff.rawBasis (by decide), hA, hM64.2.2.2.2.2.1]; exact hL0.marginNoOv1
        marginNoOv2 := by dsimp only; rw [hL8.1, hL64 LegOff.rawBasis (by decide), hA, hM64.2.2.2.2.2.1, hM64.2.2.2.2.2.2.1]; exact hL0.marginNoOv2
        cachedMmMatch := by dsimp only; rw [hL8.1, hL64 LegOff.rawBasis (by decide), hA, hM64.2.2.2.2.2.1, hM64.2.2.2.2.2.2.1, hM64.2.2.2.2.2.2.2, hL64 LegOff.cachedMm (by decide)]; exact hL0.cachedMmMatch }⟩
  · refine Or.inr ⟨by rwa [hL8.2.1], hOwn, hLen, hMag, ?_, ?_⟩
    · try dsimp only at hLt ⊢
      rw [hL8.1, hK, hL64 LegOff.entryK (by decide)]; exact hLt
    · try dsimp only at hLg ⊢
      rw [hL64 LegOff.posPnl (by decide), hL64 LegOff.lockedMm (by decide), hL8.1, hK, hL64 LegOff.entryK (by decide), hL64 LegOff.rawBasis (by decide)]; omega

private theorem max_eq_ite_pos {r mm0 minMm : Nat} (hr : 0 < r) :
    max mm0 minMm = (if r > 0 ∧ mm0 < minMm then minMm else mm0) := by
  by_cases h : mm0 < minMm
  · simp [h, hr, Nat.max_eq_right (Nat.le_of_lt h)]
  · simp [h, Nat.max_eq_left (Nat.le_of_not_lt h)]

private theorem setupFreshCtx_cm {sSet s : SvmState} {pfl mkt progId after2 tc : UInt64}
    (hSpLo : 304 ≤ sSet.stackSp.toNat) (hSpHi : sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNA2 : AccountView.nextCursor pfl s = .ok after2 s)
    (hDupHi : STACK_MEM_HI.toNat ≤ pfl.toNat ∧ sSet.mem pfl = s.mem pfl)
    (hLenHi : (pfl + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 ∧ ∀ x, inSpan (pfl + ABI.accDataLenOffset) 8 x → STACK_MEM_HI.toNat ≤ x.toNat ∧ sSet.mem x = s.mem x) :
    let mktArr := sSet.stackSp - 8
    let freshCtx := mktArr - 40
    let ts := if tc > 0 then after2 else 0
    ∃ sM1 sM2 sC0 sC1 sC2 sC3 sC4 sC5 : SvmState,
      stackAlloc 8 sSet = .ok mktArr sM1 ∧ storeU64 mktArr 0 mkt sM1 = .ok () sM2 ∧
      (if tc > 0 then AccountView.nextCursor pfl else pure 0) sM2 = .ok ts sM2 ∧
      stackAlloc 40 sM2 = .ok freshCtx sC0 ∧
      storeU64 freshCtx 0 progId sC0 = .ok () sC1 ∧ storeU64 freshCtx 8 mktArr sC1 = .ok () sC2 ∧
      storeU64 freshCtx 16 1 sC2 = .ok () sC3 ∧ storeU64 freshCtx 24 ts sC3 = .ok () sC4 ∧
      storeU64 freshCtx 32 tc sC4 = .ok () sC5 ∧
      freshCtx ≠ 0 ∧ freshCtx.toNat = sSet.stackSp.toNat - 48 ∧ sC5.stackSp = freshCtx ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sC5.mem x = sSet.mem x) ∧
      sC5.readU64 (freshCtx + 0) = progId ∧ sC5.readU64 (freshCtx + 8) = mktArr ∧
      sC5.readU64 (freshCtx + 16) = 1 ∧ sC5.readU64 (freshCtx + 24) = ts ∧
      sC5.readU64 (freshCtx + 32) = tc ∧ sC5.readU64 (mktArr + 0) = mkt := by
  intro mktArr freshCtx ts
  have hAlign8 : ((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8 := by decide
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have h0u : (0 : UInt64).toNat = 0 := rfl; have h8u : (8 : UInt64).toNat = 8 := rfl; have h40u : (40 : UInt64).toNat = 40 := rfl
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hMAN : mktArr.toNat = sSet.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have hFCN : freshCtx.toNat = mktArr.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  have hFCNZ : freshCtx ≠ 0 := fun e => by have := congrArg UInt64.toNat e; rw [hFCN, hMAN, h0u] at this; omega
  let sM1 : SvmState := { sSet with stackSp := mktArr }
  let sM2 : SvmState := sM1.writeU64 (mktArr + 0) mkt
  have hAl1 : stackAlloc 8 sSet = .ok mktArr sM1 := (stackAlloc_ok_iff ..).mpr ⟨by rw [hAlign8], rfl⟩
  have hStM : storeU64 mktArr 0 mkt sM1 = .ok () sM2 := (storeU64_ok_iff ..).mpr rfl
  have hM2Hi : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sM2.mem x = sSet.mem x := fun x hx =>
    mem_writeU64_outside_span _ _ x _ (by rw [u64_add_0]; omega) fun hin => by
      unfold inSpan at hin; rw [u64_add_0] at hin; rw [h8u] at hin; omega
  have hNextPflM2 : AccountView.nextCursor pfl sM2 = .ok after2 sM2 := by
    rw [nextCursor_ok_iff] at hNA2 ⊢; refine ⟨rfl, ?_⟩
    have hDup : sM2.readU8 pfl = s.readU8 pfl := (hM2Hi pfl hDupHi.1).trans hDupHi.2
    have hLenEq := readU64_eq_of_memEqRange hLenHi.1 fun x hx => (hM2Hi x (hLenHi.2 x hx).1).trans (hLenHi.2 x hx).2
    rw [hNA2.2, hDup, hLenEq]
  let sC0 : SvmState := { sM2 with stackSp := freshCtx }
  have hAl2 : stackAlloc 40 sM2 = .ok freshCtx sC0 :=
    (stackAlloc_ok_iff ..).mpr ⟨by simp only [hAlign40, sM2, writeU64_stackSp, sM1]; rfl, rfl⟩
  let sC1 := sC0.writeU64 (freshCtx + 0) progId
  let sC2 := sC1.writeU64 (freshCtx + 8) mktArr
  let sC3 := sC2.writeU64 (freshCtx + 16) 1
  let sC4 := sC3.writeU64 (freshCtx + 24) ts
  let sC5 := sC4.writeU64 (freshCtx + 32) tc
  have hNW : ∀ o : UInt64, o.toNat + 8 ≤ 40 → (freshCtx + o).toNat + 8 ≤ 2 ^ 64 := fun o ho => by rw [u64_add_toNat_noWrap (by omega)]; omega
  have hC5Hi : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sC5.mem x = sSet.mem x := fun x hx => by
    have hNe : ∀ o : UInt64, o.toNat + 8 ≤ 40 → ¬ inSpan (freshCtx + o) 8 x := fun o ho hin => by
      unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega)] at hin; rw [h8u] at hin; omega
    have hNeM : ¬ inSpan (mktArr + 0) 8 x := fun hin => by unfold inSpan at hin; rw [u64_add_0] at hin; rw [h8u] at hin; omega
    exact (mem_writeU64_outside_span _ _ x _ (hNW 32 (by decide)) (hNe 32 (by decide))).trans
      ((mem_writeU64_outside_span _ _ x _ (hNW 24 (by decide)) (hNe 24 (by decide))).trans
      ((mem_writeU64_outside_span _ _ x _ (hNW 16 (by decide)) (hNe 16 (by decide))).trans
      ((mem_writeU64_outside_span _ _ x _ (hNW 8 (by decide)) (hNe 8 (by decide))).trans
      ((mem_writeU64_outside_span _ _ x _ (hNW 0 (by decide)) (hNe 0 (by decide))).trans
      (mem_writeU64_outside_span _ _ x _ (by rw [u64_add_0]; omega) hNeM)))))
  have hWrF : ∀ (st : SvmState) (o1 v o2 : UInt64), o1.toNat + 8 ≤ 40 → o2.toNat + 8 ≤ 40 →
      (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      (st.writeU64 (freshCtx + o1) v).readU64 (freshCtx + o2) = st.readU64 (freshCtx + o2) := fun st o1 v o2 ho1 ho2 hsep =>
    readU64_eq_of_memEqRange (hNW o2 ho2) fun x hx =>
      mem_writeU64_outside_span st (freshCtx + o1) x v (hNW o1 ho1) fun hin => by
        have h1 := hx.1; have h2 := hx.2; have ha := hin.1; have hb := hin.2
        rw [u64_add_toNat_noWrap (by omega)] at h1 h2; rw [u64_add_toNat_noWrap (by omega)] at ha hb
        rw [h8u] at h2 hb; rcases hsep with h | h <;> omega
  have hWrM : ∀ (st : SvmState) (o1 v : UInt64), o1.toNat + 8 ≤ 40 →
      (st.writeU64 (freshCtx + o1) v).readU64 (mktArr + 0) = st.readU64 (mktArr + 0) := fun st o1 v ho1 =>
    readU64_eq_of_memEqRange (by rw [u64_add_0]; omega) fun x hx =>
      mem_writeU64_outside_span st (freshCtx + o1) x v (hNW o1 ho1) fun hin => by
        have h1 := hx.1; have h2 := hx.2; have ha := hin.1; have hb := hin.2
        rw [u64_add_0] at h1 h2; rw [u64_add_toNat_noWrap (by omega)] at ha hb; rw [h8u] at h2 hb; omega
  have hSt0 : storeU64 freshCtx 0 progId sC0 = .ok () sC1 := rfl
  have hSt1 : storeU64 freshCtx 8 mktArr sC1 = .ok () sC2 := rfl
  have hSt2 : storeU64 freshCtx 16 1 sC2 = .ok () sC3 := rfl
  have hSt3 : storeU64 freshCtx 24 ts sC3 = .ok () sC4 := rfl
  have hSt4 : storeU64 freshCtx 32 tc sC4 = .ok () sC5 := rfl
  have hTsStep : (if tc > 0 then AccountView.nextCursor pfl else pure 0) sM2 = .ok ts sM2 := by
    by_cases hTc : tc > 0
    · have hTs : ts = after2 := ite_eq_left hTc; rw [ite_eq_left hTc, hTs]; exact hNextPflM2
    · have hTs : ts = 0 := ite_eq_right hTc; rw [ite_eq_right hTc, hTs]; rfl
  refine ⟨sM1, sM2, sC0, sC1, sC2, sC3, sC4, sC5, hAl1, hStM, hTsStep, hAl2, hSt0, hSt1, hSt2, hSt3, hSt4,
    hFCNZ, by omega, rfl, hC5Hi, ?_, ?_, ?_, ?_, SvmState.readU64_writeU64_same sC4 _ _, ?_⟩
  · exact (hWrF sC4 32 _ 0 (by decide) (by decide) (by decide)).trans ((hWrF sC3 24 _ 0 (by decide) (by decide) (by decide)).trans
      ((hWrF sC2 16 _ 0 (by decide) (by decide) (by decide)).trans ((hWrF sC1 8 _ 0 (by decide) (by decide) (by decide)).trans (SvmState.readU64_writeU64_same sC0 _ _))))
  · exact (hWrF sC4 32 _ 8 (by decide) (by decide) (by decide)).trans ((hWrF sC3 24 _ 8 (by decide) (by decide) (by decide)).trans
      ((hWrF sC2 16 _ 8 (by decide) (by decide) (by decide)).trans (SvmState.readU64_writeU64_same sC1 _ _)))
  · exact (hWrF sC4 32 _ 16 (by decide) (by decide) (by decide)).trans ((hWrF sC3 24 _ 16 (by decide) (by decide) (by decide)).trans (SvmState.readU64_writeU64_same sC2 _ _))
  · exact (hWrF sC4 32 _ 24 (by decide) (by decide) (by decide)).trans (SvmState.readU64_writeU64_same sC3 _ _)
  · exact (hWrM sC4 32 _ (by decide)).trans ((hWrM sC3 24 _ (by decide)).trans ((hWrM sC2 16 _ (by decide)).trans
      ((hWrM sC1 8 _ (by decide)).trans ((hWrM sC0 0 _ (by decide)).trans (SvmState.readU64_writeU64_same sM1 _ _)))))

private theorem clearDeadLeg_crossMargin_fresh_cm
    {input progId : Ptr} {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {slotIdx sfSet : UInt64}
    {trailAccs : List AccountView} {s sSet : SvmState}
    (hParse : Input.parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s)
    (hSpLo : 304 ≤ sSet.stackSp.toNat) (hSpHi : sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDHi : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr dex).toNat) (hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64)
    (hMHi : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat) (hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hFHi : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat) (hFNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjDF : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDisjMF : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hSlot : slotIdx.toNat < 8)
    (hMktKeyHi : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr mkt).toNat ∧ (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64)
    (hMetaDisj : CrossClearMetaDisj dex mkt pfl progId slotIdx)
    (hSetOut : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW (AccountView.dataPtr dex) x → ¬ CrossClearMktW (AccountView.dataPtr mkt) x → ¬ CrossClearPflW (AccountView.dataPtr pfl) slotIdx x → sSet.mem x = s.mem x)
    (hSetMKeep : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) →
      sSet.readU64 (AccountView.dataPtr mkt + o) = s.readU64 (AccountView.dataPtr mkt + o))
    (hMktOwn : accOwner s mkt = readPubkey s progId) (hMktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hSetMag : sSet.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hLegMkt : accKey s mkt = readPubkey sSet (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market))
    (_hActSet : sSet.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0)
    (_hSideSet : sSet.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) ≠ SIDE_FLAT)
    (hRawPos : 0 < (sSet.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)).toNat)
    (hSetBk : sSet.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.bankruptMark) = 0)
    (hSetEK : sSet.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.entryK) =
      sSet.readU64 (AccountView.dataPtr mkt + if sSet.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    (hSetPO : sSet.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.postOracle) =
      (if sSet.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) == s.slot then 1 else 0))
    (hSetRS : sSet.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lastRefreshSlot) = s.slot)
    (hSetCM : (sSet.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.cachedMm)).toNat =
      let mData := AccountView.dataPtr mkt
      let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
      let rawB := sSet.readU64 (lp + LegOff.rawBasis)
      let adl := sSet.readU64 (mData + if sSet.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
      let mm0 := Liveness.specMarginWithFloor (UInt64.ofNat (rawB.toNat * adl.toNat / ADL_ONE.toNat))
        (sSet.readU64 (mData + MktOff.markPrice)) (sSet.readU64 (mData + MktOff.mmBps)) (sSet.readU64 (mData + MktOff.minMm))
      max mm0 (sSet.readU64 (mData + MktOff.minMm)).toNat)
    (hSfCap0 : sfSet > 0 → sSet.readU64 (AccountView.dataPtr pfl + PflOff.capital) = 0)
    (hAdlLe : (sSet.readU64 (AccountView.dataPtr mkt + if sSet.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hNotOv : ((sSet.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)).toNat * (sSet.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hMmOv : ((((sSet.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)).toNat * (sSet.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * (sSet.readU64 (AccountView.dataPtr mkt + MktOff.mmBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hLen : (s.readU64 input).toNat = 3 + trailAccs.length)
    (hPidB : STACK_MEM_HI.toNat ≤ progId.toNat ∧ progId.toNat + 32 ≤ 2 ^ 64)
    (hMktAccB : STACK_MEM_HI.toNat ≤ mkt.toNat ∧ mkt.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 ∧ mkt ≠ 0)
    (hTrB : ∀ m ∈ trailAccs, STACK_MEM_HI.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 ∧ m ≠ 0)
    (hTrDisj : ∀ m ∈ trailAccs, ∀ x, inSpan m (88 + MktOff.size) x → ¬ CrossClearDexW (AccountView.dataPtr dex) x ∧ ¬ CrossClearMktW (AccountView.dataPtr mkt) x ∧ ¬ CrossClearPflW (AccountView.dataPtr pfl) slotIdx x)
    (hTrNeMkt : ∀ m ∈ trailAccs, accKey s m ≠ accKey s mkt)
    (hTrChain : trailAccs ≠ [] → ∀ ts, AccountView.nextCursor pfl s = .ok ts s → Liveness.TrailAccChain s ts trailAccs)
    (hOtherFresh : CrossOtherLegsFresh s (AccountView.dataPtr pfl) slotIdx mkt progId s.slot trailAccs) :
    ∃ sFr : SvmState,
      (∀ (next : Unit → SolanaM Unit) (sPost : SvmState), next () sFr = .ok () sPost →
        (if sfSet > 0 then do
            let mktArr ← stackAlloc 8
            storeU64 mktArr 0 mkt
            let tc := if s.readU64 input > 3 then s.readU64 input - 3 else 0
            let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
            let freshCtx ← stackAlloc 40
            storeU64 freshCtx 0 progId
            storeU64 freshCtx 8 mktArr
            storeU64 freshCtx 16 1
            storeU64 freshCtx 24 ts
            storeU64 freshCtx 32 tc
            let __r ← Program.checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx s.slot 0 false
            next __r
         else next ()) sSet = .ok () sPost) ∧
      64 ≤ sFr.stackSp.toNat ∧ sFr.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sFr.mem x = sSet.mem x) := by
  by_cases hPos : sfSet > 0
  · have ⟨_, _, _, _, _, _, _, ⟨after2, hNA2⟩⟩ := parseStrict3_implies_ixOnly_cm hParse
    have hd : DexPtrValid (AccountView.dataPtr dex) := ⟨hDHi, hDNW⟩
    have hm : MktPtrValid (AccountView.dataPtr mkt) := ⟨hMHi, hMNW⟩
    have hf : PflPtrValid (AccountView.dataPtr pfl) := ⟨hFHi, hFNW⟩
    have hMSz : MktOff.size.toNat = 464 := rfl; have hFSz : PflOff.size.toNat = 976 := rfl
    have hStrideP : PflOff.legStride.toNat = 104 := rfl
    let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
    let lp := Program.legPtrAt fData slotIdx
    have hLpV := legPtrAt_spanValid hf hSlot
    have hMOffOk : ∀ o : UInt64, o.toNat + 8 ≤ 464 → mData.toNat + o.toNat + 8 ≤ 2 ^ 64 := fun o ho => by
      dsimp only [mData]; have := hMNW; rw [hMSz] at this; omega
    have hSetMetaMem : ∀ x, inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
        inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan progId 32 x ∨
        x = pfl ∨ inSpan (pfl + ABI.accDataLenOffset) 8 x → sSet.mem x = s.mem x := fun x hx => by
      have ⟨h1, h2, h3, h4⟩ := hMetaDisj.1 x hx; exact hSetOut x h1 h2 h3 h4
    have hTrLenLt : trailAccs.length < 2 ^ 64 := by have := (s.readU64 input).toNat_lt; omega
    let tc := if s.readU64 input > 3 then s.readU64 input - 3 else 0
    have hTcEq : tc = UInt64.ofNat trailAccs.length := by
      have h3 : (3 : UInt64).toNat = 3 := rfl
      dsimp only [tc]; by_cases hGt3 : s.readU64 input > 3
      · have hGtN : 3 < (s.readU64 input).toNat := by have := UInt64.lt_iff_toNat_lt.mp hGt3; rwa [h3] at this
        simp only [hGt3, ↓reduceIte]; apply UInt64.toNat_inj.mp
        rw [u64_sub_toNat_noWrap (by omega), hLen, h3, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hTrLenLt]; omega
      · have hLeN : (s.readU64 input).toNat ≤ 3 := by have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hGt3); rwa [h3] at this
        have hTr0 : trailAccs.length = 0 := by omega
        simp only [hGt3, ↓reduceIte, hTr0]; rfl
    let ts := if tc > 0 then after2 else 0
    have h0u : (0 : UInt64).toNat = 0 := rfl; have h8u : (8 : UInt64).toNat = 8 := rfl
    have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    let mktArr := sSet.stackSp - 8
    have hMAN : mktArr.toNat = sSet.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
    let freshCtx := mktArr - 40
    obtain ⟨sM1, sM2, sC0, sC1, sC2, sC3, sC4, sC5, hAl1, hStM, hTsStep, hAl2, hSt0, hSt1, hSt2, hSt3, hSt4,
        hFCNZ, hFCN, hC5Stack, hC5Hi, hC5Ctx0, hC5Ctx8, hC5Ctx16, hC5Ctx24, hC5Ctx32, hC5Mkt0⟩ :=
      setupFreshCtx_cm (mkt := mkt) (progId := progId) hSpLo hSpHi hNA2
        ⟨(hMetaDisj.1 pfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1,
          hSetMetaMem pfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
        ⟨hMetaDisj.2.2.2.2, fun x hx =>
          ⟨(hMetaDisj.1 x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))).1,
            hSetMetaMem x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))⟩⟩
    have hC5Ctx : sC5.readU64 (freshCtx + 0) = progId ∧ sC5.readU64 (freshCtx + 8) = mktArr ∧
        sC5.readU64 (freshCtx + 16) = 1 ∧ sC5.readU64 (freshCtx + 24) = ts ∧
        sC5.readU64 (freshCtx + 32) = tc ∧ sC5.readU64 (mktArr + 0) = mkt :=
      ⟨hC5Ctx0, hC5Ctx8, hC5Ctx16, hC5Ctx24, hC5Ctx32, hC5Mkt0⟩
    have hC5Out : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW dData x → ¬ CrossClearMktW mData x → ¬ CrossClearPflW fData slotIdx x → sC5.mem x = s.mem x :=
      fun x hx hd0 hm0 hp0 => (hC5Hi x hx).trans (hSetOut x hx hd0 hm0 hp0)
    have hChain5 : Liveness.TrailAccChain sC5 ts trailAccs := by
      cases hTr : trailAccs with
      | nil => exact .nil ts
      | cons hd tl =>
        have hTcPos : tc > 0 := by rw [hTcEq, hTr]; exact UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by rw [← hTr]; exact hTrLenLt)]; simp)
        have hTsEq : ts = after2 := ite_eq_left hTcPos
        rw [hTsEq, ← hTr]
        exact trailAccChain_of_disj_cm (hTrChain (by rw [hTr]; simp) after2 hNA2) (fun m hm => ⟨(hTrB m hm).1, (hTrB m hm).2.1⟩)
          fun m hm x hx => hC5Out x (Nat.le_trans (hTrB m hm).1 hx.1) (hTrDisj m hm x hx).1 (hTrDisj m hm x hx).2.1 (hTrDisj m hm x hx).2.2
    have hC5EqSet64 : ∀ b o : UInt64, STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ 2 ^ 64 →
        sC5.readU64 (b + o) = sSet.readU64 (b + o) := fun b o hb hnw =>
      readU64_of_eqHi hC5Hi (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
    have hC5EqSet8 : ∀ b o : UInt64, STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + o.toNat < 2 ^ 64 →
        sC5.readU8 (b + o) = sSet.readU8 (b + o) := fun b o hb hnw => hC5Hi (b + o) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
    have hC5MktKey : accKey sC5 mkt = accKey s mkt :=
      readPubkey_eq_of_memEqRange hMktKeyHi.2 fun x hx => (hC5Hi x (Nat.le_trans hMktKeyHi.1 hx.1)).trans (hSetMetaMem x (Or.inl hx))
    have hC5MktOwn : accOwner sC5 mkt = readPubkey sC5 progId := by
      unfold accOwner
      rw [readPubkey_eq_of_memEqRange hMetaDisj.2.1 (fun x hx => (hC5Hi x (hMetaDisj.1 x (Or.inr (Or.inl hx))).1).trans (hSetMetaMem x (Or.inr (Or.inl hx)))),
          readPubkey_eq_of_memEqRange hMetaDisj.2.2.2.1 (fun x hx => (hC5Hi x (hMetaDisj.1 x (Or.inr (Or.inr (Or.inr (Or.inl hx))))).1).trans (hSetMetaMem x (Or.inr (Or.inr (Or.inr (Or.inl hx))))))]
      exact hMktOwn
    have hC5MktLen : sC5.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size := by
      rw [readU64_eq_of_memEqRange hMetaDisj.2.2.1 fun x hx => (hC5Hi x (hMetaDisj.1 x (Or.inr (Or.inr (Or.inl hx)))).1).trans (hSetMetaMem x (Or.inr (Or.inr (Or.inl hx))))]
      exact hMktLen
    have hC5MktMag : sC5.readU32 (mData + 0) = MAGIC_MARKET :=
      (readU32_eq_of_memEqRange (by rw [u64_add_0]; dsimp only [mData]; have := hm.2; rw [hMSz] at this; omega) fun x hx => by
        have hx1 := hx.1; rw [u64_add_0] at hx1; exact hC5Hi x (by dsimp only [mData] at hx1; omega)).trans hSetMag
    have hFresh5 : CrossLegsFresh sC5 fData mkt progId s.slot trailAccs := fun j hj hAJ hSJ => by
      have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
      have hLpJ := legPtrAt_spanValid hf hjU
      have hHdrV : SpanValid fData PflOff.headerSize := ⟨hf.1, by dsimp only [fData]; have := hFNW; rw [hFSz] at this; have : PflOff.headerSize.toNat = 144 := rfl; omega⟩
      by_cases hSelf : j = slotIdx.toNat
      · subst hSelf; rw [UInt64.ofNat_toNat] at hAJ hSJ ⊢
        have hLp2 : lp.toNat + 104 ≤ 2 ^ 64 := by dsimp only [lp, fData]; have := hLpV.2; rw [hStrideP] at this; omega
        have hLp64 : ∀ o : UInt64, o.toNat + 8 ≤ 104 → sC5.readU64 (lp + o) = sSet.readU64 (lp + o) := fun o ho =>
          hC5EqSet64 lp o (by dsimp only [lp, fData]; exact hLpV.1) (by omega)
        have hLp8 : ∀ o : UInt64, o.toNat < 104 → sC5.mem (lp + o) = sSet.readU8 (lp + o) := fun o ho =>
          hC5EqSet8 lp o (by dsimp only [lp, fData]; exact hLpV.1) (by omega)
        have hRS5 := (hLp64 LegOff.lastRefreshSlot (by decide)).trans hSetRS
        have hMktK5 : accKey sC5 mkt = readPubkey sC5 (lp + LegOff.market) := by
          rw [hC5MktKey, readPubkey_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
            hC5Hi x (Nat.le_trans hLpV.1 (hLpV.inSpan_sub (by decide) hx).1)]; exact hLegMkt
        refine ⟨hRS5, ⟨mkt, List.mem_cons_self .., hMktAccB.2.2, hMktK5⟩, fun m hmM hEqK => ?_⟩
        rcases List.mem_cons.mp hmM with rfl | hmTr
        · have hSide5 := hLp8 LegOff.side (by decide)
          have hRaw5 := hLp64 LegOff.rawBasis (by decide)
          have hAdl5 : sC5.readU64 (mData + if sC5.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) =
              sSet.readU64 (mData + if sSet.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) := by
            rw [hSide5]; exact hC5EqSet64 mData _ hMHi (hMOffOk _ (by split <;> decide))
          have hMP5 := hC5EqSet64 mData MktOff.markPrice hMHi (hMOffOk _ (by decide))
          have hMmB5 := hC5EqSet64 mData MktOff.mmBps hMHi (hMOffOk _ (by decide))
          have hMinM5 := hC5EqSet64 mData MktOff.minMm hMHi (hMOffOk _ (by decide))
          have hAdlCLe : (sC5.readU64 (mData + if sC5.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat := by
            rw [hAdl5]; exact hAdlLe
          have hLeRaw5 : (sC5.readU64 (lp + LegOff.rawBasis)).toNat * (sC5.readU64 (mData + if sC5.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat / ADL_ONE.toNat ≤
              (sC5.readU64 (lp + LegOff.rawBasis)).toNat := MathSpecs.floorMulDiv_le_left _ _ _ hAdlCLe
          have hEffEq : UInt64.ofNat ((sC5.readU64 (lp + LegOff.rawBasis)).toNat * (sC5.readU64 (mData + if sC5.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat / ADL_ONE.toNat) =
              UInt64.ofNat ((sSet.readU64 (lp + LegOff.rawBasis)).toNat * (sSet.readU64 (mData + if sSet.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat / ADL_ONE.toNat) := by
            rw [hRaw5, hAdl5]
          have hEffLeRaw : (UInt64.ofNat ((sC5.readU64 (lp + LegOff.rawBasis)).toNat * (sC5.readU64 (mData + if sC5.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat / ADL_ONE.toNat)).toNat ≤
              (sC5.readU64 (lp + LegOff.rawBasis)).toNat := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hLeRaw5 (sC5.readU64 _).toNat_lt)]; exact hLeRaw5
          have hLe1 : ((UInt64.ofNat ((sC5.readU64 (lp + LegOff.rawBasis)).toNat * (sC5.readU64 (mData + if sC5.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat / ADL_ONE.toNat)).toNat *
              (sC5.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
              ((sC5.readU64 (lp + LegOff.rawBasis)).toNat * (sC5.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat :=
            Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hEffLeRaw) _) 1)
          have hM1 : ((UInt64.ofNat ((sC5.readU64 (lp + LegOff.rawBasis)).toNat * (sC5.readU64 (mData + if sC5.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat / ADL_ONE.toNat)).toNat *
              (sC5.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 :=
            Nat.lt_of_le_of_lt hLe1 (by rw [hRaw5, hMP5]; exact hNotOv)
          have hLe2 : ((((UInt64.ofNat ((sC5.readU64 (lp + LegOff.rawBasis)).toNat * (sC5.readU64 (mData + if sC5.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat / ADL_ONE.toNat)).toNat *
              (sC5.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * (sC5.readU64 (mData + MktOff.mmBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ≤
              ((((sC5.readU64 (lp + LegOff.rawBasis)).toNat * (sC5.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * (sC5.readU64 (mData + MktOff.mmBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat :=
            Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hLe1) _) 1)
          have hM2 : ((((UInt64.ofNat ((sC5.readU64 (lp + LegOff.rawBasis)).toNat * (sC5.readU64 (mData + if sC5.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat / ADL_ONE.toNat)).toNat *
              (sC5.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * (sC5.readU64 (mData + MktOff.mmBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 :=
            Nat.lt_of_le_of_lt hLe2 (by rw [hRaw5, hMP5, hMmB5]; exact hMmOv)
          refine Or.inl ⟨(hLp8 LegOff.bankruptMark (by decide)).trans hSetBk,
            { mktOwner := hC5MktOwn, mktDataLen := hC5MktLen, mktMagic := hC5MktMag
              notBankrupt := (hLp8 LegOff.bankruptMark (by decide)).trans hSetBk
              entryKEq := by dsimp only; rw [hSide5, hLp64 LegOff.entryK (by decide), hSetEK, hC5EqSet64 mData _ hMHi (hMOffOk _ (by split <;> decide))]
              postOracOk := by
                rw [hC5EqSet64 mData MktOff.lastOracleSlot hMHi (hMOffOk _ (by decide)),
                    hLp8 LegOff.postOracle (by decide), hSetPO]
                by_cases hEq : sSet.readU64 (mData + MktOff.lastOracleSlot) = s.slot
                · right; dsimp only [mData] at hEq ⊢; rw [beq_iff_eq.mpr hEq]; rfl
                · left; exact hEq
              effRawNoOv := Nat.lt_of_le_of_lt hLeRaw5 (sC5.readU64 _).toNat_lt
              marginNoOv1 := hM1, marginNoOv2 := hM2
              cachedMmMatch := by
                have hAdlS : sC5.readU64 (mData + if sC5.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) =
                    sSet.readU64 (mData + if sSet.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) := by
                  rw [← hLp8 LegOff.side (by decide)]; exact hC5EqSet64 mData _ hMHi (hMOffOk _ (by split <;> decide))
                have hRaw5' := hRaw5; have hMP5' := hMP5; have hMmB5' := hMmB5; have hMinM5' := hMinM5
                dsimp only [mData, lp, fData] at hRaw5' hAdlS hMP5' hMmB5' hMinM5' ⊢
                rw [hLp64 LegOff.cachedMm (by decide), hSetCM, hRaw5', hAdlS, hMP5', hMmB5', hMinM5']
                exact max_eq_ite_pos hRawPos }⟩
        · exfalso
          have hmB := hTrB m hmTr; have h88M : (88 + MktOff.size).toNat = 552 := by decide
          have hKeyM : accKey sC5 m = accKey s m :=
            readPubkey_eq_of_memEqRange (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx =>
              hC5Out x (by have := hx.1; rw [keyPtr_toNat_of_lt (by omega)] at this; omega)
                (hTrDisj m hmTr x ⟨by have := hx.1; rw [keyPtr_toNat_of_lt (by omega)] at this; omega, by have := hx.2; rw [keyPtr_toNat_of_lt (by omega), show (32 : UInt64).toNat = 32 from rfl] at this; rw [h88M]; omega⟩).1
                (hTrDisj m hmTr x ⟨by have := hx.1; rw [keyPtr_toNat_of_lt (by omega)] at this; omega, by have := hx.2; rw [keyPtr_toNat_of_lt (by omega), show (32 : UInt64).toNat = 32 from rfl] at this; rw [h88M]; omega⟩).2.1
                (hTrDisj m hmTr x ⟨by have := hx.1; rw [keyPtr_toNat_of_lt (by omega)] at this; omega, by have := hx.2; rw [keyPtr_toNat_of_lt (by omega), show (32 : UInt64).toNat = 32 from rfl] at this; rw [h88M]; omega⟩).2.2
          rw [hKeyM, readPubkey_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
            hC5Hi x (Nat.le_trans hLpV.1 (hLpV.inSpan_sub (by decide) hx).1), ← hLegMkt] at hEqK
          exact hTrNeMkt m hmTr hEqK
      · let lpJ := Program.legPtrAt fData (UInt64.ofNat j)
        have hjNeU : UInt64.ofNat j ≠ slotIdx := fun e =>
          hSelf ((Nat.mod_eq_of_lt (by omega)).symm.trans ((UInt64.toNat_ofNat').symm.trans (congrArg UInt64.toNat e)))
        have hLpJOut : ∀ x, inSpan lpJ PflOff.legStride x → sC5.mem x = s.mem x := fun x hx =>
          hC5Out x (Nat.le_trans hLpJ.1 hx.1)
            (fun hd0 => not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hf hjU hx) (crossClearDexW_sub hd hd0))
            (fun hm0 => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hf hjU hx) (crossClearMktW_sub hm hm0))
            (fun hp0 => by
              rcases hp0 with h | h | h
              · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) hx (hHdrV.inSpan_sub (by decide) h)
              · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) hx (hHdrV.inSpan_sub (by decide) h)
              · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_other hf hjU hSlot hjNeU) h hx)
        have hLpJ2 : lpJ.toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := Nat.le_of_lt hLpJ.2
        have hIn1 : ∀ o : UInt64, o.toNat < 104 → inSpan lpJ PflOff.legStride (lpJ + o) := fun o ho =>
          ⟨by rw [u64_add_toNat_noWrap (by rw [hStrideP] at hLpJ2; omega)]; exact Nat.le_add_right _ _,
           by rw [u64_add_toNat_noWrap (by rw [hStrideP] at hLpJ2; omega), hStrideP]; omega⟩
        have hAJ0 : s.mem (lpJ + LegOff.active) ≠ 0 := by rwa [← hLpJOut (lpJ + LegOff.active) (hIn1 _ (by decide))]
        have hSJ0 : s.mem (lpJ + LegOff.side) ≠ SIDE_FLAT := by rwa [← hLpJOut (lpJ + LegOff.side) (hIn1 _ (by decide))]
        obtain ⟨hRSj, ⟨mj, hmj, hmj0, hmjK⟩, hAllJ⟩ := hOtherFresh j hj hSelf hAJ0 hSJ0
        have hLpJKeyEq : readPubkey sC5 (lpJ + LegOff.market) = readPubkey s (lpJ + LegOff.market) :=
          readPubkey_eq_of_memEqRange (hLpJ.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
            hLpJOut x (hLpJ.inSpan_sub (by decide) hx)
        have hAccK : ∀ m ∈ mkt :: trailAccs, accKey sC5 m = accKey s m := fun m hmM => by
          rcases List.mem_cons.mp hmM with rfl | hmT
          · exact hC5MktKey
          · have hmB := hTrB m hmT; have h88M : (88 + MktOff.size).toNat = 552 := by decide
            exact readPubkey_eq_of_memEqRange (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx =>
              hC5Out x (by have := hx.1; rw [keyPtr_toNat_of_lt (by omega)] at this; omega)
                (hTrDisj m hmT x ⟨by have := hx.1; rw [keyPtr_toNat_of_lt (by omega)] at this; omega, by have := hx.2; rw [keyPtr_toNat_of_lt (by omega), show (32 : UInt64).toNat = 32 from rfl] at this; rw [h88M]; omega⟩).1
                (hTrDisj m hmT x ⟨by have := hx.1; rw [keyPtr_toNat_of_lt (by omega)] at this; omega, by have := hx.2; rw [keyPtr_toNat_of_lt (by omega), show (32 : UInt64).toNat = 32 from rfl] at this; rw [h88M]; omega⟩).2.1
                (hTrDisj m hmT x ⟨by have := hx.1; rw [keyPtr_toNat_of_lt (by omega)] at this; omega, by have := hx.2; rw [keyPtr_toNat_of_lt (by omega), show (32 : UInt64).toNat = 32 from rfl] at this; rw [h88M]; omega⟩).2.2
        refine ⟨(readU64_eq_of_memEqRange (hLpJ.off_noWrap (by decide) (by decide)).2.1 fun x hx => hLpJOut x (hLpJ.inSpan_sub (by decide) hx)).trans hRSj,
          ⟨mj, hmj, hmj0, by rw [hAccK mj hmj, hLpJKeyEq]; exact hmjK⟩, fun m hmM hEqK => ?_⟩
        rw [hAccK m hmM, hLpJKeyEq] at hEqK
        have hFJ0 := hAllJ m hmM hEqK
        have hSide5 : sC5.mem (lpJ + LegOff.side) = s.mem (lpJ + LegOff.side) := hLpJOut _ (hIn1 _ (by decide))
        have hBk5 : sC5.mem (lpJ + LegOff.bankruptMark) = s.mem (lpJ + LegOff.bankruptMark) := hLpJOut _ (hIn1 _ (by decide))
        have hPO5 : sC5.mem (lpJ + LegOff.postOracle) = s.mem (lpJ + LegOff.postOracle) := hLpJOut _ (hIn1 _ (by decide))
        have hLpJ64 : ∀ o : UInt64, o.toNat + 8 ≤ 104 → sC5.readU64 (lpJ + o) = s.readU64 (lpJ + o) := fun o ho =>
          readU64_eq_of_memEqRange (hLpJ.off_noWrap (by rw [hStrideP]; exact ho) (by decide)).2.1 fun x hx =>
            hLpJOut x (hLpJ.inSpan_sub (by rw [hStrideP]; exact ho) hx)
        rcases List.mem_cons.mp hmM with rfl | hmT
        · have hMkt5_64 : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) →
              sC5.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hs =>
            (hC5EqSet64 mData o hMHi (hMOffOk o ho)).trans (hSetMKeep o ho hs)
          have hCapLe : (sC5.readU64 (fData + PflOff.capital)).toNat ≤ (s.readU64 (fData + PflOff.capital)).toNat := by
            have hCapO : PflOff.capital.toNat = 88 := rfl
            rw [(hC5EqSet64 fData PflOff.capital hFHi (by dsimp only [fData]; have := hFNW; rw [hFSz] at this; rw [hCapO]; omega)).trans (hSfCap0 hPos)]; exact Nat.zero_le _
          exact crossLegFreshAgainstMkt_of_fieldEq_cm hFJ0 hC5MktOwn hC5MktLen hC5MktMag ⟨hSide5, hBk5, hPO5⟩ hLpJ64
            ⟨hMkt5_64 MktOff.kLong (by decide) (by decide), hMkt5_64 MktOff.kShort (by decide) (by decide),
             hMkt5_64 MktOff.adlLong (by decide) (by decide), hMkt5_64 MktOff.adlShort (by decide) (by decide),
             hMkt5_64 MktOff.lastOracleSlot (by decide) (by decide), hMkt5_64 MktOff.markPrice (by decide) (by decide),
             hMkt5_64 MktOff.mmBps (by decide) (by decide), hMkt5_64 MktOff.minMm (by decide) (by decide)⟩ hCapLe
        · have hmB := hTrB m hmT; have h88M : (88 + MktOff.size).toNat = 552 := by decide
          have c32 : (32 : UInt64).toNat = 32 := rfl; have c80 : ABI.accDataLenOffset.toNat = 80 := rfl; have c8 : (8 : UInt64).toNat = 8 := rfl
          have hmOut : ∀ x, inSpan m (88 + MktOff.size) x → sC5.mem x = s.mem x := fun x hx =>
            hC5Out x (Nat.le_trans hmB.1 hx.1) (hTrDisj m hmT x hx).1 (hTrDisj m hmT x hx).2.1 (hTrDisj m hmT x hx).2.2
          have hOwnM : accOwner sC5 m = readPubkey sC5 progId := by
            unfold accOwner
            rw [readPubkey_eq_of_memEqRange (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (fun x hx => hmOut x ⟨by have := hx.1; rw [ownerPtr_toNat_of_lt (by omega)] at this; omega, show x.toNat < m.toNat + (88 + MktOff.size).toNat by have := hx.2; rw [ownerPtr_toNat_of_lt (by omega), c32] at this; rw [h88M]; omega⟩),
                readPubkey_eq_of_memEqRange hPidB.2 (fun x hx => (hC5Hi x (Nat.le_trans hPidB.1 hx.1)).trans (hSetMetaMem x (Or.inr (Or.inr (Or.inr (Or.inl hx))))))]
            rcases hFJ0 with ⟨_, hL0⟩ | ⟨_, hOw, _⟩; exact hL0.mktOwner; exact hOw
          have hLenM : sC5.readU64 (m + ABI.accDataLenOffset) = MktOff.size := by
            rw [readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega), c80]; omega) fun x hx =>
              hmOut x ⟨by have := hx.1; rw [u64_add_toNat_noWrap (by omega), c80] at this; omega,
                show x.toNat < m.toNat + (88 + MktOff.size).toNat by have := hx.2; rw [u64_add_toNat_noWrap (by omega), c80, c8] at this; rw [h88M]; omega⟩]
            rcases hFJ0 with ⟨_, hL0⟩ | ⟨_, _, hLn, _⟩; exact hL0.mktDataLen; exact hLn
          have hMagM : sC5.readU32 (AccountView.dataPtr m + MktOff.magic) = MAGIC_MARKET := by
            have hMag0 : MktOff.magic = 0 := rfl; have h4u : (4 : UInt64).toNat = 4 := rfl
            rw [readU32_eq_of_memEqRange (by rw [hMag0, u64_add_0, dataPtr_toNat_of_lt (by omega)]; omega) fun x hx =>
              hmOut x ⟨by have := hx.1; rw [hMag0, u64_add_0, dataPtr_toNat_of_lt (by omega)] at this; omega,
                show x.toNat < m.toNat + (88 + MktOff.size).toNat by have := hx.2; rw [hMag0, u64_add_0, dataPtr_toNat_of_lt (by omega)] at this; rw [h88M]; omega⟩]
            rcases hFJ0 with ⟨_, hL0⟩ | ⟨_, _, _, hMg, _⟩; exact hL0.mktMagic; exact hMg
          have hm64 : ∀ o : UInt64, o.toNat + 8 ≤ 464 → sC5.readU64 (AccountView.dataPtr m + o) = s.readU64 (AccountView.dataPtr m + o) := fun o ho =>
            readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by rw [dataPtr_toNat_of_lt (by omega)]; omega), dataPtr_toNat_of_lt (by omega)]; omega) fun x hx =>
              hmOut x ⟨by have := hx.1; rw [u64_add_toNat_noWrap (by rw [dataPtr_toNat_of_lt (by omega)]; omega), dataPtr_toNat_of_lt (by omega)] at this; omega,
                show x.toNat < m.toNat + (88 + MktOff.size).toNat by have := hx.2; rw [u64_add_toNat_noWrap (by rw [dataPtr_toNat_of_lt (by omega)]; omega), dataPtr_toNat_of_lt (by omega), c8] at this; rw [h88M]; omega⟩
          have hCapLe : (sC5.readU64 (fData + PflOff.capital)).toNat ≤ (s.readU64 (fData + PflOff.capital)).toNat := by
            have hCapO : PflOff.capital.toNat = 88 := rfl
            rw [(hC5EqSet64 fData PflOff.capital hFHi (by dsimp only [fData]; have := hFNW; rw [hFSz] at this; rw [hCapO]; omega)).trans (hSfCap0 hPos)]; exact Nat.zero_le _
          exact crossLegFreshAgainstMkt_of_fieldEq_cm hFJ0 hOwnM hLenM hMagM ⟨hSide5, hBk5, hPO5⟩ hLpJ64
            ⟨hm64 MktOff.kLong (by decide), hm64 MktOff.kShort (by decide), hm64 MktOff.adlLong (by decide), hm64 MktOff.adlShort (by decide),
             hm64 MktOff.lastOracleSlot (by decide), hm64 MktOff.markPrice (by decide), hm64 MktOff.mmBps (by decide), hm64 MktOff.minMm (by decide)⟩ hCapLe
    have hFCNEq : freshCtx.toNat = sSet.stackSp.toNat - 48 := hFCN
    obtain ⟨sFr, hLoopOk, hFrLo, hFrHi, hFrMem5⟩ := checkAllLegsFreshLoop_cm_succeeds fData freshCtx s.slot progId mktArr ts mkt trailAccs
      hf hFCNZ (by omega) (by omega) (by omega) hPidB.1 hPidB.2 (by exact hMktAccB.1) (by exact hMktAccB.2.1) (by exact hMktAccB.2.2) hTrB hTrLenLt 8 0 sC5
      (by decide) rfl (by rw [hC5Stack]; exact Nat.le_refl _) (by rw [hC5Stack]; omega)
      hC5Ctx.1 hC5Ctx.2.1 hC5Ctx.2.2.1 hC5Ctx.2.2.2.1 (by rw [hC5Ctx.2.2.2.2.1, hTcEq]) hC5Ctx.2.2.2.2.2 hChain5 hFresh5
    have hFrMemSet : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sFr.mem x = sSet.mem x := fun x hx =>
      (hFrMem5 x (by rw [hC5Stack]; omega)).trans (hC5Hi x hx)
    refine ⟨sFr, fun next sPost hNext => ?_, by rw [hC5Stack] at hFrLo; omega, by rw [hC5Stack] at hFrHi; omega, hFrMemSet⟩
    simp only [hPos, ↓reduceIte]; refine step_ok hAl1 <| step_ok hStM ?_
    by_cases hTc : tc > 0
    · rw [ite_eq_left hTc]
      have hTs1 : AccountView.nextCursor pfl sM2 = .ok after2 sM2 := by
        have h1 := hTsStep; simp only [hTc, ↓reduceIte] at h1; exact h1
      have hSt3' := hSt3; simp only [hTc, ↓reduceIte] at hSt3'
      refine step_ok hTs1 ?_
      exact step_ok hAl2 <| step_ok hSt0 <| step_ok hSt1 <| step_ok hSt2 <| step_ok hSt3' <| step_ok hSt4 <| step_ok hLoopOk hNext
    · rw [ite_eq_right hTc]
      have hTs0 : (pure (0 : UInt64) : SolanaM UInt64) sM2 = .ok 0 sM2 := rfl
      have hSt3' := hSt3; simp only [hTc, ↓reduceIte] at hSt3'
      refine step_ok hTs0 ?_
      exact step_ok hAl2 <| step_ok hSt0 <| step_ok hSt1 <| step_ok hSt2 <| step_ok hSt3' <| step_ok hSt4 <| step_ok hLoopOk hNext
  · exact ⟨sSet, fun next sPost hNext => by simp only [hPos, ↓reduceIte]; exact hNext, by omega, hSpHi, fun _ _ => rfl⟩

private theorem op13_cm_settle_fresh {input : Ptr} {s : SvmState}
    {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {slotIdx : UInt64}
    {trailAccs : List AccountView}
    (hParse    : parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s)
    (hSpLo     : 400 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDexHi    : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr dex).toNat)
    (hMktHi    : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat)
    (hPflHi    : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat)
    (hDNW      : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64)
    (hMNW      : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hFNW      : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM   : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjDF   : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDisjMF   : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hMktOwn   : accOwner s mkt = readPubkey s progId) (hMktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMktMag   : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hWD       : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN)
    (hSlot     : slotIdx.toNat < 8)
    (hAct      : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0)
    (hMid      : s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.marketId) = s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hFirst    : ∀ j : Nat, j < slotIdx.toNat →
                   s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.active) = 0 ∨
                   s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.marketId) ≠ s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hMktKeyHi : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr mkt).toNat ∧ (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64)
    (hLegMkt   : accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market))
    (hSideNe   : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) ≠ SIDE_FLAT)
    (hRawPos   : 0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)).toNat)
    (hAdlLLe   : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlSLe   : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hPnlLeT   : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.posPnl)).toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.totalPosPnl)).toNat)
    (hBGe      : (s.readU64 (AccountView.dataPtr mkt + MktOff.buffer)).toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer)).toNat)
    (hIGe      : (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat)
    (hRGe      : (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat)
    (hRewGe    : (s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued)).toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat)
    (h5Ov      : (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat + (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
                 (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat + (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
                 (s.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer)).toNat < 2 ^ 64)
    (hFCapLeD  : (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat + (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hLockLe   : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)).toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hSyncB    : Liveness.LegSyncBounds (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)) s)
    (hMetaDisj : CrossClearMetaDisj dex mkt pfl progId slotIdx)
    (hLen      : (s.readU64 input).toNat = 3 + trailAccs.length)
    (hPidB     : STACK_MEM_HI.toNat ≤ progId.toNat ∧ progId.toNat + 32 ≤ 2 ^ 64)
    (hMktAccB  : STACK_MEM_HI.toNat ≤ mkt.toNat ∧ mkt.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 ∧ mkt ≠ 0)
    (hTrB      : ∀ m ∈ trailAccs, STACK_MEM_HI.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 ∧ m ≠ 0)
    (hTrDisj   : ∀ m ∈ trailAccs, ∀ x, inSpan m (88 + MktOff.size) x → ¬ CrossClearDexW (AccountView.dataPtr dex) x ∧ ¬ CrossClearMktW (AccountView.dataPtr mkt) x ∧ ¬ CrossClearPflW (AccountView.dataPtr pfl) slotIdx x)
    (hTrNeMkt  : ∀ m ∈ trailAccs, accKey s m ≠ accKey s mkt)
    (hTrChain  : trailAccs ≠ [] → ∀ ts, AccountView.nextCursor pfl s = .ok ts s → Liveness.TrailAccChain s ts trailAccs)
    (hOtherFresh : CrossOtherLegsFresh s (AccountView.dataPtr pfl) slotIdx mkt progId s.slot trailAccs) :
    let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
    let lp := Program.legPtrAt fData slotIdx; let posPnl0 := s.readU64 (lp + LegOff.posPnl)
    ∃ (sfSet : UInt64) (sClk sSet sFr : SvmState),
      Program.getClockSlot s = .ok s.slot sClk ∧ (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sClk.mem x = s.mem x) ∧
      Program.findLegLoop fData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk = .ok slotIdx sClk ∧
      sClk.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧ sClk.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      Program.settleAndRefreshLeg dData mData fData slotIdx s.slot true sClk = .ok sfSet sSet ∧
      (∀ (next : Unit → SolanaM Unit) (sPost : SvmState), next () sFr = .ok () sPost →
        (if sfSet > 0 then do
            let mktArr ← stackAlloc 8; storeU64 mktArr 0 mkt
            let tc := if s.readU64 input > 3 then s.readU64 input - 3 else 0
            let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
            let freshCtx ← stackAlloc 40
            storeU64 freshCtx 0 progId; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1; storeU64 freshCtx 24 ts; storeU64 freshCtx 32 tc
            let __r ← Program.checkAllLegsFreshLoop fData freshCtx s.slot 0 false
            next __r
         else next ()) sSet = .ok () sPost) ∧
      64 ≤ sFr.stackSp.toNat ∧ sFr.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sFr.mem x = sSet.mem x) ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW dData x → ¬ CrossClearMktW mData x → ¬ CrossClearPflW fData slotIdx x → sSet.mem x = s.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → sSet.readU64 (mData + o) = s.readU64 (mData + o)) ∧
      sSet.readU8 (lp + LegOff.active) ≠ 0 ∧ readPubkey sSet (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      sSet.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      (sSet.readU64 (dData + DexOff.totalCapital)).toNat + (sSet.readU64 (dData + DexOff.totalInsurance)).toNat +
        (sSet.readU64 (dData + DexOff.totalResidual)).toNat + (sSet.readU64 (dData + DexOff.totalRewards)).toNat +
        (sSet.readU64 (dData + DexOff.totalBuffer)).toNat =
        (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
        (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (sSet.readU64 (mData + MktOff.realizedPool)).toNat ≤ (sSet.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (sSet.readU64 (mData + MktOff.insurance)).toNat ≤ (sSet.readU64 (dData + DexOff.totalInsurance)).toNat ∧
      (sSet.readU64 (mData + MktOff.buffer)).toNat ≤ (sSet.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (sSet.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (sSet.readU64 (dData + DexOff.totalRewards)).toNat ∧
      (sSet.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl0.toNat =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (sSet.readU64 (lp + LegOff.posPnl)).toNat ∧
      ((s.readU64 (dData + DexOff.totalCapital)).toNat - (sSet.readU64 (dData + DexOff.totalCapital)).toNat =
        ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat) -
        ((sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat)) ∧
      (sSet.readU64 (dData + DexOff.totalCapital)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (sSet.readU64 (lp + LegOff.lockedMm)).toNat ≤ (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      Liveness.LegSyncBounds mData fData slotIdx (sSet.readU64 (lp + LegOff.rawBasis)) sSet := by
  intro dData mData fData lp posPnl0
  have hd : DexPtrValid dData := ⟨hDexHi, hDNW⟩; have hm : MktPtrValid mData := ⟨hMktHi, hMNW⟩; have hf : PflPtrValid fData := ⟨hPflHi, hFNW⟩
  have hLpV := legPtrAt_spanValid hf hSlot
  have hHdrV : SpanValid fData PflOff.headerSize := ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  obtain ⟨sClk, hClkOk, hClkSp, hClkHi⟩ := getClockSlot_succeeds_cm s (by omega) hSpHi
  have hClkSpB : 360 ≤ sClk.stackSp.toNat ∧ sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have : (40 : UInt64).toNat = 40 := rfl; rw [hClkSp, u64_sub_toNat_noWrap (by omega)]; omega
  have hClkD64 : ∀ o : UInt64, o.toNat + 8 ≤ 136 → sClk.readU64 (dData + o) = s.readU64 (dData + o) := fun o ho => eqHi_u64 hClkHi hd ho
  have hClkM64 : ∀ o : UInt64, o.toNat + 8 ≤ 464 → sClk.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho => eqHi_u64 hClkHi hm ho
  have hClkF64 : ∀ o : UInt64, o.toNat + 8 ≤ 144 → sClk.readU64 (fData + o) = s.readU64 (fData + o) := fun o ho => eqHi_u64 hClkHi hHdrV ho
  have hClkLp8 : ∀ o : UInt64, o.toNat < 104 → sClk.mem (lp + o) = s.mem (lp + o) := fun o ho => eqHi_u8 hClkHi hLpV (by have : PflOff.legStride.toNat = 104 := rfl; omega)
  have hClkLp64 : ∀ o : UInt64, o.toNat + 8 ≤ 104 → sClk.readU64 (lp + o) = s.readU64 (lp + o) := fun o ho => eqHi_u64 hClkHi hLpV ho
  have hClkFind : Program.findLegLoop fData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk = .ok slotIdx sClk := by
    rw [hClkM64 MktOff.marketId (by decide)]
    exact findLegLoop_eq_of_first_cm fData _ slotIdx sClk hSlot
      (by change sClk.mem _ ≠ 0; rw [hClkLp8 LegOff.active (by decide)]; exact hAct) (by rw [hClkLp64 LegOff.marketId (by decide)]; exact hMid)
      (fun j hj => by have hLpJ := legPtrAt_spanValid hf (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega : (UInt64.ofNat j).toNat < 8); rw [eqHi_u8 hClkHi hLpJ (by decide), eqHi_u64 hClkHi hLpJ (by decide)]; exact hFirst j hj)
  have hClkAdl : (sClk.readU64 (mData + if sClk.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat := by
    rw [show sClk.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) from hClkLp8 LegOff.side (by decide), hClkM64 _ (by split <;> decide)]
    by_cases hL : (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true
    · simp only [hL, ↓reduceIte]; exact hAdlLLe
    · simp only [hL, Bool.false_eq_true, ↓reduceIte]; exact hAdlSLe
  have hClkSB : Liveness.LegSyncBounds mData fData slotIdx (sClk.readU64 (lp + LegOff.rawBasis)) sClk := by
    unfold Liveness.LegSyncBounds at hSyncB ⊢; dsimp only at hSyncB ⊢
    rw [hClkLp64 LegOff.rawBasis (by decide), hClkM64 MktOff.markPrice (by decide), hClkM64 MktOff.mmBps (by decide),
        hClkM64 MktOff.imBps (by decide), hClkM64 MktOff.minMm (by decide), hClkF64 PflOff.totalMm (by decide),
        hClkF64 PflOff.totalIm (by decide), hClkF64 PflOff.totalLockedMm (by decide), hClkF64 PflOff.capital (by decide),
        hClkLp64 LegOff.cachedMm (by decide), hClkLp64 LegOff.cachedIm (by decide), hClkLp64 LegOff.lockedMm (by decide)]
    exact hSyncB
  obtain ⟨sfSet, sSet, hSetOk, hSetOut, hSetStep, hSetSfZ, hSet5Ov, hSetMR, hSetMI, hSetMB, hSetRew, hSetTP,
      hSetCapDeb, hSetDCLe, hSetFCapLe, hSetEK, hSetBk, hSetPO, hSetRS, hSetCM, hSetLkLe,
      hSetAct, hSetSide, hSetRaw, hSetMkt, hSetSB, hSetMKeep⟩ :=
    settleAndRefreshLeg_windDown_cm (curSlot := s.slot) ⟨by omega, hClkSpB.2⟩ hd hm hf hDisjDM hDisjDF hDisjMF hSlot
      ((eqHi_u8 hClkHi hm (by decide)).trans hWD) (by change sClk.mem (lp + LegOff.side) ≠ _; rw [hClkLp8 LegOff.side (by decide)]; exact hSideNe)
      (by rw [hClkLp64 LegOff.rawBasis (by decide)]; exact hRawPos) hClkAdl
      (by rw [hClkLp64 LegOff.posPnl (by decide), hClkM64 MktOff.totalPosPnl (by decide)]; exact hPnlLeT)
      (by rw [hClkLp64 LegOff.lockedMm (by decide), hClkF64 PflOff.totalLockedMm (by decide)]; exact hLockLe)
      (by rw [hClkF64 PflOff.capital (by decide), hClkF64 PflOff.totalLockedMm (by decide), hClkD64 DexOff.totalCapital (by decide)]; exact hFCapLeD)
      (by rw [hClkM64 MktOff.buffer (by decide), hClkD64 DexOff.totalBuffer (by decide)]; exact hBGe)
      (by rw [hClkM64 MktOff.insurance (by decide), hClkD64 DexOff.totalInsurance (by decide)]; exact hIGe)
      (by rw [hClkM64 MktOff.realizedPool (by decide), hClkD64 DexOff.totalResidual (by decide)]; exact hRGe)
      (by rw [hClkM64 MktOff.rewardAccrued (by decide), hClkD64 DexOff.totalRewards (by decide)]; exact hRewGe)
      (by rw [hClkD64 DexOff.totalCapital (by decide), hClkD64 DexOff.totalInsurance (by decide), hClkD64 DexOff.totalResidual (by decide),
              hClkD64 DexOff.totalRewards (by decide), hClkD64 DexOff.totalBuffer (by decide)]; exact h5Ov) hClkSB
  have hSetSp : 304 ≤ sSet.stackSp.toNat ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat := ⟨by have := hSetStep.1; omega, Nat.le_trans hSetStep.2 hClkSpB.2⟩
  have hSetOutS : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW dData x → ¬ CrossClearMktW mData x → ¬ CrossClearPflW fData slotIdx x → sSet.mem x = s.mem x :=
    fun x hx hd0 hm0 hp0 => (hSetOut x hx hd0 hm0 hp0).trans (hClkHi x hx)
  have hSetMKeepS : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → sSet.readU64 (mData + o) = s.readU64 (mData + o) :=
    fun o ho hs => (hSetMKeep o ho hs).trans (hClkM64 o ho)
  have hSetMag : sSet.readU32 (mData + 0) = MAGIC_MARKET :=
    (readU32_eq_of_memEqRange (by rw [u64_add_0]; have := hm.2; have : MktOff.size.toNat = 464 := rfl; omega) fun x hx => by
      have hxm0 : inSpan (mData + 0) 4 x := ⟨by rw [u64_add_0] at hx ⊢; exact hx.1, by rw [u64_add_0] at hx ⊢; exact hx.2⟩
      have hxm : inSpan mData MktOff.size x := hm.inSpan_sub (by decide) hxm0
      exact hSetOutS x (Nat.le_trans hm.1 hxm.1) (fun hd0 => not_inSpan_of_spansDisjoint hDisjDM hxm (crossClearDexW_sub hd hd0))
        (fun hm0 => by rcases hm0 with h | h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hxm0 h)
        (fun hp0 => not_inSpan_of_spansDisjoint hDisjMF (crossClearPflW_sub hf hSlot hp0) hxm)).trans hMktMag
  have hAdlSet : (sSet.readU64 (mData + if sSet.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat := by
    rw [hSetSide, show sClk.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) from hClkLp8 LegOff.side (by decide), hSetMKeepS _ (by split <;> decide) (by split <;> decide)]
    by_cases hL : (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true
    · simp only [hL, ↓reduceIte]; exact hAdlLLe
    · simp only [hL, Bool.false_eq_true, ↓reduceIte]; exact hAdlSLe
  have hSetRawS : sSet.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := hSetRaw.trans (hClkLp64 LegOff.rawBasis (by decide))
  have hSetActS : sSet.readU8 (lp + LegOff.active) ≠ 0 := by rw [hSetAct]; change sClk.mem (lp + LegOff.active) ≠ 0; rw [hClkLp8 LegOff.active (by decide)]; exact hAct
  have hSetSideS : sSet.readU8 (lp + LegOff.side) ≠ SIDE_FLAT := by rw [hSetSide]; change sClk.mem (lp + LegOff.side) ≠ _; rw [hClkLp8 LegOff.side (by decide)]; exact hSideNe
  have hSetMktS : accKey s mkt = readPubkey sSet (lp + LegOff.market) := by rw [hSetMkt, eqHi_pk hClkHi hLpV (by decide)]; exact hLegMkt
  have hSetLO : sSet.readU64 (mData + MktOff.lastOracleSlot) = sClk.readU64 (mData + MktOff.lastOracleSlot) := hSetMKeep MktOff.lastOracleSlot (by decide) (by decide)
  have hAdlSetEqClk : sSet.readU64 (mData + if sSet.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) =
      sClk.readU64 (mData + if sClk.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) := by
    rw [hSetSide]; exact hSetMKeep _ (by split <;> decide) (by split <;> decide)
  obtain ⟨sFr, hFrOk, hFrLo, hFrHi, hFrHiMem⟩ :=
    clearDeadLeg_crossMargin_fresh_cm hParse hSetSp.1 hSetSp.2 hDexHi hDNW hMktHi hMNW hPflHi hFNW hDisjDM hDisjDF hDisjMF hSlot
      hMktKeyHi hMetaDisj hSetOutS hSetMKeepS hMktOwn hMktLen hSetMag hSetMktS hSetActS hSetSideS (by rw [hSetRawS]; exact hRawPos)
      hSetBk (by rw [hSetEK, hSetSide]; exact (hSetMKeep _ (by split <;> decide) (by split <;> decide)).symm) (by rw [hSetPO, hSetLO]) hSetRS
      (by dsimp only; rw [hSetCM, hSetRaw, hAdlSetEqClk, hSetMKeep MktOff.markPrice (by decide) (by decide), hSetMKeep MktOff.mmBps (by decide) (by decide), hSetMKeep MktOff.minMm (by decide) (by decide)])
      (fun h => (hSetSfZ h).1) hAdlSet (by rw [hSetRawS, hSetMKeepS MktOff.markPrice (by decide) (by decide)]; exact hSyncB.1)
      (by rw [hSetRawS, hSetMKeepS MktOff.markPrice (by decide) (by decide), hSetMKeepS MktOff.mmBps (by decide) (by decide)]; exact hSyncB.2.1)
      hLen hPidB hMktAccB hTrB hTrDisj hTrNeMkt hTrChain hOtherFresh
  exact ⟨sfSet, sClk, sSet, sFr, hClkOk, hClkHi, hClkFind, hClkLp8 LegOff.side (by decide), hClkLp64 LegOff.rawBasis (by decide), hSetOk,
    hFrOk, hFrLo, hFrHi, hFrHiMem, hSetOutS, hSetMKeepS, hSetActS, by rw [hSetMkt, eqHi_pk hClkHi hLpV (by decide)], hSetRawS,
    by rw [hSet5Ov, hClkD64 DexOff.totalCapital (by decide), hClkD64 DexOff.totalInsurance (by decide), hClkD64 DexOff.totalResidual (by decide), hClkD64 DexOff.totalRewards (by decide), hClkD64 DexOff.totalBuffer (by decide)],
    hSetMR, hSetMI, hSetMB, hSetRew,
    by dsimp only [posPnl0]; rw [← hClkM64 MktOff.totalPosPnl (by decide), ← hClkLp64 LegOff.posPnl (by decide)]; exact hSetTP,
    by rw [← hClkD64 DexOff.totalCapital (by decide), ← hClkF64 PflOff.capital (by decide), ← hClkF64 PflOff.totalLockedMm (by decide)]; exact hSetCapDeb,
    Nat.le_trans hSetDCLe (by rw [hClkD64 DexOff.totalCapital (by decide)]; exact Nat.le_refl _),
    Nat.le_trans hSetFCapLe (by rw [hClkF64 PflOff.capital (by decide), hClkF64 PflOff.totalLockedMm (by decide)]; exact Nat.le_refl _),
    hSetLkLe, hSetSB⟩

private theorem step4_t1_cm {fData slotIdx : UInt64} {sCls : SvmState} :
    let lp := Program.legPtrAt fData slotIdx
    ∃ sT1 : SvmState, storeU8 lp LegOff.side SIDE_FLAT sCls = .ok () sT1 ∧ sT1.stackSp = sCls.stackSp ∧
      (∀ x, x ≠ lp + LegOff.side → sT1.mem x = sCls.mem x) ∧ sT1.readU8 (lp + LegOff.side) = SIDE_FLAT :=
  ⟨sCls.writeU8 (Program.legPtrAt fData slotIdx + LegOff.side) SIDE_FLAT, rfl, rfl, fun x hx => mem_writeU8_ne _ _ x _ hx,
    by dsimp only [SvmState.writeU8, SvmState.readU8]; exact ite_eq_left (beq_self_eq_true _)⟩

private theorem step4_t2_cm {fData slotIdx : UInt64} {sT1 : SvmState} (hf : PflPtrValid fData) (hSlot : slotIdx.toNat < 8) :
    let lp := Program.legPtrAt fData slotIdx
    ∃ sT2 : SvmState, storeU64 lp LegOff.rawBasis 0 sT1 = .ok () sT2 ∧ sT2.stackSp = sT1.stackSp ∧
      (∀ x, ¬ inSpan (lp + LegOff.rawBasis) 8 x → sT2.mem x = sT1.mem x) ∧ sT2.readU64 (lp + LegOff.rawBasis) = 0 :=
  have hLpV := legPtrAt_spanValid hf hSlot
  ⟨sT1.writeU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) 0, rfl, rfl,
    fun x hx => mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 hx, SvmState.readU64_writeU64_same _ _ _⟩

private theorem step4_t3_cm {mData act0 : UInt64} {sT2 : SvmState} (hm : MktPtrValid mData)
    (hAct : sT2.readU64 (mData + MktOff.activeLegs) = act0) (hActGe1 : 1 ≤ act0.toNat) :
    ∃ sT3 : SvmState, Program.subU64At mData MktOff.activeLegs 1 sT2 = .ok () sT3 ∧ sT3.stackSp = sT2.stackSp ∧
      (∀ x, ¬ inSpan (mData + MktOff.activeLegs) 8 x → sT3.mem x = sT2.mem x) ∧
      (sT3.readU64 (mData + MktOff.activeLegs)).toNat = act0.toNat - 1 :=
  ⟨sT2.writeU64 (mData + MktOff.activeLegs) (sT2.readU64 (mData + MktOff.activeLegs) - 1),
    (prog_subU64At_ok_iff mData MktOff.activeLegs 1 sT2 _).mpr ⟨by rw [hAct, show (1 : UInt64).toNat = 1 from rfl]; exact hActGe1, rfl⟩, rfl,
    fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 hx,
    by rw [SvmState.readU64_writeU64_same sT2 (mData + MktOff.activeLegs) _, hAct]; exact u64_sub_toNat_noWrap hActGe1⟩

private theorem step4_writes_cm {dData mData fData slotIdx act0 : UInt64} {sCls : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hSlot : slotIdx.toNat < 8)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hClsAct : sCls.readU64 (mData + MktOff.activeLegs) = act0) (hActGe1 : 1 ≤ act0.toNat) :
    let lp := Program.legPtrAt fData slotIdx
    ∃ sT3 : SvmState,
      (do storeU8 lp LegOff.side SIDE_FLAT; storeU64 lp LegOff.rawBasis 0; Program.subU64At mData MktOff.activeLegs 1) sCls = .ok () sT3 ∧
      sT3.stackSp = sCls.stackSp ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW dData x → ¬ CrossClearMktW mData x → ¬ CrossClearPflW fData slotIdx x → sT3.mem x = sCls.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 288 ∨ 296 ≤ o.toNat) → sT3.readU64 (mData + o) = sCls.readU64 (mData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 136 → sT3.readU64 (dData + o) = sCls.readU64 (dData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 144 → sT3.readU64 (fData + o) = sCls.readU64 (fData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 104 → (o.toNat + 8 ≤ 1 ∨ (2 ≤ o.toNat ∧ o.toNat + 8 ≤ 48) ∨ 56 ≤ o.toNat) → sT3.readU64 (lp + o) = sCls.readU64 (lp + o)) ∧
      sT3.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ sT3.readU64 (lp + LegOff.rawBasis) = 0 ∧
      sT3.mem (lp + LegOff.active) = sCls.mem (lp + LegOff.active) ∧
      readPubkey sT3 (lp + LegOff.market) = readPubkey sCls (lp + LegOff.market) ∧
      (sT3.readU64 (mData + MktOff.activeLegs)).toNat = act0.toNat - 1 := by
  intro lp
  have hLpV := legPtrAt_spanValid hf hSlot
  have hHdrV : SpanValid fData PflOff.headerSize := ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hLpN := legPtrAt_toNat hf hSlot
  have hDisjLM : spansDisjoint lp PflOff.legStride mData MktOff.size := spansDisjoint_symm (by
    have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MktOff.size.toNat = 464 := rfl
    unfold spansDisjoint at hDisjMF ⊢; rw [hLpN]; rcases hDisjMF with h | h <;> omega)
  have hInSide : inSpan (lp + LegOff.side) 1 (lp + LegOff.side) :=
    ⟨Nat.le_refl _, by rw [(hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.lt_succ_self _⟩
  have hInAct : inSpan (lp + LegOff.active) 1 (lp + LegOff.active) :=
    ⟨Nat.le_refl _, by rw [(hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).1, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.lt_succ_self _⟩
  obtain ⟨sT1, hS1Ok, hS1Sp, hS1Mem, hS1Side⟩ := step4_t1_cm (fData := fData) (slotIdx := slotIdx) (sCls := sCls)
  have hT1ActM : sT1.readU64 (mData + MktOff.activeLegs) = act0 :=
    (readU64_eq_of_memEqRange (hm.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
      hS1Mem x fun e => not_inSpan_of_spansDisjoint hDisjMF
        (crossClearPflW_sub hf hSlot (Or.inr (Or.inr (by subst e; exact hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide) hInSide))))
        (hm.inSpan_sub (by decide) hx)).trans hClsAct
  obtain ⟨sT2, hS2Ok, hS2Sp, hS2Out, hS2Raw0⟩ := step4_t2_cm (sT1 := sT1) hf hSlot
  have hS2Side : sT2.readU8 (lp + LegOff.side) = SIDE_FLAT :=
    (hS2Out _ (spanValid_field_disj hLpV (w1 := 1) (by decide) (by decide) (by decide) hInSide)).trans hS1Side
  have hS2MktAct : sT2.readU64 (mData + MktOff.activeLegs) = act0 :=
    (readU64_eq_of_memEqRange (hm.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
      hS2Out x fun hi => not_inSpan_of_spansDisjoint hDisjMF
        (crossClearPflW_sub hf hSlot (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hi))))
        (hm.inSpan_sub (by decide) hx)).trans hT1ActM
  obtain ⟨sT3, hS3Ok, hS3Sp, hS3Out, hS3ActM⟩ := step4_t3_cm hm hS2MktAct hActGe1
  have hStep4Ok : (do storeU8 lp LegOff.side SIDE_FLAT; storeU64 lp LegOff.rawBasis 0; Program.subU64At mData MktOff.activeLegs 1) sCls = .ok () sT3 :=
    step_ok hS1Ok (step_ok hS2Ok hS3Ok)
  have hOut : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW dData x → ¬ CrossClearMktW mData x → ¬ CrossClearPflW fData slotIdx x → sT3.mem x = sCls.mem x :=
    fun x _ _ hm0 hp0 => (hS3Out x fun hi => hm0 (Or.inr (Or.inr (Or.inr (Or.inl hi))))).trans
      ((hS2Out x fun hi => hp0 (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hi)))).trans
      (hS1Mem x fun e => hp0 (Or.inr (Or.inr (by subst e; exact hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide) hInSide)))))
  have hT3Read : ∀ {b o n : UInt64}, SpanValid b n → o.toNat + 8 ≤ n.toNat →
      (∀ x, inSpan (b + o) 8 x → ¬ inSpan (mData + MktOff.activeLegs) 8 x ∧ ¬ inSpan (lp + LegOff.rawBasis) 8 x ∧ x ≠ lp + LegOff.side) →
      sT3.readU64 (b + o) = sCls.readU64 (b + o) := fun {b o _} hb ho hdisj =>
    readU64_eq_of_memEqRange (hb.off_noWrap ho (by decide)).2.1 fun x hx =>
      (hS3Out x (hdisj x hx).1).trans ((hS2Out x (hdisj x hx).2.1).trans (hS1Mem x (hdisj x hx).2.2))
  have hM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 288 ∨ 296 ≤ o.toNat) → sT3.readU64 (mData + o) = sCls.readU64 (mData + o) := fun o ho hsep =>
    hT3Read hm ho fun x hx =>
      ⟨spanValid_field_disj hm ho (by decide) (by have h288 : MktOff.activeLegs.toNat = 288 := rfl
                                                  have h8u : (8 : UInt64).toNat = 8 := rfl
                                                  simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq, h288, h8u]; exact hsep) hx,
       fun hi => not_inSpan_of_spansDisjoint hDisjMF (crossClearPflW_sub hf hSlot (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hi)))) (hm.inSpan_sub ho hx),
       fun e => not_inSpan_of_spansDisjoint hDisjMF (crossClearPflW_sub hf hSlot (Or.inr (Or.inr (by subst e; exact hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide) hInSide)))) (hm.inSpan_sub ho hx)⟩
  have hD : ∀ o : UInt64, o.toNat + 8 ≤ 136 → sT3.readU64 (dData + o) = sCls.readU64 (dData + o) := fun o ho =>
    hT3Read hd ho fun x hx =>
      ⟨fun hi => not_inSpan_of_spansDisjoint hDisjDM (hm.inSpan_sub (by decide) hi) (hd.inSpan_sub ho hx),
       fun hi => not_inSpan_of_spansDisjoint hDisjDF (crossClearPflW_sub hf hSlot (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hi)))) (hd.inSpan_sub ho hx),
       fun e => not_inSpan_of_spansDisjoint hDisjDF (crossClearPflW_sub hf hSlot (Or.inr (Or.inr (by subst e; exact hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide) hInSide)))) (hd.inSpan_sub ho hx)⟩
  have hF : ∀ o : UInt64, o.toNat + 8 ≤ 144 → sT3.readU64 (fData + o) = sCls.readU64 (fData + o) := fun o ho =>
    hT3Read hHdrV ho fun x hx =>
      ⟨fun hi => not_inSpan_of_spansDisjoint hDisjMF ⟨(hHdrV.inSpan_sub ho hx).1, by have := (hHdrV.inSpan_sub ho hx).2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩ (hm.inSpan_sub (by decide) hi),
       fun hi => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hSlot) (hLpV.inSpan_sub (by decide) hi) (hHdrV.inSpan_sub ho hx),
       fun e => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hSlot) (by subst e; exact hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide) hInSide) (hHdrV.inSpan_sub ho hx)⟩
  have hLp : ∀ o : UInt64, o.toNat + 8 ≤ 104 → (o.toNat + 8 ≤ 1 ∨ (2 ≤ o.toNat ∧ o.toNat + 8 ≤ 48) ∨ 56 ≤ o.toNat) → sT3.readU64 (lp + o) = sCls.readU64 (lp + o) := fun o ho hsep =>
    hT3Read hLpV (by have : PflOff.legStride.toNat = 104 := rfl; omega) fun x hx =>
      ⟨fun hi => not_inSpan_of_spansDisjoint hDisjMF (crossClearPflW_sub hf hSlot (Or.inr (Or.inr (hLpV.inSpan_sub (off := o) (w := 8) (by change o.toNat + 8 ≤ 104; exact ho) hx)))) (hm.inSpan_sub (by decide) hi),
       fun hi => by
         have a := hx.1; have b := hx.2; have c := hi.1; have d := hi.2
         rw [(hLpV.off_noWrap (off := o) (w := 8) (by change o.toNat + 8 ≤ 104; exact ho) (by decide)).1] at a b
         rw [(hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).1] at c d
         change lp.toNat + o.toNat ≤ x.toNat at a; change x.toNat < lp.toNat + o.toNat + 8 at b
         change lp.toNat + 48 ≤ x.toNat at c; change x.toNat < lp.toNat + 48 + 8 at d
         rcases hsep with h | ⟨_, h⟩ | h <;> omega,
       fun e => by
         have a := hx.1; have b := hx.2
         rw [e, (hLpV.off_noWrap (off := o) (w := 8) (by change o.toNat + 8 ≤ 104; exact ho) (by decide)).1,
           (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1] at a b
         change lp.toNat + o.toNat ≤ lp.toNat + 1 at a; change lp.toNat + 1 < lp.toNat + o.toNat + 8 at b
         rcases hsep with h | ⟨_, _⟩ | _ <;> omega⟩
  have hSide : sT3.readU8 (lp + LegOff.side) = SIDE_FLAT :=
    (hS3Out _ fun hi => not_inSpan_of_spansDisjoint hDisjMF (crossClearPflW_sub hf hSlot (Or.inr (Or.inr (hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide) hInSide)))) (hm.inSpan_sub (by decide) hi)).trans hS2Side
  have hRaw0 : sT3.readU64 (lp + LegOff.rawBasis) = 0 :=
    (readU64_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
      hS3Out x fun hi => not_inSpan_of_spansDisjoint hDisjMF (crossClearPflW_sub hf hSlot (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hx)))) (hm.inSpan_sub (by decide) hi)).trans hS2Raw0
  have hAct : sT3.mem (lp + LegOff.active) = sCls.mem (lp + LegOff.active) :=
    (hS3Out _ fun hi => not_inSpan_of_spansDisjoint hDisjMF (crossClearPflW_sub hf hSlot (Or.inr (Or.inr (hLpV.inSpan_sub (w := 1) (by decide) hInAct)))) (hm.inSpan_sub (by decide) hi)).trans
    ((hS2Out _ (spanValid_field_disj hLpV (w1 := 1) (by decide) (by decide) (by decide) hInAct)).trans
    (hS1Mem _ fun e => by
      have h0 : (lp + LegOff.active).toNat = lp.toNat := by change (lp + 0).toNat = lp.toNat; rw [u64_add_0]
      rw [e, (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1] at h0
      change lp.toNat + 1 = lp.toNat at h0; omega))
  have hMkt : readPubkey sT3 (lp + LegOff.market) = readPubkey sCls (lp + LegOff.market) :=
    readPubkey_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
      (hS3Out x fun hi => not_inSpan_of_spansDisjoint hDisjMF (crossClearPflW_sub hf hSlot (Or.inr (Or.inr (hLpV.inSpan_sub (off := LegOff.market) (w := 32) (by decide) hx)))) (hm.inSpan_sub (by decide) hi)).trans
      ((hS2Out x (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)).trans
      (hS1Mem x fun e => by have h1 := hx.1; rw [e, (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1, (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).1] at h1; change lp.toNat + 16 ≤ lp.toNat + 1 at h1; omega))
  exact ⟨sT3, hStep4Ok, hS3Sp.trans (hS2Sp.trans hS1Sp), hOut, hM, hD, hF, hLp, hSide, hRaw0, hAct, hMkt, hS3ActM⟩

private theorem op13_cm_close_to_t3 {dData mData fData slotIdx : Ptr} {s sSet sFr : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hSlot : slotIdx.toNat < 8)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hFrLo : 64 ≤ sFr.stackSp.toNat) (hFrHi : sFr.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFrHiMem : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sFr.mem x = sSet.mem x)
    (hSetOutS : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW dData x → ¬ CrossClearMktW mData x → ¬ CrossClearPflW fData slotIdx x → sSet.mem x = s.mem x)
    (hSetMKeepS : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → sSet.readU64 (mData + o) = s.readU64 (mData + o))
    (hSetActS : sSet.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hRawPos : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hAdlLLe : (s.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlSLe : (s.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hActGe1 : 1 ≤ (s.readU64 (mData + MktOff.activeLegs)).toNat)
    (hRawLeSide : let lp := Program.legPtrAt fData slotIdx
                  let rOff := if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort
                  (s.readU64 (lp + LegOff.rawBasis)).toNat ≤ (s.readU64 (mData + rOff)).toNat)
    (hOiLeSide : let lp := Program.legPtrAt fData slotIdx
                 let isL := s.readU8 (lp + LegOff.side) == SIDE_LONG
                 (s.readU64 (mData + if isL then MktOff.oiLong else MktOff.oiShort)).toNat ≤
                   (s.readU64 (mData + if isL then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat) :
    let lp := Program.legPtrAt fData slotIdx
    let isL := s.readU8 (lp + LegOff.side) == SIDE_LONG
    let oiOff := if isL then MktOff.oiLong else MktOff.oiShort
    let rOff := if isL then MktOff.rawBasisLong else MktOff.rawBasisShort
    let otherOiOff := if isL then MktOff.oiShort else MktOff.oiLong
    let otherROff := if isL then MktOff.rawBasisShort else MktOff.rawBasisLong
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let oiSide0 := s.readU64 (mData + oiOff); let rSide0 := s.readU64 (mData + rOff); let act0 := s.readU64 (mData + MktOff.activeLegs)
    let oiRedNat := if oiSide0.toNat = 0 ∨ rSide0.toNat = 0 then 0 else if rawB.toNat = rSide0.toNat then oiSide0.toNat else mulDivNat rawB.toNat oiSide0.toNat rSide0.toNat
    ∃ sCls sT3 : SvmState,
      Program.closeSingleLegSide mData oiOff rOff (if isL then MktOff.adlLong else MktOff.adlShort) rawB true sFr = .ok () sCls ∧
      (do storeU8 lp LegOff.side SIDE_FLAT; storeU64 lp LegOff.rawBasis 0; Program.subU64At mData MktOff.activeLegs 1) sCls = .ok () sT3 ∧
      48 ≤ sT3.stackSp.toNat ∧ sT3.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW dData x → ¬ CrossClearMktW mData x → ¬ CrossClearPflW fData slotIdx x → sT3.mem x = s.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 136 → sT3.readU64 (dData + o) = sSet.readU64 (dData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 208 ∨ (256 ≤ o.toNat ∧ (o.toNat + 8 ≤ 288 ∨ 296 ≤ o.toNat))) → sT3.readU64 (mData + o) = sSet.readU64 (mData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 144 → sT3.readU64 (fData + o) = sSet.readU64 (fData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 104 → (o.toNat + 8 ≤ 1 ∨ (2 ≤ o.toNat ∧ o.toNat + 8 ≤ 48) ∨ 56 ≤ o.toNat) → sT3.readU64 (lp + o) = sSet.readU64 (lp + o)) ∧
      sT3.readU8 (lp + LegOff.active) ≠ 0 ∧ sT3.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ sT3.readU64 (lp + LegOff.rawBasis) = 0 ∧
      readPubkey sT3 (lp + LegOff.market) = readPubkey sSet (lp + LegOff.market) ∧
      (sT3.readU64 (mData + MktOff.activeLegs)).toNat = act0.toNat - 1 ∧
      sT3.readU64 (mData + rOff) = rSide0 - rawB ∧ (sT3.readU64 (mData + oiOff)).toNat = oiSide0.toNat - oiRedNat ∧
      sT3.readU64 (mData + otherOiOff) = s.readU64 (mData + otherOiOff) ∧
      sT3.readU64 (mData + otherROff) = s.readU64 (mData + otherROff) ∧
      (sT3.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat ∧ (sT3.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat := by
  intro lp isL oiOff rOff otherOiOff otherROff rawB oiSide0 rSide0 act0 oiRedNat
  have hLpV := legPtrAt_spanValid hf hSlot
  have hHdrV : SpanValid fData PflOff.headerSize := ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hFrOutS : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW dData x → ¬ CrossClearMktW mData x → ¬ CrossClearPflW fData slotIdx x → sFr.mem x = s.mem x :=
    fun x hx hd0 hm0 hp0 => (hFrHiMem x hx).trans (hSetOutS x hx hd0 hm0 hp0)
  have hFrM64 : ∀ o : UInt64, o.toNat + 8 ≤ 464 → sFr.readU64 (mData + o) = sSet.readU64 (mData + o) := fun o ho => eqHi_u64 hFrHiMem hm ho
  have hAdlOffB : 208 ≤ (if isL then MktOff.adlLong else MktOff.adlShort).toNat ∧ (if isL then MktOff.adlLong else MktOff.adlShort).toNat + 8 ≤ 256 := by dsimp only [isL]; split <;> decide
  have hOiOffB : 208 ≤ oiOff.toNat ∧ oiOff.toNat + 8 ≤ 256 := by dsimp only [oiOff, isL]; split <;> decide
  have hROffB : 208 ≤ rOff.toNat ∧ rOff.toNat + 8 ≤ 256 := by dsimp only [rOff, isL]; split <;> decide
  have hDisjOR : oiOff.toNat + 8 ≤ rOff.toNat ∨ rOff.toNat + 8 ≤ oiOff.toNat := by dsimp only [oiOff, rOff, isL]; split <;> decide
  have hDisjOA : oiOff.toNat + 8 ≤ (if isL then MktOff.adlLong else MktOff.adlShort).toNat ∨ (if isL then MktOff.adlLong else MktOff.adlShort).toNat + 8 ≤ oiOff.toNat := by dsimp only [oiOff, isL]; split <;> decide
  have hDisjRA : rOff.toNat + 8 ≤ (if isL then MktOff.adlLong else MktOff.adlShort).toNat ∨ (if isL then MktOff.adlLong else MktOff.adlShort).toNat + 8 ≤ rOff.toNat := by dsimp only [rOff, isL]; split <;> decide
  obtain ⟨sCls, hClsOk, hClsSt, hClsOutM, hClsKeepM, hClsRSub, hClsOiSub, _, hClsAdl, _⟩ :=
    closeSingleLegSide_winddown_cm ⟨by omega, hFrHi⟩ hm hOiOffB hROffB hAdlOffB hDisjOR hDisjOA hDisjRA hRawPos
      (by rw [hFrM64 rOff (by omega), hSetMKeepS rOff (by omega) (by dsimp only [rOff, isL]; split <;> decide)]; exact hRawLeSide)
      (by rw [hFrM64 oiOff (by omega), hFrM64 rOff (by omega), hSetMKeepS oiOff (by omega) (by dsimp only [oiOff, isL]; split <;> decide),
              hSetMKeepS rOff (by omega) (by dsimp only [rOff, isL]; split <;> decide)]; exact hOiLeSide)
  have hFrActEq : sFr.readU64 (mData + MktOff.activeLegs) = act0 := (hFrM64 MktOff.activeLegs (by decide)).trans (hSetMKeepS MktOff.activeLegs (by decide) (by decide))
  have hClsAct : sCls.readU64 (mData + MktOff.activeLegs) = act0 := by
    rw [hClsKeepM MktOff.activeLegs (by decide) (by dsimp only [oiOff, isL]; split <;> decide)
          (by dsimp only [rOff, isL]; split <;> decide) (by dsimp only [isL]; split <;> decide), hFrActEq]
  obtain ⟨sT3, hStep4Ok, hT3SpEq, hT3OutC, hT3_of_clsM, hT3DC, hT3FC, hT3LpC, hT3Side, hT3Raw0, hT3ActC, hT3MktC, hT3ActEq⟩ :=
    step4_writes_cm hd hm hf hSlot hDisjDM hDisjDF hDisjMF hClsAct hActGe1
  have hT3Out : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW dData x → ¬ CrossClearMktW mData x → ¬ CrossClearPflW fData slotIdx x → sT3.mem x = s.mem x :=
    fun x hx hd0 hm0 hp0 => (hT3OutC x hx hd0 hm0 hp0).trans ((hClsOutM x hx hm0).trans (hFrOutS x hx hd0 hm0 hp0))
  have hClsOutHi : ∀ {b o n : UInt64}, SpanValid b n → o.toNat + 8 ≤ n.toNat → (∀ x, inSpan b n x → ¬ CrossClearMktW mData x) →
      sCls.readU64 (b + o) = sSet.readU64 (b + o) := fun {b o n} hb ho hdisj =>
    readU64_eq_of_memEqRange (hb.off_noWrap ho (by decide)).2.1 fun x hx => (hClsOutM x (Nat.le_trans hb.1 (hb.inSpan_sub ho hx).1) (hdisj x (hb.inSpan_sub ho hx))).trans
      (hFrHiMem x (Nat.le_trans hb.1 (hb.inSpan_sub ho hx).1))
  have hT3MKeep : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 208 ∨ (256 ≤ o.toNat ∧ (o.toNat + 8 ≤ 288 ∨ 296 ≤ o.toNat))) → sT3.readU64 (mData + o) = sSet.readU64 (mData + o) := fun o ho hsep =>
    (hT3_of_clsM o ho (by rcases hsep with h | ⟨_, h⟩; exact Or.inl (by omega); exact h)).trans
    ((hClsKeepM o ho (by rcases hsep with h | ⟨h, _⟩ <;> omega)
      (by rcases hsep with h | ⟨h, _⟩ <;> omega)
      (by rcases hsep with h | ⟨h, _⟩ <;> omega)).trans (hFrM64 o ho))
  have hT3D : ∀ o : UInt64, o.toNat + 8 ≤ 136 → sT3.readU64 (dData + o) = sSet.readU64 (dData + o) := fun o ho =>
    (hT3DC o ho).trans (hClsOutHi hd ho fun x hx hm0 => not_inSpan_of_spansDisjoint hDisjDM (crossClearMktW_sub hm hm0) hx)
  have hT3F : ∀ o : UInt64, o.toNat + 8 ≤ 144 → sT3.readU64 (fData + o) = sSet.readU64 (fData + o) := fun o ho =>
    (hT3FC o ho).trans (hClsOutHi hHdrV ho fun x hx hm0 => not_inSpan_of_spansDisjoint hDisjMF ⟨hx.1, by have := hx.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩ (crossClearMktW_sub hm hm0))
  have hT3Lp : ∀ o : UInt64, o.toNat + 8 ≤ 104 → (o.toNat + 8 ≤ 1 ∨ (2 ≤ o.toNat ∧ o.toNat + 8 ≤ 48) ∨ 56 ≤ o.toNat) → sT3.readU64 (lp + o) = sSet.readU64 (lp + o) := fun o ho hsep =>
    (hT3LpC o ho hsep).trans (hClsOutHi hLpV (by have : PflOff.legStride.toNat = 104 := rfl; omega) fun x hx hm0 =>
      not_inSpan_of_spansDisjoint hDisjMF (crossClearPflW_sub hf hSlot (Or.inr (Or.inr hx))) (crossClearMktW_sub hm hm0))
  have hT3Act : sT3.readU8 (lp + LegOff.active) ≠ 0 := by
    have hInA : inSpan (lp + LegOff.active) 1 (lp + LegOff.active) :=
      ⟨Nat.le_refl _, by rw [(hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).1, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.lt_succ_self _⟩
    change sT3.mem (lp + LegOff.active) ≠ 0
    rw [hT3ActC, hClsOutM _ (Nat.le_trans hLpV.1 (hLpV.inSpan_sub (w := 1) (by decide) hInA).1) fun hm0 =>
          not_inSpan_of_spansDisjoint hDisjMF (crossClearPflW_sub hf hSlot (Or.inr (Or.inr (hLpV.inSpan_sub (w := 1) (by decide) hInA)))) (crossClearMktW_sub hm hm0),
        hFrHiMem _ (Nat.le_trans hLpV.1 (hLpV.inSpan_sub (w := 1) (by decide) hInA).1)]
    exact hSetActS
  have hT3Mkt : readPubkey sT3 (lp + LegOff.market) = readPubkey sSet (lp + LegOff.market) :=
    hT3MktC.trans (readPubkey_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
      (hClsOutM x (Nat.le_trans hLpV.1 (hLpV.inSpan_sub (by decide) hx).1) fun hm0 =>
        not_inSpan_of_spansDisjoint hDisjMF (crossClearPflW_sub hf hSlot (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hx)))) (crossClearMktW_sub hm hm0)).trans
      (hFrHiMem x (Nat.le_trans hLpV.1 (hLpV.inSpan_sub (by decide) hx).1)))
  refine ⟨sCls, sT3, hClsOk, hStep4Ok, by rw [hT3SpEq]; have hC1 := hClsSt.1; omega, Nat.le_trans (by rw [hT3SpEq]; exact hClsSt.2) hFrHi,
    hT3Out, hT3D, hT3MKeep, hT3F, hT3Lp, hT3Act, hT3Side, hT3Raw0, hT3Mkt, hT3ActEq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT3_of_clsM rOff (by dsimp only [rOff, isL]; split <;> decide) (by dsimp only [rOff, isL]; split <;> decide), hClsRSub, hFrM64 rOff (by omega), hSetMKeepS rOff (by omega) (by dsimp only [rOff, isL]; split <;> decide)]
  · rw [hT3_of_clsM oiOff (by dsimp only [oiOff, isL]; split <;> decide) (by dsimp only [oiOff, isL]; split <;> decide), hClsOiSub, hFrM64 oiOff (by omega), hFrM64 rOff (by omega), hSetMKeepS oiOff (by omega) (by dsimp only [oiOff, isL]; split <;> decide), hSetMKeepS rOff (by omega) (by dsimp only [rOff, isL]; split <;> decide)]
  · rw [hT3_of_clsM otherOiOff (by dsimp only [otherOiOff, isL]; split <;> decide) (by dsimp only [otherOiOff, isL]; split <;> decide),
        hClsKeepM otherOiOff (by dsimp only [otherOiOff, isL]; split <;> decide) (by dsimp only [otherOiOff, oiOff, isL]; split <;> decide)
          (by dsimp only [otherOiOff, rOff, isL]; split <;> decide) (by dsimp only [otherOiOff, isL]; split <;> decide),
        hFrM64 otherOiOff (by dsimp only [otherOiOff, isL]; split <;> decide), hSetMKeepS otherOiOff (by dsimp only [otherOiOff, isL]; split <;> decide) (by dsimp only [otherOiOff, isL]; split <;> decide)]
  · rw [hT3_of_clsM otherROff (by dsimp only [otherROff, isL]; split <;> decide) (by dsimp only [otherROff, isL]; split <;> decide),
        hClsKeepM otherROff (by dsimp only [otherROff, isL]; split <;> decide) (by dsimp only [otherROff, oiOff, isL]; split <;> decide)
          (by dsimp only [otherROff, rOff, isL]; split <;> decide) (by dsimp only [otherROff, isL]; split <;> decide),
        hFrM64 otherROff (by dsimp only [otherROff, isL]; split <;> decide), hSetMKeepS otherROff (by dsimp only [otherROff, isL]; split <;> decide) (by dsimp only [otherROff, isL]; split <;> decide)]
  · rw [hT3_of_clsM MktOff.adlLong (by decide) (by decide)]
    by_cases hL : isL = true
    · simp only [hL, ↓reduceIte] at hClsAdl; exact hClsAdl
    · have hL' := hL; dsimp only [isL] at hL'
      rw [hClsKeepM MktOff.adlLong (by decide) (by dsimp only [oiOff, isL]; simp only [hL', Bool.false_eq_true, ↓reduceIte]; decide) (by dsimp only [rOff, isL]; simp only [hL', Bool.false_eq_true, ↓reduceIte]; decide) (by simp only [hL, Bool.false_eq_true, ↓reduceIte]; decide), hFrM64 MktOff.adlLong (by decide), hSetMKeepS MktOff.adlLong (by decide) (by decide)]; exact hAdlLLe
  · rw [hT3_of_clsM MktOff.adlShort (by decide) (by decide)]
    by_cases hL : isL = true
    · have hL' := hL; dsimp only [isL] at hL'
      rw [hClsKeepM MktOff.adlShort (by decide) (by dsimp only [oiOff, isL]; simp only [hL', ↓reduceIte]; decide) (by dsimp only [rOff, isL]; simp only [hL', ↓reduceIte]; decide) (by simp only [hL, ↓reduceIte]; decide), hFrM64 MktOff.adlShort (by decide), hSetMKeepS MktOff.adlShort (by decide) (by decide)]; exact hAdlSLe
    · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hClsAdl; exact hClsAdl

/-- **Headline Theorem 1 (`op13_clearDeadLeg_crossMargin_trailing_succeeds`)**:
    On ANY cross-margin portfolio holding an unsettled OR bankrupt leg (`entryK ≠ kSide`,
    `sf > 0` allowed!) on wind-down Market `A` (`STATUS_WINDDOWN`) PLUS arbitrary active legs
    on other markets `B_1, ..., B_m` passed as trailing accounts (`n = 3 + trailAccs.length`)
    after same-slot freshness (`CrossOtherLegsFresh`), compiled `Program.handleClearDeadLeg`
    (and `Program.dispatch`) **SUCCEEDS** (NO `entryK = kSide ∨ noOtherActiveLegs` restriction!),
    clears the dead leg, decrements `activeLegs' = activeLegs - 1`, preserves DEX 5-bucket
    conservation & market/DEX invariants, and leaves all other legs & trailing accounts untouched! -/
theorem op13_clearDeadLeg_crossMargin_trailing_succeeds {input : Ptr} {s : SvmState}
    {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {slotIdx : UInt64}
    {trailAccs : List AccountView}
    (hParse    : parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s)
    (hSpLo     : 400 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDexHi    : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr dex).toNat)
    (hMktHi    : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat)
    (hPflHi    : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat)
    (hDNW      : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64)
    (hMNW      : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hFNW      : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM   : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjDF   : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDisjMF   : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDexWr    : s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0)
    (hMktWr    : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hPflWr    : s.readU8 (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hDexOwn   : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMag   : s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX)
    (hMktOwn   : accOwner s mkt = readPubkey s progId) (hMktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMktMag   : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hPflOwn   : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflMag   : s.readU32 (AccountView.dataPtr pfl + 0) = MAGIC_PORTFOLIO)
    (hMktDex   : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex))
    (hPflDex   : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hWD       : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN)
    (hSlot     : slotIdx.toNat < 8)
    (hAct      : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0)
    (hMid      : s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.marketId) =
                   s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hFirst    : ∀ j : Nat, j < slotIdx.toNat →
                   s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.active) = 0 ∨
                   s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.marketId) ≠
                     s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hMktKeyHi : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr mkt).toNat ∧ (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64)
    (hLegMkt   : accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market))
    (hSideNe   : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) ≠ SIDE_FLAT)
    (hRawPos   : 0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)).toNat)
    (hAdlLLe   : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlSLe   : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hActGe1   : 1 ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.activeLegs)).toNat)
    (hPnlLeT   : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.posPnl)).toNat ≤
                   (s.readU64 (AccountView.dataPtr mkt + MktOff.totalPosPnl)).toNat)
    (hBGe      : (s.readU64 (AccountView.dataPtr mkt + MktOff.buffer)).toNat ≤
                   (s.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer)).toNat)
    (hIGe      : (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat ≤
                   (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat)
    (hRGe      : (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat ≤
                   (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat)
    (hRewGe    : (s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued)).toNat ≤
                   (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat)
    (h5Ov      : (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
                 (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
                 (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat +
                 (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
                 (s.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer)).toNat < 2 ^ 64)
    (hFCapLeD  : (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
                 (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat ≤
                   (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hLockLe   : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)).toNat ≤
                   (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hSyncB    : Liveness.LegSyncBounds (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx
                   (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)) s)
    (hRawLeSide : let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
                  let rOff := if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort
                  (s.readU64 (lp + LegOff.rawBasis)).toNat ≤ (s.readU64 (AccountView.dataPtr mkt + rOff)).toNat)
    (hOiLeSide : let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
                 let isL := s.readU8 (lp + LegOff.side) == SIDE_LONG
                 (s.readU64 (AccountView.dataPtr mkt + if isL then MktOff.oiLong else MktOff.oiShort)).toNat ≤
                   (s.readU64 (AccountView.dataPtr mkt + if isL then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat)
    (hMetaDisj : CrossClearMetaDisj dex mkt pfl progId slotIdx)
    (hLen      : (s.readU64 input).toNat = 3 + trailAccs.length)
    (hPidB     : STACK_MEM_HI.toNat ≤ progId.toNat ∧ progId.toNat + 32 ≤ 2 ^ 64)
    (hMktAccB  : STACK_MEM_HI.toNat ≤ mkt.toNat ∧ mkt.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 ∧ mkt ≠ 0)
    (hTrB      : ∀ m ∈ trailAccs, STACK_MEM_HI.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 ∧ m ≠ 0)
    (hTrDisj   : ∀ m ∈ trailAccs, ∀ x, inSpan m (88 + MktOff.size) x →
                   ¬ CrossClearDexW (AccountView.dataPtr dex) x ∧
                   ¬ CrossClearMktW (AccountView.dataPtr mkt) x ∧
                   ¬ CrossClearPflW (AccountView.dataPtr pfl) slotIdx x)
    (hTrNeMkt  : ∀ m ∈ trailAccs, accKey s m ≠ accKey s mkt)
    (hTrChain  : trailAccs ≠ [] → ∀ ts, AccountView.nextCursor pfl s = .ok ts s → Liveness.TrailAccChain s ts trailAccs)
    (hOtherFresh : CrossOtherLegsFresh s (AccountView.dataPtr pfl) slotIdx mkt progId s.slot trailAccs) :
    let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
    let lp := Program.legPtrAt fData slotIdx
    let isL := s.readU8 (lp + LegOff.side) == SIDE_LONG
    let oiOff := if isL then MktOff.oiLong else MktOff.oiShort
    let rOff := if isL then MktOff.rawBasisLong else MktOff.rawBasisShort
    let otherOiOff := if isL then MktOff.oiShort else MktOff.oiLong
    let otherROff := if isL then MktOff.rawBasisShort else MktOff.rawBasisLong
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let oiSide0 := s.readU64 (mData + oiOff)
    let rSide0 := s.readU64 (mData + rOff)
    let act0 := s.readU64 (mData + MktOff.activeLegs)
    let posPnl0 := s.readU64 (lp + LegOff.posPnl)
    let oiRedNat := if oiSide0.toNat = 0 ∨ rSide0.toNat = 0 then 0
                    else if rawB.toNat = rSide0.toNat then oiSide0.toNat
                    else mulDivNat rawB.toNat oiSide0.toNat rSide0.toNat
    ∃ s', Program.handleClearDeadLeg input s = .ok () s' ∧
      (∀ n acc0, parseIxOnly input s = .ok (n, acc0, ix, progId) s →
        ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.clearDeadLeg → Program.dispatch input s = .ok () s') ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW dData x → ¬ CrossClearMktW mData x → ¬ CrossClearPflW fData slotIdx x → s'.mem x = s.mem x) ∧
      (∀ m ∈ trailAccs, ∀ x, inSpan m (88 + MktOff.size) x → s'.mem x = s.mem x) ∧
      (∀ j : Nat, j < 8 → j ≠ slotIdx.toNat → ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x → s'.mem x = s.mem x) ∧
      (s'.readU8 (lp + LegOff.active) = 0 ∨ (s'.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ s'.readU64 (lp + LegOff.rawBasis) = 0)) ∧
      (s'.readU64 (mData + MktOff.activeLegs)).toNat = act0.toNat - 1 ∧
      (s'.readU64 (mData + MktOff.activeLegs)).toNat < act0.toNat ∧
      s'.readU64 (mData + rOff) = rSide0 - rawB ∧
      (s'.readU64 (mData + rOff)).toNat = rSide0.toNat - rawB.toNat ∧
      (s'.readU64 (mData + rOff)).toNat < rSide0.toNat ∧
      (s'.readU64 (mData + oiOff)).toNat = oiSide0.toNat - oiRedNat ∧
      (s'.readU64 (mData + oiOff)).toNat ≤ (s'.readU64 (mData + rOff)).toNat ∧
      (rawB = rSide0 → (s'.readU64 (mData + oiOff)).toNat = 0 ∧ (s'.readU64 (mData + rOff)).toNat = 0) ∧
      s'.readU64 (mData + otherOiOff) = s.readU64 (mData + otherOiOff) ∧
      s'.readU64 (mData + otherROff) = s.readU64 (mData + otherROff) ∧
      (s'.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat ∧
      (s'.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat +
        (s'.readU64 (dData + DexOff.totalBuffer)).toNat =
        (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
        (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s'.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (dData + DexOff.totalInsurance)).toNat ∧
      (s'.readU64 (mData + MktOff.buffer)).toNat ≤ (s'.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (s'.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (s'.readU64 (dData + DexOff.totalRewards)).toNat ∧
      (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl0.toNat =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (if s'.readU8 (lp + LegOff.active) = 0 then 0 else (s'.readU64 (lp + LegOff.posPnl)).toNat) ∧
      ((s.readU64 (dData + DexOff.totalCapital)).toNat - (s'.readU64 (dData + DexOff.totalCapital)).toNat =
        ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat) -
        ((s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat)) ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (s'.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market)) ∧
      s'.readU64 (mData + 0) = s.readU64 (mData + 0) := by
  intro dData mData fData lp isL oiOff rOff otherOiOff otherROff rawB oiSide0 rSide0 act0 posPnl0 oiRedNat
  have hd : DexPtrValid dData := ⟨hDexHi, hDNW⟩
  have hm : MktPtrValid mData := ⟨hMktHi, hMNW⟩
  have hf : PflPtrValid fData := ⟨hPflHi, hFNW⟩
  have hLpV := legPtrAt_spanValid hf hSlot
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have ⟨hPIn, hGe3, hNDd, hNDm, hNDp, _, _, _⟩ := parseStrict3_implies_ixOnly_cm hParse
  obtain ⟨sfSet, sClk, sSet, sFr, hClkOk, hClkHi, hClkFind, hClkSide, hClkRaw, hSetOk, hFrOk, hFrLo, hFrHi, hFrHiMem,
      hSetOutS, hSetMKeepS, hSetActS, hSetMktS, hSetRawS, hSet5Ov, hSetMR, hSetMI, hSetMB, hSetRew, hSetTP,
      hSetCapDeb, hSetDCLe, hSetFCapLe, hSetLkLe, hSetSB⟩ :=
    op13_cm_settle_fresh hParse hSpLo hSpHi hDexHi hMktHi hPflHi hDNW hMNW hFNW hDisjDM hDisjDF hDisjMF
      hMktOwn hMktLen hMktMag hWD hSlot hAct hMid hFirst hMktKeyHi hLegMkt hSideNe hRawPos hAdlLLe hAdlSLe
      hPnlLeT hBGe hIGe hRGe hRewGe h5Ov hFCapLeD hLockLe hSyncB hMetaDisj hLen hPidB hMktAccB hTrB hTrDisj hTrNeMkt hTrChain hOtherFresh
  have hClkM64 : ∀ o : UInt64, o.toNat + 8 ≤ 464 → sClk.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho => eqHi_u64 hClkHi hm ho
  have hClkD64 : ∀ o : UInt64, o.toNat + 8 ≤ 136 → sClk.readU64 (dData + o) = s.readU64 (dData + o) := fun o ho => eqHi_u64 hClkHi hd ho
  have hClkF64 : ∀ o : UInt64, o.toNat + 8 ≤ 144 → sClk.readU64 (fData + o) = s.readU64 (fData + o) := fun o ho => eqHi_u64 hClkHi hHdrV ho
  have hClkLp64 : ∀ o : UInt64, o.toNat + 8 ≤ 104 → sClk.readU64 (lp + o) = s.readU64 (lp + o) := fun o ho => eqHi_u64 hClkHi hLpV ho
  have hFrLpMkt : readPubkey sFr (lp + LegOff.market) = readPubkey sSet (lp + LegOff.market) := eqHi_pk hFrHiMem hLpV (by decide)
  -- Step 4: closeSingleLegSide + storeU8 side SIDE_FLAT + storeU64 rawBasis 0 + subU64At activeLegs 1
  obtain ⟨sCls, sT3, hClsOk, hStep4Ok, hT3SpLo, hT3SpHi, hT3OutS, hT3D, hT3MKeepC, hT3FKeep, hT3LpKeep,
      hT3ActNZ, hT3Side, hT3Raw0, hT3Mkt, hT3ActEq, hT3R, hT3OiN, hT3OthOi, hT3OthR, hT3AdlL, hT3AdlS⟩ :=
    op13_cm_close_to_t3 hd hm hf hSlot hDisjDM hDisjDF hDisjMF hFrLo hFrHi hFrHiMem hSetOutS hSetMKeepS
      hSetActS hRawPos hAdlLLe hAdlSLe hActGe1 hRawLeSide hOiLeSide
  -- Step 5: syncLegMargins
  have hT3CapOv : (sT3.readU64 (fData + PflOff.capital)).toNat + (sT3.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
    rw [hT3FKeep PflOff.capital (by decide), hT3FKeep PflOff.totalLockedMm (by decide)]
    have : (s.readU64 (dData + DexOff.totalCapital)).toNat < 2 ^ 64 := (s.readU64 _).toNat_lt
    have hCL : (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ≤ (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat := hSetFCapLe
    dsimp only [dData, fData] at hFCapLeD ⊢; omega
  obtain ⟨sSy2, hSy2Ok, hSy2Out, _, _, _, _, hSy2CapEq, _, _, _, hSy2Pnl, hSy2Mkt, _⟩ :=
    syncLegMargins_succeeds_cm ⟨by omega, hT3SpHi⟩ hm hf hDisjMF hSlot
      (by rw [hT3Raw0]; exact Nat.zero_le _)
      (by rw [hT3Side]; simp only [show (SIDE_FLAT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact hT3AdlS)
      (by rw [hT3MKeepC MktOff.markPrice (by decide) (by decide), hSetMKeepS MktOff.markPrice (by decide) (by decide)]; exact hSyncB.1)
      (by rw [hT3MKeepC MktOff.markPrice (by decide) (by decide), hT3MKeepC MktOff.mmBps (by decide) (by decide), hSetMKeepS MktOff.markPrice (by decide) (by decide), hSetMKeepS MktOff.mmBps (by decide) (by decide)]; exact hSyncB.2.1)
      (by rw [hT3MKeepC MktOff.markPrice (by decide) (by decide), hT3MKeepC MktOff.imBps (by decide) (by decide), hSetMKeepS MktOff.markPrice (by decide) (by decide), hSetMKeepS MktOff.imBps (by decide) (by decide)]; exact hSyncB.2.2.1)
      (by rw [hT3FKeep PflOff.totalMm (by decide), hT3LpKeep LegOff.cachedMm (by decide) (by decide), hT3MKeepC MktOff.markPrice (by decide) (by decide), hT3MKeepC MktOff.mmBps (by decide) (by decide), hT3MKeepC MktOff.minMm (by decide) (by decide), hSetMKeepS MktOff.markPrice (by decide) (by decide), hSetMKeepS MktOff.mmBps (by decide) (by decide), hSetMKeepS MktOff.minMm (by decide) (by decide)]
          have hSB1 := hSetSB.2.2.2.1; dsimp only [mData, fData, lp]
          rwa [hSetRawS, hSetMKeepS MktOff.markPrice (by decide) (by decide), hSetMKeepS MktOff.mmBps (by decide) (by decide), hSetMKeepS MktOff.minMm (by decide) (by decide)] at hSB1)
      (by rw [hT3FKeep PflOff.totalIm (by decide), hT3LpKeep LegOff.cachedIm (by decide) (by decide), hT3MKeepC MktOff.markPrice (by decide) (by decide), hT3MKeepC MktOff.imBps (by decide) (by decide), hT3MKeepC MktOff.minMm (by decide) (by decide), hSetMKeepS MktOff.markPrice (by decide) (by decide), hSetMKeepS MktOff.imBps (by decide) (by decide), hSetMKeepS MktOff.minMm (by decide) (by decide)]
          have hSB2 := hSetSB.2.2.2.2.1; dsimp only [mData, fData, lp]
          rwa [hSetRawS, hSetMKeepS MktOff.markPrice (by decide) (by decide), hSetMKeepS MktOff.imBps (by decide) (by decide), hSetMKeepS MktOff.minMm (by decide) (by decide)] at hSB2)
      (by rw [hT3LpKeep LegOff.lockedMm (by decide) (by decide), hT3FKeep PflOff.totalLockedMm (by decide)]; exact hSetLkLe) hT3CapOv
  have hSy2Id := kernel_syncLegMargins_preserves_leg_id mData fData slotIdx s.slot sT3 sSy2 hf hSlot ⟨by omega, hT3SpHi⟩ hSy2Ok
  -- Step 6: freeLegIfEmpty
  obtain ⟨sFin, hFrLegOk, hFrLpOut, hFrLegOut, hFrLegSt, hFrPnl⟩ := freeLegIfEmpty_total_cm hf hSlot (s := sSy2)
  have hFinOut : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CrossClearDexW dData x → ¬ CrossClearMktW mData x → ¬ CrossClearPflW fData slotIdx x → sFin.mem x = s.mem x :=
    fun x hx hd0 hm0 hp0 => (hFrLegOut x hp0).trans ((hSy2Out x fun h => h.elim (fun hlt => by omega) (fun h2 => hp0 ((syncOrFree_sub_crossClearPflW hf).1 h2))).trans (hT3OutS x hx hd0 hm0 hp0))
  have hFinD : ∀ o : UInt64, o.toNat + 8 ≤ 136 → sFin.readU64 (dData + o) = sSet.readU64 (dData + o) := fun o ho =>
    (readU64_eq_of_memEqRange (hd.off_noWrap ho (by decide)).2.1 fun x hx => hFrLegOut x fun hp => not_inSpan_of_spansDisjoint hDisjDF (crossClearPflW_sub hf hSlot hp) (hd.inSpan_sub ho hx)).trans
    ((memEqOutside_readU64_disj_span hd ho hSy2Out (fun x h => crossClearPflW_sub hf hSlot ((syncOrFree_sub_crossClearPflW hf).1 h)) (spansDisjoint_symm hDisjDF)).trans (hT3D o ho))
  have hFinM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → sFin.readU64 (mData + o) = sT3.readU64 (mData + o) := fun o ho =>
    (readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx => hFrLegOut x fun hp => not_inSpan_of_spansDisjoint hDisjMF (crossClearPflW_sub hf hSlot hp) (hm.inSpan_sub ho hx)).trans
    (memEqOutside_readU64_disj_span hm ho hSy2Out (fun x h => crossClearPflW_sub hf hSlot ((syncOrFree_sub_crossClearPflW hf).1 h)) (spansDisjoint_symm hDisjMF))
  have hFinP : ∀ o : UInt64, o.toNat + 8 ≤ 144 → sFin.readU64 (fData + o) = sSy2.readU64 (fData + o) := fun o ho =>
    readU64_eq_of_memEqRange (hHdrV.off_noWrap ho (by decide)).2.1 fun x hx => hFrLpOut x fun hs => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hSlot) hs (hHdrV.inSpan_sub ho hx)
  have hHandleOk : Program.handleClearDeadLeg input s = .ok () sFin := by
    obtain ⟨hIxOnly, hGe3', hNxt1, hNxt2, hND0, hND1, hND2, _⟩ := parseStrict3_implies_ixOnly_cm hParse
    have hClkMkt : accKey sClk mkt = readPubkey sClk (lp + LegOff.market) := by
      unfold accKey
      rw [readPubkey_eq_of_memEqRange hMktKeyHi.2 (fun x hx => hClkHi x (Nat.le_trans hMktKeyHi.1 hx.1)),
          eqHi_pk hClkHi hLpV (by decide)]
      exact hLegMkt
    have hTailS : (do
        storeU8 lp LegOff.side SIDE_FLAT
        storeU64 lp LegOff.rawBasis 0
        Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fData slotIdx s.slot
        Program.freeLegIfEmpty fData slotIdx) sCls = .ok () sFin := by
      rcases (bind_ok_iff ..).mp hStep4Ok with ⟨_, s1, hS1, hS23⟩
      rcases (bind_ok_iff ..).mp hS23 with ⟨_, s2, hS2, hS3⟩
      exact step_ok hS1 (step_ok hS2 (step_ok hS3 (step_ok hSy2Ok hFrLegOk)))
    unfold Program.handleClearDeadLeg
    refine step_ok hIxOnly <| step_req (decide_eq_true hGe3') <| step_ok hNxt1 <| step_ok hNxt2 <|
      step_ok hND0 <| step_ok hND1 <| step_ok hND2 <|
      step_ok ((prog_requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩) <|
      step_ok ((prog_requireWritable_ok_iff ..).mpr ⟨hMktWr, rfl⟩) <|
      step_ok ((prog_requireWritable_ok_iff ..).mpr ⟨hPflWr, rfl⟩) <|
      step_ok ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hDexOwn, hDexLen, hDexMag, rfl⟩) <|
      step_ok ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hMktOwn, hMktLen, hMktMag, rfl⟩) <|
      step_ok ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hPflOwn, hPflLen, hPflMag, rfl⟩) <|
      step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hMktDex, rfl⟩) <|
      step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩) <|
      step_ld8 <| step_req (by rw [hWD]; rfl) <| step_ok hClkOk <| step_ld64 <| step_ok hClkFind <|
      step_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [show MAX_LEGS.toNat = 8 from rfl]; exact hSlot))) <|
      step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hClkMkt, rfl⟩) <|
      step_ld8 <| step_ld64 <|
      step_req (by rw [hClkSide, hClkRaw]; exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hSideNe, decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hRawPos)⟩) <|
      step_ok hSetOk <| hFrOk _ _ ?_
    by_cases hL : isL = true
    · have hL' := hL; dsimp only [isL] at hL'
      have hIteL : ∀ {α : Type} (a b : α), (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then a else b) = a := fun a b => by simp [hL']
      rw [hWD, hClkSide, hClkRaw, hIteL]
      have hClsOk' : Program.closeSingleLegSide mData MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawB true sFr = .ok () sCls := by
        change Program.closeSingleLegSide mData oiOff rOff (if isL then MktOff.adlLong else MktOff.adlShort) rawB true sFr = .ok () sCls at hClsOk
        dsimp only [oiOff, rOff] at hClsOk; rw [hIteL, hIteL, hIteL] at hClsOk; exact hClsOk
      exact step_ok hClsOk' hTailS
    · have hL' := hL; dsimp only [isL] at hL'
      have hIteR : ∀ {α : Type} (a b : α), (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then a else b) = b := fun a b => by simp [hL']
      rw [hWD, hClkSide, hClkRaw, hIteR]
      have hClsOk' : Program.closeSingleLegSide mData MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawB true sFr = .ok () sCls := by
        change Program.closeSingleLegSide mData oiOff rOff (if isL then MktOff.adlLong else MktOff.adlShort) rawB true sFr = .ok () sCls at hClsOk
        dsimp only [oiOff, rOff] at hClsOk; rw [hIteR, hIteR, hIteR] at hClsOk; exact hClsOk
      exact step_ok hClsOk' hTailS
  have hDispFn : ∀ n acc0, parseIxOnly input s = .ok (n, acc0, ix, progId) s →
      ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.clearDeadLeg → Program.dispatch input s = .ok () sFin := fun n acc0 hPI hIxL hOp => by
    unfold Program.dispatch
    exact step_ok hPI (step_req (decide_eq_true hIxL) (step_ld8 (by rw [u64_add_0, hOp]; exact hHandleOk)))
  have hActSy2NZ : sSy2.readU8 (lp + LegOff.active) ≠ 0 := by rw [hSy2Id.1]; exact hT3ActNZ
  have hFinAct : (sFin.readU64 (mData + MktOff.activeLegs)).toNat = act0.toNat - 1 := by
    rw [hFinM MktOff.activeLegs (by decide), hT3ActEq]
  have hFinR : sFin.readU64 (mData + rOff) = rSide0 - rawB := by
    rw [hFinM rOff (by dsimp only [rOff]; split <;> decide), hT3R]
  have hFinRNat : (sFin.readU64 (mData + rOff)).toNat = rSide0.toNat - rawB.toNat := by
    rw [hFinR, u64_sub_toNat_noWrap hRawLeSide]
  have hFinRLt : (sFin.readU64 (mData + rOff)).toNat < rSide0.toNat := by
    rw [hFinRNat]; exact Nat.sub_lt (Nat.lt_of_lt_of_le hRawPos hRawLeSide) hRawPos
  have hFinOiNat : (sFin.readU64 (mData + oiOff)).toNat = oiSide0.toNat - oiRedNat := by
    rw [hFinM oiOff (by dsimp only [oiOff]; split <;> decide), hT3OiN]
  have hFinOiLeR : (sFin.readU64 (mData + oiOff)).toNat ≤ (sFin.readU64 (mData + rOff)).toNat := by
    have hOiRedEq : oiRedNat = rawB.toNat * oiSide0.toNat / rSide0.toNat := by
      dsimp only [oiRedNat]; by_cases hZ : oiSide0.toNat = 0 ∨ rSide0.toNat = 0
      · rcases hZ with h | h <;> simp [h]
      · have hRPos : 0 < rSide0.toNat := Nat.pos_of_ne_zero fun h => hZ (Or.inr h)
        by_cases hEq : rawB.toNat = rSide0.toNat
        · simp [hZ, hEq, Nat.mul_div_cancel_left _ hRPos]
        · simp [hZ, hEq, mulDivNat]
    rw [hFinOiNat, hFinRNat, hOiRedEq]; exact singleLegClose_oi_le_raw oiSide0.toNat rawB.toNat rSide0.toNat hRawPos hRawLeSide hOiLeSide
  have hFinPnlEq : (if sFin.readU8 (lp + LegOff.active) = 0 then 0 else (sFin.readU64 (lp + LegOff.posPnl)).toNat) = (sSet.readU64 (lp + LegOff.posPnl)).toNat := by
    rw [hFrPnl hActSy2NZ, hSy2Pnl, hT3LpKeep LegOff.posPnl (by decide) (by decide)]
  refine ⟨sFin, hHandleOk, hDispFn, hFinOut,
    fun m hmT x hx => hFinOut x (Nat.le_trans (hTrB m hmT).1 hx.1) (hTrDisj m hmT x hx).1 (hTrDisj m hmT x hx).2.1 (hTrDisj m hmT x hx).2.2,
    fun j hj hne x hx =>
      have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
      have hjNeU : UInt64.ofNat j ≠ slotIdx := fun e => hne ((Nat.mod_eq_of_lt (by omega)).symm.trans ((UInt64.toNat_ofNat').symm.trans (congrArg UInt64.toNat e)))
      hFinOut x (Nat.le_trans (legPtrAt_spanValid hf hjU).1 hx.1)
        (fun hd0 => not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hf hjU hx) (crossClearDexW_sub hd hd0))
        (fun hm0 => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hf hjU hx) (crossClearMktW_sub hm hm0))
        (fun hp0 => by
          rcases hp0 with h | h | h
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) hx (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) hx (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_other hf hjU hSlot hjNeU) h hx),
    by rcases hFrLegSt with rfl | ⟨_, _, hA0⟩
       · exact Or.inr ⟨hSy2Id.2.1.trans hT3Side, hSy2Id.2.2.2.1.trans hT3Raw0⟩
       · exact Or.inl hA0,
    hFinAct, by rw [hFinAct]; exact Nat.sub_lt hActGe1 (by decide),
    hFinR, hFinRNat, hFinRLt, hFinOiNat, hFinOiLeR,
    fun hEq => ⟨by rw [hFinOiNat]; exact Nat.eq_zero_of_le_zero (by have := hFinOiLeR; rw [hFinOiNat, hFinRNat, hEq, Nat.sub_self] at this; exact this),
                 by rw [hFinRNat, hEq, Nat.sub_self]⟩,
    by rw [hFinM otherOiOff (by dsimp only [otherOiOff, isL]; split <;> decide), hT3OthOi],
    by rw [hFinM otherROff (by dsimp only [otherROff, isL]; split <;> decide), hT3OthR],
    by rw [hFinM MktOff.adlLong (by decide)]; exact hT3AdlL,
    by rw [hFinM MktOff.adlShort (by decide)]; exact hT3AdlS,
    by rw [hFinD DexOff.totalCapital (by decide), hFinD DexOff.totalInsurance (by decide), hFinD DexOff.totalResidual (by decide), hFinD DexOff.totalRewards (by decide), hFinD DexOff.totalBuffer (by decide)]; exact hSet5Ov,
    by rw [hFinM MktOff.realizedPool (by decide), hT3MKeepC MktOff.realizedPool (by decide) (by decide), hFinD DexOff.totalResidual (by decide)]; exact hSetMR,
    by rw [hFinM MktOff.insurance (by decide), hT3MKeepC MktOff.insurance (by decide) (by decide), hFinD DexOff.totalInsurance (by decide)]; exact hSetMI,
    by rw [hFinM MktOff.buffer (by decide), hT3MKeepC MktOff.buffer (by decide) (by decide), hFinD DexOff.totalBuffer (by decide)]; exact hSetMB,
    by rw [hFinM MktOff.rewardAccrued (by decide), hT3MKeepC MktOff.rewardAccrued (by decide) (by decide), hFinD DexOff.totalRewards (by decide)]; exact hSetRew,
    by dsimp only [posPnl0, mData, lp]
       rw [hFinM MktOff.totalPosPnl (by decide), hT3MKeepC MktOff.totalPosPnl (by decide) (by decide), hFinPnlEq]; exact hSetTP,
    by dsimp only [dData, fData]
       rw [hFinD DexOff.totalCapital (by decide), hFinP PflOff.capital (by decide), hFinP PflOff.totalLockedMm (by decide), hSy2CapEq,
           hT3FKeep PflOff.capital (by decide), hT3FKeep PflOff.totalLockedMm (by decide)]; exact hSetCapDeb,
    by dsimp only [dData]; rw [hFinD DexOff.totalCapital (by decide)]; exact hSetDCLe,
    by dsimp only [fData]; rw [hFinP PflOff.capital (by decide), hFinP PflOff.totalLockedMm (by decide), hSy2CapEq,
           hT3FKeep PflOff.capital (by decide), hT3FKeep PflOff.totalLockedMm (by decide)]; exact hSetFCapLe,
    fun hActNZFin => by
      rcases hFrLegSt with rfl | ⟨_, _, h0⟩
      · exact (hSy2Mkt.trans hT3Mkt).trans hSetMktS
      · exact absurd h0 hActNZFin,
    by rw [hFinM 0 (by decide), hT3MKeepC 0 (by decide) (by decide), hSetMKeepS 0 (by decide) (by decide)]⟩

/-- **Headline Theorem 3 (`op10_probeBankrupt_succeeds`)**:
    Permissionless `Op 10 RefreshLeg` with `optFlag = 2` (`probeBankrupt`, `Program.lean:1193-1206`)
    succeeds on ANY genuinely bankrupt cross-margin leg (`side ≠ SIDE_FLAT`, `rawB > 0`,
    `entryK > kSide`, `posPnl + capital + lockedMm < mulDivCeilSatNat ...`), **even if market `B_j` is
    stale or in `STATUS_WINDDOWN`**, stamping `bankruptMark = 1, lastRefreshSlot = s.slot` with
    zero balance mutation. -/
theorem op10_probeBankrupt_succeeds {input : Ptr} {s : SvmState}
    {n : UInt64} {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {progId slotIdx : UInt64}
    (hParse : parseIxOnly input s = .ok (n, dex, ix, progId) s)
    (hGe3 : n ≥ 3) (hNDex : AccountView.nextCursor dex s = .ok mkt s) (hNMkt : AccountView.nextCursor mkt s = .ok pfl s)
    (hSpLo : 48 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (_hDexHi : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr dex).toNat) (hMktHi : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat) (hPflHi : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat)
    (_hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64)
    (hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hFNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64)
    (hND1 : Program.requireNonDup dex s = .ok () s) (hND2 : Program.requireNonDup mkt s = .ok () s) (hND3 : Program.requireNonDup pfl s = .ok () s)
    (hWr1 : s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0) (hWr2 : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0) (hWr3 : s.readU8 (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hDOwn : accOwner s dex = readPubkey s progId) (hDLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size) (hDMag : s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX)
    (hMOwn : accOwner s mkt = readPubkey s progId) (hMLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size) (hMMag : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hPOwn : accOwner s pfl = readPubkey s progId) (hPLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size) (hPMag : s.readU32 (AccountView.dataPtr pfl + 0) = MAGIC_PORTFOLIO)
    (hMDex : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex))
    (hPDex : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hSt : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∨ s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN)
    (hSlot : slotIdx.toNat < 8)
    (hAct : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0)
    (hMid : s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.marketId) = s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hFirst : ∀ j : Nat, j < slotIdx.toNat →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.active) = 0 ∨
      s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.marketId) ≠ s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hMktKeyHi : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr mkt).toNat ∧ (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64)
    (hLegMkt : accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market))
    (hIxPtrB : STACK_MEM_HI.toNat ≤ ix.ptr.toNat ∧ ix.ptr.toNat + 2 ≤ 2 ^ 64)
    (hIxLen : ix.len ≥ 2) (hFlag2 : s.readU8 (ix.ptr + 1) = 2)
    (hSideNe : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) ≠ SIDE_FLAT)
    (hRawPos : 0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)).toNat)
    (hBankrupt :
      let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl; let lp := Program.legPtrAt fData slotIdx
      let side := s.readU8 (lp + LegOff.side)
      let kSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
      let entryK := s.readU64 (lp + LegOff.entryK); let rawB := s.readU64 (lp + LegOff.rawBasis)
      kSide.toNat < entryK.toNat ∧
      (s.readU64 (lp + LegOff.posPnl)).toNat + (s.readU64 (fData + PflOff.capital)).toNat < 2 ^ 64 ∧
      (s.readU64 (lp + LegOff.posPnl)).toNat + (s.readU64 (fData + PflOff.capital)).toNat +
        (s.readU64 (lp + LegOff.lockedMm)).toNat <
        mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat) :
    let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
    ∃ s', Program.handleRefreshLeg input s = .ok () s' ∧
      (ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.refreshLeg → Program.dispatch input s = .ok () s') ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (lp + LegOff.bankruptMark) 1 x → ¬ inSpan (lp + LegOff.lastRefreshSlot) 8 x → s'.mem x = s.mem x) ∧
      s'.readU8 (lp + LegOff.bankruptMark) = 1 ∧ s'.readU64 (lp + LegOff.lastRefreshSlot) = s.slot := by
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
  let lp := Program.legPtrAt fData slotIdx
  have hm : MktPtrValid mData := ⟨hMktHi, hMNW⟩
  have hf : PflPtrValid fData := ⟨hPflHi, hFNW⟩
  have hLpV := legPtrAt_spanValid hf hSlot
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  obtain ⟨sClk, hClkOk, hClkSp, hClkHi⟩ := getClockSlot_succeeds_cm s (by omega) hSpHi
  have hClkSpN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by
    have : (40 : UInt64).toNat = 40 := rfl; rw [hClkSp, u64_sub_toNat_noWrap (by omega), this]
  have hClkM64 : ∀ o : UInt64, o.toNat + 8 ≤ 464 → sClk.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho => eqHi_u64 hClkHi hm ho
  have hClkF64 : ∀ o : UInt64, o.toNat + 8 ≤ 144 → sClk.readU64 (fData + o) = s.readU64 (fData + o) := fun o ho => eqHi_u64 hClkHi hHdrV ho
  have hClkLp8 : ∀ o : UInt64, o.toNat < 104 → sClk.mem (lp + o) = s.mem (lp + o) := fun o ho => eqHi_u8 hClkHi hLpV (by have : PflOff.legStride.toNat = 104 := rfl; omega)
  have hClkLp64 : ∀ o : UInt64, o.toNat + 8 ≤ 104 → sClk.readU64 (lp + o) = s.readU64 (lp + o) := fun o ho => eqHi_u64 hClkHi hLpV ho
  have hClkFind : Program.findLegLoop fData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk = .ok slotIdx sClk := by
    rw [hClkM64 MktOff.marketId (by decide)]
    exact findLegLoop_eq_of_first_cm fData _ slotIdx sClk hSlot
      (by change sClk.mem _ ≠ 0; rw [hClkLp8 LegOff.active (by decide)]; exact hAct)
      (by rw [hClkLp64 LegOff.marketId (by decide)]; exact hMid)
      (fun j hj => by
        have hLpJ := legPtrAt_spanValid hf (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega : (UInt64.ofNat j).toNat < 8)
        rw [eqHi_u8 hClkHi hLpJ (by decide), eqHi_u64 hClkHi hLpJ (by decide)]
        exact hFirst j hj)
  have hClkMkt : accKey sClk mkt = readPubkey sClk (lp + LegOff.market) := by
    unfold accKey
    rw [readPubkey_eq_of_memEqRange hMktKeyHi.2 (fun x hx => hClkHi x (Nat.le_trans hMktKeyHi.1 hx.1)),
        eqHi_pk hClkHi hLpV (by decide)]
    exact hLegMkt
  let side := s.readU8 (lp + LegOff.side)
  let rawB := s.readU64 (lp + LegOff.rawBasis)
  let kSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
  let entryK := s.readU64 (lp + LegOff.entryK)
  have hClkSide : sClk.readU8 (lp + LegOff.side) = side := hClkLp8 LegOff.side (by decide)
  have hClkRaw : sClk.readU64 (lp + LegOff.rawBasis) = rawB := hClkLp64 LegOff.rawBasis (by decide)
  have hClkKSide : sClk.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort) = kSide := hClkM64 _ (by split <;> decide)
  have hClkEntryK : sClk.readU64 (lp + LegOff.entryK) = entryK := hClkLp64 LegOff.entryK (by decide)
  have hClkSpLe : sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨loss, s1, hCeilOk, hLossNat, hS1Acc, _⟩ := mulDiv64CeilSat_succeeds_cm rawB (entryK - kSide) (POS_SCALE * K_SCALE) sClk (by decide) ⟨by omega, hClkSpLe⟩
  have hS1Hi : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = sClk.mem x := fun x hx => hS1Acc x (by omega)
  have hDiffNat : (entryK - kSide).toNat = entryK.toNat - kSide.toNat := u64_sub_toNat_noWrap (Nat.le_of_lt hBankrupt.1)
  have hS1Pnl : s1.readU64 (lp + LegOff.posPnl) = s.readU64 (lp + LegOff.posPnl) := (eqHi_u64 hS1Hi hLpV (by decide)).trans (hClkLp64 LegOff.posPnl (by decide))
  have hS1Cap : s1.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) := (eqHi_u64 hS1Hi hHdrV (by decide)).trans (hClkF64 PflOff.capital (by decide))
  have hS1Lk : s1.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) := (eqHi_u64 hS1Hi hLpV (by decide)).trans (hClkLp64 LegOff.lockedMm (by decide))
  let av1 := s1.readU64 (lp + LegOff.posPnl) + s1.readU64 (fData + PflOff.capital)
  let avTot := av1 + s1.readU64 (lp + LegOff.lockedMm)
  have hOv1 : (s1.readU64 (lp + LegOff.posPnl)).toNat + (s1.readU64 (fData + PflOff.capital)).toNat < 2 ^ 64 := by
    rw [hS1Pnl, hS1Cap]; exact hBankrupt.2.1
  have hAv1N : av1.toNat = (s.readU64 (lp + LegOff.posPnl)).toNat + (s.readU64 (fData + PflOff.capital)).toNat := by
    dsimp only [av1]; rw [u64_add_toNat_noWrap hOv1, hS1Pnl, hS1Cap]
  have hLossGtN : av1.toNat + (s1.readU64 (lp + LegOff.lockedMm)).toNat < loss.toNat := by
    rw [hAv1N, hS1Lk, hLossNat, hDiffNat]; exact hBankrupt.2.2
  have hOv2 : av1.toNat + (s1.readU64 (lp + LegOff.lockedMm)).toNat < 2 ^ 64 := Nat.lt_trans hLossGtN loss.toNat_lt
  have hAvTotN : avTot.toNat = av1.toNat + (s1.readU64 (lp + LegOff.lockedMm)).toNat := u64_add_toNat_noWrap hOv2
  let s2 := s1.writeU8 (lp + LegOff.bankruptMark) 1
  let sFin := s2.writeU64 (lp + LegOff.lastRefreshSlot) s.slot
  have hInBk : inSpan (lp + LegOff.bankruptMark) 1 (lp + LegOff.bankruptMark) :=
    ⟨Nat.le_refl _, by rw [(hLpV.off_noWrap (off := LegOff.bankruptMark) (w := 1) (by decide) (by decide)).1, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.lt_succ_self _⟩
  have hFinOut : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (lp + LegOff.bankruptMark) 1 x → ¬ inSpan (lp + LegOff.lastRefreshSlot) 8 x → sFin.mem x = s.mem x :=
    fun x hx hb hr => (mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 hr).trans
      ((mem_writeU8_ne _ _ x _ fun e => hb (by subst e; exact hInBk)).trans ((hS1Hi x hx).trans (hClkHi x hx)))
  have hFinBk : sFin.readU8 (lp + LegOff.bankruptMark) = 1 :=
    (mem_writeU64_outside_span _ _ _ _ (hLpV.off_noWrap (by decide) (by decide)).2.1
      (spanValid_field_disj hLpV (w1 := 1) (by decide) (by decide) (by decide) hInBk)).trans
    (by dsimp only [s2, SvmState.writeU8, SvmState.readU8]; exact ite_eq_left (beq_self_eq_true _))
  have hFinRS : sFin.readU64 (lp + LegOff.lastRefreshSlot) = s.slot := SvmState.readU64_writeU64_same _ _ _
  have hStB : (s.readU8 (mData + MktOff.status) == STATUS_ACTIVE || s.readU8 (mData + MktOff.status) == STATUS_WINDDOWN) = true := by
    rcases hSt with h | h <;> rw [h] <;> decide
  have hIx2 : (sClk.readU8 (ix.ptr + 1) == 2) = true := by
    have h1u : (1 : UInt64).toNat = 1 := rfl
    have hEq : sClk.readU8 (ix.ptr + 1) = s.readU8 (ix.ptr + 1) :=
      hClkHi (ix.ptr + 1) (by rw [u64_add_toNat_noWrap (by omega), h1u]; omega)
    rw [hEq, hFlag2]; rfl
  have hHandleOk : Program.handleRefreshLeg input s = .ok () sFin := by
    unfold Program.handleRefreshLeg
    refine step_ok hParse <| step_req (decide_eq_true hGe3) <| step_ok hNDex <| step_ok hNMkt <|
      step_ok hND1 <| step_ok hND2 <| step_ok hND3 <|
      step_ok ((prog_requireWritable_ok_iff ..).mpr ⟨hWr1, rfl⟩) <|
      step_ok ((prog_requireWritable_ok_iff ..).mpr ⟨hWr2, rfl⟩) <|
      step_ok ((prog_requireWritable_ok_iff ..).mpr ⟨hWr3, rfl⟩) <|
      step_ok ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hDOwn, hDLen, hDMag, rfl⟩) <|
      step_ok ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hMOwn, hMLen, hMMag, rfl⟩) <|
      step_ok ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hPOwn, hPLen, hPMag, rfl⟩) <|
      step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hMDex, rfl⟩) <|
      step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hPDex, rfl⟩) <|
      step_ld8 <| step_req hStB <| step_ok hClkOk <| step_ld64 <| step_ok hClkFind <|
      step_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [show MAX_LEGS.toNat = 8 from rfl]; exact hSlot))) <|
      step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hClkMkt, rfl⟩) ?_
    simp only [hIxLen, ↓reduceIte]
    refine step_ld8 ?_
    simp only [hIx2, ↓reduceIte]
    exact step_ld8 <| step_ld64 <|
      step_req (by rw [hClkSide, hClkRaw]; exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hSideNe, decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hRawPos)⟩) <|
      step_ld64 <| step_ld64 <|
      step_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [hClkSide, hClkEntryK, hClkKSide]; exact hBankrupt.1))) <|
      step_ok (by rw [hClkSide, hClkRaw, hClkEntryK, hClkKSide]; exact hCeilOk) <|
      step_ld64 <| step_ld64 <|
      step_ok ((checkedAdd64_ok_iff ..).mpr ⟨hOv1, rfl, u64_add_toNat_noWrap hOv1, rfl⟩) <|
      step_ld64 <|
      step_ok ((checkedAdd64_ok_iff ..).mpr ⟨hOv2, rfl, hAvTotN, rfl⟩) <|
      step_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [hAvTotN]; exact hLossGtN))) <|
      step_st8 <| step_st64 rfl
  refine ⟨sFin, hHandleOk, fun hIxL hOp => by unfold Program.dispatch; exact step_ok hParse (step_req (decide_eq_true hIxL) (step_ld8 (by rw [u64_add_0, hOp]; exact hHandleOk))), hFinOut, hFinBk, hFinRS⟩

/-! ### Section 4: `CrossMarginWindDownReadyInv` & General Multi-Market Termination (`Op 13(trailing)* ; Op 16`) -/

def clearDeadLegTrailMetas (dexKey mktKey pKey : Pubkey) (trailMktKeys : List Pubkey) : List TxAccMeta :=
  clearDeadLegMetas dexKey mktKey pKey ++ trailMktKeys.map fun k => ⟨k, false⟩

def CrossMarginClearStep (df : DeploymentFacts) (mktKey : Pubkey) (c c' : Chain) : Prop :=
  ∃ pKey trailMktKeys sPost,
    let metas := clearDeadLegTrailMetas df.dexKey mktKey pKey trailMktKeys
    AgaveTxBounds c metas [] clearDeadLegIx ∧
    Program.dispatch ACC_MEM_LO (serializeTx c metas [] clearDeadLegIx df.percProgId) = .ok () sPost ∧
    c' = executeChainTxn c df.percProgId Program.dispatch metas [] clearDeadLegIx

theorem crossMarginClearStep_to_agaveStep {df : DeploymentFacts} {vb : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vb} {aS aP : Pubkey → Prop} {mktKey : Pubkey} {c c' : Chain}
    (hStep : CrossMarginClearStep df mktKey c c') : WindDownAgaveStep df tcb aS aP c c' [] := by
  obtain ⟨pKey, trailMktKeys, _, hB, _, hEq⟩ := hStep
  rw [hEq, ← executeChainTxnWithCpi_default]
  exact ProgramAgaveStep.targetTx c (clearDeadLegTrailMetas df.dexKey mktKey pKey trailMktKeys) [] clearDeadLegIx hB (fun _ h => by cases h)

/-- `Chain`-level freshness for an arbitrary active other leg `j ≠ slotIdx` against its live market `mB`
    at `c.slot`: supports BOTH normal fresh legs (`bankruptMark = 0`, `Liveness.ChainLegFresh`) AND
    probed-bankrupt legs (`bankruptMark ≠ 0`, live `loss > posPnl + freeCap + lockedMm`). -/
def ChainLegTrailFresh (c : Chain) (progId : Pubkey) (p mB : ChainAcct) (j : Nat) : Prop :=
  let lpOff := 144 + j * 104
  byteArrayReadU64 p.data (lpOff + LegOff.lastRefreshSlot.toNat) = c.slot ∧
  ((byteArrayRead p.data (lpOff + LegOff.bankruptMark.toNat) = 0 ∧ Liveness.ChainLegFresh c progId p mB j) ∨
   (byteArrayRead p.data (lpOff + LegOff.bankruptMark.toNat) ≠ 0 ∧
    mB.owner = progId ∧ mB.data.size = MktOff.size.toNat ∧ byteArrayReadU32 mB.data MktOff.magic.toNat = MAGIC_MARKET ∧
    let side := byteArrayRead p.data (lpOff + LegOff.side.toNat)
    let kSide := byteArrayReadU64 mB.data (if side == SIDE_LONG then MktOff.kLong.toNat else MktOff.kShort.toNat)
    let entryK := byteArrayReadU64 p.data (lpOff + LegOff.entryK.toNat)
    let rawB := byteArrayReadU64 p.data (lpOff + LegOff.rawBasis.toNat)
    kSide.toNat < entryK.toNat ∧
    (byteArrayReadU64 p.data (lpOff + LegOff.posPnl.toNat)).toNat + (acctPflCapital p).toNat +
      (byteArrayReadU64 p.data (lpOff + LegOff.lockedMm.toNat)).toNat <
      mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat))

/-- General cross-margin wind-down invariant: identical to `ProofC_WindDownLiveness.WindDownReadyInv` EXCEPT
    dropping the `entryK = kSide ∨ noOtherActiveLegs` restriction in favor of trailing-market availability
    (`trailMktKeys` + `ChainLegTrailFresh`). -/
def CrossMarginWindDownReadyInv (df : DeploymentFacts) (mktKey : Pubkey) (pflKeys : List Pubkey) (c : Chain) : Prop :=
  ChainDataBounded c ∧ ChainMktSideRawSumInv df c mktKey pflKeys ∧ ChainMktLegCoherent df c mktKey ∧
  ∃ d m, c.accts df.dexKey = some d ∧ isLiveDexAcct df.percProgId d ∧ c.accts mktKey = some m ∧
    acctMktStatus m = STATUS_WINDDOWN ∧
    (acctMktAdlLong m).toNat ≤ ADL_ONE.toNat ∧ (acctMktAdlShort m).toNat ≤ ADL_ONE.toNat ∧
    (acctDexTotalCapital d).toNat + (acctDexTotalInsurance d).toNat + (acctDexTotalResidual d).toNat +
      (acctDexTotalRewards d).toNat + (acctDexTotalBuffer d).toNat < 2 ^ 64 ∧
    (acctMktRealizedPool m).toNat ≤ (acctDexTotalResidual d).toNat ∧
    (acctMktInsurance m).toNat ≤ (acctDexTotalInsurance d).toNat ∧
    (acctMktBuffer m).toNat ≤ (acctDexTotalBuffer d).toNat ∧
    (acctMktRewardAccrued m).toNat ≤ (acctDexTotalRewards d).toNat ∧
    sumChainLegs (legMktPosPnl df c mktKey) MAX_LEGS.toNat pflKeys ≤ (acctMktTotalPosPnl m).toNat ∧
    sumListMap (pflTotalCapNat df c) pflKeys ≤ (acctDexTotalCapital d).toNat ∧
    (∀ pKey p slotIdx, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      slotIdx < MAX_LEGS.toNat → legOpenBool df c mktKey pKey slotIdx = true →
      ChainLegWindDownReady m p slotIdx ∧
      (∀ j < MAX_LEGS.toNat, j ≠ slotIdx → legOpenBool df c mktKey pKey j = false) ∧
      ∃ trailMktKeys : List Pubkey,
        trailMktKeys.length ≤ 8 ∧
        (df.dexKey :: mktKey :: pKey :: trailMktKeys).Nodup ∧
        (∀ mk ∈ trailMktKeys, MktOff.size.toNat ≤ (c.acctOrEmpty mk).data.size) ∧
        (∀ j < MAX_LEGS.toNat, j ≠ slotIdx →
          acctLegActive p j ≠ 0 → acctLegSide p j ≠ SIDE_FLAT →
          acctLegMarket p j ∈ trailMktKeys ∧
          ∃ mB, c.accts (acctLegMarket p j) = some mB ∧ ChainLegTrailFresh c df.percProgId p mB j))

private theorem crossMarginWindDownReadyInv_act0_to_windDownReadyInv
    {df : DeploymentFacts} {mktKey : Pubkey} {pflKeys : List Pubkey} {c : Chain}
    (hInv : CrossMarginWindDownReadyInv df mktKey pflKeys c)
    (hAct0 : (chainMktActiveLegs c mktKey).toNat = 0) :
    WindDownReadyInv df mktKey pflKeys c := by
  obtain ⟨hDB, hSide, hCoh, d, m, hD, hLD, hM, hWD, hAL, hAS, h5, hR, hI, hB, hRew, hPnl, hCap, _⟩ := hInv
  have hNd := hSide.1
  have hCount0 := sideRawSumInv_activeLegs_zero_implies_all_zero hSide hM (by unfold chainMktActiveLegs Chain.acctOrEmpty at hAct0; rw [hM] at hAct0; exact hAct0)
  refine ⟨hDB, hSide, hCoh, d, m, hD, hLD, hM, hWD, hAL, hAS, h5, hR, hI, hB, hRew, hPnl, hCap, fun pKey p sIdx hP hLP hDP hsIdx hOpen => ?_⟩
  exfalso
  obtain ⟨_, hCov, m0, hM0, _, _, _, _, hCnt, _⟩ := hSide
  rw [hM] at hM0; cases hM0
  have hC := countChainLegs_clear_one_nodup (legOpenBool df c mktKey) MAX_LEGS.toNat pflKeys pKey sIdx hNd (hCov pKey p hP hLP hDP) hsIdx hOpen
  rw [← hCnt, hCount0.1] at hC; cases hC

private theorem trailAccChain_of_valid_cm
    {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) :
    ∀ (rem k : Nat), k + rem = specs.length →
      (∀ j (hj : k ≤ j ∧ j < specs.length), (specs[j]'hj.2).isDup = false) →
      TrailAccChain s (accPtr input specs k) ((List.range rem).map (fun i => accPtr input specs (k + i))) := by
  intro rem; induction rem with
  | zero => intro _ _ _; exact .nil _
  | succ r ih =>
    intro k hk hND
    have hkLt : k < specs.length := by omega
    have hSlot := hv.slotsValid k hkLt; unfold ValidAccSlot at hSlot
    simp only [hND k ⟨Nat.le_refl _, hkLt⟩, Bool.false_eq_true, ↓reduceIte] at hSlot
    have hMap : (List.range (r + 1)).map (fun i => accPtr input specs (k + i)) =
        accPtr input specs k :: (List.range r).map (fun i => accPtr input specs ((k + 1) + i)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1; apply List.map_congr_left; intro i _; dsimp; congr 1; omega
    rw [hMap]
    exact .cons (accPtr input specs k) (accPtr input specs (k + 1)) _ hSlot.1
      (hv.nextCursor_at hkLt) (ih (k + 1) (by omega) (fun j hj => hND j ⟨by omega, hj.2⟩))

private theorem parseStrict3_of_valid_cm {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (hL : 3 ≤ specs.length)
    (hF : ∀ j (hj : j < 3), (specs[j]'(by omega)).isDup = false) :
    Input.parseStrict3 input dupErr s = .ok (accPtr input specs 0, accPtr input specs 1, accPtr input specs 2,
      { ptr := afterAccsPtr input specs + 8, len := ixLen }, afterAccsPtr input specs + 8 + ixLen) s := by
  have hND : ∀ j (hj : j < 3), s.mem (accPtr input specs j) = ABI.nonDupMarker := fun j hj => by
    have hS := hv.slotsValid j (by omega); unfold ValidAccSlot at hS; simp only [hF j hj, Bool.false_eq_true, ↓reduceIte] at hS; exact hS.1
  unfold Input.parseStrict3
  exact step_ok (hv.parse3_valid hL) <| step_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hND 0 (by decide), rfl⟩) <|
    step_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hND 1 (by decide), rfl⟩) <|
    step_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hND 2 (by decide), rfl⟩) rfl

private theorem mem_add4_of_readU64_eq {s1 s2 : SvmState} {p : UInt64}
    (h : s1.readU64 p = s2.readU64 p) : s1.mem (p + 4) = s2.mem (p + 4) := by
  have h1 := congrArg (fun v : UInt64 => (v >>> 32).toUInt8) h
  have hB : ∀ s : SvmState, (s.readU64 p >>> 32).toUInt8 = s.mem (p + 4) := fun s => by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [SvmState.readU64, SvmState.readU32, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
      UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth]
    simp [hk, show 32 + k < 64 by omega, show ¬ (32 + k < 32) by omega,
      show k < 64 by omega, show k < 16 by omega, show k < 24 by omega,
      @BitVec.getLsbD_of_ge 8 _ (32 + k) (by omega)]
  rw [← hB s1, ← hB s2, h1]

private theorem crossMargin_clearDeadLeg_chain_exec
    {df : DeploymentFacts} {mktKey pKey : Pubkey} {c : Chain} {d m p : ChainAcct} {slotIdx : Nat}
    {trailMktKeys : List Pubkey}
    (hDataB : ChainDataBounded c)
    (hD : c.accts df.dexKey = some d) (hLiveD : isLiveDexAcct df.percProgId d)
    (hM : c.accts mktKey = some m) (hLiveM : isLiveMktAcct df.percProgId m) (hDexM : acctMktDex m = df.dexKey) (hWD : acctMktStatus m = STATUS_WINDDOWN)
    (hP : c.accts pKey = some p) (hLiveP : isLivePflAcct df.percProgId p) (hDexP : acctPflDex p = df.dexKey)
    (hAdlL : (acctMktAdlLong m).toNat ≤ ADL_ONE.toNat) (hAdlS : (acctMktAdlShort m).toNat ≤ ADL_ONE.toNat)
    (hPnlLeT : (acctLegPosPnl p slotIdx).toNat ≤ (acctMktTotalPosPnl m).toNat)
    (hBGe : (acctMktBuffer m).toNat ≤ (acctDexTotalBuffer d).toNat)
    (hIGe : (acctMktInsurance m).toNat ≤ (acctDexTotalInsurance d).toNat)
    (hRGe : (acctMktRealizedPool m).toNat ≤ (acctDexTotalResidual d).toNat)
    (hRewGe : (acctMktRewardAccrued m).toNat ≤ (acctDexTotalRewards d).toNat)
    (h5Ov : (acctDexTotalCapital d).toNat + (acctDexTotalInsurance d).toNat + (acctDexTotalResidual d).toNat + (acctDexTotalRewards d).toNat + (acctDexTotalBuffer d).toNat < 2 ^ 64)
    (hFCapLeD : (acctPflCapital p).toNat + (acctPflTotalLockedMm p).toNat ≤ (acctDexTotalCapital d).toNat)
    (hSlot : slotIdx < MAX_LEGS.toNat) (hAct : acctLegActive p slotIdx ≠ 0) (hLegMkt : acctLegMarket p slotIdx = mktKey)
    (hSide : acctLegSide p slotIdx = SIDE_LONG ∨ acctLegSide p slotIdx = SIDE_SHORT) (hRawPos : 0 < (acctLegRawBasis p slotIdx).toNat)
    (hActGe1 : 1 ≤ (acctMktActiveLegs m).toNat)
    (hRawLeSide : (acctLegRawBasis p slotIdx).toNat ≤ (if acctLegSide p slotIdx == SIDE_LONG then acctMktRawBasisLong m else acctMktRawBasisShort m).toNat)
    (hOiL : (acctMktOiLong m).toNat ≤ (acctMktRawBasisLong m).toNat) (hOiS : (acctMktOiShort m).toNat ≤ (acctMktRawBasisShort m).toNat)
    (hLegRdy : ChainLegWindDownReady m p slotIdx)
    (hTrLen : trailMktKeys.length ≤ 8) (hKeysNd : (df.dexKey :: mktKey :: pKey :: trailMktKeys).Nodup)
    (hTrSizes : ∀ mk ∈ trailMktKeys, MktOff.size.toNat ≤ (c.acctOrEmpty mk).data.size)
    (hOtherLegs : ∀ j < MAX_LEGS.toNat, j ≠ slotIdx → acctLegActive p j ≠ 0 → acctLegSide p j ≠ SIDE_FLAT →
      acctLegMarket p j ∈ trailMktKeys ∧ ∃ mB, c.accts (acctLegMarket p j) = some mB ∧ ChainLegTrailFresh c df.percProgId p mB j) :
    let metas := clearDeadLegTrailMetas df.dexKey mktKey pKey trailMktKeys
    let c' := executeChainTxn c df.percProgId Program.dispatch metas [] clearDeadLegIx
    CrossMarginClearStep df mktKey c c' ∧ c'.slot = c.slot ∧
    (∀ k, k ≠ df.dexKey → k ≠ mktKey → k ≠ pKey → c'.accts k = c.accts k) ∧
    ∃ d' m' p', c'.accts df.dexKey = some d' ∧ c'.accts mktKey = some m' ∧ c'.accts pKey = some p' ∧
      isLiveDexAcct df.percProgId d' ∧ isLiveMktAcct df.percProgId m' ∧ acctMktDex m' = df.dexKey ∧
      acctMktStatus m' = STATUS_WINDDOWN ∧ isLivePflAcct df.percProgId p' ∧ acctPflDex p' = df.dexKey ∧
      (∀ j < MAX_LEGS.toNat, j ≠ slotIdx → ∀ b < 104, byteArrayRead p'.data (legOffNat j + b) = byteArrayRead p.data (legOffNat j + b)) ∧
      (acctLegActive p' slotIdx = 0 ∨ (acctLegSide p' slotIdx = SIDE_FLAT ∧ acctLegRawBasis p' slotIdx = 0)) ∧
      (acctLegActive p' slotIdx ≠ 0 → acctLegMarket p' slotIdx = mktKey) ∧
      (acctMktActiveLegs m').toNat = (acctMktActiveLegs m).toNat - 1 ∧
      (acctMktRawBasisLong m').toNat = (acctMktRawBasisLong m).toNat - legSideRawBasis df c mktKey SIDE_LONG pKey slotIdx ∧
      (acctMktRawBasisShort m').toNat = (acctMktRawBasisShort m).toNat - legSideRawBasis df c mktKey SIDE_SHORT pKey slotIdx ∧
      (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat ∧
      (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat ∧
      (acctMktAdlLong m').toNat ≤ ADL_ONE.toNat ∧ (acctMktAdlShort m').toNat ≤ ADL_ONE.toNat ∧
      (acctDexTotalCapital d').toNat + (acctDexTotalInsurance d').toNat + (acctDexTotalResidual d').toNat +
        (acctDexTotalRewards d').toNat + (acctDexTotalBuffer d').toNat =
        (acctDexTotalCapital d).toNat + (acctDexTotalInsurance d).toNat + (acctDexTotalResidual d).toNat +
        (acctDexTotalRewards d).toNat + (acctDexTotalBuffer d).toNat ∧
      (acctMktRealizedPool m').toNat ≤ (acctDexTotalResidual d').toNat ∧
      (acctMktInsurance m').toNat ≤ (acctDexTotalInsurance d').toNat ∧
      (acctMktBuffer m').toNat ≤ (acctDexTotalBuffer d').toNat ∧
      (acctMktRewardAccrued m').toNat ≤ (acctDexTotalRewards d').toNat ∧
      (acctMktTotalPosPnl m').toNat + (acctLegPosPnl p slotIdx).toNat =
        (acctMktTotalPosPnl m).toNat + (if acctLegActive p' slotIdx = 0 then 0 else (acctLegPosPnl p' slotIdx).toNat) ∧
      (acctDexTotalCapital d).toNat - (acctDexTotalCapital d').toNat =
        ((acctPflCapital p).toNat + (acctPflTotalLockedMm p).toNat) - ((acctPflCapital p').toNat + (acctPflTotalLockedMm p').toNat) ∧
      (acctDexTotalCapital d').toNat ≤ (acctDexTotalCapital d).toNat ∧
      (acctPflCapital p').toNat + (acctPflTotalLockedMm p').toNat ≤ (acctPflCapital p).toNat + (acctPflTotalLockedMm p).toNat ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 4 ∨ (5 ≤ o.toNat ∧ o.toNat + 8 ≤ 176) ∨ (256 ≤ o.toNat ∧ (o.toNat + 8 ≤ 288 ∨ (296 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)))) →
        byteArrayReadU64 m'.data o.toNat = byteArrayReadU64 m.data o.toNat) := by
  intro metas c'
  have hMLen : metas.length = 3 + trailMktKeys.length := by simp [metas, clearDeadLegTrailMetas, clearDeadLegMetas]; omega
  have hB : AgaveTxBounds c metas [] clearDeadLegIx := agaveTxBounds_of_chainDataBounded c metas [] clearDeadLegIx hDataB
    (by have : MAX_TX_ACCOUNTS = 255 := rfl; omega) (by change 1 ≤ PACKET_DATA_SIZE; decide)
  let sPre := serializeTx c metas [] clearDeadLegIx df.percProgId; let specs := txAccSpecs c metas []
  have hMetaKeys : metas.map TxAccMeta.key = df.dexKey :: mktKey :: pKey :: trailMktKeys := by
    simp [metas, clearDeadLegTrailMetas, clearDeadLegMetas, List.map_map, Function.comp_def]
  have hAllND : ∀ j (hj : j < metas.length), (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false :=
    txAccSpecs_all_nonDup_of_nodup c metas [] (by rw [hMetaKeys]; exact hKeysNd)
  have hv := serializeTx_valid_input_of_bounds c metas [] clearDeadLegIx df.percProgId hB
  let pDex := accPtr ACC_MEM_LO specs 0; let pMkt := accPtr ACC_MEM_LO specs 1; let pPfl := accPtr ACC_MEM_LO specs 2
  let ixPtr := afterAccsPtr ACC_MEM_LO specs + 8; let pidPtr := ixPtr + UInt64.ofNat clearDeadLegIx.size
  have hOrD : c.acctOrEmpty df.dexKey = d := by unfold Chain.acctOrEmpty; rw [hD]
  have hOrM : c.acctOrEmpty mktKey = m := by unfold Chain.acctOrEmpty; rw [hM]
  have hOrP : c.acctOrEmpty pKey = p := by unfold Chain.acctOrEmpty; rw [hP]
  have hLt0 : 0 < metas.length := by omega
  have hLt1 : 1 < metas.length := by omega
  have hLt2 : 2 < metas.length := by omega
  have hInfo : ∀ j (hj : j < metas.length), ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat ∧
      (accPtr ACC_MEM_LO specs j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := fun j hj =>
    let h := serializeTx_slot_info c metas [] clearDeadLegIx df.percProgId hB hj (hAllND j hj); ⟨h.1, h.2.1⟩
  have hI0 := hInfo 0 hLt0; have hI1 := hInfo 1 hLt1; have hI2 := hInfo 2 hLt2
  change ACC_MEM_LO.toNat ≤ pDex.toNat ∧ pDex.toNat + 88 + (c.acctOrEmpty df.dexKey).data.size + _ < _ at hI0
  change ACC_MEM_LO.toNat ≤ pMkt.toNat ∧ pMkt.toNat + 88 + (c.acctOrEmpty mktKey).data.size + _ < _ at hI1
  change ACC_MEM_LO.toNat ≤ pPfl.toNat ∧ pPfl.toNat + 88 + (c.acctOrEmpty pKey).data.size + _ < _ at hI2
  rw [hOrD, hLiveD.2.1] at hI0; rw [hOrM, hLiveM.2.1] at hI1; rw [hOrP, hLiveP.2.1] at hI2
  have hSepSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSzD : DexOff.size.toNat = 136 := rfl; have hSzM : MktOff.size.toNat = 464 := rfl; have hSzP : PflOff.size.toNat = 976 := rfl
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl; have hMaxL : MAX_LEGS.toNat = 8 := rfl
  have hMaxPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDDataN : (AccountView.dataPtr pDex).toNat = pDex.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hMDataN : (AccountView.dataPtr pMkt).toNat = pMkt.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hFDataN : (AccountView.dataPtr pPfl).toNat = pPfl.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hdV : DexPtrValid (AccountView.dataPtr pDex) := ⟨by omega, by omega⟩
  have hmV : MktPtrValid (AccountView.dataPtr pMkt) := ⟨by omega, by omega⟩
  have hfV : PflPtrValid (AccountView.dataPtr pPfl) := ⟨by omega, by omega⟩
  have hSlotDisj : ∀ i j (hi : i < metas.length) (hj : j < metas.length), i ≠ j →
      (accPtr ACC_MEM_LO specs i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs j).toNat ∨
      (accPtr ACC_MEM_LO specs j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs i).toNat := fun i j hi hj hne =>
    serializeTx_nonDup_disj_slots c metas [] clearDeadLegIx df.percProgId hB hi hj hne (hAllND i hi) (hAllND j hj)
  have hM0 : (metas[0]'hLt0).key = df.dexKey := rfl
  have hM1 : (metas[1]'hLt1).key = mktKey := rfl
  have hM2 : (metas[2]'hLt2).key = pKey := rfl
  have hDisj01s := hSlotDisj 0 1 hLt0 hLt1 (by decide)
  have hDisj02s := hSlotDisj 0 2 hLt0 hLt2 (by decide)
  have hDisj12s := hSlotDisj 1 2 hLt1 hLt2 (by decide)
  change pDex.toNat + 88 + (c.acctOrEmpty (metas[0]'hLt0).key).data.size + 10240 ≤ pMkt.toNat ∨
         pMkt.toNat + 88 + (c.acctOrEmpty (metas[1]'hLt1).key).data.size + 10240 ≤ pDex.toNat at hDisj01s
  change pDex.toNat + 88 + (c.acctOrEmpty (metas[0]'hLt0).key).data.size + 10240 ≤ pPfl.toNat ∨
         pPfl.toNat + 88 + (c.acctOrEmpty (metas[2]'hLt2).key).data.size + 10240 ≤ pDex.toNat at hDisj02s
  change pMkt.toNat + 88 + (c.acctOrEmpty (metas[1]'hLt1).key).data.size + 10240 ≤ pPfl.toNat ∨
         pPfl.toNat + 88 + (c.acctOrEmpty (metas[2]'hLt2).key).data.size + 10240 ≤ pMkt.toNat at hDisj12s
  rw [hM0, hM1, hOrD, hLiveD.2.1, hOrM, hLiveM.2.1, hSzD, hSzM] at hDisj01s
  rw [hM0, hM2, hOrD, hLiveD.2.1, hOrP, hLiveP.2.1, hSzD, hSzP] at hDisj02s
  rw [hM1, hM2, hOrM, hLiveM.2.1, hOrP, hLiveP.2.1, hSzM, hSzP] at hDisj12s
  have hDisjDM : spansDisjoint (AccountView.dataPtr pDex) DexOff.size (AccountView.dataPtr pMkt) MktOff.size := by
    unfold spansDisjoint; rw [hDDataN, hMDataN, hSzD, hSzM]; rcases hDisj01s with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
  have hDisjDF : spansDisjoint (AccountView.dataPtr pDex) DexOff.size (AccountView.dataPtr pPfl) PflOff.size := by
    unfold spansDisjoint; rw [hDDataN, hFDataN, hSzD, hSzP]; rcases hDisj02s with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
  have hDisjMF : spansDisjoint (AccountView.dataPtr pMkt) MktOff.size (AccountView.dataPtr pPfl) PflOff.size := by
    unfold spansDisjoint; rw [hMDataN, hFDataN, hSzM, hSzP]; rcases hDisj12s with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
  have hPid := serializeTx_progId_eq c metas [] clearDeadLegIx df.percProgId hB
  let sIdxU : UInt64 := UInt64.ofNat slotIdx
  have hsIdxN : sIdxU.toNat = slotIdx := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLegOff : ∀ j < 8, ∀ o : UInt64, o.toNat < 104 → Program.legPtrAt (AccountView.dataPtr pPfl) (UInt64.ofNat j) + o = AccountView.dataPtr pPfl + UInt64.ofNat (legOffNat j + o.toNat) := fun j hj o ho => by
    apply UInt64.toNat_inj.mp
    have hLpE : (Program.legPtrAt (AccountView.dataPtr pPfl) (UInt64.ofNat j)).toNat = (AccountView.dataPtr pPfl).toNat + 144 + j * 104 := by
      unfold Program.legPtrAt
      have hm1 : (UInt64.ofNat j * PflOff.legStride).toNat = j * 104 := by rw [UInt64.toNat_mul, UInt64.toNat_ofNat', hStrP, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]; omega), u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]
    rw [u64_add_toNat_noWrap (by omega), hLpE, u64_add_ofNat_toNat_noWrap (by unfold legOffNat; rw [hHdrP, hStrP]; omega)]; unfold legOffNat; rw [hHdrP, hStrP]; omega
  have hRdD64 := fun o ho => serializeTx_slot_readU64_at c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0) hD o (by rw [hLiveD.2.1]; exact ho)
  have hRdM64 := fun o ho => serializeTx_slot_readU64_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM o (by rw [hLiveM.2.1]; exact ho)
  have hRdM8 := fun o ho => serializeTx_slot_readU8_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM o (by rw [hLiveM.2.1]; exact ho)
  have hRdP64 := fun o ho => serializeTx_slot_readU64_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP o (by rw [hLiveP.2.1]; exact ho)
  have hRdL8 : ∀ j < 8, ∀ o : UInt64, o.toNat < 104 → sPre.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) (UInt64.ofNat j) + o) = byteArrayRead p.data (legOffNat j + o.toNat) := fun j hj o ho => by
    have hFit : legOffNat j + o.toNat < 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [hLegOff j hj o ho]; have h := serializeTx_slot_readU8_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP (UInt64.ofNat (legOffNat j + o.toNat)) (by rw [hLiveP.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega); rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
  have hRdL64 : ∀ j < 8, ∀ o : UInt64, o.toNat + 8 ≤ 104 → sPre.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) (UInt64.ofNat j) + o) = byteArrayReadU64 p.data (legOffNat j + o.toNat) := fun j hj o ho => by
    have hFit : legOffNat j + o.toNat + 8 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [hLegOff j hj o (by omega)]; have h := serializeTx_slot_readU64_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP (UInt64.ofNat (legOffNat j + o.toNat)) (by rw [hLiveP.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega); rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
  have hRdLPk : ∀ j < 8, readPubkey sPre (Program.legPtrAt (AccountView.dataPtr pPfl) (UInt64.ofNat j) + LegOff.market) = acctLegMarket p j := fun j hj => by
    have hMO : LegOff.market.toNat = 16 := rfl; have hFit : legOffNat j + LegOff.market.toNat + 32 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [hLegOff j hj LegOff.market (by decide)]; have h := serializeTx_slot_readPubkey_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP (UInt64.ofNat (legOffNat j + LegOff.market.toNat)) (by rw [hLiveP.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega); rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
  have hParse3 := parseStrict3_of_valid_cm (dupErr := PErr.aliasedAccounts) hv (by rw [txAccSpecs_length]; omega) (fun j hj => hAllND j (by omega))
  have hIx0 : sPre.readU8 ixPtr = IxOp.clearDeadLeg := by have h := serializeTx_ix_readU8 c metas [] clearDeadLegIx df.percProgId hB 0 (by decide); rwa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
  have hSidePre : sPre.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) = acctLegSide p slotIdx := hRdL8 slotIdx hSlot LegOff.side (by decide)
  have hRawPre : sPre.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.rawBasis) = acctLegRawBasis p slotIdx := hRdL64 slotIdx hSlot LegOff.rawBasis (by decide)
  have hSyncPre : LegSyncBounds (AccountView.dataPtr pMkt) (AccountView.dataPtr pPfl) sIdxU (sPre.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.rawBasis)) sPre := by
    unfold LegSyncBounds; dsimp only; rw [hRawPre, hRdM64 MktOff.markPrice (by decide), hRdM64 MktOff.mmBps (by decide), hRdM64 MktOff.imBps (by decide), hRdM64 MktOff.minMm (by decide), hRdP64 PflOff.totalMm (by decide), hRdP64 PflOff.totalIm (by decide), hRdP64 PflOff.totalLockedMm (by decide), hRdP64 PflOff.capital (by decide), hRdL64 slotIdx hSlot LegOff.cachedMm (by decide), hRdL64 slotIdx hSlot LegOff.cachedIm (by decide), hRdL64 slotIdx hSlot LegOff.lockedMm (by decide)]
    exact ⟨hLegRdy.2.2.2.1, hLegRdy.2.2.2.2.1, hLegRdy.2.2.2.2.2.1, hLegRdy.2.2.2.2.2.2.1, hLegRdy.2.2.2.2.2.2.2, hLegRdy.2.2.1,
           by have := (acctDexTotalCapital d).toNat_lt; unfold acctPflCapital acctPflTotalLockedMm at hFCapLeD; omega⟩
  have hRawLePre : (sPre.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.rawBasis)).toNat ≤
      (sPre.readU64 (AccountView.dataPtr pMkt + if sPre.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat := by
    rw [hSidePre, hRawPre]; rcases hSide with hL | hS
    · simp only [hL, beq_self_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.rawBasisLong (by decide)]; have hR := hRawLeSide; simp only [hL, beq_self_eq_true, ↓reduceIte] at hR; exact hR
    · simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.rawBasisShort (by decide)]; have hR := hRawLeSide; simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hR; exact hR
  have hAfterNat : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length := hv.accPtr_toNat (Nat.le_refl specs.length)
  have hAfterLt : (afterAccsPtr ACC_MEM_LO specs).toNat + 8 + clearDeadLegIx.size + 32 < 2 ^ 64 := by
    have hno := hB.2.2; change ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + clearDeadLegIx.size + 32 < 2 ^ 64 at hno
    rw [hAfterNat, show accOffsetNat specs specs.length = totalAccsBytes specs from rfl]; exact hno
  have hIxPtrN : ixPtr.toNat = (afterAccsPtr ACC_MEM_LO specs).toNat + 8 := by dsimp only [ixPtr]; have h8 : (8 : UInt64).toNat = 8 := rfl; exact u64_add_toNat_noWrap (by omega)
  have hPidPtrN : pidPtr.toNat = ixPtr.toNat + clearDeadLegIx.size := by
    dsimp only [pidPtr]; have hSzN : (UInt64.ofNat clearDeadLegIx.size).toNat = clearDeadLegIx.size := by decide
    rw [u64_add_toNat_noWrap (by rw [hSzN]; omega), hSzN]
  have hPidBnd : ∀ j (hj : j < metas.length),
      (accPtr ACC_MEM_LO specs j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 ≤ pidPtr.toNat ∧
      pidPtr.toNat + 32 < 2 ^ 64 := fun j hj =>
    serializeTx_nonDup_disj_progId c metas [] clearDeadLegIx df.percProgId hB hj (hAllND j hj)
  have hPid0 := hPidBnd 0 hLt0; have hPid1 := hPidBnd 1 hLt1; have hPid2 := hPidBnd 2 hLt2
  change pDex.toNat + 88 + (c.acctOrEmpty (metas[0]'hLt0).key).data.size + 10240 ≤ pidPtr.toNat ∧ _ at hPid0
  change pMkt.toNat + 88 + (c.acctOrEmpty (metas[1]'hLt1).key).data.size + 10240 ≤ pidPtr.toNat ∧ _ at hPid1
  change pPfl.toNat + 88 + (c.acctOrEmpty (metas[2]'hLt2).key).data.size + 10240 ≤ pidPtr.toNat ∧ _ at hPid2
  rw [hM0, hOrD, hLiveD.2.1, hSzD] at hPid0; rw [hM1, hOrM, hLiveM.2.1, hSzM] at hPid1; rw [hM2, hOrP, hLiveP.2.1, hSzP] at hPid2
  have hMetaDisj : CrossClearMetaDisj pDex pMkt pPfl pidPtr sIdxU := by
    have h8k : ABI.accKeyOffset.toNat = 8 := rfl; have h40o : ABI.accOwnerOffset.toNat = 40 := rfl; have h80d : ABI.accDataLenOffset.toNat = 80 := rfl
    have h32u : (32 : UInt64).toNat = 32 := rfl; have h8u : (8 : UInt64).toNat = 8 := rfl
    have h40p : pMkt.toNat + 40 ≤ 2 ^ 64 := by omega
    have h80pM : pMkt.toNat + 80 ≤ 2 ^ 64 := by omega
    have h80pP : pPfl.toNat + 80 ≤ 2 ^ 64 := by omega
    refine ⟨fun x hx => ?_,
      by unfold AccountView.ownerPtr; rw [u64_add_toNat_noWrap (by omega), h40o]; omega,
      by rw [u64_add_toNat_noWrap (by omega), h80d]; omega,
      by omega,
      by rw [u64_add_toNat_noWrap (by omega), h80d]; omega⟩
    have hxLoAndDisj : ∀ a b : Nat, a ≤ x.toNat → x.toNat < b → b ≤ pMkt.toNat + 88 → (b ≤ pDex.toNat + 88 ∨ pDex.toNat + 88 + 136 ≤ a) →
        (b ≤ pPfl.toNat + 88 ∨ pPfl.toNat + 88 + 976 ≤ a) → STACK_MEM_HI.toNat ≤ a →
        STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ CrossClearDexW (AccountView.dataPtr pDex) x ∧ ¬ CrossClearMktW (AccountView.dataPtr pMkt) x ∧ ¬ CrossClearPflW (AccountView.dataPtr pPfl) sIdxU x :=
      fun a b hxa hxb hM hD hP hS =>
        ⟨by omega,
         fun hd0 => by have hIn := crossClearDexW_sub hdV hd0; have := hIn.1; have := hIn.2; rw [hSzD] at *; omega,
         fun hm0 => by have hIn := crossClearMktW_sub hmV hm0; have := hIn.1; have := hIn.2; rw [hSzM] at *; omega,
         fun hp0 => by have hIn := crossClearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp0; have := hIn.1; have := hIn.2; rw [hSzP] at *; omega⟩
    rcases hx with h | h | h | h | rfl | h
    · have ha := h.1; have hb := h.2; unfold AccountView.keyPtr at ha hb; rw [u64_add_toNat_noWrap (by omega), h8k] at ha hb; rw [h32u] at hb
      exact hxLoAndDisj (pMkt.toNat + 8) (pMkt.toNat + 40) ha hb (by omega) (by rcases hDisj01s with h0 | h0 <;> omega) (by rcases hDisj12s with h0 | h0 <;> omega) (by omega)
    · have ha := h.1; have hb := h.2; unfold AccountView.ownerPtr at ha hb; rw [u64_add_toNat_noWrap (by omega), h40o] at ha hb; rw [h32u] at hb
      exact hxLoAndDisj (pMkt.toNat + 40) (pMkt.toNat + 72) ha hb (by omega) (by rcases hDisj01s with h0 | h0 <;> omega) (by rcases hDisj12s with h0 | h0 <;> omega) (by omega)
    · have ha := h.1; have hb := h.2; rw [u64_add_toNat_noWrap (by omega), h80d] at ha hb; rw [h8u] at hb
      exact hxLoAndDisj (pMkt.toNat + 80) (pMkt.toNat + 88) ha hb (by omega) (by rcases hDisj01s with h0 | h0 <;> omega) (by rcases hDisj12s with h0 | h0 <;> omega) (by omega)
    · have ha := h.1; have hb := h.2; rw [h32u] at hb
      exact ⟨by omega,
        fun hd0 => by have hIn := crossClearDexW_sub hdV hd0; have := hIn.1; have := hIn.2; rw [hSzD] at *; omega,
        fun hm0 => by have hIn := crossClearMktW_sub hmV hm0; have := hIn.1; have := hIn.2; rw [hSzM] at *; omega,
        fun hp0 => by have hIn := crossClearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp0; have := hIn.1; have := hIn.2; rw [hSzP] at *; omega⟩
    · refine ⟨by omega,
        fun hd0 => by have hIn := crossClearDexW_sub hdV hd0; have := hIn.1; have := hIn.2; rw [hSzD] at *; rcases hDisj02s with h0 | h0 <;> omega,
        fun hm0 => by have hIn := crossClearMktW_sub hmV hm0; have := hIn.1; have := hIn.2; rw [hSzM] at *; rcases hDisj12s with h0 | h0 <;> omega,
        fun hp0 => by have hIn := crossClearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp0; have := hIn.1; have := hIn.2; rw [hSzP] at *; omega⟩
    · have ha := h.1; have hb := h.2; rw [u64_add_toNat_noWrap (by omega), h80d] at ha hb; rw [h8u] at hb
      refine ⟨by omega,
        fun hd0 => by have hIn := crossClearDexW_sub hdV hd0; have := hIn.1; have := hIn.2; rw [hSzD] at *; rcases hDisj02s with h0 | h0 <;> omega,
        fun hm0 => by have hIn := crossClearMktW_sub hmV hm0; have := hIn.1; have := hIn.2; rw [hSzM] at *; rcases hDisj12s with h0 | h0 <;> omega,
        fun hp0 => by have hIn := crossClearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp0; have := hIn.1; have := hIn.2; rw [hSzP] at *; omega⟩
  let trailAccs : List AccountView := (List.range trailMktKeys.length).map (fun k => accPtr ACC_MEM_LO specs (3 + k))
  have hTrKey : ∀ k (hk : k < trailMktKeys.length), (metas[3 + k]'(by omega)).key = trailMktKeys[k]'hk := fun k hk => by
    have h : ({ key := trailMktKeys[k]'hk, isWritable := false } : TxAccMeta) =
        (clearDeadLegTrailMetas df.dexKey mktKey pKey trailMktKeys)[3 + k]'(by simp [clearDeadLegTrailMetas, clearDeadLegMetas]; omega) := by
      unfold clearDeadLegTrailMetas clearDeadLegMetas; rw [List.getElem_append_right (by simp)]; simp
    exact congrArg TxAccMeta.key h.symm
  have hTrB : ∀ mA ∈ trailAccs, STACK_MEM_HI.toNat ≤ mA.toNat ∧ mA.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 ∧ mA ≠ 0 := fun mA hmA => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmA; rw [List.mem_range] at hk
    have hIk := hInfo (3 + k) (by omega)
    have hSz := hTrSizes (trailMktKeys[k]'hk) (List.getElem_mem hk)
    rw [hTrKey k hk] at hIk
    exact ⟨by omega, by omega, fun e => by have := congrArg UInt64.toNat e; change _ = 0 at this; omega⟩
  have hTrDisj : ∀ mA ∈ trailAccs, ∀ x, inSpan mA (88 + MktOff.size) x →
      ¬ CrossClearDexW (AccountView.dataPtr pDex) x ∧ ¬ CrossClearMktW (AccountView.dataPtr pMkt) x ∧ ¬ CrossClearPflW (AccountView.dataPtr pPfl) sIdxU x := by
    intro mA hmA x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmA; rw [List.mem_range] at hk
    have hIk := hInfo (3 + k) (by omega); have hSz := hTrSizes (trailMktKeys[k]'hk) (List.getElem_mem hk)
    rw [hTrKey k hk] at hIk
    have h88M : (88 + MktOff.size).toNat = 552 := by decide
    have ha := hx.1; have hb := hx.2; rw [h88M] at hb
    have hd0 := hSlotDisj 0 (3 + k) hLt0 (by omega) (by omega)
    have hd1 := hSlotDisj 1 (3 + k) hLt1 (by omega) (by omega)
    have hd2 := hSlotDisj 2 (3 + k) hLt2 (by omega) (by omega)
    change pDex.toNat + 88 + (c.acctOrEmpty (metas[0]'hLt0).key).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs (3 + k)).toNat ∨
           (accPtr ACC_MEM_LO specs (3 + k)).toNat + 88 + (c.acctOrEmpty (metas[3 + k]'(by omega)).key).data.size + 10240 ≤ pDex.toNat at hd0
    change pMkt.toNat + 88 + (c.acctOrEmpty (metas[1]'hLt1).key).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs (3 + k)).toNat ∨
           (accPtr ACC_MEM_LO specs (3 + k)).toNat + 88 + (c.acctOrEmpty (metas[3 + k]'(by omega)).key).data.size + 10240 ≤ pMkt.toNat at hd1
    change pPfl.toNat + 88 + (c.acctOrEmpty (metas[2]'hLt2).key).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs (3 + k)).toNat ∨
           (accPtr ACC_MEM_LO specs (3 + k)).toNat + 88 + (c.acctOrEmpty (metas[3 + k]'(by omega)).key).data.size + 10240 ≤ pPfl.toNat at hd2
    rw [hTrKey k hk, hM0, hOrD, hLiveD.2.1] at hd0
    rw [hTrKey k hk, hM1, hOrM, hLiveM.2.1] at hd1
    rw [hTrKey k hk, hM2, hOrP, hLiveP.2.1] at hd2
    exact ⟨fun hdW => by have hIn := crossClearDexW_sub hdV hdW; have := hIn.1; have := hIn.2; rw [hSzD] at *; rcases hd0 with h | h <;> omega,
           fun hmW => by have hIn := crossClearMktW_sub hmV hmW; have := hIn.1; have := hIn.2; rw [hSzM] at *; rcases hd1 with h | h <;> omega,
           fun hpW => by have hIn := crossClearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hpW; have := hIn.1; have := hIn.2; rw [hSzP] at *; rcases hd2 with h | h <;> omega⟩
  have hTrNeMkt : ∀ mA ∈ trailAccs, accKey sPre mA ≠ accKey sPre pMkt := fun mA hmA e => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmA; rw [List.mem_range] at hk
    rw [serializeTx_slot_accKey c metas [] clearDeadLegIx df.percProgId hB (by omega) (hAllND (3 + k) (by omega)),
        serializeTx_slot_accKey c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1),
        hTrKey k hk] at e
    change trailMktKeys[k] = mktKey at e
    have hNd1 := (List.nodup_cons.mp hKeysNd).2
    exact (List.nodup_cons.mp hNd1).1 (by simp [← e, List.getElem_mem])
  have hTrChain : trailAccs ≠ [] → ∀ ts, AccountView.nextCursor pPfl sPre = .ok ts sPre → Liveness.TrailAccChain sPre ts trailAccs := fun hNe ts hNx => by
    have hPos : 0 < trailMktKeys.length := by
      rcases Nat.eq_zero_or_pos trailMktKeys.length with h0 | hpos
      · exfalso; apply hNe; simp [trailAccs, h0]
      · exact hpos
    have hNxSpec := hv.nextCursor_at (k := 2) (by rw [txAccSpecs_length]; omega)
    change AccountView.nextCursor pPfl sPre = .ok (accPtr ACC_MEM_LO specs 3) sPre at hNxSpec
    rw [hNxSpec] at hNx; cases hNx
    exact trailAccChain_of_valid_cm hv trailMktKeys.length 3 (by rw [txAccSpecs_length]; omega)
      (fun j hj => hAllND j (by rw [← txAccSpecs_length (c := c) (metas := metas) (signers := [])]; exact hj.2))
  have hOtherFresh : CrossOtherLegsFresh sPre (AccountView.dataPtr pPfl) sIdxU pMkt pidPtr sPre.slot trailAccs := by
    intro j hj hne lp hActJ hSideJ
    have hneN : j ≠ slotIdx := fun h => hne (by rw [h, hsIdxN])
    have hActJ' : byteArrayRead p.data (legOffNat j + LegOff.active.toNat) ≠ 0 := by
      have h := hRdL8 j hj LegOff.active (by decide); change sPre.mem _ = _ at h; rwa [h] at hActJ
    have hSideJ' : byteArrayRead p.data (legOffNat j + LegOff.side.toNat) ≠ SIDE_FLAT := by
      have h := hRdL8 j hj LegOff.side (by decide); change sPre.mem _ = _ at h; rwa [h] at hSideJ
    obtain ⟨hMkIn, mB, hMB, hRS, hFreshOr⟩ := hOtherLegs j hj hneN hActJ' hSideJ'
    obtain ⟨k0, hk0, hk0Eq⟩ := List.mem_iff_getElem.mp hMkIn
    have hRSPre : sPre.readU64 (lp + LegOff.lastRefreshSlot) = sPre.slot :=
      (hRdL64 j hj LegOff.lastRefreshSlot (by decide)).trans hRS
    refine ⟨hRSPre, ⟨accPtr ACC_MEM_LO specs (3 + k0), List.mem_cons_of_mem pMkt (List.mem_map.mpr ⟨k0, List.mem_range.mpr hk0, rfl⟩),
      (hTrB _ (List.mem_map.mpr ⟨k0, List.mem_range.mpr hk0, rfl⟩)).2.2,
      by rw [serializeTx_slot_accKey c metas [] clearDeadLegIx df.percProgId hB (by omega) (hAllND (3 + k0) (by omega)),
             hTrKey k0 hk0, hk0Eq, hRdLPk j hj]⟩, ?_⟩
    intro mA hmA hKeyEq
    rcases List.mem_cons.mp hmA with rfl | hmTrail
    · exfalso
      rw [serializeTx_slot_accKey c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1), hRdLPk j hj] at hKeyEq
      change mktKey = acctLegMarket p j at hKeyEq
      have hNd1 := (List.nodup_cons.mp hKeysNd).2
      exact (List.nodup_cons.mp hNd1).1 (by simp [hKeyEq, hMkIn])
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmTrail; rw [List.mem_range] at hk
      have hK3Eq : (metas[3 + k]'(by omega)).key = acctLegMarket p j := by
        rw [serializeTx_slot_accKey c metas [] clearDeadLegIx df.percProgId hB (by omega) (hAllND (3 + k) (by omega)), hRdLPk j hj] at hKeyEq
        exact hKeyEq
      have hMA : c.accts (metas[3 + k]'(by omega)).key = some mB := by rw [hK3Eq]; exact hMB
      have hOrMB : c.acctOrEmpty (metas[3 + k]'(by omega)).key = mB := by unfold Chain.acctOrEmpty; rw [hMA]
      have hPflB : ∀ o : UInt64, o.toNat < 104 → sPre.mem (lp + o) = byteArrayRead p.data (144 + j * 104 + o.toNat) := fun o ho => by
        have h := hRdL8 j hj o ho; unfold legOffNat at h; rw [hHdrP, hStrP] at h; exact h
      have hPfl64 : ∀ o : UInt64, o.toNat + 8 ≤ 104 → sPre.readU64 (lp + o) = byteArrayReadU64 p.data (144 + j * 104 + o.toNat) := fun o ho => by
        have h := hRdL64 j hj o ho; unfold legOffNat at h; rw [hHdrP, hStrP] at h; exact h
      rcases hFreshOr with ⟨hBk0, hCLF⟩ | ⟨hBkNe, hBOwn, hBLen, hBMag, hLtK, hLossGt⟩
      · have hKOffFit : (if byteArrayRead p.data (144 + j * 104 + LegOff.side.toNat) == SIDE_LONG then MktOff.kLong else MktOff.kShort).toNat + 8 ≤ MktOff.size.toNat := by split <;> decide
        have hAOffFit : (if byteArrayRead p.data (144 + j * 104 + LegOff.side.toNat) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort).toNat + 8 ≤ MktOff.size.toNat := by split <;> decide
        have hMkt64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
            sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (3 + k)) + o) = byteArrayReadU64 mB.data o.toNat := fun o ho =>
          serializeTx_slot_readU64_at c metas [] clearDeadLegIx df.percProgId hB (by omega) (hAllND (3 + k) (by omega)) hMA o (by rw [hCLF.mktDataLen]; exact ho)
        have hSideEq := hPflB LegOff.side (by decide)
        have hRawBEq := hPfl64 LegOff.rawBasis (by decide)
        have hAdlEq : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (3 + k)) +
            if byteArrayRead p.data (144 + j * 104 + LegOff.side.toNat) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) =
            byteArrayReadU64 mB.data (if byteArrayRead p.data (144 + j * 104 + LegOff.side.toNat) == SIDE_LONG then MktOff.adlLong.toNat else MktOff.adlShort.toNat) := by
          rw [hMkt64 _ hAOffFit]; split <;> rfl
        have hBkPre : sPre.mem (lp + LegOff.bankruptMark) = 0 := (hPflB LegOff.bankruptMark (by decide)).trans hBk0
        exact Or.inl ⟨hBkPre,
          { mktOwner := by rw [hPid, serializeTx_slot_accOwner c metas [] clearDeadLegIx df.percProgId hB (by omega) (hAllND (3 + k) (by omega)), hOrMB]; exact hCLF.mktOwner
            mktDataLen := by rw [serializeTx_slot_accDataLen c metas [] clearDeadLegIx df.percProgId hB (by omega) (hAllND (3 + k) (by omega)), hOrMB, hCLF.mktDataLen]; rfl
            mktMagic := (serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB (by omega) (hAllND (3 + k) (by omega)) hMA MktOff.magic (by rw [hCLF.mktDataLen]; decide)).trans hCLF.mktMagic
            notBankrupt := hBkPre
            entryKEq := by
              dsimp only; rw [hSideEq, hPfl64 LegOff.entryK (by decide), hMkt64 _ hKOffFit]
              have hE := hCLF.entryKEq; dsimp only at hE
              by_cases hS : (byteArrayRead p.data (144 + j * 104 + LegOff.side.toNat) == SIDE_LONG) = true <;>
                simp only [hS, Bool.false_eq_true, ↓reduceIte] at hE ⊢ <;> exact hE
            postOracOk := by rw [hMkt64 MktOff.lastOracleSlot (by decide), hPflB LegOff.postOracle (by decide)]; exact hCLF.postOracOk
            effRawNoOv := by dsimp only; rw [hSideEq, hRawBEq, hAdlEq]; exact hCLF.effRawNoOv
            marginNoOv1 := by dsimp only; rw [hSideEq, hRawBEq, hAdlEq, hMkt64 MktOff.markPrice (by decide)]; exact hCLF.marginNoOv1
            marginNoOv2 := by dsimp only; rw [hSideEq, hRawBEq, hAdlEq, hMkt64 MktOff.markPrice (by decide), hMkt64 MktOff.mmBps (by decide)]; exact hCLF.marginNoOv2
            cachedMmMatch := by dsimp only; rw [hSideEq, hRawBEq, hAdlEq, hMkt64 MktOff.markPrice (by decide), hMkt64 MktOff.mmBps (by decide), hMkt64 MktOff.minMm (by decide), hPfl64 LegOff.cachedMm (by decide)]; exact hCLF.cachedMmMatch }⟩
      · have hKOffFit : (if byteArrayRead p.data (144 + j * 104 + LegOff.side.toNat) == SIDE_LONG then MktOff.kLong else MktOff.kShort).toNat + 8 ≤ MktOff.size.toNat := by split <;> decide
        have hMkt64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
            sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (3 + k)) + o) = byteArrayReadU64 mB.data o.toNat := fun o ho =>
          serializeTx_slot_readU64_at c metas [] clearDeadLegIx df.percProgId hB (by omega) (hAllND (3 + k) (by omega)) hMA o (by rw [hBLen]; exact ho)
        have hSideEq := hPflB LegOff.side (by decide)
        have hKEq : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (3 + k)) + if sPre.mem (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) =
            byteArrayReadU64 mB.data (if byteArrayRead p.data (144 + j * 104 + LegOff.side.toNat) == SIDE_LONG then MktOff.kLong.toNat else MktOff.kShort.toNat) := by
          rw [hSideEq, hMkt64 _ hKOffFit]; split <;> rfl
        have hEKPre := hPfl64 LegOff.entryK (by decide)
        have hRBPre := hPfl64 LegOff.rawBasis (by decide)
        have hPnlPre := hPfl64 LegOff.posPnl (by decide)
        have hLkPre := hPfl64 LegOff.lockedMm (by decide)
        refine Or.inr ⟨by rw [hPflB LegOff.bankruptMark (by decide)]; exact hBkNe,
          by rw [hPid, serializeTx_slot_accOwner c metas [] clearDeadLegIx df.percProgId hB (by omega) (hAllND (3 + k) (by omega)), hOrMB]; exact hBOwn,
          by rw [serializeTx_slot_accDataLen c metas [] clearDeadLegIx df.percProgId hB (by omega) (hAllND (3 + k) (by omega)), hOrMB, hBLen]; rfl,
          (serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB (by omega) (hAllND (3 + k) (by omega)) hMA MktOff.magic (by rw [hBLen]; decide)).trans hBMag,
          by rw [hKEq, hEKPre]; exact hLtK,
          by rw [hPnlPre, hRdP64 PflOff.capital (by decide), hLkPre, hRBPre, hEKPre, hKEq]; exact hLossGt⟩
  obtain ⟨sPost, _, hDispFn, hPostOut, _, _, hLegClosedS, hActEq, _, hRSub, _, _, _, hOiLe, _, hOtherOi, hOtherR,
          hPostAdlL, hPostAdlS, hPost5, hPostMR, hPostMI, hPostMB, hPostRew, hPostTP, hPostCapDeb, hPostDCLe, hPostFCapLe, hPostMkt, hPostM0⟩ :=
    op13_clearDeadLeg_crossMargin_trailing_succeeds (input := ACC_MEM_LO) (s := sPre) (dex := pDex) (mkt := pMkt) (pfl := pPfl)
      (ix := { ptr := ixPtr, len := UInt64.ofNat clearDeadLegIx.size }) (progId := pidPtr) (slotIdx := sIdxU) (trailAccs := trailAccs)
      hParse3 (by change 400 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hDisjDM hDisjDF hDisjMF
      ((serializeTx_slot_accIsWritable c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0)).mpr (metaIsWritable_of_getElem metas hLt0 rfl))
      ((serializeTx_slot_accIsWritable c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1)).mpr (metaIsWritable_of_getElem metas hLt1 rfl))
      ((serializeTx_slot_accIsWritable c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2)).mpr (metaIsWritable_of_getElem metas hLt2 rfl))
      (by rw [hPid, serializeTx_slot_accOwner c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0)]; change (c.acctOrEmpty df.dexKey).owner = _; rw [hOrD]; exact hLiveD.1)
      (by rw [serializeTx_slot_accDataLen c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0)]; change UInt64.ofNat (c.acctOrEmpty df.dexKey).data.size = _; rw [hOrD, hLiveD.2.1]; rfl)
      ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0) hD 0 (by rw [hLiveD.2.1]; decide)).trans hLiveD.2.2)
      (by rw [hPid, serializeTx_slot_accOwner c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1)]; change (c.acctOrEmpty mktKey).owner = _; rw [hOrM]; exact hLiveM.1)
      (by rw [serializeTx_slot_accDataLen c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1)]; change UInt64.ofNat (c.acctOrEmpty mktKey).data.size = _; rw [hOrM, hLiveM.2.1]; rfl)
      ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM 0 (by rw [hLiveM.2.1]; decide)).trans hLiveM.2.2)
      (by rw [hPid, serializeTx_slot_accOwner c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2)]; change (c.acctOrEmpty pKey).owner = _; rw [hOrP]; exact hLiveP.1)
      (by rw [serializeTx_slot_accDataLen c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2)]; change UInt64.ofNat (c.acctOrEmpty pKey).data.size = _; rw [hOrP, hLiveP.2.1]; rfl)
      ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP 0 (by rw [hLiveP.2.1]; decide)).trans hLiveP.2.2)
      (by rw [serializeTx_slot_accKey c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0), serializeTx_slot_readPubkey_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM MktOff.dex (by rw [hLiveM.2.1]; decide)]; exact hDexM.symm)
      (by rw [serializeTx_slot_accKey c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0), serializeTx_slot_readPubkey_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP PflOff.dex (by rw [hLiveP.2.1]; decide)]; exact hDexP.symm)
      ((hRdM8 MktOff.status (by decide)).trans hWD) (by rw [hsIdxN]; exact hSlot) (by rw [hRdL8 slotIdx hSlot LegOff.active (by decide)]; exact hAct)
      (by rw [hRdL64 slotIdx hSlot LegOff.marketId (by decide), hRdM64 MktOff.marketId (by decide)]; exact hLegRdy.1)
      (fun j hj => by rw [hsIdxN] at hj; rw [hRdL8 j (by omega) LegOff.active (by decide), hRdL64 j (by omega) LegOff.marketId (by decide), hRdM64 MktOff.marketId (by decide)]; exact hLegRdy.2.1 j hj)
      ⟨by unfold AccountView.keyPtr; have h8 : ABI.accKeyOffset.toNat = 8 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega, by unfold AccountView.keyPtr; have h8 : ABI.accKeyOffset.toNat = 8 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega⟩
      (by rw [serializeTx_slot_accKey c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1), hRdLPk slotIdx hSlot]; exact hLegMkt.symm)
      (by rw [hSidePre]; rcases hSide with h | h <;> (rw [h]; decide)) (by rw [hRawPre]; exact hRawPos)
      (by rw [hRdM64 MktOff.adlLong (by decide)]; exact hAdlL) (by rw [hRdM64 MktOff.adlShort (by decide)]; exact hAdlS) (by rw [hRdM64 MktOff.activeLegs (by decide)]; exact hActGe1)
      (by rw [hRdL64 slotIdx hSlot LegOff.posPnl (by decide), hRdM64 MktOff.totalPosPnl (by decide)]; exact hPnlLeT)
      (by rw [hRdM64 MktOff.buffer (by decide), hRdD64 DexOff.totalBuffer (by decide)]; exact hBGe)
      (by rw [hRdM64 MktOff.insurance (by decide), hRdD64 DexOff.totalInsurance (by decide)]; exact hIGe)
      (by rw [hRdM64 MktOff.realizedPool (by decide), hRdD64 DexOff.totalResidual (by decide)]; exact hRGe)
      (by rw [hRdM64 MktOff.rewardAccrued (by decide), hRdD64 DexOff.totalRewards (by decide)]; exact hRewGe)
      (by rw [hRdD64 DexOff.totalCapital (by decide), hRdD64 DexOff.totalInsurance (by decide), hRdD64 DexOff.totalResidual (by decide), hRdD64 DexOff.totalRewards (by decide), hRdD64 DexOff.totalBuffer (by decide)]; exact h5Ov)
      (by rw [hRdP64 PflOff.capital (by decide), hRdP64 PflOff.totalLockedMm (by decide), hRdD64 DexOff.totalCapital (by decide)]; exact hFCapLeD)
      (by rw [hRdL64 slotIdx hSlot LegOff.lockedMm (by decide), hRdP64 PflOff.totalLockedMm (by decide)]; exact hLegRdy.2.2.1) hSyncPre hRawLePre
      (by dsimp only; rw [hSidePre]; rcases hSide with hL | hS
          · simp only [hL, beq_self_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.oiLong (by decide), hRdM64 MktOff.rawBasisLong (by decide)]; exact hOiL
          · simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.oiShort (by decide), hRdM64 MktOff.rawBasisShort (by decide)]; exact hOiS)
      hMetaDisj (by rw [hv.numAccsEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hv.lenLt64; omega)]; simp [specs, trailAccs, txAccSpecs_length, hMLen])
      ⟨by omega, by omega⟩ ⟨by omega, by omega, fun e => by have := congrArg UInt64.toNat e; change _ = 0 at this; omega⟩
      hTrB hTrDisj hTrNeMkt hTrChain hOtherFresh
  have hDispOk := hDispFn _ _ hv.parseIxOnly_valid (by change UInt64.ofNat clearDeadLegIx.size ≥ 1; decide) hIx0
  have hC'Eq : c' = commitTx c metas [] sPost := executeChainTxn_of_ok c df.percProgId Program.dispatch metas [] clearDeadLegIx hDispOk
  have hNotWrite : ∀ {j : Nat} (hj : j < 3) {x : UInt64}, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = sPre.mem x := fun {j} hj {x} hx => by
    have hD0 := inSlotOwnerDataLen_disj_data_span c metas [] clearDeadLegIx hB hLt0 (by omega) (hAllND 0 hLt0) (hAllND j (by omega)) 0 DexOff.size (by change _ ≤ (c.acctOrEmpty df.dexKey).data.size; rw [hOrD, hLiveD.2.1]; decide) hx
    have hD1 := inSlotOwnerDataLen_disj_data_span c metas [] clearDeadLegIx hB hLt1 (by omega) (hAllND 1 hLt1) (hAllND j (by omega)) 0 MktOff.size (by change _ ≤ (c.acctOrEmpty mktKey).data.size; rw [hOrM, hLiveM.2.1]; decide) hx
    have hD2 := inSlotOwnerDataLen_disj_data_span c metas [] clearDeadLegIx hB hLt2 (by omega) (hAllND 2 hLt2) (hAllND j (by omega)) 0 PflOff.size (by change _ ≤ (c.acctOrEmpty pKey).data.size; rw [hOrP, hLiveP.2.1]; decide) hx
    have hInfoJ := hInfo j (by omega)
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h40' : (40 : UInt64).toNat = 40 := rfl; have h80' : (80 : UInt64).toNat = 80 := rfl
      rcases hx with h | h <;> (have h1 := h.1; rw [u64_add_toNat_noWrap (by omega)] at h1; omega)
    exact hPostOut x (by omega) (fun hd0 => hD0 (by rw [u64_add_0]; exact crossClearDexW_sub hdV hd0)) (fun hm => hD1 (by rw [u64_add_0]; exact crossClearMktW_sub hmV hm)) (fun hp => hD2 (by rw [u64_add_0]; exact crossClearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp))
  obtain ⟨d', hD', hDOwn', hDSz', _, _, _, hDU32', hDU64', _⟩ := commitTx_writable_slot_read c metas [] clearDeadLegIx df.percProgId sPost df.dexKey d hB hD 0 hLt0 rfl (hAllND 0 hLt0) (metaIsWritable_of_getElem metas hLt0 rfl) (fun x hx => hNotWrite (j := 0) (by decide) (Or.inl hx)) (fun x hx => hNotWrite (j := 0) (by decide) (Or.inr hx))
  obtain ⟨m', hM', hMOwn', hMSz', _, hMByte', _, hMU32', hMU64', hMPk'⟩ := commitTx_writable_slot_read c metas [] clearDeadLegIx df.percProgId sPost mktKey m hB hM 1 hLt1 rfl (hAllND 1 hLt1) (metaIsWritable_of_getElem metas hLt1 rfl) (fun x hx => hNotWrite (j := 1) (by decide) (Or.inl hx)) (fun x hx => hNotWrite (j := 1) (by decide) (Or.inr hx))
  obtain ⟨p', hP', hPOwn', hPSz', _, hPByte', _, hPU32', hPU64', hPPk'⟩ := commitTx_writable_slot_read c metas [] clearDeadLegIx df.percProgId sPost pKey p hB hP 2 hLt2 rfl (hAllND 2 hLt2) (metaIsWritable_of_getElem metas hLt2 rfl) (fun x hx => hNotWrite (j := 2) (by decide) (Or.inl hx)) (fun x hx => hNotWrite (j := 2) (by decide) (Or.inr hx))
  rw [← hC'Eq] at hD' hM' hP'
  have hDKeep0 : ∀ x, inSpan (AccountView.dataPtr pDex + 0) 4 x → sPost.mem x = sPre.mem x := fun x hx => by
    have h4 : (4 : UInt64).toNat = 4 := rfl; have h96 : (96 : UInt64).toNat = 96 := rfl; have h40 : (40 : UInt64).toNat = 40 := rfl
    have h1 := hx.1; have h2 := hx.2; rw [u64_add_0] at h1 h2
    have hxd : inSpan (AccountView.dataPtr pDex) DexOff.size x := by unfold inSpan; rw [hSzD]; exact ⟨h1, by omega⟩
    exact hPostOut x (by omega)
      (fun hd0 => by have a := hd0.1; have b := hd0.2; rw [u64_add_toNat_noWrap (by omega)] at a b; omega)
      (fun hm0 => not_inSpan_of_spansDisjoint hDisjDM (crossClearMktW_sub hmV hm0) hxd)
      (fun hp0 => not_inSpan_of_spansDisjoint hDisjDF (crossClearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp0) hxd)
  have hMKeep : ∀ off len : Nat, off + len ≤ 464 → (off + len ≤ 4 ∨ (5 ≤ off ∧ off + len ≤ 176) ∨ (256 ≤ off ∧ (off + len ≤ 288 ∨ (296 ≤ off ∧ off + len ≤ 360)))) →
      ∀ x, inSpan (AccountView.dataPtr pMkt + UInt64.ofNat off) (UInt64.ofNat len) x → sPost.mem x = sPre.mem x := fun off len hfit hsep x hx => by
    have h4u : (4 : UInt64).toNat = 4 := rfl; have h1u : (1 : UInt64).toNat = 1 := rfl
    have h176 : (176 : UInt64).toNat = 176 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl
    have h208 : (208 : UInt64).toNat = 208 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl; have h288 : (288 : UInt64).toNat = 288 := rfl
    have h360 : (360 : UInt64).toNat = 360 := rfl; have h400 : (400 : UInt64).toNat = 400 := rfl; have h440 : (440 : UInt64).toNat = 440 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 := hx.1; have h2 := hx.2; rw [u64_add_ofNat_toNat_noWrap (by omega)] at h1 h2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h2
    have hxm : inSpan (AccountView.dataPtr pMkt) MktOff.size x := by unfold inSpan; rw [hSzM]; exact ⟨by omega, by omega⟩
    exact hPostOut x (by omega)
      (fun hd0 => not_inSpan_of_spansDisjoint hDisjDM hxm (crossClearDexW_sub hdV hd0))
      (fun hm => by rcases hm with h | h | h | h | h | h | h <;> (have a := h.1; have b := h.2; rw [u64_add_toNat_noWrap (by omega)] at a b; rcases hsep with _ | ⟨_, _⟩ | ⟨_, _ | ⟨_, _⟩⟩ <;> omega))
      (fun hp => not_inSpan_of_spansDisjoint hDisjMF (crossClearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp) hxm)
  have hPKeep : ∀ off len : Nat, off + len ≤ 976 → (off + len ≤ 16 ∨ (24 ≤ off ∧ off + len ≤ 88) ∨ (144 ≤ off ∧ (off + len ≤ legOffNat slotIdx ∨ legOffNat slotIdx + 104 ≤ off))) →
      ∀ x, inSpan (AccountView.dataPtr pPfl + UInt64.ofNat off) (UInt64.ofNat len) x → sPost.mem x = sPre.mem x := fun off len hfit hsep x hx => by
    have h16 : (16 : UInt64).toNat = 16 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h88 : (88 : UInt64).toNat = 88 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl
    have h1a := hx.1; have h2a := hx.2; rw [u64_add_ofNat_toNat_noWrap (by omega)] at h1a h2a; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h2a
    have hLpN : (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU).toNat = (AccountView.dataPtr pPfl).toNat + 144 + slotIdx * 104 := by
      unfold Program.legPtrAt; have hm1 : (sIdxU * PflOff.legStride).toNat = slotIdx * 104 := by rw [UInt64.toNat_mul, hsIdxN, hStrP, Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]; omega), u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]
    exact hPostOut x (by omega)
      (fun hd0 => not_inSpan_of_spansDisjoint hDisjDF (by unfold inSpan; rw [hSzP]; exact ⟨by omega, by omega⟩) (crossClearDexW_sub hdV hd0))
      (fun hm => not_inSpan_of_spansDisjoint hDisjMF (by unfold inSpan; rw [hSzP]; exact ⟨by omega, by omega⟩) (crossClearMktW_sub hmV hm))
      (fun hp => by rcases hp with h | h | h <;> (have a := h.1; have b := h.2; try rw [u64_add_toNat_noWrap (by omega)] at a b)
                    · rcases hsep with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                    · rcases hsep with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                    · unfold legOffNat at hsep; rw [hHdrP, hStrP] at hsep; rcases hsep with _ | ⟨_, _⟩ | ⟨_, _ | _⟩ <;> omega)
  have hM'Side : (acctMktRawBasisLong m').toNat = (acctMktRawBasisLong m).toNat - legSideRawBasis df c mktKey SIDE_LONG pKey slotIdx ∧
      (acctMktRawBasisShort m').toNat = (acctMktRawBasisShort m).toNat - legSideRawBasis df c mktKey SIDE_SHORT pKey slotIdx ∧
      (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat ∧ (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat := by
    have hRL' : acctMktRawBasisLong m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.rawBasisLong) := by unfold acctMktRawBasisLong; rw [hMU64' MktOff.rawBasisLong.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
    have hRS' : acctMktRawBasisShort m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.rawBasisShort) := by unfold acctMktRawBasisShort; rw [hMU64' MktOff.rawBasisShort.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
    have hOiL' : acctMktOiLong m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.oiLong) := by unfold acctMktOiLong; rw [hMU64' MktOff.oiLong.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
    have hOiS' : acctMktOiShort m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.oiShort) := by unfold acctMktOiShort; rw [hMU64' MktOff.oiShort.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
    rcases hSide with hL | hS
    · have hSL : (sPre.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) == SIDE_LONG) = true := by rw [hSidePre, hL]; rfl
      simp only [hSL, ↓reduceIte] at hRSub hOiLe hOtherOi hOtherR
      have hVS : legSideRawBasis df c mktKey SIDE_SHORT pKey slotIdx = 0 := by unfold legSideRawBasis; rw [hP]; simp [hL, show (SIDE_LONG == SIDE_SHORT) = false from rfl]
      exact ⟨by rw [hRL', hRSub, hRawPre, hRdM64 MktOff.rawBasisLong (by decide), legSideRawBasis_of_live hP hLiveP hDexP hAct hLegMkt hL, u64_sub_toNat_noWrap (by have h := hRawLeSide; simp only [hL, beq_self_eq_true, ↓reduceIte] at h; exact h)]; rfl,
             by rw [hRS', hOtherR, hRdM64 MktOff.rawBasisShort (by decide), hVS, Nat.sub_zero]; rfl,
             by rw [hOiL', hRL']; exact hOiLe,
             by rw [hOiS', hRS', hOtherOi, hOtherR, hRdM64 MktOff.oiShort (by decide), hRdM64 MktOff.rawBasisShort (by decide)]; exact hOiS⟩
    · have hSF : (sPre.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) == SIDE_LONG) = false := by rw [hSidePre, hS]; rfl
      simp only [hSF, Bool.false_eq_true, ↓reduceIte] at hRSub hOiLe hOtherOi hOtherR
      have hVL : legSideRawBasis df c mktKey SIDE_LONG pKey slotIdx = 0 := by unfold legSideRawBasis; rw [hP]; simp [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl]
      exact ⟨by rw [hRL', hOtherR, hRdM64 MktOff.rawBasisLong (by decide), hVL, Nat.sub_zero]; rfl,
             by rw [hRS', hRSub, hRawPre, hRdM64 MktOff.rawBasisShort (by decide), legSideRawBasis_of_live hP hLiveP hDexP hAct hLegMkt hS, u64_sub_toNat_noWrap (by have h := hRawLeSide; simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h; exact h)]; rfl,
             by rw [hOiL', hRL', hOtherOi, hOtherR, hRdM64 MktOff.oiLong (by decide), hRdM64 MktOff.rawBasisLong (by decide)]; exact hOiL,
             by rw [hOiS', hRS']; exact hOiLe⟩
  have hD'Cap : acctDexTotalCapital d' = sPost.readU64 (AccountView.dataPtr pDex + DexOff.totalCapital) := by unfold acctDexTotalCapital; rw [hDU64' DexOff.totalCapital.toNat (by rw [hLiveD.2.1]; decide), UInt64.ofNat_toNat]
  have hD'Ins : acctDexTotalInsurance d' = sPost.readU64 (AccountView.dataPtr pDex + DexOff.totalInsurance) := by unfold acctDexTotalInsurance; rw [hDU64' DexOff.totalInsurance.toNat (by rw [hLiveD.2.1]; decide), UInt64.ofNat_toNat]
  have hD'Res : acctDexTotalResidual d' = sPost.readU64 (AccountView.dataPtr pDex + DexOff.totalResidual) := by unfold acctDexTotalResidual; rw [hDU64' DexOff.totalResidual.toNat (by rw [hLiveD.2.1]; decide), UInt64.ofNat_toNat]
  have hD'Rew : acctDexTotalRewards d' = sPost.readU64 (AccountView.dataPtr pDex + DexOff.totalRewards) := by unfold acctDexTotalRewards; rw [hDU64' DexOff.totalRewards.toNat (by rw [hLiveD.2.1]; decide), UInt64.ofNat_toNat]
  have hD'Buf : acctDexTotalBuffer d' = sPost.readU64 (AccountView.dataPtr pDex + DexOff.totalBuffer) := by unfold acctDexTotalBuffer; rw [hDU64' DexOff.totalBuffer.toNat (by rw [hLiveD.2.1]; decide), UInt64.ofNat_toNat]
  have hM'RP : acctMktRealizedPool m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.realizedPool) := by unfold acctMktRealizedPool; rw [hMU64' MktOff.realizedPool.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
  have hM'Ins : acctMktInsurance m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.insurance) := by unfold acctMktInsurance; rw [hMU64' MktOff.insurance.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
  have hM'Buf : acctMktBuffer m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.buffer) := by unfold acctMktBuffer; rw [hMU64' MktOff.buffer.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
  have hM'Rew : acctMktRewardAccrued m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.rewardAccrued) := by unfold acctMktRewardAccrued; rw [hMU64' MktOff.rewardAccrued.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
  have hM'TP : acctMktTotalPosPnl m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.totalPosPnl) := by unfold acctMktTotalPosPnl; rw [hMU64' MktOff.totalPosPnl.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
  have hP'Cap : acctPflCapital p' = sPost.readU64 (AccountView.dataPtr pPfl + PflOff.capital) := by unfold acctPflCapital; rw [hPU64' PflOff.capital.toNat (by rw [hLiveP.2.1]; decide), UInt64.ofNat_toNat]
  have hP'Lk : acctPflTotalLockedMm p' = sPost.readU64 (AccountView.dataPtr pPfl + PflOff.totalLockedMm) := by unfold acctPflTotalLockedMm; rw [hPU64' PflOff.totalLockedMm.toNat (by rw [hLiveP.2.1]; decide), UInt64.ofNat_toNat]
  have hP'A : acctLegActive p' slotIdx = sPost.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.active) := by unfold acctLegActive; rw [hPByte' _ (by rw [hLiveP.2.1]; unfold legOffNat; rw [hHdrP, hStrP]; change _ + 0 < _; omega), ← hLegOff slotIdx hSlot LegOff.active (by decide)]; rfl
  have hP'Pnl : acctLegPosPnl p' slotIdx = sPost.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.posPnl) := by unfold acctLegPosPnl; rw [hPU64' _ (by rw [hLiveP.2.1]; unfold legOffNat; rw [hHdrP, hStrP]; change _ + 64 + 8 ≤ _; omega), ← hLegOff slotIdx hSlot LegOff.posPnl (by decide)]
  refine ⟨⟨pKey, trailMktKeys, sPost, hB, hDispOk, rfl⟩, by rw [hC'Eq]; rfl,
    fun k h1 h2 h3 => by rw [hC'Eq]; exact commitTx_not_writable_eq c metas [] sPost (by simp [metas, clearDeadLegTrailMetas, clearDeadLegMetas, metaIsWritable, beq_false_of_ne h1.symm, beq_false_of_ne h2.symm, beq_false_of_ne h3.symm]),
    d', m', p', hD', hM', hP',
    ⟨hDOwn'.trans hLiveD.1, hDSz'.trans hLiveD.2.1, by unfold acctMagic; rw [hDU32' 0 (by rw [hLiveD.2.1]; decide)]; exact (readU32_eq_of_memEqRange (by rw [u64_add_0]; omega) hDKeep0).trans ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0) hD 0 (by rw [hLiveD.2.1]; decide)).trans hLiveD.2.2)⟩,
    ⟨hMOwn'.trans hLiveM.1, hMSz'.trans hLiveM.2.1, by unfold acctMagic; rw [hMU32' 0 (by rw [hLiveM.2.1]; decide)]; exact (readU32_eq_of_memEqRange (by change ((AccountView.dataPtr pMkt) + UInt64.ofNat 0).toNat + 4 ≤ 2 ^ 64; rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]; omega) fun x hx => hMKeep 0 4 (by decide) (by decide) x hx).trans ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM 0 (by rw [hLiveM.2.1]; decide)).trans hLiveM.2.2)⟩,
    by unfold acctMktDex; rw [hMPk' MktOff.dex.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]; have h16 : MktOff.dex.toNat = 16 := rfl; exact (readPubkey_eq_of_memEqRange (by change (AccountView.dataPtr pMkt + MktOff.dex).toNat + 32 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx => hMKeep MktOff.dex.toNat 32 (by decide) (by decide) x (by rw [UInt64.ofNat_toNat]; exact hx)).trans ((serializeTx_slot_readPubkey_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM MktOff.dex (by rw [hLiveM.2.1]; decide)).trans hDexM),
    by unfold acctMktStatus; rw [hMByte' MktOff.status.toNat (by rw [hLiveM.2.1]; decide)]
       have hM0' : sPost.readU64 (AccountView.dataPtr pMkt) = sPre.readU64 (AccountView.dataPtr pMkt) := by
         simpa only [u64_add_0] using hPostM0
       have hM4Eq : sPost.mem (AccountView.dataPtr pMkt + MktOff.status) = sPre.mem (AccountView.dataPtr pMkt + MktOff.status) := by
         change sPost.mem (AccountView.dataPtr pMkt + 4) = sPre.mem (AccountView.dataPtr pMkt + 4)
         exact mem_add4_of_readU64_eq hM0'
       exact hM4Eq.trans ((hRdM8 MktOff.status (by decide)).trans hWD),
    ⟨hPOwn'.trans hLiveP.1, hPSz'.trans hLiveP.2.1, by unfold acctMagic; rw [hPU32' 0 (by rw [hLiveP.2.1]; decide)]; exact (readU32_eq_of_memEqRange (by change ((AccountView.dataPtr pPfl) + UInt64.ofNat 0).toNat + 4 ≤ 2 ^ 64; rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]; omega) fun x hx => hPKeep 0 4 (by decide) (Or.inl (by decide)) x hx).trans ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP 0 (by rw [hLiveP.2.1]; decide)).trans hLiveP.2.2)⟩,
    by unfold acctPflDex; rw [hPPk' PflOff.dex.toNat (by rw [hLiveP.2.1]; decide), UInt64.ofNat_toNat]; have h24 : PflOff.dex.toNat = 24 := rfl; exact (readPubkey_eq_of_memEqRange (by change (AccountView.dataPtr pPfl + PflOff.dex).toNat + 32 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx => hPKeep PflOff.dex.toNat 32 (by decide) (Or.inr (Or.inl (by decide))) x (by rw [UInt64.ofNat_toNat]; exact hx)).trans ((serializeTx_slot_readPubkey_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP PflOff.dex (by rw [hLiveP.2.1]; decide)).trans hDexP),
    fun j hj hne b hb => by have hFit : legOffNat j + b < 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
                            have hPreB := serializeTx_slot_readU8 c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) (legOffNat j + b) (by change _ < (c.acctOrEmpty pKey).data.size; rw [hOrP, hLiveP.2.1]; exact hFit)
                            change sPre.mem (AccountView.dataPtr pPfl + UInt64.ofNat (legOffNat j + b)) = byteArrayRead (c.acctOrEmpty pKey).data _ at hPreB; rw [hOrP] at hPreB
                            rw [hPByte' (legOffNat j + b) (by rw [hLiveP.2.1]; exact hFit), hPKeep (legOffNat j + b) 1 (by omega) (Or.inr (Or.inr ⟨by unfold legOffNat; rw [hHdrP, hStrP]; omega, by unfold legOffNat; rw [hHdrP, hStrP]; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt; exact Or.inl (by omega); exact Or.inr (by omega)⟩)) _ ⟨Nat.le_refl _, by rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by decide)]; omega⟩, hPreB],
    by have hS : acctLegSide p' slotIdx = sPost.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) := by unfold acctLegSide; rw [hPByte' _ (by rw [hLiveP.2.1]; unfold legOffNat; rw [hHdrP, hStrP]; change _ + 1 < _; omega), ← hLegOff slotIdx hSlot LegOff.side (by decide)]; rfl
       have hR : acctLegRawBasis p' slotIdx = sPost.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.rawBasis) := by unfold acctLegRawBasis; rw [hPU64' _ (by rw [hLiveP.2.1]; unfold legOffNat; rw [hHdrP, hStrP]; change _ + 48 + 8 ≤ _; omega), ← hLegOff slotIdx hSlot LegOff.rawBasis (by decide)]
       rcases hLegClosedS with h0 | ⟨hF, hR0⟩; exact Or.inl (hP'A.trans h0); exact Or.inr ⟨hS.trans hF, hR.trans hR0⟩,
    fun hActP' => by
      have hMO : LegOff.market.toNat = 16 := rfl
      have hPk' : acctLegMarket p' slotIdx = readPubkey sPost (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.market) := by
        unfold acctLegMarket; rw [hPPk' _ (by rw [hLiveP.2.1]; unfold legOffNat; rw [hHdrP, hStrP]; omega), ← hLegOff slotIdx hSlot LegOff.market (by decide)]
      rw [hPk', hPostMkt (by rw [← hP'A]; exact hActP'), hRdLPk slotIdx hSlot, hLegMkt],
    by unfold acctMktActiveLegs; rw [hMU64' MktOff.activeLegs.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat, hActEq, hRdM64 MktOff.activeLegs (by decide)],
    hM'Side.1, hM'Side.2.1, hM'Side.2.2.1, hM'Side.2.2.2,
    by unfold acctMktAdlLong; rw [hMU64' MktOff.adlLong.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]; exact hPostAdlL,
    by unfold acctMktAdlShort; rw [hMU64' MktOff.adlShort.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]; exact hPostAdlS,
    by rw [hD'Cap, hD'Ins, hD'Res, hD'Rew, hD'Buf, hPost5, hRdD64 DexOff.totalCapital (by decide), hRdD64 DexOff.totalInsurance (by decide), hRdD64 DexOff.totalResidual (by decide), hRdD64 DexOff.totalRewards (by decide), hRdD64 DexOff.totalBuffer (by decide)]; rfl,
    by rw [hM'RP, hD'Res]; exact hPostMR,
    by rw [hM'Ins, hD'Ins]; exact hPostMI,
    by rw [hM'Buf, hD'Buf]; exact hPostMB,
    by rw [hM'Rew, hD'Rew]; exact hPostRew,
    by unfold acctMktTotalPosPnl acctLegPosPnl at *; rw [hM'TP, hP'A, hP'Pnl, ← hRdM64 MktOff.totalPosPnl (by decide), ← hRdL64 slotIdx hSlot LegOff.posPnl (by decide)]; exact hPostTP,
    by unfold acctDexTotalCapital acctPflCapital acctPflTotalLockedMm at *; rw [hD'Cap, hP'Cap, hP'Lk, ← hRdD64 DexOff.totalCapital (by decide), ← hRdP64 PflOff.capital (by decide), ← hRdP64 PflOff.totalLockedMm (by decide)]; exact hPostCapDeb,
    by rw [hD'Cap]; rw [hRdD64 DexOff.totalCapital (by decide)] at hPostDCLe; exact hPostDCLe,
    by rw [hP'Cap, hP'Lk]; rw [hRdP64 PflOff.capital (by decide), hRdP64 PflOff.totalLockedMm (by decide)] at hPostFCapLe; exact hPostFCapLe,
    fun o ho hsep => by rw [hMU64' o.toNat (by rw [hLiveM.2.1]; exact ho), UInt64.ofNat_toNat]; exact (readU64_eq_of_memEqRange (by change (AccountView.dataPtr pMkt + o).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx => hMKeep o.toNat 8 ho hsep x (by rw [UInt64.ofNat_toNat]; exact hx)).trans (hRdM64 o ho)⟩

theorem crossMargin_clearDeadLeg_chain_step
    {df : DeploymentFacts} {mktKey pKey : Pubkey} {pflKeys : List Pubkey} {c : Chain} {slotIdx : Nat}
    (hInv : CrossMarginWindDownReadyInv df mktKey pflKeys c) (hSlot : slotIdx < MAX_LEGS.toNat)
    (hOpen : legOpenBool df c mktKey pKey slotIdx = true) :
    ∃ c', CrossMarginClearStep df mktKey c c' ∧ CrossMarginWindDownReadyInv df mktKey pflKeys c' ∧
      ChainMktSideRawSumInv df c' mktKey pflKeys ∧
      (chainMktActiveLegs c' mktKey).toNat = (chainMktActiveLegs c mktKey).toNat - 1 ∧
      (chainMktActiveLegs c' mktKey).toNat < (chainMktActiveLegs c mktKey).toNat ∧
      (∀ k, k ≠ df.dexKey → k ≠ mktKey → k ≠ pKey → c'.accts k = c.accts k) := by
  obtain ⟨hDataB, hSideInv, hCoh, d, m, hD, hLiveD, hM, hWD, hAdlL, hAdlS, h5Ov, hRGe, hIGe, hBGe, hRewGe, hSumPnl, hSumCap, hAllLegs⟩ := hInv
  obtain ⟨hNd, hCover, m0, hM0, hLiveM, hDexM, hSumL, hSumS, hCnt, hOiL, hOiS⟩ := hSideInv; rw [hM] at hM0; cases hM0
  obtain ⟨p, hP, hLiveP, hDexP, hAct, hLegMkt, hSide, hRawPos⟩ := legOpenBool_eq_true_iff.mp hOpen
  have hMem := hCover pKey p hP hLiveP hDexP
  have ⟨hLegRdy, hUniqP, trailMktKeys, hTrLen, hKeysNd, hTrSizes, hOtherLegs⟩ := hAllLegs pKey p slotIdx hP hLiveP hDexP hSlot hOpen
  have hRawLeSide := sideRawSumInv_implies_leg_rawB_le_rSide ⟨hNd, hCover, m, hM, hLiveM, hDexM, hSumL, hSumS, hCnt, hOiL, hOiS⟩ hM hP hLiveP hDexP hSlot hAct hLegMkt hSide
  have hActGe1 : 1 ≤ (acctMktActiveLegs m).toNat := by have := countChainLegs_clear_one_nodup (legOpenBool df c mktKey) MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot hOpen; omega
  have hPnlLeSum : (acctLegPosPnl p slotIdx).toNat ≤ sumChainLegs (legMktPosPnl df c mktKey) MAX_LEGS.toNat pflKeys := by
    rw [← legMktPosPnl_of_live hP hLiveP hDexP hAct hLegMkt]; exact sumChainLegs_mem_le _ MAX_LEGS.toNat pflKeys hMem hSlot
  have hFCapLeSum : (acctPflCapital p).toNat + (acctPflTotalLockedMm p).toNat ≤ sumListMap (pflTotalCapNat df c) pflKeys := by
    rw [← pflTotalCapNat_of_live hP hLiveP hDexP]; exact sumListMap_mem_le _ pflKeys hMem
  let c' := executeChainTxn c df.percProgId Program.dispatch (clearDeadLegTrailMetas df.dexKey mktKey pKey trailMktKeys) [] clearDeadLegIx
  obtain ⟨hStep, hSlotEq, hUnt, d', m', p', hD', hM', hP', hLiveD', hLiveM', hDexM', hWD', hLiveP', hDexP', hOtherLegsP',
          hSlotClosedP', hSlotMktP', hM'Act, hM'RL, hM'RS, hM'OiL, hM'OiS, hPostAdlL, hPostAdlS,
          h5Eq, hR', hI', hB', hRew', hTP', hCapDeb', _, _, hMU64Keep⟩ :=
    crossMargin_clearDeadLeg_chain_exec hDataB hD hLiveD hM hLiveM hDexM hWD hP hLiveP hDexP hAdlL hAdlS
      (Nat.le_trans hPnlLeSum hSumPnl) hBGe hIGe hRGe hRewGe h5Ov (Nat.le_trans hFCapLeSum hSumCap)
      hSlot hAct hLegMkt hSide hRawPos hActGe1 hRawLeSide hOiL hOiS hLegRdy hTrLen hKeysNd hTrSizes hOtherLegs
  have hLegEqOther : ∀ k, ∀ i < MAX_LEGS.toNat, ¬ (k = pKey ∧ i = slotIdx) →
      (∀ sd, legSideRawBasis df c' mktKey sd k i = legSideRawBasis df c mktKey sd k i) ∧
      legOpenBool df c' mktKey k i = legOpenBool df c mktKey k i ∧
      legMktPosPnl df c' mktKey k i = legMktPosPnl df c mktKey k i := fun k i hi hne => by
    by_cases hk : k = pKey
    · subst hk; have hF := legBytesEq_preserves_fields (hOtherLegsP' i hi (fun h => hne ⟨rfl, h⟩))
      have hB1 := isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP', hDexP'⟩; have hB0 := isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP, hDexP⟩
      exact ⟨fun sd => by unfold legSideRawBasis; rw [hP', hP]; dsimp only; rw [hB1, hB0, hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.2.1],
             by unfold legOpenBool; rw [hP', hP]; dsimp only; rw [hB1, hB0, hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.2.1],
             by unfold legMktPosPnl; rw [hP', hP]; dsimp only; rw [hB1, hB0, hF.1, hF.2.2.2.1, hF.2.2.2.2.2.2.1]⟩
    · by_cases hd : k = df.dexKey
      · subst hd
        have hB1 : isLiveDexPflBool df d' = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLiveD' (isLiveDexPflBool_eq_true_iff.mp h).1
        have hB0 : isLiveDexPflBool df d = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLiveD (isLiveDexPflBool_eq_true_iff.mp h).1
        exact ⟨fun sd => by unfold legSideRawBasis; rw [hD', hD]; simp [hB1, hB0],
               by unfold legOpenBool; rw [hD', hD]; simp [hB1, hB0],
               by unfold legMktPosPnl; rw [hD', hD]; simp [hB1, hB0]⟩
      · by_cases hm : k = mktKey
        · subst hm; have hB1 : isLiveDexPflBool df m' = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLiveM' (isLiveDexPflBool_eq_true_iff.mp h).1
          have hB0 : isLiveDexPflBool df m = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLiveM (isLiveDexPflBool_eq_true_iff.mp h).1
          exact ⟨fun sd => by unfold legSideRawBasis; rw [hM', hM]; simp [hB1, hB0],
                 by unfold legOpenBool; rw [hM', hM]; simp [hB1, hB0],
                 by unfold legMktPosPnl; rw [hM', hM]; simp [hB1, hB0]⟩
        · have hEq := hUnt k hd hm hk
          exact ⟨fun sd => by unfold legSideRawBasis; rw [hEq],
                 by unfold legOpenBool; rw [hEq],
                 by unfold legMktPosPnl; rw [hEq]⟩
  have hCl := leg_closed_zeroes_sum_and_open (df := df) (mktKey := mktKey) hP' hSlotClosedP'
  have hSideInv' : ChainMktSideRawSumInv df c' mktKey pflKeys := by
    have hCover' : ∀ k a, c'.accts k = some a → isLivePflAcct df.percProgId a → acctPflDex a = df.dexKey → k ∈ pflKeys := fun k a hk hL hDk => by
      by_cases h1 : k = df.dexKey; · subst h1; rw [hD'] at hk; cases hk; exact absurd hL (isLiveDexAcct_not_pfl hLiveD')
      by_cases h2 : k = mktKey; · subst h2; rw [hM'] at hk; cases hk; exact absurd hL (isLiveMktAcct_not_pfl hLiveM')
      by_cases h3 : k = pKey; · subst h3; exact hMem
      rw [hUnt k h1 h2 h3] at hk; exact hCover k a hk hL hDk
    have hSL' := (sumChainLegs_congr (legSideRawBasis df c' mktKey SIDE_LONG) (fun k i => if k = pKey ∧ i = slotIdx then 0 else legSideRawBasis df c mktKey SIDE_LONG k i) MAX_LEGS.toNat pflKeys
      fun k _ i hi => by by_cases hki : k = pKey ∧ i = slotIdx
                         · rcases hki with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; exact hCl.1
                         · simp only [hki, ↓reduceIte]; exact (hLegEqOther k i hi hki).1 SIDE_LONG).trans (sumChainLegs_zero_one_nodup _ MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot)
    have hSS' := (sumChainLegs_congr (legSideRawBasis df c' mktKey SIDE_SHORT) (fun k i => if k = pKey ∧ i = slotIdx then 0 else legSideRawBasis df c mktKey SIDE_SHORT k i) MAX_LEGS.toNat pflKeys
      fun k _ i hi => by by_cases hki : k = pKey ∧ i = slotIdx
                         · rcases hki with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; exact hCl.2.1
                         · simp only [hki, ↓reduceIte]; exact (hLegEqOther k i hi hki).1 SIDE_SHORT).trans (sumChainLegs_zero_one_nodup _ MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot)
    have hCnt' : countChainLegs (legOpenBool df c' mktKey) MAX_LEGS.toNat pflKeys + 1 = countChainLegs (legOpenBool df c mktKey) MAX_LEGS.toNat pflKeys := by
      rw [countChainLegs_congr (legOpenBool df c' mktKey) (fun k i => if k = pKey ∧ i = slotIdx then false else legOpenBool df c mktKey k i) MAX_LEGS.toNat pflKeys
        fun k _ i hi => by by_cases hki : k = pKey ∧ i = slotIdx
                           · rcases hki with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; exact hCl.2.2
                           · simp only [hki, ↓reduceIte]; exact (hLegEqOther k i hi hki).2.1]
      exact countChainLegs_clear_one_nodup _ MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot hOpen
    exact ⟨hNd, hCover', m', hM', hLiveM', hDexM', by rw [hM'RL, hSumL, hSL'], by rw [hM'RS, hSumS, hSS'], by omega, hM'OiL, hM'OiS⟩
  have hCoh' : ChainMktLegCoherent df c' mktKey := fun qKey q i hQ hLQ hDQ hi hActQ hLMQ => by
    by_cases h1 : qKey = df.dexKey; · subst h1; rw [hD'] at hQ; cases hQ; exact absurd hLQ (isLiveDexAcct_not_pfl hLiveD')
    by_cases h2 : qKey = mktKey; · subst h2; rw [hM'] at hQ; cases hQ; exact absurd hLQ (isLiveMktAcct_not_pfl hLiveM')
    by_cases h3 : qKey = pKey
    · subst h3; rw [hP'] at hQ; cases hQ
      by_cases his : i = slotIdx
      · subst his; rcases hSlotClosedP' with h0 | ⟨hF, hR0⟩
        · exact absurd h0 hActQ
        · exact Or.inl ⟨hF, hR0⟩
      · have hF := legBytesEq_preserves_fields (hOtherLegsP' i hi his)
        rw [hF.2.1, hF.2.2.2.2.1]
        exact hCoh qKey p i hP hLiveP hDexP hi (by rwa [← hF.1]) (by rwa [← hF.2.2.2.1])
    · rw [hUnt qKey h1 h2 h3] at hQ; exact hCoh qKey q i hQ hLQ hDQ hi hActQ hLMQ
  have hNewPnlSlot : legMktPosPnl df c' mktKey pKey slotIdx = if acctLegActive p' slotIdx = 0 then 0 else (acctLegPosPnl p' slotIdx).toNat := by
    by_cases hAZ : acctLegActive p' slotIdx = 0
    · simp only [hAZ, ↓reduceIte]; unfold legMktPosPnl; rw [hP']; simp [hAZ]
    · simp only [hAZ, ↓reduceIte]; exact legMktPosPnl_of_live hP' hLiveP' hDexP' hAZ (hSlotMktP' hAZ)
  have hSumPnl' : sumChainLegs (legMktPosPnl df c' mktKey) MAX_LEGS.toNat pflKeys ≤ (acctMktTotalPosPnl m').toNat := by
    let newP := if acctLegActive p' slotIdx = 0 then 0 else (acctLegPosPnl p' slotIdx).toNat
    have hUpd := sumChainLegs_update_one_nodup (legMktPosPnl df c mktKey) MAX_LEGS.toNat pflKeys pKey slotIdx newP hNd hMem hSlot
    have hEq := sumChainLegs_congr (legMktPosPnl df c' mktKey)
      (fun k i => if k = pKey ∧ i = slotIdx then newP else legMktPosPnl df c mktKey k i) MAX_LEGS.toNat pflKeys
      fun k _ i hi => by by_cases hki : k = pKey ∧ i = slotIdx
                         · rcases hki with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; exact hNewPnlSlot
                         · simp only [hki, ↓reduceIte]; exact (hLegEqOther k i hi hki).2.2
    rw [hEq]; rw [legMktPosPnl_of_live hP hLiveP hDexP hAct hLegMkt] at hUpd; omega
  have hSumCap' : sumListMap (pflTotalCapNat df c') pflKeys ≤ (acctDexTotalCapital d').toNat := by
    let newC := (acctPflCapital p').toNat + (acctPflTotalLockedMm p').toNat
    have hUpd := sumListMap_update_nodup (pflTotalCapNat df c) pflKeys pKey newC hNd hMem
    have hEq := sumListMap_congr (pflTotalCapNat df c') (fun k => if k = pKey then newC else pflTotalCapNat df c k) pflKeys
      fun k _ => by
        by_cases hk : k = pKey
        · subst hk; simp only [↓reduceIte]; exact pflTotalCapNat_of_live hP' hLiveP' hDexP'
        · simp only [hk, ↓reduceIte]
          by_cases h1 : k = df.dexKey
          · subst h1; unfold pflTotalCapNat; rw [hD', hD]
            simp [Bool.eq_false_iff.mpr (fun h => isLiveDexAcct_not_pfl hLiveD' (isLiveDexPflBool_eq_true_iff.mp h).1),
                  Bool.eq_false_iff.mpr (fun h => isLiveDexAcct_not_pfl hLiveD (isLiveDexPflBool_eq_true_iff.mp h).1)]
          · by_cases h2 : k = mktKey
            · subst h2; unfold pflTotalCapNat; rw [hM', hM]
              simp [Bool.eq_false_iff.mpr (fun h => isLiveMktAcct_not_pfl hLiveM' (isLiveDexPflBool_eq_true_iff.mp h).1),
                    Bool.eq_false_iff.mpr (fun h => isLiveMktAcct_not_pfl hLiveM (isLiveDexPflBool_eq_true_iff.mp h).1)]
            · unfold pflTotalCapNat; rw [hUnt k h1 h2 hk]
    rw [hEq]; rw [pflTotalCapNat_of_live hP hLiveP hDexP] at hUpd; omega
  have hInv' : CrossMarginWindDownReadyInv df mktKey pflKeys c' := by
    refine ⟨fun k a hk => by by_cases h1 : k = df.dexKey; subst h1; rw [hD'] at hk; cases hk; rw [hLiveD'.2.1, ← hLiveD.2.1]; exact hDataB _ d hD; by_cases h2 : k = mktKey; subst h2; rw [hM'] at hk; cases hk; rw [hLiveM'.2.1, ← hLiveM.2.1]; exact hDataB _ m hM; by_cases h3 : k = pKey; subst h3; rw [hP'] at hk; cases hk; rw [hLiveP'.2.1, ← hLiveP.2.1]; exact hDataB _ p hP; rw [hUnt k h1 h2 h3] at hk; exact hDataB k a hk,
      hSideInv', hCoh', d', m', hD', hLiveD', hM', hWD', hPostAdlL, hPostAdlS,
      by rw [h5Eq]; exact h5Ov, hR', hI', hB', hRew', hSumPnl', hSumCap', fun qKey q sQ hQ hLQ hDQ hsQ hOpenQ => ?_⟩
    have hQNeD : qKey ≠ df.dexKey := fun h => by subst h; rw [hD'] at hQ; cases hQ; exact isLiveDexAcct_not_pfl hLiveD' hLQ
    have hQNeM : qKey ≠ mktKey := fun h => by subst h; rw [hM'] at hQ; cases hQ; exact isLiveMktAcct_not_pfl hLiveM' hLQ
    have hQNeP : qKey ≠ pKey := fun h => by
      subst h; by_cases hsEq : sQ = slotIdx
      · subst hsEq; rw [hCl.2.2] at hOpenQ; cases hOpenQ
      · rw [(hLegEqOther qKey sQ hsQ (fun ⟨_, b⟩ => hsEq b)).2.1, hUniqP sQ hsQ hsEq] at hOpenQ; cases hOpenQ
    have hQc : c.accts qKey = some q := (hUnt qKey hQNeD hQNeM hQNeP).symm.trans hQ
    have ⟨hRdyQ, hUniqQ, qTrail, hQTrLen, hQKeysNd, hQTrSz, hQOther⟩ :=
      hAllLegs qKey q sQ hQc hLQ hDQ hsQ (by rwa [(hLegEqOther qKey sQ hsQ (fun ⟨a, _⟩ => hQNeP a)).2.1] at hOpenQ)
    refine ⟨?_, fun j hj hne => by rw [(hLegEqOther qKey j hj (fun ⟨a, _⟩ => hQNeP a)).2.1]; exact hUniqQ j hj hne,
      qTrail, hQTrLen, hQKeysNd, ?_, ?_⟩
    · unfold ChainLegWindDownReady acctMktMarketId acctMktMarkPrice acctMktMmBps acctMktImBps acctMktMinMm at hRdyQ ⊢
      rw [hMU64Keep MktOff.marketId (by decide) (by decide), hMU64Keep MktOff.markPrice (by decide) (by decide),
          hMU64Keep MktOff.mmBps (by decide) (by decide), hMU64Keep MktOff.imBps (by decide) (by decide),
          hMU64Keep MktOff.minMm (by decide) (by decide)]; exact hRdyQ
    · intro mk hmk
      have hNd1 := (List.nodup_cons.mp hQKeysNd).2
      have hNeD : mk ≠ df.dexKey := fun e => (List.nodup_cons.mp hQKeysNd).1 (by simp [← e, hmk])
      have hNeM : mk ≠ mktKey := fun e => (List.nodup_cons.mp hNd1).1 (by simp [← e, hmk])
      by_cases hNeP : mk = pKey
      · subst hNeP
        have hSz1 : (c'.acctOrEmpty mk).data.size = 976 := by unfold Chain.acctOrEmpty; rw [hP']; exact hLiveP'.2.1
        have hSz0 : (c.acctOrEmpty mk).data.size = 976 := by unfold Chain.acctOrEmpty; rw [hP]; exact hLiveP.2.1
        rw [hSz1]; have := hQTrSz mk hmk; rw [hSz0] at this; exact this
      · unfold Chain.acctOrEmpty; rw [hUnt mk hNeD hNeM hNeP]
        exact hQTrSz mk hmk
    · intro j hj hne hActJ hSideJ
      obtain ⟨hMkIn, mB, hMB, hRS, hFrOr⟩ := hQOther j hj hne hActJ hSideJ
      have hNd1 := (List.nodup_cons.mp hQKeysNd).2
      have hNeD : acctLegMarket q j ≠ df.dexKey := fun e => (List.nodup_cons.mp hQKeysNd).1 (by simp [← e, hMkIn])
      have hNeM : acctLegMarket q j ≠ mktKey := fun e => (List.nodup_cons.mp hNd1).1 (by simp [← e, hMkIn])
      have hMagB : byteArrayReadU32 mB.data MktOff.magic.toNat = MAGIC_MARKET := by
        rcases hFrOr with ⟨_, hCLF⟩ | ⟨_, _, _, hMag, _⟩
        · exact hCLF.mktMagic
        · exact hMag
      have hNeP : acctLegMarket q j ≠ pKey := fun e => by
        rw [e, hP] at hMB; cases hMB
        have h1 : MAGIC_MARKET ≠ MAGIC_PORTFOLIO := by decide
        exact h1 (hMagB.symm.trans hLiveP.2.2)
      refine ⟨hMkIn, mB, by rw [hUnt _ hNeD hNeM hNeP]; exact hMB, hRS.trans hSlotEq.symm, ?_⟩
      rcases hFrOr with ⟨hBk0, hCLF⟩ | hBk
      · exact Or.inl ⟨hBk0,
          { mktOwner := hCLF.mktOwner, mktDataLen := hCLF.mktDataLen, mktMagic := hCLF.mktMagic,
            notBankrupt := hCLF.notBankrupt, entryKEq := hCLF.entryKEq,
            postOracOk := by rw [hSlotEq]; exact hCLF.postOracOk,
            effRawNoOv := hCLF.effRawNoOv, marginNoOv1 := hCLF.marginNoOv1,
            marginNoOv2 := hCLF.marginNoOv2, cachedMmMatch := hCLF.cachedMmMatch }⟩
      · exact Or.inr hBk
  exact ⟨c', hStep, hInv', hSideInv', by unfold chainMktActiveLegs Chain.acctOrEmpty; rw [hM', hM]; exact hM'Act,
    by unfold chainMktActiveLegs Chain.acctOrEmpty; rw [hM', hM]; dsimp only; rw [hM'Act]; exact Nat.sub_lt hActGe1 (by decide), hUnt⟩

/-- **Headline Theorem 2 (`crossMargin_winddown_joined_progress_and_termination`)**:
    On ANY cross-margin wind-down market (`CrossMarginWindDownReadyInv` — dropping `ProofC`'s
    `entryK = kSide ∨ noOtherActiveLegs` restriction!), compiled permissionless `Op 13(trailing)`
    clears EVERY open leg (settled, unsettled, OR bankrupt — alongside up to 7 active cross-margin legs
    on other markets `B_1, ..., B_m`) in at most `(chainMktActiveLegs c0 mktKey).toNat` `Op 13(trailing)`
    steps (and hence also within `8 * activeLegs₀` total steps), reaching `activeLegs = 0, oi = 0, rawBasis = 0`
    and permissionlessly terminating in `Op 16 ResolveMarket` (`STATUS_RESOLVED`) with `WindDownAgaveTrace`. -/
theorem crossMargin_winddown_joined_progress_and_termination {df : DeploymentFacts} {vb : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vb} {aS aP : Pubkey → Prop}
    {mktKey : Pubkey} {pflKeys : List Pubkey} {c0 : Chain}
    (hInv0 : CrossMarginWindDownReadyInv df mktKey pflKeys c0) :
    ∃ cN cRes,
      ReachWithin (CrossMarginClearStep df mktKey) (chainMktActiveLegs c0 mktKey).toNat c0 cN ∧
      ReachWithin (CrossMarginClearStep df mktKey) (8 * (chainMktActiveLegs c0 mktKey).toNat) c0 cN ∧
      WindDownAgaveTrace df tcb aS aP c0 cN ∧ WindDownAgaveTrace df tcb aS aP c0 cRes ∧
      ChainMktSideRawSumInv df cN mktKey pflKeys ∧
      chainMktActiveLegs cN mktKey = 0 ∧ chainMktRawBasisLong cN mktKey = 0 ∧
      chainMktRawBasisShort cN mktKey = 0 ∧ chainMktOiLong cN mktKey = 0 ∧ chainMktOiShort cN mktKey = 0 ∧
      cRes = executeChainTxn cN df.percProgId Program.dispatch (resolveMarketMetas df.dexKey mktKey) [] resolveMarketIx ∧
      chainMktStatus cRes mktKey = STATUS_RESOLVED ∧
      chainMktResolvedNum cRes mktKey =
        (if chainMktRealizedPool cN mktKey < chainMktTotalPosPnl cN mktKey
         then chainMktRealizedPool cN mktKey else chainMktTotalPosPnl cN mktKey) ∧
      chainMktResolvedDen cRes mktKey = chainMktTotalPosPnl cN mktKey := by
  have hProg : ∀ c, CrossMarginWindDownReadyInv df mktKey pflKeys c → ¬ ((chainMktActiveLegs c mktKey).toNat = 0) →
      ∃ c', CrossMarginClearStep df mktKey c c' ∧ CrossMarginWindDownReadyInv df mktKey pflKeys c' ∧
        (chainMktActiveLegs c' mktKey).toNat < (chainMktActiveLegs c mktKey).toNat := by
    intro c hW hNz
    have hW0 := hW
    obtain ⟨_, hSideInv, _, d, m, _, _, hM, _⟩ := hW0
    obtain ⟨pKey, _, p, hP, hLP, hDP, slotIdx, hSlot, hAct, hLM, hSide, hRawPos, _⟩ :=
      sideRawSumInv_activeLegs_pos_exists_open_leg hSideInv hM (by unfold chainMktActiveLegs Chain.acctOrEmpty at hNz; rw [hM] at hNz; exact Nat.pos_of_ne_zero hNz)
    obtain ⟨c', hStep, hW', _, _, hLt, _⟩ :=
      crossMargin_clearDeadLeg_chain_step hW hSlot (legOpenBool_eq_true_iff.mpr ⟨p, hP, hLP, hDP, hAct, hLM, hSide, hRawPos⟩)
    exact ⟨c', hStep, hW', hLt⟩
  obtain ⟨cN, hReach, hWN, hAct0⟩ :=
    liveness_bounded_steps (CrossMarginClearStep df mktKey) (CrossMarginWindDownReadyInv df mktKey pflKeys)
      (fun c => (chainMktActiveLegs c mktKey).toNat = 0) (fun c => (chainMktActiveLegs c mktKey).toNat) hProg c0 hInv0
  have hWN' := hWN
  obtain ⟨_, hSideN, _, dN, mN, hDN, _, hMN, _⟩ := hWN'
  have hWDN := crossMarginWindDownReadyInv_act0_to_windDownReadyInv hWN hAct0
  have hBktN := windDownReadyInv_implies_resolveMarketBucketBounds hWDN hDN hMN
  have hAll0 := sideRawSumInv_activeLegs_zero_implies_all_zero hSideN hMN (by unfold chainMktActiveLegs Chain.acctOrEmpty at hAct0; rw [hMN] at hAct0; exact hAct0)
  obtain ⟨_, _, hResStep, hStRes, hRNRes, hRDRes, _⟩ := proofC_winddown_op16_resolve_chain_step (tcb := tcb) (aS := aS) (aP := aP) hWDN hAct0 hDN hMN hBktN
  have hToAg : ∀ {k a b}, ReachWithin (CrossMarginClearStep df mktKey) k a b → WindDownAgaveTrace df tcb aS aP a b := fun hR => by
    induction hR with
    | refl c _ => exact ProgramAgaveTrace.refl c
    | step hs _ ih => exact ProgramAgaveTrace.trans (ProgramAgaveTrace.single (crossMarginClearStep_to_agaveStep hs)) ih
  have hTrN := hToAg hReach
  have hRP_eq : chainMktRealizedPool cN mktKey = acctMktRealizedPool mN := by unfold chainMktRealizedPool Chain.acctOrEmpty; rw [hMN]
  have hTP_eq : chainMktTotalPosPnl cN mktKey = acctMktTotalPosPnl mN := by unfold chainMktTotalPosPnl Chain.acctOrEmpty; rw [hMN]
  exact ⟨cN, _, hReach, hReach.mono (Nat.le_mul_of_pos_left _ (by decide)),
    hTrN, ProgramAgaveTrace.trans hTrN (ProgramAgaveTrace.single hResStep), hSideN,
    by unfold chainMktActiveLegs Chain.acctOrEmpty; rw [hMN]; exact hAll0.1,
    by unfold chainMktRawBasisLong Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.1,
    by unfold chainMktRawBasisShort Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.1,
    by unfold chainMktOiLong Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.2.1,
    by unfold chainMktOiShort Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.2.2,
    rfl, hStRes, by rw [hRNRes, hRP_eq, hTP_eq], by rw [hRDRes, hTP_eq]⟩

end Percolator.Verify.CrossMarginWindDown
