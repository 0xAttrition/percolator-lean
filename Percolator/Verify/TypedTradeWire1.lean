import LeanSVM
import LeanSVM.Verify.TxCommitAuto
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.WireAuto
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.StructUpdateAuto
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedKernelInvPfl
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Verify.TypedTradeWire3
/- Three-slot preservation proofs for claimResolved, clearDeadLeg, and refreshLeg. -/
namespace Percolator.Verify.TypedTradeWire1
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open LeanSVM.Verify.AgaveAuto
/-- `magic` / `dex`-key identity of the three typed records between two states. -/
def DMId (s s' : SvmState) (d m p : Ptr) : Prop := (Dex.read s' d).magic = (Dex.read s d).magic ∧
  (Market.read s' m).magic = (Market.read s m).magic ∧ (Market.read s' m).dex = (Market.read s m).dex ∧
  (PortfolioHeader.read s' p).magic = (PortfolioHeader.read s p).magic ∧
  (PortfolioHeader.read s' p).dex = (PortfolioHeader.read s p).dex
/-- Guarded (active-leg) locked-MM exactness of the `SvmState` portfolio at `p` (= the Inv's `PflMmExact` payload). -/
def GSum (s : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s p).totalLockedMm.toNat = TypedCommitAndSplBridge.svmActiveLegSum s p
/-! ### Generic byte-region closure predicate with stack budget -/
/-- A "closure": `Q` is implied by byte-equality on the region `R`, is transitive, and `R` lies above the stack. -/
structure Cl (R : Ptr → Prop) (Q : SvmState → SvmState → Prop) : Prop where
  ofMem : ∀ {s s' : SvmState}, (∀ x, R x → s'.mem x = s.mem x) → Q s s'
  trans : ∀ {s1 s2 s3 : SvmState}, Q s1 s2 → Q s2 s3 → Q s1 s3
  nstack : ∀ x, R x → STACK_MEM_HI.toNat ≤ x.toNat
/-- On success from `k` bytes of stack room: the stack pointer drops by at most `k` and `Q` holds. -/
@[irreducible] def IdK {α : Type} (Q : SvmState → SvmState → Prop) (k : Nat) (m : SolanaM α) : Prop :=
  ∀ s a s', (0 < k → StackRoom s k) → m s = .ok a s' → StackStep s s' k ∧ Q s s'
theorem IdK.mono {α : Type} {Q : SvmState → SvmState → Prop} {k k' : Nat} {m : SolanaM α} (h : IdK Q k m) (hle : k ≤
    k') : IdK Q k' m := by
  unfold IdK at *
  intro s a s' hr hok
  obtain ⟨⟨h1, h2⟩, hq⟩ := h s a s' (fun hk => (hr (by omega)).mono hle) hok
  exact ⟨⟨by omega, h2⟩, hq⟩
theorem IdK.bind' {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {α β : Type} {k1 k2 : Nat} {m :
    SolanaM α} {f : α → SolanaM β} (hm : IdK Q k1 m) (hf : ∀ a, IdK Q k2 (f a)) : IdK Q (k1 + k2) (m >>= f) := by
  unfold IdK at *
  intro s b s' hr hok
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨st1, q1⟩ := hm s a s1 (fun hk => (hr (by omega)).mono (by omega)) h1
  obtain ⟨st2, q2⟩ := hf a s1 b s' (fun hk => StackStep.room_after
    (need := k2) (k := k1) ((hr (by omega)).mono (by omega)) st1) h2
  obtain ⟨t1, t2⟩ := st1.trans st2
  exact ⟨⟨t1, t2⟩, c.trans q1 q2⟩
theorem IdK.ite' {α : Type} {Q : SvmState → SvmState → Prop} {k1 k2 : Nat} {p : Prop} [Decidable p] {m n : SolanaM α}
    (hm : IdK Q k1 m) (hn : IdK Q k2 n) : IdK Q (max k1 k2) (if p then m else n) := by
  split
  · exact hm.mono (by omega)
  · exact hn.mono (by omega)
theorem IdK.of_pure {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {α : Type} {m : SolanaM α} (hp :
    PureM m) : IdK Q 0 m := by
  unfold IdK
  intro s a s' _ hok
  obtain rfl := hp s a s' hok
  exact ⟨StackStep.refl _ _, c.ofMem fun _ _ => rfl⟩
/-- A step whose only effect is one `u64` write outside `R`. -/
private theorem IdK.write64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {α : Type}
    {m : SolanaM α} {a : UInt64} (hnw : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, inSpan a 8 x → ¬ R x)
    (h : ∀ s r s', m s = .ok r s' → ∃ v, s' = s.writeU64 a v) : IdK Q 0 m := by
  unfold IdK
  intro s r s' _ hok
  obtain ⟨v, rfl⟩ := h s r s' hok
  exact ⟨StackStep.refl _ _, c.ofMem fun x hx => mem_writeU64_outside_span _ _ _ _ hnw (hd x · hx)⟩
theorem IdK.store64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {b o v : UInt64} (hnw : (b +
    o).toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, inSpan (b + o) 8 x → ¬ R x) : IdK Q 0 (storeU64 b o v) :=
  IdK.write64 c hnw hd fun _ _ _ h => ⟨_, (storeU64_ok_iff _ _ _ _ _ _).mp h⟩
theorem IdK.store8 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {b o : UInt64} {v : UInt8} (hd : ∀
    x, inSpan (b + o) 1 x → ¬ R x) : IdK Q 0 (storeU8 b o v) := by
  unfold IdK
  intro s a s' _ hok
  obtain rfl := (storeU8_ok_iff _ _ _ _ _ _).mp hok
  exact ⟨StackStep.refl _ _, c.ofMem fun x hx => mem_writeU8_outside _ _ _ _ (hd x · hx)⟩
theorem IdK.add64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {b o d e : UInt64} (hnw : (b +
    o).toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, inSpan (b + o) 8 x → ¬ R x) : IdK Q 0 (addU64AtErr b o d e) :=
  IdK.write64 c hnw hd fun _ _ _ h => ⟨_, ((addU64AtErr_ok_iff _ _ _ _ _ _ _).mp h).2.2.2⟩
theorem IdK.sub64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {b o d e : UInt64} (hnw : (b +
    o).toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, inSpan (b + o) 8 x → ¬ R x) : IdK Q 0 (subU64At b o d e) :=
  IdK.write64 c hnw hd fun _ _ _ h => ⟨_, ((subU64At_ok_iff _ _ _ _ _ _ _).mp h).2.2.2⟩
theorem IdK.mulDiv64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) (a b d : UInt64) : IdK Q 8
    (Math.mulDiv64 a b d) := by
  unfold IdK
  intro s q s' hr hok
  obtain ⟨-, -, -, -, hst, hmem, -, -⟩ := mulDiv64_full_spec a b d q s s' (hr (by omega)) hok
  exact ⟨hst, c.ofMem fun x hx => hmem x (Nat.not_lt.mpr (c.nstack x hx))⟩
theorem IdK.mulDiv64Ceil {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) (a b d : UInt64) : IdK Q 8
    (Math.mulDiv64Ceil a b d) := by
  unfold IdK
  intro s q s' hr hok
  obtain ⟨-, -, -, -, -, hst, hmem, -, -⟩ := mulDiv64Ceil_full_spec a b d q s s' (hr (by omega)) hok
  exact ⟨hst, c.ofMem fun x hx => hmem x (Nat.not_lt.mpr (c.nstack x hx))⟩
theorem pure_pubkeyIsZero (p : Ptr) : PureM (pubkeyIsZero p) :=
  fun _ _ _ h => Percolator.Core.Kernels.Specs.InvMkt.sw_pubkeyIsZero_state h
/-! ### Identity byte spans -/
/-- Byte-level identity read lemmas. -/
theorem rd32_eq {s s' : SvmState} {q : Ptr} (hnw : q.toNat + 4 ≤ 2 ^ 64) (h : ∀ x, inSpan q 4 x → s'.mem x = s.mem x)
    : s'.readU32 q = s.readU32 q :=
  readU32_eq_of_mem_agree hnw h
theorem rdPk_eq {s s' : SvmState} {q : Ptr} (hnw : q.toNat + 32 ≤ 2 ^ 64) (h : ∀ x, inSpan q 32 x → s'.mem x = s.mem
    x) : readPubkey s' q = readPubkey s q :=
  readPubkey_eq_of_mem_agree hnw h
/-- `DMId` from byte equality on the five identity spans. -/
theorem DMId.of_bytes {d m p : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size) (vp : SpanValid p
    PortfolioHeader.size) {s s' : SvmState} (h1 : ∀ x, inSpan (d + Dex.magicOff) 4 x → s'.mem x = s.mem x) (h2 : ∀ x,
    inSpan (m + Market.magicOff) 4 x → s'.mem x = s.mem x) (h3 : ∀ x, inSpan (m + Market.dexOff) 32 x → s'.mem x =
    s.mem x) (h4 : ∀ x, inSpan (p + PortfolioHeader.magicOff) 4 x → s'.mem x = s.mem x) (h5 : ∀ x, inSpan (p +
    PortfolioHeader.dexOff) 32 x → s'.mem x = s.mem x) : DMId s s' d m p :=
  ⟨rd32_eq (vd.field_noWrap (off := Dex.magicOff) (w := 4) (by decide)).2.1 h1,
   rd32_eq (vm.field_noWrap (off := Market.magicOff) (w := 4) (by decide)).2.1 h2,
   rdPk_eq (vm.field_noWrap (off := Market.dexOff) (w := 32) (by decide)).2.1 h3,
   rd32_eq (vp.field_noWrap (off := PortfolioHeader.magicOff) (w := 4) (by decide)).2.1 h4,
   rdPk_eq (vp.field_noWrap (off := PortfolioHeader.dexOff) (w := 32) (by decide)).2.1 h5⟩
theorem DMId.trans {s1 s2 s3 : SvmState} {d m p : Ptr} (h : DMId s1 s2 d m p) (h' : DMId s2 s3 d m p) : DMId s1 s3 d m
    p :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1, h'.2.2.2.2.trans h.2.2.2.2⟩
theorem inSpan_nat {b sz off w x : UInt64} (hv : SpanValid b sz) (hfit : off.toNat + w.toNat ≤ sz.toNat) : inSpan (b +
    off) w x ↔ (b.toNat + off.toNat ≤ x.toNat ∧ x.toNat < b.toNat + off.toNat + w.toNat) := by
  rw [inSpan, (hv.field_noWrap hfit).1]
/-- A fitting field whose `Nat` span avoids `R` is a safe write target. -/
private theorem safe_of {R : Ptr → Prop} {b sz o w : UInt64} (hv : SpanValid b sz) (hfit : o.toNat + w.toNat ≤
    sz.toNat) (hR : ∀ x, b.toNat + o.toNat ≤ x.toNat → x.toNat < b.toNat + o.toNat + w.toNat → ¬ R x) : (b + o).toNat
    + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ R x :=
  ⟨(hv.field_noWrap hfit).2.1, fun x hx => And.elim (hR x) ((inSpan_nat hv hfit).mp hx)⟩
theorem c4 : (4 : UInt64).toNat = 4 := rfl
theorem c32 : (32 : UInt64).toNat = 32 := rfl
theorem c1 : (1 : UInt64).toNat = 1 := rfl
theorem c8 : (8 : UInt64).toNat = 8 := rfl
theorem n_dmagic : Dex.magicOff.toNat = 0 := rfl
theorem n_mmagic : Market.magicOff.toNat = 0 := rfl
theorem n_mdex : Market.dexOff.toNat = 16 := rfl
theorem n_pmagic : PortfolioHeader.magicOff.toNat = 0 := rfl
theorem n_pdex : PortfolioHeader.dexOff.toNat = 24 := rfl
theorem n_lact : Leg.activeOff.toNat = 0 := rfl
/-! ### Instance 2: the `Dex` + `Market` kernels (region = identity spans + the whole portfolio account) -/
def R2 (d m p : Ptr) (x : Ptr) : Prop :=
  inSpan p PflOff.size x ∨ inSpan (d + Dex.magicOff) 4 x ∨ inSpan (m + Market.magicOff) 4 x ∨
  inSpan (m + Market.dexOff) 32 x
def Q2 (d m p : Ptr) (s s' : SvmState) : Prop := ∀ x, R2 d m p x → s'.mem x = s.mem x
theorem R2.nat {d m p : Ptr} (pf
    : PFrame d m p) {x : Ptr} (h : R2 d m p x) : (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 976) ∨ (d.toNat ≤ x.toNat ∧
    x.toNat < d.toNat + 4) ∨ (m.toNat ≤ x.toNat ∧ x.toNat < m.toNat + 4) ∨ (m.toNat + 16 ≤ x.toNat ∧ x.toNat < m.toNat
    + 16 + 32) := by
  simpa only [R2, inSpan, c_pfl, c4, c32, addMagicD, addMagicM, addDexM,
    n_dmagic, n_mmagic, n_mdex, Nat.add_zero] using h
  where
    addMagicD := (pf.vd.field_noWrap (off := Dex.magicOff) (w := 4) (by decide)).1
    addMagicM := (pf.vm.field_noWrap (off := Market.magicOff) (w := 4) (by decide)).1
    addDexM := (pf.vm.field_noWrap (off := Market.dexOff) (w := 32) (by decide)).1
theorem cl2 {d m p : Ptr} (pf : PFrame d m p) : Cl (R2 d m p) (Q2 d m p) where
  ofMem h := h
  trans h1 h2 := fun x hx => (h2 x hx).trans (h1 x hx)
  nstack x hx := by
    have := And.intro (R2.nat pf hx) (And.intro pf.vd.1 (And.intro pf.vm.1 pf.vp.1))
    omega
theorem safe2D {d m p : Ptr} (pf : PFrame d m p) (o w : UInt64) (h : 4 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 136) : (d +
    o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (d + o) w x → ¬ R2 d m p x := by
  have := And.intro pf.dm (And.intro pf.dp (And.intro c_dex (And.intro c_mkt c_pfl)))
  unfold spansDisjoint at this
  exact safe_of pf.vd h.2 fun x _ _ hR => absurd (R2.nat pf hR) (by omega)
theorem safe2M {d m p : Ptr} (pf : PFrame d m p) (o w : UInt64) (h : 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 16 ∨ 48 ≤
    o.toNat) ∧ o.toNat + w.toNat ≤ 464) : (m + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (m + o) w x → ¬ R2 d m p x :=
    by
  have := And.intro pf.dm (And.intro pf.mp (And.intro c_dex (And.intro c_mkt c_pfl)))
  unfold spansDisjoint at this
  exact safe_of pf.vm h.2.2 fun x _ _ hR => absurd (R2.nat pf hR) (by omega)
/-- Single side-condition predicate for the `Dex`/`Market` kernels. -/
def Sf2 (d m b o w : UInt64) : Prop := (b = d ∧ 4 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 136) ∨
  (b = m ∧ 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 16 ∨ 48 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 464)
theorem safe2 {d m p b : Ptr} (pf : PFrame d m p) {o w : UInt64} (h : Sf2 d m b o w) : (b + o).toNat + w.toNat ≤ 2 ^
    64 ∧ ∀ x, inSpan (b + o) w x → ¬ R2 d m p x := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact safe2D pf o w h
  · exact safe2M pf o w h
/-! ### Leaf lemmas and solver macros (instance 2) -/
open Lean Meta Elab Tactic in
/-- Unfold the typed field operations occurring in the current goal. -/
elab "ikunf" : tactic => withMainContext do
  let structs := #[``Dex, ``Market, ``PortfolioHeader, ``Leg]
  let accessors := (← getMainTarget).getUsedConstants.filter fun
    | .str ns field => structs.contains ns &&
        (field.startsWith "get_" || field.startsWith "set_" ||
          field.startsWith "add_" || field.startsWith "sub_")
    | _ => false
  unless accessors.isEmpty do
    let rules ← accessors.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [$rules,*]))
theorem IdK.store64_2 {d m p b o v : UInt64} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p)) (h : Sf2 d m b o 8) :
    IdK (Q2 d m p) 0 (storeU64 b o v) := IdK.store64 c (safe2 pf h).1 (safe2 pf h).2
theorem IdK.add64_2 {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p)) (h : Sf2 d m b o 8) :
    IdK (Q2 d m p) 0 (addU64AtErr b o dd e) := IdK.add64 c (safe2 pf h).1 (safe2 pf h).2
theorem IdK.sub64_2 {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p)) (h : Sf2 d m b o 8) :
    IdK (Q2 d m p) 0 (subU64At b o dd e) := IdK.sub64 c (safe2 pf h).1 (safe2 pf h).2
theorem IdK.store8_2 {d m p b o : UInt64} {v : UInt8} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p)) (h : Sf2 d m
    b o 1) : IdK (Q2 d m p) 0 (storeU8 b o v) := IdK.store8 c (safe2 pf h).2
macro "sf2" : tactic => `(tactic| (
    unfold Sf2
    first | exact Or.inl ⟨rfl, by decide⟩ | exact Or.inr ⟨rfl, by decide⟩))
/-- Compose stack budgets and preserve the closure across common kernel operations. -/
macro "ik_step " c:term : tactic => `(tactic| first
  | with_reducible apply IdK.bind' $c
  | with_reducible apply IdK.ite'
  | intro _
  | with_reducible exact IdK.of_pure $c (pure_pubkeyIsZero _)
  | with_reducible exact IdK.of_pure $c (SvmPeel.PureOp.pureM (m := _))
  | with_reducible exact IdK.mulDiv64 $c _ _ _
  | with_reducible exact IdK.mulDiv64Ceil $c _ _ _)
set_option hygiene false in
macro "ik2s" : tactic => `(tactic| first
  | with_reducible exact IdK.store64_2 pf c (by sf2)
  | with_reducible exact IdK.add64_2 pf c (by sf2)
  | with_reducible exact IdK.sub64_2 pf c (by sf2)
  | with_reducible exact IdK.store8_2 pf c (by sf2)
  | ik_step c)
macro "ik2" : tactic => `(tactic| repeat ik2s)
set_option hygiene false in
/-- `IdK` for a kernel: bind the closure `c := cl`, unfold `ids`, solve with `t`, then close the budget. -/
local macro "idk " cl:term:max ids:ident+ " => " t:tactic : tactic => `(tactic| (
    have c := $cl
    apply IdK.mono
    · unfold $ids*
      ikunf
      $t
    · omega))
theorem sweep_idk {d m p : Ptr} (pf : PFrame d m p) : IdK (Q2 d m p) 0 (sweepResolvedDust d m) := by
  idk (cl2 pf) sweepResolvedDust => ik2
theorem IdK.run {α : Type} {Q : SvmState → SvmState → Prop} {k : Nat} {m : SolanaM α} (h : IdK Q k m) {s : SvmState}
    {a : α} {s' : SvmState} (hr : 0 < k → StackRoom s k) (hok : m s = .ok a s') : StackStep s s' k ∧ Q s s' := by
  unfold IdK at h
  exact h s a s' hr hok
/-- A byte region inside the portfolio account yields equality of every leg read. -/
theorem legs_eq_of_pflBytes {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} (h : ∀ x, inSpan p PflOff.size x →
    s'.mem x = s.mem x) : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  intro j hj
  have := And.intro (legPtrAt_toNat pf hj) (And.intro c_pfl c_leg)
  refine Leg.read_eq_of_mem_agree (pf.leg hj).vl (fun x hx => (h x ?_).symm)
  unfold inSpan at hx ⊢
  omega
theorem DMId.of_pflBytes {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} (h : Q2 d m p s s') : DMId s s' d m p :=
  DMId.of_bytes pf.vd pf.vm (pf.vp.mono (by decide)) (fun x hx => h x (Or.inr (Or.inl hx)))
    (fun x hx => h x (Or.inr (Or.inr (Or.inl hx)))) (fun x hx => h x (Or.inr (Or.inr (Or.inr hx))))
    (fun x hx => h x (Or.inl (pf.vp.inSpan_sub (off := PortfolioHeader.magicOff) (w := 4) (by decide) hx)))
    (fun x hx => h x (Or.inl (pf.vp.inSpan_sub (off := PortfolioHeader.dexOff) (w := 32) (by decide) hx)))
private theorem readPfl_of_q2 {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState} (q : Q2 d m p s t) :
    DMId s t d m p ∧ PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  refine ⟨DMId.of_pflBytes pf q, ?_, legs_eq_of_pflBytes pf (fun x hx => q x (Or.inl hx))⟩
  refine PortfolioHeader.read_eq_of_mem_agree (pf.vp.mono (by decide)) fun x hx => (q x (Or.inl ?_)).symm
  exact inSpan_mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) _) hx

/-- The dust sweep keeps the three account identities and the full portfolio record. -/
theorem sweepResolvedDust_id {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (h : sweepResolvedDust d m s = .ok () s') :
    DMId s s' d m p ∧ PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
  readPfl_of_q2 pf ((sweep_idk pf).run (fun hk => absurd hk (by omega)) h).2
/-- **5.** `freeLegIfEmpty` leaves the `Dex`, `Market` and portfolio header records untouched. -/
theorem freeLegIfEmpty_id {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState} (h :
    freeLegIfEmpty p i s = .ok () s') : DMId s s' d m p := by
  obtain ⟨-, -, hD, hM, hH, -⟩ := TypedKernelInvPfl.freeLegIfEmpty_preserves_lockedMm pf hi s s' h
  exact ⟨by rw [hD], by rw [hM], by rw [hM], by rw [hH], by rw [hH]⟩
/-- **4.** `syncLegMargins` leaves the identity fields and the leg's `active` flag untouched. -/
theorem syncLegMargins_id {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {curSlot : UInt64} {s s' :
    SvmState} (hSp : StackRoom s 40) (h : syncLegMargins m p i curSlot s = .ok () s') : DMId s s' d m p ∧ (Leg.read s'
    (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active := by
  obtain ⟨_, _, -, -, c, -⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  exact ⟨⟨by rw [c.rd], by rw [c.rm], by rw [c.rm], by rw [c.rh], by rw [c.rh]⟩, by rw [c.rl]⟩
theorem close_idk_long {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) : IdK (Q2 d m p) 16
    (closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w) := by
  idk (cl2 pf) closeSingleLegSide deriveAdlU64 => ik2
theorem close_idk_short {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) : IdK (Q2 d m p) 16
    (closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) := by
  idk (cl2 pf) closeSingleLegSide deriveAdlU64 => ik2
/-- **2.** `closeSingleLegSide` (either side) only writes `Market` size/ADL fields. -/
theorem closeSingleLegSide_id {d m p : Ptr} (pf : PFrame d m p) (sideLong : Bool) (rawB : UInt64) (w : Bool) {s s' :
    SvmState} (hSp : StackRoom s 16) (h : (if sideLong then closeSingleLegSide m Market.oiLongOff
    Market.rawBasisLongOff Market.adlLongOff rawB w else closeSingleLegSide m Market.oiShortOff
    Market.rawBasisShortOff Market.adlShortOff rawB w) s = .ok () s') :
    DMId s s' d m p ∧ PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  cases sideLong
  · exact readPfl_of_q2 pf ((close_idk_short pf rawB w).run (fun _ => hSp) h).2
  · exact readPfl_of_q2 pf ((close_idk_long pf rawB w).run (fun _ => hSp) h).2
/-! ### Instance 1: the `Dex` + `Market` + portfolio-header + one-leg kernels -/
def R1 (d m p lp : Ptr) (x : Ptr) : Prop :=
  inSpan (d + Dex.magicOff) 4 x ∨ inSpan (m + Market.magicOff) 4 x ∨ inSpan (m + Market.dexOff) 32 x ∨
  inSpan (p + PortfolioHeader.magicOff) 4 x ∨ inSpan (p + PortfolioHeader.dexOff) 32 x ∨
  inSpan (lp + Leg.activeOff) 1 x
def Q1 (d m p lp : Ptr) (s s' : SvmState) : Prop := DMId s s' d m p ∧ (Leg.read s' lp).active = (Leg.read s lp).active
theorem R1.nat {d m p lp : Ptr} (f : Frame d m p lp) {x : Ptr} (h : R1 d m p lp x) : (d.toNat ≤ x.toNat ∧ x.toNat <
    d.toNat + 4) ∨ (m.toNat ≤ x.toNat ∧ x.toNat < m.toNat + 4) ∨ (m.toNat + 16 ≤ x.toNat ∧ x.toNat < m.toNat + 16 +
    32) ∨ (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 4) ∨ (p.toNat + 24 ≤ x.toNat ∧ x.toNat < p.toNat + 24 + 32) ∨
    (lp.toNat ≤ x.toNat ∧ x.toNat < lp.toNat + 1) := by
  simpa only [R1, inSpan, c4, c32, c1, addMagicD, addMagicM, addDexM, addMagicP, addDexP, addActive,
    n_dmagic, n_mmagic, n_mdex, n_pmagic, n_pdex, n_lact, Nat.add_zero] using h
  where
    addMagicD := (f.vd.field_noWrap (off := Dex.magicOff) (w := 4) (by decide)).1
    addMagicM := (f.vm.field_noWrap (off := Market.magicOff) (w := 4) (by decide)).1
    addDexM := (f.vm.field_noWrap (off := Market.dexOff) (w := 32) (by decide)).1
    addMagicP := (f.vp.field_noWrap (off := PortfolioHeader.magicOff) (w := 4) (by decide)).1
    addDexP := (f.vp.field_noWrap (off := PortfolioHeader.dexOff) (w := 32) (by decide)).1
    addActive := (f.vl.field_noWrap (off := Leg.activeOff) (w := 1) (by decide)).1
theorem cl1 {d m p lp : Ptr} (f : Frame d m p lp) : Cl (R1 d m p lp) (Q1 d m p lp) where
  ofMem h := ⟨DMId.of_bytes f.vd f.vm f.vp (fun x hx => h x (Or.inl hx)) (fun x hx => h x (Or.inr (Or.inl hx)))
      (fun x hx => h x (Or.inr (Or.inr (Or.inl hx)))) (fun x hx => h x (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
      (fun x hx => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))),
    readU8_eq_of_mem_agree (p := lp + Leg.activeOff) fun x hx => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))⟩
  trans h1 h2 := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  nstack x hx := by
    have := And.intro (R1.nat f hx) (And.intro f.vd.1 (And.intro f.vm.1 (And.intro f.vp.1 f.vl.1)))
    omega
/-- Side condition: field `[o, o+w)` at base `b` lies in a mutable part of one of the four structs. -/
def Sf1 (d m p lp b o w : UInt64) : Prop := (b = d ∧ 4 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 136) ∨
  (b = m ∧ 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 16 ∨ 48 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 464) ∨
  (b = p ∧ 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 24 ∨ 56 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 144) ∨
  (b = lp ∧ 1 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 104)
theorem safe1 {d m p lp b : Ptr} (f : Frame d m p lp) {o w : UInt64} (h : Sf1 d m p lp b o w) : (b + o).toNat +
    w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ R1 d m p lp x := by
  have := And.intro f.dm (And.intro f.dp (And.intro f.dl (And.intro f.mp (And.intro f.ml f.pl))))
  have := And.intro c_dex (And.intro c_mkt (And.intro c_hdr c_leg))
  unfold spansDisjoint at *
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact safe_of f.vd h.2 fun x _ _ hR => absurd (R1.nat f hR) (by omega)
  · exact safe_of f.vm h.2.2 fun x _ _ hR => absurd (R1.nat f hR) (by omega)
  · exact safe_of f.vp h.2.2 fun x _ _ hR => absurd (R1.nat f hR) (by omega)
  · exact safe_of f.vl h.2 fun x _ _ hR => absurd (R1.nat f hR) (by omega)
theorem IdK.store64_1 {d m p lp b o v : UInt64} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp)) (h : Sf1 d m
    p lp b o 8) : IdK (Q1 d m p lp) 0 (storeU64 b o v) := IdK.store64 c (safe1 f h).1 (safe1 f h).2
theorem IdK.add64_1 {d m p lp b o dd e : UInt64} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp)) (h : Sf1 d
    m p lp b o 8) : IdK (Q1 d m p lp) 0 (addU64AtErr b o dd e) :=
  IdK.add64 c (safe1 f h).1 (safe1 f h).2
theorem IdK.sub64_1 {d m p lp b o dd e : UInt64} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp)) (h : Sf1 d
    m p lp b o 8) : IdK (Q1 d m p lp) 0 (subU64At b o dd e) := IdK.sub64 c (safe1 f h).1 (safe1 f h).2
theorem IdK.store8_1 {d m p lp b o : UInt64} {v : UInt8} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp)) (h
    : Sf1 d m p lp b o 1) : IdK (Q1 d m p lp) 0 (storeU8 b o v) := IdK.store8 c (safe1 f h).2
macro "sf1" : tactic => `(tactic| (
    unfold Sf1
    first
      | exact Or.inl ⟨rfl, by decide⟩ | exact Or.inr (Or.inl ⟨rfl, by decide⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)) | exact Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))))
set_option hygiene false in
macro "ik1s" : tactic => `(tactic| first
  | with_reducible exact tail_idk pf hi _ _ _
  | with_reducible exact IdK.store64_1 f c (by sf1)
  | with_reducible exact IdK.add64_1 f c (by sf1)
  | with_reducible exact IdK.sub64_1 f c (by sf1)
  | with_reducible exact IdK.store8_1 f c (by sf1)
  | ik_step c
  | exact cml_idk f _
  | exact wos_idk f _ _
  | exact sfl_idk f _ _ _
  | exact rfp_idk f _ _ _ _
  | exact rwp_idk f _
  | exact mds_idk f _ _ _
  | exact mdcs_idk f _ _ _
  | exact csg_idk f _ _
  | exact sync_idk pf hi _)
macro "ik1x" : tactic => `(tactic| repeat ik1s)
macro "ik1" : tactic => `(tactic| ik1x)
theorem cml_idk {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64) : IdK (Q1 d m p lp) 0 (creditMarketFromLoser d
    m capDeb) := by
  idk (cl1 f) creditMarketFromLoser => ik1
theorem wos_idk {d m p lp : Ptr} (f : Frame d m p lp) (sf : UInt64) (ab : Bool) : IdK (Q1 d m p lp) 0
    (writeOffShortfall d m sf ab) := by
  idk (cl1 f) writeOffShortfall => ik1
theorem sfl_idk {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (ab : Bool) : IdK (Q1 d m p lp) 0
    (settleFirewallLoss d m p lp posPnl loss ab) := by
  idk (cl1 f) settleFirewallLoss => ik1
theorem rfp_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b c' e : UInt64) : IdK (Q1 d m p lp) 0 (realizeFrontedPnl d m
    p a b c' e) := by
  idk (cl1 f) realizeFrontedPnl => ik1
theorem rwp_idk {d m p lp : Ptr} (f : Frame d m p lp) (pp : UInt64) : IdK (Q1 d m p lp) 8 (realizeWinnerPnl d m p pp)
    := by
  idk (cl1 f) realizeWinnerPnl => ik1
theorem mds_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b dd : UInt64) : IdK (Q1 d m p lp) 8 (mulDiv64Sat a b dd) := by
  idk (cl1 f) mulDiv64Sat => ik1
theorem mdcs_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b dd : UInt64) : IdK (Q1 d m p lp) 8 (mulDiv64CeilSat a b
    dd) := by
  idk (cl1 f) mulDiv64CeilSat => ik1
theorem csg_idk {d m p lp : Ptr} (f : Frame d m p lp) (pp rg : UInt64) : IdK (Q1 d m p lp) 0 (creditSatGain m pp rg)
    := by
  idk (cl1 f) creditSatGain => ik1
theorem sync_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) : IdK (Q1 d m p
    (legPtrAt p i)) 40 (syncLegMargins m p i curSlot) := by
  unfold IdK
  exact fun s _ s' hr h => ⟨TypedKernelInvPfl.syncLegMargins_stack pf hi curSlot s s' (hr (by decide)) h,
    syncLegMargins_id pf hi (hr (by decide)) h⟩
theorem tail_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot pp r0 : UInt64) : IdK (Q1
    d m p (legPtrAt p i)) (8 + 40) (realizeWinnerPnl d m p pp >>= fun x => storeU64 (legPtrAt p i) Leg.posPnlOff x >>=
    fun _ => syncLegMargins m p i curSlot >>= fun _ => pure r0) := by
  have f := pf.leg hi
  have c := cl1 f
  exact IdK.mono (IdK.bind' c (rwp_idk f _) fun _ => IdK.bind' c (IdK.store64_1 f c (by sf1)) fun _ =>
    IdK.bind' c (sync_idk pf hi _) fun _ => IdK.of_pure c (PureM.pure _)) (by omega)
theorem settle_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) (ab : Bool) :
    IdK (Q1 d m p (legPtrAt p i)) (40 + 8 + 8) (settleAndRefreshLeg d m p i curSlot ab) := by
  have f := pf.leg hi
  idk (cl1 f) settleAndRefreshLeg => ik1
/-- **1.** `settleAndRefreshLeg` never writes the identity fields nor the leg's `active` flag. -/
theorem settleAndRefreshLeg_id {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {curSlot : UInt64}
    {ab : Bool} {s s' : SvmState} {rr : UInt64} (hSp : StackRoom s (40 + 8 + 8)) (h : settleAndRefreshLeg d m p i
    curSlot ab s = .ok rr s') : DMId s s' d m p ∧ (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p
    i)).active :=
  ((settle_idk pf hi curSlot ab).run (fun _ => hSp) h).2
/-! ### Instance 3: value-free write footprint of the `Dex` + `Market` kernels -/
/-- Write footprint of the `Dex`/`Market` kernels (the `Dex` part only when `aD`). -/
def W3 (aD : Bool) (d m : Ptr) (x : Ptr) : Prop :=
  (aD = true ∧ inFieldSpans d Dex.fieldSpans x) ∨ inFieldSpans m Market.fieldSpans x
def R3 (aD : Bool) (d m : Ptr) (x : Ptr) : Prop := ¬ stackOrRegion (W3 aD d m) x
def Q3 (aD : Bool) (d m : Ptr) (s s' : SvmState) : Prop := MemStackOr s s' (W3 aD d m)
theorem cl3 (aD : Bool) (d m : Ptr) : Cl (R3 aD d m) (Q3 aD d m) where
  ofMem h := h
  trans h1 h2 := MemStackOr.trans_same h1 h2
  nstack _ hx := Nat.le_of_not_lt (not_or.mp hx).1
/-- Single side-condition predicate for the footprint instance. -/
def Sf3 (aD : Bool) (d m b o w : UInt64) : Prop :=
  (aD = true ∧ b = d ∧ (⟨o, w⟩ : FieldSpan) ∈ Dex.fieldSpans ∧ o.toNat + w.toNat ≤ 136) ∨
  (b = m ∧ (⟨o, w⟩ : FieldSpan) ∈ Market.fieldSpans ∧ o.toNat + w.toNat ≤ 464)
theorem safe3 {aD : Bool} {d m p b : Ptr} (pf : PFrame d m p) {o w : UInt64} (h : Sf3 aD d m b o w) : (b + o).toNat +
    w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → stackOrRegion (W3 aD d m) x := by
  rcases h with ⟨ha, rfl, hmem, hf⟩ | ⟨rfl, hmem, hf⟩
  · exact ⟨(pf.vd.field_noWrap hf).2.1, fun x hx => Or.inr (Or.inl ⟨ha, ⟨o, w⟩, hmem, hx⟩)⟩
  · exact ⟨(pf.vm.field_noWrap hf).2.1, fun x hx => Or.inr (Or.inr ⟨⟨o, w⟩, hmem, hx⟩)⟩
theorem IdK.store64_3 {aD : Bool} {d m p b o v : UInt64} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m)) (h : Sf3
    aD d m b o 8) : IdK (Q3 aD d m) 0 (storeU64 b o v) :=
  IdK.store64 c (safe3 pf h).1 fun x hx hR => hR ((safe3 pf h).2 x hx)
theorem IdK.add64_3 {aD : Bool} {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m)) (h :
    Sf3 aD d m b o 8) : IdK (Q3 aD d m) 0 (addU64AtErr b o dd e) :=
  IdK.add64 c (safe3 pf h).1 fun x hx hR => hR ((safe3 pf h).2 x hx)
theorem IdK.sub64_3 {aD : Bool} {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m)) (h :
    Sf3 aD d m b o 8) : IdK (Q3 aD d m) 0 (subU64At b o dd e) :=
  IdK.sub64 c (safe3 pf h).1 fun x hx hR => hR ((safe3 pf h).2 x hx)
theorem IdK.store8_3 {aD : Bool} {d m p b o : UInt64} {v : UInt8} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m))
    (h : Sf3 aD d m b o 1) : IdK (Q3 aD d m) 0 (storeU8 b o v) :=
  IdK.store8 c fun x hx hR => hR ((safe3 pf h).2 x hx)
macro "sf3" : tactic => `(tactic| (
    unfold Sf3
    first | exact Or.inl ⟨rfl, rfl, by decide, by decide⟩ | exact Or.inr ⟨rfl, by decide, by decide⟩))
set_option hygiene false in
macro "ik3s" : tactic => `(tactic| first
  | with_reducible exact IdK.store64_3 pf c (by sf3)
  | with_reducible exact IdK.add64_3 pf c (by sf3)
  | with_reducible exact IdK.sub64_3 pf c (by sf3)
  | with_reducible exact IdK.store8_3 pf c (by sf3)
  | ik_step c)
macro "ik3" : tactic => `(tactic| repeat ik3s)
theorem sweep_idk3 {d m p : Ptr} (pf : PFrame d m p) : IdK (Q3 true d m) 0 (sweepResolvedDust d m) := by
  idk (cl3 true d m) sweepResolvedDust => ik3
theorem close_idk3_long {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) : IdK (Q3 false d m) 16
    (closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w) := by
  idk (cl3 false d m) closeSingleLegSide deriveAdlU64 => ik3
theorem close_idk3_short {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) : IdK (Q3 false d m) 16
    (closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) := by
  idk (cl3 false d m) closeSingleLegSide deriveAdlU64 => ik3
theorem sweepResolvedDust_frame {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} (h : sweepResolvedDust d m s = .ok
    () s') : MemStackOr s s' (fun x => inFieldSpans d Dex.fieldSpans x ∨ inFieldSpans m Market.fieldSpans x) :=
  MemStackOr.weaken (fun _ hx => hx.elim (fun h => Or.inl h.2) Or.inr)
    (((sweep_idk3 pf).run (fun hk => absurd hk (by omega)) h).2)
theorem closeSingleLegSide_frame {d m p : Ptr} (pf : PFrame d m p) (sideLong : Bool) (rawB : UInt64) (w : Bool) {s s'
    : SvmState} (hSp : StackRoom s 16) (h : (if sideLong then closeSingleLegSide m Market.oiLongOff
    Market.rawBasisLongOff Market.adlLongOff rawB w else closeSingleLegSide m Market.oiShortOff
    Market.rawBasisShortOff Market.adlShortOff rawB w) s = .ok () s') : MemStackOr s s' (fun x => inFieldSpans m
    Market.fieldSpans x) ∧ StackStep s s' 16 := by
  have q : StackStep s s' 16 ∧ Q3 false d m s s' := by
    cases sideLong
    · exact (close_idk3_short pf rawB w).run (fun _ => hSp) h
    · exact (close_idk3_long pf rawB w).run (fun _ => hSp) h
  exact ⟨MemStackOr.weaken (fun _ hx => hx.elim (fun h => absurd h.1 (by decide)) id) q.2, q.1⟩
open Percolator.Verify.TypedChainComposition
open Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedKernelInvPfl (PflFoot DataAgrees subU64At_sp addU64AtErr_sp)
/-! ### Op-obligation certificate -/
/-- The footprint, identity fields, market and DEX invariants, and guarded sum of a handler step. -/
def TxCert (s t : SvmState) (d m p : Ptr) : Prop :=
  MemStackOr s t (PflFoot d m p) ∧ DMId s t d m p ∧
    (MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) →
      KeepsInv (Dex.read s d) (Market.read s m) (Dex.read t d) (Market.read t m)) ∧
    (GSum s p → GSum t p)

theorem TxCert.trans {s u t : SvmState} {d m p : Ptr} (left : TxCert s u d m p) (right : TxCert u t d m p) :
    TxCert s t d m p :=
  ⟨left.1.trans_same right.1, left.2.1.trans right.2.1,
    fun market dex => (fun keep => sw_KeepsInv_trans keep (right.2.2.1 keep.1 keep.2.2.2.2.2)) (left.2.2.1 market dex),
    right.2.2.2 ∘ left.2.2.2⟩

/-! ### S1: prefix -/
/-- Restatement of the (private) `checkDexMarketPortfolio` body of `Core.TradeAndLiqOps`. -/
def DMPChecks (dex mkt pfl : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireWritable dex
  requireWritable mkt
  requireWritable pfl
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  checkOwnedMagic pfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
/-- Everything the prefix (`unpack` + `checkDexMarketPortfolio` + the two `require_dex`s) establishes about the
    three leading transaction slots (slot 0 = dex, 1 = market, 2 = portfolio). -/
structure DMPCtx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) where
  b : TxSlotBundle c metas signers ix progId 3
  hnd : ∀ i : Fin 3, b.nonDup i = true
  oD : ChainAcct
  oM : ChainAcct
  oP : ChainAcct
  hD : c.accts (b.key 0) = some oD
  hM : c.accts (b.key 1) = some oM
  hP : c.accts (b.key 2) = some oP
  ownD : oD.owner = progId
  ownM : oM.owner = progId
  ownP : oP.owner = progId
  szD : oD.data.size = Dex.size.toNat
  szM : oM.data.size = Market.size.toNat
  szP : oP.data.size = PflOff.size.toNat
  magD : byteArrayReadU32 oD.data 0 = MAGIC_DEX
  magM : byteArrayReadU32 oM.data 0 = MAGIC_MARKET
  magP : byteArrayReadU32 oP.data 0 = MAGIC_PORTFOLIO
  wD : metaIsWritable metas (b.key 0) = true
  wM : metaIsWritable metas (b.key 1) = true
  wP : metaIsWritable metas (b.key 2) = true
  rdD : Dex.readBytes oD.data = Dex.read b.sPre (b.dataPtr 0)
  rdM : Market.readBytes oM.data = Market.read b.sPre (b.dataPtr 1)
  rdP : PortfolioHeader.readBytes oP.data = PortfolioHeader.read b.sPre (b.dataPtr 2)
  agP : DataAgrees b.sPre (b.dataPtr 2) oP
  mktDex : (Market.read b.sPre (b.dataPtr 1)).dex = b.key 0
  pflDex : (PortfolioHeader.read b.sPre (b.dataPtr 2)).dex = b.key 0
  pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
  kDM : b.key 0 ≠ b.key 1
  kDP : b.key 0 ≠ b.key 2
  kMP : b.key 1 ≠ b.key 2
theorem dmp_checkOwnedMagic_ok {acc : AccountView} {pid : Ptr} {sz : UInt64} {mg : UInt32} {err : UInt64} {s s' :
    SvmState} (h : checkOwnedMagic acc pid sz mg err s = .ok () s') : readPubkey s (AccountView.ownerPtr acc) =
    readPubkey s pid ∧ s.readU64 (acc + ABI.accDataLenOffset) = sz ∧ s.readU32 (AccountView.dataPtr acc) = mg ∧ s' = s
    :=
  TypedTradeWire3.checkOwnedMagic_fields h
section Prefix
theorem dmp_rp_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) : readPubkey s p = readPubkey s' p := by
  simp only [readPubkey, SvmState.readU64, SvmState.readU32, h]
theorem dmp_dex_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) : Dex.read s p = Dex.read s' p := by
  simp only [Dex.read, readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU8, h]
theorem dmp_mkt_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) : Market.read s p = Market.read s' p := by
  simp only [Market.read, readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU16, SvmState.readU8, h]
theorem dmp_hdr_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) : PortfolioHeader.read s p = PortfolioHeader.read
    s' p := by
  simp only [PortfolioHeader.read, readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU8, h]
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
theorem dmp_acct_eq (b : TxSlotBundle c metas signers ix progId 3) {i : Fin 3} {o : ChainAcct} (h : c.accts (b.key i)
    = some o) : b.acct i = o := by
  exact acctOrEmpty_eq_of_lookup h
/-- One owned+magic slot of the prefix. -/
theorem dmp_slot (hCpi : VerifyCpiHandler) (b : TxSlotBundle c metas signers ix progId 3) (i : Fin 3) (hnd : b.nonDup
    i = true) {sz : UInt64} {mg : UInt32} {err : UInt64} (hge : 4 ≤ sz.toNat) {s s' : SvmState} (hs : s =
    serializeTxWithCpi c metas signers ix progId hCpi) (h : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz mg err s
    = .ok () s') : s' = s ∧ ∃ a : ChainAcct, c.accts (b.key i) = some a ∧ a.owner = progId ∧ a.data.size = sz.toNat ∧
    byteArrayReadU32 a.data 0 = mg ∧ SpanValid (b.dataPtr i.val) sz := by
  obtain ⟨hok, hLen, hMagic, rfl⟩ := dmp_checkOwnedMagic_ok h
  subst hs
  refine ⟨rfl, b.unpack_owned_magic_slot_of_agree hnd hge
    (fun x _ => congrFun (serializeTxWithCpi_mem c metas signers ix progId hCpi) x)
    (hok.trans ((serializeTxWithCpi_readPubkey ..).trans b.lift_progId)) hLen hMagic⟩
theorem dmp_wr (hCpi : VerifyCpiHandler) (b : TxSlotBundle c metas signers ix progId 3) (i : Fin 3) (hnd : b.nonDup i
    = true) {err : UInt64} {s' : SvmState} (h : requireWritable (b.slotPtr i.val) err (serializeTxWithCpi c metas
    signers ix progId hCpi) = .ok () s') : metaIsWritable metas (b.key i) = true ∧ s' = serializeTxWithCpi c metas
    signers ix progId hCpi :=
  b.unpack_requireWritable_meta_of_eq (s := serializeTxWithCpi c metas signers ix progId hCpi) hnd rfl h
private theorem dmp_data_disjoint (b : TxSlotBundle c metas signers ix progId 3) (i j : Fin 3) {szI szJ : UInt64}
    (hi : (b.acct i).data.size = szI.toNat) (hj : (b.acct j).data.size = szJ.toNat) (hne : i ≠ j := by decide)
    (hI : b.nonDup i = true := by rfl) (hJ : b.nonDup j = true := by rfl) :
    spansDisjoint (b.dataPtr i.val) szI (b.dataPtr j.val) szJ :=
  FrameAuto.slots_disjoint (FrameAuto.slot_data_span hI (hi ▸ Nat.le_add_right ..))
    (FrameAuto.slot_data_span hJ (hj ▸ Nat.le_add_right ..)) hne hI hJ
/-- **S1 (prefix).** From a successful `DexMarketPortfolioAccs.unpack`, the `checkDexMarketPortfolio` body and the
    two `require_dex` checks run on the entry state `serializeTxWithCpi …`: a three-slot bundle with the full
    `DMPCtx` facts. -/
theorem dmp_prefix (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix) {dex mkt pfl : AccountView}
    {slice : LeanSVM.ByteSlice} {pid : Ptr} {sP s1 s2 s3 : SvmState} (hParse :
    Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
    .ok (dex, mkt, pfl, slice, pid) sP) (hChk : DMPChecks dex mkt pfl pid sP = .ok () s1) (hR1 : Market.require_dex
    (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s1 = .ok () s2) (hR2 :
    PortfolioHeader.require_dex (AccountView.dataPtr pfl) (AccountView.keyPtr dex) PErr.dexMismatch s2 = .ok () s3) :
    ∃ u : DMPCtx c metas signers ix progId, dex = u.b.slotPtr 0 ∧ mkt = u.b.slotPtr 1 ∧ pfl = u.b.slotPtr 2 ∧ pid =
    u.b.progIdPtr ∧ sP = serializeTxWithCpi c metas signers ix progId hCpi ∧ s1 = serializeTxWithCpi c metas signers
    ix progId hCpi ∧ s2 = serializeTxWithCpi c metas signers ix progId hCpi ∧ s3 = serializeTxWithCpi c metas signers
    ix progId hCpi := by
  have hv : ValidSerializedInput (serializeTxWithCpi c metas signers ix progId hCpi) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) := by svm_agave_close
  unfold Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack unpack3 at hParse
  svm_peel_prefix hParse with hv
  simp only [pure_ok_iff, Prod.mk.injEq] at hParse
  obtain ⟨⟨rfl, rfl, rfl, _, rfl⟩, rfl⟩ := hParse
  let b : TxSlotBundle c metas signers ix progId 3 := mkStrictBundle hB (by rwa [txAccSpecs_length] at h_count)
    (fun
      | ⟨0, _⟩ => nonDup_of_marker_on_validInput hv (by omega) h_nd_0
      | ⟨1, _⟩ => nonDup_of_marker_on_validInput hv (by omega) h_nd_1
      | ⟨2, _⟩ => nonDup_of_marker_on_validInput hv (by omega) h_nd_2)
  have hnd : ∀ i : Fin 3, b.nonDup i = true := fun _ => rfl
  simp only [DMPChecks, bind_ok_iff] at hChk
  obtain ⟨_, _, hA, _, _, hB', _, _, hC, _, _, hD, _, _, hE, hF⟩ := hChk
  obtain ⟨wD, rfl⟩ := dmp_wr hCpi b 0 (hnd 0) hA
  obtain ⟨wM, rfl⟩ := dmp_wr hCpi b 1 (hnd 1) hB'
  obtain ⟨wP, rfl⟩ := dmp_wr hCpi b 2 (hnd 2) hC
  obtain ⟨rfl, oD, hoD, ownD, szD, magD, svD⟩ := dmp_slot hCpi b 0 (hnd 0) (by decide) rfl hD
  obtain ⟨rfl, oM, hoM, ownM, szM, magM, svM⟩ := dmp_slot hCpi b 1 (hnd 1) (by decide) rfl hE
  obtain ⟨rfl, oP, hoP, ownP, szP, magP, svP⟩ := dmp_slot hCpi b 2 (hnd 2) (by decide) rfl hF
  obtain ⟨hm1, rfl⟩ := (Market.require_dex_ok_iff _ _ _ _ _).mp hR1
  obtain ⟨hp1, rfl⟩ := (PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp hR2
  obtain rfl := dmp_acct_eq b hoD
  obtain rfl := dmp_acct_eq b hoM
  obtain rfl := dmp_acct_eq b hoP
  have hmem := serializeTxWithCpi_mem c metas signers ix progId hCpi
  rw [dmp_mkt_mem hmem, dmp_rp_mem hmem] at hm1
  rw [dmp_hdr_mem hmem, dmp_rp_mem hmem] at hp1
  have hk0 := b.lift_read_keyPtr (hnd 0)
  have hag : DataAgrees b.sPre (b.dataPtr 2) (b.acct 2) := fun off hoff =>
    ((b.slot_info (hnd 2)).2.2.2.2.2.2.2.2.2 off (szP ▸ hoff)).symm
  have ge {x y : Nat} (e : x = y) : y ≤ x := Nat.le_of_eq e.symm
  have rH := PortfolioHeader.readBytes_eq_read_pre b (hnd 2) (Nat.le_trans (by decide) (ge szP))
  exact ⟨⟨b, hnd, _, _, _, hoD, hoM, hoP, ownD, ownM, ownP, szD, szM, szP, magD, magM, magP, wD, wM, wP,
    Dex.readBytes_eq_read_pre b (hnd 0) (ge szD), Market.readBytes_eq_read_pre b (hnd 1) (ge szM), rH, hag,
    hm1.trans hk0, hp1.trans hk0, ⟨svD, svM, svP, dmp_data_disjoint b 0 1 szD szM, dmp_data_disjoint b 0 2 szD szP,
      dmp_data_disjoint b 1 2 szM szP⟩, b.key_ne (by decide) (hnd 0) (hnd 1),
    b.key_ne (by decide) (hnd 0) (hnd 2), b.key_ne (by decide) (hnd 1) (hnd 2)⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-! ### S2 helpers: dirty footprint and post-commit accounts -/
/-- Each leading slot's account is at least as large as its typed record. -/
private theorem DMPCtx.fit (u : DMPCtx c metas signers ix progId) : Dex.size.toNat ≤ (u.b.acct 0).data.size ∧
    Market.size.toNat ≤ (u.b.acct 1).data.size ∧ PflOff.size.toNat ≤ (u.b.acct 2).data.size := by
  rw [dmp_acct_eq u.b u.hD, dmp_acct_eq u.b u.hM, dmp_acct_eq u.b u.hP, u.szD, u.szM, u.szP]
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
theorem dmp_foot_dirty (u : DMPCtx c metas signers ix progId) {x : Ptr} (h : PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1)
    (u.b.dataPtr 2) x) : u.b.inDirtyDataSlots [0, 1, 2] x := by
  rcases h with hd | hm | hp
  · exact WireAuto.in_dirtyData_base (dirty := [0, 1, 2]) (i := 0) (by simp) (u.hnd 0)
      (Nat.le_add_right_of_le u.fit.1) (inFieldSpans_inSpan u.pf.vd (by decide) hd)
  · exact WireAuto.in_dirtyData_base (dirty := [0, 1, 2]) (i := 1) (by simp) (u.hnd 1)
      (Nat.le_add_right_of_le u.fit.2.1) (inFieldSpans_inSpan u.pf.vm (by decide) hm)
  · exact WireAuto.in_dirtyData_base (dirty := [0, 1, 2]) (i := 2) (by simp) (u.hnd 2)
      (Nat.le_add_right_of_le u.fit.2.2) hp
theorem dmp_gsum_of_pflMmExact {a : ChainAcct} {s : SvmState} {p : Ptr} (hH : pflOf a = PortfolioHeader.read s p) (hL
    : ∀ j : Nat, j < 8 → legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j))) (h : PflMmExact a) : GSum s p := by
  unfold GSum TypedCommitAndSplBridge.svmActiveLegSum
  unfold PflMmExact Percolator.Verify.TypedChainComposition.legSum at h
  rw [← hH, h, c_max]
  exact congrArg List.sum (List.map_congr_left fun j hj => by rw [hL j (List.mem_range.mp hj)])
end Prefix
/-! ### S2: the shared environment of the three-slot commit -/
/-- Everything the conjunct lemmas of `dmp_stepFacts` use: old/new accounts of the three slots, their typed
    readbacks at `s0` / `sPost`, identity (`DMId`), and untouchedness of every other key. -/
structure Env (progId : Pubkey) (c c' : Chain) (k0 k1 k2 : Pubkey) (oD oM oP aD aM aP : ChainAcct)
    (s0 sPost : SvmState) (d m p : Ptr) : Prop where
  hoD : c.accts k0 = some oD
  hoM : c.accts k1 = some oM
  hoP : c.accts k2 = some oP
  preD : IsDexAcct progId oD
  preM : IsMktAcct progId oM
  preP : IsPflAcct progId oP
  cD : c'.accts k0 = some aD
  cM : c'.accts k1 = some aM
  cP : c'.accts k2 = some aP
  ownD : aD.owner = progId
  ownM : aM.owner = progId
  ownP : aP.owner = progId
  szD : aD.data.size = Dex.size.toNat
  szM : aM.data.size = Market.size.toNat
  szP : aP.data.size = PflOff.size.toNat
  rdD : dexOf aD = Dex.read sPost d
  rdM : mktOf aM = Market.read sPost m
  rdP : pflOf aP = PortfolioHeader.read sPost p
  oldD : dexOf oD = Dex.read s0 d
  oldM : mktOf oM = Market.read s0 m
  oldP : pflOf oP = PortfolioHeader.read s0 p
  mdex : (Market.read s0 m).dex = k0
  pdex : (PortfolioHeader.read s0 p).dex = k0
  oldLeg : ∀ j : Nat, j < 8 → legOf oP j = Leg.read s0 (legPtrAt p (UInt64.ofNat j))
  rdLeg : ∀ j : Nat, j < 8 → legOf aP j = Leg.read sPost (legPtrAt p (UInt64.ofNat j))
  hId : DMId s0 sPost d m p
  k01 : k0 ≠ k1
  k02 : k0 ≠ k2
  k12 : k1 ≠ k2
  untouched : ∀ k a, k ≠ k0 → k ≠ k1 → k ≠ k2 → c.accts k = some a → c'.accts k = some a
section EnvLemmas
variable {progId : Pubkey} {c c' : Chain} {k0 k1 k2 : Pubkey} {oD oM oP aD aM aP : ChainAcct}
  {s0 sPost : SvmState} {d m p : Ptr}
theorem sz_dm : Dex.size.toNat ≠ Market.size.toNat := by decide
theorem sz_dp : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat := portfolioLayout_totalSize ▸ by decide
theorem sz_mp : Market.size.toNat ≠ portfolioLayout.totalSize.toNat := portfolioLayout_totalSize ▸ by decide
theorem Env.postD (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) : IsDexAcct progId aD :=
  ⟨E.ownD, E.szD, by simpa only [E.rdD, E.hId.1, ← E.oldD] using E.preD.2.2⟩
theorem Env.postM (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) : IsMktAcct progId aM ∧ (mktOf
    aM).dex = (mktOf oM).dex :=
  ⟨⟨E.ownM, E.szM, by simpa only [E.rdM, E.hId.2.1, ← E.oldM] using E.preM.2.2⟩, by rw [E.rdM, E.hId.2.2.1, ← E.oldM]⟩
theorem Env.postP (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) : IsPflAcct progId aP ∧ (pflOf
    aP).dex = (pflOf oP).dex :=
  ⟨⟨E.ownP, portfolioLayout_totalSize ▸ E.szP, by simpa only [E.rdP, E.hId.2.2.2.1, ← E.oldP] using E.preP.2.2⟩,
    by rw [E.rdP, E.hId.2.2.2.2, ← E.oldP]⟩
/-- Every pre-account is one of the three slots, or lives at a key distinct from all three. -/
private theorem Env.cases (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) {k : Pubkey} {a : ChainAcct}
    (hk : c.accts k = some a) : (k = k0 ∧ a = oD) ∨ (k = k1 ∧ a = oM) ∨ (k = k2 ∧ a = oP) ∨ (k ≠ k0 ∧ k ≠ k1 ∧ k ≠ k2)
    := by
  by_cases e0 : k = k0
  · exact Or.inl ⟨e0, Option.some.inj (hk.symm.trans (e0 ▸ E.hoD))⟩
  by_cases e1 : k = k1
  · exact Or.inr (Or.inl ⟨e1, Option.some.inj (hk.symm.trans (e1 ▸ E.hoM))⟩)
  by_cases e2 : k = k2
  · exact Or.inr (Or.inr (Or.inl ⟨e2, Option.some.inj (hk.symm.trans (e2 ▸ E.hoP))⟩))
  exact Or.inr (Or.inr (Or.inr ⟨e0, e1, e2⟩))
end EnvLemmas
/-! ### S2: conjunct lemmas -/
/-- The universal market/portfolio clauses of `TypedChainGlobalInvAt`, as a per-account predicate. -/
def UPred (w : TypedWorld) (_k : Pubkey) (a : ChainAcct) : Prop :=
  ((IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey) → MktGlobalInv (mktOf a)) ∧
  ((IsPflAcct w.progId a ∧ (pflOf a).dex = w.dexKey) → PflMmExact a)
theorem magic_ne_closed : MAGIC_DEX ≠ MAGIC_CLOSED ∧ MAGIC_MARKET ≠ MAGIC_CLOSED ∧ MAGIC_PORTFOLIO ≠ MAGIC_CLOSED := by
  decide
section Conj
variable (w : TypedWorld) {c c' : Chain} {k0 k1 k2 : Pubkey} {oD oM oP aD aM aP : ChainAcct}
  {s0 sPost : SvmState} {d m p : Ptr}
  (E : Env w.progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p)
theorem uPred_lam (k : Pubkey) (a : ChainAcct) (lam : UInt64) (h : UPred w k a) : UPred w k { a with lamports := lam }
    := h
theorem uPred_empty (k : Pubkey) (lam : UInt64) : UPred w k (emptyChainAcct k lam) :=
  ⟨fun ⟨h, _⟩ => absurd (show 0 = _ from h.2.1) (by decide), fun ⟨h, _⟩ => absurd (show 0 = _ from h.2.1) (by decide)⟩
theorem uPred_old (hInv : w.Inv c) : ∀ k a, c.accts k = some a → UPred w k a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := hInv
  exact fun k a hk => ⟨fun ⟨h1, h2⟩ => hMk k a hk h1 h2, fun ⟨h1, h2⟩ => hPf k a hk h1 h2⟩
include E
theorem caseA_pre (hInv : w.Inv c) (hA : k0 = w.dexKey) : MktGlobalInv (Market.read s0 m) ∧ DexBucketsConserved
    (Dex.read s0 d) ∧ GSum s0 p := by
  obtain ⟨dA, -, hdA, -, -, hBk, -, -, -, -, -, -, hMk, hPf⟩ := hInv
  obtain rfl : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
  exact ⟨E.oldM ▸ hMk k1 oM E.hoM E.preM (by rw [E.oldM, E.mdex, hA]), E.oldD ▸ hBk,
    dmp_gsum_of_pflMmExact E.oldP E.oldLeg (hPf k2 oP E.hoP E.preP (by rw [E.oldP, E.pdex, hA]))⟩
theorem dexKey_ne {dA : ChainAcct} (hdA : c.accts w.dexKey = some dA) (hDexA : IsDexAcct w.progId dA) : w.dexKey ≠ k1
    ∧ w.dexKey ≠ k2 :=
  ⟨fun h => sz_dm ((Option.some.inj ((h ▸ hdA).symm.trans E.hoM) ▸ hDexA).2.1.symm.trans E.preM.2.1),
    fun h => sz_dp ((Option.some.inj ((h ▸ hdA).symm.trans E.hoP) ▸ hDexA).2.1.symm.trans E.preP.2.1)⟩
theorem dexOut (hInv : w.Inv c) (hK : MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) → KeepsInv
    (Dex.read s0 d) (Market.read s0 m) (Dex.read sPost d) (Market.read sPost m)) {dA : ChainAcct} (hdA : c.accts
    w.dexKey = some dA) (hDexA : IsDexAcct w.progId dA) (hcons : DexBucketsConserved (dexOf dA)) : ∃ dA', c'.accts
    w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧ (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧ (dexOf dA').vaultPda
    = (dexOf dA).vaultPda ∧ (dexOf dA').vaultBalance = (dexOf dA).vaultBalance ∧ DexBucketsConserved (dexOf dA') := by
  by_cases hA : k0 = w.dexKey
  · obtain ⟨hM0, hC0, -⟩ := caseA_pre w E hInv hA
    obtain rfl : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
    obtain ⟨-, -, hq, hv, hb, hc⟩ := hK hM0 hC0
    rw [← E.oldD, ← E.rdD] at hq hv hb
    exact ⟨aD, hA ▸ E.cD, E.postD, hq, hv, hb, E.rdD ▸ hc⟩
  · obtain ⟨h1, h2⟩ := dexKey_ne w E hdA hDexA
    exact ⟨dA, E.untouched _ _ (Ne.symm hA) h1 h2 hdA, hDexA, rfl, rfl, rfl, hcons⟩
theorem uPred_post (hA : k0 = w.dexKey → MktGlobalInv (Market.read sPost m) ∧ GSum sPost p) : UPred w k0 aD ∧ UPred w
    k1 aM ∧ UPred w k2 aP := by
  refine ⟨⟨fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) sz_dm, fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) sz_dp⟩,
    ⟨fun ⟨_, hd⟩ => E.rdM ▸ (hA (by rwa [(E.postM).2, E.oldM, E.mdex] at hd)).1,
      fun ⟨h, _⟩ => absurd (E.szM.symm.trans h.2.1) sz_mp⟩,
    ⟨fun ⟨h, _⟩ => absurd (E.szP.symm.trans h.2.1) (by decide), fun ⟨_, hd⟩ => ?_⟩⟩
  exact TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum E.rdP E.rdLeg
    (hA (by rwa [(E.postP).2, E.oldP, E.pdex] at hd)).2
theorem vault_kept {vA : ChainAcct} (hvA : c.accts w.vaultKey = some vA) (hvI : vA.isInitSplTokenV1) : c'.accts
    w.vaultKey = some vA := by
  have distinct {k : Pubkey} {a : ChainAcct} {size : Nat} (old : c.accts k = some a)
      (length : a.data.size = size) (different : size ≠ 165) : w.vaultKey ≠ k := by
    intro hk
    rw [hk, old] at hvA
    exact different (length.symm.trans (congrArg (·.data.size) (Option.some.inj hvA) |>.trans hvI.2.1))
  exact E.untouched _ _ (distinct E.hoD E.preD.2.1 (by decide)) (distinct E.hoM E.preM.2.1 (by decide))
    (distinct E.hoP E.preP.2.1 (portfolioLayout_totalSize ▸ by decide)) hvA
theorem frozen_out (hInv : w.Inv c) (hK : MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
    KeepsInv (Dex.read s0 d) (Market.read s0 m) (Dex.read sPost d) (Market.read sPost m)) : AuthFrozen w.progId
    w.dexKey c c' := by
  obtain ⟨dA0, -, hdA0, -, -, hBk, -⟩ := id hInv
  refine ⟨fun dA hdA hDex => ?_, fun k a hk hM hd => ?_, fun k a hk hR => ?_⟩
  · obtain ⟨dA', h1, h2, h3, h4, -, -⟩ :=
      dexOut w E hInv hK hdA hDex (Option.some.inj (hdA0.symm.trans hdA) ▸ hBk)
    exact ⟨dA', h1, h2, h3, h4⟩
  · rcases E.cases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e0, e1, e2⟩
    · exact absurd (E.preD.2.1.symm.trans hM.2.1) sz_dm
    · obtain ⟨hM0, hC0, -⟩ := caseA_pre w E hInv (by rwa [E.oldM, E.mdex] at hd)
      exact ⟨aM, E.cM, Or.inl ⟨E.postM.1, E.postM.2.trans hd, E.rdM ▸ E.oldM ▸ (hK hM0 hC0).2.1⟩⟩
    · exact absurd (hM.2.1.symm.trans E.preP.2.1) sz_mp
    · exact ⟨a, E.untouched k a e0 e1 e2 hk, Or.inl ⟨hM, hd, rfl⟩⟩
  · rcases E.cases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e0, e1, e2⟩
    · exact absurd (E.preD.2.2.symm.trans hR.2.2) magic_ne_closed.1
    · exact absurd (E.preM.2.2.symm.trans hR.2.2) magic_ne_closed.2.1
    · exact absurd (E.preP.2.2.symm.trans hR.2.2) magic_ne_closed.2.2
    · exact ⟨a, E.untouched k a e0 e1 e2 hk, hR⟩
end Conj
theorem dmp_acctOrEmpty {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  exact acctOrEmpty_eq_of_lookup h
open TxCommitAuto in
/-- `dmp_stepFacts` for the step certificate `TxCert`. -/
theorem dmp_stepFacts (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hCpi : VerifyCpiHandler) (hInv : w.Inv c) (u : DMPCtx c metas signers ix w.progId) {sPost : SvmState} (hCert :
    TxCert (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr
    2)) (o : LiveOp) : StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  obtain ⟨hFoot, hId, hK, hG⟩ := hCert
  have hFrame : MemStackOr (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (u.b.inDirtyDataSlots [0, 1, 2]) := MemStackOr.weaken (fun _ h => dmp_foot_dirty u h) hFoot
  have hs0 := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  let post := commitTx c metas signers sPost
  -- The certificate supplies post-state memory independently of a handler run.
  let wire : ChainWireEnv c w.progId (fun _ _ => .ok () sPost) metas signers ix 3 post :=
    ⟨u.b, sPost, rfl, rfl⟩
  have effect : CommitEffect wire [0, 1, 2] :=
    ⟨fun x clean => (hFrame x clean).trans (congrFun hs0 x)⟩
  let aD := post.acctOrEmpty (u.b.key 0)
  let aM := post.acctOrEmpty (u.b.key 1)
  let aP := post.acctOrEmpty (u.b.key 2)
  have hDx := commit_mem_to_acct wire effect (u.hnd 0) (Or.inl u.wD)
  have hMx := commit_mem_to_acct wire effect (u.hnd 1) (Or.inl u.wM)
  have eD := dmp_acct_eq u.b u.hD
  have eM := dmp_acct_eq u.b u.hM
  have eP := dmp_acct_eq u.b u.hP
  obtain ⟨fD, fM, fP⟩ := u.fit
  have rP' := (TxCommitFrame.readback_of_header ⟨u.hnd 2, u.wP⟩
    (u.b.hdr_unchanged_of_inDirtyDataSlots effect.frame (u.hnd 2))).1
  obtain ⟨rP, rL⟩ := rP'.readArray portfolioLayout (by rwa [portfolioLayout_totalSize])
  have hag : DataAgrees (serializeTxWithCpi c metas signers ix w.progId hCpi) (u.b.dataPtr 2) u.oP :=
    fun off h => (u.agP off h).trans (congrFun hs0 _).symm
  have hd := u.rdD.trans (dmp_dex_mem hs0 _).symm
  have hm := u.rdM.trans (dmp_mkt_mem hs0 _).symm
  have hp := TypedKernelInvPfl.chain_hdr_eq_read u.pf.vp hag
  have hmd := (congrArg Market.dex (dmp_mkt_mem hs0 _)).trans u.mktDex
  have hpd := (congrArg PortfolioHeader.dex (dmp_hdr_mem hs0 _)).trans u.pflDex
  have hUnt : ∀ k a, k ≠ u.b.key 0 → k ≠ u.b.key 1 → k ≠ u.b.key 2 → c.accts k = some a →
      (commitTx c metas signers sPost).accts k = some a := by
    intro k a h0 h1 h2 hk
    have clean : CleanKey u.b [0, 1, 2] k := CleanKey.of_key_ne fun i mem eq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h
      · exact h0 (eq.symm.trans (congrArg u.b.key (Fin.ext h)))
      · exact h1 (eq.symm.trans (congrArg u.b.key (Fin.ext h)))
      · exact h2 (eq.symm.trans (congrArg u.b.key (Fin.ext h)))
    have same : post.accts k = c.accts k := by svm_commit_wire with wire
    exact same.trans hk
  have E : Env w.progId c post (u.b.key 0) (u.b.key 1) (u.b.key 2) u.oD u.oM u.oP aD aM aP
      (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) :=
    ⟨u.hD, u.hM, u.hP, ⟨u.ownD, u.szD, u.magD⟩, ⟨u.ownM, u.szM, u.magM⟩,
      ⟨u.ownP, portfolioLayout_totalSize ▸ u.szP, u.magP⟩,
      commit_lookup wire (u.hnd 0) u.wD, commit_lookup wire (u.hnd 1) u.wM, rP'.lookup,
      hDx.owner_eq.trans (eD ▸ u.ownD), hMx.owner_eq.trans (eM ▸ u.ownM), rP'.owner_eq.trans (eP ▸ u.ownP),
      hDx.data_size_eq.trans (eD ▸ u.szD), hMx.data_size_eq.trans (eM ▸ u.szM), rP'.data_size_eq.trans (eP ▸ u.szP),
      hDx.struct (svm_codec Dex) fD, hMx.struct (svm_codec Market) fM, rP, hd, hm, hp, hmd, hpd,
      fun _ hj => TypedKernelInvPfl.chain_leg_eq_read u.pf.vp hag hj, rL, hId, u.kDM, u.kDP, u.kMP, hUnt⟩
  obtain ⟨pD, pM, pP⟩ := uPred_post w E fun hA =>
    let ⟨hM0, hC0, hG0⟩ := caseA_pre w E hInv hA
    ⟨(hK hM0 hC0).1, hG hG0⟩
  have hU : ∀ k a', (commitTx c metas signers sPost).accts k = some a' → UPred w k a' := by
    have hMemU : MemStackOr u.b.sPre sPost (u.b.inDirtySlots [0, 1, 2]) :=
      fun x hx => hFrame x (fun h => hx (h.imp_right u.b.inDirtyDataSlots_sub_inDirtySlots))
    refine TypedTradeWire3.commitTx_preserves_pred_of_dirtySlots u.b (UPred w) (uPred_lam w) (uPred_empty w)
      (uPred_old w hInv) hMemU ?_
    intro ⟨k, hk⟩ _ _ a hc
    rcases k with _ | _ | _ | k
    · exact Option.some.inj (E.cD.symm.trans hc) ▸ pD
    · exact Option.some.inj (E.cM.symm.trans hc) ▸ pM
    · exact Option.some.inj (E.cP.symm.trans hc) ▸ pP
    · omega
  obtain ⟨dA, vA, hdA, hDexA, hVk, hBk, hvA, hvI, hvM, hvO, hvDel, hvBal, -, -⟩ := id hInv
  obtain ⟨dA', hc1, hIs, hq, hv, hb, hcons'⟩ := dexOut w E hInv hK hdA hDexA hBk
  have hvA' := vault_kept w E hvA hvI
  have hSpl : w.splBal (commitTx c metas signers sPost) = w.splBal c := by
    simp only [TypedWorld.splBal, dmp_acctOrEmpty (c := commitTx c metas signers sPost) hvA', dmp_acctOrEmpty hvA]
  have hVb : w.vaultBal (commitTx c metas signers sPost) = w.vaultBal c := by
    simp only [TypedWorld.vaultBal, dmp_acctOrEmpty (c := commitTx c metas signers sPost) hc1, dmp_acctOrEmpty hdA, hb]
  exact ⟨⟨dA', vA, hc1, hIs, hv.trans hVk, hcons', hvA', hvI, hvM.trans hq.symm, hvO, hvDel, hb ▸ hvBal,
    fun k a hk h1 h2 => (hU k a hk).1 ⟨h1, h2⟩, fun k a hk h1 h2 => (hU k a hk).2 ⟨h1, h2⟩⟩,
    frozen_out w E hInv hK, by omega, fun _ => by omega⟩
theorem dmp_ifRun {α : Type} {q : Prop} [Decidable q] {a b : SolanaM α} {s t : SvmState} {v : α} (h : (if q then a
    else b) s = .ok v t) : (q ∧ a s = .ok v t) ∨ (¬ q ∧ b s = .ok v t) :=
  (DoStep.do_ite_ok_iff ..).mp h
theorem gsum_congr {s s' : SvmState} {p : Ptr} (hH : (PortfolioHeader.read s' p).totalLockedMm = (PortfolioHeader.read
    s p).totalLockedMm) (hL : ∀ j : UInt64, j.toNat < 8 → (Leg.read s' (legPtrAt p j)).active = (Leg.read s (legPtrAt
    p j)).active ∧ (Leg.read s' (legPtrAt p j)).lockedMm = (Leg.read s (legPtrAt p j)).lockedMm) : GSum s p → GSum s'
    p := fun hg => (congrArg UInt64.toNat hH).trans (hg.trans (congrArg List.sum (List.map_congr_left fun j hj => by
  rw [(hL _ (Specs.ofNat_lt8 (List.mem_range.mp hj))).1, (hL _ (Specs.ofNat_lt8 (List.mem_range.mp hj))).2])))
theorem leg_foot {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {x : Ptr} (h : inSpan (legPtrAt p
    i) Leg.size x) : PflFoot d m p x := by
  have := And.intro (legPtrAt_toNat pf hi) (And.intro c_leg c_pfl)
  exact Or.inr (Or.inr (inSpan_mono (by omega) (by omega) h))
/-! ### Guarded-sum helpers -/
def gs_T (L : Leg) : Nat := if L.active = 0 then 0 else L.lockedMm.toNat
theorem gs_upd {p : Ptr} {i : UInt64} (hi :
    i.toNat < 8) {s s' : SvmState} (hoth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s
    (legPtrAt p j)) : TypedCommitAndSplBridge.svmActiveLegSum s' p + gs_T (Leg.read s (legPtrAt p i)) =
    TypedCommitAndSplBridge.svmActiveLegSum s p + gs_T (Leg.read s' (legPtrAt p i)) :=
  TypedTradeWire3.activeLockedSum_upd hi hoth
/-! ### 1. `gsum_of_delta` -/
theorem gsum_of_delta {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState} {D' : Dex}
    {M' : Market} {H H' : PortfolioHeader} {L L' : Leg} (c : Ctx s s' d m p (legPtrAt p i) D' M' H' L') (hH :
    PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p i) = L) (hA : L.active ≠ 0) (hA' : L'.active =
    L.active) (hd : L.lockedMm.toNat ≤ H.totalLockedMm.toNat → H'.totalLockedMm.toNat + L.lockedMm.toNat =
    H.totalLockedMm.toNat + L'.lockedMm.toNat) : GSum s p → GSum s' p := by
  intro hG
  subst hH hL
  unfold GSum at *
  have e := gs_upd hi fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c
  have hle : _ ≤ TypedCommitAndSplBridge.svmActiveLegSum s p := TypedTradeWire3.activeLockedSum_ge s p hi hA
  rw [c.rl] at e
  rw [c.rh]
  simp only [gs_T, hA', hA, ↓reduceIte] at e
  have := hd (by omega)
  omega
/-! ### 2. `freeLegIfEmpty_gsum` -/
theorem freeLegIfEmpty_gsum {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState} (h :
    freeLegIfEmpty p i s = .ok () s') : GSum s p → GSum s' p :=
  (TypedTradeWire3.freeLegIfEmpty_pres pf hi h).2.2.2.2.1.2.2
/-! ### 3. `syncLegMargins_gsum` -/
theorem syncLegMargins_gsum {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) {s s'
    : SvmState} (hSp : StackRoom s 40) (hA : (Leg.read s (legPtrAt p i)).active ≠ 0) (h : syncLegMargins m p i curSlot
    s = .ok () s') : (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧ (GSum s p → GSum s' p)
    ∧ StackStep s s' 40 := by
  obtain ⟨newMm, newIm, -, -, c, hLF, -, -, -⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  refine ⟨by rw [c.rl], ?_, TypedKernelInvPfl.syncLegMargins_stack pf hi curSlot s s' hSp h⟩
  exact gsum_of_delta pf hi c rfl rfl hA (by rfl) (fun _ => hLF.2)
/-! ### 4. Shared settlement preservation -/
/-- Record readback, active flag, lock delta, and stack consumption of settlement. -/
def OGO (d m p lp : Ptr) (s s' : SvmState) (H : PortfolioHeader) (L : Leg) (k : Nat) : Prop :=
  ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg), Ctx s s' d m p lp D' M' H' L' ∧ L'.active = L.active ∧
    (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
      H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat) ∧
    StackStep s s' k

theorem o10_core {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (curSlot : UInt64) (ab
    : Bool) (s s' : SvmState) (rr : UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d
    = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L)
    (hSp : StackRoom s (40 + 8 + 8)) (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') : OGO d m p
    (legPtrAt p slotIdx) s s' H L (8 + (8 + 40)) := by
  obtain ⟨loss, winner⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p slotIdx ab
  obtain ⟨⟨D', M', H', L', _, _, _, _, _, c, _, _, _, _, _, move, _⟩, _⟩ :=
    settleAndRefreshLeg_core pf hi curSlot ab s s' rr hD hM hH hL hSp loss winner h
  exact ⟨D', M', H', L', c, hL ▸ congrArg (·.2.2) move.identity, hL ▸ move.balance,
    ((settle_idk pf hi curSlot ab).run (fun _ => hSp) h).1⟩

private theorem settle_keeps_inv {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) {curSlot : UInt64} {ab : Bool} {s t : SvmState} {rr : UInt64}
    (room : StackRoom s 56) (run : settleAndRefreshLeg d m p i curSlot ab s = .ok rr t)
    (market : MktGlobalInv (Market.read s m)) (dex : DexBucketsConserved (Dex.read s d)) :
    KeepsInv (Dex.read s d) (Market.read s m) (Dex.read t d) (Market.read t m) := by
  obtain ⟨loss, winner⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
  obtain ⟨_, _, _, _, readback, keep⟩ :=
    st_core_inv pf hi curSlot ab s t rr rfl rfl rfl rfl room market dex loss winner run
  simpa only [readback.rd, readback.rm] using keep

/-! ### S3: Op 17 (`claimResolved`) -/
section Claim
/-- Identity facts + conditional market invariant of a record triple update. -/
def Mild (D : Dex) (M : Market) (H : PortfolioHeader) (D' : Dex) (M' : Market) (H' : PortfolioHeader) : Prop :=
  (MktGlobalInv M → DexBucketsConserved D → KeepsInv D M D' M') ∧ D'.magic = D.magic ∧
  M'.magic = M.magic ∧ M'.dex = M.dex ∧ H'.magic = H.magic ∧ H'.dex = H.dex ∧
  H'.totalLockedMm = H.totalLockedMm
theorem Mild.refl (D : Dex) (M : Market) (H : PortfolioHeader) : Mild D M H D M H :=
  ⟨fun hI hC => KeepsInv.refl hI hC, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Mild.trans {D D1 D2 : Dex} {M M1 M2 : Market} {H H1 H2 : PortfolioHeader} (h1 : Mild D M H D1 M1 H1) (h2 :
    Mild D1 M1 H1 D2 M2 H2) : Mild D M H D2 M2 H2 := by
  obtain ⟨k1, a1, b1, c1, d1, e1, f1⟩ := h1
  obtain ⟨k2, a2, b2, c2, d2, e2, f2⟩ := h2
  refine ⟨fun hI hC => ?_, a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1, f2.trans f1⟩
  have x1 := k1 hI hC
  exact sw_KeepsInv_trans x1 (k2 x1.1 x1.2.2.2.2.2)
theorem claim_pay {α : Type} {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market} {H :
    PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (pay : UInt64) (k : SolanaM α) (r : α) (h : (if pay > 0
    then (do
            let _ ← Market.sub_realizedPool m pay
            let _ ← Dex.sub_totalResidual d pay
            let _ ← PortfolioHeader.add_capital p pay
            let _ ← Dex.add_totalCapital d pay
            k) else k) s = .ok r s') : ∃ s1 D' M' H', Ctx
    s0 s1 d m p lp D' M' H' L ∧ Mild D M H D' M' H' ∧ k s1 = .ok r s' := by
  split at h
  · sbM Market.read_after_sub_realizedPool
    sbD Dex.read_after_sub_totalResidual
    adH PortfolioHeader.read_after_add_capital
    adD Dex.read_after_add_totalCapital
    refine ⟨_, _, _, _, c, ⟨fun hI hC => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
    unfold KeepsInv DexBucketsConserved MktGlobalInv at *
    dsimp only at *
    obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
    refine ⟨⟨h1, h2, h3, hmx.imp (fun hR => u64_eq_zero_of_toNat ?_) id, hz, h6⟩, rfl, rfl, rfl, rfl, ?_⟩
    · have h0 : M.realizedPool.toNat = 0 := congrArg UInt64.toNat hR
      exact (u64_sub_toNat (by omega)).trans (by omega)
    · subst_vars
      omega
  · exact ⟨_, _, _, _, c, Mild.refl _ _ _, h⟩
theorem claim_pnl {α : Type} {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market} {H :
    PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (pos : UInt64) (k : SolanaM α) (r : α) (h : (if pos > 0
    then (do
            let _ ← Market.sub_totalPosPnl m pos
            k) else k) s = .ok r s') : ∃ s1 D' M' H', Ctx s0 s1 d m p lp D' M'
    H' L ∧ Mild D M H D' M' H' ∧ k s1 = .ok r s' := by
  split at h
  · sbM Market.read_after_sub_totalPosPnl
    exact ⟨_, _, _, _, c, ⟨fun hI hC => ⟨hI, rfl, rfl, rfl, rfl, hC⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
  · exact ⟨_, _, _, _, c, Mild.refl _ _ _, h⟩
theorem DMId.of_records {s s' : SvmState} {d m p : Ptr} {D D' : Dex} {M M' : Market} {H H' : PortfolioHeader} (hD :
    Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hD' : Dex.read s' d = D') (hM' :
    Market.read s' m = M') (hH' : PortfolioHeader.read s' p = H') (hm : Mild D M H D' M' H') : DMId s s' d m p := by
  obtain ⟨-, a, b, c, d', e, -⟩ := hm
  subst hD hM hH hD' hM' hH'
  exact ⟨a, b, c, d', e⟩
theorem o13_free_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState} (h :
    freeLegIfEmpty p i s = .ok () s') : TxCert s s' d m p := by
  obtain ⟨-, -, hD, hM, -, -, hMS⟩ := TypedKernelInvPfl.freeLegIfEmpty_preserves_lockedMm pf hi s s' h
  exact ⟨MemStackOr.weaken (fun x hx => leg_foot pf hi hx) hMS, freeLegIfEmpty_id pf hi h,
    fun hI hC => hD.symm ▸ hM.symm ▸ KeepsInv.refl hI hC, freeLegIfEmpty_gsum pf hi h⟩
theorem claim_free_sweep_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s3 post : SvmState}
    (h : (do
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s3 = .ok () post) : TxCert s3 post d m p := by
  obtain ⟨_, s4, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨idS, hHdr, legS⟩ := sweepResolvedDust_id pf h
  refine (o13_free_cert pf hi hk).trans ⟨MemStackOr.weaken (fun x hx => hx.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (sweepResolvedDust_frame pf h), idS, fun hI hC => ?_, gsum_congr (by rw [hHdr]) (fun j hj => by simp [legS j hj])⟩
  obtain ⟨D', M', c', k⟩ := sweepResolvedDust_preserves_inv (pf.leg hi) s4 post rfl rfl rfl rfl hI hC h
  rwa [c'.rd, c'.rm]
/-- Guarded-sum transport across a `Ctx` that only rewrites leg `i` (keeping its `active`/`lockedMm`). -/
private theorem gsum_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState} {D' :
    Dex} {M' : Market} {H' : PortfolioHeader} {L' : Leg} (c : Ctx s s' d m p (legPtrAt p i) D' M' H' L') (hH :
    H'.totalLockedMm = (PortfolioHeader.read s p).totalLockedMm) (hL : L'.active = (Leg.read s (legPtrAt p i)).active
    ∧ L'.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm) : GSum s p → GSum s' p := by
  refine gsum_congr (c.rh ▸ hH) fun j hj => ?_
  by_cases hji : j = i
  · subst hji
    exact c.rl ▸ hL
  · rw [Ctx.other_leg pf hi hj (Ne.symm hji) c]
    exact ⟨rfl, rfl⟩
theorem txcert_of_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s3 post : SvmState} {D3 :
    Dex} {M3 : Market} {H3 : PortfolioHeader} {L3 : Leg} (c : Ctx s s3 d m p (legPtrAt p i) D3 M3 H3 L3) (hMild : Mild
    (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) D3 M3 H3) (hL : L3.active = (Leg.read s (legPtrAt p
    i)).active ∧ L3.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm) (hT : TxCert s3 post d m p) : TxCert s post d m
    p := by
  obtain ⟨hF, hI, hK, hG⟩ := hT
  refine ⟨MemStackOr.trans_same (MemStackOr.weaken (fun x hx => TypedKernelInvPfl.wall_pflFoot pf hi hx) c.w) hF,
    (DMId.of_records rfl rfl rfl c.rd c.rm c.rh hMild).trans hI, fun hI0 hC0 => ?_,
    fun hg => hG (gsum_ctx pf hi c hMild.2.2.2.2.2.2 hL hg)⟩
  have k1 := hMild.1 hI0 hC0
  exact sw_KeepsInv_trans k1 (c.rd ▸ c.rm ▸ hK (c.rm ▸ k1.1) (c.rd ▸ k1.2.2.2.2.2))
theorem claim_tail_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s post : SvmState} (pay
    posPnl : UInt64)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if posPnl > 0 then
        let _ ← Market.sub_totalPosPnl m posPnl
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () post) : TxCert s post d m p := by
  have f := pf.leg hi
  obtain ⟨s1, D1, M1, H1, c1, m1, h⟩ := claim_pay f (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _) pay _ () h
  obtain ⟨s2, D2, M2, H2, c, m2, h⟩ := claim_pnl f c1 posPnl _ () h
  setL Leg.read_after_set_posPnl
  exact txcert_of_ctx pf hi c (m1.trans m2) ⟨rfl, rfl⟩ (claim_free_sweep_cert pf hi h)
theorem txcert_stack {d m p : Ptr} (pf : PFrame d m p) {s1 s2 post : SvmState} (hS : MemStackOr s1 s2 (fun _ =>
    False)) (hT : TxCert s2 post d m p) : TxCert s1 post d m p := by
  obtain ⟨hF, hI, hK, hG⟩ := hT
  have vd := pf.vd
  have vm := pf.vm
  have vp := pf.vp.mono (sz1 := PortfolioHeader.size) (by decide)
  have ⟨eD, eM, eH⟩ : Dex.read s2 d = Dex.read s1 d ∧ Market.read s2 m = Market.read s1 m ∧
      PortfolioHeader.read s2 p = PortfolioHeader.read s1 p := by svm_pres_close
  have eS : TypedCommitAndSplBridge.svmActiveLegSum s2 p = TypedCommitAndSplBridge.svmActiveLegSum s1 p :=
    TypedTradeWire3.activeLockedSum_eq_of_unchanged fun j hj =>
      Leg.read_eq_of_memStackOr (pf.leg hj).vl hS (fun _ _ h => h)
  refine ⟨(hS.weaken fun _ h => h.elim).trans_same hF, ?_, ?_, ?_⟩
  · simpa only [DMId, eD, eM, eH] using hI
  · simpa only [eD, eM] using hK
  · simpa only [GSum, eH, eS] using hG
end Claim
/-- `Leg.require_market` is a pure check (lets `svm_peel` step over it). -/
private theorem pureOp_reqMkt (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩
attribute [local instance] pureOp_reqMkt
set_option hygiene false in
/-- Parse a successful three-slot handler before its kernel calls. -/
local macro "dmp_cert_prefix " H:ident : tactic =>
  `(tactic|
    (unfold $H at hRun
     obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
     dsimp only at h
     obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
     obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
     obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
     obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk hR1 hR2
     have pf : PFrame (AccountView.dataPtr (u.b.slotPtr 0)) (AccountView.dataPtr (u.b.slotPtr 1))
       (AccountView.dataPtr (u.b.slotPtr 2)) := u.pf))
/-- **Op 17**: `claimResolved` discharges `HandlerPres`. -/
theorem handleClaimResolved_cert (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ u : DMPCtx c metas signers ix w.progId,
      TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
  dmp_cert_prefix Core.TradeAndLiqOps.handleClaimResolved
  generalize hs0 : serializeTxWithCpi c metas signers ix w.progId hCpi = s0 at h
  svm_peel_all h
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hs, -⟩ := TypedKernelInvPfl.findLegLoop_pure _ _ _ _ _ _ _ rfl hFind
  subst sF
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_all h
  subst hs0
  refine ⟨u, ?_⟩
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  · svm_peel_step h
    exact claim_tail_cert pf hi _ _ h
  · obtain ⟨pay, st, hPay, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hSp := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi (k := 8)
      (by omega)
    exact txcert_stack pf (mulDiv64_step hSp hPay).2.2.2.1 (claim_tail_cert pf hi _ _ h)
theorem handleClaimResolved_pres (w : TypedWorld) : HandlerPres w .claimResolved := by
  intro c metas signers ix hCpi sPost bounds inv _ _ _ run _
  obtain ⟨u, cert⟩ := handleClaimResolved_cert w bounds run
  exact dmp_stepFacts w hCpi inv u cert .claimResolved
/-! ### Op 10 (`refreshLeg`) -/
theorem o10_txcert_refl (s : SvmState) (d m p : Ptr) : TxCert s s d m p :=
  ⟨MemStackOr.refl _ _, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun hI hC => KeepsInv.refl hI hC, id⟩
theorem o13_clock {s s' : SvmState} {r : UInt64} (hSp : StackRoom s 41) (h : Percolator.Core.Kernels.getClockSlot s =
    .ok r s') : MemStackOr s s' (fun _ => False) ∧ StackStep s s' 40 := by
  obtain ⟨-, stack, frame, -⟩ := TypedTradeWire3.getClockSlot_stepB hSp h
  exact ⟨HandlerAuto.MemBelowSpOr.to_memStackOr frame hSp.2, stack⟩
theorem o10_first {s : SvmState} {p mid r : UInt64} (hFR : FirstRes (LegMatch s p mid) 0 r) (hi : r.toNat < 8) :
    (Leg.read s (legPtrAt p r)).active ≠ 0 := by
  rcases hFR with ⟨-, -, hP, -⟩ | ⟨hM, -⟩
  · exact hP.1
  · exact absurd (hM ▸ hi) (by decide)
/-- Probe branch: `set_bankruptMark` + `set_lastRefreshSlot` on the found leg after stack-only checks. -/
theorem o10_probe_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s sM s5 post : SvmState}
    (curSlot : UInt64) (hstep : MemStackOr s sM (fun _ => False)) (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok
    () s5) (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) curSlot s5 = .ok () post) : TxCert s post d m p := by
  have f := pf.leg hi
  have c1 := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).stackOnly f hstep
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
  have c2 := c1.wL f (by decide) (by decide) (c1.rl ▸ r1) w1
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h2
  have c3 := c2.wL f (by decide) (by decide) (c2.rl ▸ r2) w2
  exact txcert_of_ctx pf hi c3 (Mild.refl _ _ _) ⟨rfl, rfl⟩ (o10_txcert_refl post d m p)
/-- `settleAndRefreshLeg` step certificate (guarded by stack room). -/
theorem o13_settle_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {curSlot : UInt64} {ab :
    Bool} {s s' : SvmState} {rr : UInt64} (hSp : StackRoom s 56) (hA : (Leg.read s (legPtrAt p i)).active ≠ 0) (h :
    settleAndRefreshLeg d m p i curSlot ab s = .ok rr s') : TxCert s s' d m p ∧ StackStep s s' 56 ∧ (Leg.read s'
    (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active := by
  obtain ⟨D', M', H', L', c, hact, hd, hst⟩ :=
    o10_core pf hi curSlot ab s s' rr rfl rfl rfl rfl hSp h
  exact ⟨⟨MemStackOr.weaken (fun x hx => TypedKernelInvPfl.wall_pflFoot pf hi hx) c.w,
    (settleAndRefreshLeg_id pf hi hSp h).1,
    settle_keeps_inv pf hi hSp h, gsum_of_delta pf hi c rfl rfl hA hact hd⟩, hst, c.rl ▸ hact⟩
/-- **Op 10**: `refreshLeg` discharges `HandlerPres`. -/
theorem handleRefreshLeg_cert (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ u : DMPCtx c metas signers ix w.progId,
      TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
  dmp_cert_prefix Core.TradeAndLiqOps.handleRefreshLeg
  svm_peel_step h
  refine ⟨u, ?_⟩
  obtain ⟨slot, sC, hClk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hR0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 96) (by omega)
  have hSt := o13_clock (hR0.mono (by omega)) hClk
  have hSp : StackRoom sC (40 + 8 + 8) := StackStep.room_after (need := 40 + 8 + 8) (k := 40) hR0 hSt.2
  refine txcert_stack pf hSt.1 ?_
  svm_peel_all h
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hs, hFR⟩ := findLegLoop_spec (h := hFind)
  subst sF
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_step h
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
    · svm_peel_step h
      rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, _, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hk
        svm_peel_all h
        exact o10_probe_cert pf hi _ hstep.2.1 ((storeU8_ok_iff _ _ _ _ _ _).mpr rfl) h
    · svm_peel_step h
      obtain ⟨rr, s4, hSet, hFree⟩ := (bind_ok_iff _ _ _ _ _).mp h
      exact (o13_settle_cert pf hi hSp (o10_first hFR hi) hSet).1.trans (o13_free_cert pf hi hFree)
theorem handleRefreshLeg_pres (w : TypedWorld) : HandlerPres w .refreshLeg := by
  intro c metas signers ix hCpi sPost bounds inv _ _ _ run _
  obtain ⟨u, cert⟩ := handleRefreshLeg_cert w bounds run
  exact dmp_stepFacts w hCpi inv u cert .refreshLeg
/-! ### Op 13 (`clearDeadLeg`) -/
theorem o13_stack_cert {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} (hS : MemStackOr s s' (fun _ => False)) :
    TxCert s s' d m p :=
  txcert_stack pf hS (o10_txcert_refl s' d m p)
theorem o13_room {s0 s : SvmState} {N need K : Nat} (hr : StackRoom s0 N) (hs : StackStep s0 s K) (h : need + K ≤ N) :
    StackRoom s need :=
  StackStep.room_after (hr.mono h) hs
/-- `closeSingleLegSide` step certificate. -/
theorem o13_close_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (sideLong : Bool) (rawB :
    UInt64) (w : Bool) {s s' : SvmState} (hSp : StackRoom s 16) (h : (if sideLong then closeSingleLegSide m
    Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w else closeSingleLegSide m Market.oiShortOff
    Market.rawBasisShortOff Market.adlShortOff rawB w) s = .ok () s') : TxCert s s' d m p ∧ StackStep s s' 16 ∧ ∀ j :
    UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  obtain ⟨hF, hst⟩ := closeSingleLegSide_frame pf sideLong rawB w hSp h
  obtain ⟨hId, unchanged, hLegs⟩ := closeSingleLegSide_id pf sideLong rawB w hSp h
  refine ⟨⟨hF.weaken (fun _ => Or.inr ∘ Or.inl), hId, ?_,
    gsum_congr (congrArg PortfolioHeader.totalLockedMm unchanged) (fun j hj => hLegs j hj ▸ ⟨rfl, rfl⟩)⟩, hst, hLegs⟩
  intro hI hC
  obtain ⟨_, c, k, _⟩ := closeSingleLegSide_preserves_inv pf hi sideLong rawB w s s' rfl rfl rfl rfl hSp hI hC h
  rwa [c.rd, c.rm]
theorem o13_sync_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) {s s' :
    SvmState} (hSp : StackRoom s 40) (hA : (Leg.read s (legPtrAt p i)).active ≠ 0) (h : syncLegMargins m p i curSlot s
    = .ok () s') : TxCert s s' d m p := by
  obtain ⟨-, hG, -⟩ := syncLegMargins_gsum pf hi curSlot hSp hA h
  obtain ⟨-, hD, hM, -, hW⟩ := TypedKernelInvPfl.syncLegMargins_preserves_lockedMm pf hi curSlot s s' hSp h
  exact ⟨hW, (syncLegMargins_id pf hi hSp h).1, fun hI hC => hD.symm ▸ hM.symm ▸ KeepsInv.refl hI hC, hG⟩
/-- The tail of `handleClearDeadLeg` after the leg is closed on its side. -/
theorem o13_tail_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) {s post :
    SvmState} (hSp : StackRoom s 40) (hA : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (h : (do
      Leg.set_side (legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p i curSlot
      freeLegIfEmpty p i : SolanaM Unit) s = .ok () post) : TxCert s post d m p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s1 from s sp sp1
  stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s1 sp sp2
  sM (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk) as s3 from s2 sp sp3
  obtain ⟨_, s4, hk4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hR : StackRoom s3 40 := by rwa [StackRoom, sp3, sp2, sp1]
  exact txcert_of_ctx pf hi c ⟨fun hI' hC' => ⟨hI', rfl, rfl, rfl, rfl, hC'⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
    ((o13_sync_cert pf hi curSlot hR (c.rl ▸ hA) hk4).trans (o13_free_cert pf hi h))
/-- Everything after the freshness block of `handleClearDeadLeg` (`rawB`, `side`, `wd` are the loaded values). -/
def o13Rest (mData fData slotIdx curSlot rawB : UInt64) (side : UInt8) (wd : Bool) : SolanaM Unit := do
  if side == SIDE_LONG then closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB wd
  else closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB wd
  Leg.set_side (legPtrAt fData slotIdx) SIDE_FLAT
  Leg.set_rawBasis (legPtrAt fData slotIdx) 0
  let _ ← Market.sub_activeLegs mData 1
  syncLegMargins mData fData slotIdx curSlot
  freeLegIfEmpty fData slotIdx
theorem o13_rest_cert {d m p : Ptr} (pf :
  PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot rawB : UInt64) (side : UInt8) (wd : Bool) {s post : SvmState}
  (hSp : StackRoom s 56) (hA : (Leg.read s (legPtrAt p i)).active ≠ 0) (h : o13Rest m p i curSlot rawB side wd s = .ok
  () post) : TxCert s post d m p := by
  unfold o13Rest at h
  rcases dmp_ifRun h with ⟨long, h⟩ | ⟨long, h⟩
  all_goals
    obtain ⟨⟨⟩, middle, close, tail⟩ := (bind_ok_iff ..).mp h
    obtain ⟨cert, stack, legs⟩ := o13_close_cert pf hi (side == SIDE_LONG) rawB wd (hSp.mono (by omega))
      (by simpa only [long, Bool.false_eq_true, ↓reduceIte] using close)
    exact cert.trans (o13_tail_cert pf hi curSlot (o13_room hSp stack (by omega)) (legs i hi ▸ hA) tail)
theorem o13_fresh_branch {d m fData input mkt pfl progId curSlot : UInt64}
    (pf : PFrame d m fData) {R : SolanaM Unit} {s post : SvmState} {c : Prop} [Decidable c] (hSp :
    StackRoom s 248)
    (h : (if c then (do
      let n ← Input.numAccounts input
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mkt
      let tc := if n > 3 then n - 3 else 0
      let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 progId
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 ts
      storeU64 freshCtx 32 tc
      checkAllLegsFreshLoop fData freshCtx curSlot 0 false
      R : SolanaM Unit) else R) s = .ok () post) :
    ∃ s3, MemStackOr s s3 (fun _ => False) ∧ StackStep s s3 248 ∧ R s3 = .ok () post := by
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · svm_symexec +split h
    all_goals
      obtain ⟨_, mid, fresh, next⟩ := (bind_ok_iff ..).mp h
      have hRoom : StackRoom _ 192 := StackStep.room_after (hSp.mono (by decide)) hstack
      have step := (TypedTradeWire3.checkAllLegsFreshLoop_stepB pf _ _ 0 false hRoom fresh).1
      have frame : MemStackOr s s₈ (fun _ => False) := by svm_frame_close
      exact ⟨mid, AgaveAuto.CpiFrame.append frame
        (TypedTradeWire3.MemBelowBoundOr.to_memStackOr hRoom.2 step.2.1),
        KernelSpecs.stackStep_mono (hstack.trans step.1) (by decide), next⟩
  · exact ⟨_, MemStackOr.refl _ _, StackStep.refl _ _, h⟩
/-- The checked active non-flat target and the existing clearing certificate. -/
theorem handleClearDeadLeg_core_spec (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (u : DMPCtx c metas signers ix w.progId) (idx : UInt64), idx.toNat < 8 ∧
      (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) idx)).active ≠ 0 ∧
      (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) idx)).side ≠ SIDE_FLAT ∧
      TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
  unfold Core.TradeAndLiqOps.handleClearDeadLeg at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk hR1 hR2
  have pf := u.pf
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (Nat.le_refl _)
  svm_peel_step h
  bdn curSlot sc hClk
  obtain ⟨hClkM, hClkS⟩ := o13_clock (hSp0.mono (by omega)) hClk
  svm_peel_step h
  bdn slotIdx sF hFind
  obtain ⟨rfl, hFR⟩ := findLegLoop_spec _ _ _ _ _ _ hFind
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  have hAct := o10_first hFR hi
  iterate 2 svm_peel_step h
  have same := Leg.read_eq_of_memStackOr (pf.leg hi).vl hClkM (fun _ _ h => h)
  have active : (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) slotIdx)).active ≠ 0 := by
    intro zero
    apply hAct
    change (Leg.read sF (legPtrAt (u.b.dataPtr 2) slotIdx)).active = 0
    rw [same]
    exact zero
  have side : (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) slotIdx)).side ≠ SIDE_FLAT := by
    intro flat
    apply hg.1
    change (Leg.read sF (legPtrAt (u.b.dataPtr 2) slotIdx)).side = SIDE_FLAT
    rw [same]
    exact flat
  bdn sf s2 hSettle
  obtain ⟨c2, hS2, hAct2⟩ := o13_settle_cert pf hi (o13_room hSp0 hClkS (by omega)) hAct hSettle
  obtain ⟨s3, hm3, hst3, hRest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO) (mkt := u.b.slotPtr 1)
    (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr) (fData := AccountView.dataPtr (u.b.slotPtr 2))
    (curSlot := curSlot) (o13_room hSp0 (hClkS.trans hS2) (by omega)) h
  have cert := ((o13_stack_cert pf hClkM).trans (c2.trans ((o13_stack_cert pf hm3).trans
    (o13_rest_cert pf hi curSlot _ _ _ (o13_room hSp0 ((hClkS.trans hS2).trans hst3) (by omega))
      (by rwa [Leg.read_eq_of_memStackOr (pf.leg hi).vl hm3 (fun _ _ h => h), hAct2]) hRest))))
  exact ⟨u, slotIdx, hi, active, side, cert⟩

theorem handleClearDeadLeg_pres (w : TypedWorld) : HandlerPres w .clearDeadLeg := by
  intro c metas signers ix hCpi sPost hB hInv _ _ _ hRun _
  obtain ⟨u, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w hB hRun
  exact dmp_stepFacts w hCpi hInv u cert .clearDeadLeg

/-! Exact credit deltas for the three-slot handlers. -/
/-- Exact credit balance of a typed DEX and portfolio pair. -/
def CreditDelta (s t : SvmState) (d p : Ptr) : Prop :=
  (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
    (Dex.read s d).totalCapital.toNat =
  (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
    (Dex.read t d).totalCapital.toNat

theorem CreditDelta.trans {s u t : SvmState} {d p : Ptr}
    (a : CreditDelta s u d p) (b : CreditDelta u t d p) : CreditDelta s t d p := by
  unfold CreditDelta at *
  omega

theorem sync_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {slot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (run : syncLegMargins m p i slot s = .ok () t) : CreditDelta s t d p := by
  have credit := (syncLegMargins_sums pf hi slot s t room run).2.2.2.1
  have dex := (TypedKernelInvPfl.syncLegMargins_preserves_lockedMm pf hi slot s t room run).2.1
  unfold CreditDelta
  rw [dex]
  omega

open Lean Meta Elab Tactic in
elab "unlet_run " h:ident : tactic => withMainContext do
  let before ← instantiateMVars (← inferType (mkFVar (← getFVarId h)))
  evalTactic (← `(tactic| dsimp only at $h:ident))
  withMainContext do
    let after ← instantiateMVars (← inferType (mkFVar (← getFVarId h)))
    if before == after then throwError "unchanged run"


theorem fronted_credit {d m p lp : Ptr} (f : Frame d m p lp) {s t : SvmState}
    (pos pool total avail ret : UInt64)
    (h : realizeFrontedPnl d m p pos pool total avail s = .ok ret t) : CreditDelta s t d p := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  unfold realizeFrontedPnl at h
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    fin
    unfold CreditDelta
    rw [c.rd, c.rh]
    u64_arith

theorem winner_credit {d m p lp : Ptr} (f : Frame d m p lp) {s t : SvmState}
    {pos ret : UInt64} (room : StackRoom s 8)
    (h : realizeWinnerPnl d m p pos s = .ok ret t) : CreditDelta s t d p := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  unfold realizeWinnerPnl at h
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals first
  | (fin
     unfold CreditDelta
     rw [c.rd, c.rh]
     u64_arith)
  | (have next := fronted_credit f _ _ _ _ _ h
     unfold CreditDelta at next ⊢
     rw [c.rd, c.rh] at next
     exact next)
  | (bdn cap s1 hm
     have step := mulDiv64_step room hm
     have c := c.stackOnly f step.2.2.2.1
     repeat' (first | ctx_peel_step h | unlet_run h | split at h)
     all_goals
       have next := fronted_credit f _ _ _ _ _ h
       unfold CreditDelta at next ⊢
       rw [c.rd, c.rh] at next
       exact next)

theorem tail_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot pp r0 rr : UInt64)
    (h : tailK d m p i slot pp r0 s = .ok rr t) (room : StackRoom s 48) : CreditDelta s t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold tailK at h
  bdn v mid hw
  have balance := winner_credit f (room.mono (by decide)) hw
  obtain ⟨D, M, H, c1, _, _, _, _⟩ := winner_norm
    (realizeWinnerPnl_spec f pp v s mid c.rd c.rm c.rh c.rl (room.mono (by decide)) hw)
  have c := c.trans c1
  have step := (TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i true).2
    pp s mid v (room.mono (by decide)) hw
  setL Leg.read_after_set_posPnl
  bdn v2 last hs
  have next := sync_credit pf hi (StackStep.room_after room (StackStep.of_sp step (storeU64_sp hk))) hs
  fin
  unfold CreditDelta at next balance ⊢
  rw [c.rd, c.rh] at next
  rw [c1.rd, c1.rh] at balance
  omega

theorem firewall_credit {d m p lp : Ptr} (f : Frame d m p lp)
    {s0 s t : SvmState} {D M H L} (c : Ctx s0 s d m p lp D M H L)
    {pp loss : UInt64} {ab : Bool} {ret : UInt64 × UInt64}
    (backed : H.capital.toNat + H.totalLockedMm.toNat ≤ D.totalCapital.toNat)
    (locked : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (h : settleFirewallLoss d m p lp pp loss ab s = .ok ret t) : CreditDelta s t d p := by
  obtain ⟨_, _, _, _, DX, MX, HX, LX, out, hH, _, hD, _, _, _, _, _, _, _⟩ :=
    settleFirewallLoss_spec f pp loss ab s t ret c.rd c.rm c.rh c.rl h
  have freeBound := ld_le (loss - minU loss pp) H.capital
  have lockBound := ld_le (loss - minU loss pp - minU (loss - minU loss pp) H.capital) L.lockedMm
  unfold CreditDelta
  rw [c.rd, c.rh, out.rd, out.rh, hH, hD]
  dsimp only
  u64_arith


theorem fin_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot k pp r0 rr : UInt64)
    (h : finK d m p i slot k pp r0 s = .ok rr t) (room : StackRoom s 48) : CreditDelta s t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold finK at h
  setL Leg.read_after_set_entryK
  have next := tail_credit pf hi slot pp r0 rr h (StackRoom.of_sp_eq room (storeU64_sp hk))
  unfold CreditDelta at next ⊢
  rwa [c.rd, c.rh] at next

theorem gain_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot k pp gain rr : UInt64) (room : StackRoom s 48)
    (h : (creditSatGain m pp gain >>= fun pn => finK d m p i slot k pn 0) s = .ok rr t) :
    CreditDelta s t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  bdn pn mid hg
  obtain ⟨_, spEq, _, cg⟩ := creditSatGain_spec f pp gain pn s mid c.rd c.rm c.rh c.rl hg
  have next := fin_credit pf hi slot k pn 0 rr h (StackRoom.of_sp_eq room spEq)
  unfold CreditDelta at next ⊢
  rwa [cg.rd, cg.rh] at next

def lossTail (d m p i slot k : Ptr) (ret : UInt64 × UInt64) : SolanaM UInt64 := do
  if ret.2 > 0 then
    if (← Market.get_status m) == STATUS_ACTIVE && (← Market.get_buffer m) == 0 then
      Market.set_status m STATUS_WINDDOWN
  finK d m p i slot k ret.1 ret.2

theorem loss_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot k pp loss rr : UInt64) (ab : Bool) (room : StackRoom s 48)
    (backed : (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat ≤
      (Dex.read s d).totalCapital.toNat)
    (locked : (Leg.read s (legPtrAt p i)).lockedMm.toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat)
    (h : (settleFirewallLoss d m p (legPtrAt p i) pp loss ab >>= lossTail d m p i slot k) s =
      .ok rr t) : CreditDelta s t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  bdn ret mid hl
  have balance := firewall_credit f c backed locked hl
  obtain ⟨_, _, _, _, D, M, H, L, cl, _, _, _, _, _, _, _, _, _, _⟩ :=
    settleFirewallLoss_spec f pp loss ab s mid ret c.rd c.rm c.rh c.rl hl
  unfold CreditDelta at balance
  rw [cl.rd, cl.rh] at balance
  have c := c.trans cl
  have sr : StackRoom mid 48 := StackRoom.of_sp_eq room
    ((TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab).1 _ _ _ _ _ hl)
  unfold lossTail at h
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    have next := fin_credit pf hi slot k ret.1 ret.2 rr h (by
      first | exact sr | exact StackRoom.of_sp_eq sr (storeU8_sp hk))
    unfold CreditDelta at next ⊢
    rw [c.rd, c.rh] at next
    omega

theorem settle_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} {slot rr : UInt64} {ab : Bool} (room : StackRoom s 56)
    (backed : (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat ≤
      (Dex.read s d).totalCapital.toNat)
    (locked : (Leg.read s (legPtrAt p i)).lockedMm.toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat)
    (h : settleAndRefreshLeg d m p i slot ab s = .ok rr t) : CreditDelta s t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold settleAndRefreshLeg at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize kEq : s.readU64 (m + if (Leg.read s (legPtrAt p i)).side == SIDE_LONG then
      Market.kLongOff else Market.kShortOff) = k at h
    split at h
    · bdn gain mid hm
      have step := (mulDiv64Sat_spec (by decide) (room.mono (by decide)) hm).2
      have c := c.stackOnly f step.2.1
      have next := gain_credit pf hi slot k _ gain rr (StackStep.room_after room step.1) h
      unfold CreditDelta at next ⊢
      rwa [c.rd, c.rh] at next
    · split at h
      · bdn loss mid hm
        have step := (mulDiv64CeilSat_spec (by decide) (room.mono (by decide)) hm).2
        have c := c.stackOnly f step.2.1
        have next := loss_credit pf hi slot k _ loss rr ab (StackStep.room_after room step.1)
          (by rwa [c.rd, c.rh]) (by rwa [c.rl, c.rh]) h
        unfold CreditDelta at next ⊢
        rwa [c.rd, c.rh] at next
      · exact fin_credit pf hi slot k _ 0 rr h (room.mono (by decide))
  · exact tail_credit pf hi slot _ 0 rr h (room.mono (by decide))

theorem CreditDelta.of_reads {s t : SvmState} {d p : Ptr}
    (hd : Dex.read t d = Dex.read s d) (hp : PortfolioHeader.read t p = PortfolioHeader.read s p) :
    CreditDelta s t d p := by simp only [CreditDelta, hd, hp]
theorem stack_credit {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (mem : MemStackOr s t (fun _ => False)) : CreditDelta s t d p :=
  .of_reads (Dex.read_eq_of_memStackOr pf.vd mem (fun _ _ => id))
    (PortfolioHeader.read_eq_of_memStackOr (pf.leg (i := 0) (by decide)).vp mem (fun _ _ => id))
theorem free_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (h : freeLegIfEmpty p i s = .ok () t) : CreditDelta s t d p := by
  obtain ⟨_, _, _, _, hp, hd, _⟩ := freeLegIfEmpty_spec pf i hi s t h
  exact .of_reads hd hp

theorem sweep_capital_eq {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (h : sweepResolvedDust d m s = .ok () t) :
    (Dex.read t d).totalCapital = (Dex.read s d).totalCapital := by
  let f := pf.leg (i := 0) (by decide)
  have c : Ctx s s d m p (legPtrAt p 0) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  unfold sweepResolvedDust at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize tailEq : (Market.get_status m >>= _) = tail at h
    have finish {st : SvmState} {DX : Dex} {MX : Market}
        (c : Ctx s st d m p (legPtrAt p 0) DX MX (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)))
        (eq : DX.totalCapital = (Dex.read s d).totalCapital) (h : tail st = .ok () t) :
        (Dex.read t d).totalCapital = (Dex.read s d).totalCapital := by
      rw [← tailEq] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        fin
        rw [c.rd]
        exact eq
    repeat' (first | ctx_peel_step h | split at h)
    all_goals exact finish c rfl h
  · fin
    rw [c.rd]

theorem sweep_credit {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (h : sweepResolvedDust d m s = .ok () t) : CreditDelta s t d p := by
  unfold CreditDelta
  rw [sweep_capital_eq pf h, (sweepResolvedDust_id pf h).2.1]

theorem claim_tail_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (pay pp : UInt64)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () t) : CreditDelta s t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    bdn result mid hf
    have next := (free_credit pf hi hf).trans (sweep_credit pf h)
    unfold CreditDelta at next ⊢
    rw [c.rd, c.rh] at next
    u64_arith

theorem probe_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s sM s5 t : SvmState} (slot : UInt64) (mem : MemStackOr s sM (fun _ => False))
    (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok () s5)
    (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) slot s5 = .ok () t) : CreditDelta s t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).stackOnly f mem
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h2
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r2) w2
  unfold CreditDelta
  rw [c.rd, c.rh]

theorem close_credit {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (long : Bool) (raw : UInt64) (wd : Bool) (room : StackRoom s 16)
    (h : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw wd
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) s =
      .ok () t) : CreditDelta s t d p := by
  have run : closeSingleLegSide m (InvMkt.sOi long) (InvMkt.sRaw long) (InvMkt.sAdl long) raw wd s =
      .ok () t := by
    cases long
    all_goals exact h
  obtain ⟨_, _, _, _, writes, _⟩ := InvMkt.closeSide_effect long pf.vm room run
  exact .of_reads (Dex.read_eq_of_structMemWrites pf.vd pf.vm Market.fieldSpans_fit pf.dm writes)
    (closeSingleLegSide_id pf long raw wd room h).2.1

theorem clear_tail_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot : UInt64) (room : StackRoom s 40)
    (h : (do
      Leg.set_side (legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p i slot
      freeLegIfEmpty p i : SolanaM Unit) s = .ok () t) : CreditDelta s t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s1 from s sp sp1
  stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s1 sp sp2
  sM (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk) as s3 from s2 sp sp3
  bdn result mid hs
  have sr : StackRoom s3 40 := by rwa [StackRoom, sp3, sp2, sp1]
  have next := (sync_credit pf hi sr hs).trans (free_credit pf hi h)
  unfold CreditDelta at next ⊢
  rwa [c.rd, c.rh] at next

theorem clear_rest_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot raw : UInt64) (side : UInt8) (wd : Bool) (room : StackRoom s 56)
    (h : o13Rest m p i slot raw side wd s = .ok () t) : CreditDelta s t d p := by
  unfold o13Rest at h
  rcases dmp_ifRun h with ⟨long, h⟩ | ⟨long, h⟩
  all_goals
    obtain ⟨⟨⟩, mid, close, tail⟩ := (bind_ok_iff ..).mp h
    have run := (by simpa only [long, Bool.false_eq_true, ↓reduceIte] using close :
      (if side == SIDE_LONG then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
        Market.adlLongOff raw wd else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
        Market.adlShortOff raw wd) s = .ok () mid)
    exact (close_credit pf (side == SIDE_LONG) raw wd (room.mono (by decide)) run).trans
      (clear_tail_credit pf hi slot
        (StackStep.room_after room (closeSingleLegSide_frame pf (side == SIDE_LONG) raw wd
          (room.mono (by decide)) run).2) tail)

end Percolator.Verify.TypedTradeWire1
