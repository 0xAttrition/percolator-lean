import LeanSVM
import LeanSVM.Verify.TxCommitFrame
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.WireAuto
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedKernelInvPfl
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Verify.TypedTradeWire3

/-!
# TypedTradeWire1 -- `HandlerPres` for `claimResolved` (Op 17), `clearDeadLeg` (Op 13), `refreshLeg` (Op 10)

Discharges `HandlerPres w .claimResolved / .clearDeadLeg / .refreshLeg` for every `TypedWorld w`
(`handleClaimResolved_pres`, `handleClearDeadLeg_pres`, `handleRefreshLeg_pres`).

Contents:
* value-free identity machinery (`DMId`, byte-closure `IdK` instances 2/1/3): `*_id` lemmas for
  `settleAndRefreshLeg`, `syncLegMargins`, `freeLegIfEmpty`, `closeSingleLegSide`, `sweepResolvedDust`,
  and value-free write footprints (`sweepResolvedDust_frame`, `closeSingleLegSide_frame`,
  `settleAndRefreshLeg_frame`);
* guarded active-leg locked-MM transport (`GSum`, delta-form kit, `settleAndRefreshLeg_wire*`);
* the shared three-slot wiring: `DMPCtx`/`dmp_prefix` (handler prefix), `TxCert` (step certificate) and
  `dmp_stepFacts` (certificate => `StepFacts` of the committed chain);
* the three per-op certificates and headline theorems.

Every handler here performs zero CPIs and never touches the vault token account.
-/

namespace Percolator.Verify.TypedTradeWire1

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs

/-- `magic` / `dex`-key identity of the three typed records between two states. -/
def DMId (s s' : SvmState) (d m p : Ptr) : Prop :=
  (Dex.read s' d).magic = (Dex.read s d).magic ∧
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

theorem stackStep_zero {s s' : SvmState} (e : s'.stackSp = s.stackSp) : StackStep s s' 0 :=
  StackStep.of_sp (StackStep.refl s 0) e

private theorem stackStep_mono {s1 s2 : SvmState} {k1 k2 : Nat}
    (h : StackStep s1 s2 k1) (hle : k1 ≤ k2) : StackStep s1 s2 k2 :=
  ⟨Nat.le_trans (Nat.sub_le_sub_left hle _) h.1, h.2⟩

theorem IdK.mono {α : Type} {Q : SvmState → SvmState → Prop} {k k' : Nat} {m : SolanaM α}
    (h : IdK Q k m) (hle : k ≤ k') : IdK Q k' m := by
  unfold IdK at *
  intro s a s' hr hok
  obtain ⟨⟨h1, h2⟩, hq⟩ := h s a s' (fun hk => (hr (by omega)).mono hle) hok
  exact ⟨⟨by omega, h2⟩, hq⟩

theorem IdK.bind' {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {α β : Type}
    {k1 k2 : Nat} {m : SolanaM α} {f : α → SolanaM β}
    (hm : IdK Q k1 m) (hf : ∀ a, IdK Q k2 (f a)) : IdK Q (k1 + k2) (m >>= f) := by
  unfold IdK at *
  intro s b s' hr hok
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨st1, q1⟩ := hm s a s1 (fun hk => (hr (by omega)).mono (by omega)) h1
  obtain ⟨st2, q2⟩ := hf a s1 b s' (fun hk => StackStep.room_after
    (need := k2) (k := k1) ((hr (by omega)).mono (by omega)) st1) h2
  obtain ⟨t1, t2⟩ := st1.trans st2
  exact ⟨⟨t1, t2⟩, c.trans q1 q2⟩

theorem IdK.ite' {α : Type} {Q : SvmState → SvmState → Prop} {k1 k2 : Nat} {p : Prop} [Decidable p]
    {m n : SolanaM α} (hm : IdK Q k1 m) (hn : IdK Q k2 n) :
    IdK Q (max k1 k2) (if p then m else n) := by
  split
  · exact hm.mono (by omega)
  · exact hn.mono (by omega)

theorem IdK.of_pure {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {α : Type}
    {m : SolanaM α} (hp : PureM m) : IdK Q 0 m := by
  unfold IdK
  intro s a s' _ hok
  obtain rfl := hp s a s' hok
  exact ⟨stackStep_zero rfl, c.ofMem fun _ _ => rfl⟩

theorem IdK.store64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {b o v : UInt64}
    (hnw : (b + o).toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, inSpan (b + o) 8 x → ¬ R x) :
    IdK Q 0 (storeU64 b o v) := by
  unfold IdK
  intro s a s' _ hok
  obtain rfl := (storeU64_ok_iff _ _ _ _ _ _).mp hok
  exact ⟨stackStep_zero (by simp), c.ofMem fun x hx => mem_writeU64_outside_span _ _ _ _ hnw (hd x · hx)⟩

theorem IdK.store8 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {b o : UInt64} {v : UInt8}
    (hd : ∀ x, inSpan (b + o) 1 x → ¬ R x) : IdK Q 0 (storeU8 b o v) := by
  unfold IdK
  intro s a s' _ hok
  obtain rfl := (storeU8_ok_iff _ _ _ _ _ _).mp hok
  exact ⟨stackStep_zero (by simp), c.ofMem fun x hx => mem_writeU8_outside _ _ _ _ (hd x · hx)⟩

theorem IdK.add64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {b o d e : UInt64}
    (hnw : (b + o).toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, inSpan (b + o) 8 x → ¬ R x) :
    IdK Q 0 (addU64AtErr b o d e) := by
  unfold IdK
  intro s a s' _ hok
  obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff _ _ _ _ _ _ _).mp hok
  exact ⟨stackStep_zero (by simp), c.ofMem fun x hx => mem_writeU64_outside_span _ _ _ _ hnw (hd x · hx)⟩

theorem IdK.sub64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {b o d e : UInt64}
    (hnw : (b + o).toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, inSpan (b + o) 8 x → ¬ R x) :
    IdK Q 0 (subU64At b o d e) := by
  unfold IdK
  intro s a s' _ hok
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff _ _ _ _ _ _ _).mp hok
  exact ⟨stackStep_zero (by simp), c.ofMem fun x hx => mem_writeU64_outside_span _ _ _ _ hnw (hd x · hx)⟩

theorem IdK.mulDiv64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) (a b d : UInt64) :
    IdK Q 8 (Math.mulDiv64 a b d) := by
  unfold IdK
  intro s q s' hr hok
  obtain ⟨-, -, -, -, hst, hmem, -, -⟩ := mulDiv64_full_spec a b d q s s' (hr (by omega)) hok
  exact ⟨hst, c.ofMem fun x hx => hmem x (Nat.not_lt.mpr (c.nstack x hx))⟩

theorem IdK.mulDiv64Ceil {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) (a b d : UInt64) :
    IdK Q 8 (Math.mulDiv64Ceil a b d) := by
  unfold IdK
  intro s q s' hr hok
  obtain ⟨-, -, -, -, -, hst, hmem, -, -⟩ := mulDiv64Ceil_full_spec a b d q s s' (hr (by omega)) hok
  exact ⟨hst, c.ofMem fun x hx => hmem x (Nat.not_lt.mpr (c.nstack x hx))⟩

theorem pure_pubkeyIsZero (p : Ptr) : PureM (pubkeyIsZero p) :=
  fun _ _ _ h => Percolator.Core.Kernels.Specs.InvMkt.sw_pubkeyIsZero_state h

/-! ### Identity byte spans -/

/-- Byte-level identity read lemmas. -/
theorem rd32_eq {s s' : SvmState} {q : Ptr} (hnw : q.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ x, inSpan q 4 x → s'.mem x = s.mem x) : s'.readU32 q = s.readU32 q :=
  readU32_eq_of_mem_agree hnw h

theorem rdPk_eq {s s' : SvmState} {q : Ptr} (hnw : q.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ x, inSpan q 32 x → s'.mem x = s.mem x) : readPubkey s' q = readPubkey s q :=
  readPubkey_eq_of_mem_agree hnw h

theorem rd8_eq {s s' : SvmState} {q : Ptr}
    (h : ∀ x, inSpan q 1 x → s'.mem x = s.mem x) : s'.readU8 q = s.readU8 q :=
  readU8_eq_of_mem_agree h

/-- `DMId` from byte equality on the five identity spans. -/
theorem DMId.of_bytes {d m p : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (vp : SpanValid p PortfolioHeader.size) {s s' : SvmState}
    (h1 : ∀ x, inSpan (d + Dex.magicOff) 4 x → s'.mem x = s.mem x)
    (h2 : ∀ x, inSpan (m + Market.magicOff) 4 x → s'.mem x = s.mem x)
    (h3 : ∀ x, inSpan (m + Market.dexOff) 32 x → s'.mem x = s.mem x)
    (h4 : ∀ x, inSpan (p + PortfolioHeader.magicOff) 4 x → s'.mem x = s.mem x)
    (h5 : ∀ x, inSpan (p + PortfolioHeader.dexOff) 32 x → s'.mem x = s.mem x) : DMId s s' d m p :=
  ⟨rd32_eq (vd.field_noWrap (off := Dex.magicOff) (w := 4) (by decide)).2.1 h1,
   rd32_eq (vm.field_noWrap (off := Market.magicOff) (w := 4) (by decide)).2.1 h2,
   rdPk_eq (vm.field_noWrap (off := Market.dexOff) (w := 32) (by decide)).2.1 h3,
   rd32_eq (vp.field_noWrap (off := PortfolioHeader.magicOff) (w := 4) (by decide)).2.1 h4,
   rdPk_eq (vp.field_noWrap (off := PortfolioHeader.dexOff) (w := 32) (by decide)).2.1 h5⟩

theorem DMId.trans {s1 s2 s3 : SvmState} {d m p : Ptr} (h : DMId s1 s2 d m p) (h' : DMId s2 s3 d m p) :
    DMId s1 s3 d m p :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.trans h.2.2.2.2⟩

theorem inSpan_nat {b sz off w x : UInt64} (hv : SpanValid b sz) (hfit : off.toNat + w.toNat ≤ sz.toNat) :
    inSpan (b + off) w x ↔ (b.toNat + off.toNat ≤ x.toNat ∧ x.toNat < b.toNat + off.toNat + w.toNat) := by
  rw [inSpan, (hv.field_noWrap hfit).1]

/-- A fitting field whose `Nat` span avoids `R` is a safe write target. -/
private theorem safe_of {R : Ptr → Prop} {b sz o w : UInt64} (hv : SpanValid b sz)
    (hfit : o.toNat + w.toNat ≤ sz.toNat)
    (hR : ∀ x, b.toNat + o.toNat ≤ x.toNat → x.toNat < b.toNat + o.toNat + w.toNat → ¬ R x) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ R x :=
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

theorem R2.nat {d m p : Ptr} (pf : PFrame d m p) {x : Ptr} (h : R2 d m p x) :
    (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 976) ∨ (d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 4) ∨
    (m.toNat ≤ x.toNat ∧ x.toNat < m.toNat + 4) ∨ (m.toNat + 16 ≤ x.toNat ∧ x.toNat < m.toNat + 16 + 32) := by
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

theorem safe2D {d m p : Ptr} (pf : PFrame d m p) (o w : UInt64)
    (h : 4 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 136) :
    (d + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (d + o) w x → ¬ R2 d m p x := by
  have := And.intro pf.dm (And.intro pf.dp (And.intro c_dex (And.intro c_mkt c_pfl)))
  unfold spansDisjoint at this
  exact safe_of pf.vd h.2 fun x _ _ hR => absurd (R2.nat pf hR) (by omega)

theorem safe2M {d m p : Ptr} (pf : PFrame d m p) (o w : UInt64)
    (h : 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 16 ∨ 48 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 464) :
    (m + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (m + o) w x → ¬ R2 d m p x := by
  have := And.intro pf.dm (And.intro pf.mp (And.intro c_dex (And.intro c_mkt c_pfl)))
  unfold spansDisjoint at this
  exact safe_of pf.vm h.2.2 fun x _ _ hR => absurd (R2.nat pf hR) (by omega)

/-- Single side-condition predicate for the `Dex`/`Market` kernels. -/
def Sf2 (d m b o w : UInt64) : Prop :=
  (b = d ∧ 4 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 136) ∨
  (b = m ∧ 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 16 ∨ 48 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 464)

theorem safe2 {d m p b : Ptr} (pf : PFrame d m p) {o w : UInt64} (h : Sf2 d m b o w) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ R2 d m p x := by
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

theorem IdK.store64_2 {d m p b o v : UInt64} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p))
    (h : Sf2 d m b o 8) : IdK (Q2 d m p) 0 (storeU64 b o v) := IdK.store64 c (safe2 pf h).1 (safe2 pf h).2

theorem IdK.add64_2 {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p))
    (h : Sf2 d m b o 8) : IdK (Q2 d m p) 0 (addU64AtErr b o dd e) := IdK.add64 c (safe2 pf h).1 (safe2 pf h).2

theorem IdK.sub64_2 {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p))
    (h : Sf2 d m b o 8) : IdK (Q2 d m p) 0 (subU64At b o dd e) := IdK.sub64 c (safe2 pf h).1 (safe2 pf h).2

theorem IdK.store8_2 {d m p b o : UInt64} {v : UInt8} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p))
    (h : Sf2 d m b o 1) : IdK (Q2 d m p) 0 (storeU8 b o v) := IdK.store8 c (safe2 pf h).2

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
  | (with_reducible apply IdK.store64_2 pf c <;> sf2)
  | (with_reducible apply IdK.add64_2 pf c <;> sf2)
  | (with_reducible apply IdK.sub64_2 pf c <;> sf2)
  | (with_reducible apply IdK.store8_2 pf c <;> sf2)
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

theorem IdK.run {α : Type} {Q : SvmState → SvmState → Prop} {k : Nat} {m : SolanaM α} (h : IdK Q k m)
    {s : SvmState} {a : α} {s' : SvmState} (hr : 0 < k → StackRoom s k) (hok : m s = .ok a s') :
    StackStep s s' k ∧ Q s s' := by
  unfold IdK at h
  exact h s a s' hr hok

/-- A byte region inside the portfolio account yields equality of every leg read. -/
theorem legs_eq_of_pflBytes {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (h : ∀ x, inSpan p PflOff.size x → s'.mem x = s.mem x) :
    ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  intro j hj
  have := And.intro (legPtrAt_toNat pf hj) (And.intro c_pfl c_leg)
  refine Leg.read_eq_of_mem_agree (pf.leg hj).vl (fun x hx => (h x ?_).symm)
  unfold inSpan at hx ⊢
  omega

theorem DMId.of_pflBytes {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (h : Q2 d m p s s') : DMId s s' d m p :=
  DMId.of_bytes pf.vd pf.vm (pf.vp.mono (by decide)) (fun x hx => h x (Or.inr (Or.inl hx)))
    (fun x hx => h x (Or.inr (Or.inr (Or.inl hx)))) (fun x hx => h x (Or.inr (Or.inr (Or.inr hx))))
    (fun x hx => h x (Or.inl (pf.vp.inSpan_sub (off := PortfolioHeader.magicOff) (w := 4) (by decide) hx)))
    (fun x hx => h x (Or.inl (pf.vp.inSpan_sub (off := PortfolioHeader.dexOff) (w := 32) (by decide) hx)))

/-- **3.** `sweepResolvedDust` never writes the identity fields nor the portfolio account. -/
theorem sweepResolvedDust_id {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (h : sweepResolvedDust d m s = .ok () s') :
    DMId s s' d m p ∧
      ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  have q := (sweep_idk pf).run (fun hk => absurd hk (by omega)) h
  exact ⟨DMId.of_pflBytes pf q.2, legs_eq_of_pflBytes pf fun x hx => q.2 x (Or.inl hx)⟩

/-- **5.** `freeLegIfEmpty` leaves the `Dex`, `Market` and portfolio header records untouched. -/
theorem freeLegIfEmpty_id {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} (h : freeLegIfEmpty p i s = .ok () s') : DMId s s' d m p := by
  obtain ⟨-, -, hD, hM, hH, -⟩ := TypedKernelInvPfl.freeLegIfEmpty_preserves_lockedMm pf hi s s' h
  exact ⟨by rw [hD], by rw [hM], by rw [hM], by rw [hH], by rw [hH]⟩

/-- **4.** `syncLegMargins` leaves the identity fields and the leg's `active` flag untouched. -/
theorem syncLegMargins_id {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {curSlot : UInt64} {s s' : SvmState} (hSp : StackRoom s 40)
    (h : syncLegMargins m p i curSlot s = .ok () s') :
    DMId s s' d m p ∧ (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active := by
  obtain ⟨_, _, -, -, c, -⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  exact ⟨⟨by rw [c.rd], by rw [c.rm], by rw [c.rm], by rw [c.rh], by rw [c.rh]⟩, by rw [c.rl]⟩

theorem close_idk_long {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) :
    IdK (Q2 d m p) 16 (closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w) := by
  idk (cl2 pf) closeSingleLegSide deriveAdlU64 => ik2

theorem close_idk_short {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) :
    IdK (Q2 d m p) 16
      (closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) := by
  idk (cl2 pf) closeSingleLegSide deriveAdlU64 => ik2

/-- **2.** `closeSingleLegSide` (either side) only writes `Market` size/ADL fields. -/
theorem closeSingleLegSide_id {d m p : Ptr} (pf : PFrame d m p) (sideLong : Bool) (rawB : UInt64) (w : Bool)
    {s s' : SvmState} (hSp : StackRoom s 16)
    (h : (if sideLong then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w
          else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) s
        = .ok () s') :
    DMId s s' d m p ∧
      ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  have q : Q2 d m p s s' := by
    cases sideLong
    · exact ((close_idk_short pf rawB w).run (fun _ => hSp) h).2
    · exact ((close_idk_long pf rawB w).run (fun _ => hSp) h).2
  exact ⟨DMId.of_pflBytes pf q, legs_eq_of_pflBytes pf fun x hx => q x (Or.inl hx)⟩

/-! ### Instance 1: the `Dex` + `Market` + portfolio-header + one-leg kernels -/

def R1 (d m p lp : Ptr) (x : Ptr) : Prop :=
  inSpan (d + Dex.magicOff) 4 x ∨ inSpan (m + Market.magicOff) 4 x ∨ inSpan (m + Market.dexOff) 32 x ∨
  inSpan (p + PortfolioHeader.magicOff) 4 x ∨ inSpan (p + PortfolioHeader.dexOff) 32 x ∨
  inSpan (lp + Leg.activeOff) 1 x

def Q1 (d m p lp : Ptr) (s s' : SvmState) : Prop :=
  DMId s s' d m p ∧ (Leg.read s' lp).active = (Leg.read s lp).active

theorem R1.nat {d m p lp : Ptr} (f : Frame d m p lp) {x : Ptr} (h : R1 d m p lp x) :
    (d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 4) ∨ (m.toNat ≤ x.toNat ∧ x.toNat < m.toNat + 4) ∨
    (m.toNat + 16 ≤ x.toNat ∧ x.toNat < m.toNat + 16 + 32) ∨ (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 4) ∨
    (p.toNat + 24 ≤ x.toNat ∧ x.toNat < p.toNat + 24 + 32) ∨ (lp.toNat ≤ x.toNat ∧ x.toNat < lp.toNat + 1) := by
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
    rd8_eq (q := lp + Leg.activeOff) fun x hx => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))⟩
  trans h1 h2 := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  nstack x hx := by
    have := And.intro (R1.nat f hx) (And.intro f.vd.1 (And.intro f.vm.1 (And.intro f.vp.1 f.vl.1)))
    omega

/-- Side condition: field `[o, o+w)` at base `b` lies in a mutable part of one of the four structs. -/
def Sf1 (d m p lp b o w : UInt64) : Prop :=
  (b = d ∧ 4 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 136) ∨
  (b = m ∧ 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 16 ∨ 48 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 464) ∨
  (b = p ∧ 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 24 ∨ 56 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 144) ∨
  (b = lp ∧ 1 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 104)

theorem safe1 {d m p lp b : Ptr} (f : Frame d m p lp) {o w : UInt64} (h : Sf1 d m p lp b o w) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ R1 d m p lp x := by
  have := And.intro f.dm (And.intro f.dp (And.intro f.dl (And.intro f.mp (And.intro f.ml f.pl))))
  have := And.intro c_dex (And.intro c_mkt (And.intro c_hdr c_leg))
  unfold spansDisjoint at *
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact safe_of f.vd h.2 fun x _ _ hR => absurd (R1.nat f hR) (by omega)
  · exact safe_of f.vm h.2.2 fun x _ _ hR => absurd (R1.nat f hR) (by omega)
  · exact safe_of f.vp h.2.2 fun x _ _ hR => absurd (R1.nat f hR) (by omega)
  · exact safe_of f.vl h.2 fun x _ _ hR => absurd (R1.nat f hR) (by omega)

theorem IdK.store64_1 {d m p lp b o v : UInt64} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp))
    (h : Sf1 d m p lp b o 8) : IdK (Q1 d m p lp) 0 (storeU64 b o v) := IdK.store64 c (safe1 f h).1 (safe1 f h).2

theorem IdK.add64_1 {d m p lp b o dd e : UInt64} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp))
    (h : Sf1 d m p lp b o 8) : IdK (Q1 d m p lp) 0 (addU64AtErr b o dd e) :=
  IdK.add64 c (safe1 f h).1 (safe1 f h).2

theorem IdK.sub64_1 {d m p lp b o dd e : UInt64} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp))
    (h : Sf1 d m p lp b o 8) : IdK (Q1 d m p lp) 0 (subU64At b o dd e) := IdK.sub64 c (safe1 f h).1 (safe1 f h).2

theorem IdK.store8_1 {d m p lp b o : UInt64} {v : UInt8} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp))
    (h : Sf1 d m p lp b o 1) : IdK (Q1 d m p lp) 0 (storeU8 b o v) := IdK.store8 c (safe1 f h).2

macro "sf1" : tactic => `(tactic| (
    unfold Sf1
    first
      | exact Or.inl ⟨rfl, by decide⟩ | exact Or.inr (Or.inl ⟨rfl, by decide⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)) | exact Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))))

set_option hygiene false in
macro "ik1s" : tactic => `(tactic| first
  | with_reducible exact tail_idk pf hi _ _ _
  | (with_reducible apply IdK.store64_1 f c <;> sf1)
  | (with_reducible apply IdK.add64_1 f c <;> sf1)
  | (with_reducible apply IdK.sub64_1 f c <;> sf1)
  | (with_reducible apply IdK.store8_1 f c <;> sf1)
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

theorem cml_idk {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64) :
    IdK (Q1 d m p lp) 0 (creditMarketFromLoser d m capDeb) := by
  idk (cl1 f) creditMarketFromLoser => ik1

theorem wos_idk {d m p lp : Ptr} (f : Frame d m p lp) (sf : UInt64) (ab : Bool) :
    IdK (Q1 d m p lp) 0 (writeOffShortfall d m sf ab) := by
  idk (cl1 f) writeOffShortfall => ik1

theorem sfl_idk {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (ab : Bool) :
    IdK (Q1 d m p lp) 0 (settleFirewallLoss d m p lp posPnl loss ab) := by
  idk (cl1 f) settleFirewallLoss => ik1

theorem rfp_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b c' e : UInt64) :
    IdK (Q1 d m p lp) 0 (realizeFrontedPnl d m p a b c' e) := by
  idk (cl1 f) realizeFrontedPnl => ik1

theorem rwp_idk {d m p lp : Ptr} (f : Frame d m p lp) (pp : UInt64) :
    IdK (Q1 d m p lp) 8 (realizeWinnerPnl d m p pp) := by
  idk (cl1 f) realizeWinnerPnl => ik1

theorem mds_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b dd : UInt64) :
    IdK (Q1 d m p lp) 8 (mulDiv64Sat a b dd) := by
  idk (cl1 f) mulDiv64Sat => ik1

theorem mdcs_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b dd : UInt64) :
    IdK (Q1 d m p lp) 8 (mulDiv64CeilSat a b dd) := by
  idk (cl1 f) mulDiv64CeilSat => ik1

theorem csg_idk {d m p lp : Ptr} (f : Frame d m p lp) (pp rg : UInt64) :
    IdK (Q1 d m p lp) 0 (creditSatGain m pp rg) := by
  idk (cl1 f) creditSatGain => ik1

theorem sync_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) :
    IdK (Q1 d m p (legPtrAt p i)) 40 (syncLegMargins m p i curSlot) := by
  unfold IdK
  intro s a s' hr h
  have hr' := hr (by omega)
  exact ⟨TypedKernelInvPfl.syncLegMargins_stack pf hi curSlot s s' hr' h, syncLegMargins_id pf hi hr' h⟩

theorem tail_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot pp r0 : UInt64) :
    IdK (Q1 d m p (legPtrAt p i)) (8 + 40)
      (realizeWinnerPnl d m p pp >>= fun x => storeU64 (legPtrAt p i) Leg.posPnlOff x >>= fun _ =>
        syncLegMargins m p i curSlot >>= fun _ => pure r0) := by
  have f := pf.leg hi
  have c := cl1 f
  exact IdK.mono (IdK.bind' c (rwp_idk f _) fun _ => IdK.bind' c (IdK.store64_1 f c (by sf1)) fun _ =>
    IdK.bind' c (sync_idk pf hi _) fun _ => IdK.of_pure c (PureM.pure _)) (by omega)

theorem settle_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    (ab : Bool) :
    IdK (Q1 d m p (legPtrAt p i)) (40 + 8 + 8) (settleAndRefreshLeg d m p i curSlot ab) := by
  have f := pf.leg hi
  idk (cl1 f) settleAndRefreshLeg => ik1

/-- **1.** `settleAndRefreshLeg` never writes the identity fields nor the leg's `active` flag. -/
theorem settleAndRefreshLeg_id {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {curSlot : UInt64} {ab : Bool} {s s' : SvmState} {rr : UInt64} (hSp : StackRoom s (40 + 8 + 8))
    (h : settleAndRefreshLeg d m p i curSlot ab s = .ok rr s') :
    DMId s s' d m p ∧ (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active :=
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

theorem safe3 {aD : Bool} {d m p b : Ptr} (pf : PFrame d m p) {o w : UInt64} (h : Sf3 aD d m b o w) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → stackOrRegion (W3 aD d m) x := by
  rcases h with ⟨ha, rfl, hmem, hf⟩ | ⟨rfl, hmem, hf⟩
  · exact ⟨(pf.vd.field_noWrap hf).2.1, fun x hx => Or.inr (Or.inl ⟨ha, ⟨o, w⟩, hmem, hx⟩)⟩
  · exact ⟨(pf.vm.field_noWrap hf).2.1, fun x hx => Or.inr (Or.inr ⟨⟨o, w⟩, hmem, hx⟩)⟩

theorem IdK.store64_3 {aD : Bool} {d m p b o v : UInt64} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m))
    (h : Sf3 aD d m b o 8) : IdK (Q3 aD d m) 0 (storeU64 b o v) :=
  IdK.store64 c (safe3 pf h).1 fun x hx hR => hR ((safe3 pf h).2 x hx)

theorem IdK.add64_3 {aD : Bool} {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m))
    (h : Sf3 aD d m b o 8) : IdK (Q3 aD d m) 0 (addU64AtErr b o dd e) :=
  IdK.add64 c (safe3 pf h).1 fun x hx hR => hR ((safe3 pf h).2 x hx)

theorem IdK.sub64_3 {aD : Bool} {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m))
    (h : Sf3 aD d m b o 8) : IdK (Q3 aD d m) 0 (subU64At b o dd e) :=
  IdK.sub64 c (safe3 pf h).1 fun x hx hR => hR ((safe3 pf h).2 x hx)

theorem IdK.store8_3 {aD : Bool} {d m p b o : UInt64} {v : UInt8} (pf : PFrame d m p)
    (c : Cl (R3 aD d m) (Q3 aD d m)) (h : Sf3 aD d m b o 1) : IdK (Q3 aD d m) 0 (storeU8 b o v) :=
  IdK.store8 c fun x hx hR => hR ((safe3 pf h).2 x hx)

macro "sf3" : tactic => `(tactic| (
    unfold Sf3
    first | exact Or.inl ⟨rfl, rfl, by decide, by decide⟩ | exact Or.inr ⟨rfl, by decide, by decide⟩))

set_option hygiene false in
macro "ik3s" : tactic => `(tactic| first
  | (with_reducible apply IdK.store64_3 pf c <;> sf3)
  | (with_reducible apply IdK.add64_3 pf c <;> sf3)
  | (with_reducible apply IdK.sub64_3 pf c <;> sf3)
  | (with_reducible apply IdK.store8_3 pf c <;> sf3)
  | ik_step c)

macro "ik3" : tactic => `(tactic| repeat ik3s)

theorem sweep_idk3 {d m p : Ptr} (pf : PFrame d m p) : IdK (Q3 true d m) 0 (sweepResolvedDust d m) := by
  idk (cl3 true d m) sweepResolvedDust => ik3

theorem close_idk3_long {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) :
    IdK (Q3 false d m) 16 (closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w) := by
  idk (cl3 false d m) closeSingleLegSide deriveAdlU64 => ik3

theorem close_idk3_short {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) :
    IdK (Q3 false d m) 16
      (closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) := by
  idk (cl3 false d m) closeSingleLegSide deriveAdlU64 => ik3

theorem sweepResolvedDust_frame {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (h : sweepResolvedDust d m s = .ok () s') :
    MemStackOr s s' (fun x => inFieldSpans d Dex.fieldSpans x ∨ inFieldSpans m Market.fieldSpans x) :=
  MemStackOr.weaken (fun _ hx => hx.elim (fun h => Or.inl h.2) Or.inr)
    (((sweep_idk3 pf).run (fun hk => absurd hk (by omega)) h).2)

theorem closeSingleLegSide_frame {d m p : Ptr} (pf : PFrame d m p)
    (sideLong : Bool) (rawB : UInt64) (w : Bool) {s s' : SvmState} (hSp : StackRoom s 16)
    (h : (if sideLong then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w
          else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) s
        = .ok () s') :
    MemStackOr s s' (fun x => inFieldSpans m Market.fieldSpans x) ∧ StackStep s s' 16 := by
  have q : StackStep s s' 16 ∧ Q3 false d m s s' := by
    cases sideLong
    · exact (close_idk3_short pf rawB w).run (fun _ => hSp) h
    · exact (close_idk3_long pf rawB w).run (fun _ => hSp) h
  exact ⟨MemStackOr.weaken (fun _ hx => hx.elim (fun h => absurd h.1 (by decide)) id) q.2, q.1⟩

open Percolator.Verify.TypedChainComposition
open Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedKernelInvPfl (PflFoot DataAgrees subU64At_sp addU64AtErr_sp)

/-! ### Op-obligation certificate -/

/-- Step certificate for a successful handler run `s → s'` on a `(dex, market, portfolio)` triple at data
pointers `d m p`: footprint, identity, and (under the market/dex invariants) `KeepsInv` + guarded-sum transport. -/
def TxCert (s s' : SvmState) (d m p : Ptr) : Prop :=
  MemStackOr s s' (PflFoot d m p) ∧ DMId s s' d m p ∧
  (MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) →
    KeepsInv (Dex.read s d) (Market.read s m) (Dex.read s' d) (Market.read s' m) ∧ (GSum s p → GSum s' p))

theorem TxCert.trans {s1 s2 s3 : SvmState} {d m p : Ptr} (h1 : TxCert s1 s2 d m p) (h2 : TxCert s2 s3 d m p) :
    TxCert s1 s3 d m p := by
  obtain ⟨f1, i1, k1⟩ := h1
  obtain ⟨f2, i2, k2⟩ := h2
  refine ⟨MemStackOr.trans_same f1 f2, i1.trans i2, fun hI hC => ?_⟩
  obtain ⟨a1, g1⟩ := k1 hI hC
  obtain ⟨a2, g2⟩ := k2 a1.1 a1.2.2.2.2.2
  exact ⟨sw_KeepsInv_trans a1 a2, fun hg => g2 (g1 hg)⟩

/-- Strong certificate used by the per-op lemmas whose guarded-sum transport needs no invariants. -/
def TxCertS (s0 sPost : SvmState) (d m p : Ptr) : Prop :=
  MemStackOr s0 sPost (PflFoot d m p) ∧ DMId s0 sPost d m p ∧
  (MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
    KeepsInv (Dex.read s0 d) (Market.read s0 m) (Dex.read sPost d) (Market.read sPost m)) ∧
  (GSum s0 p → GSum sPost p)

theorem TxCertS.toCert {s s' : SvmState} {d m p : Ptr} (h : TxCertS s s' d m p) : TxCert s s' d m p :=
  ⟨h.1, h.2.1, fun hI hC => ⟨h.2.2.1 hI hC, h.2.2.2⟩⟩

/-! ### S1: prefix -/

/-- Restatement of the (private) `checkDexMarketPortfolio` body of `Core.TradeAndLiqOps`. -/
def DMPChecks (dex mkt pfl : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireWritable dex
  requireWritable mkt
  requireWritable pfl
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  checkOwnedMagic pfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic

/-- Everything the prefix (`unpack` + `checkDexMarketPortfolio` + the two `require_dex`s) establishes about
the three leading transaction slots (slot 0 = dex, 1 = market, 2 = portfolio). -/
structure DMPCtx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (progId : Pubkey) where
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

theorem dmp_checkOwnedMagic_ok {acc : AccountView} {pid : Ptr} {sz : UInt64} {mg : UInt32} {err : UInt64}
    {s s' : SvmState} (h : checkOwnedMagic acc pid sz mg err s = .ok () s') :
    readPubkey s (AccountView.ownerPtr acc) = readPubkey s pid ∧
      s.readU64 (acc + ABI.accDataLenOffset) = sz ∧ s.readU32 (AccountView.dataPtr acc) = mg ∧ s' = s :=
  TypedTradeWire3.checkOwnedMagic_fields h

section Prefix

theorem dmp_rp_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) : readPubkey s p = readPubkey s' p := by
  simp only [readPubkey, SvmState.readU64, SvmState.readU32, h]
theorem dmp_dex_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) : Dex.read s p = Dex.read s' p := by
  simp only [Dex.read, readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU8, h]
theorem dmp_mkt_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) : Market.read s p = Market.read s' p := by
  simp only [Market.read, readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU16, SvmState.readU8, h]
theorem dmp_hdr_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) :
    PortfolioHeader.read s p = PortfolioHeader.read s' p := by
  simp only [PortfolioHeader.read, readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU8, h]
theorem dmp_leg_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) : Leg.read s p = Leg.read s' p := by
  simp only [Leg.read, readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU8, h]

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

theorem dmp_acct_eq (b : TxSlotBundle c metas signers ix progId 3) {i : Fin 3} {o : ChainAcct}
    (h : c.accts (b.key i) = some o) : b.acct i = o := by
  rw [TxSlotBundle.acct, Chain.acctOrEmpty, h]

/-- One owned+magic slot of the prefix. -/
theorem dmp_slot (hCpi : VerifyCpiHandler) (b : TxSlotBundle c metas signers ix progId 3) (i : Fin 3)
    (hnd : b.nonDup i = true) {sz : UInt64} {mg : UInt32} {err : UInt64} (hge : 4 ≤ sz.toNat) {s s' : SvmState}
    (hs : s = serializeTxWithCpi c metas signers ix progId hCpi)
    (h : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz mg err s = .ok () s') :
    s' = s ∧ ∃ a : ChainAcct, c.accts (b.key i) = some a ∧ a.owner = progId ∧ a.data.size = sz.toNat ∧
      byteArrayReadU32 a.data 0 = mg ∧ SpanValid (b.dataPtr i.val) sz := by
  obtain ⟨hok, hLen, hMagic, rfl⟩ := dmp_checkOwnedMagic_ok h
  subst hs
  refine ⟨rfl, b.unpack_owned_magic_slot_of_agree hnd hge
    (fun x _ => congrFun (serializeTxWithCpi_mem c metas signers ix progId hCpi) x)
    (hok.trans ?_) hLen hMagic⟩
  rw [serializeTxWithCpi_readPubkey]
  exact b.lift_progId

theorem dmp_wr (hCpi : VerifyCpiHandler) (b : TxSlotBundle c metas signers ix progId 3) (i : Fin 3)
    (hnd : b.nonDup i = true) {err : UInt64} {s' : SvmState}
    (h : requireWritable (b.slotPtr i.val) err (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () s') :
    metaIsWritable metas (b.key i) = true ∧ s' = serializeTxWithCpi c metas signers ix progId hCpi :=
  b.unpack_requireWritable_meta_of_eq (s := serializeTxWithCpi c metas signers ix progId hCpi) hnd rfl h

private theorem dmp_data_disjoint (b : TxSlotBundle c metas signers ix progId 3)
    {i j : Fin 3} {szI szJ : UInt64} (hI : b.nonDup i = true) (hJ : b.nonDup j = true)
    (hne : i ≠ j) (hi : szI.toNat ≤ (b.acct i).data.size) (hj : szJ.toNat ≤ (b.acct j).data.size) :
    spansDisjoint (b.dataPtr i.val) szI (b.dataPtr j.val) szJ :=
  FrameAuto.slots_disjoint (FrameAuto.slot_data_span hI (Nat.le_trans hi (Nat.le_add_right ..)))
    (FrameAuto.slot_data_span hJ (Nat.le_trans hj (Nat.le_add_right ..))) hne hI hJ

/-- **S1 (prefix).** From a successful `DexMarketPortfolioAccs.unpack`, the `checkDexMarketPortfolio` body and the two
`require_dex` checks run on the entry state `serializeTxWithCpi …`: a three-slot bundle with the full `DMPCtx` facts. -/
theorem dmp_prefix (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix)
    {dex mkt pfl : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr} {sP s1 s2 s3 : SvmState}
    (hParse : Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok (dex, mkt, pfl, slice, pid) sP)
    (hChk : DMPChecks dex mkt pfl pid sP = .ok () s1)
    (hR1 : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s1 = .ok () s2)
    (hR2 : PortfolioHeader.require_dex (AccountView.dataPtr pfl) (AccountView.keyPtr dex) PErr.dexMismatch s2 =
      .ok () s3) :
    ∃ u : DMPCtx c metas signers ix progId,
      dex = u.b.slotPtr 0 ∧ mkt = u.b.slotPtr 1 ∧ pfl = u.b.slotPtr 2 ∧ pid = u.b.progIdPtr ∧
      sP = serializeTxWithCpi c metas signers ix progId hCpi ∧ s1 = serializeTxWithCpi c metas signers ix progId hCpi ∧
      s2 = serializeTxWithCpi c metas signers ix progId hCpi ∧
      s3 = serializeTxWithCpi c metas signers ix progId hCpi := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  unfold Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack at hParse
  simp only [bind_ok_iff, pure_ok_iff, Prod.mk.injEq] at hParse
  obtain ⟨⟨a0, a1, a2, ixS, pid'⟩, sP', hp, ⟨rfl, rfl, rfl, -, rfl⟩, rfl⟩ := hParse
  obtain ⟨rfl, hL, h0, h1, h2, -, hpid, m0, m1, m2⟩ := hv.parseStrict3_ok hp
  let b : TxSlotBundle c metas signers ix progId 3 := mkStrictBundle hB (by rwa [txAccSpecs_length] at hL)
    (fun i => match i with | ⟨0, _⟩ => m0 | ⟨1, _⟩ => m1 | ⟨2, _⟩ => m2)
  have hnd : ∀ i : Fin 3, b.nonDup i = true := fun _ => rfl
  subst h0 h1 h2 hpid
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
  have fD := Nat.le_of_eq szD.symm
  have fM := Nat.le_of_eq szM.symm
  have fP := Nat.le_of_eq szP.symm
  have hag : DataAgrees b.sPre (b.dataPtr 2) (b.acct 2) := fun off hoff =>
    ((b.slot_info (hnd 2)).2.2.2.2.2.2.2.2.2 off (szP ▸ hoff)).symm
  have rH := PortfolioHeader.readBytes_eq_read_pre b (hnd 2) (Nat.le_trans (by decide) fP)
  have hdm := dmp_data_disjoint b (hnd 0) (hnd 1) (by decide) fD fM
  have hdp := dmp_data_disjoint b (hnd 0) (hnd 2) (by decide) fD fP
  have hmp := dmp_data_disjoint b (hnd 1) (hnd 2) (by decide) fM fP
  exact ⟨⟨b, hnd, _, _, _, hoD, hoM, hoP, ownD, ownM, ownP, szD, szM, szP, magD, magM, magP, wD, wM, wP,
    Dex.readBytes_eq_read_pre b (hnd 0) fD, Market.readBytes_eq_read_pre b (hnd 1) fM, rH, hag, hm1.trans hk0,
    hp1.trans hk0, ⟨svD, svM, svP, hdm, hdp, hmp⟩, b.key_ne (by decide) (hnd 0) (hnd 1),
    b.key_ne (by decide) (hnd 0) (hnd 2), b.key_ne (by decide) (hnd 1) (hnd 2)⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### S2 helpers: dirty footprint and post-commit accounts -/

/-- Each leading slot's account is at least as large as its typed record. -/
private theorem DMPCtx.fit (u : DMPCtx c metas signers ix progId) :
    Dex.size.toNat ≤ (u.b.acct 0).data.size ∧ Market.size.toNat ≤ (u.b.acct 1).data.size ∧
      PflOff.size.toNat ≤ (u.b.acct 2).data.size := by
  rw [dmp_acct_eq u.b u.hD, dmp_acct_eq u.b u.hM, dmp_acct_eq u.b u.hP, u.szD, u.szM, u.szP]
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem dmp_foot_dirty (u : DMPCtx c metas signers ix progId) {x : Ptr}
    (h : PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) x) :
    u.b.inDirtyDataSlots [0, 1, 2] x := by
  rcases h with hd | hm | hp
  · exact WireAuto.in_dirtyData_base (dirty := [0, 1, 2]) (i := 0) (by simp) (u.hnd 0)
      (Nat.le_add_right_of_le u.fit.1) (inFieldSpans_inSpan u.pf.vd (by decide) hd)
  · exact WireAuto.in_dirtyData_base (dirty := [0, 1, 2]) (i := 1) (by simp) (u.hnd 1)
      (Nat.le_add_right_of_le u.fit.2.1) (inFieldSpans_inSpan u.pf.vm (by decide) hm)
  · exact WireAuto.in_dirtyData_base (dirty := [0, 1, 2]) (i := 2) (by simp) (u.hnd 2)
      (Nat.le_add_right_of_le u.fit.2.2) hp

/-- Post-commit accounts of the three leading slots, with their typed readbacks from `sPost`. -/
theorem dmp_post (u : DMPCtx c metas signers ix progId) {s0 sPost : SvmState}
    (hs0 : s0.mem = u.b.sPre.mem) (hFrame : MemStackOr s0 sPost (u.b.inDirtyDataSlots [0, 1, 2])) :
    ∃ aD aM aP : ChainAcct,
      (commitTx c metas signers sPost).accts (u.b.key 0) = some aD ∧ aD.owner = progId ∧
        aD.data.size = Dex.size.toNat ∧ dexOf aD = Dex.read sPost (u.b.dataPtr 0) ∧
      (commitTx c metas signers sPost).accts (u.b.key 1) = some aM ∧ aM.owner = progId ∧
        aM.data.size = Market.size.toNat ∧ mktOf aM = Market.read sPost (u.b.dataPtr 1) ∧
      (commitTx c metas signers sPost).accts (u.b.key 2) = some aP ∧ aP.owner = progId ∧
        aP.data.size = PflOff.size.toNat ∧ pflOf aP = PortfolioHeader.read sPost (u.b.dataPtr 2) ∧
        ∀ j : Nat, j < 8 → legOf aP j = Leg.read sPost (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) := by
  have hMem : MemStackOr u.b.sPre sPost (u.b.inDirtyDataSlots [0, 1, 2]) :=
    fun x hx => (hFrame x hx).trans (congrFun hs0 x)
  have rd := fun (i : Fin 3) (hw : metaIsWritable metas (u.b.key i) = true) =>
    (TxCommitFrame.readback_of_header ⟨u.hnd i, hw⟩
      (u.b.hdr_unchanged_of_inDirtyDataSlots hMem (u.hnd i))).1
  have hD := rd 0 u.wD
  have hM := rd 1 u.wM
  have hP := rd 2 u.wP
  have eD := dmp_acct_eq u.b u.hD
  have eM := dmp_acct_eq u.b u.hM
  have eP := dmp_acct_eq u.b u.hP
  obtain ⟨fD, fM, fP⟩ := u.fit
  obtain ⟨rP, rL⟩ := hP.readArray portfolioLayout (by rwa [portfolioLayout_totalSize])
  exact ⟨_, _, _, hD.lookup, hD.owner_eq.trans (eD ▸ u.ownD), hD.data_size_eq.trans (eD ▸ u.szD),
    hD.readStruct (svm_codec Dex) fD, hM.lookup, hM.owner_eq.trans (eM ▸ u.ownM),
    hM.data_size_eq.trans (eM ▸ u.szM), hM.readStruct (svm_codec Market) fM,
    hP.lookup, hP.owner_eq.trans (eP ▸ u.ownP), hP.data_size_eq.trans (eP ▸ u.szP), rP, rL⟩

theorem dmp_gsum_of_pflMmExact {a : ChainAcct} {s : SvmState} {p : Ptr}
    (hH : pflOf a = PortfolioHeader.read s p)
    (hL : ∀ j : Nat, j < 8 → legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j)))
    (h : PflMmExact a) : GSum s p := by
  unfold GSum TypedCommitAndSplBridge.svmActiveLegSum
  unfold PflMmExact Percolator.Verify.TypedChainComposition.legSum at h
  rw [← hH, h, c_max]
  exact congrArg List.sum (List.map_congr_left fun j hj => by rw [hL j (List.mem_range.mp hj)])

theorem dmp_svmSum_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) :
    TypedCommitAndSplBridge.svmActiveLegSum s p = TypedCommitAndSplBridge.svmActiveLegSum s' p := by
  simp only [TypedCommitAndSplBridge.svmActiveLegSum, dmp_leg_mem h]

theorem dmp_pre_s0 (u : DMPCtx c metas signers ix progId) {s0 : SvmState} (hs0 : s0.mem = u.b.sPre.mem) :
    dexOf u.oD = Dex.read s0 (u.b.dataPtr 0) ∧ mktOf u.oM = Market.read s0 (u.b.dataPtr 1) ∧
    pflOf u.oP = PortfolioHeader.read s0 (u.b.dataPtr 2) ∧
    (Market.read s0 (u.b.dataPtr 1)).dex = u.b.key 0 ∧
    (PortfolioHeader.read s0 (u.b.dataPtr 2)).dex = u.b.key 0 ∧
    (∀ j : Nat, j < 8 → legOf u.oP j = Leg.read s0 (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j))) := by
  have hag : DataAgrees s0 (u.b.dataPtr 2) u.oP := fun off h => (u.agP off h).trans (congrFun hs0 _).symm
  exact ⟨u.rdD.trans (dmp_dex_mem hs0 _).symm, u.rdM.trans (dmp_mkt_mem hs0 _).symm,
    TypedKernelInvPfl.chain_hdr_eq_read u.pf.vp hag, (congrArg Market.dex (dmp_mkt_mem hs0 _)).trans u.mktDex,
    (congrArg PortfolioHeader.dex (dmp_hdr_mem hs0 _)).trans u.pflDex,
    fun j hj => TypedKernelInvPfl.chain_leg_eq_read u.pf.vp hag hj⟩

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

theorem Env.postM (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) :
    IsMktAcct progId aM ∧ (mktOf aM).dex = (mktOf oM).dex :=
  ⟨⟨E.ownM, E.szM, by simpa only [E.rdM, E.hId.2.1, ← E.oldM] using E.preM.2.2⟩,
    by rw [E.rdM, E.hId.2.2.1, ← E.oldM]⟩

theorem Env.postP (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) :
    IsPflAcct progId aP ∧ (pflOf aP).dex = (pflOf oP).dex :=
  ⟨⟨E.ownP, portfolioLayout_totalSize ▸ E.szP, by simpa only [E.rdP, E.hId.2.2.2.1, ← E.oldP] using E.preP.2.2⟩,
    by rw [E.rdP, E.hId.2.2.2.2, ← E.oldP]⟩

/-- Every pre-account is one of the three slots, or lives at a key distinct from all three. -/
private theorem Env.cases (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) {k : Pubkey}
    {a : ChainAcct} (hk : c.accts k = some a) :
    (k = k0 ∧ a = oD) ∨ (k = k1 ∧ a = oM) ∨ (k = k2 ∧ a = oP) ∨ (k ≠ k0 ∧ k ≠ k1 ∧ k ≠ k2) := by
  by_cases e0 : k = k0
  · exact Or.inl ⟨e0, Option.some.inj (hk.symm.trans (e0 ▸ E.hoD))⟩
  by_cases e1 : k = k1
  · exact Or.inr (Or.inl ⟨e1, Option.some.inj (hk.symm.trans (e1 ▸ E.hoM))⟩)
  by_cases e2 : k = k2
  · exact Or.inr (Or.inr (Or.inl ⟨e2, Option.some.inj (hk.symm.trans (e2 ▸ E.hoP))⟩))
  exact Or.inr (Or.inr (Or.inr ⟨e0, e1, e2⟩))

end EnvLemmas

section Univ

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- Universal lift of a lamport-independent account predicate across the three-slot commit. -/
theorem dmp_univ (P : Pubkey → ChainAcct → Prop)
    (hLam : ∀ k a lam', P k a → P k { a with lamports := lam' })
    (hEmpty : ∀ k lam', P k (emptyChainAcct k lam'))
    (hCpi : VerifyCpiHandler) (u : DMPCtx c metas signers ix progId) {sPost : SvmState}
    (hOld : ∀ k a, c.accts k = some a → P k a)
    (hFrame : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) sPost (u.b.inDirtyDataSlots [0, 1, 2]))
    {aD aM aP : ChainAcct}
    (cD : (commitTx c metas signers sPost).accts (u.b.key 0) = some aD)
    (cM : (commitTx c metas signers sPost).accts (u.b.key 1) = some aM)
    (cP : (commitTx c metas signers sPost).accts (u.b.key 2) = some aP)
    (pD : P (u.b.key 0) aD) (pM : P (u.b.key 1) aM) (pP : P (u.b.key 2) aP) :
    ∀ k a', (commitTx c metas signers sPost).accts k = some a' → P k a' := by
  have hMem : MemStackOr u.b.sPre sPost (u.b.inDirtySlots [0, 1, 2]) :=
    fun x hx => hFrame x (fun h => hx (h.imp_right u.b.inDirtyDataSlots_sub_inDirtySlots))
  refine TypedTradeWire3.commitTx_preserves_pred_of_dirtySlots u.b P hLam hEmpty hOld hMem ?_
  intro ⟨k, hk⟩ _ _ a hc
  rcases k with _ | _ | _ | k
  · exact Option.some.inj (cD.symm.trans hc) ▸ pD
  · exact Option.some.inj (cM.symm.trans hc) ▸ pM
  · exact Option.some.inj (cP.symm.trans hc) ▸ pP
  · omega

end Univ

section EnvBuild

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

theorem dmp_untouched (u : DMPCtx c metas signers ix progId) {s0 sPost : SvmState}
    (hs0 : s0.mem = u.b.sPre.mem) (hFrame : MemStackOr s0 sPost (u.b.inDirtyDataSlots [0, 1, 2])) :
    ∀ k a, k ≠ u.b.key 0 → k ≠ u.b.key 1 → k ≠ u.b.key 2 → c.accts k = some a →
      (commitTx c metas signers sPost).accts k = some a := by
  intro k a h0 h1 h2 hk
  rw [← hk]
  apply u.b.commitTx_untouched_of_memStackOr hs0
    (hFrame.weaken fun _ => u.b.inDirtyDataSlots_sub_inDirtySlots)
  · intro ⟨k, hk⟩ _ he _
    rcases k with _ | _ | _ | k
    · exact h0 he.symm
    · exact h1 he.symm
    · exact h2 he.symm
    · omega
  · simp [hk]

theorem dmp_env (u : DMPCtx c metas signers ix progId) {s0 sPost : SvmState}
    (hs0 : s0.mem = u.b.sPre.mem) (hFrame : MemStackOr s0 sPost (u.b.inDirtyDataSlots [0, 1, 2]))
    (hId : DMId s0 sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) :
    ∃ aD aM aP : ChainAcct, Env progId c (commitTx c metas signers sPost) (u.b.key 0) (u.b.key 1) (u.b.key 2)
      u.oD u.oM u.oP aD aM aP s0 sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
  obtain ⟨aD, aM, aP, cD, oD', sD, rD, cM, oM', sM, rM, cP, oP', sP', rP, lP⟩ := dmp_post u hs0 hFrame
  obtain ⟨hd, hm, hp, hmd, hpd, hl⟩ := dmp_pre_s0 u hs0
  exact ⟨aD, aM, aP, ⟨u.hD, u.hM, u.hP, ⟨u.ownD, u.szD, u.magD⟩, ⟨u.ownM, u.szM, u.magM⟩,
    ⟨u.ownP, portfolioLayout_totalSize ▸ u.szP, u.magP⟩, cD, cM, cP, oD', oM', oP', sD, sM, sP', rD, rM,
    rP, hd, hm, hp, hmd, hpd, hl, lP, hId, u.kDM, u.kDP, u.kMP, dmp_untouched u hs0 hFrame⟩⟩

end EnvBuild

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

theorem uPred_lam (k : Pubkey) (a : ChainAcct) (lam : UInt64) (h : UPred w k a) :
    UPred w k { a with lamports := lam } := h

theorem uPred_empty (k : Pubkey) (lam : UInt64) : UPred w k (emptyChainAcct k lam) :=
  ⟨fun ⟨h, _⟩ => absurd (show 0 = _ from h.2.1) (by decide), fun ⟨h, _⟩ => absurd (show 0 = _ from h.2.1) (by decide)⟩

theorem uPred_old (hInv : w.Inv c) : ∀ k a, c.accts k = some a → UPred w k a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := hInv
  exact fun k a hk => ⟨fun ⟨h1, h2⟩ => hMk k a hk h1 h2, fun ⟨h1, h2⟩ => hPf k a hk h1 h2⟩

include E

theorem caseA_pre (hInv : w.Inv c) (hA : k0 = w.dexKey) :
    MktGlobalInv (Market.read s0 m) ∧ DexBucketsConserved (Dex.read s0 d) ∧ GSum s0 p := by
  obtain ⟨dA, -, hdA, -, -, hBk, -, -, -, -, -, -, hMk, hPf⟩ := hInv
  obtain rfl : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
  exact ⟨E.oldM ▸ hMk k1 oM E.hoM E.preM (by rw [E.oldM, E.mdex, hA]), E.oldD ▸ hBk,
    dmp_gsum_of_pflMmExact E.oldP E.oldLeg (hPf k2 oP E.hoP E.preP (by rw [E.oldP, E.pdex, hA]))⟩

theorem dexKey_ne {dA : ChainAcct} (hdA : c.accts w.dexKey = some dA) (hDexA : IsDexAcct w.progId dA) :
    w.dexKey ≠ k1 ∧ w.dexKey ≠ k2 :=
  ⟨fun h => sz_dm ((Option.some.inj ((h ▸ hdA).symm.trans E.hoM) ▸ hDexA).2.1.symm.trans E.preM.2.1),
    fun h => sz_dp ((Option.some.inj ((h ▸ hdA).symm.trans E.hoP) ▸ hDexA).2.1.symm.trans E.preP.2.1)⟩

theorem dexOut (hInv : w.Inv c)
    (hK : MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
      KeepsInv (Dex.read s0 d) (Market.read s0 m) (Dex.read sPost d) (Market.read sPost m))
    {dA : ChainAcct} (hdA : c.accts w.dexKey = some dA) (hDexA : IsDexAcct w.progId dA)
    (hcons : DexBucketsConserved (dexOf dA)) :
    ∃ dA', c'.accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧ (dexOf dA').vaultPda = (dexOf dA).vaultPda ∧
      (dexOf dA').vaultBalance = (dexOf dA).vaultBalance ∧ DexBucketsConserved (dexOf dA') := by
  by_cases hA : k0 = w.dexKey
  · obtain ⟨hM0, hC0, -⟩ := caseA_pre w E hInv hA
    obtain rfl : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
    obtain ⟨-, -, hq, hv, hb, hc⟩ := hK hM0 hC0
    rw [← E.oldD, ← E.rdD] at hq hv hb
    exact ⟨aD, hA ▸ E.cD, E.postD, hq, hv, hb, E.rdD ▸ hc⟩
  · obtain ⟨h1, h2⟩ := dexKey_ne w E hdA hDexA
    exact ⟨dA, E.untouched _ _ (Ne.symm hA) h1 h2 hdA, hDexA, rfl, rfl, rfl, hcons⟩

theorem uPred_post
    (hA : k0 = w.dexKey → MktGlobalInv (Market.read sPost m) ∧ GSum sPost p) :
    UPred w k0 aD ∧ UPred w k1 aM ∧ UPred w k2 aP := by
  refine ⟨⟨fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) sz_dm,
      fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) sz_dp⟩,
    ⟨fun ⟨_, hd⟩ => E.rdM ▸ (hA (by rwa [(E.postM).2, E.oldM, E.mdex] at hd)).1,
      fun ⟨h, _⟩ => absurd (E.szM.symm.trans h.2.1) sz_mp⟩,
    ⟨fun ⟨h, _⟩ => absurd (E.szP.symm.trans h.2.1) (by decide), fun ⟨_, hd⟩ => ?_⟩⟩
  exact TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum E.rdP E.rdLeg
    (hA (by rwa [(E.postP).2, E.oldP, E.pdex] at hd)).2

theorem vault_kept {vA : ChainAcct} (hvA : c.accts w.vaultKey = some vA) (hvI : vA.isInitSplTokenV1) :
    c'.accts w.vaultKey = some vA := by
  have distinct {k : Pubkey} {a : ChainAcct} {size : Nat} (old : c.accts k = some a)
      (length : a.data.size = size) (different : size ≠ 165) : w.vaultKey ≠ k := by
    intro hk
    rw [hk, old] at hvA
    exact different (length.symm.trans (congrArg (·.data.size) (Option.some.inj hvA) |>.trans hvI.2.1))
  exact E.untouched _ _ (distinct E.hoD E.preD.2.1 (by decide))
    (distinct E.hoM E.preM.2.1 (by decide))
    (distinct E.hoP E.preP.2.1 (portfolioLayout_totalSize ▸ by decide)) hvA

theorem frozen_out (hInv : w.Inv c)
    (hK : MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
      KeepsInv (Dex.read s0 d) (Market.read s0 m) (Dex.read sPost d) (Market.read sPost m)) :
    AuthFrozen w.progId w.dexKey c c' := by
  obtain ⟨dA0, -, hdA0, -, -, hBk, -⟩ := id hInv
  refine ⟨fun dA hdA hDex => ?_, fun k a hk hM hd => ?_, fun k a hk hR => ?_⟩
  · obtain rfl := Option.some.inj (hdA.symm.trans hdA0)
    obtain ⟨dA', h1, h2, h3, h4, -, -⟩ := dexOut w E hInv hK hdA hDex hBk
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

theorem dmp_acctOrEmpty {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) :
    c.acctOrEmpty k = a := by
  rw [Chain.acctOrEmpty, h]

/-- `dmp_stepFacts` for the step certificate `TxCert`. -/
theorem dmp_stepFacts (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} (hCpi : VerifyCpiHandler) (hInv : w.Inv c) (u : DMPCtx c metas signers ix w.progId)
    {sPost : SvmState}
    (hCert : TxCert (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (o : LiveOp) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  obtain ⟨hFoot, hId, hKG⟩ := hCert
  let hK := fun hI hC => (hKG hI hC).1
  have hFrame : MemStackOr (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (u.b.inDirtyDataSlots [0, 1, 2]) := MemStackOr.weaken (fun _ h => dmp_foot_dirty u h) hFoot
  obtain ⟨aD, aM, aP, E⟩ := dmp_env u (serializeTxWithCpi_mem c metas signers ix w.progId hCpi) hFrame hId
  obtain ⟨pD, pM, pP⟩ := uPred_post w E fun hA =>
    let ⟨hM0, hC0, hG0⟩ := caseA_pre w E hInv hA
    ⟨(hK hM0 hC0).1, (hKG hM0 hC0).2 hG0⟩
  have hU := dmp_univ (UPred w) (uPred_lam w) (uPred_empty w) hCpi u (uPred_old w hInv) hFrame
    E.cD E.cM E.cP pD pM pP
  obtain ⟨dA, vA, hdA, hDexA, hVk, hBk, hvA, hvI, hvM, hvO, hvDel, hvBal, -, -⟩ := id hInv
  obtain ⟨dA', hc1, hIs, hq, hv, hb, hcons'⟩ := dexOut w E hInv hK hdA hDexA hBk
  have hvA' := vault_kept w E hvA hvI
  have hSpl : w.splBal (commitTx c metas signers sPost) = w.splBal c := by
    simp only [TypedWorld.splBal, dmp_acctOrEmpty hvA', dmp_acctOrEmpty hvA]
  have hVb : w.vaultBal (commitTx c metas signers sPost) = w.vaultBal c := by
    simp only [TypedWorld.vaultBal, dmp_acctOrEmpty hc1, dmp_acctOrEmpty hdA, hb]
  exact ⟨⟨dA', vA, hc1, hIs, hv.trans hVk, hcons', hvA', hvI, hvM.trans hq.symm, hvO, hvDel, hb ▸ hvBal,
    fun k a hk h1 h2 => (hU k a hk).1 ⟨h1, h2⟩, fun k a hk h1 h2 => (hU k a hk).2 ⟨h1, h2⟩⟩,
    frozen_out w E hInv hK, by omega, fun _ => by omega⟩

theorem dmp_ifRun {α : Type} {q : Prop} [Decidable q] {a b : SolanaM α} {s t : SvmState} {v : α}
    (h : (if q then a else b) s = .ok v t) : (q ∧ a s = .ok v t) ∨ (¬ q ∧ b s = .ok v t) :=
  (DoStep.do_ite_ok_iff ..).mp h

theorem gsum_congr {s s' : SvmState} {p : Ptr}
    (hH : (PortfolioHeader.read s' p).totalLockedMm = (PortfolioHeader.read s p).totalLockedMm)
    (hL : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read s' (legPtrAt p j)).active = (Leg.read s (legPtrAt p j)).active ∧
      (Leg.read s' (legPtrAt p j)).lockedMm = (Leg.read s (legPtrAt p j)).lockedMm) :
    GSum s p → GSum s' p := by
  intro hg
  unfold GSum at hg ⊢
  rw [hH, hg]
  unfold TypedCommitAndSplBridge.svmActiveLegSum
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  obtain ⟨ha, hl⟩ := hL (UInt64.ofNat j) (Specs.ofNat_lt8 (List.mem_range.mp hj))
  rw [ha, hl]

theorem leg_foot {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {x : Ptr}
    (h : inSpan (legPtrAt p i) Leg.size x) : PflFoot d m p x := by
  have := And.intro (legPtrAt_toNat pf hi) (And.intro c_leg c_pfl)
  exact Or.inr (Or.inr (inSpan_mono (by omega) (by omega) h))

/-! ### Guarded-sum helpers -/

def gs_T (L : Leg) : Nat := if L.active = 0 then 0 else L.lockedMm.toNat

theorem gs_upd {p : Ptr} {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState}
    (hoth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    TypedCommitAndSplBridge.svmActiveLegSum s' p + gs_T (Leg.read s (legPtrAt p i)) =
      TypedCommitAndSplBridge.svmActiveLegSum s p + gs_T (Leg.read s' (legPtrAt p i)) :=
  TypedTradeWire3.activeLockedSum_upd hi hoth

theorem gs_le {p : Ptr} {i : UInt64} (hi : i.toNat < 8) (s : SvmState) :
    gs_T (Leg.read s (legPtrAt p i)) ≤ TypedCommitAndSplBridge.svmActiveLegSum s p := by
  unfold gs_T
  split
  · exact Nat.zero_le _
  · exact TypedTradeWire3.activeLockedSum_ge s p hi (by assumption)

/-! ### 1. `gsum_of_delta` -/

theorem gsum_of_delta {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} {D' : Dex} {M' : Market} {H H' : PortfolioHeader} {L L' : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D' M' H' L')
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p i) = L) (hA : L.active ≠ 0)
    (hA' : L'.active = L.active)
    (hd : L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
      H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat) :
    GSum s p → GSum s' p := by
  intro hG
  subst hH hL
  unfold GSum at *
  have e := gs_upd hi fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c
  have hle := gs_le (p := p) hi s
  rw [c.rl] at e
  rw [c.rh]
  simp only [gs_T, hA', hA, ↓reduceIte] at e hle
  have := hd (by omega)
  omega

/-! ### 2. `freeLegIfEmpty_gsum` -/

theorem freeLegIfEmpty_gsum {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} (h : freeLegIfEmpty p i s = .ok () s') : GSum s p → GSum s' p :=
  (TypedTradeWire3.freeLegIfEmpty_pres pf hi h).2.2.2.2.1.2.2

/-! ### 3. `syncLegMargins_gsum` -/

theorem syncLegMargins_gsum {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s 40)
    (hA : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (h : syncLegMargins m p i curSlot s = .ok () s') :
    (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧
      (GSum s p → GSum s' p) ∧ StackStep s s' 40 := by
  obtain ⟨newMm, newIm, -, -, c, hLF, -, -, -⟩ :=
    syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  refine ⟨by rw [c.rl], ?_, TypedKernelInvPfl.syncLegMargins_stack pf hi curSlot s s' hSp h⟩
  exact gsum_of_delta pf hi c rfl rfl hA (by rfl) (fun _ => hLF.2)

/-! ### 4. Shared preservation proof for the tail, finish, and settlement kernels -/

/-- Outcome shape: exact `Ctx`, market invariant bundle, `active` flag kept, lock-delta, bounded stack drop. -/
def GOut (d m p lp : Ptr) (s s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg)
    (k : Nat) : Prop :=
  ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg),
    Ctx s s' d m p lp D' M' H' L' ∧ KeepsInv D M D' M' ∧ L'.active = L.active ∧
    (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
      H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat) ∧
    StackStep s s' k

private def GuardedOut (d m p lp : Ptr) (s s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg)
    (k : Nat) : Prop :=
  ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg),
    Ctx s s' d m p lp D' M' H' L' ∧
    (MktGlobalInv M → DexBucketsConserved D → KeepsInv D M D' M') ∧ L'.active = L.active ∧
    (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
      H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat) ∧
    StackStep s s' k

private theorem GuardedOut.gout {d m p lp : Ptr} {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} {k : Nat} (h : GuardedOut d m p lp s s' D M H L k) (hI : MktGlobalInv M)
    (hC : DexBucketsConserved D) : GOut d m p lp s s' D M H L k :=
  let ⟨D', M', H', L', c, kp, a, dl, st⟩ := h
  ⟨D', M', H', L', c, kp hI hC, a, dl, st⟩

private theorem tailK_preserves {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (h : tailK d m p slotIdx curSlot pp r0 s1 = .ok r s') :
    GuardedOut d m p (legPtrAt p slotIdx) s1 s' D M H L (8 + 40) := by
  have f := pf.leg hi
  unfold tailK at h
  bd
  obtain ⟨D2, M2, H2, c, hlk, -, -, -⟩ := winner_norm
    (realizeWinnerPnl_spec f pp v s1 _ hD hM hH hL (hSp.mono (by omega)) hk)
  have hk2 (hI : MktGlobalInv M) (hC : DexBucketsConserved D) : KeepsInv D M D2 M2 := by
    obtain ⟨_, _, _, c2, keep, _⟩ :=
      realizeWinnerPnl_preserves_mktInv f pp v s1 _ hD hM hH hL (hSp.mono (by omega)) hI hC hk
    rwa [← c2.rd, ← c2.rm, c.rd, c.rm] at keep
  have hst := TypedCommitAndSplBridge.realizeWinnerPnl_stackStep d m p pp (hSp.mono (by omega)) hk
  setL Leg.read_after_set_posPnl
  have hst3 : StackStep s1 _ 8 := StackStep.of_sp hst (storeU64_sp hk)
  have hroom := StackStep.room_after hSp hst3
  bd
  obtain ⟨_, _, -, -, c', hLF, -, -, -⟩ := syncLegMargins_spec pf hi curSlot _ _ c.rd c.rm c.rh c.rl hroom hk
  fin
  exact ⟨_, _, _, _, c.trans c', hk2, rfl, fun _ => hlk ▸ hLF.2,
    hst3.trans (TypedKernelInvPfl.syncLegMargins_stack pf hi curSlot _ _ hroom hk)⟩

private theorem finK_preserves {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot kSide pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (h : finK d m p slotIdx curSlot kSide pp r0 s1 = .ok r s') :
    GuardedOut d m p (legPtrAt p slotIdx) s1 s' D M H L (8 + 40) := by
  have f := pf.leg hi
  have c : Ctx s1 s1 d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold finK at h
  setL Leg.read_after_set_entryK
  have hsp := storeU64_sp hk
  obtain ⟨D', M', H', L', c', hk', hact, hd, hst⟩ :=
    tailK_preserves pf hi curSlot pp r0 _ _ s' c.rd c.rm c.rh c.rl (by simpa only [StackRoom, hsp] using hSp) h
  exact ⟨D', M', H', L', c.trans c', hk', hact, hd, TypedKernelInvPfl.StackStep.of_eq hsp hst⟩

private theorem settleAndRefreshLeg_preserves {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    GuardedOut d m p (legPtrAt p slotIdx) s s' D M H L (8 + (8 + 40)) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have fn : ∀ {s1 : SvmState} {D1 : Dex} {M1 : Market} {H1 : PortfolioHeader} {L1 : Leg} {kS pp r0 : UInt64},
      Ctx s s1 d m p (legPtrAt p slotIdx) D1 M1 H1 L1 →
      (MktGlobalInv M → DexBucketsConserved D → KeepsInv D M D1 M1) → L1.active = L.active →
      (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
        H1.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L1.lockedMm.toNat) →
      StackStep s s1 8 → finK d m p slotIdx curSlot kS pp r0 s1 = .ok rr s' →
      GuardedOut d m p (legPtrAt p slotIdx) s s' D M H L (8 + (8 + 40)) := by
    intro s1 D1 M1 H1 L1 kS pp r0 c1 k1 a1 d1 hs1 hF
    obtain ⟨D', M', H', L', c2, k2, a2, d2, hs2⟩ :=
      finK_preserves pf hi curSlot kS pp r0 rr _ s' c1.rd c1.rm c1.rh c1.rl (StackStep.room_after hSp hs1) hF
    refine ⟨D', M', H', L', c1.trans c2, fun hI hC => ?_, a2.trans a1, fun hle => ?_, hs1.trans hs2⟩
    · have hK := k1 hI hC
      exact st_keeps_trans hK (k2 hK.1 hK.2.2.2.2.2)
    · have e1 := d1 hle
      have e2 := d2 (by omega)
      omega
  unfold settleAndRefreshLeg at h
  dsimp only at h
  gtL Leg.get_side_ok_iff
  gtL Leg.get_rawBasis_ok_iff
  gtL Leg.get_posPnl_ok_iff
  split at h
  · obtain ⟨kS, sK, hkK, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨-, hsK⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkK
    subst sK
    gtL Leg.get_entryK_ok_iff
    have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by decide
    split at h
    · obtain ⟨rg, sA, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hstep⟩ := mulDiv64Sat_spec hdPos (hSp.mono (by omega)) hk1
      have c := c.stackOnly f hstep.2.1
      obtain ⟨pn, sB, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hspB, -, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      exact fn (c.trans cB) (st_keeps_totPnl (D := D) (M := M) _) rfl (fun _ => rfl) (StackStep.of_sp hstep.1 hspB) h
    split at h
    · obtain ⟨loss, sA, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec hdPos (hSp.mono (by omega)) hk1
      have c := c.stackOnly f hstep.2.1
      obtain ⟨x, sB, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      have hst : StackStep s sB 8 :=
        StackStep.of_sp hstep.1 (TypedCommitAndSplBridge.settleFirewallLoss_sp _ _ _ _ _ _ _ hk2)
      obtain ⟨-, -, -, -, D1, M1, H1, L1, cB, hH1, hL1, -, -, -, -, -, -, -, -⟩ :=
        settleFirewallLoss_spec f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
      have k1 (hI : MktGlobalInv M) (hC : DexBucketsConserved D) : KeepsInv D M D1 M1 := by
        obtain ⟨_, _, _, _, cB', keep⟩ := st_sfl_inv f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hI hC hk2
        rwa [← cB'.rd, ← cB'.rm, cB.rd, cB.rm] at keep
      have c := c.trans cB
      have hact : L1.active = L.active := by rw [hL1]
      have hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
          H1.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L1.lockedMm.toNat := by
        intro hle
        subst hH1 hL1
        exact lockRel_loss _ _ _ (ld_le _ _) hle
      split at h
      · gtM Market.get_status_ok_iff
        gtM Market.get_buffer_ok_iff
        split at h
        · setM Market.read_after_set_status
          exact fn c (fun hI hC => st_keeps_trans (k1 hI hC) (st_keeps_wind (k1 hI hC).1 (k1 hI hC).2.2.2.2.2))
            hact hlock (StackStep.of_sp hst (storeU8_sp hk)) h
        · exact fn c k1 hact hlock hst h
      · exact fn c k1 hact hlock hst h
    · exact fn c KeepsInv.refl rfl (fun _ => rfl) (StackStep.refl s 8) h
  · obtain ⟨D', M', H', L', c2, k2, a2, d2, hs2⟩ :=
      tailK_preserves pf hi curSlot _ _ _ s s' hD hM hH hL (hSp.mono (by omega)) h
    exact ⟨D', M', H', L', c2, k2, a2, d2, stackStep_mono hs2 (by omega)⟩

theorem gs_tailK {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : tailK d m p slotIdx curSlot pp r0 s1 = .ok r s') :
    GOut d m p (legPtrAt p slotIdx) s1 s' D M H L (8 + 40) :=
  (tailK_preserves pf hi curSlot pp r0 r s1 s' hD hM hH hL hSp h).gout hI hC

theorem gs_finK {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot kSide pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : finK d m p slotIdx curSlot kSide pp r0 s1 = .ok r s') :
    GOut d m p (legPtrAt p slotIdx) s1 s' D M H L (8 + 40) :=
  (finK_preserves pf hi curSlot kSide pp r0 r s1 s' hD hM hH hL hSp h).gout hI hC

theorem gs_core {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    GOut d m p (legPtrAt p slotIdx) s s' D M H L (8 + (8 + 40)) :=
  (settleAndRefreshLeg_preserves pf hi curSlot ab s s' rr hD hM hH hL hSp h).gout hI hC

/-- `settleAndRefreshLeg` with the `active`-preservation conjunct (used by `gsum_of_delta`). -/
theorem settleAndRefreshLeg_wire_act (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    (ab : Bool) (s s' : SvmState) (rr : UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (hSp : StackRoom s (40 + 8 + 8))
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : settleAndRefreshLeg d m p i curSlot ab s = .ok rr s') :
    ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg),
      Ctx s s' d m p (legPtrAt p i) D' M' H' L' ∧ KeepsInv D M D' M' ∧ L'.active = L.active ∧
      (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
        H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat) ∧
      StackStep s s' (40 + 8 + 8) :=
  gs_core pf hi curSlot ab s s' rr hD hM hH hL hSp hI hC h

theorem settleAndRefreshLeg_wire (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    (ab : Bool) (s s' : SvmState) (rr : UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (hSp : StackRoom s (40 + 8 + 8))
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : settleAndRefreshLeg d m p i curSlot ab s = .ok rr s') :
    ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg),
      Ctx s s' d m p (legPtrAt p i) D' M' H' L' ∧ KeepsInv D M D' M' ∧
      (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
        H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat) ∧
      StackStep s s' (40 + 8 + 8) := by
  obtain ⟨D', M', H', L', c, k, -, hd, hs⟩ :=
    settleAndRefreshLeg_wire_act pf hi curSlot ab s s' rr hD hM hH hL hSp hI hC h
  exact ⟨D', M', H', L', c, k, hd, hs⟩

/-! ### S3: Op 17 (`claimResolved`) -/

section Claim

/-- Identity facts + conditional market invariant of a record triple update. -/
def Mild (D : Dex) (M : Market) (H : PortfolioHeader) (D' : Dex) (M' : Market) (H' : PortfolioHeader) : Prop :=
  (MktGlobalInv M → DexBucketsConserved D → KeepsInv D M D' M') ∧ D'.magic = D.magic ∧
  M'.magic = M.magic ∧ M'.dex = M.dex ∧ H'.magic = H.magic ∧ H'.dex = H.dex ∧
  H'.totalLockedMm = H.totalLockedMm

theorem Mild.refl (D : Dex) (M : Market) (H : PortfolioHeader) : Mild D M H D M H :=
  ⟨fun hI hC => KeepsInv.refl hI hC, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Mild.trans {D D1 D2 : Dex} {M M1 M2 : Market} {H H1 H2 : PortfolioHeader}
    (h1 : Mild D M H D1 M1 H1) (h2 : Mild D1 M1 H1 D2 M2 H2) : Mild D M H D2 M2 H2 := by
  obtain ⟨k1, a1, b1, c1, d1, e1, f1⟩ := h1
  obtain ⟨k2, a2, b2, c2, d2, e2, f2⟩ := h2
  refine ⟨fun hI hC => ?_, a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1, f2.trans f1⟩
  have x1 := k1 hI hC
  exact sw_KeepsInv_trans x1 (k2 x1.1 x1.2.2.2.2.2)

theorem claim_pay {α : Type} {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (pay : UInt64) (k : SolanaM α) (r : α)
    (h : (if pay > 0 then (do
            let _ ← Market.sub_realizedPool m pay
            let _ ← Dex.sub_totalResidual d pay
            let _ ← PortfolioHeader.add_capital p pay
            let _ ← Dex.add_totalCapital d pay
            k) else k) s = .ok r s') :
    ∃ s1 D' M' H', Ctx s0 s1 d m p lp D' M' H' L ∧ Mild D M H D' M' H' ∧ k s1 = .ok r s' := by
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

theorem claim_pnl {α : Type} {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (pos : UInt64) (k : SolanaM α) (r : α)
    (h : (if pos > 0 then (do
            let _ ← Market.sub_totalPosPnl m pos
            k) else k) s = .ok r s') :
    ∃ s1 D' M' H', Ctx s0 s1 d m p lp D' M' H' L ∧ Mild D M H D' M' H' ∧ k s1 = .ok r s' := by
  split at h
  · sbM Market.read_after_sub_totalPosPnl
    refine ⟨_, _, _, _, c, ⟨fun hI hC => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
    obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
    exact ⟨⟨h1, h2, h3, hmx, hz, h6⟩, rfl, rfl, rfl, rfl, hC⟩
  · exact ⟨_, _, _, _, c, Mild.refl _ _ _, h⟩

theorem DMId.of_records {s s' : SvmState} {d m p : Ptr} {D D' : Dex} {M M' : Market} {H H' : PortfolioHeader}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hD' : Dex.read s' d = D') (hM' : Market.read s' m = M') (hH' : PortfolioHeader.read s' p = H')
    (hm : Mild D M H D' M' H') : DMId s s' d m p := by
  obtain ⟨-, a, b, c, d', e, -⟩ := hm
  subst hD hM hH hD' hM' hH'
  exact ⟨a, b, c, d', e⟩

theorem sweep_hdr_eq {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (hF : MemStackOr s s' (fun x => inFieldSpans d Dex.fieldSpans x ∨ inFieldSpans m Market.fieldSpans x)) :
    PortfolioHeader.read s' p = PortfolioHeader.read s p := by
  refine PortfolioHeader.read_eq_of_memStackOr (pf.vp.mono (by decide)) hF fun x hx hw => ?_
  have hx' : inSpan p PflOff.size x := inSpan_mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) _) hx
  rcases hw with hw | hw
  · exact not_inSpan_of_spansDisjoint pf.dp hx' (inFieldSpans_inSpan pf.vd (by decide) hw)
  · exact not_inSpan_of_spansDisjoint pf.mp hx' (inFieldSpans_inSpan pf.vm (by decide) hw)

theorem claim_free_sweep_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s3 post : SvmState}
    (h : (do
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s3 = .ok () post) :
    TxCertS s3 post d m p := by
  obtain ⟨_, s4, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, -, hD4, hM4, -, -, hMS⟩ := TypedKernelInvPfl.freeLegIfEmpty_preserves_lockedMm pf hi s3 s4 hk
  obtain ⟨idS, legS⟩ := sweepResolvedDust_id pf h
  have frS := sweepResolvedDust_frame pf h
  refine ⟨MemStackOr.trans_same (MemStackOr.weaken (fun x hx => leg_foot pf hi hx) hMS)
      (MemStackOr.weaken (fun x hx => hx.elim Or.inl (fun h => Or.inr (Or.inl h))) frS),
    (freeLegIfEmpty_id pf hi hk).trans idS, fun hI hC => ?_, fun hg => gsum_congr (by rw [sweep_hdr_eq pf frS])
      (fun j hj => by simp [legS j hj]) (freeLegIfEmpty_gsum pf hi hk hg)⟩
  obtain ⟨D', M', c', k⟩ :=
    sweepResolvedDust_preserves_inv (pf.leg hi) s4 post rfl rfl rfl rfl (hM4 ▸ hI) (hD4 ▸ hC) h
  rwa [c'.rd, c'.rm, ← hD4, ← hM4]

/-- Guarded-sum transport across a `Ctx` that only rewrites leg `i` (keeping its `active`/`lockedMm`). -/
private theorem gsum_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState}
    {D' : Dex} {M' : Market} {H' : PortfolioHeader} {L' : Leg} (c : Ctx s s' d m p (legPtrAt p i) D' M' H' L')
    (hH : H'.totalLockedMm = (PortfolioHeader.read s p).totalLockedMm)
    (hL : L'.active = (Leg.read s (legPtrAt p i)).active ∧ L'.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm) :
    GSum s p → GSum s' p := by
  refine gsum_congr (c.rh ▸ hH) fun j hj => ?_
  by_cases hji : j = i
  · subst hji
    exact c.rl ▸ hL
  · rw [Ctx.other_leg pf hi hj (Ne.symm hji) c]
    exact ⟨rfl, rfl⟩

theorem txcert_of_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s3 post : SvmState}
    {D3 : Dex} {M3 : Market} {H3 : PortfolioHeader} {L3 : Leg}
    (c : Ctx s s3 d m p (legPtrAt p i) D3 M3 H3 L3)
    (hMild : Mild (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) D3 M3 H3)
    (hL : L3.active = (Leg.read s (legPtrAt p i)).active ∧ L3.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm)
    (hT : TxCertS s3 post d m p) : TxCertS s post d m p := by
  obtain ⟨hF, hI, hK, hG⟩ := hT
  refine ⟨MemStackOr.trans_same (MemStackOr.weaken (fun x hx => TypedKernelInvPfl.wall_pflFoot pf hi hx) c.w) hF,
    (DMId.of_records rfl rfl rfl c.rd c.rm c.rh hMild).trans hI, fun hI0 hC0 => ?_,
    fun hg => hG (gsum_ctx pf hi c hMild.2.2.2.2.2.2 hL hg)⟩
  have k1 := hMild.1 hI0 hC0
  have k2 := hK (c.rm ▸ k1.1) (c.rd ▸ k1.2.2.2.2.2)
  rw [c.rd, c.rm] at k2
  exact sw_KeepsInv_trans k1 k2

theorem claim_tail_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s post : SvmState} (pay posPnl : UInt64)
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
      sweepResolvedDust d m : SolanaM Unit) s = .ok () post) :
    TxCertS s post d m p := by
  have f := pf.leg hi
  obtain ⟨s1, D1, M1, H1, c1, m1, h⟩ := claim_pay f (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _) pay _ () h
  obtain ⟨s2, D2, M2, H2, c, m2, h⟩ := claim_pnl f c1 posPnl _ () h
  setL Leg.read_after_set_posPnl
  exact txcert_of_ctx pf hi c (m1.trans m2) ⟨rfl, rfl⟩ (claim_free_sweep_cert pf hi h)

theorem txcert_stack {d m p : Ptr} (pf : PFrame d m p) {s1 s2 post : SvmState}
    (hS : MemStackOr s1 s2 (fun _ => False)) (hT : TxCertS s2 post d m p) : TxCertS s1 post d m p := by
  obtain ⟨hF, hI, hK, hG⟩ := hT
  have eD : Dex.read s2 d = Dex.read s1 d := Dex.read_eq_of_memStackOr pf.vd hS (fun _ _ h => h)
  have eM : Market.read s2 m = Market.read s1 m := Market.read_eq_of_memStackOr pf.vm hS (fun _ _ h => h)
  have eH : PortfolioHeader.read s2 p = PortfolioHeader.read s1 p :=
    PortfolioHeader.read_eq_of_memStackOr (pf.vp.mono (by decide)) hS (fun _ _ h => h)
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
/-- Enter the three-slot handler `H`: introduce the `HandlerPres` binders and run the shared prefix. -/
local macro "dmp_prefix_run " H:ident : tactic =>
  `(tactic|
    (intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
     change $H ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at hRun
     unfold $H at hRun
     obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
     dsimp only at h
     obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
     obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
     obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
     obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk hR1 hR2
     have pf : PFrame (AccountView.dataPtr (u.b.slotPtr 0)) (AccountView.dataPtr (u.b.slotPtr 1))
       (AccountView.dataPtr (u.b.slotPtr 2)) := u.pf))

/-- **Op 17**: `claimResolved` discharges `HandlerPres`. -/
theorem handleClaimResolved_pres (w : TypedWorld) : HandlerPres w .claimResolved := by
  dmp_prefix_run Core.TradeAndLiqOps.handleClaimResolved
  generalize hs0 : serializeTxWithCpi c metas signers ix w.progId hCpi = s0 at h
  svm_peel_all h
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hs, -⟩ := TypedKernelInvPfl.findLegLoop_pure _ _ _ _ _ _ _ rfl hFind
  subst sF
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 2 svm_peel_step h
  iterate 3 replace h := SvmPeel.bind_loadU64_ok h
  subst hs0
  have hCert : TxCertS (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
    rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨pay, st, hPay, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hPay
      exact claim_tail_cert pf hi _ _ h
    · obtain ⟨pay, st, hPay, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      have hSp := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi (k := 8)
        (by omega)
      exact txcert_stack pf (mulDiv64_step hSp hPay).2.2.2.1 (claim_tail_cert pf hi _ _ h)
  exact dmp_stepFacts w hCpi hInv u hCert.toCert .claimResolved

/-! ### Op 10 (`refreshLeg`) -/

theorem o10_txcert_refl (s : SvmState) (d m p : Ptr) : TxCertS s s d m p :=
  ⟨MemStackOr.refl _ _, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun hI hC => KeepsInv.refl hI hC, id⟩

/-- Account memory (at and above `STACK_MEM_HI`) is unchanged. -/
private def AccMemUnchanged (s s' : SvmState) : Prop :=
  memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)

/-- A frame confined below the entry stack pointer leaves account memory unchanged. -/
private theorem accMem_of_below {s s' : SvmState} {k : Nat} (hSp : StackRoom s k)
    (h : TypedTradeWire3.MemBelowSpOr s s' (fun _ => False)) : AccMemUnchanged s s' :=
  fun x hx => h x fun h => h.elim (fun h => hx (Nat.lt_of_lt_of_le h hSp.2)) False.elim

/-- The kernel `getClockSlot`: a bounded stack-only step. -/
theorem o10_clk {r : UInt64} {s s' : SvmState} (hSp : StackRoom s 41)
    (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') : StepOK s s' 40 := by
  obtain ⟨-, hs⟩ := TypedTradeWire3.getClockSlot_stepB hSp h
  exact StepOK.ofStack hs.1 (accMem_of_below hSp hs.2.1) hs.2.2

/-- Outcome shape without the market invariant: exact `Ctx`, `active` kept, lock-delta, bounded stack drop. -/
def OGO (d m p lp : Ptr) (s s' : SvmState) (H : PortfolioHeader) (L : Leg) (k : Nat) : Prop :=
  ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg),
    Ctx s s' d m p lp D' M' H' L' ∧ L'.active = L.active ∧
    (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
      H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat) ∧
    StackStep s s' k

private theorem GuardedOut.ogo {d m p lp : Ptr} {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} {k : Nat} (h : GuardedOut d m p lp s s' D M H L k) : OGO d m p lp s s' H L k :=
  let ⟨D', M', H', L', c, _, a, dl, st⟩ := h
  ⟨D', M', H', L', c, a, dl, st⟩

theorem o10_tailK {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (h : tailK d m p slotIdx curSlot pp r0 s1 = .ok r s') :
    OGO d m p (legPtrAt p slotIdx) s1 s' H L (8 + 40) :=
  (tailK_preserves pf hi curSlot pp r0 r s1 s' hD hM hH hL hSp h).ogo

theorem o10_finK {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot kSide pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (h : finK d m p slotIdx curSlot kSide pp r0 s1 = .ok r s') :
    OGO d m p (legPtrAt p slotIdx) s1 s' H L (8 + 40) :=
  (finK_preserves pf hi curSlot kSide pp r0 r s1 s' hD hM hH hL hSp h).ogo

theorem o10_core {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    OGO d m p (legPtrAt p slotIdx) s s' H L (8 + (8 + 40)) :=
  (settleAndRefreshLeg_preserves pf hi curSlot ab s s' rr hD hM hH hL hSp h).ogo

theorem o10_first {s : SvmState} {p mid r : UInt64} (hFR : FirstRes (LegMatch s p mid) 0 r) (hi : r.toNat < 8) :
    (Leg.read s (legPtrAt p r)).active ≠ 0 := by
  rcases hFR with ⟨-, -, hP, -⟩ | ⟨hM, -⟩
  · exact hP.1
  · exact absurd (hM ▸ hi) (by decide)

/-- Probe branch: `set_bankruptMark` + `set_lastRefreshSlot` on the found leg after stack-only checks. -/
theorem o10_probe_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s sM s5 post : SvmState} (curSlot : UInt64) (hstep : MemStackOr s sM (fun _ => False))
    (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok () s5)
    (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) curSlot s5 = .ok () post) : TxCertS s post d m p := by
  have f := pf.leg hi
  have c1 := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).stackOnly f hstep
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
  rw [c1.rl] at r1
  have c2 := c1.wL f (by decide) (by decide) r1 w1
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h2
  rw [c2.rl] at r2
  have c3 := c2.wL f (by decide) (by decide) r2 w2
  exact txcert_of_ctx pf hi c3 (Mild.refl _ _ _) ⟨rfl, rfl⟩ (o10_txcert_refl post d m p)

/-- Normal branch: settle + free. -/
theorem o10_settle_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s4 post : SvmState} {curSlot rr : UInt64} (hSp : StackRoom s (40 + 8 + 8))
    (hA : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hSet : settleAndRefreshLeg d m p i curSlot false s = .ok rr s4)
    (hFree : freeLegIfEmpty p i s4 = .ok () post) : TxCertS s post d m p := by
  obtain ⟨D', M', H', L', c, k, hact, hd, -⟩ :=
    settleAndRefreshLeg_preserves pf hi curSlot false s s4 rr rfl rfl rfl rfl hSp hSet
  obtain ⟨-, -, hD4, hM4, -, -, hMS⟩ := TypedKernelInvPfl.freeLegIfEmpty_preserves_lockedMm pf hi s4 post hFree
  exact ⟨MemStackOr.trans_same (MemStackOr.weaken (fun x hx => TypedKernelInvPfl.wall_pflFoot pf hi hx) c.w)
      (MemStackOr.weaken (fun x hx => leg_foot pf hi hx) hMS),
    (settleAndRefreshLeg_id pf hi hSp hSet).1.trans (freeLegIfEmpty_id pf hi hFree),
    fun hI hC => hD4 ▸ hM4 ▸ c.rd ▸ c.rm ▸ k hI hC,
    fun hg => freeLegIfEmpty_gsum pf hi hFree (gsum_of_delta pf hi c rfl rfl hA hact hd hg)⟩

/-- **Op 10**: `refreshLeg` discharges `HandlerPres`. -/
theorem handleRefreshLeg_pres (w : TypedWorld) : HandlerPres w .refreshLeg := by
  dmp_prefix_run Core.TradeAndLiqOps.handleRefreshLeg
  generalize hs0 : serializeTxWithCpi c metas signers ix w.progId hCpi = s0 at h
  svm_peel_all h
  subst hs0
  have hCert : TxCertS (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
    obtain ⟨slot, sC, hClk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hR0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
      (k := 96) (by omega)
    have hSt := o10_clk (hR0.mono (by omega)) hClk
    have hSp : StackRoom sC (40 + 8 + 8) := StackStep.room_after (need := 40 + 8 + 8) (k := 40) hR0 hSt.1
    refine txcert_stack pf hSt.2.1 ?_
    svm_peel_all h
    obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hs, hFR⟩ := findLegLoop_spec (h := hFind)
    subst sF
    svm_peel_step h
    have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
    have hA := o10_first hFR hi
    svm_peel_step h
    have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by decide
    rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
    all_goals
      svm_peel_step h
      rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
      · svm_peel_step h
        rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
        all_goals
          svm_peel_step h
          obtain ⟨_, _, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
          obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec hdPos (hSp.mono (by omega)) hk
          svm_peel_all h
          exact o10_probe_cert pf hi _ hstep.2.1 ((storeU8_ok_iff _ _ _ _ _ _).mpr rfl) h
      · svm_peel_step h
        obtain ⟨rr, s4, hSet, hFree⟩ := (bind_ok_iff _ _ _ _ _).mp h
        exact o10_settle_cert pf hi hSp hA hSet hFree
  exact dmp_stepFacts w hCpi hInv u hCert.toCert .refreshLeg

theorem settleAndRefreshLeg_frame {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {curSlot : UInt64} {ab : Bool} {s s' : SvmState} {rr : UInt64} (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i curSlot ab s = .ok rr s') :
    MemStackOr s s' (PflFoot d m p) ∧ StackStep s s' 56 := by
  obtain ⟨D', M', H', L', c, -, -, hst⟩ :=
    o10_core pf hi curSlot ab s s' rr (D := Dex.read s d) (M := Market.read s m)
      (H := PortfolioHeader.read s p) (L := Leg.read s (legPtrAt p i)) rfl rfl rfl rfl hSp h
  exact ⟨MemStackOr.weaken (fun x hx => TypedKernelInvPfl.wall_pflFoot pf hi hx) c.w, hst⟩

/-! ### Op 13 (`clearDeadLeg`) -/

theorem o13_stack_cert {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (hS : MemStackOr s s' (fun _ => False)) : TxCert s s' d m p :=
  (txcert_stack pf hS (o10_txcert_refl s' d m p)).toCert

theorem o13_cond_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState}
    {D' : Dex} {M' : Market} {H' : PortfolioHeader} {L' : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D' M' H' L')
    (hH : H' = PortfolioHeader.read s p)
    (hL : L'.active = (Leg.read s (legPtrAt p i)).active ∧ L'.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm)
    (hK : MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) →
      KeepsInv (Dex.read s d) (Market.read s m) D' M') :
    MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) →
      KeepsInv (Dex.read s d) (Market.read s m) (Dex.read s' d) (Market.read s' m) ∧ (GSum s p → GSum s' p) :=
  fun hI hC => ⟨c.rd ▸ c.rm ▸ hK hI hC, gsum_ctx pf hi c (congrArg PortfolioHeader.totalLockedMm hH) hL⟩

theorem o13_room {s0 s : SvmState} {N need K : Nat} (hr : StackRoom s0 N) (hs : StackStep s0 s K)
    (h : need + K ≤ N) : StackRoom s need :=
  StackStep.room_after (hr.mono h) hs

/-- `settleAndRefreshLeg` step certificate (guarded by stack room). -/
theorem o13_settle_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {curSlot : UInt64} {ab : Bool} {s s' : SvmState} {rr : UInt64} (hSp : StackRoom s 56)
    (hA : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (h : settleAndRefreshLeg d m p i curSlot ab s = .ok rr s') :
    TxCert s s' d m p ∧ StackStep s s' 56 ∧
      (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active := by
  obtain ⟨D', M', H', L', c, k, hact, hd, hst⟩ :=
    settleAndRefreshLeg_preserves pf hi curSlot ab s s' rr rfl rfl rfl rfl hSp h
  exact ⟨⟨MemStackOr.weaken (fun x hx => TypedKernelInvPfl.wall_pflFoot pf hi hx) c.w,
    (settleAndRefreshLeg_id pf hi hSp h).1,
    fun hI hC => ⟨c.rd ▸ c.rm ▸ k hI hC, gsum_of_delta pf hi c rfl rfl hA hact hd⟩⟩, hst, c.rl ▸ hact⟩

/-- `closeSingleLegSide` step certificate. -/
theorem o13_close_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (sideLong : Bool) (rawB : UInt64) (w : Bool) {s s' : SvmState} (hSp : StackRoom s 16)
    (h : (if sideLong then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w
          else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) s
        = .ok () s') :
    TxCert s s' d m p ∧ StackStep s s' 16 ∧
      ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  obtain ⟨hF, hst⟩ := closeSingleLegSide_frame pf sideLong rawB w hSp h
  obtain ⟨hId, hLegs⟩ := closeSingleLegSide_id pf sideLong rawB w hSp h
  refine ⟨⟨MemStackOr.weaken (fun x hx => Or.inr (Or.inl hx)) hF, hId, fun hI hC => ?_⟩, hst, hLegs⟩
  obtain ⟨M', c, k, -⟩ :=
    closeSingleLegSide_preserves_inv pf hi sideLong rawB w s s' rfl rfl rfl rfl hSp hI hC h
  exact o13_cond_ctx pf hi c rfl ⟨rfl, rfl⟩ (fun _ _ => k) hI hC

theorem o13_sync_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s s' : SvmState} (hSp : StackRoom s 40) (hA : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (h : syncLegMargins m p i curSlot s = .ok () s') : TxCert s s' d m p := by
  obtain ⟨-, hG, -⟩ := syncLegMargins_gsum pf hi curSlot hSp hA h
  obtain ⟨-, hD, hM, -, hW⟩ := TypedKernelInvPfl.syncLegMargins_preserves_lockedMm pf hi curSlot s s' hSp h
  exact ⟨hW, (syncLegMargins_id pf hi hSp h).1, fun hI hC => ⟨hD.symm ▸ hM.symm ▸ KeepsInv.refl hI hC, hG⟩⟩

theorem o13_free_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} (h : freeLegIfEmpty p i s = .ok () s') : TxCert s s' d m p := by
  obtain ⟨-, -, hD, hM, -, -, hMS⟩ := TypedKernelInvPfl.freeLegIfEmpty_preserves_lockedMm pf hi s s' h
  exact ⟨MemStackOr.weaken (fun x hx => leg_foot pf hi hx) hMS, freeLegIfEmpty_id pf hi h,
    fun hI hC => ⟨hD.symm ▸ hM.symm ▸ KeepsInv.refl hI hC, freeLegIfEmpty_gsum pf hi h⟩⟩

/-- The tail of `handleClearDeadLeg` after the leg is closed on its side. -/
theorem o13_tail_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s post : SvmState} (hSp : StackRoom s 40) (hA : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (h : (do
      Leg.set_side (legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p i curSlot
      freeLegIfEmpty p i : SolanaM Unit) s = .ok () post) :
    TxCert s post d m p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s1 from s sp sp1
  stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s1 sp sp2
  sM (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk) as s3 from s2 sp sp3
  obtain ⟨_, s4, hk4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hL3 : (Leg.read s3 (legPtrAt p i)).active ≠ 0 := c.rl ▸ hA
  have hR : StackRoom s3 40 := by rwa [StackRoom, sp3, sp2, sp1]
  have hW : TxCert s s3 d m p :=
    ⟨MemStackOr.weaken (fun x hx => TypedKernelInvPfl.wall_pflFoot pf hi hx) c.w,
      ⟨by rw [c.rd], by rw [c.rm], by rw [c.rm], by rw [c.rh], by rw [c.rh]⟩,
      o13_cond_ctx pf hi c rfl ⟨rfl, rfl⟩ fun hI' hC' => ⟨hI', rfl, rfl, rfl, rfl, hC'⟩⟩
  exact hW.trans ((o13_sync_cert pf hi curSlot hR hL3 hk4).trans (o13_free_cert pf hi h))

/-- Everything after the freshness block of `handleClearDeadLeg` (`rawB`, `side`, `wd` are the loaded values). -/
def o13Rest (mData fData slotIdx curSlot rawB : UInt64) (side : UInt8) (wd : Bool) : SolanaM Unit := do
  if side == SIDE_LONG then
    closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB wd
  else
    closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB wd
  Leg.set_side (legPtrAt fData slotIdx) SIDE_FLAT
  Leg.set_rawBasis (legPtrAt fData slotIdx) 0
  let _ ← Market.sub_activeLegs mData 1
  syncLegMargins mData fData slotIdx curSlot
  freeLegIfEmpty fData slotIdx

theorem o13_rest_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot rawB : UInt64) (side : UInt8) (wd : Bool) {s post : SvmState}
    (hSp : StackRoom s 56) (hA : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (h : o13Rest m p i curSlot rawB side wd s = .ok () post) : TxCert s post d m p := by
  unfold o13Rest at h
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩ <;> obtain ⟨_, s4, hc, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h
  · obtain ⟨cc, hcs, hlegs⟩ := o13_close_cert pf hi true rawB wd (hSp.mono (by omega)) hc
    exact cc.trans (o13_tail_cert pf hi curSlot (o13_room hSp hcs (by omega)) (hlegs i hi ▸ hA) h4)
  · obtain ⟨cc, hcs, hlegs⟩ := o13_close_cert pf hi false rawB wd (hSp.mono (by omega)) hc
    exact cc.trans (o13_tail_cert pf hi curSlot (o13_room hSp hcs (by omega)) (hlegs i hi ▸ hA) h4)

/-! #### Freshness block: only the stack changes -/

theorem o13_vlfam_spec (pflData lp mkt progId curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s 24)
    (hok : verifyLegFreshAgainstMkt pflData lp mkt progId curSlot requireLocked s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' 24 := by
  have hs := TypedTradeWire3.verifyLegFreshAgainstMkt_stepB pflData lp mkt progId curSlot requireLocked hSp hok
  exact ⟨accMem_of_below hSp hs.2.1, hs.1⟩

theorem o13_findArr_pure (mktArr lpKey i count : UInt64) :
    PureM (findMktInArrLoop mktArr lpKey i count) :=
  TypedTradeWire3.findMktInArrLoop_pure mktArr lpKey i count

theorem o13_findTrail_pure (cur lpKey rem : UInt64) :
    PureM (findMktInTrailLoop cur lpKey rem) :=
  TypedTradeWire3.findMktInTrailLoop_pure cur lpKey rem

theorem o13_vlmf_spec (pflData lp freshCtx curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s 24)
    (hok : verifyLegMktFresh pflData lp freshCtx curSlot requireLocked s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' 24 := by
  have hs := TypedTradeWire3.verifyLegMktFresh_stepB pflData lp freshCtx curSlot requireLocked hSp hok
  exact ⟨accMem_of_below hSp hs.2.1, hs.1⟩

theorem o13_loop_stack (pflData freshCtx curSlot idx : UInt64) (rl : Bool) {s s' : SvmState}
    (hSp : StackRoom s ((MAX_LEGS - idx).toNat * 24))
    (h : checkAllLegsFreshLoop pflData freshCtx curSlot idx rl s = .ok () s') :
    MemStackOr s s' (fun _ => False) ∧ StackStep s s' ((MAX_LEGS - idx).toNat * 24) := by
  rw [checkAllLegsFreshLoop] at h
  split at h
  · obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨MemStackOr.refl _ _, StackStep.refl _ _⟩
  · rename_i hge
    have hn : idx.toNat < 8 := by
      simpa only [MathAuto.le_iff_toNat, c_max, Nat.not_le] using hge
    have := And.intro c1 c_max
    have inc := MathAuto.toNat_add_eq (a := idx) (b := 1) (by omega)
    have budget : (MAX_LEGS - (idx + 1)).toNat + 1 = (MAX_LEGS - idx).toNat := by
      rw [MathAuto.toNat_sub_eq (by omega), MathAuto.toNat_sub_eq (by omega)]
      omega
    have finish {mid : SvmState} (hm : MemStackOr s mid (fun _ => False)) (hs : StackStep s mid 24)
        (run : checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) rl mid = .ok () s') :
        MemStackOr s s' (fun _ => False) ∧ StackStep s s' ((MAX_LEGS - idx).toNat * 24) := by
      obtain ⟨mem, step⟩ := o13_loop_stack pflData freshCtx curSlot (idx + 1) rl
        (StackStep.room_after (hSp.mono (by omega)) hs) run
      exact ⟨by svm_frame, stackStep_mono (hs.trans step) (by omega)⟩
    have verify {mid : SvmState}
        (run : verifyLegMktFresh pflData (legPtrAt pflData idx) freshCtx curSlot rl s = .ok () mid) :=
      o13_vlmf_spec _ _ _ _ _ s mid (hSp.mono (by omega)) run
    simp only [Leg.get_active, Leg.get_side, Leg.get_lastRefreshSlot, Leg.get_bankruptMark,
      Leg.get_lockedMm, Leg.get_cachedMm] at h
    repeat first
      | exact finish (MemStackOr.refl _ _) (StackStep.refl _ _) h
      | (obtain ⟨_, _, hv, next⟩ := (bind_ok_iff ..).mp h
         exact finish (memStackOr_false_of_stack (verify hv).1) (verify hv).2 next)
      | svm_peel_step h
      | obtain ⟨_, h⟩ | ⟨_, h⟩ := dmp_ifRun h
termination_by (MAX_LEGS - idx).toNat
decreasing_by omega

theorem o13_alloc {n : UInt64} (hn : (n + 7) &&& 0xFFFFFFFFFFFFFFF8 = n) {s s1 : SvmState} {q : Ptr}
    (hr : StackRoom s n.toNat) (h : stackAlloc n s = .ok q s1) :
    q.toNat + n.toNat = s.stackSp.toNat ∧ s1.stackSp.toNat = q.toNat ∧ s1.mem = s.mem := by
  obtain ⟨hq, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h
  have := hr.1
  have e := UInt64.toNat_sub_of_le s.stackSp n (UInt64.le_iff_toNat_le.mpr hr.1)
  refine ⟨?_, rfl, rfl⟩
  rw [hq, hn, e]
  omega

theorem o13_store {q o v : UInt64} {s s1 : SvmState} (hq : q.toNat + o.toNat + 8 ≤ STACK_MEM_HI.toNat)
    (h : storeU64 q o v s = .ok () s1) :
    MemStackOr s s1 (fun _ => False) ∧ s1.stackSp.toNat = s.stackSp.toNat := by
  have hHI : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hadd : (q + o).toNat = q.toNat + o.toNat := (UInt64.toNat_add q o).trans (Nat.mod_eq_of_lt (by omega))
  exact ⟨WireAuto.CpiBufAuto.storeU64_stackOnly (by omega) h, by rw [storeU64_sp h]⟩

theorem o13_mso_of_mem {s s' : SvmState} {W : Ptr → Prop} (e : s'.mem = s.mem) : MemStackOr s s' W :=
  fun x _ => congrFun e x

theorem o13_fresh_branch {input mkt pfl progId fData curSlot : UInt64} {R : SolanaM Unit} {s post : SvmState}
    (hSp : StackRoom s 248)
    (h : (do
      let n ← Input.numAccounts input
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mkt
      let tc := if n > 3 then n - 3 else 0
      let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0  progId
      storeU64 freshCtx 8  mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 ts
      storeU64 freshCtx 32 tc
      checkAllLegsFreshLoop fData freshCtx curSlot 0 false
      R : SolanaM Unit) s = .ok () post) :
    ∃ s3, MemStackOr s s3 (fun _ => False) ∧ StackStep s s3 248 ∧ R s3 = .ok () post := by
  have : STACK_MEM_HI.toNat = 0x300000000 ∧ (8 : UInt64).toNat = 8 ∧ (40 : UInt64).toNat = 40 ∧
      (0 : UInt64).toNat = 0 ∧ (16 : UInt64).toNat = 16 ∧ (24 : UInt64).toNat = 24 ∧ (32 : UInt64).toNat = 32 ∧
      248 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hSp⟩
  bdn n s0 hk
  obtain rfl : s = s0 := (PureM.numAccounts input s n s0 hk).symm
  bdn q1 s1 hk
  obtain ⟨hq1, hsp1, hmem1⟩ := o13_alloc (n := 8) (by decide) (hSp.mono (by decide)) hk
  bdn _ s2 hk
  obtain ⟨hm2, hsp2⟩ := o13_store (by omega) hk
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals
    bdn ts s3 hk
    obtain rfl : s2 = s3 := by
      first | exact (PureM.nextCursor _ s2 ts s3 hk).symm | exact (PureM.pure _ s2 ts s3 hk).symm
    bdn q2 s4 hk
    obtain ⟨hq2, stackEq, hmem4⟩ := o13_alloc (n := 40) (by decide) ⟨by omega, by omega⟩ hk
    have frame : MemStackOr s s4 (fun _ => False) :=
      (o13_mso_of_mem hmem1).trans_same (hm2.trans_same (o13_mso_of_mem hmem4))
    iterate 5
      obtain ⟨_, mid, store, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨writes, same⟩ := o13_store (by omega) store
      replace frame : MemStackOr s mid (fun _ => False) := by svm_frame
      replace stackEq : mid.stackSp.toNat = q2.toNat := same.trans stackEq
    obtain ⟨_, after, hFresh, h⟩ := (bind_ok_iff ..).mp h
    have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
    obtain ⟨hmL, hstL⟩ := o13_loop_stack fData q2 curSlot 0 false (by
      rw [h192, StackRoom, stackEq]
      omega) hFresh
    rw [h192, StackStep] at hstL
    exact ⟨after, by svm_frame, ⟨by omega, by omega⟩, h⟩

theorem o13_getClockSlot_step (slotOut : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 41)
    (hok : Percolator.Core.Kernels.getClockSlot s = .ok slotOut s') :
    slotOut = s.slot ∧ AccMemUnchanged s s' ∧ StackStep s s' 40 := by
  obtain ⟨hr, hs⟩ := TypedTradeWire3.getClockSlot_stepB hSp hok
  exact ⟨hr, accMem_of_below hSp hs.2.1, hs.1⟩

theorem o13_clock {s s' : SvmState} {r : UInt64} (hSp : StackRoom s 41)
    (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') :
    MemStackOr s s' (fun _ => False) ∧ StackStep s s' 40 :=
  ⟨(o10_clk hSp h).2.1, (o10_clk hSp h).1⟩

theorem o13_find_active {p mid : UInt64} {s s' : SvmState} {r : UInt64} (hi : r.toNat < 8)
    (h : findLegLoop p mid 0 s = .ok r s') : (Leg.read s' (legPtrAt p r)).active ≠ 0 := by
  obtain ⟨rfl, hF⟩ := findLegLoop_spec _ _ _ _ _ _ h
  exact o10_first hF hi

/-- **Op 13**: `clearDeadLeg` discharges `HandlerPres`. -/
theorem handleClearDeadLeg_pres (w : TypedWorld) : HandlerPres w .clearDeadLeg := by
  dmp_prefix_run Core.TradeAndLiqOps.handleClearDeadLeg
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (Nat.le_refl _)
  bdn st _ hk
  obtain ⟨-, rfl⟩ := (Market.get_status_ok_iff _ _ _ _).mp hk
  svm_peel_step h
  bdn curSlot sc hClk
  obtain ⟨hClkM, hClkS⟩ := o13_clock (hSp0.mono (by omega)) hClk
  svm_peel_step h
  bdn slotIdx sF hFind
  obtain ⟨rfl, hFR⟩ := findLegLoop_spec _ _ _ _ _ _ hFind
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  have hAct := o10_first hFR hi
  svm_peel_step h
  bdn side _ hk
  obtain ⟨-, rfl⟩ := (Leg.get_side_ok_iff _ _ _ _).mp hk
  bdn rawB _ hk
  obtain ⟨-, rfl⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp hk
  svm_peel_step h
  bdn sf s2 hSettle
  obtain ⟨c2, hS2, hAct2⟩ := o13_settle_cert pf hi (o13_room hSp0 hClkS (by omega)) hAct hSettle
  have hCont : ∃ s3, MemStackOr s2 s3 (fun _ => False) ∧ StackStep s2 s3 248 ∧
      o13Rest (AccountView.dataPtr (u.b.slotPtr 1)) (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx curSlot rawB
        side (st == STATUS_WINDDOWN) s3 = .ok () sPost := by
    rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · exact o13_fresh_branch (input := ACC_MEM_LO) (mkt := u.b.slotPtr 1) (pfl := u.b.slotPtr 2)
        (progId := u.b.progIdPtr) (fData := AccountView.dataPtr (u.b.slotPtr 2)) (curSlot := curSlot)
        (o13_room hSp0 (hClkS.trans hS2) (by omega)) h
    · exact ⟨_, MemStackOr.refl _ _, StackStep.refl _ _, h⟩
  obtain ⟨s3, hm3, hst3, hRest⟩ := hCont
  exact dmp_stepFacts w hCpi hInv u ((o13_stack_cert pf hClkM).trans (c2.trans ((o13_stack_cert pf hm3).trans
    (o13_rest_cert pf hi curSlot rawB side _ (o13_room hSp0 ((hClkS.trans hS2).trans hst3) (by omega))
      (by rwa [Leg.read_eq_of_memStackOr (pf.leg hi).vl hm3 (fun _ _ h => h), hAct2]) hRest)))) .clearDeadLeg

end Percolator.Verify.TypedTradeWire1
