import Percolator.Verify.TypedWindDownLosingComplete
import Percolator.Verify.TypedPoolBucketBase
import Percolator.Verify.TypedTradeWire1
import LeanSVM.Verify.Hygiene

/-!
# Per-Market `oi <= rawBasis` (`OiLeRawMkt`) Base & `ROiRaw` Frame (Issue #135)

Defines `OiLeRawMkt` (`oiLong <= rawBasisLong` and `oiShort <= rawBasisShort`), its direct
implication `RawOi`, the chain-level invariant `AllMarketsOiLeRaw`, transport combinators,
the `ROiRaw`/`QOiRaw` frame on `[m + 208, m + 240)`, and the wind-down arithmetic law.
-/

namespace Percolator.Verify.TypedOiLeRawBase

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs TypedChainComposition TypedChainSums TypedMarketSumsTransport
open TypedTradeWire1 TypedGenesisNonFlatBacking TypedPoolBucketBase TypedWindDownLosingComplete
open AgaveAuto TxCommitFrame FrameAuto SymExec SvmPeel Classical

/-- Per-market invariant: open interest never exceeds raw basis on either side. -/
def OiLeRawMkt (m : Market) : Prop :=
  m.oiLong.toNat ≤ m.rawBasisLong.toNat ∧ m.oiShort.toNat ≤ m.rawBasisShort.toNat

/-- `OiLeRawMkt` implies `RawOi` (zero raw basis forces zero open interest on both sides). -/
theorem OiLeRawMkt.toRawOi {m : Market} (h : OiLeRawMkt m) : RawOi m := by
  refine ⟨fun hl => ?_, fun hs => ?_⟩
  · have h1 := h.1
    rw [hl, UInt64.toNat_zero] at h1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_zero]
    omega
  · have h2 := h.2
    rw [hs, UInt64.toNat_zero] at h2
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_zero]
    omega

/-- Chain-level invariant: every live market of `(prog, dex)` satisfies `OiLeRawMkt`. -/
def AllMarketsOiLeRaw (prog dex : Pubkey) (db : AccountDb) : Prop :=
  ∀ k a, MarketAt prog dex db k a → OiLeRawMkt (mktOf a)

theorem AllMarketsOiLeRaw.of_accts_eq {p d : Pubkey} {db post : AccountDb}
    (h : AllMarketsOiLeRaw p d db) (eq : post.accts = db.accts) : AllMarketsOiLeRaw p d post := by
  cases db
  cases eq
  exact h

theorem AllMarketsOiLeRaw.of_external {w : TypedWorld} {ext : Pubkey} {db post : AccountDb}
    (h : AllMarketsOiLeRaw w.progId w.dexKey db) (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    AllMarketsOiLeRaw w.progId w.dexKey post := by
  intro k a ha
  have magicNe : byteArrayReadU32 a.data 0 ≠ 0 :=
    fun e => absurd (ha.2.1.2.2.symm.trans e) (by decide)
  obtain ⟨old, _, ho, _, rfl⟩ := ext_backtrack ne step ha.1 ha.2.1.1 magicNe
  exact h k old ⟨ho, ha.2⟩

theorem AllMarketsOiLeRaw.of_initDex_genesis (w : TypedWorld)
    {c0 c1 : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1) :
    AllMarketsOiLeRaw w.progId w.dexKey c1 := by
  have f := (TypedGenesisReachable.genesis_initDex_establishes_globalInv w genesis step).2
  exact fun k a h => (f.noMarket k a h.1 h.2.1).elim

/-- Key-level transport predicate for `AllMarketsOiLeRaw`. -/
def OiKeyOk (p d : Pubkey) (post : AccountDb) (k : Pubkey) : Prop :=
  ∀ a, MarketAt p d post k a → OiLeRawMkt (mktOf a)

theorem oiKey_of_sized {p d k : Pubkey} {post : AccountDb} {a : ChainAcct} {sz : Nat}
    (ha : post.accts k = some a) (hsz : a.data.size = sz) (ne : sz ≠ Market.size.toNat) :
    OiKeyOk p d post k := by
  intro b hb
  cases Option.some.inj (ha.symm.trans hb.1)
  exact (ne (hsz.symm.trans hb.2.1.2.1)).elim

theorem oiKey_of_nonlive {p d k : Pubkey} {post : AccountDb}
    (no : ∀ a, post.accts k = some a → ¬ IsMktAcct p a) : OiKeyOk p d post k :=
  fun a ha => (no a ha.1 ha.2.1).elim

theorem oiKey_of_framed {p d k : Pubkey} {c post : AccountDb} {D : Pubkey → Prop}
    (h : AllMarketsOiLeRaw p d c) (fr : CreditFrame c post D) (clean : ¬ D k) :
    OiKeyOk p d post k := by
  intro b hb
  cases ha : c.accts k with
  | none =>
    have sz := (fr.absent k clean ha b hb.1).2
    exact ((by decide : (0 : Nat) ≠ 464) (sz.symm.trans hb.2.1.2.1)).elim
  | some a =>
    obtain ⟨b', hb', ho, hd⟩ := fr.present k a clean ha
    cases Option.some.inj (hb'.symm.trans hb.1)
    have liveA : MarketAt p d c k a := by
      have hm := hb.2
      simp only [IsMktAcct, mktOf, ho, hd] at hm
      exact ⟨ha, hm⟩
    have old := h k a liveA
    simpa only [mktOf, hd] using old

/-- Equality of the four OI / rawBasis fields between two markets. -/
def OiRawEq (M1 M2 : Market) : Prop :=
  M2.oiLong = M1.oiLong ∧ M2.oiShort = M1.oiShort ∧
  M2.rawBasisLong = M1.rawBasisLong ∧ M2.rawBasisShort = M1.rawBasisShort

theorem OiRawEq.toOiLeRaw {M1 M2 : Market} (eq : OiRawEq M1 M2) (h : OiLeRawMkt M1) :
    OiLeRawMkt M2 := by
  unfold OiLeRawMkt at *
  rw [eq.1, eq.2.1, eq.2.2.1, eq.2.2.2]
  exact h

/-- The four OI / rawBasis fields occupy the contiguous 32-byte span `[m + 208, m + 240)`. -/
def ROiRaw (m x : Ptr) : Prop :=
  inSpan (m + 208) 32 x

/-- Memory agreement on the 32-byte OI / rawBasis span. -/
def QOiRaw (m : Ptr) (s t : SvmState) : Prop :=
  ∀ x, ROiRaw m x → t.mem x = s.mem x

theorem QOiRaw.toEq {m : Ptr} (vm : SpanValid m Market.size) {s t : SvmState} (q : QOiRaw m s t) :
    OiRawEq (Market.read s m) (Market.read t m) := by
  have rd : ∀ (o : UInt64) (hfit : o.toNat + 8 ≤ Market.size.toNat),
      208 ≤ o.toNat → o.toNat + 8 ≤ 240 →
      t.readU64 (m + o) = s.readU64 (m + o) := by
    intro o hfit hlo hhi
    have nw208 := (vm.field_noWrap (off := 208) (w := 32) (by decide)).1
    have nw := vm.field_noWrap hfit
    have c208 : (208 : UInt64).toNat = 208 := rfl
    have c32 : (32 : UInt64).toNat = 32 := rfl
    exact readU64_eq_of_mem_agree nw.2.1 fun x hx => by
      apply q x
      unfold inSpanNat at hx
      unfold ROiRaw inSpan
      omega
  refine ⟨rd Market.oiLongOff (by decide) (by decide) (by decide),
    rd Market.oiShortOff (by decide) (by decide) (by decide),
    rd Market.rawBasisLongOff (by decide) (by decide) (by decide),
    rd Market.rawBasisShortOff (by decide) (by decide) (by decide)⟩

theorem clOiRaw {m : Ptr} (vm : SpanValid m Market.size) : Cl (ROiRaw m) (QOiRaw m) where
  ofMem h := h
  trans h1 h2 := fun x hx => (h2 x hx).trans (h1 x hx)
  nstack x hx := by
    have nw208 := (vm.field_noWrap (off := 208) (w := 32) (by decide)).1
    have hlo := vm.1
    unfold ROiRaw inSpan at hx
    omega

def NonOiRawOff (o w : UInt64) : Prop :=
  o.toNat + w.toNat ≤ Market.size.toNat ∧ (o.toNat + w.toNat ≤ 208 ∨ 240 ≤ o.toNat)

theorem safe_mkt_nonOiRaw {m o w : UInt64} (vm : SpanValid m Market.size) (h : NonOiRawOff o w) :
    (m + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (m + o) w x → ¬ ROiRaw m x := by
  have nw := vm.field_noWrap h.1
  have nw208 := (vm.field_noWrap (off := 208) (w := 32) (by decide)).1
  have c208 : (208 : UInt64).toNat = 208 := rfl
  have c32 : (32 : UInt64).toNat = 32 := rfl
  have h1 := h.2
  refine ⟨nw.2.1, fun x hx hr => ?_⟩
  unfold inSpan at hx
  unfold ROiRaw inSpan at hr
  omega

theorem safe_other_span_oiRaw {m b sz o w : UInt64} (vm : SpanValid m Market.size)
    (vb : SpanValid b sz) (hdisj : spansDisjoint b sz m Market.size)
    (hfit : o.toNat + w.toNat ≤ sz.toNat) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ ROiRaw m x := by
  have nw := vb.field_noWrap hfit
  refine ⟨nw.2.1, fun x hx hr => ?_⟩
  have hxb : inSpan b sz x := vb.inSpan_sub hfit hx
  have hxm : inSpan m Market.size x := vm.inSpan_sub (off := 208) (w := 32) (by decide) hr
  exact not_inSpan_of_spansDisjoint hdisj hxm hxb

theorem QOiRaw.of_memStackOr {m : Ptr} (vm : SpanValid m Market.size) {W : Ptr → Prop}
    {s t : SvmState} (f : MemStackOr s t W) (avoid : ∀ x, ROiRaw m x → ¬ W x) : QOiRaw m s t := by
  intro x hx
  have hlo := (clOiRaw vm).nstack x hx
  exact f x (not_or.mpr ⟨by omega, avoid x hx⟩)

theorem QOiRaw.of_stackOnly {m : Ptr} (vm : SpanValid m Market.size) {s t : SvmState}
    (f : MemStackOr s t (fun _ => False)) : QOiRaw m s t :=
  QOiRaw.of_memStackOr vm f fun _ _ h => h

theorem QOiRaw.of_disj_span {m b sz : Ptr} (vm : SpanValid m Market.size)
    (hdisj : spansDisjoint m Market.size b sz) {s t : SvmState}
    (f : MemStackOr s t (inSpan b sz)) : QOiRaw m s t :=
  QOiRaw.of_memStackOr vm f fun x hx hxb =>
    not_inSpan_of_spansDisjoint hdisj.symm (vm.inSpan_sub (off := 208) (w := 32) (by decide) hx) hxb

/-- Pure arithmetic law for wind-down proportional OI reduction: `oi <= r` is always preserved. -/
theorem wd_oi_sub_le_raw_sub {oi r rawB : Nat} (hle : oi ≤ r) (hfit : rawB ≤ r) :
    oi - (if oi = 0 ∨ r = 0 then 0 else if rawB = r then oi else rawB * oi / r) ≤ r - rawB := by
  by_cases hz : oi = 0 ∨ r = 0
  · simp only [hz, ↓reduceIte]
    omega
  · simp only [hz, ↓reduceIte]
    by_cases heq : rawB = r
    · simp only [heq, ↓reduceIte]
      omega
    · simp only [heq, ↓reduceIte]
      have hrPos : 0 < r := by omega
      by_cases hsum : oi + rawB ≤ r
      · exact Nat.le_trans (Nat.sub_le oi _) (by omega)
      · have hleDiv : oi + rawB - r ≤ rawB * oi / r := by
          rw [Nat.le_div_iff_mul_le hrPos]
          have h1 : (r - oi) * (r - rawB) + (r - oi) * rawB = (r - oi) * r := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hfit]
          have h2 : (r - oi) * r + oi * r = r * r := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hle]
          have h3 : (r - oi) * rawB + oi * rawB = r * rawB := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hle]
          have h4 : (oi + rawB - r) * r + r * r = oi * r + rawB * r := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.add_mul]
          have h5 : rawB * oi = oi * rawB := Nat.mul_comm rawB oi
          have h6 : rawB * r = r * rawB := Nat.mul_comm rawB r
          omega
        omega

#print axioms OiLeRawMkt.toRawOi
#print axioms AllMarketsOiLeRaw.of_initDex_genesis
#print axioms wd_oi_sub_le_raw_sub

end Percolator.Verify.TypedOiLeRawBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOiLeRawBase."
