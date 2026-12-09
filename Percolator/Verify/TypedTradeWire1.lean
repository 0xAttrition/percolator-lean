import LeanSVM
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedKernelInvPfl
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedTradeAndLiqSpecs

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

theorem stackStep_zero {s s' : SvmState} (e : s'.stackSp = s.stackSp) : StackStep s s' 0 := by
  unfold StackStep; rw [e]; omega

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
  by_cases hc : p
  · simp only [hc, ↓reduceIte]; exact hm.mono (by omega)
  · simp only [hc, ↓reduceIte]; exact hn.mono (by omega)

theorem IdK.of_pure {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {α : Type}
    {m : SolanaM α} (hp : PureM m) : IdK Q 0 m := by
  unfold IdK
  intro s a s' _ hok
  have := hp s a s' hok
  subst this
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
  exact ⟨hst, c.ofMem fun x hx => hmem x (by have := c.nstack x hx; omega)⟩

theorem IdK.mulDiv64Ceil {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) (a b d : UInt64) :
    IdK Q 8 (Math.mulDiv64Ceil a b d) := by
  unfold IdK
  intro s q s' hr hok
  obtain ⟨-, -, -, -, -, hst, hmem, -, -⟩ := mulDiv64Ceil_full_spec a b d q s s' (hr (by omega)) hok
  exact ⟨hst, c.ofMem fun x hx => hmem x (by have := c.nstack x hx; omega)⟩

theorem pure_pubkeyIsZero (p : Ptr) : PureM (pubkeyIsZero p) :=
  fun _ _ _ h => Percolator.Core.Kernels.Specs.InvMkt.sw_pubkeyIsZero_state h

/-! ### Identity byte spans -/

/-- Byte-level identity read lemmas. -/
theorem rd32_eq {s s' : SvmState} {q : Ptr} (hnw : q.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ x, inSpan q 4 x → s'.mem x = s.mem x) : s'.readU32 q = s.readU32 q :=
  readU32_eq_of_mem_agree hnw fun x hx => h x ⟨hx.1, by have : (4 : UInt64).toNat = 4 := rfl; have := hx.2; omega⟩

theorem rdPk_eq {s s' : SvmState} {q : Ptr} (hnw : q.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ x, inSpan q 32 x → s'.mem x = s.mem x) : readPubkey s' q = readPubkey s q :=
  readPubkey_eq_of_mem_agree hnw fun x hx => h x ⟨hx.1, by have : (32 : UInt64).toNat = 32 := rfl; have := hx.2; omega⟩

theorem rd8_eq {s s' : SvmState} {q : Ptr}
    (h : ∀ x, inSpan q 1 x → s'.mem x = s.mem x) : s'.readU8 q = s.readU8 q :=
  readU8_eq_of_mem_agree fun x hx => h x ⟨hx.1, by have : (1 : UInt64).toNat = 1 := rfl; have := hx.2; omega⟩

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
    DMId s1 s3 d m p := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  obtain ⟨b1, b2, b3, b4, b5⟩ := h'
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩


theorem inSpan_nat {b sz off w x : UInt64} (hv : SpanValid b sz) (hfit : off.toNat + w.toNat ≤ sz.toNat) :
    inSpan (b + off) w x ↔ (b.toNat + off.toNat ≤ x.toNat ∧ x.toNat < b.toNat + off.toNat + w.toNat) := by
  have := (hv.field_noWrap hfit).1
  unfold inSpan; rw [this]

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
  have h1 := c_pfl
  rcases h with h | h | h | h
  · left; unfold inSpan at h; omega
  · right; left
    rw [inSpan_nat pf.vd (by decide)] at h; have := n_dmagic; have := c4; omega
  · right; right; left
    rw [inSpan_nat pf.vm (by decide)] at h; have := n_mmagic; have := c4; omega
  · right; right; right
    rw [inSpan_nat pf.vm (by decide)] at h; have := n_mdex; have := c32; omega

theorem cl2 {d m p : Ptr} (pf : PFrame d m p) : Cl (R2 d m p) (Q2 d m p) where
  ofMem h := h
  trans h1 h2 := fun x hx => (h2 x hx).trans (h1 x hx)
  nstack x hx := by
    have hp := pf.vp.1
    have a1 := pf.vd.field_noWrap (off := Dex.magicOff) (w := 4) (by decide)
    have a2 := pf.vm.field_noWrap (off := Market.magicOff) (w := 4) (by decide)
    have a3 := pf.vm.field_noWrap (off := Market.dexOff) (w := 32) (by decide)
    rcases hx with h | h | h | h <;> unfold inSpan at h <;> omega

theorem safe2D {d m p : Ptr} (pf : PFrame d m p) (o w : UInt64)
    (h : 4 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 136) :
    (d + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (d + o) w x → ¬ R2 d m p x := by
  have hfit : o.toNat + w.toNat ≤ Dex.size.toNat := by have := c_dex; omega
  refine ⟨(pf.vd.field_noWrap hfit).2.1, fun x hx hR => ?_⟩
  rw [inSpan_nat pf.vd hfit] at hx
  have := pf.dm; have := pf.dp; have := c_dex; have := c_mkt; have := c_pfl
  unfold spansDisjoint at *
  rcases R2.nat pf hR with h | h | h | h <;> omega

theorem safe2M {d m p : Ptr} (pf : PFrame d m p) (o w : UInt64)
    (h : 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 16 ∨ 48 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 464) :
    (m + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (m + o) w x → ¬ R2 d m p x := by
  have hfit : o.toNat + w.toNat ≤ Market.size.toNat := by have := c_mkt; omega
  refine ⟨(pf.vm.field_noWrap hfit).2.1, fun x hx hR => ?_⟩
  rw [inSpan_nat pf.vm hfit] at hx
  have := pf.dm; have := pf.mp; have := c_dex; have := c_mkt; have := c_pfl
  unfold spansDisjoint at *
  rcases R2.nat pf hR with h | h | h | h <;> omega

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

macro "ikunf0" : tactic => `(tactic| try simp only [Dex.get_magic, Dex.set_magic, Dex.get_version, Dex.set_version, Dex.get_vaultBump, Dex.set_vaultBump, Dex.get_decimals, Dex.set_decimals, Dex.get_allowFreeze, Dex.set_allowFreeze, Dex.get_nextMarketId, Dex.set_nextMarketId, Dex.add_nextMarketId, Dex.sub_nextMarketId, Dex.get_nextPortfolioId, Dex.set_nextPortfolioId, Dex.add_nextPortfolioId, Dex.sub_nextPortfolioId, Dex.get_vaultBalance, Dex.set_vaultBalance, Dex.add_vaultBalance, Dex.sub_vaultBalance, Dex.get_totalCapital, Dex.set_totalCapital, Dex.add_totalCapital, Dex.sub_totalCapital, Dex.get_totalInsurance, Dex.set_totalInsurance, Dex.add_totalInsurance, Dex.sub_totalInsurance, Dex.get_totalResidual, Dex.set_totalResidual, Dex.add_totalResidual, Dex.sub_totalResidual, Dex.get_totalRewards, Dex.set_totalRewards, Dex.add_totalRewards, Dex.sub_totalRewards, Dex.get_totalBuffer, Dex.set_totalBuffer])

macro "ikunf1" : tactic => `(tactic| try simp only [Dex.add_totalBuffer, Dex.sub_totalBuffer, Market.get_magic, Market.set_magic, Market.get_status, Market.set_status, Market.get_maxFrontBps, Market.set_maxFrontBps, Market.get_marketId, Market.set_marketId, Market.add_marketId, Market.sub_marketId, Market.get_markPrice, Market.set_markPrice, Market.add_markPrice, Market.sub_markPrice, Market.get_lastOracleSlot, Market.set_lastOracleSlot, Market.add_lastOracleSlot, Market.sub_lastOracleSlot, Market.get_windDownSlot, Market.set_windDownSlot, Market.add_windDownSlot, Market.sub_windDownSlot, Market.get_exitWindow, Market.set_exitWindow, Market.add_exitWindow, Market.sub_exitWindow, Market.get_maxStaleness, Market.set_maxStaleness, Market.add_maxStaleness, Market.sub_maxStaleness, Market.get_imBps, Market.set_imBps, Market.add_imBps, Market.sub_imBps, Market.get_mmBps, Market.set_mmBps, Market.add_mmBps, Market.sub_mmBps])

macro "ikunf2" : tactic => `(tactic| try simp only [Market.get_liqFeeBps, Market.set_liqFeeBps, Market.add_liqFeeBps, Market.sub_liqFeeBps, Market.get_tradeFeeBps, Market.set_tradeFeeBps, Market.add_tradeFeeBps, Market.sub_tradeFeeBps, Market.get_maxMoveBps, Market.set_maxMoveBps, Market.add_maxMoveBps, Market.sub_maxMoveBps, Market.get_maxOi, Market.set_maxOi, Market.add_maxOi, Market.sub_maxOi, Market.get_realizedPool, Market.set_realizedPool, Market.add_realizedPool, Market.sub_realizedPool, Market.get_insurance, Market.set_insurance, Market.add_insurance, Market.sub_insurance, Market.get_totalPosPnl, Market.set_totalPosPnl, Market.add_totalPosPnl, Market.sub_totalPosPnl, Market.get_totalInsShares, Market.set_totalInsShares, Market.add_totalInsShares, Market.sub_totalInsShares, Market.get_oiLong, Market.set_oiLong, Market.add_oiLong, Market.sub_oiLong, Market.get_oiShort, Market.set_oiShort, Market.add_oiShort, Market.sub_oiShort])

macro "ikunf3" : tactic => `(tactic| try simp only [Market.get_rawBasisLong, Market.set_rawBasisLong, Market.add_rawBasisLong, Market.sub_rawBasisLong, Market.get_rawBasisShort, Market.set_rawBasisShort, Market.add_rawBasisShort, Market.sub_rawBasisShort, Market.get_adlLong, Market.set_adlLong, Market.add_adlLong, Market.sub_adlLong, Market.get_adlShort, Market.set_adlShort, Market.add_adlShort, Market.sub_adlShort, Market.get_kLong, Market.set_kLong, Market.add_kLong, Market.sub_kLong, Market.get_kShort, Market.set_kShort, Market.add_kShort, Market.sub_kShort, Market.get_resolvedNum, Market.set_resolvedNum, Market.add_resolvedNum, Market.sub_resolvedNum, Market.get_resolvedDen, Market.set_resolvedDen, Market.add_resolvedDen, Market.sub_resolvedDen, Market.get_activeLegs, Market.set_activeLegs, Market.add_activeLegs, Market.sub_activeLegs, Market.get_minMm, Market.set_minMm, Market.add_minMm, Market.sub_minMm])

macro "ikunf4" : tactic => `(tactic| try simp only [Market.get_rewardAccrued, Market.set_rewardAccrued, Market.add_rewardAccrued, Market.sub_rewardAccrued, Market.get_fundingCfg, Market.set_fundingCfg, Market.add_fundingCfg, Market.sub_fundingCfg, Market.get_premiumEwma, Market.set_premiumEwma, Market.add_premiumEwma, Market.sub_premiumEwma, Market.get_insFronted, Market.set_insFronted, Market.add_insFronted, Market.sub_insFronted, Market.get_buffer, Market.set_buffer, Market.add_buffer, Market.sub_buffer, Market.get_cumFronted, Market.set_cumFronted, Market.add_cumFronted, Market.sub_cumFronted, Market.get_cumRepaid, Market.set_cumRepaid, Market.add_cumRepaid, Market.sub_cumRepaid, Market.get_cumBadDebtPaid, Market.set_cumBadDebtPaid, Market.add_cumBadDebtPaid, Market.sub_cumBadDebtPaid, PortfolioHeader.get_magic, PortfolioHeader.set_magic, PortfolioHeader.get_legCount, PortfolioHeader.set_legCount, PortfolioHeader.get_portfolioId, PortfolioHeader.set_portfolioId, PortfolioHeader.add_portfolioId, PortfolioHeader.sub_portfolioId])

macro "ikunf5" : tactic => `(tactic| try simp only [PortfolioHeader.get_totalLockedMm, PortfolioHeader.set_totalLockedMm, PortfolioHeader.add_totalLockedMm, PortfolioHeader.sub_totalLockedMm, PortfolioHeader.get_capital, PortfolioHeader.set_capital, PortfolioHeader.add_capital, PortfolioHeader.sub_capital, PortfolioHeader.get_totalMm, PortfolioHeader.set_totalMm, PortfolioHeader.add_totalMm, PortfolioHeader.sub_totalMm, PortfolioHeader.get_totalIm, PortfolioHeader.set_totalIm, PortfolioHeader.add_totalIm, PortfolioHeader.sub_totalIm, Leg.get_active, Leg.set_active, Leg.get_side, Leg.set_side, Leg.get_bankruptMark, Leg.set_bankruptMark, Leg.get_postOracle, Leg.set_postOracle, Leg.get_marketId, Leg.set_marketId, Leg.add_marketId, Leg.sub_marketId, Leg.get_rawBasis, Leg.set_rawBasis, Leg.add_rawBasis, Leg.sub_rawBasis, Leg.get_entryK, Leg.set_entryK, Leg.add_entryK, Leg.sub_entryK, Leg.get_posPnl, Leg.set_posPnl, Leg.add_posPnl, Leg.sub_posPnl])

macro "ikunf6" : tactic => `(tactic| try simp only [Leg.get_cachedMm, Leg.set_cachedMm, Leg.add_cachedMm, Leg.sub_cachedMm, Leg.get_cachedIm, Leg.set_cachedIm, Leg.add_cachedIm, Leg.sub_cachedIm, Leg.get_lastRefreshSlot, Leg.set_lastRefreshSlot, Leg.add_lastRefreshSlot, Leg.sub_lastRefreshSlot, Leg.get_lockedMm, Leg.set_lockedMm, Leg.add_lockedMm, Leg.sub_lockedMm])

/-- Unfold all typed field accessors to raw loads/stores. -/
macro "ikunf" : tactic => `(tactic| (ikunf0; ikunf1; ikunf2; ikunf3; ikunf4; ikunf5; ikunf6))

theorem IdK.store64_2 {d m p b o v : UInt64} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p))
    (h : Sf2 d m b o 8) : IdK (Q2 d m p) 0 (storeU64 b o v) := by
  have := safe2 pf h; exact IdK.store64 c (by have := this.1; rwa [c8] at this) this.2

theorem IdK.add64_2 {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p))
    (h : Sf2 d m b o 8) : IdK (Q2 d m p) 0 (addU64AtErr b o dd e) := by
  have := safe2 pf h; exact IdK.add64 c (by have := this.1; rwa [c8] at this) this.2

theorem IdK.sub64_2 {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p))
    (h : Sf2 d m b o 8) : IdK (Q2 d m p) 0 (subU64At b o dd e) := by
  have := safe2 pf h; exact IdK.sub64 c (by have := this.1; rwa [c8] at this) this.2

theorem IdK.store8_2 {d m p b o : UInt64} {v : UInt8} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p))
    (h : Sf2 d m b o 1) : IdK (Q2 d m p) 0 (storeU8 b o v) := by
  have := safe2 pf h; exact IdK.store8 c this.2

macro "sf2" : tactic => `(tactic| (unfold Sf2; first
    | (left; exact ⟨rfl, by decide⟩) | (right; exact ⟨rfl, by decide⟩)))

set_option hygiene false in
macro "ik2s" : tactic => `(tactic| first
    | with_reducible apply IdK.bind' c | with_reducible apply IdK.ite' | refine fun _ => ?_
    | (with_reducible apply IdK.store64_2 pf c; sf2)
    | (with_reducible apply IdK.add64_2 pf c; sf2)
    | (with_reducible apply IdK.sub64_2 pf c; sf2)
    | (with_reducible apply IdK.store8_2 pf c; sf2)
    | with_reducible exact IdK.of_pure c (PureM.loadU64 _ _) | with_reducible exact IdK.of_pure c (PureM.loadU8 _ _)
    | with_reducible exact IdK.of_pure c (pure_pubkeyIsZero _)
    | with_reducible exact IdK.of_pure c (PureM.pure _)
    | with_reducible exact IdK.of_pure c (PureM.loadU16 _ _)
    | with_reducible exact IdK.of_pure c (PureM.fail _) | with_reducible exact IdK.of_pure c (PureM.require _ _)
    | with_reducible exact IdK.of_pure c (PureM.checkedAdd64 _ _) | with_reducible exact IdK.of_pure c (PureM.checkedSub64 _ _)
    | with_reducible exact IdK.mulDiv64 c _ _ _ | with_reducible exact IdK.mulDiv64Ceil c _ _ _)

macro "ik2" : tactic => `(tactic| repeat ik2s)

theorem sweep_idk {d m p : Ptr} (pf : PFrame d m p) : IdK (Q2 d m p) 0 (sweepResolvedDust d m) := by
  have c := cl2 pf
  apply IdK.mono
  · unfold sweepResolvedDust; ikunf; ik2
  · omega





theorem IdK.run {α : Type} {Q : SvmState → SvmState → Prop} {k : Nat} {m : SolanaM α} (h : IdK Q k m)
    {s : SvmState} {a : α} {s' : SvmState} (hr : 0 < k → StackRoom s k) (hok : m s = .ok a s') :
    StackStep s s' k ∧ Q s s' := by
  unfold IdK at h; exact h s a s' hr hok

/-- A byte region inside the portfolio account yields equality of every leg read. -/
theorem legs_eq_of_pflBytes {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (h : ∀ x, inSpan p PflOff.size x → s'.mem x = s.mem x) :
    ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  intro j hj
  have fj := pf.leg hj
  have hL := legPtrAt_toNat pf hj
  refine Leg.read_eq_of_mem_agree fj.vl (fun x hx => (h x ?_).symm)
  have := c_pfl; have := c_leg
  unfold inSpan at hx ⊢; omega

theorem DMId.of_pflBytes {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (h : Q2 d m p s s') : DMId s s' d m p := by
  have vp : SpanValid p PortfolioHeader.size := pf.vp.mono (by decide)
  refine DMId.of_bytes pf.vd pf.vm vp ?_ ?_ ?_ ?_ ?_
  · exact fun x hx => h x (Or.inr (Or.inl hx))
  · exact fun x hx => h x (Or.inr (Or.inr (Or.inl hx)))
  · exact fun x hx => h x (Or.inr (Or.inr (Or.inr hx)))
  · exact fun x hx => h x (Or.inl (pf.vp.inSpan_sub (off := PortfolioHeader.magicOff) (w := 4) (by decide) hx))
  · exact fun x hx => h x (Or.inl (pf.vp.inSpan_sub (off := PortfolioHeader.dexOff) (w := 32) (by decide) hx))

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
  have c := cl2 pf
  apply IdK.mono
  · unfold closeSingleLegSide deriveAdlU64; ik2
  · omega

theorem close_idk_short {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) :
    IdK (Q2 d m p) 16 (closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) := by
  have c := cl2 pf
  apply IdK.mono
  · unfold closeSingleLegSide deriveAdlU64; ik2
  · omega

/-- **2.** `closeSingleLegSide` (either side) only writes `Market` size/ADL fields. -/
theorem closeSingleLegSide_id {d m p : Ptr} (pf : PFrame d m p) (sideLong : Bool) (rawB : UInt64) (w : Bool)
    {s s' : SvmState} (hSp : StackRoom s 16)
    (h : (if sideLong then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w
          else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) s = .ok () s') :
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
  rcases h with h | h | h | h | h | h
  · left
    rw [inSpan_nat f.vd (by decide)] at h; have := n_dmagic; have := c4; omega
  · right; left
    rw [inSpan_nat f.vm (by decide)] at h; have := n_mmagic; have := c4; omega
  · right; right; left
    rw [inSpan_nat f.vm (by decide)] at h; have := n_mdex; have := c32; omega
  · right; right; right; left
    rw [inSpan_nat f.vp (by decide)] at h; have := n_pmagic; have := c4; omega
  · right; right; right; right; left
    rw [inSpan_nat f.vp (by decide)] at h; have := n_pdex; have := c32; omega
  · right; right; right; right; right
    rw [inSpan_nat f.vl (by decide)] at h; have := n_lact; have := c1; omega

theorem cl1 {d m p lp : Ptr} (f : Frame d m p lp) : Cl (R1 d m p lp) (Q1 d m p lp) where
  ofMem h := by
    refine ⟨DMId.of_bytes f.vd f.vm f.vp ?_ ?_ ?_ ?_ ?_, ?_⟩
    · exact fun x hx => h x (Or.inl hx)
    · exact fun x hx => h x (Or.inr (Or.inl hx))
    · exact fun x hx => h x (Or.inr (Or.inr (Or.inl hx)))
    · exact fun x hx => h x (Or.inr (Or.inr (Or.inr (Or.inl hx))))
    · exact fun x hx => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
    · exact rd8_eq (q := lp + Leg.activeOff)
        (fun x hx => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))))
  trans h1 h2 := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  nstack x hx := by
    have hd := f.vd.1; have hm := f.vm.1; have hp := f.vp.1; have hl := f.vl.1
    have a1 := f.vd.field_noWrap (off := Dex.magicOff) (w := 4) (by decide)
    have a2 := f.vm.field_noWrap (off := Market.magicOff) (w := 4) (by decide)
    have a3 := f.vm.field_noWrap (off := Market.dexOff) (w := 32) (by decide)
    have a4 := f.vp.field_noWrap (off := PortfolioHeader.magicOff) (w := 4) (by decide)
    have a5 := f.vp.field_noWrap (off := PortfolioHeader.dexOff) (w := 32) (by decide)
    have a6 := f.vl.field_noWrap (off := Leg.activeOff) (w := 1) (by decide)
    rcases hx with h | h | h | h | h | h <;> unfold inSpan at h <;> omega

/-- Side condition: field `[o, o+w)` at base `b` lies in a mutable part of one of the four structs. -/
def Sf1 (d m p lp b o w : UInt64) : Prop :=
  (b = d ∧ 4 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 136) ∨
  (b = m ∧ 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 16 ∨ 48 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 464) ∨
  (b = p ∧ 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 24 ∨ 56 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 144) ∨
  (b = lp ∧ 1 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 104)

theorem safe1 {d m p lp b : Ptr} (f : Frame d m p lp) {o w : UInt64} (h : Sf1 d m p lp b o w) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ R1 d m p lp x := by
  have := f.dm; have := f.dp; have := f.dl; have := f.mp; have := f.ml; have := f.pl
  have := c_dex; have := c_mkt; have := c_hdr; have := c_leg
  unfold spansDisjoint at *
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have hfit : o.toNat + w.toNat ≤ Dex.size.toNat := by omega
    refine ⟨(f.vd.field_noWrap hfit).2.1, fun x hx hR => ?_⟩
    rw [inSpan_nat f.vd hfit] at hx
    rcases R1.nat f hR with h | h | h | h | h | h <;> omega
  · have hfit : o.toNat + w.toNat ≤ Market.size.toNat := by omega
    refine ⟨(f.vm.field_noWrap hfit).2.1, fun x hx hR => ?_⟩
    rw [inSpan_nat f.vm hfit] at hx
    rcases R1.nat f hR with h | h | h | h | h | h <;> omega
  · have hfit : o.toNat + w.toNat ≤ PortfolioHeader.size.toNat := by omega
    refine ⟨(f.vp.field_noWrap hfit).2.1, fun x hx hR => ?_⟩
    rw [inSpan_nat f.vp hfit] at hx
    rcases R1.nat f hR with h | h | h | h | h | h <;> omega
  · have hfit : o.toNat + w.toNat ≤ Leg.size.toNat := by omega
    refine ⟨(f.vl.field_noWrap hfit).2.1, fun x hx hR => ?_⟩
    rw [inSpan_nat f.vl hfit] at hx
    rcases R1.nat f hR with h | h | h | h | h | h <;> omega

theorem IdK.store64_1 {d m p lp b o v : UInt64} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp))
    (h : Sf1 d m p lp b o 8) : IdK (Q1 d m p lp) 0 (storeU64 b o v) := by
  have := safe1 f h; exact IdK.store64 c (by have := this.1; rwa [c8] at this) this.2

theorem IdK.add64_1 {d m p lp b o dd e : UInt64} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp))
    (h : Sf1 d m p lp b o 8) : IdK (Q1 d m p lp) 0 (addU64AtErr b o dd e) := by
  have := safe1 f h; exact IdK.add64 c (by have := this.1; rwa [c8] at this) this.2

theorem IdK.sub64_1 {d m p lp b o dd e : UInt64} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp))
    (h : Sf1 d m p lp b o 8) : IdK (Q1 d m p lp) 0 (subU64At b o dd e) := by
  have := safe1 f h; exact IdK.sub64 c (by have := this.1; rwa [c8] at this) this.2

theorem IdK.store8_1 {d m p lp b o : UInt64} {v : UInt8} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp))
    (h : Sf1 d m p lp b o 1) : IdK (Q1 d m p lp) 0 (storeU8 b o v) := by
  have := safe1 f h; exact IdK.store8 c this.2

macro "sf1" : tactic => `(tactic| (unfold Sf1; first
    | (left; exact ⟨rfl, by decide⟩) | (right; left; exact ⟨rfl, by decide⟩)
    | (right; right; left; exact ⟨rfl, by decide⟩) | (right; right; right; exact ⟨rfl, by decide⟩)))

set_option hygiene false in
macro "ik1s" : tactic => `(tactic| first
    | with_reducible exact tail_idk pf hi _ _ _
    | with_reducible apply IdK.bind' c | with_reducible apply IdK.ite' | refine fun _ => ?_
    | (with_reducible apply IdK.store64_1 f c; sf1)
    | (with_reducible apply IdK.add64_1 f c; sf1)
    | (with_reducible apply IdK.sub64_1 f c; sf1)
    | (with_reducible apply IdK.store8_1 f c; sf1)
    | with_reducible exact IdK.of_pure c (PureM.loadU64 _ _) | with_reducible exact IdK.of_pure c (PureM.loadU8 _ _)
    | with_reducible exact IdK.of_pure c (pure_pubkeyIsZero _)
    | with_reducible exact IdK.of_pure c (PureM.pure _)
    | with_reducible exact IdK.of_pure c (PureM.loadU16 _ _)
    | with_reducible exact IdK.of_pure c (PureM.fail _) | with_reducible exact IdK.of_pure c (PureM.require _ _)
    | with_reducible exact IdK.of_pure c (PureM.checkedAdd64 _ _) | with_reducible exact IdK.of_pure c (PureM.checkedSub64 _ _)
    | with_reducible exact IdK.mulDiv64 c _ _ _ | with_reducible exact IdK.mulDiv64Ceil c _ _ _
    | exact cml_idk f _ | exact wos_idk f _ _
    | exact sfl_idk f _ _ _ | exact rfp_idk f _ _ _ _
    | exact rwp_idk f _ | exact mds_idk f _ _ _
    | exact mdcs_idk f _ _ _ | exact csg_idk f _ _
    | exact sync_idk pf hi _)

macro "ik1x" : tactic => `(tactic| (try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s; try ik1s))

macro "ik1" : tactic => `(tactic| (ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x; ik1x))

theorem cml_idk {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64) :
    IdK (Q1 d m p lp) 0 (creditMarketFromLoser d m capDeb) := by
  have c := cl1 f
  apply IdK.mono
  · unfold creditMarketFromLoser; ikunf; ik1
  · omega

theorem wos_idk {d m p lp : Ptr} (f : Frame d m p lp) (sf : UInt64) (ab : Bool) :
    IdK (Q1 d m p lp) 0 (writeOffShortfall d m sf ab) := by
  have c := cl1 f
  apply IdK.mono
  · unfold writeOffShortfall; ikunf; ik1
  · omega

theorem sfl_idk {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (ab : Bool) :
    IdK (Q1 d m p lp) 0 (settleFirewallLoss d m p lp posPnl loss ab) := by
  have c := cl1 f
  apply IdK.mono
  · unfold settleFirewallLoss; ikunf; ik1
  · omega

theorem rfp_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b c' e : UInt64) :
    IdK (Q1 d m p lp) 0 (realizeFrontedPnl d m p a b c' e) := by
  have c := cl1 f
  apply IdK.mono
  · unfold realizeFrontedPnl; ikunf; ik1
  · omega

theorem rwp_idk {d m p lp : Ptr} (f : Frame d m p lp) (pp : UInt64) :
    IdK (Q1 d m p lp) 8 (realizeWinnerPnl d m p pp) := by
  have c := cl1 f
  apply IdK.mono
  · unfold realizeWinnerPnl; ikunf; ik1
  · omega

theorem mds_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b dd : UInt64) :
    IdK (Q1 d m p lp) 8 (mulDiv64Sat a b dd) := by
  have c := cl1 f
  apply IdK.mono
  · unfold mulDiv64Sat; ikunf; ik1
  · omega

theorem mdcs_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b dd : UInt64) :
    IdK (Q1 d m p lp) 8 (mulDiv64CeilSat a b dd) := by
  have c := cl1 f
  apply IdK.mono
  · unfold mulDiv64CeilSat; ikunf; ik1
  · omega

theorem csg_idk {d m p lp : Ptr} (f : Frame d m p lp) (pp rg : UInt64) :
    IdK (Q1 d m p lp) 0 (creditSatGain m pp rg) := by
  have c := cl1 f
  apply IdK.mono
  · unfold creditSatGain; ikunf; ik1
  · omega

theorem sync_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) :
    IdK (Q1 d m p (legPtrAt p i)) 40 (syncLegMargins m p i curSlot) := by
  unfold IdK
  intro s a s' hr h
  have hr' := hr (by omega)
  obtain rfl : a = () := rfl
  exact ⟨TypedKernelInvPfl.syncLegMargins_stack pf hi curSlot s s' hr' h, syncLegMargins_id pf hi hr' h⟩

theorem tail_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot pp r0 : UInt64) :
    IdK (Q1 d m p (legPtrAt p i)) (8 + 40)
      (realizeWinnerPnl d m p pp >>= fun x => storeU64 (legPtrAt p i) Leg.posPnlOff x >>= fun _ =>
        syncLegMargins m p i curSlot >>= fun _ => pure r0) := by
  have f := pf.leg hi
  have c := cl1 f
  apply IdK.mono
  · apply IdK.bind' c
    · exact rwp_idk f _
    · refine fun _ => ?_
      apply IdK.bind' c
      · apply IdK.store64_1 f c; sf1
      · refine fun _ => ?_
        apply IdK.bind' c
        · exact sync_idk pf hi _
        · refine fun _ => ?_
          exact IdK.of_pure c (PureM.pure _)
  · omega

theorem settle_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    (ab : Bool) :
    IdK (Q1 d m p (legPtrAt p i)) (40 + 8 + 8) (settleAndRefreshLeg d m p i curSlot ab) := by
  have f := pf.leg hi
  have c := cl1 f
  apply IdK.mono
  · unfold settleAndRefreshLeg; ikunf; ik1
  · omega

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
  · have hfit : o.toNat + w.toNat ≤ Dex.size.toNat := by have := c_dex; omega
    exact ⟨(pf.vd.field_noWrap hfit).2.1, fun x hx => Or.inr (Or.inl ⟨ha, ⟨o, w⟩, hmem, hx⟩)⟩
  · have hfit : o.toNat + w.toNat ≤ Market.size.toNat := by have := c_mkt; omega
    exact ⟨(pf.vm.field_noWrap hfit).2.1, fun x hx => Or.inr (Or.inr ⟨⟨o, w⟩, hmem, hx⟩)⟩

theorem IdK.store64_3 {aD : Bool} {d m p b o v : UInt64} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m))
    (h : Sf3 aD d m b o 8) : IdK (Q3 aD d m) 0 (storeU64 b o v) := by
  have := safe3 pf h
  exact IdK.store64 c (by have := this.1; rwa [c8] at this) (fun x hx hR => hR (this.2 x hx))

theorem IdK.add64_3 {aD : Bool} {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m))
    (h : Sf3 aD d m b o 8) : IdK (Q3 aD d m) 0 (addU64AtErr b o dd e) := by
  have := safe3 pf h
  exact IdK.add64 c (by have := this.1; rwa [c8] at this) (fun x hx hR => hR (this.2 x hx))

theorem IdK.sub64_3 {aD : Bool} {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m))
    (h : Sf3 aD d m b o 8) : IdK (Q3 aD d m) 0 (subU64At b o dd e) := by
  have := safe3 pf h
  exact IdK.sub64 c (by have := this.1; rwa [c8] at this) (fun x hx hR => hR (this.2 x hx))

theorem IdK.store8_3 {aD : Bool} {d m p b o : UInt64} {v : UInt8} (pf : PFrame d m p)
    (c : Cl (R3 aD d m) (Q3 aD d m)) (h : Sf3 aD d m b o 1) : IdK (Q3 aD d m) 0 (storeU8 b o v) := by
  have := safe3 pf h
  exact IdK.store8 c (fun x hx hR => hR (this.2 x hx))

macro "sf3" : tactic => `(tactic| (unfold Sf3; first
    | (left; exact ⟨rfl, rfl, by decide, by decide⟩) | (right; exact ⟨rfl, by decide, by decide⟩)))

set_option hygiene false in
macro "ik3s" : tactic => `(tactic| first
    | with_reducible apply IdK.bind' c | with_reducible apply IdK.ite' | refine fun _ => ?_
    | (with_reducible apply IdK.store64_3 pf c; sf3)
    | (with_reducible apply IdK.add64_3 pf c; sf3)
    | (with_reducible apply IdK.sub64_3 pf c; sf3)
    | (with_reducible apply IdK.store8_3 pf c; sf3)
    | with_reducible exact IdK.of_pure c (PureM.loadU64 _ _) | with_reducible exact IdK.of_pure c (PureM.loadU8 _ _)
    | with_reducible exact IdK.of_pure c (pure_pubkeyIsZero _)
    | with_reducible exact IdK.of_pure c (PureM.pure _)
    | with_reducible exact IdK.of_pure c (PureM.loadU16 _ _)
    | with_reducible exact IdK.of_pure c (PureM.fail _) | with_reducible exact IdK.of_pure c (PureM.require _ _)
    | with_reducible exact IdK.of_pure c (PureM.checkedAdd64 _ _) | with_reducible exact IdK.of_pure c (PureM.checkedSub64 _ _)
    | with_reducible exact IdK.mulDiv64 c _ _ _ | with_reducible exact IdK.mulDiv64Ceil c _ _ _)

macro "ik3" : tactic => `(tactic| repeat ik3s)

theorem sweep_idk3 {d m p : Ptr} (pf : PFrame d m p) : IdK (Q3 true d m) 0 (sweepResolvedDust d m) := by
  have c := cl3 true d m
  apply IdK.mono
  · unfold sweepResolvedDust; ikunf; ik3
  · omega

theorem close_idk3_long {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) :
    IdK (Q3 false d m) 16 (closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w) := by
  have c := cl3 false d m
  apply IdK.mono
  · unfold closeSingleLegSide deriveAdlU64; ik3
  · omega

theorem close_idk3_short {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) :
    IdK (Q3 false d m) 16 (closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) := by
  have c := cl3 false d m
  apply IdK.mono
  · unfold closeSingleLegSide deriveAdlU64; ik3
  · omega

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
      s.readU64 (acc + ABI.accDataLenOffset) = sz ∧ s.readU32 (AccountView.dataPtr acc) = mg ∧ s' = s := by
  unfold checkOwnedMagic checkOwned checkMagic AccountView.dataLen AccountView.readDataU32 at h
  simp only [bind_ok_iff, rawLoadU64_ok_iff, rawLoadU32_ok_iff, require_ok_iff, beq_iff_eq] at h
  obtain ⟨_, s1, ⟨_, s2, hk, _, _, ⟨rfl, rfl⟩, hl, rfl⟩, _, _, ⟨hm, rfl⟩, hmg, rfl⟩ := h
  obtain ⟨hk, rfl⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hk
  refine ⟨hk, hl, ?_, rfl⟩
  rw [← hmg, hm]; rfl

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
  unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [h]

/-- One owned+magic slot of the prefix. -/
theorem dmp_slot (hCpi : VerifyCpiHandler) (b : TxSlotBundle c metas signers ix progId 3) (i : Fin 3)
    (hnd : b.nonDup i = true) {sz : UInt64} {mg : UInt32} {err : UInt64} (hge : 4 ≤ sz.toNat) {s s' : SvmState}
    (hs : s = serializeTxWithCpi c metas signers ix progId hCpi)
    (h : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz mg err s = .ok () s') :
    s' = s ∧ ∃ a : ChainAcct, c.accts (b.key i) = some a ∧ a.owner = progId ∧ a.data.size = sz.toNat ∧
      byteArrayReadU32 a.data 0 = mg ∧ SpanValid (b.dataPtr i.val) sz := by
  obtain ⟨hk, hl, hm, rfl⟩ := dmp_checkOwnedMagic_ok h
  subst hs
  refine ⟨rfl, ?_⟩
  have hpid : readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr = progId :=
    by rw [serializeTxWithCpi_readPubkey]; exact b.lift_progId
  have hAg : ∀ x : UInt64, inSpanNat (b.slotPtr i.val) 92 x →
      (serializeTxWithCpi c metas signers ix progId hCpi).mem x = b.sPre.mem x :=
    fun x _ => congrFun (serializeTxWithCpi_mem c metas signers ix progId hCpi) x
  have hOw : accOwner (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr i.val) = progId :=
    hk.trans hpid
  have hLn : (serializeTxWithCpi c metas signers ix progId hCpi).readU64
      (b.slotPtr i.val + ABI.accDataLenOffset) = sz := hl
  have hMg : (serializeTxWithCpi c metas signers ix progId hCpi).readU32 (b.dataPtr i.val) = mg := hm
  exact b.unpack_owned_magic_slot_of_agree hnd hge hAg hOw hLn hMg



theorem dmp_wr (hCpi : VerifyCpiHandler) (b : TxSlotBundle c metas signers ix progId 3) (i : Fin 3)
    (hnd : b.nonDup i = true) {err : UInt64} {s' : SvmState}
    (h : requireWritable (b.slotPtr i.val) err (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () s') :
    metaIsWritable metas (b.key i) = true ∧ s' = serializeTxWithCpi c metas signers ix progId hCpi :=
  b.unpack_requireWritable_meta_of_eq (s := serializeTxWithCpi c metas signers ix progId hCpi) hnd rfl h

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
      s2 = serializeTxWithCpi c metas signers ix progId hCpi ∧ s3 = serializeTxWithCpi c metas signers ix progId hCpi := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  unfold Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack at hParse
  simp only [bind_ok_iff, pure_ok_iff] at hParse
  obtain ⟨⟨a0, a1, a2, ixS, pid'⟩, sP', hp, hr, rfl⟩ := hParse
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl, -, rfl⟩ := hr
  obtain ⟨rfl, hL, h0, h1, h2, -, hpid, m0, m1, m2⟩ := hv.parseStrict3_ok hp
  have hL3 : 3 ≤ metas.length := by rw [txAccSpecs_length] at hL; exact hL
  let b : TxSlotBundle c metas signers ix progId 3 :=
    mkStrictBundle hB hL3 (fun i => match i with | ⟨0, _⟩ => m0 | ⟨1, _⟩ => m1 | ⟨2, _⟩ => m2)
  have hnd : ∀ i : Fin 3, b.nonDup i = true := fun _ => rfl
  subst h0 h1 h2 hpid
  have hid : ∀ x : UInt64, (serializeTxWithCpi c metas signers ix progId hCpi).readU8 x = b.sPre.readU8 x :=
    fun x => rfl
  unfold DMPChecks at hChk
  obtain ⟨_, sA, hA, hChk⟩ := (bind_ok_iff _ _ _ _ _).mp hChk
  obtain ⟨wD, rfl⟩ := dmp_wr hCpi b 0 (hnd 0) hA
  obtain ⟨_, sB, hB', hChk⟩ := (bind_ok_iff _ _ _ _ _).mp hChk
  obtain ⟨wM, rfl⟩ := dmp_wr hCpi b 1 (hnd 1) hB'
  obtain ⟨_, sC, hC, hChk⟩ := (bind_ok_iff _ _ _ _ _).mp hChk
  obtain ⟨wP, rfl⟩ := dmp_wr hCpi b 2 (hnd 2) hC
  obtain ⟨_, sD, hD, hChk⟩ := (bind_ok_iff _ _ _ _ _).mp hChk
  obtain ⟨rfl, oD, hoD, ownD, szD, magD, svD⟩ := dmp_slot hCpi b 0 (hnd 0) (by decide) rfl hD
  obtain ⟨_, sE, hE, hChk⟩ := (bind_ok_iff _ _ _ _ _).mp hChk
  obtain ⟨rfl, oM, hoM, ownM, szM, magM, svM⟩ := dmp_slot hCpi b 1 (hnd 1) (by decide) rfl hE
  obtain ⟨rfl, oP, hoP, ownP, szP, magP, svP⟩ := dmp_slot hCpi b 2 (hnd 2) (by decide) rfl hChk
  obtain ⟨hm1, rfl⟩ := (Market.require_dex_ok_iff _ _ _ _ _).mp hR1
  obtain ⟨hp1, rfl⟩ := (PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp hR2
  have hk0 : readPubkey (serializeTxWithCpi c metas signers ix progId hCpi)
      (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 := by
    rw [serializeTxWithCpi_readPubkey]
    have h := b.lift_read_keyPtr (hnd 0)
    exact h
  have hAcD : b.acct 0 = oD := dmp_acct_eq b hoD
  have hAcM : b.acct 1 = oM := dmp_acct_eq b hoM
  have hAcP : b.acct 2 = oP := dmp_acct_eq b hoP
  have hKne : ∀ i j : Fin 3, i ≠ j → b.key i ≠ b.key j := fun i j hij => b.key_ne hij (hnd i) (hnd j)
  have hDsz : Dex.size.toNat ≤ (b.acct 0).data.size := by rw [hAcD, szD]; exact Nat.le_refl _
  have hMsz : Market.size.toNat ≤ (b.acct 1).data.size := by rw [hAcM, szM]; exact Nat.le_refl _
  have hPsz : PflOff.size.toNat ≤ (b.acct 2).data.size := by rw [hAcP, szP]; exact Nat.le_refl _
  have hmem := serializeTxWithCpi_mem c metas signers ix progId hCpi
  rw [dmp_mkt_mem hmem, dmp_rp_mem hmem] at hm1
  rw [dmp_hdr_mem hmem, dmp_rp_mem hmem] at hp1
  rw [dmp_rp_mem hmem] at hk0
  have hHsz : PortfolioHeader.size.toNat ≤ (b.acct 2).data.size := by
    rw [hAcP, szP]; decide
  have hdm := b.lift_disj_data (i := 0) (j := 1) (by decide) (hnd 0) (hnd 1) hDsz hMsz
  have hdp := b.lift_disj_data (i := 0) (j := 2) (by decide) (hnd 0) (hnd 2) hDsz hPsz
  have hmp := b.lift_disj_data (i := 1) (j := 2) (by decide) (hnd 1) (hnd 2) hMsz hPsz
  have hag : DataAgrees b.sPre (b.dataPtr 2) oP := by
    intro off hoff
    have h := (b.slot_info (hnd 2)).2.2.2.2.2.2.2.2.2 off (by rw [hAcP, szP]; exact hoff)
    rw [hAcP] at h
    exact h.symm
  have h1 := Dex.readBytes_eq_read_pre b (hnd 0) hDsz
  have h2 := Market.readBytes_eq_read_pre b (hnd 1) hMsz
  have h3 := PortfolioHeader.readBytes_eq_read_pre b (hnd 2) hHsz
  rw [hAcD] at h1
  rw [hAcM] at h2
  rw [hAcP] at h3
  refine ⟨⟨b, hnd, oD, oM, oP, hoD, hoM, hoP, ownD, ownM, ownP, szD, szM, szP, magD, magM, magP,
    wD, wM, wP, h1, h2, h3, hag, ?_, ?_, ⟨svD, svM, svP, hdm, hdp, hmp⟩, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hm1' : (Market.read b.sPre (b.dataPtr 1)).dex = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) := hm1
    have hk0' : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 := hk0
    exact hm1'.trans hk0'
  · have hp1' : (PortfolioHeader.read b.sPre (b.dataPtr 2)).dex = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) := hp1
    have hk0' : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 := hk0
    exact hp1'.trans hk0'
  · exact hKne 0 1 (by decide)
  · exact hKne 0 2 (by decide)
  · exact hKne 1 2 (by decide)


/-! ### S2 helpers: dirty footprint and post-commit accounts -/

theorem dmp_foot_dirty (u : DMPCtx c metas signers ix progId) {x : Ptr}
    (h : PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) x) :
    u.b.inDirtyDataSlots [0, 1, 2] x := by
  have aD := dmp_acct_eq u.b u.hD
  have aM := dmp_acct_eq u.b u.hM
  have aP := dmp_acct_eq u.b u.hP
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rcases h with h | h | h
  · have hi := inFieldSpans_inSpan u.pf.vd (by decide) h
    refine ⟨0, by simp, u.hnd 0, ?_⟩
    show inSpanNat (u.b.dataPtr 0) ((u.b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat) x
    unfold inSpan at hi; unfold inSpanNat; rw [aD, u.szD]; omega
  · have hi := inFieldSpans_inSpan u.pf.vm (by decide) h
    refine ⟨1, by simp, u.hnd 1, ?_⟩
    show inSpanNat (u.b.dataPtr 1) ((u.b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat) x
    unfold inSpan at hi; unfold inSpanNat; rw [aM, u.szM]; omega
  · refine ⟨2, by simp, u.hnd 2, ?_⟩
    show inSpanNat (u.b.dataPtr 2) ((u.b.acct 2).data.size + ABI.maxPermittedDataIncrease.toNat) x
    unfold inSpan at h; unfold inSpanNat; rw [aP, u.szP]; omega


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
  have hD := TypedCommitAndSplBridge.dexOf_commitTx_writable u.b hs0 hFrame (i := 0) (u.hnd 0) u.hD u.wD
    (by rw [u.szD]; exact Nat.le_refl _)
  have hM := TypedCommitAndSplBridge.mktOf_commitTx_writable u.b hs0 hFrame (i := 1) (u.hnd 1) u.hM u.wM
    (by rw [u.szM]; exact Nat.le_refl _)
  have hP := TypedCommitAndSplBridge.pflLegs_commitTx_writable u.b hs0 hFrame (i := 2) (u.hnd 2) u.hP u.wP
    (by rw [u.szP, portfolioLayout_totalSize]; exact Nat.le_refl _)
  obtain ⟨aD, hcD, hED, hoD, hsD, hrD⟩ := hD
  obtain ⟨aM, hcM, hEM, hoM, hsM, hrM⟩ := hM
  obtain ⟨aP, hcP, -, hoP, hsP, hrP, hlP⟩ := hP
  refine ⟨aD, aM, aP, hcD, hoD.trans u.ownD, hsD.trans u.szD, ?_, hcM, hoM.trans u.ownM, hsM.trans u.szM, ?_,
    hcP, hoP.trans u.ownP, hsP.trans u.szP, hrP, hlP⟩
  · rw [hED] at hrD; exact hrD
  · rw [hEM] at hrM; exact hrM


theorem dmp_gsum_of_pflMmExact {a : ChainAcct} {s : SvmState} {p : Ptr}
    (hH : pflOf a = PortfolioHeader.read s p)
    (hL : ∀ j : Nat, j < 8 → legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j)))
    (h : PflMmExact a) : GSum s p := by
  unfold GSum TypedCommitAndSplBridge.svmActiveLegSum
  unfold PflMmExact Percolator.Verify.TypedChainComposition.legSum at h
  rw [← hH, h]
  have hM : MAX_LEGS.toNat = 8 := by unfold MAX_LEGS; rfl
  rw [hM]
  exact congrArg List.sum (List.map_congr_left fun j hj => by rw [hL j (List.mem_range.mp hj)])

theorem dmp_svmSum_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) :
    TypedCommitAndSplBridge.svmActiveLegSum s p = TypedCommitAndSplBridge.svmActiveLegSum s' p := by
  unfold TypedCommitAndSplBridge.svmActiveLegSum
  simp only [dmp_leg_mem h]

theorem dmp_pre_s0 (u : DMPCtx c metas signers ix progId) {s0 : SvmState} (hs0 : s0.mem = u.b.sPre.mem) :
    dexOf u.oD = Dex.read s0 (u.b.dataPtr 0) ∧ mktOf u.oM = Market.read s0 (u.b.dataPtr 1) ∧
    pflOf u.oP = PortfolioHeader.read s0 (u.b.dataPtr 2) ∧
    (Market.read s0 (u.b.dataPtr 1)).dex = u.b.key 0 ∧
    (PortfolioHeader.read s0 (u.b.dataPtr 2)).dex = u.b.key 0 ∧
    (∀ j : Nat, j < 8 → legOf u.oP j = Leg.read s0 (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j))) := by
  have hag : DataAgrees s0 (u.b.dataPtr 2) u.oP := fun off h => by rw [hs0]; exact u.agP off h
  have hHdr := Percolator.Verify.TypedKernelInvPfl.chain_hdr_eq_read u.pf.vp hag
  refine ⟨?_, ?_, hHdr, ?_, ?_, fun j hj => ?_⟩
  · rw [dmp_dex_mem hs0]; exact u.rdD
  · rw [dmp_mkt_mem hs0]; exact u.rdM
  · rw [dmp_mkt_mem hs0]; exact u.mktDex
  · rw [dmp_hdr_mem hs0]; exact u.pflDex
  · exact Percolator.Verify.TypedKernelInvPfl.chain_leg_eq_read u.pf.vp hag hj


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
theorem sz_dp : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat := by rw [portfolioLayout_totalSize]; decide
theorem sz_mp : Market.size.toNat ≠ portfolioLayout.totalSize.toNat := by rw [portfolioLayout_totalSize]; decide

theorem Env.postD (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) : IsDexAcct progId aD := by
  refine ⟨E.ownD, E.szD, ?_⟩
  rw [E.rdD, E.hId.1, ← E.oldD]; exact E.preD.2.2

theorem Env.postM (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) :
    IsMktAcct progId aM ∧ (mktOf aM).dex = (mktOf oM).dex := by
  refine ⟨⟨E.ownM, E.szM, ?_⟩, ?_⟩
  · rw [E.rdM, E.hId.2.1, ← E.oldM]; exact E.preM.2.2
  · rw [E.rdM, E.hId.2.2.1, ← E.oldM]

theorem Env.postP (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) :
    IsPflAcct progId aP ∧ (pflOf aP).dex = (pflOf oP).dex := by
  refine ⟨⟨E.ownP, by rw [portfolioLayout_totalSize]; exact E.szP, ?_⟩, ?_⟩
  · rw [E.rdP, E.hId.2.2.2.1, ← E.oldP]; exact E.preP.2.2
  · rw [E.rdP, E.hId.2.2.2.2, ← E.oldP]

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
  have hF2 : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) sPost (u.b.inDirtySlots [0, 1, 2]) :=
    MemStackOr.weaken (fun _ h => u.b.inDirtyDataSlots_sub_inDirtySlots h) hFrame
  refine commitTx_preserves_universal_acct_pred P hLam hEmpty c metas signers ix progId hCpi sPost
    (u.b.inDirtySlots [0, 1, 2]) u.b.hB hOld ?_ ?_
  · intro x hx hnW
    apply hF2 x
    rintro (hs | hw)
    · have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    · exact hnW hw
  · rintro k j hj hkj hnd hWrt ⟨x, hx, i, hiMem, hiNd, hxi⟩
    subst hkj
    have hI := serializeTx_slot_info c metas signers ix progId u.b.hB hj hnd
    have hx' := inSlotHeaderOrData_sub_inSlotFull hI.2.1 hx
    have hji : j = i.val := by
      apply Classical.byContradiction; intro hne
      exact inSlotFull_disjoint_of_ne c metas signers ix progId u.b.hB (Nat.lt_of_lt_of_le i.isLt u.b.hLen) hj
        (Ne.symm hne) (u.b.hNonDup i hiNd) hnd hx' hxi
    subst hji
    have hcommit := commitTx_writable_at_slot c metas signers sPost hWrt hj rfl hnd
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · have := cD.symm.trans hcommit
      rw [← Option.some.inj this]; exact pD
    · have := cM.symm.trans hcommit
      rw [← Option.some.inj this]; exact pM
    · have := cP.symm.trans hcommit
      rw [← Option.some.inj this]; exact pP
    · omega

end Univ


section EnvBuild

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

theorem dmp_untouched (u : DMPCtx c metas signers ix progId) {s0 sPost : SvmState}
    (hs0 : s0.mem = u.b.sPre.mem) (hFrame : MemStackOr s0 sPost (u.b.inDirtyDataSlots [0, 1, 2])) :
    ∀ k a, k ≠ u.b.key 0 → k ≠ u.b.key 1 → k ≠ u.b.key 2 → c.accts k = some a →
      (commitTx c metas signers sPost).accts k = some a := by
  intro k a h0 h1 h2 hk
  have hF2 : MemStackOr s0 sPost (u.b.inDirtySlots [0, 1, 2]) :=
    MemStackOr.weaken (fun _ h => u.b.inDirtyDataSlots_sub_inDirtySlots h) hFrame
  have := u.b.commitTx_untouched_of_memStackOr hs0 hF2 (key := k)
    (fun i _ hik _ => by
      rcases i with ⟨_ | _ | _ | n, hi⟩
      · exact h0 hik.symm
      · exact h1 hik.symm
      · exact h2 hik.symm
      · omega)
    (fun h => by rw [hk] at h; cases h)
  rw [this]; exact hk

theorem dmp_env (u : DMPCtx c metas signers ix progId) {s0 sPost : SvmState}
    (hs0 : s0.mem = u.b.sPre.mem) (hFrame : MemStackOr s0 sPost (u.b.inDirtyDataSlots [0, 1, 2]))
    (hId : DMId s0 sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) :
    ∃ aD aM aP : ChainAcct, Env progId c (commitTx c metas signers sPost) (u.b.key 0) (u.b.key 1) (u.b.key 2)
      u.oD u.oM u.oP aD aM aP s0 sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
  obtain ⟨aD, aM, aP, cD, oD', sD, rD, cM, oM', sM, rM, cP, oP', sP', rP, lP⟩ := dmp_post u hs0 hFrame
  obtain ⟨hd, hm, hp, hmd, hpd, hl⟩ := dmp_pre_s0 u hs0
  exact ⟨aD, aM, aP, ⟨u.hD, u.hM, u.hP, ⟨u.ownD, u.szD, u.magD⟩, ⟨u.ownM, u.szM, u.magM⟩,
    ⟨u.ownP, by rw [portfolioLayout_totalSize]; exact u.szP, u.magP⟩, cD, cM, cP, oD', oM', oP', sD, sM, sP', rD, rM,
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

theorem uPred_empty (k : Pubkey) (lam : UInt64) : UPred w k (emptyChainAcct k lam) := by
  have h0 : (emptyChainAcct k lam).data.size = 0 := rfl
  have h1 : Market.size.toNat = 464 := rfl
  have h2 : portfolioLayout.totalSize.toNat = 976 := by rw [portfolioLayout_totalSize]; rfl
  exact ⟨fun ⟨h, _⟩ => by have := h.2.1; omega, fun ⟨h, _⟩ => by have := h.2.1; omega⟩

theorem uPred_old (hInv : w.Inv c) : ∀ k a, c.accts k = some a → UPred w k a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := hInv
  exact fun k a hk => ⟨fun ⟨h1, h2⟩ => hMk k a hk h1 h2, fun ⟨h1, h2⟩ => hPf k a hk h1 h2⟩

include E

theorem caseA_pre (hInv : w.Inv c) (hA : k0 = w.dexKey) :
    MktGlobalInv (Market.read s0 m) ∧ DexBucketsConserved (Dex.read s0 d) ∧ GSum s0 p := by
  obtain ⟨dA, vA, hdA, hDexA, hVk, hBk, hvA, hvI, hvM, hvO, hvDel, hvBal, hMk, hPf⟩ := hInv
  have hdOD : dA = oD := by
    rw [← hA] at hdA; rw [E.hoD] at hdA; exact (Option.some.inj hdA).symm
  refine ⟨?_, ?_, ?_⟩
  · have := hMk k1 oM E.hoM E.preM (by rw [E.oldM, E.mdex, hA])
    rw [E.oldM] at this; exact this
  · rw [hdOD, E.oldD] at hBk; exact hBk
  · have := hPf k2 oP E.hoP E.preP (by rw [E.oldP, E.pdex, hA])
    exact dmp_gsum_of_pflMmExact E.oldP E.oldLeg this

theorem dexKey_ne {dA : ChainAcct} (hdA : c.accts w.dexKey = some dA) (hDexA : IsDexAcct w.progId dA) :
    w.dexKey ≠ k1 ∧ w.dexKey ≠ k2 := by
  constructor
  · intro h
    rw [h, E.hoM] at hdA
    have := (Option.some.inj hdA) ▸ hDexA
    exact sz_dm (this.2.1.symm.trans E.preM.2.1)
  · intro h
    rw [h, E.hoP] at hdA
    have := (Option.some.inj hdA) ▸ hDexA
    exact sz_dp (this.2.1.symm.trans E.preP.2.1)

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
    have hdOD : dA = oD := by
      rw [← hA] at hdA; rw [E.hoD] at hdA; exact (Option.some.inj hdA).symm
    have hKK := hK hM0 hC0
    obtain ⟨-, -, hq, hv, hb, hc⟩ := hKK
    subst hdOD
    refine ⟨aD, by rw [← hA]; exact E.cD, E.postD, ?_, ?_, ?_, ?_⟩
    · rw [E.rdD, E.oldD]; exact hq
    · rw [E.rdD, E.oldD]; exact hv
    · rw [E.rdD, E.oldD]; exact hb
    · rw [E.rdD]; exact hc
  · obtain ⟨h1, h2⟩ := dexKey_ne w E hdA hDexA
    exact ⟨dA, E.untouched _ _ (Ne.symm hA) h1 h2 hdA, hDexA, rfl, rfl, rfl, hcons⟩


theorem uPred_post
    (hA : k0 = w.dexKey → MktGlobalInv (Market.read sPost m) ∧ GSum sPost p) :
    UPred w k0 aD ∧ UPred w k1 aM ∧ UPred w k2 aP := by
  refine ⟨⟨fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) sz_dm,
      fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) sz_dp⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨_, hd⟩
    have hd' : k0 = w.dexKey := by rw [(E.postM).2, E.oldM, E.mdex] at hd; exact hd
    have := (hA hd').1
    rw [E.rdM]; exact this
  · rintro ⟨h, _⟩
    exact absurd (E.szM.symm.trans h.2.1) sz_mp
  · rintro ⟨h, _⟩
    exact absurd (E.szP.symm.trans h.2.1) (fun e => sz_mp (by rw [← portfolioLayout_totalSize] at e; exact e.symm))
  · rintro ⟨_, hd⟩
    have hd' : k0 = w.dexKey := by rw [(E.postP).2, E.oldP, E.pdex] at hd; exact hd
    exact TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum E.rdP E.rdLeg (hA hd').2

theorem vault_kept {vA : ChainAcct} (hvA : c.accts w.vaultKey = some vA) (hvI : vA.isInitSplTokenV1) :
    c'.accts w.vaultKey = some vA := by
  have h165 : vA.data.size = 165 := hvI.2.1
  have c1 : Dex.size.toNat = 136 := rfl
  have c2 : Market.size.toNat = 464 := rfl
  have c3 : portfolioLayout.totalSize.toNat = 976 := by rw [portfolioLayout_totalSize]; rfl
  refine E.untouched _ _ ?_ ?_ ?_ hvA
  · intro h; rw [h, E.hoD] at hvA
    have e := Option.some.inj hvA
    have := E.preD.2.1; rw [e, h165] at this; omega
  · intro h; rw [h, E.hoM] at hvA
    have e := Option.some.inj hvA
    have := E.preM.2.1; rw [e, h165] at this; omega
  · intro h; rw [h, E.hoP] at hvA
    have e := Option.some.inj hvA
    have := E.preP.2.1; rw [e, h165] at this; omega


theorem frozen_out (hInv : w.Inv c)
    (hK : MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
      KeepsInv (Dex.read s0 d) (Market.read s0 m) (Dex.read sPost d) (Market.read sPost m)) :
    AuthFrozen w.progId w.dexKey c c' := by
  have hInv' := hInv
  obtain ⟨dA0, vA, hdA0, hDex0, hVk, hBk, -⟩ := hInv'
  have c1 : Dex.size.toNat = 136 := rfl
  have c2 : Market.size.toNat = 464 := rfl
  have c3 : portfolioLayout.totalSize.toNat = 976 := by rw [portfolioLayout_totalSize]; rfl
  obtain ⟨hmD, hmM, hmP⟩ := magic_ne_closed
  refine ⟨fun dA hdA hDex => ?_, fun k a hk hM hd => ?_, fun k a hk hR => ?_⟩
  · have e : dA = dA0 := Option.some.inj (hdA.symm.trans hdA0)
    subst e
    obtain ⟨dA', h1, h2, h3, h4, -, -⟩ := dexOut w E hInv hK hdA hDex hBk
    exact ⟨dA', h1, h2, h3, h4⟩
  · by_cases e0 : k = k0
    · subst e0; rw [E.hoD] at hk
      have e := Option.some.inj hk; subst e
      have := hM.2.1; have := E.preD.2.1; omega
    by_cases e1 : k = k1
    · subst e1; rw [E.hoM] at hk
      have e := Option.some.inj hk; subst e
      have hA : k0 = w.dexKey := by rw [E.oldM, E.mdex] at hd; exact hd
      obtain ⟨hM0, hC0, -⟩ := caseA_pre w E hInv hA
      have kk := hK hM0 hC0
      refine ⟨aM, E.cM, Or.inl ⟨E.postM.1, ?_, ?_⟩⟩
      · rw [E.postM.2]; exact hd
      · rw [E.rdM, E.oldM]; exact kk.2.1
    by_cases e2 : k = k2
    · subst e2; rw [E.hoP] at hk
      have e := Option.some.inj hk; subst e
      have := hM.2.1; have := E.preP.2.1; omega
    · exact ⟨a, E.untouched k a e0 e1 e2 hk, Or.inl ⟨hM, hd, rfl⟩⟩
  · by_cases e0 : k = k0
    · subst e0; rw [E.hoD] at hk
      have e := Option.some.inj hk; subst e
      have h1 := E.preD.2.2
      exact absurd (h1.symm.trans hR.2.2) hmD
    by_cases e1 : k = k1
    · subst e1; rw [E.hoM] at hk
      have e := Option.some.inj hk; subst e
      have h1 := E.preM.2.2
      exact absurd (h1.symm.trans hR.2.2) hmM
    by_cases e2 : k = k2
    · subst e2; rw [E.hoP] at hk
      have e := Option.some.inj hk; subst e
      have h1 := E.preP.2.2
      exact absurd (h1.symm.trans hR.2.2) hmP
    · exact ⟨a, E.untouched k a e0 e1 e2 hk, hR⟩

end Conj

theorem dmp_acctOrEmpty {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) :
    c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty; rw [h]

/-- `dmp_stepFacts` for the step certificate `TxCert`. -/
theorem dmp_stepFacts (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} (hCpi : VerifyCpiHandler) (hInv : w.Inv c) (u : DMPCtx c metas signers ix w.progId)
    {sPost : SvmState}
    (hCert : TxCert (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (o : LiveOp) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  obtain ⟨hFoot, hId, hKG⟩ := hCert
  have hK : MktGlobalInv (Market.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (u.b.dataPtr 1)) →
      DexBucketsConserved (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (u.b.dataPtr 0)) →
      KeepsInv (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (u.b.dataPtr 0))
        (Market.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (u.b.dataPtr 1))
        (Dex.read sPost (u.b.dataPtr 0)) (Market.read sPost (u.b.dataPtr 1)) :=
    fun a b => (hKG a b).1
  have hFrame : MemStackOr (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (u.b.inDirtyDataSlots [0, 1, 2]) := MemStackOr.weaken (fun _ h => dmp_foot_dirty u h) hFoot
  have hs0 : (serializeTxWithCpi c metas signers ix w.progId hCpi).mem = u.b.sPre.mem :=
    serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  obtain ⟨aD, aM, aP, E⟩ := dmp_env u hs0 hFrame hId
  have hA' : u.b.key 0 = w.dexKey → MktGlobalInv (Market.read sPost (u.b.dataPtr 1)) ∧
      GSum sPost (u.b.dataPtr 2) := fun hA => by
    obtain ⟨hM0, hC0, hG0⟩ := caseA_pre w E hInv hA
    exact ⟨(hK hM0 hC0).1, (hKG hM0 hC0).2 hG0⟩
  obtain ⟨pD, pM, pP⟩ := uPred_post w E hA'
  have hU := dmp_univ (UPred w) (uPred_lam w) (uPred_empty w) hCpi u (uPred_old w hInv) hFrame
    E.cD E.cM E.cP pD pM pP
  have hInv' := hInv
  obtain ⟨dA, vA, hdA, hDexA, hVk, hBk, hvA, hvI, hvM, hvO, hvDel, hvBal, -, -⟩ := hInv'
  obtain ⟨dA', hc1, hIs, hq, hv, hb, hcons'⟩ := dexOut w E hInv hK hdA hDexA hBk
  have hvA' := vault_kept w E hvA hvI
  have hSpl : w.splBal (commitTx c metas signers sPost) = w.splBal c := by
    unfold TypedWorld.splBal; rw [dmp_acctOrEmpty hvA', dmp_acctOrEmpty hvA]
  have hVb : w.vaultBal (commitTx c metas signers sPost) = w.vaultBal c := by
    unfold TypedWorld.vaultBal; rw [dmp_acctOrEmpty hc1, dmp_acctOrEmpty hdA, hb]
  refine ⟨⟨dA', vA, hc1, hIs, hv.trans hVk, hcons', hvA', hvI, hvM.trans hq.symm, hvO, hvDel, ?_,
    fun k a hk h1 h2 => (hU k a hk).1 ⟨h1, h2⟩, fun k a hk h1 h2 => (hU k a hk).2 ⟨h1, h2⟩⟩,
    frozen_out w E hInv hK, by omega, fun _ => by omega⟩
  rw [hb]; exact hvBal

theorem dmp_ifRun {α : Type} {q : Prop} [Decidable q] {a b : SolanaM α} {s t : SvmState} {v : α}
    (h : (if q then a else b) s = .ok v t) : (q ∧ a s = .ok v t) ∨ (¬ q ∧ b s = .ok v t) := by
  by_cases hq : q
  · exact Or.inl ⟨hq, by simpa only [ite_eq_left hq] using h⟩
  · exact Or.inr ⟨hq, by simpa only [ite_eq_right hq] using h⟩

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
  refine Or.inr (Or.inr ?_)
  have hL := legPtrAt_toNat pf hi
  have h1 : Leg.size.toNat = 104 := rfl
  have h2 : PflOff.size.toNat = 976 := rfl
  unfold inSpan at h ⊢; omega

/-! ### Guarded-sum helpers -/

def gs_T (L : Leg) : Nat := if L.active = 0 then 0 else L.lockedMm.toNat

theorem gs_upd {p : Ptr} {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState}
    (hoth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    TypedCommitAndSplBridge.svmActiveLegSum s' p + gs_T (Leg.read s (legPtrAt p i)) =
      TypedCommitAndSplBridge.svmActiveLegSum s p + gs_T (Leg.read s' (legPtrAt p i)) := by
  have := sum_update (fun j => gs_T (Leg.read s (legPtrAt p (UInt64.ofNat j))))
    (fun j => gs_T (Leg.read s' (legPtrAt p (UInt64.ofNat j)))) i.toNat 8 hi
    (fun j hj hne => by simp only [hoth _ (Specs.ofNat_lt8 hj) (Specs.ofNat_ne hj hne)])
  simp only [UInt64.ofNat_toNat] at this
  unfold TypedCommitAndSplBridge.svmActiveLegSum
  exact this

theorem gs_le {p : Ptr} {i : UInt64} (hi : i.toNat < 8) (s : SvmState) :
    gs_T (Leg.read s (legPtrAt p i)) ≤ TypedCommitAndSplBridge.svmActiveLegSum s p := by
  have := le_sum (fun j => gs_T (Leg.read s (legPtrAt p (UInt64.ofNat j)))) i.toNat hi
  simp only [UInt64.ofNat_toNat] at this
  unfold TypedCommitAndSplBridge.svmActiveLegSum
  exact this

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
  unfold GSum at *
  have hoth : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c
  have e := gs_upd hi hoth
  have hle := gs_le (p := p) hi s
  rw [hL, c.rl] at e
  rw [hL] at hle
  rw [hH] at hG
  rw [c.rh]
  have t1 : gs_T L = L.lockedMm.toNat := by unfold gs_T; simp only [hA, ↓reduceIte]
  have t2 : gs_T L' = L'.lockedMm.toNat := by unfold gs_T; rw [hA']; simp only [hA, ↓reduceIte]
  rw [t1] at e hle
  rw [t2] at e
  have := hd (by omega)
  omega


/-! ### 2. `freeLegIfEmpty_gsum` -/

theorem freeLegIfEmpty_gsum {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} (h : freeLegIfEmpty p i s = .ok () s') : GSum s p → GSum s' p := by
  intro hG
  obtain ⟨-, hz, hn, hoth, hH, -, -⟩ := freeLegIfEmpty_spec pf i hi s s' h
  by_cases hc : (Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0
  · have e := gs_upd hi hoth
    rw [hz hc] at e
    have t1 : gs_T (Leg.read s (legPtrAt p i)) = 0 := by
      unfold gs_T; simp only [hc.2.2.2.2]; split <;> rfl
    have t2 : gs_T zeroLeg = 0 := by unfold gs_T; rfl
    rw [t1, t2] at e
    unfold GSum at *
    rw [hH]
    omega
  · rw [hn hc]; exact hG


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


/-! ### 4. `settleAndRefreshLeg_wire` : guarded / delta-form copies of the tail, finish and core kernels -/

/-- Outcome shape: exact `Ctx`, market invariant bundle, `active` flag kept, lock-delta, bounded stack drop. -/
def GOut (d m p lp : Ptr) (s s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg)
    (k : Nat) : Prop :=
  ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg),
    Ctx s s' d m p lp D' M' H' L' ∧ KeepsInv D M D' M' ∧ L'.active = L.active ∧
    (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
      H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat) ∧
    StackStep s s' k

theorem gs_tailK {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : tailK d m p slotIdx curSlot pp r0 s1 = .ok r s') :
    GOut d m p (legPtrAt p slotIdx) s1 s' D M H L (8 + 40) := by
  have f := pf.leg hi
  unfold tailK at h
  obtain ⟨v, s2, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨D2, M2, H2, c, hlk, -, -, -⟩ := winner_norm
    (realizeWinnerPnl_spec f pp v s1 s2 hD hM hH hL (hSp.mono (by omega)) hk)
  obtain ⟨D2', M2', H2', c2, hk2, -⟩ :=
    realizeWinnerPnl_preserves_mktInv f pp v s1 s2 hD hM hH hL (hSp.mono (by omega)) hI hC hk
  obtain rfl : D2' = D2 := c2.rd.symm.trans c.rd
  obtain rfl : M2' = M2 := c2.rm.symm.trans c.rm
  obtain rfl : H2' = H2 := c2.rh.symm.trans c.rh
  have hst := TypedCommitAndSplBridge.realizeWinnerPnl_stackStep d m p pp (hSp.mono (by omega)) hk
  obtain ⟨v3, s3, hk3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨r1, w1⟩ := Leg.read_after_set_posPnl _ _ _ _ f.vl hk3
  rw [c.rl] at r1
  have c := c.wL f (by decide) (by decide) r1 w1
  have hst3 : StackStep s1 s3 8 := StackStep.of_sp hst (storeU64_sp hk3)
  have hroom := StackStep.room_after hSp hst3
  obtain ⟨v4, s4, hk4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨newMm, newIm, -, -, c', hLF, -, -, -⟩ :=
    syncLegMargins_spec pf hi curSlot s3 s4 c.rd c.rm c.rh c.rl hroom hk4
  have hsy := TypedKernelInvPfl.syncLegMargins_stack pf hi curSlot s3 s4 hroom hk4
  obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  refine ⟨_, _, _, _, c.trans c', hk2, rfl, fun _ => ?_, hst3.trans hsy⟩
  rw [← hlk]
  exact hLF.2

theorem gs_finK {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot kSide pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : finK d m p slotIdx curSlot kSide pp r0 s1 = .ok r s') :
    GOut d m p (legPtrAt p slotIdx) s1 s' D M H L (8 + 40) := by
  have f := pf.leg hi
  have c : Ctx s1 s1 d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold finK at h
  obtain ⟨v, s2, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨r1, w1⟩ := Leg.read_after_set_entryK _ _ _ _ f.vl hk
  rw [c.rl] at r1
  have c := c.wL f (by decide) (by decide) r1 w1
  have hsp := storeU64_sp hk
  obtain ⟨D', M', H', L', c', hk', hact, hd, hst⟩ :=
    gs_tailK pf hi curSlot pp r0 r s2 s' c.rd c.rm c.rh c.rl
      (by unfold StackRoom at *; rw [hsp]; exact hSp) hI hC h
  exact ⟨D', M', H', L', c.trans c', hk', hact, hd, TypedKernelInvPfl.StackStep.of_eq hsp hst⟩

theorem gs_core {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    GOut d m p (legPtrAt p slotIdx) s s' D M H L (8 + (8 + 40)) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have fn : ∀ {s1 : SvmState} {D1 : Dex} {M1 : Market} {H1 : PortfolioHeader} {L1 : Leg},
      Ctx s s1 d m p (legPtrAt p slotIdx) D1 M1 H1 L1 → KeepsInv D M D1 M1 → L1.active = L.active →
      (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
        H1.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L1.lockedMm.toNat) →
      StackStep s s1 8 → GOut d m p (legPtrAt p slotIdx) s1 s' D1 M1 H1 L1 (8 + 40) →
      GOut d m p (legPtrAt p slotIdx) s s' D M H L (8 + (8 + 40)) := by
    intro s1 D1 M1 H1 L1 c1 k1 a1 d1 hs1 ⟨D', M', H', L', c2, k2, a2, d2, hs2⟩
    refine ⟨D', M', H', L', c1.trans c2, st_keeps_trans k1 k2, a2.trans a1, fun hle => ?_, hs1.trans hs2⟩
    have e1 := d1 hle
    have e2 := d2 (by omega)
    omega
  unfold settleAndRefreshLeg at h
  dsimp only at h
  gtL Leg.get_side_ok_iff
  gtL Leg.get_rawBasis_ok_iff
  gtL Leg.get_posPnl_ok_iff
  by_cases hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨kS, _, hkK, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨-, hsK⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkK
    have hsK' := hsK.symm; subst hsK'
    gtL Leg.get_entryK_ok_iff
    have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by unfold POS_SCALE K_SCALE; decide
    by_cases hg : kS > L.entryK
    · simp only [hg, ↓reduceIte] at h
      obtain ⟨rg, sA, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hstep⟩ := mulDiv64Sat_spec hdPos (hSp.mono (by omega)) hk1
      have c := c.stackOnly f hstep.2.1
      obtain ⟨pn, sB, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hspB, -, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      have h' : finK d m p slotIdx curSlot kS pn 0 _ = .ok rr s' := h
      have hst : StackStep s _ 8 := StackStep.of_sp hstep.1 hspB
      have k1 := st_keeps_totPnl (M.totalPosPnl + satAddGain rg L.posPnl M.totalPosPnl) hI hC
      exact fn c k1 rfl (fun _ => rfl) hst (gs_finK pf hi curSlot kS pn 0 rr _ s' c.rd c.rm c.rh c.rl
        (StackStep.room_after hSp hst) (st_inv_totPnl hI) hC h')
    · simp only [hg, ↓reduceIte] at h
      by_cases hl : L.entryK > kS
      · simp only [hl, ↓reduceIte] at h
        obtain ⟨loss, sA, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec hdPos (hSp.mono (by omega)) hk1
        have c := c.stackOnly f hstep.2.1
        obtain ⟨x, sB, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        have hspB := TypedCommitAndSplBridge.settleFirewallLoss_sp _ _ _ _ _ _ _ hk2
        obtain ⟨-, -, -, -, D1, M1, H1, L1, cB, hH1, hL1, -, -, -, -, -, -, -, -⟩ :=
          settleFirewallLoss_spec f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        obtain ⟨D1', M1', H1', L1', cB', k1⟩ :=
          st_sfl_inv f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hI hC hk2
        obtain rfl : D1 = D1' := cB.rd.symm.trans cB'.rd
        obtain rfl : M1 = M1' := cB.rm.symm.trans cB'.rm
        obtain rfl : H1 = H1' := cB.rh.symm.trans cB'.rh
        obtain rfl : L1 = L1' := cB.rl.symm.trans cB'.rl
        have c := c.trans cB
        have hst : StackStep s sB 8 := StackStep.of_sp hstep.1 hspB
        have hact : L1.active = L.active := by rw [hL1]
        have hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
            H1.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L1.lockedMm.toNat := by
          intro hle
          subst hH1 hL1
          exact lockRel_loss _ _ _ (ld_le _ _) hle
        have hI1 : MktGlobalInv M1 := k1.1
        have hC1 : DexBucketsConserved D1 := k1.2.2.2.2.2
        by_cases hs : x.snd > 0
        · simp only [hs, ↓reduceIte] at h
          gtM Market.get_status_ok_iff
          gtM Market.get_buffer_ok_iff
          by_cases hw : (M1.status == STATUS_ACTIVE && M1.buffer == 0) = true
          · simp only [hw, ↓reduceIte] at h
            setM Market.read_after_set_status
            have hst2 : StackStep s _ 8 := StackStep.of_sp hst (storeU8_sp hk)
            have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
            have kk := st_keeps_trans k1 (st_keeps_wind hI1 hC1)
            exact fn c kk hact hlock hst2 (gs_finK pf hi curSlot kS x.fst x.snd rr _ s' c.rd c.rm c.rh c.rl
              (StackStep.room_after hSp hst2) (st_inv_wind hI1) hC1 h')
          · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
            have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
            exact fn c k1 hact hlock hst (gs_finK pf hi curSlot kS x.fst x.snd rr _ s' c.rd c.rm c.rh c.rl
              (StackStep.room_after hSp hst) hI1 hC1 h')
        · simp only [hs, ↓reduceIte] at h
          have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
          exact fn c k1 hact hlock hst (gs_finK pf hi curSlot kS x.fst x.snd rr _ s' c.rd c.rm c.rh c.rl
            (StackStep.room_after hSp hst) hI1 hC1 h')
      · simp only [hl, ↓reduceIte] at h
        have h' : finK d m p slotIdx curSlot kS L.posPnl 0 s = .ok rr s' := h
        exact fn c (KeepsInv.refl hI hC) rfl (fun _ => rfl) (StackStep.refl s 8)
          (gs_finK pf hi curSlot kS _ 0 rr s s' hD hM hH hL (hSp.mono (by omega)) hI hC h')
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have h' : tailK d m p slotIdx curSlot L.posPnl 0 s = .ok rr s' := h
    exact fn c (KeepsInv.refl hI hC) rfl (fun _ => rfl) (StackStep.refl s 8)
      (gs_tailK pf hi curSlot _ _ _ s s' hD hM hH hL (hSp.mono (by omega)) hI hC h')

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
  by_cases hq : pay > 0
  · simp only [hq, ↓reduceIte] at h
    sbM Market.read_after_sub_realizedPool
    sbD Dex.read_after_sub_totalResidual
    adH PortfolioHeader.read_after_add_capital
    adD Dex.read_after_add_totalCapital
    refine ⟨_, _, _, _, c, ⟨fun hI hC => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
    unfold KeepsInv DexBucketsConserved MktGlobalInv at *
    dsimp only at *
    obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
    refine ⟨⟨h1, h2, h3, ?_, hz, h6⟩, rfl, rfl, rfl, rfl, ?_⟩
    · rcases hmx with hR | hF
      · left
        have h0 : M.realizedPool.toNat = 0 := by rw [hR]; rfl
        exact u64_eq_zero_of_toNat (by rw [u64_sub_toNat (by omega)]; omega)
      · right; exact hF
    · subst_vars; omega
  · simp only [hq, ↓reduceIte] at h
    exact ⟨_, _, _, _, c, Mild.refl _ _ _, h⟩

theorem claim_pnl {α : Type} {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (pos : UInt64) (k : SolanaM α) (r : α)
    (h : (if pos > 0 then (do
            let _ ← Market.sub_totalPosPnl m pos
            k) else k) s = .ok r s') :
    ∃ s1 D' M' H', Ctx s0 s1 d m p lp D' M' H' L ∧ Mild D M H D' M' H' ∧ k s1 = .ok r s' := by
  by_cases hq : pos > 0
  · simp only [hq, ↓reduceIte] at h
    sbM Market.read_after_sub_totalPosPnl
    refine ⟨_, _, _, _, c, ⟨fun hI hC => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
    obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
    exact ⟨⟨h1, h2, h3, hmx, hz, h6⟩, rfl, rfl, rfl, rfl, hC⟩
  · simp only [hq, ↓reduceIte] at h
    exact ⟨_, _, _, _, c, Mild.refl _ _ _, h⟩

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
  have h1 : PortfolioHeader.size.toNat = 144 := rfl
  have h2 : PflOff.size.toNat = 976 := rfl
  refine PortfolioHeader.read_eq_of_memStackOr (pf.vp.mono (by omega)) hF ?_
  intro x hx hw
  have hx' : inSpan p PflOff.size x := by unfold inSpan at hx ⊢; omega
  rcases hw with hw | hw
  · exact not_inSpan_of_spansDisjoint pf.dp hx' (inFieldSpans_inSpan pf.vd (by decide) hw)
  · exact not_inSpan_of_spansDisjoint pf.mp hx' (inFieldSpans_inSpan pf.vm (by decide) hw)

theorem claim_free_sweep_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s3 post : SvmState}
    (h : (do freeLegIfEmpty p i; sweepResolvedDust d m : SolanaM Unit) s3 = .ok () post) :
    TxCertS s3 post d m p := by
  obtain ⟨_, s4, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, -, hD4, hM4, hH4, hoth, hMS⟩ := TypedKernelInvPfl.freeLegIfEmpty_preserves_lockedMm pf hi s3 s4 hk
  have idF := freeLegIfEmpty_id pf hi hk
  have gF := freeLegIfEmpty_gsum pf hi hk
  obtain ⟨idS, legS⟩ := sweepResolvedDust_id pf h
  have frS := sweepResolvedDust_frame pf h
  have hHS := sweep_hdr_eq pf frS
  refine ⟨?_, idF.trans idS, fun hI hC => ?_, fun hg => ?_⟩
  · exact MemStackOr.trans_same (MemStackOr.weaken (fun x hx => leg_foot pf hi hx) hMS)
      (MemStackOr.weaken (fun x hx => hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))) frS)
  · have hI4 : MktGlobalInv (Market.read s4 m) := by rw [hM4]; exact hI
    have hC4 : DexBucketsConserved (Dex.read s4 d) := by rw [hD4]; exact hC
    obtain ⟨D', M', c', k⟩ := sweepResolvedDust_preserves_inv (pf.leg hi) s4 post rfl rfl rfl rfl hI4 hC4 h
    rw [c'.rd, c'.rm, ← hD4, ← hM4]; exact k
  · refine gsum_congr ?_ ?_ (gF hg)
    · rw [hHS]
    · intro j hj
      rw [legS j hj]; exact ⟨rfl, rfl⟩

theorem txcert_of_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s3 post : SvmState}
    {D3 : Dex} {M3 : Market} {H3 : PortfolioHeader} {L3 : Leg}
    (c : Ctx s s3 d m p (legPtrAt p i) D3 M3 H3 L3)
    (hMild : Mild (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) D3 M3 H3)
    (hL : L3.active = (Leg.read s (legPtrAt p i)).active ∧ L3.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm)
    (hT : TxCertS s3 post d m p) : TxCertS s post d m p := by
  obtain ⟨hF, hI, hK, hG⟩ := hT
  refine ⟨MemStackOr.trans_same (MemStackOr.weaken (fun x hx => TypedKernelInvPfl.wall_pflFoot pf hi hx) c.w) hF,
    (DMId.of_records rfl rfl rfl c.rd c.rm c.rh hMild).trans hI, fun hI0 hC0 => ?_, fun hg => ?_⟩
  · have k1 := hMild.1 hI0 hC0
    have k2 := hK (by rw [c.rm]; exact k1.1) (by rw [c.rd]; exact k1.2.2.2.2.2)
    rw [c.rd, c.rm] at k2
    exact sw_KeepsInv_trans k1 k2
  · refine hG (gsum_congr ?_ ?_ hg)
    · rw [c.rh]; exact hMild.2.2.2.2.2.2
    · intro j hj
      by_cases hji : j = i
      · subst hji; rw [c.rl]; exact hL
      · rw [Ctx.other_leg pf hi hj (Ne.symm hji) c]; exact ⟨rfl, rfl⟩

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
  have c0 : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p i)) := Ctx.init
  obtain ⟨s1, D1, M1, H1, c1, m1, h⟩ := claim_pay f c0 pay _ () h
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
  have eS : TypedCommitAndSplBridge.svmActiveLegSum s2 p = TypedCommitAndSplBridge.svmActiveLegSum s1 p := by
    unfold TypedCommitAndSplBridge.svmActiveLegSum
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    have hj8 := Specs.ofNat_lt8 (List.mem_range.mp hj)
    have fl := pf.leg hj8
    rw [Leg.read_eq_of_memStackOr fl.vl hS (fun _ _ h => h)]
  refine ⟨MemStackOr.trans_same (MemStackOr.weaken (fun _ h => h.elim) hS) hF, ?_, fun hI0 hC0 => ?_, fun hg => ?_⟩
  · obtain ⟨a, b, c, d', e⟩ := hI
    rw [eD, eM, eH] at *
    exact ⟨a, b, c, d', e⟩
  · rw [← eM] at hI0
    rw [← eD] at hC0
    have := hK hI0 hC0
    rw [eD, eM] at this
    exact this
  · refine hG ?_
    unfold GSum at hg ⊢
    rw [eH, eS]; exact hg

end Claim

section ClaimMain

set_option hygiene false
local macro "pg " L:ident : tactic =>
  `(tactic| (obtain ⟨_, _, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h; obtain ⟨_, rfl⟩ := ($L _ _ _ _).mp hk))
local macro "pr" : tactic =>
  `(tactic| (obtain ⟨_, _, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h; obtain ⟨hc, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hk))
set_option hygiene true

/-- **Op 17**: `claimResolved` discharges `HandlerPres`. -/
theorem handleClaimResolved_pres (w : TypedWorld) : HandlerPres w .claimResolved := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  change Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi)
    = .ok () sPost at hRun
  unfold Core.TradeAndLiqOps.handleClaimResolved at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff _ _ _ _ _).mp hRun
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hChk' : DMPChecks dex mkt pfl pid sP = .ok () s1 := hChk
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk' hR1 hR2
  have pf : PFrame (AccountView.dataPtr (u.b.slotPtr 0)) (AccountView.dataPtr (u.b.slotPtr 1))
      (AccountView.dataPtr (u.b.slotPtr 2)) := u.pf
  pg Market.get_status_ok_iff
  pr
  pg Market.get_marketId_ok_iff
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨rfl, -⟩ := TypedKernelInvPfl.findLegLoop_pure _ _ _ _ _ _ _ rfl hFind
  pr
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hc)
  obtain ⟨_, _, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, rfl⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hk
  pg Leg.get_side_ok_iff
  pg Leg.get_rawBasis_ok_iff
  pr
  pg Leg.get_posPnl_ok_iff
  pg Market.get_resolvedNum_ok_iff
  pg Market.get_resolvedDen_ok_iff
  have hCert : TxCertS (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
    rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨pay, st, hPay, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨hp, rfl⟩ := (pure_ok_iff _ _ _ _).mp hPay
      subst hp
      exact claim_tail_cert pf hi _ _ h
    · obtain ⟨pay, st, hPay, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      have hSp := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi (k := 8) (by omega)
      obtain ⟨-, -, hStep⟩ := mulDiv64_step hSp hPay
      exact txcert_stack pf hStep.2.1 (claim_tail_cert pf hi _ _ h)
  exact dmp_stepFacts w hCpi hInv u hCert.toCert .claimResolved
end ClaimMain

/-! ### Op 10 (`refreshLeg`) -/

theorem o10_txcert_refl (s : SvmState) (d m p : Ptr) : TxCertS s s d m p :=
  ⟨MemStackOr.refl _ _, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun hI hC => KeepsInv.refl hI hC, id⟩

/-- The kernel `getClockSlot`: a bounded stack-only step. -/
theorem o10_clk {r : UInt64} {s s' : SvmState} (hSp : StackRoom s 41)
    (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') : StepOK s s' 40 := by
  have h' : LeanSVM.getClockSlot s = .ok r s' := by
    unfold Percolator.Core.Kernels.getClockSlot at h
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    simpa only [bind_ok_iff, require_ok_iff, loadU64, u64_add_0] using h
  obtain ⟨-, hSl, hSp', hmem, -⟩ := DoStep.do_getSlot_ok (by have := hSp.1; omega) hSp.2 h'
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [u64_sub_toNat_noWrap (by have := hSp.1; omega), h40]
  exact StepOK.ofStack ⟨by rw [hSp', hSubNat]; omega, by rw [hSp', hSubNat]; omega⟩ hmem hSl

/-- Outcome shape without the market invariant: exact `Ctx`, `active` kept, lock-delta, bounded stack drop. -/
def OGO (d m p lp : Ptr) (s s' : SvmState) (H : PortfolioHeader) (L : Leg) (k : Nat) : Prop :=
  ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg),
    Ctx s s' d m p lp D' M' H' L' ∧ L'.active = L.active ∧
    (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
      H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat) ∧
    StackStep s s' k

theorem o10_tailK {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (h : tailK d m p slotIdx curSlot pp r0 s1 = .ok r s') :
    OGO d m p (legPtrAt p slotIdx) s1 s' H L (8 + 40) := by
  have f := pf.leg hi
  unfold tailK at h
  obtain ⟨v, s2, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨D2, M2, H2, c, hlk, -, -, -⟩ := winner_norm
    (realizeWinnerPnl_spec f pp v s1 s2 hD hM hH hL (hSp.mono (by omega)) hk)
  have hst := TypedCommitAndSplBridge.realizeWinnerPnl_stackStep d m p pp (hSp.mono (by omega)) hk
  obtain ⟨v3, s3, hk3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨r1, w1⟩ := Leg.read_after_set_posPnl _ _ _ _ f.vl hk3
  rw [c.rl] at r1
  have c := c.wL f (by decide) (by decide) r1 w1
  have hst3 : StackStep s1 s3 8 := StackStep.of_sp hst (storeU64_sp hk3)
  have hroom := StackStep.room_after hSp hst3
  obtain ⟨v4, s4, hk4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨newMm, newIm, -, -, c', hLF, -, -, -⟩ :=
    syncLegMargins_spec pf hi curSlot s3 s4 c.rd c.rm c.rh c.rl hroom hk4
  have hsy := TypedKernelInvPfl.syncLegMargins_stack pf hi curSlot s3 s4 hroom hk4
  obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  refine ⟨_, _, _, _, c.trans c', rfl, fun _ => ?_, hst3.trans hsy⟩
  rw [← hlk]
  exact hLF.2

theorem o10_finK {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot kSide pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (h : finK d m p slotIdx curSlot kSide pp r0 s1 = .ok r s') :
    OGO d m p (legPtrAt p slotIdx) s1 s' H L (8 + 40) := by
  have f := pf.leg hi
  have c : Ctx s1 s1 d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold finK at h
  obtain ⟨v, s2, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨r1, w1⟩ := Leg.read_after_set_entryK _ _ _ _ f.vl hk
  rw [c.rl] at r1
  have c := c.wL f (by decide) (by decide) r1 w1
  have hsp := storeU64_sp hk
  obtain ⟨D', M', H', L', c', hact, hd, hst⟩ :=
    o10_tailK pf hi curSlot pp r0 r s2 s' c.rd c.rm c.rh c.rl
      (by unfold StackRoom at *; rw [hsp]; exact hSp) h
  exact ⟨D', M', H', L', c.trans c', hact, hd, TypedKernelInvPfl.StackStep.of_eq hsp hst⟩

theorem o10_core {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    OGO d m p (legPtrAt p slotIdx) s s' H L (8 + (8 + 40)) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have fn : ∀ {s1 : SvmState} {D1 : Dex} {M1 : Market} {H1 : PortfolioHeader} {L1 : Leg},
      Ctx s s1 d m p (legPtrAt p slotIdx) D1 M1 H1 L1 → L1.active = L.active →
      (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
        H1.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L1.lockedMm.toNat) →
      StackStep s s1 8 → OGO d m p (legPtrAt p slotIdx) s1 s' H1 L1 (8 + 40) →
      OGO d m p (legPtrAt p slotIdx) s s' H L (8 + (8 + 40)) := by
    intro s1 D1 M1 H1 L1 c1 a1 d1 hs1 ⟨D', M', H', L', c2, a2, d2, hs2⟩
    refine ⟨D', M', H', L', c1.trans c2, a2.trans a1, fun hle => ?_, hs1.trans hs2⟩
    have e1 := d1 hle
    have e2 := d2 (by omega)
    omega
  unfold settleAndRefreshLeg at h
  dsimp only at h
  gtL Leg.get_side_ok_iff
  gtL Leg.get_rawBasis_ok_iff
  gtL Leg.get_posPnl_ok_iff
  by_cases hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨kS, _, hkK, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨-, hsK⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkK
    have hsK' := hsK.symm; subst hsK'
    gtL Leg.get_entryK_ok_iff
    have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by unfold POS_SCALE K_SCALE; decide
    by_cases hg : kS > L.entryK
    · simp only [hg, ↓reduceIte] at h
      obtain ⟨rg, sA, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hstep⟩ := mulDiv64Sat_spec hdPos (hSp.mono (by omega)) hk1
      have c := c.stackOnly f hstep.2.1
      obtain ⟨pn, sB, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hspB, -, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      have h' : finK d m p slotIdx curSlot kS pn 0 _ = .ok rr s' := h
      have hst : StackStep s _ 8 := StackStep.of_sp hstep.1 hspB
      exact fn c rfl (fun _ => rfl) hst (o10_finK pf hi curSlot kS pn 0 rr _ s' c.rd c.rm c.rh c.rl
        (StackStep.room_after hSp hst) h')
    · simp only [hg, ↓reduceIte] at h
      by_cases hl : L.entryK > kS
      · simp only [hl, ↓reduceIte] at h
        obtain ⟨loss, sA, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec hdPos (hSp.mono (by omega)) hk1
        have c := c.stackOnly f hstep.2.1
        obtain ⟨x, sB, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        have hspB := TypedCommitAndSplBridge.settleFirewallLoss_sp _ _ _ _ _ _ _ hk2
        obtain ⟨-, -, -, -, D1, M1, H1, L1, cB, hH1, hL1, -, -, -, -, -, -, -, -⟩ :=
          settleFirewallLoss_spec f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        have c := c.trans cB
        have hst : StackStep s sB 8 := StackStep.of_sp hstep.1 hspB
        have hact : L1.active = L.active := by rw [hL1]
        have hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
            H1.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L1.lockedMm.toNat := by
          intro hle
          subst hH1 hL1
          exact lockRel_loss _ _ _ (ld_le _ _) hle
        by_cases hs : x.snd > 0
        · simp only [hs, ↓reduceIte] at h
          gtM Market.get_status_ok_iff
          gtM Market.get_buffer_ok_iff
          by_cases hw : (M1.status == STATUS_ACTIVE && M1.buffer == 0) = true
          · simp only [hw, ↓reduceIte] at h
            setM Market.read_after_set_status
            have hst2 : StackStep s _ 8 := StackStep.of_sp hst (storeU8_sp hk)
            have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
            exact fn c hact hlock hst2 (o10_finK pf hi curSlot kS x.fst x.snd rr _ s' c.rd c.rm c.rh c.rl
              (StackStep.room_after hSp hst2) h')
          · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
            have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
            exact fn c hact hlock hst (o10_finK pf hi curSlot kS x.fst x.snd rr _ s' c.rd c.rm c.rh c.rl
              (StackStep.room_after hSp hst) h')
        · simp only [hs, ↓reduceIte] at h
          have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
          exact fn c hact hlock hst (o10_finK pf hi curSlot kS x.fst x.snd rr _ s' c.rd c.rm c.rh c.rl
            (StackStep.room_after hSp hst) h')
      · simp only [hl, ↓reduceIte] at h
        have h' : finK d m p slotIdx curSlot kS L.posPnl 0 s = .ok rr s' := h
        exact fn c rfl (fun _ => rfl) (StackStep.refl s 8)
          (o10_finK pf hi curSlot kS _ 0 rr s s' hD hM hH hL (hSp.mono (by omega)) h')
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have h' : tailK d m p slotIdx curSlot L.posPnl 0 s = .ok rr s' := h
    exact fn c rfl (fun _ => rfl) (StackStep.refl s 8)
      (o10_tailK pf hi curSlot _ _ _ s s' hD hM hH hL (hSp.mono (by omega)) h')

theorem o10_first {s : SvmState} {p mid r : UInt64} (hFR : FirstRes (LegMatch s p mid) 0 r) (hi : r.toNat < 8) :
    (Leg.read s (legPtrAt p r)).active ≠ 0 := by
  rcases hFR with ⟨-, -, hP, -⟩ | ⟨hM, -⟩
  · exact hP.1
  · subst hM; exact absurd hi (by decide)

/-- Probe branch: `set_bankruptMark` + `set_lastRefreshSlot` on the found leg after stack-only checks. -/
theorem o10_probe_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s sM s5 post : SvmState} (curSlot : UInt64) (hstep : MemStackOr s sM (fun _ => False))
    (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok () s5)
    (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) curSlot s5 = .ok () post) : TxCertS s post d m p := by
  have f := pf.leg hi
  have c0 : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p i)) := Ctx.init
  have c1 := c0.stackOnly f hstep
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
  obtain ⟨D', M', H', L', c, hact, hd, -⟩ :=
    o10_core pf hi curSlot false s s4 rr (D := Dex.read s d) (M := Market.read s m)
      (H := PortfolioHeader.read s p) (L := Leg.read s (legPtrAt p i)) rfl rfl rfl rfl hSp hSet
  obtain ⟨-, -, hD4, hM4, hH4, hoth, hMS⟩ :=
    TypedKernelInvPfl.freeLegIfEmpty_preserves_lockedMm pf hi s4 post hFree
  obtain ⟨idS, -⟩ := settleAndRefreshLeg_id pf hi hSp hSet
  have idF := freeLegIfEmpty_id pf hi hFree
  have gS : GSum s p → GSum s4 p := gsum_of_delta pf hi c rfl rfl hA hact hd
  have gF := freeLegIfEmpty_gsum pf hi hFree
  refine ⟨MemStackOr.trans_same (MemStackOr.weaken (fun x hx => TypedKernelInvPfl.wall_pflFoot pf hi hx) c.w)
      (MemStackOr.weaken (fun x hx => leg_foot pf hi hx) hMS), idS.trans idF, fun hI hC => ?_,
    fun hg => gF (gS hg)⟩
  obtain ⟨D'', M'', H'', L'', c2, k, -, -, -⟩ :=
    settleAndRefreshLeg_wire_act pf hi curSlot false s s4 rr rfl rfl rfl rfl hSp hI hC hSet
  rw [hD4, hM4, c2.rd, c2.rm]
  exact k

section Main
set_option hygiene false
local macro "o10b" : tactic =>
  `(tactic| (obtain ⟨_, _, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h; clear h; have h := h2; clear h2))
local macro "pg " L:ident : tactic =>
  `(tactic| (o10b; obtain ⟨_, rfl⟩ := ($L _ _ _ _).mp hk))
local macro "pr" : tactic =>
  `(tactic| (o10b; obtain ⟨hc, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hk))
local macro "o10i" : tactic =>
  `(tactic| (rcases dmp_ifRun h with ⟨-, h2⟩ | ⟨-, h2⟩))
local macro "o10n" : tactic => `(tactic| (clear h; have h := h2; clear h2))
local macro "o10rest" : tactic =>
  `(tactic| (
    pg Leg.get_entryK_ok_iff
    pr
    o10b
    have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by unfold POS_SCALE K_SCALE; decide
    obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec hdPos (hSp.mono (by omega)) hk
    pg Leg.get_posPnl_ok_iff
    pg PortfolioHeader.get_capital_ok_iff
    o10b
    obtain ⟨_, _, _, rfl⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hk
    pg Leg.get_lockedMm_ok_iff
    o10b
    obtain ⟨_, _, _, rfl⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hk
    pr
    obtain ⟨_, s5, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact o10_probe_cert pf hi _ hstep.2.1 h1 h2))
local macro "o10probe" : tactic =>
  `(tactic| (
    o10n
    pg Leg.get_side_ok_iff
    pg Leg.get_rawBasis_ok_iff
    pr
    o10i
    · o10n
      pg Market.get_kLong_ok_iff
      o10rest
    · o10n
      pg Market.get_kShort_ok_iff
      o10rest))
local macro "o10settle" : tactic =>
  `(tactic| (
    o10n
    pr
    obtain ⟨rr, s4, hSet, hFree⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact o10_settle_cert pf hi hSp hA hSet hFree))
set_option hygiene true

/-- **Op 10**: `refreshLeg` discharges `HandlerPres`. -/
theorem handleRefreshLeg_pres (w : TypedWorld) : HandlerPres w .refreshLeg := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  change Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi)
    = .ok () sPost at hRun
  unfold Core.TradeAndLiqOps.handleRefreshLeg at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff _ _ _ _ _).mp hRun
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hChk' : DMPChecks dex mkt pfl pid sP = .ok () s1 := hChk
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk' hR1 hR2
  have pf : PFrame (AccountView.dataPtr (u.b.slotPtr 0)) (AccountView.dataPtr (u.b.slotPtr 1))
      (AccountView.dataPtr (u.b.slotPtr 2)) := u.pf
  pg Market.get_status_ok_iff
  pr
  have hCert : TxCertS (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
    obtain ⟨slot, sC, hClk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hR0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
      (k := 96) (by omega)
    have hSt := o10_clk (hR0.mono (by omega)) hClk
    have hSp : StackRoom sC (40 + 8 + 8) := StackStep.room_after (need := 40 + 8 + 8) (k := 40) hR0 hSt.1
    refine txcert_stack pf hSt.2.1 ?_
    pg Market.get_marketId_ok_iff
    obtain ⟨slotIdx, sF, hFind, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    have h := h2
    clear h2
    obtain ⟨hEq, hFR⟩ := findLegLoop_spec (h := hFind)
    subst hEq
    clear hFind
    pr
    have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hc)
    have hA := o10_first hFR hi
    o10b
    obtain ⟨_, rfl⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hk
    o10i
    all_goals
      o10n
      o10b
      first
        | (obtain ⟨_, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp hk)
        | (obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hk)
      o10i
    · o10probe
    · o10settle
    · o10probe
    · o10settle
  exact dmp_stepFacts w hCpi hInv u hCert.toCert .refreshLeg

end Main


theorem settleAndRefreshLeg_frame {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {curSlot : UInt64} {ab : Bool} {s s' : SvmState} {rr : UInt64} (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i curSlot ab s = .ok rr s') :
    MemStackOr s s' (PflFoot d m p) ∧ StackStep s s' 56 := by
  obtain ⟨D', M', H', L', c, -, -, hst⟩ :=
    o10_core pf hi curSlot ab s s' rr (D := Dex.read s d) (M := Market.read s m)
      (H := PortfolioHeader.read s p) (L := Leg.read s (legPtrAt p i)) rfl rfl rfl rfl hSp h
  exact ⟨MemStackOr.weaken (fun x hx => TypedKernelInvPfl.wall_pflFoot pf hi hx) c.w, hst⟩

/-! ### Op 13 (`clearDeadLeg`) -/


set_option hygiene false
local macro "o13bd " v:ident " , " k:ident : tactic =>
  `(tactic| (obtain ⟨$v, _, $k, hn⟩ := (bind_ok_iff _ _ _ _ _).mp h; clear h))
local macro "o13bds " v:ident " , " s:ident " , " k:ident : tactic =>
  `(tactic| (obtain ⟨$v, $s, $k, hn⟩ := (bind_ok_iff _ _ _ _ _).mp h; clear h))
local macro "o13bd0 " k:ident : tactic =>
  `(tactic| (obtain ⟨_, _, $k, hn⟩ := (bind_ok_iff _ _ _ _ _).mp h; clear h))
local macro "o13nx" : tactic => `(tactic| (have h := hn; clear hn))
local macro "o13pg " L:ident : tactic =>
  `(tactic| (o13bd0 hk; obtain ⟨_, rfl⟩ := ($L _ _ _ _).mp hk; o13nx))
local macro "o13pn " v:ident " ← " L:ident : tactic =>
  `(tactic| (o13bd $v , hk; obtain ⟨_, rfl⟩ := ($L _ _ _ _).mp hk; o13nx))
local macro "o13pr" : tactic =>
  `(tactic| (o13bd0 hk; obtain ⟨hc, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hk; o13nx))
local macro "o13rb " h:ident : tactic => `(tactic| have $h := LeanSVM.Verify.bind_loadU8_ok $h)
local macro "o13rw " h:ident : tactic => `(tactic| have $h := LeanSVM.Verify.bind_loadU64_ok $h)
local macro "o13pc " h:ident " with " hc:ident : tactic =>
  `(tactic| obtain ⟨$hc, $h⟩ := LeanSVM.Verify.bind_require_ok $h)
set_option hygiene true

theorem o13_stack_cert {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (hS : MemStackOr s s' (fun _ => False)) : TxCert s s' d m p := by
  have eD : Dex.read s' d = Dex.read s d := Dex.read_eq_of_memStackOr pf.vd hS (fun _ _ h => h)
  have eM : Market.read s' m = Market.read s m := Market.read_eq_of_memStackOr pf.vm hS (fun _ _ h => h)
  have eH : PortfolioHeader.read s' p = PortfolioHeader.read s p :=
    PortfolioHeader.read_eq_of_memStackOr (pf.vp.mono (by decide)) hS (fun _ _ h => h)
  have eS : TypedCommitAndSplBridge.svmActiveLegSum s' p = TypedCommitAndSplBridge.svmActiveLegSum s p := by
    unfold TypedCommitAndSplBridge.svmActiveLegSum
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    have hj8 := Specs.ofNat_lt8 (List.mem_range.mp hj)
    have fl := pf.leg hj8
    rw [Leg.read_eq_of_memStackOr fl.vl hS (fun _ _ h => h)]
  refine ⟨MemStackOr.weaken (fun _ h => h.elim) hS, ⟨by rw [eD], by rw [eM], by rw [eM], by rw [eH], by rw [eH]⟩,
    fun hI hC => ⟨?_, fun hg => ?_⟩⟩
  · rw [eD, eM]; exact KeepsInv.refl hI hC
  · unfold GSum at hg ⊢
    rw [eH, eS]; exact hg

theorem o13_cond_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState}
    {D' : Dex} {M' : Market} {H' : PortfolioHeader} {L' : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D' M' H' L')
    (hH : H' = PortfolioHeader.read s p)
    (hL : L'.active = (Leg.read s (legPtrAt p i)).active ∧ L'.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm)
    (hK : MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) →
      KeepsInv (Dex.read s d) (Market.read s m) D' M') :
    MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) →
      KeepsInv (Dex.read s d) (Market.read s m) (Dex.read s' d) (Market.read s' m) ∧ (GSum s p → GSum s' p) := by
  intro hI hC
  refine ⟨by rw [c.rd, c.rm]; exact hK hI hC, fun hg => gsum_congr ?_ ?_ hg⟩
  · rw [c.rh, hH]
  · intro j hj
    by_cases hji : j = i
    · subst hji; rw [c.rl]; exact hL
    · rw [Ctx.other_leg pf hi hj (Ne.symm hji) c]; exact ⟨rfl, rfl⟩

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
  obtain ⟨hF, hst⟩ := settleAndRefreshLeg_frame pf hi hSp h
  obtain ⟨hId, hact⟩ := settleAndRefreshLeg_id pf hi hSp h
  refine ⟨⟨hF, hId, fun hI hC => ?_⟩, hst, hact⟩
  obtain ⟨D', M', H', L', c, k, hact', hd, -⟩ :=
    settleAndRefreshLeg_wire_act pf hi curSlot ab s s' rr rfl rfl rfl rfl hSp hI hC h
  exact ⟨by rw [c.rd, c.rm]; exact k, gsum_of_delta pf hi c rfl rfl hA hact' hd⟩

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
  refine ⟨hW, (syncLegMargins_id pf hi hSp h).1, fun hI hC => ⟨?_, hG⟩⟩
  rw [hD, hM]; exact KeepsInv.refl hI hC

theorem o13_free_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} (h : freeLegIfEmpty p i s = .ok () s') : TxCert s s' d m p := by
  obtain ⟨-, -, hD, hM, -, -, hMS⟩ := TypedKernelInvPfl.freeLegIfEmpty_preserves_lockedMm pf hi s s' h
  refine ⟨MemStackOr.weaken (fun x hx => leg_foot pf hi hx) hMS, freeLegIfEmpty_id pf hi h, fun hI hC => ⟨?_, ?_⟩⟩
  · rw [hD, hM]; exact KeepsInv.refl hI hC
  · exact freeLegIfEmpty_gsum pf hi h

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
  have c : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p i)) := Ctx.init
  stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s1 from s sp sp1
  stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s1 sp sp2
  sM (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk) as s3 from s2 sp sp3
  obtain ⟨_, s4, hk4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hL3 : (Leg.read s3 (legPtrAt p i)).active ≠ 0 := by rw [c.rl]; exact hA
  have hR : StackRoom s3 40 := ⟨by rw [sp3, sp2, sp1]; exact hSp.1, by rw [sp3, sp2, sp1]; exact hSp.2⟩
  have hW : TxCert s s3 d m p := by
    refine ⟨MemStackOr.weaken (fun x hx => TypedKernelInvPfl.wall_pflFoot pf hi hx) c.w,
      ⟨?_, ?_, ?_, ?_, ?_⟩, fun hI hC => ?_⟩
    · rw [c.rd]
    · rw [c.rm]
    · rw [c.rm]
    · rw [c.rh]
    · rw [c.rh]
    · exact o13_cond_ctx pf hi c rfl ⟨rfl, rfl⟩ (fun hI' hC' => ⟨hI', rfl, rfl, rfl, rfl, hC'⟩) hI hC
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
  have go : ∀ (sideLong : Bool) {s4 : SvmState},
      (if sideLong then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB wd
        else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB wd) s = .ok () s4 →
      (do
        Leg.set_side (legPtrAt p i) SIDE_FLAT
        Leg.set_rawBasis (legPtrAt p i) 0
        let _ ← Market.sub_activeLegs m 1
        syncLegMargins m p i curSlot
        freeLegIfEmpty p i : SolanaM Unit) s4 = .ok () post → TxCert s post d m p := by
    intro sideLong s4 hc h4
    obtain ⟨cc, hcs, hlegs⟩ := o13_close_cert pf hi sideLong rawB wd (hSp.mono (by omega)) hc
    refine cc.trans (o13_tail_cert pf hi curSlot (o13_room hSp hcs (by omega)) ?_ h4)
    rw [hlegs i hi]; exact hA
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨_, s4, hc, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact go true hc h4
  · obtain ⟨_, s4, hc, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact go false hc h4

/-! #### Freshness block: only the stack changes -/

private def AccMemUnchanged (s s' : SvmState) : Prop :=
  memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)

private theorem stackStep_mono {s1 s2 : SvmState} {k1 k2 : Nat}
    (h : StackStep s1 s2 k1) (hle : k1 ≤ k2) : StackStep s1 s2 k2 :=
  ⟨by have := h.1; omega, h.2⟩

private theorem do_if_val_jp_ok {α β : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α}
    {jp : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then (m1 >>= jp) else (m2 >>= jp)) s = .ok r s') :
    ∃ a s1, (if c then m1 else m2) s = .ok a s1 ∧ jp a s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢; exact h
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢; exact h

theorem o13_vlfam_spec (pflData lp mkt progId curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s 24)
    (hok : verifyLegFreshAgainstMkt pflData lp mkt progId curSlot requireLocked s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' 24 := by
  unfold verifyLegFreshAgainstMkt at hok
  rcases LeanSVM.Verify.bind_pureM_ok (PureM.requireKeyEq _ _ _) hok with ⟨_, _, hok⟩
  rcases bind_pureM_ok (PureM.dataLen _) hok with ⟨_, _, hok⟩
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU32_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok
  by_cases hNorm : (s.readU8 (lp + Leg.bankruptMarkOff) == 0 || requireLocked) = true
  · simp only [hNorm, ↓reduceIte] at hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU8_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨effRaw, s1, hEff, hok⟩
    have ⟨hAcc1, hSt1⟩ : AccMemUnchanged s s1 ∧ StackStep s s1 8 := by
      unfold sideEffQty effQtyCeil at hEff
      have hEff := bind_loadU64_ok hEff
      have hEff := bind_loadU64_ok hEff
      by_cases hr : (s.readU64 (AccountView.dataPtr mkt + if (s.readU8 (lp + Leg.sideOff) == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) == 0) = true
      · simp only [hr, ↓reduceIte] at hEff
        obtain ⟨_, hs1⟩ := (pure_ok_iff _ _ _ _).mp hEff
        subst s1
        exact ⟨fun _ _ => rfl, StackStep.refl s 8⟩
      · simp only [hr] at hEff
        by_cases hge : s.readU64 (AccountView.dataPtr mkt + if (s.readU8 (lp + Leg.sideOff) == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) ≥
            s.readU64 (AccountView.dataPtr mkt + if (s.readU8 (lp + Leg.sideOff) == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff)
        · simp only [hge, ↓reduceIte] at hEff
          obtain ⟨_, hs1⟩ := (pure_ok_iff _ _ _ _).mp hEff
          subst s1
          exact ⟨fun _ _ => rfl, StackStep.refl s 8⟩
        · simp only [hge, ↓reduceIte] at hEff
          have ⟨_, _, _, _, _, hSt1, hAcc1, _, _⟩ :=
            MathSpecs.mulDiv64Ceil_full_spec _ _ _ effRaw s s1 (hSp.mono (by omega)) hEff
          exact ⟨hAcc1, hSt1⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨expMm, s2, hMm, hok⟩
    have ⟨_, hStep2⟩ := Percolator.Core.Kernels.Specs.computeMarginWithFloor_spec (hSt1.room_after (need := 16) hSp) hMm
    have hAcc2 : AccMemUnchanged s1 s2 := fun x hx => hStep2.2.1 x (fun h => h.elim hx False.elim)
    have hSt2 : StackStep s1 s2 16 := hStep2.1
    have hok := bind_loadU64_ok hok
    rw [require_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_trans hAcc2 hAcc1, hSt1.trans hSt2⟩
  · simp only [hNorm, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨loss, s1, hCeil, hok⟩
    have ⟨_, hStep1⟩ := Percolator.Core.Kernels.Specs.mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hCeil
    have hAcc1 : AccMemUnchanged s s1 := fun x hx => hStep1.2.1 x (fun h => h.elim hx False.elim)
    have hSt1 : StackStep s s1 8 := hStep1.1
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    rw [require_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨hAcc1, stackStep_mono hSt1 (by omega)⟩

theorem o13_findArr_pure (mktArr lpKey i count : UInt64) :
    PureM (findMktInArrLoop mktArr lpKey i count) := by
  intro s r s' hok
  unfold findMktInArrLoop at hok
  by_cases hlt : i < count
  · simp only [hlt, ↓reduceDIte] at hok
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.pubkeyEq _ _) hok with ⟨eqB, _, hok⟩
    cases eqB
    · simp only [Bool.false_eq_true, ↓reduceIte] at hok
      exact o13_findArr_pure mktArr lpKey (i + 1) count s r s' hok
    · simp only [↓reduceIte, pure_ok_iff] at hok; exact hok.2
  · simp only [hlt, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
termination_by (count.toNat - i.toNat)
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hltN : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

theorem o13_findTrail_pure (cur lpKey rem : UInt64) :
    PureM (findMktInTrailLoop cur lpKey rem) := by
  intro s r s' hok
  unfold findMktInTrailLoop at hok
  by_cases hpos : rem > 0
  · simp only [hpos, ↓reduceDIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨tag, s1, hTag, hok⟩
    rw [rawLoadU8_ok_iff] at hTag; rcases hTag with ⟨_, hs1⟩; subst s1
    by_cases hnd : (tag == ABI.nonDupMarker) = true
    · simp only [hnd, ↓reduceIte] at hok
      rcases bind_pureM_ok (PureM.pubkeyEq _ _) hok with ⟨eqB, _, hok⟩
      cases eqB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hok
        rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨nxt, _, hok⟩
        exact o13_findTrail_pure nxt lpKey (rem - 1) s r s' hok
      · simp only [↓reduceIte, pure_ok_iff] at hok; exact hok.2
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hok
      rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨nxt, _, hok⟩
      exact o13_findTrail_pure nxt lpKey (rem - 1) s r s' hok
  · simp only [hpos, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
termination_by rem.toNat
decreasing_by
  all_goals
    have hposN : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp hpos
    have h1 : (1 : UInt64).toNat = 1 := rfl
    change (rem - 1).toNat < rem.toNat
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega

theorem o13_vlmf_spec (pflData lp freshCtx curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s 24)
    (hok : verifyLegMktFresh pflData lp freshCtx curSlot requireLocked s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' 24 := by
  unfold verifyLegMktFresh at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  rcases do_if_val_jp_ok hok with ⟨m1, s1, hM1, hok⟩
  have hs1 : s1 = s := by
    by_cases hna : s.readU64 (freshCtx + 16) > 0
    · simp only [hna, ↓reduceIte] at hM1; exact o13_findArr_pure _ _ _ _ s m1 s1 hM1
    · simp only [hna, ↓reduceIte, pure_ok_iff] at hM1; exact hM1.2
  subst s1
  dsimp only at hok
  have hTail : ∃ mFound,
      (do
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        verifyLegFreshAgainstMkt pflData lp mFound (s.readU64 (freshCtx + 0)) curSlot requireLocked) s = .ok () s' := by
    by_cases hm1 : (m1 != 0) = true
    · simp only [hm1, ↓reduceIte] at hok; rw [bind_ok_iff] at hok; rcases hok with ⟨mF, s2, hP, hT⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact ⟨mF, hT⟩
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases htc : s.readU64 (freshCtx + 32) > 0
      · simp only [htc, ↓reduceIte] at hok; rw [bind_ok_iff] at hok; rcases hok with ⟨mF, s2, hTr, hT⟩
        have hs2 : s2 = s := o13_findTrail_pure _ _ _ s mF s2 hTr; subst s2; exact ⟨mF, hT⟩
      · simp only [htc, ↓reduceIte] at hok; rw [bind_ok_iff] at hok; rcases hok with ⟨mF, s2, hP, hT⟩
        rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact ⟨mF, hT⟩
  rcases hTail with ⟨mFound, hok⟩
  have ⟨_, hok⟩ := bind_require_ok hok
  exact o13_vlfam_spec pflData lp mFound _ curSlot requireLocked s s' hSp hok


theorem o13_loop_stack (pflData freshCtx curSlot idx : UInt64) (rl : Bool) {s s' : SvmState}
    (hSp : StackRoom s ((MAX_LEGS - idx).toNat * 24))
    (h : checkAllLegsFreshLoop pflData freshCtx curSlot idx rl s = .ok () s') :
    MemStackOr s s' (fun _ => False) ∧ StackStep s s' ((MAX_LEGS - idx).toNat * 24) := by
  by_cases hge : idx ≥ MAX_LEGS
  · rw [checkAllLegsFreshLoop] at h; simp only [hge, ↓reduceDIte] at h
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨MemStackOr.refl _ _, StackStep.refl _ _⟩
  · rw [checkAllLegsFreshLoop] at h; simp only [hge, ↓reduceDIte] at h
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have hlt : idx.toNat < MAX_LEGS.toNat :=
      Nat.lt_of_not_ge (fun hh => hge (UInt64.le_iff_toNat_le.mpr hh))
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hn : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
    have hM : (MAX_LEGS - idx).toNat = 8 - idx.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
    have hM' : (MAX_LEGS - (idx + 1)).toNat = 8 - (idx.toNat + 1) := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8, hn]
    have hrest : ∀ mid : SvmState, MemStackOr s mid (fun _ => False) → StackStep s mid 24 →
        checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) rl mid = .ok () s' →
        MemStackOr s s' (fun _ => False) ∧ StackStep s s' ((MAX_LEGS - idx).toNat * 24) := by
      intro mid hm hst hr
      have hroom : StackRoom mid ((MAX_LEGS - (idx + 1)).toNat * 24) :=
        StackStep.room_after (hSp.mono (by rw [hM, hM']; omega)) hst
      obtain ⟨hm2, hst2⟩ := o13_loop_stack pflData freshCtx curSlot (idx + 1) rl hroom hr
      exact ⟨MemStackOr.trans_same hm hm2, stackStep_mono (hst.trans hst2) (by rw [hM, hM']; omega)⟩
    have hNoW : MemStackOr s s (fun _ => False) ∧ StackStep s s 24 := ⟨MemStackOr.refl _ _, StackStep.refl _ _⟩
    have hLive : ∀ mid, verifyLegMktFresh pflData (legPtrAt pflData idx) freshCtx curSlot rl s = .ok () mid →
        MemStackOr s mid (fun _ => False) ∧ StackStep s mid 24 := by
      intro mid hv
      obtain ⟨hAcc, hSt⟩ := o13_vlmf_spec _ _ _ _ _ s mid (hSp.mono (by rw [hM]; omega)) hv
      exact ⟨memStackOr_false_of_stack hAcc, hSt⟩
    o13rb h
    rcases dmp_ifRun h with ⟨ha, h⟩ | ⟨ha, h⟩
    · o13rb h
      rcases dmp_ifRun h with ⟨hs, h⟩ | ⟨hs, h⟩
      · o13rw h
        o13pc h with hSlot
        rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
        · o13rb h
          o13rw h
          o13rw h
          o13pc h with hLock
          rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
          · obtain ⟨_, after, hVerify, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
            exact hrest after (hLive after hVerify).1 (hLive after hVerify).2 h
          · exact hrest s hNoW.1 hNoW.2 h
        · rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
          · obtain ⟨_, after, hVerify, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
            exact hrest after (hLive after hVerify).1 (hLive after hVerify).2 h
          · exact hrest s hNoW.1 hNoW.2 h
      · exact hrest s hNoW.1 hNoW.2 h
    · exact hrest s hNoW.1 hNoW.2 h
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  all_goals
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have _hlt : idx.toNat < MAX_LEGS.toNat :=
      Nat.lt_of_not_ge (fun hh => hge (UInt64.le_iff_toNat_le.mpr hh))
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hadd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
    change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
    omega



theorem o13_alloc {n : UInt64} (hn : (n + 7) &&& 0xFFFFFFFFFFFFFFF8 = n) {s s1 : SvmState} {q : Ptr}
    (hr : StackRoom s n.toNat) (h : stackAlloc n s = .ok q s1) :
    q.toNat + n.toNat = s.stackSp.toNat ∧ s1.stackSp.toNat = q.toNat ∧ s1.mem = s.mem := by
  obtain ⟨hq, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h
  rw [hn] at hq
  have hle : n ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr hr.1
  have e := UInt64.toNat_sub_of_le s.stackSp n hle
  refine ⟨?_, rfl, rfl⟩
  rw [hq, e]; have := hr.1; omega

theorem o13_store {q o v : UInt64} {s s1 : SvmState} (hq : q.toNat + o.toNat + 8 ≤ STACK_MEM_HI.toNat)
    (h : storeU64 q o v s = .ok () s1) :
    MemStackOr s s1 (fun _ => False) ∧ s1.stackSp.toNat = s.stackSp.toNat := by
  have hHI : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have hadd : (q + o).toNat = q.toNat + o.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hw := LeanSVM.Verify.WritesWithin.storeU64 q o v (by rw [hadd]; omega) s () s1 h
  refine ⟨fun x hx => hw x (fun hsp => hx (Or.inl ?_)), by rw [storeU64_sp h]⟩
  unfold inSpan at hsp
  omega

theorem o13_mso_of_mem {s s' : SvmState} {W : Ptr → Prop} (e : s'.mem = s.mem) : MemStackOr s s' W :=
  fun x _ => by rw [e]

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
  have hHI : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c40 : (40 : UInt64).toNat = 40 := rfl
  have c0 : (0 : UInt64).toNat = 0 := rfl
  have c16 : (16 : UInt64).toNat = 16 := rfl
  have c24 : (24 : UInt64).toNat = 24 := rfl
  have c32 : (32 : UInt64).toNat = 32 := rfl
  have hX := hSp.2
  have hX2 := hSp.1
  obtain ⟨n, s0, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e0 : s = s0 := (PureM.numAccounts input s n s0 hk).symm
  subst e0
  obtain ⟨q1, s1, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hq1, hsp1, hmem1⟩ := o13_alloc (n := 8) (by decide) (hSp.mono (by decide)) hk
  obtain ⟨_, s2, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hm2, hsp2⟩ := o13_store (by omega) hk
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals
    obtain ⟨ts, s3, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have e3 : s2 = s3 := by
      first
      | exact (PureM.nextCursor _ s2 ts s3 hk).symm
      | exact (PureM.pure _ s2 ts s3 hk).symm
    subst e3
    obtain ⟨q2, s4, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hq2, hsp4, hmem4⟩ := o13_alloc (n := 40) (by decide)
      ⟨by omega, by omega⟩ hk
    obtain ⟨_, s5, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hm5, hsp5⟩ := o13_store (by omega) hk
    obtain ⟨_, s6, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hm6, hsp6⟩ := o13_store (by omega) hk
    obtain ⟨_, s7, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hm7, hsp7⟩ := o13_store (by omega) hk
    obtain ⟨_, s8, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hm8, hsp8⟩ := o13_store (by omega) hk
    obtain ⟨_, s9, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hm9, hsp9⟩ := o13_store (by omega) hk
    obtain ⟨_, s10, hkL, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
    obtain ⟨hmL, hstL⟩ := o13_loop_stack fData q2 curSlot 0 false
      (s := s9) (by rw [h192]; exact ⟨by rw [hsp9, hsp8, hsp7, hsp6, hsp5, hsp4]; omega,
        by rw [hsp9, hsp8, hsp7, hsp6, hsp5, hsp4]; omega⟩) hkL
    rw [h192] at hstL
    refine ⟨s10, ?_, ?_, h⟩
    · exact MemStackOr.trans_same (o13_mso_of_mem hmem1)
        (MemStackOr.trans_same hm2 (MemStackOr.trans_same (o13_mso_of_mem hmem4)
          (MemStackOr.trans_same hm5 (MemStackOr.trans_same hm6 (MemStackOr.trans_same hm7
            (MemStackOr.trans_same hm8 (MemStackOr.trans_same hm9 hmL)))))))
    · unfold StackStep at hstL ⊢
      omega


theorem o13_getClockSlot_step (slotOut : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 41)
    (hok : Percolator.Core.Kernels.getClockSlot s = .ok slotOut s') :
    slotOut = s.slot ∧ AccMemUnchanged s s' ∧ StackStep s s' 40 := by
  have hG : LeanSVM.getClockSlot s = .ok slotOut s' := by
    unfold Percolator.Core.Kernels.getClockSlot at hok
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    obtain ⟨buf, s1, h1, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
    obtain ⟨rc, s2, h2, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
    obtain ⟨_, s3, h3, h4⟩ := (bind_ok_iff _ _ _ _ _).mp hok
    obtain ⟨hrc, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h3
    exact (bind_ok_iff _ _ _ _ _).mpr ⟨buf, s1, h1,
      (bind_ok_iff _ _ _ _ _).mpr ⟨rc, s3, h2,
        (bind_ok_iff _ _ _ _ _).mpr ⟨(), s3, (require_ok_iff _ _ _ _ _).mpr ⟨hrc, rfl⟩,
          by simpa only [loadU64, rawLoadU64, u64_add_0] using h4⟩⟩⟩
  have ⟨hSl, _, hSp', hAcc, _⟩ :=
    DoStep.do_getSlot_ok (by have := hSp.1; omega) hSp.2 hG
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [u64_sub_toNat_noWrap (by have := hSp.1; omega), h40]
  exact ⟨hSl, hAcc, by rw [hSp', hSubNat]; omega, by rw [hSp', hSubNat]; omega⟩

theorem o13_clock {s s' : SvmState} {r : UInt64} (hSp : StackRoom s 41)
    (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') :
    MemStackOr s s' (fun _ => False) ∧ StackStep s s' 40 := by
  obtain ⟨-, hAcc, hSt⟩ := o13_getClockSlot_step r s s' hSp h
  exact ⟨memStackOr_false_of_stack hAcc, hSt⟩


theorem o13_find_active {p mid : UInt64} {s s' : SvmState} {r : UInt64} (hi : r.toNat < 8)
    (h : findLegLoop p mid 0 s = .ok r s') : (Leg.read s' (legPtrAt p r)).active ≠ 0 := by
  obtain ⟨he, hF⟩ := findLegLoop_spec _ _ _ _ _ _ h
  subst he
  rcases hF with ⟨_, _, hP, _⟩ | ⟨hM, _⟩
  · exact hP.1
  · exfalso
    have h8 : MAX_LEGS.toNat = 8 := rfl
    rw [hM, h8] at hi
    omega


/-- **Op 13**: `clearDeadLeg` discharges `HandlerPres`. -/
theorem handleClearDeadLeg_pres (w : TypedWorld) : HandlerPres w .clearDeadLeg := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  change Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi)
    = .ok () sPost at hRun
  unfold Core.TradeAndLiqOps.handleClearDeadLeg at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff _ _ _ _ _).mp hRun
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hChk' : DMPChecks dex mkt pfl pid sP = .ok () s1 := hChk
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk' hR1 hR2
  have pf : PFrame (AccountView.dataPtr (u.b.slotPtr 0)) (AccountView.dataPtr (u.b.slotPtr 1))
      (AccountView.dataPtr (u.b.slotPtr 2)) := u.pf
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (Nat.le_refl _)
  o13pn st ← Market.get_status_ok_iff
  o13pr
  o13bds curSlot , sc , hClk
  o13nx
  obtain ⟨hClkM, hClkS⟩ := o13_clock (hSp0.mono (by omega)) hClk
  o13pg Market.get_marketId_ok_iff
  o13bd slotIdx , hFind
  have hAct0 := hFind
  obtain ⟨he, -⟩ := findLegLoop_spec _ _ _ _ _ _ hFind
  subst he
  o13nx
  o13pr
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hc)
  have hAct := o13_find_active hi hAct0
  o13bd0 hk
  obtain ⟨_, rfl⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hk
  o13nx
  o13pn side ← Leg.get_side_ok_iff
  o13pn rawB ← Leg.get_rawBasis_ok_iff
  o13pr
  o13bds sf , s2 , hSettle
  o13nx
  have c1 := o13_stack_cert pf hClkM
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
  have hAct3 : (Leg.read s3 (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx)).active ≠ 0 := by
    rw [Leg.read_eq_of_memStackOr (pf.leg hi).vl hm3 (fun _ _ h => h), hAct2]; exact hAct
  have hRoom3 : StackRoom s3 56 := o13_room hSp0 ((hClkS.trans hS2).trans hst3) (by omega)
  have c3 := o13_stack_cert pf hm3
  have c4 := o13_rest_cert pf hi curSlot rawB side (st == STATUS_WINDDOWN) hRoom3 hAct3 hRest
  exact dmp_stepFacts w hCpi hInv u (c1.trans (c2.trans (c3.trans c4))) .clearDeadLeg


end Percolator.Verify.TypedTradeWire1
