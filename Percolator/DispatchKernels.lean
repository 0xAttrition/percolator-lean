/-
  Percolator.DispatchKernels
  Pure-kernel compiled conservation, aggregate-sync, and memory-frame proofs for ALL
  16 shared kernel subroutines in `Percolator/Program.lean`, WITH PRICES, `kLong`, `kShort`,
  `adlLong`, `adlShort`, `insFronted`, `realizedPool`, `deficitMode`, AND `status` ALL FREE!

  Uses the compositional `AcctDelta1` / `KernelRel1` / `KernelRel2` algebra so every single
  memory store composes in 1 line by transitivity (`AcctDelta1.trans`) and projects to
  exact 5-bucket conservation + per-account aggregate sync via `omega`.

  ZERO `sorry`, ZERO custom axioms, ZERO `bv_decide`, ZERO assumed postconditions:
  strictly `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import Percolator.DispatchCore

namespace Percolator.UserSecurity

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
open Percolator.Program

/-! ===========================================================================
    SECTION 1: COMPOSABLE ACCOUNTING DELTA & CONSERVATION ALGEBRA
    =========================================================================== -/

/-- Sum of the 5 DEX accounting buckets (`C + I + R + S + F`) directly from `SvmState.mem`. -/
def dexFiveSum (s : SvmState) (dData : Ptr) : Nat :=
  (s.readU64 (dData + DexOff.totalCapital)).toNat +
  (s.readU64 (dData + DexOff.totalInsurance)).toNat +
  (s.readU64 (dData + DexOff.totalResidual)).toNat +
  (s.readU64 (dData + DexOff.totalSurplus)).toNat +
  (s.readU64 (dData + DexOff.totalRewards)).toNat

/-- Total portfolio capital (`freeCapital + totalLockedMm`) directly from `SvmState.mem`. -/
def pflCap (s : SvmState) (pData : Ptr) : Nat :=
  (s.readU64 (pData + PflOff.capital)).toNat +
  (s.readU64 (pData + PflOff.totalLockedMm)).toNat

def mktIns (s : SvmState) (mData : Ptr) : Nat := (s.readU64 (mData + MktOff.insurance)).toNat
def mktRes (s : SvmState) (mData : Ptr) : Nat := (s.readU64 (mData + MktOff.realizedPool)).toNat
def mktRew (s : SvmState) (mData : Ptr) : Nat := (s.readU64 (mData + MktOff.rewardAccrued)).toNat

def DexMetaEq (dData : Ptr) (s s' : SvmState) : Prop :=
  s'.readU32 (dData + DexOff.magic) = s.readU32 (dData + DexOff.magic) ∧
  readPubkey s' (dData + DexOff.quoteMint) = readPubkey s (dData + DexOff.quoteMint) ∧
  readPubkey s' (dData + DexOff.vaultPda)  = readPubkey s (dData + DexOff.vaultPda) ∧
  readPubkey s' (dData + DexOff.feeVault)  = readPubkey s (dData + DexOff.feeVault) ∧
  s'.readU64 (dData + DexOff.vaultBalance) = s.readU64 (dData + DexOff.vaultBalance)

def MktMetaEq (mData : Ptr) (s s' : SvmState) : Prop :=
  s'.readU32 (mData + MktOff.magic) = s.readU32 (mData + MktOff.magic) ∧
  s'.readU8  (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∧
  readPubkey s' (mData + MktOff.dex) = readPubkey s (mData + MktOff.dex) ∧
  s'.readU64 (mData + MktOff.rewardBps) = s.readU64 (mData + MktOff.rewardBps)

def PflMetaEq (pData : Ptr) (s s' : SvmState) : Prop :=
  s'.readU32 (pData + PflOff.magic) = s.readU32 (pData + PflOff.magic) ∧
  readPubkey s' (pData + PflOff.dex) = readPubkey s (pData + PflOff.dex) ∧
  readPubkey s' (pData + PflOff.owner) = readPubkey s (pData + PflOff.owner)

theorem DexMetaEq.refl (d : Ptr) (s : SvmState) : DexMetaEq d s s := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem DexMetaEq.trans {d : Ptr} {s₁ s₂ s₃ : SvmState}
    (h1 : DexMetaEq d s₁ s₂) (h2 : DexMetaEq d s₂ s₃) : DexMetaEq d s₁ s₃ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem MktMetaEq.refl (m : Ptr) (s : SvmState) : MktMetaEq m s s := ⟨rfl, rfl, rfl, rfl⟩
theorem MktMetaEq.trans {m : Ptr} {s₁ s₂ s₃ : SvmState}
    (h1 : MktMetaEq m s₁ s₂) (h2 : MktMetaEq m s₂ s₃) : MktMetaEq m s₁ s₃ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem PflMetaEq.refl (p : Ptr) (s : SvmState) : PflMetaEq p s s := ⟨rfl, rfl, rfl⟩
theorem PflMetaEq.trans {p : Ptr} {s₁ s₂ s₃ : SvmState}
    (h1 : PflMetaEq p s₁ s₂) (h2 : PflMetaEq p s₂ s₃) : PflMetaEq p s₁ s₃ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

structure ValidLayout1 (dData mData pData : Ptr) : Prop where
  dLo : ACC_MEM_LO.toNat ≤ dData.toNat
  dHi : dData.toNat + DexOff.size.toNat < 2 ^ 64
  mLo : ACC_MEM_LO.toNat ≤ mData.toNat
  mHi : mData.toNat + MktOff.size.toNat < 2 ^ 64
  pLo : ACC_MEM_LO.toNat ≤ pData.toNat
  pHi : pData.toNat + PflOff.size.toNat < 2 ^ 64
  dm  : spansDisjoint dData DexOff.size mData MktOff.size
  dp  : spansDisjoint dData DexOff.size pData PflOff.size
  mp  : spansDisjoint mData MktOff.size pData PflOff.size

structure ValidLayout2 (dData mData p1Data p2Data : Ptr) : Prop where
  l1  : ValidLayout1 dData mData p1Data
  l2  : ValidLayout1 dData mData p2Data
  p12 : spansDisjoint p1Data PflOff.size p2Data PflOff.size

theorem ValidLayout2.swap {d m p1 p2 : Ptr} (h : ValidLayout2 d m p1 p2) :
    ValidLayout2 d m p2 p1 := ⟨h.l2, h.l1, h.p12.symm⟩

private theorem spansDisjoint_not_inSpan {b1 l1 b2 l2 a : UInt64}
    (hd : spansDisjoint b1 l1 b2 l2) (h1 : inSpan b1 l1 a) : ¬ inSpan b2 l2 a := by
  intro h2; unfold inSpan at h1 h2; rcases hd with h | h <;> omega

private theorem spansDisjoint_symm {b1 l1 b2 l2 : UInt64}
    (h : spansDisjoint b1 l1 b2 l2) : spansDisjoint b2 l2 b1 l1 := h.symm

private theorem stack_sub_trans {a b c d1 d2 d3 : Nat}
    (h1 : a - d1 ≤ b) (h2 : b - d2 ≤ c) (hSum : d1 + d2 ≤ d3 := by decide) : a - d3 ≤ c := by omega

private theorem stack_lo_of_sub {a b d need : Nat}
    (hLo : need + d ≤ a) (hSub : a - d ≤ b) : need ≤ b := by omega

private theorem stack_lo_const {a b d need : Nat}
    (hLo : 1024 ≤ a) (hSub : a - d ≤ b) (hFit : need + d ≤ 1024 := by decide) : need ≤ b := by omega

private theorem stack_lo_const3072 {a b d need : Nat}
    (hLo : 3072 ≤ a) (hSub : a - d ≤ b) (hFit : need + d ≤ 3072 := by decide) : need ≤ b := by omega

private theorem outer_ite_true {p : Prop} [Decidable p] {α : Type} {a b : SvmState → α}
    {s : SvmState} {r : α} (hp : p) (h : (if p then a else b) s = r) : a s = r := by
  rw [ite_eq_left_iff.mpr (fun hn => absurd hp hn)] at h; exact h

private theorem outer_ite_false {p : Prop} [Decidable p] {α : Type} {a b : SvmState → α}
    {s : SvmState} {r : α} (hp : ¬ p) (h : (if p then a else b) s = r) : b s = r := by
  rw [ite_eq_right_iff.mpr (fun ht => absurd ht hp)] at h; exact h

/-- Per-market insurance safety preserved by every kernel step:
    1. `MktOff.maxFrontBps` is birth-immutable (never overwritten after `CreateMarket`),
    2. `MktOff.totalInsShares` is never altered by trading/settlement/liquidation/dust kernels,
    3. Whenever `maxFrontBps = 0` (fronting disabled) AND `0 < totalInsShares` (an LP holds shares),
       the market's isolated insurance pot `mktIns` is **monotonically non-decreasing**! -/
def MktInsPres (mData : Ptr) (s s' : SvmState) : Prop :=
  s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) ∧
  s'.readU64 (mData + MktOff.totalInsShares) = s.readU64 (mData + MktOff.totalInsShares) ∧
  (s.readU16 (mData + MktOff.maxFrontBps) = 0 →
   0 < (s.readU64 (mData + MktOff.totalInsShares)).toNat →
   mktIns s mData ≤ mktIns s' mData)

theorem MktInsPres.refl (m : Ptr) (s : SvmState) : MktInsPres m s s :=
  ⟨rfl, rfl, fun _ _ => Nat.le_refl _⟩

theorem MktInsPres.trans {m : Ptr} {s₁ s₂ s₃ : SvmState}
    (h1 : MktInsPres m s₁ s₂) (h2 : MktInsPres m s₂ s₃) : MktInsPres m s₁ s₃ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun hMfb hSh =>
    Nat.le_trans (h1.2.2 hMfb hSh)
      (h2.2.2 (h1.1.trans hMfb) (by rw [h1.2.1]; exact hSh))⟩

structure AcctDelta1 (d m p : Ptr) (dC dI dR dS dF dpC dmI dmR dmF : Int) (s s' : SvmState) : Prop where
  memOutside : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
    ¬ inSpan d DexOff.size a → ¬ inSpan m MktOff.size a → ¬ inSpan p PflOff.size a →
    s'.mem a = s.mem a
  dexMeta : DexMetaEq d s s'
  mktMeta : MktMetaEq m s s'
  pflMeta : PflMetaEq p s s'
  eqC  : ((s'.readU64 (d + DexOff.totalCapital)).toNat : Int)   = (s.readU64 (d + DexOff.totalCapital)).toNat   + dC
  eqI  : ((s'.readU64 (d + DexOff.totalInsurance)).toNat : Int) = (s.readU64 (d + DexOff.totalInsurance)).toNat + dI
  eqR  : ((s'.readU64 (d + DexOff.totalResidual)).toNat : Int)  = (s.readU64 (d + DexOff.totalResidual)).toNat  + dR
  eqS  : ((s'.readU64 (d + DexOff.totalSurplus)).toNat : Int)   = (s.readU64 (d + DexOff.totalSurplus)).toNat   + dS
  eqF  : ((s'.readU64 (d + DexOff.totalRewards)).toNat : Int)   = (s.readU64 (d + DexOff.totalRewards)).toNat   + dF
  eqPC : (pflCap s' p : Int) = (pflCap s p : Int) + dpC
  eqMI : (mktIns s' m : Int) = (mktIns s m : Int) + dmI
  eqMR : (mktRes s' m : Int) = (mktRes s m : Int) + dmR
  eqMF : (mktRew s' m : Int) = (mktRew s m : Int) + dmF
  stackLe : s'.stackSp.toNat ≤ s.stackSp.toNat
  cpiEq   : s'.cpiHandler = s.cpiHandler
  mfbEq   : s'.readU16 (m + MktOff.maxFrontBps) = s.readU16 (m + MktOff.maxFrontBps)
  shEq    : s'.readU64 (m + MktOff.totalInsShares) = s.readU64 (m + MktOff.totalInsShares)

structure KernelRel1 (dData mData pData : Ptr) (s s' : SvmState) : Prop where
  memOutside : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
    ¬ inSpan dData DexOff.size a → ¬ inSpan mData MktOff.size a → ¬ inSpan pData PflOff.size a →
    s'.mem a = s.mem a
  dexMeta : DexMetaEq dData s s'
  mktMeta : MktMetaEq mData s s'
  pflMeta : PflMetaEq pData s s'
  fiveEq  : dexFiveSum s' dData = dexFiveSum s dData
  capSync : (s'.readU64 (dData + DexOff.totalCapital)).toNat + pflCap s pData =
            (s.readU64 (dData + DexOff.totalCapital)).toNat + pflCap s' pData
  insSync : (s'.readU64 (dData + DexOff.totalInsurance)).toNat + mktIns s mData =
            (s.readU64 (dData + DexOff.totalInsurance)).toNat + mktIns s' mData
  resSync : (s'.readU64 (dData + DexOff.totalResidual)).toNat + mktRes s mData =
            (s.readU64 (dData + DexOff.totalResidual)).toNat + mktRes s' mData
  rewSync : (s'.readU64 (dData + DexOff.totalRewards)).toNat + mktRew s mData =
            (s.readU64 (dData + DexOff.totalRewards)).toNat + mktRew s' mData
  stackLe : s'.stackSp.toNat ≤ s.stackSp.toNat
  cpiEq   : s'.cpiHandler = s.cpiHandler
  mktInsPres : MktInsPres mData s s'

structure KernelRel2 (dData mData p1Data p2Data : Ptr) (s s' : SvmState) : Prop where
  memOutside : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
    ¬ inSpan dData DexOff.size a → ¬ inSpan mData MktOff.size a →
    ¬ inSpan p1Data PflOff.size a → ¬ inSpan p2Data PflOff.size a →
    s'.mem a = s.mem a
  dexMeta  : DexMetaEq dData s s'
  mktMeta  : MktMetaEq mData s s'
  pfl1Meta : PflMetaEq p1Data s s'
  pfl2Meta : PflMetaEq p2Data s s'
  fiveEq   : dexFiveSum s' dData = dexFiveSum s dData
  capSync  : (s'.readU64 (dData + DexOff.totalCapital)).toNat + pflCap s p1Data + pflCap s p2Data =
             (s.readU64 (dData + DexOff.totalCapital)).toNat + pflCap s' p1Data + pflCap s' p2Data
  insSync  : (s'.readU64 (dData + DexOff.totalInsurance)).toNat + mktIns s mData =
             (s.readU64 (dData + DexOff.totalInsurance)).toNat + mktIns s' mData
  resSync  : (s'.readU64 (dData + DexOff.totalResidual)).toNat + mktRes s mData =
             (s.readU64 (dData + DexOff.totalResidual)).toNat + mktRes s' mData
  rewSync  : (s'.readU64 (dData + DexOff.totalRewards)).toNat + mktRew s mData =
             (s.readU64 (dData + DexOff.totalRewards)).toNat + mktRew s' mData
  stackLe  : s'.stackSp.toNat ≤ s.stackSp.toNat
  cpiEq    : s'.cpiHandler = s.cpiHandler
  mktInsPres : MktInsPres mData s s'

theorem AcctDelta1.refl (d m p : Ptr) (s : SvmState) :
    AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s s :=
  ⟨fun _ _ _ _ _ => rfl, .refl d s, .refl m s, .refl p s,
   by omega, by omega, by omega, by omega, by omega,
   by omega, by omega, by omega, by omega, Nat.le_refl _, rfl, rfl, rfl⟩

theorem AcctDelta1.trans {d m p : Ptr}
    {dC1 dI1 dR1 dS1 dF1 dpC1 dmI1 dmR1 dmF1 dC2 dI2 dR2 dS2 dF2 dpC2 dmI2 dmR2 dmF2 : Int}
    {s₁ s₂ s₃ : SvmState}
    (h1 : AcctDelta1 d m p dC1 dI1 dR1 dS1 dF1 dpC1 dmI1 dmR1 dmF1 s₁ s₂)
    (h2 : AcctDelta1 d m p dC2 dI2 dR2 dS2 dF2 dpC2 dmI2 dmR2 dmF2 s₂ s₃) :
    AcctDelta1 d m p (dC1+dC2) (dI1+dI2) (dR1+dR2) (dS1+dS2) (dF1+dF2)
      (dpC1+dpC2) (dmI1+dmI2) (dmR1+dmR2) (dmF1+dmF2) s₁ s₃ :=
  ⟨fun a ha hd hm hp => (h2.memOutside a ha hd hm hp).trans (h1.memOutside a ha hd hm hp),
   h1.dexMeta.trans h2.dexMeta, h1.mktMeta.trans h2.mktMeta, h1.pflMeta.trans h2.pflMeta,
   by have := h1.eqC; have := h2.eqC; omega,
   by have := h1.eqI; have := h2.eqI; omega,
   by have := h1.eqR; have := h2.eqR; omega,
   by have := h1.eqS; have := h2.eqS; omega,
   by have := h1.eqF; have := h2.eqF; omega,
   by have := h1.eqPC; have := h2.eqPC; omega,
   by have := h1.eqMI; have := h2.eqMI; omega,
   by have := h1.eqMR; have := h2.eqMR; omega,
   by have := h1.eqMF; have := h2.eqMF; omega,
   Nat.le_trans h2.stackLe h1.stackLe, h2.cpiEq.trans h1.cpiEq,
   h2.mfbEq.trans h1.mfbEq, h2.shEq.trans h1.shEq⟩

theorem AcctDelta1.congr {d m p : Ptr}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Int} {s s' : SvmState}
    (h : AcctDelta1 d m p a1 a2 a3 a4 a5 a6 a7 a8 a9 s s')
    (e1 : a1 = b1) (e2 : a2 = b2) (e3 : a3 = b3) (e4 : a4 = b4) (e5 : a5 = b5)
    (e6 : a6 = b6) (e7 : a7 = b7) (e8 : a8 = b8) (e9 : a9 = b9) :
    AcctDelta1 d m p b1 b2 b3 b4 b5 b6 b7 b8 b9 s s' := by
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9; exact h

theorem AcctDelta1.trans0 {d m p : Ptr} {s₁ s₂ s₃ : SvmState}
    (h1 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s₁ s₂)
    (h2 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s₂ s₃) :
    AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s₁ s₃ :=
  (h1.trans h2).congr rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem AcctDelta1.toRel1_withInsPres {d m p : Ptr} {dC dI dR dS dF dpC dmI dmR dmF : Int} {s s' : SvmState}
    (h : AcctDelta1 d m p dC dI dR dS dF dpC dmI dmR dmF s s')
    (hZero : dC + dI + dR + dS + dF = 0)
    (hC : dC = dpC) (hI : dI = dmI) (hR : dR = dmR) (hF : dF = dmF)
    (hInsMono : s.readU16 (m + MktOff.maxFrontBps) = 0 →
                0 < (s.readU64 (m + MktOff.totalInsShares)).toNat →
                mktIns s m ≤ mktIns s' m) :
    KernelRel1 d m p s s' :=
  ⟨h.memOutside, h.dexMeta, h.mktMeta, h.pflMeta,
   by unfold dexFiveSum; have := h.eqC; have := h.eqI; have := h.eqR; have := h.eqS; have := h.eqF; omega,
   by have := h.eqC; have := h.eqPC; omega,
   by have := h.eqI; have := h.eqMI; omega,
   by have := h.eqR; have := h.eqMR; omega,
   by have := h.eqF; have := h.eqMF; omega,
   h.stackLe, h.cpiEq, ⟨h.mfbEq, h.shEq, hInsMono⟩⟩

theorem AcctDelta1.toRel1 {d m p : Ptr} {dC dI dR dS dF dpC dmI dmR dmF : Int} {s s' : SvmState}
    (h : AcctDelta1 d m p dC dI dR dS dF dpC dmI dmR dmF s s')
    (hZero : dC + dI + dR + dS + dF = 0)
    (hC : dC = dpC) (hI : dI = dmI) (hR : dR = dmR) (hF : dF = dmF)
    (hInsNonNeg : 0 ≤ dmI := by omega) :
    KernelRel1 d m p s s' :=
  h.toRel1_withInsPres hZero hC hI hR hF (fun _ _ => by have := h.eqMI; omega)

theorem KernelRel1.refl (d m p : Ptr) (s : SvmState) : KernelRel1 d m p s s :=
  (AcctDelta1.refl d m p s).toRel1 (by omega) rfl rfl rfl rfl

theorem KernelRel1.trans {d m p : Ptr} {s₁ s₂ s₃ : SvmState}
    (h1 : KernelRel1 d m p s₁ s₂) (h2 : KernelRel1 d m p s₂ s₃) : KernelRel1 d m p s₁ s₃ :=
  ⟨fun a ha hd hm hp => (h2.memOutside a ha hd hm hp).trans (h1.memOutside a ha hd hm hp),
   h1.dexMeta.trans h2.dexMeta, h1.mktMeta.trans h2.mktMeta, h1.pflMeta.trans h2.pflMeta,
   h2.fiveEq.trans h1.fiveEq,
   by have := h1.capSync; have := h2.capSync; omega,
   by have := h1.insSync; have := h2.insSync; omega,
   by have := h1.resSync; have := h2.resSync; omega,
   by have := h1.rewSync; have := h2.rewSync; omega,
   Nat.le_trans h2.stackLe h1.stackLe, h2.cpiEq.trans h1.cpiEq,
   h1.mktInsPres.trans h2.mktInsPres⟩

theorem KernelRel2.refl (d m p1 p2 : Ptr) (s : SvmState) : KernelRel2 d m p1 p2 s s :=
  ⟨fun _ _ _ _ _ _ => rfl, .refl d s, .refl m s, .refl p1 s, .refl p2 s,
   rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, .refl m s⟩

theorem KernelRel2.trans {d m p1 p2 : Ptr} {s₁ s₂ s₃ : SvmState}
    (h1 : KernelRel2 d m p1 p2 s₁ s₂) (h2 : KernelRel2 d m p1 p2 s₂ s₃) : KernelRel2 d m p1 p2 s₁ s₃ :=
  ⟨fun a ha hd hm hp1 hp2 => (h2.memOutside a ha hd hm hp1 hp2).trans (h1.memOutside a ha hd hm hp1 hp2),
   h1.dexMeta.trans h2.dexMeta, h1.mktMeta.trans h2.mktMeta,
   h1.pfl1Meta.trans h2.pfl1Meta, h1.pfl2Meta.trans h2.pfl2Meta,
   h2.fiveEq.trans h1.fiveEq,
   by have := h1.capSync; have := h2.capSync; omega,
   by have := h1.insSync; have := h2.insSync; omega,
   by have := h1.resSync; have := h2.resSync; omega,
   by have := h1.rewSync; have := h2.rewSync; omega,
   Nat.le_trans h2.stackLe h1.stackLe, h2.cpiEq.trans h1.cpiEq,
   h1.mktInsPres.trans h2.mktInsPres⟩

theorem KernelRel2.swap {d m p1 p2 : Ptr} {s s' : SvmState}
    (h : KernelRel2 d m p1 p2 s s') : KernelRel2 d m p2 p1 s s' :=
  ⟨fun a ha hd hm hp2 hp1 => h.memOutside a ha hd hm hp1 hp2,
   h.dexMeta, h.mktMeta, h.pfl2Meta, h.pfl1Meta,
   h.fiveEq, by have := h.capSync; omega, h.insSync, h.resSync, h.rewSync, h.stackLe, h.cpiEq,
   h.mktInsPres⟩

theorem AcctDelta1.of_accUnchanged {d m p : Ptr} {s s' : SvmState}
    (hL : ValidLayout1 d m p) (hU : AccMemUnchanged s s') :
    AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s s' := by
  have hRd64 : ∀ (b off sz : UInt64), ACC_MEM_LO.toNat ≤ b.toNat →
      b.toNat + sz.toNat < 2 ^ 64 → off.toNat + 8 ≤ sz.toNat →
      s'.readU64 (b + off) = s.readU64 (b + off) := fun b off sz hLo hHi hOff => by
    have hbo := u64_add_toNat_noWrap b off (by omega)
    exact hU.readU64_eq (b + off) (by omega) (by omega)
  have hRd32 : ∀ (b off sz : UInt64), ACC_MEM_LO.toNat ≤ b.toNat →
      b.toNat + sz.toNat < 2 ^ 64 → off.toNat + 4 ≤ sz.toNat →
      s'.readU32 (b + off) = s.readU32 (b + off) := fun b off sz hLo hHi hOff =>
    readU32_eq_of_memEqRange s' s rfl rfl (fun a ha => hU.memAbove a (Nat.le_trans hLo ha.1)) hHi hOff
  have hRdPk : ∀ (b off sz : UInt64), ACC_MEM_LO.toNat ≤ b.toNat →
      b.toNat + sz.toNat < 2 ^ 64 → off.toNat + 32 ≤ sz.toNat →
      readPubkey s' (b + off) = readPubkey s (b + off) := fun b off sz hLo hHi hOff => by
    have hbo := u64_add_toNat_noWrap b off (by omega)
    exact hU.readPubkey_eq (b + off) (by omega) (by omega)
  have hRd8 : ∀ (b off sz : UInt64), ACC_MEM_LO.toNat ≤ b.toNat →
      b.toNat + sz.toNat < 2 ^ 64 → off.toNat + 1 ≤ sz.toNat →
      s'.readU8 (b + off) = s.readU8 (b + off) := fun b off sz hLo hHi hOff => by
    have hbo := u64_add_toNat_noWrap b off (by omega)
    exact hU.readU8_eq (b + off) (by omega)
  have hRd16 : ∀ (b off sz : UInt64), ACC_MEM_LO.toNat ≤ b.toNat →
      b.toNat + sz.toNat < 2 ^ 64 → off.toNat + 2 ≤ sz.toNat →
      s'.readU16 (b + off) = s.readU16 (b + off) := fun b off sz hLo hHi hOff => by
    unfold SvmState.readU16
    have hbo := u64_add_toNat_noWrap b off (by omega)
    have hbo1 := u64_add_toNat_noWrap (b + off) 1 (by have : (1 : UInt64).toNat = 1 := rfl; omega)
    rw [hU.memAbove (b + off) (by omega), hU.memAbove (b + off + 1) (by omega)]
  refine ⟨fun a ha _ _ _ => hU.memAbove a ha,
    ⟨hRd32 d DexOff.magic DexOff.size hL.dLo hL.dHi (by decide),
     hRdPk d DexOff.quoteMint DexOff.size hL.dLo hL.dHi (by decide),
     hRdPk d DexOff.vaultPda DexOff.size hL.dLo hL.dHi (by decide),
     hRdPk d DexOff.feeVault DexOff.size hL.dLo hL.dHi (by decide),
     hRd64 d DexOff.vaultBalance DexOff.size hL.dLo hL.dHi (by decide)⟩,
    ⟨hRd32 m MktOff.magic MktOff.size hL.mLo hL.mHi (by decide),
     hRd8  m MktOff.status MktOff.size hL.mLo hL.mHi (by decide),
     hRdPk m MktOff.dex MktOff.size hL.mLo hL.mHi (by decide),
     hRd64 m MktOff.rewardBps MktOff.size hL.mLo hL.mHi (by decide)⟩,
    ⟨hRd32 p PflOff.magic PflOff.size hL.pLo hL.pHi (by decide),
     hRdPk p PflOff.dex PflOff.size hL.pLo hL.pHi (by decide),
     hRdPk p PflOff.owner PflOff.size hL.pLo hL.pHi (by decide)⟩,
    by rw [hRd64 d DexOff.totalCapital DexOff.size hL.dLo hL.dHi (by decide)]; omega,
    by rw [hRd64 d DexOff.totalInsurance DexOff.size hL.dLo hL.dHi (by decide)]; omega,
    by rw [hRd64 d DexOff.totalResidual DexOff.size hL.dLo hL.dHi (by decide)]; omega,
    by rw [hRd64 d DexOff.totalSurplus DexOff.size hL.dLo hL.dHi (by decide)]; omega,
    by rw [hRd64 d DexOff.totalRewards DexOff.size hL.dLo hL.dHi (by decide)]; omega,
    by unfold pflCap; rw [hRd64 p PflOff.capital PflOff.size hL.pLo hL.pHi (by decide),
         hRd64 p PflOff.totalLockedMm PflOff.size hL.pLo hL.pHi (by decide)]; omega,
    by unfold mktIns; rw [hRd64 m MktOff.insurance MktOff.size hL.mLo hL.mHi (by decide)]; omega,
    by unfold mktRes; rw [hRd64 m MktOff.realizedPool MktOff.size hL.mLo hL.mHi (by decide)]; omega,
    by unfold mktRew; rw [hRd64 m MktOff.rewardAccrued MktOff.size hL.mLo hL.mHi (by decide)]; omega,
    hU.stackLe, hU.cpiEq,
    hRd16 m MktOff.maxFrontBps MktOff.size hL.mLo hL.mHi (by decide),
    hRd64 m MktOff.totalInsShares MktOff.size hL.mLo hL.mHi (by decide)⟩

theorem KernelRel1.of_accUnchanged {d m p : Ptr} {s s' : SvmState}
    (hL : ValidLayout1 d m p) (hU : AccMemUnchanged s s') : KernelRel1 d m p s s' :=
  (AcctDelta1.of_accUnchanged hL hU).toRel1 (by omega) rfl rfl rfl rfl

theorem KernelRel1.liftLeft {d m p1 p2 : Ptr} {s s' : SvmState}
    (hL : ValidLayout2 d m p1 p2) (h : KernelRel1 d m p1 s s') : KernelRel2 d m p1 p2 s s' := by
  have hP2Eq : memEqRange s'.mem s.mem p2 PflOff.size := fun a ha =>
    h.memOutside a (Nat.le_trans hL.l2.pLo ha.1)
      (spansDisjoint_not_inSpan hL.l2.dp.symm ha)
      (spansDisjoint_not_inSpan hL.l2.mp.symm ha)
      (spansDisjoint_not_inSpan hL.p12.symm ha)
  have hp976 : PflOff.size.toNat = 976 := rfl
  have hp24v : PflOff.dex.toNat = 24 := rfl
  have hp56v : PflOff.owner.toNat = 56 := rfl
  have hp24 := u64_add_toNat_noWrap p2 PflOff.dex (by have := hL.l2.pHi; omega)
  have hp56 := u64_add_toNat_noWrap p2 PflOff.owner (by have := hL.l2.pHi; omega)
  have hP2M : PflMetaEq p2 s s' :=
    ⟨readU32_eq_of_memEqRange s' s rfl rfl hP2Eq hL.l2.pHi (by decide),
     readPubkey_eq_of_mem_span_pure s' s (p2 + PflOff.dex) (by have := hL.l2.pHi; omega)
       (fun a ha1 ha2 => hP2Eq a ⟨by omega, by omega⟩),
     readPubkey_eq_of_mem_span_pure s' s (p2 + PflOff.owner) (by have := hL.l2.pHi; omega)
       (fun a ha1 ha2 => hP2Eq a ⟨by omega, by omega⟩)⟩
  have hCap2 : pflCap s' p2 = pflCap s p2 := by
    unfold pflCap
    rw [readU64_eq_of_memEqRange s' s rfl rfl hP2Eq hL.l2.pHi (by decide),
        readU64_eq_of_memEqRange s' s rfl rfl hP2Eq hL.l2.pHi (by decide)]
  exact ⟨fun a ha hd hm hp1 _ => h.memOutside a ha hd hm hp1,
    h.dexMeta, h.mktMeta, h.pflMeta, hP2M,
    h.fiveEq, by have := h.capSync; omega, h.insSync, h.resSync, h.rewSync, h.stackLe, h.cpiEq,
    h.mktInsPres⟩

theorem KernelRel1.liftRight {d m p1 p2 : Ptr} {s s' : SvmState}
    (hL : ValidLayout2 d m p1 p2) (h : KernelRel1 d m p2 s s') : KernelRel2 d m p1 p2 s s' :=
  (h.liftLeft hL.swap).swap

theorem KernelRel2.of_accUnchanged {d m p1 p2 : Ptr} {s s' : SvmState}
    (hL : ValidLayout2 d m p1 p2) (hU : AccMemUnchanged s s') : KernelRel2 d m p1 p2 s s' :=
  (KernelRel1.of_accUnchanged hL.l1 hU).liftLeft hL

/-! ===========================================================================
    SECTION 2: UNIVERSAL ATOMIC WRITE LEMMAS (`AcctDelta1` FOR EVERY FIELD!)
    ===========================================================================
    Proved ONCE: every `writeU64` into DEX, Market, or Portfolio produces an
    exact `AcctDelta1` in 1 line, making ALL 16 kernel proofs short & effortless!
    =========================================================================== -/

private theorem dexMetaEq_of_mem {d : Ptr} (hdHi : d.toNat + DexOff.size.toNat < 2 ^ 64)
    {s s' : SvmState} (h : ∀ a : UInt64, inSpan d 168 a → s'.mem a = s.mem a) :
    DexMetaEq d s s' := by
  have h208 : DexOff.size.toNat = 208 := rfl
  have h168 : (168 : UInt64).toNat = 168 := rfl
  have h40 : DexOff.quoteMint.toNat = 40 := rfl
  have h72 : DexOff.vaultPda.toNat = 72 := rfl
  have h104 : DexOff.feeVault.toNat = 104 := rfl
  have hd40 := u64_add_toNat_noWrap d DexOff.quoteMint (by omega)
  have hd72 := u64_add_toNat_noWrap d DexOff.vaultPda (by omega)
  have hd104 := u64_add_toNat_noWrap d DexOff.feeVault (by omega)
  refine ⟨readU32_eq_of_memEqRange s' s rfl rfl h (by omega) (by decide),
    readPubkey_eq_of_mem_span_pure s' s (d + DexOff.quoteMint) (by omega)
      (fun a ha1 ha2 => h a ⟨by omega, by omega⟩),
    readPubkey_eq_of_mem_span_pure s' s (d + DexOff.vaultPda) (by omega)
      (fun a ha1 ha2 => h a ⟨by omega, by omega⟩),
    readPubkey_eq_of_mem_span_pure s' s (d + DexOff.feeVault) (by omega)
      (fun a ha1 ha2 => h a ⟨by omega, by omega⟩),
    readU64_eq_of_memEqRange s' s rfl rfl h (by omega) (by decide)⟩

private theorem readU16_eq_of_mem_span_pure {s' s : SvmState} {p : UInt64}
    (hp : p.toNat + 2 < 2 ^ 64) (h : ∀ a : UInt64, p.toNat ≤ a.toNat → a.toNat < p.toNat + 2 → s'.mem a = s.mem a) :
    s'.readU16 p = s.readU16 p := by
  unfold SvmState.readU16
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hp1 := u64_add_toNat_noWrap p 1 (by omega)
  rw [h p (Nat.le_refl _) (by omega), h (p + 1) (by omega) (by omega)]

private theorem mktMetaEq_of_mem {m : Ptr} (hmHi : m.toNat + MktOff.size.toNat < 2 ^ 64)
    {s s' : SvmState} (h : ∀ a : UInt64, (inSpan m 48 a ∨ inSpan (m + MktOff.rewardBps) 8 a) → s'.mem a = s.mem a) :
    MktMetaEq m s s' := by
  have h416 : MktOff.size.toNat = 416 := rfl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : MktOff.status.toNat = 4 := rfl
  have h16 : MktOff.dex.toNat = 16 := rfl
  have h352 : MktOff.rewardBps.toNat = 352 := rfl
  have hm4 := u64_add_toNat_noWrap m MktOff.status (by omega)
  have hm16 := u64_add_toNat_noWrap m MktOff.dex (by omega)
  have hm352 := u64_add_toNat_noWrap m MktOff.rewardBps (by omega)
  refine ⟨readU32_eq_of_memEqRange s' s rfl rfl (fun a ha => h a (Or.inl ha)) (by omega) (by decide),
    h (m + MktOff.status) (Or.inl ⟨by omega, by omega⟩),
    readPubkey_eq_of_mem_span_pure s' s (m + MktOff.dex) (by omega)
      (fun a ha1 ha2 => h a (Or.inl ⟨by omega, by omega⟩)),
    readU64_eq_of_mem_span_pure s' s (m + MktOff.rewardBps) (by omega)
      (fun a ha1 ha2 => h a (Or.inr ⟨by omega, by omega⟩))⟩

private theorem pflMetaEq_of_mem {p : Ptr} (hpHi : p.toNat + PflOff.size.toNat < 2 ^ 64)
    {s s' : SvmState} (h : ∀ a : UInt64, (inSpan p 4 a ∨ inSpan (p + PflOff.dex) 64 a) → s'.mem a = s.mem a) :
    PflMetaEq p s s' := by
  have h976 : PflOff.size.toNat = 976 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h24 : PflOff.dex.toNat = 24 := rfl
  have h56 : PflOff.owner.toNat = 56 := rfl
  have hp24 := u64_add_toNat_noWrap p PflOff.dex (by omega)
  have hp56 := u64_add_toNat_noWrap p PflOff.owner (by omega)
  refine ⟨readU32_eq_of_memEqRange s' s rfl rfl (fun a ha => h a (Or.inl ha)) (by omega) (by decide),
    readPubkey_eq_of_mem_span_pure s' s (p + PflOff.dex) (by omega)
      (fun a ha1 ha2 => h a (Or.inr ⟨by omega, by omega⟩)),
    readPubkey_eq_of_mem_span_pure s' s (p + PflOff.owner) (by omega)
      (fun a ha1 ha2 => h a (Or.inr ⟨by omega, by omega⟩))⟩

/-- Master DEX single-word write lemma: writing `v` at `d + off` (`off ≥ 168`) yields the exact `AcctDelta1`! -/
theorem delta1_write_dex {d m p : Ptr} (hL : ValidLayout1 d m p) (s : SvmState) (off v : UInt64)
    (hLo : 168 ≤ off.toNat) (hHi : off.toNat + 8 ≤ DexOff.size.toNat)
    (hAlign : off = DexOff.totalCapital ∨ off = DexOff.totalInsurance ∨
              off = DexOff.totalResidual ∨ off = DexOff.totalSurplus ∨ off = DexOff.totalRewards) :
    let dv : Int := (v.toNat : Int) - (s.readU64 (d + off)).toNat
    AcctDelta1 d m p
      (if off = DexOff.totalCapital   then dv else 0)
      (if off = DexOff.totalInsurance then dv else 0)
      (if off = DexOff.totalResidual  then dv else 0)
      (if off = DexOff.totalSurplus   then dv else 0)
      (if off = DexOff.totalRewards   then dv else 0)
      0 0 0 0 s (s.writeU64 (d + off) v) := by
  have hdo := u64_add_toNat_noWrap d off (by have := hL.dHi; omega)
  have hOut : ∀ a : UInt64, ¬ inSpan d DexOff.size a → (s.writeU64 (d + off) v).mem a = s.mem a :=
    fun a hd => mem_writeU64_outside_pure s (d + off) a v (by have := hL.dHi; omega)
      (fun ⟨a1, a2⟩ => hd ⟨by omega, by omega⟩)
  have hMEq : memEqRange (s.writeU64 (d + off) v).mem s.mem m MktOff.size :=
    fun a ha => hOut a (spansDisjoint_not_inSpan hL.dm.symm ha)
  have hPEq : memEqRange (s.writeU64 (d + off) v).mem s.mem p PflOff.size :=
    fun a ha => hOut a (spansDisjoint_not_inSpan hL.dp.symm ha)
  have hSlot : ∀ o2 : UInt64, o2.toNat + 8 ≤ DexOff.size.toNat →
      (o2 = DexOff.totalCapital ∨ o2 = DexOff.totalInsurance ∨ o2 = DexOff.totalResidual ∨
       o2 = DexOff.totalSurplus ∨ o2 = DexOff.totalRewards) →
      (((s.writeU64 (d + off) v).readU64 (d + o2)).toNat : Int) =
      (s.readU64 (d + o2)).toNat + (if off = o2 then (v.toNat : Int) - (s.readU64 (d + off)).toNat else 0) := by
    intro o2 ho2 ho2c
    by_cases heq : off = o2
    · subst heq; simp only [↓reduceIte, readU64_writeU64_same_pure]; omega
    · simp only [heq, ↓reduceIte, Int.add_zero]
      have hDisj : off.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ off.toNat := by
        rcases hAlign with rfl | rfl | rfl | rfl | rfl <;>
        rcases ho2c with rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl heq | (left; decide) | (right; decide)
      rw [readU64_writeU64_sameAcc_disj s d off o2 v DexOff.size hL.dHi hHi ho2 hDisj]
  have hm416 : MktOff.size.toNat = 416 := rfl; have hm48 : (48 : UInt64).toNat = 48 := rfl
  have hm8 : (8 : UInt64).toNat = 8 := rfl; have hm352v : MktOff.rewardBps.toNat = 352 := rfl
  have hm352 := u64_add_toNat_noWrap m MktOff.rewardBps (by have := hL.mHi; omega)
  have hp976 : PflOff.size.toNat = 976 := rfl; have hp4 : (4 : UInt64).toNat = 4 := rfl
  have hp64 : (64 : UInt64).toNat = 64 := rfl; have hp24v : PflOff.dex.toNat = 24 := rfl
  have hp24 := u64_add_toNat_noWrap p PflOff.dex (by have := hL.pHi; omega)
  have hd168 : (168 : UInt64).toNat = 168 := rfl
  refine ⟨fun a _ hd _ _ => hOut a hd,
    dexMetaEq_of_mem hL.dHi (fun a ha => mem_writeU64_outside_pure s (d + off) a v (by have := hL.dHi; omega)
      (fun ⟨a1, _⟩ => by unfold inSpan at ha; omega)),
    mktMetaEq_of_mem hL.mHi (fun a ha => hMEq a (by rcases ha with h1 | h2 <;> (unfold inSpan at *; exact ⟨by omega, by omega⟩))),
    pflMetaEq_of_mem hL.pHi (fun a ha => hPEq a (by rcases ha with h1 | h2 <;> (unfold inSpan at *; exact ⟨by omega, by omega⟩))),
    hSlot DexOff.totalCapital (by decide) (Or.inl rfl),
    hSlot DexOff.totalInsurance (by decide) (Or.inr (Or.inl rfl)),
    hSlot DexOff.totalResidual (by decide) (Or.inr (Or.inr (Or.inl rfl))),
    hSlot DexOff.totalSurplus (by decide) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    hSlot DexOff.totalRewards (by decide) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
    by unfold pflCap; rw [readU64_eq_of_memEqRange _ _ rfl rfl hPEq hL.pHi (by decide),
         readU64_eq_of_memEqRange _ _ rfl rfl hPEq hL.pHi (by decide)]; omega,
    by unfold mktIns; rw [readU64_eq_of_memEqRange _ _ rfl rfl hMEq hL.mHi (by decide)]; omega,
    by unfold mktRes; rw [readU64_eq_of_memEqRange _ _ rfl rfl hMEq hL.mHi (by decide)]; omega,
    by unfold mktRew; rw [readU64_eq_of_memEqRange _ _ rfl rfl hMEq hL.mHi (by decide)]; omega,
    Nat.le_refl _, rfl,
    readU16_eq_of_mem_span_pure (by have := hL.mHi; have : MktOff.maxFrontBps.toNat = 6 := rfl; have := u64_add_toNat_noWrap m MktOff.maxFrontBps (by omega); omega)
      (fun a ha1 ha2 => hMEq a (by have := hL.mHi; have : MktOff.maxFrontBps.toNat = 6 := rfl; have := u64_add_toNat_noWrap m MktOff.maxFrontBps (by omega); exact ⟨by omega, by omega⟩)),
    readU64_eq_of_memEqRange _ _ rfl rfl hMEq hL.mHi (by decide)⟩

/-- Master Market single-word write lemma for `insurance`, `realizedPool`, `rewardAccrued`! -/
theorem delta1_write_mkt_acct {d m p : Ptr} (hL : ValidLayout1 d m p) (s : SvmState) (off v : UInt64)
    (hAcct : off = MktOff.insurance ∨ off = MktOff.realizedPool ∨ off = MktOff.rewardAccrued) :
    let dv : Int := (v.toNat : Int) - (s.readU64 (m + off)).toNat
    AcctDelta1 d m p 0 0 0 0 0 0
      (if off = MktOff.insurance     then dv else 0)
      (if off = MktOff.realizedPool  then dv else 0)
      (if off = MktOff.rewardAccrued then dv else 0)
      s (s.writeU64 (m + off) v) := by
  have hB : 216 ≤ off.toNat ∧ off.toNat + 8 ≤ MktOff.size.toNat ∧ (off.toNat + 8 ≤ 352 ∨ 360 ≤ off.toNat) := by
    rcases hAcct with rfl | rfl | rfl
    · exact ⟨by decide, by decide, Or.inl (by decide)⟩
    · exact ⟨by decide, by decide, Or.inl (by decide)⟩
    · exact ⟨by decide, by decide, Or.inr (by decide)⟩
  have hmo := u64_add_toNat_noWrap m off (by have := hL.mHi; omega)
  have hOut : ∀ a : UInt64, ¬ inSpan m MktOff.size a → (s.writeU64 (m + off) v).mem a = s.mem a :=
    fun a hm => mem_writeU64_outside_pure s (m + off) a v (by have := hL.mHi; omega)
      (fun ⟨a1, a2⟩ => hm ⟨by omega, by omega⟩)
  have hDEq : memEqRange (s.writeU64 (m + off) v).mem s.mem d DexOff.size :=
    fun a ha => hOut a (spansDisjoint_not_inSpan hL.dm ha)
  have hPEq : memEqRange (s.writeU64 (m + off) v).mem s.mem p PflOff.size :=
    fun a ha => hOut a (spansDisjoint_not_inSpan hL.mp.symm ha)
  have hSlot : ∀ o2 : UInt64, o2.toNat + 8 ≤ MktOff.size.toNat →
      (o2 = MktOff.insurance ∨ o2 = MktOff.realizedPool ∨ o2 = MktOff.rewardAccrued) →
      (((s.writeU64 (m + off) v).readU64 (m + o2)).toNat : Int) =
      (s.readU64 (m + o2)).toNat + (if off = o2 then (v.toNat : Int) - (s.readU64 (m + off)).toNat else 0) := by
    intro o2 ho2 ho2c
    by_cases heq : off = o2
    · subst heq; simp only [↓reduceIte, readU64_writeU64_same_pure]; omega
    · simp only [heq, ↓reduceIte, Int.add_zero]
      have hDisj : off.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ off.toNat := by
        rcases hAcct with rfl | rfl | rfl <;> rcases ho2c with rfl | rfl | rfl <;>
        first | exact absurd rfl heq | (left; decide) | (right; decide)
      rw [readU64_writeU64_sameAcc_disj s m off o2 v MktOff.size hL.mHi hB.2.1 ho2 hDisj]
  have hd208 : DexOff.size.toNat = 208 := rfl; have hd168 : (168 : UInt64).toNat = 168 := rfl
  have hm416 : MktOff.size.toNat = 416 := rfl; have hm48 : (48 : UInt64).toNat = 48 := rfl
  have hm8 : (8 : UInt64).toNat = 8 := rfl; have hm352v : MktOff.rewardBps.toNat = 352 := rfl
  have hm352 := u64_add_toNat_noWrap m MktOff.rewardBps (by have := hL.mHi; omega)
  have hp976 : PflOff.size.toNat = 976 := rfl; have hp4 : (4 : UInt64).toNat = 4 := rfl
  have hp64 : (64 : UInt64).toNat = 64 := rfl; have hp24v : PflOff.dex.toNat = 24 := rfl
  have hp24 := u64_add_toNat_noWrap p PflOff.dex (by have := hL.pHi; omega)
  refine ⟨fun a _ _ hm _ => hOut a hm,
    dexMetaEq_of_mem hL.dHi (fun a ha => hDEq a (by unfold inSpan at *; exact ⟨ha.1, by omega⟩)),
    mktMetaEq_of_mem hL.mHi (fun a ha => mem_writeU64_outside_pure s (m + off) a v (by have := hL.mHi; omega) (by
      intro ⟨a1, a2⟩; rcases ha with h1 | h2 <;> (unfold inSpan at *; omega))),
    pflMetaEq_of_mem hL.pHi (fun a ha => hPEq a (by rcases ha with h1 | h2 <;> (unfold inSpan at *; exact ⟨by omega, by omega⟩))),
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by unfold pflCap; rw [readU64_eq_of_memEqRange _ _ rfl rfl hPEq hL.pHi (by decide),
         readU64_eq_of_memEqRange _ _ rfl rfl hPEq hL.pHi (by decide)]; omega,
    hSlot MktOff.insurance (by decide) (Or.inl rfl),
    hSlot MktOff.realizedPool (by decide) (Or.inr (Or.inl rfl)),
    hSlot MktOff.rewardAccrued (by decide) (Or.inr (Or.inr rfl)),
    Nat.le_refl _, rfl,
    readU16_eq_of_mem_span_pure (by have := hL.mHi; have : MktOff.maxFrontBps.toNat = 6 := rfl; have := u64_add_toNat_noWrap m MktOff.maxFrontBps (by omega); omega)
      (fun a ha1 ha2 => mem_writeU64_outside_pure s (m + off) a v (by have := hL.mHi; omega)
        (by intro ⟨a1, a2⟩; have : MktOff.maxFrontBps.toNat = 6 := rfl; have := u64_add_toNat_noWrap m MktOff.maxFrontBps (by have := hL.mHi; omega); omega)),
    readU64_writeU64_sameAcc_disj s m off MktOff.totalInsShares v MktOff.size hL.mHi hB.2.1 (by decide)
      (by rcases hAcct with rfl | rfl | rfl; exact Or.inl (by decide); exact Or.inl (by decide); exact Or.inr (by decide))⟩

/-- Master Portfolio capital / totalLockedMm write lemma! -/
theorem delta1_write_pfl_cap {d m p : Ptr} (hL : ValidLayout1 d m p) (s : SvmState) (off v : UInt64)
    (hAcct : off = PflOff.capital ∨ off = PflOff.totalLockedMm) :
    let dv : Int := (v.toNat : Int) - (s.readU64 (p + off)).toNat
    AcctDelta1 d m p 0 0 0 0 0 dv 0 0 0 s (s.writeU64 (p + off) v) := by
  have hB : off.toNat + 8 ≤ PflOff.size.toNat := by rcases hAcct with rfl | rfl <;> decide
  have hpo := u64_add_toNat_noWrap p off (by have := hL.pHi; omega)
  have hOut : ∀ a : UInt64, ¬ inSpan p PflOff.size a → (s.writeU64 (p + off) v).mem a = s.mem a :=
    fun a hp => mem_writeU64_outside_pure s (p + off) a v (by have := hL.pHi; omega)
      (fun ⟨a1, a2⟩ => hp ⟨by omega, by omega⟩)
  have hDEq : memEqRange (s.writeU64 (p + off) v).mem s.mem d DexOff.size :=
    fun a ha => hOut a (spansDisjoint_not_inSpan hL.dp ha)
  have hMEq : memEqRange (s.writeU64 (p + off) v).mem s.mem m MktOff.size :=
    fun a ha => hOut a (spansDisjoint_not_inSpan hL.mp ha)
  have hPC : (pflCap (s.writeU64 (p + off) v) p : Int) =
      (pflCap s p : Int) + ((v.toNat : Int) - (s.readU64 (p + off)).toNat) := by
    unfold pflCap
    rcases hAcct with rfl | rfl
    · rw [readU64_writeU64_same_pure,
          readU64_writeU64_sameAcc_disj s p PflOff.capital PflOff.totalLockedMm v PflOff.size hL.pHi (by decide) (by decide) (Or.inr (by decide))]
      omega
    · rw [readU64_writeU64_same_pure,
          readU64_writeU64_sameAcc_disj s p PflOff.totalLockedMm PflOff.capital v PflOff.size hL.pHi (by decide) (by decide) (Or.inl (by decide))]
      omega
  have hd208 : DexOff.size.toNat = 208 := rfl; have hd168 : (168 : UInt64).toNat = 168 := rfl
  have hm416 : MktOff.size.toNat = 416 := rfl; have hm48 : (48 : UInt64).toNat = 48 := rfl
  have hm8 : (8 : UInt64).toNat = 8 := rfl; have hm352v : MktOff.rewardBps.toNat = 352 := rfl
  have hm352 := u64_add_toNat_noWrap m MktOff.rewardBps (by have := hL.mHi; omega)
  have hp976 : PflOff.size.toNat = 976 := rfl; have hp4 : (4 : UInt64).toNat = 4 := rfl
  have hp64 : (64 : UInt64).toNat = 64 := rfl; have hp24v : PflOff.dex.toNat = 24 := rfl
  have hp24 := u64_add_toNat_noWrap p PflOff.dex (by have := hL.pHi; omega)
  refine ⟨fun a _ _ _ hp => hOut a hp,
    dexMetaEq_of_mem hL.dHi (fun a ha => hDEq a (by unfold inSpan at *; exact ⟨ha.1, by omega⟩)),
    mktMetaEq_of_mem hL.mHi (fun a ha => hMEq a (by rcases ha with h1 | h2 <;> (unfold inSpan at *; exact ⟨by omega, by omega⟩))),
    pflMetaEq_of_mem hL.pHi (fun a ha => mem_writeU64_outside_pure s (p + off) a v (by have := hL.pHi; omega) (by
      intro ⟨a1, a2⟩; rcases hAcct with rfl | rfl <;> rcases ha with h1 | h2 <;>
        (unfold inSpan at *; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega))),
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    hPC,
    by unfold mktIns; rw [readU64_eq_of_memEqRange _ _ rfl rfl hMEq hL.mHi (by decide)]; omega,
    by unfold mktRes; rw [readU64_eq_of_memEqRange _ _ rfl rfl hMEq hL.mHi (by decide)]; omega,
    by unfold mktRew; rw [readU64_eq_of_memEqRange _ _ rfl rfl hMEq hL.mHi (by decide)]; omega,
    Nat.le_refl _, rfl,
    readU16_eq_of_mem_span_pure (by have := hL.mHi; have : MktOff.maxFrontBps.toNat = 6 := rfl; have := u64_add_toNat_noWrap m MktOff.maxFrontBps (by omega); omega)
      (fun a ha1 ha2 => hMEq a (by have := hL.mHi; have : MktOff.maxFrontBps.toNat = 6 := rfl; have := u64_add_toNat_noWrap m MktOff.maxFrontBps (by omega); exact ⟨by omega, by omega⟩)),
    readU64_eq_of_memEqRange _ _ rfl rfl hMEq hL.mHi (by decide)⟩

/-- Neutral market write (`UInt64` outside meta/I/R/F/totalInsShares) → `AcctDelta1 ... 0 0 0 0 0 0 0 0 0`! -/
theorem delta1_write_mkt_neutral {d m p : Ptr} (hL : ValidLayout1 d m p) (s : SvmState) (off v : UInt64)
    (hBound : off.toNat + 8 ≤ MktOff.size.toNat) (hNotMeta : 48 ≤ off.toNat)
    (hNotRes  : off.toNat + 8 ≤ 216 ∨ 224 ≤ off.toNat)
    (hNotIns  : off.toNat + 8 ≤ 224 ∨ 232 ≤ off.toNat)
    (hNotRewB : off.toNat + 8 ≤ 352 ∨ 360 ≤ off.toNat)
    (hNotRew  : off.toNat + 8 ≤ 360 ∨ 368 ≤ off.toNat)
    (hNotSh   : off.toNat + 8 ≤ 248 ∨ 256 ≤ off.toNat := by decide) :
    AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s (s.writeU64 (m + off) v) := by
  have hmo := u64_add_toNat_noWrap m off (by have := hL.mHi; omega)
  have hOut : ∀ a : UInt64, ¬ inSpan m MktOff.size a → (s.writeU64 (m + off) v).mem a = s.mem a :=
    fun a hm => mem_writeU64_outside_pure s (m + off) a v (by have := hL.mHi; omega) (fun ⟨a1, a2⟩ => hm ⟨by omega, by omega⟩)
  have hDEq : memEqRange (s.writeU64 (m + off) v).mem s.mem d DexOff.size :=
    fun a ha => hOut a (spansDisjoint_not_inSpan hL.dm ha)
  have hPEq : memEqRange (s.writeU64 (m + off) v).mem s.mem p PflOff.size :=
    fun a ha => hOut a (spansDisjoint_not_inSpan hL.mp.symm ha)
  have hDisj : ∀ o2 : UInt64, o2.toNat + 8 ≤ MktOff.size.toNat →
      (off.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ off.toNat) →
      (s.writeU64 (m + off) v).readU64 (m + o2) = s.readU64 (m + o2) :=
    fun o2 ho2 hd => readU64_writeU64_sameAcc_disj s m off o2 v MktOff.size hL.mHi hBound ho2 hd
  have hd208 : DexOff.size.toNat = 208 := rfl; have hd168 : (168 : UInt64).toNat = 168 := rfl
  have hm416 : MktOff.size.toNat = 416 := rfl; have hm48 : (48 : UInt64).toNat = 48 := rfl
  have hm8 : (8 : UInt64).toNat = 8 := rfl; have hm352v : MktOff.rewardBps.toNat = 352 := rfl
  have hm352 := u64_add_toNat_noWrap m MktOff.rewardBps (by have := hL.mHi; omega)
  have hp976 : PflOff.size.toNat = 976 := rfl; have hp4 : (4 : UInt64).toNat = 4 := rfl
  have hp64 : (64 : UInt64).toNat = 64 := rfl; have hp24v : PflOff.dex.toNat = 24 := rfl
  have hp24 := u64_add_toNat_noWrap p PflOff.dex (by have := hL.pHi; omega)
  refine ⟨fun a _ _ hm _ => hOut a hm,
    dexMetaEq_of_mem hL.dHi (fun a ha => hDEq a (by unfold inSpan at *; exact ⟨ha.1, by omega⟩)),
    mktMetaEq_of_mem hL.mHi (fun a ha => mem_writeU64_outside_pure s (m + off) a v (by have := hL.mHi; omega) (by
      intro ⟨a1, a2⟩; rcases ha with h1 | h2 <;> (unfold inSpan at *; omega))),
    pflMetaEq_of_mem hL.pHi (fun a ha => hPEq a (by rcases ha with h1 | h2 <;> (unfold inSpan at *; exact ⟨by omega, by omega⟩))),
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by unfold pflCap; rw [readU64_eq_of_memEqRange _ _ rfl rfl hPEq hL.pHi (by decide),
         readU64_eq_of_memEqRange _ _ rfl rfl hPEq hL.pHi (by decide)]; omega,
    by unfold mktIns; rw [hDisj MktOff.insurance (by decide) hNotIns]; omega,
    by unfold mktRes; rw [hDisj MktOff.realizedPool (by decide) hNotRes]; omega,
    by unfold mktRew; rw [hDisj MktOff.rewardAccrued (by decide) hNotRew]; omega,
    Nat.le_refl _, rfl,
    readU16_eq_of_mem_span_pure (by have := hL.mHi; have : MktOff.maxFrontBps.toNat = 6 := rfl; have := u64_add_toNat_noWrap m MktOff.maxFrontBps (by omega); omega)
      (fun a ha1 ha2 => mem_writeU64_outside_pure s (m + off) a v (by have := hL.mHi; omega)
        (by intro ⟨a1, a2⟩; have : MktOff.maxFrontBps.toNat = 6 := rfl; have := u64_add_toNat_noWrap m MktOff.maxFrontBps (by have := hL.mHi; omega); omega)),
    hDisj MktOff.totalInsShares (by decide) hNotSh⟩

theorem delta1_write_mkt_deficit {d m p : Ptr} (hL : ValidLayout1 d m p) (s : SvmState) (v : UInt8) :
    AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s (s.writeU8 (m + MktOff.deficitMode) v) := by
  have h5 : MktOff.deficitMode.toNat = 5 := rfl; have h416 : MktOff.size.toNat = 416 := rfl
  have hm5 := u64_add_toNat_noWrap m MktOff.deficitMode (by have := hL.mHi; omega)
  have hOut : ∀ a : UInt64, a.toNat ≠ m.toNat + 5 → (s.writeU8 (m + MktOff.deficitMode) v).mem a = s.mem a :=
    fun a hne => mem_writeU8_other s (m + MktOff.deficitMode) a v (fun heq => hne (by rw [heq]; omega))
  have hDEq : memEqRange (s.writeU8 (m + MktOff.deficitMode) v).mem s.mem d DexOff.size :=
    fun a ha => hOut a (fun heq => spansDisjoint_not_inSpan hL.dm ha ⟨by omega, by omega⟩)
  have hPEq : memEqRange (s.writeU8 (m + MktOff.deficitMode) v).mem s.mem p PflOff.size :=
    fun a ha => hOut a (fun heq => spansDisjoint_not_inSpan hL.mp.symm ha ⟨by omega, by omega⟩)
  have hMOff : ∀ o : UInt64, 8 ≤ o.toNat → o.toNat + 8 ≤ MktOff.size.toNat →
      (s.writeU8 (m + MktOff.deficitMode) v).readU64 (m + o) = s.readU64 (m + o) := fun o ho1 ho2 => by
    have hmo := u64_add_toNat_noWrap m o (by have := hL.mHi; omega)
    exact readU64_eq_of_mem_span_pure _ s (m + o) (by have := hL.mHi; omega) (fun a ha1 _ => hOut a (by omega))
  have hd208 : DexOff.size.toNat = 208 := rfl; have hd168 : (168 : UInt64).toNat = 168 := rfl
  have hp976 : PflOff.size.toNat = 976 := rfl; have hp4 : (4 : UInt64).toNat = 4 := rfl
  have hp64 : (64 : UInt64).toNat = 64 := rfl; have hp24v : PflOff.dex.toNat = 24 := rfl
  have hp24 := u64_add_toNat_noWrap p PflOff.dex (by have := hL.pHi; omega)
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hm16v : MktOff.dex.toNat = 16 := rfl
  have hm16 := u64_add_toNat_noWrap m MktOff.dex (by have := hL.mHi; omega)
  refine ⟨fun a _ _ hm _ => hOut a (fun heq => hm ⟨by omega, by omega⟩),
    dexMetaEq_of_mem hL.dHi (fun a ha => hDEq a (by unfold inSpan at *; exact ⟨ha.1, by omega⟩)),
    ⟨readU32_eq_of_memEqRange _ s rfl rfl (base := m) (sz := 4)
       (fun a ha => hOut a (by unfold inSpan at ha; omega)) (by have := hL.mHi; omega) (by decide),
     hOut (m + MktOff.status) (by have := u64_add_toNat_noWrap m MktOff.status (by have := hL.mHi; have : MktOff.status.toNat = 4 := rfl; omega); have : MktOff.status.toNat = 4 := rfl; omega),
     readPubkey_eq_of_mem_span_pure _ s (m + MktOff.dex)
       (by have := hL.mHi; omega)
       (fun a ha1 _ => hOut a (by omega)),
     hMOff MktOff.rewardBps (by decide) (by decide)⟩,
    pflMetaEq_of_mem hL.pHi (fun a ha => hPEq a (by rcases ha with h1 | h2 <;> (unfold inSpan at *; exact ⟨by omega, by omega⟩))),
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by unfold pflCap; rw [readU64_eq_of_memEqRange _ _ rfl rfl hPEq hL.pHi (by decide),
         readU64_eq_of_memEqRange _ _ rfl rfl hPEq hL.pHi (by decide)]; omega,
    by unfold mktIns; rw [hMOff MktOff.insurance (by decide) (by decide)]; omega,
    by unfold mktRes; rw [hMOff MktOff.realizedPool (by decide) (by decide)]; omega,
    by unfold mktRew; rw [hMOff MktOff.rewardAccrued (by decide) (by decide)]; omega,
    Nat.le_refl _, rfl,
    readU16_eq_of_mem_span_pure (by have := hL.mHi; have : MktOff.maxFrontBps.toNat = 6 := rfl; have := u64_add_toNat_noWrap m MktOff.maxFrontBps (by omega); omega)
      (fun a ha1 ha2 => hOut a (by have := hL.mHi; have : MktOff.maxFrontBps.toNat = 6 := rfl; have := u64_add_toNat_noWrap m MktOff.maxFrontBps (by omega); omega)),
    hMOff MktOff.totalInsShares (by decide) (by decide)⟩

/-- Neutral portfolio mutation (outside `magic, totalLockedMm, dex, owner, capital`) → `AcctDelta1 ... 0..0`! -/
theorem delta1_of_pfl_nonCapMeta {d m p : Ptr} (hL : ValidLayout1 d m p)
    {s s' : SvmState} (hSp : s'.stackSp.toNat ≤ s.stackSp.toNat)
    (hCpi : s'.cpiHandler = s.cpiHandler)
    (hOut : ∀ a : UInt64,
      (¬ inSpan p PflOff.size a ∨ inSpan p 4 a ∨ inSpan (p + PflOff.totalLockedMm) 8 a ∨
        inSpan (p + PflOff.dex) 64 a ∨ inSpan (p + PflOff.capital) 8 a) →
      s'.mem a = s.mem a) :
    AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s s' := by
  have hDEq : memEqRange s'.mem s.mem d DexOff.size :=
    fun a ha => hOut a (Or.inl (spansDisjoint_not_inSpan hL.dp ha))
  have hMEq : memEqRange s'.mem s.mem m MktOff.size :=
    fun a ha => hOut a (Or.inl (spansDisjoint_not_inSpan hL.mp ha))
  have hd208 : DexOff.size.toNat = 208 := rfl; have hd168 : (168 : UInt64).toNat = 168 := rfl
  have hm416 : MktOff.size.toNat = 416 := rfl; have hm48 : (48 : UInt64).toNat = 48 := rfl
  have hm8 : (8 : UInt64).toNat = 8 := rfl; have hm352v : MktOff.rewardBps.toNat = 352 := rfl
  have hm352 := u64_add_toNat_noWrap m MktOff.rewardBps (by have := hL.mHi; omega)
  have hp976 : PflOff.size.toNat = 976 := rfl
  have hp16v : PflOff.totalLockedMm.toNat = 16 := rfl; have hp88v : PflOff.capital.toNat = 88 := rfl
  have hp16 := u64_add_toNat_noWrap p PflOff.totalLockedMm (by have := hL.pHi; omega)
  have hp88 := u64_add_toNat_noWrap p PflOff.capital (by have := hL.pHi; omega)
  refine ⟨fun a _ _ _ hp => hOut a (Or.inl hp),
    dexMetaEq_of_mem hL.dHi (fun a ha => hDEq a (by unfold inSpan at *; exact ⟨ha.1, by omega⟩)),
    mktMetaEq_of_mem hL.mHi (fun a ha => hMEq a (by rcases ha with h1 | h2 <;> (unfold inSpan at *; exact ⟨by omega, by omega⟩))),
    pflMetaEq_of_mem hL.pHi (fun a ha => by rcases ha with h1 | h2; exact hOut a (Or.inr (Or.inl h1)); exact hOut a (Or.inr (Or.inr (Or.inr (Or.inl h2))))),
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by rw [readU64_eq_of_memEqRange _ _ rfl rfl hDEq hL.dHi (by decide)]; omega,
    by unfold pflCap
       rw [readU64_eq_of_mem_span_pure s' s (p + PflOff.capital) (by have := hL.pHi; omega)
             (fun a ha1 ha2 => hOut a (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))),
           readU64_eq_of_mem_span_pure s' s (p + PflOff.totalLockedMm) (by have := hL.pHi; omega)
             (fun a ha1 ha2 => hOut a (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]; omega,
    by unfold mktIns; rw [readU64_eq_of_memEqRange _ _ rfl rfl hMEq hL.mHi (by decide)]; omega,
    by unfold mktRes; rw [readU64_eq_of_memEqRange _ _ rfl rfl hMEq hL.mHi (by decide)]; omega,
    by unfold mktRew; rw [readU64_eq_of_memEqRange _ _ rfl rfl hMEq hL.mHi (by decide)]; omega,
    hSp, hCpi,
    readU16_eq_of_mem_span_pure (by have := hL.mHi; have : MktOff.maxFrontBps.toNat = 6 := rfl; have := u64_add_toNat_noWrap m MktOff.maxFrontBps (by omega); omega)
      (fun a ha1 ha2 => hMEq a (by have := hL.mHi; have : MktOff.maxFrontBps.toNat = 6 := rfl; have := u64_add_toNat_noWrap m MktOff.maxFrontBps (by omega); exact ⟨by omega, by omega⟩)),
    readU64_eq_of_memEqRange _ _ rfl rfl hMEq hL.mHi (by decide)⟩

theorem legPtrAt_bounds (p slotIdx : UInt64) (hp : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat) :
    (Program.legPtrAt p slotIdx).toNat = p.toNat + 144 + slotIdx.toNat * 104 ∧
    (Program.legPtrAt p slotIdx).toNat + PflOff.legStride.toNat ≤ p.toNat + PflOff.size.toNat := by
  unfold Program.legPtrAt
  have h144 : PflOff.headerSize.toNat = 144 := rfl
  have h104 : PflOff.legStride.toNat = 104 := rfl
  have h976 : PflOff.size.toNat = 976 := rfl
  have hMax : MAX_LEGS.toNat = 8 := rfl
  have hMul : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by
    rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
  have hAdd1 : (p + PflOff.headerSize).toNat = p.toNat + 144 := by
    rw [u64_add_toNat_noWrap p PflOff.headerSize (by omega), h144]
  have hAdd2 : (p + PflOff.headerSize + slotIdx * PflOff.legStride).toNat =
      p.toNat + 144 + slotIdx.toNat * 104 := by
    rw [u64_add_toNat_noWrap _ _ (by rw [hAdd1, hMul]; omega), hAdd1, hMul]
  exact ⟨hAdd2, by omega⟩

theorem delta1_write_leg_u64 {d m p : Ptr} (hL : ValidLayout1 d m p) (s : SvmState)
    (slotIdx off v : UInt64) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hOff : off.toNat + 8 ≤ PflOff.legStride.toNat) :
    AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s (s.writeU64 (Program.legPtrAt p slotIdx + off) v) := by
  have ⟨hLp, hLpHi⟩ := legPtrAt_bounds p slotIdx hL.pHi hIdx
  have h104 : PflOff.legStride.toNat = 104 := rfl
  have h976 : PflOff.size.toNat = 976 := rfl
  have hAdd := u64_add_toNat_noWrap (Program.legPtrAt p slotIdx) off (by have := hL.pHi; omega)
  have hp16 := u64_add_toNat_noWrap p PflOff.totalLockedMm (by have := hL.pHi; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
  have hp24 := u64_add_toNat_noWrap p PflOff.dex (by have := hL.pHi; have : PflOff.dex.toNat = 24 := rfl; omega)
  have hp88 := u64_add_toNat_noWrap p PflOff.capital (by have := hL.pHi; have : PflOff.capital.toNat = 88 := rfl; omega)
  refine delta1_of_pfl_nonCapMeta hL (Nat.le_refl s.stackSp.toNat) rfl ?_
  intro a ha; apply mem_writeU64_outside_pure s _ a v (by have := hL.pHi; omega); intro ⟨h1, h2⟩
  rcases ha with hOut | hM | hLk | hDx | hCp
  · exact hOut ⟨by omega, by omega⟩
  · unfold inSpan at hM; have : (4 : UInt64).toNat = 4 := rfl; omega
  · unfold inSpan at hLk; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
  · unfold inSpan at hDx; have : PflOff.dex.toNat = 24 := rfl; have : (64 : UInt64).toNat = 64 := rfl; omega
  · unfold inSpan at hCp; have : PflOff.capital.toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega

theorem delta1_write_leg_u8 {d m p : Ptr} (hL : ValidLayout1 d m p) (s : SvmState)
    (slotIdx off : UInt64) (v : UInt8) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hOff : off.toNat < PflOff.legStride.toNat) :
    AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s (s.writeU8 (Program.legPtrAt p slotIdx + off) v) := by
  have ⟨hLp, hLpHi⟩ := legPtrAt_bounds p slotIdx hL.pHi hIdx
  have h104 : PflOff.legStride.toNat = 104 := rfl
  have h976 : PflOff.size.toNat = 976 := rfl
  have hAdd := u64_add_toNat_noWrap (Program.legPtrAt p slotIdx) off (by have := hL.pHi; omega)
  have hp16 := u64_add_toNat_noWrap p PflOff.totalLockedMm (by have := hL.pHi; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
  have hp24 := u64_add_toNat_noWrap p PflOff.dex (by have := hL.pHi; have : PflOff.dex.toNat = 24 := rfl; omega)
  have hp88 := u64_add_toNat_noWrap p PflOff.capital (by have := hL.pHi; have : PflOff.capital.toNat = 88 := rfl; omega)
  refine delta1_of_pfl_nonCapMeta hL (Nat.le_refl s.stackSp.toNat) rfl ?_
  intro a ha; apply mem_writeU8_other s _ a v; intro heq; rw [heq] at ha
  rcases ha with hOut | hM | hLk | hDx | hCp
  · exact hOut ⟨by omega, by omega⟩
  · unfold inSpan at hM; have : (4 : UInt64).toNat = 4 := rfl; omega
  · unfold inSpan at hLk; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
  · unfold inSpan at hDx; have : PflOff.dex.toNat = 24 := rfl; have : (64 : UInt64).toNat = 64 := rfl; omega
  · unfold inSpan at hCp; have : PflOff.capital.toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega

theorem delta1_write_pfl_legCount {d m p : Ptr} (hL : ValidLayout1 d m p) (s : SvmState) (v : UInt8) :
    AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s (s.writeU8 (p + PflOff.legCount) v) := by
  have h976 : PflOff.size.toNat = 976 := rfl
  have hp4 := u64_add_toNat_noWrap p PflOff.legCount (by have := hL.pHi; have : PflOff.legCount.toNat = 4 := rfl; omega)
  have hp16 := u64_add_toNat_noWrap p PflOff.totalLockedMm (by have := hL.pHi; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
  have hp24 := u64_add_toNat_noWrap p PflOff.dex (by have := hL.pHi; have : PflOff.dex.toNat = 24 := rfl; omega)
  have hp88 := u64_add_toNat_noWrap p PflOff.capital (by have := hL.pHi; have : PflOff.capital.toNat = 88 := rfl; omega)
  refine delta1_of_pfl_nonCapMeta hL (Nat.le_refl s.stackSp.toNat) rfl ?_
  intro a ha; apply mem_writeU8_other s _ a v; intro heq; rw [heq] at ha
  have : PflOff.legCount.toNat = 4 := rfl
  rcases ha with hOut | hM | hLk | hDx | hCp
  · exact hOut ⟨by omega, by omega⟩
  · unfold inSpan at hM; have : (4 : UInt64).toNat = 4 := rfl; omega
  · unfold inSpan at hLk; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
  · unfold inSpan at hDx; have : PflOff.dex.toNat = 24 := rfl; have : (64 : UInt64).toNat = 64 := rfl; omega
  · unfold inSpan at hCp; have : PflOff.capital.toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega

theorem delta1_write_pfl_totalMmIm {d m p : Ptr} (hL : ValidLayout1 d m p) (s : SvmState)
    (off v : UInt64) (hOff : off = PflOff.totalMm ∨ off = PflOff.totalIm) :
    AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s (s.writeU64 (p + off) v) := by
  have h976 : PflOff.size.toNat = 976 := rfl
  have hOffB : 96 ≤ off.toNat ∧ off.toNat + 8 ≤ 112 := by rcases hOff with rfl | rfl <;> decide
  have hpo := u64_add_toNat_noWrap p off (by have := hL.pHi; omega)
  have hp16 := u64_add_toNat_noWrap p PflOff.totalLockedMm (by have := hL.pHi; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
  have hp24 := u64_add_toNat_noWrap p PflOff.dex (by have := hL.pHi; have : PflOff.dex.toNat = 24 := rfl; omega)
  have hp88 := u64_add_toNat_noWrap p PflOff.capital (by have := hL.pHi; have : PflOff.capital.toNat = 88 := rfl; omega)
  refine delta1_of_pfl_nonCapMeta hL (Nat.le_refl s.stackSp.toNat) rfl ?_
  intro a ha; apply mem_writeU64_outside_pure s _ a v (by have := hL.pHi; omega); intro ⟨h1, h2⟩
  rcases ha with hOut | hM | hLk | hDx | hCp
  · exact hOut ⟨by omega, by omega⟩
  · unfold inSpan at hM; have : (4 : UInt64).toNat = 4 := rfl; omega
  · unfold inSpan at hLk; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
  · unfold inSpan at hDx; have : PflOff.dex.toNat = 24 := rfl; have : (64 : UInt64).toNat = 64 := rfl; omega
  · unfold inSpan at hCp; have : PflOff.capital.toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega

/-- Shorthand atomic `addU64At` / `subU64At` helpers directly returning clean `AcctDelta1`! -/
theorem delta1_addU64_dex {d m p off delta : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (hAlign : off = DexOff.totalCapital ∨ off = DexOff.totalInsurance ∨
              off = DexOff.totalResidual ∨ off = DexOff.totalSurplus ∨ off = DexOff.totalRewards)
    (h : addU64At d off delta s = .ok () s') :
    let x : Int := delta.toNat
    AcctDelta1 d m p
      (if off = DexOff.totalCapital   then x else 0)
      (if off = DexOff.totalInsurance then x else 0)
      (if off = DexOff.totalResidual  then x else 0)
      (if off = DexOff.totalSurplus   then x else 0)
      (if off = DexOff.totalRewards   then x else 0)
      0 0 0 0 s s' ∧ s'.stackSp = s.stackSp := by
  have ⟨hNw, hs'⟩ := addU64At_ok_pure h; subst s'
  have hB : 168 ≤ off.toNat ∧ off.toNat + 8 ≤ DexOff.size.toNat := by
    rcases hAlign with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hAdd := u64_add_toNat_noWrap (s.readU64 (d + off)) delta hNw
  have hD := delta1_write_dex hL s off (s.readU64 (d + off) + delta) hB.1 hB.2 hAlign
  refine ⟨hD.congr ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl, rfl⟩ <;> (split <;> omega)

theorem delta1_subU64_dex {d m p off delta : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (hAlign : off = DexOff.totalCapital ∨ off = DexOff.totalInsurance ∨
              off = DexOff.totalResidual ∨ off = DexOff.totalSurplus ∨ off = DexOff.totalRewards)
    (h : subU64At d off delta s = .ok () s') :
    let x : Int := -(delta.toNat : Int)
    AcctDelta1 d m p
      (if off = DexOff.totalCapital   then x else 0)
      (if off = DexOff.totalInsurance then x else 0)
      (if off = DexOff.totalResidual  then x else 0)
      (if off = DexOff.totalSurplus   then x else 0)
      (if off = DexOff.totalRewards   then x else 0)
      0 0 0 0 s s' ∧ s'.stackSp = s.stackSp := by
  have ⟨hLe, hs'⟩ := subU64At_ok_pure h; subst s'
  have hB : 168 ≤ off.toNat ∧ off.toNat + 8 ≤ DexOff.size.toNat := by
    rcases hAlign with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hSub := u64_sub_toNat_noWrap' (s.readU64 (d + off)) delta hLe
  have hD := delta1_write_dex hL s off (s.readU64 (d + off) - delta) hB.1 hB.2 hAlign
  refine ⟨hD.congr ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl, rfl⟩ <;> (split <;> omega)

theorem delta1_addU64_mkt {d m p off delta : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (hAcct : off = MktOff.insurance ∨ off = MktOff.realizedPool ∨ off = MktOff.rewardAccrued)
    (h : addU64At m off delta s = .ok () s') :
    let x : Int := delta.toNat
    AcctDelta1 d m p 0 0 0 0 0 0
      (if off = MktOff.insurance     then x else 0)
      (if off = MktOff.realizedPool  then x else 0)
      (if off = MktOff.rewardAccrued then x else 0)
      s s' ∧ s'.stackSp = s.stackSp := by
  have ⟨hNw, hs'⟩ := addU64At_ok_pure h; subst s'
  have hAdd := u64_add_toNat_noWrap (s.readU64 (m + off)) delta hNw
  have hD := delta1_write_mkt_acct hL s off (s.readU64 (m + off) + delta) hAcct
  refine ⟨hD.congr rfl rfl rfl rfl rfl rfl ?_ ?_ ?_, rfl⟩ <;> (split <;> omega)

theorem delta1_subU64_mkt {d m p off delta : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (hAcct : off = MktOff.insurance ∨ off = MktOff.realizedPool ∨ off = MktOff.rewardAccrued)
    (h : subU64At m off delta s = .ok () s') :
    let x : Int := -(delta.toNat : Int)
    AcctDelta1 d m p 0 0 0 0 0 0
      (if off = MktOff.insurance     then x else 0)
      (if off = MktOff.realizedPool  then x else 0)
      (if off = MktOff.rewardAccrued then x else 0)
      s s' ∧ s'.stackSp = s.stackSp := by
  have ⟨hLe, hs'⟩ := subU64At_ok_pure h; subst s'
  have hSub := u64_sub_toNat_noWrap' (s.readU64 (m + off)) delta hLe
  have hD := delta1_write_mkt_acct hL s off (s.readU64 (m + off) - delta) hAcct
  refine ⟨hD.congr rfl rfl rfl rfl rfl rfl ?_ ?_ ?_, rfl⟩ <;> (split <;> omega)

theorem delta1_addU64_pfl {d m p off delta : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p) (hAcct : off = PflOff.capital ∨ off = PflOff.totalLockedMm)
    (h : addU64At p off delta s = .ok () s') :
    AcctDelta1 d m p 0 0 0 0 0 (delta.toNat : Int) 0 0 0 s s' ∧ s'.stackSp = s.stackSp := by
  have ⟨hNw, hs'⟩ := addU64At_ok_pure h; subst s'
  have hAdd := u64_add_toNat_noWrap (s.readU64 (p + off)) delta hNw
  have hD := delta1_write_pfl_cap hL s off (s.readU64 (p + off) + delta) hAcct
  exact ⟨hD.congr rfl rfl rfl rfl rfl (by omega) rfl rfl rfl, rfl⟩

theorem delta1_subU64_pfl {d m p off delta : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p) (hAcct : off = PflOff.capital ∨ off = PflOff.totalLockedMm)
    (h : subU64At p off delta s = .ok () s') :
    AcctDelta1 d m p 0 0 0 0 0 (-(delta.toNat : Int)) 0 0 0 s s' ∧ s'.stackSp = s.stackSp := by
  have ⟨hLe, hs'⟩ := subU64At_ok_pure h; subst s'
  have hSub := u64_sub_toNat_noWrap' (s.readU64 (p + off)) delta hLe
  have hD := delta1_write_pfl_cap hL s off (s.readU64 (p + off) - delta) hAcct
  exact ⟨hD.congr rfl rfl rfl rfl rfl (by omega) rfl rfl rfl, rfl⟩

/-! ===========================================================================
    SECTION 3: ALL 16 COMPILED KERNEL CONSERVATION PROOFS (0 `sorry`!)
    =========================================================================== -/

/-! ### 3.1 `freeLegIfEmpty` -/

theorem compiled_freeLegIfEmpty_rel {d m p slotIdx : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (h : Program.freeLegIfEmpty p slotIdx s = .ok () s') :
    KernelRel1 d m p s s' ∧ s'.stackSp = s.stackSp := by
  unfold Program.freeLegIfEmpty at h
  obtain ⟨act, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU8_ok_pure h1; subst s1
  split at k1
  · obtain ⟨sd, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
    obtain ⟨rb, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
    obtain ⟨pn, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
    obtain ⟨lk, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
    split at k5
    · obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5
      have ⟨hLp, hLpHi⟩ := legPtrAt_bounds p slotIdx hL.pHi hIdx
      have hWords : (PflOff.legStride >>> 3).toNat = 13 := by decide
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hZero := zeroWordsLoop_ok_pure (by have := hL.pHi; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) h6
      obtain ⟨cnt, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := loadU8_ok_pure h7; subst s7
      have hs' := storeU8_ok_pure k7; subst s'
      have hD1 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s s6 := by
        apply delta1_of_pfl_nonCapMeta hL (by rw [hZero.1]; exact Nat.le_refl _) hZero.2.2.1
        intro a ha; apply hZero.2.2.2.1 a; intro ⟨h1, h2⟩
        have h976 : PflOff.size.toNat = 976 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
        have hp16 := u64_add_toNat_noWrap p PflOff.totalLockedMm (by have := hL.pHi; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
        have hp24 := u64_add_toNat_noWrap p PflOff.dex (by have := hL.pHi; have : PflOff.dex.toNat = 24 := rfl; omega)
        have hp88 := u64_add_toNat_noWrap p PflOff.capital (by have := hL.pHi; have : PflOff.capital.toNat = 88 := rfl; omega)
        rcases ha with hOut | hM | hLk | hDx | hCp
        · exact hOut ⟨by omega, by omega⟩
        · unfold inSpan at hM; have : (4 : UInt64).toNat = 4 := rfl; omega
        · unfold inSpan at hLk; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
        · unfold inSpan at hDx; have : PflOff.dex.toNat = 24 := rfl; have : (64 : UInt64).toNat = 64 := rfl; omega
        · unfold inSpan at hCp; have : PflOff.capital.toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
      exact ⟨(hD1.trans0 (delta1_write_pfl_legCount hL s6 _)).toRel1 (by omega) rfl rfl rfl rfl, hZero.1⟩
    · cases k5; exact ⟨KernelRel1.refl d m p s, rfl⟩
  · cases k1; exact ⟨KernelRel1.refl d m p s, rfl⟩

/-! ### 3.2 `findOrAllocLegSlot` -/

theorem compiled_findOrAllocLegSlot_rel {d m p mktKey mid slotIdx : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (h : Program.findOrAllocLegSlot p mktKey mid s = .ok slotIdx s') :
    KernelRel1 d m p s s' ∧ slotIdx.toNat < MAX_LEGS.toNat ∧ s'.stackSp = s.stackSp := by
  unfold Program.findOrAllocLegSlot at h
  obtain ⟨ex, s1, h1, k1⟩ := bind_ok_elim h; rw [findLegLoop_ok_pure _ _ _ h1] at k1
  split at k1
  · next hlt =>
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hs2, _⟩ := requireKeyEq_ok_pure h2; subst s2
    cases k2; exact ⟨KernelRel1.refl d m p s, UInt64.lt_iff_toNat_lt.mp hlt, rfl⟩
  · obtain ⟨cnt, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
    obtain ⟨emp, s3, h3, k3⟩ := bind_ok_elim k2; rw [findEmptySlotLoop_ok_pure _ _ h3] at k3
    obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hEmpLtB, hs4⟩ := require_ok_elim h4; subst s4
    have hEmpLt : emp.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEmpLtB)
    have ⟨hLp, hLpHi⟩ := legPtrAt_bounds p emp hL.pHi hEmpLt
    obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := storeU8_ok_pure h5; subst s5
    obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have hs6 := storeU8_ok_pure h6; subst s6
    obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have hs7 := storeU64_ok_pure h7; subst s7
    obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7
    have h104 : PflOff.legStride.toNat = 104 := rfl; have h976 : PflOff.size.toNat = 976 := rfl
    have hMkOff : LegOff.market.toNat = 16 := rfl
    have hAddMk := u64_add_toNat_noWrap (Program.legPtrAt p emp) LegOff.market (by have := hL.pHi; omega)
    have hPk := pubkeyCopy_frame_ok_pure (by have := hL.pHi; omega) h8
    obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have hs9 := storeU64_ok_pure h9; subst s9
    obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have hs10 := storeU64_ok_pure h10; subst s10
    obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have hs11 := storeU64_ok_pure h11; subst s11
    obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have hs12 := storeU64_ok_pure h12; subst s12
    obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have hs13 := storeU64_ok_pure h13; subst s13
    obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have hs14 := storeU64_ok_pure h14; subst s14
    obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have hs15 := storeU64_ok_pure h15; subst s15
    obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; have hs16 := storeU8_ok_pure h16; subst s16
    cases k16
    let s7 := ((s.writeU8 (Program.legPtrAt p slotIdx + LegOff.active) 1).writeU8
      (Program.legPtrAt p slotIdx + LegOff.side) SIDE_FLAT).writeU64
      (Program.legPtrAt p slotIdx + LegOff.marketId) mid
    have hRpk : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s7 s8 := by
      apply delta1_of_pfl_nonCapMeta hL (by rw [hPk.1]; exact Nat.le_refl _) hPk.2.2.1
      intro a ha; apply (hPk.2.2.2 a _).symm; intro ⟨h1, h2⟩
      have hp16 := u64_add_toNat_noWrap p PflOff.totalLockedMm (by have := hL.pHi; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
      have hp24 := u64_add_toNat_noWrap p PflOff.dex (by have := hL.pHi; have : PflOff.dex.toNat = 24 := rfl; omega)
      have hp88 := u64_add_toNat_noWrap p PflOff.capital (by have := hL.pHi; have : PflOff.capital.toNat = 88 := rfl; omega)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      rcases ha with hOut | hM | hLk | hDx | hCp
      · exact hOut ⟨by omega, by omega⟩
      · unfold inSpan at hM; have : (4 : UInt64).toNat = 4 := rfl; omega
      · unfold inSpan at hLk; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
      · unfold inSpan at hDx; have : PflOff.dex.toNat = 24 := rfl; have : (64 : UInt64).toNat = 64 := rfl; omega
      · unfold inSpan at hCp; have : PflOff.capital.toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
    have hD_a : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s s8 :=
      (((delta1_write_leg_u8 hL s slotIdx LegOff.active 1 hEmpLt (by decide)).trans0
        (delta1_write_leg_u8 hL _ slotIdx LegOff.side SIDE_FLAT hEmpLt (by decide))).trans0
        (delta1_write_leg_u64 hL _ slotIdx LegOff.marketId mid hEmpLt (by decide))).trans0 hRpk
    have hD_b :=
      (((((((delta1_write_leg_u64 hL s8 slotIdx LegOff.rawBasis 0 hEmpLt (by decide)).trans0
        (delta1_write_leg_u64 hL _ slotIdx LegOff.entryK K_ZERO hEmpLt (by decide))).trans0
        (delta1_write_leg_u64 hL _ slotIdx LegOff.posPnl 0 hEmpLt (by decide))).trans0
        (delta1_write_leg_u64 hL _ slotIdx LegOff.cachedMm 0 hEmpLt (by decide))).trans0
        (delta1_write_leg_u64 hL _ slotIdx LegOff.cachedIm 0 hEmpLt (by decide))).trans0
        (delta1_write_leg_u64 hL _ slotIdx LegOff.lastRefreshSlot 0 hEmpLt (by decide))).trans0
        (delta1_write_leg_u64 hL _ slotIdx LegOff.lockedMm 0 hEmpLt (by decide))).trans0
        (delta1_write_pfl_legCount hL _ (cnt + 1))
    exact ⟨(hD_a.trans0 hD_b).toRel1 (by omega) rfl rfl rfl rfl, hEmpLt, hPk.1⟩

/-! ### 3.3 `updatePremiumEwma` -/

theorem compiled_updatePremiumEwma_rel {d m p qty execP markP oiRef fee : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (hSpLo : 32 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.updatePremiumEwma m qty execP markP oiRef fee s = .ok () s') :
    KernelRel1 d m p s s' ∧ s.stackSp.toNat - 24 ≤ s'.stackSp.toNat := by
  unfold Program.updatePremiumEwma at h
  split at h
  · cases h; exact ⟨KernelRel1.refl d m p s, by omega⟩
  · obtain ⟨cfg, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    split at k1
    · cases k1; exact ⟨KernelRel1.refl d m p s, by omega⟩
    · obtain ⟨rs, s2, h2, k2⟩ := bind_ok_elim k1
      have ⟨hU2, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) hSpHi h2
      have hsp2 := mulDiv64_stack_drop (by omega) h2
      obtain ⟨mmb, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
      obtain ⟨rw_, s4, h4, k4⟩ := bind_ok_elim k3
      have ⟨hU4, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) (Nat.le_trans hU2.stackLe hSpHi) h4
      have hsp4 := mulDiv64_stack_drop (by omega) h4
      have hSp4Hi : s4.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans (hU2.trans hU4).stackLe hSpHi
      let wEff := if rw_ < MAX_PREM_WEIGHT_E6 then rw_ else MAX_PREM_WEIGHT_E6
      have hW : ((if wEff == 0 then pure ()
        else do
          let curBiased ← loadU64 m MktOff.premiumEwma
          let cur : UInt64 := if curBiased == 0 then PREM_ZERO else curBiased
          let clamped := if rs < mmb * 100 then rs else mmb * 100
          let sample : UInt64 := if execP ≥ markP then PREM_ZERO + clamped else PREM_ZERO - clamped
          let nextBiased ←
            if sample ≥ cur then do
              let step ← mulDiv64 (sample - cur) wEff POS_SCALE
              pure (cur + step)
            else do
              let step ← mulDiv64 (cur - sample) wEff POS_SCALE
              pure (cur - step)
          storeU64 m MktOff.premiumEwma nextBiased) s4) = .ok () s' := k4
      by_cases hW0 : (wEff == 0) = true
      · simp only [hW0, ↓reduceIte] at hW; cases hW
        exact ⟨KernelRel1.of_accUnchanged hL (hU2.trans hU4), by omega⟩
      · simp only [hW0, Bool.false_eq_true, ↓reduceIte] at hW
        obtain ⟨cb, s5, h5, k5⟩ := bind_ok_elim hW; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
        have hStore : ∀ (s6 : SvmState) (nb : UInt64),
            AccMemUnchanged s4 s6 → s4.stackSp.toNat - 8 ≤ s6.stackSp.toNat →
            storeU64 m MktOff.premiumEwma nb s6 = .ok () s' →
            KernelRel1 d m p s s' ∧ s.stackSp.toNat - 24 ≤ s'.stackSp.toNat := by
          intro s6 nb hU6 hsp6 hst
          have hs' := storeU64_ok_pure hst; subst s'
          have hD := (AcctDelta1.of_accUnchanged hL ((hU2.trans hU4).trans hU6)).trans
            (delta1_write_mkt_neutral hL s6 MktOff.premiumEwma nb
              (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)))
          exact ⟨hD.toRel1 (by omega) rfl rfl rfl rfl, by change s.stackSp.toNat - 24 ≤ s6.stackSp.toNat; omega⟩
        let cur : UInt64 := if cb == 0 then PREM_ZERO else cb
        let clamped := if rs < mmb * 100 then rs else mmb * 100
        let sample : UInt64 := if execP ≥ markP then PREM_ZERO + clamped else PREM_ZERO - clamped
        have hK5 : (if sample ≥ cur then do
              let step ← mulDiv64 (sample - cur) wEff POS_SCALE
              let nextBiased ← pure (cur + step)
              storeU64 m MktOff.premiumEwma nextBiased
            else do
              let step ← mulDiv64 (cur - sample) wEff POS_SCALE
              let nextBiased ← pure (cur - step)
              storeU64 m MktOff.premiumEwma nextBiased) s4 = .ok () s' := k5
        by_cases hGe : sample ≥ cur
        · simp only [hGe, ↓reduceIte] at hK5
          obtain ⟨st, s6a, h6a, k6a⟩ := bind_ok_elim hK5
          have ⟨hU6, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) hSp4Hi h6a
          have hsp6 := mulDiv64_stack_drop (by omega) h6a
          obtain ⟨nb, s6b, h6b, k6b⟩ := bind_ok_elim k6a; injection h6b with _ hs6b; subst hs6b
          exact hStore s6a nb hU6 hsp6 k6b
        · simp only [hGe, ↓reduceIte] at hK5
          obtain ⟨st, s6a, h6a, k6a⟩ := bind_ok_elim hK5
          have ⟨hU6, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) hSp4Hi h6a
          have hsp6 := mulDiv64_stack_drop (by omega) h6a
          obtain ⟨nb, s6b, h6b, k6b⟩ := bind_ok_elim k6a; injection h6b with _ hs6b; subst hs6b
          exact hStore s6a nb hU6 hsp6 k6b

/-! ### 3.4 `syncLegMargins` (Zero-Sum `lockedMm ↔ freeCapital` Firewall Rebalance!) -/

theorem compiled_syncLegMargins_rel {d m p slotIdx curSlot : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hSpLo : 48 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.syncLegMargins m p slotIdx curSlot s = .ok () s') :
    KernelRel1 d m p s s' ∧ s.stackSp.toNat - 40 ≤ s'.stackSp.toNat := by
  unfold Program.syncLegMargins at h
  obtain ⟨oMm, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨oIm, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  obtain ⟨eff, s3, h3, k3⟩ := bind_ok_elim k2
  have ⟨hU3, hsp3⟩ := legEffectiveQty_ok_accUnchanged (by omega) hSpHi h3
  obtain ⟨mp, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
  obtain ⟨mn, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
  obtain ⟨mmb, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, hs6⟩ := loadU64_ok_pure h6; subst s6
  obtain ⟨nMm, s7, h7, k7⟩ := bind_ok_elim k6
  have ⟨hU7, hsp7⟩ : AccMemUnchanged s3 s7 ∧ s3.stackSp.toNat - 16 ≤ s7.stackSp.toNat := by
    unfold Program.computeMarginWithFloor at h7
    split at h7
    · cases h7; exact ⟨AccMemUnchanged.refl _, by omega⟩
    · obtain ⟨r, s6a, h6a, k6a⟩ := bind_ok_elim h7; cases k6a
      unfold Program.computeMarginReq at h6a
      split at h6a
      · cases h6a; exact ⟨AccMemUnchanged.refl _, by omega⟩
      · obtain ⟨nt, s6b, h6b, k6b⟩ := bind_ok_elim h6a
        have ⟨hUb, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans hU3.stackLe hSpHi) h6b
        have hspb := mulDiv64Ceil_stack_drop (by omega) h6b
        have ⟨hUc, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans (hU3.trans hUb).stackLe hSpHi) k6b
        have hspc := mulDiv64Ceil_stack_drop (by omega) k6b
        exact ⟨hUb.trans hUc, by omega⟩
  obtain ⟨imb, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hs8⟩ := loadU64_ok_pure h8; subst s8
  obtain ⟨nIm, s9, h9, k9⟩ := bind_ok_elim k8
  have ⟨hU9, hsp9⟩ : AccMemUnchanged s7 s9 ∧ s7.stackSp.toNat - 16 ≤ s9.stackSp.toNat := by
    unfold Program.computeMarginWithFloor at h9
    split at h9
    · cases h9; exact ⟨AccMemUnchanged.refl _, by omega⟩
    · obtain ⟨r, s8a, h8a, k8a⟩ := bind_ok_elim h9; cases k8a
      unfold Program.computeMarginReq at h8a
      split at h8a
      · cases h8a; exact ⟨AccMemUnchanged.refl _, by omega⟩
      · obtain ⟨nt, s8b, h8b, k8b⟩ := bind_ok_elim h8a
        have ⟨hUb, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans (hU3.trans hU7).stackLe hSpHi) h8b
        have hspb := mulDiv64Ceil_stack_drop (by omega) h8b
        have ⟨hUc, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans ((hU3.trans hU7).trans hUb).stackLe hSpHi) k8b
        have hspc := mulDiv64Ceil_stack_drop (by omega) k8b
        exact ⟨hUb.trans hUc, by omega⟩
  obtain ⟨tMm, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := loadU64_ok_pure h10; subst s10
  obtain ⟨tIm, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, hs11⟩ := loadU64_ok_pure h11; subst s11
  obtain ⟨nTMm, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, _, _, hs12⟩ := checkedAdd64_ok_pure h12; subst s12
  obtain ⟨nTIm, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨_, _, _, hs13⟩ := checkedAdd64_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have hs14 := storeU64_ok_pure h14; subst s14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have hs15 := storeU64_ok_pure h15; subst s15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; have hs16 := storeU64_ok_pure h16; subst s16
  obtain ⟨_, s17, h17, k17⟩ := bind_ok_elim k16; have hs17 := storeU64_ok_pure h17; subst s17
  obtain ⟨_, s18, h18, k18⟩ := bind_ok_elim k17; have hs18 := storeU64_ok_pure h18; subst s18
  obtain ⟨_, s19, h19, k19⟩ := bind_ok_elim k18; have hs19 := storeU8_ok_pure h19; subst s19
  obtain ⟨lo, s20, h20, k20⟩ := bind_ok_elim k19; have ⟨_, hs20⟩ := loadU64_ok_pure h20; subst s20
  obtain ⟨_, s21, h21, k21⟩ := bind_ok_elim k20; have hs21 := storeU8_ok_pure h21
  obtain ⟨oLock, s22, h22, k22⟩ := bind_ok_elim k21; have ⟨_, hs22⟩ := loadU64_ok_pure h22; subst s22
  have hPre : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s s21 := by
    rw [hs21]
    exact (((((((AcctDelta1.of_accUnchanged hL ((hU3.trans hU7).trans hU9)).trans0
      (delta1_write_pfl_totalMmIm hL s9 PflOff.totalMm nTMm (Or.inl rfl))).trans0
      (delta1_write_pfl_totalMmIm hL _ PflOff.totalIm nTIm (Or.inr rfl))).trans0
      (delta1_write_leg_u64 hL _ slotIdx LegOff.cachedMm nMm hIdx (by decide))).trans0
      (delta1_write_leg_u64 hL _ slotIdx LegOff.cachedIm nIm hIdx (by decide))).trans0
      (delta1_write_leg_u64 hL _ slotIdx LegOff.lastRefreshSlot curSlot hIdx (by decide))).trans0
      (delta1_write_leg_u8 hL _ slotIdx LegOff.bankruptMark 0 hIdx (by decide))).trans0
      (delta1_write_leg_u8 hL _ slotIdx LegOff.postOracle _ hIdx (by decide))
  have hSp21 : s.stackSp.toNat - 40 ≤ s21.stackSp.toNat := by
    rw [hs21]; change s.stackSp.toNat - 40 ≤ s9.stackSp.toNat; omega
  by_cases hLt : nMm < oLock
  · simp only [hLt, ↓reduceIte] at k22
    obtain ⟨_, s23, h23, k23⟩ := bind_ok_elim k22; have hs23 := storeU64_ok_pure h23; subst s23
    obtain ⟨_, s24, h24, k24⟩ := bind_ok_elim k23; have ⟨hD24, hSp24⟩ := delta1_subU64_pfl hL (Or.inr rfl) h24
    have ⟨hD25, hSp25⟩ := delta1_addU64_pfl hL (Or.inl rfl) k24
    have hD := ((hPre.trans (delta1_write_leg_u64 hL s21 slotIdx LegOff.lockedMm nMm hIdx (by decide))).trans hD24).trans hD25
    exact ⟨hD.toRel1 (by omega) (by omega) (by omega) (by omega) (by omega), by rw [hSp25, hSp24]; exact hSp21⟩
  · simp only [hLt, ↓reduceIte] at k22
    by_cases hGt : nMm > oLock
    · simp only [hGt, ↓reduceIte] at k22
      obtain ⟨freeCap, s23, h23, k23⟩ := bind_ok_elim k22; have ⟨hFcEq, hs23⟩ := loadU64_ok_pure h23; subst s23
      let topUp := if nMm - oLock < freeCap then nMm - oLock else freeCap
      have hK23 : (if topUp > 0 then do
          storeU64 p PflOff.capital (freeCap - topUp)
          addU64At p PflOff.totalLockedMm topUp
          storeU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm (oLock + topUp)
        else pure ()) s21 = .ok () s' := k23
      by_cases hTuPos : topUp > 0
      · simp only [hTuPos, ↓reduceIte] at hK23
        obtain ⟨_, s24, h24, k24⟩ := bind_ok_elim hK23; have hs24 := storeU64_ok_pure h24; subst s24
        obtain ⟨_, s25, h25, k25⟩ := bind_ok_elim k24; have ⟨hD25, hSp25⟩ := delta1_addU64_pfl hL (Or.inr rfl) h25
        have hs' := storeU64_ok_pure k25; subst s'
        have hTuLe : topUp.toNat ≤ freeCap.toNat := by
          show (if nMm - oLock < freeCap then nMm - oLock else freeCap).toNat ≤ freeCap.toNat
          by_cases hlt : nMm - oLock < freeCap
          · simp only [hlt, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
          · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
        have hSub : (freeCap - topUp).toNat = freeCap.toNat - topUp.toNat := u64_sub_toNat_noWrap' freeCap topUp hTuLe
        have hD24 := delta1_write_pfl_cap hL s21 PflOff.capital (freeCap - topUp) (Or.inl rfl)
        have hD := ((hPre.trans hD24).trans hD25).trans (delta1_write_leg_u64 hL s25 slotIdx LegOff.lockedMm (oLock + topUp) hIdx (by decide))
        exact ⟨hD.toRel1 (by omega) (by rw [← hFcEq, hSub]; omega) (by omega) (by omega) (by omega),
          by change s.stackSp.toNat - 40 ≤ s25.stackSp.toNat; rw [hSp25]; exact hSp21⟩
      · simp only [hTuPos, ↓reduceIte] at hK23; cases hK23
        exact ⟨hPre.toRel1 (by omega) rfl rfl rfl rfl, hSp21⟩
    · simp only [hGt, ↓reduceIte] at k22; cases k22
      exact ⟨hPre.toRel1 (by omega) rfl rfl rfl rfl, hSp21⟩

/-! ### 3.5 `creditSatGain` & `writeOffShortfall` -/

theorem compiled_creditSatGain_delta {d m p posPnl rawGain r : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (h : Program.creditSatGain m posPnl rawGain s = .ok r s') :
    AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s s' ∧ s'.stackSp = s.stackSp := by
  unfold Program.creditSatGain at h
  obtain ⟨cur, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have hs2 := storeU64_ok_pure h2; subst s2
  injection k2 with _ hs'; subst hs'
  exact ⟨delta1_write_mkt_neutral hL s MktOff.totalPosPnl _
    (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)), rfl⟩

theorem compiled_writeOffShortfall_delta {d m p sf r : UInt64} {allowB : Bool} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (h : Program.writeOffShortfall m sf allowB s = .ok r s') :
    AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s s' ∧ s'.stackSp = s.stackSp := by
  unfold Program.writeOffShortfall at h
  split at h
  · injection h with _ hs'; subst hs'; exact ⟨AcctDelta1.refl d m p s, rfl⟩
  · split at h
    · cases h
    · obtain ⟨fr, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
      let wo := if sf < fr then sf else fr
      let remSf := sf - wo
      have hStep2 : ∀ (s2 : SvmState), AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s s2 → s2.stackSp = s.stackSp →
          (if remSf > 0 then do
              storeU8 m MktOff.deficitMode 1
              pure remSf
            else pure remSf) s2 = .ok r s' →
          AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s s' ∧ s'.stackSp = s.stackSp := by
        intro s2 hD2 hSp2 h2
        by_cases hPos : remSf > 0
        · simp only [hPos, ↓reduceIte] at h2
          obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim h2; have hs3 := storeU8_ok_pure h3; subst s3
          injection k3 with _ hs'; subst hs'
          exact ⟨hD2.trans0 (delta1_write_mkt_deficit hL s2 1), hSp2⟩
        · simp only [hPos, ↓reduceIte] at h2; injection h2 with _ hs'; subst hs'; exact ⟨hD2, hSp2⟩
      have hK1 : (do
          if wo > 0 then subU64At m MktOff.insFronted wo
          if remSf > 0 then storeU8 m MktOff.deficitMode 1
          pure remSf) s = .ok r s' := k1
      by_cases hWo : wo > 0
      · simp only [hWo, ↓reduceIte] at hK1
        obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim hK1; have ⟨_, hs2⟩ := subU64At_ok_pure h2; subst s2
        have hD2 := delta1_write_mkt_neutral hL s MktOff.insFronted (s.readU64 (m + MktOff.insFronted) - wo)
          (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
        exact hStep2 _ hD2 rfl k2
      · simp only [hWo, ↓reduceIte] at hK1
        exact hStep2 s (AcctDelta1.refl d m p s) rfl hK1

/-! ### 3.6 `creditMarketFromLoser` & `settleFirewallLoss` (LOOK HOW SHORT WITH `AcctDelta1`!!) -/

theorem compiled_creditMarketFromLoser_delta {d m p capDeb : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (h : Program.creditMarketFromLoser d m capDeb s = .ok () s') :
    ∃ repay : Nat, repay ≤ capDeb.toNat ∧
      AcctDelta1 d m p 0 (repay : Int) ((capDeb.toNat - repay : Nat) : Int) 0 0
        0 (repay : Int) ((capDeb.toNat - repay : Nat) : Int) 0 s s' ∧
      s'.stackSp = s.stackSp := by
  unfold Program.creditMarketFromLoser at h
  obtain ⟨fr, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  let repay := if capDeb < fr then capDeb else fr
  have hRepLe : repay.toNat ≤ capDeb.toNat := by
    show (if capDeb < fr then capDeb else fr).toNat ≤ capDeb.toNat
    by_cases hlt : capDeb < fr
    · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hlt, ↓reduceIte]
      have : ¬ capDeb.toNat < fr.toNat := fun h1 => hlt (UInt64.lt_iff_toNat_lt.mpr h1); omega
  let toR := capDeb - repay
  have hToR : toR.toNat = capDeb.toNat - repay.toNat := u64_sub_toNat_noWrap' capDeb repay hRepLe
  have hStepR : ∀ (s2 : SvmState),
      AcctDelta1 d m p 0 (repay.toNat : Int) 0 0 0 0 (repay.toNat : Int) 0 0 s s2 → s2.stackSp = s.stackSp →
      (if toR > 0 then do addU64At m MktOff.realizedPool toR; addU64At d DexOff.totalResidual toR
       else pure ()) s2 = .ok () s' →
      ∃ r : Nat, r ≤ capDeb.toNat ∧
        AcctDelta1 d m p 0 (r : Int) ((capDeb.toNat - r : Nat) : Int) 0 0
          0 (r : Int) ((capDeb.toNat - r : Nat) : Int) 0 s s' ∧ s'.stackSp = s.stackSp := by
    intro s2 hD2 hSp2 hr
    by_cases hPos : toR > 0
    · simp only [hPos, ↓reduceIte] at hr
      obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim hr
      have ⟨hD3, hSp3⟩ := delta1_addU64_mkt hL (Or.inr (Or.inl rfl)) h3
      have ⟨hD4, hSp4⟩ := delta1_addU64_dex hL (Or.inr (Or.inr (Or.inl rfl))) k3
      refine ⟨repay.toNat, hRepLe, ((hD2.trans hD3).trans hD4).congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, by rw [hSp4, hSp3, hSp2]⟩ <;>
        ((try dsimp only [DexOff.totalCapital, DexOff.totalInsurance, DexOff.totalResidual, DexOff.totalSurplus, DexOff.totalRewards,
          MktOff.insurance, MktOff.realizedPool, MktOff.rewardAccrued]); try simp; try omega)
    · simp only [hPos, ↓reduceIte] at hr; cases hr
      have hToR0 : toR.toNat = 0 := by
        have : ¬ (0 < toR.toNat) := fun h1 => hPos (UInt64.lt_iff_toNat_lt.mpr h1); omega
      exact ⟨repay.toNat, hRepLe, hD2.congr rfl rfl (by omega) rfl rfl rfl rfl (by omega) rfl, hSp2⟩
  have hK1 : (do
      if repay > 0 then
        subU64At m MktOff.insFronted repay
        addU64At m MktOff.insurance repay
        addU64At d DexOff.totalInsurance repay
      if toR > 0 then
        addU64At m MktOff.realizedPool toR
        addU64At d DexOff.totalResidual toR) s = .ok () s' := k1
  by_cases hRepPos : repay > 0
  · simp only [hRepPos, ↓reduceIte] at hK1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim hK1; have ⟨_, hs2⟩ := subU64At_ok_pure h2; subst s2
    obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hD3, hSp3⟩ := delta1_addU64_mkt hL (Or.inl rfl) h3
    obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hD4, hSp4⟩ := delta1_addU64_dex hL (Or.inr (Or.inl rfl)) h4
    have hD2 := delta1_write_mkt_neutral hL s MktOff.insFronted (s.readU64 (m + MktOff.insFronted) - repay)
      (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
    have hD : AcctDelta1 d m p 0 (repay.toNat : Int) 0 0 0 0 (repay.toNat : Int) 0 0 s s4 :=
      ((hD2.trans hD3).trans hD4).congr
        (by simp [show DexOff.totalInsurance ≠ DexOff.totalCapital by decide])
        (by simp) (by simp [show DexOff.totalInsurance ≠ DexOff.totalResidual by decide])
        (by simp [show DexOff.totalInsurance ≠ DexOff.totalSurplus by decide])
        (by simp [show DexOff.totalInsurance ≠ DexOff.totalRewards by decide])
        (by omega) (by simp)
        (by simp [show MktOff.insurance ≠ MktOff.realizedPool by decide])
        (by simp [show MktOff.insurance ≠ MktOff.rewardAccrued by decide])
    exact hStepR s4 hD (by rw [hSp4, hSp3]; rfl) k4
  · simp only [hRepPos, ↓reduceIte] at hK1
    have hRep0 : repay.toNat = 0 := by
      have : ¬ (0 < repay.toNat) := fun h1 => hRepPos (UInt64.lt_iff_toNat_lt.mpr h1); omega
    exact hStepR s ((AcctDelta1.refl d m p s).congr rfl (by omega) rfl rfl rfl rfl (by omega) rfl rfl) rfl hK1

theorem compiled_settleFirewallLoss_rel {d m p slotIdx posPnl loss : UInt64}
    {allowB : Bool} {res : UInt64 × UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (h : Program.settleFirewallLoss d m p (Program.legPtrAt p slotIdx) posPnl loss allowB s = .ok res s') :
    KernelRel1 d m p s s' ∧ s'.stackSp = s.stackSp := by
  unfold Program.settleFirewallLoss at h
  let pnlBurned := if loss < posPnl then loss else posPnl
  let rem1 := loss - pnlBurned
  have hAfterBurn : ∀ (s1 : SvmState), AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 s s1 → s1.stackSp = s.stackSp →
      (do
        let freeCap ← loadU64 p PflOff.capital
        let freeDeb := if rem1 < freeCap then rem1 else freeCap
        if freeDeb > 0 then storeU64 p PflOff.capital (freeCap - freeDeb)
        let rem2 := rem1 - freeDeb
        let legLock ← loadU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm
        let lockDeb := if rem2 < legLock then rem2 else legLock
        if lockDeb > 0 then
          storeU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm (legLock - lockDeb)
          subU64At p PflOff.totalLockedMm lockDeb
        let sf ← Program.writeOffShortfall m (rem2 - lockDeb) allowB
        let capDeb := freeDeb + lockDeb
        if capDeb > 0 then
          subU64At d DexOff.totalCapital capDeb
          Program.creditMarketFromLoser d m capDeb
        pure (posPnl - pnlBurned, sf)) s1 = .ok res s' →
      KernelRel1 d m p s s' ∧ s'.stackSp = s.stackSp := by
    intro s1 hD1 hSp1 h1
    obtain ⟨freeCap, s2, h2, k2⟩ := bind_ok_elim h1; have ⟨hFcEq, hs2⟩ := loadU64_ok_pure h2; subst s2
    let freeDeb := if rem1 < freeCap then rem1 else freeCap
    have hFdLeFc : freeDeb.toNat ≤ freeCap.toNat := by
      show (if rem1 < freeCap then rem1 else freeCap).toNat ≤ freeCap.toNat
      by_cases hlt : rem1 < freeCap
      · simp only [hlt, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
      · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
    have hFdLeR1 : freeDeb.toNat ≤ rem1.toNat := by
      show (if rem1 < freeCap then rem1 else freeCap).toNat ≤ rem1.toNat
      by_cases hlt : rem1 < freeCap
      · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hlt, ↓reduceIte]
        have : ¬ rem1.toNat < freeCap.toNat := fun h1 => hlt (UInt64.lt_iff_toNat_lt.mpr h1); omega
    have hAfterFd : ∀ (s3 : SvmState),
        AcctDelta1 d m p 0 0 0 0 0 (-(freeDeb.toNat : Int)) 0 0 0 s s3 → s3.stackSp = s.stackSp →
        (do
          let rem2 := rem1 - freeDeb
          let legLock ← loadU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm
          let lockDeb := if rem2 < legLock then rem2 else legLock
          if lockDeb > 0 then
            storeU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm (legLock - lockDeb)
            subU64At p PflOff.totalLockedMm lockDeb
          let sf ← Program.writeOffShortfall m (rem2 - lockDeb) allowB
          let capDeb := freeDeb + lockDeb
          if capDeb > 0 then
            subU64At d DexOff.totalCapital capDeb
            Program.creditMarketFromLoser d m capDeb
          pure (posPnl - pnlBurned, sf)) s3 = .ok res s' →
        KernelRel1 d m p s s' ∧ s'.stackSp = s.stackSp := by
      intro s3 hD3 hSp3 h3
      obtain ⟨legLock, s4, h4, k4⟩ := bind_ok_elim h3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
      let rem2 := rem1 - freeDeb
      let lockDeb := if rem2 < legLock then rem2 else legLock
      have hLdLeR2 : lockDeb.toNat ≤ rem2.toNat := by
        show (if rem2 < legLock then rem2 else legLock).toNat ≤ rem2.toNat
        by_cases hlt : rem2 < legLock
        · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
        · simp only [hlt, ↓reduceIte]
          have : ¬ rem2.toNat < legLock.toNat := fun h1 => hlt (UInt64.lt_iff_toNat_lt.mpr h1); omega
      have hR2Nat : rem2.toNat = rem1.toNat - freeDeb.toNat := u64_sub_toNat_noWrap' rem1 freeDeb hFdLeR1
      have hCdNw : freeDeb.toNat + lockDeb.toNat < 2 ^ 64 := by have := rem1.toNat_lt; omega
      have hCdNat : (freeDeb + lockDeb).toNat = freeDeb.toNat + lockDeb.toNat :=
        u64_add_toNat_noWrap freeDeb lockDeb hCdNw
      have hAfterLd : ∀ (s5 : SvmState),
          AcctDelta1 d m p 0 0 0 0 0 (-((freeDeb + lockDeb).toNat : Int)) 0 0 0 s s5 → s5.stackSp = s.stackSp →
          (do
            let sf ← Program.writeOffShortfall m (rem2 - lockDeb) allowB
            let capDeb := freeDeb + lockDeb
            if capDeb > 0 then
              subU64At d DexOff.totalCapital capDeb
              Program.creditMarketFromLoser d m capDeb
            pure (posPnl - pnlBurned, sf)) s5 = .ok res s' →
          KernelRel1 d m p s s' ∧ s'.stackSp = s.stackSp := by
        intro s5 hD5 hSp5 h5
        obtain ⟨sf, s6, h6, k6⟩ := bind_ok_elim h5
        have ⟨hD6, hSp6⟩ := compiled_writeOffShortfall_delta hL h6
        have hD56 : AcctDelta1 d m p 0 0 0 0 0 (-((freeDeb + lockDeb).toNat : Int)) 0 0 0 s s6 :=
          (hD5.trans hD6).congr (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
        have hK6 : (do
            if freeDeb + lockDeb > 0 then
              subU64At d DexOff.totalCapital (freeDeb + lockDeb)
              Program.creditMarketFromLoser d m (freeDeb + lockDeb)
            pure (posPnl - pnlBurned, sf)) s6 = .ok res s' := k6
        by_cases hCdPos : freeDeb + lockDeb > 0
        · simp only [hCdPos, ↓reduceIte] at hK6
          obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim hK6
          have ⟨hD7, hSp7⟩ := delta1_subU64_dex hL (Or.inl rfl) h7
          obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7
          have ⟨rep, hRepLe, hD8, hSp8⟩ := compiled_creditMarketFromLoser_delta hL h8
          injection k8 with _ hs'; subst hs'
          have hAll := (hD56.trans hD7).trans hD8
          refine ⟨hAll.toRel1 ?_ ?_ ?_ ?_ ?_, by rw [hSp8, hSp7, hSp6, hSp5]⟩ <;>
            (simp only [↓reduceIte, show DexOff.totalCapital ≠ DexOff.totalInsurance by decide,
              show DexOff.totalCapital ≠ DexOff.totalResidual by decide,
              show DexOff.totalCapital ≠ DexOff.totalSurplus by decide,
              show DexOff.totalCapital ≠ DexOff.totalRewards by decide]; try omega)
        · simp only [hCdPos, ↓reduceIte] at hK6; injection hK6 with _ hs'; subst hs'
          have hCd0 : (freeDeb + lockDeb).toNat = 0 := by
            have : ¬ (0 < (freeDeb + lockDeb).toNat) := fun h1 => hCdPos (UInt64.lt_iff_toNat_lt.mpr h1); omega
          exact ⟨hD56.toRel1 (by omega) (by omega) rfl rfl rfl, by rw [hSp6, hSp5]⟩
      have hK4 : (do
          if lockDeb > 0 then
            storeU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm (legLock - lockDeb)
            subU64At p PflOff.totalLockedMm lockDeb
          let sf ← Program.writeOffShortfall m (rem2 - lockDeb) allowB
          let capDeb := freeDeb + lockDeb
          if capDeb > 0 then
            subU64At d DexOff.totalCapital capDeb
            Program.creditMarketFromLoser d m capDeb
          pure (posPnl - pnlBurned, sf)) s3 = .ok res s' := k4
      by_cases hLdPos : lockDeb > 0
      · simp only [hLdPos, ↓reduceIte] at hK4
        obtain ⟨_, s4a, h4a, k4a⟩ := bind_ok_elim hK4; have hs4a := storeU64_ok_pure h4a; subst s4a
        obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4a; have ⟨hD5, hSp5⟩ := delta1_subU64_pfl hL (Or.inr rfl) h5
        have hD := (hD3.trans (delta1_write_leg_u64 hL s3 slotIdx LegOff.lockedMm (legLock - lockDeb) hIdx (by decide))).trans hD5
        exact hAfterLd s5 (hD.congr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (by rw [hSp5]; exact hSp3) k5
      · simp only [hLdPos, ↓reduceIte] at hK4
        have hLd0 : lockDeb.toNat = 0 := by
          have : ¬ (0 < lockDeb.toNat) := fun h1 => hLdPos (UInt64.lt_iff_toNat_lt.mpr h1); omega
        exact hAfterLd s3 (hD3.congr rfl rfl rfl rfl rfl (by omega) rfl rfl rfl) hSp3 hK4
    have hK2 : (do
        if freeDeb > 0 then storeU64 p PflOff.capital (freeCap - freeDeb)
        let rem2 := rem1 - freeDeb
        let legLock ← loadU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm
        let lockDeb := if rem2 < legLock then rem2 else legLock
        if lockDeb > 0 then
          storeU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm (legLock - lockDeb)
          subU64At p PflOff.totalLockedMm lockDeb
        let sf ← Program.writeOffShortfall m (rem2 - lockDeb) allowB
        let capDeb := freeDeb + lockDeb
        if capDeb > 0 then
          subU64At d DexOff.totalCapital capDeb
          Program.creditMarketFromLoser d m capDeb
        pure (posPnl - pnlBurned, sf)) s1 = .ok res s' := k2
    by_cases hFdPos : freeDeb > 0
    · simp only [hFdPos, ↓reduceIte] at hK2
      obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim hK2; have hs3 := storeU64_ok_pure h3; subst s3
      have hSub := u64_sub_toNat_noWrap' freeCap freeDeb hFdLeFc
      have hD3 := hD1.trans (delta1_write_pfl_cap hL s1 PflOff.capital (freeCap - freeDeb) (Or.inl rfl))
      exact hAfterFd _ (hD3.congr (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [← hFcEq, hSub]; omega) (by omega) (by omega) (by omega)) hSp1 k3
    · simp only [hFdPos, ↓reduceIte] at hK2
      have hFd0 : freeDeb.toNat = 0 := by
        have : ¬ (0 < freeDeb.toNat) := fun h1 => hFdPos (UInt64.lt_iff_toNat_lt.mpr h1); omega
      exact hAfterFd s1 (hD1.congr rfl rfl rfl rfl rfl (by omega) rfl rfl rfl) hSp1 hK2
  have hH : (do
      if pnlBurned > 0 then subU64At m MktOff.totalPosPnl pnlBurned
      let freeCap ← loadU64 p PflOff.capital
      let freeDeb := if rem1 < freeCap then rem1 else freeCap
      if freeDeb > 0 then storeU64 p PflOff.capital (freeCap - freeDeb)
      let rem2 := rem1 - freeDeb
      let legLock ← loadU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm
      let lockDeb := if rem2 < legLock then rem2 else legLock
      if lockDeb > 0 then
        storeU64 (Program.legPtrAt p slotIdx) LegOff.lockedMm (legLock - lockDeb)
        subU64At p PflOff.totalLockedMm lockDeb
      let sf ← Program.writeOffShortfall m (rem2 - lockDeb) allowB
      let capDeb := freeDeb + lockDeb
      if capDeb > 0 then
        subU64At d DexOff.totalCapital capDeb
        Program.creditMarketFromLoser d m capDeb
      pure (posPnl - pnlBurned, sf)) s = .ok res s' := h
  by_cases hPbPos : pnlBurned > 0
  · simp only [hPbPos, ↓reduceIte] at hH
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim hH; have ⟨_, hs1⟩ := subU64At_ok_pure h1; subst s1
    exact hAfterBurn _ (delta1_write_mkt_neutral hL s MktOff.totalPosPnl _
      (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))) rfl k1
  · simp only [hPbPos, ↓reduceIte] at hH
    exact hAfterBurn s (AcctDelta1.refl d m p s) rfl hH

/-! ### 3.7 `realizeFrontedPnl`, `realizeWinnerPnl`, `settleAndRefreshLeg` -/

theorem compiled_realizeFrontedPnl_rel {d m p posPnl rPool totPnl availIns r : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (hMfbNe0 : s.readU16 (m + MktOff.maxFrontBps) ≠ 0)
    (h : Program.realizeFrontedPnl d m p posPnl rPool totPnl availIns s = .ok r s') :
    KernelRel1 d m p s s' ∧ s'.stackSp = s.stackSp := by
  unfold Program.realizeFrontedPnl at h
  obtain ⟨totA, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, _, _, hs1⟩ := checkedAdd64_ok_pure h1; subst s1
  split at k1
  · let fromR := if posPnl < rPool then posPnl else rPool
    have hFrLe : fromR.toNat ≤ posPnl.toNat := by
      show (if posPnl < rPool then posPnl else rPool).toNat ≤ posPnl.toNat
      by_cases hlt : posPnl < rPool
      · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hlt, ↓reduceIte]
        have : ¬ posPnl.toNat < rPool.toNat := fun h1 => hlt (UInt64.lt_iff_toNat_lt.mpr h1); omega
    let fromIns := posPnl - fromR
    have hFiNat : fromIns.toNat = posPnl.toNat - fromR.toNat := u64_sub_toNat_noWrap' posPnl fromR hFrLe
    have hAfterR : ∀ (s2 : SvmState),
        AcctDelta1 d m p 0 0 (-(fromR.toNat : Int)) 0 0 0 0 (-(fromR.toNat : Int)) 0 s s2 → s2.stackSp = s.stackSp →
        (do
          if fromIns > 0 then
            subU64At m MktOff.insurance fromIns
            subU64At d DexOff.totalInsurance fromIns
            addU64At m MktOff.insFronted fromIns
          addU64At p PflOff.capital posPnl
          addU64At d DexOff.totalCapital posPnl
          subU64At m MktOff.totalPosPnl posPnl
          pure 0) s2 = .ok r s' →
        KernelRel1 d m p s s' ∧ s'.stackSp = s.stackSp := by
      intro s2 hD2 hSp2 h2
      have hAfterI : ∀ (s3 : SvmState),
          AcctDelta1 d m p 0 (-(fromIns.toNat : Int)) (-(fromR.toNat : Int)) 0 0
            0 (-(fromIns.toNat : Int)) (-(fromR.toNat : Int)) 0 s s3 → s3.stackSp = s.stackSp →
          (do
            addU64At p PflOff.capital posPnl
            addU64At d DexOff.totalCapital posPnl
            subU64At m MktOff.totalPosPnl posPnl
            pure 0) s3 = .ok r s' →
          KernelRel1 d m p s s' ∧ s'.stackSp = s.stackSp := by
        intro s3 hD3 hSp3 h3
        obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim h3; have ⟨hD4, hSp4⟩ := delta1_addU64_pfl hL (Or.inl rfl) h4
        obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨hD5, hSp5⟩ := delta1_addU64_dex hL (Or.inl rfl) h5
        obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, hs6⟩ := subU64At_ok_pure h6; subst s6
        injection k6 with _ hs'; subst hs'
        have hD6 := delta1_write_mkt_neutral hL s5 MktOff.totalPosPnl (s5.readU64 (m + MktOff.totalPosPnl) - posPnl)
          (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
        have hAll := ((hD3.trans hD4).trans hD5).trans hD6
        refine ⟨hAll.toRel1_withInsPres ?_ ?_ ?_ ?_ ?_ (fun h0 _ => absurd h0 hMfbNe0), by change s5.stackSp = s.stackSp; rw [hSp5, hSp4, hSp3]⟩ <;>
          (try simp only [↓reduceIte, show DexOff.totalCapital ≠ DexOff.totalInsurance by decide,
            show DexOff.totalCapital ≠ DexOff.totalResidual by decide,
            show DexOff.totalCapital ≠ DexOff.totalSurplus by decide,
            show DexOff.totalCapital ≠ DexOff.totalRewards by decide]; try omega)
      dsimp only at h2
      by_cases hFiPos : fromIns > 0
      · simp only [hFiPos, ↓reduceIte] at h2
        obtain ⟨_, s2a, h2a, k2a⟩ := bind_ok_elim h2; have ⟨hDa, hSpa⟩ := delta1_subU64_mkt hL (Or.inl rfl) h2a
        obtain ⟨_, s2b, h2b, k2b⟩ := bind_ok_elim k2a; have ⟨hDb, hSpb⟩ := delta1_subU64_dex hL (Or.inr (Or.inl rfl)) h2b
        obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2b; have ⟨_, hs3⟩ := addU64At_ok_pure h3; subst s3
        have hDc := delta1_write_mkt_neutral hL s2b MktOff.insFronted (s2b.readU64 (m + MktOff.insFronted) + fromIns)
          (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
        have hD : AcctDelta1 d m p 0 (-(fromIns.toNat : Int)) (-(fromR.toNat : Int)) 0 0
            0 (-(fromIns.toNat : Int)) (-(fromR.toNat : Int)) 0 s _ :=
          (((hD2.trans hDa).trans hDb).trans hDc).congr
            (by simp [show DexOff.totalInsurance ≠ DexOff.totalCapital by decide])
            (by simp) (by simp [show DexOff.totalInsurance ≠ DexOff.totalResidual by decide])
            (by simp [show DexOff.totalInsurance ≠ DexOff.totalSurplus by decide])
            (by simp [show DexOff.totalInsurance ≠ DexOff.totalRewards by decide])
            (by omega) (by simp)
            (by simp [show MktOff.insurance ≠ MktOff.realizedPool by decide])
            (by simp [show MktOff.insurance ≠ MktOff.rewardAccrued by decide])
        exact hAfterI _ hD (by change s2b.stackSp = s.stackSp; rw [hSpb, hSpa, hSp2]) k3
      · simp only [hFiPos, ↓reduceIte] at h2
        have hFi0 : fromIns.toNat = 0 := by
          have : ¬ (0 < fromIns.toNat) := fun h1 => hFiPos (UInt64.lt_iff_toNat_lt.mpr h1); omega
        exact hAfterI s2 (hD2.congr rfl (by omega) rfl rfl rfl rfl (by omega) rfl rfl) hSp2 h2
    have hK1 : (do
        if fromR > 0 then
          subU64At m MktOff.realizedPool fromR
          subU64At d DexOff.totalResidual fromR
        if fromIns > 0 then
          subU64At m MktOff.insurance fromIns
          subU64At d DexOff.totalInsurance fromIns
          addU64At m MktOff.insFronted fromIns
        addU64At p PflOff.capital posPnl
        addU64At d DexOff.totalCapital posPnl
        subU64At m MktOff.totalPosPnl posPnl
        pure 0) s = .ok r s' := k1
    by_cases hFrPos : fromR > 0
    · simp only [hFrPos, ↓reduceIte] at hK1
      obtain ⟨_, s1a, h1a, k1a⟩ := bind_ok_elim hK1; have ⟨hDa, hSpa⟩ := delta1_subU64_mkt hL (Or.inr (Or.inl rfl)) h1a
      obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1a; have ⟨hDb, hSpb⟩ := delta1_subU64_dex hL (Or.inr (Or.inr (Or.inl rfl))) h2
      have hD : AcctDelta1 d m p 0 0 (-(fromR.toNat : Int)) 0 0 0 0 (-(fromR.toNat : Int)) 0 s s2 :=
        (hDa.trans hDb).congr
          (by simp [show DexOff.totalResidual ≠ DexOff.totalCapital by decide])
          (by simp [show DexOff.totalResidual ≠ DexOff.totalInsurance by decide])
          (by simp) (by simp [show DexOff.totalResidual ≠ DexOff.totalSurplus by decide])
          (by simp [show DexOff.totalResidual ≠ DexOff.totalRewards by decide])
          (by omega) (by simp [show MktOff.realizedPool ≠ MktOff.insurance by decide])
          (by simp) (by simp [show MktOff.realizedPool ≠ MktOff.rewardAccrued by decide])
      exact hAfterR s2 hD (by rw [hSpb, hSpa]) k2
    · simp only [hFrPos, ↓reduceIte] at hK1
      have hFr0 : fromR.toNat = 0 := by
        have : ¬ (0 < fromR.toNat) := fun h1 => hFrPos (UInt64.lt_iff_toNat_lt.mpr h1); omega
      exact hAfterR s ((AcctDelta1.refl d m p s).congr rfl rfl (by omega) rfl rfl rfl rfl (by omega) rfl) rfl hK1
  · injection k1 with _ hs'; subst hs'; exact ⟨KernelRel1.refl d m p s, rfl⟩

theorem compiled_realizeWinnerPnl_rel {d m p posPnl curSlot r : UInt64} {forceH : Bool} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.realizeWinnerPnl d m p posPnl curSlot forceH s = .ok r s') :
    KernelRel1 d m p s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  -- Shared 4-write payout helper (`R_m -= pay, R -= pay, pfl.cap += pay, C += pay`)
  have hPayFromR : ∀ (s0 s1 : SvmState) (pay : UInt64),
      (if pay > 0 then do
          subU64At m MktOff.realizedPool pay
          subU64At d DexOff.totalResidual pay
          addU64At p PflOff.capital pay
          addU64At d DexOff.totalCapital pay
        else pure ()) s0 = .ok () s1 →
      KernelRel1 d m p s0 s1 ∧ s1.stackSp = s0.stackSp := by
    intro s0 s1 pay hp
    by_cases hPos : pay > 0
    · simp only [hPos, ↓reduceIte] at hp
      obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim hp; have ⟨d1, sp1⟩ := delta1_subU64_mkt hL (Or.inr (Or.inl rfl)) ha1
      obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨d2, sp2⟩ := delta1_subU64_dex hL (Or.inr (Or.inr (Or.inl rfl))) ha2
      obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨d3, sp3⟩ := delta1_addU64_pfl hL (Or.inl rfl) ha3
      have ⟨d4, sp4⟩ := delta1_addU64_dex hL (Or.inl rfl) ka3
      refine ⟨(((d1.trans d2).trans d3).trans d4).toRel1 ?_ ?_ ?_ ?_ ?_ ?_, by rw [sp4, sp3, sp2, sp1]⟩ <;>
        (simp only [↓reduceIte, show DexOff.totalResidual ≠ DexOff.totalCapital by decide,
          show DexOff.totalResidual ≠ DexOff.totalInsurance by decide,
          show DexOff.totalResidual ≠ DexOff.totalSurplus by decide,
          show DexOff.totalResidual ≠ DexOff.totalRewards by decide,
          show DexOff.totalCapital ≠ DexOff.totalInsurance by decide,
          show DexOff.totalCapital ≠ DexOff.totalResidual by decide,
          show DexOff.totalCapital ≠ DexOff.totalSurplus by decide,
          show DexOff.totalCapital ≠ DexOff.totalRewards by decide,
          show MktOff.realizedPool ≠ MktOff.insurance by decide,
          show MktOff.realizedPool ≠ MktOff.rewardAccrued by decide]; try omega)
    · simp only [hPos, ↓reduceIte] at hp; cases hp; exact ⟨KernelRel1.refl d m p s0, rfl⟩
  unfold Program.realizeWinnerPnl at h
  split at h
  · injection h with _ hs'; subst hs'; exact ⟨KernelRel1.refl d m p s, by omega⟩
  · obtain ⟨rPool, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    obtain ⟨totPnl, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
    obtain ⟨defM, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU8_ok_pure h3; subst s3
    split at k3
    · -- Branch 1: deficit escrow / forceHaircut
      obtain ⟨rL, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
      obtain ⟨rS, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
      by_cases hHas : (decide (rL > 0) || decide (rS > 0)) = true
      · simp only [hHas, ↓reduceIte] at k5
        injection k5 with _ hs'; subst hs'; exact ⟨KernelRel1.refl d m p s, by omega⟩
      · simp only [hHas, Bool.false_eq_true, ↓reduceIte] at k5
        obtain ⟨pay, s6, h6, k6⟩ := bind_ok_elim k5
        have ⟨hU6, hsp6, _, _⟩ := haircutPayoutU64_ok_accUnchanged (by omega) hSpHi h6
        have hR6 := KernelRel1.of_accUnchanged hL hU6
        have hAfterPay : ∀ (s7 : SvmState), KernelRel1 d m p s6 s7 → s7.stackSp = s6.stackSp →
            (do
              subU64At m MktOff.totalPosPnl posPnl
              if (← loadU64 m MktOff.totalPosPnl) == 0 then storeU8 m MktOff.deficitMode 0
              pure 0) s7 = .ok r s' →
            KernelRel1 d m p s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
          intro s7 hR7 hSp7 h7
          obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim h7; have ⟨_, hs8⟩ := subU64At_ok_pure h8; subst s8
          have hR8 := (delta1_write_mkt_neutral hL s7 MktOff.totalPosPnl (s7.readU64 (m + MktOff.totalPosPnl) - posPnl)
            (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))).toRel1
            (by omega) rfl rfl rfl rfl
          obtain ⟨tp, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hs9⟩ := loadU64_ok_pure h9; subst s9
          dsimp only at k9
          split at k9
          · obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have hs10 := storeU8_ok_pure h10; subst s10
            cases k10
            have hR10 := (delta1_write_mkt_deficit hL (s7.writeU64 (m + MktOff.totalPosPnl) (s7.readU64 (m + MktOff.totalPosPnl) - posPnl)) 0).toRel1 (by omega) rfl rfl rfl rfl
            exact ⟨((hR6.trans hR7).trans hR8).trans hR10, by change s.stackSp.toNat - 8 ≤ s7.stackSp.toNat; rw [hSp7]; omega⟩
          · cases k9
            exact ⟨(hR6.trans hR7).trans hR8, by change s.stackSp.toNat - 8 ≤ s7.stackSp.toNat; rw [hSp7]; omega⟩
        by_cases hPos : pay > 0
        · simp only [hPos, ↓reduceIte] at k6
          obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k6
          obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1
          obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2
          obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3
          have ⟨hR7, hSp7⟩ := hPayFromR s6 a4 pay (by
            simp only [hPos, ↓reduceIte, Bind.bind, SolanaM.bind, ha1, ha2, ha3, ha4])
          exact hAfterPay a4 hR7 hSp7 ka4
        · simp only [hPos, ↓reduceIte] at k6
          exact hAfterPay s6 (KernelRel1.refl d m p s6) rfl k6
    · split at k3
      · -- Branch 2: `rPool >= totPnl && totPnl > 0`
        obtain ⟨pay, s6, h6, k6⟩ := bind_ok_elim k3
        have ⟨hU6, hsp6, _, _⟩ := haircutPayoutU64_ok_accUnchanged (by omega) hSpHi h6
        have hR6 := KernelRel1.of_accUnchanged hL hU6
        have hAfterPay : ∀ (s7 : SvmState), KernelRel1 d m p s6 s7 → s7.stackSp = s6.stackSp →
            (do subU64At m MktOff.totalPosPnl posPnl; pure 0) s7 = .ok r s' →
            KernelRel1 d m p s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
          intro s7 hR7 hSp7 h7
          obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim h7; have ⟨_, hs8⟩ := subU64At_ok_pure h8; subst s8
          cases k8
          have hR8 := (delta1_write_mkt_neutral hL s7 MktOff.totalPosPnl (s7.readU64 (m + MktOff.totalPosPnl) - posPnl)
            (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))).toRel1
            (by omega) rfl rfl rfl rfl
          exact ⟨(hR6.trans hR7).trans hR8, by change s.stackSp.toNat - 8 ≤ s7.stackSp.toNat; rw [hSp7]; omega⟩
        dsimp only at k6
        by_cases hPos : pay > 0
        · simp only [hPos, ↓reduceIte] at k6
          obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k6
          obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1
          obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2
          obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3
          have ⟨hR7, hSp7⟩ := hPayFromR s6 a4 pay (by
            simp only [hPos, ↓reduceIte, Bind.bind, SolanaM.bind, ha1, ha2, ha3, ha4])
          exact hAfterPay a4 hR7 hSp7 ka4
        · simp only [hPos, ↓reduceIte] at k6
          exact hAfterPay s6 (KernelRel1.refl d m p s6) rfl k6
      · -- Branch 3: optional `I_m`-fronted realization via `realizeFrontedPnl`
        obtain ⟨mfb, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU16_ok_pure h4; subst s4
        obtain ⟨rs, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
        obtain ⟨st, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, hs6⟩ := loadU8_ok_pure h6; subst s6
        obtain ⟨adlL, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := loadU64_ok_pure h7; subst s7
        obtain ⟨adlS, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hs8⟩ := loadU64_ok_pure h8; subst s8
        by_cases hFrontCond : (decide (mfb > 0) && decide (totPnl > 0) &&
            (rs == 0 || decide (curSlot < rs) || decide (curSlot - rs > RAMP_FRONT_COOLDOWN)) &&
            st == STATUS_ACTIVE && adlL == ADL_ONE && adlS == ADL_ONE) = true
        · simp only [hFrontCond, ↓reduceIte] at k8
          obtain ⟨ins, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hs9⟩ := loadU64_ok_pure h9; subst s9
          obtain ⟨fr, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := loadU64_ok_pure h10; subst s10
          obtain ⟨nav, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, _, _, hs11⟩ := checkedAdd64_ok_pure h11; subst s11
          have hFinish : ∀ (s12 : SvmState) (capIns : UInt64),
              AccMemUnchanged s s12 → s.stackSp.toNat - 8 ≤ s12.stackSp.toNat →
              Program.realizeFrontedPnl d m p posPnl rPool totPnl
                (if capIns > fr then (if capIns - fr < ins then capIns - fr else ins) else 0) s12 = .ok r s' →
              KernelRel1 d m p s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
            intro s12 capIns hU12 hsp12 hrf
            have hMfbPos : 0 < (s.readU16 (m + MktOff.maxFrontBps)).toNat := by
              have hA1 := (Bool.and_eq_true _ _).mp hFrontCond
              have hA2 := (Bool.and_eq_true _ _).mp hA1.1
              have hA3 := (Bool.and_eq_true _ _).mp hA2.1
              have hA4 := (Bool.and_eq_true _ _).mp hA3.1
              have hA5 := (Bool.and_eq_true _ _).mp hA4.1
              have hLt := of_decide_eq_true hA5.1
              have hEqMfb : mfb = s.readU16 (m + MktOff.maxFrontBps) := by
                have := loadU16_ok_pure h4; exact this.1
              rw [hEqMfb] at hLt
              exact UInt16.lt_iff_toNat_lt.mp hLt
            have hMfb12Ne : s12.readU16 (m + MktOff.maxFrontBps) ≠ 0 := by
              have hEq12 : s12.readU16 (m + MktOff.maxFrontBps) = s.readU16 (m + MktOff.maxFrontBps) :=
                (KernelRel1.of_accUnchanged hL hU12).mktInsPres.1
              intro hz; rw [hEq12] at hz; rw [hz] at hMfbPos; exact Nat.lt_irrefl 0 hMfbPos
            have ⟨hRrf, hSprf⟩ := compiled_realizeFrontedPnl_rel hL hMfb12Ne hrf
            exact ⟨(KernelRel1.of_accUnchanged hL hU12).trans hRrf, by rw [hSprf]; exact hsp12⟩
          by_cases hMfb : (mfb.toUInt64 == BPS_DEN) = true
          · simp only [hMfb, ↓reduceIte] at k11
            obtain ⟨ci, s12, h12, k12⟩ := bind_ok_elim k11; injection h12 with _ hs12; subst hs12
            exact hFinish s ci (AccMemUnchanged.refl _) (by omega) k12
          · simp only [hMfb, Bool.false_eq_true, ↓reduceIte] at k11
            obtain ⟨ci, s12, h12, k12⟩ := bind_ok_elim k11
            have ⟨hU12, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) hSpHi h12
            exact hFinish s12 ci hU12 (mulDiv64_stack_drop (by omega) h12) k12
        · simp only [hFrontCond, Bool.false_eq_true, ↓reduceIte] at k8
          injection k8 with _ hs'; subst hs'; exact ⟨KernelRel1.refl d m p s, by omega⟩

theorem compiled_settleAndRefreshLeg_rel {d m p slotIdx curSlot sf : UInt64}
    {forceH allowB : Bool} {s s' : SvmState}
    (hL : ValidLayout1 d m p) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hSpLo : 80 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.settleAndRefreshLeg d m p slotIdx curSlot forceH allowB s = .ok sf s') :
    KernelRel1 d m p s s' ∧ s.stackSp.toNat - 56 ≤ s'.stackSp.toNat := by
  unfold Program.settleAndRefreshLeg at h
  obtain ⟨side, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU8_ok_pure h1; subst s1
  obtain ⟨rawB, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  obtain ⟨pp0, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
  -- Tail after the `if side != SIDE_FLAT && rawB > 0` block:
  have hTail : ∀ (sA : SvmState) (ppA sfA : UInt64),
      KernelRel1 d m p s sA → s.stackSp.toNat - 8 ≤ sA.stackSp.toNat →
      (do
        let ppB ← Program.realizeWinnerPnl d m p ppA curSlot forceH
        storeU64 (Program.legPtrAt p slotIdx) LegOff.posPnl ppB
        Program.syncLegMargins m p slotIdx curSlot
        pure sfA) sA = .ok sf s' →
      KernelRel1 d m p s s' ∧ s.stackSp.toNat - 56 ≤ s'.stackSp.toNat := by
    intro sA ppA sfA hRA hspA hT
    obtain ⟨ppB, sB, hB, kB⟩ := bind_ok_elim hT
    have hSpAHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRA.stackLe hSpHi
    have ⟨hRB, hspB⟩ := compiled_realizeWinnerPnl_rel hL (by omega) hSpAHi hB
    have hSpBHi : sB.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRB.stackLe hSpAHi
    obtain ⟨_, sC, hC, kC⟩ := bind_ok_elim kB; have hsC := storeU64_ok_pure hC
    have hRC : KernelRel1 d m p sB sC := by
      rw [hsC]; exact (delta1_write_leg_u64 hL sB slotIdx LegOff.posPnl ppB hIdx (by decide)).toRel1 (by omega) rfl rfl rfl rfl
    have hSpCEq : sC.stackSp = sB.stackSp := by rw [hsC]; rfl
    obtain ⟨_, sD, hD, kD⟩ := bind_ok_elim kC
    have ⟨hRD, hspD⟩ := compiled_syncLegMargins_rel hL hIdx (by rw [hSpCEq]; omega) (by rw [hSpCEq]; exact hSpBHi) hD
    injection kD with _ hs'; subst hs'
    exact ⟨((hRA.trans hRB).trans hRC).trans hRD, by rw [hSpCEq] at hspD; omega⟩
  split at k3
  · obtain ⟨kSide, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
    obtain ⟨eK, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
    have hAfterK : ∀ (s6 : SvmState) (pp6 sf6 : UInt64),
        KernelRel1 d m p s s6 → s.stackSp.toNat - 8 ≤ s6.stackSp.toNat →
        (do
          storeU64 (Program.legPtrAt p slotIdx) LegOff.entryK kSide
          let ppB ← Program.realizeWinnerPnl d m p pp6 curSlot forceH
          storeU64 (Program.legPtrAt p slotIdx) LegOff.posPnl ppB
          Program.syncLegMargins m p slotIdx curSlot
          pure sf6) s6 = .ok sf s' →
        KernelRel1 d m p s s' ∧ s.stackSp.toNat - 56 ≤ s'.stackSp.toNat := by
      intro s6 pp6 sf6 hR6 hsp6 h6
      obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim h6; have hs7 := storeU64_ok_pure h7; subst s7
      have hR7 := (delta1_write_leg_u64 hL s6 slotIdx LegOff.entryK kSide hIdx (by decide)).toRel1 (by omega) rfl rfl rfl rfl
      exact hTail _ pp6 sf6 (hR6.trans hR7) hsp6 k7
    dsimp only at k5
    split at k5
    · -- Gain branch: `mulDiv64Sat` + `creditSatGain`
      obtain ⟨rg, s6, h6, k6⟩ := bind_ok_elim k5
      have ⟨hU6, hsp6⟩ : AccMemUnchanged s s6 ∧ s.stackSp.toNat - 8 ≤ s6.stackSp.toNat := by
        unfold Program.mulDiv64Sat at h6
        split at h6
        · cases h6; exact ⟨AccMemUnchanged.refl _, by omega⟩
        · exact ⟨(mulDiv64_ok_accUnchanged (by omega) hSpHi h6).1, mulDiv64_stack_drop (by omega) h6⟩
      obtain ⟨pp6, s7, h7, k7⟩ := bind_ok_elim k6
      have ⟨hD7, hsp7⟩ := compiled_creditSatGain_delta hL h7
      exact hAfterK s7 pp6 0 ((KernelRel1.of_accUnchanged hL hU6).trans (hD7.toRel1 (by omega) rfl rfl rfl rfl)) (by rw [hsp7]; exact hsp6) k7
    · split at k5
      · -- Loss branch: `mulDiv64CeilSat` + `settleFirewallLoss` + optional `lastRampSlot`
        obtain ⟨loss, s6, h6, k6⟩ := bind_ok_elim k5
        have ⟨hU6, hsp6⟩ : AccMemUnchanged s s6 ∧ s.stackSp.toNat - 8 ≤ s6.stackSp.toNat := by
          unfold Program.mulDiv64CeilSat at h6
          split at h6
          · cases h6; exact ⟨AccMemUnchanged.refl _, by omega⟩
          · obtain ⟨q0, s5a, h5a, k5a⟩ := bind_ok_elim h6
            have ⟨hUa, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) hSpHi h5a
            have hspa := mulDiv64_stack_drop (by omega) h5a
            split at k5a
            · cases k5a; exact ⟨hUa, hspa⟩
            · split at k5a
              · split at k5a <;> (cases k5a; exact ⟨hUa, hspa⟩)
              · split at k5a <;> (cases k5a; exact ⟨hUa, hspa⟩)
        obtain ⟨pf, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := loadU64_ok_pure h7; subst s7
        obtain ⟨pair, s8, h8, k8⟩ := bind_ok_elim k7
        have ⟨hR8, hsp8⟩ := compiled_settleFirewallLoss_rel hL hIdx h8
        obtain ⟨cf, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hs9⟩ := loadU64_ok_pure h9; subst s9
        have hR08 := (KernelRel1.of_accUnchanged hL hU6).trans hR8
        split at k9
        · obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have hs10 := storeU64_ok_pure h10; subst s10
          have hR10 := (delta1_write_mkt_neutral hL s8 MktOff.lastRampSlot curSlot
            (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))).toRel1
            (by omega) rfl rfl rfl rfl
          exact hAfterK _ pair.1 pair.2 (hR08.trans hR10) (by change s.stackSp.toNat - 8 ≤ s8.stackSp.toNat; rw [hsp8]; exact hsp6) k10
        · exact hAfterK s8 pair.1 pair.2 hR08 (by rw [hsp8]; exact hsp6) k9
      · exact hAfterK s pp0 0 (KernelRel1.refl d m p s) (by omega) k5
  · exact hTail s pp0 0 (KernelRel1.refl d m p s) (by omega) k3

/-! ### 3.8 `sweepResolvedDust` -/

theorem compiled_sweepResolvedDust_rel {d m p : Ptr} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (h : Program.sweepResolvedDust d m s = .ok () s') :
    KernelRel1 d m p s s' ∧ s'.stackSp = s.stackSp := by
  unfold Program.sweepResolvedDust at h
  obtain ⟨tp, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  split at k1
  · obtain ⟨dust, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hDustEq, hs2⟩ := loadU64_ok_pure h2; subst s2
    -- Step 2: optional orphan insurance sweep (when `status == STATUS_RESOLVED && totalInsShares == 0`)
    have hStep2 : ∀ (sA : SvmState), KernelRel1 d m p s sA → sA.stackSp = s.stackSp →
        (do
          if (← loadU8 m MktOff.status) == STATUS_RESOLVED then
            storeU64 m MktOff.insFronted 0
            if (← loadU64 m MktOff.totalInsShares) == 0 then
              let orphanIns ← loadU64 m MktOff.insurance
              if orphanIns > 0 then
                storeU64 m MktOff.insurance 0
                subU64At d DexOff.totalInsurance orphanIns
                addU64At d DexOff.totalSurplus orphanIns) sA = .ok () s' →
        KernelRel1 d m p s s' ∧ s'.stackSp = s.stackSp := by
      intro sA hRA hSpA hA
      obtain ⟨st, sB, hB, kB⟩ := bind_ok_elim hA; have ⟨_, hsB⟩ := loadU8_ok_pure hB; subst sB
      split at kB
      · obtain ⟨_, sC, hC, kC⟩ := bind_ok_elim kB; have hsC := storeU64_ok_pure hC
        have hRC : KernelRel1 d m p sA sC := by
          rw [hsC]; exact (delta1_write_mkt_neutral hL sA MktOff.insFronted 0
            (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))).toRel1
            (by omega) rfl rfl rfl rfl
        have hSpC : sC.stackSp = s.stackSp := by rw [hsC]; exact hSpA
        obtain ⟨tis, sD, hD, kD⟩ := bind_ok_elim kC; have ⟨hTisEq, hsD⟩ := loadU64_ok_pure hD; subst sD
        split at kD
        · rename_i hTisZero
          obtain ⟨oi, sE, hE, kE⟩ := bind_ok_elim kD; have ⟨hOiEq, hsE⟩ := loadU64_ok_pure hE; subst sE
          split at kE
          · obtain ⟨_, sF, hF, kF⟩ := bind_ok_elim kE; have hsF := storeU64_ok_pure hF; subst sF
            obtain ⟨_, sG, hG, kG⟩ := bind_ok_elim kF; have ⟨dG, spG⟩ := delta1_subU64_dex hL (Or.inr (Or.inl rfl)) hG
            have ⟨dH, spH⟩ := delta1_addU64_dex hL (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) kG
            have dF := delta1_write_mkt_acct hL sC MktOff.insurance 0 (Or.inl rfl)
            have hSh0 : sC.readU64 (m + MktOff.totalInsShares) = 0 := by
              rw [← hTisEq]; exact beq_iff_eq.mp hTisZero
            have hRF : KernelRel1 d m p sC s' :=
              ((dF.trans dG).trans dH).toRel1_withInsPres
                (by dsimp only [DexOff.totalCapital, DexOff.totalInsurance, DexOff.totalResidual, DexOff.totalSurplus, DexOff.totalRewards]; simp; omega)
                (by simp [show DexOff.totalInsurance ≠ DexOff.totalCapital by decide, show DexOff.totalSurplus ≠ DexOff.totalCapital by decide])
                (by rw [← hOiEq]; dsimp only [DexOff.totalInsurance, DexOff.totalSurplus, MktOff.insurance]; simp)
                (by simp [show DexOff.totalInsurance ≠ DexOff.totalResidual by decide, show DexOff.totalSurplus ≠ DexOff.totalResidual by decide, show MktOff.insurance ≠ MktOff.realizedPool by decide])
                (by simp [show DexOff.totalInsurance ≠ DexOff.totalRewards by decide, show DexOff.totalSurplus ≠ DexOff.totalRewards by decide, show MktOff.insurance ≠ MktOff.rewardAccrued by decide])
                (fun _ hPos => by rw [hSh0] at hPos; exact absurd hPos (Nat.lt_irrefl 0))
            exact ⟨(hRA.trans hRC).trans hRF, by rw [spH, spG]; exact hSpC⟩
          · cases kE; exact ⟨hRA.trans hRC, hSpC⟩
        · cases kD; exact ⟨hRA.trans hRC, hSpC⟩
      · cases kB; exact ⟨hRA, hSpA⟩
    -- Step 1: optional realizedPool dust sweep
    dsimp only at k2
    split at k2
    · obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := storeU64_ok_pure h3; subst s3
      obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨d4, sp4⟩ := delta1_subU64_dex hL (Or.inr (Or.inr (Or.inl rfl))) h4
      obtain ⟨tis, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
      have d3 := delta1_write_mkt_acct hL s MktOff.realizedPool 0 (Or.inr (Or.inl rfl))
      split at k5
      · obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨d6, sp6⟩ := delta1_addU64_mkt hL (Or.inl rfl) h6
        obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨d7, sp7⟩ := delta1_addU64_dex hL (Or.inr (Or.inl rfl)) h7
        have hR7 : KernelRel1 d m p s s7 :=
          (((d3.trans d4).trans d6).trans d7).toRel1
            (by dsimp only [DexOff.totalCapital, DexOff.totalInsurance, DexOff.totalResidual, DexOff.totalSurplus, DexOff.totalRewards]; simp; omega)
            (by simp [show DexOff.totalResidual ≠ DexOff.totalCapital by decide, show DexOff.totalInsurance ≠ DexOff.totalCapital by decide])
            (by simp [show DexOff.totalResidual ≠ DexOff.totalInsurance by decide, show MktOff.realizedPool ≠ MktOff.insurance by decide])
            (by rw [← hDustEq]; dsimp only [DexOff.totalInsurance, DexOff.totalResidual, MktOff.insurance, MktOff.realizedPool]; simp)
            (by simp [show DexOff.totalResidual ≠ DexOff.totalRewards by decide, show DexOff.totalInsurance ≠ DexOff.totalRewards by decide, show MktOff.realizedPool ≠ MktOff.rewardAccrued by decide, show MktOff.insurance ≠ MktOff.rewardAccrued by decide])
            (by simp [show MktOff.realizedPool ≠ MktOff.insurance by decide])
        exact hStep2 s7 hR7 (by rw [sp7, sp6, sp4]; rfl) k7
      · obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨d6, sp6⟩ := delta1_addU64_dex hL (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h6
        have hR6 : KernelRel1 d m p s s6 :=
          ((d3.trans d4).trans d6).toRel1
            (by dsimp only [DexOff.totalCapital, DexOff.totalInsurance, DexOff.totalResidual, DexOff.totalSurplus, DexOff.totalRewards]; simp; omega)
            (by simp [show DexOff.totalResidual ≠ DexOff.totalCapital by decide, show DexOff.totalSurplus ≠ DexOff.totalCapital by decide])
            (by simp [show DexOff.totalResidual ≠ DexOff.totalInsurance by decide, show DexOff.totalSurplus ≠ DexOff.totalInsurance by decide, show MktOff.realizedPool ≠ MktOff.insurance by decide])
            (by rw [← hDustEq]; dsimp only [DexOff.totalSurplus, DexOff.totalResidual, MktOff.realizedPool]; simp)
            (by simp [show DexOff.totalResidual ≠ DexOff.totalRewards by decide, show DexOff.totalSurplus ≠ DexOff.totalRewards by decide, show MktOff.realizedPool ≠ MktOff.rewardAccrued by decide])
            (by simp [show MktOff.realizedPool ≠ MktOff.insurance by decide])
        exact hStep2 s6 hR6 (by rw [sp6, sp4]; rfl) k6
    · exact hStep2 s (KernelRel1.refl d m p s) rfl k2
  · cases k1; exact ⟨KernelRel1.refl d m p s, rfl⟩

/-! ### 3.9 `applyExecSpread` (2-Portfolio Zero-Sum Capital Transfer!) -/

theorem compiled_applyExecSpread_rel {d m p1 p2 qty execP : UInt64} {clampS : Bool} {s s' : SvmState}
    (hL : ValidLayout2 d m p1 p2)
    (hSpLo : 24 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.applyExecSpread m p1 p2 qty execP clampS s = .ok () s') :
    KernelRel2 d m p1 p2 s s' ∧ s.stackSp.toNat - 16 ≤ s'.stackSp.toNat := by
  -- Helper: debit `spread` from `pA.capital`, credit `spread` to `pB.capital` → exact `KernelRel2`!
  have hXfer : ∀ (pA pB : Ptr) (s0 s1 : SvmState) (spread : UInt64),
      ValidLayout2 d m pA pB →
      (do
        let cA ← loadU64 pA PflOff.capital
        SolanaM.require (cA >= spread) PErr.insufficientFunds
        storeU64 pA PflOff.capital (cA - spread)
        addU64At pB PflOff.capital spread) s0 = .ok () s1 →
      KernelRel2 d m pA pB s0 s1 ∧ s1.stackSp = s0.stackSp := by
    intro pA pB s0 s1 spread hLab hx
    obtain ⟨cA, sa, ha, ka⟩ := bind_ok_elim hx; have ⟨hcA, hsa⟩ := loadU64_ok_pure ha; subst sa
    obtain ⟨_, sb, hb, kb⟩ := bind_ok_elim ka; have ⟨hGeB, hsb⟩ := require_ok_elim hb; subst sb
    obtain ⟨_, sc, hc, kc⟩ := bind_ok_elim kb; have hsc := storeU64_ok_pure hc; subst sc
    have ⟨hAddNw, hs1⟩ := addU64At_ok_pure kc; subst s1
    have hGe : spread.toNat ≤ cA.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB)
    have hSub := u64_sub_toNat_noWrap' cA spread hGe
    have dA := delta1_write_pfl_cap hLab.l1 s0 PflOff.capital (cA - spread) (Or.inl rfl)
    have ⟨dB, spB⟩ := delta1_addU64_pfl hLab.l2 (Or.inl rfl) kc
    -- `dA` only touches `pA`; `dB` only touches `pB` (`spansDisjoint pA pB`):
    have hPB_c : memEqRange (s0.writeU64 (pA + PflOff.capital) (cA - spread)).mem s0.mem pB PflOff.size :=
      fun a ha => dA.memOutside a (Nat.le_trans hLab.l2.pLo ha.1)
        (spansDisjoint_not_inSpan hLab.l2.dp.symm ha)
        (spansDisjoint_not_inSpan hLab.l2.mp.symm ha)
        (spansDisjoint_not_inSpan hLab.p12.symm ha)
    have hPA_1 : memEqRange ((s0.writeU64 (pA + PflOff.capital) (cA - spread)).writeU64 (pB + PflOff.capital)
        ((s0.writeU64 (pA + PflOff.capital) (cA - spread)).readU64 (pB + PflOff.capital) + spread)).mem
        (s0.writeU64 (pA + PflOff.capital) (cA - spread)).mem pA PflOff.size :=
      fun a ha => dB.memOutside a (Nat.le_trans hLab.l1.pLo ha.1)
        (spansDisjoint_not_inSpan hLab.l1.dp.symm ha)
        (spansDisjoint_not_inSpan hLab.l1.mp.symm ha)
        (spansDisjoint_not_inSpan hLab.p12 ha)
    have hCapA : pflCap ((s0.writeU64 (pA + PflOff.capital) (cA - spread)).writeU64 (pB + PflOff.capital)
        ((s0.writeU64 (pA + PflOff.capital) (cA - spread)).readU64 (pB + PflOff.capital) + spread)) pA =
        pflCap (s0.writeU64 (pA + PflOff.capital) (cA - spread)) pA := by
      unfold pflCap; rw [readU64_eq_of_memEqRange _ _ rfl rfl hPA_1 hLab.l1.pHi (by decide),
        readU64_eq_of_memEqRange _ _ rfl rfl hPA_1 hLab.l1.pHi (by decide)]
    have hCapB0 : pflCap (s0.writeU64 (pA + PflOff.capital) (cA - spread)) pB = pflCap s0 pB := by
      unfold pflCap; rw [readU64_eq_of_memEqRange _ _ rfl rfl hPB_c hLab.l2.pHi (by decide),
        readU64_eq_of_memEqRange _ _ rfl rfl hPB_c hLab.l2.pHi (by decide)]
    have hp976 : PflOff.size.toNat = 976 := rfl; have hp4 : (4 : UInt64).toNat = 4 := rfl
    have hp64 : (64 : UInt64).toNat = 64 := rfl; have hp24v : PflOff.dex.toNat = 24 := rfl
    have hp24A := u64_add_toNat_noWrap pA PflOff.dex (by have := hLab.l1.pHi; omega)
    have hp24B := u64_add_toNat_noWrap pB PflOff.dex (by have := hLab.l2.pHi; omega)
    have hPAm1 : PflMetaEq pA (s0.writeU64 (pA + PflOff.capital) (cA - spread)) _ :=
      pflMetaEq_of_mem hLab.l1.pHi (fun a ha => hPA_1 a (by rcases ha with h1 | h2 <;> (unfold inSpan at *; exact ⟨by omega, by omega⟩)))
    have hPBm0 : PflMetaEq pB s0 (s0.writeU64 (pA + PflOff.capital) (cA - spread)) :=
      pflMetaEq_of_mem hLab.l2.pHi (fun a ha => hPB_c a (by rcases ha with h1 | h2 <;> (unfold inSpan at *; exact ⟨by omega, by omega⟩)))
    refine ⟨⟨fun a ha hd hm hpA hpB => (dB.memOutside a ha hd hm hpB).trans (dA.memOutside a ha hd hm hpA),
      dA.dexMeta.trans dB.dexMeta, dA.mktMeta.trans dB.mktMeta,
      dA.pflMeta.trans hPAm1, hPBm0.trans dB.pflMeta,
      by unfold dexFiveSum
         have := dA.eqC; have := dA.eqI; have := dA.eqR; have := dA.eqS; have := dA.eqF
         have := dB.eqC; have := dB.eqI; have := dB.eqR; have := dB.eqS; have := dB.eqF; omega,
      by have := dA.eqC; have := dB.eqC; have := dA.eqPC; have := dB.eqPC; rw [← hcA, hSub] at *; omega,
      by have := dA.eqI; have := dB.eqI; have := dA.eqMI; have := dB.eqMI; omega,
      by have := dA.eqR; have := dB.eqR; have := dA.eqMR; have := dB.eqMR; omega,
      by have := dA.eqF; have := dB.eqF; have := dA.eqMF; have := dB.eqMF; omega,
      Nat.le_refl _, dB.cpiEq.trans dA.cpiEq,
      ⟨dB.mfbEq.trans dA.mfbEq, dB.shEq.trans dA.shEq, fun _ _ => by have := dA.eqMI; have := dB.eqMI; omega⟩⟩, rfl⟩
  unfold Program.applyExecSpread at h
  split at h
  · cases h; exact ⟨KernelRel2.refl d m p1 p2 s, by omega⟩
  · obtain ⟨mp, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    split at k1
    · cases k1; exact ⟨KernelRel2.refl d m p1 p2 s, by omega⟩
    · have hAfterClamp : ∀ (s2 : SvmState), AccMemUnchanged s s2 → s.stackSp.toNat - 8 ≤ s2.stackSp.toNat →
          (do
            let spread ← mulDiv64Ceil qty (if execP > mp then execP - mp else mp - execP) POS_SCALE
            if spread > 0 then
              if execP > mp then do
                let cL ← loadU64 p1 PflOff.capital
                SolanaM.require (cL >= spread) PErr.insufficientFunds
                storeU64 p1 PflOff.capital (cL - spread)
                addU64At p2 PflOff.capital spread
              else do
                let cS ← loadU64 p2 PflOff.capital
                SolanaM.require (cS >= spread) PErr.insufficientFunds
                storeU64 p2 PflOff.capital (cS - spread)
                addU64At p1 PflOff.capital spread) s2 = .ok () s' →
          KernelRel2 d m p1 p2 s s' ∧ s.stackSp.toNat - 16 ≤ s'.stackSp.toNat := by
        intro s2 hU2 hsp2 h2
        obtain ⟨sp, s3, h3, k3⟩ := bind_ok_elim h2
        have ⟨hU3, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans hU2.stackLe hSpHi) h3
        have hsp3 := mulDiv64Ceil_stack_drop (by omega) h3
        have hR03 := KernelRel2.of_accUnchanged hL (hU2.trans hU3)
        split at k3
        · split at k3
          · have ⟨hRx, hSpx⟩ := hXfer p1 p2 s3 s' sp hL k3
            exact ⟨hR03.trans hRx, by rw [hSpx]; omega⟩
          · have ⟨hRx, hSpx⟩ := hXfer p2 p1 s3 s' sp hL.swap k3
            exact ⟨hR03.trans hRx.swap, by rw [hSpx]; omega⟩
        · cases k3; exact ⟨hR03, by omega⟩
      dsimp only at k1
      split at k1
      · obtain ⟨mmb, s1a, h1a, k1a⟩ := bind_ok_elim k1; have ⟨_, hs1a⟩ := loadU64_ok_pure h1a; subst s1a
        obtain ⟨ms, s1b, h1b, k1b⟩ := bind_ok_elim k1a
        have ⟨hUb, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) hSpHi h1b
        have hspb := mulDiv64_stack_drop (by omega) h1b
        obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1b; have ⟨_, hs2⟩ := require_ok_elim h2; subst s2
        exact hAfterClamp s1b hUb hspb k2
      · exact hAfterClamp s (AccMemUnchanged.refl _) (by omega) k1

/-! ### 3.10 `creditTradeFee` (Requires ONLY `m.rewardBps ≤ BPS_DEN = 10000`!) -/

theorem compiled_creditTradeFee_delta {d m p totalFee : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (hRewBps : (s.readU64 (m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat)
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.creditTradeFee d m totalFee s = .ok () s') :
    ∃ (remFee rewFee : Nat) (toSurplus : Bool),
      remFee + rewFee = totalFee.toNat ∧
      AcctDelta1 d m p (-(totalFee.toNat : Int))
        (if toSurplus then 0 else (remFee : Int)) 0
        (if toSurplus then (remFee : Int) else 0) (rewFee : Int)
        0 (if toSurplus then 0 else (remFee : Int)) 0 (rewFee : Int) s s' ∧
      s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.creditTradeFee at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨d1, sp1⟩ := delta1_subU64_dex hL (Or.inl rfl) h1
  obtain ⟨rb, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hRbEq, hs2⟩ := loadU64_ok_pure h2; subst s2
  have hRbLe : rb.toNat ≤ BPS_DEN.toNat := by rw [hRbEq, d1.mktMeta.2.2.2]; exact hRewBps
  have hAfterRew : ∀ (s3 : SvmState) (rewFee : UInt64),
      AccMemUnchanged s1 s3 → s1.stackSp.toNat - 8 ≤ s3.stackSp.toNat → rewFee.toNat ≤ totalFee.toNat →
      (let remFee := totalFee - rewFee
       do
         if remFee > 0 then
           if (← loadU64 m MktOff.fundingCfg) != 0 then
             addU64At d DexOff.totalSurplus remFee
           else
             addU64At m MktOff.insurance remFee
             addU64At d DexOff.totalInsurance remFee
         if rewFee > 0 then
           addU64At m MktOff.rewardAccrued rewFee
           addU64At d DexOff.totalRewards rewFee) s3 = .ok () s' →
      ∃ (remF rewF : Nat) (toS : Bool),
        remF + rewF = totalFee.toNat ∧
        AcctDelta1 d m p (-(totalFee.toNat : Int))
          (if toS then 0 else (remF : Int)) 0
          (if toS then (remF : Int) else 0) (rewF : Int)
          0 (if toS then 0 else (remF : Int)) 0 (rewF : Int) s s' ∧
        s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
    intro s3 rewFee hU3 hsp3 hRfLe h3
    let remFee := totalFee - rewFee
    have hRemNat : remFee.toNat = totalFee.toNat - rewFee.toNat := u64_sub_toNat_noWrap' totalFee rewFee hRfLe
    have d03 := d1.trans (AcctDelta1.of_accUnchanged hL hU3)
    have hStepRew : ∀ (s4 : SvmState) (toS : Bool),
        AcctDelta1 d m p (-(totalFee.toNat : Int))
          (if toS then 0 else (remFee.toNat : Int)) 0
          (if toS then (remFee.toNat : Int) else 0) 0
          0 (if toS then 0 else (remFee.toNat : Int)) 0 0 s s4 →
        s3.stackSp = s4.stackSp →
        (if rewFee > 0 then do addU64At m MktOff.rewardAccrued rewFee; addU64At d DexOff.totalRewards rewFee
         else pure ()) s4 = .ok () s' →
        ∃ (remF rewF : Nat) (toS' : Bool),
          remF + rewF = totalFee.toNat ∧
          AcctDelta1 d m p (-(totalFee.toNat : Int))
            (if toS' then 0 else (remF : Int)) 0
            (if toS' then (remF : Int) else 0) (rewF : Int)
            0 (if toS' then 0 else (remF : Int)) 0 (rewF : Int) s s' ∧
          s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
      intro s4 toS d04 hsp4 h4
      by_cases hPos : rewFee > 0
      · simp only [hPos, ↓reduceIte] at h4
        obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim h4; have ⟨d5, sp5⟩ := delta1_addU64_mkt hL (Or.inr (Or.inr rfl)) h5
        have ⟨d6, sp6⟩ := delta1_addU64_dex hL (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) k5
        refine ⟨remFee.toNat, rewFee.toNat, toS, by omega, ((d04.trans d5).trans d6).congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          by rw [sp6, sp5, ← hsp4]; rw [sp1] at hsp3; omega⟩ <;>
          ((try dsimp only [DexOff.totalCapital, DexOff.totalInsurance, DexOff.totalResidual, DexOff.totalSurplus, DexOff.totalRewards,
            MktOff.insurance, MktOff.realizedPool, MktOff.rewardAccrued]); try simp; try omega)
      · simp only [hPos, ↓reduceIte] at h4; cases h4
        have hRf0 : rewFee.toNat = 0 := by
          have : ¬ (0 < rewFee.toNat) := fun h1 => hPos (UInt64.lt_iff_toNat_lt.mpr h1); omega
        exact ⟨remFee.toNat, 0, toS, by omega, d04, by rw [← hsp4]; rw [sp1] at hsp3; omega⟩
    have hH3 : (do
        if remFee > 0 then
          if (← loadU64 m MktOff.fundingCfg) != 0 then
            addU64At d DexOff.totalSurplus remFee
          else
            addU64At m MktOff.insurance remFee
            addU64At d DexOff.totalInsurance remFee
        if rewFee > 0 then
          addU64At m MktOff.rewardAccrued rewFee
          addU64At d DexOff.totalRewards rewFee) s3 = .ok () s' := h3
    by_cases hRemPos : remFee > 0
    · simp only [hRemPos, ↓reduceIte] at hH3
      obtain ⟨fc, s3a, h3a, k3a⟩ := bind_ok_elim hH3; have ⟨_, hs3a⟩ := loadU64_ok_pure h3a; subst s3a
      split at k3a
      · obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3a; have ⟨d4, sp4⟩ := delta1_addU64_dex hL (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h4
        refine hStepRew s4 true ((d03.trans d4).congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) sp4.symm k4 <;>
          ((try dsimp only [DexOff.totalCapital, DexOff.totalInsurance, DexOff.totalResidual, DexOff.totalSurplus, DexOff.totalRewards,
            MktOff.insurance, MktOff.realizedPool, MktOff.rewardAccrued]); try simp; try omega)
      · obtain ⟨_, s3b, h3b, k3b⟩ := bind_ok_elim k3a; have ⟨d3b, sp3b⟩ := delta1_addU64_mkt hL (Or.inl rfl) h3b
        obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3b; have ⟨d4, sp4⟩ := delta1_addU64_dex hL (Or.inr (Or.inl rfl)) h4
        refine hStepRew s4 false (((d03.trans d3b).trans d4).congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by rw [sp4, sp3b]) k4 <;>
          ((try dsimp only [DexOff.totalCapital, DexOff.totalInsurance, DexOff.totalResidual, DexOff.totalSurplus, DexOff.totalRewards,
            MktOff.insurance, MktOff.realizedPool, MktOff.rewardAccrued]); try simp; try omega)
    · simp only [hRemPos, ↓reduceIte] at hH3
      have hRem0 : remFee.toNat = 0 := by
        have : ¬ (0 < remFee.toNat) := fun h1 => hRemPos (UInt64.lt_iff_toNat_lt.mpr h1); omega
      refine hStepRew s3 true (d03.congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) rfl hH3 <;>
        ((try dsimp only [DexOff.totalCapital, DexOff.totalInsurance, DexOff.totalResidual, DexOff.totalSurplus, DexOff.totalRewards,
          MktOff.insurance, MktOff.realizedPool, MktOff.rewardAccrued]); try simp; try omega)
  dsimp only at k2
  split at k2
  · obtain ⟨rf, s3, h3, k3⟩ := bind_ok_elim k2; cases h3
    exact hAfterRew s1 0 (AccMemUnchanged.refl _) (by omega) (Nat.zero_le _) k3
  · obtain ⟨rf, s3, h3, k3⟩ := bind_ok_elim k2
    have ⟨hU3, hDenPos, hRfVal⟩ := mulDiv64_ok_accUnchanged (by rw [sp1]; omega) (by rw [sp1]; exact hSpHi) h3
    have hsp3 := mulDiv64_stack_drop (by rw [sp1]; omega) h3
    have hRfLe : rf.toNat ≤ totalFee.toNat := by
      rw [hRfVal]
      exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left totalFee.toNat hRbLe))
        (by rw [Nat.mul_div_cancel _ hDenPos]; exact Nat.le_refl _)
    exact hAfterRew s3 rf hU3 hsp3 hRfLe k3

/-- 2-portfolio fee debit helper (used in `tradeCore` mode 0: debit `fee` from `p1.capital`,
    debit `fee` from `p2.capital`, call `creditTradeFee d m (fee + fee)` → exact `KernelRel2`!). -/
theorem compiled_debitFee2_and_credit_rel {d m p1 p2 fee : UInt64} {s s' : SvmState}
    (hL : ValidLayout2 d m p1 p2)
    (hRewBps : (s.readU64 (m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat)
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      let c1 ← loadU64 p1 PflOff.capital
      let c2 ← loadU64 p2 PflOff.capital
      SolanaM.require (c1 >= fee && c2 >= fee) PErr.insufficientFunds
      storeU64 p1 PflOff.capital (c1 - fee)
      storeU64 p2 PflOff.capital (c2 - fee)
      Program.creditTradeFee d m (← checkedAdd64 fee fee)) s = .ok () s') :
    KernelRel2 d m p1 p2 s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  obtain ⟨c1, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hc1, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨c2, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hc2, hs2⟩ := loadU64_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hReq, hs3⟩ := require_ok_elim h3; subst s3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq
  have hGe1 : fee.toNat ≤ c1.toNat := UInt64.le_iff_toNat_le.mp hReq.1
  have hGe2 : fee.toNat ≤ c2.toNat := UInt64.le_iff_toNat_le.mp hReq.2
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := storeU64_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := storeU64_ok_pure h5; subst s5
  obtain ⟨tf, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨htfEq, htfNw, htfNat, hs6⟩ := checkedAdd64_ok_pure h6; subst s6
  have d4 := delta1_write_pfl_cap hL.l1 s PflOff.capital (c1 - fee) (Or.inl rfl)
  have d5 := delta1_write_pfl_cap hL.l2 (s.writeU64 (p1 + PflOff.capital) (c1 - fee)) PflOff.capital (c2 - fee) (Or.inl rfl)
  have hRb5 : ((s.writeU64 (p1 + PflOff.capital) (c1 - fee) |>.writeU64 (p2 + PflOff.capital) (c2 - fee)).readU64 (m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
    rw [d5.mktMeta.2.2.2, d4.mktMeta.2.2.2]; exact hRewBps
  have ⟨remF, rewF, toS, hSumF, d6, hsp6⟩ := compiled_creditTradeFee_delta hL.l1 hRb5 hSpLo hSpHi k6
  have hSub1 := u64_sub_toNat_noWrap' c1 fee hGe1
  have hSub2 := u64_sub_toNat_noWrap' c2 fee hGe2
  -- Track `p2` across `d4` and `d6`, and `p1` across `d5`:
  let s4 := s.writeU64 (p1 + PflOff.capital) (c1 - fee)
  let s5 := s4.writeU64 (p2 + PflOff.capital) (c2 - fee)
  have hP2_4 : memEqRange s4.mem s.mem p2 PflOff.size := fun a ha =>
    d4.memOutside a (Nat.le_trans hL.l2.pLo ha.1)
      (spansDisjoint_not_inSpan hL.l2.dp.symm ha)
      (spansDisjoint_not_inSpan hL.l2.mp.symm ha)
      (spansDisjoint_not_inSpan hL.p12.symm ha)
  have hP1_5 : memEqRange s5.mem s4.mem p1 PflOff.size := fun a ha =>
    d5.memOutside a (Nat.le_trans hL.l1.pLo ha.1)
      (spansDisjoint_not_inSpan hL.l1.dp.symm ha)
      (spansDisjoint_not_inSpan hL.l1.mp.symm ha)
      (spansDisjoint_not_inSpan hL.p12 ha)
  have hP2_6 : memEqRange s'.mem s5.mem p2 PflOff.size := fun a ha =>
    d6.memOutside a (Nat.le_trans hL.l2.pLo ha.1)
      (spansDisjoint_not_inSpan hL.l2.dp.symm ha)
      (spansDisjoint_not_inSpan hL.l2.mp.symm ha)
      (spansDisjoint_not_inSpan hL.p12.symm ha)
  have hC2_4 : s4.readU64 (p2 + PflOff.capital) = c2 := by
    rw [readU64_eq_of_memEqRange s4 s rfl rfl hP2_4 hL.l2.pHi (by decide), ← hc2]
  have hCap2_4 : pflCap s4 p2 = pflCap s p2 := by
    unfold pflCap; rw [readU64_eq_of_memEqRange s4 s rfl rfl hP2_4 hL.l2.pHi (by decide),
      readU64_eq_of_memEqRange s4 s rfl rfl hP2_4 hL.l2.pHi (by decide)]
  have hCap1_5 : pflCap s5 p1 = pflCap s4 p1 := by
    unfold pflCap; rw [readU64_eq_of_memEqRange s5 s4 rfl rfl hP1_5 hL.l1.pHi (by decide),
      readU64_eq_of_memEqRange s5 s4 rfl rfl hP1_5 hL.l1.pHi (by decide)]
  have hCap2_6 : pflCap s' p2 = pflCap s5 p2 := by
    unfold pflCap; rw [readU64_eq_of_memEqRange s' s5 rfl rfl hP2_6 hL.l2.pHi (by decide),
      readU64_eq_of_memEqRange s' s5 rfl rfl hP2_6 hL.l2.pHi (by decide)]
  have hp976 : PflOff.size.toNat = 976 := rfl; have hp4 : (4 : UInt64).toNat = 4 := rfl
  have hp64 : (64 : UInt64).toNat = 64 := rfl; have hp24v : PflOff.dex.toNat = 24 := rfl
  have hp24_1 := u64_add_toNat_noWrap p1 PflOff.dex (by have := hL.l1.pHi; omega)
  have hp24_2 := u64_add_toNat_noWrap p2 PflOff.dex (by have := hL.l2.pHi; omega)
  have hPM1_5 : PflMetaEq p1 s4 s5 := pflMetaEq_of_mem hL.l1.pHi (fun a ha => hP1_5 a (by rcases ha with h1 | h2 <;> (unfold inSpan at *; exact ⟨by omega, by omega⟩)))
  have hPM2_4 : PflMetaEq p2 s s4 := pflMetaEq_of_mem hL.l2.pHi (fun a ha => hP2_4 a (by rcases ha with h1 | h2 <;> (unfold inSpan at *; exact ⟨by omega, by omega⟩)))
  have hPM2_6 : PflMetaEq p2 s5 s' := pflMetaEq_of_mem hL.l2.pHi (fun a ha => hP2_6 a (by rcases ha with h1 | h2 <;> (unfold inSpan at *; exact ⟨by omega, by omega⟩)))
  refine ⟨⟨fun a ha hd hm hp1 hp2 => (d6.memOutside a ha hd hm hp1).trans ((d5.memOutside a ha hd hm hp2).trans (d4.memOutside a ha hd hm hp1)),
    (d4.dexMeta.trans d5.dexMeta).trans d6.dexMeta,
    (d4.mktMeta.trans d5.mktMeta).trans d6.mktMeta,
    (d4.pflMeta.trans hPM1_5).trans d6.pflMeta,
    (hPM2_4.trans d5.pflMeta).trans hPM2_6,
    by unfold dexFiveSum
       have := d4.eqC; have := d4.eqI; have := d4.eqR; have := d4.eqS; have := d4.eqF
       have := d5.eqC; have := d5.eqI; have := d5.eqR; have := d5.eqS; have := d5.eqF
       have := d6.eqC; have := d6.eqI; have := d6.eqR; have := d6.eqS; have := d6.eqF
       cases toS <;> (simp only [↓reduceIte, Bool.false_eq_true] at *; omega),
    by have := d4.eqC; have := d5.eqC; have := d6.eqC
       have := d4.eqPC; have := d5.eqPC; have := d6.eqPC
       dsimp only [s4, s5] at hCap1_5 hCap2_4 hCap2_6 hC2_4
       rw [← hc1, hSub1] at *; rw [hC2_4, hSub2] at *; omega,
    by have := d4.eqI; have := d5.eqI; have := d6.eqI; have := d4.eqMI; have := d5.eqMI; have := d6.eqMI; omega,
    by have := d4.eqR; have := d5.eqR; have := d6.eqR; have := d4.eqMR; have := d5.eqMR; have := d6.eqMR; omega,
    by have := d4.eqF; have := d5.eqF; have := d6.eqF; have := d4.eqMF; have := d5.eqMF; have := d6.eqMF; omega,
    d6.stackLe, d6.cpiEq.trans (d5.cpiEq.trans d4.cpiEq),
    ⟨d6.mfbEq.trans (d5.mfbEq.trans d4.mfbEq), d6.shEq.trans (d5.shEq.trans d4.shEq),
     fun _ _ => by have := d4.eqMI; have := d5.eqMI; have := d6.eqMI; cases toS <;> (simp only [↓reduceIte, Bool.false_eq_true] at *; omega)⟩⟩, hsp6⟩

/-- 1-portfolio fee debit helper (used in `tradeCore` modes 2 & 3: debit `fee` from `p.capital`,
    call `creditTradeFee d m fee` → exact `KernelRel1`!). -/
theorem compiled_debitFee1_and_credit_rel {d m p fee : UInt64} {s s' : SvmState}
    (hL : ValidLayout1 d m p)
    (hRewBps : (s.readU64 (m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat)
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      let cB ← loadU64 p PflOff.capital
      SolanaM.require (cB >= fee) PErr.insufficientFunds
      storeU64 p PflOff.capital (cB - fee)
      Program.creditTradeFee d m fee) s = .ok () s') :
    KernelRel1 d m p s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  obtain ⟨cB, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hcB, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hGeB, hs2⟩ := require_ok_elim h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := storeU64_ok_pure h3; subst s3
  have hGe : fee.toNat ≤ cB.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB)
  have hSub := u64_sub_toNat_noWrap' cB fee hGe
  have d3 := delta1_write_pfl_cap hL s PflOff.capital (cB - fee) (Or.inl rfl)
  have hRb3 : ((s.writeU64 (p + PflOff.capital) (cB - fee)).readU64 (m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
    rw [d3.mktMeta.2.2.2]; exact hRewBps
  have ⟨remF, rewF, toS, hSumF, d4, hsp4⟩ := compiled_creditTradeFee_delta hL hRb3 hSpLo hSpHi k3
  refine ⟨(d3.trans d4).toRel1 ?_ ?_ ?_ ?_ ?_, hsp4⟩
  · cases toS <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)
  · rw [← hcB, hSub]; omega
  · omega
  · omega
  · omega

/-! ### 3.11 `tradeCore` (ALL 4 MODES `0, 1, 2, 3`, 100% COMPILED!) -/

set_option maxHeartbeats 600000 in
theorem compiled_tradeCore_rel {d m fL fS argsPtr : Ptr} {s s' : SvmState}
    (hL : ValidLayout2 d m fL fS)
    (hRewBps : (s.readU64 (m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat)
    (hSpLo : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.tradeCore d m fL fS argsPtr s = .ok () s') :
    KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
  unfold Program.tradeCore at h
  obtain ⟨mktK, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨mode, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
  obtain ⟨awc, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU8_ok_pure h3; subst s3
  obtain ⟨qty, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
  obtain ⟨execP, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
  obtain ⟨fCtx, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, hs6⟩ := loadU64_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := require_ok_elim h7; subst s7
  obtain ⟨st, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hs8⟩ := loadU8_ok_pure h8; subst s8
  obtain ⟨curSl, s9, h9, k9⟩ := bind_ok_elim k8
  have ⟨hU9, _⟩ := getClockSlot_ok_accUnchanged (by omega) hSpHi h9
  have hsp9 : s.stackSp.toNat - 40 ≤ s9.stackSp.toNat := by
    unfold getClockSlot at h9
    obtain ⟨buf, sa, ha, ka⟩ := bind_ok_elim h9
    unfold stackAlloc rawStackAlloc at ha; dsimp only at ha; cases ha
    obtain ⟨rc, sb, hb, kb⟩ := bind_ok_elim ka
    obtain ⟨_, sc, hc, kc⟩ := bind_ok_elim kb; have ⟨hrc, hsc⟩ := require_ok_elim hc; subst sc
    have ⟨_, hs9⟩ := loadU64_ok_pure kc; subst s9
    have h40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
    have hsub := u64_sub_toNat_noWrap' s.stackSp ((40 + 7) &&& 18446744073709551608) (by omega)
    unfold sysGetClock at hb
    by_cases hb0 : (s.stackSp - ((40 + 7) &&& 18446744073709551608) == 0) = true
    · simp only [hb0, ↓reduceIte] at hb; cases hb; simp at hrc
    · have hb0f := Bool.eq_false_iff.mpr hb0
      simp only [hb0f, Bool.false_eq_true, ↓reduceIte] at hb; cases hb
      change s.stackSp.toNat - 40 ≤ (s.stackSp - _).toNat; rw [hsub, h40]; omega
  obtain ⟨mid, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := loadU64_ok_pure h10; subst s10
  have hR09 := KernelRel2.of_accUnchanged hL hU9
  -- Trailing `log64` at line 1667 preserves all memory & stackSp:
  have hFinish : ∀ (sEnd : SvmState), KernelRel2 d m fL fS s sEnd → s.stackSp.toNat - 768 ≤ sEnd.stackSp.toNat →
      (do log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) sEnd = .ok () s' →
      KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
    intro sEnd hREnd hspEnd hLog
    obtain ⟨mp, sL1, hL1, kL1⟩ := bind_ok_elim hLog; have ⟨_, hsL1⟩ := loadU64_ok_pure hL1; subst sL1
    have hLg := log64_ok_pure kL1
    have hULg : AccMemUnchanged sEnd s' := ⟨fun a _ => by rw [hLg.1], by rw [hLg.2.1]; exact Nat.le_refl _, hLg.2.2.2⟩
    exact ⟨hREnd.trans (KernelRel2.of_accUnchanged hL hULg), by rw [hLg.2.1]; exact hspEnd⟩
  let hDerive (oi rb : UInt64) (sA : SvmState) (off : UInt64) (sB : SvmState)
      (h1 : off.toNat + 8 ≤ MktOff.size.toNat) (h2 : 48 ≤ off.toNat)
      (h3 : off.toNat + 8 ≤ 216 ∨ 224 ≤ off.toNat) (h4 : off.toNat + 8 ≤ 224 ∨ 232 ≤ off.toNat)
      (h5 : off.toNat + 8 ≤ 352 ∨ 360 ≤ off.toNat) (h6 : off.toNat + 8 ≤ 360 ∨ 368 ≤ off.toNat)
      (hspLoA : 8 ≤ sA.stackSp.toNat) (hspHiA : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (hd : (do storeU64 m off (← Program.deriveAdlU64 oi rb)) sA = .ok () sB)
      (h7 : off.toNat + 8 ≤ 248 ∨ 256 ≤ off.toNat := by decide) :
      KernelRel2 d m fL fS sA sB ∧ sA.stackSp.toNat - 8 ≤ sB.stackSp.toNat := by
    obtain ⟨v, sA1, hA1, kA1⟩ := bind_ok_elim hd
    have ⟨hUA1, hspA1⟩ := deriveAdlU64_ok_accUnchanged hspLoA hspHiA hA1
    have hsB := storeU64_ok_pure kA1; subst sB
    have hR1 := KernelRel2.of_accUnchanged hL hUA1
    have hR2 := ((delta1_write_mkt_neutral hL.l1 sA1 off v h1 h2 h3 h4 h5 h6 h7).toRel1 (by omega) rfl rfl rfl rfl).liftLeft hL
    exact ⟨hR1.trans hR2, hspA1⟩
  let hMktWr (sA : SvmState) (off v : UInt64)
      (h1 : off.toNat + 8 ≤ MktOff.size.toNat) (h2 : 48 ≤ off.toNat)
      (h3 : off.toNat + 8 ≤ 216 ∨ 224 ≤ off.toNat) (h4 : off.toNat + 8 ≤ 224 ∨ 232 ≤ off.toNat)
      (h5 : off.toNat + 8 ≤ 352 ∨ 360 ≤ off.toNat) (h6 : off.toNat + 8 ≤ 360 ∨ 368 ≤ off.toNat)
      (h7 : off.toNat + 8 ≤ 248 ∨ 256 ≤ off.toNat := by decide) :
      KernelRel2 d m fL fS sA (sA.writeU64 (m + off) v) :=
    ((delta1_write_mkt_neutral hL.l1 sA off v h1 h2 h3 h4 h5 h6 h7).toRel1 (by omega) rfl rfl rfl rfl).liftLeft hL
  by_cases hm0 : (mode == 0) = true
  · simp only [hm0, ↓reduceIte] at k10
    -- ===== MODE 0: OPEN / INCREASE =====
    obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k10; have ⟨_, hsa1⟩ := require_ok_elim ha1; subst a1
    obtain ⟨dm, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨_, hsa2⟩ := loadU8_ok_pure ha2; subst a2
    obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨_, hsa3⟩ := require_ok_elim ha3; subst a3
    obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; rw [checkOracleFresh_ok_pure ha4] at ka4
    obtain ⟨slotL, a5, ha5, ka5⟩ := bind_ok_elim ka4
    have ⟨hR5, hIdxL, hsp5⟩ := compiled_findOrAllocLegSlot_rel hL.l1 ha5
    obtain ⟨slotS, a6, ha6, ka6⟩ := bind_ok_elim ka5
    have ⟨hR6, hIdxS, hsp6⟩ := compiled_findOrAllocLegSlot_rel hL.l2 ha6
    obtain ⟨sL, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨_, hsa7⟩ := loadU8_ok_pure ha7; subst a7
    obtain ⟨sS, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨_, hsa8⟩ := loadU8_ok_pure ha8; subst a8
    obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨_, hsa9⟩ := require_ok_elim ha9; subst a9
    obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨_, hsa10⟩ := require_ok_elim ha10; subst a10
    have hR06 := (hR09.trans (hR5.liftLeft hL)).trans (hR6.liftRight hL)
    have hspA6 : s.stackSp.toNat - 40 ≤ a6.stackSp.toNat := by rw [hsp6, hsp5]; exact hsp9
    obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10
    have ⟨hR11, hsp11⟩ := compiled_settleAndRefreshLeg_rel hL.l1 hIdxL (by omega) (Nat.le_trans hR06.stackLe hSpHi) ha11
    obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11
    have ⟨hR12, hsp12⟩ := compiled_settleAndRefreshLeg_rel hL.l2 hIdxS (by omega) (Nat.le_trans (hR06.trans (hR11.liftLeft hL)).stackLe hSpHi) ha12
    have hR012 := (hR06.trans (hR11.liftLeft hL)).trans (hR12.liftRight hL)
    obtain ⟨_, a13, ha13, ka13⟩ := bind_ok_elim ka12
    have ⟨hR13, hsp13⟩ := compiled_applyExecSpread_rel hL (by omega) (Nat.le_trans hR012.stackLe hSpHi) ha13
    have hR013 := hR012.trans hR13
    obtain ⟨oiL, b1, hb1, kb1⟩ := bind_ok_elim ka13; have ⟨_, hsb1⟩ := loadU64_ok_pure hb1; subst b1
    obtain ⟨oiS, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := loadU64_ok_pure hb2; subst b2
    obtain ⟨rL, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU64_ok_pure hb3; subst b3
    obtain ⟨rS, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, hsb4⟩ := loadU64_ok_pure hb4; subst b4
    obtain ⟨mOi, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨_, hsb5⟩ := loadU64_ok_pure hb5; subst b5
    obtain ⟨oiL', b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, _, _, hsb6⟩ := checkedAdd64_ok_pure hb6; subst b6
    obtain ⟨oiS', b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, _, _, hsb7⟩ := checkedAdd64_ok_pure hb7; subst b7
    obtain ⟨_, b8, hb8, kb8⟩ := bind_ok_elim kb7; have ⟨_, hsb8⟩ := require_ok_elim hb8; subst b8
    obtain ⟨mp, b9, hb9, kb9⟩ := bind_ok_elim kb8; have ⟨_, hsb9⟩ := loadU64_ok_pure hb9; subst b9
    obtain ⟨oNot, b10, hb10, kb10⟩ := bind_ok_elim kb9
    have ⟨hUb10, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans hR013.stackLe hSpHi) hb10
    have hspb10 := mulDiv64Ceil_stack_drop (by omega) hb10
    obtain ⟨_, b11, hb11, kb11⟩ := bind_ok_elim kb10; have ⟨_, hsb11⟩ := require_ok_elim hb11; subst b11
    obtain ⟨raL, b12, hb12, kb12⟩ := bind_ok_elim kb11
    have ⟨hUb12, hspb12⟩ := postAdlRawAddU64_ok_accUnchanged (by omega) (Nat.le_trans (hR013.trans (KernelRel2.of_accUnchanged hL hUb10)).stackLe hSpHi) hb12
    obtain ⟨raS, b13, hb13, kb13⟩ := bind_ok_elim kb12
    have ⟨hUb13, hspb13⟩ := postAdlRawAddU64_ok_accUnchanged (by omega) (Nat.le_trans ((hR013.trans (KernelRel2.of_accUnchanged hL hUb10)).trans (KernelRel2.of_accUnchanged hL hUb12)).stackLe hSpHi) hb13
    obtain ⟨rL', b14, hb14, kb14⟩ := bind_ok_elim kb13; have ⟨_, _, _, hsb14⟩ := checkedAdd64_ok_pure hb14; subst b14
    obtain ⟨rS', b15, hb15, kb15⟩ := bind_ok_elim kb14; have ⟨_, _, _, hsb15⟩ := checkedAdd64_ok_pure hb15; subst b15
    obtain ⟨_, b16, hb16, kb16⟩ := bind_ok_elim kb15; have ⟨_, hsb16⟩ := require_ok_elim hb16; subst b16
    obtain ⟨tfb, b17, hb17, kb17⟩ := bind_ok_elim kb16; have ⟨_, hsb17⟩ := loadU64_ok_pure hb17; subst b17
    obtain ⟨fee, b18, hb18, kb18⟩ := bind_ok_elim kb17
    have ⟨hUb18, hspb18⟩ : AccMemUnchanged b13 b18 ∧ b13.stackSp.toNat - 16 ≤ b18.stackSp.toNat := by
      unfold Program.computeMarginReq at hb18
      split at hb18
      · cases hb18; exact ⟨AccMemUnchanged.refl _, by omega⟩
      · obtain ⟨nt, c1, hc1, kc1⟩ := bind_ok_elim hb18
        have ⟨hUc1, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans (((hR013.trans (KernelRel2.of_accUnchanged hL hUb10)).trans (KernelRel2.of_accUnchanged hL hUb12)).trans (KernelRel2.of_accUnchanged hL hUb13)).stackLe hSpHi) hc1
        have hspc1 := mulDiv64Ceil_stack_drop (by omega) hc1
        have ⟨hUc2, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans ((((hR013.trans (KernelRel2.of_accUnchanged hL hUb10)).trans (KernelRel2.of_accUnchanged hL hUb12)).trans (KernelRel2.of_accUnchanged hL hUb13)).trans (KernelRel2.of_accUnchanged hL hUc1)).stackLe hSpHi) kc1
        have hspc2 := mulDiv64Ceil_stack_drop (by omega) kc1
        exact ⟨hUc1.trans hUc2, by omega⟩
    have hR0b18 := hR013.trans (KernelRel2.of_accUnchanged hL (((hUb10.trans hUb12).trans hUb13).trans hUb18))
    have hSpA11 : s.stackSp.toNat - 96 ≤ a11.stackSp.toNat := stack_sub_trans hspA6 hsp11
    have hSpA12 : s.stackSp.toNat - 152 ≤ a12.stackSp.toNat := stack_sub_trans hSpA11 hsp12
    have hSpA13 : s.stackSp.toNat - 168 ≤ a13.stackSp.toNat := stack_sub_trans hSpA12 hsp13
    have hSpB10 : s.stackSp.toNat - 176 ≤ b10.stackSp.toNat := stack_sub_trans hSpA13 hspb10
    have hSpB12 : s.stackSp.toNat - 184 ≤ b12.stackSp.toNat := stack_sub_trans hSpB10 hspb12
    have hSpB13 : s.stackSp.toNat - 192 ≤ b13.stackSp.toNat := stack_sub_trans hSpB12 hspb13
    have hSpB18 : s.stackSp.toNat - 208 ≤ b18.stackSp.toNat := stack_sub_trans hSpB13 hspb18
    -- After optional fee + EWMA block:
    have hAfterFee : ∀ (c0 : SvmState), KernelRel2 d m fL fS s c0 → s.stackSp.toNat - 248 ≤ c0.stackSp.toNat →
        (do
          if sL == SIDE_FLAT then
            storeU8 (Program.legPtrAt fL slotL) LegOff.side SIDE_LONG
            storeU64 (Program.legPtrAt fL slotL) LegOff.entryK (← loadU64 m MktOff.kLong)
            addU64At m MktOff.activeLegs 1
          if sS == SIDE_FLAT then
            storeU8 (Program.legPtrAt fS slotS) LegOff.side SIDE_SHORT
            storeU64 (Program.legPtrAt fS slotS) LegOff.entryK (← loadU64 m MktOff.kShort)
            addU64At m MktOff.activeLegs 1
          addU64At (Program.legPtrAt fL slotL) LegOff.rawBasis raL
          addU64At (Program.legPtrAt fS slotS) LegOff.rawBasis raS
          storeU64 m MktOff.oiLong oiL'
          storeU64 m MktOff.oiShort oiS'
          storeU64 m MktOff.rawBasisLong rL'
          storeU64 m MktOff.rawBasisShort rS'
          storeU64 m MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
          storeU64 m MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
          Program.syncLegMargins m fL slotL curSl
          Program.syncLegMargins m fS slotS curSl
          Program.requirePortfolioIm fL fCtx curSl
          Program.requirePortfolioIm fS fCtx curSl
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) c0 = .ok () s' →
        KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
      intro c0 hRc0 hspc0 hc0
      have hAfterFlatL : ∀ (c1 : SvmState), KernelRel2 d m fL fS s c1 → s.stackSp.toNat - 248 ≤ c1.stackSp.toNat →
          (do
            if sS == SIDE_FLAT then
              storeU8 (Program.legPtrAt fS slotS) LegOff.side SIDE_SHORT
              storeU64 (Program.legPtrAt fS slotS) LegOff.entryK (← loadU64 m MktOff.kShort)
              addU64At m MktOff.activeLegs 1
            addU64At (Program.legPtrAt fL slotL) LegOff.rawBasis raL
            addU64At (Program.legPtrAt fS slotS) LegOff.rawBasis raS
            storeU64 m MktOff.oiLong oiL'
            storeU64 m MktOff.oiShort oiS'
            storeU64 m MktOff.rawBasisLong rL'
            storeU64 m MktOff.rawBasisShort rS'
            storeU64 m MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
            storeU64 m MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
            Program.syncLegMargins m fL slotL curSl
            Program.syncLegMargins m fS slotS curSl
            Program.requirePortfolioIm fL fCtx curSl
            Program.requirePortfolioIm fS fCtx curSl
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) c1 = .ok () s' →
          KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
        intro c1 hRc1 hspc1 hc1
        have hAfterFlatS : ∀ (c2 : SvmState), KernelRel2 d m fL fS s c2 → s.stackSp.toNat - 248 ≤ c2.stackSp.toNat →
            (do
              addU64At (Program.legPtrAt fL slotL) LegOff.rawBasis raL
              addU64At (Program.legPtrAt fS slotS) LegOff.rawBasis raS
              storeU64 m MktOff.oiLong oiL'
              storeU64 m MktOff.oiShort oiS'
              storeU64 m MktOff.rawBasisLong rL'
              storeU64 m MktOff.rawBasisShort rS'
              storeU64 m MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
              storeU64 m MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
              Program.syncLegMargins m fL slotL curSl
              Program.syncLegMargins m fS slotS curSl
              Program.requirePortfolioIm fL fCtx curSl
              Program.requirePortfolioIm fS fCtx curSl
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) c2 = .ok () s' →
            KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
          intro c2 hRc2 hspc2 hc2
          obtain ⟨_, d1, hd1, kd1⟩ := bind_ok_elim hc2; have ⟨_, hsd1⟩ := addU64At_ok_pure hd1; subst d1
          obtain ⟨_, d2, hd2, kd2⟩ := bind_ok_elim kd1; have ⟨_, hsd2⟩ := addU64At_ok_pure hd2; subst d2
          obtain ⟨_, d3, hd3, kd3⟩ := bind_ok_elim kd2; have hsd3 := storeU64_ok_pure hd3; subst d3
          obtain ⟨_, d4, hd4, kd4⟩ := bind_ok_elim kd3; have hsd4 := storeU64_ok_pure hd4; subst d4
          obtain ⟨_, d5, hd5, kd5⟩ := bind_ok_elim kd4; have hsd5 := storeU64_ok_pure hd5; subst d5
          obtain ⟨_, d6, hd6, kd6⟩ := bind_ok_elim kd5; have hsd6 := storeU64_ok_pure hd6
          have hRd6 : KernelRel2 d m fL fS s d6 := by
            rw [hsd6]
            exact ((((((hRc2.trans
              (((delta1_write_leg_u64 hL.l1 c2 slotL LegOff.rawBasis _ hIdxL (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftLeft hL)).trans
              (((delta1_write_leg_u64 hL.l2 _ slotS LegOff.rawBasis _ hIdxS (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftRight hL)).trans
              (hMktWr _ MktOff.oiLong oiL' (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))).trans
              (hMktWr _ MktOff.oiShort oiS' (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))).trans
              (hMktWr _ MktOff.rawBasisLong rL' (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))).trans
              (hMktWr _ MktOff.rawBasisShort rS' (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))))
          have hspd6 : s.stackSp.toNat - 248 ≤ d6.stackSp.toNat := by rw [hsd6]; exact hspc2
          have hSpD6Hi : d6.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRd6.stackLe hSpHi
          obtain ⟨adlL, d7a, hd7a, kd7a⟩ := bind_ok_elim kd6
          have ⟨hUd7a, hspd7a⟩ := deriveAdlU64_ok_accUnchanged (stack_lo_const hSpLo hspd6) hSpD6Hi hd7a
          obtain ⟨_, d7, hd7, kd7⟩ := bind_ok_elim kd7a; have hsd7 := storeU64_ok_pure hd7
          have hRd7 : KernelRel2 d m fL fS s d7 := by
            rw [hsd7]; exact (hRd6.trans (KernelRel2.of_accUnchanged hL hUd7a)).trans
              (hMktWr d7a MktOff.adlLong adlL (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))
          have hSpD7Eq : d7.stackSp = d7a.stackSp := by rw [hsd7]; rfl
          have hSpD7Hi : d7.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSpD7Eq]; exact Nat.le_trans hUd7a.stackLe hSpD6Hi
          have hSpD7 : s.stackSp.toNat - 256 ≤ d7.stackSp.toNat := by
            rw [hSpD7Eq]; exact stack_sub_trans hspd6 hspd7a
          obtain ⟨adlS, d8a, hd8a, kd8a⟩ := bind_ok_elim kd7
          have ⟨hUd8a, hspd8a⟩ := deriveAdlU64_ok_accUnchanged (stack_lo_const hSpLo hSpD7) hSpD7Hi hd8a
          obtain ⟨_, d8, hd8, kd8⟩ := bind_ok_elim kd8a; have hsd8 := storeU64_ok_pure hd8
          have hRd8 : KernelRel2 d m fL fS s d8 := by
            rw [hsd8]; exact (hRd7.trans (KernelRel2.of_accUnchanged hL hUd8a)).trans
              (hMktWr d8a MktOff.adlShort adlS (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))
          have hSpD8Eq : d8.stackSp = d8a.stackSp := by rw [hsd8]; rfl
          have hSpD8Hi : d8.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSpD8Eq]; exact Nat.le_trans hUd8a.stackLe hSpD7Hi
          have hSpD8 : s.stackSp.toNat - 264 ≤ d8.stackSp.toNat := by
            rw [hSpD8Eq]; exact stack_sub_trans hSpD7 hspd8a
          obtain ⟨_, d9, hd9, kd9⟩ := bind_ok_elim kd8
          have ⟨hRd9, hspd9⟩ := compiled_syncLegMargins_rel hL.l1 hIdxL (stack_lo_const hSpLo hSpD8) hSpD8Hi hd9
          have hSpD9Hi : d9.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRd9.stackLe hSpD8Hi
          have hSpD9 : s.stackSp.toNat - 304 ≤ d9.stackSp.toNat := stack_sub_trans hSpD8 hspd9
          obtain ⟨_, d10, hd10, kd10⟩ := bind_ok_elim kd9
          have ⟨hRd10, hspd10⟩ := compiled_syncLegMargins_rel hL.l2 hIdxS (stack_lo_const hSpLo hSpD9) hSpD9Hi hd10
          have hSpD10Hi : d10.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRd10.stackLe hSpD9Hi
          have hSpD10 : s.stackSp.toNat - 344 ≤ d10.stackSp.toNat := stack_sub_trans hSpD9 hspd10
          have hRd010 := (hRd8.trans (hRd9.liftLeft hL)).trans (hRd10.liftRight hL)
          obtain ⟨_, d11, hd11, kd11⟩ := bind_ok_elim kd10
          have ⟨hUd11, hspd11⟩ := requirePortfolioIm_ok_accUnchanged (stack_lo_const hSpLo hSpD10) hSpD10Hi hd11
          have hSpD11Hi : d11.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUd11.stackLe hSpD10Hi
          have hSpD11 : s.stackSp.toNat - 544 ≤ d11.stackSp.toNat := stack_sub_trans hSpD10 hspd11
          obtain ⟨_, d12, hd12, kd12⟩ := bind_ok_elim kd11
          have ⟨hUd12, hspd12⟩ := requirePortfolioIm_ok_accUnchanged (stack_lo_const hSpLo hSpD11) hSpD11Hi hd12
          have hSpD12 : s.stackSp.toNat - 744 ≤ d12.stackSp.toNat := stack_sub_trans hSpD11 hspd12
          exact hFinish d12 ((hRd010.trans (KernelRel2.of_accUnchanged hL hUd11)).trans (KernelRel2.of_accUnchanged hL hUd12))
            (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hSpD12) kd12
        dsimp only at hc1
        split at hc1
        · obtain ⟨_, e1, he1, ke1⟩ := bind_ok_elim hc1; have hse1 := storeU8_ok_pure he1; subst e1
          obtain ⟨ks, e2, he2, ke2⟩ := bind_ok_elim ke1; have ⟨_, hse2⟩ := loadU64_ok_pure he2; subst e2
          obtain ⟨_, e3, he3, ke3⟩ := bind_ok_elim ke2; have hse3 := storeU64_ok_pure he3; subst e3
          obtain ⟨_, e4, he4, ke4⟩ := bind_ok_elim ke3; have ⟨_, hse4⟩ := addU64At_ok_pure he4
          have hR : KernelRel2 d m fL fS s e4 := by
            rw [hse4]
            exact ((hRc1.trans
              (((delta1_write_leg_u8 hL.l2 c1 slotS LegOff.side SIDE_SHORT hIdxS (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftRight hL)).trans
              (((delta1_write_leg_u64 hL.l2 _ slotS LegOff.entryK ks hIdxS (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftRight hL)).trans
              (hMktWr _ MktOff.activeLegs _ (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))
          exact hAfterFlatS e4 hR (by rw [hse4]; exact hspc1) ke4
        · exact hAfterFlatS c1 hRc1 hspc1 hc1
      dsimp only at hc0
      split at hc0
      · obtain ⟨_, e1, he1, ke1⟩ := bind_ok_elim hc0; have hse1 := storeU8_ok_pure he1; subst e1
        obtain ⟨kl, e2, he2, ke2⟩ := bind_ok_elim ke1; have ⟨_, hse2⟩ := loadU64_ok_pure he2; subst e2
        obtain ⟨_, e3, he3, ke3⟩ := bind_ok_elim ke2; have hse3 := storeU64_ok_pure he3; subst e3
        obtain ⟨_, e4, he4, ke4⟩ := bind_ok_elim ke3; have ⟨_, hse4⟩ := addU64At_ok_pure he4
        have hR : KernelRel2 d m fL fS s e4 := by
          rw [hse4]
          exact ((hRc0.trans
            (((delta1_write_leg_u8 hL.l1 c0 slotL LegOff.side SIDE_LONG hIdxL (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftLeft hL)).trans
            (((delta1_write_leg_u64 hL.l1 _ slotL LegOff.entryK kl hIdxL (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftLeft hL)).trans
            (hMktWr _ MktOff.activeLegs _ (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))
        exact hAfterFlatL e4 hR (by rw [hse4]; exact hspc0) ke4
      · exact hAfterFlatL c0 hRc0 hspc0 hc0
    split at kb18
    · obtain ⟨c1, f1, hf1, kf1⟩ := bind_ok_elim kb18
      obtain ⟨c2, f2, hf2, kf2⟩ := bind_ok_elim kf1
      obtain ⟨_, f3, hf3, kf3⟩ := bind_ok_elim kf2
      obtain ⟨_, f4, hf4, kf4⟩ := bind_ok_elim kf3
      obtain ⟨_, f5, hf5, kf5⟩ := bind_ok_elim kf4
      obtain ⟨tf, f6, hf6, kf6⟩ := bind_ok_elim kf5
      obtain ⟨_, f7, hf7, kf7⟩ := bind_ok_elim kf6
      have hRbB18 : (b18.readU64 (m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
        rw [hR0b18.mktMeta.2.2.2]; exact hRewBps
      have hSpB18Hi : b18.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hR0b18.stackLe hSpHi
      have ⟨hRf7, hspf7⟩ := compiled_debitFee2_and_credit_rel (fee := fee) (s' := f7) hL hRbB18 (stack_lo_const hSpLo hSpB18) hSpB18Hi
        (by simp only [Bind.bind, SolanaM.bind, hf1, hf2, hf3, hf4, hf5, hf6, hf7])
      have hSpF7 : s.stackSp.toNat - 216 ≤ f7.stackSp.toNat := stack_sub_trans hSpB18 hspf7
      have hSpF7Hi : f7.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRf7.stackLe hSpB18Hi
      obtain ⟨_, f8, hf8, kf8⟩ := bind_ok_elim kf7
      have ⟨hRf8, hspf8⟩ := compiled_updatePremiumEwma_rel hL.l1 (stack_lo_const hSpLo hSpF7) hSpF7Hi hf8
      have hSpF8 : s.stackSp.toNat - 240 ≤ f8.stackSp.toNat := stack_sub_trans hSpF7 hspf8
      exact hAfterFee f8 ((hR0b18.trans hRf7).trans (hRf8.liftLeft hL)) (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hSpF8) kf8
    · exact hAfterFee b18 hR0b18 (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hSpB18) kb18
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at k10
    by_cases hm1 : (mode == 1) = true
    · simp only [hm1, ↓reduceIte] at k10
      -- ===== MODE 1: BILATERAL RISK-REDUCING CLOSE =====
      obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k10; have ⟨_, hsa1⟩ := require_ok_elim ha1; subst a1
      obtain ⟨slotL, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [findLegLoop_ok_pure _ _ _ ha2] at ka2
      obtain ⟨slotS, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [findLegLoop_ok_pure _ _ _ ha3] at ka3
      obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hSlotsB, hsa4⟩ := require_ok_elim ha4; subst a4
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSlotsB
      have hIdxL : slotL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hSlotsB.1
      have hIdxS : slotS.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hSlotsB.2
      obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hsa5, _⟩ := requireKeyEq_ok_pure ha5; subst a5
      obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨hsa6, _⟩ := requireKeyEq_ok_pure ha6; subst a6
      obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨_, hsa7⟩ := loadU8_ok_pure ha7; subst a7
      obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨_, hsa8⟩ := loadU8_ok_pure ha8; subst a8
      obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨_, hsa9⟩ := require_ok_elim ha9; subst a9
      obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9
      have ⟨hR10, hsp10⟩ := compiled_settleAndRefreshLeg_rel hL.l1 hIdxL (by omega) (Nat.le_trans hR09.stackLe hSpHi) ha10
      obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10
      have ⟨hR11, hsp11⟩ := compiled_settleAndRefreshLeg_rel hL.l2 hIdxS (by omega) (Nat.le_trans (hR09.trans (hR10.liftLeft hL)).stackLe hSpHi) ha11
      have hR011 := (hR09.trans (hR10.liftLeft hL)).trans (hR11.liftRight hL)
      obtain ⟨oiL, b1, hb1, kb1⟩ := bind_ok_elim ka11; have ⟨_, hsb1⟩ := loadU64_ok_pure hb1; subst b1
      obtain ⟨oiS, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := loadU64_ok_pure hb2; subst b2
      obtain ⟨rLegL, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU64_ok_pure hb3; subst b3
      obtain ⟨rLegS, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, hsb4⟩ := loadU64_ok_pure hb4; subst b4
      obtain ⟨rMktL, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨_, hsb5⟩ := loadU64_ok_pure hb5; subst b5
      obtain ⟨rMktS, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, hsb6⟩ := loadU64_ok_pure hb6; subst b6
      obtain ⟨_, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, hsb7⟩ := require_ok_elim hb7; subst b7
      have hAfterCaps : ∀ (b9 : SvmState), AccMemUnchanged a11 b9 → a11.stackSp.toNat - 16 ≤ b9.stackSp.toNat →
          (do
            let redL ← Program.proportionalRawRedU64 qty rLegL rMktL oiL
            let redS ← Program.proportionalRawRedU64 qty rLegS rMktS oiS
            SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
            let oiL' := oiL - qty; let oiS' := oiS - qty
            let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
            SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
            storeU64 m MktOff.oiLong oiL'; storeU64 m MktOff.oiShort oiS'
            storeU64 m MktOff.rawBasisLong rMktL'; storeU64 m MktOff.rawBasisShort rMktS'
            storeU64 m MktOff.adlLong (← Program.deriveAdlU64 oiL' rMktL')
            storeU64 m MktOff.adlShort (← Program.deriveAdlU64 oiS' rMktS')
            let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
            storeU64 (Program.legPtrAt fL slotL) LegOff.rawBasis rLegL'
            storeU64 (Program.legPtrAt fS slotS) LegOff.rawBasis rLegS'
            if rLegL' == 0 then storeU8 (Program.legPtrAt fL slotL) LegOff.side SIDE_FLAT; subU64At m MktOff.activeLegs 1
            if rLegS' == 0 then storeU8 (Program.legPtrAt fS slotS) LegOff.side SIDE_FLAT; subU64At m MktOff.activeLegs 1
            Program.syncLegMargins m fL slotL curSl
            Program.syncLegMargins m fS slotS curSl
            Program.applyExecSpread m fS fL qty execP (awc == 0)
            let markP ← loadU64 m MktOff.markPrice
            if execP != 0 && execP != markP then
              if execP > markP then Program.requirePortfolioIm fS fCtx curSl
              else Program.requirePortfolioIm fL fCtx curSl
            Program.freeLegIfEmpty fL slotL
            Program.freeLegIfEmpty fS slotS
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) b9 = .ok () s' →
          KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
        intro b9 hUb9 hspb9 hb9
        have hR0b9 := hR011.trans (KernelRel2.of_accUnchanged hL hUb9)
        obtain ⟨redL, c1, hc1, kc1⟩ := bind_ok_elim hb9
        have ⟨hUc1, hspc1⟩ := proportionalRawRedU64_ok_accUnchanged (by omega) (Nat.le_trans hR0b9.stackLe hSpHi) hc1
        obtain ⟨redS, c2, hc2, kc2⟩ := bind_ok_elim kc1
        have ⟨hUc2, hspc2⟩ := proportionalRawRedU64_ok_accUnchanged (by omega) (Nat.le_trans (hR0b9.trans (KernelRel2.of_accUnchanged hL hUc1)).stackLe hSpHi) hc2
        obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim kc2; have ⟨_, hsc3⟩ := require_ok_elim hc3; subst c3
        obtain ⟨_, c4, hc4, kc4⟩ := bind_ok_elim kc3; have ⟨_, hsc4⟩ := require_ok_elim hc4; subst c4
        obtain ⟨_, c5, hc5, kc5⟩ := bind_ok_elim kc4; have hsc5 := storeU64_ok_pure hc5; subst c5
        obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5; have hsc6 := storeU64_ok_pure hc6; subst c6
        obtain ⟨_, c7, hc7, kc7⟩ := bind_ok_elim kc6; have hsc7 := storeU64_ok_pure hc7; subst c7
        obtain ⟨_, c8, hc8, kc8⟩ := bind_ok_elim kc7; have hsc8 := storeU64_ok_pure hc8
        have hRc8 : KernelRel2 d m fL fS s c8 := by
          rw [hsc8]
          exact ((((hR0b9.trans (KernelRel2.of_accUnchanged hL (hUc1.trans hUc2))).trans
            (hMktWr _ MktOff.oiLong _ (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))).trans
            (hMktWr _ MktOff.oiShort _ (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))).trans
            (hMktWr _ MktOff.rawBasisLong _ (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))).trans
            (hMktWr _ MktOff.rawBasisShort _ (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))
        have hSpC8 : c8.stackSp = c2.stackSp := by rw [hsc8]; rfl
        have hSpC8Hi : c8.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRc8.stackLe hSpHi
        have hSpA10 : s.stackSp.toNat - 96 ≤ a10.stackSp.toNat := stack_sub_trans hsp9 hsp10
        have hSpA11 : s.stackSp.toNat - 152 ≤ a11.stackSp.toNat := stack_sub_trans hSpA10 hsp11
        have hSpB9 : s.stackSp.toNat - 168 ≤ b9.stackSp.toNat := stack_sub_trans hSpA11 hspb9
        have hSpC1 : s.stackSp.toNat - 176 ≤ c1.stackSp.toNat := stack_sub_trans hSpB9 hspc1
        have hSpC2 : s.stackSp.toNat - 184 ≤ c2.stackSp.toNat := stack_sub_trans hSpC1 hspc2
        have hSpC8Lo : s.stackSp.toNat - 184 ≤ c8.stackSp.toNat := by rw [hSpC8]; exact hSpC2
        obtain ⟨adlL, c9a, hc9a, kc9a⟩ := bind_ok_elim kc8
        have ⟨hUc9a, hspc9a⟩ := deriveAdlU64_ok_accUnchanged (stack_lo_const hSpLo hSpC8Lo) hSpC8Hi hc9a
        obtain ⟨_, c9, hc9, kc9⟩ := bind_ok_elim kc9a; have hsc9 := storeU64_ok_pure hc9
        have hRc9 : KernelRel2 d m fL fS s c9 := by
          rw [hsc9]; exact (hRc8.trans (KernelRel2.of_accUnchanged hL hUc9a)).trans
            (hMktWr c9a MktOff.adlLong adlL (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))
        have hSpC9Eq : c9.stackSp = c9a.stackSp := by rw [hsc9]; rfl
        have hSpC9Hi : c9.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSpC9Eq]; exact Nat.le_trans hUc9a.stackLe hSpC8Hi
        have hSpC9Lo : s.stackSp.toNat - 192 ≤ c9.stackSp.toNat := by rw [hSpC9Eq]; exact stack_sub_trans hSpC8Lo hspc9a
        obtain ⟨adlS, c10a, hc10a, kc10a⟩ := bind_ok_elim kc9
        have ⟨hUc10a, hspc10a⟩ := deriveAdlU64_ok_accUnchanged (stack_lo_const hSpLo hSpC9Lo) hSpC9Hi hc10a
        obtain ⟨_, c10, hc10, kc10⟩ := bind_ok_elim kc10a; have hsc10 := storeU64_ok_pure hc10
        have hRc10 : KernelRel2 d m fL fS s c10 := by
          rw [hsc10]; exact (hRc9.trans (KernelRel2.of_accUnchanged hL hUc10a)).trans
            (hMktWr c10a MktOff.adlShort adlS (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))
        have hSpC10Eq : c10.stackSp = c10a.stackSp := by rw [hsc10]; rfl
        have hSpC10Lo : s.stackSp.toNat - 208 ≤ c10.stackSp.toNat := by rw [hSpC10Eq]; exact stack_sub_trans hSpC9Lo hspc10a
        obtain ⟨_, c11, hc11, kc11⟩ := bind_ok_elim kc10; have hsc11 := storeU64_ok_pure hc11
        obtain ⟨_, c12, hc12, kc12⟩ := bind_ok_elim kc11; have hsc12 := storeU64_ok_pure hc12
        have hRc12 : KernelRel2 d m fL fS s c12 := by
          rw [hsc12, hsc11]
          exact (hRc10.trans
            (((delta1_write_leg_u64 hL.l1 c10 slotL LegOff.rawBasis _ hIdxL (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftLeft hL)).trans
            (((delta1_write_leg_u64 hL.l2 _ slotS LegOff.rawBasis _ hIdxS (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftRight hL)
        have hSpC12Lo : s.stackSp.toNat - 208 ≤ c12.stackSp.toNat := by rw [hsc12, hsc11]; exact hSpC10Lo
        have hAfterZeroL : ∀ (e0 : SvmState), KernelRel2 d m fL fS s e0 → s.stackSp.toNat - 208 ≤ e0.stackSp.toNat →
            (do
              if rLegS - redS == 0 then storeU8 (Program.legPtrAt fS slotS) LegOff.side SIDE_FLAT; subU64At m MktOff.activeLegs 1
              Program.syncLegMargins m fL slotL curSl
              Program.syncLegMargins m fS slotS curSl
              Program.applyExecSpread m fS fL qty execP (awc == 0)
              let markP ← loadU64 m MktOff.markPrice
              if execP != 0 && execP != markP then
                if execP > markP then Program.requirePortfolioIm fS fCtx curSl
                else Program.requirePortfolioIm fL fCtx curSl
              Program.freeLegIfEmpty fL slotL
              Program.freeLegIfEmpty fS slotS
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) e0 = .ok () s' →
            KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
          intro e0 hRe0 hspe0 he0
          have hAfterZeroS : ∀ (e1 : SvmState), KernelRel2 d m fL fS s e1 → s.stackSp.toNat - 208 ≤ e1.stackSp.toNat →
              (do
                Program.syncLegMargins m fL slotL curSl
                Program.syncLegMargins m fS slotS curSl
                Program.applyExecSpread m fS fL qty execP (awc == 0)
                let markP ← loadU64 m MktOff.markPrice
                if execP != 0 && execP != markP then
                  if execP > markP then Program.requirePortfolioIm fS fCtx curSl
                  else Program.requirePortfolioIm fL fCtx curSl
                Program.freeLegIfEmpty fL slotL
                Program.freeLegIfEmpty fS slotS
                log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) e1 = .ok () s' →
              KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
            intro e1 hRe1 hspe1 he1
            have hSpE1Hi : e1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRe1.stackLe hSpHi
            obtain ⟨_, e2, he2, ke2⟩ := bind_ok_elim he1
            have ⟨hRe2, hspe2⟩ := compiled_syncLegMargins_rel hL.l1 hIdxL (stack_lo_const hSpLo hspe1) hSpE1Hi he2
            have hSpE2 : s.stackSp.toNat - 248 ≤ e2.stackSp.toNat := stack_sub_trans hspe1 hspe2
            have hSpE2Hi : e2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRe2.stackLe hSpE1Hi
            obtain ⟨_, e3, he3, ke3⟩ := bind_ok_elim ke2
            have ⟨hRe3, hspe3⟩ := compiled_syncLegMargins_rel hL.l2 hIdxS (stack_lo_const hSpLo hSpE2) hSpE2Hi he3
            have hSpE3 : s.stackSp.toNat - 288 ≤ e3.stackSp.toNat := stack_sub_trans hSpE2 hspe3
            have hSpE3Hi : e3.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRe3.stackLe hSpE2Hi
            have hRe03 := (hRe1.trans (hRe2.liftLeft hL)).trans (hRe3.liftRight hL)
            obtain ⟨_, e4, he4, ke4⟩ := bind_ok_elim ke3
            have ⟨hRe4, hspe4⟩ := compiled_applyExecSpread_rel hL.swap (stack_lo_const hSpLo hSpE3) hSpE3Hi he4
            have hSpE4 : s.stackSp.toNat - 304 ≤ e4.stackSp.toNat := stack_sub_trans hSpE3 hspe4
            have hSpE4Hi : e4.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRe4.stackLe hSpE3Hi
            have hRe04 := hRe03.trans hRe4.swap
            obtain ⟨mp, e5, he5, ke5⟩ := bind_ok_elim ke4; have ⟨_, hse5⟩ := loadU64_ok_pure he5; subst e5
            have hAfterIm : ∀ (e6 : SvmState), KernelRel2 d m fL fS s e6 → s.stackSp.toNat - 504 ≤ e6.stackSp.toNat →
                (do
                  Program.freeLegIfEmpty fL slotL
                  Program.freeLegIfEmpty fS slotS
                  log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) e6 = .ok () s' →
                KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
              intro e6 hRe6 hspe6 he6
              obtain ⟨_, e7, he7, ke7⟩ := bind_ok_elim he6
              have ⟨hRe7, hspe7⟩ := compiled_freeLegIfEmpty_rel hL.l1 hIdxL he7
              obtain ⟨_, e8, he8, ke8⟩ := bind_ok_elim ke7
              have ⟨hRe8, hspe8⟩ := compiled_freeLegIfEmpty_rel hL.l2 hIdxS he8
              have hSpE8 : s.stackSp.toNat - 768 ≤ e8.stackSp.toNat := by
                rw [hspe8, hspe7]; exact Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hspe6
              exact hFinish e8 ((hRe6.trans (hRe7.liftLeft hL)).trans (hRe8.liftRight hL)) hSpE8 ke8
            by_cases hEx : (execP != 0 && execP != mp) = true
            · simp only [hEx, ↓reduceIte] at ke5
              by_cases hGt : execP > mp
              · simp only [hGt, ↓reduceIte] at ke5
                obtain ⟨_, e6, he6, ke6⟩ := bind_ok_elim ke5
                have ⟨hUe6, hspe6⟩ := requirePortfolioIm_ok_accUnchanged (stack_lo_const hSpLo hSpE4) hSpE4Hi he6
                exact hAfterIm e6 (hRe04.trans (KernelRel2.of_accUnchanged hL hUe6)) (stack_sub_trans hSpE4 hspe6) ke6
              · simp only [hGt, ↓reduceIte] at ke5
                obtain ⟨_, e6, he6, ke6⟩ := bind_ok_elim ke5
                have ⟨hUe6, hspe6⟩ := requirePortfolioIm_ok_accUnchanged (stack_lo_const hSpLo hSpE4) hSpE4Hi he6
                exact hAfterIm e6 (hRe04.trans (KernelRel2.of_accUnchanged hL hUe6)) (stack_sub_trans hSpE4 hspe6) ke6
            · simp only [hEx, Bool.false_eq_true, ↓reduceIte] at ke5
              exact hAfterIm e4 hRe04 (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hSpE4) ke5
          by_cases hZS : (rLegS - redS == 0) = true
          · simp only [hZS, ↓reduceIte] at he0
            obtain ⟨_, f1, hf1, kf1⟩ := bind_ok_elim he0; have hsf1 := storeU8_ok_pure hf1; subst f1
            obtain ⟨_, f2, hf2, kf2⟩ := bind_ok_elim kf1; have ⟨_, hsf2⟩ := subU64At_ok_pure hf2
            have hR : KernelRel2 d m fL fS s f2 := by
              rw [hsf2]
              exact (hRe0.trans
                (((delta1_write_leg_u8 hL.l2 e0 slotS LegOff.side SIDE_FLAT hIdxS (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftRight hL)).trans
                (hMktWr _ MktOff.activeLegs _ (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))
            exact hAfterZeroS f2 hR (by rw [hsf2]; exact hspe0) kf2
          · simp only [hZS, Bool.false_eq_true, ↓reduceIte] at he0
            exact hAfterZeroS e0 hRe0 hspe0 he0
        by_cases hZL : (rLegL - redL == 0) = true
        · simp only [hZL, ↓reduceIte] at kc12
          obtain ⟨_, f1, hf1, kf1⟩ := bind_ok_elim kc12; have hsf1 := storeU8_ok_pure hf1; subst f1
          obtain ⟨_, f2, hf2, kf2⟩ := bind_ok_elim kf1; have ⟨_, hsf2⟩ := subU64At_ok_pure hf2
          have hR : KernelRel2 d m fL fS s f2 := by
            rw [hsf2]
            exact (hRc12.trans
              (((delta1_write_leg_u8 hL.l1 c12 slotL LegOff.side SIDE_FLAT hIdxL (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftLeft hL)).trans
              (hMktWr _ MktOff.activeLegs _ (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))
          exact hAfterZeroL f2 hR (by rw [hsf2]; exact hSpC12Lo) kf2
        · simp only [hZL, Bool.false_eq_true, ↓reduceIte] at kc12
          exact hAfterZeroL c12 hRc12 hSpC12Lo kc12
      -- Compute `capL`, `capS` (each at most 8B stack, `AccMemUnchanged`):
      have hCapStep : ∀ (sA : SvmState) (rLg oi rMk : UInt64) (q : UInt64) (sB : SvmState),
          8 ≤ sA.stackSp.toNat → sA.stackSp.toNat ≤ STACK_MEM_HI.toNat →
          (if oi == rMk then pure (if rLg < oi then rLg else oi)
           else do let q0 ← mulDiv64Ceil rLg oi rMk; pure (if q0 < oi then q0 else oi)) sA = .ok q sB →
          AccMemUnchanged sA sB ∧ sA.stackSp.toNat - 8 ≤ sB.stackSp.toNat := by
        intro sA rLg oi rMk q sB hspLoA hspHiA hc
        by_cases heq : (oi == rMk) = true
        · simp only [heq, ↓reduceIte] at hc; injection hc with _ hsB; subst hsB; exact ⟨AccMemUnchanged.refl _, by omega⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hc
          obtain ⟨q0, sA1, hA1, kA1⟩ := bind_ok_elim hc
          have ⟨hU, _, _⟩ := mulDiv64Ceil_ok_accUnchanged hspLoA hspHiA hA1
          injection kA1 with _ hsB; subst hsB; exact ⟨hU, mulDiv64Ceil_stack_drop hspLoA hA1⟩
      have hSpA11Hi : a11.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hR011.stackLe hSpHi
      have hAfterCapL : ∀ (b8 : SvmState) (capL : UInt64),
          AccMemUnchanged a11 b8 → a11.stackSp.toNat - 8 ≤ b8.stackSp.toNat →
          (do
            let capS ← if oiS == rMktS then pure (if rLegS < oiS then rLegS else oiS)
              else do let q ← mulDiv64Ceil rLegS oiS rMktS; pure (if q < oiS then q else oiS)
            SolanaM.require (qty <= capL && qty <= capS) PErr.invalidParams
            let redL ← Program.proportionalRawRedU64 qty rLegL rMktL oiL
            let redS ← Program.proportionalRawRedU64 qty rLegS rMktS oiS
            SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
            let oiL' := oiL - qty; let oiS' := oiS - qty
            let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
            SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
            storeU64 m MktOff.oiLong oiL'; storeU64 m MktOff.oiShort oiS'
            storeU64 m MktOff.rawBasisLong rMktL'; storeU64 m MktOff.rawBasisShort rMktS'
            storeU64 m MktOff.adlLong (← Program.deriveAdlU64 oiL' rMktL')
            storeU64 m MktOff.adlShort (← Program.deriveAdlU64 oiS' rMktS')
            let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
            storeU64 (Program.legPtrAt fL slotL) LegOff.rawBasis rLegL'
            storeU64 (Program.legPtrAt fS slotS) LegOff.rawBasis rLegS'
            if rLegL' == 0 then storeU8 (Program.legPtrAt fL slotL) LegOff.side SIDE_FLAT; subU64At m MktOff.activeLegs 1
            if rLegS' == 0 then storeU8 (Program.legPtrAt fS slotS) LegOff.side SIDE_FLAT; subU64At m MktOff.activeLegs 1
            Program.syncLegMargins m fL slotL curSl
            Program.syncLegMargins m fS slotS curSl
            Program.applyExecSpread m fS fL qty execP (awc == 0)
            let markP ← loadU64 m MktOff.markPrice
            if execP != 0 && execP != markP then
              if execP > markP then Program.requirePortfolioIm fS fCtx curSl
              else Program.requirePortfolioIm fL fCtx curSl
            Program.freeLegIfEmpty fL slotL
            Program.freeLegIfEmpty fS slotS
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) b8 = .ok () s' →
          KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
        intro b8 capL hUb8 hspb8 hb8
        by_cases hEqS : (oiS == rMktS) = true
        · simp only [hEqS, ↓reduceIte] at hb8
          obtain ⟨capS, b9, h9', k9'⟩ := bind_ok_elim hb8; injection h9' with _ hsb9; subst hsb9
          obtain ⟨_, b10, h10', k10'⟩ := bind_ok_elim k9'; have ⟨_, hsb10⟩ := require_ok_elim h10'; subst b10
          exact hAfterCaps b8 hUb8 (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hspb8) k10'
        · simp only [hEqS, Bool.false_eq_true, ↓reduceIte] at hb8
          obtain ⟨q0, b8a, h8a, k8a⟩ := bind_ok_elim hb8
          have ⟨hU8a, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans hUb8.stackLe hSpA11Hi) h8a
          have hsp8a := mulDiv64Ceil_stack_drop (by omega) h8a
          obtain ⟨capS, b9, h9', k9'⟩ := bind_ok_elim k8a; injection h9' with _ hsb9; subst hsb9
          obtain ⟨_, b10, h10', k10'⟩ := bind_ok_elim k9'; have ⟨_, hsb10⟩ := require_ok_elim h10'; subst b10
          exact hAfterCaps b8a (hUb8.trans hU8a) (stack_sub_trans hspb8 hsp8a) k10'
      by_cases hEqL : (oiL == rMktL) = true
      · simp only [hEqL, ↓reduceIte] at kb7
        obtain ⟨capL, b8, h8', k8'⟩ := bind_ok_elim kb7; injection h8' with _ hsb8; subst hsb8
        exact hAfterCapL a11 capL (AccMemUnchanged.refl _) (by omega) k8'
      · simp only [hEqL, Bool.false_eq_true, ↓reduceIte] at kb7
        obtain ⟨q0, b7a, h7a, k7a⟩ := bind_ok_elim kb7
        have ⟨hU7a, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) hSpA11Hi h7a
        have hsp7a := mulDiv64Ceil_stack_drop (by omega) h7a
        obtain ⟨capL, b8, h8', k8'⟩ := bind_ok_elim k7a; injection h8' with _ hsb8; subst hsb8
        exact hAfterCapL b7a capL hU7a hsp7a k8'
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at k10
      by_cases hm23 : (mode == 2 || mode == 3) = true
      · simp only [hm23, ↓reduceIte] at k10
        -- ===== MODES 2 & 3: POSITION HAND-OFF =====
        obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k10; have ⟨_, hsa1⟩ := require_ok_elim ha1; subst a1
        have hAfterOrac : ∀ (a2 : SvmState), a2 = s9 →
            (let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
             do
               let oiSide ← loadU64 m (if mode == 2 then MktOff.oiLong else MktOff.oiShort)
               let rMktSide ← loadU64 m (if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort)
               SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
               let slotSell ← Program.findLegLoop fL mid 0
               SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
               let lpSell := Program.legPtrAt fL slotSell
               requireKeyEq mktK (lpSell + LegOff.market) PErr.marketMismatch
               SolanaM.require ((← loadU8 lpSell LegOff.side) == targetSide) PErr.invalidSide
               let slotBuy ← Program.findOrAllocLegSlot fS mktK mid
               let lpBuy := Program.legPtrAt fS slotBuy
               let sBuy ← loadU8 lpBuy LegOff.side
               SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
               let _ ← Program.settleAndRefreshLeg d m fL slotSell curSl false false
               let _ ← Program.settleAndRefreshLeg d m fS slotBuy curSl false false
               let rSell ← loadU64 lpSell LegOff.rawBasis
               SolanaM.require (rSell > 0 && rMktSide > 0) PErr.invalidParams
               let capSell ← if oiSide == rMktSide then pure (if rSell < oiSide then rSell else oiSide)
                 else do let q ← mulDiv64Ceil rSell oiSide rMktSide; pure (if q < oiSide then q else oiSide)
               SolanaM.require (qty <= capSell) PErr.invalidParams
               let rawXfer ← Program.proportionalRawRedU64 qty rSell rMktSide oiSide
               SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
               let rSell' := rSell - rawXfer
               storeU64 lpSell LegOff.rawBasis rSell'
               if rSell' == 0 then storeU8 lpSell LegOff.side SIDE_FLAT; subU64At m MktOff.activeLegs 1
               Program.syncLegMargins m fL slotSell curSl
               if mode == 2 then Program.applyExecSpread m fS fL qty execP
               else Program.applyExecSpread m fL fS qty execP
               let markP ← loadU64 m MktOff.markPrice
               let fee ← Program.computeMarginReq qty markP (← loadU64 m MktOff.tradeFeeBps)
               if fee > 0 then
                 let cBuy ← loadU64 fS PflOff.capital
                 SolanaM.require (cBuy >= fee) PErr.insufficientFunds
                 storeU64 fS PflOff.capital (cBuy - fee)
                 Program.creditTradeFee d m fee
                 Program.updatePremiumEwma m qty execP markP oiSide fee
               if sBuy == SIDE_FLAT then
                 storeU8 lpBuy LegOff.side targetSide
                 storeU64 lpBuy LegOff.entryK (← loadU64 m (if mode == 2 then MktOff.kLong else MktOff.kShort))
                 addU64At m MktOff.activeLegs 1
               addU64At lpBuy LegOff.rawBasis rawXfer
               Program.syncLegMargins m fS slotBuy curSl
               Program.requirePortfolioIm fS fCtx curSl
               if execP != 0 && execP != markP then
                 let sellerPaid := (mode == 2 && execP < markP) || (mode == 3 && execP > markP)
                 if sellerPaid then Program.requirePortfolioIm fL fCtx curSl
               Program.freeLegIfEmpty fL slotSell
               log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) a2 = .ok () s' →
            KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
          intro a2 hsa2 ha2; subst a2
          dsimp only at ha2
          obtain ⟨oiS, b1, hb1, kb1⟩ := bind_ok_elim ha2; have ⟨_, hsb1⟩ := loadU64_ok_pure hb1; subst b1
          obtain ⟨rMS, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := loadU64_ok_pure hb2; subst b2
          obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := require_ok_elim hb3; subst b3
          obtain ⟨slotSell, b4, hb4, kb4⟩ := bind_ok_elim kb3; rw [findLegLoop_ok_pure _ _ _ hb4] at kb4
          obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨hSLtB, hsb5⟩ := require_ok_elim hb5; subst b5
          have hIdxSell : slotSell.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSLtB)
          obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨hsb6, _⟩ := requireKeyEq_ok_pure hb6; subst b6
          obtain ⟨_, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, hsb7⟩ := loadU8_ok_pure hb7; subst b7
          obtain ⟨_, b8, hb8, kb8⟩ := bind_ok_elim kb7; have ⟨_, hsb8⟩ := require_ok_elim hb8; subst b8
          obtain ⟨slotBuy, b9, hb9, kb9⟩ := bind_ok_elim kb8
          have ⟨hRb9, hIdxBuy, hspb9⟩ := compiled_findOrAllocLegSlot_rel hL.l2 hb9
          obtain ⟨sBuy, b10, hb10, kb10⟩ := bind_ok_elim kb9; have ⟨_, hsb10⟩ := loadU8_ok_pure hb10; subst b10
          obtain ⟨_, b11, hb11, kb11⟩ := bind_ok_elim kb10; have ⟨_, hsb11⟩ := require_ok_elim hb11; subst b11
          have hR0b9 := hR09.trans (hRb9.liftRight hL)
          have hspB9 : s.stackSp.toNat - 40 ≤ b9.stackSp.toNat := by rw [hspb9]; exact hsp9
          obtain ⟨_, b12, hb12, kb12⟩ := bind_ok_elim kb11
          have ⟨hRb12, hspb12⟩ := compiled_settleAndRefreshLeg_rel hL.l1 hIdxSell (by omega) (Nat.le_trans hR0b9.stackLe hSpHi) hb12
          obtain ⟨_, b13, hb13, kb13⟩ := bind_ok_elim kb12
          have ⟨hRb13, hspb13⟩ := compiled_settleAndRefreshLeg_rel hL.l2 hIdxBuy (by omega) (Nat.le_trans (hR0b9.trans (hRb12.liftLeft hL)).stackLe hSpHi) hb13
          have hR0b13 := (hR0b9.trans (hRb12.liftLeft hL)).trans (hRb13.liftRight hL)
          obtain ⟨rSell, b14, hb14, kb14⟩ := bind_ok_elim kb13; have ⟨_, hsb14⟩ := loadU64_ok_pure hb14; subst b14
          obtain ⟨_, b15, hb15, kb15⟩ := bind_ok_elim kb14; have ⟨_, hsb15⟩ := require_ok_elim hb15; subst b15
          have hAfterCap : ∀ (c0 : SvmState), AccMemUnchanged b13 c0 → b13.stackSp.toNat - 8 ≤ c0.stackSp.toNat →
              (do
                let rawXfer ← Program.proportionalRawRedU64 qty rSell rMS oiS
                SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
                let rSell' := rSell - rawXfer
                storeU64 (Program.legPtrAt fL slotSell) LegOff.rawBasis rSell'
                if rSell' == 0 then storeU8 (Program.legPtrAt fL slotSell) LegOff.side SIDE_FLAT; subU64At m MktOff.activeLegs 1
                Program.syncLegMargins m fL slotSell curSl
                if mode == 2 then Program.applyExecSpread m fS fL qty execP
                else Program.applyExecSpread m fL fS qty execP
                let markP ← loadU64 m MktOff.markPrice
                let fee ← Program.computeMarginReq qty markP (← loadU64 m MktOff.tradeFeeBps)
                if fee > 0 then
                  let cBuy ← loadU64 fS PflOff.capital
                  SolanaM.require (cBuy >= fee) PErr.insufficientFunds
                  storeU64 fS PflOff.capital (cBuy - fee)
                  Program.creditTradeFee d m fee
                  Program.updatePremiumEwma m qty execP markP oiS fee
                if sBuy == SIDE_FLAT then
                  storeU8 (Program.legPtrAt fS slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                  storeU64 (Program.legPtrAt fS slotBuy) LegOff.entryK (← loadU64 m (if mode == 2 then MktOff.kLong else MktOff.kShort))
                  addU64At m MktOff.activeLegs 1
                addU64At (Program.legPtrAt fS slotBuy) LegOff.rawBasis rawXfer
                Program.syncLegMargins m fS slotBuy curSl
                Program.requirePortfolioIm fS fCtx curSl
                if execP != 0 && execP != markP then
                  let sellerPaid := (mode == 2 && execP < markP) || (mode == 3 && execP > markP)
                  if sellerPaid then Program.requirePortfolioIm fL fCtx curSl
                Program.freeLegIfEmpty fL slotSell
                log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) c0 = .ok () s' →
              KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
            intro c0 hUc0 hspc0 hc0
            have hR0c0 := hR0b13.trans (KernelRel2.of_accUnchanged hL hUc0)
            have hSpB12 : s.stackSp.toNat - 96 ≤ b12.stackSp.toNat := stack_sub_trans hspB9 hspb12
            have hSpB13 : s.stackSp.toNat - 152 ≤ b13.stackSp.toNat := stack_sub_trans hSpB12 hspb13
            have hSpC0 : s.stackSp.toNat - 160 ≤ c0.stackSp.toNat := stack_sub_trans hSpB13 hspc0
            have hSpC0Hi : c0.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hR0c0.stackLe hSpHi
            obtain ⟨rawX, c1, hc1, kc1⟩ := bind_ok_elim hc0
            have ⟨hUc1, hspc1⟩ := proportionalRawRedU64_ok_accUnchanged (stack_lo_const hSpLo hSpC0) hSpC0Hi hc1
            have hSpC1 : s.stackSp.toNat - 168 ≤ c1.stackSp.toNat := stack_sub_trans hSpC0 hspc1
            obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1; have ⟨_, hsc2⟩ := require_ok_elim hc2; subst c2
            obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim kc2; have hsc3 := storeU64_ok_pure hc3
            have hRc3 : KernelRel2 d m fL fS s c3 := by
              rw [hsc3]; exact (hR0c0.trans (KernelRel2.of_accUnchanged hL hUc1)).trans
                (((delta1_write_leg_u64 hL.l1 c1 slotSell LegOff.rawBasis (rSell - rawX) hIdxSell (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftLeft hL)
            have hSpC3 : s.stackSp.toNat - 176 ≤ c3.stackSp.toNat := by
              rw [hsc3]; exact Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hSpC1
            have hAfterSellFlat : ∀ (c4 : SvmState), KernelRel2 d m fL fS s c4 → s.stackSp.toNat - 176 ≤ c4.stackSp.toNat →
                (do
                  Program.syncLegMargins m fL slotSell curSl
                  if mode == 2 then Program.applyExecSpread m fS fL qty execP
                  else Program.applyExecSpread m fL fS qty execP
                  let markP ← loadU64 m MktOff.markPrice
                  let fee ← Program.computeMarginReq qty markP (← loadU64 m MktOff.tradeFeeBps)
                  if fee > 0 then
                    let cBuy ← loadU64 fS PflOff.capital
                    SolanaM.require (cBuy >= fee) PErr.insufficientFunds
                    storeU64 fS PflOff.capital (cBuy - fee)
                    Program.creditTradeFee d m fee
                    Program.updatePremiumEwma m qty execP markP oiS fee
                  if sBuy == SIDE_FLAT then
                    storeU8 (Program.legPtrAt fS slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                    storeU64 (Program.legPtrAt fS slotBuy) LegOff.entryK (← loadU64 m (if mode == 2 then MktOff.kLong else MktOff.kShort))
                    addU64At m MktOff.activeLegs 1
                  addU64At (Program.legPtrAt fS slotBuy) LegOff.rawBasis rawX
                  Program.syncLegMargins m fS slotBuy curSl
                  Program.requirePortfolioIm fS fCtx curSl
                  if execP != 0 && execP != markP then
                    let sellerPaid := (mode == 2 && execP < markP) || (mode == 3 && execP > markP)
                    if sellerPaid then Program.requirePortfolioIm fL fCtx curSl
                  Program.freeLegIfEmpty fL slotSell
                  log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) c4 = .ok () s' →
                KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
              intro c4 hRc4 hspc4 hc4
              have hSpC4Hi : c4.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRc4.stackLe hSpHi
              obtain ⟨_, c5, hc5, kc5⟩ := bind_ok_elim hc4
              have ⟨hRc5, hspc5⟩ := compiled_syncLegMargins_rel hL.l1 hIdxSell (stack_lo_const hSpLo hspc4) hSpC4Hi hc5
              have hSpC5 : s.stackSp.toNat - 216 ≤ c5.stackSp.toNat := stack_sub_trans hspc4 hspc5
              have hSpC5Hi : c5.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRc5.stackLe hSpC4Hi
              have hR0c5 := hRc4.trans (hRc5.liftLeft hL)
              have hAfterSpread : ∀ (c6 : SvmState), KernelRel2 d m fL fS s c6 → s.stackSp.toNat - 232 ≤ c6.stackSp.toNat →
                  (do
                    let markP ← loadU64 m MktOff.markPrice
                    let fee ← Program.computeMarginReq qty markP (← loadU64 m MktOff.tradeFeeBps)
                    if fee > 0 then
                      let cBuy ← loadU64 fS PflOff.capital
                      SolanaM.require (cBuy >= fee) PErr.insufficientFunds
                      storeU64 fS PflOff.capital (cBuy - fee)
                      Program.creditTradeFee d m fee
                      Program.updatePremiumEwma m qty execP markP oiS fee
                    if sBuy == SIDE_FLAT then
                      storeU8 (Program.legPtrAt fS slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                      storeU64 (Program.legPtrAt fS slotBuy) LegOff.entryK (← loadU64 m (if mode == 2 then MktOff.kLong else MktOff.kShort))
                      addU64At m MktOff.activeLegs 1
                    addU64At (Program.legPtrAt fS slotBuy) LegOff.rawBasis rawX
                    Program.syncLegMargins m fS slotBuy curSl
                    Program.requirePortfolioIm fS fCtx curSl
                    if execP != 0 && execP != markP then
                      let sellerPaid := (mode == 2 && execP < markP) || (mode == 3 && execP > markP)
                      if sellerPaid then Program.requirePortfolioIm fL fCtx curSl
                    Program.freeLegIfEmpty fL slotSell
                    log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) c6 = .ok () s' →
                  KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
                intro c6 hRc6 hspc6 hc6
                have hSpC6Hi : c6.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRc6.stackLe hSpHi
                obtain ⟨mp, c7, hc7, kc7⟩ := bind_ok_elim hc6; have ⟨_, hsc7⟩ := loadU64_ok_pure hc7; subst c7
                obtain ⟨tfb, c8, hc8, kc8⟩ := bind_ok_elim kc7; have ⟨_, hsc8⟩ := loadU64_ok_pure hc8; subst c8
                obtain ⟨fee, c9, hc9, kc9⟩ := bind_ok_elim kc8
                have ⟨hUc9, hspc9⟩ : AccMemUnchanged c6 c9 ∧ c6.stackSp.toNat - 16 ≤ c9.stackSp.toNat := by
                  unfold Program.computeMarginReq at hc9
                  split at hc9
                  · cases hc9; exact ⟨AccMemUnchanged.refl _, by omega⟩
                  · obtain ⟨nt, g1, hg1, kg1⟩ := bind_ok_elim hc9
                    have ⟨hUg1, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (stack_lo_const hSpLo hspc6) hSpC6Hi hg1
                    have hspg1 := mulDiv64Ceil_stack_drop (stack_lo_const hSpLo hspc6) hg1
                    have hSpG1 : s.stackSp.toNat - 240 ≤ g1.stackSp.toNat := stack_sub_trans hspc6 hspg1
                    have ⟨hUg2, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (stack_lo_const hSpLo hSpG1) (Nat.le_trans hUg1.stackLe hSpC6Hi) kg1
                    have hspg2 := mulDiv64Ceil_stack_drop (stack_lo_const hSpLo hSpG1) kg1
                    exact ⟨hUg1.trans hUg2, stack_sub_trans hspg1 hspg2⟩
                have hR0c9 := hRc6.trans (KernelRel2.of_accUnchanged hL hUc9)
                have hSpC9 : s.stackSp.toNat - 248 ≤ c9.stackSp.toNat := stack_sub_trans hspc6 hspc9
                have hSpC9Hi : c9.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUc9.stackLe hSpC6Hi
                have hAfterFee1 : ∀ (d0 : SvmState), KernelRel2 d m fL fS s d0 → s.stackSp.toNat - 280 ≤ d0.stackSp.toNat →
                    (do
                      if sBuy == SIDE_FLAT then
                        storeU8 (Program.legPtrAt fS slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                        storeU64 (Program.legPtrAt fS slotBuy) LegOff.entryK (← loadU64 m (if mode == 2 then MktOff.kLong else MktOff.kShort))
                        addU64At m MktOff.activeLegs 1
                      addU64At (Program.legPtrAt fS slotBuy) LegOff.rawBasis rawX
                      Program.syncLegMargins m fS slotBuy curSl
                      Program.requirePortfolioIm fS fCtx curSl
                      if execP != 0 && execP != mp then
                        let sellerPaid := (mode == 2 && execP < mp) || (mode == 3 && execP > mp)
                        if sellerPaid then Program.requirePortfolioIm fL fCtx curSl
                      Program.freeLegIfEmpty fL slotSell
                      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) d0 = .ok () s' →
                    KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
                  intro d0 hRd0 hspd0 hd0
                  have hAfterBuyFlat : ∀ (d1 : SvmState), KernelRel2 d m fL fS s d1 → s.stackSp.toNat - 280 ≤ d1.stackSp.toNat →
                      (do
                        addU64At (Program.legPtrAt fS slotBuy) LegOff.rawBasis rawX
                        Program.syncLegMargins m fS slotBuy curSl
                        Program.requirePortfolioIm fS fCtx curSl
                        if execP != 0 && execP != mp then
                          let sellerPaid := (mode == 2 && execP < mp) || (mode == 3 && execP > mp)
                          if sellerPaid then Program.requirePortfolioIm fL fCtx curSl
                        Program.freeLegIfEmpty fL slotSell
                        log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) d1 = .ok () s' →
                      KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
                    intro d1 hRd1 hspd1 hd1
                    obtain ⟨_, d2, hd2, kd2⟩ := bind_ok_elim hd1; have ⟨_, hsd2⟩ := addU64At_ok_pure hd2
                    have hRd2 : KernelRel2 d m fL fS s d2 := by
                      rw [hsd2]; exact hRd1.trans
                        (((delta1_write_leg_u64 hL.l2 d1 slotBuy LegOff.rawBasis (d1.readU64 (Program.legPtrAt fS slotBuy + LegOff.rawBasis) + rawX) hIdxBuy (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftRight hL)
                    have hSpD2 : s.stackSp.toNat - 280 ≤ d2.stackSp.toNat := by rw [hsd2]; exact hspd1
                    have hSpD2Hi : d2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRd2.stackLe hSpHi
                    obtain ⟨_, d3, hd3, kd3⟩ := bind_ok_elim kd2
                    have ⟨hRd3, hspd3⟩ := compiled_syncLegMargins_rel hL.l2 hIdxBuy (stack_lo_const hSpLo hSpD2) hSpD2Hi hd3
                    have hSpD3 : s.stackSp.toNat - 320 ≤ d3.stackSp.toNat := stack_sub_trans hSpD2 hspd3
                    have hSpD3Hi : d3.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRd3.stackLe hSpD2Hi
                    have hR0d3 := hRd2.trans (hRd3.liftRight hL)
                    obtain ⟨_, d4, hd4, kd4⟩ := bind_ok_elim kd3
                    have ⟨hUd4, hspd4⟩ := requirePortfolioIm_ok_accUnchanged (stack_lo_const hSpLo hSpD3) hSpD3Hi hd4
                    have hSpD4 : s.stackSp.toNat - 520 ≤ d4.stackSp.toNat := stack_sub_trans hSpD3 hspd4
                    have hSpD4Hi : d4.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUd4.stackLe hSpD3Hi
                    have hR0d4 := hR0d3.trans (KernelRel2.of_accUnchanged hL hUd4)
                    have hAfterSellIm : ∀ (d5 : SvmState), KernelRel2 d m fL fS s d5 → s.stackSp.toNat - 720 ≤ d5.stackSp.toNat →
                        (do
                          Program.freeLegIfEmpty fL slotSell
                          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execP (← loadU64 m MktOff.markPrice)) d5 = .ok () s' →
                        KernelRel2 d m fL fS s s' ∧ s.stackSp.toNat - 768 ≤ s'.stackSp.toNat := by
                      intro d5 hRd5 hspd5 hd5
                      obtain ⟨_, d6, hd6, kd6⟩ := bind_ok_elim hd5
                      have ⟨hRd6, hspd6⟩ := compiled_freeLegIfEmpty_rel hL.l1 hIdxSell hd6
                      have hSpD6 : s.stackSp.toNat - 768 ≤ d6.stackSp.toNat := by
                        rw [hspd6]; exact Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hspd5
                      exact hFinish d6 (hRd5.trans (hRd6.liftLeft hL)) hSpD6 kd6
                    by_cases hEx : (execP != 0 && execP != mp) = true
                    · simp only [hEx, ↓reduceIte] at kd4
                      by_cases hSP : ((mode == 2 && decide (execP < mp)) || (mode == 3 && decide (execP > mp))) = true
                      · simp only [hSP, ↓reduceIte] at kd4
                        obtain ⟨_, d5, hd5, kd5⟩ := bind_ok_elim kd4
                        have ⟨hUd5, hspd5⟩ := requirePortfolioIm_ok_accUnchanged (stack_lo_const hSpLo hSpD4) hSpD4Hi hd5
                        exact hAfterSellIm d5 (hR0d4.trans (KernelRel2.of_accUnchanged hL hUd5)) (stack_sub_trans hSpD4 hspd5) kd5
                      · simp only [hSP, Bool.false_eq_true, ↓reduceIte] at kd4
                        exact hAfterSellIm d4 hR0d4 (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hSpD4) kd4
                    · simp only [hEx, Bool.false_eq_true, ↓reduceIte] at kd4
                      exact hAfterSellIm d4 hR0d4 (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hSpD4) kd4
                  by_cases hBF : (sBuy == SIDE_FLAT) = true
                  · simp only [hBF, ↓reduceIte] at hd0
                    obtain ⟨_, e1, he1, ke1⟩ := bind_ok_elim hd0; have hse1 := storeU8_ok_pure he1; subst e1
                    obtain ⟨ks, e2, he2, ke2⟩ := bind_ok_elim ke1; have ⟨_, hse2⟩ := loadU64_ok_pure he2; subst e2
                    obtain ⟨_, e3, he3, ke3⟩ := bind_ok_elim ke2; have hse3 := storeU64_ok_pure he3; subst e3
                    obtain ⟨_, e4, he4, ke4⟩ := bind_ok_elim ke3; have ⟨_, hse4⟩ := addU64At_ok_pure he4
                    have hR : KernelRel2 d m fL fS s e4 := by
                      rw [hse4]
                      exact ((hRd0.trans
                        (((delta1_write_leg_u8 hL.l2 d0 slotBuy LegOff.side _ hIdxBuy (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftRight hL)).trans
                        (((delta1_write_leg_u64 hL.l2 _ slotBuy LegOff.entryK ks hIdxBuy (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftRight hL)).trans
                        (hMktWr _ MktOff.activeLegs _ (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))
                    exact hAfterBuyFlat e4 hR (by rw [hse4]; exact hspd0) ke4
                  · simp only [hBF, Bool.false_eq_true, ↓reduceIte] at hd0
                    exact hAfterBuyFlat d0 hRd0 hspd0 hd0
                by_cases hFee : fee > 0
                · simp only [hFee, ↓reduceIte] at kc9
                  obtain ⟨cB, f1, hf1, kf1⟩ := bind_ok_elim kc9
                  obtain ⟨_, f2, hf2, kf2⟩ := bind_ok_elim kf1
                  obtain ⟨_, f3, hf3, kf3⟩ := bind_ok_elim kf2
                  obtain ⟨_, f4, hf4, kf4⟩ := bind_ok_elim kf3
                  have hRbC9 : (c9.readU64 (m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
                    rw [hR0c9.mktMeta.2.2.2]; exact hRewBps
                  have ⟨hRf4, hspf4⟩ := compiled_debitFee1_and_credit_rel (fee := fee) (s' := f4) hL.l2 hRbC9 (stack_lo_const hSpLo hSpC9) hSpC9Hi
                    (by simp only [Bind.bind, SolanaM.bind, hf1, hf2, hf3, hf4])
                  have hSpF4 : s.stackSp.toNat - 256 ≤ f4.stackSp.toNat := stack_sub_trans hSpC9 hspf4
                  have hSpF4Hi : f4.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRf4.stackLe hSpC9Hi
                  obtain ⟨_, f5, hf5, kf5⟩ := bind_ok_elim kf4
                  have ⟨hRf5, hspf5⟩ := compiled_updatePremiumEwma_rel hL.l1 (stack_lo_const hSpLo hSpF4) hSpF4Hi hf5
                  exact hAfterFee1 f5 ((hR0c9.trans (hRf4.liftRight hL)).trans (hRf5.liftLeft hL)) (stack_sub_trans hSpF4 hspf5) kf5
                · simp only [hFee, ↓reduceIte] at kc9
                  exact hAfterFee1 c9 hR0c9 (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hSpC9) kc9
              by_cases hM2 : (mode == 2) = true
              · have kc5' := outer_ite_true hM2 kc5
                obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5'
                have ⟨hRc6, hspc6⟩ := compiled_applyExecSpread_rel hL.swap (stack_lo_const hSpLo hSpC5) hSpC5Hi hc6
                exact hAfterSpread c6 (hR0c5.trans hRc6.swap) (stack_sub_trans hSpC5 hspc6) kc6
              · have kc5' := outer_ite_false hM2 kc5
                obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5'
                have ⟨hRc6, hspc6⟩ := compiled_applyExecSpread_rel hL (stack_lo_const hSpLo hSpC5) hSpC5Hi hc6
                exact hAfterSpread c6 (hR0c5.trans hRc6) (stack_sub_trans hSpC5 hspc6) kc6
            by_cases hRS0 : (rSell - rawX == 0) = true
            · simp only [hRS0, ↓reduceIte] at kc3
              obtain ⟨_, e1, he1, ke1⟩ := bind_ok_elim kc3; have hse1 := storeU8_ok_pure he1; subst e1
              obtain ⟨_, e2, he2, ke2⟩ := bind_ok_elim ke1; have ⟨_, hse2⟩ := subU64At_ok_pure he2
              have hR : KernelRel2 d m fL fS s e2 := by
                rw [hse2]
                exact (hRc3.trans
                  (((delta1_write_leg_u8 hL.l1 c3 slotSell LegOff.side SIDE_FLAT hIdxSell (by decide)).toRel1 (by omega) rfl rfl rfl rfl).liftLeft hL)).trans
                  (hMktWr _ MktOff.activeLegs _ (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)))
              exact hAfterSellFlat e2 hR (by rw [hse2]; exact hSpC3) ke2
            · simp only [hRS0, Bool.false_eq_true, ↓reduceIte] at kc3
              exact hAfterSellFlat c3 hRc3 hSpC3 kc3
          by_cases hEqS : (oiS == rMS) = true
          · simp only [hEqS, ↓reduceIte] at kb15
            obtain ⟨capS, c0, hc0, kc0⟩ := bind_ok_elim kb15; injection hc0 with _ hsc0; subst hsc0
            obtain ⟨_, c0', hc0', kc0'⟩ := bind_ok_elim kc0; have ⟨_, hsc0'⟩ := require_ok_elim hc0'; subst c0'
            exact hAfterCap b13 (AccMemUnchanged.refl _) (by omega) kc0'
          · simp only [hEqS, Bool.false_eq_true, ↓reduceIte] at kb15
            obtain ⟨q0, b15a, h15a, k15a⟩ := bind_ok_elim kb15
            have ⟨hU15a, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans hR0b13.stackLe hSpHi) h15a
            have hsp15a := mulDiv64Ceil_stack_drop (by omega) h15a
            obtain ⟨capS, c0, hc0, kc0⟩ := bind_ok_elim k15a; injection hc0 with _ hsc0; subst hsc0
            obtain ⟨_, c0', hc0', kc0'⟩ := bind_ok_elim kc0; have ⟨_, hsc0'⟩ := require_ok_elim hc0'; subst c0'
            exact hAfterCap b15a hU15a hsp15a kc0'
        by_cases hSt : (st == STATUS_ACTIVE) = true
        · simp only [hSt, ↓reduceIte] at ka1
          obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; exact hAfterOrac a2 (checkOracleFresh_ok_pure ha2) ka2
        · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at ka1
          exact hAfterOrac s9 rfl ka1
      · simp only [hm23, Bool.false_eq_true, ↓reduceIte] at k10; cases k10

/-! ### 3.12 `tradeNettedCore` (Mode 4: Atomic Auto-Netted Buy/Sell + Position Flip!) -/

theorem compiled_tradeNettedCore_rel {d m fB fS argsPtr : Ptr} {s s' : SvmState}
    (hL : ValidLayout2 d m fB fS)
    (hRewBps : (s.readU64 (m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat)
    (hSpLo : 3072 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.tradeNettedCore d m fB fS argsPtr s = .ok () s') :
    KernelRel2 d m fB fS s s' ∧ s.stackSp.toNat - 2400 ≤ s'.stackSp.toNat := by
  unfold Program.tradeNettedCore at h
  obtain ⟨mktK, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨awc, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
  obtain ⟨qty, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
  obtain ⟨execP, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
  obtain ⟨fCtx, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, hs6⟩ := require_ok_elim h6; subst s6
  obtain ⟨mid, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := loadU64_ok_pure h7; subst s7
  obtain ⟨cB, s8, h8, k8⟩ := bind_ok_elim k7
  have ⟨hU8, hsp8⟩ := legCloseCapU64_ok_accUnchanged (by omega) hSpHi h8
  obtain ⟨cS, s9, h9, k9⟩ := bind_ok_elim k8
  have ⟨hU9, hsp9⟩ := legCloseCapU64_ok_accUnchanged (by omega) (Nat.le_trans hU8.stackLe hSpHi) h9
  obtain ⟨subArgs, s10, h10, k10⟩ := bind_ok_elim k9
  have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
  have ⟨hU10, hSubEq⟩ := stackAlloc_ok_accUnchanged (by omega) h10
  have hsp10 : s9.stackSp.toNat - 40 ≤ s10.stackSp.toNat := by
    unfold stackAlloc rawStackAlloc at h10; dsimp only at h10; cases h10
    have hsub := u64_sub_toNat_noWrap' s9.stackSp _ (by rw [hAl40]; omega)
    change s9.stackSp.toNat - 40 ≤ (s9.stackSp - _).toNat; rw [hsub, hAl40]; omega
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have hs11 := storeU64_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have hs12 := storeU64_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have hs13 := storeU64_ok_pure h13
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hSubLe : subArgs.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSubEq]; exact Nat.le_trans ((hU8.trans hU9).trans hU10).stackLe hSpHi
  have hWrSub64 : ∀ (st : SvmState) (off v : UInt64), off.toNat ≤ 32 →
      AccMemUnchanged st (st.writeU64 (subArgs + off) v) := fun st off v ho => by
    have hadd := u64_add_toNat_noWrap subArgs off (by omega)
    exact writeU64_below_accMemLo_accUnchanged st (subArgs + off) v (by omega)
  have hWrSub8 : ∀ (st : SvmState) (off : UInt64) (v : UInt8), off.toNat ≤ 32 →
      AccMemUnchanged st (st.writeU8 (subArgs + off) v) := fun st off v ho => by
    have hadd := u64_add_toNat_noWrap subArgs off (by omega)
    exact writeU8_below_accMemLo_accUnchanged st (subArgs + off) v (by omega)
  have hU013 : AccMemUnchanged s s13 := by
    rw [hs13]
    exact (((((hU8.trans hU9).trans hU10).trans (hWrSub64 s10 0 mktK (by decide))).trans
      (hWrSub64 _ 24 execP (by decide))).trans (hWrSub64 _ 32 fCtx (by decide)))
  have hR013 := KernelRel2.of_accUnchanged hL hU013
  have hsp13 : s.stackSp.toNat - 56 ≤ s13.stackSp.toNat := by
    rw [hs13]; change s.stackSp.toNat - 56 ≤ s10.stackSp.toNat; omega
  -- Step 3 (final optional Mode 0 open):
  have hStep3 : ∀ (a0 : SvmState) (rem2 : UInt64),
      KernelRel2 d m fB fS s a0 → s.stackSp.toNat - 1608 ≤ a0.stackSp.toNat →
      (if rem2 > 0 then do
          storeU64 subArgs 8 0
          storeU64 subArgs 16 rem2
          Program.tradeCore d m fB fS subArgs
        else pure ()) a0 = .ok () s' →
      KernelRel2 d m fB fS s s' ∧ s.stackSp.toNat - 2400 ≤ s'.stackSp.toNat := by
    intro a0 rem2 hRa0 hspa0 ha0
    split at ha0
    · obtain ⟨_, a1, h1', k1'⟩ := bind_ok_elim ha0; have hs1' := storeU64_ok_pure h1'; subst a1
      obtain ⟨_, a2, h2', k2'⟩ := bind_ok_elim k1'; have hs2' := storeU64_ok_pure h2'
      have hRa2 : KernelRel2 d m fB fS s a2 := by
        rw [hs2']; exact hRa0.trans (KernelRel2.of_accUnchanged hL ((hWrSub64 a0 8 0 (by decide)).trans (hWrSub64 _ 16 rem2 (by decide))))
      have hRbA2 : (a2.readU64 (m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
        rw [hRa2.mktMeta.2.2.2]; exact hRewBps
      have hSpa2 : a2.stackSp = a0.stackSp := by rw [hs2']; rfl
      have hSpA2Hi : a2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSpa2]; exact Nat.le_trans hRa0.stackLe hSpHi
      have hSpA2Lo : 1024 ≤ a2.stackSp.toNat := by rw [hSpa2]; exact stack_lo_const3072 hSpLo hspa0
      have ⟨hRtc, hsptc⟩ := compiled_tradeCore_rel hL hRbA2 hSpA2Lo hSpA2Hi k2'
      have hSpEnd : s.stackSp.toNat - 2376 ≤ s'.stackSp.toNat := by
        rw [hSpa2] at hsptc; exact stack_sub_trans hspa0 hsptc
      exact ⟨hRa2.trans hRtc, Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hSpEnd⟩
    · cases ha0; exact ⟨hRa0, Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hspa0⟩
  -- Step 2 (optional Mode 2/3 hand-off):
  let minCS := if cB < cS then cB else cS
  let cBoth := if qty < minCS then qty else minCS
  have hStep2 : ∀ (b0 : SvmState),
      KernelRel2 d m fB fS s b0 → s.stackSp.toNat - 824 ≤ b0.stackSp.toNat →
      (let rem1 := qty - cBoth
       do
         let mut rem2 := rem1
         if rem1 > 0 then
           let remS ← Program.legCloseCapU64 m fS mid SIDE_LONG
           let remB ← Program.legCloseCapU64 m fB mid SIDE_SHORT
           if remS > 0 then
             let cHo := if rem1 < remS then rem1 else remS
             storeU64 subArgs 8 2
             storeU64 subArgs 16 cHo
             Program.tradeCore d m fS fB subArgs
             rem2 := rem1 - cHo
           else if remB > 0 then
             let cHo := if rem1 < remB then rem1 else remB
             storeU64 subArgs 8 3
             storeU64 subArgs 16 cHo
             Program.tradeCore d m fB fS subArgs
             rem2 := rem1 - cHo
         if rem2 > 0 then
           storeU64 subArgs 8 0
           storeU64 subArgs 16 rem2
           Program.tradeCore d m fB fS subArgs) b0 = .ok () s' →
      KernelRel2 d m fB fS s s' ∧ s.stackSp.toNat - 2400 ≤ s'.stackSp.toNat := by
    intro b0 hRb0 hspb0 hb0
    let rem1 := qty - cBoth
    by_cases hR1 : rem1 > 0
    · simp only [rem1] at hR1
      have hHb0 : (do
          let remS ← Program.legCloseCapU64 m fS mid SIDE_LONG
          let remB ← Program.legCloseCapU64 m fB mid SIDE_SHORT
          if remS > 0 then do
            let cHo := if rem1 < remS then rem1 else remS
            storeU64 subArgs 8 2
            storeU64 subArgs 16 cHo
            Program.tradeCore d m fS fB subArgs
            if rem1 - cHo > 0 then do
              storeU64 subArgs 8 0
              storeU64 subArgs 16 (rem1 - cHo)
              Program.tradeCore d m fB fS subArgs
            else pure ()
          else if remB > 0 then do
            let cHo := if rem1 < remB then rem1 else remB
            storeU64 subArgs 8 3
            storeU64 subArgs 16 cHo
            Program.tradeCore d m fB fS subArgs
            if rem1 - cHo > 0 then do
              storeU64 subArgs 8 0
              storeU64 subArgs 16 (rem1 - cHo)
              Program.tradeCore d m fB fS subArgs
            else pure ()
          else do
            storeU64 subArgs 8 0
            storeU64 subArgs 16 rem1
            Program.tradeCore d m fB fS subArgs) b0 = .ok () s' := by
        simpa only [rem1, hR1, ↓reduceIte] using hb0
      obtain ⟨remS, b1, hb1, kb1⟩ := bind_ok_elim hHb0
      have hSpB0Hi : b0.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hRb0.stackLe hSpHi
      have ⟨hUb1, hspb1⟩ := legCloseCapU64_ok_accUnchanged (stack_lo_const3072 hSpLo hspb0) hSpB0Hi hb1
      have hSpB1 : s.stackSp.toNat - 832 ≤ b1.stackSp.toNat := stack_sub_trans hspb0 hspb1
      have hSpB1Hi : b1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUb1.stackLe hSpB0Hi
      obtain ⟨remB, b2, hb2, kb2⟩ := bind_ok_elim kb1
      have ⟨hUb2, hspb2⟩ := legCloseCapU64_ok_accUnchanged (stack_lo_const3072 hSpLo hSpB1) hSpB1Hi hb2
      have hSpB2 : s.stackSp.toNat - 840 ≤ b2.stackSp.toNat := stack_sub_trans hSpB1 hspb2
      have hSpB2Hi : b2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUb2.stackLe hSpB1Hi
      have hRb2 := hRb0.trans (KernelRel2.of_accUnchanged hL (hUb1.trans hUb2))
      by_cases hRS : remS > 0
      · simp only [hRS, ↓reduceIte] at kb2
        obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have hsb3 := storeU64_ok_pure hb3; subst b3
        obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have hsb4 := storeU64_ok_pure hb4
        have hRb4 : KernelRel2 d m fB fS s b4 := by
          rw [hsb4]; exact hRb2.trans (KernelRel2.of_accUnchanged hL ((hWrSub64 b2 8 2 (by decide)).trans (hWrSub64 _ 16 _ (by decide))))
        have hRbB4 : (b4.readU64 (m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
          rw [hRb4.mktMeta.2.2.2]; exact hRewBps
        have hSpb4 : b4.stackSp = b2.stackSp := by rw [hsb4]; rfl
        have hSpB4Hi : b4.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSpb4]; exact hSpB2Hi
        obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4
        have ⟨hRtc, hsptc⟩ := compiled_tradeCore_rel hL.swap hRbB4 (by rw [hSpb4]; exact stack_lo_const3072 hSpLo hSpB2) hSpB4Hi hb5
        have hSpB5 : s.stackSp.toNat - 1608 ≤ b5.stackSp.toNat := by rw [hSpb4] at hsptc; exact stack_sub_trans hSpB2 hsptc
        exact hStep3 b5 _ (hRb4.trans hRtc.swap) hSpB5 kb5
      · simp only [hRS, ↓reduceIte] at kb2
        by_cases hRB : remB > 0
        · simp only [hRB, ↓reduceIte] at kb2
          obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have hsb3 := storeU64_ok_pure hb3; subst b3
          obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have hsb4 := storeU64_ok_pure hb4
          have hRb4 : KernelRel2 d m fB fS s b4 := by
            rw [hsb4]; exact hRb2.trans (KernelRel2.of_accUnchanged hL ((hWrSub64 b2 8 3 (by decide)).trans (hWrSub64 _ 16 _ (by decide))))
          have hRbB4 : (b4.readU64 (m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
            rw [hRb4.mktMeta.2.2.2]; exact hRewBps
          have hSpb4 : b4.stackSp = b2.stackSp := by rw [hsb4]; rfl
          have hSpB4Hi : b4.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSpb4]; exact hSpB2Hi
          obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4
          have ⟨hRtc, hsptc⟩ := compiled_tradeCore_rel hL hRbB4 (by rw [hSpb4]; exact stack_lo_const3072 hSpLo hSpB2) hSpB4Hi hb5
          have hSpB5 : s.stackSp.toNat - 1608 ≤ b5.stackSp.toNat := by rw [hSpb4] at hsptc; exact stack_sub_trans hSpB2 hsptc
          exact hStep3 b5 _ (hRb4.trans hRtc) hSpB5 kb5
        · simp only [hRB, ↓reduceIte] at kb2
          have hS3 : (if rem1 > 0 then do storeU64 subArgs 8 0; storeU64 subArgs 16 rem1; Program.tradeCore d m fB fS subArgs else pure ()) b2 = .ok () s' := by
            simpa only [rem1, hR1, ↓reduceIte] using kb2
          exact hStep3 b2 rem1 hRb2 (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hSpB2) hS3
    · simp only [rem1] at hR1
      simp only [hR1, ↓reduceIte] at hb0
      cases hb0; exact ⟨hRb0, Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hspb0⟩
  -- Step 1 (optional Mode 1 close):
  have hK13 : (do
      if cBoth > 0 then
        storeU64 subArgs 8 1
        storeU8  subArgs 9 awc
        storeU64 subArgs 16 cBoth
        Program.tradeCore d m fS fB subArgs
      let rem1 := qty - cBoth
      let mut rem2 := rem1
      if rem1 > 0 then
        let remS ← Program.legCloseCapU64 m fS mid SIDE_LONG
        let remB ← Program.legCloseCapU64 m fB mid SIDE_SHORT
        if remS > 0 then
          let cHo := if rem1 < remS then rem1 else remS
          storeU64 subArgs 8 2
          storeU64 subArgs 16 cHo
          Program.tradeCore d m fS fB subArgs
          rem2 := rem1 - cHo
        else if remB > 0 then
          let cHo := if rem1 < remB then rem1 else remB
          storeU64 subArgs 8 3
          storeU64 subArgs 16 cHo
          Program.tradeCore d m fB fS subArgs
          rem2 := rem1 - cHo
      if rem2 > 0 then
        storeU64 subArgs 8 0
        storeU64 subArgs 16 rem2
        Program.tradeCore d m fB fS subArgs) s13 = .ok () s' := k13
  by_cases hCb : cBoth > 0
  · simp only [hCb, ↓reduceIte] at hK13
    obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim hK13; have hsc1 := storeU64_ok_pure hc1; subst c1
    obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1; have hsc2 := storeU8_ok_pure hc2; subst c2
    obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim kc2; have hsc3 := storeU64_ok_pure hc3
    have hRc3 : KernelRel2 d m fB fS s c3 := by
      rw [hsc3]; exact hR013.trans (KernelRel2.of_accUnchanged hL
        (((hWrSub64 s13 8 1 (by decide)).trans (hWrSub8 _ 9 awc (by decide))).trans (hWrSub64 _ 16 cBoth (by decide))))
    have hRbC3 : (c3.readU64 (m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
      rw [hRc3.mktMeta.2.2.2]; exact hRewBps
    have hSpc3 : c3.stackSp = s13.stackSp := by rw [hsc3]; rfl
    have hSpC3Hi : c3.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSpc3]; exact Nat.le_trans hU013.stackLe hSpHi
    obtain ⟨_, c4, hc4, kc4⟩ := bind_ok_elim kc3
    have ⟨hRtc, hsptc⟩ := compiled_tradeCore_rel hL.swap hRbC3 (by rw [hSpc3]; exact stack_lo_const3072 hSpLo hsp13) hSpC3Hi hc4
    have hSpC4 : s.stackSp.toNat - 824 ≤ c4.stackSp.toNat := by rw [hSpc3] at hsptc; exact stack_sub_trans hsp13 hsptc
    exact hStep2 c4 (hRc3.trans hRtc.swap) hSpC4 kc4
  · simp only [hCb, ↓reduceIte] at hK13
    exact hStep2 s13 hR013 (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hsp13) hK13

end Percolator.UserSecurity
