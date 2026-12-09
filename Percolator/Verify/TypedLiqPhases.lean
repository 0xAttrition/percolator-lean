/-
  Percolator.Verify.TypedLiqPhases

  Modular phases of `Percolator.Core.TradeAndLiqOps.handleLiquidate`, proved on the compiled kernels
  (`SvmState` level, exact `MemStackOr` footprints) plus the chain-level SPL fee composition.

  * Phase 1 `liq_peel_phases`: unpack → settle → freshness loop → pre-fee reads (`liqPostFresh_split`)
    → fee block → mode dispatch `liqTail`, with `liqTail_mode0` identifying the `mode ≠ 1` dispatch with
    Phase 3's `mode0Phase`.
  * Phase 2 `liq_fee_phase_preserves` (state level: `DexBucketsConserved`, `PflMmExactRead`, `MktGlobalInv`,
    authority keys) and `liq_fee_phase_spl` (chain level, via `VaultXfer.spl_signed_transfer_debit_or_credit`).
  * Phase 3 `liq_mode0_phase_preserves` (`WINDDOWN` close or active ADL/OI, then `debitLegRaw`/`freeLegIfEmpty`).

  Not discharged here (named, see the commit message): invariant transport across `settleAndRefreshLeg`
  (its `hRW` binder is unsatisfiable upstream), the `VerifyStable` frame of the freshness loop, `s ⟶ sIn`
  prefix frames, bundle account metadata / `PFrame`, `StackRoom sFresh 64`, mode 1, lifting
  `commitTx … sFee` to the final state.
-/
import LeanSVM
import Percolator.Layout
import Percolator.Core.Kernels
import Percolator.Core.TradeAndLiqOps
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedKernelInvPfl
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedLiqMeta

namespace Percolator.Verify.TypedLiqPhases

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedChainComposition (MktGlobalInv DexBucketsConserved mktFrozenFields)

/-- Mode-0 proportional-OI/ADL block on an `ACTIVE` market (literal copy of the `else` arm of
    `handleLiquidate`'s mode dispatch). -/
def adlActive (mData : Ptr) (side : UInt8) (rawClose : UInt64) : SolanaM Unit := do
  let oiL ← Market.get_oiLong mData
  let oiS ← Market.get_oiShort mData
  let rL  ← Market.get_rawBasisLong mData
  let rS  ← Market.get_rawBasisShort mData
  let minOi := if oiL < oiS then oiL else oiS
  let oiSide  := if side == SIDE_LONG then oiL else oiS
  let rawSide := if side == SIDE_LONG then rL  else rS
  let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
  let eff := if effProp < minOi then effProp else minOi
  let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
  let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
  let remOi := minOi - eff
  let sameSideRem := if side == SIDE_LONG then rL' else rS'
  let belowFloor :=
    (eff == minOi && sameSideRem > 0) ||
    (eff < minOi &&
     ((rL' > 0 && (← deriveAdlU64 remOi rL') < ADL_MIN) ||
      (rS' > 0 && (← deriveAdlU64 remOi rS') < ADL_MIN)))
  if belowFloor then
    Market.set_status mData STATUS_WINDDOWN
    if side == SIDE_LONG then
      closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
    else
      closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
  else
    let oiL' := oiL - eff
    let oiS' := oiS - eff
    SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
    Market.set_oiLong mData oiL'
    Market.set_oiShort mData oiS'
    Market.set_rawBasisLong mData rL'
    Market.set_rawBasisShort mData rS'
    Market.set_adlLong mData (← deriveAdlU64 oiL' rL')
    Market.set_adlShort mData (← deriveAdlU64 oiS' rS')

/-- `adlActive` with the join-point continuation `k` appended after the last store (this is how the compiled
    handler sequences the victim-leg debit / free after the ADL block). -/
def adlActiveK (mData : Ptr) (side : UInt8) (rawClose : UInt64) (k : SolanaM Unit) : SolanaM Unit := do
  let oiL ← Market.get_oiLong mData
  let oiS ← Market.get_oiShort mData
  let rL  ← Market.get_rawBasisLong mData
  let rS  ← Market.get_rawBasisShort mData
  let minOi := if oiL < oiS then oiL else oiS
  let oiSide  := if side == SIDE_LONG then oiL else oiS
  let rawSide := if side == SIDE_LONG then rL  else rS
  let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
  let eff := if effProp < minOi then effProp else minOi
  let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
  let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
  let remOi := minOi - eff
  let sameSideRem := if side == SIDE_LONG then rL' else rS'
  let belowFloor :=
    (eff == minOi && sameSideRem > 0) ||
    (eff < minOi &&
     ((rL' > 0 && (← deriveAdlU64 remOi rL') < ADL_MIN) ||
      (rS' > 0 && (← deriveAdlU64 remOi rS') < ADL_MIN)))
  if belowFloor then
    Market.set_status mData STATUS_WINDDOWN
    if side == SIDE_LONG then
      closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
    else
      closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
  else
    let oiL' := oiL - eff
    let oiS' := oiS - eff
    SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
    Market.set_oiLong mData oiL'
    Market.set_oiShort mData oiS'
    Market.set_rawBasisLong mData rL'
    Market.set_rawBasisShort mData rS'
    Market.set_adlLong mData (← deriveAdlU64 oiL' rL')
    Market.set_adlShort mData (← deriveAdlU64 oiS' rS')
  k

theorem ite_bind_solana {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]

theorem adlActiveK_eq (mData : Ptr) (side : UInt8) (rawClose : UInt64) (k : SolanaM Unit) :
    adlActiveK mData side rawClose k = (adlActive mData side rawClose >>= fun _ => k) := by
  unfold adlActiveK adlActive
  simp only [bind_assoc, ite_bind_solana]

set_option hygiene false in
/-- `M`-struct setter step that also threads `StackRoom` through the (stack-neutral) store. -/
local macro "setMs " L:ident : tactic => `(tactic| (bd; have hsp := storeU64_sp hk; obtain ⟨r, w⟩ := $L _ _ _ _ f.vm hk; rw [c.rm] at r; have c := c.wM f (by decide) (by decide) r w; have hSp := sr_of_sp hSp hsp))

/-- Tail of `adlActive`: guard + six stores (parameterised by the joined values). -/
def adlTail (mData : Ptr) (oiL' oiS' rL' rS' : UInt64) : SolanaM Unit := do
  SolanaM.require (decide (oiL' ≤ rL') && decide (oiS' ≤ rS')) PErr.invalidParams
  Market.set_oiLong mData oiL'
  Market.set_oiShort mData oiS'
  Market.set_rawBasisLong mData rL'
  Market.set_rawBasisShort mData rS'
  let a ← deriveAdlU64 oiL' rL'
  Market.set_adlLong mData a
  let b ← deriveAdlU64 oiS' rS'
  Market.set_adlShort mData b

theorem adlTail_inv {d m p lp : Ptr} (f : Frame d m p lp) {s0 s1 s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s1 d m p lp D M H L) (hSp : StackRoom s1 16)
    (hI : MktGlobalInv M) (oiL' oiS' rL' rS' : UInt64)
    (h : adlTail m oiL' oiS' rL' rS' s1 = .ok () s') :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  unfold adlTail at h
  bd
  obtain ⟨-, hs⟩ := (require_ok_iff _ _ _ _ _).mp hk
  have hs' := hs.symm; subst hs'
  setMs Market.read_after_set_oiLong
  setMs Market.read_after_set_oiShort
  setMs Market.read_after_set_rawBasisLong
  setMs Market.read_after_set_rawBasisShort
  bd
  obtain ⟨-, hA, hst⟩ := deriveAdlU64_spec (hSp.mono (by omega)) hk
  have c := c.stackOnly f hst.2.1
  have hSp := StackStep.room_after (need := 8) (k := 8) (hSp.mono (by omega)) hst.1
  setMs Market.read_after_set_adlLong
  bd
  obtain ⟨-, hB, hst2⟩ := deriveAdlU64_spec hSp hk
  have c := c.stackOnly f hst2.2.1
  obtain ⟨r, w⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm h
  rw [c.rm] at r
  have c := c.wM f (by decide) (by decide) r w
  exact ⟨_, c, ⟨UInt64.le_iff_toNat_le.mpr (by rw [c_adl_one]; exact hA),
    UInt64.le_iff_toNat_le.mpr (by rw [c_adl_one]; exact hB), h3, h4, h5, h6⟩, rfl⟩

/-- `adlTail` lowers the stack pointer by at most `16` bytes. -/
theorem adlTail_stack (m : Ptr) (oiL' oiS' rL' rS' : UInt64) {s s' : SvmState} (hSp : StackRoom s 16)
    (h : adlTail m oiL' oiS' rL' rS' s = .ok () s') : StackStep s s' 16 := by
  unfold adlTail at h
  obtain ⟨_, s1, hk1, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, hs1⟩ := (require_ok_iff _ _ _ _ _).mp hk1
  have hs1' := hs1.symm; subst hs1'
  obtain ⟨_, s2, hk2, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
  obtain ⟨_, s3, hk3, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
  obtain ⟨_, s4, hk4, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
  obtain ⟨_, s5, hk5, h5⟩ := (bind_ok_iff _ _ _ _ _).mp h4
  obtain ⟨a, s6, hk6, h6⟩ := (bind_ok_iff _ _ _ _ _).mp h5
  have e2 := storeU64_sp hk2
  have e3 := storeU64_sp hk3
  have e4 := storeU64_sp hk4
  have e5 := storeU64_sp hk5
  have hR5 : StackRoom s5 16 := sr_of_sp (sr_of_sp (sr_of_sp (sr_of_sp hSp e2) e3) e4) e5
  obtain ⟨-, -, hst⟩ := deriveAdlU64_spec (hR5.mono (by omega)) hk6
  obtain ⟨_, s7, hk7, h7⟩ := (bind_ok_iff _ _ _ _ _).mp h6
  have e7 := storeU64_sp hk7
  have hR7 : StackRoom s7 8 := sr_of_sp (StackStep.room_after (need := 8) (k := 8) hR5 hst.1) e7
  obtain ⟨b, s8, hk8, h8⟩ := (bind_ok_iff _ _ _ _ _).mp h7
  obtain ⟨-, -, hst2⟩ := deriveAdlU64_spec hR7 hk8
  have e9 := storeU64_sp h8
  have q1 : StackStep s5 s7 8 := StackStep.of_sp hst.1 e7
  have q2 : StackStep s7 s' 8 := StackStep.of_sp hst2.1 e9
  have q3 := StackStep.trans q1 q2
  have e25 : s5.stackSp = s.stackSp := by rw [e5, e4, e3, e2]
  exact StackStep.of_eq e25 q3

/-- `deriveAdlU64` followed by the `adl` store lowers the stack by at most `8`. -/
theorem adl_store_step (oi r : UInt64) (m adlOff : UInt64) {s s' : SvmState} (hSp : StackRoom s 8)
    (h : (do storeU64 m adlOff (← deriveAdlU64 oi r) : SolanaM Unit) s = .ok () s') : StackStep s s' 8 := by
  obtain ⟨a, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, -, hst⟩ := deriveAdlU64_spec hSp hk
  exact StackStep.of_sp hst.1 (storeU64_sp h2)

/-- Tail of the wind-down `closeSingleLegSide`: three stores and one `deriveAdlU64`. -/
theorem cs_tail (m oiOff rawOff adlOff oiRed oi r' : UInt64) {s s' : SvmState} (hSp : StackRoom s 8)
    (h : (do let oi' ← checkedSub64 oi oiRed
             storeU64 m oiOff oi'
             storeU64 m rawOff r'
             storeU64 m adlOff (← deriveAdlU64 oi' r') : SolanaM Unit) s = .ok () s') : StackStep s s' 8 := by
  obtain ⟨oi', s1, hk1, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, -, -, hs1⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hk1
  have hs1' := hs1.symm; subst hs1'
  obtain ⟨_, s2, hk2, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
  have e2 := storeU64_sp hk2
  obtain ⟨_, s3, hk3, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
  have e3 := storeU64_sp hk3
  exact StackStep.of_eq (by rw [e3, e2]) (adl_store_step _ _ _ _ (sr_of_sp (sr_of_sp hSp e2) e3) h3)

/-- `closeSingleLegSide` lowers the stack pointer by at most `16` bytes. -/
theorem closeSingleLegSide_stack (m oiOff rawOff adlOff rawB : UInt64) (w : Bool) {s s' : SvmState}
    (hSp : StackRoom s 16) (h : closeSingleLegSide m oiOff rawOff adlOff rawB w s = .ok () s') :
    StackStep s s' 16 := by
  unfold closeSingleLegSide at h
  obtain ⟨oi, s1, hk1, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, hs1⟩ := (loadU64_ok_iff _ _ _ _ _).mp hk1
  have hs1' := hs1.symm; subst hs1'
  obtain ⟨r, s2, hk2, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
  obtain ⟨-, hs2⟩ := (loadU64_ok_iff _ _ _ _ _).mp hk2
  have hs2' := hs2.symm; subst hs2'
  cases w
  · simp only [Bool.not_false, ↓reduceIte] at h2
    obtain ⟨_, s3, hk3, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
    obtain ⟨-, hs3⟩ := (require_ok_iff _ _ _ _ _).mp hk3
    have hs3' := hs3.symm; subst hs3'
    obtain ⟨r', s4, hk4, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
    obtain ⟨-, -, -, hs4⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hk4
    have hs4' := hs4.symm; subst hs4'
    obtain ⟨_, s5, hk5, h5⟩ := (bind_ok_iff _ _ _ _ _).mp h4
    have e5 := storeU64_sp hk5
    have hq := StackStep.of_eq e5 (adl_store_step _ _ _ _ (sr_of_sp (hSp.mono (by omega)) e5) h5)
    exact ⟨by have := hq.1; omega, hq.2⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
    obtain ⟨r', s3, hk3, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
    obtain ⟨-, -, -, hs3⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hk3
    have hs3' := hs3.symm; subst hs3'
    by_cases c1 : (oi == 0 || r == 0) = true
    · simp only [c1, ↓reduceIte] at h3
      obtain ⟨_, s4, hk4, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
      obtain ⟨-, hs⟩ := (pure_ok_iff _ _ _ _).mp hk4
      have hs' := hs.symm; subst hs'
      have := cs_tail m oiOff rawOff adlOff _ oi r' (hSp.mono (by omega)) h4
      exact ⟨by have := this.1; omega, this.2⟩
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h3
      by_cases c2 : (rawB == r) = true
      · simp only [c2, ↓reduceIte] at h3
        obtain ⟨_, s4, hk4, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
        obtain ⟨-, hs⟩ := (pure_ok_iff _ _ _ _).mp hk4
        have hs' := hs.symm; subst hs'
        have := cs_tail m oiOff rawOff adlOff _ oi r' (hSp.mono (by omega)) h4
        exact ⟨by have := this.1; omega, this.2⟩
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at h3
        obtain ⟨oiRed, s4, hk4, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
        obtain ⟨-, -, hst⟩ := mulDiv64_step (hSp.mono (by omega)) hk4
        have hR4 := StackStep.room_after (need := 8) (k := 8) (hSp.mono (by omega)) hst.1
        exact StackStep.trans hst.1 (cs_tail m oiOff rawOff adlOff oiRed oi r' hR4 h4)

theorem stackLe {s1 s2 s3 s4 : SvmState} (h1 : StackStep s1 s2 8) (h2 : StackStep s2 s3 8)
    (h3 : StackStep s3 s4 8) : StackStep s1 s4 24 := (h1.trans h2).trans h3

theorem adlActive_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {s0 s1 s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s1 d m p (legPtrAt p slotIdx) D M H L) (hSp : StackRoom s1 48)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D) (side : UInt8) (rawClose : UInt64)
    (h : adlActive m side rawClose s1 = .ok () s') :
    ∃ M', Ctx s0 s' d m p (legPtrAt p slotIdx) D M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M ∧
      StackStep s1 s' 40 := by
  have f := pf.leg hi
  unfold adlActive at h
  gtM Market.get_oiLong_ok_iff
  gtM Market.get_oiShort_ok_iff
  gtM Market.get_rawBasisLong_ok_iff
  gtM Market.get_rawBasisShort_ok_iff
  dsimp only at h
  obtain ⟨eP, sP, hP, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, hst⟩ := proportionalOiForRawU64_spec (hSp.mono (by omega)) hP
  have c1 := c.stackOnly f hst.2.1
  have hSp1 := StackStep.room_after (need := 40) (k := 8) (hSp.mono (by omega)) hst.1
  obtain ⟨rL', s3, hk3, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h1
  obtain ⟨hle1, hv1, hn1, hs3⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hk3
  subst hs3
  obtain ⟨rS', s4, hk4, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
  obtain ⟨hle2, hv2, hn2, hs4⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hk4
  subst hs4
  clear h h1 h3 hP hk3 hk4
  obtain ⟨a1, s5, hk5, h5⟩ := (bind_ok_iff _ _ _ _ _).mp h4
  obtain ⟨-, -, hst5⟩ := deriveAdlU64_spec (hSp1.mono (by omega)) hk5
  have c5 := c1.stackOnly f hst5.2.1
  have hSp5 := StackStep.room_after (need := 24) (k := 8) (hSp1.mono (by omega)) hst5.1
  obtain ⟨a2, s6, hk6, h6⟩ := (bind_ok_iff _ _ _ _ _).mp h5
  obtain ⟨-, -, hst6⟩ := deriveAdlU64_spec (hSp5.mono (by omega)) hk6
  have c6 := c5.stackOnly f hst6.2.1
  have hSp6 := StackStep.room_after (need := 16) (k := 8) (hSp5.mono (by omega)) hst6.1
  have hSt6 : StackStep s1 s6 24 := stackLe hst.1 hst5.1 hst6.1
  generalize hmn : (if M.oiLong < M.oiShort then M.oiLong else M.oiShort) = mn at h6
  generalize heff : (if eP < mn then eP else mn) = eff at h6
  by_cases hbf : (((eff == mn) && decide ((if (side == SIDE_LONG) = true then rL' else rS') > 0)) ||
    (decide (eff < mn) && (decide (rL' > 0) && decide (a1 < ADL_MIN) || decide (rS' > 0) && decide (a2 < ADL_MIN)))) = true
  · simp only [hbf, ↓reduceIte] at h6
    obtain ⟨_, s7, hk7, h7⟩ := (bind_ok_iff _ _ _ _ _).mp h6
    have hsp7 := storeU8_sp hk7
    obtain ⟨r7, w7⟩ := Market.read_after_set_status m STATUS_WINDDOWN s6 s7 f.vm hk7
    rw [c6.rm] at r7
    have c7 := c6.wM f (by decide) (by decide) r7 w7
    have hSp7 : StackRoom s7 16 := sr_of_sp hSp6 hsp7
    have hI7 : MktGlobalInv { M with status := STATUS_WINDDOWN } :=
      ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1,
        fun hs => absurd hs (by decide : STATUS_WINDDOWN ≠ STATUS_RESOLVED)⟩
    have hClose : (if (side == SIDE_LONG) = true
        then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
        else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true) s7 = .ok () s' := h7
    obtain ⟨M', cClose, hK, -⟩ :=
      closeSingleLegSide_preserves_inv pf hi (side == SIDE_LONG) rawClose true s7 s' c7.rd c7.rm c7.rh c7.rl
        hSp7 hI7 hC hClose
    have hStClose : StackStep s7 s' 16 := by
      cases hSL : (side == SIDE_LONG)
      · simp only [hSL, Bool.false_eq_true, ↓reduceIte] at hClose
        exact closeSingleLegSide_stack _ _ _ _ _ _ hSp7 hClose
      · simp only [hSL, ↓reduceIte] at hClose
        exact closeSingleLegSide_stack _ _ _ _ _ _ hSp7 hClose
    refine ⟨M', ⟨cClose.rd, cClose.rm, cClose.rh, cClose.rl, MemStackOr.trans_same c7.w cClose.w⟩,
      hK.1, hK.2.1, (StackStep.of_sp hSt6 hsp7).trans hStClose⟩
  · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h6
    obtain ⟨M', c', hM', hA'⟩ := adlTail_inv f c6 hSp6 hI _ _ _ _ h6
    exact ⟨M', c', hM', hA', hSt6.trans (adlTail_stack _ _ _ _ _ hSp6 h6)⟩

/-! ### Shared phase-conclusion shape -/

/-- The three state predicates carried by every liquidation phase. -/
def LiqInv (d m p : Ptr) (s : SvmState) : Prop :=
  MktGlobalInv (Market.read s m) ∧ DexBucketsConserved (Dex.read s d) ∧ PflMmExactRead s p

/-- What every liquidation phase guarantees: under `LiqInv` the post-state satisfies `LiqInv` with unchanged
    market authority keys, and memory changed only inside the `Dex`/`Market`/portfolio footprint (plus the stack). -/
def LiqKeeps (d m p : Ptr) (s s' : SvmState) : Prop :=
  LiqInv d m p s → LiqInv d m p s' ∧ mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) ∧
    MemStackOr s s' (PflFoot d m p)

theorem LiqKeeps.refl (d m p : Ptr) (s : SvmState) : LiqKeeps d m p s s :=
  fun h => ⟨h, rfl, MemStackOr.refl _ _⟩

theorem LiqKeeps.trans {d m p : Ptr} {s1 s2 s3 : SvmState} (h1 : LiqKeeps d m p s1 s2)
    (h2 : LiqKeeps d m p s2 s3) : LiqKeeps d m p s1 s3 := fun h => by
  obtain ⟨i2, k2, w2⟩ := h1 h
  obtain ⟨i3, k3, w3⟩ := h2 i2
  exact ⟨i3, k3.trans k2, MemStackOr.trans_same w2 w3⟩

/-- A `PflKernelInv` step (credit/debit/…, writing only `activeLegs` in the market) is a `LiqKeeps` step. -/
theorem LiqKeeps.of_pfl {d m p : Ptr} {s s' : SvmState} (h : PflKernelInv d m p s s') : LiqKeeps d m p s s' := by
  obtain ⟨hP, hD, ⟨a, hM⟩, hW⟩ := h
  refine fun ⟨hI, hC, hPf⟩ => ⟨⟨?_, ?_, hP hPf⟩, ?_, hW⟩
  · rw [hM]; exact hI
  · rw [hD]; exact hC
  · rw [hM]; rfl

/-- A context step that only changes the market and leaves `Dex`/header/leg bit-for-bit unchanged is a
    `LiqKeeps` step as soon as the market record keeps its invariant and authority keys. -/
theorem LiqKeeps.of_mktCtx {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {s s' : SvmState} {M' : Market}
    (c : Ctx s s' d m p (legPtrAt p slotIdx) (Dex.read s d) M' (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p slotIdx)))
    (hK : LiqInv d m p s → MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields (Market.read s m)) :
    LiqKeeps d m p s s' := by
  intro hInv
  obtain ⟨hI', hA⟩ := hK hInv
  obtain ⟨-, hC, hPf⟩ := hInv
  have hs := legSum_upd Leg.lockedMm pf hi c
  rw [c.rl] at hs
  refine ⟨⟨c.rm ▸ hI', c.rd ▸ hC, ?_⟩, c.rm ▸ hA, MemStackOr.weaken (fun x hx => wall_pflFoot pf hi hx) c.w⟩
  unfold PflMmExactRead legSumRead sumLockedMm at *
  rw [c.rh]; omega

/-! ### Phase 3: mode-0 branch -/

/-- The mode-0 branch of `handleLiquidate` (market-status dispatch) followed by the victim-leg debit / free. -/
def mode0Phase (mData fData : Ptr) (slotIdx : UInt64) (side : UInt8) (rawClose curSlot : UInt64) :
    SolanaM Unit := do
  if (← Market.get_status mData) == STATUS_WINDDOWN then
    if side == SIDE_LONG then
      closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
    else
      closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
  else
    adlActive mData side rawClose
  debitLegRaw mData fData slotIdx rawClose curSlot
  freeLegIfEmpty fData slotIdx

/-- The `debitLegRaw` + `freeLegIfEmpty` tail. -/
theorem debitFree_keeps {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (rawClose curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s 40)
    (h : (do debitLegRaw m p slotIdx rawClose curSlot
             freeLegIfEmpty p slotIdx : SolanaM Unit) s = .ok () s') :
    LiqKeeps d m p s s' := by
  obtain ⟨u, s1, hk1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have k1 := LiqKeeps.of_pfl (debitLegRaw_preserves_inv pf hi s s1 hSp hk1)
  have k2 : LiqKeeps d m p s1 s' := by
    obtain ⟨hP, -, hD, hM, hH, -, hW⟩ := freeLegIfEmpty_preserves_lockedMm pf hi s1 s' h2
    refine fun ⟨hI, hC, hPf⟩ => ⟨⟨?_, ?_, hP hPf⟩, ?_, ?_⟩
    · rw [hM]; exact hI
    · rw [hD]; exact hC
    · rw [hM]
    · refine MemStackOr.weaken (fun x hx => ?_) hW
      have fi := pf.leg hi
      have hL := legPtrAt_toNat pf hi
      refine Or.inr (Or.inr ?_)
      unfold inSpan at hx ⊢
      have : Leg.size.toNat = 104 := rfl
      have : PflOff.size.toNat = 976 := rfl
      omega
  exact k1.trans k2

/-- **Phase 3 (`liq_mode0_phase_preserves`)**: the mode-0 ADL/OI branch (`WINDDOWN` single-leg close or the active
    proportional OI reduction with `deriveAdlU64`, `ADL_MIN` dust snap and the six market stores), followed by
    `debitLegRaw` and `freeLegIfEmpty`, preserves `MktGlobalInv`, the market authority keys,
    `DexBucketsConserved` and the victim's `PflMmExact`, writing only inside the `Dex`/`Market`/portfolio footprint. -/
theorem liq_mode0_phase_preserves {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (side : UInt8) (rawClose curSlot : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 128)
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () s') :
    LiqKeeps d m p s s' := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p slotIdx)) := Ctx.init
  unfold mode0Phase at h
  obtain ⟨st, s1, hk1, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hv1, hs1⟩ := (Market.get_status_ok_iff _ _ _ _).mp hk1
  have hs1' := hs1.symm; subst hs1'
  -- common wrapper for the three market-update arms
  have wrap : ∀ {sB : SvmState}, LiqKeeps d m p s sB → StackStep s sB 48 →
      (do debitLegRaw m p slotIdx rawClose curSlot
          freeLegIfEmpty p slotIdx : SolanaM Unit) sB = .ok () s' → LiqKeeps d m p s s' := fun {sB} kB stB hB =>
    kB.trans (debitFree_keeps pf hi rawClose curSlot (StackStep.room_after (need := 40) (k := 48)
      (hSp.mono (by omega)) stB) hB)
  -- a `closeSingleLegSide` arm (either side, wind-down flag set)
  have closeArm : ∀ (sideLong : Bool) {sB : SvmState},
      (if sideLong then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
       else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true) s
        = .ok () sB → LiqKeeps d m p s sB ∧ StackStep s sB 48 := by
    intro sideLong sB hc
    refine ⟨?_, ?_⟩
    · intro hInv
      obtain ⟨hI, hC, -⟩ := id hInv
      obtain ⟨M', c2, hK, -⟩ := closeSingleLegSide_preserves_inv pf hi sideLong rawClose true s sB rfl rfl rfl rfl
        (hSp.mono (by omega)) hI hC hc
      exact LiqKeeps.of_mktCtx pf hi c2 (fun _ => ⟨hK.1, hK.2.1⟩) hInv
    · cases sideLong
      · have := closeSingleLegSide_stack _ _ _ _ _ _ (hSp.mono (by omega)) hc
        exact ⟨by have := this.1; omega, this.2⟩
      · have := closeSingleLegSide_stack _ _ _ _ _ _ (hSp.mono (by omega)) hc
        exact ⟨by have := this.1; omega, this.2⟩
  by_cases hw : (st == STATUS_WINDDOWN) = true
  · simp only [hw, ↓reduceIte] at h1
    by_cases hl : (side == SIDE_LONG) = true
    · simp only [hl, ↓reduceIte] at h1
      obtain ⟨u, sB, hkc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
      obtain ⟨k, stp⟩ := closeArm true (sB := sB) hkc
      exact wrap k stp h2
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨u, sB, hkc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
      obtain ⟨k, stp⟩ := closeArm false (sB := sB) hkc
      exact wrap k stp h2
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨u, sB, hkc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
    intro hInv
    obtain ⟨hI, hC, -⟩ := id hInv
    obtain ⟨M', c2, hM', hA', stA⟩ := adlActive_inv pf hi c (hSp.mono (by omega)) hI hC side rawClose hkc
    exact wrap (LiqKeeps.of_mktCtx pf hi c2 (fun _ => ⟨hM', hA'⟩))
      ⟨by have := stA.1; omega, stA.2⟩ h2 hInv

/-! ### Phase 2: fee / CPI block -/

open Percolator.Core.TradeAndLiqOps in
/-- The liquidation-fee block of `handleLiquidate` (literal copy): debit the victim's free capital / leg lock,
    debit the dex `C` and `V` buckets, then the vault-PDA-signed SPL fee transfer to `liqTok`. -/
def liqFeeBlock (dData fData lp : Ptr) (freeCap legLock liqFee : UInt64)
    (tokProg vaultPda mint liqTok dexKeyPtr : Ptr) : SolanaM Unit := do
  if liqFee > 0 then
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    if feeFree > 0 then
      PortfolioHeader.set_capital fData (freeCap - feeFree)
    if feeLock > 0 then
      Leg.set_lockedMm lp (legLock - feeLock)
      let _ ← PortfolioHeader.sub_totalLockedMm fData feeLock
    let _ ← Dex.sub_totalCapital dData liqFee
    let _ ← Dex.sub_vaultBalance dData liqFee
    let dec  ← Dex.get_decimals dData
    let bump ← Dex.get_vaultBump dData
    LeanSVM.CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
      TAG_DEX_VAULT dexKeyPtr bump

/-- The two dex-bucket debits and the two reads that feed the SPL transfer. -/
theorem dexSubs_spec {d m p lp : Ptr} (f : Frame d m p lp) {s0 s1 sF : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s1 d m p lp D M H L) (fee : UInt64)
    (T : UInt8 → UInt8 → SolanaM Unit)
    (h : (do let _ ← Dex.sub_totalCapital d fee
             let _ ← Dex.sub_vaultBalance d fee
             let dec ← Dex.get_decimals d
             let bump ← Dex.get_vaultBump d
             T dec bump : SolanaM Unit) s1 = .ok () sF) :
    ∃ sD : SvmState, Ctx s0 sD d m p lp ({ D with totalCapital := D.totalCapital - fee, vaultBalance := D.vaultBalance - fee } : Dex) M H L ∧
      fee.toNat ≤ D.totalCapital.toNat ∧ fee.toNat ≤ D.vaultBalance.toNat ∧
      sD.stackSp = s1.stackSp ∧ T D.decimals D.vaultBump sD = .ok () sF := by
  bd
  have e1 : _ := subU64At_sp hk
  obtain ⟨r, rv, rn, ro, w⟩ := Dex.read_after_sub_totalCapital _ _ _ _ _ _ f.vd hk
  rw [c.rd] at r rv rn ro
  have c := c.wD f (by decide) (by decide) r w
  bd
  have e2 : _ := subU64At_sp hk
  obtain ⟨r', rv', rn', ro', w'⟩ := Dex.read_after_sub_vaultBalance _ _ _ _ _ _ f.vd hk
  rw [c.rd] at r' rv' rn' ro'
  have c := c.wD f (by decide) (by decide) r' w'
  getD Dex.get_decimals_ok_iff
  getD Dex.get_vaultBump_ok_iff
  exact ⟨_, c, ro, ro', by rw [e2, e1], h⟩

/-- The fee amount charged against free capital (the rest comes out of the victim leg's lock). -/
def feeFreeOf (liqFee freeCap : UInt64) : UInt64 := if liqFee < freeCap then liqFee else freeCap

/-- Dex record after the fee: `C` and `V` both drop by the fee. -/
def feeDex (D : Dex) (fee : UInt64) : Dex :=
  { D with totalCapital := D.totalCapital - fee, vaultBalance := D.vaultBalance - fee }


theorem liqFeeBlock_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ (sD : SvmState) (H' : PortfolioHeader) (L' : Leg),
      Ctx s sD d m p (legPtrAt p slotIdx) (feeDex (Dex.read s d) liqFee) (Market.read s m) H' L' ∧
      H'.capital.toNat + (feeFreeOf liqFee freeCap).toNat = freeCap.toNat ∧
      H'.totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      L'.lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat = legLock.toNat ∧
      liqFee.toNat ≤ (Dex.read s d).totalCapital.toNat ∧ liqFee.toNat ≤ (Dex.read s d).vaultBalance.toNat ∧
      sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p slotIdx)) := Ctx.init
  unfold liqFeeBlock at h
  by_cases hf : liqFee > 0
  · right
    simp only [hf, ↓reduceIte] at h
    refine ⟨UInt64.lt_iff_toNat_lt.mp hf, ?_⟩
    have hff : (if liqFee < freeCap then liqFee else freeCap) = feeFreeOf liqFee freeCap := rfl
    rw [hff] at h
    -- arithmetic on the split `liqFee = feeFree + feeLock`
    have hffN : (feeFreeOf liqFee freeCap).toNat = min liqFee.toNat freeCap.toNat := by
      unfold feeFreeOf
      by_cases hl : liqFee < freeCap
      · simp only [hl, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hl; omega
      · have : ¬ liqFee.toNat < freeCap.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
        simp only [hl, ↓reduceIte]; omega
    have hflN : (liqFee - feeFreeOf liqFee freeCap).toNat = liqFee.toNat - (feeFreeOf liqFee freeCap).toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have hLockLe : (liqFee - feeFreeOf liqFee freeCap).toNat ≤ legLock.toNat := by omega
    generalize hFF : feeFreeOf liqFee freeCap = ff at h
    rw [hFF] at hffN hflN hLockLe
    by_cases hA : ff > 0
    · simp only [hA, ↓reduceIte] at h
      bd
      have e1 : _ := storeU64_sp hk
      obtain ⟨r, w⟩ := PortfolioHeader.read_after_set_capital _ _ _ _ f.vp hk
      rw [c.rh] at r
      have c := c.wH f (by decide) (by decide) r w
      by_cases hB : (liqFee - ff) > 0
      · simp only [hB, ↓reduceIte] at h
        bd
        have e2 : _ := storeU64_sp hk
        obtain ⟨r2, w2⟩ := Leg.read_after_set_lockedMm _ _ _ _ f.vl hk
        rw [c.rl] at r2
        have c := c.wL f (by decide) (by decide) r2 w2
        bd
        have e3 : _ := subU64At_sp hk
        obtain ⟨r3, rv3, rn3, ro3, w3⟩ := PortfolioHeader.read_after_sub_totalLockedMm _ _ _ _ _ _ f.vp hk
        rw [c.rh] at r3 rv3 rn3 ro3
        have c := c.wH f (by decide) (by decide) r3 w3
        have ro3' : (liqFee - ff).toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat := ro3
        obtain ⟨sD, c', ro1, ro2, esp, hT⟩ := dexSubs_spec f c _ _ h
        refine ⟨sD, _, _, c', ?_, ?_, ?_, ro1, ro2, by rw [esp, e3, e2, e1], hT⟩
        · show (freeCap - ff).toNat + ff.toNat = freeCap.toNat
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
        · show ((PortfolioHeader.read s p).totalLockedMm - (liqFee - ff)).toNat + (liqFee - ff).toNat =
            (PortfolioHeader.read s p).totalLockedMm.toNat
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ro3')]; omega
        · show (legLock - (liqFee - ff)).toNat + (liqFee - ff).toNat = legLock.toNat
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLockLe)]; omega
      · simp only [hB, ↓reduceIte] at h
        have hfl0 : liqFee - ff = 0 :=
          UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos (fun hn => hB (UInt64.lt_iff_toNat_lt.mpr hn)))
        obtain ⟨sD, c', ro1, ro2, esp, hT⟩ := dexSubs_spec f c _ _ h
        refine ⟨sD, _, _, c', ?_, ?_, ?_, ro1, ro2, by rw [esp, e1], hT⟩
        · show (freeCap - ff).toNat + ff.toNat = freeCap.toNat
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
        · rw [hfl0]; simp
        · rw [hfl0, ← hL]; simp
    · have hff0 : ff = 0 :=
        UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos (fun hn => hA (UInt64.lt_iff_toNat_lt.mpr hn)))
      simp only [hA, ↓reduceIte] at h
      by_cases hB : (liqFee - ff) > 0
      · simp only [hB, ↓reduceIte] at h
        bd
        have e2 : _ := storeU64_sp hk
        obtain ⟨r2, w2⟩ := Leg.read_after_set_lockedMm _ _ _ _ f.vl hk
        rw [c.rl] at r2
        have c := c.wL f (by decide) (by decide) r2 w2
        bd
        have e3 : _ := subU64At_sp hk
        obtain ⟨r3, rv3, rn3, ro3, w3⟩ := PortfolioHeader.read_after_sub_totalLockedMm _ _ _ _ _ _ f.vp hk
        rw [c.rh] at r3 rv3 rn3 ro3
        have c := c.wH f (by decide) (by decide) r3 w3
        have ro3' : (liqFee - ff).toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat := ro3
        obtain ⟨sD, c', ro1, ro2, esp, hT⟩ := dexSubs_spec f c _ _ h
        refine ⟨sD, _, _, c', ?_, ?_, ?_, ro1, ro2, by rw [esp, e3, e2], hT⟩
        · rw [hff0, ← hH]; simp
        · show ((PortfolioHeader.read s p).totalLockedMm - (liqFee - ff)).toNat + (liqFee - ff).toNat =
            (PortfolioHeader.read s p).totalLockedMm.toNat
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ro3')]; omega
        · show (legLock - (liqFee - ff)).toNat + (liqFee - ff).toNat = legLock.toNat
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLockLe)]; omega
      · simp only [hB, ↓reduceIte] at h
        have hfl0 : liqFee - ff = 0 :=
          UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos (fun hn => hB (UInt64.lt_iff_toNat_lt.mpr hn)))
        obtain ⟨sD, c', ro1, ro2, esp, hT⟩ := dexSubs_spec f c _ _ h
        refine ⟨sD, _, _, c', ?_, ?_, ?_, ro1, ro2, esp, hT⟩
        · rw [hff0, ← hH]; simp
        · rw [hfl0]; simp
        · rw [hfl0, ← hL]; simp
  · left
    simp only [hf, ↓reduceIte] at h
    obtain ⟨-, hs⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos (fun hn => hf (UInt64.lt_iff_toNat_lt.mpr hn))), hs⟩

/-- **Phase 2 (`liq_fee_phase_preserves`), state level.**  Either the fee is `0` and nothing happens, or the
    debit half of the fee block moves the state to `sD` such that
    * `DexBucketsConserved` holds again (`C` and `V` both drop by exactly `liqFee`),
    * `PflMmExactRead` holds again (`totalLockedMm` and the victim leg's `lockedMm` both drop by `feeLock`),
    * `MktGlobalInv` and the market authority keys are untouched,
    * only the `Dex`/`Market`/portfolio footprint (plus stack) changed and the stack pointer is unchanged,
    and the remaining action is exactly the vault-PDA-signed `tokenTransferCheckedSigned` of `liqFee` from `sD`. -/
theorem liq_fee_phase_preserves {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hInv : LiqInv d m p s)
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ sD : SvmState,
      LiqInv d m p sD ∧ mktFrozenFields (Market.read sD m) = mktFrozenFields (Market.read s m) ∧
      MemStackOr s sD (PflFoot d m p) ∧ sD.stackSp = s.stackSp ∧
      (Dex.read sD d).totalCapital.toNat + liqFee.toNat = (Dex.read s d).totalCapital.toNat ∧
      (Dex.read sD d).vaultBalance.toNat + liqFee.toNat = (Dex.read s d).vaultBalance.toNat ∧
      (PortfolioHeader.read sD p).totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      (Leg.read sD (legPtrAt p slotIdx)).lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        legLock.toNat ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  rcases liqFeeBlock_spec pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h with h0 | ⟨hpos, sD, H', L', c, hcap, htl, hlk, hC, hV, hsp, hT⟩
  · exact Or.inl h0
  · right
    obtain ⟨hI, hD, hP⟩ := hInv
    have hs := legSum_upd Leg.lockedMm pf hi c
    rw [c.rl] at hs
    have hVal : (feeDex (Dex.read s d) liqFee).totalCapital.toNat = (Dex.read s d).totalCapital.toNat - liqFee.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hC)
    have hVal2 : (feeDex (Dex.read s d) liqFee).vaultBalance.toNat = (Dex.read s d).vaultBalance.toNat - liqFee.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hV)
    refine ⟨hpos, sD, ⟨?_, ?_, ?_⟩, ?_, MemStackOr.weaken (fun x hx => wall_pflFoot pf hi hx) c.w, hsp, ?_, ?_, ?_, ?_, hT⟩
    · rw [c.rm]; exact hI
    · rw [c.rd]
      unfold DexBucketsConserved at hD ⊢
      unfold feeDex at hVal hVal2 ⊢
      simp only at hVal hVal2 ⊢
      omega
    · unfold PflMmExactRead legSumRead sumLockedMm at hP ⊢
      rw [c.rh]
      have hLn := congrArg UInt64.toNat hL
      omega
    · rw [c.rm]
    · rw [c.rd]; unfold feeDex at hVal ⊢; simp only at hVal ⊢; omega
    · rw [c.rd]; unfold feeDex at hVal2 ⊢; simp only at hVal2 ⊢; omega
    · rw [c.rh]; exact htl
    · rw [c.rl]; exact hlk

/-! ### Phase 1: structural peel of `handleLiquidate` -/

section Peel

open Percolator.Core.TradeAndLiqOps Percolator.Core.Kernels

/-- Fee block with continuation (literal copy of the post-check `handleLiquidate` fee arm). -/
def liqFeeThen (dex victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (freeCap legLock liqFee : UInt64) (tail : SolanaM Unit) : SolanaM Unit := do
  if liqFee > 0 then
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    if feeFree > 0 then
      PortfolioHeader.set_capital (AccountView.dataPtr victim) (freeCap - feeFree)
    if feeLock > 0 then
      Leg.set_lockedMm lp (legLock - feeLock)
      let _ ← PortfolioHeader.sub_totalLockedMm (AccountView.dataPtr victim) feeLock
    let _ ← Dex.sub_totalCapital (AccountView.dataPtr dex) liqFee
    let _ ← Dex.sub_vaultBalance (AccountView.dataPtr dex) liqFee
    let dec ← Dex.get_decimals (AccountView.dataPtr dex)
    let bump ← Dex.get_vaultBump (AccountView.dataPtr dex)
    LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault liqFee dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump
  tail

theorem liqFeeThen_eq (dex victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (freeCap legLock liqFee : UInt64) (tail : SolanaM Unit) :
    liqFeeThen dex victim liqTok mint vault tokProg lp freeCap legLock liqFee tail =
      (liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) >>= fun _ => tail) := by
  unfold liqFeeThen liqFeeBlock
  by_cases hf : liqFee > 0
  · simp only [hf, ↓reduceIte]
    by_cases hA : (if liqFee < freeCap then liqFee else freeCap) > 0 <;>
    by_cases hB : (liqFee - if liqFee < freeCap then liqFee else freeCap) > 0 <;>
      simp only [hA, hB, ↓reduceIte, bind_assoc]
  · simp only [hf, ↓reduceIte, pure_bind]

theorem sideEffQty_stepOK (mData : Ptr) (side : UInt8) (rawB r : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 8) (h : sideEffQty mData side rawB s = .ok r s') : StepOK s s' 8 := by
  unfold sideEffQty at h
  obtain ⟨oi, s1, h1, hB⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, hs1⟩ := (loadU64_ok_iff _ _ _ _ _).mp h1
  have hs1' := hs1.symm; subst hs1'
  obtain ⟨raw, s2, h2, hC⟩ := (bind_ok_iff _ _ _ _ _).mp hB
  obtain ⟨-, hs2⟩ := (loadU64_ok_iff _ _ _ _ _).mp h2
  have hs2' := hs2.symm; subst hs2'
  exact (effQtyCeil_step hSp hC).2

theorem sideCloseCap_stepOK (mData : Ptr) (side : UInt8) (rawB r : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 8) (h : sideCloseCap mData side rawB s = .ok r s') : StepOK s s' 8 := by
  unfold sideCloseCap at h
  obtain ⟨oi, s1, h1, hB⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, hs1⟩ := (loadU64_ok_iff _ _ _ _ _).mp h1
  have hs1' := hs1.symm; subst hs1'
  obtain ⟨raw, s2, h2, hC⟩ := (bind_ok_iff _ _ _ _ _).mp hB
  obtain ⟨-, hs2⟩ := (loadU64_ok_iff _ _ _ _ _).mp h2
  have hs2' := hs2.symm; subst hs2'
  exact legCloseCap_step hSp hC

/-- Everything after the freshness loop up to (and including) the mode dispatch `tail`. -/
def liqPostFresh (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) : SolanaM Unit := do
  let avail ← checkedAdd64 freeCap legLock
  let eq ← checkedAdd64 avail posPnl
  SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
  SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
  let mark ← Market.get_markPrice (AccountView.dataPtr mkt)
  let closeEff ← sideEffQty (AccountView.dataPtr mkt) side rawClose
  let notional ← mulDiv64Ceil closeEff mark POS_SCALE
  let maxFee ← mulDiv64 notional (← Market.get_liqFeeBps (AccountView.dataPtr mkt)) BPS_DEN
  let fee := if maxFee < avail then maxFee else avail
  if remRaw > 0 then
    let minMm ← Market.get_minMm (AccountView.dataPtr mkt)
    let mmBps ← Market.get_mmBps (AccountView.dataPtr mkt)
    let isLong := side == SIDE_LONG
    let oiSide ← loadU64 (AccountView.dataPtr mkt) (if isLong then Market.oiLongOff else Market.oiShortOff)
    let rawSide ← loadU64 (AccountView.dataPtr mkt) (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
    let remEff ← effQtyCeil remRaw oiSide rawSide
    let remCap ← legCloseCap remRaw oiSide rawSide
    let remMm ← computeMarginWithAdlFloor remEff oiSide rawSide mark mmBps minMm
    let postEq ← checkedAdd64 (avail - fee) posPnl
    SolanaM.require (remCap > 0 && remEff > 0 && avail - fee > 0 && postEq ≥ remMm && remMm ≥ minMm) PErr.invalidParams
  liqFeeThen dex victim liqTok mint vault tokProg lp freeCap legLock fee tail

theorem liqPostFresh_split (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) {s0 sPost : SvmState} (hSp : StackRoom s0 64)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock legMm
      shortfall mode side tail s0 = .ok () sPost) :
    ∃ (liqFee : UInt64) (sFeeIn sFee : SvmState), StepOK s0 sFeeIn 56 ∧
      Percolator.Verify.TypedLiqMeta.MPq s0 sFeeIn ∧
      liqFee.toNat ≤ freeCap.toNat + legLock.toNat ∧ (mode = 1 ∨ 0 < shortfall.toNat) ∧
      liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
      tail sFee = .ok () sPost := by
  unfold liqPostFresh at h
  obtain ⟨avail, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hn1, -, hAvN, hs1⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h1
  have hs1' := hs1.symm; subst hs1'
  obtain ⟨eq, s2, h3, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h2
  obtain ⟨-, -, -, hs2⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h3
  have hs2' := hs2.symm; subst hs2'
  obtain ⟨_, s3, h5, h6⟩ := (bind_ok_iff _ _ _ _ _).mp h4
  obtain ⟨-, hs3⟩ := (require_ok_iff _ _ _ _ _).mp h5
  have hs3' := hs3.symm; subst hs3'
  obtain ⟨_, s4, h7, h8⟩ := (bind_ok_iff _ _ _ _ _).mp h6
  obtain ⟨hMode, hs4⟩ := (require_ok_iff _ _ _ _ _).mp h7
  have hs4' := hs4.symm; subst hs4'
  have hModeP : mode = 1 ∨ 0 < shortfall.toNat := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hMode
    rcases hMode with hm | hm
    · exact Or.inl hm
    · exact Or.inr (UInt64.lt_iff_toNat_lt.mp hm)
  obtain ⟨mark, s5, h9, h10⟩ := (bind_ok_iff _ _ _ _ _).mp h8
  obtain ⟨-, hs5⟩ := (Market.get_markPrice_ok_iff _ _ _ _).mp h9
  have hs5' := hs5.symm; subst hs5'
  obtain ⟨closeEff, s6, h11, h12⟩ := (bind_ok_iff _ _ _ _ _).mp h10
  have st6 := sideEffQty_stepOK _ _ _ _ (hSp.mono (by omega)) h11
  have m6 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (Percolator.Verify.TypedLiqMeta.mp_sEff _ _ _) h11
  obtain ⟨notional, s7, h13, h14⟩ := (bind_ok_iff _ _ _ _ _).mp h12
  obtain ⟨-, -, st7⟩ := mulDiv64Ceil_step (StackStep.room_after (need := 8) (k := 8) (hSp.mono (by omega)) st6.1) h13
  have m7 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (SvmMetaPres.mdc _ _ _) h13
  obtain ⟨bps, s8, h15, h16⟩ := (bind_ok_iff _ _ _ _ _).mp h14
  obtain ⟨-, hs8⟩ := (Market.get_liqFeeBps_ok_iff _ _ _ _).mp h15
  have hs8' := hs8.symm; subst hs8'
  obtain ⟨maxFee, s9, h17, h18⟩ := (bind_ok_iff _ _ _ _ _).mp h16
  have st67 := StepOK.trans st6 st7
  have hR9 : StackRoom s7 8 := StackStep.room_after (need := 8) (k := 16) (hSp.mono (by omega)) st67.1
  obtain ⟨-, -, st9⟩ := mulDiv64_step hR9 h17
  have m9 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (SvmMetaPres.md _ _ _) h17
  have st24 := StepOK.trans st67 st9
  have hR24 : StackRoom s9 40 := StackStep.room_after (need := 40) (k := 24) (hSp.mono (by omega)) st24.1
  have hFeeLe : (if maxFee < avail then maxFee else avail).toNat ≤ freeCap.toNat + legLock.toNat := by
    by_cases hl : maxFee < avail
    · simp only [hl, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hl; omega
    · simp only [hl, ↓reduceIte]; omega
  generalize (if maxFee < avail then maxFee else avail) = fee at h18 hFeeLe
  have fin : ∀ {sB : SvmState}, StepOK s0 sB 56 → Percolator.Verify.TypedLiqMeta.MPq s0 sB →
      liqFeeThen dex victim liqTok mint vault tokProg lp freeCap legLock fee tail sB = .ok () sPost →
      ∃ (liqFee : UInt64) (sFeeIn sFee : SvmState), StepOK s0 sFeeIn 56 ∧
        Percolator.Verify.TypedLiqMeta.MPq s0 sFeeIn ∧
        liqFee.toNat ≤ freeCap.toNat + legLock.toNat ∧ (mode = 1 ∨ 0 < shortfall.toNat) ∧
        liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
          tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
        tail sFee = .ok () sPost := by
    intro sB hst hmp hx
    rw [liqFeeThen_eq] at hx
    obtain ⟨u, sFee, hblk, htail⟩ := (bind_ok_iff _ _ _ _ _).mp hx
    exact ⟨fee, sB, sFee, hst, hmp, hFeeLe, hModeP, hblk, htail⟩
  by_cases hr : remRaw > 0
  · simp only [hr, ↓reduceIte] at h18
    obtain ⟨minMm, s10, h19, h20⟩ := (bind_ok_iff _ _ _ _ _).mp h18
    obtain ⟨-, hs10⟩ := (Market.get_minMm_ok_iff _ _ _ _).mp h19
    have hs10' := hs10.symm; subst hs10'
    obtain ⟨mmBps, s11, h21, h22⟩ := (bind_ok_iff _ _ _ _ _).mp h20
    obtain ⟨-, hs11⟩ := (Market.get_mmBps_ok_iff _ _ _ _).mp h21
    have hs11' := hs11.symm; subst hs11'
    obtain ⟨oiSide, s11a, h22a, h22b⟩ := (bind_ok_iff _ _ _ _ _).mp h22
    obtain ⟨-, hs11a⟩ := (loadU64_ok_iff _ _ _ _ _).mp h22a
    have hs11a' := hs11a.symm; subst hs11a'
    obtain ⟨rawSide, s11b, h22c, h22d⟩ := (bind_ok_iff _ _ _ _ _).mp h22b
    obtain ⟨-, hs11b⟩ := (loadU64_ok_iff _ _ _ _ _).mp h22c
    have hs11b' := hs11b.symm; subst hs11b'
    obtain ⟨remEff, s12, h23, h24⟩ := (bind_ok_iff _ _ _ _ _).mp h22d
    obtain ⟨-, st12⟩ := effQtyCeil_spec (hR24.mono (by omega)) h23
    have m12 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (Percolator.Verify.TypedLiqMeta.mp_eqc _ _ _) h23
    obtain ⟨remCap, s13, h25, h26⟩ := (bind_ok_iff _ _ _ _ _).mp h24
    have hR12 : StackRoom s12 32 := StackStep.room_after (need := 32) (k := 8) (hR24.mono (by omega)) st12.1
    obtain ⟨-, st13⟩ := legCloseCap_spec (hR12.mono (by omega)) h25
    have m13 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (Percolator.Verify.TypedLiqMeta.mp_lcc _ _ _) h25
    obtain ⟨remMm, s14, h27, h28⟩ := (bind_ok_iff _ _ _ _ _).mp h26
    have hR13 : StackRoom s13 16 := StackStep.room_after (need := 16) (k := 8) (hR12.mono (by omega)) st13.1
    obtain ⟨-, st14⟩ := computeMarginWithAdlFloor_spec hR13 h27
    have m14 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (Percolator.Verify.TypedLiqMeta.mp_cmaf _ _ _ _ _ _) h27
    obtain ⟨postEq, s15, h29, h30⟩ := (bind_ok_iff _ _ _ _ _).mp h28
    obtain ⟨-, -, -, hs15⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h29
    have hs15' := hs15.symm; subst hs15'
    obtain ⟨_, s16, h31, h32⟩ := (bind_ok_iff _ _ _ _ _).mp h30
    obtain ⟨-, hs16⟩ := (require_ok_iff _ _ _ _ _).mp h31
    have hs16' := hs16.symm; subst hs16'
    have stB := ((st24.trans st12).trans st13).trans st14
    exact fin ⟨by have := stB.1.1; have := stB.1.2; exact ⟨by omega, this⟩, stB.2⟩
      ((((m6.trans m7).trans m9).trans m12).trans m13 |>.trans m14) h32
  · simp only [hr, ↓reduceIte] at h18
    exact fin ⟨⟨by have := st24.1.1; omega, st24.1.2⟩, st24.2⟩ ((m6.trans m7).trans m9) h18

local macro "peel " h:ident " with " v:ident st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

local macro "skipStep " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

local macro "passCheck " h:ident " with " hc:ident : tactic =>
  `(tactic| obtain ⟨$hc, $h⟩ := LeanSVM.Verify.bind_require_ok $h)

local macro "readByte " h:ident : tactic =>
  `(tactic| have $h := LeanSVM.Verify.bind_loadU8_ok $h)

local macro "readWord " h:ident : tactic =>
  `(tactic| have $h := LeanSVM.Verify.bind_loadU64_ok $h)

private theorem ifRun {α : Type} {p : Prop} [Decidable p] {a b : SolanaM α}
    {s t : SvmState} {v : α} (h : (if p then a else b) s = .ok v t) :
    (p ∧ a s = .ok v t) ∨ (¬ p ∧ b s = .ok v t) := by
  by_cases hp : p
  · exact Or.inl ⟨hp, by simpa [hp] using h⟩
  · exact Or.inr ⟨hp, by simpa [hp] using h⟩

/-- The victim-leg debit followed by the free-if-empty step (the join point of the mode dispatch). -/
def debitFreeK (mData fData : Ptr) (slotIdx rawClose curSlot : UInt64) : SolanaM Unit := do
  debitLegRaw mData fData slotIdx rawClose curSlot
  freeLegIfEmpty fData slotIdx

/-- The mode dispatch of `handleLiquidate` (mode 1 takeover inline; mode 0 = status dispatch / ADL), each arm
    followed by the debit/free join point (literal structure of the compiled handler). -/
def liqTail (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (mode side : UInt8)
    (rawClose curSlot mid freshCtx slotIdx : UInt64) : SolanaM Unit := do
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl
  if mode == 1 then
    SolanaM.require (shortfall == 0) PErr.insufficientMargin
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    let liqPfl   ← AccountView.nextCursor tokProg
    let liqOwner ← AccountView.nextCursor liqPfl
    requireNonDup liqPfl PErr.aliasedAccounts
    requireNonDup liqOwner PErr.aliasedAccounts
    requireSigner liqOwner; requireWritable liqPfl
    requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
    checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
    let lData := AccountView.dataPtr liqPfl
    PortfolioHeader.require_dex lData (AccountView.keyPtr dex) PErr.dexMismatch
    PortfolioHeader.require_owner lData (AccountView.keyPtr liqOwner) PErr.ownerMismatch
    let oiSide ← if side == SIDE_LONG then Market.get_oiLong mData else Market.get_oiShort mData
    SolanaM.require (oiSide > 0) PErr.adlHaircutActive
    let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
    let liqLp := legPtrAt lData liqSlot
    let liqSide ← Leg.get_side liqLp
    SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
    let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false
    creditLegRaw mData lData liqSlot side rawClose curSlot
    requirePortfolioIm lData freshCtx curSlot
    debitFreeK mData fData slotIdx rawClose curSlot
  else
    if (← Market.get_status mData) == STATUS_WINDDOWN then
      if side == SIDE_LONG then
        closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
      else
        closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
      debitFreeK mData fData slotIdx rawClose curSlot
    else
      adlActiveK mData side rawClose (debitFreeK mData fData slotIdx rawClose curSlot)

/-- For `mode ≠ 1` the dispatch is exactly Phase 3's `mode0Phase`. -/
theorem liqTail_mode0 (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (mode side : UInt8)
    (rawClose curSlot mid freshCtx slotIdx : UInt64) (hm : ¬ mode = 1) :
    liqTail dex mkt pfl tokProg progId n shortfall mode side rawClose curSlot mid freshCtx slotIdx =
      mode0Phase (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx side rawClose curSlot := by
  unfold liqTail
  have hm' : ¬ (mode == 1) = true := by simpa using hm
  simp only [hm', Bool.false_eq_true, ↓reduceIte, adlActiveK_eq]
  unfold mode0Phase debitFreeK
  rfl

/-- `m` can succeed from some state with result `v`. -/
def Run {α : Type} (m : SolanaM α) (v : α) : Prop := ∃ s s' : SvmState, m s = .ok v s'

/-- The close quantity chosen by `handleLiquidate` (bankruptcy / zero / oversize request ⟹ full leg). -/
def liqRawClose (shortfall freeCap legLock reqQty rawB : UInt64) : UInt64 :=
  if (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true
  then rawB else reqQty

/-- **Phase 1 (`liq_peel_phases`)**: structural peel of `handleLiquidate` into
    unpack → settle (`sIn ⟶ sSettle`) → freshness loop (`sFresh0 ⟶ sFresh`) → pre-fee reads (`sFresh ⟶ sFeeIn`)
    → fee block (`sFeeIn ⟶ sFee`) → mode dispatch `liqTail` (`sFee ⟶ sPost`).  The post-fresh half is stated
    under the premise `StackRoom sFresh 64` (nothing yet bounds the stack drop of settle / the freshness loop). -/
theorem liq_peel_phases {input : Ptr} {s sPost : SvmState}
    (h : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sFresh0 sFresh : SvmState),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed ∧
      mode ≤ 1 ∧ Run (Input.numAccounts input) n ∧ Run (loadOptU8 slice.ptr slice.len 1) mode ∧
      Run (loadOptU64 slice.ptr slice.len 2) reqQty ∧ Run Percolator.Core.Kernels.getClockSlot curSlot ∧
      Run (Market.get_marketId (AccountView.dataPtr mkt)) mid ∧
      Run (findLegLoop (AccountView.dataPtr victim) mid 0) slotIdx ∧ slotIdx < MAX_LEGS ∧
      Run (Leg.get_side (legPtrAt (AccountView.dataPtr victim) slotIdx)) side ∧ side ≠ SIDE_FLAT ∧
      Run (Leg.get_rawBasis (legPtrAt (AccountView.dataPtr victim) slotIdx)) rawB ∧ 0 < rawB.toNat ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        slotIdx curSlot (mode == 0) sIn = .ok shortfall sSettle ∧
      Run (stackAlloc 40) freshCtx ∧
      checkAllLegsFreshLoop (AccountView.dataPtr victim) freshCtx curSlot 0 false sFresh0 = .ok () sFresh ∧
      (StackRoom sFresh 64 →
        ∃ (liqFee : UInt64) (sFeeIn sFee : SvmState), StepOK sFresh sFeeIn 56 ∧
          liqFee.toNat ≤ (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
            (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat ∧
          (mode = 1 ∨ 0 < shortfall.toNat) ∧
          liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim)
            (legPtrAt (AccountView.dataPtr victim) slotIdx)
            (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
            (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm liqFee
            tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
          liqTail dex mkt victim tokProg pid n shortfall mode side
            (liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
              (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB)
            curSlot mid freshCtx slotIdx sFee = .ok () sPost) := by
  unfold handleLiquidate at h
  peel h with accounts parsed hParse
  rcases accounts with ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩
  dsimp only at h
  peel h with n sn hn
  peel h with mode sm hmode
  passCheck h with hMode
  peel h with reqQty sq hq
  skipStep h -- DEX, market and portfolio account checks
  skipStep h -- market DEX association
  skipStep h -- portfolio DEX association
  skipStep h -- vault and mint
  skipStep h -- liquidator destination differs from vault
  readByte h
  passCheck h with hActive
  peel h with curSlot afterClock hClock
  skipStep h -- oracle freshness
  peel h with mid sMid hMid
  peel h with i located hLocate -- find victim's leg
  passCheck h with hIndex
  skipStep h -- leg market key
  peel h with side sSide hSide
  peel h with rawB sRaw hRaw
  passCheck h with hOpen
  peel h with shortfall settled hSettle -- settle victim
  peel h with freeCap s1 hCap
  obtain ⟨hFreeCap, hs1⟩ := (PortfolioHeader.get_capital_ok_iff _ _ _ _).mp hCap
  have hs1' := hs1.symm; subst hs1'
  peel h with legLock s2 hLock
  obtain ⟨hLegLock, hs2⟩ := (Leg.get_lockedMm_ok_iff _ _ _ _).mp hLock
  have hs2' := hs2.symm; subst hs2'
  peel h with legMm s3 hMm
  obtain ⟨-, hs3⟩ := (Leg.get_cachedMm_ok_iff _ _ _ _).mp hMm
  have hs3' := hs3.symm; subst hs3'
  peel h with posPnl s4 hPnl
  obtain ⟨-, hs4⟩ := (Leg.get_posPnl_ok_iff _ _ _ _).mp hPnl
  have hs4' := hs4.symm; subst hs4'
  subst hFreeCap hLegLock
  skipStep h -- market pointer array allocation
  skipStep h -- market pointer array initialization
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;>
    (first
     | passCheck h with hCount
       skipStep h
       skipStep h
     | skip) <;>
    (rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;> try skipStep h)
  all_goals
    peel h with trail trailState hTrail
    rcases trail with ⟨trailStart, trailCount⟩
    dsimp only at h
    peel h with context stContext hContext
    skipStep h
    skipStep h
    skipStep h
    skipStep h
    skipStep h
    peel h with fresh beforeFee hFresh
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
    refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, parsed, mode, side, n, reqQty, rawB, i,
      curSlot, mid, shortfall, context, _, settled, _, beforeFee, hParse, of_decide_eq_true hMode,
      ⟨_, _, hn⟩, ⟨_, _, hmode⟩, ⟨_, _, hq⟩, ⟨_, _, hClock⟩, ⟨_, _, hMid⟩, ⟨_, _, hLocate⟩,
      of_decide_eq_true hIndex, ⟨_, _, hSide⟩, hOpen.1, ⟨_, _, hRaw⟩,
      UInt64.lt_iff_toNat_lt.mp hOpen.2, hSettle, ⟨_, _, hContext⟩, hFresh, fun hRoom => ?_⟩
    obtain ⟨lf, sFeeIn, sFee, hst, -, hrest⟩ :=
      liqPostFresh_split dex mkt victim liqTok mint vault tokProg _ _ _ _ _ _ _ _ _ _
        (liqTail dex mkt victim tokProg pid n shortfall mode side _ curSlot mid context i) hRoom h
    exact ⟨lf, sFeeIn, sFee, hst, hrest⟩

end Peel

/-! ### Phase 2, chain level: the vault-PDA-signed SPL fee transfer -/

section SplHalf

open Percolator.Verify.TypedChainComposition (TypedWorld)
open Percolator.Verify.TypedCommitAndSplBridge

/-- **Phase 2 (`liq_fee_phase_spl`)**: composition of the state-level fee debit (`V' + liqFee = V`) with
    `VaultXfer.spl_signed_transfer_debit_or_credit`.  `X` is the bundled SPL transfer of the fee call
    (`sD ⟶ sF`); it is tied to the peeled call by `X.amount = liqFee` and `X.keySeedPtr = dex key pointer`
    (the call equation itself is the field `X.hOk`).  The result speaks about `commitTx … sF`, the state right
    after the fee block (lifting past the mode tail is the follow-up pass).
    * `txDexKey = w.dexKey`: the vault is debited by exactly `liqFee` (mint/owner/delegate preserved, initialised),
      `S' = S - liqFee`, `V' = V - liqFee`, hence `S + V' ≤ S' + V`;
    * `txDexKey ≠ w.dexKey`: `w.vaultKey` is never debited (credited or untouched), `w.dexKey` is untouched
      (`V' = V`), hence `S ≤ S'` and `S + V' ≤ S' + V`. -/
theorem liq_fee_phase_spl (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sD sF : SvmState}
    (X : VaultXfer w c metas signers ix hCpi sD sF) (hInv : w.Inv c)
    (hMid : ∀ (k : Pubkey) (a : ChainAcct), (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a →
      MidAgrees c metas signers ix w.progId sD k a)
    (liqFee : UInt64) (hAmt : X.amount = liqFee) (txDexKey : Pubkey)
    (hSeedKey : readPubkey sD X.keySeedPtr = txDexKey) (Vpre Vpost : Nat)
    (hV : Vpost + liqFee.toNat = Vpre)
    (hAuthA : txDexKey = w.dexKey → (metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey) :
    (txDexKey = w.dexKey →
      ∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧
        (commitTx c metas signers sF).accts w.vaultKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = 0 ∧ liqFee.toNat ≤ vA.splAmount.toNat ∧
        vA'.splAmount.toNat + liqFee.toNat = vA.splAmount.toNat ∧
        w.splBal (commitTx c metas signers sF) + liqFee.toNat = w.splBal c ∧
        w.splBal c + Vpost ≤ w.splBal (commitTx c metas signers sF) + Vpre) ∧
    (txDexKey ≠ w.dexKey →
      (metas[X.S.iAuth]'X.S.hiAuth).key ≠ w.vaultKey ∧
      (∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧
        (commitTx c metas signers sF).accts w.vaultKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = 0 ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat) ∧
      w.splBal c ≤ w.splBal (commitTx c metas signers sF) ∧
      (commitTx c metas signers sF).accts w.dexKey = c.accts w.dexKey ∧
      w.vaultBal (commitTx c metas signers sF) = w.vaultBal c ∧
      w.splBal c + w.vaultBal (commitTx c metas signers sF) ≤
        w.splBal (commitTx c metas signers sF) + w.vaultBal c) := by
  obtain ⟨hDeb, hCred⟩ := X.spl_signed_transfer_debit_or_credit hInv hMid
  refine ⟨fun hEq => ?_, fun hNe => ?_⟩
  · obtain ⟨vA, vA', h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -⟩ := hDeb (hAuthA hEq)
    rw [hAmt] at h7 h8 h9
    exact ⟨vA, vA', h1, h2, h3, h4, h5, h6, h7, by omega, h9, by omega⟩
  · obtain ⟨hA, -, vA, vA', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hCred (fun hEq => hNe (hSeedKey ▸ hEq))
    refine ⟨hA, ⟨vA, vA', h1, h2, h3, h4, h5, h6, h7⟩, h8, h9, ?_, ?_⟩
    · unfold TypedWorld.vaultBal Chain.acctOrEmpty
      rw [h9]
    · have hVe : w.vaultBal (commitTx c metas signers sF) = w.vaultBal c := by
        unfold TypedWorld.vaultBal Chain.acctOrEmpty
        rw [h9]
      omega

end SplHalf

end Percolator.Verify.TypedLiqPhases
