/-
  Exact mark-to-market eligibility and the complete solvent loss waterfall.
-/
import Percolator.Verify.TypedLiqMultiLegCover
import LeanSVM.Verify.SplTokenSpecs

namespace Percolator.Verify.TypedLiqMultiLegFinal

open LeanSVM.Verify.WireAuto.CpiBufAuto

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedLiqMultiLegCover Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedKernelInvPfl
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward

/-- The saturating gain actually credited by the settle kernel. -/
def legGainNat (L : Leg) (M : Market) : Nat := (winGain L M).toNat

/-- Bad debt after all three portfolio collateral tiers have been exhausted. -/
def legShortfallNat (H : PortfolioHeader) (L : Leg) (M : Market) : Nat :=
  legLossNat L M - (L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)

private theorem list_sum_map_le_of_all_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_sum_map_split_mem (l : List Nat) (nd : l.Nodup) (f : Nat → Nat)
    {k : Nat} (hk : k ∈ l) :
    (l.map f).sum = f k + ((l.erase k).map f).sum := by
  induction l with
  | nil => cases hk
  | cons a t ih =>
    rcases List.mem_cons.mp hk with rfl | ht
    · simp only [List.erase_cons_head, List.map_cons, List.sum_cons]
    · have ne : a ≠ k := fun h => (List.nodup_cons.mp nd).1 (h ▸ ht)
      have er : (a :: t).erase k = a :: t.erase k := by
        simp [List.erase_cons_tail, beq_iff_eq, ne]
      rw [er]
      simp only [List.map_cons, List.sum_cons]
      have hrec := ih (List.nodup_cons.mp nd).2 ht
      omega

private theorem list_sum_map_one_le (l : List Nat) (f : Nat → Nat)
    {k : Nat} (hk : k ∈ l) (hpos : 1 ≤ f k) : 1 ≤ (l.map f).sum := by
  induction l with
  | nil => cases hk
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hk with rfl | ht
    · omega
    · have := ih ht
      omega

/-- Sibling coverage localizes the portfolio breach, including an unsettled target gain. -/
theorem target_mtm_breach_of_sibling_cover {s : SvmState} {p : Ptr} {i : UInt64}
    (coh : PortfolioMarginCoherent s p) (hi : i.toNat < 8)
    (hsib : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (Leg.read s (legPtrAt p j)).cachedMm.toNat ≤
        (Leg.read s (legPtrAt p j)).lockedMm.toNat + (Leg.read s (legPtrAt p j)).posPnl.toNat)
    (gain : Nat)
    (hbreach : portfolioEquityNat s p + gain < portfolioMmNat s p) :
    legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat ∧
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        (Leg.read s (legPtrAt p i)).posPnl.toNat + gain < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
  let f : Nat → Nat := fun j =>
    (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat +
    (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat
  let g : Nat → Nat := fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat
  have hsumL : ((List.range 8).map f).sum = f i.toNat + (((List.range 8).erase i.toNat).map f).sum :=
    list_sum_map_split_mem (List.range 8) List.nodup_range f (List.mem_range.mpr hi)
  have hsumR : ((List.range 8).map g).sum = g i.toNat + (((List.range 8).erase i.toNat).map g).sum :=
    list_sum_map_split_mem (List.range 8) List.nodup_range g (List.mem_range.mpr hi)
  have hSibLe : (((List.range 8).erase i.toNat).map g).sum ≤
      (((List.range 8).erase i.toNat).map f).sum := by
    apply list_sum_map_le_of_all_le
    intro j hj
    have hnd : (List.range 8).Nodup := List.nodup_range
    have hjMem : j ∈ List.range 8 := List.mem_of_mem_erase hj
    have hjNe : j ≠ i.toNat := by
      intro eq
      subst eq
      exact (List.Nodup.not_mem_erase hnd) hj
    have hj8 : j < 8 := List.mem_range.mp hjMem
    exact hsib (UInt64.ofNat j) (Specs.ofNat_lt8 hj8) (Specs.ofNat_ne hj8 hjNe)
  have hEq : portfolioEquityNat s p =
      (PortfolioHeader.read s p).capital.toNat + ((List.range 8).map f).sum := by
    unfold portfolioEquityNat sumPosPnl
    have hl := coh.lockExact
    unfold PflMmExactRead legSumRead sumLockedMm Specs.legSum at hl
    unfold Specs.legSum
    rw [hl, Nat.add_assoc]
    exact congrArg ((PortfolioHeader.read s p).capital.toNat + ·)
      (list_sum_map_add (List.range 8)
        (fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat)
        (fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat)).symm
  have hMm : portfolioMmNat s p = ((List.range 8).map g).sum := coh.mmExact
  rw [hEq, hMm, hsumL, hsumR] at hbreach
  have hlt : (PortfolioHeader.read s p).capital.toNat + f i.toNat + gain < g i.toNat := by omega
  have hlt' : (PortfolioHeader.read s p).capital.toNat +
      (Leg.read s (legPtrAt p i)).lockedMm.toNat +
      (Leg.read s (legPtrAt p i)).posPnl.toNat + gain < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
    dsimp only [f, g] at hlt
    simp only [UInt64.ofNat_toNat] at hlt
    omega
  have hpos : 0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by omega
  exact ⟨legIsOpen_of_pos_cachedMm coh hi hpos, hpos, hlt'⟩

/-- One portfolio, market and target for both shortfall branches. No solvency branch is assumed. -/
structure MultiLegBreachLiqBundle (s : SvmState) (pfl : Ptr) (idx : UInt64)
    (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  coherent : PortfolioMarginCoherent s pfl
  index : idx.toNat < 8
  multiLeg : 2 ≤ activeLegCount s pfl
  header : PortfolioHeader.read s pfl = H
  leg : Leg.read s (legPtrAt pfl idx) = L
  mtmBreach : portfolioEquityNat s pfl + legGainNat L M < portfolioMmNat s pfl
  sibCovered : ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
    (Leg.read s (legPtrAt pfl j)).cachedMm.toNat ≤
      (Leg.read s (legPtrAt pfl j)).lockedMm.toNat + (Leg.read s (legPtrAt pfl j)).posPnl.toNat

/-- The common target is an open leg with a strictly positive maintenance requirement. -/
theorem bundle_target_breach {s : SvmState} {pfl : Ptr} {idx : UInt64}
    {M : Market} {H : PortfolioHeader} {L : Leg} (b : MultiLegBreachLiqBundle s pfl idx M H L) :
    legIsOpen L = true ∧ 0 < L.cachedMm.toNat ∧
      H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M < L.cachedMm.toNat := by
  have h := target_mtm_breach_of_sibling_cover b.coherent b.index b.sibCovered _ b.mtmBreach
  rwa [b.header, b.leg] at h

/-- Exactly the complement of positive bad debt, with all three loss-absorption tiers. -/
theorem shortfall_zero_iff_solvent (H : PortfolioHeader) (L : Leg) (M : Market) :
    legShortfallNat H L M = 0 ↔
      legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat := by
  unfold legShortfallNat
  omega

/-- The pure three-tier waterfall, using the same saturating subtractions as Core. -/
def waterfallNat (loss pnl cap lock : Nat) : Nat × Nat × Nat × Nat :=
  let pb := min loss pnl
  let fd := min (loss - pb) cap
  let ld := min (loss - pb - fd) lock
  (pb, fd, ld, loss - pb - fd - ld)

/-- Each loss unit is burned from exactly one tier or left as bad debt. -/
theorem waterfallNat_accounting (loss pnl cap lock : Nat) :
    let w := waterfallNat loss pnl cap lock
    w.1 + w.2.1 + w.2.2.1 + w.2.2.2 = loss ∧
      w.1 ≤ pnl ∧ w.2.1 ≤ cap ∧ w.2.2.1 ≤ lock ∧
      w.2.2.2 = loss - (pnl + cap + lock) := by
  unfold waterfallNat
  dsimp only
  omega

/-- No restriction to pending PnL: capital and locked margin absorb the remaining solvent loss. -/
theorem waterfallNat_solvent_equity (loss pnl cap lock : Nat)
    (solvent : loss ≤ pnl + cap + lock) :
    let w := waterfallNat loss pnl cap lock
    w.2.2.2 = 0 ∧ (cap - w.2.1) + (lock - w.2.2.1) + (pnl - w.1) + loss =
      cap + lock + pnl := by
  have h := waterfallNat_accounting loss pnl cap lock
  dsimp only at h ⊢
  omega

/-- Rebalancing preserves target equity, independently of how the loss was absorbed. -/
theorem lockFacts_target_equity {oldLock newMm cap tlm : UInt64}
    (h : LockFacts oldLock newMm cap tlm) :
    (lockRebal oldLock newMm cap tlm).2.1.toNat +
      (lockRebal oldLock newMm cap tlm).1.toNat = cap.toNat + oldLock.toNat := by
  unfold LockFacts at h
  omega

/-- The handler's eligibility guard follows from the pre-settle mark-to-market breach and
exact settlement accounting. There is no independent post-settle breach premise. -/
theorem mode1_mtm_guard {s : SvmState} {p : Ptr} {i : UInt64} {L : Leg} {M : Market}
    (coh : PortfolioMarginCoherent s p) (hi : i.toNat < 8)
    (readL : Leg.read s (legPtrAt p i) = L)
    (sibCovered : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (Leg.read s (legPtrAt p j)).cachedMm.toNat ≤
        (Leg.read s (legPtrAt p j)).lockedMm.toNat + (Leg.read s (legPtrAt p j)).posPnl.toNat)
    (mtmBreach : portfolioEquityNat s p + legGainNat L M < portfolioMmNat s p)
    (freeCap legLock posPnl newMm : UInt64)
    (fresh : L.cachedMm.toNat ≤ newMm.toNat)
    (accounting : freeCap.toNat + legLock.toNat + posPnl.toNat + legLossNat L M =
      (PortfolioHeader.read s p).capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M)
    (u : SvmState) :
    freeCap.toNat + legLock.toNat + posPnl.toNat < newMm.toNat ∧
      coreIsLiquidatableCheck freeCap legLock posPnl newMm 0 u = .ok () u := by
  obtain ⟨-, -, target⟩ := target_mtm_breach_of_sibling_cover coh hi sibCovered (legGainNat L M) mtmBreach
  rw [readL] at target
  have breach : freeCap.toNat + legLock.toNat + posPnl.toNat < newMm.toNat := by omega
  exact ⟨breach, core_isLiquidatable_check_true _ _ _ _ _ u
    (Nat.lt_trans breach (UInt64.toNat_lt _)) (Or.inr breach)⟩

/-- Pending PnL burned before touching either collateral tier. -/
def solventBurn (L : Leg) (M : Market) : UInt64 := minU (coverLossU L M) L.posPnl

/-- Shared free capital drained after the PnL firewall. -/
def solventFree (H : PortfolioHeader) (L : Leg) (M : Market) : UInt64 :=
  minU (coverLossU L M - solventBurn L M) H.capital

/-- The target's own locked margin, the last solvent collateral tier. -/
def solventLock (H : PortfolioHeader) (L : Leg) (M : Market) : UInt64 :=
  minU (coverLossU L M - solventBurn L M - solventFree H L M) L.lockedMm

/-- The exact two collateral debits credited into the market by Core. -/
def solventDebit (H : PortfolioHeader) (L : Leg) (M : Market) : UInt64 :=
  solventFree H L M + solventLock H L M

/-- UInt64 waterfall operations agree with the natural-number waterfall without modular loss. -/
theorem solvent_waterfall_toNat (H : PortfolioHeader) (L : Leg) (M : Market) :
    let w := waterfallNat (legLossNat L M) L.posPnl.toNat H.capital.toNat L.lockedMm.toNat
    (solventBurn L M).toNat = w.1 ∧
      (solventFree H L M).toNat = w.2.1 ∧
      (solventLock H L M).toNat = w.2.2.1 ∧
      (coverLossU L M - solventBurn L M - solventFree H L M - solventLock H L M).toNat = w.2.2.2 := by
  have pb : (solventBurn L M).toNat = min (legLossNat L M) L.posPnl.toNat := by
    rw [solventBurn, minU_toNat, coverLossU_toNat]
  have pbLe : (solventBurn L M).toNat ≤ (coverLossU L M).toNat := by
    rw [pb, coverLossU_toNat]
    exact Nat.min_le_left _ _
  have rem1 : (coverLossU L M - solventBurn L M).toNat =
      legLossNat L M - (solventBurn L M).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ pbLe, coverLossU_toNat]
  have fd : (solventFree H L M).toNat =
      min (legLossNat L M - (solventBurn L M).toNat) H.capital.toNat := by
    rw [solventFree, minU_toNat, rem1]
  have fdLe : (solventFree H L M).toNat ≤ (coverLossU L M - solventBurn L M).toNat := by
    rw [fd, rem1]
    exact Nat.min_le_left _ _
  have rem2 : (coverLossU L M - solventBurn L M - solventFree H L M).toNat =
      legLossNat L M - (solventBurn L M).toNat - (solventFree H L M).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ fdLe, rem1]
  have ld : (solventLock H L M).toNat =
      min (legLossNat L M - (solventBurn L M).toNat - (solventFree H L M).toNat) L.lockedMm.toNat := by
    rw [solventLock, minU_toNat, rem2]
  have ldLe : (solventLock H L M).toNat ≤
      (coverLossU L M - solventBurn L M - solventFree H L M).toNat := by
    rw [ld, rem2]
    exact Nat.min_le_left _ _
  have rem3 := UInt64.toNat_sub_of_le _ _ ldLe
  rw [rem2] at rem3
  simp only [waterfallNat]
  exact ⟨pb, by rw [fd, pb], by rw [ld, fd, pb], by rw [rem3, ld, fd, pb]⟩

/-- The compiled waterfall's bad-debt result is exactly `legShortfallNat`, in every tier. -/
theorem solvent_shortfall_toNat (H : PortfolioHeader) (L : Leg) (M : Market) :
    (coverLossU L M - solventBurn L M - solventFree H L M - solventLock H L M).toNat =
      legShortfallNat H L M := by
  have h := (solvent_waterfall_toNat H L M).2.2.2
  have a := (waterfallNat_accounting (legLossNat L M) L.posPnl.toNat
    H.capital.toNat L.lockedMm.toNat).2.2.2.2
  exact h.trans a

/-- Solvent losses cannot overflow the sum of capital debits: it is bounded by the saturating loss. -/
theorem solvent_debit_fit (H : PortfolioHeader) (L : Leg) (M : Market) :
    (solventFree H L M).toNat + (solventLock H L M).toNat < 2 ^ 64 := by
  obtain ⟨pb, fd, ld, sf⟩ := solvent_waterfall_toNat H L M
  have h := (waterfallNat_accounting (legLossNat L M) L.posPnl.toNat
    H.capital.toNat L.lockedMm.toNat).1
  have bound : legLossNat L M < 2 ^ 64 := by
    rw [← coverLossU_toNat]
    exact UInt64.toNat_lt _
  omega

/-- Full solvent loss conservation before the subsequent margin rebalance. -/
theorem solvent_firewall_equity (H : PortfolioHeader) (L : Leg) (M : Market)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat) :
    (H.capital - solventFree H L M).toNat + (L.lockedMm - solventLock H L M).toNat +
      (L.posPnl - solventBurn L M).toNat + legLossNat L M =
      H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat := by
  obtain ⟨pb, fd, ld, sf⟩ := solvent_waterfall_toNat H L M
  have h := waterfallNat_accounting (legLossNat L M) L.posPnl.toNat H.capital.toNat L.lockedMm.toNat
  have eq := waterfallNat_solvent_equity (legLossNat L M) L.posPnl.toNat
    H.capital.toNat L.lockedMm.toNat solvent
  have pbLe := h.2.1
  have fdLe := h.2.2.1
  have ldLe := h.2.2.2.1
  rw [UInt64.toNat_sub_of_le H.capital (solventFree H L M) (UInt64.le_iff_toNat_le.mpr (by omega)),
    UInt64.toNat_sub_of_le L.lockedMm (solventLock H L M) (UInt64.le_iff_toNat_le.mpr (by omega)),
    UInt64.toNat_sub_of_le L.posPnl (solventBurn L M) (UInt64.le_iff_toNat_le.mpr (by omega))]
  omega

/-- Constructive Core firewall execution over all solvent tiers. The hypotheses are resource
bounds on the actual buckets, with no pending-PnL-only loss restriction. -/
theorem solvent_firewall_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)
    (posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
    (lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (debitLe : (solventDebit H L M).toNat ≤ D.totalCapital.toNat)
    (insFit : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (totalInsFit : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (poolFit : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (resFit : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64) :
    ∃ t, settleFirewallLoss d m p lp L.posPnl (coverLossU L M) false s =
        .ok (L.posPnl - solventBurn L M, 0) t ∧
      t.stackSp = s.stackSp ∧
      Ctx s0 t d m p lp
        (TypedWindDownLosingLeg.waterfallD D M (solventBurn L M) 0 (solventDebit H L M))
        (TypedWindDownLosingLeg.waterfallM M (solventBurn L M) 0 (solventDebit H L M))
        { H with capital := H.capital - solventFree H L M,
                 totalLockedMm := H.totalLockedMm - solventLock H L M }
        { L with lockedMm := L.lockedMm - solventLock H L M } := by
  have sf : coverLossU L M - solventBurn L M - solventFree H L M - solventLock H L M = 0 := by
    apply UInt64.toNat_inj.mp
    rw [solvent_shortfall_toNat, (shortfall_zero_iff_solvent H L M).mpr solvent]
    rfl
  have buf : minU (coverLossU L M - solventBurn L M - solventFree H L M - solventLock H L M)
      M.buffer = 0 := by rw [sf, TypedLiqMultiLegCover.minU_zero_left]
  have pbLe : (solventBurn L M).toNat ≤ M.totalPosPnl.toNat := by
    have h := (solvent_waterfall_toNat H L M).1
    have le := Nat.min_le_right (legLossNat L M) L.posPnl.toNat
    change (solventBurn L M).toNat = min (legLossNat L M) L.posPnl.toNat at h
    omega
  have ldLe : (solventLock H L M).toNat ≤ H.totalLockedMm.toNat := by
    have h := (solvent_waterfall_toNat H L M).2.2.1
    have le := (waterfallNat_accounting (legLossNat L M) L.posPnl.toNat
      H.capital.toNat L.lockedMm.toNat).2.2.2.1
    omega
  simp only [solventLock, solventFree, solventBurn] at sf buf
  obtain ⟨t, run, sameSp, ct⟩ := TypedWindDownLosingLeg.settleFirewallLoss_exists f c (coverLossU L M) false
    (fun hn => hn sf |>.elim) pbLe ldLe (solvent_debit_fit H L M) debitLe
    (by change (minU _ M.buffer).toNat ≤ D.totalBuffer.toNat
        rw [buf]
        exact Nat.zero_le _)
    (by simpa only [solventDebit, solventLock, solventFree, solventBurn, buf, UInt64.toNat_zero, Nat.add_zero]
        using insFit)
    (by simpa only [solventDebit, solventLock, solventFree, solventBurn, buf, UInt64.toNat_zero, Nat.add_zero]
        using totalInsFit)
    (by simpa only [solventDebit, solventLock, solventFree, solventBurn, buf, UInt64.toNat_zero, Nat.add_zero]
        using poolFit)
    (by simpa only [solventDebit, solventLock, solventFree, solventBurn, buf, UInt64.toNat_zero, Nat.add_zero]
        using resFit)
  refine ⟨t, by simpa only [solventBurn, sf] using run, sameSp, ?_⟩
  simpa only [solventDebit, solventLock, solventFree, solventBurn, buf] using ct

/-- Records immediately after a solvent losing-leg firewall. -/
def solventD (D : Dex) (H : PortfolioHeader) (L : Leg) (M : Market) : Dex :=
  TypedWindDownLosingLeg.waterfallD D M (solventBurn L M) 0 (solventDebit H L M)

def solventM (H : PortfolioHeader) (L : Leg) (M : Market) : Market :=
  TypedWindDownLosingLeg.waterfallM M (solventBurn L M) 0 (solventDebit H L M)

def solventH (H : PortfolioHeader) (L : Leg) (M : Market) : PortfolioHeader :=
  { H with capital := H.capital - solventFree H L M,
           totalLockedMm := H.totalLockedMm - solventLock H L M }

def solventL (H : PortfolioHeader) (L : Leg) (M : Market) : Leg :=
  { L with lockedMm := L.lockedMm - solventLock H L M }

/-- Full compiled losing-leg settle, including capital and locked-margin losses, realized PnL,
and the margin rebalance. The returned accounting identity derives the later eligibility guard. -/
theorem settle_solvent_loss_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (slot : UInt64) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56)
    (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (active : M.status = STATUS_ACTIVE) (losing : kSideOf L M < L.entryK)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)
    (posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
    (lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (debitLe : (solventDebit H L M).toNat ≤ D.totalCapital.toNat)
    (insFit : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (totalInsFit : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (poolFit : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (resFit : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (fits : SyncFits (solventL H L M) (solventM H L M) (solventH H L M))
    (totPool : (solventM H L M).totalPosPnl.toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlTot : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).totalPosPnl.toNat)
    (pnlPool : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlRes : (L.posPnl - solventBurn L M).toNat ≤ (solventD D H L M).totalResidual.toNat)
    (capFit : (solventH H L M).capital.toNat + (L.posPnl - solventBurn L M).toNat +
      (solventH H L M).totalLockedMm.toNat < 2 ^ 64)
    (dexCapFit : (solventD D H L M).totalCapital.toNat + (L.posPnl - solventBurn L M).toNat < 2 ^ 64) :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i slot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧
      H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat + legLossNat L M =
        H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat ∧
      L'.cachedMm.toNat = newMarginNat L M M.mmBps ∧ L'.posPnl = 0 ∧
      L'.rawBasis = L.rawBasis ∧ L'.entryK = kSideOf L M := by
  have f := pf.leg hi
  obtain ⟨loss, a, lossRun, lossVal, lossStep⟩ := mulDiv64CeilSat_exists L.rawBasis
    (L.entryK - kSideOf L M) (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
  have lossEq : loss = coverLossU L M := by
    apply UInt64.toNat_inj.mp
    rw [coverLossU_toNat, legLossNat, ite_eq_left losing]
    exact lossVal
  subst lossEq
  have ca := c.stackOnly f lossStep.2.1
  obtain ⟨b, firewall, sameSp, cb⟩ := solvent_firewall_exists f ca solvent posLeTot lockLe debitLe
    insFit totalInsFit poolFit resFit
  have roomB : StackRoom b 40 :=
    (lossStep.1.room_after (room.mono (by omega))).of_sp_eq sameSp
  have activeB : (solventM H L M).status = STATUS_ACTIVE := active
  obtain ⟨t, nM, nI, tail, mm, im, ct, step, locks⟩ := coverFinK_exists pf hi slot (kSideOf L M)
    (L.posPnl - solventBurn L M) cb roomB activeB side risk fits totPool pnlTot pnlPool pnlRes capFit dexCapFit
  have act : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro side risk
  have run : settleAndRefreshLeg d m p i slot false s = .ok 0 t := by
    unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    rw [ite_eq_left act]
    refine bind_step (TypedMultiMarketOutageExit.load_sideSel s m L.side
      Market.kLongOff Market.kShortOff M.kLong M.kShort
      (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) ?_
    refine bind_step (fieldRun Leg.entryK c.rl) ?_
    rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl]
    rw [ite_eq_right (by simpa using UInt64.not_lt.mpr (UInt64.le_of_lt losing)),
      ite_eq_left (by simpa using losing)]
    refine bind_step lossRun (bind_step firewall ?_)
    dsimp only
    rw [ite_eq_right (by decide)]
    exact tail
  have equity := solvent_firewall_equity H L M solvent
  have rebalance := lockFacts_target_equity locks
  have capNat : ((solventH H L M).capital + (L.posPnl - solventBurn L M)).toNat =
      (solventH H L M).capital.toNat + (L.posPnl - solventBurn L M).toNat :=
    u64_add_toNat_noWrap (by omega)
  refine ⟨t, _, _, _, _, run, ct, ?_, mm, rfl, rfl, rfl⟩
  change (lockRebal _ _ _ _).2.1.toNat + (lockRebal _ _ _ _).1.toNat +
    (0 : UInt64).toNat + legLossNat L M = _
  rw [UInt64.toNat_zero, Nat.add_zero, rebalance]
  change ((H.capital - solventFree H L M) + (L.posPnl - solventBurn L M)).toNat +
    (L.lockedMm - solventLock H L M).toNat + legLossNat L M = _
  change ((H.capital - solventFree H L M) + (L.posPnl - solventBurn L M)).toNat =
    (H.capital - solventFree H L M).toNat + (L.posPnl - solventBurn L M).toNat at capNat
  rw [capNat]
  exact (by omega)

/-- The maintenance guard after a complete compiled solvent losing-leg settle. -/
theorem mode1_mtm_loss_settle_guard {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (slot : UInt64) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56)
    (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (active : M.status = STATUS_ACTIVE) (losing : kSideOf L M < L.entryK)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)
    (posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
    (lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (debitLe : (solventDebit H L M).toNat ≤ D.totalCapital.toNat)
    (insFit : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (totalInsFit : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (poolFit : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (resFit : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (fits : SyncFits (solventL H L M) (solventM H L M) (solventH H L M))
    (totPool : (solventM H L M).totalPosPnl.toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlTot : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).totalPosPnl.toNat)
    (pnlPool : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlRes : (L.posPnl - solventBurn L M).toNat ≤ (solventD D H L M).totalResidual.toNat)
    (capFit : (solventH H L M).capital.toNat + (L.posPnl - solventBurn L M).toNat +
      (solventH H L M).totalLockedMm.toNat < 2 ^ 64)
    (dexCapFit : (solventD D H L M).totalCapital.toNat + (L.posPnl - solventBurn L M).toNat < 2 ^ 64)
    (bundle : MultiLegBreachLiqBundle s p i M H L)
    (fresh : L.cachedMm.toNat ≤ newMarginNat L M M.mmBps) :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i slot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧
      H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat < L'.cachedMm.toNat ∧
      coreIsLiquidatableCheck H'.capital L'.lockedMm L'.posPnl L'.cachedMm 0 t = .ok () t := by
  obtain ⟨t, D', M', H', L', run, ct, accounting, mm, pnl, raw, entry⟩ :=
    settle_solvent_loss_exists pf hi slot c room side risk active losing solvent posLeTot lockLe debitLe
      insFit totalInsFit poolFit resFit fits totPool pnlTot pnlPool pnlRes capFit dexCapFit
  have gainZero : legGainNat L M = 0 := by
    unfold legGainNat winGain
    rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt losing))]
    rfl
  have guard := mode1_mtm_guard bundle.coherent hi bundle.leg bundle.sibCovered bundle.mtmBreach
    H'.capital L'.lockedMm L'.posPnl L'.cachedMm (mm ▸ fresh) (by
      rw [bundle.header, gainZero, Nat.add_zero]
      exact accounting) t
  exact ⟨t, D', M', H', L', run, ct, guard⟩

/-- Pending-PnL-only settlement conserves target equity including the credited gain. -/
theorem coverPosMid_accounting (L : Leg) (M : Market)
    (lossLe : legLossNat L M ≤ L.posPnl.toNat)
    (fit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64) :
    (coverPosMid L M).toNat + legLossNat L M = L.posPnl.toNat + legGainNat L M := by
  have pb : (minU (coverLossU L M) L.posPnl).toNat = legLossNat L M := by
    rw [minU_toNat, coverLossU_toNat, Nat.min_eq_left lossLe]
  have sumNat : (L.posPnl + winGain L M).toNat = L.posPnl.toNat + (winGain L M).toNat :=
    u64_add_toNat_noWrap fit
  unfold coverPosMid legGainNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), sumNat, pb]
  omega

/-- Exact equity identity for the original pending-PnL-only settle, with no post-breach premise. -/
theorem coverH1_equity (H : PortfolioHeader) (L : Leg) (M : Market) (slot nM : UInt64)
    (lossLe : legLossNat L M ≤ L.posPnl.toNat)
    (pnlFit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64)
    (capFit : H.capital.toNat + (coverPosMid L M).toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (margin : nM = UInt64.ofNat (newMarginNat L M M.mmBps))
    (locks : LockFacts L.lockedMm nM (H.capital + coverPosMid L M) H.totalLockedMm) :
    (coverH1 H L M).capital.toNat + (coverL1 H L M slot).lockedMm.toNat + legLossNat L M =
      H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M := by
  have target := lockFacts_target_equity locks
  rw [margin] at target
  have sumNat : (H.capital + coverPosMid L M).toNat = H.capital.toNat + (coverPosMid L M).toNat :=
    u64_add_toNat_noWrap (by omega)
  have pnl := coverPosMid_accounting L M lossLe pnlFit
  change (lockRebal _ _ _ _).2.1.toNat + (lockRebal _ _ _ _).1.toNat + legLossNat L M = _
  rw [target, sumNat]
  omega

/-- Every solvent tier, including gains and small losses, reaches a successful compiled settle
and passes the handler's maintenance guard without a post-settle breach assumption. -/
theorem mode1_mtm_settle_guard {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (slot : UInt64) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56)
    (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (active : M.status = STATUS_ACTIVE)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)
    (posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
    (lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (debitLe : (solventDebit H L M).toNat ≤ D.totalCapital.toNat)
    (insFit : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (totalInsFit : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (poolFit : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (resFit : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (fits : SyncFits (solventL H L M) (solventM H L M) (solventH H L M))
    (totPool : (solventM H L M).totalPosPnl.toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlTot : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).totalPosPnl.toNat)
    (pnlPool : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlRes : (L.posPnl - solventBurn L M).toNat ≤ (solventD D H L M).totalResidual.toNat)
    (capFit : (solventH H L M).capital.toNat + (L.posPnl - solventBurn L M).toNat +
      (solventH H L M).totalLockedMm.toNat < 2 ^ 64)
    (dexCapFit : (solventD D H L M).totalCapital.toNat + (L.posPnl - solventBurn L M).toNat < 2 ^ 64)
    (syncFits : SyncFits L M H)
    (totWinPool : M.totalPosPnl.toNat + (winGain L M).toNat ≤ M.realizedPool.toNat)
    (totLossPool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat + legLossNat L M)
    (pnlWinFit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64)
    (pnlMidRes : (coverPosMid L M).toNat ≤ D.totalResidual.toNat)
    (gainCapFit : H.capital.toNat + (coverPosMid L M).toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (gainDexCapFit : D.totalCapital.toNat + (coverPosMid L M).toNat < 2 ^ 64)
    (bundle : MultiLegBreachLiqBundle s p i M H L)
    (fresh : L.cachedMm.toNat ≤ newMarginNat L M M.mmBps) :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i slot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧
      H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat < L'.cachedMm.toNat ∧
      coreIsLiquidatableCheck H'.capital L'.lockedMm L'.posPnl L'.cachedMm 0 t = .ok () t := by
  by_cases lossLe : legLossNat L M ≤ L.posPnl.toNat
  · obtain ⟨t, nM, nI, run, mm, im, ct, step, locks⟩ := settle_general_exists pf hi slot c room
      side risk active syncFits lossLe posLeTot totWinPool totLossPool pnlWinFit pnlMidRes
      gainCapFit gainDexCapFit
    have bound : newMarginNat L M M.mmBps < 2 ^ 64 := by
      have h := syncFits.2.2.2.2.2.1
      omega
    have marginNat : (UInt64.ofNat (newMarginNat L M M.mmBps)).toNat = newMarginNat L M M.mmBps := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound]
    have margin : nM = UInt64.ofNat (newMarginNat L M M.mmBps) :=
      UInt64.toNat_inj.mp (mm.trans marginNat.symm)
    have equity := coverH1_equity H L M slot nM lossLe pnlWinFit gainCapFit margin locks
    have check := mode1_mtm_guard bundle.coherent hi bundle.leg bundle.sibCovered bundle.mtmBreach
      (coverH1 H L M).capital (coverL1 H L M slot).lockedMm 0
      (UInt64.ofNat (newMarginNat L M M.mmBps)) (by
        rwa [marginNat]) (by
        rw [bundle.header, UInt64.toNat_zero, Nat.add_zero]
        exact equity) t
    exact ⟨t, _, _, _, _, run, ct, check⟩
  · have losing : kSideOf L M < L.entryK := by
      by_cases hk : kSideOf L M < L.entryK
      · exact hk
      · have zero : legLossNat L M = 0 := by rw [legLossNat, ite_eq_right hk]
        exact False.elim (lossLe (zero ▸ Nat.zero_le _))
    exact mode1_mtm_loss_settle_guard pf hi slot c room side risk active losing solvent posLeTot lockLe
      debitLe insFit totalInsFit poolFit resFit fits totPool pnlTot pnlPool pnlRes capFit dexCapFit bundle fresh

/-- The fee block's account writes, including the two SPL token amount fields.
This describes a non-native, undelegated SPL transfer. -/
def LiquidationFeeFootprint (d p lp vaultTok liqTok : Ptr) (x : Ptr) : Prop :=
  inSpan (p + PflOff.capital) 8 x ∨
  inSpan (lp + LegOff.lockedMm) 8 x ∨
  inSpan (p + PflOff.totalLockedMm) 8 x ∨
  inSpan (d + DexOff.totalCapital) 8 x ∨
  inSpan (d + DexOff.vaultBalance) 8 x ∨
  LeanSVM.Verify.SplTokenSpecs.SplTransferFootprint vaultTok liqTok x

/-- The accounting prefix of the actual positive-fee branch. -/
def feeAccounting (d p lp : Ptr) (cap lock fee : UInt64) : SolanaM Unit :=
  let ff := TypedLiqPhases.feeFreeOf fee cap
  let fl := fee - ff
  (if ff > 0 then PortfolioHeader.set_capital p (cap - ff) else pure ()) >>= fun _ =>
  (if fl > 0 then do
    Leg.set_lockedMm lp (lock - fl)
    let _ ← PortfolioHeader.sub_totalLockedMm p fl
    pure ()
  else pure ()) >>= fun _ => do
    let _ ← Dex.sub_totalCapital d fee
    let _ ← Dex.sub_vaultBalance d fee
    pure ()

def feeHeader (H : PortfolioHeader) (fee : UInt64) : PortfolioHeader :=
  { H with
    capital := H.capital - TypedLiqPhases.feeFreeOf fee H.capital
    totalLockedMm := H.totalLockedMm - (fee - TypedLiqPhases.feeFreeOf fee H.capital) }

def feeLeg (H : PortfolioHeader) (L : Leg) (fee : UInt64) : Leg :=
  { L with lockedMm := L.lockedMm - (fee - TypedLiqPhases.feeFreeOf fee H.capital) }

/-- Accounting writes are confined to exactly five eight-byte fields. -/
def FeeAccountingFootprint (d p lp : Ptr) (x : Ptr) : Prop :=
  inSpan (p + PflOff.capital) 8 x ∨
  inSpan (lp + LegOff.lockedMm) 8 x ∨
  inSpan (p + PflOff.totalLockedMm) 8 x ∨
  inSpan (d + DexOff.totalCapital) 8 x ∨
  inSpan (d + DexOff.vaultBalance) 8 x

private theorem feeFree_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (ff : UInt64) :
    ∃ t, (if ff > 0 then PortfolioHeader.set_capital p (H.capital - ff) else pure ()) s = .ok () t ∧
      t.stackSp = s.stackSp ∧
      Ctx s0 t d m p lp D M { H with capital := H.capital - ff } L := by
  by_cases hp : ff > 0
  · rw [ite_eq_left hp]
    exact ctx_set_PortfolioHeader_capital f c _
  · rw [ite_eq_right hp]
    have hz := u64_eq_zero_of_not_pos hp
    exact ⟨s, rfl, rfl, by simpa only [hz, UInt64.sub_zero] using c⟩

private theorem feeLock_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (fl : UInt64) (le : fl.toNat ≤ H.totalLockedMm.toNat) :
    ∃ t, (if fl > 0 then do
        Leg.set_lockedMm lp (L.lockedMm - fl)
        let _ ← PortfolioHeader.sub_totalLockedMm p fl
        pure ()
      else pure ()) s = .ok () t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p lp D M { H with totalLockedMm := H.totalLockedMm - fl }
        { L with lockedMm := L.lockedMm - fl } := by
  by_cases hp : fl > 0
  · rw [ite_eq_left hp]
    obtain ⟨u, set, sameSp, cu⟩ := ctx_set_Leg_lockedMm f c (L.lockedMm - fl)
    obtain ⟨r, t, sub, sameSp', ct⟩ := ctx_sub_PortfolioHeader_totalLockedMm f cu fl le
    exact ⟨t, bind_step set (bind_step sub rfl), sameSp'.trans sameSp, ct⟩
  · rw [ite_eq_right hp]
    have hz := u64_eq_zero_of_not_pos hp
    exact ⟨s, rfl, rfl, by simpa only [hz, UInt64.sub_zero] using c⟩

private theorem feeDex_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (fee : UInt64)
    (capital : fee.toNat ≤ D.totalCapital.toNat) (vault : fee.toNat ≤ D.vaultBalance.toNat) :
    ∃ t, (do
        let _ ← Dex.sub_totalCapital d fee
        let _ ← Dex.sub_vaultBalance d fee
        pure ()) s = .ok () t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p lp (TypedLiqPhases.feeDex D fee) M H L := by
  obtain ⟨r, u, sub⟩ := op17_sub_ok (ptr := d) (off := Dex.totalCapitalOff)
    (delta := fee) (err := Err.arithmeticOverflow) (s := s) (by
      change _ ≤ (Dex.read s d).totalCapital.toNat
      rw [c.rd]
      exact capital)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_sub_totalCapital _ _ _ _ _ _ f.vd sub
  have cu := c.wD f (by decide) (by decide) (c.rd ▸ rd) w
  obtain ⟨r', t, sub'⟩ := op17_sub_ok (ptr := d) (off := Dex.vaultBalanceOff)
    (delta := fee) (err := Err.arithmeticOverflow) (s := u) (by
      change _ ≤ (Dex.read u d).vaultBalance.toNat
      rw [cu.rd]
      exact vault)
  obtain ⟨rd', -, -, -, w'⟩ := Dex.read_after_sub_vaultBalance _ _ _ _ _ _ f.vd sub'
  exact ⟨t, bind_step sub (bind_step sub' rfl), (subU64At_sp sub').trans (subU64At_sp sub),
    cu.wD f (by decide) (by decide) (by simpa only [TypedLiqPhases.feeDex, cu.rd] using rd') w'⟩

/-- The fee accounting prefix executes constructively for either source collateral tier. -/
theorem feeAccounting_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (fee : UInt64)
    (avail : fee.toNat ≤ H.capital.toNat + L.lockedMm.toNat)
    (locked : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (capital : fee.toNat ≤ D.totalCapital.toNat) (vault : fee.toNat ≤ D.vaultBalance.toNat) :
    ∃ t, feeAccounting d p lp H.capital L.lockedMm fee s = .ok () t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p lp (TypedLiqPhases.feeDex D fee) M (feeHeader H fee) (feeLeg H L fee) := by
  let ff := TypedLiqPhases.feeFreeOf fee H.capital
  let fl := fee - ff
  have ffNat : ff.toNat = min fee.toNat H.capital.toNat := minU_toNat fee H.capital
  have ffLe : ff.toNat ≤ fee.toNat := ffNat ▸ Nat.min_le_left _ _
  have flLe : fl.toNat ≤ H.totalLockedMm.toNat := by
    dsimp only [fl]
    rw [UInt64.toNat_sub_of_le _ _ ffLe, ffNat]
    omega
  obtain ⟨u, free, sameSp, cu⟩ := feeFree_exists f c ff
  obtain ⟨v, lock, sameSp', cv⟩ := feeLock_exists f cu fl flLe
  obtain ⟨t, dex, sameSp'', ct⟩ := feeDex_exists f cv fee capital vault
  refine ⟨t, ?_, sameSp''.trans (sameSp'.trans sameSp), ct⟩
  unfold feeAccounting
  exact bind_step free (bind_step lock dex)

private def FeeEffect (s t : SvmState) (W : Ptr → Prop) : Prop :=
  t.stackSp = s.stackSp ∧ memEqOutside t.mem s.mem W

private theorem FeeEffect.trans {s t u : SvmState} {W : Ptr → Prop}
    (a : FeeEffect s t W) (b : FeeEffect t u W) : FeeEffect s u W :=
  ⟨b.1.trans a.1, fun x hx => (b.2 x hx).trans (a.2 x hx)⟩

private theorem feeStoreEffect {s t : SvmState} {base off value : UInt64} {W : Ptr → Prop}
    (nw : (base + off).toNat + 8 ≤ 2 ^ 64) (incl : ∀ x, inSpan (base + off) 8 x → W x)
    (run : storeU64 base off value s = .ok () t) : FeeEffect s t W := by
  obtain ⟨-, -, mem⟩ := do_writeU64_ok nw run
  exact ⟨storeU64_sp run, fun x hx => mem x (fun h => hx (incl x h))⟩

private theorem feeSubEffect {s t : SvmState} {base off value result err : UInt64} {W : Ptr → Prop}
    (nw : (base + off).toNat + 8 ≤ 2 ^ 64) (incl : ∀ x, inSpan (base + off) 8 x → W x)
    (run : subU64At base off value err s = .ok result t) : FeeEffect s t W := by
  obtain ⟨-, -, -, -, -, mem⟩ := memSubU64_ok nw run
  exact ⟨subU64At_sp run, fun x hx => mem x (fun h => hx (incl x h))⟩

/-- Exact accounting frame, independent of whether either conditional collateral debit is zero. -/
theorem feeAccounting_frame {d m p lp cap lock fee : Ptr} {s t : SvmState}
    (f : Frame d m p lp) (run : feeAccounting d p lp cap lock fee s = .ok () t) :
    t.stackSp = s.stackSp ∧ memEqOutside t.mem s.mem (FeeAccountingFootprint d p lp) := by
  have nCap := TypedGovernanceSpecs.field_fits (off := PflOff.capital) (n := 8) f.vp (by decide)
  have nLock := TypedGovernanceSpecs.field_fits (off := LegOff.lockedMm) (n := 8) f.vl (by decide)
  have nTotal := TypedGovernanceSpecs.field_fits (off := PflOff.totalLockedMm) (n := 8) f.vp (by decide)
  have nDex := TypedGovernanceSpecs.field_fits (off := DexOff.totalCapital) (n := 8) f.vd (by decide)
  have nVault := TypedGovernanceSpecs.field_fits (off := DexOff.vaultBalance) (n := 8) f.vd (by decide)
  unfold feeAccounting at run
  obtain ⟨⟨⟩, u, free, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, v, lockRun, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨r, w, dex, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨r', z, vault, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp rest
  have ef : FeeEffect s u (FeeAccountingFootprint d p lp) := by
    split at free
    · exact feeStoreEffect nCap (fun _ h => Or.inl h) free
    · obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp free
      exact ⟨rfl, fun _ _ => rfl⟩
  have el : FeeEffect u v (FeeAccountingFootprint d p lp) := by
    split at lockRun
    · obtain ⟨⟨⟩, a, store, rest⟩ := (bind_ok_iff ..).mp lockRun
      obtain ⟨b, c, sub, rest⟩ := (bind_ok_iff ..).mp rest
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp rest
      exact (feeStoreEffect nLock (fun _ h => Or.inr (Or.inl h)) store).trans
        (feeSubEffect nTotal (fun _ h => Or.inr (Or.inr (Or.inl h))) sub)
    · obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp lockRun
      exact ⟨rfl, fun _ _ => rfl⟩
  exact ((ef.trans el).trans (feeSubEffect nDex (fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))) dex)).trans
    (feeSubEffect nVault (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h)))) vault)

/-- Data-level preconditions for the executed PDA-signed fee transfer. -/
structure FeeTransferResources (s : SvmState) (tp src mint dst seed : Ptr)
    (fee : UInt64) (dec bump : UInt8) : Prop where
  inputs : ConstructiveAuto.TransferInputsGeneral s tp src mint dst src fee dec
  room : StackRoom s 449
  seedSpan : WireAuto.CpiBufAuto.inAccMem seed 32
  callerLength : s.callerProgramId.length = 32
  pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey s seed) bump) s.callerProgramId =
    pubkeyToBytes (accKey s src)
  offCurve : ConcreteIsOffCurvePda (accKey s src)
  tokenLow : ACC_MEM_LO.toNat ≤ tp.toNat
  sourceLow : ACC_MEM_LO.toNat ≤ src.toNat
  destLow : ACC_MEM_LO.toNat ≤ dst.toNat

/-- The signed fee transfer consumes exactly 448 stack bytes and writes only the two SPL balances. -/
theorem feeTransfer_exists {s : SvmState} {tp src mint dst seed fee : Ptr} {dec bump : UInt8}
    (r : FeeTransferResources s tp src mint dst seed fee dec bump) :
    ∃ t, CPI.tokenTransferCheckedSigned tp src mint dst src fee dec TAG_DEX_VAULT seed bump s =
        .ok () t ∧
      t.stackSp = s.stackSp - 448 ∧ ConstructiveAuto.TransferPost src dst fee s t := by
  obtain ⟨t, run, post⟩ := ConstructiveAuto.tokenTransferCheckedSigned_exec_ok_general
    r.inputs r.room r.seedSpan r.callerLength r.pda r.offCurve
  have tf := r.inputs.tokenSpan.2
  have sf := r.inputs.sourceSpan.2
  have df := r.inputs.destSpan.2
  have stk := LeanSVM.Verify.SplTokenSpecs.tokenTransferCheckedSigned_general_frame
    (defaultCpiHandler_satisfies_cpiPolicyAgave (bytesToPubkey s.callerProgramId))
    r.inputs.handler (by
      have h := r.room.1
      omega) r.room.2 r.tokenLow (by omega) r.inputs.tokenKey
    ⟨r.sourceLow, by
      rw [r.inputs.sourceSize]
      change src.toNat + 88 + 165 < 2 ^ 64
      omega⟩
    ⟨r.destLow, by
      rw [r.inputs.destSize]
      change dst.toNat + 88 + 165 < 2 ^ 64
      omega⟩ run
  exact ⟨t, run, stk.1, post⟩

/-- The extracted accounting prefix is definitionally the runtime positive-fee branch. -/
theorem feeBlock_eq_positive (d p lp cap lock fee tp src mint dst seed : Ptr)
    (positive : fee > 0) :
    TypedLiqPhases.liqFeeBlock d p lp cap lock fee tp src mint dst seed = (do
      feeAccounting d p lp cap lock fee
      let dec ← Dex.get_decimals d
      let bump ← Dex.get_vaultBump d
      CPI.tokenTransferCheckedSigned tp src mint dst src fee dec TAG_DEX_VAULT seed bump) := by
  unfold TypedLiqPhases.liqFeeBlock feeAccounting TypedLiqPhases.feeFreeOf
  rw [ite_eq_left positive]
  by_cases hf : (if fee < cap then fee else cap) > 0
  all_goals by_cases hl : fee - (if fee < cap then fee else cap) > 0
  all_goals simp only [hf, hl, ↓reduceIte, bind_assoc, pure_bind]

private theorem feeBalance_noWrap (a : Ptr) (span : inAccMem a 253) :
    (AccountView.dataPtr a + 64).toNat + 8 ≤ 2 ^ 64 := by
  have endBound := span.2
  have firstAdd : (a + 88).toNat = a.toNat + 88 := u64_add_toNat_noWrap (by
    change a.toNat + 88 < 2 ^ 64
    omega)
  change (a + 88 + 64).toNat + 8 ≤ 2 ^ 64
  rw [u64_add_toNat_noWrap (by
    change (a + 88).toNat + 64 < 2 ^ 64
    omega), firstAdd]
  change a.toNat + 88 + 64 + 8 ≤ 2 ^ 64
  omega

/-- Constructive positive-fee execution with the actual five accounting words and two SPL words.
The transfer premise supplies SPL account data and PDA facts, never an execution assumption. -/
theorem feeBlock_spec {d m p lp : Ptr} (f : Frame d m p lp) {s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s d m p lp D M H L) (fee tp src mint dst seed : Ptr)
    (positive : fee > 0) (avail : fee.toNat ≤ H.capital.toNat + L.lockedMm.toNat)
    (locked : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (capital : fee.toNat ≤ D.totalCapital.toNat) (vault : fee.toNat ≤ D.vaultBalance.toNat)
    (ready : ∀ u, feeAccounting d p lp H.capital L.lockedMm fee s = .ok () u →
      FeeTransferResources u tp src mint dst seed fee D.decimals D.vaultBump)
    (sourceFrame : Avoids (AccountView.dataPtr src + 64) 8 (FeeAccountingFootprint d p lp))
    (destFrame : Avoids (AccountView.dataPtr dst + 64) 8 (FeeAccountingFootprint d p lp))
    (dexDisj : Avoids d Dex.size (ConstructiveAuto.transferBalanceWrites src dst))
    (mktDisj : Avoids m Market.size (ConstructiveAuto.transferBalanceWrites src dst))
    (hdrDisj : Avoids p PortfolioHeader.size (ConstructiveAuto.transferBalanceWrites src dst))
    (legDisj : Avoids lp Leg.size (ConstructiveAuto.transferBalanceWrites src dst)) :
    ∃ u t, TypedLiqPhases.liqFeeBlock d p lp H.capital L.lockedMm fee tp src mint dst seed s = .ok () t ∧
      Ctx s u d m p lp (TypedLiqPhases.feeDex D fee) M (feeHeader H fee) (feeLeg H L fee) ∧
      Dex.read t d = TypedLiqPhases.feeDex D fee ∧ Market.read t m = M ∧
      PortfolioHeader.read t p = feeHeader H fee ∧ Leg.read t lp = feeLeg H L fee ∧
      t.stackSp = s.stackSp - 448 ∧
      splBalance t src = splBalance s src - fee ∧ splBalance t dst = splBalance s dst + fee ∧
      MemStackOr s t (LiquidationFeeFootprint d p lp src dst) := by
  obtain ⟨u, accounting, sameSp, cu⟩ := feeAccounting_exists f c fee avail locked capital vault
  obtain ⟨t, transfer, stack, post⟩ := feeTransfer_exists (ready u accounting)
  have mem := (feeAccounting_frame f accounting).2
  have srcBalance : splBalance u src = splBalance s src :=
    readU64_eq_of_mem_eq_outside (feeBalance_noWrap src (ready u accounting).inputs.sourceSpan) mem sourceFrame
  have dstBalance : splBalance u dst = splBalance s dst :=
    readU64_eq_of_mem_eq_outside (feeBalance_noWrap dst (ready u accounting).inputs.destSpan) mem destFrame
  have memPrefix : MemStackOr s u (LiquidationFeeFootprint d p lp src dst) := by
    intro x hx
    apply mem x
    intro h
    apply hx
    exact Or.inr (by
      rcases h with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  refine ⟨u, t, ?_, cu, ?_, ?_, ?_, ?_, sameSp ▸ stack,
    post.sourceBalance.trans (congrArg (· - fee) srcBalance),
    post.destBalance.trans (congrArg (· + fee) dstBalance), ?_⟩
  · rw [feeBlock_eq_positive d p lp H.capital L.lockedMm fee tp src mint dst seed positive]
    exact bind_step accounting (bind_step (fieldRun Dex.decimals cu.rd)
      (bind_step (fieldRun Dex.vaultBump cu.rd) transfer))
  · exact (Dex.read_eq_of_memStackOr f.vd post.memory dexDisj).trans cu.rd
  · exact (Market.read_eq_of_memStackOr f.vm post.memory mktDisj).trans cu.rm
  · exact (PortfolioHeader.read_eq_of_memStackOr f.vp post.memory hdrDisj).trans cu.rh
  · exact (Leg.read_eq_of_memStackOr f.vl post.memory legDisj).trans cu.rl
  · exact memPrefix.trans_same (post.memory.weaken fun _ h =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))


/-- Zero and positive fees share exact readback, SPL balances, and the actual stack cost.
The returned context starts at the post-CPI state, so it admits the two SPL balance writes. -/
theorem feeBlock_all_fees {d m p lp : Ptr} (f : Frame d m p lp) {s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s d m p lp D M H L) (fee tp src mint dst seed : Ptr)
    (avail : fee.toNat ≤ H.capital.toNat + L.lockedMm.toNat)
    (locked : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (capital : fee.toNat ≤ D.totalCapital.toNat) (vault : fee.toNat ≤ D.vaultBalance.toNat)
    (ready : ∀ u, feeAccounting d p lp H.capital L.lockedMm fee s = .ok () u →
      FeeTransferResources u tp src mint dst seed fee D.decimals D.vaultBump)
    (sourceFrame : Avoids (AccountView.dataPtr src + 64) 8 (FeeAccountingFootprint d p lp))
    (destFrame : Avoids (AccountView.dataPtr dst + 64) 8 (FeeAccountingFootprint d p lp))
    (dexDisj : Avoids d Dex.size (ConstructiveAuto.transferBalanceWrites src dst))
    (mktDisj : Avoids m Market.size (ConstructiveAuto.transferBalanceWrites src dst))
    (hdrDisj : Avoids p PortfolioHeader.size (ConstructiveAuto.transferBalanceWrites src dst))
    (legDisj : Avoids lp Leg.size (ConstructiveAuto.transferBalanceWrites src dst)) :
    ∃ t, TypedLiqPhases.liqFeeBlock d p lp H.capital L.lockedMm fee tp src mint dst seed s = .ok () t ∧
      Ctx t t d m p lp (TypedLiqPhases.feeDex D fee) M (feeHeader H fee) (feeLeg H L fee) ∧
      t.stackSp = s.stackSp - (if fee > 0 then 448 else 0) ∧
      splBalance t src = splBalance s src - fee ∧ splBalance t dst = splBalance s dst + fee ∧
      MemStackOr s t (LiquidationFeeFootprint d p lp src dst) := by
  by_cases positive : fee > 0
  · obtain ⟨u, t, run, cu, rd, rm, rh, rl, stack, source, dest, mem⟩ :=
      feeBlock_spec f c fee tp src mint dst seed positive avail locked capital vault ready
        sourceFrame destFrame dexDisj mktDisj hdrDisj legDisj
    exact ⟨t, run, ⟨rd, rm, rh, rl, MemStackOr.refl _ _⟩,
      by simpa only [positive, ↓reduceIte] using stack, source, dest, mem⟩
  · have zero := u64_eq_zero_of_not_pos positive
    subst fee
    have ff : TypedLiqPhases.feeFreeOf 0 H.capital = 0 := TypedLiqMultiLegCover.minU_zero_left H.capital
    have fh : feeHeader H 0 = H := by
      simp only [feeHeader, ff, UInt64.sub_zero, UInt64.sub_self]
    have fl : feeLeg H L 0 = L := by
      simp only [feeLeg, ff, UInt64.sub_zero, UInt64.sub_self]
    have fd : TypedLiqPhases.feeDex D 0 = D := by
      simp [TypedLiqPhases.feeDex]
    refine ⟨s, liqFeeBlock_zero d p lp H.capital L.lockedMm tp src mint dst seed s, ?_, ?_, ?_, ?_,
      MemStackOr.refl _ _⟩
    · simpa only [fd, fh, fl] using c
    · simp only [positive, ↓reduceIte, UInt64.sub_zero]
    · exact (UInt64.sub_zero _).symm
    · exact (UInt64.add_zero _).symm

/-- The insolvent branch uses the same market, portfolio, and selected target as the breach bundle. -/
theorem multiLeg_mode0_common_target {input : Ptr} {s : SvmState}
    (h : MultiLegMode0Conditions input s)
    (bundle : MultiLegBreachLiqBundle h.sIn (AccountView.dataPtr h.victim) h.i h.M h.H h.L) :
    0 < legShortfallNat h.H h.L h.M ∧
      ∃ t, Core.dispatch input s = .ok () t ∧
        (Leg.read t (legPtrAt (AccountView.dataPtr h.victim) h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
        (PortfolioHeader.read t (AccountView.dataPtr h.victim)).totalMm.toNat < h.H.totalMm.toNat ∧
        activeLegCount t (AccountView.dataPtr h.victim) <
          activeLegCount h.sIn (AccountView.dataPtr h.victim) := by
  have breach := (bundle_target_breach bundle).2.2
  have covers := h.lossCoversMm
  have shortfall : 0 < legShortfallNat h.H h.L h.M := by
    unfold legShortfallNat
    omega
  obtain ⟨t, handler, dispatch, post⟩ := multiLeg_mode0_constructive h
  obtain ⟨count, bound, countDrop, dex, mkt, hdr, mm, leg, raw, siblings⟩ := post
  exact ⟨shortfall, t, dispatch, raw, mm, by omega⟩

open Percolator.Verify.TypedLiqMode1Exists Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqMode1StackFrame LeanSVM.Verify.HandlerAuto

/-- Account and arithmetic resources for the takeover after settlement and the fee transfer.
All reads are based at the actual post-fee state, including positive-fee SPL writes. -/
structure TakeoverResources (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  tokProg : AccountView
  kp : AccountView
  ko : AccountView
  pid : Ptr
  nAcc : UInt64
  freshCtx : Ptr
  ctxNonzero : freshCtx ≠ 0
  i : UInt64
  k : UInt64
  slot : UInt64
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  HK : PortfolioHeader
  LK : Leg
  frame : TypedTradeWire3.QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr victim) (AccountView.dataPtr kp)
  idx : i.toNat < 8
  kidx : k.toNat < 8
  reads : Ctx s s (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  kreads : Ctx s s (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr kp)
    (legPtrAt (AccountView.dataPtr kp) k) D M HK LK
  room : StackRoom s 1000
  nine : decide (nAcc ≥ 9) = true
  cursors : AccountView.nextCursor tokProg s = .ok kp s ∧ AccountView.nextCursor kp s = .ok ko s
  guards : TypedLiqMode1.TakerGuards dex victim kp ko pid s
  marketKey : ∀ u, MemStackOr s u (TypedTradeWire3.QuadWall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
    readPubkey u (AccountView.keyPtr mkt) = L.market
  keyValid : SpanValid (AccountView.keyPtr mkt) 32
  keyDisj : spansDisjoint (AccountView.keyPtr mkt) 32 (AccountView.dataPtr kp) PflOff.size
  active : L.active ≠ 0
  side : L.side ≠ SIDE_FLAT
  risk : 0 < L.rawBasis.toNat
  pnl : L.posPnl = 0
  lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat
  capFit : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64
  mmLe : L.cachedMm.toNat ≤ H.totalMm.toNat
  mmPos : 0 < L.cachedMm.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  kfree : LK.active = 0
  kocc : ∀ j : UInt64, j.toNat < k.toNat →
    (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).active ≠ 0
  kmiss : ∀ j : UInt64, j.toNat < 8 →
    (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).marketId ≠ M.marketId
  kother : ∀ j : UInt64, j.toNat < 8 → j ≠ k →
    (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).side = SIDE_FLAT
  kmm : HK.totalMm.toNat + M.minMm.toNat < 2 ^ 64
  kim : HK.totalIm.toNat + M.minMm.toNat < 2 ^ 64
  kcap : HK.capital.toNat + HK.totalLockedMm.toNat < 2 ^ 64
  kcnt : M.activeLegs.toNat + 1 < 2 ^ 64
  kfits : SyncFits (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis) (bumped M) HK
  kback : newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.mmBps ≤ HK.capital.toNat
  kcover : HK.totalIm.toNat +
    newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
      (bumped M) M.imBps ≤ HK.capital.toNat + HK.totalLockedMm.toNat
  mktArr : Ptr
  ctxLow : s.stackSp.toNat ≤ freshCtx.toNat
  ctxHigh : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat
  arrLow : s.stackSp.toNat ≤ mktArr.toNat
  arrHigh : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat
  ctxPid : s.readU64 freshCtx = pid
  ctxArray : s.readU64 (freshCtx + 8) = mktArr
  ctxLength : s.readU64 (freshCtx + 16) = 1
  ctxHead : s.readU64 mktArr = mkt
  nonzero : mkt ≠ 0
  magic : M.magic = MAGIC_MARKET
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  pubkeys : ∀ u, MemStackOr s u (TypedTradeWire3.QuadWall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
    readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid ∧
    u.readU64 (mkt + ABI.accDataLenOffset) = Market.size

abbrev TakeoverResources.d {s : SvmState} (h : TakeoverResources s) := AccountView.dataPtr h.dex
abbrev TakeoverResources.m {s : SvmState} (h : TakeoverResources s) := AccountView.dataPtr h.mkt
abbrev TakeoverResources.pT {s : SvmState} (h : TakeoverResources s) := AccountView.dataPtr h.victim
abbrev TakeoverResources.pK {s : SvmState} (h : TakeoverResources s) := AccountView.dataPtr h.kp

/-- Construct the actual Mode 1 tail from post-fee account resources. -/
theorem mode1_takeover_exists {s : SvmState} (h : TakeoverResources s) :
    ∃ t, TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
        h.L.rawBasis h.slot h.M.marketId h.freshCtx h.i s = .ok () t ∧
      Leg.read t (legPtrAt h.pT h.i) = zeroLeg ∧
      (Leg.read t (legPtrAt h.pT h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
      (PortfolioHeader.read t h.pT).totalMm.toNat < h.H.totalMm.toNat ∧
      activeLegCount t h.pT + 1 = activeLegCount s h.pT ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
        Leg.read t (legPtrAt h.pT j) = Leg.read s (legPtrAt h.pT j)) := by
  have qf := h.frame
  have pfT := qf.pfL
  have pfK := qf.pfS
  have fT := pfT.leg h.idx
  have fK := pfK.leg h.kidx
  have sideNe := h.side
  have ckv := Ctx.foreign qf h.idx h.kidx h.reads h.kreads
  obtain ⟨u1, alloc, c1, sp1⟩ := findOrAllocLegSlot_alloc_exists pfK h.kidx ckv (AccountView.keyPtr h.mkt)
    h.M.marketId h.keyValid h.keyDisj (fun j hj => by
      exact h.kmiss j hj)
    (fun j hj => by
      exact h.kocc j hj) h.kfree
  rw [h.marketKey s (MemStackOr.refl _ _)] at c1
  have room1 : StackRoom u1 1000 := h.room.of_sp_eq sp1
  obtain ⟨u2, settleK, c2, sp2⟩ := settleAndRefreshLeg_flat_exists pfK h.kidx h.slot false c1
    (room1.mono (by omega)) rfl rfl rfl rfl rfl h.kmm h.kim h.kcap
  have room2 : StackRoom u2 1000 := room1.of_sp_eq sp2
  obtain ⟨u3, nK, nIK, credit, hK, hIK, cr3⟩ := creditLegRaw_exists pfK h.kidx h.slot h.L.side h.L.rawBasis c2
    (room2.mono (by omega)) rfl sideNe h.kcnt (by simpa [allocLeg] using h.L.rawBasis.toNat_lt)
    (by simpa [allocLeg] using h.risk)
    h.kfits
  have hIK' : nIK.toNat = newMarginNat (creditedLeg (keeperSettled h.LK
        h.M h.L.market h.slot) h.M h.L.side
      h.L.rawBasis) (bumped h.M) h.M.imBps := hIK
  have fcr := TypedKernelInvPfl.rawLeg_frame (side := some h.L.side) pfK h.kidx
    (room2.mono (by omega)) credit
  have room3 : StackRoom u3 960 := fcr.stack.room_after (room2.mono (by omega))
  have ck : Ctx s u3 h.d h.m h.pK (legPtrAt h.pK h.k)
      h.D (bumped h.M)
      (PortfolioHeader.read u3 h.pK) (Leg.read u3 (legPtrAt h.pK h.k)) := ⟨cr3.rd, cr3.rm, rfl, rfl, cr3.w⟩
  have eLc := cr3.rl
  have eHc := cr3.rh
  generalize Leg.read u3 (legPtrAt h.pK h.k) = Lc at ck eLc
  generalize PortfolioHeader.read u3 h.pK = Hc at ck eHc
  have LR := lockRebal_zero nK h.HK.capital h.HK.totalLockedMm (by
      rw [hK]
      exact h.kback) h.kcap
  have fLs : Lc.side = h.L.side := by
      rw [eLc]
      rfl
  have fLr : Lc.rawBasis = h.L.rawBasis := by
      rw [eLc]
      exact UInt64.zero_add _
  have fLm : Lc.cachedMm = nK := by rw [eLc]
  have fLl : Lc.lockedMm = nK := by
      rw [eLc]
      exact LR.1
  have lkc : Hc.totalLockedMm.toNat = h.HK.totalLockedMm.toNat + nK.toNat ∧ Hc.capital.toNat + nK.toNat =
      h.HK.capital.toNat := by
          rw [eHc]
          exact ⟨LR.2.2, LR.2.1⟩
  have kcap := h.kcap
  have bI : (if h.HK.totalIm ≥ (creditedLeg (keeperSettled h.LK
        h.M h.L.market h.slot) h.M h.L.side
      h.L.rawBasis).cachedIm then h.HK.totalIm - (creditedLeg (keeperSettled h.LK
        h.M h.L.market h.slot) h.M
      h.L.side h.L.rawBasis).cachedIm else 0) = h.HK.totalIm := by
    simp [creditedLeg, keeperSettled, allocLeg]
  have f7 : h.HK.totalIm.toNat + nIK.toNat < 2 ^ 64 := by
    have := h.kfits.2.2.2.2.2.2.1
    rw [bI] at this
    rw [hIK]
    exact this
  have eTI : Hc.totalIm.toNat = h.HK.totalIm.toNat + nIK.toNat := by
    have : Hc.totalIm = h.HK.totalIm + nIK := by
      rw [eHc]
      exact congrArg (· + nIK) bI
    rw [this, UInt64.toNat_add, Nat.mod_eq_of_lt f7]
  have belowSU3 : Below s u3
      (TypedTradeWire3.QuadWall h.d h.m h.pT h.pK) := by
    have first : Below s u1 (TypedTradeWire3.QuadWall h.d h.m h.pT h.pK) :=
      Below.weaken (fun _ hx => Or.inr (Or.inr (Or.inr hx)))
        (findOrAllocLegSlot_belowSp pfK alloc)
    have second : Below u1 u2 (TypedTradeWire3.QuadWall h.d h.m h.pT h.pK) :=
      Below.weaken (fun _ hx => hx.elim Or.inl fun hy =>
      hy.elim (fun hz => Or.inr (Or.inl hz)) fun hz => Or.inr (Or.inr (Or.inr hz)))
        (settleAndRefreshLeg_belowSp pfK h.kidx (room1.mono (by omega)) settleK)
    have third : Below u2 u3 (TypedTradeWire3.QuadWall h.d h.m h.pT h.pK) :=
      Below.weaken (fun _ hx =>
      hx.elim (fun hz => Or.inr (Or.inl hz)) fun hz => Or.inr (Or.inr (Or.inr hz)))
        ⟨fcr.mem, fcr.stack.2⟩
    exact (first.trans second).trans third
  have wU3 := MemBelowSpOr.to_memStackOr belowSU3.1 h.room.2
  obtain ⟨ownerK, sizeK⟩ := h.pubkeys u3 wU3
  have mkeyK := h.marketKey u3 wU3
  have cell (o : UInt64) (ho : o.toNat ≤ 32) :
      u3.readU64 (h.freshCtx + o) = s.readU64 (h.freshCtx + o) := by
    have add : (h.freshCtx + o).toNat = h.freshCtx.toNat + o.toNat :=
      u64_add_toNat_noWrap (by
        have bound := h.ctxHigh
        change h.freshCtx.toNat + 40 ≤ 12884901888 at bound
        omega)
    exact cell_eq belowSU3 (by
      have low := h.ctxLow
      omega) (by
        have high := h.ctxHigh
        omega) (fun _ hx => stack_not_wall qf hx)
  have cell0 := cell 0 (by decide)
  rw [u64_add_0] at cell0
  have headK : u3.readU64 h.mktArr = h.mkt :=
    (cell_eq belowSU3 h.arrLow h.arrHigh (fun _ hx => stack_not_wall qf hx)).trans h.ctxHead
  have hfitK : SyncFits Lc (bumped h.M) Hc :=
    syncFits_after h.kfits (by
        rw [eLc]
        rfl) (by
        rw [eLc]
        rfl) hK hIK fLm (by rw [eLc])
      (by
          rw [eHc]
          rfl) (by
          rw [eHc]
          rfl) (by
          rw [fLl]
          omega) (by omega)
  have factsK := liveFacts ck fK.vl (pid := u3.readU64 h.freshCtx)
    (slot := h.slot) (by
        rw [cell0, h.ctxPid]
        exact ownerK) sizeK h.magic (by
        rw [fLs]
        exact sideNe)
    (by
        rw [fLr]
        exact h.risk) (by rw [eLc]) (by
        rw [eLc]
        rfl) (by
        rw [eLc]
        rfl) h.fresh (by
        rw [eLc]
        exact hK) hfitK
  let suppliedK := suppliedOf h.mkt h.nonzero factsK ((cell 16 (by decide)).trans h.ctxLength)
    ((cell 8 (by decide)).trans h.ctxArray) headK (by
      rw [mkeyK]
      have := congrArg Leg.market ck.rl
      rw [eLc] at this
      exact this.symm)
  have roomK : StackRoom u3 40 := room3.mono (by omega)
  obtain ⟨u4, imRun, c4⟩ := requirePortfolioIm_single_exists pfK h.kidx _ h.slot ck h.ctxNonzero roomK
    (fun j hj ne => by
      rw [Ctx.other_leg pfK h.kidx hj (Ne.symm ne) ck]
      exact h.kother j hj ne)
    (by
        rw [eLc]
        simp [creditedLeg, allocLeg]) (by
        rw [fLs]
        exact sideNe) (by rw [eLc])
    (by rw [eLc]) (by
        rw [fLm, fLl]
        exact Nat.le_refl _) suppliedK
    (by
      have : Market.read u3 (AccountView.dataPtr suppliedK.market) = (bumped h.M) := ck.rm
      rw [this, eLc]
      exact hIK)
    (by omega)
    (by
      rw [eTI]
      have := h.kcover
      have := hIK'
      have := lkc.1
      have := lkc.2
      omega)
  have cT := Ctx.foreign qf.swap h.kidx h.idx c4 h.reads
  have roomU4 : StackRoom u4 640 :=
    (TypedLiqMode1.requirePortfolioIm_stack _ _ _ (room3.mono (by omega)) imRun).2.room_after
      (room3.mono (by omega))
  obtain ⟨f, debitRun, dexF, mktF, hdrF, legF, othF, wallF⟩ :=
    coverDebitFreeK_exists pfT h.idx h.slot cT (roomU4.mono (by omega)) h.active h.pnl h.lockLe
      (by
        show 1 ≤ (h.M.activeLegs + 1).toNat
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt h.kcnt]
        omega) h.mm h.im h.capFit
  have rest (oi : UInt64) (hoi : 0 < oi.toNat) :
      TypedLiqPhases.mode1Rest h.dex h.mkt h.victim h.kp h.L.side h.L.rawBasis h.slot
        h.M.marketId h.freshCtx h.i oi s = .ok () f := by
    unfold TypedLiqPhases.mode1Rest
    refine bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hoi))) (bind_step alloc
      (bind_step (fieldRun Leg.side c1.rl) (bind_step (guard (by simp [allocLeg])) (bind_step settleK
      (bind_step credit (bind_step imRun debitRun))))))
  obtain ⟨cu1, cu2⟩ := h.cursors
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.guards
  have tail : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
      h.L.rawBasis h.slot h.M.marketId h.freshCtx h.i s = .ok () f := by
    unfold TypedLiqPhases.liqTail
    simp only [beq_self_eq_true, ↓reduceIte]
    refine bind_step (guard rfl) (bind_step (guard h.nine) (bind_step cu1 (bind_step cu2 (bind_step g1
      (bind_step g2 (bind_step g3 (bind_step g4 (bind_step g5 (bind_step g6 (bind_step g7 (bind_step g8 ?_)))))))))))
    by_cases hs : h.L.side = SIDE_LONG
    · rw [ite_eq_left (by simp [hs])]
      exact bind_step (fieldRun Market.oiLong h.reads.rm) (rest _ (by simpa only [hs, ↓reduceIte] using h.liveOi))
    · rw [ite_eq_right (by simpa using hs)]
      exact bind_step (fieldRun Market.oiShort h.reads.rm) (rest _ (by simpa only [hs, ↓reduceIte] using h.liveOi))
  have sibs : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
      Leg.read f (legPtrAt h.pT j) = Leg.read s (legPtrAt h.pT j) := fun j hj ne => by
    rw [othF j hj ne, foreign_leg qf.swap h.kidx hj (op17_wall_of_ctx fK c4)]
  have openIn : legIsOpen (Leg.read s (legPtrAt h.pT h.i)) = true := by
    rw [h.reads.rl, legIsOpen_iff_parts]
    exact ⟨h.active, h.side, h.risk⟩
  refine ⟨f, tail, legF, ?_, ?_, activeLegCount_after_zero h.idx openIn legF sibs, sibs⟩
  · rw [legF]
    exact h.risk
  · rw [hdrF, ite_eq_left (UInt64.le_iff_toNat_le.mpr h.mmLe),
      UInt64.toNat_sub_of_le _ _ h.mmLe]
    have pos := h.mmPos
    have le := h.mmLe
    omega

open Percolator.Verify.TypedLiqMultiLegMode1

structure Mode1MtmWire (input : Ptr) (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  liqTok : AccountView
  mint : AccountView
  vault : AccountView
  tokProg : AccountView
  ix : LeanSVM.ByteSlice
  pid : Ptr
  sIn : SvmState
  nAcc : UInt64
  trailStart : UInt64
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  i : UInt64
  slot : UInt64
  unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s
  num : Input.numAccounts input s = .ok nAcc s
  nine : decide (nAcc ≥ 9) = true
  mode : loadOptU8 ix.ptr ix.len 1 s = .ok 1 s
  qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s
  checks : TypedLiqMode1.checkDMP dex mkt victim pid s = .ok () s
  marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s =
    .ok () s
  victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
    PErr.dexMismatch s = .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s =
    .ok () s
  statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s
  clock : Core.Kernels.getClockSlot s = .ok slot sIn
  oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn
  scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn
  marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt)
    PErr.marketMismatch sIn = .ok () sIn
  frame : PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
  idx : i.toNat < 8
  reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  room : StackRoom sIn 2048
  openLeg : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  parse : Input.parseIxOnly input s = .ok (nAcc, dex, ix, pid) s
  ixLen : 1 ≤ ix.len.toNat
  opcode : s.readU8 ix.ptr = 12

abbrev Mode1MtmWire.d {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) :=
  AccountView.dataPtr h.dex
abbrev Mode1MtmWire.m {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) :=
  AccountView.dataPtr h.mkt
abbrev Mode1MtmWire.p {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) :=
  AccountView.dataPtr h.victim

/-- The real Mode 1 handler suffix after solvent settlement. -/
def mode1MtmNext {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    (H : PortfolioHeader) (L : Leg) : SolanaM Unit := do
  let ctx ← multiLegMode1Setup h.mkt h.pid h.tokProg h.nAcc
  checkAllLegsFreshLoop h.p ctx h.slot 0 false
  TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
    (legPtrAt h.p h.i) L.posPnl h.L.rawBasis 0 H.capital L.lockedMm L.cachedMm 0 1 h.L.side
    (TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
      h.L.rawBasis h.slot h.M.marketId ctx h.i)

/-- No settlement policy is hidden in the wire prefix. -/
theorem mode1_mtm_wire_prefix {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    {t post : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (settle : settleAndRefreshLeg h.d h.m h.p h.i h.slot false h.sIn = .ok 0 t)
    (ct : Ctx h.sIn t h.d h.m h.p (legPtrAt h.p h.i) D M H L)
    (next : mode1MtmNext h H L t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sideBool : (h.L.side != SIDE_FLAT) = true := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have rawBool : decide (h.L.rawBasis > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.risk)
  have idxBool : decide (h.i < MAX_LEGS) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.idx)
  have oiRun := TypedMultiMarketOutageExit.load_sideSel h.sIn (AccountView.dataPtr h.mkt) h.L.side
    Market.oiLongOff Market.oiShortOff h.M.oiLong h.M.oiShort
    (congrArg Market.oiLong h.reads.rm) (congrArg Market.oiShort h.reads.rm)
  have oiBool : decide ((if h.L.side = SIDE_LONG then h.M.oiLong else h.M.oiShort) > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.liveOi)
  unfold Core.TradeAndLiqOps.handleLiquidate
  refine bind_step h.unpack (bind_step h.num (bind_step h.mode ?_))
  refine bind_step (guard (by decide)) (bind_step h.qty (bind_step h.checks ?_))
  refine bind_step h.marketDex (bind_step h.victimDex (bind_step h.vaultMint (bind_step h.distinct ?_)))
  refine bind_step h.statusRead (bind_step (guard (by decide)) (bind_step h.clock (bind_step h.oracle ?_)))
  refine bind_step (fieldRun Market.marketId h.reads.rm) (bind_step h.scan (bind_step (guard idxBool) ?_))
  refine bind_step h.marketKey (bind_step (fieldRun Leg.side h.reads.rl)
    (bind_step (fieldRun Leg.rawBasis h.reads.rl) (bind_step (guard (by simp [sideBool, rawBool])) ?_)))
  refine bind_step oiRun (bind_step (guard oiBool) (bind_step settle ?_))
  refine bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
    (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl) ?_)))
  have congrRun {f g : SolanaM Unit} (eq : f = g) (run : g t = .ok () post) :
      f t = .ok () post := eq ▸ run
  refine congrRun ?_ next
  simp (config := {decide := true}) only [mode1MtmNext, multiLegMode1Setup,
    TypedLiqPhases.liqPostFresh, TypedLiqPhases.liqFeeThen, TypedLiqPhases.liqTail, bind_assoc, pure_bind,
    TypedLiqPhases.ite_bind_solana,
    beq_self_eq_true, ↓reduceIte, Bool.true_or, Bool.or_true, Bool.false_or, decide_false,
    UInt64.sub_self, ge_iff_le, gt_iff_lt]
  all_goals rfl

/-- Arithmetic and bucket resources for all three solvent settlement tiers and the gain branch. -/
structure SolventSettlementResources (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  side : L.side ≠ SIDE_FLAT
  risk : 0 < L.rawBasis.toNat
  active : M.status = STATUS_ACTIVE
  posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat
  lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat
  debitLe : (solventDebit H L M).toNat ≤ D.totalCapital.toNat
  insFit : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64
  totalInsFit : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64
  poolFit : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64
  resFit : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64
  fits : SyncFits (solventL H L M) (solventM H L M) (solventH H L M)
  totPool : (solventM H L M).totalPosPnl.toNat ≤ (solventM H L M).realizedPool.toNat
  pnlTot : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).totalPosPnl.toNat
  pnlPool : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).realizedPool.toNat
  pnlRes : (L.posPnl - solventBurn L M).toNat ≤ (solventD D H L M).totalResidual.toNat
  capFit : (solventH H L M).capital.toNat + (L.posPnl - solventBurn L M).toNat +
      (solventH H L M).totalLockedMm.toNat < 2 ^ 64
  dexCapFit : (solventD D H L M).totalCapital.toNat + (L.posPnl - solventBurn L M).toNat < 2 ^ 64
  syncFits : SyncFits L M H
  totWinPool : M.totalPosPnl.toNat + (winGain L M).toNat ≤ M.realizedPool.toNat
  totLossPool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat + legLossNat L M
  pnlWinFit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64
  pnlMidRes : (coverPosMid L M).toNat ≤ D.totalResidual.toNat
  gainCapFit : H.capital.toNat + (coverPosMid L M).toNat + H.totalLockedMm.toNat < 2 ^ 64
  gainDexCapFit : D.totalCapital.toNat + (coverPosMid L M).toNat < 2 ^ 64
  fresh : L.cachedMm.toNat ≤ newMarginNat L M M.mmBps



/-- SPL data, arithmetic bounds, and account separation for the exact computed fee. -/
structure FeeBlockResources (s : SvmState) (d m p lp : Ptr) (D : Dex) (H : PortfolioHeader)
    (L : Leg) (fee tp src mint dst seed : Ptr) : Prop where
  avail : fee.toNat ≤ H.capital.toNat + L.lockedMm.toNat
  locked : L.lockedMm.toNat ≤ H.totalLockedMm.toNat
  capital : fee.toNat ≤ D.totalCapital.toNat
  vault : fee.toNat ≤ D.vaultBalance.toNat
  ready : ∀ u, feeAccounting d p lp H.capital L.lockedMm fee s = .ok () u →
      FeeTransferResources u tp src mint dst seed fee D.decimals D.vaultBump
  sourceFrame : Avoids (AccountView.dataPtr src + 64) 8 (FeeAccountingFootprint d p lp)
  destFrame : Avoids (AccountView.dataPtr dst + 64) 8 (FeeAccountingFootprint d p lp)
  dexDisj : Avoids d Dex.size (ConstructiveAuto.transferBalanceWrites src dst)
  mktDisj : Avoids m Market.size (ConstructiveAuto.transferBalanceWrites src dst)
  hdrDisj : Avoids p PortfolioHeader.size (ConstructiveAuto.transferBalanceWrites src dst)
  legDisj : Avoids lp Leg.size (ConstructiveAuto.transferBalanceWrites src dst)

/-- Sufficient data for the full eight-slot freshness loop after solvent settlement. -/
structure Mode1FreshResources {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    (t : SvmState) (H : PortfolioHeader) (L : Leg) where
  kp : AccountView
  ko : AccountView
  trailStart : Ptr
  cursors : ∀ u, MemStackOr t u (fun _ => False) →
    AccountView.nextCursor h.tokProg u = .ok kp u ∧
    AccountView.nextCursor kp u = .ok ko u ∧
    (if (if h.nAcc > 9 then h.nAcc - 9 else 0) > 0 then AccountView.nextCursor ko else pure 0) u =
      .ok trailStart u
  stamp : L.lastRefreshSlot = h.slot
  supplied : ∀ u, Below
      (freshSetupState h.mkt h.pid trailStart (if h.nAcc > 9 then h.nAcc - 9 else 0) t)
      u (fun _ => False) →
    Nonempty (SuppliedLiveLeg h.p (legPtrAt h.p h.i)
      (freshSetupState h.mkt h.pid trailStart (if h.nAcc > 9 then h.nAcc - 9 else 0) t).stackSp h.slot u)
  siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
    let lj := Leg.read h.sIn (legPtrAt h.p j)
    lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
    SiblingMarketAt h.d h.m h.p h.mkt h.pid h.slot trailStart
      (if h.nAcc > 9 then h.nAcc - 9 else 0) h.i j h.sIn
  sameMarket : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
    ∀ (sib : SiblingMarketAt h.d h.m h.p h.mkt h.pid h.slot trailStart
      (if h.nAcc > 9 then h.nAcc - 9 else 0) h.i j h.sIn),
    sib.mkt_j = h.mkt → ∀ u, Below
      (freshSetupState h.mkt h.pid trailStart (if h.nAcc > 9 then h.nAcc - 9 else 0) t)
      u (fun _ => False) → LiveMarketFacts h.p (legPtrAt h.p j) h.mkt h.pid h.slot u
  trailFit : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
    ∀ (sib : SiblingMarketAt h.d h.m h.p h.mkt h.pid h.slot trailStart
      (if h.nAcc > 9 then h.nAcc - 9 else 0) h.i j h.sIn),
    sib.mkt_j ≠ h.mkt →
    let Lj := Leg.read h.sIn (legPtrAt h.p j)
    let Mj := Market.read h.sIn (AccountView.dataPtr sib.mkt_j)
    (if H.totalMm ≥ Lj.cachedMm then H.totalMm - Lj.cachedMm else 0).toNat +
      newMarginNat Lj Mj Mj.mmBps < 2 ^ 64 ∧
    (if H.totalIm ≥ Lj.cachedIm then H.totalIm - Lj.cachedIm else 0).toNat +
      newMarginNat Lj Mj Mj.imBps < 2 ^ 64 ∧
    Lj.lockedMm.toNat ≤ H.totalLockedMm.toNat ∧ H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64
  mktHdr : ∀ x, (inSpan (AccountView.keyPtr h.mkt) 32 x ∨ inSpan (AccountView.ownerPtr h.mkt) 32 x ∨
      inSpan (h.mkt + ABI.accDataLenOffset) 8 x ∨ inSpan h.pid 32 x) →
    ¬ Op17Wall h.d h.m h.p (legPtrAt h.p h.i) x
  mktHdrValid : SpanValid (AccountView.keyPtr h.mkt) 32 ∧ SpanValid (AccountView.ownerPtr h.mkt) 32 ∧
    SpanValid (h.mkt + ABI.accDataLenOffset) 8 ∧ SpanValid h.pid 32

/-- Pure amount selected by the handler, using the collateral left by the complete waterfall. -/
def mtmFee (H : PortfolioHeader) (L Q : Leg) (M : Market) : UInt64 :=
  minU (UInt64.ofNat (coverMaxFeeNat Q M)) (H.capital + L.lockedMm)

/-- The post-fee takeover resources refer to the same instruction and target. -/
structure Mode1TakeoverAt {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) (u : SvmState) where
  resources : TakeoverResources u
  dex : resources.dex = h.dex
  mkt : resources.mkt = h.mkt
  victim : resources.victim = h.victim
  tokProg : resources.tokProg = h.tokProg
  pid : resources.pid = h.pid
  nAcc : resources.nAcc = h.nAcc
  index : resources.i = h.i
  slot : resources.slot = h.slot
  marketId : resources.M.marketId = h.M.marketId
  side : resources.L.side = h.L.side
  raw : resources.L.rawBasis = h.L.rawBasis
  mmBound : resources.H.totalMm.toNat ≤ h.H.totalMm.toNat
  count : activeLegCount u h.p = activeLegCount h.sIn h.p

/-- The three constructed arithmetic steps fix the runtime metadata at the fee input. -/
def Mode1FeeMathTrace {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    (b : SvmState) (M : Market) (w : SvmState) : Prop :=
  ∃ (eff notional maxFee : UInt64) (e v : SvmState),
    sideEffQty h.m h.L.side h.L.rawBasis b = .ok eff e ∧
    mulDiv64Ceil eff M.markPrice POS_SCALE e = .ok notional v ∧
    mulDiv64 notional M.liqFeeBps BPS_DEN v = .ok maxFee w

/-- Only data-level fee and takeover resources are requested at the computed arithmetic states. -/
structure Mode1PostFreshResources {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    (b : SvmState) (ctx : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) where
  notionalFit : coverNotionalNat h.L M < 2 ^ 64
  feeBps : M.liqFeeBps.toNat ≤ BPS_DEN.toNat
  fee : ∀ w, MemStackOr b w (fun _ => False) → StackRoom w 1400 → Mode1FeeMathTrace h b M w →
    FeeBlockResources w h.d h.m h.p (legPtrAt h.p h.i) D H L (mtmFee H L h.L M)
      h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex)
  takeover : ∀ w u, MemStackOr b w (fun _ => False) → Mode1FeeMathTrace h b M w →
    TypedLiqPhases.liqFeeBlock h.d h.p (legPtrAt h.p h.i) H.capital L.lockedMm (mtmFee H L h.L M)
      h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex) w = .ok () u →
    Ctx u u h.d h.m h.p (legPtrAt h.p h.i) (TypedLiqPhases.feeDex D (mtmFee H L h.L M)) M
      (feeHeader H (mtmFee H L h.L M)) (feeLeg H L (mtmFee H L h.L M)) →
    Nonempty {r : Mode1TakeoverAt h u // r.resources.freshCtx = ctx}

/-- Construct the compiled fee arithmetic, real SPL transfer, and takeover tail. -/
theorem mode1_postFresh_constructive {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    {b : SvmState} {ctx : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx h.sIn b h.d h.m h.p (legPtrAt h.p h.i) D M H L)
    (room : StackRoom b 1500)
    (breach : H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat < L.cachedMm.toNat)
    (r : Mode1PostFreshResources h b ctx D M H L) :
    ∃ t, TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt h.p h.i) L.posPnl h.L.rawBasis 0 H.capital L.lockedMm L.cachedMm 0 1 h.L.side
        (TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
          h.L.rawBasis h.slot h.M.marketId ctx h.i) b = .ok () t ∧
      (Leg.read t (legPtrAt h.p h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
      (PortfolioHeader.read t h.p).totalMm.toNat < h.H.totalMm.toNat ∧
      activeLegCount t h.p < activeLegCount h.sIn h.p := by
  have f := h.frame.leg h.idx
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have availFit : H.capital.toNat + L.lockedMm.toNat < 2 ^ 64 := by
    have := L.cachedMm.toNat_lt
    omega
  obtain ⟨eff, e, effRun, effVal, effStep⟩ := sideEffQty_exists c.rm h.L sideNe h.risk
    (room.mono (by omega))
  have ce := c.stackOnly f effStep.2.1
  have roomE : StackRoom e 1492 := effStep.1.room_after (room.mono (by omega))
  obtain ⟨notional, v, notRun, notVal, -, notStep, notMem, -⟩ :=
    mulDiv64Ceil_succeeds_full eff M.markPrice POS_SCALE e (by decide)
      (by
        rw [effVal]
        exact r.notionalFit) (roomE.mono (by omega))
  have cv := ce.stackOnly f (memStackOr_false_of_stack notMem)
  have roomV : StackRoom v 1484 := notStep.room_after (roomE.mono (by omega))
  have maxBound : coverMaxFeeNat h.L M < 2 ^ 64 := by
    have le : coverMaxFeeNat h.L M ≤ coverNotionalNat h.L M := by
      unfold coverMaxFeeNat floorMulDiv
      have bound : coverNotionalNat h.L M * M.liqFeeBps.toNat / BPS_DEN.toNat ≤
          coverNotionalNat h.L M * BPS_DEN.toNat / BPS_DEN.toNat :=
        Nat.div_le_div_right (Nat.mul_le_mul_left (coverNotionalNat h.L M) r.feeBps)
      rw [Nat.mul_comm _ BPS_DEN.toNat,
        Nat.mul_div_cancel_left _ (by decide : 0 < BPS_DEN.toNat)] at bound
      exact bound
    exact Nat.lt_of_le_of_lt le r.notionalFit
  obtain ⟨maxFee, w, maxRun, maxVal, -, maxStep, maxMem, -⟩ :=
    mulDiv64_succeeds_full notional M.liqFeeBps BPS_DEN v (by decide)
      (by
        rw [notVal, effVal]
        exact maxBound) (roomV.mono (by omega))
  have cw := cv.stackOnly f (memStackOr_false_of_stack maxMem)
  have roomW : StackRoom w 1476 := maxStep.room_after (roomV.mono (by omega))
  have bw : MemStackOr b w (fun _ => False) :=
    (effStep.2.1.trans_same (memStackOr_false_of_stack notMem)).trans_same
      (memStackOr_false_of_stack maxMem)
  have maxEq : maxFee = UInt64.ofNat (coverMaxFeeNat h.L M) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt maxBound, maxVal, notVal, effVal]
    rfl
  have trace : Mode1FeeMathTrace h b M w := ⟨eff, notional, maxFee, e, v, effRun, notRun, maxRun⟩
  obtain fr := r.fee w bw (roomW.mono (by omega)) trace
  have localCtx : Ctx w w h.d h.m h.p (legPtrAt h.p h.i) D M H L :=
    ⟨cw.rd, cw.rm, cw.rh, cw.rl, MemStackOr.refl _ _⟩
  obtain ⟨u, feeRun, cu, -, -, -, -⟩ := feeBlock_all_fees f localCtx (mtmFee H L h.L M)
    h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex)
    fr.avail fr.locked fr.capital fr.vault fr.ready fr.sourceFrame fr.destFrame
    fr.dexDisj fr.mktDisj fr.hdrDisj fr.legDisj
  obtain ⟨⟨tr, ctxEq⟩⟩ := r.takeover w u bw trace feeRun cu
  obtain ⟨t, tail, -, raw, mm, count, -⟩ := mode1_takeover_exists tr.resources
  have tailRun : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
      h.L.rawBasis h.slot h.M.marketId ctx h.i u = .ok () t := by
    simpa only [tr.dex, tr.mkt, tr.victim, tr.tokProg, tr.pid, tr.nAcc, tr.index, tr.slot,
      tr.marketId, tr.side, tr.raw, ctxEq] using tail
  have run : TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
      (legPtrAt h.p h.i) L.posPnl h.L.rawBasis 0 H.capital L.lockedMm L.cachedMm 0 1 h.L.side
      (TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
        h.L.rawBasis h.slot h.M.marketId ctx h.i) b = .ok () t := by
    unfold TypedLiqPhases.liqPostFresh
    have check := core_isLiquidatable_check_true H.capital L.lockedMm L.posPnl L.cachedMm 0 b
      (Nat.lt_trans breach L.cachedMm.toNat_lt) (Or.inr breach)
    unfold coreIsLiquidatableCheck at check
    obtain ⟨a, v1, add1, rest⟩ := (bind_ok_iff ..).mp check
    obtain ⟨eq, v2, add2, guardRun⟩ := (bind_ok_iff ..).mp rest
    have v1eq : v1 = b := ((checkedAdd64_ok_iff H.capital L.lockedMm a b v1).mp add1).2.2.2
    subst v1
    have v2eq : v2 = b := ((checkedAdd64_ok_iff a L.posPnl eq b v2).mp add2).2.2.2
    subst v2
    refine bind_step add1 (bind_step add2 (bind_step guardRun (bind_step (guard rfl)
      (bind_step (fieldRun Market.markPrice c.rm) (bind_step effRun (bind_step notRun
      (bind_step (fieldRun Market.liqFeeBps cv.rm) (bind_step maxRun ?_))))))))
    simp only [show ¬ (0 : UInt64) > 0 by decide, ↓reduceIte]
    have amount : (if maxFee < a then maxFee else a) = mtmFee H L h.L M := by
      have addEq := ((checkedAdd64_ok_iff H.capital L.lockedMm a b b).mp add1).2.1
      rw [addEq, maxEq]
      rfl
    rw [amount, TypedLiqPhases.liqFeeThen_eq]
    exact bind_step feeRun tailRun
  have raw' : (Leg.read t (legPtrAt h.p h.i)).rawBasis.toNat < h.L.rawBasis.toNat := by
    simpa only [TakeoverResources.pT, tr.victim, tr.index, tr.raw] using raw
  have mm' : (PortfolioHeader.read t h.p).totalMm.toNat < h.H.totalMm.toNat := by
    have m := tr.mmBound
    simp only [TakeoverResources.pT, tr.victim] at mm
    change (PortfolioHeader.read t h.p).totalMm.toNat < tr.resources.H.totalMm.toNat at mm
    omega
  have count' : activeLegCount t h.p < activeLegCount h.sIn h.p := by
    simp only [TakeoverResources.pT, tr.victim] at count
    change activeLegCount t h.p + 1 = activeLegCount u h.p at count
    rw [tr.count] at count
    omega
  exact ⟨t, run, raw', mm', count'⟩

/-- Continuation resources are data about the constructed settlement and fee states.
The maintenance guard is deliberately absent and is derived from the common MTM bundle. -/
structure Mode1MtmConditions (input : Ptr) (s : SvmState) where
  wire : Mode1MtmWire input s
  settlement : SolventSettlementResources wire.D wire.M wire.H wire.L
  continuation : ∀ t D M H L,
    settleAndRefreshLeg wire.d wire.m wire.p wire.i wire.slot false wire.sIn = .ok 0 t →
    Ctx wire.sIn t wire.d wire.m wire.p (legPtrAt wire.p wire.i) D M H L →
    Nonempty {r : Mode1FreshResources wire t H L //
      ∀ b, checkAllLegsFreshLoop wire.p
          (freshSetupState wire.mkt wire.pid r.trailStart
            (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t).stackSp wire.slot 0 false
          (freshSetupState wire.mkt wire.pid r.trailStart
            (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t) = .ok () b →
        Ctx wire.sIn b wire.d wire.m wire.p (legPtrAt wire.p wire.i) D M H L →
        Nonempty (Mode1PostFreshResources wire b
          (freshSetupState wire.mkt wire.pid r.trailStart
            (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t).stackSp D M H L)}

/-- Constructive Mode 1 liquidation over opcode 12, with full solvent settlement, the derived
MTM guard, the actual fee transfer, and the actual keeper takeover. -/
theorem multiLeg_mode1_mtm_constructive {input : Ptr} {s : SvmState}
    (h : Mode1MtmConditions input s)
    (bundle : MultiLegBreachLiqBundle h.wire.sIn h.wire.p h.wire.i h.wire.M h.wire.H h.wire.L)
    (zero : legShortfallNat h.wire.H h.wire.L h.wire.M = 0) :
    ∃ t, Core.dispatch input s = .ok () t ∧
      (Leg.read t (legPtrAt h.wire.p h.wire.i)).rawBasis.toNat < h.wire.L.rawBasis.toNat ∧
      (PortfolioHeader.read t h.wire.p).totalMm.toNat < h.wire.H.totalMm.toNat ∧
      activeLegCount t h.wire.p < activeLegCount h.wire.sIn h.wire.p := by
  let w := h.wire
  let r := h.settlement
  have solvent := (shortfall_zero_iff_solvent w.H w.L w.M).mp zero
  obtain ⟨t, D, M, H, L, settle, ct, breach, -⟩ := mode1_mtm_settle_guard w.frame w.idx w.slot
    w.reads (w.room.mono (by omega)) r.side r.risk r.active solvent r.posLeTot r.lockLe r.debitLe
    r.insFit r.totalInsFit r.poolFit r.resFit r.fits r.totPool r.pnlTot r.pnlPool r.pnlRes
    r.capFit r.dexCapFit r.syncFits r.totWinPool r.totLossPool r.pnlWinFit r.pnlMidRes
    r.gainCapFit r.gainDexCapFit bundle r.fresh
  obtain ⟨⟨fresh, postFresh⟩⟩ := h.continuation t D M H L settle ct
  have st : StackStep w.sIn t 56 :=
    ((TypedTradeWire1.settle_idk w.frame w.idx w.slot false).run
      (fun _ => w.room.mono (by omega)) settle).1
  have roomT : StackRoom t 1992 := st.room_after (w.room.mono (by omega))
  let a := freshSetupState w.mkt w.pid fresh.trailStart (if w.nAcc > 9 then w.nAcc - 9 else 0) t
  have setup : multiLegMode1Setup w.mkt w.pid w.tokProg w.nAcc t = .ok a.stackSp a :=
    multiLeg_mode1_setup (ko := fresh.ko) (kp := fresh.kp) (roomT.mono (by omega)) w.nine fresh.cursors
  obtain ⟨b, freshRun, cb, -, roomB⟩ := checkAllLegsFreshLoop_multiLeg_exists w.frame w.idx ct
    (op17_wall_of_ctx (w.frame.leg w.idx) ct) (roomT.mono (by omega))
    (rem := 1500) fresh.stamp fresh.supplied fresh.siblings fresh.sameMarket fresh.trailFit
    fresh.mktHdr fresh.mktHdrValid
  obtain ⟨afterFresh⟩ := postFresh b freshRun cb
  obtain ⟨f, suffix, raw, mm, count⟩ := mode1_postFresh_constructive w cb roomB breach afterFresh
  have next : mode1MtmNext w H L t = .ok () f := by
    unfold mode1MtmNext
    exact bind_step setup (bind_step freshRun suffix)
  have handler := mode1_mtm_wire_prefix w settle ct next
  have dispatch : Core.dispatch input s = .ok () f := by
    rw [TypedChainComposition.dispatch_eq_route w.parse w.ixLen, w.opcode]
    exact handler
  exact ⟨f, dispatch, raw, mm, count⟩

/-- Both branches use the one target in `bundle`. The wire/resource preconditions are requested
only for the branch selected by the computed shortfall, without a solvency premise on the bundle. -/
structure MultiLegLiquidationResources {sIn : SvmState} {pfl : Ptr} {idx : UInt64}
    {M : Market} {H : PortfolioHeader} {L : Leg}
    (input : Ptr) (s : SvmState) (bundle : MultiLegBreachLiqBundle sIn pfl idx M H L) where
  mode0 : 0 < legShortfallNat H L M →
    Nonempty {h : MultiLegMode0Conditions input s //
      h.sIn = sIn ∧ AccountView.dataPtr h.victim = pfl ∧ h.i = idx ∧ h.M = M ∧ h.H = H ∧ h.L = L}
  mode1 : legShortfallNat H L M = 0 →
    Nonempty {h : Mode1MtmConditions input s //
      h.wire.sIn = sIn ∧ h.wire.p = pfl ∧ h.wire.i = idx ∧
      h.wire.M = M ∧ h.wire.H = H ∧ h.wire.L = L}

/-- A single maintenance-breach cover: choose Mode 0 for positive shortfall and Mode 1 for zero
shortfall. Both dispatches clear the same target and strictly reduce all three risk measures. -/
theorem multiLeg_underMaintenance_liquidation_cover {input : Ptr} {s sIn : SvmState}
    {pfl : Ptr} {idx : UInt64} {M : Market} {H : PortfolioHeader} {L : Leg}
    (bundle : MultiLegBreachLiqBundle sIn pfl idx M H L)
    (resources : MultiLegLiquidationResources input s bundle) :
    ∃ (mode : UInt8) (t : SvmState),
      ((mode = 0 ∧ 0 < legShortfallNat H L M) ∨ (mode = 1 ∧ legShortfallNat H L M = 0)) ∧
      Core.dispatch input s = .ok () t ∧
      (Leg.read t (legPtrAt pfl idx)).rawBasis.toNat < L.rawBasis.toNat ∧
      (PortfolioHeader.read t pfl).totalMm.toNat < H.totalMm.toNat ∧
      activeLegCount t pfl < activeLegCount sIn pfl := by
  by_cases positive : 0 < legShortfallNat H L M
  · obtain ⟨⟨h, hs, hp, hi, hm, hh, hl⟩⟩ := resources.mode0 positive
    have b : MultiLegBreachLiqBundle h.sIn (AccountView.dataPtr h.victim) h.i h.M h.H h.L := by
      simpa only [hs, hp, hi, hm, hh, hl] using bundle
    obtain ⟨-, t, run, raw, mm, count⟩ := multiLeg_mode0_common_target h b
    refine ⟨0, t, Or.inl ⟨rfl, positive⟩, run, ?_⟩
    simpa only [hs, hp, hi, hh, hl] using And.intro raw (And.intro mm count)
  · have zero : legShortfallNat H L M = 0 := by omega
    obtain ⟨⟨h, hs, hp, hi, hm, hh, hl⟩⟩ := resources.mode1 zero
    have b : MultiLegBreachLiqBundle h.wire.sIn h.wire.p h.wire.i h.wire.M h.wire.H h.wire.L := by
      simpa only [hs, hp, hi, hm, hh, hl] using bundle
    obtain ⟨t, run, raw, mm, count⟩ := multiLeg_mode1_mtm_constructive h b (by
      simpa only [hh, hl, hm] using zero)
    refine ⟨1, t, Or.inr ⟨rfl, zero⟩, run, ?_⟩
    simpa only [hs, hp, hi, hh, hl] using And.intro raw (And.intro mm count)


/-- The existing kernel-checked two-leg fixture instantiates the unified cover at its actual target. -/
theorem multiLeg_mode0_cover_witness :
    ∃ h : MultiLegMode0Conditions ACC_MEM_LO witSetup.slots.sPre,
      ∃ bundle : MultiLegBreachLiqBundle h.sIn (AccountView.dataPtr h.victim) h.i h.M h.H h.L,
        Nonempty (MultiLegLiquidationResources ACC_MEM_LO witSetup.slots.sPre bundle) ∧
        0 < legShortfallNat h.H h.L h.M ∧
        activeLegCount h.sIn (AccountView.dataPtr h.victim) = 2 ∧
        ∃ t, Core.dispatch ACC_MEM_LO witSetup.slots.sPre = .ok () t ∧
          (Leg.read t (legPtrAt (AccountView.dataPtr h.victim) h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
          (PortfolioHeader.read t (AccountView.dataPtr h.victim)).totalMm.toNat < h.H.totalMm.toNat ∧
          activeLegCount t (AccountView.dataPtr h.victim) <
            activeLegCount h.sIn (AccountView.dataPtr h.victim) := by
  obtain ⟨h⟩ := multiLeg_two_leg_mode0_witness.1
  obtain ⟨clk, oldPost, clock, count, _⟩ := multiLeg_two_leg_mode0_witness.2
  let b := witSetup.slots
  have unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
        b.slotPtr 6, LeanSVM.Verify.TxBuilderAuto.ixSlice b, b.progIdPtr) b.sPre :=
    bind_step (LeanSVM.Verify.TxForward.fwd_unpack7 b PErr.aliasedAccounts (by decide)
      (fun j _ => witSetup.nonDup j)).run rfl
  have victim : h.victim = b.slotPtr 2 :=
    congrArg (fun x => x.2.2.1) (SvmStep.ok.inj (h.unpack.symm.trans unpack)).1
  have sampled : h.sIn = clk := (SvmStep.ok.inj (h.clock.symm.trans clock)).2
  have two : activeLegCount h.sIn (AccountView.dataPtr h.victim) = 2 := by
    simpa only [victim, sampled, b, TxSlotBundle.dataPtr] using count
  have gainZero : legGainNat h.L h.M = 0 := by
    unfold legGainNat winGain
    rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt h.loss))]
    rfl
  let bundle : MultiLegBreachLiqBundle h.sIn (AccountView.dataPtr h.victim) h.i h.M h.H h.L :=
    { coherent := h.coherent
      index := h.idx
      multiLeg := by omega
      header := h.reads.rh
      leg := h.reads.rl
      mtmBreach := by simpa only [gainZero, Nat.add_zero] using h.equityBreach
      sibCovered := h.sibCovered }
  have target := (bundle_target_breach bundle).2.2
  have loss := h.lossCoversMm
  have positive : 0 < legShortfallNat h.H h.L h.M := by
    unfold legShortfallNat
    omega
  let resources : MultiLegLiquidationResources ACC_MEM_LO witSetup.slots.sPre bundle :=
    { mode0 := fun _ => ⟨⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      mode1 := fun zero => False.elim (Nat.ne_of_gt positive zero) }
  obtain ⟨mode, t, -, dispatch, raw, mm, countDrop⟩ :=
    multiLeg_underMaintenance_liquidation_cover bundle resources
  exact ⟨h, bundle, ⟨resources⟩, positive, two, t, dispatch, raw, mm, countDrop⟩

namespace Mode1KernelWitness
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Verify.TypedLiqChainCommit Percolator.Verify.TypedLiqMode1Chain

def mwSlot : UInt64 := 100
private def mwPid : Pubkey := TypedChainComposition.concreteTypedWorld.progId
private def mwDexKey : Pubkey := TypedChainComposition.concreteTypedWorld.dexKey
private def mwM0Key : Pubkey := ⟨2, 0, 0, 0⟩
private def mwPflKey : Pubkey := ⟨3, 0, 0, 0⟩
private def mwLiqTokKey : Pubkey := ⟨4, 0, 0, 0⟩
private def mwMintKey : Pubkey := ⟨5, 0, 0, 0⟩
private def mwVaultKey : Pubkey := TypedChainComposition.concreteTypedWorld.vaultKey
private def mwM1Key : Pubkey := ⟨8, 0, 0, 0⟩
private def mwOwnerKey : Pubkey := ⟨9, 0, 0, 0⟩
private def mwKpKey : Pubkey := ⟨11, 0, 0, 0⟩
private def mwKoKey : Pubkey := ⟨12, 0, 0, 0⟩

private def mwDexData : ByteArray :=
  witSparseBytes 136 (
    witU32 Dex.magicOff.toNat MAGIC_DEX ++
    [(Dex.vaultBumpOff.toNat, 255)] ++
    witPubkey Dex.quoteMintOff.toNat mwMintKey ++
    witPubkey Dex.vaultPdaOff.toNat mwVaultKey ++
    witU64 Dex.vaultBalanceOff.toNat 1120 ++
    witU64 Dex.totalCapitalOff.toNat 100 ++
    witU64 Dex.totalResidualOff.toNat 1000 ++
    witU64 Dex.totalBufferOff.toNat 20)

private def mwMktData (mid : UInt64) : ByteArray :=
  witSparseBytes 464 (
    witU32 Market.magicOff.toNat MAGIC_MARKET ++
    witU64 Market.marketIdOff.toNat mid ++
    witPubkey Market.dexOff.toNat mwDexKey ++
    witU64 Market.markPriceOff.toNat 100 ++
    witU64 Market.lastOracleSlotOff.toNat mwSlot ++
    witU64 Market.maxStalenessOff.toNat 10 ++
    witU64 Market.imBpsOff.toNat 200 ++
    witU64 Market.mmBpsOff.toNat 100 ++
    witU64 Market.liqFeeBpsOff.toNat 100 ++
    witU64 Market.realizedPoolOff.toNat 1000 ++
    witU64 Market.totalPosPnlOff.toNat 5 ++
    witU64 Market.oiLongOff.toNat POS_SCALE ++
    witU64 Market.oiShortOff.toNat POS_SCALE ++
    witU64 Market.rawBasisLongOff.toNat POS_SCALE ++
    witU64 Market.rawBasisShortOff.toNat POS_SCALE ++
    witU64 Market.adlLongOff.toNat ADL_ONE ++
    witU64 Market.adlShortOff.toNat ADL_ONE ++
    witU64 Market.kLongOff.toNat K_SCALE ++
    witU64 Market.kShortOff.toNat K_SCALE ++
    witU64 Market.activeLegsOff.toNat 1 ++
    witU64 Market.minMmOff.toNat 100 ++
    witU64 Market.bufferOff.toNat 10)

private def mwPflData : ByteArray :=
  witSparseBytes 976 (
    witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 2)] ++
    witU64 PortfolioHeader.portfolioIdOff.toNat 1 ++
    witU64 PortfolioHeader.totalLockedMmOff.toNat 110 ++
    witPubkey PortfolioHeader.dexOff.toNat mwDexKey ++
    witPubkey PortfolioHeader.ownerOff.toNat mwOwnerKey ++
    witU64 PortfolioHeader.capitalOff.toNat 10 ++
    witU64 PortfolioHeader.totalMmOff.toNat 200 ++
    witU64 PortfolioHeader.totalImOff.toNat 200 ++
    [(144 + Leg.activeOff.toNat, 1),
     (144 + Leg.sideOff.toNat, SIDE_LONG),
     (144 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (144 + Leg.marketIdOff.toNat) 1 ++
    witPubkey (144 + Leg.marketOff.toNat) mwM0Key ++
    witU64 (144 + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (144 + Leg.entryKOff.toNat) 210000 ++
    witU64 (144 + Leg.cachedMmOff.toNat) 100 ++
    witU64 (144 + Leg.cachedImOff.toNat) 100 ++
    witU64 (144 + Leg.posPnlOff.toNat) 5 ++
    witU64 (144 + Leg.lockedMmOff.toNat) 10 ++
    witU64 (144 + Leg.lastRefreshSlotOff.toNat) mwSlot ++
    [(248 + Leg.activeOff.toNat, 1),
     (248 + Leg.sideOff.toNat, SIDE_SHORT),
     (248 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (248 + Leg.marketIdOff.toNat) 2 ++
    witPubkey (248 + Leg.marketOff.toNat) mwM1Key ++
    witU64 (248 + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (248 + Leg.entryKOff.toNat) K_SCALE ++
    witU64 (248 + Leg.cachedMmOff.toNat) 100 ++
    witU64 (248 + Leg.cachedImOff.toNat) 100 ++
    witU64 (248 + Leg.lastRefreshSlotOff.toNat) mwSlot ++
    witU64 (248 + Leg.lockedMmOff.toNat) 100)

/-- Keeper portfolio: no legs and `1000` free capital to back the taken-over leg. -/
private def mwKpData : ByteArray :=
  witSparseBytes 976 (
    witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    witU64 PortfolioHeader.portfolioIdOff.toNat 2 ++
    witPubkey PortfolioHeader.dexOff.toNat mwDexKey ++
    witPubkey PortfolioHeader.ownerOff.toNat mwKoKey ++
    witU64 PortfolioHeader.capitalOff.toNat 1000)

private def mwDexAcct : ChainAcct :=
  { key := mwDexKey, owner := mwPid, lamports := 1, data := mwDexData, executable := false }
private def mwM0Acct : ChainAcct :=
  { key := mwM0Key, owner := mwPid, lamports := 1, data := mwMktData 1, executable := false }
private def mwM1Acct : ChainAcct :=
  { key := mwM1Key, owner := mwPid, lamports := 1, data := mwMktData 2, executable := false }
private def mwPflAcct : ChainAcct :=
  { key := mwPflKey, owner := mwPid, lamports := 1, data := mwPflData, executable := false }
private def mwKpAcct : ChainAcct :=
  { key := mwKpKey, owner := mwPid, lamports := 1, data := mwKpData, executable := false }
private def mwTokenData (amount : UInt64) : ByteArray :=
  witSparseBytes 165 (witPubkey 0 mwMintKey ++ witPubkey 32 mwVaultKey ++
    witU64 64 amount ++ [(108, 1)])

private def mwEmptyAcct (k : Pubkey) : ChainAcct :=
  { key := k, owner := splTokenProgId, lamports := 1,
    data := if k = mwMintKey then witSparseBytes 82 [(45, 1)]
      else if k = mwVaultKey then mwTokenData 1120
      else if k = mwLiqTokKey then mwTokenData 0 else ByteArray.empty,
    executable := decide (k = splTokenProgId) }

abbrev mwMetas : List TxAccMeta :=
  [⟨mwDexKey, true⟩, ⟨mwM0Key, true⟩, ⟨mwPflKey, true⟩, ⟨mwLiqTokKey, true⟩, ⟨mwMintKey, false⟩,
   ⟨mwVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨mwKpKey, true⟩, ⟨mwKoKey, false⟩, ⟨mwM1Key, false⟩]

def mwChain : Chain :=
  { slot := mwSlot
    accts := fun k =>
      if k = mwDexKey then some mwDexAcct
      else if k = mwM0Key then some mwM0Acct
      else if k = mwPflKey then some mwPflAcct
      else if k = mwLiqTokKey then some (mwEmptyAcct mwLiqTokKey)
      else if k = mwMintKey then some (mwEmptyAcct mwMintKey)
      else if k = mwVaultKey then some (mwEmptyAcct mwVaultKey)
      else if k = splTokenProgId then some (mwEmptyAcct splTokenProgId)
      else if k = mwKpKey then some mwKpAcct
      else if k = mwKoKey then some (mwEmptyAcct mwKoKey)
      else if k = mwM1Key then some mwM1Acct
      else none
    keysConsistent := fun k a h => by
      split at h
      · rename_i h0
        rw [Option.some.inj h.symm, h0]
        rfl
      split at h
      · rename_i h1
        rw [Option.some.inj h.symm, h1]
        rfl
      split at h
      · rename_i h2
        rw [Option.some.inj h.symm, h2]
        rfl
      split at h
      · rename_i h3
        rw [Option.some.inj h.symm, h3]
        rfl
      split at h
      · rename_i h4
        rw [Option.some.inj h.symm, h4]
        rfl
      split at h
      · rename_i h5
        rw [Option.some.inj h.symm, h5]
        rfl
      split at h
      · rename_i h6
        rw [Option.some.inj h.symm, h6]
        rfl
      split at h
      · rename_i h7
        rw [Option.some.inj h.symm, h7]
        rfl
      split at h
      · rename_i h8
        rw [Option.some.inj h.symm, h8]
        rfl
      split at h
      · rename_i h9
        rw [Option.some.inj h.symm, h9]
        rfl
      cases h }


def pre : SvmState := serializeTx mwChain mwMetas [mwKoKey] liqMode1Ix mwPid

def account (i : Nat) : AccountView := accPtr ACC_MEM_LO (txAccSpecs mwChain mwMetas [mwKoKey]) i

def portfolio : Ptr := AccountView.dataPtr (account 2)
def target (s : SvmState) : Leg := Leg.read s (legPtrAt portfolio 0)
def header (s : SvmState) : PortfolioHeader := PortfolioHeader.read s portfolio
def market (s : SvmState) : Market := Market.read s (AccountView.dataPtr (account 1))

abbrev FixtureFacts : Prop :=
  activeLegCount pre portfolio = 2 ∧
  legShortfallNat (header pre) (target pre) (market pre) = 0 ∧
  0 < (header pre).capital.toNat ∧ 0 < (target pre).lockedMm.toNat ∧
  0 < (target pre).posPnl.toNat ∧ 0 < (market pre).liqFeeBps.toNat ∧
  (target pre).entryK ≠ kSideOf (target pre) (market pre) ∧
  (target pre).posPnl.toNat < legLossNat (target pre) (market pre) ∧
  0 < (solventFree (header pre) (target pre) (market pre)).toNat ∧
  0 < (solventLock (header pre) (target pre) (market pre)).toNat ∧
  0 < (market pre).markPrice.toNat ∧ 0 < coverFeeNat (header pre) (target pre) (market pre) ∧
  portfolioEquityNat pre portfolio + legGainNat (target pre) (market pre) < portfolioMmNat pre portfolio

/-- All three loss tiers are nonzero, the solvent remainder is nonzero, and the mark charges a fee. -/
theorem fixture_facts : FixtureFacts := by decide +kernel

abbrev Progress (t : SvmState) : Prop :=
  (target t).rawBasis.toNat < (target pre).rawBasis.toNat ∧
  (header t).totalMm.toNat < (header pre).totalMm.toNat ∧
  activeLegCount t portfolio < activeLegCount pre portfolio ∧
  splBalance t (account 5) = 1119 ∧ splBalance t (account 3) = 1

def executionCheck : Bool :=
  match Core.dispatch ACC_MEM_LO pre with
  | .ok _ t => decide (Progress t)
  | .err _ _ => false

/-- Independent kernel evaluation of the real opcode-12 Mode-1 dispatch and positive SPL fee. -/
theorem execution_checked : executionCheck = true := by decide +kernel

theorem mode1_positive_fee_dispatch_witness :
    FixtureFacts ∧ ∃ t, Core.dispatch ACC_MEM_LO pre = .ok () t ∧ Progress t := by
  refine ⟨fixture_facts, ?_⟩
  have check := execution_checked
  unfold executionCheck at check
  cases run : Core.dispatch ACC_MEM_LO pre with
  | err code t => simp only [run, Bool.false_eq_true] at check
  | ok value t =>
    cases value
    rw [run, decide_eq_true_eq] at check
    exact ⟨t, rfl, check⟩

def sampled : SvmState :=
  match Core.Kernels.getClockSlot pre with
  | .ok _ t => t
  | .err _ t => t

/-- Exact eight-slot coherence at the actual post-clock settlement input. -/
theorem fixture_coherent : PortfolioMarginCoherent sampled portfolio := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PflMmExactRead
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj
    rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

/-- The positive-fee solvent fixture satisfies the common target bundle. -/
theorem fixture_bundle :
    MultiLegBreachLiqBundle sampled portfolio 0 (market sampled) (header sampled) (target sampled) := by
  refine ⟨fixture_coherent, by decide, ?_, rfl, rfl, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro j hj ne
    rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (ne rfl)
    all_goals decide +kernel

end Mode1KernelWitness

end Percolator.Verify.TypedLiqMultiLegFinal

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMultiLegFinal."
