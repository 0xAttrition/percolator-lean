/-
  Percolator.Verify.TypedKernelInvMkt
  Market-side shared-kernel invariants (`MktGlobalInv`, `DexBucketsConserved`, `mktFrozenFields`) proved directly on the
  compiled kernels of `Percolator.Core.Kernels`, on top of the exact `Ctx` / `MemStackOr` frames of `TypedKernelSpecs`.
-/
import LeanSVM
import Percolator.Layout
import Percolator.Core.Kernels
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedChainComposition

namespace Percolator.Core.Kernels.Specs.InvMkt

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition (MktGlobalInv DexBucketsConserved mktFrozenFields)

theorem u64_eq_zero_of_toNat {x : UInt64} (h : x.toNat = 0) : x = 0 :=
  UInt64.toNat_inj.mp (by rw [h]; rfl)

/-! ### 1. `deriveAdlU64` -/

theorem deriveAdlU64_le_one {oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : deriveAdlU64 oi raw s = .ok r s') : r ≤ ADL_ONE := by
  obtain ⟨-, hle, -⟩ := deriveAdlU64_spec hSp h
  exact UInt64.le_iff_toNat_le.mpr (by rw [c_adl_one]; exact hle)

/-! ### 2. `creditMarketFromLoser` -/

/-- The `creditMarketFromLoser` market-record update preserves `MktGlobalInv` and the authority keys. -/
theorem credit_mkt_inv {M : Market} {capDeb : UInt64} (hI : MktGlobalInv M) :
    MktGlobalInv { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                          insurance := M.insurance + minU capDeb M.insFronted,
                          cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                          realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } := by
  obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
  have hmin := minU_toNat capDeb M.insFronted
  refine ⟨h1, h2, h3, ?_, ?_, h6⟩
  · show _ + _ = 0 ∨ M.insFronted - _ = 0
    by_cases hF : M.insFronted = 0
    · right
      have : (minU capDeb M.insFronted).toNat = 0 := by rw [hmin, hF]; simp
      rw [u64_eq_zero_of_toNat this, hF]; rfl
    · have hR : M.realizedPool = 0 := hmx.resolve_right hF
      by_cases hc : capDeb.toNat ≤ M.insFronted.toNat
      · left
        have hr : (minU capDeb M.insFronted).toNat = capDeb.toNat := by rw [hmin]; omega
        have : (capDeb - minU capDeb M.insFronted).toNat = 0 := by
          rw [u64_sub_toNat (by omega)]; omega
        rw [u64_eq_zero_of_toNat this, hR]; rfl
      · right
        have hr : (minU capDeb M.insFronted).toNat = M.insFronted.toNat := by rw [hmin]; omega
        have : (M.insFronted - minU capDeb M.insFronted).toNat = 0 := by
          rw [u64_sub_toNat (by omega)]; omega
        exact u64_eq_zero_of_toNat this
  · intro hb
    show M.insFronted - _ = 0
    have hF := hz hb
    have : (minU capDeb M.insFronted).toNat = 0 := by rw [hmin, hF]; simp
    rw [u64_eq_zero_of_toNat this, hF]; rfl

/-- **`creditMarketFromLoser` preserves the market invariant.**  `MktGlobalInv` (mutex
    `realizedPool = 0 ∨ insFronted = 0`, `maxFrontBps = 0 → insFronted = 0`, …), the authority keys, and
    `quoteMint` / `vaultPda` / `vaultBalance` are preserved exactly.
    `DexBucketsConserved` holds for the result *after the caller's paired `capDeb` capital debit*
    (`creditMarketFromLoser` only credits `I + R` by exactly `capDeb`; its callers debit `C` or `B` first,
    which the `totalCapital - capDeb` form accounts for). -/
theorem creditMarketFromLoser_preserves_mktInv {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : creditMarketFromLoser d m capDeb s = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M ∧
      D'.quoteMint = D.quoteMint ∧ D'.vaultPda = D.vaultPda ∧ D'.vaultBalance = D.vaultBalance ∧
      D'.totalInsurance.toNat + D'.totalResidual.toNat = D.totalInsurance.toNat + D.totalResidual.toNat + capDeb.toNat ∧
      D'.totalCapital = D.totalCapital ∧ D'.totalRewards = D.totalRewards ∧ D'.totalBuffer = D.totalBuffer ∧
      (capDeb.toNat ≤ D.totalCapital.toNat →
        DexBucketsConserved { D' with totalCapital := D.totalCapital - capDeb }) := by
  obtain ⟨D', M', c, hD', hM', -, hsum⟩ := creditMarketFromLoser_spec f capDeb s s' hD hM hH hL h
  subst hD' hM'
  refine ⟨_, _, c, credit_mkt_inv hI, rfl, rfl, rfl, rfl, hsum, rfl, rfl, rfl, fun hle => ?_⟩
  unfold DexBucketsConserved at hC ⊢
  show (D.totalCapital - capDeb).toNat + _ + _ + _ + _ = _
  rw [u64_sub_toNat hle]
  dsimp only at hsum ⊢
  omega


/-! ### 3. `realizeFrontedPnl` / `realizeWinnerPnl` -/

/-- Market-side invariant bundle shared by the winner-realisation kernels. -/
def KeepsInv (D : Dex) (M : Market) (D' : Dex) (M' : Market) : Prop :=
  MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M ∧ D'.quoteMint = D.quoteMint ∧
    D'.vaultPda = D.vaultPda ∧ D'.vaultBalance = D.vaultBalance ∧ DexBucketsConserved D'

theorem KeepsInv.refl {D : Dex} {M : Market} (hI : MktGlobalInv M) (hC : DexBucketsConserved D) :
    KeepsInv D M D M := ⟨hI, rfl, rfl, rfl, rfl, hC⟩

theorem fronted_mkt_inv {M : Market} {pos rPool totPnl availIns : UInt64} (hI : MktGlobalInv M)
    (hRP : rPool = M.realizedPool) (hAv : M.maxFrontBps = 0 → availIns = 0)
    (hg : totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ pos.toNat ≤ totPnl.toNat) :
    MktGlobalInv { M with realizedPool := M.realizedPool - minU pos rPool,
                          insurance := M.insurance - (pos - minU pos rPool),
                          insFronted := M.insFronted + (pos - minU pos rPool),
                          cumFronted := M.cumFronted + (pos - minU pos rPool),
                          totalPosPnl := M.totalPosPnl - pos } := by
  obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
  have hmin := minU_toNat pos rPool
  subst hRP
  refine ⟨h1, h2, h3, ?_, ?_, h6⟩
  · show M.realizedPool - _ = 0 ∨ M.insFronted + _ = 0
    by_cases hx : (pos - minU pos M.realizedPool).toNat = 0
    · have hx0 := u64_eq_zero_of_toNat hx
      rcases hmx with hR | hF
      · left
        have : (M.realizedPool - minU pos M.realizedPool).toNat = 0 := by
          rw [u64_sub_toNat (by omega), hR]; simp
        exact u64_eq_zero_of_toNat this
      · right; rw [hx0, hF]; rfl
    · left
      have hle : (minU pos M.realizedPool).toNat ≤ pos.toNat := by omega
      have hs := u64_sub_toNat (x := pos) (y := minU pos M.realizedPool) hle
      have : (M.realizedPool - minU pos M.realizedPool).toNat = 0 := by
        rw [u64_sub_toNat (by omega)]; omega
      exact u64_eq_zero_of_toNat this
  · intro hb
    show M.insFronted + _ = 0
    have hF := hz hb
    have hA := hAv hb
    rw [hA] at hg
    have hr : (minU pos M.realizedPool).toNat = pos.toNat := by rw [hmin]; have h0 : (0 : UInt64).toNat = 0 := rfl; omega
    have : (pos - minU pos M.realizedPool).toNat = 0 := by
      rw [u64_sub_toNat (by omega)]; omega
    rw [u64_eq_zero_of_toNat this, hF]; rfl

/-- **`realizeFrontedPnl` preserves the market invariant** (`MktGlobalInv` incl. the
    `realizedPool = 0 ∨ insFronted = 0` mutex and `maxFrontBps = 0 → insFronted = 0`, given that the
    caller offers no fronted liquidity (`availIns = 0`) when `maxFrontBps = 0`), `DexBucketsConserved`,
    `mktFrozenFields`, and `quoteMint` / `vaultPda` / `vaultBalance`. -/
theorem realizeFrontedPnl_preserves_mktInv {d m p lp : Ptr} (f : Frame d m p lp)
    (posPnl rPool totPnl availIns ret : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (hRP : rPool = M.realizedPool) (hAv : M.maxFrontBps = 0 → availIns = 0)
    (h : realizeFrontedPnl d m p posPnl rPool totPnl availIns s = .ok ret s') :
    ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧ KeepsInv D M D' M' := by
  obtain ⟨-, hs | hs⟩ := realizeFrontedPnl_spec f posPnl rPool totPnl availIns ret s s' hD hM hH hL h
  · obtain ⟨-, rfl, -⟩ := hs
    exact ⟨D, M, H, ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩, KeepsInv.refl hI hC⟩
  · obtain ⟨-, hg1, hg2, D', M', H', c, hD', hM', -, -, -, hb, hv, -⟩ := hs
    subst hD' hM'
    refine ⟨_, _, _, c, fronted_mkt_inv hI hRP hAv ⟨hg1, hg2⟩, rfl, rfl, rfl, hv, ?_⟩
    unfold DexBucketsConserved at hC ⊢
    unfold bucketSum at hb
    rw [hv]; omega

theorem winner_direct_mkt_inv {M : Market} {pos : UInt64} (hI : MktGlobalInv M)
    (hpR : pos.toNat ≤ M.realizedPool.toNat) :
    MktGlobalInv { M with realizedPool := M.realizedPool - pos, totalPosPnl := M.totalPosPnl - pos } := by
  obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
  refine ⟨h1, h2, h3, ?_, hz, h6⟩
  show M.realizedPool - pos = 0 ∨ M.insFronted = 0
  rcases hmx with hR | hF
  · left; rw [hR] at hpR ⊢; exact u64_eq_zero_of_toNat (by rw [u64_sub_toNat (by omega)] <;> simp)
  · right; exact hF


theorem frontedFinish_inv {s s1 s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pos ret avail : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D) (hAv : M.maxFrontBps = 0 → avail = 0)
    (h : realizeFrontedPnl d m p pos M.realizedPool M.totalPosPnl avail s1 = .ok ret s') :
    (ret = pos ∧ Ctx s s' d m p lp D M H L ∧ KeepsInv D M D M) ∨
    (ret = 0 ∧ ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧ KeepsInv D M D' M') := by
  obtain ⟨-, hs | hs⟩ := realizeFrontedPnl_spec f pos M.realizedPool M.totalPosPnl avail ret s1 s'
    c.rd c.rm c.rh c.rl h
  · obtain ⟨hr0, rfl, -⟩ := hs
    exact Or.inl ⟨hr0, c, KeepsInv.refl hI hC⟩
  · obtain ⟨hr0, -, -, -⟩ := hs
    obtain ⟨D', M', H', c', hk⟩ := realizeFrontedPnl_preserves_mktInv f pos _ _ avail ret s1 s' c.rd c.rm c.rh c.rl
      hI hC rfl hAv h
    exact Or.inr ⟨hr0, D', M', H', c.trans c', hk⟩

/-- **`realizeWinnerPnl` preserves the market invariant**: it either declines (`ret = posPnl`, records unchanged)
    or pays `posPnl` into `pfl.capital` (`ret = 0`) and then `MktGlobalInv`, `DexBucketsConserved`, `mktFrozenFields`,
    `quoteMint` / `vaultPda` / `vaultBalance` all hold on the resulting records.  (The fronted path is only
    entered when `maxFrontBps > 0`, which discharges the `maxFrontBps = 0 → insFronted = 0` clause.) -/
theorem realizeWinnerPnl_preserves_mktInv {d m p lp : Ptr} (f : Frame d m p lp)
    (posPnl ret : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hSp : StackRoom s 8) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') :
    ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧ KeepsInv D M D' M' ∧ (ret = posPnl ∨ ret = 0) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have dec : ∀ (r : UInt64), r = posPnl → Ctx s s' d m p lp D M H L → ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧
      KeepsInv D M D' M' ∧ (r = posPnl ∨ r = 0) :=
    fun r hr cc => ⟨D, M, H, cc, KeepsInv.refl hI hC, Or.inl hr⟩
  have fin : ∀ {s1 : SvmState} (avail : UInt64), Ctx s s1 d m p lp D M H L → M.maxFrontBps ≠ 0 →
      realizeFrontedPnl d m p posPnl M.realizedPool M.totalPosPnl avail s1 = .ok ret s' →
      ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧ KeepsInv D M D' M' ∧ (ret = posPnl ∨ ret = 0) := by
    intro s1 avail c1 hne hr
    rcases frontedFinish_inv f posPnl ret avail c1 hI hC (fun hz => absurd hz hne) hr with
      ⟨h1, h2, h3⟩ | ⟨h1, D', M', H', h2, h3⟩
    · exact ⟨D, M, H, h2, h3, Or.inl h1⟩
    · exact ⟨D', M', H', h2, h3, Or.inr h1⟩
  unfold realizeWinnerPnl at h
  by_cases hp0 : (posPnl == 0) = true
  · simp only [hp0, ↓reduceIte] at h
    obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨D, M, H, c, KeepsInv.refl hI hC, Or.inr hr0⟩
  · simp only [hp0, Bool.false_eq_true, ↓reduceIte] at h
    getM Market.get_realizedPool_ok_iff
    getM Market.get_totalPosPnl_ok_iff
    getM Market.get_status_ok_iff
    by_cases hst : (M.status != STATUS_ACTIVE) = true
    · simp only [hst, ↓reduceIte] at h
      obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact dec _ hr0 c
    · simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hc : (decide (M.realizedPool ≥ M.totalPosPnl) && decide (M.totalPosPnl > 0)) = true
      · simp only [hc, ↓reduceIte] at h
        sbM Market.read_after_sub_realizedPool
        sbD Dex.read_after_sub_totalResidual
        adH PortfolioHeader.read_after_add_capital
        adD Dex.read_after_add_totalCapital
        sbM Market.read_after_sub_totalPosPnl
        obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at hc
        have hR : posPnl.toNat ≤ M.realizedPool.toNat := by assumption
        have hRd : posPnl.toNat ≤ D.totalResidual.toNat := by assumption
        have hP : posPnl.toNat ≤ M.totalPosPnl.toNat := by assumption
        have hCa : D.totalCapital.toNat + posPnl.toNat < 2 ^ 64 := by assumption
        refine ⟨_, _, _, c, ⟨winner_direct_mkt_inv hI hR, rfl, rfl, rfl, rfl, ?_⟩, Or.inr hr0⟩
        unfold DexBucketsConserved at hC ⊢
        dsimp only
        rw [u64_add_toNat hCa, u64_sub_toNat hRd]; omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        getM Market.get_maxFrontBps_ok_iff
        by_cases hf : (decide (M.maxFrontBps > 0) && decide (M.totalPosPnl > 0)) = true
        · simp only [hf, ↓reduceIte] at h
          have hne : M.maxFrontBps ≠ 0 := by
            intro hz; rw [hz] at hf; simp at hf
          getM Market.get_insurance_ok_iff
          getM Market.get_insFronted_ok_iff
          bd
          obtain ⟨hn, hv, rfl⟩ := checkedAdd_step hk
          subst hv
          by_cases hb : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
          · simp only [hb, ↓reduceIte] at h
            bd
            obtain ⟨hv, rfl⟩ := (pure_ok_iff _ _ _ _).mp hk
            subst hv
            exact fin _ c hne h
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
            bd
            obtain ⟨-, -, -, -, -, hFr, -, -⟩ := mulDiv64_full_spec _ _ _ _ _ _ hSp hk
            have c1 := c.stackOnly f (memStackOr_false_of_stack hFr)
            exact fin _ c1 hne h
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
          exact dec _ hr0 c


theorem sr_of_sp {s s' : SvmState} {n : Nat} (h : StackRoom s n) (e : s'.stackSp = s.stackSp) : StackRoom s' n := by
  unfold StackRoom at *; rw [e]; exact h

/-! ### 4. `closeSingleLegSide` -/

theorem close_tail_long {d m p lp : Ptr} (f : Frame d m p lp) {s0 s1 s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s1 d m p lp D M H L) (hSp : StackRoom s1 8)
    (hI : MktGlobalInv M) (oiRed r' : UInt64)
    (h : (do let oi' ← checkedSub64 M.oiLong oiRed
             storeU64 m Market.oiLongOff oi'
             storeU64 m Market.rawBasisLongOff r'
             let a ← deriveAdlU64 oi' r'
             storeU64 m Market.adlLongOff a : SolanaM Unit) s1 = .ok () s') :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  obtain ⟨oi', _, hks, hh1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hle, hv, hn, rfl⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
  obtain ⟨_, _, hkst1, hh2⟩ := (bind_ok_iff _ _ _ _ _).mp hh1
  obtain ⟨rr, wr⟩ := Market.read_after_set_oiLong _ _ _ _ f.vm hkst1
  rw [c.rm] at rr
  have c := c.wM f (by decide) (by decide) rr wr
  obtain ⟨_, _, hkst2, hh3⟩ := (bind_ok_iff _ _ _ _ _).mp hh2
  obtain ⟨rr1, wr1⟩ := Market.read_after_set_rawBasisLong _ _ _ _ f.vm hkst2
  rw [c.rm] at rr1
  have c := c.wM f (by decide) (by decide) rr1 wr1
  obtain ⟨a, _, hkA, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
  obtain ⟨-, hA, hst⟩ := deriveAdlU64_spec (sr_of_sp (sr_of_sp hSp (storeU64_sp hkst1)) (storeU64_sp hkst2)) hkA
  have c := c.stackOnly f hst.2.1
  obtain ⟨rr2, wr2⟩ := Market.read_after_set_adlLong _ _ _ _ f.vm hh4
  rw [c.rm] at rr2
  have c := c.wM f (by decide) (by decide) rr2 wr2
  exact ⟨_, c, ⟨UInt64.le_iff_toNat_le.mpr (by rw [c_adl_one]; exact hA), h2, h3, h4, h5, h6⟩, rfl⟩

/-- `closeSingleLegSide` on the Long side: stores confined to `oiLong`/`rawBasisLong`/`adlLong`; `adlLong' ≤ ADL_ONE`
    comes from `deriveAdlU64_le_one`. -/
theorem closeSingleLegSide_long_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (rawB : UInt64) (w : Bool) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 16) (hI : MktGlobalInv M)
    (hC : DexBucketsConserved D)
    (h : closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w s = .ok () s') :
    ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have fin' : (∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M) →
      ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
        (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
    intro ⟨M', c2, hg, ha⟩
    refine ⟨M', c2, ⟨hg, ha, rfl, rfl, rfl, hC⟩, fun hT => ?_⟩
    have hs := legSum_upd Leg.lockedMm pf hi c2
    rw [hL, c2.rl] at hs
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  have hI : MktGlobalInv M := ⟨h1, h2, h3, h4, h5, h6⟩
  unfold closeSingleLegSide at h
  obtain ⟨oi, s1, hk1, hh1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hv1, hs1⟩ := (Market.get_oiLong_ok_iff _ _ _ _).mp hk1
  rw [hM] at hv1
  subst hs1 hv1
  obtain ⟨rw0, s2, hk2, hh2⟩ := (bind_ok_iff _ _ _ _ _).mp hh1
  obtain ⟨hv2, hs2⟩ := (Market.get_rawBasisLong_ok_iff _ _ _ _).mp hk2
  rw [hM] at hv2
  subst hs2 hv2
  cases w
  · simp only [Bool.not_false, ↓reduceIte] at hh2
    obtain ⟨_, _, hkq, hh3⟩ := (bind_ok_iff _ _ _ _ _).mp hh2
    obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hkq
    obtain ⟨r', _, hks, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
    obtain ⟨hle, hv, hn, rfl⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
    obtain ⟨_, _, hkst, hh5⟩ := (bind_ok_iff _ _ _ _ _).mp hh4
    obtain ⟨rr, wr⟩ := Market.read_after_set_rawBasisLong _ _ _ _ f.vm hkst
    rw [c.rm] at rr
    have c := c.wM f (by decide) (by decide) rr wr
    obtain ⟨a, _, hkA, hh6⟩ := (bind_ok_iff _ _ _ _ _).mp hh5
    obtain ⟨-, hA, hst⟩ := deriveAdlU64_spec (sr_of_sp (hSp.mono (by omega)) (storeU64_sp hkst)) hkA
    have c := c.stackOnly f hst.2.1
    obtain ⟨rr2, wr2⟩ := Market.read_after_set_adlLong _ _ _ _ f.vm hh6
    rw [c.rm] at rr2
    have c := c.wM f (by decide) (by decide) rr2 wr2
    exact fin' ⟨_, c, ⟨UInt64.le_iff_toNat_le.mpr (by rw [c_adl_one]; exact hA), h2, h3, h4, h5, h6⟩, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hh2
    obtain ⟨r', _, hks, hh3⟩ := (bind_ok_iff _ _ _ _ _).mp hh2
    obtain ⟨hle, hv, hn, rfl⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
    by_cases c1 : (M.oiLong == 0 || M.rawBasisLong == 0) = true
    · simp only [c1, ↓reduceIte] at hh3
      obtain ⟨_, _, hkp, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
      obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hkp
      exact fin' (close_tail_long f c (hSp.mono (by omega)) hI _ r' hh4)
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at hh3
      by_cases c2 : (rawB == M.rawBasisLong) = true
      · simp only [c2, ↓reduceIte] at hh3
        obtain ⟨_, _, hkp, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
        obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hkp
        exact fin' (close_tail_long f c (hSp.mono (by omega)) hI _ r' hh4)
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at hh3
        obtain ⟨oiRed, _, hkR, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
        obtain ⟨-, -, hst⟩ := mulDiv64_step (hSp.mono (by omega)) hkR
        have c := c.stackOnly f hst.2.1
        exact fin' (close_tail_long f c (StackStep.room_after (need := 8) (k := 8) (hSp.mono (by omega)) hst.1) hI _ r' hh4)

theorem close_tail_short {d m p lp : Ptr} (f : Frame d m p lp) {s0 s1 s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s1 d m p lp D M H L) (hSp : StackRoom s1 8)
    (hI : MktGlobalInv M) (oiRed r' : UInt64)
    (h : (do let oi' ← checkedSub64 M.oiShort oiRed
             storeU64 m Market.oiShortOff oi'
             storeU64 m Market.rawBasisShortOff r'
             let a ← deriveAdlU64 oi' r'
             storeU64 m Market.adlShortOff a : SolanaM Unit) s1 = .ok () s') :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  obtain ⟨oi', _, hks, hh1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hle, hv, hn, rfl⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
  obtain ⟨_, _, hkst1, hh2⟩ := (bind_ok_iff _ _ _ _ _).mp hh1
  obtain ⟨rr, wr⟩ := Market.read_after_set_oiShort _ _ _ _ f.vm hkst1
  rw [c.rm] at rr
  have c := c.wM f (by decide) (by decide) rr wr
  obtain ⟨_, _, hkst2, hh3⟩ := (bind_ok_iff _ _ _ _ _).mp hh2
  obtain ⟨rr1, wr1⟩ := Market.read_after_set_rawBasisShort _ _ _ _ f.vm hkst2
  rw [c.rm] at rr1
  have c := c.wM f (by decide) (by decide) rr1 wr1
  obtain ⟨a, _, hkA, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
  obtain ⟨-, hA, hst⟩ := deriveAdlU64_spec (sr_of_sp (sr_of_sp hSp (storeU64_sp hkst1)) (storeU64_sp hkst2)) hkA
  have c := c.stackOnly f hst.2.1
  obtain ⟨rr2, wr2⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm hh4
  rw [c.rm] at rr2
  have c := c.wM f (by decide) (by decide) rr2 wr2
  exact ⟨_, c, ⟨h1, UInt64.le_iff_toNat_le.mpr (by rw [c_adl_one]; exact hA), h3, h4, h5, h6⟩, rfl⟩

/-- `closeSingleLegSide` on the Short side: stores confined to `oiShort`/`rawBasisShort`/`adlShort`; `adlShort' ≤ ADL_ONE`
    comes from `deriveAdlU64_le_one`. -/
theorem closeSingleLegSide_short_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (rawB : UInt64) (w : Bool) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 16) (hI : MktGlobalInv M)
    (hC : DexBucketsConserved D)
    (h : closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w s = .ok () s') :
    ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have fin' : (∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M) →
      ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
        (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
    intro ⟨M', c2, hg, ha⟩
    refine ⟨M', c2, ⟨hg, ha, rfl, rfl, rfl, hC⟩, fun hT => ?_⟩
    have hs := legSum_upd Leg.lockedMm pf hi c2
    rw [hL, c2.rl] at hs
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  have hI : MktGlobalInv M := ⟨h1, h2, h3, h4, h5, h6⟩
  unfold closeSingleLegSide at h
  obtain ⟨oi, s1, hk1, hh1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hv1, hs1⟩ := (Market.get_oiShort_ok_iff _ _ _ _).mp hk1
  rw [hM] at hv1
  subst hs1 hv1
  obtain ⟨rw0, s2, hk2, hh2⟩ := (bind_ok_iff _ _ _ _ _).mp hh1
  obtain ⟨hv2, hs2⟩ := (Market.get_rawBasisShort_ok_iff _ _ _ _).mp hk2
  rw [hM] at hv2
  subst hs2 hv2
  cases w
  · simp only [Bool.not_false, ↓reduceIte] at hh2
    obtain ⟨_, _, hkq, hh3⟩ := (bind_ok_iff _ _ _ _ _).mp hh2
    obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hkq
    obtain ⟨r', _, hks, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
    obtain ⟨hle, hv, hn, rfl⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
    obtain ⟨_, _, hkst, hh5⟩ := (bind_ok_iff _ _ _ _ _).mp hh4
    obtain ⟨rr, wr⟩ := Market.read_after_set_rawBasisShort _ _ _ _ f.vm hkst
    rw [c.rm] at rr
    have c := c.wM f (by decide) (by decide) rr wr
    obtain ⟨a, _, hkA, hh6⟩ := (bind_ok_iff _ _ _ _ _).mp hh5
    obtain ⟨-, hA, hst⟩ := deriveAdlU64_spec (sr_of_sp (hSp.mono (by omega)) (storeU64_sp hkst)) hkA
    have c := c.stackOnly f hst.2.1
    obtain ⟨rr2, wr2⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm hh6
    rw [c.rm] at rr2
    have c := c.wM f (by decide) (by decide) rr2 wr2
    exact fin' ⟨_, c, ⟨h1, UInt64.le_iff_toNat_le.mpr (by rw [c_adl_one]; exact hA), h3, h4, h5, h6⟩, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hh2
    obtain ⟨r', _, hks, hh3⟩ := (bind_ok_iff _ _ _ _ _).mp hh2
    obtain ⟨hle, hv, hn, rfl⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
    by_cases c1 : (M.oiShort == 0 || M.rawBasisShort == 0) = true
    · simp only [c1, ↓reduceIte] at hh3
      obtain ⟨_, _, hkp, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
      obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hkp
      exact fin' (close_tail_short f c (hSp.mono (by omega)) hI _ r' hh4)
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at hh3
      by_cases c2 : (rawB == M.rawBasisShort) = true
      · simp only [c2, ↓reduceIte] at hh3
        obtain ⟨_, _, hkp, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
        obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hkp
        exact fin' (close_tail_short f c (hSp.mono (by omega)) hI _ r' hh4)
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at hh3
        obtain ⟨oiRed, _, hkR, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
        obtain ⟨-, -, hst⟩ := mulDiv64_step (hSp.mono (by omega)) hkR
        have c := c.stackOnly f hst.2.1
        exact fin' (close_tail_short f c (StackStep.room_after (need := 8) (k := 8) (hSp.mono (by omega)) hst.1) hI _ r' hh4)


/-! ### 5. `sweepResolvedDust` -/

theorem sw_pubkeyIsZero_state {p : Ptr} {r : Bool} {s s' : SvmState} (h : pubkeyIsZero p s = .ok r s') : s' = s := by
  unfold pubkeyIsZero at h
  simp only [bind_ok_iff, loadU64_ok_iff, pure_ok_iff] at h
  obtain ⟨_, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, -, rfl⟩ := h
  rfl

theorem sw_KeepsInv_trans {D D1 D2 : Dex} {M M1 M2 : Market} (h1 : KeepsInv D M D1 M1)
    (h2 : KeepsInv D1 M1 D2 M2) : KeepsInv D M D2 M2 :=
  ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2⟩

def sw_buf (d m : Ptr) (hasInsAuth hasRewRec : Bool) : SolanaM Unit := do
  let hasBufAuth := !(← pubkeyIsZero (Market.ptr_bufferAuth m))
  if !hasBufAuth then
    let orphanBuf ← Market.get_buffer m
    if orphanBuf > 0 then
      if hasRewRec then
        Market.set_buffer m 0
        let _ ← Dex.sub_totalBuffer d orphanBuf
        let _ ← Market.add_rewardAccrued m orphanBuf
        let _ ← Dex.add_totalRewards d orphanBuf
      else if hasInsAuth then
        Market.set_buffer m 0
        let _ ← Dex.sub_totalBuffer d orphanBuf
        let _ ← Market.add_insurance m orphanBuf
        let _ ← Dex.add_totalInsurance d orphanBuf

theorem sw_buf_inv {d m p lp : Ptr} (f : Frame d m p lp) (hi hr : Bool) {s s1 : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D) {s' : SvmState}
    (h : sw_buf d m hi hr s1 = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D M D' M' := by
  unfold sw_buf at h
  bd
  have := sw_pubkeyIsZero_state hk
  subst this
  cases v
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    fin
    exact ⟨D, M, c, KeepsInv.refl hI hC⟩
  · simp only [Bool.not_false, Bool.not_true, ↓reduceIte] at h
    getM Market.get_buffer_ok_iff
    by_cases hp : M.buffer > 0
    · simp only [hp, ↓reduceIte] at h
      by_cases hrr : hr = true
      · simp only [hrr, ↓reduceIte] at h
        setM Market.read_after_set_buffer
        sbD Dex.read_after_sub_totalBuffer
        adM Market.read_after_add_rewardAccrued
        adD Dex.read_after_add_totalRewards
        fin
        refine ⟨_, _, c, hI, rfl, rfl, rfl, rfl, ?_⟩
        unfold DexBucketsConserved at hC ⊢
        dsimp only at *
        subst_vars
        omega
      · simp only [hrr, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hii : hi = true
        · simp only [hii, ↓reduceIte] at h
          setM Market.read_after_set_buffer
          sbD Dex.read_after_sub_totalBuffer
          adM Market.read_after_add_insurance
          adD Dex.read_after_add_totalInsurance
          fin
          refine ⟨_, _, c, hI, rfl, rfl, rfl, rfl, ?_⟩
          unfold DexBucketsConserved at hC ⊢
          dsimp only at *
          subst_vars
          omega
        · simp only [hii, Bool.false_eq_true, ↓reduceIte] at h
          fin
          exact ⟨D, M, c, KeepsInv.refl hI hC⟩
    · simp only [hp, ↓reduceIte] at h
      fin
      exact ⟨D, M, c, KeepsInv.refl hI hC⟩

theorem sw_then {d m p lp : Ptr} (f : Frame d m p lp) (hi hr : Bool) {s s1 s' : SvmState}
    {D0 D1 : Dex} {M0 M1 : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D1 M1 H L)
    (k : KeepsInv D0 M0 D1 M1) (h : sw_buf d m hi hr s1 = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D0 M0 D' M' := by
  obtain ⟨D2, M2, c2, k2⟩ := sw_buf_inv f hi hr c k.1 k.2.2.2.2.2 h
  exact ⟨D2, M2, c2, sw_KeepsInv_trans k k2⟩

def sw_tail2 (d m : Ptr) (hi hr : Bool) : SolanaM Unit :=
  if (!hi && hr) = true then do
    let orphanIns ← Market.get_insurance m
    if orphanIns > 0 then do
      Market.set_insurance m 0
      let _ ← Dex.sub_totalInsurance d orphanIns
      let _ ← Market.add_rewardAccrued m orphanIns
      let _ ← Dex.add_totalRewards d orphanIns
      sw_buf d m hi hr
    else sw_buf d m hi hr
  else sw_buf d m hi hr

theorem sw_tail2_inv {d m p lp : Ptr} (f : Frame d m p lp) (hi hr : Bool) {s s1 : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D) {s' : SvmState}
    (h : sw_tail2 d m hi hr s1 = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D M D' M' := by
  unfold sw_tail2 at h
  by_cases hc : (!hi && hr) = true
  · simp only [hc, ↓reduceIte] at h
    getM Market.get_insurance_ok_iff
    by_cases hp : M.insurance > 0
    · simp only [hp, ↓reduceIte] at h
      setM Market.read_after_set_insurance
      sbD Dex.read_after_sub_totalInsurance
      adM Market.read_after_add_rewardAccrued
      adD Dex.read_after_add_totalRewards
      refine sw_then f hi hr c ⟨hI, rfl, rfl, rfl, rfl, ?_⟩ h
      unfold DexBucketsConserved at hC ⊢
      dsimp only at *
      subst_vars
      omega
    · simp only [hp, ↓reduceIte] at h
      exact sw_then f hi hr c (KeepsInv.refl hI hC) h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact sw_then f hi hr c (KeepsInv.refl hI hC) h

theorem sw_front0_inv {M : Market} (hI : MktGlobalInv M) : MktGlobalInv { M with insFronted := 0 } := by
  obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
  exact ⟨h1, h2, h3, Or.inr rfl, fun _ => rfl, h6⟩

def sw_tail (d m : Ptr) (hi hr : Bool) : SolanaM Unit := do
  if (← Market.get_status m) == STATUS_RESOLVED then
    Market.set_insFronted m 0
    sw_tail2 d m hi hr

theorem sw_tail_inv {d m p lp : Ptr} (f : Frame d m p lp) (hi hr : Bool) {s s1 : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D) {s' : SvmState}
    (h : sw_tail d m hi hr s1 = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D M D' M' := by
  unfold sw_tail at h
  getM Market.get_status_ok_iff
  by_cases hs : (M.status == STATUS_RESOLVED) = true
  · simp only [hs, ↓reduceIte] at h
    setM Market.read_after_set_insFronted
    obtain ⟨D2, M2, c2, k2⟩ := sw_tail2_inv f hi hr c (sw_front0_inv hI) hC h
    exact ⟨D2, M2, c2, sw_KeepsInv_trans ⟨sw_front0_inv hI, rfl, rfl, rfl, rfl, hC⟩ k2⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    fin
    exact ⟨D, M, c, KeepsInv.refl hI hC⟩

theorem sw_then_tail {d m p lp : Ptr} (f : Frame d m p lp) (hi hr : Bool) {s s1 s' : SvmState}
    {D0 D1 : Dex} {M0 M1 : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D1 M1 H L)
    (k : KeepsInv D0 M0 D1 M1) (h : sw_tail d m hi hr s1 = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D0 M0 D' M' := by
  obtain ⟨D2, M2, c2, k2⟩ := sw_tail_inv f hi hr c k.1 k.2.2.2.2.2 h
  exact ⟨D2, M2, c2, sw_KeepsInv_trans k k2⟩

theorem sw_R0_inv {M : Market} (hI : MktGlobalInv M) : MktGlobalInv { M with realizedPool := 0 } := by
  obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
  exact ⟨h1, h2, h3, Or.inl rfl, hz, h6⟩

/-- **`sweepResolvedDust` preserves the market invariant**: `MktGlobalInv`, `DexBucketsConserved`,
    `mktFrozenFields`, `quoteMint` / `vaultPda` / `vaultBalance`, with exact `Ctx` framing. -/
theorem sweepResolvedDust_preserves_inv {d m p lp : Ptr} (f : Frame d m p lp) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : sweepResolvedDust d m s = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D M D' M' := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold sweepResolvedDust at h
  getM Market.get_totalPosPnl_ok_iff
  by_cases h0 : (M.totalPosPnl == 0) = true
  · simp only [h0, ↓reduceIte] at h
    obtain ⟨b1, _, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have e1 := sw_pubkeyIsZero_state hk1
    rw [e1] at h
    obtain ⟨b2, _, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have e2 := sw_pubkeyIsZero_state hk2
    rw [e2] at h
    getM Market.get_realizedPool_ok_iff
    by_cases hd : M.realizedPool > 0
    · simp only [hd, ↓reduceIte] at h
      setM Market.read_after_set_realizedPool
      sbD Dex.read_after_sub_totalResidual
      have hI1 := sw_R0_inv hI
      cases b1 <;> cases b2
      · simp only [Bool.not_false, ↓reduceIte] at h
        adM Market.read_after_add_insurance
        adD Dex.read_after_add_totalInsurance
        refine sw_then_tail f true true c ⟨hI1, rfl, rfl, rfl, rfl, ?_⟩ h
        unfold DexBucketsConserved at hC ⊢
        dsimp only at *
        subst_vars
        omega
      · simp only [Bool.not_false, ↓reduceIte] at h
        adM Market.read_after_add_insurance
        adD Dex.read_after_add_totalInsurance
        refine sw_then_tail f true false c ⟨hI1, rfl, rfl, rfl, rfl, ?_⟩ h
        unfold DexBucketsConserved at hC ⊢
        dsimp only at *
        subst_vars
        omega
      · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        adM Market.read_after_add_rewardAccrued
        adD Dex.read_after_add_totalRewards
        refine sw_then_tail f false true c ⟨hI1, rfl, rfl, rfl, rfl, ?_⟩ h
        unfold DexBucketsConserved at hC ⊢
        dsimp only at *
        subst_vars
        omega
      · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        adM Market.read_after_add_insurance
        adD Dex.read_after_add_totalInsurance
        refine sw_then_tail f false false c ⟨hI1, rfl, rfl, rfl, rfl, ?_⟩ h
        unfold DexBucketsConserved at hC ⊢
        dsimp only at *
        subst_vars
        omega
    · simp only [hd, ↓reduceIte] at h
      cases b1 <;> cases b2
      · exact sw_tail_inv f true true c hI hC h
      · exact sw_tail_inv f true false c hI hC h
      · exact sw_tail_inv f false true c hI hC h
      · exact sw_tail_inv f false false c hI hC h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    fin
    exact ⟨D, M, c, KeepsInv.refl hI hC⟩

/-! ### 6. `settleAndRefreshLeg` -/

theorem st_keeps_trans {D D1 D2 : Dex} {M M1 M2 : Market} (h1 : KeepsInv D M D1 M1)
    (h2 : KeepsInv D1 M1 D2 M2) : KeepsInv D M D2 M2 := by
  obtain ⟨a1, b1, c1, d1, e1, -⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2, f2⟩ := h2
  exact ⟨a2, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1, f2⟩

theorem st_inv_totPnl {M : Market} {x : UInt64} (hI : MktGlobalInv M) :
    MktGlobalInv { M with totalPosPnl := x } := by
  obtain ⟨a, b, c, d, e, f⟩ := hI
  exact ⟨a, b, c, d, e, f⟩

theorem st_inv_wind {M : Market} (hI : MktGlobalInv M) :
    MktGlobalInv { M with status := STATUS_WINDDOWN } := by
  obtain ⟨a, b, c, d, e, -⟩ := hI
  exact ⟨a, b, c, d, e, fun h => absurd (show STATUS_WINDDOWN = STATUS_RESOLVED from h) (by decide)⟩

theorem st_keeps_totPnl {D : Dex} {M : Market} (x : UInt64) (hI : MktGlobalInv M)
    (hC : DexBucketsConserved D) : KeepsInv D M D { M with totalPosPnl := x } :=
  ⟨st_inv_totPnl hI, rfl, rfl, rfl, rfl, hC⟩

theorem st_keeps_wind {D : Dex} {M : Market} (hI : MktGlobalInv M)
    (hC : DexBucketsConserved D) : KeepsInv D M D { M with status := STATUS_WINDDOWN } :=
  ⟨st_inv_wind hI, rfl, rfl, rfl, rfl, hC⟩

theorem st_inv_bc {M : Market} {x y : UInt64} (hI : MktGlobalInv M) :
    MktGlobalInv { M with buffer := x, cumBadDebtPaid := y } := by
  obtain ⟨a, b, c, d, e, f⟩ := hI
  exact ⟨a, b, c, d, e, f⟩

theorem st_wo_inv {M : Market} {sf : UInt64} (hI : MktGlobalInv M) :
    MktGlobalInv { M with buffer := M.buffer - minU sf M.buffer,
                          cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer,
                          insFronted := M.insFronted - minU (minU sf M.buffer) M.insFronted,
                          insurance := M.insurance + minU (minU sf M.buffer) M.insFronted,
                          cumRepaid := M.cumRepaid + minU (minU sf M.buffer) M.insFronted,
                          realizedPool := M.realizedPool +
                            (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } :=
  credit_mkt_inv (M := { M with buffer := M.buffer - minU sf M.buffer,
                                cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer })
    (capDeb := minU sf M.buffer) (st_inv_bc hI)

/-- Market-side invariants through `settleFirewallLoss`. -/
theorem st_sfl_inv {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : settleFirewallLoss d m p lp posPnl loss allowBankrupt s = .ok ret s') :
    ∃ D' M' H' L', Ctx s s' d m p lp D' M' H' L' ∧ KeepsInv D M D' M' := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model] at h
  unfold sflModel at h
  dsimp only at h
  generalize hpb : (if loss < posPnl then loss else posPnl) = pb at h
  bd
  obtain ⟨M1, c, hM1, -⟩ := burnStep_spec f pb c hk
  getH PortfolioHeader.get_capital_ok_iff
  generalize hfd : (if loss - pb < H.capital then loss - pb else H.capital) = fd at h
  bd
  obtain ⟨H2, c, -⟩ := freeStep_spec f _ fd c rfl hk
  getL Leg.get_lockedMm_ok_iff
  generalize hld : (if (loss - pb) - fd < L.lockedMm then (loss - pb) - fd else L.lockedMm) = ld at h
  bd
  obtain ⟨H3, L3, c, -, -, -⟩ := lockStep_spec f _ ld c rfl hk
  bd
  obtain ⟨-, -, D2, M2, c, hD2, hM2, hb2, hv2, -⟩ := writeOff_unified f _ _ allowBankrupt c hk
  bd
  obtain ⟨D3, M3, c, -, hD3, hM3, hb3, hv3, -⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  have hI1 : MktGlobalInv M1 := by rw [hM1]; exact st_inv_totPnl hI
  have hI2 : MktGlobalInv M2 := by rw [hM2]; exact st_wo_inv hI1
  have hI3 : MktGlobalInv M3 := by rw [hM3]; exact credit_mkt_inv hI2
  refine ⟨_, _, _, _, c, hI3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM3, hM2, hM1]; rfl
  · rw [hD3, hD2]
  · rw [hD3, hD2]
  · rw [hv3, hv2]
  · unfold DexBucketsConserved at hC ⊢
    unfold bucketSum at hb2 hb3
    rw [hv3, hv2]; omega

/-! ### Tail / finish -/

theorem st_tailK_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p slotIdx curSlot pp r0 s1 = .ok r s') :
    ∃ D' M' H' L', Ctx s1 s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ KeepsInv D M D' M' := by
  have f := pf.leg hi
  unfold tailK at h
  obtain ⟨v, s2, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨D2, M2, H2, c, hk2, -⟩ :=
    realizeWinnerPnl_preserves_mktInv f pp v s1 s2 hD hM hH hL (hSp.mono (by omega)) hI hC hk
  have hst := hRW _ _ _ _ (hSp.mono (by omega)) hk
  obtain ⟨v3, s3, hk3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨r1, w1⟩ := Leg.read_after_set_posPnl _ _ _ _ f.vl hk3
  rw [c.rl] at r1
  have c := c.wL f (by decide) (by decide) r1 w1
  have hst3 : StackStep s1 s3 8 := StackStep.of_sp hst (storeU64_sp hk3)
  have hroom := StackStep.room_after hSp hst3
  obtain ⟨v4, s4, hk4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, _, _, _, c', _, _, _, _⟩ :=
    syncLegMargins_spec pf hi curSlot s3 s4 c.rd c.rm c.rh c.rl hroom hk4
  obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨_, _, _, _, c.trans c', hk2⟩

theorem st_finK_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot kSide pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p slotIdx curSlot kSide pp r0 s1 = .ok r s') :
    ∃ D' M' H' L', Ctx s1 s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ KeepsInv D M D' M' := by
  have f := pf.leg hi
  have c : Ctx s1 s1 d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold finK at h
  obtain ⟨v, s2, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨r1, w1⟩ := Leg.read_after_set_entryK _ _ _ _ f.vl hk
  rw [c.rl] at r1
  have c := c.wL f (by decide) (by decide) r1 w1
  have hsp := storeU64_sp hk
  obtain ⟨D', M', H', L', c', hk'⟩ :=
    st_tailK_inv pf hi curSlot pp r0 r s2 s' c.rd c.rm c.rh c.rl
      (by unfold StackRoom at *; rw [hsp]; exact hSp) hI hC hRW h
  exact ⟨D', M', H', L', c.trans c', hk'⟩


theorem st_core_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (hSF : ∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb →
      sb.stackSp = sa.stackSp)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    ∃ D' M' H' L', Ctx s s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ KeepsInv D M D' M' := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have fin : ∀ {s1 : SvmState} {D1 : Dex} {M1 : Market} {H1 : PortfolioHeader} {L1 : Leg},
      Ctx s s1 d m p (legPtrAt p slotIdx) D1 M1 H1 L1 → KeepsInv D M D1 M1 →
      (∃ D' M' H' L', Ctx s1 s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ KeepsInv D1 M1 D' M') →
      ∃ D' M' H' L', Ctx s s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ KeepsInv D M D' M' := by
    intro s1 D1 M1 H1 L1 c1 k1 ⟨D', M', H', L', c2, k2⟩
    exact ⟨D', M', H', L', c1.trans c2, st_keeps_trans k1 k2⟩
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
      exact fin c k1 (st_finK_inv pf hi curSlot kS pn 0 rr _ s' c.rd c.rm c.rh c.rl
        (StackStep.room_after hSp hst) (st_inv_totPnl hI) hC hRW h')
    · simp only [hg, ↓reduceIte] at h
      by_cases hl : L.entryK > kS
      · simp only [hl, ↓reduceIte] at h
        obtain ⟨loss, sA, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec hdPos (hSp.mono (by omega)) hk1
        have c := c.stackOnly f hstep.2.1
        obtain ⟨x, sB, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        have hspB := hSF _ _ _ _ _ hk2
        obtain ⟨D1, M1, H1, L1, cB, k1⟩ := st_sfl_inv f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hI hC hk2
        have c := c.trans cB
        have hst : StackStep s sB 8 := StackStep.of_sp hstep.1 hspB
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
            exact fin c kk (st_finK_inv pf hi curSlot kS x.fst x.snd rr _ s' c.rd c.rm c.rh c.rl
              (StackStep.room_after hSp hst2) (st_inv_wind hI1) hC1 hRW h')
          · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
            have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
            exact fin c k1 (st_finK_inv pf hi curSlot kS x.fst x.snd rr _ s' c.rd c.rm c.rh c.rl
              (StackStep.room_after hSp hst) hI1 hC1 hRW h')
        · simp only [hs, ↓reduceIte] at h
          have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
          exact fin c k1 (st_finK_inv pf hi curSlot kS x.fst x.snd rr _ s' c.rd c.rm c.rh c.rl
            (StackStep.room_after hSp hst) hI1 hC1 hRW h')
      · simp only [hl, ↓reduceIte] at h
        have h' : finK d m p slotIdx curSlot kS L.posPnl 0 s = .ok rr s' := h
        exact st_finK_inv pf hi curSlot kS _ 0 rr s s' hD hM hH hL (hSp.mono (by omega)) hI hC hRW h'
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have h' : tailK d m p slotIdx curSlot L.posPnl 0 s = .ok rr s' := h
    exact st_tailK_inv pf hi curSlot _ _ _ s s' hD hM hH hL (hSp.mono (by omega)) hI hC hRW h'

/-- **`settleAndRefreshLeg` preserves the market invariant**: `MktGlobalInv`, `mktFrozenFields`,
    `quoteMint`/`vaultPda`/`vaultBalance`, `DexBucketsConserved`, together with the exact `Ctx` frame and
    `totalLockedMm = Σ lockedMm` transport of `settleAndRefreshLeg_spec`. -/
theorem settleAndRefreshLeg_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (hSF : ∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb →
      sb.stackSp = sa.stackSp)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg),
      Ctx s s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ KeepsInv D M D' M' ∧
      (H.totalLockedMm.toNat = sumLockedMm s p → H'.totalLockedMm.toNat = sumLockedMm s' p) := by
  obtain ⟨⟨D1, M1, H1, L1, _, _, _, _, _, c1, _, _, _, _, _, _, hlk⟩, -, -⟩ :=
    settleAndRefreshLeg_spec pf hi curSlot ab s s' rr hD hM hH hL hSp hSF hRW h
  obtain ⟨D2, M2, H2, L2, c2, hk⟩ := st_core_inv pf hi curSlot ab s s' rr hD hM hH hL hSp hI hC hSF hRW h
  have e1 : D2 = D1 := c2.rd.symm.trans c1.rd
  have e2 : M2 = M1 := c2.rm.symm.trans c1.rm
  have e3 : H2 = H1 := c2.rh.symm.trans c1.rh
  have e4 : L2 = L1 := c2.rl.symm.trans c1.rl
  subst e1 e2 e3 e4
  exact ⟨D2, M2, H2, L2, c2, hk, hlk⟩


/-! ### 7. Combined `closeSingleLegSide` / `sweepResolvedDust` with portfolio-lock exactness -/

/-- `closeSingleLegSide` on either side (`sideLong` selects the `oi/rawBasis/adl` Long or Short offsets). -/
theorem closeSingleLegSide_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (sideLong : Bool) (rawB : UInt64) (w : Bool) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 16) (hI : MktGlobalInv M)
    (hC : DexBucketsConserved D)
    (h : (if sideLong then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w
          else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) s = .ok () s') :
    ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
  cases sideLong
  · exact closeSingleLegSide_short_preserves_inv pf hi rawB w s s' hD hM hH hL hSp hI hC h
  · exact closeSingleLegSide_long_preserves_inv pf hi rawB w s s' hD hM hH hL hSp hI hC h

/-- `sweepResolvedDust` with the portfolio `totalLockedMm = Σ lockedMm` exactness carried through the frame
    (the sweep writes only `Dex`/`Market` fields, so every leg slot is untouched). -/
theorem sweepResolvedDust_preserves_inv_lock {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : sweepResolvedDust d m s = .ok () s') :
    ∃ D' M', Ctx s s' d m p (legPtrAt p slotIdx) D' M' H L ∧ KeepsInv D M D' M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
  obtain ⟨D', M', c2, hk⟩ := sweepResolvedDust_preserves_inv (pf.leg hi) s s' hD hM hH hL hI hC h
  refine ⟨D', M', c2, hk, fun hT => ?_⟩
  have hs := legSum_upd Leg.lockedMm pf hi c2
  rw [hL, c2.rl] at hs
  omega

end Percolator.Core.Kernels.Specs.InvMkt
