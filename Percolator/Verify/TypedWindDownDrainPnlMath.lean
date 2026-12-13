import Percolator.Verify.TypedWindDownBookEntry

/-! Pure PnL-conservation & pool-headroom lemmas and non-losing / dead-post-ADL claimant wiring (Issue #135). -/

namespace Percolator.Verify.TypedWindDownDrainPnlMath

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain TypedWindDownPlan
open TypedWindDownReachableAux TypedWindDownBookBase TypedWindDownBookStep TypedWindDownBookEntry

/-- Pre-drain resolution headroom sufficient for both `totalPosPnl = 0` dust sweep and
    `0 < totalPosPnl` `ClaimResolved` settlement after draining `es`. -/
structure ResolveHeadroom (D : Dex) (M : Market) (es : List OpenEntry) : Prop where
  poolLe : M.realizedPool.toNat ≤ D.totalResidual.toNat
  capPool : D.totalCapital.toNat + M.realizedPool.toNat + sumInflow M es < 2 ^ 64
  insPool : M.insurance.toNat + M.realizedPool.toNat + sumInflow M es < 2 ^ 64
  tinsPool : D.totalInsurance.toNat + M.realizedPool.toNat + sumInflow M es < 2 ^ 64
  insAuth : M.insuranceAuth ≠ Pubkey.zero
  bufAuth : M.bufferAuth ≠ Pubkey.zero

private theorem satAddGain_no_wrap (g p t : UInt64) :
    t.toNat + (Percolator.Core.Kernels.satAddGain g p t).toNat < 2 ^ 64 ∧
    p.toNat + (Percolator.Core.Kernels.satAddGain g p t).toNat < 2 ^ 64 := by
  unfold Percolator.Core.Kernels.satAddGain
  dsimp only
  have hlt := t.toNat_lt
  have hlp := p.toNat_lt
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
  have hrt : (0xFFFFFFFFFFFFFFFF - t).toNat = 2 ^ 64 - 1 - t.toNat := by
    rw [u64_sub_toNat (by omega), hmax]
  have hrp : (0xFFFFFFFFFFFFFFFF - p).toNat = 2 ^ 64 - 1 - p.toNat := by
    rw [u64_sub_toNat (by omega), hmax]
  let room := if 0xFFFFFFFFFFFFFFFF - p < 0xFFFFFFFFFFFFFFFF - t
    then 0xFFFFFFFFFFFFFFFF - p else 0xFFFFFFFFFFFFFFFF - t
  have hroom : room.toNat ≤ (0xFFFFFFFFFFFFFFFF - t).toNat ∧
      room.toNat ≤ (0xFFFFFFFFFFFFFFFF - p).toNat := by
    dsimp only [room]
    by_cases h : 0xFFFFFFFFFFFFFFFF - p < 0xFFFFFFFFFFFFFFFF - t
    · simp only [h, ↓reduceIte]
      exact ⟨Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h), Nat.le_refl _⟩
    · simp only [h, ↓reduceIte]
      have hge : (0xFFFFFFFFFFFFFFFF - t).toNat ≤ (0xFFFFFFFFFFFFFFFF - p).toNat :=
        Nat.le_of_not_lt fun hlt' => h (UInt64.lt_iff_toNat_lt.mpr hlt')
      exact ⟨Nat.le_refl _, hge⟩
  have hgain : (if g < room then g else room).toNat ≤ room.toNat := by
    by_cases h : g < room
    · simp only [h, ↓reduceIte]
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
    · simp only [h, ↓reduceIte]
      exact Nat.le_refl _
  change t.toNat + (if g < room then g else room).toNat < 2 ^ 64 ∧
    p.toNat + (if g < room then g else room).toNat < 2 ^ 64
  omega

theorem winGain_no_wrap (L : Leg) (M : Market) :
    M.totalPosPnl.toNat + (winGain L M).toNat < 2 ^ 64 ∧
    L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64 := by
  unfold winGain
  by_cases hc : TypedGeneralLiveness.kSideOf L M > L.entryK
  · simp only [hc, ↓reduceIte]
    exact satAddGain_no_wrap (winRawGain L M) L.posPnl M.totalPosPnl
  · simp only [hc, ↓reduceIte, UInt64.toNat_zero, Nat.add_zero]
    exact ⟨M.totalPosPnl.toNat_lt, L.posPnl.toNat_lt⟩

private theorem credited_pool_cons (D : Dex) (M : Market) (amt : UInt64)
    (hpl : M.realizedPool.toNat ≤ D.totalResidual.toNat)
    (hres : D.totalResidual.toNat + amt.toNat < 2 ^ 64)
    (hip : M.insurance.toNat + M.realizedPool.toNat + amt.toNat < 2 ^ 64)
    (htip : D.totalInsurance.toNat + M.realizedPool.toNat + amt.toNat < 2 ^ 64) :
    (creditedM M amt).realizedPool.toNat ≤ (creditedD D M amt).totalResidual.toNat ∧
    (creditedM M amt).realizedPool.toNat ≤ M.realizedPool.toNat + amt.toNat ∧
    (creditedM M amt).insurance.toNat + (creditedM M amt).realizedPool.toNat =
      M.insurance.toNat + M.realizedPool.toNat + amt.toNat ∧
    (creditedD D M amt).totalInsurance.toNat + (creditedM M amt).realizedPool.toNat =
      D.totalInsurance.toNat + M.realizedPool.toNat + amt.toNat ∧
    (creditedD D M amt).totalCapital = D.totalCapital := by
  unfold creditedM creditedD
  have hrep := minU_le_left_nat amt M.insFronted
  have htr := u64_sub_toNat hrep
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · rw [u64_add_toNat (by omega), u64_add_toNat (by omega), htr]
    omega
  · rw [u64_add_toNat (by omega), htr]
    omega
  · rw [u64_add_toNat (by omega), u64_add_toNat (by omega), htr]
    omega
  · rw [u64_add_toNat (by omega), u64_add_toNat (by omega), htr]
    omega

theorem waterfall_pool_cons (D : Dex) (M : Market) (pb buf deb : UInt64)
    (hdeb : deb.toNat ≤ D.totalCapital.toNat)
    (hpl : M.realizedPool.toNat ≤ D.totalResidual.toNat)
    (hres : D.totalResidual.toNat + buf.toNat + deb.toNat < 2 ^ 64)
    (hip : M.insurance.toNat + M.realizedPool.toNat + buf.toNat + deb.toNat < 2 ^ 64)
    (htip : D.totalInsurance.toNat + M.realizedPool.toNat + buf.toNat + deb.toNat < 2 ^ 64) :
    (waterfallM M pb buf deb).realizedPool.toNat ≤ (waterfallD D M pb buf deb).totalResidual.toNat ∧
    (waterfallD D M pb buf deb).totalCapital.toNat ≤ D.totalCapital.toNat ∧
    (waterfallM M pb buf deb).realizedPool.toNat ≤ M.realizedPool.toNat + buf.toNat + deb.toNat ∧
    (waterfallM M pb buf deb).insurance.toNat + (waterfallM M pb buf deb).realizedPool.toNat =
      M.insurance.toNat + M.realizedPool.toNat + buf.toNat + deb.toNat ∧
    (waterfallD D M pb buf deb).totalInsurance.toNat + (waterfallM M pb buf deb).realizedPool.toNat =
      D.totalInsurance.toNat + M.realizedPool.toNat + buf.toNat + deb.toNat := by
  let M1 : Market := { M with
    totalPosPnl := M.totalPosPnl - pb, buffer := M.buffer - buf, cumBadDebtPaid := M.cumBadDebtPaid + buf }
  let D1 : Dex := { D with totalBuffer := D.totalBuffer - buf, totalCapital := D.totalCapital - deb }
  have hM1 : M1.insurance = M.insurance ∧ M1.realizedPool = M.realizedPool := ⟨rfl, rfl⟩
  have hD1 : D1.totalInsurance = D.totalInsurance ∧ D1.totalResidual = D.totalResidual := ⟨rfl, rfl⟩
  have c1 := credited_pool_cons D1 M1 buf
    (by
      rw [hM1.2, hD1.2]
      exact hpl)
    (by
      rw [hD1.2]
      omega)
    (by
      rw [hM1.1, hM1.2]
      omega)
    (by
      rw [hD1.1, hM1.2]
      omega)
  rw [hM1.1, hM1.2, hD1.1] at c1
  have hr1 : (creditedD D1 M1 buf).totalResidual.toNat ≤ D.totalResidual.toNat + buf.toNat := by
    unfold creditedD
    have hrep := minU_le_left_nat buf M.insFronted
    have htr := u64_sub_toNat hrep
    change (D.totalResidual + (buf - minU buf M.insFronted)).toNat ≤ _
    rw [u64_add_toNat (by omega), htr]
    omega
  have c2 := credited_pool_cons (creditedD D1 M1 buf) (creditedM M1 buf) deb c1.1
    (by omega) (by omega) (by omega)
  change (creditedM (creditedM M1 buf) deb).realizedPool.toNat ≤ _ ∧
    (creditedD (creditedD D1 M1 buf) (creditedM M1 buf) deb).totalCapital.toNat ≤ _ ∧
    (creditedM (creditedM M1 buf) deb).realizedPool.toNat ≤ _ ∧
    (creditedM (creditedM M1 buf) deb).insurance.toNat +
      (creditedM (creditedM M1 buf) deb).realizedPool.toNat = _ ∧
    (creditedD (creditedD D1 M1 buf) (creditedM M1 buf) deb).totalInsurance.toNat +
      (creditedM (creditedM M1 buf) deb).realizedPool.toNat = _
  refine ⟨c2.1, ?_, by omega, by omega, by omega⟩
  rw [c2.2.2.2.2, c1.2.2.2.2]
  change (D.totalCapital - deb).toNat ≤ D.totalCapital.toNat
  rw [u64_sub_toNat hdeb]
  omega

/-- Per-step post-drain portfolio readback, exact `totalPosPnl` balance, and `COk` witness
    (wired directly through `deadPostAdl_claimant` / `nonLosing_anyOi_claimant`). -/
structure StepPnlClaim (w : TypedWorld) (mk : Pubkey) (c₂ : AccountDb)
    (m m₂ : ChainAcct) (e : OpenEntry) : Prop where
  acct : ∃ f, c₂.accts e.j.key = some f ∧
    PortfolioAt w.progId w.dexKey c₂ e.j.key f ∧
    (mktOf m₂).totalPosPnl.toNat + e.j.leg.posPnl.toNat =
      (mktOf m).totalPosPnl.toNat + (portfolioLayout.readSlotBytes f.data e.j.idx.toNat).posPnl.toNat ∧
    (0 < (portfolioLayout.readSlotBytes f.data e.j.idx.toNat).posPnl.toNat →
      COk w.progId w.dexKey mk (resolvedM (mktOf m₂)) { e.j with acct := f })

theorem solventM_pnl_eq (M : Market) (L : Leg) :
    (solventM M L).totalPosPnl = M.totalPosPnl + winGain L M :=
  (closeWdM_static_zero (solventPre M L) L.side L.rawBasis).2.2.2.2

theorem solventM_static_pool (M : Market) (L : Leg) :
    StepStatic M (solventM M L) ∧ (solventM M L).insurance = M.insurance ∧
    (solventM M L).realizedPool = M.realizedPool := by
  have cz := closeWdM_static_zero (solventPre M L) L.side L.rawBasis
  have wp : StepStatic M (solventPre M L) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have wa : StepStatic (closeWdM (solventPre M L) L.side L.rawBasis) (solventM M L) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨wp.trans (cz.1.trans wa), cz.2.2.1, cz.2.2.2.1⟩

private theorem flatLeg_posPnl (L : Leg) (ek pp sl : UInt64) (M : Market) (lm : UInt64) :
    (flatLeg { { L with entryK := ek } with posPnl := pp } sl M lm).posPnl = pp := rfl

theorem nonLosing_step_pnl {w : TypedWorld} {mk : Pubkey} {c c₂ : AccountDb} {d m d₂ m₂ : ChainAcct}
    {j : Jb} (e : OpenEntry) (hj : e.j = j)
    (pre : NPreAny (worldPr w) w.dexKey mk c d m j)
    (post : TypedWindDownClearClaim.NPost (worldPr w) w.dexKey mk c d m j c₂ d₂ m₂)
    (hClaim : 0 < (j.leg.posPnl + winGain j.leg (mktOf m)).toNat →
      ∃ f, c₂.accts j.key = some f ∧ COk w.progId w.dexKey mk (resolvedM (mktOf m₂)) { j with acct := f }) :
    StepPnlClaim w mk c₂ m m₂ e := by
  obtain ⟨f, hf, hown, hsz, hhdr, hzero, hflat, _⟩ := post.2.2.2.1
  have hnw := winGain_no_wrap j.leg (mktOf m)
  have htp : (mktOf m₂).totalPosPnl = (mktOf m).totalPosPnl + winGain j.leg (mktOf m) :=
    (congrArg Market.totalPosPnl post.2.2.1).trans (solventM_pnl_eq (mktOf m) j.leg)
  have hPat : PortfolioAt w.progId w.dexKey c₂ j.key f :=
    ⟨hf, ⟨hown, hsz.trans pre.size, (congrArg PortfolioHeader.magic hhdr).trans pre.magic⟩,
      (congrArg PortfolioHeader.dex hhdr).trans pre.linked⟩
  refine ⟨f, hj ▸ hf, hj ▸ hPat, ?_, ?_⟩
  · rw [hj]
    by_cases hz : j.leg.posPnl + winGain j.leg (mktOf m) = 0
    · rw [hzero hz, htp, u64_add_toNat hnw.1]
      have h0 : (j.leg.posPnl + winGain j.leg (mktOf m)).toNat = 0 := congrArg UInt64.toNat hz
      rw [u64_add_toNat hnw.2] at h0
      change _ = _ + (0 : UInt64).toNat
      rw [UInt64.toNat_zero]
      omega
    · rw [hflat hz, flatLeg_posPnl, htp, u64_add_toNat hnw.1]
      change _ = _ + (j.leg.posPnl + winGain j.leg (mktOf m)).toNat
      rw [u64_add_toNat hnw.2]
      omega
  · intro hpos
    rw [hj] at hpos ⊢
    have hnz : j.leg.posPnl + winGain j.leg (mktOf m) ≠ 0 := fun hz => by
      rw [hzero hz] at hpos
      exact Nat.not_lt_zero _ hpos
    have hpos' : 0 < (j.leg.posPnl + winGain j.leg (mktOf m)).toNat := by
      rw [hflat hnz, flatLeg_posPnl] at hpos
      exact hpos
    obtain ⟨f', hf', hcok⟩ := hClaim hpos'
    have heq : f' = f := Option.some.inj (hf'.symm.trans hf)
    subst heq
    exact hcok

theorem resolveHeadroom_tail {D D₂ : Dex} {M M₂ : Market} {e : OpenEntry} {es : List OpenEntry}
    (hSt : StepStatic M M₂) (hr : ResolveHeadroom D M (e :: es))
    (hpl : M₂.realizedPool.toNat ≤ D₂.totalResidual.toNat)
    (hcap : D₂.totalCapital.toNat ≤ D.totalCapital.toNat)
    (hpool : M₂.realizedPool.toNat ≤ M.realizedPool.toNat + e.inflowCap M)
    (hip : M₂.insurance.toNat + M₂.realizedPool.toNat ≤ M.insurance.toNat + M.realizedPool.toNat + e.inflowCap M)
    (htip : D₂.totalInsurance.toNat + M₂.realizedPool.toNat ≤
      D.totalInsurance.toNat + M.realizedPool.toNat + e.inflowCap M) :
    ResolveHeadroom D₂ M₂ es := by
  have hInEq := sumInflow_congr hSt es
  have hInCons : sumInflow M (e :: es) = e.inflowCap M + sumInflow M es := by
    simp only [sumInflow, List.map_cons, List.sum_cons]
  have h1 := hr.capPool
  have h2 := hr.insPool
  have h3 := hr.tinsPool
  exact ⟨hpl, by omega, by omega, by omega, hSt.2.2.2.2.2.2.2.2.2.1.symm ▸ hr.insAuth,
    hSt.2.2.2.2.2.2.2.2.2.2.symm ▸ hr.bufAuth⟩

#print axioms winGain_no_wrap
#print axioms waterfall_pool_cons
#print axioms nonLosing_step_pnl

end Percolator.Verify.TypedWindDownDrainPnlMath

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownDrainPnlMath."
