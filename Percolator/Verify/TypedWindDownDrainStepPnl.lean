import Percolator.Verify.TypedWindDownDrainPnlMath

/-! Per-step `StepPnlClaim` and `ResolveHeadroom` preservation across all 4 drain classes (Issue #135). -/

namespace Percolator.Verify.TypedWindDownDrainStepPnl

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain TypedWindDownPlan
open TypedWindDownReachableAux TypedWindDownBookBase TypedWindDownBookStep TypedWindDownBookEntry
open TypedWindDownDrainPnlMath

private theorem syncL_posPnl (L : Leg) (ek pb ld los : UInt64) (H : PortfolioHeader) (cur nM nI : UInt64) :
    (syncL { { { L with entryK := ek } with posPnl := L.posPnl - pb } with lockedMm := L.lockedMm - ld }
      los H cur nM nI).posPnl = L.posPnl - pb := rfl

private theorem foldSolH_magic_dex (f : ChainAcct) (sols : List RefreshSol) (H : PortfolioHeader) :
    (foldSolH f H sols).magic = H.magic ∧ (foldSolH f H sols).dex = H.dex := by
  induction sols generalizing H with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ss ih => exact ih _

private theorem nonLosing_headroom_step {w : TypedWorld} {mk : Pubkey} {c c₂ : AccountDb}
    {d m d₂ m₂ : ChainAcct} {j : Jb} (e : OpenEntry) (es : List OpenEntry) (hj : e.j = j)
    (pre : NPreAny (worldPr w) w.dexKey mk c d m j)
    (post : TypedWindDownClearClaim.NPost (worldPr w) w.dexKey mk c d m j c₂ d₂ m₂)
    (hr : ResolveHeadroom (dexOf d) (mktOf m) (e :: es))
    (hCred : j.hdr.capital.toNat + j.hdr.totalLockedMm.toNat ≤ (dexOf d).totalCapital.toNat)
    (hClaim : (solventH j.hdr j.leg).capital.toNat + (mktOf m₂).realizedPool.toNat < 2 ^ 64 →
      0 < (j.leg.posPnl + winGain j.leg (mktOf m)).toNat →
      ∃ f, c₂.accts j.key = some f ∧ COk w.progId w.dexKey mk (resolvedM (mktOf m₂)) { j with acct := f }) :
    StepPnlClaim w mk c₂ m m₂ e ∧ ResolveHeadroom (dexOf d₂) (mktOf m₂) es := by
  have hsp := solventM_static_pool (mktOf m) j.leg
  have hrm : mktOf m₂ = solventM (mktOf m) j.leg := post.2.2.1
  have hrd : dexOf d₂ = dexOf d := post.2.1
  have hst : StepStatic (mktOf m) (mktOf m₂) := by
    rw [hrm]
    exact hsp.1
  have hins : (mktOf m₂).insurance = (mktOf m).insurance := by
    rw [hrm]
    exact hsp.2.1
  have hpl : (mktOf m₂).realizedPool = (mktOf m).realizedPool := by
    rw [hrm]
    exact hsp.2.2
  have hCap : (solventH j.hdr j.leg).capital.toNat + (mktOf m₂).realizedPool.toNat < 2 ^ 64 := by
    have hlk := pre.lockFits
    have hcf := pre.capFits
    have h2 : (solventH j.hdr j.leg).capital.toNat = j.hdr.capital.toNat + j.leg.lockedMm.toNat :=
      u64_add_toNat (by omega)
    have h3 := hr.capPool
    rw [hpl, h2]
    omega
  refine ⟨nonLosing_step_pnl e hj pre post (hClaim hCap), resolveHeadroom_tail hst hr ?_ ?_ ?_ ?_ ?_⟩
  · rw [hpl, hrd]
    exact hr.poolLe
  · rw [hrd]
    exact Nat.le_refl _
  · rw [hpl]
    exact Nat.le_add_right ..
  · rw [hins, hpl]
    exact Nat.le_add_right ..
  · rw [hrd, hpl]
    exact Nat.le_add_right ..

private theorem withActive_pnl_props (M : Market) (al : UInt64) :
    let M' := { M with activeLegs := al }
    StepStatic M M' ∧ M'.insurance = M.insurance ∧ M'.realizedPool = M.realizedPool ∧
    M'.totalPosPnl = M.totalPosPnl :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem bankrupt_headroom_core {w : TypedWorld} {mk : Pubkey} {c₂ : AccountDb}
    {d m d₂ m₂ f₂ : ChainAcct} {j : Jb} {bs : List Pb} {sols : List RefreshSol} {tr : List Pubkey}
    {es : List OpenEntry} {pb buf deb : UInt64}
    (hPat₂ : PortfolioAt w.progId w.dexKey c₂ j.key f₂) (hf₂ : c₂.accts j.key = some f₂)
    (hzero₂ : portfolioLayout.readSlotBytes f₂.data j.idx.toNat = zeroLeg)
    (hpbEq : pb = j.leg.posPnl) (hpbM : pb.toNat ≤ (mktOf m).totalPosPnl.toNat)
    (hdebCap : deb.toNat ≤ (dexOf d).totalCapital.toNat)
    (hBd : buf.toNat + deb.toNat ≤ (OpenEntry.bankrupt j bs sols tr).inflowCap (mktOf m))
    (hHi1 : (mktOf m).insurance.toNat + buf.toNat + deb.toNat < 2 ^ 64)
    (hHi2 : (dexOf d).totalInsurance.toNat + buf.toNat + deb.toNat < 2 ^ 64)
    (hHi3 : (mktOf m).realizedPool.toNat + buf.toNat + deb.toNat < 2 ^ 64)
    (hHi4 : (dexOf d).totalResidual.toNat + buf.toNat + deb.toNat < 2 ^ 64)
    (hr : ResolveHeadroom (dexOf d) (mktOf m) (.bankrupt j bs sols tr :: es))
    (rd₂ : dexOf d₂ = waterfallD (dexOf d) (mktOf m) pb buf deb)
    (rm₂ : mktOf m₂ = { closeWdM (waterfallM (mktOf m) pb buf deb) j.leg.side j.leg.rawBasis
      with activeLegs := (mktOf m).activeLegs - 1 }) :
    StepPnlClaim w mk c₂ m m₂ (.bankrupt j bs sols tr) ∧ ResolveHeadroom (dexOf d₂) (mktOf m₂) es := by
  have hIn : (OpenEntry.bankrupt j bs sols tr).inflowCap (mktOf m) ≤
      sumInflow (mktOf m) (.bankrupt j bs sols tr :: es) := by
    simp only [sumInflow, List.map_cons, List.sum_cons]
    exact Nat.le_add_right ..
  have hwc := waterfall_pool_cons (dexOf d) (mktOf m) pb buf deb hdebCap hr.poolLe
    (by omega)
    (by
      have := hr.insPool
      omega)
    (by
      have := hr.tinsPool
      omega)
  have hwb := waterfall_bounds (dexOf d) (mktOf m) pb buf deb hpbM hHi1 hHi2 hHi3 hHi4
  have wz := waterfallM_static_zero (mktOf m) pb buf deb
  have cz := closeWdM_static_zero (waterfallM (mktOf m) pb buf deb) j.leg.side j.leg.rawBasis
  have wa := withActive_pnl_props (closeWdM (waterfallM (mktOf m) pb buf deb) j.leg.side j.leg.rawBasis)
    ((mktOf m).activeLegs - 1)
  have hst : StepStatic (mktOf m) (mktOf m₂) := by
    rw [rm₂]
    exact wz.1.trans (cz.1.trans wa.1)
  have hpl2 : (mktOf m₂).realizedPool = (waterfallM (mktOf m) pb buf deb).realizedPool := by
    rw [rm₂, wa.2.2.1, cz.2.2.2.1]
  have hins2 : (mktOf m₂).insurance = (waterfallM (mktOf m) pb buf deb).insurance := by
    rw [rm₂, wa.2.1, cz.2.2.1]
  have htp2 : (mktOf m₂).totalPosPnl.toNat = (mktOf m).totalPosPnl.toNat - j.leg.posPnl.toNat := by
    rw [rm₂, wa.2.2.2, cz.2.2.2.2, hwb.2.2.2.2, hpbEq]
  refine ⟨⟨f₂, hf₂, hPat₂, ?_, fun hpos => by
      dsimp only [OpenEntry.j] at hpos
      rw [hzero₂] at hpos
      exact absurd hpos (Nat.not_lt_zero _)⟩,
    resolveHeadroom_tail hst hr ?_ ?_ ?_ ?_ ?_⟩
  · dsimp only [OpenEntry.j]
    rw [htp2, hzero₂]
    rw [hpbEq] at hpbM
    change _ = _ + (0 : UInt64).toNat
    rw [UInt64.toNat_zero]
    omega
  · rw [hpl2, rd₂]
    exact hwc.1
  · rw [rd₂]
    exact hwc.2.1
  · rw [hpl2]
    omega
  · rw [hins2, hpl2]
    omega
  · rw [rd₂, hpl2]
    omega

theorem fullStep_pnl_and_headroom {w : TypedWorld} {mk : Pubkey} {c c₂ : AccountDb} {d m d₂ m₂ : ChainAcct}
    {e : OpenEntry} {es : List OpenEntry}
    (gi : GenesisInv w c) (en : WdEnv w.progId w.dexKey mk c d m)
    (book : ReachableWindDownBook w mk c d m (e :: es))
    (pre : FullPre (worldPr w) w.dexKey mk c d m e.toStep)
    (step : FullStep (worldPr w) w.dexKey mk c d m e.toStep c₂ d₂ m₂)
    (hr : ResolveHeadroom (dexOf d) (mktOf m) (e :: es)) :
    StepPnlClaim w mk c₂ m m₂ e ∧ ResolveHeadroom (dexOf d₂) (mktOf m₂) es := by
  have hIn : e.inflowCap (mktOf m) ≤ sumInflow (mktOf m) (e :: es) := by
    simp only [sumInflow, List.map_cons, List.sum_cons]
    exact Nat.le_add_right ..
  have hok := book.entries e (List.mem_cons_self ..)
  have hCred := credit_le_totalCapital_of_genesisInv gi en.hd hok.1
  cases e with
  | deadPostAdl j =>
    cases step with
    | deadPostAdl _ _ _ _ _ post _ _ =>
      exact nonLosing_headroom_step (.deadPostAdl j) es rfl pre.toNPreAny post hr hCred
        fun hCap hpos => deadPostAdl_claimant pre post hpos hCap
  | notLosing j =>
    cases step with
    | notLosing _ _ _ _ _ post _ =>
      exact nonLosing_headroom_step (.notLosing j) es rfl pre post hr hCred
        fun hCap hpos => nonLosing_anyOi_claimant pre post hpos hCap
  | solventLoss j =>
    cases step with
    | solventLoss _ c₁ _ d₁ m₁ f₁ _ _ nM nI htx₁ hf₁ read np _ post _ =>
      obtain ⟨tr₁, sc₁⟩ := stpOp_extend_vaultScopedTrace w (by decide) (VaultScopedTrace.refl c) htx₁.1
      have giMid : GenesisInv w c₁ :=
        ⟨(TypedComposition.programAgaveTrace_preserves_globalInv w sc₁ gi.inv).1,
          TypedPortfolioSumsTrace.programAgaveTrace_preserves_portfolioSums sc₁ gi.inv gi.psums,
          TypedPoolBucketTrace.programAgaveTrace_preserves_poolBucketSum sc₁ gi.inv gi.bufSum,
          TypedOiLeRawTrace.programAgaveTrace_preserves_oiLeRaw sc₁ gi.inv gi.oiAll⟩
      have hPat1 : PortfolioAt w.progId w.dexKey c₁ j.key f₁ :=
        ⟨np.hj, ⟨np.own, np.size, np.magic⟩, np.linked⟩
      have hCred1 : ({ j with acct := f₁ } : Jb).hdr.capital.toNat +
          ({ j with acct := f₁ } : Jb).hdr.totalLockedMm.toNat ≤ (dexOf d₁).totalCapital.toNat :=
        credit_le_totalCapital_of_genesisInv giMid np.en.hd hPat1
      have hwc := waterfall_pool_cons (dexOf d) (mktOf m) (minU (lossOf j.leg (mktOf m)) j.leg.posPnl) 0
        (capDebOf j.leg (mktOf m) j.hdr) pre.1.debit hr.poolLe
        (by simpa [OpenEntry.inflowCap] using Nat.lt_of_le_of_lt (Nat.add_le_add_left hIn _) book.headroom.res)
        (by simpa [OpenEntry.inflowCap] using Nat.lt_of_le_of_lt (Nat.add_le_add_left hIn _) hr.insPool)
        (by simpa [OpenEntry.inflowCap] using Nat.lt_of_le_of_lt (Nat.add_le_add_left hIn _) hr.tinsPool)
      simp only [UInt64.toNat_zero, Nat.add_zero] at hwc
      have hrm1 : mktOf m₁ = waterfallM (mktOf m) (minU (lossOf j.leg (mktOf m)) j.leg.posPnl) 0
          (capDebOf j.leg (mktOf m) j.hdr) := read.2.1
      have hrd1 : dexOf d₁ = waterfallD (dexOf d) (mktOf m) (minU (lossOf j.leg (mktOf m)) j.leg.posPnl) 0
          (capDebOf j.leg (mktOf m) j.hdr) := read.1
      have hsp := solventM_static_pool (mktOf m₁) ({ j with acct := f₁ } : Jb).leg
      have hrm2 : mktOf m₂ = solventM (mktOf m₁) ({ j with acct := f₁ } : Jb).leg := post.2.2.1
      have hrd2 : dexOf d₂ = dexOf d₁ := post.2.1
      have hpl2 : (mktOf m₂).realizedPool = (mktOf m₁).realizedPool := by
        rw [hrm2]
        exact hsp.2.2
      have hins2 : (mktOf m₂).insurance = (mktOf m₁).insurance := by
        rw [hrm2]
        exact hsp.2.1
      have hCap : (solventH ({ j with acct := f₁ } : Jb).hdr ({ j with acct := f₁ } : Jb).leg).capital.toNat +
          (mktOf m₂).realizedPool.toNat < 2 ^ 64 := by
        have hlk := np.lockFits
        have hcf := np.capFits
        have h2 : (solventH ({ j with acct := f₁ } : Jb).hdr ({ j with acct := f₁ } : Jb).leg).capital.toNat =
            ({ j with acct := f₁ } : Jb).hdr.capital.toNat + ({ j with acct := f₁ } : Jb).leg.lockedMm.toNat :=
          u64_add_toNat (by omega)
        have h3 := hr.capPool
        rw [hpl2, hrm1, h2]
        rw [hrd1] at hCred1
        dsimp only [OpenEntry.inflowCap] at hIn
        omega
      have hnl := nonLosing_step_pnl (.solventLoss { j with acct := f₁ }) rfl np post
        fun hpos => nonLosing_anyOi_claimant np post hpos hCap
      obtain ⟨f₂, hf₂, hPat₂, hPnlEq, hCok₂⟩ := hnl.acct
      have hPnl1 : ({ j with acct := f₁ } : Jb).leg.posPnl =
          j.leg.posPnl - minU (lossOf j.leg (mktOf m)) j.leg.posPnl := by
        change (portfolioLayout.readSlotBytes f₁.data j.idx.toNat).posPnl = _
        rw [read.2.2.2.1]
        exact syncL_posPnl ..
      have hpbM : (minU (lossOf j.leg (mktOf m)) j.leg.posPnl).toNat ≤ (mktOf m).totalPosPnl.toNat := pre.1.pnl
      have hi1 : (mktOf m).insurance.toNat + (capDebOf j.leg (mktOf m) j.hdr).toNat < 2 ^ 64 := pre.1.insurance
      have hi2 : (dexOf d).totalInsurance.toNat + (capDebOf j.leg (mktOf m) j.hdr).toNat < 2 ^ 64 :=
        pre.1.totalInsurance
      have hi3 : (mktOf m).realizedPool.toNat + (capDebOf j.leg (mktOf m) j.hdr).toNat < 2 ^ 64 := pre.1.pool
      have hi4 : (dexOf d).totalResidual.toNat + (capDebOf j.leg (mktOf m) j.hdr).toNat < 2 ^ 64 := pre.1.residual
      have hwb := waterfall_bounds (dexOf d) (mktOf m) (minU (lossOf j.leg (mktOf m)) j.leg.posPnl) 0
        (capDebOf j.leg (mktOf m) j.hdr) hpbM
        (by simpa using hi1) (by simpa using hi2) (by simpa using hi3) (by simpa using hi4)
      have hpbL := minU_le_right_nat' (lossOf j.leg (mktOf m)) j.leg.posPnl
      have hBal : (mktOf m₂).totalPosPnl.toNat + j.leg.posPnl.toNat =
          (mktOf m).totalPosPnl.toNat + (portfolioLayout.readSlotBytes f₂.data j.idx.toNat).posPnl.toNat := by
        dsimp only [OpenEntry.j] at hPnlEq
        rw [hPnl1, u64_sub_toNat hpbL, hrm1, hwb.2.2.2.2] at hPnlEq
        omega
      have wz := waterfallM_static_zero (mktOf m) (minU (lossOf j.leg (mktOf m)) j.leg.posPnl) 0
        (capDebOf j.leg (mktOf m) j.hdr)
      have hst : StepStatic (mktOf m) (mktOf m₂) := by
        rw [hrm2]
        exact (hrm1 ▸ wz.1).trans hsp.1
      refine ⟨⟨f₂, hf₂, hPat₂, hBal, hCok₂⟩, resolveHeadroom_tail hst hr ?_ ?_ ?_ ?_ ?_⟩
      · rw [hpl2, hrd2, hrm1, hrd1]
        exact hwc.1
      · rw [hrd2, hrd1]
        exact hwc.2.1
      · rw [hpl2, hrm1]
        exact hwc.2.2.1
      · rw [hins2, hpl2, hrm1]
        exact Nat.le_of_eq hwc.2.2.2.1
      · rw [hrd2, hpl2, hrm1, hrd1]
        exact Nat.le_of_eq hwc.2.2.2.2
  | bankrupt j bs sols tr =>
    cases step with
    | bankrupt _ _ _ _ _ _ _ _ _ _ post =>
      obtain ⟨f₂, hf₂, hown₂, hsz₂, hhdr₂, hzero₂⟩ := post.2.2.2.1
      have hmd := foldSolH_magic_dex j.acct sols j.hdr
      have hPat₂ : PortfolioAt w.progId w.dexKey c₂ j.key f₂ :=
        ⟨hf₂, ⟨hown₂, hsz₂.trans pre.size,
          (congrArg PortfolioHeader.magic hhdr₂).trans (hmd.1.trans pre.magic)⟩,
          (congrArg PortfolioHeader.dex hhdr₂).trans (hmd.2.trans pre.linked)⟩
      have hpbEq : minU (lossOf j.leg (mktOf m)) j.leg.posPnl = j.leg.posPnl := by
        unfold minU
        have hle : j.leg.posPnl.toNat ≤ (lossOf j.leg (mktOf m)).toNat := pre.hPostBounds.2.2.2.2.2.2.2.1.1
        by_cases hlt : lossOf j.leg (mktOf m) < j.leg.posPnl
        · exact absurd (UInt64.lt_iff_toNat_lt.mp hlt) (by omega)
        · simp only [hlt, ↓reduceIte]
      have hBufSf : (bufChargeOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat ≤
          (shortfallOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat := minU_le_left_nat _ _
      have hDebLe : (capDebOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat ≤
          ((foldSolH j.acct j.hdr sols).capital + j.leg.lockedMm).toNat := by
        have hcap := pre.hPostBounds.2.2.2.2.2.2.1
        have hlock := pre.hPostBounds.2.2.2.2.2.1
        have hfd := minU_le_right_nat'
          (lossOf j.leg (mktOf m) - minU (lossOf j.leg (mktOf m)) j.leg.posPnl)
          (foldSolH j.acct j.hdr sols).capital
        have hld := minU_le_right_nat' ((lossOf j.leg (mktOf m) -
          minU (lossOf j.leg (mktOf m)) j.leg.posPnl) - minU (lossOf j.leg (mktOf m) -
          minU (lossOf j.leg (mktOf m)) j.leg.posPnl) (foldSolH j.acct j.hdr sols).capital) j.leg.lockedMm
        unfold capDebOf
        rw [u64_add_toNat (by omega), u64_add_toNat (by omega)]
        omega
      exact bankrupt_headroom_core hPat₂ hf₂ hzero₂ hpbEq
        (Nat.le_trans (minU_le_right_nat' _ _) pre.hPostBounds.2.2.2.2.1)
        (Nat.le_trans hDebLe pre.hPostBounds.2.2.2.2.2.2.2.1.2)
        (Nat.add_le_add hBufSf hDebLe)
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left hDebLe _) pre.hPostBounds.2.2.2.2.2.2.2.2.2.1)
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left hDebLe _) pre.hPostBounds.2.2.2.2.2.2.2.2.2.2.1)
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left hDebLe _) pre.hPostBounds.2.2.2.2.2.2.2.2.2.2.2.1)
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left hDebLe _) pre.hPostBounds.2.2.2.2.2.2.2.2.2.2.2.2.1)
        hr post.2.1 post.2.2.1

#print axioms fullStep_pnl_and_headroom

end Percolator.Verify.TypedWindDownDrainStepPnl

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownDrainStepPnl."
