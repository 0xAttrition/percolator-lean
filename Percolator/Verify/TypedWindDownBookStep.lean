import Percolator.Verify.TypedWindDownBookBase

/-! Step-effect theorem `fullStep_effects` for all four wind-down drain classes (Issue #135 Part 3). -/

namespace Percolator.Verify.TypedWindDownBookStep

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain TypedWindDownPlan
open TypedWindDownReachableAux TypedWindDownBookBase

private theorem withTotPnl_props (M : Market) (tp : UInt64) :
    let M' := { M with totalPosPnl := tp }
    StepStatic M M' ∧ ZeroOiPres M M' ∧ M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort ∧
    M'.insurance = M.insurance ∧ M'.realizedPool = M.realizedPool ∧ M'.totalPosPnl = tp :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨id, id⟩, rfl, rfl, rfl, rfl, rfl⟩
private theorem withActive_props (M : Market) (al : UInt64) :
    let M' := { M with activeLegs := al }
    StepStatic M M' ∧ ZeroOiPres M M' ∧ M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort ∧
    M'.insurance = M.insurance ∧ M'.realizedPool = M.realizedPool ∧ M'.totalPosPnl = M.totalPosPnl ∧
    M'.activeLegs = al :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨id, id⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem syncL_side_raw (L : Leg) (ek pb ld los : UInt64) (H : PortfolioHeader) (cur nM nI : UInt64) :
    let S := syncL { { { L with entryK := ek } with posPnl := L.posPnl - pb } with lockedMm := L.lockedMm - ld }
      los H cur nM nI
    S.side = L.side ∧ S.rawBasis = L.rawBasis := ⟨rfl, rfl⟩

private theorem solventM_props (M : Market) (L : Leg)
    (hRaw : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hLegs : 0 < M.activeLegs.toNat) :
    StepStatic M (solventM M L) ∧ ZeroOiPres M (solventM M L) ∧
    (solventM M L).rawBasisLong.toNat = M.rawBasisLong.toNat - (if L.side = SIDE_LONG then L.rawBasis.toNat else 0) ∧
    (solventM M L).rawBasisShort.toNat = M.rawBasisShort.toNat - (if L.side = SIDE_LONG then 0 else L.rawBasis.toNat) ∧
    (solventM M L).activeLegs.toNat = M.activeLegs.toNat - 1 ∧
    (solventM M L).insurance = M.insurance ∧ (solventM M L).realizedPool = M.realizedPool ∧
    M.totalPosPnl.toNat ≤ (solventM M L).totalPosPnl.toNat := by
  have wp := withTotPnl_props M (M.totalPosPnl + winGain L M)
  have cz := closeWdM_static_zero (solventPre M L) L.side L.rawBasis
  have wa := withActive_props (closeWdM (solventPre M L) L.side L.rawBasis) (M.activeLegs - 1)
  have hRawP : L.rawBasis.toNat ≤
      (if L.side = SIDE_LONG then (solventPre M L).rawBasisLong else (solventPre M L).rawBasisShort).toNat := by
    change L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then
      { M with totalPosPnl := M.totalPosPnl + winGain L M }.rawBasisLong
      else { M with totalPosPnl := M.totalPosPnl + winGain L M }.rawBasisShort).toNat
    rw [wp.2.2.1, wp.2.2.2.1]
    exact hRaw
  have cr := closeWdM_raw (solventPre M L) L hRawP
  have hsm : solventM M L = { closeWdM (solventPre M L) L.side L.rawBasis with activeLegs := M.activeLegs - 1 } := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsm]
    exact wp.1.trans (cz.1.trans wa.1)
  · rw [hsm]
    exact wp.2.1.trans (cz.2.1.trans wa.2.1)
  · rw [hsm, wa.2.2.1, cr.1]
    change (solventPre M L).rawBasisLong.toNat - _ = _
    rw [show (solventPre M L).rawBasisLong = M.rawBasisLong from wp.2.2.1]
  · rw [hsm, wa.2.2.2.1, cr.2]
    change (solventPre M L).rawBasisShort.toNat - _ = _
    rw [show (solventPre M L).rawBasisShort = M.rawBasisShort from wp.2.2.2.1]
  · rw [hsm, wa.2.2.2.2.2.2.2]
    exact u64_sub_toNat hLegs
  · rw [hsm, wa.2.2.2.2.1, cz.2.2.1]
    exact wp.2.2.2.2.1
  · rw [hsm, wa.2.2.2.2.2.1, cz.2.2.2.1]
    exact wp.2.2.2.2.2.1
  · rw [hsm, wa.2.2.2.2.2.2.1, cz.2.2.2.2]
    exact totPnl_le_add_winGain L M

private theorem solventM_effects {dk mk : Pubkey} {c c₂ : AccountDb} {d m d₂ m₂ : ChainAcct}
    {j : Jb} (e : OpenEntry) (hj : e.j = j)
    (rd₂ : Dex.readBytes d₂.data = Dex.readBytes d.data)
    (rm₂ : Market.readBytes m₂.data = solventM (Market.readBytes m.data) j.leg)
    (hsl : c₂.slot = c.slot) (hfr : ∀ k, k ≠ dk → k ≠ mk → k ≠ j.key → c₂.accts k = c.accts k)
    (hRaw : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then (mktOf m).rawBasisLong
      else (mktOf m).rawBasisShort).toNat)
    (hLegs : 0 < (mktOf m).activeLegs.toNat) : StepEffects dk mk c c₂ d m d₂ m₂ e := by
  have hrm : mktOf m₂ = solventM (mktOf m) j.leg := rm₂
  have hrd : dexOf d₂ = dexOf d := rd₂
  have hsp := solventM_props (mktOf m) j.leg hRaw hLegs
  refine ⟨hrm ▸ hsp.1, hrm ▸ hsp.2.1, ?_, ?_, hrm ▸ hsp.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, hsl,
    fun k h1 h2 h3 _ => hfr k h1 h2 (hj ▸ h3)⟩
  · rw [hrm, hj]
    exact hsp.2.2.1
  · rw [hrm, hj]
    exact hsp.2.2.2.1
  · rw [hrm, hsp.2.2.2.2.2.1]
    exact Nat.le_add_right ..
  · rw [hrd]
    exact Nat.le_add_right ..
  · rw [hrm, hsp.2.2.2.2.2.2.1]
    exact Nat.le_add_right ..
  · rw [hrd]
    exact Nat.le_add_right ..
  · rw [hrm]
    exact Nat.le_trans (Nat.sub_le ..) hsp.2.2.2.2.2.2.2

private theorem solventLoss_effects_core {dk mk : Pubkey} {c c₂ : AccountDb}
    {d m d₁ m₁ f₁ d₂ m₂ : ChainAcct} {j : Jb} {pb deb : UInt64}
    (hpb : pb.toNat ≤ (mktOf m).totalPosPnl.toNat) (hpbL : pb.toNat ≤ j.leg.posPnl.toNat)
    (hDeb : deb.toNat ≤ (OpenEntry.solventLoss j).inflowCap (mktOf m))
    (hHi1 : (mktOf m).insurance.toNat + deb.toNat < 2 ^ 64)
    (hHi2 : (dexOf d).totalInsurance.toNat + deb.toNat < 2 ^ 64)
    (hHi3 : (mktOf m).realizedPool.toNat + deb.toNat < 2 ^ 64)
    (hHi4 : (dexOf d).totalResidual.toNat + deb.toNat < 2 ^ 64)
    (hLegs : 0 < (mktOf m).activeLegs.toNat)
    (rd₁ : Dex.readBytes d₁.data = waterfallD (Dex.readBytes d.data) (Market.readBytes m.data) pb 0 deb)
    (rm₁ : Market.readBytes m₁.data = waterfallM (Market.readBytes m.data) pb 0 deb)
    (hSide : ({ j with acct := f₁ } : Jb).leg.side = j.leg.side)
    (hRawL : ({ j with acct := f₁ } : Jb).leg.rawBasis = j.leg.rawBasis)
    (hRaw1 : ({ j with acct := f₁ } : Jb).leg.rawBasis.toNat ≤
      (if ({ j with acct := f₁ } : Jb).leg.side = SIDE_LONG then (mktOf m₁).rawBasisLong
        else (mktOf m₁).rawBasisShort).toNat)
    (rd₂ : Dex.readBytes d₂.data = Dex.readBytes d₁.data)
    (rm₂ : Market.readBytes m₂.data = solventM (Market.readBytes m₁.data) ({ j with acct := f₁ } : Jb).leg)
    (hsl : c₂.slot = c.slot) (hfr : ∀ k, k ≠ dk → k ≠ mk → k ≠ j.key → c₂.accts k = c.accts k) :
    StepEffects dk mk c c₂ d m d₂ m₂ (.solventLoss j) := by
  have wb := waterfall_bounds (dexOf d) (mktOf m) pb 0 deb hpb
    (by simpa using hHi1) (by simpa using hHi2) (by simpa using hHi3) (by simpa using hHi4)
  simp only [UInt64.toNat_zero, Nat.add_zero] at wb
  have wz := waterfallM_static_zero (mktOf m) pb 0 deb
  have hrm1 : mktOf m₁ = waterfallM (mktOf m) pb 0 deb := rm₁
  have hrd1 : dexOf d₁ = waterfallD (dexOf d) (mktOf m) pb 0 deb := rd₁
  have hrm2 : mktOf m₂ = solventM (mktOf m₁) ({ j with acct := f₁ } : Jb).leg := rm₂
  have hrd2 : dexOf d₂ = dexOf d₁ := rd₂
  have hLegs1 : 0 < (mktOf m₁).activeLegs.toNat := by
    rw [hrm1, wz.2.2.2.2]
    exact hLegs
  have hsp := solventM_props (mktOf m₁) ({ j with acct := f₁ } : Jb).leg hRaw1 hLegs1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsl, fun k h1 h2 h3 _ => hfr k h1 h2 h3⟩
  · rw [hrm2]
    exact (hrm1 ▸ wz.1).trans hsp.1
  · rw [hrm2]
    exact (hrm1 ▸ wz.2.1).trans hsp.2.1
  · dsimp only [OpenEntry.j]
    rw [hrm2, hsp.2.2.1, hSide, hRawL, hrm1, wz.2.2.1]
    rfl
  · dsimp only [OpenEntry.j]
    rw [hrm2, hsp.2.2.2.1, hSide, hRawL, hrm1, wz.2.2.2.1]
    rfl
  · rw [hrm2, hsp.2.2.2.2.1, hrm1, wz.2.2.2.2]
  · rw [hrm2, hsp.2.2.2.2.2.1, hrm1]
    omega
  · rw [hrd2, hrd1]
    omega
  · rw [hrm2, hsp.2.2.2.2.2.2.1, hrm1]
    omega
  · rw [hrd2, hrd1]
    omega
  · dsimp only [OpenEntry.j]
    rw [hrm2]
    have htp := hsp.2.2.2.2.2.2.2
    have htp1 : (mktOf m₁).totalPosPnl.toNat = (mktOf m).totalPosPnl.toNat - pb.toNat := hrm1 ▸ wb.2.2.2.2
    omega

private theorem bankrupt_effects_core {dk mk : Pubkey} {c c₂ : AccountDb} {d m d₂ m₂ : ChainAcct}
    {j : Jb} {bs : List Pb} {sols : List RefreshSol} {tr : List Pubkey} {pb buf deb : UInt64}
    (hpb : pb.toNat ≤ (mktOf m).totalPosPnl.toNat) (hpbL : pb.toNat ≤ j.leg.posPnl.toNat)
    (hBd : buf.toNat + deb.toNat ≤ (OpenEntry.bankrupt j bs sols tr).inflowCap (mktOf m))
    (hHi1 : (mktOf m).insurance.toNat + buf.toNat + deb.toNat < 2 ^ 64)
    (hHi2 : (dexOf d).totalInsurance.toNat + buf.toNat + deb.toNat < 2 ^ 64)
    (hHi3 : (mktOf m).realizedPool.toNat + buf.toNat + deb.toNat < 2 ^ 64)
    (hHi4 : (dexOf d).totalResidual.toNat + buf.toNat + deb.toNat < 2 ^ 64)
    (hRaw : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then (mktOf m).rawBasisLong
      else (mktOf m).rawBasisShort).toNat)
    (hLegs : 0 < (mktOf m).activeLegs.toNat)
    (rd₂ : dexOf d₂ = waterfallD (dexOf d) (mktOf m) pb buf deb)
    (rm₂ : mktOf m₂ = { closeWdM (waterfallM (mktOf m) pb buf deb) j.leg.side j.leg.rawBasis
      with activeLegs := (mktOf m).activeLegs - 1 })
    (hsl : c₂.slot = c.slot)
    (hfr : ∀ k, k ≠ dk → k ≠ mk → k ≠ j.key → k ∉ bs.map Pb.mkt → k ∉ sols.map RefreshSol.mkt →
      c₂.accts k = c.accts k) :
    StepEffects dk mk c c₂ d m d₂ m₂ (.bankrupt j bs sols tr) := by
  have wb := waterfall_bounds (dexOf d) (mktOf m) pb buf deb hpb hHi1 hHi2 hHi3 hHi4
  have wz := waterfallM_static_zero (mktOf m) pb buf deb
  have cz := closeWdM_static_zero (waterfallM (mktOf m) pb buf deb) j.leg.side j.leg.rawBasis
  have wa := withActive_props (closeWdM (waterfallM (mktOf m) pb buf deb) j.leg.side j.leg.rawBasis)
    ((mktOf m).activeLegs - 1)
  have hRawWf : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then
      (waterfallM (mktOf m) pb buf deb).rawBasisLong else (waterfallM (mktOf m) pb buf deb).rawBasisShort).toNat := by
    rw [wz.2.2.1, wz.2.2.2.1]
    exact hRaw
  have cr := closeWdM_raw (waterfallM (mktOf m) pb buf deb) j.leg hRawWf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsl, fun k h1 h2 h3 haux => by
      simp only [OpenEntry.auxKeys, List.mem_append, not_or] at haux
      exact hfr k h1 h2 h3 haux.1 haux.2⟩
  · rw [rm₂]
    exact wz.1.trans (cz.1.trans wa.1)
  · rw [rm₂]
    exact wz.2.1.trans (cz.2.1.trans wa.2.1)
  · dsimp only [OpenEntry.j]
    rw [rm₂, wa.2.2.1, cr.1, wz.2.2.1]
    rfl
  · dsimp only [OpenEntry.j]
    rw [rm₂, wa.2.2.2.1, cr.2, wz.2.2.2.1]
    rfl
  · rw [rm₂, wa.2.2.2.2.2.2.2]
    exact u64_sub_toNat hLegs
  · rw [rm₂, wa.2.2.2.2.1, cz.2.2.1]
    omega
  · rw [rd₂]
    omega
  · rw [rm₂, wa.2.2.2.2.2.1, cz.2.2.2.1]
    omega
  · rw [rd₂]
    omega
  · dsimp only [OpenEntry.j]
    rw [rm₂, wa.2.2.2.2.2.2.1, cz.2.2.2.2, wb.2.2.2.2]
    omega

theorem fullStep_effects {w : TypedWorld} {mk : Pubkey} {c c₂ : AccountDb} {d m d₂ m₂ : ChainAcct}
    {e : OpenEntry} {es : List OpenEntry}
    (pre : FullPre (worldPr w) w.dexKey mk c d m e.toStep)
    (step : FullStep (worldPr w) w.dexKey mk c d m e.toStep c₂ d₂ m₂)
    (hRaw : e.j.leg.rawBasis.toNat ≤
      (if e.j.leg.side = SIDE_LONG then (mktOf m).rawBasisLong else (mktOf m).rawBasisShort).toNat)
    (hLegs : 0 < (mktOf m).activeLegs.toNat) (hPnl : e.j.leg.posPnl.toNat ≤ (mktOf m).totalPosPnl.toNat)
    (hHead : BookHeadroom (dexOf d) (mktOf m) (e :: es)) :
    StepEffects w.dexKey mk c c₂ d m d₂ m₂ e := by
  have hIn : e.inflowCap (mktOf m) ≤ sumInflow (mktOf m) (e :: es) := by
    simp only [sumInflow, List.map_cons, List.sum_cons]
    exact Nat.le_add_right ..
  cases e with
  | deadPostAdl j =>
    cases step with
    | deadPostAdl _ _ _ _ _ post _ _ =>
      exact solventM_effects (.deadPostAdl j) rfl post.2.1 post.2.2.1 post.2.2.2.2.1 post.2.2.2.2.2 hRaw hLegs
  | notLosing j =>
    cases step with
    | notLosing _ _ _ _ _ post _ =>
      exact solventM_effects (.notLosing j) rfl post.2.1 post.2.2.1 post.2.2.2.2.1 post.2.2.2.2.2 hRaw hLegs
  | solventLoss j =>
    cases step with
    | solventLoss _ c₁ _ d₁ m₁ f₁ _ _ nM nI htx₁ _ read np _ post _ =>
      have hf₁ := exactTx_op17_frame htx₁.2
      have hsr := syncL_side_raw j.leg (kSideOf j.leg (mktOf m)) (minU (lossOf j.leg (mktOf m)) j.leg.posPnl)
        (minU ((lossOf j.leg (mktOf m) - minU (lossOf j.leg (mktOf m)) j.leg.posPnl) -
          minU (lossOf j.leg (mktOf m) - minU (lossOf j.leg (mktOf m)) j.leg.posPnl) j.hdr.capital) j.leg.lockedMm)
        (mktOf m).lastOracleSlot { j.hdr with
          capital := j.hdr.capital -
            minU (lossOf j.leg (mktOf m) - minU (lossOf j.leg (mktOf m)) j.leg.posPnl) j.hdr.capital
          totalLockedMm := j.hdr.totalLockedMm - minU ((lossOf j.leg (mktOf m) -
            minU (lossOf j.leg (mktOf m)) j.leg.posPnl) - minU (lossOf j.leg (mktOf m) -
            minU (lossOf j.leg (mktOf m)) j.leg.posPnl) j.hdr.capital) j.leg.lockedMm } c.slot nM nI
      have hSide : ({ j with acct := f₁ } : Jb).leg.side = j.leg.side := by
        change (portfolioLayout.readSlotBytes f₁.data j.idx.toNat).side = j.leg.side
        rw [read.2.2.2.1]
        exact hsr.1
      have hRawL : ({ j with acct := f₁ } : Jb).leg.rawBasis = j.leg.rawBasis := by
        change (portfolioLayout.readSlotBytes f₁.data j.idx.toNat).rawBasis = j.leg.rawBasis
        rw [read.2.2.2.1]
        exact hsr.2
      exact solventLoss_effects_core (d₁ := d₁) (m₁ := m₁) (f₁ := f₁)
        pre.1.pnl (minU_le_right_nat' _ _) (Nat.le_refl _)
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left hIn _) hHead.ins)
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left hIn _) hHead.tins)
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left hIn _) hHead.pool)
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left hIn _) hHead.res)
        hLegs read.1 read.2.1 hSide hRawL np.rawFits post.2.1 post.2.2.1
        (post.2.2.2.2.1.trans hf₁.1) fun k h1 h2 h3 => (post.2.2.2.2.2 k h1 h2 h3).trans (hf₁.2 k h1 h2 h3)
  | bankrupt j bs sols tr =>
    cases step with
    | bankrupt _ _ _ _ _ _ _ _ _ _ post =>
      have hDebLe : (capDebOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat ≤
          ((foldSolH j.acct j.hdr sols).capital + j.leg.lockedMm).toNat := by
        have hcap := pre.hPostBounds.2.2.2.2.2.2.1
        have hlock := pre.hPostBounds.2.2.2.2.2.1
        have hfd := minU_le_right_nat' (lossOf j.leg (mktOf m) - minU (lossOf j.leg (mktOf m)) j.leg.posPnl)
          (foldSolH j.acct j.hdr sols).capital
        have hld := minU_le_right_nat' ((lossOf j.leg (mktOf m) - minU (lossOf j.leg (mktOf m)) j.leg.posPnl) -
          minU (lossOf j.leg (mktOf m) - minU (lossOf j.leg (mktOf m)) j.leg.posPnl)
            (foldSolH j.acct j.hdr sols).capital) j.leg.lockedMm
        unfold capDebOf
        rw [u64_add_toNat (by omega), u64_add_toNat (by omega)]
        omega
      have hBd : (bufChargeOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat +
          (capDebOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat ≤
          (OpenEntry.bankrupt j bs sols tr).inflowCap (mktOf m) :=
        Nat.add_le_add (minU_le_left_nat _ _) hDebLe
      have hpbL := minU_le_right_nat' (lossOf j.leg (mktOf m)) j.leg.posPnl
      exact bankrupt_effects_core (Nat.le_trans hpbL hPnl) hpbL hBd
        (Nat.lt_of_le_of_lt (by omega) hHead.ins)
        (Nat.lt_of_le_of_lt (by omega) hHead.tins)
        (Nat.lt_of_le_of_lt (by omega) hHead.pool)
        (Nat.lt_of_le_of_lt (by omega) hHead.res)
        hRaw hLegs post.2.1 post.2.2.1 post.2.2.2.2.1 post.2.2.2.2.2

#print axioms fullStep_effects

end Percolator.Verify.TypedWindDownBookStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownBookStep."
