import Percolator.Verify.TypedWindDownZeroOiMath

/-!
# Zero-OI Dead Post-ADL Wind-Down Drain (Issue #135 Part 2)

Removes the artificial `stale` / `liveOi` restrictions on wind-down `ClearDeadLeg` via
`op13_clearDeadLeg_winddown_nonlosing`:
* Any non-bankrupt dead post-ADL leg (`oiSide = 0`, `0 < rawBasis ≤ rawSide`), whether unsettled
  (`entryK ≠ kSide`) or holding `posPnl > 0`, drains cleanly to `flatLeg` (if `posPnl + winGain > 0`)
  or `zeroLeg` (if `posPnl + winGain = 0`).
* Drained zero-OI legs with `posPnl + winGain > 0` satisfy `COk` on the same portfolio key,
  allowing them to claim pro-rata after `ResolveMarket`.
* Unsettled losing non-bankrupt zero-OI legs (`kSide < entryK`, `shortfall = 0`) refresh via
  `op10_refreshLeg_winddown_zero_shortfall_constructive` and then drain via `deadPostAdl_step`.
-/

namespace Percolator.Verify.TypedWindDownZeroOiDrain

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify ChainLiveness TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto
open Percolator.Core.Kernels.Specs
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedMultiMarketOutageExit TypedWindDownLosingLeg
open TypedWindDownLosingComplete TypedWindDownClearClaim TypedOiLeRawBase TypedWindDownZeroOiMath

/-- Non-losing wind-down `ClearDeadLeg` preconditions with NO `stale` and NO `liveOi` requirement. -/
structure NPreAny (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) : Prop where
  en : WdEnv E.pid dexKey mktKey c d m
  distinct : [dexKey, mktKey, j.key].Nodup
  hj : c.accts j.key = some j.acct
  own : j.acct.owner = E.pid
  size : j.acct.data.size = portfolioLayout.totalSize.toNat
  magic : j.hdr.magic = MAGIC_PORTFOLIO
  linked : j.hdr.dex = dexKey
  idxLt : j.idx.toNat < 8
  first : ∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
    (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (Market.readBytes m.data).marketId
  target : j.leg.active ≠ 0 ∧ j.leg.marketId = (Market.readBytes m.data).marketId ∧ j.leg.market = mktKey ∧
    j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat
  notLosing : j.leg.entryK ≤ kSideOf j.leg (Market.readBytes m.data)
  rawFits : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
    else (Market.readBytes m.data).rawBasisShort).toNat
  legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat
  marginFits : let l := j.leg
    let M := Market.readBytes m.data
    let h := j.hdr
    (effNat l M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
    marginReqNat (effNat l M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat l M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat l M) (if l.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if l.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    marginReqNat (effNat l M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat l M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat l M) (if l.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if l.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat + newMarginNat l M M.mmBps < 2 ^ 64 ∧
    (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat + newMarginNat l M M.imBps < 2 ^ 64
  lockFits : j.leg.lockedMm.toNat ≤ j.hdr.totalLockedMm.toNat
  capFits : j.hdr.capital.toNat + j.hdr.totalLockedMm.toNat < 2 ^ 64

/-- Preconditions for a zero-OI dead post-ADL leg (`oiSide = 0`, `0 < rawBasis`, non-losing,
    possibly unsettled `entryK < kSide` or holding `posPnl > 0`). -/
structure ZPre (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) : Prop where
  en : WdEnv E.pid dexKey mktKey c d m
  distinct : [dexKey, mktKey, j.key].Nodup
  hj : c.accts j.key = some j.acct
  own : j.acct.owner = E.pid
  size : j.acct.data.size = portfolioLayout.totalSize.toNat
  magic : j.hdr.magic = MAGIC_PORTFOLIO
  linked : j.hdr.dex = dexKey
  idxLt : j.idx.toNat < 8
  first : ∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
    (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (Market.readBytes m.data).marketId
  target : j.leg.active ≠ 0 ∧ j.leg.marketId = (Market.readBytes m.data).marketId ∧ j.leg.market = mktKey ∧
    j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat
  zeroOi : (if j.leg.side = SIDE_LONG then (Market.readBytes m.data).oiLong
    else (Market.readBytes m.data).oiShort) = 0
  notLosing : j.leg.entryK ≤ kSideOf j.leg (Market.readBytes m.data)
  rawFits : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
    else (Market.readBytes m.data).rawBasisShort).toNat
  legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat
  mmFits : (if j.hdr.totalMm ≥ j.leg.cachedMm then j.hdr.totalMm - j.leg.cachedMm else 0).toNat +
    (Market.readBytes m.data).minMm.toNat < 2 ^ 64
  imFits : (if j.hdr.totalIm ≥ j.leg.cachedIm then j.hdr.totalIm - j.leg.cachedIm else 0).toNat +
    (Market.readBytes m.data).minMm.toNat < 2 ^ 64
  lockFits : j.leg.lockedMm.toNat ≤ j.hdr.totalLockedMm.toNat
  capFits : j.hdr.capital.toNat + j.hdr.totalLockedMm.toNat < 2 ^ 64

theorem ZPre.toNPreAny {E : Pr} {dk mk : Pubkey} {c : Chain} {d m : ChainAcct} {j : Jb}
    (pre : ZPre E dk mk c d m j) : NPreAny E dk mk c d m j :=
  ⟨pre.en, pre.distinct, pre.hj, pre.own, pre.size, pre.magic, pre.linked, pre.idxLt, pre.first,
    pre.target, pre.notLosing, pre.rawFits, pre.legsLeft,
    marginFits_of_oi_zero ⟨pre.target.2.2.2.1, pre.target.2.2.2.2⟩ pre.zeroOi pre.mmFits pre.imFits,
    pre.lockFits, pre.capFits⟩

theorem NPre.toNPreAny {E : Pr} {dk mk : Pubkey} {c : Chain} {d m : ChainAcct} {j : Jb}
    (pre : NPre E dk mk c d m j) : NPreAny E dk mk c d m j :=
  ⟨pre.en, pre.distinct, pre.hj, pre.own, pre.size, pre.magic, pre.linked, pre.idxLt, pre.first,
    pre.target, pre.notLosing, pre.rawFits, pre.legsLeft, pre.marginFits, pre.lockFits, pre.capFits⟩

/-- Unified non-losing wind-down `ClearDeadLeg` step (works for both `oiSide = 0` and `oiSide > 0`,
    settled or unsettled, `posPnl = 0` or `posPnl > 0`, with no staleness requirement). -/
theorem nonLosing_anyOi_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct} (j : Jb)
    (pre : NPreAny E dexKey mktKey c d m j) :
    ∃ c₂ d₂ m₂, (StpOp E IxOp.clearDeadLeg c c₂ ∧
      ExactTx E (op17Metas dexKey mktKey j.key) clearDeadIx c c₂) ∧
      TypedWindDownClearClaim.NPost E dexKey mktKey c d m j c₂ d₂ m₂ ∧
      Progress (Market.readBytes m.data) (Market.readBytes m₂.data) := by
  have en := pre.en
  have bd : AgaveTxBounds c (op17Metas dexKey mktKey j.key) [] clearDeadIx :=
    bounds_of_cdb _ _ _ en.cdb (by simp [op17Metas]) (by decide)
  obtain ⟨t, -, okd, ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rh', rz, rf, sib⟩, fr⟩ :=
    op13_clearDeadLeg_winddown_nonlosing c E.pid dexKey mktKey j.key d m j.acct bd pre.distinct en.hd en.hm
      pre.hj ⟨en.od, en.om, pre.own⟩ ⟨en.sd, en.sm, pre.size⟩ ⟨en.dmagic, en.mmagic, pre.magic⟩
      ⟨en.mdex, pre.linked⟩ en.winddown j.idx pre.idxLt pre.first pre.target pre.notLosing
      pre.rawFits pre.legsLeft pre.marginFits pre.lockFits pre.capFits
  have cw := TypedWindDownClearClaim.solventM_fields (Market.readBytes m.data) j.leg
  have rm2 : Market.readBytes m'.data = solventM (Market.readBytes m.data) j.leg := rm'
  have hcdb' : ChainDataBounded (commitTx c (op17Metas dexKey mktKey j.key) [] t) :=
    cdb_update3 en.cdb en.hd en.hm pre.hj hd' hm' hf' sd' sm' sf' fr
  have h1 : (Market.readBytes m'.data).magic = MAGIC_MARKET := by
    rw [rm2]
    exact cw.1.trans en.mmagic
  have h2 : (Market.readBytes m'.data).dex = dexKey := by
    rw [rm2]
    exact cw.2.2.trans en.mdex
  have h3 : (Market.readBytes m'.data).status = STATUS_WINDDOWN := by
    rw [rm2]
    exact cw.2.1.trans en.winddown
  have hprog : Progress (Market.readBytes m.data) (Market.readBytes m'.data) := by
    rw [rm2]
    exact solventM_progress pre.target.2.2.2.2 pre.rawFits
  refine ⟨commitTx c (op17Metas dexKey mktKey j.key) [] t, d', m',
    ⟨⟨agaveStep_of_dispatch_ok bd okd (by simp), op17Metas dexKey mktKey j.key, clearDeadIx, t, bd,
      by decide, by decide, okd, rfl⟩, ⟨t, bd, okd, rfl⟩⟩,
    ⟨⟨hcdb', hd', hm', od', om', sd'.trans en.sd, sm'.trans en.sm, rd' ▸ en.dmagic, h1, h2, h3⟩,
     rd', rm2, ⟨f', hf', of', sf', rh', rz, rf, sib⟩, rfl, fr⟩, hprog⟩

/-- Zero-OI dead post-ADL drain step: clears a non-bankrupt dead post-ADL leg (`oiSide = 0`,
    `0 < rawBasis`, unsettled or holding `posPnl > 0`), keeping side OI at `0` and strictly reducing
    raw basis while producing exact `flatLeg` / `zeroLeg` readback. -/
theorem deadPostAdl_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct} (j : Jb)
    (pre : ZPre E dexKey mktKey c d m j) :
    ∃ c₂ d₂ m₂, (StpOp E IxOp.clearDeadLeg c c₂ ∧
      ExactTx E (op17Metas dexKey mktKey j.key) clearDeadIx c c₂) ∧
      TypedWindDownClearClaim.NPost E dexKey mktKey c d m j c₂ d₂ m₂ ∧
      Progress (Market.readBytes m.data) (Market.readBytes m₂.data) ∧
      (if j.leg.side = SIDE_LONG then (Market.readBytes m₂.data).oiLong
        else (Market.readBytes m₂.data).oiShort) = 0 := by
  obtain ⟨c₂, d₂, m₂, htx, post, prog⟩ := nonLosing_anyOi_step E j pre.toNPreAny
  refine ⟨c₂, d₂, m₂, htx, post, prog, ?_⟩
  rw [post.2.2.1]
  unfold solventM closeWdM solventPre
  have h0 := pre.zeroOi
  by_cases hs : j.leg.side = SIDE_LONG
  · simp only [hs, ↓reduceIte] at h0 ⊢
    rw [h0]
    simp [wdOiRed]
  · simp only [hs, ↓reduceIte] at h0 ⊢
    rw [h0]
    simp [wdOiRed]

/-- Any drained non-losing (including zero-OI dead post-ADL) leg with `posPnl + winGain > 0`
    produces a valid `COk` claimant on the same portfolio key for `ClaimResolved`. -/
theorem nonLosing_anyOi_claimant {E : Pr} {dk mk : Pubkey} {c c₂ : Chain} {d m d₂ m₂ : ChainAcct}
    {j : Jb} (pre : NPreAny E dk mk c d m j) (post : TypedWindDownClearClaim.NPost E dk mk c d m j c₂ d₂ m₂)
    (positive : 0 < (j.leg.posPnl + winGain j.leg (Market.readBytes m.data)).toNat)
    (cap : (solventH j.hdr j.leg).capital.toNat + (Market.readBytes m₂.data).realizedPool.toNat < 2 ^ 64) :
    ∃ f, c₂.accts j.key = some f ∧ COk E.pid dk mk (resolvedM (Market.readBytes m₂.data))
      { j with acct := f } := by
  obtain ⟨f, hf, own, size, hdr, -, flat, siblings⟩ := post.2.2.2.1
  have nz : j.leg.posPnl + winGain j.leg (Market.readBytes m.data) ≠ 0 := by
    intro h
    rw [h] at positive
    contradiction
  have slot := flat nz
  have mid : (Market.readBytes m₂.data).marketId = (Market.readBytes m.data).marketId := by
    rw [post.2.2.1]
    unfold solventM closeWdM
    split
    · rfl
    · rfl
  refine ⟨f, hf, own, size.trans pre.size, (congrArg PortfolioHeader.magic hdr).trans pre.magic,
    (congrArg PortfolioHeader.dex hdr).trans pre.linked, pre.idxLt, ?_, ?_, ?_⟩
  · intro i hi
    change (portfolioLayout.readSlotBytes f.data i).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data i).marketId ≠ (Market.readBytes m₂.data).marketId
    rw [siblings i (Nat.lt_trans hi pre.idxLt) (Nat.ne_of_lt hi), mid]
    exact pre.first i hi
  · change let l := portfolioLayout.readSlotBytes f.data j.idx.toNat
           l.active ≠ 0 ∧ l.marketId = (resolvedM (Market.readBytes m₂.data)).marketId ∧ l.market = mk ∧
             l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat
    dsimp only
    rw [slot, resolvedM_marketId, mid]
    exact flat_claim_target j.leg (Market.readBytes m.data) mk c.slot
      pre.target.1 pre.target.2.1 pre.target.2.2.1 positive
  · change (PortfolioHeader.readBytes f.data).capital.toNat + _ < _
    rw [hdr]
    exact cap

theorem deadPostAdl_claimant {E : Pr} {dk mk : Pubkey} {c c₂ : Chain} {d m d₂ m₂ : ChainAcct}
    {j : Jb} (pre : ZPre E dk mk c d m j) (post : TypedWindDownClearClaim.NPost E dk mk c d m j c₂ d₂ m₂)
    (positive : 0 < (j.leg.posPnl + winGain j.leg (Market.readBytes m.data)).toNat)
    (cap : (solventH j.hdr j.leg).capital.toNat + (Market.readBytes m₂.data).realizedPool.toNat < 2 ^ 64) :
    ∃ f, c₂.accts j.key = some f ∧ COk E.pid dk mk (resolvedM (Market.readBytes m₂.data))
      { j with acct := f } :=
  nonLosing_anyOi_claimant pre.toNPreAny post positive cap

/-- Continuation clear bounds on every refresh readback, with no `stale`/`liveOi` restriction. -/
def ClearFitsAny (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) : Prop :=
  ∀ c₁ d₁ m₁ f₁ (nM nI : UInt64), c₁.accts j.key = some f₁ →
    f₁.owner = E.pid → f₁.data.size = j.acct.data.size → c₁.slot = c.slot →
    nM.toNat = newMarginNat j.leg (Market.readBytes m.data) (Market.readBytes m.data).mmBps →
    nI.toNat = newMarginNat j.leg (Market.readBytes m.data) (Market.readBytes m.data).imBps →
    WdEnv E.pid dexKey mktKey c₁ d₁ m₁ → SRead c d m j nM nI d₁ m₁ f₁ →
    NPreAny E dexKey mktKey c₁ d₁ m₁ { j with acct := f₁ }

/-- Constructive op 10 + op 13 for a solvent losing leg (including zero-OI dead post-ADL legs). -/
theorem solvent_loss_anyOi_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (j : Jb) (pre : SPre E dexKey mktKey c d m j) (clear : ClearFitsAny E dexKey mktKey c d m j) :
    ∃ c₁ c₂ d₁ m₁ f₁ d₂ m₂ nM nI,
      (StpOp E IxOp.refreshLeg c c₁ ∧ ExactTx E (op17Metas dexKey mktKey j.key) refreshSolIx c c₁) ∧
      c₁.accts j.key = some f₁ ∧ SRead c d m j nM nI d₁ m₁ f₁ ∧
      NPreAny E dexKey mktKey c₁ d₁ m₁ { j with acct := f₁ } ∧
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧ ExactTx E (op17Metas dexKey mktKey j.key) clearDeadIx c₁ c₂) ∧
      TypedWindDownClearClaim.NPost E dexKey mktKey c₁ d₁ m₁ { j with acct := f₁ } c₂ d₂ m₂ ∧
      Progress (Market.readBytes m.data) (Market.readBytes m₂.data) := by
  have en := pre.en
  have bd : AgaveTxBounds c (op17Metas dexKey mktKey j.key) [] refreshSolIx :=
    bounds_of_cdb _ _ _ en.cdb (by simp [op17Metas]) (by decide)
  obtain ⟨t, nM, nI, -, ok, hnM, hnI,
      ⟨d', m', f', hd, hm, hf, od, om, ofp, sd, sm, sf, rd, rm, rh, rs, sib⟩, fr⟩ :=
    op10_refreshLeg_winddown_zero_shortfall_constructive c E.pid dexKey mktKey j.key d m j.acct bd
      pre.distinct en.hd en.hm pre.hj ⟨en.od, en.om, pre.own⟩ ⟨en.sd, en.sm, pre.size⟩
      ⟨en.dmagic, en.mmagic, pre.magic⟩ ⟨en.mdex, pre.linked⟩ en.winddown j.idx pre.idxLt pre.first
      pre.target pre.losing pre.solvent pre.pnl pre.locked pre.debit pre.insurance pre.totalInsurance
      pre.pool pre.residual pre.fits
  let c₁ := commitTx c (op17Metas dexKey mktKey j.key) [] t
  have en' : WdEnv E.pid dexKey mktKey c₁ d' m' :=
    ⟨cdb_update3 en.cdb en.hd en.hm pre.hj hd hm hf sd sm sf fr, hd, hm, od, om,
      sd.trans en.sd, sm.trans en.sm, (congrArg Dex.magic rd).trans en.dmagic,
      (congrArg Market.magic rm).trans en.mmagic, (congrArg Market.dex rm).trans en.mdex,
      (congrArg Market.status rm).trans en.winddown⟩
  have read : SRead c d m j nM nI d' m' f' := ⟨rd, rm, rh, rs, sib⟩
  have cp := clear c₁ d' m' f' nM nI hf ofp sf rfl hnM hnI en' read
  obtain ⟨c₂, d₂, m₂, step, post, prog⟩ := nonLosing_anyOi_step E { j with acct := f' } cp
  have prog0 : Progress (Market.readBytes m.data) (Market.readBytes m₂.data) := by
    rw [read.2.1] at prog
    exact (progress_waterfall_left (Market.readBytes m.data) (Market.readBytes m₂.data) _ _ _).mp prog
  exact ⟨c₁, c₂, d', m', f', d₂, m₂, nM, nI,
    ⟨⟨agaveStep_of_dispatch_ok bd ok (by simp), _, _, t, bd, by decide, by decide, ok, rfl⟩,
      ⟨t, bd, ok, rfl⟩⟩, hf, read, cp, step, post, prog0⟩

#print axioms deadPostAdl_step
#print axioms deadPostAdl_claimant
#print axioms nonLosing_anyOi_step
#print axioms solvent_loss_anyOi_step

end Percolator.Verify.TypedWindDownZeroOiDrain

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownZeroOiDrain."
