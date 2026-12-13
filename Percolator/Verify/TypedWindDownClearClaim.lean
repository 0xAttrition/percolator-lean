/- Wind-down drain with slot readback and post-drain claimant accounts. -/
import Percolator.Verify.TypedWindDownLosingComplete
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedWindDownClearClaim

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedMultiMarketOutageExit TypedLiqForwardHelpers Percolator.Core.Kernels.Specs
open TypedWindDownLosingLeg

open TypedWindDownLosingComplete

/-- Post-state of one solvent `ClearDeadLeg`. -/
def NPost (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) (c₂ : Chain)
    (d₂ m₂ : ChainAcct) : Prop :=
  WdEnv E.pid dexKey mktKey c₂ d₂ m₂ ∧ Dex.readBytes d₂.data = Dex.readBytes d.data ∧
  Market.readBytes m₂.data = solventM (Market.readBytes m.data) j.leg ∧
  (∃ f', c₂.accts j.key = some f' ∧ f'.owner = E.pid ∧ f'.data.size = j.acct.data.size ∧
    PortfolioHeader.readBytes f'.data = solventH j.hdr j.leg ∧
    (j.leg.posPnl + winGain j.leg (Market.readBytes m.data) = 0 →
      portfolioLayout.readSlotBytes f'.data j.idx.toNat = Core.Kernels.Specs.zeroLeg) ∧
    (j.leg.posPnl + winGain j.leg (Market.readBytes m.data) ≠ 0 →
      portfolioLayout.readSlotBytes f'.data j.idx.toNat =
        flatLeg { { j.leg with entryK := kSideOf j.leg (Market.readBytes m.data) } with
          posPnl := j.leg.posPnl + winGain j.leg (Market.readBytes m.data) } c.slot
          (Market.readBytes m.data) 0) ∧
    ∀ i, i < 8 → i ≠ j.idx.toNat →
      portfolioLayout.readSlotBytes f'.data i = portfolioLayout.readSlotBytes j.acct.data i) ∧ c₂.slot = c.slot ∧
  ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → c₂.accts k = c.accts k

theorem solventM_fields (M : Market) (L : Leg) :
    (solventM M L).magic = M.magic ∧ (solventM M L).status = M.status ∧ (solventM M L).dex = M.dex := by
  have cw := closeWdM_unchanged_fields (solventPre M L) L.side L.rawBasis
  exact ⟨cw.1, cw.2.1, cw.2.2.2.1⟩

/-- Chain step for `ClearDeadLeg` on one solvent / winning leg with nonzero side OI. -/
theorem solvent_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct} (j : Jb)
    (pre : NPre E dexKey mktKey c d m j) :
    ∃ c₂ d₂ m₂, (StpOp E IxOp.clearDeadLeg c c₂ ∧
      ExactTx E (op17Metas dexKey mktKey j.key) clearDeadIx c c₂) ∧ NPost E dexKey mktKey c d m j c₂ d₂ m₂ := by
  have en := pre.en
  have bd : AgaveTxBounds c (op17Metas dexKey mktKey j.key) [] clearDeadIx :=
    bounds_of_cdb _ _ _ en.cdb (by simp [op17Metas]) (by decide)
  obtain ⟨t, ok, okd, ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rh', rz, rf, sib⟩, fr⟩ :=
    op13_clearDeadLeg_winddown_nonzero_oi c E.pid dexKey mktKey j.key d m j.acct bd pre.distinct en.hd en.hm
      pre.hj ⟨en.od, en.om, pre.own⟩ ⟨en.sd, en.sm, pre.size⟩ ⟨en.dmagic, en.mmagic, pre.magic⟩
      ⟨en.mdex, pre.linked⟩ en.winddown pre.stale j.idx pre.idxLt pre.first pre.target pre.liveOi
      pre.notLosing pre.rawFits pre.legsLeft pre.marginFits pre.lockFits pre.capFits
  have cw := solventM_fields (Market.readBytes m.data) j.leg
  have rm2 : Market.readBytes m'.data = solventM (Market.readBytes m.data) j.leg := rm'
  have e1 : (Market.readBytes m'.data).magic = (Market.readBytes m.data).magic := by
    rw [rm2]
    exact cw.1
  have e2 : (Market.readBytes m'.data).dex = (Market.readBytes m.data).dex := by
    rw [rm2]
    exact cw.2.2
  have e3 : (Market.readBytes m'.data).status = (Market.readBytes m.data).status := by
    rw [rm2]
    exact cw.2.1
  have hcdb' : ChainDataBounded (commitTx c (op17Metas dexKey mktKey j.key) [] t) :=
    cdb_update3 en.cdb en.hd en.hm pre.hj hd' hm' hf' sd' sm' sf' fr
  refine ⟨commitTx c (op17Metas dexKey mktKey j.key) [] t, d', m',
    ⟨⟨agaveStep_of_dispatch_ok bd okd (by simp), op17Metas dexKey mktKey j.key, clearDeadIx, t, bd,
      by decide, by decide, okd, rfl⟩, ⟨t, bd, okd, rfl⟩⟩,
    ⟨hcdb', hd', hm', od', om', sd'.trans en.sd, sm'.trans en.sm, rd' ▸ en.dmagic, e1.trans en.mmagic,
      e2.trans en.mdex, e3.trans en.winddown⟩, rd', rm2, ⟨f', hf', of', sf', rh', rz, rf, sib⟩, rfl, fr⟩


/-- Pure flat-slot readback after a positive-PnL clear. -/
theorem flat_claim_target (L : Leg) (M : Market) (mk : Pubkey) (slot : UInt64)
    (active : L.active ≠ 0) (mid : L.marketId = M.marketId) (key : L.market = mk)
    (positive : 0 < (L.posPnl + winGain L M).toNat) :
    let F := flatLeg { { L with entryK := kSideOf L M } with posPnl := L.posPnl + winGain L M } slot M 0
    F.active ≠ 0 ∧ F.marketId = M.marketId ∧ F.market = mk ∧ F.side = SIDE_FLAT ∧
      F.rawBasis = 0 ∧ 0 < F.posPnl.toNat := ⟨active, mid, key, rfl, rfl, positive⟩

theorem resolvedM_marketId (M : Market) : (resolvedM M).marketId = M.marketId := rfl

/-- Positive-PnL clear readback supplies a claimant on the very same portfolio key.
The zero-PnL branch in `NPost` instead frees the slot and requires no claim. -/
theorem cleared_claimant {E : Pr} {dk mk : Pubkey} {c c₂ : Chain} {d m d₂ m₂ : ChainAcct}
    {j : Jb} (pre : NPre E dk mk c d m j) (post : NPost E dk mk c d m j c₂ d₂ m₂)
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
  refine ⟨f, hf, own, size.trans pre.size, ?_, ?_, pre.idxLt, ?_, ?_, ?_⟩
  · exact (congrArg PortfolioHeader.magic hdr).trans pre.magic
  · exact (congrArg PortfolioHeader.dex hdr).trans pre.linked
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

/-- Raw basis strictly decreases. Rounded OI never increases, including sub-atom reductions. -/
def Progress (M M' : Market) : Prop :=
  M'.rawBasisLong.toNat + M'.rawBasisShort.toNat < M.rawBasisLong.toNat + M.rawBasisShort.toNat ∧
  M'.oiLong.toNat + M'.oiShort.toNat ≤ M.oiLong.toNat + M.oiShort.toNat

theorem solventM_progress {M : Market} {L : Leg} (pos : 0 < L.rawBasis.toNat)
    (fit : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    Progress M (solventM M L) := by
  unfold Progress solventM closeWdM solventPre
  by_cases side : L.side = SIDE_LONG
  · simp only [side, ↓reduceIte] at fit ⊢
    have red := wdOiRed_le M.oiLong M.rawBasisLong L.rawBasis fit
    rw [u64_sub_toNat fit, u64_sub_toNat red]
    omega
  · simp only [side, ↓reduceIte] at fit ⊢
    have red := wdOiRed_le M.oiShort M.rawBasisShort L.rawBasis fit
    rw [u64_sub_toNat fit, u64_sub_toNat red]
    omega

/-- The refreshed account bundle is always rebuilt from the committed portfolio account. -/
def rebuild (c : Chain) (j : Jb) : Jb := { j with acct := (c.accts j.key).getD j.acct }

/-- Numerical settlement bounds for a solvent loss. The clear preconditions are checked on the
actual refreshed accounts, so no pre-refresh header or leg is reused for the close. -/
structure SPre (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) : Prop where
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
  losing : kSideOf j.leg (Market.readBytes m.data) < j.leg.entryK
  solvent : shortfallOf j.leg (Market.readBytes m.data) j.hdr = 0
  pnl : (minU (lossOf j.leg (Market.readBytes m.data)) j.leg.posPnl).toNat ≤
    (Market.readBytes m.data).totalPosPnl.toNat
  locked : (minU ((lossOf j.leg (Market.readBytes m.data) -
    minU (lossOf j.leg (Market.readBytes m.data)) j.leg.posPnl) -
    minU (lossOf j.leg (Market.readBytes m.data) -
      minU (lossOf j.leg (Market.readBytes m.data)) j.leg.posPnl) j.hdr.capital) j.leg.lockedMm).toNat ≤
    j.hdr.totalLockedMm.toNat
  debit : (capDebOf j.leg (Market.readBytes m.data) j.hdr).toNat ≤ (Dex.readBytes d.data).totalCapital.toNat
  insurance : (Market.readBytes m.data).insurance.toNat +
    (capDebOf j.leg (Market.readBytes m.data) j.hdr).toNat < 2 ^ 64
  totalInsurance : (Dex.readBytes d.data).totalInsurance.toNat +
    (capDebOf j.leg (Market.readBytes m.data) j.hdr).toNat < 2 ^ 64
  pool : (Market.readBytes m.data).realizedPool.toNat +
    (capDebOf j.leg (Market.readBytes m.data) j.hdr).toNat < 2 ^ 64
  residual : (Dex.readBytes d.data).totalResidual.toNat +
    (capDebOf j.leg (Market.readBytes m.data) j.hdr).toNat < 2 ^ 64
  fits : SyncFits j.leg (Market.readBytes m.data) j.hdr

/-- Exact decoded settlement readback, including the refreshed slot and every sibling. -/
def SRead (c : Chain) (d m : ChainAcct) (j : Jb) (nM nI : UInt64) (d' m' f' : ChainAcct) : Prop :=
  let M := Market.readBytes m.data
  let H := j.hdr
  let L := j.leg
  let pb := minU (lossOf L M) L.posPnl
  let fd := minU (lossOf L M - pb) H.capital
  let ld := minU (lossOf L M - pb - fd) L.lockedMm
  let H1 := { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
  let L1 := { { { L with entryK := kSideOf L M } with posPnl := L.posPnl - pb } with
    lockedMm := L.lockedMm - ld }
  Dex.readBytes d'.data = waterfallD (Dex.readBytes d.data) M pb 0 (capDebOf L M H) ∧
  Market.readBytes m'.data = waterfallM M pb 0 (capDebOf L M H) ∧
  PortfolioHeader.readBytes f'.data = syncH H1 L1 nM nI ∧
  portfolioLayout.readSlotBytes f'.data j.idx.toNat = syncL L1 M.lastOracleSlot H1 c.slot nM nI ∧
  ∀ i, i < 8 → i ≠ j.idx.toNat →
    portfolioLayout.readSlotBytes f'.data i = portfolioLayout.readSlotBytes j.acct.data i

theorem progress_waterfall_left (M M' : Market) (pb buf debit : UInt64) :
    Progress (waterfallM M pb buf debit) M' ↔ Progress M M' := Iff.rfl

/-- Settlement leaves raw basis and OI unchanged before the clear reduces them. -/
theorem loss_progress {E : Pr} {dk mk : Pubkey} {c c₁ c₂ : Chain} {d m d₁ m₁ f₁ d₂ m₂ : ChainAcct}
    {j : Jb} {nM nI : UInt64} (read : SRead c d m j nM nI d₁ m₁ f₁)
    (np : NPre E dk mk c₁ d₁ m₁ { j with acct := f₁ })
    (post : NPost E dk mk c₁ d₁ m₁ { j with acct := f₁ } c₂ d₂ m₂) :
    Progress (Market.readBytes m.data) (Market.readBytes m₂.data) := by
  have h := solventM_progress (M := Market.readBytes m₁.data)
    (L := ({ j with acct := f₁ } : Jb).leg) np.target.2.2.2.2 np.rawFits
  rw [← post.2.2.1, read.2.1] at h
  exact (progress_waterfall_left (Market.readBytes m.data) (Market.readBytes m₂.data) _ _ _).mp h

/-- A continuation of numerical clear bounds on every possible exact refresh readback. -/
def ClearFits (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) : Prop :=
  ∀ c₁ d₁ m₁ f₁ (nM nI : UInt64), c₁.accts j.key = some f₁ →
    f₁.owner = E.pid → f₁.data.size = j.acct.data.size → c₁.slot = c.slot →
    nM.toNat = newMarginNat j.leg (Market.readBytes m.data) (Market.readBytes m.data).mmBps →
    nI.toNat = newMarginNat j.leg (Market.readBytes m.data) (Market.readBytes m.data).imBps →
    WdEnv E.pid dexKey mktKey c₁ d₁ m₁ → SRead c d m j nM nI d₁ m₁ f₁ →
    NPre E dexKey mktKey c₁ d₁ m₁ { j with acct := f₁ }

/-- Constructive op 10 followed by op 13 for a losing leg with zero shortfall.
The postcondition retains both settlement and final clear slot readback. -/
theorem solvent_loss_clear_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (j : Jb) (pre : SPre E dexKey mktKey c d m j) (clear : ClearFits E dexKey mktKey c d m j) :
    ∃ c₁ c₂ d₁ m₁ f₁ d₂ m₂ nM nI,
      (StpOp E IxOp.refreshLeg c c₁ ∧ ExactTx E (op17Metas dexKey mktKey j.key) refreshSolIx c c₁) ∧
      c₁.accts j.key = some f₁ ∧ SRead c d m j nM nI d₁ m₁ f₁ ∧
      NPre E dexKey mktKey c₁ d₁ m₁ { j with acct := f₁ } ∧
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧ ExactTx E (op17Metas dexKey mktKey j.key) clearDeadIx c₁ c₂) ∧
      NPost E dexKey mktKey c₁ d₁ m₁ { j with acct := f₁ } c₂ d₂ m₂ ∧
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
  obtain ⟨c₂, d₂, m₂, step, post⟩ := solvent_step E { j with acct := f' }
    (clear c₁ d' m' f' nM nI hf ofp sf rfl hnM hnI en' read)
  have cp := clear c₁ d' m' f' nM nI hf ofp sf rfl hnM hnI en' read
  have progress := loss_progress read cp post
  exact ⟨c₁, c₂, d', m', f', d₂, m₂, nM, nI,
    ⟨⟨agaveStep_of_dispatch_ok bd ok (by simp), _, _, t, bd, by decide, by decide, ok, rfl⟩,
      ⟨t, bd, ok, rfl⟩⟩, hf, read, clear c₁ d' m' f' nM nI hf ofp sf rfl hnM hnI en' read, step, post, progress⟩

/-- Three disjoint drain classes. -/
inductive DrainStep where
  | bankrupt (j : Jb) (bs : List Pb) (sols : List RefreshSol) (trailing : List Pubkey)
  | solventLoss (j : Jb)
  | notLosing (j : Jb)

/-- Per-action preconditions, checked against the current chain. -/
def Pre (E : Pr) (dk mk : Pubkey) (c : Chain) (d m : ChainAcct) : DrainStep → Prop
  | .bankrupt j bs sols trailing => LPre E dk mk c d m j bs sols trailing
  | .solventLoss j => SPre E dk mk c d m j ∧ ClearFits E dk mk c d m j
  | .notLosing j => NPre E dk mk c d m j

/-- Slot readback is part of the drain relation, rather than discarded after executing a step. -/
inductive Step (E : Pr) (dk mk : Pubkey) (c : Chain) (d m : ChainAcct) :
    DrainStep → Chain → ChainAcct → ChainAcct → Prop where
  | bankrupt (j bs sols trailing c₁ c₂ d₂ m₂) :
      (StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c₁ ∧
        ExactTxs E ((bs.map fun b => (probeMetas dk b.mkt j.key, probeIx)) ++
          (sols.map fun s => (op17Metas dk s.mkt j.key, refreshSolIx))) c c₁) →
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧ ExactTx E (trailMetas dk mk j.key trailing) clearDeadIx c₁ c₂) →
      LPost E dk mk c d m j bs sols c₂ d₂ m₂ →
      Step E dk mk c d m (.bankrupt j bs sols trailing) c₂ d₂ m₂
  | solventLoss (j c₁ c₂ d₁ m₁ f₁ d₂ m₂ nM nI) :
      (StpOp E IxOp.refreshLeg c c₁ ∧ ExactTx E (op17Metas dk mk j.key) refreshSolIx c c₁) →
      c₁.accts j.key = some f₁ → SRead c d m j nM nI d₁ m₁ f₁ →
      NPre E dk mk c₁ d₁ m₁ { j with acct := f₁ } →
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧ ExactTx E (op17Metas dk mk j.key) clearDeadIx c₁ c₂) →
      NPost E dk mk c₁ d₁ m₁ { j with acct := f₁ } c₂ d₂ m₂ →
      Progress (Market.readBytes m.data) (Market.readBytes m₂.data) →
      Step E dk mk c d m (.solventLoss j) c₂ d₂ m₂
  | notLosing (j c₂ d₂ m₂) :
      (StpOp E IxOp.clearDeadLeg c c₂ ∧ ExactTx E (op17Metas dk mk j.key) clearDeadIx c c₂) →
      NPost E dk mk c d m j c₂ d₂ m₂ → Step E dk mk c d m (.notLosing j) c₂ d₂ m₂

/-- A drain trace retains the decoded slot witnesses at each committed intermediate state. -/
inductive DrainTrace (E : Pr) (dk mk : Pubkey) :
    List DrainStep → Chain → ChainAcct → ChainAcct → Chain → ChainAcct → ChainAcct → Prop where
  | nil (c d m) : DrainTrace E dk mk [] c d m c d m
  | cons {s ss c d m c₁ d₁ m₁ c₂ d₂ m₂} : Step E dk mk c d m s c₁ d₁ m₁ →
      DrainTrace E dk mk ss c₁ d₁ m₁ c₂ d₂ m₂ → DrainTrace E dk mk (s :: ss) c d m c₂ d₂ m₂

/-- Terminal assertions may mention the same portfolios as earlier drain steps. -/
def Plan (E : Pr) (dk mk : Pubkey) (Q : Chain → ChainAcct → ChainAcct → Prop) :
    List DrainStep → Chain → ChainAcct → ChainAcct → Prop
  | [], c, d, m => (Market.readBytes m.data).rawBasisLong = 0 ∧
      (Market.readBytes m.data).rawBasisShort = 0 ∧ (Market.readBytes m.data).activeLegs = 0 ∧ Q c d m
  | s :: ss, c, d, m => Pre E dk mk c d m s ∧
      ∀ c₁ d₁ m₁, Step E dk mk c d m s c₁ d₁ m₁ → Plan E dk mk Q ss c₁ d₁ m₁

theorem step_run (E : Pr) {dk mk : Pubkey} {c : Chain} {d m : ChainAcct} (s : DrainStep)
    (pre : Pre E dk mk c d m s) : ∃ c₂ d₂ m₂, Step E dk mk c d m s c₂ d₂ m₂ := by
  cases s with
  | bankrupt j bs sols trailing =>
    obtain ⟨c₁, c₂, d₂, m₂, a, b, post⟩ := LPre.run pre
    exact ⟨c₂, d₂, m₂, .bankrupt j bs sols trailing c₁ c₂ d₂ m₂ a b post⟩
  | solventLoss j =>
    obtain ⟨c₁, c₂, d₁, m₁, f₁, d₂, m₂, nM, nI, a, hf, read, np, b, post, progress⟩ :=
      solvent_loss_clear_step E j pre.1 pre.2
    exact ⟨c₂, d₂, m₂, .solventLoss j c₁ c₂ d₁ m₁ f₁ d₂ m₂ nM nI a hf read np b post progress⟩
  | notLosing j =>
    obtain ⟨c₂, d₂, m₂, a, post⟩ := solvent_step E j pre
    exact ⟨c₂, d₂, m₂, .notLosing j c₂ d₂ m₂ a post⟩

theorem step_invariant {E : Pr} {dk mk : Pubkey} {c c₂ : Chain} {d m d₂ m₂ : ChainAcct}
    {s : DrainStep} (pre : Pre E dk mk c d m s) (step : Step E dk mk c d m s c₂ d₂ m₂)
    (hr : RawOi (Market.readBytes m.data)) :
    WdEnv E.pid dk mk c₂ d₂ m₂ ∧ RawOi (Market.readBytes m₂.data) := by
  cases step with
  | bankrupt j bs sols trailing c₁ c₂ d₂ m₂ a b post =>
    refine ⟨post.1, ?_⟩
    rw [post.2.2.1]
    exact rawOi_losingClearedM pre.target.2.2.2.2 pre.hPostBounds.2.2.1 hr
  | solventLoss j c₁ c₂ d₁ m₁ f₁ d₂ m₂ nM nI a hf read np b post _ =>
    have hr₁ : RawOi (Market.readBytes m₁.data) := by
      rw [read.2.1]
      exact rawOi_waterfallM _ _ _ hr
    refine ⟨post.1, ?_⟩
    rw [post.2.2.1]
    exact rawOi_solventM np.target.2.2.2.2 np.rawFits hr₁
  | notLosing j c₂ d₂ m₂ a post =>
    refine ⟨post.1, ?_⟩
    rw [post.2.2.1]
    exact rawOi_solventM pre.target.2.2.2.2 pre.rawFits hr

/-- All three classes drain to zero OI, with slot readbacks retained in the trace and terminal assertion. -/
theorem drain_with_slot_readback (E : Pr) {dk mk : Pubkey} {Q : Chain → ChainAcct → ChainAcct → Prop}
    (ds : List DrainStep) {c : Chain} {d m : ChainAcct} (en : WdEnv E.pid dk mk c d m)
    (hr : RawOi (Market.readBytes m.data)) (plan : Plan E dk mk Q ds c d m) :
    ∃ c₁ d₁ m₁, DrainTrace E dk mk ds c d m c₁ d₁ m₁ ∧ WdEnv E.pid dk mk c₁ d₁ m₁ ∧
      (Market.readBytes m₁.data).oiLong = 0 ∧ (Market.readBytes m₁.data).oiShort = 0 ∧
      (Market.readBytes m₁.data).rawBasisLong = 0 ∧ (Market.readBytes m₁.data).rawBasisShort = 0 ∧
      (Market.readBytes m₁.data).activeLegs = 0 ∧ Q c₁ d₁ m₁ := by
  induction ds generalizing c d m with
  | nil => exact ⟨c, d, m, .nil c d m, en, hr.1 plan.1, hr.2 plan.2.1, plan⟩
  | cons s ss ih =>
    obtain ⟨c₁, d₁, m₁, step⟩ := step_run E s plan.1
    have inv := step_invariant plan.1 step hr
    obtain ⟨c₂, d₂, m₂, tr, en₂, rest⟩ := ih inv.1 inv.2 (plan.2 c₁ d₁ m₁ step)
    exact ⟨c₂, d₂, m₂, .cons step tr, en₂, rest⟩

/-- Claimants are reconstructed from the final drain accounts. Zero-PnL freed slots are omitted
from `templates`, since they need no claim. No disjointness from drain keys is required. -/
structure ClaimReady (E : Pr) (dk mk : Pubkey) (templates : List Jb)
    (c : Chain) (d m : ChainAcct) : Prop where
  accounts : ∀ j ∈ templates, ∃ f, c.accts j.key = some f
  distinct : (dk :: mk :: (templates.map (rebuild c)).map Jb.key).Nodup
  claims : ∀ j ∈ templates.map (rebuild c), COk E.pid dk mk (resolvedM (Market.readBytes m.data)) j
  pnl : (Market.readBytes m.data).totalPosPnl ≠ 0
  pool : (Market.readBytes m.data).realizedPool.toNat ≤ (Dex.readBytes d.data).totalResidual.toNat
  cap : (Dex.readBytes d.data).totalCapital.toNat + (Market.readBytes m.data).realizedPool.toNat < 2 ^ 64
  full : ((templates.map (rebuild c)).map (·.leg.posPnl.toNat)).sum =
    (Market.readBytes m.data).totalPosPnl.toNat
  insuranceAuth : (Market.readBytes m.data).insuranceAuth ≠ Pubkey.zero
  bufferAuth : (Market.readBytes m.data).bufferAuth ≠ Pubkey.zero
  insurance : (Market.readBytes m.data).insurance.toNat + (Market.readBytes m.data).realizedPool.toNat < 2 ^ 64
  totalInsurance : (Dex.readBytes d.data).totalInsurance.toNat +
    (Market.readBytes m.data).realizedPool.toNat < 2 ^ 64

/-- Complete same-portfolio composition. The claimant list uses post-drain headers and legs,
including portfolios just cleared by op 13. Equality invokes the final all-claimants dust sweep. -/
theorem winddown_drain_resolve_same_claimants (E : Pr) {dk mk : Pubkey} (ds : List DrainStep)
    (templates : List Jb) {c : Chain} {d m : ChainAcct} (en : WdEnv E.pid dk mk c d m)
    (hr : RawOi (Market.readBytes m.data))
    (plan : Plan E dk mk (ClaimReady E dk mk templates) ds c d m) :
    ∃ c₁ d₁ m₁ c₂ c₃ d₃ m₃,
      DrainTrace E dk mk ds c d m c₁ d₁ m₁ ∧
      (Market.readBytes m₁.data).oiLong = 0 ∧ (Market.readBytes m₁.data).oiShort = 0 ∧
      StpOp E IxOp.resolveMarket c₁ c₂ ∧
      StepsNOp E IxOp.claimResolved (templates.map (rebuild c₁)).length c₂ c₃ ∧
      (∀ j ∈ templates.map (rebuild c₁), ∃ f, c₃.accts j.key = some f ∧
        PortfolioHeader.readBytes f.data =
          { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (resolvedM (Market.readBytes m₁.data))) }) ∧
      Env E.pid dk mk (Market.readBytes m₃.data) c₃ d₃ m₃ ∧
      Done (resolvedM (Market.readBytes m₁.data)) (Dex.readBytes d₁.data)
        ((templates.map (rebuild c₁)).map (Jb.pay (resolvedM (Market.readBytes m₁.data)))).sum
        (Market.readBytes m₃.data) (Dex.readBytes d₃.data) := by
  obtain ⟨c₁, d₁, m₁, tr, en₁, ol, os, rl, rs, al, ready⟩ :=
    drain_with_slot_readback E ds en hr plan
  let cs := templates.map (rebuild c₁)
  let R := resolvedM (Market.readBytes m₁.data)
  have nd := ready.distinct
  have ne : dk ≠ mk := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self ..)
  have hk : ∀ j ∈ cs, j.key ≠ dk ∧ j.key ≠ mk := by
    intro j hj
    have mem := List.mem_map_of_mem (f := Jb.key) hj
    exact ⟨fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ (h ▸ mem)),
      fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (h ▸ mem)⟩
  have hj : ∀ j ∈ cs, c₁.accts j.key = some j.acct := by
    intro j hj
    obtain ⟨j₀, hj₀, rfl⟩ := List.mem_map.mp hj
    obtain ⟨f, hf⟩ := ready.accounts j₀ hj₀
    simp [rebuild, hf]
  obtain ⟨c₂, d₂, m₂, resolve, en₂, rd, rm, fr⟩ :=
    resolve_step E en₁.toEnv ne en₁.winddown en₁.mdex ol os rl rs al ready.pnl
  have den : R.resolvedDen ≠ 0 := ready.pnl
  have denPos : 0 < R.resolvedDen.toNat :=
    Nat.pos_of_ne_zero fun h => den (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
  have payBound : (cs.map (Jb.pay R)).sum ≤ R.resolvedNum.toNat := by
    have h := TypedSequentialShortfall.map_div_sum_le (cs.map (·.leg.posPnl.toNat)) R.resolvedNum.toNat _ denPos
    rw [List.map_map] at h
    have full : (cs.map (·.leg.posPnl.toNat)).sum = R.resolvedDen.toNat := ready.full
    rw [full, Nat.mul_div_cancel_left _ denPos] at h
    exact h
  obtain ⟨c₃, d₃, m₃, claims, en₃, paid, -, -, done⟩ :=
    TypedWindDownMulti.claims_all E (M1 := R) (D1 := Dex.readBytes d₂.data) rfl en₁.mdex den rfl
      (UInt64.le_iff_toNat_le.mp (Std.min_le_left ..)) (rd ▸ ready.pool) (rd ▸ ready.cap) cs
      (env_self en₂) nd
      (fun j hj' => ⟨(fr _ (hk j hj').1 (hk j hj').2).trans (hj j hj'), ready.claims j hj'⟩)
      (cur_init rm rfl) payBound (Nat.le_of_eq ready.full)
      (fun _ => ⟨ready.insuranceAuth, ready.bufferAuth, ready.insurance, rd ▸ ready.totalInsurance⟩)
  refine ⟨c₁, d₁, m₁, c₂, c₃, d₃, m₃, tr, ol, os, resolve, claims, paid, en₃, ?_⟩
  have final := done ready.full
  rwa [rd] at final

#print axioms solvent_loss_clear_step
#print axioms drain_with_slot_readback
#print axioms winddown_drain_resolve_same_claimants

end Percolator.Verify.TypedWindDownClearClaim

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownClearClaim."
