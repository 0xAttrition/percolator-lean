/-
  Percolator.Verify.PureTradeCore — standalone pure-Lean record model of `Program.tradeCore`,
  `tradeNettedCore` (mode 4), `handleTrade` (Op 11) and `handleTradeWithMatcher` (Op 23), with
  machine-checked preservation of: bucket conservation, per-market PnL solvency, OI balance and
  exact per-portfolio margin sums. Imports nothing; every name lives in
  `Percolator.Verify.PureTradeCore`.

  Modelling conventions (each `none` = a failed `require` / checked u64 op in `Program.lean`):
  * `Nat` arithmetic (u64 overflow guards are reverts and are not modelled);
  * leg slot = market id (`Env.j < 8`), so "find/alloc leg slot" is the identity (≤ 8 markets);
  * the callers' `invalidSide` pre-checks are folded into `creditLeg`; `freeLeg` additionally requires
    `cachedMm = cachedIm = 0` (always true right after `syncLeg` on a flat leg);
  * `Env.cur` is the current slot; freshness of a non-flat leg is `lastRefresh = cur`;
  * `bankruptMark`, `cum*` counters, `activeLegs`, `postOracle` and the per-leg market-freshness
    re-derivation are not modelled (they never feed the four invariants).

  Hypotheses. `Core` (bucket conservation, OI balance, exact margin sums) is preserved by every trade
  with NO side hypothesis — including trades that realise a K-delta (`settleK` gain/loss branches,
  modelled faithfully). `mktPnlSolvent` additionally needs `Inv`, i.e. for ALL 8 legs of both portfolios
  * `Settled`: flat or `entryK = kSide` (trades never move `kSide`; `creditLeg` sets `entryK := kSide`),
  * `frontCap`: `insFronted·10⁴ ≤ (insurance+insFronted)·maxFrontBps` and `maxFrontBps ≤ 5000`.
  Both are necessary. Gain branch: `creditSatGain` raises `totalPosPnl` only, so T=1,R=F=0 breaks
  `T ≤ R+F`. Loss branch: `creditMarketFromLoser` repays `insFronted` first, so R+F moves by
  `capDeb − 2·repay` (T=10,R=0,F=10, loser pays 4 ⇒ 10 ≤ 6). `Program` accepts `maxFrontBps ≤ 10000`, but
  `insFronted ≤ insurance` survives fronting only for `maxFrontBps ≤ 5000`.

  IM enforcement theorems carry no invariant hypothesis at all.
-/

namespace Percolator.Verify.PureTradeCore

abbrev POS : Nat := 1000000
abbrev ADL1 : Nat := 1000000000
abbrev BPS : Nat := 10000
abbrev KSC : Nat := 10000
abbrev MAXRAW : Nat := 10000000000000000
abbrev MAXNOT : Nat := 100000000000000000
abbrev MAXPRICE : Nat := 1000000000000

/-! ### Records -/

structure PureDex where
  vault : Nat
  totalCapital : Nat
  totalInsurance : Nat
  totalResidual : Nat
  totalRewards : Nat
  totalBuffer : Nat

structure PureMarket where
  status : Nat
  lastOracleSlot : Nat
  maxStaleness : Nat
  markPrice : Nat
  imBps : Nat
  mmBps : Nat
  minMm : Nat
  tradeFeeBps : Nat
  maxOi : Nat
  maxFrontBps : Nat
  oiLong : Nat
  oiShort : Nat
  rawBasisLong : Nat
  rawBasisShort : Nat
  adlLong : Nat
  adlShort : Nat
  kLong : Nat
  kShort : Nat
  totalPosPnl : Nat
  realizedPool : Nat
  insurance : Nat
  insFronted : Nat
  rewardAccrued : Nat

structure PurePflHdr where
  capital : Nat
  totalLockedMm : Nat
  totalMm : Nat
  totalIm : Nat

/-- `side`: 0 flat, 1 long, 2 short. -/
structure PureLeg where
  side : Nat
  rawBasis : Nat
  entryK : Nat
  posPnl : Nat
  cachedMm : Nat
  cachedIm : Nat
  lockedMm : Nat
  lastRefresh : Nat

structure PurePortfolio where
  hdr : PurePflHdr
  legs : Nat → PureLeg

/-- Two portfolios (`pa`, `pb`) share one dex and 8 markets (`mkts i`, market id = leg slot `i`). -/
structure World where
  dex : PureDex
  mkts : Nat → PureMarket
  pa : PurePortfolio
  pb : PurePortfolio

structure Env where
  j : Nat
  cur : Nat

def upd {α : Type} (l : Nat → α) (j : Nat) (x : α) : Nat → α := fun i => if i = j then x else l i

def sumR (f : PureLeg → Nat) (l : Nat → PureLeg) : Nat → Nat
  | 0 => 0
  | n + 1 => sumR f l n + f (l n)

/-! ### Invariants -/

def bucketConserved (d : PureDex) : Prop :=
  d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer = d.vault

def mktPnlSolvent (m : PureMarket) : Prop :=
  m.totalPosPnl ≤ m.realizedPool + m.insFronted ∧ m.insFronted ≤ m.insurance

def oiBalanced (m : PureMarket) : Prop := m.oiLong = m.oiShort

def pflMmExact (p : PurePortfolio) : Prop :=
  p.hdr.totalLockedMm = sumR (fun l => l.lockedMm) p.legs 8 ∧
  p.hdr.totalMm = sumR (fun l => l.cachedMm) p.legs 8 ∧
  p.hdr.totalIm = sumR (fun l => l.cachedIm) p.legs 8

/-- Insurance-fronting origination cap `F·10⁴ ≤ (I+F)·maxFrontBps` with `maxFrontBps ≤ 5000`
    (`Program` allows up to 10000; above 5000 `insFronted ≤ insurance` is not preserved). -/
def frontCap (m : PureMarket) : Prop :=
  m.insFronted * BPS ≤ (m.insurance + m.insFronted) * m.maxFrontBps ∧ m.maxFrontBps ≤ 5000

def MktInv (m : PureMarket) : Prop :=
  m.totalPosPnl ≤ m.realizedPool + m.insFronted ∧ frontCap m ∧ oiBalanced m

def kOf (m : PureMarket) (side : Nat) : Nat := if side = 1 then m.kLong else m.kShort
def adlOf (m : PureMarket) (side : Nat) : Nat := if side = 1 then m.adlLong else m.adlShort

/-- A leg is K-settled: flat, or `entryK` equals the market's `kSide` (so `settleAndRefreshLeg`'s
    gain/loss branches are dead). Trades never move `kSide`. -/
def Settled (m : PureMarket) (l : PureLeg) : Prop := l.side = 0 ∨ l.entryK = kOf m l.side

structure Inv (w : World) : Prop where
  bucket : bucketConserved w.dex
  mkt : ∀ i, i < 8 → MktInv (w.mkts i)
  setA : ∀ i, i < 8 → Settled (w.mkts i) (w.pa.legs i)
  setB : ∀ i, i < 8 → Settled (w.mkts i) (w.pb.legs i)
  mmA : pflMmExact w.pa
  mmB : pflMmExact w.pb

/-! ### Arithmetic kernels (exact Program formulas, `Nat`) -/

def cdiv (a d : Nat) : Nat := (a + d - 1) / d
def mulDivCeil (a b d : Nat) : Nat := cdiv (a * b) d
def marginReq (eff mark bps : Nat) : Nat :=
  if eff = 0 then 0 else mulDivCeil (mulDivCeil eff mark POS) bps BPS
def marginFloor (eff mark bps fl : Nat) : Nat :=
  if eff = 0 then 0 else if marginReq eff mark bps < fl then fl else marginReq eff mark bps
def deriveAdl (oi raw : Nat) : Nat := if raw = 0 ∨ raw ≤ oi then ADL1 else ADL1 * oi / raw
def postAdlRawAdd (qty oi raw : Nat) : Option Nat :=
  if raw = 0 then some qty
  else if oi = 0 then none
  else if oi = raw then some qty
  else if oi < raw then some (if qty * raw / oi < qty then qty else qty * raw / oi) else none
def proportionalRawRed (qty rLeg rSide oi : Nat) : Nat :=
  if oi = 0 ∨ rSide = 0 then rLeg
  else if oi = rSide then min qty rLeg
  else min (if mulDivCeil qty rSide oi = 0 then 1 else mulDivCeil qty rSide oi) rLeg
def sideCapAndRed (oi rMkt rLeg qty : Nat) : Option Nat :=
  if qty ≤ oi ∧ 0 < rLeg ∧ 0 < rMkt then
    let cap := if oi = rMkt then min rLeg oi else min (rLeg * oi / rMkt) oi
    if qty ≤ cap then
      let red := if qty = cap then rLeg else proportionalRawRed qty rLeg rMkt oi
      if 0 < red ∧ red ≤ rLeg ∧ red ≤ rMkt then some red else none
    else none
  else none
def legEff (m : PureMarket) (l : PureLeg) : Nat :=
  if l.side = 0 ∨ l.rawBasis = 0 then 0 else l.rawBasis * adlOf m l.side / ADL1
abbrev oracleFresh (m : PureMarket) (cur : Nat) : Prop :=
  (if m.lastOracleSlot ≤ cur then cur - m.lastOracleSlot else 0) ≤ m.maxStaleness

def imOk (cur : Nat) (p : PurePortfolio) : Bool :=
  (List.range 8).all (fun i =>
    (p.legs i).side == 0 || ((p.legs i).lastRefresh == cur && decide ((p.legs i).cachedMm ≤ (p.legs i).lockedMm)))
  && decide (p.hdr.totalIm ≤ p.hdr.capital + p.hdr.totalLockedMm)

/-! ### World accessors -/

def World.pfl (w : World) (b : Bool) : PurePortfolio := if b then w.pa else w.pb
def World.setPfl (w : World) (b : Bool) (p : PurePortfolio) : World :=
  if b then { w with pa := p } else { w with pb := p }
def World.leg (w : World) (e : Env) (b : Bool) : PureLeg := (w.pfl b).legs e.j
def World.put (w : World) (e : Env) (b : Bool) (h : PurePflHdr) (x : PureLeg) : World :=
  w.setPfl b ⟨h, upd (w.pfl b).legs e.j x⟩
def World.setMkt (w : World) (e : Env) (m : PureMarket) : World := { w with mkts := upd w.mkts e.j m }
def World.setDex (w : World) (d : PureDex) : World := { w with dex := d }
def World.setCap (w : World) (b : Bool) (c : Nat) : World :=
  w.setPfl b ⟨{ (w.pfl b).hdr with capital := c }, (w.pfl b).legs⟩
def swapW (w : World) : World := { w with pa := w.pb, pb := w.pa }

abbrev St := World → Option World
def kc (f g : St) : St := fun w => f w >>= g
infixr:55 " ⟫ " => kc
def withVal {α : Type} (v : World → Option α) (g : α → St) : St := fun w => (v w).bind (fun r => g r w)
def viaSwap (f : St) : St := fun w => (f (swapW w)).map swapW
def guardW (c : World → Prop) [∀ w, Decidable (c w)] (f : St) : St := fun w => if c w then f w else none

/-! ### Stages (one per Program helper) -/

def newMmOf (m : PureMarket) (l : PureLeg) : Nat :=
  if (l.side ≠ 0 ∧ 0 < l.rawBasis) ∧ marginFloor (legEff m l) m.markPrice m.mmBps m.minMm < m.minMm
  then m.minMm else marginFloor (legEff m l) m.markPrice m.mmBps m.minMm
def newImOf (m : PureMarket) (l : PureLeg) : Nat :=
  if (l.side ≠ 0 ∧ 0 < l.rawBasis) ∧ marginFloor (legEff m l) m.markPrice m.imBps m.minMm < m.minMm
  then m.minMm else marginFloor (legEff m l) m.markPrice m.imBps m.minMm

/-- `syncLegMargins`: refresh cachedMm/Im, exact `totalMm/totalIm`, rebalance this leg's `lockedMm`. -/
def syncLeg (e : Env) (b : Bool) (w : World) : Option World :=
  let m := w.mkts e.j
  let l := w.leg e b
  let h := (w.pfl b).hdr
  let totMm := (if l.cachedMm ≤ h.totalMm then h.totalMm - l.cachedMm else 0) + newMmOf m l
  let totIm := (if l.cachedIm ≤ h.totalIm then h.totalIm - l.cachedIm else 0) + newImOf m l
  let l1 : PureLeg := { l with cachedMm := newMmOf m l, cachedIm := newImOf m l, lastRefresh := e.cur }
  if newMmOf m l < l.lockedMm then
    if l.lockedMm - newMmOf m l ≤ h.totalLockedMm then
      some (w.put e b { capital := h.capital + (l.lockedMm - newMmOf m l),
                        totalLockedMm := h.totalLockedMm - (l.lockedMm - newMmOf m l),
                        totalMm := totMm, totalIm := totIm } { l1 with lockedMm := newMmOf m l })
    else none
  else
    let top := min (newMmOf m l - l.lockedMm) h.capital
    some (w.put e b { capital := h.capital - top, totalLockedMm := h.totalLockedMm + top,
                      totalMm := totMm, totalIm := totIm } { l1 with lockedMm := l.lockedMm + top })

structure LossSplit where
  burn : Nat
  freeDeb : Nat
  lockDeb : Nat
  short : Nat

/-- `settleFirewallLoss` waterfall: `posPnl`, then `freeCapital`, then this leg's `lockedMm`. -/
def lossSplit (loss pnl cap lock : Nat) : LossSplit :=
  ⟨min loss pnl, min (loss - min loss pnl) cap, min (loss - min loss pnl - min (loss - min loss pnl) cap) lock,
   loss - min loss pnl - min (loss - min loss pnl) cap -
     min (loss - min loss pnl - min (loss - min loss pnl) cap) lock⟩

/-- `settleFirewallLoss` + `creditMarketFromLoser` with `allowBankrupt = false` (shortfall reverts). -/
def settleLoss (e : Env) (b : Bool) (kS loss : Nat) (w : World) : Option World :=
  let m := w.mkts e.j
  let l := w.leg e b
  let h := (w.pfl b).hdr
  let d := w.dex
  let s := lossSplit loss l.posPnl h.capital l.lockedMm
  let capDeb := s.freeDeb + s.lockDeb
  let repay := min capDeb m.insFronted
  if 0 < s.short then none
  else if s.burn ≤ m.totalPosPnl ∧ s.lockDeb ≤ h.totalLockedMm ∧ capDeb ≤ d.totalCapital then
    some (((w.put e b { h with capital := h.capital - s.freeDeb, totalLockedMm := h.totalLockedMm - s.lockDeb }
          { l with entryK := kS, posPnl := l.posPnl - s.burn, lockedMm := l.lockedMm - s.lockDeb }).setMkt e
      { m with totalPosPnl := m.totalPosPnl - s.burn, insFronted := m.insFronted - repay,
               insurance := m.insurance + repay, realizedPool := m.realizedPool + (capDeb - repay) }).setDex
      { d with totalCapital := d.totalCapital - capDeb, totalInsurance := d.totalInsurance + repay,
               totalResidual := d.totalResidual + (capDeb - repay) })
  else none

/-- K-delta branch of `settleAndRefreshLeg` (`creditSatGain` / loss). Dead under `Settled`. -/
def settleK (e : Env) (b : Bool) (w : World) : Option World :=
  let m := w.mkts e.j
  let l := w.leg e b
  let h := (w.pfl b).hdr
  let d := w.dex
  if l.side = 0 ∨ l.rawBasis = 0 then some w
  else
    let kS := kOf m l.side
    if l.entryK < kS then
      let gain := l.rawBasis * (kS - l.entryK) / (POS * KSC)
      some (((w.put e b h { l with entryK := kS, posPnl := l.posPnl + gain }).setMkt e
        { m with totalPosPnl := m.totalPosPnl + gain }).setDex d)
    else if kS < l.entryK then settleLoss e b kS (mulDivCeil l.rawBasis (l.entryK - kS) (POS * KSC)) w
    else some w

/-- Winner payout `posPnl → capital`: `fromR` from `R_m`, `fromIns` fronted from `I_m`. -/
def payWinner (e : Env) (b : Bool) (pp fromR fromIns : Nat) (w : World) : World :=
  let m := w.mkts e.j
  let l := w.leg e b
  let h := (w.pfl b).hdr
  let d := w.dex
  (((w.put e b { h with capital := h.capital + pp } { l with posPnl := 0 }).setMkt e
    { m with realizedPool := m.realizedPool - fromR, insurance := m.insurance - fromIns,
             insFronted := m.insFronted + fromIns, totalPosPnl := m.totalPosPnl - pp }).setDex
    { d with totalCapital := d.totalCapital + pp, totalResidual := d.totalResidual - fromR,
             totalInsurance := d.totalInsurance - fromIns })

/-- `realizeWinnerPnl` / `realizeFrontedPnl`. -/
def realizeLeg (e : Env) (b : Bool) (w : World) : Option World :=
  let m := w.mkts e.j
  let pp := (w.leg e b).posPnl
  let d := w.dex
  if pp = 0 ∨ m.status ≠ 0 then some w
  else if m.totalPosPnl ≤ m.realizedPool ∧ 0 < m.totalPosPnl then
    if pp ≤ m.realizedPool ∧ pp ≤ m.totalPosPnl ∧ pp ≤ d.totalResidual then
      some (payWinner e b pp pp 0 w) else none
  else if 0 < m.maxFrontBps ∧ 0 < m.totalPosPnl then
    let nav := m.insurance + m.insFronted
    let capIns := if m.maxFrontBps = BPS then nav else nav * m.maxFrontBps / BPS
    let availIns := if m.insFronted < capIns then min (capIns - m.insFronted) m.insurance else 0
    if m.totalPosPnl ≤ m.realizedPool + availIns ∧ pp ≤ m.totalPosPnl then
      if min pp m.realizedPool ≤ d.totalResidual ∧ pp - min pp m.realizedPool ≤ m.insurance ∧
         pp - min pp m.realizedPool ≤ d.totalInsurance then
        some (payWinner e b pp (min pp m.realizedPool) (pp - min pp m.realizedPool) w)
      else none
    else some w
  else some w

/-- `settleAndRefreshLeg` (`allowBankrupt = false`). -/
def settleLeg (e : Env) (b : Bool) : St := settleK e b ⟫ realizeLeg e b ⟫ syncLeg e b

/-- Capital transfer of `sp` from `payer` to the other portfolio (`applyExecSpread`'s tail). -/
def xferCap (payer : Bool) (sp : Nat) (w : World) : Option World :=
  if sp = 0 then some w
  else if sp ≤ (w.pfl payer).hdr.capital then
    some ((w.setCap payer ((w.pfl payer).hdr.capital - sp)).setCap (!payer)
      ((w.pfl (!payer)).hdr.capital + sp))
  else none

/-- `applyExecSpread`: `a`'s portfolio is the "first" arg (pays when `px > mark`). -/
def applySpread (e : Env) (a clamp : Bool) (qty px : Nat) (w : World) : Option World :=
  let m := w.mkts e.j
  let diff := if m.markPrice < px then px - m.markPrice else m.markPrice - px
  if px = 0 ∨ px = m.markPrice then some w
  else if clamp = true ∧ ¬ (diff ≤ m.markPrice * (m.imBps - m.mmBps) / BPS) then none
  else xferCap (if m.markPrice < px then a else !a) (mulDivCeil qty diff POS) w

/-- `Program`'s `computeMarginReq qty markP tradeFeeBps`, charged `fee` to `b`, routed to rewards. -/
def chargeFee (e : Env) (b : Bool) (qty : Nat) (w : World) : Option World :=
  let m := w.mkts e.j
  let h := (w.pfl b).hdr
  let fee := marginReq qty m.markPrice m.tradeFeeBps
  if fee = 0 then some w
  else if fee ≤ h.capital ∧ fee ≤ w.dex.totalCapital then
    some (((w.put e b { h with capital := h.capital - fee } (w.leg e b)).setMkt e
      { m with rewardAccrued := m.rewardAccrued + fee }).setDex
      { w.dex with totalCapital := w.dex.totalCapital - fee, totalRewards := w.dex.totalRewards + fee })
  else none

/-- `creditLegRaw` (the `invalidSide` pre-checks of the callers are folded in). -/
def creditLeg (e : Env) (b : Bool) (side raw : Nat) (w : World) : Option World :=
  let m := w.mkts e.j
  let l := w.leg e b
  if l.side = 0 ∨ l.side = side then
    let l1 : PureLeg := if l.side = 0 then { l with side := side, entryK := kOf m side } else l
    (fun w1 => syncLeg e b w1)
      (w.put e b (w.pfl b).hdr { l1 with rawBasis := l1.rawBasis + raw })
  else none

/-- `debitLegRaw`. -/
def debitLeg (e : Env) (b : Bool) (raw : Nat) (w : World) : Option World :=
  let l := w.leg e b
  if raw ≤ l.rawBasis then
    syncLeg e b (w.put e b (w.pfl b).hdr
      { l with rawBasis := l.rawBasis - raw, side := if l.rawBasis - raw = 0 then 0 else l.side })
  else none

/-- `freeLegIfEmpty` (zeroing only when the cached margins are already `0`, as after `syncLegMargins`). -/
def freeLeg (e : Env) (b : Bool) (w : World) : Option World :=
  let l := w.leg e b
  if l.side = 0 ∧ l.rawBasis = 0 ∧ l.posPnl = 0 ∧ l.lockedMm = 0 ∧ l.cachedMm = 0 ∧ l.cachedIm = 0 then
    some (w.put e b (w.pfl b).hdr ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
  else some w

def requireIm (e : Env) (b : Bool) (w : World) : Option World :=
  if imOk e.cur (w.pfl b) = true then some w else none

/-- Mode 0 market update (`oi`, `rawBasis`, derived ADL) with all `oiLimitExceeded`/`invalidParams` guards. -/
def openMkt (e : Env) (qty aL aS : Nat) (w : World) : Option World :=
  let m := w.mkts e.j
  let oiL := m.oiLong + qty
  let oiS := m.oiShort + qty
  let rL := m.rawBasisLong + aL
  let rS := m.rawBasisShort + aS
  let adlL := deriveAdl oiL rL
  let adlS := deriveAdl oiS rS
  if oiL ≤ m.maxOi ∧ oiS ≤ m.maxOi ∧ mulDivCeil (max oiL oiS) m.markPrice POS ≤ MAXNOT ∧
     rL ≤ MAXRAW ∧ rS ≤ MAXRAW ∧ oiL ≤ rL ∧ oiS ≤ rS ∧
     0 < ((w.leg e true).rawBasis + aL) * adlL / ADL1 ∧ 0 < ((w.leg e false).rawBasis + aS) * adlS / ADL1 then
    some (w.setMkt e { m with oiLong := oiL, oiShort := oiS, rawBasisLong := rL, rawBasisShort := rS,
                              adlLong := adlL, adlShort := adlS })
  else none

/-- `bilateralReduceCore` market half (`requirePosRemEff = true`). -/
def reduceMkt (e : Env) (qty redL redS : Nat) (w : World) : Option World :=
  let m := w.mkts e.j
  let oiL := m.oiLong - qty
  let oiS := m.oiShort - qty
  let rL := m.rawBasisLong - redL
  let rS := m.rawBasisShort - redS
  let adlL := deriveAdl oiL rL
  let adlS := deriveAdl oiS rS
  let lL := (w.leg e true).rawBasis
  let lS := (w.leg e false).rawBasis
  if qty ≤ m.oiLong ∧ qty ≤ m.oiShort ∧ 0 < redL ∧ 0 < redS ∧ redL ≤ m.rawBasisLong ∧
     redS ≤ m.rawBasisShort ∧ redL ≤ lL ∧ redS ≤ lS ∧ oiL ≤ rL ∧ oiS ≤ rS ∧
     (0 < lL - redL → 0 < (lL - redL) * adlL / ADL1) ∧ (0 < lS - redS → 0 < (lS - redS) * adlS / ADL1) then
    some (w.setMkt e { m with oiLong := oiL, oiShort := oiS, rawBasisLong := rL, rawBasisShort := rS,
                              adlLong := adlL, adlShort := adlS })
  else none

/-! ### `tradeCore` -/

def tcOpenBody (e : Env) (qty px : Nat) : St :=
  settleLeg e true ⟫ settleLeg e false ⟫ applySpread e true true qty px ⟫
    withVal (fun w => do
        let m := w.mkts e.j
        let aL ← postAdlRawAdd qty m.oiLong m.rawBasisLong
        let aS ← postAdlRawAdd qty m.oiShort m.rawBasisShort
        pure (aL, aS))
      (fun r => openMkt e qty r.1 r.2 ⟫ chargeFee e true qty ⟫ chargeFee e false qty ⟫
        creditLeg e true 1 r.1 ⟫ creditLeg e false 2 r.2 ⟫ requireIm e true ⟫ requireIm e false)

def tcOpen (e : Env) (qty px : Nat) : St :=
  guardW (fun w => (w.mkts e.j).status = 0 ∧ oracleFresh (w.mkts e.j) e.cur) (tcOpenBody e qty px)

/-- Mode 1 spread-payer IM check (only when `execPrice ∉ {0, markP}`). -/
def imAfterClose (e : Env) (px : Nat) (w : World) : Option World :=
  let mark := (w.mkts e.j).markPrice
  if px ≠ 0 ∧ px ≠ mark then (if mark < px then requireIm e false w else requireIm e true w) else some w

def tcCloseBody (e : Env) (qty px : Nat) (aw : Bool) : St :=
  settleLeg e true ⟫ settleLeg e false ⟫
    withVal (fun w => do
        let m := w.mkts e.j
        let rL ← sideCapAndRed m.oiLong m.rawBasisLong (w.leg e true).rawBasis qty
        let rS ← sideCapAndRed m.oiShort m.rawBasisShort (w.leg e false).rawBasis qty
        pure (rL, rS))
      (fun r => reduceMkt e qty r.1 r.2 ⟫ debitLeg e true r.1 ⟫ debitLeg e false r.2 ⟫
        applySpread e false (!aw) qty px ⟫ imAfterClose e px ⟫ freeLeg e true ⟫ freeLeg e false)

def tcClose (e : Env) (qty px : Nat) (aw : Bool) : St :=
  guardW (fun w => ((w.mkts e.j).status = 0 ∨ (w.mkts e.j).status = 1) ∧
    (w.leg e true).side = 1 ∧ (w.leg e false).side = 2) (tcCloseBody e qty px aw)

/-- Mode 2 (Long→Long) / mode 3 (Short→Short) hand-off, seller `pa` → buyer `pb`. -/
def sellerCheck (e : Env) (mode px : Nat) (w : World) : Option World :=
  let mark := (w.mkts e.j).markPrice
  if px ≠ 0 ∧ px ≠ mark ∧ ((mode = 2 ∧ px < mark) ∨ (mode = 3 ∧ mark < px)) then requireIm e true w
  else some w

def tcHandBody (e : Env) (mode qty px : Nat) : St :=
  settleLeg e true ⟫ settleLeg e false ⟫
    withVal (fun w =>
        let m := w.mkts e.j
        if mode = 2 then sideCapAndRed m.oiLong m.rawBasisLong (w.leg e true).rawBasis qty
        else sideCapAndRed m.oiShort m.rawBasisShort (w.leg e true).rawBasis qty)
      (fun x => guardW (fun w =>
          0 < (w.leg e true).rawBasis - x →
            0 < ((w.leg e true).rawBasis - x) * adlOf (w.mkts e.j) (if mode = 2 then 1 else 2) / ADL1)
        (debitLeg e true x ⟫ applySpread e (mode = 3) true qty px ⟫ chargeFee e false qty ⟫
          creditLeg e false (if mode = 2 then 1 else 2) x ⟫ requireIm e false ⟫ sellerCheck e mode px ⟫
          freeLeg e true))

def tcHand (e : Env) (mode qty px : Nat) : St :=
  guardW (fun w =>
    let m := w.mkts e.j
    (m.status = 0 ∨ m.status = 1) ∧ (m.status = 0 → oracleFresh m e.cur) ∧
    0 < (if mode = 2 then m.oiLong else m.oiShort) ∧ qty ≤ (if mode = 2 then m.oiLong else m.oiShort) ∧
    (w.leg e true).side = (if mode = 2 then 1 else 2)) (tcHandBody e mode qty px)

def pureTradeCore (e : Env) (mode qty px : Nat) (aw : Bool) (w : World) : Option World :=
  if qty = 0 ∨ ¬ e.j < 8 then none
  else if mode = 0 then tcOpen e qty px w
  else if mode = 1 then tcClose e qty px aw w
  else if mode = 2 ∨ mode = 3 then tcHand e mode qty px w
  else none

/-! ### Mode 4 (`tradeNettedCore`): `pa` = buyer, `pb` = seller -/

def legCloseCap (m : PureMarket) (l : PureLeg) (tgt : Nat) : Nat :=
  let oi := if tgt = 1 then m.oiLong else m.oiShort
  let raw := if tgt = 1 then m.rawBasisLong else m.rawBasisShort
  if l.side ≠ tgt ∨ l.rawBasis = 0 ∨ oi = 0 ∨ raw = 0 then 0
  else if oi = raw then min l.rawBasis oi else min (l.rawBasis * oi / raw) oi

/-- Hand-off sub-step selected after the close: `(mode, qty)`; `(0,0)` if none. -/
def hoPlan (e : Env) (rem1 : Nat) (w : World) : Nat × Nat :=
  let m := w.mkts e.j
  let remS := legCloseCap m (w.leg e false) 1
  let remB := legCloseCap m (w.leg e true) 2
  if 0 < remS then (2, min rem1 remS) else if 0 < remB then (3, min rem1 remB) else (0, 0)

/-- Returns the world and which of (`pa`, `pb`) were IM-checked by the last opening sub-call. -/
def pureTradeNettedCore (e : Env) (qty px : Nat) (aw : Bool) (w : World) : Option (World × Bool × Bool) :=
  if qty = 0 ∨ ¬ e.j < 8 then none
  else
    let m := w.mkts e.j
    let cBoth := min qty (min (legCloseCap m (w.leg e true) 2) (legCloseCap m (w.leg e false) 1))
    match (if 0 < cBoth then viaSwap (pureTradeCore e 1 cBoth px aw) w else some w) with
    | none => none
    | some w1 =>
      let rem1 := qty - cBoth
      let plan := if 0 < rem1 then hoPlan e rem1 w1 else (0, 0)
      match (if plan.1 = 2 then viaSwap (pureTradeCore e 2 plan.2 px aw) w1
             else if plan.1 = 3 then pureTradeCore e 3 plan.2 px aw w1 else some w1) with
      | none => none
      | some w2 =>
        if 0 < rem1 - plan.2 then
          (pureTradeCore e 0 (rem1 - plan.2) px aw w2).map (fun w3 => (w3, true, true))
        else some (w2, decide (plan.1 = 2), decide (plan.1 = 3))

/-! ### Op 11 (`handleTrade`): `pa` = pflL, `pb` = pflS -/

def pureOp11Trade (e : Env) (mode qty px : Nat) (w : World) : Option World :=
  if px ≤ MAXPRICE then
    if mode = 4 then (pureTradeNettedCore e qty px true w).map (·.1)
    else pureTradeCore e mode qty px true w
  else none

/-! ### Op 23 (`handleTradeWithMatcher`): `pa` = taker, `pb` = LP -/

structure MatchLeg where
  mode : Nat
  takerIsLong : Bool
  maxQty : Nat
  limitPrice : Nat
  j : Nat
  execPrice : Nat
  fillQty : Nat

/-- One leg; also returns which of (taker, lp) were IM-checked by the executed trade. -/
def pureOp23MatcherStep (cur : Nat) (w : World) (o : MatchLeg) : Option (World × Bool × Bool) :=
  let buying := (o.mode ≠ 1 ∧ o.takerIsLong = true) ∨ (o.mode = 1 ∧ o.takerIsLong = false)
  if (o.mode = 0 ∨ o.mode = 1 ∨ o.mode = 4) ∧ 0 < o.maxQty ∧
     0 < o.execPrice ∧ o.execPrice ≤ MAXPRICE ∧ 0 < o.fillQty ∧ o.fillQty ≤ o.maxQty ∧
     (o.limitPrice ≠ 0 → (buying → o.execPrice ≤ o.limitPrice) ∧ (¬ buying → o.limitPrice ≤ o.execPrice)) then
    let e : Env := ⟨o.j, cur⟩
    let aw := decide (o.limitPrice ≠ 0)
    let w0 := if o.takerIsLong then w else swapW w
    let r : Option (World × Bool × Bool) :=
      if o.mode = 4 then pureTradeNettedCore e o.fillQty o.execPrice aw w0
      else (pureTradeCore e o.mode o.fillQty o.execPrice aw w0).map
        (fun w' => (w', decide (o.mode = 0), decide (o.mode = 0)))
    r.map (fun t => if o.takerIsLong then t else (swapW t.1, t.2.2, t.2.1))
  else none

def runLegs (cur : Nat) : World → List MatchLeg → Option World
  | w, [] => some w
  | w, o :: os => match pureOp23MatcherStep cur w o with
    | none => none
    | some (w', _, _) => runLegs cur w' os

/-- `k ∈ [1, 8]` legs, pairwise-distinct markets, executed sequentially. -/
def pureOp23MatcherBatch (cur : Nat) (w : World) (legs : List MatchLeg) : Option World :=
  if 1 ≤ legs.length ∧ legs.length ≤ 8 ∧ (legs.map (·.j)).Nodup then runLegs cur w legs else none


/-! ## Proofs -/

theorem sumR_upd_of_le (f : PureLeg → Nat) (l : Nat → PureLeg) (j : Nat) (x : PureLeg) :
    ∀ n, n ≤ j → sumR f (upd l j x) n = sumR f l n
  | 0, _ => rfl
  | n + 1, h => by
    have hn : n ≠ j := by omega
    simp [sumR, upd, hn, sumR_upd_of_le f l j x n (by omega)]

theorem sumR_upd (f : PureLeg → Nat) (l : Nat → PureLeg) (j : Nat) (x : PureLeg) :
    ∀ n, j < n → sumR f (upd l j x) n + f (l j) = sumR f l n + f x
  | 0, h => by omega
  | n + 1, h => by
    by_cases hj : j = n
    · subst hj
      simp [sumR, upd, sumR_upd_of_le f l j x j (Nat.le_refl j)]
      omega
    · have ih := sumR_upd f l j x n (by omega)
      have hn : n ≠ j := fun e => hj e.symm
      simp [sumR, upd, hn]
      omega

theorem le_sumR (f : PureLeg → Nat) (l : Nat → PureLeg) (j : Nat) :
    ∀ n, j < n → f (l j) ≤ sumR f l n
  | 0, h => by omega
  | n + 1, h => by
    by_cases hj : j = n
    · subst hj; simp [sumR]
    · have := le_sumR f l j n (by omega)
      simp [sumR]; omega

theorem pflMm_set {p : PurePortfolio} {h' : PurePflHdr} {j : Nat} {x : PureLeg} (hj : j < 8)
    (hp : pflMmExact p)
    (e1 : h'.totalLockedMm + (p.legs j).lockedMm = p.hdr.totalLockedMm + x.lockedMm)
    (e2 : h'.totalMm + (p.legs j).cachedMm = p.hdr.totalMm + x.cachedMm)
    (e3 : h'.totalIm + (p.legs j).cachedIm = p.hdr.totalIm + x.cachedIm) :
    pflMmExact ⟨h', upd p.legs j x⟩ := by
  have s1 : sumR (fun l => l.lockedMm) (upd p.legs j x) 8 + (p.legs j).lockedMm
      = sumR (fun l => l.lockedMm) p.legs 8 + x.lockedMm := sumR_upd _ _ _ _ 8 hj
  have s2 : sumR (fun l => l.cachedMm) (upd p.legs j x) 8 + (p.legs j).cachedMm
      = sumR (fun l => l.cachedMm) p.legs 8 + x.cachedMm := sumR_upd _ _ _ _ 8 hj
  have s3 : sumR (fun l => l.cachedIm) (upd p.legs j x) 8 + (p.legs j).cachedIm
      = sumR (fun l => l.cachedIm) p.legs 8 + x.cachedIm := sumR_upd _ _ _ _ 8 hj
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨by simp only at *; omega, by simp only at *; omega, by simp only at *; omega⟩

theorem pflMm_le {p : PurePortfolio} {j : Nat} (hj : j < 8) (hp : pflMmExact p) :
    (p.legs j).lockedMm ≤ p.hdr.totalLockedMm ∧ (p.legs j).cachedMm ≤ p.hdr.totalMm ∧
    (p.legs j).cachedIm ≤ p.hdr.totalIm := by
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨h1 ▸ le_sumR (fun l => l.lockedMm) p.legs j 8 hj, h2 ▸ le_sumR (fun l => l.cachedMm) p.legs j 8 hj,
    h3 ▸ le_sumR (fun l => l.cachedIm) p.legs j 8 hj⟩

theorem MktInv.solvent {m : PureMarket} (h : MktInv m) : mktPnlSolvent m := by
  obtain ⟨h1, ⟨h2, h3⟩, _⟩ := h
  refine ⟨h1, ?_⟩
  have : (m.insurance + m.insFronted) * m.maxFrontBps ≤ (m.insurance + m.insFronted) * 5000 :=
    Nat.mul_le_mul_left _ h3
  simp only [BPS] at h2
  omega

theorem Settled.congr {m m' : PureMarket} {l : PureLeg} (h1 : m'.kLong = m.kLong) (h2 : m'.kShort = m.kShort) :
    Settled m' l ↔ Settled m l := by
  simp [Settled, kOf, h1, h2]

theorem upd_same {α : Type} (l : Nat → α) (j : Nat) (x : α) : upd l j x j = x := by simp [upd]
theorem upd_ne {α : Type} (l : Nat → α) {i j : Nat} (x : α) (h : i ≠ j) : upd l j x i = l i := by simp [upd, h]

theorem Inv.leg_settled {w : World} {e : Env} (hj : e.j < 8) (hw : Inv w) (b : Bool) :
    Settled (w.mkts e.j) (w.leg e b) := by
  cases b
  · exact hw.setB _ hj
  · exact hw.setA _ hj

theorem Inv.mm_le {w : World} {e : Env} (hj : e.j < 8) (hw : Inv w) (b : Bool) :
    (w.leg e b).lockedMm ≤ (w.pfl b).hdr.totalLockedMm ∧ (w.leg e b).cachedMm ≤ (w.pfl b).hdr.totalMm ∧
    (w.leg e b).cachedIm ≤ (w.pfl b).hdr.totalIm := by
  cases b
  · exact pflMm_le hj hw.mmB
  · exact pflMm_le hj hw.mmA

/-- Generic preservation: market `e.j`, the dex, and one portfolio's header and leg `e.j` change. -/
theorem inv_put {w : World} {e : Env} (hj : e.j < 8) (hw : Inv w) (b : Bool) (d' : PureDex)
    (m' : PureMarket) (h' : PurePflHdr) (x : PureLeg)
    (hB : bucketConserved d') (hM : MktInv m')
    (hk1 : m'.kLong = (w.mkts e.j).kLong) (hk2 : m'.kShort = (w.mkts e.j).kShort)
    (hS : Settled m' x)
    (e1 : h'.totalLockedMm + (w.leg e b).lockedMm = (w.pfl b).hdr.totalLockedMm + x.lockedMm)
    (e2 : h'.totalMm + (w.leg e b).cachedMm = (w.pfl b).hdr.totalMm + x.cachedMm)
    (e3 : h'.totalIm + (w.leg e b).cachedIm = (w.pfl b).hdr.totalIm + x.cachedIm) :
    Inv (((w.put e b h' x).setMkt e m').setDex d') := by
  have hc := fun (l : PureLeg) => Settled.congr (l := l) hk1 hk2
  cases b
  · refine ⟨hB, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hij : i = e.j
      · subst hij; simpa [World.put, World.setPfl, World.setMkt, World.setDex, upd_same] using hM
      · simpa [World.put, World.setPfl, World.setMkt, World.setDex, World.pfl, upd_ne _ _ hij] using hw.mkt i hi
    · intro i hi
      by_cases hij : i = e.j
      · subst hij; simpa [World.put, World.setPfl, World.setMkt, World.setDex, upd_same, hc] using hw.setA _ hj
      · simpa [World.put, World.setPfl, World.setMkt, World.setDex, World.pfl, upd_ne _ _ hij] using hw.setA i hi
    · intro i hi
      by_cases hij : i = e.j
      · subst hij; simpa [World.put, World.setPfl, World.setMkt, World.setDex, upd_same, World.pfl] using hS
      · simpa [World.put, World.setPfl, World.setMkt, World.setDex, World.pfl, upd_ne _ _ hij] using hw.setB i hi
    · exact hw.mmA
    · exact pflMm_set hj hw.mmB e1 e2 e3
  · refine ⟨hB, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hij : i = e.j
      · subst hij; simpa [World.put, World.setPfl, World.setMkt, World.setDex, upd_same] using hM
      · simpa [World.put, World.setPfl, World.setMkt, World.setDex, World.pfl, upd_ne _ _ hij] using hw.mkt i hi
    · intro i hi
      by_cases hij : i = e.j
      · subst hij; simpa [World.put, World.setPfl, World.setMkt, World.setDex, upd_same, World.pfl] using hS
      · simpa [World.put, World.setPfl, World.setMkt, World.setDex, World.pfl, upd_ne _ _ hij] using hw.setA i hi
    · intro i hi
      by_cases hij : i = e.j
      · subst hij; simpa [World.put, World.setPfl, World.setMkt, World.setDex, upd_same, hc] using hw.setB _ hj
      · simpa [World.put, World.setPfl, World.setMkt, World.setDex, World.pfl, upd_ne _ _ hij] using hw.setB i hi
    · exact pflMm_set hj hw.mmA e1 e2 e3
    · exact hw.mmB


theorem setMkt_eq (v : World) (e : Env) : v.setMkt e (v.mkts e.j) = v := by
  cases v
  simp only [World.setMkt]
  congr
  funext i
  by_cases h : i = e.j
  · subst h; simp [upd]
  · simp [upd, h]

theorem inv_put0 {w : World} {e : Env} (hj : e.j < 8) (hw : Inv w) (b : Bool) (h' : PurePflHdr)
    (x : PureLeg) (hS : Settled (w.mkts e.j) x)
    (e1 : h'.totalLockedMm + (w.leg e b).lockedMm = (w.pfl b).hdr.totalLockedMm + x.lockedMm)
    (e2 : h'.totalMm + (w.leg e b).cachedMm = (w.pfl b).hdr.totalMm + x.cachedMm)
    (e3 : h'.totalIm + (w.leg e b).cachedIm = (w.pfl b).hdr.totalIm + x.cachedIm) :
    Inv (w.put e b h' x) := by
  have h := inv_put hj hw b w.dex (w.mkts e.j) h' x hw.bucket (hw.mkt _ hj) rfl rfl hS e1 e2 e3
  have hm : (w.put e b h' x).setMkt e (w.mkts e.j) = w.put e b h' x := by
    have := setMkt_eq (w.put e b h' x) e
    cases b <;> simpa [World.put, World.setPfl, World.pfl] using this
  have hd : ((w.put e b h' x).setMkt e (w.mkts e.j)).setDex w.dex = w.put e b h' x := by
    rw [hm]; cases b <;> rfl
  rwa [hd] at h

theorem inv_setCap {w : World} (hw : Inv w) (b : Bool) (c : Nat) : Inv (w.setCap b c) := by
  cases b
  · exact ⟨hw.bucket, hw.mkt, hw.setA, hw.setB, hw.mmA, hw.mmB⟩
  · exact ⟨hw.bucket, hw.mkt, hw.setA, hw.setB, hw.mmA, hw.mmB⟩

theorem inv_setMkt {w : World} {e : Env} (hj : e.j < 8) (hw : Inv w) (m' : PureMarket)
    (hM : MktInv m') (hk1 : m'.kLong = (w.mkts e.j).kLong) (hk2 : m'.kShort = (w.mkts e.j).kShort) :
    Inv (w.setMkt e m') := by
  have hc := fun (l : PureLeg) => Settled.congr (l := l) hk1 hk2
  refine ⟨hw.bucket, ?_, ?_, ?_, hw.mmA, hw.mmB⟩
  · intro i hi
    by_cases hij : i = e.j
    · subst hij; simpa [World.setMkt, upd_same] using hM
    · simpa [World.setMkt, upd_ne _ _ hij] using hw.mkt i hi
  · intro i hi
    by_cases hij : i = e.j
    · subst hij; simpa [World.setMkt, upd_same, hc] using hw.setA _ hj
    · simpa [World.setMkt, upd_ne _ _ hij] using hw.setA i hi
  · intro i hi
    by_cases hij : i = e.j
    · subst hij; simpa [World.setMkt, upd_same, hc] using hw.setB _ hj
    · simpa [World.setMkt, upd_ne _ _ hij] using hw.setB i hi

theorem inv_swap {w : World} (hw : Inv w) : Inv (swapW w) :=
  ⟨hw.bucket, hw.mkt, hw.setB, hw.setA, hw.mmB, hw.mmA⟩

/-! ### Stage-level preservation -/

theorem kc_some {f g : St} {w w' : World} (h : (f ⟫ g) w = some w') :
    ∃ w1, f w = some w1 ∧ g w1 = some w' := by
  unfold kc at h
  cases hf : f w with
  | none => rw [hf] at h; simp at h
  | some w1 => rw [hf] at h; exact ⟨w1, rfl, h⟩


def PresP (P : World → Prop) (e : Env) (f : St) : Prop :=
  e.j < 8 → ∀ w w', P w → f w = some w' → P w'
abbrev Pres (e : Env) (f : St) : Prop := PresP Inv e f
def Post (f : St) (P : World → Prop) : Prop := ∀ w w', f w = some w' → P w'

theorem PresP.kc {P : World → Prop} {e : Env} {f g : St} (hf : PresP P e f) (hg : PresP P e g) :
    PresP P e (f ⟫ g) := by
  intro hj w w' hw h
  obtain ⟨w1, h1, h2⟩ := kc_some h
  exact hg hj w1 w' (hf hj w w1 hw h1) h2

theorem PresP.withVal {P : World → Prop} {α : Type} {e : Env} {v : World → Option α} {g : α → St}
    (hg : ∀ a, PresP P e (g a)) : PresP P e (withVal v g) := by
  intro hj w w' hw h
  simp only [Percolator.Verify.PureTradeCore.withVal, Option.bind_eq_some_iff] at h
  obtain ⟨a, _, h2⟩ := h
  exact hg a hj w w' hw h2

theorem PresP.guardW {P : World → Prop} {e : Env} {c : World → Prop} [∀ w, Decidable (c w)] {f : St}
    (hf : PresP P e f) : PresP P e (Percolator.Verify.PureTradeCore.guardW c f) := by
  intro hj w w' hw h
  simp only [Percolator.Verify.PureTradeCore.guardW] at h
  split at h
  · exact hf hj w w' hw h
  · cases h

theorem PresP.viaSwap {P : World → Prop} {e : Env} {f : St} (hs : ∀ w, P w → P (swapW w))
    (hf : PresP P e f) : PresP P e (viaSwap f) := by
  intro hj w w' hw h
  simp only [Percolator.Verify.PureTradeCore.viaSwap, Option.map_eq_some_iff] at h
  obtain ⟨w1, h1, rfl⟩ := h
  exact hs _ (hf hj _ w1 (hs _ hw) h1)

theorem Pres.kc {e : Env} {f g : St} (hf : Pres e f) (hg : Pres e g) : Pres e (f ⟫ g) := PresP.kc hf hg
theorem Pres.withVal {α : Type} {e : Env} {v : World → Option α} {g : α → St}
    (hg : ∀ a, Pres e (g a)) : Pres e (withVal v g) := PresP.withVal hg
theorem Pres.guardW {e : Env} {c : World → Prop} [∀ w, Decidable (c w)] {f : St} (hf : Pres e f) :
    Pres e (Percolator.Verify.PureTradeCore.guardW c f) := PresP.guardW hf
theorem Pres.viaSwap {e : Env} {f : St} (hf : Pres e f) : Pres e (viaSwap f) :=
  PresP.viaSwap (fun _ => inv_swap) hf

theorem Post.kc {f g : St} {Q P : World → Prop} (hf : Post f Q)
    (hg : ∀ w w', Q w → g w = some w' → P w') : Post (f ⟫ g) P := by
  intro w w' h
  obtain ⟨w1, h1, h2⟩ := kc_some h
  exact hg w1 w' (hf w w1 h1) h2

theorem Post.kc_right {f g : St} {P : World → Prop} (hg : Post g P) : Post (f ⟫ g) P :=
  Post.kc (Q := fun _ => True) (fun _ _ _ => trivial) (fun w w' _ h => hg w w' h)

theorem Post.withVal {α : Type} {v : World → Option α} {g : α → St} {P : World → Prop}
    (hg : ∀ a, Post (g a) P) : Post (Percolator.Verify.PureTradeCore.withVal v g) P := by
  intro w w' h
  simp only [Percolator.Verify.PureTradeCore.withVal, Option.bind_eq_some_iff] at h
  obtain ⟨a, _, h2⟩ := h
  exact hg a w w' h2

theorem Post.guardW {c : World → Prop} [∀ w, Decidable (c w)] {f : St} {P : World → Prop}
    (hf : Post f P) : Post (Percolator.Verify.PureTradeCore.guardW c f) P := by
  intro w w' h
  simp only [Percolator.Verify.PureTradeCore.guardW] at h
  split at h
  · exact hf w w' h
  · cases h

theorem settleK_id {e : Env} (b : Bool) {w : World} (hj : e.j < 8) (hw : Inv w) :
    settleK e b w = some w := by
  have hs := hw.leg_settled hj b
  unfold settleK
  dsimp only
  by_cases h0 : (w.leg e b).side = 0 ∨ (w.leg e b).rawBasis = 0
  · simp [h0]
  · have h1 : (w.leg e b).entryK = kOf (w.mkts e.j) (w.leg e b).side :=
      hs.resolve_left (fun h => h0 (Or.inl h))
    simp [h0, h1]

theorem settleK_pres (e : Env) (b : Bool) : Pres e (settleK e b) := by
  intro hj w w' hw h
  rw [settleK_id b hj hw] at h
  cases h; exact hw

theorem syncLeg_pres (e : Env) (b : Bool) : Pres e (syncLeg e b) := by
  intro hj w w' hw h
  have hmm := hw.mm_le hj b
  have hs := hw.leg_settled hj b
  unfold syncLeg at h
  dsimp only at h
  by_cases hlt : newMmOf (w.mkts e.j) (w.leg e b) < (w.leg e b).lockedMm
  · simp only [hlt, ↓reduceIte] at h
    by_cases hg : (w.leg e b).lockedMm - newMmOf (w.mkts e.j) (w.leg e b) ≤ (w.pfl b).hdr.totalLockedMm
    · simp only [hg, ↓reduceIte] at h
      cases h
      refine inv_put0 hj hw b _ _ hs ?_ ?_ ?_
      · dsimp only; omega
      · dsimp only; simp only [hmm.2.1, ↓reduceIte]; omega
      · dsimp only; simp only [hmm.2.2, ↓reduceIte]; omega
    · simp only [hg, ↓reduceIte] at h; cases h
  · simp only [hlt, ↓reduceIte] at h
    cases h
    refine inv_put0 hj hw b _ _ hs ?_ ?_ ?_
    · dsimp only; omega
    · dsimp only; simp only [hmm.2.1, ↓reduceIte]; omega
    · dsimp only; simp only [hmm.2.2, ↓reduceIte]; omega


theorem ifP {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem ifN {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by simp [h]

theorem front_arith (I F bps R T pp : Nat) (hfc : F * BPS ≤ (I + F) * bps)
    (hT : T ≤ R + (if F < (I + F) * bps / BPS then min ((I + F) * bps / BPS - F) I else 0))
    (hpp : pp ≤ T) : (F + (pp - min pp R)) * BPS ≤ (I + F) * bps := by
  have hF : F ≤ (I + F) * bps / BPS := (Nat.le_div_iff_mul_le (by decide)).2 hfc
  have hd : (I + F) * bps / BPS * BPS ≤ (I + F) * bps := Nat.div_mul_le_self _ _
  have key : F + (pp - min pp R) ≤ (I + F) * bps / BPS := by
    generalize (I + F) * bps / BPS = c at hF hT ⊢
    by_cases hc : F < c
    · simp only [hc, ↓reduceIte] at hT; omega
    · simp only [hc, ↓reduceIte] at hT; omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ key) hd

theorem inv_pay {w : World} {e : Env} (hj : e.j < 8) (hw : Inv w) (b : Bool) (pp fromR fromIns : Nat)
    (hp : pp = fromR + fromIns) (h1 : fromR ≤ (w.mkts e.j).realizedPool)
    (h2 : fromR ≤ w.dex.totalResidual) (h3 : fromIns ≤ (w.mkts e.j).insurance)
    (h4 : fromIns ≤ w.dex.totalInsurance) (h5 : pp ≤ (w.mkts e.j).totalPosPnl)
    (hcap : ((w.mkts e.j).insFronted + fromIns) * BPS ≤
      ((w.mkts e.j).insurance + (w.mkts e.j).insFronted) * (w.mkts e.j).maxFrontBps) :
    Inv (payWinner e b pp fromR fromIns w) := by
  have hB := hw.bucket
  obtain ⟨hs, ⟨hf, hb5⟩, ho⟩ := hw.mkt _ hj
  unfold payWinner
  dsimp only
  refine inv_put hj hw b _ _ _ _ ?_ ?_ rfl rfl (hw.leg_settled hj b) ?_ ?_ ?_
  · unfold bucketConserved at hB ⊢; dsimp only <;> omega
  · refine ⟨?_, ⟨?_, hb5⟩, ho⟩
    · dsimp only <;> omega
    · dsimp only
      have : (w.mkts e.j).insurance - fromIns + ((w.mkts e.j).insFronted + fromIns)
          = (w.mkts e.j).insurance + (w.mkts e.j).insFronted := by omega
      rw [this]; exact hcap
  · dsimp only
  · dsimp only
  · dsimp only

theorem realizeLeg_pres (e : Env) (b : Bool) : Pres e (realizeLeg e b) := by
  intro hj w w' hw h
  have hm := hw.mkt _ hj
  unfold realizeLeg at h
  dsimp only at h
  by_cases h0 : (w.leg e b).posPnl = 0 ∨ (w.mkts e.j).status ≠ 0
  · simp only [h0, ↓reduceIte] at h; cases h; exact hw
  · simp only [h0, ↓reduceIte] at h
    by_cases h1 : (w.mkts e.j).totalPosPnl ≤ (w.mkts e.j).realizedPool ∧ 0 < (w.mkts e.j).totalPosPnl
    · simp only [h1] at h
      by_cases h2 : (w.leg e b).posPnl ≤ (w.mkts e.j).realizedPool ∧
          (w.leg e b).posPnl ≤ (w.mkts e.j).totalPosPnl ∧ (w.leg e b).posPnl ≤ w.dex.totalResidual
      · simp only [h2] at h; cases h
        refine inv_pay hj hw b _ _ _ (by omega) h2.1 h2.2.2 (by omega) (by omega) h2.2.1 ?_
        simpa using hm.2.1.1
      · simp only [h2, ↓reduceIte] at h; cases h
    · simp only [h1, ↓reduceIte] at h
      by_cases h3 : 0 < (w.mkts e.j).maxFrontBps ∧ 0 < (w.mkts e.j).totalPosPnl
      · simp only [h3] at h
        have hb : (w.mkts e.j).maxFrontBps ≠ BPS := by
          have := hm.2.1.2; simp only [BPS]; omega
        simp only [hb, ↓reduceIte] at h
        by_cases h4 : (w.mkts e.j).totalPosPnl ≤ (w.mkts e.j).realizedPool +
            (if (w.mkts e.j).insFronted < ((w.mkts e.j).insurance + (w.mkts e.j).insFronted) *
                (w.mkts e.j).maxFrontBps / BPS
              then min (((w.mkts e.j).insurance + (w.mkts e.j).insFronted) * (w.mkts e.j).maxFrontBps / BPS
                  - (w.mkts e.j).insFronted) (w.mkts e.j).insurance else 0) ∧
            (w.leg e b).posPnl ≤ (w.mkts e.j).totalPosPnl
        · simp only [h4] at h
          by_cases h5 : min (w.leg e b).posPnl (w.mkts e.j).realizedPool ≤ w.dex.totalResidual ∧
              (w.leg e b).posPnl - min (w.leg e b).posPnl (w.mkts e.j).realizedPool ≤ (w.mkts e.j).insurance ∧
              (w.leg e b).posPnl - min (w.leg e b).posPnl (w.mkts e.j).realizedPool ≤ w.dex.totalInsurance
          · simp only [h5] at h; cases h
            refine inv_pay hj hw b _ _ _ (by omega) (by omega) h5.1 h5.2.1 h5.2.2 h4.2 ?_
            exact front_arith _ _ _ _ _ _ hm.2.1.1 h4.1 h4.2
          · simp only [h5, ↓reduceIte] at h; cases h
        · simp only [h4, ↓reduceIte] at h; cases h; exact hw
      · simp only [h3, ↓reduceIte] at h; cases h; exact hw

theorem requireIm_pres (e : Env) (b : Bool) : Pres e (requireIm e b) := by
  intro hj w w' hw h
  unfold requireIm at h
  by_cases hc : imOk e.cur (w.pfl b) = true
  · simp only [hc, ↓reduceIte] at h; cases h; exact hw
  · simp only [hc] at h; cases h

theorem chargeFee_pres (e : Env) (b : Bool) (qty : Nat) : Pres e (chargeFee e b qty) := by
  intro hj w w' hw h
  unfold chargeFee at h
  dsimp only at h
  by_cases h0 : marginReq qty (w.mkts e.j).markPrice (w.mkts e.j).tradeFeeBps = 0
  · simp only [h0, ↓reduceIte] at h; cases h; exact hw
  · simp only [h0, ↓reduceIte] at h
    by_cases h1 : marginReq qty (w.mkts e.j).markPrice (w.mkts e.j).tradeFeeBps ≤ (w.pfl b).hdr.capital ∧
        marginReq qty (w.mkts e.j).markPrice (w.mkts e.j).tradeFeeBps ≤ w.dex.totalCapital
    · simp only [h1] at h; cases h
      have hB := hw.bucket
      refine inv_put hj hw b _ _ _ _ ?_ ?_ rfl rfl (hw.leg_settled hj b) ?_ ?_ ?_
      · unfold bucketConserved at hB ⊢; dsimp only <;> omega
      · exact hw.mkt _ hj
      · dsimp only
      · dsimp only
      · dsimp only
    · simp only [h1, ↓reduceIte] at h; cases h

theorem creditLeg_pres (e : Env) (b : Bool) (side raw : Nat) : Pres e (creditLeg e b side raw) := by
  intro hj w w' hw h
  have hs := hw.leg_settled hj b
  unfold creditLeg at h
  dsimp only at h
  by_cases h0 : (w.leg e b).side = 0 ∨ (w.leg e b).side = side
  · simp only [h0, ↓reduceIte] at h
    refine syncLeg_pres e b hj _ w' ?_ h
    by_cases hz : (w.leg e b).side = 0
    · simp only [hz, ↓reduceIte]
      refine inv_put0 hj hw b _ _ ?_ ?_ ?_ ?_
      · by_cases hs0 : side = 0 <;> simp [Settled, hs0]
      · dsimp only <;> omega
      · dsimp only <;> omega
      · dsimp only <;> omega
    · simp only [hz, ↓reduceIte]
      refine inv_put0 hj hw b _ _ hs ?_ ?_ ?_ <;> (dsimp only <;> omega)
  · simp only [h0, ↓reduceIte] at h; cases h

theorem debitLeg_pres (e : Env) (b : Bool) (raw : Nat) : Pres e (debitLeg e b raw) := by
  intro hj w w' hw h
  have hs := hw.leg_settled hj b
  unfold debitLeg at h
  dsimp only at h
  by_cases h0 : raw ≤ (w.leg e b).rawBasis
  · simp only [h0, ↓reduceIte] at h
    refine syncLeg_pres e b hj _ w' ?_ h
    refine inv_put0 hj hw b _ _ ?_ ?_ ?_ ?_
    · by_cases hz : (w.leg e b).rawBasis - raw = 0
      · simp [Settled, hz]
      · simpa [Settled, hz] using hs
    · dsimp only <;> omega
    · dsimp only <;> omega
    · dsimp only <;> omega
  · simp only [h0, ↓reduceIte] at h; cases h

theorem freeLeg_pres (e : Env) (b : Bool) : Pres e (freeLeg e b) := by
  intro hj w w' hw h
  unfold freeLeg at h
  dsimp only at h
  by_cases h0 : (w.leg e b).side = 0 ∧ (w.leg e b).rawBasis = 0 ∧ (w.leg e b).posPnl = 0 ∧
      (w.leg e b).lockedMm = 0 ∧ (w.leg e b).cachedMm = 0 ∧ (w.leg e b).cachedIm = 0
  · simp only [h0, and_self, ↓reduceIte] at h; cases h
    refine inv_put0 hj hw b _ _ (Or.inl rfl) ?_ ?_ ?_
    · dsimp only <;> omega
    · dsimp only <;> omega
    · dsimp only <;> omega
  · simp only [h0, ↓reduceIte] at h; cases h; exact hw

theorem openMkt_pres (e : Env) (qty aL aS : Nat) : Pres e (openMkt e qty aL aS) := by
  intro hj w w' hw h
  obtain ⟨hs, hf, ho⟩ := hw.mkt _ hj
  unfold openMkt at h
  dsimp only at h
  split at h
  · cases h
    exact inv_setMkt hj hw _ ⟨hs, hf, by unfold oiBalanced at ho ⊢; dsimp only <;> omega⟩ rfl rfl
  · cases h

theorem reduceMkt_pres (e : Env) (qty rL rS : Nat) : Pres e (reduceMkt e qty rL rS) := by
  intro hj w w' hw h
  obtain ⟨hs, hf, ho⟩ := hw.mkt _ hj
  unfold reduceMkt at h
  dsimp only at h
  split at h
  · cases h
    exact inv_setMkt hj hw _ ⟨hs, hf, by unfold oiBalanced at ho ⊢; dsimp only <;> omega⟩ rfl rfl
  · cases h

theorem xferCap_pres (e : Env) (payer : Bool) (sp : Nat) : Pres e (xferCap payer sp) := by
  intro _ w w' hw h
  unfold xferCap at h
  by_cases h0 : sp = 0
  · simp only [h0, ↓reduceIte] at h; cases h; exact hw
  · simp only [h0, ↓reduceIte] at h
    by_cases h1 : sp ≤ (w.pfl payer).hdr.capital
    · simp only [h1, ↓reduceIte] at h; cases h; exact inv_setCap (inv_setCap hw _ _) _ _
    · simp only [h1, ↓reduceIte] at h; cases h

theorem applySpread_pres (e : Env) (a clamp : Bool) (qty px : Nat) : Pres e (applySpread e a clamp qty px) := by
  intro hj w w' hw h
  unfold applySpread at h
  dsimp only at h
  by_cases h0 : px = 0 ∨ px = (w.mkts e.j).markPrice
  · simp only [h0, ↓reduceIte] at h; cases h; exact hw
  · simp only [h0, ↓reduceIte] at h
    by_cases h1 : clamp = true ∧ ¬ ((if (w.mkts e.j).markPrice < px then px - (w.mkts e.j).markPrice
        else (w.mkts e.j).markPrice - px) ≤ (w.mkts e.j).markPrice * ((w.mkts e.j).imBps - (w.mkts e.j).mmBps) / BPS)
    · simp only [h1] at h; cases h
    · simp only [h1, ↓reduceIte] at h
      exact xferCap_pres e _ _ hj w w' hw h

theorem requireIm_some {e : Env} {b : Bool} {w w' : World} (h : requireIm e b w = some w') :
    w' = w ∧ imOk e.cur (w.pfl b) = true := by
  unfold requireIm at h
  by_cases hc : imOk e.cur (w.pfl b) = true
  · simp only [hc, ↓reduceIte] at h; cases h; exact ⟨rfl, hc⟩
  · simp only [hc] at h; cases h


/-! ### `Core`: the three invariants that need no `Settled`/`frontCap` hypothesis -/

/-- Bucket conservation, OI balance and exact per-portfolio margin sums. Holds for *every* trade,
    including trades that realise a K-delta (`settleK` gain/loss branches). -/
structure Core (w : World) : Prop where
  bucket : bucketConserved w.dex
  oi : ∀ i, i < 8 → oiBalanced (w.mkts i)
  mmA : pflMmExact w.pa
  mmB : pflMmExact w.pb

theorem Inv.core {w : World} (hw : Inv w) : Core w :=
  ⟨hw.bucket, fun i hi => (hw.mkt i hi).2.2, hw.mmA, hw.mmB⟩

abbrev PresC (e : Env) (f : St) : Prop := PresP Core e f

theorem PresC.kc {e : Env} {f g : St} (hf : PresC e f) (hg : PresC e g) : PresC e (f ⟫ g) := PresP.kc hf hg
theorem PresC.withVal {α : Type} {e : Env} {v : World → Option α} {g : α → St}
    (hg : ∀ a, PresC e (g a)) : PresC e (withVal v g) := PresP.withVal hg
theorem PresC.guardW {e : Env} {c : World → Prop} [∀ w, Decidable (c w)] {f : St} (hf : PresC e f) :
    PresC e (Percolator.Verify.PureTradeCore.guardW c f) := PresP.guardW hf

theorem core_swap {w : World} (hw : Core w) : Core (swapW w) := ⟨hw.bucket, hw.oi, hw.mmB, hw.mmA⟩

theorem Core.mm_le {w : World} {e : Env} (hj : e.j < 8) (hw : Core w) (b : Bool) :
    (w.leg e b).lockedMm ≤ (w.pfl b).hdr.totalLockedMm ∧ (w.leg e b).cachedMm ≤ (w.pfl b).hdr.totalMm ∧
    (w.leg e b).cachedIm ≤ (w.pfl b).hdr.totalIm := by
  cases b
  · exact pflMm_le hj hw.mmB
  · exact pflMm_le hj hw.mmA

theorem core_put {w : World} {e : Env} (hj : e.j < 8) (hw : Core w) (b : Bool) (d' : PureDex)
    (m' : PureMarket) (h' : PurePflHdr) (x : PureLeg) (hB : bucketConserved d') (hO : oiBalanced m')
    (e1 : h'.totalLockedMm + (w.leg e b).lockedMm = (w.pfl b).hdr.totalLockedMm + x.lockedMm)
    (e2 : h'.totalMm + (w.leg e b).cachedMm = (w.pfl b).hdr.totalMm + x.cachedMm)
    (e3 : h'.totalIm + (w.leg e b).cachedIm = (w.pfl b).hdr.totalIm + x.cachedIm) :
    Core (((w.put e b h' x).setMkt e m').setDex d') := by
  have hoi : ∀ i, i < 8 → oiBalanced (upd w.mkts e.j m' i) := by
    intro i hi
    by_cases hij : i = e.j
    · subst hij; simpa [upd_same] using hO
    · simpa [upd_ne _ _ hij] using hw.oi i hi
  cases b
  · exact ⟨hB, by simpa [World.put, World.setPfl, World.setMkt, World.setDex] using hoi, hw.mmA,
      pflMm_set hj hw.mmB e1 e2 e3⟩
  · exact ⟨hB, by simpa [World.put, World.setPfl, World.setMkt, World.setDex] using hoi,
      pflMm_set hj hw.mmA e1 e2 e3, hw.mmB⟩

theorem put_setMkt_setDex_self (w : World) (e : Env) (b : Bool) (h' : PurePflHdr) (x : PureLeg) :
    ((w.put e b h' x).setMkt e (w.mkts e.j)).setDex w.dex = w.put e b h' x := by
  have hm : (w.put e b h' x).setMkt e (w.mkts e.j) = w.put e b h' x := by
    have := setMkt_eq (w.put e b h' x) e
    cases b <;> simpa [World.put, World.setPfl, World.pfl] using this
  rw [hm]; cases b <;> rfl

theorem core_put0 {w : World} {e : Env} (hj : e.j < 8) (hw : Core w) (b : Bool) (h' : PurePflHdr)
    (x : PureLeg)
    (e1 : h'.totalLockedMm + (w.leg e b).lockedMm = (w.pfl b).hdr.totalLockedMm + x.lockedMm)
    (e2 : h'.totalMm + (w.leg e b).cachedMm = (w.pfl b).hdr.totalMm + x.cachedMm)
    (e3 : h'.totalIm + (w.leg e b).cachedIm = (w.pfl b).hdr.totalIm + x.cachedIm) :
    Core (w.put e b h' x) := by
  have h := core_put hj hw b w.dex (w.mkts e.j) h' x hw.bucket (hw.oi _ hj) e1 e2 e3
  rwa [put_setMkt_setDex_self] at h

theorem core_setCap {w : World} (hw : Core w) (b : Bool) (c : Nat) : Core (w.setCap b c) := by
  cases b <;> exact ⟨hw.bucket, hw.oi, hw.mmA, hw.mmB⟩

theorem core_setMkt {w : World} {e : Env} (m' : PureMarket) (hO : oiBalanced m') (hw : Core w) :
    Core (w.setMkt e m') := by
  refine ⟨hw.bucket, ?_, hw.mmA, hw.mmB⟩
  intro i hi
  by_cases hij : i = e.j
  · subst hij; simpa [World.setMkt, upd_same] using hO
  · simpa [World.setMkt, upd_ne _ _ hij] using hw.oi i hi

theorem core_pay {w : World} {e : Env} (hj : e.j < 8) (hw : Core w) (b : Bool) (pp fromR fromIns : Nat)
    (hp : pp = fromR + fromIns) (h2 : fromR ≤ w.dex.totalResidual) (h4 : fromIns ≤ w.dex.totalInsurance) :
    Core (payWinner e b pp fromR fromIns w) := by
  have hB := hw.bucket
  unfold payWinner
  dsimp only
  refine core_put hj hw b _ _ _ _ ?_ (hw.oi _ hj) ?_ ?_ ?_
  · unfold bucketConserved at hB ⊢; dsimp only; omega
  · dsimp only
  · dsimp only
  · dsimp only

theorem lossSplit_spec (loss pnl cap lock : Nat) :
    (lossSplit loss pnl cap lock).burn ≤ pnl ∧ (lossSplit loss pnl cap lock).freeDeb ≤ cap ∧
    (lossSplit loss pnl cap lock).lockDeb ≤ lock := by
  simp only [lossSplit]; omega

theorem settleLoss_core (e : Env) (b : Bool) (kS loss : Nat) : PresC e (settleLoss e b kS loss) := by
  intro hj w w' hw h
  unfold settleLoss at h
  dsimp only at h
  have hs := lossSplit_spec loss (w.leg e b).posPnl (w.pfl b).hdr.capital (w.leg e b).lockedMm
  generalize lossSplit loss (w.leg e b).posPnl (w.pfl b).hdr.capital (w.leg e b).lockedMm = s at h hs
  by_cases h3 : 0 < s.short
  · rw [ifP h3] at h; cases h
  · rw [ifN h3] at h
    by_cases h4 : s.burn ≤ (w.mkts e.j).totalPosPnl ∧ s.lockDeb ≤ (w.pfl b).hdr.totalLockedMm ∧
        s.freeDeb + s.lockDeb ≤ w.dex.totalCapital
    · rw [ifP h4] at h; cases h
      have hB := hw.bucket
      refine core_put hj hw b _ _ _ _ ?_ (hw.oi _ hj) ?_ ?_ ?_
      · unfold bucketConserved at hB ⊢; dsimp only; omega
      · dsimp only; omega
      · dsimp only
      · dsimp only
    · rw [ifN h4] at h; cases h

theorem settleK_core (e : Env) (b : Bool) : PresC e (settleK e b) := by
  intro hj w w' hw h
  unfold settleK at h
  dsimp only at h
  by_cases h0 : (w.leg e b).side = 0 ∨ (w.leg e b).rawBasis = 0
  · rw [ifP h0] at h; cases h; exact hw
  · rw [ifN h0] at h
    by_cases h1 : (w.leg e b).entryK < kOf (w.mkts e.j) (w.leg e b).side
    · rw [ifP h1] at h; cases h
      exact core_put hj hw b _ _ _ _ hw.bucket (hw.oi _ hj) (by dsimp only) (by dsimp only) (by dsimp only)
    · rw [ifN h1] at h
      by_cases h2 : kOf (w.mkts e.j) (w.leg e b).side < (w.leg e b).entryK
      · rw [ifP h2] at h; exact settleLoss_core e b _ _ hj w w' hw h
      · rw [ifN h2] at h; cases h; exact hw

theorem syncLeg_core (e : Env) (b : Bool) : PresC e (syncLeg e b) := by
  intro hj w w' hw h
  have hmm := hw.mm_le hj b
  unfold syncLeg at h
  dsimp only at h
  by_cases hlt : newMmOf (w.mkts e.j) (w.leg e b) < (w.leg e b).lockedMm
  · rw [ifP hlt] at h
    by_cases hg : (w.leg e b).lockedMm - newMmOf (w.mkts e.j) (w.leg e b) ≤ (w.pfl b).hdr.totalLockedMm
    · rw [ifP hg] at h; cases h
      refine core_put0 hj hw b _ _ ?_ ?_ ?_
      · dsimp only <;> omega
      · dsimp only; simp only [hmm.2.1, ↓reduceIte]; omega
      · dsimp only; simp only [hmm.2.2, ↓reduceIte]; omega
    · rw [ifN hg] at h; cases h
  · rw [ifN hlt] at h; cases h
    refine core_put0 hj hw b _ _ ?_ ?_ ?_
    · dsimp only <;> omega
    · dsimp only; simp only [hmm.2.1, ↓reduceIte]; omega
    · dsimp only; simp only [hmm.2.2, ↓reduceIte]; omega

theorem realizeLeg_core (e : Env) (b : Bool) : PresC e (realizeLeg e b) := by
  intro hj w w' hw h
  unfold realizeLeg at h
  dsimp only at h
  by_cases h0 : (w.leg e b).posPnl = 0 ∨ (w.mkts e.j).status ≠ 0
  · rw [ifP h0] at h; cases h; exact hw
  · rw [ifN h0] at h
    by_cases h1 : (w.mkts e.j).totalPosPnl ≤ (w.mkts e.j).realizedPool ∧ 0 < (w.mkts e.j).totalPosPnl
    · rw [ifP h1] at h
      by_cases h2 : (w.leg e b).posPnl ≤ (w.mkts e.j).realizedPool ∧
          (w.leg e b).posPnl ≤ (w.mkts e.j).totalPosPnl ∧ (w.leg e b).posPnl ≤ w.dex.totalResidual
      · rw [ifP h2] at h; cases h
        exact core_pay hj hw b _ _ _ (by omega) h2.2.2 (by omega)
      · rw [ifN h2] at h; cases h
    · rw [ifN h1] at h
      by_cases h3 : 0 < (w.mkts e.j).maxFrontBps ∧ 0 < (w.mkts e.j).totalPosPnl
      · rw [ifP h3] at h
        generalize (if (w.mkts e.j).maxFrontBps = BPS then (w.mkts e.j).insurance + (w.mkts e.j).insFronted
          else ((w.mkts e.j).insurance + (w.mkts e.j).insFronted) * (w.mkts e.j).maxFrontBps / BPS) = capIns at h
        generalize (if (w.mkts e.j).insFronted < capIns then min (capIns - (w.mkts e.j).insFronted)
          (w.mkts e.j).insurance else 0) = av at h
        by_cases h4 : (w.mkts e.j).totalPosPnl ≤ (w.mkts e.j).realizedPool + av ∧
            (w.leg e b).posPnl ≤ (w.mkts e.j).totalPosPnl
        · rw [ifP h4] at h
          by_cases h5 : min (w.leg e b).posPnl (w.mkts e.j).realizedPool ≤ w.dex.totalResidual ∧
              (w.leg e b).posPnl - min (w.leg e b).posPnl (w.mkts e.j).realizedPool ≤ (w.mkts e.j).insurance ∧
              (w.leg e b).posPnl - min (w.leg e b).posPnl (w.mkts e.j).realizedPool ≤ w.dex.totalInsurance
          · rw [ifP h5] at h; cases h
            exact core_pay hj hw b _ _ _ (by omega) h5.1 h5.2.2
          · rw [ifN h5] at h; cases h
        · rw [ifN h4] at h; cases h; exact hw
      · rw [ifN h3] at h; cases h; exact hw

theorem requireIm_core (e : Env) (b : Bool) : PresC e (requireIm e b) := by
  intro hj w w' hw h
  obtain ⟨rfl, _⟩ := requireIm_some h
  exact hw

theorem chargeFee_core (e : Env) (b : Bool) (qty : Nat) : PresC e (chargeFee e b qty) := by
  intro hj w w' hw h
  unfold chargeFee at h
  dsimp only at h
  by_cases h0 : marginReq qty (w.mkts e.j).markPrice (w.mkts e.j).tradeFeeBps = 0
  · rw [ifP h0] at h; cases h; exact hw
  · rw [ifN h0] at h
    by_cases h1 : marginReq qty (w.mkts e.j).markPrice (w.mkts e.j).tradeFeeBps ≤ (w.pfl b).hdr.capital ∧
        marginReq qty (w.mkts e.j).markPrice (w.mkts e.j).tradeFeeBps ≤ w.dex.totalCapital
    · rw [ifP h1] at h; cases h
      have hB := hw.bucket
      refine core_put hj hw b _ _ _ _ ?_ (hw.oi _ hj) ?_ ?_ ?_
      · unfold bucketConserved at hB ⊢; dsimp only; omega
      · dsimp only
      · dsimp only
      · dsimp only
    · rw [ifN h1] at h; cases h

theorem creditLeg_core (e : Env) (b : Bool) (side raw : Nat) : PresC e (creditLeg e b side raw) := by
  intro hj w w' hw h
  unfold creditLeg at h
  dsimp only at h
  by_cases h0 : (w.leg e b).side = 0 ∨ (w.leg e b).side = side
  · rw [ifP h0] at h
    refine syncLeg_core e b hj _ w' ?_ h
    by_cases hz : (w.leg e b).side = 0
    · rw [ifP hz]
      refine core_put0 hj hw b _ _ ?_ ?_ ?_ <;> (dsimp only <;> omega)
    · rw [ifN hz]
      refine core_put0 hj hw b _ _ ?_ ?_ ?_ <;> (dsimp only <;> omega)
  · rw [ifN h0] at h; cases h

theorem debitLeg_core (e : Env) (b : Bool) (raw : Nat) : PresC e (debitLeg e b raw) := by
  intro hj w w' hw h
  unfold debitLeg at h
  dsimp only at h
  by_cases h0 : raw ≤ (w.leg e b).rawBasis
  · rw [ifP h0] at h
    refine syncLeg_core e b hj _ w' ?_ h
    refine core_put0 hj hw b _ _ ?_ ?_ ?_ <;> (dsimp only <;> omega)
  · rw [ifN h0] at h; cases h

theorem freeLeg_core (e : Env) (b : Bool) : PresC e (freeLeg e b) := by
  intro hj w w' hw h
  unfold freeLeg at h
  dsimp only at h
  by_cases h0 : (w.leg e b).side = 0 ∧ (w.leg e b).rawBasis = 0 ∧ (w.leg e b).posPnl = 0 ∧
      (w.leg e b).lockedMm = 0 ∧ (w.leg e b).cachedMm = 0 ∧ (w.leg e b).cachedIm = 0
  · rw [ifP h0] at h; cases h
    refine core_put0 hj hw b _ _ ?_ ?_ ?_ <;> (dsimp only <;> omega)
  · rw [ifN h0] at h; cases h; exact hw

theorem openMkt_core (e : Env) (qty aL aS : Nat) : PresC e (openMkt e qty aL aS) := by
  intro hj w w' hw h
  have ho := hw.oi _ hj
  unfold openMkt at h
  dsimp only at h
  split at h
  · cases h
    exact core_setMkt _ (by unfold oiBalanced at ho ⊢; dsimp only; omega) hw
  · cases h

theorem reduceMkt_core (e : Env) (qty rL rS : Nat) : PresC e (reduceMkt e qty rL rS) := by
  intro hj w w' hw h
  have ho := hw.oi _ hj
  unfold reduceMkt at h
  dsimp only at h
  split at h
  · cases h
    exact core_setMkt _ (by unfold oiBalanced at ho ⊢; dsimp only; omega) hw
  · cases h

theorem xferCap_core (e : Env) (payer : Bool) (sp : Nat) : PresC e (xferCap payer sp) := by
  intro _ w w' hw h
  unfold xferCap at h
  by_cases h0 : sp = 0
  · rw [ifP h0] at h; cases h; exact hw
  · rw [ifN h0] at h
    by_cases h1 : sp ≤ (w.pfl payer).hdr.capital
    · rw [ifP h1] at h; cases h; exact core_setCap (core_setCap hw _ _) _ _
    · rw [ifN h1] at h; cases h

theorem applySpread_core (e : Env) (a clamp : Bool) (qty px : Nat) : PresC e (applySpread e a clamp qty px) := by
  intro hj w w' hw h
  unfold applySpread at h
  dsimp only at h
  by_cases h0 : px = 0 ∨ px = (w.mkts e.j).markPrice
  · rw [ifP h0] at h; cases h; exact hw
  · rw [ifN h0] at h
    by_cases h1 : clamp = true ∧ ¬ ((if (w.mkts e.j).markPrice < px then px - (w.mkts e.j).markPrice
        else (w.mkts e.j).markPrice - px) ≤ (w.mkts e.j).markPrice * ((w.mkts e.j).imBps - (w.mkts e.j).mmBps) / BPS)
    · rw [ifP h1] at h; cases h
    · rw [ifN h1] at h
      exact xferCap_core e _ _ hj w w' hw h

theorem sellerCheck_core (e : Env) (mode px : Nat) : PresC e (sellerCheck e mode px) := by
  intro hj w w' hw h
  unfold sellerCheck at h
  dsimp only at h
  by_cases h0 : px ≠ 0 ∧ px ≠ (w.mkts e.j).markPrice ∧
      ((mode = 2 ∧ px < (w.mkts e.j).markPrice) ∨ (mode = 3 ∧ (w.mkts e.j).markPrice < px))
  · rw [ifP h0] at h; exact requireIm_core e true hj w w' hw h
  · rw [ifN h0] at h; cases h; exact hw

theorem imAfterClose_core (e : Env) (px : Nat) : PresC e (imAfterClose e px) := by
  intro hj w w' hw h
  unfold imAfterClose at h
  dsimp only at h
  by_cases h0 : px ≠ 0 ∧ px ≠ (w.mkts e.j).markPrice
  · rw [ifP h0] at h
    by_cases h1 : (w.mkts e.j).markPrice < px
    · rw [ifP h1] at h; exact requireIm_core e false hj w w' hw h
    · rw [ifN h1] at h; exact requireIm_core e true hj w w' hw h
  · rw [ifN h0] at h; cases h; exact hw

theorem settleLeg_core (e : Env) (b : Bool) : PresC e (settleLeg e b) :=
  (settleK_core e b).kc ((realizeLeg_core e b).kc (syncLeg_core e b))

theorem pureTradeCore_core (e : Env) (mode qty px : Nat) (aw : Bool) :
    PresC e (pureTradeCore e mode qty px aw) := by
  have hOpen : PresC e (tcOpenBody e qty px) :=
    (settleLeg_core e true).kc ((settleLeg_core e false).kc ((applySpread_core e true true qty px).kc
      (PresC.withVal fun r => (openMkt_core e qty r.1 r.2).kc ((chargeFee_core e true qty).kc
        ((chargeFee_core e false qty).kc ((creditLeg_core e true 1 r.1).kc ((creditLeg_core e false 2 r.2).kc
          ((requireIm_core e true).kc (requireIm_core e false)))))))))
  have hClose : PresC e (tcCloseBody e qty px aw) :=
    (settleLeg_core e true).kc ((settleLeg_core e false).kc
      (PresC.withVal fun r => (reduceMkt_core e qty r.1 r.2).kc ((debitLeg_core e true r.1).kc
        ((debitLeg_core e false r.2).kc ((applySpread_core e false (!aw) qty px).kc
          ((imAfterClose_core e px).kc ((freeLeg_core e true).kc (freeLeg_core e false))))))))
  have hHand : PresC e (tcHandBody e mode qty px) :=
    (settleLeg_core e true).kc ((settleLeg_core e false).kc
      (PresC.withVal fun x => PresC.guardW ((debitLeg_core e true x).kc
        ((applySpread_core e (mode = 3) true qty px).kc ((chargeFee_core e false qty).kc
          ((creditLeg_core e false (if mode = 2 then 1 else 2) x).kc ((requireIm_core e false).kc
            ((sellerCheck_core e mode px).kc (freeLeg_core e true)))))))))
  intro hj w w' hw h
  unfold pureTradeCore at h
  by_cases h0 : qty = 0 ∨ ¬ e.j < 8
  · rw [ifP h0] at h; cases h
  · rw [ifN h0] at h
    by_cases hm0 : mode = 0
    · rw [ifP hm0] at h; exact (PresC.guardW hOpen) hj w w' hw h
    · rw [ifN hm0] at h
      by_cases hm1 : mode = 1
      · rw [ifP hm1] at h; exact (PresC.guardW hClose) hj w w' hw h
      · rw [ifN hm1] at h
        by_cases hm2 : mode = 2 ∨ mode = 3
        · rw [ifP hm2] at h; exact (PresC.guardW hHand) hj w w' hw h
        · rw [ifN hm2] at h; cases h

theorem settleLeg_pres (e : Env) (b : Bool) : Pres e (settleLeg e b) :=
  (settleK_pres e b).kc ((realizeLeg_pres e b).kc (syncLeg_pres e b))

theorem sellerCheck_pres (e : Env) (mode px : Nat) : Pres e (sellerCheck e mode px) := by
  intro hj w w' hw h
  unfold sellerCheck at h
  dsimp only at h
  by_cases h0 : px ≠ 0 ∧ px ≠ (w.mkts e.j).markPrice ∧
      ((mode = 2 ∧ px < (w.mkts e.j).markPrice) ∨ (mode = 3 ∧ (w.mkts e.j).markPrice < px))
  · rw [ifP h0] at h; exact requireIm_pres e true hj w w' hw h
  · rw [ifN h0] at h; cases h; exact hw

theorem imAfterClose_pres (e : Env) (px : Nat) : Pres e (imAfterClose e px) := by
  intro hj w w' hw h
  unfold imAfterClose at h
  dsimp only at h
  by_cases h0 : px ≠ 0 ∧ px ≠ (w.mkts e.j).markPrice
  · rw [ifP h0] at h
    by_cases h1 : (w.mkts e.j).markPrice < px
    · rw [ifP h1] at h; exact requireIm_pres e false hj w w' hw h
    · rw [ifN h1] at h; exact requireIm_pres e true hj w w' hw h
  · rw [ifN h0] at h; cases h; exact hw

theorem tcOpenBody_pres (e : Env) (qty px : Nat) : Pres e (tcOpenBody e qty px) :=
  (settleLeg_pres e true).kc ((settleLeg_pres e false).kc ((applySpread_pres e true true qty px).kc
    (Pres.withVal fun r => (openMkt_pres e qty r.1 r.2).kc ((chargeFee_pres e true qty).kc
      ((chargeFee_pres e false qty).kc ((creditLeg_pres e true 1 r.1).kc ((creditLeg_pres e false 2 r.2).kc
        ((requireIm_pres e true).kc (requireIm_pres e false)))))))))

theorem tcCloseBody_pres (e : Env) (qty px : Nat) (aw : Bool) : Pres e (tcCloseBody e qty px aw) :=
  (settleLeg_pres e true).kc ((settleLeg_pres e false).kc
    (Pres.withVal fun r => (reduceMkt_pres e qty r.1 r.2).kc ((debitLeg_pres e true r.1).kc
      ((debitLeg_pres e false r.2).kc ((applySpread_pres e false (!aw) qty px).kc
        ((imAfterClose_pres e px).kc ((freeLeg_pres e true).kc (freeLeg_pres e false))))))))

theorem tcHandBody_pres (e : Env) (mode qty px : Nat) : Pres e (tcHandBody e mode qty px) :=
  (settleLeg_pres e true).kc ((settleLeg_pres e false).kc
    (Pres.withVal fun x => Pres.guardW ((debitLeg_pres e true x).kc
      ((applySpread_pres e (mode = 3) true qty px).kc ((chargeFee_pres e false qty).kc
        ((creditLeg_pres e false (if mode = 2 then 1 else 2) x).kc ((requireIm_pres e false).kc
          ((sellerCheck_pres e mode px).kc (freeLeg_pres e true)))))))))

theorem pureTradeCore_pres (e : Env) (mode qty px : Nat) (aw : Bool) :
    Pres e (pureTradeCore e mode qty px aw) := by
  intro hj w w' hw h
  unfold pureTradeCore at h
  by_cases h0 : qty = 0 ∨ ¬ e.j < 8
  · simp only [h0, ↓reduceIte] at h; cases h
  · simp only [h0, ↓reduceIte] at h
    by_cases hm0 : mode = 0
    · simp only [hm0, ↓reduceIte] at h
      exact (Pres.guardW (tcOpenBody_pres e qty px)) hj w w' hw h
    · simp only [hm0, ↓reduceIte] at h
      by_cases hm1 : mode = 1
      · simp only [hm1, ↓reduceIte] at h
        exact (Pres.guardW (tcCloseBody_pres e qty px aw)) hj w w' hw h
      · simp only [hm1, ↓reduceIte] at h
        by_cases hm2 : mode = 2 ∨ mode = 3
        · simp only [hm2, ↓reduceIte] at h
          exact (Pres.guardW (tcHandBody_pres e mode qty px)) hj w w' hw h
        · simp only [hm2, ↓reduceIte] at h; cases h

/-! ### IM enforcement at execution time -/

theorem requireIm_post (e : Env) (b : Bool) : Post (requireIm e b) (fun w => imOk e.cur (w.pfl b) = true) := by
  intro w w' h
  obtain ⟨rfl, hc⟩ := requireIm_some h
  exact hc

theorem tcOpenBody_im (e : Env) (qty px : Nat) :
    Post (tcOpenBody e qty px) (fun w => imOk e.cur w.pa = true ∧ imOk e.cur w.pb = true) := by
  refine Post.kc_right (Post.kc_right (Post.kc_right (Post.withVal fun r => ?_)))
  refine Post.kc_right (Post.kc_right (Post.kc_right (Post.kc_right (Post.kc_right ?_))))
  refine Post.kc (requireIm_post e true) ?_
  intro w w' hQ h
  obtain ⟨rfl, hc⟩ := requireIm_some h
  exact ⟨hQ, hc⟩

theorem sellerCheck_eq {e : Env} {mode px : Nat} {w w' : World} (h : sellerCheck e mode px w = some w') :
    w' = w := by
  unfold sellerCheck at h
  dsimp only at h
  by_cases h0 : px ≠ 0 ∧ px ≠ (w.mkts e.j).markPrice ∧
      ((mode = 2 ∧ px < (w.mkts e.j).markPrice) ∨ (mode = 3 ∧ (w.mkts e.j).markPrice < px))
  · rw [ifP h0] at h; exact (requireIm_some h).1
  · rw [ifN h0] at h; cases h; rfl

theorem freeLeg_true_pb {e : Env} {w w' : World} (h : freeLeg e true w = some w') : w'.pb = w.pb := by
  unfold freeLeg at h
  dsimp only at h
  by_cases h0 : (w.leg e true).side = 0 ∧ (w.leg e true).rawBasis = 0 ∧ (w.leg e true).posPnl = 0 ∧
      (w.leg e true).lockedMm = 0 ∧ (w.leg e true).cachedMm = 0 ∧ (w.leg e true).cachedIm = 0
  · simp only [h0, and_self, ↓reduceIte] at h; cases h; rfl
  · simp only [h0, ↓reduceIte] at h; cases h; rfl

theorem tcHandBody_im (e : Env) (mode qty px : Nat) :
    Post (tcHandBody e mode qty px) (fun w => imOk e.cur w.pb = true) := by
  refine Post.kc_right (Post.kc_right (Post.withVal fun x => Post.guardW ?_))
  refine Post.kc_right (Post.kc_right (Post.kc_right (Post.kc_right ?_)))
  refine Post.kc (requireIm_post e false) ?_
  intro w w' hQ h
  obtain ⟨w1, h1, h2⟩ := kc_some h
  have e1 := sellerCheck_eq h1
  subst e1
  have e2 := freeLeg_true_pb h2
  simpa [World.pfl, e2] using hQ

theorem pureTradeCore_mode0_im {e : Env} {qty px : Nat} {aw : Bool} {w w' : World}
    (h : pureTradeCore e 0 qty px aw w = some w') : imOk e.cur w'.pa = true ∧ imOk e.cur w'.pb = true := by
  unfold pureTradeCore at h
  by_cases h0 : qty = 0 ∨ ¬ e.j < 8
  · simp only [h0, ↓reduceIte] at h; cases h
  · simp only [h0, ↓reduceIte] at h
    exact Post.guardW (tcOpenBody_im e qty px) w w' h

theorem pureTradeCore_hand_im {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hm : mode = 2 ∨ mode = 3) (h : pureTradeCore e mode qty px aw w = some w') :
    imOk e.cur w'.pb = true := by
  have hm0 : mode ≠ 0 := by omega
  have hm1 : mode ≠ 1 := by omega
  unfold pureTradeCore at h
  by_cases h0 : qty = 0 ∨ ¬ e.j < 8
  · simp only [h0, ↓reduceIte] at h; cases h
  · simp only [h0, hm0, hm1, hm, ↓reduceIte] at h
    exact Post.guardW (tcHandBody_im e mode qty px) w w' h


/-- Predicates closed under the `tradeCore` stages and `swapW`: `Inv`, `Core`, and `True`
    (the latter makes the IM statements invariant-free). -/
structure PGood (P : World → Prop) : Prop where
  swap : ∀ w, P w → P (swapW w)
  core : ∀ (e : Env) (m q px : Nat) (aw : Bool), PresP P e (pureTradeCore e m q px aw)

theorem PGood.inv : PGood Inv := ⟨fun _ => inv_swap, pureTradeCore_pres⟩
theorem PGood.core' : PGood Core := ⟨fun _ => core_swap, pureTradeCore_core⟩
theorem PGood.triv : PGood (fun _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩

theorem ite_pres {P : World → Prop} {c : Prop} [Decidable c] {f : St} {w w1 : World} (hw : P w)
    (hf : ∀ w1, f w = some w1 → P w1) (h : (if c then f w else some w) = some w1) : P w1 := by
  by_cases hc : c
  · rw [ifP hc] at h; exact hf w1 h
  · rw [ifN hc] at h; cases h; exact hw

theorem step2_gen {P : World → Prop} (G : PGood P) {e : Env} {p1 q px : Nat} {aw : Bool} {w1 w2 : World}
    (hj : e.j < 8) (hI : P w1)
    (h : (if p1 = 2 then viaSwap (pureTradeCore e 2 q px aw) w1
          else if p1 = 3 then pureTradeCore e 3 q px aw w1 else some w1) = some w2) :
    P w2 ∧ (p1 = 2 → imOk e.cur w2.pa = true) ∧ (p1 = 3 → imOk e.cur w2.pb = true) := by
  by_cases h2 : p1 = 2
  · rw [ifP h2] at h
    simp only [viaSwap, Option.map_eq_some_iff] at h
    obtain ⟨w2', h1, rfl⟩ := h
    refine ⟨G.swap _ (G.core e 2 q px aw hj _ w2' (G.swap _ hI) h1), fun _ => ?_, fun h3 => by omega⟩
    exact pureTradeCore_hand_im (Or.inl rfl) h1
  · rw [ifN h2] at h
    by_cases h3 : p1 = 3
    · rw [ifP h3] at h
      exact ⟨G.core e 3 q px aw hj _ w2 hI h, fun h4 => by omega,
        fun _ => pureTradeCore_hand_im (Or.inr rfl) h⟩
    · rw [ifN h3] at h; cases h; exact ⟨hI, fun h4 => absurd h4 h2, fun h4 => absurd h4 h3⟩

theorem netted_gen {P : World → Prop} (G : PGood P) {e : Env} {qty px : Nat} {aw : Bool} {w w' : World}
    {cl cs : Bool} (hj : e.j < 8) (hw : P w) (h : pureTradeNettedCore e qty px aw w = some (w', cl, cs)) :
    P w' ∧ (cl = true → imOk e.cur w'.pa = true) ∧ (cs = true → imOk e.cur w'.pb = true) := by
  unfold pureTradeNettedCore at h
  by_cases h0 : qty = 0 ∨ ¬ e.j < 8
  · rw [ifP h0] at h; cases h
  · rw [ifN h0] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i w1 hw1
      have hI1 : P w1 := ite_pres hw
        (fun w1 h1 => (PresP.viaSwap G.swap (G.core e 1 _ px aw)) hj w w1 hw h1) hw1
      split at h
      · cases h
      · rename_i w2 hw2
        obtain ⟨hI2, hf2, hf3⟩ := step2_gen G hj hI1 hw2
        by_cases hr : 0 < qty - min qty (min (legCloseCap (w.mkts e.j) (w.leg e true) 2)
              (legCloseCap (w.mkts e.j) (w.leg e false) 1)) -
            (if 0 < qty - min qty (min (legCloseCap (w.mkts e.j) (w.leg e true) 2)
              (legCloseCap (w.mkts e.j) (w.leg e false) 1))
              then hoPlan e (qty - min qty (min (legCloseCap (w.mkts e.j) (w.leg e true) 2)
              (legCloseCap (w.mkts e.j) (w.leg e false) 1))) w1 else (0, 0)).2
        · rw [ifP hr] at h
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨w3, h3, rfl, rfl, rfl⟩ := h
          exact ⟨G.core e 0 _ px aw hj _ w3 hI2 h3, fun _ => (pureTradeCore_mode0_im h3).1,
            fun _ => (pureTradeCore_mode0_im h3).2⟩
        · rw [ifN hr] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hI2, fun hc => hf2 (by simpa using hc), fun hc => hf3 (by simpa using hc)⟩

theorem pureTradeCore_j {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (h : pureTradeCore e mode qty px aw w = some w') : e.j < 8 := by
  unfold pureTradeCore at h
  by_cases h0 : qty = 0 ∨ ¬ e.j < 8
  · rw [ifP h0] at h; cases h
  · exact Classical.byContradiction fun hc => h0 (Or.inr hc)

theorem pureTradeNettedCore_j {e : Env} {qty px : Nat} {aw : Bool} {w : World} {r : World × Bool × Bool}
    (h : pureTradeNettedCore e qty px aw w = some r) : e.j < 8 := by
  unfold pureTradeNettedCore at h
  by_cases h0 : qty = 0 ∨ ¬ e.j < 8
  · rw [ifP h0] at h; cases h
  · exact Classical.byContradiction fun hc => h0 (Or.inr hc)

/-- The four requested invariants, bundled. -/
def AllInv (w : World) : Prop :=
  bucketConserved w.dex ∧ (∀ i, i < 8 → mktPnlSolvent (w.mkts i) ∧ oiBalanced (w.mkts i)) ∧
  pflMmExact w.pa ∧ pflMmExact w.pb

theorem Inv.all {w : World} (hw : Inv w) : AllInv w :=
  ⟨hw.bucket, fun i hi => ⟨(hw.mkt i hi).solvent, (hw.mkt i hi).2.2⟩, hw.mmA, hw.mmB⟩

/-! ### Public theorems: `tradeCore` (modes 0–3)

`bucketConserved`, `oiBalanced`, `pflMmExact` need only `Core` (no K-settledness, no `frontCap`);
`mktPnlSolvent` needs the full `Inv`. -/

theorem pureTradeCore_preserves_Core {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hw : Core w) (h : pureTradeCore e mode qty px aw w = some w') : Core w' :=
  pureTradeCore_core e mode qty px aw (pureTradeCore_j h) w w' hw h

theorem pureTradeCore_preserves_Inv {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hw : Inv w) (h : pureTradeCore e mode qty px aw w = some w') : Inv w' :=
  pureTradeCore_pres e mode qty px aw (pureTradeCore_j h) w w' hw h

theorem pureTradeCore_preserves_bucketConserved {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hw : Core w) (h : pureTradeCore e mode qty px aw w = some w') : bucketConserved w'.dex :=
  (pureTradeCore_preserves_Core hw h).bucket

theorem pureTradeCore_preserves_oiBalanced {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hw : Core w) (h : pureTradeCore e mode qty px aw w = some w') :
    ∀ i, i < 8 → oiBalanced (w'.mkts i) :=
  (pureTradeCore_preserves_Core hw h).oi

theorem pureTradeCore_preserves_pflMmExact {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hw : Core w) (h : pureTradeCore e mode qty px aw w = some w') :
    pflMmExact w'.pa ∧ pflMmExact w'.pb :=
  ⟨(pureTradeCore_preserves_Core hw h).mmA, (pureTradeCore_preserves_Core hw h).mmB⟩

/-- Requires `Inv` (K-settled legs + `frontCap`); see the file header for the counterexample otherwise. -/
theorem pureTradeCore_preserves_mktPnlSolvent {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hw : Inv w) (h : pureTradeCore e mode qty px aw w = some w') :
    ∀ i, i < 8 → mktPnlSolvent (w'.mkts i) :=
  fun i hi => ((pureTradeCore_preserves_Inv hw h).mkt i hi).solvent

theorem pureTradeNettedCore_preserves_Core {e : Env} {qty px : Nat} {aw : Bool} {w w' : World}
    {cl cs : Bool} (hw : Core w) (h : pureTradeNettedCore e qty px aw w = some (w', cl, cs)) : Core w' :=
  (netted_gen PGood.core' (pureTradeNettedCore_j h) hw h).1

theorem pureTradeNettedCore_preserves_all_invariants {e : Env} {qty px : Nat} {aw : Bool} {w w' : World}
    {cl cs : Bool} (hw : Inv w) (h : pureTradeNettedCore e qty px aw w = some (w', cl, cs)) :
    Inv w' ∧ AllInv w' :=
  have hI := (netted_gen PGood.inv (pureTradeNettedCore_j h) hw h).1
  ⟨hI, hI.all⟩

/-! ### Op 11 -/

theorem pureOp11Trade_preserves_Core {e : Env} {mode qty px : Nat} {w w' : World}
    (hw : Core w) (h : pureOp11Trade e mode qty px w = some w') : Core w' := by
  unfold pureOp11Trade at h
  by_cases h0 : px ≤ MAXPRICE
  · rw [ifP h0] at h
    by_cases h4 : mode = 4
    · rw [ifP h4] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨w1, cl, cs⟩, h1, rfl⟩ := h
      exact pureTradeNettedCore_preserves_Core hw h1
    · rw [ifN h4] at h
      exact pureTradeCore_preserves_Core hw h
  · rw [ifN h0] at h; cases h

theorem pureOp11Trade_preserves_all_invariants {e : Env} {mode qty px : Nat} {w w' : World}
    (hw : Inv w) (h : pureOp11Trade e mode qty px w = some w') : Inv w' ∧ AllInv w' := by
  unfold pureOp11Trade at h
  by_cases h0 : px ≤ MAXPRICE
  · rw [ifP h0] at h
    by_cases h4 : mode = 4
    · rw [ifP h4] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨w1, cl, cs⟩, h1, rfl⟩ := h
      exact pureTradeNettedCore_preserves_all_invariants hw h1
    · rw [ifN h4] at h
      have := pureTradeCore_preserves_Inv hw h
      exact ⟨this, this.all⟩
  · rw [ifN h0] at h; cases h

/-! ### Op 23 -/

theorem step_gen {P : World → Prop} (G : PGood P) {cur : Nat} {w w' : World} {o : MatchLeg} {ft fl : Bool}
    (hw : P w) (h : pureOp23MatcherStep cur w o = some (w', ft, fl)) :
    P w' ∧ (ft = true → imOk cur w'.pa = true) ∧ (fl = true → imOk cur w'.pb = true) ∧
    (o.mode = 0 → ft = true ∧ fl = true) := by
  unfold pureOp23MatcherStep at h
  dsimp only at h
  by_cases hg : (o.mode = 0 ∨ o.mode = 1 ∨ o.mode = 4) ∧ 0 < o.maxQty ∧ 0 < o.execPrice ∧
      o.execPrice ≤ MAXPRICE ∧ 0 < o.fillQty ∧ o.fillQty ≤ o.maxQty ∧
      (o.limitPrice ≠ 0 → (((o.mode ≠ 1 ∧ o.takerIsLong = true) ∨ (o.mode = 1 ∧ o.takerIsLong = false)) →
          o.execPrice ≤ o.limitPrice) ∧
        (¬ ((o.mode ≠ 1 ∧ o.takerIsLong = true) ∨ (o.mode = 1 ∧ o.takerIsLong = false)) →
          o.limitPrice ≤ o.execPrice))
  · rw [ifP hg] at h
    have key : ∀ w0 : World, P w0 → ∀ t : World × Bool × Bool,
        (if o.mode = 4 then pureTradeNettedCore ⟨o.j, cur⟩ o.fillQty o.execPrice (decide (o.limitPrice ≠ 0)) w0
          else (pureTradeCore ⟨o.j, cur⟩ o.mode o.fillQty o.execPrice (decide (o.limitPrice ≠ 0)) w0).map
            (fun w' => (w', decide (o.mode = 0), decide (o.mode = 0)))) = some t →
        P t.1 ∧ (t.2.1 = true → imOk cur t.1.pa = true) ∧ (t.2.2 = true → imOk cur t.1.pb = true) ∧
          (o.mode = 0 → t.2.1 = true ∧ t.2.2 = true) := by
      intro w0 hw0 t ht
      by_cases h4 : o.mode = 4
      · rw [ifP h4] at ht
        obtain ⟨a, b, c⟩ := t
        obtain ⟨hI, hl, hr⟩ := netted_gen G (pureTradeNettedCore_j ht) hw0 ht
        exact ⟨hI, hl, hr, fun h0 => by omega⟩
      · rw [ifN h4] at ht
        simp only [Option.map_eq_some_iff] at ht
        obtain ⟨w1, h1, rfl⟩ := ht
        refine ⟨G.core _ _ _ _ _ (pureTradeCore_j h1) _ w1 hw0 h1, ?_, ?_, ?_⟩
        · intro hc
          have h0 : o.mode = 0 := by simpa using hc
          rw [h0] at h1; exact (pureTradeCore_mode0_im h1).1
        · intro hc
          have h0 : o.mode = 0 := by simpa using hc
          rw [h0] at h1; exact (pureTradeCore_mode0_im h1).2
        · intro h0; simp [h0]
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, hr⟩ := h
    by_cases hl : o.takerIsLong = true
    · simp only [hl, ↓reduceIte] at ht hr
      subst hr
      exact key w hw _ ht
    · have hl' : o.takerIsLong = false := by simpa using hl
      simp only [hl', Bool.false_eq_true, ↓reduceIte] at ht hr
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      obtain ⟨a, b, c, d⟩ := key (swapW w) (G.swap _ hw) t ht
      exact ⟨G.swap _ a, c, b, fun h0 => (d h0).symm⟩
  · rw [ifN hg] at h; cases h

theorem runLegs_gen {P : World → Prop} (G : PGood P) (cur : Nat) :
    ∀ (legs : List MatchLeg) (w w' : World), P w → runLegs cur w legs = some w' → P w'
  | [], w, w', hw, h => by simp only [runLegs] at h; cases h; exact hw
  | o :: os, w, w', hw, h => by
    simp only [runLegs] at h
    split at h
    · cases h
    · rename_i w1 ft fl hs
      exact runLegs_gen G cur os w1 w' (step_gen G hw hs).1 h

theorem runLegs_append (cur : Nat) : ∀ (a b : List MatchLeg) (w : World),
    runLegs cur w (a ++ b) = (runLegs cur w a).bind (fun w1 => runLegs cur w1 b)
  | [], b, w => by simp [runLegs]
  | o :: os, b, w => by
    simp only [List.cons_append, runLegs]
    split
    · rfl
    · exact runLegs_append cur os b _

theorem pureOp23MatcherBatch_preserves_Core {cur : Nat} {w w' : World} {legs : List MatchLeg}
    (hw : Core w) (h : pureOp23MatcherBatch cur w legs = some w') : Core w' := by
  unfold pureOp23MatcherBatch at h
  by_cases hg : 1 ≤ legs.length ∧ legs.length ≤ 8 ∧ (legs.map (·.j)).Nodup
  · rw [ifP hg] at h; exact runLegs_gen PGood.core' cur legs w w' hw h
  · rw [ifN hg] at h; cases h

theorem pureOp23MatcherBatch_preserves_all_invariants {cur : Nat} {w w' : World} {legs : List MatchLeg}
    (hw : Inv w) (h : pureOp23MatcherBatch cur w legs = some w') : Inv w' ∧ AllInv w' := by
  unfold pureOp23MatcherBatch at h
  by_cases hg : 1 ≤ legs.length ∧ legs.length ≤ 8 ∧ (legs.map (·.j)).Nodup
  · rw [ifP hg] at h
    have := runLegs_gen PGood.inv cur legs w w' hw h
    exact ⟨this, this.all⟩
  · rw [ifN hg] at h; cases h

/-- Every executed leg of a successful batch is enforced at its own execution time, with no invariant
    hypothesis: for each split `legs = pre ++ o :: post`, the prefix runs to `wMid`, `o` executes from
    `wMid` to `wNext`, and the IM check (`capital + totalLockedMm ≥ totalIm`, per-leg
    `lockedMm ≥ cachedMm`, same-slot freshness) holds in `wNext` for the checked portfolios.
    Mode 0: both taker and LP. Mode 4: `ft` (resp. `fl`) is set exactly when the last opening sub-trade
    (mode-0 remainder ⇒ both; hand-off ⇒ only the portfolio that gains the position) checked the taker
    (resp. LP); a pure close sets neither. Mode 1: only a spread payer is checked, nothing is claimed. -/
theorem pureOp23MatcherBatch_intermediate_opening_leg_im_enforced {cur : Nat} {w w' : World}
    {legs pre post : List MatchLeg} {o : MatchLeg}
    (hsplit : legs = pre ++ o :: post) (h : pureOp23MatcherBatch cur w legs = some w') :
    ∃ wMid wNext ft fl, runLegs cur w pre = some wMid ∧ pureOp23MatcherStep cur wMid o = some (wNext, ft, fl) ∧
      (ft = true → imOk cur wNext.pa = true) ∧ (fl = true → imOk cur wNext.pb = true) ∧
      (o.mode = 0 → ft = true ∧ fl = true ∧ imOk cur wNext.pa = true ∧ imOk cur wNext.pb = true) := by
  unfold pureOp23MatcherBatch at h
  by_cases hg : 1 ≤ legs.length ∧ legs.length ≤ 8 ∧ (legs.map (·.j)).Nodup
  · rw [ifP hg] at h
    subst hsplit
    rw [runLegs_append] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨wMid, hMid, h2⟩ := h
    simp only [runLegs] at h2
    split at h2
    · cases h2
    · rename_i wNext ft fl hs
      obtain ⟨_, b, c, d⟩ := step_gen PGood.triv trivial hs
      exact ⟨wMid, wNext, ft, fl, hMid, hs, b, c,
        fun h0 => ⟨(d h0).1, (d h0).2, b (d h0).1, c (d h0).2⟩⟩
  · rw [ifN hg] at h; cases h

/-! ### Non-vacuity: a concrete world satisfying `Inv` where a mode-0 open succeeds -/

def zeroLeg : PureLeg := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def exWorld : World where
  dex := ⟨2000000, 2000000, 0, 0, 0, 0⟩
  mkts := fun _ => ⟨0, 10, 100, 1000000, 1000, 500, 0, 10, 1000000000000, 0, 0, 0, 0, 0, ADL1, ADL1, 0, 0,
    0, 0, 0, 0, 0⟩
  pa := ⟨⟨1000000, 0, 0, 0⟩, fun _ => zeroLeg⟩
  pb := ⟨⟨1000000, 0, 0, 0⟩, fun _ => zeroLeg⟩

theorem exWorld_inv : Inv exWorld := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bucketConserved, exWorld]
  · intro i _; simp [MktInv, frontCap, oiBalanced, exWorld]
  · intro i _; exact Or.inl rfl
  · intro i _; exact Or.inl rfl
  · simp [pflMmExact, exWorld, sumR, zeroLeg]
  · simp [pflMmExact, exWorld, sumR, zeroLeg]

theorem exWorld_open_succeeds :
    (pureTradeCore ⟨0, 10⟩ 0 1000000 1000000 false exWorld).isSome = true := by decide +kernel

theorem exWorld_op23_open_succeeds :
    (pureOp23MatcherBatch 10 exWorld
      [⟨0, true, 1000000, 0, 0, 1000000, 1000000⟩]).isSome = true := by decide +kernel

end Percolator.Verify.PureTradeCore
