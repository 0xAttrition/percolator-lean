import Std

/-!
A pure accounting model of the 21 core instructions in Percolator.Layout. Account addresses are stable list
indices. Creation appends a row and close leaves a tombstone. Token quantities are naturals
in a single quote mint. Signers are the authenticated inputs to a successful instruction.

The theorems apply to this transition relation. The compiled dispatch audit additionally
counts unrealized loser debt as market backing. Here Op 9 reserves outstanding fronting
in cash to preserve the requested pointwise bound. The bounty statement is aggregate. Prices and position
sizes use integral units. Trade opens matched lots, refresh settles one price interval,
and liquidation closes a whole leg. Resolution requires coverage in cash before cancelling
fronted insurance. LP share calculations belong to the external insurance pool.
-/
namespace Percolator.Verify.PureChainInvariants

abbrev Key := Nat

structure DexKeys where
  quoteMint : Key
  vaultPda : Key
  deriving DecidableEq

structure Authorities where
  oracleAuth : Key
  insuranceAuth : Key
  bufferAuth : Key
  rewardRecipient : Key
  deriving DecidableEq

inductive Phase where
  | active | windDown | resolved | closed
  deriving DecidableEq

structure Market where
  birth : Authorities
  keys : Authorities
  phase : Phase := .active
  markPrice : Nat
  tradeFeeBps : Nat
  liqFeeBps : Nat
  mmBps : Nat
  maxFrontBps : Nat
  insurance : Nat := 0
  realizedPool : Nat := 0
  rewardAccrued : Nat := 0
  buffer : Nat := 0
  totalPosPnl : Nat := 0
  insFronted : Nat := 0
  resolvedNum : Nat := 0
  resolvedDen : Nat := 0

structure Leg where
  market : Nat
  long : Bool
  qty : Nat
  entry : Nat
  lockedMm : Nat
  posPnl : Nat := 0

structure Portfolio where
  owner : Key
  matcher : Option Key := none
  closed : Bool := false
  capital : Nat := 0
  totalLockedMm : Nat := 0
  legs : List Leg := []

def sumBy (f : α → Nat) (xs : List α) := (xs.map f).sum

def Portfolio.credit (p : Portfolio) := p.capital + p.totalLockedMm
def Portfolio.Exact (p : Portfolio) := p.totalLockedMm = sumBy Leg.lockedMm p.legs
def Market.Solvent (m : Market) :=
  m.totalPosPnl ≤ m.realizedPool + m.insFronted ∧ m.insFronted ≤ m.insurance

structure Buckets where
  totalCapital : Nat := 0
  totalInsurance : Nat := 0
  totalResidual : Nat := 0
  totalRewards : Nat := 0
  totalBuffer : Nat := 0
  deriving DecidableEq

def Buckets.value (b : Buckets) :=
  b.totalCapital + b.totalInsurance + b.totalResidual + b.totalRewards + b.totalBuffer

def Buckets.plus (a b : Buckets) : Buckets :=
  ⟨a.totalCapital + b.totalCapital, a.totalInsurance + b.totalInsurance,
   a.totalResidual + b.totalResidual, a.totalRewards + b.totalRewards, a.totalBuffer + b.totalBuffer⟩

def accountTotals (ms : List Market) (ps : List Portfolio) : Buckets :=
  ⟨sumBy Portfolio.credit ps, sumBy Market.insurance ms, sumBy Market.realizedPool ms,
   sumBy Market.rewardAccrued ms, sumBy Market.buffer ms⟩

structure Dex extends Buckets where
  keys : DexKeys
  vaultBalance : Nat := 0

structure PureChainState where
  initialized : Bool
  dexBirth : DexKeys
  dex : Dex
  markets : List Market
  portfolios : List Portfolio
  vaultTokenBalance : Nat
  vaultLamports : Nat

structure PureChainGlobalInv (s : PureChainState) : Prop where
  initialized : s.initialized = true
  vault_backs_dex : s.dex.vaultBalance ≤ s.vaultTokenBalance
  dex_buckets_conserved : s.dex.toBuckets.value = s.dex.vaultBalance
  totals_match_sum_of_accounts : s.dex.toBuckets = accountTotals s.markets s.portfolios
  all_markets_pnl_solvent : ∀ m ∈ s.markets, m.Solvent
  all_portfolios_mm_exact : ∀ p ∈ s.portfolios, p.Exact
  immutable_authorities : s.dex.keys = s.dexBirth ∧ ∀ m ∈ s.markets, m.keys = m.birth

structure Genesis where
  keys : DexKeys
  vaultLamports : Nat
  openingTokens : Nat := 0

def Genesis.fresh (g : Genesis) : PureChainState :=
  ⟨false, g.keys, { keys := g.keys }, [], [], g.openingTokens, g.vaultLamports⟩

def Genesis.state (g : Genesis) : PureChainState :=
  { g.fresh with initialized := true, vaultLamports := max g.vaultLamports 2039280 }

theorem genesis_establishes_globalInv (g : Genesis) : PureChainGlobalInv g.state := by
  constructor <;> dsimp [Genesis.state, Genesis.fresh, accountTotals, Buckets.value, sumBy] <;> grind

inductive Op where
  | initDex | createMarket | updateOracle | initPortfolio | depositCollateral | withdrawCollateral
  | depositInsurance | withdrawInsurance | refreshLeg | trade | liquidate | clearDeadLeg
  | startWindDown | resolveMarket | claimResolved | closeAccount | claimReward | setMatcher
  | tradeWithMatcher | depositBuffer | withdrawBuffer
  deriving DecidableEq

def Op.code : Op → UInt8
  | .initDex => 0          | .createMarket => 2        | .updateOracle => 4
  | .initPortfolio => 5    | .depositCollateral => 6   | .withdrawCollateral => 7
  | .depositInsurance => 8 | .withdrawInsurance => 9   | .refreshLeg => 10
  | .trade => 11           | .liquidate => 12          | .clearDeadLeg => 13
  | .startWindDown => 14   | .resolveMarket => 16      | .claimResolved => 17
  | .closeAccount => 19    | .claimReward => 21        | .setMatcher => 22
  | .tradeWithMatcher => 23 | .depositBuffer => 24     | .withdrawBuffer => 25

structure Event where
  op : Op
  market : Nat := 0
  portfolio : Nat := 0
  signers : List Key := []
  amount : Nat := 0

def Op.inflow (op : Op) (n : Nat) := match op with
  | .depositCollateral | .depositInsurance | .depositBuffer => n
  | _ => 0

def Op.withdrawal (op : Op) (n : Nat) := match op with
  | .withdrawCollateral | .withdrawInsurance | .withdrawBuffer => n
  | _ => 0

def Op.fee (op : Op) (n : Nat) := match op with
  | .liquidate | .claimReward => n
  | _ => 0

def Signed (sig : List Key) (key : Key) : Prop := key ≠ 0 ∧ key ∈ sig

structure Rows where
  ms : List Market
  ps : List Portfolio
  qs : List Portfolio

def Rows.totals (r : Rows) := accountTotals r.ms (r.ps ++ r.qs)
def Rows.Good (r : Rows) :=
  (∀ m ∈ r.ms, m.Solvent ∧ m.keys = m.birth) ∧ (∀ p ∈ r.ps ++ r.qs, p.Exact)

def Portfolio.openLeg (p : Portfolio) (l : Leg) (fee : Nat) : Portfolio :=
  { p with capital := p.capital - (l.lockedMm + fee), totalLockedMm := p.totalLockedMm + l.lockedMm,
           legs := l :: p.legs }

structure Fill (mid : Nat) (m : Market) (p q : Portfolio) where
  qty : Nat
  margin : Nat
  positive : 0 < qty
  marginFunded : max 1 (qty * m.markPrice * m.mmBps / 10000) ≤ margin
  active : m.phase = .active ∧ p.closed = false ∧ q.closed = false
  room : p.legs.length < 8 ∧ q.legs.length < 8
  fresh : (∀ l ∈ p.legs, l.market ≠ mid) ∧ (∀ l ∈ q.legs, l.market ≠ mid)
  funded : let fee := qty * m.markPrice * m.tradeFeeBps / 10000
           margin + fee ≤ p.capital ∧ margin + fee ≤ q.capital

def Fill.post {i m p q} (f : Fill i m p q) : Rows :=
  let fee := f.qty * m.markPrice * m.tradeFeeBps / 10000
  let l : Leg := ⟨i, true, f.qty, m.markPrice, f.margin, 0⟩
  ⟨[{ m with rewardAccrued := m.rewardAccrued + fee + fee }],
   [p.openLeg l fee], [q.openLeg { l with long := false } fee]⟩

def Leg.loss (l : Leg) (price : Nat) :=
  l.qty * (if l.long then l.entry - price else price - l.entry)
def Leg.gain (l : Leg) (price : Nat) :=
  l.qty * (if l.long then price - l.entry else l.entry - price)

structure Refresh (m : Market) (l : Leg) where
  advance : Nat
  fromGain : advance ≤ l.gain m.markPrice
  coveredLoss : l.loss m.markPrice ≤ l.lockedMm
  reserve : m.insFronted + 2 * advance ≤ m.insurance
  cap : 0 < advance → (m.insFronted + advance) * 10000 ≤ (m.insurance + m.insFronted) * m.maxFrontBps
  available : l.gain m.markPrice - advance + min m.insFronted (l.loss m.markPrice) ≤
    m.realizedPool + m.insFronted - m.totalPosPnl

def Refresh.post {m l} (r : Refresh m l) (p : Portfolio) (xs ys : List Leg) : Rows :=
  let loss := l.loss m.markPrice
  let repay := min m.insFronted loss
  let claim := l.gain m.markPrice - r.advance
  let leg := { l with entry := m.markPrice, lockedMm := l.lockedMm - loss, posPnl := l.posPnl + claim }
  ⟨[{ m with insurance := m.insurance + repay - r.advance, insFronted := m.insFronted - repay + r.advance,
             realizedPool := m.realizedPool + (loss - repay), totalPosPnl := m.totalPosPnl + claim }],
   [{ p with capital := p.capital + r.advance, totalLockedMm := p.totalLockedMm - loss,
             legs := xs ++ leg :: ys }], []⟩

def Portfolio.release (p : Portfolio) (l : Leg) (xs ys : List Leg) (fee : Nat) : Portfolio :=
  { p with capital := p.capital + l.lockedMm - fee, totalLockedMm := p.totalLockedMm - l.lockedMm,
           legs := xs ++ { l with qty := 0, lockedMm := 0 } :: ys }

def liqFee (m : Market) (p : Portfolio) (l : Leg) :=
  min (l.qty * m.markPrice * m.liqFeeBps / 10000) (p.capital + l.lockedMm)

def proRata (shares cash supply : Nat) := shares * cash / supply

theorem proRata_withdrawal_safe {shares supply : Nat} (h : shares ≤ supply) (cash : Nat) :
    proRata shares cash supply ≤ cash := by
  by_cases hz : supply = 0
  · simp [proRata, hz]
  · exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right cash h))
      (by simp [Nat.mul_comm supply cash, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hz)])

inductive Posting (i : Nat) (sig : List Key) : Op → Nat → Rows → Rows → Prop where
  | createMarket (k : Authorities) (price tradeBps liqBps mmBps maxFrontBps : Nat)
      (hp : 0 < price ∧ maxFrontBps ≤ 10000) :
    Posting i sig .createMarket 0 ⟨[], [], []⟩
      ⟨[{ birth := k, keys := k, markPrice := price, tradeFeeBps := tradeBps,
          liqFeeBps := liqBps, mmBps, maxFrontBps }], [], []⟩
  | updateOracle (m : Market) (price : Nat) (auth : Signed sig m.keys.oracleAuth)
      (h : m.phase = .active ∧ 0 < price) : Posting i sig .updateOracle 0 ⟨[m], [], []⟩
        ⟨[{ m with markPrice := price }], [], []⟩
  | initPortfolio (owner : Key) (auth : Signed sig owner) : Posting i sig .initPortfolio 0
      ⟨[], [], []⟩ ⟨[], [{ owner }], []⟩
  | depositCollateral (p : Portfolio) (n payer : Nat) (auth : Signed sig payer)
      (h : p.closed = false ∧ 0 < n) : Posting i sig .depositCollateral n ⟨[], [p], []⟩
        ⟨[], [{ p with capital := p.capital + n }], []⟩
  | withdrawCollateral (p : Portfolio) (n : Nat) (auth : Signed sig p.owner)
      (h : p.closed = false ∧ 0 < n ∧ n ≤ p.capital) : Posting i sig .withdrawCollateral n
        ⟨[], [p], []⟩ ⟨[], [{ p with capital := p.capital - n }], []⟩
  | depositInsurance (m : Market) (n payer : Nat) (auth : Signed sig payer)
      (h : (m.phase = .active ∨ m.phase = .windDown) ∧ 0 < n) : Posting i sig .depositInsurance n
        ⟨[m], [], []⟩ ⟨[{ m with insurance := m.insurance + n }], [], []⟩
  | withdrawInsurance (m : Market) (n : Nat) (auth : Signed sig m.keys.insuranceAuth)
      (h : 0 < n ∧ n + m.insFronted ≤ m.insurance) : Posting i sig .withdrawInsurance n
        ⟨[m], [], []⟩ ⟨[{ m with insurance := m.insurance - n }], [], []⟩
  | depositBuffer (m : Market) (n payer : Nat) (auth : Signed sig payer)
      (h : (m.phase = .active ∨ m.phase = .windDown) ∧ 0 < n) : Posting i sig .depositBuffer n
        ⟨[m], [], []⟩ ⟨[{ m with buffer := m.buffer + n }], [], []⟩
  | withdrawBuffer (m : Market) (n : Nat) (auth : Signed sig m.keys.bufferAuth)
      (h : 0 < n ∧ n ≤ m.buffer) : Posting i sig .withdrawBuffer n
        ⟨[m], [], []⟩ ⟨[{ m with buffer := m.buffer - n }], [], []⟩
  | claimReward (m : Market) (n : Nat) (auth : Signed sig m.keys.rewardRecipient)
      (h : 0 < n ∧ n ≤ m.rewardAccrued) : Posting i sig .claimReward n
        ⟨[m], [], []⟩ ⟨[{ m with rewardAccrued := m.rewardAccrued - n }], [], []⟩
  | refreshLeg (m : Market) (p : Portfolio) (l : Leg) (xs ys : List Leg) (r : Refresh m l)
      (h : p.legs = xs ++ l :: ys ∧ l.market = i ∧ m.phase = .active) :
        Posting i sig .refreshLeg 0 ⟨[m], [p], []⟩ (r.post p xs ys)
  | trade (m : Market) (p q : Portfolio) (f : Fill i m p q)
      (auth : Signed sig p.owner ∧ Signed sig q.owner) :
        Posting i sig .trade 0 ⟨[m], [p], [q]⟩ f.post
  | tradeWithMatcher (m : Market) (p q : Portfolio) (f : Fill i m p q) (ctx : Key)
      (auth : Signed sig p.owner ∧ q.matcher = some ctx ∧ ctx ≠ 0) :
        Posting i sig .tradeWithMatcher 0 ⟨[m], [p], [q]⟩ f.post
  | liquidate (m : Market) (p : Portfolio) (l : Leg) (xs ys : List Leg)
      (h : p.legs = xs ++ l :: ys ∧ l.market = i ∧ 0 < l.qty ∧ m.phase = .active)
      (unhealthy : p.capital + l.lockedMm + l.posPnl < l.qty * m.markPrice * m.mmBps / 10000) :
        Posting i sig .liquidate (liqFee m p l) ⟨[m], [p], []⟩
          ⟨[m], [p.release l xs ys (liqFee m p l)], []⟩
  | clearDeadLeg (m : Market) (p : Portfolio) (l : Leg) (xs ys : List Leg)
      (h : p.legs = xs ++ l :: ys ∧ l.market = i ∧ m.phase = .windDown) :
        Posting i sig .clearDeadLeg 0 ⟨[m], [p], []⟩ ⟨[m], [p.release l xs ys 0], []⟩
  | startWindDown (m : Market) (h : m.phase = .active) : Posting i sig .startWindDown 0
      ⟨[m], [], []⟩ ⟨[{ m with phase := .windDown }], [], []⟩
  | resolveMarket (m : Market) (h : m.phase = .windDown ∧ m.totalPosPnl ≤ m.realizedPool) :
      Posting i sig .resolveMarket 0 ⟨[m], [], []⟩
        ⟨[{ m with phase := .resolved, insFronted := 0, resolvedNum := min m.realizedPool m.totalPosPnl,
                   resolvedDen := m.totalPosPnl }], [], []⟩
  | claimResolved (m : Market) (p : Portfolio) (l : Leg) (xs ys : List Leg)
      (h : p.legs = xs ++ l :: ys ∧ l.market = i ∧ l.qty = 0 ∧ l.lockedMm = 0 ∧ m.phase = .resolved)
      (budget : l.posPnl ≤ m.totalPosPnl ∧ m.resolvedNum ≤ m.resolvedDen ∧ m.insFronted = 0) :
      Posting i sig .claimResolved 0 ⟨[m], [p], []⟩
        ⟨[{ m with realizedPool := m.realizedPool - proRata l.posPnl m.resolvedNum m.resolvedDen,
                   totalPosPnl := m.totalPosPnl - l.posPnl }],
         [{ p with capital := p.capital + proRata l.posPnl m.resolvedNum m.resolvedDen, legs := xs ++ ys }], []⟩
  | closePortfolio (p : Portfolio) (auth : Signed sig p.owner)
      (h : p.closed = false ∧ p.legs = [] ∧ p.capital = 0) : Posting i sig .closeAccount 0
        ⟨[], [p], []⟩ ⟨[], [{ p with closed := true }], []⟩
  | closeMarket (m : Market) (h : m.phase = .resolved ∧ m.insurance + m.realizedPool +
      m.rewardAccrued + m.buffer + m.totalPosPnl + m.insFronted = 0) : Posting i sig .closeAccount 0
        ⟨[m], [], []⟩ ⟨[{ m with phase := .closed }], [], []⟩
  | setMatcher (p : Portfolio) (ctx : Option Key) (auth : Signed sig p.owner) (h : p.closed = false) :
      Posting i sig .setMatcher 0 ⟨[], [p], []⟩ ⟨[], [{ p with matcher := ctx }], []⟩

structure Frame where
  birth : DexKeys
  keys : DexKeys
  buckets : Buckets
  vault : Nat
  tokens : Nat
  lamports : Nat
  mb : List Market
  ma : List Market
  pb : List Portfolio
  between : List Portfolio
  pa : List Portfolio

def Frame.plug (f : Frame) (r : Rows) (cash : Nat) : PureChainState :=
  ⟨true, f.birth, ⟨f.buckets.plus r.totals, f.keys, f.vault + cash⟩,
   f.mb ++ r.ms ++ f.ma, f.pb ++ r.ps ++ f.between ++ r.qs ++ f.pa, f.tokens + cash, f.lamports⟩

def Frame.event (f : Frame) (op : Op) (n : Nat) (sig : List Key) : Event :=
  ⟨op, f.mb.length, f.pb.length, sig, n⟩

inductive PureStep : Event → PureChainState → PureChainState → Prop where
  | initDex (g : Genesis) : PureStep { op := .initDex } g.fresh g.state
  | apply (f : Frame) {op n sig a b} (post : Posting f.mb.length sig op n a b)
      (appendMarket : op = .createMarket → f.ma = [])
      (appendPortfolio : op = .initPortfolio → f.between ++ f.pa = [])
      (flat : op = .resolveMarket → ∀ p ∈ f.pb ++ f.between ++ f.pa,
        ∀ l ∈ p.legs, l.market = f.mb.length → l.qty = 0) :
      PureStep (f.event op n sig) (f.plug a (op.withdrawal n + op.fee n)) (f.plug b (op.inflow n))

private theorem posting_sound {i sig op n a b} (h : Posting i sig op n a b) (good : a.Good) :
    b.Good ∧ b.totals.value + op.withdrawal n + op.fee n = a.totals.value + op.inflow n := by
  cases h
  case' trade m p q f auth => have hf := f.funded
  case' tradeWithMatcher m p q f ctx auth => have hf := f.funded
  case' refreshLeg m p l xs ys r h =>
    have ha := r.available
    have hc := r.coveredLoss
    have hb := r.reserve
  case' claimResolved m p l xs ys h budget =>
    have hp := proRata_withdrawal_safe budget.2.1 l.posPnl
    rw [proRata, Nat.mul_comm] at hp
  all_goals
    simp_all [Rows.Good, Market.Solvent, Portfolio.Exact, Refresh.post, Fill.post,
      Portfolio.openLeg, Portfolio.release, Rows.totals, accountTotals, sumBy, Portfolio.credit,
      Buckets.value, Op.inflow, Op.withdrawal, Op.fee, liqFee, proRata, List.map_append,
      List.sum_append]
  all_goals repeat' apply And.intro
  all_goals first | assumption | omega

private def Frame.Good (f : Frame) :=
  f.keys = f.birth ∧ (∀ m ∈ f.mb ++ f.ma, m.Solvent ∧ m.keys = m.birth) ∧
  (∀ p ∈ f.pb ++ f.between ++ f.pa, p.Exact)

private theorem frame_good {f : Frame} {r : Rows} {n} (h : PureChainGlobalInv (f.plug r n)) :
    f.Good ∧ r.Good := by
  have hm := h.all_markets_pnl_solvent
  have hp := h.all_portfolios_mm_exact
  have hk := h.immutable_authorities
  simp only [Frame.Good, Rows.Good, Frame.plug, List.mem_append] at hm hp hk ⊢
  grind

private theorem frame_totals (f : Frame) (r : Rows) (n : Nat) :
    accountTotals (f.plug r n).markets (f.plug r n).portfolios =
    (accountTotals (f.mb ++ f.ma) (f.pb ++ f.between ++ f.pa)).plus r.totals := by
  simp [Frame.plug, accountTotals, Buckets.plus, Rows.totals, sumBy, List.sum_append,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem plus_cancel {a b c : Buckets} (h : a.plus c = b.plus c) : a = b := by
  cases a
  cases b
  simpa [Buckets.plus] using h

private theorem plus_value (a b : Buckets) : (a.plus b).value = a.value + b.value := by
  simp [Buckets.plus, Buckets.value]
  omega

theorem pureStep_preserves_globalInv {e s t} (step : PureStep e s t) (h : PureChainGlobalInv s) :
    PureChainGlobalInv t := by
  cases step with
  | initDex g => exact genesis_establishes_globalInv g
  | apply f post _ _ _ =>
    obtain ⟨⟨hk, hm, hp⟩, before⟩ := frame_good h
    obtain ⟨⟨hm', hp'⟩, cash⟩ := posting_sound post before
    have totals := h.totals_match_sum_of_accounts
    rw [frame_totals] at totals
    have outside := plus_cancel totals
    have balance := h.dex_buckets_conserved
    have backing := h.vault_backs_dex
    simp only [Frame.plug, plus_value] at balance backing
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, hk, ?_⟩
    · simpa only [Frame.plug, Nat.add_le_add_iff_right] using backing
    · simp only [Frame.plug, plus_value]
      omega
    · rw [frame_totals]
      simp only [Frame.plug, outside]
    all_goals simp only [Frame.plug, List.mem_append] at hm hm' hp hp' ⊢ <;> grind

inductive PureChainTrace (g : Genesis) : List Event → PureChainState → Prop where
  | genesis : PureChainTrace g [{ op := .initDex }] g.state
  | next {es s e t} : PureChainTrace g es s → PureStep e s t → PureChainTrace g (e :: es) t

theorem pureChainTrace_preserves_globalInv {g es s} (tr : PureChainTrace g es s) :
    PureChainGlobalInv s := by
  induction tr with
  | genesis => exact genesis_establishes_globalInv _
  | next _ step ih => exact pureStep_preserves_globalInv step ih

theorem pureChainTrace_vault_never_insolvent {g es s} (tr : PureChainTrace g es s) :
    sumBy (fun p => p.capital + sumBy Leg.lockedMm p.legs) s.portfolios +
    sumBy Market.insurance s.markets + sumBy Market.realizedPool s.markets +
    sumBy Market.rewardAccrued s.markets + sumBy Market.buffer s.markets ≤ s.vaultTokenBalance := by
  have h := pureChainTrace_preserves_globalInv tr
  have cap : sumBy (fun p => p.capital + sumBy Leg.lockedMm p.legs) s.portfolios =
      sumBy Portfolio.credit s.portfolios :=
    congrArg List.sum (List.map_congr_left fun p hp =>
      congrArg (p.capital + ·) (h.all_portfolios_mm_exact p hp).symm)
  rw [cap]
  change (accountTotals s.markets s.portfolios).value ≤ _
  rw [← h.totals_match_sum_of_accounts, h.dex_buckets_conserved]
  exact h.vault_backs_dex

theorem pureStep_immutable_authorities {e s t} (step : PureStep e s t) :
    t.dex.keys = s.dex.keys ∧ (s.markets.map Market.keys).IsPrefix (t.markets.map Market.keys) := by
  cases step with
  | initDex => exact ⟨rfl, List.prefix_refl _⟩
  | apply f post appendMarket _ _ =>
    refine ⟨rfl, ?_⟩
    cases post <;> simp_all [Frame.plug, Fill.post, Refresh.post]

def AuthorizedOutflow (s : PureChainState) (e : Event) : Prop :=
  match e.op with
  | .withdrawCollateral => ∃ p, s.portfolios[e.portfolio]? = some p ∧
      Signed e.signers p.owner ∧ e.amount ≤ p.capital
  | .withdrawInsurance => ∃ m, s.markets[e.market]? = some m ∧
      Signed e.signers m.birth.insuranceAuth ∧ e.amount + m.insFronted ≤ m.insurance
  | .withdrawBuffer => ∃ m, s.markets[e.market]? = some m ∧
      Signed e.signers m.birth.bufferAuth ∧ e.amount ≤ m.buffer
  | .claimReward => ∃ m, s.markets[e.market]? = some m ∧
      Signed e.signers m.birth.rewardRecipient ∧ e.amount ≤ m.rewardAccrued
  | .liquidate => ∃ m p l, s.markets[e.market]? = some m ∧ s.portfolios[e.portfolio]? = some p ∧
      l ∈ p.legs ∧ l.market = e.market ∧ 0 < l.qty ∧ m.phase = .active ∧
      p.capital + l.lockedMm + l.posPnl < l.qty * m.markPrice * m.mmBps / 10000 ∧
      e.amount = liqFee m p l
  | _ => False

theorem pureChainTrace_no_unauthorized_outflow {g es s e t} (tr : PureChainTrace g es s)
    (step : PureStep e s t) (debit : t.vaultTokenBalance < s.vaultTokenBalance) :
    AuthorizedOutflow s e ∧ t.vaultTokenBalance + e.amount = s.vaultTokenBalance := by
  have keys := (pureChainTrace_preserves_globalInv tr).immutable_authorities.2
  cases step with
  | initDex => exact False.elim (Nat.lt_irrefl _ debit)
  | apply f post _ _ _ =>
    simp only [Frame.plug, List.mem_append, or_imp, forall_and] at keys
    have localKeys := keys.1.2
    cases post <;>
      simp [Frame.event, Frame.plug, AuthorizedOutflow, Op.inflow, Op.withdrawal, Op.fee,
        List.append_assoc] at debit ⊢
    all_goals simp_all [Signed] <;> try omega
    case liquidate m p l xs ys h unhealthy =>
      exact ⟨l, by simp [h.2.1, h.2.2.1, unhealthy]⟩

def totalInflows := sumBy (fun e : Event => e.op.inflow e.amount)
def totalWithdrawals := sumBy (fun e : Event => e.op.withdrawal e.amount)
def authorizedFees := sumBy (fun e : Event => e.op.fee e.amount)

theorem pureChainTrace_exact_vault {g es s} (tr : PureChainTrace g es s) :
    s.vaultTokenBalance = g.openingTokens + s.dex.vaultBalance ∧
    s.dex.vaultBalance + totalWithdrawals es + authorizedFees es = totalInflows es := by
  induction tr with
  | genesis => simp [Genesis.state, Genesis.fresh, totalInflows, totalWithdrawals, authorizedFees,
      sumBy, Op.inflow, Op.withdrawal, Op.fee]
  | next tr step ih =>
    cases step with
    | initDex =>
      have h := (pureChainTrace_preserves_globalInv tr).initialized
      simp [Genesis.fresh] at h
    | apply f post _ _ _ =>
      simp only [Frame.event, Frame.plug, totalInflows, totalWithdrawals, authorizedFees,
        sumBy, List.map_cons, List.sum_cons] at ih ⊢
      constructor <;> omega

theorem pureChainTrace_bounty_not_claimable {g es s} (tr : PureChainTrace g es s) :
    PureChainGlobalInv s ∧
    s.vaultTokenBalance = g.openingTokens + s.dex.vaultBalance ∧
    (accountTotals s.markets s.portfolios).value + totalWithdrawals es + authorizedFees es =
      totalInflows es ∧
    totalWithdrawals es + authorizedFees es ≤ totalInflows es ∧
    totalWithdrawals es ≤ totalInflows es + authorizedFees es := by
  have h := pureChainTrace_preserves_globalInv tr
  obtain ⟨surplus, balance⟩ := pureChainTrace_exact_vault tr
  rw [← h.totals_match_sum_of_accounts, h.dex_buckets_conserved]
  exact ⟨h, surplus, balance, by omega, by omega⟩

theorem late_depositor_insurance_floor (m : Market) (amount supply bps : Nat)
    (hS : 0 < supply) (hNav : 0 < m.insurance + m.insFronted)
    (hCap : m.insFronted * 10000 ≤ (m.insurance + m.insFronted) * bps) :
    let nav := m.insurance + m.insFronted
    let minted := amount * supply / nav
    let cash := m.insurance + amount
    let supply' := supply + minted
    let payout := proRata minted cash supply'
    (minted * nav * (10000 - bps)) / (10000 * supply) ≤ payout ∧
    payout ≤ cash ∧ amount * supply < (minted + 1) * nav := by
  intro nav minted cash supply' payout
  have issued : minted * nav ≤ amount * supply := Nat.div_mul_le_self _ _
  have dilution : nav * supply' ≤ (cash + m.insFronted) * supply := by grind
  have cap := Nat.le_trans hCap (Nat.mul_le_mul_right bps (show nav ≤ cash + m.insFronted by omega))
  have backing : (cash + m.insFronted) * (10000 - bps) ≤ cash * 10000 :=
    by
      rw [Nat.mul_sub, Nat.add_mul]
      omega
  have scaled : (minted * nav * (10000 - bps)) * supply' ≤ (10000 * supply) * (minted * cash) := by
    have := Nat.mul_le_mul_right (minted * (10000 - bps)) dilution
    have := Nat.mul_le_mul_right (minted * supply) backing
    grind
  have hs' : 0 < supply' := Nat.lt_of_lt_of_le hS (Nat.le_add_right _ _)
  refine ⟨?_, proRata_withdrawal_safe (Nat.le_add_left _ _) cash, ?_⟩
  · have denom : 0 < 10000 * supply := by omega
    simpa only [payout, proRata, Nat.mul_div_mul_right _ _ hs', Nat.mul_div_mul_left _ _ denom]
      using Nat.div_le_div_right (c := (10000 * supply) * supply') scaled
  · simpa only [Nat.add_mul, Nat.one_mul] using Nat.lt_div_mul_add (a := amount * supply) hNav

theorem pureStep_late_depositor_floor {s t e} (step : PureStep e s t) (deposit : e.op = .depositInsurance)
    {m : Market} (atSlot : s.markets[e.market]? = some m) (supply : Nat) (hS : 0 < supply)
    (active : m.phase = .active) (hNav : 0 < m.insurance + m.insFronted)
    (cap : m.insFronted * 10000 ≤ (m.insurance + m.insFronted) * m.maxFrontBps) :
    ∃ m', t.markets[e.market]? = some m' ∧ m'.phase = .active ∧ m'.insurance = m.insurance + e.amount ∧
      let nav := m.insurance + m.insFronted
      let minted := e.amount * supply / nav
      let payout := proRata minted m'.insurance (supply + minted)
      minted * nav * (10000 - m.maxFrontBps) / (10000 * supply) ≤ payout ∧ payout ≤ m'.insurance ∧
      e.amount * supply < (minted + 1) * nav := by
  cases step with
  | initDex => cases deposit
  | apply f post _ _ _ =>
    cases post <;> simp [Frame.event] at deposit
    case depositInsurance =>
      simp [Frame.plug, Frame.event, List.append_assoc] at atSlot ⊢
      subst m
      exact ⟨active, rfl, late_depositor_insurance_floor _ _ supply _ hS hNav cap⟩

theorem pureStep_proRata_insurance_withdrawal {s t e} (step : PureStep e s t)
    (withdraw : e.op = .withdrawInsurance) {m : Market} (atSlot : s.markets[e.market]? = some m)
    {burn supply : Nat} (shares : burn ≤ supply) (price : e.amount = proRata burn m.insurance supply) :
    ∃ m', t.markets[e.market]? = some m' ∧ m'.insurance + e.amount = m.insurance ∧
      m.insurance * (supply - burn) ≤ m'.insurance * supply := by
  have paid := Nat.div_mul_le_self (burn * m.insurance) supply
  have bounded := proRata_withdrawal_safe shares m.insurance
  cases step with
  | initDex => cases withdraw
  | apply f post _ _ _ =>
    cases post <;> simp [Frame.event] at withdraw
    case withdrawInsurance =>
      simp [Frame.plug, Frame.event, List.append_assoc] at atSlot price ⊢
      subst m
      rw [price]
      refine ⟨by omega, ?_⟩
      rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm _ burn]
      exact Nat.sub_le_sub_left paid _

theorem pureChainTrace_collateral_roundtrip (g : Genesis) (owner amount : Nat)
    (key : owner ≠ 0) (positive : 0 < amount) :
    ∃ es s, PureChainTrace g es s ∧ es.map (fun e => e.op.code) = [7, 6, 5, 0] ∧
      totalInflows es = amount ∧ totalWithdrawals es = amount ∧ s.vaultTokenBalance = g.openingTokens := by
  let f : Frame := ⟨g.keys, g.keys, {}, 0, g.openingTokens, max g.vaultLamports 2039280, [], [], [], [], []⟩
  let p : Portfolio := { owner }
  have signed : Signed [owner] owner := ⟨key, by simp⟩
  have create := PureStep.apply f (Posting.initPortfolio owner signed) (by simp [f]) (by simp [f]) (by simp [f])
  have deposit := PureStep.apply f (Posting.depositCollateral p amount owner signed ⟨rfl, positive⟩)
    (by simp [f]) (by simp [f]) (by simp [f])
  let funded := { p with capital := p.capital + amount }
  have withdraw := PureStep.apply f (Posting.withdrawCollateral funded amount signed
    ⟨rfl, positive, by simp [funded, p]⟩) (by simp [f]) (by simp [f]) (by simp [f])
  have tr := ((PureChainTrace.genesis (g := g)).next create).next deposit
  exact ⟨_, _, tr.next withdraw,
    rfl, by simp [f, Frame.event, totalInflows, sumBy, Op.inflow],
    by simp [f, Frame.event, totalWithdrawals, sumBy, Op.withdrawal], rfl⟩

end Percolator.Verify.PureChainInvariants
