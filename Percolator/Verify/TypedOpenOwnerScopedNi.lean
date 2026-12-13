import Percolator.Verify.TypedCoreOwnerScopedNi
import Percolator.Verify.TypedCoreExactRules

/-!
Per-op open-portfolio rule deltas across all 21 Core operations.

`TypedOpenOwnerScopedHistory.lean` composes these deltas into exhaustive dispatch,
`OwnerScopedStep`, arbitrary finite `OwnerScopedHistory`, and flat recovery.

Closing another account can credit this portfolio as the destination without its owner's signature.
The exact destination-credit theorem below proves data preservation and nondecreasing lamports.
A side-flat leg with zero positive PnL can still be active and can be cleared by a resolved claim.
The stronger `allLegsInactive` predicate excludes this release case entirely.

Deposits need no portfolio-owner signature. Matcher quotes have an unconditional directional
limit rule. Zero-limit fills use Core's spread clamp. Explicit limits permit the wide-close path.
Flat recovery retains nondelegation: a delegated flat portfolio can participate in matcher trades.
-/
namespace Percolator.Verify.TypedOpenOwnerScopedNi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open TypedCoreExactRules TypedVaultSpecs

/-- Exact collateral-credit rule, including all header fields and all eight leg records.
The natural-number equation rules out wrapping credits. No owner-signature premise occurs. -/
def PositiveCollateralDelta (before after : ChainAcct) (amount : UInt64) : Prop :=
  0 < amount.toNat ∧ after.owner = before.owner ∧ after.data.size = before.data.size ∧
  pflOf after = {pflOf before with capital := (pflOf before).capital + amount} ∧
  (pflOf after).capital.toNat = (pflOf before).capital.toNat + amount.toNat ∧
  ∀ j : Fin 8, legOf after j = legOf before j

/-- Rent-reclaim credits preserve every portfolio data byte and cannot debit lamports. -/
def LamportCreditOnly (before after : ChainAcct) : Prop :=
  after.data = before.data ∧ after.owner = before.owner ∧ before.lamports ≤ after.lamports

/-- The stronger flatness predicate excludes active pending claims as well as positions. -/
def allLegsInactive (account : ChainAcct) : Prop :=
  ∀ j : Fin 8, (legOf account j).active = 0

/-- A live portfolio with its DEX and authority fixed, allowing arbitrary legs and delegation. -/
def OpenPortfolioAt (progId dexKey ownerKey : Pubkey) (db : AccountDb) (pflKey : Pubkey) : Prop :=
  ∃ a, db.accts pflKey = some a ∧ IsPflAcct progId a ∧
    (pflOf a).dex = dexKey ∧ (pflOf a).owner = ownerKey

/-- Account lookup equality transports open portfolios without a flatness assumption. -/
theorem OpenPortfolioAt.of_lookup_eq
    {p d o k : Pubkey} {c post : AccountDb} (portfolio : OpenPortfolioAt p d o c k)
    (same : post.accts k = c.accts k) : OpenPortfolioAt p d o post k := by
  obtain ⟨a, lookup, fields⟩ := portfolio
  exact ⟨a, same.trans lookup, fields⟩

/-- Runtime ownership and every portfolio byte survive a lamport-only credit. -/
theorem OpenPortfolioAt.of_lamportCreditOnly
    {p d o k : Pubkey} {c post : AccountDb} {before after : ChainAcct}
    (portfolio : OpenPortfolioAt p d o c k) (lookup : c.accts k = some before)
    (committed : post.accts k = some after) (credit : LamportCreditOnly before after) :
    OpenPortfolioAt p d o post k := by
  obtain ⟨a, old, fields⟩ := portfolio
  cases Option.some.inj (old.symm.trans lookup)
  refine ⟨after, committed, ?_⟩
  simpa only [IsPflAcct, pflOf, credit.1, credit.2.1] using fields

/-- The unsigned positive collateral rule transports the open portfolio's exact identity. -/
theorem OpenPortfolioAt.of_positiveCollateralDelta
    {p d o k : Pubkey} {c post : AccountDb} {before after : ChainAcct} {amount : UInt64}
    (portfolio : OpenPortfolioAt p d o c k) (lookup : c.accts k = some before)
    (committed : post.accts k = some after) (credit : PositiveCollateralDelta before after amount) :
    OpenPortfolioAt p d o post k := by
  obtain ⟨a, old, live, dex, owner⟩ := portfolio
  cases Option.some.inj (old.symm.trans lookup)
  obtain ⟨_, runtimeOwner, size, header, _, _⟩ := credit
  refine ⟨after, committed, ⟨runtimeOwner.trans live.1, size.trans live.2.1, ?_⟩, ?_, ?_⟩
  · exact (congrArg PortfolioHeader.magic header).trans live.2.2
  · exact (congrArg PortfolioHeader.dex header).trans dex
  · exact (congrArg PortfolioHeader.owner header).trans owner

/-- A tick stutters on the complete portfolio account, including its lamports. -/
theorem openPortfolio_tick_delta
    {c post : AccountDb} {key : Pubkey} {before : ChainAcct}
    (accounts : post.accts = c.accts) (lookup : c.accts key = some before) :
    ∃ after, post.accts key = some after ∧ after = before := by
  exact ⟨before, accounts ▸ lookup, rfl⟩

/-- Foreign programs can credit an open portfolio's lamports, preserving the complete data array.
The exact account equation also preserves the key and executable flag. -/
theorem openPortfolio_externalTx_delta
    {w : TypedWorld} {c post : AccountDb} {ext key : Pubkey} {before : ChainAcct}
    (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c post)
    (lookup : c.accts key = some before) (owned : before.owner = w.progId) :
    ∃ after, post.accts key = some after ∧ LamportCreditOnly before after ∧
      after = {before with lamports := after.lamports} := by
  obtain ⟨lamports, monotone, committed⟩ :=
    ProgramAgaveStep.externalTx_preserves_progOwned ne step lookup owned
  exact ⟨{before with lamports := lamports}, committed,
    ⟨rfl, rfl, UInt64.le_iff_toNat_le.mpr monotone⟩, rfl⟩

/-- Every foreign-program transaction preserves an open portfolio and its exact authority. -/
theorem OpenPortfolioAt.of_external
    {w : TypedWorld} {c post : AccountDb} {ext owner key : Pubkey}
    (portfolio : OpenPortfolioAt w.progId w.dexKey owner c key) (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c post) :
    OpenPortfolioAt w.progId w.dexKey owner post key := by
  obtain ⟨before, lookup, live, dex, authority⟩ := portfolio
  obtain ⟨after, committed, credit, _⟩ := openPortfolio_externalTx_delta ne step lookup live.1
  exact OpenPortfolioAt.of_lamportCreditOnly ⟨before, lookup, live, dex, authority⟩ lookup committed credit

/-- Byte preservation fixes both the stored authority and every leg record. -/
theorem lamportCreditOnly_preserves_portfolio
    {before after : ChainAcct} (credit : LamportCreditOnly before after) :
    after.owner = before.owner ∧ (pflOf after).owner = (pflOf before).owner ∧
    ∀ j : Fin 8, legOf after j = legOf before j := by
  refine ⟨credit.2.1, ?_, ?_⟩
  · exact congrArg (fun bytes => (PortfolioHeader.readBytes bytes).owner) credit.1
  · intro j
    exact congrArg (fun bytes => portfolioLayout.readSlotBytes bytes j) credit.1

/-- The three account effects allowed by the requested stronger flat recovery statement.
This relation is separate from a classification of arbitrary compiled Core transactions. -/
inductive FlatRecoveryRuleDelta : ChainAcct → ChainAcct → Prop where
  | stutter {before after : ChainAcct} (same : after = before) : FlatRecoveryRuleDelta before after
  | lamportCreditOnly {before after : ChainAcct} (credit : LamportCreditOnly before after) :
      FlatRecoveryRuleDelta before after
  | unsignedDeposit {before after : ChainAcct} (amount : UInt64)
      (credit : PositiveCollateralDelta before after amount) : FlatRecoveryRuleDelta before after

/-- All three recovery effects preserve both owners and every leg, without a flatness assumption. -/
theorem flatRecoveryRuleDelta_preserves_owner_and_legs
    {before after : ChainAcct} (delta : FlatRecoveryRuleDelta before after) :
    after.owner = before.owner ∧ (pflOf after).owner = (pflOf before).owner ∧
    ∀ j : Fin 8, legOf after j = legOf before j := by
  cases delta with
  | stutter same => exact same ▸ ⟨rfl, rfl, fun _ => rfl⟩
  | lamportCreditOnly credit => exact lamportCreditOnly_preserves_portfolio credit
  | unsignedDeposit _ credit =>
    refine ⟨credit.2.1, ?_, credit.2.2.2.2.2⟩
    simpa only using congrArg PortfolioHeader.owner credit.2.2.2.1

/-- Inactive leg slots remain byte-for-byte identical under the recovery relation. -/
theorem flatRecoveryRuleDelta_preserves_inactive
    {before after : ChainAcct} (delta : FlatRecoveryRuleDelta before after)
    (inactive : allLegsInactive before) : allLegsInactive after := by
  intro j
  rw [(flatRecoveryRuleDelta_preserves_owner_and_legs delta).2.2 j]
  exact inactive j

/-- Successful compiled deposits obey the exact positive credit rule even for open portfolios.
The returned bundle identifies the actual depositing portfolio, rather than an assumed target. -/
theorem depositCollateral_exact_delta
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid cpi)
    (ne2022 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid cpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas sg ix pid 7, ∃ after : ChainAcct,
      (commitTx c metas sg post).accts (b.key 1) = some after ∧
      PositiveCollateralDelta (b.acct 1) after (byteArrayReadU64 ix 1) := by
  obtain ⟨b, _, positive, _, _, _, result, legs, noWrap⟩ :=
    handleDepositCollateral_complete_noWrap bounds policy ne2022 run
  obtain ⟨after, committed, owner, size, header⟩ := result.1.stateCommit
  change pflOf after = {pflOf (b.acct 1) with
    capital := (pflOf (b.acct 1)).capital + byteArrayReadU64 ix 1} at header
  obtain ⟨after', committed', sameLegs⟩ := legs
  have same : after = after' := Option.some.inj (committed.symm.trans committed')
  refine ⟨b, after, committed, UInt64.lt_iff_toNat_lt.mp positive, owner, size, header, ?_, ?_⟩
  · rw [header]
    exact MathAuto.toNat_add_eq noWrap
  · intro j
    rw [same]
    exact sameLegs j j.isLt

/-- In particular an unsigned deposit can strictly increase capital while losing no legs. -/
theorem positiveCollateralDelta_strict {before after : ChainAcct} {amount : UInt64}
    (delta : PositiveCollateralDelta before after amount) :
    (pflOf before).capital.toNat < (pflOf after).capital.toNat ∧
    (pflOf after).owner = (pflOf before).owner ∧
    (∀ j : Fin 8, legOf after j = legOf before j) := by
  obtain ⟨positive, _, _, header, capital, legs⟩ := delta
  refine ⟨?_, ?_, legs⟩
  · omega
  · simpa only using congrArg PortfolioHeader.owner header

/-- A convenient projection of the actual matcher return buffer. -/
def matcherPrice (s : SvmState) (ctx : Ptr) (i : UInt64) : UInt64 :=
  s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0)

def matcherLimit (s : SvmState) (ctx : Ptr) (i : UInt64) : UInt64 :=
  s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10))

def matcherBuy (s : SvmState) (ctx : Ptr) (i : UInt64) : UInt8 :=
  let ix := s.readU64 (ctx + 0)
  let mode := s.readU8 (ix + (2 + i * 18))
  let long := s.readU8 (ix + (2 + i * 18 + 1))
  if (mode != 1 && long != 0) || (mode == 1 && long == 0) then 1 else 0

/-- The directional limit checked by Core, without an invented mark-clamp premise. -/
def MatcherLimitRule (s : SvmState) (ctx : Ptr) (i : UInt64) : Prop :=
  0 < (matcherPrice s ctx i).toNat ∧ matcherPrice s ctx i ≤ MAX_PRICE ∧
  (matcherLimit s ctx i ≠ 0 → matcherBuy s ctx i ≠ 0 →
    matcherPrice s ctx i ≤ matcherLimit s ctx i) ∧
  (matcherLimit s ctx i ≠ 0 → matcherBuy s ctx i = 0 →
    matcherLimit s ctx i ≤ matcherPrice s ctx i)

/-- Unconditional limit rule at every successful, visited matcher loop step. -/
theorem matcher_fill_actual_limit
    {d taker lp ctx : Ptr} {i : UInt64} {s post : SvmState}
    (run : settleMatcherOffersLoop d taker lp ctx i s = .ok () post)
    (visited : i < MAX_LEGS ∧ i < s.readU64 (ctx + 24)) :
    MatcherLimitRule s ctx i := by
  have facts := ((settleMatcherOffersLoop_leg_step run).1 visited).1
  obtain ⟨positive, bounded, _, _, buy, sell⟩ := facts
  exact ⟨positive, bounded, buy, sell⟩

/-- Natural-number distance avoids unsigned subtraction wrapping in band statements. -/
def priceDistance (a b : UInt64) : Nat :=
  if a.toNat ≤ b.toNat then b.toNat - a.toNat else a.toNat - b.toNat

/-- The numeric spread band at the market state used by Core's spread call. -/
def AuthorizedMatcherBand (s : SvmState) (ctx : Ptr) (i : UInt64) (market : Market) : Prop :=
  priceDistance (matcherPrice s ctx i) market.markPrice ≤
    market.markPrice.toNat * (market.imBps - market.mmBps).toNat / BPS_DEN.toNat

/-- Convert the compiled unsigned spread check to a natural-number price-distance bound. -/
theorem clamped_spread_price_band
    {m long short : Ptr} {qty price : UInt64} {s post : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (positive : price ≠ 0)
    (run : applyExecSpread m long short qty price true s = .ok () post) :
    priceDistance price (Market.read s m).markPrice ≤
      (Market.read s m).markPrice.toNat *
        ((Market.read s m).imBps - (Market.read s m).mmBps).toNat / BPS_DEN.toNat := by
  rcases applyExecSpread_clamp_band m long short qty price s post room run with zero | same | band
  · exact (positive zero).elim
  · simp only [priceDistance, same, Nat.le_refl, ↓reduceIte, Nat.sub_self]
    exact Nat.zero_le _
  · by_cases above : price > (Market.read s m).markPrice
    · rw [ite_eq_left above, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)] at band
      have lt := UInt64.lt_iff_toNat_lt.mp above
      simpa only [priceDistance, ite_eq_right (by omega : ¬ price.toNat ≤
        (Market.read s m).markPrice.toNat)] using band
    · have le : price ≤ (Market.read s m).markPrice := by
        apply UInt64.le_iff_toNat_le.mpr
        have notAbove : ¬ (Market.read s m).markPrice.toNat < price.toNat :=
          fun h => above (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      rw [ite_eq_right above, UInt64.toNat_sub_of_le _ _ le] at band
      simpa only [priceDistance, ite_eq_left (UInt64.le_iff_toNat_le.mp le)] using band

/-- At an actual zero-limit fill, the compiled spread check implies the band.
The market is read at the spread call, rather than at an unrelated transaction endpoint. -/
theorem matcher_fill_zero_limit_band
    {d taker lp ctx m long short : Ptr} {i qty : UInt64} {s post spreadState : SvmState}
    (run : settleMatcherOffersLoop d taker lp ctx i s = .ok () post)
    (visited : i < MAX_LEGS ∧ i < s.readU64 (ctx + 24))
    (room : 8 ≤ spreadState.stackSp.toNat)
    (zero : matcherLimit s ctx i = 0)
    (clamped : matcherLimit s ctx i = 0 → ∃ spreadPost,
      applyExecSpread m long short qty (matcherPrice s ctx i) true spreadState = .ok () spreadPost) :
    MatcherLimitRule s ctx i ∧ AuthorizedMatcherBand s ctx i (Market.read spreadState m) := by
  have limit := matcher_fill_actual_limit run visited
  refine ⟨limit, ?_⟩
  obtain ⟨spreadPost, spreadRun⟩ := clamped zero
  apply clamped_spread_price_band room ?_ spreadRun
  intro priceZero
  have positive := limit.1
  rw [priceZero] at positive
  exact (Nat.lt_irrefl 0) positive

/-- The exact fee formula always respects the available capital-plus-lock bound. -/
theorem liquidation_exact_fee_bounded (closeEff mark feeBps available : Nat) :
    liqFeeExact closeEff mark feeBps available ≤ available :=
  Nat.min_le_right _ _

/-- The exact compiled liquidation trigger, including its shortfall alternative.
Replacing this disjunction by only `equity < MM` would drop a compiled branch. -/
def LiquidationTrigger (capital : UInt64) (leg : Leg) (shortfall : UInt64) : Prop :=
  0 < shortfall.toNat ∨
    capital.toNat + leg.lockedMm.toNat + leg.posPnl.toNat < leg.cachedMm.toNat

/-- Extract the trigger, exact fee, and its availability bound from the compiled liquidation.
The call states and fee transfer are those in `LiqHead` and `LiqExtras`. -/
theorem liquidation_trigger_fee_and_bound
    {input : Ptr} {s post : SvmState} (room : StackRoom s 2048)
    (frames : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s →
      TypedLiqMode1.checkDMP dex mkt victim pid s = .ok () s →
      PFrame dex.dataPtr mkt.dataPtr victim.dataPtr)
    (run : handleLiquidate input s = .ok () post) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB idx slot mid sf freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg ix pid mode side n rawB idx
        slot mid sf freshCtx sIn sSettle sD4 sFresh ∧
      LiqExtras dex mkt victim liqTok mint vault tokProg pid mode side n reqQty rawB idx slot mid
        sf freshCtx sSettle sFresh post ∧
      LiquidationTrigger (PortfolioHeader.read sSettle victim.dataPtr).capital
        (Leg.read sSettle (legPtrAt victim.dataPtr idx)) sf ∧
      (∀ closeEff : Nat, liqFeeExact
        closeEff (Market.read sFresh mkt.dataPtr).markPrice.toNat
        (Market.read sFresh mkt.dataPtr).liqFeeBps.toNat
        ((PortfolioHeader.read sSettle victim.dataPtr).capital.toNat +
          (Leg.read sSettle (legPtrAt victim.dataPtr idx)).lockedMm.toNat) ≤
        (PortfolioHeader.read sSettle victim.dataPtr).capital.toNat +
          (Leg.read sSettle (legPtrAt victim.dataPtr idx)).lockedMm.toNat) := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid, mode, side, n, reqQty,
    rawB, idx, slot, mid, sf, freshCtx, sIn, sSettle, sD4, sFresh, head, extras, _⟩ :=
    handleLiquidate_trigger_and_exact_fee room frames run
  exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid, mode, side, n, reqQty,
    rawB, idx, slot, mid, sf, freshCtx, sIn, sSettle, sD4, sFresh, head, extras,
    extras.1, fun _ => liquidation_exact_fee_bounded _ _ _ _⟩

/-- Settlement preserves every sibling leg even when the portfolio has eight open legs.
Bankruptcy permission is explicit, and the bookkeeping conclusion is the existing kernel spec.
This does not strengthen that spec into an unproved capital-debit formula. -/
theorem settlement_rule_and_sibling_frame
    {d m p idx : Ptr} (frame : PFrame d m p) (index : idx.toNat < 8)
    (slot : UInt64) (bankrupt : Bool) {s post : SvmState} {shortfall : UInt64}
    (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p idx slot bankrupt s = .ok shortfall post) :
    MainConcl d m p (legPtrAt p idx) s post
      (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) shortfall ∧
    (shortfall ≠ 0 → bankrupt = true) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      Leg.read post (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨loss, winner⟩ :=
    TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p idx bankrupt
  have core := settleAndRefreshLeg_core frame index slot bankrupt s post shortfall
    rfl rfl rfl rfl room loss winner run
  have spec := settleAndRefreshLeg_spec frame index slot bankrupt s post shortfall
    rfl rfl rfl rfl room loss winner run
  exact ⟨core.1, core.2, spec.2.2⟩

/-- Permissionless refreshes which disallow bankruptcy cannot return a positive shortfall. -/
theorem settlement_without_bankruptcy_has_zero_shortfall
    {d m p idx : Ptr} (frame : PFrame d m p) (index : idx.toNat < 8)
    (slot : UInt64) {s post : SvmState} {shortfall : UInt64} (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p idx slot false s = .ok shortfall post) : shortfall = 0 := by
  have permission := (settlement_rule_and_sibling_frame frame index slot false room run).2.1
  by_cases zero : shortfall = 0
  · exact zero
  · exact Bool.noConfusion (permission zero)

/-- Exact writes of the `optFlag = 2` refresh tail. This branch does not call settlement.
The portfolio header is unchanged, and only the selected leg's two probe fields change. -/
theorem refresh_probe_exact_tail
    {d m p idx : Ptr} {slot : UInt64} {s marked post : SvmState}
    (frame : PFrame d m p) (index : idx.toNat < 8)
    (mark : Leg.set_bankruptMark (legPtrAt p idx) 1 s = .ok () marked)
    (stamp : Leg.set_lastRefreshSlot (legPtrAt p idx) slot marked = .ok () post) :
    PortfolioHeader.read post p = PortfolioHeader.read s p ∧
    Leg.read post (legPtrAt p idx) =
      {Leg.read s (legPtrAt p idx) with bankruptMark := 1, lastRefreshSlot := slot} ∧
    ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      Leg.read post (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  have f := frame.leg index
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl mark
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl stamp
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p idx) _ _ _ _)
  have c1 := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
  have c2 := c1.wL f (by decide) (by decide) (c1.rl ▸ r2) w2
  refine ⟨c2.rh, ?_, ?_⟩
  · rw [r2, r1]
  · intro j hj ne
    exact Ctx.other_leg frame index hj (Ne.symm ne) c2

/-- The exact pro-rata resolved-claim payout, including the compiled zero-denominator branch. -/
def resolvedClaimPayout (positivePnl numerator denominator : UInt64) : Nat :=
  if denominator = 0 ∨ positivePnl = 0 then 0
  else positivePnl.toNat * numerator.toNat / denominator.toNat

/-- The payout expression used inside `handleClaimResolved` computes the floor pro-rata amount.
Its arguments are read before clearing the claim, so zero payout does not imply zero claim loss. -/
theorem resolved_claim_payout_exact
    {positivePnl numerator denominator pay : UInt64} {s post : SvmState}
    (room : 8 ≤ s.stackSp.toNat)
    (run : (if denominator == 0 || positivePnl == 0 then pure 0
      else LeanSVM.Math.mulDiv64 positivePnl numerator denominator) s = .ok pay post) :
    pay.toNat = resolvedClaimPayout positivePnl numerator denominator := by
  by_cases zero : denominator = 0 ∨ positivePnl = 0
  · have guard : (denominator == 0 || positivePnl == 0) = true := by simpa using zero
    simp only [guard, ↓reduceIte] at run
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp run
    simp only [resolvedClaimPayout, zero, ↓reduceIte, UInt64.toNat_zero]
  · have guard : (denominator == 0 || positivePnl == 0) = false := by simpa using zero
    simp only [guard, Bool.false_eq_true, ↓reduceIte] at run
    simpa only [resolvedClaimPayout, zero, ↓reduceIte] using
      (MathAuto.mulDiv64_lift room run).2.1

/-- Oracle-side funding updates are specified separately from portfolio settlement.
The market `k` deltas are `OracleRules`, not an immediate victim-portfolio debit. -/
theorem oracle_funding_and_snap_rule
    {input : Ptr} {s post : SvmState}
    (room : StackRoom s 400) (nonzero : s.stackSp - 40 ≠ 0)
    (run : Core.SimpleOps.handleUpdateOracle input s = .ok () post) :
    ∃ (market authority : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      TypedAccounts.Lifecycle.UpdateOracleAccs.unpack input s = .ok (market, authority, ix, pid) s ∧
      (SpanValid market.dataPtr Market.size → SpanValid ix.ptr ix.len →
        OracleRules s ix (Market.read s market.dataPtr) (Market.read post market.dataPtr)) :=
  handleUpdateOracle_funding_and_snap input s post room.1 room.2 nonzero run

/-- Read-only/nonmatching transaction metas give exact account stutter, independently of leg count. -/
theorem readonly_portfolio_stutter
    {c : AccountDb} {pid key : Pubkey} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler}
    (readonly : ∀ m ∈ metas, m.isWritable = true → m.key ≠ key) :
    (executeChainTxnWithCpi c pid Core.dispatch metas sg ix cpi).accts key = c.accts key := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid cpi) with
  | err _ _ => rfl
  | ok value post =>
    cases value
    refine commitTx_readOnly_eq c metas sg post ?_
    unfold metaIsWritable
    apply Bool.eq_false_iff.mpr
    intro writable
    obtain ⟨m, member, both⟩ := List.any_eq_true.mp writable
    obtain ⟨keyEq, writeEq⟩ := Bool.and_eq_true_iff.mp both
    exact readonly m member writeEq (eq_of_beq keyEq)

/-- The Core read-only route transports an open portfolio even when its owner signs elsewhere. -/
theorem openPortfolio_readonly_delta
    {c : AccountDb} {pid key : Pubkey} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {before : ChainAcct}
    (readonly : ∀ m ∈ metas, m.isWritable = true → m.key ≠ key)
    (lookup : c.accts key = some before) :
    ∃ after, (executeChainTxnWithCpi c pid Core.dispatch metas sg ix cpi).accts key = some after ∧
      after = before := by
  exact ⟨before, (readonly_portfolio_stutter readonly).trans lookup, rfl⟩

/-- The signature on a closure belongs to the source authority. Its destination can be a victim
portfolio. A positive source balance makes the destination fail whole-account stutter. -/
theorem closeAccount_destination_credit_not_stutter
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleCloseAccount ACC_MEM_LO
      (serializeTx c metas sg ix pid) = .ok () post) :
    ∃ b : Core.SimpleOps.CloseAccountAccs.Bundle c metas sg ix pid,
      b.authorityKey ∈ sg ∧ b.accKey ≠ b.destKey ∧
      ∀ before : ChainAcct, c.accts b.destKey = some before →
        0 < (c.acctOrEmpty b.accKey).lamports.toNat →
        (commitTx c metas sg post).accts b.destKey ≠ c.accts b.destKey := by
  obtain ⟨b, signed, distinct, ⟨src, dst, _, dest, _, credit⟩, _⟩ :=
    TypedSimpleSpecs.handleCloseAccount_spec bounds run
  refine ⟨b, signed, distinct, ?_⟩
  intro before lookup positive equal
  have same : dst = before := Option.some.inj (dest.symm.trans (equal.trans lookup))
  have old : c.acctOrEmpty b.destKey = before := by simp only [Chain.acctOrEmpty, lookup]
  rw [same, old] at credit
  omega

/-- The compiled closure's destination gets an exact non-wrapping lamport credit.
Its data and runtime owner are unchanged even when the destination is an open portfolio. -/
theorem closeAccount_destination_lamportCreditOnly
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleCloseAccount ACC_MEM_LO
      (serializeTx c metas sg ix pid) = .ok () post) :
    ∃ b : Core.SimpleOps.CloseAccountAccs.Bundle c metas sg ix pid,
      b.authorityKey ∈ sg ∧ b.accKey ≠ b.destKey ∧
      ∀ before : ChainAcct, c.accts b.destKey = some before → ∃ after : ChainAcct,
        (commitTx c metas sg post).accts b.destKey = some after ∧
        LamportCreditOnly before after ∧
        after.lamports.toNat = (c.acctOrEmpty b.accKey).lamports.toNat + before.lamports.toNat := by
  obtain ⟨b, signed, distinct, _, wi, wj, _, size, sizes, len, fits, tail⟩ :=
    TypedSimpleSpecs.closeAccount_effect bounds run
  obtain ⟨⟨_, dest, _, committed, _, amount⟩, mid, memory, lamports, _⟩ :=
    TypedSimpleSpecs.closeTail b.tx b.acc_nonDup b.dest_canon_nonDup
      (fun eq => distinct ((congrArg b.tx.key eq).trans b.dest_canon_key)) wi wj len fits
      (sizes.elim (fun eq => eq ▸ by decide) (fun eq => eq ▸ by decide)) b.dest_canon_key tail
  have avoidData : AgaveAuto.SlotsAvoid c metas sg (· ≠ b.destKey) (b.tx.inDirtyDataSlots [0]) := by
    apply AgaveAuto.SlotsAvoid.of_dirtyDataSlots
    intro j member
    have eq : j = 0 := Fin.ext (List.mem_singleton.mp member)
    exact eq ▸ distinct
  have avoid := avoidData.union
    ((TypedSimpleWire.lamports_avoid b.tx b.dest_canon_nonDup).union
      (TypedSimpleWire.lamports_avoid b.tx b.acc_nonDup))
  have frame := AgaveAuto.accountFrame_of_avoid bounds rfl (memory.trans lamports) avoid
  refine ⟨b, signed, distinct, ?_⟩
  intro before lookup
  obtain ⟨after, committed', owner, data, _⟩ := frame.present b.destKey before (by simp) lookup
  have same : after = dest := Option.some.inj (committed'.symm.trans committed)
  have old : c.acctOrEmpty b.destKey = before := by simp only [Chain.acctOrEmpty, lookup]
  change dest.lamports.toNat =
    (c.acctOrEmpty b.accKey).lamports.toNat + (c.acctOrEmpty b.destKey).lamports.toNat at amount
  rw [← same, old] at amount
  refine ⟨after, committed', ⟨data, owner, ?_⟩, amount⟩
  apply UInt64.le_iff_toNat_le.mpr
  omega

/-- Closing a portfolio itself requires its owner's signature. The exclusion is independent of
flatness, leg count, or delegation, and says nothing about being a closure destination. -/
theorem closePortfolio_nonowner_impossible
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid key owner : Pubkey} {before : ChainAcct} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (lookup : c.accts key = some before)
    (portfolio : IsPflAcct pid before) (owned : (pflOf before).owner = owner) (absent : owner ∉ sg)
    (run : Core.SimpleOps.handleCloseAccount ACC_MEM_LO
      (serializeTx c metas sg ix pid) = .ok () post) :
    ∃ b : Core.SimpleOps.CloseAccountAccs.Bundle c metas sg ix pid,
      b.authorityKey ∈ sg ∧ b.accKey ≠ key := by
  obtain ⟨b, signed, _, _, kind⟩ := TypedSimpleSpecs.handleCloseAccount_spec bounds run
  refine ⟨b, signed, ?_⟩
  intro equal
  have old : c.acctOrEmpty b.accKey = before := by simp only [equal, Chain.acctOrEmpty, lookup]
  rw [old] at kind
  rcases kind with pfl | market
  · exact absent ((owned.symm.trans pfl.2) ▸ signed)
  · have magic := portfolio.2.2
    have incompatible : MAGIC_PORTFOLIO = MAGIC_MARKET := magic.symm.trans market.1
    exact (by decide : MAGIC_PORTFOLIO ≠ MAGIC_MARKET) incompatible

/-- Successful withdrawal cannot select the victim as its withdrawing portfolio when its
owner did not sign. This argument requires no flatness or nondelegation premise. -/
theorem withdrawCollateral_nonowner_impossible
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid key owner : Pubkey} {before : ChainAcct} {post : SvmState} {cpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid cpi)
    (ne2022 : pid ≠ splToken2022ProgId) (lookup : c.accts key = some before)
    (owned : (pflOf before).owner = owner) (absent : owner ∉ sg)
    (run : Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid cpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas sg ix pid 7, b.key 2 ∈ sg ∧ b.key 1 ≠ key := by
  obtain ⟨b, auth, _, _, _, _, pre, _, _, _, own, _⟩ :=
    handleWithdrawCollateral_complete bounds policy ne2022 run
  refine ⟨b, auth.signer, ?_⟩
  intro equal
  have old : b.acct 1 = before := by simp only [TxSlotBundle.acct, equal, Chain.acctOrEmpty, lookup]
  have identity : (pflOf before).owner = b.key 2 :=
    old ▸ (congrArg PortfolioHeader.owner pre.stRead).trans own
  exact absent ((owned.symm.trans identity) ▸ auth.signer)

/-- A zero-PnL, side-flat leg can still be active. The exact compiled release clears it while
preserving capital. Hence the weaker flat predicate cannot imply zero leg mutation. -/
theorem empty_active_leg_release_changes_leg
    {d m p idx : Ptr} {s post : SvmState} (frame : PFrame d m p) (index : idx.toNat < 8)
    (empty : releasable (Leg.read s (legPtrAt p idx)))
    (run : freeLegIfEmpty p idx s = .ok () post) :
    PortfolioHeader.read post p = PortfolioHeader.read s p ∧
    Leg.read post (legPtrAt p idx) ≠ Leg.read s (legPtrAt p idx) := by
  obtain ⟨_, cleared, _, _, header, _⟩ := freeLegIfEmpty_spec frame idx index s post run
  refine ⟨header, ?_⟩
  intro equal
  have active := congrArg Leg.active ((cleared empty).symm.trans equal)
  exact empty.1 active.symm

/-- In contrast to side-flat active legs, an inactive slot makes release an exact state stutter. -/
theorem inactive_leg_release_stutter
    {p idx : Ptr} {s post : SvmState} (valid : SpanValid (legPtrAt p idx) Leg.size)
    (inactive : (Leg.read s (legPtrAt p idx)).active = 0)
    (run : freeLegIfEmpty p idx s = .ok () post) : post = s := by
  apply (release_effect valid run).keep
  intro eligible
  exact eligible.1 inactive

/-- A portfolio whose eight slots are inactive has no permissionlessly selectable market leg.
This is stronger than side-flatness, which still permits active resolved claims. -/
theorem inactive_findLegLoop_no_target
    {p mid result : UInt64} {s post : SvmState}
    (inactive : ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0)
    (run : findLegLoop p mid 0 s = .ok result post) :
    post = s ∧ result = MAX_LEGS := by
  obtain ⟨same, first⟩ := findLegLoop_spec p mid 0 result s post run
  refine ⟨same, ?_⟩
  rcases first with ⟨index, _, matched, _⟩ | ⟨last, _⟩
  · exact (matched.1 (inactive result index)).elim
  · exact last

/-- Flat recovery retains nondelegation and the existing slot-flat predicate.
It permits positive collateral credits and clearing of already-flat pending claims. -/
theorem flat_owner_scoped_history_recovery
    {w : TypedWorld} {c0 cN : AccountDb} {owner key : Pubkey} {floor : Nat}
    (history : OwnerScopedHistory w owner key c0 cN)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey owner c0 key floor) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey owner cN key floor :=
  flat_nondelegated_survives_owner_scoped_history history flat

#print axioms depositCollateral_exact_delta
#print axioms positiveCollateralDelta_strict
#print axioms lamportCreditOnly_preserves_portfolio
#print axioms OpenPortfolioAt.of_lookup_eq
#print axioms OpenPortfolioAt.of_lamportCreditOnly
#print axioms OpenPortfolioAt.of_positiveCollateralDelta
#print axioms openPortfolio_tick_delta
#print axioms openPortfolio_externalTx_delta
#print axioms OpenPortfolioAt.of_external
#print axioms openPortfolio_readonly_delta
#print axioms flatRecoveryRuleDelta_preserves_owner_and_legs
#print axioms flatRecoveryRuleDelta_preserves_inactive
#print axioms matcher_fill_actual_limit
#print axioms clamped_spread_price_band
#print axioms matcher_fill_zero_limit_band
#print axioms liquidation_trigger_fee_and_bound
#print axioms settlement_rule_and_sibling_frame
#print axioms settlement_without_bankruptcy_has_zero_shortfall
#print axioms refresh_probe_exact_tail
#print axioms resolved_claim_payout_exact
#print axioms oracle_funding_and_snap_rule
#print axioms readonly_portfolio_stutter
#print axioms closeAccount_destination_credit_not_stutter
#print axioms closeAccount_destination_lamportCreditOnly
#print axioms closePortfolio_nonowner_impossible
#print axioms withdrawCollateral_nonowner_impossible
#print axioms empty_active_leg_release_changes_leg
#print axioms inactive_leg_release_stutter
#print axioms inactive_findLegLoop_no_target
#print axioms flat_owner_scoped_history_recovery

/-- The exact core call at one matcher-loop iteration. -/
def MatcherCoreExec (d taker lp ctx : Ptr) (i : UInt64) (s next : SvmState) : Prop :=
  let argsBuf := s.readU64 (ctx + 32)
  let ixPtr := s.readU64 (ctx + 0)
  let mode := s.readU8 (ixPtr + (2 + i * 18))
  let takerIsLong := s.readU8 (ixPtr + (2 + i * 18 + 1))
  let limitPrice := s.readU64 (ixPtr + (2 + i * 18 + 10))
  let mkt := s.readU64 (s.readU64 (ctx + 8) + i * 8)
  let execPrice := s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0)
  let fillQty := s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 8)
  let sA := ((((s.writeU64 (argsBuf + 0) (AccountView.keyPtr mkt)).writeU64 (argsBuf + 8)
    mode.toUInt64).writeU8 (argsBuf + 9) (if limitPrice != 0 then 1 else 0)).writeU64
    (argsBuf + 16) fillQty).writeU64 (argsBuf + 24) execPrice
  (mode = 4 ∧ tradeNettedCore d (AccountView.dataPtr mkt)
     (if takerIsLong != 0 then taker else lp)
     (if takerIsLong != 0 then lp else taker) argsBuf sA = .ok () next) ∨
  (mode ≠ 4 ∧ tradeCore d (AccountView.dataPtr mkt)
     (if takerIsLong != 0 then taker else lp)
     (if takerIsLong != 0 then lp else taker) argsBuf sA = .ok () next)

/-- States reached from the transaction's initial matcher settlement state. -/
inductive MatcherLoopVisit (d taker lp ctx : Ptr) (initial : SvmState) : UInt64 → SvmState → Prop where
  | start : MatcherLoopVisit d taker lp ctx initial 0 initial
  | next {i : UInt64} {s next : SvmState}
      (prior : MatcherLoopVisit d taker lp ctx initial i s)
      (guard : i < MAX_LEGS ∧ i < s.readU64 (ctx + 24))
      (core : MatcherCoreExec d taker lp ctx i s next) :
      MatcherLoopVisit d taker lp ctx initial (i + 1) next

private theorem matcherCoreExec_deterministic {d taker lp ctx : Ptr} {i : UInt64}
    {s left right : SvmState} (first : MatcherCoreExec d taker lp ctx i s left)
    (second : MatcherCoreExec d taker lp ctx i s right) : left = right := by
  dsimp only [MatcherCoreExec] at first second
  rcases first with ⟨mode, run⟩ | ⟨mode, run⟩
  all_goals rcases second with ⟨other, run'⟩ | ⟨other, run'⟩
  all_goals first
    | exact (SvmStep.ok.inj (run.symm.trans run')).2
    | exact (mode other).elim
    | exact (other mode).elim

/-- Each prefix retains the actual remaining execution to the transaction's poststate. -/
theorem matcherLoopVisit_run {d taker lp ctx : Ptr} {initial post s : SvmState} {i : UInt64}
    (run : settleMatcherOffersLoop d taker lp ctx 0 initial = .ok () post)
    (visit : MatcherLoopVisit d taker lp ctx initial i s) :
    settleMatcherOffersLoop d taker lp ctx i s = .ok () post := by
  induction visit with
  | start => exact run
  | next prior guard core ih =>
    obtain ⟨_, next, actual, tail⟩ := (settleMatcherOffersLoop_leg_step ih).1 guard
    have same := matcherCoreExec_deterministic actual core
    exact same ▸ tail

/-- Matcher rules tied to a concrete transaction's settlement buffer, count and loop. -/
def ConcreteMatcherFillRules {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas signers ix pid 6) (post : SvmState) : Prop :=
  ∃ (settlePre : SvmState) (ctx : Ptr) (k : UInt64),
    k = (TxBuilderAuto.byteArrayReadU8 ix 1).toUInt64 ∧ (1 ≤ k.toNat ∧ k.toNat ≤ 8) ∧
    MemStackOr b.sPre settlePre (b.inDirtySlots [5]) ∧
    settlePre.readU64 (ctx + 0) = afterAccsPtr ACC_MEM_LO b.specs + 8 ∧
    settlePre.readU64 (ctx + 16) = b.dataPtr 5 ∧ settlePre.readU64 (ctx + 24) = k ∧
    (∀ j : Nat, j < k.toNat →
      settlePre.readU64 (settlePre.readU64 (ctx + 8) + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j)) ∧
    settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx 0 settlePre = .ok () post ∧
    ∀ (i : UInt64) (s : SvmState),
      MatcherLoopVisit (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx settlePre i s →
      i < MAX_LEGS ∧ i < s.readU64 (ctx + 24) →
      MatcherLimitRule s ctx i ∧
      (matcherLimit s ctx i = 0 → AuthorizedMatcherBand s ctx i
        (Market.read s (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + i * 8))))) ∧
      MatcherLoopStep (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx i s post

section TransactionRules
open TypedTradeWire1 TypedTradeWire3 TypedKernelInvPfl TypedLiqMode1 TypedTradeAndLiqSpecs

private theorem openFindLegReadOnly {f mid i found : UInt64} {s t : SvmState}
    (h : findLegLoop f mid i s = .ok found t) : t = s :=
  (findLegLoop_spec _ _ _ _ _ _ h).1
theorem refreshTransactionRules
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (prog : Ptr)
    (parsed clockPre clockPost afterFind : SvmState) (slot i : UInt64) (flag : UInt8),
    DexMarketPortfolioAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) =
      .ok (dex, mkt, pfl, slice, prog) parsed ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) clockPre (fun _ => False) ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) clockPost (fun _ => False) ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) afterFind (fun _ => False) ∧
    findLegLoop (AccountView.dataPtr pfl) (Market.read clockPost (AccountView.dataPtr mkt)).marketId
      0 clockPost = .ok i afterFind ∧
    Percolator.Core.Kernels.getClockSlot clockPre = .ok slot clockPost ∧ i.toNat < 8 ∧
    flag = (if slice.len ≥ 2 then afterFind.readU8 (slice.ptr + 1) else 0) ∧ ((flag = 2 ∧ ∃ probePre marked : SvmState,
    MemStackOr afterFind probePre (fun _ => False) ∧
    Leg.set_bankruptMark (legPtrAt (AccountView.dataPtr pfl) i) 1 probePre = .ok () marked ∧
    Leg.set_lastRefreshSlot (legPtrAt (AccountView.dataPtr pfl) i) slot marked = .ok () post) ∨
    (flag = 0 ∧ ∃ shortfall : UInt64, ∃ settled : SvmState,
    settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr pfl) i slot false afterFind = .ok shortfall settled ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i settled = .ok () post)) := by
  unfold handleRefreshLeg at run
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, parsed, parse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, check, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, md, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, pd, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, e1, e2, e3, e4, e5, e6, e7, e8⟩ := dmp_prefix cpi bounds parse check md pd
  subst dex mkt pfl prog parsed s1 s2 s3
  have pf := u.pf
  have vd := pf.vd
  have vm := pf.vm
  have vp := pf.vp
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid cpi
    (k := 2048) (by decide)
  svm_symexec h
  obtain ⟨slot, clockPost, clock, h⟩ := (bind_ok_iff ..).mp h
  have clockFrame := (o13_clock (room.mono (by omega)) clock).1
  svm_symexec h using [openFindLegReadOnly]
  have clockRoom := (o13_clock (room.mono (by omega)) clock).2.room_after
    (need := 2000) (room.mono (by omega))
  have afterRoom : StackRoom clockPost₁ 2000 := (findLegLoop_spec (h := hfindLegLoop)).1 ▸ clockRoom
  have afterLow := afterRoom.1
  have afterHigh := afterRoom.2
  svm_symexec +split h 2
  all_goals
    refine ⟨_, _, _, _, _, _, _, clockPost, clockPost₁, slot, _, _, parse,
      MemStackOr.refl _ _, clockFrame, ?_, hfindLegLoop, clock,
      UInt64.lt_iff_toNat_lt.mp hreq_1, by first | exact (ite_eq_left hc).symm | exact (ite_eq_right hc).symm, ?_⟩
    · exact (findLegLoop_spec (h := hfindLegLoop)).1 ▸ clockFrame
    · rcases ifRun h with ⟨probe, h⟩ | ⟨_, h⟩
      · refine Or.inl ⟨beq_iff_eq.mp probe, ?_⟩
        svm_symexec +split h using [ceilSat_frame]
        all_goals try omega
        all_goals
          refine ⟨clockPost₁₁, clockPost₁₂, hF₁.to_memStackOr afterHigh, ?_, ?_⟩
          · exact (storeU8_ok_iff ..).mpr hclockPost₁₂
          · exact (storeU64_ok_iff ..).mpr hclockPost₁₃
      · obtain ⟨zero, h⟩ := bind_require_ok h
        exact Or.inr ⟨beq_iff_eq.mp zero, (bind_ok_iff ..).mp h⟩

end TransactionRules

section LiquidationTransactionRules
open TypedTradeWire1 TypedTradeWire3 TypedKernelInvPfl TypedLiqMode1 TypedLiqPhases
open LeanSVM.Verify.SymExec LeanSVM.Math

local macro "peel " h:ident " with " v:rcasesPat st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)
private theorem openLiqSideEff {m : Ptr} {side : UInt8} {raw r : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (run : sideEffQty m side raw s = .ok r t) :
    sideEffQty m side raw s = .ok r t ∧ SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  refine ⟨run, AccountFrameAuto.StepFrame.iff_symFrame.mp ?_⟩
  svm_symexec +split run using [sideEffQty, effQtyCeil]
  all_goals first | exact .of_eq hpost _ _ | svm_step_compose
private theorem openLiqPostFresh (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) {s0 sPost : SvmState} (hSp : StackRoom s0 64)
    (hvm : SpanValid (AccountView.dataPtr mkt) Market.size)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock
      legMm shortfall mode side tail s0 = .ok () sPost) :
    (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
    (mode = 1 ∨ 0 < shortfall.toNat) ∧ ∃ (liqFee closeEff : UInt64) (sE sFeeIn sFee : SvmState),
      sideEffQty (AccountView.dataPtr mkt) side rawClose s0 = .ok closeEff sE ∧
      liqFee.toNat = liqFeeExact closeEff.toNat (Market.read s0 (AccountView.dataPtr mkt)).markPrice.toNat
        (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps.toNat (freeCap.toNat + legLock.toNat) ∧
      StepOK s0 sFeeIn 56 ∧ liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧ tail sFee = .ok () sPost := by
  unfold liqPostFresh at h
  svm_symexec +split h using [openLiqSideEff, effQtyCeil, TypedKernelInvPfl.closeCap_frame, margin_frame]
  all_goals
    have same : Market.read s0₂ mkt.dataPtr = Market.read s0 mkt.dataPtr := by svm_frame_close
    have hb : s0₂.readU64 (mkt.dataPtr + Market.liqFeeBpsOff) = _ := congrArg Market.liqFeeBps same
    rw [liqFeeThen_eq] at h
    obtain ⟨_, sFee, hBlock, hTail⟩ := (bind_ok_iff ..).mp h
    have e := MathAuto.toNat_add_eq hadd
    have e1 := MathAuto.toNat_add_eq hadd_1
    refine ⟨hreq.imp u64_pos_iff.mp fun h => ?_, hreq_1.imp_right u64_pos_iff.mp, _, closeEff, s0₁, _, sFee,
      hsideEffQty, (minU_toNat _ _).trans ?_, ?_, hBlock, hTail⟩
    · have := UInt64.lt_iff_toNat_lt.mp h
      omega
    · rw [liqFeeExact, hmulDiv_2_1, hb, hmulDiv_2, e]
      rfl
    · exact ⟨hstack.mono (by omega), hframe.to_memStackOr hSp.2, hframe.slotEq⟩
theorem liquidateTransactionRules
    {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s → PFrame dex.dataPtr mkt.dataPtr victim.dataPtr)
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      reqQty = (if slice.len ≥ (2 : UInt64) + 8 then s.readU64 (slice.ptr + 2) else 0) ∧
      rawB = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).rawBasis ∧
      LiqExtras dex mkt victim liqTok mint vault tokProg pid mode side n reqQty rawB slotIdx curSlot mid
        shortfall freshCtx sSettle sFresh sPost ∧
      0 < (if side = SIDE_LONG then (Market.read s (AccountView.dataPtr mkt)).oiLong
        else (Market.read s (AccountView.dataPtr mkt)).oiShort).toNat := by
  unfold Percolator.Core.TradeAndLiqOps.handleLiquidate at h
  obtain ⟨accounts, hParse, h⟩ := bind_pureM_ok (liqUnpack_pure input) h
  rcases accounts with ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩
  dsimp only at h
  obtain ⟨n, hn, h⟩ := bind_pureM_ok (PureM.numAccounts input) h
  obtain ⟨mode, hmode, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  obtain ⟨hMode, h⟩ := bind_require_ok h
  obtain ⟨reqQty, hq, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  have qtyBinding : reqQty = (if slice.len ≥ (2 : UInt64) + 8 then s.readU64 (slice.ptr + 2) else 0) := by
    unfold loadOptU64 at hq
    split at hq
    · rename_i guard
      simpa only [ite_eq_left guard] using ((loadU64_ok_iff ..).mp hq).1
    · rename_i guard
      obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hq
      exact (ite_eq_right guard).symm
  obtain ⟨u0, hDMP, h⟩ := bind_pureM_ok (checkDMP_pure _ _ _ _) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP
  obtain ⟨u1, hMD, h⟩ := bind_pureM_ok (requireDexM_pure _ _ _) h
  obtain ⟨u2, hPD, h⟩ := bind_pureM_ok (requireDexP_pure _ _ _) h
  obtain ⟨u3, hVM, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨u4, hKN, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  replace h := bind_loadU8_ok h
  obtain ⟨hActive, h⟩ := bind_require_ok h
  peel h with curSlot sIn hClock
  obtain ⟨cm, cs, cr⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hIn : Stk s sIn 40 := ⟨cm, cs⟩
  obtain ⟨u5, hOr, h⟩ := bind_pureM_ok (oracleFresh_pure _ _) h
  obtain ⟨mid, hMid, h⟩ := bind_pureM_ok (PureM.loadU64 _ _) h
  obtain ⟨slotIdx, hLoc, h⟩ := bind_pureM_ok (findLegLoop_pureM _ _ _) h
  obtain ⟨hIndex, h⟩ := bind_require_ok h
  obtain ⟨u6, hLM, h⟩ := bind_pureM_ok (legRequireMarket_pure _ _ _) h
  obtain ⟨side, hSide, h⟩ := bind_pureM_ok (PureM.loadU8 _ _) h
  obtain ⟨rawB, hRaw, h⟩ := bind_pureM_ok (PureM.loadU64 _ _) h
  obtain ⟨hOpen, h⟩ := bind_require_ok h
  obtain ⟨oiV, hOiV, h⟩ := bind_pureM_ok (PureM.loadU64 _ _) h
  obtain ⟨hLive, h⟩ := bind_require_ok h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  peel h with shortfall sSettle hSettle
  obtain ⟨hKS, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (cs.room_after (hSp.mono (by omega))) hSettle
  have hSpS : StackRoom sSettle 1952 := (cs.trans hStS).room_after (hSp.mono (by omega))
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
  svm_symexec +split h
  all_goals
    have hSetup : Stk sSettle sSettle₈ 48 := ⟨by svm_frame_close, hstack⟩
    have hSpD : StackRoom sSettle₈ 192 := StackStep.room_after (need := 192) (k := 48) (hSpS.mono (by omega)) hstack
    peel h with u13 sFresh hFresh
    obtain ⟨hlm, hls⟩ := checkAllLegsFreshLoop_stack _ _ _ 0 false (by simpa using hSpD) hFresh
    have hFr : Stk sSettle sFresh (48 + 192) := hSetup.trans ⟨hlm, by simpa using hls⟩
    have hStAll : StackStep s sFresh 336 := StackStep.mono' (hIn.2.trans (hStS.trans hFr.2)) (by omega)
    have hSpF : StackRoom sFresh 64 := StackStep.room_after (need := 64) (k := 336) (hSp.mono (by omega)) hStAll
    refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, freshCtx, sIn, sSettle, sSettle₈, sFresh, ?_, qtyBinding,
      ((loadU64_ok_iff ..).mp hRaw).1, ?_, ?_⟩
    · exact ⟨⟨hParse, hmode, hClock, hMid, hLoc, hSide, hSettle⟩, hn, hDMP, hMD, hPD, hVM, hKN,
        of_decide_eq_true hMode, hi, hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2, cr, hIn,
        hSetup, hSpD, hFresh, hFr, hStAll, (LiqKeeps.of_stk pf hIn).trans (hKS.trans (LiqKeeps.of_stk pf hFr))⟩
    · exact openLiqPostFresh dex mkt victim liqTok mint vault tokProg _ _ _ _ _ _ _ _ _ _
        (liqTail dex mkt victim tokProg pid n shortfall mode side _ curSlot mid freshCtx slotIdx) hSpF pf.vm h
    · rw [← Market.read_eq_of_memStackOr pf.vm hIn.1 (fun _ _ h => h)]
      have hV := ((loadU64_ok_iff ..).mp hOiV).1
      have hPos := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLive)
      by_cases hl : side = SIDE_LONG
      all_goals simp only [hl, beq_iff_eq, ↓reduceIte] at hV ⊢
      all_goals rwa [hV] at hPos

end LiquidationTransactionRules



section ClaimTransactionRules
open TypedTradeWire1 TypedTradeWire3 TypedKernelInvPfl TypedLiqMode1 TypedTradeAndLiqSpecs

def ResolvedClaimCreditStep (d m p : Ptr) (pay pnl : UInt64) : SolanaM Unit := do
  if pay > 0 then
    let _ ← Market.sub_realizedPool m pay
    let _ ← Dex.sub_totalResidual d pay
    let _ ← PortfolioHeader.add_capital p pay
    let _ ← Dex.add_totalCapital d pay
  if pnl > 0 then
    let _ ← Market.sub_totalPosPnl m pnl

theorem resolvedClaimCredit_capital {d m p pay pnl : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (room : StackRoom s 8)
    (run : ResolvedClaimCreditStep d m p pay pnl s = .ok () t) :
    (PortfolioHeader.read t p).capital = (PortfolioHeader.read s p).capital + pay := by
  have vd := pf.vd
  have vm := pf.vm
  have vp := pf.vp
  have dp := pf.dp
  have mp := pf.mp
  have low := room.1
  have high := room.2
  unfold ResolvedClaimCreditStep at run
  svm_symexec +split run
  all_goals
    first
    | have before : s₂.readU64 (p + PortfolioHeader.capitalOff) = s.readU64 (p + PortfolioHeader.capitalOff) := by
        rw [hs₂, readU64_writeU64_disjoint_span _ _ _ _ (by svm_frame_arith) (by svm_frame_arith)
          (by svm_frame_arith), hs₁,
          readU64_writeU64_disjoint_span _ _ _ _ (by svm_frame_arith) (by svm_frame_arith) (by svm_frame_arith)]
      have after : t.readU64 (p + PortfolioHeader.capitalOff) = s₃.readU64 (p + PortfolioHeader.capitalOff) := by
        first
        | rw [hs₅, readU64_writeU64_disjoint_span _ _ _ _ (by svm_frame_arith) (by svm_frame_arith)
            (by svm_frame_arith), hs₄,
            readU64_writeU64_disjoint_span _ _ _ _ (by svm_frame_arith) (by svm_frame_arith)
              (by svm_frame_arith)]
        | rw [hs₄, readU64_writeU64_disjoint_span _ _ _ _ (by svm_frame_arith) (by svm_frame_arith)
            (by svm_frame_arith)]
      change t.readU64 (p + PortfolioHeader.capitalOff) = s.readU64 (p + PortfolioHeader.capitalOff) + pay
      rw [after, hs₃, SvmState.readU64_writeU64_same, before]
    | rw [u64_eq_zero_of_not_pos hc, UInt64.add_zero]
      change t.readU64 (p + PortfolioHeader.capitalOff) = s.readU64 (p + PortfolioHeader.capitalOff)
      svm_frame_close
theorem claimTransactionRules
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (prog : Ptr) (parsed checked : SvmState) (i : UInt64),
    DexMarketPortfolioAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) =
      .ok (dex, mkt, pfl, slice, prog) parsed ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) checked (fun _ => False) ∧
    findLegLoop pfl.dataPtr (Market.read checked mkt.dataPtr).marketId 0 checked = .ok i checked ∧
    i.toNat < 8 ∧
    (Market.read checked (AccountView.dataPtr mkt)).status = STATUS_RESOLVED ∧
    (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i).side = SIDE_FLAT ∧
    (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i).rawBasis = 0 ∧
    ∃ (pay : UInt64) (beforePay beforeZero afterZero afterFree : SvmState), (8 ≤ checked.stackSp.toNat → pay.toNat =
    TypedTradeAndLiqSpecs.resolvedPayout (Market.read checked (AccountView.dataPtr mkt))
      (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i)) ∧
    pay.toNat ≤ (Market.read beforePay (AccountView.dataPtr mkt)).realizedPool.toNat ∧
    ResolvedClaimCreditStep dex.dataPtr mkt.dataPtr pfl.dataPtr pay
      (TypedTradeAndLiqSpecs.legAt checked pfl.dataPtr i).posPnl beforePay = .ok () beforeZero ∧
    (PortfolioHeader.read beforeZero pfl.dataPtr).capital =
      (PortfolioHeader.read checked pfl.dataPtr).capital + pay ∧
    Leg.set_posPnl (legPtrAt (AccountView.dataPtr pfl) i) 0 beforeZero = .ok () afterZero ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i afterZero = .ok () afterFree ∧
    sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt) afterFree = .ok () post ∧
    (if (Market.read checked (AccountView.dataPtr mkt)).resolvedDen == 0 ||
        (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i).posPnl == 0 then pure 0
      else LeanSVM.Math.mulDiv64 (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i).posPnl
        (Market.read checked (AccountView.dataPtr mkt)).resolvedNum
        (Market.read checked (AccountView.dataPtr mkt)).resolvedDen) checked = .ok pay beforePay := by
  unfold handleClaimResolved at run
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, parsed, parse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, check, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, md, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, pd, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, e1, e2, e3, e4, e5, e6, e7, e8⟩ := dmp_prefix cpi bounds parse check md pd
  subst dex mkt pfl prog parsed s1 s2 s3
  have pf := u.pf
  have vd := pf.vd
  have vm := pf.vm
  have vp := pf.vp
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid cpi
    (k := 2048) (by decide)
  svm_symexec h using [openFindLegReadOnly]
  subst_vars
  obtain ⟨pay, beforePay, payout, h⟩ := KernelSpecs.do_if_val_jp_ok h
  have factored : (ResolvedClaimCreditStep (AccountView.dataPtr (u.b.slotPtr 0))
      (AccountView.dataPtr (u.b.slotPtr 1)) (AccountView.dataPtr (u.b.slotPtr 2)) pay
      ((serializeTxWithCpi c metas signers ix pid cpi).readU64
        (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx + Leg.posPnlOff)) >>= fun _ => do
      Leg.set_posPnl (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx) 0
      freeLegIfEmpty (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx
      sweepResolvedDust (AccountView.dataPtr (u.b.slotPtr 0))
        (AccountView.dataPtr (u.b.slotPtr 1))) beforePay = .ok () post := by
    by_cases paid : pay > 0
    all_goals by_cases pnl : ((serializeTxWithCpi c metas signers ix pid cpi).readU64
      (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx + Leg.posPnlOff) > 0)
    all_goals simpa only [ResolvedClaimCreditStep, paid, pnl, ↓reduceIte, bind_assoc, pure_bind] using h
  obtain ⟨⟨⟩, beforeZero, credit, h⟩ := (bind_ok_iff ..).mp factored
  obtain ⟨⟨⟩, afterZero, zero, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, afterFree, free, sweep⟩ := (bind_ok_iff ..).mp h
  have payoutFacts : MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) beforePay (fun _ => False) ∧
      StackRoom beforePay 2000 ∧ pay.toNat =
        resolvedPayout (Market.read (serializeTxWithCpi c metas signers ix pid cpi)
          (AccountView.dataPtr (u.b.slotPtr 1)))
          (legAt (serializeTxWithCpi c metas signers ix pid cpi)
            (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx) := by
    split at payout
    · rename_i zeroPayout
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp payout
      refine ⟨MemStackOr.refl _ _, room.mono (by omega), ?_⟩
      rcases (Bool.or_eq_true ..).mp zeroPayout with den | pnl
      · simp only [resolvedPayout, Market.read, beq_iff_eq.mp den, UInt64.toNat_zero, Nat.div_zero]
      · have zeroLeg : (legAt (serializeTxWithCpi c metas signers ix pid cpi)
            (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx).posPnl = 0 := beq_iff_eq.mp pnl
        simp only [resolvedPayout, zeroLeg, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_div]
    · have math := mulDiv64_step (room.mono (by omega)) payout
      exact ⟨math.2.2.2.1, math.2.2.1.room_after (room.mono (by omega)), math.2.1⟩
  have capSame := PortfolioHeader.read_eq_of_memStackOr (vp.mono (by decide)) payoutFacts.1
    (fun _ _ bad => bad)
  have capital := resolvedClaimCredit_capital pf (payoutFacts.2.1.mono (by omega)) credit
  have bound : pay.toNat ≤ (Market.read beforePay (AccountView.dataPtr (u.b.slotPtr 1))).realizedPool.toNat := by
    unfold ResolvedClaimCreditStep at credit
    svm_symexec +split credit
    all_goals first
      | exact hsub
      | exact u64_eq_zero_of_not_pos hc ▸ Nat.zero_le _
  refine ⟨_, _, _, _, _, _, _, slotIdx, parse, MemStackOr.refl _ _, hfindLegLoop,
    UInt64.lt_iff_toNat_lt.mp hreq_1, hreq, hreq_2.1, hreq_2.2, pay, beforePay, beforeZero,
    afterZero, afterFree, fun _ => payoutFacts.2.2, bound, credit, ?_, zero, free, sweep, payout⟩
  exact capital.trans (congrArg (fun header : PortfolioHeader => header.capital + pay) capSame)

end ClaimTransactionRules

section ClearTransactionRules
open TypedTradeWire1 TypedTradeWire3 TypedKernelInvPfl TypedLiqMode1 TypedTradeAndLiqSpecs

private theorem openFreshReadOnly {d m p ctx slot : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (low : 192 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : checkAllLegsFreshLoop p ctx slot 0 false s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 192 := by
  obtain ⟨frame, _⟩ := TypedTradeAndLiqSpecs.freshLoop_frame (portfolio_frame pf.vp) ctx slot 0 false
    ⟨low, high⟩ run
  exact AccountFrameAuto.StepFrame.iff_symFrame.mp frame
local macro "peel " h:ident " with " v:rcasesPat st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)
private def clearRunInput {α : Type} {f : SolanaM α} {s t : SvmState} {a : α}
    (_run : f s = .ok a t) : SvmState := s

private theorem clearTransactionRules
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post) :
∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (prog : Ptr)
    (parsed beforeSettle settlePost beforeClose beforeFlat afterSide beforeCount afterCount : SvmState)
    (i slot raw count sf : UInt64) (status side : UInt8),
    DexMarketPortfolioAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) =
      .ok (dex, mkt, pfl, slice, prog) parsed ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) beforeSettle (fun _ => False) ∧
    findLegLoop pfl.dataPtr (Market.read beforeSettle mkt.dataPtr).marketId 0 beforeSettle = .ok i beforeSettle ∧
    settleAndRefreshLeg dex.dataPtr mkt.dataPtr pfl.dataPtr i slot true beforeSettle = .ok sf settlePost ∧
    MemStackOr settlePost beforeClose (fun _ => False) ∧
    status = (Market.read beforeSettle mkt.dataPtr).status ∧
    side = (Leg.read beforeSettle (legPtrAt pfl.dataPtr i)).side ∧
    raw = (Leg.read beforeSettle (legPtrAt pfl.dataPtr i)).rawBasis ∧
    i.toNat < 8 ∧ (status = STATUS_ACTIVE ∨ status = STATUS_WINDDOWN) ∧ side ≠ SIDE_FLAT ∧ 0 < raw ∧
    closeSingleLegSide (AccountView.dataPtr mkt) (if side = SIDE_LONG then Market.oiLongOff else Market.oiShortOff)
    (if side = SIDE_LONG then Market.rawBasisLongOff else Market.rawBasisShortOff)
    (if side = SIDE_LONG then Market.adlLongOff else Market.adlShortOff)
    raw (status == STATUS_WINDDOWN) beforeClose = .ok () beforeFlat ∧
    Leg.set_side (legPtrAt (AccountView.dataPtr pfl) i) SIDE_FLAT beforeFlat = .ok () afterSide ∧
    Leg.set_rawBasis (legPtrAt (AccountView.dataPtr pfl) i) 0 afterSide = .ok () beforeCount ∧
    (Market.sub_activeLegs (AccountView.dataPtr mkt) 1) beforeCount = .ok count afterCount ∧
    count.toNat + 1 = (Market.read beforeCount (AccountView.dataPtr mkt)).activeLegs.toNat ∧ ∃ synced : SvmState,
    syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) i slot afterCount = .ok () synced ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i synced = .ok () post := by
  unfold handleClearDeadLeg at run
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, parsed, parse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, check, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, md, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, pd, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, e1, e2, e3, e4, e5, e6, e7, e8⟩ := dmp_prefix cpi bounds parse check md pd
  subst dex mkt pfl prog parsed s1 s2 s3
  have pf := u.pf
  have vd := pf.vd
  have vm := pf.vm
  have vp := pf.vp
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid cpi
    (k := 2048) (by decide)
  svm_symexec h
  obtain ⟨slot, clockPost, clock, h⟩ := (bind_ok_iff ..).mp h
  have clockFrame := (o13_clock (room.mono (by omega)) clock).1
  svm_symexec h using [openFindLegReadOnly]
  have clockRoom := (o13_clock (room.mono (by omega)) clock).2.room_after
    (need := 2000) (room.mono (by omega))
  have afterRoom : StackRoom clockPost₁ 2000 := (findLegLoop_spec (h := hfindLegLoop)).1 ▸ clockRoom
  have afterLow := afterRoom.1
  have afterHigh := afterRoom.2
  peel h with sf settled hSettle
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_1
  have settleStep := (settle_keeps pf hi slot true (afterRoom.mono (by omega)) hSettle).2
  have settledRoom := settleStep.room_after (need := 1900) (afterRoom.mono (by omega))
  have settledLow := settledRoom.1
  have settledHigh := settledRoom.2
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  case' inl =>
    svm_symexec h 3
    rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    all_goals svm_symexec h 8 using [openFreshReadOnly]
  all_goals svm_symexec +split h
  all_goals
    peel h with _ beforeFlat hClose
    peel h with _ afterSide hSetSide
    peel h with _ beforeCount hSetRaw
    peel h with count afterCount hCount
    peel h with _ synced hSync
    obtain ⟨hEnough, _, hCountNat, _⟩ := (subU64At_ok_iff ..).mp hCount
    let beforeClose := clearRunInput hClose
    refine ⟨u.b.slotPtr 0, u.b.slotPtr 1, u.b.slotPtr 2, slice, u.b.progIdPtr,
      serializeTxWithCpi c metas signers ix pid cpi, clockPost₁, settled, beforeClose,
      beforeFlat, afterSide, beforeCount, afterCount, slotIdx, slot,
      clockPost₁.readU64 (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx + Leg.rawBasisOff), count, sf,
      (serializeTxWithCpi c metas signers ix pid cpi).readU8 (AccountView.dataPtr (u.b.slotPtr 1) + Market.statusOff),
      clockPost₁.readU8 (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx + Leg.sideOff),
      parse, ?_, ?_, hSettle, ?_, ?_, rfl, rfl,
      UInt64.lt_iff_toNat_lt.mp hreq_1, hreq, hreq_2.1, hreq_2.2,
      ?_, hSetSide, hSetRaw, hCount,
      (congrArg (· + 1) hCountNat).trans (Nat.sub_add_cancel hEnough), synced, hSync, h⟩
    · exact (findLegLoop_spec (h := hfindLegLoop)).1 ▸ clockFrame
    · simpa only [Market.read, (findLegLoop_spec (h := hfindLegLoop)).1] using hfindLegLoop
    · dsimp only [beforeClose, clearRunInput]
      svm_frame_close
    · have marketSame := Market.read_eq_of_memStackOr vm clockFrame (fun _ _ bad => bad)
      simpa only [Market.read, TxSlotBundle.dataPtr, (findLegLoop_spec (h := hfindLegLoop)).1] using
        (congrArg Market.status marketSame).symm
    · dsimp only [beforeClose, clearRunInput]
      first
      | have sideLong : clockPost₁.readU8
            (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx + Leg.sideOff) = SIDE_LONG := by assumption
        simpa only [sideLong, ite_true] using hClose
      | have sideShort : ¬ clockPost₁.readU8
            (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx + Leg.sideOff) = SIDE_LONG := by assumption
        simpa only [sideShort, ite_false] using hClose


end ClearTransactionRules

/-- Compiled open-portfolio effects retain handler execution, committed endpoints,
explicit rule witnesses, and the portfolio identity established by handler classification. -/
inductive OpenPortfolioRuleDeltaWith : Bool → ChainAcct → ChainAcct → Prop where
  | stutter {allowMatcher : Bool} {before after : ChainAcct} (same : after = before) :
      OpenPortfolioRuleDeltaWith allowMatcher before after
  | lamportCreditOnly {allowMatcher : Bool} {before after : ChainAcct} (credit : LamportCreditOnly before after) :
      OpenPortfolioRuleDeltaWith allowMatcher before after
  | unsignedDeposit {allowMatcher : Bool} {before after : ChainAcct} (amount : UInt64)
      (credit : PositiveCollateralDelta before after amount) : OpenPortfolioRuleDeltaWith allowMatcher before after
  | refreshSettlement {allowMatcher : Bool} {before after : ChainAcct} {c : AccountDb} {metas : List TxAccMeta}
      {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
      {post : SvmState} (b : TxSlotBundle c metas signers ix pid 3)
      (victim : before = b.acct 2)
      (run : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post)
      (committed : (commitTx c metas signers post).accts (b.key 2) = some after)
      (rules :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (prog : Ptr)
    (parsed clockPre clockPost afterFind : SvmState) (slot i : UInt64) (flag : UInt8),
    DexMarketPortfolioAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) =
      .ok (dex, mkt, pfl, slice, prog) parsed ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) clockPre (fun _ => False) ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) clockPost (fun _ => False) ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) afterFind (fun _ => False) ∧
    findLegLoop (AccountView.dataPtr pfl) (Market.read clockPost (AccountView.dataPtr mkt)).marketId
      0 clockPost = .ok i afterFind ∧
    Percolator.Core.Kernels.getClockSlot clockPre = .ok slot clockPost ∧ i.toNat < 8 ∧
    flag = (if slice.len ≥ 2 then afterFind.readU8 (slice.ptr + 1) else 0) ∧ ((flag = 2 ∧ ∃ probePre marked : SvmState,
    MemStackOr afterFind probePre (fun _ => False) ∧
    Leg.set_bankruptMark (legPtrAt (AccountView.dataPtr pfl) i) 1 probePre = .ok () marked ∧
    Leg.set_lastRefreshSlot (legPtrAt (AccountView.dataPtr pfl) i) slot marked = .ok () post) ∨
    (flag = 0 ∧ ∃ shortfall : UInt64, ∃ settled : SvmState,
    settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr pfl) i slot false afterFind = .ok shortfall settled ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i settled = .ok () post)))
      (identity : after.owner = before.owner ∧ after.data.size = before.data.size ∧
        (pflOf after).magic = (pflOf before).magic ∧ (pflOf after).dex = (pflOf before).dex ∧
        (pflOf after).owner = (pflOf before).owner) : OpenPortfolioRuleDeltaWith allowMatcher before after
  | liquidation {allowMatcher : Bool} {before after : ChainAcct} {c : AccountDb} {metas : List TxAccMeta}
      {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
      {post : SvmState} (b : TxSlotBundle c metas signers ix pid 7)
      (victim : before = b.acct 2)
      (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post)
      (committed : (commitTx c metas signers post).accts (b.key 2) = some after)
      (rules : ∃ (dex mkt victim liqTok mint vault tokProg : AccountView)
        (slice : LeanSVM.ByteSlice) (prog : Ptr) (mode side : UInt8)
        (n reqQty rawB idx slot mid sf freshCtx : UInt64) (sIn sSettle sD4 sFresh : SvmState),
        LiqHead ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi)
          dex mkt victim liqTok mint vault tokProg slice prog mode side n rawB idx slot mid sf
          freshCtx sIn sSettle sD4 sFresh ∧
        reqQty = (if slice.len ≥ (2 : UInt64) + 8 then
          (serializeTxWithCpi c metas signers ix pid cpi).readU64 (slice.ptr + 2) else 0) ∧
        rawB = (Leg.read sIn (legPtrAt victim.dataPtr idx)).rawBasis ∧
        LiqExtras dex mkt victim liqTok mint vault tokProg prog mode side n reqQty rawB idx slot mid
          sf freshCtx sSettle sFresh post)
      (identity : after.owner = before.owner ∧ after.data.size = before.data.size ∧
        (pflOf after).magic = (pflOf before).magic ∧ (pflOf after).dex = (pflOf before).dex ∧
        (pflOf after).owner = (pflOf before).owner) : OpenPortfolioRuleDeltaWith allowMatcher before after
  | windDownClear {allowMatcher : Bool} {before after : ChainAcct} {c : AccountDb} {metas : List TxAccMeta}
      {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
      {post : SvmState} (b : TxSlotBundle c metas signers ix pid 3)
      (victim : before = b.acct 2)
      (run : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post)
      (committed : (commitTx c metas signers post).accts (b.key 2) = some after)
      (rules :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (prog : Ptr)
    (parsed beforeClose beforeFlat afterSide beforeCount afterCount : SvmState)
    (i slot raw count : UInt64) (status side : UInt8),
    DexMarketPortfolioAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) =
      .ok (dex, mkt, pfl, slice, prog) parsed ∧
    (∃ (beforeSettle settled : SvmState) (sf : UInt64),
      MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) beforeSettle (fun _ => False) ∧
      findLegLoop pfl.dataPtr (Market.read beforeSettle mkt.dataPtr).marketId 0 beforeSettle =
        .ok i beforeSettle ∧
      settleAndRefreshLeg dex.dataPtr mkt.dataPtr pfl.dataPtr i slot true beforeSettle = .ok sf settled ∧
      MemStackOr settled beforeClose (fun _ => False) ∧
      status = (Market.read beforeSettle mkt.dataPtr).status ∧
      side = (Leg.read beforeSettle (legPtrAt pfl.dataPtr i)).side ∧
      raw = (Leg.read beforeSettle (legPtrAt pfl.dataPtr i)).rawBasis) ∧
    i.toNat < 8 ∧ (status = STATUS_ACTIVE ∨ status = STATUS_WINDDOWN) ∧ side ≠ SIDE_FLAT ∧ 0 < raw ∧
    closeSingleLegSide (AccountView.dataPtr mkt) (if side = SIDE_LONG then Market.oiLongOff else Market.oiShortOff)
    (if side = SIDE_LONG then Market.rawBasisLongOff else Market.rawBasisShortOff)
    (if side = SIDE_LONG then Market.adlLongOff else Market.adlShortOff)
    raw (status == STATUS_WINDDOWN) beforeClose = .ok () beforeFlat ∧
    Leg.set_side (legPtrAt (AccountView.dataPtr pfl) i) SIDE_FLAT beforeFlat = .ok () afterSide ∧
    Leg.set_rawBasis (legPtrAt (AccountView.dataPtr pfl) i) 0 afterSide = .ok () beforeCount ∧
    (Market.sub_activeLegs (AccountView.dataPtr mkt) 1) beforeCount = .ok count afterCount ∧
    count.toNat + 1 = (Market.read beforeCount (AccountView.dataPtr mkt)).activeLegs.toNat ∧ ∃ synced : SvmState,
    syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) i slot afterCount = .ok () synced ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i synced = .ok () post)
      (identity : after.owner = before.owner ∧ after.data.size = before.data.size ∧
        (pflOf after).magic = (pflOf before).magic ∧ (pflOf after).dex = (pflOf before).dex ∧
        (pflOf after).owner = (pflOf before).owner) : OpenPortfolioRuleDeltaWith allowMatcher before after
  | resolvedClaim {allowMatcher : Bool} {before after : ChainAcct} {c : AccountDb} {metas : List TxAccMeta}
      {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
      {post : SvmState} (b : TxSlotBundle c metas signers ix pid 3)
      (victim : before = b.acct 2)
      (run : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post)
      (committed : (commitTx c metas signers post).accts (b.key 2) = some after)
      (rules :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (prog : Ptr) (parsed checked : SvmState) (i : UInt64),
    DexMarketPortfolioAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) =
      .ok (dex, mkt, pfl, slice, prog) parsed ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) checked (fun _ => False) ∧
    findLegLoop pfl.dataPtr (Market.read checked mkt.dataPtr).marketId 0 checked = .ok i checked ∧
    i.toNat < 8 ∧
    (Market.read checked (AccountView.dataPtr mkt)).status = STATUS_RESOLVED ∧
    (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i).side = SIDE_FLAT ∧
    (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i).rawBasis = 0 ∧
    ∃ (pay : UInt64) (beforePay beforeZero afterZero afterFree : SvmState), (8 ≤ checked.stackSp.toNat → pay.toNat =
    TypedTradeAndLiqSpecs.resolvedPayout (Market.read checked (AccountView.dataPtr mkt))
      (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i)) ∧
    pay.toNat ≤ (Market.read beforePay (AccountView.dataPtr mkt)).realizedPool.toNat ∧
    ResolvedClaimCreditStep dex.dataPtr mkt.dataPtr pfl.dataPtr pay
      (TypedTradeAndLiqSpecs.legAt checked pfl.dataPtr i).posPnl beforePay = .ok () beforeZero ∧
    (PortfolioHeader.read beforeZero pfl.dataPtr).capital =
      (PortfolioHeader.read checked pfl.dataPtr).capital + pay ∧
    Leg.set_posPnl (legPtrAt (AccountView.dataPtr pfl) i) 0 beforeZero = .ok () afterZero ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i afterZero = .ok () afterFree ∧
    sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt) afterFree = .ok () post ∧
    (if (Market.read checked (AccountView.dataPtr mkt)).resolvedDen == 0 ||
        (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i).posPnl == 0 then pure 0
      else LeanSVM.Math.mulDiv64 (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i).posPnl
        (Market.read checked (AccountView.dataPtr mkt)).resolvedNum
        (Market.read checked (AccountView.dataPtr mkt)).resolvedDen) checked = .ok pay beforePay)
      (identity : after.owner = before.owner ∧ after.data.size = before.data.size ∧
        (pflOf after).magic = (pflOf before).magic ∧ (pflOf after).dex = (pflOf before).dex ∧
        (pflOf after).owner = (pflOf before).owner) : OpenPortfolioRuleDeltaWith allowMatcher before after
  | matcherFill {before after : ChainAcct} {c : AccountDb} {metas : List TxAccMeta}
      {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
      {post : SvmState} (b : TxSlotBundle c metas signers ix pid 6)
      (victim : before = b.acct 3)
      (run : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post)
      (committed : (commitTx c metas signers post).accts (b.key 3) = some after)
      (delegated : (pflOf before).matcherCtx ≠ Pubkey.zero)
      (rules : ConcreteMatcherFillRules b post)
      (identity : after.owner = before.owner ∧ after.data.size = before.data.size ∧
        (pflOf after).magic = (pflOf before).magic ∧ (pflOf after).dex = (pflOf before).dex ∧
        (pflOf after).owner = (pflOf before).owner) : OpenPortfolioRuleDeltaWith true before after

abbrev OpenPortfolioRuleDelta := OpenPortfolioRuleDeltaWith true

/-- A nondelegated portfolio has no matcher-fill constructor. -/
theorem OpenPortfolioRuleDelta.withoutMatcher
    {before after : ChainAcct} (delta : OpenPortfolioRuleDelta before after)
    (disabled : (pflOf before).matcherCtx = Pubkey.zero) :
    OpenPortfolioRuleDeltaWith false before after := by
  cases delta with
  | stutter same => exact .stutter same
  | lamportCreditOnly credit => exact .lamportCreditOnly credit
  | unsignedDeposit amount credit => exact .unsignedDeposit amount credit
  | refreshSettlement b victim run committed rules identity =>
    exact .refreshSettlement b victim run committed rules identity
  | liquidation b victim run committed rules identity =>
    exact .liquidation b victim run committed rules identity
  | windDownClear b victim run committed rules identity =>
    exact .windDownClear b victim run committed rules identity
  | resolvedClaim b victim run committed rules identity =>
    exact .resolvedClaim b victim run committed rules identity
  | matcherFill _ _ _ _ delegated _ _ => exact (delegated disabled).elim

/-- Every rule fixes both owners and transports the open portfolio's live identity. -/
theorem openPortfolioRuleDelta_preserves_owner
    {allowMatcher : Bool} {before after : ChainAcct}
    (delta : OpenPortfolioRuleDeltaWith allowMatcher before after) :
    after.owner = before.owner ∧ (pflOf after).owner = (pflOf before).owner ∧
    ∀ {p d o k : Pubkey} {c post : AccountDb}, OpenPortfolioAt p d o c k →
      c.accts k = some before → post.accts k = some after → OpenPortfolioAt p d o post k := by
  have transport (identity : after.owner = before.owner ∧ after.data.size = before.data.size ∧
      (pflOf after).magic = (pflOf before).magic ∧ (pflOf after).dex = (pflOf before).dex ∧
      (pflOf after).owner = (pflOf before).owner) :
      after.owner = before.owner ∧ (pflOf after).owner = (pflOf before).owner ∧
      ∀ {p d o k : Pubkey} {c post : AccountDb}, OpenPortfolioAt p d o c k →
        c.accts k = some before → post.accts k = some after → OpenPortfolioAt p d o post k := by
    refine ⟨identity.1, identity.2.2.2.2, ?_⟩
    intro p d o k c post portfolio lookup committed
    obtain ⟨a, old, live, dex, owner⟩ := portfolio
    cases Option.some.inj (old.symm.trans lookup)
    exact ⟨after, committed, ⟨identity.1.trans live.1, identity.2.1.trans live.2.1,
      identity.2.2.1.trans live.2.2⟩, identity.2.2.2.1.trans dex, identity.2.2.2.2.trans owner⟩
  have dataTransport (data : after.data = before.data ∧ after.owner = before.owner) :=
    transport ⟨data.2, congrArg ByteArray.size data.1,
      congrArg (fun bytes => (PortfolioHeader.readBytes bytes).magic) data.1,
      congrArg (fun bytes => (PortfolioHeader.readBytes bytes).dex) data.1,
      congrArg (fun bytes => (PortfolioHeader.readBytes bytes).owner) data.1⟩
  cases delta with
  | stutter same =>
    exact dataTransport ⟨congrArg ChainAcct.data same, congrArg ChainAcct.owner same⟩
  | lamportCreditOnly credit => exact dataTransport ⟨credit.1, credit.2.1⟩
  | unsignedDeposit amount credit =>
    exact transport ⟨credit.2.1, credit.2.2.1,
      by simpa only using congrArg PortfolioHeader.magic credit.2.2.2.1,
      by simpa only using congrArg PortfolioHeader.dex credit.2.2.2.1,
      by simpa only using congrArg PortfolioHeader.owner credit.2.2.2.1⟩
  | refreshSettlement _ _ _ _ _ identity => exact transport identity
  | liquidation _ _ _ _ _ identity => exact transport identity
  | windDownClear _ _ _ _ _ identity => exact transport identity
  | resolvedClaim _ _ _ _ _ identity => exact transport identity
  | matcherFill _ _ _ _ _ _ identity => exact transport identity

private def openTransferEntries (src mint dst auth : AccountView) :
    List LeanSVM.Verify.CpiInvokeAuto.MetaEntry :=
  [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]

private def openTransferLayout (buf src mint dst auth seeds : Ptr) :
    LeanSVM.Verify.CpiInvokeAuto.CpiBufLayout :=
  LeanSVM.Verify.CpiInvokeAuto.metasFirstLayout buf (openTransferEntries src mint dst auth)
    [src, mint, dst, auth] seeds (if seeds == 0 then 0 else 1)

private def openTransferMarshal (tok src mint dst auth : AccountView) (amount : UInt64)
    (dec : UInt8) (seeds : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 344
  storeU8 (buf + 328) 0 12
  storeU64 (buf + 328) 1 amount
  storeU8 (buf + 328) 9 dec
  LeanSVM.Verify.CpiInvokeAuto.marshalLayout .metasFirst
    (openTransferLayout buf src mint dst auth seeds) tok ⟨buf + 328, 10⟩
  let rc ← sysInvokeSignedC buf (buf + 104) 4 seeds (if seeds == 0 then 0 else 1)
  SolanaM.require (rc == 0) rc

private theorem openTransferMarshal_shape (tok : AccountView) (a : Ptr) (amount : UInt64)
    (dec : UInt8) (seeds : Ptr) :
    LeanSVM.Verify.SplTokenSpecs.mirrorExecTransferChecked tok a amount dec seeds =
      (do
        let src ← loadU64 a 0
        let mint ← loadU64 a 8
        let dst ← loadU64 a 16
        let auth ← loadU64 a 24
        openTransferMarshal tok src mint dst auth amount dec seeds) := by
  simp only [LeanSVM.Verify.SplTokenSpecs.mirrorExecTransferChecked, openTransferMarshal,
    LeanSVM.Verify.CpiInvokeAuto.marshalLayout, openTransferLayout,
    LeanSVM.Verify.CpiInvokeAuto.metasFirstLayout, openTransferEntries, writeMetasList,
    writeInfosList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat]

open LeanSVM.Verify.CpiInvokeAuto in
private theorem openTransferMarshal_spec
    {tok src mint dst auth : AccountView} {amount : UInt64} {dec : UInt8} {seeds : Ptr}
    {s t : SvmState} (room : StackRoom s 344)
    (windows : ∀ a ∈ [src, mint, dst, auth], AccWindow a)
    (run : openTransferMarshal tok src mint dst auth amount dec seeds s = .ok () t) :
    ∃ buf prep,
      CpiInvokeSpec s prep (openTransferLayout buf src mint dst auth seeds).call tok ⟨buf + 328, 10⟩
        (openTransferEntries src mint dst auth) [src, mint, dst, auth] ∧
      SignedCpiCallSpec (openTransferLayout buf src mint dst auth seeds).call prep t := by
  unfold openTransferMarshal at run
  obtain ⟨buf, allocated, alloc, run⟩ := (bind_ok_iff ..).mp run
  have scratch := CpiScratchFrame.of_alloc (by decide :
    (((344 : UInt64) + 7) &&& 0xfffffffffffffff8) = 344) alloc
  have high := room.2
  have endEq : buf.toNat + 344 = s.stackSp.toNat := by
    obtain ⟨_, endEq, _⟩ := LeanSVM.Verify.SplTokenSpecs.stackAlloc_ok (n := 344)
      (by decide) room.1 alloc
    exact endEq
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have off328 : (buf + 328).toNat = buf.toNat + 328 :=
    u64_add_toNat_noWrap (by
      change buf.toNat + 328 < 2 ^ 64
      omega)
  obtain ⟨_, s1, op, run⟩ := (bind_ok_iff ..).mp run
  have scratch := scratch.step_storeU8 (by simpa only [u64_add_0] using
    (show buf.toNat ≤ (buf + 328).toNat ∧ (buf + 328).toNat + 1 ≤ s.stackSp.toNat by omega)) op
  obtain ⟨_, s2, amt, run⟩ := (bind_ok_iff ..).mp run
  have off1 : (buf + 328 + 1).toNat = buf.toNat + 329 := by
    rw [u64_add_toNat_noWrap (by
      change (buf + 328).toNat + 1 < 2 ^ 64
      omega), off328]
    rfl
  have scratch := scratch.step_storeU64 (by omega) amt
  obtain ⟨_, s3, decimals, run⟩ := (bind_ok_iff ..).mp run
  have off9 : (buf + 328 + 9).toNat = buf.toNat + 337 := by
    rw [u64_add_toNat_noWrap (by
      change (buf + 328).toNat + 9 < 2 ^ 64
      omega), off328]
    rfl
  have scratch := scratch.step_storeU8 (by omega) decimals
  obtain ⟨_, prep, marshalled, invoke⟩ := (bind_ok_iff ..).mp run
  have fit : (openTransferLayout buf src mint dst auth seeds).Fits buf s.stackSp :=
    CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _) (by
      change buf.toNat + 40 + 16 * 4 + 56 * 4 ≤ s.stackSp.toNat
      omega) room.2 (by simp [openTransferEntries]) (by simp)
  have wire := (marshalLayout_spec fit scratch (Nat.le_refl _) windows marshalled).1
  exact ⟨buf, prep, wire, signedCall_of_run (cpi_require_rc0_elim (err := id) invoke)⟩

private theorem tok22_invocation_preserves_non22_slot
    {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    (nd : ∀ i, b.nonDup i = true) {s0 prep : SvmState} {proposed : UInt64 → UInt8}
    {inv : CpiInvocation}
    (frame : TypedToken2022Guard.Token2022InvocationFrame prep.mem proposed inv)
    (agree : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → prep.mem x = s0.mem x)
    (program : readPubkey prep inv.progKeyPtr = splToken2022ProgId)
    (infos : ∀ i ∈ inv.infos, ∃ k : Fin n,
      i.ownerPtr = AccountView.ownerPtr (b.slotPtr k.val) ∧ i.dataPtr = b.dataPtr k.val ∧
        i.dataLen.toNat = (b.acct k).data.size) :
    ∀ j : Fin n, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → proposed x = prep.mem x := by
  intro j not22 x inside
  have hj := b.slot_info (nd j)
  have off : (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 :=
    u64_add_toNat_noWrap (by
      change (b.slotPtr j.val).toNat + 40 < 2 ^ 64
      have := hj.2.1
      omega)
  apply frame.dataOnly x
  intro i member _ owned hit
  obtain ⟨k, owner, data, len⟩ := infos i member
  have hk := b.slot_info (nd k)
  have dataOff : (b.dataPtr k.val).toNat = (b.slotPtr k.val).toNat + 88 :=
    dataPtr_toNat_of_lt (FrameAuto.header_end_lt (nd k))
  by_cases eq : j = k
  · subst k
    have same := (memEq32_iff_readPubkey prep _ _).mp owned
    rw [owner, program] at same
    apply not22
    have ownOff := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by
      have := hj.2.1
      omega)
    exact (readPubkey_eq_of_memEqRange (by
      have := hj.2.1
      omega) fun y hy => agree y (by
        unfold inSpan at hy
        omega)).symm.trans same
  · rw [data, len] at hit
    unfold inSpanNat at inside hit
    rw [off] at inside
    rw [dataOff] at hit
    rcases TxCommitFrame.slotDisjoint eq (nd j) (nd k) with left | right
    all_goals omega

open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.SplTokenSpecs in
private theorem tok22_mirror_preserves_non22_slot
    {c metas signers ix pid} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    {src mint dst auth : Fin 7} {a seeds amount : UInt64} {dec : UInt8} {s t : SvmState}
    (lengths : ∀ k : Fin 7, (s.readU64 (b.slotPtr k.val + ABI.accDataLenOffset)).toNat =
      (b.acct k).data.size)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (handler : s.cpiHandler = hCpi)
    (room : StackRoom s 344) (token : accKey s (b.slotPtr 6) = splToken2022ProgId)
    (a0 : s.readU64 a = b.slotPtr src.val) (a1 : s.readU64 (a + 8) = b.slotPtr mint.val)
    (a2 : s.readU64 (a + 16) = b.slotPtr dst.val) (a3 : s.readU64 (a + 24) = b.slotPtr auth.val)
    (run : mirrorExecTransferChecked (b.slotPtr 6) a amount dec seeds s = .ok () t) :
    ∀ j : Fin 7, accOwner s (b.slotPtr j.val) ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = s.mem x := by
  rw [openTransferMarshal_shape] at run
  obtain ⟨_, s1, l0, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, state0⟩ := loadU64_ok_elim l0
  rw [state0] at run
  obtain ⟨_, s2, l1, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, state1⟩ := loadU64_ok_elim l1
  rw [state1] at run
  obtain ⟨_, s3, l2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, state2⟩ := loadU64_ok_elim l2
  rw [state2] at run
  obtain ⟨_, s4, l3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, state3⟩ := loadU64_ok_elim l3
  rw [state3] at run
  rw [u64_add_0, a0, a1, a2, a3] at run
  have windows : ∀ v ∈ [b.slotPtr src.val, b.slotPtr mint.val, b.slotPtr dst.val, b.slotPtr auth.val],
      AccWindow v := by
    intro v member
    rcases (by simpa using member : v = b.slotPtr src.val ∨ v = b.slotPtr mint.val ∨
      v = b.slotPtr dst.val ∨ v = b.slotPtr auth.val) with rfl | rfl | rfl | rfl
    all_goals exact ⟨Nat.le_trans (by decide) (b.slot_info (nd _)).1,
      Nat.le_of_lt (FrameAuto.header_end_lt (nd _))⟩
  obtain ⟨buf, prep, wire, call⟩ := openTransferMarshal_spec room windows run
  have above (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) : prep.mem x = s.mem x :=
    wire.above x (Nat.le_trans room.2 (Nat.le_trans (by decide) hx))
  let inv := (openTransferLayout buf (b.slotPtr src.val) (b.slotPtr mint.val)
    (b.slotPtr dst.val) (b.slotPtr auth.val) seeds).call.inv prep
  have program : readPubkey prep inv.progKeyPtr = splToken2022ProgId := by
    rw [wire.programPtr]
    have h6 := b.slot_info (nd 6)
    rw [show (6 : Fin 7).val = 6 from rfl] at h6
    have keyOff := keyPtr_toNat_of_lt (a := b.slotPtr 6) (by
      have := h6.2.1
      omega)
    exact (readPubkey_eq_of_memEqRange (by
      have := h6.2.1
      omega) fun x hx =>
      above x (by
        unfold inSpan at hx
        omega)).trans token
  have is22 : isToken2022Inv prep.mem inv :=
    (isProgInv_iff_readPubkey splToken2022ProgId prep inv).mpr program
  have frame := guard prep.mem _ inv is22 ((wire.handler.trans handler) ▸ call.success)
  have infos : ∀ i ∈ inv.infos, ∃ k : Fin 7,
      i.ownerPtr = AccountView.ownerPtr (b.slotPtr k.val) ∧ i.dataPtr = b.dataPtr k.val ∧
        i.dataLen.toNat = (b.acct k).data.size := by
    intro i member
    rw [wire.infos] at member
    simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    all_goals exact ⟨_, rfl, rfl, lengths _⟩
  intro j owner x inside
  have unchanged := tok22_invocation_preserves_non22_slot b nd frame above program infos j owner x inside
  have hj := b.slot_info (nd j)
  have off := u64_add_ofNat_toNat_noWrap (a := b.slotPtr j.val) (k := 40) (by
    have := hj.2.1
    omega)
  have aboveX : ACC_MEM_LO.toNat ≤ x.toNat := by
    have low := hj.1
    change (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 at off
    unfold inSpanNat at inside
    rw [off] at inside
    omega
  rw [call.writeback x, unchanged]
  simpa only [ite_self] using above x aboveX

open LeanSVM.Verify.SplTokenSpecs in
private theorem tok22_mirror_from_prelude
    {c metas signers ix pid} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    {src mint dst auth : Fin 7} {a seeds amount : UInt64} {dec : UInt8} {s sA t : SvmState}
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (handler : sA.cpiHandler = hCpi)
    (above : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s.mem x)
    (room : StackRoom sA 344) (token : accKey s (b.slotPtr 6) = splToken2022ProgId)
    (a0 : sA.readU64 a = b.slotPtr src.val) (a1 : sA.readU64 (a + 8) = b.slotPtr mint.val)
    (a2 : sA.readU64 (a + 16) = b.slotPtr dst.val) (a3 : sA.readU64 (a + 24) = b.slotPtr auth.val)
    (run : mirrorExecTransferChecked (b.slotPtr 6) a amount dec seeds sA = .ok () t) :
    ∀ j : Fin 7, accOwner s (b.slotPtr j.val) ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = s.mem x := by
  have info (j : Fin 7) := b.slot_info (nd j)
  have lengths (j : Fin 7) := congrArg UInt64.toNat
    (accHeader_eq_of_above (info j).1 (FrameAuto.header_end_lt (nd j)) above).1
  have length (j : Fin 7) := (lengths j).trans (AgaveAuto.readAccDataLen_of_dataFrame pre (nd j))
  have i6 := info 6
  rw [show (6 : Fin 7).val = 6 from rfl] at i6
  have tok := (key_eq_abv _ i6.1 (by
    have := i6.2.1
    omega) above).trans token
  have keep := tok22_mirror_preserves_non22_slot b nd length guard handler room tok a0 a1 a2 a3 run
  intro j owner x inside
  have same := owner_eq_abv _ (info j).1 (FrameAuto.header_end_lt (nd j)) above
  have offset := u64_add_ofNat_toNat_noWrap (a := b.slotPtr j.val) (k := 40) (by
    have := (info j).2.1
    omega)
  change (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 at offset
  have low : ACC_MEM_LO.toNat ≤ x.toNat := by
    unfold inSpanNat at inside
    rw [offset] at inside
    have := (info j).1
    omega
  exact (keep j (same ▸ owner) x inside).trans (above x low)

open LeanSVM.Verify.SplTokenSpecs in
private theorem tok22_transfer_preserves_non22_slot
    {c metas signers ix pid} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    {src mint dst auth : Fin 7} {amount : UInt64} {dec : UInt8} {s0 t : SvmState}
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (hHand : s0.cpiHandler = hCpi)
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () t) :
    ∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = s0.mem x := by
  have hDef : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 (b.slotPtr src.val)
        storeU64 accs4 8 (b.slotPtr mint.val)
        storeU64 accs4 16 (b.slotPtr dst.val)
        storeU64 accs4 24 (b.slotPtr auth.val)
        mirrorExecTransferChecked (b.slotPtr 6) accs4 amount dec 0) s0 := rfl
  rw [hDef] at run
  obtain ⟨a, s1, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨hA4, hA4Hi, hs1⟩ := stackAlloc_ok (n := 32) (by decide) (by omega) hAlloc
  obtain ⟨_, s2, hW0, run⟩ := (bind_ok_iff ..).mp run
  have hs2 := storeU64_ok_elim hW0
  obtain ⟨_, s3, hW1, run⟩ := (bind_ok_iff ..).mp run
  have hs3 := storeU64_ok_elim hW1
  obtain ⟨_, s4, hW2, run⟩ := (bind_ok_iff ..).mp run
  have hs4 := storeU64_ok_elim hW2
  obtain ⟨_, sA, hW3, hExec⟩ := (bind_ok_iff ..).mp run
  have hsA := storeU64_ok_elim hW3
  have hsAEq : sA = writePubkey s1 a
      ⟨b.slotPtr src.val, b.slotPtr mint.val, b.slotPtr dst.val, b.slotPtr auth.val⟩ := by
    rw [hsA, hs4, hs3, hs2, u64_add_0]
    rfl
  have hS4 := store4_u64_spec (a := a) (v0 := b.slotPtr src.val) (v1 := b.slotPtr mint.val)
    (v2 := b.slotPtr dst.val) (v3 := b.slotPtr auth.val) (s := s1) (by omega)
  have hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x := fun x hx => by
    rw [hsAEq, stack_preserves_above_accLo (by omega) hS4.2.2.2.2 x hx, hs1]
  have hAEqState : sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a := by
    rw [hsAEq, hs1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  exact tok22_mirror_from_prelude b nd pre guard (hAEqState.1.trans hHand) hAbvA
    ⟨by
      rw [hAEqState.2.2.2]
      omega, by
      rw [hAEqState.2.2.2]
      omega⟩ hTok22
    (hsAEq.symm ▸ hS4.1) (hsAEq.symm ▸ hS4.2.1) (hsAEq.symm ▸ hS4.2.2.1)
    (hsAEq.symm ▸ hS4.2.2.2.1) hExec

open LeanSVM.Verify.SplTokenSpecs in
private theorem tok22_transferSigned_preserves_non22_slot
    {c metas signers ix pid} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    {src mint dst auth : Fin 7} {amount : UInt64} {dec bump : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {s0 t : SvmState}
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (hHand : s0.cpiHandler = hCpi)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () t) :
    ∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = s0.mem x := by
  rw [TypedToken2022Vault.tcs_def] at run
  obtain ⟨a, s1, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨hA, hAHi, hs1⟩ := stackAlloc_ok (n := 104) (by decide) (by omega) hAlloc
  obtain ⟨_, s2, hW0, run⟩ := (bind_ok_iff ..).mp run
  have hs2 := storeU64_ok_elim hW0
  obtain ⟨_, s3, hW1, run⟩ := (bind_ok_iff ..).mp run
  have hs3 := storeU64_ok_elim hW1
  obtain ⟨_, s4, hW2, run⟩ := (bind_ok_iff ..).mp run
  have hs4 := storeU64_ok_elim hW2
  obtain ⟨_, sA0, hW3, run⟩ := (bind_ok_iff ..).mp run
  have hsA0 := storeU64_ok_elim hW3
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  rw [show a + 40 = a + 32 + 8 from (u64_add_assoc a 32 8).symm,
    show a + 88 = a + 32 + 56 from (u64_add_assoc a 32 56).symm] at run
  obtain ⟨sA, hASp, hAH, hAC, _, _, hAPriv, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_bind_ok (by omega) run
  have hsA0Eq : sA0 = writePubkey s1 a
      ⟨b.slotPtr src.val, b.slotPtr mint.val, b.slotPtr dst.val, b.slotPtr auth.val⟩ := by
    rw [hsA0, hs4, hs3, hs2, u64_add_0]
    rfl
  have hS4 := store4_u64_spec (a := a) (v0 := b.slotPtr src.val) (v1 := b.slotPtr mint.val)
    (v2 := b.slotPtr dst.val) (v3 := b.slotPtr auth.val) (s := s1) (by omega)
  have hAOut : ∀ x, ¬ inSpanNat a 104 x → sA.mem x = s0.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by
          unfold inSpanNat at hin
          omega, by
          unfold inSpanNat at hin
          omega⟩),
      hsA0Eq, hS4.2.2.2.2 x (fun hin => hx ⟨hin.1, by
          unfold inSpanNat at hin
          omega⟩), hs1]
  have hAbvA := stack_preserves_above_accLo (by omega) hAOut
  have hEq0 : ∀ p, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPdaOut x (fun hin => by
          unfold inSpan at hx
          unfold inSpanNat at hin
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
  have hAEqState : sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a := by
    rw [hAH, hAC, hAPriv, hASp, hsA0Eq, hs1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  refine tok22_mirror_from_prelude b nd (src := src) (mint := mint) (dst := dst) (auth := auth)
    pre guard (hAEqState.1.trans hHand) hAbvA
    ⟨by
      rw [hAEqState.2.2.2]
      omega, by
      rw [hAEqState.2.2.2]
      omega⟩ hTok22
      ?_ ?_ ?_ ?_ hExec
  · rw [hEq0 a (by omega), hsA0Eq]
    exact hS4.1
  · rw [hEq0 _ (by
      rw [ptr_add 8 8 (by omega)]
      omega), hsA0Eq]
    exact hS4.2.1
  · rw [hEq0 _ (by
      rw [ptr_add 16 16 (by omega)]
      omega), hsA0Eq]
    exact hS4.2.2.1
  · rw [hEq0 _ (by
      rw [ptr_add 24 24 (by omega)]
      omega), hsA0Eq]
    exact hS4.2.2.2.1

private theorem open_full_span_sub_slot
    {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    {j : Fin n} (nd : b.nonDup j = true) {x : Ptr}
    (inside : inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x) :
    inSpanNat (b.slotPtr j.val) (88 + (b.acct j).data.size) x := by
  have info := b.slot_info nd
  have offset := u64_add_ofNat_toNat_noWrap (a := b.slotPtr j.val) (k := 40) (by
    have := info.2.1
    omega)
  change (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 at offset
  unfold inSpanNat at inside ⊢
  rw [offset] at inside
  omega

private theorem open_commit_stutter
    {c metas signers ix pid n key} {post : SvmState}
    (b : TxSlotBundle c metas signers ix pid n) {dirty : List (Fin n)}
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtySlots (dirty.map Fin.val) x → post.mem x = b.sPre.mem x)
    (clean : ∀ i ∈ dirty, key ≠ b.key i) {before : ChainAcct} (lookup : c.accts key = some before) :
    (commitTx c metas signers post).accts key = some before := by
  apply commitTx_acct_unchanged_of_mem_agree c metas signers ix pid post key before b.hB lookup
  intro j hj same nd _ x hx
  have info := serializeTx_slot_info c metas signers ix pid b.hB hj nd
  have original : c.acctOrEmpty (metas[j]'hj).key = before :=
    AgaveAuto.acctOrEmpty_eq_of_lookup (same ▸ lookup)
  have bound := info.2.1
  rw [original] at bound
  have off : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 :=
    u64_add_toNat_noWrap (by
      change (b.slotPtr j).toNat + 40 < 2 ^ 64
      change (b.slotPtr j).toNat + 88 + before.data.size + _ < 2 ^ 64 at bound
      omega)
  have inside : inSlotFull (b.slotPtr j) before.data.size x := by
    change inSpanNat (b.slotPtr j + 40) (48 + before.data.size) x at hx
    unfold inSpanNat at hx
    unfold inSlotFull inSpanNat
    rw [off] at hx
    omega
  apply frame x (Nat.le_trans info.1 inside.1)
  rintro ⟨i, member, ndi, hit⟩
  obtain ⟨k, hk, eq⟩ := List.mem_map.mp member
  have sameIndex : k = i := Fin.ext eq
  subst k
  have ne : i.val ≠ j := by
    intro eq
    apply clean i hk
    apply Eq.symm
    change (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key = key
    simpa only [eq] using same
  exact inSlotFull_disjoint_of_ne c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) hj ne (b.hNonDup i ndi) nd
    (original ▸ inside) hit

private theorem open_pubkeyIsZero_pure (p : Ptr) : PureM (pubkeyIsZero p) := by
  unfold pubkeyIsZero
  repeat first
    | exact SvmPeel.PureOp.pureM
    | apply PureM.bind
    | intro

private theorem open_vault_check_pure (d : Ptr) (mint vault tok : AccountView) :
    PureM (checkDexVaultAndMint d mint vault tok) := by
  unfold checkDexVaultAndMint checkTokenProg
  repeat first
    | exact SvmPeel.PureOp.pureM
    | apply PureM.bind
    | intro

private def openSystemEntries (src dst : AccountView) : List CpiInvokeAuto.MetaEntry :=
  [(src, 1, 1), (dst, 1, 0)]

private def openSystemLayout (buf : Ptr) (src dst : AccountView) : CpiInvokeAuto.CpiBufLayout :=
  CpiInvokeAuto.metasFirstLayout buf (openSystemEntries src dst) [src, dst] 0 0

private def openSystemMarshal (sys src dst : AccountView) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 200
  storeU32 (buf + 184) 0 2
  storeU64 (buf + 184) 4 amount
  CpiInvokeAuto.marshalLayout .metasFirst (openSystemLayout buf src dst) sys ⟨buf + 184, 12⟩
  let rc ← sysInvokeSignedC buf (buf + 72) 2 0 0
  SolanaM.require (rc == 0) rc

private theorem openSystemMarshal_shape (sys src dst : AccountView) (amount : UInt64) :
    CPI.systemTransfer sys src dst amount = openSystemMarshal sys src dst amount := by
  simp only [CPI.systemTransfer, openSystemMarshal, CpiInvokeAuto.marshalLayout, openSystemLayout,
    CpiInvokeAuto.metasFirstLayout, openSystemEntries, writeMetasList, writeInfosList,
    bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat]

open CpiInvokeAuto in
private theorem open_system_wire {sys src dst : AccountView} {amount : UInt64} {s t : SvmState}
    (room : StackRoom s 201) (windows : ∀ a ∈ [src, dst], AccWindow a)
    (run : CPI.systemTransfer sys src dst amount s = .ok () t) :
    ∃ buf prep, CpiInvokeSpec s prep (openSystemLayout buf src dst).call sys ⟨buf + 184, 12⟩
      (openSystemEntries src dst) [src, dst] ∧
      SignedCpiCallSpec (openSystemLayout buf src dst).call prep t ∧ prep.readU32 (buf + 184) = 2 := by
  rw [openSystemMarshal_shape] at run
  unfold openSystemMarshal at run
  obtain ⟨buf, allocated, alloc, run⟩ := (bind_ok_iff ..).mp run
  have scratch := CpiScratchFrame.of_alloc (by decide : (((200 : UInt64) + 7) &&& 0xfffffffffffffff8) = 200) alloc
  have low := room.1
  have n200 : (200 : UInt64).toNat = 200 := rfl
  have n4 : (4 : UInt64).toNat = 4 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  obtain ⟨bufEq, endEq, _⟩ := SplTokenSpecs.stackAlloc_ok (n := 200) (by decide) (by omega) alloc
  have budget : CpiScratchBudget s 200 buf := ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr (by omega), bufEq⟩
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have high := room.2
  have off184 : (buf + 184).toNat = buf.toNat + 184 := u64_add_toNat_noWrap (by
    change buf.toNat + 184 < 2 ^ 64
    omega)
  obtain ⟨_, opState, op, run⟩ := (bind_ok_iff ..).mp run
  have scratch := scratch.step_storeU32 (by
    simpa only [u64_add_0] using (show buf.toNat ≤ (buf + 184).toNat ∧
      (buf + 184).toNat + 4 ≤ s.stackSp.toNat by omega)) op
  obtain ⟨_, dataState, amt, run⟩ := (bind_ok_iff ..).mp run
  have off4 : (buf + 184 + 4).toNat = buf.toNat + 188 := by
    rw [u64_add_toNat_noWrap (by
      change (buf + 184).toNat + 4 < 2 ^ 64
      omega), off184]
    rfl
  have scratch := scratch.step_storeU64 (by omega) amt
  obtain ⟨_, prep, marshalled, invoked⟩ := (bind_ok_iff ..).mp run
  have fit : (openSystemLayout buf src dst).Fits buf s.stackSp :=
    CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _) (by
      change buf.toNat + 40 + 16 * 2 + 56 * 2 ≤ s.stackSp.toNat
      omega) room.2 (by simp [openSystemEntries]) (by simp)
  unfold marshalLayout at marshalled
  obtain ⟨_, metaState, hm, marshalled⟩ := (bind_ok_iff ..).mp marshalled
  obtain ⟨_, infoState, hi, hx⟩ := (bind_ok_iff ..).mp marshalled
  have out := budget.marshal_metasFirst_within (L := openSystemLayout buf src dst) sys ⟨buf + 184, 12⟩
    fit scratch windows rfl rfl rfl (wM := 32) (wI := 112) (wAll := 184)
    rfl rfl (by decide) (by decide) (by decide) (by
      change 72 + 112 ≤ 184
      decide) hm hi hx
  refine ⟨buf, prep, out.1, signedCall_of_run (cpi_require_rc0_elim (err := id) invoked), ?_⟩
  rw [readU32_eq_of_memEqRange (s2 := dataState) (by omega) (fun x hx =>
    out.2.2.2 x (by
      unfold inSpan at hx
      unfold inSpanNat
      rw [u64_add_0]
      omega)), SplTokenSpecs.storeU64_ok_elim amt,
    readU32_eq_of_memEqRange (s2 := opState) (by omega) (fun x hx =>
      mem_writeU64_outside_span _ _ x _ (by omega) (by
        unfold inSpan at hx ⊢
        omega)), SplTokenSpecs.storeU32_ok_elim op, u64_add_0, readU32_writeU32_same]

open CpiInvokeAuto in
private theorem open_system_source_empty {c metas signers ix pid hCpi t amount}
    (b : Percolator.TypedAccounts.Lifecycle.InitDexAccs.Bundle c metas signers ix pid)
    (policy : CpiPolicyAgave pid hCpi)
    (sys : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 5) = systemProgId)
    (run : CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3) amount
      (b.tx.sPreCpi hCpi) = .ok () t) : (b.tx.acct 1).data.size = 0 := by
  have nd := b.allNonDup
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi
    (k := 201) (by decide)
  have window (i : Fin 6) : AccWindow (b.tx.slotPtr i.val) :=
    ⟨Nat.le_trans (by decide) (b.tx.slot_info (nd i)).1, Nat.le_of_lt (FrameAuto.header_end_lt (nd i))⟩
  obtain ⟨buf, prep, wire, call, opcode⟩ := open_system_wire room (by
    intro a member
    rcases (by simpa using member : a = b.tx.slotPtr 1 ∨ a = b.tx.slotPtr 3) with rfl | rfl
    · exact window 1
    · exact window 3) run
  let inv := (openSystemLayout buf (b.tx.slotPtr 1) (b.tx.slotPtr 3)).call.inv prep
  have accAbove : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have info := b.tx.slot_info (nd 5)
  simp only [show (5 : Fin 6).val = 5 from rfl] at info
  have keyOff := keyPtr_toNat_of_lt (a := b.tx.slotPtr 5) (by
    have := info.2.1
    omega)
  have program : isSystemProgInv prep.mem inv := by
    apply (isSystemProgInv_iff_readPubkey prep inv).mpr
    rw [wire.programPtr]
    exact (readPubkey_eq_of_memEqRange (by
      have := info.2.1
      omega) fun x hx => wire.above x (Nat.le_trans room.2 (by
        unfold inSpan at hx
        have := info.1
        omega))).trans sys
  have success := (policy.1 prep.mem inv (.inr program)).symm.trans (wire.handler ▸ call.success)
  have facts := defaultCpiHandler_systemTransfer_ok prep.mem _ inv
    (expectedCpiInfo (b.tx.sPreCpi hCpi) _ (b.tx.slotPtr 1))
    (expectedCpiInfo (b.tx.sPreCpi hCpi) _ (b.tx.slotPtr 3)) [] program
    (by
      rw [wire.dataLen]
      exact UInt64.le_refl 12) (by
      rw [wire.dataPtr]
      exact opcode) wire.infos success
  have empty : (b.tx.sPreCpi hCpi).readU64 (b.tx.slotPtr 1 + ABI.accDataLenOffset) = 0 := facts.2.2.2.1
  have length := (b.tx.slot_info (nd 1)).2.2.2.2.2.2.1
  change b.tx.sPre.readU64 (b.tx.slotPtr 1 + ABI.accDataLenOffset) =
    UInt64.ofNat (b.tx.acct 1).data.size at length
  rw [b.tx.sPreCpi_readU64 hCpi _, length] at empty
  have bound := (b.tx.slot_info (nd 1)).2.1
  have empty := congrArg UInt64.toNat empty
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at empty
  exact empty

open TypedToken2022Guard in
private theorem open_init_token_frame
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
    (b : TxSlotBundle c metas signers ix p 6) (nd : ∀ i, b.nonDup i = true)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave p hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ (p ≠ splToken2022ProgId ∧ Token2022NoOwnerEscalation p hCpi))
    {s2 s3 s4 : SvmState} (hHand : s3.cpiHandler = hCpi)
    (hSpLo : 224 ≤ s3.stackSp.toNat) (hSpHi : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokKey : b.key 4 = splTokenProgId ∨ b.key 4 = splToken2022ProgId)
    (hW3 : MemStackOr b.sPre s3 (fun x => inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (AccountView.ownerPtr (b.slotPtr 3)) 213 x))
    (keyAt3 : ∀ i : Fin 6, i.val ∉ [1, 3] → accKey s3 (b.slotPtr i.val) = b.key i)
    (hKeyAt2 : ∀ i : Fin 6, i.val ∉ [1, 3] → accKey s2 (b.slotPtr i.val) = b.key i)
    (s2Len : s2.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165)
    (s3Own : accOwner s3 (b.slotPtr 3) = readPubkey s2 (AccountView.keyPtr (b.slotPtr 4)))
    (assignFr : MemStackOr s2 s3 (fun x => inSpanNat (AccountView.ownerPtr (b.slotPtr 3)) 32 x))
    (hInit : CPI.tokenInitializeAccount3 (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 2)
      (AccountView.keyPtr (b.slotPtr 3)) s3 = .ok () s4) :
    MemStackOr s3 s4 (fun x => inSpan (AccountView.ownerPtr (b.slotPtr 3)) 213 x) := by
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) := FrameAuto.slot_subspan (nd i)
    (off := ABI.accLamportsOffset) (w := 8) (by simp [FrameAuto.slotSize, ABI.accLamportsOffset, pad])
  have i2 := b.slot_info (nd ⟨2, by decide⟩)
  have i3 := b.slot_info (nd ⟨3, by decide⟩)
  have i4 := b.slot_info (nd ⟨4, by decide⟩)
  dsimp only at i2 i3 i4
  have k3 := keyPtr_toNat_of_lt (a := b.slotPtr 3) (by omega)
  have own3 := ownerPtr_toNat_of_lt (a := b.slotPtr 3) (by omega)
  have d3 := dataPtr_toNat_of_lt (a := b.slotPtr 3) (by omega)
  have key4 := keyAt3 ⟨4, by decide⟩ (by decide)
  have key2 := keyAt3 ⟨2, by decide⟩ (by decide)
  have key4_2 := hKeyAt2 ⟨4, by decide⟩ (by decide)
  dsimp only at key4 key2 key4_2
  rcases hTokKey with tk1 | tk22
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, initFr⟩ := tokenInitializeAccount3_memStackOr hPol hHand
      hSpLo hSpHi i4.1 (by omega) (key4.trans tk1) i3.1 (by omega)
      i2.1 (by omega) (by omega) (by omega) hInit
    exact initFr.weaken fun _ hx => by
      simp only [inSpanNat, inSpan, d3, own3, UInt64.reduceToNat] at hx ⊢
      omega
  · rcases hGuard with rfl | ⟨hNe22, h22⟩
    · exact absurd (key4.trans tk22)
        (defaultCpiHandler_tokenInitializeAccount3_not_2022 hHand hSpLo hSpHi i4.1 (by omega)
          i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit)
    · have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
      have h80 : (b.slotPtr 3 + ABI.accDataLenOffset).toNat = (b.slotPtr 3).toNat + 80 :=
        u64_add_toNat_noWrap (by omega)
      have s3Len : s3.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 :=
        (assignFr.readU64_disjoint (FrameAuto.slot_spanValid (FrameAuto.slot_subspan (nd ⟨3, by decide⟩)
          (off := ABI.accDataLenOffset) (w := 8) (by simp [FrameAuto.slotSize, ABI.accDataLenOffset, pad]))
          (nd ⟨3, by decide⟩))
          fun _ hx hin => by
            simp only [inSpan, inSpanNat, h80, own3, UInt64.reduceToNat] at hx hin
            omega).symm ▸ s2Len
      have d31 := FrameAuto.slots_disjoint (FrameAuto.slot_subspan (nd 3) (off := ABI.accKeyOffset) (w := 32)
        (by simp [FrameAuto.slotSize, ABI.accKeyOffset, pad])) (fits 1) (by decide) (nd 3) (nd 1)
      have vKey3 : accKey s3 (b.slotPtr 3) = b.key 3 :=
        (hW3.readPubkey_disjoint (b.keyPtr_spanValid (i := 3) (nd 3)) fun x hK h => h.elim
          (not_inSpan_of_spansDisjoint (spansDisjoint_symm d31) hK) fun hv => by
            change inSpan (AccountView.keyPtr (b.slotPtr 3)) 32 x at hK
            simp only [inSpan, k3, own3, UInt64.reduceToNat] at hK hv
            omega).trans (b.lift_read_keyPtr (nd 3))
      have hNe32 : accKey s3 (b.slotPtr 3) ≠ accKey s3 (b.slotPtr 2) := fun eq =>
        b.key_ne (by decide) (nd 3) (nd 2) (vKey3.symm.trans (eq.trans key2))
      obtain ⟨_, initFr, _⟩ := tokenInitializeAccount3_tok22_frame hPol hNe22 h22 hHand hSpLo hSpHi
        i4.1 (by omega) (key4.trans tk22) i3.1 (by omega) s3Len
        (s3Own.trans (key4_2.trans tk22)) i2.1 (by omega) hNe32 (by omega)
        (by omega) hInit
      exact initFr


open TypedSimpleSpecs TypedToken2022Guard FrameAuto WireAuto.CpiBufAuto in
private theorem open_init_cpis_frame (b : Percolator.TypedAccounts.Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave p hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ (p ≠ splToken2022ProgId ∧ Token2022NoOwnerEscalation p hCpi))
    {top s2 s3 s4 : SvmState} {bump : UInt8}
    (tokId : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splTokenProgId ∨
      accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splToken2022ProgId)
    (sysId : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 5) = systemProgId)
    (noTopup : top = b.tx.sPreCpi hCpi)
    (hAlloc : CPI.systemAllocateSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) 165 TAG_DEX_VAULT
      (AccountView.keyPtr (b.tx.slotPtr 0)) bump top = .ok () s2)
    (hAssign : CPI.systemAssignSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) (AccountView.keyPtr (b.tx.slotPtr 4))
      TAG_DEX_VAULT (AccountView.keyPtr (b.tx.slotPtr 0)) bump s2 = .ok () s3)
    (hInit : CPI.tokenInitializeAccount3 (b.tx.slotPtr 4) (b.tx.slotPtr 3) (b.tx.slotPtr 2)
      (AccountView.keyPtr (b.tx.slotPtr 3)) s3 = .ok () s4) :
    MemStackOr b.tx.sPre s4 (fun x => inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) := by
  have nd := b.allNonDup
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) : WithinSlot b.tx i (b.tx.slotPtr i.val + ABI.accLamportsOffset) 8 :=
    slot_subspan (nd i) (by simp [slotSize, ABI.accLamportsOffset, pad])
  have ⟨i0, i1, i2, i3, i4, i5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨b.tx.slot_info (nd ⟨0, by decide⟩), b.tx.slot_info (nd ⟨1, by decide⟩), b.tx.slot_info (nd ⟨2, by decide⟩),
    b.tx.slot_info (nd ⟨3, by decide⟩), b.tx.slot_info (nd ⟨4, by decide⟩), b.tx.slot_info (nd ⟨5, by decide⟩)⟩
  dsimp only at i0 i1 i2 i3 i4 i5
  have ⟨k0, k3, k4, own3, data3⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨keyPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega), keyPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega),
    keyPtr_toNat_of_lt (a := b.tx.slotPtr 4) (by omega), ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega),
    dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)⟩
  subst top
  have hH1 : (b.tx.sPreCpi hCpi).cpiHandler = hCpi := rfl
  have hLow : 1024 ≤ (b.tx.sPreCpi hCpi).stackSp.toNat := by
    change 1024 ≤ STACK_MEM_HI.toNat
    decide
  have hHigh : (b.tx.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  let W (x : Ptr) := inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x
  have narrow {a c : SvmState} {Q : Ptr → Prop} (fr : MemStackOr a c Q)
      (sub : ∀ x, Q x → inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) :
      MemStackOr a c (fun x => inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) := fr.weaken sub
  have ⟨n8, n72, n213⟩ : (8 : UInt64).toNat = 8 ∧ ABI.accLamportsOffset.toNat = 72 ∧
    (213 : UInt64).toNat = 213 := ⟨rfl, rfl, rfl⟩
  have lam3 : (b.tx.slotPtr 3 + ABI.accLamportsOffset).toNat = (b.tx.slotPtr 3).toNat + 72 :=
    u64_add_toNat_noWrap (by omega)
  have W1 : MemStackOr b.tx.sPre (b.tx.sPreCpi hCpi) W := fun _ _ => rfl
  have tokKey : b.tx.key 4 = splTokenProgId ∨ b.tx.key 4 = splToken2022ProgId :=
    tokId.imp (fun h => (b.tx.lift_read_keyPtr (nd 4)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans h))
      (fun h => (b.tx.lift_read_keyPtr (nd 4)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans h))
  have sysKey : b.tx.key 5 = systemProgId :=
    (b.tx.lift_read_keyPtr (nd 5)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans sysId)
  have hVault : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, pad])
  have hdr {s} (fr : MemStackOr b.tx.sPre s W) (i : Fin 6) (h : i.val ∉ [1, 3]) :
      AccMemUnchanged b.tx.sPre s (b.tx.slotPtr i.val) 88 := by
    have head := slot_base_span (i := i) (b := b.tx) (w := 88) (by simp [slotSize, pad])
    exact fr.accMemUnchanged (FrameAuto.slot_spanValid head (nd i))
      (Avoids.or (Avoids.span (slots_disjoint head (fits 1) (fun eq => h (eq ▸ by decide)) (nd i) (nd 1)))
        (Avoids.span (slots_disjoint head hVault (fun eq => h (eq ▸ by decide)) (nd i) (nd 3))))
  have keyAt {s} fr (i : Fin 6) h := (b.tx.slot_hdr_info_of_unchanged (s := s) (nd i) (hdr fr i h)).1
  have ⟨n80, n165, n200, n224⟩ : (80 : UInt64).toNat = 80 ∧ (165 : UInt64).toNat = 165 ∧
      (200 : UInt64).toNat = 200 ∧ (224 : UInt64).toNat = 224 :=
    ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨sp2, _, h2, _, _, preLen, _, _, s2Len, _, _, allocFr⟩ := systemAllocateSigned_memStackOr hPol hH1
    (by omega) hHigh i5.1 (by omega) (keyAt W1 5 (by decide) |>.trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have h80 : (b.tx.slotPtr 3 + 80).toNat = (b.tx.slotPtr 3).toNat + 80 := u64_add_toNat_noWrap (by omega)
  have h88 : (b.tx.slotPtr 3 + 88).toNat = (b.tx.slotPtr 3).toNat + 88 := data3
  have N2 : MemStackOr b.tx.sPre s2 (fun x => inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) :=
    narrow allocFr fun _ hx => by
      change inSpanNat (b.tx.slotPtr 3 + 80) 8 _ ∨ inSpanNat (b.tx.slotPtr 3 + 88) 165 _ at hx
      simp only [inSpanNat, inSpan, UInt64.reduceToNat, h80, h88] at hx ⊢
      rcases hx with h | h
      all_goals omega
  have W2 : MemStackOr b.tx.sPre s2 W := N2.weaken fun _ => Or.inr
  have sp2' : s2.stackSp.toNat = (b.tx.sPreCpi hCpi).stackSp.toNat - 200 := by
    rw [sp2, u64_sub_toNat_noWrap (by omega), n200]
  obtain ⟨sp3, _, h3, _, s3Own, _, assignFr⟩ := systemAssignSigned_memStackOr hPol (h2.trans hH1)
    (by omega) (by omega) i5.1 (by omega) (keyAt W2 5 (by decide) |>.trans sysKey) i3.1 (by omega)
    (by omega) (by omega) (by omega) (by omega) hAssign
  have N3 := N2.trans_same (narrow assignFr fun _ hx => by
    simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢
    omega)
  have W3 : MemStackOr b.tx.sPre s3 W := N3.weaken fun _ => Or.inr
  have sp3' : s3.stackSp.toNat = s2.stackSp.toNat - 224 := by rw [sp3, u64_sub_toNat_noWrap (by omega), n224]
  have initFrame := open_init_token_frame b.tx nd hPol hGuard (h3.trans (h2.trans hH1))
    (by omega) (by omega) tokKey W3 (keyAt W3) (keyAt W2) s2Len s3Own assignFr hInit
  exact N3.trans_same initFrame

open TypedSimpleSpecs Percolator.TypedAccounts Core.SimpleOps PeelFrameAuto in
private theorem open_initDex_payer_stutter {c metas signers ix pid hCpi post}
    (b0 : Lifecycle.InitDexAccs.Bundle c metas signers ix pid)
    (payerSize : (b0.tx.acct 1).data.size = portfolioLayout.totalSize.toNat)
    (policy : CpiPolicyAgave pid hCpi) (ne22 : pid ≠ splToken2022ProgId)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (run : handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    MemStackOr b0.tx.sPre post (fun x => inSpan (AccountView.ownerPtr (b0.tx.slotPtr 3)) 213 x ∨
      inSpan b0.dexData Dex.size x) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, unpack, run⟩ := bind_pureM_ok
    (PureM.bind (PureM.parseStrict6 _ _) fun _ => PureM.pure _) run
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    Lifecycle.InitDexAccs.unpack_sound b0.tx.hB (TypedSimpleWire.initDex_unpack_default unpack)
  have nd := b.allNonDup
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨_, run⟩ := bind_checkSigner_ok run
  obtain ⟨_, run⟩ := bind_checkWritable_ok run
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨⟨⟩, _, fresh, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, _, old, hOld, _, size, _, hv⟩ := freshChecked b.tx (nd 0) (by decide) fresh
  obtain ⟨⟨⟩, _, checked, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨tokId, rfl⟩ := (TypedVaultSpecs.kernel_checkToken_iff ..).mp checked
  obtain ⟨⟨⟩, _, checked, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨sysId, rfl⟩ := (checkSystemProgWithErr_ok_iff _ PErr.invalidSysProg _ _).mp checked
  svm_peel_body run
  obtain ⟨⟨⟩, _, mintCheck, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, _⟩ := Token2022Specs.requireCollateralMint_sound mintCheck
  obtain ⟨_, _, lam, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := (rawLoadU64_ok_iff (b.tx.slotPtr 3 + ABI.accLamportsOffset) _ _ _).mp lam
  obtain ⟨top, topup, run⟩ := KernelSpecs.do_if_jp_ok run
  have noTopup : top = b.tx.sPreCpi hCpi := by
    split at topup
    · have empty := open_system_source_empty b policy sysId topup
      have sameSize : (b.tx.acct 1).data.size = portfolioLayout.totalSize.toNat := payerSize
      rw [empty] at sameSize
      contradiction
    · exact ((pure_ok_iff ..).mp topup).2
  obtain ⟨⟨⟩, s2, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s3, assign, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s4, init, run⟩ := (bind_ok_iff ..).mp run
  have frame := open_init_cpis_frame b policy (.inr ⟨ne22, guard⟩) tokId sysId noTopup alloc assign init
  have fit : Dex.size.toNat ≤ (b.tx.acct 0).data.size := by
    have account : b.tx.acct 0 = old := AgaveAuto.acctOrEmpty_eq_of_lookup hOld
    rw [account, size]
    exact Nat.le_refl _
  have tail := (genesisRecord hv (b.tx.keyPtr_spanValid (nd 2)) (b.tx.keyPtr_spanValid (nd 3))
    (dataKeyDisj b.tx (by decide : (2 : Fin 6) ≠ 0) (nd 0) (nd 2) fit)
    (dataKeyDisj b.tx (by decide : (3 : Fin 6) ≠ 0) (nd 0) (nd 3) fit) run).2
  exact frame.trans tail

private theorem open_vault_prefix {c metas signers ix pid hCpi} {α : Type}
    {f : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView ×
      LeanSVM.ByteSlice × Ptr → SolanaM α} {r : α} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : (Input.parseStrict7 ACC_MEM_LO PErr.aliasedAccounts >>= f)
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok r t) :
    ∃ b : TxSlotBundle c metas signers ix pid 7, (∀ i, b.nonDup i = true) ∧
      f (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩, b.progIdPtr) (b.sPreCpi hCpi) = .ok r t := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix pid hCpi) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) := bounds.valid_input_withCpi pid hCpi
  svm_peel_prefix run with valid
  have count : 7 ≤ metas.length := by simpa only [txAccSpecs_length] using h_count
  have nd (i : Fin 7) :
      ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸ Nat.lt_of_lt_of_le i.isLt count)).isDup =
        false := by
    apply nonDup_of_marker_on_validInput valid
    obtain ⟨(_ | _ | _ | _ | _ | _ | _ | j), hj⟩ := i
    all_goals first | assumption | omega
  exact ⟨mkStrictBundle bounds count nd, fun _ => rfl, run⟩

private theorem open_other_writeU64 {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {i j : Fin n}
    (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (ne : j ≠ i)
    (off : UInt64) (fit : off.toNat + 8 ≤ 10240) (s : SvmState) (v : UInt64) {x : Ptr}
    (inside : inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x) :
    (s.writeU64 (AccountView.dataPtr (b.slotPtr i.val) + off) v).mem x = s.mem x := by
  have full := open_full_span_sub_slot b ndj inside
  have info := b.slot_info ndi
  have dataOff : (AccountView.dataPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (FrameAuto.header_end_lt ndi)
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have offEq : (AccountView.dataPtr (b.slotPtr i.val) + off).toNat = (b.slotPtr i.val).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by
      have := info.2.1
      omega), dataOff]
  apply mem_writeU64_outside_span _ _ x _ (by
    have := info.2.1
    omega)
  intro hit
  have sep := TxCommitFrame.slotDisjoint ne ndj ndi
  unfold TxCommitFrame.SlotDisjoint at sep
  unfold inSpan at hit
  unfold inSpanNat at full
  rw [offEq] at hit
  have eight : (8 : UInt64).toNat = 8 := rfl
  omega

private theorem open_vault_dirty_wspan {c metas signers ix pid}
    (b : TxSlotBundle c metas signers ix pid 7) {i : Fin 7} (nd : b.nonDup i = true)
    (member : i.val ∈ [0, 1]) (off : UInt64) (fit : off.toNat + 8 ≤ 10240) {x : Ptr}
    (hit : SymExec.WSpan (AccountView.dataPtr (b.slotPtr i.val) + off) 8 x) :
    TxCommitFrame.dirtyData b [0, 1] x := by
  have info := b.slot_info nd
  have dataOff : (AccountView.dataPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (FrameAuto.header_end_lt nd)
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have offEq : (AccountView.dataPtr (b.slotPtr i.val) + off).toNat =
      (b.slotPtr i.val).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by
      have := info.2.1
      omega), dataOff]
  have hit := (SymExec.WSpan.iff_inSpanNat (by
    have := info.2.1
    omega)).mp hit
  refine ⟨i, by simpa using member, nd, ?_⟩
  change inSpanNat (AccountView.dataPtr (b.slotPtr i.val)) _ x
  unfold inSpanNat at hit ⊢
  rw [offEq] at hit
  rw [dataOff]
  omega

private theorem open_vault_write_frame {c metas signers ix pid}
    (b : TxSlotBundle c metas signers ix pid 7) {i : Fin 7} (nd : b.nonDup i = true)
    (member : i.val ∈ [0, 1]) (off : UInt64) (fit : off.toNat + 8 ≤ 10240)
    (s : SvmState) (v : UInt64) : MemStackOr s
      (s.writeU64 (AccountView.dataPtr (b.slotPtr i.val) + off) v) (TxCommitFrame.dirtyData b [0, 1]) := by
  intro x outside
  have info := b.slot_info nd
  have dataOff : (AccountView.dataPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (FrameAuto.header_end_lt nd)
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have offEq : (AccountView.dataPtr (b.slotPtr i.val) + off).toNat =
      (b.slotPtr i.val).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by
      have := info.2.1
      omega), dataOff]
  have bound : (AccountView.dataPtr (b.slotPtr i.val) + off).toNat + 8 ≤ 2 ^ 64 := by
    have := info.2.1
    omega
  apply mem_writeU64_outside_span _ _ x _ bound
  intro hit
  apply outside (.inr (open_vault_dirty_wspan b nd member off fit ?_))
  exact (SymExec.WSpan.iff_inSpanNat bound).mpr hit

private theorem open_vault_data_keep {c metas signers ix pid s t}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    (frame : MemStackOr s t (TxCommitFrame.dirtyData b [0, 1]))
    (j : Fin 7) (j0 : j ≠ 0) (j1 : j ≠ 1) : ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = s.mem x := by
  intro x inside
  have full := open_full_span_sub_slot b (nd j) inside
  apply frame x
  rintro (stack | ⟨i, member, ndi, hit⟩)
  · have low := (b.slot_info (nd j)).1
    have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    exact (Nat.not_lt_of_ge (Nat.le_trans low full.1)) (Nat.lt_of_lt_of_le stack (Nat.le_of_lt this))
  · have ne : j ≠ i := by
      simp only [List.map_cons, List.map_nil, Fin.val_zero, Fin.val_one,
        List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with hi | hi
      · exact fun eq => j0 (Fin.ext ((congrArg Fin.val eq).trans hi))
      · exact fun eq => j1 (Fin.ext ((congrArg Fin.val eq).trans hi))
    have dataOff : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
      dataPtr_toNat_of_lt (FrameAuto.header_end_lt ndi)
    rcases TxCommitFrame.slotDisjoint ne (nd j) ndi with left | right
    all_goals
      unfold inSpanNat at full hit
      rw [dataOff] at hit
      omega

private theorem open_vault_signed_finish {c metas signers ix pid hCpi s t}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    {src mint dst auth : Fin 7} {amount : UInt64} {dec bump : UInt8}
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (token : b.key 6 = splToken2022ProgId)
    (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b [0, 1]))
    (hand : s.cpiHandler = hCpi) (room : StackRoom s 449)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) bump s = .ok () t) :
    ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → (b.acct j).owner ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = b.sPre.mem x := by
  have hdr i := b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  have key22 : accKey s (b.slotPtr 6) = splToken2022ProgId := (hdr 6).1.trans token
  have keep := tok22_transferSigned_preserves_non22_slot b nd pre guard hand room.1 room.2 key22 run
  intro j j0 j1 owner x inside
  have own : accOwner s (b.slotPtr j.val) ≠ splToken2022ProgId := (hdr j).2.1 ▸ owner
  exact (keep j own x inside).trans (open_vault_data_keep b nd pre j j0 j1 x inside)

private theorem open_write_fields {s t : SvmState} {ptr : Ptr} {v : UInt64}
    (same : t = s.writeU64 ptr v) : t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp := by
  cases same
  exact ⟨rfl, rfl⟩

private theorem open_signed_sub3_keep {c metas signers ix pid hCpi t amount}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    (off1 off0 : UInt64) (fit1 : off1.toNat + 8 ≤ 10240) (fit0 : off0.toNat + 8 ≤ 10240)
    (src mint dst auth : Fin 7)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (token : b.key 6 = splToken2022ProgId)
    (run : (do
      let _ ← subU64At (b.dataPtr 1) off1 amount
      let _ ← subU64At (b.dataPtr 0) off0 amount
      let _ ← subU64At (b.dataPtr 0) Dex.vaultBalanceOff amount
      let dec ← Dex.get_decimals (b.dataPtr 0)
      let bump ← Dex.get_vaultBump (b.dataPtr 0)
      CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
        (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec TAG_DEX_VAULT
        (AccountView.keyPtr (b.slotPtr 0)) bump) (b.sPreCpi hCpi) = .ok () t) :
    ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → (b.acct j).owner ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = b.sPre.mem x := by
  svm_peel_body run
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi
    (k := 449) (by decide)
  have f1 : MemStackOr (b.sPreCpi hCpi) st (TxCommitFrame.dirtyData b [0, 1]) := by
    rw [hsub_1]
    exact open_vault_write_frame b (nd 1) (by simp) off1 fit1 _ _
  have f2 : MemStackOr st st_1 (TxCommitFrame.dirtyData b [0, 1]) := by
    rw [hsub_3]
    exact open_vault_write_frame b (nd 0) (by simp) off0 fit0 _ _
  have f3 : MemStackOr st_1 st_2 (TxCommitFrame.dirtyData b [0, 1]) := by
    rw [hsub_5]
    exact open_vault_write_frame b (nd 0) (by simp) Dex.vaultBalanceOff (by decide) _ _
  have pre : MemStackOr b.sPre st_2 (TxCommitFrame.dirtyData b [0, 1]) := f1.trans_same (f2.trans_same f3)
  have fields1 := open_write_fields hsub_1
  have fields2 := open_write_fields hsub_3
  have fields3 := open_write_fields hsub_5
  have hand : st_2.cpiHandler = hCpi := fields3.1.trans (fields2.1.trans fields1.1)
  have stackSame := fields3.2.trans (fields2.2.trans fields1.2)
  have afterRoom : StackRoom st_2 449 := by
    change 449 ≤ st_2.stackSp.toNat ∧ st_2.stackSp.toNat ≤ STACK_MEM_HI.toNat
    rw [stackSame]
    exact room
  exact open_vault_signed_finish b nd (src := src) (mint := mint) (dst := dst) (auth := auth)
    guard token pre hand afterRoom run

private def open_run_input {α : Type} {f : SolanaM α} {s t : SvmState} {a : α}
    (_run : f s = .ok a t) : SvmState := s

private theorem open_withdraw_fresh {c metas signers ix pid hCpi} {post : SvmState}
    (b : TxSlotBundle c metas signers ix pid 7) {tail : SolanaM Unit} {start count : Ptr}
    (vp : SpanValid (b.dataPtr 1) portfolioLayout.totalSize)
    (run : (do
      let slot ← Percolator.Core.Kernels.getClockSlot
      let ctx ← stackAlloc FreshCtx.size
      FreshCtx.set_progId ctx b.progIdPtr
      FreshCtx.set_mktArr ctx 0
      FreshCtx.set_nArr ctx 0
      FreshCtx.set_trailStart ctx start
      FreshCtx.set_trailCnt ctx count
      checkAllLegsFreshLoop (b.dataPtr 1) ctx slot 0 true
      tail) (b.sPreCpi hCpi) = .ok () post) :
    ∃ fresh, MemStackOr b.sPre fresh (fun _ => False) ∧ fresh.cpiHandler = hCpi ∧
      StackRoom fresh 449 ∧ tail fresh = .ok () post := by
  obtain ⟨slot, clk, clock, run⟩ := (bind_ok_iff ..).mp run
  have standard := (kernel_getClock_iff ..).mp clock
  obtain ⟨_, clockSp, clockHand, _, _⟩ := getClockSlot_full rfl standard
  subst slot
  obtain ⟨ctx, _, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨ctxEq, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  obtain rfl : ctx = STACK_MEM_HI - 80 := by
    rw [ctxEq, clockSp]
    rfl
  iterate 5 svm_peel run
  obtain ⟨_, fresh, loop, next⟩ := (bind_ok_iff ..).mp run
  let input := open_run_input loop
  have room : StackRoom input 769 := by
    change 769 ≤ (STACK_MEM_HI - 80).toNat ∧ (STACK_MEM_HI - 80).toNat ≤ STACK_MEM_HI.toNat
    exact ⟨by decide, by decide⟩
  have frame := (TypedTradeAndLiqSpecs.freshLoop_frame (portfolioLayout.frame_of_spanValid vp)
    _ _ 0 true (room.mono (by decide)) loop).1
  have metadata := (TypedLiqMeta.mp_cafl (b.dataPtr 1) (STACK_MEM_HI - 80)
    (b.sPreCpi hCpi).slot true _ 0 rfl).cpiHandler loop
  have setup : MemStackOr clk input (fun _ => False) := by
    intro x outside
    have above : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_gt fun bad => outside (.inl bad)
    have keep (st : SvmState) (off v : Ptr)
        (bound : (STACK_MEM_HI - 80 + off).toNat + 8 ≤ STACK_MEM_HI.toNat) :=
      WireAuto.CpiBufAuto.stackOnly_preserves_accMem
        (WireAuto.CpiBufAuto.stackOnly_writeU64 (s := st) v bound) above
    dsimp only [input, open_run_input]
    simp (disch := decide) only [keep]
  have initial := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi
    (k := 41) (by decide)
  refine ⟨fresh, ((TypedTradeWire1.o13_clock initial clock).1.trans_same setup).trans_same
    (frame.toSymFrame.to_memStackOr room.2), ?_, ?_, next⟩
  · exact metadata.trans clockHand
  · exact frame.stack.room_after (need := 449) room


private def OpenVaultSlotKeep {c metas signers ix pid} (b : TxSlotBundle c metas signers ix pid 7)
    (t : SvmState) : Prop :=
  (∀ i : Fin 7, ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸
    Nat.lt_of_lt_of_le i.isLt b.hLen)).isDup = false) ∧
  ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → (b.acct j).owner ≠ splToken2022ProgId → ∀ x,
    inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = b.sPre.mem x

private theorem open_commit_preserved_slot {c metas signers ix pid n post before}
    (b : TxSlotBundle c metas signers ix pid n) (j : Fin n)
    (nd : ((txAccSpecs c metas signers)[j.val]'(txAccSpecs_length .. ▸
      Nat.lt_of_lt_of_le j.isLt b.hLen)).isDup = false)
    (lookup : c.accts (b.key j) = some before)
    (keep : ∀ x, inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x →
      post.mem x = b.sPre.mem x) : (commitTx c metas signers post).accts (b.key j) = some before := by
  apply commitTx_acct_unchanged_of_mem_agree c metas signers ix pid post (b.key j) before b.hB lookup
  intro k hk key ndk _ x hx
  have index : j.val = k := txAccSpecs_nonDup_unique c metas signers
    (Nat.lt_of_lt_of_le j.isLt b.hLen) hk nd ndk key.symm
  subst k
  have original : b.acct j = before := AgaveAuto.acctOrEmpty_eq_of_lookup lookup
  apply keep x
  change inSpanNat (b.slotPtr j.val + 40) (48 + before.data.size) x at hx
  simpa only [original] using hx

open Percolator.Core.VaultOps in
private theorem open_depositInsurance_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (token : b0.key 6 = splToken2022ProgId)
    (run : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleDepositInsurance at run
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  obtain ⟨b, nd, run⟩ := open_vault_prefix b0.hB run
  refine ⟨fun i => b.hNonDup i (nd i), ?_⟩
  dsimp only at run
  svm_peel_body run
  obtain ⟨_, checkedPost, checked, run⟩ := (bind_ok_iff ..).mp run
  have pureCheck := open_vault_check_pure (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
  rw [pureCheck _ _ _ checked] at run
  svm_peel_body run
  obtain ⟨_, transferred, transfer, run⟩ := (bind_ok_iff ..).mp run
  have key22 : accKey (b.sPreCpi hCpi) (b.slotPtr 6) = splToken2022ProgId :=
    (TypedToken2022Vault.keyAt b 6 (nd 6)).trans token
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi
    (k := 376) (by decide)
  have keep := tok22_transfer_preserves_non22_slot b nd (src := 3) (mint := 4) (dst := 5) (auth := 2)
    (s0 := b.sPreCpi hCpi) (dirty := []) (fun _ _ => rfl) guard rfl room.1 room.2 key22 transfer
  svm_symexec run
  intro j j0 j1 owner x inside
  have own : accOwner (b.sPreCpi hCpi) (b.slotPtr j.val) ≠ splToken2022ProgId := by
    rw [accOwner, b.sPreCpi_readPubkey hCpi _, (b.slot_info (nd j)).2.2.2.2.1]
    exact owner
  have tail : t.mem x = transferred.mem x := by
    calc
      t.mem x = transferred₂.mem x := by
        rw [htransferred₃]
        exact open_other_writeU64 b (nd 0) (nd j) j0 Dex.vaultBalanceOff (by decide) _ _ inside
      _ = transferred₁.mem x := by
        rw [htransferred₂]
        exact open_other_writeU64 b (nd 0) (nd j) j0 Dex.totalInsuranceOff (by decide) _ _ inside
      _ = transferred.mem x := by
        rw [htransferred₁]
        exact open_other_writeU64 b (nd 1) (nd j) j1 Market.insuranceOff (by decide) _ _ inside
  exact tail.trans (keep j own x inside)

open Percolator.Core.VaultOps in
private theorem open_depositBuffer_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (token : b0.key 6 = splToken2022ProgId)
    (run : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleDepositBuffer at run
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  obtain ⟨b, nd, run⟩ := open_vault_prefix b0.hB run
  refine ⟨fun i => b.hNonDup i (nd i), ?_⟩
  dsimp only at run
  svm_peel_body run
  obtain ⟨_, checkedPost, checked, run⟩ := (bind_ok_iff ..).mp run
  have pureCheck := open_vault_check_pure (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
  rw [pureCheck _ _ _ checked] at run
  svm_peel_body run
  obtain ⟨_, transferred, transfer, run⟩ := (bind_ok_iff ..).mp run
  have key22 : accKey (b.sPreCpi hCpi) (b.slotPtr 6) = splToken2022ProgId :=
    (TypedToken2022Vault.keyAt b 6 (nd 6)).trans token
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi
    (k := 376) (by decide)
  have keep := tok22_transfer_preserves_non22_slot b nd (src := 3) (mint := 4) (dst := 5) (auth := 2)
    (s0 := b.sPreCpi hCpi) (dirty := []) (fun _ _ => rfl) guard rfl room.1 room.2 key22 transfer
  svm_symexec run
  intro j j0 j1 owner x inside
  have own : accOwner (b.sPreCpi hCpi) (b.slotPtr j.val) ≠ splToken2022ProgId := by
    rw [accOwner, b.sPreCpi_readPubkey hCpi _, (b.slot_info (nd j)).2.2.2.2.1]
    exact owner
  have tail : t.mem x = transferred.mem x := by
    calc
      t.mem x = transferred₂.mem x := by
        rw [htransferred₃]
        exact open_other_writeU64 b (nd 0) (nd j) j0 Dex.vaultBalanceOff (by decide) _ _ inside
      _ = transferred₁.mem x := by
        rw [htransferred₂]
        exact open_other_writeU64 b (nd 0) (nd j) j0 Dex.totalBufferOff (by decide) _ _ inside
      _ = transferred.mem x := by
        rw [htransferred₁]
        exact open_other_writeU64 b (nd 1) (nd j) j1 Market.bufferOff (by decide) _ _ inside
  exact tail.trans (keep j own x inside)

open Percolator.Core.VaultOps in
private theorem open_depositCollateral_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (token : b0.key 6 = splToken2022ProgId)
    (run : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleDepositCollateral at run
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  obtain ⟨b, nd, run⟩ := open_vault_prefix b0.hB run
  refine ⟨fun i => b.hNonDup i (nd i), ?_⟩
  dsimp only at run
  svm_peel_body run
  obtain ⟨_, checkedPost, checked, run⟩ := (bind_ok_iff ..).mp run
  have pureCheck := open_vault_check_pure (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
  rw [pureCheck _ _ _ checked] at run
  svm_peel_body run
  obtain ⟨_, transferred, transfer, run⟩ := (bind_ok_iff ..).mp run
  have key22 : accKey (b.sPreCpi hCpi) (b.slotPtr 6) = splToken2022ProgId :=
    (TypedToken2022Vault.keyAt b 6 (nd 6)).trans token
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi
    (k := 376) (by decide)
  have keep := tok22_transfer_preserves_non22_slot b nd (src := 3) (mint := 4) (dst := 5) (auth := 2)
    (s0 := b.sPreCpi hCpi) (dirty := []) (fun _ _ => rfl) guard rfl room.1 room.2 key22 transfer
  svm_symexec run
  intro j j0 j1 owner x inside
  have own : accOwner (b.sPreCpi hCpi) (b.slotPtr j.val) ≠ splToken2022ProgId := by
    rw [accOwner, b.sPreCpi_readPubkey hCpi _, (b.slot_info (nd j)).2.2.2.2.1]
    exact owner
  have tail : t.mem x = transferred.mem x := by
    calc
      t.mem x = transferred₂.mem x := by
        rw [htransferred₃]
        exact open_other_writeU64 b (nd 1) (nd j) j1 PflOff.capital (by decide) _ _ inside
      _ = transferred₁.mem x := by
        rw [htransferred₂]
        exact open_other_writeU64 b (nd 0) (nd j) j0 Dex.totalCapitalOff (by decide) _ _ inside
      _ = transferred.mem x := by
        rw [htransferred₁]
        exact open_other_writeU64 b (nd 0) (nd j) j0 Dex.vaultBalanceOff (by decide) _ _ inside
  exact tail.trans (keep j own x inside)

open Percolator.Core.VaultOps in
private theorem open_withdrawInsurance_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (token : b0.key 6 = splToken2022ProgId)
    (run : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleWithdrawInsurance at run
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  obtain ⟨b, nd, run⟩ := open_vault_prefix b0.hB run
  refine ⟨fun i => b.hNonDup i (nd i), ?_⟩
  dsimp only at run
  svm_peel_body run
  obtain ⟨_, zeroPost, zeroCheck, run⟩ := (bind_ok_iff ..).mp run
  rw [open_pubkeyIsZero_pure _ _ _ _ zeroCheck] at run
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  obtain ⟨_, checkedPost, checked, run⟩ := (bind_ok_iff ..).mp run
  have pureCheck := open_vault_check_pure (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
  rw [pureCheck _ _ _ checked] at run
  svm_symexec run 5
  exact open_signed_sub3_keep b nd Market.insuranceOff Dex.totalInsuranceOff (by decide) (by decide)
    5 4 3 5 guard token run

open Percolator.Core.VaultOps in
private theorem open_withdrawBuffer_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (token : b0.key 6 = splToken2022ProgId)
    (run : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleWithdrawBuffer at run
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  obtain ⟨b, nd, run⟩ := open_vault_prefix b0.hB run
  refine ⟨fun i => b.hNonDup i (nd i), ?_⟩
  dsimp only at run
  svm_peel_body run
  obtain ⟨_, zeroPost, zeroCheck, run⟩ := (bind_ok_iff ..).mp run
  rw [open_pubkeyIsZero_pure _ _ _ _ zeroCheck] at run
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  obtain ⟨_, checkedPost, checked, run⟩ := (bind_ok_iff ..).mp run
  have pureCheck := open_vault_check_pure (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
  rw [pureCheck _ _ _ checked] at run
  svm_symexec run 5
  exact open_signed_sub3_keep b nd Market.bufferOff Dex.totalBufferOff (by decide) (by decide)
    5 4 3 5 guard token run

open Percolator.Core.VaultOps in
private theorem open_claimReward_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (token : b0.key 6 = splToken2022ProgId)
    (run : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleClaimReward at run
  simp only [RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  obtain ⟨b, nd, run⟩ := open_vault_prefix b0.hB run
  refine ⟨fun i => b.hNonDup i (nd i), ?_⟩
  dsimp only at run
  svm_peel_body run
  obtain ⟨_, checkedPost, checked, run⟩ := (bind_ok_iff ..).mp run
  have pureCheck := open_vault_check_pure (b.dataPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 6)
  rw [pureCheck _ _ _ checked] at run
  svm_peel_body run
  obtain ⟨_, zeroPost, zeroCheck, run⟩ := (bind_ok_iff ..).mp run
  rw [open_pubkeyIsZero_pure _ _ _ _ zeroCheck] at run
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  svm_symexec run 3
  exact open_signed_sub3_keep b nd Market.rewardAccruedOff Dex.totalRewardsOff (by decide) (by decide)
    4 3 5 4 guard token run

open Percolator.Core.VaultOps in
private theorem open_withdrawCollateral_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (pre : PreGen (svm_codec PortfolioHeader) b0 portfolioLayout.totalSize MAGIC_PORTFOLIO)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (token : b0.key 6 = splToken2022ProgId)
    (run : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleWithdrawCollateral at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, parse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := serializeTxWithCpi c metas signers ix pid hCpi)
      (progId := pid) b0.hB rfl parse
  refine ⟨fun i => b.hNonDup i (nd i), ?_⟩
  dsimp only at run
  svm_peel_body run
  obtain ⟨_, checkedPost, checked, run⟩ := (bind_ok_iff ..).mp run
  rw [open_vault_check_pure (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) _ _ _ checked] at run
  svm_peel_body run
  have vp : SpanValid (b.dataPtr 1) portfolioLayout.totalSize := by
    have span := (b.slot_spanValid (nd 1)).1
    have size : (b.acct 1).data.size = portfolioLayout.totalSize.toNat := pre.stSize
    rw [size] at span
    exact span
  obtain ⟨fresh, prep, hand, room, run⟩ := open_withdraw_fresh b vp run
  svm_peel_body run
  have writes : MemStackOr fresh st_2 (TxCommitFrame.dirtyData b [0, 1]) :=
    hmem.weaken fun _ hit => hit.elim
      (fun h => h.elim
        (open_vault_dirty_wspan b (nd 1) (by simp) PortfolioHeader.capitalOff (by decide))
        (open_vault_dirty_wspan b (nd 0) (by simp) Dex.totalCapitalOff (by decide)))
      (open_vault_dirty_wspan b (nd 0) (by simp) Dex.vaultBalanceOff (by decide))
  have allPre := (prep.weaken (fun _ bad => bad.elim)).trans_same writes
  have fields1 := open_write_fields hst
  have fields2 := open_write_fields hsub_3
  have fields3 := open_write_fields hsub_5
  have afterHand := fields3.1.trans (fields2.1.trans (fields1.1.trans hand))
  exact open_vault_signed_finish b nd (src := 5) (mint := 4) (dst := 3) (auth := 5)
    guard token allPre afterHand hroom run


open TypedSimpleSpecs AgaveAuto TxCommitFrame TypedSimpleWire in
/-- Direct open-portfolio classification for all eight simple and all seven vault operations. -/
theorem open_simple_and_vault_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {sPost : SvmState} {hCpi : VerifyCpiHandler} {o : LiveOp}
    (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher, .depositCollateral, .withdrawCollateral,
      .depositInsurance, .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer])
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pflKey)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ before after, c.accts pflKey = some before ∧
      (commitTx c metas signers sPost).accts pflKey = some after ∧ OpenPortfolioRuleDelta before after := by
  have sized {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n) (i : Fin n)
      (h : OpenPortfolioAt w.progId w.dexKey ownerKey c pflKey)
      (sz : (b.acct i).data.size ≠ portfolioLayout.totalSize.toNat) : pflKey ≠ b.key i := by
    obtain ⟨a, ha, live, _⟩ := h
    intro eq
    have read : b.acct i = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, ha]
    exact sz (read ▸ live.2.1)

  have stutter {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
      {dirty : List (Fin n)} {t : SvmState}
      (frame : MemStackOr b.sPre t (b.inDirtySlots (dirty.map Fin.val)))
      (clean : ∀ i ∈ dirty, pflKey ≠ b.key i) :
      ∃ before after, c.accts pflKey = some before ∧
        (commitTx c metas signers t).accts pflKey = some after ∧ OpenPortfolioRuleDelta before after := by
    obtain ⟨before, lookup, _⟩ := hOpen
    refine ⟨before, before, lookup, open_commit_stutter b ?_ clean lookup, .stutter rfl⟩
    intro x above outside
    exact frame x (fun hit => hit.elim (fun h => by
      have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      omega) outside)

  have span_dirty {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
      (i : Fin n) (nd : b.nonDup i = true) {a : ChainAcct} {sz : UInt64} {dirty : List (Fin n)}
      (member : i ∈ dirty) (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat)
      {x : Ptr} (hit : inSpan (b.dataPtr i.val) sz x) : b.inDirtySlots (dirty.map Fin.val) x :=
    b.inDirtyDataSlots_sub_inDirtySlots (in_slot_dirty nd (List.mem_map_of_mem member) ha hs hit)

  have lam_dirty {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
      (i : Fin n) (nd : b.nonDup i = true) {dirty : List (Fin n)} (member : i ∈ dirty)
      {x : Ptr} (hit : inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) :
      b.inDirtySlots (dirty.map Fin.val) x := by
    refine ⟨i, List.mem_map_of_mem member, nd, ?_⟩
    exact slot_contains_span (FrameAuto.slot_subspan nd (by
      simp [FrameAuto.slotSize, ABI.accLamportsOffset, ABI.maxPermittedDataIncrease])) hit

  have vault_others {α : Type} {codec : TypedStructCodec α}
      {b : TxSlotBundle c metas signers ix w.progId 7} {sz magic src dst mint amount du su}
      (h : OpenPortfolioAt w.progId w.dexKey ownerKey c pflKey)
      (pre : PreGen codec b sz magic) (post : PostGen codec b src dst mint amount du su hCpi sPost)
      (keep22 : b.key 6 = splToken2022ProgId → OpenVaultSlotKeep b sPost)
      (ne : pflKey ≠ b.key 1) :
      ∃ before after, c.accts pflKey = some before ∧
        (commitTx c metas signers sPost).accts pflKey = some after ∧ OpenPortfolioRuleDelta before after := by
    have other (hs : pflKey ≠ b.key src) (hd : pflKey ≠ b.key dst) :
        ∃ before after, c.accts pflKey = some before ∧
          (commitTx c metas signers sPost).accts pflKey = some after ∧
            OpenPortfolioRuleDelta before after := by
      obtain ⟨before, lookup, _⟩ := id h
      refine ⟨before, before, lookup, open_commit_stutter b (dirty := [0, 1, src, dst])
        ?_ ?_ lookup, .stutter rfl⟩
      · intro x above outside
        apply post.frameSlots x above
        intro hit
        apply outside
        rcases hit with hit | ⟨i, member, nd, inside⟩
        · obtain ⟨i, member, nd, inside⟩ := b.inDirtyDataSlots_sub_inDirtySlots hit
          exact ⟨i, by simpa using List.mem_append_left [src.val, dst.val] member, nd, inside⟩
        · exact ⟨i, by simpa using List.mem_append_right [0, 1] member, nd, inside⟩
      · intro i member
        rcases (by simpa using member : i = 0 ∨ i = 1 ∨ i = src ∨ i = dst) with rfl | rfl | rfl | rfl
        · exact sized b 0 h (pre.dexSize ▸ by decide)
        · exact ne
        · exact hs
        · exact hd
    rcases post.tokProg with hTok1 | hTok22
    · let spl := post.spl hTok1
      exact other (sized b src h (spl.srcSize ▸ by decide))
        (sized b dst h (spl.dstSize ▸ by decide))
    · have target (j : Fin 7) (same : pflKey = b.key j) :
          ∃ before after, c.accts pflKey = some before ∧
            (commitTx c metas signers sPost).accts pflKey = some after ∧
              OpenPortfolioRuleDelta before after := by
        obtain ⟨before, lookup, live, _⟩ := id h
        have read : b.acct j = before := by
          simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← same, lookup]
        have owner : (b.acct j).owner ≠ splToken2022ProgId := by
          rw [read, live.1]
          exact w.hProgNe2022
        have j0 : j ≠ 0 := by
          intro eq
          exact sized b 0 h (pre.dexSize ▸ by decide) (same.trans (congrArg b.key eq))
        have j1 : j ≠ 1 := fun eq => ne (same.trans (congrArg b.key eq))
        refine ⟨before, before, lookup, ?_, .stutter rfl⟩
        rw [same]
        exact open_commit_preserved_slot b j ((keep22 hTok22).1 j) (same ▸ lookup)
          ((keep22 hTok22).2 j j0 j1 owner)
      by_cases hs : pflKey = b.key src
      · exact target src hs
      · by_cases hd : pflKey = b.key dst
        · exact target dst hd
        · exact other hs hd

  have simple {o : LiveOp}
      (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
        .resolveMarket, .closeAccount, .setPortfolioMatcher])
      (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
      ∃ before after, c.accts pflKey = some before ∧
      (commitTx c metas signers sPost).accts pflKey = some after ∧ OpenPortfolioRuleDelta before after := by
    by_cases init : o = .initDex
    · subst o
      obtain ⟨b, _, _, _, old, mid, hd, sd, _, _, _, vsz, _, mem, _, tail⟩ :=
        initDex_effect hB hPol (Or.inr ⟨w.hProgNe2022, h22⟩) (fun h => initDex_unpack_default h) hRun
      have inside : FrameAuto.WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
        FrameAuto.slot_subspan (b.allNonDup 3)
          (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
      by_cases payer : pflKey = b.tx.key 1
      · have payerSize : (b.tx.acct 1).data.size = portfolioLayout.totalSize.toNat := by
          obtain ⟨before, lookup, live, _⟩ := hOpen
          have read : b.tx.acct 1 = before := by
            simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← payer, lookup]
          exact read ▸ live.2.1
        have narrow := open_initDex_payer_stutter b payerSize hPol w.hProgNe2022 h22 hRun
        apply stutter b.tx (dirty := [0, 3])
        · exact narrow.weaken fun _ hit => hit.elim
            (fun vault => ⟨3, by simp, b.allNonDup 3, slot_contains_span inside vault⟩)
            (span_dirty b.tx 0 (b.allNonDup 0) (by simp) hd sd)
        · intro i member
          rcases (by simpa using member : i = 0 ∨ i = 3) with rfl | rfl
          · exact sized b.tx 0 hOpen ((acct_eq b.tx hd) ▸ sd ▸ by decide)
          · exact sized b.tx 3 hOpen (vsz ▸ by decide)
      · apply stutter b.tx (dirty := [0, 1, 3])
        · apply (mem.trans tail).weaken
          intro x hit
          rcases hit with (lam | vault) | dex
          · exact lam_dirty b.tx 1 (b.allNonDup 1) (by simp) lam
          · exact ⟨3, by simp, b.allNonDup 3, slot_contains_span inside vault⟩
          · exact span_dirty b.tx 0 (b.allNonDup 0) (by simp) hd sd dex
        · intro i member
          rcases (by simpa using member : i = 0 ∨ i = 1 ∨ i = 3) with rfl | rfl | rfl
          · exact sized b.tx 0 hOpen ((acct_eq b.tx hd) ▸ sd ▸ by decide)
          · exact payer
          · exact sized b.tx 3 hOpen (vsz ▸ by decide)
    · obtain ⟨t, run, commit⟩ := simple_default_run (by simpa [List.mem_cons, init] using scope) hRun
      rw [← commit]
      cases o
      all_goals simp at scope
      all_goals try contradiction
      case initPortfolio =>
        obtain ⟨a, ha, live, _⟩ := hOpen
        obtain ⟨⟨b, _, _, others⟩, fresh⟩ := initPortfolio_effect hB run
        have ne : pflKey ≠ b.pflKey := by
          intro eq
          obtain ⟨old, hold, _, zero, _⟩ := fresh b
          rw [← eq, ha] at hold
          cases Option.some.inj hold
          exact (by decide : MAGIC_PORTFOLIO ≠ 0) (live.2.2.symm.trans zero)
        exact ⟨a, a, ha, (others pflKey ne (fun missing => by simp [ha] at missing)).trans ha, .stutter rfl⟩
      case setPortfolioMatcher =>
        obtain ⟨a, ha, _, _, owner⟩ := hOpen
        obtain ⟨⟨b, old, hold, own, signed, _, _, _, _, _, _, others⟩, _⟩ :=
          setPortfolioMatcher_effect hB run
        have ne : pflKey ≠ b.pflKey := by
          intro eq
          rw [← eq, ha] at hold
          cases Option.some.inj hold
          exact hNoSign ((owner.symm.trans own) ▸ signed)
        exact ⟨a, a, ha, (others pflKey ne (fun missing => by simp [ha] at missing)).trans ha, .stutter rfl⟩
      case createMarket =>
        obtain ⟨b, d, m, hd, hm, live, sz, _, _, _, mem, _⟩ := createMarket_effect hB run
        apply stutter b.tx (dirty := [0, 1])
        · exact mem.weaken fun _ hit => hit.elim
            (span_dirty b.tx 0 (b.allNonDup 0) (by simp) hd live.2.1)
            (span_dirty b.tx 1 (b.allNonDup 1) (by simp) hm sz)
        · intro i member
          rcases (by simpa using member : i = 0 ∨ i = 1) with rfl | rfl
          · exact sized b.tx 0 hOpen ((acct_eq b.tx hd) ▸ live.2.1 ▸ by decide)
          · exact sized b.tx 1 hOpen ((acct_eq b.tx hm) ▸ sz ▸ by decide)
      case updateOracle =>
        obtain ⟨b, a, ha, _⟩ := (oracle_effect hB run).1
        obtain ⟨_, sz, _, _, _, mem⟩ := (oracle_effect hB run).2 b a ha
        apply stutter b.tx (dirty := [0])
        · exact mem.weaken fun _ => span_dirty b.tx 0 (b.allNonDup 0) (by simp) ha sz
        · intro i member
          have eq : i = 0 := List.mem_singleton.mp member
          subst i
          exact sized b.tx 0 hOpen ((acct_eq b.tx ha) ▸ sz ▸ by decide)
      case startWindDown =>
        obtain ⟨b, _, _, _, _⟩ := (startWindDown_effect hB run).1
        apply stutter b.tx (dirty := [0])
        · exact ((startWindDown_effect hB run).2 b).weaken fun _ =>
            span_dirty b.tx 0 (b.allNonDup 0) (by simp) b.mkt_some b.mkt_size
        · intro i member
          have eq : i = 0 := List.mem_singleton.mp member
          subst i
          exact sized b.tx 0 hOpen ((acct_eq b.tx b.mkt_some) ▸ b.mkt_size ▸ by decide)
      case resolveMarket =>
        obtain ⟨b, d, m, mid, hd, hm, live, market, _, pf, mem, _, _, tail⟩ :=
          (resolveMarket_effect hB run).2
        have writes := (TypedTradeWire1.sweepResolvedDust_frame pf tail).weaken fun _ hit =>
          hit.imp (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
            (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide))
        apply stutter b.tx (dirty := [0, 1])
        · exact ((mem.weaken fun _ => Or.inr).trans_same writes).weaken fun _ hit => hit.elim
            (span_dirty b.tx 0 (b.allNonDup 0) (by simp) hd live.2.1)
            (span_dirty b.tx 1 (b.allNonDup 1) (by simp) hm market.2.1)
        · intro i member
          rcases (by simpa using member : i = 0 ∨ i = 1) with rfl | rfl
          · exact sized b.tx 0 hOpen ((acct_eq b.tx hd) ▸ live.2.1 ▸ by decide)
          · exact sized b.tx 1 hOpen ((acct_eq b.tx hm) ▸ market.2.1 ▸ by decide)
      case closeAccount =>
        obtain ⟨b, signed, ne, kind, wi, wj, _, sz, sizes, len, fits, tail⟩ := closeAccount_effect hB run
        have clean : pflKey ≠ b.accKey := by
          intro eq
          obtain ⟨a, ha, live, _, owner⟩ := hOpen
          simp only [Chain.acctOrEmpty, ← eq, ha] at kind
          rcases kind with ⟨_, own⟩ | ⟨magic, _⟩
          · exact hNoSign ((owner.symm.trans own) ▸ signed)
          · exact (by decide : MAGIC_PORTFOLIO ≠ MAGIC_MARKET) (live.2.2.symm.trans magic)
        obtain ⟨⟨_, dst, _, committed, _, amount⟩, mid, mem, lam, _⟩ :=
          closeTail b.tx b.acc_nonDup b.dest_canon_nonDup
            (fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)) wi wj len fits
            (sizes.elim (fun eq => eq ▸ by decide) (fun eq => eq ▸ by decide)) b.dest_canon_key tail
        by_cases dest : pflKey = b.destKey
        · obtain ⟨before, lookup, _⟩ := hOpen
          have avoidData : SlotsAvoid c metas signers (· ≠ pflKey) (b.tx.inDirtyDataSlots [0]) := by
            apply SlotsAvoid.of_dirtyDataSlots
            intro i member
            have eq : i = 0 := Fin.ext (List.mem_singleton.mp member)
            subst i
            exact clean.symm
          have avoid := avoidData.union
            ((lamports_avoid b.tx b.dest_canon_nonDup).union (lamports_avoid b.tx b.acc_nonDup))
          obtain ⟨after, found, owner, data, _⟩ :=
            (AgaveAuto.accountFrame_of_avoid hB rfl (mem.trans lam) avoid).present
              pflKey before (by simp) lookup
          have equal : after = dst := Option.some.inj (found.symm.trans (dest ▸ committed))
          have old : c.acctOrEmpty b.destKey = before := acctOrEmpty_eq_of_lookup (dest ▸ lookup)
          change dst.lamports.toNat =
            (c.acctOrEmpty b.accKey).lamports.toNat + (c.acctOrEmpty b.destKey).lamports.toNat at amount
          rw [← equal, old] at amount
          refine ⟨before, after, lookup, found, .lamportCreditOnly ⟨data, owner, ?_⟩⟩
          apply UInt64.le_iff_toNat_le.mpr
          omega
        · apply stutter b.tx (dirty := [0, b.destCanon])
          · apply (mem.trans lam).weaken
            intro x hit
            rcases hit with hit | hit
            · obtain ⟨i, member, nd, inside⟩ := hit
              have eq : i = 0 := Fin.ext (List.mem_singleton.mp member)
              subst i
              exact b.tx.inDirtyDataSlots_sub_inDirtySlots ⟨0, by simp, nd, inside⟩
            · exact hit.elim
                (lam_dirty b.tx b.destCanon b.dest_canon_nonDup (by simp))
                (lam_dirty b.tx 0 b.acc_nonDup (by simp))
          · intro i member
            rcases (by simpa using member : i = 0 ∨ i = b.destCanon) with rfl | rfl
            · exact clean
            · exact fun eq => dest (eq.trans b.dest_canon_key)


  by_cases hs : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher]
  · exact simple hs hRun
  · have scope : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
        .claimReward, .depositBuffer, .withdrawBuffer] := by
      have combined : o ∈
          [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
            .resolveMarket, .closeAccount, .setPortfolioMatcher] ++
          [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
            .claimReward, .depositBuffer, .withdrawBuffer] := scope
      exact (List.mem_append.mp combined).resolve_left hs
    have other {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su}
        (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
        (post : PostGen (svm_codec Market) b src dst mint amount du su hCpi sPost)
        (keep22 : b.key 6 = splToken2022ProgId → OpenVaultSlotKeep b sPost) :=
      vault_others hOpen pre post keep22 (sized b 1 hOpen (pre.stSize ▸ by decide))
    cases o
    all_goals simp at scope
    case depositInsurance =>
      obtain ⟨b, _, _, _, _, _, pre, post, _⟩ := handleDepositInsurance_gen_noWrap hB hPol w.hProgNe2022 hRun
      exact other pre post (fun token => open_depositInsurance_keep b h22 token hRun)
    case withdrawInsurance =>
      obtain ⟨b, _, _, _, _, _, _, _, _, pre, post⟩ := handleWithdrawInsurance_gen hB hPol w.hProgNe2022 hRun
      exact other pre post (fun token => open_withdrawInsurance_keep b h22 token hRun)
    case depositBuffer =>
      obtain ⟨b, _, _, _, _, _, pre, post⟩ := handleDepositBuffer_gen hB hPol w.hProgNe2022 hRun
      exact other pre post (fun token => open_depositBuffer_keep b h22 token hRun)
    case withdrawBuffer =>
      obtain ⟨b, _, _, _, _, _, _, _, _, pre, post⟩ := handleWithdrawBuffer_gen hB hPol w.hProgNe2022 hRun
      exact other pre post (fun token => open_withdrawBuffer_keep b h22 token hRun)
    case claimReward =>
      obtain ⟨b, _, _, _, _, _, _, _, _, pre, post, _⟩ := handleClaimReward_complete hB hPol w.hProgNe2022 hRun
      exact other pre post (fun token => open_claimReward_keep b h22 token hRun)
    case withdrawCollateral =>
      obtain ⟨b, auth, _, _, _, _, pre, post, _, _, own, _⟩ :=
        handleWithdrawCollateral_complete hB hPol w.hProgNe2022 hRun
      apply vault_others hOpen pre post.1 (fun token => open_withdrawCollateral_keep b pre h22 token hRun)
      intro eq
      obtain ⟨a, ha, _, _, owner⟩ := hOpen
      have read : b.acct 1 = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, ha]
      have own' : (pflOf a).owner = b.key 2 := read ▸ (congrArg PortfolioHeader.owner pre.stRead).trans own
      exact hNoSign ((owner.symm.trans own') ▸ auth.signer)
    case depositCollateral =>
      obtain ⟨b, _, positive, _, _, pre, post, legs, noWrap⟩ :=
        handleDepositCollateral_complete_noWrap hB hPol w.hProgNe2022 hRun
      by_cases eq : pflKey = b.key 1
      · obtain ⟨after, committed, owner, size, header⟩ := post.1.stateCommit
        obtain ⟨after', committed', sameLegs⟩ := legs
        have same : after = after' := Option.some.inj (committed.symm.trans committed')
        have credit : PositiveCollateralDelta (b.acct 1) after (byteArrayReadU64 ix 1) := by
          refine ⟨UInt64.lt_iff_toNat_lt.mp positive, owner, size, header, ?_, ?_⟩
          · change pflOf after = {pflOf (b.acct 1) with
              capital := (pflOf (b.acct 1)).capital + byteArrayReadU64 ix 1} at header
            rw [header]
            exact MathAuto.toNat_add_eq noWrap
          · intro j
            rw [same]
            exact sameLegs j j.isLt
        obtain ⟨before, lookup, _⟩ := hOpen
        have read : b.acct 1 = before := by
          simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, lookup]
        exact ⟨before, after, lookup, eq ▸ committed, .unsignedDeposit _ (read ▸ credit)⟩
      · exact vault_others hOpen pre post.1 (fun token => open_depositCollateral_keep b h22 token hRun) eq

section OpenSettlementDelta
open TypedTradeWire1 TypedTradeWire3 TypedKernelInvPfl AgaveAuto TxCommitFrame

private theorem openSettlementSyncOwner {d m p i cur : Ptr} {s t : SvmState} (pf : PFrame d m p)
      (hi : i.toNat < 8) (run : syncLegMargins m p i cur s = .ok () t)
      (room : StackRoom s 40) :
      (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 40 := by
    obtain ⟨_, _, _, _, ctx, _⟩ := syncLegMargins_spec pf hi cur s t rfl rfl rfl rfl room run
    refine ⟨?_, (syncLegMargins_frame pf hi run room).2⟩
    simpa only using congrArg PortfolioHeader.owner ctx.rh
private theorem openSettlementWinnerOwner {d m p i pp r : Ptr} {s t : SvmState} (pf : PFrame d m p)
      (hi : i.toNat < 8) (run : realizeWinnerPnl d m p pp s = .ok r t)
      (room : StackRoom s 8) :
      (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 8 := by
    refine ⟨?_, TypedCommitAndSplBridge.realizeWinnerPnl_stackStep d m p pp room run⟩
    rcases realizeWinnerPnl_spec (pf.leg hi) pp r s t rfl rfl rfl rfl room run with
      ⟨_, ctx⟩ | ⟨_, _, _, _, _, ctx, _, _, _, _, casesH⟩
    · exact congrArg PortfolioHeader.owner ctx.rh
    · rcases casesH with ⟨_, _, _, header⟩ | ⟨_, _, header⟩
      all_goals simpa only using congrArg PortfolioHeader.owner (ctx.rh.trans header)
private theorem openSettlementFirewallOwner {d m p i pp loss : Ptr} {r : UInt64 × UInt64} {ab : Bool}
      {s t : SvmState} (pf : PFrame d m p) (hi : i.toNat < 8)
      (run : settleFirewallLoss d m p (legPtrAt p i) pp loss ab s = .ok r t) :
      (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, ctx, header, _⟩ :=
      settleFirewallLoss_spec (pf.leg hi) pp loss ab s t r rfl rfl rfl rfl run
    refine ⟨?_,
      PeelFrameAuto.StackStep.of_sp_eq 0
        (TypedCommitAndSplBridge.settleFirewallLoss_sp d m p (legPtrAt p i) pp loss ab run)⟩
    simpa only using congrArg PortfolioHeader.owner (ctx.rh.trans header)
private theorem openSettlementSatOwner {d m p i a b den r : Ptr} {s t : SvmState} (pf : PFrame d m p)
      (hi : i.toNat < 8) (run : mulDiv64Sat a b den s = .ok r t)
      (positive : 0 < den.toNat) (room : StackRoom s 8) :
      (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 8 := by
    obtain ⟨_, step, mem, _⟩ := mulDiv64Sat_spec positive room run
    exact ⟨congrArg PortfolioHeader.owner
      (PortfolioHeader.read_eq_of_memStackOr (pf.leg hi).vp mem (fun _ _ h => h)), step⟩
private theorem openSettlementSettleOwner {d m p i cur r : Ptr} {ab : Bool} {s t : SvmState} (pf : PFrame d m p)
      (hi : i.toNat < 8) (run : settleAndRefreshLeg d m p i cur ab s = .ok r t)
      (room : StackRoom s 56) :
      (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 56 := by
    obtain ⟨_, _, _, _, _, _, _, step⟩ := o10_core pf hi cur ab s t r rfl rfl rfl rfl room run
    refine ⟨?_, step⟩
    have vd := pf.vd
    have vm := pf.vm
    have vp := pf.vp
    have vl := (pf.leg hi).vl
    have vh := (pf.leg hi).vp
    have hMP := (pf.leg hi).mp
    have hPL := (pf.leg hi).pl
    have := legPtrAt_toNat pf hi
    have hRoomLow := room.1
    have hRoomHigh := room.2
    let anchor := s
    have saved : (PortfolioHeader.read anchor p).owner = (PortfolioHeader.read s p).owner := rfl
    unfold settleAndRefreshLeg at run
    svm_symexec +split run using [ceilSat_frame]
    simp only [StackStep] at *
    iterate 4
      all_goals try
        obtain ⟨res, mid, call, next⟩ := (bind_ok_iff ..).mp run
        clear run
        have run := next
        clear next
        first
        | guard_hyp call : mulDiv64Sat _ _ _ _ = .ok _ _
          obtain ⟨own, step⟩ := openSettlementSatOwner pf hi call (by decide) (by
            constructor
            · svm_frame_arith
            · svm_frame_arith)
        | guard_hyp call : creditSatGain _ _ _ _ = .ok _ _
          obtain ⟨_, sameSp, _, ctx⟩ := creditSatGain_spec (pf.leg hi) _ _ _ _ _ rfl rfl rfl rfl call
          have own := congrArg PortfolioHeader.owner ctx.rh
          have step := PeelFrameAuto.StackStep.of_sp_eq 0 sameSp
        | guard_hyp call : settleFirewallLoss d m p (legPtrAt p i) _ _ _ _ = .ok _ _
          obtain ⟨own, step⟩ := openSettlementFirewallOwner pf hi call
          have hStackLow := step.1
          have upper := step.2
        | guard_hyp call : realizeWinnerPnl d m p _ _ = .ok _ _
          obtain ⟨own, step⟩ := openSettlementWinnerOwner pf hi (run := call) (by
            constructor
            · svm_frame_arith
            · svm_frame_arith)
          have hStackLow := step.1
          have upper := step.2
        | guard_hyp call : syncLegMargins m p i _ _ = .ok _ _
          obtain ⟨own, step⟩ := openSettlementSyncOwner pf hi (run := call) (by
            constructor
            · svm_frame_arith
            · svm_frame_arith)
          have hStackLow := step.1
          have upper := step.2
        have saved' : (PortfolioHeader.read mid p).owner = (PortfolioHeader.read s p).owner := by
          apply own.trans
          apply Eq.trans _ saved
          first
          | rfl
          | change readPubkey _ (p + PortfolioHeader.ownerOff) = readPubkey _ (p + PortfolioHeader.ownerOff)
            apply hframe.readPubkey_preserved
            · svm_frame_arith
            · exact (vh.field_noWrap (off := PortfolioHeader.ownerOff) (w := 32) (by decide)).2.1
            · intro x hx hw
              svm_frame_arith
        let anchor := mid
        have saved : (PortfolioHeader.read anchor p).owner = (PortfolioHeader.read s p).owner := saved'
        try have earlierLow := hstack.1
        try have earlierHigh := hstack.2
        try clear hframe hstack
        svm_symexec +split run using [ceilSat_frame]
        simp only [StackStep] at *
    all_goals
      try subst t
      exact saved
private theorem settleAndRefreshLeg_preserves_header
    {d m p i cur r : Ptr} {ab : Bool} {s t : SvmState} (pf : PFrame d m p)
    (hi : i.toNat < 8) (run : settleAndRefreshLeg d m p i cur ab s = .ok r t)
    (room : StackRoom s 56) :
    (PortfolioHeader.read t p).magic = (PortfolioHeader.read s p).magic ∧
    (PortfolioHeader.read t p).dex = (PortfolioHeader.read s p).dex ∧
    (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 56 := by
  have identity := (settleAndRefreshLeg_id pf hi room run).1
  exact ⟨identity.2.2.2.1, identity.2.2.2.2, openSettlementSettleOwner pf hi run room⟩

private theorem openSettlementFreshOwner {d m p fc cur : Ptr} {s t : SvmState} (pf : PFrame d m p)
      (run : checkAllLegsFreshLoop p fc cur 0 false s = .ok () t) (room : StackRoom s 192) :
      (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 192 := by
    obtain ⟨fr, _⟩ := TypedTradeAndLiqSpecs.freshLoop_frame (portfolio_frame pf.vp) fc cur 0 false room run
    obtain ⟨frame, step⟩ := AccountFrameAuto.StepFrame.iff_symFrame.mp fr
    exact ⟨congrArg PortfolioHeader.owner (PortfolioHeader.read_eq_of_memStackOr
      (pf.vp.mono (by decide)) (frame.to_memStackOr room.2) (fun _ _ h => h)), step⟩
private theorem openSettlementCloseOwner {d m p raw : Ptr} {wd : Bool} {s t : SvmState}
    (pf : PFrame d m p) (long : Bool)
      (run : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
        Market.adlLongOff raw wd else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
        Market.adlShortOff raw wd) s = .ok () t) (room : StackRoom s 16) :
      (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 16 := by
    exact ⟨congrArg PortfolioHeader.owner (closeSingleLegSide_id pf long raw wd room run).2.1,
      (closeSingleLegSide_frame pf long raw wd room run).2⟩
private theorem openSettlementClockOwner {d m p : Ptr} {slot : UInt64} {s t : SvmState} (pf : PFrame d m p)
      (run : Core.Kernels.getClockSlot s = .ok slot t) (room : StackRoom s 41) :
      (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 40 := by
    obtain ⟨mem, step⟩ := o13_clock room run
    exact ⟨congrArg PortfolioHeader.owner (PortfolioHeader.read_eq_of_memStackOr
      (pf.vp.mono (by decide)) mem (fun _ _ h => h)), step⟩
private theorem openSettlementRefreshOwner
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {post : SvmState} {cpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (u : DMPCtx c metas signers ix w.progId)
      (run : LiveOp.refreshLeg.handler ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
      (PortfolioHeader.read post (u.b.dataPtr 2)).owner =
        (PortfolioHeader.read u.b.sPre (u.b.dataPtr 2)).owner := by
    letI (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
      ⟨PureM.requireKeyEq _ _ _⟩
    letI (p mid idx : Ptr) : SvmPeel.PureOp (findLegLoop p mid idx) :=
      ⟨fun s r t h => (findLegLoop_spec p mid idx r s t h).1⟩
    unfold LiveOp.handler handleRefreshLeg at run
    obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, parsed, parse, h⟩ := (bind_ok_iff ..).mp run
    dsimp only at h
    clear run
    obtain ⟨_, s1, check, next⟩ := (bind_ok_iff ..).mp h
    clear h
    have h := next
    clear next
    obtain ⟨_, s2, dexCheck, next⟩ := (bind_ok_iff ..).mp h
    clear h
    have h := next
    clear next
    obtain ⟨_, s3, pflCheck, next⟩ := (bind_ok_iff ..).mp h
    clear h
    have h := next
    clear next
    obtain ⟨v, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      dmp_prefix cpi bounds parse check dexCheck pflCheck
    have pf := v.pf
    have vd := pf.vd
    have vm := pf.vm
    have vp := pf.vp
    have ptr : u.b.dataPtr 2 = v.b.dataPtr 2 := rfl
    rw [ptr]
    simp only [TxSlotBundle.sPre]
    rw [← dmp_hdr_mem (serializeTxWithCpi_mem c metas signers ix w.progId cpi) (v.b.dataPtr 2)]
    clear parse check dexCheck pflCheck u ptr
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom
      c metas signers ix w.progId cpi (k := 2048) (by omega)
    generalize hs0 : serializeTxWithCpi c metas signers ix w.progId cpi = s0 at h room ⊢
    simp only [TxSlotBundle.dataPtr] at pf vd vm vp h ⊢
    generalize hd : AccountView.dataPtr (v.b.slotPtr 0) = d at pf vd vm vp h ⊢
    generalize hm : AccountView.dataPtr (v.b.slotPtr 1) = m at pf vd vm vp h ⊢
    generalize hp : AccountView.dataPtr (v.b.slotPtr 2) = p at pf vd vm vp h ⊢
    have hRoomLow := room.1
    have hRoomHigh := room.2
    let anchor := s0
    have saved : (PortfolioHeader.read anchor p).owner =
      (PortfolioHeader.read s0 p).owner := rfl
    svm_symexec +split h using [ceilSat_frame]
    all_goals try
      obtain ⟨slot, mid, call, next⟩ := (bind_ok_iff ..).mp h
      guard_hyp call : Core.Kernels.getClockSlot _ = .ok _ _
      clear h
      have h := next
      clear next
      obtain ⟨clockOwn, clockStep⟩ := openSettlementClockOwner pf call (by
        constructor
        · omega
        · omega)
      have clockLow := clockStep.1
      have clockHigh := clockStep.2
      let anchor := mid
      have saved : (PortfolioHeader.read anchor p).owner = (PortfolioHeader.read s0 p).owner := clockOwn
      try clear hframe
      try clear hstack
      svm_symexec +split h using [ceilSat_frame]
    all_goals
      have hi : slotIdx.toNat < 8 := by svm_frame_arith
      have vl := (pf.leg hi).vl
      have vh := (pf.leg hi).vp
      have hDP := (pf.leg hi).dp
      have hMP := (pf.leg hi).mp
      have hPL := (pf.leg hi).pl
      have := legPtrAt_toNat pf hi
    iterate 5
      all_goals try
        first
        | guard_hyp h : freeLegIfEmpty _ _ _ = .ok _ _
          have terminal := SymExec.step_terminal h
          clear h
          have h := terminal
          clear terminal
        | guard_hyp h : sweepResolvedDust _ _ _ = .ok _ _
          have terminal := SymExec.step_terminal h
          clear h
          have h := terminal
          clear terminal
        | skip
        obtain ⟨res, mid, call, next⟩ := (bind_ok_iff ..).mp h
        clear h
        have h := next
        clear next
        try have rawLow := hstack.1
        try have rawHigh := hstack.2
        first
        | guard_hyp call : settleAndRefreshLeg _ _ _ _ _ _ _ = .ok _ _
          obtain ⟨_, _, own, step⟩ := settleAndRefreshLeg_preserves_header pf hi (run := call) (by
            constructor
            · omega
            · omega)
        | guard_hyp call : checkAllLegsFreshLoop _ _ _ _ _ _ = .ok _ _
          obtain ⟨own, step⟩ := openSettlementFreshOwner pf call (by
            constructor
            · omega
            · omega)
        | guard_hyp call : syncLegMargins _ _ _ _ _ = .ok _ _
          obtain ⟨own, step⟩ := openSettlementSyncOwner pf hi (run := call) (by
            constructor
            · omega
            · omega)
        | guard_hyp call : freeLegIfEmpty _ _ _ = .ok _ _
          have facts := freeLegIfEmpty_pres pf hi call
          have own := congrArg PortfolioHeader.owner facts.2.2.1
          have step := PeelFrameAuto.StackStep.of_sp_eq 0 facts.2.2.2.2.2.2.1
        | guard_hyp call : sweepResolvedDust _ _ _ = .ok _ _
          have own := congrArg PortfolioHeader.owner (sweepResolvedDust_id pf call).2.1
          have step := (sweep_idk pf).run (hok := call) (fun _ => by
            constructor
            · omega
            · svm_frame_arith) |>.1
        | guard_hyp call : closeSingleLegSide _ _ _ _ _ _ _ = .ok _ _
          first
          | guard_hyp call : closeSingleLegSide _ Market.oiLongOff _ _ _ _ _ = .ok _ _
            obtain ⟨own, step⟩ := openSettlementCloseOwner pf true call (by
              constructor
              · omega
              · omega)
          | guard_hyp call : closeSingleLegSide _ Market.oiShortOff _ _ _ _ _ = .ok _ _
            obtain ⟨own, step⟩ := openSettlementCloseOwner pf false call (by
              constructor
              · omega
              · omega)
        have summaryLow := step.1
        have summaryHigh := step.2
        have saved' : (PortfolioHeader.read mid p).owner =
            (PortfolioHeader.read s0 p).owner := by
          apply own.trans
          apply Eq.trans _ saved
          first
          | rfl
          | change readPubkey _ (p + PortfolioHeader.ownerOff) =
              readPubkey _ (p + PortfolioHeader.ownerOff)
            apply hframe.readPubkey_preserved
            · svm_frame_arith
            · exact (vh.field_noWrap (off := PortfolioHeader.ownerOff) (w := 32) (by decide)).2.1
            · intro x hx hw
              svm_frame_arith
        let anchor := mid
        have saved : (PortfolioHeader.read anchor p).owner =
          (PortfolioHeader.read s0 p).owner := saved'
        try have earlierLow := hstack.1
        try have earlierHigh := hstack.2
        try clear hframe hstack
        svm_symexec +split h using [ceilSat_frame]
    all_goals
      try subst post
      first
      | guard_target = (PortfolioHeader.read anchor p).owner = (PortfolioHeader.read s0 p).owner
        exact saved
      | apply Eq.trans _ saved
        change readPubkey _ (p + PortfolioHeader.ownerOff) =
          readPubkey _ (p + PortfolioHeader.ownerOff)
        apply hframe.readPubkey_preserved
        · svm_frame_arith
        · exact (vh.field_noWrap (off := PortfolioHeader.ownerOff) (w := 32) (by decide)).2.1
        · intro x hx hw
          svm_frame_arith

private def openClearDeadLegTail (mData fData slotIdx curSlot rawB : Ptr)
    (long wd : Bool) : SolanaM Unit := do
  if long then
    closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB wd
  else
    closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB wd

  Leg.set_side (legPtrAt fData slotIdx) SIDE_FLAT
  Leg.set_rawBasis (legPtrAt fData slotIdx) 0
  let _ ← Market.sub_activeLegs mData 1
  syncLegMargins mData fData slotIdx curSlot
  freeLegIfEmpty fData slotIdx

private theorem openClearDeadLegTail_owner
    {d m p slotIdx curSlot rawB : Ptr} {long wd : Bool} {s0 post : SvmState}
    (pf : PFrame d m p) (hi : slotIdx.toNat < 8) (room : StackRoom s0 56)
    (h : openClearDeadLegTail m p slotIdx curSlot rawB long wd s0 = .ok () post) :
    (PortfolioHeader.read post p).owner = (PortfolioHeader.read s0 p).owner ∧ StackStep s0 post 56 := by
    unfold openClearDeadLegTail at h
    have vd := pf.vd
    have vm := pf.vm
    have vp := pf.vp
    have hRoomLow := room.1
    have hRoomHigh := room.2
    let anchor := s0
    have saved : (PortfolioHeader.read anchor p).owner =
      (PortfolioHeader.read s0 p).owner := rfl
    svm_symexec +split h using [ceilSat_frame]
    all_goals
      have vl := (pf.leg hi).vl
      have vh := (pf.leg hi).vp
      have hDP := (pf.leg hi).dp
      have hMP := (pf.leg hi).mp
      have hPL := (pf.leg hi).pl
      have := legPtrAt_toNat pf hi
    iterate 3
      all_goals try
        first
        | guard_hyp h : freeLegIfEmpty _ _ _ = .ok _ _
          have terminal := SymExec.step_terminal h
          clear h
          have h := terminal
          clear terminal
        | guard_hyp h : sweepResolvedDust _ _ _ = .ok _ _
          have terminal := SymExec.step_terminal h
          clear h
          have h := terminal
          clear terminal
        | skip
        obtain ⟨res, mid, call, next⟩ := (bind_ok_iff ..).mp h
        clear h
        have h := next
        clear next
        try have rawLow := hstack.1
        try have rawHigh := hstack.2
        first
        | guard_hyp call : syncLegMargins _ _ _ _ _ = .ok _ _
          obtain ⟨own, step⟩ := openSettlementSyncOwner pf hi (run := call) (by
            constructor
            · omega
            · omega)
        | guard_hyp call : freeLegIfEmpty _ _ _ = .ok _ _
          have facts := freeLegIfEmpty_pres pf hi call
          have own := congrArg PortfolioHeader.owner facts.2.2.1
          have step := PeelFrameAuto.StackStep.of_sp_eq 0 facts.2.2.2.2.2.2.1
        | guard_hyp call : closeSingleLegSide _ _ _ _ _ _ _ = .ok _ _
          first
          | guard_hyp call : closeSingleLegSide _ Market.oiLongOff _ _ _ _ _ = .ok _ _
            obtain ⟨own, step⟩ := openSettlementCloseOwner pf true call (by
              constructor
              · omega
              · omega)
          | guard_hyp call : closeSingleLegSide _ Market.oiShortOff _ _ _ _ _ = .ok _ _
            obtain ⟨own, step⟩ := openSettlementCloseOwner pf false call (by
              constructor
              · omega
              · omega)
        have summaryLow := step.1
        have summaryHigh := step.2
        have saved' : (PortfolioHeader.read mid p).owner =
            (PortfolioHeader.read s0 p).owner := by
          apply own.trans
          apply Eq.trans _ saved
          first
          | rfl
          | change readPubkey _ (p + PortfolioHeader.ownerOff) =
              readPubkey _ (p + PortfolioHeader.ownerOff)
            apply hframe.readPubkey_preserved
            · svm_frame_arith
            · exact (vh.field_noWrap (off := PortfolioHeader.ownerOff) (w := 32) (by decide)).2.1
            · intro x hx hw
              svm_frame_arith
        let anchor := mid
        have saved : (PortfolioHeader.read anchor p).owner =
          (PortfolioHeader.read s0 p).owner := saved'
        try have earlierLow := hstack.1
        try have earlierHigh := hstack.2
        try clear hframe hstack
        svm_symexec +split h using [ceilSat_frame]
    all_goals
      try subst post
      refine ⟨?_, ?_⟩
      · first
        | guard_target = (PortfolioHeader.read anchor p).owner = (PortfolioHeader.read s0 p).owner
          exact saved
        | apply Eq.trans _ saved
          change readPubkey _ (p + PortfolioHeader.ownerOff) =
            readPubkey _ (p + PortfolioHeader.ownerOff)
          apply hframe.readPubkey_preserved
          · svm_frame_arith
          · exact (vh.field_noWrap (off := PortfolioHeader.ownerOff) (w := 32) (by decide)).2.1
          · intro x hx hw
            svm_frame_arith


      · constructor
        · svm_frame_arith
        · svm_frame_arith

private def openClearDeadLegBody (input : Ptr) (dex mkt pfl : AccountView) (progId : Ptr) : SolanaM Unit := do
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl

  let st ← Market.get_status mData
  SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
  let curSlot ← Core.Kernels.getClockSlot
  let mid ← Market.get_marketId mData
  let slotIdx ← findLegLoop fData mid 0
  SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
  let lp := legPtrAt fData slotIdx
  Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch

  let side ← Leg.get_side lp
  let rawB ← Leg.get_rawBasis lp
  SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
  let sf ← settleAndRefreshLeg dData mData fData slotIdx curSlot
  if sf > 0 then
    let n ← Input.numAccounts input
    let mktArr ← stackAlloc 8
    storeU64 mktArr 0 mkt
    let tc := if n > 3 then n - 3 else 0
    let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
    let freshCtx ← stackAlloc 40
    storeU64 freshCtx 0  progId
    storeU64 freshCtx 8  mktArr
    storeU64 freshCtx 16 1
    storeU64 freshCtx 24 ts
    storeU64 freshCtx 32 tc
    checkAllLegsFreshLoop fData freshCtx curSlot 0 false

  openClearDeadLegTail mData fData slotIdx curSlot rawB (side == SIDE_LONG) (st == STATUS_WINDDOWN)


private theorem openClearDeadLegBody_owner
    {input prog : Ptr} {dex mkt pfl : AccountView} {s0 post : SvmState}
    (pf : PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl))
    (room : StackRoom s0 2048)
    (h : openClearDeadLegBody input dex mkt pfl prog s0 = .ok () post) :
    (PortfolioHeader.read post (AccountView.dataPtr pfl)).owner =
      (PortfolioHeader.read s0 (AccountView.dataPtr pfl)).owner := by
    letI (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
      ⟨PureM.requireKeyEq _ _ _⟩
    letI (p mid idx : Ptr) : SvmPeel.PureOp (findLegLoop p mid idx) :=
      ⟨fun s r t h => (findLegLoop_spec p mid idx r s t h).1⟩
    unfold openClearDeadLegBody at h
    have vd := pf.vd
    have vm := pf.vm
    have vp := pf.vp
    generalize hd : AccountView.dataPtr dex = d at pf vd vm vp h ⊢
    generalize hm : AccountView.dataPtr mkt = m at pf vd vm vp h ⊢
    generalize hp : AccountView.dataPtr pfl = p at pf vd vm vp h ⊢
    have hRoomLow := room.1
    have hRoomHigh := room.2
    let anchor := s0
    have saved : (PortfolioHeader.read anchor p).owner =
      (PortfolioHeader.read s0 p).owner := rfl
    svm_symexec +split h using [ceilSat_frame]
    all_goals try
      obtain ⟨slot, mid, call, next⟩ := (bind_ok_iff ..).mp h
      guard_hyp call : Core.Kernels.getClockSlot _ = .ok _ _
      clear h
      have h := next
      clear next
      obtain ⟨clockOwn, clockStep⟩ := openSettlementClockOwner pf call (by
        constructor
        · omega
        · omega)
      have clockLow := clockStep.1
      have clockHigh := clockStep.2
      let anchor := mid
      have saved : (PortfolioHeader.read anchor p).owner = (PortfolioHeader.read s0 p).owner := clockOwn
      try clear hframe
      try clear hstack
      svm_symexec +split h using [ceilSat_frame]
    all_goals
      have hi : slotIdx.toNat < 8 := by svm_frame_arith
      have vl := (pf.leg hi).vl
      have vh := (pf.leg hi).vp
      have hDP := (pf.leg hi).dp
      have hMP := (pf.leg hi).mp
      have hPL := (pf.leg hi).pl
      have := legPtrAt_toNat pf hi
    iterate 5
      all_goals try
        first
        | guard_hyp h : openClearDeadLegTail _ _ _ _ _ _ _ _ = .ok _ _
          have terminal := SymExec.step_terminal h
          clear h
          have h := terminal
          clear terminal
        | guard_hyp h : freeLegIfEmpty _ _ _ = .ok _ _
          have terminal := SymExec.step_terminal h
          clear h
          have h := terminal
          clear terminal
        | guard_hyp h : sweepResolvedDust _ _ _ = .ok _ _
          have terminal := SymExec.step_terminal h
          clear h
          have h := terminal
          clear terminal
        | skip
        obtain ⟨res, mid, call, next⟩ := (bind_ok_iff ..).mp h
        clear h
        have h := next
        clear next
        try have rawLow := hstack.1
        try have rawHigh := hstack.2
        first
        | guard_hyp call : openClearDeadLegTail _ _ _ _ _ _ _ _ = .ok _ _
          obtain ⟨own, step⟩ := openClearDeadLegTail_owner pf hi (h := call) (by
            constructor
            · omega
            · omega)
        | guard_hyp call : settleAndRefreshLeg _ _ _ _ _ _ _ = .ok _ _
          obtain ⟨_, _, own, step⟩ := settleAndRefreshLeg_preserves_header pf hi (run := call) (by
            constructor
            · omega
            · omega)
        | guard_hyp call : checkAllLegsFreshLoop _ _ _ _ _ _ = .ok _ _
          obtain ⟨own, step⟩ := openSettlementFreshOwner pf call (by
            constructor
            · omega
            · omega)
        | guard_hyp call : syncLegMargins _ _ _ _ _ = .ok _ _
          obtain ⟨own, step⟩ := openSettlementSyncOwner pf hi (run := call) (by
            constructor
            · omega
            · omega)
        | guard_hyp call : freeLegIfEmpty _ _ _ = .ok _ _
          have facts := freeLegIfEmpty_pres pf hi call
          have own := congrArg PortfolioHeader.owner facts.2.2.1
          have step := PeelFrameAuto.StackStep.of_sp_eq 0 facts.2.2.2.2.2.2.1
        | guard_hyp call : sweepResolvedDust _ _ _ = .ok _ _
          have own := congrArg PortfolioHeader.owner (sweepResolvedDust_id pf call).2.1
          have step := (sweep_idk pf).run (hok := call) (fun _ => by
            constructor
            · omega
            · svm_frame_arith) |>.1
        | guard_hyp call : closeSingleLegSide _ _ _ _ _ _ _ = .ok _ _
          first
          | guard_hyp call : closeSingleLegSide _ Market.oiLongOff _ _ _ _ _ = .ok _ _
            obtain ⟨own, step⟩ := openSettlementCloseOwner pf true call (by
              constructor
              · omega
              · omega)
          | guard_hyp call : closeSingleLegSide _ Market.oiShortOff _ _ _ _ _ = .ok _ _
            obtain ⟨own, step⟩ := openSettlementCloseOwner pf false call (by
              constructor
              · omega
              · omega)
        have summaryLow := step.1
        have summaryHigh := step.2
        have saved' : (PortfolioHeader.read mid p).owner =
            (PortfolioHeader.read s0 p).owner := by
          apply own.trans
          apply Eq.trans _ saved
          first
          | rfl
          | change readPubkey _ (p + PortfolioHeader.ownerOff) =
              readPubkey _ (p + PortfolioHeader.ownerOff)
            apply hframe.readPubkey_preserved
            · svm_frame_arith
            · exact (vh.field_noWrap (off := PortfolioHeader.ownerOff) (w := 32) (by decide)).2.1
            · intro x hx hw
              svm_frame_arith
        let anchor := mid
        have saved : (PortfolioHeader.read anchor p).owner =
          (PortfolioHeader.read s0 p).owner := saved'
        try have earlierLow := hstack.1
        try have earlierHigh := hstack.2
        try clear hframe hstack
        svm_symexec +split h using [ceilSat_frame]
    all_goals
      try subst post
      first
      | guard_target = (PortfolioHeader.read anchor p).owner = (PortfolioHeader.read s0 p).owner
        exact saved
      | apply Eq.trans _ saved
        change readPubkey _ (p + PortfolioHeader.ownerOff) =
          readPubkey _ (p + PortfolioHeader.ownerOff)
        apply hframe.readPubkey_preserved
        · svm_frame_arith
        · exact (vh.field_noWrap (off := PortfolioHeader.ownerOff) (w := 32) (by decide)).2.1
        · intro x hx hw
          svm_frame_arith


private theorem openSettlementClearOwner
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {post : SvmState} {cpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (u : DMPCtx c metas signers ix w.progId)
      (run : LiveOp.clearDeadLeg.handler ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
      (PortfolioHeader.read post (u.b.dataPtr 2)).owner =
        (PortfolioHeader.read u.b.sPre (u.b.dataPtr 2)).owner := by
    letI (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
      ⟨PureM.requireKeyEq _ _ _⟩
    letI (p mid idx : Ptr) : SvmPeel.PureOp (findLegLoop p mid idx) :=
      ⟨fun s r t h => (findLegLoop_spec p mid idx r s t h).1⟩
    unfold LiveOp.handler handleClearDeadLeg at run
    obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, parsed, parse, h⟩ := (bind_ok_iff ..).mp run
    dsimp only at h
    clear run
    obtain ⟨_, s1, check, next⟩ := (bind_ok_iff ..).mp h
    clear h
    have h := next
    clear next
    obtain ⟨_, s2, dexCheck, next⟩ := (bind_ok_iff ..).mp h
    clear h
    have h := next
    clear next
    obtain ⟨_, s3, pflCheck, next⟩ := (bind_ok_iff ..).mp h
    clear h
    have h := next
    clear next
    obtain ⟨v, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      dmp_prefix cpi bounds parse check dexCheck pflCheck
    have pf := v.pf
    have vd := pf.vd
    have vm := pf.vm
    have vp := pf.vp
    have ptr : u.b.dataPtr 2 = v.b.dataPtr 2 := rfl
    rw [ptr]
    simp only [TxSlotBundle.sPre]
    rw [← dmp_hdr_mem (serializeTxWithCpi_mem c metas signers ix w.progId cpi) (v.b.dataPtr 2)]
    clear parse check dexCheck pflCheck u ptr
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom
      c metas signers ix w.progId cpi (k := 2048) (by omega)
    exact openClearDeadLegBody_owner v.pf room h

private theorem openSettlementClaimOwner
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {post : SvmState} {cpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (u : DMPCtx c metas signers ix w.progId)
      (run : LiveOp.claimResolved.handler ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
      (PortfolioHeader.read post (u.b.dataPtr 2)).owner =
        (PortfolioHeader.read u.b.sPre (u.b.dataPtr 2)).owner := by
    letI (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
      ⟨PureM.requireKeyEq _ _ _⟩
    letI (p mid idx : Ptr) : SvmPeel.PureOp (findLegLoop p mid idx) :=
      ⟨fun s r t h => (findLegLoop_spec p mid idx r s t h).1⟩
    unfold LiveOp.handler handleClaimResolved at run
    obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, parsed, parse, h⟩ := (bind_ok_iff ..).mp run
    dsimp only at h
    clear run
    obtain ⟨_, s1, check, next⟩ := (bind_ok_iff ..).mp h
    clear h
    have h := next
    clear next
    obtain ⟨_, s2, dexCheck, next⟩ := (bind_ok_iff ..).mp h
    clear h
    have h := next
    clear next
    obtain ⟨_, s3, pflCheck, next⟩ := (bind_ok_iff ..).mp h
    clear h
    have h := next
    clear next
    obtain ⟨v, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      dmp_prefix cpi bounds parse check dexCheck pflCheck
    have pf := v.pf
    have vd := pf.vd
    have vm := pf.vm
    have vp := pf.vp
    have ptr : u.b.dataPtr 2 = v.b.dataPtr 2 := rfl
    rw [ptr]
    simp only [TxSlotBundle.sPre]
    rw [← dmp_hdr_mem (serializeTxWithCpi_mem c metas signers ix w.progId cpi) (v.b.dataPtr 2)]
    clear parse check dexCheck pflCheck u ptr
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom
      c metas signers ix w.progId cpi (k := 2048) (by omega)
    generalize hs0 : serializeTxWithCpi c metas signers ix w.progId cpi = s0 at h room ⊢
    simp only [TxSlotBundle.dataPtr] at pf vd vm vp h ⊢
    generalize hd : AccountView.dataPtr (v.b.slotPtr 0) = d at pf vd vm vp h ⊢
    generalize hm : AccountView.dataPtr (v.b.slotPtr 1) = m at pf vd vm vp h ⊢
    generalize hp : AccountView.dataPtr (v.b.slotPtr 2) = p at pf vd vm vp h ⊢
    have hRoomLow := room.1
    have hRoomHigh := room.2
    let anchor := s0
    have saved : (PortfolioHeader.read anchor p).owner =
      (PortfolioHeader.read s0 p).owner := rfl
    svm_symexec +split h using [ceilSat_frame]
    all_goals try
      obtain ⟨slot, mid, call, next⟩ := (bind_ok_iff ..).mp h
      guard_hyp call : Core.Kernels.getClockSlot _ = .ok _ _
      clear h
      have h := next
      clear next
      obtain ⟨clockOwn, clockStep⟩ := openSettlementClockOwner pf call (by
        constructor
        · omega
        · omega)
      have clockLow := clockStep.1
      have clockHigh := clockStep.2
      let anchor := mid
      have saved : (PortfolioHeader.read anchor p).owner = (PortfolioHeader.read s0 p).owner := clockOwn
      try clear hframe
      try clear hstack
      svm_symexec +split h using [ceilSat_frame]
    all_goals
      have hi : slotIdx.toNat < 8 := by svm_frame_arith
      have vl := (pf.leg hi).vl
      have vh := (pf.leg hi).vp
      have hDP := (pf.leg hi).dp
      have hMP := (pf.leg hi).mp
      have hPL := (pf.leg hi).pl
      have := legPtrAt_toNat pf hi
    iterate 5
      all_goals try
        first
        | guard_hyp h : freeLegIfEmpty _ _ _ = .ok _ _
          have terminal := SymExec.step_terminal h
          clear h
          have h := terminal
          clear terminal
        | guard_hyp h : sweepResolvedDust _ _ _ = .ok _ _
          have terminal := SymExec.step_terminal h
          clear h
          have h := terminal
          clear terminal
        | skip
        obtain ⟨res, mid, call, next⟩ := (bind_ok_iff ..).mp h
        clear h
        have h := next
        clear next
        try have rawLow := hstack.1
        try have rawHigh := hstack.2
        first
        | guard_hyp call : settleAndRefreshLeg _ _ _ _ _ _ _ = .ok _ _
          obtain ⟨_, _, own, step⟩ := settleAndRefreshLeg_preserves_header pf hi (run := call) (by
            constructor
            · omega
            · omega)
        | guard_hyp call : checkAllLegsFreshLoop _ _ _ _ _ _ = .ok _ _
          obtain ⟨own, step⟩ := openSettlementFreshOwner pf call (by
            constructor
            · omega
            · omega)
        | guard_hyp call : syncLegMargins _ _ _ _ _ = .ok _ _
          obtain ⟨own, step⟩ := openSettlementSyncOwner pf hi (run := call) (by
            constructor
            · omega
            · omega)
        | guard_hyp call : freeLegIfEmpty _ _ _ = .ok _ _
          have facts := freeLegIfEmpty_pres pf hi call
          have own := congrArg PortfolioHeader.owner facts.2.2.1
          have step := PeelFrameAuto.StackStep.of_sp_eq 0 facts.2.2.2.2.2.2.1
        | guard_hyp call : sweepResolvedDust _ _ _ = .ok _ _
          have own := congrArg PortfolioHeader.owner (sweepResolvedDust_id pf call).2.1
          have step := (sweep_idk pf).run (hok := call) (fun _ => by
            constructor
            · omega
            · svm_frame_arith) |>.1
        | guard_hyp call : closeSingleLegSide _ _ _ _ _ _ _ = .ok _ _
          first
          | guard_hyp call : closeSingleLegSide _ Market.oiLongOff _ _ _ _ _ = .ok _ _
            obtain ⟨own, step⟩ := openSettlementCloseOwner pf true call (by
              constructor
              · omega
              · omega)
          | guard_hyp call : closeSingleLegSide _ Market.oiShortOff _ _ _ _ _ = .ok _ _
            obtain ⟨own, step⟩ := openSettlementCloseOwner pf false call (by
              constructor
              · omega
              · omega)
        have summaryLow := step.1
        have summaryHigh := step.2
        have saved' : (PortfolioHeader.read mid p).owner =
            (PortfolioHeader.read s0 p).owner := by
          apply own.trans
          apply Eq.trans _ saved
          first
          | rfl
          | change readPubkey _ (p + PortfolioHeader.ownerOff) =
              readPubkey _ (p + PortfolioHeader.ownerOff)
            apply hframe.readPubkey_preserved
            · svm_frame_arith
            · exact (vh.field_noWrap (off := PortfolioHeader.ownerOff) (w := 32) (by decide)).2.1
            · intro x hx hw
              svm_frame_arith
        let anchor := mid
        have saved : (PortfolioHeader.read anchor p).owner =
          (PortfolioHeader.read s0 p).owner := saved'
        try have earlierLow := hstack.1
        try have earlierHigh := hstack.2
        try clear hframe hstack
        svm_symexec +split h using [ceilSat_frame]
    all_goals
      try subst post
      first
      | guard_target = (PortfolioHeader.read anchor p).owner = (PortfolioHeader.read s0 p).owner
        exact saved
      | apply Eq.trans _ saved
        change readPubkey _ (p + PortfolioHeader.ownerOff) =
          readPubkey _ (p + PortfolioHeader.ownerOff)
        apply hframe.readPubkey_preserved
        · svm_frame_arith
        · exact (vh.field_noWrap (off := PortfolioHeader.ownerOff) (w := 32) (by decide)).2.1
        · intro x hx hw
          svm_frame_arith

private theorem openSettlementStoredOwner
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {post : SvmState} {cpi : VerifyCpiHandler} {op : LiveOp}
    (hOp : op ∈ [.refreshLeg, .clearDeadLeg, .claimResolved])
    (bounds : AgaveTxBounds c metas signers ix) (u : DMPCtx c metas signers ix w.progId)
      (run : op.handler ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
      (PortfolioHeader.read post (u.b.dataPtr 2)).owner =
        (PortfolioHeader.read u.b.sPre (u.b.dataPtr 2)).owner := by
    rcases (show op = .refreshLeg ∨ op = .clearDeadLeg ∨ op = .claimResolved from by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hOp) with rfl | rfl | rfl
    · exact openSettlementRefreshOwner bounds u run
    · exact openSettlementClearOwner bounds u run
    · exact openSettlementClaimOwner bounds u run

private theorem open_settlement_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler} {op : LiveOp}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre)
    (hOp : op ∈ [.refreshLeg, .clearDeadLeg, .claimResolved])
    (bounds : AgaveTxBounds c metas signers ix)
    (run : op.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
  have scope : op = .refreshLeg ∨ op = .clearDeadLeg ∨ op = .claimResolved := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hOp
  obtain ⟨u, cert⟩ : ∃ u : DMPCtx c metas signers ix w.progId,
      TxCert (u.b.sPreCpi cpi) post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
    rcases scope with rfl | rfl | rfl
    · exact handleRefreshLeg_cert w bounds run
    · obtain ⟨u, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
      exact ⟨u, cert⟩
    · exact handleClaimResolved_cert w bounds run
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ hit => dmp_foot_dirty u hit
  obtain ⟨old, oldLookup, live, _⟩ := hOpen
  cases Option.some.inj (oldLookup.symm.trans lookup)
  have ne0 : pKey ≠ u.b.key 0 := by
    intro eq
    have same := Option.some.inj ((eq ▸ lookup).symm.trans u.hD)
    exact (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat)
      (u.szD.symm.trans (same ▸ live.2.1))
  have ne1 : pKey ≠ u.b.key 1 := by
    intro eq
    have same := Option.some.inj ((eq ▸ lookup).symm.trans u.hM)
    exact (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat)
      (u.szM.symm.trans (same ▸ live.2.1))
  by_cases target : pKey = u.b.key 2
  · have victim : pre = u.b.acct 2 := by
      simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← target, lookup]
    have original := dmp_acct_eq u.b u.hP
    have rb := (readback_of_header ⟨u.hnd 2, u.wP⟩
      (u.b.hdr_unchanged_of_inDirtyDataSlots frame (u.hnd 2))).1
    have size : (u.b.acct 2).data.size = portfolioLayout.totalSize.toNat := by
      rw [original, u.szP, portfolioLayout_totalSize]
    obtain ⟨header, _⟩ := rb.readArray portfolioLayout (Nat.le_of_eq size.symm)
    change pflOf _ = PortfolioHeader.read post (u.b.dataPtr 2) at header
    have before : pflOf pre = PortfolioHeader.read u.b.sPre (u.b.dataPtr 2) := by
      rw [victim, original]
      exact u.rdP
    have initialHeader := dmp_hdr_mem (serializeTxWithCpi_mem c metas signers ix w.progId cpi)
      (u.b.dataPtr 2)
    have identity : ((commitTx c metas signers post).acctOrEmpty (u.b.key 2)).owner = pre.owner ∧
        ((commitTx c metas signers post).acctOrEmpty (u.b.key 2)).data.size = pre.data.size ∧
        (pflOf ((commitTx c metas signers post).acctOrEmpty (u.b.key 2))).magic = (pflOf pre).magic ∧
        (pflOf ((commitTx c metas signers post).acctOrEmpty (u.b.key 2))).dex = (pflOf pre).dex ∧
        (pflOf ((commitTx c metas signers post).acctOrEmpty (u.b.key 2))).owner = (pflOf pre).owner := by
      refine ⟨rb.owner_eq.trans (congrArg ChainAcct.owner victim.symm),
        rb.data_size_eq.trans (congrArg (fun a : ChainAcct => a.data.size) victim.symm), ?_, ?_, ?_⟩
      · exact (congrArg PortfolioHeader.magic header).trans (cert.2.1.2.2.2.1.trans
          ((congrArg PortfolioHeader.magic initialHeader).trans
            (congrArg PortfolioHeader.magic before).symm))
      · exact (congrArg PortfolioHeader.dex header).trans (cert.2.1.2.2.2.2.trans
          ((congrArg PortfolioHeader.dex initialHeader).trans
            (congrArg PortfolioHeader.dex before).symm))
      · exact (congrArg PortfolioHeader.owner header).trans ((openSettlementStoredOwner hOp bounds u run).trans
          (congrArg PortfolioHeader.owner before).symm)
    refine ⟨(commitTx c metas signers post).acctOrEmpty (u.b.key 2), ?_, ?_⟩
    · rw [target]
      exact rb.lookup
    rcases scope with rfl | rfl | rfl
    · exact .refreshSettlement u.b victim run rb.lookup (refreshTransactionRules bounds run) identity
    · obtain ⟨d, m, p, sl, prog, parsed, beforeSettle, settled, beforeClose, beforeFlat,
        afterSide, beforeCount, afterCount, i, slot, raw, count, sf, status, side, unpack,
        startFrame, found, settle, bridge, statusEq, sideEq, rawEq, facts⟩ := clearTransactionRules bounds run
      exact .windDownClear u.b victim run rb.lookup
        ⟨d, m, p, sl, prog, parsed, beforeClose, beforeFlat, afterSide, beforeCount, afterCount,
          i, slot, raw, count, status, side, unpack,
          ⟨beforeSettle, settled, sf, startFrame, found, settle, bridge, statusEq, sideEq, rawEq⟩, facts⟩ identity
    · exact .resolvedClaim u.b victim run rb.lookup (claimTransactionRules bounds run) identity
  · have unchanged := u.b.commitTx_untouched_of_memStackOr rfl
        (frame.weaken (fun _ => u.b.inDirtyDataSlots_sub_inDirtySlots))
        (fun i _ same _ => by
          have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases casesI with rfl | rfl | rfl
          · exact ne0 same.symm
          · exact ne1 same.symm
          · exact target same.symm) (fun missing => by simp [lookup] at missing)
    exact ⟨pre, unchanged.trans lookup, .stutter rfl⟩

private theorem open_refreshLeg_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.refreshLeg.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
  exact open_settlement_delta hOpen lookup (by simp) bounds run

private theorem open_clearDeadLeg_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.clearDeadLeg.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
  exact open_settlement_delta hOpen lookup (by simp) bounds run

private theorem open_claimResolved_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.claimResolved.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
  exact open_settlement_delta hOpen lookup (by simp) bounds run

/-- Permissionless three-account settlement and cleanup obey their compiled open-portfolio rules. -/
theorem open_refresh_clear_claim_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler} {op : LiveOp}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre)
    (hOp : op ∈ [.refreshLeg, .clearDeadLeg, .claimResolved])
    (bounds : AgaveTxBounds c metas signers ix)
    (opcode : byteArrayRead ix 0 = op.code)
    (exec : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
  obtain ⟨_, _, _, slice, _, _, parse, len, _, _⟩ := dispatch_ok_exists_op exec
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix w.progId cpi bounds
  have sliceEq : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8,
      UInt64.ofNat ix.size⟩ :=
    congrArg (fun t => t.2.2.1) (SvmStep.ok.inj (parse.symm.trans valid.parseIxOnly_valid)).1
  subst slice
  have positive : 0 < ix.size := Nat.lt_of_lt_of_le len (Nat.mod_le ..)
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix w.progId bounds 0 positive
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
  have code : (serializeTxWithCpi c metas signers ix w.progId cpi).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) = op.code := read.trans opcode
  have run := (dispatch_eq_route parse len).symm.trans exec
  rw [code] at run
  have routed : route op.code ACC_MEM_LO = op.handler ACC_MEM_LO := by
    cases op
    all_goals rfl
  rw [routed] at run
  rcases (show op = .refreshLeg ∨ op = .clearDeadLeg ∨ op = .claimResolved from by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hOp) with rfl | rfl | rfl
  · exact open_refreshLeg_delta hOpen lookup bounds run
  · exact open_clearDeadLeg_delta hOpen lookup bounds run
  · exact open_claimResolved_delta hOpen lookup bounds run

end OpenSettlementDelta

section OpenTradeDelta
open TypedTradeWire1 TypedTradeWire3 TypedKernelInvPfl AgaveAuto TxCommitFrame

private theorem open_signed_slot_excludes
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {n : Nat}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (hNoSign : ownerKey ∉ signers) (b : TxSlotBundle c metas signers ix w.progId n)
    {i authority : Fin n} (portfolio : Owned b i PflOff.size MAGIC_PORTFOLIO)
    (nd : b.nonDup authority = true)
    (owner : (PortfolioHeader.read b.sPre (b.dataPtr i.val)).owner =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr authority.val)))
    (signed : b.sPre.readU8 (b.slotPtr authority.val + ABI.accIsSignerOffset) ≠ 0) :
    b.key i ≠ pKey := by
  obtain ⟨a, lookup, _, _, own⟩ := hOpen
  have hdr := PortfolioHeader.readBytes_eq_read_pre b portfolio.nd
    (Nat.le_trans (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) portfolio.fits)
  intro eq
  have same := Option.some.inj (portfolio.old.symm.trans (eq ▸ lookup))
  have authorityEq := (congrArg PortfolioHeader.owner hdr).trans (owner.trans (b.lift_read_keyPtr nd))
  change (pflOf (b.acct i)).owner = b.key authority at authorityEq
  rw [same, own] at authorityEq
  exact hNoSign (authorityEq.symm ▸ (b.slot_info nd).2.2.2.2.2.2.2.1.mp signed)

private theorem open_trade_excludes
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pflKey)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hRun : LiveOp.trade.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ len : 6 ≤ metas.length,
      (fullBundle hB w.progId).key ⟨2, by omega⟩ ≠ pflKey ∧
      (fullBundle hB w.progId).key ⟨4, by omega⟩ ≠ pflKey := by
  obtain ⟨_, _, _, _, left, right, _⟩ := handleTrade_core_spec w hB hRun
  let b := fullBundle hB w.progId
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, idx, hidx, _, rfl, ndx, _⟩ :=
    resolveDup_txAccSpecs_ok (s := b.sPreCpi hCpi) (progId := w.progId)
      (k := 5) (prev := 3) hB rfl (by omega) (by omega) dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPreCpi hCpi)
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have nd3 := canonical ⟨3, by omega⟩ hreq_3
  have ndIdx : b.nonDup ⟨idx, hidx⟩ = true := by
    change !((txAccSpecs c metas signers)[idx]'_).isDup = true
    rw [ndx]
    rfl
  rw [dmp_hdr_mem (b.sPreCpi_mem hCpi), dmp_rp_mem (b.sPreCpi_mem hCpi)] at hkey_3 hkey_4
  rw [b.sPreCpi_readU8] at hrequireSigner hrequireSigner_1
  refine ⟨len, ?_, ?_⟩
  · exact open_signed_slot_excludes hOpen hNoSign b left nd3 hkey_3 hrequireSigner
  · exact open_signed_slot_excludes hOpen hNoSign b right ndIdx hkey_4 hrequireSigner_1

private theorem open_trade_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.trade.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
  obtain ⟨len, _, dex, market, left, right, body⟩ := handleTrade_core_spec w bounds run
  let b := fullBundle bounds w.progId
  obtain ⟨_, nl, nr⟩ := open_trade_excludes hOpen hNoSign bounds run
  have frame := (body.frame.to_memStackOr (Nat.le_refl _)).weaken fun x hx =>
    dataSlots_wall dex market left right x hx
  obtain ⟨old, oldLookup, live, _⟩ := hOpen
  cases Option.some.inj (oldLookup.symm.trans lookup)
  have sized {i : Fin metas.length} {size : UInt64} {magic : UInt32}
      (slot : Owned b i size magic) (ne : size.toNat ≠ portfolioLayout.totalSize.toNat) :
      b.key i ≠ pKey := by
    intro eq
    have same := Option.some.inj (slot.old.symm.trans (eq ▸ lookup))
    exact ne (slot.is.2.1.symm.trans (same ▸ live.2.1))
  have unchanged := b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken (fun _ => b.inDirtyDataSlots_sub_inDirtySlots))
    (fun i _ same mem => by
      have choices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using mem
      rcases choices with choice | choice | choice | choice
      · have eq : i = ⟨0, by omega⟩ := Fin.ext choice
        exact sized dex (by decide) (eq ▸ same)
      · have eq : i = ⟨1, by omega⟩ := Fin.ext choice
        exact sized market (by decide) (eq ▸ same)
      · have eq : i = ⟨2, by omega⟩ := Fin.ext choice
        exact nl (eq ▸ same)
      · have eq : i = ⟨4, by omega⟩ := Fin.ext choice
        exact nr (eq ▸ same)) (fun missing => by simp [lookup] at missing)
  exact ⟨pre, unchanged.trans lookup, .stutter rfl⟩

private theorem openRawLegOwner
    {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) :
    (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 40 := by
  refine ⟨?_, (rawLeg_frame pf hi room run).stack⟩
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  cases side
  all_goals simp only [rawLegOp, debitLegRaw, creditLegRaw] at run
  all_goals
    have h := run
    ctx_peel h
    split at h
    all_goals
      ctx_peel h
      obtain ⟨_, _, _, _, finish, _⟩ := syncLegMargins_spec pf hi cur _ t c.rd c.rm c.rh c.rl
        (StackRoom.of_sp_eq room (by
          simp only [Leg.add_rawBasis, Leg.set_rawBasis, Leg.set_side, Leg.set_entryK,
            Market.add_activeLegs, Market.sub_activeLegs] at *
          grind only [→ storeU8_sp, → storeU64_sp, → addU64AtErr_sp, → subU64At_sp])) h
      simpa only using congrArg PortfolioHeader.owner finish.rh

open TypedLiqPhases TypedLiqId TypedLiqMode1

private theorem openDebitFreeOwner
    {d m p i raw cur : Ptr} {s t : SvmState} (pf : PFrame d m p)
    (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : debitFreeK m p i raw cur s = .ok () t) :
    (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 40 := by
  obtain ⟨_, mid, debit, free⟩ := (bind_ok_iff ..).mp run
  obtain ⟨owner, step⟩ := openRawLegOwner (side := none) pf hi room debit
  have facts := freeLegIfEmpty_pres pf hi free
  exact ⟨(congrArg PortfolioHeader.owner facts.2.2.1).trans owner,
    StackStep.of_sp step facts.2.2.2.2.2.2.1⟩

private theorem openMode0Owner
    {d m p i raw cur : Ptr} {side : UInt8} {s t : SvmState} (pf : PFrame d m p)
    (hi : i.toNat < 8) (room : StackRoom s 104)
    (run : mode0Phase m p i side raw cur s = .ok () t) :
    (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 104 := by
  replace run := bind_loadU8_ok run
  rw [← ite_bind_solana, ← ite_bind_solana] at run
  obtain ⟨_, mid, call, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨step, kept⟩ : StackStep s mid 64 ∧ Q2 d m p s mid :=
    IdK.run (hr := fun _ => room.mono (by omega)) (hok := call) (by
      have c := cl2 pf
      apply IdK.mono
      unfold adlActive proportionalOiForRawU64 deriveAdlU64
      ikunf
      repeat' first
      | exact close_idk_long pf _ _
      | exact close_idk_short pf _ _
      | ik2s
      | omega)
  obtain ⟨owner, finish⟩ := openDebitFreeOwner pf hi
    (step.room_after (need := 40) room) tail
  have header : PortfolioHeader.read mid p = PortfolioHeader.read s p := by
    refine PortfolioHeader.read_eq_of_mem_agree (pf.vp.mono (by decide)) fun x hx =>
      (kept x (Or.inl ?_)).symm
    exact inSpan_mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) _) hx
  exact ⟨owner.trans (congrArg PortfolioHeader.owner header), (step.trans finish).mono (by omega)⟩

private theorem openMode1Owner
    {dex mkt pfl lq : AccountView} {i : UInt64} {s t : SvmState}
    {side : UInt8} {raw cur mid fresh oi : UInt64}
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr) (hi : i.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr pfl.dataPtr lq.dataPtr mkt.keyPtr)
    (room : StackRoom s 456)
    (run : mode1Rest dex mkt pfl lq side raw cur mid fresh i oi s = .ok () t) :
    (PortfolioHeader.read t pfl.dataPtr).owner = (PortfolioHeader.read s pfl.dataPtr).owner ∧
      StackStep s t 456 := by
  have total := mode1_rest pf hi tf room run
  refine ⟨?_, total.2.2.1⟩
  obtain ⟨_, s4, alloc, tail⟩ := (bind_ok_iff ..).mp (bind_require_ok run).2
  obtain ⟨bound, _, _, _, frame4⟩ :=
    findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW s s4 alloc
  obtain ⟨_, active, _, _, _, _, sp4, _⟩ := findOrAllocLegSlot_pres tf.pf _ _ alloc
  have room4 := room.of_sp_eq sp4
  obtain ⟨_, s6, settle, tail⟩ :=
    (bind_ok_iff ..).mp (bind_require_ok (bind_loadU8_ok tail)).2
  obtain ⟨_, _, _, active6, _, _, step6, _⟩ :=
    settleAndRefreshLeg_pres tf.pf bound cur active (room4.mono (by omega)) settle
  have room6 := step6.room_after (need := 400) room4
  obtain ⟨_, s7, credit, tail⟩ := (bind_ok_iff ..).mp tail
  have effect := creditLegRaw_pres tf.pf bound side raw cur (active6 ▸ active)
    (room6.mono (by omega)) credit
  have room7 := effect.2.2.2.2.2.2.1.room_after (need := 360) room6
  obtain ⟨_, s8, im, tail⟩ := (bind_ok_iff ..).mp tail
  obtain ⟨frame8, step8⟩ := requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  have frame : MemStackOr s s8 (PflFoot dex.dataPtr mkt.dataPtr lq.dataPtr) :=
    ((frame4.trans_same ((o13_settle_cert tf.pf bound (room4.mono (by omega)) active settle).1).1).trans_same
      (creditLegRaw_preserves_inv tf.pf bound s6 s7 (room6.mono (by omega)) credit).2.2.2).trans_same
      (frame8.weaken fun _ hit => hit.elim)
  have header := (pfl_read_frame pf frame (pflFoot_disj pf tf.disj)).1
  obtain ⟨owner, _⟩ := openDebitFreeOwner pf hi (step8.room_after (need := 40) room7) tail
  exact owner.trans (congrArg PortfolioHeader.owner header)


open TypedTradeWire2 TypedLiqEnv4 LeanSVM.Verify.SplTokenSpecs

private theorem openFeeQuiet {α : Type} {op : SolanaM α} {s t u : SvmState} {a : α}
    (md : TypedLiqMeta.MPq s t ∧ t.stackSp = s.stackSp) (pres : SvmMetaPres op)
    (priv : TypedLiqMeta.PrivPres op) (run : op t = .ok a u) (same : u.stackSp = t.stackSp) :
    TypedLiqMeta.MPq s u ∧ u.stackSp = s.stackSp :=
  ⟨md.1.trans (.of_pres pres priv run), same.trans md.2⟩

private theorem openFeeReadback
    {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap)
    (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ (sD : SvmState) (H' : PortfolioHeader) (L' : Leg),
      Ctx s sD d m p (legPtrAt p slotIdx) (feeDex (Dex.read s d) liqFee) (Market.read s m) H' L' ∧
      H'.owner = (PortfolioHeader.read s p).owner ∧ H'.magic = (PortfolioHeader.read s p).magic ∧
      H'.dex = (PortfolioHeader.read s p).dex ∧
      L'.active = (Leg.read s (legPtrAt p slotIdx)).active ∧
      H'.capital.toNat + (feeFreeOf liqFee freeCap).toNat = freeCap.toNat ∧
      H'.totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      L'.lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat = legLock.toNat ∧
      liqFee.toNat ≤ (Dex.read s d).totalCapital.toNat ∧ liqFee.toNat ≤ (Dex.read s d).vaultBalance.toNat ∧
      TypedLiqMeta.MPq s sD ∧ sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  have f := pf.leg hi
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)
  unfold liqFeeBlock at h
  refine if hp : liqFee > 0 then Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hp, ?_⟩ else
    Or.inl ⟨u64_eq_zero_of_not_pos hp, ((pure_ok_iff ..).mp (by simpa only [hp, ↓reduceIte] using h)).2⟩
  unfold feeFreeOf
  have hff := minU_toNat liqFee freeCap
  unfold minU at hff
  have md : TypedLiqMeta.MPq s s ∧ s.stackSp = s.stackSp := ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  by_cases hf : (if liqFee < freeCap then liqFee else freeCap) > 0
  all_goals by_cases hl : liqFee - (if liqFee < freeCap then liqFee else freeCap) > 0
  all_goals simp only [hp, hf, hl, ↓reduceIte] at h
  iterate 2
    setH PortfolioHeader.read_after_set_capital
    have md := openFeeQuiet md (SvmMetaPres.st64 _ _ _) (TypedLiqMeta.PrivPres.st64 _ _ _) hk (storeU64_sp hk)
    rotate_left
  iterate 2
    setL Leg.read_after_set_lockedMm
    have md := openFeeQuiet md (SvmMetaPres.st64 _ _ _) (TypedLiqMeta.PrivPres.st64 _ _ _) hk (storeU64_sp hk)
    sbH PortfolioHeader.read_after_sub_totalLockedMm
    have md := openFeeQuiet md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    rotate_left 2
  all_goals
    sbD Dex.read_after_sub_totalCapital
    have md := openFeeQuiet md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    sbD Dex.read_after_sub_vaultBalance
    have md := openFeeQuiet md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    getD Dex.get_decimals_ok_iff
    getD Dex.get_vaultBump_ok_iff
    refine ⟨_, _, _, c, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ‹_›, ‹_›, md.1, md.2, h⟩
    all_goals u64_arith

private theorem openFeeCpi
    {w : TypedWorld} {c metas signers ix} {b : TxSlotBundle c metas signers ix w.progId 7}
    {cpi : VerifyCpiHandler} {sD sFee : SvmState} {amount : UInt64} {decimals bump : UInt8}
    (hnd : ∀ i, b.nonDup i = true) (policy : CpiPolicyAgave w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (frame : MemStackOr b.sPre sD (dirtyData b ([0, 1, 2] : List (Fin 7))))
    (runtime : sD.cpiHandler = cpi ∧ sD.callerProgramId = pubkeyToBytes w.progId ∧
      sD.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (room : StackRoom sD 904) (token : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId)
    (run : LeanSVM.CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4)
      (b.slotPtr 3) (b.slotPtr 5) amount decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) bump sD = .ok () sFee) :
    MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) ∧
    StackRoom sFee 456 ∧
    (∀ j : Fin 7, j = 3 ∨ j = 5 → IsPflAcct w.progId (b.acct j) → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x →
      sFee.mem x = sD.mem x) := by
  have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
    (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
  have hb := room.mono (by decide : 449 ≤ 904)
  have pol : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
    rwa [runtime.1, runtime.2.1, bytesToPubkey_pubkeyToBytes]
  have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i)
    (b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i))
  rcases token with token | token
  · let slots : TransferSlots b :=
      ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, token⟩
    have ctx := TransferContext.of_bundle slots frame
    obtain ⟨out, cpiFrame, _, stackEq, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec pol hb
      (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
      (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) run
    refine ⟨(fun x hx => transfer_slotFrame (hnd 5) (hnd 3) out.frame x
      (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))),
      StackStep.room_after (need := 456) (k := 448) room
        ⟨Nat.le_of_eq ((congrArg UInt64.toNat stackEq).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm, cpiFrame.spLe⟩, ?_⟩
    obtain ⟨_, _, _, _, src, dst, _⟩ := out.pre
    have z5 := (readAccDataLen_of_dataFrame frame (hnd 5)).symm.trans (congrArg UInt64.toNat src)
    have z3 := (readAccDataLen_of_dataFrame frame (hnd 3)).symm.trans (congrArg UInt64.toNat dst)
    intro j choice live
    have size : (b.acct j).data.size = 165 := choice.elim (· ▸ z3) (· ▸ z5)
    exact False.elim ((by decide : (165 : Nat) ≠ portfolioLayout.totalSize.toNat)
      (size.symm.trans live.2.1))
  · obtain ⟨stackEq, _, _, foot, keep, _, _⟩ := TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame
      b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
      policy w.hProgNe2022 frame runtime.1 runtime.2.1 runtime.2.2 hb.1 hb.2
      (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
      ((hdr 6).1.trans token) run
    refine ⟨(fun x hx => foot x (Nat.le_of_not_lt fun h => hx (.inr (.inr h)))
      fun h => hx (.inr (.inl h))), StackStep.room_after (need := 456) (k := 448) room
        ⟨Nat.le_of_eq ((congrArg UInt64.toNat stackEq).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
        Nat.le_trans (Nat.le_of_eq ((congrArg UInt64.toNat stackEq).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1)))) (Nat.sub_le _ _)⟩, ?_⟩
    have keep := tok22_transferSigned_preserves_non22_slot b hnd
      (src := 5) (dst := 3) (mint := 4) (auth := 5) frame h22 runtime.1 hb.1 hb.2
      ((hdr 6).1.trans token) run
    intro j _ live
    apply keep j
    rw [(hdr j).2.1, live.1]
    exact w.hProgNe2022

private theorem openFeeStage
    {w : TypedWorld} {c metas signers ix} {b : TxSlotBundle c metas signers ix w.progId 7}
    {cpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock fee idx : UInt64}
    (P : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (policy : CpiPolicyAgave w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (hi : idx.toNat < 8) (room : StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi cpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (locked : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) idx)).lockedMm = lock)
    (metadata : TypedLiqMeta.MPq (b.sPreCpi cpi) sFeeIn) (bound : fee.toNat ≤ cap.toNat + lock.toNat)
    (vm : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi cpi) = .ok () (b.sPreCpi cpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx) cap lock fee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) :
    MemStackOr (b.sPreCpi cpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat) ∧
    StackRoom sFee 456 ∧ DMId (b.sPreCpi cpi) sFee (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
    (PortfolioHeader.read sFee (b.dataPtr 2)).owner = (PortfolioHeader.read sFeeIn (b.dataPtr 2)).owner ∧
    (∀ j : Fin 7, j = 3 ∨ j = 5 → IsPflAcct w.progId (b.acct j) → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x →
      sFee.mem x = b.sPre.mem x) := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd P
  have preKeep {t : SvmState}
      (frame : MemStackOr b.sPre t (dirtyData b ([0, 1, 2] : List (Fin 7))))
      (j : Fin 7) (choice : j = 3 ∨ j = 5) {x : Ptr}
      (hx : inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x) :
      t.mem x = b.sPre.mem x := by
    apply mem_clean (ds1 := []) (frame.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl ?_)
      (Nat.le_refl _) (open_full_span_sub_slot b (hnd j) hx)
    rcases choice with rfl | rfl
    all_goals decide
  rcases openFeeReadback pf hi _ _ fee _ _ _ _ _ capital locked bound run with
    ⟨_, rfl⟩ | ⟨_, sD, H, L, ctx, own, magic, dex, _, _, _, _, _, _, runtime, stackEq, cpiRun⟩
  · exact ⟨prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), room.mono (by omega),
      cert.2.1, rfl, fun j choice _ x hx => preKeep prefixFrame j choice hx⟩
  · have frame := prefixFrame.trans_same ((ctx.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd P)
    obtain ⟨tok, _, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd vm
    obtain ⟨mem, roomFee, keep⟩ := openFeeCpi hnd policy h22 frame
      ⟨runtime.1.trans metadata.1, runtime.2.trans (metadata.2.trans
        (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2), runtime.3.trans metadata.3⟩
      (room.of_sp_eq stackEq) tok cpiRun
    have clear (i : Fin 7) (clean : i.val ∉ ([5, 3] : List Nat)) {sz : UInt64}
        (fit : sz.toNat ≤ (b.acct i).data.size) (x : Ptr) (hx : inSpan (b.dataPtr i.val) sz x) :
        ¬ (b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
      have r := FrameAuto.slot_data_span (hnd i) (Nat.le_add_right_of_le fit)
      slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) clean
        ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) ∘ Or.imp_left Or.inr
    have eD := Dex.read_eq_of_memStackOr pf.vd mem (clear 0 (by decide) (size_le P.hD P.szD))
    have eM := Market.read_eq_of_memStackOr pf.vm mem (clear 1 (by decide) (size_le P.hM P.szM))
    have eH := (pfl_read_frame pf mem (clear 2 (by decide) (size_le P.hP P.szP))).1
    exact ⟨(frame.trans mem).weaken (fun _ h => h.elim
      (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)), roomFee,
      cert.2.1.trans (DMId.trans ⟨ctx.rd ▸ rfl, ctx.rm ▸ rfl, ctx.rm ▸ rfl,
        ctx.rh ▸ magic, ctx.rh ▸ dex⟩ (dmid_of_reads eD eM eH)),
      (congrArg PortfolioHeader.owner eH).trans ((congrArg PortfolioHeader.owner ctx.rh).trans own),
      fun j choice live x hx => (keep j choice live x hx).trans (preKeep frame j choice hx)⟩


private theorem openLiqLt3 {j : Nat} (h : j ∈ [0, 1, 2]) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

private theorem openFeeAgree6 {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFee : SvmState}
    (foot : MemStackOr (b.sPreCpi hCpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (hnd : ∀ i, b.nonDup i = true)
    (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) : sFee.mem x = (b.sPreCpi hCpi).mem x := by
  have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
  have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
      x.toNat < (b.slotPtr 6).toNat := by
    obtain ⟨j, mem, ndj, _, stop⟩ := hit
    have mono := slotPtr_mono b (Nat.le_of_lt (earlier j mem)) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
    have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
    change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
    omega
  exact foot x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
    above), not_or.mpr ⟨fun hit => Nat.not_lt_of_ge hx (hit.elim
      (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => Nat.lt_trans (openLiqLt3 hj) (by decide))
        (b.inDirtyDataSlots_sub_inDirtySlots ⟨⟨j, Nat.lt_trans (openLiqLt3 mj) (by decide)⟩, mj, hnd _, hit⟩))
      (below fun j hj => (by simpa using hj : j = 5 ∨ j = 3).elim (fun h => h ▸ by decide) (fun h => h ▸ by decide))),
      Nat.not_lt_of_ge above⟩⟩)

private theorem openTakeoverExcludes
    {w : TypedWorld} {c metas signers ix ownerKey pKey} {cpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix w.progId 7} {sFee : SvmState}
    {n : UInt64} {lo : AccountView} {b8 : TxSlotBundle c metas signers ix w.progId 8}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (hNoSign : ownerKey ∉ signers)
    (num : Input.numAccounts ACC_MEM_LO (b.sPreCpi cpi) = .ok n (b.sPreCpi cpi))
    (nine : 9 ≤ n) (ag : ∀ x, (b.slotPtr 6).toNat ≤ x.toNat → sFee.mem x = (b.sPreCpi cpi).mem x)
    (cursor7 : AccountView.nextCursor (b8.slotPtr 7) sFee = .ok lo sFee)
    (guards : TakerGuards (b.slotPtr 0) (b.slotPtr 2) (b8.slotPtr 7) lo b.progIdPtr sFee)
    (ts : TakerSlots b8 sFee) : b8.key 7 ≠ pKey := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix w.progId cpi b.hB
  have h9 : 9 ≤ metas.length := by
    have bound := UInt64.le_iff_toNat_le.mp nine
    have count := ((rawLoadU64_ok_iff ..).mp num).1.trans hv.numAccsEq
    rw [count, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, txAccSpecs_length] at bound
    exact bound
  have mem : MemStackOr (b.sPreCpi cpi) sFee (fun x => x.toNat < (b.slotPtr 6).toNat) :=
    fun x hx => ag x (Nat.le_of_not_lt (hx ∘ Or.inr))
  have cursor := MemStackOr.validInput_cursor_readback hv mem (idx := 7)
    (txAccSpecs_length .. ▸ (by omega : 7 < metas.length))
    (fun x hx hw => absurd hw (Nat.not_lt.mpr
      (Nat.le_trans (slotPtr_mono b (by decide : 6 ≤ 7) (by omega)) hx.1)))
  cases cursor7.symm.trans cursor.1
  obtain ⟨_, ndOwner, signed, _, _, _, _, own⟩ := guards
  have cursor8 := MemStackOr.validInput_cursor_readback hv mem (idx := 8)
    (txAccSpecs_length .. ▸ (by omega : 8 < metas.length))
    (fun x hx hw => absurd hw (Nat.not_lt.mpr
      (Nat.le_trans (slotPtr_mono b (by decide : 6 ≤ 8) (by omega)) hx.1)))
  have nd8 := cursor8.2.2.2.1.mp ((requireNonDup_ok_iff ..).mp ndOwner).1
  let all := fullBundle b.hB w.progId
  have canonical : all.nonDup ⟨8, by omega⟩ = true := by
    change !((txAccSpecs c metas signers)[8]'_).isDup = true
    rw [nd8]
    rfl
  have header : AccMemUnchanged all.sPre sFee (all.slotPtr 8) 88 :=
    fun x hx => (ag x (Nat.le_trans (slotPtr_mono b (by decide : 6 ≤ 8) (by omega)) hx.1)).symm
  have info := all.slot_hdr_info_of_unchanged canonical header
  have valid8 : SpanValid (all.slotPtr 8) 88 := by
    have low := (all.slot_info canonical).1
    have high := (all.slot_info canonical).2.1
    change (all.slotPtr 8).toNat + 88 + (all.acct ⟨8, by omega⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at high
    exact ⟨Nat.le_trans (by decide) low, by
      change (all.slotPtr 8).toNat + 88 < 2 ^ 64
      omega⟩
  have signerEq := header.readU8 valid8 (off := ABI.accIsSignerOffset) (by decide)
  have signedKey : all.key ⟨8, by omega⟩ ∈ signers :=
    (all.slot_info canonical).2.2.2.2.2.2.2.1.mp
      (fun hz => ((requireSigner_ok_iff ..).mp signed).1 (signerEq.symm.trans hz))
  obtain ⟨a, old, _, hdr, _⟩ := ts.account
  have authority := (congrArg PortfolioHeader.owner hdr).trans
    (((PortfolioHeader.require_owner_ok_iff ..).mp own).1.trans info.1)
  intro same
  obtain ⟨pre, lookup, _, _, owner⟩ := hOpen
  have eq := Option.some.inj ((same ▸ old).symm.trans lookup)
  exact hNoSign ((owner.symm.trans (eq ▸ authority)) ▸ signedKey)

private theorem openLiquidationTail
    {w : TypedWorld} {c metas signers ix ownerKey pKey} {cpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix w.progId 7} {sFee post : SvmState}
    {n sf raw cur mid fresh idx : UInt64} {mode side : UInt8}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (hNoSign : ownerKey ∉ signers)
    (P : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hi : idx.toNat < 8)
    (num : Input.numAccounts ACC_MEM_LO (b.sPreCpi cpi) = .ok n (b.sPreCpi cpi))
    (foot : MemStackOr (b.sPreCpi cpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (room : StackRoom sFee 456)
    (tail : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n sf
      mode side raw cur mid fresh idx sFee = .ok () post) :
    ∃ ex : List Nat, MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ ex)) ∧
      (∀ j ∈ ex, j = 7) ∧ (∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ pKey) ∧
      DMId sFee post (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
      (PortfolioHeader.read post (b.dataPtr 2)).owner = (PortfolioHeader.read sFee (b.dataPtr 2)).owner := by
  by_cases mode1 : mode = 1
  · subst mode
    obtain ⟨nine, lq, lo, cursor, cursor7, guards, oi, rest⟩ :=
      liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have feeHdr : AccMemUnchanged b.sPre sFee (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
        (by decide) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB cpi b hnd (openFeeAgree6 foot hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr).1 num nine pf (size_le P.hD P.szD)
        (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    have excluded := openTakeoverExcludes hOpen hNoSign num nine (openFeeAgree6 foot hnd) cursor7 guards ts
    obtain ⟨oQ, oldQ, typedQ, _, _⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨out, _⟩ := mode1_rest pf hi ts.frame room rest
    have victim {x : Ptr} (hit : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
      exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
    exact ⟨[7], out.2.2.2.weaken (fun x hx => hx.elim victim fun h =>
      h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
        (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ))),
      fun _ => List.mem_singleton.mp, fun j hj mem => (List.mem_singleton.mp mem) ▸ excluded,
      out.1, (openMode1Owner pf hi ts.frame room rest).1⟩
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ idx mode1] at tail
    obtain ⟨ident, _, frame, _, _⟩ := mode0_id_frame_gsum pf hi side raw cur (room.mono (by omega)) tail
    exact ⟨[], frame.weaken (fun _ h => dirty_lift (pflFoot_inDirty b hnd P h)), nofun, nofun,
      ident, (openMode0Owner pf hi (room.mono (by omega)) tail).1⟩


private theorem openLiquidationOther
    {w : TypedWorld} {c metas signers ix ownerKey pKey} {cpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix w.progId 7} {sFee post : SvmState} {pre : ChainAcct}
    {ex : List Nat}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (lookup : c.accts pKey = some pre)
    (hnd : ∀ i, b.nonDup i = true) (ne0 : pKey ≠ b.key 0) (ne1 : pKey ≠ b.key 1)
    (ne2 : pKey ≠ b.key 2)
    (foot : MemStackOr (b.sPreCpi cpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (keep : ∀ j : Fin 7, j = 3 ∨ j = 5 → IsPflAcct w.progId (b.acct j) → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x →
      sFee.mem x = b.sPre.mem x)
    (tail : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ ex)))
    (ex7 : ∀ j ∈ ex, j = 7)
    (extra : ∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ pKey) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
  by_cases token : pKey = b.key 3 ∨ pKey = b.key 5
  · obtain ⟨j, choice, same⟩ : ∃ j : Fin 7, (j = 3 ∨ j = 5) ∧ pKey = b.key j :=
      token.elim (fun h => ⟨3, .inl rfl, h⟩) (fun h => ⟨5, .inr rfl, h⟩)
    have original : b.acct j = pre := acctOrEmpty_eq_of_lookup (same ▸ lookup)
    obtain ⟨old, oldLookup, live, _⟩ := hOpen
    cases Option.some.inj (oldLookup.symm.trans lookup)
    have committed : (commitTx c metas signers post).accts pKey = some pre := by
      apply commitTx_acct_unchanged_of_mem_agree c metas signers ix w.progId post pKey pre b.hB lookup
      intro k hk key ndk _ x hx
      have equal : k = j.val := txAccSpecs_nonDup_unique c metas signers hk
        (Nat.lt_of_lt_of_le j.isLt b.hLen) ndk (b.hNonDup j (hnd j)) (key.trans same)
      subst k
      have inside : inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x := original ▸ hx
      have clean : j.val ∉ [0, 1, 2] ++ ex := by
        intro hit
        rcases List.mem_append.mp hit with hit | hit
        · have small := openLiqLt3 hit
          rcases choice with rfl | rfl
          all_goals omega
        · have seven := ex7 _ hit
          rcases choice with rfl | rfl
          all_goals omega
      have afterFee := mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
        (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl clean)
        (Nat.le_refl _) (open_full_span_sub_slot b (hnd j) inside)
      exact afterFee.trans (keep j choice (original ▸ live) x inside)
    exact ⟨pre, committed, .stutter rfl⟩
  · have dataKeys (j : Nat) (hj : j < metas.length) (mem : j ∈ [0, 1, 2] ++ ex) :
        (metas[j]'hj).key ≠ pKey := by
      rcases List.mem_append.mp mem with mem | mem
      · rcases (by simpa using mem : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact Ne.symm ne0
        · exact Ne.symm ne1
        · exact Ne.symm ne2
      · exact extra j hj mem
    have committed : (commitTx c metas signers post).accts pKey = some pre := by
      apply commitTx_acct_unchanged_of_mem_agree c metas signers ix w.progId post pKey pre b.hB lookup
      intro j hj key nd _ x hx
      have info := serializeTx_slot_info c metas signers ix w.progId b.hB hj nd
      have original : c.acctOrEmpty (metas[j]'hj).key = pre :=
        acctOrEmpty_eq_of_lookup (key ▸ lookup)
      have clean : j ∉ [0, 1, 2] ++ ex := fun hit => dataKeys j hj hit key
      have feeClean : j ∉ [5, 3] := by
        intro hit
        rcases (by simpa using hit : j = 5 ∨ j = 3) with rfl | rfl
        · exact token (.inr key.symm)
        · exact token (.inl key.symm)
      have bound := info.2.1
      rw [original] at bound
      have offset : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 :=
        u64_add_toNat_noWrap (by
          change (b.slotPtr j).toNat + 40 < 2 ^ 64
          change (b.slotPtr j).toNat + 88 + pre.data.size + _ < 2 ^ 64 at bound
          omega)
      have span : inSpanNat (b.slotPtr j) (88 + pre.data.size) x := by
        change inSpanNat (b.slotPtr j + 40) (48 + pre.data.size) x at hx
        unfold inSpanNat at hx ⊢
        rw [offset] at hx
        omega
      have fit : 88 + pre.data.size ≤ 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size :=
        original ▸ Nat.le_refl _
      have feeKeep := mem_clean foot hj nd feeClean
        (Or.inl fun hit => clean (List.mem_append_left ex hit)) fit span
      have tailKeep := mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
        hj nd nofun (Or.inl clean) fit span
      exact tailKeep.trans feeKeep
    exact ⟨pre, committed, .stutter rfl⟩

/-- Compiled liquidation preserves other open portfolios and gives the victim its exact
liquidation rule, including the trigger, exact fee, and preserved portfolio identity. -/
theorem open_liquidate_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (run : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId cpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, idx,
    cur, mid, sf, fresh, sIn, sSettle, sFresh, parsed⟩ := liq_prefix_state room0
      (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
        (liquidation_accounts bounds cpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, _, _, hi, _, _, _, input, loc, settle, refresh, steps, _,
    fee, feeIn, feeOut, feeStep, metadata, bound, _, feeRun, tailRun⟩ := parsed
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts bounds cpi unpack checks md pd
  have roomIn : StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1)
    fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, _, _⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := refresh.1.trans_same feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨foot, roomOut, identity, feeOwner, keep⟩ := openFeeStage P pf hnd policy h22 hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs idx hi)) metadata bound vm feeRun
  obtain ⟨ex, tail, ex7, extra, tailId, tailOwner⟩ :=
    openLiquidationTail hOpen hNoSign P pf hnd hi num foot roomOut tailRun
  obtain ⟨old, oldLookup, live, _⟩ := id hOpen
  cases Option.some.inj (oldLookup.symm.trans lookup)
  have ne0 : pKey ≠ b.key 0 := by
    intro eq
    have same := Option.some.inj ((eq ▸ lookup).symm.trans P.hD)
    exact (by decide : MAGIC_DEX ≠ MAGIC_PORTFOLIO) (P.magD.symm.trans (same ▸ live.2.2))
  have ne1 : pKey ≠ b.key 1 := by
    intro eq
    have same := Option.some.inj ((eq ▸ lookup).symm.trans P.hM)
    exact (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO) (P.magM.symm.trans (same ▸ live.2.2))
  by_cases target : pKey = b.key 2
  · have victimEq : pre = b.acct 2 := (acctOrEmpty_eq_of_lookup (target ▸ lookup)).symm
    have hdrFee : AccMemUnchanged b.sPre feeOut (b.slotPtr 2) 88 := fun _ hx =>
      (mem_clean foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 2 (hnd 2))
        (by decide) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    have hdrTail : AccMemUnchanged feeOut post (b.slotPtr 2) 88 := fun _ hx =>
      (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
        (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 2 (hnd 2)) nofun (Or.inr rfl)
        (Nat.le_add_right _ _) hx).symm
    have rb := (readback_of_header ⟨hnd 2, P.wP⟩ (fun x hx => (hdrFee x hx).trans (hdrTail x hx))).1
    have size : (b.acct 2).data.size = portfolioLayout.totalSize.toNat :=
      (congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hP)).trans P.szP
    obtain ⟨read, _⟩ := rb.readArray portfolioLayout (Nat.le_of_eq size.symm)
    change pflOf _ = PortfolioHeader.read post (b.dataPtr 2) at read
    have before : pflOf pre = PortfolioHeader.read (b.sPreCpi cpi) (b.dataPtr 2) := by
      rw [victimEq, show b.acct 2 = P.oP from acctOrEmpty_eq_of_lookup P.hP]
      exact P.rdP.trans (dmp_hdr_mem (b.sPreCpi_mem cpi) _).symm
    have owner := tailOwner.trans (feeOwner.trans ((congrArg PortfolioHeader.owner header).trans
      ((openSettlementSettleOwner pf hi settle roomIn).1.trans
        (congrArg PortfolioHeader.owner (pfl_read_frame pf input.1 (fun _ _ bad => bad)).1))))
    have totalId := identity.trans tailId
    have rules := liquidateTransactionRules room0
      (fun _ _ _ _ _ _ _ _ _ parsed _ => by
        cases unpack.symm.trans parsed
        exact pf) run
    obtain ⟨d, m, v, l, mi, va, tp, sl, pr, mo, si, nn, rq, raw, i, cu, mm, short, fr,
      sin, ss, sd, sfresh, head, qtyBinding, rawBinding, extras, _⟩ := rules
    refine ⟨_, target ▸ rb.lookup, .liquidation b victimEq run rb.lookup
      ⟨d, m, v, l, mi, va, tp, sl, pr, mo, si, nn, rq, raw, i, cu, mm, short, fr,
        sin, ss, sd, sfresh, head, qtyBinding, rawBinding, extras⟩ ?_⟩
    exact ⟨rb.owner_eq.trans (congrArg ChainAcct.owner victimEq.symm),
      rb.data_size_eq.trans (congrArg (fun a : ChainAcct => a.data.size) victimEq.symm),
      (congrArg PortfolioHeader.magic read).trans (totalId.2.2.2.1.trans
        (congrArg PortfolioHeader.magic before).symm),
      (congrArg PortfolioHeader.dex read).trans (totalId.2.2.2.2.trans
        (congrArg PortfolioHeader.dex before).symm),
      (congrArg PortfolioHeader.owner read).trans (owner.trans
        (congrArg PortfolioHeader.owner before).symm)⟩
  · exact openLiquidationOther hOpen lookup hnd ne0 ne1 target foot keep tail ex7 extra

#print axioms open_liquidate_delta

private theorem openMatcherAuthorization
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∀ b : TxSlotBundle c metas signers ix w.progId 6,
      b.key 1 ≠ pKey ∧ (b.key 3 = pKey → (pflOf pre).matcherCtx ≠ Pubkey.zero) := by
  obtain ⟨old, oldLookup, _, _, owner⟩ := hOpen
  cases Option.some.inj (oldLookup.symm.trans lookup)
  obtain ⟨b, _, _, _, signed, taker, lp, _⟩ :=
    TypedTradeAndLiqSpecs.handleTradeWithMatcher_auth_spec bounds cpi run
  intro other
  change b.key 1 ≠ pKey ∧ (b.key 3 = pKey → (pflOf pre).matcherCtx ≠ Pubkey.zero)
  constructor
  · intro eq
    obtain ⟨t, ht, _, own⟩ := taker
    rw [eq, lookup] at ht
    cases Option.some.inj ht
    exact hNoSign ((owner.symm.trans own) ▸ signed)
  · intro eq
    obtain ⟨l, hl, _, _, enabled⟩ := lp
    rw [eq, lookup] at hl
    cases Option.some.inj hl
    exact enabled

private theorem ownerSetupClock {α : Type} {k : UInt64 → SolanaM α} {r : α} {s s' : SvmState}
    (room : StackRoom s 41) (h : (Percolator.Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have run := (kernelClock_iff ..).mp clock
  exact ⟨mid, SvmMetaPres.getClockSlot.cpiHandler run, SvmMetaPres.getClockSlot.callerProgramId run,
    ⟨mem, stack.2, slotEq⟩, stack, rest⟩

open LeanSVM.Input LeanSVM.CPI FrameAuto HandlerAuto TxCommitAuto CpiInvokeAuto in
private theorem openMatcherSetup {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
    {f : Ptr → Ptr → Ptr → SolanaM α} (hSp : s.stackSp = STACK_MEM_HI)
    (h : (do
      let curSlot ← Core.Kernels.getClockSlot
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2
      storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← PortfolioHeader.get_capital lp)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 seq
      storeU64 ctxBuf 0 a0
      storeU64 ctxBuf 8 a1
      storeU64 ctxBuf 16 a2
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k8.toUInt64
      storeU64 ctxBuf 48 curSlot
      f mktArr reqBuf ctxBuf) s = .ok r t) :
    ∃ mktArr reqBuf ctxBuf u, f mktArr reqBuf ctxBuf u = .ok r t ∧
      u.stackSp = ctxBuf ∧ u.cpiHandler = s.cpiHandler ∧
      STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
      reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
      TypedTradeWire3.MemBelowBoundOr STACK_MEM_HI.toNat s u (fun _ => False) ∧ u.readU8 (reqBuf + 0) = 2 ∧
      u.readU64 (ctxBuf + 8) = a1 ∧ u.readU64 (ctxBuf + 24) = mktArr ∧ u.readU64 (ctxBuf + 32) = reqBuf ∧
      u.readU64 (ctxBuf + 40) = k8.toUInt64 := by
  have hRoom : StackRoom s 576 := by
    rw [StackRoom, hSp]
    decide
  svm_symexec h using [ownerSetupClock]
  have hsp : s₁₆.stackSp = ctxBuf ∧ s₁₆.cpiHandler = s₁.cpiHandler := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨mktArr, reqBuf, ctxBuf, s₁₆, h, hsp.1, hsp.2.trans hgetClockSlot,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · rw [← hSp]
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals try svm_frame_close
  all_goals
    have e2 : s₂.stackSp.toNat = mktArr.toNat := congrArg (fun t => t.stackSp.toNat) hs₂
    have e3 : s₃.stackSp.toNat = reqBuf.toNat := congrArg (fun t => t.stackSp.toNat) hs₃
    have h1 := hSp ▸ hF₁.spLe
    have h2 := hstack.1
    rw [hsp.1, hSp] at h2
    omega

open LeanSVM.Input LeanSVM.CPI FrameAuto HandlerAuto TxCommitAuto CpiInvokeAuto in
private theorem open_matcher_other_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (other : ∀ b : TxSlotBundle c metas signers ix w.progId 6, pKey ≠ b.key 3)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
  let progId := w.progId
  let hCpi := cpi
  let sPost := post
  have hB := bounds
  have hPol := policy
  have hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost := run
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix progId hCpi) ACC_MEM_LO
      (fullBundle hB progId).specs (UInt64.ofNat ix.size) := (fullBundle hB progId).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB progId).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  generalize (serializeTxWithCpi c metas signers ix progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB progId
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB progId i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  have hProg4Ne : b.key programSlot ≠ progId := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
    u64_arith
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  dsimp only [contextSlot] at h5Ge h5NW hMcSz
  have hMcOwnEq : mcAcct.owner = b.key programSlot := by
    rw [← show b.acct contextSlot = mcAcct from AgaveAuto.acctOrEmpty_eq_of_lookup hMcSome, ← hI5.2.2.1,
      ← b.lift_read_keyPtr hNd4]
    exact hkey_4
  rw [hSpLen] at hRun
  -- Middle: clock, request/context buffers, `prepMatcherOffersLoop_spec`, `matcherCall_spec`.
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, hBefC1, hBefC3, hBefC4, hBefC5⟩ := openMatcherSetup (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCpiWit, hCpiSp', hAfterMem, hAfterStack, hNotSpl⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) reqBuf
          (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
          .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) ∧
      b.key programSlot ≠ splTokenProgId := by
    rcases TypedTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      refine ⟨sAfter, hJp, Or.inl ⟨_, hBr⟩, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB progId (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (by
          rintro (hStk | ⟨j, hjM, _, _⟩)
          · omega
          · cases hjM)) (by assumption)
      exact matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega)
        (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
      exact matcherCall_spec programSlot contextSlot contextSlot contextSlot (Or.inl rfl) hNd4 hNd5 hPol
        (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
        hPrepMem hBr
  -- Tail: header validation, fresh context/args setup, settlement loop, frame lifting to `sPre`.
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, hStat, hSeq, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack, hSettleC1, hSettleC3,
    hSettleC4⟩ := op23_tail ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5]) :=
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans
      (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
  have h5DP : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  obtain ⟨hDOut, hP1Out, hP3Out, hMktsOut, hLoopMem, _, hImTrace⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64) (s := settlePre)
      (Nat.zero_le _) hk8Nat hMLen
      (by omega) (by omega) hMktHi
      (show (8 - 0) * 3368 ≤ _ by omega) (by omega)
      hSettleC1 hSettleC3 hSettleC4
      dex taker lp
      (fun j hj =>
        have ⟨_, _, market⟩ := hPrepMkts j (Nat.zero_le _) hj
        market) (fun j _ => hSettleMktArr j)
      hTail
  have hLoopStack := TypedTradeWire3.MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  have auth := (openMatcherAuthorization hOpen lookup hNoSign bounds run
    (mkCanonBundle bounds (by omega))).1
  have noLp := other (mkCanonBundle bounds (by omega))
  change b.key ⟨1, by omega⟩ ≠ pKey at auth
  change pKey ≠ b.key ⟨3, by omega⟩ at noLp
  obtain ⟨old, oldLookup, live, _⟩ := hOpen
  cases Option.some.inj (oldLookup.symm.trans lookup)
  have clash {j : Fin metas.length} {size : UInt64} {magic : UInt32}
      (o : Owned b j size magic) (different : size.toNat ≠ portfolioLayout.totalSize.toNat)
      (eq : b.key j = pKey) : False := by
    have original := Option.some.inj (lookup.symm.trans (eq ▸ o.old))
    exact different (o.is.2.1.symm.trans (original ▸ live.2.1))
  have memory := hSettleMemPre.trans_union hLoopStack
  have full : MemStackOr b.sPre sPost
      (b.inDirtySlots ([5] ++ (0 :: 1 :: 3 :: (List.range k8.toUInt64.toNat).map (6 + ·)))) :=
    memory.weaken fun _ hit => hit.elim
    (fun ⟨j, hj, rest⟩ => ⟨j, List.mem_append_left _ hj, rest⟩)
    (fun hit => (b.inDirtyDataSlots_sub_inDirtySlots hit).elim fun j rest =>
      ⟨j, List.mem_append_right _ rest.1, rest.2⟩)
  have committed : (commitTx c metas signers post).accts pKey = some pre := by
    refine (b.commitTx_untouched_of_memStackOr rfl full ?_ (notNew_of_present lookup)).trans lookup
    intro j nd eq hit
    rcases List.mem_append.mp hit with ctx | data
    · have same : j = contextSlot := Fin.ext (List.mem_singleton.mp ctx)
      subst j
      have original := Option.some.inj (lookup.symm.trans (eq ▸ hMcSome))
      exact hProg4Ne (hMcOwnEq.symm.trans (original ▸ live.1))
    · simp only [List.mem_cons] at data
      rcases data with hd | hl | hr | hm
      · exact clash dex (by decide) ((congrArg b.key (Fin.ext hd)).symm.trans eq)
      · exact auth ((congrArg b.key (Fin.ext hl)).symm.trans eq)
      · exact noLp (eq.symm.trans (congrArg b.key (Fin.ext hr)))
      · obtain ⟨i, hi, same⟩ := List.mem_map.mp hm
        obtain ⟨_, _, market⟩ := hPrepMkts i (Nat.zero_le _) (List.mem_range.mp hi)
        exact clash market (by decide) ((congrArg b.key (Fin.ext same)).trans eq)
  exact ⟨pre, committed, .stutter rfl⟩

private def OwnersKept (l r : Ptr) (s t : SvmState) : Prop :=
  (PortfolioHeader.read t l).owner = (PortfolioHeader.read s l).owner ∧
  (PortfolioHeader.read t r).owner = (PortfolioHeader.read s r).owner

private theorem OwnersKept.refl (l r : Ptr) (s : SvmState) : OwnersKept l r s s := ⟨rfl, rfl⟩

private theorem OwnersKept.trans {l r : Ptr} {s t u : SvmState}
    (first : OwnersKept l r s t) (second : OwnersKept l r t u) : OwnersKept l r s u :=
  ⟨second.1.trans first.1, second.2.trans first.2⟩

private theorem OwnersKept.swap {l r : Ptr} {s t : SvmState}
    (kept : OwnersKept l r s t) : OwnersKept r l s t := ⟨kept.2, kept.1⟩

private theorem ownersKept_of_frame {d m l r : Ptr} {s t : SvmState} {W : Ptr → Prop}
    (qf : QuadFrame d m l r) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (frame : SymExec.SymFrame W s t)
    (avoid : ∀ p, p = l ∨ p = r → ∀ x, inSpan (p + PortfolioHeader.ownerOff) 32 x → ¬ W x) :
    OwnersKept l r s t := by
  have kept (p : Ptr) (valid : SpanValid p PflOff.size) (choice : p = l ∨ p = r) :
      (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner := by
    change readPubkey t (p + PortfolioHeader.ownerOff) = readPubkey s (p + PortfolioHeader.ownerOff)
    have field := (valid.mono (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat)).field_noWrap
      (off := PortfolioHeader.ownerOff) (w := 32) (by decide)
    exact frame.readPubkey_preserved (by omega) field.2.1 (avoid p choice)
  exact ⟨kept l qf.pfL.vp (.inl rfl), kept r qf.pfS.vp (.inr rfl)⟩

private theorem ownersKept_lift {d m l r : Ptr} {s t : SvmState} {k : Nat}
    (qf : QuadFrame d m l r) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (own : (PortfolioHeader.read t l).owner = (PortfolioHeader.read s l).owner)
    (frame : AccountFrameAuto.StepFrame (TriWall d m l) k s t) :
    SymExec.SymFrame (QuadWall d m l r) s t ∧ StackStep s t k ∧ OwnersKept l r s t := by
  have other := (pfl_unchanged_of_memBelowSpOr qf high frame.mem).1
  exact ⟨frame.toSymFrame.weaken (fun _ hit => hit.elim Or.inl
    (fun hit => hit.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))),
    frame.stack, own, congrArg PortfolioHeader.owner other⟩

private theorem ownerFindLeg {s t : SvmState} {α : Type} {p mid : Ptr}
    {f : UInt64 → SolanaM α} {a : α}
    (run : (findLegLoop p mid 0 >>= f) s = .ok a t) :
    ∃ i, FirstRes (LegMatch s p mid) 0 i ∧ f i s = .ok a t := by
  obtain ⟨i, u, find, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, found⟩ := findLegLoop_spec p mid 0 i s u find
  exact ⟨i, found, rest⟩

private theorem ownerOracle {s t : SvmState} {α : Type} {m cur : Ptr}
    {f : Unit → SolanaM α} {a : α}
    (run : (checkOracleFresh m cur >>= f) s = .ok a t) : f () s = .ok a t := by
  have pureOracle : PureM (checkOracleFresh m cur) := checkOracleFresh_pure m cur
  obtain ⟨_, _, next⟩ := SvmPeel.bind_pureM_ok (hm := ⟨pureOracle⟩) run
  exact next

private theorem ownerOracleIte {s t : SvmState} {α : Type} {m cur : Ptr}
    {condition : Prop} [Decidable condition] {f : Unit → SolanaM α} {a : α}
    (run : (if condition then checkOracleFresh m cur >>= f else f ()) s = .ok a t) :
    f () s = .ok a t := by
  split at run
  · exact ownerOracle run
  · exact run

private theorem ownerAlloc {d m l r key mid i : Ptr} {s t : SvmState}
    (qf : QuadFrame d m l r) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : findOrAllocLegSlot l key mid s = .ok i t) :
    SymExec.SymFrame (QuadWall d m l r) s t ∧ StackStep s t 0 ∧
      OwnersKept l r s t ∧ i.toNat < 8 := by
  obtain ⟨bound, _, header, _, _, mem, stackEq, slot⟩ := findOrAllocLegSlot_pres qf.pfL key mid run
  have frame : AccountFrameAuto.StepFrame (TriWall d m l) 0 s t :=
    ⟨mem.weaken (Nat.le_refl _) (fun _ => Or.inr ∘ Or.inr),
      PeelFrameAuto.StackStep.of_sp_eq 0 stackEq, slot⟩
  obtain ⟨fr, st, own⟩ := ownersKept_lift qf high (congrArg PortfolioHeader.owner header) frame
  exact ⟨fr, st, own, bound⟩

private theorem ownerSettle {d m l r i cur result : Ptr} {s t : SvmState}
    (qf : QuadFrame d m l r) (hi : i.toNat < 8) (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m l i cur false s = .ok result t) :
    SymExec.SymFrame (QuadWall d m l r) s t ∧ StackStep s t 56 ∧ OwnersKept l r s t := by
  exact ownersKept_lift qf room.2 (openSettlementSettleOwner qf.pfL hi run room).1
    (settleAndRefreshLeg_frame qf.pfL hi room run)

private theorem ownerRaw {d m l r i raw cur : Ptr} {side : Option UInt8} {s t : SvmState}
    (qf : QuadFrame d m l r) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : rawLegOp m l i raw cur side s = .ok () t) :
    SymExec.SymFrame (QuadWall d m l r) s t ∧ StackStep s t 40 ∧ OwnersKept l r s t := by
  have frame := (rawLeg_frame qf.pfL hi room run).weaken
    (W₂ := TriWall d m l) (fun _ hit => Or.inr hit)
  exact ownersKept_lift qf room.2 (openRawLegOwner qf.pfL hi room run).1 frame

private theorem ownerDebit {d m l r i raw cur : Ptr} {s t : SvmState}
    (qf : QuadFrame d m l r) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : debitLegRaw m l i raw cur s = .ok () t) :
    SymExec.SymFrame (QuadWall d m l r) s t ∧ StackStep s t 40 ∧ OwnersKept l r s t :=
  ownerRaw (side := none) qf hi room run

private theorem ownerCredit {d m l r i raw cur : Ptr} {side : UInt8} {s t : SvmState}
    (qf : QuadFrame d m l r) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : creditLegRaw m l i side raw cur s = .ok () t) :
    SymExec.SymFrame (QuadWall d m l r) s t ∧ StackStep s t 40 ∧ OwnersKept l r s t :=
  ownerRaw (side := some side) qf hi room run

private theorem ownerFree {d m l r i : Ptr} {s t : SvmState}
    (qf : QuadFrame d m l r) (hi : i.toNat < 8) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : freeLegIfEmpty l i s = .ok () t) :
    SymExec.SymFrame (QuadWall d m l r) s t ∧ StackStep s t 0 ∧ OwnersKept l r s t := by
  obtain ⟨_, _, header, _, _, mem, stackEq, slot⟩ := freeLegIfEmpty_pres qf.pfL hi run
  exact ownersKept_lift qf high (congrArg PortfolioHeader.owner header)
    ⟨mem.weaken (Nat.le_refl _) (fun _ => Or.inr ∘ Or.inr),
      PeelFrameAuto.StackStep.of_sp_eq 0 stackEq, slot⟩

private structure OwnerQuad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr

private abbrev OwnerQuad.Frame (Q : OwnerQuad) := QuadFrame Q.d Q.m (Q.p true) (Q.p false)
private abbrev OwnerQuad.Wall (Q : OwnerQuad) := QuadWall Q.d Q.m (Q.p true) (Q.p false)

private theorem OwnerQuad.oriented {Q : OwnerQuad} (qf : Q.Frame) (b : Bool) :
    QuadFrame Q.d Q.m (Q.p b) (Q.p !b) := by
  cases b
  · exact qf.swap
  · exact qf

private theorem ownerOrient {Q : OwnerQuad} {b : Bool} {s t : SvmState} {k : Nat}
    (step : SymExec.SymFrame (QuadWall Q.d Q.m (Q.p b) (Q.p !b)) s t ∧
      StackStep s t k ∧ OwnersKept (Q.p b) (Q.p !b) s t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t k ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  cases b
  · refine ⟨step.1.weaken ?_, step.2.1, step.2.2.swap⟩
    unfold OwnerQuad.Wall QuadWall
    simp only [Bool.not_false]
    intro x hit
    rcases hit with hit | hit | hit | hit
    · exact Or.inl hit
    · exact Or.inr (Or.inl hit)
    · exact Or.inr (Or.inr (Or.inr hit))
    · exact Or.inr (Or.inr (Or.inl hit))
  · exact step

private theorem ownerAllocQ {Q : OwnerQuad} {b : Bool} {key mid i : Ptr} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : findOrAllocLegSlot (Q.p b) key mid s = .ok i t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 0 ∧
      OwnersKept (Q.p true) (Q.p false) s t ∧ i.toNat < 8 := by
  obtain ⟨fr, st, own, bound⟩ := ownerAlloc (OwnerQuad.oriented qf b) high run
  exact ⟨(ownerOrient ⟨fr, st, own⟩).1, st, (ownerOrient ⟨fr, st, own⟩).2.2, bound⟩

private theorem ownerSettleQ {Q : OwnerQuad} {b : Bool} {i cur result : Ptr} {s t : SvmState}
    (qf : Q.Frame) (hi : i.toNat < 8) (low : 56 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : settleAndRefreshLeg Q.d Q.m (Q.p b) i cur false s = .ok result t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 56 ∧ OwnersKept (Q.p true) (Q.p false) s t :=
  ownerOrient (ownerSettle (OwnerQuad.oriented qf b) hi ⟨low, high⟩ run)

private theorem ownerDebitQ {Q : OwnerQuad} {b : Bool} {i raw cur : Ptr} {s t : SvmState}
    (qf : Q.Frame) (hi : i.toNat < 8) (low : 40 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 40 ∧ OwnersKept (Q.p true) (Q.p false) s t :=
  ownerOrient (ownerDebit (OwnerQuad.oriented qf b) hi ⟨low, high⟩ run)

private theorem ownerCreditQ {Q : OwnerQuad} {b : Bool} {i raw cur : Ptr} {side : UInt8} {s t : SvmState}
    (qf : Q.Frame) (hi : i.toNat < 8) (low : 40 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 40 ∧ OwnersKept (Q.p true) (Q.p false) s t :=
  ownerOrient (ownerCredit (OwnerQuad.oriented qf b) hi ⟨low, high⟩ run)

private theorem ownerFreeQ {Q : OwnerQuad} {b : Bool} {i : Ptr} {s t : SvmState}
    (qf : Q.Frame) (hi : i.toNat < 8) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : freeLegIfEmpty (Q.p b) i s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 0 ∧ OwnersKept (Q.p true) (Q.p false) s t :=
  ownerOrient (ownerFree (OwnerQuad.oriented qf b) hi high run)

private theorem ownerRuleOf {W : Ptr → Prop} {k : Nat} {s t : SvmState}
    (frame : AccountFrameAuto.StepFrame W k s t) :
    SymExec.SymFrame W s t ∧ StackStep s t k := ⟨frame.toSymFrame, frame.stack⟩

private theorem ownerClock {α : Type} {f : UInt64 → SolanaM α} {a : α} {s t : SvmState}
    (room : StackRoom s 41) (run : (Core.Kernels.getClockSlot >>= f) s = .ok a t) :
    ∃ u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧ f s.slot u = .ok a t := by
  obtain ⟨slot, u, clock, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  exact ⟨u, ⟨mem, stack.2, slotEq⟩, stack, rest⟩

private theorem ownerPostAdl {q oi raw result : UInt64} {s t : SvmState}
    (low : 8 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : postAdlRawAddU64 q oi raw s = .ok result t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨low, high⟩
  svm_symexec +split run using [postAdlRawAddU64]
  all_goals first
    | exact ownerRuleOf (.of_eq hpost _ _)
    | exact ownerRuleOf (by svm_step_compose)

private theorem ownerMargin {eff mark bps result : UInt64} {s t : SvmState}
    (low : 16 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : computeMarginReq eff mark bps s = .ok result t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  have room : StackRoom s 16 := ⟨low, high⟩
  svm_symexec +split run using [computeMarginReq]
  all_goals first
    | exact ownerRuleOf (.of_eq hpost _ _)
    | exact ownerRuleOf (by svm_step_compose)

private theorem ownerSideCap {oi marketRaw legRaw qty result : UInt64} {s t : SvmState}
    (low : 16 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : sideCapAndRedU64 oi marketRaw legRaw qty s = .ok result t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  have room : StackRoom s 16 := ⟨low, high⟩
  svm_symexec +split run using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals first
    | exact ownerRuleOf (.of_eq hpost _ _)
    | exact ownerRuleOf (by svm_step_compose)

private theorem ownerRequireIm {d m p ctx cur : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (room : StackRoom s 320)
    (run : requirePortfolioIm p ctx cur s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 320 := by
  have fresh := (TypedTradeAndLiqSpecs.requirePortfolioIm_header run).1
  obtain ⟨step, _⟩ := checkAllLegsFreshLoop_stepB pf ctx cur 0 true room fresh
  exact ⟨⟨step.2.1, step.1.2, step.2.2⟩, step.1⟩

private theorem ownerRequireImQ {Q : OwnerQuad} {b : Bool} {ctx cur : Ptr} {s t : SvmState}
    (qf : Q.Frame) (low : 320 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : requirePortfolioIm (Q.p b) ctx cur s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 320 :=
  ownerRequireIm (OwnerQuad.oriented qf b).pfL ⟨low, high⟩ run

private theorem ownerFee {d m c : Ptr} {s t : SvmState}
    (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (run : creditTradeFee d m c s = .ok () t) :
    SymExec.SymFrame (DexMktWall d m) s t ∧ StackStep s t 0 := by
  unfold creditTradeFee at run
  svm_symexec run
  apply ownerRuleOf
  unfold DexMktWall
  svm_step_compose

private theorem ownerPremium {m qty price mark oi : Ptr} {s t : SvmState}
    (run : updatePremiumEwma m qty price mark oi s = .ok () t) :
    SymExec.SymFrame (SymExec.WSpan (m + Market.premiumEwmaOff) 8) s t ∧ StackStep s t 0 := by
  unfold updatePremiumEwma at run
  svm_symexec +split run
  all_goals first
    | exact ownerRuleOf (.of_eq hpost _ _)
    | exact ownerRuleOf (by svm_step_compose)

open Lean Elab Tactic Meta in
local elab "owners_close" : tactic => withMainContext do
  let declarations := (← getLCtx).decls.toList.filterMap id
  let qf := mkIdent `qf
  for declaration in declarations do
    let ty ← whnf declaration.type
    if ty.isAppOfArity ``SymExec.SymFrame 3 then
      let frame := mkIdent declaration.userName
      evalTactic (← `(tactic| have bound := ($frame).spLe))
  for declaration in declarations do
    if ← isProp declaration.type then
      if (declaration.type.find? fun e => e.isConstOf ``SvmStep).isSome then
        let h := mkIdent declaration.userName
        evalTactic (← `(tactic| try clear $h))
  for declaration in declarations do
    let ty ← whnf declaration.type
    if ty.isAppOfArity ``SymExec.SymFrame 3 then
      let wall := ty.getAppArgs[0]!
      unless declaration.userName.eraseMacroScopes.toString == "hframe" ||
          (wall.find? fun e => e.isConstOf ``OwnerQuad.Wall || e.isConstOf ``QuadWall).isSome do
        let frame := mkIdent declaration.userName
        let saved ← saveState
        let messages ← Core.getMessageLog
        Core.setMessageLog {}
        try
          evalTactic (← `(tactic| have keptFrame := ownersKept_of_frame $qf
            (by omega) $frame (by
              intro p choice x hx hw
              rcases choice with same | same
              · rw [same] at hx
                have whole := ($qf).pfL.vp.inSpan_sub
                  (off := PortfolioHeader.ownerOff) (w := 32) (by decide) hx
                first
                | exact hw
                | svm_frame_arith
              · rw [same] at hx
                have whole := ($qf).pfS.vp.inSpan_sub
                  (off := PortfolioHeader.ownerOff) (w := 32) (by decide) hx
                first
                | exact hw
                | svm_frame_arith)))
          let failed := (← Core.getMessageLog).hasErrors
          Core.setMessageLog messages
          if failed then saved.restore
        catch _ =>
          saved.restore
          Core.setMessageLog messages
  evalTactic (← `(tactic| simp only [OwnersKept] at *))
  for declaration in declarations do
    if ← isProp declaration.type then
      unless (declaration.type.find? fun e => e.isConstOf ``OwnersKept ||
          e.isConstOf ``PortfolioHeader.owner).isSome do
        let h := mkIdent declaration.userName
        evalTactic (← `(tactic| try clear $h))
  evalTactic (← `(tactic| constructor))
  evalTactic (← `(tactic| all_goals grind only))

private theorem ownerMarketWrite {m oiL oiS rawL rawS adlL adlS : Ptr}
    {α : Type} {f : SolanaM α} {a : α} {s t : SvmState}
    (vm : SpanValid m Market.size)
    (run : (do
      Market.set_oiLong m oiL
      Market.set_oiShort m oiS
      Market.set_rawBasisLong m rawL
      Market.set_rawBasisShort m rawS
      Market.set_adlLong m adlL
      Market.set_adlShort m adlS
      f) s = .ok a t) :
    ∃ u, SymExec.SymFrame (inSpan m Market.size) s u ∧ StackStep s u 0 ∧ f u = .ok a t := by
  svm_symexec run 6
  refine ⟨_, ?_, hstack, run⟩
  exact hframe.weaken (by svm_wall_sub)

private theorem ownerDexMarket {Q : OwnerQuad} {s t : SvmState} {k : Nat}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (frame : SymExec.SymFrame (DexMktWall Q.d Q.m) s t) (stack : StackStep s t k) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t k ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  refine ⟨frame.weaken (by
    unfold OwnerQuad.Wall QuadWall DexMktWall
    exact fun _ hit => hit.elim Or.inl (Or.inr ∘ Or.inl)), stack, ?_⟩
  apply ownersKept_of_frame qf high frame
  intro p choice x hx
  rcases choice with same | same
  · rw [same] at hx
    have whole := qf.pfL.vp.inSpan_sub (off := PortfolioHeader.ownerOff) (w := 32) (by decide) hx
    rintro (hit | hit)
    · exact not_inSpan_of_spansDisjoint qf.pfL.dp whole hit
    · exact not_inSpan_of_spansDisjoint qf.pfL.mp whole hit
  · rw [same] at hx
    have whole := qf.pfS.vp.inSpan_sub (off := PortfolioHeader.ownerOff) (w := 32) (by decide) hx
    rintro (hit | hit)
    · exact not_inSpan_of_spansDisjoint qf.pfS.dp whole hit
    · exact not_inSpan_of_spansDisjoint qf.pfS.mp whole hit

private theorem ownerFeeQ {Q : OwnerQuad} {c : Ptr} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : creditTradeFee Q.d Q.m c s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 0 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  obtain ⟨frame, stack⟩ := ownerFee qf.pfL.vd qf.pfL.vm run
  exact ownerDexMarket qf high frame stack

private theorem ownerSetCapQ {Q : OwnerQuad} {b : Bool} {c : Ptr} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : PortfolioHeader.set_capital (Q.p b) c s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 0 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  have pf := (OwnerQuad.oriented qf b).pfL
  have header := (PortfolioHeader.read_after_set_capital _ _ _ _ (pf.vp.mono (by decide)) run).1
  have frame := (AccountFrameAuto.StepFrame.of_storeU64 run).to_region pf.vp (by decide)
  exact ownerOrient (ownersKept_lift (OwnerQuad.oriented qf b) high
    (by simp only [header])
    (frame.weaken (by
      unfold TriWall
      svm_wall_sub)))

private theorem ownerAddCapQ {Q : OwnerQuad} {b : Bool} {c result : Ptr} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (PortfolioHeader.add_capital (Q.p b) c) s = .ok result t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 0 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  have pf := (OwnerQuad.oriented qf b).pfL
  obtain ⟨header, _, _, _, _⟩ :=
    PortfolioHeader.read_after_add_capital _ _ _ _ _ (pf.vp.mono (by decide)) run
  have frame := (AccountFrameAuto.StepFrame.of_addU64AtErr run).to_region pf.vp (by decide)
  exact ownerOrient (ownersKept_lift (OwnerQuad.oriented qf b) high
    (by simpa only using congrArg PortfolioHeader.owner header)
    (frame.weaken (by
      unfold TriWall
      svm_wall_sub)))

private theorem ownerPremiumQ {Q : OwnerQuad} {qty price mark oi : Ptr} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : updatePremiumEwma Q.m qty price mark oi s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 0 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  obtain ⟨frame, stack⟩ := ownerPremium run
  have vm := qf.pfL.vm
  exact ownerDexMarket qf high (frame.weaken (by
    unfold DexMktWall
    svm_wall_sub)) stack

private theorem ownerMarketWriteQ {Q : OwnerQuad} {oiL oiS rawL rawS adlL adlS : Ptr}
    {α : Type} {f : SolanaM α} {a : α} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rawL
      Market.set_rawBasisShort Q.m rawS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      f) s = .ok a t) :
    ∃ u, SymExec.SymFrame Q.Wall s u ∧ StackStep s u 0 ∧
      OwnersKept (Q.p true) (Q.p false) s u ∧ f u = .ok a t := by
  obtain ⟨u, frame, stack, rest⟩ := ownerMarketWrite qf.pfL.vm run
  obtain ⟨frame, stack, own⟩ := ownerDexMarket qf high
    (frame.weaken fun _ => Or.inr) stack
  exact ⟨u, frame, stack, own, rest⟩

private theorem ownerSpreadQ {Q : OwnerQuad} {b : Bool} {qty price : Ptr} {clamp : Bool} {s t : SvmState}
    (qf : Q.Frame) (low : 16 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : applyExecSpread Q.m (Q.p b) (Q.p !b) qty price clamp s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 16 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  have vl := qf.pfL.vp
  have vr := qf.pfS.vp
  unfold applyExecSpread at run
  svm_symexec +split run using [ownerSetCapQ, ownerAddCapQ]
  all_goals
    try subst hpost
    first
    | exact ⟨SymExec.SymFrame.refl _ _, StackStep.refl _ _, OwnersKept.refl _ _ _⟩
    | refine ⟨hframe.weaken ?_, ?_, ?_⟩
      · simp only [OwnerQuad.Wall, QuadWall]
        svm_wall_sub
      · exact PeelFrameAuto.StackStep.mono hstack (by decide)
      · owners_close

private theorem ownerBilateral {Q : OwnerQuad} {slotL slotS qty redL redS cur : Ptr}
    {positive : Bool} {s t : SvmState} (qf : Q.Frame)
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (low : 112 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : bilateralReduceCore Q.m (Q.p true) (Q.p false) slotL slotS qty redL redS cur positive s = .ok () t) :
    SymExec.SymFrame (Q.Wall) s t ∧ StackStep s t 112 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  have swapped := qf.swap
  have vd := qf.pfL.vd
  have vm := qf.pfL.vm
  have vl := qf.pfL.vp
  have vr := qf.pfS.vp
  have dl := qf.pfL.dp
  have dr := qf.pfS.dp
  have ml := qf.pfL.mp
  have mr := qf.pfS.mp
  have lr := qf.disjLS
  unfold bilateralReduceCore at run
  svm_symexec +split run using [deriveAdl_frame, closeCap_frame, ownerMarketWriteQ, ownerDebitQ]
  all_goals
    try subst hpost
    refine ⟨?_, ?_, ?_⟩
    · exact hframe.weaken (by
        unfold OwnerQuad.Wall QuadWall
        svm_wall_sub)
    · exact PeelFrameAuto.StackStep.mono hstack (by decide)
    · owners_close

private theorem tradeCore_m23_ownersKept {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (mode : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (run : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 1056 ∧
      OwnersKept (Q.p true) (Q.p false) s t := by
  have swapped := qf.swap
  have pfL := qf.pfL
  have pfS := qf.pfS
  have vd := pfL.vd
  have vm := pfL.vm
  have vl := pfL.vp
  have vr := pfS.vp
  have dl := pfL.dp
  have dr := pfS.dp
  have ml := pfL.mp
  have mr := pfS.mp
  have lr := qf.disjLS
  have high := room.2
  have low := room.1
  unfold tradeCore at run
  rcases mode with mode | mode
  all_goals
    svm_symexec run using [ownerClock]
    replace run := ownerOracleIte run
    svm_symexec +split run using [ownerFindLeg, ownerAllocQ, ownerSettleQ,
      ownerSideCap, closeCap_frame, ownerDebitQ, ownerSpreadQ, ownerMargin, ownerSetCapQ,
      ownerFeeQ, ownerPremiumQ, ownerCreditQ, ownerRequireImQ, ownerFreeQ]
  all_goals
    try subst hpost
    first
    | refine ⟨?_, ?_, ?_⟩
      · exact hframe.weaken (by
          unfold OwnerQuad.Wall QuadWall
          svm_wall_sub)
      · exact PeelFrameAuto.StackStep.mono hstack (by decide)
      · owners_close
    | assumption
    | constructor
      all_goals omega

private theorem tradeCore_m0_ownersKept {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (mode : s.readU8 (args + TradeArgs.modeOff) = 0)
    (run : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 1056 ∧
      OwnersKept (Q.p true) (Q.p false) s t := by
  have swapped := qf.swap
  have pfL := qf.pfL
  have pfS := qf.pfS
  have vd := pfL.vd
  have vm := pfL.vm
  have vl := pfL.vp
  have vr := pfS.vp
  have dl := pfL.dp
  have dr := pfS.dp
  have ml := pfL.mp
  have mr := pfS.mp
  have lr := qf.disjLS
  have high := room.2
  have low := room.1
  unfold tradeCore at run
  svm_symexec +split run using [ownerClock, ownerOracle, ownerAllocQ, ownerSettleQ, ownerSpreadQ,
    ownerPostAdl, deriveAdl_frame, closeCap_frame, ownerMargin, ownerSetCapQ, ownerFeeQ,
    ownerPremiumQ, ownerMarketWriteQ, ownerCreditQ, ownerRequireImQ]
  all_goals
    try subst hpost
    first
    | refine ⟨?_, ?_, ?_⟩
      · exact hframe.weaken (by
          unfold OwnerQuad.Wall QuadWall
          svm_wall_sub)
      · exact PeelFrameAuto.StackStep.mono hstack (by decide)
      · owners_close
    | assumption
    | constructor
      all_goals omega

private theorem tradeCore_m1_ownersKept {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (mode : s.readU8 (args + TradeArgs.modeOff) = 1)
    (run : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 1056 ∧
      OwnersKept (Q.p true) (Q.p false) s t := by
  have swapped := qf.swap
  have pfL := qf.pfL
  have pfS := qf.pfS
  have vd := pfL.vd
  have vm := pfL.vm
  have vl := pfL.vp
  have vr := pfS.vp
  have dl := pfL.dp
  have dr := pfS.dp
  have ml := pfL.mp
  have mr := pfS.mp
  have lr := qf.disjLS
  have high := room.2
  have low := room.1
  unfold tradeCore at run
  svm_symexec +split run using [ownerClock, ownerFindLeg, ownerSettleQ, ownerSideCap,
    ownerBilateral, ownerSpreadQ, ownerRequireImQ, ownerFreeQ]
  all_goals
    try subst hpost
    first
    | refine ⟨?_, ?_, ?_⟩
      · exact hframe.weaken (by
          unfold OwnerQuad.Wall QuadWall
          svm_wall_sub)
      · exact PeelFrameAuto.StackStep.mono hstack (by decide)
      · owners_close
    | assumption
    | constructor
      all_goals omega

private theorem tradeCore_ownersKept {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (run : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 1056 ∧
      OwnersKept (Q.p true) (Q.p false) s t := by
  by_cases h23 : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3
  · exact tradeCore_m23_ownersKept qf room h23 run
  by_cases h0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact tradeCore_m0_ownersKept qf room h0 run
  by_cases h1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact tradeCore_m1_ownersKept qf room h1 run
  have high := room.2
  have low := room.1
  unfold tradeCore at run
  svm_symexec run using [ownerClock]
  cases run

private theorem ownerCoreRule {Q : OwnerQuad} {b : Bool} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (low : 1056 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : tradeCore Q.d Q.m (Q.p b) (Q.p !b) args s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 1056 ∧
      OwnersKept (Q.p true) (Q.p false) s t ∧ s.stackSp.toNat ≤ t.stackSp.toNat + 1056 ∧
      t.stackSp.toNat ≤ s.stackSp.toNat := by
  have step := ownerOrient (Q := Q) (b := b) (tradeCore_ownersKept
    (Q := ⟨Q.d, Q.m, fun c => cond c (Q.p b) (Q.p !b)⟩) (OwnerQuad.oriented qf b) ⟨low, high⟩ run)
  refine ⟨step.1, step.2.1, step.2.2, ?_, step.2.1.2⟩
  have bound := step.2.1.1
  omega

private theorem ownerLegCloseCap {m p mid : Ptr} {side : UInt8} {result : UInt64} {s t : SvmState}
    (low : 8 ≤ s.stackSp.toNat) (_high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : legCloseCapU64 m p mid side s = .ok result t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 ∧
      s.stackSp.toNat ≤ t.stackSp.toNat + 8 ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  have base : SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
    svm_symexec +split run using [legCloseCapU64, ownerFindLeg]
    all_goals first
      | exact ownerRuleOf (.of_eq hpost _ _)
      | exact ownerRuleOf (by svm_step_compose)
  refine ⟨base.1, base.2, ?_, base.2.2⟩
  have bound := base.2.1
  omega

private theorem ownerArgsMode {p : Ptr} {mode : UInt8} {s t : SvmState}
    (run : TradeArgs.set_mode p mode s = .ok () t) :
    SymExec.SymFrame (SymExec.WSpan (p + TradeArgs.modeOff) 1) s t ∧
      StackStep s t 0 ∧ t.stackSp = s.stackSp :=
  ⟨(AccountFrameAuto.StepFrame.of_storeU8 run).toSymFrame,
    (AccountFrameAuto.StepFrame.of_storeU8 run).stack, storeU8_sp run⟩

private theorem ownerArgsWide {p : Ptr} {wide : UInt8} {s t : SvmState}
    (run : TradeArgs.set_allowWideClose p wide s = .ok () t) :
    SymExec.SymFrame (SymExec.WSpan (p + TradeArgs.allowWideCloseOff) 1) s t ∧
      StackStep s t 0 ∧ t.stackSp = s.stackSp :=
  ⟨(AccountFrameAuto.StepFrame.of_storeU8 run).toSymFrame,
    (AccountFrameAuto.StepFrame.of_storeU8 run).stack, storeU8_sp run⟩

private theorem ownerArgsQty {p qty : Ptr} {s t : SvmState}
    (run : TradeArgs.set_qty p qty s = .ok () t) :
    SymExec.SymFrame (SymExec.WSpan (p + TradeArgs.qtyOff) 8) s t ∧
      StackStep s t 0 ∧ t.stackSp = s.stackSp :=
  ⟨(AccountFrameAuto.StepFrame.of_storeU64 run).toSymFrame,
    (AccountFrameAuto.StepFrame.of_storeU64 run).stack, storeU64_sp run⟩

private theorem ownerArgsBelow {base off x : Ptr} {bound width : Nat}
    (below : base.toNat + 40 ≤ bound) (high : bound ≤ STACK_MEM_HI.toNat)
    (fit : off.toNat + width ≤ 40) (hit : SymExec.WSpan (base + off) width x) : x.toNat < bound := by
  have stackLimit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have address := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  have span := (SymExec.WSpan.iff_inSpanNat (by omega : (base + off).toNat + width ≤ 2 ^ 64)).mp hit
  unfold inSpanNat at span
  omega

private theorem ownersKept_argsFrame {Q : OwnerQuad} {base off : Ptr} {width : Nat} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (top : base.toNat + 40 ≤ STACK_MEM_HI.toNat) (fit : off.toNat + width ≤ 40)
    (frame : SymExec.SymFrame (SymExec.WSpan (base + off) width) s t) :
    OwnersKept (Q.p true) (Q.p false) s t := by
  apply ownersKept_of_frame qf high frame
  intro p choice x hx hw
  have below := ownerArgsBelow top (Nat.le_refl _) fit hw
  rcases choice with same | same
  · rw [same] at hx
    have whole := qf.pfL.vp.inSpan_sub (off := PortfolioHeader.ownerOff) (w := 32) (by decide) hx
    exact Nat.not_lt_of_ge (Nat.le_trans qf.pfL.vp.1 whole.1) below
  · rw [same] at hx
    have whole := qf.pfS.vp.inSpan_sub (off := PortfolioHeader.ownerOff) (w := 32) (by decide) hx
    exact Nat.not_lt_of_ge (Nat.le_trans qf.pfS.vp.1 whole.1) below

open Lean Elab Tactic Meta in
local elab "owners_netted_close" : tactic => withMainContext do
  let declarations := (← getLCtx).decls.toList.filterMap id
  for declaration in declarations do
    let ty ← whnf declaration.type
    if ty.isAppOfArity ``SymExec.SymFrame 3 then
      let frame := mkIdent declaration.userName
      evalTactic (← `(tactic| have bound := ($frame).spLe))
  let qf := mkIdent `qf
  let top := mkIdent `argsTop
  for declaration in declarations do
    let ty ← whnf declaration.type
    if ty.isAppOfArity ``SymExec.SymFrame 3 && ty.getAppArgs[0]!.isAppOf ``SymExec.WSpan then
      let frame := mkIdent declaration.userName
      evalTactic (← `(tactic| have argsKept := ownersKept_argsFrame $qf (by omega) $top (by decide) $frame))
      evalTactic (← `(tactic| clear $frame))
  let empty ← elabTerm (← `(fun (_ : Ptr) => False)) none
  for declaration in declarations do
    let ty ← whnf declaration.type
    if ty.isAppOfArity ``SymExec.SymFrame 3 then
      if ← isDefEq ty.getAppArgs[0]! empty then
        let frame := mkIdent declaration.userName
        evalTactic (← `(tactic| have keptFrame := ownersKept_of_frame $qf (by omega) $frame
          (fun _ _ _ _ bad => bad)))
  evalTactic (← `(tactic| simp only [OwnersKept] at *))
  withMainContext do
    for declaration in (← getLCtx).decls.toList.filterMap id do
      let ty ← instantiateMVars declaration.type
      if ← isProp ty then
        unless (ty.find? fun e => e.isConstOf ``PortfolioHeader.owner).isSome do
          let h := mkIdent declaration.userName
          evalTactic (← `(tactic| try clear $h))
  evalTactic (← `(tactic| constructor))
  evalTactic (← `(tactic| all_goals grind only))

private theorem tradeNettedCore_ownersKept {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 3368)
    (run : tradeNettedCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 3368 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  have vl := qf.pfL.vp
  have vr := qf.pfS.vp
  have high := room.2
  have low := room.1
  unfold tradeNettedCore at run
  svm_symexec run 13 using [ownerLegCloseCap]
  have argsSize : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [argsSize, UInt64.reduceToNat] at halloc hstack
  have argsBelow : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have first := hF₁.spLe
    have second := hF₂.spLe
    omega
  have argsTop := Nat.le_trans argsBelow high
  have prefixHigh := Nat.le_trans hstack.2 high
  have prefixFrame : SymExec.SymFrame (fun _ => False) s s₆ := by
    apply hframe.weaken_below
    intro x
    simp only [or_imp]
    repeat' apply And.intro
    all_goals intro hit
    all_goals exact Or.inl (ownerArgsBelow argsBelow high (by decide) hit)
  have prefixOwners := ownersKept_of_frame qf high prefixFrame (fun _ _ _ _ bad => bad)
  svm_symexec +split run using [ownerLegCloseCap, ownerCoreRule, ownerArgsMode, ownerArgsWide, ownerArgsQty]
  all_goals
    try subst hpost
    refine ⟨?_, ?_, ?_⟩
    · apply hframe.weaken_below
      intro x
      simp only [or_imp]
      repeat' apply And.intro
      all_goals intro hit
      all_goals first
        | exact Or.inr hit
        | exact Or.inl (ownerArgsBelow argsBelow high (by decide) hit)
    · exact PeelFrameAuto.StackStep.mono hstack (by decide)
    · owners_netted_close

private theorem openOwnedValid {c metas signers ix pid n}
    {b : TxSlotBundle c metas signers ix pid n} {i : Fin n} {size : UInt64} {magic : UInt32}
    (account : Owned b i size magic) : SpanValid (b.dataPtr i.val) size :=
  FrameAuto.slot_spanValid (FrameAuto.slot_data_span account.nd (Nat.le_add_right_of_le account.fits)) account.nd

private theorem ownerDataSlotsFrame {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : Owned b d Dex.size MAGIC_DEX) (mkt : Owned b m Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (dm : d ≠ m) (dl : d ≠ l) (dr : d ≠ r) (ml : m ≠ l) (mr : m ≠ r) (lr : l ≠ r) :
    QuadFrame (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) := by
  have disj {i j : Fin n} {u v : UInt64} {p q : UInt32}
      (a : Owned b i u p) (z : Owned b j v q) (ne : i ≠ j) :=
    b.lift_disj_data ne a.nd z.nd a.fits z.fits
  exact ⟨⟨openOwnedValid dex, openOwnedValid mkt, openOwnedValid left,
      disj dex mkt dm, disj dex left dl, disj mkt left ml⟩,
    ⟨openOwnedValid dex, openOwnedValid mkt, openOwnedValid right,
      disj dex mkt dm, disj dex right dr, disj mkt right mr⟩,
    disj left right lr⟩

private theorem tradeDispatch_ownersKept {d m l r args : Ptr} {mode : UInt8} {s t : SvmState}
    (takerLong : Bool) (qf : QuadFrame d m l r) (room : StackRoom s 3368)
    (run : (if mode == 4 then
      tradeNettedCore d m (cond takerLong l r) (cond takerLong r l) args
      else tradeCore d m (cond takerLong l r) (cond takerLong r l) args) s = .ok () t) :
    OwnersKept l r s t := by
  have oriented : QuadFrame d m (cond takerLong l r) (cond takerLong r l) :=
    takerLong.casesOn qf.swap qf
  have own : OwnersKept (cond takerLong l r) (cond takerLong r l) s t := by
    rcases TypedTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
    · exact (tradeNettedCore_ownersKept
        (Q := ⟨d, m, fun b => cond b (cond takerLong l r) (cond takerLong r l)⟩) oriented room run).2.2
    · exact (tradeCore_ownersKept
        (Q := ⟨d, m, fun b => cond b (cond takerLong l r) (cond takerLong r l)⟩)
          oriented (room.mono (by decide)) run).2.2
  cases takerLong
  · exact own.swap
  · exact own

private def BandRegion (m x : Ptr) : Prop :=
  inSpan (m + Market.markPriceOff) 8 x ∨ inSpan (m + Market.imBpsOff) 8 x ∨
    inSpan (m + Market.mmBpsOff) 8 x
private def BandKeep (m : Ptr) (s t : SvmState) : Prop :=
  ∀ x, BandRegion m x → t.mem x = s.mem x
private theorem bandClosure {d m p lp : Ptr} (f : Frame d m p lp) :
    Cl (BandRegion m) (BandKeep m) where
  ofMem h := h
  trans a b x hx := (b x hx).trans (a x hx)
  nstack x hx := by
    rcases hx with hx | hx | hx
    all_goals
      have field : inSpan m Market.size x := f.vm.inSpan_sub (by decide) hx
      have := f.vm.1
      unfold inSpan at field
      omega
private def BandSafe (d m p lp b o w : Ptr) : Prop :=
  (b = d ∧ o.toNat + w.toNat ≤ Dex.size.toNat) ∨
  (b = m ∧ o.toNat + w.toNat ≤ Market.size.toNat ∧
    (o.toNat + w.toNat ≤ Market.markPriceOff.toNat ∨ Market.markPriceOff.toNat + 8 ≤ o.toNat) ∧
    (o.toNat + w.toNat ≤ Market.imBpsOff.toNat ∨ Market.imBpsOff.toNat + 8 ≤ o.toNat) ∧
    (o.toNat + w.toNat ≤ Market.mmBpsOff.toNat ∨ Market.mmBpsOff.toNat + 8 ≤ o.toNat)) ∨
  (b = p ∧ o.toNat + w.toNat ≤ PortfolioHeader.size.toNat) ∨
  (b = lp ∧ o.toNat + w.toNat ≤ Leg.size.toNat)
private theorem bandSafe {d m p lp b o w : Ptr} (f : Frame d m p lp)
    (h : BandSafe d m p lp b o w) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ BandRegion m x := by
  have region {x} (hx : BandRegion m x) : inSpan m Market.size x := by
    rcases hx with hx | hx | hx
    all_goals exact f.vm.inSpan_sub (by decide) hx
  rcases h with ⟨rfl, fit⟩ | ⟨rfl, fit, mark, im, mm⟩ | ⟨rfl, fit⟩ | ⟨rfl, fit⟩
  · exact ⟨(f.vd.field_noWrap fit).2.1, fun x hx hit =>
      not_inSpan_of_spansDisjoint f.dm (region hit) (f.vd.inSpan_sub fit hx)⟩
  · refine ⟨(f.vm.field_noWrap fit).2.1, ?_⟩
    intro x hx hit
    rcases hit with hit | hit | hit
    all_goals
      have := f.vm.field_noWrap (off := Market.markPriceOff) (w := 8) (by decide)
      have := f.vm.field_noWrap (off := Market.imBpsOff) (w := 8) (by decide)
      have := f.vm.field_noWrap (off := Market.mmBpsOff) (w := 8) (by decide)
      have := f.vm.field_noWrap fit
      unfold inSpan at hx hit
      simp only [UInt64.reduceToNat] at hx hit
      omega
  · exact ⟨(f.vp.field_noWrap fit).2.1, fun x hx hit =>
      not_inSpan_of_spansDisjoint f.mp (f.vp.inSpan_sub fit hx) (region hit)⟩
  · exact ⟨(f.vl.field_noWrap fit).2.1, fun x hx hit =>
      not_inSpan_of_spansDisjoint f.ml (f.vl.inSpan_sub fit hx) (region hit)⟩
private theorem bandStore {d m p lp b o v : Ptr} (f : Frame d m p lp)
    (fit : BandSafe d m p lp b o 8) : IdK (BandKeep m) 0 (storeU64 b o v) :=
  IdK.store64 (bandClosure f) (bandSafe f fit).1 (bandSafe f fit).2
private theorem bandAdd {d m p lp b o v e : Ptr} (f : Frame d m p lp)
    (fit : BandSafe d m p lp b o 8) : IdK (BandKeep m) 0 (addU64AtErr b o v e) :=
  IdK.add64 (bandClosure f) (bandSafe f fit).1 (bandSafe f fit).2
private theorem bandSub {d m p lp b o v e : Ptr} (f : Frame d m p lp)
    (fit : BandSafe d m p lp b o 8) : IdK (BandKeep m) 0 (subU64At b o v e) :=
  IdK.sub64 (bandClosure f) (bandSafe f fit).1 (bandSafe f fit).2
private theorem bandStore8 {d m p lp b o : Ptr} {v : UInt8} (f : Frame d m p lp)
    (fit : BandSafe d m p lp b o 1) : IdK (BandKeep m) 0 (storeU8 b o v) :=
  IdK.store8 (bandClosure f) (bandSafe f fit).2
local macro "band_fit" : tactic => `(tactic| (
  unfold BandSafe
  first
  | exact Or.inl ⟨rfl, by decide⟩
  | exact Or.inr (Or.inl ⟨rfl, by decide⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  | exact Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))))
set_option hygiene false in
local macro "band_steps" : tactic => `(tactic| first
  | with_reducible exact bandStore f (by band_fit)
  | with_reducible exact bandAdd f (by band_fit)
  | with_reducible exact bandSub f (by band_fit)
  | with_reducible exact bandStore8 f (by band_fit)
  | ik_step c)
private theorem bandSync {d m p i cur : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) :
    IdK (BandKeep m) 40 (syncLegMargins m p i cur) := by
  have f := pf.leg hi
  have c := bandClosure f
  apply IdK.mono
  · unfold syncLegMargins activeEffQty effQtyCeil computeMarginWithAdlFloor computeMarginReq
    ikunf
    repeat band_steps
  · omega
private theorem bandLoser {d m p lp : Ptr} (f : Frame d m p lp) (v : Ptr) :
    IdK (BandKeep m) 0 (creditMarketFromLoser d m v) := by
  have c := bandClosure f
  apply IdK.mono
  · unfold creditMarketFromLoser
    ikunf
    repeat first
    | band_steps
  · omega
private theorem bandWriteOff {d m p lp : Ptr} (f : Frame d m p lp) (v : Ptr) (ab : Bool) :
    IdK (BandKeep m) 0 (writeOffShortfall d m v ab) := by
  have c := bandClosure f
  apply IdK.mono
  · unfold writeOffShortfall
    ikunf
    repeat first
    | with_reducible exact bandLoser f _
    | band_steps
  · omega
private theorem bandFirewall {d m p lp : Ptr} (f : Frame d m p lp) (v loss : Ptr) (ab : Bool) :
    IdK (BandKeep m) 0 (settleFirewallLoss d m p lp v loss ab) := by
  have c := bandClosure f
  apply IdK.mono
  · unfold settleFirewallLoss
    ikunf
    repeat first
    | with_reducible exact bandWriteOff f _ _
    | with_reducible exact bandLoser f _
    | band_steps
  · omega
private theorem bandFronted {d m p lp : Ptr} (f : Frame d m p lp) (v pool tot ins : Ptr) :
    IdK (BandKeep m) 0 (realizeFrontedPnl d m p v pool tot ins) := by
  have c := bandClosure f
  apply IdK.mono
  · unfold realizeFrontedPnl
    ikunf
    repeat first
    | band_steps
  · omega
private theorem bandWinner {d m p lp : Ptr} (f : Frame d m p lp) (v : Ptr) :
    IdK (BandKeep m) 8 (realizeWinnerPnl d m p v) := by
  have c := bandClosure f
  apply IdK.mono
  · unfold realizeWinnerPnl
    ikunf
    repeat first
    | with_reducible exact bandFronted f _ _ _ _
    | band_steps
  · omega
private theorem bandSettle {d m p i cur : Ptr} {ab : Bool} (pf : PFrame d m p)
    (hi : i.toNat < 8) : IdK (BandKeep m) 56 (settleAndRefreshLeg d m p i cur ab) := by
  have f := pf.leg hi
  have c := bandClosure f
  apply IdK.mono
  · unfold settleAndRefreshLeg mulDiv64Sat mulDiv64CeilSat creditSatGain
    ikunf
    repeat first
    | with_reducible exact bandSync pf hi
    | with_reducible exact bandFirewall f _ _ _
    | with_reducible exact bandWinner f _
    | band_steps
  · omega
private def BandFields (s : SvmState) (m : Ptr) :=
  ((Market.read s m).markPrice, (Market.read s m).imBps, (Market.read s m).mmBps)
private theorem bandFields_keep {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (keep : BandKeep m s t) : BandFields t m = BandFields s m := by
  apply Prod.ext
  · exact readU64_eq_of_mem_agree (pf.vm.field_noWrap (off := Market.markPriceOff) (w := 8) (by decide)).2.1
      fun x hx => keep x (.inl hx)
  · apply Prod.ext
    · exact readU64_eq_of_mem_agree (pf.vm.field_noWrap (off := Market.imBpsOff) (w := 8) (by decide)).2.1
        fun x hx => keep x (.inr (.inl hx))
    · exact readU64_eq_of_mem_agree (pf.vm.field_noWrap (off := Market.mmBpsOff) (w := 8) (by decide)).2.1
        fun x hx => keep x (.inr (.inr hx))
private theorem bandFields_frame {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState} {W : Ptr → Prop}
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (frame : SymExec.SymFrame W s t)
    (avoid : ∀ x, BandRegion m x → ¬ W x) : BandFields t m = BandFields s m := by
  apply bandFields_keep pf
  intro x hx
  have whole : inSpan m Market.size x := by
    rcases hx with hx | hx | hx
    all_goals exact pf.vm.inSpan_sub (by decide) hx
  have lo := pf.vm.1
  unfold inSpan at whole
  exact frame.mem x (not_or_intro (by omega) (avoid x hx))
private theorem bandSettleQ {Q : OwnerQuad} {b : Bool} {i cur result : Ptr} {s t : SvmState}
    (qf : Q.Frame) (hi : i.toNat < 8) (low : 56 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : settleAndRefreshLeg Q.d Q.m (Q.p b) i cur false s = .ok result t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 56 ∧
      BandFields t Q.m = BandFields s Q.m := by
  have oriented : QuadFrame Q.d Q.m (Q.p b) (Q.p !b) := by
    cases b
    · exact qf.swap
    · exact qf
  exact ⟨(ownerSettleQ qf hi low high run).1, (ownerSettleQ qf hi low high run).2.1,
    bandFields_keep oriented.pfL ((bandSettle oriented.pfL hi).run (fun _ => ⟨low, high⟩) run).2⟩
private theorem bandAllocQ {Q : OwnerQuad} {b : Bool} {key mid i : Ptr} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : findOrAllocLegSlot (Q.p b) key mid s = .ok i t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 0 ∧
      BandFields t Q.m = BandFields s Q.m ∧ i.toNat < 8 := by
  have step := ownerAllocQ qf high run
  have oriented : QuadFrame Q.d Q.m (Q.p b) (Q.p !b) := by
    cases b
    · exact qf.swap
    · exact qf
  have mem := (findOrAllocLegSlot_pres oriented.pfL key mid run).2.2.2.2.2.1
  have market := Market.read_eq_of_mem_agree oriented.pfL.vm
    (mem.read_eq_of_disj oriented.pfL.vm oriented.pfL.vm.1 high fun _ hx hp =>
      not_inSpan_of_spansDisjoint oriented.pfL.mp hp hx)
  exact ⟨step.1, step.2.1, congrArg (fun M : Market => (M.markPrice, M.imBps, M.mmBps)) market,
    step.2.2.2⟩
private theorem bandDebitQ {Q : OwnerQuad} {b : Bool} {i raw cur : Ptr} {s t : SvmState}
    (qf : Q.Frame) (hi : i.toNat < 8) (low : 40 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 40 ∧ BandFields t Q.m = BandFields s Q.m := by
  have oriented : QuadFrame Q.d Q.m (Q.p b) (Q.p !b) := by
    cases b
    · exact qf.swap
    · exact qf
  obtain ⟨_, _, _, ctx, _⟩ := rawLeg_effect (side := none) oriented.pfL hi ⟨low, high⟩ run
  exact ⟨(ownerDebitQ qf hi low high run).1, (ownerDebitQ qf hi low high run).2.1,
    by simpa only [BandFields] using
      congrArg (fun M : Market => (M.markPrice, M.imBps, M.mmBps)) ctx.rm⟩

open Lean Elab Tactic Meta in
local elab "band_close" : tactic => withMainContext do
  let declarations := (← getLCtx).decls.toList.filterMap id
  let qf := mkIdent `qf
  for declaration in declarations do
    let ty ← whnf declaration.type
    if ty.isAppOfArity ``SymExec.SymFrame 3 then
      let frame := mkIdent declaration.userName
      evalTactic (← `(tactic| have bound := ($frame).spLe))
  for declaration in declarations do
    let ty ← whnf declaration.type
    if ty.isAppOfArity ``SymExec.SymFrame 3 then
      let wall := ty.getAppArgs[0]!
      if (wall.find? fun e => e.isConstOf ``OwnerQuad.Wall || e.isConstOf ``QuadWall).isSome then
        continue
      let frame := mkIdent declaration.userName
      let saved ← saveState
      let messages ← Core.getMessageLog
      Core.setMessageLog {}
      try
        evalTactic (← `(tactic| have bandFrame := bandFields_frame ($qf).pfL
          (by omega) $frame (by
            intro x hx hw
            rcases hx with hx | hx | hx
            all_goals first | exact hw | svm_frame_arith)))
        let failed := (← Core.getMessageLog).hasErrors
        Core.setMessageLog messages
        if failed then saved.restore
      catch _ =>
        Core.setMessageLog messages
        saved.restore
  for declaration in declarations do
    if ← isProp declaration.type then
      unless (declaration.type.find? fun e => e.isConstOf ``BandFields).isSome do
        let h := mkIdent declaration.userName
        evalTactic (← `(tactic| try clear $h))
  evalTactic (← `(tactic| first | assumption | grind only))
private theorem bandMarketWriteQ {Q : OwnerQuad} {oiL oiS rawL rawS adlL adlS : Ptr}
    {α : Type} {f : SolanaM α} {a : α} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rawL
      Market.set_rawBasisShort Q.m rawS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      f) s = .ok a t) :
    ∃ u, SymExec.SymFrame Q.Wall s u ∧ StackStep s u 0 ∧
      BandFields u Q.m = BandFields s Q.m ∧ f u = .ok a t := by
  have vm := qf.pfL.vm
  svm_symexec run 6
  refine ⟨_, hframe.weaken ?_, hstack, ?_, run⟩
  · unfold OwnerQuad.Wall QuadWall
    svm_wall_sub
  · apply bandFields_frame qf.pfL high hframe
    intro x hx hw
    rcases hx with hx | hx | hx
    all_goals svm_frame_arith
private theorem bandBilateral {Q : OwnerQuad} {slotL slotS qty redL redS cur : Ptr}
    {positive : Bool} {s t : SvmState} (qf : Q.Frame)
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (low : 112 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : bilateralReduceCore Q.m (Q.p true) (Q.p false) slotL slotS qty redL redS cur positive s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 112 ∧ BandFields t Q.m = BandFields s Q.m := by
  have swapped := qf.swap
  have vd := qf.pfL.vd
  have vm := qf.pfL.vm
  have vl := qf.pfL.vp
  have vr := qf.pfS.vp
  have dl := qf.pfL.dp
  have dr := qf.pfS.dp
  have ml := qf.pfL.mp
  have mr := qf.pfS.mp
  have lr := qf.disjLS
  unfold bilateralReduceCore at run
  svm_symexec +split run using [deriveAdl_frame, closeCap_frame, bandMarketWriteQ, bandDebitQ]
  all_goals
    try subst hpost
    refine ⟨?_, ?_, ?_⟩
    · exact hframe.weaken (by
        unfold OwnerQuad.Wall QuadWall
        svm_wall_sub)
    · exact PeelFrameAuto.StackStep.mono hstack (by decide)
    · band_close
private theorem bandTransport {price m : Ptr} {s t : SvmState}
    (same : BandFields t m = BandFields s m)
    (band : priceDistance price (Market.read t m).markPrice ≤
      (Market.read t m).markPrice.toNat *
        ((Market.read t m).imBps - (Market.read t m).mmBps).toNat / BPS_DEN.toNat) :
    priceDistance price (Market.read s m).markPrice ≤
      (Market.read s m).markPrice.toNat *
        ((Market.read s m).imBps - (Market.read s m).mmBps).toNat / BPS_DEN.toNat := by
  have mark := congrArg Prod.fst same
  have im := congrArg (fun x => x.2.1) same
  have mm := congrArg (fun x => x.2.2) same
  change (Market.read t m).markPrice = (Market.read s m).markPrice at mark
  change (Market.read t m).imBps = (Market.read s m).imBps at im
  change (Market.read t m).mmBps = (Market.read s m).mmBps at mm
  simpa only [mark, im, mm] using band

@[irreducible] private def bandStop {α : Type} (f : SolanaM α) : SolanaM α := f
private theorem bandSpreadStop {α : Type} {m l r qty price : Ptr} {s t : SvmState}
    {f : Unit → SolanaM α} {a : α} (low : 8 ≤ s.stackSp.toNat) (positive : price ≠ 0)
    (run : (applyExecSpread m l r qty price true >>= f) s = .ok a t) :
    ∃ u, (priceDistance price (Market.read s m).markPrice ≤ (Market.read s m).markPrice.toNat *
      ((Market.read s m).imBps - (Market.read s m).mmBps).toNat / BPS_DEN.toNat) ∧
      bandStop (f ()) u = .ok a t := by
  obtain ⟨⟨⟩, u, spread, rest⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, clamped_spread_price_band low positive spread, by simpa only [bandStop] using rest⟩
private theorem tradeCore_mode0_band {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (positive : s.readU64 (args + TradeArgs.execPriceOff) ≠ 0)
    (mode : s.readU8 (args + TradeArgs.modeOff) = 0)
    (run : tradeCore Q.d Q.m (Q.p true)
      (Q.p false) args s = .ok () t) :
    priceDistance (s.readU64 (args + TradeArgs.execPriceOff)) (Market.read s Q.m).markPrice ≤
      (Market.read s Q.m).markPrice.toNat *
        ((Market.read s Q.m).imBps - (Market.read s Q.m).mmBps).toNat / BPS_DEN.toNat := by
  have swapped := qf.swap
  have vd := qf.pfL.vd
  have vm := qf.pfL.vm
  have vl := qf.pfL.vp
  have vr := qf.pfS.vp
  have dl := qf.pfL.dp
  have dr := qf.pfS.dp
  have ml := qf.pfL.mp
  have mr := qf.pfS.mp
  have lr := qf.disjLS
  have high := room.2
  have low := room.1
  unfold tradeCore at run
  svm_symexec run using [ownerClock]
  try replace run := ownerOracleIte run
  svm_symexec +split run using [bandSpreadStop, ownerOracle, ownerFindLeg, bandAllocQ,
    bandSettleQ, ownerSideCap, closeCap_frame, bandDebitQ, bandBilateral]
  all_goals
    exact bandTransport (by band_close) happlyExecSpread
private theorem tradeCore_mode1_band {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (wide : s.readU8 (args + TradeArgs.allowWideCloseOff) = 0)
    (positive : s.readU64 (args + TradeArgs.execPriceOff) ≠ 0)
    (mode : s.readU8 (args + TradeArgs.modeOff) = 1)
    (run : tradeCore Q.d Q.m (Q.p true)
      (Q.p false) args s = .ok () t) :
    priceDistance (s.readU64 (args + TradeArgs.execPriceOff)) (Market.read s Q.m).markPrice ≤
      (Market.read s Q.m).markPrice.toNat *
        ((Market.read s Q.m).imBps - (Market.read s Q.m).mmBps).toNat / BPS_DEN.toNat := by
  have swapped := qf.swap
  have vd := qf.pfL.vd
  have vm := qf.pfL.vm
  have vl := qf.pfL.vp
  have vr := qf.pfS.vp
  have dl := qf.pfL.dp
  have dr := qf.pfS.dp
  have ml := qf.pfL.mp
  have mr := qf.pfS.mp
  have lr := qf.disjLS
  have high := room.2
  have low := room.1
  unfold tradeCore at run
  svm_symexec run using [ownerClock]
  try replace run := ownerOracleIte run
  simp only [wide, beq_self_eq_true] at run
  svm_symexec +split run using [bandSpreadStop, ownerOracle, ownerFindLeg, bandAllocQ,
    bandSettleQ, ownerSideCap, closeCap_frame, bandDebitQ, bandBilateral]
  all_goals
    exact bandTransport (by band_close) happlyExecSpread
private theorem tradeCore_mode2_band {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (positive : s.readU64 (args + TradeArgs.execPriceOff) ≠ 0)
    (mode : s.readU8 (args + TradeArgs.modeOff) = 2)
    (run : tradeCore Q.d Q.m (Q.p true)
      (Q.p false) args s = .ok () t) :
    priceDistance (s.readU64 (args + TradeArgs.execPriceOff)) (Market.read s Q.m).markPrice ≤
      (Market.read s Q.m).markPrice.toNat *
        ((Market.read s Q.m).imBps - (Market.read s Q.m).mmBps).toNat / BPS_DEN.toNat := by
  have swapped := qf.swap
  have vd := qf.pfL.vd
  have vm := qf.pfL.vm
  have vl := qf.pfL.vp
  have vr := qf.pfS.vp
  have dl := qf.pfL.dp
  have dr := qf.pfS.dp
  have ml := qf.pfL.mp
  have mr := qf.pfS.mp
  have lr := qf.disjLS
  have high := room.2
  have low := room.1
  unfold tradeCore at run
  svm_symexec run using [ownerClock]
  try replace run := ownerOracleIte run
  svm_symexec +split run using [bandSpreadStop, ownerOracle, ownerFindLeg, bandAllocQ,
    bandSettleQ, ownerSideCap, closeCap_frame, bandDebitQ, bandBilateral]
  all_goals
    exact bandTransport (by band_close) happlyExecSpread
private theorem tradeCore_mode3_band {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (positive : s.readU64 (args + TradeArgs.execPriceOff) ≠ 0)
    (mode : s.readU8 (args + TradeArgs.modeOff) = 3)
    (run : tradeCore Q.d Q.m (Q.p true)
      (Q.p false) args s = .ok () t) :
    priceDistance (s.readU64 (args + TradeArgs.execPriceOff)) (Market.read s Q.m).markPrice ≤
      (Market.read s Q.m).markPrice.toNat *
        ((Market.read s Q.m).imBps - (Market.read s Q.m).mmBps).toNat / BPS_DEN.toNat := by
  have swapped := qf.swap
  have vd := qf.pfL.vd
  have vm := qf.pfL.vm
  have vl := qf.pfL.vp
  have vr := qf.pfS.vp
  have dl := qf.pfL.dp
  have dr := qf.pfS.dp
  have ml := qf.pfL.mp
  have mr := qf.pfS.mp
  have lr := qf.disjLS
  have high := room.2
  have low := room.1
  unfold tradeCore at run
  svm_symexec run using [ownerClock]
  try replace run := ownerOracleIte run
  svm_symexec +split run using [bandSpreadStop, ownerOracle, ownerFindLeg, bandAllocQ,
    bandSettleQ, ownerSideCap, closeCap_frame, bandDebitQ, bandBilateral]
  all_goals
    exact bandTransport (by band_close) happlyExecSpread
private theorem tradeCore_zero_limit_band {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (wide : s.readU8 (args + TradeArgs.modeOff) = 1 → s.readU8 (args + TradeArgs.allowWideCloseOff) = 0)
    (positive : s.readU64 (args + TradeArgs.execPriceOff) ≠ 0)
    (run : tradeCore Q.d Q.m (Q.p true)
      (Q.p false) args s = .ok () t) :
    priceDistance (s.readU64 (args + TradeArgs.execPriceOff)) (Market.read s Q.m).markPrice ≤
      (Market.read s Q.m).markPrice.toNat *
        ((Market.read s Q.m).imBps - (Market.read s Q.m).mmBps).toNat / BPS_DEN.toNat := by
  by_cases mode0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact tradeCore_mode0_band qf room positive mode0 run
  by_cases mode1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact tradeCore_mode1_band qf room (wide mode1) positive mode1 run
  by_cases mode2 : s.readU8 (args + TradeArgs.modeOff) = 2
  · exact tradeCore_mode2_band qf room positive mode2 run
  by_cases mode3 : s.readU8 (args + TradeArgs.modeOff) = 3
  · exact tradeCore_mode3_band qf room positive mode3 run
  have high := room.2
  have low := room.1
  unfold tradeCore at run
  svm_symexec run using [ownerClock]
  cases run
private theorem bandCoreStop {Q : OwnerQuad} {b : Bool} {args : Ptr} {s t : SvmState}
    {α : Type} {f : Unit → SolanaM α} {a : α}
    (qf : Q.Frame) (low : 1056 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wide : s.readU8 (args + TradeArgs.modeOff) = 1 → s.readU8 (args + TradeArgs.allowWideCloseOff) = 0)
    (positive : s.readU64 (args + TradeArgs.execPriceOff) ≠ 0)
    (run : (tradeCore Q.d Q.m (Q.p b)
      (Q.p !b) args >>= f) s = .ok a t) :
    ∃ u, (priceDistance (s.readU64 (args + TradeArgs.execPriceOff)) (Market.read s Q.m).markPrice ≤
      (Market.read s Q.m).markPrice.toNat *
        ((Market.read s Q.m).imBps - (Market.read s Q.m).mmBps).toNat / BPS_DEN.toNat) ∧
      bandStop (f ()) u = .ok a t := by
  obtain ⟨⟨⟩, u, core, rest⟩ := (bind_ok_iff ..).mp run
  have oriented : QuadFrame Q.d Q.m (Q.p b) (Q.p !b) := by
    cases b
    · exact qf.swap
    · exact qf
  exact ⟨u, tradeCore_zero_limit_band
    (Q := OwnerQuad.mk Q.d Q.m
      (fun c => cond c (Q.p b) (Q.p !b)))
    oriented ⟨low, high⟩ wide positive core, by simpa only [bandStop] using rest⟩
private theorem netBandTransport {price m args : Ptr} {s t : SvmState}
    (band : priceDistance (t.readU64 (args + TradeArgs.execPriceOff)) (Market.read t m).markPrice ≤
      (Market.read t m).markPrice.toNat *
        ((Market.read t m).imBps - (Market.read t m).mmBps).toNat / BPS_DEN.toNat)
    (read : t.readU64 (args + TradeArgs.execPriceOff) = price) (same : BandFields t m = BandFields s m) :
    priceDistance price (Market.read s m).markPrice ≤ (Market.read s m).markPrice.toNat *
      ((Market.read s m).imBps - (Market.read s m).mmBps).toNat / BPS_DEN.toNat := by
  rw [read] at band
  exact bandTransport same band
private theorem netPriceRead {price args : Ptr} {s : SvmState} (positive : price ≠ 0)
    (read : s.readU64 (args + TradeArgs.execPriceOff) = price) :
    s.readU64 (args + TradeArgs.execPriceOff) ≠ 0 := read ▸ positive
private theorem netWideRead {wide : UInt8} {args : Ptr} {s : SvmState} (zero : wide = 0)
    (read : s.readU8 (args + TradeArgs.allowWideCloseOff) = wide) :
    s.readU8 (args + TradeArgs.modeOff) = 1 → s.readU8 (args + TradeArgs.allowWideCloseOff) = 0 :=
  fun _ => read.trans zero
private theorem netModeRead {mode : UInt8} {args : Ptr} {s : SvmState} (ne : mode ≠ 1)
    (read : s.readU8 (args + TradeArgs.modeOff) = mode) :
    s.readU8 (args + TradeArgs.modeOff) = 1 → s.readU8 (args + TradeArgs.allowWideCloseOff) = 0 := by
  intro one
  exact (ne (read.symm.trans one)).elim
private theorem tradeNettedCore_zero_limit_band {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 3368)
    (wide : s.readU8 (args + TradeArgs.allowWideCloseOff) = 0)
    (positive : s.readU64 (args + TradeArgs.execPriceOff) ≠ 0)
    (run : tradeNettedCore Q.d Q.m (Q.p true)
      (Q.p false) args s = .ok () t) :
    priceDistance (s.readU64 (args + TradeArgs.execPriceOff)) (Market.read s Q.m).markPrice ≤
      (Market.read s Q.m).markPrice.toNat *
        ((Market.read s Q.m).imBps - (Market.read s Q.m).mmBps).toNat / BPS_DEN.toNat := by
  have vm := qf.pfL.vm
  have vl := qf.pfL.vp
  have vr := qf.pfS.vp
  have high := room.2
  have low := room.1
  unfold tradeNettedCore at run
  svm_symexec run 13 using [ownerLegCloseCap]
  have argsSize : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [argsSize, UInt64.reduceToNat] at halloc hstack
  have argsBelow : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have first := hF₁.spLe
    have second := hF₂.spLe
    omega
  have argsTop := Nat.le_trans argsBelow high
  have prefixHigh := Nat.le_trans hstack.2 high
  svm_symexec +split run using [ownerLegCloseCap, bandCoreStop]
  all_goals
    first
    | exact netBandTransport htradeCore (by svm_frame_close) (by band_close)
    | exact netPriceRead positive (by svm_frame_close)
    | exact netWideRead wide (by svm_frame_close)
    | exact netModeRead (mode := 0) (by decide) (by svm_frame_close)
    | exact netModeRead (mode := 2) (by decide) (by svm_frame_close)
    | exact netModeRead (mode := 3) (by decide) (by svm_frame_close)
    | have zero := UInt64.le_antisymm (UInt64.not_lt.mp hc) UInt64.zero_le
      simp only [zero, UInt64.sub_zero] at hc_1
      exact (hc_1 hreq).elim

private inductive MatcherBandTrace (d taker lp ctx : Ptr) : UInt64 → SvmState → Prop where
  | done {i s} (stop : ¬ (i < MAX_LEGS ∧ i < s.readU64 (ctx + 24))) : MatcherBandTrace d taker lp ctx i s
  | step {i s next}
      (band : matcherLimit s ctx i = 0 → AuthorizedMatcherBand s ctx i
        (Market.read s (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + i * 8)))))
      (core : MatcherCoreExec d taker lp ctx i s next)
      (tail : MatcherBandTrace d taker lp ctx (i + 1) next) : MatcherBandTrace d taker lp ctx i s
private theorem matcherBandTrace_visit {d taker lp ctx : Ptr} {initial s : SvmState} {i : UInt64}
    (trace : MatcherBandTrace d taker lp ctx 0 initial)
    (visit : MatcherLoopVisit d taker lp ctx initial i s) : MatcherBandTrace d taker lp ctx i s := by
  induction visit with
  | start => exact trace
  | next prior guard core ih =>
    cases ih with
    | done stop => exact (stop guard).elim
    | step band actual tail =>
      have same := matcherCoreExec_deterministic actual core
      exact same ▸ tail
private theorem matcherBandTrace_band {d taker lp ctx : Ptr} {i : UInt64} {s : SvmState}
    (trace : MatcherBandTrace d taker lp ctx i s)
    (guard : i < MAX_LEGS ∧ i < s.readU64 (ctx + 24)) :
    matcherLimit s ctx i = 0 → AuthorizedMatcherBand s ctx i
      (Market.read s (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + i * 8)))) := by
  cases trace with
  | done stop => exact (stop guard).elim
  | step band _ _ => exact band

private theorem tradeDispatch_band {d m l r args : Ptr} {mode : UInt8} {s t : SvmState}
    (takerLong : Bool) (qf : QuadFrame d m l r) (room : StackRoom s 3368)
    (wide : s.readU8 (args + TradeArgs.allowWideCloseOff) = 0)
    (positive : s.readU64 (args + TradeArgs.execPriceOff) ≠ 0)
    (run : (if mode == 4 then
      tradeNettedCore d m (cond takerLong l r) (cond takerLong r l) args
      else tradeCore d m (cond takerLong l r) (cond takerLong r l) args) s = .ok () t) :
    priceDistance (s.readU64 (args + TradeArgs.execPriceOff)) (Market.read s m).markPrice ≤
      (Market.read s m).markPrice.toNat * ((Market.read s m).imBps - (Market.read s m).mmBps).toNat /
        BPS_DEN.toNat := by
  have oriented : QuadFrame d m (cond takerLong l r) (cond takerLong r l) :=
    takerLong.casesOn qf.swap qf
  rcases TypedTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
  · exact tradeNettedCore_zero_limit_band
      (Q := OwnerQuad.mk d m (fun b => cond b (cond takerLong l r) (cond takerLong r l)))
      oriented room wide positive run
  · exact tradeCore_zero_limit_band
      (Q := OwnerQuad.mk d m (fun b => cond b (cond takerLong l r) (cond takerLong r l)))
      oriented (room.mono (by decide)) (fun _ => wide) positive run
private theorem matcherCoreExec_from_dispatch {d taker lp ctx arr args mkt price qty : Ptr}
    {i : UInt64} {mode : UInt8} {s a next : SvmState}
    (ctxArr : s.readU64 (ctx + 8) = arr) (ctxArgs : s.readU64 (ctx + 32) = args)
    (marketRead : s.readU64 (arr + i * 8) = mkt)
    (modeRead : s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18)) = mode)
    (priceRead : price = s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0))
    (qtyRead : qty = s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 8))
    (argsState : a = ((((s.writeU64 (args + 0) (AccountView.keyPtr mkt)).writeU64
      (args + 8) mode.toUInt64).writeU8 (args + 9)
      (if s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10)) != 0 then 1 else 0)).writeU64
      (args + 16) qty).writeU64 (args + 24) price)
    (run : (if mode == 4 then tradeNettedCore d (AccountView.dataPtr mkt)
      (cond (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) != 0) taker lp)
      (cond (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) != 0) lp taker) args
      else tradeCore d (AccountView.dataPtr mkt)
      (cond (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) != 0) taker lp)
      (cond (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) != 0) lp taker) args) a = .ok () next) :
    MatcherCoreExec d taker lp ctx i s next := by
  dsimp only [MatcherCoreExec]
  rw [ctxArr, ctxArgs, marketRead, modeRead, ← priceRead, ← qtyRead]
  rcases TypedTradeAndLiqSpecs.ifRun run with ⟨mode4, actual⟩ | ⟨mode4, actual⟩
  · refine Or.inl ⟨by simpa only [beq_iff_eq] using mode4, ?_⟩
    rw [argsState] at actual
    simpa only [Bool.cond_eq_ite] using actual
  · refine Or.inr ⟨by simpa only [beq_iff_eq] using mode4, ?_⟩
    rw [argsState] at actual
    simpa only [Bool.cond_eq_ite] using actual

private theorem settleMatcherOffersLoop_ownersKept
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    OwnersKept (b.dataPtr 1) (b.dataPtr 3) s sEnd ∧
      MatcherBandTrace (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases TypedTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨hik, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hCtx3 ▸ hik)
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      have market := hMkt i.toNat hikNat
      svm_peel_body hOk
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize hMode : s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨hPriceRead, hQtyRead, hP1, hP2, hQ1, hQ2, hL1, hL2, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have qfBase := ownerDataSlotsFrame dex market left right (by simp +arith) (by simp) (by simp) (by simp +arith)
        (by simp +arith) (by simp)
      have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase hArgs32Lt hPreMem16
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      have q := (tradeDispatch_spec _ qfBase ⟨by omega, by omega⟩ run).1
      have ownCore := tradeDispatch_ownersKept _ qfBase ⟨by omega, by omega⟩ run
      have core := matcherCoreExec_from_dispatch hCtx1 hCtx4
        (show s.readU64 (mktArr + i * 8) = b.slotPtr (6 + i.toNat) by
          simpa only [show i * 8 = UInt64.ofNat (i.toNat * 8) by simp] using
            hRd i.toNat (Nat.le_refl _) hikNat)
        hMode hPriceRead hQtyRead (by rw [hs₅, hs₄, hs₃, hs₂, hs₁]) run
      have bandThis (zero : matcherLimit s ctxBuf i = 0) : AuthorizedMatcherBand s ctxBuf i
          (Market.read s (AccountView.dataPtr (s.readU64 (s.readU64 (ctxBuf + 8) + i * 8)))) := by
        change s.readU64 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 10)) = 0 at zero
        have stored : s₅.readU8 (argsBuf + TradeArgs.allowWideCloseOff) =
            (if s.readU64 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 10)) != 0 then 1 else 0) := by
          svm_frame_close
        have wide : s₅.readU8 (argsBuf + TradeArgs.allowWideCloseOff) = 0 := by
          simpa only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] using stored
        have priceRead : s₅.readU64 (argsBuf + TradeArgs.execPriceOff) = price := by svm_frame_close
        have positive : s₅.readU64 (argsBuf + TradeArgs.execPriceOff) ≠ 0 := by
          rw [priceRead]
          exact fun zero => UInt64.lt_irrefl 0 (zero ▸ hP1)
        have band := tradeDispatch_band _ qfBase ⟨by omega, by omega⟩ wide positive run
        rw [priceRead, hQuad16.2.1] at band
        unfold AuthorizedMatcherBand matcherPrice
        rw [hCtx1, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp,
          hRd i.toNat (Nat.le_refl _) hikNat, ← hPriceRead]
        exact band
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 3368
      have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (MemBelowBoundOr.weaken (by omega) (dataSlots_wall dex market left right) q.frame.mem)
      have hStackRd (p : UInt64) (off : Nat) (hLo : argsBuf.toNat + 32 ≤ p.toNat)
          (hHi : p.toNat + off + 8 ≤ STACK_MEM_HI.toNat) :
          corePost.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
        have hpo := u64_add_ofNat_toNat_noWrap (a := p) (k := off) (by omega)
        refine HandlerAuto.MemBelowBoundOr.readU64_eq_of_disj hTotMem (by omega) (by omega) fun x hx h => ?_
        obtain ⟨j, -, nd, hj⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
        have := (b.slot_info nd).1
        simp only [inSpan, UInt64.reduceToNat] at hx
        unfold inSlotFull inSpanNat at hj
        omega
      have recResult :=
        ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1) (Nat.le_trans q.frame.stack.2 (by omega))
          ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
          ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
          ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right
          hMkt (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2))
          hOk
      exact ⟨⟨recResult.1.1.trans (ownCore.1.trans (congrArg PortfolioHeader.owner hQuad16.2.2.1)),
        recResult.1.2.trans (ownCore.2.trans (congrArg PortfolioHeader.owner hQuad16.2.2.2.1))⟩,
        .step bandThis core recResult.2⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      exact ⟨OwnersKept.refl _ _ _, .done (fun guard => hik guard.2)⟩
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    exact ⟨OwnersKept.refl _ _ _, .done (fun guard => hi8 guard.1)⟩

private theorem matcherTailBindings {α : Type} {s t : SvmState} {r : α} {mc seq a0 mktArr k a3 a4 b0 ctxBuf : Ptr}
    {f : Ptr → SolanaM α} (hRoom : StackRoom s 80) (hCtx : s.stackSp.toNat + 256 = ctxBuf.toNat)
    (hHi : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (h : (do
      validateMatcherHeader mc seq
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 a0
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 k
      storeU64 freshCtx 24 a3
      storeU64 freshCtx 32 a4
      let argsBuf ← stackAlloc 40
      storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 b0
      storeU64 ctxBuf 8 mktArr
      storeU64 ctxBuf 16 mc
      storeU64 ctxBuf 24 k
      storeU64 ctxBuf 32 argsBuf
      f argsBuf) s = .ok r t) :
    (MatcherRetHeader.read s mc).magic = MAGIC_MRET ∧ (MatcherRetHeader.read s mc).status = 0 ∧
    (MatcherRetHeader.read s mc).seq = seq ∧
    ∃ argsBuf u, f argsBuf u = .ok r t ∧ u.stackSp.toNat = argsBuf.toNat ∧ argsBuf.toNat + 336 = ctxBuf.toNat ∧
      MemBelowBoundOr (ctxBuf.toNat + 40) s u (fun _ => False) ∧
      u.readU64 (ctxBuf + 0) = b0 ∧ u.readU64 (ctxBuf + 16) = mc ∧ u.readU64 (ctxBuf + 8) = mktArr ∧
      u.readU64 (ctxBuf + 24) = k ∧ u.readU64 (ctxBuf + 32) = argsBuf := by
  svm_symexec h using [validateMatcherHeader]
  have hSp : s₁₃.stackSp = argsBuf ∧ s₆.stackSp.toNat = freshCtx.toNat := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨hreq.1.1, hreq.1.2, hreq.2, argsBuf, s₁₃, h, by rw [hSp.1], by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals svm_frame_close

theorem openMatcherStoredOwner
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ _length : 7 ≤ metas.length,
      (PortfolioHeader.read sPost ((fullBundle hB progId).dataPtr 3)).owner =
        (PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 3)).owner ∧
      ConcreteMatcherFillRules (mkCanonBundle (progId := progId) hB (by omega)) sPost := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix progId hCpi) ACC_MEM_LO
      (fullBundle hB progId).specs (UInt64.ofNat ix.size) := (fullBundle hB progId).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB progId).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  generalize hK8 : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hkByte : k8 = TxBuilderAuto.byteArrayReadU8 ix 1 := by
    have fit : 1 < ix.size := by
      have enough := UInt64.le_iff_toNat_le.mp hreq.2
      u64_arith
    exact hK8.symm.trans (ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId hB 1 fit)
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB progId
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB progId i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  have hProg4Ne : b.key programSlot ≠ progId := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
    u64_arith
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  dsimp only [contextSlot] at h5Ge h5NW hMcSz
  have hMcOwnEq : mcAcct.owner = b.key programSlot := by
    rw [← show b.acct contextSlot = mcAcct from AgaveAuto.acctOrEmpty_eq_of_lookup hMcSome, ← hI5.2.2.1,
      ← b.lift_read_keyPtr hNd4]
    exact hkey_4
  rw [hSpLen] at hRun
  -- Middle: clock, request/context buffers, `prepMatcherOffersLoop_spec`, `matcherCall_spec`.
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, hBefC1, hBefC3, hBefC4, hBefC5⟩ := openMatcherSetup (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCpiWit, hCpiSp', hAfterMem, hAfterStack, hNotSpl⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) reqBuf
          (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
          .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, LeanSVM.Verify.CpiInvokeAuto.CallerStackWindow sPrepCpi p len →
        AccMemUnchanged sPrepCpi sAfter p len) ∧
      b.key programSlot ≠ splTokenProgId := by
    rcases TypedTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      refine ⟨sAfter, hJp, Or.inl ⟨_, hBr⟩, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB progId (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (by
          rintro (hStk | ⟨j, hjM, _, _⟩)
          · omega
          · cases hjM)) (by assumption)
      exact matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega)
        (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
      exact matcherCall_spec programSlot contextSlot contextSlot contextSlot (Or.inl rfl) hNd4 hNd5 hPol
        (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
        hPrepMem hBr
  -- Tail: header validation, fresh context/args setup, settlement loop, frame lifting to `sPre`.
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, hStat, hSeq, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack,
    hSettleC0, hSettleC2, hSettleC1, hSettleC3, hSettleC4⟩ :=
    matcherTailBindings ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5]) :=
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans
      (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
  have ownLoop := settleMatcherOffersLoop_ownersKept b (i := 0) (k := k8.toUInt64)
    (Nat.zero_le _) hk8Nat hMLen (by omega) (by omega) hMktHi
    (show (8 - 0) * 3368 ≤ _ by omega) (by omega) hSettleC1 hSettleC3 hSettleC4
    dex taker lp (fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2)
    (fun j _ => hSettleMktArr j) hTail
  have initial : AccMemUnchanged b.sPre settlePre (b.dataPtr 3) PflOff.size :=
    fun x hx => (cleanSlotData b hSettleMemPre lp.nd (by simp) lp.fits hx).symm
  refine ⟨by omega,
    ownLoop.1.2.trans (congrArg PortfolioHeader.owner (portfolioReads (openOwnedValid lp) initial).1),
    settlePre, ctxBuf, k8.toUInt64, congrArg UInt8.toUInt64 hkByte, ⟨hk1Nat, hk8Nat⟩,
    ?_, hSettleC0, hSettleC2, hSettleC3, ?_, hTail, ?_⟩
  · apply hSettleMemPre.weaken
    rintro x ⟨j, member, nd, inside⟩
    have index : j.val = 5 := List.mem_singleton.mp member
    exact ⟨⟨j.val, by omega⟩, member, nd, inside⟩
  · intro j hj
    rw [hSettleC1]
    exact hSettleMktArr j hj
  · intro i state visit guard
    have actual := matcherLoopVisit_run hTail visit
    exact ⟨matcher_fill_actual_limit actual guard,
      matcherBandTrace_band (matcherBandTrace_visit ownLoop.2 visit) guard,
      settleMatcherOffersLoop_leg_step actual⟩

/-- Successful matcher fills preserve the stored authority and expose the compiled limit rule. -/
theorem open_tradeWithMatcher_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
  obtain ⟨length, evidence⟩ := handleTradeWithMatcher_credit_spec bounds policy run
  obtain ⟨_, storedOwner, concrete⟩ := openMatcherStoredOwner bounds policy run
  let b : TxSlotBundle c metas signers ix w.progId 6 := mkCanonBundle bounds (by omega)
  by_cases target : pKey = b.key 3
  · have victim : pre = b.acct 3 := (acctOrEmpty_eq_of_lookup (target ▸ lookup)).symm
    have rb := (readback_of_header ⟨evidence.right.nd, evidence.right.wr⟩ evidence.rightHeader).1
    have fit : PortfolioHeader.size.toNat ≤
        ((fullBundle bounds w.progId).acct ⟨3, by omega⟩).data.size :=
      Nat.le_trans (by decide) evidence.right.fits
    have afterHeader := rb.readStruct (svm_codec PortfolioHeader) fit
    have beforeHeader : pflOf pre =
        PortfolioHeader.read (fullBundle bounds w.progId).sPre ((fullBundle bounds w.progId).dataPtr 3) := by
      rw [victim]
      exact @PortfolioHeader.readBytes_eq_read_pre c metas signers ix w.progId metas.length
        (fullBundle bounds w.progId) ⟨3, by omega⟩ evidence.right.nd fit
    refine ⟨_, target ▸ rb.lookup, .matcherFill b victim run rb.lookup
      ((openMatcherAuthorization hOpen lookup hNoSign bounds run b).2 target.symm) ?_ ?_⟩
    · exact concrete
    · exact ⟨rb.owner_eq.trans (congrArg ChainAcct.owner victim.symm),
        rb.data_size_eq.trans (congrArg (fun a : ChainAcct => a.data.size) victim.symm),
        (congrArg PortfolioHeader.magic afterHeader).trans
          (evidence.rightPres.1.trans (congrArg PortfolioHeader.magic beforeHeader).symm),
        (congrArg PortfolioHeader.dex afterHeader).trans
          (evidence.rightPres.2.1.trans (congrArg PortfolioHeader.dex beforeHeader).symm),
        (congrArg PortfolioHeader.owner afterHeader).trans
          (storedOwner.trans (congrArg PortfolioHeader.owner beforeHeader).symm)⟩
  · exact open_matcher_other_delta hOpen lookup hNoSign bounds policy (fun _ => target) run

private theorem openTradeDispatchRun
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpi : VerifyCpiHandler} {post : SvmState} {op : LiveOp}
    (bounds : AgaveTxBounds c metas signers ix) (opcode : byteArrayRead ix 0 = op.code)
    (exec : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post) :
    op.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post := by
  obtain ⟨_, _, _, slice, _, _, parse, len, _, _⟩ := dispatch_ok_exists_op exec
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix pid cpi bounds
  have sliceEq : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8,
      UInt64.ofNat ix.size⟩ :=
    congrArg (fun t => t.2.2.1) (SvmStep.ok.inj (parse.symm.trans valid.parseIxOnly_valid)).1
  subst slice
  have positive : 0 < ix.size := Nat.lt_of_lt_of_le len (Nat.mod_le ..)
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix pid bounds 0 positive
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
  have code : (serializeTxWithCpi c metas signers ix pid cpi).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) = op.code := read.trans opcode
  have run := (dispatch_eq_route parse len).symm.trans exec
  rw [code] at run
  have routed : route op.code ACC_MEM_LO = op.handler ACC_MEM_LO := by
    cases op
    all_goals rfl
  exact routed ▸ run

/-- The three compiled trade and liquidation routes satisfy the open-portfolio rule relation. -/
theorem open_trade_liq_matcher_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler} {op : LiveOp}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (hOp : op ∈ [.trade, .liquidate, .tradeWithMatcher])
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (opcode : byteArrayRead ix 0 = op.code)
    (exec : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
  have run := openTradeDispatchRun bounds opcode exec
  rcases (show op = .trade ∨ op = .liquidate ∨ op = .tradeWithMatcher from by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hOp) with rfl | rfl | rfl
  · exact open_trade_delta hOpen lookup hNoSign bounds run
  · exact open_liquidate_delta hOpen lookup hNoSign bounds policy h22 run
  · exact open_tradeWithMatcher_delta hOpen lookup hNoSign bounds policy run

#print axioms open_tradeWithMatcher_delta
#print axioms open_trade_liq_matcher_delta

end OpenTradeDelta

#print axioms open_refresh_clear_claim_delta

#print axioms openPortfolioRuleDelta_preserves_owner
#print axioms open_simple_and_vault_delta

end Percolator.Verify.TypedOpenOwnerScopedNi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenOwnerScopedNi."
