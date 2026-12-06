# `percolator-lean` — Formally Verified Cross-Margin Perpetuals DEX on Solana

> **Educational & Research Software — Not Audited for Production Use**
>
> Provided strictly for educational and research purposes under the [Apache License 2.0](LICENSE), **"AS IS"** without warranty of any kind. Do not deploy with real user funds without an independent security audit.

`percolator-lean` is a zero-operator-key, cross-margin perpetual futures **margin, risk-isolation, and settlement engine** written in Lean 4 and compiled to zero-heap sBPF v3 bytecode via [`lean-svm`](https://github.com/aeyakovenko/lean-svm). Up to 8 market positions share free collateral in one account, while each market's open interest, mark price, funding, payout pot, bad-debt buffer, insurance fund, and ADL are isolated.

- **Technical reference** (account layouts, opcodes, companion programs, build & test commands): [`ARCHITECTURE.md`](ARCHITECTURE.md)
- **Verification & TCB reference** (proof module map, audited theorem counts, TCB, verified binary hashes): [`PROOFS.md`](PROOFS.md)
- **Full invariant & threat-model catalog**: [`INVARIANTS.md`](INVARIANTS.md)

---

## What is not promised

- **That the oracle is honest.** Only its speed is limited. On a market whose creator runs the oracle, the price can go anywhere at that speed.
- **That anything above maintenance margin is ring-fenced.** The rest of the account backs every position. Use a separate account for a market you do not trust.
- **That someone will take the other side** when you want to close on a live market.
- **Transaction ordering.** A block producer can put another transaction ahead of yours.
- **A good price from a market maker you opted into as a liquidity provider.**
- **That a market's fee recipient is fair.** Check it before trading.

---

## How a bankruptcy is handled (the waterfall)

When a losing position settles a loss on a market, cash is taken strictly in this order:

1. **That position's own unpaid profit** on the same market.
2. **The trader's shared free collateral** (anything in their account above locked maintenance margins).
3. **That position's own locked maintenance margin.** Maintenance margin locked on the trader's *other* markets is never touched, so one market's loss never creates bad debt in another market.
4. **If the trader still cannot cover the loss (bankruptcy):**
   - **Per-market buffer absorbs bad debt first:** The market's separate bad-debt buffer pays up to the shortfall (`min(shortfall, buffer)`). That payment repays any fronted insurance first before a single dollar enters the payout pot, and while buffer cash remains the market stays live and keeps trading (closing the bankrupt position via ADL at the mark price).
   - **Buffer empty turns the market off for good:** If a bad-debt charge empties the buffer (including on a market with no buffer), that same transaction immediately switches the market into permanent wind-down and closes the bankrupt leg cleanly without ADL. Only a bad-debt charge on that market's own leg or a signed withdrawal by its creation-time buffer authority can ever reduce the buffer.
   - **Insurance is fronting-only:** The market's insurance fund fronts winners for timing (up to its creation-time cap) and is always repaid first by losing traders or buffer charges before the payout pot refills. It is **never** directly drained to pay bad debt; its worst-case loss is any unpaid front left over if the market closes in deficit.
   - **Pro-rata cut only after wind-down:** Your profit is never haircut while a market is live. Only after the market enters wind-down and all open positions are closed do remaining unpaid winners share the market's payout pot **pro-rata** (everyone takes the exact same percentage cut).

**Formal waterfall proofs (all sequences, plus Mainnet & frozen-bytecode lifts in [`Composition.lean`](Percolator/Verify/Composition.lean)):**
- [`buffer_law_only_auth_or_own_market_shortfall`](Percolator/Verify/Promises.lean#L3518) — a market's buffer falls only on a signed withdrawal by its buffer authority, an orphan sweep at resolution when no authority was set, or a bad-debt charge `min(shortfall, buffer)` on that market's own leg (emptying the buffer flips permanent wind-down); every other market's buffer is untouched.
- [`front_counter_exact_until_resolution_trace`](Percolator/Verify/Promises.lean#L3564) — exact wrapping-counter conservation (`insFronted + cumRepaid = cumFronted`) on every live or winding-down market across all transaction sequences.
- [`bankruptcy_waterfall_end_to_end_promise`](Percolator/Verify/Promises.lean#L3610) — unified waterfall theorem combining 5-bucket vault conservation, the per-market buffer law, `PotMutex` (insurance repaid before the payout pot refills), fronting-only insurance cap, exact wrapping front counters, and pro-rata settlement.

---

## What a trader gets

### 1. Your money is where the exchange says it is.
- **Promise:** Every dollar on the books (collateral, insurance, payout pots, rewards, and market buffers) sits in one token vault that no key controls.
- **Example:** You deposit $10,000 and do nothing; whatever anyone else does, your balance never goes down.
- **Catch:** Unsolicited token transfers sent straight to the vault outside an exchange deposit can leave extra uncounted tokens there, never a shortage.
- **Theorem & status:** [`deposit_credited_and_vault_solvent`](Percolator/Verify/Promises.lean#L2212) — **All sequences** (proven from a valid initialized exchange state, assuming SHA-256 second-preimage resistance for the vault address).

### 2. Only you can move your money or trade for you.
- **Promise:** Nobody else can withdraw from your account, trade from it, close it, or change who owns it. Without your signature, exactly six things can happen to it:
  - someone deposits into it;
  - your profit or loss is settled at the current mark price;
  - a position is liquidated because it fell below maintenance margin;
  - a position is reduced by ADL because a trader on the other side went bankrupt, and removed if ADL took all of it;
  - a position is closed after the market's oracle has died or its buffer emptied and the exit window has passed;
  - you are paid out when a closed market is settled.
  If you have opted in to a market-maker program as a liquidity provider, it can also fill you, within the cost limits in item 4.
- **Example:** You hold $5,000 in an account with no market-maker opt-in and sign nothing; no counterparty or operator can pull funds out or open a trade on your account.
- **Catch:** Once you opt in to a market-maker program, it can fill your account up to the exchange's fee, spread, and margin limits without another signature from you.
- **Theorem & status:** [`only_you_or_your_opted_in_matcher_can_trade`](Percolator/Verify/Promises.lean#L2339), [`account_balance_ledger_exact_and_bounded`](Percolator/Verify/Promises.lean#L3097) — **All sequences**.

### 3. You open a long against a market maker.
- **Promise:** The market maker is only the other side of the trade. After the fill they cannot close your long, shrink it, change its entry price, raise your fee or margin, or stop you withdrawing collateral above your initial margin.
- **Example:** You buy 1 BTC at $60,000 with $6,000 of collateral. The market maker would like you out. Their only tool is the one everyone has: the price has to move against you until you are below maintenance margin.
- **Catch:** If the market maker also runs that market's oracle, they can move the price, at most by the speed limit each slot.
- **Theorem & status:** [`only_you_or_your_opted_in_matcher_can_trade`](Percolator/Verify/Promises.lean#L2339), [`market_rules_frozen_no_admin`](Percolator/Verify/Promises.lean#L3043), [`withdraw_above_im_in_one_tx`](Percolator/Verify/Promises.lean#L2265) — **All sequences** for counterparty isolation and frozen market rules; **one transaction** for withdrawal (assuming block inclusion and fresh account preconditions).

### 4. What a trade can cost you.
- **Promise:** The fee, at the rate set when the market was created and never changed, and the gap between your fill price and the mark price. When you open, the fill must be within the speed limit of the mark. Any loss you already carry on that position is settled at the same time. Nothing else leaves your account.
- **Example:** Fee 0.05%, you buy $60,000 of BTC at a fill $30 above mark: you pay $30 fee and $30 spread.
- **Catch:** On a fill through a market-maker program you opted into, the all-sequences proof enforces the fee, spread, and speed-limit caps, not your signed limit price.
- **Theorem & status:** Signed-trade and matcher-trade clauses of [`BoundedEventValid`](Percolator/Verify/Spec.lean#L1739) (via [`account_balance_ledger_exact_and_bounded`](Percolator/Verify/Promises.lean#L3097)) — **All sequences**. **Weaker:** a market-maker fill is not tied in the all-sequences statement to your signed limit price.

### 5. What holding a position can cost you.
- **Promise:** Only the price moving against you, and funding. The mark price can move at most the speed limit per slot, and half that on back-to-back slots. Funding is capped at a rate set when the market was created and never changed. Fees, margins, the speed limit, and the oracle key can never be changed.
- **Example:** Speed limit 0.75%. On a $60,000 long, the most you can lose to a mark move in one slot is $450.
- **Catch:** The speed limit caps how fast the mark price moves per slot, not whether the oracle reports true external spot; an empty market with zero open interest snaps directly to a new price.
- **Theorem & status:** [`price_speed_limit_and_survival`](Percolator/Verify/Promises.lean#L2471), [`trade_fee_and_funding_bounded`](Percolator/Verify/Promises.lean#L2395), [`market_rules_frozen_no_admin`](Percolator/Verify/Promises.lean#L3043) — **All sequences** for move magnitude and frozen rules; **one instruction** for price-move direction and exact built-in funding linkage ([`T5.op4_updateOracle_exact_k_direction_and_funding`](Percolator/Verify/T5OracleAuth.lean#L1305)).

### 6. Liquidation.
- **Promise:** A position can be liquidated only when it is below maintenance margin. The fee is capped at the rate set when the market was created and never changed. Your other positions are not touched.
- **Example:** Your BTC long requires $3,000 of maintenance margin and your account holds $3,200 backing it; nobody can liquidate it, and if a move pushes you below $3,000, the liquidation fee stays within the market's cap while your other positions remain untouched.
- **Catch:** Collateral above maintenance margin backs all your positions, so a loss on one can leave another with no cushion.
- **Theorem & status:** [`liquidation_only_below_mm_with_capped_fee`](Percolator/Verify/Promises.lean#L2630) — **All sequences** for other positions remaining untouched and bounded collateral impact. **Weaker:** the exact below-maintenance trigger and fee cap (`CompiledLiqTriggerAndFee`) are proven for the liquidation instruction, while the all-sequences statement does not tie those internal trigger/fee numbers directly to your account bytes.

### 7. You open a position in a hostile market.
- **Promise:** Say the market's creator runs its oracle and walks the price against you. The worst case is that you lose everything in that account except the maintenance margin locked on your other positions. That locked margin cannot be taken, and the hostile market's losses never become bad debt in another market.
- **Example:** One account holds $10,000. A BTC long has $2,000 of maintenance margin locked, a NEWCOIN position has $1,000 locked, and $7,000 is free collateral. NEWCOIN is walked against you. You can lose the $1,000 and the $7,000. The $2,000 on BTC stays.
- **Catch:** The BTC long is then sitting exactly at maintenance margin, so the next move against it makes it liquidatable. To cap the damage at what you put into NEWCOIN, trade NEWCOIN from its own account.
- **Theorem & status:** Refresh and liquidation clauses of [`BoundedEventValid`](Percolator/Verify/Spec.lean#L1739); [`cross_market_rug_isolation`](Percolator/Verify/Promises.lean#L2555) — **All sequences**.

### 8. Getting paid when you win.
- **Promise:** Your profit is never haircut while your market is live. It is paid from what that market's losers pay in (or from its bad-debt buffer), and if losers have not settled yet you wait or the market's insurance fund fronts you early up to its creation-time cap — with fronted insurance always repaid first before a single dollar enters the payout pot. Only if a bad-debt charge empties the market's buffer is the market turned off for good, and only then can unpaid profit be cut, pro-rata.
- **Example:** You win $500 while the market's payout pot holds $200 and insurance fronting is off; you wait for $300 of losing positions to settle. If a loser goes bankrupt owing $300 and the market's buffer holds $1,000, the buffer pays the $300 and you stay paid in full while the market keeps trading. If a larger bankruptcy empties the buffer leaving $400 total for $500 of winner claims, the market turns off for good and every unpaid winner takes the same 20% cut ($0.80 on the dollar).
- **Catch:** Insurance fronting stops once a market enters wind-down, and integer floor division leaves sub-cent rounding dust in favor of later claimants.
- **Theorem & status:** [`winnings_paid_prorata_no_queue_jumping`](Percolator/Verify/Promises.lean#L2825), [`pot_mutex_insurance_waits_for_losers_trace`](Percolator/Verify/Promises.lean#L3477), [`buffer_law_only_auth_or_own_market_shortfall`](Percolator/Verify/Promises.lean#L3518), [`front_counter_exact_until_resolution_trace`](Percolator/Verify/Promises.lean#L3564), [`bankruptcy_waterfall_end_to_end_promise`](Percolator/Verify/Promises.lean#L3610) — **All sequences** for "no more than your share", non-decreasing pro-rata ratio, `PotMutex` (`realizedPool = 0 ∨ insFronted = 0`), per-market buffer isolation & death on zero, and exact wrapping front counters. **Weaker:** "paid in full when the pot covers it", senior repayment arithmetic, and exact `min(sf, buffer)` buffer-charge arithmetic are proven for compiled helpers ([`T10.compiled_realizeWinnerPnl_exact_payout_and_fronting_guards`](Percolator/Verify/T10Rounding.lean#L2133), [`T10.compiled_creditMarketFromLoser_senior_repayment`](Percolator/Verify/T10Rounding.lean#L1105), [`T10.compiled_writeOffShortfall_buffer_charge_exact`](Percolator/Verify/T10Rounding.lean#L2249)) rather than the whole all-sequences trace.

### 9. ADL.
- **Promise:** Your position can be reduced without your consent only when a trader on the other side of the same market goes bankrupt while the market remains live. It is reduced at the mark price, by the same proportion as everyone else on your side.
- **Example:** A long in your market goes bankrupt owing $1,000 more than their collateral and locked margin while the market's buffer covers it and stays live; your winning short is scaled down proportionally at the mark price alongside all other shorts in that market, while positions in other markets are untouched.
- **Catch:** Integer scaling rounds down to whole units, leaving at most 1 unit of rounding difference per account relative to ideal pro-rata scaling.
- **Theorem & status:** [`adl_only_on_own_market_bankruptcy_and_value_bounded`](Percolator/Verify/Promises.lean#L2704), [`no_non_bankruptcy_adl_dilution_trace`](Percolator/Verify/Promises.lean#L2780) — **All sequences**.

### 10. If the oracle dies (or the buffer empties).
- **Promise:** Anyone can start a wind-down once the oracle passes its staleness limit set at market creation, and a bad-debt charge that empties the market's buffer enters wind-down automatically in the same transaction. After the exit window, anyone can close open positions one leg at a time at the last mark, settle the market, and let you withdraw. A dead market never blocks your other markets.
- **Example:** Your market's oracle stops updating past its staleness limit (or a bankruptcy empties its buffer) while you hold $10,000 of collateral — even after a 3:1 non-exact ADL leaves a tiny dust position on one side. Once in wind-down and past the exit window, anyone closes every open leg one by one without needing any counterparty or owner signature, resolves the market, and lets you withdraw while your other markets keep operating normally.
- **Catch:** On a live market with a fresh oracle and non-empty buffer, closing an open position still requires a counterparty; exiting a dead market assumes transactions are included in blocks.
- **Theorem & status:** [`change1_winddown_bounded_termination_promise`](Percolator/Verify/Promises.lean#L3752) ([`Liveness.p8_winddown_activeLegs_bounded_termination`](Percolator/Verify/Liveness.lean#L5782) using the `activeLegs` measure via `LeanSVM.Verify.activeLegs_winddown_bounded_termination` + [`Liveness.change1_winddown_step_progress`](Percolator/Verify/Liveness.lean#L5797)), [`outage_exit_bounded_slots_and_txs`](Percolator/Verify/Promises.lean#L2885), [`Liveness.p8_all_outage_exit_ops_constructive`](Percolator/Verify/Liveness.lean#L5446). Exercised by [`boring_45_s10_winddown_nonexact_adl_terminates`](svm-runner/src/boring_tests.rs#L9888)–[`boring_49_change2_buffer_charge_repays_front_and_orphan_sweep`](svm-runner/src/boring_tests.rs#L9892) (3:1 non-exact ADL wind-down, covered-bad-debt trading, empty-buffer wind-down & counters, and buffer-charge senior front repayment + orphan sweep). **Honest scope:** `change1_winddown_step_progress` proves compiled single-tx `Op 13` progress on any open leg after `exitWindow` (strictly lowering `activeLegs` and `rawBasisLong + rawBasisShort` while preserving `oi ≤ rawBasis` and zeroing the final leg), and `p8_winddown_activeLegs_bounded_termination` proves bounded `ReachWithin` termination in `≤ activeLegs` steps for any invariant-preserving step relation; a chain-level side-sum invariant tying step progress to whole traces is next.

### 11. Withdrawing.
- **Promise:** If you are above initial margin after the withdrawal, one transaction signed by you gets the money out. A stalled oracle does not block it.
- **Example:** Your portfolio holds $8,000 of collateral against $5,000 of initial margin; a single transaction signed by you withdraws $3,000 directly to your token account even if one market's oracle is stalled.
- **Catch:** Your withdrawal transaction must refresh any active non-bankrupt positions in the same slot and be included in a block.
- **Theorem & status:** [`withdraw_above_im_in_one_tx`](Percolator/Verify/Promises.lean#L2265) — **One transaction**, given block inclusion and the [`ChainWithdrawReady`](Percolator/Verify/Liveness.lean#L2102) preconditions (active legs refreshed in `c.slot` with `bankruptMark = 0`, valid quote mint/vault/destination token accounts, and sufficient vault/capital balances).

---

## What each sentence rests on

"All sequences" means the theorem covers every sequence of transactions by anyone. "One instruction" means it is proven for that instruction, but the all-sequences promise does not say it yet. Theorems are in [`Percolator/Verify/Promises.lean`](Percolator/Verify/Promises.lean) unless noted.

| # | Sentence | Theorem | Status |
|---|---|---|---|
| 1 | Books are backed (5 buckets); idle balance never falls | `deposit_credited_and_vault_solvent` | All sequences |
| 2 | No unsigned withdrawal, trade or close; the six events | `only_you_or_your_opted_in_matcher_can_trade`, `account_balance_ledger_exact_and_bounded` | All sequences |
| 3 | Counterparty cannot alter your position or terms, or block a withdrawal | the two above, `market_rules_frozen_no_admin`, `withdraw_above_im_in_one_tx` | All sequences, except the withdrawal, which is proven for one transaction |
| 4 | A trade costs fee plus spread | signed-trade and matcher-trade clauses of `BoundedEventValid` (`Spec.lean`) | All sequences. **Weaker:** a matcher fill is not tied to your signed limit price |
| 5 | Speed limit, funding cap, frozen rules | `price_speed_limit_and_survival`, `trade_fee_and_funding_bounded`, `market_rules_frozen_no_admin` | All sequences for the size of a move and frozen rules. **One instruction** for the direction of the move and the funding cap (`T5.op4_updateOracle_exact_k_direction_and_funding`) |
| 6 | Liquidated only below maintenance; fee capped; other positions untouched | `liquidation_only_below_mm_with_capped_fee` | Other positions untouched: all sequences. **Weaker:** trigger and fee are proven for the instruction; the all-sequences statement does not tie them to your account |
| 7 | Other positions keep their locked maintenance margin; no bad debt in other markets | refresh and liquidation clauses of `BoundedEventValid`; `cross_market_rug_isolation` | All sequences |
| 8 | Never haircut while live; buffer pays bad debt first & empties into wind-down; losers/buffer repay insurance before pot fills; pro-rata cut only after wind-down | `bankruptcy_waterfall_end_to_end_promise`, `buffer_law_only_auth_or_own_market_shortfall`, `front_counter_exact_until_resolution_trace`, `winnings_paid_prorata_no_queue_jumping`, `pot_mutex_insurance_waits_for_losers_trace` | All sequences for 5-bucket conservation, buffer isolation & death on zero, exact wrapping front counters, `PotMutex`, and "no more than your share". **Weaker:** "paid in full when the pot covers it", senior repayment, and exact `min(sf, buffer)` charge arithmetic are proven for compiled helpers (`T10.compiled_realizeWinnerPnl_exact_payout_and_fronting_guards`, `T10.compiled_creditMarketFromLoser_senior_repayment`, `T10.compiled_writeOffShortfall_buffer_charge_exact`) |
| 9 | ADL only on a bankruptcy in your market, pro-rata | `adl_only_on_own_market_bankruptcy_and_value_bounded`, `no_non_bankruptcy_adl_dilution_trace` | All sequences |
| 10 | Exit after oracle death or buffer depletion | `change1_winddown_bounded_termination_promise` (`Liveness.p8_winddown_activeLegs_bounded_termination`, `Liveness.change1_winddown_step_progress`, `activeLegs` measure), `outage_exit_bounded_slots_and_txs`, `Liveness.p8_all_outage_exit_ops_constructive` | **Single-leg step progress + `activeLegs` bounded termination proven; full trace link pending.** `percolator.so` closes one leg at a time via `Op 13 ClearDeadLeg` (`Op 15 ForceClosePair` deleted; `boring_45`–`boring_49`). `change1_winddown_step_progress` proves compiled `Op 13` progress on any open leg after `exitWindow`, and `p8_winddown_activeLegs_bounded_termination` proves `ReachWithin` termination in `≤ activeLegs` steps; chain-level side-sum invariant is next |
| 11 | One-transaction withdrawal | `withdraw_above_im_in_one_tx` | One transaction, given block inclusion and `ChainWithdrawReady` (same-slot leg freshness with `bankruptMark = 0`, valid mint/vault/destination token accounts, and post-withdrawal collateral `≥ totalIm`) |
