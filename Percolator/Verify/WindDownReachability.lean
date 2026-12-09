/-
  Percolator.Verify.WindDownReachability — Inductive Reachability of `CrossMarginWindDownReadyInv` (Gap E / #28)
  Barrel module re-exporting all 5 parallel submodules:
    1. `Common`       — lifecycle invariants, SVM delta/multi-market combinators, chain lifts, & shared dispatch helpers
    2. `SimpleOps`    — admin, fee/insurance/buffer/reward, status, & resolved-sweep opcodes (`Op 4, 6, 7, 8, 9, 14, 16, 18, 22, 24, 25`)
    3. `LifecycleOps` — init, market-creation, portfolio, close, refresh-leg, & claim-resolved opcodes (`Op 0, 2, 5, 10, 17, 19`)
    4. `TradeOps`     — trade kernels (`tradeCore_step`, `tradeNettedCore_step`) & trade opcodes (`Op 11, 13`)
    5. `Op12`         — liquidation opcode (`Op 12`: `handleLiquidate`)
  Pure Lean 4 kernel ONLY: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 warnings.
-/
import Percolator.Verify.WindDownReachability.Common
import Percolator.Verify.WindDownReachability.SimpleOps
import Percolator.Verify.WindDownReachability.LifecycleOps
import Percolator.Verify.WindDownReachability.TradeOps
import Percolator.Verify.WindDownReachability.Op12
