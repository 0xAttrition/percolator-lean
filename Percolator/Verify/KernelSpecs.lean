/-
  Percolator.Verify.KernelSpecs
  Barrel module re-exporting all 6 `Program.lean`-aligned kernel specification modules:
    1. `Primitives`      — geometry, stack-budget, write-footprint & math primitive specs
    2. `Waterfall`       — loser credit, shortfall, firewall, realize, trade fee, resolved dust
    3. `LegsAndFresh`    — leg margin sync/credit/debit/free, settle & refresh, spread, matcher, funding, freshness
    4. `TradeCore`       — `bilateralReduceCore`, `tradeCore`, `tradeNettedCore` core specs
    5. `TradeCoreBounds` — `CallerFramePres` & bounded-trade capital, fee, spread, effQty, margin specs
    6. `LockedMm`        — `SvmPflTotalLockedMmExact` & `OtherMktLegsPres` across all kernels

  Every public definition/theorem remains in `namespace Percolator.Verify.KernelSpecs`
  with its exact original fully-qualified name and type signature.
-/
import Percolator.Verify.KernelSpecs.Primitives
import Percolator.Verify.KernelSpecs.Waterfall
import Percolator.Verify.KernelSpecs.LegsAndFresh
import Percolator.Verify.KernelSpecs.TradeCore
import Percolator.Verify.KernelSpecs.TradeCoreBounds
import Percolator.Verify.KernelSpecs.LockedMm
