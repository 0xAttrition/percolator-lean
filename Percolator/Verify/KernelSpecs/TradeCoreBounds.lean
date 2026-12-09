/-
  Percolator.Verify.KernelSpecs.TradeCoreBounds
  Barrel module re-exporting all TradeCoreBounds submodules and proving the unified
  `kernel_tradeCore_spec` and `kernel_tradeNettedCore_spec` theorems.
-/
import Percolator.Verify.KernelSpecs.TradeCoreBounds.CallerFrame
import Percolator.Verify.KernelSpecs.TradeCoreBounds.TradeCoreCap
import Percolator.Verify.KernelSpecs.TradeCoreBounds.Netted

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Internal

/-- **Unified Kernel Spec of `Program.tradeCore`**: ONE unconditional proof consumed directly
    by BOTH Op 11 (`HandlerFramesB`) AND Op 23 (`HandlerFramesC`). Combines `TradeCoreCorePost`
    (4-bucket conservation, `SvmMktMaxFrontValid` + origination-cap disjunction, implication-form
    `SvmMktAdlProRataInv`, `SvmMktFrontCounterInv`, `bufUnchanged`, P4 value conservation, `OtherMktLegsPres`),
    `TradeCoreCapPost` (exact fee/spread/settlement-loss/`svmPflTotalCap`/`SvmPflLegsClean`), and
    `CallerFramePres` (caller stack preservation). -/
theorem kernel_tradeCore_spec (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 736)
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    TradeCorePost dData mData fLData fSData 736
      (s.readU8 (argsPtr + 8))
      (s.readU64 (argsPtr + 16)).toNat
      (s.readU64 (argsPtr + 24)).toNat
      (s.readU8 (argsPtr + 9)) s s' :=
  have hNeedLe : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) ≤ 736 := by
    unfold tradeCoreStackNeed; split <;> omega
  ⟨(kernel_tradeCore_core_spec dData mData fLData fSData argsPtr s s'
     hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS (hSp.mono hNeedLe) hok).mono hNeedLe,
   kernel_tradeCore_cap_spec dData mData fLData fSData argsPtr s s'
     hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS (hSp.mono hNeedLe) hok,
   (cf_tradeCore hd hm hfL hfS (hSp.mono hNeedLe) hok).mono hNeedLe,
   (kernel_tradeCore_effQtyPos_spec dData mData fLData fSData argsPtr s s'
     hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS (hSp.mono hNeedLe) hok).toSym⟩

/-- **Unified Kernel Spec of `Program.tradeNettedCore`** (Mode 4 atomic auto-netting + flip):
    ONE unconditional proof consumed directly by BOTH Op 11 (`HandlerFramesB`) AND Op 23
    (`HandlerFramesC`), bundling `TradeCoreCorePost`, `TradeCoreCapPost`, `CallerFramePres`, and
    `TradeCoreEffQtyPostSym`. -/
theorem kernel_tradeNettedCore_spec (dData mData fBuyer fSeller argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSp : StackRoom s 2232)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    TradeCorePost dData mData fBuyer fSeller 2232 4
      (s.readU64 (argsPtr + 16)).toNat
      (s.readU64 (argsPtr + 24)).toNat
      (s.readU8 (argsPtr + 9)) s s' :=
  ⟨kernel_tradeNettedCore_core_spec dData mData fBuyer fSeller argsPtr s s'
     hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSp hok,
   kernel_tradeNettedCore_cap_spec dData mData fBuyer fSeller argsPtr s s'
     hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSp hok,
   cf_tradeNettedCore hd hm hfB hfS hSp hok,
   ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => h.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩⟩

end Percolator.Verify.KernelSpecs
