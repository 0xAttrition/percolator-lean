/-
  Selected-target multi-leg liquidation theorem for Issue #129.
  Quantifies resources ONLY over the selected underfunded target leg (no `PortfolioSynced`
  premise and no per-deficient-leg universal resource quantification), covering portfolios
  with positive free capital (`capital > 0`) and multiple underfunded legs on distinct markets.
-/
import Percolator.Verify.TypedLiqSolventPnl
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqSelected

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedLiqMultiLegMode1 Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqMultiLegCover Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedLiqMultiLegComplete Percolator.Verify.TypedLiqSolventPnl
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMode1Exists
open Percolator.Verify.TypedLiqMode1Helpers Percolator.Verify.TypedLiqForwardHelpers

structure TakeoverResourcesNoPnl (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  tokProg : AccountView
  kp : AccountView
  ko : AccountView
  pid : Ptr
  nAcc : UInt64
  freshCtx : Ptr
  ctxNonzero : freshCtx ≠ 0
  i : UInt64
  k : UInt64
  slot : UInt64
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  HK : PortfolioHeader
  LK : Leg
  frame : TypedTradeWire3.QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr victim) (AccountView.dataPtr kp)
  idx : i.toNat < 8
  kidx : k.toNat < 8
  reads : Ctx s s (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  kreads : Ctx s s (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr kp)
    (legPtrAt (AccountView.dataPtr kp) k) D M HK LK
  room : StackRoom s 1000
  nine : decide (nAcc ≥ 9) = true
  cursors : AccountView.nextCursor tokProg s = .ok kp s ∧ AccountView.nextCursor kp s = .ok ko s
  guards : TypedLiqMode1.TakerGuards dex victim kp ko pid s
  marketKey : ∀ u, MemStackOr s u (TypedTradeWire3.QuadWall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
    readPubkey u (AccountView.keyPtr mkt) = L.market
  keyValid : SpanValid (AccountView.keyPtr mkt) 32
  keyDisj : spansDisjoint (AccountView.keyPtr mkt) 32 (AccountView.dataPtr kp) PflOff.size
  active : L.active ≠ 0
  side : L.side ≠ SIDE_FLAT
  risk : 0 < L.rawBasis.toNat
  lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat
  capFit : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64
  mmLe : L.cachedMm.toNat ≤ H.totalMm.toNat
  mmPos : 0 < L.cachedMm.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  kfree : LK.active = 0
  kocc : ∀ j : UInt64, j.toNat < k.toNat →
    (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).active ≠ 0
  kmiss : ∀ j : UInt64, j.toNat < 8 →
    (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).marketId ≠ M.marketId
  kother : ∀ j : UInt64, j.toNat < 8 → j ≠ k →
    (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).side = SIDE_FLAT
  kmm : HK.totalMm.toNat + M.minMm.toNat < 2 ^ 64
  kim : HK.totalIm.toNat + M.minMm.toNat < 2 ^ 64
  kcap : HK.capital.toNat + HK.totalLockedMm.toNat < 2 ^ 64
  kcnt : M.activeLegs.toNat + 1 < 2 ^ 64
  kfits : SyncFits (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis) (bumped M) HK
  kback : newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.mmBps ≤ HK.capital.toNat
  kcover : HK.totalIm.toNat +
    newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
      (bumped M) M.imBps ≤ HK.capital.toNat + HK.totalLockedMm.toNat
  mktArr : Ptr
  ctxLow : s.stackSp.toNat ≤ freshCtx.toNat
  ctxHigh : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat
  arrLow : s.stackSp.toNat ≤ mktArr.toNat
  arrHigh : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat
  ctxPid : s.readU64 freshCtx = pid
  ctxArray : s.readU64 (freshCtx + 8) = mktArr
  ctxLength : s.readU64 (freshCtx + 16) = 1
  ctxHead : s.readU64 mktArr = mkt
  nonzero : mkt ≠ 0
  magic : M.magic = MAGIC_MARKET
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  pubkeys : ∀ u, MemStackOr s u (TypedTradeWire3.QuadWall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
    readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid ∧
    u.readU64 (mkt + ABI.accDataLenOffset) = Market.size

/-- Supply the internally derived settled PnL to the existing takeover proof. -/
def TakeoverResourcesNoPnl.withPnl {s : SvmState} (r : TakeoverResourcesNoPnl s)
    (pnl : r.L.posPnl = 0) : TakeoverResources s where
  dex := r.dex
  mkt := r.mkt
  victim := r.victim
  tokProg := r.tokProg
  kp := r.kp
  ko := r.ko
  pid := r.pid
  nAcc := r.nAcc
  freshCtx := r.freshCtx
  ctxNonzero := r.ctxNonzero
  i := r.i
  k := r.k
  slot := r.slot
  D := r.D
  M := r.M
  H := r.H
  L := r.L
  HK := r.HK
  LK := r.LK
  frame := r.frame
  idx := r.idx
  kidx := r.kidx
  reads := r.reads
  kreads := r.kreads
  room := r.room
  nine := r.nine
  cursors := r.cursors
  guards := r.guards
  marketKey := r.marketKey
  keyValid := r.keyValid
  keyDisj := r.keyDisj
  active := r.active
  side := r.side
  risk := r.risk
  lockLe := r.lockLe
  capFit := r.capFit
  mmLe := r.mmLe
  mmPos := r.mmPos
  mm := r.mm
  im := r.im
  liveOi := r.liveOi
  kfree := r.kfree
  kocc := r.kocc
  kmiss := r.kmiss
  kother := r.kother
  kmm := r.kmm
  kim := r.kim
  kcap := r.kcap
  kcnt := r.kcnt
  kfits := r.kfits
  kback := r.kback
  kcover := r.kcover
  mktArr := r.mktArr
  ctxLow := r.ctxLow
  ctxHigh := r.ctxHigh
  arrLow := r.arrLow
  arrHigh := r.arrHigh
  ctxPid := r.ctxPid
  ctxArray := r.ctxArray
  ctxLength := r.ctxLength
  ctxHead := r.ctxHead
  nonzero := r.nonzero
  magic := r.magic
  fresh := r.fresh
  pubkeys := r.pubkeys
  pnl := pnl

structure Mode1TakeoverAtNoPnl {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) (u : SvmState) where
  resources : TakeoverResourcesNoPnl u
  dex : resources.dex = h.dex
  mkt : resources.mkt = h.mkt
  victim : resources.victim = h.victim
  tokProg : resources.tokProg = h.tokProg
  pid : resources.pid = h.pid
  nAcc : resources.nAcc = h.nAcc
  index : resources.i = h.i
  slot : resources.slot = h.slot
  marketId : resources.M.marketId = h.M.marketId
  side : resources.L.side = h.L.side
  raw : resources.L.rawBasis = h.L.rawBasis
  count : activeLegCount u h.p = activeLegCount h.sIn h.p

structure Mode1PostFreshResourcesNoPnl {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    (b : SvmState) (ctx : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) where
  notionalFit : coverNotionalNat h.L M < 2 ^ 64
  feeBps : M.liqFeeBps.toNat ≤ BPS_DEN.toNat
  fee : ∀ w, MemStackOr b w (fun _ => False) → StackRoom w 1400 → TypedLiqMultiLegComplete.Mode1FeeMathTrace h b M w →
    FeeBlockResources w h.d h.m h.p (legPtrAt h.p h.i) D H L (mtmFee H L h.L M)
      h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex)
  takeover : ∀ w u, MemStackOr b w (fun _ => False) → TypedLiqMultiLegComplete.Mode1FeeMathTrace h b M w →
    TypedLiqPhases.liqFeeBlock h.d h.p (legPtrAt h.p h.i) H.capital L.lockedMm (mtmFee H L h.L M)
      h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex) w = .ok () u →
    Ctx u u h.d h.m h.p (legPtrAt h.p h.i) (TypedLiqPhases.feeDex D (mtmFee H L h.L M)) M
      (feeHeader H (mtmFee H L h.L M)) (feeLeg H L (mtmFee H L h.L M)) →
    Nonempty {r : Mode1TakeoverAtNoPnl h u // r.resources.freshCtx = ctx}

structure Mode1MtmConditionsNoPnl (input : Ptr) (s : SvmState) where
  wire : Mode1MtmWire input s
  settlement : SolventSettlementResources wire.D wire.M wire.H wire.L
  continuation : ∀ t D M H L,
    settleAndRefreshLeg wire.d wire.m wire.p wire.i wire.slot false wire.sIn = .ok 0 t →
    Ctx wire.sIn t wire.d wire.m wire.p (legPtrAt wire.p wire.i) D M H L →
    Nonempty {r : Mode1FreshResources wire t H L //
      ∀ b, checkAllLegsFreshLoop wire.p
          (freshSetupState wire.mkt wire.pid r.trailStart
            (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t).stackSp wire.slot 0 false
          (freshSetupState wire.mkt wire.pid r.trailStart
            (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t) = .ok () b →
        Ctx wire.sIn b wire.d wire.m wire.p (legPtrAt wire.p wire.i) D M H L →
        Nonempty (Mode1PostFreshResourcesNoPnl wire b
          (freshSetupState wire.mkt wire.pid r.trailStart
            (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t).stackSp D M H L)}

/-- Settlement establishes zero PnL, freshness keeps the same leg, and fees only change its lock. -/
def Mode1MtmConditionsNoPnl.withPnl {x : Ptr} {s : SvmState} (h : Mode1MtmConditionsNoPnl x s)
    (zero : legShortfallNat h.wire.H h.wire.L h.wire.M = 0) : TypedLiqMultiLegComplete.Mode1MtmConditions x s where
  wire := h.wire
  settlement := h.settlement
  continuation := by
    intro t D M H L settle ct
    have pnl : L.posPnl = 0 := by
      rw [← ct.rl]
      exact solvent_pnl_zero h.wire h.settlement zero settle
    obtain ⟨⟨fresh, post⟩⟩ := h.continuation t D M H L settle ct
    refine ⟨fresh, ?_⟩
    intro b freshRun cb
    obtain ⟨r⟩ := post b freshRun cb
    refine ⟨{ notionalFit := r.notionalFit, feeBps := r.feeBps, fee := r.fee, takeover := ?_ }⟩
    intro w u bw trace feeRun cu
    obtain ⟨⟨tr, ctxEq⟩⟩ := r.takeover w u bw trace feeRun cu
    have leg : tr.resources.L = feeLeg H L (mtmFee H L h.wire.L M) := by
      have rd := tr.resources.reads.rl
      rw [tr.victim, tr.index] at rd
      exact rd.symm.trans cu.rl
    have settled : tr.resources.L.posPnl = 0 := by
      rw [leg]
      exact pnl
    exact ⟨⟨{ resources := tr.resources.withPnl settled
              dex := tr.dex
              mkt := tr.mkt
              victim := tr.victim
              tokProg := tr.tokProg
              pid := tr.pid
              nAcc := tr.nAcc
              index := tr.index
              slot := tr.slot
              marketId := tr.marketId
              side := tr.side
              raw := tr.raw
              count := tr.count }, ctxEq⟩⟩

/-- Target-only resources. Mode 0 compares account values and counts across the clock stack frame. -/
structure CompleteResourcesSelected (input : Ptr) (s sIn : SvmState) (p : Ptr) (i : UInt64)
    (M : Market) (H : PortfolioHeader) (L : Leg) where
  mode0 : 0 < legShortfallNat H L M →
    Nonempty {h : TypedLiqMultiLegComplete.MultiLegMode0Conditions input s //
      activeLegCount h.sIn p = activeLegCount sIn p ∧ AccountView.dataPtr h.victim = p ∧
      h.i = i ∧ h.M = M ∧ h.H = H ∧ h.L = L}
  mode1 : legShortfallNat H L M = 0 →
    Nonempty {h : Mode1MtmConditionsNoPnl input s //
      h.wire.sIn = sIn ∧ h.wire.p = p ∧ h.wire.i = i ∧
      h.wire.M = M ∧ h.wire.H = H ∧ h.wire.L = L}
  targetMtm : legShortfallNat H L M = 0 →
    H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M < newMarginNat L M M.mmBps

/-- A target leg `i` is open and individually underfunded relative to its cached maintenance
margin, without requiring `PortfolioSynced` or `capital = 0`. -/
def Underfunded (u : SvmState) (p : Ptr) (i : UInt64) : Prop :=
  legIsOpen (Leg.read u (legPtrAt p i)) = true ∧
  (PortfolioHeader.read u p).capital.toNat + (Leg.read u (legPtrAt p i)).lockedMm.toNat +
    (Leg.read u (legPtrAt p i)).posPnl.toNat < (Leg.read u (legPtrAt p i)).cachedMm.toNat

/-- Strict liquidation progress on the selected leg `i` via real compiled `Core.dispatch`. -/
def Progress (x : Ptr) (s u : SvmState) (p : Ptr) (i : UInt64) (M : Market) : Prop :=
  ∃ (mode : UInt8) (t : SvmState),
    ((mode = 0 ∧ 0 < legShortfallNat (PortfolioHeader.read u p)
        (Leg.read u (legPtrAt p i)) M) ∨
      (mode = 1 ∧ legShortfallNat (PortfolioHeader.read u p)
        (Leg.read u (legPtrAt p i)) M = 0)) ∧
    Core.dispatch x s = .ok () t ∧
    (Leg.read t (legPtrAt p i)).rawBasis.toNat < (Leg.read u (legPtrAt p i)).rawBasis.toNat ∧
    (PortfolioHeader.read t p).totalMm.toNat < (PortfolioHeader.read u p).totalMm.toNat ∧
    activeLegCount t p < activeLegCount u p

/-- Selected-target multi-leg liquidation theorem: quantifies `CompleteResourcesSelected` ONLY over
the chosen underfunded target leg `i`, dropping `PortfolioSynced` so `capital > 0` portfolios
with multiple deficient legs across distinct markets are covered directly. -/
theorem liquidate_selected {x p : Ptr} {s u : SvmState} {i : UInt64} {M : Market}
    (coh : PortfolioMarginCoherent u p) (hi : i.toNat < 8) (under : Underfunded u p i)
    (r : CompleteResourcesSelected x s u p i M (PortfolioHeader.read u p)
      (Leg.read u (legPtrAt p i))) :
    Progress x s u p i M := by
  have _ := hi
  by_cases positive : 0 < legShortfallNat (PortfolioHeader.read u p)
      (Leg.read u (legPtrAt p i)) M
  · obtain ⟨⟨h, hs, hp, idx, hm, hh, hl⟩⟩ := r.mode0 positive
    obtain ⟨t, -, run, post⟩ := TypedLiqMultiLegComplete.multiLeg_mode0_constructive h
    obtain ⟨-, -, count, -, -, -, mm, -, raw, -⟩ := post
    refine ⟨0, t, Or.inl ⟨rfl, positive⟩, run, ?_⟩
    have drop : activeLegCount t (AccountView.dataPtr h.victim) <
        activeLegCount h.sIn (AccountView.dataPtr h.victim) := by omega
    rw [hp, hs] at drop
    simpa only [hp, idx, hh, hl] using And.intro raw (And.intro mm drop)
  · have zero : legShortfallNat (PortfolioHeader.read u p)
        (Leg.read u (legPtrAt p i)) M = 0 := by omega
    obtain ⟨⟨h, hs, hp, idx, hm, hh, hl⟩⟩ := r.mode1 zero
    obtain ⟨openLeg, underBound⟩ := under
    have cachedPos : 0 < (Leg.read u (legPtrAt p i)).cachedMm.toNat := by omega
    have bundle : TargetBreach h.wire.sIn h.wire.p h.wire.i h.wire.M h.wire.H h.wire.L := by
      rw [hs, hp, idx, hm, hh, hl]
      exact ⟨coh, rfl, rfl, cachedPos, Nat.lt_of_lt_of_le (r.targetMtm zero) (Nat.le_add_right _ _)⟩
    have hz : legShortfallNat h.wire.H h.wire.L h.wire.M = 0 := by
      simpa only [hh, hl, hm] using zero
    obtain ⟨t, run, raw, mm, count⟩ :=
      TypedLiqMultiLegComplete.multiLeg_mode1_mtm_constructive (h.withPnl hz) bundle hz
    change (Leg.read t (legPtrAt h.wire.p h.wire.i)).rawBasis.toNat < h.wire.L.rawBasis.toNat at raw
    change (PortfolioHeader.read t h.wire.p).totalMm.toNat < h.wire.H.totalMm.toNat at mm
    change activeLegCount t h.wire.p < activeLegCount h.wire.sIn h.wire.p at count
    refine ⟨1, t, Or.inr ⟨rfl, zero⟩, run, ?_⟩
    simpa only [hs, hp, idx, hh, hl] using And.intro raw (And.intro mm count)

/-- Clean selected-target API with no caller-supplied takeover PnL or portfolio synchronization. -/
theorem liquidate_selected_clean {x p : Ptr} {s u : SvmState} {i : UInt64} {M : Market}
    (coh : PortfolioMarginCoherent u p) (hi : i.toNat < 8) (under : Underfunded u p i)
    (r : CompleteResourcesSelected x s u p i M (PortfolioHeader.read u p)
      (Leg.read u (legPtrAt p i))) : Progress x s u p i M :=
  liquidate_selected coh hi under r

/-- Existential wrapper: whenever any coherent portfolio has an underfunded target leg `i`
with selected-target resources, real `Core.dispatch` achieves strict liquidation progress. -/
theorem liquidate_exists_selected {p : Ptr} {u : SvmState}
    (coh : PortfolioMarginCoherent u p)
    (hSel : ∃ (i : UInt64) (x : Ptr) (s : SvmState) (M : Market),
      i.toNat < 8 ∧ Underfunded u p i ∧
      Nonempty (CompleteResourcesSelected x s u p i M (PortfolioHeader.read u p)
        (Leg.read u (legPtrAt p i)))) :
    ∃ (i : UInt64) (x : Ptr) (s : SvmState) (M : Market),
      i.toNat < 8 ∧ Progress x s u p i M := by
  obtain ⟨i, x, s, M, hi, under, ⟨r⟩⟩ := hSel
  exact ⟨i, x, s, M, hi, liquidate_selected coh hi under r⟩

end Percolator.Verify.TypedLiqSelected

#print axioms Percolator.Verify.TypedLiqSelected.Mode1MtmConditionsNoPnl.withPnl
#print axioms Percolator.Verify.TypedLiqSelected.liquidate_selected
#print axioms Percolator.Verify.TypedLiqSelected.liquidate_selected_clean
#print axioms Percolator.Verify.TypedLiqSelected.liquidate_exists_selected
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSelected."
