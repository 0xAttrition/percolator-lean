/-
  Liquidation margin-trigger characterization for Issue #139.
  Proves that `settleAndRefreshLeg` always ends by synchronizing `cachedMm` to
  `newMarginNat L M M.mmBps`, so any successful `handleLiquidate` satisfies
  `0 < shortfall ∨ equity < newMarginNat L M M.mmBps` (and when `shortfall = 0`,
  `0 < effNat`, and `adlDustNat = 0`, `equity < marginFloorNat ...`).
-/
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedTradeWire1
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedTradeWire1
open Percolator.Verify.TypedLiqMode1

namespace Percolator.Verify.TypedLiqMarginTrigger

abbrev leg (s : SvmState) (p i : Ptr) : Leg := Leg.read s (legPtrAt p i)

def mm (s : SvmState) (m p i : Ptr) : Nat :=
  let M := Market.read s m
  newMarginNat (leg s p i) M M.mmBps

def equity (s : SvmState) (p i : Ptr) : Nat :=
  (PortfolioHeader.read s p).capital.toNat + (leg s p i).lockedMm.toNat +
    (leg s p i).posPnl.toNat

def ValidLiq (input : Ptr) (s : SvmState) : Prop :=
  ∀ d m p l a v g sl id,
    TradeAndLiqOps.LiquidateBaseAccs.unpack input s = .ok (d, m, p, l, a, v, g, sl, id) s →
    checkDMP d m p id s = .ok () s → PFrame d.dataPtr m.dataPtr p.dataPtr

theorem synced {s t : SvmState} {d m p i cur : Ptr}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : syncLegMargins m p i cur s = .ok () t) :
    (leg t p i).cachedMm.toNat = mm t m p i := by
  obtain ⟨newMm, _, hMm, _, ctx, _, _, _⟩ :=
    syncLegMargins_spec pf hi cur s t rfl rfl rfl rfl room run
  show (Leg.read t (legPtrAt p i)).cachedMm.toNat =
    newMarginNat (Leg.read t (legPtrAt p i)) (Market.read t m) (Market.read t m).mmBps
  rw [ctx.rl, ctx.rm]
  exact hMm

theorem tail {s t : SvmState} {d m p i cur pp z sf : Ptr}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 48)
    (run : (do
      let pnl ← realizeWinnerPnl d m p pp
      storeU64 (legPtrAt p i) Leg.posPnlOff pnl
      syncLegMargins m p i cur
      pure z) s = .ok sf t) :
    (leg t p i).cachedMm.toNat = mm t m p i := by
  obtain ⟨pnl, s1, hRwp, hRest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s2, hSt, hRest2⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨_, s3, hSync, hPure⟩ := (bind_ok_iff ..).mp hRest2
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hPure
  have hStep := TypedCommitAndSplBridge.realizeWinnerPnl_stackStep d m p pp
    (room.mono (by decide)) hRwp
  have hRoom1 : StackRoom s1 40 := StackStep.room_after room hStep
  have hRoom2 : StackRoom s2 40 := StackRoom.of_sp_eq hRoom1 (storeU64_sp hSt)
  exact synced pf hi hRoom2 hSync

theorem settled {s t : SvmState} {d m p i cur sf : Ptr} {ab : Bool}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i cur ab s = .ok sf t) :
    (leg t p i).cachedMm.toNat = mm t m p i := by
  have fin : ∀ {u : SvmState} {k pp r0 : UInt64}, StackRoom u 48 →
      (do
        Leg.set_entryK (legPtrAt p i) k
        let pnl ← realizeWinnerPnl d m p pp
        storeU64 (legPtrAt p i) Leg.posPnlOff pnl
        syncLegMargins m p i cur
        pure r0) u = .ok sf t →
      (leg t p i).cachedMm.toNat = mm t m p i := by
    intro u k pp r0 hR h
    obtain ⟨_, u1, hEk, hTail⟩ := (bind_ok_iff ..).mp h
    exact tail pf hi (StackRoom.of_sp_eq hR (storeU64_sp hEk)) hTail
  unfold settleAndRefreshLeg at run
  obtain ⟨side, _, hSide, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (Leg.get_side_ok_iff ..).mp hSide
  obtain ⟨rawB, _, hRaw, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (Leg.get_rawBasis_ok_iff ..).mp hRaw
  obtain ⟨pp0, _, hPp, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (Leg.get_posPnl_ok_iff ..).mp hPp
  dsimp only at run
  split at run
  · obtain ⟨kSide, _, hK, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, rfl⟩ := (loadU64_ok_iff ..).mp hK
    obtain ⟨entryK, _, hEK, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, rfl⟩ := (Leg.get_entryK_ok_iff ..).mp hEK
    split at run
    · obtain ⟨gain, s1, hMul, run⟩ := (bind_ok_iff ..).mp run
      have hSt1 := (mulDiv64Sat_spec (by decide) (room.mono (by decide)) hMul).2.1
      obtain ⟨pp1, s2, hCsg, run⟩ := (bind_ok_iff ..).mp run
      have hSp2 : s2.stackSp = s1.stackSp := by
        unfold creditSatGain at hCsg
        obtain ⟨_, _, hG, hCsg1⟩ := (bind_ok_iff ..).mp hCsg
        obtain ⟨_, rfl⟩ := (Market.get_totalPosPnl_ok_iff ..).mp hG
        obtain ⟨_, _, hW, hP⟩ := (bind_ok_iff ..).mp hCsg1
        obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hP
        exact storeU64_sp hW
      exact fin (StackRoom.of_sp_eq (StackStep.room_after room hSt1) hSp2) run
    · split at run
      · obtain ⟨loss, s1, hMul, run1⟩ := (bind_ok_iff ..).mp run
        have hSt1 := (mulDiv64CeilSat_spec (by decide) (room.mono (by decide)) hMul).2.1
        obtain ⟨⟨pp1, sf1⟩, s2, hSfl, run2⟩ := (bind_ok_iff ..).mp run1
        have hSp2 := (TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab).1
          _ _ _ _ _ hSfl
        have hRoom2 : StackRoom s2 48 := StackRoom.of_sp_eq (StackStep.room_after room hSt1) hSp2
        split at run2
        · obtain ⟨st, _, hSt, run3⟩ := (bind_ok_iff ..).mp run2
          obtain ⟨_, rfl⟩ := (Market.get_status_ok_iff ..).mp hSt
          obtain ⟨buf, _, hBuf, run4⟩ := (bind_ok_iff ..).mp run3
          obtain ⟨_, rfl⟩ := (Market.get_buffer_ok_iff ..).mp hBuf
          split at run4
          · obtain ⟨_, s3, hW, run5⟩ := (bind_ok_iff ..).mp run4
            exact fin (StackRoom.of_sp_eq hRoom2 (storeU8_sp hW)) run5
          · exact fin hRoom2 run4
        · exact fin hRoom2 run2
      · exact fin (room.mono (by decide)) run
  · exact tail pf hi (room.mono (by decide)) run

theorem plain (M : Market) (L : Leg) (pos : 0 < effNat L M)
    (clean : adlDustNat (effNat L M)
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat = 0) :
    newMarginNat L M M.mmBps =
      marginFloorNat (effNat L M) M.markPrice.toNat M.mmBps.toNat M.minMm.toNat := by
  unfold newMarginNat marginAdlFloorNat marginFloorNat
  have hne : effNat L M ≠ 0 := by omega
  simp only [ite_eq_right hne, clean, Nat.add_zero]
  split
  case isTrue h =>
    exact absurd h.2 (Nat.not_lt_of_ge (Nat.le_max_left _ _))
  case isFalse =>
    rfl

/-- Unconditional liquidation trigger matching `TradeAndLiqOps.handleLiquidate`:
    every successful liquidation has either positive settlement shortfall (`0 < sf.toNat`)
    or `equity < mm` (where `mm = newMarginNat`, the ADL-dust-adjusted maintenance margin). -/
theorem trigger {s t : SvmState} {input : Ptr}
    (room : StackRoom s 2048) (valid : ValidLiq input s)
    (run : TradeAndLiqOps.handleLiquidate input s = .ok () t) :
    ∃ d m p l a v g sl id mode side n raw i cur mid sf ctx r u y z,
      LiqHead input s d m p l a v g sl id mode side n raw i cur mid sf ctx r u y z ∧
      (0 < sf.toNat ∨ equity u p.dataPtr i < mm u m.dataPtr p.dataPtr i) := by
  obtain ⟨d, m, p, l, a, v, g, sl, id, mode, side, n, reqQty, raw, i, cur, mid, sf, ctx,
      r, u, y, z, hHead, hExt, _⟩ := handleLiquidate_trigger_and_exact_fee room valid run
  have pf := valid d m p l a v g sl id hHead.1.1 hHead.2.2.1
  have hi : i.toNat < 8 := hHead.2.2.2.2.2.2.2.2.1
  have hIn := hHead.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSettle := hHead.1.2.2.2.2.2.2
  have hRoomIn : StackRoom r 56 := StackStep.room_after (room.mono (by decide)) hIn.2
  have hCm := settled pf hi hRoomIn hSettle
  refine ⟨d, m, p, l, a, v, g, sl, id, mode, side, n, raw, i, cur, mid, sf, ctx,
    r, u, y, z, hHead, ?_⟩
  rcases hExt.1 with hSf | hEq
  · exact Or.inl hSf
  · exact Or.inr (hCm ▸ hEq)

/-- Clean-margin specialization of `trigger`: when `sf = 0`, `0 < effNat`, and `adlDustNat = 0`,
    `equity < marginFloorNat (effNat L M) markPrice mmBps minMm`. -/
theorem trigger_marginFloor {s t : SvmState} {input : Ptr}
    (room : StackRoom s 2048) (valid : ValidLiq input s)
    (run : TradeAndLiqOps.handleLiquidate input s = .ok () t) :
    ∃ d m p l a v g sl id mode side n raw i cur mid sf ctx r u y z,
      LiqHead input s d m p l a v g sl id mode side n raw i cur mid sf ctx r u y z ∧
      (sf.toNat = 0 →
        let L := leg u p.dataPtr i
        let M := Market.read u m.dataPtr
        0 < effNat L M →
        adlDustNat (effNat L M)
          (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
          (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat = 0 →
        equity u p.dataPtr i <
          marginFloorNat (effNat L M) M.markPrice.toNat M.mmBps.toNat M.minMm.toNat) := by
  obtain ⟨d, m, p, l, a, v, g, sl, id, mode, side, n, raw, i, cur, mid, sf, ctx,
      r, u, y, z, hHead, hTrig⟩ := trigger room valid run
  refine ⟨d, m, p, l, a, v, g, sl, id, mode, side, n, raw, i, cur, mid, sf, ctx,
    r, u, y, z, hHead, fun hSf0 hPos hClean => ?_⟩
  rcases hTrig with hSfPos | hLt
  · omega
  · unfold mm at hLt
    rwa [plain (Market.read u m.dataPtr) (leg u p.dataPtr i) hPos hClean] at hLt

end Percolator.Verify.TypedLiqMarginTrigger

#print axioms Percolator.Verify.TypedLiqMarginTrigger.synced
#print axioms Percolator.Verify.TypedLiqMarginTrigger.tail
#print axioms Percolator.Verify.TypedLiqMarginTrigger.settled
#print axioms Percolator.Verify.TypedLiqMarginTrigger.plain
#print axioms Percolator.Verify.TypedLiqMarginTrigger.trigger
#print axioms Percolator.Verify.TypedLiqMarginTrigger.trigger_marginFloor
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMarginTrigger."
