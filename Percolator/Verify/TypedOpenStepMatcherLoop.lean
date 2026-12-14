import Percolator.Verify.TypedOpenStepTradeAll
import LeanSVM.Verify.TypedIx

namespace Percolator.Verify.TypedOpenStepMatcherLoop
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeCore
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepTradeCoreEq
open Percolator.Verify.TypedOpenStepTradeMode0Helpers Percolator.Verify.TypedOpenStepTradeMode01
open Percolator.Verify.TypedOpenStepTradeMode23Helpers Percolator.Verify.TypedOpenStepTradeMode23
open Percolator.Verify.TypedOpenStepTradeNetHelpers Percolator.Verify.TypedOpenStepTradeAll

/-- Chain-account formulation of `InactiveLegsZeroPnl`: inactive leg slots hold zero `posPnl`,
and active legs with zero `rawBasis` have `SIDE_FLAT`. -/
def PortfolioInactiveZeroPnl (a : ChainAcct) : Prop :=
  (∀ j : Fin 8, (legOf a j).active = 0 → (legOf a j).posPnl = 0) ∧
  (∀ j : Fin 8, (legOf a j).active ≠ 0 → (legOf a j).rawBasis = 0 → (legOf a j).side = SIDE_FLAT)

theorem PortfolioInactiveZeroPnl.iff_state {a : ChainAcct} {s : SvmState} {p : Ptr}
    (hLegs : ∀ j : Fin 8, legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j.val))) :
    PortfolioInactiveZeroPnl a ↔ InactiveLegsZeroPnl s p := by
  constructor
  · intro h
    refine ⟨fun j hj ha => ?_, fun j hj ha hr => ?_⟩
    · have hEq := hLegs ⟨j.toNat, hj⟩
      have hjEq : UInt64.ofNat j.toNat = j := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      rw [hjEq] at hEq
      rw [← hEq] at ha ⊢
      exact h.1 ⟨j.toNat, hj⟩ ha
    · have hEq := hLegs ⟨j.toNat, hj⟩
      have hjEq : UInt64.ofNat j.toNat = j := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      rw [hjEq] at hEq
      rw [← hEq] at ha hr ⊢
      exact h.2 ⟨j.toNat, hj⟩ ha hr
  · intro h
    refine ⟨fun j ha => ?_, fun j ha hr => ?_⟩
    · have hEq := hLegs j
      have hjLt : (UInt64.ofNat j.val).toNat < 8 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact j.isLt
      rw [hEq] at ha ⊢
      exact h.1 (UInt64.ofNat j.val) hjLt ha
    · have hEq := hLegs j
      have hjLt : (UInt64.ofNat j.val).toNat < 8 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact j.isLt
      rw [hEq] at ha hr ⊢
      exact h.2 (UInt64.ofNat j.val) hjLt ha hr

/-- Decoded `(mode, takerIsLong, maxQty, limitPrice)` for leg `j` of a `TradeWithMatcher` ix. -/
def ixMatcherLeg (ix : ByteArray) (j : Nat) : UInt8 × UInt8 × UInt64 × UInt64 :=
  (byteArrayRead ix (2 + j * 18),
   byteArrayRead ix (2 + j * 18 + 1),
   byteArrayReadU64 ix (2 + j * 18 + 2),
   byteArrayReadU64 ix (2 + j * 18 + 10))

/-- Per-leg matcher fill quantity, price, and explicit-limit enforcement. -/
def MatcherLegLimitBound (mode takerIsLong : UInt8) (maxQty limitPrice execPrice fillQty : UInt64) : Prop :=
  0 < fillQty ∧ fillQty ≤ maxQty ∧ 0 < execPrice ∧ execPrice ≤ MAX_PRICE ∧
  let takerBuying := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
  (limitPrice > 0 → (takerBuying = true → execPrice ≤ limitPrice) ∧ (takerBuying = false → limitPrice ≤ execPrice))

/-- Basket-level value rule for `handleTradeWithMatcher` over full `PortfolioSnap` (tracking
both `portfolioEquity` and every slot's `legEquity` and `Leg` state), indexed by the real
`(c, metas, ix)` and reading each leg's market from `c` at `metas[6 + j].pubkey`. Each basket
leg has an explicit step budget (`3` for netted mode 4, `1` for direct modes 0-3) and positive
fill quantities. -/
inductive MatcherBasketEquityRule (c : AccountDb) (metas : List TxAccMeta) (ix : ByteArray) (k : Nat) :
    Nat → PortfolioSnap → PortfolioSnap → Prop where
  | done {i : Nat} {p : PortfolioSnap} (hDone : k ≤ i) : MatcherBasketEquityRule c metas ix k i p p
  | leg {i : Nat} {p0 p1 p2 : PortfolioSnap} (hi : i < k) (hLen : 6 + i < metas.length)
      {execPrice fillQty : UInt64}
      (hLim : let d := ixMatcherLeg ix i
        MatcherLegLimitBound d.1 d.2.1 d.2.2.1 d.2.2.2 execPrice fillQty)
      (hFill : let d := ixMatcherLeg ix i
        TradeFillEquityRule (mktOf (c.acctOrEmpty (metas.get ⟨6 + i, hLen⟩).key))
          execPrice (d.2.2.2 == 0) (if d.1 == 4 then 3 else 1) fillQty.toNat p0 p1)
      (hRest : MatcherBasketEquityRule c metas ix k (i + 1) p1 p2) :
      MatcherBasketEquityRule c metas ix k i p0 p2

theorem owned_valid' {c metas signers ix pid n}
    {b : TxSlotBundle c metas signers ix pid n} {i : Fin n} {size : UInt64} {magic : UInt32}
    (a : Owned b i size magic) : SpanValid (b.dataPtr i.val) size :=
  FrameAuto.slot_spanValid (FrameAuto.slot_data_span a.nd (Nat.le_add_right_of_le a.fits)) a.nd

theorem dataSlots_frame' {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : Owned b d Dex.size MAGIC_DEX) (mkt : Owned b m Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (dm : d ≠ m) (dl : d ≠ l) (dr : d ≠ r) (ml : m ≠ l) (mr : m ≠ r) (lr : l ≠ r) :
    QuadFrame (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) := by
  have disj {i j : Fin n} {u v : UInt64} {p q : UInt32} (a : Owned b i u p) (z : Owned b j v q) (ne : i ≠ j) :=
    b.lift_disj_data ne a.nd z.nd a.fits z.fits
  exact ⟨⟨owned_valid' dex, owned_valid' mkt, owned_valid' left, disj dex mkt dm, disj dex left dl, disj mkt left ml⟩,
    ⟨owned_valid' dex, owned_valid' mkt, owned_valid' right, disj dex mkt dm, disj dex right dr, disj mkt right mr⟩,
    disj left right lr⟩

theorem settleMatcherOffersLoop_equity
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hIxFit : 2 + k.toNat * 18 ≤ ix.size)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat) (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : 5600 + (8 - i.toNat) * 3368 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx0 : s.readU64 (ctxBuf + 0) = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (hPreMemB : MemStackOr b.sPre s (b.inDirtySlots (5 :: 0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·))))
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX)
    (taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j (hj : j < k.toNat), Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hMktPre : ∀ j (hj : j < k.toNat), i.toNat ≤ j →
      Market.read s (b.dataPtr (6 + j)) = mktOf (c.acctOrEmpty (metas.get ⟨6 + j, by omega⟩).key))
    (hRd : ∀ j, i.toNat ≤ j → j < k.toNat → s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    (InactiveLegsZeroPnl s (b.dataPtr 1) →
      MatcherBasketEquityRule c metas ix k.toNat i.toNat
        (PortfolioSnap.ofState s (b.dataPtr 1)) (PortfolioSnap.ofState sEnd (b.dataPtr 1)) ∧
      InactiveLegsZeroPnl sEnd (b.dataPtr 1)) ∧
    (InactiveLegsZeroPnl s (b.dataPtr 3) →
      MatcherBasketEquityRule c metas ix k.toNat i.toNat
        (PortfolioSnap.ofState s (b.dataPtr 3)) (PortfolioSnap.ofState sEnd (b.dataPtr 3)) ∧
      InactiveLegsZeroPnl sEnd (b.dataPtr 3)) ∧
    MemBelowBoundOr (argsBuf.toNat + 32) s sEnd
      (b.inDirtyDataSlots (0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·))) := by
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
      have hIxAg : AccMemUnchanged (serializeTx c metas signers ix progId) s
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (UInt64.ofNat ix.size) := by
        simpa only [TxSlotBundle.sPre, TxSlotBundle.ixSlice, TxSlotBundle.specs] using
          b.ix_unchanged_of_memStackOr hPreMemB
      svm_peel_body hOk
      rw [hCtx0, hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp,
        hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      have hOff0 : (2 + i * 18) = UInt64.ofNat (2 + i.toNat * 18) := by simp
      have hOff1 : (2 + i * 18 + 1) = UInt64.ofNat (2 + i.toNat * 18 + 1) := by simp
      have hOff2 : (2 + i * 18 + 2) = UInt64.ofNat (2 + i.toNat * 18 + 2) := by simp
      have hOff10 : (2 + i * 18 + 10) = UInt64.ofNat (2 + i.toNat * 18 + 10) := by simp
      have hModeIx : s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + (2 + i * 18)) =
          (ixMatcherLeg ix i.toNat).1 :=
        hOff0 ▸ serializeTx_ix_readU8 hB hIxAg (off := 2 + i.toNat * 18) (by omega)
      have hLongIx : s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + (2 + i * 18 + 1)) =
          (ixMatcherLeg ix i.toNat).2.1 :=
        hOff1 ▸ serializeTx_ix_readU8 hB hIxAg (off := 2 + i.toNat * 18 + 1) (by omega)
      have hQtyIx : s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + (2 + i * 18 + 2)) =
          (ixMatcherLeg ix i.toNat).2.2.1 :=
        hOff2 ▸ serializeTx_ix_readU64 hB hIxAg (off := 2 + i.toNat * 18 + 2) (by omega)
      have hLimIx : s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + (2 + i * 18 + 10)) =
          (ixMatcherLeg ix i.toNat).2.2.2 :=
        hOff10 ▸ serializeTx_ix_readU64 hB hIxAg (off := 2 + i.toNat * 18 + 10) (by omega)
      rw [hModeIx, hLongIx, hQtyIx, hLimIx] at hOk
      let d := ixMatcherLeg ix i.toNat
      change (do
        let takerIsBuying : UInt8 := if (d.1 != 1 && d.2.1 != 0) || (d.1 == 1 && d.2.1 == 0) then 1 else 0
        let (execPrice, fillQty) ← _root_.Percolator.Core.TradeAndLiqOps.validateMatcherLeg
          (s.readU64 (ctxBuf + 16) + 16 + i * 16) d.2.2.1 d.2.2.2 takerIsBuying
        let fLData := if d.2.1 != 0 then b.dataPtr 1 else b.dataPtr 3
        let fSData := if d.2.1 != 0 then b.dataPtr 3 else b.dataPtr 1
        storeU64 argsBuf 0 (AccountView.keyPtr (b.slotPtr (6 + i.toNat)))
        storeU64 argsBuf 8 d.1.toUInt64
        storeU8 argsBuf 9 (if d.2.2.2 != 0 then 1 else 0)
        storeU64 argsBuf 16 fillQty
        storeU64 argsBuf 24 execPrice
        if d.1 == 4 then
          tradeNettedCore (b.dataPtr 0) (AccountView.dataPtr (b.slotPtr (6 + i.toNat))) fLData fSData argsBuf
        else tradeCore (b.dataPtr 0) (AccountView.dataPtr (b.slotPtr (6 + i.toNat))) fLData fSData argsBuf
        settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf (i + 1)) s = .ok () sEnd at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, hP1, hP2, hQ1, hQ2, hL1, hL2, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have qfBase := dataSlots_frame' dex market taker lp (by simp +arith) (by simp) (by simp) (by simp +arith)
        (by simp +arith) (by simp)
      have hPreM : MemStackOr s s₅ (fun _ => False) := hPreMem16.to_memStackOr hArgs32Lt
      obtain ⟨_, _, _, _, hMk0, hLT0, hLL0, hSnapT0, hSnapL0⟩ := pure_step_quad qfBase hPreM
      have hAw5 : (TradeArgs.read s₅ argsBuf).allowWideClose = (if d.2.2.2 != 0 then 1 else 0) := by
        change s₅.readU8 (argsBuf + TradeArgs.allowWideCloseOff) = _
        svm_frame_close
      have hQ5 : (TradeArgs.read s₅ argsBuf).qty = qty := by
        change s₅.readU64 (argsBuf + TradeArgs.qtyOff) = qty
        svm_frame_close
      have hPx5 : (TradeArgs.read s₅ argsBuf).execPrice = price := by
        change s₅.readU64 (argsBuf + TradeArgs.execPriceOff) = price
        svm_frame_close
      have hClEq : ((if d.2.2.2 != 0 then (1 : UInt8) else 0) == 0) = (d.2.2.2 == 0) := by
        by_cases hz : d.2.2.2 = 0
        · rw [hz]
          decide
        · have hne : (d.2.2.2 != 0) = true := bne_iff_ne.mpr hz
          have hbe : (d.2.2.2 == 0) = false := beq_false_of_ne hz
          rw [hne, hbe]
          decide
      simp only [← Bool.cond_eq_ite (d.2.1 != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (d.1 == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      have hRm5 : StackRoom s₅ 5600 := ⟨by omega, by omega⟩
      obtain ⟨hFT, hFL, _, _, hStkC⟩ := tradeDispatch_equity_both (d.2.1 != 0) qfBase hRm5 run
      have hTs := (tradeDispatch_spec (d.2.1 != 0) qfBase (hRm5.mono (by omega)) run).1
      rw [hPx5, hAw5, hClEq, hQ5, hMk0, hMktPre i.toNat hikNat (Nat.le_refl _), hSnapT0] at hFT
      rw [hPx5, hAw5, hClEq, hQ5, hMk0, hMktPre i.toNat hikNat (Nat.le_refl _), hSnapL0] at hFL
      have hSpNext : 5600 + (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        omega
      have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (MemBelowBoundOr.weaken (by omega) (dataSlots_wall dex market taker lp) hTs.frame.mem)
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
      have hStepSub : [0, 6 + i.toNat, 1, 3] ⊆ 0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·) := by
        simp [hikNat]
      have hPreMemNext : MemStackOr b.sPre corePost
          (b.inDirtySlots (5 :: 0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·))) :=
        hPreMemB.trans_same ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ h =>
          let ⟨idx, hm, hn, hin⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
          ⟨idx, List.mem_cons_of_mem 5 (hStepSub hm), hn, hin⟩)
      have hMktNext : ∀ j (hj : j < k.toNat), (i + 1).toNat ≤ j →
          Market.read corePost (b.dataPtr (6 + j)) = mktOf (c.acctOrEmpty (metas.get ⟨6 + j, by omega⟩).key) := by
        intro j hj hge
        have hne : j ≠ i.toNat := by omega
        have other := hMkt j hj
        have hEqM := Market.read_eq_of_mem_agree (owned_valid' other) fun x hx =>
          cleanSlotData b ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
            other.nd (by simp +arith [hne]) other.fits hx
        exact hEqM.symm.trans (hMktPre j hj (by omega))
      obtain ⟨hTRec, hLRec, hMemRec⟩ :=
        ih (s := corePost) (by omega) (Nat.le_trans hSpNext hStkC.1) (Nat.le_trans hStkC.2 (by omega))
          ((hStackRd ctxBuf 0 (by omega) (by omega)).trans hCtx0)
          ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
          ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
          ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4)
          hPreMemNext dex taker lp hMkt hMktNext
          (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2)) hOk
      have hLim : MatcherLegLimitBound d.1 d.2.1 d.2.2.1 d.2.2.2 price qty :=
        ⟨hQ1, hQ2, hP1, hP2, fun hPos => by
          have hNe : d.2.2.2 ≠ 0 := fun e => by
            rw [e] at hPos
            exact absurd hPos (by decide)
          refine ⟨fun hBuy => ?_, fun hSell => ?_⟩
          · have h1 : (if ((d.1 != 1 && d.2.1 != 0) || (d.1 == 1 && d.2.1 == 0)) = true
                then (1 : UInt8) else 0) ≠ 0 := by
              rw [ite_eq_left hBuy]
              decide
            exact hL1 hNe h1
          · have h0 : (if ((d.1 != 1 && d.2.1 != 0) || (d.1 == 1 && d.2.1 == 0)) = true
                then (1 : UInt8) else 0) = 0 := by
              rw [ite_eq_right (by simp [hSell])]
            exact hL2 hNe h0⟩
      exact ⟨fun hCT => by
          obtain ⟨r1, c1⟩ := hFT (hCT.of_legs_eq hLT0)
          obtain ⟨r2, c2⟩ := hTRec c1
          exact ⟨.leg hikNat (by omega) hLim r1 (hI1 ▸ r2), c2⟩,
        fun hCL => by
          obtain ⟨r1, c1⟩ := hFL (hCL.of_legs_eq hLL0)
          obtain ⟨r2, c2⟩ := hLRec c1
          exact ⟨.leg hikNat (by omega) hLim r1 (hI1 ▸ r2), c2⟩,
        (hTotMem.weaken (Nat.le_refl _) fun _ ⟨idx, hm, hn, hin⟩ => ⟨idx, hStepSub hm, hn, hin⟩).trans_same hMemRec⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hOk
      exact ⟨fun hCT => ⟨.done (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp (hCtx3 ▸ hik))), hCT⟩,
        fun hCL => ⟨.done (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp (hCtx3 ▸ hik))), hCL⟩, .refl _ _ _⟩
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hOk
    have hGe8 : 8 ≤ i.toNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hi8)
    exact ⟨fun hCT => ⟨.done (by omega), hCT⟩, fun hCL => ⟨.done (by omega), hCL⟩, .refl _ _ _⟩

#print axioms settleMatcherOffersLoop_equity
#print axioms PortfolioInactiveZeroPnl.iff_state
end Percolator.Verify.TypedOpenStepMatcherLoop

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepMatcherLoop."