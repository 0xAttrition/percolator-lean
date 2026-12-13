import Percolator.Verify.TypedOp23BatchTypes
import Percolator.Verify.TypedEntrypointDispatch

/-!
Multi-market (`k ≥ 1`, `1 ≤ k ≤ 8`) Op 23 (`TradeWithMatcher`) / `Core.dispatch` / `Core.entrypoint`
reducing-close composition for Issue #140.
Covers arbitrary `1 ≤ k ≤ 8` batches, modes 1 and 4, both taker directions (taker-buys closing
short AND taker-sells closing long), any satisfied `limitPrice` (`0` or `≠ 0`), and post-ADL
markets (`oi ≤ rawBasis`), with real `sysInvokeSignedC` CPI writeback and zero assumed `loopFrame`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23BatchDispatch

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlTradeHyps
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23BatchTypes
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedEntrypointDispatch
open Percolator.Verify.TypedLiqMode1Exists (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)

/-- `ctx + 24` (holding loop count `k`) is preserved across one offer write + core step. -/
theorem read_ctx_k_preserved {d m pL pS ctx : Ptr} {s u v : SvmState} {o : MatcherOffer}
    {px fq : UInt64} (qf : QuadFrame d m pL pS)
    (hCtxAbove : s.stackSp.toNat ≤ ctx.toNat) (hCtxHi : ctx.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hArgsFit : o.argsBuf.toNat + 40 ≤ ctx.toNat)
    (hWrite : matcherOfferWrite o px fq s = .ok () u)
    (hBel : Below u v (QuadWall d m pL pS)) :
    v.readU64 (ctx + 24) = s.readU64 (ctx + 24) := by
  have h64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hAddr : (ctx + 24).toNat = ctx.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have hWr := matcherOfferWrite_facts_general (bound := ctx.toNat) hArgsFit (by omega) hWrite
  have hAfterCore : v.readU64 (ctx + 24) = u.readU64 (ctx + 24) :=
    TypedLiqMode1Exists.cell_eq hBel (by rw [hWr.2.1]
                                         omega) (by omega)
      fun _ hx => TypedLiqMode1Exists.stack_not_wall qf hx
  have hAfterWr : u.readU64 (ctx + 24) = s.readU64 (ctx + 24) :=
    hWr.1.readU64_eq_of_disj (by omega) (by omega) fun _ _ h => h.elim
  exact hAfterCore.trans hAfterWr

/-- Constructive multi-offer settlement loop over any `k ∈ [1..8]` offers, deriving `ctxBuf[24] = k`
    automatically across every iteration from `Below` framing (zero assumed `loopFrame`). -/
theorem batch_settle_adl_exists {f : MatcherFront} {sLoop : SvmState}
    (_hkPos : 1 ≤ f.k.toNat) (hkMax : f.k.toNat ≤ 8)
    (hKInit : sLoop.readU64 (f.ctxBuf + 24) = f.k)
    (hCtxAbove : sLoop.stackSp.toNat ≤ f.ctxBuf.toNat)
    (hCtxHi : f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hReady : ∀ (j : Nat), j < f.k.toNat → ∀ (sJ : SvmState),
      BatchReachable f sLoop j sJ →
      Nonempty (BatchStepReady f (UInt64.ofNat j) sJ)) :
    ∃ (st : Fin (f.k.toNat + 1) → SvmState),
      st ⟨0, Nat.zero_lt_succ _⟩ = sLoop ∧
      settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0 sLoop =
        .ok () (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) ∧
      ∀ (i : Fin f.k.toNat),
        let sPre := st ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let sPost := st ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        ∃ (o : MatcherOffer),
          matcherOfferRead f.ctxBuf (UInt64.ofNat i.val) sPre = .ok o sPre ∧
          BatchOfferOutcome f.takerData f.lpData o
            (sPre.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16))
            (sPre.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16 + 8)) sPre sPost := by
  have hBuild : ∀ (n : Nat) (hn : n ≤ f.k.toNat),
      ∃ (st : Fin (n + 1) → SvmState),
        st ⟨0, Nat.zero_lt_succ _⟩ = sLoop ∧
        BatchReachable f sLoop n (st ⟨n, Nat.lt_succ_self _⟩) ∧
        (st ⟨n, Nat.lt_succ_self _⟩).stackSp.toNat ≤ sLoop.stackSp.toNat ∧
        (st ⟨n, Nat.lt_succ_self _⟩).readU64 (f.ctxBuf + 24) = f.k ∧
        ∀ (i : Fin n),
          let sI := st ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          let sN := st ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          ∃ (o : MatcherOffer) (px fq : UInt64) (u : SvmState),
            matcherOfferRead f.ctxBuf (UInt64.ofNat i.val) sI = .ok o sI ∧
            o.k = f.k ∧ (o.mode = 1 ∨ o.mode = 4) ∧
            px = sI.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16) ∧
            fq = sI.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16 + 8) ∧
            validateMatcherLeg (o.mcData + 16 + UInt64.ofNat i.val * 16) o.maxQty o.limitPrice
              (if offerTakerBuys o.mode o.takerIsLong then 1 else 0) sI = .ok (px, fq) sI ∧
            matcherOfferWrite o px fq sI = .ok () u ∧
            dispatchOfferCore f.dData (AccountView.dataPtr o.mkt) f.takerData f.lpData
              o.argsBuf o.mode o.takerIsLong u = .ok () sN ∧
            BatchOfferOutcome f.takerData f.lpData o px fq sI sN := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ => sLoop, rfl, .base, Nat.le_refl _, hKInit, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      obtain ⟨stPrev, h0, hReachM, hSpM, hKM, hSteps⟩ := ih (Nat.le_of_succ_le hm)
      let sM := stPrev ⟨m, Nat.lt_succ_self _⟩
      obtain ⟨R⟩ := hReady m hm sM hReachM
      let px := sM.readU64 (f.mcData + 16 + UInt64.ofNat m * 16)
      let fq := sM.readU64 (f.mcData + 16 + UInt64.ofNat m * 16 + 8)
      have hLeg : validateMatcherLeg (R.o.mcData + 16 + UInt64.ofNat m * 16) R.o.maxQty
          R.o.limitPrice (if offerTakerBuys R.o.mode R.o.takerIsLong then 1 else 0) sM =
          .ok (px, fq) sM := by
        rw [R.context]
        exact validateMatcherLeg_general R.pxRange R.fqRange R.limitOk
      let u := writeOfferState R.o px fq sM
      have hWr : matcherOfferWrite R.o px fq sM = .ok () u := rfl
      have hCtxLeHi : f.ctxBuf.toNat ≤ STACK_MEM_HI.toNat :=
        Nat.le_trans (Nat.le_add_right _ 40) hCtxHi
      have hWrF := matcherOfferWrite_facts_general R.argsBound hCtxLeHi hWr
      let H := R.coreHyps
      have hQtyEq : H.qty = fq := R.hypsQty
      obtain ⟨sNext, hCore, _, hBel, _, hMPost, hL0, hL1, hS0, hS1⟩ :=
        dispatchOfferCore_adl_exists R.modeOk R.quad H
      have hFrameU : MemStackOr sM u (fun _ => False) := fun x hx =>
        hWrF.1 x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hCtxLeHi)) Or.inr)
      have hMPre : Market.read sM (AccountView.dataPtr R.o.mkt) = H.M :=
        (Market.read_eq_of_memStackOr R.quad.pfL.vm hFrameU fun _ _ h => h).symm.trans H.cL.rm
      have hLPre : Leg.read sM (legPtrAt (offerLongPfl f.takerData f.lpData R.o.mode R.o.takerIsLong)
          H.slotL) = H.LL :=
        (Leg.read_eq_of_memStackOr (R.quad.pfL.leg H.hiL).vl hFrameU fun _ _ h => h).symm.trans H.cL.rl
      have hSPre : Leg.read sM (legPtrAt (offerShortPfl f.takerData f.lpData R.o.mode R.o.takerIsLong)
          H.slotS) = H.LS :=
        (Leg.read_eq_of_memStackOr (R.quad.pfS.leg H.hiS).vl hFrameU fun _ _ h => h).symm.trans H.cS.rl
      have hOut : BatchOfferOutcome f.takerData f.lpData R.o px fq sM sNext :=
        ⟨R.modeOk, R.limitOk, R.pxRange.1, R.pxRange.2, R.fqRange.1, R.fqRange.2,
          H.M, H.LL, H.LS, H.slotL, H.slotS,
          H.hiL, H.hiS, H.adlL, H.adlS, hMPre, hLPre, hSPre, hQtyEq ▸ hMPost,
          hQtyEq ▸ hL0, hQtyEq ▸ hL1, hQtyEq ▸ hS0, hQtyEq ▸ hS1⟩
      have hSpNext : sNext.stackSp.toNat ≤ sLoop.stackSp.toNat :=
        Nat.le_trans hBel.2 (by rw [hWrF.2.1]
                                exact hSpM)
      have hKNext : sNext.readU64 (f.ctxBuf + 24) = f.k :=
        (read_ctx_k_preserved R.quad (Nat.le_trans hSpM hCtxAbove) hCtxHi
          R.argsBound hWr hBel).trans hKM
      have hReachNext : BatchReachable f sLoop (m + 1) sNext :=
        .step hReachM R.read hLeg hWr hCore
      let stNew : Fin (m + 2) → SvmState := fun idx =>
        if h : idx.val ≤ m then stPrev ⟨idx.val, Nat.lt_succ_of_le h⟩ else sNext
      refine ⟨stNew, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stNew, Nat.zero_le, ↓reduceDIte]
        exact h0
      · simp only [stNew, Nat.not_succ_le_self, ↓reduceDIte]
        exact hReachNext
      · simp only [stNew, Nat.not_succ_le_self, ↓reduceDIte]
        exact hSpNext
      · simp only [stNew, Nat.not_succ_le_self, ↓reduceDIte]
        exact hKNext
      · intro i
        by_cases hlt : i.val < m
        · have h1 : stNew ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
              stPrev ⟨i.val, Nat.lt_succ_of_lt hlt⟩ := by
            simp only [stNew, Nat.le_of_lt hlt, ↓reduceDIte]
          have h2 : stNew ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
              stPrev ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ := by
            simp only [stNew, Nat.succ_le_of_lt hlt, ↓reduceDIte]
          simpa only [h1, h2] using hSteps ⟨i.val, hlt⟩
        · have heq : i.val = m := by omega
          have h1 : stNew ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = sM := by
            simp only [stNew, heq, Nat.le_refl, ↓reduceDIte, sM]
          have h2 : stNew ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = sNext := by
            simp only [stNew, heq, Nat.not_succ_le_self, ↓reduceDIte]
          rw [h1, h2, heq]
          exact ⟨R.o, px, fq, u, R.read, R.count, R.modeOk, rfl, rfl, hLeg, hWr, hCore, hOut⟩
  obtain ⟨st, h0, _, _, hKF, hSteps⟩ := hBuild f.k.toNat (Nat.le_refl _)
  have hLoop := settleMatcherOffersLoop_batch hkMax st
    (fun i => by
      obtain ⟨o, px, fq, u, hRd, hOk, hMd, _, _, hLeg, hWr, hCore, _⟩ := hSteps i
      exact ⟨o, px, fq, u, hRd, hOk, hMd, hLeg, hWr, hCore⟩) hKF
  rw [h0] at hLoop
  refine ⟨st, h0, hLoop, fun i => ?_⟩
  obtain ⟨o, px, fq, _, hRd, _, _, hPx, hFq, _, _, _, hOut⟩ := hSteps i
  exact ⟨o, hRd, hPx ▸ hFq ▸ hOut⟩

/-- **Issue #140 Headline A (Multi-Market `k ≥ 1` Op 23 / `Core.dispatch` / `Core.entrypoint`)**:
    Composes compiled `handleTradeWithMatcher`, `Core.dispatch`, and `Core.entrypoint` for ANY
    `1 ≤ k ≤ 8` offers, freely mixing modes 1 and 4, both taker directions (taker-buys closing short
    AND taker-sells closing long), any satisfied `limitPrice` (`0` or `≠ 0`), and post-ADL markets
    (`oi ≤ rawBasis`), with real `sysInvokeSignedC` CPI writeback and zero assumed `loopFrame`. -/
theorem dispatch_op23_reducing_batch_exists {input : Ptr} {s sM : SvmState} {f : MatcherFront}
    {proposal : Ptr → UInt8}
    (front : matcherFront input s = .ok f sM)
    (hkPos : 1 ≤ f.k.toNat) (hkMax : f.k.toNat ≤ 8)
    (cpiReady : MatcherCpiReady sM f.wire proposal)
    (cpiCall : sM.cpiHandler sM.mem (matcherInvocation sM f.wire) = (0, proposal))
    (hdrOk : ∀ sC, sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
      sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET ∧
      sC.readU32 (f.mcData + AmmOff.status) = 0 ∧
      sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq)
    (setupOk : ∀ sC, sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
      ∃ sLoop, matcherBackSetup f sC = .ok () sLoop ∧
        sLoop.readU64 (f.ctxBuf + 24) = f.k ∧
        sLoop.stackSp.toNat ≤ f.ctxBuf.toNat ∧
        f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat ∧
        ∀ (j : Nat), j < f.k.toNat → ∀ (sJ : SvmState),
          BatchReachable f sLoop j sJ →
          Nonempty (BatchStepReady f (UInt64.ofNat j) sJ))
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    ∃ (sC sLoop : SvmState) (st : Fin (f.k.toNat + 1) → SvmState),
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      matcherBackSetup f sC = .ok () sLoop ∧
      st ⟨0, Nat.zero_lt_succ _⟩ = sLoop ∧
      handleTradeWithMatcher input s = .ok () (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) ∧
      Core.dispatch input s = .ok () (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) ∧
      Core.entrypoint input s = (0, st ⟨f.k.toNat, Nat.lt_succ_self _⟩) ∧
      ∀ (i : Fin f.k.toNat),
        let sPre := st ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let sPost := st ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        ∃ (o : MatcherOffer),
          matcherOfferRead f.ctxBuf (UInt64.ofNat i.val) sPre = .ok o sPre ∧
          BatchOfferOutcome f.takerData f.lpData o
            (sPre.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16))
            (sPre.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16 + 8)) sPre sPost := by
  obtain ⟨sC, hSys⟩ := matcherCpi_exists cpiReady cpiCall
  obtain ⟨hMag, hStat, hSeq⟩ := hdrOk sC hSys
  have hHdr := validateMatcherHeader_of_oracleAmm hMag hStat hSeq
  obtain ⟨sLoop, hSetup, hKInit, hCtxAbv, hCtxHi, hReady⟩ := setupOk sC hSys
  obtain ⟨st, h0, hLoop, hOuts⟩ :=
    batch_settle_adl_exists hkPos hkMax hKInit hCtxAbv hCtxHi hReady
  have hHandler : handleTradeWithMatcher input s = .ok () (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) := by
    rw [handleTradeWithMatcher_factor]
    exact bind_step front (bind_step hSys (bind_step (guard (by decide))
      (bind_step hHdr (bind_step hSetup hLoop))))
  have hDisp : Core.dispatch input s = .ok () (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  have hEntry : Core.entrypoint input s = (0, st ⟨f.k.toNat, Nat.lt_succ_self _⟩) :=
    (entry_ok_iff .percolator).mpr hDisp
  exact ⟨sC, sLoop, st, hSys, hSetup, h0, hHandler, hDisp, hEntry, hOuts⟩

end Percolator.Verify.TypedOp23BatchDispatch

#print axioms Percolator.Verify.TypedOp23BatchDispatch.batch_settle_adl_exists
#print axioms Percolator.Verify.TypedOp23BatchDispatch.dispatch_op23_reducing_batch_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23BatchDispatch."
