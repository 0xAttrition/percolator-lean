import Percolator.Verify.TypedOpenStepSettleMm
import Percolator.Verify.TypedOpenStepLiqPrefix

namespace Percolator.Verify.TypedOpenStepLiqTx
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId
open Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedLiqMode1Headline
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepReadback
open Percolator.Verify.TypedOpenStepMatcherLoop Percolator.Verify.TypedOpenStepRefreshClaim
open Percolator.Verify.TypedOpenStepLiqHelpers Percolator.Verify.TypedOpenStepLiqTail
open Percolator.Verify.TypedOpenStepSettleMm Percolator.Verify.TypedOpenStepLiqPrefix

private theorem liqRawClose_le (sf cap lock req rawB : UInt64) :
    (liqRawClose sf cap lock req rawB).toNat ≤ rawB.toNat := by
  unfold liqRawClose
  split
  · exact Nat.le_refl _
  · next h =>
    by_cases hle : req.toNat ≤ rawB.toNat
    · exact hle
    · exfalso
      apply h
      have hge : rawB ≤ req := UInt64.le_iff_toNat_le.mpr (by omega)
      simp [hge]

private theorem sideEffQtyNat_congr {M1 M2 : Market} {side : UInt8} {raw : UInt64}
    (hm : MktTradeFieldsEq M1 M2) : sideEffQtyNat M1 side raw = sideEffQtyNat M2 side raw := by
  unfold sideEffQtyNat
  rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1]

section
attribute [local irreducible] MarkSettleEquityRule

/-- **Issue #132 (step-indexed compiled `handleLiquidate` value theorem):**
Indexed directly by the real step `(c, metas, signers, ix, w.progId, cpi)` with the market read
from `c` at `metas[1].key`. Non-target open portfolios have `owner` and `data` unchanged, and the
liquidated victim settles against the real mark (`sf ≤ markLossNat`), was either bankrupt or
strictly below `newMarginNat (legOf pre i) mkt mkt.mmBps`, pays the exact `liqFeeExact`, and has
both `portfolioEquity` and `legEquity` drop by exactly `liqFee` after mark settlement. -/
theorem handleLiquidate_step_equity
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after : ChainAcct, (commitTx c metas signers post).accts pKey = some after ∧
      ((after.owner = pre.owner ∧ after.data = pre.data) ∨
        ∃ (hM7 : 7 ≤ metas.length) (i : Nat) (_ : i < 8) (mode : UInt8) (rawClose sf liqFee : UInt64)
          (eqSettle legEqSettle feeBase : Nat),
          pKey = (metas.get ⟨2, by omega⟩).key ∧
          let mkt := mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)
          (mode = 0 ∨ mode = 1) ∧
          sf.toNat ≤ markLossNat mkt (legOf pre i) ∧
          rawClose.toNat ≤ (legOf pre i).rawBasis.toNat ∧
          feeBase ≤ legEqSettle ∧
          MarkSettleEquityRule mkt (legOf pre i) sf (portfolioEquity pre) eqSettle ∧
          MarkSettleEquityRule mkt (legOf pre i) sf (legEquity pre i) legEqSettle ∧
          (0 < sf.toNat ∨ legEqSettle < newMarginNat (legOf pre i) mkt mkt.mmBps) ∧
          liqFee.toNat = liqFeeExact (sideEffQtyNat mkt (legOf pre i).side rawClose)
            mkt.markPrice.toNat mkt.liqFeeBps.toNat feeBase ∧
          portfolioEquity after + liqFee.toNat = eqSettle ∧
          legEquity after i + liqFee.toNat = legEqSettle ∧
          (mode = 1 → sf = 0 ∧ legEqSettle < newMarginNat (legOf pre i) mkt mkt.mmBps) ∧
          (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after)) := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId cpi
    (k := 2048) (by decide)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, idx,
    cur, mid, sf, fresh, liqFee, sIn, sSettle, sFresh, feeIn, feeOut,
    unpack, num, checks, md, pd, vm, hModeLe, hi, hSideIn, hRawIn, input, loc, settle, refresh, steps,
    feeStep, metadata, hTrig, hFeeEq, bound, feeRun, tailRun⟩ := liq_prefix_exact_mpq room0
      (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
        (liquidation_accounts bounds cpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨b, P, pf0, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts bounds cpi unpack checks md pd
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := pf0
  change side = (Leg.read sIn (legPtrAt (b.dataPtr 2) idx)).side at hSideIn
  change rawB = (Leg.read sIn (legPtrAt (b.dataPtr 2) idx)).rawBasis at hRawIn
  change settleAndRefreshLeg (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
    idx cur (mode == 0) sIn = .ok sf sSettle at settle
  change 0 < sf.toNat ∨ legEquityState sSettle (b.dataPtr 2) idx <
    (Leg.read sSettle (legPtrAt (b.dataPtr 2) idx)).cachedMm.toNat at hTrig
  change liqFee.toNat = liqFeeExact
    (sideEffQtyNat (Market.read sFresh (b.dataPtr 1)) side
      (liqRawClose sf (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
        (Leg.read sSettle (legPtrAt (b.dataPtr 2) idx)).lockedMm reqQty rawB))
    (Market.read sFresh (b.dataPtr 1)).markPrice.toNat
    (Market.read sFresh (b.dataPtr 1)).liqFeeBps.toNat
    ((PortfolioHeader.read sSettle (b.dataPtr 2)).capital.toNat +
      (Leg.read sSettle (legPtrAt (b.dataPtr 2) idx)).lockedMm.toNat) at hFeeEq
  have roomIn : StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active : (Leg.read sIn (legPtrAt (b.dataPtr 2) idx)).active ≠ 0 :=
    (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, _, _⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := refresh.1.trans_same feeStep.2.1
  have hEFeeIn := equity_eq_of_memStackOr pf.vp hi mem (fun _ _ bad => bad)
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : StackRoom feeIn 1200 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨hFeeP, hFeeL, hFeeAct, hFeeCl, foot, roomOut, keep⟩ := liq_fee_stage_equity P pf hnd policy hi roomFee cert
    (congrArg PortfolioHeader.capital hEFeeIn.1) (congrArg Leg.lockedMm (hEFeeIn.2.1 idx hi)) metadata bound vm feeRun
  have hSAct : (Leg.read sSettle (legPtrAt (b.dataPtr 2) idx)).active ≠ 0 := by
    obtain ⟨hLoss, hWin⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge
      (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) idx (mode == 0)
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, _, _, _, _, move, _⟩, _⟩ :=
      settleAndRefreshLeg_core pf hi cur (mode == 0) sIn sSettle sf rfl rfl rfl rfl roomIn hLoss hWin settle
    have ids := move.identity
    simp only [Prod.mk.injEq] at ids
    rw [(congrArg Leg.active ctx.rl).trans ids.2.2]
    exact active
  have hActFee : (Leg.read feeOut (legPtrAt (b.dataPtr 2) idx)).active ≠ 0 := by
    rw [hFeeAct, hEFeeIn.2.1 idx hi]
    exact hSAct
  obtain ⟨hTailP, hTailL, hTailCl, hM1Sf, ex, tail, extra⟩ :=
    liq_tail_equity hOpen hNoSign P pf hnd hi hActFee num foot roomOut tailRun
  obtain ⟨old, oldLookup, live, _⟩ := id hOpen
  cases Option.some.inj (oldLookup.symm.trans lookup)
  have ne0 : pKey ≠ b.key 0 := fun eq =>
    (by decide : MAGIC_DEX ≠ MAGIC_PORTFOLIO)
      (P.magD.symm.trans (Option.some.inj ((eq ▸ lookup).symm.trans P.hD) ▸ live.2.2))
  have ne1 : pKey ≠ b.key 1 := fun eq =>
    (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO)
      (P.magM.symm.trans (Option.some.inj ((eq ▸ lookup).symm.trans P.hM) ▸ live.2.2))
  by_cases hTgt : pKey = b.key 2
  · have hFitP : PflOff.size.toNat ≤ (b.acct 2).data.size := by
      have h : (b.acct 2).data.size = P.oP.data.size := congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hP)
      rw [h, P.szP]
      exact Nat.le_refl _
    have hFitM : Market.size.toNat ≤ (b.acct 1).data.size := by
      have h : (b.acct 1).data.size = P.oM.data.size := congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hM)
      rw [h, P.szM]
      exact Nat.le_refl _
    have hHdr : AccMemUnchanged b.sPre post (b.slotPtr 2) 88 := fun x hx =>
      ((mem_clean foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 2 (hnd 2)) (by decide)
          (Or.inr rfl) (Nat.le_add_right _ _) hx).trans (congrFun (b.sPreCpi_mem cpi) x)).symm.trans
        (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) (Nat.lt_of_lt_of_le (by decide) b.hLen)
          (b.hNonDup 2 (hnd 2)) nofun (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨after, hLk, _, _, _, _, hEqPost, hLegEqPost, hCleanPost⟩ := commit_portfolio_read b (hnd 2) P.wP hFitP hHdr
    have hB2 : b.dataPtr (2 : Fin 7).val = b.dataPtr 2 := rfl
    rw [hB2] at hEqPost hLegEqPost hCleanPost
    obtain ⟨_, hLegsPre, hEqPre, hLegEqPre, hCleanPre⟩ := pre_portfolio_read b (hnd 2) hFitP
    have hPreEq : b.acct 2 = pre := acctOrEmpty_eq_of_lookup (hTgt ▸ lookup)
    rw [hPreEq, hB2] at hLegsPre hEqPre hLegEqPre hCleanPre
    have hMktPre := pre_market_read b (hnd 1) hFitM
    have hB1 : b.dataPtr (1 : Fin 7).val = b.dataPtr 1 := rfl
    rw [hB1] at hMktPre
    have hInPre : MemStackOr b.sPre sIn (fun _ => False) :=
      (show MemStackOr b.sPre (b.sPreCpi cpi) (fun _ => False) from fun x _ =>
        congrFun (b.sPreCpi_mem cpi) x).trans_same input.1
    have hPIn := equity_eq_of_memStackOr pf.vp hi hInPre (fun _ _ b => b)
    have hMIn := Market.read_eq_of_memStackOr pf.vm hInPre (fun _ _ b => b)
    have hSEq := settleAndRefreshLeg_equity pf hi roomIn settle
    obtain ⟨hCachedMm, hBpsSet, hSfLe0⟩ := settleAndRefreshLeg_cachedMm pf hi roomIn settle
    have hMFresh : Market.read sFresh (b.dataPtr 1) = Market.read sSettle (b.dataPtr 1) :=
      Market.read_eq_of_memStackOr pf.vm refresh.1 (fun _ _ b => b)
    have hIdxOf : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
    have hMktEq : Market.read sIn (b.dataPtr 1) =
        mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) b.hLen⟩).key) := by
      rw [hMIn, ← hMktPre]
      exact (congrArg (fun k => mktOf (c.acctOrEmpty k))
        (congrArg TxAccMeta.key (congrArg metas.get (Fin.ext rfl)))).symm
    have hLegEq : Leg.read sIn (legPtrAt (b.dataPtr 2) idx) = legOf pre idx.toNat := by
      rw [hLegsPre idx.toNat hi, hIdxOf, hPIn.2.1 idx hi]
    have hEq1 : portfolioEquityState sIn (b.dataPtr 2) = portfolioEquity pre := by rw [hPIn.2.2.1, ← hEqPre]
    have hLEq1 : legEquityState sIn (b.dataPtr 2) idx = legEquity pre idx.toNat := by
      rw [hPIn.2.2.2, hLegEqPre idx.toNat hi, hIdxOf]
    have hModeOr : mode = 0 ∨ mode = 1 := by
      have h1 := UInt8.le_iff_toNat_le.mp hModeLe
      have h0 : (1 : UInt8).toNat = 1 := rfl
      by_cases hm0 : mode.toNat = 0
      · exact Or.inl (UInt8.toNat_inj.mp hm0)
      · exact Or.inr (UInt8.toNat_inj.mp (by omega))
    have hSfLe : sf.toNat ≤ markLossNat
        (mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) b.hLen⟩).key))
        (legOf pre idx.toNat) := by
      rw [← hMktEq, ← hLegEq]
      exact hSfLe0
    let rawC := liqRawClose sf (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
      (Leg.read sSettle (legPtrAt (b.dataPtr 2) idx)).lockedMm reqQty rawB
    have hRawLe : rawC.toNat ≤ (legOf pre idx.toNat).rawBasis.toNat := by
      rw [← hLegEq, ← hRawIn]
      exact liqRawClose_le sf _ _ reqQty rawB
    have hBaseLe : (PortfolioHeader.read sSettle (b.dataPtr 2)).capital.toNat +
        (Leg.read sSettle (legPtrAt (b.dataPtr 2) idx)).lockedMm.toNat ≤ legEquityState sSettle (b.dataPtr 2) idx := by
      unfold legEquityState
      omega
    have hTrigM : 0 < sf.toNat ∨ legEquityState sSettle (b.dataPtr 2) idx <
        newMarginNat (legOf pre idx.toNat)
          (mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) b.hLen⟩).key))
          (mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) b.hLen⟩).key)).mmBps := by
      rw [← hMktEq, ← hLegEq, ← hCachedMm]
      exact hTrig
    have hFeeExact : liqFee.toNat = liqFeeExact
        (sideEffQtyNat (mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) b.hLen⟩).key))
          (legOf pre idx.toNat).side rawC)
        (mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) b.hLen⟩).key)).markPrice.toNat
        (mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) b.hLen⟩).key)).liqFeeBps.toNat
        ((PortfolioHeader.read sSettle (b.dataPtr 2)).capital.toNat +
          (Leg.read sSettle (legPtrAt (b.dataPtr 2) idx)).lockedMm.toNat) := by
      rw [hFeeEq, ← hMktEq, ← hLegEq, ← hSideIn, hMFresh, sideEffQtyNat_congr hSEq.2.2.2.2.1,
        hSEq.2.2.2.2.1.2.2.2.2.2.2.2.2, hBpsSet]
    have hPostP : portfolioEquity after + liqFee.toNat = portfolioEquityState sSettle (b.dataPtr 2) := by
      rw [hEqPost, hTailP, hFeeP, hEFeeIn.2.2.1]
    have hPostL : legEquity after idx.toNat + liqFee.toNat = legEquityState sSettle (b.dataPtr 2) idx := by
      rw [hLegEqPost idx.toNat hi, hIdxOf, hTailL, hFeeL, hEFeeIn.2.2.2]
    have hClean : PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after := fun hc => by
      have hCIn : InactiveLegsZeroPnl sIn (b.dataPtr 2) := (hCleanPre.mp hc).of_legs_eq hPIn.2.1
      have hCSet : InactiveLegsZeroPnl sSettle (b.dataPtr 2) := fun j hj ha => by
        by_cases hji : j = idx
        · exact absurd (hji ▸ ha) hSAct
        · rw [hSEq.2.2.2.2.2.2.2 j hj hji] at ha ⊢
          exact hCIn j hj ha
      exact hCleanPost.mpr (hTailCl (hFeeCl (hCSet.of_legs_eq hEFeeIn.2.1)))
    exact ⟨after, hTgt ▸ hLk, Or.inr ⟨b.hLen, idx.toNat, hi, mode, rawC, sf, liqFee,
      portfolioEquityState sSettle (b.dataPtr 2), legEquityState sSettle (b.dataPtr 2) idx,
      (PortfolioHeader.read sSettle (b.dataPtr 2)).capital.toNat +
        (Leg.read sSettle (legPtrAt (b.dataPtr 2) idx)).lockedMm.toNat,
      hTgt, hModeOr, hSfLe, hRawLe, hBaseLe,
      markSettle_rw hMktEq hLegEq hEq1 rfl hSEq.1,
      markSettle_rw hMktEq hLegEq hLEq1 rfl hSEq.2.1,
      hTrigM, hFeeExact, hPostP, hPostL,
      fun hm1 => ⟨hM1Sf hm1, hTrigM.resolve_left (by
        rw [hM1Sf hm1]
        decide)⟩, hClean⟩⟩
  · obtain ⟨after, hLk, hO, hD⟩ := liq_non_target_dataUnchanged hOpen lookup hnd ne0 ne1 hTgt foot keep tail extra
    exact ⟨after, hLk, Or.inl ⟨hO, hD⟩⟩

end

#print axioms handleLiquidate_step_equity
end Percolator.Verify.TypedOpenStepLiqTx

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepLiqTx."
