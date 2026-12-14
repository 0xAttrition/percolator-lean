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

/-- Optional `UInt8` instruction byte read matching `loadOptU8` at byte offset `off`. -/
def ixOptU8 (ix : ByteArray) (off : Nat) : UInt8 :=
  if off + 1 ≤ ix.size then byteArrayRead ix off else 0

/-- Optional `UInt64` little-endian instruction read matching `loadOptU64` at byte offset `off`. -/
def ixOptU64 (ix : ByteArray) (off : Nat) : UInt64 :=
  if off + 8 ≤ ix.size then byteArrayReadU64 ix off else 0

/-- Deterministic data pointer of transaction account slot `j` under standard Agave serialization. -/
abbrev txDataPtr (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (j : Nat) : Ptr :=
  AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)

theorem liqUnpack_ixSlice {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler}
    {dex mkt pfl tok mint vault spl : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (unpack : LiquidateBaseAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) =
      .ok (dex, mkt, pfl, tok, mint, vault, spl, slice, pid)
        (serializeTxWithCpi c metas signers ix progId cpi)) :
    slice.ptr = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 ∧
    slice.len = UInt64.ofNat ix.size := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId cpi bounds
  unfold LiquidateBaseAccs.unpack unpack7 at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, sl, _⟩, s1, hp7, hrest⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, _, _, _, _, _, _, _, _, hSl, _, _⟩ := hv.parseStrict7_ok hp7
  obtain ⟨hEq, _⟩ := (pure_ok_iff ..).mp hrest
  have hSlEq : sl = slice := by
    injection hEq with _ h1
    injection h1 with _ h2
    injection h2 with _ h3
    injection h3 with _ h4
    injection h4 with _ h5
    injection h5 with _ h6
    injection h6 with _ h7
    injection h7 with h8 _
    exact h8.symm
  rw [← hSlEq, hSl]
  exact ⟨rfl, rfl⟩

theorem loadOptU8_ix_eq {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler} {off : Nat} {v : UInt8}
    (bounds : AgaveTxBounds c metas signers ix) (hOff : off + 1 < 2 ^ 64)
    (h : loadOptU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)
      (UInt64.ofNat ix.size) (UInt64.ofNat off)
      (serializeTxWithCpi c metas signers ix progId cpi) =
      .ok v (serializeTxWithCpi c metas signers ix progId cpi)) :
    v = ixOptU8 ix off := by
  have hB2 := bounds.2.2
  have hLenN : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hOffN : (UInt64.ofNat off).toNat = off := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold loadOptU8 at h
  unfold ixOptU8
  by_cases hgt : UInt64.ofNat ix.size > UInt64.ofNat off
  · have hLe : off + 1 ≤ ix.size := by
      have := UInt64.lt_iff_toNat_lt.mp hgt
      omega
    rw [ite_eq_left hgt] at h
    rw [ite_eq_left hLe]
    have hVal := ((loadU8_ok_iff ..).mp h).1
    rw [serializeTxWithCpi_readU8] at hVal
    exact hVal.trans (ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds off (by omega))
  · have hNot : ¬ (off + 1 ≤ ix.size) := fun hLe =>
      hgt (UInt64.lt_iff_toNat_lt.mpr (by omega))
    rw [ite_eq_right hgt] at h
    rw [ite_eq_right hNot]
    exact ((pure_ok_iff ..).mp h).1

theorem loadOptU64_ix_eq {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler} {off : Nat} {v : UInt64}
    (bounds : AgaveTxBounds c metas signers ix) (hOff : off + 8 < 2 ^ 64)
    (h : loadOptU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)
      (UInt64.ofNat ix.size) (UInt64.ofNat off)
      (serializeTxWithCpi c metas signers ix progId cpi) =
      .ok v (serializeTxWithCpi c metas signers ix progId cpi)) :
    v = ixOptU64 ix off := by
  have hB2 := bounds.2.2
  have hLenN : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hOffN : (UInt64.ofNat off).toNat = off := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hOff8N : (UInt64.ofNat off + 8).toNat = off + 8 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [UInt64.toNat_add, hOffN, h8, Nat.mod_eq_of_lt hOff]
  unfold loadOptU64 at h
  unfold ixOptU64
  by_cases hge : UInt64.ofNat ix.size ≥ UInt64.ofNat off + 8
  · have hLe : off + 8 ≤ ix.size := by
      have := UInt64.le_iff_toNat_le.mp hge
      omega
    rw [ite_eq_left hge] at h
    rw [ite_eq_left hLe]
    have hVal := ((loadU64_ok_iff ..).mp h).1
    rw [serializeTxWithCpi_readU64] at hVal
    exact hVal.trans (serializeTx_ix_readU64 bounds (fun _ _ => rfl) hLe)
  · have hNot : ¬ (off + 8 ≤ ix.size) := fun hLe =>
      hge (UInt64.le_iff_toNat_le.mpr (by omega))
    rw [ite_eq_right hge] at h
    rw [ite_eq_right hNot]
    exact ((pure_ok_iff ..).mp h).1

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
liquidated victim's mode (`ixOptU8 ix 1`), requested qty (`ixOptU64 ix 2`), settled state
(`sIn`, `sSettle`), close qty (`liqRawClose`), shortfall (`sf`), fee base (`capital + lockedMm`),
and exact fee (`liqFeeExact`) are all pinned directly to the compiled execution and instruction bytes. -/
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
        ∃ (hM7 : 7 ≤ metas.length) (slotIdx curSlot sf liqFee : UInt64) (sIn sSettle : SvmState),
          let mkt := mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)
          let mode := ixOptU8 ix 1
          let reqQty := ixOptU64 ix 2
          let rawClose := liqRawClose sf (PortfolioHeader.read sSettle (txDataPtr c metas signers 2)).capital
            (Leg.read sSettle (legPtrAt (txDataPtr c metas signers 2) slotIdx)).lockedMm
            reqQty (legOf pre slotIdx.toNat).rawBasis
          let eqSettle := portfolioEquityState sSettle (txDataPtr c metas signers 2)
          let legEqSettle := legEquityState sSettle (txDataPtr c metas signers 2) slotIdx
          let feeBase := (PortfolioHeader.read sSettle (txDataPtr c metas signers 2)).capital.toNat +
            (Leg.read sSettle (legPtrAt (txDataPtr c metas signers 2) slotIdx)).lockedMm.toNat
          slotIdx.toNat < 8 ∧
          pKey = (metas.get ⟨2, by omega⟩).key ∧
          Core.Kernels.getClockSlot (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok curSlot sIn ∧
          findLegLoop (txDataPtr c metas signers 2) mkt.marketId 0 sIn = .ok slotIdx sIn ∧
          settleAndRefreshLeg (txDataPtr c metas signers 0) (txDataPtr c metas signers 1)
            (txDataPtr c metas signers 2) slotIdx curSlot (mode == 0) sIn = .ok sf sSettle ∧
          (mode = 0 ∨ mode = 1) ∧
          sf.toNat ≤ markLossNat mkt (legOf pre slotIdx.toNat) ∧
          rawClose.toNat ≤ (legOf pre slotIdx.toNat).rawBasis.toNat ∧
          feeBase ≤ legEqSettle ∧
          MarkSettleEquityRule mkt (legOf pre slotIdx.toNat) sf (portfolioEquity pre) eqSettle ∧
          MarkSettleEquityRule mkt (legOf pre slotIdx.toNat) sf (legEquity pre slotIdx.toNat) legEqSettle ∧
          (0 < sf.toNat ∨ legEqSettle < newMarginNat (legOf pre slotIdx.toNat) mkt mkt.mmBps) ∧
          liqFee.toNat = liqFeeExact (sideEffQtyNat mkt (legOf pre slotIdx.toNat).side rawClose)
            mkt.markPrice.toNat mkt.liqFeeBps.toNat feeBase ∧
          portfolioEquity after + liqFee.toNat = eqSettle ∧
          legEquity after slotIdx.toNat + liqFee.toNat = legEqSettle ∧
          (mode = 1 → sf = 0 ∧ legEqSettle < newMarginNat (legOf pre slotIdx.toNat) mkt mkt.mmBps) ∧
          (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after)) := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId cpi
    (k := 2048) (by decide)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, idx,
    cur, mid, sf, fresh, liqFee, sIn, sSettle, sFresh, feeIn, feeOut,
    unpack, num, hModeLd, hReqLd, checks, md, pd, vm, hModeLe, hi, hSideIn, hRawIn,
    hClock, hMidL, input, loc, settle, refresh, steps,
    feeStep, metadata, hTrig, hFeeEq, bound, feeRun, tailRun⟩ := liq_prefix_exact_mpq room0
      (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
        (liquidation_accounts bounds cpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨hSlPtr, hSlLen⟩ := liqUnpack_ixSlice bounds unpack
  rw [hSlPtr, hSlLen] at hModeLd hReqLd
  have hModeIx : mode = ixOptU8 ix 1 := loadOptU8_ix_eq bounds (by decide) hModeLd
  have hReqIx : reqQty = ixOptU64 ix 2 := loadOptU64_ix_eq bounds (by decide) hReqLd
  subst hModeIx hReqIx
  obtain ⟨b, P, pf0, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts bounds cpi unpack checks md pd
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := pf0
  change side = (Leg.read sIn (legPtrAt (b.dataPtr 2) idx)).side at hSideIn
  change rawB = (Leg.read sIn (legPtrAt (b.dataPtr 2) idx)).rawBasis at hRawIn
  change settleAndRefreshLeg (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
    idx cur (ixOptU8 ix 1 == 0) sIn = .ok sf sSettle at settle
  change 0 < sf.toNat ∨ legEquityState sSettle (b.dataPtr 2) idx <
    (Leg.read sSettle (legPtrAt (b.dataPtr 2) idx)).cachedMm.toNat at hTrig
  change liqFee.toNat = liqFeeExact
    (sideEffQtyNat (Market.read sFresh (b.dataPtr 1)) side
      (liqRawClose sf (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
        (Leg.read sSettle (legPtrAt (b.dataPtr 2) idx)).lockedMm (ixOptU64 ix 2) rawB))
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
      (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) idx (ixOptU8 ix 1 == 0)
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, _, _, _, _, move, _⟩, _⟩ :=
      settleAndRefreshLeg_core pf hi cur (ixOptU8 ix 1 == 0) sIn sSettle sf rfl rfl rfl rfl roomIn hLoss hWin settle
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
    have hMidVal : mid =
        (mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) b.hLen⟩).key)).marketId := by
      unfold Market.get_marketId at hMidL
      exact ((loadU64_ok_iff ..).mp hMidL).1.trans (congrArg Market.marketId hMktEq)
    have hLegEq : Leg.read sIn (legPtrAt (b.dataPtr 2) idx) = legOf pre idx.toNat := by
      rw [hLegsPre idx.toNat hi, hIdxOf, hPIn.2.1 idx hi]
    have hRawEq : rawB = (legOf pre idx.toNat).rawBasis := hRawIn.trans (congrArg Leg.rawBasis hLegEq)
    have hEq1 : portfolioEquityState sIn (b.dataPtr 2) = portfolioEquity pre := by rw [hPIn.2.2.1, ← hEqPre]
    have hLEq1 : legEquityState sIn (b.dataPtr 2) idx = legEquity pre idx.toNat := by
      rw [hPIn.2.2.2, hLegEqPre idx.toNat hi, hIdxOf]
    have hModeOr : ixOptU8 ix 1 = 0 ∨ ixOptU8 ix 1 = 1 := by
      have h1 := UInt8.le_iff_toNat_le.mp hModeLe
      have h0 : (1 : UInt8).toNat = 1 := rfl
      by_cases hm0 : (ixOptU8 ix 1).toNat = 0
      · exact Or.inl (UInt8.toNat_inj.mp hm0)
      · exact Or.inr (UInt8.toNat_inj.mp (by omega))
    have hSfLe : sf.toNat ≤ markLossNat
        (mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) b.hLen⟩).key))
        (legOf pre idx.toNat) := by
      rw [← hMktEq, ← hLegEq]
      exact hSfLe0
    let rawC := liqRawClose sf (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
      (Leg.read sSettle (legPtrAt (b.dataPtr 2) idx)).lockedMm (ixOptU64 ix 2) (legOf pre idx.toNat).rawBasis
    have hRawLe : rawC.toNat ≤ (legOf pre idx.toNat).rawBasis.toNat := liqRawClose_le sf _ _ _ _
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
      rw [hFeeEq, hRawEq, ← hMktEq, ← hLegEq, ← hSideIn, hMFresh, sideEffQtyNat_congr hSEq.2.2.2.2.1,
        hSEq.2.2.2.2.1.2.2.2.2.2.2.2.2, hBpsSet]
      dsimp only [rawC]
      rw [hLegEq]
    have hPostP : portfolioEquity after + liqFee.toNat = portfolioEquityState sSettle (b.dataPtr 2) := by
      rw [hEqPost, hTailP, hFeeP, hEFeeIn.2.2.1]
    have hPostL : legEquity after idx.toNat + liqFee.toNat = legEquityState sSettle (b.dataPtr 2) idx := by
      rw [hLegEqPost idx.toNat hi, hIdxOf, hTailL, hFeeL, hEFeeIn.2.2.2]
    have hClean : PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after := fun hc => by
      have hCIn : InactiveLegsZeroPnl sIn (b.dataPtr 2) := (hCleanPre.mp hc).of_legs_eq hPIn.2.1
      have hCSet : InactiveLegsZeroPnl sSettle (b.dataPtr 2) :=
        ⟨fun j hj ha => by
          by_cases hji : j = idx
          · exact absurd (hji ▸ ha) hSAct
          · rw [hSEq.2.2.2.2.2.2.2 j hj hji] at ha ⊢
            exact hCIn.1 j hj ha,
         fun j hj ha hr => by
          by_cases hji : j = idx
          · subst hji
            rw [hSEq.2.2.2.2.2.1]
            rw [hSEq.2.2.2.2.2.2.1] at hr
            exact hCIn.2 j hj active hr
          · rw [hSEq.2.2.2.2.2.2.2 j hj hji] at ha hr ⊢
            exact hCIn.2 j hj ha hr⟩
      exact hCleanPost.mpr (hTailCl (hFeeCl (hCSet.of_legs_eq hEFeeIn.2.1)))
    have hLocMid : findLegLoop (b.dataPtr 2)
        (mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) b.hLen⟩).key)).marketId 0 sIn =
        .ok idx sIn := hMidVal ▸ loc
    exact ⟨after, hTgt ▸ hLk, Or.inr ⟨b.hLen, idx, cur, sf, liqFee, sIn, sSettle,
      hi, hTgt, hClock, hLocMid, settle, hModeOr, hSfLe, hRawLe, hBaseLe,
      markSettle_rw hMktEq hLegEq hEq1 rfl hSEq.1,
      markSettle_rw hMktEq hLegEq hLEq1 rfl hSEq.2.1,
      hTrigM, hFeeExact, hPostP, hPostL,
      fun hm1 => ⟨hM1Sf hm1, hTrigM.resolve_left (by
        rw [hM1Sf hm1]
        decide)⟩, hClean⟩⟩
  · obtain ⟨after, hLk, hO, hD⟩ := liq_non_target_dataUnchanged hOpen lookup hnd ne0 ne1 hTgt foot keep tail extra
    exact ⟨after, hLk, Or.inl ⟨hO, hD⟩⟩

end

#print axioms liqUnpack_ixSlice
#print axioms loadOptU8_ix_eq
#print axioms loadOptU64_ix_eq
#print axioms handleLiquidate_step_equity
end Percolator.Verify.TypedOpenStepLiqTx

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepLiqTx."
