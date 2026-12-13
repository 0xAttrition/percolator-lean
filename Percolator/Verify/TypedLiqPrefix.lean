/-
  Shared liquidation prefix decomposition and leg-slot identity preservation (Issue #137):
  decomposes compiled `handleLiquidate` up to `liqPostFresh`, proves `rawClose < rawB ⇒ sf = 0`,
  and proves `settleAndRefreshLeg` and partial `mode1Rest` preserve target-leg `active`/`marketId`
  and leave all other leg slots untouched.
-/
import Percolator.Verify.TypedLiqTailPost
import Percolator.Verify.TypedLiqFeeCpi
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqSettleSpec
open Percolator.Verify.TypedLiqTailPost Percolator.Verify.TypedLiqFeeCpi

namespace Percolator.Verify.TypedLiqPrefix

/-- Compiled `handleLiquidate` decomposes cleanly up to `liqPostFresh` at `sFresh`, exposing
    the exact settled state, freshness loop, metadata preservation, and `liqPostFresh` run. -/
theorem handleLiquidate_to_postFresh {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr),
      TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s =
        .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
        PErr.dexMismatch s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr) (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sFresh : SvmState),
      TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s ∧
      Input.numAccounts input s = .ok n s ∧
      loadOptU8 slice.ptr slice.len 1 s = .ok mode s ∧
      loadOptU64 slice.ptr slice.len 2 s = .ok reqQty s ∧
      checkDMP dex mkt victim pid s = .ok () s ∧
      Market.require_dex mkt.dataPtr dex.keyPtr PErr.dexMismatch s = .ok () s ∧
      PortfolioHeader.require_dex victim.dataPtr dex.keyPtr PErr.dexMismatch s = .ok () s ∧
      checkDexVaultAndMint dex.dataPtr mint vault tokProg s = .ok () s ∧
      mode ≤ 1 ∧ slotIdx.toNat < 8 ∧ side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ curSlot = s.slot ∧
      Percolator.Core.Kernels.getClockSlot s = .ok curSlot sIn ∧
      Stk s sIn 40 ∧ Market.get_marketId mkt.dataPtr sIn = .ok mid sIn ∧
      findLegLoop victim.dataPtr mid 0 sIn = .ok slotIdx sIn ∧
      Leg.get_side (legPtrAt victim.dataPtr slotIdx) sIn = .ok side sIn ∧
      Leg.get_rawBasis (legPtrAt victim.dataPtr slotIdx) sIn = .ok rawB sIn ∧
      settleAndRefreshLeg dex.dataPtr mkt.dataPtr victim.dataPtr slotIdx curSlot (mode == 0) sIn =
        .ok shortfall sSettle ∧
      Stk sSettle sFresh 240 ∧ StackStep s sFresh 336 ∧ TypedLiqMeta.MPq s sFresh ∧
      let cap := (PortfolioHeader.read sSettle victim.dataPtr).capital
      let leg := Leg.read sSettle (legPtrAt victim.dataPtr slotIdx)
      let close := liqRawClose shortfall cap leg.lockedMm reqQty rawB
      liqPostFresh dex mkt victim liqTok mint vault tokProg (legPtrAt victim.dataPtr slotIdx)
        leg.posPnl close (rawB - close) cap leg.lockedMm leg.cachedMm shortfall mode side
        (liqTail dex mkt victim tokProg pid n shortfall mode side close curSlot mid freshCtx slotIdx)
        sFresh = .ok () sPost := by
  unfold handleLiquidate at h
  obtain ⟨⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩, hParse, h⟩ :=
    bind_pureM_ok (liqUnpack_pure _) h
  obtain ⟨n, hn, h⟩ := bind_pureM_ok (PureM.numAccounts _) h
  obtain ⟨mode, hModeLoad, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  obtain ⟨hMode, h⟩ := bind_require_ok h
  obtain ⟨reqQty, hReqLoad, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  obtain ⟨⟨⟩, hDMP, h⟩ := bind_pureM_ok (checkDMP_pure dex mkt victim pid) h
  obtain ⟨⟨⟩, hMD, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  obtain ⟨⟨⟩, hPD, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP hMD hPD
  obtain ⟨⟨⟩, hVM, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨⟨⟩, _, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  obtain ⟨_, h⟩ := bind_require_ok (bind_loadU8_ok h)
  obtain ⟨curSlot, sIn, hClock, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨cm, cs, cr⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hSpIn := cs.room_after (need := 2008) hSp
  obtain ⟨⟨⟩, _, h⟩ := bind_pureM_ok (oracleFresh_pure _ _) h
  obtain ⟨mid, hMid, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨slotIdx, hLoc, h⟩ := bind_pureM_ok (findLegLoop_pureM _ _ _) h
  obtain ⟨hIndex, h⟩ := bind_require_ok h
  obtain ⟨⟨⟩, _, h⟩ := bind_pureM_ok (legRequireMarket_pure _ _ _) h
  obtain ⟨side, hSide, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rawB, hRaw, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hOpen, h⟩ := bind_require_ok h
  obtain ⟨-, h⟩ := bind_require_ok (bind_loadU64_ok h)
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  obtain ⟨shortfall, sSettle, hSettle, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (hSpIn.mono (by omega)) hSettle
  have hSpS := hStS.room_after (need := 1952) hSpIn
  unfold PortfolioHeader.get_capital Leg.get_lockedMm Leg.get_cachedMm Leg.get_posPnl at h
  svm_peel_ext_all h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
  let cap := (PortfolioHeader.read sSettle victim.dataPtr).capital
  let leg := Leg.read sSettle (legPtrAt victim.dataPtr slotIdx)
  let close := liqRawClose shortfall cap leg.lockedMm reqQty rawB
  let tail ctx := liqPostFresh dex mkt victim liqTok mint vault tokProg
    (legPtrAt victim.dataPtr slotIdx) leg.posPnl close (rawB - close) cap leg.lockedMm leg.cachedMm
    shortfall mode side
    (liqTail dex mkt victim tokProg pid n shortfall mode side close curSlot mid ctx slotIdx)
  suffices joined : ∃ ctx u, Stk sSettle u 240 ∧ TypedLiqMeta.MPq sSettle u ∧
      tail ctx u = .ok () sPost by
    obtain ⟨ctx, u, total, metadata, rest⟩ := joined
    have steps : StackStep s u 336 := (cs.trans (hStS.trans (k2 := 240) total.2)).mono (by decide)
    have hMP := ((TypedLiqMeta.MPq.of_pres TypedLiqMeta.mp_clock TypedLiqMeta.pp_clock hClock).trans
      (TypedLiqMeta.MPq.of_pres (TypedLiqMeta.mp_settle _ _ _ _ _ _)
        (TypedLiqMeta.pp_settle _ _ _ _ _ _) hSettle)).trans metadata
    exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
      slotIdx, curSlot, mid, shortfall, ctx, sIn, sSettle, u, hParse, hn, hModeLoad, hReqLoad,
      hDMP, hMD, hPD, hVM, of_decide_eq_true hMode, hi, hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2,
      cr, hClock, ⟨cm, cs⟩, hMid, hLoc, hSide, hRaw, hSettle, total, steps, hMP, rest⟩
  svm_symexec +split h
  all_goals
    change (checkAllLegsFreshLoop victim.dataPtr freshCtx curSlot 0 false >>=
      fun _ => tail freshCtx) sSettle₈ = .ok () sPost at h
    clear_value tail
    obtain ⟨⟨⟩, u, loop, rest⟩ := (bind_ok_iff ..).mp h
    have before : TypedLiqMeta.MPq sSettle sSettle₈ := by
      rw [hsSettle₈, hsSettle₇, hsSettle₆, hsSettle₅, hsSettle₄, hsSettle₃, hsSettle₂, hsSettle₁]
      exact ⟨rfl, rfl, rfl⟩
    exact ⟨_, u, Stk.trans (k1 := 48) (k2 := 192) ⟨by svm_frame_close, hstack⟩
        (checkAllLegsFreshLoop_stack _ _ _ 0 false (hstack.room_after (hSpS.mono (by decide))) loop),
      before.trans (TypedLiqMeta.MPq.of_pres (TypedLiqMeta.mp_cafl _ _ _ _ _ 0 rfl)
        (TypedLiqMeta.pp_cafl _ _ _ _ _ 0 rfl) loop), rest⟩

/-- If `liqRawClose < rawB` (partial liquidation), then necessarily `shortfall = 0`. -/
theorem liqRawClose_lt_shortfall_zero {sf fc lk rq rawB : UInt64}
    (hLt : (liqRawClose sf fc lk rq rawB).toNat < rawB.toNat) : sf = 0 := by
  unfold liqRawClose at hLt
  by_cases hSf : sf > 0
  · have hT : (decide (sf > 0) || fc == 0 && lk == 0 || rq == 0 || decide (rq ≥ rawB)) = true := by
      simp [hSf]
    simp only [hT, ↓reduceIte] at hLt
    exact absurd hLt (Nat.lt_irrefl _)
  · exact u64_eq_zero_of_not_pos hSf

/-- `settleAndRefreshLeg` preserves the target leg's `active` and `marketId` fields and leaves
    all other leg slots untouched. -/
theorem settleAndRefreshLeg_leg_id {d m p : Ptr} (pf : PFrame d m p) {i cur sf : UInt64}
    {ab : Bool} (hi : i.toNat < 8) {s t : SvmState} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok sf t) :
    (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧
    (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i →
      Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
  have hSp := settleAndRefreshLeg_spec pf hi cur ab s t sf rfl rfl rfl rfl room hSF hRW h
  have hAct := (settleAndRefreshLeg_id pf hi room h).2
  have hMid := (settleAndRefreshLeg_margin_and_settled pf hi room h).2.2.2.2.2.2
  exact ⟨hAct, hMid, hSp.2.2⟩

/-- Partial `mode1Rest` preserves the target leg's `active` and `marketId` and all other legs. -/
theorem mode1Rest_partial_leg_id {dex mkt pfl lq : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr pfl.dataPtr lq.dataPtr mkt.keyPtr)
    {side : UInt8} {rawClose curSlot mid freshCtx oi : UInt64}
    {sFee sPost : SvmState} (room : StackRoom sFee (56 + 40 + 320 + 40))
    (hSide : (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).side ≠ SIDE_FLAT)
    (hLt : rawClose.toNat < (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).rawBasis.toNat)
    (hRun : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () sPost) :
    (Leg.read sPost (legPtrAt pfl.dataPtr slotIdx)).active =
      (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).active ∧
    (Leg.read sPost (legPtrAt pfl.dataPtr slotIdx)).marketId =
      (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).marketId ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
      Leg.read sPost (legPtrAt pfl.dataPtr j) = Leg.read sFee (legPtrAt pfl.dataPtr j)) := by
  unfold mode1Rest at hRun
  obtain ⟨_, hRun⟩ := bind_require_ok hRun
  obtain ⟨liqSlot, s4, hfind, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hs8, _, _, _, hW4⟩ :=
    findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW sFee s4 hfind
  obtain ⟨_, hA4, _, _, _, _, hsp4, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ hfind
  have hR4 : StackRoom s4 (56 + 40 + 320 + 40) := room.of_sp_eq hsp4
  obtain ⟨_, hRun⟩ := bind_require_ok (bind_loadU8_ok hRun)
  obtain ⟨_, s6, hset, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, _, _, _, _, st6, _⟩ :=
    TypedTradeWire3.settleAndRefreshLeg_pres tf.pf hs8 curSlot hA4 (hR4.mono (by omega)) hset
  have hR6 : StackRoom s6 (40 + 320 + 40) := st6.room_after (need := 40 + 320 + 40) hR4
  obtain ⟨_, s7, hcr, hRun⟩ := (bind_ok_iff ..).mp hRun
  have st7 : StackStep s6 s7 40 := creditLegRaw_stack tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr
  have hR7 : StackRoom s7 (320 + 40) := st7.room_after (need := 320 + 40) hR6
  obtain ⟨_, s8, hIm, hDF⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hm8, st8⟩ := requirePortfolioIm_stack _ _ _ (hR7.mono (by omega)) hIm
  have hq48 : MemStackOr sFee s8 (PflFoot dex.dataPtr mkt.dataPtr lq.dataPtr) :=
    ((hW4.trans_same ((o13_settle_cert tf.pf hs8 (hR4.mono (by omega)) hA4 hset).1).1).trans_same
      (creditLegRaw_preserves_inv tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr).2.2.2).trans_same
      (hm8.weaken fun _ hx => hx.elim)
  have hLegs8 := (pfl_read_frame pf hq48 (pflFoot_disj pf tf.disj)).2
  obtain ⟨_, sDeb, hDeb, hFree⟩ := (bind_ok_iff ..).mp hDF
  have hR8 : StackRoom s8 40 := st8.room_after (need := 40) hR7
  have hLeg8 := hLegs8 slotIdx hi
  obtain ⟨_, _, _, ctxDeb, _⟩ := rawLeg_effect (side := none) pf hi hR8 hDeb
  have hF := pf.leg hi
  unfold debitLegRaw at hDeb
  obtain ⟨_, sA, hRaw, h1⟩ := (bind_ok_iff ..).mp hDeb
  obtain ⟨hRawEq, hSa⟩ := (Leg.get_rawBasis_ok_iff ..).mp hRaw
  rw [hSa] at h1
  subst hRawEq
  obtain ⟨_, sB, hSetR, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨hLb, _⟩ := Leg.read_after_set_rawBasis (legPtrAt pfl.dataPtr slotIdx) _ s8 sB hF.vl hSetR
  have hRemNe : (Leg.read s8 (legPtrAt pfl.dataPtr slotIdx)).rawBasis - rawClose ≠ 0 := by
    have hLt8 : rawClose.toNat < (Leg.read s8 (legPtrAt pfl.dataPtr slotIdx)).rawBasis.toNat :=
      hLeg8 ▸ hLt
    intro e
    have := MathAuto.toNat_sub_eq (Nat.le_of_lt hLt8)
    rw [e, UInt64.toNat_zero] at this
    omega
  simp only [beq_iff_eq, hRemNe, ↓reduceIte] at h2
  obtain ⟨_, _, _, _, ctxS, _, _, _, _⟩ :=
    syncLegMargins_spec pf hi curSlot sB sDeb rfl rfl rfl rfl
      (StackRoom.of_sp_eq hR8 (storeU64_sp hSetR)) h2
  have hFreeEq : sPost = sDeb := by
    apply TypedLiqMode1Post.freeLegIfEmpty_open_eq pf hi _ hFree
    rw [ctxS.rl, hLb, hLeg8]
    exact hSide
  subst hFreeEq
  exact ⟨by rw [ctxS.rl, hLb, hLeg8], by rw [ctxS.rl, hLb, hLeg8], fun j hj hne =>
    (Ctx.other_leg pf hi hj hne.symm ctxDeb).trans (hLegs8 j hj)⟩

/-- Deterministic execution binding for a compiled `handleLiquidate` call on `serializeTxWithCpi`. -/
def LiqCallBound {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (hCpi : VerifyCpiHandler) (b : TxSlotBundle c metas sg ix pid 7)
    (slice : LeanSVM.ByteSlice) (mode side : UInt8)
    (reqQty rawB slotIdx curSlot mid shortfall : UInt64) (sIn sSettle : SvmState) : Prop :=
  let s0 := b.sPreCpi hCpi
  TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO s0 =
    .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
      b.slotPtr 6, slice, b.progIdPtr) s0 ∧
  loadOptU8 slice.ptr slice.len 1 s0 = .ok mode s0 ∧
  loadOptU64 slice.ptr slice.len 2 s0 = .ok reqQty s0 ∧
  Percolator.Core.Kernels.getClockSlot s0 = .ok curSlot sIn ∧
  Market.get_marketId (b.dataPtr 1) sIn = .ok mid sIn ∧
  findLegLoop (b.dataPtr 2) mid 0 sIn = .ok slotIdx sIn ∧
  Leg.get_side (legPtrAt (b.dataPtr 2) slotIdx) sIn = .ok side sIn ∧
  Leg.get_rawBasis (legPtrAt (b.dataPtr 2) slotIdx) sIn = .ok rawB sIn ∧
  settleAndRefreshLeg (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) slotIdx curSlot (mode == 0) sIn =
    .ok shortfall sSettle

/-- Post-`commitTx` readback of market (slot 1) and victim portfolio (slot 2) from a dirty frame. -/
theorem commit_readback_mkt_pfl {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas sg ix pid 7) (accounts : DMPCtx c metas sg ix pid)
    (hnd : ∀ i, b.nonDup i = true) {ex : List Nat} {sPost : SvmState}
    (hAllMem : MemStackOr (b.sPreCpi hCpi) sPost
      (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots [5, 3] x) ∨
        x.toNat < ACC_MEM_LO.toNat)) :
    mktOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 1)) = Market.read sPost (b.dataPtr 1) ∧
    pflOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)) =
      PortfolioHeader.read sPost (b.dataPtr 2) ∧
    (∀ j : Nat, j < 8 →
      legOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)) j =
      Leg.read sPost (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))) := by
  have hLen := b.hLen
  have hL1 : 1 < metas.length := by omega
  have hL2 : 2 < metas.length := by omega
  have rd1 : TxCommitFrame.SlotReadback b sPost 1 :=
    (TxCommitFrame.readback_of_header (b := b) (i := 1) ⟨hnd 1, accounts.wM⟩ fun _ hx =>
      (mem_clean hAllMem hL1 (b.hNonDup 1 (hnd 1)) (by decide) (Or.inr rfl)
        (Nat.le_add_right 88 _) hx).symm).1
  have rd2 : TxCommitFrame.SlotReadback b sPost 2 :=
    (TxCommitFrame.readback_of_header (b := b) (i := 2) ⟨hnd 2, accounts.wP⟩ fun _ hx =>
      (mem_clean hAllMem hL2 (b.hNonDup 2 (hnd 2)) (by decide) (Or.inr rfl)
        (Nat.le_add_right 88 _) hx).symm).1
  refine ⟨rd1.readStruct (svm_codec Market) (size_le accounts.hM accounts.szM),
    rd2.readStruct (svm_codec PortfolioHeader)
      (Nat.le_trans (by decide) (size_le accounts.hP accounts.szP)), fun j hj => ?_⟩
  have hSz : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    have h1 : PflOff.size.toNat ≤ (b.acct 2).data.size := size_le accounts.hP accounts.szP
    have h2 : portfolioLayout.totalSize.toNat = PflOff.size.toNat := by decide
    omega
  exact (rd2.readArray portfolioLayout hSz).2 j hj

end Percolator.Verify.TypedLiqPrefix

#print axioms Percolator.Verify.TypedLiqPrefix.handleLiquidate_to_postFresh
#print axioms Percolator.Verify.TypedLiqPrefix.settleAndRefreshLeg_leg_id
#print axioms Percolator.Verify.TypedLiqPrefix.mode1Rest_partial_leg_id
#print axioms Percolator.Verify.TypedLiqPrefix.commit_readback_mkt_pfl
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqPrefix."
