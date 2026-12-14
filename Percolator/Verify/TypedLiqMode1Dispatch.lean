import Percolator.Verify.TypedLiqMode1AgaveHyps
import Percolator.Verify.TypedLiqMultiLegMode1

/-! End-to-end `Core.dispatch` mode-1 liquidation exactness (zero frame assumptions beyond
`AgaveTxBounds` + `CpiPolicyAgave`) and concrete non-vacuity witness for
`TypedLiqMode1Headline.handleLiquidate_mode1_exact` on the live multi-leg state `mwSetup`. -/
namespace Percolator.Verify.TypedLiqMode1Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open LeanSVM.Verify.AgaveAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedTradeWire1
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqMeta Percolator.Verify.TypedLiqMode1Exact
open Percolator.Verify.TypedLiqMode1Headline Percolator.Verify.TypedLiqMode1AgaveHyps
open Percolator.Verify.TypedOpenStepLiqTx Percolator.Verify.TypedLiqMultiLegMode1

/-- **Compiled `Core.dispatch` mode-1 liquidation exactness (zero frame assumptions):**
Any successful `Core.dispatch` on opcode `IxOp.liquidate` with mode byte `1` under `AgaveTxBounds`
and `CpiPolicyAgave` yields the full `Mode1LiqSummary` with `reqQty = ixOptU64 ix 2` and every
existential witness tied directly to the compiled execution and instruction bytes. -/
theorem core_dispatch_liquidate_mode1_exact {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler}
    {sPost : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId cpi)
    (hNe2022 : progId ≠ splToken2022ProgId) (hLen : 2 ≤ ix.size)
    (hOpByte : byteArrayRead ix 0 = IxOp.liquidate) (hModeByte : byteArrayRead ix 1 = 1)
    (hDisp : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) = .ok () sPost) :
    let s := serializeTxWithCpi c metas signers ix progId cpi
    ∃ (dex mkt victim liqTok mint vault tokProg keeper owner : AccountView)
      (slice : LeanSVM.ByteSlice) (pid : Ptr) (side : UInt8)
      (rawB slotIdx curSlot mid liqFee rawClose keeperSlot : UInt64)
      (sIn sSettle sFee sKAlloc sKSet : SvmState),
      LiquidateBaseAccs.unpack ACC_MEM_LO s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s ∧
      loadOptU8 slice.ptr slice.len 1 s = .ok 1 s ∧
      loadOptU64 slice.ptr slice.len 2 s = .ok (ixOptU64 ix 2) s ∧
      Core.Kernels.getClockSlot s = .ok curSlot sIn ∧
      Market.get_marketId (AccountView.dataPtr mkt) sIn = .ok mid sIn ∧
      findLegLoop (AccountView.dataPtr victim) mid 0 sIn = .ok slotIdx sIn ∧
      side = (Leg.read s (legPtrAt (AccountView.dataPtr victim) slotIdx)).side ∧
      rawB = (Leg.read s (legPtrAt (AccountView.dataPtr victim) slotIdx)).rawBasis ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) slotIdx curSlot false sIn = .ok 0 sSettle ∧
      AccountView.nextCursor tokProg s = .ok keeper s ∧
      AccountView.nextCursor keeper sFee = .ok owner sFee ∧
      findOrAllocLegSlot (AccountView.dataPtr keeper) (AccountView.keyPtr mkt) mid sFee = .ok keeperSlot sKAlloc ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr keeper) keeperSlot curSlot false sKAlloc = .ok 0 sKSet ∧
      Mode1LiqSummary (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        (AccountView.dataPtr keeper) side (ixOptU64 ix 2) rawB slotIdx liqFee rawClose
        s sSettle sPost keeperSlot sKSet := by
  obtain ⟨op, _, _, ixSl, _, _, hP, _, hCode, hOpRun⟩ := dispatch_ok_exists_op hDisp
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId cpi bounds
  cases hv.parseIxOnly_valid.symm.trans hP
  rw [serializeTxWithCpi_readU8] at hCode
  have hRead := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 (by omega)
  have hZ : UInt64.ofNat 0 = 0 := rfl
  rw [hZ, UInt64.add_zero] at hRead
  have hOpEq : op = .liquidate := by
    have hC : op.code = IxOp.liquidate := hCode.symm.trans (hRead.trans hOpByte)
    cases op
    all_goals first | rfl | exact absurd hC (by decide)
  subst hOpEq
  obtain ⟨hSp, hPF, hMode1, hKeepFrame, hCpiFrame⟩ :=
    handleLiquidate_mode1_agave_hyps bounds policy hNe2022 hLen hModeByte
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, keeper, owner, slice, pid, side,
    reqQty, rawB, slotIdx, curSlot, mid, liqFee, rawClose, keeperSlot, sIn, sSettle, sFee, sKAlloc, sKSet,
    hUnp, hM1, hReq, hClk, hMid, hLoc, hSide, hRaw, hSet, hCT, hCK, hKA, hKS, hSum⟩ :=
    handleLiquidate_mode1_exact hSp hPF hMode1 hKeepFrame hCpiFrame hOpRun
  obtain ⟨hSlPtr, hSlLen⟩ := liqUnpack_ixSlice bounds hUnp
  have hReqEq : reqQty = ixOptU64 ix 2 := loadOptU64_ix_eq bounds (by decide) (hSlPtr ▸ hSlLen ▸ hReq)
  subst hReqEq
  exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, keeper, owner, slice, pid, side,
    rawB, slotIdx, curSlot, mid, liqFee, rawClose, keeperSlot, sIn, sSettle, sFee, sKAlloc, sKSet,
    hUnp, hM1, hReq, hClk, hMid, hLoc, hSide, hRaw, hSet, hCT, hCK, hKA, hKS, hSum⟩

/-- **Non-vacuity witness for `TypedLiqMode1Headline.handleLiquidate_mode1_exact`:**
Every single hypothesis (`hSp`, `hPF`, `hMode1`, `hKeepFrame`, `hCpiFrame`, and live compiled
`handleLiquidate` + `Core.dispatch` success) is jointly satisfied by the concrete multi-leg
liquidation state `mwSetup.slots.sPre`. -/
theorem handleLiquidate_mode1_exact_nonvacuous :
    let s := mwSetup.slots.sPre
    ∃ sPost : SvmState,
      StackRoom s 2048 ∧
      (∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
        LiquidateBaseAccs.unpack ACC_MEM_LO s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
        checkDMP dex mkt victim pid s = .ok () s →
        Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
        PortfolioHeader.require_dex (AccountView.dataPtr victim)
          (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
        PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) ∧
        SpanValid tokProg 88 ∧
        (∀ x, inSpanNat tokProg 88 x →
          ¬ inSpan (AccountView.dataPtr dex) Dex.size x ∧
          ¬ inSpan (AccountView.dataPtr mkt) Market.size x ∧
          ¬ inSpan (AccountView.dataPtr victim) PflOff.size x) ∧
        (∀ n keeper, Input.numAccounts ACC_MEM_LO s = .ok n s → 9 ≤ n →
          AccountView.nextCursor tokProg s = .ok keeper s →
          STACK_MEM_HI.toNat ≤ keeper.toNat ∧
          ∀ x, inSpanNat keeper 88 x →
            ¬ inSpan (AccountView.dataPtr dex) Dex.size x ∧
            ¬ inSpan (AccountView.dataPtr mkt) Market.size x ∧
            ¬ inSpan (AccountView.dataPtr victim) PflOff.size x)) ∧
      (∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
        (mode : UInt8),
        LiquidateBaseAccs.unpack ACC_MEM_LO s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
        loadOptU8 slice.ptr slice.len 1 s = .ok mode s → mode = 1) ∧
      (∀ (dex mkt victim liqTok mint vault tokProg keeper owner : AccountView)
        (slice : LeanSVM.ByteSlice) (pid : Ptr) (n : UInt64) (sFee : SvmState),
        LiquidateBaseAccs.unpack ACC_MEM_LO s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
        Input.numAccounts ACC_MEM_LO s = .ok n s → 9 ≤ n →
        checkDMP dex mkt victim pid s = .ok () s →
        Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
        PortfolioHeader.require_dex (AccountView.dataPtr victim)
          (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
        AccountView.nextCursor tokProg s = .ok keeper s →
        AccountView.nextCursor tokProg sFee = .ok keeper sFee →
        AccountView.nextCursor keeper sFee = .ok owner sFee →
        AccountView.dataPtr mkt ≠ AccountView.dataPtr keeper →
        AccMemUnchanged s sFee keeper 88 →
        PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) →
        TypedLiqMode1.TakerGuards dex victim keeper owner pid sFee →
        Mode1Frame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr victim) (AccountView.dataPtr keeper)) ∧
      (∀ (dex mkt victim liqTok mint vault tokProg : AccountView)
        (slice : LeanSVM.ByteSlice) (pid : Ptr) (n fee : UInt64) (dec bump : UInt8) (u sFee : SvmState),
        LiquidateBaseAccs.unpack ACC_MEM_LO s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
        Input.numAccounts ACC_MEM_LO s = .ok n s → 9 ≤ n →
        checkDMP dex mkt victim pid s = .ok () s →
        Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
        PortfolioHeader.require_dex (AccountView.dataPtr victim)
          (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
        checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s →
        MemStackOr s u (PflFoot (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)) →
        MPq s u → StackRoom u 1600 →
        LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault fee dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump u = .ok () sFee →
        AccMemUnchanged u sFee tokProg 88 ∧
        ∀ keeper, AccountView.nextCursor tokProg s = .ok keeper s →
          AccMemUnchanged u sFee keeper 88 ∧
          (s.mem keeper = ABI.nonDupMarker →
            FeeCpiFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
              (AccountView.dataPtr victim) (AccountView.dataPtr keeper) u sFee)) ∧
      handleLiquidate ACC_MEM_LO s = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO s = .ok () sPost := by
  obtain ⟨_, _, sPost, _, _, _, _, _, hLiq, hDisp, _⟩ := multiLeg_two_leg_mode1_witness
  have hPreEq : mwSetup.slots.sPre = serializeTxWithCpi mwChain mwMetas [⟨12, 0, 0, 0⟩]
      TypedLiqMode1Chain.liqMode1Ix ⟨10, 0, 0, 0⟩ defaultCpiHandler :=
    (serializeTxWithCpi_default _ _ _ _ _).symm
  obtain ⟨hSp, hPF, hM1, hKF, hCF⟩ :=
    handleLiquidate_mode1_agave_hyps mwSetup.bounds
      (defaultCpiHandler_satisfies_cpiPolicyAgave ⟨10, 0, 0, 0⟩) (by decide) (by decide) (by decide)
  exact ⟨sPost, hPreEq ▸ hSp, hPreEq ▸ hPF, hPreEq ▸ hM1, hPreEq ▸ hKF, hPreEq ▸ hCF, hLiq, hDisp⟩

#print axioms core_dispatch_liquidate_mode1_exact
#print axioms handleLiquidate_mode1_exact_nonvacuous
end Percolator.Verify.TypedLiqMode1Dispatch

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMode1Dispatch."
