import Percolator.Verify.TypedRewardSinkWitnessPre

/-!
Concrete non-vacuity witness for Percolator Issue #147:
instantiates `completeRewardDbTrace_settleEpoch_liveness_wsol_sink` on the reachable
`CompleteRewardDbTrace` state `wDb0 -> wDb` (`slot 0 -> slot 1`) from `TypedRewardSinkFixture`,
with a real derived off-curve PDA authority, live tracked `BidReceipt`, `burnMode = 1`, native
wSOL (`isNative = 1`, `decimals = 9`), and `totalBids = 100 > 0`, running real
`RewardModule.dispatch` and obtaining exact clearing (`quotePaid = 500`), escrow/sink token
movement (`100 -> 0`, `0 -> 100`), and native lamport movement (`2039380 -> 2039280`,
`2039280 -> 2039380`).
-/
namespace Percolator.Verify.TypedRewardSinkWitness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardAccountDbClosureFinal Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardSinkPre Percolator.Verify.TypedRewardSinkReachable
open Percolator.Verify.TypedRewardSinkFixture Percolator.Verify.TypedRewardSinkWitnessSetup
open Percolator.Verify.TypedRewardSinkWitnessPre

/-- Concrete non-vacuity witness for `completeRewardDbTrace_settleEpoch_liveness_wsol_sink`:
all premises are jointly satisfiable on a reachable `CompleteRewardDbTrace` state with
`burnMode = 1`, native wSOL (`isNative = 1`, `decimals = 9`), and `totalBids = 100 > 0`. -/
theorem completeRewardDbTrace_settleEpoch_liveness_wsol_sink_witness :
    CompleteRewardDbInv wAuth wLayout wDb0 ∧
    CompleteRewardDbTrace wAuth wLayout wDb0 wLayout wDb ∧
    wS.readU8 ((wView wCfgKey).dataPtr + RewOff.burnMode) = 1 ∧
    wS.readU64 ((wView wEpKey).dataPtr + EpochOff.totalBids) = 100 ∧
    ∃ w, RewardModule.dispatch ACC_MEM_LO wS = .ok () w ∧
      SettlePostNative (wView wCfgKey) (wView wEpKey) (wView wEscKey) (wPtr 4) (wPtr 6) wS w ∧
      (w.readU64 ((wView wEpKey).dataPtr + EpochOff.quotePaid)).toNat = 500 ∧
      w.readU64 ((wView wEscKey).dataPtr + SPL_TOKEN_AMOUNT_OFF) = 0 ∧
      w.readU64 ((wPtr 6).dataPtr + SPL_TOKEN_AMOUNT_OFF) = 100 ∧
      w.readU64 (wView wEscKey + 72) = 2039280 ∧
      w.readU64 (wPtr 6 + 72) = 2039380 := by
  have hPid : readPubkey wS wB.progIdPtr = wProg := by
    rw [wSer_eq]
    exact serializeTx_progId_eq wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
  have hBurnMode : wS.readU8 ((wView wCfgKey).dataPtr + RewOff.burnMode) = 1 := by
    rw [wView_cfg, wReadU8 ⟨0, by decide⟩ wCfgKey RewOff.burnMode (wFitLt wSzCfg (by decide))]
    simp only [dbByte, show dbData wDb wCfgKey = wCfgData from wDb0_data_cfg,
      wCfgData, byteArrayRead_wSparseBytes]
    decide
  have hTotBids : wS.readU64 ((wView wEpKey).dataPtr + EpochOff.totalBids) = 100 := by
    rw [wView_ep, wReadU64 ⟨1, by decide⟩ wEpKey EpochOff.totalBids (wFit wSzEp (by decide))]
    simp only [dbWord, show dbData wDb wEpKey = wEpData from wDb0_data_ep,
      wEpData, wSparseReadU64, wSparseReadU32]
    decide
  have hPot : wS.readU64 ((wView wEpKey).dataPtr + EpochOff.quotePot) = 1000 := by
    rw [wView_ep, wReadU64 ⟨1, by decide⟩ wEpKey EpochOff.quotePot (wFit wSzEp (by decide))]
    simp only [dbWord, show dbData wDb wEpKey = wEpData from wDb0_data_ep,
      wEpData, wSparseReadU64, wSparseReadU32]
    decide
  have hVirt : wS.readU64 ((wView wEpKey).dataPtr + EpochOff.virtBids) = 100 := by
    rw [wView_ep, wReadU64 ⟨1, by decide⟩ wEpKey EpochOff.virtBids (wFit wSzEp (by decide))]
    simp only [dbWord, show dbData wDb wEpKey = wEpData from wDb0_data_ep,
      wEpData, wSparseReadU64, wSparseReadU32]
    decide
  have hEscBal : wS.readU64 ((wView wEscKey).dataPtr + SPL_TOKEN_AMOUNT_OFF) = 100 := by
    rw [wView_esc, wReadU64 ⟨3, by decide⟩ wEscKey SPL_TOKEN_AMOUNT_OFF (wFit wSzEsc (by decide))]
    simp only [dbWord, show dbData wDb wEscKey = wTokData wMintKey wAuth 100 1 from wDb0_data_esc,
      wTokData, wSparseReadU64, wSparseReadU32]
    decide
  have hSinkBal : wS.readU64 ((wPtr 6).dataPtr + SPL_TOKEN_AMOUNT_OFF) = 0 := by
    rw [wReadU64 ⟨6, by decide⟩ wSinkKey SPL_TOKEN_AMOUNT_OFF (wFit wSzSink (by decide))]
    simp only [dbWord, show dbData wDb wSinkKey = wTokData wMintKey wSinkKey 0 1 from wDb0_data_sink,
      wTokData, wSparseReadU64, wSparseReadU32]
    decide
  have hEscLam : wS.readU64 (wView wEscKey + 72) = 2039380 := by
    rw [wView_esc, wL ⟨3, by decide⟩ wEscKey]
    simp [Chain.acctOrEmpty, wDb, wDb0, wAcct, wEscKey, wRcKey, wEpKey, wCfgKey, wk]
  have hSinkLam : wS.readU64 (wPtr 6 + 72) = 2039280 := by
    rw [wL ⟨6, by decide⟩ wSinkKey]
    simp [Chain.acctOrEmpty, wDb, wDb0, wAcct, wSinkKey, wEscKey, wRcKey, wEpKey, wCfgKey, wk]
  have hNative : wS.readU32 ((wView wEscKey).dataPtr + 109) ≠ 0 := by
    rw [wView_esc, wReadU32 ⟨3, by decide⟩ wEscKey 109 (wFit wSzEsc (by decide))]
    simp only [show dbData wDb wEscKey = wTokData wMintKey wAuth 100 1 from wDb0_data_esc,
      wTokData, wSparseReadU32]
    decide
  have hReq : VerifiedSettleRequest wS (wView wCfgKey) (wView wEpKey) (wView wEscKey)
      (wPtr 4) (wPtr 5) := by
    have hVirtLt : (wS.readU64 ((wView wEpKey).dataPtr + EpochOff.virtBids)).toNat + 3 < 2 ^ 64 := by
      rw [hVirt]
      decide
    have hSum : (wS.readU64 ((wView wEpKey).dataPtr + EpochOff.totalBids)).toNat +
        (wS.readU64 ((wView wEpKey).dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 := by
      rw [hTotBids, hVirt]
      decide
    have hSlot : wS.slot = 1 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨by decide, by decide⟩, by decide, hVirtLt, hSum⟩
    · rw [wView_cfg, wReadU64 ⟨0, by decide⟩ wCfgKey RewOff.activeQuote (wFit wSzCfg (by decide))]
      simp only [dbWord, show dbData wDb wCfgKey = wCfgData from wDb0_data_cfg,
        wCfgData, wSparseReadU64, wSparseReadU32]
      decide
    · rw [wView_cfg, wView_ep,
        show readPubkey wS (wPtr 1).keyPtr = wEpKey from wK ⟨1, by decide⟩ wEpKey,
        wReadPk ⟨0, by decide⟩ wCfgKey RewOff.activeEpochAcc (wFit wSzCfg (by decide))]
      simp only [dbPubkey, dbWord, show dbData wDb wCfgKey = wCfgData from wDb0_data_cfg,
        wCfgData, wSparseReadU64, wSparseReadU32]
      decide
    · rw [wView_ep, wReadU64 ⟨1, by decide⟩ wEpKey EpochOff.endSlot (wFit wSzEp (by decide)), hSlot]
      simp only [dbWord, show dbData wDb wEpKey = wEpData from wDb0_data_ep,
        wEpData, wSparseReadU64, wSparseReadU32]
      decide
    · rw [wView_cfg, wView_esc,
        show readPubkey wS (wPtr 3).keyPtr = wEscKey from wK ⟨3, by decide⟩ wEscKey,
        wReadPk ⟨0, by decide⟩ wCfgKey RewOff.targetEscrow (wFit wSzCfg (by decide))]
      simp only [dbPubkey, dbWord, show dbData wDb wCfgKey = wCfgData from wDb0_data_cfg,
        wCfgData, wSparseReadU64, wSparseReadU32]
      decide
    · rw [wView_cfg, show readPubkey wS (wPtr 4).keyPtr = wMintKey from wK ⟨4, by decide⟩ wMintKey,
        wReadPk ⟨0, by decide⟩ wCfgKey RewOff.targetMint (wFit wSzCfg (by decide))]
      simp only [dbPubkey, dbWord, show dbData wDb wCfgKey = wCfgData from wDb0_data_cfg,
        wCfgData, wSparseReadU64, wSparseReadU32]
      decide
    · rw [wView_cfg,
        show readPubkey wS (wPtr 5).keyPtr = splTokenProgId from wK ⟨5, by decide⟩ splTokenProgId,
        wReadPk ⟨0, by decide⟩ wCfgKey RewOff.targetTokProg (wFit wSzCfg (by decide))]
      simp only [dbPubkey, dbWord, show dbData wDb wCfgKey = wCfgData from wDb0_data_cfg,
        wCfgData, wSparseReadU64, wSparseReadU32]
      decide
  let hDisp : DispatchAt ACC_MEM_LO wS (wView wCfgKey) 3 := by
    refine ⟨9, ixSlice wB, wB.progIdPtr, ?_, by decide, ?_⟩
    · rw [wSer_eq, wView_cfg]
      exact parseIxOnly_ok wB
    · rw [wSer_eq]
      have hix := readIxByte wB 0 (by decide)
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hix
      rw [hix]
      decide
  have hGuards : SettleGuards wS hDisp.n (wView wCfgKey) (wView wEpKey) (wPtr 2)
      (wView wEscKey) (wPtr 4) (wPtr 5) hDisp.pid := by
    have hN : (hDisp.n ≥ 6) = true := by decide
    have hP : hDisp.pid = wB.progIdPtr := rfl
    refine ⟨hN, wView_cfg ▸ wNdMarker ⟨0, by decide⟩, wView_ep ▸ wNdMarker ⟨1, by decide⟩,
      wNdMarker ⟨2, by decide⟩, wView_esc ▸ wNdMarker ⟨3, by decide⟩, wNdMarker ⟨4, by decide⟩,
      wNdMarker ⟨5, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [wView_cfg]
      exact wWritable ⟨0, by decide⟩ (by decide)
    · rw [wView_ep]
      exact wWritable ⟨1, by decide⟩ (by decide)
    · rw [hP, wView_cfg,
        show readPubkey wS (wPtr 0).ownerPtr = (wDb.acctOrEmpty wCfgKey).owner from
          wO ⟨0, by decide⟩ wCfgKey, hPid]
      simp [Chain.acctOrEmpty, wDb, wDb0, wAcct]
    · rw [wView_cfg, wSz ⟨0, by decide⟩ wCfgKey, wSzCfg]
      rfl
    · rw [wView_cfg, wReadU32 ⟨0, by decide⟩ wCfgKey RewOff.magic (wFit wSzCfg (by decide))]
      simp only [show dbData wDb wCfgKey = wCfgData from wDb0_data_cfg, wCfgData, wSparseReadU32]
      decide
    · rw [hP, wView_ep,
        show readPubkey wS (wPtr 1).ownerPtr = (wDb.acctOrEmpty wEpKey).owner from
          wO ⟨1, by decide⟩ wEpKey, hPid]
      simp [Chain.acctOrEmpty, wDb, wDb0, wAcct, wEpKey, wCfgKey, wk]
    · rw [wView_ep, wSz ⟨1, by decide⟩ wEpKey, wSzEp]
      rfl
    · rw [wView_ep, wReadU32 ⟨1, by decide⟩ wEpKey EpochOff.magic (wFit wSzEp (by decide))]
      simp only [show dbData wDb wEpKey = wEpData from wDb0_data_ep, wEpData, wSparseReadU32]
      decide
    · rw [wView_cfg, wView_ep,
        show readPubkey wS (wPtr 0).keyPtr = wCfgKey from wK ⟨0, by decide⟩ wCfgKey,
        wReadPk ⟨1, by decide⟩ wEpKey EpochOff.cfg (wFit wSzEp (by decide))]
      simp only [dbPubkey, dbWord, show dbData wDb wEpKey = wEpData from wDb0_data_ep,
        wEpData, wSparseReadU64, wSparseReadU32]
      decide
  have hCs : (wView wCfgKey).nextCursor wS = .ok (wView wEpKey) wS ∧
      (wView wEpKey).nextCursor wS = .ok (wPtr 2) wS ∧
      (wPtr 2).nextCursor wS = .ok (wView wEscKey) wS ∧
      (wView wEscKey).nextCursor wS = .ok (wPtr 4) wS ∧
      (wPtr 4).nextCursor wS = .ok (wPtr 5) wS := by
    rw [wView_cfg, wView_ep, wView_esc, wSer_eq]
    exact ⟨wB.nextCursor_at (i := 0) (by decide), wB.nextCursor_at (i := 1) (by decide),
      wB.nextCursor_at (i := 2) (by decide), wB.nextCursor_at (i := 3) (by decide),
      wB.nextCursor_at (i := 4) (by decide)⟩
  have hTotPos : 0 < (wS.readU64 ((wView wEpKey).dataPtr + EpochOff.totalBids)).toNat := by
    rw [hTotBids]
    decide
  have hModeNe : wS.readU8 ((wView wCfgKey).dataPtr + RewOff.burnMode) ≠ 0 := by
    rw [hBurnMode]
    decide
  obtain ⟨w, hRun, hPost⟩ := completeRewardDbTrace_settleEpoch_liveness_wsol_sink
    wPre wInv0 wTrace hReq hDisp hGuards hCs (by decide) hTotPos hModeNe hNative
  have hEscKey : wLayout.targetEscrowKey = wEscKey := rfl
  have hCfgKey : wLayout.cfgKey = wCfgKey := rfl
  rw [hEscKey, hCfgKey] at hPost
  refine ⟨wInv0, wTrace, hBurnMode, hTotBids, w, hRun, hPost, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPost.2.1, hPot, hTotBids, hVirt]
    decide
  · rw [hPost.2.2.2.2.2.2.2.2.2.2.1, hEscBal, hTotBids]
    rfl
  · rw [hPost.2.2.2.2.2.2.2.2.2.2.2.1, hSinkBal, hTotBids]
    rfl
  · rw [hPost.2.2.2.2.2.2.2.2.2.2.2.2.1, hEscLam, hTotBids]
    rfl
  · rw [hPost.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSinkLam, hTotBids]
    rfl

end Percolator.Verify.TypedRewardSinkWitness

#print axioms Percolator.Verify.TypedRewardSinkWitness.completeRewardDbTrace_settleEpoch_liveness_wsol_sink_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSinkWitness."
