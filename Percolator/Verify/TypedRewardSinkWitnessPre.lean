import Percolator.Verify.TypedRewardSinkWitnessSetup

/-!
`SinkPre` discharge for the concrete Issue #147 non-vacuity witness.
-/
namespace Percolator.Verify.TypedRewardSinkWitnessPre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardAccountDbClosureFinal Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardSinkPre Percolator.Verify.TypedRewardSinkFixture
open Percolator.Verify.TypedRewardSinkWitnessSetup

theorem wPre : SinkPre wAuth wEpKey wLayout wDb wTx wView (wPtr 2) (wPtr 4) (wPtr 5) (wPtr 6) := by
  have hvc : wView wLayout.cfgKey = wPtr 0 := wView_cfg
  have hve : wView wLayout.targetEscrowKey = wPtr 3 := wView_esc
  have hcfg : wLayout.cfgKey = wCfgKey := rfl
  have hesc : wLayout.targetEscrowKey = wEscKey := rfl
  have hser : wTx.serialize wLayout wDb = wB.sPre := wSer_eq
  have hStep5 : (wPtr 5).nextCursor wS = .ok (wPtr 6) wS := by
    rw [wSer_eq]
    exact wB.nextCursor_at (i := 5) (by decide)
  have hlamEsc : (wDb.acctOrEmpty wEscKey).lamports = 2039380 := by
    simp [Chain.acctOrEmpty, wDb, wDb0, wAcct, wEscKey, wRcKey, wEpKey, wCfgKey, wk]
  have hlamSink : (wDb.acctOrEmpty wSinkKey).lamports = 2039280 := by
    simp [Chain.acctOrEmpty, wDb, wDb0, wAcct, wSinkKey, wEscKey, wRcKey, wEpKey, wCfgKey, wk]
  have hCfgK : accKey wS (wView wLayout.cfgKey) = wLayout.cfgKey := by
    rw [hvc, hcfg]
    exact wK ⟨0, by decide⟩ wCfgKey
  have hBump : wS.readU8 ((wView wLayout.cfgKey).dataPtr + RewOff.pdaBump) =
      dbByte wDb wLayout.cfgKey RewOff.pdaBump := by
    rw [hvc, hcfg]
    exact wReadU8 ⟨0, by decide⟩ wCfgKey RewOff.pdaBump (wFitLt wSzCfg (by decide))
  refine ⟨rfl, wReads, by simpa only [wLayout, wView_cfg, wView_ep, wView_esc] using wGeo.1, wGeo.2,
    hCfgK, wK ⟨2, by decide⟩ wAuth, hBump,
    hStep5, wNdMarker ⟨6, by decide⟩, ?_, wK ⟨5, by decide⟩ splTokenProgId, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show readPubkey wS (wPtr 6).keyPtr = wSinkKey from wK ⟨6, by decide⟩ wSinkKey, hvc,
      wReadPk ⟨0, by decide⟩ wCfgKey RewOff.burnSinkTok (wFit wSzCfg (by decide))]
    simp only [dbPubkey, dbWord, show dbData wDb wCfgKey = wCfgData from wDb0_data_cfg,
      wCfgData, wSparseReadU64, wSparseReadU32]
    decide
  · rw [wO ⟨4, by decide⟩ wMintKey]
    simp [Chain.acctOrEmpty, wDb, wDb0, wAcct, wMintKey, wQuoteKey, wSinkKey, wEscKey, wRcKey,
      wEpKey, wCfgKey, wk]
  · rw [hve, wO ⟨3, by decide⟩ wEscKey]
    simp [Chain.acctOrEmpty, wDb, wDb0, wAcct, wEscKey, wRcKey, wEpKey, wCfgKey, wk]
  · rw [wO ⟨6, by decide⟩ wSinkKey]
    simp [Chain.acctOrEmpty, wDb, wDb0, wAcct, wSinkKey, wEscKey, wRcKey, wEpKey, wCfgKey, wk]
  · rw [hve, wK ⟨4, by decide⟩ wMintKey, ← UInt64.add_zero (wPtr 3).dataPtr,
      wReadPk ⟨3, by decide⟩ wEscKey 0 (wFit wSzEsc (by decide))]
    simp only [dbPubkey, dbWord,
      show dbData wDb wEscKey = wTokData wMintKey wAuth 100 1 from wDb0_data_esc,
      wTokData, wSparseReadU64, wSparseReadU32]
    decide
  · rw [wK ⟨4, by decide⟩ wMintKey, ← UInt64.add_zero (wPtr 6).dataPtr,
      wReadPk ⟨6, by decide⟩ wSinkKey 0 (wFit wSzSink (by decide))]
    simp only [dbPubkey, dbWord,
      show dbData wDb wSinkKey = wTokData wMintKey wSinkKey 0 1 from wDb0_data_sink,
      wTokData, wSparseReadU64, wSparseReadU32]
    decide
  · rw [hve, hesc]
    exact wReadPk ⟨3, by decide⟩ wEscKey 32 (wFit wSzEsc (by decide))
  · rw [hve, wSz ⟨3, by decide⟩ wEscKey, wSzEsc]
    rfl
  · rw [wSz ⟨4, by decide⟩ wMintKey, wSzMint]
    rfl
  · rw [wSz ⟨6, by decide⟩ wSinkKey, wSzSink]
    rfl
  · change wS.readU8 ((wPtr 4).dataPtr + 45) = 1
    rw [wReadU8 ⟨4, by decide⟩ wMintKey 45 (wFitLt wSzMint (by decide))]
    simp only [dbByte, show dbData wDb wMintKey = wMintData from wDb0_data_mint,
      wMintData, byteArrayRead_wSparseBytes]
    decide
  · change wS.readU8 ((wPtr 4).dataPtr + 44) = _
    rw [hvc, wReadU8 ⟨4, by decide⟩ wMintKey 44 (wFitLt wSzMint (by decide)),
      wReadU8 ⟨0, by decide⟩ wCfgKey RewOff.targetDecimals (wFitLt wSzCfg (by decide))]
    simp only [dbByte, show dbData wDb wMintKey = wMintData from wDb0_data_mint,
      show dbData wDb wCfgKey = wCfgData from wDb0_data_cfg, wMintData, wCfgData,
      byteArrayRead_wSparseBytes]
    decide
  · rw [hve, hesc]
    exact wReadU8 ⟨3, by decide⟩ wEscKey 108 (wFitLt wSzEsc (by decide))
  · change wS.readU8 ((wPtr 6).dataPtr + 108) = 1
    rw [wReadU8 ⟨6, by decide⟩ wSinkKey 108 (wFitLt wSzSink (by decide))]
    simp only [dbByte, show dbData wDb wSinkKey = wTokData wMintKey wSinkKey 0 1 from wDb0_data_sink,
      wTokData, byteArrayRead_wSparseBytes]
    decide
  · rw [wReadU32 ⟨6, by decide⟩ wSinkKey 109 (wFit wSzSink (by decide))]
    simp only [show dbData wDb wSinkKey = wTokData wMintKey wSinkKey 0 1 from wDb0_data_sink,
      wTokData, wSparseReadU32]
    decide
  · rw [hve, hesc]
    exact wReadU32 ⟨3, by decide⟩ wEscKey 72 (wFit wSzEsc (by decide))
  · rw [hve, wReadU64 ⟨3, by decide⟩ wEscKey 64 (wFit wSzEsc (by decide)),
      wL ⟨3, by decide⟩ wEscKey, hlamEsc]
    simp only [dbWord, show dbData wDb wEscKey = wTokData wMintKey wAuth 100 1 from wDb0_data_esc,
      wTokData, wSparseReadU64, wSparseReadU32]
    decide
  · rw [hve, wReadU64 ⟨6, by decide⟩ wSinkKey 64 (wFit wSzSink (by decide)),
      wReadU64 ⟨3, by decide⟩ wEscKey 64 (wFit wSzEsc (by decide))]
    simp only [dbWord, show dbData wDb wSinkKey = wTokData wMintKey wSinkKey 0 1 from wDb0_data_sink,
      show dbData wDb wEscKey = wTokData wMintKey wAuth 100 1 from wDb0_data_esc,
      wTokData, wSparseReadU64, wSparseReadU32]
    decide
  · rw [hve, wL ⟨6, by decide⟩ wSinkKey, wL ⟨3, by decide⟩ wEscKey, hlamSink, hlamEsc]
    decide
  · intro x hx
    simp only [hve, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hser]
    rcases hx with rfl | rfl | rfl | rfl
    · exact wSetup.callerAccount ⟨3, by decide⟩
    · exact wSetup.callerAccount ⟨4, by decide⟩
    · exact wSetup.callerAccount ⟨6, by decide⟩
    · exact wSetup.callerAccount ⟨2, by decide⟩
  · rw [hve, wK ⟨3, by decide⟩ wEscKey, wK ⟨4, by decide⟩ wMintKey, wK ⟨6, by decide⟩ wSinkKey]
    decide
  · rw [wSz ⟨2, by decide⟩ wAuth]
    simp only [Chain.acctOrEmpty, wDb, wDb0, wAcct, wAuth, wMintKey, wQuoteKey, wSinkKey, wEscKey,
      wRcKey, wEpKey, wCfgKey, wk]
    decide
  · intro x hx
    simp only [hve, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hser]
    rcases hx with rfl | rfl
    · refine ⟨false, ?_⟩
      have h := wB.bundle_callerSlotPrivileges_at (i := ⟨3, by decide⟩)
        (wSetup.nonDup ⟨3, by decide⟩)
      change wB.sPre.callerSlotPrivileges (wPtr 3 + 72) = _ at h
      rw [h]
      have hk : wB.key ⟨3, by decide⟩ = wEscKey := rfl
      rw [hk]
      decide
    · refine ⟨false, ?_⟩
      have h := wB.bundle_callerSlotPrivileges_at (i := ⟨6, by decide⟩)
        (wSetup.nonDup ⟨6, by decide⟩)
      change wB.sPre.callerSlotPrivileges (wPtr 6 + 72) = _ at h
      rw [h]
      have hk : wB.key ⟨6, by decide⟩ = wSinkKey := rfl
      rw [hk]
      decide

end Percolator.Verify.TypedRewardSinkWitnessPre

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSinkWitnessPre."
