import Percolator.Verify.TypedRewardSinkReachable
import LeanSVM.Verify.ConstructiveChainAuto

/-!
Concrete account-database fixture and initial `CompleteRewardDbInv` proof for the Percolator #147
native wSOL sink (`burnMode = 1`) non-vacuity witness.
-/
namespace Percolator.Verify.TypedRewardSinkFixture

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace Percolator.Verify.TypedRewardAccountDbComplete

def wk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def wProg : Pubkey := wk 10
def wCfgKey : Pubkey := wk 1
def wEpKey : Pubkey := wk 2
def wEscKey : Pubkey := wk 4
def wMintKey : Pubkey := wk 5
def wSinkKey : Pubkey := wk 6
def wQuoteKey : Pubkey := wk 8
def wRcKey : Pubkey := wk 9
def wQuoteMintKey : Pubkey := wk 11
def wBidderKey : Pubkey := wk 12
def wBump : UInt8 := 254
def wAuth : Pubkey :=
  ⟨16839397861022227046, 1431982242848585962, 5111176291653626390, 12691960584889573172⟩

def wSparseBytes (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

theorem wSparseBytes_size (n : Nat) (cells : List (Nat × UInt8)) :
    (wSparseBytes n cells).size = n := by
  simp [wSparseBytes, ByteArray.size]

theorem byteArrayRead_wSparseBytes (n : Nat) (cells : List (Nat × UInt8)) (i : Nat) :
    byteArrayRead (wSparseBytes n cells) i = if i < n then (cells.lookup i).getD 0 else 0 := by
  unfold byteArrayRead wSparseBytes
  by_cases h : i < n
  · have hsz : i < (ByteArray.mk ((List.range n).map fun k => (cells.lookup k).getD 0).toArray).size := by
      simp [ByteArray.size, h]
    simp only [hsz, h, ↓reduceDIte, ↓reduceIte]
    change (((List.range n).map fun k => (cells.lookup k).getD 0).toArray)[i] = _
    simp
  · have hsz : ¬ i < (ByteArray.mk ((List.range n).map fun k => (cells.lookup k).getD 0).toArray).size := by
      simp [ByteArray.size, h]
    simp only [hsz, h, ↓reduceDIte, ↓reduceIte]

def wU32 (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]

def wU64 (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8),
   (off + 4, (v >>> 32).toUInt8), (off + 5, (v >>> 40).toUInt8),
   (off + 6, (v >>> 48).toUInt8), (off + 7, (v >>> 56).toUInt8)]

def wPk (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  wU64 off k.w0 ++ wU64 (off + 8) k.w1 ++ wU64 (off + 16) k.w2 ++ wU64 (off + 24) k.w3

def wCfgData : ByteArray :=
  wSparseBytes 400 (wU32 0 MAGIC_REWARD ++ [(4, wBump), (5, 1), (7, 9)] ++
    wPk 104 wQuoteMintKey ++ wPk 136 wQuoteKey ++ wPk 168 wMintKey ++
    wPk 200 wEscKey ++ wPk 232 splTokenProgId ++ wPk 264 wSinkKey ++
    wPk 296 wEpKey ++ wU64 344 1000000 ++ wU64 360 1000)

def wEpData : ByteArray :=
  wSparseBytes 112 (wU32 0 MAGIC_EPOCH ++ wPk 8 wCfgKey ++ wU64 40 1 ++
    wU64 48 1000 ++ wU64 56 100 ++ wU64 64 100 ++ wU64 88 1)

def wRcData : ByteArray :=
  wSparseBytes 120 (wU32 0 MAGIC_BID ++ wPk 8 wCfgKey ++ wPk 40 wEpKey ++
    wPk 72 wBidderKey ++ wU64 104 1 ++ wU64 112 100)

def wTokData (mint owner : Pubkey) (amt : UInt64) (native : UInt8) : ByteArray :=
  wSparseBytes 165 (wPk 0 mint ++ wPk 32 owner ++ wU64 64 amt ++ [(108, 1), (109, native)])

def wMintData : ByteArray :=
  wSparseBytes 82 [(44, 9), (45, 1)]

def wAcct (k : Pubkey) : Option ChainAcct :=
  if k = wCfgKey then some ⟨k, wProg, 0, wCfgData, false⟩
  else if k = wEpKey then some ⟨k, wProg, 0, wEpData, false⟩
  else if k = wRcKey then some ⟨k, wProg, 0, wRcData, false⟩
  else if k = wEscKey then some ⟨k, splTokenProgId, 2039380, wTokData wMintKey wAuth 100 1, false⟩
  else if k = wSinkKey then some ⟨k, splTokenProgId, 2039280, wTokData wMintKey wSinkKey 0 1, false⟩
  else if k = wQuoteKey then some ⟨k, splTokenProgId, 0, wTokData wQuoteMintKey wAuth 1000 0, false⟩
  else if k = wMintKey then some ⟨k, splTokenProgId, 0, wMintData, false⟩
  else none

def wDb0 : AccountDb :=
  { accts := wAcct
    slot := 0
    keysConsistent := by
      intro k a h
      unfold wAcct at h
      repeat' split at h
      all_goals cases h
      all_goals rfl }

def wDb : AccountDb := { wDb0 with slot := 1 }

def wLayout : RewardDbLayout :=
  { progId := wProg
    cfgKey := wCfgKey
    quoteVaultKey := wQuoteKey
    targetEscrowKey := wEscKey
    activeEpoch? := some wEpKey
    activeReceipts := [wRcKey]
    settledEpochs := [] }

def wTx : RewardDbTxn :=
  { metas := [⟨wCfgKey, true⟩, ⟨wEpKey, true⟩, ⟨wAuth, false⟩, ⟨wEscKey, true⟩,
      ⟨wMintKey, true⟩, ⟨splTokenProgId, false⟩, ⟨wSinkKey, true⟩,
      ⟨wQuoteKey, false⟩, ⟨wRcKey, false⟩]
    signers := []
    ix := ⟨#[3]⟩ }

theorem wSparseReadU32 (n : Nat) (cells : List (Nat × UInt8)) (off : Nat) :
    byteArrayReadU32 (wSparseBytes n cells) off =
      (if off < n then (cells.lookup off).getD 0 else 0).toUInt32 |||
      ((if off + 1 < n then (cells.lookup (off + 1)).getD 0 else 0).toUInt32 <<< 8) |||
      ((if off + 2 < n then (cells.lookup (off + 2)).getD 0 else 0).toUInt32 <<< 16) |||
      ((if off + 3 < n then (cells.lookup (off + 3)).getD 0 else 0).toUInt32 <<< 24) := by
  simp only [byteArrayReadU32, byteArrayRead_wSparseBytes]

theorem wSparseReadU64 (n : Nat) (cells : List (Nat × UInt8)) (off : Nat) :
    byteArrayReadU64 (wSparseBytes n cells) off =
      (byteArrayReadU32 (wSparseBytes n cells) off).toUInt64 |||
      ((byteArrayReadU32 (wSparseBytes n cells) (off + 4)).toUInt64 <<< 32) := rfl

theorem wDb0_data_cfg : dbData wDb0 wCfgKey = wCfgData := by
  simp [dbData, Chain.acctOrEmpty, wDb0, wAcct]

theorem wDb0_data_ep : dbData wDb0 wEpKey = wEpData := by
  simp [dbData, Chain.acctOrEmpty, wDb0, wAcct, wEpKey, wCfgKey, wk]

theorem wDb0_data_rc : dbData wDb0 wRcKey = wRcData := by
  simp [dbData, Chain.acctOrEmpty, wDb0, wAcct, wRcKey, wEpKey, wCfgKey, wk]

theorem wDb0_data_esc : dbData wDb0 wEscKey = wTokData wMintKey wAuth 100 1 := by
  simp [dbData, Chain.acctOrEmpty, wDb0, wAcct, wEscKey, wRcKey, wEpKey, wCfgKey, wk]

theorem wDb0_data_sink : dbData wDb0 wSinkKey = wTokData wMintKey wSinkKey 0 1 := by
  simp [dbData, Chain.acctOrEmpty, wDb0, wAcct, wSinkKey, wEscKey, wRcKey, wEpKey, wCfgKey, wk]

theorem wDb0_data_quote : dbData wDb0 wQuoteKey = wTokData wQuoteMintKey wAuth 1000 0 := by
  simp [dbData, Chain.acctOrEmpty, wDb0, wAcct, wQuoteKey, wSinkKey, wEscKey, wRcKey, wEpKey, wCfgKey, wk]

theorem wDb0_data_mint : dbData wDb0 wMintKey = wMintData := by
  simp [dbData, Chain.acctOrEmpty, wDb0, wAcct, wMintKey, wQuoteKey, wSinkKey, wEscKey, wRcKey,
    wEpKey, wCfgKey, wk]

private theorem wDb0_owner_prog {k : Pubkey} (h : dbOwner wDb0 k = wProg) :
    k = wCfgKey ∨ k = wEpKey ∨ k = wRcKey := by
  by_cases h1 : k = wCfgKey
  · exact Or.inl h1
  · by_cases h2 : k = wEpKey
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : k = wRcKey
      · exact Or.inr (Or.inr h3)
      · exfalso
        have hne : dbOwner wDb0 k ≠ wProg := by
          unfold dbOwner Chain.acctOrEmpty wDb0 wAcct
          simp only [h1, h2, h3, ↓reduceIte]
          split
          · rename_i a ha
            repeat' split at ha
            all_goals cases ha
            all_goals dsimp only
            all_goals decide
          · dsimp only
            decide
        exact hne h

private theorem wBound_eq_rc {rc ep : Pubkey} {epId : UInt64}
    (hb : RewardReceiptBound wLayout wDb0 rc ep epId) : rc = wRcKey ∧ ep = wEpKey := by
  rcases wDb0_owner_prog hb.1 with rfl | rfl | rfl
  · exfalso
    have : (dbWord wDb0 wCfgKey BidOff.magic).toUInt32 ≠ MAGIC_BID := by
      simp only [dbWord, wDb0_data_cfg, wCfgData, wSparseReadU64, wSparseReadU32]
      decide
    exact this hb.2.1
  · exfalso
    have : (dbWord wDb0 wEpKey BidOff.magic).toUInt32 ≠ MAGIC_BID := by
      simp only [dbWord, wDb0_data_ep, wEpData, wSparseReadU64, wSparseReadU32]
      decide
    exact this hb.2.1
  · have h40 : dbPubkey wDb0 wRcKey BidOff.epochAcc = wEpKey := by
      simp only [dbPubkey, dbWord, wDb0_data_rc, wRcData, wSparseReadU64, wSparseReadU32]
      decide
    exact ⟨rfl, hb.2.2.2.1.symm.trans h40⟩

theorem wPda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH wCfgKey wBump)
    (pubkeyToBytes wProg) = pubkeyToBytes wAuth := by
  decide +kernel

theorem wOffCurve : ConcreteIsOffCurvePda wAuth := by
  change ed25519IsOffCurve wAuth = true
  decide +kernel

theorem wInv0 : CompleteRewardDbInv wAuth wLayout wDb0 := by
  have hCfgB : dbByte wDb0 wCfgKey RewOff.pdaBump = wBump := by
    simp only [dbByte, wDb0_data_cfg, wCfgData, byteArrayRead_wSparseBytes]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, (fun h => by cases h), (fun _ h => by cases h), Nat.zero_le _,
      by decide, by decide, (fun h => by cases h), ?_⟩
    · simp only [wLayout, dbWord, wDb0_data_cfg, wDb0_data_quote, wCfgData, wTokData,
        wSparseReadU64, wSparseReadU32]
      decide
    · intro ep h
      cases Option.some.inj h
      simp only [wLayout, dbWord, wDb0_data_ep, wDb0_data_esc, wEpData, wTokData,
        wSparseReadU64, wSparseReadU32]
      decide
    · intro ep h
      cases Option.some.inj h
      simp only [dbByte, wDb0_data_ep, wEpData, byteArrayRead_wSparseBytes]
      decide
    · intro ep h
      cases Option.some.inj h
      simp only [wLayout, dbEpoch, List.map_cons, List.map_nil, dbWord, wDb0_data_ep,
        wDb0_data_cfg, wDb0_data_rc, wEpData, wCfgData, wRcData, wSparseReadU64, wSparseReadU32]
      decide
    · refine ⟨by decide, by decide, ?_, ?_, Or.inl ?_, ?_, (fun _ h => by cases h), ?_, ?_, ?_⟩
      · simp [dbOwner, Chain.acctOrEmpty, wDb0, wAcct, wLayout]
      · simp [dbOwner, Chain.acctOrEmpty, wDb0, wAcct, wLayout, wQuoteKey, wSinkKey,
          wEscKey, wRcKey, wEpKey, wCfgKey, wk]
      · simp [dbOwner, Chain.acctOrEmpty, wDb0, wAcct, wLayout, wEscKey, wRcKey, wEpKey, wCfgKey, wk]
      · intro ep h
        cases Option.some.inj h
        simp [dbOwner, Chain.acctOrEmpty, wDb0, wAcct, wLayout, wEpKey, wCfgKey, wk]
      · intro rc hrc
        simp only [RewardDbLayout.receipts, wLayout, List.flatMap_nil, List.append_nil,
          List.mem_singleton] at hrc
        subst hrc
        simp [dbOwner, Chain.acctOrEmpty, wDb0, wAcct, wLayout, wRcKey, wEpKey, wCfgKey, wk]
      · simp only [wLayout, dbPubkey, dbWord, wDb0_data_cfg, wCfgData, wSparseReadU64, wSparseReadU32]
        decide
      · simp only [wLayout, dbPubkey, dbWord, wDb0_data_cfg, wCfgData, wSparseReadU64, wSparseReadU32]
        decide
  · refine ⟨?_, ?_, (fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
    · intro ep h rc
      cases Option.some.inj h
      refine ⟨fun hmem => ?_, fun hb => List.mem_singleton.mpr (wBound_eq_rc hb).1⟩
      have hrc := List.mem_singleton.mp hmem
      subst hrc
      refine ⟨by simp [dbOwner, Chain.acctOrEmpty, wDb0, wAcct, wLayout, wRcKey, wEpKey, wCfgKey, wk],
        ?_, ?_, ?_, ?_⟩
      all_goals simp only [wLayout, dbPubkey, dbWord, wDb0_data_rc, wDb0_data_ep, wRcData, wEpData,
        wSparseReadU64, wSparseReadU32]
      all_goals decide
    · intro ep h rc _ hb
      cases Option.some.inj h
      exact List.mem_singleton.mpr (wBound_eq_rc hb).1
    · intro ep hne _ _ _ hb
      exact hne (congrArg some (wBound_eq_rc hb).2.symm)
  · refine ⟨?_, ?_, (fun _ h => by cases h), by decide⟩
    · simp only [wLayout, dbWord, wDb0_data_cfg, wCfgData, wSparseReadU64, wSparseReadU32]
      decide
    · intro ep h
      cases Option.some.inj h
      refine ⟨by simp [dbOwner, Chain.acctOrEmpty, wDb0, wAcct, wLayout, wEpKey, wCfgKey, wk],
        ?_, ?_, ?_, by decide, ?_⟩
      all_goals simp only [wLayout, dbByte, dbPubkey, dbWord, wDb0_data_ep, wDb0_data_cfg,
        wEpData, wCfgData, wSparseReadU64, wSparseReadU32, byteArrayRead_wSparseBytes]
      all_goals decide
  · have hOwn : dbOwner wDb0 wEscKey = splTokenProgId := by
      simp [dbOwner, Chain.acctOrEmpty, wDb0, wAcct, wEscKey, wRcKey, wEpKey, wCfgKey, wk]
    refine ⟨by simpa only [wLayout, hCfgB] using wPda, wOffCurve, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by decide, ?_, ?_, ?_⟩
    all_goals simp only [wLayout, hOwn, dbByte, dbPubkey, dbWord, wDb0_data_quote, wDb0_data_esc,
      wDb0_data_cfg, wTokData, wCfgData, wSparseReadU64, wSparseReadU32, byteArrayRead_wSparseBytes]
    all_goals decide

theorem wTrace : CompleteRewardDbTrace wAuth wLayout wDb0 wLayout wDb :=
  (CompleteRewardDbTrace.refl wLayout wDb0).step (.slot wLayout wDb0 1 (by decide))

theorem wSetup : LocalTxSetup wDb wTx.metas wTx.signers wTx.ix wProg := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  dsimp only [wDb, wDb0, wAcct] at ha
  repeat' split at ha
  all_goals cases ha
  all_goals simp only [wCfgData, wEpData, wRcData, wTokData, wMintData, wSparseBytes_size,
    MAX_PERMITTED_DATA_LENGTH]
  all_goals decide

end Percolator.Verify.TypedRewardSinkFixture

#print axioms Percolator.Verify.TypedRewardSinkFixture.wInv0
#print axioms Percolator.Verify.TypedRewardSinkFixture.wTrace
#print axioms Percolator.Verify.TypedRewardSinkFixture.wSetup
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSinkFixture."
