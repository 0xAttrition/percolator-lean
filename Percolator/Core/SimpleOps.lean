import Percolator.Program
import Percolator.TypedAccounts
import LeanSVM.Verify.TypedArrayExt
import LeanSVM.Verify.TypedTrail

namespace Percolator.Core.SimpleOps

open LeanSVM LeanSVM.Math
open LeanSVM.CPI (systemTransfer systemAllocateSigned systemAssignSigned tokenInitializeAccount3)
open LeanSVM.Verify (checkOwned checkOwnedMagic checkUninitErr isNonDupAcc zeroWordsRun)
open Percolator.Program (checkFundingCfg checkSysProg checkTokenProg pubkeyIsZero)
open Percolator.TypedAccounts

@[inline] private def checkFreshAccount (acc : AccountView) (progId : Ptr)
    (size : UInt64) : SolanaM Unit := do
  AccountView.requireWritable acc
  checkOwned acc progId size
  checkUninitErr acc

/-- Initialize the DEX and create its SPL Token vault (op 0). -/
def handleInitDex (input : Ptr) : SolanaM UInt64 := do
  let (dex, admin, mint, vaultPda, tokProg, sysProg, ix, progId) ← Lifecycle.InitDexAccs.unpack input
  SolanaM.require (ix.len >= 12) Err.invalidInstructionData
  AccountView.requireSigner admin
  AccountView.requireWritable vaultPda
  SolanaM.require (!(← AccountView.isSigner vaultPda)) PErr.invalidParams
  checkFreshAccount dex progId Dex.size
  checkTokenProg tokProg
  checkSysProg sysProg
  let vaultBump    ← loadU8  ix.ptr 1
  let decimals     ← loadU8  ix.ptr 2
  let allowFreeze  ← loadU8  ix.ptr 3
  let rentLamports ← loadU64 ix.ptr 4
  SolanaM.require (allowFreeze <= 1 && rentLamports >= 2_039_280) PErr.invalidParams

  -- Validate SPL `quoteMint`: owned by canonical Token Program, exact 82B initialized Mint,
  -- matching `decimals` (byte 44), and by default (`allowFreeze == 0`) require
  -- `freeze_authority == COption::None` (bytes 46..50 == 0). Opt-in `allowFreeze == 1` enables
  -- blessed issuer base mints (e.g. mainnet USDC/USDT) while recording the choice immutably on `Dex`.
  requireKeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokProg) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mint) == 82) Err.invalidAccountData
  let mintData := AccountView.dataPtr mint
  SolanaM.require ((← SplMintHeader.get_isInitialized mintData) == 1) Err.uninitializedAccount
  SolanaM.require ((← SplMintHeader.get_decimals mintData) == decimals) PErr.invalidParams
  if allowFreeze == 0 then
    SolanaM.require ((← SplMintHeader.get_freezeAuthOpt mintData) == 0) PErr.invalidParams

  -- Create & initialize the `DexVault` PDA token account on-chain (works on real clusters &
  -- immune to 1-lamport pre-funding griefing; runtime enforces PDA seeds ["dvlt", dex, bump]!).
  let curLam ← AccountView.lamports vaultPda
  if curLam < rentLamports then
    systemTransfer sysProg admin vaultPda (rentLamports - curLam)
  systemAllocateSigned sysProg vaultPda 165 TAG_DEX_VAULT (AccountView.keyPtr dex) vaultBump
  systemAssignSigned   sysProg vaultPda (AccountView.keyPtr tokProg) TAG_DEX_VAULT (AccountView.keyPtr dex) vaultBump
  tokenInitializeAccount3 tokProg vaultPda mint (AccountView.keyPtr vaultPda)

  let dData := AccountView.dataPtr dex
  zeroWordsRun dData (Dex.size >>> 3)
  Dex.set_magic dData MAGIC_DEX
  Dex.set_vaultBump dData vaultBump
  Dex.set_decimals dData decimals
  Dex.set_allowFreeze dData allowFreeze
  Dex.copy_quoteMint dData (AccountView.keyPtr mint)
  Dex.copy_vaultPda dData (AccountView.keyPtr vaultPda)
  Dex.set_nextMarketId dData 1
  return 0

/-- Create an isolated market and set its immutable risk parameters (op 2). -/
def handleCreateMarket (input : Ptr) : SolanaM UInt64 := do
  let (dex, mkt, mint, oracleAuth, ix, progId) ← Lifecycle.CreateMarketAccs.unpack input
  SolanaM.require (ix.len >= 81) Err.invalidInstructionData
  AccountView.requireWritable dex
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkFreshAccount mkt progId Market.size

  let dData := AccountView.dataPtr dex
  Dex.require_quoteMint dData (AccountView.keyPtr mint) PErr.mintMismatch

  let initPrice    ← loadU64 ix.ptr 1
  let imBps        ← loadU64 ix.ptr 9
  let mmBps        ← loadU64 ix.ptr 17
  let liqFeeBps    ← loadU64 ix.ptr 25
  let tradeFeeBps  ← loadU64 ix.ptr 33
  let maxMoveBps   ← loadU64 ix.ptr 41
  let maxOi        ← loadU64 ix.ptr 49
  let maxStaleness ← loadU64 ix.ptr 65
  let minMm        ← loadU64 ix.ptr 73
  let fundingCfg   ← if ix.len >= 121 then loadU64 ix.ptr 113 else pure 0
  let maxFrontBps  ← if ix.len >= 123 then loadU16 ix.ptr 121 else pure 0

  SolanaM.require (minMm > 0) PErr.invalidParams
  SolanaM.require (maxFrontBps.toUInt64 <= BPS_DEN) PErr.invalidParams
  if tradeFeeBps > 0 then
    SolanaM.require (ix.len >= 113) PErr.invalidParams
    SolanaM.require (!(← pubkeyIsZero (ix.ptr + 81))) PErr.invalidParams
  SolanaM.require (initPrice > 0 && initPrice <= MAX_PRICE) PErr.invalidParams
  SolanaM.require (maxStaleness >= 1 && maxStaleness <= MAX_STALENESS) PErr.invalidParams
  SolanaM.require (mmBps > 0 && mmBps < imBps && imBps <= BPS_DEN) PErr.invalidParams
  -- Gap #1 + #7 Fix (Solana K+1 = 5-slot triggering + 4-slot leader window + liqFee at p5!):
  -- `k5MoveBps = 5*m + ceil(12*m^2 / 10000)` strictly bounds `((10000+m)^5 - 10000^5) / 10000^4`
  -- for all `m <= 1500`, `liqAtP5 = liqFeeBps + ceil(liqFeeBps * k5MoveBps / 10000)` bounds
  -- `liqFee` computed at post-jump `p5`, AND Gap B (`mmBps + maxMoveBps <= imBps`) blocks same-slot sandwich!
  SolanaM.require (liqFeeBps <= mmBps && maxMoveBps <= 1500) PErr.invalidParams
  let k5MoveBps := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
  let liqAtP5   := liqFeeBps + (liqFeeBps * k5MoveBps + 9999) / 10000
  SolanaM.require ((← checkedAdd64 k5MoveBps liqAtP5) <= mmBps &&
                   (← checkedAdd64 mmBps maxMoveBps) <= imBps) PErr.invalidParams
  SolanaM.require (tradeFeeBps <= 1000 && maxOi > 0 && maxOi <= MAX_OI) PErr.invalidParams
  checkFundingCfg fundingCfg
  let initNot ← mulDiv64Ceil maxOi initPrice POS_SCALE
  SolanaM.require (initNot <= MAX_MKT_NOTIONAL) PErr.invalidParams

  let mid ← Dex.get_nextMarketId dData
  Dex.set_nextMarketId dData (← checkedAdd64 mid 1)

  let mData := AccountView.dataPtr mkt
  zeroWordsRun mData (Market.size >>> 3)
  Market.set_magic mData MAGIC_MARKET
  Market.set_status mData STATUS_ACTIVE
  Market.set_maxFrontBps mData maxFrontBps
  Market.set_marketId mData mid
  Market.copy_dex mData (AccountView.keyPtr dex)
  Market.copy_oracleAuth mData (AccountView.keyPtr oracleAuth)
  Market.set_markPrice mData initPrice
  Market.set_lastOracleSlot mData (← Program.getClockSlot)
  Market.set_maxStaleness mData maxStaleness
  Market.set_imBps mData imBps
  Market.set_mmBps mData mmBps
  Market.set_liqFeeBps mData liqFeeBps
  Market.set_tradeFeeBps mData tradeFeeBps
  Market.set_maxMoveBps mData maxMoveBps
  Market.set_maxOi mData maxOi
  Market.set_adlLong mData ADL_ONE
  Market.set_adlShort mData ADL_ONE
  Market.set_kLong mData K_ZERO
  Market.set_kShort mData K_ZERO
  Market.set_minMm mData minMm
  if ix.len >= 113 then
    Market.copy_rewardRecipient mData (ix.ptr + 81)
  Market.set_fundingCfg mData fundingCfg
  if ix.len >= 155 then
    Market.copy_insuranceAuth mData (ix.ptr + 123)
  if ix.len >= 187 then
    Market.copy_bufferAuth mData (ix.ptr + 155)
  return 0

private def applySidePay (mData : Ptr) (winLong : Bool) (delta : UInt64) : SolanaM Unit := do
  if delta == 0 then return ()
  let adlW ← if winLong then Market.get_adlLong mData else Market.get_adlShort mData
  let oiL ← if winLong then Market.get_oiShort mData else Market.get_oiLong mData
  let rL ← if winLong then Market.get_rawBasisShort mData else Market.get_rawBasisLong mData
  let deltaK ← checkedMul64 delta K_SCALE
  let gain ← mulDiv64 adlW deltaK ADL_ONE
  if winLong then
    let _ ← Market.add_kLong mData gain
  else
    let _ ← Market.add_kShort mData gain
  let loss ← if rL == 0 then pure deltaK else mulDiv64Ceil oiL deltaK rL
  if winLong then
    let _ ← Market.sub_kShort mData loss
  else
    let _ ← Market.sub_kLong mData loss

/-- Apply a price and funding update from the market oracle (op 4). -/
def handleUpdateOracle (input : Ptr) : SolanaM UInt64 := do
  let (mkt, oracleAuth, ix, progId) ← Lifecycle.UpdateOracleAccs.unpack input
  SolanaM.require (ix.len >= 18) Err.invalidInstructionData
  AccountView.requireSigner oracleAuth
  AccountView.requireWritable mkt
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← Market.get_status mData) == STATUS_ACTIVE) PErr.invalidStatus
  Market.require_oracleAuth mData (AccountView.keyPtr oracleAuth) PErr.unauthorized

  -- Per-slot rate limit: strictly 1 oracle step per slot (enforces `oracle_clamp_zero_bad_debt`!)
  let curSlot ← Program.getClockSlot
  let lastSlot ← Market.get_lastOracleSlot mData
  SolanaM.require (curSlot > lastSlot) PErr.oracleSameSlot

  let newPrice ← loadU64 ix.ptr 1
  let fundSign ← loadU8  ix.ptr 9
  let fundE6   ← loadU64 ix.ptr 10
  SolanaM.require (newPrice > 0 && newPrice <= MAX_PRICE) PErr.invalidParams

  let oldPrice ← Market.get_markPrice mData
  let diff := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
  let oiL ← Market.get_oiLong mData
  let oiS ← Market.get_oiShort mData
  let rL  ← Market.get_rawBasisLong mData
  let rS  ← Market.get_rawBasisShort mData
  let isEmpty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
  if isEmpty then
    -- Empty market fast-snap: once all positions have closed out (`OI == 0 ∧ rawBasis == 0`),
    -- snap `markPrice` directly to live spot in 1 slot (requiring `fundSign == 0 && fundE6 == 0`).
    SolanaM.require (fundSign == 0 && fundE6 == 0) PErr.oracleClamp
  else
    let rawMaxMove ← Market.get_maxMoveBps mData
    let effMaxMove :=
      if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
    let maxAllowed ← mulDiv64 oldPrice effMaxMove BPS_DEN
    SolanaM.require (diff <= maxAllowed) PErr.oracleClamp

    let fundingCfg ← Market.get_fundingCfg mData
    if fundingCfg == 0 then
      SolanaM.require (fundSign == 0 && fundE6 == 0) PErr.oracleClamp
    else
      let maxFundE6 := ((fundingCfg >>> 32) &&& 0xFFFF) * 100
      let remBudget := maxAllowed - diff
      let dt := curSlot - lastSlot
      let dtCap := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
      let maxFundDelta ←
        if dtCap == 0 || remBudget == 0 then pure 0
        else mulDiv64 oldPrice (maxFundE6 * dtCap) (POS_SCALE * SLOTS_PER_8H)
      let fundCap := if maxFundDelta < remBudget then maxFundDelta else remBudget
      SolanaM.require (fundSign <= 1 && fundE6 <= fundCap) PErr.oracleClamp

  let maxOiCur := if oiL > oiS then oiL else oiS
  if maxOiCur > 0 then
    let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
    SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
  if newPrice > oldPrice then
    applySidePay mData true diff
  else if oldPrice > newPrice then
    applySidePay mData false diff
  if fundE6 > 0 then
    applySidePay mData (fundSign != 0) fundE6

  Market.set_markPrice mData newPrice
  Market.set_lastOracleSlot mData curSlot
  return 0

/-- Initialize a portfolio with all leg slots empty (op 5). -/
def handleInitPortfolio (input : Ptr) : SolanaM UInt64 := do
  let (dex, pfl, owner, _, progId) ← Lifecycle.InitPortfolioAccs.unpack input
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkFreshAccount pfl progId PflOff.size
  let fData := AccountView.dataPtr pfl
  zeroWordsRun fData (PflOff.size >>> 3)
  PortfolioHeader.set_magic fData MAGIC_PORTFOLIO
  PortfolioHeader.copy_dex fData (AccountView.keyPtr dex)
  PortfolioHeader.copy_owner fData (AccountView.keyPtr owner)
  return 0

/-- Start a permissionless wind-down when the market oracle is stale (op 14). -/
def handleStartWindDown (input : Ptr) : SolanaM UInt64 := do
  let (mkt, _, _) ← StartWindDownAccs.unpack input
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← Market.get_status mData) == STATUS_ACTIVE) PErr.invalidStatus

  -- 100% permissionless stale-oracle wind-down (ZERO marketAdmin early-winddown bypass!):
  let curSlot  ← Program.getClockSlot
  let lastSlot ← Market.get_lastOracleSlot mData
  let maxStale ← Market.get_maxStaleness mData
  let age := if curSlot >= lastSlot then curSlot - lastSlot else 0
  SolanaM.require (age > maxStale) PErr.oracleNotStale

  Market.set_status mData STATUS_WINDDOWN
  return 0

private def sweepResolvedDust (dData mData : Ptr) : SolanaM Unit := do
  if (← Market.get_totalPosPnl mData) == 0 then
    let hasInsAuth := !(← pubkeyIsZero (Market.ptr_insuranceAuth mData))
    let hasRewRec  := !(← pubkeyIsZero (Market.ptr_rewardRecipient mData))
    let dust ← Market.get_realizedPool mData
    if dust > 0 then
      Market.set_realizedPool mData 0
      let _ ← Dex.sub_totalResidual dData dust
      if hasInsAuth then
        let _ ← Market.add_insurance mData dust
        let _ ← Dex.add_totalInsurance dData dust
      else if hasRewRec then
        let _ ← Market.add_rewardAccrued mData dust
        let _ ← Dex.add_totalRewards dData dust
      else
        let _ ← Market.add_insurance mData dust
        let _ ← Dex.add_totalInsurance dData dust
    if (← Market.get_status mData) == STATUS_RESOLVED then
      Market.set_insFronted mData 0
      if !hasInsAuth && hasRewRec then
        let orphanIns ← Market.get_insurance mData
        if orphanIns > 0 then
          Market.set_insurance mData 0
          let _ ← Dex.sub_totalInsurance dData orphanIns
          let _ ← Market.add_rewardAccrued mData orphanIns
          let _ ← Dex.add_totalRewards dData orphanIns
      let hasBufAuth := !(← pubkeyIsZero (Market.ptr_bufferAuth mData))
      if !hasBufAuth then
        let orphanBuf ← Market.get_buffer mData
        if orphanBuf > 0 then
          if hasRewRec then
            Market.set_buffer mData 0
            let _ ← Dex.sub_totalBuffer dData orphanBuf
            let _ ← Market.add_rewardAccrued mData orphanBuf
            let _ ← Dex.add_totalRewards dData orphanBuf
          else if hasInsAuth then
            Market.set_buffer mData 0
            let _ ← Dex.sub_totalBuffer dData orphanBuf
            let _ ← Market.add_insurance mData orphanBuf
            let _ ← Dex.add_totalInsurance dData orphanBuf

/-- Resolve a wind-down market once all open interest and active legs are cleared (op 16). -/
def handleResolveMarket (input : Ptr) : SolanaM UInt64 := do
  let (dex, mkt, _, progId) ← Lifecycle.ResolveMarketAccs.unpack input
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  Market.require_dex mData (AccountView.keyPtr dex) PErr.dexMismatch
  SolanaM.require ((← Market.get_status mData) == STATUS_WINDDOWN) PErr.invalidStatus
  SolanaM.require ((← Market.get_oiLong mData) == 0 && (← Market.get_oiShort mData) == 0 &&
                   (← Market.get_rawBasisLong mData) == 0 && (← Market.get_rawBasisShort mData) == 0 &&
                   (← Market.get_activeLegs mData) == 0) PErr.nonzeroOi

  let rPool  ← Market.get_realizedPool mData
  let totPnl ← Market.get_totalPosPnl mData
  let resNum := if rPool < totPnl then rPool else totPnl
  Market.set_resolvedNum mData resNum
  Market.set_resolvedDen mData totPnl
  Market.set_status mData STATUS_RESOLVED
  Market.set_insFronted mData 0
  sweepResolvedDust dData mData
  return 0

private def checkAllLegsFlatLoop (pflData idx : UInt64) : SolanaM Unit := do
  if h : idx >= MAX_LEGS then
    return ()
  else
    let lp := pflData + PortfolioHeader.size + idx * Leg.size
    SolanaM.require ((← Leg.get_active lp) == 0 &&
                     (← Leg.get_side lp) == SIDE_FLAT) PErr.nonzeroState
    checkAllLegsFlatLoop pflData (idx + 1)
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := by
    have : ¬ (idx >= MAX_LEGS) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-- Tombstone an empty portfolio or drained resolved market and reclaim its rent (op 19). -/
def handleCloseAccount (input : Ptr) : SolanaM UInt64 := do
  let (acc, authority, dest, _, progId) ← Lifecycle.CloseAccountAccs.unpack input
  AccountView.requireWritable acc
  AccountView.requireWritable dest
  requireKeyNe (AccountView.keyPtr acc) (AccountView.keyPtr dest) PErr.aliasedAccounts
  requireKeyEq (AccountView.ownerPtr acc) progId Err.illegalOwner
  let dlen ← AccountView.dataLen acc
  let data := AccountView.dataPtr acc
  let magic ← PortfolioHeader.get_magic data
  let closeWords ←
    if magic == MAGIC_PORTFOLIO then do
      SolanaM.require (dlen == PflOff.size) Err.invalidAccountData
      PortfolioHeader.require_owner data (AccountView.keyPtr authority) PErr.ownerMismatch
      SolanaM.require ((← PortfolioHeader.get_capital data) == 0 && (← PortfolioHeader.get_totalLockedMm data) == 0 &&
                       (← PortfolioHeader.get_totalMm data) == 0 && (← PortfolioHeader.get_totalIm data) == 0) PErr.nonzeroState
      checkAllLegsFlatLoop data 0
      pure (PflOff.size >>> 3)
    else if magic == MAGIC_MARKET then do
      SolanaM.require (dlen == Market.size) Err.invalidAccountData
      SolanaM.require ((← Market.get_status data) == STATUS_RESOLVED) PErr.invalidStatus
      SolanaM.require ((← Market.get_oiLong data) == 0 && (← Market.get_oiShort data) == 0 &&
                       (← Market.get_rawBasisLong data) == 0 && (← Market.get_rawBasisShort data) == 0 &&
                       (← Market.get_insurance data) == 0 && (← Market.get_insFronted data) == 0 &&
                       (← Market.get_buffer data) == 0 &&
                       (← Market.get_realizedPool data) == 0 && (← Market.get_rewardAccrued data) == 0 &&
                       (← Market.get_activeLegs data) == 0 && (← Market.get_totalPosPnl data) == 0) PErr.nonzeroState
      pure (Market.size >>> 3)
    else
      SolanaM.fail PErr.invalidMagic

  zeroWordsRun data closeWords
  PortfolioHeader.set_magic data MAGIC_CLOSED
  let accLam  ← AccountView.lamports acc
  let destLam ← AccountView.lamports dest
  AccountView.setLamports dest (← checkedAdd64 destLam accLam)
  AccountView.setLamports acc 0
  return 0

/-- Bind or clear the portfolio matcher context (op 22). -/
def handleSetPortfolioMatcher (input : Ptr) : SolanaM UInt64 := do
  let (pfl, owner, _, progId) ← Lifecycle.SetPortfolioMatcherBaseAccs.unpack input
  AccountView.requireWritable pfl
  checkOwnedMagic pfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  let fData := AccountView.dataPtr pfl
  PortfolioHeader.require_owner fData (AccountView.keyPtr owner) PErr.ownerMismatch
  if (← Input.numAccounts input) >= 3 then
    let matcherCtx ← AccountView.nextCursor owner
    SolanaM.require (← isNonDupAcc matcherCtx) PErr.aliasedAccounts
    PortfolioHeader.copy_matcherCtx fData (AccountView.keyPtr matcherCtx)
  else
    zeroWordsRun (PortfolioHeader.ptr_matcherCtx fData) 4
  return 0

end Percolator.Core.SimpleOps
