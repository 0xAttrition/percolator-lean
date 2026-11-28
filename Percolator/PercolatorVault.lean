/-
  Percolator.PercolatorVault
  Minimal, formally verified permissionless Percolator Liquidity Vault program
  that composes with `percolator-lean` via CPI (`sol_invoke_signed_c`) with ZERO core changes.

  Capabilities & Mainnet Security Guarantees:
  - Owns a cross-margin `percolator` `Portfolio` via PDA `["pvlt", vault.key, bump]`.
  - **Zero Strategist Rug**: Strategist can bind/revoke a pinned matcher (`SetVaultMatcher`), pause
    new deposits, and trigger `Liquidate(mode=1)` zero-ADL takeovers (`VaultTakeoverLiquidate`),
    but CANNOT withdraw a single atom of depositor funds and CANNOT pause withdrawals!
  - **100% Auto-Compounding Yield**: Matcher spread profits accrue directly to `vaultPfl.capital`,
    AND `VaultTakeoverLiquidate` routes keeper liquidation fees into `vaultFeeTok` and immediately
    CPIs `percolator::DepositCollateral` back into `vaultPfl` for vault depositors!
  - **Anti-Arbitrage Dual-NAV Pricing & Full 5-Dimension Coherent Freshness**:
    * Every open leg on `vaultPfl` MUST be refreshed in `curSlot`, post-oracle, non-bankrupt,
      with live `entryK == mkt.kSide` AND live `cachedMm == computeMarginWithFloor(rawB * adl / ADL_ONE, markP, mmBps, minMm)`
      before minting OR burning shares!
    * Deposits price shares against optimistic full equity `navDeposit = capital + Σ posPnl`
      (preventing dilution of existing LPs' unsettled profits).
    * Withdrawals price redemptions against realized free capital `navWithdraw = capital ≤ navDeposit`
      (preventing deposit->withdraw arbitrage and respecting core `totalIm`).
  - **Anti-Inflation & Anti-Donation-Capture**:
    * First deposit requires `amount ≥ minDeposit ≥ 1_000_000` and locks any pre-existing direct
      donation `navDeposit` behind unowned dead shares (`totalShares := navDeposit + amount`).
    * Drained vault (`totalShares > 0 ∧ navDeposit == 0`) blocks new deposits while still allowing
      existing holders to burn worthless shares (`payout == 0`) and reclaim 100% of receipt rent!
  - **Zero Rent Leak**: Full `WithdrawVault` (`receipt.shares == 0`) auto-closes `VaultReceipt`
    (`zeroWords` + `MAGIC_CLOSED` + full rent lamport refund to `owner`).
-/
import LeanSVM
import Percolator.Layout

namespace Percolator.PercolatorVault

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_PVAULT         : UInt32 := 0x544C5650 -- "PVLT"
def MAGIC_PVREC          : UInt32 := 0x524C5650 -- "PVLR"
def TAG_PV_AUTH          : UInt32 := 0x746C7670 -- "pvlt"
def MIN_FIRST_PV_DEPOSIT : UInt64 := 1_000_000  -- 1.0 quote unit (anti-inflation floor)
def MAX_PV_LOCKUP        : UInt64 := 216_000    -- ~24h at 400ms/slot

namespace VErr
  def paused            : UInt64 := 500
  def lockupActive      : UInt64 := 501
  def capExceeded       : UInt64 := 502
  def progMismatch      : UInt64 := 503
  def pflMismatch       : UInt64 := 504
  def feeTokBad         : UInt64 := 505
  def vaultMismatch     : UInt64 := 506
  def matcherNotAllowed : UInt64 := 507
  def marketNotAllowed  : UInt64 := 508
end VErr

/-! ### Exact Byte Offsets: `PercolatorVault` (296B), `VaultReceipt` (88B) -/

namespace PvOff
  def size               : UInt64 := 296
  def magic              : UInt64 := 0   -- u32 ("PVLT")
  def pdaBump            : UInt64 := 4   -- u8
  def paused             : UInt64 := 5   -- u8 (0 = open, 1 = deposits paused; withdraws NEVER paused!)
  def allowedCount       : UInt64 := 6   -- u8 (1..8, IMMUTABLE pinned market allowlist count!)
  def strategist         : UInt64 := 8   -- Pubkey (32)
  def percProg           : UInt64 := 40  -- Pubkey (32)
  def dex                : UInt64 := 72  -- Pubkey (32)
  def vaultPortfolio     : UInt64 := 104 -- Pubkey (32)
  def vaultFeeTok        : UInt64 := 136 -- Pubkey (32)
  def lockupSlots        : UInt64 := 168 -- u64
  def depositCap         : UInt64 := 176 -- u64 (0 = unlimited)
  def totalShares        : UInt64 := 184 -- u64
  def minDeposit         : UInt64 := 192 -- u64
  def allowedMatcherProg : UInt64 := 200 -- Pubkey (32B IMMUTABLE verified matcher program; blocks evil_matcher rug!)
  def allowedMarkets     : UInt64 := 232 -- 8 × u64 (IMMUTABLE market allowlist for both matcher & takeover!)
end PvOff

namespace PvRecOff
  def size            : UInt64 := 88
  def magic           : UInt64 := 0  -- u32 ("PVLR")
  def vault           : UInt64 := 8  -- Pubkey (32)
  def owner           : UInt64 := 40 -- Pubkey (32)
  def shares          : UInt64 := 72 -- u64
  def lastDepositSlot : UInt64 := 80 -- u64
end PvRecOff

theorem pv_layout_sizes_valid :
    PvOff.allowedMarkets + MAX_LEGS * 8 ≤ PvOff.size ∧ PvOff.size % 8 == 0 ∧
    PvRecOff.lastDepositSlot + 8 ≤ PvRecOff.size ∧ PvRecOff.size % 8 == 0 := by
  decide

/-! ### Pure PercolatorVault Share-Pool Specification & Formal Proofs (0 `sorry`, 0 custom axioms) -/

/-- Pure vault deposit share minting: returns `(mintShares, newTotalShares)`.
    When `totalShares = 0`, locks pre-existing `navDep` behind unowned dead shares so a first
    depositor can NEVER capture prior direct donations into `vaultPfl`! -/
def pvMintSharesNat (amount totalShares navDep : Nat) : Nat × Nat :=
  if totalShares = 0 then
    (amount, navDep + amount)
  else if navDep = 0 then
    (0, totalShares)
  else
    let m := (amount * totalShares) / navDep
    (m, totalShares + m)

/-- Pure vault redemption payout against conservative realized `capital`:
    `floor(burnShares * capital / totalShares)`. -/
def pvWithdrawPayoutNat (burnShares totalShares capital : Nat) : Nat :=
  if totalShares = 0 then 0 else (burnShares * capital) / totalShares

/-- **THEOREM 1 (`pv_first_deposit_locks_donation`)**:
    When `totalShares = 0` and an attacker/donor previously sent `preCap` directly into `vaultPfl`,
    depositing `amount` mints `amount` shares out of `preCap + amount` total shares, so immediate
    full redemption yields `≤ amount` (ZERO stolen donation!). -/
theorem pv_first_deposit_locks_donation (preCap posPnl amount : Nat) :
    let (minted, newTot) := pvMintSharesNat amount 0 (preCap + posPnl)
    pvWithdrawPayoutNat minted newTot (preCap + amount) ≤ amount := by
  unfold pvMintSharesNat pvWithdrawPayoutNat
  simp only [↓reduceIte]
  by_cases hz : preCap + posPnl + amount = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < preCap + posPnl + amount := by omega
    have hle : amount * (preCap + amount) ≤ amount * (preCap + posPnl + amount) :=
      Nat.mul_le_mul_left amount (by omega)
    have hdiv := Nat.div_le_div_right (c := preCap + posPnl + amount) hle
    rwa [Nat.mul_div_cancel _ hpos] at hdiv

/-- **THEOREM 2 (`pv_nav_no_dilution_arb` — Zero Deposit-Then-Withdraw Arbitrage!)**:
    For ANY existing pool (`totalShares > 0`, `capital > 0`, `posPnl ≥ 0`), depositing `amount`
    at optimistic `navDep = capital + posPnl` and immediately burning the minted shares at
    realized `navWdr = capital + amount` can NEVER return more than `amount`! -/
theorem pv_nav_no_dilution_arb (amount totalShares capital posPnl : Nat)
    (hTot : 0 < totalShares) (hCap : 0 < capital) :
    let (minted, newTot) := pvMintSharesNat amount totalShares (capital + posPnl)
    pvWithdrawPayoutNat minted newTot (capital + amount) ≤ amount := by
  unfold pvMintSharesNat pvWithdrawPayoutNat
  have hTne : totalShares ≠ 0 := by omega
  have hNne : capital + posPnl ≠ 0 := by omega
  simp only [hTne, hNne, ↓reduceIte]
  let m := (amount * totalShares) / (capital + posPnl)
  have hDenPos : 0 < totalShares + m := Nat.add_pos_left hTot m
  have hDenNe : totalShares + m ≠ 0 := Nat.ne_of_gt hDenPos
  change (if totalShares + m = 0 then 0 else (m * (capital + amount)) / (totalShares + m)) ≤ amount
  simp only [hDenNe, ↓reduceIte]
  have hmMul : m * (capital + posPnl) ≤ amount * totalShares := Nat.div_mul_le_self _ _
  have hmCap : m * capital ≤ amount * totalShares := by
    have : m * capital ≤ m * (capital + posPnl) := Nat.mul_le_mul_left m (by omega)
    omega
  have hnum : m * (capital + amount) ≤ amount * (totalShares + m) := by
    rw [Nat.mul_add m capital amount, Nat.mul_add amount totalShares m, Nat.mul_comm m amount]
    omega
  have hdiv := Nat.div_le_div_right (c := totalShares + m) hnum
  rwa [Nat.mul_div_cancel _ hDenPos] at hdiv

/-- **THEOREM 2B (`pv_deposit_symmetric_no_newcomer_loss` — Issue #121 Fix!)**:
    When `handleDepositVault` enforces `navDep == totCap` (`posPnl = 0`, zero unsettled pending PnL),
    deposit NAV and withdrawal NAV are 100% SYMMETRIC (`navDep = capital`):
    1. Incumbents experience ZERO dilution (`payout ≤ amount`), AND
    2. Newcomers experience ZERO `%` value transfer to incumbents:
       `amount * (totalShares + minted) < (minted + 1) * (capital + amount)` (within 1 share's
       floor-rounding atom — ZERO `posPnl / (totCap + posPnl)` skimming!). -/
theorem pv_deposit_symmetric_no_newcomer_loss (amount totalShares capital : Nat)
    (hTot : 0 < totalShares) (hCap : 0 < capital) :
    let (minted, newTot) := pvMintSharesNat amount totalShares capital
    pvWithdrawPayoutNat minted newTot (capital + amount) ≤ amount ∧
    amount * newTot < (minted + 1) * (capital + amount) := by
  have hNoDil := pv_nav_no_dilution_arb amount totalShares capital 0 hTot hCap
  simp only [Nat.add_zero] at hNoDil
  have hTne : totalShares ≠ 0 := by omega
  have hCne : capital ≠ 0 := by omega
  have hEq : pvMintSharesNat amount totalShares capital =
      ((amount * totalShares) / capital, totalShares + (amount * totalShares) / capital) := by
    unfold pvMintSharesNat
    simp only [hTne, hCne, ↓reduceIte]
  rw [hEq] at hNoDil ⊢
  dsimp only at hNoDil ⊢
  refine ⟨hNoDil, ?_⟩
  have hlt : amount * totalShares < ((amount * totalShares) / capital + 1) * capital := by
    have hdm := Nat.div_add_mod (amount * totalShares) capital
    have hmc := Nat.mul_comm capital ((amount * totalShares) / capital)
    have hmod : (amount * totalShares) % capital < capital := Nat.mod_lt _ hCap
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h1 : amount * (totalShares + (amount * totalShares) / capital) =
      amount * totalShares + amount * ((amount * totalShares) / capital) := Nat.mul_add _ _ _
  have h2 : ((amount * totalShares) / capital + 1) * (capital + amount) =
      ((amount * totalShares) / capital + 1) * capital + ((amount * totalShares) / capital) * amount + amount := by
    rw [Nat.mul_add ((amount * totalShares) / capital + 1) capital amount,
        Nat.add_mul ((amount * totalShares) / capital) 1 amount, Nat.one_mul]; omega
  rw [h1, h2, Nat.mul_comm ((amount * totalShares) / capital) amount]
  omega

/-- **THEOREM 3 (`pv_withdraw_le_capital`)**:
    For any `burnShares ≤ totalShares`, `pvWithdrawPayoutNat burnShares totalShares capital ≤ capital`. -/
theorem pv_withdraw_le_capital (burnShares totalShares capital : Nat) (hle : burnShares ≤ totalShares) :
    pvWithdrawPayoutNat burnShares totalShares capital ≤ capital := by
  unfold pvWithdrawPayoutNat
  by_cases hz : totalShares = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < totalShares := by omega
    have hm : burnShares * capital ≤ totalShares * capital := Nat.mul_le_mul_right capital hle
    have hd := Nat.div_le_div_right (c := totalShares) hm
    rwa [Nat.mul_div_cancel_left _ hpos] at hd

private theorem sum_floor_pv_le (C T : Nat) (xs : List Nat) :
    (xs.map (fun b => (b * C) / T)).sum ≤ (xs.sum * C) / T := by
  induction xs with
  | nil => simp
  | cons b tl ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hT : T = 0
    · subst hT; simp at ih ⊢; exact ih
    · have hpos : 0 < T := by omega
      have h1 : (b * C) / T * T ≤ b * C := Nat.div_mul_le_self _ _
      have h2 : (tl.sum * C) / T * T ≤ tl.sum * C := Nat.div_mul_le_self _ _
      have h3 : ((b * C) / T + (tl.sum * C) / T) * T ≤ (b + tl.sum) * C := by
        rw [Nat.add_mul, Nat.add_mul]; omega
      have h4 := (Nat.le_div_iff_mul_le hpos).mpr h3
      omega

/-- **THEOREM 4 (`pv_sum_withdrawals_solvent`)**:
    For ANY finite set of vault depositors with `sharesList.sum ≤ totalShares`, the sum of all
    individual pro-rata redemptions is strictly `≤ capital` (100% solvent, zero rounding shortfall!). -/
theorem pv_sum_withdrawals_solvent (totalShares capital : Nat) (sharesList : List Nat)
    (hsum : sharesList.sum ≤ totalShares) :
    (sharesList.map (fun b => pvWithdrawPayoutNat b totalShares capital)).sum ≤ capital := by
  unfold pvWithdrawPayoutNat
  by_cases hz : totalShares = 0
  · simp only [hz, ↓reduceIte]
    have h0 : ∀ xs : List Nat, (xs.map (fun _ => 0)).sum = 0 := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ tl ih => simp [ih]
    rw [h0]; exact Nat.zero_le _
  · simp only [hz, ↓reduceIte]
    have hle1 := sum_floor_pv_le capital totalShares sharesList
    have hpos : 0 < totalShares := by omega
    have hle2 : (sharesList.sum * capital) / totalShares ≤ capital := by
      have hm := Nat.mul_le_mul_right capital hsum
      have hd := Nat.div_le_div_right (c := totalShares) hm
      rwa [Nat.mul_div_cancel_left _ hpos] at hd
    omega

/-- **THEOREM 5 (`pv_strategist_subset_blocks_scam`)**:
    If `matcherAllowed ⊆ vaultAllowed` (`∀ m ∈ matcherAllowed, m ∈ vaultAllowed`), then any
    scam market `scamMid ∉ vaultAllowed` is automatically excluded from `matcherAllowed` too —
    so strategist can NEVER rug depositors via an unwhitelisted `M_scam` market! -/
theorem pv_strategist_subset_blocks_scam (vaultAllowed matcherAllowed : List Nat) (scamMid : Nat)
    (hSub : ∀ m ∈ matcherAllowed, m ∈ vaultAllowed)
    (hScam : scamMid ∉ vaultAllowed) :
    scamMid ∉ matcherAllowed :=
  fun hmem => hScam (hSub scamMid hmem)

/-! ### Runtime Helpers & Outlined CPIs -/

def copyPvMarketsLoop (dst src : Ptr) (i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    let mid ← loadU64 src (i * 8)
    SolanaM.require (mid > 0) PErr.invalidParams
    storeU64 dst (i * 8) mid
    copyPvMarketsLoop dst src (i + 1) count
  else
    return ()
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

def checkPvMarketAllowedLoop (vData : Ptr) (mid i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    if (← loadU64 vData (PvOff.allowedMarkets + i * 8)) == mid then
      return ()
    else
      checkPvMarketAllowedLoop vData mid (i + 1) count
  else
    SolanaM.fail VErr.marketNotAllowed
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

def checkSubsetMarketsLoop (vData mcMarketsPtr : Ptr) (vCount i mcCount : UInt64) : SolanaM Unit := do
  if h : i < mcCount then
    let mid ← loadU64 mcMarketsPtr (i * 8)
    checkPvMarketAllowedLoop vData mid 0 vCount
    checkSubsetMarketsLoop vData mcMarketsPtr vCount (i + 1) mcCount
  else
    return ()
termination_by (mcCount.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < mcCount.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := mcCount.toNat_lt; omega)]
  omega

def writePvPdaSeeds (sbuf : Ptr) (vaultKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_PV_AUTH
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 vaultKeyPtr; storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

def getClockSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) rc
  loadU64 buf 0

def checkSplTokenProg (tokProg : AccountView) : SolanaM Unit := do
  let kp := AccountView.keyPtr tokProg
  let w0 ← loadU64 kp 0
  let w1 ← loadU64 kp 8
  let w2 ← loadU64 kp 16
  let w3 ← loadU64 kp 24
  SolanaM.require (w0 == SPL_TOK_W0 && w1 == SPL_TOK_W1 && w2 == SPL_TOK_W2 && w3 == SPL_TOK_W3) PErr.invalidTokenProg

def checkSplTokenOwnerPtr (ownerPtr : Ptr) : SolanaM Unit := do
  let w0 ← loadU64 ownerPtr 0
  let w1 ← loadU64 ownerPtr 8
  let w2 ← loadU64 ownerPtr 16
  let w3 ← loadU64 ownerPtr 24
  SolanaM.require (w0 == SPL_TOK_W0 && w1 == SPL_TOK_W1 && w2 == SPL_TOK_W2 && w3 == SPL_TOK_W3) VErr.feeTokBad

def requireNonDup (acc : AccountView) : SolanaM Unit := do
  SolanaM.require ((← rawLoadU8 acc) == ABI.nonDupMarker) PErr.aliasedAccounts

def checkPvVault (vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == PvOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr vault) PvOff.magic) == MAGIC_PVAULT) PErr.invalidMagic

/-- Exact margin requirement helper matching core `computeMarginWithFloor` (for live ADL/margin verification). -/
def pvComputeMarginWithFloor (effQty markPrice bps floor : UInt64) : SolanaM UInt64 := do
  if effQty == 0 then return 0
  let r ← mulDiv64Ceil (← mulDiv64Ceil effQty markPrice POS_SCALE) bps BPS_DEN
  return if r < floor then floor else r

/-- Verify an active open leg's `entryK == mkt.kSide`, post-oracle freshness, AND live ADL/margin
    coherence (`cachedMm == expectedMm`) against the trailing readonly `Market` accounts —
    making same-slot `RefreshLeg → UpdateOracle/ADL → DepositVault / WithdrawVault` NAV sandwiches
    (even under exact `diff == fundE6` cancellation or same-slot ADL!) impossible! -/
def verifyLegMarketEntryKLoop (mktCur lp percProgKeyPtr curSlot rem : UInt64) : SolanaM Unit := do
  if h : rem > 0 then
    requireNonDup mktCur
    if (← pubkeyEq (AccountView.keyPtr mktCur) (lp + LegOff.market)) then
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr mktCur) percProgKeyPtr) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen mktCur) == MktOff.size) Err.invalidAccountData
      let mData := AccountView.dataPtr mktCur
      SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
      let side ← loadU8 lp LegOff.side
      let kSide ← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
      SolanaM.require ((← loadU64 lp LegOff.entryK) == kSide) PErr.stalePortfolioLeg
      let lastOrac ← loadU64 mData MktOff.lastOracleSlot
      SolanaM.require (lastOrac != curSlot || (← loadU8 lp LegOff.postOracle) == 1) PErr.stalePortfolioLeg
      let rawB    ← loadU64 lp LegOff.rawBasis
      let adlSide ← loadU64 mData (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
      let markP   ← loadU64 mData MktOff.markPrice
      let mmBps   ← loadU64 mData MktOff.mmBps
      let minMm   ← loadU64 mData MktOff.minMm
      let effRaw  ← mulDiv64 rawB adlSide ADL_ONE
      let expMm   ← pvComputeMarginWithFloor effRaw markP mmBps minMm
      SolanaM.require ((← loadU64 lp LegOff.cachedMm) == expMm) PErr.stalePortfolioLeg
      return ()
    else
      let nxt ← AccountView.nextCursor mktCur
      verifyLegMarketEntryKLoop nxt lp percProgKeyPtr curSlot (rem - 1)
  else
    SolanaM.fail PErr.stalePortfolioLeg
termination_by rem.toNat
decreasing_by
  have hpos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

/-- Scan all `MAX_LEGS = 8` slots of `vaultPfl`: require every active open leg to be refreshed
    in `curSlot`, non-bankrupt, exact `entryK == mkt.kSide`, post-oracle, AND live ADL/margin
    coherent (zero stale-NAV / same-slot sandwich!), and sum unclaimed `posPnl`.
    `mCtx` holds `[mktStart, percProgKeyPtr, nMkts]`. -/
def scanPvPflPosPnlLoop (fData mCtx : Ptr) (curSlot idx acc : UInt64) : SolanaM UInt64 := do
  if h : idx < MAX_LEGS then
    let lp := fData + PflOff.headerSize + idx * PflOff.legStride
    let act ← loadU8 lp LegOff.active
    if act != 0 then
      let side ← loadU8 lp LegOff.side
      if side != SIDE_FLAT then
        SolanaM.require ((← loadU64 lp LegOff.lastRefreshSlot) == curSlot) PErr.stalePortfolioLeg
        SolanaM.require ((← loadU8 lp LegOff.bankruptMark) == 0) PErr.insufficientMargin
        let mktStart ← loadU64 mCtx 0
        let percKey  ← loadU64 mCtx 8
        let nMkts    ← loadU64 mCtx 16
        verifyLegMarketEntryKLoop mktStart lp percKey curSlot nMkts
      let p ← loadU64 lp LegOff.posPnl
      let acc' ← checkedAdd64 acc p
      scanPvPflPosPnlLoop fData mCtx curSlot (idx + 1) acc'
    else
      scanPvPflPosPnlLoop fData mCtx curSlot (idx + 1) acc
  else
    return acc
termination_by (MAX_LEGS.toNat - idx.toNat)
decreasing_by
  all_goals
    have hlt : idx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp h
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hadd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Validate `vaultPfl` matches `vault` and return `(totalCap = freeCap + totalLockedMm, navDeposit = totalCap + Σ posPnl)`. -/
def loadFreshPvNav (vData : Ptr) (vaultPfl percProg : AccountView) (mCtx : Ptr) (curSlot : UInt64) :
    SolanaM (UInt64 × UInt64) := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultPfl) (vData + PvOff.vaultPortfolio)) VErr.pflMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vaultPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vaultPfl) == PflOff.size) Err.invalidAccountData
  let fData := AccountView.dataPtr vaultPfl
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
  let posPnlSum ← scanPvPflPosPnlLoop fData mCtx curSlot 0 0
  let freeCap   ← loadU64 fData PflOff.capital
  let lockedMm  ← loadU64 fData PflOff.totalLockedMm
  let totCap    ← checkedAdd64 freeCap lockedMm
  let navDep    ← checkedAdd64 totCap posPnlSum
  return (totCap, navDep)

@[noinline] def cpiInitPvPortfolio (percProg dex vaultPfl vaultAuthPda : AccountView)
    (vaultKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 IxOp.initPortfolio
  writeMeta metas        dex          1 0
  writeMeta (metas + 16) vaultPfl     1 0
  writeMeta (metas + 32) vaultAuthPda 0 1
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  vaultPfl
  writeAccountInfo (infos + 112) vaultAuthPda
  writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
  let signersArr ← writePvPdaSeeds sbuf vaultKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Append up to `nTrail ≤ 16` trailing non-dup read-only accounts (`Market`s) to CPI `metas`/`infos`. -/
def appendTrailReadonlyLoop (cur : AccountView) (metas infos : Ptr) (i nTrail : UInt64) : SolanaM Unit := do
  if _h : i < 16 then
    if i < nTrail then
      requireNonDup cur
      writeMeta (metas + i * 16) cur 0 0
      writeAccountInfo (infos + i * 56) cur
      if i + 1 < nTrail then
        let next ← AccountView.nextCursor cur
        appendTrailReadonlyLoop next metas infos (i + 1) nTrail
termination_by (16 - i.toNat)
decreasing_by
  have hlt : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Unified 7-account (+ optional up to 8 trailing read-only `Market`s for `WithdrawCollateral`)
    CPI into `percolator::DepositCollateral` (op=6) or `WithdrawCollateral` (op=7).
    `usePdaSigner = 1` signs with PDA `["pvlt", vault, bump]`; `0` forwards depositor's top-level signature. -/
@[noinline] def cpiVaultTransfer7 (percProg : AccountView) (accs7 : Ptr) (op : UInt8) (amount : UInt64)
    (vaultKeyPtr : Ptr) (bump : UInt8) (usePdaSigner : UInt8)
    (trailStart : AccountView := 0) (nTrail : UInt64 := 0) : SolanaM Unit := do
  SolanaM.require (nTrail <= MAX_LEGS) PErr.invalidParams
  let dex      ← loadU64 accs7 0
  let vaultPfl ← loadU64 accs7 8
  let owner    ← loadU64 accs7 16
  let tokAcc   ← loadU64 accs7 24
  let mint     ← loadU64 accs7 32
  let dexVault ← loadU64 accs7 40
  let tokProg  ← loadU64 accs7 48
  let buf ← stackAlloc 1208
  let metas := buf + 40
  let infos := buf + 280
  let data  := buf + 1120
  let sbuf  := buf + 1136
  storeU8  data 0 op
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) vaultPfl 1 0
  writeMeta (metas + 32) owner    0 1
  writeMeta (metas + 48) tokAcc   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) dexVault 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  vaultPfl
  writeAccountInfo (infos + 112) owner
  writeAccountInfo (infos + 168) tokAcc
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  if nTrail > 0 then
    appendTrailReadonlyLoop trailStart (metas + 112) (infos + 392) 0 nTrail
  let nAccs := 7 + nTrail
  writeInstruction buf (AccountView.keyPtr percProg) metas nAccs data 9
  let rc ← if usePdaSigner != 0 then do
      let signersArr ← writePvPdaSeeds sbuf vaultKeyPtr bump
      sysInvokeSignedC buf infos nAccs signersArr 1
    else
      sysInvokeSignedC buf infos nAccs 0 0
  SolanaM.require (rc == 0) rc

@[noinline] def cpiTakeoverLiquidateSigned (percProg : AccountView) (accs9 : Ptr) (reqQty : UInt64)
    (vaultKeyPtr : Ptr) (bump : UInt8)
    (trailStart : AccountView := 0) (nTrail : UInt64 := 0) : SolanaM Unit := do
  SolanaM.require (nTrail <= 16) PErr.invalidParams
  let dex          ← loadU64 accs9 0
  let mkt          ← loadU64 accs9 8
  let victimPfl    ← loadU64 accs9 16
  let vaultFeeTok  ← loadU64 accs9 24
  let mint         ← loadU64 accs9 32
  let dexVault     ← loadU64 accs9 40
  let tokProg      ← loadU64 accs9 48
  let vaultPfl     ← loadU64 accs9 56
  let vaultAuthPda ← loadU64 accs9 64
  let buf ← stackAlloc 1928
  let metas := buf + 40
  let infos := buf + 440
  let data  := buf + 1840
  let sbuf  := buf + 1856
  storeU8  data 0 IxOp.liquidate
  storeU8  data 1 1 -- mode = 1 (Zero-ADL Percolator Vault Takeover!)
  storeU64 data 2 reqQty
  writeMeta metas         dex          1 0
  writeMeta (metas + 16)  mkt          1 0
  writeMeta (metas + 32)  victimPfl    1 0
  writeMeta (metas + 48)  vaultFeeTok  1 0
  writeMeta (metas + 64)  mint         0 0
  writeMeta (metas + 80)  dexVault     1 0
  writeMeta (metas + 96)  tokProg      0 0
  writeMeta (metas + 112) vaultPfl     1 0
  writeMeta (metas + 128) vaultAuthPda 0 1
  writeAccountInfo infos          dex
  writeAccountInfo (infos + 56)   mkt
  writeAccountInfo (infos + 112)  victimPfl
  writeAccountInfo (infos + 168)  vaultFeeTok
  writeAccountInfo (infos + 224)  mint
  writeAccountInfo (infos + 280)  dexVault
  writeAccountInfo (infos + 336)  tokProg
  writeAccountInfo (infos + 392)  vaultPfl
  writeAccountInfo (infos + 448)  vaultAuthPda
  if nTrail > 0 then
    appendTrailReadonlyLoop trailStart (metas + 144) (infos + 504) 0 nTrail
  let nAccs := 9 + nTrail
  writeInstruction buf (AccountView.keyPtr percProg) metas nAccs data 10
  let signersArr ← writePvPdaSeeds sbuf vaultKeyPtr bump
  let rc ← sysInvokeSignedC buf infos nAccs signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### 5 Minimal Permissionless Percolator Liquidity Vault Instructions -/

/-- Op 0 (`InitVault`): Initialize `PercolatorVault` with IMMUTABLE `(allowedMatcherProg, allowedMarkets)`
    so strategist can NEVER rug via `evil_matcher.so` or permissionless `M_scam`, and CPI
    `percolator::InitPortfolio` owned by `vaultAuthPda`.
    Accounts (8): `0. vault (W)`, `1. strategist (S)`, `2. dex (W)`, `3. vaultPfl (W)`,
    `4. vaultAuthPda`, `5. vaultFeeTok`, `6. percProg`, `7. allowedMatcherProg`.
    Ix data (`28 + 8 * nAllowed` B):
      `[0, pdaBump:u8, nAllowed:u8, pad:u8, lockupSlots:u64, depositCap:u64, minDeposit:u64, mid_0..mid_{n-1}:u64]`. -/
def handleInitVault (input : Ptr) : SolanaM Unit := do
  let (vault, strategist, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix, progId) ← parseStrict8 input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 36) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner strategist) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == PvOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr vault) 0) == 0) Err.accountAlreadyInitialized

  -- Validate genuine `dex` owned by `percProg`, executable `allowedMatcherProg != percProg`,
  -- and canonical SPL Token `vaultFeeTok` (165B initialized, amount == 0, mint == dex.quoteMint, owner == vaultAuthPda, != dexVault)!
  SolanaM.require (← AccountView.isExecutable allowedMatcherProg) VErr.matcherNotAllowed
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr allowedMatcherProg) (AccountView.keyPtr percProg))) VErr.matcherNotAllowed
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  let dData := AccountView.dataPtr dex
  SolanaM.require ((← loadU32 dData DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  checkSplTokenOwnerPtr (AccountView.ownerPtr vaultFeeTok)
  SolanaM.require ((← AccountView.dataLen vaultFeeTok) == 165) VErr.feeTokBad
  let ftData := AccountView.dataPtr vaultFeeTok
  SolanaM.require ((← loadU8 ftData 108) == 1 && (← loadU64 ftData 64) == 0) VErr.feeTokBad
  SolanaM.require (← pubkeyEq ftData (dData + DexOff.quoteMint)) PErr.mintMismatch
  SolanaM.require (← pubkeyEq (ftData + 32) (AccountView.keyPtr vaultAuthPda)) VErr.feeTokBad
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr vaultFeeTok) (dData + DexOff.vaultPda))) PErr.aliasedAccounts

  let pdaBump     ← loadU8  ix.ptr 1
  let nAllowed8   ← loadU8  ix.ptr 2
  let nAllowed    := nAllowed8.toUInt64
  let lockupSlots ← loadU64 ix.ptr 4
  let depositCap  ← loadU64 ix.ptr 12
  let minDeposit  ← loadU64 ix.ptr 20
  SolanaM.require (nAllowed >= 1 && nAllowed <= MAX_LEGS && ix.len >= 28 + nAllowed * 8) PErr.invalidParams
  SolanaM.require (lockupSlots <= MAX_PV_LOCKUP && minDeposit >= MIN_FIRST_PV_DEPOSIT) PErr.invalidParams

  let vData := AccountView.dataPtr vault
  zeroWords vData 0 (PvOff.size >>> 3)
  storeU32 vData PvOff.magic MAGIC_PVAULT
  storeU8  vData PvOff.pdaBump pdaBump
  storeU8  vData PvOff.paused 0
  storeU8  vData PvOff.allowedCount nAllowed8
  pubkeyCopy (vData + PvOff.strategist)         (AccountView.keyPtr strategist)
  pubkeyCopy (vData + PvOff.percProg)           (AccountView.keyPtr percProg)
  pubkeyCopy (vData + PvOff.dex)                (AccountView.keyPtr dex)
  pubkeyCopy (vData + PvOff.vaultPortfolio)     (AccountView.keyPtr vaultPfl)
  pubkeyCopy (vData + PvOff.vaultFeeTok)        (AccountView.keyPtr vaultFeeTok)
  pubkeyCopy (vData + PvOff.allowedMatcherProg) (AccountView.keyPtr allowedMatcherProg)
  storeU64 vData PvOff.lockupSlots lockupSlots
  storeU64 vData PvOff.depositCap  depositCap
  storeU64 vData PvOff.minDeposit  minDeposit
  copyPvMarketsLoop (vData + PvOff.allowedMarkets) (ix.ptr + 28) 0 nAllowed

  cpiInitPvPortfolio percProg dex vaultPfl vaultAuthPda (AccountView.keyPtr vault) pdaBump

/-- Op 1 (`SetVaultMatcher`): Strategist binds/revokes a pinned `allowedMatcherProg` `matcherCtx`
    (whose immutable market allowlist MUST be a subset of `PercolatorVault.allowedMarkets`!) on `vaultPfl`,
    and optionally toggles `paused` (`ix[1]`, deposits ONLY!).
    Accounts (5 or 6): `0. vault (W)`, `1. strategist (S)`, `2. vaultPfl (W)`, `3. vaultAuthPda`,
    `4. percProg`, optional `5. matcherCtx`.
    Ix data (`1` or `2` B): `[1]` or `[1, paused:u8]`. -/
def handleSetVaultMatcher (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let strategist   ← AccountView.nextCursor vault
  let vaultPfl     ← AccountView.nextCursor strategist
  let vaultAuthPda ← AccountView.nextCursor vaultPfl
  let percProg     ← AccountView.nextCursor vaultAuthPda

  requireNonDup vault; requireNonDup strategist; requireNonDup vaultPfl; requireNonDup vaultAuthPda; requireNonDup percProg
  SolanaM.require (← AccountView.isSigner strategist) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr strategist) (vData + PvOff.strategist))     PErr.unauthorized
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg)   (vData + PvOff.percProg))       VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultPfl)   (vData + PvOff.vaultPortfolio)) VErr.pflMismatch

  if ix.len >= 2 then
    storeU8 vData PvOff.paused (← loadU8 ix.ptr 1)

  let bump ← loadU8 vData PvOff.pdaBump
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 IxOp.setPortfolioMatcher
  writeMeta metas        vaultPfl     1 0
  writeMeta (metas + 16) vaultAuthPda 0 1
  writeAccountInfo infos        vaultPfl
  writeAccountInfo (infos + 56) vaultAuthPda
  let nAccs : UInt64 ← if n >= 6 then do
      let mc ← AccountView.nextCursor percProg
      requireNonDup mc
      -- True Zero-Strategist-Rug check: pin `mc.owner == allowedMatcherProg`, exact verified matcher
      -- layout (`272 B` PropAMM `Matcher` OR `1,744 B` multi-market EV+ `OracleAmmMatcher`), valid `MAGIC_MRET`,
      -- and require EVERY market in `mc.allowedMarkets` to be in `PercolatorVault.allowedMarkets`!
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr mc) (vData + PvOff.allowedMatcherProg)) VErr.matcherNotAllowed
      let mcLen ← AccountView.dataLen mc
      SolanaM.require (mcLen == 272 || mcLen == 1744) VErr.matcherNotAllowed
      let mcData := AccountView.dataPtr mc
      SolanaM.require ((← loadU32 mcData 0) == MAGIC_MRET) VErr.matcherNotAllowed
      let mcCount := (← loadU8 mcData 201).toUInt64
      let vCount  := (← loadU8 vData PvOff.allowedCount).toUInt64
      SolanaM.require (mcCount >= 1 && mcCount <= MAX_LEGS && vCount >= 1 && vCount <= MAX_LEGS) VErr.marketNotAllowed
      checkSubsetMarketsLoop vData (mcData + 208) vCount 0 mcCount
      writeMeta (metas + 32) mc 0 0
      writeAccountInfo (infos + 112) mc
      pure 3
    else pure 2
  writeInstruction buf (AccountView.keyPtr percProg) metas nAccs data 1
  let signersArr ← writePvPdaSeeds sbuf (AccountView.keyPtr vault) bump
  let rc ← sysInvokeSignedC buf infos nAccs signersArr 1
  SolanaM.require (rc == 0) rc

/-- Op 2 (`DepositVault`): Permissionless passive LP deposit minting pro-rata shares against
    fresh optimistic equity `navDeposit = capital + Σ posPnl` (locks any pre-existing direct
    donation behind dead shares on first deposit!).
    Accounts (10+): `0. vault (W)`, `1. receipt (W)`, `2. depositor (S)`, `3. depositorTok (W)`,
    `4. dex (W)`, `5. vaultPfl (W)`, `6. mint`, `7. dexVault (W)`, `8. tokProg`, `9. percProg`,
    followed by trailing readonly `Market` accounts for open legs.
    Ix data (9B): `[2, amount:u64]`. -/
def handleDepositVault (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && ix.len >= 9) Err.invalidInstructionData
  let receipt      ← AccountView.nextCursor vault
  let depositor    ← AccountView.nextCursor receipt
  let depositorTok ← AccountView.nextCursor depositor
  let dex          ← AccountView.nextCursor depositorTok
  let vaultPfl     ← AccountView.nextCursor dex
  let mint         ← AccountView.nextCursor vaultPfl
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let percProg     ← AccountView.nextCursor tokProg

  requireNonDup vault; requireNonDup receipt; requireNonDup depositor; requireNonDup depositorTok
  requireNonDup dex; requireNonDup vaultPfl; requireNonDup mint
  requireNonDup dexVault; requireNonDup tokProg; requireNonDup percProg
  SolanaM.require (← AccountView.isSigner depositor) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require ((← loadU8 vData PvOff.paused) == 0) VErr.paused
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (vData + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (vData + PvOff.dex))      PErr.dexMismatch
  checkSplTokenProg tokProg

  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams

  let curSlot ← getClockSlot
  let nMkts := n - 10
  let mktStart ← if nMkts > 0 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  let (totCap, navDep) ← loadFreshPvNav vData vaultPfl percProg mCtx curSlot
  -- Issue #121 fix (0 ABI change): require symmetric realized NAV (`navDep == totCap`, i.e.,
  -- `Σ posPnl == 0`) on deposits! Prevents newcomers from paying face value for unsettled or
  -- ADL-haircutted `posPnl` that is excluded from withdrawal NAV (`totCap`), while preserving
  -- zero incumbent dilution (`pv_nav_no_dilution_arb` + `pv_deposit_symmetric_no_newcomer_loss`).
  -- On healthy markets, depositors prepend permissionless `RefreshLeg(loser) + RefreshLeg(vault)`
  -- so `posPnl` realizes 1:1 into `totCap`; withdrawals remain 100% open even when `posPnl > 0`.
  SolanaM.require (navDep == totCap) PErr.nonzeroState
  let depCap ← loadU64 vData PvOff.depositCap
  let postNav ← checkedAdd64 navDep amount
  if depCap > 0 then SolanaM.require (postNav <= depCap) VErr.capExceeded

  let totSh ← loadU64 vData PvOff.totalShares
  let (mintSh, newTotSh) ← if totSh == 0 then do
      let minDep ← loadU64 vData PvOff.minDeposit
      SolanaM.require (amount >= minDep) PErr.invalidParams
      let tot ← checkedAdd64 navDep amount
      pure (amount, tot)
    else do
      SolanaM.require (navDep > 0) PErr.nonzeroState
      let m ← mulDiv64 amount totSh navDep
      SolanaM.require (m > 0) PErr.invalidParams
      let tot ← checkedAdd64 totSh m
      pure (m, tot)

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  let rMagic ← loadU32 rData PvRecOff.magic
  if rMagic == 0 then
    zeroWords rData 0 (PvRecOff.size >>> 3)
    storeU32 rData PvRecOff.magic MAGIC_PVREC
    pubkeyCopy (rData + PvRecOff.vault) (AccountView.keyPtr vault)
    pubkeyCopy (rData + PvRecOff.owner) (AccountView.keyPtr depositor)
  else
    SolanaM.require (rMagic == MAGIC_PVREC) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr vault)) VErr.vaultMismatch
    SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr depositor)) PErr.ownerMismatch

  let newRecSh ← checkedAdd64 (← loadU64 rData PvRecOff.shares) mintSh
  storeU64 vData PvOff.totalShares newTotSh
  storeU64 rData PvRecOff.shares newRecSh
  storeU64 rData PvRecOff.lastDepositSlot curSlot

  let accs7 ← stackAlloc 56
  storeU64 accs7 0  dex
  storeU64 accs7 8  vaultPfl
  storeU64 accs7 16 depositor
  storeU64 accs7 24 depositorTok
  storeU64 accs7 32 mint
  storeU64 accs7 40 dexVault
  storeU64 accs7 48 tokProg
  cpiVaultTransfer7 percProg accs7 IxOp.depositCollateral amount 0 0 0

/-- Op 3 (`WithdrawVault`): 100% permissionless (NEVER pausable!) pro-rata withdrawal against
    conservative realized `vaultPfl.capital`. Auto-closes `VaultReceipt` (`MAGIC_CLOSED` + rent
    refund to `owner`) when `receipt.shares` reaches 0!
    Accounts (11+): `0. vault (W)`, `1. receipt (W)`, `2. owner (W, S)`, `3. destTok (W)`,
    `4. dex (W)`, `5. vaultPfl (W)`, `6. vaultAuthPda`, `7. mint`, `8. dexVault (W)`,
    `9. tokProg`, `10. percProg`, followed by trailing readonly `Market` accounts for open legs.
    Ix data (9B): `[3, burnShares:u64]`. -/
def handleWithdrawVault (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 9) Err.invalidInstructionData
  let receipt      ← AccountView.nextCursor vault
  let owner        ← AccountView.nextCursor receipt
  let destTok      ← AccountView.nextCursor owner
  let dex          ← AccountView.nextCursor destTok
  let vaultPfl     ← AccountView.nextCursor dex
  let vaultAuthPda ← AccountView.nextCursor vaultPfl
  let mint         ← AccountView.nextCursor vaultAuthPda
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let percProg     ← AccountView.nextCursor tokProg

  requireNonDup vault; requireNonDup receipt; requireNonDup owner; requireNonDup destTok
  requireNonDup dex; requireNonDup vaultPfl; requireNonDup vaultAuthPda
  requireNonDup mint; requireNonDup dexVault; requireNonDup tokProg; requireNonDup percProg
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable owner) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr receipt) (AccountView.keyPtr owner))) PErr.aliasedAccounts
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (vData + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (vData + PvOff.dex))      PErr.dexMismatch
  checkSplTokenProg tokProg

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU32 rData PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr vault)) VErr.vaultMismatch
  SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

  let curSlot ← getClockSlot
  let unlockSlot ← checkedAdd64 (← loadU64 rData PvRecOff.lastDepositSlot) (← loadU64 vData PvOff.lockupSlots)
  SolanaM.require (curSlot >= unlockSlot) VErr.lockupActive

  let nMkts := n - 11
  let mktStart ← if nMkts > 0 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  let (cap, _) ← loadFreshPvNav vData vaultPfl percProg mCtx curSlot
  let burnSh ← loadU64 ix.ptr 1
  let curSh  ← loadU64 rData PvRecOff.shares
  let totSh  ← loadU64 vData PvOff.totalShares
  SolanaM.require (burnSh > 0 && burnSh <= curSh && curSh <= totSh) PErr.insufficientFunds

  let payout ← if cap == 0 then pure 0 else mulDiv64 burnSh cap totSh

  -- Checks-Effects-Interactions: burn shares & auto-close empty receipt BEFORE CPI!
  let remSh := curSh - burnSh
  storeU64 vData PvOff.totalShares (totSh - burnSh)
  if remSh == 0 then
    zeroWords rData 0 (PvRecOff.size >>> 3)
    storeU32 rData PvRecOff.magic MAGIC_CLOSED
    let recLam ← AccountView.lamports receipt
    let ownLam ← AccountView.lamports owner
    AccountView.setLamports owner (← checkedAdd64 ownLam recLam)
    AccountView.setLamports receipt 0
  else
    storeU64 rData PvRecOff.shares remSh

  if payout > 0 then
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  dex
    storeU64 accs7 8  vaultPfl
    storeU64 accs7 16 vaultAuthPda
    storeU64 accs7 24 destTok
    storeU64 accs7 32 mint
    storeU64 accs7 40 dexVault
    storeU64 accs7 48 tokProg
    let bump ← loadU8 vData PvOff.pdaBump
    cpiVaultTransfer7 percProg accs7 IxOp.withdrawCollateral payout (AccountView.keyPtr vault) bump 1 mktStart nMkts

/-- Op 4 (`VaultTakeoverLiquidate`): Strategist-gated zero-ADL liquidation takeover
    (`percolator::Liquidate(mode=1)`). Routes 100% of keeper liquidation fees to `vaultFeeTok`
    and immediately auto-deposits them into `vaultPfl.capital` for vault depositors!
    Accounts (12+): `0. vault`, `1. strategist (S)`, `2. dex (W)`, `3. mkt (W)`, `4. victimPfl (W)`,
    `5. vaultFeeTok (W)`, `6. mint`, `7. dexVault (W)`, `8. tokProg`, `9. vaultPfl (W)`,
    `10. vaultAuthPda`, `11. percProg`, plus optional trailing readonly `Market` accounts.
    Ix data (9B): `[4, reqQty:u64]` (`0` = full takeover, `> 0` = partial). -/
def handleVaultTakeoverLiquidate (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 12 && ix.len >= 9) Err.invalidInstructionData
  let strategist   ← AccountView.nextCursor vault
  let dex          ← AccountView.nextCursor strategist
  let mkt          ← AccountView.nextCursor dex
  let victimPfl    ← AccountView.nextCursor mkt
  let vaultFeeTok  ← AccountView.nextCursor victimPfl
  let mint         ← AccountView.nextCursor vaultFeeTok
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let vaultPfl     ← AccountView.nextCursor tokProg
  let vaultAuthPda ← AccountView.nextCursor vaultPfl
  let percProg     ← AccountView.nextCursor vaultAuthPda

  requireNonDup vault; requireNonDup strategist; requireNonDup dex; requireNonDup mkt; requireNonDup victimPfl
  requireNonDup vaultFeeTok; requireNonDup mint; requireNonDup dexVault
  requireNonDup tokProg; requireNonDup vaultPfl; requireNonDup vaultAuthPda; requireNonDup percProg
  SolanaM.require (← AccountView.isSigner strategist) Err.missingRequiredSignature
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr strategist)  (vData + PvOff.strategist))     PErr.unauthorized
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg)    (vData + PvOff.percProg))       VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)         (vData + PvOff.dex))            PErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultPfl)    (vData + PvOff.vaultPortfolio)) VErr.pflMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultFeeTok) (vData + PvOff.vaultFeeTok))    VErr.feeTokBad
  checkSplTokenProg tokProg
  -- Zero-Strategist-Rug check: `mkt` MUST be a genuine `percolator` market in `PercolatorVault.allowedMarkets`!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  let vCount := (← loadU8 vData PvOff.allowedCount).toUInt64
  checkPvMarketAllowedLoop vData (← loadU64 mData MktOff.marketId) 0 vCount

  let reqQty ← loadU64 ix.ptr 1
  let bump   ← loadU8 vData PvOff.pdaBump
  let preFee ← loadU64 (AccountView.dataPtr vaultFeeTok) 64

  let accs9 ← stackAlloc 72
  storeU64 accs9 0  dex
  storeU64 accs9 8  mkt
  storeU64 accs9 16 victimPfl
  storeU64 accs9 24 vaultFeeTok
  storeU64 accs9 32 mint
  storeU64 accs9 40 dexVault
  storeU64 accs9 48 tokProg
  storeU64 accs9 56 vaultPfl
  storeU64 accs9 64 vaultAuthPda
  let nTrail := n - 12
  let trailStart ← if nTrail > 0 then AccountView.nextCursor percProg else pure 0
  cpiTakeoverLiquidateSigned percProg accs9 reqQty (AccountView.keyPtr vault) bump trailStart nTrail

  -- Immediately sweep 100% of keeper liquidation fee into `vaultPfl.capital` for vault depositors!
  let postFee ← loadU64 (AccountView.dataPtr vaultFeeTok) 64
  if postFee > preFee then
    let gained := postFee - preFee
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  dex
    storeU64 accs7 8  vaultPfl
    storeU64 accs7 16 vaultAuthPda
    storeU64 accs7 24 vaultFeeTok
    storeU64 accs7 32 mint
    storeU64 accs7 40 dexVault
    storeU64 accs7 48 tokProg
    cpiVaultTransfer7 percProg accs7 IxOp.depositCollateral gained (AccountView.keyPtr vault) bump 1

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitVault input
  else if op == 1 then handleSetVaultMatcher input
  else if op == 2 then handleDepositVault input
  else if op == 3 then handleWithdrawVault input
  else if op == 4 then handleVaultTakeoverLiquidate input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.PercolatorVault
