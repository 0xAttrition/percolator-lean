import Percolator.Verify.TypedVaultOpenDelayedDischarge
import Percolator.Verify.TypedVaultSpotAlignedSufficiency

/-!
Composition of spot-alignment read facts with linked Core opcode 7 and vault opcode 3.
Terminal market acceptance deliberately has no oracle-feed obligation.
-/

namespace Percolator.Verify.TypedVaultOpenDelayedWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator.Verify.TypedVaultAmmRewards (pvAmmSlotPtr)
open LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault
open Percolator.TypedAccounts
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultOpenDelayedDischarge
open Percolator.Verify.TypedVaultSpotAlignedSufficiency

/-- Immutable account and feed reads needed by the spot guard, including terminal skips.
    `PairAccepted` accepts either an active aligned feed or a terminal market with any feed bytes. -/
structure SpotAlignedReads (a : Accs) (mkts feeds : List AccountView) (n : UInt64)
    (amm feedStart : AccountView) (s : SvmState) : Prop where
  lower : 1 ≤ mkts.length
  upper : mkts.length ≤ MAX_LEGS.toNat
  feedCount : feeds.length = mkts.length
  accountCount : n = 12 + 2 * UInt64.ofNat mkts.length
  header : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
    OpenHeader (AccountView.dataPtr a.vault) a.vaultPfl amm w
  portfolioKey : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
    readPubkey w (AccountView.keyPtr a.vaultPfl) =
      readPubkey w (AccountView.dataPtr a.vault + PvOff.vaultPortfolio)
  portfolioLength : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
    w.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size
  marketPath : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
    AccountPath (trailStartOf mkts) amm mkts w
  matcherNext : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
    AccountView.nextCursor amm w = .ok feedStart w
  feedPath : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) → Cursors feedStart feeds w
  pairs : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) → Plain s w →
    ∀ j t, LocalStackRun j w t →
      AllPairs (fun m f => PairAccepted (AccountView.dataPtr a.vault) (AccountView.dataPtr amm)
        a.percProg m f w.slot w.unixTimestamp true t) mkts feeds

/-- Derive the execution contract from market status, aligned-feed reads, and account geometry. -/
theorem SpotAlignedReads.withdrawSafety
    {a : Accs} {mkts feeds : List AccountView} {n : UInt64}
    {amm feedStart : AccountView} {s : SvmState}
    (reads : SpotAlignedReads a mkts feeds n amm feedStart s) : WithdrawSafety a mkts n s := by
  exact withdrawSafety_of_spot_aligned a mkts feeds n s reads.lower reads.upper reads.feedCount
    reads.accountCount reads.header reads.portfolioKey reads.portfolioLength reads.marketPath
    reads.matcherNext reads.feedPath reads.pairs

/-- Open delayed withdrawal through the production dispatcher. Spot safety and the Core payment
    contract are derived here. The remaining premises are account, arithmetic, and callee read facts. -/
theorem vault_withdraw_delayed_of_spot_aligned_core_op7
    {n : UInt64} (input : Ptr) (a : Accs) (mkts feeds : List AccountView)
    (amm feedStart : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (spot : SpotAlignedReads a mkts feeds n amm feedStart s)
    (delay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (pending : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (burn : s.readU64 (ix.ptr + 1) ≤
      s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (matured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (hdr : HdrN n input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (lay : LayTrail a ix mkts) (nav : NavHyp a ix s.slot s)
    (fresh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (shares : B1HypFull a ix s) (balances : BalHyps a)
    (paymentReads : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (coreReads : 0 < (payoutOfFull a ix s).toNat →
      StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s))
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧
      WithdrawPostFull a ix s v
        (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) ∧
      (s.readU64 (ix.ptr + 1) =
          s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) := by
  obtain ⟨v, run, post, _, cleared⟩ := vault_withdraw_delayed_of_core_op7 input a mkts ix progId s
    delay pending burn matured spot.withdrawSafety hdr room align lay nav fresh shares balances
    paymentReads coreReads opcode
  exact ⟨v, run, post, fun full => (cleared full).2⟩

/-- The same status/feed sufficiency composes with the open-LP theorem and its explicit 5×IM gate. -/
theorem vault_withdraw_open_lp_of_spot_aligned_core_op7
    {n : UInt64} (input : Ptr) (a : Accs) (mkts feeds : List AccountView)
    (amm feedStart : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (spot : SpotAlignedReads a mkts feeds n amm feedStart s)
    (hdr : HdrN n input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (lay : LayTrail a ix mkts) (nav : NavHyp a ix s.slot s)
    (fresh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (shares : B1HypFull a ix s) (queue : QueueHyp a ix s.slot s) (balances : BalHyps a)
    (paymentReads : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (coreReads : 0 < (payoutOfFull a ix s).toNat →
      StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s))
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧ 1 ≤ mkts.length ∧
      WithdrawPostFull a ix s v
        (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) := by
  exact vault_withdraw_open_lp_of_core_op7 input a mkts ix progId s ⟨spot.lower, spot.upper⟩
    spot.withdrawSafety hdr room align lay nav fresh shares queue balances paymentReads coreReads opcode

/-- The legacy memory-only CPI marshaler does not inherit the caller's Clock sysvar. -/
theorem marshaled_slot_zero {program : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState}
    (marshal : marshalCpiCalleeState program mem inv = some cs) : cs.slot = 0 := by
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith at marshal
  split at marshal
  · cases marshal
    rfl
  · contradiction

/-- Consequently, the required open-opcode-7 read certificate requires every active open leg's
    serialized refresh slot to be zero. This is a restriction of the legacy handler. -/
theorem open_op7_refresh_slot_zero {program : Pubkey} {u cs : SvmState}
    {inv : CpiInvocation} {amount j : UInt64}
    (marshal : marshalCpiCalleeState program u.mem inv = some cs)
    (facts : OpenOp7CalleeFacts u inv amount cs) (bound : j.toNat < 8)
    (active : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).active ≠ 0)
    (nonflat : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).side ≠ SIDE_FLAT) :
    (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).lastRefreshSlot = 0 := by
  rcases facts.fresh.fresh j bound with inactive | flat | live
  · exact False.elim (active inactive)
  · exact False.elim (nonflat flat)
  · obtain ⟨m, _, _, _, _, _, _, _, _, refresh, _⟩ := live
    exact refresh.trans (marshaled_slot_zero marshal)

/-- A receipt produced by a non-overflowing request with positive delay cannot have unlock slot zero. -/
theorem requested_unlock_positive {r : ReqAccs} {ix : LeanSVM.ByteSlice} {s0 s1 : SvmState}
    (requestReads : ReqHyp r ix s0) (post : ReqPost r ix s0 s1)
    (delay : 0 < s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots)) :
    0 < s1.readU64 (AccountView.dataPtr r.receipt + PvRecOff.withdrawUnlockSlot) := by
  rw [post.2.2.2.1]
  apply UInt64.lt_iff_toNat_lt.mpr
  rw [u64_add_toNat_noWrap requestReads.fitUnlock]
  have positive := UInt64.lt_iff_toNat_lt.mp delay
  change 0 < s0.slot.toNat + (s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots)).toNat
  change 0 < (s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots)).toNat at positive
  omega

/-- A genuinely matured positive-delay receipt has a positive unlock slot. If CPI preserves the
    open leg's caller refresh slot, that receipt cannot satisfy the legacy Core read certificate. -/
theorem positive_unlock_incompatible_with_legacy_open_op7
    {program : Pubkey} {u cs : SvmState} {inv : CpiInvocation} {amount j slot unlock : UInt64}
    (marshal : marshalCpiCalleeState program u.mem inv = some cs)
    (facts : OpenOp7CalleeFacts u inv amount cs) (bound : j.toNat < 8)
    (active : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).active ≠ 0)
    (nonflat : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).side ≠ SIDE_FLAT)
    (refresh : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).lastRefreshSlot = slot)
    (positive : 0 < unlock) (matured : unlock ≤ slot) : False := by
  have zero : slot = 0 := refresh.symm.trans (open_op7_refresh_slot_zero marshal facts bound active nonflat)
  rw [zero] at matured
  have lower := UInt64.lt_iff_toNat_lt.mp positive
  have upper := UInt64.le_iff_toNat_le.mp matured
  change 0 < unlock.toNat at lower
  change unlock.toNat ≤ 0 at upper
  omega

/-- Apply the clock obstruction directly to a receipt satisfying the real request postcondition.
    The `refresh` premise records exact preservation of the caller-fresh leg across marshaling. -/
theorem requested_delayed_open_op7_incompatible
    {r : ReqAccs} {ix : LeanSVM.ByteSlice} {s0 s1 u cs : SvmState}
    {program : Pubkey} {inv : CpiInvocation} {amount j slot : UInt64}
    (requestReads : ReqHyp r ix s0) (post : ReqPost r ix s0 s1)
    (delay : 0 < s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots))
    (marshal : marshalCpiCalleeState program u.mem inv = some cs)
    (facts : OpenOp7CalleeFacts u inv amount cs) (bound : j.toNat < 8)
    (active : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).active ≠ 0)
    (nonflat : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).side ≠ SIDE_FLAT)
    (refresh : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).lastRefreshSlot = slot)
    (matured : s1.readU64 (AccountView.dataPtr r.receipt + PvRecOff.withdrawUnlockSlot) ≤ slot) : False := by
  exact positive_unlock_incompatible_with_legacy_open_op7 marshal facts bound active nonflat refresh
    (requested_unlock_positive requestReads post delay) matured

private def pkCore : Pubkey := ⟨100, 0, 0, 0⟩
private def pkDex : Pubkey := ⟨101, 0, 0, 0⟩
private def pkMarket : Pubkey := ⟨102, 0, 0, 0⟩
private def pkOwner : Pubkey := ⟨103, 0, 0, 0⟩
private def pkDest : Pubkey := ⟨104, 0, 0, 0⟩
private def pkMint : Pubkey := ⟨105, 0, 0, 0⟩
private def pkReceipt : Pubkey := ⟨106, 0, 0, 0⟩
private def pkVault : Pubkey := ⟨107, 0, 0, 0⟩
private def pkPortfolio : Pubkey := ⟨108, 0, 0, 0⟩
private def pkAmm : Pubkey := ⟨109, 0, 0, 0⟩
private def pkMatcher : Pubkey := ⟨110, 0, 0, 0⟩
private def pkFeed : Pubkey := ⟨111, 0, 0, 0⟩
private def pkFeedOwner : Pubkey := ⟨112, 0, 0, 0⟩
private def pkPv : Pubkey := ⟨201, 0, 0, 0⟩
private def pkTokenVault : Pubkey :=
  ⟨11267170378617438388, 10543857819829831814, 17078339113764362306, 6863667260965273150⟩
private def pkAuth : Pubkey :=
  ⟨5559518776992631330, 686612855286280691, 14459653417167796088, 11332368465602039124⟩

private def dataImage (words : List (UInt64 × UInt64 × Nat)) (keys : List (UInt64 × Pubkey))
    (n : Nat) : UInt8 :=
  match keys.find? (fun kv => kv.1.toNat ≤ n && n < kv.1.toNat + 32) with
  | some kv => pubkeyByte kv.2 (n - kv.1.toNat)
  | none =>
    match words.find? (fun kv => kv.1.toNat ≤ n && n < kv.1.toNat + kv.2.2) with
    | some kv => u64Byte kv.2.1 (n - kv.1.toNat)
    | none => 0

private def dexImage : Nat → UInt8 :=
  dataImage [(DexOff.magic, MAGIC_DEX.toUInt64, 4), (DexOff.decimals, 6, 1),
    (DexOff.totalCapital, 2000, 8), (DexOff.vaultBalance, 2000, 8),
    (DexOff.totalInsurance, 0, 8), (DexOff.totalBuffer, 0, 8)]
    [(DexOff.quoteMint, pkMint), (DexOff.vaultPda, pkTokenVault)]
private def tokImage (auth : Pubkey) (bal : UInt64) : Nat → UInt8 :=
  dataImage [(64, bal, 8), (108, 1, 1)] [(0, pkMint), (32, auth)]
private def mintImage : Nat → UInt8 := dataImage [(44, 6, 1), (45, 1, 1)] []
private def vaultImage : Nat → UInt8 :=
  dataImage [(PvOff.magic, MAGIC_PVAULT.toUInt64, 4), (PvOff.pdaBump, 3, 1),
    (PvOff.totalShares, 2000, 8), (PvOff.withdrawDelaySlots, 10, 8),
    (PvOff.totalPendingShares, 1, 8)]
    [(PvOff.percProg, pkCore), (PvOff.dex, pkDex), (PvOff.vaultPortfolio, pkPortfolio), (PvOff.allowedMatcherProg,
      pkMatcher)]
private def pvReceiptImage : Nat → UInt8 :=
  dataImage [(PvRecOff.magic, MAGIC_PVREC.toUInt64, 4), (PvRecOff.shares, 100, 8),
    (PvRecOff.pendingWithdrawShares, 1, 8), (PvRecOff.withdrawRequestSlot, 80, 8),
    (PvRecOff.withdrawUnlockSlot, 90, 8), (PvRecOff.exitCapPayout, 1, 8)]
    [(PvRecOff.vault, pkVault), (PvRecOff.owner, pkOwner)]
private def portfolioImage : Nat → UInt8 :=
  dataImage [(PflOff.magic, MAGIC_PORTFOLIO.toUInt64, 4), (PflOff.capital, 2000, 8),
    (PflOff.totalIm, 1, 8), (PflOff.totalMm, 1, 8), (PflOff.totalLockedMm, 1, 8),
    (PflOff.legCount, 1, 1), (144 + LegOff.active, 1, 1), (144 + LegOff.side, 1, 1),
    (144 + LegOff.postOracle, 1, 1), (144 + LegOff.rawBasis, 1, 8),
    (144 + LegOff.cachedMm, 1, 8), (144 + LegOff.cachedIm, 1, 8),
    (144 + LegOff.lastRefreshSlot, 100, 8), (144 + LegOff.lockedMm, 1, 8)]
    [(PflOff.dex, pkDex), (PflOff.owner, pkAuth), (PflOff.matcherCtx, pkAmm), (144 + LegOff.market, pkMarket)]

private def marketImage : Nat → UInt8 :=
  dataImage [(MktOff.magic, MAGIC_MARKET.toUInt64, 4),
    (MktOff.markPrice, 1000000, 8), (MktOff.lastOracleSlot, 100, 8),
    (MktOff.oiLong, 1, 8), (MktOff.rawBasisLong, 1, 8),
    (MktOff.imBps, 10000, 8), (MktOff.mmBps, 10000, 8), (MktOff.minMm, 1, 8)]
    [(MktOff.dex, pkDex)]
private def ammImage : Nat → UInt8 :=
  dataImage [(0, MAGIC_MRET.toUInt64, 4), (OracleAmmMatcher.AmmOff.allowedCount, 1, 1),
    (OracleAmmMatcher.AmmOff.slotsBase + OracleAmmMatcher.AmmSlotOff.feedType, 1, 1)]
    [(OracleAmmMatcher.AmmOff.slotsBase + OracleAmmMatcher.AmmSlotOff.feedAccount, pkFeed),
      (OracleAmmMatcher.AmmOff.slotsBase + OracleAmmMatcher.AmmSlotOff.feedOwner, pkFeedOwner)]
private def feedImage : Nat → UInt8 :=
  dataImage [(0, OracleAdapter.DISC_PYTH_V2, 8), (OracleAdapter.PythOff.verLevel, 1, 1),
    (OracleAdapter.PythOff.price, 1, 8), (OracleAdapter.PythOff.postedSlot, 100, 8)] []

private structure FixtureAcc where
  spec : SerializedAccSpec
  data : Nat → UInt8
private def fixtureAcc (key owner : Pubkey) (len : UInt64) (data : Nat → UInt8 := fun _ => 0)
    (signer : UInt8 := 0) : FixtureAcc :=
  ⟨{ key, owner, dataLen := len, lamports := 1000, isSigner := signer, isWritable := 1 }, data⟩
private def pvAccounts : List FixtureAcc :=
  [fixtureAcc pkVault pkPv PvOff.size vaultImage, fixtureAcc pkReceipt pkPv PvRecOff.size pvReceiptImage,
    fixtureAcc pkOwner systemProgId 0 (fun _ => 0) 1,
    fixtureAcc pkDest splTokenProgId 165 (tokImage pkOwner 100), fixtureAcc pkDex pkCore DexOff.size dexImage,
    fixtureAcc pkPortfolio pkCore PflOff.size portfolioImage, fixtureAcc pkAuth systemProgId 0,
    fixtureAcc pkMint splTokenProgId 82 mintImage,
    fixtureAcc pkTokenVault splTokenProgId 165 (tokImage pkTokenVault 2000),
    fixtureAcc splTokenProgId systemProgId 0, fixtureAcc pkCore systemProgId 0,
    fixtureAcc pkMarket pkCore MktOff.size marketImage,
    fixtureAcc pkAmm pkMatcher OracleAmmMatcher.AmmOff.size ammImage,
    fixtureAcc pkFeed pkFeedOwner OracleAdapter.PythOff.minSize feedImage]
private def fixtureSpecs (accs : List FixtureAcc) : List SerializedAccSpec := accs.map (·.spec)
private def fixtureByte (a : FixtureAcc) (rel : Nat) : UInt8 :=
  cpiSlotByte (fun p => a.data p.toNat) a.spec ⟨0, 0, 0, a.spec.dataLen, 0, 0, false, false⟩ rel

private abbrev witnessAcc (k : Nat) : AccountView :=
  match k with
  | 0 => 17179869192
  | 1 => 17179879832
  | 2 => 17179890320
  | 3 => 17179900656
  | 4 => 17179911160
  | 5 => 17179921632
  | 6 => 17179932944
  | 7 => 17179943280
  | 8 => 17179953704
  | 9 => 17179964208
  | 10 => 17179974544
  | 11 => 17179984880
  | 12 => 17179995680
  | 13 => 17180007872
  | _ => 17180018344
private def witnessMem (addr : Ptr) : UInt8 :=
  let n := addr.toNat
  if n < 17179869184 then 0
  else if n < 17179869192 then u64Byte 14 (n - 17179869184)
  else if n < 17179879832 then
    fixtureByte (pvAccounts[0]'(by decide)) (n - 17179869192)
  else if n < 17179890320 then
    fixtureByte (pvAccounts[1]'(by decide)) (n - 17179879832)
  else if n < 17179900656 then
    fixtureByte (pvAccounts[2]'(by decide)) (n - 17179890320)
  else if n < 17179911160 then
    fixtureByte (pvAccounts[3]'(by decide)) (n - 17179900656)
  else if n < 17179921632 then
    fixtureByte (pvAccounts[4]'(by decide)) (n - 17179911160)
  else if n < 17179932944 then
    fixtureByte (pvAccounts[5]'(by decide)) (n - 17179921632)
  else if n < 17179943280 then
    fixtureByte (pvAccounts[6]'(by decide)) (n - 17179932944)
  else if n < 17179953704 then
    fixtureByte (pvAccounts[7]'(by decide)) (n - 17179943280)
  else if n < 17179964208 then
    fixtureByte (pvAccounts[8]'(by decide)) (n - 17179953704)
  else if n < 17179974544 then
    fixtureByte (pvAccounts[9]'(by decide)) (n - 17179964208)
  else if n < 17179984880 then
    fixtureByte (pvAccounts[10]'(by decide)) (n - 17179974544)
  else if n < 17179995680 then
    fixtureByte (pvAccounts[11]'(by decide)) (n - 17179984880)
  else if n < 17180007872 then
    fixtureByte (pvAccounts[12]'(by decide)) (n - 17179995680)
  else if n < 17180018344 then
    fixtureByte (pvAccounts[13]'(by decide)) (n - 17180007872)
  else if n < 17180018352 then u64Byte 9 (n - 17180018344)
  else if n == 17180018352 then 3
  else if n < 17180018361 then u64Byte 1 (n - 17180018353)
  else if n < 17180018393 then pubkeyByte pkPv (n - 17180018361)
  else 0

private def witnessState : SvmState :=
  { mem := witnessMem, stackSp := STACK_MEM_HI, slot := 100, callerProgramId := pubkeyToBytes pkPv,
    cpiHandler := calleeLinkedProgramCpiHandler pkCore (coreDispatchAtSlot 100) defaultCpiHandler,
    linkedCalleeProgs := [pubkeyToBytes pkCore] }

private def witnessAccs : Accs :=
  ⟨witnessAcc 0, witnessAcc 1, witnessAcc 2, witnessAcc 3, witnessAcc 4, witnessAcc 5,
    witnessAcc 6, witnessAcc 7, witnessAcc 8, witnessAcc 9, witnessAcc 10⟩

private abbrev pendingWord : Ptr := (witnessAcc 0).dataPtr + PvOff.totalPendingShares
private abbrev PendingFrame (t : SvmState) :=
  MemStackOr witnessState t (fun x => inSpan pendingWord 8 x)

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) := by
  unfold inAccMem
  infer_instance
private instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) := by
  unfold spansDisjoint
  infer_instance

private theorem pending_clear {p n : UInt64} (h : spansDisjoint pendingWord 8 p n) :
    LeanSVM.Verify.WireAuto.CpiBufAuto.Avoids p n (fun x => inSpan pendingWord 8 x) := by
  intro x hx hw
  exact not_inSpan_of_spansDisjoint h hx hw

private theorem pending_r8 {t : SvmState} (h : PendingFrame t) (p : Ptr)
    (mem : inAccMem p 1) (clear : spansDisjoint pendingWord 8 p 1) :
    t.readU8 p = witnessState.readU8 p :=
  LeanSVM.Verify.WireAuto.CpiBufAuto.readU8_outside_writes h mem (pending_clear clear)
private theorem pending_r32 {t : SvmState} (h : PendingFrame t) (p : Ptr)
    (mem : inAccMem p 4) (clear : spansDisjoint pendingWord 8 p 4) :
    t.readU32 p = witnessState.readU32 p :=
  LeanSVM.Verify.WireAuto.CpiBufAuto.readU32_outside_writes h mem (pending_clear clear)
private theorem pending_r64 {t : SvmState} (h : PendingFrame t) (p : Ptr)
    (mem : inAccMem p 8) (clear : spansDisjoint pendingWord 8 p 8) :
    t.readU64 p = witnessState.readU64 p :=
  LeanSVM.Verify.WireAuto.CpiBufAuto.readU64_outside_writes h mem (pending_clear clear)
private theorem pending_rk {t : SvmState} (h : PendingFrame t) (p : Ptr)
    (mem : inAccMem p 32) (clear : spansDisjoint pendingWord 8 p 32) :
    readPubkey t p = readPubkey witnessState p :=
  LeanSVM.Verify.WireAuto.CpiBufAuto.readPubkey_outside_writes h mem (pending_clear clear)

private theorem fixture_key_ok {p q : Ptr} {s : SvmState} (h : readPubkey s p = readPubkey s q) :
    pubkeyEq p q s = .ok true s := by
  apply (pubkeyEq_ok_iff ..).mpr
  exact ⟨by simp [h], rfl⟩

private theorem fixture_market {w : SvmState} (h : PendingFrame w) :
    MarketValid (witnessAcc 0).dataPtr (witnessAcc 10) (witnessAcc 11) w := by
  constructor
  · rw [pending_r8 h _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [pending_rk h _ (by decide +kernel) (by decide +kernel),
      pending_rk h _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [pending_r64 h _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [pending_r32 h _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [pending_rk h _ (by decide +kernel) (by decide +kernel),
      pending_rk h _ (by decide +kernel) (by decide +kernel)]
    decide +kernel

private theorem fixture_active {w : SvmState} (h : PendingFrame w) :
    ActiveAligned (witnessAcc 0).dataPtr (witnessAcc 12).dataPtr (witnessAcc 10) (witnessAcc 11) (witnessAcc 13)
      100 0 true w 0 1000000 0 := by
  have r8 (p : Ptr) (mem : inAccMem p 1) (clear : spansDisjoint pendingWord 8 p 1) := pending_r8 h p mem clear
  have r32 (p : Ptr) (mem : inAccMem p 4) (clear : spansDisjoint pendingWord 8 p 4) := pending_r32 h p mem clear
  have r64 (p : Ptr) (mem : inAccMem p 8) (clear : spansDisjoint pendingWord 8 p 8) := pending_r64 h p mem clear
  have rk (p : Ptr) (mem : inAccMem p 32) (clear : spansDisjoint pendingWord 8 p 32) := pending_rk h p mem clear
  refine ⟨fixture_market h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r8 _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [r8 _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · intro impossible
    cases impossible
  · rw [r8 _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [r64 _ (by decide +kernel) (by decide +kernel), r8 _ (by decide +kernel) (by decide +kernel)]
    have mid : witnessState.readU64 (AccountView.dataPtr (witnessAcc 11) + MktOff.marketId) = 0 := by decide +kernel
    have cnt : (witnessState.readU8 ((witnessAcc 12).dataPtr + OracleAmmMatcher.AmmOff.allowedCount)).toUInt64 = 1 := by
      decide +kernel
    rw [mid, cnt, OracleAmmMatcher.findAmmMarketSlotLoop]
    simp only [show (0 : UInt64) < 1 from by decide +kernel, ↓reduceDIte]
    have allowed : w.readU64 ((witnessAcc 12).dataPtr + (OracleAmmMatcher.AmmOff.allowedMarkets + 0 * 8)) = 0 := by
      rw [r64 _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    simp only [loadU64, rawLoadU64, allowed, Bind.bind, SolanaM.bind, beq_self_eq_true,
      ↓reduceIte, Pure.pure, SolanaM.pure]
  · rw [r8 _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [r8 _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · dsimp only
    have ft : w.readU8 (pvAmmSlotPtr (witnessAcc 12).dataPtr 0 + OracleAmmMatcher.AmmSlotOff.feedType) = 1 := by
      rw [r8 _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    have flags : w.readU8 (pvAmmSlotPtr (witnessAcc 12).dataPtr 0 + OracleAmmMatcher.AmmSlotOff.flags) = 0 := by
      rw [r8 _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    have age : w.readU64 (pvAmmSlotPtr (witnessAcc 12).dataPtr 0 + OracleAmmMatcher.AmmSlotOff.maxFeedAge) = 0 := by
      rw [r64 _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    have key := fixture_key_ok (p := AccountView.keyPtr (witnessAcc 13))
      (q := pvAmmSlotPtr (witnessAcc 12).dataPtr 0 + OracleAmmMatcher.AmmSlotOff.feedAccount)
      (by rw [rk _ (by decide +kernel) (by decide +kernel), rk _ (by decide +kernel) (by decide +kernel)]
          decide +kernel)
    have owner := fixture_key_ok (p := AccountView.ownerPtr (witnessAcc 13))
      (q := pvAmmSlotPtr (witnessAcc 12).dataPtr 0 + OracleAmmMatcher.AmmSlotOff.feedOwner)
      (by rw [rk _ (by decide +kernel) (by decide +kernel), rk _ (by decide +kernel) (by decide +kernel)]
          decide +kernel)
    have len : w.readU64 ((witnessAcc 13) + ABI.accDataLenOffset) = 133 := by
      rw [r64 _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    have disc : w.readU64 (AccountView.dataPtr (witnessAcc 13) + 0) = OracleAdapter.DISC_PYTH_V2 := by
      rw [r64 _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    have ver : w.readU8 (AccountView.dataPtr (witnessAcc 13) + OracleAdapter.PythOff.verLevel) = 1 := by
      rw [r8 _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    have price : w.readU64 (AccountView.dataPtr (witnessAcc 13) + OracleAdapter.PythOff.price) = 1 := by
      rw [r64 _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    have conf : w.readU64 (AccountView.dataPtr (witnessAcc 13) + OracleAdapter.PythOff.conf) = 0 := by
      rw [r64 _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    have expo : w.readU32 (AccountView.dataPtr (witnessAcc 13) + OracleAdapter.PythOff.expo) = 0 := by
      rw [r32 _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    have time : w.readU64 (AccountView.dataPtr (witnessAcc 13) + OracleAdapter.PythOff.publishTime) = 0 := by
      rw [r64 _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    have slot : w.readU64 (AccountView.dataPtr (witnessAcc 13) + OracleAdapter.PythOff.postedSlot) = 100 := by
      rw [r64 _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    rw [ft, flags, age]
    unfold OracleAdapter.parseOracleFeed
    simp only [UInt64.add_zero] at disc
    simp [key, owner, AccountView.dataLen, loadU64, loadU32, loadU8,
      rawLoadU64, rawLoadU32, rawLoadU8, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
      SolanaM.require, len, disc, ver, price, conf, expo, time, slot,
      OracleAdapter.FEED_CUSTOM, OracleAdapter.FEED_PYTH_V2, OracleAdapter.PythOff.minSize,
      show OracleAdapter.pow10Loop 1 6 = 1000000 from by decide +kernel, MAX_PRICE]
  · rw [r64 _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [r64 _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [r64 _ (by decide +kernel) (by decide +kernel)]
    decide +kernel


private theorem fixture_next {w : SvmState} (h : PendingFrame w)
    (k : Nat) (sz : UInt64)
    (nd : witnessState.readU8 (witnessAcc k) = ABI.nonDupMarker)
    (len : witnessState.readU64 (witnessAcc k + ABI.accDataLenOffset) = sz)
    (mem8 : inAccMem (witnessAcc k) 1)
    (clear8 : spansDisjoint pendingWord 8 (witnessAcc k) 1)
    (mem64 : inAccMem (witnessAcc k + ABI.accDataLenOffset) 8)
    (clear64 : spansDisjoint pendingWord 8 (witnessAcc k + ABI.accDataLenOffset) 8) :
    AccountView.nextCursor (witnessAcc k) w =
      .ok (witnessAcc k + ((sz + ABI.accStrideRoundAdd) &&& ABI.align8Mask)) w := by
  have n := (pending_r8 h _ mem8 clear8).trans nd
  have l := (pending_r64 h _ mem64 clear64).trans len
  simp only [AccountView.nextCursor, rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind,
    n, l, beq_self_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure]

private theorem fixture_header {w : SvmState} (h : PendingFrame w) :
    OpenHeader (witnessAcc 0).dataPtr (witnessAcc 5) (witnessAcc 12) w := by
  constructor
  · rw [pending_r64 h _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [pending_r8 h _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [pending_rk h _ (by decide +kernel) (by decide +kernel),
      pending_rk h _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [pending_rk h _ (by decide +kernel) (by decide +kernel),
      pending_rk h _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [pending_r64 h _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [pending_r32 h _ (by decide +kernel) (by decide +kernel)]
    decide +kernel

private theorem fixture_spot :
    SpotAlignedReads witnessAccs [witnessAcc 11] [witnessAcc 13] 14
      (witnessAcc 12) (witnessAcc 13) witnessState := by
  refine ⟨by decide, by decide, rfl, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ h => fixture_header h
  · intro w h
    rw [pending_rk h _ (by decide +kernel) (by decide +kernel),
      pending_rk h _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · intro w h
    rw [pending_r64 h _ (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · intro w h
    refine ⟨rfl, by decide +kernel, witnessAcc 12, ?_, rfl⟩
    exact fixture_next h 11 MktOff.size (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro w h
    exact fixture_next h 12 OracleAmmMatcher.AmmOff.size (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro w h
    refine ⟨rfl, by decide +kernel, witnessAcc 14, ?_, trivial⟩
    exact fixture_next h 13 OracleAdapter.PythOff.minSize (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro w h plain j t localRun
    have frame : PendingFrame t := h.trans_same (localRun.frame.weaken (fun _ bad => bad.elim))
    have clocks : w.slot = 100 ∧ w.unixTimestamp = 0 := by
      obtain ⟨memory, stackPtr, rfl⟩ := plain
      exact ⟨rfl, rfl⟩
    change PairAccepted _ _ _ _ _ _ _ _ _ ∧ True
    rw [clocks.1, clocks.2]
    exact ⟨Or.inl ⟨0, 1000000, 0, fixture_active frame, by decide +kernel⟩, trivial⟩

/-- The concrete positive-slot open fixture passes the spot guard by its read-level sufficiency proof. -/
theorem open_delayed_fixture_withdrawSafety :
    WithdrawSafety witnessAccs [witnessAcc 11] 14 witnessState :=
  fixture_spot.withdrawSafety

/-- Exact initial values: a positive delay, matured queued receipt, and a same-slot active open leg. -/
theorem open_delayed_fixture_initial_values :
    witnessState.slot = 100 ∧
    witnessState.readU64 ((witnessAcc 0).dataPtr + PvOff.withdrawDelaySlots) = 10 ∧
    witnessState.readU64 ((witnessAcc 1).dataPtr + PvRecOff.withdrawRequestSlot) = 80 ∧
    witnessState.readU64 ((witnessAcc 1).dataPtr + PvRecOff.withdrawUnlockSlot) = 90 ∧
    witnessState.readU64 ((witnessAcc 1).dataPtr + PvRecOff.pendingWithdrawShares) = 1 ∧
    witnessState.readU64 ((witnessAcc 5).dataPtr + PflOff.totalIm) = 1 ∧
    (Leg.read witnessState ((witnessAcc 5).dataPtr + 144)).active = 1 ∧
    (Leg.read witnessState ((witnessAcc 5).dataPtr + 144)).side = SIDE_LONG ∧
    (Leg.read witnessState ((witnessAcc 5).dataPtr + 144)).lastRefreshSlot = witnessState.slot ∧
    (Market.read witnessState (witnessAcc 11).dataPtr).status = STATUS_ACTIVE := by
  decide +kernel

/-- The fixture installs the clock-propagated wrapper around compiled Core. -/
theorem open_delayed_fixture_handler :
    witnessState.cpiHandler = calleeLinkedProgramCpiHandler (accKey witnessState witnessAccs.percProg)
      (coreDispatchAtSlot witnessState.slot) defaultCpiHandler := by
  have key : accKey witnessState witnessAccs.percProg = pkCore := by decide +kernel
  rw [key]
  rfl

end Percolator.Verify.TypedVaultOpenDelayedWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultOpenDelayedWitness."
