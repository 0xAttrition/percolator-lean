/-
  Percolator.Verify.TypedLiqMultiLegMode1
  Closes Issue #103 (Part 2): constructive multi-leg Mode 1 (keeper-takeover) liquidation existence from
  portfolio `equity < maintenance margin` across all 8 leg slots, with sibling legs on the target market
  and on trailing markets preserved, and a concrete two-market two-leg witness.
-/
import Percolator.Verify.TypedLiqMultiLegExists
import Percolator.Verify.TypedLiqMode1Chain

namespace Percolator.Verify.TypedLiqMultiLegMode1

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Helpers Percolator.Verify.TypedLiqMode1Exists
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedLiqMultiLegExists
open LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness LeanSVM.Input
open LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto.CpiBufAuto

/-! ### 1. Mode 1 Freshness Prefix With Trailing Markets After the Keeper Accounts -/

/-- Mode 1 freshness prefix: the keeper portfolio and owner cursors, then `nAcc - 9` trailing markets. -/
def multiLegMode1Setup (mkt : AccountView) (pid : Ptr) (tokProg : AccountView)
    (nAcc : UInt64) : SolanaM Ptr := do
  let arr ← stackAlloc 8
  storeU64 arr 0 mkt
  SolanaM.require (nAcc >= 9) Err.notEnoughAccountKeys
  let lpTmp ← AccountView.nextCursor tokProg
  let loTmp ← AccountView.nextCursor lpTmp
  let tc := if nAcc > 9 then nAcc - 9 else 0
  let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
  let ctx ← stackAlloc 40
  storeU64 ctx 0 pid
  storeU64 ctx 8 arr
  storeU64 ctx 16 1
  storeU64 ctx 24 ts
  storeU64 ctx 32 tc
  pure ctx

/-- The Mode 1 remainder after the target settle. -/
def multiLegMode1Next (dex mkt victim liqTok mint vault tokProg : AccountView) (pid : Ptr)
    (nAcc rawB nM : UInt64) (side : UInt8) (slot mid i : UInt64) : SolanaM Unit := do
  let ctx ← multiLegMode1Setup mkt pid tokProg nAcc
  checkAllLegsFreshLoop (AccountView.dataPtr victim) ctx slot 0 false
  TypedLiqPhases.liqPostFresh dex mkt victim liqTok mint vault tokProg
    (legPtrAt (AccountView.dataPtr victim) i) 0 rawB 0 0 0 nM 0 1 side
    (TypedLiqPhases.liqTail dex mkt victim tokProg pid nAcc 0 1 side rawB slot mid ctx i)

theorem multiLeg_mode1_setup {mkt : AccountView} {pid : Ptr} {tp kp ko : AccountView}
    {nAcc trailStart : UInt64} {t : SvmState} (room : StackRoom t 49)
    (hn : decide (nAcc ≥ 9) = true)
    (cur : ∀ X, MemStackOr t X (fun _ => False) → AccountView.nextCursor tp X = .ok kp X ∧
      AccountView.nextCursor kp X = .ok ko X ∧
      (if (if nAcc > 9 then nAcc - 9 else 0) > 0 then AccountView.nextCursor ko else pure 0) X =
        .ok trailStart X) :
    multiLegMode1Setup mkt pid tp nAcc t =
      .ok (freshSetupState mkt pid trailStart (if nAcc > 9 then nAcc - 9 else 0) t).stackSp
        (freshSetupState mkt pid trailStart (if nAcc > 9 then nAcc - 9 else 0) t) := by
  have lo := room.1
  have hi := room.2
  change t.stackSp.toNat ≤ 12884901888 at hi
  have an : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
    change 8 ≤ _
    omega)
  have mem : MemStackOr t (({ t with stackSp := t.stackSp - 8 }).writeU64 (t.stackSp - 8) mkt)
      (fun _ => False) :=
    stackOnly_writeU64 (s := t) (a := t.stackSp - 8) mkt (by
      change (t.stackSp - 8).toNat + 8 ≤ 12884901888
      omega)
  obtain ⟨c1, c2, c3⟩ := cur _ mem
  unfold multiLegMode1Setup
  have a8 := alloc_ok t 8 8 (by decide)
  have a40 := alloc_ok (({ t with stackSp := t.stackSp - 8 }).writeU64 (t.stackSp - 8) mkt) 40 40
    (by decide)
  have st (s : SvmState) (q o v : UInt64) : storeU64 q o v s = .ok () (s.writeU64 (q + o) v) :=
    (storeU64_ok_iff ..).mpr rfl
  refine bind_step a8 (bind_step (st _ _ 0 _) (bind_step (guard hn)
    (bind_step (by simpa only [u64_add_0] using c1) (bind_step (by simpa only [u64_add_0] using c2) ?_))))
  dsimp only
  by_cases htc : (if nAcc > 9 then nAcc - 9 else 0) > 0
  · simp only [htc, ↓reduceIte] at c3 ⊢
    refine bind_step c3 (bind_step a40 ?_)
    simp only [st, Bind.bind, SolanaM.bind, pure, SolanaM.pure, freshSetupState, u64_add_0,
      writeU64_stackSp]
  · simp only [htc, ↓reduceIte] at c3 ⊢
    refine bind_step c3 (bind_step a40 ?_)
    simp only [st, Bind.bind, SolanaM.bind, pure, SolanaM.pure, freshSetupState, u64_add_0,
      writeU64_stackSp]

/-! ### 2. Multi-Leg Mode 1 Conditions and Exact Postcondition -/

/-- Multi-leg Mode 1 (keeper takeover) preconditions tied to Core's `equity < mm`
(`portfolioEquityNat < portfolioMmNat` across all 8 leg slots) under `PortfolioMarginCoherent`.
The victim holds `2 ≤ activeLegCount` open legs: the liquidated target leg `i` and sibling legs that cover
their own cached maintenance margin (`sibCovered`) and are fresh on the target market or on `nAcc - 9`
trailing markets (Core's Mode 1 layout needs `nAcc ≥ 9`: the nine base accounts, then the trailing markets).
Liquidatability is derived from `equityBreach` alone (no independent shortfall or underwater premise). -/
structure MultiLegMode1Conditions (input : Ptr) (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  liqTok : AccountView
  mint : AccountView
  vault : AccountView
  tokProg : AccountView
  kp : AccountView
  ko : AccountView
  ix : LeanSVM.ByteSlice
  pid : Ptr
  sIn : SvmState
  nAcc : UInt64
  trailStart : UInt64
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  HK : PortfolioHeader
  LK : Leg
  i : UInt64
  k : UInt64
  slot : UInt64
  unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s
  num : Input.numAccounts input s = .ok nAcc s
  nine : decide (nAcc ≥ 9) = true
  mode : loadOptU8 ix.ptr ix.len 1 s = .ok 1 s
  qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s
  checks : TypedLiqMode1.checkDMP dex mkt victim pid s = .ok () s
  marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s =
    .ok () s
  victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
    PErr.dexMismatch s = .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s =
    .ok () s
  statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s
  clock : Core.Kernels.getClockSlot s = .ok slot sIn
  oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn
  scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn
  marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt)
    PErr.marketMismatch sIn = .ok () sIn
  frame : TypedTradeWire3.QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr victim) (AccountView.dataPtr kp)
  idx : i.toNat < 8
  kidx : k.toNat < 8
  reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  kreads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr kp)
    (legPtrAt (AccountView.dataPtr kp) k) D M HK LK
  room : StackRoom sIn 2048
  guards : ∀ t, MemStackOr sIn t (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
    AccountView.nextCursor tokProg t = .ok kp t ∧ AccountView.nextCursor kp t = .ok ko t ∧
    (if (if nAcc > 9 then nAcc - 9 else 0) > 0 then AccountView.nextCursor ko else pure 0) t =
      .ok trailStart t ∧ TypedLiqMode1.TakerGuards dex victim kp ko pid t
  pubkeys : ∀ t, MemStackOr sIn t (TypedTradeWire3.QuadWall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
    readPubkey t (AccountView.ownerPtr mkt) = readPubkey t pid ∧
    t.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧ readPubkey t (AccountView.keyPtr mkt) = L.market
  nonzero : mkt ≠ 0
  keyValid : SpanValid (AccountView.keyPtr mkt) 32
  keyDisj : spansDisjoint (AccountView.keyPtr mkt) 32 (AccountView.dataPtr kp) PflOff.size
  mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
    inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
    ¬ Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) i) x
  mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
    SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32
  activeMarket : M.status = STATUS_ACTIVE
  magic : M.magic = MAGIC_MARKET
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  activeLeg : L.active ≠ 0
  openLeg : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  entry : L.entryK = kSideOf L M
  noPnl : L.posPnl = 0
  noCapital : H.capital = 0
  noLock : L.lockedMm = 0
  noFee : M.liqFeeBps = 0
  fits : SyncFits L M H
  mmFresh : L.cachedMm.toNat = newMarginNat L M M.mmBps
  coherent : PortfolioMarginCoherent sIn (AccountView.dataPtr victim)
  equityBreach : portfolioEquityNat sIn (AccountView.dataPtr victim) <
    portfolioMmNat sIn (AccountView.dataPtr victim)
  sibCovered : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).cachedMm.toNat ≤
      (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).lockedMm.toNat +
        (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).posPnl.toNat
  multiLeg : 2 ≤ activeLegCount sIn (AccountView.dataPtr victim)
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    let lj := Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)
    lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
    SiblingMarketAt (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      mkt pid slot trailStart (if nAcc > 9 then nAcc - 9 else 0) i j sIn
  kfree : LK.active = 0
  kocc : ∀ j : UInt64, j.toNat < k.toNat → (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active ≠ 0
  kmiss : ∀ j : UInt64, j.toNat < 8 →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).marketId ≠ M.marketId
  kother : ∀ j : UInt64, j.toNat < 8 → j ≠ k →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).side = SIDE_FLAT
  kmm : HK.totalMm.toNat + M.minMm.toNat < 2 ^ 64
  kim : HK.totalIm.toNat + M.minMm.toNat < 2 ^ 64
  kcap : HK.capital.toNat + HK.totalLockedMm.toNat < 2 ^ 64
  kcnt : M.activeLegs.toNat + 1 < 2 ^ 64
  kfits : SyncFits (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis) (bumped M) HK
  kback : newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.mmBps ≤ HK.capital.toNat
  kcover : HK.totalIm.toNat + newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side
    L.rawBasis) (bumped M) M.imBps ≤ HK.capital.toNat + HK.totalLockedMm.toNat
  parse : Input.parseIxOnly input s = .ok (nAcc, dex, ix, pid) s
  ixLen : 1 ≤ ix.len.toNat
  opcode : s.readU8 ix.ptr = 12

/-- Exact multi-leg Mode 1 outcome: the target leg is cleared (its `rawBasis` and the portfolio `totalMm`
strictly drop, `activeLegCount` drops by one), every sibling leg is untouched, the market and DEX are
unchanged, and the keeper holds the taken-over leg. -/
def MultiLegMode1Post {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s)
    (post : SvmState) : Prop :=
  let pT := AccountView.dataPtr h.victim
  let pK := AccountView.dataPtr h.kp
  let kl := creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side h.L.rawBasis
  let M' := bumped h.M
  2 ≤ activeLegCount h.sIn pT ∧ activeLegCount h.sIn pT ≤ 8 ∧
  activeLegCount post pT + 1 = activeLegCount h.sIn pT ∧
  Dex.read post (AccountView.dataPtr h.dex) = h.D ∧ Market.read post (AccountView.dataPtr h.mkt) = h.M ∧
  PortfolioHeader.read post pT =
    { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0,
               totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0 } ∧
  (PortfolioHeader.read post pT).totalMm.toNat < h.H.totalMm.toNat ∧
  Leg.read post (legPtrAt pT h.i) = zeroLeg ∧
  (Leg.read post (legPtrAt pT h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ h.i → Leg.read post (legPtrAt pT j) = Leg.read h.sIn (legPtrAt pT j)) ∧
  (∃ nM nI : UInt64, nM.toNat = newMarginNat kl M' M'.mmBps ∧ nI.toNat = newMarginNat kl M' M'.imBps ∧
    Leg.read post (legPtrAt pK h.k) =
      { kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := h.slot, bankruptMark := 0,
                postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0, lockedMm := nM }) ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ h.k → Leg.read post (legPtrAt pK j) = Leg.read h.sIn (legPtrAt pK j))

private theorem run_congr' {α : Type} {f g : SolanaM α} {s t : SvmState} {a : α}
    (eq : f = g) (run : g s = .ok a t) : f s = .ok a t := eq ▸ run

theorem multiLeg_mode1_wire_prefix {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s)
    {t post : SvmState} {nM : UInt64} {H' : PortfolioHeader} {L' : Leg}
    (settle : settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) h.i h.slot false h.sIn = .ok 0 t)
    (ct : Ctx h.sIn t (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i) h.D h.M H' L')
    (hc : H'.capital = 0) (hl : L'.lockedMm = 0) (hm : L'.cachedMm = nM) (hp : L'.posPnl = 0)
    (next : multiLegMode1Next h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.nAcc
      h.L.rawBasis nM h.L.side h.slot h.M.marketId h.i t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sideBool : (h.L.side != SIDE_FLAT) = true := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have rawBool : decide (h.L.rawBasis > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.risk)
  have idxBool : decide (h.i < MAX_LEGS) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.idx)
  have oiRun := TypedMultiMarketOutageExit.load_sideSel h.sIn (AccountView.dataPtr h.mkt) h.L.side
    Market.oiLongOff Market.oiShortOff h.M.oiLong h.M.oiShort
    (congrArg Market.oiLong h.reads.rm) (congrArg Market.oiShort h.reads.rm)
  have oiBool : decide ((if h.L.side = SIDE_LONG then h.M.oiLong else h.M.oiShort) > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.liveOi)
  unfold Core.TradeAndLiqOps.handleLiquidate
  refine bind_step h.unpack (bind_step h.num (bind_step h.mode ?_))
  refine bind_step (guard (by decide)) (bind_step h.qty (bind_step h.checks ?_))
  refine bind_step h.marketDex (bind_step h.victimDex (bind_step h.vaultMint (bind_step h.distinct ?_)))
  refine bind_step h.statusRead (bind_step (guard (by decide)) (bind_step h.clock (bind_step h.oracle ?_)))
  refine bind_step (fieldRun Market.marketId h.reads.rm) (bind_step h.scan (bind_step (guard idxBool) ?_))
  refine bind_step h.marketKey (bind_step (fieldRun Leg.side h.reads.rl)
    (bind_step (fieldRun Leg.rawBasis h.reads.rl) (bind_step (guard (by simp [sideBool, rawBool])) ?_)))
  refine bind_step oiRun (bind_step (guard oiBool) (bind_step settle ?_))
  refine bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
    (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl) ?_)))
  rw [hc, hl, hm, hp]
  refine run_congr' ?_ next
  simp (config := {decide := true}) only [multiLegMode1Next, multiLegMode1Setup,
    TypedLiqPhases.liqPostFresh, TypedLiqPhases.liqFeeThen, TypedLiqPhases.liqTail, bind_assoc, pure_bind,
    TypedLiqPhases.ite_bind_solana,
    beq_self_eq_true, ↓reduceIte, Bool.true_or, Bool.or_true, Bool.false_or, decide_false,
    UInt64.sub_self, Bool.or_self, Bool.and_self, ge_iff_le, gt_iff_lt]
  all_goals rfl

abbrev MultiLegMode1Conditions.d {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.dex
abbrev MultiLegMode1Conditions.m {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.mkt
abbrev MultiLegMode1Conditions.pK {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.kp
abbrev MultiLegMode1Conditions.pT {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.victim
abbrev MultiLegMode1Conditions.Q {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) :
    Ptr → Prop :=
  TypedTradeWire3.QuadWall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt) h.pT h.pK

/-! ### 3. Constructive Multi-Leg Mode 1 Liquidation -/

/-- Constructive multi-leg Mode 1 liquidation (`mode = 1`) with the explicit `QuadWall` frame. -/
theorem multiLeg_mode1_constructive_framed {input : Ptr} {s : SvmState}
    (h : MultiLegMode1Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode1Post h sPost ∧
      MemStackOr h.sIn sPost h.Q := by
  have qf := h.frame
  have pfT := qf.pfL
  have pfK := qf.pfS
  have fT := pfT.leg h.idx
  have fK := pfK.leg h.kidx
  have kidx := h.kidx
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have hSingleLe := coherent_single_le_totals h.coherent h.idx
  have hMmLe : h.L.cachedMm.toNat ≤ h.H.totalMm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.2.1
  have hImLe : h.L.cachedIm.toNat ≤ h.H.totalIm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.2.2
  have hTargetBreach :=
    target_breach_of_portfolio_equity_lt_mm h.coherent h.idx h.sibCovered h.equityBreach
  have hPosCachedMm : 0 < h.L.cachedMm.toNat := h.reads.rl ▸ hTargetBreach.2.1
  have hnM0 : 0 < newMarginNat h.L h.M h.M.mmBps := by
    rw [← h.mmFresh]
    exact hPosCachedMm
  obtain ⟨t, nM, nI, settle, vM, vI, ct0⟩ := settleAndRefreshLeg_open_settled_exists pfT h.idx h.slot false
    h.reads (h.room.mono (by omega)) h.activeMarket h.openLeg h.risk h.entry h.noPnl h.fits
  simp only [h.noLock, h.noCapital, lockRebal_noCap] at ct0
  have ct : Ctx h.sIn t _ _ _ (legPtrAt h.pT h.i) h.D h.M (PortfolioHeader.read t h.pT)
      (Leg.read t (legPtrAt h.pT h.i)) := ⟨ct0.rd, ct0.rm, rfl, rfl, ct0.w⟩
  have eL := ct0.rl
  have eH := ct0.rh
  generalize Leg.read t (legPtrAt h.pT h.i) = L1 at ct eL
  generalize PortfolioHeader.read t h.pT = H1 at ct eH
  have st1 : StackStep h.sIn t 56 :=
    ((TypedTradeWire1.settle_idk pfT h.idx h.slot false).run (fun _ => h.room.mono (by omega)) settle).1
  have roomT : StackRoom t 1992 := st1.room_after (h.room.mono (by omega))
  let tc : UInt64 := if h.nAcc > 9 then h.nAcc - 9 else 0
  let a := freshSetupState h.mkt h.pid h.trailStart tc t
  obtain ⟨-, nz, ast, amem⟩ := freshSetup_exists h.mkt h.pid h.trailStart tc t (roomT.mono (by omega))
  have wO : MemStackOr h.sIn t (Op17Wall h.d h.m h.pT (legPtrAt h.pT h.i)) := op17_wall_of_ctx fT ct
  have wT := quadL qf h.idx wO
  have setup : multiLegMode1Setup h.mkt h.pid h.tokProg h.nAcc t = .ok a.stackSp a :=
    multiLeg_mode1_setup (ko := h.ko) (kp := h.kp) (roomT.mono (by omega)) h.nine fun X hX => by
      obtain ⟨c1, c2, c3, -⟩ := h.guards X (wO.trans_same (hX.weaken fun _ => False.elim))
      exact ⟨c1, c2, c3⟩
  have ca := ct.stackOnly fT amem
  have roomA : StackRoom a 1944 := ast.room_after (roomT.mono (by omega))
  obtain ⟨r0, r1, r2, -, -, r3⟩ := freshSetup_reads_gen h.mkt h.pid h.trailStart tc t
    (roomT.mono (by omega))
  have wA := quadL qf h.idx (op17_wall_of_ctx fT ca)
  have pubOp (u : SvmState) (hu : MemStackOr h.sIn u (Op17Wall h.d h.m h.pT (legPtrAt h.pT h.i))) :=
    h.pubkeys u (quadL qf h.idx hu)
  have hfmFit : (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat +
      nM.toNat < 2 ^ 64 := by
    rw [vM]
    exact h.fits.2.2.2.2.2.1
  have hfiFit : (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat +
      nI.toNat < 2 ^ 64 := by
    rw [vI]
    exact h.fits.2.2.2.2.2.2.1
  have hfitT : SyncFits L1 h.M H1 := syncFits_after h.fits (by rw [eL]) (by rw [eL]) vM vI (by rw [eL])
    (by rw [eL]) (by rw [eH]) (by rw [eH]) (by
        rw [eL]
        exact Nat.zero_le _)
    (by
        rw [eH]
        simpa only [h.noCapital, UInt64.toNat_zero, Nat.zero_add] using h.fits.2.2.2.2.2.2.2.2)
  have h1Bound (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ h.i) :
      (Leg.read h.sIn (legPtrAt h.pT j)).cachedMm.toNat ≤ H1.totalMm.toNat ∧
      (Leg.read h.sIn (legPtrAt h.pT j)).cachedIm.toNat ≤ H1.totalIm.toNat ∧
      (Leg.read h.sIn (legPtrAt h.pT j)).lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 := by
    have h2 := coherent_leg_le_totals h.coherent h.idx hj hne
    have h2m : h.L.cachedMm.toNat + (Leg.read h.sIn (legPtrAt h.pT j)).cachedMm.toNat ≤
        h.H.totalMm.toNat := by
      simpa only [h.reads.rl, h.reads.rh] using h2.2.1
    have h2i : h.L.cachedIm.toNat + (Leg.read h.sIn (legPtrAt h.pT j)).cachedIm.toNat ≤
        h.H.totalIm.toNat := by
      simpa only [h.reads.rl, h.reads.rh] using h2.2.2
    have h2l : h.L.lockedMm.toNat + (Leg.read h.sIn (legPtrAt h.pT j)).lockedMm.toNat ≤
        h.H.totalLockedMm.toNat := by
      simpa only [h.reads.rl, h.reads.rh] using h2.1
    have hgm : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr (by omega)
    have hgi : h.H.totalIm ≥ h.L.cachedIm := UInt64.le_iff_toNat_le.mpr (by omega)
    have hl0 : h.L.lockedMm.toNat = 0 := by
      rw [h.noLock]
      rfl
    rw [eH]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfmFit, ite_eq_left hgm, UInt64.toNat_sub_of_le _ _ hgm]
      omega
    · dsimp only
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfiFit, ite_eq_left hgi, UInt64.toNat_sub_of_le _ _ hgi]
      omega
    · dsimp only
      omega
    · dsimp only
      rw [UInt64.toNat_zero, Nat.zero_add]
      exact h.H.totalLockedMm.toNat_lt
  have hTargetSup : ∀ u, Below a u (fun _ => False) →
      Nonempty (SuppliedLiveLeg h.pT (legPtrAt h.pT h.i) a.stackSp h.slot u) := by
    intro u hb
    have aspLt : a.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have r2 := roomA.2
      change a.stackSp.toNat ≤ 12884901888 at r2
      exact r2
    have wAu : MemStackOr a u (fun _ => False) := MemBelowSpOr.to_memStackOr hb.1 aspLt
    have wU : MemStackOr h.sIn u (Op17Wall h.d h.m h.pT (legPtrAt h.pT h.i)) :=
      (wO.trans_same (amem.weaken fun _ => False.elim)).trans_same (wAu.weaken fun _ hf => hf.elim)
    have cu := ca.stackOnly fT wAu
    obtain ⟨own, sz, mkey⟩ := pubOp u wU
    have r1A : 208 ≤ t.stackSp.toNat := (roomT.mono (by omega)).1
    have r2A : t.stackSp.toNat ≤ 12884901888 := roomT.2
    have aspEq : a.stackSp = t.stackSp - 8 - 40 := by simp only [a, freshSetupState, writeU64_stackSp]
    have tsp : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
      change 8 ≤ _
      omega)
    have aspN : a.stackSp.toNat = t.stackSp.toNat - 48 := by
      have h1 : (t.stackSp - 8 - 40).toNat = (t.stackSp - 8).toNat - 40 := u64_sub_toNat_noWrap (by
        change 40 ≤ (t.stackSp - 8).toNat
        omega)
      rw [aspEq, h1]
      omega
    have cell (o : UInt64) (ho : o.toNat ≤ 40) : u.readU64 (a.stackSp + o) = a.readU64 (a.stackSp + o) := by
      have add : (a.stackSp + o).toNat = a.stackSp.toNat + o.toNat := u64_add_toNat_noWrap (by
        change _ + _ < 2 ^ 64
        omega)
      exact cell_eq hb (by omega) (by
        change _ + 8 ≤ 12884901888
        omega) (fun _ _ hf => hf)
    have c0 := cell 0 (by decide)
    rw [u64_add_0] at c0
    have c8 := cell 8 (by decide)
    have c16 := cell 16 (by decide)
    have cHead : u.readU64 (t.stackSp - 8) = h.mkt :=
      (cell_eq hb (by omega) (by
        change (t.stackSp - 8).toNat + 8 ≤ 12884901888
        omega) (fun _ _ hf => hf)).trans r3
    have factsT := liveFacts cu fT.vl (pid := u.readU64 a.stackSp) (slot := h.slot)
      (by
        rw [c0, r0]
        exact own) sz h.magic (by
        rw [eL]
        exact sideNe) (by
        rw [eL]
        exact h.risk) (by rw [eL]) (by
        rw [eL]
        exact h.entry) (by rw [eL]) h.fresh (by
        rw [eL]
        exact vM) hfitT
    exact ⟨suppliedOf h.mkt h.nonzero factsT (c16.trans r2) (c8.trans r1) cHead (by
      rw [mkey]
      have := congrArg Leg.market cu.rl
      rw [eL] at this
      exact this.symm)⟩
  obtain ⟨b, freshRun, cb, hb, roomB⟩ := checkAllLegsFreshLoop_multiLeg_exists pfT h.idx ct wO
    (roomT := roomT.mono (by omega)) (rem := 1500) (by rw [eL]) hTargetSup h.siblings
    (fun j hj hne hsib hmEq u hbu => by
      have aspLt : a.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
        have r2 := roomA.2
        change a.stackSp.toNat ≤ 12884901888 at r2
        exact r2
      have wAu : MemStackOr a u (fun _ => False) := MemBelowSpOr.to_memStackOr hbu.1 aspLt
      have wU : MemStackOr h.sIn u (Op17Wall h.d h.m h.pT (legPtrAt h.pT h.i)) :=
        (wO.trans_same (amem.weaken fun _ => False.elim)).trans_same (wAu.weaken fun _ hf => hf.elim)
      have hcu : Ctx h.sIn u h.d h.m h.pT (legPtrAt h.pT h.i) h.D h.M H1 L1 := ca.stackOnly fT wAu
      have hb1 := h1Bound j hj hne
      exact multiLeg_sibFacts_of_settled pfT h.idx hj hne hcu wU hsib rfl hmEq
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        h.reads.rm h.mktHdr h.mktHdrValid hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2)
    (fun j hj hne hsib _ => by
      have hb1 := h1Bound j hj hne
      exact multiLeg_sibTrailFit_of_settled hsib hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2)
    h.mktHdr h.mktHdrValid
  obtain ⟨eff, e, effRun, effVal, effStep⟩ := sideEffQty_exists cb.rm h.L sideNe h.risk (roomB.mono (by omega))
  have ce := cb.stackOnly fT effStep.2.1
  have eroom : StackRoom e 72 := effStep.1.room_after (roomB.mono (by omega))
  have effVal' : eff.toNat = effNat h.L h.M := by simpa only [effNat] using effVal
  obtain ⟨notional, v, notRun, -, -, notStep, notMem, -⟩ :=
    mulDiv64Ceil_succeeds_full eff h.M.markPrice POS_SCALE e (by decide)
      (by
        change (eff.toNat * h.M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64
        rw [effVal']
        exact h.fits.1) (eroom.mono (by omega))
  have cv := ce.stackOnly fT (memStackOr_false_of_stack notMem)
  have vroom : StackRoom v 1000 := (effStep.1.trans notStep).room_after (roomB.mono (by omega))
  have belowAB : Below a b h.Q := hb.weaken fun _ => False.elim
  have belowAV := (belowAB.trans (sideEffQty_belowSp (roomB.mono (by omega)) effRun)).trans
    (mulDiv64Ceil_belowSp (eroom.mono (by omega)) notRun)
  have kleg (j : UInt64) (hj : j.toNat < 8) : Leg.read v (legPtrAt h.pK j) = Leg.read h.sIn (legPtrAt h.pK j) :=
    foreign_leg qf h.idx hj (op17_wall_of_ctx fT cv)
  have ckv := Ctx.foreign qf h.idx h.kidx cv h.kreads
  have wV := quadL qf h.idx (op17_wall_of_ctx fT cv)
  obtain ⟨-, -, mkeyV⟩ := h.pubkeys v wV
  obtain ⟨u1, alloc, c1, sp1⟩ := findOrAllocLegSlot_alloc_exists pfK h.kidx ckv (AccountView.keyPtr h.mkt)
    h.M.marketId h.keyValid h.keyDisj (fun j hj => by
        rw [kleg j hj]
        exact h.kmiss j hj)
    (fun j hj => by
        rw [kleg j (by omega)]
        exact h.kocc j hj) h.kfree
  rw [mkeyV] at c1
  have room1 : StackRoom u1 1000 := vroom.of_sp_eq sp1
  obtain ⟨u2, settleK, c2, sp2⟩ := settleAndRefreshLeg_flat_exists pfK h.kidx h.slot false c1
    (room1.mono (by omega)) rfl rfl rfl rfl rfl h.kmm h.kim h.kcap
  have room2 : StackRoom u2 1000 := room1.of_sp_eq sp2
  obtain ⟨u3, nK, nIK, credit, hK, hIK, cr3⟩ := creditLegRaw_exists pfK h.kidx h.slot h.L.side h.L.rawBasis c2
    (room2.mono (by omega)) rfl sideNe h.kcnt (by simpa [allocLeg] using h.L.rawBasis.toNat_lt)
    (by simpa [allocLeg] using h.risk)
    h.kfits
  have hIK' : nIK.toNat = newMarginNat (creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side
      h.L.rawBasis) (bumped h.M) h.M.imBps := hIK
  have fcr := TypedKernelInvPfl.rawLeg_frame (side := some h.L.side) pfK h.kidx (room2.mono (by omega)) credit
  have room3 : StackRoom u3 960 := fcr.stack.room_after (room2.mono (by omega))
  have belowAU3 : Below a u3 h.Q :=
    ((belowAV.trans (Below.weaken (fun _ hx => Or.inr (Or.inr (Or.inr hx)))
      (findOrAllocLegSlot_belowSp pfK alloc))).trans
      (Below.weaken (fun _ hx => hx.elim Or.inl fun hy => hy.elim (fun hz => Or.inr (Or.inl hz))
        fun hz => Or.inr (Or.inr (Or.inr hz)))
        (settleAndRefreshLeg_belowSp pfK h.kidx (room1.mono (by omega)) settleK))).trans
      (Below.weaken (fun _ hx => hx.elim (fun hz => Or.inr (Or.inl hz)) fun hz => Or.inr (Or.inr (Or.inr hz)))
        ⟨fcr.mem, fcr.stack.2⟩)
  have wU3 := wV.trans_same (quadR qf h.kidx (op17_wall_of_ctx fK cr3))
  obtain ⟨ownerK, sizeK, mkeyK⟩ := h.pubkeys u3 wU3
  have rl1 : 1992 ≤ t.stackSp.toNat := roomT.1
  have rl2 : t.stackSp.toNat ≤ 12884901888 := roomT.2
  have asp : a.stackSp = t.stackSp - 8 - 40 := by
    simp only [a, freshSetupState, writeU64_stackSp]
  have tsp : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
    change 8 ≤ _
    omega)
  have asp' : a.stackSp.toNat = t.stackSp.toNat - 48 := by
    have h1 : (t.stackSp - 8 - 40).toNat = (t.stackSp - 8).toNat - 40 := u64_sub_toNat_noWrap (by
      change 40 ≤ (t.stackSp - 8).toNat
      omega)
    rw [asp, h1]
    omega
  have nq (x : Ptr) (hx : x.toNat < STACK_MEM_HI.toNat) := stack_not_wall qf hx
  have cell (o : UInt64) (ho : o.toNat ≤ 40) : u3.readU64 (a.stackSp + o) = a.readU64 (a.stackSp + o) := by
    have add : (a.stackSp + o).toNat = a.stackSp.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact cell_eq belowAU3 (by omega) (by
      change _ + 8 ≤ 12884901888
      omega) nq
  have cell0 := cell 0 (by decide)
  rw [u64_add_0] at cell0
  have headK : u3.readU64 (t.stackSp - 8) = h.mkt :=
    (cell_eq belowAU3 (c := t.stackSp - 8) (by omega) (by
      change (t.stackSp - 8).toNat + 8 ≤ 12884901888
      omega) nq).trans r3
  have ck : Ctx v u3 h.d h.m h.pK (legPtrAt h.pK h.k) h.D (bumped h.M)
      (PortfolioHeader.read u3 h.pK) (Leg.read u3 (legPtrAt h.pK h.k)) := ⟨cr3.rd, cr3.rm, rfl, rfl, cr3.w⟩
  have eLc := cr3.rl
  have eHc := cr3.rh
  generalize Leg.read u3 (legPtrAt h.pK h.k) = Lc at ck eLc
  generalize PortfolioHeader.read u3 h.pK = Hc at ck eHc
  have LR := lockRebal_zero nK h.HK.capital h.HK.totalLockedMm (by
      rw [hK]
      exact h.kback) h.kcap
  have fLs : Lc.side = h.L.side := by
      rw [eLc]
      rfl
  have fLr : Lc.rawBasis = h.L.rawBasis := by
      rw [eLc]
      exact UInt64.zero_add _
  have fLm : Lc.cachedMm = nK := by rw [eLc]
  have fLl : Lc.lockedMm = nK := by
      rw [eLc]
      exact LR.1
  have lkc : Hc.totalLockedMm.toNat = h.HK.totalLockedMm.toNat + nK.toNat ∧ Hc.capital.toNat + nK.toNat =
      h.HK.capital.toNat := by
          rw [eHc]
          exact ⟨LR.2.2, LR.2.1⟩
  have kcap := h.kcap
  have bI : (if h.HK.totalIm ≥ (creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side
      h.L.rawBasis).cachedIm then h.HK.totalIm - (creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M
      h.L.side h.L.rawBasis).cachedIm else 0) = h.HK.totalIm := by
    simp [creditedLeg, keeperSettled, allocLeg]
  have f7 : h.HK.totalIm.toNat + nIK.toNat < 2 ^ 64 := by
    have := h.kfits.2.2.2.2.2.2.1
    rw [bI] at this
    rw [hIK]
    exact this
  have eTI : Hc.totalIm.toNat = h.HK.totalIm.toNat + nIK.toNat := by
    have : Hc.totalIm = h.HK.totalIm + nIK := by
      rw [eHc]
      exact congrArg (· + nIK) bI
    rw [this, UInt64.toNat_add, Nat.mod_eq_of_lt f7]
  have hfitK : SyncFits Lc (bumped h.M) Hc :=
    syncFits_after h.kfits (by
        rw [eLc]
        rfl) (by
        rw [eLc]
        rfl) hK hIK fLm (by rw [eLc])
      (by
          rw [eHc]
          rfl) (by
          rw [eHc]
          rfl) (by
          rw [fLl]
          omega) (by omega)
  have factsK := liveFacts ck fK.vl (pid := u3.readU64 a.stackSp)
    (slot := h.slot) (by
        rw [cell0, r0]
        exact ownerK) sizeK h.magic (by
        rw [fLs]
        exact sideNe)
    (by
        rw [fLr]
        exact h.risk) (by rw [eLc]) (by
        rw [eLc]
        rfl) (by
        rw [eLc]
        rfl) h.fresh (by
        rw [eLc]
        exact hK) hfitK
  let suppliedK := suppliedOf h.mkt h.nonzero factsK ((cell 16 (by decide)).trans r2)
    ((cell 8 (by decide)).trans r1) headK (by
      rw [mkeyK]
      have := congrArg Leg.market ck.rl
      rw [eLc] at this
      exact this.symm)
  have roomK : StackRoom u3 40 := room3.mono (by omega)
  obtain ⟨u4, imRun, c4⟩ := requirePortfolioIm_single_exists pfK h.kidx _ h.slot ck nz roomK
    (fun j hj ne => by
      rw [Ctx.other_leg pfK h.kidx hj (Ne.symm ne) ck, kleg j hj]
      exact h.kother j hj ne)
    (by
        rw [eLc]
        simp [creditedLeg, allocLeg]) (by
        rw [fLs]
        exact sideNe) (by rw [eLc])
    (by rw [eLc]) (by
        rw [fLm, fLl]
        exact Nat.le_refl _) suppliedK
    (by
      have : Market.read u3 (AccountView.dataPtr suppliedK.market) = (bumped h.M) := ck.rm
      rw [this, eLc]
      exact hIK)
    (by omega)
    (by
      rw [eTI]
      have := h.kcover
      have := hIK'
      have := lkc.1
      have := lkc.2
      omega)
  have cT0 : Ctx v v h.d h.m h.pT (legPtrAt h.pT h.i) h.D h.M H1 L1 :=
    ⟨cv.rd, cv.rm, cv.rh, cv.rl, MemStackOr.refl _ _⟩
  have cT := Ctx.foreign qf.swap h.kidx h.idx c4 cT0
  have roomU4 : StackRoom u4 640 :=
    (TypedLiqMode1.requirePortfolioIm_stack _ _ _ (room3.mono (by omega)) imRun).2.room_after
      (room3.mono (by omega))
  have bm : (if H1.totalMm ≥ L1.cachedMm then H1.totalMm - L1.cachedMm else 0) =
      (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) := by
    rw [eH, eL]
    exact tot_back _ nM (by
        rw [vM]
        exact h.fits.2.2.2.2.2.1)
  have bmI : (if H1.totalIm ≥ L1.cachedIm then H1.totalIm - L1.cachedIm else 0) =
      (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) := by
    rw [eH, eL]
    exact tot_back _ nI (by
        rw [vI]
        exact h.fits.2.2.2.2.2.2.1)
  obtain ⟨f, debitRun, dexF, mktF, hdrF, legF, othF, wallF⟩ := debitFreeK_settled_exists pfT h.idx h.slot cT
    (roomU4.mono (by omega)) (by
        rw [eL]
        exact h.activeLeg) (by
        rw [eL]
        exact h.noPnl) (by rw [eL])
    (by
        simp only [bumped, UInt64.toNat_add]
        have := h.kcnt
        simp
        omega)
    (by
        rw [bm]
        exact h.mm) (by
        rw [bmI]
        exact h.im)
    (by
        rw [eH]
        simpa only [h.noCapital, UInt64.toNat_zero, Nat.zero_add] using h.fits.2.2.2.2.2.2.2.2)
  have fLr1 : L1.rawBasis = h.L.rawBasis := by rw [eL]
  have rest (oi : UInt64) (hoi : 0 < oi.toNat) : TypedLiqPhases.mode1Rest h.dex h.mkt h.victim h.kp h.L.side
      h.L.rawBasis h.slot h.M.marketId a.stackSp h.i oi v = .ok () f := by
    unfold TypedLiqPhases.mode1Rest
    refine bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hoi))) (bind_step alloc
      (bind_step (fieldRun Leg.side c1.rl) (bind_step (guard (by simp [allocLeg])) (bind_step settleK
      (bind_step credit (bind_step imRun (by
          rw [← fLr1]
          exact debitRun)))))))
  obtain ⟨cu1, cu2, -, ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩⟩ := h.guards v (op17_wall_of_ctx fT cv)
  have tail : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side h.L.rawBasis
      h.slot h.M.marketId a.stackSp h.i v = .ok () f := by
    unfold TypedLiqPhases.liqTail
    simp only [beq_self_eq_true, ↓reduceIte]
    refine bind_step (guard rfl) (bind_step (guard h.nine) (bind_step cu1 (bind_step cu2 (bind_step g1
      (bind_step g2 (bind_step g3 (bind_step g4 (bind_step g5 (bind_step g6 (bind_step g7 (bind_step g8 ?_)))))))))))
    by_cases hs : h.L.side = SIDE_LONG
    · rw [ite_eq_left (by simp [hs])]
      exact bind_step (fieldRun Market.oiLong cv.rm) (rest _ (by simpa [hs] using h.liveOi))
    · rw [ite_eq_right (by simpa using hs)]
      exact bind_step (fieldRun Market.oiShort cv.rm) (rest _ (by simpa [hs] using h.liveOi))
  have hnM : 0 < nM.toNat := by
    rw [vM]
    exact hnM0
  have hnMu : (0 : UInt64) < nM := UInt64.lt_iff_toNat_lt.mpr (by simpa using hnM)
  have feeZero : mulDiv64 notional 0 BPS_DEN v = .ok 0 v := by
    simp only [mulDiv64, show (BPS_DEN != 0) = true from rfl, Bool.or_true, beq_self_eq_true, ↓reduceIte,
      SolanaM.require]
    rfl
  have run : multiLegMode1Next h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.nAcc
      h.L.rawBasis nM h.L.side h.slot h.M.marketId h.i t = .ok () f := by
    unfold multiLegMode1Next
    refine bind_step setup (bind_step freshRun ?_)
    unfold TypedLiqPhases.liqPostFresh
    refine bind_step (checkedAdd64_succeeds 0 0 b (by decide))
      (bind_step (checkedAdd64_succeeds 0 0 b (by decide)) ?_)
    simp only [UInt64.add_zero]
    refine bind_step (guard (by simp [hnMu])) (bind_step (guard rfl)
      (bind_step (fieldRun Market.markPrice cb.rm) ?_))
    refine bind_step effRun (bind_step notRun (bind_step (fieldRun Market.liqFeeBps cv.rm) ?_))
    rw [h.noFee]
    refine bind_step feeZero ?_
    simp only [↓reduceIte, (show ¬ (0 : UInt64) > 0 by decide)]
    unfold TypedLiqPhases.liqFeeThen
    simp only [(show ¬ (0 : UInt64) > 0 by decide), ↓reduceIte]
    exact tail
  have wire := multiLeg_mode1_wire_prefix h settle ct (by rw [eH]) (by rw [eL]) (by rw [eL]) (by
      rw [eL]
      exact h.noPnl) run
  have disp : Core.dispatch input s = .ok () f := by
    rw [TypedChainComposition.dispatch_eq_route h.parse h.ixLen, h.opcode]
    exact wire
  have hdr3 : PortfolioHeader.read f h.pT = { h.H with
      totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0,
      totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0 } := by
    rw [hdrF, bm, bmI, eH]
    simp only [h.noCapital]
  have klegF : Leg.read f (legPtrAt h.pK h.k) = Lc := (foreign_leg qf h.idx h.kidx wallF).trans c4.rl
  have eLc' : Lc = { creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side h.L.rawBasis with
      cachedMm := nK, cachedIm := nIK, lastRefreshSlot := h.slot, bankruptMark := 0,
      postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0, lockedMm := nK } := by
    rw [eLc]
    exact congrArg (fun x => { creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side h.L.rawBasis with
      cachedMm := nK, cachedIm := nIK, lastRefreshSlot := h.slot, bankruptMark := 0,
      postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0, lockedMm := x }) LR.1
  have ge : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr hMmLe
  have sibs : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
      Leg.read f (legPtrAt h.pT j) = Leg.read h.sIn (legPtrAt h.pT j) := fun j hj ne => by
    rw [othF j hj ne, foreign_leg qf.swap h.kidx hj (op17_wall_of_ctx fK c4),
      Ctx.other_leg pfT h.idx hj (Ne.symm ne) cv]
  have hOpenIn : legIsOpen (Leg.read h.sIn (legPtrAt h.pT h.i)) = true := by
    rw [legIsOpen_iff_parts, h.reads.rl]
    exact ⟨h.activeLeg, sideNe, h.risk⟩
  refine ⟨f, wire, disp, ⟨h.multiLeg, activeLegCount_le_8 h.sIn h.pT,
    activeLegCount_after_zero h.idx hOpenIn legF sibs, dexF, ?_, hdr3, ?_, legF, ?_, sibs,
    ⟨nK, nIK, hK, hIK, klegF.trans eLc'⟩, fun j hj ne => ?_⟩, ?_⟩
  · rw [mktF]
    simp only [bumped, UInt64.add_sub_cancel]
  · rw [hdr3, ite_eq_left ge, UInt64.toNat_sub_of_le _ _ ge]
    omega
  · rw [legF]
    exact h.risk
  · rw [foreign_leg qf h.idx hj wallF, Ctx.other_leg pfK h.kidx hj (Ne.symm ne) c4, kleg j hj]
  · exact (wV.trans_same (quadR qf h.kidx (op17_wall_of_ctx fK c4))).trans_same (quadL qf h.idx wallF)

/-- Constructive multi-leg Mode 1 liquidation (`handleLiquidate` + `Core.dispatch`). -/
theorem multiLeg_mode1_constructive {input : Ptr} {s : SvmState}
    (h : MultiLegMode1Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode1Post h sPost := by
  obtain ⟨t, handler, disp, post, _⟩ := multiLeg_mode1_constructive_framed h
  exact ⟨t, handler, disp, post⟩

/-- The keeper's taken-over leg carries the liquidated side and `rawBasis` of the victim leg. -/
theorem keeperLeg_side_raw (LK : Leg) (M : Market) (key : Pubkey) (slot : UInt64) (side : UInt8)
    (raw nM nI : UInt64) (flag : UInt8) :
    let kl := creditedLeg (keeperSettled LK M key slot) M side raw
    ({ kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := slot, bankruptMark := 0,
               postOracle := flag, lockedMm := nM } : Leg).side = side ∧
    ({ kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := slot, bankruptMark := 0,
               postOracle := flag, lockedMm := nM } : Leg).rawBasis = raw := by
  simp [creditedLeg, keeperSettled, allocLeg]

/-! ### 4. Non-Vacuity: Concrete Two-Market, Two-Leg Mode 1 Witness (Core `handleLiquidate` + `dispatch`) -/

section TwoLegWitness
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.FrameAuto (slotSize)
open Percolator.Verify.TypedLiqChainCommit Percolator.Verify.TypedLiqMode1Chain

def mwSlot : UInt64 := 100
private def mwPid : Pubkey := ⟨10, 0, 0, 0⟩
private def mwDexKey : Pubkey := ⟨1, 0, 0, 0⟩
private def mwM0Key : Pubkey := ⟨2, 0, 0, 0⟩
private def mwPflKey : Pubkey := ⟨3, 0, 0, 0⟩
private def mwLiqTokKey : Pubkey := ⟨4, 0, 0, 0⟩
private def mwMintKey : Pubkey := ⟨5, 0, 0, 0⟩
private def mwVaultKey : Pubkey := ⟨6, 0, 0, 0⟩
private def mwM1Key : Pubkey := ⟨8, 0, 0, 0⟩
private def mwOwnerKey : Pubkey := ⟨9, 0, 0, 0⟩
private def mwKpKey : Pubkey := ⟨11, 0, 0, 0⟩
private def mwKoKey : Pubkey := ⟨12, 0, 0, 0⟩

private def mwDexData : ByteArray :=
  witSparseBytes 136 (
    witU32 Dex.magicOff.toNat MAGIC_DEX ++
    witPubkey Dex.quoteMintOff.toNat mwMintKey ++
    witPubkey Dex.vaultPdaOff.toNat mwVaultKey ++
    witU64 Dex.vaultBalanceOff.toNat 1120 ++
    witU64 Dex.totalCapitalOff.toNat 1100 ++
    witU64 Dex.totalBufferOff.toNat 20)

private def mwMktData (mid : UInt64) : ByteArray :=
  witSparseBytes 464 (
    witU32 Market.magicOff.toNat MAGIC_MARKET ++
    witU64 Market.marketIdOff.toNat mid ++
    witPubkey Market.dexOff.toNat mwDexKey ++
    witU64 Market.markPriceOff.toNat 10000 ++
    witU64 Market.lastOracleSlotOff.toNat mwSlot ++
    witU64 Market.maxStalenessOff.toNat 10 ++
    witU64 Market.imBpsOff.toNat 200 ++
    witU64 Market.mmBpsOff.toNat 100 ++
    witU64 Market.oiLongOff.toNat POS_SCALE ++
    witU64 Market.oiShortOff.toNat POS_SCALE ++
    witU64 Market.rawBasisLongOff.toNat POS_SCALE ++
    witU64 Market.rawBasisShortOff.toNat POS_SCALE ++
    witU64 Market.adlLongOff.toNat ADL_ONE ++
    witU64 Market.adlShortOff.toNat ADL_ONE ++
    witU64 Market.kLongOff.toNat K_SCALE ++
    witU64 Market.kShortOff.toNat K_SCALE ++
    witU64 Market.activeLegsOff.toNat 1 ++
    witU64 Market.minMmOff.toNat 100 ++
    witU64 Market.bufferOff.toNat 10)

/-- Victim: leg 0 (market 1, long, settled, no locked margin) is the target, leg 1 (market 2, short) is a
sibling covered by its own `100` locked margin. Portfolio equity `0 + 100 + 0` is below `totalMm = 200`. -/
private def mwPflData : ByteArray :=
  witSparseBytes 976 (
    witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 2)] ++
    witU64 PortfolioHeader.portfolioIdOff.toNat 1 ++
    witU64 PortfolioHeader.totalLockedMmOff.toNat 100 ++
    witPubkey PortfolioHeader.dexOff.toNat mwDexKey ++
    witPubkey PortfolioHeader.ownerOff.toNat mwOwnerKey ++
    witU64 PortfolioHeader.capitalOff.toNat 0 ++
    witU64 PortfolioHeader.totalMmOff.toNat 200 ++
    witU64 PortfolioHeader.totalImOff.toNat 400 ++
    [(144 + Leg.activeOff.toNat, 1),
     (144 + Leg.sideOff.toNat, SIDE_LONG),
     (144 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (144 + Leg.marketIdOff.toNat) 1 ++
    witPubkey (144 + Leg.marketOff.toNat) mwM0Key ++
    witU64 (144 + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (144 + Leg.entryKOff.toNat) K_SCALE ++
    witU64 (144 + Leg.cachedMmOff.toNat) 100 ++
    witU64 (144 + Leg.cachedImOff.toNat) 200 ++
    witU64 (144 + Leg.lastRefreshSlotOff.toNat) mwSlot ++
    [(248 + Leg.activeOff.toNat, 1),
     (248 + Leg.sideOff.toNat, SIDE_SHORT),
     (248 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (248 + Leg.marketIdOff.toNat) 2 ++
    witPubkey (248 + Leg.marketOff.toNat) mwM1Key ++
    witU64 (248 + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (248 + Leg.entryKOff.toNat) K_SCALE ++
    witU64 (248 + Leg.cachedMmOff.toNat) 100 ++
    witU64 (248 + Leg.cachedImOff.toNat) 200 ++
    witU64 (248 + Leg.lastRefreshSlotOff.toNat) mwSlot ++
    witU64 (248 + Leg.lockedMmOff.toNat) 100)

/-- Keeper portfolio: no legs and `1000` free capital to back the taken-over leg. -/
private def mwKpData : ByteArray :=
  witSparseBytes 976 (
    witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    witU64 PortfolioHeader.portfolioIdOff.toNat 2 ++
    witPubkey PortfolioHeader.dexOff.toNat mwDexKey ++
    witPubkey PortfolioHeader.ownerOff.toNat mwKoKey ++
    witU64 PortfolioHeader.capitalOff.toNat 1000)

private def mwDexAcct : ChainAcct :=
  { key := mwDexKey, owner := mwPid, lamports := 1, data := mwDexData, executable := false }
private def mwM0Acct : ChainAcct :=
  { key := mwM0Key, owner := mwPid, lamports := 1, data := mwMktData 1, executable := false }
private def mwM1Acct : ChainAcct :=
  { key := mwM1Key, owner := mwPid, lamports := 1, data := mwMktData 2, executable := false }
private def mwPflAcct : ChainAcct :=
  { key := mwPflKey, owner := mwPid, lamports := 1, data := mwPflData, executable := false }
private def mwKpAcct : ChainAcct :=
  { key := mwKpKey, owner := mwPid, lamports := 1, data := mwKpData, executable := false }
private def mwEmptyAcct (k : Pubkey) : ChainAcct :=
  { key := k, owner := splTokenProgId, lamports := 1, data := ByteArray.empty, executable := false }

abbrev mwMetas : List TxAccMeta :=
  [⟨mwDexKey, true⟩, ⟨mwM0Key, true⟩, ⟨mwPflKey, true⟩, ⟨mwLiqTokKey, true⟩, ⟨mwMintKey, false⟩,
   ⟨mwVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨mwKpKey, true⟩, ⟨mwKoKey, false⟩, ⟨mwM1Key, false⟩]

def mwChain : Chain :=
  { slot := mwSlot
    accts := fun k =>
      if k = mwDexKey then some mwDexAcct
      else if k = mwM0Key then some mwM0Acct
      else if k = mwPflKey then some mwPflAcct
      else if k = mwLiqTokKey then some (mwEmptyAcct mwLiqTokKey)
      else if k = mwMintKey then some (mwEmptyAcct mwMintKey)
      else if k = mwVaultKey then some (mwEmptyAcct mwVaultKey)
      else if k = splTokenProgId then some (mwEmptyAcct splTokenProgId)
      else if k = mwKpKey then some mwKpAcct
      else if k = mwKoKey then some (mwEmptyAcct mwKoKey)
      else if k = mwM1Key then some mwM1Acct
      else none
    keysConsistent := fun k a h => by
      split at h
      · rename_i h0
        rw [Option.some.inj h.symm, h0]
        rfl
      split at h
      · rename_i h1
        rw [Option.some.inj h.symm, h1]
        rfl
      split at h
      · rename_i h2
        rw [Option.some.inj h.symm, h2]
        rfl
      split at h
      · rename_i h3
        rw [Option.some.inj h.symm, h3]
        rfl
      split at h
      · rename_i h4
        rw [Option.some.inj h.symm, h4]
        rfl
      split at h
      · rename_i h5
        rw [Option.some.inj h.symm, h5]
        rfl
      split at h
      · rename_i h6
        rw [Option.some.inj h.symm, h6]
        rfl
      split at h
      · rename_i h7
        rw [Option.some.inj h.symm, h7]
        rfl
      split at h
      · rename_i h8
        rw [Option.some.inj h.symm, h8]
        rfl
      split at h
      · rename_i h9
        rw [Option.some.inj h.symm, h9]
        rfl
      cases h }

private theorem mwDex_size : mwDexData.size = Dex.size.toNat := by
  simp [mwDexData, witSparseBytes_size, Dex.size]
private theorem mwMkt_size (mid : UInt64) : (mwMktData mid).size = Market.size.toNat := by
  simp [mwMktData, witSparseBytes_size, Market.size]
private theorem mwPfl_size : mwPflData.size = portfolioLayout.totalSize.toNat := by
  have hTot : portfolioLayout.totalSize.toNat = 976 := rfl
  rw [hTot]
  exact witSparseBytes_size 976 _
private theorem mwKp_size : mwKpData.size = portfolioLayout.totalSize.toNat := by
  have hTot : portfolioLayout.totalSize.toNat = 976 := rfl
  rw [hTot]
  exact witSparseBytes_size 976 _

private theorem mwAccts_0 : mwChain.accts mwDexKey = some mwDexAcct := by
  simp [mwChain]
private theorem mwAccts_1 : mwChain.accts mwM0Key = some mwM0Acct := by
  simp [mwChain, (by decide : mwM0Key ≠ mwDexKey)]
private theorem mwAccts_2 : mwChain.accts mwPflKey = some mwPflAcct := by
  simp [mwChain, (by decide : mwPflKey ≠ mwDexKey), (by decide : mwPflKey ≠ mwM0Key)]
private theorem mwAccts_3 : mwChain.accts mwLiqTokKey = some (mwEmptyAcct mwLiqTokKey) := by
  simp [mwChain,
    (by decide : mwLiqTokKey ≠ mwDexKey),
    (by decide : mwLiqTokKey ≠ mwM0Key),
    (by decide : mwLiqTokKey ≠ mwPflKey)]
private theorem mwAccts_4 : mwChain.accts mwMintKey = some (mwEmptyAcct mwMintKey) := by
  simp [mwChain,
    (by decide : mwMintKey ≠ mwDexKey),
    (by decide : mwMintKey ≠ mwM0Key),
    (by decide : mwMintKey ≠ mwPflKey),
    (by decide : mwMintKey ≠ mwLiqTokKey)]
private theorem mwAccts_5 : mwChain.accts mwVaultKey = some (mwEmptyAcct mwVaultKey) := by
  simp [mwChain,
    (by decide : mwVaultKey ≠ mwDexKey),
    (by decide : mwVaultKey ≠ mwM0Key),
    (by decide : mwVaultKey ≠ mwPflKey),
    (by decide : mwVaultKey ≠ mwLiqTokKey),
    (by decide : mwVaultKey ≠ mwMintKey)]
private theorem mwAccts_6 : mwChain.accts splTokenProgId = some (mwEmptyAcct splTokenProgId) := by
  simp [mwChain,
    (by decide : splTokenProgId ≠ mwDexKey),
    (by decide : splTokenProgId ≠ mwM0Key),
    (by decide : splTokenProgId ≠ mwPflKey),
    (by decide : splTokenProgId ≠ mwLiqTokKey),
    (by decide : splTokenProgId ≠ mwMintKey),
    (by decide : splTokenProgId ≠ mwVaultKey)]
private theorem mwAccts_7 : mwChain.accts mwKpKey = some mwKpAcct := by
  simp [mwChain,
    (by decide : mwKpKey ≠ mwDexKey),
    (by decide : mwKpKey ≠ mwM0Key),
    (by decide : mwKpKey ≠ mwPflKey),
    (by decide : mwKpKey ≠ mwLiqTokKey),
    (by decide : mwKpKey ≠ mwMintKey),
    (by decide : mwKpKey ≠ mwVaultKey),
    (by decide : mwKpKey ≠ splTokenProgId)]
private theorem mwAccts_8 : mwChain.accts mwKoKey = some (mwEmptyAcct mwKoKey) := by
  simp [mwChain,
    (by decide : mwKoKey ≠ mwDexKey),
    (by decide : mwKoKey ≠ mwM0Key),
    (by decide : mwKoKey ≠ mwPflKey),
    (by decide : mwKoKey ≠ mwLiqTokKey),
    (by decide : mwKoKey ≠ mwMintKey),
    (by decide : mwKoKey ≠ mwVaultKey),
    (by decide : mwKoKey ≠ splTokenProgId),
    (by decide : mwKoKey ≠ mwKpKey)]
private theorem mwAccts_9 : mwChain.accts mwM1Key = some mwM1Acct := by
  simp [mwChain,
    (by decide : mwM1Key ≠ mwDexKey),
    (by decide : mwM1Key ≠ mwM0Key),
    (by decide : mwM1Key ≠ mwPflKey),
    (by decide : mwM1Key ≠ mwLiqTokKey),
    (by decide : mwM1Key ≠ mwMintKey),
    (by decide : mwM1Key ≠ mwVaultKey),
    (by decide : mwM1Key ≠ splTokenProgId),
    (by decide : mwM1Key ≠ mwKpKey),
    (by decide : mwM1Key ≠ mwKoKey)]

theorem mwSetup : LocalTxSetup mwChain mwMetas [mwKoKey] liqMode1Ix mwPid :=
  LocalTxSetup.ofLookups
    (fun m hm => by
      have hmCases : m = ⟨mwDexKey, true⟩ ∨ m = ⟨mwM0Key, true⟩ ∨ m = ⟨mwPflKey, true⟩ ∨
          m = ⟨mwLiqTokKey, true⟩ ∨ m = ⟨mwMintKey, false⟩ ∨ m = ⟨mwVaultKey, true⟩ ∨
          m = ⟨splTokenProgId, false⟩ ∨ m = ⟨mwKpKey, true⟩ ∨ m = ⟨mwKoKey, false⟩ ∨
          m = ⟨mwM1Key, false⟩ := by
        simpa only [mwMetas, List.mem_cons, List.mem_nil_iff, or_false] using hm
      have hMax : MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
      rw [hMax]
      rcases hmCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only
        rw [mwAccts_0]
        intro a ha
        cases Option.some.inj ha
        have hSz : mwDexAcct.data.size = 136 := mwDex_size
        omega
      · dsimp only
        rw [mwAccts_1]
        intro a ha
        cases Option.some.inj ha
        have hSz : mwM0Acct.data.size = 464 := mwMkt_size 1
        omega
      · dsimp only
        rw [mwAccts_2]
        intro a ha
        cases Option.some.inj ha
        have hSz : mwPflAcct.data.size = 976 := mwPfl_size
        omega
      · dsimp only
        rw [mwAccts_3]
        intro a ha
        cases Option.some.inj ha
        have hSz : (mwEmptyAcct mwLiqTokKey).data.size = 0 := rfl
        omega
      · dsimp only
        rw [mwAccts_4]
        intro a ha
        cases Option.some.inj ha
        have hSz : (mwEmptyAcct mwMintKey).data.size = 0 := rfl
        omega
      · dsimp only
        rw [mwAccts_5]
        intro a ha
        cases Option.some.inj ha
        have hSz : (mwEmptyAcct mwVaultKey).data.size = 0 := rfl
        omega
      · dsimp only
        rw [mwAccts_6]
        intro a ha
        cases Option.some.inj ha
        have hSz : (mwEmptyAcct splTokenProgId).data.size = 0 := rfl
        omega
      · dsimp only
        rw [mwAccts_7]
        intro a ha
        cases Option.some.inj ha
        have hSz : mwKpAcct.data.size = 976 := mwKp_size
        omega
      · dsimp only
        rw [mwAccts_8]
        intro a ha
        cases Option.some.inj ha
        have hSz : (mwEmptyAcct mwKoKey).data.size = 0 := rfl
        omega
      · dsimp only
        rw [mwAccts_9]
        intro a ha
        cases Option.some.inj ha
        have hSz : mwM1Acct.data.size = 464 := mwMkt_size 2
        omega )
    (by decide) (by decide) (by decide)

attribute [local irreducible] serializeTx

/-- A dirty-slot data footprint avoids the program-id bytes. -/
theorem dirty_disj_progId {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (hnd : b.nonDup i = true) {dirty : List Nat} {x : Ptr} (hx : inSpan b.progIdPtr 32 x) :
    ¬ b.inDirtyDataSlots dirty x := by
  rintro ⟨j, _, nj, hj⟩
  have bj := b.disj_progId nj
  have ij := b.slot_info nj
  have dp := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  change b.progIdPtr.toNat ≤ x.toNat ∧ x.toNat < b.progIdPtr.toNat + 32 at hx
  change (b.dataPtr j.val).toNat ≤ x.toNat ∧ x.toNat < _ at hj
  change (b.dataPtr j.val).toNat = _ at dp
  have := b.slot_info hnd
  omega

/-- A field inside the 88-byte header of a slot avoids every dirty-slot data footprint. -/
theorem dirty_disj_slotField {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {k : Fin n}
    (hnd : b.nonDup k = true) {dirty : List Nat} {off w : UInt64} (hw : off.toNat + w.toNat ≤ 88)
    {x : Ptr} (hx : inSpan (b.slotPtr k.val + off) w x) : ¬ b.inDirtyDataSlots dirty x := by
  have hI := b.slot_info hnd
  have hnw : (b.slotPtr k.val + off).toNat = (b.slotPtr k.val).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  refine hdr_disj_dirty b hnd dirty x ?_
  change (b.slotPtr k.val + off).toNat ≤ x.toNat ∧
    x.toNat < (b.slotPtr k.val + off).toNat + w.toNat at hx
  change (b.slotPtr k.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr k.val).toNat + (88 : UInt64).toNat
  have h88 : (88 : UInt64).toNat = 88 := rfl
  omega

/-- The data bytes of a non-dirty slot avoid every dirty-slot data footprint. -/
theorem dirty_disj_data {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {k : Fin n}
    (hnd : b.nonDup k = true) {dirty : List Nat} (hk : k.val ∉ dirty) {w : UInt64}
    (hw : w.toNat ≤ (b.acct k).data.size) {x : Ptr} (hx : inSpan (b.dataPtr k.val) w x) :
    ¬ b.inDirtyDataSlots dirty x := by
  rintro ⟨j, hjd, hjnd, hjIn⟩
  have hne : k ≠ j := fun e => hk (e ▸ hjd)
  have hd := b.disj_data hne hnd hjnd
  have hJ := b.slot_info hjnd
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSzK : (b.acct k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta k) (List.getElem_mem (Nat.lt_of_lt_of_le k.isLt b.hLen))
  have hSzJ : (b.acct j).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have nwJ : (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease).toNat =
      (b.acct j).data.size + 10240 := by
    rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    · omega
    · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
  have nwK : (UInt64.ofNat (b.acct k).data.size + ABI.maxPermittedDataIncrease).toNat =
      (b.acct k).data.size + 10240 := by
    rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    · omega
    · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
  unfold spansDisjoint at hd
  rw [nwJ, nwK] at hd
  change (b.dataPtr k.val).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr k.val).toNat + w.toNat at hx
  change (b.dataPtr j.val).toNat ≤ x.toNat ∧ x.toNat < _ at hjIn
  rcases hd with h1 | h2
  · omega
  · omega

private def mwDVal : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 0, decimals := 0, allowFreeze := 0,
    quoteMint := mwMintKey, vaultPda := mwVaultKey, nextMarketId := 0, nextPortfolioId := 0,
    vaultBalance := 1120, totalCapital := 1100, totalInsurance := 0, totalResidual := 0,
    totalRewards := 0, totalBuffer := 20 }

private def mwMVal (mid : UInt64) : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0, marketId := mid,
    dex := mwDexKey, oracleAuth := ⟨0, 0, 0, 0⟩, markPrice := 10000, lastOracleSlot := mwSlot,
    windDownSlot := 0, exitWindow := 0, maxStaleness := 10, imBps := 200, mmBps := 100,
    liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 0, maxOi := 0, realizedPool := 0,
    insurance := 0, totalPosPnl := 0, totalInsShares := 0, oiLong := POS_SCALE,
    oiShort := POS_SCALE, rawBasisLong := POS_SCALE, rawBasisShort := POS_SCALE,
    adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_SCALE, kShort := K_SCALE,
    resolvedNum := 0, resolvedDen := 0, activeLegs := 1, minMm := 100, rewardAccrued := 0,
    rewardRecipient := ⟨0, 0, 0, 0⟩, fundingCfg := 0, premiumEwma := 0, insFronted := 0,
    insuranceAuth := ⟨0, 0, 0, 0⟩, buffer := 10, bufferAuth := ⟨0, 0, 0, 0⟩,
    cumFronted := 0, cumRepaid := 0, cumBadDebtPaid := 0 }

private def mwHVal : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 2, portfolioId := 1, totalLockedMm := 100,
    dex := mwDexKey, owner := mwOwnerKey, capital := 0, totalMm := 200, totalIm := 400,
    matcherCtx := ⟨0, 0, 0, 0⟩ }

private def mwHKVal : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 0, portfolioId := 2, totalLockedMm := 0,
    dex := mwDexKey, owner := mwKoKey, capital := 1000, totalMm := 0, totalIm := 0,
    matcherCtx := ⟨0, 0, 0, 0⟩ }

private def mwL0Val : Leg :=
  { active := 1, side := SIDE_LONG, bankruptMark := 0, postOracle := 1, marketId := 1,
    market := mwM0Key, rawBasis := POS_SCALE, entryK := K_SCALE, posPnl := 0,
    cachedMm := 100, cachedIm := 200, lastRefreshSlot := mwSlot, lockedMm := 0 }

private def mwL1Val : Leg :=
  { active := 1, side := SIDE_SHORT, bankruptMark := 0, postOracle := 1, marketId := 2,
    market := mwM1Key, rawBasis := POS_SCALE, entryK := K_SCALE, posPnl := 0,
    cachedMm := 100, cachedIm := 200, lastRefreshSlot := mwSlot, lockedMm := 100 }

private theorem mwDex_read_eq : Dex.readBytes mwDexData = mwDVal := by decide +kernel
private theorem mwM0_read_eq : Market.readBytes (mwMktData 1) = mwMVal 1 := by decide +kernel
private theorem mwM1_read_eq : Market.readBytes (mwMktData 2) = mwMVal 2 := by decide +kernel
private theorem mwH_read_eq : PortfolioHeader.readBytes mwPflData = mwHVal := by decide +kernel
private theorem mwHK_read_eq : PortfolioHeader.readBytes mwKpData = mwHKVal := by decide +kernel
private theorem mwL0_read_eq : portfolioLayout.readSlotBytes mwPflData 0 = mwL0Val := by decide +kernel
private theorem mwL1_read_eq : portfolioLayout.readSlotBytes mwPflData 1 = mwL1Val := by decide +kernel
private theorem mwLZ_read_eq : ∀ j : Nat, j < 8 → 2 ≤ j →
    portfolioLayout.readSlotBytes mwPflData j = zeroLeg := by decide +kernel
private theorem mwKZ_read_eq : ∀ j : Nat, j < 8 →
    portfolioLayout.readSlotBytes mwKpData j = zeroLeg := by decide +kernel
private theorem mwKp_magic : byteArrayReadU32 mwKpData 0 = MAGIC_PORTFOLIO := by decide +kernel

private theorem mw_get_status_of_read {p : Ptr} {s : SvmState} {M : Market}
    (hr : Market.read s p = M) : Market.get_status p s = .ok M.status s :=
  fieldRun Market.status hr (action := Market.get_status p)

private theorem mwSlotHdrSpan {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    (facts : ∀ j : Fin n, SlotFacts b j.val j.isLt) (j : Fin n)
    {off w : UInt64} (hw : off.toNat + w.toNat ≤ 88) :
    SpanValid (b.slotPtr j.val + off) w := by
  have hf := (facts j).fits
  have ha := (facts j).above
  have hSt : (0 : UInt64).toNat < STACK_MEM_HI.toNat := by decide
  have hnw : (b.slotPtr j.val + off).toNat = (b.slotPtr j.val).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  exact ⟨by omega, by omega⟩

/-- End-to-end Mode 1 non-vacuity witness: a concrete 2-market, 2-leg cross-margined portfolio
(`activeLegCount = 2`, `equity = 100 < 200 = totalMm`) satisfying every `MultiLegMode1Conditions` field and
`DexBucketsConserved`, on which compiled `Core.TradeAndLiqOps.handleLiquidate` and `Core.dispatch` succeed:
the target leg on market 1 is cleared (`activeLegCount` drops from `2` to `1`, `totalMm` and the target
`rawBasis` strictly drop), the sibling leg on the trailing market 2 is untouched, the keeper holds the
taken-over long leg, and the DEX buckets stay conserved. -/
theorem multiLeg_two_leg_mode1_witness :
    Nonempty (MultiLegMode1Conditions ACC_MEM_LO mwSetup.slots.sPre) ∧
    ∃ (clk sPost : SvmState),
      let b := mwSetup.slots
      Core.Kernels.getClockSlot b.sPre = .ok mwSlot clk ∧
      activeLegCount clk (b.dataPtr 2) = 2 ∧
      PortfolioMarginCoherent clk (b.dataPtr 2) ∧
      portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) ∧
      DexBucketsConserved (Dex.read clk (b.dataPtr 0)) ∧
      Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO b.sPre = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      DexBucketsConserved (Dex.read sPost (b.dataPtr 0)) ∧
      activeLegCount sPost (b.dataPtr 2) = 1 ∧
      (PortfolioHeader.read sPost (b.dataPtr 2)).totalMm.toNat <
        (PortfolioHeader.read clk (b.dataPtr 2)).totalMm.toNat ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat <
        (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
        Leg.read sPost (legPtrAt (b.dataPtr 2) j) = Leg.read clk (legPtrAt (b.dataPtr 2) j)) ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).rawBasis = POS_SCALE ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).side = SIDE_LONG := by
  let S := mwSetup
  let b : TxSlotBundle mwChain mwMetas [mwKoKey] liqMode1Ix mwPid 10 := S.slots
  let b7 : TxSlotBundle mwChain mwMetas [mwKoKey] liqMode1Ix mwPid 7 :=
    mkCanonBundle (k := 7) S.bounds (by decide)
  have nd : ∀ j : Fin 10, b.nonDup j = true := fun j => S.nonDup j
  have hml : mwMetas.length = 10 := rfl
  have nd7 : ∀ j : Fin 7, b7.nonDup j = true := fun j => by
    simp only [b7, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup mwChain _ [mwKoKey] S.keys j.val (by omega)
  have hd := mwAccts_0
  have hm := mwAccts_1
  have hf := mwAccts_2
  have hkp := mwAccts_7
  have hm1 := mwAccts_9
  have ad := slot_acct b (i := 0) (show mwChain.accts (b.key 0) = some mwDexAcct from hd)
  have am := slot_acct b (i := 1) (show mwChain.accts (b.key 1) = some mwM0Acct from hm)
  have af := slot_acct b (i := 2) (show mwChain.accts (b.key 2) = some mwPflAcct from hf)
  have ak := slot_acct b (i := 7) (show mwChain.accts (b.key 7) = some mwKpAcct from hkp)
  have am1 := slot_acct b (i := 9) (show mwChain.accts (b.key 9) = some mwM1Acct from hm1)
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by simp only [ad, mwDexAcct, mwDex_size, Nat.le_refl]
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := by
    simp only [am, mwM0Acct, mwMkt_size 1, Nat.le_refl]
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    simp only [af, mwPflAcct, mwPfl_size, Nat.le_refl]
  have ks : portfolioLayout.totalSize.toNat ≤ (b.acct 7).data.size := by
    simp only [ak, mwKpAcct, mwKp_size, Nat.le_refl]
  have ms1 : Market.size.toNat ≤ (b.acct 9).data.size := by
    simp only [am1, mwM1Acct, mwMkt_size 2, Nat.le_refl]
  have fs' : PflOff.size.toNat ≤ (b.acct 7).data.size := portfolioLayout_totalSize ▸ ks
  have fs2 : PflOff.size.toNat ≤ (b.acct 2).data.size := portfolioLayout_totalSize ▸ fs
  have ds7 : Dex.size.toNat ≤ (b7.acct 0).data.size := by
    have hk : b7.key 0 = mwDexKey := rfl
    rw [slot_acct b7 (i := 0) (hk ▸ hd)]
    exact Nat.le_of_eq mwDex_size.symm
  have ms7 : Market.size.toNat ≤ (b7.acct 1).data.size := by
    have hk : b7.key 1 = mwM0Key := rfl
    rw [slot_acct b7 (i := 1) (hk ▸ hm)]
    exact Nat.le_of_eq (mwMkt_size 1).symm
  have fs7 : portfolioLayout.totalSize.toNat ≤ (b7.acct 2).data.size := by
    have hk : b7.key 2 = mwPflKey := rfl
    rw [slot_acct b7 (i := 2) (hk ▸ hf)]
    exact Nat.le_of_eq mwPfl_size.symm
  have pf7 : PFrame (b7.dataPtr 0) (b7.dataPtr 1) (b7.dataPtr 2) := mode0_bundle_frame b7 nd7 ds7 ms7 fs7
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := pf7
  have facts (j : Fin 10) := S.facts j.val j.isLt
  have pfK : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 7) :=
    ⟨pf.vd, pf.vm, (facts 7).spanValid fs', pf.dm,
      b.lift_disj_data (i := 0) (j := 7) (by decide) (nd 0) (nd 7) ds fs',
      b.lift_disj_data (i := 1) (j := 7) (by decide) (nd 1) (nd 7) ms fs'⟩
  have qf : TypedTradeWire3.QuadFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7) :=
    ⟨pf, pfK, b.lift_disj_data (i := 2) (j := 7) (by decide) (nd 2) (nd 7) fs2 fs'⟩
  have above9 : STACK_MEM_HI.toNat ≤ (b.slotPtr 9).toNat := (facts 9).above
  have fits9 : (b.slotPtr 9).toNat + 88 + (b.acct 9).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (facts 9).fits
  have hKpSz : mwKpAcct.data.size = portfolioLayout.totalSize.toNat := mwKp_size
  have hM0Sz : mwM0Acct.data.size = Market.size.toNat := mwMkt_size 1
  have rd0 := (facts 0).readStruct (svm_codec Dex) ds
  have rm0 := (facts 1).readStruct (svm_codec Market) ms
  have rh0 := (facts 2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)
  have rk0 := (facts 7).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) ks)
  have rm1_0 := (facts 9).readStruct (svm_codec Market) ms1
  have rd : Dex.read b.sPre (b.dataPtr 0) = mwDVal := by
    change Dex.read b.sPre (b.dataPtr 0) = Dex.readBytes (b.acct 0).data at rd0
    rw [ad] at rd0
    exact rd0.trans mwDex_read_eq
  have rm : Market.read b.sPre (b.dataPtr 1) = mwMVal 1 := by
    change Market.read b.sPre (b.dataPtr 1) = Market.readBytes (b.acct 1).data at rm0
    rw [am] at rm0
    exact rm0.trans mwM0_read_eq
  have rh : PortfolioHeader.read b.sPre (b.dataPtr 2) = mwHVal := by
    change PortfolioHeader.read b.sPre (b.dataPtr 2) = PortfolioHeader.readBytes (b.acct 2).data at rh0
    rw [af] at rh0
    exact rh0.trans mwH_read_eq
  have rk : PortfolioHeader.read b.sPre (b.dataPtr 7) = mwHKVal := by
    change PortfolioHeader.read b.sPre (b.dataPtr 7) = PortfolioHeader.readBytes (b.acct 7).data at rk0
    rw [ak] at rk0
    exact rk0.trans mwHK_read_eq
  have rm1 : Market.read b.sPre (b.dataPtr 9) = mwMVal 2 := by
    change Market.read b.sPre (b.dataPtr 9) = Market.readBytes (b.acct 9).data at rm1_0
    rw [am1] at rm1_0
    exact rm1_0.trans mwM1_read_eq
  have legPre (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes mwPflData j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, af] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
        (nd 2) fs (by decide) hj
  have legPreK (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 7) j) =
      portfolioLayout.readSlotBytes mwKpData j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, ak] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
        (nd 7) ks (by decide) hj
  obtain ⟨clk, clock, clockFrame, spClk⟩ := clock_sample b
  have legs (j : UInt64) (hj : j.toNat < 8) : Leg.read clk (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes mwPflData j.toNat :=
    (leg_read_of_frame pf.vp hj clockFrame).trans (legPre j hj)
  have legsK (j : UInt64) (hj : j.toNat < 8) : Leg.read clk (legPtrAt (b.dataPtr 7) j) = zeroLeg :=
    ((leg_read_of_frame pfK.vp hj clockFrame).trans (legPreK j hj)).trans (mwKZ_read_eq j.toNat hj)
  have ctx : Ctx clk clk (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
      mwDVal (mwMVal 1) mwHVal mwL0Val :=
    let l0p : Leg.read b.sPre (legPtrAt (b.dataPtr 2) 0) = mwL0Val :=
      (legPre 0 (by decide)).trans mwL0_read_eq
    let c0 : Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        mwDVal (mwMVal 1) mwHVal mwL0Val := ⟨rd, rm, rh, l0p, MemStackOr.refl _ _⟩
    let c1 := c0.stackOnly (pf.leg (by decide)) clockFrame
    ⟨c1.rd, c1.rm, c1.rh, c1.rl, MemStackOr.refl clk _⟩
  have kctx : Ctx clk clk (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 7) (legPtrAt (b.dataPtr 7) 0)
      mwDVal (mwMVal 1) mwHKVal zeroLeg :=
    let l0p : Leg.read b.sPre (legPtrAt (b.dataPtr 7) 0) = zeroLeg :=
      (legPreK 0 (by decide)).trans (mwKZ_read_eq 0 (by decide))
    let c0 : Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 7) (legPtrAt (b.dataPtr 7) 0)
        mwDVal (mwMVal 1) mwHKVal zeroLeg := ⟨rd, rm, rk, l0p, MemStackOr.refl _ _⟩
    let c1 := c0.stackOnly (pfK.leg (by decide)) clockFrame
    ⟨c1.rd, c1.rm, c1.rh, c1.rl, MemStackOr.refl clk _⟩
  have leg0Eq : Leg.read clk (legPtrAt (b.dataPtr 2) 0) = mwL0Val := ctx.rl
  have leg1Eq : Leg.read clk (legPtrAt (b.dataPtr 2) 1) = mwL1Val :=
    (legs 1 (by decide)).trans mwL1_read_eq
  have legZ (j : UInt64) (hj : j.toNat < 8) (h2 : 2 ≤ j.toNat) :
      Leg.read clk (legPtrAt (b.dataPtr 2) j) = zeroLeg :=
    (legs j hj).trans (mwLZ_read_eq j.toNat hj h2)
  have spM1 : SpanValid (b.dataPtr 9) Market.size :=
    (facts 9).dataSpan.mono (by
      change Market.size.toNat ≤ (UInt64.ofNat (b.acct 9).data.size).toNat
      rw [am1]
      have hSz : mwM1Acct.data.size = 464 := mwMkt_size 2
      have hM : Market.size.toNat = 464 := rfl
      rw [hSz, hM, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by decide)]
      exact Nat.le_refl _)
  have mkt1Clk : Market.read clk (b.dataPtr 9) = mwMVal 2 :=
    (Market.read_eq_of_memStackOr spM1 clockFrame (by simp)).trans rm1
  have wr (j : Fin 10) (hj : j.val ∈ [0, 1, 2, 3, 5, 7]) : metaIsWritable mwMetas (b.key j) = true := by
    apply ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt b.hLen)
    match j with
    | 0 | 1 | 2 | 3 | 5 | 7 => rfl
    | 4 | 6 | 8 | 9 => exact absurd hj (by decide)
  have wr7 : ∀ j : Fin 7, j.val < 3 → metaIsWritable mwMetas (b7.key j) = true := by
    intro j hj
    apply ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt b7.hLen)
    match j with
    | 0 | 1 | 2 => rfl
    | 3 | 4 | 5 | 6 => exact absurd hj (by decide)
  have key (j : Fin 10) := b.lift_read_keyPtr (i := j) (nd j)
  have hchecks7 := mode0_bundle_checks b7 nd7 wr7 hd hm hf
    ⟨rfl, rfl, rfl⟩ ⟨mwDex_size, mwMkt_size 1, mwPfl_size⟩
    ⟨mwDex_read_eq.symm ▸ rfl, mwM0_read_eq.symm ▸ rfl, mwH_read_eq.symm ▸ rfl⟩
  have hvault7 := mode0_bundle_vault b7 nd7 rd rfl rfl rfl rfl rfl
  have wallSlots : ∀ x, TypedTradeWire3.QuadWall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7) x →
      b.inDirtyDataSlots [0, 1, 2, 7] x := by
    intro x hx
    change dirtyData b [0, 1, 2, 7] x
    rcases hx with hx | hx | hx | hx
    · exact in_dirtyData_base (i := 0) (by decide) (nd 0) (Nat.le_trans ds (Nat.le_add_right ..)) hx
    · exact in_dirtyData_base (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)) hx
    · exact in_dirtyData_base (i := 2) (by decide) (nd 2) (Nat.le_trans fs2 (Nat.le_add_right ..)) hx
    · exact in_dirtyData_base (i := 7) (by decide) (nd 7) (Nat.le_trans fs' (Nat.le_add_right ..)) hx
  have wall012 : ∀ {x}, Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x →
      b.inDirtyDataSlots [0, 1, 2] x := by
    intro x hx
    change dirtyData b [0, 1, 2] x
    rcases hx with hd | hm | hp | hl
    · exact in_dirtyData_base (i := 0) (by decide) (nd 0) (Nat.le_trans ds (Nat.le_add_right ..)) hd
    · exact in_dirtyData_base (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)) hm
    · exact in_dirtyData_base (i := 2) (by decide) (nd 2)
        (Nat.le_trans (by decide) (Nat.le_trans fs (Nat.le_add_right ..))) hp
    · apply in_dirtyData_base (i := 2) (by decide) (nd 2) (Nat.le_trans fs (Nat.le_add_right ..))
      change (legPtrAt (b.dataPtr 2) 0).toNat ≤ x.toNat ∧
        x.toNat < (legPtrAt (b.dataPtr 2) 0).toNat + 104 at hl
      rw [legPtrAt_toNat pf (by decide : (0 : UInt64).toNat < 8)] at hl
      change (b.dataPtr 2).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 2).toNat + 976
      have h0n : (0 : UInt64).toNat = 0 := rfl
      omega
  have lift {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) 0))) : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.stack_then clockFrame (hu.weaken fun _ hx => wall012 hx)
  have hdrI (j : Fin 10) {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))) :=
    b.slot_hdr_info_of_unchanged (nd j) (b.hdr_unchanged_of_inDirtyDataSlots (lift hu) (nd j))
  have keyU (j : Fin 10) {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))) :
      readPubkey u (AccountView.keyPtr (b.slotPtr j.val)) = b.key j := (hdrI j hu).1
  have ownU (j : Fin 10) {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))) :
      readPubkey u (AccountView.ownerPtr (b.slotPtr j.val)) = (b.acct j).owner := (hdrI j hu).2.1
  have lenU (j : Fin 10) {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))) :
      u.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct j).data.size :=
    (hdrI j hu).2.2.1
  have pidU {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) 0))) : readPubkey u b.progIdPtr = mwPid :=
    bundle_progId_stable b (lift hu) (nd 0)
  have hRange8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have hcoh : PortfolioMarginCoherent clk (b.dataPtr 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold PflMmExactRead legSumRead sumLockedMm Specs.legSum
      rw [ctx.rh, hRange8]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, leg0Eq, leg1Eq,
        legZ (UInt64.ofNat 2) (by decide) (by decide), legZ (UInt64.ofNat 3) (by decide) (by decide),
        legZ (UInt64.ofNat 4) (by decide) (by decide), legZ (UInt64.ofNat 5) (by decide) (by decide),
        legZ (UInt64.ofNat 6) (by decide) (by decide), legZ (UInt64.ofNat 7) (by decide) (by decide)]
      decide
    · unfold sumCachedMm Specs.legSum
      rw [ctx.rh, hRange8]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, leg0Eq, leg1Eq,
        legZ (UInt64.ofNat 2) (by decide) (by decide), legZ (UInt64.ofNat 3) (by decide) (by decide),
        legZ (UInt64.ofNat 4) (by decide) (by decide), legZ (UInt64.ofNat 5) (by decide) (by decide),
        legZ (UInt64.ofNat 6) (by decide) (by decide), legZ (UInt64.ofNat 7) (by decide) (by decide)]
      decide
    · unfold sumCachedIm Specs.legSum
      rw [ctx.rh, hRange8]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, leg0Eq, leg1Eq,
        legZ (UInt64.ofNat 2) (by decide) (by decide), legZ (UInt64.ofNat 3) (by decide) (by decide),
        legZ (UInt64.ofNat 4) (by decide) (by decide), legZ (UInt64.ofNat 5) (by decide) (by decide),
        legZ (UInt64.ofNat 6) (by decide) (by decide), legZ (UInt64.ofNat 7) (by decide) (by decide)]
      decide
    · intro j hj
      dsimp only
      intro hdisj
      rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso
        rw [leg0Eq] at hdisj
        exact (by decide : ¬ (mwL0Val.active = 0 ∨ mwL0Val.side = SIDE_FLAT ∨
          mwL0Val.rawBasis = 0)) hdisj
      · exfalso
        rw [leg1Eq] at hdisj
        exact (by decide : ¬ (mwL1Val.active = 0 ∨ mwL1Val.side = SIDE_FLAT ∨
          mwL1Val.rawBasis = 0)) hdisj
      all_goals
        rw [legZ _ (by decide) (by decide)]
        decide
  have hbreach : portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) := by
    unfold portfolioEquityNat portfolioMmNat sumPosPnl Specs.legSum
    rw [ctx.rh, hRange8]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, leg0Eq, leg1Eq,
      legZ (UInt64.ofNat 2) (by decide) (by decide), legZ (UInt64.ofNat 3) (by decide) (by decide),
      legZ (UInt64.ofNat 4) (by decide) (by decide), legZ (UInt64.ofNat 5) (by decide) (by decide),
      legZ (UInt64.ofNat 6) (by decide) (by decide), legZ (UInt64.ofNat 7) (by decide) (by decide)]
    decide
  have hcnt : activeLegCount clk (b.dataPtr 2) = 2 := by
    unfold activeLegCount
    rw [hRange8]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, leg0Eq, leg1Eq,
      legZ (UInt64.ofNat 2) (by decide) (by decide), legZ (UInt64.ofNat 3) (by decide) (by decide),
      legZ (UInt64.ofNat 4) (by decide) (by decide), legZ (UInt64.ofNat 5) (by decide) (by decide),
      legZ (UInt64.ofNat 6) (by decide) (by decide), legZ (UInt64.ofNat 7) (by decide) (by decide)]
    decide
  have hsib : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      let lj := Leg.read clk (legPtrAt (b.dataPtr 2) j)
      lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
      SiblingMarketAt (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.slotPtr 1)
        b.progIdPtr mwSlot (b.slotPtr 9) (if (10 : UInt64) > 9 then (10 : UInt64) - 9 else 0) 0 j clk := by
    intro j hj hne lj hact hside
    by_cases h0 : j = 0
    · exact absurd h0 hne
    by_cases h1 : j = 1
    · subst h1
      have hnz9 : b.slotPtr 9 ≠ 0 := by
        have hs0 : (0 : UInt64).toNat < STACK_MEM_HI.toNat := by decide
        exact fun e => by
          rw [e] at above9
          omega
      have hkEq1 : readPubkey clk (legPtrAt (b.dataPtr 2) 1 + Leg.marketOff) = mwM1Key :=
        congrArg Leg.market leg1Eq
      have hkM0 : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = mwM0Key :=
        keyU 1 (MemStackOr.refl clk _)
      have hkM1 : readPubkey clk (AccountView.keyPtr (b.slotPtr 9)) = mwM1Key :=
        keyU 9 (MemStackOr.refl clk _)
      have hFind1 : findMktInTrailLoop (b.slotPtr 9) (legPtrAt (b.dataPtr 2) 1 + Leg.marketOff) 1 clk =
          .ok (b.slotPtr 9) clk := by
        unfold findMktInTrailLoop
        simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
        have hm9 : clk.mem (b.slotPtr 9) = ABI.nonDupMarker :=
          (clockFrame (b.slotPtr 9) (not_or_intro (Nat.not_lt.mpr above9) (fun hf => hf))).trans
            (facts 9).marker
        have hraw : rawLoadU8 (b.slotPtr 9) clk = .ok ABI.nonDupMarker clk :=
          congrArg (fun x => SvmStep.ok x clk) hm9
        refine bind_step hraw ?_
        simp only [beq_self_eq_true, ↓reduceIte]
        exact bind_step (fwd_pubkeyEq_true _ _ clk (hkM1.trans hkEq1.symm)).run rfl
      have hNc9 : AccountView.nextCursor (b.slotPtr 9) clk = .ok (b.slotPtr 10) clk :=
        nextCursor_congr clockFrame above9 (by
          have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          omega) (fun _ _ hf => hf) ((nextCursor_chain_ok b).1 9 (by decide))
      have hSafe1 : TrailCursorsSafe clk
          (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))
          (b.slotPtr 9) 1 := by
        refine ⟨above9, by
          have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          omega, fun x hx hwl => ?_, b.slotPtr 10, hNc9, trivial⟩
        exact dirty_disj_slotField b (nd 9) (off := 0) (w := 88) (by decide)
          (by
            rw [u64_add_0]
            exact hx) (wall012 hwl)
      have hDisj9 : ∀ x, (inSpan (AccountView.dataPtr (b.slotPtr 9)) Market.size x ∨
          inSpan (AccountView.keyPtr (b.slotPtr 9)) 32 x ∨
          inSpan (AccountView.ownerPtr (b.slotPtr 9)) 32 x ∨
          inSpan (b.slotPtr 9 + ABI.accDataLenOffset) 8 x) →
          ¬ Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x := by
        intro x hx hwl
        rcases hx with hd9 | hk9 | ho9 | hl9
        · exact dirty_disj_data b (nd 9) (dirty := [0, 1, 2]) (by decide) ms1 hd9 (wall012 hwl)
        · exact dirty_disj_slotField b (nd 9) (off := ABI.accKeyOffset) (w := 32) (by decide) hk9
            (wall012 hwl)
        · exact dirty_disj_slotField b (nd 9) (off := ABI.accOwnerOffset) (w := 32) (by decide) ho9
            (wall012 hwl)
        · exact dirty_disj_slotField b (nd 9) (off := ABI.accDataLenOffset) (w := 8) (by decide) hl9
            (wall012 hwl)
      have hKeyV9 : SpanValid (AccountView.keyPtr (b.slotPtr 9)) 32 :=
        mwSlotHdrSpan b facts 9 (off := ABI.accKeyOffset) (w := 32) (by decide)
      have hOwnV9 : SpanValid (AccountView.ownerPtr (b.slotPtr 9)) 32 :=
        mwSlotHdrSpan b facts 9 (off := ABI.accOwnerOffset) (w := 32) (by decide)
      have hLenV9 : SpanValid (b.slotPtr 9 + ABI.accDataLenOffset) 8 :=
        mwSlotHdrSpan b facts 9 (off := ABI.accDataLenOffset) (w := 8) (by decide)
      have hFits1 : SyncFits mwL1Val (mwMVal 2) mwHVal := by
        unfold SyncFits effNat newMarginNat marginAdlFloorNat
        decide
      have hMm1Wit : mwL1Val.cachedMm.toNat = newMarginNat mwL1Val (mwMVal 2) (mwMVal 2).mmBps := by
        unfold newMarginNat effNat marginAdlFloorNat
        decide
      have hIm1 : (Leg.read clk (legPtrAt (b.dataPtr 2) 1)).cachedIm.toNat =
          newMarginNat (Leg.read clk (legPtrAt (b.dataPtr 2) 1))
            (Market.read clk (b.dataPtr 9)) (Market.read clk (b.dataPtr 9)).imBps := by
        rw [leg1Eq, mkt1Clk]
        unfold newMarginNat effNat marginAdlFloorNat
        decide
      have hLen9 : clk.readU64 (b.slotPtr 9 + ABI.accDataLenOffset) = Market.size := by
        have hl := lenU 9 (MemStackOr.refl clk _)
        have hSz : mwM1Acct.data.size = 464 := mwMkt_size 2
        rw [am1, hSz] at hl
        exact hl.trans rfl
      have hEntry1 : mwL1Val.entryK = TypedGeneralLiveness.kSideOf mwL1Val (mwMVal 2) := by
        unfold TypedGeneralLiveness.kSideOf
        decide
      have hFacts1 : LiveMarketFacts (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 1)
          (b.slotPtr 9) b.progIdPtr mwSlot clk := by
        have hc1 : Ctx clk clk (b.dataPtr 0) (b.dataPtr 9) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 1)
            mwDVal (mwMVal 2) mwHVal mwL1Val :=
          ⟨ctx.rd, mkt1Clk, ctx.rh, leg1Eq, MemStackOr.refl _ _⟩
        exact liveFacts hc1 (pf.leg (by decide)).vl
          ((ownU 9 (MemStackOr.refl clk _)).trans (pidU (MemStackOr.refl clk _)).symm)
          hLen9 (by decide) (by decide) (by decide) (by decide)
          hEntry1 (by decide) (by decide) hMm1Wit hFits1
      refine ⟨b.slotPtr 9, hnz9, Or.inr ⟨fun e => ?_, fun e => ?_, by decide, hFind1, hSafe1, hDisj9⟩,
        spM1, hKeyV9, hOwnV9, hLenV9, ?_, hFacts1, hIm1⟩
      · have hek := congrArg (fun p => readPubkey clk (AccountView.keyPtr p)) e
        rw [hkM1, hkM0] at hek
        exact (by decide : mwM1Key ≠ mwM0Key) hek
      · rw [hkM0, hkEq1] at e
        exact (by decide : mwM0Key ≠ mwM1Key) e
      · rw [leg1Eq]
        decide
    · exfalso
      have hj2 : 2 ≤ j.toNat := by
        have hjn0 : j.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
        have hjn1 : j.toNat ≠ 1 := fun e => h1 (UInt64.toNat_inj.mp e)
        omega
      dsimp only [lj] at hact
      rw [legZ j hj hj2] at hact
      exact hact rfl
  have hNum : b.sPre.readU64 ACC_MEM_LO = 10 := (b.validInput.numAccsEq).trans rfl
  have hOp : b.sPre.readU8 (ixSlice b).ptr = 12 := by
    have hb0 := readIxByte b 0 (by decide)
    have hr0 : byteArrayRead liqMode1Ix 0 = 12 := rfl
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hr0] at hb0
    exact hb0
  have hStatus : Market.get_status (b.dataPtr 1) b.sPre = .ok STATUS_ACTIVE b.sPre :=
    mw_get_status_of_read rm
  have keySpan : FrameAuto.WithinSlot b 1 (AccountView.keyPtr (b.slotPtr 1)) 32 :=
    FrameAuto.slot_subspan (off := 8) (nd 1) (by
      change 40 ≤ 88 + (b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  have takerSpan : FrameAuto.WithinSlot b 7 (b.dataPtr 7) PflOff.size :=
    FrameAuto.slot_data_span (nd 7) (Nat.le_trans fs' (Nat.le_add_right _ _))
  have hkLegs : ∀ j : UInt64, j.toNat < 8 → (Leg.read clk (legPtrAt (b.dataPtr 7) j)).active = 0 ∨
      (Leg.read clk (legPtrAt (b.dataPtr 7) j)).side = SIDE_FLAT := fun j hj => by
    rw [legsK j hj]
    exact Or.inl rfl
  have disj7 : ∀ x, inSpan (b.dataPtr 7) PflOff.size x →
      ¬ Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x :=
    fun x hx hw => dirty_disj_data b (nd 7) (dirty := [0, 1, 2]) (by decide) fs' hx (wall012 hw)
  have hSpecs : 10 ≤ b.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact Nat.le_of_eq hml.symm
  let hCond : MultiLegMode1Conditions ACC_MEM_LO b.sPre := {
    dex := b.slotPtr 0, mkt := b.slotPtr 1, victim := b.slotPtr 2, liqTok := b.slotPtr 3
    mint := b.slotPtr 4, vault := b.slotPtr 5, tokProg := b.slotPtr 6, kp := b.slotPtr 7
    ko := b.slotPtr 8
    ix := ixSlice b, pid := b.progIdPtr
    sIn := clk, nAcc := 10, trailStart := b.slotPtr 9
    D := mwDVal, M := mwMVal 1, H := mwHVal, L := mwL0Val, HK := mwHKVal, LK := zeroLeg
    i := 0, k := 0, slot := mwSlot
    unpack := bind_step (fwd_unpack7 b PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl
    num := congrArg (fun x => SvmStep.ok x b.sPre) hNum
    nine := by decide
    mode := by
      unfold loadOptU8
      exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxByte b 1 (by decide))
    qty := by
      unfold loadOptU64
      exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxWord b 2 (by decide))
    checks := hchecks7
    marketDex := (Market.require_dex_ok_iff ..).mpr
      ⟨(congrArg Market.dex rm).trans ((by decide : (mwMVal 1).dex = mwDexKey).trans (key 0).symm), rfl⟩
    victimDex := (PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex rh).trans ((by decide : mwHVal.dex = mwDexKey).trans (key 0).symm),
        rfl⟩
    vaultMint := hvault7
    distinct := (requireKeyNe_ok_iff ..).mpr
      ⟨fun eq => b.key_ne (by decide : (3 : Fin 10) ≠ 5) (nd 3) (nd 5)
        ((key 3).symm.trans (eq.trans (key 5))), rfl⟩
    statusRead := hStatus
    clock := clock
    oracle := by
      unfold checkOracleFresh
      refine bind_step (fieldRun Market.lastOracleSlot ctx.rm)
        (bind_step (fieldRun Market.maxStaleness ctx.rm) (guard ?_))
      decide
    scan := find_leg_from_slots (by decide : (0 : UInt64).toNat < 8) legs
      (fun j hj => absurd hj (Nat.not_lt_zero j))
      ⟨by
        simp only [show (0 : UInt64).toNat = 0 from rfl, mwL0_read_eq]
        decide, by
        simp only [show (0 : UInt64).toNat = 0 from rfl, mwL0_read_eq]
        decide⟩
    marketKey := (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market ctx.rl).trans ((by decide : mwL0Val.market = mwM0Key).trans
        (keyU 1 (MemStackOr.refl clk _)).symm), rfl⟩
    frame := qf
    idx := by decide
    kidx := by decide
    reads := ctx
    kreads := kctx
    room := ⟨spClk ▸ by decide, spClk ▸ by decide⟩
    guards := fun t hW => by
      have w0 : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) := lift hW
      have hu (j : Fin 10) := b.hdr_unchanged_of_inDirtyDataSlots w0 (nd j)
      have info (j : Fin 10) := b.slot_hdr_info_of_unchanged (nd j) (hu j)
      have hv88 (j : Fin 10) : SpanValid (b.slotPtr j.val) 88 := by
        have hI := b.slot_info (nd j)
        have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have h88 : (88 : UInt64).toNat = 88 := rfl
        exact ⟨by omega, by omega⟩
      have hdN (j : Fin 10) (hj : j.val < b.specs.length) : ∀ x, inSpan (nthCursorAt ACC_MEM_LO b.specs j.val)
          (accHeaderSize (b.specs[j.val]'hj)) x → ¬ b.inDirtyDataSlots [0, 1, 2] x := by
        have hs : accHeaderSize (b.specs[j.val]'hj) = 88 := by
          have hd : (b.specs[j.val]'hj).isDup = false := b.hNonDup j (nd j)
          simp only [accHeaderSize, hd, Bool.false_eq_true, ↓reduceIte]
        intro x hx
        rw [hs] at hx
        exact hdr_disj_dirty b (nd j) [0, 1, 2] x hx
      have c6 := MemStackOr.validInput_cursor_readback b.validInput w0 (idx := 6) (by omega)
        (hdN 6 (by omega))
      have c7 := MemStackOr.validInput_cursor_readback b.validInput w0 (idx := 7) (by omega)
        (hdN 7 (by omega))
      have c8 := MemStackOr.validInput_cursor_readback b.validInput w0 (idx := 8) (by omega)
        (hdN 8 (by omega))
      have hrT : PortfolioHeader.read t (b.dataPtr 7) = mwHKVal :=
        (Percolator.Verify.TypedLiqId.pfl_read_frame pfK hW disj7).1.trans kctx.rh
      have prog7 := bundle_progId_stable b w0 (nd 7)
      have inf7 := info 7
      rw [ak] at inf7
      have un7 := (b.slot_unchanged_of_memStackOr
        (w0.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) (nd 7) (by decide)).2
      have mag7 : t.readU32 (AccountView.dataPtr (b.slotPtr 7)) = MAGIC_PORTFOLIO := by
        have e := un7.readU32 (off := 0) (b.slot_spanValid (nd 7)).1 (by
          change 0 + 4 ≤ (UInt64.ofNat (b.acct 7).data.size).toNat
          rw [ak, hKpSz, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by decide)]
          decide)
        have m0 := (facts 7).readU32 0
          (Nat.le_trans (by decide : (0 : UInt64).toNat + 4 ≤ portfolioLayout.totalSize.toNat) ks)
        have hmag7 : byteArrayReadU32 (b.acct 7).data 0 = MAGIC_PORTFOLIO := by
          rw [ak]
          exact mwKp_magic
        rw [u64_add_0] at e m0
        exact e.symm.trans (m0.trans hmag7)
      have hif : (if (if (10 : UInt64) > 9 then (10 : UInt64) - 9 else 0) > 0
          then AccountView.nextCursor (b.slotPtr 8) else pure 0) = AccountView.nextCursor (b.slotPtr 8) :=
        rfl
      refine ⟨c6.1, c7.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hif]
        exact c8.1
      · exact (requireNonDup_ok_iff ..).mpr ⟨c7.2.2.2.1.mpr (b.hNonDup 7 (nd 7)), rfl⟩
      · exact (requireNonDup_ok_iff ..).mpr ⟨c8.2.2.2.1.mpr (b.hNonDup 8 (nd 8)), rfl⟩
      · refine (requireSigner_ok_iff ..).mpr ⟨?_, rfl⟩
        have e := (hu 8).readU8 (off := ABI.accIsSignerOffset) (hv88 8) (by decide)
        exact fun hz => (facts 8).signer_ne (List.mem_singleton.mpr rfl) (e.trans hz)
      · refine (requireWritable_ok_iff ..).mpr ⟨?_, rfl⟩
        have e := (hu 7).readU8 (off := ABI.accIsWritableOffset) (hv88 7) (by decide)
        exact fun hz => (facts 7).writable_ne (wr 7 (by decide)) (e.trans hz)
      · exact (requireKeyNe_ok_iff ..).mpr
          ⟨fun eq => b.key_ne (by decide : (2 : Fin 10) ≠ 7) (nd 2) (nd 7)
            ((info 2).1.symm.trans (eq.trans (info 7).1)), rfl⟩
      · exact bind_step (fwd_checkOwned _ _ _ _
          (inf7.2.1.trans ((show mwKpAcct.owner = mwPid from rfl).trans prog7.symm))
          (inf7.2.2.1.trans (by rw [hKpSz, portfolioLayout_totalSize, UInt64.ofNat_toNat]))).run
          (fwd_checkMagic _ _ _ _ mag7).run
      · exact (PortfolioHeader.require_dex_ok_iff ..).mpr
          ⟨(congrArg PortfolioHeader.dex hrT).trans
            ((show mwHKVal.dex = mwDexKey from rfl).trans (info 0).1.symm), rfl⟩
      · exact (PortfolioHeader.require_owner_ok_iff ..).mpr
          ⟨(congrArg PortfolioHeader.owner hrT).trans
            ((show mwHKVal.owner = mwKoKey from rfl).trans (info 8).1.symm), rfl⟩
    pubkeys := fun t hW => by
      have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2, 7]) :=
        MemStackOr.stack_then clockFrame (hW.weaken fun _ hx => wallSlots _ hx)
      have hdr := b.slot_hdr_info_of_unchanged (nd 1) (b.hdr_unchanged_of_inDirtyDataSlots writes (nd 1))
      have prog := bundle_progId_stable b writes (nd 1)
      rw [am] at hdr
      exact ⟨hdr.2.1.trans ((show mwM0Acct.owner = mwPid from rfl).trans prog.symm),
        hdr.2.2.1.trans (by rw [hM0Sz, UInt64.ofNat_toNat]), hdr.1.trans rfl⟩
    nonzero := by
      have ha : STACK_MEM_HI.toNat ≤ (b.slotPtr 1).toNat := (facts 1).above
      have hs0 : (0 : UInt64).toNat < STACK_MEM_HI.toNat := by decide
      exact fun e => by
        rw [e] at ha
        omega
    keyValid := (facts 1).keySpan
    keyDisj := FrameAuto.slots_disjoint keySpan takerSpan (by decide) (nd 1) (nd 7)
    mktHdr := fun x hx hwl => by
      rcases hx with hk1 | ho1 | hl1 | hp
      · exact dirty_disj_slotField b (nd 1) (dirty := [0, 1, 2]) (off := ABI.accKeyOffset) (w := 32)
          (by decide) hk1 (wall012 hwl)
      · exact dirty_disj_slotField b (nd 1) (dirty := [0, 1, 2]) (off := ABI.accOwnerOffset) (w := 32)
          (by decide) ho1 (wall012 hwl)
      · exact dirty_disj_slotField b (nd 1) (dirty := [0, 1, 2]) (off := ABI.accDataLenOffset) (w := 8)
          (by decide) hl1 (wall012 hwl)
      · exact dirty_disj_progId b (nd 0) (dirty := [0, 1, 2]) hp (wall012 hwl)
    mktHdrValid := ⟨mwSlotHdrSpan b facts 1 (off := ABI.accKeyOffset) (w := 32) (by decide),
      mwSlotHdrSpan b facts 1 (off := ABI.accOwnerOffset) (w := 32) (by decide),
      mwSlotHdrSpan b facts 1 (off := ABI.accDataLenOffset) (w := 8) (by decide),
      ⟨by
        have ha := (facts 0).above
        have hds := (b.disj_stack (nd 0)).1
        have hdp := b.disj_progId (nd 0)
        omega, (b.disj_progId (nd 0)).2⟩⟩
    activeMarket := rfl
    magic := rfl
    fresh := by decide
    activeLeg := by decide
    openLeg := Or.inl rfl
    risk := by decide
    liveOi := by decide
    entry := by
      unfold TypedGeneralLiveness.kSideOf
      decide
    noPnl := rfl
    noCapital := rfl
    noLock := rfl
    noFee := rfl
    fits := by
      unfold SyncFits effNat newMarginNat marginAdlFloorNat
      decide
    mmFresh := by
      unfold newMarginNat effNat marginAdlFloorNat
      decide
    coherent := hcoh
    equityBreach := hbreach
    sibCovered := fun j hj hne => by
      change (Leg.read clk (legPtrAt (b.dataPtr 2) j)).cachedMm.toNat ≤
        (Leg.read clk (legPtrAt (b.dataPtr 2) j)).lockedMm.toNat +
          (Leg.read clk (legPtrAt (b.dataPtr 2) j)).posPnl.toNat
      rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [leg1Eq]
        decide
      all_goals
        rw [legZ _ (by decide) (by decide)]
        decide
    multiLeg := by
      change 2 ≤ activeLegCount clk (b.dataPtr 2)
      omega
    count := by decide
    mm := by decide
    im := by decide
    siblings := hsib
    kfree := rfl
    kocc := fun j hj => by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega
    kmiss := fun j hj => by
      change (Leg.read clk (legPtrAt (b.dataPtr 7) j)).active = 0 ∨
        (Leg.read clk (legPtrAt (b.dataPtr 7) j)).marketId ≠ (mwMVal 1).marketId
      rw [legsK j hj]
      exact Or.inl rfl
    kother := fun j hj _ => hkLegs j hj
    kmm := by decide
    kim := by decide
    kcap := by decide
    kcnt := by decide
    kfits := by
      unfold SyncFits effNat newMarginNat marginAdlFloorNat creditedLeg keeperSettled allocLeg bumped
      decide
    kback := by
      unfold newMarginNat effNat marginAdlFloorNat creditedLeg keeperSettled allocLeg bumped
      decide
    kcover := by
      unfold newMarginNat effNat marginAdlFloorNat creditedLeg keeperSettled allocLeg bumped
      decide
    parse := parseIxOnly_ok b
    ixLen := by
      rw [S.ixLen]
      decide
    opcode := hOp }
  obtain ⟨sPost, hHandler, hDisp, hPost⟩ := multiLeg_mode1_constructive hCond
  obtain ⟨hc2, hc8, hCntDrop, hDexPost, hMktPost, hHdr, hMmDrop, hLeg0, hRawDrop, hSibs,
    ⟨nM, nI, hnM, hnI, hKeep⟩, hKSibs⟩ := hPost
  have hcDrop : activeLegCount sPost (b.dataPtr 2) + 1 = activeLegCount clk (b.dataPtr 2) := hCntDrop
  have hDexClk : DexBucketsConserved (Dex.read clk (b.dataPtr 0)) := by
    rw [ctx.rd]
    unfold DexBucketsConserved
    decide
  have hDexPost' : Dex.read sPost (b.dataPtr 0) = mwDVal := hDexPost
  have hcPost : activeLegCount sPost (b.dataPtr 2) = 1 := by omega
  refine ⟨⟨hCond⟩, clk, sPost, clock, hcnt, hcoh, hbreach, hDexClk, hHandler, hDisp, ?_, hcPost, ?_, ?_,
    hSibs, ?_, ?_⟩
  · rw [hDexPost']
    unfold DexBucketsConserved
    decide
  · rw [ctx.rh]
    exact hMmDrop
  · rw [ctx.rl]
    exact hRawDrop
  · exact (congrArg Leg.rawBasis hKeep).trans (keeperLeg_side_raw _ _ _ _ _ _ _ _ _).2
  · exact (congrArg Leg.side hKeep).trans (keeperLeg_side_raw _ _ _ _ _ _ _ _ _).1

end TwoLegWitness

end Percolator.Verify.TypedLiqMultiLegMode1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMultiLegMode1."
