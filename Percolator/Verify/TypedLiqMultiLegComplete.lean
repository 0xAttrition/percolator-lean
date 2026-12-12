/-
  Complete multi-leg opcode-12 liquidation coverage for Issue #103.
  The target is selected from a synced breach without assumptions about sibling funding.
-/
import Percolator.Verify.TypedLiqMultiLegFinal

namespace Percolator.Verify.TypedLiqMultiLegComplete

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Helpers Percolator.Verify.TypedLiqMode1Exists
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedChainComposition
open LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness LeanSVM.Input
open LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto

open Percolator.Verify.TypedLiqMultiLegExists Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegFinal Percolator.Verify.TypedLiqMultiLegMode1
open LeanSVM.Verify.WireAuto.CpiBufAuto

/-- Selection uses portfolio coherence and sync, including portfolios with several deficient legs. -/
theorem select_target {s : SvmState} {p : Ptr}
    (coherent : PortfolioMarginCoherent s p) (synced : PortfolioSynced s p)
    (breach : portfolioEquityNat s p < portfolioMmNat s p) :
    ∃ i : UInt64, i.toNat < 8 ∧ legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        (Leg.read s (legPtrAt p i)).posPnl.toNat < (Leg.read s (legPtrAt p i)).cachedMm.toNat :=
  exists_eligible_leg_of_synced_breach coherent breach synced

private theorem floor_run_pub {s : SvmState} {a b d : UInt64} (room : StackRoom s 8) (hd : d ≠ 0)
    (fit : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s = .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  obtain ⟨q, t, run, eq, _, stack, mem, _⟩ := mulDiv64_succeeds_full a b d s hd fit room
  have value : q = UInt64.ofNat _ := (UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat eq)
  exact ⟨t, value ▸ run, memStackOr_false_of_stack mem, stack⟩

private theorem deriveAdl_run_pub (oi r : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ t, Core.Kernels.deriveAdlU64 oi r s = .ok (wdAdl oi r) t ∧ MemStackOr s t (fun _ => False) := by
  by_cases stop : r = 0 ∨ oi ≥ r
  · simp only [Core.Kernels.deriveAdlU64, wdAdl, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      stop, ↓reduceIte]
    exact ⟨s, rfl, MemStackOr.refl _ _⟩
  · have le := Nat.le_of_lt (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr (fun h => stop (Or.inr h))))
    have product := Nat.mul_le_mul_right ADL_ONE.toNat le
    rw [Nat.mul_comm oi.toNat ADL_ONE.toNat] at product
    obtain ⟨t, run, mem, _⟩ := floor_run_pub room (fun h => stop (Or.inl h))
      (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul product) ADL_ONE.toNat_lt)
    exact ⟨t, by simpa [Core.Kernels.deriveAdlU64, wdAdl, stop] using run, mem⟩

private theorem oiRed_run_pub (oi r rawB : UInt64) {s : SvmState} (room : StackRoom s 8)
    (hr : rawB.toNat ≤ r.toNat) :
    ∃ t, (if oi == 0 || r == 0 then pure 0 else if rawB == r then pure oi
          else LeanSVM.Math.mulDiv64 rawB oi r) s = .ok (wdOiRed oi r rawB) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 ∧ (wdOiRed oi r rawB).toNat ≤ oi.toNat := by
  simp only [wdOiRed, Bool.or_eq_true, beq_iff_eq]
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.zero_le _⟩
  · split
    · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.le_refl _⟩
    · have bound := Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
      have fit := Nat.lt_of_le_of_lt bound oi.toNat_lt
      obtain ⟨t, run, mem, stack⟩ := floor_run_pub room (fun e => ‹¬ (oi = 0 ∨ r = 0)› (Or.inr e)) fit
      exact ⟨t, run, mem, stack, by simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit] using bound⟩

private theorem close_wd_run_pub {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64) (hSp : StackRoom s 16)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
      else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
          Market.adlShortOff rawB true) s = .ok () s' ∧
      StackStep s s' 16 ∧ Ctx s0 s' d m p lp D (closeWdM M side rawB) H L := by
  let oi := if side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨a, reduce, fa, sa, le⟩ := oiRed_run_pub oi raw rawB (hSp.mono (by omega)) hr
  have ca := c.stackOnly f fa
  have readOi := TypedMultiMarketOutageExit.load_sideSel s m side Market.oiLongOff Market.oiShortOff _ _
    (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm)
  have readRaw := TypedMultiMarketOutageExit.load_sideSel s m side Market.rawBasisLongOff
    Market.rawBasisShortOff _ _ (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)
  change _ = SvmStep.ok oi s at readOi
  change _ = SvmStep.ok raw s at readRaw
  by_cases hl : side = SIDE_LONG
  all_goals simp only [closeWdM, beq_iff_eq, hl, ↓reduceIte] at readOi readRaw ⊢
  case' pos =>
    obtain ⟨_, putOi, sp1, c1⟩ := ctx_set_Market_oiLong f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp2, c2⟩ := ctx_set_Market_rawBasisLong f c1 (raw - rawB)
  case' neg =>
    obtain ⟨_, putOi, sp1, c1⟩ := ctx_set_Market_oiShort f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp2, c2⟩ := ctx_set_Market_rawBasisShort f c1 (raw - rawB)
  all_goals
    have room := (StackStep.room_after (need := 8) (k := 8) hSp sa).of_sp_eq (sp2.trans sp1)
    obtain ⟨_, adl, fw⟩ := deriveAdl_run_pub (oi - wdOiRed oi raw rawB) (raw - rawB) room
    have cb := c2.stackOnly f fw
    let nextAdl := wdAdl (oi - wdOiRed oi raw rawB) (raw - rawB)
  case' pos => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlLong f cb nextAdl
  case' neg => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlShort f cb nextAdl
  all_goals
    refine ⟨t, ?run, TypedLiqPhases.closeSingleLegSide_stack _ _ _ _ _ _ hSp ?run, ?_⟩
    case run =>
      unfold Core.Kernels.closeSingleLegSide
      refine bind_step readOi (bind_step readRaw ?_)
      rw [ite_eq_right (by decide)]
      refine bind_step (checkedSub64_succeeds _ _ _ _ hr) ?_
      by_cases flat : (oi == 0 || raw == 0) = true
      all_goals simp only [flat, ↓reduceIte] at reduce ⊢
      all_goals try apply HandlerStepAuto.step_if_bind
      all_goals exact bind_step reduce (bind_step (checkedSub64_succeeds _ _ _ a le)
        (bind_step putOi (bind_step putRaw (bind_step adl putAdl))))
    simpa only [nextAdl, oi, raw, hl, ↓reduceIte] using post

private theorem lossMkt_margin_fields (M : Market) (pnlBurned c capDeb : UInt64) (toWd : Bool) :
    let M' := lossMkt M pnlBurned c capDeb toWd
    M'.magic = M.magic ∧ M'.marketId = M.marketId ∧ M'.dex = M.dex ∧
    M'.markPrice = M.markPrice ∧ M'.lastOracleSlot = M.lastOracleSlot ∧
    M'.maxStaleness = M.maxStaleness ∧ M'.imBps = M.imBps ∧ M'.mmBps = M.mmBps ∧
    M'.liqFeeBps = M.liqFeeBps ∧ M'.minMm = M.minMm ∧
    M'.oiLong = M.oiLong ∧ M'.oiShort = M.oiShort ∧
    M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort ∧
    M'.kLong = M.kLong ∧ M'.kShort = M.kShort ∧ M'.activeLegs = M.activeLegs ∧
    M'.status = (if toWd then STATUS_WINDDOWN else M.status) := by
  unfold lossMkt creditMkt
  dsimp only
  split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem adlActiveM_fields (M : Market) (side : UInt8) (rawClose eff : UInt64)
    (hs : side = SIDE_LONG ∨ side = SIDE_SHORT) :
    let M' := adlActiveM M side rawClose eff
    M'.activeLegs = M.activeLegs ∧ M'.minMm = M.minMm ∧
    (if side = SIDE_LONG then M'.rawBasisLong else M'.rawBasisShort) =
      (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) - rawClose := by
  unfold adlActiveM closeWdM
  split
  all_goals rcases hs with rfl | rfl
  all_goals simp [SIDE_LONG, SIDE_SHORT]

/-- Constructive `adlActive` execution on any active balanced-OI market (`M.oiLong = M.oiShort`),
supporting both the ADL haircut path and the `ADL_MIN`-floor wind-down transition. -/
private theorem multiLeg_mode0_setup {mkt : AccountView} {pid : Ptr} {tp : AccountView}
    {nAcc trailStart : UInt64} {t : SvmState} (room : StackRoom t 49)
    (hcur : ∀ X, MemStackOr t X (fun _ => False) →
      (if (if nAcc > 7 then nAcc - 7 else 0) > 0 then AccountView.nextCursor tp else pure 0) X =
        .ok trailStart X) :
    multiLegMode0Setup mkt pid tp nAcc t =
      .ok (freshSetupState mkt pid trailStart (if nAcc > 7 then nAcc - 7 else 0) t).stackSp
        (freshSetupState mkt pid trailStart (if nAcc > 7 then nAcc - 7 else 0) t) := by
  have lo := room.1
  have hi := room.2
  change t.stackSp.toNat ≤ 12884901888 at hi
  have an : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
    change 8 ≤ _
    omega)
  have mem : MemStackOr t (({ t with stackSp := t.stackSp - 8 }).writeU64 (t.stackSp - 8) mkt)
      (fun _ => False) :=
    LeanSVM.Verify.WireAuto.CpiBufAuto.stackOnly_writeU64 (s := t) (a := t.stackSp - 8) mkt (by
      change (t.stackSp - 8).toNat + 8 ≤ 12884901888
      omega)
  have c1 := hcur _ mem
  unfold multiLegMode0Setup
  have a8 := TypedLiqMode1Exists.alloc_ok t 8 8 (by decide)
  have a40 := TypedLiqMode1Exists.alloc_ok
    (({ t with stackSp := t.stackSp - 8 }).writeU64 (t.stackSp - 8) mkt) 40 40 (by decide)
  have st (s : SvmState) (q o v : UInt64) : storeU64 q o v s = .ok () (s.writeU64 (q + o) v) :=
    (storeU64_ok_iff ..).mpr rfl
  refine bind_step a8 (bind_step (st _ _ 0 _) ?_)
  dsimp only
  rw [u64_add_0]
  by_cases htc : (if nAcc > 7 then nAcc - 7 else 0) > 0
  · simp only [htc, ↓reduceIte] at c1 ⊢
    refine bind_step c1 (bind_step a40 ?_)
    simp only [st, Bind.bind, SolanaM.bind, pure, SolanaM.pure, freshSetupState, u64_add_0,
      writeU64_stackSp]
  · simp only [htc, ↓reduceIte] at c1 ⊢
    refine bind_step c1 (bind_step a40 ?_)
    simp only [st, Bind.bind, SolanaM.bind, pure, SolanaM.pure, freshSetupState, u64_add_0,
      writeU64_stackSp]

/-- Multi-leg Mode 0 liquidation preconditions directly tied to Core's `equity < mm`
(`portfolioEquityNat < portfolioMmNat` across all 8 leg slots) under `PortfolioMarginCoherent`.
Supports arbitrary active legs (`1 ≤ activeLegCount ≤ 8`), trailing markets (`nAcc ≥ 7`),
pending PnL, capital, locked margin, market buffer, and liquidation fee bps. -/
structure MultiLegMode0Conditions (input : Ptr) (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  liqTok : AccountView
  mint : AccountView
  vault : AccountView
  tokProg : AccountView
  ix : LeanSVM.ByteSlice
  pid : Ptr
  sIn : SvmState
  nAcc : UInt64
  trailStart : UInt64
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  i : UInt64
  slot : UInt64
  unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s
  num : Input.numAccounts input s = .ok nAcc s
  mode : loadOptU8 ix.ptr ix.len 1 s = .ok 0 s
  qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s
  checks : TypedLiqMode1.checkDMP dex mkt victim pid s = .ok () s
  marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s
  victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
    PErr.dexMismatch s = .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s
  statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s
  clock : Core.Kernels.getClockSlot s = .ok slot sIn
  oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn
  scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn
  marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt)
    PErr.marketMismatch sIn = .ok () sIn
  frame : PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
  idx : i.toNat < 8
  reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  room : StackRoom sIn 512
  trailRun : ∀ u, MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
    (if (if nAcc > 7 then nAcc - 7 else 0) > 0 then AccountView.nextCursor tokProg else pure 0) u =
      .ok trailStart u
  pubkeys : ∀ u, MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
    readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid ∧
    u.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧
    readPubkey u (AccountView.keyPtr mkt) = L.market
  nonzero : mkt ≠ 0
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
  coherent : PortfolioMarginCoherent sIn (AccountView.dataPtr victim)
  equityBreach : portfolioEquityNat sIn (AccountView.dataPtr victim) <
    portfolioMmNat sIn (AccountView.dataPtr victim)
  eligible : H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat < L.cachedMm.toNat
  shortfall : 0 < legShortfallNat H L M
  fits : SyncFits L M H
  totPnl : L.posPnl.toNat ≤ M.totalPosPnl.toNat
  capDex : H.capital.toNat + L.lockedMm.toNat ≤ D.totalCapital.toNat
  bufDex : M.buffer.toNat ≤ D.totalBuffer.toNat
  insMktFit : M.insurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  insDexFit : D.totalInsurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  realMktFit : M.realizedPool.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  resDexFit : D.totalResidual.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  feeLe : M.liqFeeBps.toNat ≤ BPS_DEN.toNat
  rawFits : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
  balOi : M.oiLong = M.oiShort
  oiLongLe : M.oiLong.toNat ≤ M.rawBasisLong.toNat
  oiShortLe : M.oiShort.toNat ≤ M.rawBasisShort.toNat
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    let lj := Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)
    lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
    SiblingMarketAt (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      mkt pid slot trailStart (if nAcc > 7 then nAcc - 7 else 0) i j sIn
  parse : Input.parseIxOnly input s = .ok (nAcc, dex, ix, pid) s
  ixLen : 1 ≤ ix.len.toNat
  opcode : s.readU8 ix.ptr = 12

/-- Exact multi-leg Mode 0 outcome, including strict reduction of `rawBasis` and portfolio
`totalMm`, exact DEX/market/header updates, and preservation of all 7 sibling leg slots. -/
def MultiLegMode0Post {input : Ptr} {s : SvmState} (h : MultiLegMode0Conditions input s)
    (t : SvmState) : Prop :=
  let p := AccountView.dataPtr h.victim
  let sf := UInt64.ofNat (legLossNat h.L h.M - (h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat))
  let chg := minU sf h.M.buffer
  let capDeb := h.H.capital + h.L.lockedMm
  let toWd := decide (h.M.buffer.toNat ≤ sf.toNat)
  let mSettled := lossMkt h.M h.L.posPnl chg capDeb toWd
  1 ≤ activeLegCount h.sIn p ∧ activeLegCount h.sIn p ≤ 8 ∧
  activeLegCount t p + 1 = activeLegCount h.sIn p ∧
  Dex.read t (AccountView.dataPtr h.dex) = lossDex h.D h.M chg capDeb ∧
  (∃ eff, Market.read t (AccountView.dataPtr h.mkt) =
    { (if toWd then closeWdM mSettled h.L.side h.L.rawBasis
       else adlActiveM mSettled h.L.side h.L.rawBasis eff) with
      activeLegs := h.M.activeLegs - 1 }) ∧
  PortfolioHeader.read t p =
    { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0
               totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0
               capital := 0
               totalLockedMm := h.H.totalLockedMm - h.L.lockedMm } ∧
  (PortfolioHeader.read t p).totalMm.toNat < h.H.totalMm.toNat ∧
  Leg.read t (legPtrAt p h.i) = zeroLeg ∧
  (Leg.read t (legPtrAt p h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ h.i → Leg.read t (legPtrAt p j) = Leg.read h.sIn (legPtrAt p j))

private theorem multiLeg_mode0_wire_prefix {input : Ptr} {s : SvmState}
    (h : MultiLegMode0Conditions input s)
    {sf : UInt64} {t post : SvmState} {D' : Dex} {M' : Market} {nM nI : UInt64}
    (positive : sf > 0)
    (settle : settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) h.i h.slot true h.sIn = .ok sf t)
    (ct : Ctx h.sIn t (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i) D' M'
      { h.H with totalMm := (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) + nM
                 totalIm := (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) + nI
                 capital := 0
                 totalLockedMm := h.H.totalLockedMm - h.L.lockedMm }
      { h.L with entryK := kSideOf h.L h.M, posPnl := 0, cachedMm := nM, cachedIm := nI,
                 lockedMm := 0, lastRefreshSlot := h.slot, bankruptMark := 0,
                 postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0 })
    (next : (do
      let ctx ← multiLegMode0Setup h.mkt h.pid h.tokProg h.nAcc
      checkAllLegsFreshLoop (AccountView.dataPtr h.victim) ctx h.slot 0 false
      TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt (AccountView.dataPtr h.victim) h.i) 0 h.L.rawBasis 0 0 0 nM sf 0 h.L.side
        (TypedLiqPhases.mode0Phase (AccountView.dataPtr h.mkt) (AccountView.dataPtr h.victim)
          h.i h.L.side h.L.rawBasis h.slot)) t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sfBool := decide_eq_true positive
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have sideBool := bne_iff_ne.mpr sideNe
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
  simp only [sfBool, Bool.true_or, ↓reduceIte, UInt64.sub_self,
    (show ((0 : UInt8) == 1) = false from rfl), Bool.false_eq_true]
  refine (Eq.mp ?_ next)
  congr 1
  simp only [multiLegMode0Setup, TypedLiqPhases.liqPostFresh, TypedLiqPhases.liqFeeThen,
    TypedLiqPhases.mode0Phase, TypedLiqPhases.adlActive, bind_assoc, pure_bind, sfBool,
    Bool.true_or, ↓reduceIte, (show ((0 : UInt8) == 1) = false from rfl),
    (show ¬ (0 : UInt64) > 0 by decide), TypedLiqPhases.ite_bind_solana]
  all_goals rfl

/-- Constructive multi-leg Mode 0 liquidation (`mode = 0`) with explicit `Op17Wall` frame. -/
theorem multiLeg_mode0_constructive_framed {input : Ptr} {s : SvmState}
    (h : MultiLegMode0Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode0Post h sPost ∧
      MemStackOr h.sIn sPost (Op17Wall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
        (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i)) := by
  let d := AccountView.dataPtr h.dex
  let m := AccountView.dataPtr h.mkt
  let p := AccountView.dataPtr h.victim
  let tc := if h.nAcc > 7 then h.nAcc - 7 else 0
  have f := h.frame.leg h.idx
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have hSingleLe := coherent_single_le_totals h.coherent h.idx
  have hLockLe : h.L.lockedMm.toNat ≤ h.H.totalLockedMm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.1
  have hMmLe : h.L.cachedMm.toNat ≤ h.H.totalMm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.2.1
  have hImLe : h.L.cachedIm.toNat ≤ h.H.totalIm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.2.2
  have hUnderMm := h.eligible
  have hPosCachedMm : 0 < h.L.cachedMm.toNat := by omega
  have hShortfallPos : h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat <
      legLossNat h.L h.M := by
    have positive := h.shortfall
    unfold legShortfallNat at positive
    omega
  have losing : kSideOf h.L h.M < h.L.entryK := by
    by_cases losing : kSideOf h.L h.M < h.L.entryK
    · exact losing
    · have zero : legLossNat h.L h.M = 0 := by rw [legLossNat, ite_eq_right losing]
      omega
  obtain ⟨sf, t, nM, nI, settle, posSf, valSf, ct, stepSettle, valM, valI⟩ :=
    multiLeg_settleAndRefreshLeg_loss_exists h.frame h.idx h.slot h.reads (h.room.mono (by omega))
      sideNe h.risk losing h.activeMarket h.fits hShortfallPos h.totPnl hLockLe
      h.capDex h.bufDex h.insMktFit h.insDexFit h.realMktFit h.resDexFit
  let chg := minU sf h.M.buffer
  let capDeb := h.H.capital + h.L.lockedMm
  let toWd := decide (h.M.buffer.toNat ≤ sf.toNat)
  let D1 := lossDex h.D h.M chg capDeb
  let M1 := lossMkt h.M h.L.posPnl chg capDeb toWd
  let H1 : PortfolioHeader :=
    { h.H with totalMm := (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) + nM
               totalIm := (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) + nI
               capital := 0
               totalLockedMm := h.H.totalLockedMm - h.L.lockedMm }
  let L1 : Leg :=
    { h.L with entryK := kSideOf h.L h.M, posPnl := 0, cachedMm := nM, cachedIm := nI,
               lockedMm := 0, lastRefreshSlot := h.slot, bankruptMark := 0,
               postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0 }
  have roomT : StackRoom t 456 := stepSettle.room_after (h.room.mono (by omega))
  let a := freshSetupState h.mkt h.pid h.trailStart tc t
  obtain ⟨setup0, nzA, stepA, memA⟩ := freshSetup_exists h.mkt h.pid h.trailStart tc t
    (roomT.mono (by omega))
  have wT : MemStackOr h.sIn t (Op17Wall d m p (legPtrAt p h.i)) := op17_wall_of_ctx f ct
  have setupM : multiLegMode0Setup h.mkt h.pid h.tokProg h.nAcc t = .ok a.stackSp a :=
    multiLeg_mode0_setup (roomT.mono (by omega)) fun X hX =>
      h.trailRun X (wT.trans_same (hX.weaken fun _ => False.elim))
  have ca := ct.stackOnly f (memA.weaken fun _ => False.elim)
  have roomA : StackRoom a 408 := stepA.room_after (roomT.mono (by omega))
  obtain ⟨rpid, rarr, rcnt, -, -, rhead⟩ :=
    freshSetup_reads_gen h.mkt h.pid h.trailStart tc t (roomT.mono (by omega))
  have hmFields :
      M1.magic = h.M.magic ∧ M1.marketId = h.M.marketId ∧ M1.dex = h.M.dex ∧
      M1.markPrice = h.M.markPrice ∧ M1.lastOracleSlot = h.M.lastOracleSlot ∧
      M1.maxStaleness = h.M.maxStaleness ∧ M1.imBps = h.M.imBps ∧ M1.mmBps = h.M.mmBps ∧
      M1.liqFeeBps = h.M.liqFeeBps ∧ M1.minMm = h.M.minMm ∧
      M1.oiLong = h.M.oiLong ∧ M1.oiShort = h.M.oiShort ∧
      M1.rawBasisLong = h.M.rawBasisLong ∧ M1.rawBasisShort = h.M.rawBasisShort ∧
      M1.kLong = h.M.kLong ∧ M1.kShort = h.M.kShort ∧ M1.activeLegs = h.M.activeLegs ∧
      M1.status = (if toWd then STATUS_WINDDOWN else h.M.status) :=
    lossMkt_margin_fields h.M h.L.posPnl chg capDeb toWd
  obtain ⟨hMagic, hMid, hDexF, hMark, hSlot, hStale, hImBps, hMmBps, hFeeBps, hMinMm,
    hOiL, hOiS, hRawL, hRawS, hKL, hKS, hLegs, hSt⟩ := hmFields
  have hEffL1 : effNat L1 M1 = effNat h.L h.M := by
    dsimp only [effNat, L1]
    rw [hOiL, hOiS, hRawL, hRawS]
  have hNewL1 (b : UInt64) : newMarginNat L1 M1 b = newMarginNat h.L h.M b := by
    dsimp only [newMarginNat]
    rw [hEffL1, hMark, hMinMm, hOiL, hOiS, hRawL, hRawS]
  have hfmFit : (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat +
      nM.toNat < 2 ^ 64 := by
    rw [valM]
    exact h.fits.2.2.2.2.2.1
  have hfiFit : (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat +
      nI.toNat < 2 ^ 64 := by
    rw [valI]
    exact h.fits.2.2.2.2.2.2.1
  have hfitT : SyncFits L1 M1 H1 := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, -, _⟩ := h.fits
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _, ?_⟩
    · simpa only [hEffL1, hMark] using f1
    · simpa only [hEffL1, hMark, hMmBps] using f2
    · simpa only [hEffL1, hMark, hMmBps, L1, hOiL, hOiS, hRawL, hRawS] using f3
    · simpa only [hEffL1, hMark, hImBps] using f4
    · simpa only [hEffL1, hMark, hImBps, L1, hOiL, hOiS, hRawL, hRawS] using f5
    · rw [hNewL1, hMmBps]
      dsimp only [H1, L1]
      rw [tot_back _ nM hfmFit]
      exact f6
    · rw [hNewL1, hImBps]
      dsimp only [H1, L1]
      rw [tot_back _ nI hfiFit]
      exact f7
    · dsimp only [H1]
      rw [UInt64.toNat_zero, Nat.zero_add]
      exact H1.totalLockedMm.toNat_lt
  have h1Bound (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ h.i) :
      (Leg.read h.sIn (legPtrAt p j)).cachedMm.toNat ≤ H1.totalMm.toNat ∧
      (Leg.read h.sIn (legPtrAt p j)).cachedIm.toNat ≤ H1.totalIm.toNat ∧
      (Leg.read h.sIn (legPtrAt p j)).lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 := by
    have h2 := coherent_leg_le_totals h.coherent h.idx hj hne
    have h2l : h.L.lockedMm.toNat + (Leg.read h.sIn (legPtrAt p j)).lockedMm.toNat ≤
        h.H.totalLockedMm.toNat := by
      simpa only [p, h.reads.rl, h.reads.rh] using h2.1
    have h2m : h.L.cachedMm.toNat + (Leg.read h.sIn (legPtrAt p j)).cachedMm.toNat ≤
        h.H.totalMm.toNat := by
      simpa only [p, h.reads.rl, h.reads.rh] using h2.2.1
    have h2i : h.L.cachedIm.toNat + (Leg.read h.sIn (legPtrAt p j)).cachedIm.toNat ≤
        h.H.totalIm.toNat := by
      simpa only [p, h.reads.rl, h.reads.rh] using h2.2.2
    have hgm : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr (by omega)
    have hgi : h.H.totalIm ≥ h.L.cachedIm := UInt64.le_iff_toNat_le.mpr (by omega)
    have hfm : (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat +
        nM.toNat < 2 ^ 64 := by
      rw [valM]
      exact h.fits.2.2.2.2.2.1
    have hfi : (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat +
        nI.toNat < 2 ^ 64 := by
      rw [valI]
      exact h.fits.2.2.2.2.2.2.1
    dsimp only [H1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfm, ite_eq_left hgm, UInt64.toNat_sub_of_le _ _ hgm]
      omega
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfi, ite_eq_left hgi, UInt64.toNat_sub_of_le _ _ hgi]
      omega
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLockLe)]
      omega
    · rw [UInt64.toNat_zero, Nat.zero_add]
      exact (h.H.totalLockedMm - h.L.lockedMm).toNat_lt
  have hTargetSup : ∀ u, Below a u (fun _ => False) →
      Nonempty (SuppliedLiveLeg p (legPtrAt p h.i) a.stackSp h.slot u) := by
    intro u hb
    have aspLt : a.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have r2 := roomA.2
      change a.stackSp.toNat ≤ 12884901888 at r2
      exact r2
    have wAu : MemStackOr a u (fun _ => False) := MemBelowSpOr.to_memStackOr hb.1 aspLt
    have wU : MemStackOr h.sIn u (Op17Wall d m p (legPtrAt p h.i)) :=
      (wT.trans_same (memA.weaken fun _ => False.elim)).trans_same (wAu.weaken fun _ hf => hf.elim)
    have cu := ca.stackOnly f wAu
    obtain ⟨own, sz, mkey⟩ := h.pubkeys u wU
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
        omega) (fun _ _ hf => hf)).trans rhead
    have hEntryT : L1.entryK = TypedGeneralLiveness.kSideOf L1 M1 := by
      dsimp only [L1, TypedGeneralLiveness.kSideOf]
      rw [hKL, hKS]
    have hFreshT : (if h.slot ≥ M1.lastOracleSlot then h.slot - M1.lastOracleSlot else 0) ≤
        M1.maxStaleness := by
      rw [hSlot, hStale]
      exact h.fresh
    have hPostT : L1.postOracle = if M1.lastOracleSlot == h.slot then 1 else 0 := by
      dsimp only [L1]
      rw [hSlot]
    have hMmT : L1.cachedMm.toNat = newMarginNat L1 M1 M1.mmBps := by
      dsimp only [L1]
      rw [hNewL1, hMmBps]
      exact valM
    have hMktEq : readPubkey u (AccountView.keyPtr h.mkt) = readPubkey u (legPtrAt p h.i + Leg.marketOff) := by
      rw [mkey]
      exact congrArg Leg.market cu.rl.symm
    have hOwnU' : readPubkey u (AccountView.ownerPtr h.mkt) = readPubkey u (u.readU64 a.stackSp) := by
      rw [c0, rpid]
      exact own
    have hMag' : M1.magic = MAGIC_MARKET := by
      rw [hMagic]
      exact h.magic
    have factsT := liveFacts cu f.vl (pid := u.readU64 a.stackSp) (slot := h.slot)
      hOwnU' sz hMag' (by simpa [L1] using sideNe) (by simpa [L1] using h.risk) (by rfl) hEntryT
      hPostT hFreshT hMmT hfitT
    exact ⟨suppliedOf h.mkt h.nonzero factsT (c16.trans rcnt) (c8.trans rarr) cHead hMktEq⟩
  obtain ⟨b, freshRun, cb, hb, roomB⟩ := checkAllLegsFreshLoop_multiLeg_exists h.frame h.idx ct
    wT (roomT := roomT.mono (by omega)) (rem := 152) (by rfl) hTargetSup h.siblings
    (fun j hj hne hsib hmEq u hbu => by
      have aspLt : a.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
        have r2 := roomA.2
        change a.stackSp.toNat ≤ 12884901888 at r2
        exact r2
      have wAu : MemStackOr a u (fun _ => False) := MemBelowSpOr.to_memStackOr hbu.1 aspLt
      have wU : MemStackOr h.sIn u (Op17Wall d m p (legPtrAt p h.i)) :=
        (wT.trans_same (memA.weaken fun _ => False.elim)).trans_same (wAu.weaken fun _ hf => hf.elim)
      have hcu : Ctx h.sIn u d m p (legPtrAt p h.i) D1 M1 H1 L1 :=
        ca.stackOnly f wAu
      have hb1 := h1Bound j hj hne
      exact multiLeg_sibFacts_of_settled h.frame h.idx hj hne hcu wU hsib rfl hmEq
        ⟨hMagic, hKL, hKS, hSlot, hStale, hMark, hImBps, hMmBps, hMinMm, hOiL, hOiS, hRawL, hRawS⟩
        h.reads.rm h.mktHdr h.mktHdrValid hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2)
    (fun j hj hne hsib _ => by
      have hb1 := h1Bound j hj hne
      exact multiLeg_sibTrailFit_of_settled hsib hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2)
    h.mktHdr h.mktHdrValid
  obtain ⟨effFee, e, effRun, effVal, effStep⟩ := sideEffQty_exists cb.rm L1 sideNe h.risk
    (roomB.mono (by omega))
  have ce := cb.stackOnly f effStep.2.1
  have roomE : StackRoom e 144 := effStep.1.room_after (roomB.mono (by omega))
  have effVal' : effFee.toNat = effNat h.L h.M := hEffL1 ▸ effVal
  have hNotFit : (effFee.toNat * M1.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 := by
    rw [effVal', hMark]
    exact h.fits.1
  obtain ⟨notional, v, notRun, -, -, notStep, notMem, -⟩ :=
    mulDiv64Ceil_succeeds_full effFee M1.markPrice POS_SCALE e (by decide) hNotFit
      (roomE.mono (by omega))
  have cv := ce.stackOnly f (memStackOr_false_of_stack notMem)
  have roomV : StackRoom v 136 := notStep.room_after (roomE.mono (by omega))
  have hFeeProd : notional.toNat * M1.liqFeeBps.toNat / BPS_DEN.toNat < 2 ^ 64 := by
    rw [hFeeBps]
    have hmul : notional.toNat * h.M.liqFeeBps.toNat ≤ BPS_DEN.toNat * notional.toNat := by
      rw [Nat.mul_comm BPS_DEN.toNat notional.toNat]
      exact Nat.mul_le_mul_left notional.toNat h.feeLe
    have hdiv : notional.toNat * h.M.liqFeeBps.toNat / BPS_DEN.toNat ≤ notional.toNat :=
      Nat.div_le_of_le_mul hmul
    have hnotLt : notional.toNat < 2 ^ 64 := notional.toNat_lt
    omega
  obtain ⟨maxFee, vf, feeRun, _, _, feeStep, feeMem, _⟩ :=
    mulDiv64_succeeds_full notional M1.liqFeeBps BPS_DEN v (by decide) hFeeProd (roomV.mono (by omega))
  have cvf := cv.stackOnly f (memStackOr_false_of_stack feeMem)
  have roomVf : StackRoom vf 128 := feeStep.room_after (roomV.mono (by omega))
  have hLiqFeeZero : (if maxFee < 0 then maxFee else 0) = 0 := by
    rw [ite_eq_right (fun hn => Nat.not_lt_zero _ (UInt64.lt_iff_toNat_lt.mp hn))]
  have hM1Raw : L1.rawBasis.toNat ≤ (if L1.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort).toNat := by
    simpa only [L1, hRawL, hRawS] using h.rawFits
  have hM1Cnt : 1 ≤ M1.activeLegs.toNat := by
    rw [hLegs]
    exact h.count
  have hMmDrop : H1.totalMm.toNat - nM.toNat + M1.minMm.toNat < 2 ^ 64 := by
    have htm : H1.totalMm.toNat = (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat +
        nM.toNat := by
      dsimp only [H1]
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfmFit]
    rw [htm, hMinMm]
    have h1 := h.mm
    omega
  have hImDrop : H1.totalIm.toNat - nI.toNat + M1.minMm.toNat < 2 ^ 64 := by
    have hti : H1.totalIm.toNat = (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat +
        nI.toNat := by
      dsimp only [H1]
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfiFit]
    rw [hti, hMinMm]
    have h1 := h.im
    omega
  obtain ⟨effAdl, mClosed, sMid, phaseRun, cMid, hClosedEq, stepMid⟩ : ∃ effAdl mClosed sMid,
      (if M1.status == STATUS_WINDDOWN then
         if h.L.side == SIDE_LONG then
           closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff h.L.rawBasis true
         else
           closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff h.L.rawBasis true
       else TypedLiqPhases.adlActive m h.L.side h.L.rawBasis) vf = .ok () sMid ∧
      Ctx h.sIn sMid d m p (legPtrAt p h.i) D1 mClosed H1 L1 ∧
      mClosed = (if toWd then closeWdM M1 h.L.side h.L.rawBasis else adlActiveM M1 h.L.side h.L.rawBasis effAdl) ∧
      StackStep vf sMid 48 := by
    by_cases hwd : toWd = true
    · have hstWd : M1.status = STATUS_WINDDOWN := by
        rw [hSt, hwd]
        rfl
      obtain ⟨sMid, hClose, hStepC, cMid⟩ :=
        close_wd_run_pub f cvf h.L.side h.L.rawBasis (roomVf.mono (by omega)) hM1Raw
      refine ⟨0, closeWdM M1 h.L.side h.L.rawBasis, sMid, ?_, cMid, by simp [hwd], hStepC.mono (by omega)⟩
      rw [hstWd, ite_eq_left (by decide)]
      exact hClose
    · have hwdF : toWd = false := Bool.eq_false_iff.mpr hwd
      have hstAct : M1.status = STATUS_ACTIVE := by
        rw [hSt]
        simp [hwdF, h.activeMarket]
      have hNotWd : ¬ (M1.status == STATUS_WINDDOWN) = true := by
        rw [hstAct]
        decide
      have hM1Bal : M1.oiLong = M1.oiShort := by
        rw [hOiL, hOiS]
        exact h.balOi
      have hM1OiL : M1.oiLong.toNat ≤ M1.rawBasisLong.toNat := by
        rw [hOiL, hRawL]
        exact h.oiLongLe
      have hM1OiS : M1.oiShort.toNat ≤ M1.rawBasisShort.toNat := by
        rw [hOiS, hRawS]
        exact h.oiShortLe
      obtain ⟨effAdl, sMid, hAdl, cMid, hStepA⟩ := multiLeg_adlActive_exists h.frame h.idx cvf
        (roomVf.mono (by omega)) h.L.side h.openLeg h.L.rawBasis hM1Raw hM1Bal hM1OiL hM1OiS
      refine ⟨effAdl, adlActiveM M1 h.L.side h.L.rawBasis effAdl, sMid, ?_, cMid, by simp [hwdF], hStepA⟩
      rw [ite_eq_right hNotWd]
      exact hAdl
  have roomMid : StackRoom sMid 80 := stepMid.room_after (roomVf.mono (by omega))
  have hmClosedFields : mClosed.activeLegs = M1.activeLegs ∧ mClosed.minMm = M1.minMm := by
    rw [hClosedEq]
    split
    · unfold closeWdM
      split
      all_goals exact ⟨rfl, rfl⟩
    · exact ⟨(adlActiveM_fields M1 h.L.side h.L.rawBasis effAdl h.openLeg).1,
        (adlActiveM_fields M1 h.L.side h.L.rawBasis effAdl h.openLeg).2.1⟩
  have hDebMm : (if H1.totalMm ≥ L1.cachedMm then H1.totalMm - L1.cachedMm else 0).toNat +
      mClosed.minMm.toNat < 2 ^ 64 := by
    rw [hmClosedFields.2, hMinMm]
    dsimp only [H1, L1]
    rw [tot_back _ nM hfmFit]
    exact h.mm
  have hDebIm : (if H1.totalIm ≥ L1.cachedIm then H1.totalIm - L1.cachedIm else 0).toNat +
      mClosed.minMm.toNat < 2 ^ 64 := by
    rw [hmClosedFields.2, hMinMm]
    dsimp only [H1, L1]
    rw [tot_back _ nI hfiFit]
    exact h.im
  obtain ⟨sPost, debRun, dexPost, mktPost, hdrPost, legPost, othPost, wallPost⟩ :=
    multiLeg_debitFreeK_exists h.frame h.idx h.slot cMid (roomMid.mono (by omega)) h.activeLeg rfl
      (Nat.zero_le _) (hmClosedFields.1 ▸ hM1Cnt) hDebMm hDebIm
      (by simpa only [H1, UInt64.toNat_zero, Nat.zero_add] using H1.totalLockedMm.toNat_lt)
  have sfPos : sf > 0 := UInt64.lt_iff_toNat_lt.mpr posSf
  have sfBool : decide (sf > 0) = true := decide_eq_true sfPos
  have mode0Run : TypedLiqPhases.mode0Phase m p h.i h.L.side h.L.rawBasis h.slot vf = .ok () sPost := by
    unfold TypedLiqPhases.mode0Phase
    unfold TypedLiqPhases.debitFreeK at debRun
    refine bind_step (fieldRun Market.status cvf.rm) ?_
    rw [← TypedLiqPhases.ite_bind_solana, ← TypedLiqPhases.ite_bind_solana]
    refine bind_step phaseRun ?_
    exact debRun
  have after : (do
      let ctx ← multiLegMode0Setup h.mkt h.pid h.tokProg h.nAcc
      checkAllLegsFreshLoop p ctx h.slot 0 false
      TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt p h.i) 0 h.L.rawBasis 0 0 0 nM sf 0 h.L.side
        (TypedLiqPhases.mode0Phase m p h.i h.L.side h.L.rawBasis h.slot)) t = .ok () sPost := by
    refine bind_step setupM (bind_step freshRun ?_)
    unfold TypedLiqPhases.liqPostFresh
    refine bind_step (checkedAdd64_succeeds 0 0 b (by decide))
      (bind_step (checkedAdd64_succeeds 0 0 b (by decide)) ?_)
    simp only [UInt64.add_zero, sfBool, Bool.true_or]
    refine bind_step (guard rfl) (bind_step (guard rfl) (bind_step (fieldRun Market.markPrice cb.rm) ?_))
    refine bind_step effRun (bind_step notRun (bind_step (fieldRun Market.liqFeeBps cv.rm)
      (bind_step feeRun ?_)))
    rw [hLiqFeeZero]
    simp only [↓reduceIte, (show ¬ (0 : UInt64) > 0 by decide)]
    unfold TypedLiqPhases.liqFeeThen
    simp only [(show ¬ (0 : UInt64) > 0 by decide), ↓reduceIte]
    exact mode0Run
  have run := multiLeg_mode0_wire_prefix h sfPos settle ct after
  have disp : Core.dispatch input s = .ok () sPost := by
    rw [TypedChainComposition.dispatch_eq_route h.parse h.ixLen, h.opcode]
    exact run
  have hBackMm : (if H1.totalMm ≥ L1.cachedMm then H1.totalMm - L1.cachedMm else 0) =
      (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) := by
    dsimp only [H1, L1]
    exact tot_back _ nM hfmFit
  have hBackIm : (if H1.totalIm ≥ L1.cachedIm then H1.totalIm - L1.cachedIm else 0) =
      (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) := by
    dsimp only [H1, L1]
    exact tot_back _ nI hfiFit
  have hHdrEq : PortfolioHeader.read sPost p =
      { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0
                 totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0
                 capital := 0
                 totalLockedMm := h.H.totalLockedMm - h.L.lockedMm } := by
    rw [hdrPost, hBackMm, hBackIm]
    simp only [H1, L1, UInt64.zero_add, UInt64.sub_zero]
  have hMmDropStrict : (PortfolioHeader.read sPost p).totalMm.toNat < h.H.totalMm.toNat := by
    rw [hHdrEq]
    have hge := UInt64.le_iff_toNat_le.mpr hMmLe
    rw [ite_eq_left hge, UInt64.toNat_sub_of_le _ _ hge]
    omega
  have hRawDropStrict : (Leg.read sPost (legPtrAt p h.i)).rawBasis.toNat < h.L.rawBasis.toNat := by
    rw [legPost]
    exact h.risk
  have hOpenIn : legIsOpen (Leg.read h.sIn (legPtrAt p h.i)) = true := by
    rw [legIsOpen_iff_parts, h.reads.rl]
    exact ⟨h.activeLeg, sideNe, h.risk⟩
  have hCnt1 : 1 ≤ activeLegCount h.sIn p := activeLegCount_pos_of_open h.idx hOpenIn
  have hCnt8 : activeLegCount h.sIn p ≤ 8 := activeLegCount_le_8 h.sIn p
  have hCntDrop : activeLegCount sPost p + 1 = activeLegCount h.sIn p :=
    activeLegCount_after_zero h.idx hOpenIn legPost othPost
  have hSfLt : legLossNat h.L h.M - (h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat) < 2 ^ 64 :=
    valSf ▸ sf.toNat_lt
  have hSfEq : sf = UInt64.ofNat (legLossNat h.L h.M - (h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat)) :=
    UInt64.toNat_inj.mp (valSf.trans (Nat.mod_eq_of_lt hSfLt).symm)
  refine ⟨sPost, run, disp, ⟨hCnt1, hCnt8, hCntDrop, ?_, ⟨effAdl, ?_⟩, hHdrEq, hMmDropStrict, legPost,
    hRawDropStrict, othPost⟩, wallPost⟩
  · rw [dexPost, ← hSfEq]
  · rw [mktPost, hmClosedFields.1, hLegs, hClosedEq, ← hSfEq]

/-- Multi-leg Mode 0 constructive liquidation (`handleLiquidate` + `Core.dispatch`). -/
theorem multiLeg_mode0_constructive {input : Ptr} {s : SvmState}
    (h : MultiLegMode0Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode0Post h sPost := by
  obtain ⟨t, handler, disp, post, _⟩ := multiLeg_mode0_constructive_framed h
  exact ⟨t, handler, disp, post⟩

theorem mode1_takeover_exists {s : SvmState} (h : TakeoverResources s) :
    ∃ t, TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
        h.L.rawBasis h.slot h.M.marketId h.freshCtx h.i s = .ok () t ∧
      Leg.read t (legPtrAt h.pT h.i) = zeroLeg ∧
      (Leg.read t (legPtrAt h.pT h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
      (PortfolioHeader.read t h.pT).totalMm.toNat < h.H.totalMm.toNat ∧
      activeLegCount t h.pT + 1 = activeLegCount s h.pT ∧
      (PortfolioHeader.read t h.pT).totalMm.toNat = h.H.totalMm.toNat - h.L.cachedMm.toNat ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
        Leg.read t (legPtrAt h.pT j) = Leg.read s (legPtrAt h.pT j)) := by
  have qf := h.frame
  have pfT := qf.pfL
  have pfK := qf.pfS
  have fT := pfT.leg h.idx
  have fK := pfK.leg h.kidx
  have sideNe := h.side
  have ckv := Ctx.foreign qf h.idx h.kidx h.reads h.kreads
  obtain ⟨u1, alloc, c1, sp1⟩ := findOrAllocLegSlot_alloc_exists pfK h.kidx ckv (AccountView.keyPtr h.mkt)
    h.M.marketId h.keyValid h.keyDisj (fun j hj => by
      exact h.kmiss j hj)
    (fun j hj => by
      exact h.kocc j hj) h.kfree
  rw [h.marketKey s (MemStackOr.refl _ _)] at c1
  have room1 : StackRoom u1 1000 := h.room.of_sp_eq sp1
  obtain ⟨u2, settleK, c2, sp2⟩ := settleAndRefreshLeg_flat_exists pfK h.kidx h.slot false c1
    (room1.mono (by omega)) rfl rfl rfl rfl rfl h.kmm h.kim h.kcap
  have room2 : StackRoom u2 1000 := room1.of_sp_eq sp2
  obtain ⟨u3, nK, nIK, credit, hK, hIK, cr3⟩ := creditLegRaw_exists pfK h.kidx h.slot h.L.side h.L.rawBasis c2
    (room2.mono (by omega)) rfl sideNe h.kcnt (by simpa [allocLeg] using h.L.rawBasis.toNat_lt)
    (by simpa [allocLeg] using h.risk)
    h.kfits
  have hIK' : nIK.toNat = newMarginNat (creditedLeg (keeperSettled h.LK
        h.M h.L.market h.slot) h.M h.L.side
      h.L.rawBasis) (bumped h.M) h.M.imBps := hIK
  have fcr := TypedKernelInvPfl.rawLeg_frame (side := some h.L.side) pfK h.kidx
    (room2.mono (by omega)) credit
  have room3 : StackRoom u3 960 := fcr.stack.room_after (room2.mono (by omega))
  have ck : Ctx s u3 h.d h.m h.pK (legPtrAt h.pK h.k)
      h.D (bumped h.M)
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
  have bI : (if h.HK.totalIm ≥ (creditedLeg (keeperSettled h.LK
        h.M h.L.market h.slot) h.M h.L.side
      h.L.rawBasis).cachedIm then h.HK.totalIm - (creditedLeg (keeperSettled h.LK
        h.M h.L.market h.slot) h.M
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
  have belowSU3 : Below s u3
      (TypedTradeWire3.QuadWall h.d h.m h.pT h.pK) := by
    have first : Below s u1 (TypedTradeWire3.QuadWall h.d h.m h.pT h.pK) :=
      Below.weaken (fun _ hx => Or.inr (Or.inr (Or.inr hx)))
        (findOrAllocLegSlot_belowSp pfK alloc)
    have second : Below u1 u2 (TypedTradeWire3.QuadWall h.d h.m h.pT h.pK) :=
      Below.weaken (fun _ hx => hx.elim Or.inl fun hy =>
      hy.elim (fun hz => Or.inr (Or.inl hz)) fun hz => Or.inr (Or.inr (Or.inr hz)))
        (settleAndRefreshLeg_belowSp pfK h.kidx (room1.mono (by omega)) settleK)
    have third : Below u2 u3 (TypedTradeWire3.QuadWall h.d h.m h.pT h.pK) :=
      Below.weaken (fun _ hx =>
      hx.elim (fun hz => Or.inr (Or.inl hz)) fun hz => Or.inr (Or.inr (Or.inr hz)))
        ⟨fcr.mem, fcr.stack.2⟩
    exact (first.trans second).trans third
  have wU3 := MemBelowSpOr.to_memStackOr belowSU3.1 h.room.2
  obtain ⟨ownerK, sizeK⟩ := h.pubkeys u3 wU3
  have mkeyK := h.marketKey u3 wU3
  have cell (o : UInt64) (ho : o.toNat ≤ 32) :
      u3.readU64 (h.freshCtx + o) = s.readU64 (h.freshCtx + o) := by
    have add : (h.freshCtx + o).toNat = h.freshCtx.toNat + o.toNat :=
      u64_add_toNat_noWrap (by
        have bound := h.ctxHigh
        change h.freshCtx.toNat + 40 ≤ 12884901888 at bound
        omega)
    exact cell_eq belowSU3 (by
      have low := h.ctxLow
      omega) (by
        have high := h.ctxHigh
        omega) (fun _ hx => stack_not_wall qf hx)
  have cell0 := cell 0 (by decide)
  rw [u64_add_0] at cell0
  have headK : u3.readU64 h.mktArr = h.mkt :=
    (cell_eq belowSU3 h.arrLow h.arrHigh (fun _ hx => stack_not_wall qf hx)).trans h.ctxHead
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
  have factsK := liveFacts ck fK.vl (pid := u3.readU64 h.freshCtx)
    (slot := h.slot) (by
        rw [cell0, h.ctxPid]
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
  let suppliedK := suppliedOf h.mkt h.nonzero factsK ((cell 16 (by decide)).trans h.ctxLength)
    ((cell 8 (by decide)).trans h.ctxArray) headK (by
      rw [mkeyK]
      have := congrArg Leg.market ck.rl
      rw [eLc] at this
      exact this.symm)
  have roomK : StackRoom u3 40 := room3.mono (by omega)
  obtain ⟨u4, imRun, c4⟩ := requirePortfolioIm_single_exists pfK h.kidx _ h.slot ck h.ctxNonzero roomK
    (fun j hj ne => by
      rw [Ctx.other_leg pfK h.kidx hj (Ne.symm ne) ck]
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
  have cT := Ctx.foreign qf.swap h.kidx h.idx c4 h.reads
  have roomU4 : StackRoom u4 640 :=
    (TypedLiqMode1.requirePortfolioIm_stack _ _ _ (room3.mono (by omega)) imRun).2.room_after
      (room3.mono (by omega))
  obtain ⟨f, debitRun, dexF, mktF, hdrF, legF, othF, wallF⟩ :=
    coverDebitFreeK_exists pfT h.idx h.slot cT (roomU4.mono (by omega)) h.active h.pnl h.lockLe
      (by
        show 1 ≤ (h.M.activeLegs + 1).toNat
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt h.kcnt]
        omega) h.mm h.im h.capFit
  have rest (oi : UInt64) (hoi : 0 < oi.toNat) :
      TypedLiqPhases.mode1Rest h.dex h.mkt h.victim h.kp h.L.side h.L.rawBasis h.slot
        h.M.marketId h.freshCtx h.i oi s = .ok () f := by
    unfold TypedLiqPhases.mode1Rest
    refine bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hoi))) (bind_step alloc
      (bind_step (fieldRun Leg.side c1.rl) (bind_step (guard (by simp [allocLeg])) (bind_step settleK
      (bind_step credit (bind_step imRun debitRun))))))
  obtain ⟨cu1, cu2⟩ := h.cursors
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.guards
  have tail : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
      h.L.rawBasis h.slot h.M.marketId h.freshCtx h.i s = .ok () f := by
    unfold TypedLiqPhases.liqTail
    simp only [beq_self_eq_true, ↓reduceIte]
    refine bind_step (guard rfl) (bind_step (guard h.nine) (bind_step cu1 (bind_step cu2 (bind_step g1
      (bind_step g2 (bind_step g3 (bind_step g4 (bind_step g5 (bind_step g6 (bind_step g7 (bind_step g8 ?_)))))))))))
    by_cases hs : h.L.side = SIDE_LONG
    · rw [ite_eq_left (by simp [hs])]
      exact bind_step (fieldRun Market.oiLong h.reads.rm) (rest _ (by simpa only [hs, ↓reduceIte] using h.liveOi))
    · rw [ite_eq_right (by simpa using hs)]
      exact bind_step (fieldRun Market.oiShort h.reads.rm) (rest _ (by simpa only [hs, ↓reduceIte] using h.liveOi))
  have sibs : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
      Leg.read f (legPtrAt h.pT j) = Leg.read s (legPtrAt h.pT j) := fun j hj ne => by
    rw [othF j hj ne, foreign_leg qf.swap h.kidx hj (op17_wall_of_ctx fK c4)]
  have openIn : legIsOpen (Leg.read s (legPtrAt h.pT h.i)) = true := by
    rw [h.reads.rl, legIsOpen_iff_parts]
    exact ⟨h.active, h.side, h.risk⟩
  refine ⟨f, tail, legF, ?_, ?_, activeLegCount_after_zero h.idx openIn legF sibs, ?_, sibs⟩
  · rw [legF]
    exact h.risk
  · rw [hdrF, ite_eq_left (UInt64.le_iff_toNat_le.mpr h.mmLe),
      UInt64.toNat_sub_of_le _ _ h.mmLe]
    have pos := h.mmPos
    have le := h.mmLe
    omega
  · rw [hdrF, ite_eq_left (UInt64.le_iff_toNat_le.mpr h.mmLe),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h.mmLe)]

/-- Gain-adjusted eligibility against refreshed maintenance, with no sibling collateral restriction.
Positive cached maintenance is needed only for the final strict portfolio MM decrease. -/
structure TargetBreach (s : SvmState) (p : Ptr) (i : UInt64)
    (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  coherent : PortfolioMarginCoherent s p
  header : PortfolioHeader.read s p = H
  leg : Leg.read s (legPtrAt p i) = L
  cachedPositive : 0 < L.cachedMm.toNat
  target : H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M < newMarginNat L M M.mmBps

/-- Settlement accounting transports target eligibility to the refreshed maintenance guard. -/
theorem target_settle_guard {s : SvmState} {p : Ptr} {i : UInt64} {L : Leg} {M : Market}
    {H : PortfolioHeader} (bundle : TargetBreach s p i M H L)
    (freeCap legLock posPnl newMm : UInt64) (fresh : newMarginNat L M M.mmBps = newMm.toNat)
    (accounting : freeCap.toNat + legLock.toNat + posPnl.toNat + legLossNat L M =
      H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M)
    (u : SvmState) :
    freeCap.toNat + legLock.toNat + posPnl.toNat < newMm.toNat ∧
      coreIsLiquidatableCheck freeCap legLock posPnl newMm 0 u = .ok () u := by
  have target := bundle.target
  have breach : freeCap.toNat + legLock.toNat + posPnl.toNat < newMm.toNat := by omega
  exact ⟨breach, core_isLiquidatable_check_true _ _ _ _ _ u
    (Nat.lt_trans breach (UInt64.toNat_lt _)) (Or.inr breach)⟩

/-- Exact natural maintenance arithmetic for one refresh, with checked addition. -/
theorem refresh_mm (H : PortfolioHeader) (L : Leg) (nM : UInt64)
    (fit : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + nM.toNat < 2 ^ 64) :
    ((if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM).toNat =
      H.totalMm.toNat - L.cachedMm.toNat + nM.toNat := by
  rw [u64_add_toNat_noWrap fit]
  by_cases le : L.cachedMm ≤ H.totalMm
  · rw [ite_eq_left le, UInt64.toNat_sub_of_le _ _ le]
  · rw [ite_eq_right le]
    have lt : H.totalMm.toNat < L.cachedMm.toNat := by
      have bound : ¬ L.cachedMm.toNat ≤ H.totalMm.toNat := by
        intro bound
        exact le (UInt64.le_iff_toNat_le.mpr bound)
      omega
    simp only [UInt64.toNat_zero, Nat.zero_add]
    omega

theorem settle_solvent_loss_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (slot : UInt64) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56)
    (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (active : M.status = STATUS_ACTIVE) (losing : kSideOf L M < L.entryK)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)
    (posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
    (lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (debitLe : (solventDebit H L M).toNat ≤ D.totalCapital.toNat)
    (insFit : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (totalInsFit : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (poolFit : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (resFit : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (fits : SyncFits (solventL H L M) (solventM H L M) (solventH H L M))
    (totPool : (solventM H L M).totalPosPnl.toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlTot : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).totalPosPnl.toNat)
    (pnlPool : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlRes : (L.posPnl - solventBurn L M).toNat ≤ (solventD D H L M).totalResidual.toNat)
    (capFit : (solventH H L M).capital.toNat + (L.posPnl - solventBurn L M).toNat +
      (solventH H L M).totalLockedMm.toNat < 2 ^ 64)
    (dexCapFit : (solventD D H L M).totalCapital.toNat + (L.posPnl - solventBurn L M).toNat < 2 ^ 64) :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i slot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧
      H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat + legLossNat L M =
        H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat ∧
      L'.cachedMm.toNat = newMarginNat L M M.mmBps ∧ L'.posPnl = 0 ∧
      L'.rawBasis = L.rawBasis ∧ L'.entryK = kSideOf L M ∧
      H'.totalMm.toNat = H.totalMm.toNat - L.cachedMm.toNat + L'.cachedMm.toNat := by
  have f := pf.leg hi
  obtain ⟨loss, a, lossRun, lossVal, lossStep⟩ := mulDiv64CeilSat_exists L.rawBasis
    (L.entryK - kSideOf L M) (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
  have lossEq : loss = coverLossU L M := by
    apply UInt64.toNat_inj.mp
    rw [coverLossU_toNat, legLossNat, ite_eq_left losing]
    exact lossVal
  subst lossEq
  have ca := c.stackOnly f lossStep.2.1
  obtain ⟨b, firewall, sameSp, cb⟩ := solvent_firewall_exists f ca solvent posLeTot lockLe debitLe
    insFit totalInsFit poolFit resFit
  have roomB : StackRoom b 40 :=
    (lossStep.1.room_after (room.mono (by omega))).of_sp_eq sameSp
  have activeB : (solventM H L M).status = STATUS_ACTIVE := active
  obtain ⟨t, nM, nI, tail, mm, im, ct, step, locks⟩ := coverFinK_exists pf hi slot (kSideOf L M)
    (L.posPnl - solventBurn L M) cb roomB activeB side risk fits totPool pnlTot pnlPool pnlRes capFit dexCapFit
  have act : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro side risk
  have run : settleAndRefreshLeg d m p i slot false s = .ok 0 t := by
    unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    rw [ite_eq_left act]
    refine bind_step (TypedMultiMarketOutageExit.load_sideSel s m L.side
      Market.kLongOff Market.kShortOff M.kLong M.kShort
      (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) ?_
    refine bind_step (fieldRun Leg.entryK c.rl) ?_
    rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl]
    rw [ite_eq_right (by simpa using UInt64.not_lt.mpr (UInt64.le_of_lt losing)),
      ite_eq_left (by simpa using losing)]
    refine bind_step lossRun (bind_step firewall ?_)
    dsimp only
    rw [ite_eq_right (by decide)]
    exact tail
  have equity := solvent_firewall_equity H L M solvent
  have rebalance := lockFacts_target_equity locks
  have capNat : ((solventH H L M).capital + (L.posPnl - solventBurn L M)).toNat =
      (solventH H L M).capital.toNat + (L.posPnl - solventBurn L M).toNat :=
    u64_add_toNat_noWrap (by omega)
  refine ⟨t, _, _, _, _, run, ct, ?_, mm, rfl, rfl, rfl, ?_⟩
  · change (lockRebal _ _ _ _).2.1.toNat + (lockRebal _ _ _ _).1.toNat +
      (0 : UInt64).toNat + legLossNat L M = _
    rw [UInt64.toNat_zero, Nat.add_zero, rebalance]
    change ((H.capital - solventFree H L M) + (L.posPnl - solventBurn L M)).toNat +
      (L.lockedMm - solventLock H L M).toNat + legLossNat L M = _
    change ((H.capital - solventFree H L M) + (L.posPnl - solventBurn L M)).toNat =
      (H.capital - solventFree H L M).toNat + (L.posPnl - solventBurn L M).toNat at capNat
    rw [capNat]
    exact (by omega)
  · exact refresh_mm H L nM (by
      have fit := fits.2.2.2.2.2.1
      change (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
        newMarginNat L M M.mmBps < 2 ^ 64 at fit
      have mmNat : nM.toNat = newMarginNat L M M.mmBps := mm
      rw [← mmNat] at fit
      exact fit)

theorem mode1_mtm_loss_settle_guard {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (slot : UInt64) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56)
    (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (active : M.status = STATUS_ACTIVE) (losing : kSideOf L M < L.entryK)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)
    (posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
    (lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (debitLe : (solventDebit H L M).toNat ≤ D.totalCapital.toNat)
    (insFit : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (totalInsFit : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (poolFit : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (resFit : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (fits : SyncFits (solventL H L M) (solventM H L M) (solventH H L M))
    (totPool : (solventM H L M).totalPosPnl.toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlTot : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).totalPosPnl.toNat)
    (pnlPool : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlRes : (L.posPnl - solventBurn L M).toNat ≤ (solventD D H L M).totalResidual.toNat)
    (capFit : (solventH H L M).capital.toNat + (L.posPnl - solventBurn L M).toNat +
      (solventH H L M).totalLockedMm.toNat < 2 ^ 64)
    (dexCapFit : (solventD D H L M).totalCapital.toNat + (L.posPnl - solventBurn L M).toNat < 2 ^ 64)
    (bundle : TargetBreach s p i M H L)
    (_fresh : L.cachedMm.toNat ≤ newMarginNat L M M.mmBps) :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i slot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧
      H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat < L'.cachedMm.toNat ∧
      coreIsLiquidatableCheck H'.capital L'.lockedMm L'.posPnl L'.cachedMm 0 t = .ok () t ∧
      H'.totalMm.toNat = H.totalMm.toNat - L.cachedMm.toNat + L'.cachedMm.toNat := by
  obtain ⟨t, D', M', H', L', run, ct, accounting, mm, pnl, raw, entry, trace⟩ :=
    settle_solvent_loss_exists pf hi slot c room side risk active losing solvent posLeTot lockLe debitLe
      insFit totalInsFit poolFit resFit fits totPool pnlTot pnlPool pnlRes capFit dexCapFit
  have gainZero : legGainNat L M = 0 := by
    unfold legGainNat winGain
    rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt losing))]
    rfl
  have guard := target_settle_guard bundle
    H'.capital L'.lockedMm L'.posPnl L'.cachedMm mm.symm (by
      rw [gainZero, Nat.add_zero]
      exact accounting) t
  exact ⟨t, D', M', H', L', run, ct, guard.1, guard.2, trace⟩

theorem mode1_mtm_settle_guard {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (slot : UInt64) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56)
    (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (active : M.status = STATUS_ACTIVE)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)
    (posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
    (lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (debitLe : (solventDebit H L M).toNat ≤ D.totalCapital.toNat)
    (insFit : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (totalInsFit : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (poolFit : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (resFit : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (fits : SyncFits (solventL H L M) (solventM H L M) (solventH H L M))
    (totPool : (solventM H L M).totalPosPnl.toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlTot : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).totalPosPnl.toNat)
    (pnlPool : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlRes : (L.posPnl - solventBurn L M).toNat ≤ (solventD D H L M).totalResidual.toNat)
    (capFit : (solventH H L M).capital.toNat + (L.posPnl - solventBurn L M).toNat +
      (solventH H L M).totalLockedMm.toNat < 2 ^ 64)
    (dexCapFit : (solventD D H L M).totalCapital.toNat + (L.posPnl - solventBurn L M).toNat < 2 ^ 64)
    (syncFits : SyncFits L M H)
    (totWinPool : M.totalPosPnl.toNat + (winGain L M).toNat ≤ M.realizedPool.toNat)
    (totLossPool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat + legLossNat L M)
    (pnlWinFit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64)
    (pnlMidRes : (coverPosMid L M).toNat ≤ D.totalResidual.toNat)
    (gainCapFit : H.capital.toNat + (coverPosMid L M).toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (gainDexCapFit : D.totalCapital.toNat + (coverPosMid L M).toNat < 2 ^ 64)
    (bundle : TargetBreach s p i M H L)
    (fresh : L.cachedMm.toNat ≤ newMarginNat L M M.mmBps) :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i slot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧
      H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat < L'.cachedMm.toNat ∧
      coreIsLiquidatableCheck H'.capital L'.lockedMm L'.posPnl L'.cachedMm 0 t = .ok () t ∧
      H'.totalMm.toNat = H.totalMm.toNat - L.cachedMm.toNat + L'.cachedMm.toNat := by
  by_cases lossLe : legLossNat L M ≤ L.posPnl.toNat
  · obtain ⟨t, nM, nI, run, mm, im, ct, step, locks⟩ := settle_general_exists pf hi slot c room
      side risk active syncFits lossLe posLeTot totWinPool totLossPool pnlWinFit pnlMidRes
      gainCapFit gainDexCapFit
    have bound : newMarginNat L M M.mmBps < 2 ^ 64 := by
      have h := syncFits.2.2.2.2.2.1
      omega
    have marginNat : (UInt64.ofNat (newMarginNat L M M.mmBps)).toNat = newMarginNat L M M.mmBps := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound]
    have margin : nM = UInt64.ofNat (newMarginNat L M M.mmBps) :=
      UInt64.toNat_inj.mp (mm.trans marginNat.symm)
    have equity := coverH1_equity H L M slot nM lossLe pnlWinFit gainCapFit margin locks
    have check := target_settle_guard bundle
      (coverH1 H L M).capital (coverL1 H L M slot).lockedMm 0
      (UInt64.ofNat (newMarginNat L M M.mmBps)) marginNat.symm (by
        rw [UInt64.toNat_zero, Nat.add_zero]
        exact equity) t
    refine ⟨t, _, _, _, _, run, ct, check.1, check.2, ?_⟩
    change ((if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) +
      UInt64.ofNat (newMarginNat L M M.mmBps)).toNat =
      H.totalMm.toNat - L.cachedMm.toNat + (UInt64.ofNat (newMarginNat L M M.mmBps)).toNat
    exact refresh_mm H L _ (by
      have fit := syncFits.2.2.2.2.2.1
      rw [← marginNat] at fit
      exact fit)
  · have losing : kSideOf L M < L.entryK := by
      by_cases hk : kSideOf L M < L.entryK
      · exact hk
      · have zero : legLossNat L M = 0 := by rw [legLossNat, ite_eq_right hk]
        exact False.elim (lossLe (zero ▸ Nat.zero_le _))
    exact mode1_mtm_loss_settle_guard pf hi slot c room side risk active losing solvent posLeTot lockLe
      debitLe insFit totalInsFit poolFit resFit fits totPool pnlTot pnlPool pnlRes capFit dexCapFit bundle fresh

structure Mode1TakeoverAt {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) (u : SvmState) where
  resources : TakeoverResources u
  dex : resources.dex = h.dex
  mkt : resources.mkt = h.mkt
  victim : resources.victim = h.victim
  tokProg : resources.tokProg = h.tokProg
  pid : resources.pid = h.pid
  nAcc : resources.nAcc = h.nAcc
  index : resources.i = h.i
  slot : resources.slot = h.slot
  marketId : resources.M.marketId = h.M.marketId
  side : resources.L.side = h.L.side
  raw : resources.L.rawBasis = h.L.rawBasis
  count : activeLegCount u h.p = activeLegCount h.sIn h.p

/-- The three constructed arithmetic steps fix the runtime metadata at the fee input. -/
def Mode1FeeMathTrace {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    (b : SvmState) (M : Market) (w : SvmState) : Prop :=
  ∃ (eff notional maxFee : UInt64) (e v : SvmState),
    sideEffQty h.m h.L.side h.L.rawBasis b = .ok eff e ∧
    mulDiv64Ceil eff M.markPrice POS_SCALE e = .ok notional v ∧
    mulDiv64 notional M.liqFeeBps BPS_DEN v = .ok maxFee w

/-- Only data-level fee and takeover resources are requested at the computed arithmetic states. -/
structure Mode1PostFreshResources {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    (b : SvmState) (ctx : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) where
  notionalFit : coverNotionalNat h.L M < 2 ^ 64
  feeBps : M.liqFeeBps.toNat ≤ BPS_DEN.toNat
  fee : ∀ w, MemStackOr b w (fun _ => False) → StackRoom w 1400 → Mode1FeeMathTrace h b M w →
    FeeBlockResources w h.d h.m h.p (legPtrAt h.p h.i) D H L (mtmFee H L h.L M)
      h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex)
  takeover : ∀ w u, MemStackOr b w (fun _ => False) → Mode1FeeMathTrace h b M w →
    TypedLiqPhases.liqFeeBlock h.d h.p (legPtrAt h.p h.i) H.capital L.lockedMm (mtmFee H L h.L M)
      h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex) w = .ok () u →
    Ctx u u h.d h.m h.p (legPtrAt h.p h.i) (TypedLiqPhases.feeDex D (mtmFee H L h.L M)) M
      (feeHeader H (mtmFee H L h.L M)) (feeLeg H L (mtmFee H L h.L M)) →
    Nonempty {r : Mode1TakeoverAt h u // r.resources.freshCtx = ctx}

/-- The close removes the refreshed target margin, canceling its exact refresh addition. -/
private theorem takeover_mm_drop {input : Ptr} {s : SvmState} {h : Mode1MtmWire input s}
    {u t : SvmState} {H : PortfolioHeader} {L : Leg} {fee : UInt64} (tr : Mode1TakeoverAt h u)
    (header : PortfolioHeader.read u h.p = feeHeader H fee)
    (target : Leg.read u (legPtrAt h.p h.i) = feeLeg H L fee)
    (refresh : H.totalMm.toNat = h.H.totalMm.toNat - h.L.cachedMm.toNat + L.cachedMm.toNat)
    (positive : 0 < h.L.cachedMm.toNat) (bounded : h.L.cachedMm.toNat ≤ h.H.totalMm.toNat)
    (close : (PortfolioHeader.read t tr.resources.pT).totalMm.toNat =
      tr.resources.H.totalMm.toNat - tr.resources.L.cachedMm.toNat) :
    (PortfolioHeader.read t h.p).totalMm.toNat < h.H.totalMm.toNat := by
  have hdr : tr.resources.H = feeHeader H fee := by
    have rd := tr.resources.reads.rh
    simp only [tr.victim] at rd
    exact rd.symm.trans header
  have leg : tr.resources.L = feeLeg H L fee := by
    have rd := tr.resources.reads.rl
    simp only [tr.victim, tr.index] at rd
    exact rd.symm.trans target
  simp only [TakeoverResources.pT, tr.victim] at close
  rw [hdr, leg] at close
  change (PortfolioHeader.read t h.p).totalMm.toNat = H.totalMm.toNat - L.cachedMm.toNat at close
  omega

/-- Construct the compiled fee arithmetic, real SPL transfer, and takeover tail. -/
theorem mode1_postFresh_constructive {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    {b : SvmState} {ctx : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx h.sIn b h.d h.m h.p (legPtrAt h.p h.i) D M H L)
    (room : StackRoom b 1500)
    (breach : H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat < L.cachedMm.toNat)
    (traceMm : H.totalMm.toNat = h.H.totalMm.toNat - h.L.cachedMm.toNat + L.cachedMm.toNat)
    (oldPos : 0 < h.L.cachedMm.toNat)
    (oldLe : h.L.cachedMm.toNat ≤ h.H.totalMm.toNat)
    (r : Mode1PostFreshResources h b ctx D M H L) :
    ∃ t, TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt h.p h.i) L.posPnl h.L.rawBasis 0 H.capital L.lockedMm L.cachedMm 0 1 h.L.side
        (TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
          h.L.rawBasis h.slot h.M.marketId ctx h.i) b = .ok () t ∧
      (Leg.read t (legPtrAt h.p h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
      (PortfolioHeader.read t h.p).totalMm.toNat < h.H.totalMm.toNat ∧
      activeLegCount t h.p < activeLegCount h.sIn h.p := by
  have f := h.frame.leg h.idx
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have availFit : H.capital.toNat + L.lockedMm.toNat < 2 ^ 64 := by
    have := L.cachedMm.toNat_lt
    omega
  obtain ⟨eff, e, effRun, effVal, effStep⟩ := sideEffQty_exists c.rm h.L sideNe h.risk
    (room.mono (by omega))
  have ce := c.stackOnly f effStep.2.1
  have roomE : StackRoom e 1492 := effStep.1.room_after (room.mono (by omega))
  obtain ⟨notional, v, notRun, notVal, -, notStep, notMem, -⟩ :=
    mulDiv64Ceil_succeeds_full eff M.markPrice POS_SCALE e (by decide)
      (by
        rw [effVal]
        exact r.notionalFit) (roomE.mono (by omega))
  have cv := ce.stackOnly f (memStackOr_false_of_stack notMem)
  have roomV : StackRoom v 1484 := notStep.room_after (roomE.mono (by omega))
  have maxBound : coverMaxFeeNat h.L M < 2 ^ 64 := by
    have le : coverMaxFeeNat h.L M ≤ coverNotionalNat h.L M := by
      unfold coverMaxFeeNat floorMulDiv
      have bound : coverNotionalNat h.L M * M.liqFeeBps.toNat / BPS_DEN.toNat ≤
          coverNotionalNat h.L M * BPS_DEN.toNat / BPS_DEN.toNat :=
        Nat.div_le_div_right (Nat.mul_le_mul_left (coverNotionalNat h.L M) r.feeBps)
      rw [Nat.mul_comm _ BPS_DEN.toNat,
        Nat.mul_div_cancel_left _ (by decide : 0 < BPS_DEN.toNat)] at bound
      exact bound
    exact Nat.lt_of_le_of_lt le r.notionalFit
  obtain ⟨maxFee, w, maxRun, maxVal, -, maxStep, maxMem, -⟩ :=
    mulDiv64_succeeds_full notional M.liqFeeBps BPS_DEN v (by decide)
      (by
        rw [notVal, effVal]
        exact maxBound) (roomV.mono (by omega))
  have cw := cv.stackOnly f (memStackOr_false_of_stack maxMem)
  have roomW : StackRoom w 1476 := maxStep.room_after (roomV.mono (by omega))
  have bw : MemStackOr b w (fun _ => False) :=
    (effStep.2.1.trans_same (memStackOr_false_of_stack notMem)).trans_same
      (memStackOr_false_of_stack maxMem)
  have maxEq : maxFee = UInt64.ofNat (coverMaxFeeNat h.L M) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt maxBound, maxVal, notVal, effVal]
    rfl
  have trace : Mode1FeeMathTrace h b M w := ⟨eff, notional, maxFee, e, v, effRun, notRun, maxRun⟩
  obtain fr := r.fee w bw (roomW.mono (by omega)) trace
  have localCtx : Ctx w w h.d h.m h.p (legPtrAt h.p h.i) D M H L :=
    ⟨cw.rd, cw.rm, cw.rh, cw.rl, MemStackOr.refl _ _⟩
  obtain ⟨u, feeRun, cu, -, -, -, -⟩ := feeBlock_all_fees f localCtx (mtmFee H L h.L M)
    h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex)
    fr.avail fr.locked fr.capital fr.vault fr.ready fr.sourceFrame fr.destFrame
    fr.dexDisj fr.mktDisj fr.hdrDisj fr.legDisj
  obtain ⟨⟨tr, ctxEq⟩⟩ := r.takeover w u bw trace feeRun cu
  obtain ⟨t, tail, -, raw, mm, count, exactMm, -⟩ := mode1_takeover_exists tr.resources
  have tailRun : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
      h.L.rawBasis h.slot h.M.marketId ctx h.i u = .ok () t := by
    simpa only [tr.dex, tr.mkt, tr.victim, tr.tokProg, tr.pid, tr.nAcc, tr.index, tr.slot,
      tr.marketId, tr.side, tr.raw, ctxEq] using tail
  have run : TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
      (legPtrAt h.p h.i) L.posPnl h.L.rawBasis 0 H.capital L.lockedMm L.cachedMm 0 1 h.L.side
      (TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
        h.L.rawBasis h.slot h.M.marketId ctx h.i) b = .ok () t := by
    unfold TypedLiqPhases.liqPostFresh
    have check := core_isLiquidatable_check_true H.capital L.lockedMm L.posPnl L.cachedMm 0 b
      (Nat.lt_trans breach L.cachedMm.toNat_lt) (Or.inr breach)
    unfold coreIsLiquidatableCheck at check
    obtain ⟨a, v1, add1, rest⟩ := (bind_ok_iff ..).mp check
    obtain ⟨eq, v2, add2, guardRun⟩ := (bind_ok_iff ..).mp rest
    have v1eq : v1 = b := ((checkedAdd64_ok_iff H.capital L.lockedMm a b v1).mp add1).2.2.2
    subst v1
    have v2eq : v2 = b := ((checkedAdd64_ok_iff a L.posPnl eq b v2).mp add2).2.2.2
    subst v2
    refine bind_step add1 (bind_step add2 (bind_step guardRun (bind_step (guard rfl)
      (bind_step (fieldRun Market.markPrice c.rm) (bind_step effRun (bind_step notRun
      (bind_step (fieldRun Market.liqFeeBps cv.rm) (bind_step maxRun ?_))))))))
    simp only [show ¬ (0 : UInt64) > 0 by decide, ↓reduceIte]
    have amount : (if maxFee < a then maxFee else a) = mtmFee H L h.L M := by
      have addEq := ((checkedAdd64_ok_iff H.capital L.lockedMm a b b).mp add1).2.1
      rw [addEq, maxEq]
      rfl
    rw [amount, TypedLiqPhases.liqFeeThen_eq]
    exact bind_step feeRun tailRun
  have raw' : (Leg.read t (legPtrAt h.p h.i)).rawBasis.toNat < h.L.rawBasis.toNat := by
    simpa only [TakeoverResources.pT, tr.victim, tr.index, tr.raw] using raw
  have mm' := takeover_mm_drop tr cu.rh cu.rl traceMm oldPos oldLe exactMm
  have count' : activeLegCount t h.p < activeLegCount h.sIn h.p := by
    simp only [TakeoverResources.pT, tr.victim] at count
    change activeLegCount t h.p + 1 = activeLegCount u h.p at count
    rw [tr.count] at count
    omega
  exact ⟨t, run, raw', mm', count'⟩

structure Mode1MtmConditions (input : Ptr) (s : SvmState) where
  wire : Mode1MtmWire input s
  settlement : SolventSettlementResources wire.D wire.M wire.H wire.L
  continuation : ∀ t D M H L,
    settleAndRefreshLeg wire.d wire.m wire.p wire.i wire.slot false wire.sIn = .ok 0 t →
    Ctx wire.sIn t wire.d wire.m wire.p (legPtrAt wire.p wire.i) D M H L →
    Nonempty {r : Mode1FreshResources wire t H L //
      ∀ b, checkAllLegsFreshLoop wire.p
          (freshSetupState wire.mkt wire.pid r.trailStart
            (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t).stackSp wire.slot 0 false
          (freshSetupState wire.mkt wire.pid r.trailStart
            (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t) = .ok () b →
        Ctx wire.sIn b wire.d wire.m wire.p (legPtrAt wire.p wire.i) D M H L →
        Nonempty (Mode1PostFreshResources wire b
          (freshSetupState wire.mkt wire.pid r.trailStart
            (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t).stackSp D M H L)}

/-- Constructive Mode 1 liquidation over opcode 12, with full solvent settlement, the derived
MTM guard, the actual fee transfer, and the actual keeper takeover. -/
theorem multiLeg_mode1_mtm_constructive {input : Ptr} {s : SvmState}
    (h : Mode1MtmConditions input s)
    (bundle : TargetBreach h.wire.sIn h.wire.p h.wire.i h.wire.M h.wire.H h.wire.L)
    (zero : legShortfallNat h.wire.H h.wire.L h.wire.M = 0) :
    ∃ t, Core.dispatch input s = .ok () t ∧
      (Leg.read t (legPtrAt h.wire.p h.wire.i)).rawBasis.toNat < h.wire.L.rawBasis.toNat ∧
      (PortfolioHeader.read t h.wire.p).totalMm.toNat < h.wire.H.totalMm.toNat ∧
      activeLegCount t h.wire.p < activeLegCount h.wire.sIn h.wire.p := by
  let w := h.wire
  let r := h.settlement
  have solvent := (shortfall_zero_iff_solvent w.H w.L w.M).mp zero
  obtain ⟨t, D, M, H, L, settle, ct, breach, -, traceMm⟩ := mode1_mtm_settle_guard w.frame w.idx w.slot
    w.reads (w.room.mono (by omega)) r.side r.risk r.active solvent r.posLeTot r.lockLe r.debitLe
    r.insFit r.totalInsFit r.poolFit r.resFit r.fits r.totPool r.pnlTot r.pnlPool r.pnlRes
    r.capFit r.dexCapFit r.syncFits r.totWinPool r.totLossPool r.pnlWinFit r.pnlMidRes
    r.gainCapFit r.gainDexCapFit bundle r.fresh
  obtain ⟨⟨fresh, postFresh⟩⟩ := h.continuation t D M H L settle ct
  have st : StackStep w.sIn t 56 :=
    ((TypedTradeWire1.settle_idk w.frame w.idx w.slot false).run
      (fun _ => w.room.mono (by omega)) settle).1
  have roomT : StackRoom t 1992 := st.room_after (w.room.mono (by omega))
  let a := freshSetupState w.mkt w.pid fresh.trailStart (if w.nAcc > 9 then w.nAcc - 9 else 0) t
  have setup : multiLegMode1Setup w.mkt w.pid w.tokProg w.nAcc t = .ok a.stackSp a :=
    multiLeg_mode1_setup (ko := fresh.ko) (kp := fresh.kp) (roomT.mono (by omega)) w.nine fresh.cursors
  obtain ⟨b, freshRun, cb, -, roomB⟩ := checkAllLegsFreshLoop_multiLeg_exists w.frame w.idx ct
    (op17_wall_of_ctx (w.frame.leg w.idx) ct) (roomT.mono (by omega))
    (rem := 1500) fresh.stamp fresh.supplied fresh.siblings fresh.sameMarket fresh.trailFit
    fresh.mktHdr fresh.mktHdrValid
  obtain ⟨afterFresh⟩ := postFresh b freshRun cb
  obtain ⟨f, suffix, raw, mm, count⟩ := mode1_postFresh_constructive w cb roomB breach traceMm
    bundle.cachedPositive (by
      have bound := (coherent_single_le_totals bundle.coherent w.idx).2.1
      rwa [w.reads.rl, w.reads.rh] at bound) afterFresh
  have next : mode1MtmNext w H L t = .ok () f := by
    unfold mode1MtmNext
    exact bind_step setup (bind_step freshRun suffix)
  have handler := mode1_mtm_wire_prefix w settle ct next
  have dispatch : Core.dispatch input s = .ok () f := by
    rw [TypedChainComposition.dispatch_eq_route w.parse w.ixLen, w.opcode]
    exact handler
  exact ⟨f, dispatch, raw, mm, count⟩

/-- Reuse the established serialized Mode 0 fixture without any sibling-cover premise in the new API. -/
def mode0ConditionsOfCovered {input : Ptr} {s : SvmState}
    (h : TypedLiqMultiLegExists.MultiLegMode0Conditions input s) : MultiLegMode0Conditions input s := by
  have eligible : h.H.capital.toNat + h.L.lockedMm.toNat + h.L.posPnl.toNat < h.L.cachedMm.toNat := by
    obtain ⟨-, -, target⟩ := target_mtm_breach_of_sibling_cover h.coherent h.idx h.sibCovered 0 (by
      simpa only [Nat.add_zero] using h.equityBreach)
    rw [h.reads.rh, h.reads.rl] at target
    omega
  have shortfall : 0 < legShortfallNat h.H h.L h.M := by
    have loss := h.lossCoversMm
    unfold legShortfallNat
    omega
  exact {
    dex := h.dex
    mkt := h.mkt
    victim := h.victim
    liqTok := h.liqTok
    mint := h.mint
    vault := h.vault
    tokProg := h.tokProg
    ix := h.ix
    pid := h.pid
    sIn := h.sIn
    nAcc := h.nAcc
    trailStart := h.trailStart
    D := h.D
    M := h.M
    H := h.H
    L := h.L
    i := h.i
    slot := h.slot
    unpack := h.unpack
    num := h.num
    mode := h.mode
    qty := h.qty
    checks := h.checks
    marketDex := h.marketDex
    victimDex := h.victimDex
    vaultMint := h.vaultMint
    distinct := h.distinct
    statusRead := h.statusRead
    clock := h.clock
    oracle := h.oracle
    scan := h.scan
    marketKey := h.marketKey
    frame := h.frame
    idx := h.idx
    reads := h.reads
    room := h.room
    trailRun := h.trailRun
    pubkeys := h.pubkeys
    nonzero := h.nonzero
    mktHdr := h.mktHdr
    mktHdrValid := h.mktHdrValid
    activeMarket := h.activeMarket
    magic := h.magic
    fresh := h.fresh
    activeLeg := h.activeLeg
    openLeg := h.openLeg
    risk := h.risk
    liveOi := h.liveOi
    coherent := h.coherent
    equityBreach := h.equityBreach
    fits := h.fits
    totPnl := h.totPnl
    capDex := h.capDex
    bufDex := h.bufDex
    insMktFit := h.insMktFit
    insDexFit := h.insDexFit
    realMktFit := h.realMktFit
    resDexFit := h.resDexFit
    feeLe := h.feeLe
    rawFits := h.rawFits
    balOi := h.balOi
    oiLongLe := h.oiLongLe
    oiShortLe := h.oiShortLe
    count := h.count
    mm := h.mm
    im := h.im
    siblings := h.siblings
    parse := h.parse
    ixLen := h.ixLen
    opcode := h.opcode
    eligible := eligible
    shortfall := shortfall }

/-- Wire, arithmetic, freshness, SPL and keeper data for the selected target and branch.
The solvent branch includes gain-aware eligibility because settlement can credit a winning leg. -/
structure CompleteResources (input : Ptr) (s sIn : SvmState) (p : Ptr) (i : UInt64)
    (M : Market) (H : PortfolioHeader) (L : Leg) where
  mode0 : 0 < legShortfallNat H L M →
    Nonempty {h : MultiLegMode0Conditions input s //
      h.sIn = sIn ∧ AccountView.dataPtr h.victim = p ∧ h.i = i ∧ h.M = M ∧ h.H = H ∧ h.L = L}
  mode1 : legShortfallNat H L M = 0 →
    Nonempty {h : Mode1MtmConditions input s //
      h.wire.sIn = sIn ∧ h.wire.p = p ∧ h.wire.i = i ∧
      h.wire.M = M ∧ h.wire.H = H ∧ h.wire.L = L}
  targetMtm : legShortfallNat H L M = 0 →
    H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M < newMarginNat L M M.mmBps

/-- Closes #103: select a deficient leg of any synced coherent portfolio and execute opcode 12.
Positive bad debt selects Mode 0 regardless of its size relative to maintenance. Zero bad debt
selects Mode 1, allowing refreshed target MM to increase before the exact close subtraction.
Every open deficient leg has its own instruction resources, supplied before any target is selected.
Account validity, freshness, bucket bounds, fee and keeper resources remain explicit. -/
theorem multiLeg_equity_below_mm_liquidation_complete {p : Ptr} {sIn : SvmState}
    (coherent : PortfolioMarginCoherent sIn p) (synced : PortfolioSynced sIn p)
    (breach : portfolioEquityNat sIn p < portfolioMmNat sIn p)
    (markets : UInt64 → Market)
    (resources : ∀ i : UInt64, i.toNat < 8 →
      legIsOpen (Leg.read sIn (legPtrAt p i)) = true →
      (PortfolioHeader.read sIn p).capital.toNat + (Leg.read sIn (legPtrAt p i)).lockedMm.toNat +
        (Leg.read sIn (legPtrAt p i)).posPnl.toNat < (Leg.read sIn (legPtrAt p i)).cachedMm.toNat →
      ∃ (input : Ptr) (s : SvmState), Nonempty (CompleteResources input s sIn p i
        (markets i) (PortfolioHeader.read sIn p) (Leg.read sIn (legPtrAt p i)))) :
    ∃ (i : UInt64) (mode : UInt8) (input : Ptr) (s t : SvmState), i.toNat < 8 ∧
      ((mode = 0 ∧ 0 < legShortfallNat (PortfolioHeader.read sIn p)
          (Leg.read sIn (legPtrAt p i)) (markets i)) ∨
        (mode = 1 ∧ legShortfallNat (PortfolioHeader.read sIn p)
          (Leg.read sIn (legPtrAt p i)) (markets i) = 0)) ∧
      Core.dispatch input s = .ok () t ∧
      (Leg.read t (legPtrAt p i)).rawBasis.toNat < (Leg.read sIn (legPtrAt p i)).rawBasis.toNat ∧
      (PortfolioHeader.read t p).totalMm.toNat < (PortfolioHeader.read sIn p).totalMm.toNat ∧
      activeLegCount t p < activeLegCount sIn p := by
  obtain ⟨i, hi, openLeg, eligible⟩ := select_target coherent synced breach
  obtain ⟨input, s, ⟨r⟩⟩ := resources i hi openLeg eligible
  by_cases positive : 0 < legShortfallNat (PortfolioHeader.read sIn p)
      (Leg.read sIn (legPtrAt p i)) (markets i)
  · obtain ⟨⟨h, hs, hp, idx, hm, hh, hl⟩⟩ := r.mode0 positive
    obtain ⟨t, -, run, post⟩ := multiLeg_mode0_constructive h
    obtain ⟨-, -, count, -, -, -, mm, -, raw, -⟩ := post
    refine ⟨i, 0, input, s, t, hi, Or.inl ⟨rfl, positive⟩, run, ?_⟩
    have drop : activeLegCount t (AccountView.dataPtr h.victim) <
        activeLegCount h.sIn (AccountView.dataPtr h.victim) := by omega
    simpa only [hs, hp, idx, hh, hl] using And.intro raw (And.intro mm drop)
  · have zero : legShortfallNat (PortfolioHeader.read sIn p)
        (Leg.read sIn (legPtrAt p i)) (markets i) = 0 := by omega
    obtain ⟨⟨h, hs, hp, idx, hm, hh, hl⟩⟩ := r.mode1 zero
    have bundle : TargetBreach h.wire.sIn h.wire.p h.wire.i h.wire.M h.wire.H h.wire.L := by
      rw [hs, hp, idx, hm, hh, hl]
      exact ⟨coherent, rfl, rfl, by omega, r.targetMtm zero⟩
    obtain ⟨t, run, raw, mm, count⟩ := multiLeg_mode1_mtm_constructive h bundle (by
      simpa only [hh, hl, hm] using zero)
    refine ⟨i, 1, input, s, t, hi, Or.inr ⟨rfl, zero⟩, run, ?_⟩
    simpa only [hs, hp, idx, hh, hl] using And.intro raw (And.intro mm count)

namespace CoverageWitness

open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxBuilderAuto
open Percolator.Verify.TypedLiqChainCommit

private def mode0Runtime : SvmState := serializeTx witChain witMetas [] liqMode0Ix ⟨10, 0, 0, 0⟩

abbrev p0 : Ptr := ACC_MEM_LO + 21368
abbrev l0 : Ptr := legPtrAt p0 0
abbrev m0 : Ptr := ACC_MEM_LO + 10568
abbrev p1 : Ptr := p0
abbrev l1 : Ptr := legPtrAt p1 0
abbrev m1 : Ptr := m0

/-- Sparse serialized memory, packed into a balanced tree of little-endian 64-bit words. -/
private inductive FixtureWords where
  | empty
  | branch (off : Nat) (value : UInt64) (lo hi : FixtureWords)

private def readFixture : FixtureWords → Nat → UInt64
  | .empty, _ => 0
  | .branch off value lo hi, addr =>
    if addr < off then readFixture lo addr
    else if addr = off then value
    else readFixture hi addr

private def fixtureMem (words : FixtureWords) (addr : UInt64) : UInt8 :=
  if addr.toNat < ACC_MEM_LO.toNat then 0
  else
    let rel := addr.toNat - ACC_MEM_LO.toNat
    u64Byte (readFixture words (rel / 8)) (rel % 8)

private def twoWords : FixtureWords :=
  (.branch 2711 100
    (.branch 1353 10000
      (.branch 1320 464
        (.branch 13 5
          (.branch 6 10
            (.branch 1 65791 (.branch 0 8 .empty .empty) (.branch 2 1 .empty .empty))
            (.branch 11 136 (.branch 10 1 .empty .empty) (.branch 12 1480934480 .empty .empty)))
          (.branch 1310 65791
            (.branch 24 200 (.branch 17 6 .empty .empty) (.branch 28 10 .empty .empty))
            (.branch 1315 10 (.branch 1311 2 .empty .empty) (.branch 1319 1 .empty .empty))))
        (.branch 1338 100
          (.branch 1331 10000
            (.branch 1322 1 (.branch 1321 1347701581 .empty .empty) (.branch 1323 1 .empty .empty))
            (.branch 1335 10 (.branch 1332 100 .empty .empty) (.branch 1337 200 .empty .empty)))
          (.branch 1350 1000000
            (.branch 1348 1000000 (.branch 1347 1000000 .empty .empty) (.branch 1349 1000000 .empty .empty))
            (.branch 1352 1000000000 (.branch 1351 1000000000 .empty .empty) .empty))))
      (.branch 2684 400
        (.branch 2669 1
          (.branch 1371 10
            (.branch 1357 1 (.branch 1354 10000 .empty .empty) (.branch 1358 100 .empty .empty))
            (.branch 2661 3 (.branch 2660 65791 .empty .empty) (.branch 2665 10 .empty .empty)))
          (.branch 2673 100
            (.branch 2671 9920333392 (.branch 2670 976 .empty .empty) (.branch 2672 1 .empty .empty))
            (.branch 2678 9 (.branch 2674 1 .empty .empty) (.branch 2683 200 .empty .empty))))
        (.branch 2700 100
          (.branch 2695 1000000
            (.branch 2690 1 (.branch 2689 16777473 .empty .empty) (.branch 2691 2 .empty .empty))
            (.branch 2698 100 (.branch 2696 10010000 .empty .empty) (.branch 2699 200 .empty .empty)))
          (.branch 2704 8
            (.branch 2702 16777729 (.branch 2701 50 .empty .empty) (.branch 2703 2 .empty .empty))
            (.branch 2709 10000 (.branch 2708 1000000 .empty .empty) .empty)))))
    (.branch 7956 12428223917890587609
      (.branch 5374 12178014311288245306
        (.branch 4081 10463932726783620124
          (.branch 4074 65791
            (.branch 2713 100 (.branch 2712 200 .empty .empty) (.branch 2714 50 .empty .empty))
            (.branch 4079 10637895772709248262
              (.branch 4075 4 .empty .empty)
              (.branch 4080 12428223917890587609 .empty .empty)))
          (.branch 5367 5
            (.branch 4083 1 (.branch 4082 12178014311288245306 .empty .empty) (.branch 5366 255 .empty .empty))
            (.branch 5372 12428223917890587609
              (.branch 5371 10637895772709248262 .empty .empty)
              (.branch 5373 10463932726783620124 .empty .empty))))
        (.branch 6667 1
          (.branch 6663 10637895772709248262
            (.branch 6658 65791 (.branch 5375 1 .empty .empty) (.branch 6659 6 .empty .empty))
            (.branch 6665 10463932726783620124
              (.branch 6664 12428223917890587609 .empty .empty)
              (.branch 6666 12178014311288245306 .empty .empty)))
          (.branch 7953 10463932726783620124
            (.branch 7951 10637895772709248262
              (.branch 7950 255 .empty .empty)
              (.branch 7952 12428223917890587609 .empty .empty))
            (.branch 7955 10637895772709248262 (.branch 7954 12178014311288245306 .empty .empty) .empty))))
      (.branch 9270 100
        (.branch 9252 464
          (.branch 9242 255
            (.branch 7958 12178014311288245306
              (.branch 7957 10463932726783620124 .empty .empty)
              (.branch 7959 1 .empty .empty))
            (.branch 9247 10 (.branch 9243 8 .empty .empty) (.branch 9251 1 .empty .empty)))
          (.branch 9263 10000
            (.branch 9254 2 (.branch 9253 1347701581 .empty .empty) (.branch 9255 1 .empty .empty))
            (.branch 9267 10 (.branch 9264 100 .empty .empty) (.branch 9269 200 .empty .empty))))
        (.branch 9286 10000
          (.branch 9282 1000000
            (.branch 9280 1000000 (.branch 9279 1000000 .empty .empty) (.branch 9281 1000000 .empty .empty))
            (.branch 9284 1000000000 (.branch 9283 1000000000 .empty .empty) (.branch 9285 10000 .empty .empty)))
          (.branch 10592 10
            (.branch 9290 100 (.branch 9289 1 .empty .empty) (.branch 9303 10 .empty .empty))
            (.branch 10594 655360 (.branch 10593 12 .empty .empty) .empty))))))

private def smallWords : FixtureWords :=
  (.branch 2711 100
    (.branch 1353 10000
      (.branch 1320 464
        (.branch 13 5
          (.branch 6 10
            (.branch 1 65791 (.branch 0 8 .empty .empty) (.branch 2 1 .empty .empty))
            (.branch 11 136 (.branch 10 1 .empty .empty) (.branch 12 1480934480 .empty .empty)))
          (.branch 1310 65791
            (.branch 24 200 (.branch 17 6 .empty .empty) (.branch 28 10 .empty .empty))
            (.branch 1315 10 (.branch 1311 2 .empty .empty) (.branch 1319 1 .empty .empty))))
        (.branch 1338 100
          (.branch 1331 10000
            (.branch 1322 1 (.branch 1321 1347701581 .empty .empty) (.branch 1323 1 .empty .empty))
            (.branch 1335 10 (.branch 1332 100 .empty .empty) (.branch 1337 200 .empty .empty)))
          (.branch 1350 1000000
            (.branch 1348 1000000 (.branch 1347 1000000 .empty .empty) (.branch 1349 1000000 .empty .empty))
            (.branch 1352 1000000000 (.branch 1351 1000000000 .empty .empty) .empty))))
      (.branch 2684 400
        (.branch 2669 1
          (.branch 1371 10
            (.branch 1357 1 (.branch 1354 10000 .empty .empty) (.branch 1358 100 .empty .empty))
            (.branch 2661 3 (.branch 2660 65791 .empty .empty) (.branch 2665 10 .empty .empty)))
          (.branch 2673 125
            (.branch 2671 9920333392 (.branch 2670 976 .empty .empty) (.branch 2672 1 .empty .empty))
            (.branch 2678 9 (.branch 2674 1 .empty .empty) (.branch 2683 200 .empty .empty))))
        (.branch 2700 100
          (.branch 2695 1000000
            (.branch 2690 1 (.branch 2689 16777473 .empty .empty) (.branch 2691 2 .empty .empty))
            (.branch 2698 100 (.branch 2696 270000 .empty .empty) (.branch 2699 200 .empty .empty)))
          (.branch 2704 8
            (.branch 2702 16777729 (.branch 2701 25 .empty .empty) (.branch 2703 2 .empty .empty))
            (.branch 2709 10000 (.branch 2708 1000000 .empty .empty) .empty)))))
    (.branch 7956 12428223917890587609
      (.branch 5374 12178014311288245306
        (.branch 4081 10463932726783620124
          (.branch 4074 65791
            (.branch 2713 100 (.branch 2712 200 .empty .empty) (.branch 2714 100 .empty .empty))
            (.branch 4079 10637895772709248262
              (.branch 4075 4 .empty .empty)
              (.branch 4080 12428223917890587609 .empty .empty)))
          (.branch 5367 5
            (.branch 4083 1 (.branch 4082 12178014311288245306 .empty .empty) (.branch 5366 255 .empty .empty))
            (.branch 5372 12428223917890587609
              (.branch 5371 10637895772709248262 .empty .empty)
              (.branch 5373 10463932726783620124 .empty .empty))))
        (.branch 6667 1
          (.branch 6663 10637895772709248262
            (.branch 6658 65791 (.branch 5375 1 .empty .empty) (.branch 6659 6 .empty .empty))
            (.branch 6665 10463932726783620124
              (.branch 6664 12428223917890587609 .empty .empty)
              (.branch 6666 12178014311288245306 .empty .empty)))
          (.branch 7953 10463932726783620124
            (.branch 7951 10637895772709248262
              (.branch 7950 255 .empty .empty)
              (.branch 7952 12428223917890587609 .empty .empty))
            (.branch 7955 10637895772709248262 (.branch 7954 12178014311288245306 .empty .empty) .empty))))
      (.branch 9270 100
        (.branch 9252 464
          (.branch 9242 255
            (.branch 7958 12178014311288245306
              (.branch 7957 10463932726783620124 .empty .empty)
              (.branch 7959 1 .empty .empty))
            (.branch 9247 10 (.branch 9243 8 .empty .empty) (.branch 9251 1 .empty .empty)))
          (.branch 9263 10000
            (.branch 9254 2 (.branch 9253 1347701581 .empty .empty) (.branch 9255 1 .empty .empty))
            (.branch 9267 10 (.branch 9264 100 .empty .empty) (.branch 9269 200 .empty .empty))))
        (.branch 9286 10000
          (.branch 9282 1000000
            (.branch 9280 1000000 (.branch 9279 1000000 .empty .empty) (.branch 9281 1000000 .empty .empty))
            (.branch 9284 1000000000 (.branch 9283 1000000000 .empty .empty) (.branch 9285 10000 .empty .empty)))
          (.branch 10592 10
            (.branch 9290 100 (.branch 9289 1 .empty .empty) (.branch 9303 10 .empty .empty))
            (.branch 10594 655360 (.branch 10593 12 .empty .empty) .empty))))))

private def increasingWords : FixtureWords :=
  (.branch 4092 6578265718914566014
    (.branch 1354 10000
      (.branch 1316 6738183225759319724
        (.branch 12 280376946017360
          (.branch 6 13069268253147808456
            (.branch 3 2014822435548475087
              (.branch 1 65791 (.branch 0 10 .empty .empty) (.branch 2 586493738162864214 .empty .empty))
              (.branch 5 13964761437185726837 (.branch 4 4800658207026962696 .empty .empty) .empty))
            (.branch 9 9818252964530392193
              (.branch 8 2680782695528375560 (.branch 7 6738183225759319724 .empty .empty) .empty)
              (.branch 11 136 (.branch 10 1 .empty .empty) .empty)))
          (.branch 24 100
            (.branch 19 673637723842562055
              (.branch 17 1747376017611121744
                (.branch 13 5 .empty .empty)
                (.branch 18 7214685204223234083 .empty .empty))
              (.branch 23 1120 (.branch 20 6578265718914566014 .empty .empty) .empty))
            (.branch 1310 65791
              (.branch 28 20 (.branch 26 1000 .empty .empty) .empty)
              (.branch 1315 13069268253147808456 (.branch 1311 2 .empty .empty) .empty))))
        (.branch 1335 10
          (.branch 1323 586493738162864214
            (.branch 1320 464
              (.branch 1318 9818252964530392193
                (.branch 1317 2680782695528375560 .empty .empty)
                (.branch 1319 1 .empty .empty))
              (.branch 1322 1 (.branch 1321 1347701581 .empty .empty) .empty))
            (.branch 1326 13964761437185726837
              (.branch 1325 4800658207026962696 (.branch 1324 2014822435548475087 .empty .empty) .empty)
              (.branch 1332 100 (.branch 1331 100 .empty .empty) .empty)))
          (.branch 1348 1000000
            (.branch 1343 1000
              (.branch 1338 100 (.branch 1337 200 .empty .empty) .empty)
              (.branch 1347 1000000 (.branch 1345 5 .empty .empty) .empty))
            (.branch 1351 1000000000
              (.branch 1350 1000000 (.branch 1349 1000000 .empty .empty) .empty)
              (.branch 1353 10000 (.branch 1352 1000000000 .empty .empty) .empty)))))
      (.branch 2696 10000
        (.branch 2672 1
          (.branch 2666 6738183225759319724
            (.branch 2660 65791
              (.branch 1358 100 (.branch 1357 1 .empty .empty) (.branch 1371 10 .empty .empty))
              (.branch 2665 13069268253147808456 (.branch 2661 3 .empty .empty) .empty))
            (.branch 2669 1
              (.branch 2668 9818252964530392193 (.branch 2667 2680782695528375560 .empty .empty) .empty)
              (.branch 2671 9920333392 (.branch 2670 976 .empty .empty) .empty)))
          (.branch 2683 190
            (.branch 2676 4800658207026962696
              (.branch 2674 586493738162864214
                (.branch 2673 100 .empty .empty)
                (.branch 2675 2014822435548475087 .empty .empty))
              (.branch 2678 9 (.branch 2677 13964761437185726837 .empty .empty) .empty))
            (.branch 2690 1
              (.branch 2689 16777473 (.branch 2684 200 .empty .empty) .empty)
              (.branch 2695 1000000 (.branch 2691 2 .empty .empty) .empty))))
        (.branch 4074 65791
          (.branch 2708 1000000
            (.branch 2702 16777729
              (.branch 2699 100 (.branch 2698 90 .empty .empty) (.branch 2700 100 .empty .empty))
              (.branch 2704 8 (.branch 2703 2 .empty .empty) .empty))
            (.branch 2712 100
              (.branch 2711 100 (.branch 2709 10000 .empty .empty) .empty)
              (.branch 2714 100 (.branch 2713 100 .empty .empty) .empty)))
          (.branch 4083 1
            (.branch 4080 12428223917890587609
              (.branch 4079 10637895772709248262 (.branch 4075 4 .empty .empty) .empty)
              (.branch 4082 12178014311288245306 (.branch 4081 10463932726783620124 .empty .empty) .empty))
            (.branch 4089 1747376017611121744
              (.branch 4085 5 (.branch 4084 165 .empty .empty) .empty)
              (.branch 4091 673637723842562055 (.branch 4090 7214685204223234083 .empty .empty) .empty))))))
    (.branch 9311 4800658207026962696
      (.branch 6708 6578265718914566014
        (.branch 6692 7214685204223234083
          (.branch 5395 12178014311288245306
            (.branch 5392 10637895772709248262
              (.branch 5387 255 (.branch 4098 4294967296 .empty .empty) (.branch 5388 5 .empty .empty))
              (.branch 5394 10463932726783620124 (.branch 5393 12428223917890587609 .empty .empty) .empty))
            (.branch 5403 1099511627776
              (.branch 5397 82 (.branch 5396 1 .empty .empty) .empty)
              (.branch 6691 1747376017611121744 (.branch 6690 65791 .empty .empty) .empty)))
          (.branch 6699 1
            (.branch 6696 12428223917890587609
              (.branch 6694 6578265718914566014
                (.branch 6693 673637723842562055 .empty .empty)
                (.branch 6695 10637895772709248262 .empty .empty))
              (.branch 6698 12178014311288245306 (.branch 6697 10463932726783620124 .empty .empty) .empty))
            (.branch 6705 1747376017611121744
              (.branch 6701 5 (.branch 6700 165 .empty .empty) .empty)
              (.branch 6707 673637723842562055 (.branch 6706 7214685204223234083 .empty .empty) .empty))))
        (.branch 9295 65791
          (.branch 8007 12178014311288245306
            (.branch 8004 10637895772709248262
              (.branch 6714 4294967296 (.branch 6709 1120 .empty .empty) (.branch 8003 16777471 .empty .empty))
              (.branch 8006 10463932726783620124 (.branch 8005 12428223917890587609 .empty .empty) .empty))
            (.branch 8010 10463932726783620124
              (.branch 8009 12428223917890587609 (.branch 8008 10637895772709248262 .empty .empty) .empty)
              (.branch 8012 1 (.branch 8011 12178014311288245306 .empty .empty) .empty)))
          (.branch 9304 1
            (.branch 9301 6738183225759319724
              (.branch 9300 13069268253147808456 (.branch 9296 11 .empty .empty) .empty)
              (.branch 9303 9818252964530392193 (.branch 9302 2680782695528375560 .empty .empty) .empty))
            (.branch 9307 2
              (.branch 9306 1330398800 (.branch 9305 976 .empty .empty) .empty)
              (.branch 9310 2014822435548475087 (.branch 9309 586493738162864214 .empty .empty) .empty)))))
      (.branch 12023 100
        (.branch 12006 13069268253147808456
          (.branch 10715 12428223917890587609
            (.branch 10709 511
              (.branch 9313 12
                (.branch 9312 13964761437185726837 .empty .empty)
                (.branch 9317 1000 .empty .empty))
              (.branch 10714 10637895772709248262 (.branch 10710 12 .empty .empty) .empty))
            (.branch 10718 1
              (.branch 10717 12178014311288245306 (.branch 10716 10463932726783620124 .empty .empty) .empty)
              (.branch 12002 8 (.branch 12001 255 .empty .empty) .empty)))
          (.branch 12013 2
            (.branch 12010 1
              (.branch 12008 2680782695528375560
                (.branch 12007 6738183225759319724 .empty .empty)
                (.branch 12009 9818252964530392193 .empty .empty))
              (.branch 12012 1347701581 (.branch 12011 464 .empty .empty) .empty))
            (.branch 12016 4800658207026962696
              (.branch 12015 2014822435548475087 (.branch 12014 586493738162864214 .empty .empty) .empty)
              (.branch 12022 100 (.branch 12017 13964761437185726837 .empty .empty) .empty))))
        (.branch 12044 10000
          (.branch 12038 1000000
            (.branch 12030 100
              (.branch 12028 200 (.branch 12026 10 .empty .empty) (.branch 12029 100 .empty .empty))
              (.branch 12036 5 (.branch 12034 1000 .empty .empty) .empty))
            (.branch 12041 1000000
              (.branch 12040 1000000 (.branch 12039 1000000 .empty .empty) .empty)
              (.branch 12043 1000000000 (.branch 12042 1000000000 .empty .empty) .empty)))
          (.branch 13352 268
            (.branch 12049 100
              (.branch 12048 1 (.branch 12045 10000 .empty .empty) .empty)
              (.branch 13351 10 (.branch 12062 10 .empty .empty) .empty))
            (.branch 13355 984176137851133314
              (.branch 13354 15416246903530894687 (.branch 13353 6790151886583889920 .empty .empty) .empty)
              (.branch 13357 34881 (.branch 13356 8146248400912852276 .empty .empty) .empty)))))))

/-- Two individually deficient legs, with zero free capital. -/
def twoUnderfunded : SvmState := { mode0Runtime with mem := fixtureMem twoWords }

/-- Target collateral 25, loss 26, cached maintenance 100. -/
def smallShortfall : SvmState := { mode0Runtime with mem := fixtureMem smallWords }

/-- Old target MM 90 and sibling MM 100, followed by refreshed target MM 100. -/
def increasingMm : SvmState := { Mode1KernelWitness.pre with mem := fixtureMem increasingWords }

/-- A check on the actual compiled dispatch result, with all three strict decreases. -/
def progressCheck (s : SvmState) (p : Ptr) : Bool :=
  match Core.dispatch ACC_MEM_LO s with
  | .ok _ t => decide ((
      (Leg.read t (legPtrAt p 0)).rawBasis.toNat < (Leg.read s (legPtrAt p 0)).rawBasis.toNat ∧
      (PortfolioHeader.read t p).totalMm.toNat < (PortfolioHeader.read s p).totalMm.toNat ∧
      activeLegCount t p < activeLegCount s p) ∧
      (PortfolioHeader.read t p).totalMm.toNat =
        (PortfolioHeader.read s p).totalMm.toNat - (Leg.read s (legPtrAt p 0)).cachedMm.toNat)
  | .err _ _ => false

theorem progress_of_check {s : SvmState} {p : Ptr} (check : progressCheck s p = true) :
    ∃ t, Core.dispatch ACC_MEM_LO s = .ok () t ∧
      (Leg.read t (legPtrAt p 0)).rawBasis.toNat < (Leg.read s (legPtrAt p 0)).rawBasis.toNat ∧
      (PortfolioHeader.read t p).totalMm.toNat < (PortfolioHeader.read s p).totalMm.toNat ∧
      activeLegCount t p < activeLegCount s p := by
  unfold progressCheck at check
  cases run : Core.dispatch ACC_MEM_LO s with
  | err code t => simp only [run, Bool.false_eq_true] at check
  | ok value t =>
    cases value
    rw [run, decide_eq_true_eq] at check
    exact ⟨t, rfl, check.1⟩

theorem exact_mm_of_check {s : SvmState} {p : Ptr} {t : SvmState}
    (check : progressCheck s p = true) (run : Core.dispatch ACC_MEM_LO s = .ok () t) :
    (PortfolioHeader.read t p).totalMm.toNat =
      (PortfolioHeader.read s p).totalMm.toNat - (Leg.read s (legPtrAt p 0)).cachedMm.toNat := by
  unfold progressCheck at check
  rw [run, decide_eq_true_eq] at check
  exact check.2

theorem two_underfunded_coherent : PortfolioMarginCoherent twoUnderfunded p0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PflMmExactRead
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj
    rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem small_shortfall_coherent : PortfolioMarginCoherent smallShortfall p0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PflMmExactRead
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj
    rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem increasing_mm_coherent : PortfolioMarginCoherent increasingMm p1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PflMmExactRead
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj
    rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

abbrev Underfunded (s : SvmState) (p : Ptr) (i : UInt64) : Prop :=
  legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
    (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
      (Leg.read s (legPtrAt p i)).posPnl.toNat < (Leg.read s (legPtrAt p i)).cachedMm.toNat

theorem two_underfunded_facts :
    PortfolioSynced twoUnderfunded p0 ∧ activeLegCount twoUnderfunded p0 = 2 ∧
      portfolioEquityNat twoUnderfunded p0 < portfolioMmNat twoUnderfunded p0 ∧
      Underfunded twoUnderfunded p0 0 ∧ Underfunded twoUnderfunded p0 1 := by
  refine ⟨Or.inl ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem small_shortfall_facts :
    PortfolioSynced smallShortfall p0 ∧ activeLegCount smallShortfall p0 = 2 ∧
      portfolioEquityNat smallShortfall p0 < portfolioMmNat smallShortfall p0 ∧
      legShortfallNat (PortfolioHeader.read smallShortfall p0) (Leg.read smallShortfall l0)
        (Market.read smallShortfall m0) = 1 ∧
      legLossNat (Leg.read smallShortfall l0) (Market.read smallShortfall m0) = 26 ∧
      (Leg.read smallShortfall l0).cachedMm.toNat = 100 := by
  refine ⟨Or.inl ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem increasing_mm_facts :
    PortfolioSynced increasingMm p1 ∧ activeLegCount increasingMm p1 = 2 ∧
      portfolioEquityNat increasingMm p1 < portfolioMmNat increasingMm p1 ∧
      legShortfallNat (PortfolioHeader.read increasingMm p1) (Leg.read increasingMm l1)
        (Market.read increasingMm m1) = 0 ∧
      (PortfolioHeader.read increasingMm p1).totalMm.toNat = 190 ∧
      (Leg.read increasingMm l1).cachedMm.toNat = 90 ∧
      newMarginNat (Leg.read increasingMm l1) (Market.read increasingMm m1)
        (Market.read increasingMm m1).mmBps = 100 := by
  refine ⟨Or.inl ?_, ?_⟩
  · decide +kernel
  · decide +kernel

/-- The refreshed MM is observed at the actual settle output, before the keeper close. -/
def increasingTraceCheck : Bool :=
  match Core.Kernels.getClockSlot increasingMm with
  | .err _ _ => false
  | .ok slot a =>
    match settleAndRefreshLeg (ACC_MEM_LO + 96) m1 p1 0 slot false a with
    | .err _ _ => false
    | .ok sf b => decide (sf = 0 ∧ (PortfolioHeader.read b p1).totalMm.toNat = 200 ∧
        (Leg.read b l1).cachedMm.toNat = 100)

theorem two_underfunded_dispatch_checked : progressCheck twoUnderfunded p0 = true := by decide +kernel

theorem small_shortfall_dispatch_checked : progressCheck smallShortfall p0 = true := by decide +kernel

theorem increasing_mm_dispatch_checked : progressCheck increasingMm p1 = true := by decide +kernel

theorem increasing_mm_trace_checked : increasingTraceCheck = true := by decide +kernel

/-- Non-vacuity: two deficient live legs in a coherent synced breach execute Mode 0. -/
theorem two_underfunded_witness :
    PortfolioMarginCoherent twoUnderfunded p0 ∧ PortfolioSynced twoUnderfunded p0 ∧
      Underfunded twoUnderfunded p0 0 ∧ Underfunded twoUnderfunded p0 1 ∧
      ∃ t, Core.dispatch ACC_MEM_LO twoUnderfunded = .ok () t ∧
        (Leg.read t l0).rawBasis.toNat < (Leg.read twoUnderfunded l0).rawBasis.toNat ∧
        (PortfolioHeader.read t p0).totalMm.toNat < (PortfolioHeader.read twoUnderfunded p0).totalMm.toNat ∧
        activeLegCount t p0 < activeLegCount twoUnderfunded p0 :=
  ⟨two_underfunded_coherent, two_underfunded_facts.1, two_underfunded_facts.2.2.2.1,
    two_underfunded_facts.2.2.2.2, progress_of_check two_underfunded_dispatch_checked⟩

/-- Non-vacuity: the small positive shortfall executes the active-market Mode 0 close. -/
theorem small_shortfall_witness :
    PortfolioMarginCoherent smallShortfall p0 ∧ PortfolioSynced smallShortfall p0 ∧
      legShortfallNat (PortfolioHeader.read smallShortfall p0) (Leg.read smallShortfall l0)
        (Market.read smallShortfall m0) = 1 ∧
      legLossNat (Leg.read smallShortfall l0) (Market.read smallShortfall m0) <
        (Leg.read smallShortfall l0).cachedMm.toNat ∧
      ∃ t, Core.dispatch ACC_MEM_LO smallShortfall = .ok () t ∧
        (Leg.read t l0).rawBasis.toNat < (Leg.read smallShortfall l0).rawBasis.toNat ∧
        (PortfolioHeader.read t p0).totalMm.toNat < (PortfolioHeader.read smallShortfall p0).totalMm.toNat ∧
        activeLegCount t p0 < activeLegCount smallShortfall p0 := by
  refine ⟨small_shortfall_coherent, small_shortfall_facts.1, small_shortfall_facts.2.2.2.1, ?_,
    progress_of_check small_shortfall_dispatch_checked⟩
  rw [small_shortfall_facts.2.2.2.2.1, small_shortfall_facts.2.2.2.2.2]
  decide

/-- Non-vacuity: the solvent target with increasing refreshed MM executes the Mode 1 close. -/
theorem increasing_mm_witness :
    PortfolioMarginCoherent increasingMm p1 ∧ PortfolioSynced increasingMm p1 ∧
      increasingTraceCheck = true ∧
      ∃ t, Core.dispatch ACC_MEM_LO increasingMm = .ok () t ∧
        (Leg.read t l1).rawBasis.toNat < (Leg.read increasingMm l1).rawBasis.toNat ∧
        (PortfolioHeader.read t p1).totalMm.toNat < (PortfolioHeader.read increasingMm p1).totalMm.toNat ∧
        activeLegCount t p1 < activeLegCount increasingMm p1 ∧
        (PortfolioHeader.read t p1).totalMm.toNat = 100 := by
  obtain ⟨t, run, raw, mm, count⟩ := progress_of_check increasing_mm_dispatch_checked
  refine ⟨increasing_mm_coherent, increasing_mm_facts.1, increasing_mm_trace_checked,
    t, run, raw, mm, count, ?_⟩
  have exactMm := exact_mm_of_check increasing_mm_dispatch_checked run
  rw [increasing_mm_facts.2.2.2.2.1, increasing_mm_facts.2.2.2.2.2.1] at exactMm
  exact exactMm

/-- Astra's gain puts collateral strictly between cached and refreshed maintenance. -/
def gainBetweenMm : SvmState := increasingMm.writeU64 (m1 + Market.kLongOff) 960000

def gainBetweenTraceCheck : Bool :=
  match Core.Kernels.getClockSlot gainBetweenMm with
  | .err _ _ => false
  | .ok slot a =>
    match settleAndRefreshLeg (ACC_MEM_LO + 96) m1 p1 0 slot false a with
    | .err _ _ => false
    | .ok sf b => decide (sf = 0 ∧
        (PortfolioHeader.read b p1).capital.toNat + (Leg.read b l1).lockedMm.toNat +
          (Leg.read b l1).posPnl.toNat = 95 ∧ (Leg.read b l1).cachedMm.toNat = 100)

theorem gain_between_mm_checked :
    portfolioEquityNat gainBetweenMm p1 = 100 ∧ portfolioMmNat gainBetweenMm p1 = 190 ∧
      (Leg.read gainBetweenMm l1).cachedMm.toNat = 90 ∧
      (PortfolioHeader.read gainBetweenMm p1).capital.toNat + (Leg.read gainBetweenMm l1).lockedMm.toNat +
        (Leg.read gainBetweenMm l1).posPnl.toNat +
          legGainNat (Leg.read gainBetweenMm l1) (Market.read gainBetweenMm m1) = 95 ∧
      newMarginNat (Leg.read gainBetweenMm l1) (Market.read gainBetweenMm m1)
        (Market.read gainBetweenMm m1).mmBps = 100 ∧
      gainBetweenTraceCheck = true ∧ progressCheck gainBetweenMm p1 = true := by
  decide +kernel

/-- The checked gain-between-margins case executes the actual Mode 1 instruction and ends at MM 100. -/
theorem gain_between_cached_and_refreshed_mm_witness :
    portfolioEquityNat gainBetweenMm p1 = 100 ∧ portfolioMmNat gainBetweenMm p1 = 190 ∧
      (Leg.read gainBetweenMm l1).cachedMm.toNat = 90 ∧
      (PortfolioHeader.read gainBetweenMm p1).capital.toNat + (Leg.read gainBetweenMm l1).lockedMm.toNat +
        (Leg.read gainBetweenMm l1).posPnl.toNat +
          legGainNat (Leg.read gainBetweenMm l1) (Market.read gainBetweenMm m1) = 95 ∧
      newMarginNat (Leg.read gainBetweenMm l1) (Market.read gainBetweenMm m1)
        (Market.read gainBetweenMm m1).mmBps = 100 ∧ gainBetweenTraceCheck = true ∧
      ∃ t, Core.dispatch ACC_MEM_LO gainBetweenMm = .ok () t ∧
        (Leg.read t l1).rawBasis.toNat < (Leg.read gainBetweenMm l1).rawBasis.toNat ∧
        (PortfolioHeader.read t p1).totalMm.toNat < (PortfolioHeader.read gainBetweenMm p1).totalMm.toNat ∧
        activeLegCount t p1 < activeLegCount gainBetweenMm p1 ∧
        (PortfolioHeader.read t p1).totalMm.toNat = 100 := by
  obtain ⟨equity, mm, cached, gain, fresh, trace, check⟩ := gain_between_mm_checked
  obtain ⟨t, run, raw, drop, count⟩ := progress_of_check check
  refine ⟨equity, mm, cached, gain, fresh, trace, t, run, raw, drop, count, ?_⟩
  have exactMm := exact_mm_of_check check run
  have total : (PortfolioHeader.read gainBetweenMm p1).totalMm.toNat = 190 := by decide +kernel
  rw [total, cached] at exactMm
  exact exactMm

/-- Clock output of the concrete TxBuilder fixture used by the top-level instantiation. -/
def completeFixtureClock : SvmState :=
  match Core.Kernels.getClockSlot witSetup.slots.sPre with
  | .ok _ t => t
  | .err _ t => t

theorem complete_fixture_synced :
    PortfolioSynced completeFixtureClock (witSetup.slots.dataPtr 2) := by
  apply Or.inl
  decide +kernel

theorem complete_fixture_two_legs :
    activeLegCount completeFixtureClock (witSetup.slots.dataPtr 2) = 2 := by
  obtain ⟨clk, _, clock, count, _⟩ := TypedLiqMultiLegExists.multiLeg_two_leg_mode0_witness.2
  have clockEq : clk = completeFixtureClock := by
    unfold completeFixtureClock
    rw [clock]
  rwa [clockEq] at count

/-- Direct application of the portfolio-wide completeness theorem to a serialized two-leg transaction. -/
theorem complete_theorem_instantiation_witness :
    let sIn := completeFixtureClock
    let p := witSetup.slots.dataPtr 2
    activeLegCount sIn p = 2 ∧ ∃ markets : UInt64 → Market,
      PortfolioMarginCoherent sIn p ∧ PortfolioSynced sIn p ∧
      portfolioEquityNat sIn p < portfolioMmNat sIn p ∧
      ∃ (i : UInt64) (mode : UInt8) (input : Ptr) (s t : SvmState), i.toNat < 8 ∧
        ((mode = 0 ∧ 0 < legShortfallNat (PortfolioHeader.read sIn p)
            (Leg.read sIn (legPtrAt p i)) (markets i)) ∨
          (mode = 1 ∧ legShortfallNat (PortfolioHeader.read sIn p)
            (Leg.read sIn (legPtrAt p i)) (markets i) = 0)) ∧
        Core.dispatch input s = .ok () t ∧
        (Leg.read t (legPtrAt p i)).rawBasis.toNat < (Leg.read sIn (legPtrAt p i)).rawBasis.toNat ∧
        (PortfolioHeader.read t p).totalMm.toNat < (PortfolioHeader.read sIn p).totalMm.toNat ∧
        activeLegCount t p < activeLegCount sIn p := by
  refine ⟨complete_fixture_two_legs, ?_⟩
  obtain ⟨h⟩ := TypedLiqMultiLegExists.multiLeg_two_leg_mode0_witness.1
  let c := mode0ConditionsOfCovered h
  have clockEq : h.sIn = completeFixtureClock := by
    unfold completeFixtureClock
    rw [h.clock]
  have victimEq : AccountView.dataPtr h.victim = witSetup.slots.dataPtr 2 := by
    have unpack := h.unpack
    have concrete : (match Core.TradeAndLiqOps.LiquidateBaseAccs.unpack
        ACC_MEM_LO witSetup.slots.sPre with
      | .ok (_, _, victim, _, _, _, _, _, _) _ => AccountView.dataPtr victim
      | .err _ _ => 0) = witSetup.slots.dataPtr 2 := by decide +kernel
    rw [unpack] at concrete
    exact concrete
  have synced : PortfolioSynced h.sIn (AccountView.dataPtr h.victim) := by
    rw [clockEq, victimEq]
    exact complete_fixture_synced
  have complete := multiLeg_equity_below_mm_liquidation_complete
    h.coherent synced h.equityBreach (fun _ => h.M)
  have resources : ∀ i : UInt64, i.toNat < 8 →
      legIsOpen (Leg.read h.sIn (legPtrAt (AccountView.dataPtr h.victim) i)) = true →
      (PortfolioHeader.read h.sIn (AccountView.dataPtr h.victim)).capital.toNat +
        (Leg.read h.sIn (legPtrAt (AccountView.dataPtr h.victim) i)).lockedMm.toNat +
        (Leg.read h.sIn (legPtrAt (AccountView.dataPtr h.victim) i)).posPnl.toNat <
          (Leg.read h.sIn (legPtrAt (AccountView.dataPtr h.victim) i)).cachedMm.toNat →
      ∃ (input : Ptr) (s : SvmState), Nonempty (CompleteResources input s h.sIn
        (AccountView.dataPtr h.victim) i h.M
        (PortfolioHeader.read h.sIn (AccountView.dataPtr h.victim))
        (Leg.read h.sIn (legPtrAt (AccountView.dataPtr h.victim) i))) := by
    intro i hi _ deficient
    have index : i = h.i := by
      by_cases eq : i = h.i
      · exact eq
      · have covered := h.sibCovered i hi eq
        omega
    subst i
    refine ⟨ACC_MEM_LO, witSetup.slots.sPre, ⟨?_, ?_, ?_⟩⟩
    · intro _
      refine ⟨c, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · exact h.reads.rh.symm
      · exact h.reads.rl.symm
    · intro zero
      have positive : 0 < legShortfallNat h.H h.L h.M := c.shortfall
      rw [h.reads.rh, h.reads.rl] at zero
      omega
    · intro zero
      have positive : 0 < legShortfallNat h.H h.L h.M := c.shortfall
      rw [h.reads.rh, h.reads.rl] at zero
      omega
  have result := complete resources
  rw [clockEq, victimEq] at result
  refine ⟨fun _ => h.M, ?_, complete_fixture_synced, ?_, result⟩
  · simpa only [clockEq, victimEq] using h.coherent
  · simpa only [clockEq, victimEq] using h.equityBreach

end CoverageWitness

end Percolator.Verify.TypedLiqMultiLegComplete

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMultiLegComplete."
