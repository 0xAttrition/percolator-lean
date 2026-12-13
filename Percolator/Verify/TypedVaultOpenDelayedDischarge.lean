import Percolator.Verify.TypedVaultCpiDischarge
import Percolator.Verify.TypedVaultWithdrawFull
import Percolator.Verify.TypedWithdrawOpenMultiLeg

/-!
Read-level freshness discharge for compiled Core Op 7 with open portfolios.
Multi-market linked payment and delayed/open-LP composition from caller-stable callee read facts.
Ref #114, #115.
-/
namespace Percolator.Verify.TypedVaultOpenDelayedDischarge

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto ConstructiveChainAuto
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.TypedAccounts Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWithdrawOpenMultiLeg
open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultWithdrawFull
open Percolator
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitted LeanSVM.Verify.SplTransport
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedInsWithdrawPayment

private def env (s : SvmState) :=
  (s.cpiHandler, s.callerProgramId, s.txDataAllocated, s.callerSlotPrivileges,
    s.cpiBaselineMem, s.linkedCalleeProgs, s.cpiBaselineSlots)
private def EnvPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r t, m s = .ok r t → env t = env s
private theorem EnvPres.pureM {m : SolanaM α} (h : PureM m) : EnvPres m := by
  intro s r t run
  rw [h s r t run]
private theorem EnvPres.bind {m : SolanaM α} {f : α → SolanaM β}
    (hm : EnvPres m) (hf : ∀ a, EnvPres (f a)) : EnvPres (m >>= f) := by
  intro s r t run
  obtain ⟨a, u, h, g⟩ := (bind_ok_iff ..).mp run
  exact (hf a u r t g).trans (hm s a u h)
private theorem EnvPres.ite (q : Prop) [Decidable q] {a b : SolanaM α}
    (ha : EnvPres a) (hb : EnvPres b) : EnvPres (if q then a else b) := by
  split
  · exact ha
  · exact hb
private theorem EnvPres.cond (q : Bool) {a b : SolanaM α}
    (ha : EnvPres a) (hb : EnvPres b) : EnvPres (if q then a else b) := by
  cases q
  · exact hb
  · exact ha
private theorem EnvPres.md (a b d : UInt64) : EnvPres (LeanSVM.Math.mulDiv64 a b d) := by
  intro s r t run
  rcases mulDiv64_state_eq a b d r s t run with rfl | rfl
  all_goals rfl
private theorem EnvPres.mdc (a b d : UInt64) : EnvPres (LeanSVM.Math.mulDiv64Ceil a b d) := by
  unfold LeanSVM.Math.mulDiv64Ceil
  repeat' with_reducible first
    | exact EnvPres.pureM SvmPeel.PureOp.pureM
    | exact EnvPres.md _ _ _
    | apply EnvPres.bind
    | apply EnvPres.ite
    | apply EnvPres.cond
    | intro _
private theorem liveEnv (p lp m pid slot : UInt64) :
    EnvPres (Core.Kernels.verifyLegFreshAgainstMkt p lp m pid slot true) := by
  unfold Core.Kernels.verifyLegFreshAgainstMkt Core.Kernels.effQtyCeil
    Core.Kernels.computeMarginWithAdlFloor Core.Kernels.computeMarginReq
  simp only [Bool.or_true, ↓reduceIte]
  repeat' with_reducible first
    | exact EnvPres.pureM SvmPeel.PureOp.pureM
    | exact EnvPres.mdc _ _ _
    | apply EnvPres.bind
    | apply EnvPres.ite
    | apply EnvPres.cond
    | intro _

private theorem liveFrame {p lp m pid slot : UInt64} {s t : SvmState}
    (room : StackRoom s 40)
    (run : Core.Kernels.verifyLegFreshAgainstMkt p lp m pid slot true s = .ok () t) :
    AccountFrameAuto.StepFrame (fun _ => False) 40 s t := by
  unfold Core.Kernels.verifyLegFreshAgainstMkt at run
  svm_symexec +split run using [Core.Kernels.effQtyCeil, margin_frame]
  all_goals exact ⟨hframe.mem, hstack.mono (by decide), hframe.slotEq⟩

private theorem effQtyCeil_exists_clean (rawB oi raw : UInt64) {s : SvmState} (hSp : StackRoom s 8) :
    ∃ r t, Core.Kernels.effQtyCeil rawB oi raw s = .ok r t ∧ StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, t, run, -, -, step, mem, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s
    (by simpa using ‹¬ (raw == 0) = true›) (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, t, run, step, memStackOr_false_of_stack mem⟩

private theorem cmaf_exists_clean (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, Core.Kernels.computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t ∧
      StackStep s t 16 ∧ MemStackOr s t (fun _ => False) := by
  unfold Core.Kernels.computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he], StackStep.refl _ _, MemStackOr.refl _ _⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, hm1, -⟩ := mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (hSp.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  obtain ⟨q2, s2, r2, -, -, hs2, hm2, -⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    (StackStep.room_after (need := 8) (k := 8) hSp hs1)
  have hReq : Core.Kernels.computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [Core.Kernels.computeMarginReq, ite_eq_right he]
    exact bind_step r1 r2
  have hq2 := (computeMarginReq_spec hSp hReq).1
  refine ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by
    rwa [adlDustMargin_toNat, hq2])) rfl), (hs1.trans hs2).mono (by omega),
    (memStackOr_false_of_stack hm1).trans_same (memStackOr_false_of_stack hm2)⟩

private theorem openMargins_clean {L : Leg} {M : Market} {s : SvmState} (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) (room : StackRoom s 40)
    (notional : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (mm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (im : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64) :
    ∃ eff a nM b nI t,
      Core.Kernels.effQtyCeil L.rawBasis (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s = .ok eff a ∧
      Core.Kernels.computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.mmBps M.minMm a = .ok nM b ∧
      Core.Kernels.computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.imBps M.minMm b = .ok nI t ∧
      StackStep s t 40 ∧ MemStackOr s t (fun _ => False) ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nM < M.minMm)) = true
        then M.minMm else nM).toNat = newMarginNat L M M.mmBps ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nI < M.minMm)) = true
        then M.minMm else nI).toNat = newMarginNat L M M.imBps := by
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨eff, a, run, stA, memA⟩ := effQtyCeil_exists_clean L.rawBasis oi raw (room.mono (by omega))
  obtain ⟨eq, _⟩ := effQtyCeil_spec (room.mono (by omega)) run
  have value : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr, oi, raw]
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) stA
  obtain ⟨nM, b, runM, stB, memB⟩ := cmaf_exists_clean eff oi raw M.markPrice M.mmBps M.minMm roomA
    (value ▸ notional) (value ▸ mm)
  obtain ⟨mVal, _⟩ := computeMarginWithAdlFloor_spec roomA runM
  have roomB := StackStep.room_after (need := 16) (k := 24) room (stA.trans stB)
  obtain ⟨nI, t, runI, stC, memC⟩ := cmaf_exists_clean eff oi raw M.markPrice M.imBps M.minMm roomB
    (value ▸ notional) (value ▸ im)
  obtain ⟨iVal, _⟩ := computeMarginWithAdlFloor_spec roomB runI
  exact ⟨eff, a, nM, b, nI, t, run, runM, runI, ((stA.trans stB).trans stC).mono (by omega),
    (memA.trans_same memB).trans_same memC, newMargin_toNat value mVal rfl, newMargin_toNat value iVal rfl⟩

open Core.Kernels in
private theorem liveAgainst_exists {p lp mkt pid slot : Ptr} {s : SvmState}
    (span : SpanValid lp Leg.size)
    (owner : accOwner s mkt = readPubkey s pid)
    (size : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (magic : (Market.read s (AccountView.dataPtr mkt)).magic = MAGIC_MARKET)
    (hs : (Leg.read s lp).side ≠ SIDE_FLAT) (hr : 0 < (Leg.read s lp).rawBasis.toNat)
    (bk : (Leg.read s lp).bankruptMark = 0)
    (entry : (Leg.read s lp).entryK = (if (Leg.read s lp).side = SIDE_LONG then
      (Market.read s (AccountView.dataPtr mkt)).kLong else (Market.read s (AccountView.dataPtr mkt)).kShort))
    (post : ((Market.read s (AccountView.dataPtr mkt)).lastOracleSlot != slot ||
      (Leg.read s lp).postOracle == 1) = true)
    (mmEq : (Leg.read s lp).cachedMm.toNat = newMarginNat (Leg.read s lp)
      (Market.read s (AccountView.dataPtr mkt)) (Market.read s (AccountView.dataPtr mkt)).mmBps)
    (fits : LiveMarginFits (Leg.read s lp) (Market.read s (AccountView.dataPtr mkt))) (room : StackRoom s 40)
    (imEq : (Leg.read s lp).cachedIm.toNat = newMarginNat (Leg.read s lp)
      (Market.read s (AccountView.dataPtr mkt)) (Market.read s (AccountView.dataPtr mkt)).imBps) :
    ∃ t, verifyLegFreshAgainstMkt p lp mkt pid slot true s = .ok () t ∧ StepOK s t 40 := by
  let L := Leg.read s lp
  let M := Market.read s (AccountView.dataPtr mkt)
  obtain ⟨eff, a, nM, b, nI, e, effRun, mmRun, imRun, step, mem, mm, im⟩ :=
    openMargins_clean hs hr room fits.1 fits.2.1 fits.2.2
  have lb : Leg.read b lp = L := Leg.read_eq_of_memStackOr span
    (by
      have stA := (effQtyCeil_spec (room.mono (by omega)) effRun).2
      have stB := (computeMarginWithAdlFloor_spec
        (StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) stA.1) mmRun).2
      exact stA.2.1.trans_same stB.2.1) (by simp)
  have le : Leg.read e lp = L := Leg.read_eq_of_memStackOr span mem (by simp)
  have mmEq := UInt64.toNat_inj.mp (mmEq.trans mm.symm)
  have imE := UInt64.toNat_inj.mp (imEq.trans im.symm)
  simp only [bne_iff_ne.mpr hs, Bool.true_and] at mmEq imE
  have k := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.kLongOff Market.kShortOff M.kLong M.kShort rfl rfl
  have oi := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort rfl rfl
  have raw := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.rawBasisLongOff Market.rawBasisShortOff M.rawBasisLong M.rawBasisShort rfl rfl
  suffices run : verifyLegFreshAgainstMkt p lp mkt pid slot true s = .ok () e from
    ⟨e, run, ⟨step, mem, (liveFrame room run).slotEq⟩⟩
  unfold verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨owner, rfl⟩) ?_
  have bk := beq_iff_eq.mpr bk
  change (s.readU8 (lp + Leg.bankruptMarkOff) == 0) = true at bk
  have entry := beq_iff_eq.mpr entry
  have cm := beq_iff_eq.mpr mmEq
  have ci := beq_iff_eq.mpr imE
  have magic := beq_iff_eq.mpr magic
  have size := beq_iff_eq.mpr size
  have post := post
  repeat' first
    | exact guard ci
    | exact guard cm
    | refine bind_step (guard (by first | assumption | rfl)) ?_
    | refine bind_step (fieldRun Leg.cachedMm lb) ?_
    | refine bind_step (fieldRun Leg.cachedIm le) ?_
    | refine bind_step (by first | exact k | exact oi | exact raw | exact effRun | exact mmRun | exact imRun) ?_
    | refine bind_step (a := s.readU64 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU8 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU32 _) (t := s) rfl ?_
    | exact (rfl : pure () e = .ok () e)
  simp only [bk, Bool.or_true, ↓reduceIte]
  repeat' first
    | exact guard ci
    | exact guard cm
    | refine bind_step (guard (by first | assumption | rfl)) ?_
    | refine bind_step (fieldRun Leg.cachedMm lb) ?_
    | refine bind_step (fieldRun Leg.cachedIm le) ?_
    | refine bind_step (by first | exact k | exact oi | exact raw | exact effRun | exact mmRun | exact imRun) ?_
    | refine bind_step (a := s.readU64 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU8 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU32 _) (t := s) rfl ?_
    | exact (rfl : pure () e = .ok () e)

def LiveTrailFacts (p progId trailStart trailCnt slot : UInt64) (t : SvmState) : Prop :=
  ∀ j : UInt64, j.toNat < 8 →
      (Leg.read t (Core.Kernels.legPtrAt p j)).active = 0 ∨
        (Leg.read t (Core.Kernels.legPtrAt p j)).side = SIDE_FLAT ∨
      ∃ (mkt : UInt64) (M : Market),
        Core.Kernels.findMktInTrailLoop trailStart (Core.Kernels.legPtrAt p j + Leg.marketOff)
            trailCnt t = .ok mkt t ∧
        mkt ≠ 0 ∧ Market.read t (AccountView.dataPtr mkt) = M ∧
        readPubkey t (AccountView.keyPtr mkt) = (Leg.read t (Core.Kernels.legPtrAt p j)).market ∧
        accOwner t mkt = readPubkey t progId ∧
        t.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧ M.magic = MAGIC_MARKET ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).active ≠ 0 ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).side ≠ SIDE_FLAT ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).lastRefreshSlot = slot ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).bankruptMark = 0 ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).cachedMm.toNat ≤
          (Leg.read t (Core.Kernels.legPtrAt p j)).lockedMm.toNat ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).cachedMm.toNat =
          newMarginNat (Leg.read t (Core.Kernels.legPtrAt p j)) M M.mmBps ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).cachedIm.toNat =
          newMarginNat (Leg.read t (Core.Kernels.legPtrAt p j)) M M.imBps ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).entryK =
          (if (Leg.read t (Core.Kernels.legPtrAt p j)).side = SIDE_LONG then M.kLong else M.kShort) ∧
        (M.lastOracleSlot ≠ slot ∨ (Leg.read t (Core.Kernels.legPtrAt p j)).postOracle = 1) ∧
        0 < (Leg.read t (Core.Kernels.legPtrAt p j)).rawBasis.toNat ∧
        LiveMarginFits (Leg.read t (Core.Kernels.legPtrAt p j)) M ∧
        (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
        M.status = STATUS_ACTIVE

private theorem freshLoop_multi {p ctx progId trailStart trailCnt slot : UInt64} {s : SvmState}
    (hTrailCnt : trailCnt > 0)
    (c0 : s.readU64 (ctx + 0) = progId) (c16 : s.readU64 (ctx + 16) = 0)
    (c24 : s.readU64 (ctx + 24) = trailStart) (c32 : s.readU64 (ctx + 32) = trailCnt)
    (hFc : ctx ≠ 0) (hCtx : ctx = s.stackSp) (hCtxHi : ctx.toNat + 40 < 2 ^ 64)
    (room : StackRoom s 832)
    (span : ∀ j : UInt64, j.toNat < 8 → SpanValid (Core.Kernels.legPtrAt p j) Leg.size)
    (hLeg : ∀ t : SvmState, (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) →
      LiveTrailFacts p progId trailStart trailCnt slot t) :
    ∃ t, Core.Kernels.checkAllLegsFreshLoop p ctx slot 0 true s = .ok () t ∧
      AccountFrameAuto.StepFrame (fun _ => False) 320 s t ∧ env t = env s := by
  suffices go : ∀ (j : UInt64) (t : SvmState),
      AccountFrameAuto.StepFrame (fun _ => False) (40 * j.toNat) s t → env t = env s →
      ∃ u, Core.Kernels.checkAllLegsFreshLoop p ctx slot j true t = .ok () u ∧
        AccountFrameAuto.StepFrame (fun _ => False) (40 * max j.toNat 8) s u ∧ env u = env s by
    simpa using go 0 s (AccountFrameAuto.StepFrame.refl _ _ _) rfl
  intro j
  induction j using Core.Kernels.checkAllLegsFreshLoop.induct p with
  | case1 j hj =>
    intro t fr he
    refine ⟨t, ?_, ?_, he⟩
    · rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_left hj]
      rfl
    · exact fr.mono (by simp) (by omega)
  | case2 j hj next =>
    intro t fr he
    have hj8 : j.toNat < 8 := Nat.lt_of_not_le fun e => hj (UInt64.le_iff_toNat_le.mpr e)
    have hn : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add]
      change (j.toNat + 1) % 2 ^ 64 = j.toNat + 1
      omega
    have high (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : t.mem x = s.mem x :=
      fr.mem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans room.2 hx), id⟩)
    have rd (o : UInt64) (ho : o.toNat + 8 ≤ 40) : t.readU64 (ctx + o) = s.readU64 (ctx + o) := by
      have nw : (ctx + o).toNat = ctx.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
      refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
      have lo : s.stackSp.toNat ≤ x.toNat := by
        have := hx.1
        rw [nw, hCtx] at this
        omega
      exact fr.mem x (not_or.mpr ⟨Nat.not_lt.mpr lo, id⟩)
    have roomT : StackRoom t 40 := by
      have := fr.stack.1
      have := room.1
      exact ⟨by omega, Nat.le_trans fr.stack.2 room.2⟩
    have nextBound : 40 * j.toNat + 40 ≤ 40 * (j + 1).toNat := by
      rw [hn]
      omega
    have finish (v : SvmState)
        (fv : AccountFrameAuto.StepFrame (fun _ => False) 40 t v) (ev : env v = env t) :
        ∃ u, Core.Kernels.checkAllLegsFreshLoop p ctx slot (j + 1) true v = .ok () u ∧
          AccountFrameAuto.StepFrame (fun _ => False) (40 * max j.toNat 8) s u ∧ env u = env s := by
      have comp := fr.trans_same fv
      have comp' := comp.mono (fun _ h => h) nextBound
      obtain ⟨u, runNext, fu, eu⟩ := next v comp' (ev.trans he)
      have budget : 40 * max (j + 1).toNat 8 = 40 * max j.toNat 8 := by
        rw [hn]
        omega
      exact ⟨u, runNext, budget ▸ fu, eu⟩
    have skip := finish t (AccountFrameAuto.StepFrame.refl _ _ _) rfl
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right hj]
    rcases hLeg t high j hj8 with hFlat | hFlat | ⟨mkt, M, hFind, hmNe, hM, hKey, hOwn, hSz, hMag,
      hAct, hSide, hFresh, hBk, hLock, hCm, hCi, hK, hOra, hRaw, hFits, _, _⟩
    · obtain ⟨u, run, fu, eu⟩ := skip
      refine ⟨u, bind_step rfl ?_, fu, eu⟩
      change t.readU8 _ = 0 at hFlat
      rw [ite_eq_right (fun e => bne_iff_ne.mp e hFlat)]
      exact run
    · obtain ⟨u, run, fu, eu⟩ := skip
      refine ⟨u, bind_step rfl ?_, fu, eu⟩
      by_cases hA : (t.readU8 (Core.Kernels.legPtrAt p j + Leg.activeOff) != 0) = true
      · rw [ite_eq_left hA]
        refine bind_step rfl ?_
        change t.readU8 _ = SIDE_FLAT at hFlat
        rw [ite_eq_right (fun e => bne_iff_ne.mp e hFlat)]
        exact run
      · rw [ite_eq_right hA]
        exact run
    · have mag : (Market.read t (AccountView.dataPtr mkt)).magic = MAGIC_MARKET := hM ▸ hMag
      obtain ⟨v, against, _⟩ := liveAgainst_exists (p := p) (span j hj8) hOwn hSz mag hSide hRaw hBk
        (by simpa [hM] using hK) (by
          rw [hM]
          exact (Bool.or_eq_true _ _).mpr (hOra.imp bne_iff_ne.mpr beq_iff_eq.mpr))
        (by simpa [hM] using hCm) (by simpa [hM] using hFits) roomT (by simpa [hM] using hCi)
      have verify : Core.Kernels.verifyLegMktFresh p (Core.Kernels.legPtrAt p j) ctx slot true t = .ok () v := by
        unfold Core.Kernels.verifyLegMktFresh Core.Kernels.FreshCtx.get_progId
          Core.Kernels.FreshCtx.get_mktArr Core.Kernels.FreshCtx.get_nArr
          Core.Kernels.FreshCtx.get_trailStart Core.Kernels.FreshCtx.get_trailCnt
        refine bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl ?_))))
        rw [(rd 0 (by decide)).trans c0, (rd 16 (by decide)).trans c16,
          (rd 24 (by decide)).trans c24, (rd 32 (by decide)).trans c32]
        rw [ite_eq_right (by decide : ¬ ((0 : UInt64) > 0))]
        refine bind_step (a := (0 : UInt64)) rfl ?_
        dsimp only
        rw [ite_eq_right (by decide : ¬ ((0 : UInt64) != 0) = true), ite_eq_left hTrailCnt]
        exact bind_step hFind (bind_step (guard (bne_iff_ne.mpr hmNe)) against)
      obtain ⟨u, run, fu, eu⟩ := finish v (liveFrame roomT against) (liveEnv _ _ _ _ _ t () v against)
      refine ⟨u, bind_step rfl ?_, fu, eu⟩
      rw [ite_eq_left (bne_iff_ne.mpr hAct :
        (t.readU8 (Core.Kernels.legPtrAt p j + Leg.activeOff) != 0) = true)]
      refine bind_step rfl ?_
      rw [ite_eq_left (bne_iff_ne.mpr hSide :
        (t.readU8 (Core.Kernels.legPtrAt p j + Leg.sideOff) != SIDE_FLAT) = true)]
      refine bind_step rfl (bind_step (guard (beq_iff_eq.mpr hFresh))
        (bind_step rfl (bind_step rfl (bind_step rfl (bind_step (guard
          ((Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hBk,
            decide_eq_true (UInt64.le_iff_toNat_le.mpr hLock)⟩)) ?_)))))
      rw [ite_eq_left (bne_iff_ne.mpr hFc)]
      exact bind_step verify run

/-- Resolve a present market by key, independent of its position in the trailing accounts. -/
theorem findMktInTrailLoop_exists {s : SvmState} {cur key count : UInt64}
    (mkts : List AccountView) (hc : TrailCursors cur mkts s) (hlen : count.toNat = mkts.length)
    (nd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker)
    (present : ∃ m ∈ mkts, accKey s m = readPubkey s key) :
    ∃ m ∈ mkts, accKey s m = readPubkey s key ∧
      Core.Kernels.findMktInTrailLoop cur key count s = .ok m s := by
  induction mkts generalizing cur count with
  | nil =>
    obtain ⟨m, hm, _⟩ := present
    simp at hm
  | cons m rest ih =>
    have positive : count > 0 := UInt64.lt_iff_toNat_lt.mpr (by
      rw [hlen]
      simp)
    have curEq : cur = m := by
      cases rest with
      | nil => exact hc
      | cons _ _ => exact hc.1
    subst cur
    by_cases eq : accKey s m = readPubkey s key
    · refine ⟨m, by simp, eq, ?_⟩
      have pk : pubkeyEq (AccountView.keyPtr m) key s = .ok true s :=
        (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true eq).symm, rfl⟩
      rw [Core.Kernels.findMktInTrailLoop, dite_eq_left positive]
      refine bind_step (a := s.readU8 m) rfl ?_
      rw [nd m (by simp), ite_eq_left (by rfl)]
      exact bind_step pk rfl
    · cases rest with
      | nil =>
        obtain ⟨x, hx, he⟩ := present
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        exact False.elim (eq (hx ▸ he))
      | cons m' rest =>
        have sub : (count - 1).toNat = (m' :: rest).length := by
          have one : (1 : UInt64).toNat = 1 := rfl
          rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (by
            rw [hlen, one]
            simp)), hlen, one]
          simp
        have tailPresent : ∃ x ∈ m' :: rest, accKey s x = readPubkey s key := by
          obtain ⟨x, hx, he⟩ := present
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (eq he)
          · exact ⟨x, hx, he⟩
        obtain ⟨x, hx, he, run⟩ := ih hc.2.2 sub
          (fun x hx => nd x (List.mem_cons_of_mem _ hx)) tailPresent
        refine ⟨x, List.mem_cons_of_mem _ hx, he, ?_⟩
        have pk : pubkeyEq (AccountView.keyPtr m) key s = .ok false s :=
          (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false eq).symm, rfl⟩
        rw [Core.Kernels.findMktInTrailLoop, dite_eq_left positive]
        refine bind_step (a := s.readU8 m) rfl ?_
        rw [nd m (by simp), ite_eq_left (by rfl)]
        exact bind_step pk (bind_step hc.2.1 run)

/-- Read-level live-leg conditions. Core recomputes both MM and IM. -/
def OpenLegFacts (p progId slot : Ptr) (mkts : List AccountView) (s : SvmState) : Prop :=
  ∀ j : UInt64, j.toNat < 8 →
    let L := Leg.read s (Core.Kernels.legPtrAt p j)
    L.active = 0 ∨ L.side = SIDE_FLAT ∨
    ∃ m ∈ mkts,
      let M := Market.read s (AccountView.dataPtr m)
      m ≠ 0 ∧ accKey s m = L.market ∧ accOwner s m = readPubkey s progId ∧
      s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧ M.magic = MAGIC_MARKET ∧
      L.active ≠ 0 ∧ L.side ≠ SIDE_FLAT ∧ L.lastRefreshSlot = slot ∧ L.bankruptMark = 0 ∧
      L.cachedMm.toNat ≤ L.lockedMm.toNat ∧ L.cachedMm.toNat = newMarginNat L M M.mmBps ∧
      L.cachedIm.toNat = newMarginNat L M M.imBps ∧
      L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ slot ∨ L.postOracle = 1) ∧ 0 < L.rawBasis.toNat ∧ LiveMarginFits L M ∧
      (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
      M.status = STATUS_ACTIVE

private theorem liveTrailFacts_of_openLegFacts {p progId cur count slot : Ptr} {s : SvmState}
    {mkts : List AccountView} (hc : TrailCursors cur mkts s) (hlen : count.toNat = mkts.length)
    (nd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker)
    (keys : ∀ x ∈ mkts, ∀ y ∈ mkts, accKey s x = accKey s y → x = y)
    (facts : OpenLegFacts p progId slot mkts s) : LiveTrailFacts p progId cur count slot s := by
  intro j hj
  rcases facts j hj with inactive | flat | ⟨m, hm, ne, key, own, sz, mag, rest⟩
  · exact Or.inl inactive
  · exact Or.inr (Or.inl flat)
  · right
    right
    have resolve := findMktInTrailLoop_exists mkts hc hlen nd ⟨m, hm, key⟩
    obtain ⟨found, hfound, foundKey, run⟩ := resolve
    have same : found = m := keys found hfound m hm (foundKey.trans key.symm)
    subst found
    exact ⟨m, Market.read s (AccountView.dataPtr m), run, ne, rfl, key, own, sz, mag, rest⟩

/-- Account data and key premises for Core freshness, before its clock/context stack writes. -/
structure OpenPortfolioFresh (p progId start count slot : Ptr) (mkts : List AccountView)
    (s : SvmState) : Prop where
  nonempty : count > 0
  countEq : count.toNat = mkts.length
  cursors : TrailCursors start mkts s
  headers : ∀ m ∈ mkts, inAccMem m 88
  markets : ∀ m ∈ mkts, SpanValid (AccountView.dataPtr m) Market.size
  legs : ∀ j : UInt64, j.toNat < 8 → SpanValid (Core.Kernels.legPtrAt p j) Leg.size
  program : inAccMem progId 32
  nondup : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker
  keys : ∀ x ∈ mkts, ∀ y ∈ mkts, accKey s x = accKey s y → x = y
  fresh : OpenLegFacts p progId slot mkts s

private theorem OpenPortfolioFresh.frame {p progId start count slot : Ptr} {mkts : List AccountView}
    {s t : SvmState} (h : OpenPortfolioFresh p progId start count slot mkts s)
    (fr : MemStackOr s t (fun _ => False)) : OpenPortfolioFresh p progId start count slot mkts t := by
  have hdr (m : AccountView) (hm : m ∈ mkts) : CpiBufAuto.HdrEq s t m := by
    exact CpiBufAuto.HdrEq.of_avoids fr (h.headers m hm) (fun _ _ bad => bad)
  have prog : readPubkey t progId = readPubkey s progId :=
    CpiBufAuto.readPubkey_outside_writes fr h.program (fun _ _ bad => bad)
  have fact : OpenLegFacts p progId slot mkts t := by
    intro j hj
    have le : Leg.read t (Core.Kernels.legPtrAt p j) = Leg.read s (Core.Kernels.legPtrAt p j) :=
      Leg.read_eq_of_memStackOr (h.legs j hj) fr (fun _ _ bad => bad)
    dsimp only
    rw [le]
    rcases h.fresh j hj with inactive | flat | ⟨m, hm, ne, key, own, sz, mag, rest⟩
    · exact Or.inl inactive
    · exact Or.inr (Or.inl flat)
    · right
      right
      refine ⟨m, hm, ?_⟩
      have me : Market.read t (AccountView.dataPtr m) = Market.read s (AccountView.dataPtr m) :=
        Market.read_eq_of_memStackOr (h.markets m hm) fr (fun _ _ bad => bad)
      rw [me, (hdr m hm).key, (hdr m hm).owner, (hdr m hm).dataLen, prog]
      exact ⟨ne, key, own, sz, mag, rest⟩
  exact {
    nonempty := h.nonempty
    countEq := h.countEq
    cursors := h.cursors.mem_frame fr mkts h.headers (fun _ _ _ _ bad => bad)
    headers := h.headers
    markets := h.markets
    legs := h.legs
    program := h.program
    nondup := fun m hm => (CpiBufAuto.readU8_outside_writes fr
      (show inAccMem m 1 from ⟨(h.headers m hm).1, by
        have := (h.headers m hm).2
        omega⟩) (fun _ _ bad => bad)).trans (h.nondup m hm)
    keys := by
      intro x hx y hy eq
      apply h.keys x hx y hy
      rw [(hdr x hx).key, (hdr y hy).key] at eq
      exact eq
    fresh := fact
  }

/-- Compiled Op 7 with open legs and real SPL payment. The freshness loop is derived from
    account data, including exact live MM and IM, rather than assumed to succeed. -/
theorem core_withdraw_open_exists {s : SvmState} {input : Ptr}
    {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {start count : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg start count ix progId amount)
    (mkts : List AccountView)
    (fresh : OpenPortfolioFresh pfl.dataPtr progId start count s.slot mkts s)
    (room : StackRoom s 1024) :
    ∃ t, Core.VaultOps.handleWithdrawCollateral input s = .ok () t ∧
      t.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) - amount ∧
      t.readU64 (dex.dataPtr + DexOff.totalCapital) = s.readU64 (dex.dataPtr + DexOff.totalCapital) - amount ∧
      t.readU64 (dex.dataPtr + DexOff.vaultBalance) = s.readU64 (dex.dataPtr + DexOff.vaultBalance) - amount ∧
      splBalance t vaultPda = splBalance s vaultPda - amount ∧
      splBalance t destTok = splBalance s destTok + amount ∧
      MemStackOr s t (fun x => inSpan (pfl.dataPtr + PflOff.capital) 8 x ∨
        inSpan (dex.dataPtr + DexOff.totalCapital) 8 x ∨
        inSpan (dex.dataPtr + DexOff.vaultBalance) 8 x ∨ transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → t.cpiBaselineMem = some t.mem) := by
  apply core_handleWithdrawCollateral_exists h
  intro t frame slot stackEq c0 _ c16 c24 c32
  have roomT : StackRoom t 832 := by
    have sub : (s.stackSp - 80).toNat = s.stackSp.toNat - 80 :=
      u64_sub_toNat_noWrap (a := s.stackSp) (b := 80) (by
        have := room.1
        change 80 ≤ s.stackSp.toNat
        omega)
    unfold StackRoom
    rw [stackEq, sub]
    constructor
    · have := room.1
      omega
    · have := room.2
      omega
  have ctxNe : t.stackSp ≠ 0 := by
    intro eq
    have lo := roomT.1
    rw [eq] at lo
    contradiction
  have ctxHi : t.stackSp.toNat + 40 < 2 ^ 64 := by
    have := roomT.2
    have lim : STACK_MEM_HI.toNat + 40 < 2 ^ 64 := by decide
    omega
  have c24' : t.readU64 (t.stackSp + 24) = start := by
    simpa only [fresh.nonempty, ↓reduceIte] using c24
  obtain ⟨u, run, step, cfg⟩ := freshLoop_multi fresh.nonempty c0 c16 c24' c32 ctxNe rfl ctxHi roomT
    fresh.legs (fun v high => by
      have ft : MemStackOr s v (fun _ => False) := frame.trans_same (fun x hx => high x (by
        unfold stackOrRegion at hx
        omega))
      have f := fresh.frame ft
      exact liveTrailFacts_of_openLegFacts f.cursors f.countEq f.nondup f.keys f.fresh)
  have eqH := congrArg (fun e => e.1) cfg
  have eqP := congrArg (fun e => e.2.1) cfg
  have eqT := congrArg (fun e => e.2.2.1) cfg
  have eqS := congrArg (fun e => e.2.2.2.1) cfg
  have eqB := congrArg (fun e => e.2.2.2.2.1) cfg
  have eqL := congrArg (fun e => e.2.2.2.2.2.1) cfg
  have eqBS := congrArg (fun e => e.2.2.2.2.2.2) cfg
  exact ⟨u, run, step.to_memStackOr roomT.2, eqH, eqT, eqP, eqS, eqB, eqBS, eqL,
    step.stack.room_after (roomT.mono (by omega))⟩


/-- Core's writes preserve the IM and locked-MM words, so a precomputed 5×IM reserve
    becomes the vault exit gate after the exact collateral debit. -/
theorem fiveImGateWords_of_core_op7_frame {s t : SvmState} {input : Ptr}
    {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {start count : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg start count ix progId amount)
    (cap : t.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) - amount)
    (frame : MemStackOr s t (fun x => inSpan (pfl.dataPtr + PflOff.capital) 8 x ∨
      inSpan (dex.dataPtr + DexOff.totalCapital) 8 x ∨
      inSpan (dex.dataPtr + DexOff.vaultBalance) 8 x ∨ transferBalanceWrites vaultPda destTok x))
    (five : 5 * (s.readU64 (pfl.dataPtr + PflOff.totalIm)).toNat ≤
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat - amount.toNat +
        (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) :
    FiveImGateWords t.readU64 pfl.dataPtr := by
  have ps := h.pflSpan
  have ds := h.spl.dexSpan
  have vs := h.spl.vaultSpan
  have ts := h.spl.destSpan
  change inAccMem pfl 1064 at ps
  have pLo := ps.1
  have pHi := ps.2
  have dLo := ds.1
  have dHi := ds.2
  have vLo := vs.1
  have vHi := vs.2
  have tLo := ts.1
  have tHi := ts.2
  have pDat := dataPtr_toNat_of_lt (a := pfl) (by omega)
  have dDat := dataPtr_toNat_of_lt (a := dex) (by omega)
  have vDat := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
  have tDat := dataPtr_toNat_of_lt (a := destTok) (by omega)
  have kept (off : UInt64) (ho : off = PflOff.totalIm ∨ off = PflOff.totalLockedMm) :
      t.readU64 (pfl.dataPtr + off) = s.readU64 (pfl.dataPtr + off) := by
    apply readU64_outside_writes frame
    · rcases ho with rfl | rfl
      all_goals
        exact inAccMem_sub (show inAccMem pfl.dataPtr 976 from ⟨by
          have := ps.1
          omega, by
          have := ps.2
          omega⟩) (by decide)
    · intro x hx hw
      have dp := h.disjDP
      have pv := h.disjPV
      have pd := h.disjPD
      change spansDisjoint dex 224 pfl 1064 at dp
      change spansDisjoint pfl 1064 vaultPda 253 at pv
      change spansDisjoint pfl 1064 destTok 253 at pd
      rcases ho with rfl | rfl
      all_goals
        simp only [transferBalanceWrites] at hw
        simp only [inSpan, PflOff.capital, PflOff.totalIm, PflOff.totalLockedMm,
          DexOff.totalCapital, DexOff.vaultBalance, PortfolioHeader.capitalOff, PortfolioHeader.totalImOff,
          PortfolioHeader.totalLockedMmOff, Dex.totalCapitalOff, Dex.vaultBalanceOff,
          UInt64.reduceToNat] at hx hw dp pv pd
        simp only [UInt64.toNat_add, UInt64.reduceToNat, pDat, dDat, vDat, tDat,
          spansDisjoint] at hx hw dp pv pd
        omega
  unfold FiveImGateWords
  rw [kept _ (Or.inl rfl), kept _ (Or.inr rfl), cap,
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h.capGe)]
  exact ⟨five, h.noOvTot⟩

/-- Open Core withdrawal with exact SPL debit/credit and the explicit vault 5×IM exit gate. -/
theorem core_withdraw_open5x_exists {s : SvmState} {input : Ptr}
    {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {start count : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg start count ix progId amount)
    (mkts : List AccountView)
    (fresh : OpenPortfolioFresh pfl.dataPtr progId start count s.slot mkts s)
    (room : StackRoom s 1024)
    (five : 5 * (s.readU64 (pfl.dataPtr + PflOff.totalIm)).toNat ≤
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat - amount.toNat +
        (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) :
    ∃ t, Core.VaultOps.handleWithdrawCollateral input s = .ok () t ∧
      splBalance t vaultPda = splBalance s vaultPda - amount ∧
      splBalance t destTok = splBalance s destTok + amount ∧
      FiveImGateWords t.readU64 pfl.dataPtr ∧
      (s.cpiBaselineMem.isSome = true → t.cpiBaselineMem = some t.mem) := by
  obtain ⟨t, run, cap, _, _, debit, credit, frame, base⟩ := core_withdraw_open_exists h mkts fresh room
  exact ⟨t, run, debit, credit, fiveImGateWords_of_core_op7_frame h cap frame five, base⟩


/-- Dispatch opcode 7 runs the same open-portfolio withdrawal and preserves the 5×IM gate. -/
theorem core_dispatch_withdraw_open5x_exists {s : SvmState} {input : Ptr}
    {n : UInt64} {acc0 dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {start count : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (parsed : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (op : s.readU8 ix.ptr = IxOp.withdrawCollateral)
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg start count ix progId amount)
    (mkts : List AccountView)
    (fresh : OpenPortfolioFresh pfl.dataPtr progId start count s.slot mkts s)
    (room : StackRoom s 1024)
    (five : 5 * (s.readU64 (pfl.dataPtr + PflOff.totalIm)).toNat ≤
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat - amount.toNat +
        (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) :
    ∃ t, Core.dispatch input s = .ok () t ∧
      splBalance t vaultPda = splBalance s vaultPda - amount ∧
      splBalance t destTok = splBalance s destTok + amount ∧
      FiveImGateWords t.readU64 pfl.dataPtr ∧
      (s.cpiBaselineMem.isSome = true → t.cpiBaselineMem = some t.mem) := by
  have len : 1 ≤ ix.len.toNat := by
    have := UInt64.le_iff_toNat_le.mp h.ixLen
    have nine : (9 : UInt64).toNat = 9 := rfl
    omega
  have route : TypedChainComposition.route IxOp.withdrawCollateral input =
      Core.VaultOps.handleWithdrawCollateral input := by
    unfold TypedChainComposition.route
    repeat (rw [ite_eq_right (by decide)])
    simp only [beq_self_eq_true, ↓reduceIte]
  rw [TypedChainComposition.dispatch_eq_route parsed len, op, route]
  exact core_withdraw_open5x_exists h mkts fresh room five

private theorem trail_byte_at : ∀ (n : Nat) (_hn : n ≤ 32) {m : Nat} {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64},
    m < n → memReadBytes m1 p1 n = memReadBytes m2 p2 n →
    m1 (p1 + UInt64.ofNat m) = m2 (p2 + UInt64.ofNat m)
  | 0, _, _, _, _, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, hn, 0, m1, m2, p1, p2, _, hEq => by
    simp only [memReadBytes, List.cons.injEq] at hEq
    have hp1 : p1 + UInt64.ofNat 0 = p1 := UInt64.add_zero p1
    have hp2 : p2 + UInt64.ofNat 0 = p2 := UInt64.add_zero p2
    rw [hp1, hp2]
    exact hEq.1
  | n + 1, hn, m + 1, m1, m2, p1, p2, hm, hEq => by
    simp only [memReadBytes, List.cons.injEq] at hEq
    have ih := trail_byte_at n (by omega) (m := m) (p1 := p1 + 1) (p2 := p2 + 1) (by omega) hEq.2
    have hStep : ∀ p : UInt64, p + 1 + UInt64.ofNat m = p + UInt64.ofNat (m + 1) := fun p => by
      rw [UInt64.add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      have hSz : UInt64.size = 2 ^ 64 := rfl
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hM : (UInt64.ofNat m).toNat = m := UInt64.toNat_ofNat_of_lt (by omega)
      have hM1 : (UInt64.ofNat (m + 1)).toNat = m + 1 := UInt64.toNat_ofNat_of_lt (by omega)
      rw [UInt64.toNat_add, h1, hM, hM1, Nat.mod_eq_of_lt (by omega)]
      exact Nat.add_comm 1 m
    rw [← hStep p1, ← hStep p2]
    exact ih

private theorem trail_diff_ok {n : Nat} {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation} {cs cs' : SvmState}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hLenI : inv.infos.length = n)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = List.map (cpiCalleeAccSpec u.mem inv) inv.infos)
    (hND : ∀ k : Fin n, ((cpiCalleeAccSpecs u.mem inv)[k.1]'(by
      rw [cpiCalleeAccSpecs_length hRes, hLenI]
      exact k.2)).isDup = false)
    (hInfoMax : ∀ info ∈ inv.infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hBs : cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem)
    (hUnch : ∀ k, k < n →
      cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset) =
        cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset)) :
    cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
      (pubkeyToBytes calleeId) cs.cpiBaselineSlots = true := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hBase := marshalCpiCalleeStateWith_baseline hM
  have hBaseSome : cs.cpiBaselineMem.isSome = true := by
    rw [hBase.1]
    rfl
  rw [hBs hBaseSome]
  refine cpiDirectDiffValid_refl cs'.mem (pubkeyToBytes calleeId) cs.cpiBaselineSlots fun sl hsl => by
    rw [hBase.2] at hsl
    unfold cpiBaselineSlotsOf at hsl
    rw [List.mem_filterMap] at hsl
    obtain ⟨⟨spec, k⟩, hkIn, hEqSl⟩ := hsl
    have hkLen : k < (cpiCalleeAccSpecs u.mem inv).length := by
      have := List.mem_zipIdx hkIn
      omega
    have hSpEq : spec = (cpiCalleeAccSpecs u.mem inv)[k]'hkLen := by
      have hTmp := (List.mem_zipIdx hkIn).2.2
      simp only [Nat.sub_zero] at hTmp
      exact hTmp
    have hSLen : (cpiCalleeAccSpecs u.mem inv).length = n := by
      rw [cpiCalleeAccSpecs_length hRes, hLenI]
    have hKn : k < n := by omega
    have hNotDup : spec.isDup = false := by
      rw [hSpEq]
      exact hND ⟨k, hKn⟩
    simp only [hNotDup, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEqSl
    rw [← hEqSl]
    dsimp only
    have hkI : k < inv.infos.length := by
        rw [hLenI]
        exact hKn
    have hVSp := hv.slotsValid k hkLen
    unfold ValidAccSlot at hVSp
    have hDk : ((cpiCalleeAccSpecs u.mem inv)[k]'hkLen).isDup = false := hND ⟨k, hKn⟩
    simp only [hDk, Bool.false_eq_true, ↓reduceIte] at hVSp
    have hSpecK : (cpiCalleeAccSpecs u.mem inv)[k]'hkLen =
        cpiCalleeAccSpec u.mem inv (inv.infos[k]'hkI) := by
      simp only [hSpecs, List.getElem_map]
    rw [hSpecK] at hVSp
    have hCsLen : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset) =
        (inv.infos[k]'hkI).dataLen :=
      hVSp.2.2.2.2.2.2.2.1
    have hCs'Len := hUnch k hKn
    have hLen80 : ABI.accDataLenOffset = 80 := rfl
    have hMaxLe := UInt64.le_iff_toNat_le.mp (hInfoMax _ (List.getElem_mem hkI))
    have hMaxNat : MAX_ACCOUNT_DATA_LEN.toNat = 10_485_760 := rfl
    have hMpiNat : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [memReadU64_eq_readU64 cs', ← hLen80, hCs'Len, hCsLen]
    omega

private theorem trail_unch_adapt {n : Nat} {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation} {cs cs' : SvmState}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hLenI : inv.infos.length = n)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = List.map (cpiCalleeAccSpec u.mem inv) inv.infos)
    (hND : ∀ k : Fin n, ((cpiCalleeAccSpecs u.mem inv)[k.1]'(by
      rw [cpiCalleeAccSpecs_length hRes, hLenI]
      exact k.2)).isDup = false)
    (hUnch : ∀ k, k < n →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k
      cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m))) :
    ∀ i (hi : i < inv.infos.length), cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i
      cs'.readU64 (slot + ABI.accLamportsOffset) = memReadU64 u.mem (inv.infos[i]'hi).lamportsPtr ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = (inv.infos[i]'hi).dataLen ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        u.mem ((inv.infos[i]'hi).ownerPtr + UInt64.ofNat m)) := by
  intro i hi _
  have hv := marshalCpiCalleeState_valid_input hM
  have hSLen : (cpiCalleeAccSpecs u.mem inv).length = n := by
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hiS : i < (cpiCalleeAccSpecs u.mem inv).length := by
      rw [hSLen, ← hLenI]
      exact hi
  obtain ⟨u1, u2, u3⟩ := hUnch i (by
      rw [← hLenI]
      exact hi)
  have hVSp := hv.slotsValid i hiS
  unfold ValidAccSlot at hVSp
  have hDk : ((cpiCalleeAccSpecs u.mem inv)[i]'hiS).isDup = false :=
    hND ⟨i, by
        rw [← hLenI]
        exact hi⟩
  simp only [hDk, Bool.false_eq_true, ↓reduceIte] at hVSp
  have hSpecI : (cpiCalleeAccSpecs u.mem inv)[i]'hiS = cpiCalleeAccSpec u.mem inv (inv.infos[i]'hi) := by
    simp only [hSpecs, List.getElem_map]
  rw [hSpecI] at hVSp
  have hCsLam : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i + ABI.accLamportsOffset) =
      memReadU64 u.mem (inv.infos[i]'hi).lamportsPtr :=
    hVSp.2.2.2.2.2.2.1
  have hCsLen : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i + ABI.accDataLenOffset) =
      (inv.infos[i]'hi).dataLen :=
    hVSp.2.2.2.2.2.2.2.1
  have hCsOwn : ∀ m : Nat, m < 32 →
      cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i + ABI.accOwnerOffset + UInt64.ofNat m) =
      u.mem ((inv.infos[i]'hi).ownerPtr + UInt64.ofNat m) := fun m hm => by
    have hOwEq : memReadPubkey u.mem (inv.infos[i]'hi).ownerPtr =
        accOwner cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i) :=
      hVSp.2.2.2.2.2.1.symm
    unfold accOwner AccountView.ownerPtr at hOwEq
    have hOwBytes : memReadBytes u.mem (inv.infos[i]'hi).ownerPtr 32 =
        memReadBytes cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i + ABI.accOwnerOffset) 32 := by
      rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem,
        memReadPubkey_eq_readPubkey cs]
      exact congrArg pubkeyToBytes hOwEq
    exact (trail_byte_at 32 (by decide) hm hOwBytes).symm
  exact ⟨u1.trans hCsLam, u2.trans hCsLen, fun m hm => (u3 m hm).trans (hCsOwn m hm)⟩

private theorem trail_totalAccsBytes_map_le {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (infos : List CpiAccountInfo)
    (hLenMax : ∀ info ∈ infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) :
    totalAccsBytes (infos.map (cpiCalleeAccSpec mem inv)) ≤ infos.length * 10_496_104 ∧
    ∀ info ∈ infos, info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  induction infos with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons a rest ih =>
    have ha : a.dataLen ≤ MAX_ACCOUNT_DATA_LEN := hLenMax a List.mem_cons_self
    have hMax : MAX_ACCOUNT_DATA_LEN.toNat = 10_485_760 := rfl
    have hRound : ABI.accStrideRoundAdd.toNat = 10343 := by decide
    have hDsz : a.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
      have := UInt64.le_iff_toNat_le.mp ha
      omega
    have hStr := accStride_bounds a.dataLen hDsz
    have hRec := ih fun x hx => hLenMax x (List.mem_cons_of_mem a hx)
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [List.map_cons, List.length_cons, Nat.succ_mul]
      have hCons : totalAccsBytes (cpiCalleeAccSpec mem inv a :: rest.map (cpiCalleeAccSpec mem inv)) =
          (cpiCalleeAccSpec mem inv a).stride.toNat + totalAccsBytes (rest.map (cpiCalleeAccSpec mem inv)) := by
        simp only [totalAccsBytes, List.length_cons]
        rfl
      rw [hCons]
      have hStrEq : (cpiCalleeAccSpec mem inv a).stride = (a.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := rfl
      rw [hStrEq]
      have := UInt64.le_iff_toNat_le.mp ha
      omega
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact hDsz
      · exact hRec.2 x htl

private theorem trail_expectedInfo_key_eq {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {a : AccountView} (wa : AccWindow a) (p : Ptr) :
    cpiInfoKey u.mem (expectedCpiInfo s p a) = accKey s a := by
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hw := wa.1
  have hnw := wa.2
  have hk : (a + ABI.accKeyOffset).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by omega)
  unfold cpiInfoKey expectedCpiInfo
  dsimp only
  unfold AccountView.keyPtr
  rw [memReadPubkey_eq_readPubkey u]
  exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
    unfold inSpan at hx
    exact wire.above x (by omega)

private theorem trail_expectedMeta_key_eq {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {a : AccountView} (wa : AccWindow a) (w sg : UInt8) :
    cpiMetaKey u.mem (expectedCpiMeta a w sg) = accKey s a := by
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hw := wa.1
  have hnw := wa.2
  have hk : (a + ABI.accKeyOffset).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by omega)
  unfold cpiMetaKey expectedCpiMeta
  dsimp only
  unfold AccountView.keyPtr
  rw [memReadPubkey_eq_readPubkey u]
  exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
    unfold inSpan at hx
    exact wire.above x (by omega)

/-- Positional CPI resolution for arbitrary account lists whose metas and infos have the same order. -/
theorem trail_resolve_positional {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wins : ∀ a ∈ views, AccWindow a)
    (order : entries.map (·.1) = views) (unique : (views.map (accKey s)).Nodup) :
    let inv := call.inv u
    resolveCpiInfos u.mem inv = some inv.infos ∧
    cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) ∧
    (inv.infos.map (cpiInfoKey u.mem)).Nodup ∧ inv.infos.length = views.length := by
  intro inv
  have infoKeys : ∀ (vs : List AccountView) (p : Ptr), (∀ a ∈ vs, AccWindow a) →
      (expectedCpiInfosList s p vs).map (cpiInfoKey u.mem) = vs.map (accKey s) := by
    intro vs
    induction vs with
    | nil =>
      intro _ _
      rfl
    | cons a rest ih =>
      intro p windows
      simp only [expectedCpiInfosList, List.map_cons]
      rw [trail_expectedInfo_key_eq wire hi (windows a (by simp)),
        ih (p + 56) (fun a ha => windows a (List.mem_cons_of_mem _ ha))]
  have metaKeys : ∀ es : List MetaEntry, (∀ e ∈ es, AccWindow e.1) →
      (expectedCpiMetasList es).map (cpiMetaKey u.mem) = (es.map (·.1)).map (accKey s) := by
    intro es
    induction es with
    | nil =>
      intro _
      rfl
    | cons e rest ih =>
      intro windows
      rcases e with ⟨a, w, sg⟩
      simp only [expectedCpiMetasList, List.map_cons]
      rw [trail_expectedMeta_key_eq wire hi (windows (a, w, sg) (by simp)),
        ih (fun e he => windows e (List.mem_cons_of_mem _ he))]
  have mapI : inv.infos.map (cpiInfoKey u.mem) = views.map (accKey s) := by
    rw [wire.infos]
    exact infoKeys views call.infosPtr wins
  have nd : (inv.infos.map (cpiInfoKey u.mem)).Nodup := mapI ▸ unique
  have mapM : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey u.mem) =
      inv.infos.map (cpiInfoKey u.mem) := by
    rw [wire.metas, mapI, metaKeys entries (by
      intro e he
      apply wins e.1
      rw [← order]
      exact List.mem_map_of_mem he), order]
  have resolve : resolveCpiInfos u.mem inv = some inv.infos := by
    unfold resolveCpiInfos
    rw [mapM]
    exact cpi_resolveKeys_positional_of_nodup (cpiInfoKey u.mem) inv.infos nd
  have specs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
    unfold cpiCalleeAccSpecs
    rw [resolve]
    exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos nd
  refine ⟨resolve, specs, nd, ?_⟩
  have len := congrArg List.length mapI
  simpa only [List.length_map] using len

/-- The actual serialized account at index `k` of an arbitrary resolved CPI. -/
abbrev calleeView (u : SvmState) (inv : CpiInvocation) (k : Nat) : AccountView :=
  accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k

abbrev calleeIx (u : SvmState) (inv : CpiInvocation) : LeanSVM.ByteSlice :=
  ⟨afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8, inv.dataLen⟩

abbrev calleeProgram (u : SvmState) (inv : CpiInvocation) : Ptr :=
  (calleeIx u inv).ptr + inv.dataLen

abbrev calleeMarkets (u : SvmState) (inv : CpiInvocation) : List AccountView :=
  (List.range (inv.infos.length - 7)).map (fun k => calleeView u inv (7 + k))

abbrev coreOp7Writes (u : SvmState) (inv : CpiInvocation) (x : Ptr) : Prop :=
  inSpan ((calleeView u inv 1).dataPtr + PflOff.capital) 8 x ∨
    inSpan ((calleeView u inv 0).dataPtr + DexOff.totalCapital) 8 x ∨
    inSpan ((calleeView u inv 0).dataPtr + DexOff.vaultBalance) 8 x ∨
    transferBalanceWrites (calleeView u inv 5) (calleeView u inv 3) x

/-- Read-level transport geometry for a resolved `7 + k` invocation. No callee execution is assumed. -/
structure TrailCpiTransport (u : SvmState) (inv : CpiInvocation) (views : List AccountView)
    (program : Pubkey) : Prop where
  target : isProgInv program u.mem inv
  resolve : resolveCpiInfos u.mem inv = some inv.infos
  unique : (inv.infos.map (cpiInfoKey u.mem)).Nodup
  count : inv.infos.length ≤ 15
  ixLen : inv.dataLen = 9
  lengthEq : inv.infos.length = views.length
  shape : ∀ i (hi : i < inv.infos.length), InfoSlotShape (inv.infos[i]'hi) (views[i]'(by omega))
  disjoint : ∀ i j (hi : i < inv.infos.length) (hj : j < inv.infos.length), i ≠ j →
    ((views[i]'(by omega)).toNat + 88 + (inv.infos[i]'hi).dataLen.toNat ≤ (views[j]'(by omega)).toNat ∨
      (views[j]'(by omega)).toNat + 88 + (inv.infos[j]'hj).dataLen.toNat ≤ (views[i]'(by omega)).toNat) ∧
    ((inv.infos[i]'hi).infoPtr.toNat + 24 ≤ (inv.infos[j]'hj).infoPtr.toNat ∨
      (inv.infos[j]'hj).infoPtr.toNat + 24 ≤ (inv.infos[i]'hi).infoPtr.toNat)
  originalLength : ∀ i (hi : i < inv.infos.length),
    (inv.infos[i]'hi).dataLen = memReadU64 u.mem ((inv.infos[i]'hi).lamportsPtr + 8) ∧
    (inv.infos[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN

private theorem TrailCpiTransport.specs {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (h : TrailCpiTransport u inv views program) :
    cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
  unfold cpiCalleeAccSpecs
  rw [h.resolve]
  exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos h.unique

private theorem TrailCpiTransport.nondup {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (h : TrailCpiTransport u inv views program)
    (i : Fin inv.infos.length) :
    ((cpiCalleeAccSpecs u.mem inv)[i.val]'(by
      rw [cpiCalleeAccSpecs_length h.resolve]
      exact i.isLt)).isDup = false := by
  simp only [h.specs, List.getElem_map]
  rfl

/-- Marshaling existence for every resolved `7 + k` account invocation with `k ≤ 8`. -/
theorem TrailCpiTransport.marshal_exists {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (h : TrailCpiTransport u inv views program) :
    ∃ cs, marshalCpiCalleeState program u.mem inv = some cs := by
  have maxLen : ∀ info ∈ inv.infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hmem
    obtain ⟨i, hlt, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact (h.originalLength i hlt).2
  obtain ⟨total, small⟩ := trail_totalAccsBytes_map_le (mem := u.mem) (inv := inv) inv.infos maxLen
  have bounds : CpiCalleeMarshalBounds u.mem inv := by
    unfold CpiCalleeMarshalBounds
    rw [h.resolve, h.specs]
    refine ⟨by
      have := h.count
      omega, small, ?_⟩
    have base : ACC_MEM_LO.toNat = 17179869184 := rfl
    have count := h.count
    rw [h.ixLen]
    change ACC_MEM_LO.toNat + 8 + totalAccsBytes (inv.infos.map (cpiCalleeAccSpec u.mem inv)) +
      8 + 9 + 32 < 2 ^ 64
    omega
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith
  rw [(cpiCalleeMarshalBoundsBool_eq_true_iff u.mem inv).mpr bounds]
  exact ⟨_, rfl⟩

/-- Callee read facts required by the compiled open Op 7 theorem, plus header separation. -/
structure OpenOp7CalleeFacts (u : SvmState) (inv : CpiInvocation) (amount : UInt64)
    (cs : SvmState) : Prop where
  collateral : CoreCollateralHyps cs ACC_MEM_LO
    (calleeView u inv 0) (calleeView u inv 1) (calleeView u inv 2) (calleeView u inv 3)
    (calleeView u inv 4) (calleeView u inv 5) (calleeView u inv 6)
    (calleeView u inv 7) (UInt64.ofNat (inv.infos.length - 7)) (calleeIx u inv) (calleeProgram u inv) amount
  parsed : Input.parseIxOnly ACC_MEM_LO cs =
    .ok (UInt64.ofNat inv.infos.length, calleeView u inv 0, calleeIx u inv, calleeProgram u inv) cs
  opcode : cs.readU8 (calleeIx u inv).ptr = IxOp.withdrawCollateral
  fresh : OpenPortfolioFresh (calleeView u inv 1).dataPtr (calleeProgram u inv) (calleeView u inv 7)
    (UInt64.ofNat (inv.infos.length - 7)) cs.slot (calleeMarkets u inv) cs
  room : StackRoom cs 1024
  five : 5 * (cs.readU64 ((calleeView u inv 1).dataPtr + PflOff.totalIm)).toNat ≤
    (cs.readU64 ((calleeView u inv 1).dataPtr + PflOff.capital)).toNat - amount.toNat +
      (cs.readU64 ((calleeView u inv 1).dataPtr + PflOff.totalLockedMm)).toNat
  headerMem : ∀ i, i < inv.infos.length → inAccMem (calleeView u inv i) 88
  headerClear : ∀ i, i < inv.infos.length → Avoids (calleeView u inv i) 88 (coreOp7Writes u inv)

/-- Execute real Core dispatch and validate its complete Agave proposal for all trailing accounts. -/
theorem linked_core_op7_trail_exists {u cs : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} {amount : UInt64} (fallback : VerifyCpiHandler)
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some cs)
    (facts : OpenOp7CalleeFacts u inv amount cs)
    (priv : cpiPrivilegesValid u.mem inv = true) :
    ∃ t, Core.dispatch ACC_MEM_LO cs = .ok () t ∧
      calleeLinkedProgramCpiHandler program Core.dispatch fallback u.mem inv =
        (0, commitCpiCalleeWritable u.mem inv t) ∧
      cpiDataLensValid u.mem (commitCpiCalleeWritable u.mem inv t) inv inv.infos = true ∧
      cpiCommittedWritebackOk u.mem (commitCpiCalleeWritable u.mem inv t) inv = true ∧
      cpiTotalDataIncrease u.mem (commitCpiCalleeWritable u.mem inv t) inv inv.infos = 0 ∧
      splBalance t (calleeView u inv 5) = splBalance cs (calleeView u inv 5) - amount ∧
      splBalance t (calleeView u inv 3) = splBalance cs (calleeView u inv 3) + amount ∧
      FiveImGateWords t.readU64 (calleeView u inv 1).dataPtr := by
  obtain ⟨t, run, cap, _, _, debit, credit, frame, base⟩ :=
    core_withdraw_open_exists facts.collateral (calleeMarkets u inv) facts.fresh facts.room
  have gate := fiveImGateWords_of_core_op7_frame facts.collateral cap frame facts.five
  have dispatch : Core.dispatch ACC_MEM_LO cs = .ok () t := by
    have len : 1 ≤ (calleeIx u inv).len.toNat := by
      change 1 ≤ inv.dataLen.toNat
      rw [geom.ixLen]
      decide
    have route : TypedChainComposition.route IxOp.withdrawCollateral ACC_MEM_LO =
        Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO := by
      unfold TypedChainComposition.route
      repeat (rw [ite_eq_right (by decide)])
      simp only [beq_self_eq_true, ↓reduceIte]
    rw [TypedChainComposition.dispatch_eq_route facts.parsed len, facts.opcode, route]
    exact run
  have headers : ∀ i, i < inv.infos.length →
      let slot := calleeView u inv i
      t.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      t.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      ∀ k : Nat, k < 32 → t.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) := by
    intro i hi
    have hm := facts.headerMem i hi
    have clear := facts.headerClear i hi
    have hdr := HdrEq.of_avoids frame hm clear
    refine ⟨hdr.lamports, hdr.dataLen, ?_⟩
    intro k hk
    have bytes : memReadBytes t.mem (calleeView u inv i + ABI.accOwnerOffset) 32 =
        memReadBytes cs.mem (calleeView u inv i + ABI.accOwnerOffset) 32 := by
      rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem,
        memReadPubkey_eq_readPubkey t, memReadPubkey_eq_readPubkey cs]
      exact congrArg pubkeyToBytes hdr.owner
    exact trail_byte_at 32 (by decide) hk bytes
  have maxLen : ∀ info ∈ inv.infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hmem
    obtain ⟨i, hlt, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact (geom.originalLength i hlt).2
  have diff := trail_diff_ok marshal geom.resolve rfl geom.specs geom.nondup maxLen base
    (fun i hi => (headers i hi).2.1)
  have linked := calleeLinkedCpiHandler_callee_succeeds program (calleeEntryOfProgram Core.dispatch)
    fallback u.mem inv cs t geom.target priv marshal
      ((calleeEntryOfProgram_ok0_iff Core.dispatch cs t).mpr dispatch) diff
  have unchanged := trail_unch_adapt marshal geom.resolve rfl geom.specs geom.nondup headers
  obtain ⟨lens, wb, increase⟩ := agave_commit_checks_ok marshal geom.resolve rfl geom.lengthEq geom.unique
    geom.shape geom.disjoint geom.originalLength unchanged
  exact ⟨t, dispatch, linked, lens, wb, increase, debit, credit, gate⟩

/-- Propagate the transaction Clock slot into the exact compiled Core dispatcher. -/
def coreDispatchAtSlot (slot : UInt64) : SvmProgram :=
  fun input s => Core.dispatch input { s with slot := slot }

/-- Execute real Core dispatch and validate its complete Agave proposal for all trailing accounts. -/
theorem linked_core_op7_trail_exists_at_slot {u raw : SvmState} {slot : UInt64} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} {amount : UInt64} (fallback : VerifyCpiHandler)
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (facts : OpenOp7CalleeFacts u inv amount { raw with slot := slot })
    (priv : cpiPrivilegesValid u.mem inv = true) :
    ∃ t, Core.dispatch ACC_MEM_LO { raw with slot := slot } = .ok () t ∧
      calleeLinkedProgramCpiHandler program (coreDispatchAtSlot slot) fallback u.mem inv =
        (0, commitCpiCalleeWritable u.mem inv t) ∧
      cpiDataLensValid u.mem (commitCpiCalleeWritable u.mem inv t) inv inv.infos = true ∧
      cpiCommittedWritebackOk u.mem (commitCpiCalleeWritable u.mem inv t) inv = true ∧
      cpiTotalDataIncrease u.mem (commitCpiCalleeWritable u.mem inv t) inv inv.infos = 0 ∧
      splBalance t (calleeView u inv 5) = splBalance raw (calleeView u inv 5) - amount ∧
      splBalance t (calleeView u inv 3) = splBalance raw (calleeView u inv 3) + amount ∧
      FiveImGateWords t.readU64 (calleeView u inv 1).dataPtr := by
  let cs := { raw with slot := slot }
  obtain ⟨t, run, cap, _, _, debit, credit, frame, base⟩ :=
    core_withdraw_open_exists facts.collateral (calleeMarkets u inv) facts.fresh facts.room
  have gate := fiveImGateWords_of_core_op7_frame facts.collateral cap frame facts.five
  have dispatch : Core.dispatch ACC_MEM_LO cs = .ok () t := by
    have len : 1 ≤ (calleeIx u inv).len.toNat := by
      change 1 ≤ inv.dataLen.toNat
      rw [geom.ixLen]
      decide
    have route : TypedChainComposition.route IxOp.withdrawCollateral ACC_MEM_LO =
        Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO := by
      unfold TypedChainComposition.route
      repeat (rw [ite_eq_right (by decide)])
      simp only [beq_self_eq_true, ↓reduceIte]
    rw [TypedChainComposition.dispatch_eq_route facts.parsed len, facts.opcode, route]
    exact run
  have headers : ∀ i, i < inv.infos.length →
      let slot := calleeView u inv i
      t.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      t.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      ∀ k : Nat, k < 32 → t.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) := by
    intro i hi
    have hm := facts.headerMem i hi
    have clear := facts.headerClear i hi
    have hdr := HdrEq.of_avoids frame hm clear
    refine ⟨hdr.lamports, hdr.dataLen, ?_⟩
    intro k hk
    have bytes : memReadBytes t.mem (calleeView u inv i + ABI.accOwnerOffset) 32 =
        memReadBytes cs.mem (calleeView u inv i + ABI.accOwnerOffset) 32 := by
      rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem,
        memReadPubkey_eq_readPubkey t, memReadPubkey_eq_readPubkey cs]
      exact congrArg pubkeyToBytes hdr.owner
    exact trail_byte_at 32 (by decide) hk bytes
  have maxLen : ∀ info ∈ inv.infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hmem
    obtain ⟨i, hlt, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact (geom.originalLength i hlt).2
  have diff := trail_diff_ok marshal geom.resolve rfl geom.specs geom.nondup maxLen base
    (fun i hi => (headers i hi).2.1)
  have linked := calleeLinkedCpiHandler_callee_succeeds program (calleeEntryOfProgram (coreDispatchAtSlot slot))
    fallback u.mem inv raw t geom.target priv marshal
      ((calleeEntryOfProgram_ok0_iff (coreDispatchAtSlot slot) raw t).mpr dispatch) diff
  have unchanged := trail_unch_adapt marshal geom.resolve rfl geom.specs geom.nondup headers
  obtain ⟨lens, wb, increase⟩ := agave_commit_checks_ok marshal geom.resolve rfl geom.lengthEq geom.unique
    geom.shape geom.disjoint geom.originalLength unchanged
  exact ⟨t, dispatch, linked, lens, wb, increase, debit, credit, gate⟩

/-- Read back any writable data word, independently of the number of trailing markets. -/
theorem TrailCpiTransport.committed_word {u cs t : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (h : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some cs)
    (i : Nat) (hi : i < inv.infos.length) (writable : cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true)
    (off : UInt64) (fit : off.toNat + 8 ≤ (inv.infos[i]'hi).dataLen.toNat) :
    memReadU64 (commitCpiCalleeWritable u.mem inv t) ((views[i]'(by
      rw [← h.lengthEq]
      exact hi)).dataPtr + off) =
      t.readU64 ((calleeView u inv i).dataPtr + off) := by
  have rb := (commitCpiCalleeWritable_slot_readback (cs' := t) marshal h.resolve h.lengthEq h.unique
    h.shape h.disjoint hi writable).2.2.2.2
  apply memReadU64_eq_of_8bytes_ptrs
  intro j hj
  have add (p : UInt64) : p + off + UInt64.ofNat j = p + UInt64.ofNat (off.toNat + j) := by
    rw [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
  rw [add, add, ← (h.shape i hi).dataEq]
  exact rb (off.toNat + j) (by omega)

/-- Initial callee data words are the exact words supplied to the marshaler. -/
theorem TrailCpiTransport.initial_word {u cs : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (h : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some cs)
    (i : Nat) (hi : i < inv.infos.length) (off : UInt64)
    (fit : off.toNat + 8 ≤ (inv.infos[i]'hi).dataLen.toNat) :
    cs.readU64 ((calleeView u inv i).dataPtr + off) =
      memReadU64 u.mem ((views[i]'(by
      rw [← h.lengthEq]
      exact hi)).dataPtr + off) := by
  have sh := h.shape i hi
  have dp : (views[i]'(by
      rw [← h.lengthEq]
      exact hi)).dataPtr.toNat = (views[i]'(by
      rw [← h.lengthEq]
      exact hi)).toNat + 88 :=
    dataPtr_toNat_of_lt (by
      have := sh.accNW
      omega)
  have nw : (inv.infos[i]'hi).dataPtr.toNat + off.toNat + 8 ≤ 2 ^ 64 := by
    rw [sh.dataEq, dp]
    have := sh.accNW
    omega
  have rd := marshalCpiCalleeState_data_u64 marshal h.resolve hi (h.nondup ⟨i, hi⟩) fit nw
  simpa only [UInt64.ofNat_toNat, sh.dataEq] using rd

/-- Data lengths and writable metas needed for the three payment/gate accounts. -/
structure TrailPaymentAccess (u : SvmState) (inv : CpiInvocation) : Prop where
  seven : 7 ≤ inv.infos.length
  writable : ∀ i (hi : i < inv.infos.length), i = 1 ∨ i = 3 ∨ i = 5 →
    cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true
  portfolio : PflOff.size.toNat ≤ (inv.infos[1]'(by omega)).dataLen.toNat
  destination : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (inv.infos[3]'(by omega)).dataLen.toNat
  vault : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (inv.infos[5]'(by omega)).dataLen.toNat

/-- Discharge the explicit 5×IM payment contract using marshaled Core read facts.
    The bridge executes Core and validates the proposal rather than assuming a successful payment. -/
theorem core_op7_trail_payment5x {s : SvmState} {a : Accs} {mkts : List AccountView} {amount : UInt64}
    (fallback : VerifyCpiHandler)
    (handler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (transport : ∀ u, u.txDataAllocated = s.txDataAllocated →
      CpiInvokeSpec s u (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
        a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
        (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
        (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).views →
      let inv := (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
      memReadBytes u.mem inv.dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount →
      cpiPrivilegesValid u.mem inv = true →
      TrailCpiTransport u inv (vtViewsTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts) (accKey s a.percProg) ∧ TrailPaymentAccess u inv ∧
      ∀ cs, marshalCpiCalleeState (accKey s a.percProg) u.mem inv = some cs →
        OpenOp7CalleeFacts u inv amount { cs with slot := s.slot }) :
    CoreVaultWithdrawTrailPaymentContract5x s a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts amount := by
  intro u tx wire bytes priv
  obtain ⟨geom, access, reads⟩ := transport u tx wire bytes priv
  obtain ⟨cs, marshal⟩ := geom.marshal_exists
  have facts := reads cs marshal
  obtain ⟨t, _, linked, lens, wb, increase, debit, credit, gate⟩ :=
    linked_core_op7_trail_exists_at_slot fallback geom marshal facts priv
  have one : 1 < ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts).call.inv u).infos.length := by
    have := access.seven
    omega
  have three : 3 < ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts).call.inv u).infos.length := by
    have := access.seven
    omega
  have five : 5 < ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts).call.inv u).infos.length := by
    have := access.seven
    omega
  have rd3 := geom.initial_word marshal 3 three SPL_TOKEN_AMOUNT_OFF access.destination
  have rd5 := geom.initial_word marshal 5 five SPL_TOKEN_AMOUNT_OFF access.vault
  have rb3 := geom.committed_word (t := t) marshal 3 three
    (access.writable 3 three (Or.inr (Or.inl rfl))) SPL_TOKEN_AMOUNT_OFF access.destination
  have rb5 := geom.committed_word (t := t) marshal 5 five
    (access.writable 5 five (Or.inr (Or.inr rfl))) SPL_TOKEN_AMOUNT_OFF access.vault
  have rb1 (off : UInt64) (fit : off.toNat + 8 ≤ PflOff.size.toNat) :=
    geom.committed_word (t := t) marshal 1 one (access.writable 1 one (Or.inl rfl)) off
      (Nat.le_trans fit access.portfolio)
  have rIm := rb1 PflOff.totalIm (by decide)
  have rCap := rb1 PflOff.capital (by decide)
  have rLocked := rb1 PflOff.totalLockedMm (by decide)
  simp only [vtViewsTrail, List.cons_append, List.nil_append, List.getElem_cons_zero,
    List.getElem_cons_succ] at rd3 rd5 rb3 rb5 rIm rCap rLocked
  refine ⟨commitCpiCalleeWritable u.mem _ t, lens, ?_, fun _ => wb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [handler]
    exact linked
  · rw [increase, UInt64.add_zero]
    exact UInt64.le_refl _
  · rw [increase, UInt64.add_zero]
    exact budget
  · rw [rb3]
    exact credit.trans (congrArg (· + amount) rd3)
  · rw [rb5]
    exact debit.trans (congrArg (· - amount) rd5)
  · rw [← rd3]
    exact facts.collateral.spl.credit
  · rw [← rd5]
    exact facts.collateral.spl.debit
  · unfold FiveImGateWords at gate ⊢
    rw [rIm, rCap, rLocked]
    exact gate

/-- Caller read obligations for the real linked Core program. These contain no payment or Core execution premise. -/
def CoreOp7TrailReadFacts (s : SvmState) (a : Accs) (mkts : List AccountView) (amount : UInt64) : Prop :=
  ∃ fallback : VerifyCpiHandler,
    s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback ∧
    s.txDataAllocated ≤ MAX_TX_DATA_ALLOC ∧
    (∀ u, u.txDataAllocated = s.txDataAllocated →
      CpiInvokeSpec s u (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
        a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
        (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
        (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).views →
      let inv := (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
      memReadBytes u.mem inv.dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount →
      cpiPrivilegesValid u.mem inv = true →
      TrailCpiTransport u inv (vtViewsTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts) (accKey s a.percProg) ∧ TrailPaymentAccess u inv ∧
      ∀ cs, marshalCpiCalleeState (accKey s a.percProg) u.mem inv = some cs →
        OpenOp7CalleeFacts u inv amount { cs with slot := s.slot })

/-- The read obligations must survive the vault prefix and its stack allocation. -/
def StableCoreOp7TrailReadFacts (s : SvmState) (a : Accs) (mkts : List AccountView)
    (amount : UInt64) : Prop :=
  ∀ P, MemStackOr s P (Wall a) → Plain s P → StackStep s P 592 → CoreOp7TrailReadFacts P a mkts amount

/-- Derive the caller-stable explicit 5×IM contract from real Core Op 7 read obligations. -/
theorem payContractTrail5x_of_core_op7 {s : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (h : StableCoreOp7TrailReadFacts s a mkts amount) :
    PayContractTrail5x a mkts amount s := by
  intro P frame plain stack
  obtain ⟨fallback, handler, budget, transport⟩ := h P frame plain stack
  exact core_op7_trail_payment5x fallback handler budget transport

/-- Derive the ordinary payment contract from the same compiled Core execution. -/
theorem payContractTrail_of_core_op7 {s : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (h : StableCoreOp7TrailReadFacts s a mkts amount) :
    PayContractTrail a mkts amount s :=
  (payContractTrail5x_of_core_op7 h).toPayContractTrail

open Percolator.PercolatorVault

theorem handleWithdrawVault_delayed_of_core_op7 {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hDelay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (core : 0 < (payoutOfFull a ix s).toNat →
      StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s)) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) ∧
      payoutOfFull a ix s =
        (let live := payoutOf a ix s
         let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
         if live ≤ capLim then live else capLim) ∧
      (s.readU64 (ix.ptr + 1) = s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
        payoutOfFull a ix s =
          (let live := payoutOf a ix s
           let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
           if live ≤ exitCap then live else exitCap) ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) := by
  exact handleWithdrawVault_delayed_exists input a mkts ix progId s hDelay hPendPos hBurnLe hMatured
    safe hdr room align layT nh fh h BH PH (fun hp => payContractTrail_of_core_op7 (core hp))

theorem handleWithdrawVault_open_lp_of_core_op7 {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (core : 0 < (payoutOfFull a ix s).toNat →
      StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s)) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧ 1 ≤ mkts.length ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) := by
  exact handleWithdrawVault_open_lp_exists input a mkts ix progId s hOpen safe hdr room align layT
    nh fh h qh BH PH (fun hp => payContractTrail5x_of_core_op7 (core hp))

theorem vault_delayed_request_and_withdraw_of_core_op7 {nAccounts : UInt64}
    (inputR inputW : Ptr) (r : ReqAccs) (a : Accs) (mktsR mktsW : List AccountView)
    (ixR ixW : LeanSVM.ByteSlice) (progIdR progIdW : Ptr) (s0 s1' : SvmState)
    (hDelay : s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdrR : ReqHdr (11 - 6 + UInt64.ofNat mktsR.length) inputR r ixR progIdR s0)
    (roomR : StackRoom s0 400) (alignR : s0.stackSp.toNat % 8 = 0)
    (layR : ReqLay r ixR mktsR) (rh : ReqHyp r ixR s0)
    (fhR : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mktsR s0.slot 2 s0)
    (hMatured : s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) ≤ s1'.slot)
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (hSync : ∀ s1, handleRequestWithdrawVault inputR s0 = .ok () s1 → ReqPost r ixR s0 s1 →
      CrossTxAccountSync r a s1 s1')
    (safe : WithdrawSafety a mktsW nAccounts s1')
    (hdrW : HdrN nAccounts inputW a ixW progIdW s1')
    (roomW : StackRoom s1' 2000) (alignW : s1'.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ixW mktsW) (nhW : NavHyp a ixW s1'.slot s1')
    (fhW : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mktsW s1'.slot 0 s1')
    (hB1W : B1HypFull a ixW s1') (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ixW s1').toNat → PayHypsTrail a mktsW s1')
    (core : 0 < (payoutOfFull a ixW s1').toNat →
      StableCoreOp7TrailReadFacts s1' a mktsW (payoutOfFull a ixW s1')) :
    ∃ s1 v,
      handleRequestWithdrawVault inputR s0 = .ok () s1 ∧
      ReqPost r ixR s0 s1 ∧
      CrossTxAccountSync r a s1 s1' ∧
      handleWithdrawVault inputW s1' = .ok () v ∧
      WithdrawPostFull a ixW s1' v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s1' (WViews a mktsW) x) ∧
      payoutOfFull a ixW s1' =
        (let reqShares := s0.readU64 (ixR.ptr + 1)
         let capAtReq := UInt64.ofNat (floorMulDiv reqShares.toNat
           (s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) +
             s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm)).toNat
           (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat)
         let live := payoutOf a ixW s1'
         let capLim := UInt64.ofNat (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat capAtReq.toNat reqShares.toNat)
         if live ≤ capLim then live else capLim) ∧
      (s1'.readU64 (ixW.ptr + 1) = s0.readU64 (ixR.ptr + 1) →
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0 ∧
        v.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
          s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares)) := by
  exact vault_delayed_request_and_withdraw_succeeds inputR inputW r a mktsR mktsW ixR ixW progIdR progIdW
    s0 s1' hDelay hdrR roomR alignR layR rh fhR hMatured hBurnLeReq hSync safe hdrW roomW alignW layT nhW
    fhW hB1W BH PH (fun hp => payContractTrail_of_core_op7 (core hp))

private theorem vault_bind_run {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (run : m s = .ok a t) : (m >>= f) s = f a t := by
  change SolanaM.bind m f s = f a t
  unfold SolanaM.bind
  rw [run]

/-- Lift a successful withdrawal handler to the production opcode-3 dispatcher. -/
theorem vault_dispatch_op3_of_handle {n : UInt64} {input : Ptr} {a : Accs}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s t : SvmState}
    (hdr : HdrN n input a ix progId s) (opcode : s.readU8 ix.ptr = 3)
    (run : PercolatorVault.handleWithdrawVault input s = .ok () t) :
    PercolatorVault.dispatch input s = .ok () t := by
  have len9 : ix.len ≥ 9 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hdr.g0).2
  have len1 : ix.len ≥ 1 := UInt64.le_trans (by decide) len9
  unfold PercolatorVault.dispatch
  rw [vault_bind_run hdr.hp]
  refine bind_step (guard (decide_eq_true len1)) ?_
  refine bind_step ((loadU8_ok_iff ix.ptr 0 3 s s).mpr ⟨?_, rfl⟩) ?_
  · simpa only [UInt64.add_zero] using opcode.symm
  · exact run

theorem vault_withdraw_delayed_of_core_op7 {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hDelay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (core : 0 < (payoutOfFull a ix s).toNat →
      StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s))
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) ∧
      payoutOfFull a ix s =
        (let live := payoutOf a ix s
         let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
         if live ≤ capLim then live else capLim) ∧
      (s.readU64 (ix.ptr + 1) = s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
        payoutOfFull a ix s =
          (let live := payoutOf a ix s
           let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
           if live ≤ exitCap then live else exitCap) ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) := by
  obtain ⟨v, run, post⟩ := handleWithdrawVault_delayed_of_core_op7 input a mkts ix progId s hDelay hPendPos
    hBurnLe hMatured safe hdr room align layT nh fh h BH PH core
  exact ⟨v, vault_dispatch_op3_of_handle hdr opcode run, post⟩

theorem vault_withdraw_open_lp_of_core_op7 {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (core : 0 < (payoutOfFull a ix s).toNat →
      StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s))
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧ 1 ≤ mkts.length ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) := by
  obtain ⟨v, run, post⟩ := handleWithdrawVault_open_lp_of_core_op7 input a mkts ix progId s hOpen safe hdr
    room align layT nh fh h qh BH PH core
  exact ⟨v, vault_dispatch_op3_of_handle hdr opcode run, post⟩

theorem vault_delayed_request_and_dispatch_of_core_op7 {nAccounts : UInt64}
    (inputR inputW : Ptr) (r : ReqAccs) (a : Accs) (mktsR mktsW : List AccountView)
    (ixR ixW : LeanSVM.ByteSlice) (progIdR progIdW : Ptr) (s0 s1' : SvmState)
    (hDelay : s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdrR : ReqHdr (11 - 6 + UInt64.ofNat mktsR.length) inputR r ixR progIdR s0)
    (roomR : StackRoom s0 400) (alignR : s0.stackSp.toNat % 8 = 0)
    (layR : ReqLay r ixR mktsR) (rh : ReqHyp r ixR s0)
    (fhR : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mktsR s0.slot 2 s0)
    (hMatured : s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) ≤ s1'.slot)
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (hSync : ∀ s1, handleRequestWithdrawVault inputR s0 = .ok () s1 → ReqPost r ixR s0 s1 →
      CrossTxAccountSync r a s1 s1')
    (safe : WithdrawSafety a mktsW nAccounts s1')
    (hdrW : HdrN nAccounts inputW a ixW progIdW s1')
    (roomW : StackRoom s1' 2000) (alignW : s1'.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ixW mktsW) (nhW : NavHyp a ixW s1'.slot s1')
    (fhW : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mktsW s1'.slot 0 s1')
    (hB1W : B1HypFull a ixW s1') (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ixW s1').toNat → PayHypsTrail a mktsW s1')
    (core : 0 < (payoutOfFull a ixW s1').toNat →
      StableCoreOp7TrailReadFacts s1' a mktsW (payoutOfFull a ixW s1'))
    (opcode : s1'.readU8 ixW.ptr = 3) :
    ∃ s1 v,
      handleRequestWithdrawVault inputR s0 = .ok () s1 ∧
      ReqPost r ixR s0 s1 ∧
      CrossTxAccountSync r a s1 s1' ∧
      PercolatorVault.dispatch inputW s1' = .ok () v ∧
      WithdrawPostFull a ixW s1' v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s1' (WViews a mktsW) x) ∧
      payoutOfFull a ixW s1' =
        (let reqShares := s0.readU64 (ixR.ptr + 1)
         let capAtReq := UInt64.ofNat (floorMulDiv reqShares.toNat
           (s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) +
             s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm)).toNat
           (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat)
         let live := payoutOf a ixW s1'
         let capLim := UInt64.ofNat (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat capAtReq.toNat reqShares.toNat)
         if live ≤ capLim then live else capLim) ∧
      (s1'.readU64 (ixW.ptr + 1) = s0.readU64 (ixR.ptr + 1) →
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0 ∧
        v.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
          s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares)) := by
  obtain ⟨s1, v, request, requestPost, sync, run, post⟩ := vault_delayed_request_and_withdraw_of_core_op7
    inputR inputW r a mktsR mktsW ixR ixW progIdR progIdW s0 s1' hDelay hdrR roomR alignR layR rh fhR
    hMatured hBurnLeReq hSync safe hdrW roomW alignW layT nhW fhW hB1W BH PH core
  exact ⟨s1, v, request, requestPost, sync, vault_dispatch_op3_of_handle hdrW opcode run, post⟩

end Percolator.Verify.TypedVaultOpenDelayedDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultOpenDelayedDischarge."
