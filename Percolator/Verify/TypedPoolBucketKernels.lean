import Percolator.Verify.TypedPoolBucketBase
import Percolator.Verify.TypedMarketSumsT1

/-! Per-bucket `BucketDelta` lemmas for Core settlement kernels (Issue #136). -/
namespace Percolator.Verify.TypedPoolBucketKernels

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 TypedMarketSumsTransport TypedMarketSumsT1
open TypedGenesisNonFlatBacking TypedPoolBucketBase
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical

theorem loser_bucketDelta {kind : UInt8} {d m p lp : Ptr} (f : Frame d m p lp) {s t : SvmState}
    (cap : UInt64) {ret : Unit} (h : creditMarketFromLoser d m cap s = .ok ret t) :
    BucketDelta kind s t d m := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  unfold creditMarketFromLoser at h
  repeat' (first | ctx_peel_step h | unlet_run h | svm_peel_step h | split at h)
  all_goals fin
  all_goals unfold BucketDelta
  all_goals rw [c.rd, c.rm]
  all_goals dsimp only [dexPoolTotal, mktPool]
  all_goals cases h0 : (kind == 0)
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals u64_arith

theorem writeOff_bucketDelta {kind : UInt8} {d m p lp : Ptr} (f : Frame d m p lp) {s t : SvmState}
    (sf : UInt64) (ab : Bool) {ret : UInt64} (h : writeOffShortfall d m sf ab s = .ok ret t) :
    BucketDelta kind s t d m := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  unfold writeOffShortfall at h
  split at h
  · fin
    rfl
  · cases ab
    · simp only [Bool.not_false, ↓reduceIte] at h
      svm_peel_step h
      rename_i failed
      cases failed
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      ctx_peel h
      generalize (if sf < (Market.read s m).buffer then sf else (Market.read s m).buffer) = charge at h
      split at h
      · ctx_peel h
        bdn v mid hl
        have next := loser_bucketDelta (kind := kind) f _ hl
        fin
        unfold BucketDelta at next ⊢
        rw [c.rd, c.rm] at next
        simp only [dexPoolTotal, mktPool] at next ⊢
        cases h0 : (kind == 0)
        all_goals
          simp only [h0, Bool.false_eq_true, ↓reduceIte] at next
          simp only [Bool.false_eq_true, ↓reduceIte]
          u64_arith
      · fin
        rfl

theorem realizeFrontedPnl_bucketDelta {kind : UInt8} {d m p lp : Ptr} (f : Frame d m p lp)
    {pp rp tp ai ret : UInt64} {s t : SvmState}
    (h : realizeFrontedPnl d m p pp rp tp ai s = .ok ret t) : BucketDelta kind s t d m := by
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  unfold realizeFrontedPnl at h
  ctx_peel h
  generalize (if pp < rp then pp else rp) = fromR at h
  dsimp only at h
  generalize pp - fromR = fromIns at h
  by_cases active : (decide (rp + ai ≥ tp) && decide (pp ≤ tp)) = true
  · simp only [active, ↓reduceIte] at h
    by_cases rpos : fromR > 0
    all_goals
      by_cases ipos : fromIns > 0
      all_goals
        simp only [rpos, ipos, ↓reduceIte] at h
        ctx_peel h
        fin
        all_goals unfold BucketDelta
        all_goals rw [c.rd, c.rm]
        all_goals dsimp only [dexPoolTotal, mktPool] at *
        all_goals cases h0 : (kind == 0)
        all_goals simp only [Bool.false_eq_true, ↓reduceIte]
        all_goals try simp (discharger := omega) only [MathAuto.toNat_sub_eq]
        all_goals omega
  · simp only [active] at h
    fin
    rfl

theorem winner_bucketDelta {kind : UInt8} {d m p lp : Ptr} (f : Frame d m p lp)
    {pp ret : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (h : realizeWinnerPnl d m p pp s = .ok ret t) : BucketDelta kind s t d m := by
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  unfold realizeWinnerPnl at h
  split at h
  · fin
    rfl
  ctx_peel h
  split at h
  · fin
    rfl
  split at h
  · ctx_peel h
    fin
    unfold BucketDelta
    rw [c.rd, c.rm]
    simp only [dexPoolTotal, mktPool]
  ctx_peel h
  split at h
  · ctx_peel h
    split at h
    · ctx_peel h
      exact realizeFrontedPnl_bucketDelta f h
    · bdn capIns u mathRun
      have step := (mulDiv64_step room mathRun).2.2
      have c := c.stackOnly f step.2.1
      have credit := realizeFrontedPnl_bucketDelta (kind := kind) f h
      simpa only [BucketDelta, c.rd, c.rm] using credit
  · fin
    rfl

theorem cap_bucketDelta {kind : UInt8} {d m p lp : Ptr} (f : Frame d m p lp) {s t : SvmState}
    (cap : UInt64) (h : capStep d m cap s = .ok () t) : BucketDelta kind s t d m := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  unfold capStep at h
  split at h
  · ctx_peel h
    have next := loser_bucketDelta (kind := kind) f cap h
    simpa only [BucketDelta, c.rd, c.rm, dexPoolTotal] using next
  · fin
    rfl

theorem settleFirewallLoss_bucketDelta {kind : UInt8} {d m p lp : Ptr} (f : Frame d m p lp)
    {pp loss : UInt64} {ab : Bool} {ret : UInt64 × UInt64} {s t : SvmState}
    (h : settleFirewallLoss d m p lp pp loss ab s = .ok ret t) : BucketDelta kind s t d m := by
  let pb := minU loss pp
  let fd := minU (loss - pb) (PortfolioHeader.read s p).capital
  let ld := minU (loss - pb - fd) (Leg.read s lp).lockedMm
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pp then loss else pp) = pb from rfl] at h
  bd
  obtain ⟨M1, c, hM1, _⟩ := burnStep_spec f pb c hk
  ctx_peel h
  simp only [show (if loss - pb < (PortfolioHeader.read s p).capital then loss - pb
    else (PortfolioHeader.read s p).capital) = fd from rfl] at h
  bd
  obtain ⟨H2, c, hH2⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < (Leg.read s lp).lockedMm then loss - pb - fd
    else (Leg.read s lp).lockedMm) = ld from rfl] at h
  bd
  obtain ⟨H3, L3, c, hH3, _, lockBound⟩ := lockStep_spec f _ ld c rfl hk
  bd
  have b1 := writeOff_bucketDelta (kind := kind) f _ ab hk
  unfold BucketDelta at b1
  rw [c.rd, c.rm] at b1
  obtain ⟨_, _, D2, M2, c, hD2, _, _, _, _⟩ := writeOff_unified f _ _ ab c hk
  rw [c.rd, c.rm] at b1
  bd
  have b2 := cap_bucketDelta (kind := kind) f (fd + ld) hk
  unfold BucketDelta at b2
  rw [c.rd, c.rm] at b2
  obtain ⟨D3, M3, c, _, _, _, _, _, _⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  rw [c.rd, c.rm] at b2
  simp only [BucketDelta, c.rd, c.rm]
  simp only [hM1, mktPool] at b1 b2 ⊢
  omega

theorem sync_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {slot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (h : syncLegMargins m p i slot s = .ok () t) : BucketDelta kind s t d m := by
  obtain ⟨_, _, _, _, out, _⟩ := syncLegMargins_spec pf hi slot s t rfl rfl rfl rfl room h
  simp only [BucketDelta, out.rd, out.rm]

theorem tail_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot pp r0 rr : UInt64)
    (h : tailK d m p i slot pp r0 s = .ok rr t) (room : StackRoom s 48) :
    BucketDelta kind s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold tailK at h
  bdn v mid hw
  have balance := winner_bucketDelta (kind := kind) f (room.mono (by decide)) hw
  obtain ⟨D, M, H, c1, _, _, _, _⟩ := winner_norm
    (realizeWinnerPnl_spec f pp v s mid c.rd c.rm c.rh c.rl (room.mono (by decide)) hw)
  have c := c.trans c1
  have step := (TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i true).2
    pp s mid v (room.mono (by decide)) hw
  setL Leg.read_after_set_posPnl
  bdn v2 last hs
  have next := sync_bucketDelta (kind := kind) pf hi
    (StackStep.room_after room (StackStep.of_sp step (storeU64_sp hk))) hs
  fin
  unfold BucketDelta at next balance ⊢
  rw [c.rd, c.rm] at next
  rw [c1.rd, c1.rm] at balance
  omega

theorem fin_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot k pp r0 rr : UInt64)
    (h : finK d m p i slot k pp r0 s = .ok rr t) (room : StackRoom s 48) :
    BucketDelta kind s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold finK at h
  setL Leg.read_after_set_entryK
  have next := tail_bucketDelta (kind := kind) pf hi slot pp r0 rr h
    (StackRoom.of_sp_eq room (storeU64_sp hk))
  unfold BucketDelta at next ⊢
  rwa [c.rd, c.rm] at next

theorem gain_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot k pp gain rr : UInt64) (room : StackRoom s 48)
    (h : (creditSatGain m pp gain >>= fun pn => finK d m p i slot k pn 0) s = .ok rr t) :
    BucketDelta kind s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  bdn pn mid hg
  obtain ⟨_, spEq, _, cg⟩ := creditSatGain_spec f pp gain pn s mid c.rd c.rm c.rh c.rl hg
  have next := fin_bucketDelta (kind := kind) pf hi slot k pn 0 rr h (StackRoom.of_sp_eq room spEq)
  simpa only [BucketDelta, cg.rd, cg.rm, mktPool] using next

theorem loss_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot k pp loss rr : UInt64) (ab : Bool) (room : StackRoom s 48)
    (h : (settleFirewallLoss d m p (legPtrAt p i) pp loss ab >>= lossTail d m p i slot k) s =
      .ok rr t) : BucketDelta kind s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  bdn ret mid hl
  have balance := settleFirewallLoss_bucketDelta (kind := kind) f hl
  obtain ⟨_, _, _, _, D, M, H, L, cl, _, _, _, _, _, _, _, _, _, _⟩ :=
    settleFirewallLoss_spec f pp loss ab s mid ret c.rd c.rm c.rh c.rl hl
  unfold BucketDelta at balance
  rw [cl.rd, cl.rm] at balance
  have c := c.trans cl
  have sr : StackRoom mid 48 := StackRoom.of_sp_eq room
    ((TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab).1 _ _ _ _ _ hl)
  unfold lossTail at h
  repeat' (first | ctx_peel_step h | unlet_run h | svm_peel_step h | split at h)
  all_goals
    have next := fin_bucketDelta (kind := kind) pf hi slot k ret.1 ret.2 rr h (by
      first | exact sr | exact StackRoom.of_sp_eq sr (storeU8_sp hk))
    unfold BucketDelta at next ⊢
    rw [c.rd, c.rm] at next
    simp only [mktPool] at next balance ⊢
    omega

theorem settleAndRefreshLeg_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p)
    (hi : i.toNat < 8) {s t : SvmState} {slot rr : UInt64} {ab : Bool} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i slot ab s = .ok rr t) : BucketDelta kind s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold settleAndRefreshLeg at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize kEq : s.readU64 (m + if (Leg.read s (legPtrAt p i)).side == SIDE_LONG then
      Market.kLongOff else Market.kShortOff) = k at h
    split at h
    · bdn gain mid hm
      have step := (mulDiv64Sat_spec (by decide) (room.mono (by decide)) hm).2
      have c := c.stackOnly f step.2.1
      have next := gain_bucketDelta (kind := kind) pf hi slot k _ gain rr
        (StackStep.room_after room step.1) h
      unfold BucketDelta at next ⊢
      rwa [c.rd, c.rm] at next
    · split at h
      · bdn loss mid hm
        have step := (mulDiv64CeilSat_spec (by decide) (room.mono (by decide)) hm).2
        have c := c.stackOnly f step.2.1
        have next := loss_bucketDelta (kind := kind) pf hi slot k _ loss rr ab
          (StackStep.room_after room step.1) h
        unfold BucketDelta at next ⊢
        rwa [c.rd, c.rm] at next
      · exact fin_bucketDelta pf hi slot k _ 0 rr h (room.mono (by decide))
  · exact tail_bucketDelta pf hi slot _ 0 rr h (room.mono (by decide))

theorem free_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (h : freeLegIfEmpty p i s = .ok () t) : BucketDelta kind s t d m := by
  obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec pf i hi s t h
  exact .of_reads hd hm

#print axioms settleAndRefreshLeg_bucketDelta

end Percolator.Verify.TypedPoolBucketKernels

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPoolBucketKernels."
