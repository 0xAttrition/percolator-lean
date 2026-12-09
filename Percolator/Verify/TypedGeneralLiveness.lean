import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedLiqMode1
import LeanSVM.Verify.Hygiene

/-!
# TypedGeneralLiveness
-/

namespace Percolator.Verify.TypedGeneralLiveness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ChainLiveness
open LeanSVM.Input
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit
open Percolator.TypedAccounts
open Percolator.Core.Kernels.Specs

theorem pubkeyIsZero_eq (p : Ptr) (s : SvmState) :
    Core.Kernels.pubkeyIsZero p s = .ok (decide (readPubkey s p = Pubkey.zero)) s := by
  unfold Core.Kernels.pubkeyIsZero
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  have key : ∀ a b c d : UInt64, (a ||| b ||| c ||| d == 0) =
      decide (Pubkey.mk a b c d = Pubkey.zero) := by
    intro a b c d
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, Pubkey.zero, Pubkey.mk.injEq]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := UInt64.or_eq_zero_iff.mp h
      obtain ⟨h3, h4⟩ := UInt64.or_eq_zero_iff.mp h1
      obtain ⟨h5, h6⟩ := UInt64.or_eq_zero_iff.mp h3
      exact ⟨h5, h6, h4, h2⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl
  have := key (s.readU64 (p + 0)) (s.readU64 (p + 8)) (s.readU64 (p + 16)) (s.readU64 (p + 24))
  rw [this]
  have e : p + 0 = p := by simp
  rw [e]
  rfl


theorem ctx_set_Market_realizedPool {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) :
    ∃ s', Market.set_realizedPool m v s = .ok () s' ∧
      Ctx s0 s' d m p lp D { M with realizedPool := v } H L := by
  obtain ⟨s', hk⟩ : ∃ s', Market.set_realizedPool m v s = .ok () s' :=
    ⟨_, (storeU64_ok_iff _ _ _ () _ _).mpr rfl⟩
  obtain ⟨r, w⟩ := Market.read_after_set_realizedPool _ _ _ _ f.vm hk
  rw [c.rm] at r
  exact ⟨s', hk, c.wM f (by decide) (by decide) r w⟩

theorem ctx_set_Market_insFronted {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) :
    ∃ s', Market.set_insFronted m v s = .ok () s' ∧
      Ctx s0 s' d m p lp D { M with insFronted := v } H L := by
  obtain ⟨s', hk⟩ : ∃ s', Market.set_insFronted m v s = .ok () s' :=
    ⟨_, (storeU64_ok_iff _ _ _ () _ _).mpr rfl⟩
  obtain ⟨r, w⟩ := Market.read_after_set_insFronted _ _ _ _ f.vm hk
  rw [c.rm] at r
  exact ⟨s', hk, c.wM f (by decide) (by decide) r w⟩

theorem ctx_sub_Dex_totalResidual {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64)
    (hv : v.toNat ≤ D.totalResidual.toNat) :
    ∃ r s', Dex.sub_totalResidual d v Err.arithmeticOverflow s = .ok r s' ∧
      Ctx s0 s' d m p lp { D with totalResidual := D.totalResidual - v } M H L := by
  have hr : (s.readU64 (d + Dex.totalResidualOff)).toNat = D.totalResidual.toNat := by
    rw [← c.rd]; rfl
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalResidualOff) (delta := v) (s := s) (by rw [hr]; exact hv)
  obtain ⟨rd, rv, rn, ro, w⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ f.vd hk
  rw [c.rd] at rd rv rn ro
  exact ⟨r, s', hk, c.wD f (by decide) (by decide) rd w⟩

theorem ctx_add_Dex_totalInsurance {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64)
    (hv : D.totalInsurance.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', Dex.add_totalInsurance d v Err.arithmeticOverflow s = .ok r s' ∧
      Ctx s0 s' d m p lp { D with totalInsurance := D.totalInsurance + v } M H L := by
  have hr : (s.readU64 (d + Dex.totalInsuranceOff)).toNat = D.totalInsurance.toNat := by
    rw [← c.rd]; rfl
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalInsuranceOff) (delta := v) (s := s) (by rw [hr]; exact hv)
  obtain ⟨rd, rv, rn, ro, w⟩ := Dex.read_after_add_totalInsurance _ _ _ _ _ f.vd hk
  rw [c.rd] at rd rv rn ro
  exact ⟨r, s', hk, c.wD f (by decide) (by decide) rd w⟩

theorem ctx_add_Market_insurance {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64)
    (hv : M.insurance.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', Market.add_insurance m v Err.arithmeticOverflow s = .ok r s' ∧
      Ctx s0 s' d m p lp D { M with insurance := M.insurance + v } H L := by
  have hr : (s.readU64 (m + Market.insuranceOff)).toNat = M.insurance.toNat := by
    rw [← c.rm]; rfl
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.insuranceOff) (delta := v) (s := s) (by rw [hr]; exact hv)
  obtain ⟨rd, rv, rn, ro, w⟩ := Market.read_after_add_insurance _ _ _ _ _ f.vm hk
  rw [c.rm] at rd rv rn ro
  exact ⟨r, s', hk, c.wM f (by decide) (by decide) rd w⟩


/-- The post-dust phase of `sweepResolvedDust` (verbatim copy of its join-point body). -/
def sweepTail (d m : Ptr) (hasInsAuth hasRewRec : Bool) : SolanaM Unit := do
  let __do_lift ← Market.get_status m
  if (__do_lift == STATUS_RESOLVED) = true then do
    Market.set_insFronted m 0
    have __do_jp : Unit → SolanaM Unit := fun __r => do
      let __do_lift ← Core.Kernels.pubkeyIsZero (Market.ptr_bufferAuth m)
      have hasBufAuth : Bool := !__do_lift
      if (!hasBufAuth) = true then do
          let orphanBuf ← Market.get_buffer m
          if orphanBuf > 0 then
              if hasRewRec = true then do
                Market.set_buffer m 0
                let _ ← Dex.sub_totalBuffer d orphanBuf
                let _ ← Market.add_rewardAccrued m orphanBuf
                let _ ← Dex.add_totalRewards d orphanBuf
                pure ()
              else
                if hasInsAuth = true then do
                  Market.set_buffer m 0
                  let _ ← Dex.sub_totalBuffer d orphanBuf
                  let _ ← Market.add_insurance m orphanBuf
                  let _ ← Dex.add_totalInsurance d orphanBuf
                  pure ()
                else pure ()
            else pure ()
        else pure ()
    if (!hasInsAuth && hasRewRec) = true then do
        let orphanIns ← Market.get_insurance m
        if orphanIns > 0 then do
            Market.set_insurance m 0
            let _ ← Dex.sub_totalInsurance d orphanIns
            let _ ← Market.add_rewardAccrued m orphanIns
            let _ ← Dex.add_totalRewards d orphanIns
            __do_jp ()
          else __do_jp ()
      else __do_jp ()
  else pure ()

theorem sweepTail_run {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hr : Bool)
    (c : Ctx s0 s d m p lp D M H L)
    (hSt : M.status = STATUS_RESOLVED) (hBA : M.bufferAuth ≠ Pubkey.zero) :
    ∃ s', sweepTail d m true hr s = .ok () s' ∧
      Ctx s0 s' d m p lp D { M with insFronted := 0 } H L := by
  unfold sweepTail
  have hs : (Market.get_status m s) = .ok M.status s := by
    refine (Market.get_status_ok_iff ..).mpr ⟨?_, rfl⟩
    rw [← c.rm]
  obtain ⟨s1, h1, c1⟩ := ctx_set_Market_insFronted f c 0
  refine ⟨s1, ?_, c1⟩
  refine bind_step hs ?_
  rw [hSt, ite_eq_left (by simp)]
  refine bind_step h1 ?_
  rw [ite_eq_right (by simp)]
  have rBA : Core.Kernels.pubkeyIsZero (Market.ptr_bufferAuth m) s1 = .ok false s1 := by
    rw [pubkeyIsZero_eq]
    have : readPubkey s1 (Market.ptr_bufferAuth m) ≠ Pubkey.zero := by
      have e : readPubkey s1 (Market.ptr_bufferAuth m) = (Market.read s1 m).bufferAuth := rfl
      rw [e, c1.rm]; exact hBA
    simp [this]
  refine bind_step rBA ?_
  rw [ite_eq_right (by simp)]
  rfl

theorem sweep_final_ctx {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L)
    (hP : M.totalPosPnl = 0) (hSt : M.status = STATUS_RESOLVED)
    (hIA : M.insuranceAuth ≠ Pubkey.zero) (hBA : M.bufferAuth ≠ Pubkey.zero)
    (hRes : M.realizedPool.toNat ≤ D.totalResidual.toNat)
    (hIns : M.insurance.toNat + M.realizedPool.toNat < 2 ^ 64)
    (hTI : D.totalInsurance.toNat + M.realizedPool.toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.sweepResolvedDust d m s = .ok () s' ∧
      Ctx s0 s' d m p lp
        { D with totalResidual := D.totalResidual - M.realizedPool,
                 totalInsurance := D.totalInsurance + M.realizedPool }
        { M with realizedPool := 0, insurance := M.insurance + M.realizedPool, insFronted := 0 } H L := by
  unfold Core.Kernels.sweepResolvedDust
  have hz : (M.totalPosPnl == 0) = true := beq_iff_eq.mpr hP
  have rIA : Core.Kernels.pubkeyIsZero (Market.ptr_insuranceAuth m) s = .ok false s := by
    rw [pubkeyIsZero_eq]
    have : readPubkey s (Market.ptr_insuranceAuth m) ≠ Pubkey.zero := by
      rw [← c.rm] at hIA; exact hIA
    simp [this]
  have hg : Market.get_totalPosPnl m s = .ok M.totalPosPnl s :=
    (Market.get_totalPosPnl_ok_iff ..).mpr ⟨by rw [← c.rm], rfl⟩
  have hrp : Market.get_realizedPool m s = .ok M.realizedPool s :=
    (Market.get_realizedPool_ok_iff ..).mpr ⟨by rw [← c.rm], rfl⟩
  have rRR : Core.Kernels.pubkeyIsZero (Market.ptr_rewardRecipient m) s =
      .ok (decide (M.rewardRecipient = Pubkey.zero)) s := by
    rw [pubkeyIsZero_eq]
    have e : readPubkey s (Market.ptr_rewardRecipient m) = (Market.read s m).rewardRecipient := rfl
    rw [e, c.rm]
  by_cases hd : M.realizedPool > 0
  · obtain ⟨s1, hA, c1⟩ := ctx_set_Market_realizedPool f c 0
    obtain ⟨r2, s2, hB, c2⟩ := ctx_sub_Dex_totalResidual f c1 M.realizedPool hRes
    obtain ⟨r3, s3, hC, c3⟩ := ctx_add_Market_insurance f c2 M.realizedPool hIns
    obtain ⟨r4, s4, hD, c4⟩ := ctx_add_Dex_totalInsurance f c3 M.realizedPool hTI
    obtain ⟨s5, hT, c5⟩ := sweepTail_run f (!decide (M.rewardRecipient = Pubkey.zero)) c4
      (by exact hSt) (by exact hBA)
    refine ⟨s5, ?_, c5⟩
    refine bind_step hg ?_
    dsimp only
    rw [ite_eq_left hz]
    refine bind_step rIA ?_
    refine bind_step rRR ?_
    refine bind_step hrp ?_
    rw [ite_eq_left hd]
    refine bind_step hA (bind_step hB ?_)
    rw [ite_eq_left (by simp)]
    refine bind_step hC (bind_step hD ?_)
    exact hT
  · have h0 : M.realizedPool = 0 := by
      apply UInt64.toNat_inj.mp
      have : ¬ (0 < M.realizedPool.toNat) := fun h => hd (UInt64.lt_iff_toNat_lt.mpr h)
      simp only [UInt64.toNat_zero]; omega
    obtain ⟨s5, hT, c5⟩ := sweepTail_run f (!decide (M.rewardRecipient = Pubkey.zero)) c
      (by exact hSt) (by exact hBA)
    have eD : ({ D with totalResidual := D.totalResidual - M.realizedPool, totalInsurance := D.totalInsurance + M.realizedPool } : Dex) = D := by
      rw [h0]; cases D; simp
    have eM : ({ M with realizedPool := 0, insurance := M.insurance + M.realizedPool, insFronted := 0 } : Market) = { M with insFronted := 0 } := by
      rw [h0]; cases M; simp_all
    rw [eD, eM]
    refine ⟨s5, ?_, c5⟩
    refine bind_step hg ?_
    dsimp only
    rw [ite_eq_left hz]
    refine bind_step rIA ?_
    refine bind_step rRR ?_
    refine bind_step hrp ?_
    rw [ite_eq_right hd]
    exact hT

open Core.Kernels.Specs in
theorem op17_tail_final {d m p : Ptr} {i : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s : SvmState} (pay posPnl : UInt64) (hpos : 0 < posPnl.toNat)
    (hRP : pay.toNat ≤ (Market.read s m).realizedPool.toNat)
    (hRes : pay.toNat ≤ (Dex.read s d).totalResidual.toNat)
    (hCap : (PortfolioHeader.read s p).capital.toNat + pay.toNat < 2 ^ 64)
    (hTC : (Dex.read s d).totalCapital.toNat + pay.toNat < 2 ^ 64)
    (hPP : posPnl = (Market.read s m).totalPosPnl)
    (hRR : (Market.read s m).realizedPool.toNat ≤ (Dex.read s d).totalResidual.toNat)
    (hSt : (Market.read s m).status = STATUS_RESOLVED)
    (hIA : (Market.read s m).insuranceAuth ≠ Pubkey.zero)
    (hBA : (Market.read s m).bufferAuth ≠ Pubkey.zero)
    (hIns : (Market.read s m).insurance.toNat + ((Market.read s m).realizedPool - pay).toNat < 2 ^ 64)
    (hTI : (Dex.read s d).totalInsurance.toNat +
      ((Market.read s m).realizedPool - pay).toNat < 2 ^ 64)
    (act : (Leg.read s (Core.Kernels.legPtrAt p i)).active ≠ 0)
    (flat : (Leg.read s (Core.Kernels.legPtrAt p i)).side = SIDE_FLAT)
    (raw : (Leg.read s (Core.Kernels.legPtrAt p i)).rawBasis = 0) :
    ∃ post, (do
        if pay > 0 then
          let _ ← Market.sub_realizedPool m pay
          let _ ← Dex.sub_totalResidual d pay
          let _ ← PortfolioHeader.add_capital p pay
          let _ ← Dex.add_totalCapital d pay
        if posPnl > 0 then
          let _ ← Market.sub_totalPosPnl m posPnl
        Leg.set_posPnl (Core.Kernels.legPtrAt p i) 0
        Core.Kernels.freeLegIfEmpty p i
        Core.Kernels.sweepResolvedDust d m : SolanaM Unit) s = .ok () post ∧
      Dex.read post d = { Dex.read s d with
        totalResidual := ((Dex.read s d).totalResidual - pay) -
          ((Market.read s m).realizedPool - pay)
        totalCapital := (Dex.read s d).totalCapital + pay
        totalInsurance := (Dex.read s d).totalInsurance +
          ((Market.read s m).realizedPool - pay) } ∧
      Market.read post m = { Market.read s m with
        realizedPool := 0
        totalPosPnl := 0
        insurance := (Market.read s m).insurance + ((Market.read s m).realizedPool - pay)
        insFronted := 0 } ∧
      PortfolioHeader.read post p = { PortfolioHeader.read s p with
        capital := (PortfolioHeader.read s p).capital + pay } ∧
      Leg.read post (Core.Kernels.legPtrAt p i) =
        (if (Leg.read s (Core.Kernels.legPtrAt p i)).lockedMm = 0 then Core.Kernels.Specs.zeroLeg
          else { Leg.read s (Core.Kernels.legPtrAt p i) with posPnl := 0 }) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i →
        Leg.read post (Core.Kernels.legPtrAt p j) = Leg.read s (Core.Kernels.legPtrAt p j)) ∧
      MemStackOr s post (Op17Wall d m p (Core.Kernels.legPtrAt p i)) := by
  have f := pf.leg hi
  have c0 : Ctx s s d m p (Core.Kernels.legPtrAt p i) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (Core.Kernels.legPtrAt p i)) := Ctx.init
  obtain ⟨s4, D', M', H', c4, hD', hM', hH', hk⟩ := op17_pay_if f c0 pay hRP hRes hCap hTC
  have hT : (s4.readU64 (m + Market.totalPosPnlOff)).toNat = (Market.read s m).totalPosPnl.toNat := by
    rw [show (s4.readU64 (m + Market.totalPosPnlOff)) = (Market.read s4 m).totalPosPnl from rfl,
      c4.rm, hM']
  obtain ⟨r5, s5, h5⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.totalPosPnlOff) (delta := posPnl) (s := s4) (by rw [hT, hPP]; exact Nat.le_refl _)
  obtain ⟨rd5, rv5, rn5, ro5, w5⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm h5
  rw [c4.rm] at rd5 rv5 rn5 ro5
  have c5 := c4.wM f (by decide) (by decide) rd5 w5
  have h6 : Leg.set_posPnl (Core.Kernels.legPtrAt p i) 0 s5 = .ok ()
      (s5.writeU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) 0) :=
    (storeU64_ok_iff _ _ _ () _ _).mpr rfl
  obtain ⟨hr6, w6⟩ := Leg.read_after_set_posPnl _ _ _ _ f.vl h6
  rw [c5.rl] at hr6
  have c6 := c5.wL f (by decide) (by decide) hr6 w6
  obtain ⟨s7, h7⟩ := op17_freeLeg_total p i (s5.writeU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) 0)
  obtain ⟨w7, z7, nz7, o7, hh7, dd7, mm7⟩ :=
    Core.Kernels.Specs.freeLegIfEmpty_spec pf i hi _ s7 h7
  have L6 : Leg.read (s5.writeU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) 0)
      (Core.Kernels.legPtrAt p i) = { Leg.read s (Core.Kernels.legPtrAt p i) with posPnl := 0 } := c6.rl
  have M6 : Market.read (s5.writeU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) 0) m =
      { Market.read s m with
        realizedPool := (Market.read s m).realizedPool - pay
        totalPosPnl := (Market.read s m).totalPosPnl - posPnl } := by
    rw [c6.rm, hM']
  have hD7 : Dex.read s7 d = { Dex.read s d with
      totalResidual := (Dex.read s d).totalResidual - pay,
      totalCapital := (Dex.read s d).totalCapital + pay } := by rw [dd7, c6.rd, hD']
  have hM7 : Market.read s7 m = { Market.read s m with
      realizedPool := (Market.read s m).realizedPool - pay,
      totalPosPnl := (Market.read s m).totalPosPnl - posPnl } := by rw [mm7, M6]
  have c7 : Core.Kernels.Specs.Ctx s7 s7 d m (p) (Core.Kernels.legPtrAt p i) (Dex.read s7 d)
      (Market.read s7 m) (PortfolioHeader.read s7 p) (Leg.read s7 (Core.Kernels.legPtrAt p i)) :=
    Core.Kernels.Specs.Ctx.init
  have hRPpay : pay.toNat ≤ (Market.read s m).realizedPool.toNat := hRP
  have hsubR := UInt64.toNat_sub_of_le (Market.read s m).realizedPool pay
    (UInt64.le_iff_toNat_le.mpr hRP)
  have hsubRes := UInt64.toNat_sub_of_le (Dex.read s d).totalResidual pay
    (UInt64.le_iff_toNat_le.mpr hRes)
  have e1 : (Market.read s m).totalPosPnl - posPnl = 0 := by
    rw [← hPP]; exact UInt64.sub_self _
  obtain ⟨s8, hsw, c8⟩ := sweep_final_ctx f c7
    (by rw [hM7]; exact e1)
    (by rw [hM7]; exact hSt) (by rw [hM7]; exact hIA) (by rw [hM7]; exact hBA)
    (by rw [hM7, hD7]
        change ((Market.read s m).realizedPool - pay).toNat ≤ ((Dex.read s d).totalResidual - pay).toNat
        rw [hsubR, hsubRes]; omega)
    (by rw [hM7]; exact hIns) (by rw [hD7, hM7]; exact hTI)
  have hposU : posPnl > 0 := Core.Kernels.Specs.u64_pos_iff.mpr hpos
  have wall6 := op17_wall_of_ctx f c6
  have full7 : MemStackOr _ s7 (Op17Wall d m p (Core.Kernels.legPtrAt p i)) :=
    MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) w7
  have wall7 := MemStackOr.trans_same wall6 full7
  have wall8 := MemStackOr.trans_same wall7 (op17_wall_of_ctx f c8)
  refine ⟨s8, hk _ ?_, ?_, ?_, ?_, ?_, ?_, wall8⟩
  · rw [ite_eq_left hposU]
    exact bind_step h5 (bind_step h6 (bind_step h7 hsw))
  · rw [c8.rd, hD7, hM7]
  · rw [c8.rm, hM7]; simp only [e1]
  · rw [c8.rh, hh7, c6.rh, hH']
  · by_cases hl : (Leg.read s (Core.Kernels.legPtrAt p i)).lockedMm = 0
    · rw [ite_eq_left hl]
      rw [c8.rl]
      refine z7 ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [L6] <;> first | assumption | done
    · rw [ite_eq_right hl]
      rw [c8.rl]
      have : s7 = _ := nz7 (fun h => hl (by rw [L6] at h; exact h.2.2.2.2))
      rw [this, L6]
  · intro j hj hne
    have step8 : Leg.read s8 (Core.Kernels.legPtrAt p j) = Leg.read s7 (Core.Kernels.legPtrAt p j) := by
      refine Leg.read_eq_of_memStackOr (pf.leg hj).vl (op17_wall_of_ctx f c8) (fun x hx hW => ?_)
      rcases hW with h | h | h | h
      · exact not_inSpan_of_spansDisjoint (pf.leg hj).dl hx h
      · exact not_inSpan_of_spansDisjoint (pf.leg hj).ml hx h
      · exact not_inSpan_of_spansDisjoint (pf.leg hj).pl hx h
      · exact not_inSpan_of_spansDisjoint (Core.Kernels.Specs.legs_disj pf hi hj (Ne.symm hne)) hx h
    rw [step8, o7 j hj hne]
    refine Leg.read_eq_of_memStackOr (pf.leg hj).vl wall6 (fun x hx hW => ?_)
    rcases hW with h | h | h | h
    · exact not_inSpan_of_spansDisjoint (pf.leg hj).dl hx h
    · exact not_inSpan_of_spansDisjoint (pf.leg hj).ml hx h
    · exact not_inSpan_of_spansDisjoint (pf.leg hj).pl hx h
    · exact not_inSpan_of_spansDisjoint (Core.Kernels.Specs.legs_disj pf hi hj (Ne.symm hne)) hx h



theorem op17_claimResolved_final_sweep
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] op17Ix)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (resolved : (Market.readBytes m.data).status = STATUS_RESOLVED)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (den : (Market.readBytes m.data).resolvedDen ≠ 0)
    (payFits : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (payPool : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat ≤ (Market.readBytes m.data).realizedPool.toNat)
    (payResidual : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat ≤ (Dex.readBytes d.data).totalResidual.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (totalCapFits : (Dex.readBytes d.data).totalCapital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (final : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl =
      (Market.readBytes m.data).totalPosPnl)
    (poolBacked : (Market.readBytes m.data).realizedPool.toNat ≤
      (Dex.readBytes d.data).totalResidual.toNat)
    (insAuth : (Market.readBytes m.data).insuranceAuth ≠ Pubkey.zero)
    (bufAuth : (Market.readBytes m.data).bufferAuth ≠ Pubkey.zero)
    (insFits : (Market.readBytes m.data).insurance.toNat +
      ((Market.readBytes m.data).realizedPool -
        UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
          (Market.readBytes m.data).resolvedNum.toNat /
          (Market.readBytes m.data).resolvedDen.toNat)).toNat < 2 ^ 64)
    (totInsFits : (Dex.readBytes d.data).totalInsurance.toNat +
      ((Market.readBytes m.data).realizedPool -
        UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
          (Market.readBytes m.data).resolvedNum.toNat /
          (Market.readBytes m.data).resolvedDen.toNat)).toNat < 2 ^ 64) :
    ∃ t,
      Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] op17Ix pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] op17Ix pid) =
        .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let pay : UInt64 := UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat)
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          totalResidual := ((Dex.readBytes d.data).totalResidual - pay) -
            ((Market.readBytes m.data).realizedPool - pay)
          totalCapital := (Dex.readBytes d.data).totalCapital + pay
          totalInsurance := (Dex.readBytes d.data).totalInsurance +
            ((Market.readBytes m.data).realizedPool - pay) } ∧
        Market.readBytes m'.data = { Market.readBytes m.data with
          realizedPool := 0
          totalPosPnl := 0
          insurance := (Market.readBytes m.data).insurance +
            ((Market.readBytes m.data).realizedPool - pay)
          insFronted := 0 } ∧
        PortfolioHeader.readBytes f'.data = { PortfolioHeader.readBytes f.data with
          capital := (PortfolioHeader.readBytes f.data).capital + pay } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          (if (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm = 0
            then Core.Kernels.Specs.zeroLeg
            else { portfolioLayout.readSlotBytes f.data idx.toNat with posPnl := 0 }) ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  let metas := op17Metas dexKey mktKey pflKey
  let b : TxSlotBundle c metas [] op17Ix pid 3 :=
    mkStrictBundle bounds (by simp [metas, op17Metas]) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa only [metas, op17Metas, List.map_cons,
        List.map_nil] using distinct) j.val j.isLt)
  let di : Fin 3 := 0
  let mi : Fin 3 := 1
  let fi : Fin 3 := 2
  let dp := b.dataPtr di.val
  let mp := b.dataPtr mi.val
  let fp := b.dataPtr fi.val
  have ndD : b.nonDup di = true := rfl
  have ndM : b.nonDup mi = true := rfl
  have ndF : b.nonDup fi = true := rfl
  have getD : c.accts (b.key di) = some d := hd
  have getM : c.accts (b.key mi) = some m := hm
  have getF : c.accts (b.key fi) = some f := hf
  have wD : metaIsWritable metas (b.key di) = true := by
    simp [metas, op17Metas, di, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wM : metaIsWritable metas (b.key mi) = true := by
    simp [metas, op17Metas, mi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wF : metaIsWritable metas (b.key fi) = true := by
    simp [metas, op17Metas, fi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have ownD := owned_magic b (i := di) ndD getD owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b (i := mi) ndM getM owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b (i := fi) ndF getF owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, dspan⟩ := b.lift_checkOwnedMagic ndD (by decide) ownD
  obtain ⟨_, _, _, _, _, _, mspan⟩ := b.lift_checkOwnedMagic ndM (by decide) ownM
  obtain ⟨_, _, _, _, _, _, fspan⟩ := b.lift_checkOwnedMagic ndF (by decide) ownF
  have ds : Dex.size.toNat ≤ (b.acct di).data.size :=
    by simp only [slot_acct b getD, size.1, Nat.le_refl]
  have ms : Market.size.toNat ≤ (b.acct mi).data.size :=
    by simp only [slot_acct b getM, size.2.1, Nat.le_refl]
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct fi).data.size :=
    by simp only [slot_acct b getF, size.2.2, Nat.le_refl]
  have preD := Dex.readBytes_eq_read_pre b ndD ds
  rw [slot_acct b getD] at preD
  have preM := Market.readBytes_eq_read_pre b ndM ms
  rw [slot_acct b getM] at preM
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b (i := fi) ndF fs
  rw [slot_acct b getF] at preF preLeg
  change PortfolioHeader.readBytes f.data = PortfolioHeader.read b.sPre (b.dataPtr fi.val) at preF
  have leg (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot b.sPre fp j = portfolioLayout.readSlotBytes f.data j.toNat := by
    simpa only [UInt64.ofNat_toNat] using (preLeg j.toNat hj).symm
  have find : Core.Kernels.findLegLoop fp (Market.readBytes m.data).marketId 0 b.sPre = .ok idx b.sPre := by
    apply find_leg idxLt (Nat.zero_le _)
    · unfold Core.Kernels.Specs.LegMatch
      change (portfolioLayout.readSlot b.sPre fp idx).active ≠ 0 ∧
        (portfolioLayout.readSlot b.sPre fp idx).marketId = (Market.readBytes m.data).marketId
      rw [leg idx idxLt]
      exact ⟨target.1, target.2.1⟩
    · intro j _ hj matchFound
      have hlt : j.toNat < 8 := by omega
      rcases first j.toNat hj with h | h
      · exact matchFound.1 ((congrArg Leg.active (leg j hlt)).trans h)
      · exact h ((congrArg Leg.marketId (leg j hlt)).symm.trans matchFound.2)
  let slice : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat op17Ix.size⟩
  have unpack : Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, slice, b.progIdPtr) b.sPre := by
    unfold Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack unpack3 Input.parseStrict3
    have count : 3 ≤ b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]; exact b.hLen
    have parse : Input.parse3 ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, slice, b.progIdPtr) b.sPre :=
      b.validInput.parse3_valid count
    have a := (AccountView.requireNonDup_ok_iff (b.slotPtr 0) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := di) ndD).2.2.1, rfl⟩
    have m := (AccountView.requireNonDup_ok_iff (b.slotPtr 1) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := mi) ndM).2.2.1, rfl⟩
    have f := (AccountView.requireNonDup_ok_iff (b.slotPtr 2) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := fi) ndF).2.2.1, rfl⟩
    exact bind_step (bind_step parse (bind_step a (bind_step m (bind_step f rfl)))) rfl
  have hMarket : Market.require_dex mp (AccountView.keyPtr (b.slotPtr di.val))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    apply (Market.require_dex_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (Market.read b.sPre (b.dataPtr mi.val)).dex =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr di.val))
    rw [← preM, linked.1, b.lift_read_keyPtr (i := di) ndD]
    rfl
  have hPortfolio : PortfolioHeader.require_dex fp (AccountView.keyPtr (b.slotPtr di.val))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    apply (PortfolioHeader.require_dex_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (PortfolioHeader.read b.sPre (b.dataPtr fi.val)).dex =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr di.val))
    rw [← preF, linked.2, b.lift_read_keyPtr (i := di) ndD]
    rfl
  have mkey := b.lift_read_keyPtr (i := mi) ndM
  have linkLeg : Leg.require_market (Core.Kernels.legPtrAt fp idx)
      (AccountView.keyPtr (b.slotPtr mi.val)) PErr.marketMismatch b.sPre = .ok () b.sPre := by
    apply (Leg.require_market_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (portfolioLayout.readSlot b.sPre fp idx).market = _
    rw [leg idx idxLt, target.2.2.1, mkey]
    rfl
  have pf : Core.Kernels.Specs.PFrame dp mp fp :=
    ⟨dspan, mspan, fspan,
      b.lift_disj_data (i := di) (j := mi) (by decide) ndD ndM ds ms,
      b.lift_disj_data (i := di) (j := fi) (by decide) ndD ndF ds fs,
      b.lift_disj_data (i := mi) (j := fi) (by decide) ndM ndF ms fs⟩
  have lpf := pf.leg idxLt
  have room : MathSpecs.StackRoom b.sPre 8 := by
    unfold MathSpecs.StackRoom
    change 8 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨q, s1, runQ, hq, _, _, hstk, _⟩ :=
    MathSpecs.mulDiv64_succeeds_full (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl
      (Market.readBytes m.data).resolvedNum (Market.readBytes m.data).resolvedDen b.sPre den
      payFits room
  have hqv : q.toNat = (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat := hq
  have hqpay : q = UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat) := by
    rw [← hqv]; exact (UInt64.ofNat_toNat).symm
  have frame1 : MemStackOr b.sPre s1 (fun _ => False) :=
    Core.Kernels.Specs.memStackOr_false_of_stack hstk
  have c1 : Core.Kernels.Specs.Ctx b.sPre s1 dp mp fp (Core.Kernels.legPtrAt fp idx)
      (Dex.read b.sPre dp) (Market.read b.sPre mp) (PortfolioHeader.read b.sPre fp)
      (Leg.read b.sPre (Core.Kernels.legPtrAt fp idx)) :=
    Core.Kernels.Specs.Ctx.stackOnly Core.Kernels.Specs.Ctx.init lpf frame1
  have rD : Dex.read s1 dp = Dex.readBytes d.data := c1.rd.trans preD.symm
  have rM : Market.read s1 mp = Market.readBytes m.data := c1.rm.trans preM.symm
  have rH : PortfolioHeader.read s1 fp = PortfolioHeader.readBytes f.data := c1.rh.trans preF.symm
  have rL : Leg.read s1 (Core.Kernels.legPtrAt fp idx) =
      portfolioLayout.readSlotBytes f.data idx.toNat := c1.rl.trans (leg idx idxLt)
  obtain ⟨t, tailRun, tD, tM, tH, tL, tO, tW⟩ := op17_tail_final pf idxLt (s := s1) q
    (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl target.2.2.2.2.2
    (by rw [rM, hqv]; exact payPool) (by rw [rD, hqv]; exact payResidual)
    (by rw [rH, hqv]; exact capFits) (by rw [rD, hqv]; exact totalCapFits)
    (by rw [rM]; exact final) (by rw [rM, rD]; exact poolBacked)
    (by rw [rM]; exact resolved) (by rw [rM]; exact insAuth) (by rw [rM]; exact bufAuth)
    (by rw [rM, hqpay]; exact insFits) (by rw [rD, rM, hqpay]; exact totInsFits)
    (by rw [rL]; exact target.1) (by rw [rL]; exact target.2.2.2.1)
    (by rw [rL]; exact target.2.2.2.2.1)
  have hcond : ¬ (((Market.readBytes m.data).resolvedDen == 0 ||
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl == 0) = true) := by
    intro h
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact den (beq_iff_eq.mp h)
    · have := congrArg UInt64.toNat (beq_iff_eq.mp h)
      have h2 := target.2.2.2.2.2
      change 0 < (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat at h2
      rw [this] at h2
      exact absurd h2 (by decide)
  have flatCheck : ((portfolioLayout.readSlotBytes f.data idx.toNat).side == SIDE_FLAT &&
      (portfolioLayout.readSlotBytes f.data idx.toNat).rawBasis == 0) = true :=
    (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr target.2.2.2.1, beq_iff_eq.mpr target.2.2.2.2.1⟩
  have hrun : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO b.sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleClaimResolved
    refine bind_step unpack ?_
    dsimp only
    refine bind_step (bind_step (writable b (i := di) ndD wD)
      (bind_step (writable b (i := mi) ndM wM) (bind_step (writable b (i := fi) ndF wF)
        (bind_step ownD (bind_step ownM ownF))))) ?_
    refine bind_step hMarket (bind_step hPortfolio ?_)
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status preM, rfl⟩)
      (bind_step (guard (beq_iff_eq.mpr resolved)) ?_)
    refine bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId preM, rfl⟩)
      (bind_step find (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    refine bind_step linkLeg ?_
    refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side (leg idx idxLt).symm, rfl⟩)
      (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis (leg idx idxLt).symm, rfl⟩)
        (bind_step (guard flatCheck) ?_))
    refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl (leg idx idxLt).symm, rfl⟩) ?_
    refine bind_step ((Market.get_resolvedNum_ok_iff ..).mpr ⟨congrArg Market.resolvedNum preM, rfl⟩) ?_
    refine bind_step ((Market.get_resolvedDen_ok_iff ..).mpr ⟨congrArg Market.resolvedDen preM, rfl⟩) ?_
    rw [ite_eq_right hcond]
    exact bind_step runQ tailRun
  have dispatch : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    change Core.dispatch ACC_MEM_LO (serializeTx c metas [] op17Ix pid) = _
    rw [route_serialized bounds (by decide)]
    exact hrun
  have hfarr := portfolioLayout.frame_of_spanValid fspan
  have dirty : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) :=
    (frame1.weaken (fun _ h => h.elim)).trans_same (tW.weaken fun x hx => by
      rcases hx with h | h | h | h
      · have h2 : inSpan (b.dataPtr di.val) Dex.size x := h
        exact ⟨di, by decide, ndD, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h2 : inSpan (b.dataPtr mi.val) Market.size x := h
        exact ⟨mi, by decide, ndM, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h' : inSpan fp portfolioLayout.totalSize x :=
          inSpan_mono (Nat.le_refl _) (by
            have : PortfolioHeader.size.toNat ≤ portfolioLayout.totalSize.toNat := by decide
            omega) h
        have h2 : inSpan (b.dataPtr fi.val) portfolioLayout.totalSize x := h'
        exact ⟨fi, by decide, ndF, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h' := op17_leg_in_total hfarr idxLt h
        have h2 : inSpan (b.dataPtr fi.val) portfolioLayout.totalSize x := h'
        exact ⟨fi, by decide, ndF, by unfold inSpan at h2; unfold inSpanNat; omega⟩)
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ := Dex.readBytes_commitTx b rfl dirty ndD getD
    (by rw [size.1]; exact Nat.le_refl _) wD
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ := Market.readBytes_commitTx b rfl dirty ndM getM
    (by rw [size.2.1]; exact Nat.le_refl _) wM
  obtain ⟨f', hf', fOwn, fSz, _, fHdr, fSlots, _⟩ := portfolioLayout.readBytes_commitTx b rfl dirty
    ndF getF (by rw [size.2.2]; exact Nat.le_refl _) wF
  refine ⟨t, hrun, dispatch, ?_⟩
  intro post pay
  refine ⟨⟨d', m', f', hd', hm', hf', dOwn.trans owner.1, mOwn.trans owner.2.1,
    fOwn.trans owner.2.2, dSz, mSz, fSz, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [dRead, tD, rD, rM, hqpay]
  · rw [mRead, tM, rM, hqpay]
  · have fHdr' : PortfolioHeader.readBytes f'.data = PortfolioHeader.read t fp := fHdr
    rw [fHdr', tH, rH, hqpay]
  · rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
    change Leg.read t (Core.Kernels.legPtrAt fp idx) = _
    rw [tL, rL]
  · intro j hj hne
    have hjn : (UInt64.ofNat j).toNat = j := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hjne : UInt64.ofNat j ≠ idx := fun h => hne (by
      have := congrArg UInt64.toNat h
      rw [hjn] at this
      exact this)
    rw [fSlots j hj]
    change Leg.read t (Core.Kernels.legPtrAt fp (UInt64.ofNat j)) = _
    rw [tO _ (by omega) hjne,
      Leg.read_eq_of_memStackOr (pf.leg (by omega : (UInt64.ofNat j).toNat < 8)).vl frame1
        (fun _ _ h => h)]
    have := leg (UInt64.ofNat j) (by omega)
    rw [hjn] at this
    exact this
  · intro key h1 h2 h3
    apply commitTx_not_writable_eq
    simp [op17Metas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
      beq_false_of_ne (Ne.symm h3)]


section Margin

theorem mulDiv64Ceil_ok' (a b d : UInt64) (s : SvmState) (hd : 0 < d.toNat)
    (hfit : ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) < 2 ^ 64) (hSp : MathSpecs.StackRoom s 8) :
    ∃ q s', LeanSVM.Math.mulDiv64Ceil a b d s = .ok q s' ∧
      q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ Core.Kernels.Specs.StepOK s s' 8 := by
  obtain ⟨q, s', h, -⟩ := MathSpecs.mulDiv64Ceil_succeeds_full a b d s
    (fun e => by subst e; exact absurd hd (by decide)) hfit hSp
  obtain ⟨-, hq, hs⟩ := Core.Kernels.Specs.mulDiv64Ceil_step hSp h
  exact ⟨q, s', h, hq, hs⟩

theorem computeMarginWithAdlFloor_total (eff oi raw mark bps floor : UInt64) (s : SvmState)
    (hSp : MathSpecs.StackRoom s 16)
    (h1 : ((eff.toNat * mark.toNat + 1000000 - 1) / 1000000) < 2 ^ 64)
    (h2 : Core.Kernels.Specs.marginReqNat eff.toNat mark.toNat bps.toNat < 2 ^ 64)
    (h3 : Core.Kernels.Specs.marginReqNat eff.toNat mark.toNat bps.toNat + Core.Kernels.Specs.adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r s', Core.Kernels.computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s' ∧ Core.Kernels.Specs.StepOK s s' 16 := by
  unfold Core.Kernels.computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp only [he, ↓reduceIte]; rfl, StepOK.refl _ _⟩
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    have hne : eff.toNat ≠ 0 := fun e => he (by simp [UInt64.toNat_inj.mp (by rw [e]; rfl : eff.toNat = (0 : UInt64).toNat)])
    have hPS : (0 : Nat) < POS_SCALE.toNat := by decide
    have hBD : (0 : Nat) < BPS_DEN.toNat := by decide
    have e1 : (POS_SCALE.toNat = 1000000) := rfl
    have e2 : (BPS_DEN.toNat = 10000) := rfl
    obtain ⟨q1, s1, r1, hq1, hs1⟩ := mulDiv64Ceil_ok' eff mark POS_SCALE s hPS
      (by rw [e1]; exact h1) (hSp.mono (by omega))
    have hSp1 : MathSpecs.StackRoom s1 8 := StackStep.room_after (need := 8) (k := 8) hSp hs1.1
    have hmr : Core.Kernels.Specs.marginReqNat eff.toNat mark.toNat bps.toNat =
        ((q1.toNat * bps.toNat + 10000 - 1) / 10000) := by
      unfold Core.Kernels.Specs.marginReqNat
      rw [ite_eq_right hne, hq1, e1]
    obtain ⟨q2, s2, r2, hq2, hs2⟩ := mulDiv64Ceil_ok' q1 bps BPS_DEN s1 hBD
      (by rw [e2, ← hmr]; exact h2) hSp1
    have hReq : Core.Kernels.computeMarginReq eff mark bps s = .ok q2 s2 := by
      unfold Core.Kernels.computeMarginReq
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact bind_step r1 r2
    have hq2v : q2.toNat = Core.Kernels.Specs.marginReqNat eff.toNat mark.toNat bps.toNat := by
      rw [hq2, hmr, e2]
    have hadl := Core.Kernels.Specs.adlDustMargin_toNat eff oi raw
    obtain ⟨r3, hr3⟩ : ∃ r3, checkedAdd64 q2 (Core.Kernels.adlDustMargin eff oi raw) s2 = .ok r3 s2 :=
      ⟨_, checkedAdd64_succeeds _ _ s2 (by rw [hadl, hq2v]; exact h3)⟩
    refine ⟨_, s2, bind_step hReq (bind_step hr3 rfl), ?_⟩
    exact (Core.Kernels.Specs.StepOK.trans hs1 hs2).mono (by omega)

theorem effQtyCeil_total (rawB oi raw : UInt64) (s : SvmState) (hSp : MathSpecs.StackRoom s 8) :
    ∃ r s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s' ∧
      r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat
        else (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) ∧
      Core.Kernels.Specs.StepOK s s' 8 := by
  by_cases hr : raw = 0
  · refine ⟨0, s, ?_, by simp [hr], Core.Kernels.Specs.StepOK.refl _ _⟩
    unfold Core.Kernels.effQtyCeil
    simp only [hr, beq_self_eq_true, ↓reduceIte]; rfl
  · have hrb : (raw == 0) = false := beq_false_of_ne hr
    by_cases hge : oi ≥ raw
    · refine ⟨rawB, s, ?_, by simp [hr, hge], Core.Kernels.Specs.StepOK.refl _ _⟩
      unfold Core.Kernels.effQtyCeil
      simp only [hrb, hge, Bool.false_eq_true, ↓reduceIte]; rfl
    · have hlt : oi.toNat < raw.toNat := by
        exact Nat.lt_of_not_le (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
      have hpos : 0 < raw.toNat := by omega
      have hfit : (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat < 2 ^ 64 := by
        have h1 : rawB.toNat * oi.toNat + raw.toNat - 1 < raw.toNat * (rawB.toNat + 1) := by
          have : rawB.toNat * oi.toNat ≤ rawB.toNat * raw.toNat := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm raw.toNat rawB.toNat]; omega
        have h2 := Nat.div_lt_of_lt_mul h1
        have := rawB.toNat_lt
        omega
      obtain ⟨q, s', h, hq, hs⟩ := mulDiv64Ceil_ok' rawB oi raw s hpos hfit hSp
      refine ⟨q, s', ?_, by simp [hr, hge, hq], hs⟩
      unfold Core.Kernels.effQtyCeil
      simp only [hrb, hge, Bool.false_eq_true, ↓reduceIte]; exact h

open Core.Kernels.Specs in
theorem sync_total_act {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (hSp : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hQi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64)
    (hDi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
      newMarginNat L M M.mmBps < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat +
      newMarginNat L M M.imBps < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ StackStep s s' 40 := by
  have f := pf.leg hi
  suffices hs' : ∃ (b : Unit) (u : SvmState), Core.Kernels.syncLegMargins m p i curSlot s = .ok b u ∧
      StackStep s u 40 by
    obtain ⟨_, u, h, hspv⟩ := hs'
    exact ⟨u, h, hspv⟩
  unfold Core.Kernels.syncLegMargins
  dsimp only
  gL Leg.get_cachedMm_ok_iff L.cachedMm
  gL Leg.get_cachedIm_ok_iff L.cachedIm
  gL Leg.get_side_ok_iff L.side
  gL Leg.get_rawBasis_ok_iff L.rawBasis
  have hOiRd : loadU64 m (if (L.side == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) s =
      .ok (if L.side = SIDE_LONG then M.oiLong else M.oiShort) s := by
    rw [loadU64_ok_iff]; refine ⟨?_, rfl⟩; rw [← c.rm]; by_cases hL : L.side = SIDE_LONG
    · simp only [hL, ↓reduceIte, beq_self_eq_true]; rfl
    · simp only [hL, ↓reduceIte, beq_eq_false_iff_ne.mpr hL, Bool.false_eq_true]; rfl
  have hRawRd : loadU64 m (if (L.side == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) s =
      .ok (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s := by
    rw [loadU64_ok_iff]; refine ⟨?_, rfl⟩; rw [← c.rm]; by_cases hL : L.side = SIDE_LONG
    · simp only [hL, ↓reduceIte, beq_self_eq_true]; rfl
    · simp only [hL, ↓reduceIte, beq_eq_false_iff_ne.mpr hL, Bool.false_eq_true]; rfl
  refine bind_totP _ hOiRd ?_
  refine bind_totP _ hRawRd ?_
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]
    exact ⟨hs, hr⟩
  obtain ⟨eff, sA, hEffRun, hEffV, hEffStep⟩ := effQtyCeil_total L.rawBasis
    (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
    (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s (hSp.mono (by omega))
  have hEffN : eff.toNat = effNat L M := by
    rw [hEffV]; unfold effNat
    have hn : ¬ (L.side = SIDE_FLAT ∨ L.rawBasis = 0) := by
      intro h; rcases h with h | h
      · exact hs h
      · rw [h] at hr; exact absurd hr (by decide)
    rw [ite_eq_right hn]
  have hActRun : Core.Kernels.activeEffQty (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) L.rawBasis
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s = .ok eff sA := by
    unfold Core.Kernels.activeEffQty
    rw [ite_eq_left hact]; exact hEffRun
  refine bind_totP eff hActRun ?_
  have c := c.stackOnly f hEffStep.2.1
  have hSpA : MathSpecs.StackRoom sA 32 := StackStep.room_after (need := 32) (k := 8) hSp hEffStep.1
  gM Market.get_markPrice_ok_iff M.markPrice
  gM Market.get_minMm_ok_iff M.minMm
  gM Market.get_mmBps_ok_iff M.mmBps
  obtain ⟨n0, sB, hCm1, hCm1S⟩ := computeMarginWithAdlFloor_total eff
    (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
    (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.mmBps M.minMm sA
    (hSpA.mono (by omega)) (by rw [hEffN]; exact hE1) (by rw [hEffN]; exact hQm)
    (by rw [hEffN]; exact hDm)
  refine bind_totP n0 hCm1 ?_
  have c := c.stackOnly f hCm1S.2.1
  have hSpB : MathSpecs.StackRoom sB 16 := StackStep.room_after (need := 16) (k := 16) (hSpA.mono (by omega)) hCm1S.1
  gM Market.get_imBps_ok_iff M.imBps
  obtain ⟨n1, sC, hCm2, hCm2S⟩ := computeMarginWithAdlFloor_total eff
    (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
    (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.imBps M.minMm sB
    hSpB (by rw [hEffN]; exact hE1) (by rw [hEffN]; exact hQi) (by rw [hEffN]; exact hDi)
  refine bind_totP n1 hCm2 ?_
  have c := c.stackOnly f hCm2S.2.1
  have hstC : StackStep s sC 40 := by
    have h1 := hEffStep.1
    have h2 := hCm1S.1
    have h3 := hCm2S.1
    unfold StackStep at *
    omega
  have stk : ∀ u : SvmState, u.stackSp = sC.stackSp → StackStep s u 40 := fun u e => by
    unfold StackStep at *; rw [e]; exact hstC
  gH PortfolioHeader.get_totalMm_ok_iff H.totalMm
  gH PortfolioHeader.get_totalIm_ok_iff H.totalIm
  have hq0 := (computeMarginWithAdlFloor_spec (hSpA.mono (by omega)) hCm1).1
  have hq1 := (computeMarginWithAdlFloor_spec hSpB hCm2).1
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
    then M.minMm else n0) = nM
  generalize hNI : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n1 < M.minMm)) = true
    then M.minMm else n1) = nI
  have hnMv := newMargin_toNat (L := L) (M := M) (bps := M.mmBps) hEffN hq0 hNM
  have hnIv := newMargin_toNat (L := L) (M := M) (bps := M.imBps) hEffN hq1 hNI
  refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
  refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
  obtain ⟨s1, h1, sps1, c⟩ := ctx_set_PortfolioHeader_totalMm f c _
  try dsimp only at c
  refine bind_totP () h1 ?_
  obtain ⟨s2, h2, sps2, c⟩ := ctx_set_PortfolioHeader_totalIm f c _
  try dsimp only at c
  refine bind_totP () h2 ?_
  obtain ⟨s3, h3, sps3, c⟩ := ctx_set_Leg_cachedMm f c nM
  try dsimp only at c
  refine bind_totP () h3 ?_
  obtain ⟨s4, h4, sps4, c⟩ := ctx_set_Leg_cachedIm f c nI
  try dsimp only at c
  refine bind_totP () h4 ?_
  obtain ⟨s5, h5, sps5, c⟩ := ctx_set_Leg_lastRefreshSlot f c curSlot
  try dsimp only at c
  refine bind_totP () h5 ?_
  obtain ⟨s6, h6, sps6, c⟩ := ctx_set_Leg_bankruptMark f c 0
  try dsimp only at c
  refine bind_totP () h6 ?_
  gM Market.get_lastOracleSlot_ok_iff M.lastOracleSlot
  obtain ⟨s7, h7, sps7, c⟩ := ctx_set_Leg_postOracle f c (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
  try dsimp only at c
  refine bind_totP () h7 ?_
  gL Leg.get_lockedMm_ok_iff L.lockedMm
  by_cases hA : L.lockedMm > nM
  · simp only [hA, ↓reduceIte]
    have hlt := UInt64.lt_iff_toNat_lt.mp hA
    have hsub := u64_sub_toNat (x := L.lockedMm) (y := nM) (by omega)
    obtain ⟨s8, h8, sps8, c⟩ := ctx_set_Leg_lockedMm f c nM
    refine bind_totP () h8 ?_
    obtain ⟨r1, s9, h9, sps9, c⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c (L.lockedMm - nM)
      (by show (L.lockedMm - nM).toNat ≤ H.totalLockedMm.toNat; omega)
    refine bind_totP r1 h9 ?_
    obtain ⟨r2, s10, h10, sps10, c⟩ := ctx_add_PortfolioHeader_capital f c (L.lockedMm - nM)
      (by show H.capital.toNat + (L.lockedMm - nM).toNat < 2 ^ 64; omega)
    exact bind_totP r2 h10 ⟨(), s10, rfl, stk _ (by rw [sps10, sps9, sps8, sps7, sps6, sps5, sps4, sps3, sps2, sps1])⟩
  · simp only [hA, ↓reduceIte]
    by_cases hB : nM > L.lockedMm
    · simp only [hB, ↓reduceIte]
      have hlt := UInt64.lt_iff_toNat_lt.mp hB
      have hsub := u64_sub_toNat (x := nM) (y := L.lockedMm) (by omega)
      gH PortfolioHeader.get_capital_ok_iff H.capital
      generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
      have htu : tu.toNat ≤ H.capital.toNat := by
        subst hTU
        split
        · rename_i hh
          exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hh)
        · exact Nat.le_refl _
      by_cases hT : tu > 0
      · simp only [hT, ↓reduceIte]
        obtain ⟨s8, h8, sps8, c⟩ := ctx_set_PortfolioHeader_capital f c (H.capital - tu)
        refine bind_totP () h8 ?_
        obtain ⟨r1, s9, h9, sps9, c⟩ := ctx_add_PortfolioHeader_totalLockedMm f c tu
          (by show H.totalLockedMm.toNat + tu.toNat < 2 ^ 64; omega)
        refine bind_totP r1 h9 ?_
        obtain ⟨s10, h10, sps10, c⟩ := ctx_set_Leg_lockedMm f c (L.lockedMm + tu)
        exact ⟨(), s10, h10, stk _ (by rw [sps10, sps9, sps8, sps7, sps6, sps5, sps4, sps3, sps2, sps1])⟩
      · simp only [hT, ↓reduceIte]
        exact ⟨(), s7, rfl, stk _ (by rw [sps7, sps6, sps5, sps4, sps3, sps2, sps1])⟩
    · simp only [hB, ↓reduceIte]
      exact ⟨(), s7, rfl, stk _ (by rw [sps7, sps6, sps5, sps4, sps3, sps2, sps1])⟩

open Core.Kernels.Specs in
theorem sync_run_act {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (hSp : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hQi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64)
    (hDi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
      newMarginNat L M M.mmBps < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat +
      newMarginNat L M M.imBps < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ StackStep s s' 40 ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                 lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  obtain ⟨s', run, hst⟩ := sync_total_act pf hi curSlot c hSp hs hr hE1 hQm hDm hQi hDi hMm hIm hlock hcap
  obtain ⟨nM, nI, h1, h2, cs, hLF, -⟩ :=
    syncLegMargins_spec pf hi curSlot s s' c.rd c.rm c.rh c.rl hSp run
  exact ⟨s', nM, nI, run, hst, h1, h2, c.trans cs, hLF⟩

end Margin

section WdClose

/-- Wind-down OI reduction of `closeSingleLegSide` (`⌊rawB·oi/r⌋`, snapping to `oi` when `rawB = r`). -/
def wdOiRed (oi r rawB : UInt64) : UInt64 :=
  if oi = 0 ∨ r = 0 then 0 else if rawB = r then oi
  else UInt64.ofNat (rawB.toNat * oi.toNat / r.toNat)

/-- `deriveAdlU64` value. -/
def wdAdl (oi r : UInt64) : UInt64 :=
  if r = 0 ∨ oi ≥ r then ADL_ONE else UInt64.ofNat (ADL_ONE.toNat * oi.toNat / r.toNat)

/-- The `oiRed` sub-computation of `closeSingleLegSide` (verbatim). -/
def oiRedK (oi r rawB : UInt64) : SolanaM UInt64 :=
  if oi == 0 || r == 0 then pure 0
  else if rawB == r then pure oi
  else LeanSVM.Math.mulDiv64 rawB oi r

theorem wdOiRed_le (oi r rawB : UInt64) (hr : rawB.toNat ≤ r.toNat) :
    (wdOiRed oi r rawB).toNat ≤ oi.toNat := by
  unfold wdOiRed
  by_cases h1 : oi = 0 ∨ r = 0
  · rw [ite_eq_left h1]; exact Nat.zero_le _
  · rw [ite_eq_right h1]
    by_cases h2 : rawB = r
    · rw [ite_eq_left h2]; exact Nat.le_refl _
    · rw [ite_eq_right h2]
      have hrpos : 0 < r.toNat := by
        have : r ≠ 0 := fun e => h1 (Or.inr e)
        exact Nat.pos_of_ne_zero (fun e => this (UInt64.toNat_inj.mp e))
      have hq : rawB.toNat * oi.toNat / r.toNat ≤ oi.toNat :=
        Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hr)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := oi.toNat_lt; omega)]
      exact hq

theorem wdOiRed_toNat (oi r rawB : UInt64) (hr : rawB.toNat ≤ r.toNat) (h1 : ¬ (oi = 0 ∨ r = 0))
    (h2 : ¬ rawB = r) : (wdOiRed oi r rawB).toNat = rawB.toNat * oi.toNat / r.toNat := by
  unfold wdOiRed
  rw [ite_eq_right h1, ite_eq_right h2]
  have hrpos : 0 < r.toNat := by
    have : r ≠ 0 := fun e => h1 (Or.inr e)
    exact Nat.pos_of_ne_zero (fun e => this (UInt64.toNat_inj.mp e))
  have hq : rawB.toNat * oi.toNat / r.toNat ≤ oi.toNat :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hr)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := oi.toNat_lt; omega)]

theorem oiRedK_run (oi r rawB : UInt64) (s : SvmState) (hr : rawB.toNat ≤ r.toNat)
    (hSp : MathSpecs.StackRoom s 8) :
    ∃ red sA, oiRedK oi r rawB s = .ok red sA ∧ red = wdOiRed oi r rawB ∧
      Core.Kernels.Specs.StepOK s sA 8 := by
  unfold oiRedK
  by_cases h1 : (oi == 0 || r == 0) = true
  · have h1' : oi = 0 ∨ r = 0 := by
      rcases Bool.or_eq_true_iff.mp h1 with h | h
      · exact Or.inl (beq_iff_eq.mp h)
      · exact Or.inr (beq_iff_eq.mp h)
    refine ⟨0, s, by rw [ite_eq_left h1]; rfl, ?_, Core.Kernels.Specs.StepOK.refl _ _⟩
    unfold wdOiRed; rw [ite_eq_left h1']
  · have h1' : ¬ (oi = 0 ∨ r = 0) := fun h => h1 (by
      rcases h with h | h <;> simp [h])
    by_cases h2 : (rawB == r) = true
    · refine ⟨oi, s, by rw [ite_eq_right h1, ite_eq_left h2]; rfl, ?_, Core.Kernels.Specs.StepOK.refl _ _⟩
      unfold wdOiRed; rw [ite_eq_right h1', ite_eq_left (beq_iff_eq.mp h2)]
    · have h2' : ¬ rawB = r := fun h => h2 (by simp [h])
      have hrpos : 0 < r.toNat := by
        have : r ≠ 0 := fun e => h1' (Or.inr e)
        exact Nat.pos_of_ne_zero (fun e => this (UInt64.toNat_inj.mp e))
      have hq : rawB.toNat * oi.toNat / r.toNat ≤ oi.toNat :=
        Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hr)
      obtain ⟨q, sA, hrun, hqv, -, hst, hfr, -⟩ := MathSpecs.mulDiv64_succeeds_full rawB oi r s
        (fun e => by subst e; exact absurd hrpos (by decide))
        (by have := oi.toNat_lt; unfold floorMulDiv; omega) hSp
      refine ⟨q, sA, by rw [ite_eq_right h1, ite_eq_right h2]; exact hrun, ?_, ?_⟩
      · apply UInt64.toNat_inj.mp
        rw [hqv, wdOiRed_toNat oi r rawB hr h1' h2']; rfl
      · exact (Core.Kernels.Specs.mulDiv64_step hSp hrun).2.2

theorem deriveAdl_run (oi r : UInt64) (s : SvmState)
    (hSp : MathSpecs.StackRoom s 8) :
    ∃ a sB, Core.Kernels.deriveAdlU64 oi r s = .ok a sB ∧ a = wdAdl oi r ∧
      Core.Kernels.Specs.StepOK s sB 8 := by
  by_cases hc : (r == 0 || decide (oi ≥ r)) = true
  · have hc' : r = 0 ∨ oi ≥ r := by
      rcases Bool.or_eq_true_iff.mp hc with h | h
      · exact Or.inl (beq_iff_eq.mp h)
      · exact Or.inr (of_decide_eq_true h)
    refine ⟨ADL_ONE, s, ?_, ?_, Core.Kernels.Specs.StepOK.refl _ _⟩
    · unfold Core.Kernels.deriveAdlU64; rw [ite_eq_left hc]; rfl
    · unfold wdAdl; rw [ite_eq_left hc']
  · have hc' : ¬ (r = 0 ∨ oi ≥ r) := fun h => hc (by rcases h with h | h <;> simp [h])
    have hr0 : ¬ r = 0 := fun e => hc' (Or.inl e)
    have hge : ¬ oi ≥ r := fun g => hc' (Or.inr g)
    have hlt : oi.toNat < r.toNat := Nat.lt_of_not_le (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
    have hrpos : 0 < r.toNat := by omega
    unfold Core.Kernels.deriveAdlU64
    rw [ite_eq_right hc]
    have hfit : ADL_ONE.toNat * oi.toNat / r.toNat < 2 ^ 64 := by
      have : ADL_ONE.toNat * oi.toNat / r.toNat ≤ ADL_ONE.toNat := by
        apply Nat.div_le_of_le_mul
        rw [Nat.mul_comm r.toNat]; exact Nat.mul_le_mul_left _ (by omega)
      have h2 : ADL_ONE.toNat < 2 ^ 64 := ADL_ONE.toNat_lt
      omega
    obtain ⟨q, sB, hrun, hqv, -⟩ := MathSpecs.mulDiv64_succeeds_full ADL_ONE oi r s
      (fun e => hr0 e) (by unfold floorMulDiv; exact hfit) hSp
    refine ⟨q, sB, hrun, ?_, (Core.Kernels.Specs.mulDiv64_step hSp hrun).2.2⟩
    apply UInt64.toNat_inj.mp
    rw [hqv]
    unfold wdAdl
    rw [ite_eq_right hc', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfit]
    rfl

/-- The post-`oiRed` tail of `closeSingleLegSide` (wind-down branch; verbatim copy). -/
def closeWdTail (m oiOff rawOff adlOff oi r rawB red : UInt64) : SolanaM Unit := do
  let oi' ← checkedSub64 oi red
  storeU64 m oiOff oi'
  storeU64 m rawOff (r - rawB)
  let __do_lift ← Core.Kernels.deriveAdlU64 oi' (r - rawB)
  storeU64 m adlOff __do_lift

theorem close_wd_long_tail {d m p lp : Ptr} (f : Frame d m p lp) {s0 sA : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 sA d m p lp D M H L) (rawB red : UInt64)
    (hSpA : MathSpecs.StackRoom sA 8) (hle : red.toNat ≤ M.oiLong.toNat) :
    ∃ s', closeWdTail m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff
        M.oiLong M.rawBasisLong rawB red sA = .ok () s' ∧ StackStep sA s' 8 ∧
      Ctx s0 s' d m p lp D
        { M with oiLong := M.oiLong - red, rawBasisLong := M.rawBasisLong - rawB,
                 adlLong := wdAdl (M.oiLong - red) (M.rawBasisLong - rawB) } H L := by
  suffices hs : ∃ (b : Unit) (u : SvmState), closeWdTail m Market.oiLongOff Market.rawBasisLongOff
      Market.adlLongOff M.oiLong M.rawBasisLong rawB red sA = .ok b u ∧ StackStep sA u 8 ∧
      Ctx s0 u d m p lp D
        { M with oiLong := M.oiLong - red, rawBasisLong := M.rawBasisLong - rawB,
                 adlLong := wdAdl (M.oiLong - red) (M.rawBasisLong - rawB) } H L by
    obtain ⟨_, u, h, hspv, c⟩ := hs
    exact ⟨u, h, hspv, c⟩
  unfold closeWdTail
  refine bind_totP _ (checkedSub64_succeeds _ _ _ sA hle) ?_
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Market_oiLong f c (M.oiLong - red)
  refine bind_totP () h1 ?_
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Market_rawBasisLong f c1 (M.rawBasisLong - rawB)
  refine bind_totP () h2 ?_
  have hSp2 : MathSpecs.StackRoom s2 8 := by
    unfold MathSpecs.StackRoom at hSpA ⊢; rw [sp2, sp1]; exact hSpA
  obtain ⟨a, sB, hAd, hAv, hAS⟩ := deriveAdl_run (M.oiLong - red) (M.rawBasisLong - rawB) s2 hSp2
  refine bind_totP a hAd ?_
  have c3 := c2.stackOnly f hAS.2.1
  obtain ⟨s3, h3, sp3, c4⟩ := ctx_set_Market_adlLong f c3 a
  refine ⟨(), s3, h3, ?_, ?_⟩
  · have h2' := hAS.1
    unfold StackStep at *
    rw [sp3]
    rw [sp2, sp1] at h2'
    omega
  · subst hAv
    exact c4

theorem close_wd_long {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (rawB : UInt64)
    (hSp : MathSpecs.StackRoom s 16) (hr : rawB.toNat ≤ M.rawBasisLong.toNat) :
    ∃ s', Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
        Market.adlLongOff rawB true s = .ok () s' ∧ StackStep s s' 16 ∧
      Ctx s0 s' d m p lp D
        { M with oiLong := M.oiLong - wdOiRed M.oiLong M.rawBasisLong rawB,
                 rawBasisLong := M.rawBasisLong - rawB,
                 adlLong := wdAdl (M.oiLong - wdOiRed M.oiLong M.rawBasisLong rawB)
                   (M.rawBasisLong - rawB) } H L := by
  suffices hs : ∃ (b : Unit) (u : SvmState), Core.Kernels.closeSingleLegSide m Market.oiLongOff
      Market.rawBasisLongOff Market.adlLongOff rawB true s = .ok b u ∧ StackStep s u 16 ∧
      Ctx s0 u d m p lp D
        { M with oiLong := M.oiLong - wdOiRed M.oiLong M.rawBasisLong rawB,
                 rawBasisLong := M.rawBasisLong - rawB,
                 adlLong := wdAdl (M.oiLong - wdOiRed M.oiLong M.rawBasisLong rawB)
                   (M.rawBasisLong - rawB) } H L by
    obtain ⟨_, u, h, hspv, c⟩ := hs
    exact ⟨u, h, hspv, c⟩
  unfold Core.Kernels.closeSingleLegSide
  ldM M.oiLong
  ldM M.rawBasisLong
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine bind_totP _ (checkedSub64_succeeds _ _ _ s hr) ?_
  have hSp8 : MathSpecs.StackRoom s 8 := hSp.mono (by omega)
  by_cases h1 : (M.oiLong == 0 || M.rawBasisLong == 0) = true
  · have h1' : M.oiLong = 0 ∨ M.rawBasisLong = 0 := by
      rcases Bool.or_eq_true_iff.mp h1 with h | h
      · exact Or.inl (beq_iff_eq.mp h)
      · exact Or.inr (beq_iff_eq.mp h)
    have hv : (0 : UInt64) = wdOiRed M.oiLong M.rawBasisLong rawB := by
      unfold wdOiRed; rw [ite_eq_left h1']
    obtain ⟨s', ht, hst, c'⟩ := close_wd_long_tail f c rawB 0 hSp8 (Nat.zero_le _)
    rw [ite_eq_left h1]
    refine ⟨(), s', bind_step (a := (0 : UInt64)) rfl ht, ?_, ?_⟩
    · unfold StackStep at *; omega
    · rw [← hv]; exact c'
  · have h1' : ¬ (M.oiLong = 0 ∨ M.rawBasisLong = 0) := fun h => h1 (by
      rcases h with h | h <;> simp [h])
    rw [ite_eq_right h1]
    by_cases h2 : (rawB == M.rawBasisLong) = true
    · have hv : M.oiLong = wdOiRed M.oiLong M.rawBasisLong rawB := by
        unfold wdOiRed; rw [ite_eq_right h1', ite_eq_left (beq_iff_eq.mp h2)]
      obtain ⟨s', ht, hst, c'⟩ := close_wd_long_tail f c rawB M.oiLong hSp8 (Nat.le_refl _)
      rw [ite_eq_left h2]
      refine ⟨(), s', bind_step (a := M.oiLong) rfl ht, ?_, ?_⟩
      · unfold StackStep at *; omega
      · rw [← hv]; exact c'
    · rw [ite_eq_right h2]
      have h2' : ¬ rawB = M.rawBasisLong := fun h => h2 (by simp [h])
      have hrpos : 0 < M.rawBasisLong.toNat := by
        have : M.rawBasisLong ≠ 0 := fun e => h1' (Or.inr e)
        exact Nat.pos_of_ne_zero (fun e => this (UInt64.toNat_inj.mp e))
      have hq : rawB.toNat * M.oiLong.toNat / M.rawBasisLong.toNat ≤ M.oiLong.toNat :=
        Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hr)
      obtain ⟨q, sA, hrun, hqv, -, hst, hfr, -⟩ := MathSpecs.mulDiv64_succeeds_full rawB M.oiLong
        M.rawBasisLong s (fun e => h1' (Or.inr e))
        (by have := M.oiLong.toNat_lt; unfold floorMulDiv; omega) hSp8
      have hOS := (Core.Kernels.Specs.mulDiv64_step hSp8 hrun).2.2
      have hv : q = wdOiRed M.oiLong M.rawBasisLong rawB := by
        apply UInt64.toNat_inj.mp
        rw [hqv, wdOiRed_toNat M.oiLong M.rawBasisLong rawB hr h1' h2']; rfl
      have hSpA : MathSpecs.StackRoom sA 8 := StackStep.room_after (need := 8) (k := 8) hSp hOS.1
      have cA := c.stackOnly f hOS.2.1
      have hle : q.toNat ≤ M.oiLong.toNat := by rw [hqv]; exact hq
      obtain ⟨s', ht, hst2, c'⟩ := close_wd_long_tail f cA rawB q hSpA hle
      refine ⟨(), s', bind_step hrun ht, ?_, ?_⟩
      · have h3 := hOS.1
        unfold StackStep at *; omega
      · rw [← hv]; exact c'

theorem close_wd_short_tail {d m p lp : Ptr} (f : Frame d m p lp) {s0 sA : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 sA d m p lp D M H L) (rawB red : UInt64)
    (hSpA : MathSpecs.StackRoom sA 8) (hle : red.toNat ≤ M.oiShort.toNat) :
    ∃ s', closeWdTail m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff
        M.oiShort M.rawBasisShort rawB red sA = .ok () s' ∧ StackStep sA s' 8 ∧
      Ctx s0 s' d m p lp D
        { M with oiShort := M.oiShort - red, rawBasisShort := M.rawBasisShort - rawB,
                 adlShort := wdAdl (M.oiShort - red) (M.rawBasisShort - rawB) } H L := by
  suffices hs : ∃ (b : Unit) (u : SvmState), closeWdTail m Market.oiShortOff Market.rawBasisShortOff
      Market.adlShortOff M.oiShort M.rawBasisShort rawB red sA = .ok b u ∧ StackStep sA u 8 ∧
      Ctx s0 u d m p lp D
        { M with oiShort := M.oiShort - red, rawBasisShort := M.rawBasisShort - rawB,
                 adlShort := wdAdl (M.oiShort - red) (M.rawBasisShort - rawB) } H L by
    obtain ⟨_, u, h, hspv, c⟩ := hs
    exact ⟨u, h, hspv, c⟩
  unfold closeWdTail
  refine bind_totP _ (checkedSub64_succeeds _ _ _ sA hle) ?_
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Market_oiShort f c (M.oiShort - red)
  refine bind_totP () h1 ?_
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Market_rawBasisShort f c1 (M.rawBasisShort - rawB)
  refine bind_totP () h2 ?_
  have hSp2 : MathSpecs.StackRoom s2 8 := by
    unfold MathSpecs.StackRoom at hSpA ⊢; rw [sp2, sp1]; exact hSpA
  obtain ⟨a, sB, hAd, hAv, hAS⟩ := deriveAdl_run (M.oiShort - red) (M.rawBasisShort - rawB) s2 hSp2
  refine bind_totP a hAd ?_
  have c3 := c2.stackOnly f hAS.2.1
  obtain ⟨s3, h3, sp3, c4⟩ := ctx_set_Market_adlShort f c3 a
  refine ⟨(), s3, h3, ?_, ?_⟩
  · have h2' := hAS.1
    unfold StackStep at *
    rw [sp3]
    rw [sp2, sp1] at h2'
    omega
  · subst hAv
    exact c4

theorem close_wd_short {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (rawB : UInt64)
    (hSp : MathSpecs.StackRoom s 16) (hr : rawB.toNat ≤ M.rawBasisShort.toNat) :
    ∃ s', Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
        Market.adlShortOff rawB true s = .ok () s' ∧ StackStep s s' 16 ∧
      Ctx s0 s' d m p lp D
        { M with oiShort := M.oiShort - wdOiRed M.oiShort M.rawBasisShort rawB,
                 rawBasisShort := M.rawBasisShort - rawB,
                 adlShort := wdAdl (M.oiShort - wdOiRed M.oiShort M.rawBasisShort rawB)
                   (M.rawBasisShort - rawB) } H L := by
  suffices hs : ∃ (b : Unit) (u : SvmState), Core.Kernels.closeSingleLegSide m Market.oiShortOff
      Market.rawBasisShortOff Market.adlShortOff rawB true s = .ok b u ∧ StackStep s u 16 ∧
      Ctx s0 u d m p lp D
        { M with oiShort := M.oiShort - wdOiRed M.oiShort M.rawBasisShort rawB,
                 rawBasisShort := M.rawBasisShort - rawB,
                 adlShort := wdAdl (M.oiShort - wdOiRed M.oiShort M.rawBasisShort rawB)
                   (M.rawBasisShort - rawB) } H L by
    obtain ⟨_, u, h, hspv, c⟩ := hs
    exact ⟨u, h, hspv, c⟩
  unfold Core.Kernels.closeSingleLegSide
  ldM M.oiShort
  ldM M.rawBasisShort
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine bind_totP _ (checkedSub64_succeeds _ _ _ s hr) ?_
  have hSp8 : MathSpecs.StackRoom s 8 := hSp.mono (by omega)
  by_cases h1 : (M.oiShort == 0 || M.rawBasisShort == 0) = true
  · have h1' : M.oiShort = 0 ∨ M.rawBasisShort = 0 := by
      rcases Bool.or_eq_true_iff.mp h1 with h | h
      · exact Or.inl (beq_iff_eq.mp h)
      · exact Or.inr (beq_iff_eq.mp h)
    have hv : (0 : UInt64) = wdOiRed M.oiShort M.rawBasisShort rawB := by
      unfold wdOiRed; rw [ite_eq_left h1']
    obtain ⟨s', ht, hst, c'⟩ := close_wd_short_tail f c rawB 0 hSp8 (Nat.zero_le _)
    rw [ite_eq_left h1]
    refine ⟨(), s', bind_step (a := (0 : UInt64)) rfl ht, ?_, ?_⟩
    · unfold StackStep at *; omega
    · rw [← hv]; exact c'
  · have h1' : ¬ (M.oiShort = 0 ∨ M.rawBasisShort = 0) := fun h => h1 (by
      rcases h with h | h <;> simp [h])
    rw [ite_eq_right h1]
    by_cases h2 : (rawB == M.rawBasisShort) = true
    · have hv : M.oiShort = wdOiRed M.oiShort M.rawBasisShort rawB := by
        unfold wdOiRed; rw [ite_eq_right h1', ite_eq_left (beq_iff_eq.mp h2)]
      obtain ⟨s', ht, hst, c'⟩ := close_wd_short_tail f c rawB M.oiShort hSp8 (Nat.le_refl _)
      rw [ite_eq_left h2]
      refine ⟨(), s', bind_step (a := M.oiShort) rfl ht, ?_, ?_⟩
      · unfold StackStep at *; omega
      · rw [← hv]; exact c'
    · rw [ite_eq_right h2]
      have h2' : ¬ rawB = M.rawBasisShort := fun h => h2 (by simp [h])
      have hrpos : 0 < M.rawBasisShort.toNat := by
        have : M.rawBasisShort ≠ 0 := fun e => h1' (Or.inr e)
        exact Nat.pos_of_ne_zero (fun e => this (UInt64.toNat_inj.mp e))
      have hq : rawB.toNat * M.oiShort.toNat / M.rawBasisShort.toNat ≤ M.oiShort.toNat :=
        Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hr)
      obtain ⟨q, sA, hrun, hqv, -, hst, hfr, -⟩ := MathSpecs.mulDiv64_succeeds_full rawB M.oiShort
        M.rawBasisShort s (fun e => h1' (Or.inr e))
        (by have := M.oiShort.toNat_lt; unfold floorMulDiv; omega) hSp8
      have hOS := (Core.Kernels.Specs.mulDiv64_step hSp8 hrun).2.2
      have hv : q = wdOiRed M.oiShort M.rawBasisShort rawB := by
        apply UInt64.toNat_inj.mp
        rw [hqv, wdOiRed_toNat M.oiShort M.rawBasisShort rawB hr h1' h2']; rfl
      have hSpA : MathSpecs.StackRoom sA 8 := StackStep.room_after (need := 8) (k := 8) hSp hOS.1
      have cA := c.stackOnly f hOS.2.1
      have hle : q.toNat ≤ M.oiShort.toNat := by rw [hqv]; exact hq
      obtain ⟨s', ht, hst2, c'⟩ := close_wd_short_tail f cA rawB q hSpA hle
      refine ⟨(), s', bind_step hrun ht, ?_, ?_⟩
      · have h3 := hOS.1
        unfold StackStep at *; omega
      · rw [← hv]; exact c'

/-- Market record after a wind-down `closeSingleLegSide` of `rawB` on `side`. -/
def closeWdM (M : Market) (side : UInt8) (rawB : UInt64) : Market :=
  if side = SIDE_LONG then
    { M with oiLong := M.oiLong - wdOiRed M.oiLong M.rawBasisLong rawB,
             rawBasisLong := M.rawBasisLong - rawB,
             adlLong := wdAdl (M.oiLong - wdOiRed M.oiLong M.rawBasisLong rawB)
               (M.rawBasisLong - rawB) }
  else
    { M with oiShort := M.oiShort - wdOiRed M.oiShort M.rawBasisShort rawB,
             rawBasisShort := M.rawBasisShort - rawB,
             adlShort := wdAdl (M.oiShort - wdOiRed M.oiShort M.rawBasisShort rawB)
               (M.rawBasisShort - rawB) }

theorem close_wd_run {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64)
    (hSp : MathSpecs.StackRoom s 16)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
      else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB true) s
        = .ok () s' ∧ StackStep s s' 16 ∧ Ctx s0 s' d m p lp D (closeWdM M side rawB) H L := by
  by_cases hl : side = SIDE_LONG
  · have hb : (side == SIDE_LONG) = true := beq_iff_eq.mpr hl
    rw [ite_eq_left hb]
    simp only [hl, ↓reduceIte] at hr
    obtain ⟨s', h, hspv, c'⟩ := close_wd_long f c rawB hSp hr
    exact ⟨s', h, hspv, by unfold closeWdM; rw [ite_eq_left hl]; exact c'⟩
  · have hb : ¬ (side == SIDE_LONG) = true := fun e => hl (beq_iff_eq.mp e)
    rw [ite_eq_right hb]
    simp only [hl, ↓reduceIte] at hr
    obtain ⟨s', h, hspv, c'⟩ := close_wd_short f c rawB hSp hr
    exact ⟨s', h, hspv, by unfold closeWdM; rw [ite_eq_right hl]; exact c'⟩

end WdClose

section Settle

theorem realizeWinner_winddown (d m p : Ptr) (pp : UInt64) (s : SvmState) {M : Market}
    (hM : Market.read s m = M) (hSt : M.status = STATUS_WINDDOWN) :
    Core.Kernels.realizeWinnerPnl d m p pp s = .ok pp s := by
  unfold Core.Kernels.realizeWinnerPnl
  by_cases hp : (pp == 0) = true
  · rw [ite_eq_left hp]
    have : pp = 0 := beq_iff_eq.mp hp
    subst this; rfl
  · rw [ite_eq_right hp]
    refine bind_step ((Market.get_realizedPool_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    refine bind_step ((Market.get_totalPosPnl_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    have hne : ((Market.read s m).status != STATUS_ACTIVE) = true := by
      rw [hM, hSt]; decide
    rw [ite_eq_left hne]
    rfl

open Core.Kernels.Specs in
theorem tailK_run_win {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot pp r0 : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (hSp : MathSpecs.StackRoom s 40) (hSt : M.status = STATUS_WINDDOWN)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hQi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64)
    (hDi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
      newMarginNat L M M.mmBps < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat +
      newMarginNat L M M.imBps < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      tailK d m p i curSlot pp r0 s = .ok r0 s' ∧ StackStep s s' 40 ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { { L with posPnl := pp } with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                                       postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                                       lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  have hRW := realizeWinner_winddown d m p pp s c.rm hSt
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_posPnl f c pp
  obtain ⟨s', nM, nI, hrun, hst, a1, a2, cs, hLF⟩ := sync_run_act pf hi curSlot c1
    (by unfold MathSpecs.StackRoom at hSp ⊢; rw [sp1]; exact hSp) hs hr hE1 hQm hDm hQi hDi
    hMm hIm hlock hcap
  refine ⟨s', nM, nI, ?_, ?_, a1, a2, cs, hLF⟩
  · unfold tailK
    exact bind_step hRW (bind_step h1 (bind_step hrun rfl))
  · unfold StackStep at *
    rw [sp1] at hst
    exact hst

theorem mulDiv64Sat_total (a b d : UInt64) (s : SvmState) (hd : 0 < d.toNat)
    (hSp : MathSpecs.StackRoom s 8) :
    ∃ q s', Core.Kernels.mulDiv64Sat a b d s = .ok q s' ∧
      q.toNat = min (2 ^ 64 - 1) (a.toNat * b.toNat / d.toNat) ∧ Core.Kernels.Specs.StepOK s s' 8 := by
  unfold Core.Kernels.mulDiv64Sat
  by_cases hc : Core.Kernels.mulHi64 a b ≥ d
  · have := Core.Kernels.Specs.mulHi_ge hd hc
    refine ⟨0xFFFFFFFFFFFFFFFF, s, by simp only [hc, ↓reduceIte]; rfl, ?_, Core.Kernels.Specs.StepOK.refl _ _⟩
    have e : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
    omega
  · have hlt := Core.Kernels.Specs.mulHi_lt (by simpa using hc)
    obtain ⟨q, s', h, hq, -⟩ := MathSpecs.mulDiv64_succeeds_full a b d s
      (fun e => by subst e; exact absurd hd (by decide)) (by unfold floorMulDiv; exact hlt) hSp
    refine ⟨q, s', by simp only [hc, ↓reduceIte]; exact h, ?_, (Core.Kernels.Specs.mulDiv64_step hSp h).2.2⟩
    rw [hq]; unfold floorMulDiv; omega

theorem ctx_set_Market_totalPosPnl {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) :
    ∃ s', Market.set_totalPosPnl m v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with totalPosPnl := v } H L := by
  obtain ⟨s', hk⟩ : ∃ s', Market.set_totalPosPnl m v s = .ok () s' :=
    ⟨_, (storeU64_ok_iff _ _ _ () _ _).mpr rfl⟩
  obtain ⟨r, w⟩ := Market.read_after_set_totalPosPnl _ _ _ _ f.vm hk
  rw [c.rm] at r
  exact ⟨s', hk, by rw [(storeU64_ok_iff _ _ _ () _ _).mp hk]; try rfl, c.wM f (by decide) (by decide) r w⟩

theorem creditSatGain_run {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (posPnl rawGain : UInt64) :
    ∃ r s', Core.Kernels.creditSatGain m posPnl rawGain s = .ok r s' ∧
      r = posPnl + Core.Kernels.satAddGain rawGain posPnl M.totalPosPnl ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D
        { M with totalPosPnl := M.totalPosPnl + Core.Kernels.satAddGain rawGain posPnl M.totalPosPnl } H L := by
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Market_totalPosPnl f c
    (M.totalPosPnl + Core.Kernels.satAddGain rawGain posPnl M.totalPosPnl)
  refine ⟨_, s1, ?_, rfl, sp1, c1⟩
  unfold Core.Kernels.creditSatGain
  exact bind_step ((Market.get_totalPosPnl_ok_iff ..).mpr ⟨by rw [← c.rm], rfl⟩) (bind_step h1 rfl)

open Core.Kernels.Specs in
theorem finK_run_win {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot kS pp : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (hSp : MathSpecs.StackRoom s 40) (hSt : M.status = STATUS_WINDDOWN)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hQi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64)
    (hDi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
      newMarginNat L M M.mmBps < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat +
      newMarginNat L M M.imBps < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      finK d m p i curSlot kS pp 0 s = .ok 0 s' ∧ StackStep s s' 40 ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { { { L with entryK := kS } with posPnl := pp } with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                                                             postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                                                             lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_entryK f c kS
  obtain ⟨s', nM, nI, hrun, hst, a1, a2, cs, hLF⟩ := tailK_run_win pf hi curSlot pp 0 c1
    (by unfold MathSpecs.StackRoom at hSp ⊢; rw [sp1]; exact hSp) hSt hs hr hE1 hQm hDm hQi hDi
    hMm hIm hlock hcap
  refine ⟨s', nM, nI, ?_, ?_, a1, a2, cs, hLF⟩
  · unfold finK
    exact bind_step h1 hrun
  · unfold StackStep at *
    rw [sp1] at hst
    exact hst

theorem effNat_totPnl (L : Leg) (M : Market) (v : UInt64) :
    effNat L { M with totalPosPnl := v } = effNat L M := by
  unfold effNat; rfl

theorem newMarginNat_totPnl (L : Leg) (M : Market) (v bps : UInt64) :
    newMarginNat L { M with totalPosPnl := v } bps = newMarginNat L M bps := by
  unfold newMarginNat effNat; rfl

/-- The side's `kSide` seen by a leg. -/
def kSideOf (L : Leg) (M : Market) : UInt64 := if L.side = SIDE_LONG then M.kLong else M.kShort

/-- Raw (saturating) gain `⌊rawBasis · (kSide - entryK) / (POS_SCALE·K_SCALE)⌋` of a winning leg. -/
def winRawGain (L : Leg) (M : Market) : UInt64 :=
  UInt64.ofNat (min (2 ^ 64 - 1) (L.rawBasis.toNat * (kSideOf L M - L.entryK).toNat /
    (POS_SCALE * K_SCALE).toNat))

/-- Saturated gain credited to `posPnl` and `totalPosPnl` (`0` when `entryK = kSide`). -/
def winGain (L : Leg) (M : Market) : UInt64 :=
  if kSideOf L M > L.entryK then Core.Kernels.satAddGain (winRawGain L M) L.posPnl M.totalPosPnl else 0


open Core.Kernels.Specs in
theorem settle_win_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (hSp : MathSpecs.StackRoom s 48) (hSt : M.status = STATUS_WINDDOWN)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : L.entryK ≤ kSideOf L M)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hQi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64)
    (hDi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
      newMarginNat L M M.mmBps < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat +
      newMarginNat L M M.imBps < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.settleAndRefreshLeg d m p i curSlot true s = .ok 0 s' ∧ StackStep s s' 48 ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D
        { M with totalPosPnl := M.totalPosPnl + winGain L M }
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { { { L with entryK := kSideOf L M } with posPnl := L.posPnl + winGain L M } with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                                                                                          postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                                                                                          lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  suffices hq : ∃ (b : UInt64) (u : SvmState), Core.Kernels.settleAndRefreshLeg d m p i curSlot true s = .ok b u ∧
      b = 0 ∧ StackStep s u 48 ∧ ∃ (nM nI : UInt64),
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 u d m p (Core.Kernels.legPtrAt p i) D
        { M with totalPosPnl := M.totalPosPnl + winGain L M }
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { { { L with entryK := kSideOf L M } with posPnl := L.posPnl + winGain L M } with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                                                                                          postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                                                                                          lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm by
    obtain ⟨b, u, h, rfl, st, nM, nI, rest⟩ := hq
    exact ⟨u, nM, nI, h, st, rest⟩

  unfold Core.Kernels.settleAndRefreshLeg
  dsimp only
  qL Leg.get_side_ok_iff L.side
  qL Leg.get_rawBasis_ok_iff L.rawBasis
  qL Leg.get_posPnl_ok_iff L.posPnl
  have hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]
    exact ⟨hs, hr⟩
  rw [ite_eq_left hc]
  have hld : loadU64 m (if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) s =
      .ok (kSideOf L M) s := by
    unfold kSideOf
    by_cases hL : L.side = SIDE_LONG
    · have hb : (L.side == SIDE_LONG) = true := beq_iff_eq.mpr hL
      rw [ite_eq_left hb, ite_eq_left hL]
      exact (loadU64_ok_iff ..).mpr ⟨by rw [← c.rm]; rfl, rfl⟩
    · have hb : ¬ (L.side == SIDE_LONG) = true := fun e => hL (beq_iff_eq.mp e)
      rw [ite_eq_right hb, ite_eq_right hL]
      exact (loadU64_ok_iff ..).mpr ⟨by rw [← c.rm]; rfl, rfl⟩
  refine bind_totQ (kSideOf L M) hld ?_
  qL Leg.get_entryK_ok_iff L.entryK
  have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by unfold POS_SCALE K_SCALE; decide
  by_cases hg : kSideOf L M > L.entryK
  · rw [ite_eq_left hg]
    obtain ⟨rg, sA, hrg, hrgv, hrgS⟩ := mulDiv64Sat_total L.rawBasis (kSideOf L M - L.entryK)
      (POS_SCALE * K_SCALE) s hdPos (hSp.mono (by omega))
    refine bind_totQ rg hrg ?_
    have cA := c.stackOnly f hrgS.2.1
    obtain ⟨pn, sB, hcs, hpn, spB, cB⟩ := creditSatGain_run f cA L.posPnl rg
    refine bind_totQ pn hcs ?_
    have hSpB : MathSpecs.StackRoom sB 40 := by
      have := StackStep.room_after (need := 40) (k := 8) (hSp.mono (by omega)) hrgS.1
      unfold MathSpecs.StackRoom at this ⊢; rw [spB]; exact this
    obtain ⟨s', nM, nI, hfin, hst, a1, a2, cs, hLF⟩ := finK_run_win pf hi curSlot (kSideOf L M) pn cB
      hSpB hSt hs hr (by rw [effNat_totPnl]; exact hE1) (by rw [effNat_totPnl]; exact hQm)
      (by rw [effNat_totPnl]; exact hDm) (by rw [effNat_totPnl]; exact hQi)
      (by rw [effNat_totPnl]; exact hDi) (by rw [newMarginNat_totPnl]; exact hMm)
      (by rw [newMarginNat_totPnl]; exact hIm) hlock hcap
    have hrgEq : rg = winRawGain L M := by
      apply UInt64.toNat_inj.mp
      rw [hrgv]; unfold winRawGain
      have hmin : min (2 ^ 64 - 1) (L.rawBasis.toNat * (kSideOf L M - L.entryK).toNat /
          (POS_SCALE * K_SCALE).toNat) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hmin]
    have hwin : winGain L M = Core.Kernels.satAddGain rg L.posPnl M.totalPosPnl := by
      unfold winGain; rw [ite_eq_left hg, hrgEq]
    refine ⟨0, s', hfin, rfl, ?_, nM, nI, a1.trans (newMarginNat_totPnl _ _ _ _),
      a2.trans (newMarginNat_totPnl _ _ _ _), ?_, hLF⟩
    · have h1 := hrgS.1
      unfold StackStep at *
      rw [spB] at hst
      omega
    · rw [hwin]; subst hpn; exact cs
  · have n2 : ¬ (L.entryK > kSideOf L M) := fun h =>
      absurd (UInt64.le_iff_toNat_le.mp hk) (Nat.not_le.mpr (UInt64.lt_iff_toNat_lt.mp h))
    rw [ite_eq_right hg, ite_eq_right n2]
    obtain ⟨s', nM, nI, hfin, hst, a1, a2, cs, hLF⟩ := finK_run_win pf hi curSlot (kSideOf L M) L.posPnl c
      (hSp.mono (by omega)) hSt hs hr hE1 hQm hDm hQi hDi hMm hIm hlock hcap
    have hw0 : winGain L M = 0 := by unfold winGain; rw [ite_eq_right hg]
    refine ⟨0, s', hfin, rfl, ?_, nM, nI, a1, a2, ?_, hLF⟩
    · unfold StackStep at *; omega
    · rw [hw0]
      have e : ∀ x : UInt64, x + 0 = x := fun x => by simp
      rw [e, e]
      exact cs

open Core.Kernels.Specs in
theorem settle_win_run' {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (hSp : MathSpecs.StackRoom s 48) (hSt : M.status = STATUS_WINDDOWN)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : L.entryK ≤ kSideOf L M)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hQi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64)
    (hDi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
      newMarginNat L M M.mmBps < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat +
      newMarginNat L M M.imBps < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (s' : SvmState) (nM nI : UInt64) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg),
      Core.Kernels.settleAndRefreshLeg d m p i curSlot true s = .ok 0 s' ∧ StackStep s s' 48 ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M1 H1 L1 ∧
      M1 = { M with totalPosPnl := M.totalPosPnl + winGain L M } ∧
      H1 = { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                    totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                    capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                    totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 } ∧
      L1 = { { { L with entryK := kSideOf L M } with posPnl := L.posPnl + winGain L M } with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                                                                                             postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                                                                                             lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  obtain ⟨s', nM, nI, h1, h2, h3, h4, h5, h6⟩ := settle_win_run pf hi curSlot c hSp hSt hs hr hk hE1 hQm hDm
    hQi hDi hMm hIm hlock hcap
  exact ⟨s', nM, nI, _, _, _, h1, h2, h3, h4, h5, rfl, rfl, rfl, h6⟩

end Settle

section Op13Gen

/-- The leg record after `ClearDeadLeg` flattens it and the flat margin sync runs (`lk` = its `lockedMm`). -/
def flatLeg (L : Leg) (curSlot : UInt64) (M : Market) (lk : UInt64) : Leg :=
  { { { L with side := SIDE_FLAT } with rawBasis := 0 } with cachedMm := 0, cachedIm := 0, lastRefreshSlot := curSlot, bankruptMark := 0, postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0), lockedMm := lk }

theorem closeWdM_minMm (M : Market) (side : UInt8) (rawB : UInt64) :
    (closeWdM M side rawB).minMm = M.minMm := by
  unfold closeWdM; split <;> rfl

theorem closeWdM_lastOracleSlot (M : Market) (side : UInt8) (rawB : UInt64) :
    (closeWdM M side rawB).lastOracleSlot = M.lastOracleSlot := by
  unfold closeWdM; split <;> rfl

theorem closeWdM_activeLegs (M : Market) (side : UInt8) (rawB : UInt64) :
    (closeWdM M side rawB).activeLegs = M.activeLegs := by
  unfold closeWdM; split <;> rfl

open Core.Kernels in
theorem op13_tail_gen {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s d m p (legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 56)
    (act : L.active ≠ 0)
    (hr : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hn : 0 < M.activeLegs.toNat)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ post, (do
        if L.side == SIDE_LONG then
          closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff L.rawBasis true
        else
          closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff L.rawBasis true
        Leg.set_side (legPtrAt p i) SIDE_FLAT
        Leg.set_rawBasis (legPtrAt p i) 0
        let _ ← Market.sub_activeLegs m 1
        syncLegMargins m p i curSlot
        freeLegIfEmpty p i : SolanaM Unit) s = .ok () post ∧
      Dex.read post d = D ∧
      Market.read post m = { closeWdM M L.side L.rawBasis with activeLegs := M.activeLegs - 1 } ∧
      PortfolioHeader.read post p =
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + 0
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + 0
                 capital := (lockRebal L.lockedMm 0 H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm 0 H.capital H.totalLockedMm).2.2 } ∧
      (L.posPnl = 0 → Leg.read post (legPtrAt p i) = zeroLeg) ∧
      (L.posPnl ≠ 0 → Leg.read post (legPtrAt p i) = flatLeg L curSlot M
        (lockRebal L.lockedMm 0 H.capital H.totalLockedMm).1) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read post (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
      MemStackOr s post (Op17Wall d m p (legPtrAt p i)) ∧
      LockFacts L.lockedMm 0 H.capital H.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨s1, h1, sp1, c1⟩ := close_wd_run f c L.side L.rawBasis (hSp.mono (by omega)) hr
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_side f c1 SIDE_FLAT
  obtain ⟨s3, h3, sp3, c3⟩ := ctx_set_Leg_rawBasis f c2 0
  obtain ⟨r4, s4, h4, sp4, c4⟩ := ctx_sub_Market_activeLegs f c3 1
    (by rw [closeWdM_activeLegs]; show 1 ≤ M.activeLegs.toNat; omega)
  have hSp5 : MathSpecs.StackRoom s4 40 := by
    have := StackStep.room_after (need := 40) (k := 16) hSp sp1
    unfold MathSpecs.StackRoom at this ⊢
    rw [sp4, sp3, sp2]; exact this
  obtain ⟨s5, nM, nI, hrun, spr, a1, a2, hflat, cs, hLF⟩ := sync_run pf hi curSlot c4 hSp5 (Or.inl rfl)
    (by show _ + (closeWdM M L.side L.rawBasis).minMm.toNat < _; rw [closeWdM_minMm]; exact hMm)
    (by show _ + (closeWdM M L.side L.rawBasis).minMm.toNat < _; rw [closeWdM_minMm]; exact hIm)
    hlock hcap
  obtain ⟨hn0, hi0⟩ := hflat rfl
  subst hn0 hi0
  obtain ⟨s6, h6⟩ := op17_freeLeg_total p i s5
  obtain ⟨w7, z7, nz7, o7, hh7, dd7, mm7⟩ := freeLegIfEmpty_spec pf i hi _ s6 h6
  have rl := cs.rl
  have wall5 := op17_wall_of_ctx f cs
  have full7 : MemStackOr s5 s6 (Op17Wall d m p (legPtrAt p i)) :=
    MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) w7
  have hrest : (do
        Leg.set_side (legPtrAt p i) SIDE_FLAT
        Leg.set_rawBasis (legPtrAt p i) 0
        let _ ← Market.sub_activeLegs m 1
        syncLegMargins m p i curSlot
        freeLegIfEmpty p i : SolanaM Unit) s1 = .ok () s6 :=
    bind_step h2 (bind_step h3 (bind_step h4 (bind_step hrun h6)))
  have hall : (do
        if L.side == SIDE_LONG then
          closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff L.rawBasis true
        else
          closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff L.rawBasis true
        Leg.set_side (legPtrAt p i) SIDE_FLAT
        Leg.set_rawBasis (legPtrAt p i) 0
        let _ ← Market.sub_activeLegs m 1
        syncLegMargins m p i curSlot
        freeLegIfEmpty p i : SolanaM Unit) s = .ok () s6 := by
    by_cases hb : (L.side == SIDE_LONG) = true
    · rw [ite_eq_left hb] at h1 ⊢
      exact bind_step h1 hrest
    · rw [ite_eq_right hb] at h1 ⊢
      exact bind_step h1 hrest
  refine ⟨s6, hall, ?_, ?_, ?_, fun hp => z7 (by rw [rl]; exact ⟨act, rfl, rfl, hp, lockRebal_zero_fst _ _ _⟩),
    fun hp => ?_, ?_, MemStackOr.trans_same wall5 full7, hLF⟩
  · rw [dd7, cs.rd]
  · rw [mm7, cs.rm, closeWdM_activeLegs]
  · rw [hh7, cs.rh]
  · have hnc : ¬ ((Leg.read s5 (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s5 (legPtrAt p i)).side = SIDE_FLAT ∧
        (Leg.read s5 (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s5 (legPtrAt p i)).posPnl = 0 ∧
        (Leg.read s5 (legPtrAt p i)).lockedMm = 0) := fun h =>
      hp (by have := h.2.2.2.1; rw [rl] at this; exact this)
    rw [nz7 hnc, rl]
    simp only [flatLeg, closeWdM_lastOracleSlot]
  · intro j hj hne
    rw [o7 j hj hne]
    exact Ctx.other_leg pf hi hj (Ne.symm hne) cs

theorem newMarginNat_ge_minMm (L : Leg) (M : Market) (bps : UInt64) (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) : M.minMm.toNat ≤ newMarginNat L M bps := by
  unfold newMarginNat
  dsimp only
  by_cases h : marginAdlFloorNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat M.markPrice.toNat bps.toNat
      M.minMm.toNat < M.minMm.toNat
  · rw [ite_eq_left ⟨⟨hs, hr⟩, h⟩]; exact Nat.le_refl _
  · rw [ite_eq_right (fun hh => h hh.2)]; omega

open Core.Kernels.Specs in
theorem hdr_final' (H : PortfolioHeader) (Lm Li lk nM nI : UInt64)
    (hMm : (if H.totalMm ≥ Lm then H.totalMm - Lm else 0).toNat + nM.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ Li then H.totalIm - Li else 0).toNat + nI.toNat < 2 ^ 64)
    (hlock : lk.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (hLF1 : LockFacts lk nM H.capital H.totalLockedMm)
    (hLF2 : LockFacts (lockRebal lk nM H.capital H.totalLockedMm).1 0
      (lockRebal lk nM H.capital H.totalLockedMm).2.1 (lockRebal lk nM H.capital H.totalLockedMm).2.2) :
    ({ { H with totalMm := (if H.totalMm ≥ Lm then H.totalMm - Lm else 0) + nM
                totalIm := (if H.totalIm ≥ Li then H.totalIm - Li else 0) + nI
                capital := (lockRebal lk nM H.capital H.totalLockedMm).2.1
                totalLockedMm := (lockRebal lk nM H.capital H.totalLockedMm).2.2 } with
      totalMm := (if (if H.totalMm ≥ Lm then H.totalMm - Lm else 0) + nM ≥ nM
        then (if H.totalMm ≥ Lm then H.totalMm - Lm else 0) + nM - nM else 0) + 0
      totalIm := (if (if H.totalIm ≥ Li then H.totalIm - Li else 0) + nI ≥ nI
        then (if H.totalIm ≥ Li then H.totalIm - Li else 0) + nI - nI else 0) + 0
      capital := (lockRebal (lockRebal lk nM H.capital H.totalLockedMm).1 0
        (lockRebal lk nM H.capital H.totalLockedMm).2.1 (lockRebal lk nM H.capital H.totalLockedMm).2.2).2.1
      totalLockedMm := (lockRebal (lockRebal lk nM H.capital H.totalLockedMm).1 0
        (lockRebal lk nM H.capital H.totalLockedMm).2.1 (lockRebal lk nM H.capital H.totalLockedMm).2.2).2.2 } :
      PortfolioHeader) =
    { H with totalMm := if H.totalMm ≥ Lm then H.totalMm - Lm else 0
             totalIm := if H.totalIm ≥ Li then H.totalIm - Li else 0
             capital := H.capital + lk
             totalLockedMm := H.totalLockedMm - lk } := by
  have e1 := tot_back (if H.totalMm ≥ Lm then H.totalMm - Lm else 0) nM (by omega)
  have e2 := tot_back (if H.totalIm ≥ Li then H.totalIm - Li else 0) nI (by omega)
  have z0 : ∀ x : UInt64, x + 0 = x := fun x => UInt64.toNat_inj.mp (by
    rw [u64_add_toNat_noWrap (by have : (0 : UInt64).toNat = 0 := rfl; have := x.toNat_lt; omega)]; rfl)
  have hy1 := lockRebal_zero_fst (lockRebal lk nM H.capital H.totalLockedMm).1
    (lockRebal lk nM H.capital H.totalLockedMm).2.1 (lockRebal lk nM H.capital H.totalLockedMm).2.2
  obtain ⟨f1, f2⟩ := hLF1
  obtain ⟨g1, g2⟩ := hLF2
  rw [hy1] at g2
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rw [h0] at g2
  have eCap : (lockRebal (lockRebal lk nM H.capital H.totalLockedMm).1 0
        (lockRebal lk nM H.capital H.totalLockedMm).2.1 (lockRebal lk nM H.capital H.totalLockedMm).2.2).2.1
      = H.capital + lk := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have eTlm : (lockRebal (lockRebal lk nM H.capital H.totalLockedMm).1 0
        (lockRebal lk nM H.capital H.totalLockedMm).2.1 (lockRebal lk nM H.capital H.totalLockedMm).2.2).2.2
      = H.totalLockedMm - lk := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat (by omega)]
    omega
  rw [e1, e2, z0, z0, eCap, eTlm]

end Op13Gen

section Op13Chain

open Core.Kernels.Specs in
theorem op13_clearDeadLeg_winddown_nonzero_oi
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] clearDeadIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (_stale : (Market.readBytes m.data).lastOracleSlot.toNat +
      (Market.readBytes m.data).maxStaleness.toNat < c.slot.toNat)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (_liveOi : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      0 < (if l.side = SIDE_LONG then (Market.readBytes m.data).oiLong
        else (Market.readBytes m.data).oiShort).toNat)
    (notLosing : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.entryK ≤ kSideOf l (Market.readBytes m.data))
    (rawFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
        else (Market.readBytes m.data).rawBasisShort).toNat)
    (legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat)
    (marginFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let M := Market.readBytes m.data
      let h := PortfolioHeader.readBytes f.data
      (effNat l M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat l M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat l M) M.markPrice.toNat M.mmBps.toNat +
        adlDustNat (effNat l M) (if l.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
          (if l.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
      marginReqNat (effNat l M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat l M) M.markPrice.toNat M.imBps.toNat +
        adlDustNat (effNat l M) (if l.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
          (if l.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        newMarginNat l M M.mmBps < 2 ^ 64 ∧
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        newMarginNat l M M.imBps < 2 ^ 64)
    (lockFits : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64) :
    ∃ t,
      Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] clearDeadIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] clearDeadIx pid) =
        .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data =
          { closeWdM { Market.readBytes m.data with
              totalPosPnl := (Market.readBytes m.data).totalPosPnl + winGain l (Market.readBytes m.data) }
              l.side l.rawBasis with
            activeLegs := (Market.readBytes m.data).activeLegs - 1 } ∧
        PortfolioHeader.readBytes f'.data =
          { h with totalMm := if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0
                   totalIm := if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0
                   capital := h.capital + l.lockedMm
                   totalLockedMm := h.totalLockedMm - l.lockedMm } ∧
        (l.posPnl + winGain l (Market.readBytes m.data) = 0 →
          portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg) ∧
        (l.posPnl + winGain l (Market.readBytes m.data) ≠ 0 →
          portfolioLayout.readSlotBytes f'.data idx.toNat =
            flatLeg { { l with entryK := kSideOf l (Market.readBytes m.data) } with
              posPnl := l.posPnl + winGain l (Market.readBytes m.data) } c.slot
              (Market.readBytes m.data) 0) ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  let metas := op17Metas dexKey mktKey pflKey
  let b : TxSlotBundle c metas [] clearDeadIx pid 3 :=
    mkStrictBundle bounds (by simp [metas, op17Metas]) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa only [metas, op17Metas, List.map_cons,
        List.map_nil] using distinct) j.val j.isLt)
  let di : Fin 3 := 0
  let mi : Fin 3 := 1
  let fi : Fin 3 := 2
  let dp := b.dataPtr di.val
  let mp := b.dataPtr mi.val
  let fp := b.dataPtr fi.val
  have ndD : b.nonDup di = true := rfl
  have ndM : b.nonDup mi = true := rfl
  have ndF : b.nonDup fi = true := rfl
  have getD : c.accts (b.key di) = some d := hd
  have getM : c.accts (b.key mi) = some m := hm
  have getF : c.accts (b.key fi) = some f := hf
  have wD : metaIsWritable metas (b.key di) = true := by
    simp [metas, op17Metas, di, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wM : metaIsWritable metas (b.key mi) = true := by
    simp [metas, op17Metas, mi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wF : metaIsWritable metas (b.key fi) = true := by
    simp [metas, op17Metas, fi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have ownD := owned_magic b (i := di) ndD getD owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b (i := mi) ndM getM owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b (i := fi) ndF getF owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, dspan⟩ := b.lift_checkOwnedMagic ndD (by decide) ownD
  obtain ⟨_, _, _, _, _, _, mspan⟩ := b.lift_checkOwnedMagic ndM (by decide) ownM
  obtain ⟨_, _, _, _, _, _, fspan⟩ := b.lift_checkOwnedMagic ndF (by decide) ownF
  have ds : Dex.size.toNat ≤ (b.acct di).data.size :=
    by simp only [slot_acct b getD, size.1, Nat.le_refl]
  have ms : Market.size.toNat ≤ (b.acct mi).data.size :=
    by simp only [slot_acct b getM, size.2.1, Nat.le_refl]
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct fi).data.size :=
    by simp only [slot_acct b getF, size.2.2, Nat.le_refl]
  have preD := Dex.readBytes_eq_read_pre b ndD ds
  rw [slot_acct b getD] at preD
  have preM := Market.readBytes_eq_read_pre b ndM ms
  rw [slot_acct b getM] at preM
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b (i := fi) ndF fs
  rw [slot_acct b getF] at preF preLeg
  change PortfolioHeader.readBytes f.data = PortfolioHeader.read b.sPre (b.dataPtr fi.val) at preF
  obtain ⟨clk, clock, clockFrame, hspv⟩ := clock_sample b
  have dex : Dex.read clk dp = Dex.readBytes d.data :=
    (Dex.read_eq_of_memStackOr dspan clockFrame (by simp)).trans preD.symm
  have market : Market.read clk mp = Market.readBytes m.data :=
    (Market.read_eq_of_memStackOr mspan clockFrame (by simp)).trans preM.symm
  have port : PortfolioHeader.read clk fp = PortfolioHeader.readBytes f.data :=
    (PortfolioHeader.read_eq_of_memStackOr (portfolioLayout.frame_of_spanValid fspan).hdr_spanValid
      clockFrame (by simp)).trans preF.symm
  have leg (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot clk fp j = portfolioLayout.readSlotBytes f.data j.toNat := by
    rw [leg_read_of_frame fspan hj clockFrame]
    simpa only [UInt64.ofNat_toNat] using (preLeg j.toNat hj).symm
  have find : Core.Kernels.findLegLoop fp (Market.readBytes m.data).marketId 0 clk = .ok idx clk := by
    apply find_leg idxLt (Nat.zero_le _)
    · unfold Core.Kernels.Specs.LegMatch
      change (portfolioLayout.readSlot clk fp idx).active ≠ 0 ∧
        (portfolioLayout.readSlot clk fp idx).marketId = (Market.readBytes m.data).marketId
      rw [leg idx idxLt]
      exact ⟨target.1, target.2.1⟩
    · intro j _ hj matchFound
      have hlt : j.toNat < 8 := by omega
      rcases first j.toNat hj with h | h
      · exact matchFound.1 ((congrArg Leg.active (leg j hlt)).trans h)
      · exact h ((congrArg Leg.marketId (leg j hlt)).symm.trans matchFound.2)
  let slice : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat clearDeadIx.size⟩
  have unpack : Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, slice, b.progIdPtr) b.sPre := by
    unfold Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack unpack3 Input.parseStrict3
    have count : 3 ≤ b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]; exact b.hLen
    have parse : Input.parse3 ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, slice, b.progIdPtr) b.sPre :=
      b.validInput.parse3_valid count
    have a := (AccountView.requireNonDup_ok_iff (b.slotPtr 0) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := di) ndD).2.2.1, rfl⟩
    have m := (AccountView.requireNonDup_ok_iff (b.slotPtr 1) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := mi) ndM).2.2.1, rfl⟩
    have f := (AccountView.requireNonDup_ok_iff (b.slotPtr 2) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := fi) ndF).2.2.1, rfl⟩
    exact bind_step (bind_step parse (bind_step a (bind_step m (bind_step f rfl)))) rfl
  have hMarket : Market.require_dex mp (AccountView.keyPtr (b.slotPtr di.val))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    apply (Market.require_dex_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (Market.read b.sPre (b.dataPtr mi.val)).dex =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr di.val))
    rw [← preM, linked.1, b.lift_read_keyPtr (i := di) ndD]
    rfl
  have hPortfolio : PortfolioHeader.require_dex fp (AccountView.keyPtr (b.slotPtr di.val))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    apply (PortfolioHeader.require_dex_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (PortfolioHeader.read b.sPre (b.dataPtr fi.val)).dex =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr di.val))
    rw [← preF, linked.2, b.lift_read_keyPtr (i := di) ndD]
    rfl
  have mkey := b.lift_read_keyPtr (i := mi) ndM
  have mkeyClock : readPubkey clk (AccountView.keyPtr (b.slotPtr mi.val)) = mktKey := by
    have span := b.keyPtr_spanValid (i := mi) ndM
    have eq := clockFrame.readPubkey_outside span (off := 0) (by decide) (by simp)
    rw [u64_add_0] at eq
    exact eq.trans mkey
  have linkLeg : Leg.require_market (Core.Kernels.legPtrAt fp idx)
      (AccountView.keyPtr (b.slotPtr mi.val)) PErr.marketMismatch clk = .ok () clk := by
    apply (Leg.require_market_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (portfolioLayout.readSlot clk fp idx).market = _
    rw [leg idx idxLt, target.2.2.1, mkeyClock]
  have pf : PFrame dp mp fp :=
    ⟨dspan, mspan, fspan,
      b.lift_disj_data (i := di) (j := mi) (by decide) ndD ndM ds ms,
      b.lift_disj_data (i := di) (j := fi) (by decide) ndD ndF ds fs,
      b.lift_disj_data (i := mi) (j := fi) (by decide) ndM ndF ms fs⟩
  have f0 := pf.leg idxLt
  have c0 : Ctx clk clk dp mp fp (Core.Kernels.legPtrAt fp idx) (Dex.readBytes d.data)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data idx.toNat) :=
    ⟨dex, market, port, leg idx idxLt, MemStackOr.refl _ _⟩
  have room : MathSpecs.StackRoom clk 104 := by
    unfold MathSpecs.StackRoom
    rw [hspv]
    decide
  generalize hL0 : portfolioLayout.readSlotBytes f.data idx.toNat = L0 at *
  generalize hM0 : Market.readBytes m.data = M0 at *
  generalize hH0 : PortfolioHeader.readBytes f.data = H0 at *
  generalize hD0 : Dex.readBytes d.data = D0 at *
  obtain ⟨hE1, hQm, hDm, hQi, hDi, hMmN, hImN⟩ := marginFits
  obtain ⟨sa, nM, nI, M1, H1, L1, hsettle, hstA, a1, a2, cs, hM1, hH1, hL1, hLF1⟩ :=
    settle_win_run' pf idxLt c.slot c0 (room.mono (by omega)) winddown target.2.2.2.1
      target.2.2.2.2 notLosing hE1 hQm hDm hQi hDi hMmN hImN lockFits capFits
  have hSpA : MathSpecs.StackRoom sa 56 := StackStep.room_after (need := 56) (k := 48) room hstA
  have c1 : Ctx sa sa dp mp fp (Core.Kernels.legPtrAt fp idx) D0 M1 H1 L1 :=
    ⟨cs.rd, cs.rm, cs.rh, cs.rl, MemStackOr.refl _ _⟩
  have lf1 := hLF1
  obtain ⟨lf1a, lf1b⟩ := hLF1
  have hmin1 := newMarginNat_ge_minMm L0 M0 M0.mmBps target.2.2.2.1 target.2.2.2.2
  have hmin2 := newMarginNat_ge_minMm L0 M0 M0.imBps target.2.2.2.1 target.2.2.2.2
  have hbase1 := tot_back (if H0.totalMm ≥
      L0.cachedMm then
      H0.totalMm - L0.cachedMm
      else 0) nM (by have := hMmN; omega)
  have hbase2 := tot_back (if H0.totalIm ≥
      L0.cachedIm then
      H0.totalIm - L0.cachedIm
      else 0) nI (by have := hImN; omega)
  have t_act : L1.active ≠ 0 := by rw [hL1]; exact target.1
  have t_raw : L1.rawBasis.toNat ≤ (if L1.side = SIDE_LONG then M1.rawBasisLong
      else M1.rawBasisShort).toNat := by rw [hL1, hM1]; exact rawFits
  have t_n : 0 < M1.activeLegs.toNat := by rw [hM1]; exact legsLeft
  have t_mm : (if H1.totalMm ≥ L1.cachedMm then H1.totalMm - L1.cachedMm else 0).toNat +
      M1.minMm.toNat < 2 ^ 64 := by
    rw [hH1, hL1, hM1]; dsimp only; rw [hbase1]
    have := hMmN; omega
  have t_im : (if H1.totalIm ≥ L1.cachedIm then H1.totalIm - L1.cachedIm else 0).toNat +
      M1.minMm.toNat < 2 ^ 64 := by
    rw [hH1, hL1, hM1]; dsimp only; rw [hbase2]
    have := hImN; omega
  have t_lock : L1.lockedMm.toNat ≤ H1.totalLockedMm.toNat := by
    rw [hH1, hL1]; dsimp only; have := lockFits; omega
  have t_cap : H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 := by
    rw [hH1]; dsimp only; have := capFits; omega
  obtain ⟨tF, tailRun, tD, tM, tH, tZ, tNZ, tO, tW, hLF2⟩ := op13_tail_gen pf idxLt c.slot c1 hSpA
    t_act t_raw t_n t_mm t_im t_lock t_cap
  have legIdx : Leg.read clk (Core.Kernels.legPtrAt fp idx) = L0 :=
    c0.rl
  have openCheck : (L0.side != SIDE_FLAT && decide (L0.rawBasis > 0)) = true :=
    (Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr target.2.2.2.1,
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr target.2.2.2.2)⟩
  have status : (M0.status == STATUS_ACTIVE || M0.status == STATUS_WINDDOWN) = true :=
    (Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr winddown))
  have hrun : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO b.sPre = .ok () tF := by
    unfold Core.TradeAndLiqOps.handleClearDeadLeg
    refine bind_step unpack ?_
    dsimp only
    refine bind_step (bind_step (writable b (i := di) ndD wD)
      (bind_step (writable b (i := mi) ndM wM) (bind_step (writable b (i := fi) ndF wF)
        (bind_step ownD (bind_step ownM ownF))))) ?_
    refine bind_step hMarket (bind_step hPortfolio ?_)
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status preM, rfl⟩) ?_
    refine bind_step (guard status) (bind_step clock ?_)
    refine bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId market.symm, rfl⟩)
      (bind_step find (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    refine bind_step linkLeg ?_
    refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side legIdx.symm, rfl⟩)
      (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis legIdx.symm, rfl⟩)
        (bind_step (guard openCheck) ?_))
    refine bind_step hsettle ?_
    rw [ite_eq_right (show ¬ ((0 : UInt64) > 0) from fun h =>
      absurd (UInt64.lt_iff_toNat_lt.mp h) (Nat.lt_irrefl _))]
    have eS : L1.side = L0.side := by rw [hL1]
    have eR : L1.rawBasis = L0.rawBasis := by rw [hL1]
    rw [eS, eR] at tailRun
    have hwd : (M0.status == STATUS_WINDDOWN) = true := beq_iff_eq.mpr winddown
    rw [hwd]
    by_cases hb : (L0.side == SIDE_LONG) = true
    · rw [ite_eq_left hb] at tailRun ⊢
      exact tailRun
    · rw [ite_eq_right hb] at tailRun ⊢
      exact tailRun
  have dispatch : Core.dispatch ACC_MEM_LO b.sPre = .ok () tF := by
    change Core.dispatch ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = _
    rw [route_serialized bounds (by decide)]
    exact hrun
  have eS : L1.side = L0.side := by rw [hL1]
  have eR : L1.rawBasis = L0.rawBasis := by rw [hL1]
  have hfarr := portfolioLayout.frame_of_spanValid fspan
  have settleWall := op17_wall_of_ctx f0 cs
  have wall := MemStackOr.trans_same settleWall tW
  have dirty : MemStackOr b.sPre tF (b.inDirtyDataSlots [0, 1, 2]) :=
    (clockFrame.weaken (fun _ h => h.elim)).trans_same (wall.weaken fun x hx => by
      rcases hx with h | h | h | h
      · have h2 : inSpan (b.dataPtr di.val) Dex.size x := h
        exact ⟨di, by decide, ndD, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h2 : inSpan (b.dataPtr mi.val) Market.size x := h
        exact ⟨mi, by decide, ndM, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h' : inSpan fp portfolioLayout.totalSize x :=
          inSpan_mono (Nat.le_refl _) (by
            have : PortfolioHeader.size.toNat ≤ portfolioLayout.totalSize.toNat := by decide
            omega) h
        have h2 : inSpan (b.dataPtr fi.val) portfolioLayout.totalSize x := h'
        exact ⟨fi, by decide, ndF, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h' := op17_leg_in_total hfarr idxLt h
        have h2 : inSpan (b.dataPtr fi.val) portfolioLayout.totalSize x := h'
        exact ⟨fi, by decide, ndF, by unfold inSpan at h2; unfold inSpanNat; omega⟩)
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ := Dex.readBytes_commitTx b rfl dirty ndD getD
    (by rw [size.1]; exact Nat.le_refl _) wD
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ := Market.readBytes_commitTx b rfl dirty ndM getM
    (by rw [size.2.1]; exact Nat.le_refl _) wM
  obtain ⟨f', hf', fOwn, fSz, _, fHdr, fSlots, _⟩ := portfolioLayout.readBytes_commitTx b rfl dirty
    ndF getF (by rw [size.2.2]; exact Nat.le_refl _) wF
  refine ⟨tF, hrun, dispatch, ?_⟩
  intro post l h
  refine ⟨⟨d', m', f', hd', hm', hf', dOwn.trans owner.1, mOwn.trans owner.2.1,
    fOwn.trans owner.2.2, dSz, mSz, fSz, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [dRead, tD]
  · rw [mRead, tM, eS, eR, hM1]
  · have fHdr' : PortfolioHeader.readBytes f'.data = PortfolioHeader.read tF fp := fHdr
    rw [fHdr', tH]
    rw [hL1] at hLF2
    rw [hH1] at hLF2
    rw [hH1, hL1]
    exact hdr_final' H0 L0.cachedMm L0.cachedIm L0.lockedMm nM nI
      (by have := hMmN; omega) (by have := hImN; omega) lockFits capFits lf1 hLF2
  · intro hp
    rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
    change Leg.read tF (Core.Kernels.legPtrAt fp idx) = _
    exact tZ (by rw [hL1]; exact hp)
  · intro hp
    rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
    change Leg.read tF (Core.Kernels.legPtrAt fp idx) = _
    rw [tNZ (by rw [hL1]; exact hp), lockRebal_zero_fst, hL1, hM1]
    rfl
  · intro j hj hne
    have hjn : (UInt64.ofNat j).toNat = j := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hjne : UInt64.ofNat j ≠ idx := fun h => hne (by
      have := congrArg UInt64.toNat h
      rw [hjn] at this
      exact this)
    rw [fSlots j hj]
    change Leg.read tF (Core.Kernels.legPtrAt fp (UInt64.ofNat j)) = _
    rw [tO _ (by omega) hjne,
      Ctx.other_leg pf idxLt (by omega : (UInt64.ofNat j).toNat < 8) (Ne.symm hjne) cs]
    have := leg (UInt64.ofNat j) (by omega)
    rw [hjn] at this
    exact this
  · intro key h1 h2 h3
    apply commitTx_not_writable_eq
    simp [op17Metas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
      beq_false_of_ne (Ne.symm h3)]

end Op13Chain

section TxAlloc

open Lean Elab Term Meta in
elab "mulDiv128SlowC" : term =>
  pure (mkConst (Lean.mkPrivateNameCore `LeanSVM.Math `LeanSVM.Math.mulDiv128Slow))

def slowShape (c h : Bool) (v1 v2 p : UInt64) : SolanaM Unit :=
  if c then rawStoreU64 p v1 else do
    SolanaM.require h Err.arithmeticOverflow
    rawStoreU64 p v2

theorem slow_shape (a b d p : UInt64) : ∃ c h v1 v2, (mulDiv128SlowC) a b d p = slowShape c h v1 v2 p :=
  ⟨_, _, _, _, rfl⟩

theorem slowShape_tx (c h : Bool) (v1 v2 p : UInt64) (s : SvmState) (u : Unit) (s' : SvmState)
    (hr : slowShape c h v1 v2 p s = .ok u s') : s'.txDataAllocated = s.txDataAllocated := by
  unfold slowShape at hr
  by_cases hc : c = true
  · rw [ite_eq_left hc] at hr
    rw [(rawStoreU64_ok_iff ..).mp hr]; rfl
  · rw [ite_eq_right hc] at hr
    obtain ⟨_, hr⟩ := bind_require_ok hr
    rw [(rawStoreU64_ok_iff ..).mp hr]; rfl

theorem mulDiv64_txAlloc (a b d : UInt64) (s : SvmState) (q : UInt64) (s' : SvmState)
    (h : LeanSVM.Math.mulDiv64 a b d s = .ok q s') : s'.txDataAllocated = s.txDataAllocated := by
  unfold LeanSVM.Math.mulDiv64 at h
  obtain ⟨_, hh⟩ := bind_require_ok h
  by_cases h1 : (a == 0 || b == 0) = true
  · rw [ite_eq_left h1] at hh
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hh; rfl
  · rw [ite_eq_right h1] at hh
    by_cases h2 : (a ||| b) ≤ 0xFFFFFFFF
    · rw [ite_eq_left h2] at hh
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hh; rfl
    · rw [ite_eq_right h2] at hh
      obtain ⟨p, s1, hA, hB⟩ := (bind_ok_iff _ _ _ _ _).mp hh
      obtain ⟨_, rfl⟩ := (stackAlloc_ok_iff ..).mp hA
      obtain ⟨u, s2, hC, hD⟩ := (bind_ok_iff _ _ _ _ _).mp hB
      obtain ⟨c, hh2, v1, v2, he⟩ := slow_shape a b d _
      rw [he] at hC
      have e2 := slowShape_tx _ _ _ _ _ _ _ _ hC
      obtain ⟨_, rfl⟩ := (rawLoadU64_ok_iff ..).mp hD
      exact e2

theorem mulDiv64Ceil_txAlloc (a b d : UInt64) (s : SvmState) (q : UInt64) (s' : SvmState)
    (h : LeanSVM.Math.mulDiv64Ceil a b d s = .ok q s') : s'.txDataAllocated = s.txDataAllocated := by
  unfold LeanSVM.Math.mulDiv64Ceil at h
  obtain ⟨_, hh⟩ := bind_require_ok h
  by_cases h1 : (a == 0 || b == 0) = true
  · rw [ite_eq_left h1] at hh
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hh; rfl
  · rw [ite_eq_right h1] at hh
    obtain ⟨q0, s1, hA, hB⟩ := (bind_ok_iff _ _ _ _ _).mp hh
    have e1 := mulDiv64_txAlloc _ _ _ _ _ _ hA
    suffices hs : s' = s1 by rw [hs]; exact e1
    by_cases h2 : (a ||| b) ≤ 0xFFFFFFFF
    · rw [ite_eq_left h2] at hB
      by_cases h3 : ((a * b) % d == 0) = true
      · rw [ite_eq_left h3] at hB; exact ((pure_ok_iff ..).mp hB).2
      · rw [ite_eq_right h3] at hB; exact ((checkedAdd64_ok_iff ..).mp hB).2.2.2
    · rw [ite_eq_right h2] at hB
      by_cases h3 : (q0 * d == a * b) = true
      · rw [ite_eq_left h3] at hB; exact ((pure_ok_iff ..).mp hB).2
      · rw [ite_eq_right h3] at hB; exact ((checkedAdd64_ok_iff ..).mp hB).2.2.2

theorem effQtyCeil_txAlloc (rawB oi raw : UInt64) (s : SvmState) (r : UInt64) (s' : SvmState)
    (h : Percolator.Core.Kernels.effQtyCeil rawB oi raw s = .ok r s') :
    s'.txDataAllocated = s.txDataAllocated := by
  unfold Percolator.Core.Kernels.effQtyCeil at h
  by_cases h1 : (raw == 0) = true
  · rw [ite_eq_left h1] at h; obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h; rfl
  · rw [ite_eq_right h1] at h
    by_cases h2 : oi ≥ raw
    · rw [ite_eq_left h2] at h; obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h; rfl
    · rw [ite_eq_right h2] at h; exact mulDiv64Ceil_txAlloc _ _ _ _ _ _ h

theorem computeMarginReq_txAlloc (eff mark bps : UInt64) (s : SvmState) (r : UInt64) (s' : SvmState)
    (h : Percolator.Core.Kernels.computeMarginReq eff mark bps s = .ok r s') :
    s'.txDataAllocated = s.txDataAllocated := by
  unfold Percolator.Core.Kernels.computeMarginReq at h
  by_cases h1 : (eff == 0) = true
  · rw [ite_eq_left h1] at h; obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h; rfl
  · rw [ite_eq_right h1] at h
    obtain ⟨q, s1, hA, hB⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact (mulDiv64Ceil_txAlloc _ _ _ _ _ _ hB).trans (mulDiv64Ceil_txAlloc _ _ _ _ _ _ hA)

theorem computeMarginWithAdlFloor_txAlloc (eff oi raw mark bps floor : UInt64) (s : SvmState) (r : UInt64)
    (s' : SvmState)
    (h : Percolator.Core.Kernels.computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') :
    s'.txDataAllocated = s.txDataAllocated := by
  unfold Percolator.Core.Kernels.computeMarginWithAdlFloor at h
  by_cases h1 : (eff == 0) = true
  · rw [ite_eq_left h1] at h; obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h; rfl
  · rw [ite_eq_right h1] at h
    obtain ⟨q, s1, hA, hB⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have e1 := computeMarginReq_txAlloc _ _ _ _ _ _ hA
    obtain ⟨q2, s2, hC, hD⟩ := (bind_ok_iff _ _ _ _ _).mp hB
    have e2 : s2 = s1 := ((checkedAdd64_ok_iff ..).mp hC).2.2.2
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hD
    rw [e2]; exact e1

end TxAlloc

section Op7Fresh

open Core.Kernels.Specs in
theorem vlfam_total (pflData lp mkt progId curSlot : UInt64) {s : SvmState} {L : Leg} {M : Market}
    (hvL : SpanValid lp Leg.size)
    (hL : Leg.read s lp = L) (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (hOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (hMagic : M.magic = MAGIC_MARKET) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hbk : L.bankruptMark = 0) (hK : L.entryK = kSideOf L M) (hStale : M.lastOracleSlot ≠ curSlot)
    (hCm : L.cachedMm.toNat = newMarginNat L M M.mmBps)
    (hSp : MathSpecs.StackRoom s 24)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot true s = .ok () s' ∧
      StepOK s s' 24 ∧ s'.txDataAllocated = s.txDataAllocated := by
  have hbne : (L.side != SIDE_FLAT) = true := bne_iff_ne.mpr hs
  have hPosB : decide (L.rawBasis > 0) = true := by
    simp only [decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]; exact hr
  have hOi : loadU64 (AccountView.dataPtr mkt) (if (L.side == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) s =
      .ok (if L.side = SIDE_LONG then M.oiLong else M.oiShort) s := by
    rw [loadU64_ok_iff]; refine ⟨?_, rfl⟩; rw [← hM]; by_cases hLg : L.side = SIDE_LONG
    · simp only [hLg, ↓reduceIte, beq_self_eq_true]; rfl
    · simp only [hLg, ↓reduceIte, beq_eq_false_iff_ne.mpr hLg, Bool.false_eq_true]; rfl
  have hRaw : loadU64 (AccountView.dataPtr mkt) (if (L.side == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) s =
      .ok (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s := by
    rw [loadU64_ok_iff]; refine ⟨?_, rfl⟩; rw [← hM]; by_cases hLg : L.side = SIDE_LONG
    · simp only [hLg, ↓reduceIte, beq_self_eq_true]; rfl
    · simp only [hLg, ↓reduceIte, beq_eq_false_iff_ne.mpr hLg, Bool.false_eq_true]; rfl
  have hKd : loadU64 (AccountView.dataPtr mkt) (if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) s =
      .ok (kSideOf L M) s := by
    unfold kSideOf
    by_cases hLg : L.side = SIDE_LONG
    · have hb : (L.side == SIDE_LONG) = true := beq_iff_eq.mpr hLg
      rw [ite_eq_left hb, ite_eq_left hLg]
      exact (loadU64_ok_iff ..).mpr ⟨by rw [← hM]; rfl, rfl⟩
    · have hb : ¬ (L.side == SIDE_LONG) = true := fun e => hLg (beq_iff_eq.mp e)
      rw [ite_eq_right hb, ite_eq_right hLg]
      exact (loadU64_ok_iff ..).mpr ⟨by rw [← hM]; rfl, rfl⟩
  obtain ⟨eff, sA, hEffRun, hEffV, hEffStep⟩ := effQtyCeil_total L.rawBasis
    (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
    (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s (hSp.mono (by omega))
  have hEffN : eff.toNat = effNat L M := by
    rw [hEffV]; unfold effNat
    have hn : ¬ (L.side = SIDE_FLAT ∨ L.rawBasis = 0) := by
      intro h; rcases h with h | h
      · exact hs h
      · rw [h] at hr; exact absurd hr (by decide)
    rw [ite_eq_right hn]
  have hSpA : MathSpecs.StackRoom sA 16 := StackStep.room_after (need := 16) (k := 8) hSp hEffStep.1
  obtain ⟨n0, sB, hCmRun, hCmStep⟩ := computeMarginWithAdlFloor_total eff
    (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
    (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.mmBps M.minMm sA hSpA
    (by rw [hEffN]; exact hE1) (by rw [hEffN]; exact hQm) (by rw [hEffN]; exact hDm)
  refine ⟨sB, ?_, (Core.Kernels.Specs.StepOK.trans hEffStep hCmStep).mono (by omega),
    (computeMarginWithAdlFloor_txAlloc _ _ _ _ _ _ _ _ _ hCmRun).trans
      (effQtyCeil_txAlloc _ _ _ _ _ _ hEffRun)⟩
  have hq0 := (computeMarginWithAdlFloor_spec hSpA hCmRun).1
  have hNMeq : (if (L.rawBasis > 0 && n0 < M.minMm) = true then M.minMm else n0) =
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
        then M.minMm else n0) := by
    simp [hbne]
  have hnMv := newMargin_toNat (L := L) (M := M) (bps := M.mmBps) hEffN hq0 rfl
  have hLB : Leg.read sB lp = L := by
    rw [Leg.read_eq_of_memStackOr hvL (MemStackOr.trans_same hEffStep.2.1 hCmStep.2.1) (fun _ _ h => h), hL]
  subst hL hM
  unfold Core.Kernels.verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩) ?_
  refine bind_step ((rawLoadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step (guard (beq_iff_eq.mpr hLen)) ?_
  refine bind_step ((Market.get_magic_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step (guard (beq_iff_eq.mpr hMagic)) ?_
  refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step hKd ?_
  refine bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step ((Leg.get_bankruptMark_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  rw [ite_eq_left (by simp)]
  refine bind_step (guard (beq_iff_eq.mpr hbk)) ?_
  refine bind_step (guard (beq_iff_eq.mpr hK)) ?_
  refine bind_step ((Market.get_lastOracleSlot_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step ((Leg.get_postOracle_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inl (bne_iff_ne.mpr hStale)))) ?_
  refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step hOi ?_
  refine bind_step hRaw ?_
  refine bind_step ((Market.get_markPrice_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step ((Market.get_mmBps_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step ((Market.get_minMm_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step hEffRun ?_
  refine bind_step hCmRun ?_
  refine bind_step ((Leg.get_cachedMm_ok_iff ..).mpr ⟨by rw [hLB], rfl⟩) ?_
  refine guard (beq_iff_eq.mpr ?_)
  apply UInt64.toNat_inj.mp
  exact (hCm.trans hnMv.symm).trans (congrArg UInt64.toNat hNMeq).symm

theorem findTrail_hit (T lpKey : UInt64) (s : SvmState) (hT : s.readU8 T = ABI.nonDupMarker)
    (hk : readPubkey s (AccountView.keyPtr T) = readPubkey s lpKey) :
    Core.Kernels.findMktInTrailLoop T lpKey 1 s = .ok T s := by
  rw [Core.Kernels.findMktInTrailLoop]
  have h1 : (1 : UInt64) > 0 := by decide
  rw [dite_eq_left h1]
  refine bind_step ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  rw [ite_eq_left (beq_iff_eq.mpr hT)]
  refine bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hk).symm, rfl⟩) ?_
  rw [ite_eq_left rfl]
  rfl

open Core.Kernels.Specs in
theorem vlmf_total (pflData lp fc curSlot T P : UInt64) {s : SvmState} {L : Leg} {M : Market}
    (hvL : SpanValid lp Leg.size)
    (hL : Leg.read s lp = L) (hM : Market.read s (AccountView.dataPtr T) = M)
    (hP0 : s.readU64 (fc + 0) = P) (hN0 : s.readU64 (fc + 16) = 0)
    (hT0 : s.readU64 (fc + 24) = T) (hC0 : s.readU64 (fc + 32) = 1)
    (hTne : T ≠ 0) (hTnd : s.readU8 T = ABI.nonDupMarker)
    (hTkey : readPubkey s (AccountView.keyPtr T) = readPubkey s (lp + Leg.marketOff))
    (hOwn : readPubkey s (AccountView.ownerPtr T) = readPubkey s P)
    (hLen : s.readU64 (T + ABI.accDataLenOffset) = Market.size)
    (hMagic : M.magic = MAGIC_MARKET) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hbk : L.bankruptMark = 0) (hK : L.entryK = kSideOf L M) (hStale : M.lastOracleSlot ≠ curSlot)
    (hCm : L.cachedMm.toNat = newMarginNat L M M.mmBps)
    (hSp : MathSpecs.StackRoom s 24)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.verifyLegMktFresh pflData lp fc curSlot true s = .ok () s' ∧ StepOK s s' 24 ∧
      s'.txDataAllocated = s.txDataAllocated := by
  obtain ⟨s', hv, hstep, htx⟩ := vlfam_total pflData lp T P curSlot hvL hL hM hOwn hLen hMagic hs hr hbk hK hStale
    hCm hSp hE1 hQm hDm
  refine ⟨s', ?_, hstep, htx⟩
  have hfind := findTrail_hit T (lp + Leg.marketOff) s hTnd hTkey
  unfold Core.Kernels.verifyLegMktFresh Core.Kernels.FreshCtx.get_progId Core.Kernels.FreshCtx.get_mktArr
    Core.Kernels.FreshCtx.get_nArr Core.Kernels.FreshCtx.get_trailStart Core.Kernels.FreshCtx.get_trailCnt
  have e0 : s.readU64 (fc + Core.Kernels.FreshCtx.progIdOff) = P := hP0
  have e2 : s.readU64 (fc + Core.Kernels.FreshCtx.nArrOff) = 0 := hN0
  have e3 : s.readU64 (fc + Core.Kernels.FreshCtx.trailStartOff) = T := hT0
  have e4 : s.readU64 (fc + Core.Kernels.FreshCtx.trailCntOff) = 1 := hC0
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  rw [e0, e2, e3, e4]
  rw [ite_eq_right (show ¬ ((0 : UInt64) > 0) from fun h =>
    absurd (UInt64.lt_iff_toNat_lt.mp h) (Nat.lt_irrefl _))]
  refine bind_step (a := (0 : UInt64)) rfl ?_
  dsimp only
  rw [ite_eq_right (show ¬ ((0 : UInt64) != 0) = true from by decide)]
  rw [ite_eq_left (show (1 : UInt64) > 0 by decide)]
  refine bind_step hfind ?_
  refine bind_step (guard (bne_iff_ne.mpr hTne)) ?_
  exact hv

open Core.Kernels.Specs in
theorem freshLoop_open (p fc slot jA : UInt64) (hjA : jA.toNat < 8) (s0 : SvmState)
    (hSpan : ∀ j : UInt64, j.toNat < 8 → SpanValid (Core.Kernels.legPtrAt p j) Leg.size)
    (hSkip : ∀ j : UInt64, j.toNat < 8 → j ≠ jA →
      (Leg.read s0 (Core.Kernels.legPtrAt p j)).active = 0 ∨
      (Leg.read s0 (Core.Kernels.legPtrAt p j)).side = SIDE_FLAT)
    (hAct : (Leg.read s0 (Core.Kernels.legPtrAt p jA)).active ≠ 0)
    (hSide : (Leg.read s0 (Core.Kernels.legPtrAt p jA)).side ≠ SIDE_FLAT)
    (hRef : (Leg.read s0 (Core.Kernels.legPtrAt p jA)).lastRefreshSlot = slot)
    (hBk : (Leg.read s0 (Core.Kernels.legPtrAt p jA)).bankruptMark = 0)
    (hLock : (Leg.read s0 (Core.Kernels.legPtrAt p jA)).cachedMm ≤
      (Leg.read s0 (Core.Kernels.legPtrAt p jA)).lockedMm)
    (hFc : fc ≠ 0)
    (hVer : ∃ sV, Core.Kernels.verifyLegMktFresh p (Core.Kernels.legPtrAt p jA) fc slot true s0 = .ok () sV ∧
      StepOK s0 sV 24 ∧ sV.txDataAllocated = s0.txDataAllocated) :
    ∃ sF, Core.Kernels.checkAllLegsFreshLoop p fc slot 0 true s0 = .ok () sF ∧
      sF.txDataAllocated = s0.txDataAllocated := by
  have key : ∀ (k : Nat) (idx : UInt64) (s : SvmState), idx.toNat + k = 8 →
      ((idx.toNat ≤ jA.toNat ∧ s = s0) ∨ (jA.toNat < idx.toNat ∧ MemStackOr s0 s (fun _ => False))) →
      s.txDataAllocated = s0.txDataAllocated →
      ∃ sF, Core.Kernels.checkAllLegsFreshLoop p fc slot idx true s = .ok () sF ∧
        sF.txDataAllocated = s0.txDataAllocated := by
    intro k
    induction k with
    | zero =>
      intro idx s hk _ htx
      have hGe : idx ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by change 8 ≤ idx.toNat; omega)
      refine ⟨s, ?_, htx⟩
      unfold Core.Kernels.checkAllLegsFreshLoop
      simp only [hGe, ↓reduceDIte]
      rfl
    | succ k ih =>
      intro idx s hk hInv htx
      have hLt : idx.toNat < 8 := by omega
      have hNotGe : ¬ idx ≥ MAX_LEGS := fun h => by
        have := UInt64.le_iff_toNat_le.mp h
        change 8 ≤ idx.toNat at this
        omega
      have hAdd : (idx + 1).toNat = idx.toNat + 1 :=
        u64_add_toNat_noWrap (by change idx.toNat + 1 < 2 ^ 64; omega)
      unfold Core.Kernels.checkAllLegsFreshLoop
      simp only [hNotGe, ↓reduceDIte]
      by_cases hij : idx = jA
      · subst hij
        have hs0 : s = s0 := by
          rcases hInv with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · omega
        subst hs0
        obtain ⟨sV, hV, hVS, hVtx⟩ := hVer
        obtain ⟨sF, hF, hFtx⟩ := ih (idx + 1) sV (by omega) (Or.inr ⟨by omega, hVS.2.1⟩) hVtx
        refine ⟨sF, ?_, hFtx⟩
        have hA : ((Leg.read s (Core.Kernels.legPtrAt p idx)).active != 0) = true := bne_iff_ne.mpr hAct
        have hS : ((Leg.read s (Core.Kernels.legPtrAt p idx)).side != SIDE_FLAT) = true := bne_iff_ne.mpr hSide
        refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
        rw [ite_eq_left hA]
        refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
        rw [ite_eq_left hS]
        refine bind_step ((Leg.get_lastRefreshSlot_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
        refine bind_step (guard (beq_iff_eq.mpr hRef)) ?_
        rw [ite_eq_left True.intro]
        refine bind_step ((Leg.get_bankruptMark_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
        refine bind_step ((Leg.get_lockedMm_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
        refine bind_step ((Leg.get_cachedMm_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
        refine bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hBk, decide_eq_true hLock⟩)) ?_
        rw [ite_eq_left (bne_iff_ne.mpr hFc)]
        exact bind_step hV hF
      · have hSk : (Leg.read s (Core.Kernels.legPtrAt p idx)).active = 0 ∨
            (Leg.read s (Core.Kernels.legPtrAt p idx)).side = SIDE_FLAT := by
          have h0 := hSkip idx hLt hij
          rcases hInv with ⟨_, h⟩ | ⟨_, h⟩
          · rw [h]; exact h0
          · rw [Leg.read_eq_of_memStackOr (hSpan idx hLt) h (fun _ _ h => h)]; exact h0
        have hInv' : ((idx + 1).toNat ≤ jA.toNat ∧ s = s0) ∨
            (jA.toNat < (idx + 1).toNat ∧ MemStackOr s0 s (fun _ => False)) := by
          rcases hInv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            have : idx.toNat ≠ jA.toNat := fun e => hij (UInt64.toNat_inj.mp e)
            exact ⟨by omega, h2⟩
          · right; exact ⟨by omega, h2⟩
        obtain ⟨sF, hF, hFtx⟩ := ih (idx + 1) s (by omega) hInv' htx
        refine ⟨sF, ?_, hFtx⟩
        refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
        rcases hSk with h | h
        · rw [h]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) hF
        · by_cases hA : ((Leg.read s (Core.Kernels.legPtrAt p idx)).active != 0) = true
          · rw [ite_eq_left hA]
            refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
            rw [h]
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) hF
          · rw [ite_eq_right hA]
            exact bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) hF
  exact key 8 0 s0 (by decide) (Or.inl ⟨Nat.zero_le _, rfl⟩) rfl

theorem fc_reads (s0 : SvmState) (fc P T : UInt64) (hfc : fc.toNat + 48 ≤ 2 ^ 64) :
    (((((s0.writeU64 (fc + 0) P).writeU64 (fc + 8) 0).writeU64 (fc + 16) 0).writeU64 (fc + 24) T).writeU64
        (fc + 32) 1).readU64 (fc + 0) = P ∧
    (((((s0.writeU64 (fc + 0) P).writeU64 (fc + 8) 0).writeU64 (fc + 16) 0).writeU64 (fc + 24) T).writeU64
        (fc + 32) 1).readU64 (fc + 16) = 0 ∧
    (((((s0.writeU64 (fc + 0) P).writeU64 (fc + 8) 0).writeU64 (fc + 16) 0).writeU64 (fc + 24) T).writeU64
        (fc + 32) 1).readU64 (fc + 24) = T ∧
    (((((s0.writeU64 (fc + 0) P).writeU64 (fc + 8) 0).writeU64 (fc + 16) 0).writeU64 (fc + 24) T).writeU64
        (fc + 32) 1).readU64 (fc + 32) = 1 := by
  have c0 : (0 : UInt64).toNat = 0 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c16 : (16 : UInt64).toNat = 16 := rfl
  have c24 : (24 : UInt64).toNat = 24 := rfl
  have c32 : (32 : UInt64).toNat = 32 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readU64_writeU64_field_disj _ fc 0 32 1 (by decide) (by simp only [c0]; omega) (by simp only [c32]; omega),
      readU64_writeU64_field_disj _ fc 0 24 T (by decide) (by simp only [c0]; omega) (by simp only [c24]; omega),
      readU64_writeU64_field_disj _ fc 0 16 0 (by decide) (by simp only [c0]; omega) (by simp only [c16]; omega),
      readU64_writeU64_field_disj _ fc 0 8 0 (by decide) (by simp only [c0]; omega) (by simp only [c8]; omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [readU64_writeU64_field_disj _ fc 16 32 1 (by decide) (by simp only [c16]; omega) (by simp only [c32]; omega),
      readU64_writeU64_field_disj _ fc 16 24 T (by decide) (by simp only [c16]; omega) (by simp only [c24]; omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [readU64_writeU64_field_disj _ fc 24 32 1 (by decide) (by simp only [c24]; omega) (by simp only [c32]; omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _

end Op7Fresh

section Op7Open

open Core.Kernels.Specs in
theorem op7_withdraw_open_leg_stale_oracle
    {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    {trailStart : Ptr} {s : SvmState}
    (hParse      : parseStrict7Trail input PErr.aliasedAccounts s =
                     .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, 1, ix, progId) s)
    (hCpi        : s.cpiHandler = defaultCpiHandler)
    (hSpLo       : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxAlloc    : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL : s.callerProgramId.length = 32)
    (hDexHi      : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64)
    (hPflHi      : STACK_MEM_HI.toNat ≤ pfl.toNat) (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64)
    (hTokHi      : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultHi    : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64)
    (hMintHi     : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestHi     : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hDisjDP     : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV     : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM     : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD     : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT     : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV     : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM     : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD     : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT     : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD     : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hIxLen      : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig   : s.mem (owner + ABI.accIsSignerOffset) ≠ 0)
    (hDexWr      : s.mem (dex + ABI.accIsWritableOffset) ≠ 0) (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hVaultWr    : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0) (hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0)
    (hDexOwn     : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMagic   : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn     : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflMagic   : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex     : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner   : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))
    (hTokND      : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker) (hVaultND : s.mem vaultPda = ABI.nonDupMarker)
    (hTokId      : accKey s tokProg = splTokenProgId)
    (hDexMint    : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hDexVault   : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV    : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hSpAlign    : s.stackSp.toNat % 8 = 0)
    (jA : UInt64) (hjA : jA.toNat < 8)
    (hProgHi     : STACK_MEM_HI.toNat ≤ progId.toNat) (hProgNW : progId.toNat + 32 ≤ 2 ^ 64)
    (hTrHi       : STACK_MEM_HI.toNat ≤ trailStart.toNat) (hTrNW : trailStart.toNat + 88 + Market.size.toNat < 2 ^ 64)
    (hLegSpan    : ∀ j : UInt64, j.toNat < 8 → SpanValid (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j) Leg.size)
    (hSkip       : ∀ j : UInt64, j.toNat < 8 → j ≠ jA →
                     (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j)).active = 0 ∨ (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j)).side = SIDE_FLAT)
    (hActive     : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).active ≠ 0)
    (hOpen       : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).side ≠ SIDE_FLAT)
    (hRawPos     : 0 < (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).rawBasis.toNat)
    (hRefreshed  : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).lastRefreshSlot = s.slot)
    (hBkZero     : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).bankruptMark = 0)
    (hLocked     : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).cachedMm ≤ (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).lockedMm)
    (hTrND       : s.mem trailStart = ABI.nonDupMarker)
    (hTrKey      : accKey s trailStart = readPubkey s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA + Leg.marketOff))
    (hTrOwn      : accOwner s trailStart = readPubkey s progId)
    (hTrLen      : s.readU64 (trailStart + ABI.accDataLenOffset) = Market.size)
    (hTrMagic    : (Market.read s (AccountView.dataPtr trailStart)).magic = MAGIC_MARKET)
    (hStale      : (Market.read s (AccountView.dataPtr trailStart)).lastOracleSlot.toNat +
                     (Market.read s (AccountView.dataPtr trailStart)).maxStaleness.toNat < s.slot.toNat)
    (hEntryK     : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).entryK =
                     kSideOf (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)) (Market.read s (AccountView.dataPtr trailStart)))
    (hCachedMm   : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).cachedMm.toNat =
                     newMarginNat (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)) (Market.read s (AccountView.dataPtr trailStart))
                       (Market.read s (AccountView.dataPtr trailStart)).mmBps)
    (hE1         : (effNat (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)) (Market.read s (AccountView.dataPtr trailStart)) *
                     (Market.read s (AccountView.dataPtr trailStart)).markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm         : marginReqNat (effNat (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)) (Market.read s (AccountView.dataPtr trailStart)))
                     (Market.read s (AccountView.dataPtr trailStart)).markPrice.toNat
                     (Market.read s (AccountView.dataPtr trailStart)).mmBps.toNat < 2 ^ 64)
    (hDm         : marginReqNat (effNat (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)) (Market.read s (AccountView.dataPtr trailStart)))
                     (Market.read s (AccountView.dataPtr trailStart)).markPrice.toNat
                     (Market.read s (AccountView.dataPtr trailStart)).mmBps.toNat +
                     adlDustNat (effNat (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)) (Market.read s (AccountView.dataPtr trailStart)))
                       (if (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).side = SIDE_LONG
                         then (Market.read s (AccountView.dataPtr trailStart)).oiLong
                         else (Market.read s (AccountView.dataPtr trailStart)).oiShort).toNat
                       (if (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).side = SIDE_LONG
                         then (Market.read s (AccountView.dataPtr trailStart)).rawBasisLong
                         else (Market.read s (AccountView.dataPtr trailStart)).rawBasisShort).toNat < 2 ^ 64)
    (hCapGe      : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot    : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hImOk       : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
                     ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hTotCapGe   : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn   : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId) (hDestOwn : accOwner s destTok = splTokenProgId)
    (hVaultSz    : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165) (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz     : s.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (hMintInit   : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec    : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals))
    (hVaultSt    : s.mem (AccountView.dataPtr vaultPda + 108) = 1) (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint  : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint) (hDestMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN    : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0) (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultAuth  : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal     : amount.toNat ≤ (splBalance s vaultPda).toNat) (hSplNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda        : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex)
                     (s.mem (AccountView.dataPtr dex + DexOff.vaultBump))) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s',
      Core.VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have hStackHiN : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hDexSzN : DexOff.size.toNat = 136 := rfl; have hPflSzN : PflOff.size.toNat = 976 := rfl
  have hDDataN := dataPtr_toNat_of_lt (a := dex) (by omega); have hFDataN := dataPtr_toNat_of_lt (a := pfl) (by omega)
  have hVDataN := dataPtr_toNat_of_lt (a := vaultPda) (by omega); have hMDataN := dataPtr_toNat_of_lt (a := mint) (by omega)
  have hTDataN := dataPtr_toNat_of_lt (a := destTok) (by omega)
  -- Step A: clock slot, `freshCtx`, and the (flat) freshness loop.
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkHi⟩ := op7_clock s (by omega) hSpHi hSpAlign
  have hClkSpN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by rw [hClkSp, u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
  let freshCtx : Ptr := sClk.stackSp - 40
  have hFcNat : freshCtx.toNat = s.stackSp.toNat - 80 := by change (sClk.stackSp - 40).toNat = _; rw [u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega), hClkSpN]; rfl
  let sFc0 : SvmState := { sClk with stackSp := freshCtx }
  let sFc1 := sFc0.writeU64 (freshCtx + 0) progId; let sFc2 := sFc1.writeU64 (freshCtx + 8) 0
  let sFc3 := sFc2.writeU64 (freshCtx + 16) 0; let sFc4 := sFc3.writeU64 (freshCtx + 24) trailStart
  let sFc5 := sFc4.writeU64 (freshCtx + 32) 1
  have hFcOff : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 40 → (freshCtx + c).toNat = freshCtx.toNat + n := fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hFcHiEq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sFc5.mem x = s.mem x := fun x hx => by
    have hOut : ∀ (c : UInt64) (n : Nat), c.toNat = n → n + 8 ≤ 40 → ¬ inSpan (freshCtx + c) 8 x := fun c n hc hn hin => by
      have := hin.2; rw [hFcOff c n hc (by omega)] at this; have : (8 : UInt64).toNat = 8 := rfl; omega
    dsimp only [sFc5, sFc4, sFc3, sFc2, sFc1, sFc0]
    rw [mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 32 32 rfl (by decide)]; omega) (hOut 32 32 rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 24 24 rfl (by decide)]; omega) (hOut 24 24 rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 16 16 rfl (by decide)]; omega) (hOut 16 16 rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 8  8  rfl (by decide)]; omega) (hOut 8  8  rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 0  0  rfl (by decide)]; omega) (hOut 0  0  rfl (by decide))]
    exact hClkHi x hx
  obtain ⟨sFresh, hFreshOk, hFreshSpLo, hFreshSpHi, hFreshHiEq, hFreshCpi, hFreshCid, hFreshAl⟩ :
      ∃ sF : SvmState,
        Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx s.slot 0 true sFc5 = .ok () sF ∧
        512 ≤ sF.stackSp.toNat ∧ sF.stackSp.toNat ≤ freshCtx.toNat ∧
        (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF.mem x = sFc5.mem x) ∧
        sF.cpiHandler = sFc5.cpiHandler ∧ sF.callerProgramId = sFc5.callerProgramId ∧
        sF.txDataAllocated = sFc5.txDataAllocated := by
    have hMktData : (AccountView.dataPtr trailStart).toNat = trailStart.toNat + 88 :=
      dataPtr_toNat_of_lt (a := trailStart) (by omega)
    have hMktSpan : SpanValid (AccountView.dataPtr trailStart) Market.size :=
      ⟨by rw [hMktData]; omega, by rw [hMktData]; omega⟩
    have hLegEq : ∀ j : UInt64, j.toNat < 8 →
        Leg.read sFc5 (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j) = Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j) := fun j hj =>
      Leg.read_eq_of_mem_agree (hLegSpan j hj)
        (fun x hx => (hFcHiEq x (Nat.le_trans (hLegSpan j hj).1 hx.1)).symm)
    have hMktEq : Market.read sFc5 (AccountView.dataPtr trailStart) =
        Market.read s (AccountView.dataPtr trailStart) :=
      Market.read_eq_of_mem_agree hMktSpan
        (fun x hx => (hFcHiEq x (Nat.le_trans hMktSpan.1 hx.1)).symm)
    obtain ⟨hR0, hR16, hR24, hR32⟩ := fc_reads sFc0 freshCtx progId trailStart (by omega)
    have hFc5Sp : sFc5.stackSp = freshCtx := rfl
    have hSpFc5 : MathSpecs.StackRoom sFc5 192 := by
      unfold MathSpecs.StackRoom; rw [hFc5Sp]; omega
    have hOwnPtr : (AccountView.ownerPtr trailStart).toNat = trailStart.toNat + 40 :=
      ownerPtr_toNat_of_lt (by omega)
    have hKeyPtr : (AccountView.keyPtr trailStart).toNat = trailStart.toNat + 8 :=
      keyPtr_toNat_of_lt (by omega)
    have hMkOffN : (Leg.marketOff).toNat = 16 := rfl
    have hLpS := hLegSpan jA hjA
    have hLsz : Leg.size.toNat = 104 := rfl
    have hKeyLeg : (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA + Leg.marketOff).toNat = (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA).toNat + 16 :=
      by rw [u64_add_toNat_noWrap (by rw [hMkOffN]; have := hLpS.2; change _ < 2 ^ 64; omega), hMkOffN]
    have hLenOff : (trailStart + ABI.accDataLenOffset).toNat = trailStart.toNat + 80 :=
      by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
    have hStaleNe : (Market.read s (AccountView.dataPtr trailStart)).lastOracleSlot ≠ s.slot := fun h => by
      have := congrArg UInt64.toNat h
      omega
    obtain ⟨sV, hv, hstepV, htxV⟩ := vlmf_total (AccountView.dataPtr pfl) (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA) freshCtx s.slot
      trailStart progId (hLegSpan jA hjA) (hLegEq jA hjA) hMktEq hR0 hR16 hR24 hR32
      (fun h => by rw [h] at hTrHi; exact absurd hTrHi (by decide))
      (by rw [show sFc5.readU8 trailStart = sFc5.mem trailStart from rfl, hFcHiEq _ hTrHi]; exact hTrND)
      (by rw [op7_readPubkey_of_eqHi hFcHiEq (lo := STACK_MEM_HI) (by rw [hKeyPtr]; omega) (by rw [hKeyPtr]; omega),
            op7_readPubkey_of_eqHi hFcHiEq (lo := STACK_MEM_HI) (by rw [hKeyLeg]; have := hLpS.1; omega)
              (by rw [hKeyLeg]; have := hLpS.2; omega)]
          exact hTrKey)
      (by rw [op7_readPubkey_of_eqHi hFcHiEq (lo := STACK_MEM_HI) (by rw [hOwnPtr]; omega) (by rw [hOwnPtr]; omega),
            op7_readPubkey_of_eqHi hFcHiEq (lo := STACK_MEM_HI) hProgHi hProgNW]
          exact hTrOwn)
      (by rw [op7_readU64_of_eqHi hFcHiEq (lo := STACK_MEM_HI) (by rw [hLenOff]; omega) (by rw [hLenOff]; omega)]
          exact hTrLen)
      hTrMagic hOpen hRawPos hBkZero hEntryK hStaleNe hCachedMm (hSpFc5.mono (by omega)) hE1 hQm hDm
    have hFcNe : freshCtx ≠ 0 := fun h => by
      have h0 : freshCtx.toNat = 0 := by rw [h]; rfl
      omega
    obtain ⟨sF, hLoop, hLtx⟩ := freshLoop_open (AccountView.dataPtr pfl) freshCtx s.slot jA hjA sFc5 hLegSpan
      (fun j hj hne => by rw [hLegEq j hj]; exact hSkip j hj hne)
      (by rw [hLegEq jA hjA]; exact hActive) (by rw [hLegEq jA hjA]; exact hOpen)
      (by rw [hLegEq jA hjA]; exact hRefreshed) (by rw [hLegEq jA hjA]; exact hBkZero)
      (by rw [hLegEq jA hjA]; exact hLocked) hFcNe ⟨sV, hv, hstepV, htxV⟩
    obtain ⟨hMem, hStk⟩ := Percolator.Verify.TypedLiqMode1.checkAllLegsFreshLoop_stack
      (AccountView.dataPtr pfl) freshCtx s.slot 0 true hSpFc5 hLoop
    have hMeta := Percolator.Verify.TypedLiqMeta.mp_cafl (AccountView.dataPtr pfl) freshCtx s.slot true 8 0
      (by decide) sFc5 () sF hLoop
    refine ⟨sF, hLoop, ?_, ?_, fun x hx => hMem x (fun hh => ?_), hMeta.2.2.2.2.2.2.2, hMeta.2.2.2.2.2.2.1, hLtx⟩
    · have := hStk.1; rw [hFc5Sp] at this; omega
    · have := hStk.2; rw [hFc5Sp] at this; exact this
    · rcases hh with h | h
      · omega
      · exact h
  have hFreshEqS : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sFresh.mem x = s.mem x := fun x hx => (hFreshHiEq x hx).trans (hFcHiEq x hx)
  -- Step B: Portfolio & DEX accounting writes:
  let freeCap := s.readU64 (AccountView.dataPtr pfl + PflOff.capital); let remFree := freeCap - amount
  let lockedMm := s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm); let totIm := s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)
  let totCapDex := s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital); let vBalDex := s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)
  have hRdF : ∀ b off : UInt64, STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + off.toNat + 8 ≤ 2 ^ 64 → sFresh.readU64 (b + off) = s.readU64 (b + off) :=
    fun b off hb hnw => op7_readU64_of_eqHi hFreshEqS (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hRemNat : remFree.toNat = freeCap.toNat - amount.toNat := u64_sub_toNat_noWrap hCapGe
  have hTotGeIm : remFree + lockedMm ≥ totIm := UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap (by rw [hRemNat]; exact hNoOvTot), hRemNat]; exact hImOk)
  let sW1 := sFresh.writeU64 (AccountView.dataPtr pfl + PflOff.capital) remFree
  let sW2 := sW1.writeU64 (AccountView.dataPtr dex + DexOff.totalCapital) (totCapDex - amount)
  let sW3 := sW2.writeU64 (AccountView.dataPtr dex + DexOff.vaultBalance) (vBalDex - amount)
  have hPflCapN : (AccountView.dataPtr pfl + PflOff.capital).toNat = pfl.toNat + 176 := by have : PflOff.capital.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by omega), hFDataN, this]
  have hDexTCN : (AccountView.dataPtr dex + DexOff.totalCapital).toNat = dex.toNat + 184 := by have : DexOff.totalCapital.toNat = 96 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
  have hDexVBN : (AccountView.dataPtr dex + DexOff.vaultBalance).toNat = dex.toNat + 176 := by have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
  have hW3Out : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x → ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
      sW3.mem x = s.mem x := fun x hx hnp hnt hnv => by
    dsimp only [sW3, sW2, sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) hnv, mem_writeU64_outside_span _ _ _ _ (by omega) hnt, mem_writeU64_outside_span _ _ _ _ (by omega) hnp]; exact hFreshEqS x hx
  have hDsz : (88 + DexOff.size).toNat = 224 := (by decide)
  have hPsz : (88 + PflOff.size).toNat = 1064 := (by decide)
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have hDexNotPflCap : ∀ x, inSpan dex (88 + DexOff.size) x → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x := fun x hx hin => by
    have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjDP with h | h <;> omega
  have hSubTC : Dex.sub_totalCapital (AccountView.dataPtr dex) amount Err.arithmeticOverflow sW1 = .ok (totCapDex - amount) sW2 := by
    have hEq : sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = totCapDex := readU64_eq_of_memEqRange (by omega) fun x hx => by
      dsimp only [sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hDexNotPflCap x ⟨by have := hx.1; omega, by have := hx.2; omega⟩)]; exact hFreshEqS x (by have := hx.1; omega)
    refine (subU64At_ok_iff _ _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, rfl⟩
    · change amount.toNat ≤ (sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat
      rw [hEq]; exact hTotCapGe
    · change totCapDex - amount = sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount
      rw [hEq]
    · change (totCapDex - amount).toNat = (sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - amount.toNat
      rw [hEq]; exact u64_sub_toNat_noWrap hTotCapGe
  have hSubVB : Dex.sub_vaultBalance (AccountView.dataPtr dex) amount Err.arithmeticOverflow sW2 = .ok (vBalDex - amount) sW3 := by
    have hEq : sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = vBalDex := readU64_eq_of_memEqRange (by omega) fun x hx => by
      dsimp only [sW2, sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) (inSpan_disjoint_right (by omega) hx),
        mem_writeU64_outside_span _ _ _ _ (by omega) (hDexNotPflCap x ⟨by have := hx.1; omega, by have := hx.2; omega⟩)]; exact hFreshEqS x (by have := hx.1; omega)
    refine (subU64At_ok_iff _ _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, rfl⟩
    · change amount.toNat ≤ (sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
      rw [hEq]; exact hVaultBalGe
    · change vBalDex - amount = sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount
      rw [hEq]
    · change (vBalDex - amount).toNat = (sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - amount.toNat
      rw [hEq]; exact u64_sub_toNat_noWrap hVaultBalGe
  have hW3EqAcc : ∀ (a : AccountView) (sz : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      ∀ x, inSpan a sz x → sW3.mem x = s.mem x := fun a sz ha hd hp x hx =>
    hW3Out x (by have := hx.1; omega) (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hp with h | h <;> omega)
      (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hd with h | h <;> omega)
      (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hd with h | h <;> omega)
  have hW3AccU8 : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat < a.toNat + sz.toNat → sW3.mem p = s.mem p := fun a sz p ha hd hp h1 h2 => hW3EqAcc a sz ha hd hp p ⟨h1, h2⟩
  have hW3AccU32 : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat + 4 ≤ a.toNat + sz.toNat → p.toNat + 4 ≤ 2 ^ 64 → sW3.readU32 p = s.readU32 p := fun a sz p ha hd hp h1 h2 hnw =>
    readU32_eq_of_memEqRange hnw fun x hx => hW3EqAcc a sz ha hd hp x ⟨by have := hx.1; omega, by have := hx.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩
  have hW3AccU64 : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat + 8 ≤ a.toNat + sz.toNat → p.toNat + 8 ≤ 2 ^ 64 → sW3.readU64 p = s.readU64 p := fun a sz p ha hd hp h1 h2 hnw =>
    readU64_eq_of_memEqRange hnw fun x hx => hW3EqAcc a sz ha hd hp x ⟨by have := hx.1; omega, by have := hx.2; omega⟩
  have hW3AccPk : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat + 32 ≤ a.toNat + sz.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey sW3 p = readPubkey s p := fun a sz p ha hd hp h1 h2 hnw =>
    readPubkey_eq_of_memEqRange hnw fun x hx => hW3EqAcc a sz ha hd hp x ⟨by have := hx.1; omega, by have := hx.2; have : (32 : UInt64).toNat = 32 := rfl; omega⟩
  have h253 : ((88 : UInt64) + 165).toNat = 253 := (by decide)
  have h170 : ((88 : UInt64) + 82).toNat = 170 := (by decide)
  have c88 : (88 : UInt64).toNat = 88 := rfl
  have hW3DexKey : accKey sW3 dex = accKey s dex := by
    have hK := keyPtr_toNat_of_lt (a := dex) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => hW3Out x (by have := hx.1; omega)
      (hDexNotPflCap x ⟨by have := hx.1; omega, by have := hx.2; have : (32 : UInt64).toNat = 32 := rfl; omega⟩)
      (inSpan_disjoint_right (by have : (32 : UInt64).toNat = 32 := rfl; omega) hx)
      (inSpan_disjoint_right (by have : (32 : UInt64).toNat = 32 := rfl; omega) hx)
  have hW3TokKey   : accKey sW3 tokProg  = accKey s tokProg  := hW3AccPk tokProg  88         _ hTokHi   hDisjDT hDisjPT (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3VaultKey : accKey sW3 vaultPda = accKey s vaultPda := hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3MintKey  : accKey sW3 mint     = accKey s mint     := hW3AccPk mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3DestKey  : accKey sW3 destTok  = accKey s destTok  := hW3AccPk destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3VaultBal : splBalance sW3 vaultPda = splBalance s vaultPda := hW3AccU64 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
  have hW3DestBal  : splBalance sW3 destTok  = splBalance s destTok  := hW3AccU64 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
  have hW3Cpi : sW3.cpiHandler = defaultCpiHandler := hFreshCpi.trans (hClkCpi.trans hCpi)
  have hW3Cid : sW3.callerProgramId = s.callerProgramId := hFreshCid.trans hClkCid
  have hW3Al  : sW3.txDataAllocated = s.txDataAllocated := hFreshAl.trans hClkAl
  -- Step C: Execute constructive SPL `tokenTransferCheckedSigned_succeeds`!
  obtain ⟨sCpi, hCpiRun, hCpiVBal, hCpiDBal, hCpiFrame⟩ :=
    tokenTransferCheckedSigned_succeeds_agave (tokProg := tokProg) (vaultPda := vaultPda) (mint := mint) (destTok := destTok) (dex := dex)
      (amount := amount) (dec := s.mem (AccountView.dataPtr dex + DexOff.decimals))
      (bump := s.mem (AccountView.dataPtr dex + DexOff.vaultBump)) (tagU32 := TAG_DEX_VAULT) (s := sW3)
      hW3Cpi hFreshSpLo (by have : sFc5.stackSp.toNat = freshCtx.toNat := rfl; change sFresh.stackSp.toNat ≤ _; omega) (by rw [hW3Al]; exact hTxAlloc) (by rw [hW3Cid]; exact hCallerL)
      hDexHi (by omega) hTokHi hTokNW hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW
      (by rw [hW3AccU8 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; exact hVaultWr)
      (by rw [hW3AccU8 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; exact hDestWr)
      (hW3TokKey.trans hTokId)
      ((hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)).trans hVaultOwn)
      ((hW3AccPk mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)).trans hMintOwn)
      ((hW3AccPk destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)).trans hDestOwn)
      ((hW3AccU64 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans hVaultSz)
      ((hW3AccU64 mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans hMintSz)
      ((hW3AccU64 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans hDestSz)
      ((hW3AccU8 mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [u64_add_toNat_noWrap (by have : (45 : UInt64).toNat = 45 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (45 : UInt64).toNat = 45 := rfl; omega)]; have : (45 : UInt64).toNat = 45 := rfl; omega)).trans hMintInit)
      ((hW3AccU8 mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [u64_add_toNat_noWrap (by have : (44 : UInt64).toNat = 44 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (44 : UInt64).toNat = 44 := rfl; omega)]; have : (44 : UInt64).toNat = 44 := rfl; omega)).trans hMintDec)
      ((hW3AccU8 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; have : (108 : UInt64).toNat = 108 := rfl; omega)).trans hVaultSt)
      ((hW3AccU8 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; have : (108 : UInt64).toNat = 108 := rfl; omega)).trans hDestSt)
      ((hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by omega) (by omega) (by omega)).trans (hVaultMint.trans hW3MintKey.symm))
      ((hW3AccPk destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by omega) (by omega) (by omega)).trans (hDestMint.trans hW3MintKey.symm))
      ((hW3AccU32 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega)).trans hVaultNN)
      ((hW3AccU32 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega)).trans hDestNN)
      ((hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; have : (32 : UInt64).toNat = 32 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; have : (32 : UInt64).toNat = 32 := rfl; omega)).trans (hVaultAuth.trans hW3VaultKey.symm))
      (by rw [hW3VaultKey, hW3DestKey]; exact fun h => hDestNeV h.symm)
      (by rw [hW3MintKey, hW3DestKey]; exact hMintNeD)
      hDisjVD (by rw [hW3VaultBal]; exact hSplBal) (by rw [hW3DestBal]; exact hSplNoOv)
      (by rw [hW3DexKey, hW3VaultKey, hW3Cid]; exact hPda)
      (by rw [hW3VaultKey]; exact hPdaOffCurve)
  have hNotSpl : ∀ (a : AccountView) (sz : UInt64), spansDisjoint a sz vaultPda (88 + 165) → spansDisjoint a sz destTok (88 + 165) →
      ∀ x, inSpan a sz x → ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x ∧ ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x := fun a sz hv hd x hx => by
    have h64V : (AccountView.dataPtr vaultPda + 64).toNat = vaultPda.toNat + 152 := by have : (64 : UInt64).toNat = 64 := rfl; rw [u64_add_toNat_noWrap (by omega), hVDataN, this]
    have h64D : (AccountView.dataPtr destTok + 64).toNat = destTok.toNat + 152 := by have : (64 : UInt64).toNat = 64 := rfl; rw [u64_add_toNat_noWrap (by omega), hTDataN, this]
    have hx1 := hx.1; have hx2 := hx.2
    exact ⟨fun hin => by have := hin.1; have := hin.2; rcases hv with h | h <;> omega,
           fun hin => by have := hin.1; have := hin.2; rcases hd with h | h <;> omega⟩
  have hDecEq : sW3.mem (AccountView.dataPtr dex + DexOff.decimals) = s.mem (AccountView.dataPtr dex + DexOff.decimals) := by
    have ha : (AccountView.dataPtr dex + DexOff.decimals).toNat = dex.toNat + 94 := by have : DexOff.decimals.toNat = 6 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
    exact hW3Out _ (by omega) (hDexNotPflCap _ ⟨by omega, by omega⟩) (fun hin => by have := hin.1; omega) (fun hin => by have := hin.1; omega)
  have hBumpEq : sW3.mem (AccountView.dataPtr dex + DexOff.vaultBump) = s.mem (AccountView.dataPtr dex + DexOff.vaultBump) := by
    have ha : (AccountView.dataPtr dex + DexOff.vaultBump).toNat = dex.toNat + 93 := by have : DexOff.vaultBump.toNat = 5 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
    exact hW3Out _ (by omega) (hDexNotPflCap _ ⟨by omega, by omega⟩) (fun hin => by have := hin.1; omega) (fun hin => by have := hin.1; omega)
  refine ⟨sCpi, ?_,
    (readU64_eq_of_memEqRange (by omega) fun x hx => by have ⟨hv, hd⟩ := hNotSpl pfl (88 + PflOff.size) hDisjPV hDisjPD x ⟨by have := hx.1; omega, by have := hx.2; omega⟩; exact hCpiFrame x (by have := hx.1; omega) hv hd).trans
      ((readU64_eq_of_memEqRange (by omega) fun x hx => by
        dsimp only [sW3, sW2]; have hND : ∀ q : Ptr, dex.toNat ≤ q.toNat → q.toNat + 8 ≤ dex.toNat + 224 → ¬ inSpan q 8 x := fun _ hq1 hq2 hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjDP with h | h <;> omega
        rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hND _ (by omega) (by omega)), mem_writeU64_outside_span _ _ _ _ (by omega) (hND _ (by omega) (by omega))]).trans (SvmState.readU64_writeU64_same _ _ _)),
    (readU64_eq_of_memEqRange (by omega) fun x hx => by have ⟨hv, hd⟩ := hNotSpl dex (88 + DexOff.size) hDisjDV hDisjDD x ⟨by have := hx.1; omega, by have := hx.2; omega⟩; exact hCpiFrame x (by have := hx.1; omega) hv hd).trans
      ((readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span _ _ _ _ (by omega) (inSpan_disjoint_left (by omega) hx)).trans (SvmState.readU64_writeU64_same _ _ _)),
    (readU64_eq_of_memEqRange (by omega) fun x hx => by have ⟨hv, hd⟩ := hNotSpl dex (88 + DexOff.size) hDisjDV hDisjDD x ⟨by have := hx.1; omega, by have := hx.2; omega⟩; exact hCpiFrame x (by have := hx.1; omega) hv hd).trans (SvmState.readU64_writeU64_same _ _ _),
    by change splBalance sCpi vaultPda = _; rw [hCpiVBal, hW3VaultBal],
    by change splBalance sCpi destTok = _; rw [hCpiDBal, hW3DestBal],
    fun x hx hnp hnt hnv hnvb hndb => (hCpiFrame x hx hnvb hndb).trans (hW3Out x hx hnp hnt hnv)⟩
  unfold Core.VaultOps.handleWithdrawCollateral
  refine bind_step hParse (op7_req (by simp [hIxLen]) ?_)
  refine bind_step ((requireSigner_ok_iff ..).mpr ⟨hOwnerSig, rfl⟩) ?_
  refine bind_step ((requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩) (bind_step ((requireWritable_ok_iff ..).mpr ⟨hPflWr, rfl⟩) ?_)
  refine bind_step (op7_checkOwnedMagic hDexOwn hDexLen (by simpa [DexOff.magic, u64_add_0] using hDexMagic)) ?_
  refine bind_step (op7_checkOwnedMagic hPflOwn hPflLen (by simpa [PflOff.magic, u64_add_0] using hPflMagic)) ?_
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩) (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflOwner, rfl⟩) ?_)
  refine bind_step (op7_checkDexVault hTokND hMintND hVaultND hTokId hDexMint hDexVault) ?_
  refine bind_step ((requireKeyNe_ok_iff ..).mpr ⟨hDestNeV, rfl⟩) (op7_ld64 ?_)
  rw [hAmtLoad]
  refine op7_req (by simp [hAmtPos]) (bind_step hClkOk ?_)
  refine bind_step ((stackAlloc_ok_iff 40 freshCtx sClk sFc0).mpr ⟨rfl, rfl⟩) ?_
  refine op7_st64 (op7_st64 (op7_st64 (op7_st64 (op7_st64 (bind_step hFreshOk (op7_ld64 ?_))))))
  have hRdP (off : UInt64) (h : off.toNat + 8 ≤ 976) :
      sFresh.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) :=
    hRdF _ off (by omega) (by omega)
  have hRdD (off : UInt64) (h : off.toNat + 8 ≤ 136) :
      sFresh.readU64 (AccountView.dataPtr dex + off) = s.readU64 (AccountView.dataPtr dex + off) :=
    hRdF _ off (by omega) (by omega)
  refine bind_step ((checkedSub64_ok_iff ..).mpr ⟨?_, rfl, ?_, rfl⟩) ?_
  · change amount.toNat ≤ (sFresh.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat
    rw [hRdP _ (by decide)]; exact hCapGe
  · change (sFresh.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount).toNat =
      (sFresh.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat
    rw [hRdP _ (by decide)]; exact hRemNat
  have hCapF : sFresh.readU64 (AccountView.dataPtr pfl + PortfolioHeader.capitalOff) = freeCap :=
    hRdP _ (by decide)
  have hLmF : sFresh.readU64 (AccountView.dataPtr pfl + PortfolioHeader.totalLockedMmOff) = lockedMm :=
    hRdP _ (by decide)
  have hImF : sFresh.readU64 (AccountView.dataPtr pfl + PortfolioHeader.totalImOff) = totIm :=
    hRdP _ (by decide)
  rw [hCapF]
  unfold PortfolioHeader.get_totalLockedMm
  refine op7_ld64 ?_
  rw [hLmF]
  refine bind_step ((checkedAdd64_ok_iff ..).mpr ⟨?_, rfl, u64_add_toNat_noWrap ?_, rfl⟩) ?_
  · rw [hRemNat]; exact hNoOvTot
  · rw [hRemNat]; exact hNoOvTot
  unfold PortfolioHeader.get_totalIm
  refine op7_ld64 ?_
  rw [hImF]
  refine op7_req (by simpa using hTotGeIm) ?_
  unfold PortfolioHeader.set_capital
  refine op7_st64 ?_
  refine bind_step hSubTC (bind_step hSubVB ?_)
  unfold Dex.get_decimals Dex.get_vaultBump
  refine op7_ld8 ?_
  rw [show sW3.readU8 (AccountView.dataPtr dex + Dex.decimalsOff) = s.mem (AccountView.dataPtr dex + DexOff.decimals) from hDecEq]
  refine op7_ld8 ?_
  rw [show sW3.readU8 (AccountView.dataPtr dex + Dex.vaultBumpOff) = s.mem (AccountView.dataPtr dex + DexOff.vaultBump) from hBumpEq]
  exact hCpiRun

end Op7Open

end Percolator.Verify.TypedGeneralLiveness

#print axioms Percolator.Verify.TypedGeneralLiveness.op17_claimResolved_final_sweep
#print axioms Percolator.Verify.TypedGeneralLiveness.op13_clearDeadLeg_winddown_nonzero_oi
#print axioms Percolator.Verify.TypedGeneralLiveness.op7_withdraw_open_leg_stale_oracle
