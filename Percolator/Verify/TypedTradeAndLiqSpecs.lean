import Percolator.Core.TradeAndLiqOps
import Percolator.Verify.KernelSpecs.Primitives
import LeanSVM.Verify.TypedArrayExt
import LeanSVM.Verify.TypedCpiExt
import LeanSVM.Verify.TypedProgram

/-!
# Successful executions of the typed trading handlers

The observations below use the layout codecs at the actual states where the
handlers read or write the corresponding fields. In particular, liquidation
freshness concerns the state after victim settlement and before fee deduction.
-/

namespace Percolator.Verify.TypedTradeAndLiqSpecs

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels hiding getClockSlot


local macro "peel " h:ident " with " v:ident st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

local macro "skipStep " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

local macro "readByte " h:ident : tactic =>
  `(tactic| have $h := LeanSVM.Verify.bind_loadU8_ok $h)

local macro "readWord " h:ident : tactic =>
  `(tactic| have $h := LeanSVM.Verify.bind_loadU64_ok $h)

local macro "passCheck " h:ident " with " hc:ident : tactic =>
  `(tactic| obtain ⟨$hc, $h⟩ := LeanSVM.Verify.bind_require_ok $h)

private theorem ifRun {α : Type} {p : Prop} [Decidable p] {a b : SolanaM α}
    {s t : SvmState} {v : α} (h : (if p then a else b) s = .ok v t) :
    (p ∧ a s = .ok v t) ∨ (¬ p ∧ b s = .ok v t) := by
  by_cases hp : p
  · exact Or.inl ⟨hp, by simpa only [ite_eq_left hp] using h⟩
  · exact Or.inr ⟨hp, by simpa only [ite_eq_right hp] using h⟩

/-- A typed view of the portfolio slot at the runtime address. -/
abbrev legAt (s : SvmState) (portfolio i : Ptr) : Leg :=
  portfolioLayout.readSlot s portfolio i

private theorem nextIndex {i : UInt64} (hi : i.toNat < 8) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]

/-- The quote header in any successful validation has the requested sequence. -/
theorem matcherHeader_valid {p seq : UInt64} {s t : SvmState}
    (h : validateMatcherHeader p seq s = .ok () t) :
    let hdr := MatcherRetHeader.read s p
    hdr.magic = MAGIC_MRET ∧ hdr.status = 0 ∧ hdr.seq = seq ∧ t = s := by
  unfold validateMatcherHeader at h
  have h := LeanSVM.Verify.bind_loadU32_ok h
  have h := LeanSVM.Verify.bind_loadU32_ok h
  readWord h
  obtain ⟨hc, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨hc.1.1, hc.1.2, hc.2, rfl⟩

/-- Exact bounds, including the economic buy/sell limit, on a returned quote. -/
theorem matcherLeg_valid {p maxQty limitPrice : UInt64} {buy : UInt8}
    {price qty : UInt64} {s t : SvmState}
    (h : validateMatcherLeg p maxQty limitPrice buy s = .ok (price, qty) t) :
    price = s.readU64 (p + 0) ∧ qty = s.readU64 (p + 8) ∧
    0 < price ∧ price ≤ MAX_PRICE ∧ 0 < qty ∧ qty ≤ maxQty ∧
    (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) ∧
    (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) ∧ t = s := by
  unfold validateMatcherLeg at h
  readWord h
  readWord h
  passCheck h with hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases ifRun h with ⟨hl, h⟩ | ⟨hl, h⟩
  · rcases ifRun h with ⟨hd, h⟩ | ⟨hd, h⟩
    · passCheck h with hLimit
      obtain ⟨he, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      cases he
      exact ⟨rfl, rfl, hb.1.1.1, hb.1.1.2, hb.1.2, hb.2,
        fun _ _ => of_decide_eq_true hLimit, fun _ hz => by simp [hz] at hd, rfl⟩
    · passCheck h with hLimit
      obtain ⟨he, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      cases he
      exact ⟨rfl, rfl, hb.1.1.1, hb.1.1.2, hb.1.2, hb.2,
        fun _ hn => by simp [hn] at hd, fun _ _ => of_decide_eq_true hLimit, rfl⟩
  · obtain ⟨he, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    cases he
    exact ⟨rfl, rfl, hb.1.1.1, hb.1.1.2, hb.1.2, hb.2,
      fun hn => by simp [hn] at hl, fun hn => by simp [hn] at hl, rfl⟩

/-! These local frame proofs follow the checks in the typed freshness kernels. -/

private theorem verifyLegFreshAgainstMkt_spec (pflData lp mkt progId curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s 24)
    (hok : verifyLegFreshAgainstMkt pflData lp mkt progId curSlot requireLocked s = .ok () s') :
    KernelSpecs.AccMemUnchanged s s' ∧ StackStep s s' 24 := by
  unfold verifyLegFreshAgainstMkt at hok
  rcases LeanSVM.Verify.bind_pureM_ok (PureM.requireKeyEq _ _ _) hok with ⟨_, _, hok⟩
  rcases bind_pureM_ok (PureM.dataLen _) hok with ⟨_, _, hok⟩
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU32_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok
  by_cases hNorm : (s.readU8 (lp + Leg.bankruptMarkOff) == 0 || requireLocked) = true
  · simp only [hNorm, ↓reduceIte] at hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU8_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨effRaw, s1, hEff, hok⟩
    have ⟨hAcc1, hSt1⟩ : KernelSpecs.AccMemUnchanged s s1 ∧ StackStep s s1 8 := by
      unfold sideEffQty effQtyCeil at hEff
      have hEff := bind_loadU64_ok hEff
      have hEff := bind_loadU64_ok hEff
      by_cases hr : (s.readU64 (AccountView.dataPtr mkt + if (s.readU8 (lp + Leg.sideOff) == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) == 0) = true
      · simp only [hr, ↓reduceIte] at hEff
        obtain ⟨_, hs1⟩ := (pure_ok_iff _ _ _ _).mp hEff
        subst s1
        exact ⟨fun _ _ => rfl, StackStep.refl s 8⟩
      · simp only [hr] at hEff
        by_cases hge : s.readU64 (AccountView.dataPtr mkt + if (s.readU8 (lp + Leg.sideOff) == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) ≥
            s.readU64 (AccountView.dataPtr mkt + if (s.readU8 (lp + Leg.sideOff) == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff)
        · simp only [hge, ↓reduceIte] at hEff
          obtain ⟨_, hs1⟩ := (pure_ok_iff _ _ _ _).mp hEff
          subst s1
          exact ⟨fun _ _ => rfl, StackStep.refl s 8⟩
        · simp only [hge, ↓reduceIte] at hEff
          have ⟨_, _, _, _, _, hSt1, hAcc1, _, _⟩ :=
            MathSpecs.mulDiv64Ceil_full_spec _ _ _ effRaw s s1 (hSp.mono (by omega)) hEff
          exact ⟨hAcc1, hSt1⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨expMm, s2, hMm, hok⟩
    change Program.computeMarginWithFloor _ _ _ _ _ = _ at hMm
    have ⟨_, hAcc2, hSt2⟩ := KernelSpecs.computeMarginWithFloor_spec effRaw _ _ _ expMm s1 s2 (hSt1.room_after (need := 16) hSp) hMm
    have hok := bind_loadU64_ok hok
    rw [require_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_trans hAcc2 hAcc1, hSt1.trans hSt2⟩
  · simp only [hNorm, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨loss, s1, hCeil, hok⟩
    change Program.mulDiv64CeilSat _ _ _ _ = _ at hCeil
    have ⟨_, hAcc1, hSt1⟩ := KernelSpecs.mulDiv64CeilSat_spec _ _ (POS_SCALE * K_SCALE) loss s s1 (hSp.mono (by omega)) (by decide) hCeil
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    rw [require_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨hAcc1, KernelSpecs.stackStep_mono hSt1 (by omega)⟩

private theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (findMktInArrLoop mktArr lpKey i count) := by
  intro s r s' hok
  unfold findMktInArrLoop at hok
  by_cases hlt : i < count
  · simp only [hlt, ↓reduceDIte] at hok
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.pubkeyEq _ _) hok with ⟨eqB, _, hok⟩
    cases eqB
    · simp only [Bool.false_eq_true, ↓reduceIte] at hok
      exact findMktInArrLoop_pure mktArr lpKey (i + 1) count s r s' hok
    · simp only [↓reduceIte, pure_ok_iff] at hok; exact hok.2
  · simp only [hlt, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
termination_by (count.toNat - i.toNat)
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hltN : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

private theorem findMktInTrailLoop_pure (cur lpKey rem : UInt64) :
    PureM (findMktInTrailLoop cur lpKey rem) := by
  intro s r s' hok
  unfold findMktInTrailLoop at hok
  by_cases hpos : rem > 0
  · simp only [hpos, ↓reduceDIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨tag, s1, hTag, hok⟩
    rw [rawLoadU8_ok_iff] at hTag; rcases hTag with ⟨_, hs1⟩; subst s1
    by_cases hnd : (tag == ABI.nonDupMarker) = true
    · simp only [hnd, ↓reduceIte] at hok
      rcases bind_pureM_ok (PureM.pubkeyEq _ _) hok with ⟨eqB, _, hok⟩
      cases eqB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hok
        rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨nxt, _, hok⟩
        exact findMktInTrailLoop_pure nxt lpKey (rem - 1) s r s' hok
      · simp only [↓reduceIte, pure_ok_iff] at hok; exact hok.2
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hok
      rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨nxt, _, hok⟩
      exact findMktInTrailLoop_pure nxt lpKey (rem - 1) s r s' hok
  · simp only [hpos, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
termination_by rem.toNat
decreasing_by
  all_goals
    have hposN : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp hpos
    have h1 : (1 : UInt64).toNat = 1 := rfl
    change (rem - 1).toNat < rem.toNat
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega

private theorem verifyLegMktFresh_spec (pflData lp freshCtx curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s 24)
    (hok : verifyLegMktFresh pflData lp freshCtx curSlot requireLocked s = .ok () s') :
    KernelSpecs.AccMemUnchanged s s' ∧ StackStep s s' 24 := by
  unfold verifyLegMktFresh at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  rcases KernelSpecs.do_if_val_jp_ok hok with ⟨m1, s1, hM1, hok⟩
  have hs1 : s1 = s := by
    by_cases hna : s.readU64 (freshCtx + 16) > 0
    · simp only [hna, ↓reduceIte] at hM1; exact findMktInArrLoop_pure _ _ _ _ s m1 s1 hM1
    · simp only [hna, ↓reduceIte, pure_ok_iff] at hM1; exact hM1.2
  subst s1
  dsimp only at hok
  have hTail : ∃ mFound,
      (do
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        verifyLegFreshAgainstMkt pflData lp mFound (s.readU64 (freshCtx + 0)) curSlot requireLocked) s = .ok () s' := by
    by_cases hm1 : (m1 != 0) = true
    · simp only [hm1, ↓reduceIte] at hok; rw [bind_ok_iff] at hok; rcases hok with ⟨mF, s2, hP, hT⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact ⟨mF, hT⟩
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases htc : s.readU64 (freshCtx + 32) > 0
      · simp only [htc, ↓reduceIte] at hok; rw [bind_ok_iff] at hok; rcases hok with ⟨mF, s2, hTr, hT⟩
        have hs2 : s2 = s := findMktInTrailLoop_pure _ _ _ s mF s2 hTr; subst s2; exact ⟨mF, hT⟩
      · simp only [htc, ↓reduceIte] at hok; rw [bind_ok_iff] at hok; rcases hok with ⟨mF, s2, hP, hT⟩
        rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact ⟨mF, hT⟩
  rcases hTail with ⟨mFound, hok⟩
  have ⟨_, hok⟩ := bind_require_ok hok
  exact verifyLegFreshAgainstMkt_spec pflData lp mFound _ curSlot requireLocked s s' hSp hok

/-- A successful check certifies each open slot at its own visit. The callback
for a live market is kept explicit so the statement also applies to arbitrary
SVM states before deriving a common account-memory snapshot. -/
private def FreshVisits (portfolio slot : Ptr) (first : Nat) (s : SvmState) : Prop :=
  ∀ j : UInt64, first ≤ j.toNat → j.toNat < 8 →
    ∃ visit : SvmState,
      (j.toNat = first → visit = s) ∧
      (StackRoom s ((8 - first) * 24) → KernelSpecs.AccMemUnchanged s visit) ∧
      ((legAt visit portfolio j).active ≠ 0 →
        (legAt visit portfolio j).side ≠ SIDE_FLAT →
        (legAt visit portfolio j).lastRefreshSlot = slot)

private theorem freshVisits {portfolio context slot i : Ptr} {locked : Bool} {s t : SvmState}
    (h : checkAllLegsFreshLoop portfolio context slot i locked s = .ok () t) :
    FreshVisits portfolio slot i.toNat s := by
  intro j hij hj
  have hi : i.toNat < 8 := by omega
  have hin : ¬ i ≥ MAX_LEGS := fun hh => Nat.not_le_of_lt hi (UInt64.le_iff_toNat_le.mp hh)
  rw [checkAllLegsFreshLoop, dite_eq_right hin] at h
  readByte h
  have visitRest (mid : SvmState)
      (hNext : checkAllLegsFreshLoop portfolio context slot (i + 1) locked mid = .ok () t)
      (hne : j ≠ i)
      (hFrame : StackRoom s ((8 - i.toNat) * 24) →
        KernelSpecs.AccMemUnchanged s mid ∧ StackRoom mid ((8 - (i + 1).toNat) * 24)) :
      ∃ visit, (j.toNat = i.toNat → visit = s) ∧
        (StackRoom s ((8 - i.toNat) * 24) → KernelSpecs.AccMemUnchanged s visit) ∧
        ((legAt visit portfolio j).active ≠ 0 →
          (legAt visit portfolio j).side ≠ SIDE_FLAT →
          (legAt visit portfolio j).lastRefreshSlot = slot) := by
    have hn : i.toNat ≠ j.toNat := fun hh => hne (UInt64.toNat_inj.mp hh.symm)
    obtain ⟨visit, _, hNextFrame, hv⟩ := freshVisits hNext j (by rw [nextIndex hi]; omega) hj
    exact ⟨visit, fun heq => by omega, fun hr =>
      (hFrame hr).1.trans (hNextFrame (hFrame hr).2), hv⟩
  have hNoWrite : StackRoom s ((8 - i.toNat) * 24) →
      KernelSpecs.AccMemUnchanged s s ∧ StackRoom s ((8 - (i + 1).toNat) * 24) := by
    intro hr
    exact ⟨KernelSpecs.AccMemUnchanged.refl s, hr.mono (by rw [nextIndex hi]; omega)⟩
  have hLiveFrame {mid : SvmState}
      (hLive : verifyLegMktFresh portfolio (legPtrAt portfolio i) context slot locked s = .ok () mid)
      (hr : StackRoom s ((8 - i.toNat) * 24)) :
      KernelSpecs.AccMemUnchanged s mid ∧ StackRoom mid ((8 - (i + 1).toNat) * 24) := by
    have ⟨hMem, hStack⟩ := verifyLegMktFresh_spec _ _ _ _ _ _ _
      (hr.mono (by omega)) hLive
    exact ⟨hMem, hStack.room_after (hr.mono (by rw [nextIndex hi]; omega))⟩
  rcases ifRun h with ⟨ha, h⟩ | ⟨ha, h⟩
  · readByte h
    rcases ifRun h with ⟨hs, h⟩ | ⟨hs, h⟩
    · readWord h
      passCheck h with hSlot
      by_cases he : j = i
      · subst j
        exact ⟨s, fun _ => rfl, fun _ => KernelSpecs.AccMemUnchanged.refl _, fun _ _ => beq_iff_eq.mp hSlot⟩
      · rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
        · readByte h
          readWord h
          readWord h
          passCheck h with hLock
          rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
          · peel h with ignored after hVerify
            exact visitRest after h he (hLiveFrame hVerify)
          · exact visitRest s h he hNoWrite
        · rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
          · peel h with ignored after hVerify
            exact visitRest after h he (hLiveFrame hVerify)
          · exact visitRest s h he hNoWrite
    · by_cases he : j = i
      · subst j
        exact ⟨s, fun _ => rfl, fun _ => KernelSpecs.AccMemUnchanged.refl _, fun _ hn => False.elim (hs (bne_iff_ne.mpr hn))⟩
      · exact visitRest s h he hNoWrite
  · by_cases he : j = i
    · subst j
      exact ⟨s, fun _ => rfl, fun _ => KernelSpecs.AccMemUnchanged.refl _, fun hn => False.elim (ha (bne_iff_ne.mpr hn))⟩
    · exact visitRest s h he hNoWrite
termination_by 8 - i.toNat
decreasing_by rw [nextIndex hi]; omega

/-- On a portfolio account, the per-index observations refer to a single
snapshot whenever the freshness loop has its stack budget. -/
theorem checkAllLegsFreshLoop_snapshot {portfolio context slot : Ptr} {locked : Bool}
    {s post : SvmState} (hp : portfolioLayout.frame portfolio) (room : StackRoom s 192)
    (h : checkAllLegsFreshLoop portfolio context slot 0 locked s = .ok () post) :
    ∀ j : UInt64, j.toNat < 8 → (legAt s portfolio j).active ≠ 0 →
      (legAt s portfolio j).side ≠ SIDE_FLAT → (legAt s portfolio j).lastRefreshSlot = slot := by
  intro j hj
  obtain ⟨visit, _, hFrame, hFresh⟩ := freshVisits h j (Nat.zero_le _) hj
  have hSpan := portfolioLayout.slot_spanValid hp hj
  have hEq := Leg.read_eq_of_mem_agree hSpan
    (fun x hx => (hFrame room) x (Nat.not_lt_of_ge (Nat.le_trans hSpan.1 hx.1)))
  have hSame : legAt s portfolio j = legAt visit portfolio j := hEq
  rw [hSame]
  exact hFresh

/-- Successful IM checking yields the exact capital inequality on the header
read after the freshness walk. -/
theorem requirePortfolioIm_header {portfolio context slot : Ptr} {s post : SvmState}
    (h : requirePortfolioIm portfolio context slot s = .ok () post) :
    checkAllLegsFreshLoop portfolio context slot 0 true s = .ok () post ∧
      (PortfolioHeader.read post portfolio).totalIm.toNat ≤
        (PortfolioHeader.read post portfolio).capital.toNat +
          (PortfolioHeader.read post portfolio).totalLockedMm.toNat := by
  unfold requirePortfolioIm at h
  peel h with fresh checked hFresh
  readWord h
  readWord h
  peel h with total afterAdd hAdd
  have hAddSpec := (checkedAdd64_ok_iff _ _ _ _ _).mp hAdd
  have hs := hAddSpec.2.2.2
  subst afterAdd
  readWord h
  obtain ⟨hGe, he⟩ := (require_ok_iff _ _ _ _ _).mp h
  subst post
  refine ⟨?_, ?_⟩
  · cases fresh
    exact hFresh
  · have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
    rw [hAddSpec.2.2.1] at hLe
    exact hLe

/-- An opening execution of the bilateral core runs both IM checks after
crediting both legs. This applies to a mode-zero matcher settlement. -/
theorem tradeCore_openImChecks {dex market long short args : Ptr} {s post : SvmState}
    (mode : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore dex market long short args s = .ok () post) :
    ∃ (context slot : UInt64) (beforeLong beforeShort : SvmState),
      requirePortfolioIm long context slot beforeLong = .ok () beforeShort ∧
      requirePortfolioIm short context slot beforeShort = .ok () post := by
  unfold tradeCore at h
  readWord h
  readByte h
  readByte h
  readWord h
  readWord h
  readWord h
  passCheck h with hQuantity
  readByte h
  peel h with slot clockState hClock
  readWord h
  simp only [mode, beq_self_eq_true, ↓reduceIte] at h
  passCheck h with hActive
  skipStep h -- oracle freshness
  skipStep h -- long slot
  skipStep h -- short slot
  readByte h
  readByte h
  passCheck h with hLongSide
  passCheck h with hShortSide
  skipStep h -- long settlement
  skipStep h -- short settlement
  skipStep h -- execution spread
  readWord h -- long OI
  readWord h -- short OI
  readWord h -- long raw basis
  readWord h -- short raw basis
  readWord h -- maximum OI
  skipStep h -- new long OI
  skipStep h -- new short OI
  passCheck h with hOi
  readWord h -- mark price
  skipStep h -- opening notional
  passCheck h with hNotional
  skipStep h -- long raw addition
  skipStep h -- short raw addition
  skipStep h -- new long raw basis
  skipStep h -- new short raw basis
  passCheck h with hRaw
  skipStep h -- long ADL
  skipStep h -- short ADL
  readWord h
  skipStep h -- new long leg basis
  readWord h
  skipStep h -- new short leg basis
  skipStep h -- long effective quantity
  skipStep h -- short effective quantity
  passCheck h with hEffective
  readWord h -- fee rate
  skipStep h -- fee calculation
  rcases ifRun h with ⟨hFee, h⟩ | ⟨_, h⟩ <;>
    (first
     | have hPositive := hFee
       readWord h
       readWord h
       passCheck h with hFunds
       skipStep h
       skipStep h
       skipStep h
       skipStep h
     | skip)
  all_goals
    skipStep h -- six market writes
    skipStep h
    skipStep h
    skipStep h
    skipStep h
    skipStep h
    skipStep h -- credit the long leg
    skipStep h -- credit the short leg
    peel h with im beforeShort hLong
    exact ⟨_, slot, _, beforeShort, by cases im; exact hLong, h⟩

/-- The bilateral trail starts after the raw slot 5 cursor. Advancing from
the canonical short-owner pointer would be wrong in the self-owner case. -/
theorem tradeTrailingCursor {s pre : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} {W : Ptr → Prop} (hv : ValidSerializedInput pre input specs ixLen)
    (hf : MemStackOr pre s W) (h4 : 4 < specs.length) (h5 : 5 < specs.length)
    (hFrame4 : ∀ x, inSpan (nthCursorAt input specs 4) (accHeaderSize (specs[4]'h4)) x → ¬ W x)
    (hFrame5 : ∀ x, inSpan (nthCursorAt input specs 5) (accHeaderSize (specs[5]'h5)) x → ¬ W x) :
    (do
        let ownerRaw ← AccountView.nextCursor (nthCursorAt input specs 4)
        AccountView.nextCursor ownerRaw) s = .ok (nthCursorAt input specs 6) s := by
  have hNext4 := (hf.validInput_cursor_readback hv h4 hFrame4).1
  have hNext5 := (hf.validInput_cursor_readback hv h5 hFrame5).1
  exact (bind_ok_iff _ _ _ _ _).mpr ⟨_, s, hNext4, hNext5⟩

/-- The signer and alias checks are consequences of the handler's own successful
prefix. The short owner is stated at the logical slot, including a slot-3 stub. -/
theorem handleTrade_spec
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (h : handleTrade ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ b : TradePrefixAccs.Bundle c metas signers ix progId,
      b.ownerLKey ∈ signers ∧ b.ownerSKey ∈ signers ∧
      (b.ownerSCanon.val = 5 ∨ b.ownerSCanon.val = 3) ∧
      b.pflLKey ≠ b.pflSKey := by
  unfold handleTrade at h
  peel h with accounts pre hParse
  rcases accounts with ⟨dex, mkt, pflL, ownerL, pflS, ownerS, slice, pid⟩
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    TradePrefixAccs.unpack_sound bounds hParse
  dsimp only at h
  passCheck h with hLen
  peel h with signedL stateL hSigL
  obtain ⟨hL, rfl⟩ := b.tx.lift_checkSigner b.ownerL_nonDup hSigL
  peel h with signedS stateS hSigS
  obtain ⟨hS, rfl⟩ := b.tx.lift_checkSigner b.ownerS_canon_nonDup hSigS
  obtain ⟨_, _, h⟩ :=
    LeanSVM.Verify.bind_pureM_ok (PureM.requireWritable _) h
  obtain ⟨_, _, h⟩ :=
    LeanSVM.Verify.bind_pureM_ok (PureM.requireWritable _) h
  obtain ⟨_, _, h⟩ :=
    LeanSVM.Verify.bind_pureM_ok (PureM.requireWritable _) h
  obtain ⟨_, _, h⟩ :=
    LeanSVM.Verify.bind_pureM_ok (PureM.requireWritable _) h
  peel h with units stateNe hNe
  obtain ⟨hne, _⟩ := (requireKeyNe_ok_iff _ _ _ _ _).mp hNe
  rw [b.tx.lift_read_keyPtr b.pflL_nonDup, b.tx.lift_read_keyPtr b.pflS_nonDup] at hne
  exact ⟨b, hL, by simpa only [TradePrefixAccs.Bundle.ownerSKey, ← b.ownerS_canon_key] using hS, b.ownerS_canon_cases, hne⟩

/-- Amount selected by the fee cap, using the checked sum read after settlement. -/
def liquidationFee (maxFee freeCap legLock : Nat) : Nat :=
  min maxFee (freeCap + legLock)

/-- A zero fee skips the transfer. A positive fee is the exact requested SPL amount. -/
def LiquidationFeeTransfer (dex liqTok mint vault tokProg : AccountView)
    (fee : UInt64) : Prop :=
  fee = 0 ∨ ∃ (decimals bump : UInt8) (pre post : SvmState),
    LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault fee decimals
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump pre = .ok () post

private theorem feeFromCheckedAdd {freeCap legLock avail maxFee : UInt64} {s t : SvmState}
    (h : checkedAdd64 freeCap legLock s = .ok avail t) :
    (if maxFee < avail then maxFee else avail).toNat =
      liquidationFee maxFee.toNat freeCap.toNat legLock.toNat := by
  have hSum := ((checkedAdd64_ok_iff _ _ _ _ _).mp h).2.2.1
  by_cases hlt : maxFee < avail
  · rw [ite_eq_left hlt, liquidationFee, ← hSum,
      Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt))]
  · have hle := Nat.le_of_not_gt (fun hh => hlt (UInt64.lt_iff_toNat_lt.mpr hh))
    rw [ite_eq_right hlt, liquidationFee, ← hSum, Nat.min_eq_right hle]

private theorem feeTransfer_of_success {dex mkt victim liqTok mint vault tokProg : AccountView}
    {leg avail posPnl remRaw mark fee freeCap legLock : UInt64} {side : UInt8}
    {tail : SolanaM Unit} {s post : SvmState}
    (h : (do
      if remRaw > 0 then
        let minMm ← Market.get_minMm (AccountView.dataPtr mkt)
        let mmBps ← Market.get_mmBps (AccountView.dataPtr mkt)
        let remEff ← sideEffQty (AccountView.dataPtr mkt) side remRaw
        let remCap ← sideCloseCap (AccountView.dataPtr mkt) side remRaw
        let remMm ← computeMarginWithFloor remEff mark mmBps minMm
        let postEq ← checkedAdd64 (avail - fee) posPnl
        SolanaM.require (remCap > 0 && remEff > 0 && avail - fee > 0 && postEq ≥ remMm && remMm ≥ minMm) PErr.invalidParams
      if fee > 0 then
        let feeFree := if fee < freeCap then fee else freeCap
        let feeLock := fee - feeFree
        if feeFree > 0 then
          PortfolioHeader.set_capital (AccountView.dataPtr victim) (freeCap - feeFree)
        if feeLock > 0 then
          Leg.set_lockedMm leg (legLock - feeLock)
          let _ ← PortfolioHeader.sub_totalLockedMm (AccountView.dataPtr victim) feeLock
        let _ ← Dex.sub_totalCapital (AccountView.dataPtr dex) fee
        let _ ← Dex.sub_vaultBalance (AccountView.dataPtr dex) fee
        let dec ← Dex.get_decimals (AccountView.dataPtr dex)
        let bump ← Dex.get_vaultBump (AccountView.dataPtr dex)
        LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault fee dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump
      tail) s = .ok () post) :
    LiquidationFeeTransfer dex liqTok mint vault tokProg fee := by
  rcases ifRun h with ⟨hPartial, h⟩ | ⟨_, h⟩ <;>
    (first
     | have hRem := hPartial
       readWord h
       readWord h
       skipStep h
       skipStep h
       skipStep h
       skipStep h
       passCheck h with hPostFee
     | skip)
  all_goals
    rcases ifRun h with ⟨hPos, h⟩ | ⟨hZero, h⟩
    · right
      rcases ifRun h with ⟨hFree, h⟩ | ⟨_, h⟩ <;>
        (first | have hFreePos := hFree; skipStep h | skip)
      all_goals
        rcases ifRun h with ⟨hLocked, h⟩ | ⟨_, h⟩ <;>
          (first | have hLockedPos := hLocked; skipStep h; skipStep h | skip)
      all_goals
        skipStep h -- DEX total capital debit
        skipStep h -- DEX vault balance debit
        peel h with decimals dState hDec
        peel h with bump bState hBump
        peel h with transferred transferPost hTransfer
        exact ⟨decimals, bump, _, transferPost, hTransfer⟩
    · left
      exact UInt64.toNat_inj.mp
        (Nat.eq_zero_of_not_pos (fun hn => hZero (UInt64.lt_iff_toNat_lt.mpr hn)))

private theorem liquidation_after_fresh {dex mkt victim liqTok mint vault tokProg : AccountView}
    {leg posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64} {mode side : UInt8}
    {tail : SolanaM Unit} {s post : SvmState}
    (h : (do
      let avail ← checkedAdd64 freeCap legLock
      let eq ← checkedAdd64 avail posPnl
      SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
      SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
      let mark ← Market.get_markPrice (AccountView.dataPtr mkt)
      let closeEff ← sideEffQty (AccountView.dataPtr mkt) side rawClose
      let notional ← mulDiv64Ceil closeEff mark POS_SCALE
      let maxFee ← mulDiv64 notional (← Market.get_liqFeeBps (AccountView.dataPtr mkt)) BPS_DEN
      let fee := if maxFee < avail then maxFee else avail
      if remRaw > 0 then
        let minMm ← Market.get_minMm (AccountView.dataPtr mkt)
        let mmBps ← Market.get_mmBps (AccountView.dataPtr mkt)
        let remEff ← sideEffQty (AccountView.dataPtr mkt) side remRaw
        let remCap ← sideCloseCap (AccountView.dataPtr mkt) side remRaw
        let remMm ← computeMarginWithFloor remEff mark mmBps minMm
        let postEq ← checkedAdd64 (avail - fee) posPnl
        SolanaM.require (remCap > 0 && remEff > 0 && avail - fee > 0 && postEq ≥ remMm && remMm ≥ minMm) PErr.invalidParams
      if fee > 0 then
        let feeFree := if fee < freeCap then fee else freeCap
        let feeLock := fee - feeFree
        if feeFree > 0 then
          PortfolioHeader.set_capital (AccountView.dataPtr victim) (freeCap - feeFree)
        if feeLock > 0 then
          Leg.set_lockedMm leg (legLock - feeLock)
          let _ ← PortfolioHeader.sub_totalLockedMm (AccountView.dataPtr victim) feeLock
        let _ ← Dex.sub_totalCapital (AccountView.dataPtr dex) fee
        let _ ← Dex.sub_vaultBalance (AccountView.dataPtr dex) fee
        let dec ← Dex.get_decimals (AccountView.dataPtr dex)
        let bump ← Dex.get_vaultBump (AccountView.dataPtr dex)
        LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault fee dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump
      tail) s = .ok () post) :
    ∃ maxFee fee : UInt64, fee.toNat = liquidationFee maxFee.toNat freeCap.toNat legLock.toNat ∧
      LiquidationFeeTransfer dex liqTok mint vault tokProg fee := by
  peel h with avail afterAvail hAvail
  skipStep h
  passCheck h with hUnhealthy
  passCheck h with hModeRule
  readWord h
  skipStep h
  skipStep h
  readWord h
  peel h with maxFee beforePartial hMax
  exact ⟨maxFee, _, feeFromCheckedAdd hAvail, feeTransfer_of_success h⟩

/-- The liquidation reaches the unconditional freshness check in both modes.
Each active non-flat leg is checked before either fee charging or position
takeover. Flat claim slots are outside the loop's freshness requirement. -/
theorem handleLiquidate_spec {input : Ptr} {s post : SvmState}
    (h : handleLiquidate input s = .ok () post) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr) (parsed : SvmState) (slot context : UInt64) (beforeFresh afterFresh : SvmState),
      LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed ∧
      checkAllLegsFreshLoop (AccountView.dataPtr victim) context slot 0 false beforeFresh =
        .ok () afterFresh ∧
      (∀ j : UInt64, j.toNat < 8 →
        ∃ visit : SvmState,
          ((legAt visit (AccountView.dataPtr victim) j).active ≠ 0 →
           (legAt visit (AccountView.dataPtr victim) j).side ≠ SIDE_FLAT →
           (legAt visit (AccountView.dataPtr victim) j).lastRefreshSlot = slot)) ∧
      (portfolioLayout.frame (AccountView.dataPtr victim) → StackRoom beforeFresh 192 →
        ∀ j : UInt64, j.toNat < 8 →
          (legAt beforeFresh (AccountView.dataPtr victim) j).active ≠ 0 →
          (legAt beforeFresh (AccountView.dataPtr victim) j).side ≠ SIDE_FLAT →
          (legAt beforeFresh (AccountView.dataPtr victim) j).lastRefreshSlot = slot) ∧
      ∃ (i : UInt64) (settled : SvmState) (maxFee fee : UInt64),
        fee.toNat = liquidationFee maxFee.toNat
          (PortfolioHeader.read settled (AccountView.dataPtr victim)).capital.toNat
          (legAt settled (AccountView.dataPtr victim) i).lockedMm.toNat ∧
        LiquidationFeeTransfer dex liqTok mint vault tokProg fee := by
  unfold handleLiquidate at h
  peel h with accounts parsed hParse
  rcases accounts with ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩
  dsimp only at h
  skipStep h -- number of accounts
  skipStep h -- mode
  passCheck h with hMode
  skipStep h -- requested quantity
  skipStep h -- DEX, market and portfolio account checks
  skipStep h -- market DEX association
  skipStep h -- portfolio DEX association
  skipStep h -- vault and mint
  skipStep h -- liquidator destination differs from vault
  readByte h
  passCheck h with hActive
  peel h with slot afterClock hClock
  skipStep h -- oracle freshness
  readWord h -- market id
  peel h with i located hLocate -- find victim's leg
  passCheck h with hIndex
  skipStep h -- leg market key
  readByte h
  readWord h
  passCheck h with hOpen
  peel h with shortfall settled hSettle -- settle victim
  readWord h
  readWord h
  readWord h
  readWord h
  skipStep h -- market pointer array allocation
  skipStep h -- market pointer array initialization
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;>
    (first
     | passCheck h with hCount
       skipStep h
       skipStep h
     | skip) <;>
    (rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;> try skipStep h)
  all_goals
    peel h with trail trailState hTrail
    rcases trail with ⟨trailStart, trailCount⟩
    dsimp only at h
    peel h with context stContext hContext
    skipStep h
    skipStep h
    skipStep h
    skipStep h
    skipStep h
    peel h with fresh beforeFee hFresh
    refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, parsed, slot, context,
      _, beforeFee, hParse, hFresh, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨visit, _, _, hv⟩ := freshVisits hFresh j (Nat.zero_le _) hj
      exact ⟨visit, hv⟩
    · intro layout room
      exact checkAllLegsFreshLoop_snapshot layout room hFresh
    · obtain ⟨maxFee, fee, hFee, hTransfer⟩ := liquidation_after_fresh h
      exact ⟨i, settled, maxFee, fee, hFee, hTransfer⟩

private theorem findLeg_readOnly {f mid i found : UInt64} {s t : SvmState}
    (h : findLegLoop f mid i s = .ok found t) : t = s := by
  rw [findLegLoop] at h
  by_cases hi : i ≥ MAX_LEGS
  · rw [dite_eq_left hi] at h
    exact ((pure_ok_iff _ _ _ _).mp h).2
  · rw [dite_eq_right hi] at h
    have hi8 : i.toNat < 8 := Nat.lt_of_not_ge fun hh => hi (UInt64.le_iff_toNat_le.mpr hh)
    readByte h
    rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · readWord h
      rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · exact ((pure_ok_iff _ _ _ _).mp h).2
      · exact findLeg_readOnly h
    · exact findLeg_readOnly h
termination_by 8 - i.toNat
decreasing_by all_goals rw [nextIndex hi8]; omega

/-- The pro-rata formula used for a resolved market, including the zero
denominator convention. -/
def resolvedPayout (market : Market) (leg : Leg) : Nat :=
  leg.posPnl.toNat * market.resolvedNum.toNat / market.resolvedDen.toNat

private theorem claimStores_of_success {dex mkt pfl i : Ptr} {pay posPnl : UInt64}
    {s post : SvmState}
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool mkt pay
        let _ ← Dex.sub_totalResidual dex pay
        let _ ← PortfolioHeader.add_capital pfl pay
        let _ ← Dex.add_totalCapital dex pay
      if posPnl > 0 then
        let _ ← Market.sub_totalPosPnl mkt posPnl
      Leg.set_posPnl (legPtrAt pfl i) 0
      freeLegIfEmpty pfl i
      sweepResolvedDust dex mkt) s = .ok () post) :
    pay.toNat ≤ (Market.read s mkt).realizedPool.toNat ∧
    ∃ beforeZero afterZero afterFree : SvmState,
      Leg.set_posPnl (legPtrAt pfl i) 0 beforeZero = .ok () afterZero ∧
      freeLegIfEmpty pfl i afterZero = .ok () afterFree ∧
      sweepResolvedDust dex mkt afterFree = .ok () post := by
  have recoverTail (mid : SvmState)
      (h : (do
        if posPnl > 0 then
          let _ ← Market.sub_totalPosPnl mkt posPnl
        Leg.set_posPnl (legPtrAt pfl i) 0
        freeLegIfEmpty pfl i
        sweepResolvedDust dex mkt) mid = .ok () post) :
      ∃ beforeZero afterZero afterFree : SvmState,
        Leg.set_posPnl (legPtrAt pfl i) 0 beforeZero = .ok () afterZero ∧
        freeLegIfEmpty pfl i afterZero = .ok () afterFree ∧
        sweepResolvedDust dex mkt afterFree = .ok () post := by
    rcases ifRun h with ⟨hPos, h⟩ | ⟨_, h⟩ <;>
      (first | have hPositive := hPos; skipStep h | skip)
    all_goals
      peel h with zeroed afterZero hZero
      peel h with freed afterFree hFree
      exact ⟨_, afterZero, afterFree, hZero, hFree, h⟩
  rcases ifRun h with ⟨hPay, h⟩ | ⟨hNoPay, h⟩
  · peel h with residual afterDebit hDebit
    have hLe := ((subU64At_ok_iff _ _ _ _ _ _ _).mp hDebit).1
    skipStep h
    skipStep h
    peel h with capital mid hCredit
    exact ⟨hLe, recoverTail mid h⟩
  · have hZero : pay.toNat = 0 :=
      Nat.eq_zero_of_not_pos fun hz => hNoPay (UInt64.lt_iff_toNat_lt.mpr hz)
    exact ⟨hZero ▸ Nat.zero_le _, recoverTail s h⟩

/-- A successful claim observes a resolved market and a flat target leg. -/
theorem handleClaimResolved_spec {input : Ptr} {s post : SvmState}
    (h : handleClaimResolved input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
        (parsed checked : SvmState) (i : UInt64),
      DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧
      i.toNat < 8 ∧
      (Market.read checked (AccountView.dataPtr mkt)).status = STATUS_RESOLVED ∧
      (legAt checked (AccountView.dataPtr pfl) i).side = SIDE_FLAT ∧
      (legAt checked (AccountView.dataPtr pfl) i).rawBasis = 0 ∧
      ∃ (pay : UInt64) (beforePay beforeZero afterZero afterFree : SvmState),
        (8 ≤ checked.stackSp.toNat → pay.toNat =
          resolvedPayout (Market.read checked (AccountView.dataPtr mkt))
            (legAt checked (AccountView.dataPtr pfl) i)) ∧
        pay.toNat ≤ (Market.read beforePay (AccountView.dataPtr mkt)).realizedPool.toNat ∧
        Leg.set_posPnl (legPtrAt (AccountView.dataPtr pfl) i) 0 beforeZero = .ok () afterZero ∧
        freeLegIfEmpty (AccountView.dataPtr pfl) i afterZero = .ok () afterFree ∧
        sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt) afterFree = .ok () post := by
  unfold handleClaimResolved at h
  peel h with accounts parsed hParse
  rcases accounts with ⟨dex, mkt, pfl, slice, pid⟩
  dsimp only at h
  skipStep h -- DEX, market and portfolio account checks
  skipStep h -- market's DEX key
  skipStep h -- portfolio's DEX key
  readByte h
  passCheck h with hResolved
  readWord h
  peel h with i checked hFind
  passCheck h with hIndex
  peel h with matched matchState hMarket
  have hm := ((Leg.require_market_ok_iff _ _ _ _ _).mp hMarket).2
  subst matchState
  readByte h
  readWord h
  passCheck h with hFlat
  simp only [Bool.and_eq_true, beq_iff_eq] at hFlat
  have hFindEq := findLeg_readOnly hFind
  subst checked
  refine ⟨dex, mkt, pfl, slice, pid, parsed, _, i, hParse,
    UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex),
    beq_iff_eq.mp hResolved, hFlat.1, hFlat.2, ?_⟩
  readWord h
  readWord h
  readWord h
  rcases ifRun h with ⟨hZero, h⟩ | ⟨hNonzero, h⟩
  · peel h with pay beforePay hPay
    obtain ⟨hPayValue, hBefore⟩ := (pure_ok_iff _ _ _ _).mp hPay
    subst pay
    simp only [Bool.or_eq_true, beq_iff_eq] at hZero
    have hFormula : resolvedPayout (Market.read beforePay (AccountView.dataPtr mkt))
        (legAt beforePay (AccountView.dataPtr pfl) i) = 0 := by
      unfold resolvedPayout
      rcases hZero with hDen | hPnl
      · change (Market.read _ _).resolvedDen = 0 at hDen
        rw [hBefore, hDen, show (0 : UInt64).toNat = 0 from rfl, Nat.div_zero]
      · change (legAt _ (AccountView.dataPtr pfl) i).posPnl = 0 at hPnl
        rw [hBefore, hPnl]
        simp
    obtain ⟨hLe, beforeZero, afterZero, afterFree, hSet, hFree, hDust⟩ := claimStores_of_success h
    exact ⟨0, beforePay, beforeZero, afterZero, afterFree, fun _ => by rw [← hBefore]; exact hFormula.symm,
      hLe, hSet, hFree, hDust⟩
  · peel h with pay beforePay hPay
    obtain ⟨hLe, beforeZero, afterZero, afterFree, hSet, hFree, hDust⟩ := claimStores_of_success h
    refine ⟨pay, beforePay, beforeZero, afterZero, afterFree, ?_, hLe, hSet, hFree, hDust⟩
    intro room
    exact (mulDiv64_ok_spec _ _ _ _ _ _ room hPay).2.1

/-- The selected slot and the clock sample are shared by both successful
refresh branches. A normal refresh may subsequently free the slot. -/
theorem handleRefreshLeg_spec {input : Ptr} {s post : SvmState}
    (h : handleRefreshLeg input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (parsed clockPre clockPost afterFind : SvmState) (slot i : UInt64) (flag : UInt8),
      DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧
      Percolator.Core.Kernels.getClockSlot clockPre = .ok slot clockPost ∧ i.toNat < 8 ∧
      flag = (if slice.len ≥ 2 then afterFind.readU8 (slice.ptr + 1) else 0) ∧
      ((flag = 2 ∧ ∃ probePre marked : SvmState,
        Leg.set_bankruptMark (legPtrAt (AccountView.dataPtr pfl) i) 1 probePre = .ok () marked ∧
        Leg.set_lastRefreshSlot (legPtrAt (AccountView.dataPtr pfl) i) slot marked = .ok () post) ∨
       (flag = 0 ∧ ∃ shortfall : UInt64, ∃ settled : SvmState,
        settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr pfl) i slot false afterFind = .ok shortfall settled ∧
        freeLegIfEmpty (AccountView.dataPtr pfl) i settled = .ok () post)) := by
  unfold handleRefreshLeg at h
  peel h with accounts parsed hParse
  rcases accounts with ⟨dex, mkt, pfl, slice, pid⟩
  dsimp only at h
  skipStep h
  skipStep h
  skipStep h
  readByte h
  passCheck h with hStatus
  peel h with slot clockPost hClock
  readWord h
  peel h with i afterFind hFind
  passCheck h with hIndex
  peel h with matched matchState hMarket
  have hMarketEq := ((Leg.require_market_ok_iff _ _ _ _ _).mp hMarket).2
  subst matchState
  have hi := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  let flag := if slice.len ≥ 2 then afterFind.readU8 (slice.ptr + 1) else 0
  have hBranch : ∃ flagState : SvmState, flagState = afterFind ∧
      ((flag = 2 ∧ ∃ probePre marked : SvmState,
        Leg.set_bankruptMark (legPtrAt (AccountView.dataPtr pfl) i) 1 probePre = .ok () marked ∧
        Leg.set_lastRefreshSlot (legPtrAt (AccountView.dataPtr pfl) i) slot marked = .ok () post) ∨
       (flag = 0 ∧ ∃ shortfall : UInt64, ∃ settled : SvmState,
        settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr pfl) i slot false flagState = .ok shortfall settled ∧
        freeLegIfEmpty (AccountView.dataPtr pfl) i settled = .ok () post)) := by
    refine ⟨afterFind, rfl, ?_⟩
    rcases ifRun h with ⟨hlen, h⟩ | ⟨hlen, h⟩
    · readByte h
      dsimp only [flag]
      rw [ite_eq_left hlen]
      rcases ifRun h with ⟨hFlag, h⟩ | ⟨_, h⟩
      · left
        refine ⟨beq_iff_eq.mp hFlag, ?_⟩
        readByte h
        readWord h
        passCheck h with hPosition
        rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;> readWord h <;> readWord h
        all_goals
          passCheck h with hEntry
          skipStep h -- compute the loss
          readWord h
          readWord h
          skipStep h -- sum PnL and free capital
          readWord h
          skipStep h -- include isolated margin in available capital
          passCheck h with hBankrupt
          peel h with mark marked hMark
          exact ⟨_, marked, hMark, h⟩
      · passCheck h with hFlag
        peel h with shortfall settled hSet
        exact Or.inr ⟨beq_iff_eq.mp hFlag, shortfall, settled, hSet, h⟩
    · peel h with zero zeroState hZero
      obtain ⟨hz, heq⟩ := (pure_ok_iff _ _ _ _).mp hZero
      subst zero
      subst zeroState
      passCheck h with hFlag
      peel h with shortfall settled hSet
      exact Or.inr ⟨ite_eq_right hlen, shortfall, settled, hSet, h⟩
  obtain ⟨flagState, hFlagState, hBranch⟩ := hBranch
  subst flagState
  exact ⟨dex, mkt, pfl, slice, pid, parsed, _, clockPost, afterFind, slot, i, flag,
    hParse, hClock, hi, rfl, hBranch⟩

/-- Typed record readback and array frame for the two stores of a bankruptcy
probe. The frame hypotheses describe the account layout, independently of the
probe's arithmetic checks. -/
theorem bankruptProbe_readback {d f i slot : Ptr} {pre marked post : SvmState}
    (hf : SpanValid f portfolioLayout.totalSize) (hd : SpanValid d Dex.size)
    (hdf : spansDisjoint d Dex.size f portfolioLayout.totalSize) (hi : i.toNat < 8)
    (hMark : Leg.set_bankruptMark (legPtrAt f i) 1 pre = .ok () marked)
    (hStamp : Leg.set_lastRefreshSlot (legPtrAt f i) slot marked = .ok () post) :
    legAt post f i = { legAt pre f i with bankruptMark := 1, lastRefreshSlot := slot } ∧
    PortfolioHeader.read post f = PortfolioHeader.read pre f ∧
    Dex.read post d = Dex.read pre d ∧
    ∀ j : UInt64, j.toNat < 8 → j ≠ i → legAt post f j = legAt pre f j := by
  have hArray := portfolioLayout.frame_of_spanValid hf
  have hv := portfolioLayout.slot_spanValid hArray hi
  obtain ⟨hMarkRead, hMarkWrite⟩ := Leg.read_after_set_bankruptMark _ _ _ _ hv hMark
  obtain ⟨hStampRead, hStampWrite⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ hv hStamp
  have hFitMark : ∀ g : FieldSpan, g ∈ [⟨Leg.bankruptMarkOff, 1⟩] →
      g.off.toNat + g.size.toNat ≤ portfolioLayout.stride.toNat := by
    intro g hg
    simp only [List.mem_singleton] at hg
    subst g
    decide
  have hFitStamp : ∀ g : FieldSpan, g ∈ [⟨Leg.lastRefreshSlotOff, 8⟩] →
      g.off.toNat + g.size.toNat ≤ portfolioLayout.stride.toNat := by
    intro g hg
    simp only [List.mem_singleton] at hg
    subst g
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Leg.read post (portfolioLayout.slotPtr f i) =
      { Leg.read pre (portfolioLayout.slotPtr f i) with bankruptMark := 1, lastRefreshSlot := slot }
    rw [hStampRead, hMarkRead]
  · exact (portfolioLayout.header_read_after_slot_write hArray hi hFitStamp hStampWrite).trans
      (portfolioLayout.header_read_after_slot_write hArray hi hFitMark hMarkWrite)
  · have hTail : spansDisjoint (portfolioLayout.arrBase f)
        (portfolioLayout.count * portfolioLayout.stride) d Dex.size :=
      spansDisjoint_sub_left hf (by decide) (spansDisjoint_symm hdf)
    have hMarkDex := slotFieldWrite_preserves_disj_span (portfolioLayout.tailFrame hArray)
      hi (by decide) hd hTail hMarkWrite
    have hStampDex := slotFieldWrite_preserves_disj_span (portfolioLayout.tailFrame hArray)
      hi (by decide) hd hTail hStampWrite
    exact (Dex.read_eq_of_mem_agree hd hStampDex).trans (Dex.read_eq_of_mem_agree hd hMarkDex)
  · intro j hj hne
    exact (portfolioLayout.slot_read_after_other_slot_write hArray hi hj (Ne.symm hne) hFitStamp hStampWrite).trans
      (portfolioLayout.slot_read_after_other_slot_write hArray hi hj (Ne.symm hne) hFitMark hMarkWrite)

private theorem packedMask (size tag : UInt64) (ht : tag &&& 3 = tag) :
    (((size <<< 8) ||| tag) &&& 3) = tag := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ht' := congrArg (fun w : UInt64 => w.toBitVec.getLsbD i) ht
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and] at ht'
  rw [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases h : i < 2
  · have h8 : ¬ 8 ≤ i := by omega
    have hz : (size <<< 8).toBitVec.getLsbD i = false := by simp [h8]
    rw [hz, Bool.false_or, ht']
  · have hz : (UInt64.toBitVec 3).getLsbD i = false := by
      change (2 ^ 2 - 1 : Nat).testBit i = false
      rw [Nat.testBit_two_pow_sub_one, decide_eq_false h]
    rw [hz, Bool.and_false]
    rwa [hz, Bool.and_false] at ht'

/-- The two account counts used by this handler have the same executable CPI
body as the TypedCpiExt wrapper. The wrapper's additional count guard reduces
to true in both cases. -/
theorem matcherCpi_single {prog ctx req : Ptr} {size : UInt64} :
    cpiCallMatcher prog ctx 0 0 req ((size <<< 8) ||| 1) =
      callExternalSigned1 prog ⟨req, ((size <<< 8) ||| 1) >>> 8⟩ ctx 1 := by
  unfold cpiCallMatcher callExternalSigned1 callExternalSigned
  simp only [packedMask size 1 (by decide), show ¬ (1 : UInt64) ≥ 2 by decide,
    show ((1 : UInt64) == 3) = false by decide, show ((1 : UInt64) == 2) = false by decide,
    show ((1 : UInt64) == 1) = true by decide, Bool.true_or, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, show SolanaM.require true Err.invalidInstructionData = pure () by rfl, pure_bind]

theorem matcherCpi_three {prog ctx extra lp req : Ptr} {size : UInt64} :
    cpiCallMatcher prog ctx extra lp req ((size <<< 8) ||| 3) =
      callExternalSigned3 prog ⟨req, ((size <<< 8) ||| 3) >>> 8⟩ ctx 1 extra 0 lp 0 := by
  unfold cpiCallMatcher callExternalSigned3 callExternalSigned
  simp only [packedMask size 3 (by decide), show (3 : UInt64) ≥ 2 by decide, show ((3 : UInt64) == 3) = true by decide,
    show ((3 : UInt64) == 1) = false by decide, show ((3 : UInt64) == 2) = false by decide,
    Bool.false_or, ↓reduceIte, show SolanaM.require true Err.invalidInstructionData = pure () by rfl, pure_bind]
  simp only [bind_assoc]

section MatcherCpiFrame

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}
  (b : TxSlotBundle c metas signers ix progId n)

/-- Every canonical account other than the context keeps its account data
across the one-account matcher call. The frame applies to any CPI handler,
including one governed by `CpiPolicyAgave`. -/
theorem matcherCpi_single_preserves {ctx : Fin n} {callee request size : Ptr}
    {pre post : SvmState} {dirty : List Nat}
    (hCtx : b.nonDup ctx = true)
    (hPre : MemStackOr b.sPre pre (b.inDirtySlots dirty))
    (hHeader : AccMemUnchanged b.sPre pre (b.slotPtr ctx.val) 88)
    (room : StackRoom pre 257)
    (h : cpiCallMatcher callee (b.slotPtr ctx.val) 0 0 request
      ((size <<< 8) ||| 1) pre = .ok () post) :
    ∀ j : Fin n, b.nonDup j = true → j ≠ ctx →
      AccMemUnchanged pre post (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  rw [matcherCpi_single] at h
  have frame := b.callExternalSigned1_bundle_preserves_other_slots hCtx hPre hHeader room.1 room.2 h
  intro j hNd hNe
  exact (frame.2.2.2.2.2.2 j hNd (by
    simp only [show ((1 : UInt8) != 0) = true by decide, ↓reduceIte,
      List.mem_singleton]
    exact fun he => hNe (Fin.ext he))).2

/-- The same isolation holds with the extra account and the LP portfolio passed
read-only. The quantified slots include the DEX, both portfolios and the markets. -/
theorem matcherCpi_three_preserves {ctx extra lp : Fin n} {callee request size : Ptr}
    {pre post : SvmState} {dirty : List Nat}
    (hCtx : b.nonDup ctx = true) (hExtra : b.nonDup extra = true) (hLp : b.nonDup lp = true)
    (hPre : MemStackOr b.sPre pre (b.inDirtySlots dirty))
    (hHeader : AccMemUnchanged b.sPre pre (b.slotPtr ctx.val) 88)
    (hExtraHeader : AccMemUnchanged b.sPre pre (b.slotPtr extra.val) 88)
    (hLpHeader : AccMemUnchanged b.sPre pre (b.slotPtr lp.val) 88)
    (room : StackRoom pre 257)
    (h : cpiCallMatcher callee (b.slotPtr ctx.val) (b.slotPtr extra.val) (b.slotPtr lp.val)
      request ((size <<< 8) ||| 3) pre = .ok () post) :
    ∀ j : Fin n, b.nonDup j = true → j ≠ ctx →
      AccMemUnchanged pre post (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  rw [matcherCpi_three] at h
  have frame := b.callExternalSigned3_bundle_preserves_other_slots hCtx hExtra hLp
    hPre hHeader hExtraHeader hLpHeader room.1 room.2 h
  intro j hNd hNe
  exact (frame.2.2.2.2.2.2 j hNd (by
    simp only [show ((1 : UInt8) != 0) = true by decide,
      show ((0 : UInt8) != 0) = false by decide, ↓reduceIte, Bool.false_eq_true,
      List.append_nil, List.mem_singleton]
    exact fun he => hNe (Fin.ext he))).2

end MatcherCpiFrame

/-- Successful clearing flattens the target position and decreases the market's
active-position count by one at the checked subtraction. In an active market,
the close kernel additionally requires the selected side's OI to be zero. -/
theorem handleClearDeadLeg_spec {input : Ptr} {s post : SvmState}
    (h : handleClearDeadLeg input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (parsed beforeClose beforeFlat afterSide beforeCount afterCount : SvmState)
      (i slot raw count : UInt64) (status side : UInt8),
      DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧
      i.toNat < 8 ∧ (status = STATUS_ACTIVE ∨ status = STATUS_WINDDOWN) ∧ side ≠ SIDE_FLAT ∧
      0 < raw ∧
      closeSingleLegSide (AccountView.dataPtr mkt)
        (if side = SIDE_LONG then Market.oiLongOff else Market.oiShortOff)
        (if side = SIDE_LONG then Market.rawBasisLongOff else Market.rawBasisShortOff)
        (if side = SIDE_LONG then Market.adlLongOff else Market.adlShortOff)
        raw (status == STATUS_WINDDOWN) beforeClose = .ok () beforeFlat ∧
      Leg.set_side (legPtrAt (AccountView.dataPtr pfl) i) SIDE_FLAT beforeFlat = .ok () afterSide ∧
      Leg.set_rawBasis (legPtrAt (AccountView.dataPtr pfl) i) 0 afterSide = .ok () beforeCount ∧
      (Market.sub_activeLegs (AccountView.dataPtr mkt) 1) beforeCount = .ok count afterCount ∧
      count.toNat + 1 = (Market.read beforeCount (AccountView.dataPtr mkt)).activeLegs.toNat ∧
      ∃ synced : SvmState,
        syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) i slot afterCount = .ok () synced ∧
        freeLegIfEmpty (AccountView.dataPtr pfl) i synced = .ok () post := by
  unfold handleClearDeadLeg at h
  peel h with accounts parsed hParse
  rcases accounts with ⟨dex, mkt, pfl, slice, pid⟩
  dsimp only at h
  skipStep h
  skipStep h
  skipStep h
  readByte h
  passCheck h with hStatus
  simp only [Bool.or_eq_true, beq_iff_eq] at hStatus
  peel h with slot clockState hClock
  readWord h
  peel h with i legState hFind
  passCheck h with hIndex
  skipStep h -- target market key
  peel h with side sideState hSide
  peel h with raw rawState hRaw
  passCheck h with hOpen
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hOpen
  peel h with sf settled hSettle
  -- Both paths reconverge at the same side-dependent close and checked decrement.
  rcases ifRun h with ⟨hShortfall, h⟩ | ⟨hSolvent, h⟩ <;>
    (first
     | have hPositive := hShortfall
       skipStep h -- number of accounts
       skipStep h -- market array
       skipStep h -- market pointer
       rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;>
         skipStep h <;> -- trailing cursor or zero
         skipStep h <;> -- freshness context
         skipStep h <;> skipStep h <;> skipStep h <;> skipStep h <;> skipStep h <;>
         skipStep h -- all-leg freshness
     | skip)
  all_goals
    rcases ifRun h with ⟨hLong, h⟩ | ⟨hShort, h⟩
  all_goals
    obtain ⟨closed, beforeFlat, hClose, h⟩ :=
      (bind_ok_iff _ _ _ _ _).mp h
    peel h with wroteSide afterSide hSetSide
    peel h with wroteRaw beforeCount hSetRaw
    peel h with count afterCount hCount
    peel h with margin synced hSync
    obtain ⟨hEnough, _, hCountNat, _⟩ := (subU64At_ok_iff _ _ _ _ _ _ _).mp hCount
    change (1 : Nat) ≤ (Market.read beforeCount (AccountView.dataPtr mkt)).activeLegs.toNat at hEnough
    change count.toNat = (Market.read beforeCount (AccountView.dataPtr mkt)).activeLegs.toNat - 1 at hCountNat
    have hDecrement : count.toNat + 1 =
        (Market.read beforeCount (AccountView.dataPtr mkt)).activeLegs.toNat := by omega
    first
    | have he := beq_iff_eq.mp hLong
      exact ⟨dex, mkt, pfl, slice, pid, parsed, _, beforeFlat, afterSide, beforeCount, afterCount,
        i, slot, raw, count, _, side, hParse, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex),
        hStatus, hOpen.1, hOpen.2, by simpa only [ite_eq_left he] using hClose,
        hSetSide, hSetRaw, hCount, hDecrement, synced, hSync, h⟩
    | have he : side ≠ SIDE_LONG := fun he => hShort (beq_iff_eq.mpr he)
      exact ⟨dex, mkt, pfl, slice, pid, parsed, _, beforeFlat, afterSide, beforeCount, afterCount,
        i, slot, raw, count, _, side, hParse, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex),
        hStatus, hOpen.1, hOpen.2, by simpa only [ite_eq_right he] using hClose,
        hSetSide, hSetRaw, hCount, hDecrement, synced, hSync, h⟩

/-- Each actual iteration validates its quote before entering either trade core.
The trace retains both the quote state and the core entry and exit states. -/
inductive MatcherSettlement (dex taker lp ctx : Ptr) : UInt64 → SvmState → SvmState → Prop
  | done {i : UInt64} {s : SvmState} :
      (i.toNat ≥ 8 ∨ s.readU64 (ctx + 24) ≤ i) → MatcherSettlement dex taker lp ctx i s s
  | leg {i : UInt64} {s quotePost corePre corePost post : SvmState}
      {market args quotePtr maxQty limitPrice price qty : UInt64} {mode buy : UInt8}
      {long short : Ptr} :
      i.toNat < 8 →
      i < s.readU64 (ctx + 24) →
      validateMatcherLeg quotePtr maxQty limitPrice buy s = .ok (price, qty) quotePost →
      0 < price → price ≤ MAX_PRICE → 0 < qty → qty ≤ maxQty →
      (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) →
      (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) →
      ((mode = 4 ∧ tradeNettedCore dex market long short args corePre = .ok () corePost) ∨
        (mode ≠ 4 ∧ tradeCore dex market long short args corePre = .ok () corePost)) →
      MatcherSettlement dex taker lp ctx (i + 1) corePost post →
      MatcherSettlement dex taker lp ctx i s post

theorem settleMatcherOffersLoop_spec {dex taker lp ctx : Ptr} {i : UInt64} {s post : SvmState}
    (h : settleMatcherOffersLoop dex taker lp ctx i s = .ok () post) :
    MatcherSettlement dex taker lp ctx i s post := by
  rw [settleMatcherOffersLoop] at h
  by_cases hi : i < MAX_LEGS
  · rw [dite_eq_left hi] at h
    have hi8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    readWord h
    rcases ifRun h with ⟨hk, h⟩ | ⟨hk, h⟩
    · readWord h
      readWord h
      readWord h
      readWord h
      readWord h
      readByte h
      readByte h
      readWord h
      readWord h
      peel h with quote quotePost hQuote
      rcases quote with ⟨price, qty⟩
      dsimp only at h
      have hv := matcherLeg_valid hQuote
      skipStep h
      skipStep h
      skipStep h
      skipStep h
      skipStep h
      rcases ifRun h with ⟨hNet, h⟩ | ⟨hPlain, h⟩
      · peel h with traded corePost hTrade
        have hTail := settleMatcherOffersLoop_spec h
        exact MatcherSettlement.leg hi8 hk hQuote hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
          hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.1
          (Or.inl ⟨beq_iff_eq.mp hNet, by cases traded; exact hTrade⟩) hTail
      · peel h with traded corePost hTrade
        have hTail := settleMatcherOffersLoop_spec h
        exact MatcherSettlement.leg hi8 hk hQuote hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
          hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.1
          (Or.inr ⟨fun he => hPlain (beq_iff_eq.mpr he), by cases traded; exact hTrade⟩) hTail
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact MatcherSettlement.done (Or.inr (UInt64.le_iff_toNat_le.mpr
        (Nat.le_of_not_gt fun hn => hk (UInt64.lt_iff_toNat_lt.mpr hn))))
  · rw [dite_eq_right hi] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact MatcherSettlement.done (Or.inl (Nat.le_of_not_gt fun hn => hi (UInt64.lt_iff_toNat_lt.mpr hn)))
termination_by 8 - i.toNat
decreasing_by all_goals rw [nextIndex hi8]; omega

/-- Successful matching gives a CPI result at which the returned header is
valid and from which the actual settlement loop is reached. -/
theorem handleTradeWithMatcher_spec {input : Ptr} {s post : SvmState}
    (h : handleTradeWithMatcher input s = .ok () post) :
    ∃ (dex taker lp prog ctx : AccountView) (k seq : UInt64)
      (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState),
      1 ≤ k ∧ k ≤ MAX_LEGS ∧
      ((∃ extra : AccountView, cpiCallMatcher prog ctx extra lp request
          (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher prog ctx 0 0 request
          (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).status = 0 ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).seq = seq ∧
      MatcherSettlement (AccountView.dataPtr dex) (AccountView.dataPtr taker)
        (AccountView.dataPtr lp) args 0 settlePre post := by
  unfold handleTradeWithMatcher at h
  peel h with source parsePre hParse
  rcases source with ⟨n, first, slice, pid⟩
  dsimp only at h
  passCheck h with hMin
  peel h with k8 stateK hK8
  passCheck h with hK
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hK
  passCheck h with hCount
  passCheck h with hLength
  peel h with accounts parsed hAccounts
  rcases accounts with ⟨dex, taker, owner, lp, prog, ctx, otherIx, otherProg⟩
  dsimp only at h
  skipStep h -- first market cursor
  skipStep h -- taker signature
  skipStep h -- DEX writable
  skipStep h -- taker writable
  skipStep h -- LP writable
  skipStep h -- context writable
  skipStep h -- distinct portfolios
  skipStep h -- DEX owner and magic
  skipStep h -- taker owner and magic
  skipStep h -- LP owner and magic
  skipStep h -- taker DEX key
  skipStep h -- LP DEX key
  skipStep h -- taker owner key
  skipStep h -- zero matcher context probe
  passCheck h with hBound
  skipStep h -- LP context key
  skipStep h -- executable flag
  passCheck h with hExec
  skipStep h -- external program
  skipStep h -- context owner
  skipStep h -- context size
  passCheck h with hSize
  readWord h -- previous sequence
  skipStep h -- clock
  skipStep h -- market array
  peel h with request reqState hReq
  peel h with context contextState hContext -- context buffer
  skipStep h -- request tag
  skipStep h -- request count
  readWord h -- LP capital
  skipStep h -- request capital
  skipStep h -- request slot
  skipStep h -- request sequence
  skipStep h -- context DEX key
  skipStep h -- context program ID
  skipStep h -- context instruction
  skipStep h -- context markets
  skipStep h -- context request
  skipStep h -- context count
  skipStep h -- context slot
  peel h with extra afterMarkets hOffers
  rcases ifRun h with ⟨hExtraPresent, h⟩ | ⟨hExtraMissing, h⟩ <;>
    (first
     | have hPresent := hExtraPresent
       skipStep h -- distinct extra account marker
       passCheck h with hExtra
     | skip) <;>
    peel h with called afterCpi hCpi
  all_goals
    peel h with validated headerState hHeader
    have hHeaderFields := matcherHeader_valid hHeader
    skipStep h -- freshness buffer
    skipStep h -- freshness program ID
    skipStep h -- freshness market array
    skipStep h -- freshness array count
    skipStep h -- freshness trail start
    skipStep h -- freshness trail count
    skipStep h -- core arguments buffer
    skipStep h -- core arguments freshness pointer
    skipStep h -- settlement context instruction
    skipStep h -- settlement context markets
    skipStep h -- settlement context matcher output
    skipStep h -- settlement context count
    peel h with stored settlePre hStore
    first
    | exact ⟨dex, taker, lp, prog, ctx, k8.toUInt64, _, request, context, _, afterCpi, settlePre,
        hK.1, hK.2, Or.inl ⟨extra, hCpi⟩, hHeaderFields.1, hHeaderFields.2.1, hHeaderFields.2.2.1, settleMatcherOffersLoop_spec h⟩
    | exact ⟨dex, taker, lp, prog, ctx, k8.toUInt64, _, request, context, _, afterCpi, settlePre,
        hK.1, hK.2, Or.inr hCpi, hHeaderFields.1, hHeaderFields.2.1, hHeaderFields.2.2.1, settleMatcherOffersLoop_spec h⟩

#print axioms handleRefreshLeg_spec
#print axioms handleTrade_spec
#print axioms handleLiquidate_spec
#print axioms handleClearDeadLeg_spec
#print axioms handleClaimResolved_spec
#print axioms handleTradeWithMatcher_spec

end Percolator.Verify.TypedTradeAndLiqSpecs
