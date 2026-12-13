/-
  Trade, liquidation, and DMP-commit oracle-field preservation (`QOracle` / `MarketOracleFieldsEq`)
  for Issue #139. Extends `TypedOracleIdK` to `tradeCore`, `tradeNettedCore`, `adlActive`,
  `mode0Phase`, and provides the shared `dmp_frozen_of_oracleEq` commit bridge.
-/
import Percolator.Verify.TypedOracleIdK
import Percolator.Verify.TypedTradeWire3
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOracleIdK

namespace Percolator.Verify.TypedOracleTradeIdK

def Frozen (w : TypedWorld) (c c' : Chain) : Prop :=
  ∀ k a b, c.accts k = some a → IsMktAcct w.progId a →
    (mktOf a).dex = w.dexKey → c'.accts k = some b → IsMktAcct w.progId b →
    MarketOracleFieldsEq (mktOf a) (mktOf b)

def Keeps (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ c c', w.Inv c → TypedChainStep w (.live o) c c' → Frozen w c c'

theorem QOracle.of_memStackOr {m : Ptr} (vm : SpanValid m Market.size) {W : Ptr → Prop}
    {s t : SvmState} (f : MemStackOr s t W) (avoid : ∀ x, ROracle m x → ¬ W x) :
    QOracle m s t := by
  intro x hx
  have hlo := (clOracle vm).nstack x hx
  exact f x (not_or.mpr ⟨by omega, avoid x hx⟩)

theorem QOracle.of_memBelowSpOr {m : Ptr} (vm : SpanValid m Market.size) {W : Ptr → Prop}
    {s t : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (f : MemBelowSpOr s t W) (avoid : ∀ x, ROracle m x → ¬ W x) :
    QOracle m s t := by
  have hlo := (clOracle vm).nstack
  intro x hx
  have hxLo := hlo x hx
  exact f x (not_or.mpr ⟨by omega, avoid x hx⟩)

theorem rOracle_in_market {m x : Ptr} (vm : SpanValid m Market.size) (hx : ROracle m x) :
    inSpan m Market.size x := by
  rcases hx with h | h
  · exact vm.inSpan_sub (off := 80) (w := 16) (by decide) h
  · exact vm.inSpan_sub (off := 256) (w := 16) (by decide) h

theorem rOracle_disj_span {m b sz x : Ptr} (vm : SpanValid m Market.size)
    (hdisj : spansDisjoint m Market.size b sz) (hx : ROracle m x) : ¬ inSpan b sz x :=
  not_inSpan_of_spansDisjoint hdisj.symm (rOracle_in_market vm hx)

theorem QOracle.of_disj_span {m b sz : Ptr} (vm : SpanValid m Market.size)
    (hdisj : spansDisjoint m Market.size b sz) {s t : SvmState}
    (f : MemStackOr s t (inSpan b sz)) : QOracle m s t :=
  QOracle.of_memStackOr vm f fun _ hx => rOracle_disj_span vm hdisj hx

theorem QOracle.of_stackOnly {m : Ptr} (vm : SpanValid m Market.size) {s t : SvmState}
    (f : MemStackOr s t (fun _ => False)) : QOracle m s t :=
  QOracle.of_memStackOr vm f fun _ _ h => h

theorem QOracle.of_market_read {m : Ptr} (vm : SpanValid m Market.size) {s t : SvmState}
    (h : QOracle m s t) : MarketOracleFieldsEq (Market.read s m) (Market.read t m) :=
  QOracle.toEq vm h

/-! ### Pairwise two-portfolio frame for `tradeCore` / `tradeNettedCore` -/

def SfO2 (d m fL fS b o w : UInt64) : Prop :=
  (b = d ∧ o.toNat + w.toNat ≤ Dex.size.toNat) ∨
  (b = m ∧ NonOracleOff o w) ∨
  (b = fL ∧ o.toNat + w.toNat ≤ PflOff.size.toNat) ∨
  (b = fS ∧ o.toNat + w.toNat ≤ PflOff.size.toNat)

theorem safeO2 {d m fL fS b o w : UInt64} (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    (h : SfO2 d m fL fS b o w) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ ROracle m x := by
  rcases h with ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩
  · exact safe_other_span pfL.vm pfL.vd pfL.dm hf
  · exact safe_mkt_nonOracle pfL.vm hf
  · exact safe_other_span pfL.vm pfL.vp pfL.mp.symm hf
  · exact safe_other_span pfS.vm pfS.vp pfS.mp.symm hf

theorem IdK.store64_O2 {d m fL fS b o v : UInt64} (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    (c : Cl (ROracle m) (QOracle m)) (h : SfO2 d m fL fS b o 8) :
    IdK (QOracle m) 0 (storeU64 b o v) :=
  IdK.store64 c (safeO2 pfL pfS h).1 (safeO2 pfL pfS h).2

theorem IdK.add64_O2 {d m fL fS b o dd e : UInt64} (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    (c : Cl (ROracle m) (QOracle m)) (h : SfO2 d m fL fS b o 8) :
    IdK (QOracle m) 0 (addU64AtErr b o dd e) :=
  IdK.add64 c (safeO2 pfL pfS h).1 (safeO2 pfL pfS h).2

theorem IdK.sub64_O2 {d m fL fS b o dd e : UInt64} (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    (c : Cl (ROracle m) (QOracle m)) (h : SfO2 d m fL fS b o 8) :
    IdK (QOracle m) 0 (subU64At b o dd e) :=
  IdK.sub64 c (safeO2 pfL pfS h).1 (safeO2 pfL pfS h).2

theorem IdK.store8_O2 {d m fL fS b o : UInt64} {v : UInt8}
    (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    (c : Cl (ROracle m) (QOracle m)) (h : SfO2 d m fL fS b o 1) :
    IdK (QOracle m) 0 (storeU8 b o v) :=
  IdK.store8 c (safeO2 pfL pfS h).2

local macro "sfO2" : tactic => `(tactic| (
  unfold SfO2 NonOracleOff
  first
  | exact Or.inl ⟨rfl, by decide⟩
  | exact Or.inr (Or.inl ⟨rfl, by decide⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  | exact Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))))

set_option hygiene false in
local macro "ikO2s" : tactic => `(tactic| first
  | with_reducible exact IdK.store64_O2 pfL pfS c (by sfO2)
  | with_reducible exact IdK.add64_O2 pfL pfS c (by sfO2)
  | with_reducible exact IdK.sub64_O2 pfL pfS c (by sfO2)
  | with_reducible exact IdK.store8_O2 pfL pfS c (by sfO2)
  | ik_step c)

theorem findOrAllocLegSlot_oracle_idk {d m p : Ptr} (pf : PFrame d m p)
    (mktKey : Ptr) (mid : UInt64) :
    IdK (QOracle m) 0 (findOrAllocLegSlot p mktKey mid) := by
  unfold IdK
  intro s _ t _ hok
  have alloc := TypedKernelInvPfl.allocation_effect pf hok
  refine ⟨StackStep.of_sp_eq 0 alloc.stack, ?_⟩
  exact fun x hx => alloc.memory x (rOracle_disj_span pf.vm pf.mp hx)

theorem freeLegIfEmpty_oracle_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) :
    IdK (QOracle m) 0 (freeLegIfEmpty p i) := by
  unfold IdK
  intro s _ t _ hok
  have rel := release_effect (pf.leg hi).vl hok
  refine ⟨StackStep.of_sp_eq 0 rel.stack, ?_⟩
  exact fun x hx => rel.memory x fun hl =>
    rOracle_disj_span pf.vm pf.mp hx (legPtrAt_inSpan_pfl pf hi hl)

theorem requirePortfolioIm_oracle_idk {m : Ptr} (vm : SpanValid m Market.size)
    (p freshCtx curSlot : Ptr) :
    IdK (QOracle m) 320 (requirePortfolioIm p freshCtx curSlot) := by
  unfold IdK
  intro s _ t hr hok
  have hroom := hr (by omega)
  have hst := requirePortfolioIm_stack p freshCtx curSlot hroom hok
  exact ⟨⟨hst.2.1, hst.2.2⟩, QOracle.of_stackOnly vm hst.1⟩

theorem updatePremiumEwma_oracle_idk {m : Ptr} (vm : SpanValid m Market.size)
    (qty execPrice markP oiRef : UInt64) :
    IdK (QOracle m) 0 (updatePremiumEwma m qty execPrice markP oiRef) := by
  unfold IdK
  intro s _ t _ hok
  have h := updatePremiumEwma_frame_and_bound vm hok
  have hSp : t.stackSp = s.stackSp := by
    unfold updatePremiumEwma at hok
    split at hok
    · exact ((pure_ok_iff ..).mp hok).2.symm ▸ rfl
    · obtain ⟨_, _, h1, hok1⟩ := (bind_ok_iff ..).mp hok
      obtain ⟨_, rfl⟩ := (Market.get_fundingCfg_ok_iff ..).mp h1
      split at hok1
      · exact ((pure_ok_iff ..).mp hok1).2.symm ▸ rfl
      · obtain ⟨_, _, h2, hok2⟩ := (bind_ok_iff ..).mp hok1
        obtain ⟨_, rfl⟩ := (Market.get_maxMoveBps_ok_iff ..).mp h2
        obtain ⟨_, _, h3, hok3⟩ := (bind_ok_iff ..).mp hok2
        obtain ⟨_, rfl⟩ := (Market.get_premiumEwma_ok_iff ..).mp h3
        exact storeU64_sp hok3
  refine ⟨StackStep.of_sp_eq 0 hSp, ?_⟩
  refine QOracle.of_memStackOr vm h.2.1 fun x hx hw => ?_
  rcases hw with ⟨g, hg, hgx⟩
  cases List.mem_singleton.mp hg
  exact (safe_mkt_nonOracle vm (by
    unfold NonOracleOff
    decide)).2 x hgx hx

theorem creditTradeFee_oracle_idk {d m fL fS : Ptr} (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    (totalFee : UInt64) :
    IdK (QOracle m) 0 (creditTradeFee d m totalFee) := by
  have c := clOracle pfL.vm
  apply IdK.mono
  · unfold creditTradeFee Dex.sub_totalCapital Market.add_rewardAccrued Dex.add_totalRewards
    repeat ikO2s
  · omega

theorem applyExecSpread_oracle_idk {d m fL fS : Ptr} (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    (qty execPrice : UInt64) (clamp : Bool) :
    IdK (QOracle m) 16 (applyExecSpread m fL fS qty execPrice clamp) := by
  have c := clOracle pfL.vm
  apply IdK.mono
  · unfold applyExecSpread Market.get_markPrice Market.get_imBps Market.get_mmBps
      PortfolioHeader.get_capital PortfolioHeader.set_capital PortfolioHeader.add_capital
    repeat ikO2s
  · omega

theorem bilateralReduceCore_oracle_idk {d m fL fS : Ptr}
    (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    {slotL slotS : UInt64} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (qty redL redS curSlot : UInt64) (reqPos : Bool) :
    IdK (QOracle m) 128 (bilateralReduceCore m fL fS slotL slotS qty redL redS curSlot reqPos) := by
  have c := clOracle pfL.vm
  apply IdK.mono
  · unfold bilateralReduceCore Market.get_oiLong Market.get_oiShort Market.get_rawBasisLong
      Market.get_rawBasisShort Leg.get_rawBasis deriveAdlU64 legCloseCap
      Market.set_oiLong Market.set_oiShort Market.set_rawBasisLong Market.set_rawBasisShort
      Market.set_adlLong Market.set_adlShort
    repeat (first
      | with_reducible exact debit_oracle_idk pfL hiL
      | with_reducible exact debit_oracle_idk pfS hiS
      | ikO2s)
  · omega

theorem adlActive_oracle_idk {d m p : Ptr} (pf : PFrame d m p)
    (side : UInt8) (rawClose : UInt64) :
    IdK (QOracle m) 64 (adlActive m side rawClose) := by
  have pfL := pf
  have pfS := pf
  have c := clOracle pf.vm
  apply IdK.mono
  · unfold adlActive closeSingleLegSide
    unfold Market.get_oiLong Market.get_oiShort Market.get_rawBasisLong
      Market.get_rawBasisShort Market.set_oiLong Market.set_oiShort
      Market.set_rawBasisLong Market.set_rawBasisShort Market.set_status
      Market.set_adlLong Market.set_adlShort deriveAdlU64 proportionalOiForRawU64
    repeat (first | ikO2s | dsimp only)
  · omega

theorem mode0Phase_oracle_idk {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (side : UInt8) (rawClose curSlot : UInt64) :
    IdK (QOracle m) 160 (mode0Phase m p slotIdx side rawClose curSlot) := by
  have pfL := pf
  have pfS := pf
  have c := clOracle pf.vm
  apply IdK.mono
  · unfold mode0Phase closeSingleLegSide
    unfold Market.get_status deriveAdlU64
    repeat (first
      | with_reducible exact adlActive_oracle_idk pf _ _
      | with_reducible exact debit_oracle_idk pf hi
      | with_reducible exact freeLegIfEmpty_oracle_idk pf hi
      | ikO2s
      | dsimp only)
  · omega

theorem findLegLoop_oracle_idk {m : Ptr} (_vm : SpanValid m Market.size)
    (pfl mid idx : UInt64) :
    IdK (QOracle m) 0 (findLegLoop pfl mid idx) := by
  unfold IdK
  intro s _ t _ hok
  obtain ⟨hEq, _⟩ := findLegLoop_spec pfl mid idx _ _ _ hok
  subst hEq
  exact ⟨StackStep.of_sp_eq 0 rfl, fun _ _ => rfl⟩

theorem getClockSlot_oracle_idk {m : Ptr} (vm : SpanValid m Market.size) :
    IdK (QOracle m) 41 Kernels.getClockSlot := by
  unfold IdK
  intro s _ t hr hok
  obtain ⟨hMem, hSt⟩ := o13_clock (hr (by omega)) hok
  exact ⟨hSt.mono (by omega), QOracle.of_stackOnly vm hMem⟩

theorem legCloseCapU64_oracle_idk {m : Ptr} (vm : SpanValid m Market.size)
    (pfl mid : Ptr) (side : UInt8) :
    IdK (QOracle m) 8 (legCloseCapU64 m pfl mid side) := by
  have c := clOracle vm
  apply IdK.mono
  · unfold legCloseCapU64 Leg.get_side Leg.get_rawBasis
    repeat (first | with_reducible exact findLegLoop_oracle_idk vm _ _ _ | ik_step c)
  · omega

theorem IdK.bind_findOrAlloc {d m p : Ptr} (pf : PFrame d m p)
    (mktKey : Ptr) (mid : UInt64) {β : Type} {k : Nat} {f : UInt64 → SolanaM β}
    (hf : ∀ i : UInt64, i.toNat < 8 → IdK (QOracle m) k (f i)) :
    IdK (QOracle m) k (findOrAllocLegSlot p mktKey mid >>= f) := by
  unfold IdK at hf ⊢
  intro s r t hr hok
  obtain ⟨i, s1, h1, h2⟩ := (bind_ok_iff ..).mp hok
  have alloc := TypedKernelInvPfl.allocation_effect pf h1
  have hst1 : StackStep s s1 0 := StackStep.of_sp_eq 0 alloc.stack
  have hq1 : QOracle m s s1 := fun x hx => alloc.memory x (rOracle_disj_span pf.vm pf.mp hx)
  have hres2 := hf i alloc.bound s1 r t (fun hk => StackRoom.of_sp_eq (hr hk) alloc.stack) h2
  exact ⟨(hst1.trans hres2.1).mono (by omega), (clOracle pf.vm).trans hq1 hres2.2⟩

theorem IdK.bind_require_cond {m : Ptr} (_vm : SpanValid m Market.size)
    {P : Bool} {e : UInt64} {β : Type} {k : Nat} {f : Unit → SolanaM β}
    (hf : P = true → IdK (QOracle m) k (f ())) :
    IdK (QOracle m) k (SolanaM.require P e >>= f) := by
  unfold IdK at hf ⊢
  intro s r t hr hok
  obtain ⟨hP, h2⟩ := bind_require_ok hok
  exact hf hP s r t hr h2

/-! ### Full `tradeCore` & `tradeNettedCore` oracle preservation -/

local macro "lt8" : tactic => `(tactic| (
  try simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at *
  have : MAX_LEGS.toNat = 8 := rfl
  omega))

private theorem tradeCore_mode0_idk {d m fL fS : Ptr}
    (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    (mktKeyPtr qty execPrice freshCtx curSlot mid : UInt64) (st : UInt8) :
    IdK (QOracle m) 983 (do
      SolanaM.require (st == STATUS_ACTIVE) PErr.invalidStatus
      checkOracleFresh m curSlot
      let slotL ← findOrAllocLegSlot fL mktKeyPtr mid
      let slotS ← findOrAllocLegSlot fS mktKeyPtr mid
      let lpL := legPtrAt fL slotL
      let lpS := legPtrAt fS slotS
      let sL ← Leg.get_side lpL
      let sS ← Leg.get_side lpS
      SolanaM.require (sL == SIDE_FLAT || sL == SIDE_LONG) PErr.invalidSide
      SolanaM.require (sS == SIDE_FLAT || sS == SIDE_SHORT) PErr.invalidSide
      let _ ← settleAndRefreshLeg d m fL slotL curSlot false
      let _ ← settleAndRefreshLeg d m fS slotS curSlot false
      applyExecSpread m fL fS qty execPrice
      let oiL ← Market.get_oiLong m
      let oiS ← Market.get_oiShort m
      let rL ← Market.get_rawBasisLong m
      let rS ← Market.get_rawBasisShort m
      let maxOi ← Market.get_maxOi m
      let oiL' ← checkedAdd64 oiL qty
      let oiS' ← checkedAdd64 oiS qty
      SolanaM.require (oiL' <= maxOi && oiS' <= maxOi) PErr.oiLimitExceeded
      let markP ← Market.get_markPrice m
      let maxOi' := if oiL' > oiS' then oiL' else oiS'
      let openNot ← Math.mulDiv64Ceil maxOi' markP POS_SCALE
      SolanaM.require (openNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let rawAddL ← postAdlRawAddU64 qty oiL rL
      let rawAddS ← postAdlRawAddU64 qty oiS rS
      let rL' ← checkedAdd64 rL rawAddL
      let rS' ← checkedAdd64 rS rawAddS
      SolanaM.require (rL' <= MAX_RAW && rS' <= MAX_RAW && oiL' <= rL' && oiS' <= rS') PErr.oiLimitExceeded
      let adlL' ← deriveAdlU64 oiL' rL'
      let adlS' ← deriveAdlU64 oiS' rS'
      let newRawL ← checkedAdd64 (← Leg.get_rawBasis lpL) rawAddL
      let newRawS ← checkedAdd64 (← Leg.get_rawBasis lpS) rawAddS
      SolanaM.require ((← legCloseCap newRawL oiL' rL') > 0 &&
                       (← legCloseCap newRawS oiS' rS') > 0) PErr.invalidParams
      let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
      if fee > 0 then
        let cL ← PortfolioHeader.get_capital fL
        let cS ← PortfolioHeader.get_capital fS
        SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital fL (cL - fee)
        PortfolioHeader.set_capital fS (cS - fee)
        creditTradeFee d m (← checkedAdd64 fee fee)
        updatePremiumEwma m qty execPrice markP maxOi'
      Market.set_oiLong m oiL'
      Market.set_oiShort m oiS'
      Market.set_rawBasisLong m rL'
      Market.set_rawBasisShort m rS'
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS'
      creditLegRaw m fL slotL SIDE_LONG rawAddL curSlot
      creditLegRaw m fS slotS SIDE_SHORT rawAddS curSlot
      requirePortfolioIm fL freshCtx curSlot
      requirePortfolioIm fS freshCtx curSlot) := by
  have c := clOracle pfL.vm
  apply IdK.mono
  · unfold Market.get_oiLong Market.get_oiShort Market.get_rawBasisLong Market.get_rawBasisShort
      Market.get_maxOi Market.get_markPrice Market.get_tradeFeeBps
      Market.set_oiLong Market.set_oiShort Market.set_rawBasisLong Market.set_rawBasisShort
      Market.set_adlLong Market.set_adlShort
      Leg.get_side Leg.get_rawBasis PortfolioHeader.get_capital PortfolioHeader.set_capital
      checkOracleFresh postAdlRawAddU64 deriveAdlU64 legCloseCap computeMarginReq
    repeat (first
      | (with_reducible apply IdK.bind_findOrAlloc pfL
         intro _ _)
      | (with_reducible apply IdK.bind_findOrAlloc pfS
         intro _ _)
      | with_reducible exact creditTradeFee_oracle_idk pfL pfS _
      | with_reducible exact updatePremiumEwma_oracle_idk pfL.vm _ _ _ _
      | with_reducible exact applyExecSpread_oracle_idk pfL pfS _ _ _
      | with_reducible exact requirePortfolioIm_oracle_idk pfL.vm _ _ _
      | (with_reducible apply settle_oracle_idk pfL
         lt8)
      | (with_reducible apply settle_oracle_idk pfS
         lt8)
      | (with_reducible apply credit_oracle_idk pfL
         lt8)
      | (with_reducible apply credit_oracle_idk pfS
         lt8)
      | ikO2s
      | dsimp only)
  · omega

private theorem tradeCore_mode1_idk {d m fL fS : Ptr}
    (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    (mktKeyPtr qty execPrice freshCtx curSlot mid : UInt64) (allowWideClose st : UInt8) :
    IdK (QOracle m) 983 (do
      SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
      let slotL ← findLegLoop fL mid 0
      let slotS ← findLegLoop fS mid 0
      SolanaM.require (slotL < MAX_LEGS && slotS < MAX_LEGS) PErr.legNotFound
      let lpL := legPtrAt fL slotL
      let lpS := legPtrAt fS slotS
      Leg.require_market lpL mktKeyPtr PErr.marketMismatch
      Leg.require_market lpS mktKeyPtr PErr.marketMismatch
      SolanaM.require ((← Leg.get_side lpL) == SIDE_LONG && (← Leg.get_side lpS) == SIDE_SHORT) PErr.invalidSide
      let _ ← settleAndRefreshLeg d m fL slotL curSlot false
      let _ ← settleAndRefreshLeg d m fS slotS curSlot false
      let oiL ← Market.get_oiLong m
      let oiS ← Market.get_oiShort m
      let rLegL ← Leg.get_rawBasis lpL
      let rLegS ← Leg.get_rawBasis lpS
      let rMktL ← Market.get_rawBasisLong m
      let rMktS ← Market.get_rawBasisShort m
      let redL ← sideCapAndRedU64 oiL rMktL rLegL qty
      let redS ← sideCapAndRedU64 oiS rMktS rLegS qty
      bilateralReduceCore m fL fS slotL slotS qty redL redS curSlot true
      applyExecSpread m fS fL qty execPrice (allowWideClose == 0)
      let markP ← Market.get_markPrice m
      if execPrice != 0 && execPrice != markP then
        if execPrice > markP then
          requirePortfolioIm fS freshCtx curSlot
        else
          requirePortfolioIm fL freshCtx curSlot
      freeLegIfEmpty fL slotL
      freeLegIfEmpty fS slotS) := by
  have c := clOracle pfL.vm
  apply IdK.mono
  · unfold Market.get_oiLong Market.get_oiShort Market.get_rawBasisLong Market.get_rawBasisShort
      Market.get_markPrice Leg.get_side Leg.get_rawBasis Leg.require_market
      sideCapAndRedU64 proportionalRawRedU64
    repeat (first
      | (with_reducible apply IdK.bind_require_cond pfL.vm
         intro _)
      | with_reducible exact findLegLoop_oracle_idk pfL.vm _ _ _
      | with_reducible exact applyExecSpread_oracle_idk pfS pfL _ _ _
      | with_reducible exact requirePortfolioIm_oracle_idk pfL.vm _ _ _
      | (with_reducible apply settle_oracle_idk pfL
         lt8)
      | (with_reducible apply settle_oracle_idk pfS
         lt8)
      | (with_reducible apply bilateralReduceCore_oracle_idk pfL pfS
         · lt8
         · lt8)
      | (with_reducible apply freeLegIfEmpty_oracle_idk pfL
         lt8)
      | (with_reducible apply freeLegIfEmpty_oracle_idk pfS
         lt8)
      | ikO2s
      | dsimp only)
  · omega

private theorem tradeCore_mode23_tail {d m fL fS : Ptr}
    (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    (qty execPrice freshCtx curSlot : UInt64) (mode targetSide : UInt8)
    (oiSide rMktSide slotSell slotBuy : UInt64)
    (hSell : slotSell.toNat < 8) (hBuy : slotBuy.toNat < 8) :
    IdK (QOracle m) 950 (do
      let lpSell := legPtrAt fL slotSell
      let _ ← settleAndRefreshLeg d m fL slotSell curSlot false
      let _ ← settleAndRefreshLeg d m fS slotBuy curSlot false
      let rSell ← Leg.get_rawBasis lpSell
      let rawXfer ← sideCapAndRedU64 oiSide rMktSide rSell qty
      let rSell' := rSell - rawXfer
      if rSell' > 0 then
        SolanaM.require ((← legCloseCap rSell' oiSide rMktSide) > 0) PErr.invalidParams
      debitLegRaw m fL slotSell rawXfer curSlot
      if mode == 2 then
        applyExecSpread m fS fL qty execPrice
      else
        applyExecSpread m fL fS qty execPrice
      let markP ← Market.get_markPrice m
      let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
      if fee > 0 then
        let cBuy ← PortfolioHeader.get_capital fS
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital fS (cBuy - fee)
        creditTradeFee d m fee
        updatePremiumEwma m qty execPrice markP oiSide
      creditLegRaw m fS slotBuy targetSide rawXfer curSlot
      requirePortfolioIm fS freshCtx curSlot
      if execPrice != 0 && execPrice != markP then
        let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
        if sellerPaid then
          requirePortfolioIm fL freshCtx curSlot
      freeLegIfEmpty fL slotSell) := by
  have c := clOracle pfL.vm
  apply IdK.mono
  · unfold Market.get_markPrice Market.get_tradeFeeBps
      Leg.get_rawBasis PortfolioHeader.get_capital PortfolioHeader.set_capital
      legCloseCap computeMarginReq sideCapAndRedU64 proportionalRawRedU64
    repeat (first
      | with_reducible exact creditTradeFee_oracle_idk pfL pfS _
      | with_reducible exact updatePremiumEwma_oracle_idk pfL.vm _ _ _ _
      | with_reducible exact applyExecSpread_oracle_idk pfL pfS _ _ _
      | with_reducible exact applyExecSpread_oracle_idk pfS pfL _ _ _
      | with_reducible exact requirePortfolioIm_oracle_idk pfL.vm _ _ _
      | with_reducible exact settle_oracle_idk pfL hSell _ _
      | with_reducible exact settle_oracle_idk pfS hBuy _ _
      | with_reducible exact debit_oracle_idk pfL hSell
      | with_reducible exact credit_oracle_idk pfS hBuy
      | with_reducible exact freeLegIfEmpty_oracle_idk pfL hSell
      | ikO2s
      | dsimp only)
  · omega

private theorem tradeCore_mode23_idk {d m fL fS : Ptr}
    (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    (mktKeyPtr qty execPrice freshCtx curSlot mid : UInt64) (mode st : UInt8) :
    IdK (QOracle m) 983 (do
      SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
      if st == STATUS_ACTIVE then checkOracleFresh m curSlot
      let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
      let oiSide ← loadU64 m (if mode == 2 then Market.oiLongOff else Market.oiShortOff)
      let rMktSide ← loadU64 m (if mode == 2 then Market.rawBasisLongOff else Market.rawBasisShortOff)
      SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
      let slotSell ← findLegLoop fL mid 0
      SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
      let lpSell := legPtrAt fL slotSell
      Leg.require_market lpSell mktKeyPtr PErr.marketMismatch
      SolanaM.require ((← Leg.get_side lpSell) == targetSide) PErr.invalidSide
      let slotBuy ← findOrAllocLegSlot fS mktKeyPtr mid
      let lpBuy := legPtrAt fS slotBuy
      let sBuy ← Leg.get_side lpBuy
      SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
      let _ ← settleAndRefreshLeg d m fL slotSell curSlot false
      let _ ← settleAndRefreshLeg d m fS slotBuy curSlot false
      let rSell ← Leg.get_rawBasis lpSell
      let rawXfer ← sideCapAndRedU64 oiSide rMktSide rSell qty
      let rSell' := rSell - rawXfer
      if rSell' > 0 then
        SolanaM.require ((← legCloseCap rSell' oiSide rMktSide) > 0) PErr.invalidParams
      debitLegRaw m fL slotSell rawXfer curSlot
      if mode == 2 then
        applyExecSpread m fS fL qty execPrice
      else
        applyExecSpread m fL fS qty execPrice
      let markP ← Market.get_markPrice m
      let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
      if fee > 0 then
        let cBuy ← PortfolioHeader.get_capital fS
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital fS (cBuy - fee)
        creditTradeFee d m fee
        updatePremiumEwma m qty execPrice markP oiSide
      creditLegRaw m fS slotBuy targetSide rawXfer curSlot
      requirePortfolioIm fS freshCtx curSlot
      if execPrice != 0 && execPrice != markP then
        let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
        if sellerPaid then
          requirePortfolioIm fL freshCtx curSlot
      freeLegIfEmpty fL slotSell) := by
  have c := clOracle pfL.vm
  apply IdK.mono
  · unfold Leg.get_side Leg.require_market
    apply IdK.bind' c (IdK.of_pure c (PureM.require _ _))
    intro _
    have hFresh : IdK (QOracle m) 8 (checkOracleFresh m curSlot) := by
      apply IdK.mono
      · unfold checkOracleFresh Market.get_lastOracleSlot Market.get_maxStaleness
        repeat ikO2s
      · omega
    have hRest : IdK (QOracle m) 968 (do
        let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
        let oiSide ← loadU64 m (if mode == 2 then Market.oiLongOff else Market.oiShortOff)
        let rMktSide ← loadU64 m (if mode == 2 then Market.rawBasisLongOff else Market.rawBasisShortOff)
        SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
        let slotSell ← findLegLoop fL mid 0
        SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
        let lpSell : Ptr := legPtrAt fL slotSell
        requireKeyEq (lpSell + Leg.marketOff) mktKeyPtr PErr.marketMismatch
        SolanaM.require ((← loadU8 lpSell Leg.sideOff) == targetSide) PErr.invalidSide
        let slotBuy ← findOrAllocLegSlot fS mktKeyPtr mid
        let lpBuy : Ptr := legPtrAt fS slotBuy
        let sBuy ← loadU8 lpBuy Leg.sideOff
        SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
        let _ ← settleAndRefreshLeg d m fL slotSell curSlot false
        let _ ← settleAndRefreshLeg d m fS slotBuy curSlot false
        let rSell ← Leg.get_rawBasis lpSell
        let rawXfer ← sideCapAndRedU64 oiSide rMktSide rSell qty
        let rSell' := rSell - rawXfer
        if rSell' > 0 then
          SolanaM.require ((← legCloseCap rSell' oiSide rMktSide) > 0) PErr.invalidParams
        debitLegRaw m fL slotSell rawXfer curSlot
        if mode == 2 then
          applyExecSpread m fS fL qty execPrice
        else
          applyExecSpread m fL fS qty execPrice
        let markP ← Market.get_markPrice m
        let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
        if fee > 0 then
          let cBuy ← PortfolioHeader.get_capital fS
          SolanaM.require (cBuy >= fee) PErr.insufficientFunds
          PortfolioHeader.set_capital fS (cBuy - fee)
          creditTradeFee d m fee
          updatePremiumEwma m qty execPrice markP oiSide
        creditLegRaw m fS slotBuy targetSide rawXfer curSlot
        requirePortfolioIm fS freshCtx curSlot
        if execPrice != 0 && execPrice != markP then
          let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
          if sellerPaid then
            requirePortfolioIm fL freshCtx curSlot
        freeLegIfEmpty fL slotSell) := by
      apply IdK.mono
      · apply IdK.bind' c (IdK.of_pure c (PureM.loadU64 _ _))
        intro oiSide
        apply IdK.bind' c (IdK.of_pure c (PureM.loadU64 _ _))
        intro rMktSide
        apply IdK.bind' c (IdK.of_pure c (PureM.require _ _))
        intro _
        apply IdK.bind' c (findLegLoop_oracle_idk pfL.vm _ _ _)
        intro slotSell
        apply IdK.bind_require_cond pfL.vm
        intro hSellRaw
        have hSell : slotSell.toNat < 8 := by lt8
        apply IdK.bind' c (IdK.of_pure c (PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _))
        intro _
        apply IdK.bind' c (IdK.of_pure c (PureM.loadU8 _ _))
        intro _
        apply IdK.bind' c (IdK.of_pure c (PureM.require _ _))
        intro _
        apply IdK.bind_findOrAlloc pfS
        intro slotBuy hBuy
        apply IdK.bind' c (IdK.of_pure c (PureM.loadU8 _ _))
        intro sBuy
        apply IdK.bind' c (IdK.of_pure c (PureM.require _ _))
        intro _
        exact tradeCore_mode23_tail pfL pfS qty execPrice freshCtx curSlot mode
          (if mode == 2 then SIDE_LONG else SIDE_SHORT) oiSide rMktSide slotSell slotBuy hSell hBuy
      · omega
    dsimp only
    by_cases hst : (st == STATUS_ACTIVE) = true
    · simp only [hst, ↓reduceIte]
      exact IdK.bind' c hFresh fun _ => hRest
    · simp only [hst, Bool.false_eq_true, ↓reduceIte]
      exact IdK.mono (k := 968) (k' := 8 + 968) hRest (by omega)
  · omega

theorem tradeCore_oracle_idk {d m fL fS argsPtr : Ptr}
    (pfL : PFrame d m fL) (pfS : PFrame d m fS) :
    IdK (QOracle m) 1024 (tradeCore d m fL fS argsPtr) := by
  have c := clOracle pfL.vm
  apply IdK.mono
  · unfold tradeCore TradeArgs.get_mktKey TradeArgs.get_mode TradeArgs.get_allowWideClose
      TradeArgs.get_qty TradeArgs.get_execPrice TradeArgs.get_freshCtx
      Market.get_status Market.get_marketId
    apply IdK.bind' c (IdK.of_pure c (PureM.loadU64 _ _))
    intro mktKeyPtr
    apply IdK.bind' c (IdK.of_pure c (PureM.loadU8 _ _))
    intro mode
    apply IdK.bind' c (IdK.of_pure c (PureM.loadU8 _ _))
    intro allowWideClose
    apply IdK.bind' c (IdK.of_pure c (PureM.loadU64 _ _))
    intro qty
    apply IdK.bind' c (IdK.of_pure c (PureM.loadU64 _ _))
    intro execPrice
    apply IdK.bind' c (IdK.of_pure c (PureM.loadU64 _ _))
    intro freshCtx
    apply IdK.bind' c (IdK.of_pure c (PureM.require _ _))
    intro _
    apply IdK.bind' c (IdK.of_pure c (PureM.loadU8 _ _))
    intro st
    apply IdK.bind' c (getClockSlot_oracle_idk pfL.vm)
    intro curSlot
    apply IdK.bind' c (IdK.of_pure c (PureM.loadU64 _ _))
    intro mid
    apply IdK.ite'
    · exact tradeCore_mode0_idk pfL pfS mktKeyPtr qty execPrice freshCtx curSlot mid st
    · apply IdK.ite'
      · exact tradeCore_mode1_idk pfL pfS mktKeyPtr qty execPrice freshCtx curSlot mid allowWideClose st
      · apply IdK.ite'
        · exact tradeCore_mode23_idk pfL pfS mktKeyPtr qty execPrice freshCtx curSlot mid mode st
        · exact IdK.of_pure c (PureM.fail _)
  · omega

theorem tradeCore_qoracle {d m fL fS argsPtr : Ptr}
    (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    {s t : SvmState} (room : StackRoom s 1024)
    (run : tradeCore d m fL fS argsPtr s = .ok () t) :
    QOracle m s t ∧ StackStep s t 1024 := by
  have hRes := IdK.run (tradeCore_oracle_idk pfL pfS (argsPtr := argsPtr)) (fun _ => room) run
  exact ⟨hRes.2, hRes.1⟩

theorem IdK.stackStore64 {m : Ptr} (vm : SpanValid m Market.size) {p o v : UInt64}
    (hp : p.toNat + o.toNat + 8 ≤ STACK_MEM_HI.toNat) :
    IdK (QOracle m) 0 (storeU64 p o v) := by
  unfold IdK
  intro s _ t _ hok
  have hnw : (p + o).toNat = p.toNat + o.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega
  refine ⟨StackStep.of_sp_eq 0 (storeU64_sp hok), fun x hx => ?_⟩
  have hlo : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (by decide) ((clOracle vm).nstack x hx)
  have hmem := (storeU64_ok_iff ..).mp hok
  subst hmem
  exact mem_writeU64_outside_span s (p + o) x v (by
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega) fun hin => by
      have hhi : x.toNat < (p + o).toNat + (8 : UInt64).toNat := hin.2
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega

theorem IdK.stackStore8 {m : Ptr} (vm : SpanValid m Market.size) {p o : UInt64} {v : UInt8}
    (hp : p.toNat + o.toNat + 1 ≤ STACK_MEM_HI.toNat) :
    IdK (QOracle m) 0 (storeU8 p o v) := by
  unfold IdK
  intro s _ t _ hok
  have hnw : (p + o).toNat = p.toNat + o.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega
  refine ⟨StackStep.of_sp_eq 0 (storeU8_sp hok), fun x hx => ?_⟩
  have hlo := (clOracle vm).nstack x hx
  have hgap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hmem := (storeU8_ok_iff ..).mp hok
  subst hmem
  exact mem_writeU8_ne s (p + o) x v fun hEq => by
    have := congrArg UInt64.toNat hEq
    omega

theorem IdK.bind_stackAlloc40 {m : Ptr} (_vm : SpanValid m Market.size)
    {β : Type} {k : Nat} {f : Ptr → SolanaM β}
    (hf : ∀ p : Ptr, p.toNat + 40 ≤ STACK_MEM_HI.toNat → IdK (QOracle m) k (f p)) :
    IdK (QOracle m) (k + 40) (stackAlloc TradeArgs.size >>= f) := by
  unfold IdK at hf ⊢
  intro s r t hr hok
  have hroom := hr (by omega)
  obtain ⟨p, s1, hAlloc, hRest⟩ := (bind_ok_iff ..).mp hok
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  have hAligned : (TradeArgs.size + 7 &&& (18446744073709551608 : UInt64)) = 40 := by decide
  rw [hAligned] at hRest
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hLe : 40 ≤ s.stackSp.toNat := by
    have := hroom.1
    have : STACK_MEM_LO.toNat = 0x200000000 := rfl
    omega
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    have h1 : (40 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [UInt64.toNat_sub_of_le s.stackSp 40 h1]
    rfl
  have hHi : (s.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := hroom.2
    omega
  have hst1 : StackStep s { s with stackSp := s.stackSp - 40 } 40 := by
    refine ⟨?_, ?_⟩
    · dsimp only
      omega
    · dsimp only
      omega
  have hres2 := hf (s.stackSp - 40) hHi { s with stackSp := s.stackSp - 40 } r t
    (fun hk => StackStep.room_after (hroom.mono (by omega)) hst1) hRest
  exact ⟨(hst1.trans hres2.1).mono (by omega), hres2.2⟩

theorem tradeNettedCore_qoracle {d m fB fS argsPtr : Ptr}
    (pfB : PFrame d m fB) (pfS : PFrame d m fS)
    {s t : SvmState} (room : StackRoom s 3200)
    (run : tradeNettedCore d m fB fS argsPtr s = .ok () t) :
    QOracle m s t ∧ StackStep s t 3200 := by
  have c := clOracle pfB.vm
  have hQ : IdK (QOracle m) 3200 (tradeNettedCore d m fB fS argsPtr) := by
    apply IdK.mono
    · unfold tradeNettedCore TradeArgs.get_mktKey TradeArgs.get_allowWideClose
        TradeArgs.get_qty TradeArgs.get_execPrice TradeArgs.get_freshCtx
        TradeArgs.set_mktKey TradeArgs.set_execPrice TradeArgs.set_freshCtx
        TradeArgs.set_mode TradeArgs.set_allowWideClose TradeArgs.set_qty
        Market.get_marketId
      repeat (first
        | (with_reducible apply IdK.bind_stackAlloc40 pfB.vm
           intro _ _)
        | with_reducible exact IdK.stackStore64 pfB.vm (by
            have : TradeArgs.mktKeyOff.toNat = 0 := rfl
            have : TradeArgs.qtyOff.toNat = 16 := rfl
            have : TradeArgs.execPriceOff.toNat = 24 := rfl
            have : TradeArgs.freshCtxOff.toNat = 32 := rfl
            omega)
        | with_reducible exact IdK.stackStore8 pfB.vm (by
            have : TradeArgs.modeOff.toNat = 8 := rfl
            have : TradeArgs.allowWideCloseOff.toNat = 9 := rfl
            omega)
        | with_reducible exact legCloseCapU64_oracle_idk pfB.vm _ _ _
        | with_reducible exact tradeCore_oracle_idk pfB pfS
        | with_reducible exact tradeCore_oracle_idk pfS pfB
        | ik_step c
        | dsimp only)
    · omega
  have hRes := IdK.run hQ (fun _ => room) run
  exact ⟨hRes.2, hRes.1⟩

open TxCommitAuto in
/-- Shared DMP commit bridge for Issue #139: any 3-account `(dex, mkt, pfl)` handler whose
    footprint is `PflFoot d m p` and preserves `MarketOracleFieldsEq` on `m` proves `Frozen`. -/
theorem dmp_frozen_of_oracleEq (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (u : DMPCtx c metas sg ix w.progId)
    (hFoot : MemStackOr (serializeTxWithCpi c metas sg ix w.progId hCpi) sPost
      (TypedKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (hEq : MarketOracleFieldsEq
      (Market.read (serializeTxWithCpi c metas sg ix w.progId hCpi) (u.b.dataPtr 1))
      (Market.read sPost (u.b.dataPtr 1))) :
    Frozen w c (commitTx c metas sg sPost) := by
  have hFrame : MemStackOr (serializeTxWithCpi c metas sg ix w.progId hCpi) sPost
      (u.b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.weaken (fun _ h => dmp_foot_dirty u h) hFoot
  have hs0 := serializeTxWithCpi_mem c metas sg ix w.progId hCpi
  let post := commitTx c metas sg sPost
  let wire : ChainWireEnv c w.progId (fun _ _ => .ok () sPost) metas sg ix 3 post :=
    ⟨u.b, sPost, rfl, rfl⟩
  have effect : CommitEffect wire [0, 1, 2] :=
    ⟨fun x clean => (hFrame x clean).trans (congrFun hs0 x)⟩
  have hMx := commit_mem_to_acct wire effect (u.hnd 1) (Or.inl u.wM)
  have hmPre : mktOf u.oM = Market.read (serializeTxWithCpi c metas sg ix w.progId hCpi) (u.b.dataPtr 1) :=
    u.rdM.trans (dmp_mkt_mem hs0 _).symm
  have fM : Market.size.toNat ≤ (u.b.acct 1).data.size := by
    rw [dmp_acct_eq u.b u.hM, u.szM]
    exact Nat.le_refl _
  have hRdM : mktOf (post.acctOrEmpty (u.b.key 1)) = Market.read sPost (u.b.dataPtr 1) :=
    hMx.struct (svm_codec Market) fM
  intro k a b' ha hma _ hb _
  by_cases hk1 : k = u.b.key 1
  · subst hk1
    have haEq : a = u.oM := Option.some.inj (ha.symm.trans u.hM)
    subst haEq
    have hPost1 : post.acctOrEmpty (u.b.key 1) = b' := by
      simp [post, Chain.acctOrEmpty, hb]
    rw [hmPre, ← hPost1, hRdM]
    exact hEq
  · have hk0 : k ≠ u.b.key 0 := by
      intro heq
      subst heq
      have haEq : a = u.oD := Option.some.inj (ha.symm.trans u.hD)
      exact absurd ((haEq ▸ hma.2.1).symm.trans u.szD) (by decide)
    have hk2 : k ≠ u.b.key 2 := by
      intro heq
      subst heq
      have haEq : a = u.oP := Option.some.inj (ha.symm.trans u.hP)
      exact absurd ((haEq ▸ hma.2.1).symm.trans u.szP) (by decide)
    have clean : CleanKey u.b [0, 1, 2] k := CleanKey.of_key_ne fun i mem eq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h
      · exact hk0 (eq.symm.trans (congrArg u.b.key (Fin.ext h)))
      · exact hk1 (eq.symm.trans (congrArg u.b.key (Fin.ext h)))
      · exact hk2 (eq.symm.trans (congrArg u.b.key (Fin.ext h)))
    have same : post.accts k = c.accts k := by svm_commit_wire with wire
    have hbEq : b' = a := Option.some.inj (hb.symm.trans (same.trans ha))
    subst hbEq
    exact MarketOracleFieldsEq.refl _

end Percolator.Verify.TypedOracleTradeIdK

#print axioms Percolator.Verify.TypedOracleTradeIdK.tradeCore_qoracle
#print axioms Percolator.Verify.TypedOracleTradeIdK.mode0Phase_oracle_idk
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOracleTradeIdK."
