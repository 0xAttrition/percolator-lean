/-
  Typed oracle-adapter specs, proved directly on the compiled handlers
  `Percolator.Core.SimpleOps.handleUpdateOracle`, `OracleAdapter.handleInitAdapter`,
  and `OracleAdapter.handleCrank`.
-/
import Lean
import Percolator.Core.SimpleOps
import Percolator.OracleAdapter
import LeanSVM.Verify.Specs
import LeanSVM.Verify.Pure
import LeanSVM.Verify.LoopFrame
import LeanSVM.Verify.Layout
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.MathAuto

open Lean Meta Elab Tactic
open LeanSVM LeanSVM.Math
open LeanSVM.Verify hiding bind_rawLoadU16_ok bind_rawLoadU32_ok bind_rawLoadU64_ok bind_loadU8_ok bind_loadU16_ok
  bind_loadU32_ok bind_loadU64_ok bind_require_ok bind_pureM_ok bind_checkedAdd64_ok bind_checkedSub64_ok
open LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.PeelFrameAuto
open Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts Percolator.OracleAdapter

namespace Percolator.Verify.TypedOracleAdapterSpecs

elab "expand_sidePay" h:ident : tactic => withMainContext do
  let n := `Percolator.Core.SimpleOps.applySidePay
  let ld ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars ld.type
  let ty' ← deltaExpand ty (fun c => c == n)
  liftMetaTactic1 fun mvarId => mvarId.changeLocalDecl ld.fvarId ty'

abbrev sidePay := Percolator.Core.SimpleOps.applySidePay

private theorem stack_keep {mData : Ptr} {s s' : SvmState}
    (hv : SpanValid mData Market.size)
    (hMem : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    Market.read s' mData = Market.read s mData :=
  Market.read_eq_of_memStackOr hv (MemStackOr.of_stack_writes (fun _ => False) hMem)
    (fun _ _ => id)

private theorem mul_keep (mData a b d q : UInt64) (s s' : SvmState)
    (hv : SpanValid mData Market.size)
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : mulDiv64 a b d s = .ok q s') :
    Market.read s' mData = Market.read s mData ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧
    q.toNat = (a.toNat * b.toNat) / d.toNat := by
  obtain ⟨_, hq, _, _, step, frame, _, _⟩ := MathSpecs.mulDiv64_full_spec a b d q s s' ⟨hLo, hHi⟩ h
  exact ⟨stack_keep hv frame, by
    have := step.2
    omega, by
    have := step.1
    omega, hq⟩

private theorem ceil_keep (mData a b d q : UInt64) (s s' : SvmState)
    (hv : SpanValid mData Market.size)
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : mulDiv64Ceil a b d s = .ok q s') :
    Market.read s' mData = Market.read s mData ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + 8 := by
  obtain ⟨_, _, _, _, _, step, frame, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec a b d q s s' ⟨hLo, hHi⟩ h
  exact ⟨stack_keep hv frame, by
    have := step.2
    omega, by
    have := step.1
    omega⟩

private theorem shr1_le (x : UInt64) : x >>> 1 ≤ x := by
  apply UInt64.le_iff_toNat_le.mpr
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_self _ _

private theorem sub_ne_of_lt {a b : UInt64} (h : a < b) : b - a ≠ 0 := by
  intro hz
  have hlt : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp h
  have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt)
  have hsub : (b - a).toNat = b.toNat - a.toNat := UInt64.toNat_sub_of_le _ _ hle
  have hz0 : (0 : UInt64).toNat = 0 := rfl
  rw [hz, hz0] at hsub
  omega

private theorem kernClock_iff (r : UInt64) (s s' : SvmState) :
    Percolator.Core.Kernels.getClockSlot s = .ok r s' ↔ getClockSlot s = .ok r s' := by
  unfold Percolator.Core.Kernels.getClockSlot getClockSlot getClock loadU64
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff, UInt64.add_zero]

private theorem clock_keep (mData slot : UInt64) (s s' : SvmState)
    (hv : SpanValid mData Market.size)
    (hLo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNe : s.stackSp - 40 ≠ 0)
    (h : Percolator.Core.Kernels.getClockSlot s = .ok slot s') :
    slot = s.slot ∧ s'.stackSp = s.stackSp - 40 ∧
    Market.read s' mData = Market.read s mData ∧
    s'.stackSp.toNat = s.stackSp.toNat - 40 ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
  have hG : getClockSlot s = .ok slot s' := (kernClock_iff slot s s').mp h
  rcases getClockSlot_ok_spec slot s s' hLo hNe hG with ⟨hSlot, hSp, hMem⟩
  have hsub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [h40]
      exact hLo)), h40]
  have hRead : Market.read s' mData = Market.read s mData := by
    refine (Market.read_eq_of_mem_agree hv ?_).symm
    intro x hx
    apply hMem x
    intro hin
    unfold inSpan at hin hx
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [h40] at hin
    have hbase : STACK_MEM_HI.toNat ≤ x.toNat := by
      have hlo := hv.1
      omega
    have hxSp : s.stackSp.toNat ≤ x.toNat := Nat.le_trans hHi hbase
    have hlt : x.toNat < (s.stackSp - 40).toNat + 40 := hin.2
    rw [hsub] at hlt
    omega
  refine ⟨hSlot, hSp, hRead, ?_, ?_⟩
  · rw [hSp, hsub]
  · rw [hSp, hsub]
    omega

private theorem unpack_pure (input : Ptr) : PureM (Lifecycle.UpdateOracleAccs.unpack input) := by
  unfold Lifecycle.UpdateOracleAccs.unpack
  refine PureM.bind ?_ ?_
  · unfold LeanSVM.Verify.unpack2
    exact PureM.parseStrict2 input _
  · intro x
    exact PureM.pure x

/-- `winnerGainK` is either `pure deltaK` or one `mulDiv64`; both leave the market image and spend ≤ 8 stack. -/
private theorem gain_keep (mData oiW rW dk gain : UInt64) (s s' : SvmState)
    (hv : SpanValid mData Market.size)
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : winnerGainK oiW rW dk s = .ok gain s') :
    Market.read s' mData = Market.read s mData ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + 8 := by
  unfold winnerGainK at h
  by_cases hc : (rW == 0 || oiW >= rW) = true
  · simp only [hc, ↓reduceIte] at h
    rcases (pure_ok_iff dk gain s s').mp h with ⟨_, hs⟩
    cases hs
    exact ⟨rfl, hHi, by omega⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have ⟨hR, hHi', hBk, _⟩ := mul_keep mData oiW dk rW gain s s' hv hLo hHi h
    exact ⟨hR, hHi', hBk⟩

/- Side-pay touches only `kLong` / `kShort` (plus stack scratch). -/
private theorem factorBranch {α β : Type} {c : Prop} [Decidable c]
    {l r : SolanaM α} {k : α → SolanaM β} :
    (if c then l >>= k else r >>= k) = ((if c then l else r) >>= k) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]

private theorem loss_keep {mData oi delta basis loss : UInt64} {s s' : SvmState}
    (hv : SpanValid mData Market.size) (hLo : 8 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (if basis == 0 then pure delta else mulDiv64Ceil oi delta basis) s = .ok loss s') :
    Market.read s' mData = Market.read s mData ∧
      s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 8 := by
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨rfl, hHi, by omega⟩
  · exact ceil_keep _ _ _ _ _ _ _ hv hLo hHi h

private theorem side_k (mData : Ptr) (win : Bool) (delta : UInt64) (s s' : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 24 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
    (h : sidePay mData win delta s = .ok () s') :
    ∃ kL kS, Market.read s' mData = { Market.read s mData with kLong := kL, kShort := kS } ∧
      s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      s.stackSp.toNat ≤ s'.stackSp.toNat + 16 := by
  unfold sidePay Percolator.Core.SimpleOps.applySidePay at h
  have hne := beq_eq_false_iff_ne.mpr hZ
  cases win <;> simp only [hne, Bool.false_eq_true, ↓reduceIte, Market.get_oiLong,
    Market.get_rawBasisLong, Market.get_oiShort, Market.get_rawBasisShort,
    Market.add_kLong, Market.add_kShort, Market.sub_kLong, Market.sub_kShort] at h
  all_goals
    obtain ⟨oiW, _, h⟩ := bind_pureM_ok h
    obtain ⟨rW, _, h⟩ := bind_pureM_ok h
    obtain ⟨oi, _, h⟩ := bind_pureM_ok h
    obtain ⟨basis, _, h⟩ := bind_pureM_ok h
    obtain ⟨dk, _, h⟩ := bind_pureM_ok h
    obtain ⟨gain, s1, hGain, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨read1, hi1, back1⟩ := gain_keep mData oiW rW dk gain s s1 hv (by omega) hHi hGain
    obtain ⟨_, s2, hAdd, h⟩ := (bind_ok_iff ..).mp h
    have read2 := by
      first
      | exact Market.read_after_add_kLong mData gain _ s1 s2 hv hAdd
      | exact Market.read_after_add_kShort mData gain _ s1 s2 hv hAdd
    have sp2 : s2.stackSp = s1.stackSp := by
      obtain ⟨_, _, _, hs⟩ := (addU64AtErr_ok_iff ..).mp hAdd
      rw [hs]
      rfl
    rw [factorBranch] at h
    obtain ⟨loss, s3, hLoss, h⟩ := (bind_ok_iff ..).mp h
    have ⟨read3, hi3, back3⟩ := loss_keep (oi := oi) (delta := dk) (basis := basis)
      hv (by
        rw [sp2]
        omega) (by
        rw [sp2]
        exact hi1) hLoss
    obtain ⟨_, s4, hSub, hRet⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRet
    have read4 := by
      first
      | exact Market.read_after_sub_kLong mData loss _ _ s3 s' hv hSub
      | exact Market.read_after_sub_kShort mData loss _ _ s3 s' hv hSub
    have sp4 : s'.stackSp = s3.stackSp := by
      obtain ⟨_, _, _, hs⟩ := (subU64At_ok_iff ..).mp hSub
      rw [hs]
      rfl
    refine ⟨(Market.read s' mData).kLong, (Market.read s' mData).kShort, ?_, ?_, ?_⟩
    · rw [read4.1, read3, read2.1, read1]
    · rw [sp4]
      exact hi3
    · rw [sp2] at back3
      rw [sp4]
      omega

private def oracleFund (mData : Ptr) (newPrice : UInt64) (fundSign : UInt8)
  (fundE6 curSlot : UInt64) : SolanaM Unit := do
  if fundE6 > 0 then
    sidePay mData (fundSign != 0) fundE6
  Market.set_markPrice mData newPrice
  Market.set_lastOracleSlot mData curSlot

private def oraclePrice (mData : Ptr) (newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 curSlot : UInt64) :
    SolanaM Unit := do
  let (netLong, netDelta) : Bool × UInt64 :=
    if newPrice > oldPrice then
      if fundE6 == 0 then (true, diff)
      else if fundSign != 0 then (true, diff + fundE6)
      else if diff >= fundE6 then (true, diff - fundE6)
      else (false, fundE6 - diff)
    else if oldPrice > newPrice then
      if fundE6 == 0 then (false, diff)
      else if fundSign == 0 then (false, diff + fundE6)
      else if diff >= fundE6 then (false, diff - fundE6)
      else (true, fundE6 - diff)
    else
      (fundSign != 0, fundE6)
  if netDelta > 0 then
    sidePay mData netLong netDelta
  Market.set_markPrice mData newPrice
  Market.set_lastOracleSlot mData curSlot

private def oracleJoin (mData : Ptr) (newPrice oldPrice diff : UInt64) (fundSign : UInt8)
  (fundE6 oiL oiS curSlot : UInt64) :
    SolanaM Unit := do
  let maxOiCur := if oiL > oiS then oiL else oiS
  if maxOiCur > 0 then
    let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
    SolanaM.require (decide (curNot ≤ MAX_MKT_NOTIONAL)) PErr.oiLimitExceeded
  oraclePrice mData newPrice oldPrice diff fundSign fundE6 curSlot

private def oracleEmpty (mData : Ptr)
    (newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 oiL oiS curSlot : UInt64) : SolanaM Unit := do
  SolanaM.require (fundSign == 0 && fundE6 == 0) PErr.oracleClamp
  oracleJoin mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot

private def oracleLoaded (mData : Ptr)
    (newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 oiL oiS curSlot lastSlot : UInt64) : SolanaM Unit := do
  let rawMaxMove ← Market.get_maxMoveBps mData
  let effMaxMove :=
    if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
  let maxAllowed ← mulDiv64 oldPrice effMaxMove BPS_DEN
  SolanaM.require (decide (diff ≤ maxAllowed)) PErr.oracleClamp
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
    SolanaM.require (decide (fundSign ≤ 1) && decide (fundE6 ≤ fundCap)) PErr.oracleClamp
  oracleJoin mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot

private theorem flat4 (pre : Market) (kL kS np sl : UInt64) :
    { {pre with kLong := kL, kShort := kS} with markPrice := np, lastOracleSlot := sl } =
      {pre with kLong := kL, kShort := kS, markPrice := np, lastOracleSlot := sl} := rfl

private theorem flatK (pre : Market) (kL kS kL' kS' np sl : UInt64) :
    { {pre with kLong := kL, kShort := kS} with kLong := kL', kShort := kS', markPrice := np, lastOracleSlot := sl } =
      {pre with kLong := kL', kShort := kS', markPrice := np, lastOracleSlot := sl} := rfl

private theorem flat0 (base : Market) (np sl : UInt64) :
    { base with markPrice := np, lastOracleSlot := sl } =
      { base with kLong := base.kLong, kShort := base.kShort, markPrice := np, lastOracleSlot := sl } := rfl


private theorem sets_ok (mData newPrice curSlot : UInt64) (base : Market) (s s' : SvmState)
    (hv : SpanValid mData Market.size) (hRead : Market.read s mData = base)
    (h : (Market.set_markPrice mData newPrice >>= fun _ => Market.set_lastOracleSlot mData curSlot) s
        = .ok () s') :
    Market.read s' mData = { base with markPrice := newPrice, lastOracleSlot := curSlot } := by
  rw [bind_ok_iff] at h
  rcases h with ⟨_, s1, hM, hS⟩
  rcases Market.read_after_set_markPrice mData newPrice s s1 hv hM with ⟨hM', _⟩
  rcases Market.read_after_set_lastOracleSlot mData curSlot s1 s' hv hS with ⟨hS', _⟩
  rw [hS', hM', hRead]

private theorem fund_ok (mData newPrice : UInt64) (fundSign : UInt8) (fundE6 curSlot : UInt64) (base : Market)
    (s s' : SvmState) (hv : SpanValid mData Market.size)
    (hLo : 24 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRead : Market.read s mData = base)
    (h : oracleFund mData newPrice fundSign fundE6 curSlot s = .ok () s') :
    ∃ kL kS, Market.read s' mData =
      { base with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } := by
  unfold oracleFund at h
  dsimp only at h
  by_cases hf : fundE6 > 0
  · simp only [hf, ↓reduceIte] at h
    rw [bind_ok_iff] at h
    rcases h with ⟨_, s1, hSide, h⟩
    have hZ : fundE6 ≠ 0 := by
      intro hz
      rw [hz] at hf
      exact UInt64.lt_irrefl _ hf
    have ⟨kL, kS, hR, hHi1, _⟩ :=
      side_k mData (fundSign != 0) fundE6 s s1 hv hLo hHi hZ hSide
    have hRead1 : Market.read s1 mData = { base with kLong := kL, kShort := kS } := by
      rw [hR, hRead]
    have hS := sets_ok mData newPrice curSlot ({ base with kLong := kL, kShort := kS }) s1 s' hv hRead1 h
    refine ⟨kL, kS, ?_⟩
    rw [hS, flat4]
  · simp only [hf, ↓reduceIte] at h
    have hS := sets_ok mData newPrice curSlot base s s' hv hRead h
    refine ⟨base.kLong, base.kShort, ?_⟩
    rw [hS, flat0]

private theorem price_ok (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 curSlot : UInt64)
    (base : Market) (s s' : SvmState) (hv : SpanValid mData Market.size)
    (hLo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRead : Market.read s mData = base)
    (_hUp : newPrice > oldPrice → diff ≠ 0) (_hDn : oldPrice > newPrice → diff ≠ 0)
    (h : oraclePrice mData newPrice oldPrice diff fundSign fundE6 curSlot s = .ok () s') :
    ∃ kL kS, Market.read s' mData =
      { base with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } := by
  unfold oraclePrice at h
  dsimp only at h
  generalize hNet : (if newPrice > oldPrice then
      if fundE6 == 0 then (true, diff)
      else if fundSign != 0 then (true, diff + fundE6)
      else if diff >= fundE6 then (true, diff - fundE6)
      else (false, fundE6 - diff)
    else if oldPrice > newPrice then
      if fundE6 == 0 then (false, diff)
      else if fundSign == 0 then (false, diff + fundE6)
      else if diff >= fundE6 then (false, diff - fundE6)
      else (true, fundE6 - diff)
    else
      (fundSign != 0, fundE6)) = net at h
  rcases net with ⟨netLong, netDelta⟩
  dsimp only at h
  by_cases hn : netDelta > 0
  · simp only [hn, ↓reduceIte] at h
    rw [bind_ok_iff] at h
    rcases h with ⟨_, s1, hSide, h⟩
    have hZ : netDelta ≠ 0 := by
      intro hz
      rw [hz] at hn
      exact UInt64.lt_irrefl _ hn
    have ⟨kL, kS, hR, _, _⟩ := side_k mData netLong netDelta s s1 hv (by omega) hHi hZ hSide
    have hRead1 : Market.read s1 mData = { base with kLong := kL, kShort := kS } := by rw [hR, hRead]
    have hS := sets_ok mData newPrice curSlot ({ base with kLong := kL, kShort := kS }) s1 s' hv hRead1 h
    exact ⟨kL, kS, by rw [hS, flat4]⟩
  · simp only [hn, ↓reduceIte] at h
    have hS := sets_ok mData newPrice curSlot base s s' hv hRead h
    exact ⟨base.kLong, base.kShort, by rw [hS, flat0]⟩

private theorem join_ok (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 oiL oiS curSlot : UInt64)
    (base : Market) (s s' : SvmState) (hv : SpanValid mData Market.size)
    (hLo : 48 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRead : Market.read s mData = base)
    (hUp : newPrice > oldPrice → diff ≠ 0) (hDn : oldPrice > newPrice → diff ≠ 0)
    (h : oracleJoin mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot s = .ok () s') :
    ∃ kL kS, Market.read s' mData =
      { base with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } := by
  unfold oracleJoin at h
  dsimp only at h
  by_cases ho : (if oiL > oiS then oiL else oiS) > 0
  · simp only [ho, ↓reduceIte] at h
    rw [bind_ok_iff] at h
    rcases h with ⟨curNot, s1, hCeil, h⟩
    have ⟨hR, hHi1, hBk⟩ :=
      ceil_keep mData (if oiL > oiS then oiL else oiS) newPrice POS_SCALE curNot s s1 hv (by omega) hHi hCeil
    rw [bind_ok_iff] at h
    rcases h with ⟨_, s2, hReq, h⟩
    have hs2 : s2 = s1 := (require_ok_iff _ _ () s1 s2).mp hReq |>.2
    cases hs2
    have hLo2 : 40 ≤ s1.stackSp.toNat := by omega
    have hRead1 : Market.read s1 mData = base := by rw [hR, hRead]
    exact price_ok mData newPrice oldPrice diff fundSign fundE6 curSlot base s1 s' hv hLo2 hHi1
      hRead1 hUp hDn h
  · simp only [ho, ↓reduceIte] at h
    exact price_ok mData newPrice oldPrice diff fundSign fundE6 curSlot base s s' hv (by omega) hHi
      hRead hUp hDn h

private theorem empty_ok
    (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 oiL oiS curSlot : UInt64) (pre : Market)
    (s s' : SvmState) (hv : SpanValid mData Market.size)
    (hLo : 48 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRead : Market.read s mData = pre)
    (hUp : newPrice > oldPrice → diff ≠ 0) (hDn : oldPrice > newPrice → diff ≠ 0)
    (h : oracleEmpty mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot s = .ok () s') :
    ∃ kL kS, Market.read s' mData =
      { pre with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } := by
  unfold oracleEmpty at h
  rcases bind_require_ok h with ⟨_, h⟩
  exact join_ok mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot pre s s' hv hLo hHi
    hRead hUp hDn h

private theorem loaded_ok
    (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 oiL oiS curSlot lastSlot : UInt64)
    (pre : Market)
    (s s' : SvmState) (hv : SpanValid mData Market.size)
    (hLo : 64 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRead : Market.read s mData = pre)
    (hOld : oldPrice = pre.markPrice) (hLast : lastSlot = pre.lastOracleSlot)
    (hUp : newPrice > oldPrice → diff ≠ 0) (hDn : oldPrice > newPrice → diff ≠ 0)
    (h : oracleLoaded mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot lastSlot s
        = .ok () s') :
    ∃ kL kS eff, Market.read s' mData =
        { pre with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } ∧
      eff = (if curSlot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
        else pre.maxMoveBps) ∧
      diff.toNat ≤ pre.markPrice.toNat * eff.toNat / BPS_DEN.toNat := by
  unfold oracleLoaded at h
  dsimp only at h
  simp only [Market.get_maxMoveBps] at h
  rcases bind_pureM_ok h with ⟨raw, hRawOk, h⟩
  have hRaw : raw = pre.maxMoveBps := by
    have h1 : raw = (Market.read s mData).maxMoveBps := by
      have := (loadU64_ok_iff mData Market.maxMoveBpsOff raw s s).mp hRawOk
      simpa [Market.read] using this.1
    simpa [hRead] using h1
  let effM : UInt64 := if curSlot == lastSlot + 1 && raw > 1 then raw >>> 1 else raw
  rw [bind_ok_iff] at h
  rcases h with ⟨maxAllowed, s1, hMul, h⟩
  have hMulE : mulDiv64 oldPrice effM BPS_DEN s = .ok maxAllowed s1 := by simpa [effM] using hMul
  have ⟨hR1, hHi1, hBk1, hQ⟩ :=
    mul_keep mData oldPrice effM BPS_DEN maxAllowed s s1 hv (by omega) hHi hMulE
  rcases bind_require_ok h with ⟨hDec, h⟩
  have hNat : diff.toNat ≤ maxAllowed.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hDec)
  have hBoundM : diff.toNat ≤ pre.markPrice.toNat * effM.toNat / BPS_DEN.toNat := by
    have hQ' : maxAllowed.toNat = pre.markPrice.toNat * effM.toNat / BPS_DEN.toNat := by
      rw [hQ, hOld]
    rw [← hQ']
    exact hNat
  let eff : UInt64 :=
    if curSlot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
    else pre.maxMoveBps
  have hEffM : effM = eff := by
    simp only [effM, eff, hLast, hRaw]
    by_cases hb : (curSlot == pre.lastOracleSlot + 1 && decide (pre.maxMoveBps > 1)) = true
    · simp only [hb, ↓reduceIte]
      have hc : (curSlot == pre.lastOracleSlot + 1) = true ∧ pre.maxMoveBps > 1 := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hb
      simp only [hc.1, hc.2]
      rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hc : ¬ ((curSlot == pre.lastOracleSlot + 1) = true ∧ pre.maxMoveBps > 1) := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hb
      simp only [hc, ↓reduceIte]
  have hBound : diff.toNat ≤ pre.markPrice.toNat * eff.toNat / BPS_DEN.toNat := by
    rw [← hEffM]
    exact hBoundM
  have hRead1 : Market.read s1 mData = pre := by rw [hR1, hRead]
  have hLo1 : 56 ≤ s1.stackSp.toNat := by omega
  simp only [Market.get_fundingCfg] at h
  rcases bind_pureM_ok h with ⟨fcfg, _, h⟩
  have hJoin (t : SvmState) (hLt : 48 ≤ t.stackSp.toNat)
      (hHit : t.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hRt : Market.read t mData = pre)
      (hJ : oracleJoin mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot t = .ok () s') :
      ∃ kL kS, Market.read s' mData =
        { pre with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } :=
    join_ok mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot pre t s' hv hLt hHit hRt
      hUp hDn hJ
  by_cases hz : (fcfg == 0) = true
  · simp only [hz, ↓reduceIte] at h
    rcases bind_require_ok h with ⟨_, h⟩
    rcases hJoin s1 (by omega) hHi1 hRead1 h with ⟨kL, kS, hPost⟩
    exact ⟨kL, kS, eff, hPost, rfl, hBound⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hz2 :
        ((if curSlot - lastSlot < SLOTS_PER_8H * 10 then curSlot - lastSlot else SLOTS_PER_8H * 10) == 0 ||
            (maxAllowed - diff) == 0) = true
    · simp only [hz2, ↓reduceIte] at h
      have h0 := bind_pure_ok h
      rcases bind_require_ok h0 with ⟨_, h⟩
      rcases hJoin s1 (by omega) hHi1 hRead1 h with ⟨kL, kS, hPost⟩
      exact ⟨kL, kS, eff, hPost, rfl, hBound⟩
    · simp only [hz2, Bool.false_eq_true, ↓reduceIte] at h
      rw [bind_ok_iff] at h
      rcases h with ⟨maxFundDelta, s2, hMul2, h⟩
      have ⟨hR2, hHi2, hBk2, _⟩ :=
        mul_keep mData _ _ _ maxFundDelta s1 s2 hv (by omega) hHi1 hMul2
      rcases bind_require_ok h with ⟨_, h⟩
      have hRead2 : Market.read s2 mData = pre := by rw [hR2, hRead1]
      have hLo2 : 48 ≤ s2.stackSp.toNat := by omega
      rcases hJoin s2 hLo2 hHi2 hRead2 h with ⟨kL, kS, hPost⟩
      exact ⟨kL, kS, eff, hPost, rfl, hBound⟩

private theorem pack (pre post : Market) (s : SvmState) (newPrice eff kL kS : UInt64)
    (hPost : post = { pre with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := s.slot })
    (hGt : pre.lastOracleSlot < s.slot)
    (hP : 0 < newPrice ∧ newPrice ≤ MAX_PRICE)
    (hE : eff ≤ pre.maxMoveBps)
    (hEf : eff = (if s.slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
      else pre.maxMoveBps))
    (hClamp : (pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0) ∨
      (let diff := if newPrice ≥ pre.markPrice then newPrice - pre.markPrice else pre.markPrice - newPrice
       diff.toNat ≤ pre.markPrice.toNat * eff.toNat / BPS_DEN.toNat)) :
    post.lastOracleSlot = s.slot ∧ pre.lastOracleSlot < s.slot ∧ post.markPrice = newPrice ∧
      0 < newPrice ∧ newPrice ≤ MAX_PRICE ∧ eff ≤ pre.maxMoveBps ∧
      eff = (if s.slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
        else pre.maxMoveBps) ∧
      ((pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0) ∨
        (let diff := if newPrice ≥ pre.markPrice then newPrice - pre.markPrice else pre.markPrice - newPrice
         diff.toNat ≤ pre.markPrice.toNat * eff.toNat / BPS_DEN.toNat)) ∧
      post.realizedPool = pre.realizedPool ∧ post.insurance = pre.insurance ∧
      post.totalPosPnl = pre.totalPosPnl ∧ post.buffer = pre.buffer ∧
      post.rewardAccrued = pre.rewardAccrued ∧ post.insFronted = pre.insFronted ∧
      post.oracleAuth = pre.oracleAuth ∧ post.dex = pre.dex ∧
      post.insuranceAuth = pre.insuranceAuth ∧ post.bufferAuth = pre.bufferAuth ∧
      post.rewardRecipient = pre.rewardRecipient := by
  subst hPost
  refine ⟨rfl, hGt, rfl, hP.1, hP.2, hE, hEf, hClamp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

instance (input : Ptr) : PureOp (Lifecycle.UpdateOracleAccs.unpack input) := ⟨unpack_pure input⟩

private theorem ld64 {mData off v : UInt64} {s s1 : SvmState} {f : Market → UInt64}
    (hRd : Market.read s1 mData = Market.read s mData)
    (hf : ∀ t, t.readU64 (mData + off) = f (Market.read t mData))
    (h : loadU64 mData off s1 = .ok v s1) : v = f (Market.read s mData) := by
  rw [← hRd, ← hf]
  exact ((loadU64_ok_iff mData off v s1 s1).mp h).1

/-- Successful `handleUpdateOracle` is signed by `oracleAuth`, clamps a non-empty mark,
    stamps `lastOracleSlot`, and leaves authorities and accounting buckets unchanged. -/
theorem core_op4_oracle_auth_and_clamp
    (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNe : s.stackSp - 40 ≠ 0)
    (h : handleUpdateOracle input s = .ok () s') :
    ∃ mkt oracleAuth ix progId,
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      (Market.read s (AccountView.dataPtr mkt)).oracleAuth =
        readPubkey s (AccountView.keyPtr oracleAuth) ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size →
        let mData := AccountView.dataPtr mkt
        let pre := Market.read s mData
        let post := Market.read s' mData
        ∃ newPrice eff,
          post.lastOracleSlot = s.slot ∧
          pre.lastOracleSlot < s.slot ∧
          post.markPrice = newPrice ∧
          0 < newPrice ∧ newPrice ≤ MAX_PRICE ∧
          eff ≤ pre.maxMoveBps ∧
          eff = (if s.slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1
                 then pre.maxMoveBps >>> 1 else pre.maxMoveBps) ∧
          ((pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0) ∨
            (let diff := if newPrice ≥ pre.markPrice then newPrice - pre.markPrice
                         else pre.markPrice - newPrice
             diff.toNat ≤ (pre.markPrice.toNat * eff.toNat) / BPS_DEN.toNat)) ∧
          post.realizedPool = pre.realizedPool ∧
          post.insurance = pre.insurance ∧
          post.totalPosPnl = pre.totalPosPnl ∧
          post.buffer = pre.buffer ∧
          post.rewardAccrued = pre.rewardAccrued ∧
          post.insFronted = pre.insFronted ∧
          post.oracleAuth = pre.oracleAuth ∧
          post.dex = pre.dex ∧
          post.insuranceAuth = pre.insuranceAuth ∧
          post.bufferAuth = pre.bufferAuth ∧
          post.rewardRecipient = pre.rewardRecipient) := by
  unfold handleUpdateOracle at h
  rcases bind_pureM_ok h with ⟨tup, hUn, h⟩
  rcases tup with ⟨mkt, oracleAuth, ix, progId⟩
  rcases bind_pureM_unit_ok (PureM.require (decide (ix.len ≥ 18)) _) h with ⟨_, h⟩
  rcases bind_pureM_unit_ok (PureM.requireSigner oracleAuth) h with ⟨hSig, h⟩
  have hSigner : s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 := by
    have hI := (requireSigner_ok_iff oracleAuth Err.missingRequiredSignature s s).mp hSig
    simpa [AccountView.requireSigner, requireSigner] using hI.1
  rcases bind_pureM_unit_ok (PureM.requireWritable mkt) h with ⟨_, h⟩
  rcases bind_pureM_unit_ok
      (pureM_checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic) h with ⟨_, h⟩
  simp only [Market.get_status] at h
  rcases bind_pureM_ok h with ⟨_, _, h⟩
  rcases bind_pureM_unit_ok (PureM.require _ _) h with ⟨_, h⟩
  simp only [Market.require_oracleAuth] at h
  rcases bind_pureM_unit_ok (PureM.requireKeyEq (AccountView.dataPtr mkt + Market.oracleAuthOff)
      (AccountView.keyPtr oracleAuth) _) h with ⟨hAuth, h⟩
  have hKey := (requireKeyEq_ok_iff _ _ _ s s).mp hAuth
  have hAuthKey : (Market.read s (AccountView.dataPtr mkt)).oracleAuth =
      readPubkey s (AccountView.keyPtr oracleAuth) := by simpa [Market.read] using hKey.1
  refine ⟨mkt, oracleAuth, ix, progId, hUn, hSigner, hAuthKey, ?_⟩
  intro hv
  let mData := AccountView.dataPtr mkt
  rw [bind_ok_iff] at h
  rcases h with ⟨curSlot, s1, hClk, h⟩
  have ⟨hSlot, _, hRd, _, hHi1⟩ :=
    clock_keep mData curSlot s s1 hv (by omega) hHi hNe hClk
  have hLo1 : 300 ≤ s1.stackSp.toNat := by
    have hsub := (clock_keep mData curSlot s s1 hv (by omega) hHi hNe hClk).2.2.2.1
    omega
  simp only [Market.get_lastOracleSlot] at h
  rcases bind_pureM_ok h with ⟨lastSlot, hLast, h⟩
  rcases bind_require_ok h with ⟨hGtB, h⟩
  have hGt : lastSlot < curSlot := of_decide_eq_true hGtB
  rcases bind_pureM_ok h with ⟨newPrice, _, h⟩
  rcases bind_pureM_ok h with ⟨fundSign, _, h⟩
  rcases bind_pureM_ok h with ⟨fundE6, _, h⟩
  rcases bind_require_ok h with ⟨hPr, h⟩
  have hPrice : 0 < newPrice ∧ newPrice ≤ MAX_PRICE := by
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hPr
  simp only [Market.get_markPrice, Market.get_oiLong, Market.get_oiShort,
    Market.get_rawBasisLong, Market.get_rawBasisShort] at h
  rcases bind_pureM_ok h with ⟨oldPrice, hOldOk, h⟩
  rcases bind_pureM_ok h with ⟨oiL, hOiL, h⟩
  rcases bind_pureM_ok h with ⟨oiS, hOiS, h⟩
  rcases bind_pureM_ok h with ⟨rL, hRL, h⟩
  rcases bind_pureM_ok h with ⟨rS, hRS, h⟩
  have hOld : oldPrice = (Market.read s mData).markPrice := ld64 hRd (fun _ => by simp [Market.read]) hOldOk
  have hOiLv : oiL = (Market.read s mData).oiLong := ld64 hRd (fun _ => by simp [Market.read]) hOiL
  have hOiSv : oiS = (Market.read s mData).oiShort := ld64 hRd (fun _ => by simp [Market.read]) hOiS
  have hRLv : rL = (Market.read s mData).rawBasisLong := ld64 hRd (fun _ => by simp [Market.read]) hRL
  have hRSv : rS = (Market.read s mData).rawBasisShort := ld64 hRd (fun _ => by simp [Market.read]) hRS
  have hLastV : lastSlot = (Market.read s mData).lastOracleSlot := ld64 hRd (fun _ => by simp [Market.read]) hLast
  let pre := Market.read s mData
  let diff : UInt64 := if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice
  let isEmpty : Bool := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
  let eff : UInt64 :=
    if s.slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
    else pre.maxMoveBps
  have hEffLe : eff ≤ pre.maxMoveBps := by
    simp only [eff]
    split
    · exact shr1_le _
    · exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
  have hUp : newPrice > oldPrice → diff ≠ 0 := by
    intro hgt
    have hge : newPrice ≥ oldPrice := UInt64.le_of_lt hgt
    simp only [diff, hge, ↓reduceIte]
    exact sub_ne_of_lt hgt
  have hDn : oldPrice > newPrice → diff ≠ 0 := by
    intro hgt
    have hng : ¬ newPrice ≥ oldPrice := by
      intro hle
      exact UInt64.lt_irrefl _ (UInt64.lt_of_le_of_lt hle hgt)
    simp only [diff, hng, ↓reduceIte]
    exact sub_ne_of_lt hgt
  have hJoinRead : Market.read s1 mData = pre := hRd
  have hTail :
      (if isEmpty = true then
          oracleEmpty mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot
        else
          oracleLoaded mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot lastSlot) s1
        = .ok () s' := by
    simpa [oracleEmpty, oracleLoaded, oracleJoin, oraclePrice, oracleFund, isEmpty, diff] using h
  have hGtS : pre.lastOracleSlot < s.slot := by
    rw [hLastV, hSlot] at hGt
    exact hGt
  cases hEm : isEmpty
  · simp only [hEm, Bool.false_eq_true, ↓reduceIte] at hTail
    have ⟨kL, kS, effL, hPost, hEfL, hBound⟩ :=
      loaded_ok mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot lastSlot pre s1 s' hv
        (by omega) hHi1 hJoinRead hOld hLastV hUp hDn hTail
    have hPostS : Market.read s' mData =
        { pre with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := s.slot } := by
      simpa [hSlot] using hPost
    have hEffSame : effL = eff := by
      rw [hSlot] at hEfL
      simp only [eff, hEfL]
    have hBoundE : diff.toNat ≤ pre.markPrice.toNat * eff.toNat / BPS_DEN.toNat := by
      rw [← hEffSame]
      exact hBound
    dsimp only
    refine ⟨newPrice, eff, ?_⟩
    exact pack pre (Market.read s' mData) s newPrice eff kL kS hPostS hGtS hPrice hEffLe rfl
      (Or.inr (by simpa [diff, hOld] using hBoundE))
  · simp only [hEm, ↓reduceIte] at hTail
    have ⟨kL, kS, hPost⟩ :=
      empty_ok mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot pre s1 s' hv
        (by omega) hHi1 hJoinRead hUp hDn hTail
    have hPostS : Market.read s' mData =
        { pre with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := s.slot } := by
      simpa [hSlot] using hPost
    have hZed : pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0 := by
      have hB := hEm
      simp only [isEmpty, Bool.and_eq_true, beq_iff_eq] at hB
      rcases hB with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
      rw [hOiLv] at ha
      rw [hOiSv] at hb
      rw [hRLv] at hc
      rw [hRSv] at hd
      exact ⟨ha, hb, hc, hd⟩
    dsimp only
    refine ⟨newPrice, eff, ?_⟩
    exact pack pre (Market.read s' mData) s newPrice eff kL kS hPostS hGtS hPrice hEffLe rfl
      (Or.inl hZed)

private theorem take_pub {β : Type} (p1 p2 : Ptr) (err : UInt64) {f : Unit → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (pubkeyEq p1 p2 >>= fun b => SolanaM.require b err >>= f) s = .ok r s') :
    readPubkey s p1 = readPubkey s p2 ∧ f () s = .ok r s' := by
  rcases bind_pureM_ok h with ⟨b, hEq, h⟩
  rcases bind_require_ok h with ⟨hb, h⟩
  rcases (pubkeyEq_ok_iff p1 p2 b s s).mp hEq with ⟨hdec, _⟩
  exact ⟨of_decide_eq_true (by
    rw [← hdec]
    exact hb), h⟩

/-- A successful `parseOracleFeed` on Pyth V2 with the pin flag checks the feed id before the body. -/
private theorem pyth_pin_before_body
    (feed : AccountView) (ek eo ef : Ptr) (feedType : UInt8) (pinFid allowStale : Bool)
    (maxAge curSlot curTs : UInt64) (r : UInt64 × UInt64) (s s' : SvmState)
    (h : parseOracleFeed feed ek eo ef feedType pinFid allowStale maxAge curSlot curTs s = .ok r s') :
    feedType = FEED_PYTH_V2 → pinFid = true →
      readPubkey s (AccountView.dataPtr feed + PythOff.feedId) = readPubkey s ef := by
  intro hty hp
  unfold parseOracleFeed at h
  rcases bind_pureM_ok h with ⟨_, _, h⟩
  rcases bind_require_ok h with ⟨_, h⟩
  rcases bind_pureM_ok h with ⟨_, _, h⟩
  rcases bind_require_ok h with ⟨_, h⟩
  rcases bind_pureM_ok h with ⟨_, _, h⟩
  have hnc : (feedType == FEED_CUSTOM) = false := by
    rw [hty]
    decide
  have hpy : (feedType == FEED_PYTH_V2) = true := by
    rw [hty]
    decide
  simp only [hnc, Bool.false_eq_true, hpy, ↓reduceIte] at h
  rcases bind_require_ok h with ⟨_, h⟩
  rcases bind_pureM_ok h with ⟨_, _, h⟩
  rcases bind_require_ok h with ⟨_, h⟩
  rcases bind_pureM_ok h with ⟨_, _, h⟩
  rcases bind_require_ok h with ⟨_, h⟩
  simp only [hp, ↓reduceIte] at h
  rcases bind_pureM_ok h with ⟨b, hEq, h⟩
  rcases bind_require_ok h with ⟨hb, _⟩
  rcases (pubkeyEq_ok_iff _ _ b s s).mp hEq with ⟨hdec, _⟩
  exact of_decide_eq_true (by
    rw [← hdec]
    exact hb)

/-- Crank checks pinned program, market, and (Pyth) feed id before the update CPI. -/
theorem oracleAdapter_crank_respects_pin_and_auth
    (input : Ptr) (s s' : SvmState)
    (h : handleCrank input s = .ok () s') :
    ∃ n adp ix progId mkt feed perc aData s1 feedType flags,
      Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧
      AccountView.nextCursor adp s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok feed s ∧
      aData = AccountView.dataPtr adp ∧
      readPubkey s (AccountView.keyPtr perc) = readPubkey s (aData + AdpOff.percProg) ∧
      readPubkey s (AccountView.keyPtr mkt) = readPubkey s (aData + AdpOff.market) ∧
      feedType = s1.readU8 (aData + AdpOff.feedType) ∧
      flags = s1.readU8 (aData + AdpOff.flags) ∧
      (feedType = FEED_PYTH_V2 → (flags &&& FLAG_PIN_FID) ≠ 0 →
        readPubkey s1 (AccountView.dataPtr feed + PythOff.feedId) =
          readPubkey s1 (aData + AdpOff.feedId)) := by
  unfold handleCrank at h
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := bind_pureM_ok h
  dsimp only at h
  svm_peel h
  obtain ⟨mkt, hMkt, h⟩ := bind_pureM_ok h
  obtain ⟨feed, hFeed, h⟩ := bind_pureM_ok h
  obtain ⟨orac, _, h⟩ := bind_pureM_ok h
  obtain ⟨perc, _, h⟩ := bind_pureM_ok h
  svm_peel_ext_all h
  rw [bind_ok_iff] at h
  obtain ⟨⟨curSlot, curTs⟩, s1, _, h⟩ := h
  svm_peel_ext_all h
  rw [bind_ok_iff] at h
  obtain ⟨pr, _, hP, _⟩ := h
  refine ⟨n, adp, ix, progId, mkt, feed, perc, AccountView.dataPtr adp, s1, _, _, hParse, hMkt, hFeed, rfl,
    by assumption, by assumption, rfl, rfl, fun hty hnz => ?_⟩
  exact pyth_pin_before_body _ _ _ _ _ _ _ _ _ _ pr s1 _ hP hty ((bne_iff_ne).mpr hnz)


/-! ### Init adapter: pinned perc program, market, feed id, feed type, magic -/

private theorem u8_or_and (x y z : UInt8) : (x ||| y) &&& z = (x &&& z) ||| (y &&& z) := by
  apply UInt8.toBitVec_inj.mp
  simp [BitVec.and_or_distrib_right]

private theorem u8_or_zero (x : UInt8) : x ||| 0 = x := by
  apply UInt8.toBitVec_inj.mp
  rw [UInt8.toBitVec_or]
  have hz : ((0 : UInt8).toBitVec) = 0#8 := rfl
  rw [hz]
  exact BitVec.or_zero

private theorem or_pin_stable (f o : UInt8) (ho : (o &&& FLAG_PIN_FID) = 0) :
    ((f ||| o) &&& FLAG_PIN_FID) = (f &&& FLAG_PIN_FID) := by
  rw [u8_or_and, ho, u8_or_zero]

private theorem mask_has : (FLAG_HAS_QUOTE &&& FLAG_PIN_FID) = 0 := by decide
private theorem mask_qfid : (FLAG_PIN_QFID &&& FLAG_PIN_FID) = 0 := by decide
private theorem mask_hyb : (FLAG_HYBRID_AH &&& FLAG_PIN_FID) = 0 := by decide

private theorem pubkeyCopy_preserves (dst src watch : Ptr) (s s' : SvmState)
    (hd : dst.toNat + 32 ≤ 2 ^ 64) (hw : watch.toNat + 32 ≤ 2 ^ 64)
    (hDisj : spansDisjoint dst 32 watch 32)
    (h : pubkeyCopy dst src s = .ok () s') :
    readPubkey s' watch = readPubkey s watch := by
  apply readPubkey_eq_of_memEqRange hw
  intro x hx
  exact pubkeyCopy_preserves_outside hd h (not_inSpan_of_spansDisjoint hDisj hx)

private theorem field_disj_src
    (hv : SpanValid aData AdpOff.size) (off w src : UInt64)
    (hfit : off.toNat + w.toNat ≤ AdpOff.size.toNat)
    (hd : spansDisjoint aData AdpOff.size src 32) :
    spansDisjoint (aData + off) w src 32 := by
  have hAdd := (hv.field_noWrap (w := w.toNat) hfit).1
  rcases hd with h | h
  · exact Or.inl (by
      rw [hAdd]
      omega)
  · exact Or.inr (by
      rw [hAdd]
      omega)

private theorem copy_iff
    (hv : SpanValid aData AdpOff.size) (off src : UInt64) (s s' : SvmState)
    (hfit : off.toNat + 32 ≤ AdpOff.size.toNat)
    (hd : spansDisjoint aData AdpOff.size src 32)
    (hs : src.toNat + 32 ≤ 2 ^ 64)
    (h : pubkeyCopy (aData + off) src s = .ok () s') :
    s' = writePubkey s (aData + off) (readPubkey s src) := by
  have hNw := (hv.field_noWrap (w := 32) hfit).2.1
  have hdisj := field_disj_src hv off 32 src hfit hd
  exact (pubkeyCopy_ok_iff (aData + off) src s s' hdisj hNw hs).mp h

/-- `validAdapterSize` is exactly the 312-byte layout or the 328-byte hybrid layout. -/
private theorem adapterWords_le (len : UInt64) (h : validAdapterSize len = true) :
    (len >>> 3).toNat * 8 ≤ AdpOff.hybridSize.toNat := by
  unfold validAdapterSize at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have hlen : len = AdpOff.size := beq_iff_eq.mp h
    subst hlen
    decide
  · have hlen : len = AdpOff.hybridSize := beq_iff_eq.mp h
    subst hlen
    decide

/-- Zeroing `nWords` (≤ the 328-byte hybrid span) leaves a disjoint source pubkey untouched. -/
private theorem zero_keeps_src
    (aData src nWords : Ptr) (s s' : SvmState)
    (hv : SpanValid aData AdpOff.hybridSize)
    (hd : spansDisjoint aData AdpOff.hybridSize src 32)
    (hs : src.toNat + 32 ≤ 2 ^ 64)
    (hn : nWords.toNat * 8 ≤ AdpOff.hybridSize.toNat)
    (h : LeanSVM.CPI.zeroWords aData 0 nWords s = .ok () s') :
    readPubkey s' src = readPubkey s src := by
  have hFit : (0 : UInt64).toNat + nWords.toNat * 8 ≤ AdpOff.hybridSize.toNat := by simpa using hn
  have ⟨_, hDst, _⟩ := hv.field_noWrap hFit
  have hOff : (0 : UInt64).toNat + nWords.toNat * 8 < 2 ^ 64 := by
    have := hv.2
    omega
  apply readPubkey_eq_of_memEqRange hs
  intro x hx
  exact zeroWords_preserves_outside hDst hOff h
    (fun hw => not_inSpan_of_spansDisjoint hd hx (hv.inSpanNat_sub hFit hw))

private structure AdapterPin
    (aData percKey mktKey : Ptr) (fid0 perc0 mkt0 : Pubkey) (fl : UInt8) (st : SvmState) : Prop where
  feedOk : (fl &&& FLAG_PIN_FID) ≠ 0 → readPubkey st (aData + AdpOff.feedId) = fid0
  percOk : readPubkey st percKey = perc0
  mktOk : readPubkey st mktKey = mkt0

private theorem pin_mask
    {aData percKey mktKey : Ptr} {fid0 perc0 mkt0 : Pubkey} {fl o : UInt8} {st : SvmState}
    (inv : AdapterPin aData percKey mktKey fid0 perc0 mkt0 fl st)
    (ho : (o &&& FLAG_PIN_FID) = 0) :
    AdapterPin aData percKey mktKey fid0 perc0 mkt0 (fl ||| o) st where
  feedOk hnz := inv.feedOk (or_pin_stable fl o ho ▸ hnz)
  percOk := inv.percOk
  mktOk := inv.mktOk

private theorem src_keep_u8 (s : SvmState) (addr src : UInt64) (v : UInt8)
    (hs : src.toNat + 32 ≤ 2 ^ 64) (hd : spansDisjoint addr 1 src 32) :
    readPubkey (s.writeU8 addr v) src = readPubkey s src := by
  apply readPubkey_eq_of_memEqRange hs
  intro x hx
  exact mem_writeU8_outside s addr x v (not_inSpan_of_spansDisjoint hd hx)

private theorem src_keep_u32 (s : SvmState) (addr src : UInt64) (v : UInt32)
    (ha : addr.toNat + 4 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64)
    (hd : spansDisjoint addr 4 src 32) :
    readPubkey (s.writeU32 addr v) src = readPubkey s src := by
  apply readPubkey_eq_of_memEqRange hs
  intro x hx
  exact mem_writeU32_outside s addr x v ha (not_inSpan_of_spansDisjoint hd hx)

private theorem src_keep_u64 (s : SvmState) (addr src v : UInt64)
    (ha : addr.toNat + 8 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64)
    (hd : spansDisjoint addr 8 src 32) :
    readPubkey (s.writeU64 addr v) src = readPubkey s src := by
  apply readPubkey_eq_of_memEqRange hs
  intro x hx
  exact mem_writeU64_outside_span s addr x v ha (not_inSpan_of_spansDisjoint hd hx)

private theorem pin_u64
    (hv : SpanValid aData AdpOff.size)
    (percKey mktKey : Ptr) (fid0 perc0 mkt0 : Pubkey) (fl : UInt8)
    (hDP : spansDisjoint aData AdpOff.size percKey 32)
    (hDM : spansDisjoint aData AdpOff.size mktKey 32)
    (hNP : percKey.toNat + 32 ≤ 2 ^ 64) (hNM : mktKey.toNat + 32 ≤ 2 ^ 64)
    (s s' : SvmState)
    (inv : AdapterPin aData percKey mktKey fid0 perc0 mkt0 fl s)
    (off v : UInt64)
    (hfit : off.toNat + 8 ≤ AdpOff.size.toNat)
    (hdF : FieldSpan.disjoint ⟨AdpOff.feedId, 32⟩ ⟨off, 8⟩ = true)
    (h : storeU64 aData off v s = .ok () s') :
    AdapterPin aData percKey mktKey fid0 perc0 mkt0 fl s' := by
  have hs := (storeU64_ok_iff aData off v () s s').mp h
  have hFitF : AdpOff.feedId.toNat + 32 ≤ AdpOff.size.toNat := by decide
  have hNwW := (hv.field_noWrap (w := 8) hfit).2.1
  rw [hs]
  refine ⟨?_, ?_, ?_⟩
  · intro hnz
    have hkeep := readPubkey_writeU64_field_disj s aData AdpOff.feedId off v hdF
      (by
        have := hv.2
        omega) (by
        have := hv.2
        omega)
    rw [hkeep]
    exact inv.feedOk hnz
  · rw [src_keep_u64 s (aData + off) percKey v hNwW hNP
      (field_disj_src hv off 8 percKey hfit hDP)]
    exact inv.percOk
  · rw [src_keep_u64 s (aData + off) mktKey v hNwW hNM
      (field_disj_src hv off 8 mktKey hfit hDM)]
    exact inv.mktOk

private theorem pin_copy
    (hv : SpanValid aData AdpOff.size)
    (percKey mktKey src : Ptr) (fid0 perc0 mkt0 : Pubkey) (fl : UInt8)
    (hDP : spansDisjoint aData AdpOff.size percKey 32)
    (hDM : spansDisjoint aData AdpOff.size mktKey 32)
    (hNP : percKey.toNat + 32 ≤ 2 ^ 64) (hNM : mktKey.toNat + 32 ≤ 2 ^ 64)
    (s s' : SvmState)
    (inv : AdapterPin aData percKey mktKey fid0 perc0 mkt0 fl s)
    (off : UInt64)
    (hfit : off.toNat + 32 ≤ AdpOff.size.toNat)
    (hdF : FieldSpan.disjoint ⟨AdpOff.feedId, 32⟩ ⟨off, 32⟩ = true)
    (h : pubkeyCopy (aData + off) src s = .ok () s') :
    AdapterPin aData percKey mktKey fid0 perc0 mkt0 fl s' := by
  have hNwD := (hv.field_noWrap (w := 32) hfit).2.1
  have hFitF : AdpOff.feedId.toNat + 32 ≤ AdpOff.size.toNat := by decide
  have hNwF := (hv.field_noWrap (off := AdpOff.feedId) (w := 32) hFitF).2.1
  have hsd := FieldSpan.disjoint_sound (f1 := ⟨AdpOff.feedId, 32⟩) (f2 := ⟨off, 32⟩)
    (base := aData) hdF (by
      dsimp only
      have := hv.2
      omega) (by
      dsimp only
      have := hv.2
      omega)
  refine ⟨?_, ?_, ?_⟩
  · intro hnz
    have hkeep := pubkeyCopy_preserves (aData + off) src (aData + AdpOff.feedId) s s'
      hNwD hNwF (spansDisjoint_symm hsd) h
    rw [hkeep]
    exact inv.feedOk hnz
  · have hkeep := pubkeyCopy_preserves (aData + off) src percKey s s' hNwD hNP
      (field_disj_src hv off 32 percKey hfit hDP) h
    rw [hkeep]
    exact inv.percOk
  · have hkeep := pubkeyCopy_preserves (aData + off) src mktKey s s' hNwD hNM
      (field_disj_src hv off 32 mktKey hfit hDM) h
    rw [hkeep]
    exact inv.mktOk

private def initCommit
    (flags pdaBump feedType qFeedType : UInt8)
    (aData : Ptr) (percProg mkt feed : AccountView)
    (maxFeedAge maxConfBps fundBpsStep : UInt64) : SolanaM Unit := do
  storeU32 aData AdpOff.magic MAGIC_ADAPTER
  storeU8  aData AdpOff.pdaBump pdaBump
  storeU8  aData AdpOff.feedType feedType
  storeU8  aData AdpOff.quoteFeedType qFeedType
  storeU8  aData AdpOff.flags flags
  pubkeyCopy (aData + AdpOff.percProg)    (AccountView.keyPtr percProg)
  pubkeyCopy (aData + AdpOff.market)      (AccountView.keyPtr mkt)
  pubkeyCopy (aData + AdpOff.feedAccount) (AccountView.keyPtr feed)
  pubkeyCopy (aData + AdpOff.feedOwner)   (AccountView.ownerPtr feed)
  storeU64 aData AdpOff.maxFeedAge        maxFeedAge
  storeU64 aData AdpOff.maxConfBps        maxConfBps
  storeU64 aData AdpOff.fundingBpsPerStep fundBpsStep


private structure PinFrame
    (aData : Ptr) (percProg mkt : AccountView) (fidSrc : Ptr) : Prop where
  valid : SpanValid aData AdpOff.size
  disjP : spansDisjoint aData AdpOff.size (AccountView.keyPtr percProg) 32
  disjM : spansDisjoint aData AdpOff.size (AccountView.keyPtr mkt) 32
  disjF : spansDisjoint aData AdpOff.size fidSrc 32
  nowP : (AccountView.keyPtr percProg).toNat + 32 ≤ 2 ^ 64
  nowM : (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64
  nowF : fidSrc.toNat + 32 ≤ 2 ^ 64

private structure AdapterOut
    (aData : Ptr) (feedType : UInt8) (fid0 perc0 mkt0 : Pubkey) (st : SvmState) : Prop where
  magicOk : st.readU32 (aData + AdpOff.magic) = MAGIC_ADAPTER
  feedTyOk : st.readU8 (aData + AdpOff.feedType) = feedType
  percOk : readPubkey st (aData + AdpOff.percProg) = perc0
  mktOk : readPubkey st (aData + AdpOff.market) = mkt0
  pinOk : (st.readU8 (aData + AdpOff.flags) &&& FLAG_PIN_FID) ≠ 0 →
    readPubkey st (aData + AdpOff.feedId) = fid0

private theorem pin_base
    (aData percKey mktKey : Ptr) (fid0 perc0 mkt0 : Pubkey) (st : SvmState)
    (hp : readPubkey st percKey = perc0) (hm : readPubkey st mktKey = mkt0) :
    AdapterPin aData percKey mktKey fid0 perc0 mkt0 0 st where
  feedOk h := by
    have hz : ((0 : UInt8) &&& FLAG_PIN_FID) = 0 := by decide
    rw [hz] at h
    exact absurd rfl h
  percOk := hp
  mktOk := hm

private theorem pin_fid
    (hv : SpanValid aData AdpOff.size)
    (percKey mktKey src : Ptr) (fid0 perc0 mkt0 : Pubkey)
    (hDP : spansDisjoint aData AdpOff.size percKey 32)
    (hDM : spansDisjoint aData AdpOff.size mktKey 32)
    (hDS : spansDisjoint aData AdpOff.size src 32)
    (hNP : percKey.toNat + 32 ≤ 2 ^ 64) (hNM : mktKey.toNat + 32 ≤ 2 ^ 64)
    (hNS : src.toNat + 32 ≤ 2 ^ 64)
    (s s' : SvmState)
    (inv : AdapterPin aData percKey mktKey fid0 perc0 mkt0 0 s)
    (hFid : readPubkey s src = fid0)
    (h : pubkeyCopy (aData + AdpOff.feedId) src s = .ok () s') :
    AdapterPin aData percKey mktKey fid0 perc0 mkt0 (0 ||| FLAG_PIN_FID) s' := by
  have hfit : AdpOff.feedId.toNat + 32 ≤ AdpOff.size.toNat := by decide
  have hs := copy_iff hv AdpOff.feedId src s s' hfit hDS hNS h
  have hNw := (hv.field_noWrap (off := AdpOff.feedId) (w := 32) hfit).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro _
    rw [hs, readPubkey_writePubkey_same s (aData + AdpOff.feedId) (readPubkey s src) hNw]
    exact hFid
  · rw [pubkeyCopy_preserves (aData + AdpOff.feedId) src percKey s s' hNw hNP
      (field_disj_src hv AdpOff.feedId 32 percKey hfit hDP) h]
    exact inv.percOk
  · rw [pubkeyCopy_preserves (aData + AdpOff.feedId) src mktKey s s' hNw hNM
      (field_disj_src hv AdpOff.feedId 32 mktKey hfit hDM) h]
    exact inv.mktOk

private theorem commit_pins
    {aData fidSrc : Ptr} {percProg mkt : AccountView}
    (fr : PinFrame aData percProg mkt fidSrc)
    (fid0 perc0 mkt0 : Pubkey) (fl : UInt8) (feed : AccountView)
    (pdaBump feedType qFeedType : UInt8)
    (maxFeedAge maxConfBps fundBpsStep : UInt64)
    (s s' : SvmState)
    (inv : AdapterPin aData (AccountView.keyPtr percProg) (AccountView.keyPtr mkt)
      fid0 perc0 mkt0 fl s)
    (h : initCommit fl pdaBump feedType qFeedType aData percProg mkt feed
        maxFeedAge maxConfBps fundBpsStep s = .ok () s') :
    AdapterOut aData feedType fid0 perc0 mkt0 s' := by
  let hv := fr.valid
  have nw {off : Ptr} {width : Nat} (fit : off.toNat + width ≤ AdpOff.size.toNat) :=
    (hv.field_noWrap fit).2.1
  unfold initCommit at h
  obtain ⟨_, s1, hMagic, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hBump, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hType, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s4, hQuote, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5, hFlags, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s6, hPerc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s7, hMarket, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s8, hFeed, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s9, hOwner, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s10, hAge, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s11, hConf, hFunding⟩ := (bind_ok_iff ..).mp h
  have wMagic := StructMemWrites.storeU32 (nw (by decide)) hMagic
  have wBump := StructMemWrites.storeU8 hBump
  have wType := StructMemWrites.storeU8 hType
  have wQuote := StructMemWrites.storeU8 hQuote
  have wFlags := StructMemWrites.storeU8 hFlags
  have wPerc := StructMemWrites.pubkeyCopy (nw (by decide)) hPerc
  have wMarket := StructMemWrites.pubkeyCopy (nw (by decide)) hMarket
  have wFeed := StructMemWrites.pubkeyCopy (nw (by decide)) hFeed
  have wOwner := StructMemWrites.pubkeyCopy (nw (by decide)) hOwner
  have wAge := StructMemWrites.storeU64 (nw (by decide)) hAge
  have wConf := StructMemWrites.storeU64 (nw (by decide)) hConf
  have wFunding := StructMemWrites.storeU64 (nw (by decide)) hFunding
  have w7 := wFeed.union (wOwner.union (wAge.union (wConf.union wFunding)))
  have w6 := wMarket.union w7
  have w5 := wPerc.union w6
  have w3 := wQuote.union (wFlags.union w5)
  have w1 := wBump.union (wType.union w3)
  have w0 := wMagic.union w1
  have eMagic := (storeU32_ok_iff ..).mp hMagic
  have eType := (storeU8_ok_iff ..).mp hType
  have eFlags := (storeU8_ok_iff ..).mp hFlags
  have preserve {a b : SvmState} {off width : Ptr} {watch : Ptr}
      (fit : off.toNat + width.toNat ≤ AdpOff.size.toNat)
      (frame : memEqOutside b.mem a.mem (inSpan (aData + off) width))
      (disj : spansDisjoint aData AdpOff.size watch 32) (noWrap : watch.toNat + 32 ≤ 2 ^ 64) :
      readPubkey b watch = readPubkey a watch :=
    readPubkey_eq_of_memEqRange noWrap (fun x hx =>
      frame x (fun hw => not_inSpan_of_spansDisjoint disj hx (hv.inSpan_sub fit hw)))
  have beforeKeys {watch : Ptr}
      (disj : spansDisjoint aData AdpOff.size watch 32) (noWrap : watch.toNat + 32 ≤ 2 ^ 64) :
      readPubkey s5 watch = readPubkey s watch :=
    (preserve (by decide) (WritesWithin.storeU8 _ _ _ _ _ _ hFlags) disj noWrap).trans
      ((preserve (by decide) (WritesWithin.storeU8 _ _ _ _ _ _ hQuote) disj noWrap).trans
        ((preserve (by decide) (WritesWithin.storeU8 _ _ _ _ _ _ hType) disj noWrap).trans
          ((preserve (by decide) (WritesWithin.storeU8 _ _ _ _ _ _ hBump) disj noWrap).trans
            (preserve (by decide) (WritesWithin.storeU32 _ _ _ (nw (by decide)) _ _ _ hMagic) disj noWrap))))
  have pRead := (beforeKeys fr.disjP fr.nowP).trans inv.percOk
  have mRead := (preserve (by decide)
    (WritesWithin.pubkeyCopy _ _ (nw (by decide)) _ _ _ hPerc) fr.disjM fr.nowM).trans
    ((beforeKeys fr.disjM fr.nowM).trans inv.mktOk)
  have ePerc := copy_iff hv AdpOff.percProg _ _ _ (by decide) fr.disjP fr.nowP hPerc
  have eMarket := copy_iff hv AdpOff.market _ _ _ (by decide) fr.disjM fr.nowM hMarket
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [w1.readU32_of_disj hv (off := AdpOff.magic) (by decide)
      (by
        simp
        decide) (by
        simp
        decide), eMagic, readU32_writeU32_same]
  · rw [w3.readU8_of_disj hv (off := AdpOff.feedType) (by decide)
      (by
        simp
        decide) (by
        simp
        decide), eType, readU8_writeU8_same]
  · rw [w6.readPubkey_of_disj hv (off := AdpOff.percProg) (by decide)
      (by
        simp
        decide) (by
        simp
        decide), ePerc, readPubkey_writePubkey_same _ _ _ (nw (by decide))]
    exact pRead
  · rw [w7.readPubkey_of_disj hv (off := AdpOff.market) (by decide)
      (by
        simp
        decide) (by
        simp
        decide), eMarket, readPubkey_writePubkey_same _ _ _ (nw (by decide))]
    exact mRead
  · rw [w5.readU8_of_disj hv (off := AdpOff.flags) (by decide)
      (by
        simp
        decide) (by
        simp
        decide), eFlags, readU8_writeU8_same]
    rw [w0.readPubkey_of_disj hv (off := AdpOff.feedId) (by decide)
      (by
        simp
        decide) (by
        simp
        decide)]
    exact inv.feedOk

private theorem three_stores
    {aData fidSrc : Ptr} {percProg mkt : AccountView}
    (fr : PinFrame aData percProg mkt fidSrc)
    (fl : UInt8) (fid0 perc0 mkt0 : Pubkey)
    (feed : AccountView) (pdaBump feedType qFeedType : UInt8)
    (maxFeedAge maxConfBps fundBpsStep alphaBps maxDevBps initEwma : UInt64)
    (s s1 s2 s3 s' : SvmState)
    (inv : AdapterPin aData (AccountView.keyPtr percProg) (AccountView.keyPtr mkt)
      fid0 perc0 mkt0 fl s)
    (hA : storeU64 aData AdpOff.ewmaAlphaBps alphaBps s = .ok () s1)
    (hD : storeU64 aData AdpOff.ewmaMaxDevBps maxDevBps s1 = .ok () s2)
    (hP : storeU64 aData AdpOff.ewmaPrice initEwma s2 = .ok () s3)
    (hC : initCommit fl pdaBump feedType qFeedType aData percProg mkt feed
        maxFeedAge maxConfBps fundBpsStep s3 = .ok () s') :
    AdapterOut aData feedType fid0 perc0 mkt0 s' := by
  have invA := pin_u64 fr.valid (AccountView.keyPtr percProg) (AccountView.keyPtr mkt)
    fid0 perc0 mkt0 fl fr.disjP fr.disjM fr.nowP fr.nowM s s1 inv
    AdpOff.ewmaAlphaBps alphaBps (by decide) (by decide) hA
  have invD := pin_u64 fr.valid (AccountView.keyPtr percProg) (AccountView.keyPtr mkt)
    fid0 perc0 mkt0 fl fr.disjP fr.disjM fr.nowP fr.nowM s1 s2 invA
    AdpOff.ewmaMaxDevBps maxDevBps (by decide) (by decide) hD
  have invP := pin_u64 fr.valid (AccountView.keyPtr percProg) (AccountView.keyPtr mkt)
    fid0 perc0 mkt0 fl fr.disjP fr.disjM fr.nowP fr.nowM s2 s3 invD
    AdpOff.ewmaPrice initEwma (by decide) (by decide) hP
  exact commit_pins fr fid0 perc0 mkt0 fl feed pdaBump feedType qFeedType
    maxFeedAge maxConfBps fundBpsStep s3 s' invP hC

private def initFromEwma
    (flags0 : UInt8) (ix : LeanSVM.ByteSlice) (aData : Ptr)
    (percProg mkt feed : AccountView)
    (pdaBump feedType qFeedType : UInt8)
    (maxFeedAge maxConfBps fundBpsStep adpLen : UInt64) : SolanaM Unit := do
  let mut flags := flags0
  if ix.len >= 117 then
    let hybridAh  ← loadU8  ix.ptr 92
    let alphaBps  ← loadU64 ix.ptr 93
    let maxDevBps ← loadU64 ix.ptr 101
    let initEwma  ← loadU64 ix.ptr 109
    SolanaM.require (alphaBps <= BPS_DEN && maxDevBps <= BPS_DEN && initEwma <= MAX_PRICE) PErr.invalidParams
    SolanaM.require (alphaBps > 0 || hybridAh != 0) PErr.invalidParams
    if hybridAh != 0 then
      SolanaM.require (adpLen == AdpOff.hybridSize) Err.invalidAccountData
      flags := flags ||| FLAG_HYBRID_AH
    storeU64 aData AdpOff.ewmaAlphaBps  alphaBps
    storeU64 aData AdpOff.ewmaMaxDevBps maxDevBps
    storeU64 aData AdpOff.ewmaPrice     initEwma
  initCommit flags pdaBump feedType qFeedType aData percProg mkt feed maxFeedAge maxConfBps fundBpsStep

private def initFromQuote
    (flags0 : UInt8) (n : UInt64) (ix : LeanSVM.ByteSlice) (aData : Ptr)
    (percProg mkt feed : AccountView)
    (pdaBump feedType qFeedType : UInt8)
    (maxFeedAge maxConfBps fundBpsStep adpLen : UInt64) : SolanaM Unit := do
  let mut flags := flags0
  if n >= 6 then
    SolanaM.require (qFeedType <= FEED_SWITCHBOARD) OErr.badFeedFormat
    let qFeed ← AccountView.nextCursor feed
    SolanaM.require ((← rawLoadU8 qFeed) == ABI.nonDupMarker) PErr.aliasedAccounts
    pubkeyCopy (aData + AdpOff.quoteFeed)      (AccountView.keyPtr qFeed)
    pubkeyCopy (aData + AdpOff.quoteFeedOwner) (AccountView.ownerPtr qFeed)
    flags := flags ||| FLAG_HAS_QUOTE
    if ix.len >= 92 then
      let qf0 ← loadU64 ix.ptr 60
      let qf1 ← loadU64 ix.ptr 68
      let qf2 ← loadU64 ix.ptr 76
      let qf3 ← loadU64 ix.ptr 84
      if (qf0 ||| qf1 ||| qf2 ||| qf3) != 0 then
        pubkeyCopy (aData + AdpOff.quoteFeedId) (ix.ptr + 60)
        flags := flags ||| FLAG_PIN_QFID
  initFromEwma flags ix aData percProg mkt feed pdaBump feedType qFeedType
    maxFeedAge maxConfBps fundBpsStep adpLen

private def initTail
    (n : UInt64) (ix : LeanSVM.ByteSlice) (aData : Ptr)
    (percProg mkt feed : AccountView)
    (pdaBump feedType qFeedType : UInt8)
    (maxFeedAge maxConfBps fundBpsStep adpLen : UInt64) : SolanaM Unit := do
  let mut flags : UInt8 := 0
  if ix.len >= 60 then
    pubkeyCopy (aData + AdpOff.feedId) (ix.ptr + 28)
    flags := flags ||| FLAG_PIN_FID
  initFromQuote flags n ix aData percProg mkt feed pdaBump feedType qFeedType
    maxFeedAge maxConfBps fundBpsStep adpLen

private theorem initFromEwma_pins
    {aData : Ptr} {percProg mkt : AccountView} {ix : LeanSVM.ByteSlice}
    (fr : PinFrame aData percProg mkt (ix.ptr + 28))
    (flags0 : UInt8) (feed : AccountView)
    (pdaBump feedType qFeedType : UInt8)
    (maxFeedAge maxConfBps fundBpsStep adpLen : UInt64)
    (fid0 perc0 mkt0 : Pubkey) (s s' : SvmState)
    (inv : AdapterPin aData (AccountView.keyPtr percProg) (AccountView.keyPtr mkt)
      fid0 perc0 mkt0 flags0 s)
    (h : initFromEwma flags0 ix aData percProg mkt feed pdaBump feedType qFeedType
        maxFeedAge maxConfBps fundBpsStep adpLen s = .ok () s') :
    AdapterOut aData feedType fid0 perc0 mkt0 s' := by
  unfold initFromEwma at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_pureM_ok h
    obtain ⟨alphaBps, _, h⟩ := bind_pureM_ok h
    obtain ⟨maxDevBps, _, h⟩ := bind_pureM_ok h
    obtain ⟨initEwmaP, _, h⟩ := bind_pureM_ok h
    iterate 2 obtain ⟨_, h⟩ := bind_require_ok h
    have finish {flags : UInt8}
        (pins : AdapterPin aData percProg.keyPtr mkt.keyPtr fid0 perc0 mkt0 flags s)
        (run : (do
          storeU64 aData AdpOff.ewmaAlphaBps alphaBps
          storeU64 aData AdpOff.ewmaMaxDevBps maxDevBps
          storeU64 aData AdpOff.ewmaPrice initEwmaP
          initCommit flags pdaBump feedType qFeedType aData percProg mkt feed
            maxFeedAge maxConfBps fundBpsStep) s = .ok () s') :
        AdapterOut aData feedType fid0 perc0 mkt0 s' := by
      obtain ⟨_, s1, hA, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, s2, hD, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, s3, hP, run⟩ := (bind_ok_iff ..).mp run
      exact three_stores fr flags fid0 perc0 mkt0 feed pdaBump feedType qFeedType
        maxFeedAge maxConfBps fundBpsStep alphaBps maxDevBps initEwmaP s s1 s2 s3 s' pins hA hD hP run
    split at h
    · obtain ⟨_, h⟩ := bind_require_ok h
      exact finish (pin_mask inv mask_hyb) h
    · exact finish inv h
  · exact commit_pins fr fid0 perc0 mkt0 flags0 feed pdaBump feedType qFeedType
      maxFeedAge maxConfBps fundBpsStep s s' inv h

private theorem initFromQuote_pins
    {aData : Ptr} {percProg mkt : AccountView} {ix : LeanSVM.ByteSlice}
    (fr : PinFrame aData percProg mkt (ix.ptr + 28))
    (flags0 : UInt8) (n : UInt64) (feed : AccountView)
    (pdaBump feedType qFeedType : UInt8)
    (maxFeedAge maxConfBps fundBpsStep adpLen : UInt64)
    (fid0 perc0 mkt0 : Pubkey) (s s' : SvmState)
    (inv : AdapterPin aData (AccountView.keyPtr percProg) (AccountView.keyPtr mkt)
      fid0 perc0 mkt0 flags0 s)
    (h : initFromQuote flags0 n ix aData percProg mkt feed pdaBump feedType qFeedType
        maxFeedAge maxConfBps fundBpsStep adpLen s = .ok () s') :
    AdapterOut aData feedType fid0 perc0 mkt0 s' := by
  unfold initFromQuote at h
  dsimp only at h
  split at h
  · rcases bind_require_ok h with ⟨_, h⟩
    rcases bind_pureM_ok h with ⟨qFeed, _, h⟩
    rcases bind_pureM_ok h with ⟨_, _, h⟩
    rcases bind_require_ok h with ⟨_, h⟩
    rw [bind_ok_iff] at h
    rcases h with ⟨_, sA, hQ, h⟩
    have invA := pin_copy fr.valid (AccountView.keyPtr percProg) (AccountView.keyPtr mkt)
      (AccountView.keyPtr qFeed) fid0 perc0 mkt0 flags0 fr.disjP fr.disjM fr.nowP fr.nowM
      s sA inv AdpOff.quoteFeed (by decide) (by decide) hQ
    rw [bind_ok_iff] at h
    rcases h with ⟨_, sB, hO, h⟩
    have invB := pin_copy fr.valid (AccountView.keyPtr percProg) (AccountView.keyPtr mkt)
      (AccountView.ownerPtr qFeed) fid0 perc0 mkt0 flags0 fr.disjP fr.disjM fr.nowP fr.nowM
      sA sB invA AdpOff.quoteFeedOwner (by decide) (by decide) hO
    have invH := pin_mask invB mask_has
    split at h
    · rcases bind_pureM_ok h with ⟨_, _, h⟩
      rcases bind_pureM_ok h with ⟨_, _, h⟩
      rcases bind_pureM_ok h with ⟨_, _, h⟩
      rcases bind_pureM_ok h with ⟨_, _, h⟩
      split at h
      · rw [bind_ok_iff] at h
        rcases h with ⟨_, sC, hI, h⟩
        have invC := pin_copy fr.valid (AccountView.keyPtr percProg) (AccountView.keyPtr mkt)
          (ix.ptr + 60) fid0 perc0 mkt0 (flags0 ||| FLAG_HAS_QUOTE) fr.disjP fr.disjM
          fr.nowP fr.nowM sB sC invH AdpOff.quoteFeedId (by decide) (by decide) hI
        have hE : initFromEwma ((flags0 ||| FLAG_HAS_QUOTE) ||| FLAG_PIN_QFID) ix aData
            percProg mkt feed pdaBump feedType qFeedType maxFeedAge maxConfBps fundBpsStep
            adpLen sC = .ok () s' := by
              unfold initFromEwma
              dsimp only
              exact h
        exact initFromEwma_pins fr ((flags0 ||| FLAG_HAS_QUOTE) ||| FLAG_PIN_QFID) feed
          pdaBump feedType qFeedType maxFeedAge maxConfBps fundBpsStep adpLen fid0 perc0 mkt0
          sC s' (pin_mask invC mask_qfid) hE
      · have hE : initFromEwma (flags0 ||| FLAG_HAS_QUOTE) ix aData percProg mkt feed
            pdaBump feedType qFeedType maxFeedAge maxConfBps fundBpsStep adpLen sB = .ok () s' := by
          unfold initFromEwma
          dsimp only
          exact h
        exact initFromEwma_pins fr (flags0 ||| FLAG_HAS_QUOTE) feed pdaBump feedType qFeedType
          maxFeedAge maxConfBps fundBpsStep adpLen fid0 perc0 mkt0 sB s' invH hE
    · have hE : initFromEwma (flags0 ||| FLAG_HAS_QUOTE) ix aData percProg mkt feed
          pdaBump feedType qFeedType maxFeedAge maxConfBps fundBpsStep adpLen sB = .ok () s' := by
        unfold initFromEwma
        dsimp only
        exact h
      exact initFromEwma_pins fr (flags0 ||| FLAG_HAS_QUOTE) feed pdaBump feedType qFeedType
        maxFeedAge maxConfBps fundBpsStep adpLen fid0 perc0 mkt0 sB s' invH hE
  · have hE : initFromEwma flags0 ix aData percProg mkt feed pdaBump feedType qFeedType
        maxFeedAge maxConfBps fundBpsStep adpLen s = .ok () s' := by
      unfold initFromEwma
      dsimp only
      exact h
    exact initFromEwma_pins fr flags0 feed pdaBump feedType qFeedType
      maxFeedAge maxConfBps fundBpsStep adpLen fid0 perc0 mkt0 s s' inv hE

private theorem initTail_pins
    {aData : Ptr} {percProg mkt : AccountView} {ix : LeanSVM.ByteSlice}
    (fr : PinFrame aData percProg mkt (ix.ptr + 28))
    (n : UInt64) (feed : AccountView)
    (pdaBump feedType qFeedType : UInt8)
    (maxFeedAge maxConfBps fundBpsStep adpLen : UInt64)
    (s s' : SvmState)
    (h : initTail n ix aData percProg mkt feed pdaBump feedType qFeedType
        maxFeedAge maxConfBps fundBpsStep adpLen s = .ok () s') :
    AdapterOut aData feedType (readPubkey s (ix.ptr + 28))
      (readPubkey s (AccountView.keyPtr percProg)) (readPubkey s (AccountView.keyPtr mkt)) s' := by
  let pKey := AccountView.keyPtr percProg
  let mKey := AccountView.keyPtr mkt
  let fSrc := ix.ptr + 28
  have inv0 := pin_base aData pKey mKey (readPubkey s fSrc) (readPubkey s pKey)
    (readPubkey s mKey) s rfl rfl
  unfold initTail at h
  conv at h => whnf
  split at h
  · rw [bind_ok_iff] at h
    rcases h with ⟨_, s1, hC, h⟩
    have inv1 := pin_fid fr.valid pKey mKey fSrc (readPubkey s fSrc) (readPubkey s pKey)
      (readPubkey s mKey) fr.disjP fr.disjM fr.disjF fr.nowP fr.nowM fr.nowF
      s s1 inv0 rfl hC
    have hQ : initFromQuote (0 ||| FLAG_PIN_FID) n ix aData percProg mkt feed
        pdaBump feedType qFeedType maxFeedAge maxConfBps fundBpsStep adpLen s1 = .ok () s' := by
      unfold initFromQuote
      exact h
    exact initFromQuote_pins fr (0 ||| FLAG_PIN_FID) n feed pdaBump feedType qFeedType
      maxFeedAge maxConfBps fundBpsStep adpLen (readPubkey s fSrc) (readPubkey s pKey)
      (readPubkey s mKey) s1 s' inv1 hQ
  · have hQ : initFromQuote 0 n ix aData percProg mkt feed pdaBump feedType qFeedType
        maxFeedAge maxConfBps fundBpsStep adpLen s = .ok () s' := by
      unfold initFromQuote
      exact h
    exact initFromQuote_pins fr 0 n feed pdaBump feedType qFeedType
      maxFeedAge maxConfBps fundBpsStep adpLen (readPubkey s fSrc) (readPubkey s pKey)
      (readPubkey s mKey) s s' inv0 hQ

/-- Successful `handleInitAdapter` pins magic, feed type, the percolator program, the market,
    and — when `FLAG_PIN_FID` is set — the feed id copied from the instruction. -/
theorem oracleAdapter_init_pins_feed_and_market
    (input : Ptr) (s s' : SvmState)
    (h : handleInitAdapter input s = .ok () s') :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (admin perc mkt : AccountView) (aData : Ptr) (feedType : UInt8),
      Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧
      AccountView.nextCursor adp s = .ok admin s ∧
      AccountView.nextCursor admin s = .ok perc s ∧
      AccountView.nextCursor perc s = .ok mkt s ∧
      aData = AccountView.dataPtr adp ∧
      feedType = s.readU8 (ix.ptr + 2) ∧
      (SpanValid aData AdpOff.hybridSize →
        spansDisjoint aData AdpOff.hybridSize (AccountView.keyPtr perc) 32 →
        spansDisjoint aData AdpOff.hybridSize (AccountView.keyPtr mkt) 32 →
        spansDisjoint aData AdpOff.hybridSize (ix.ptr + 28) 32 →
        (AccountView.keyPtr perc).toNat + 32 ≤ 2 ^ 64 →
        (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64 →
        (ix.ptr + 28).toNat + 32 ≤ 2 ^ 64 →
        s'.readU32 (aData + AdpOff.magic) = MAGIC_ADAPTER ∧
        s'.readU8 (aData + AdpOff.feedType) = feedType ∧
        readPubkey s' (aData + AdpOff.percProg) = readPubkey s (AccountView.keyPtr perc) ∧
        readPubkey s' (aData + AdpOff.market) = readPubkey s (AccountView.keyPtr mkt) ∧
        ((s'.readU8 (aData + AdpOff.flags) &&& FLAG_PIN_FID) ≠ 0 →
          readPubkey s' (aData + AdpOff.feedId) = readPubkey s (ix.ptr + 28))) := by
  unfold handleInitAdapter at h
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := bind_pureM_ok h
  dsimp only at h
  svm_peel h
  svm_peel h
  obtain ⟨admin, hAdmin, h⟩ := bind_pureM_ok h
  obtain ⟨percProg, hPerc, h⟩ := bind_pureM_ok h
  obtain ⟨mkt, hMkt, h⟩ := bind_pureM_ok h
  obtain ⟨feed, _, h⟩ := bind_pureM_ok h
  svm_peel_ext_all h
  have hSz : validAdapterSize (s.readU64 (adp + ABI.accDataLenOffset)) = true := by assumption
  let aData := AccountView.dataPtr adp
  have hRun : (LeanSVM.CPI.zeroWords aData 0 (s.readU64 (adp + ABI.accDataLenOffset) >>> 3) >>= fun _ =>
      initTail n ix aData percProg mkt feed (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2))
        (s.readU8 (ix.ptr + 3)) (s.readU64 (ix.ptr + 4)) (s.readU64 (ix.ptr + 12))
        (s.readU64 (ix.ptr + 20)) (s.readU64 (adp + ABI.accDataLenOffset))) s = .ok () s' := by
    by_cases hPy : (decide (ix.len ≥ 60) && s.readU8 (ix.ptr + 2) == FEED_PYTH_V2) = true
    · simp only [hPy, ↓reduceIte] at h
      svm_peel_ext_all h
      unfold initTail initFromQuote initFromEwma initCommit
      exact h
    · simp only [hPy, Bool.false_eq_true, ↓reduceIte] at h
      unfold initTail initFromQuote initFromEwma initCommit
      exact h
  rw [bind_ok_iff] at hRun
  obtain ⟨_, sz, hZ, hT⟩ := hRun
  refine ⟨n, adp, ix, progId, admin, percProg, mkt, aData, s.readU8 (ix.ptr + 2),
    hParse, hAdmin, hPerc, hMkt, rfl, rfl, ?_⟩
  intro hvH hDPH hDMH hDFH hNP hNM hNF
  have h312 : AdpOff.size.toNat = 312 := rfl
  have h328 : AdpOff.hybridSize.toNat = 328 := rfl
  have hv : SpanValid aData AdpOff.size := by
    refine ⟨hvH.1, ?_⟩
    rw [h312]
    have hlt := hvH.2
    rw [h328] at hlt
    omega
  have hDP : spansDisjoint aData AdpOff.size (AccountView.keyPtr percProg) 32 := by
    rcases hDPH with h | h
    · left
      rw [h312]
      rw [h328] at h
      omega
    · right
      exact h
  have hDM : spansDisjoint aData AdpOff.size (AccountView.keyPtr mkt) 32 := by
    rcases hDMH with h | h
    · left
      rw [h312]
      rw [h328] at h
      omega
    · right
      exact h
  have hDF : spansDisjoint aData AdpOff.size (ix.ptr + 28) 32 := by
    rcases hDFH with h | h
    · left
      rw [h312]
      rw [h328] at h
      omega
    · right
      exact h
  let fr : PinFrame aData percProg mkt (ix.ptr + 28) :=
    { valid := hv, disjP := hDP, disjM := hDM, disjF := hDF,
      nowP := hNP, nowM := hNM, nowF := hNF }
  have hWords := adapterWords_le _ hSz
  have hP0 := zero_keeps_src aData (AccountView.keyPtr percProg) (s.readU64
    (adp + ABI.accDataLenOffset) >>> 3) s sz hvH hDPH hNP hWords hZ
  have hM0 := zero_keeps_src aData (AccountView.keyPtr mkt) (s.readU64 (adp + ABI.accDataLenOffset) >>> 3) s sz hvH
    hDMH hNM hWords hZ
  have hF0 := zero_keeps_src aData (ix.ptr + 28) (s.readU64 (adp + ABI.accDataLenOffset) >>> 3) s sz hvH hDFH hNF
    hWords hZ
  have out := initTail_pins fr n feed _ _ _ _ _ _ _ sz s' hT
  refine ⟨out.magicOk, out.feedTyOk, ?_, ?_, ?_⟩
  · rw [← hP0]
    exact out.percOk
  · rw [← hM0]
    exact out.mktOk
  · intro hnz
    rw [← hF0]
    exact out.pinOk hnz

/-- **Issue #42 item 5e (`OErr.badFeedId`):** Successful `handleInitAdapter` on a 60B+ Pyth V2
    instruction (`ix.len ≥ 60 ∧ feedType = FEED_PYTH_V2`) requires a nonzero 32-byte `feedId`
    (`fid0 ||| fid1 ||| fid2 ||| fid3 ≠ 0`)
    a zero Pyth V2 feed ID is always rejected. -/
theorem oracleAdapter_init_pythV2_rejects_zero_feedId
    (input : Ptr) (s s' : SvmState)
    (h : handleInitAdapter input s = .ok () s') :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧
      (ix.len ≥ 60 → s.readU8 (ix.ptr + 2) = FEED_PYTH_V2 →
        (s.readU64 (ix.ptr + 28) ||| s.readU64 (ix.ptr + 36) |||
         s.readU64 (ix.ptr + 44) ||| s.readU64 (ix.ptr + 52)) ≠ 0) := by
  unfold handleInitAdapter at h
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := bind_pureM_ok h
  dsimp only at h
  svm_peel h
  svm_peel h
  obtain ⟨admin, _, h⟩ := bind_pureM_ok h
  obtain ⟨percProg, _, h⟩ := bind_pureM_ok h
  obtain ⟨mkt, _, h⟩ := bind_pureM_ok h
  obtain ⟨feed, _, h⟩ := bind_pureM_ok h
  svm_peel_ext_all h
  refine ⟨n, adp, ix, progId, hParse, fun hLen hPyth => ?_⟩
  have hCond : (decide (ix.len ≥ 60) && s.readU8 (ix.ptr + 2) == FEED_PYTH_V2) = true := by
    simp [hLen, hPyth]
  simp only [hCond, ↓reduceIte] at h
  svm_peel_ext_all h
  assumption

/-- **F3:** a successful `handleInitAdapter` has `1 ≤ maxFeedAge ≤ MAX_ORACLE_STALENESS` (9000). -/
theorem oracleAdapter_init_maxFeedAge_capped (input : Ptr) (s s' : SvmState)
    (h : handleInitAdapter input s = .ok () s') :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧
      1 ≤ s.readU64 (ix.ptr + 4) ∧ s.readU64 (ix.ptr + 4) ≤ MAX_ORACLE_STALENESS := by
  unfold handleInitAdapter at h
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := bind_pureM_ok h
  dsimp only at h
  svm_peel h
  svm_peel h
  obtain ⟨admin, _, h⟩ := bind_pureM_ok h
  obtain ⟨percProg, _, h⟩ := bind_pureM_ok h
  obtain ⟨mkt, _, h⟩ := bind_pureM_ok h
  obtain ⟨feed, _, h⟩ := bind_pureM_ok h
  svm_peel_ext_all h
  refine ⟨n, adp, ix, progId, hParse, ?_⟩
  exact hg.1.1

#print axioms oracleAdapter_init_maxFeedAge_capped

end Percolator.Verify.TypedOracleAdapterSpecs

