import Percolator.Core.SimpleOps
import Percolator.Core.TradeAndLiqOps
import LeanSVM.Verify.Specs
import LeanSVM.Verify.Pure
import LeanSVM.Verify.LoopFrame
import LeanSVM.Verify.Layout
import LeanSVM.Verify.Hygiene
import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedTradeWire3

/-!
# Typed Core exact rules (F-08 / F-09 / F-11 / F-12)

Direct specifications of the compiled `Percolator.Core` handlers. Every theorem is stated on the compiled
`SolanaM` code (`... = .ok () s'`), with intermediate states named by their execution equations (the audit
`Hygiene.auditNamespace` at the end of the file checks that no existential witness is unconstrained).

* **F-11** `compiled_applySidePay_unreduced_roundtrip` (+ `_short`), `compiled_applySidePay_reduced_bound`
  (+ `_short`), on the exact `applySidePay_long_exact` / `applySidePay_short_exact`.
* **F-09** `handleCreateMarket_birth_rules` (`BirthRules`), `handleUpdateOracle_funding_and_snap`
  (`OracleRules`, `KUpdate`).
* **F-08** `handleLiquidate_trigger_and_exact_fee` (`LiqHead`, `LiqExtras`, `liqFeeExact`),
  `handleLiquidate_rejects_healthy_victim`, `op12_anti_selective_sibling_fresh`,
  `handleLiquidate_active_preserves_adl_min_or_winddown` (issue #46: mode-0 tail either winds down closing only the
  liquidated leg, or keeps the `ADL_MIN` healthy-leg invariant; see its docstring for the exact scope).
* **F-12** `handleTradeWithMatcher_binds_limit_and_buy` (`MatcherLoopStep`, `MatcherLegFacts`),
  `handleTrade_arg_wiring` (argument wiring), `handleTrade_open_arm_spread_band`
  (`Mode0Spread`, end-to-end for the open arm), `tradeCore_mode0_spread_band`, and the exact kernels
  `applyExecSpread_clamp_band` and `computeMarginReq_exact`.

## Added premises (validity of the environment, not of the handler)

`StackRoom s 2048` / stack bounds on the entry state; `hPF` / `hQF` (`PFrame` / `QuadFrame`: the account data
spans are valid and disjoint) quantified over the handler's own `unpack` result;
`SpanValid mkt.data Market.size` (create-market / oracle) and `SpanValid ix.ptr ix.len` (oracle: the instruction
data lies above the stack, needed because the instruction bytes are read after the clock call).

## Deviations from the requested wording (the compiled code does not enforce the stronger claims)

* Oracle (b): funding is forced to zero only when `fundingCfg = 0` or the market is *empty*
  (`oiLong = oiShort = rawBasisLong = rawBasisShort = 0`). One-sided zero OI does **not** zero funding.
  The combined cap `diff + fundE6 ≤ maxAllowed` holds on every non-empty market; `markPrice = newPrice`
  holds on every success.
* Op 12: health/fee inputs are read at the compiled post-settle state `sSettle`; the fee is charged only
  when `liqFee > 0`. `handleLiquidate_rejects_healthy_victim` takes the deterministic prefix `LiqSettled`
  (clock, market id, leg lookup, side, settle) as hypotheses and concludes `.err`. Sibling freshness proves
  `lastRefreshSlot = curSlot` relative to the pre-execution state `s` (carried back through the stack-only
  prefix, the settle `Wall` footprint and the stack-only setup); `entryK`, `cachedMm`, `postOracle` (and the
  bankrupt branch) are **not** re-exported per leg: they are the compiled `checkAllLegsFreshLoop` run recorded
  in `LiqHead` (equation at `sD4`).
* Op 23: the traded quantity is the matcher's `fillQty` (`0 < fillQty ≤ maxQty`, `maxQty` an instruction
  byte); the limit binds only if `limitPrice ≠ 0`; mode 1 with `limitPrice ≠ 0` sets `allowWideClose = 1`
  (no spread clamp). Per-leg facts are stated at the loop's visit state (`MatcherLoopStep`, proved for every
  visit state); leg 0 is shown to run (`settlePre.readU64 (ctxBuf+24) = k ≥ 1`). The state `afterCpi` is
  pinned only through `validateMatcherHeader` (the matcher CPI is opaque). The spread *band* of Op 23 is not
  exported (it is a property of `tradeCore`, see below).
* Op 11: `allowWideClose = 1` always, so mode 1 is unclamped; `execPrice = 0` (short instruction) means no
  spread. `handleTrade_arg_wiring` proves the argument wiring only (it states no band and no fee);
  the band through `tradeCore` is proved for the open arm (`mode = 0`) only
  (`handleTrade_open_arm_spread_band`, relative to the market at the `applyExecSpread` call state). The arms
  `mode = 1/2/3/4` and the end-to-end trade fee are not exported: only the kernels
  `applyExecSpread_clamp_band` / `computeMarginReq_exact` are.

Notes: the file imports only `Percolator.Core.*`, `LeanSVM.*` and `Percolator.Verify.Typed*`; those `Typed*`
modules themselves import legacy modules transitively. The `set_option hygiene false` blocks only declare
local proof macros.
-/

open Lean Meta Elab Tactic
open LeanSVM LeanSVM.Verify LeanSVM.Math
open Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts

namespace Percolator.Verify.TypedCoreExactRules

/-! ## Section F-11: exact `applySidePay` -/

/-- Exact winner credit in k-units for `deltaK`: `⌊oiW·deltaK / rW⌋` unless `rW = 0 ∨ rW ≤ oiW`. -/
def gainK (oiW rW dK : Nat) : Nat := if rW = 0 ∨ rW ≤ oiW then dK else oiW * dK / rW

/-- Exact loser debit in k-units for `deltaK`: `⌈oiL·deltaK / rL⌉` unless `rL = 0`. -/
def lossK (oiL rL dK : Nat) : Nat := if rL = 0 then dK else (oiL * dK + rL - 1) / rL

private theorem scratch_keep (mData : Ptr) (s s' : SvmState)
    (hv : SpanValid mData Market.size)
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSp : s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8)
    (hMem : ∀ x : UInt64, x < s.stackSp - 8 ∨ s.stackSp ≤ x → s'.mem x = s.mem x) :
    Market.read s' mData = Market.read s mData ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + 8 := by
  have hRead : Market.read s' mData = Market.read s mData := by
    refine (Market.read_eq_of_mem_agree hv ?_).symm
    intro x hx
    have hxHi : s.stackSp ≤ x := by
      apply UInt64.le_iff_toNat_le.mpr
      have hbase : STACK_MEM_HI.toNat ≤ x.toNat := by
        have := hv.1
        unfold inSpan at hx
        omega
      omega
    exact hMem x (Or.inr hxHi)
  refine ⟨hRead, ?_, ?_⟩
  · rcases hSp with hEq | hEq
    · rw [hEq]; exact hHi
    · rw [hEq]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hU : (8 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr hLo
      have hsub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
        rw [UInt64.toNat_sub_of_le _ _ hU, h8]
      omega
  · rcases hSp with hEq | hEq
    · rw [hEq]; omega
    · rw [hEq]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hU : (8 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr hLo
      have hsub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
        rw [UInt64.toNat_sub_of_le _ _ hU, h8]
      omega

private theorem mul_keep (mData a b d q : UInt64) (s s' : SvmState)
    (hv : SpanValid mData Market.size)
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : mulDiv64 a b d s = .ok q s') :
    Market.read s' mData = Market.read s mData ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧
    q.toNat = (a.toNat * b.toNat) / d.toNat := by
  rcases mulDiv64_ok_spec a b d q s s' hLo h with ⟨_, hq, hSp, hMem⟩
  have ⟨hR, hHi', hBk⟩ := scratch_keep mData s s' hv hLo hHi hSp hMem
  exact ⟨hR, hHi', hBk, hq⟩

private theorem ceil_keep (mData a b d q : UInt64) (s s' : SvmState)
    (hv : SpanValid mData Market.size)
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : mulDiv64Ceil a b d s = .ok q s') :
    Market.read s' mData = Market.read s mData ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧
    q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
  rcases mulDiv64Ceil_ok_spec a b d q s s' hLo h with ⟨_, hq, hSp, hMem⟩
  have ⟨hR, hHi', hBk⟩ := scratch_keep mData s s' hv hLo hHi hSp hMem
  exact ⟨hR, hHi', hBk, hq⟩

private theorem gain_keep (mData oiW rW dk gain : UInt64) (s s' : SvmState)
    (hv : SpanValid mData Market.size)
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : winnerGainK oiW rW dk s = .ok gain s') :
    Market.read s' mData = Market.read s mData ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧
    gain.toNat = gainK oiW.toNat rW.toNat dk.toNat := by
  unfold winnerGainK at h
  by_cases hc : (rW == 0 || oiW >= rW) = true
  · simp only [hc, ↓reduceIte] at h
    rcases (pure_ok_iff dk gain s s').mp h with ⟨hg, hs⟩
    cases hs
    refine ⟨rfl, hHi, by omega, ?_⟩
    have hc' : rW.toNat = 0 ∨ rW.toNat ≤ oiW.toNat := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with hc | hc
      · left; rw [hc]; rfl
      · right; exact UInt64.le_iff_toNat_le.mp hc
    unfold gainK; rw [ite_eq_left hc', hg]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have ⟨hR, hHi', hBk, hq⟩ := mul_keep mData oiW dk rW gain s s' hv hLo hHi h
    refine ⟨hR, hHi', hBk, ?_⟩
    have hc' : ¬ (rW.toNat = 0 ∨ rW.toNat ≤ oiW.toNat) := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc ⊢
      refine ⟨fun h0 => hc.1 (UInt64.toNat_inj.mp (by rw [h0]; rfl)), fun hle => hc.2 ?_⟩
      exact UInt64.le_iff_toNat_le.mpr hle
    unfold gainK; rw [ite_eq_right hc', hq]


/-- Exact effect of `applySidePay mData true delta` (winner = long). -/
theorem applySidePay_long_exact (mData delta : UInt64) (s s' : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 24 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
    (h : applySidePay mData true delta s = .ok () s') :
    let pre := Market.read s mData
    let post := Market.read s' mData
    let dK := delta.toNat * K_SCALE.toNat
    dK < 2 ^ 64 ∧
    post.kLong.toNat = pre.kLong.toNat + gainK pre.oiLong.toNat pre.rawBasisLong.toNat dK ∧
    pre.kLong.toNat + gainK pre.oiLong.toNat pre.rawBasisLong.toNat dK < 2 ^ 64 ∧
    post.kShort.toNat = pre.kShort.toNat - lossK pre.oiShort.toNat pre.rawBasisShort.toNat dK ∧
    lossK pre.oiShort.toNat pre.rawBasisShort.toNat dK ≤ pre.kShort.toNat ∧
    { post with kLong := pre.kLong, kShort := pre.kShort } = pre ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 16 := by
  unfold applySidePay at h
  have hne : (delta == 0) = false := by simpa [beq_eq_false_iff_ne] using hZ
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Market.get_oiLong, Market.get_rawBasisLong,
    Market.get_oiShort, Market.get_rawBasisShort, Market.add_kLong, Market.sub_kShort] at h
  rcases bind_pureM_ok (PureM.loadU64 mData Market.oiLongOff) h with ⟨oiW, hOiW, h⟩
  rcases bind_pureM_ok (PureM.loadU64 mData Market.rawBasisLongOff) h with ⟨rW, hRW, h⟩
  rcases bind_pureM_ok (PureM.loadU64 mData Market.oiShortOff) h with ⟨oi, hOi, h⟩
  rcases bind_pureM_ok (PureM.loadU64 mData Market.rawBasisShortOff) h with ⟨rL, hRL, h⟩
  rcases bind_pureM_ok (PureM.checkedMul64 delta K_SCALE) h with ⟨dk, hDk, h⟩
  have hDkv := (checkedMul64_ok_iff delta K_SCALE dk s s).mp hDk
  have hoiW : oiW = (Market.read s mData).oiLong := by
    simpa [Market.read] using ((loadU64_ok_iff mData Market.oiLongOff oiW s s).mp hOiW).1
  have hrW : rW = (Market.read s mData).rawBasisLong := by
    simpa [Market.read] using ((loadU64_ok_iff mData Market.rawBasisLongOff rW s s).mp hRW).1
  have hoi : oi = (Market.read s mData).oiShort := by
    simpa [Market.read] using ((loadU64_ok_iff mData Market.oiShortOff oi s s).mp hOi).1
  have hrL : rL = (Market.read s mData).rawBasisShort := by
    simpa [Market.read] using ((loadU64_ok_iff mData Market.rawBasisShortOff rL s s).mp hRL).1
  rw [bind_ok_iff] at h
  rcases h with ⟨gain, s1, hGain, h⟩
  have ⟨hR1, hHi1, hBack1, hGv⟩ := gain_keep mData oiW rW dk gain s s1 hv (by omega) hHi hGain
  rw [bind_ok_iff] at h
  rcases h with ⟨_, s2, hAdd, h⟩
  have hAddR := Market.read_after_add_kLong mData gain _ s1 s2 hv hAdd
  have hSp2 : s2.stackSp = s1.stackSp := by
    rcases (addU64AtErr_ok_iff mData Market.kLongOff gain _ _ s1 s2).mp hAdd with ⟨_, _, _, hs⟩
    rw [hs]; rfl
  have hHi2 : s2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSp2]; exact hHi1
  have hLo2 : 16 ≤ s2.stackSp.toNat := by rw [hSp2]; omega
  have hdkN : dk.toNat = delta.toNat * K_SCALE.toNat := hDkv.2.2.1
  have hdkLt : delta.toNat * K_SCALE.toNat < 2 ^ 64 := hDkv.1
  by_cases hr0 : rL = 0
  · have hrb : (rL == 0) = true := beq_iff_eq.mpr hr0
    simp only [hrb, ↓reduceIte] at h
    rw [bind_ok_iff] at h
    rcases h with ⟨loss, s3, hPu, h⟩
    rcases (pure_ok_iff dk loss s2 s3).mp hPu with ⟨hloss, hs3⟩
    rw [hloss, hs3] at h
    rw [bind_ok_iff] at h
    rcases h with ⟨_, s4, hSub, hRet⟩
    rcases (pure_ok_iff () () s4 s').mp hRet with ⟨_, hs4⟩
    cases hs4
    have hSubR := Market.read_after_sub_kShort mData dk _ _ s2 s' hv
      (by simpa [Market.sub_kShort] using hSub)
    have hLoss : lossK (Market.read s mData).oiShort.toNat (Market.read s mData).rawBasisShort.toNat
        (delta.toNat * K_SCALE.toNat) = dk.toNat := by
      unfold lossK
      have : (Market.read s mData).rawBasisShort.toNat = 0 := by rw [← hrL, hr0]; rfl
      rw [ite_eq_left this, hdkN]
    have hA2 : Market.read s2 mData = { Market.read s mData with kLong := (Market.read s mData).kLong + gain } := by
      rw [hAddR.1, hR1]
    obtain ⟨hSubEq, hSubRr, hSubN0, hSubLe, _⟩ := hSubR
    obtain ⟨_, hAddRr, hAddN0, hAddLt, _⟩ := hAddR
    rw [hR1] at hAddN0 hAddLt hAddRr
    have hAddN := (congrArg UInt64.toNat hAddRr).symm.trans hAddN0
    have hSp' : s'.stackSp = s2.stackSp := by
      rcases (subU64At_ok_iff mData Market.kShortOff dk _ _ s2 s').mp
        (by simpa [Market.sub_kShort] using hSub) with ⟨_, _, _, hsW⟩
      rw [hsW]; rfl
    have hSpN : s'.stackSp.toNat = s2.stackSp.toNat := congrArg UInt64.toNat hSp'
    have h12 : s2.stackSp.toNat = s1.stackSp.toNat := congrArg UInt64.toNat hSp2
    have hkS : (Market.read s2 mData).kShort = (Market.read s mData).kShort := by rw [hA2]
    have hG' : gain.toNat = gainK (Market.read s mData).oiLong.toNat (Market.read s mData).rawBasisLong.toNat
        (delta.toNat * K_SCALE.toNat) := by rw [hGv, hoiW, hrW, hdkN]
    have hSubN := (congrArg UInt64.toNat hSubRr).symm.trans hSubN0
    rw [hkS] at hSubN hSubLe
    have hAN' : (Market.read s mData).kLong.toNat + gain.toNat < 2 ^ 64 := hAddLt
    refine ⟨hdkLt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSubEq, hA2]; simp only; rw [hAddN, hG']
    · rw [← hG']; exact hAN'
    · rw [hSubEq, hA2]; simp only; rw [hSubN, hLoss]
    · rw [hLoss]; exact hSubLe
    · rw [hSubEq, hA2]
    · rw [hSpN]; exact ⟨hHi2, by omega⟩

  · have hrb : (rL == 0) = false := beq_eq_false_iff_ne.mpr hr0
    simp only [hrb, Bool.false_eq_true, ↓reduceIte] at h
    rw [bind_ok_iff] at h
    rcases h with ⟨loss, s3, hCeil, h⟩
    have ⟨hR3, hHi3, hBack3, hLv⟩ := ceil_keep mData oi dk rL loss s2 s3 hv (by omega) hHi2 hCeil
    rw [bind_ok_iff] at h
    rcases h with ⟨_, s4, hSub, hRet⟩
    rcases (pure_ok_iff () () s4 s').mp hRet with ⟨_, hs4⟩
    cases hs4
    have hSubR := Market.read_after_sub_kShort mData loss _ _ s3 s' hv
      (by simpa [Market.sub_kShort] using hSub)
    have hLoss : lossK (Market.read s mData).oiShort.toNat (Market.read s mData).rawBasisShort.toNat
        (delta.toNat * K_SCALE.toNat) = loss.toNat := by
      unfold lossK
      have : ¬ (Market.read s mData).rawBasisShort.toNat = 0 := by
        rw [← hrL]; intro hz; exact hr0 (UInt64.toNat_inj.mp (by rw [hz]; rfl))
      rw [ite_eq_right this, hLv, hoi, hrL, hdkN]
    have hA2 : Market.read s3 mData = { Market.read s mData with kLong := (Market.read s mData).kLong + gain } := by
      rw [hR3, hAddR.1, hR1]
    obtain ⟨hSubEq, hSubRr, hSubN0, hSubLe, _⟩ := hSubR
    obtain ⟨_, hAddRr, hAddN0, hAddLt, _⟩ := hAddR
    rw [hR1] at hAddN0 hAddLt hAddRr
    have hAddN := (congrArg UInt64.toNat hAddRr).symm.trans hAddN0
    have hSp' : s'.stackSp = s3.stackSp := by
      rcases (subU64At_ok_iff mData Market.kShortOff loss _ _ s3 s').mp
        (by simpa [Market.sub_kShort] using hSub) with ⟨_, _, _, hsW⟩
      rw [hsW]; rfl
    have hSpN : s'.stackSp.toNat = s3.stackSp.toNat := congrArg UInt64.toNat hSp'
    have h12 : s2.stackSp.toNat = s1.stackSp.toNat := congrArg UInt64.toNat hSp2
    have hkS : (Market.read s3 mData).kShort = (Market.read s mData).kShort := by rw [hA2]
    have hG' : gain.toNat = gainK (Market.read s mData).oiLong.toNat (Market.read s mData).rawBasisLong.toNat
        (delta.toNat * K_SCALE.toNat) := by rw [hGv, hoiW, hrW, hdkN]
    have hSubN := (congrArg UInt64.toNat hSubRr).symm.trans hSubN0
    rw [hkS] at hSubN hSubLe
    have hAN' : (Market.read s mData).kLong.toNat + gain.toNat < 2 ^ 64 := hAddLt
    refine ⟨hdkLt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSubEq, hA2]; simp only; rw [hAddN, hG']
    · rw [← hG']; exact hAN'
    · rw [hSubEq, hA2]; simp only; rw [hSubN, hLoss]
    · rw [hLoss]; exact hSubLe
    · rw [hSubEq, hA2]
    · rw [hSpN]; exact ⟨hHi3, by omega⟩


/-- Exact effect of `applySidePay mData false delta` (winner = long). -/
theorem applySidePay_short_exact (mData delta : UInt64) (s s' : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 24 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
    (h : applySidePay mData false delta s = .ok () s') :
    let pre := Market.read s mData
    let post := Market.read s' mData
    let dK := delta.toNat * K_SCALE.toNat
    dK < 2 ^ 64 ∧
    post.kShort.toNat = pre.kShort.toNat + gainK pre.oiShort.toNat pre.rawBasisShort.toNat dK ∧
    pre.kShort.toNat + gainK pre.oiShort.toNat pre.rawBasisShort.toNat dK < 2 ^ 64 ∧
    post.kLong.toNat = pre.kLong.toNat - lossK pre.oiLong.toNat pre.rawBasisLong.toNat dK ∧
    lossK pre.oiLong.toNat pre.rawBasisLong.toNat dK ≤ pre.kLong.toNat ∧
    { post with kShort := pre.kShort, kLong := pre.kLong } = pre ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 16 := by
  unfold applySidePay at h
  have hne : (delta == 0) = false := by simpa [beq_eq_false_iff_ne] using hZ
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Market.get_oiShort, Market.get_rawBasisShort,
    Market.get_oiLong, Market.get_rawBasisLong, Market.add_kShort, Market.sub_kLong] at h
  rcases bind_pureM_ok (PureM.loadU64 mData Market.oiShortOff) h with ⟨oiW, hOiW, h⟩
  rcases bind_pureM_ok (PureM.loadU64 mData Market.rawBasisShortOff) h with ⟨rW, hRW, h⟩
  rcases bind_pureM_ok (PureM.loadU64 mData Market.oiLongOff) h with ⟨oi, hOi, h⟩
  rcases bind_pureM_ok (PureM.loadU64 mData Market.rawBasisLongOff) h with ⟨rL, hRL, h⟩
  rcases bind_pureM_ok (PureM.checkedMul64 delta K_SCALE) h with ⟨dk, hDk, h⟩
  have hDkv := (checkedMul64_ok_iff delta K_SCALE dk s s).mp hDk
  have hoiW : oiW = (Market.read s mData).oiShort := by
    simpa [Market.read] using ((loadU64_ok_iff mData Market.oiShortOff oiW s s).mp hOiW).1
  have hrW : rW = (Market.read s mData).rawBasisShort := by
    simpa [Market.read] using ((loadU64_ok_iff mData Market.rawBasisShortOff rW s s).mp hRW).1
  have hoi : oi = (Market.read s mData).oiLong := by
    simpa [Market.read] using ((loadU64_ok_iff mData Market.oiLongOff oi s s).mp hOi).1
  have hrL : rL = (Market.read s mData).rawBasisLong := by
    simpa [Market.read] using ((loadU64_ok_iff mData Market.rawBasisLongOff rL s s).mp hRL).1
  rw [bind_ok_iff] at h
  rcases h with ⟨gain, s1, hGain, h⟩
  have ⟨hR1, hHi1, hBack1, hGv⟩ := gain_keep mData oiW rW dk gain s s1 hv (by omega) hHi hGain
  rw [bind_ok_iff] at h
  rcases h with ⟨_, s2, hAdd, h⟩
  have hAddR := Market.read_after_add_kShort mData gain _ s1 s2 hv hAdd
  have hSp2 : s2.stackSp = s1.stackSp := by
    rcases (addU64AtErr_ok_iff mData Market.kShortOff gain _ _ s1 s2).mp hAdd with ⟨_, _, _, hs⟩
    rw [hs]; rfl
  have hHi2 : s2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSp2]; exact hHi1
  have hLo2 : 16 ≤ s2.stackSp.toNat := by rw [hSp2]; omega
  have hdkN : dk.toNat = delta.toNat * K_SCALE.toNat := hDkv.2.2.1
  have hdkLt : delta.toNat * K_SCALE.toNat < 2 ^ 64 := hDkv.1
  by_cases hr0 : rL = 0
  · have hrb : (rL == 0) = true := beq_iff_eq.mpr hr0
    simp only [hrb, ↓reduceIte] at h
    rw [bind_ok_iff] at h
    rcases h with ⟨loss, s3, hPu, h⟩
    rcases (pure_ok_iff dk loss s2 s3).mp hPu with ⟨hloss, hs3⟩
    rw [hloss, hs3] at h
    rw [bind_ok_iff] at h
    rcases h with ⟨_, s4, hSub, hRet⟩
    rcases (pure_ok_iff () () s4 s').mp hRet with ⟨_, hs4⟩
    cases hs4
    have hSubR := Market.read_after_sub_kLong mData dk _ _ s2 s' hv
      (by simpa [Market.sub_kLong] using hSub)
    have hLoss : lossK (Market.read s mData).oiLong.toNat (Market.read s mData).rawBasisLong.toNat
        (delta.toNat * K_SCALE.toNat) = dk.toNat := by
      unfold lossK
      have : (Market.read s mData).rawBasisLong.toNat = 0 := by rw [← hrL, hr0]; rfl
      rw [ite_eq_left this, hdkN]
    have hA2 : Market.read s2 mData = { Market.read s mData with kShort := (Market.read s mData).kShort + gain } := by
      rw [hAddR.1, hR1]
    obtain ⟨hSubEq, hSubRr, hSubN0, hSubLe, _⟩ := hSubR
    obtain ⟨_, hAddRr, hAddN0, hAddLt, _⟩ := hAddR
    rw [hR1] at hAddN0 hAddLt hAddRr
    have hAddN := (congrArg UInt64.toNat hAddRr).symm.trans hAddN0
    have hSp' : s'.stackSp = s2.stackSp := by
      rcases (subU64At_ok_iff mData Market.kLongOff dk _ _ s2 s').mp
        (by simpa [Market.sub_kLong] using hSub) with ⟨_, _, _, hsW⟩
      rw [hsW]; rfl
    have hSpN : s'.stackSp.toNat = s2.stackSp.toNat := congrArg UInt64.toNat hSp'
    have h12 : s2.stackSp.toNat = s1.stackSp.toNat := congrArg UInt64.toNat hSp2
    have hkS : (Market.read s2 mData).kLong = (Market.read s mData).kLong := by rw [hA2]
    have hG' : gain.toNat = gainK (Market.read s mData).oiShort.toNat (Market.read s mData).rawBasisShort.toNat
        (delta.toNat * K_SCALE.toNat) := by rw [hGv, hoiW, hrW, hdkN]
    have hSubN := (congrArg UInt64.toNat hSubRr).symm.trans hSubN0
    rw [hkS] at hSubN hSubLe
    have hAN' : (Market.read s mData).kShort.toNat + gain.toNat < 2 ^ 64 := hAddLt
    refine ⟨hdkLt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSubEq, hA2]; simp only; rw [hAddN, hG']
    · rw [← hG']; exact hAN'
    · rw [hSubEq, hA2]; simp only; rw [hSubN, hLoss]
    · rw [hLoss]; exact hSubLe
    · rw [hSubEq, hA2]
    · rw [hSpN]; exact ⟨hHi2, by omega⟩

  · have hrb : (rL == 0) = false := beq_eq_false_iff_ne.mpr hr0
    simp only [hrb, Bool.false_eq_true, ↓reduceIte] at h
    rw [bind_ok_iff] at h
    rcases h with ⟨loss, s3, hCeil, h⟩
    have ⟨hR3, hHi3, hBack3, hLv⟩ := ceil_keep mData oi dk rL loss s2 s3 hv (by omega) hHi2 hCeil
    rw [bind_ok_iff] at h
    rcases h with ⟨_, s4, hSub, hRet⟩
    rcases (pure_ok_iff () () s4 s').mp hRet with ⟨_, hs4⟩
    cases hs4
    have hSubR := Market.read_after_sub_kLong mData loss _ _ s3 s' hv
      (by simpa [Market.sub_kLong] using hSub)
    have hLoss : lossK (Market.read s mData).oiLong.toNat (Market.read s mData).rawBasisLong.toNat
        (delta.toNat * K_SCALE.toNat) = loss.toNat := by
      unfold lossK
      have : ¬ (Market.read s mData).rawBasisLong.toNat = 0 := by
        rw [← hrL]; intro hz; exact hr0 (UInt64.toNat_inj.mp (by rw [hz]; rfl))
      rw [ite_eq_right this, hLv, hoi, hrL, hdkN]
    have hA2 : Market.read s3 mData = { Market.read s mData with kShort := (Market.read s mData).kShort + gain } := by
      rw [hR3, hAddR.1, hR1]
    obtain ⟨hSubEq, hSubRr, hSubN0, hSubLe, _⟩ := hSubR
    obtain ⟨_, hAddRr, hAddN0, hAddLt, _⟩ := hAddR
    rw [hR1] at hAddN0 hAddLt hAddRr
    have hAddN := (congrArg UInt64.toNat hAddRr).symm.trans hAddN0
    have hSp' : s'.stackSp = s3.stackSp := by
      rcases (subU64At_ok_iff mData Market.kLongOff loss _ _ s3 s').mp
        (by simpa [Market.sub_kLong] using hSub) with ⟨_, _, _, hsW⟩
      rw [hsW]; rfl
    have hSpN : s'.stackSp.toNat = s3.stackSp.toNat := congrArg UInt64.toNat hSp'
    have h12 : s2.stackSp.toNat = s1.stackSp.toNat := congrArg UInt64.toNat hSp2
    have hkS : (Market.read s3 mData).kLong = (Market.read s mData).kLong := by rw [hA2]
    have hG' : gain.toNat = gainK (Market.read s mData).oiShort.toNat (Market.read s mData).rawBasisShort.toNat
        (delta.toNat * K_SCALE.toNat) := by rw [hGv, hoiW, hrW, hdkN]
    have hSubN := (congrArg UInt64.toNat hSubRr).symm.trans hSubN0
    rw [hkS] at hSubN hSubLe
    have hAN' : (Market.read s mData).kShort.toNat + gain.toNat < 2 ^ 64 := hAddLt
    refine ⟨hdkLt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSubEq, hA2]; simp only; rw [hAddN, hG']
    · rw [← hG']; exact hAN'
    · rw [hSubEq, hA2]; simp only; rw [hSubN, hLoss]
    · rw [hLoss]; exact hSubLe
    · rw [hSubEq, hA2]
    · rw [hSpN]; exact ⟨hHi3, by omega⟩



private theorem ceil_div_bounds (a r : Nat) (hr : 0 < r) :
    a ≤ ((a + r - 1) / r) * r ∧ ((a + r - 1) / r) * r < a + r := by
  have h1 := Nat.div_add_mod (a + r - 1) r
  have h2 := Nat.mod_lt (a + r - 1) hr
  rw [Nat.mul_comm r] at h1
  omega

/-- **F-11 (unreduced round trip, long side).** On a long side with `oiLong = rawBasisLong > 0`, a long
credit of `Δ` followed by a long debit of `Δ` (two compiled `applySidePay` executions) restores
`kLong` exactly. -/
theorem compiled_applySidePay_unreduced_roundtrip (mData delta : UInt64) (s s1 s2 : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
    (hOi : (Market.read s mData).oiLong = (Market.read s mData).rawBasisLong)
    (hPos : 0 < (Market.read s mData).rawBasisLong.toNat)
    (hCredit : applySidePay mData true delta s = .ok () s1)
    (hDebit : applySidePay mData false delta s1 = .ok () s2) :
    (Market.read s2 mData).kLong = (Market.read s mData).kLong := by
  obtain ⟨hdk1, hK1, _, _, _, hF1, hHi1, hBk1⟩ :=
    applySidePay_long_exact mData delta s s1 hv (by omega) hHi hZ hCredit
  obtain ⟨_, _, _, hK2, hLe2, _, _, _⟩ :=
    applySidePay_short_exact mData delta s1 s2 hv (by omega) hHi1 hZ hDebit
  have hOiLong : (Market.read s1 mData).oiLong = (Market.read s mData).oiLong := by
    have := congrArg Market.oiLong hF1; simpa using this
  have hRawLong : (Market.read s1 mData).rawBasisLong = (Market.read s mData).rawBasisLong := by
    have := congrArg Market.rawBasisLong hF1; simpa using this
  have hGain : gainK (Market.read s mData).oiLong.toNat (Market.read s mData).rawBasisLong.toNat
      (delta.toNat * K_SCALE.toNat) = delta.toNat * K_SCALE.toNat := by
    unfold gainK
    rw [ite_eq_left (Or.inr (by rw [hOi]; exact Nat.le_refl _))]
  have hLoss : lossK (Market.read s1 mData).oiLong.toNat (Market.read s1 mData).rawBasisLong.toNat
      (delta.toNat * K_SCALE.toNat) = delta.toNat * K_SCALE.toNat := by
    unfold lossK
    rw [hOiLong, hRawLong, hOi]
    rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hPos)]
    generalize (Market.read s mData).rawBasisLong.toNat = r at hPos ⊢
    generalize delta.toNat * K_SCALE.toNat = d
    have h1 : (r * d + r - 1) / r = d := by
      have : r * d + r - 1 = (r - 1) + d * r := by
        rw [Nat.mul_comm r d]; omega
      rw [this, Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt (by omega)]
      omega
    exact h1
  apply UInt64.toNat_inj.mp
  rw [hK2, hK1, hGain, hLoss]
  omega

/-- **F-11 (reduced-side bounds, long side).** On a long side with `0 < oiLong ≤ rawBasisLong`, a long debit
of `Δ` charges `c` k-units with `oi·ΔK ≤ c·raw < oi·ΔK + raw` (at least the exact economic delta
`oi·ΔK/raw`, at most one extra k-unit), and a long credit pays `g` k-units with `g·raw ≤ oi·ΔK`
(never more than the exact economic delta). -/
theorem compiled_applySidePay_reduced_bound (mData delta : UInt64) (s sC sD : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 24 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
    (hOiPos : 0 < (Market.read s mData).oiLong.toNat)
    (hRed : (Market.read s mData).oiLong.toNat ≤ (Market.read s mData).rawBasisLong.toNat)
    (hCredit : applySidePay mData true delta s = .ok () sC)
    (hDebit : applySidePay mData false delta s = .ok () sD) :
    (Market.read s mData).oiLong.toNat * (delta.toNat * K_SCALE.toNat) ≤ ((Market.read s mData).kLong.toNat - (Market.read sD mData).kLong.toNat) * (Market.read s mData).rawBasisLong.toNat ∧
    ((Market.read s mData).kLong.toNat - (Market.read sD mData).kLong.toNat) * (Market.read s mData).rawBasisLong.toNat <
      (Market.read s mData).oiLong.toNat * (delta.toNat * K_SCALE.toNat) + (Market.read s mData).rawBasisLong.toNat ∧
    (Market.read sD mData).kLong.toNat ≤ (Market.read s mData).kLong.toNat ∧
    ((Market.read sC mData).kLong.toNat - (Market.read s mData).kLong.toNat) * (Market.read s mData).rawBasisLong.toNat ≤
      (Market.read s mData).oiLong.toNat * (delta.toNat * K_SCALE.toNat) ∧
    (Market.read s mData).kLong.toNat ≤ (Market.read sC mData).kLong.toNat := by
  obtain ⟨_, hKC, _, _, _, _, _, _⟩ := applySidePay_long_exact mData delta s sC hv hLo hHi hZ hCredit
  obtain ⟨_, _, _, hKD, hLeD, _, _, _⟩ := applySidePay_short_exact mData delta s sD hv hLo hHi hZ hDebit
  have hRawPos : 0 < (Market.read s mData).rawBasisLong.toNat := by omega
  generalize hpre : Market.read s mData = pre at *
  generalize hdK : delta.toNat * K_SCALE.toNat = dK at *
  have hLossEq : lossK pre.oiLong.toNat pre.rawBasisLong.toNat dK =
      (pre.oiLong.toNat * dK + pre.rawBasisLong.toNat - 1) / pre.rawBasisLong.toNat := by
    unfold lossK; rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hRawPos)]
  have hb := ceil_div_bounds (pre.oiLong.toNat * dK) pre.rawBasisLong.toNat hRawPos
  have hCh : pre.kLong.toNat - (Market.read sD mData).kLong.toNat =
      lossK pre.oiLong.toNat pre.rawBasisLong.toNat dK := by
    rw [hKD]; omega
  rw [hCh, hLossEq]
  refine ⟨hb.1, hb.2, by omega, ?_, by omega⟩
  have hGain : gainK pre.oiLong.toNat pre.rawBasisLong.toNat dK * pre.rawBasisLong.toNat ≤
      pre.oiLong.toNat * dK := by
    unfold gainK
    by_cases hc : pre.rawBasisLong.toNat = 0 ∨ pre.rawBasisLong.toNat ≤ pre.oiLong.toNat
    · rw [ite_eq_left hc]
      have : pre.oiLong.toNat = pre.rawBasisLong.toNat := by omega
      rw [this, Nat.mul_comm]; exact Nat.le_refl _
    · rw [ite_eq_right hc]; exact Nat.div_mul_le_self _ _
  have hC : (Market.read sC mData).kLong.toNat - pre.kLong.toNat =
      gainK pre.oiLong.toNat pre.rawBasisLong.toNat dK := by rw [hKC]; omega
  rw [hC]; exact hGain

/-- **F-11 (unreduced round trip, short side).** On a short side with `oiShort = rawBasisShort > 0`, a long
credit of `Δ` followed by a short debit of `Δ` (two compiled `applySidePay` executions) restores
`kShort` exactly. -/
theorem compiled_applySidePay_unreduced_roundtrip_short (mData delta : UInt64) (s s1 s2 : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
    (hOi : (Market.read s mData).oiShort = (Market.read s mData).rawBasisShort)
    (hPos : 0 < (Market.read s mData).rawBasisShort.toNat)
    (hCredit : applySidePay mData false delta s = .ok () s1)
    (hDebit : applySidePay mData true delta s1 = .ok () s2) :
    (Market.read s2 mData).kShort = (Market.read s mData).kShort := by
  obtain ⟨hdk1, hK1, _, _, _, hF1, hHi1, hBk1⟩ :=
    applySidePay_short_exact mData delta s s1 hv (by omega) hHi hZ hCredit
  obtain ⟨_, _, _, hK2, hLe2, _, _, _⟩ :=
    applySidePay_long_exact mData delta s1 s2 hv (by omega) hHi1 hZ hDebit
  have hOiShort : (Market.read s1 mData).oiShort = (Market.read s mData).oiShort := by
    have := congrArg Market.oiShort hF1; simpa using this
  have hRawShort : (Market.read s1 mData).rawBasisShort = (Market.read s mData).rawBasisShort := by
    have := congrArg Market.rawBasisShort hF1; simpa using this
  have hGain : gainK (Market.read s mData).oiShort.toNat (Market.read s mData).rawBasisShort.toNat
      (delta.toNat * K_SCALE.toNat) = delta.toNat * K_SCALE.toNat := by
    unfold gainK
    rw [ite_eq_left (Or.inr (by rw [hOi]; exact Nat.le_refl _))]
  have hLoss : lossK (Market.read s1 mData).oiShort.toNat (Market.read s1 mData).rawBasisShort.toNat
      (delta.toNat * K_SCALE.toNat) = delta.toNat * K_SCALE.toNat := by
    unfold lossK
    rw [hOiShort, hRawShort, hOi]
    rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hPos)]
    generalize (Market.read s mData).rawBasisShort.toNat = r at hPos ⊢
    generalize delta.toNat * K_SCALE.toNat = d
    have h1 : (r * d + r - 1) / r = d := by
      have : r * d + r - 1 = (r - 1) + d * r := by
        rw [Nat.mul_comm r d]; omega
      rw [this, Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt (by omega)]
      omega
    exact h1
  apply UInt64.toNat_inj.mp
  rw [hK2, hK1, hGain, hLoss]
  omega

/-- **F-11 (reduced-side bounds, short side).** On a short side with `0 < oiShort ≤ rawBasisShort`, a short debit
of `Δ` charges `c` k-units with `oi·ΔK ≤ c·raw < oi·ΔK + raw` (at least the exact economic delta
`oi·ΔK/raw`, at most one extra k-unit), and a short credit pays `g` k-units with `g·raw ≤ oi·ΔK`
(never more than the exact economic delta). -/
theorem compiled_applySidePay_reduced_bound_short (mData delta : UInt64) (s sC sD : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 24 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
    (hOiPos : 0 < (Market.read s mData).oiShort.toNat)
    (hRed : (Market.read s mData).oiShort.toNat ≤ (Market.read s mData).rawBasisShort.toNat)
    (hCredit : applySidePay mData false delta s = .ok () sC)
    (hDebit : applySidePay mData true delta s = .ok () sD) :
    (Market.read s mData).oiShort.toNat * (delta.toNat * K_SCALE.toNat) ≤ ((Market.read s mData).kShort.toNat - (Market.read sD mData).kShort.toNat) * (Market.read s mData).rawBasisShort.toNat ∧
    ((Market.read s mData).kShort.toNat - (Market.read sD mData).kShort.toNat) * (Market.read s mData).rawBasisShort.toNat <
      (Market.read s mData).oiShort.toNat * (delta.toNat * K_SCALE.toNat) + (Market.read s mData).rawBasisShort.toNat ∧
    (Market.read sD mData).kShort.toNat ≤ (Market.read s mData).kShort.toNat ∧
    ((Market.read sC mData).kShort.toNat - (Market.read s mData).kShort.toNat) * (Market.read s mData).rawBasisShort.toNat ≤
      (Market.read s mData).oiShort.toNat * (delta.toNat * K_SCALE.toNat) ∧
    (Market.read s mData).kShort.toNat ≤ (Market.read sC mData).kShort.toNat := by
  obtain ⟨_, hKC, _, _, _, _, _, _⟩ := applySidePay_short_exact mData delta s sC hv hLo hHi hZ hCredit
  obtain ⟨_, _, _, hKD, hLeD, _, _, _⟩ := applySidePay_long_exact mData delta s sD hv hLo hHi hZ hDebit
  have hRawPos : 0 < (Market.read s mData).rawBasisShort.toNat := by omega
  generalize hpre : Market.read s mData = pre at *
  generalize hdK : delta.toNat * K_SCALE.toNat = dK at *
  have hLossEq : lossK pre.oiShort.toNat pre.rawBasisShort.toNat dK =
      (pre.oiShort.toNat * dK + pre.rawBasisShort.toNat - 1) / pre.rawBasisShort.toNat := by
    unfold lossK; rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hRawPos)]
  have hb := ceil_div_bounds (pre.oiShort.toNat * dK) pre.rawBasisShort.toNat hRawPos
  have hCh : pre.kShort.toNat - (Market.read sD mData).kShort.toNat =
      lossK pre.oiShort.toNat pre.rawBasisShort.toNat dK := by
    rw [hKD]; omega
  rw [hCh, hLossEq]
  refine ⟨hb.1, hb.2, by omega, ?_, by omega⟩
  have hGain : gainK pre.oiShort.toNat pre.rawBasisShort.toNat dK * pre.rawBasisShort.toNat ≤
      pre.oiShort.toNat * dK := by
    unfold gainK
    by_cases hc : pre.rawBasisShort.toNat = 0 ∨ pre.rawBasisShort.toNat ≤ pre.oiShort.toNat
    · rw [ite_eq_left hc]
      have : pre.oiShort.toNat = pre.rawBasisShort.toNat := by omega
      rw [this, Nat.mul_comm]; exact Nat.le_refl _
    · rw [ite_eq_right hc]; exact Nat.div_mul_le_self _ _
  have hC : (Market.read sC mData).kShort.toNat - pre.kShort.toNat =
      gainK pre.oiShort.toNat pre.rawBasisShort.toNat dK := by rw [hKC]; omega
  rw [hC]; exact hGain


/-! ## Section F-09a: `handleCreateMarket` birth rules -/

/-- `k5MoveBps = 5·m + ⌈12·m² / 10⁴⌉`, exactly as `handleCreateMarket` computes it. -/
def k5MoveBps (m : Nat) : Nat := 5 * m + (m * m * 12 + 9999) / 10000

/-- `liqAtP5 = f + ⌈f · k5MoveBps m / 10⁴⌉` for `m = maxMoveBps`, `f = liqFeeBps`. -/
def liqAtP5 (m f : Nat) : Nat := f + (f * k5MoveBps m + 9999) / 10000

open Lean in
local elab "simplePrivate% " id:ident : term =>
  pure (mkConst (mkPrivateNameCore `Percolator.Core.SimpleOps
    (`Percolator.Core.SimpleOps ++ id.getId)))

private theorem createUnpack_pure (input : Ptr) : PureM (Lifecycle.CreateMarketAccs.unpack input) := by
  unfold Lifecycle.CreateMarketAccs.unpack
  refine PureM.bind ?_ ?_
  · unfold LeanSVM.Verify.unpack4
    exact PureM.parseStrict4 input _
  · intro x; exact PureM.pure x

private theorem pureOwned (a : AccountView) (p n : UInt64) : PureM (checkOwned a p n) := by
  unfold checkOwned
  exact PureM.bind (PureM.requireKeyEq a.ownerPtr p Err.illegalOwner) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ => PureM.require _ _

private theorem pureMagic (a : AccountView) (p n : UInt64) (m : UInt32) (e : UInt64) :
    PureM (checkOwnedMagic a p n m e) := by
  unfold checkOwnedMagic checkMagic
  exact PureM.bind (pureOwned a p n) fun _ =>
    PureM.bind (PureM.readDataU32 a 0) fun _ => PureM.require _ _

private theorem pureUninit (a : AccountView) (e : UInt64) : PureM (checkUninitErr a e) := by
  unfold checkUninitErr checkMagic
  exact PureM.bind (PureM.readDataU32 a 0) fun _ => PureM.require _ _

private theorem pureFresh (acc : AccountView) (progId : Ptr) (size : UInt64) :
    PureM ((simplePrivate% checkFreshAccount) acc progId size) := by
  change PureM (do
    AccountView.requireWritable acc
    checkOwned acc progId size
    checkUninitErr acc)
  exact PureM.bind (PureM.requireWritable _ _) fun _ =>
    PureM.bind (pureOwned _ _ _) fun _ => pureUninit _ _

private theorem ifJp {α β : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α} {jp : α → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (if c then (m1 >>= jp) else (m2 >>= jp)) s = .ok r s') :
    ∃ a s1, (if c then m1 else m2) s = .ok a s1 ∧ jp a s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢; exact h
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢; exact h

/-! Frame lemmas: a 32-byte pubkey-field write leaves every other `Market` field unchanged. -/

private theorem market_frame_dex {base : Ptr} {s s' : SvmState} (hv : SpanValid base Market.size)
    (hW : StructMemWrites base [⟨Market.dexOff, 32⟩] s s') :
    Market.read s' base = { Market.read s base with dex := readPubkey s' (base + Market.dexOff) } := by
  unfold Market.read; dsimp only
  rw [readU32_after_write (off := Market.magicOff) hW hv (by decide) (by decide) (by decide),
      readU8_after_write (off := Market.statusOff) hW hv (by decide) (by decide) (by decide),
      readU16_after_write (off := Market.maxFrontBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.marketIdOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.oracleAuthOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.markPriceOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.lastOracleSlotOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.windDownSlotOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.exitWindowOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxStalenessOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.imBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.mmBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.liqFeeBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.tradeFeeBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxMoveBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxOiOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.realizedPoolOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.insuranceOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.totalPosPnlOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.totalInsSharesOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.oiLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.oiShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rawBasisLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rawBasisShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.adlLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.adlShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.kLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.kShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.resolvedNumOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.resolvedDenOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.activeLegsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.minMmOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rewardAccruedOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.rewardRecipientOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.fundingCfgOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.premiumEwmaOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.insFrontedOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.insuranceAuthOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.bufferOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.bufferAuthOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumFrontedOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumRepaidOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumBadDebtPaidOff) hW hv (by decide) (by decide) (by decide)]

private theorem market_frame_oracleAuth {base : Ptr} {s s' : SvmState} (hv : SpanValid base Market.size)
    (hW : StructMemWrites base [⟨Market.oracleAuthOff, 32⟩] s s') :
    Market.read s' base = { Market.read s base with oracleAuth := readPubkey s' (base + Market.oracleAuthOff) } := by
  unfold Market.read; dsimp only
  rw [readU32_after_write (off := Market.magicOff) hW hv (by decide) (by decide) (by decide),
      readU8_after_write (off := Market.statusOff) hW hv (by decide) (by decide) (by decide),
      readU16_after_write (off := Market.maxFrontBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.marketIdOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.dexOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.markPriceOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.lastOracleSlotOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.windDownSlotOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.exitWindowOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxStalenessOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.imBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.mmBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.liqFeeBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.tradeFeeBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxMoveBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxOiOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.realizedPoolOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.insuranceOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.totalPosPnlOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.totalInsSharesOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.oiLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.oiShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rawBasisLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rawBasisShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.adlLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.adlShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.kLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.kShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.resolvedNumOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.resolvedDenOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.activeLegsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.minMmOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rewardAccruedOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.rewardRecipientOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.fundingCfgOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.premiumEwmaOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.insFrontedOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.insuranceAuthOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.bufferOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.bufferAuthOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumFrontedOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumRepaidOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumBadDebtPaidOff) hW hv (by decide) (by decide) (by decide)]

private theorem market_frame_rewardRecipient {base : Ptr} {s s' : SvmState} (hv : SpanValid base Market.size)
    (hW : StructMemWrites base [⟨Market.rewardRecipientOff, 32⟩] s s') :
    Market.read s' base = { Market.read s base with rewardRecipient := readPubkey s' (base + Market.rewardRecipientOff) } := by
  unfold Market.read; dsimp only
  rw [readU32_after_write (off := Market.magicOff) hW hv (by decide) (by decide) (by decide),
      readU8_after_write (off := Market.statusOff) hW hv (by decide) (by decide) (by decide),
      readU16_after_write (off := Market.maxFrontBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.marketIdOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.dexOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.oracleAuthOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.markPriceOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.lastOracleSlotOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.windDownSlotOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.exitWindowOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxStalenessOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.imBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.mmBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.liqFeeBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.tradeFeeBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxMoveBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxOiOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.realizedPoolOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.insuranceOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.totalPosPnlOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.totalInsSharesOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.oiLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.oiShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rawBasisLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rawBasisShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.adlLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.adlShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.kLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.kShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.resolvedNumOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.resolvedDenOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.activeLegsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.minMmOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rewardAccruedOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.fundingCfgOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.premiumEwmaOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.insFrontedOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.insuranceAuthOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.bufferOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.bufferAuthOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumFrontedOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumRepaidOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumBadDebtPaidOff) hW hv (by decide) (by decide) (by decide)]

private theorem market_frame_insuranceAuth {base : Ptr} {s s' : SvmState} (hv : SpanValid base Market.size)
    (hW : StructMemWrites base [⟨Market.insuranceAuthOff, 32⟩] s s') :
    Market.read s' base = { Market.read s base with insuranceAuth := readPubkey s' (base + Market.insuranceAuthOff) } := by
  unfold Market.read; dsimp only
  rw [readU32_after_write (off := Market.magicOff) hW hv (by decide) (by decide) (by decide),
      readU8_after_write (off := Market.statusOff) hW hv (by decide) (by decide) (by decide),
      readU16_after_write (off := Market.maxFrontBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.marketIdOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.dexOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.oracleAuthOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.markPriceOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.lastOracleSlotOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.windDownSlotOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.exitWindowOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxStalenessOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.imBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.mmBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.liqFeeBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.tradeFeeBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxMoveBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxOiOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.realizedPoolOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.insuranceOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.totalPosPnlOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.totalInsSharesOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.oiLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.oiShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rawBasisLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rawBasisShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.adlLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.adlShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.kLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.kShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.resolvedNumOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.resolvedDenOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.activeLegsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.minMmOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rewardAccruedOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.rewardRecipientOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.fundingCfgOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.premiumEwmaOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.insFrontedOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.bufferOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.bufferAuthOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumFrontedOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumRepaidOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumBadDebtPaidOff) hW hv (by decide) (by decide) (by decide)]

private theorem market_frame_bufferAuth {base : Ptr} {s s' : SvmState} (hv : SpanValid base Market.size)
    (hW : StructMemWrites base [⟨Market.bufferAuthOff, 32⟩] s s') :
    Market.read s' base = { Market.read s base with bufferAuth := readPubkey s' (base + Market.bufferAuthOff) } := by
  unfold Market.read; dsimp only
  rw [readU32_after_write (off := Market.magicOff) hW hv (by decide) (by decide) (by decide),
      readU8_after_write (off := Market.statusOff) hW hv (by decide) (by decide) (by decide),
      readU16_after_write (off := Market.maxFrontBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.marketIdOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.dexOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.oracleAuthOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.markPriceOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.lastOracleSlotOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.windDownSlotOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.exitWindowOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxStalenessOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.imBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.mmBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.liqFeeBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.tradeFeeBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxMoveBpsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.maxOiOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.realizedPoolOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.insuranceOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.totalPosPnlOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.totalInsSharesOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.oiLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.oiShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rawBasisLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rawBasisShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.adlLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.adlShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.kLongOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.kShortOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.resolvedNumOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.resolvedDenOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.activeLegsOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.minMmOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.rewardAccruedOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.rewardRecipientOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.fundingCfgOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.premiumEwmaOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.insFrontedOff) hW hv (by decide) (by decide) (by decide),
      readPubkey_after_write (off := Market.insuranceAuthOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.bufferOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumFrontedOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumRepaidOff) hW hv (by decide) (by decide) (by decide),
      readU64_after_write (off := Market.cumBadDebtPaidOff) hW hv (by decide) (by decide) (by decide)]


private theorem kernClock_iff (r : UInt64) (s s' : SvmState) :
    Percolator.Core.Kernels.getClockSlot s = .ok r s' ↔ getClockSlot s = .ok r s' := by
  unfold Percolator.Core.Kernels.getClockSlot getClockSlot getClock loadU64
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff, UInt64.add_zero]

private theorem ifUnit {c : Prop} [Decidable c] {m : SolanaM Unit} {β : Type} {jp : Unit → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (if c then (m >>= jp) else jp ()) s = .ok r s') :
    ∃ u, (if c then m else pure ()) s = .ok () u ∧ jp () u = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢
    obtain ⟨⟨⟩, u, hm, h⟩ := h
    exact ⟨u, hm, h⟩
  · simp only [hc, ↓reduceIte] at h ⊢
    exact ⟨s, rfl, h⟩

private theorem pubkeyCopy_stackSp' {dst src : Ptr} {s t : SvmState}
    (h : pubkeyCopy dst src s = .ok () t) : t.stackSp = s.stackSp := by
  unfold pubkeyCopy at h
  simp only [bind_ok_iff, rawLoadU64_ok_iff, rawStoreU64_ok_iff] at h
  rcases h with ⟨_, _, ⟨_, rfl⟩, _, _, rfl, _, _, ⟨_, rfl⟩, _, _, rfl,
    _, _, ⟨_, rfl⟩, _, _, rfl, _, _, ⟨_, rfl⟩, rfl⟩
  rfl

private theorem hNW32 {mData : Ptr} (hv : SpanValid mData Market.size) (off : UInt64)
    (h : off.toNat + 32 ≤ Market.size.toNat) : (mData + off).toNat + 32 ≤ 2 ^ 64 := by
  have := hv.2
  have hmSize : Market.size.toNat = 464 := rfl
  rw [u64_add_toNat_noWrap (a := mData) (b := off) (by omega)]; omega

/-- The compiled tail of `handleCreateMarket` (after `set_minMm`) only touches the
`rewardRecipient`/`fundingCfg`/`insuranceAuth`/`bufferAuth` fields. -/
private theorem createMarket_tail {mData ixPtr ixLen fundingCfg : UInt64} {sA s' : SvmState}
    (hv : SpanValid mData Market.size)
    (h : (do
      if ixLen >= 113 then Market.copy_rewardRecipient mData (ixPtr + 81)
      Market.set_fundingCfg mData fundingCfg
      if ixLen >= 155 then Market.copy_insuranceAuth mData (ixPtr + 123)
      if ixLen >= 187 then Market.copy_bufferAuth mData (ixPtr + 155)) sA = .ok () s') :
    ∃ v1 v3 v4, Market.read s' mData =
      { Market.read sA mData with
          rewardRecipient := v1, fundingCfg := fundingCfg, insuranceAuth := v3, bufferAuth := v4 } := by
  obtain ⟨u1, h1, h⟩ := ifUnit h
  have hR1 : ∃ v1, Market.read u1 mData = { Market.read sA mData with rewardRecipient := v1 } := by
    by_cases hc : ixLen >= 113
    · simp only [hc, ↓reduceIte] at h1
      exact ⟨_, market_frame_rewardRecipient hv
        (StructMemWrites.pubkeyCopy (hNW32 hv Market.rewardRecipientOff (by decide)) h1)⟩
    · simp only [hc, ↓reduceIte] at h1
      obtain ⟨_, hs⟩ := (pure_ok_iff _ _ _ _).mp h1
      rw [hs]; exact ⟨(Market.read sA mData).rewardRecipient, rfl⟩
  obtain ⟨v1, hv1⟩ := hR1
  rw [bind_ok_iff] at h
  obtain ⟨_, u2, h2, h⟩ := h
  obtain ⟨hv2, _⟩ := Market.read_after_set_fundingCfg _ _ _ _ hv h2
  obtain ⟨u3, h3, h⟩ := ifUnit h
  have hR3 : ∃ v3, Market.read u3 mData = { Market.read u2 mData with insuranceAuth := v3 } := by
    by_cases hc : ixLen >= 155
    · simp only [hc, ↓reduceIte] at h3
      exact ⟨_, market_frame_insuranceAuth hv
        (StructMemWrites.pubkeyCopy (hNW32 hv Market.insuranceAuthOff (by decide)) h3)⟩
    · simp only [hc, ↓reduceIte] at h3
      obtain ⟨_, hs⟩ := (pure_ok_iff _ _ _ _).mp h3
      rw [hs]; exact ⟨(Market.read u2 mData).insuranceAuth, rfl⟩
  obtain ⟨v3, hv3⟩ := hR3
  have hR4 : ∃ v4, Market.read s' mData = { Market.read u3 mData with bufferAuth := v4 } := by
    by_cases hc : ixLen >= 187
    · simp only [hc, ↓reduceIte] at h
      exact ⟨_, market_frame_bufferAuth hv
        (StructMemWrites.pubkeyCopy (hNW32 hv Market.bufferAuthOff (by decide)) h)⟩
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨_, hs⟩ := (pure_ok_iff _ _ _ _).mp h
      rw [hs]; exact ⟨(Market.read u3 mData).bufferAuth, rfl⟩
  obtain ⟨v4, hv4⟩ := hR4
  refine ⟨v1, v3, v4, ?_⟩
  rw [hv4, hv3, hv2, hv1]


/-- Everything the compiled `handleCreateMarket` does from the zero-initialisation on. -/
private theorem createMarket_mid {mData dexKey oracleKey ixPtr ixLen : UInt64} {maxFront : UInt16}
    {mid initPrice maxStaleness imBps mmBps liqFeeBps tradeFeeBps maxMoveBps maxOi minMm
      fundingCfg : UInt64} {sD s' : SvmState}
    (hv : SpanValid mData Market.size)
    (hLo : 41 ≤ sD.stackSp.toNat) (hHi : sD.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      zeroWordsRun mData (Market.size >>> 3)
      Market.set_magic mData MAGIC_MARKET
      Market.set_status mData STATUS_ACTIVE
      Market.set_maxFrontBps mData maxFront
      Market.set_marketId mData mid
      Market.copy_dex mData dexKey
      Market.copy_oracleAuth mData oracleKey
      Market.set_markPrice mData initPrice
      Market.set_lastOracleSlot mData (← Percolator.Core.Kernels.getClockSlot)
      Market.set_maxStaleness mData maxStaleness
      Market.set_imBps mData imBps
      Market.set_mmBps mData mmBps
      Market.set_liqFeeBps mData liqFeeBps
      Market.set_tradeFeeBps mData tradeFeeBps
      Market.set_maxMoveBps mData maxMoveBps
      Market.set_maxOi mData maxOi
      Market.set_adlLong mData ADL_ONE
      Market.set_adlShort mData ADL_ONE
      Market.set_kLong mData K_ZERO
      Market.set_kShort mData K_ZERO
      Market.set_minMm mData minMm
      if ixLen >= 113 then Market.copy_rewardRecipient mData (ixPtr + 81)
      Market.set_fundingCfg mData fundingCfg
      if ixLen >= 155 then Market.copy_insuranceAuth mData (ixPtr + 123)
      if ixLen >= 187 then Market.copy_bufferAuth mData (ixPtr + 155)) sD = .ok () s') :
    let m := Market.read s' mData
    m.magic = MAGIC_MARKET ∧ m.status = STATUS_ACTIVE ∧ m.maxFrontBps = maxFront ∧
    m.marketId = mid ∧ m.markPrice = initPrice ∧ m.maxStaleness = maxStaleness ∧
    m.imBps = imBps ∧ m.mmBps = mmBps ∧ m.liqFeeBps = liqFeeBps ∧ m.tradeFeeBps = tradeFeeBps ∧
    m.maxMoveBps = maxMoveBps ∧ m.maxOi = maxOi ∧ m.minMm = minMm ∧
    m.adlLong = ADL_ONE ∧ m.adlShort = ADL_ONE ∧ m.kLong = K_ZERO ∧ m.kShort = K_ZERO ∧
    m.oiLong = 0 ∧ m.oiShort = 0 ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0 ∧
    m.totalPosPnl = 0 ∧ m.insurance = 0 ∧ m.insFronted = 0 ∧ m.buffer = 0 ∧ m.fundingCfg = fundingCfg := by
  rw [bind_ok_iff] at h
  obtain ⟨_, s0, hZ, h⟩ := h
  obtain ⟨_, hSp0, _, _, _, _, _, h64, _⟩ := zeroInit_all_zero_fields _ _ hv (by decide) hZ
  rw [bind_ok_iff] at h
  obtain ⟨_, s1, h1, h⟩ := h
  obtain ⟨r1, _⟩ := Market.read_after_set_magic _ _ _ _ hv h1
  have sp1 : s1.stackSp = s0.stackSp := by cases h1; rfl
  rw [bind_ok_iff] at h
  obtain ⟨_, s2, h2, h⟩ := h
  obtain ⟨r2, _⟩ := Market.read_after_set_status _ _ _ _ hv h2
  have sp2 : s2.stackSp = s1.stackSp := by cases h2; rfl
  rw [bind_ok_iff] at h
  obtain ⟨_, s3, h3, h⟩ := h
  obtain ⟨r3, _⟩ := Market.read_after_set_maxFrontBps _ _ _ _ hv h3
  have sp3 : s3.stackSp = s2.stackSp := by cases h3; rfl
  rw [bind_ok_iff] at h
  obtain ⟨_, s4, h4, h⟩ := h
  obtain ⟨r4, _⟩ := Market.read_after_set_marketId _ _ _ _ hv h4
  have sp4 : s4.stackSp = s3.stackSp := by cases h4; rfl
  rw [bind_ok_iff] at h
  obtain ⟨_, s5, h5, h⟩ := h
  have hW5 := StructMemWrites.pubkeyCopy (hNW32 hv Market.dexOff (by decide)) h5
  have r5 := market_frame_dex hv hW5
  have sp5 : s5.stackSp = s4.stackSp := pubkeyCopy_stackSp' h5
  rw [bind_ok_iff] at h
  obtain ⟨_, s6, h6, h⟩ := h
  have hW6 := StructMemWrites.pubkeyCopy (hNW32 hv Market.oracleAuthOff (by decide)) h6
  have r6 := market_frame_oracleAuth hv hW6
  have sp6 : s6.stackSp = s5.stackSp := pubkeyCopy_stackSp' h6
  rw [bind_ok_iff] at h
  obtain ⟨_, s7, h7, h⟩ := h
  obtain ⟨r7, _⟩ := Market.read_after_set_markPrice _ _ _ _ hv h7
  have sp7 : s7.stackSp = s6.stackSp := by cases h7; rfl
  have hSp7 : s7.stackSp = sD.stackSp := by rw [sp7, sp6, sp5, sp4, sp3, sp2, sp1, hSp0]
  rw [bind_ok_iff] at h
  obtain ⟨clk, sC, hC, h⟩ := h
  have hClk : getClockSlot s7 = .ok clk sC := (kernClock_iff clk s7 sC).mp hC
  have hWc := StructMemWrites.of_getClockSlot (base := mData) (allowed := []) (by rw [hSp7]; exact hLo)
    (by rw [hSp7]; exact hHi) hClk
  have rC : Market.read sC mData = Market.read s7 mData :=
    Market.read_eq_of_memStackOr hv hWc (fun _ _ ⟨g, hg, _⟩ => absurd hg (List.not_mem_nil))
  rw [bind_ok_iff] at h
  obtain ⟨_, s8, h8, h⟩ := h
  obtain ⟨r8, _⟩ := Market.read_after_set_lastOracleSlot _ _ _ _ hv h8
  rw [bind_ok_iff] at h
  obtain ⟨_, s9, h9, h⟩ := h
  obtain ⟨r9, _⟩ := Market.read_after_set_maxStaleness _ _ _ _ hv h9
  rw [bind_ok_iff] at h
  obtain ⟨_, s10, h10, h⟩ := h
  obtain ⟨r10, _⟩ := Market.read_after_set_imBps _ _ _ _ hv h10
  rw [bind_ok_iff] at h
  obtain ⟨_, s11, h11, h⟩ := h
  obtain ⟨r11, _⟩ := Market.read_after_set_mmBps _ _ _ _ hv h11
  rw [bind_ok_iff] at h
  obtain ⟨_, s12, h12, h⟩ := h
  obtain ⟨r12, _⟩ := Market.read_after_set_liqFeeBps _ _ _ _ hv h12
  rw [bind_ok_iff] at h
  obtain ⟨_, s13, h13, h⟩ := h
  obtain ⟨r13, _⟩ := Market.read_after_set_tradeFeeBps _ _ _ _ hv h13
  rw [bind_ok_iff] at h
  obtain ⟨_, s14, h14, h⟩ := h
  obtain ⟨r14, _⟩ := Market.read_after_set_maxMoveBps _ _ _ _ hv h14
  rw [bind_ok_iff] at h
  obtain ⟨_, s15, h15, h⟩ := h
  obtain ⟨r15, _⟩ := Market.read_after_set_maxOi _ _ _ _ hv h15
  rw [bind_ok_iff] at h
  obtain ⟨_, s16, h16, h⟩ := h
  obtain ⟨r16, _⟩ := Market.read_after_set_adlLong _ _ _ _ hv h16
  rw [bind_ok_iff] at h
  obtain ⟨_, s17, h17, h⟩ := h
  obtain ⟨r17, _⟩ := Market.read_after_set_adlShort _ _ _ _ hv h17
  rw [bind_ok_iff] at h
  obtain ⟨_, s18, h18, h⟩ := h
  obtain ⟨r18, _⟩ := Market.read_after_set_kLong _ _ _ _ hv h18
  rw [bind_ok_iff] at h
  obtain ⟨_, s19, h19, h⟩ := h
  obtain ⟨r19, _⟩ := Market.read_after_set_kShort _ _ _ _ hv h19
  rw [bind_ok_iff] at h
  obtain ⟨_, s20, h20, h⟩ := h
  obtain ⟨r20, _⟩ := Market.read_after_set_minMm _ _ _ _ hv h20
  obtain ⟨v1, v3, v4, hT⟩ := createMarket_tail hv h
  have z1 : (Market.read s0 mData).oiLong = 0 := h64 Market.oiLongOff (by decide)
  have z2 : (Market.read s0 mData).oiShort = 0 := h64 Market.oiShortOff (by decide)
  have z3 : (Market.read s0 mData).rawBasisLong = 0 := h64 Market.rawBasisLongOff (by decide)
  have z4 : (Market.read s0 mData).rawBasisShort = 0 := h64 Market.rawBasisShortOff (by decide)
  have z5 : (Market.read s0 mData).totalPosPnl = 0 := h64 Market.totalPosPnlOff (by decide)
  have z6 : (Market.read s0 mData).insurance = 0 := h64 Market.insuranceOff (by decide)
  have z7 : (Market.read s0 mData).insFronted = 0 := h64 Market.insFrontedOff (by decide)
  have z8 : (Market.read s0 mData).buffer = 0 := h64 Market.bufferOff (by decide)
  intro m
  have hm : m = Market.read s' mData := rfl
  rw [hm, hT, r20, r19, r18, r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, rC, r7, r6, r5, r4, r3, r2, r1]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    z1, z2, z3, z4, z5, z6, z7, z8, rfl⟩


private theorem k5_toNat (m : UInt64) (hm : m.toNat ≤ 1500) :
    (5 * m + (m * m * 12 + 9999) / 10000).toNat = k5MoveBps m.toNat := by
  unfold k5MoveBps
  have hmm : m.toNat * m.toNat ≤ 2250000 := Nat.mul_le_mul hm hm
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div]
  have h5 : (5 : UInt64).toNat = 5 := rfl
  have h12 : (12 : UInt64).toNat = 12 := rfl
  have h9 : (9999 : UInt64).toNat = 9999 := rfl
  have h10 : (10000 : UInt64).toNat = 10000 := rfl
  rw [h5, h12, h9, h10]
  generalize m.toNat * m.toNat = q at *
  simp (disch := omega) only [Nat.mod_eq_of_lt]

private theorem liq_toNat (m f : UInt64) (hm : m.toNat ≤ 1500) (hf : f.toNat ≤ 10000) :
    (f + (f * (5 * m + (m * m * 12 + 9999) / 10000) + 9999) / 10000).toNat =
      liqAtP5 m.toNat f.toNat := by
  unfold liqAtP5
  have hk := k5_toNat m hm
  have hkb : k5MoveBps m.toNat ≤ 10200 := by
    unfold k5MoveBps
    have hmm : m.toNat * m.toNat ≤ 2250000 := Nat.mul_le_mul hm hm
    omega
  have hfk : f.toNat * k5MoveBps m.toNat ≤ 10000 * 10200 := Nat.mul_le_mul hf hkb
  have h9 : (9999 : UInt64).toNat = 9999 := rfl
  have h10 : (10000 : UInt64).toNat = 10000 := rfl
  have h1 : (f * (5 * m + (m * m * 12 + 9999) / 10000)).toNat = f.toNat * k5MoveBps m.toNat := by
    rw [UInt64.toNat_mul, hk]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (f * (5 * m + (m * m * 12 + 9999) / 10000) + 9999).toNat =
      f.toNat * k5MoveBps m.toNat + 9999 := by
    rw [UInt64.toNat_add, h1, h9]; exact Nat.mod_eq_of_lt (by omega)
  have h3 : ((f * (5 * m + (m * m * 12 + 9999) / 10000) + 9999) / 10000).toNat =
      (f.toNat * k5MoveBps m.toNat + 9999) / 10000 := by
    rw [UInt64.toNat_div, h2, h10]
  rw [UInt64.toNat_add, h3]
  exact Nat.mod_eq_of_lt (by omega)


private theorem condLoad64 {c : Prop} [Decidable c] {p off v : UInt64} {s t : SvmState}
    (h : (if c then loadU64 p off else (pure 0 : SolanaM UInt64)) s = .ok v t) :
    t = s ∧ v = (if c then s.readU64 (p + off) else 0) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    have := (loadU64_ok_iff p off v s t).mp h
    exact ⟨this.2, this.1⟩
  · simp only [hc, ↓reduceIte] at h ⊢
    have := (pure_ok_iff _ _ _ _).mp h
    exact ⟨this.2, this.1⟩

private theorem condLoad16 {c : Prop} [Decidable c] {p off : UInt64} {v : UInt16} {s t : SvmState}
    (h : (if c then loadU16 p off else (pure 0 : SolanaM UInt16)) s = .ok v t) :
    t = s ∧ v = (if c then s.readU16 (p + off) else 0) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    have := (loadU16_ok_iff p off v s t).mp h
    exact ⟨this.2, this.1⟩
  · simp only [hc, ↓reduceIte] at h ⊢
    have := (pure_ok_iff _ _ _ _).mp h
    exact ⟨this.2, this.1⟩

private theorem tradeSplit {c : Prop} [Decidable c] {a : SolanaM Unit} {b : SolanaM Bool}
    {cc : Bool → SolanaM Unit} {β : Type} {jp : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (ha : PureM a) (hb : PureM b) (hcc : ∀ z, PureM (cc z))
    (h : (if c then (a >>= fun _ => b >>= fun z => cc z >>= fun r => jp r) else jp ()) s = .ok r s') :
    (c → a s = .ok () s ∧ ∃ z, b s = .ok z s ∧ cc z s = .ok () s) ∧ jp () s = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨ha', h⟩ := bind_pureM_unit_ok ha h
    obtain ⟨z, hz, h⟩ := bind_pureM_ok hb h
    obtain ⟨hcz, h⟩ := bind_pureM_unit_ok (hcc z) h
    exact ⟨fun _ => ⟨ha', z, hz, hcz⟩, h⟩
  · simp only [hc, ↓reduceIte] at h
    exact ⟨fun h' => absurd h' hc, h⟩

private theorem pureFundingCfg (cfg : UInt64) : PureM (Percolator.Core.Kernels.checkFundingCfg cfg) := by
  unfold Percolator.Core.Kernels.checkFundingCfg
  apply PureM.ite
  · intro _
    exact PureM.require _ _
  · intro _
    exact PureM.pure _

private theorem pureZeroKey' (p : Ptr) : PureM (Percolator.Core.Kernels.pubkeyIsZero p) := by
  unfold Percolator.Core.Kernels.pubkeyIsZero
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.pure _

set_option hygiene false in
macro "pReq " hx:ident : tactic =>
  `(tactic| (have key := bind_require_ok h; clear h; obtain ⟨$hx, h⟩ := key))

set_option hygiene false in
macro "pPureU " p:term : tactic =>
  `(tactic| (have key := bind_pureM_unit_ok $p h; clear h; obtain ⟨_, h⟩ := key))

/-- Every birth-checked parameter written to a freshly created market (`Op 2`). All value links are
to the instruction bytes (`ix.ptr + off`) read in the pre-execution state `s`. -/
def BirthRules (s : SvmState) (ix : LeanSVM.ByteSlice) (m : Market) : Prop :=
  m.markPrice = s.readU64 (ix.ptr + 1) ∧
  m.imBps = s.readU64 (ix.ptr + 9) ∧ m.mmBps = s.readU64 (ix.ptr + 17) ∧
  m.liqFeeBps = s.readU64 (ix.ptr + 25) ∧ m.tradeFeeBps = s.readU64 (ix.ptr + 33) ∧
  m.maxMoveBps = s.readU64 (ix.ptr + 41) ∧ m.maxOi = s.readU64 (ix.ptr + 49) ∧
  m.maxStaleness = s.readU64 (ix.ptr + 65) ∧ m.minMm = s.readU64 (ix.ptr + 73) ∧
  m.maxFrontBps = (if ix.len ≥ 123 then s.readU16 (ix.ptr + 121) else 0) ∧
  m.fundingCfg = (if ix.len ≥ 121 then s.readU64 (ix.ptr + 113) else 0) ∧
  0 < m.minMm.toNat ∧ m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
  0 < m.markPrice.toNat ∧ m.markPrice.toNat ≤ MAX_PRICE.toNat ∧
  1 ≤ m.maxStaleness.toNat ∧ m.maxStaleness.toNat ≤ MAX_STALENESS.toNat ∧
  0 < m.mmBps.toNat ∧ m.mmBps.toNat < m.imBps.toNat ∧ m.imBps.toNat ≤ BPS_DEN.toNat ∧
  m.liqFeeBps.toNat ≤ m.mmBps.toNat ∧ m.maxMoveBps.toNat ≤ 1500 ∧
  k5MoveBps m.maxMoveBps.toNat + liqAtP5 m.maxMoveBps.toNat m.liqFeeBps.toNat ≤ m.mmBps.toNat ∧
  m.mmBps.toNat + m.maxMoveBps.toNat ≤ m.imBps.toNat ∧
  m.tradeFeeBps.toNat ≤ 1000 ∧ (0 < m.tradeFeeBps.toNat → 113 ≤ ix.len.toNat) ∧
  0 < m.maxOi.toNat ∧ m.maxOi.toNat ≤ MAX_OI.toNat ∧
  m.magic = MAGIC_MARKET ∧ m.status = STATUS_ACTIVE ∧
  m.adlLong = ADL_ONE ∧ m.adlShort = ADL_ONE ∧ m.kLong = K_ZERO ∧ m.kShort = K_ZERO ∧
  m.oiLong = 0 ∧ m.oiShort = 0 ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0 ∧
  m.totalPosPnl = 0 ∧ m.insurance = 0 ∧ m.insFronted = 0 ∧ m.buffer = 0

/-- **F-09 (birth rules).** A successful compiled `handleCreateMarket` writes a market whose every
risk parameter equals its instruction bytes and satisfies every birth check, starting at
`ADL_ONE`/`STATUS_ACTIVE` with zero OI, raw basis, PnL, insurance, fronted and buffer. -/
theorem handleCreateMarket_birth_rules (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateMarket input s = .ok () s') :
    ∃ (dex mkt mint oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Lifecycle.CreateMarketAccs.unpack input s = .ok (dex, mkt, mint, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size →
        BirthRules s ix (Market.read s' (AccountView.dataPtr mkt))) := by
  unfold handleCreateMarket at h
  have key0 := bind_pureM_ok (createUnpack_pure input) h
  clear h
  obtain ⟨⟨dex, mkt, mint, oracleAuth, ix, progId⟩, hU, h⟩ := key0
  refine ⟨dex, mkt, mint, oracleAuth, ix, progId, hU, ?_⟩
  intro hv
  pReq hLen
  pPureU (PureM.requireWritable _ _)
  pPureU (pureMagic _ _ _ _ _)
  pPureU (pureFresh _ _ _)
  have key1 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨_, s1, hQ, h⟩ := key1
  have hs1 := ((Dex.require_quoteMint_ok_iff _ _ _ _ _).mp hQ).2
  rw [hs1] at h
  replace h := bind_loadU64_ok h
  replace h := bind_loadU64_ok h
  replace h := bind_loadU64_ok h
  replace h := bind_loadU64_ok h
  replace h := bind_loadU64_ok h
  replace h := bind_loadU64_ok h
  replace h := bind_loadU64_ok h
  replace h := bind_loadU64_ok h
  replace h := bind_loadU64_ok h
  have key2 := ifJp h
  clear h
  obtain ⟨fcfg, sa, hF, h⟩ := key2
  obtain ⟨hsa, hfcfg⟩ := condLoad64 hF
  rw [hsa] at h
  have key3 := ifJp h
  clear h
  obtain ⟨mfb, sb, hB, h⟩ := key3
  obtain ⟨hsb, hmfb⟩ := condLoad16 hB
  rw [hsb] at h
  pReq hMinMm
  pReq hFront
  have key4 := tradeSplit (PureM.require _ _) (pureZeroKey' _) (fun z => PureM.require _ _) h
  clear h
  obtain ⟨hTr, h⟩ := key4
  pReq hInit
  pReq hStale
  pReq hBps
  pReq hLiq
  have key5 := bind_checkedAdd64_ok h
  clear h
  obtain ⟨⟨hA1, hA1n⟩, h⟩ := key5
  have key6 := bind_checkedAdd64_ok h
  clear h
  obtain ⟨⟨hA2, hA2n⟩, h⟩ := key6
  pReq hCmp
  pReq hLim
  pPureU (pureFundingCfg _)
  have key7 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨initNot, sM, hMul, h⟩ := key7
  have hMulS := mulDiv64Ceil_ok_spec _ _ _ _ s sM (by omega) hMul
  pReq hNot
  have key8 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨mid, sG, hG, h⟩ := key8
  have hsG := ((Dex.get_nextMarketId_ok_iff _ _ _ _).mp hG).2
  rw [hsG] at h
  have key9 := bind_checkedAdd64_ok h
  clear h
  obtain ⟨_, h⟩ := key9
  have key10 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨_, sD, hSet, h⟩ := key10
  have spD : sD.stackSp = sM.stackSp := by cases hSet; rfl
  have hSpM : sM.stackSp = s.stackSp ∨ sM.stackSp = s.stackSp - 8 := hMulS.2.2.1
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLoD : 41 ≤ sD.stackSp.toNat := by
    rcases hSpM with hh | hh
    · rw [spD, hh]; omega
    · rw [spD, hh, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h8]; omega)), h8]; omega
  have hHiD : sD.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rcases hSpM with hh | hh
    · rw [spD, hh]; exact hHi
    · rw [spD, hh, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h8]; omega)), h8]; omega
  have hmid := createMarket_mid hv hLoD hHiD h
  obtain ⟨hmag, hst, hmf, _, hmp, hms, him, hmm, hlf, htf, hmv, hmo, hmn, hal, has, hkl, hks,
    hol, hos, hrl, hrs, hpp, hin, hif, hbf, hfc⟩ := hmid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hMinMm hFront hInit hStale hBps hLiq hCmp hLim
  have hB10000 : BPS_DEN.toNat = 10000 := rfl
  have hMinMm' := UInt64.lt_iff_toNat_lt.mp hMinMm
  have hFront' : mfb.toNat ≤ BPS_DEN.toNat := by
    have := UInt64.le_iff_toNat_le.mp hFront
    rwa [UInt16.toNat_toUInt64] at this
  have hP1 := UInt64.lt_iff_toNat_lt.mp hInit.1
  have hP2 := UInt64.le_iff_toNat_le.mp hInit.2
  have hS1 := UInt64.le_iff_toNat_le.mp hStale.1
  have hS2 := UInt64.le_iff_toNat_le.mp hStale.2
  have hB1 := UInt64.lt_iff_toNat_lt.mp hBps.1.1
  have hB2 := UInt64.lt_iff_toNat_lt.mp hBps.1.2
  have hB3 := UInt64.le_iff_toNat_le.mp hBps.2
  have hL1 := UInt64.le_iff_toNat_le.mp hLiq.1
  have hL2 := UInt64.le_iff_toNat_le.mp hLiq.2
  have hC1 := UInt64.le_iff_toNat_le.mp hCmp.1
  have hC2 := UInt64.le_iff_toNat_le.mp hCmp.2
  have hT1 := UInt64.le_iff_toNat_le.mp hLim.1.1
  have hT2 := UInt64.lt_iff_toNat_lt.mp hLim.1.2
  have hT3 := UInt64.le_iff_toNat_le.mp hLim.2
  have h1500 : (1500 : UInt64).toNat = 1500 := rfl
  have h1000 : (1000 : UInt64).toNat = 1000 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hk5 := k5_toNat (s.readU64 (ix.ptr + 41)) (by rw [← h1500]; exact hL2)
  have hlq := liq_toNat (s.readU64 (ix.ptr + 41)) (s.readU64 (ix.ptr + 25)) (by rw [← h1500]; exact hL2)
    (by omega)
  have hCmp1 : k5MoveBps (s.readU64 (ix.ptr + 41)).toNat +
      liqAtP5 (s.readU64 (ix.ptr + 41)).toNat (s.readU64 (ix.ptr + 25)).toNat ≤
      (s.readU64 (ix.ptr + 17)).toNat := by
    rw [← hk5, ← hlq, ← hA1n]; exact hC1
  have hTrade : 0 < (s.readU64 (ix.ptr + 33)).toNat → 113 ≤ ix.len.toNat := by
    intro hpos
    have hgt : s.readU64 (ix.ptr + 33) > 0 := UInt64.lt_iff_toNat_lt.mpr (by rw [h0]; exact hpos)
    obtain ⟨hr, _⟩ := (require_ok_iff _ _ _ _ _).mp (hTr hgt).1
    have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hr)
    have h113 : (113 : UInt64).toNat = 113 := rfl
    rw [h113] at this; exact this
  unfold BirthRules
  rw [hmp, him, hmm, hlf, htf, hmv, hmo, hms, hmn, hmf, hfc, hmag, hst, hal, has, hkl, hks, hol,
    hos, hrl, hrs, hpp, hin, hif, hbf, hmfb, hfcfg]
  rw [h0] at hMinMm' hP1 hB1 hT2
  rw [h1] at hS1
  rw [h1500] at hL2
  rw [h1000] at hT1
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hMinMm', ?_, hP1, hP2, hS1, hS2, hB1, hB2,
    hB3, hL1, hL2, hCmp1, ?_, hT1, hTrade, hT2, hT3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩
  · rw [← hmfb]; exact hFront'
  · rw [← hA2n]; exact hC2

/-! ## Section F-09b: `handleUpdateOracle` funding, snap and `k` direction -/

/-- The compiled `(netLong, netDelta)` of `handleUpdateOracle` (price move combined with funding). -/
def oracleNet (newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 : UInt64) : Bool × UInt64 :=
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

/-- Exact `kLong`/`kShort` effect of the single combined `applySidePay` call of `handleUpdateOracle`:
nothing moves when `netDelta = 0`; otherwise the net winner side gains `gainK` and the loser side
is debited `lossK`. -/
def KUpdate (pre : Market) (netLong : Bool) (netDelta kL kS : UInt64) : Prop :=
  (netDelta = 0 → kL = pre.kLong ∧ kS = pre.kShort) ∧
  (netDelta ≠ 0 → netLong = true →
    kL.toNat = pre.kLong.toNat +
        gainK pre.oiLong.toNat pre.rawBasisLong.toNat (netDelta.toNat * K_SCALE.toNat) ∧
      kS.toNat = pre.kShort.toNat -
        lossK pre.oiShort.toNat pre.rawBasisShort.toNat (netDelta.toNat * K_SCALE.toNat) ∧
      lossK pre.oiShort.toNat pre.rawBasisShort.toNat (netDelta.toNat * K_SCALE.toNat) ≤
        pre.kShort.toNat) ∧
  (netDelta ≠ 0 → netLong = false →
    kS.toNat = pre.kShort.toNat +
        gainK pre.oiShort.toNat pre.rawBasisShort.toNat (netDelta.toNat * K_SCALE.toNat) ∧
      kL.toNat = pre.kLong.toNat -
        lossK pre.oiLong.toNat pre.rawBasisLong.toNat (netDelta.toNat * K_SCALE.toNat) ∧
      lossK pre.oiLong.toNat pre.rawBasisLong.toNat (netDelta.toNat * K_SCALE.toNat) ≤
        pre.kLong.toNat)

private theorem orc_shr1_le (x : UInt64) : x >>> 1 ≤ x := by
  apply UInt64.le_iff_toNat_le.mpr
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_self _ _

private theorem orc_unpack_pure (input : Ptr) : PureM (Lifecycle.UpdateOracleAccs.unpack input) := by
  unfold Lifecycle.UpdateOracleAccs.unpack
  refine PureM.bind ?_ ?_
  · unfold LeanSVM.Verify.unpack2
    exact PureM.parseStrict2 input _
  · intro x; exact PureM.pure x

private theorem orc_signer_pure (acc : AccountView) : PureM (AccountView.requireSigner acc) := by
  unfold AccountView.requireSigner
  exact PureM.bind (PureM.isSigner acc) fun _ => PureM.require _ _

private theorem orc_writable_pure (acc : AccountView) : PureM (AccountView.requireWritable acc) := by
  unfold AccountView.requireWritable
  exact PureM.bind (PureM.isWritable acc) fun _ => PureM.require _ _

private theorem orc_clock_keep (mData slot : UInt64) (s s' : SvmState)
    (hv : SpanValid mData Market.size)
    (hLo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNe : s.stackSp - 40 ≠ 0)
    (h : Percolator.Core.Kernels.getClockSlot s = .ok slot s') :
    slot = s.slot ∧ Market.read s' mData = Market.read s mData ∧
    s'.stackSp.toNat = s.stackSp.toNat - 40 ∧ s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  have hG : getClockSlot s = .ok slot s' := (kernClock_iff slot s s').mp h
  rcases getClockSlot_ok_spec slot s s' hLo hNe hG with ⟨hSlot, hSp, hMem⟩
  have hsub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h40]; exact hLo)), h40]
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
  refine ⟨hSlot, hRead, ?_, ?_, ?_⟩
  · rw [hSp, hsub]
  · rw [hSp, hsub]; omega
  · intro x hx
    apply hMem x
    intro hin
    unfold inSpan at hin
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [h40] at hin
    have hxSp : s.stackSp.toNat ≤ x.toNat := Nat.le_trans hHi hx
    have hlt : x.toNat < (s.stackSp - 40).toNat + 40 := hin.2
    rw [hsub] at hlt
    omega

private def orcPrice (mData : Ptr) (newPrice oldPrice diff : UInt64) (fundSign : UInt8)
    (fundE6 curSlot : UInt64) : SolanaM Unit := do
  let (netLong, netDelta) : Bool × UInt64 := oracleNet newPrice oldPrice diff fundSign fundE6
  if netDelta > 0 then
    applySidePay mData netLong netDelta
  Market.set_markPrice mData newPrice
  Market.set_lastOracleSlot mData curSlot

private def orcJoin (mData : Ptr) (newPrice oldPrice diff : UInt64) (fundSign : UInt8)
    (fundE6 oiL oiS curSlot : UInt64) : SolanaM Unit := do
  let maxOiCur := if oiL > oiS then oiL else oiS
  if maxOiCur > 0 then
    let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
    SolanaM.require (decide (curNot ≤ MAX_MKT_NOTIONAL)) PErr.oiLimitExceeded
  orcPrice mData newPrice oldPrice diff fundSign fundE6 curSlot

private def orcEmpty (mData : Ptr)
    (newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 oiL oiS curSlot : UInt64) :
    SolanaM Unit := do
  SolanaM.require (fundSign == 0 && fundE6 == 0) PErr.oracleClamp
  orcJoin mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot

private def orcLoaded (mData : Ptr)
    (newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 oiL oiS curSlot lastSlot : UInt64) :
    SolanaM Unit := do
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
  orcJoin mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot

private theorem orc_sets (mData newPrice curSlot : UInt64) (base : Market) (s s' : SvmState)
    (hv : SpanValid mData Market.size) (hRead : Market.read s mData = base)
    (h : (Market.set_markPrice mData newPrice >>= fun _ => Market.set_lastOracleSlot mData curSlot) s
        = .ok () s') :
    Market.read s' mData = { base with markPrice := newPrice, lastOracleSlot := curSlot } := by
  rw [bind_ok_iff] at h
  rcases h with ⟨_, s1, hM, hS⟩
  rcases Market.read_after_set_markPrice mData newPrice s s1 hv hM with ⟨hM', _⟩
  rcases Market.read_after_set_lastOracleSlot mData curSlot s1 s' hv hS with ⟨hS', _⟩
  rw [hS', hM', hRead]

private theorem orc_rec_of_frame {pre post : Market}
    (h : { post with kLong := pre.kLong, kShort := pre.kShort } = pre) :
    post = { pre with kLong := post.kLong, kShort := post.kShort } := by
  rw [← h]

private theorem orc_price_ok (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8)
    (fundE6 curSlot : UInt64) (base : Market) (s s' : SvmState) (hv : SpanValid mData Market.size)
    (hLo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRead : Market.read s mData = base)
    (h : orcPrice mData newPrice oldPrice diff fundSign fundE6 curSlot s = .ok () s') :
    ∃ kL kS, Market.read s' mData =
      { base with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } ∧
      KUpdate base (oracleNet newPrice oldPrice diff fundSign fundE6).1
        (oracleNet newPrice oldPrice diff fundSign fundE6).2 kL kS := by
  unfold orcPrice at h
  dsimp only at h
  generalize hNet : oracleNet newPrice oldPrice diff fundSign fundE6 = net at h ⊢
  rcases net with ⟨netLong, netDelta⟩
  dsimp only at h ⊢
  by_cases hn : netDelta > 0
  · simp only [hn, ↓reduceIte] at h
    rw [bind_ok_iff] at h
    rcases h with ⟨_, s1, hSide, h⟩
    have hZ : netDelta ≠ 0 := by intro hz; rw [hz] at hn; exact UInt64.lt_irrefl _ hn
    cases netLong
    · obtain ⟨_, hKS, _, hKL, hKSle, hFr, _, _⟩ :=
        applySidePay_short_exact mData netDelta s s1 hv (by omega) hHi hZ hSide
      rw [hRead] at hKL hKS hKSle hFr
      have hRead1 : Market.read s1 mData = { base with
          kLong := (Market.read s1 mData).kLong, kShort := (Market.read s1 mData).kShort } :=
        orc_rec_of_frame hFr
      have hS := orc_sets mData newPrice curSlot _ s1 s' hv rfl h
      refine ⟨(Market.read s1 mData).kLong, (Market.read s1 mData).kShort, ?_, ?_⟩
      · rw [hS, hRead1]
      · refine ⟨fun h0 => absurd h0 hZ, fun _ hb => absurd hb (by decide), fun _ _ => ?_⟩
        exact ⟨hKS, hKL, hKSle⟩
    · obtain ⟨_, hKL, _, hKS, hKSle, hFr, _, _⟩ :=
        applySidePay_long_exact mData netDelta s s1 hv (by omega) hHi hZ hSide
      rw [hRead] at hKL hKS hKSle hFr
      have hRead1 : Market.read s1 mData = { base with
          kLong := (Market.read s1 mData).kLong, kShort := (Market.read s1 mData).kShort } :=
        orc_rec_of_frame hFr
      have hS := orc_sets mData newPrice curSlot _ s1 s' hv rfl h
      refine ⟨(Market.read s1 mData).kLong, (Market.read s1 mData).kShort, ?_, ?_⟩
      · rw [hS, hRead1]
      · refine ⟨fun h0 => absurd h0 hZ, fun _ _ => ?_, fun _ hb => absurd hb (by decide)⟩
        exact ⟨hKL, hKS, hKSle⟩
  · simp only [hn, ↓reduceIte] at h
    have hS := orc_sets mData newPrice curSlot base s s' hv hRead h
    have hz : netDelta = 0 := by
      apply UInt64.toNat_inj.mp
      have h2 := UInt64.lt_iff_toNat_lt (a := 0) (b := netDelta)
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [h0] at h2
      have : ¬ 0 < netDelta.toNat := fun hh => hn (h2.mpr hh)
      rw [h0]; omega
    exact ⟨base.kLong, base.kShort, hS,
      fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hz h0, fun h0 => absurd hz h0⟩
private theorem orc_join_ok (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8)
    (fundE6 oiL oiS curSlot : UInt64) (base : Market) (s s' : SvmState)
    (hv : SpanValid mData Market.size)
    (hLo : 48 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRead : Market.read s mData = base)
    (h : orcJoin mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot s = .ok () s') :
    ∃ kL kS, Market.read s' mData =
      { base with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } ∧
      KUpdate base (oracleNet newPrice oldPrice diff fundSign fundE6).1
        (oracleNet newPrice oldPrice diff fundSign fundE6).2 kL kS := by
  unfold orcJoin at h
  dsimp only at h
  by_cases ho : (if oiL > oiS then oiL else oiS) > 0
  · simp only [ho, ↓reduceIte] at h
    rw [bind_ok_iff] at h
    rcases h with ⟨curNot, s1, hCeil, h⟩
    have ⟨hR, hHi1, hBk, _⟩ :=
      ceil_keep mData (if oiL > oiS then oiL else oiS) newPrice POS_SCALE curNot s s1 hv (by omega)
        hHi hCeil
    rw [bind_ok_iff] at h
    rcases h with ⟨_, s2, hReq, h⟩
    have hs2 : s2 = s1 := (require_ok_iff _ _ () s1 s2).mp hReq |>.2
    cases hs2
    have hRead1 : Market.read s1 mData = base := by rw [hR, hRead]
    exact orc_price_ok mData newPrice oldPrice diff fundSign fundE6 curSlot base s1 s' hv
      (by omega) hHi1 hRead1 h
  · simp only [ho, ↓reduceIte] at h
    exact orc_price_ok mData newPrice oldPrice diff fundSign fundE6 curSlot base s s' hv
      (by omega) hHi hRead h

private theorem orc_empty_ok
    (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 oiL oiS curSlot : UInt64)
    (pre : Market) (s s' : SvmState) (hv : SpanValid mData Market.size)
    (hLo : 48 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRead : Market.read s mData = pre)
    (h : orcEmpty mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot s = .ok () s') :
    fundSign = 0 ∧ fundE6 = 0 ∧ ∃ kL kS, Market.read s' mData =
      { pre with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } ∧
      KUpdate pre (oracleNet newPrice oldPrice diff fundSign fundE6).1
        (oracleNet newPrice oldPrice diff fundSign fundE6).2 kL kS := by
  unfold orcEmpty at h
  rcases bind_require_ok h with ⟨hz, h⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  exact ⟨hz.1, hz.2, orc_join_ok mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot pre s s' hv
    hLo hHi hRead h⟩

private theorem orc_cap_le (mfd rb f : UInt64) (h : f ≤ (if mfd < rb then mfd else rb)) : f ≤ rb := by
  by_cases hc : mfd < rb
  · rw [ite_eq_left hc] at h
    exact UInt64.le_iff_toNat_le.mpr (by
      have := UInt64.le_iff_toNat_le.mp h
      have := UInt64.lt_iff_toNat_lt.mp hc
      omega)
  · rw [ite_eq_right hc] at h; exact h

private theorem orc_loaded_ok
    (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 oiL oiS curSlot lastSlot : UInt64)
    (pre : Market) (s s' : SvmState) (hv : SpanValid mData Market.size)
    (hLo : 64 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRead : Market.read s mData = pre)
    (hOld : oldPrice = pre.markPrice) (hLast : lastSlot = pre.lastOracleSlot)
    (h : orcLoaded mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot lastSlot s = .ok () s') :
    (∃ kL kS, Market.read s' mData =
        { pre with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } ∧
      KUpdate pre (oracleNet newPrice oldPrice diff fundSign fundE6).1
        (oracleNet newPrice oldPrice diff fundSign fundE6).2 kL kS) ∧
    diff.toNat + fundE6.toNat ≤ pre.markPrice.toNat *
      (if curSlot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
        else pre.maxMoveBps).toNat / BPS_DEN.toNat ∧
    (pre.fundingCfg = 0 → fundSign = 0 ∧ fundE6 = 0) ∧
    (pre.fundingCfg ≠ 0 → fundSign ≤ 1) := by
  unfold orcLoaded at h
  dsimp only at h
  simp only [Market.get_maxMoveBps] at h
  rcases bind_pureM_ok (PureM.loadU64 mData Market.maxMoveBpsOff) h with ⟨raw, hRawOk, h⟩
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
  have hQ' : maxAllowed.toNat = pre.markPrice.toNat * eff.toNat / BPS_DEN.toNat := by
    rw [hQ, hOld, hEffM]
  have hRead1 : Market.read s1 mData = pre := by rw [hR1, hRead]
  have hLo1 : 56 ≤ s1.stackSp.toNat := by omega
  simp only [Market.get_fundingCfg] at h
  rcases bind_pureM_ok (PureM.loadU64 mData Market.fundingCfgOff) h with ⟨fcfg, hFc, h⟩
  have hFcV : fcfg = pre.fundingCfg := by
    have h1 : fcfg = (Market.read s1 mData).fundingCfg := by
      have := (loadU64_ok_iff mData Market.fundingCfgOff fcfg s1 s1).mp hFc
      simpa [Market.read] using this.1
    simpa [hRead1] using h1
  have hJoin (t : SvmState) (hLt : 48 ≤ t.stackSp.toNat)
      (hHit : t.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hRt : Market.read t mData = pre)
      (hJ : orcJoin mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot t = .ok () s') :
      ∃ kL kS, Market.read s' mData =
        { pre with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } ∧
      KUpdate pre (oracleNet newPrice oldPrice diff fundSign fundE6).1
        (oracleNet newPrice oldPrice diff fundSign fundE6).2 kL kS :=
    orc_join_ok mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot pre t s' hv hLt hHit hRt hJ
  by_cases hz : (fcfg == 0) = true
  · simp only [hz, ↓reduceIte] at h
    rcases bind_require_ok h with ⟨hq, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    refine ⟨hJoin s1 (by omega) hHi1 hRead1 h, ?_, fun _ => hq, ?_⟩
    · rw [hq.2, ← hQ']
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [h0]; omega
    · intro hne
      exact absurd (by rw [← hFcV]; exact beq_iff_eq.mp hz) hne
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    have hFcNe : pre.fundingCfg ≠ 0 := by
      intro h0; apply hz; rw [hFcV, h0]; rfl
    by_cases hz2 :
        ((if curSlot - lastSlot < SLOTS_PER_8H * 10 then curSlot - lastSlot else SLOTS_PER_8H * 10) == 0 ||
            (maxAllowed - diff) == 0) = true
    · simp only [hz2, ↓reduceIte] at h
      have h0 := bind_pure_ok h
      rcases bind_require_ok h0 with ⟨hq, h⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      have hle := orc_cap_le _ _ _ hq.2
      have hle' := UInt64.le_iff_toNat_le.mp hle
      have hsub : (maxAllowed - diff).toNat = maxAllowed.toNat - diff.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hNat)
      rw [hsub] at hle'
      refine ⟨hJoin s1 (by omega) hHi1 hRead1 h, ?_, fun h0 => absurd h0 hFcNe, fun _ => hq.1⟩
      rw [← hQ']; omega
    · simp only [hz2, Bool.false_eq_true, ↓reduceIte] at h
      rw [bind_ok_iff] at h
      rcases h with ⟨maxFundDelta, s2, hMul2, h⟩
      have ⟨hR2, hHi2, hBk2, _⟩ :=
        mul_keep mData _ _ _ maxFundDelta s1 s2 hv (by omega) hHi1 hMul2
      rcases bind_require_ok h with ⟨hq, h⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      have hle := orc_cap_le _ _ _ hq.2
      have hle' := UInt64.le_iff_toNat_le.mp hle
      have hsub : (maxAllowed - diff).toNat = maxAllowed.toNat - diff.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hNat)
      rw [hsub] at hle'
      have hRead2 : Market.read s2 mData = pre := by rw [hR2, hRead1]
      have hLo2 : 48 ≤ s2.stackSp.toNat := by omega
      refine ⟨hJoin s2 hLo2 hHi2 hRead2 h, ?_, fun h0 => absurd h0 hFcNe, fun _ => hq.1⟩
      rw [← hQ']; omega
private theorem orc_sub_ne_of_lt {a b : UInt64} (h : a < b) : b - a ≠ 0 := by
  intro hz
  have hlt : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp h
  have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt)
  have hsub : (b - a).toNat = b.toNat - a.toNat := UInt64.toNat_sub_of_le _ _ hle
  have hz0 : (0 : UInt64).toNat = 0 := rfl
  rw [hz, hz0] at hsub
  omega

/-- Every funding / snap / `k`-direction fact of a successful oracle step (`Op 4`), in terms of the
pre-state market `pre`, the post-state market `post` and the instruction bytes. -/
def OracleRules (s : SvmState) (ix : LeanSVM.ByteSlice) (pre post : Market) : Prop :=
  pre.lastOracleSlot < s.slot ∧
  0 < (s.readU64 (ix.ptr + 1)).toNat ∧ s.readU64 (ix.ptr + 1) ≤ MAX_PRICE ∧
  post.markPrice = s.readU64 (ix.ptr + 1) ∧ post.lastOracleSlot = s.slot ∧
  -- (c) an empty market (all four OI / raw-basis counters zero) takes any price, with zero funding
  ((pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0) →
    s.readU8 (ix.ptr + 9) = 0 ∧ s.readU64 (ix.ptr + 10) = 0) ∧
  -- (b) funding disabled ⇒ zero funding
  (pre.fundingCfg = 0 → s.readU8 (ix.ptr + 9) = 0 ∧ s.readU64 (ix.ptr + 10) = 0) ∧
  -- (a) combined price + funding cap on every non-empty market
  (¬ (pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0) →
    (if s.readU64 (ix.ptr + 1) ≥ pre.markPrice then s.readU64 (ix.ptr + 1) - pre.markPrice
      else pre.markPrice - s.readU64 (ix.ptr + 1)).toNat + (s.readU64 (ix.ptr + 10)).toNat ≤
      pre.markPrice.toNat *
        (if s.slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
          else pre.maxMoveBps).toNat / BPS_DEN.toNat ∧
    (pre.fundingCfg ≠ 0 → s.readU8 (ix.ptr + 9) ≤ 1)) ∧
  -- (d) `k` update direction / exact amounts
  KUpdate pre
    (oracleNet (s.readU64 (ix.ptr + 1)) pre.markPrice
      (if s.readU64 (ix.ptr + 1) ≥ pre.markPrice then s.readU64 (ix.ptr + 1) - pre.markPrice
        else pre.markPrice - s.readU64 (ix.ptr + 1))
      (s.readU8 (ix.ptr + 9)) (s.readU64 (ix.ptr + 10))).1
    (oracleNet (s.readU64 (ix.ptr + 1)) pre.markPrice
      (if s.readU64 (ix.ptr + 1) ≥ pre.markPrice then s.readU64 (ix.ptr + 1) - pre.markPrice
        else pre.markPrice - s.readU64 (ix.ptr + 1))
      (s.readU8 (ix.ptr + 9)) (s.readU64 (ix.ptr + 10))).2
    post.kLong post.kShort ∧
  -- everything else is untouched
  { post with
      kLong := pre.kLong, kShort := pre.kShort, markPrice := pre.markPrice,
      lastOracleSlot := pre.lastOracleSlot } = pre

private theorem orc_above64 {sA sB : SvmState} {base sz off : UInt64} (hv : SpanValid base sz)
    (hfit : off.toNat + 8 ≤ sz.toNat)
    (hA : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sB.mem x = sA.mem x) :
    sB.readU64 (base + off) = sA.readU64 (base + off) := by
  obtain ⟨_, hnw, hhi⟩ := hv.field_noWrap (w := 8) hfit
  exact readU64_eq_of_memEqRange hnw (fun x hx => hA x (by unfold inSpan at hx; omega))

private theorem orc_above8 {sA sB : SvmState} {base sz off : UInt64} (hv : SpanValid base sz)
    (hfit : off.toNat + 1 ≤ sz.toNat)
    (hA : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sB.mem x = sA.mem x) :
    sB.readU8 (base + off) = sA.readU8 (base + off) := by
  obtain ⟨_, hnw, hhi⟩ := hv.field_noWrap (w := 1) hfit
  exact readU8_eq_of_memEqRange (fun x hx => hA x (by unfold inSpan at hx; omega))
/-- **F-09 (oracle funding & snap).** A successful compiled `handleUpdateOracle` caps price move plus
funding by the clamp, forces zero funding when funding is disabled or the market is empty, snaps the
mark to `newPrice`, and moves `kLong`/`kShort` exactly as the single combined `applySidePay` does. -/
theorem handleUpdateOracle_funding_and_snap (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNe : s.stackSp - 40 ≠ 0)
    (h : handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size → SpanValid ix.ptr ix.len →
        OracleRules s ix (Market.read s (AccountView.dataPtr mkt))
          (Market.read s' (AccountView.dataPtr mkt))) := by
  unfold handleUpdateOracle at h
  rcases bind_pureM_ok (orc_unpack_pure input) h with ⟨tup, hUn, h⟩
  rcases tup with ⟨mkt, oracleAuth, ix, progId⟩
  refine ⟨mkt, oracleAuth, ix, progId, hUn, ?_⟩
  intro hv hix
  rcases bind_pureM_unit_ok (PureM.require (decide (ix.len ≥ 18)) _) h with ⟨hLen, h⟩
  rcases bind_pureM_unit_ok (orc_signer_pure oracleAuth) h with ⟨_, h⟩
  rcases bind_pureM_unit_ok (orc_writable_pure mkt) h with ⟨_, h⟩
  rcases bind_pureM_unit_ok (pureMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic) h with
    ⟨_, h⟩
  simp only [Market.get_status] at h
  rcases bind_pureM_ok (PureM.loadU8 (AccountView.dataPtr mkt) Market.statusOff) h with ⟨_, _, h⟩
  rcases bind_pureM_unit_ok (PureM.require _ _) h with ⟨_, h⟩
  simp only [Market.require_oracleAuth] at h
  rcases bind_pureM_unit_ok (PureM.requireKeyEq (AccountView.dataPtr mkt + Market.oracleAuthOff)
      (AccountView.keyPtr oracleAuth) _) h with ⟨_, h⟩
  have hLen18 : 18 ≤ ix.len.toNat := by
    have hq := (require_ok_iff _ _ _ _ _).mp hLen
    have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hq.1)
    have h18 : (18 : UInt64).toNat = 18 := rfl
    rwa [h18] at this
  let mData := AccountView.dataPtr mkt
  rw [bind_ok_iff] at h
  rcases h with ⟨curSlot, s1, hClk, h⟩
  have ⟨hSlot, hRd, hSp1, hHi1, hAb⟩ :=
    orc_clock_keep mData curSlot s s1 hv (by omega) hHi hNe hClk
  simp only [Market.get_lastOracleSlot] at h
  rcases bind_pureM_ok (PureM.loadU64 mData Market.lastOracleSlotOff) h with
    ⟨lastSlot, hLast, h⟩
  rcases bind_require_ok h with ⟨hGtB, h⟩
  have hGt : lastSlot < curSlot := of_decide_eq_true hGtB
  rcases bind_pureM_ok (PureM.loadU64 ix.ptr 1) h with ⟨newPrice, hNP, h⟩
  rcases bind_pureM_ok (PureM.loadU8 ix.ptr 9) h with ⟨fundSign, hFS, h⟩
  rcases bind_pureM_ok (PureM.loadU64 ix.ptr 10) h with ⟨fundE6, hFE, h⟩
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have h10 : (10 : UInt64).toNat = 10 := rfl
  have hNPv : newPrice = s.readU64 (ix.ptr + 1) := by
    have := ((loadU64_ok_iff ix.ptr 1 newPrice s1 s1).mp hNP).1
    rw [this]; exact orc_above64 hix (by rw [h1]; omega) hAb
  have hFSv : fundSign = s.readU8 (ix.ptr + 9) := by
    have := ((loadU8_ok_iff ix.ptr 9 fundSign s1 s1).mp hFS).1
    rw [this]; exact orc_above8 hix (by rw [h9]; omega) hAb
  have hFEv : fundE6 = s.readU64 (ix.ptr + 10) := by
    have := ((loadU64_ok_iff ix.ptr 10 fundE6 s1 s1).mp hFE).1
    rw [this]; exact orc_above64 hix (by rw [h10]; omega) hAb
  rcases bind_require_ok h with ⟨hPr, h⟩
  have hPrice : 0 < newPrice ∧ newPrice ≤ MAX_PRICE := by
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hPr
  simp only [Market.get_markPrice, Market.get_oiLong, Market.get_oiShort,
    Market.get_rawBasisLong, Market.get_rawBasisShort] at h
  rcases bind_pureM_ok (PureM.loadU64 mData Market.markPriceOff) h with ⟨oldPrice, hOldOk, h⟩
  rcases bind_pureM_ok (PureM.loadU64 mData Market.oiLongOff) h with ⟨oiL, hOiL, h⟩
  rcases bind_pureM_ok (PureM.loadU64 mData Market.oiShortOff) h with ⟨oiS, hOiS, h⟩
  rcases bind_pureM_ok (PureM.loadU64 mData Market.rawBasisLongOff) h with ⟨rL, hRL, h⟩
  rcases bind_pureM_ok (PureM.loadU64 mData Market.rawBasisShortOff) h with ⟨rS, hRS, h⟩
  have hOld : oldPrice = (Market.read s mData).markPrice := by
    have h1 : oldPrice = (Market.read s1 mData).markPrice := by
      have := (loadU64_ok_iff mData Market.markPriceOff oldPrice s1 s1).mp hOldOk
      simpa [Market.read] using this.1
    simpa [hRd] using h1
  have hOiLv : oiL = (Market.read s mData).oiLong := by
    have h1 : oiL = (Market.read s1 mData).oiLong := by
      have := (loadU64_ok_iff mData Market.oiLongOff oiL s1 s1).mp hOiL
      simpa [Market.read] using this.1
    simpa [hRd] using h1
  have hOiSv : oiS = (Market.read s mData).oiShort := by
    have h1 : oiS = (Market.read s1 mData).oiShort := by
      have := (loadU64_ok_iff mData Market.oiShortOff oiS s1 s1).mp hOiS
      simpa [Market.read] using this.1
    simpa [hRd] using h1
  have hRLv : rL = (Market.read s mData).rawBasisLong := by
    have h1 : rL = (Market.read s1 mData).rawBasisLong := by
      have := (loadU64_ok_iff mData Market.rawBasisLongOff rL s1 s1).mp hRL
      simpa [Market.read] using this.1
    simpa [hRd] using h1
  have hRSv : rS = (Market.read s mData).rawBasisShort := by
    have h1 : rS = (Market.read s1 mData).rawBasisShort := by
      have := (loadU64_ok_iff mData Market.rawBasisShortOff rS s1 s1).mp hRS
      simpa [Market.read] using this.1
    simpa [hRd] using h1
  have hLastV : lastSlot = (Market.read s mData).lastOracleSlot := by
    have h1 : lastSlot = (Market.read s1 mData).lastOracleSlot := by
      have := (loadU64_ok_iff mData Market.lastOracleSlotOff lastSlot s1 s1).mp hLast
      simpa [Market.read] using this.1
    simpa [hRd] using h1
  let pre := Market.read s mData
  let diff : UInt64 := if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice
  let isEmpty : Bool := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
  have hTail :
      (if isEmpty = true then
          orcEmpty mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot
        else
          orcLoaded mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot lastSlot) s1
        = .ok () s' := by
    simpa [orcEmpty, orcLoaded, orcJoin, orcPrice, oracleNet, isEmpty, diff] using h
  have hGtS : pre.lastOracleSlot < s.slot := by
    rw [hLastV, hSlot] at hGt
    exact hGt
  have hPre : Market.read s1 mData = pre := hRd
  have hSemp : isEmpty = true ↔ (pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧
      pre.rawBasisShort = 0) := by
    simp only [isEmpty, Bool.and_eq_true, beq_iff_eq]
    rw [hOiLv, hOiSv, hRLv, hRSv]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩; exact ⟨ha, hb, hc, hd⟩
    · rintro ⟨ha, hb, hc, hd⟩; exact ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  have hOldPre : oldPrice = pre.markPrice := hOld
  have hDiff : diff = (if newPrice ≥ pre.markPrice then newPrice - pre.markPrice
      else pre.markPrice - newPrice) := by
    simp only [diff, hOldPre]
  have hPriceP : 0 < newPrice.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp hPrice.1
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rwa [h0] at this
  unfold OracleRules
  rw [← hNPv, ← hFSv, ← hFEv, ← hDiff]
  by_cases hEm : isEmpty = true
  · simp only [hEm, ↓reduceIte] at hTail
    obtain ⟨hs0, he0, kL, kS, hPost, hK⟩ :=
      orc_empty_ok mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot pre s1 s' hv
        (by omega) hHi1 hPre hTail
    have hPostS : Market.read s' mData =
        { pre with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := s.slot } := by
      rw [hSlot] at hPost; exact hPost
    have hZed := hSemp.mp hEm
    rw [hOldPre] at hK
    refine ⟨hGtS, hPriceP, hPrice.2, by rw [hPostS], by rw [hPostS], fun _ => ⟨hs0, he0⟩,
      fun _ => ⟨hs0, he0⟩, fun hn => absurd hZed hn, ?_, by rw [hPostS]⟩
    rw [hPostS]; exact hK
  · simp only [hEm, Bool.false_eq_true, ↓reduceIte] at hTail
    obtain ⟨⟨kL, kS, hPost, hK⟩, hCap, hF0, hF1⟩ :=
      orc_loaded_ok mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot lastSlot pre s1 s' hv
        (by omega) hHi1 hPre hOldPre hLastV hTail
    have hPostS : Market.read s' mData =
        { pre with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := s.slot } := by
      rw [hSlot] at hPost; exact hPost
    have hNZ : ¬ (pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0) :=
      fun hh => hEm (hSemp.mpr hh)
    rw [hOldPre] at hK
    rw [hSlot] at hCap
    refine ⟨hGtS, hPriceP, hPrice.2, by rw [hPostS], by rw [hPostS], fun hh => absurd hh hNZ,
      hF0, fun _ => ⟨hCap, hF1⟩, ?_, by rw [hPostS]⟩
    rw [hPostS]; exact hK

/-! ## Section F-08: compiled `handleLiquidate` -/

section Liquidation

open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.TypedLiqPhases
  Percolator.Verify.TypedLiqMode1 LeanSVM.Verify.MathSpecs

/-- The exact compiled liquidation fee:
`min ⌊⌈closeEff · mark / POS_SCALE⌉ · liqFeeBps / BPS_DEN⌋ (freeCap + lockedMm)`. -/
def liqFeeExact (closeEff mark feeBps avail : Nat) : Nat :=
  min (((closeEff * mark + POS_SCALE.toNat - 1) / POS_SCALE.toNat * feeBps) / BPS_DEN.toNat) avail

/-- Strengthened `liqPostFresh_split`: the post-freshness block of `handleLiquidate` requires an
unhealthy victim and charges exactly `liqFeeExact`. -/
theorem liqPostFresh_exact (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) {s0 sPost : SvmState} (hSp : StackRoom s0 64)
    (hvm : SpanValid (AccountView.dataPtr mkt) Market.size)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock
      legMm shortfall mode side tail s0 = .ok () sPost) :
    (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
    (mode = 1 ∨ 0 < shortfall.toNat) ∧
    ∃ (liqFee closeEff : UInt64) (sE sFeeIn sFee : SvmState),
      sideEffQty (AccountView.dataPtr mkt) side rawClose s0 = .ok closeEff sE ∧
      liqFee.toNat = liqFeeExact closeEff.toNat (Market.read s0 (AccountView.dataPtr mkt)).markPrice.toNat
        (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps.toNat (freeCap.toNat + legLock.toNat) ∧
      StepOK s0 sFeeIn 56 ∧
      liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
      tail sFee = .ok () sPost := by
  unfold liqPostFresh at h
  obtain ⟨avail, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hn1, -, hAvN, hs1⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h1
  have hs1' := hs1.symm; subst hs1'
  obtain ⟨eq, s2, h3, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h2
  obtain ⟨hn2, -, hEqN, hs2⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h3
  have hs2' := hs2.symm; subst hs2'
  obtain ⟨_, s3, h5, h6⟩ := (bind_ok_iff _ _ _ _ _).mp h4
  obtain ⟨hTrig, hs3⟩ := (require_ok_iff _ _ _ _ _).mp h5
  have hs3' := hs3.symm; subst hs3'
  have hTrigP : 0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hTrig
    rcases hTrig with hm | hm
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mp hm)
    · right
      have := UInt64.lt_iff_toNat_lt.mp hm
      rw [hEqN, hAvN] at this
      exact this
  obtain ⟨_, s4, h7, h8⟩ := (bind_ok_iff _ _ _ _ _).mp h6
  obtain ⟨hMode, hs4⟩ := (require_ok_iff _ _ _ _ _).mp h7
  have hs4' := hs4.symm; subst hs4'
  have hModeP : mode = 1 ∨ 0 < shortfall.toNat := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hMode
    rcases hMode with hm | hm
    · exact Or.inl hm
    · exact Or.inr (UInt64.lt_iff_toNat_lt.mp hm)
  obtain ⟨mark, s5, h9, h10⟩ := (bind_ok_iff _ _ _ _ _).mp h8
  obtain ⟨hMark, hs5⟩ := (Market.get_markPrice_ok_iff _ _ _ _).mp h9
  have hs5' := hs5.symm; subst hs5'
  obtain ⟨closeEff, s6, h11, h12⟩ := (bind_ok_iff _ _ _ _ _).mp h10
  have st6 := sideEffQty_stepOK _ _ _ _ (hSp.mono (by omega)) h11
  have m6 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (Percolator.Verify.TypedLiqMeta.mp_sEff _ _ _) h11
  obtain ⟨notional, s7, h13, h14⟩ := (bind_ok_iff _ _ _ _ _).mp h12
  obtain ⟨-, hq7, st7⟩ :=
    mulDiv64Ceil_step (StackStep.room_after (need := 8) (k := 8) (hSp.mono (by omega)) st6.1) h13
  have m7 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (SvmMetaPres.mdc _ _ _) h13
  obtain ⟨bps, s8, h15, h16⟩ := (bind_ok_iff _ _ _ _ _).mp h14
  obtain ⟨hBps, hs8⟩ := (Market.get_liqFeeBps_ok_iff _ _ _ _).mp h15
  have hs8' := hs8.symm; subst hs8'
  obtain ⟨maxFee, s9, h17, h18⟩ := (bind_ok_iff _ _ _ _ _).mp h16
  have st67 := StepOK.trans st6 st7
  have hR9 : StackRoom s7 8 := StackStep.room_after (need := 8) (k := 16) (hSp.mono (by omega)) st67.1
  obtain ⟨-, hq9, st9⟩ := mulDiv64_step hR9 h17
  have m9 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (SvmMetaPres.md _ _ _) h17
  have st24 := StepOK.trans st67 st9
  have hR24 : StackRoom s9 40 := StackStep.room_after (need := 40) (k := 24) (hSp.mono (by omega)) st24.1
  have hMarkRd : Market.read s7 (AccountView.dataPtr mkt) = Market.read s0 (AccountView.dataPtr mkt) :=
    Market.read_eq_of_memStackOr hvm st67.2.1 (fun _ _ h => h)
  have hMarkS6 : Market.read s6 (AccountView.dataPtr mkt) = Market.read s0 (AccountView.dataPtr mkt) :=
    Market.read_eq_of_memStackOr hvm st6.2.1 (fun _ _ h => h)
  have hFeeLe : (if maxFee < avail then maxFee else avail).toNat ≤ freeCap.toNat + legLock.toNat := by
    by_cases hl : maxFee < avail
    · simp only [hl, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hl; omega
    · simp only [hl, ↓reduceIte]; omega
  have hFeeEq : (if maxFee < avail then maxFee else avail).toNat = min maxFee.toNat avail.toNat := by
    by_cases hl : maxFee < avail
    · simp only [hl, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hl; omega
    · simp only [hl, ↓reduceIte]
      have : ¬ maxFee.toNat < avail.toNat := fun hh => hl (UInt64.lt_iff_toNat_lt.mpr hh)
      omega
  have hMaxFee : maxFee.toNat = (((closeEff.toNat * mark.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
      bps.toNat) / BPS_DEN.toNat := by
    rw [hq9, hq7]
  have hMk : mark = (Market.read s0 (AccountView.dataPtr mkt)).markPrice := hMark
  have hBp : bps = (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps := by rw [hBps, hMarkRd]
  generalize (if maxFee < avail then maxFee else avail) = fee at h18 hFeeLe hFeeEq
  have hFeeForm : fee.toNat = liqFeeExact closeEff.toNat
      (Market.read s0 (AccountView.dataPtr mkt)).markPrice.toNat
      (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps.toNat (freeCap.toNat + legLock.toNat) := by
    unfold liqFeeExact
    rw [← hMk, ← hBp, ← hMaxFee, ← hAvN, hFeeEq]
  have fin : ∀ {sB : SvmState}, StepOK s0 sB 56 → Percolator.Verify.TypedLiqMeta.MPq s0 sB →
      liqFeeThen dex victim liqTok mint vault tokProg lp freeCap legLock fee tail sB = .ok () sPost →
      (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
      (mode = 1 ∨ 0 < shortfall.toNat) ∧
      ∃ (liqFee closeEff : UInt64) (sE sFeeIn sFee : SvmState),
        sideEffQty (AccountView.dataPtr mkt) side rawClose s0 = .ok closeEff sE ∧
        liqFee.toNat = liqFeeExact closeEff.toNat (Market.read s0 (AccountView.dataPtr mkt)).markPrice.toNat
          (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps.toNat (freeCap.toNat + legLock.toNat) ∧
        StepOK s0 sFeeIn 56 ∧
        liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
          tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
        tail sFee = .ok () sPost := by
    intro sB hst _ hx
    rw [liqFeeThen_eq] at hx
    obtain ⟨u, sFee, hblk, htail⟩ := (bind_ok_iff _ _ _ _ _).mp hx
    exact ⟨hTrigP, hModeP, fee, closeEff, s6, sB, sFee, h11, hFeeForm, hst, hblk, htail⟩
  by_cases hr : remRaw > 0
  · simp only [hr, ↓reduceIte] at h18
    obtain ⟨minMm, s10, h19, h20⟩ := (bind_ok_iff _ _ _ _ _).mp h18
    obtain ⟨-, hs10⟩ := (Market.get_minMm_ok_iff _ _ _ _).mp h19
    have hs10' := hs10.symm; subst hs10'
    obtain ⟨mmBps, s11, h21, h22⟩ := (bind_ok_iff _ _ _ _ _).mp h20
    obtain ⟨-, hs11⟩ := (Market.get_mmBps_ok_iff _ _ _ _).mp h21
    have hs11' := hs11.symm; subst hs11'
    obtain ⟨oiSide, s11a, h22a, h22b⟩ := (bind_ok_iff _ _ _ _ _).mp h22
    obtain ⟨-, hs11a⟩ := (loadU64_ok_iff _ _ _ _ _).mp h22a
    have hs11a' := hs11a.symm; subst hs11a'
    obtain ⟨rawSide, s11b, h22c, h22d⟩ := (bind_ok_iff _ _ _ _ _).mp h22b
    obtain ⟨-, hs11b⟩ := (loadU64_ok_iff _ _ _ _ _).mp h22c
    have hs11b' := hs11b.symm; subst hs11b'
    obtain ⟨remEff, s12, h23, h24⟩ := (bind_ok_iff _ _ _ _ _).mp h22d
    obtain ⟨-, st12⟩ := effQtyCeil_spec (hR24.mono (by omega)) h23
    have m12 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (Percolator.Verify.TypedLiqMeta.mp_eqc _ _ _) h23
    obtain ⟨remCap, s13, h25, h26⟩ := (bind_ok_iff _ _ _ _ _).mp h24
    have hR12 : StackRoom s12 32 := StackStep.room_after (need := 32) (k := 8) (hR24.mono (by omega)) st12.1
    obtain ⟨-, st13⟩ := legCloseCap_spec (hR12.mono (by omega)) h25
    have m13 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (Percolator.Verify.TypedLiqMeta.mp_lcc _ _ _) h25
    obtain ⟨remMm, s14, h27, h28⟩ := (bind_ok_iff _ _ _ _ _).mp h26
    have hR13 : StackRoom s13 16 := StackStep.room_after (need := 16) (k := 8) (hR12.mono (by omega)) st13.1
    obtain ⟨-, st14⟩ := computeMarginWithAdlFloor_spec hR13 h27
    have m14 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (Percolator.Verify.TypedLiqMeta.mp_cmaf _ _ _ _ _ _) h27
    obtain ⟨postEq, s15, h29, h30⟩ := (bind_ok_iff _ _ _ _ _).mp h28
    obtain ⟨-, -, -, hs15⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h29
    have hs15' := hs15.symm; subst hs15'
    obtain ⟨_, s16, h31, h32⟩ := (bind_ok_iff _ _ _ _ _).mp h30
    obtain ⟨-, hs16⟩ := (require_ok_iff _ _ _ _ _).mp h31
    have hs16' := hs16.symm; subst hs16'
    have stB := ((st24.trans st12).trans st13).trans st14
    exact fin ⟨by have := stB.1.1; have := stB.1.2; exact ⟨by omega, this⟩, stB.2⟩
      ((((m6.trans m7).trans m9).trans m12).trans m13 |>.trans m14) h32
  · simp only [hr, ↓reduceIte] at h18
    exact fin ⟨⟨by have := st24.1.1; omega, st24.1.2⟩, st24.2⟩ ((m6.trans m7).trans m9) h18



/-- The deterministic prefix of `handleLiquidate` up to the victim settle: every value (`mode`, `curSlot`,
`mid`, `slotIdx`, `shortfall`) and state (`sIn` after the clock read, `sSettle` after the settle) is named by
the execution equation of the compiled step that produces it. -/
def LiqSettled (input : Ptr) (s : SvmState)
    (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (mode side : UInt8) (slotIdx curSlot mid shortfall : UInt64) (sIn sSettle : SvmState) : Prop :=
  Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s ∧
  loadOptU8 slice.ptr slice.len 1 s = .ok mode s ∧
  Percolator.Core.Kernels.getClockSlot s = .ok curSlot sIn ∧
  Market.get_marketId (AccountView.dataPtr mkt) sIn = .ok mid sIn ∧
  findLegLoop (AccountView.dataPtr victim) mid 0 sIn = .ok slotIdx sIn ∧
  Leg.get_side (legPtrAt (AccountView.dataPtr victim) slotIdx) sIn = .ok side sIn ∧
  settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    slotIdx curSlot (mode == 0) sIn = .ok shortfall sSettle

/-- The prefix of `handleLiquidate` up to the end of the freshness loop (`LiqPrefix` without its fee/tail
conjunct): the compiled states `sIn` (after the clock read), `sSettle` (after the victim settle) and
`sFresh` (after the freshness loop) are named by their execution equations. -/
def LiqHead (input : Ptr) (s : SvmState)
    (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (mode side : UInt8) (n rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
    (sIn sSettle sD4 sFresh : SvmState) : Prop :=
  LiqSettled input s dex mkt victim liqTok mint vault tokProg slice pid mode side slotIdx curSlot mid
    shortfall sIn sSettle ∧
  Input.numAccounts input s = .ok n s ∧
  checkDMP dex mkt victim pid s = .ok () s ∧
  Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
  PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
  checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s ∧
  requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s ∧
  mode ≤ 1 ∧ slotIdx.toNat < 8 ∧ side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ curSlot = s.slot ∧
  Stk s sIn 40 ∧
  Stk sSettle sD4 48 ∧ StackRoom sD4 192 ∧
  checkAllLegsFreshLoop (AccountView.dataPtr victim) freshCtx curSlot 0 false sD4 = .ok () sFresh ∧
  Stk sSettle sFresh (48 + 192) ∧ StackStep s sFresh 336 ∧
  LiqKeeps (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) s sFresh

/-- Everything `liq_prefix_state_ext` adds to `LiqHead`: the unhealthy-victim trigger and the exact fee,
all read at the compiled states `sSettle` (settled leg) and `sFresh` (after the freshness loop). -/
def LiqExtras (dex mkt victim liqTok mint vault tokProg : AccountView) (pid : Ptr) (mode side : UInt8)
    (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64) (sSettle sFresh sPost : SvmState) : Prop :=
  (0 < shortfall.toNat ∨
    (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
      (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat +
      (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).posPnl.toNat <
      (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).cachedMm.toNat) ∧
  (mode = 1 ∨ 0 < shortfall.toNat) ∧
  ∃ (liqFee closeEff : UInt64) (sE sFeeIn sFee : SvmState),
    sideEffQty (AccountView.dataPtr mkt) side
      (liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB)
      sFresh = .ok closeEff sE ∧
    liqFee.toNat = liqFeeExact closeEff.toNat (Market.read sFresh (AccountView.dataPtr mkt)).markPrice.toNat
      (Market.read sFresh (AccountView.dataPtr mkt)).liqFeeBps.toNat
      ((PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat) ∧
    StepOK sFresh sFeeIn 56 ∧
    liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) slotIdx)
      (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
      (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm liqFee
      tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
    liqTail dex mkt victim tokProg pid n shortfall mode side
      (liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB)
      curSlot mid freshCtx slotIdx sFee = .ok () sPost


set_option hygiene false in
local macro "peel " h:ident " with " v:ident st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

set_option hygiene false in
local macro "passCheck " h:ident " with " hc:ident : tactic =>
  `(tactic| obtain ⟨$hc, $h⟩ := LeanSVM.Verify.bind_require_ok $h)

set_option hygiene false in
local macro "readByte " h:ident : tactic =>
  `(tactic| have $h := LeanSVM.Verify.bind_loadU8_ok $h)

set_option hygiene false in
local macro "pureAuto" : tactic =>
  `(tactic| repeat first
      | (with_reducible refine PureM.bind ?_ (fun _ => ?_))
      | (with_reducible apply PureM.ite <;> intro _)
      | (with_reducible exact PureM.loadU8 _ _) | (with_reducible exact PureM.loadU16 _ _)
      | (with_reducible exact PureM.loadU32 _ _) | (with_reducible exact PureM.loadU64 _ _)
      | (with_reducible exact PureM.rawLoadU8 _) | (with_reducible exact PureM.rawLoadU32 _)
      | (with_reducible exact PureM.rawLoadU64 _)
      | (with_reducible exact PureM.require _ _) | (with_reducible exact PureM.requireKeyEq _ _ _)
      | (with_reducible exact PureM.requireKeyNe _ _ _)
      | (with_reducible exact PureM.requireNonDup _ _) | (with_reducible exact PureM.requireWritable _ _)
      | (with_reducible exact PureM.requireSigner _ _)
      | (with_reducible exact PureM.pubkeyEq _ _) | (with_reducible exact PureM.dataLen _)
      | (with_reducible exact PureM.readDataU32 _ _)
      | (with_reducible exact PureM.checkedAdd64 _ _) | (with_reducible exact PureM.checkTokenProg _)
      | (with_reducible exact PureM.nextCursor _)
      | (with_reducible exact PureM.fail _) | (with_reducible exact PureM.pure _)
      | exact PureM.loadU8 _ _ | exact PureM.loadU16 _ _ | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _
      | exact PureM.requireNonDup _ _ | exact PureM.requireSigner _ _ | exact PureM.requireWritable _ _)

set_option hygiene false in
local macro "pskip " h:ident : tactic =>
  `(tactic| (obtain ⟨_, _, hk, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h
             have e := (PureM.eq_state (by pureAuto) hk).symm
             subst e))

set_option hygiene false in
local macro "ppeel " h:ident " with " v:ident hk:ident " by " pu:term : tactic =>
  `(tactic| (obtain ⟨$v, _, $hk, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h
             have e := (PureM.eq_state $pu $hk).symm
             subst e))

private theorem ifRunL {α : Type} {p : Prop} [Decidable p] {a b : SolanaM α}
    {s t : SvmState} {v : α} (h : (if p then a else b) s = .ok v t) :
    (p ∧ a s = .ok v t) ∨ (¬ p ∧ b s = .ok v t) := by
  by_cases hp : p
  · exact Or.inl ⟨hp, by simpa only [ite_eq_left hp] using h⟩
  · exact Or.inr ⟨hp, by simpa only [ite_eq_right hp] using h⟩

/-- **F-08 / Cx6 (trigger and exact fee).** A successful compiled `handleLiquidate` (on valid accounts,
`hPF`) saw an unhealthy victim leg at the compiled settled state `sSettle` and charges exactly
`liqFeeExact`; the fee is the amount of the vault-signed SPL transfer in `liqFeeBlock`. -/
theorem handleLiquidate_trigger_and_exact_fee {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      LiqExtras dex mkt victim liqTok mint vault tokProg pid mode side n reqQty rawB slotIdx curSlot mid
        shortfall freshCtx sSettle sFresh sPost := by
  unfold Percolator.Core.TradeAndLiqOps.handleLiquidate at h
  peel h with accounts parsed hParse
  rcases accounts with ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩
  have eP : s = parsed := (PureM.eq_state (liqUnpack_pure input) hParse).symm
  subst eP
  dsimp only at h
  ppeel h with n hn by (PureM.numAccounts input)
  ppeel h with mode hmode by (loadOptU8_pure _ _ _)
  passCheck h with hMode
  ppeel h with reqQty hq by (loadOptU64_pure _ _ _)
  obtain ⟨_, _, hDMP, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hDMP' : checkDMP dex mkt victim pid s = .ok () _ := hDMP
  have e1 := (PureM.eq_state (checkDMP_pure _ _ _ _) hDMP').symm
  subst e1
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP'
  ppeel h with u1 hMD by (requireDexM_pure _ _ _)
  ppeel h with u2 hPD by (requireDexP_pure _ _ _)
  ppeel h with u3 hVM by (vaultMint_pure _ _ _ _)
  ppeel h with u4 hKN by (PureM.requireKeyNe _ _ _)
  readByte h
  passCheck h with hActive
  peel h with curSlot sIn hClock
  obtain ⟨cm, cs, cr⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hIn : Stk s sIn 40 := ⟨cm, cs⟩
  have hSpIn : StackRoom sIn 2008 := StackStep.room_after (need := 2008) (k := 40) hSp cs
  ppeel h with u5 hOr by (oracleFresh_pure _ _)
  ppeel h with mid hMid by (by pureAuto)
  ppeel h with slotIdx hLoc by (findLegLoop_pureM _ _ _)
  passCheck h with hIndex
  ppeel h with u6 hLM by (legRequireMarket_pure _ _ _)
  ppeel h with side hSide by (by pureAuto)
  ppeel h with rawB hRaw by (by pureAuto)
  passCheck h with hOpen
  have hi : slotIdx.toNat < 8 := by
    have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
    have h8 : MAX_LEGS.toNat = 8 := rfl
    omega
  peel h with shortfall sSettle hSettle
  obtain ⟨hKS, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (hSpIn.mono (by omega)) hSettle
  have hSpS : StackRoom sSettle 1952 := StackStep.room_after (need := 1952) (k := 56) hSpIn hStS
  peel h with freeCap s1 hCap
  obtain ⟨hFreeCap, hs1⟩ := (PortfolioHeader.get_capital_ok_iff _ _ _ _).mp hCap
  have hs1' := hs1.symm; subst hs1'
  peel h with legLock s2 hLock
  obtain ⟨hLegLock, hs2⟩ := (Leg.get_lockedMm_ok_iff _ _ _ _).mp hLock
  have hs2' := hs2.symm; subst hs2'
  peel h with legMm s3 hMm
  obtain ⟨hMmEq, hs3⟩ := (Leg.get_cachedMm_ok_iff _ _ _ _).mp hMm
  have hs3' := hs3.symm; subst hs3'
  peel h with posPnl s4 hPnl
  obtain ⟨hPnlEq, hs4⟩ := (Leg.get_posPnl_ok_iff _ _ _ _).mp hPnl
  have hs4' := hs4.symm; subst hs4'
  subst hFreeCap hLegLock hMmEq hPnlEq
  -- market pointer array: `stackAlloc 8` + one store
  peel h with mktArr sA hA
  obtain ⟨hAl1, hp1, hsp1⟩ := Stk.of_alloc (n := 8) (k := 8) (by decide) (hSpS.mono (by omega)) hA
  peel h with u7 sB hB
  have hSt2 : Stk sA sB 0 := Stk.of_frameStore (k := 8) (by decide) (by have := hSpS.2; omega) hB
  have hStArr : Stk sSettle sB 8 := (Stk.trans hAl1 hSt2).mono (by omega)
  have hSpB : StackRoom sB 1944 := StackStep.room_after (need := 1944) (k := 8) hSpS hStArr.2
  rcases ifRunL h with ⟨_, h⟩ | ⟨_, h⟩ <;>
    (first
     | (passCheck h with hCount
        pskip h
        pskip h)
     | skip) <;>
    (rcases ifRunL h with ⟨_, h⟩ | ⟨_, h⟩ <;> try pskip h)
  all_goals
    ppeel h with trail hTrail by (by pureAuto)
    rcases trail with ⟨trailStart, trailCount⟩
    dsimp only at h
    peel h with context sC hCtx
    obtain ⟨hAl2, hp2, hsp2⟩ := Stk.of_alloc (n := 40) (k := 40) (by decide) (hSpB.mono (by omega)) hCtx
    have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
    have hc40 : context.toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hSpB.2; omega
    peel h with u8 sD0 hD0
    have z0 := Stk.of_frameStore (k := 40) (by decide) hc40 hD0
    peel h with u9 sD1 hD1
    have z1 := Stk.of_frameStore (k := 40) (by decide) hc40 hD1
    peel h with u10 sD2 hD2
    have z2 := Stk.of_frameStore (k := 40) (by decide) hc40 hD2
    peel h with u11 sD3 hD3
    have z3 := Stk.of_frameStore (k := 40) (by decide) hc40 hD3
    peel h with u12 sD4 hD4
    have z4 := Stk.of_frameStore (k := 40) (by decide) hc40 hD4
    have hSetup : Stk sB sD4 40 :=
      (((((hAl2.trans z0).trans z1).trans z2).trans z3).trans z4).mono (by omega)
    have hSpD : StackRoom sD4 1904 := StackStep.room_after (need := 1904) (k := 40) hSpB hSetup.2
    peel h with u13 sFresh hFresh
    obtain ⟨hlm, hls⟩ := checkAllLegsFreshLoop_stack _ _ _ 0 false (by simpa using hSpD.mono (by omega)) hFresh
    have hLoop : Stk sD4 sFresh 192 := ⟨hlm, by simpa using hls⟩
    have hFr : Stk sSettle sFresh (48 + 192) :=
      ((hStArr.trans hSetup).trans hLoop).mono (by omega)
    have hStAll : StackStep s sFresh 336 := StackStep.mono' (hIn.2.trans (hStS.trans hFr.2)) (by omega)
    have hSpF : StackRoom sFresh 64 := StackStep.room_after (need := 64) (k := 336) (hSp.mono (by omega)) hStAll
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
    refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, context, sIn, sSettle, sD4, sFresh, ?_, ?_⟩
    · exact ⟨⟨hParse, hmode, hClock, hMid, hLoc, hSide, hSettle⟩, hn, hDMP', hMD, hPD, hVM, hKN,
        of_decide_eq_true hMode, hi, hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2, cr, hIn,
        hStArr.trans hSetup, hSpD.mono (by omega), hFresh, hFr, hStAll,
        (LiqKeeps.of_stk pf hIn).trans (hKS.trans (LiqKeeps.of_stk pf hFr))⟩
    · exact liqPostFresh_exact dex mkt victim liqTok mint vault tokProg _ _ _ _ _ _ _ _ _ _
        (liqTail dex mkt victim tokProg pid n shortfall mode side _ curSlot mid context slotIdx) hSpF pf.vm h


/-- **F-08 / Cx6 (healthy victims are rejected).** If the compiled prefix of `handleLiquidate` reaches
the settled state `sSettle` with `shortfall = 0` and `eq = freeCap + lockedMm + posPnl ≥ cachedMm`
(a healthy leg), then `handleLiquidate` returns an error. -/
theorem handleLiquidate_rejects_healthy_victim {input : Ptr} {s : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    {mode side : UInt8} {slotIdx curSlot mid shortfall : UInt64} {sIn sSettle : SvmState}
    (hSet : LiqSettled input s dex mkt victim liqTok mint vault tokProg slice pid mode side slotIdx curSlot
      mid shortfall sIn sSettle)
    (hZero : shortfall = 0)
    (hHealthy : (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).cachedMm.toNat ≤
      (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat +
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).posPnl.toNat) :
    ∃ (code : UInt64) (st : SvmState),
      Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .err code st := by
  refine Classical.byContradiction fun hne => ?_
  have hok : ∃ sPost, Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost := by
    cases hres : Percolator.Core.TradeAndLiqOps.handleLiquidate input s with
    | ok u sPost => cases u; exact ⟨sPost, rfl⟩
    | err c st => exact absurd ⟨c, st, hres⟩ hne
  obtain ⟨sPost, h⟩ := hok
  obtain ⟨dex', mkt', victim', liqTok', mint', vault', tokProg', slice', pid', mode', side', n', reqQty',
    rawB', slotIdx', curSlot', mid', shortfall', freshCtx', sIn', sSettle', sD4', sFresh', hHead, hExt⟩ :=
    handleLiquidate_trigger_and_exact_fee hSp hPF h
  obtain ⟨⟨hU', hMo', hCl', hMid', hFi', hSi', hSe'⟩, _⟩ := hHead
  obtain ⟨hU, hMo, hCl, hMid, hFi, hSi, hSe⟩ := hSet
  rw [hU] at hU'; cases hU'
  rw [hMo] at hMo'; cases hMo'
  rw [hCl] at hCl'; cases hCl'
  rw [hMid] at hMid'; cases hMid'
  rw [hFi] at hFi'; cases hFi'
  rw [hSi] at hSi'; cases hSi'
  rw [hSe] at hSe'; cases hSe'
  obtain ⟨hTrig, -⟩ := hExt
  rcases hTrig with hT | hT
  · rw [hZero] at hT; exact absurd hT (by decide)
  · omega

open Percolator.Verify.TypedKernelInvPfl

/-- The short-side `oi` / `rawBasis` / `adl` (and `status`) are unchanged. -/
def KeepsShort (M M' : Market) : Prop :=
  M'.status = M.status ∧ M'.oiShort = M.oiShort ∧ M'.rawBasisShort = M.rawBasisShort ∧ M'.adlShort = M.adlShort

/-- The long-side `oi` / `rawBasis` / `adl` (and `status`) are unchanged. -/
def KeepsLong (M M' : Market) : Prop :=
  M'.status = M.status ∧ M'.oiLong = M.oiLong ∧ M'.rawBasisLong = M.rawBasisLong ∧ M'.adlLong = M.adlLong

theorem KeepsShort.trans {M1 M2 M3 : Market} (a : KeepsShort M1 M2) (b : KeepsShort M2 M3) : KeepsShort M1 M3 :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩
theorem KeepsLong.trans {M1 M2 M3 : Market} (a : KeepsLong M1 M2) (b : KeepsLong M2 M3) : KeepsLong M1 M3 :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

theorem close_tail_long_kept {m : Ptr} (hv : SpanValid m Market.size) {s1 s' : SvmState} (oi oiRed r' : UInt64)
    (hSp : StackRoom s1 8)
    (h : (do let oi' ← checkedSub64 oi oiRed
             storeU64 m Market.oiLongOff oi'
             storeU64 m Market.rawBasisLongOff r'
             let a ← deriveAdlU64 oi' r'
             storeU64 m Market.adlLongOff a : SolanaM Unit) s1 = .ok () s') :
    KeepsShort (Market.read s1 m) (Market.read s' m) ∧ (Market.read s' m).rawBasisLong = r' := by
  obtain ⟨oi', s2, hks, hh1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, -, -, hs2⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
  have hs2' := hs2.symm; subst hs2'
  obtain ⟨_, s3, hk3, hh2⟩ := (bind_ok_iff _ _ _ _ _).mp hh1
  obtain ⟨r3, -⟩ := Market.read_after_set_oiLong _ _ _ _ hv hk3
  obtain ⟨_, s4, hk4, hh3⟩ := (bind_ok_iff _ _ _ _ _).mp hh2
  obtain ⟨r4, -⟩ := Market.read_after_set_rawBasisLong _ _ _ _ hv hk4
  obtain ⟨a, s5, hk5, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
  obtain ⟨-, -, hst⟩ := deriveAdlU64_spec (Percolator.Core.Kernels.Specs.InvMkt.sr_of_sp (Percolator.Core.Kernels.Specs.InvMkt.sr_of_sp hSp (storeU64_sp hk3)) (storeU64_sp hk4)) hk5
  have r5 := Market.read_eq_of_memStackOr hv hst.2.1 (fun _ _ h => h)
  obtain ⟨r6, -⟩ := Market.read_after_set_adlLong _ _ _ _ hv hh4
  rw [r5, r4, r3] at r6
  rw [r6]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩


theorem close_tail_short_kept {m : Ptr} (hv : SpanValid m Market.size) {s1 s' : SvmState} (oi oiRed r' : UInt64)
    (hSp : StackRoom s1 8)
    (h : (do let oi' ← checkedSub64 oi oiRed
             storeU64 m Market.oiShortOff oi'
             storeU64 m Market.rawBasisShortOff r'
             let a ← deriveAdlU64 oi' r'
             storeU64 m Market.adlShortOff a : SolanaM Unit) s1 = .ok () s') :
    KeepsLong (Market.read s1 m) (Market.read s' m) ∧ (Market.read s' m).rawBasisShort = r' := by
  obtain ⟨oi', s2, hks, hh1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, -, -, hs2⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
  have hs2' := hs2.symm; subst hs2'
  obtain ⟨_, s3, hk3, hh2⟩ := (bind_ok_iff _ _ _ _ _).mp hh1
  obtain ⟨r3, -⟩ := Market.read_after_set_oiShort _ _ _ _ hv hk3
  obtain ⟨_, s4, hk4, hh3⟩ := (bind_ok_iff _ _ _ _ _).mp hh2
  obtain ⟨r4, -⟩ := Market.read_after_set_rawBasisShort _ _ _ _ hv hk4
  obtain ⟨a, s5, hk5, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
  obtain ⟨-, -, hst⟩ := deriveAdlU64_spec (Percolator.Core.Kernels.Specs.InvMkt.sr_of_sp (Percolator.Core.Kernels.Specs.InvMkt.sr_of_sp hSp (storeU64_sp hk3)) (storeU64_sp hk4)) hk5
  have r5 := Market.read_eq_of_memStackOr hv hst.2.1 (fun _ _ h => h)
  obtain ⟨r6, -⟩ := Market.read_after_set_adlShort _ _ _ _ hv hh4
  rw [r5, r4, r3] at r6
  rw [r6]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

theorem closeWD_long_kept {m : Ptr} (hv : SpanValid m Market.size) (rawB : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 16)
    (h : closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true s = .ok () s') :
    KeepsShort (Market.read s m) (Market.read s' m) ∧
      (Market.read s' m).rawBasisLong = (Market.read s m).rawBasisLong - rawB := by
  unfold closeSingleLegSide at h
  obtain ⟨oi, s1, hk1, hh1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hv1, hs1⟩ := (Market.get_oiLong_ok_iff _ _ _ _).mp hk1
  subst hv1
  have hs1' := hs1.symm; subst hs1'
  obtain ⟨r, s2, hk2, hh2⟩ := (bind_ok_iff _ _ _ _ _).mp hh1
  obtain ⟨hv2, hs2⟩ := (Market.get_rawBasisLong_ok_iff _ _ _ _).mp hk2
  subst hv2
  have hs2' := hs2.symm; subst hs2'
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hh2
  obtain ⟨r', s3, hks, hh3⟩ := (bind_ok_iff _ _ _ _ _).mp hh2
  obtain ⟨hle, hv3, hn, hs3⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
  have hs3' := hs3.symm; subst hs3'
  by_cases c1 : ((Market.read s m).oiLong == 0 || (Market.read s m).rawBasisLong == 0) = true
  · simp only [c1, ↓reduceIte] at hh3
    obtain ⟨_, _, hkp, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hkp
    obtain ⟨k, e⟩ := close_tail_long_kept hv _ _ r' (hSp.mono (by omega)) hh4
    exact ⟨k, by rw [e]; exact hv3⟩
  · simp only [c1, Bool.false_eq_true, ↓reduceIte] at hh3
    by_cases c2 : (rawB == (Market.read s m).rawBasisLong) = true
    · simp only [c2, ↓reduceIte] at hh3
      obtain ⟨_, _, hkp, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
      obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hkp
      obtain ⟨k, e⟩ := close_tail_long_kept hv _ _ r' (hSp.mono (by omega)) hh4
      exact ⟨k, by rw [e]; exact hv3⟩
    · simp only [c2, Bool.false_eq_true, ↓reduceIte] at hh3
      obtain ⟨oiRed, s4, hkR, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
      obtain ⟨-, -, hst⟩ := mulDiv64_step (hSp.mono (by omega)) hkR
      have r4 := Market.read_eq_of_memStackOr hv hst.2.1 (fun _ _ h => h)
      obtain ⟨k, e⟩ := close_tail_long_kept hv _ _ r' (StackStep.room_after (need := 8) (k := 8)
        (hSp.mono (by omega)) hst.1) hh4
      rw [r4] at k
      exact ⟨k, by rw [e]; exact hv3⟩

theorem closeWD_short_kept {m : Ptr} (hv : SpanValid m Market.size) (rawB : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 16)
    (h : closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB true s = .ok () s') :
    KeepsLong (Market.read s m) (Market.read s' m) ∧
      (Market.read s' m).rawBasisShort = (Market.read s m).rawBasisShort - rawB := by
  unfold closeSingleLegSide at h
  obtain ⟨oi, s1, hk1, hh1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hv1, hs1⟩ := (Market.get_oiShort_ok_iff _ _ _ _).mp hk1
  subst hv1
  have hs1' := hs1.symm; subst hs1'
  obtain ⟨r, s2, hk2, hh2⟩ := (bind_ok_iff _ _ _ _ _).mp hh1
  obtain ⟨hv2, hs2⟩ := (Market.get_rawBasisShort_ok_iff _ _ _ _).mp hk2
  subst hv2
  have hs2' := hs2.symm; subst hs2'
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hh2
  obtain ⟨r', s3, hks, hh3⟩ := (bind_ok_iff _ _ _ _ _).mp hh2
  obtain ⟨hle, hv3, hn, hs3⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
  have hs3' := hs3.symm; subst hs3'
  by_cases c1 : ((Market.read s m).oiShort == 0 || (Market.read s m).rawBasisShort == 0) = true
  · simp only [c1, ↓reduceIte] at hh3
    obtain ⟨_, _, hkp, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hkp
    obtain ⟨k, e⟩ := close_tail_short_kept hv _ _ r' (hSp.mono (by omega)) hh4
    exact ⟨k, by rw [e]; exact hv3⟩
  · simp only [c1, Bool.false_eq_true, ↓reduceIte] at hh3
    by_cases c2 : (rawB == (Market.read s m).rawBasisShort) = true
    · simp only [c2, ↓reduceIte] at hh3
      obtain ⟨_, _, hkp, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
      obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hkp
      obtain ⟨k, e⟩ := close_tail_short_kept hv _ _ r' (hSp.mono (by omega)) hh4
      exact ⟨k, by rw [e]; exact hv3⟩
    · simp only [c2, Bool.false_eq_true, ↓reduceIte] at hh3
      obtain ⟨oiRed, s4, hkR, hh4⟩ := (bind_ok_iff _ _ _ _ _).mp hh3
      obtain ⟨-, -, hst⟩ := mulDiv64_step (hSp.mono (by omega)) hkR
      have r4 := Market.read_eq_of_memStackOr hv hst.2.1 (fun _ _ h => h)
      obtain ⟨k, e⟩ := close_tail_short_kept hv _ _ r' (StackStep.room_after (need := 8) (k := 8)
        (hSp.mono (by omega)) hst.1) hh4
      rw [r4] at k
      exact ⟨k, by rw [e]; exact hv3⟩


/-- `ADL_MIN` healthy-leg invariant on one side. -/
def HealthyLeg (raw oi : UInt64) : Prop :=
  (raw = 0 ∧ oi = 0) ∨ (0 < raw.toNat ∧ ADL_MIN.toNat ≤ oi.toNat * ADL_ONE.toNat / raw.toNat)

theorem healthyLeg_of {raw oi : UInt64} (hle : oi ≤ raw)
    (h : 0 < raw.toNat → ADL_MIN.toNat ≤ oi.toNat * ADL_ONE.toNat / raw.toNat) : HealthyLeg raw oi := by
  by_cases hr : raw.toNat = 0
  · left
    have hl := UInt64.le_iff_toNat_le.mp hle
    exact ⟨UInt64.toNat_inj.mp (by simpa using hr), UInt64.toNat_inj.mp (by simp; omega)⟩
  · exact Or.inr ⟨Nat.pos_of_ne_zero hr, h (Nat.pos_of_ne_zero hr)⟩

/-- Active-market arm: the liquidated side's leg is healthy, and if any liquidated-side basis remains both sides are. -/
def ActArm (side : UInt8) (M' : Market) : Prop :=
  (if side == SIDE_LONG then HealthyLeg M'.rawBasisLong M'.oiLong else HealthyLeg M'.rawBasisShort M'.oiShort) ∧
  (0 < (if side == SIDE_LONG then M'.rawBasisLong else M'.rawBasisShort).toNat →
    HealthyLeg M'.rawBasisLong M'.oiLong ∧ HealthyLeg M'.rawBasisShort M'.oiShort)

/-- Wind-down arm: status `WINDDOWN`, only the liquidated side's `rawBasis` dropped (by `rawClose`), the
opposite side's `oi` / `rawBasis` / `adl` untouched. -/
def WdArm (side : UInt8) (rawClose : UInt64) (M M' : Market) : Prop :=
  M'.status = STATUS_WINDDOWN ∧
  (if side == SIDE_LONG then
    M'.oiShort = M.oiShort ∧ M'.rawBasisShort = M.rawBasisShort ∧ M'.adlShort = M.adlShort ∧
      M'.rawBasisLong = M.rawBasisLong - rawClose
   else
    M'.oiLong = M.oiLong ∧ M'.rawBasisLong = M.rawBasisLong ∧ M'.adlLong = M.adlLong ∧
      M'.rawBasisShort = M.rawBasisShort - rawClose)

/-- All six size / ADL fields and `status` unchanged. -/
def FieldsKept (M M' : Market) : Prop :=
  M'.status = M.status ∧ M'.oiLong = M.oiLong ∧ M'.oiShort = M.oiShort ∧
    M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort ∧
    M'.adlLong = M.adlLong ∧ M'.adlShort = M.adlShort

theorem adlTail_read {m : Ptr} (hv : SpanValid m Market.size) {s1 s' : SvmState}
    (oiL' oiS' rL' rS' : UInt64) (hSp : StackRoom s1 16)
    (h : adlTail m oiL' oiS' rL' rS' s1 = .ok () s') :
    oiL' ≤ rL' ∧ oiS' ≤ rS' ∧ (Market.read s' m).oiLong = oiL' ∧ (Market.read s' m).oiShort = oiS' ∧
      (Market.read s' m).rawBasisLong = rL' ∧ (Market.read s' m).rawBasisShort = rS' ∧
      (Market.read s' m).status = (Market.read s1 m).status := by
  unfold adlTail at h
  obtain ⟨_, s2, hk2, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hq, hs2⟩ := (require_ok_iff _ _ _ _ _).mp hk2
  have hs2' := hs2.symm; subst hs2'
  obtain ⟨_, s3, hk3, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
  obtain ⟨r3, -⟩ := Market.read_after_set_oiLong _ _ _ _ hv hk3
  obtain ⟨_, s4, hk4, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
  obtain ⟨r4, -⟩ := Market.read_after_set_oiShort _ _ _ _ hv hk4
  obtain ⟨_, s5, hk5, h5⟩ := (bind_ok_iff _ _ _ _ _).mp h4
  obtain ⟨r5, -⟩ := Market.read_after_set_rawBasisLong _ _ _ _ hv hk5
  obtain ⟨_, s6, hk6, h6⟩ := (bind_ok_iff _ _ _ _ _).mp h5
  obtain ⟨r6, -⟩ := Market.read_after_set_rawBasisShort _ _ _ _ hv hk6
  obtain ⟨a, s7, hk7, h7⟩ := (bind_ok_iff _ _ _ _ _).mp h6
  have e3 := storeU64_sp hk3
  have e4 := storeU64_sp hk4
  have e5 := storeU64_sp hk5
  have e6 := storeU64_sp hk6
  have hR6 : StackRoom s6 16 := InvMkt.sr_of_sp (InvMkt.sr_of_sp (InvMkt.sr_of_sp (InvMkt.sr_of_sp hSp e3) e4) e5) e6
  obtain ⟨-, -, hst⟩ := deriveAdlU64_spec (hR6.mono (by omega)) hk7
  have r7 := Market.read_eq_of_memStackOr hv hst.2.1 (fun _ _ h => h)
  obtain ⟨_, s8, hk8, h8⟩ := (bind_ok_iff _ _ _ _ _).mp h7
  obtain ⟨r8, -⟩ := Market.read_after_set_adlLong _ _ _ _ hv hk8
  have e7 := storeU64_sp hk8
  have hR8 : StackRoom s8 8 := InvMkt.sr_of_sp (StackStep.room_after (need := 8) (k := 8) hR6 hst.1) e7
  obtain ⟨b, s9, hk9, h9⟩ := (bind_ok_iff _ _ _ _ _).mp h8
  obtain ⟨-, -, hst2⟩ := deriveAdlU64_spec hR8 hk9
  have r9 := Market.read_eq_of_memStackOr hv hst2.2.1 (fun _ _ h => h)
  obtain ⟨r10, -⟩ := Market.read_after_set_adlShort _ _ _ _ hv h9
  rw [r9, r8, r7, r6, r5, r4, r3] at r10
  simp only [UInt64.le_iff_toNat_le, Bool.and_eq_true, decide_eq_true_eq] at hq
  refine ⟨UInt64.le_iff_toNat_le.mpr hq.1, UInt64.le_iff_toNat_le.mpr hq.2, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [r10]

theorem leg_floor {oi oi' mn eff raw a : UInt64} (hOi' : oi'.toNat = oi.toNat - eff.toNat) (hmn : mn ≤ oi)
    (hEff : eff ≤ mn)
    (ha : a.toNat = if raw = 0 ∨ raw ≤ mn - eff then 1000000000 else 1000000000 * (mn - eff).toNat / raw.toNat)
    (hchk : 0 < raw.toNat → ADL_MIN.toNat ≤ a.toNat) :
    0 < raw.toNat → ADL_MIN.toNat ≤ oi'.toNat * ADL_ONE.toNat / raw.toNat := by
  intro hr
  have h1 := hchk hr
  have hmn' := UInt64.le_iff_toNat_le.mp hmn
  have hEff' := UInt64.le_iff_toNat_le.mp hEff
  have hsub : (mn - eff).toNat = mn.toNat - eff.toNat := UInt64.toNat_sub_of_le _ _ hEff
  have hra : raw ≠ 0 := fun hz => by subst hz; simp at hr
  have hAM : ADL_MIN.toNat = 1000000 := rfl
  have hAO : ADL_ONE.toNat = 1000000000 := rfl
  rw [hAM] at h1 ⊢
  rw [hAO]
  rw [ha] at h1
  have hbool : (raw ≤ mn - eff) ↔ raw.toNat ≤ mn.toNat - eff.toNat := by
    rw [UInt64.le_iff_toNat_le, hsub]
  by_cases hc : raw ≤ mn - eff
  · have hc' := hbool.mp hc
    rw [Nat.le_div_iff_mul_le hr]
    have : raw.toNat ≤ oi'.toNat := by omega
    have := Nat.mul_le_mul_left 1000000000 this
    omega
  · have hc' := fun h => hc (hbool.mpr h)
    simp only [hra, hc, false_or, ↓reduceIte] at h1
    rw [Nat.le_div_iff_mul_le hr]
    rw [Nat.le_div_iff_mul_le hr] at h1
    rw [hsub] at h1
    have hle : mn.toNat - eff.toNat ≤ oi'.toNat := by omega
    have := Nat.mul_le_mul_left 1000000000 hle
    omega


theorem side_healthy {oi mn eff raw a : UInt64} (hmn : mn ≤ oi) (hEff : eff ≤ mn) (hle : oi - eff ≤ raw)
    (ha : a.toNat = if raw = 0 ∨ raw ≤ mn - eff then 1000000000 else 1000000000 * (mn - eff).toNat / raw.toNat)
    (hchk : eff < mn → 0 < raw.toNat → ADL_MIN.toNat ≤ a.toNat) (hz : eff = mn → raw.toNat = 0) :
    HealthyLeg raw (oi - eff) := by
  have hEo : eff ≤ oi := UInt64.le_trans hEff hmn
  have hOi' : (oi - eff).toNat = oi.toNat - eff.toNat := UInt64.toNat_sub_of_le _ _ hEo
  refine healthyLeg_of hle (fun hr => ?_)
  have hlt' : eff < mn := by
    by_cases he : eff = mn
    · have := hz he; omega
    · rw [UInt64.lt_iff_toNat_lt]
      have := UInt64.le_iff_toNat_le.mp hEff
      have h2 : eff.toNat ≠ mn.toNat := fun hh => he (UInt64.toNat_inj.mp hh)
      omega
  exact leg_floor hOi' hmn hEff ha (hchk hlt') hr

theorem adlActive_post {m : Ptr} (hv : SpanValid m Market.size) (side : UInt8) (rawClose : UInt64)
    {s1 s' : SvmState} (hSp : StackRoom s1 48)
    (h : adlActive m side rawClose s1 = .ok () s') :
    (WdArm side rawClose (Market.read s1 m) (Market.read s' m) ∨
      ((Market.read s' m).status = (Market.read s1 m).status ∧ ActArm side (Market.read s' m))) ∧
      StackStep s1 s' 40 := by
  unfold adlActive at h
  obtain ⟨oiL, s2, hk1, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hoiL, hs2⟩ := (Market.get_oiLong_ok_iff _ _ _ _).mp hk1
  have hs2' := hs2.symm; subst hs2'
  obtain ⟨oiS, s3, hk2, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
  obtain ⟨hoiS, hs3⟩ := (Market.get_oiShort_ok_iff _ _ _ _).mp hk2
  have hs3' := hs3.symm; subst hs3'
  obtain ⟨rL, s4, hk3, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
  obtain ⟨hrL, hs4⟩ := (Market.get_rawBasisLong_ok_iff _ _ _ _).mp hk3
  have hs4' := hs4.symm; subst hs4'
  obtain ⟨rS, s5, hk4, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
  obtain ⟨hrS, hs5⟩ := (Market.get_rawBasisShort_ok_iff _ _ _ _).mp hk4
  have hs5' := hs5.symm; subst hs5'
  dsimp only at h4
  obtain ⟨eP, sP, hP, h5⟩ := (bind_ok_iff _ _ _ _ _).mp h4
  obtain ⟨-, hst⟩ := proportionalOiForRawU64_spec (hSp.mono (by omega)) hP
  have rP : Market.read sP m = Market.read s1 m := Market.read_eq_of_memStackOr hv hst.2.1 (fun _ _ h => h)
  have hSp1 := StackStep.room_after (need := 40) (k := 8) (hSp.mono (by omega)) hst.1
  obtain ⟨rL', s6, hk6, h6⟩ := (bind_ok_iff _ _ _ _ _).mp h5
  obtain ⟨hle1, hv1, hn1, hs6⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hk6
  have hs6' := hs6.symm; subst hs6'
  obtain ⟨rS', s7, hk7, h7⟩ := (bind_ok_iff _ _ _ _ _).mp h6
  obtain ⟨hle2, hv2, hn2, hs7⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hk7
  have hs7' := hs7.symm; subst hs7'
  obtain ⟨a1, s8, hk8, h8⟩ := (bind_ok_iff _ _ _ _ _).mp h7
  obtain ⟨hA1, -, hst5⟩ := deriveAdlU64_spec (hSp1.mono (by omega)) hk8
  have r8 : Market.read s8 m = Market.read sP m := Market.read_eq_of_memStackOr hv hst5.2.1 (fun _ _ h => h)
  have hSp5 := StackStep.room_after (need := 24) (k := 8) (hSp1.mono (by omega)) hst5.1
  obtain ⟨a2, s9, hk9, h9⟩ := (bind_ok_iff _ _ _ _ _).mp h8
  obtain ⟨hA2, -, hst6⟩ := deriveAdlU64_spec (hSp5.mono (by omega)) hk9
  have r9 : Market.read s9 m = Market.read s8 m := Market.read_eq_of_memStackOr hv hst6.2.1 (fun _ _ h => h)
  have hSp6 := StackStep.room_after (need := 16) (k := 8) (hSp5.mono (by omega)) hst6.1
  have rA : Market.read s9 m = Market.read s1 m := by rw [r9, r8, rP]
  clear h h1 h2 h3 h4 h5 h6 h7 hP hk6 hk7 hk8 hk9
  generalize hmn : (if oiL < oiS then oiL else oiS) = mn at h9 hA1 hA2
  generalize heff : (if eP < mn then eP else mn) = eff at h9 hA1 hA2
  have hmnL : mn ≤ oiL := by
    rw [← hmn]; by_cases hl : oiL < oiS
    · simp only [hl, ↓reduceIte]; exact UInt64.le_refl _
    · simp only [hl, ↓reduceIte]; rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hl; omega
  have hmnS : mn ≤ oiS := by
    rw [← hmn]; by_cases hl : oiL < oiS
    · simp only [hl, ↓reduceIte]; rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hl; omega
    · simp only [hl, ↓reduceIte]; exact UInt64.le_refl _
  have hEff : eff ≤ mn := by
    rw [← heff]; by_cases hl : eP < mn
    · simp only [hl, ↓reduceIte]; rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hl; omega
    · simp only [hl, ↓reduceIte]; exact UInt64.le_refl _
  by_cases hbf : (((eff == mn) && decide ((if (side == SIDE_LONG) = true then rL' else rS') > 0)) ||
    (decide (eff < mn) && (decide (rL' > 0) && decide (a1 < ADL_MIN) || decide (rS' > 0) && decide (a2 < ADL_MIN)))) = true
  · simp only [hbf, ↓reduceIte] at h9
    have hSt6 : StackStep s1 s9 24 := stackLe hst.1 hst5.1 hst6.1
    obtain ⟨_, s10, hk10, h10⟩ := (bind_ok_iff _ _ _ _ _).mp h9
    have hsp10 := storeU8_sp hk10
    obtain ⟨r10, -⟩ := Market.read_after_set_status m STATUS_WINDDOWN s9 s10 hv hk10
    have hSp10 : StackRoom s10 16 := InvMkt.sr_of_sp hSp6 hsp10
    have hIdx := rA
    by_cases hSL : (side == SIDE_LONG) = true
    · simp only [hSL, ↓reduceIte] at h10
      obtain ⟨k, e⟩ := closeWD_long_kept hv rawClose hSp10 h10
      have hc := closeSingleLegSide_stack _ _ _ _ _ _ hSp10 h10
      rw [r10] at k e
      refine ⟨Or.inl ⟨by rw [k.1], ?_⟩, (StackStep.of_sp hSt6 hsp10).trans hc⟩
      simp only [hSL, ↓reduceIte]
      refine ⟨by rw [k.2.1, rA], by rw [k.2.2.1, rA], by rw [k.2.2.2, rA], ?_⟩
      rw [e, rA]
    · simp only [hSL, Bool.false_eq_true, ↓reduceIte] at h10
      obtain ⟨k, e⟩ := closeWD_short_kept hv rawClose hSp10 h10
      have hc := closeSingleLegSide_stack _ _ _ _ _ _ hSp10 h10
      rw [r10] at k e
      refine ⟨Or.inl ⟨by rw [k.1], ?_⟩, (StackStep.of_sp hSt6 hsp10).trans hc⟩
      simp only [hSL, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by rw [k.2.1, rA], by rw [k.2.2.1, rA], by rw [k.2.2.2, rA], ?_⟩
      rw [e, rA]
  · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h9
    have hSt6 : StackStep s1 s9 24 := stackLe hst.1 hst5.1 hst6.1
    obtain ⟨hq1, hq2, hL, hS, hRL, hRS, hSt⟩ := adlTail_read hv _ _ _ _ hSp6 h9
    rw [rA] at hSt
    refine ⟨Or.inr ⟨hSt, ?_⟩, hSt6.trans (adlTail_stack _ _ _ _ _ hSp6 h9)⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_and] at hbf
    obtain ⟨hb1, hb2⟩ := hbf
    have hlt : ∀ {x y : UInt64}, x < y ↔ x.toNat < y.toNat := UInt64.lt_iff_toNat_lt
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hneq : eff < mn ∨ eff = mn := by
      rcases Nat.lt_or_ge eff.toNat mn.toNat with hh | hh
      · exact Or.inl (hlt.mpr hh)
      · exact Or.inr (UInt64.toNat_inj.mp (Nat.le_antisymm (UInt64.le_iff_toNat_le.mp hEff) hh))
    have hchk1 : eff < mn → 0 < rL'.toNat → ADL_MIN.toNat ≤ a1.toNat := fun hl hr => by
      have := (hb2 hl).1 (by rw [gt_iff_lt, hlt, h0]; exact hr)
      rw [hlt] at this; omega
    have hchk2 : eff < mn → 0 < rS'.toNat → ADL_MIN.toNat ≤ a2.toNat := fun hl hr => by
      have := (hb2 hl).2 (by rw [gt_iff_lt, hlt, h0]; exact hr)
      rw [hlt] at this; omega
    have hHL : (0 < rL'.toNat → eff < mn) → HealthyLeg rL' (oiL - eff) := fun hg =>
      side_healthy hmnL hEff hq1 hA1 hchk1 (fun he => Classical.byContradiction fun hne => by
        have := hg (Nat.pos_of_ne_zero hne)
        rw [hlt] at this; have := congrArg UInt64.toNat he; omega)
    have hHS : (0 < rS'.toNat → eff < mn) → HealthyLeg rS' (oiS - eff) := fun hg =>
      side_healthy hmnS hEff hq2 hA2 hchk2 (fun he => Classical.byContradiction fun hne => by
        have := hg (Nat.pos_of_ne_zero hne)
        rw [hlt] at this; have := congrArg UInt64.toNat he; omega)
    have hsame : 0 < (if side = SIDE_LONG then rL' else rS').toNat → eff < mn := by
      intro hp
      rcases hneq with hl | he
      · exact hl
      · have := hb1 he
        rw [gt_iff_lt, hlt, h0] at this
        exact absurd hp this
    unfold ActArm
    simp only [hL, hS, hRL, hRS, beq_iff_eq]
    by_cases hSL : side = SIDE_LONG
    · simp only [hSL, ↓reduceIte] at hsame ⊢
      exact ⟨hHL hsame, fun hp => ⟨hHL hsame, hHS (fun _ => hsame hp)⟩⟩
    · simp only [hSL, ↓reduceIte] at hsame ⊢
      exact ⟨hHS hsame, fun hp => ⟨hHL (fun _ => hsame hp), hHS hsame⟩⟩


theorem WdArm.of_kept {side : UInt8} {rc : UInt64} {M M1 M' : Market} (a : WdArm side rc M M1)
    (k : FieldsKept M1 M') : WdArm side rc M M' := by
  obtain ⟨hs, ho⟩ := a
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k
  refine ⟨k1.trans hs, ?_⟩
  by_cases hl : (side == SIDE_LONG) = true
  · simp only [hl, ↓reduceIte] at ho ⊢
    exact ⟨k3.trans ho.1, k5.trans ho.2.1, k7.trans ho.2.2.1, k4.trans ho.2.2.2⟩
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at ho ⊢
    exact ⟨k2.trans ho.1, k4.trans ho.2.1, k6.trans ho.2.2.1, k5.trans ho.2.2.2⟩

theorem ActArm.of_kept {side : UInt8} {M1 M' : Market} (a : ActArm side M1) (k : FieldsKept M1 M') :
    ActArm side M' := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k
  unfold ActArm at a ⊢
  rw [k2, k3, k4, k5]
  exact a

/-- The victim `debitLegRaw` + `freeLegIfEmpty` join point only changes `Market.activeLegs`. -/
theorem debitFree_fields {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (rawClose curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s 40)
    (h : (do debitLegRaw m p slotIdx rawClose curSlot
             freeLegIfEmpty p slotIdx : SolanaM Unit) s = .ok () s') :
    FieldsKept (Market.read s m) (Market.read s' m) := by
  obtain ⟨u, s1, hk1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, -, ⟨a, hM1⟩, -⟩ := debitLegRaw_preserves_inv pf hi s s1 hSp hk1
  obtain ⟨-, -, -, hM2, -⟩ := freeLegIfEmpty_preserves_lockedMm pf hi s1 s' h2
  rw [hM2, hM1]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Post-state shape of the mode-0 ADL / wind-down tail, relative to the market `M` at tail entry. -/
def LiqTailPost (side : UInt8) (rawClose : UInt64) (M M' : Market) : Prop :=
  WdArm side rawClose M M' ∨ (M.status ≠ STATUS_WINDDOWN ∧ M'.status = M.status ∧ ActArm side M')

theorem mode0Phase_post {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (side : UInt8) (rawClose curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s 128)
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () s') :
    LiqTailPost side rawClose (Market.read s m) (Market.read s' m) := by
  unfold mode0Phase at h
  obtain ⟨st, s1, hk, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hv1, hs1⟩ := (Market.get_status_ok_iff _ _ _ _).mp hk
  have hs1' := hs1.symm; subst hs1'
  by_cases hw : (st == STATUS_WINDDOWN) = true
  · simp only [hw, ↓reduceIte] at h1
    have hwst : (Market.read s m).status = STATUS_WINDDOWN := by rw [← hv1]; exact beq_iff_eq.mp hw
    by_cases hl : (side == SIDE_LONG) = true
    · simp only [hl, ↓reduceIte] at h1
      obtain ⟨u, sB, hkc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
      obtain ⟨k, e⟩ := closeWD_long_kept pf.vm rawClose (hSp.mono (by omega)) hkc
      have stB := closeSingleLegSide_stack _ _ _ _ _ _ (hSp.mono (by omega)) hkc
      have kf := debitFree_fields pf hi rawClose curSlot
        (StackStep.room_after (need := 40) (k := 16) (hSp.mono (by omega)) stB) h2
      left
      refine WdArm.of_kept ⟨by rw [k.1]; exact hwst, ?_⟩ kf
      simp only [hl, ↓reduceIte]
      exact ⟨k.2.1, k.2.2.1, k.2.2.2, e⟩
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨u, sB, hkc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
      obtain ⟨k, e⟩ := closeWD_short_kept pf.vm rawClose (hSp.mono (by omega)) hkc
      have stB := closeSingleLegSide_stack _ _ _ _ _ _ (hSp.mono (by omega)) hkc
      have kf := debitFree_fields pf hi rawClose curSlot
        (StackStep.room_after (need := 40) (k := 16) (hSp.mono (by omega)) stB) h2
      left
      refine WdArm.of_kept ⟨by rw [k.1]; exact hwst, ?_⟩ kf
      simp only [hl, Bool.false_eq_true, ↓reduceIte]
      exact ⟨k.2.1, k.2.2.1, k.2.2.2, e⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h1
    have hnw : (Market.read s m).status ≠ STATUS_WINDDOWN := fun he => hw (by rw [hv1]; exact beq_iff_eq.mpr he)
    obtain ⟨u, sB, hkc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
    obtain ⟨hA, stB⟩ := adlActive_post pf.vm side rawClose (hSp.mono (by omega)) hkc
    have kf := debitFree_fields pf hi rawClose curSlot
      (StackStep.room_after (need := 40) (k := 40) (hSp.mono (by omega)) stB) h2
    rcases hA with hA | ⟨hst, hAct⟩
    · exact Or.inl (WdArm.of_kept hA kf)
    · exact Or.inr ⟨hnw, kf.1.trans hst, ActArm.of_kept hAct kf⟩


theorem LiqTailPost.active {side : UInt8} {rc : UInt64} {M M' : Market} (h : LiqTailPost side rc M M')
    (ha : M.status = STATUS_ACTIVE) :
    WdArm side rc M M' ∨ (M'.status = STATUS_ACTIVE ∧ ActArm side M') := by
  rcases h with h | ⟨-, hs, hA⟩
  · exact Or.inl h
  · exact Or.inr ⟨hs.trans ha, hA⟩

/-- **Issue #46 (compiled `handleLiquidate`, mode 0): the ADL floor is never violated on a live market.**
For a successful compiled `handleLiquidate` with `mode = 0`, let `M` be the market at the tail entry `sFee`
(after the vault-signed fee CPI) and `M'` the market at `sPost`. Then, with `rawClose` the exact compiled close
quantity (`liqRawClose`), either
* `WdArm`: the market is `STATUS_WINDDOWN` and **only the liquidated leg** was closed (`closeSingleLegSide`,
  `rawBasis` of the liquidated side dropped by exactly `rawClose`; the opposite side's `oi` / `rawBasis` / `adl`
  are untouched — nothing is snapped to `0`), or
* `ActArm` (market not wound down, `status' = status`): the liquidated side satisfies the `ADL_MIN` healthy-leg
  invariant (`rawBasis = 0 ∧ oi = 0`, or `rawBasis > 0 ∧ oi · ADL_ONE / rawBasis ≥ ADL_MIN`), so a healthy
  same-side leg is never zeroed or made dead; and whenever any liquidated-side `rawBasis` remains, **both** sides
  satisfy the invariant.
The second conjunct specialises this to `M.status = STATUS_ACTIVE` (`status' = STATUS_ACTIVE`).

Scope (honest): the opposite side is *not* guarded when the liquidation drains the liquidated side completely
(`eff = minOi ∧ sameSideRem = 0`): the compiled code then stores `oiOpp − minOi` with `rawOpp` untouched, which can
leave `rawOpp > 0 ∧ oiOpp = 0` (the designed full-ADL path to a dead leg, cleared by Op 13). The stack premise
`StackRoom sFee 128` and the tail-entry status `M.status = STATUS_ACTIVE` are premises because the fee CPI is
opaque here. `ADL_ONE = 10⁹` is the ADL scale (`Layout.lean`). -/
theorem handleLiquidate_active_preserves_adl_min_or_winddown {input : Ptr} {s sPost : SvmState}
    (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx rawClose : UInt64)
      (sIn sSettle sD4 sFresh sFee : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      rawClose = liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB ∧
      liqTail dex mkt victim tokProg pid n shortfall mode side rawClose curSlot mid freshCtx slotIdx sFee =
        .ok () sPost ∧
      (mode = 0 → StackRoom sFee 128 →
        LiqTailPost side rawClose (Market.read sFee (AccountView.dataPtr mkt))
          (Market.read sPost (AccountView.dataPtr mkt)) ∧
        ((Market.read sFee (AccountView.dataPtr mkt)).status = STATUS_ACTIVE →
          WdArm side rawClose (Market.read sFee (AccountView.dataPtr mkt))
            (Market.read sPost (AccountView.dataPtr mkt)) ∨
          ((Market.read sPost (AccountView.dataPtr mkt)).status = STATUS_ACTIVE ∧
            ActArm side (Market.read sPost (AccountView.dataPtr mkt))))) := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
    curSlot, mid, shortfall, freshCtx, sIn, sSettle, sD4, sFresh, hHead, hExt⟩ :=
    handleLiquidate_trigger_and_exact_fee hSp hPF h
  obtain ⟨-, -, liqFee, closeEff, sE, sFeeIn, sFee, -, -, -, -, hTail⟩ := hExt
  have hH := hHead
  obtain ⟨⟨hU, -⟩, -, hDMP, -, -, -, -, -, hi, -⟩ := hH
  refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
    curSlot, mid, shortfall, freshCtx, _, sIn, sSettle, sD4, sFresh, sFee, hHead, rfl, hTail, ?_⟩
  intro hm0 hRoom
  have hm1 : ¬ mode = 1 := by rw [hm0]; decide
  rw [liqTail_mode0 dex mkt victim tokProg pid n shortfall mode side _ curSlot mid freshCtx slotIdx hm1] at hTail
  have hP := mode0Phase_post (hPF dex mkt victim liqTok mint vault tokProg slice pid hU hDMP) hi side _ curSlot
    hRoom hTail
  exact ⟨hP, hP.active⟩

end Liquidation

/-! ### Op 12 anti-selective liquidation: siblings are fresh -/

section Siblings

open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.TypedLiqMode1
  LeanSVM.Verify.MathSpecs

/-- **F-08 (Op 12 anti-selective liquidation).** On a successful compiled `handleLiquidate` over
valid accounts, every *other* open leg `j ≠ slotIdx` of the victim's portfolio — read from the
**pre-execution** memory `s` — was refreshed in the current slot: `lastRefreshSlot = curSlot`.
(The freshness loop ran on the post-settle state `sD4`, so the sibling bytes are carried back to `s`
through the stack-only prefix, the settle's `Wall` footprint and the stack-only setup.) -/
theorem op12_anti_selective_sibling_fresh {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
        (Leg.read s (legPtrAt (AccountView.dataPtr victim) j)).active ≠ 0 →
        (Leg.read s (legPtrAt (AccountView.dataPtr victim) j)).side ≠ SIDE_FLAT →
        (Leg.read s (legPtrAt (AccountView.dataPtr victim) j)).lastRefreshSlot = curSlot := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sD4, sFresh, hHead, -⟩ :=
    handleLiquidate_trigger_and_exact_fee hSp hPF h
  refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, rawB,
    slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sD4, sFresh, hHead, ?_⟩
  obtain ⟨⟨hU, hMo, hCl, hMid, hFi, hSi, hSe⟩, hn, hDMP, hMD, hPD, hVM, hKN, hMode, hi, hSide, hRaw, hCur,
    hIn, hSetup, hRoomD4, hFreshEq, hFr, hStAll, hKeeps⟩ := hHead
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hU hDMP
  have hSpIn : StackRoom sIn (40 + 8 + 8) :=
    StackStep.room_after (need := 40 + 8 + 8) (k := 40) (hSp.mono (by omega)) hIn.2
  obtain ⟨D', M', H', L', c, -, -, -⟩ :=
    Percolator.Verify.TypedTradeWire1.o10_core pf hi curSlot (mode == 0) sIn sSettle shortfall
      (D := Dex.read sIn (AccountView.dataPtr dex)) (M := Market.read sIn (AccountView.dataPtr mkt))
      (H := PortfolioHeader.read sIn (AccountView.dataPtr victim))
      (L := Leg.read sIn (legPtrAt (AccountView.dataPtr victim) slotIdx)) rfl rfl rfl rfl hSpIn hSe
  intro j hj hne hAct hSideJ
  have e1 : Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) j) =
      Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j) :=
    Ctx.other_leg pf hi hj (Ne.symm hne) c
  have e0 : Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j) =
      Leg.read s (legPtrAt (AccountView.dataPtr victim) j) :=
    Leg.read_eq_of_memStackOr (pf.leg hj).vl hIn.1 (fun _ _ h => h)
  have e2 : Leg.read sD4 (legPtrAt (AccountView.dataPtr victim) j) =
      Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) j) :=
    Leg.read_eq_of_memStackOr (pf.leg hj).vl hSetup.1 (fun _ _ h => h)
  have hSnap := Percolator.Verify.TypedTradeAndLiqSpecs.checkAllLegsFreshLoop_snapshot
    (Percolator.Verify.TypedKernelInvPfl.portfolio_frame pf.vp) hRoomD4 hFreshEq j hj
  have e3 : Percolator.Verify.TypedTradeAndLiqSpecs.legAt sD4 (AccountView.dataPtr victim) j =
      Leg.read sD4 (legPtrAt (AccountView.dataPtr victim) j) := rfl
  rw [e3, e2, e1, e0] at hSnap
  exact hSnap hAct hSideJ

end Siblings

/-! ## Section F-12: Op 23 (`TradeWithMatcher`) and Op 11 (`Trade`) -/

section TradeOps

open Percolator.Core.TradeAndLiqOps Percolator.Core.Kernels

set_option hygiene false in
local macro "pk " h:ident " with " v:ident st:ident run:ident : tactic =>
  `(tactic| (have key := (bind_ok_iff _ _ _ _ _).mp $h
             clear $h
             obtain ⟨$v, $st, $run, $h⟩ := key))

set_option hygiene false in
local macro "pw " h:ident : tactic =>
  `(tactic| (have key := LeanSVM.Verify.bind_loadU64_ok $h
             clear $h
             have $h := key))

set_option hygiene false in
local macro "pb " h:ident : tactic =>
  `(tactic| (have key := LeanSVM.Verify.bind_loadU8_ok $h
             clear $h
             have $h := key))

private theorem ifRunT {α : Type} {p : Prop} [Decidable p] {a b : SolanaM α}
    {s t : SvmState} {v : α} (h : (if p then a else b) s = .ok v t) :
    (p ∧ a s = .ok v t) ∨ (¬ p ∧ b s = .ok v t) := by
  by_cases hp : p
  · exact Or.inl ⟨hp, by simpa only [ite_eq_left hp] using h⟩
  · exact Or.inr ⟨hp, by simpa only [ite_eq_right hp] using h⟩

private theorem reqOwner_pure (m k : Ptr) (e : UInt64) :
    PureM (PortfolioHeader.require_owner m k e) := by
  unfold PortfolioHeader.require_owner
  exact PureM.requireKeyEq _ _ _

private theorem reqMatcherCtx_pure (m k : Ptr) (e : UInt64) :
    PureM (PortfolioHeader.require_matcherCtx m k e) := by
  unfold PortfolioHeader.require_matcherCtx
  exact PureM.requireKeyEq _ _ _

set_option hygiene false in
local macro "pskipE " h:ident " by " pu:term : tactic =>
  `(tactic| (obtain ⟨_, _, hk, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h
             have e := (PureM.eq_state $pu hk).symm
             subst e))

/-- Per-leg facts of the Op 23 settlement loop, read at the loop's visit state `s`:
the instruction bytes `(mode, takerIsLong, maxQty, limitPrice)` of leg `i`, the economic direction
`buy` derived from them, and the matcher's returned `(execPrice, fillQty)`. -/
def MatcherLegFacts (s : SvmState) (ctx : Ptr) (i : UInt64) : Prop :=
  0 < (s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0)).toNat ∧
  s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0) ≤ MAX_PRICE ∧
  0 < (s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 8)).toNat ∧
  s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 8) ≤
    s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 2)) ∧
  (s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10)) ≠ 0 →
    (if (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18)) != 1 &&
          s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) != 0) ||
        (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18)) == 1 &&
          s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) == 0) then (1 : UInt8) else 0) ≠ 0 →
    s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0) ≤
      s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10))) ∧
  (s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10)) ≠ 0 →
    (if (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18)) != 1 &&
          s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) != 0) ||
        (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18)) == 1 &&
          s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) == 0) then (1 : UInt8) else 0) = 0 →
    s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10)) ≤
      s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0))

/-- The statement of one loop step (see `settleMatcherOffersLoop_leg_step`). -/
def MatcherLoopStep (dData takerData lpData ctx : Ptr) (i : UInt64) (s post : SvmState) : Prop :=
  ((i < MAX_LEGS ∧ i < s.readU64 (ctx + 24)) →
      MatcherLegFacts s ctx i ∧
      ∃ sNext : SvmState,
        (let argsBuf := s.readU64 (ctx + 32)
         let ixPtr := s.readU64 (ctx + 0)
         let mode := s.readU8 (ixPtr + (2 + i * 18))
         let takerIsLong := s.readU8 (ixPtr + (2 + i * 18 + 1))
         let limitPrice := s.readU64 (ixPtr + (2 + i * 18 + 10))
         let mkt := s.readU64 (s.readU64 (ctx + 8) + i * 8)
         let execPrice := s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0)
         let fillQty := s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 8)
         let sA := ((((s.writeU64 (argsBuf + 0) (AccountView.keyPtr mkt)).writeU64 (argsBuf + 8)
           mode.toUInt64).writeU8 (argsBuf + 9) (if limitPrice != 0 then 1 else 0)).writeU64
           (argsBuf + 16) fillQty).writeU64 (argsBuf + 24) execPrice
         (mode = 4 ∧ tradeNettedCore dData (AccountView.dataPtr mkt)
            (if takerIsLong != 0 then takerData else lpData)
            (if takerIsLong != 0 then lpData else takerData) argsBuf sA = .ok () sNext) ∨
         (mode ≠ 4 ∧ tradeCore dData (AccountView.dataPtr mkt)
            (if takerIsLong != 0 then takerData else lpData)
            (if takerIsLong != 0 then lpData else takerData) argsBuf sA = .ok () sNext)) ∧
        settleMatcherOffersLoop dData takerData lpData ctx (i + 1) sNext = .ok () post) ∧
    (¬ (i < MAX_LEGS ∧ i < s.readU64 (ctx + 24)) → post = s) 
/-- **One step of the Op 23 settlement loop.** If the loop runs from visit state `s` and leg `i` is
inside the loop guard, then leg `i`'s matcher quote satisfies `MatcherLegFacts`, and `tradeCore`
(`tradeNettedCore` for `mode = 4`) is called on the exact argument buffer
`[mktKey, mode, allowWideClose = (limitPrice ≠ 0), qty = fillQty, execPrice]`; the rest of the loop
runs from the state that call produced. -/
theorem settleMatcherOffersLoop_leg_step {dData takerData lpData ctx : Ptr} {i : UInt64}
    {s post : SvmState}
    (h : settleMatcherOffersLoop dData takerData lpData ctx i s = .ok () post) :
    MatcherLoopStep dData takerData lpData ctx i s post := by
  unfold MatcherLoopStep
  rw [settleMatcherOffersLoop] at h
  by_cases hi : i < MAX_LEGS
  · rw [dite_eq_left hi] at h
    pw h
    rcases ifRunT h with ⟨hk, h⟩ | ⟨hk, h⟩
    · refine ⟨fun _ => ?_, fun hn => absurd ⟨hi, hk⟩ hn⟩
      pw h
      pw h
      pw h
      pw h
      pw h
      pb h
      pb h
      pw h
      pw h
      pk h with quote sQ hQuote
      rcases quote with ⟨price, qty⟩
      dsimp only at h
      have hv := Percolator.Verify.TypedTradeAndLiqSpecs.matcherLeg_valid hQuote
      obtain ⟨hPr, hQt, hP1, hP2, hQ1, hQ2, hL1, hL2, hSQ⟩ := hv
      subst hSQ
      subst hPr hQt
      pk h with u1 s1 hS1
      obtain rfl := (storeU64_ok_iff _ _ _ _ _ _).mp hS1
      pk h with u2 s2 hS2
      obtain rfl := (storeU64_ok_iff _ _ _ _ _ _).mp hS2
      pk h with u3 s3 hS3
      obtain rfl := (storeU8_ok_iff _ _ _ _ _ _).mp hS3
      pk h with u4 s4 hS4
      obtain rfl := (storeU64_ok_iff _ _ _ _ _ _).mp hS4
      pk h with u5 s5 hS5
      obtain rfl := (storeU64_ok_iff _ _ _ _ _ _).mp hS5
      have hFacts : MatcherLegFacts sQ ctx i := by
        unfold MatcherLegFacts
        exact ⟨UInt64.lt_iff_toNat_lt.mp hP1, hP2, UInt64.lt_iff_toNat_lt.mp hQ1, hQ2, hL1, hL2⟩
      refine ⟨hFacts, ?_⟩
      rcases ifRunT h with ⟨hNet, h⟩ | ⟨hPlain, h⟩
      · pk h with traded sN hTrade
        cases traded
        exact ⟨sN, Or.inl ⟨beq_iff_eq.mp hNet, hTrade⟩, h⟩
      · pk h with traded sN hTrade
        cases traded
        exact ⟨sN, Or.inr ⟨fun he => hPlain (beq_iff_eq.mpr he), hTrade⟩, h⟩
    · refine ⟨fun hh => absurd hh.2 hk, fun _ => ?_⟩
      exact ((pure_ok_iff _ _ _ _).mp h).2
  · rw [dite_eq_right hi] at h
    refine ⟨fun hh => absurd hh.1 hi, fun _ => ?_⟩
    exact ((pure_ok_iff _ _ _ _).mp h).2


set_option hygiene false in
local macro "pkk " h:ident " with " v:ident st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

set_option hygiene false in
local macro "psk " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

set_option hygiene false in
local macro "pcc " h:ident " with " hc:ident : tactic =>
  `(tactic| obtain ⟨$hc, $h⟩ := LeanSVM.Verify.bind_require_ok $h)

private theorem twmUnpack_pure (input : Ptr) :
    PureM (Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack input) := by
  unfold Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack LeanSVM.Verify.unpack6
  refine PureM.bind (PureM.parseStrict6 input _) fun x => ?_
  rcases x with ⟨a0, a1, a2, a3, a4, a5, ixS, pid⟩
  exact PureM.pure _

/-- **F-12 (Op 23 binds `limit` and `buy`).** A successful compiled `handleTradeWithMatcher` unpacks its
accounts, bounds `k` by the instruction byte, validates the matcher header (`afterCpi`, the state after the
matcher CPI, is tied through `validateMatcherHeader`), writes the settlement context
`ctxBuf = s.stackSp − 40 − 64 − 416 − 56` (`+0 = ix.ptr`, `+16 = matcher data`, `+24 = k`) and runs the
loop from `settlePre`. Because `settlePre.readU64 (ctxBuf + 24) = k ≥ 1`, leg `0` runs, and
`MatcherLoopStep` (proved by `settleMatcherOffersLoop_leg_step` for *every* visit state of the loop)
gives, per leg, the instruction-byte-derived `buy` direction, `execPrice` respecting `limitPrice`
(`buy → execPrice ≤ limitPrice`, `¬buy → execPrice ≥ limitPrice`, when `limitPrice ≠ 0`),
`0 < fillQty ≤ maxQty`, `0 < execPrice ≤ MAX_PRICE`, and the exact `tradeCore` argument buffer. -/
theorem handleTradeWithMatcher_binds_limit_and_buy {input : Ptr} {s post : SvmState}
    (hLo : 700 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNe : s.stackSp - 40 ≠ 0)
    (h : handleTradeWithMatcher input s = .ok () post) :
    ∃ (dex taker owner lp prog mctx : AccountView) (n first : UInt64) (ix : LeanSVM.ByteSlice)
      (pid : Ptr) (oix : LeanSVM.ByteSlice) (oprog : Ptr) (k : UInt64) (ctxBuf : Ptr)
      (afterCpi hdrSt settlePre : SvmState),
      Input.parseIxOnly input s = .ok (n, first, ix, pid) s ∧
      k = (s.readU8 (ix.ptr + 1)).toUInt64 ∧ 1 ≤ k ∧ k ≤ MAX_LEGS ∧
      Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack input s =
        .ok (dex, taker, owner, lp, prog, mctx, oix, oprog) s ∧
      validateMatcherHeader (AccountView.dataPtr mctx)
        (s.readU64 (AccountView.dataPtr mctx + MatcherRetHeader.seqOff) + 1) afterCpi = .ok () hdrSt ∧
      ctxBuf = s.stackSp - 40 - 64 - 416 - 56 ∧
      settlePre.readU64 (ctxBuf + 0) = ix.ptr ∧
      settlePre.readU64 (ctxBuf + 16) = AccountView.dataPtr mctx ∧
      settlePre.readU64 (ctxBuf + 24) = k ∧ (0 : UInt64) < settlePre.readU64 (ctxBuf + 24) ∧
      MatcherLoopStep (AccountView.dataPtr dex) (AccountView.dataPtr taker) (AccountView.dataPtr lp)
        ctxBuf 0 settlePre post ∧
      settleMatcherOffersLoop (AccountView.dataPtr dex) (AccountView.dataPtr taker)
        (AccountView.dataPtr lp) ctxBuf 0 settlePre = .ok () post := by
  unfold handleTradeWithMatcher at h
  pkk h with source parsePre hParse
  rcases source with ⟨n, first, slice, pid⟩
  have hPs : parsePre = s := PureM.parseIxOnly input s _ _ hParse
  rw [hPs] at hParse
  dsimp only at h
  pcc h with hMin
  pkk h with k8 stateK hK8
  have hk8v : k8 = s.readU8 (slice.ptr + 1) := by
    have := ((loadU8_ok_iff _ _ _ _ _).mp hK8).1
    rw [hPs] at this
    exact this
  have hSK : stateK = s := by rw [((loadU8_ok_iff _ _ _ _ _).mp hK8).2, hPs]
  rw [hSK] at h
  pcc h with hK
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hK
  pcc h with hCount
  pcc h with hLength
  pkk h with accounts parsed hAccounts
  have hPa : parsed = s := twmUnpack_pure input s _ _ hAccounts
  rw [hPa] at hAccounts h
  rcases accounts with ⟨dex, taker, owner, lp, prog, ctx, otherIx, otherProg⟩
  dsimp only at h
  pskipE h by (PureM.nextCursor _) -- first market cursor
  pskipE h by (orc_signer_pure _) -- taker signature
  pskipE h by (orc_writable_pure _) -- DEX writable
  pskipE h by (orc_writable_pure _) -- taker writable
  pskipE h by (orc_writable_pure _) -- LP writable
  pskipE h by (orc_writable_pure _) -- context writable
  pskipE h by (PureM.requireKeyNe _ _ _) -- distinct portfolios
  pskipE h by (pureMagic _ _ _ _ _) -- DEX owner and magic
  pskipE h by (pureMagic _ _ _ _ _) -- taker owner and magic
  pskipE h by (pureMagic _ _ _ _ _) -- LP owner and magic
  pskipE h by (Percolator.Verify.TypedLiqMode1.requireDexP_pure _ _ _) -- taker DEX key
  pskipE h by (Percolator.Verify.TypedLiqMode1.requireDexP_pure _ _ _) -- LP DEX key
  pskipE h by (reqOwner_pure _ _ _) -- taker owner key
  pskipE h by (pureZeroKey' _) -- zero matcher context probe
  pcc h with hBound
  pskipE h by (reqMatcherCtx_pure _ _ _) -- LP context key
  pskipE h by (PureM.isExecutable _) -- executable flag
  pcc h with hExec
  pskipE h by (PureM.requireKeyNe _ _ _) -- external program
  pskipE h by (PureM.requireKeyEq _ _ _) -- context owner
  pskipE h by (PureM.dataLen _) -- context size
  pcc h with hSize
  pw h -- previous sequence
  pkk h with curSlot sCk hCk -- clock
  pkk h with mktArr sMa hMa -- market array
  pkk h with request reqState hReq
  pkk h with context contextState hContext -- context buffer
  have hClk : LeanSVM.getClockSlot s = .ok curSlot sCk := (kernClock_iff curSlot s sCk).mp hCk
  obtain ⟨-, hSpCk, -⟩ := getClockSlot_ok_spec curSlot s sCk (by omega) hNe hClk
  obtain ⟨hMaP, hMaS⟩ := (stackAlloc_ok_iff _ _ _ _).mp hMa
  obtain ⟨hRqP, hRqS⟩ := (stackAlloc_ok_iff _ _ _ _).mp hReq
  obtain ⟨hCxP, hCxS⟩ := (stackAlloc_ok_iff _ _ _ _).mp hContext
  have e64 : ((64 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 64 := by decide
  have e416 : ((416 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 416 := by decide
  have e56 : ((56 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 56 := by decide
  rw [e64] at hMaP
  rw [e416] at hRqP
  rw [e56] at hCxP
  have hMaSp : sMa.stackSp = mktArr := by rw [hMaS]
  have hRqSp : reqState.stackSp = request := by rw [hRqS]
  have hCtxEq : context = s.stackSp - 40 - 64 - 416 - 56 := by
    rw [hCxP, hRqSp, hRqP, hMaSp, hMaP, hSpCk]
  have hCtxNW : context.toNat + 56 ≤ s.stackSp.toNat := by
    have e1 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (40 : UInt64).toNat = 40 := rfl; omega))
        |>.trans (by rfl)
    have e2 : (s.stackSp - 40 - 64).toNat = s.stackSp.toNat - 40 - 64 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [e1]; have : (64 : UInt64).toNat = 64 := rfl; omega)) |>.trans (by rw [e1]; rfl)
    have e3 : (s.stackSp - 40 - 64 - 416).toNat = s.stackSp.toNat - 40 - 64 - 416 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [e2]; have : (416 : UInt64).toNat = 416 := rfl; omega)) |>.trans (by rw [e2]; rfl)
    have e4 : (s.stackSp - 40 - 64 - 416 - 56).toNat = s.stackSp.toNat - 40 - 64 - 416 - 56 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [e3]; have : (56 : UInt64).toNat = 56 := rfl; omega)) |>.trans (by rw [e3]; rfl)
    rw [hCtxEq, e4]; omega
  have hNWc : ∀ off : Nat, off ≤ 56 → context.toNat + off ≤ 2 ^ 64 := by
    intro off ho
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega
  psk h -- request tag
  psk h -- request count
  pw h -- LP capital
  psk h -- request capital
  psk h -- request slot
  psk h -- request sequence
  psk h -- context DEX key
  psk h -- context program ID
  psk h -- context instruction
  psk h -- context markets
  psk h -- context request
  psk h -- context count
  psk h -- context slot
  pkk h with extra afterMarkets hOffers
  rcases ifRunT h with ⟨hExtraPresent, h⟩ | ⟨hExtraMissing, h⟩ <;>
    (first
     | have hPresent := hExtraPresent
       psk h -- distinct extra account marker
       pcc h with hExtra
     | skip) <;>
    pkk h with called afterCpi hCpi
  all_goals
    pkk h with validated headerState hHeader
    have hHeaderOk := Percolator.Verify.TypedTradeAndLiqSpecs.matcherHeader_valid hHeader
    psk h -- freshness buffer
    psk h -- freshness program ID
    psk h -- freshness market array
    psk h -- freshness array count
    psk h -- freshness trail start
    psk h -- freshness trail count
    psk h -- core arguments buffer
    psk h -- core arguments freshness pointer
    pkk h with w1 sW1 hW1
    pkk h with w2 sW2 hW2
    pkk h with w3 sW3 hW3
    pkk h with w4 sW4 hW4
    pkk h with w5 settlePre hW5
    have hs1 := (storeU64_ok_iff _ _ _ _ _ _).mp hW1
    have hs2 := (storeU64_ok_iff _ _ _ _ _ _).mp hW2
    have hs3 := (storeU64_ok_iff _ _ _ _ _ _).mp hW3
    have hs4 := (storeU64_ok_iff _ _ _ _ _ _).mp hW4
    have hs5 := (storeU64_ok_iff _ _ _ _ _ _).mp hW5
    have rb24 : settlePre.readU64 (context + 24) = k8.toUInt64 := by
      rw [hs5, readU64_writeU64_field_disj _ context 24 32 _ (by decide)
          (by have := hNWc 56 (by omega); have : (24 : UInt64).toNat = 24 := rfl; omega)
          (by have := hNWc 56 (by omega); have : (32 : UInt64).toNat = 32 := rfl; omega),
        hs4, readU64_writeU64_same']
    have rb16 : settlePre.readU64 (context + 16) = AccountView.dataPtr ctx := by
      rw [hs5, readU64_writeU64_field_disj _ context 16 32 _ (by decide)
          (by have := hNWc 56 (by omega); have : (16 : UInt64).toNat = 16 := rfl; omega)
          (by have := hNWc 56 (by omega); have : (32 : UInt64).toNat = 32 := rfl; omega),
        hs4, readU64_writeU64_field_disj _ context 16 24 _ (by decide)
          (by have := hNWc 56 (by omega); have : (16 : UInt64).toNat = 16 := rfl; omega)
          (by have := hNWc 56 (by omega); have : (24 : UInt64).toNat = 24 := rfl; omega),
        hs3, readU64_writeU64_same']
    have rb0 : settlePre.readU64 (context + 0) = slice.ptr := by
      rw [hs5, readU64_writeU64_field_disj _ context 0 32 _ (by decide)
          (by have := hNWc 56 (by omega); have h0 : (0 : UInt64).toNat = 0 := rfl; omega) (by have := hNWc 56 (by omega); have : (32 : UInt64).toNat = 32 := rfl; omega),
        hs4, readU64_writeU64_field_disj _ context 0 24 _ (by decide)
          (by have := hNWc 56 (by omega); have h0 : (0 : UInt64).toNat = 0 := rfl; omega) (by have := hNWc 56 (by omega); have : (24 : UInt64).toNat = 24 := rfl; omega),
        hs3, readU64_writeU64_field_disj _ context 0 16 _ (by decide)
          (by have := hNWc 56 (by omega); have h0 : (0 : UInt64).toNat = 0 := rfl; omega) (by have := hNWc 56 (by omega); have : (16 : UInt64).toNat = 16 := rfl; omega),
        hs2, readU64_writeU64_field_disj _ context 0 8 _ (by decide)
          (by have := hNWc 56 (by omega); have h0 : (0 : UInt64).toNat = 0 := rfl; omega) (by have := hNWc 56 (by omega); have : (8 : UInt64).toNat = 8 := rfl; omega),
        hs1, readU64_writeU64_same']
    have hKpos : (0 : UInt64) < settlePre.readU64 (context + 24) := by
      rw [rb24]
      apply UInt64.lt_iff_toNat_lt.mpr
      have h1 : (1 : UInt64).toNat ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hK.1
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have h1' : (1 : UInt64).toNat = 1 := rfl
      omega
    refine ⟨dex, taker, owner, lp, prog, ctx, n, first, slice, pid, otherIx, otherProg, k8.toUInt64,
      context, afterCpi, headerState, settlePre, hParse, by rw [hk8v], hK.1, hK.2, hAccounts, ?_,
      hCtxEq, rb0, rb16, rb24, hKpos, settleMatcherOffersLoop_leg_step h, h⟩
    exact hHeader

/-- Exact compiled trade-fee formula (`computeMarginReq`): `⌈⌈qty·mark / POS_SCALE⌉ · bps / BPS_DEN⌉`
(and `0` for a zero quantity). -/
theorem computeMarginReq_exact (effQty markPrice bps r : UInt64) (s s' : SvmState)
    (hsp : 16 ≤ s.stackSp.toNat) (h : computeMarginReq effQty markPrice bps s = .ok r s') :
    (effQty = 0 ∧ r = 0) ∨
    (effQty ≠ 0 ∧ r.toNat =
      (((effQty.toNat * markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * bps.toNat +
        BPS_DEN.toNat - 1) / BPS_DEN.toNat) := by
  unfold computeMarginReq at h
  by_cases h0 : effQty = 0
  · left
    have hb : (effQty == 0) = true := beq_iff_eq.mpr h0
    simp only [hb, ↓reduceIte] at h
    obtain ⟨hr, _⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨h0, hr⟩
  · right
    have hb : (effQty == 0) = false := beq_eq_false_iff_ne.mpr h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨q1, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨-, hq1, hSp1, hMem1⟩ := mulDiv64Ceil_ok_spec _ _ _ _ s s1 (by omega) h1
    have hsp1 : 8 ≤ s1.stackSp.toNat := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hSp1 with hh | hh
      · rw [hh]; omega
      · rw [hh, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h8]; omega)), h8]; omega
    obtain ⟨-, hq2, -, -⟩ := mulDiv64Ceil_ok_spec _ _ _ _ s1 s' hsp1 h2
    exact ⟨h0, by rw [hq2, hq1]⟩

/-- Exact compiled spread clamp (`applyExecSpread` with `clampSpread = true`): a successful call with a
non-zero `execPrice ≠ markPrice` satisfies `|execPrice − markP| ≤ ⌊markP · (imBps − mmBps) / BPS_DEN⌋`,
with `markP`, `imBps`, `mmBps` read from the market at the call state `s`. -/
theorem applyExecSpread_clamp_band (mData fL fS qty execPrice : UInt64) (s s' : SvmState)
    (hsp : 8 ≤ s.stackSp.toNat)
    (h : applyExecSpread mData fL fS qty execPrice true s = .ok () s') :
    execPrice = 0 ∨ execPrice = (Market.read s mData).markPrice ∨
    (if execPrice > (Market.read s mData).markPrice then execPrice - (Market.read s mData).markPrice
      else (Market.read s mData).markPrice - execPrice).toNat ≤
      (Market.read s mData).markPrice.toNat *
        ((Market.read s mData).imBps - (Market.read s mData).mmBps).toNat / BPS_DEN.toNat := by
  unfold applyExecSpread at h
  by_cases h0 : (execPrice == 0) = true
  · exact Or.inl (beq_iff_eq.mp h0)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨markP, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hMk, hs1⟩ := (Market.get_markPrice_ok_iff _ _ _ _).mp h1
    rw [hs1] at h
    by_cases h2 : (execPrice == markP) = true
    · right; left
      exact (beq_iff_eq.mp h2).trans hMk
    · rw [ite_eq_right h2] at h
      right; right
      obtain ⟨imB, s2, h3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨hIm, hs2⟩ := (Market.get_imBps_ok_iff _ _ _ _).mp h3
      rw [hs2] at h
      obtain ⟨mmB, s3, h4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨hMm, hs3⟩ := (Market.get_mmBps_ok_iff _ _ _ _).mp h4
      rw [hs3] at h
      obtain ⟨maxSlip, s4, h5, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hq, -, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ hsp h5
      obtain ⟨hReq, -⟩ := bind_require_ok h
      have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hReq)
      rw [hq] at hLe
      rw [← hMk, ← hIm, ← hMm]
      exact hLe



private theorem readU8_writeU64_same' (s : SvmState) (a v : UInt64) :
    (s.writeU64 a v).readU8 a = v.toUInt8 := by
  have ne : ∀ b : UInt64, (∃ k : Nat, 1 ≤ k ∧ k ≤ 7 ∧ b.toNat = (a.toNat + k) % 2 ^ 64) →
      (a = b) = False := by
    rintro b ⟨k, hk1, hk2, hb⟩
    apply eq_false
    intro h
    have := congrArg UInt64.toNat h
    have ha := a.toNat_lt
    omega
  have t1 : (a = a + 1) = False := ne _ ⟨1, by omega, by omega, by simp [UInt64.toNat_add]⟩
  have t2 : (a = a + 2) = False := ne _ ⟨2, by omega, by omega, by simp [UInt64.toNat_add]⟩
  have t3 : (a = a + 2 + 1) = False := ne _ ⟨3, by omega, by omega, by simp [UInt64.toNat_add]⟩
  have t4 : (a = a + 4) = False := ne _ ⟨4, by omega, by omega, by simp [UInt64.toNat_add]⟩
  have t5 : (a = a + 4 + 1) = False := ne _ ⟨5, by omega, by omega, by simp [UInt64.toNat_add]⟩
  have t6 : (a = a + 4 + 2) = False := ne _ ⟨6, by omega, by omega, by simp [UInt64.toNat_add]⟩
  have t7 : (a = a + 4 + 2 + 1) = False := ne _ ⟨7, by omega, by omega, by simp [UInt64.toNat_add]⟩
  simp [SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    t1, t2, t3, t4, t5, t6, t7]

private theorem ifPure2 {c : Prop} [Decidable c] {β : Type} {m0 : SolanaM AccountView}
    {m1 : AccountView → SolanaM UInt64} (hm0 : PureM m0) (hm1 : ∀ a, PureM (m1 a))
    {jp : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then (m0 >>= fun a => m1 a >>= jp) else (pure 0 >>= jp)) s = .ok r s') :
    ∃ ts, jp ts s = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨a, ha, h⟩ := bind_pureM_ok hm0 h
    obtain ⟨ts, hts, h⟩ := bind_pureM_ok (hm1 a) h
    exact ⟨ts, h⟩
  · simp only [hc, ↓reduceIte] at h
    exact ⟨0, h⟩

private theorem tradeUnpack_pure (input : Ptr) :
    PureM (Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input) := by
  unfold Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack
  refine PureM.bind (PureM.parse6 input) fun x => ?_
  rcases x with ⟨a0, a1, a2, a3, a4, a5, ixS, pid⟩
  exact PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.requireNonDup _ _) fun _ =>
    PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.requireNonDup _ _) fun _ =>
    PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.resolveDup _ _ _ _) fun _ =>
    PureM.pure _

/-- **F-12 (Op 11, argument wiring only — no band, no fee bound).** A successful compiled `handleTrade` reads `mode`, `qty`
and `execPrice` from the instruction bytes (`execPrice = 0` when the instruction is shorter than 18 bytes,
which disables the spread), rejects `execPrice > MAX_PRICE`, and calls `tradeCore`
(`tradeNettedCore` for `mode = 4`) on an argument buffer carrying `allowWideClose = 1`,
`qty` and `execPrice`. Hence `applyExecSpread` is invoked with `clampSpread = false` in mode 1
(`allowWideClose ≠ 0`), and with the default clamp (`applyExecSpread_clamp_band`) in the open and
hand-off arms; the fee is `computeMarginReq` (`computeMarginReq_exact`). This theorem itself states only the
argument buffer wiring and the dispatch to `tradeCore` / `tradeNettedCore`; the band and fee facts are the
separate theorems named above. -/
theorem handleTrade_arg_wiring {input : Ptr} {s post : SvmState}
    (hLo : 128 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleTrade input s = .ok () post) :
    ∃ (dex mkt pflL ownerL pflS ownerS : AccountView) (ix : LeanSVM.ByteSlice) (pid args : Ptr)
      (sA : SvmState),
      Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s = .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid) s ∧
      10 ≤ ix.len.toNat ∧ args = s.stackSp - 8 - 40 - 40 ∧
      (if ix.len ≥ 18 then s.readU64 (ix.ptr + 10) else 0) ≤ MAX_PRICE ∧
      sA.stackSp = args ∧ sA.readU8 (args + 8) = s.readU8 (ix.ptr + 1) ∧
      sA.readU8 (args + 9) = 1 ∧ sA.readU64 (args + 16) = s.readU64 (ix.ptr + 2) ∧
      sA.readU64 (args + 24) = (if ix.len ≥ 18 then s.readU64 (ix.ptr + 10) else 0) ∧
      ((s.readU8 (ix.ptr + 1) = 4 ∧
          tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post) ∨
        (s.readU8 (ix.ptr + 1) ≠ 4 ∧
          tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post)) := by
  unfold handleTrade at h
  have k0 := bind_pureM_ok (tradeUnpack_pure input) h
  clear h
  obtain ⟨⟨dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid⟩, hU, h⟩ := k0
  dsimp only at h
  pReq hLen
  pPureU (orc_signer_pure _)
  pPureU (orc_signer_pure _)
  pPureU (orc_writable_pure _)
  pPureU (orc_writable_pure _)
  pPureU (orc_writable_pure _)
  pPureU (orc_writable_pure _)
  pPureU (PureM.requireKeyNe _ _ _)
  pPureU (pureMagic _ _ _ _ _)
  pPureU (pureMagic _ _ _ _ _)
  pPureU (pureMagic _ _ _ _ _)
  pPureU (pureMagic _ _ _ _ _)
  pPureU (Percolator.Verify.TypedLiqMode1.requireDexM_pure _ _ _)
  pPureU (Percolator.Verify.TypedLiqMode1.requireDexP_pure _ _ _)
  pPureU (Percolator.Verify.TypedLiqMode1.requireDexP_pure _ _ _)
  pPureU (reqOwner_pure _ _ _)
  pPureU (reqOwner_pure _ _ _)
  replace h := bind_loadU8_ok h
  replace h := bind_loadU64_ok h
  have key2 := ifJp h
  clear h
  obtain ⟨ep, sa, hF, h⟩ := key2
  obtain ⟨hsa, hep⟩ := condLoad64 hF
  rw [hsa] at h
  pReq hMaxP
  have key3 := bind_pureM_ok (PureM.numAccounts input) h
  clear h
  obtain ⟨nAccs, hN, h⟩ := key3
  have key4 := ifPure2 (PureM.nextCursor _) (fun _ => PureM.nextCursor _) h
  clear h
  obtain ⟨ts, h⟩ := key4
  have hAl8 : ((8 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 8 := by decide
  have hAl40 : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  have sp64 : ∀ (st : SvmState) (a v : UInt64), (st.writeU64 a v).stackSp = st.stackSp :=
    fun _ _ _ => rfl
  have sp8 : ∀ (st : SvmState) (a : UInt64) (v : UInt8), (st.writeU8 a v).stackSp = st.stackSp :=
    fun _ _ _ => rfl
  have k5 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨mktArr, s1, hA1, h⟩ := k5
  obtain ⟨hm1, hs1⟩ := (stackAlloc_ok_iff _ _ _ _).mp hA1
  rw [hAl8] at hm1
  have k6 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨u2, s2, hS2, h⟩ := k6
  have hs2 := (storeU64_ok_iff _ _ _ _ _ _).mp hS2
  have k7 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨fc, s3, hA3, h⟩ := k7
  obtain ⟨hf3, hs3⟩ := (stackAlloc_ok_iff _ _ _ _).mp hA3
  rw [hAl40] at hf3
  have k8 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨u4, s4, hS4, h⟩ := k8
  have hs4 := (storeU64_ok_iff _ _ _ _ _ _).mp hS4
  have k9 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨u5, s5, hS5, h⟩ := k9
  have hs5 := (storeU64_ok_iff _ _ _ _ _ _).mp hS5
  have k10 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨u6, s6, hS6, h⟩ := k10
  have hs6 := (storeU64_ok_iff _ _ _ _ _ _).mp hS6
  have k11 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨u7, s7, hS7, h⟩ := k11
  have hs7 := (storeU64_ok_iff _ _ _ _ _ _).mp hS7
  have k12 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨u8, s8, hS8, h⟩ := k12
  have hs8 := (storeU64_ok_iff _ _ _ _ _ _).mp hS8
  have k13 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨args, s9, hA9, h⟩ := k13
  obtain ⟨ha9, hs9⟩ := (stackAlloc_ok_iff _ _ _ _).mp hA9
  rw [hAl40] at ha9
  have k14 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨u10, s10, hS10, h⟩ := k14
  have hs10 := (storeU64_ok_iff _ _ _ _ _ _).mp hS10
  have k15 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨u11, s11, hS11, h⟩ := k15
  have hs11 := (storeU64_ok_iff _ _ _ _ _ _).mp hS11
  have k16 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨u12, s12, hS12, h⟩ := k16
  have hs12 := (storeU8_ok_iff _ _ _ _ _ _).mp hS12
  have k17 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨u13, s13, hS13, h⟩ := k17
  have hs13 := (storeU64_ok_iff _ _ _ _ _ _).mp hS13
  have k18 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨u14, s14, hS14, h⟩ := k18
  have hs14 := (storeU64_ok_iff _ _ _ _ _ _).mp hS14
  have k19 := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨u15, s15, hS15, h⟩ := k19
  have hs15 := (storeU64_ok_iff _ _ _ _ _ _).mp hS15
  -- stack arithmetic
  have hSp1 : s1.stackSp = mktArr := by rw [hs1]
  have hSp2 : s2.stackSp = mktArr := by rw [hs2, sp64, hSp1]
  have hSp3 : s3.stackSp = fc := by rw [hs3]
  have hSp4 : s4.stackSp = fc := by rw [hs4, sp64, hSp3]
  have hSp5 : s5.stackSp = fc := by rw [hs5, sp64, hSp4]
  have hSp6 : s6.stackSp = fc := by rw [hs6, sp64, hSp5]
  have hSp7 : s7.stackSp = fc := by rw [hs7, sp64, hSp6]
  have hSp8 : s8.stackSp = fc := by rw [hs8, sp64, hSp7]
  have hfc : fc = s.stackSp - 8 - 40 := by rw [hf3, hSp2, hm1]
  have hargs : args = s.stackSp - 8 - 40 - 40 := by rw [ha9, hSp8, hfc]
  have hSpS : STACK_MEM_HI.toNat ≤ 2 ^ 64 := by decide
  have hArgsN : args.toNat + 40 ≤ s.stackSp.toNat := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have e1 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h8]; omega)) |>.trans (by rw [h8])
    have e2 : (s.stackSp - 8 - 40).toNat = s.stackSp.toNat - 8 - 40 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e1, h40]; omega)) |>.trans
        (by rw [e1, h40])
    have e3 : (s.stackSp - 8 - 40 - 40).toNat = s.stackSp.toNat - 8 - 40 - 40 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e2, h40]; omega)) |>.trans
        (by rw [e2, h40])
    rw [hargs, e3]; omega
  have hArgsHi : STACK_MEM_HI.toNat ≥ s.stackSp.toNat := hHi
  have hNW : ∀ off : Nat, off ≤ 40 → args.toNat + off ≤ 2 ^ 64 := by
    intro off ho
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega
  have hQ16 : s15.readU64 (args + 16) = s.readU64 (ix.ptr + 2) := by
    have e32 : (16 : UInt64).toNat = 16 := rfl
    have e24 : (24 : UInt64).toNat = 24 := rfl
    have e32' : (32 : UInt64).toNat = 32 := rfl
    rw [hs15, readU64_writeU64_field_disj _ args 16 32 _ (by decide)
        (by have := hNW 40 (by omega); omega) (by have := hNW 40 (by omega); omega),
      hs14, readU64_writeU64_field_disj _ args 16 24 _ (by decide)
        (by have := hNW 40 (by omega); omega) (by have := hNW 40 (by omega); omega),
      hs13, readU64_writeU64_same']
  have hE24 : s15.readU64 (args + 24) = ep := by
    have e24 : (24 : UInt64).toNat = 24 := rfl
    have e32' : (32 : UInt64).toNat = 32 := rfl
    rw [hs15, readU64_writeU64_field_disj _ args 24 32 _ (by decide)
        (by have := hNW 40 (by omega); omega) (by have := hNW 40 (by omega); omega),
      hs14, readU64_writeU64_same']
  have hW9 : s15.readU8 (args + 9) = 1 := by
    have e9 : (9 : UInt64).toNat = 9 := rfl
    have e16 : (16 : UInt64).toNat = 16 := rfl
    have e24 : (24 : UInt64).toNat = 24 := rfl
    have e32' : (32 : UInt64).toNat = 32 := rfl
    rw [hs15, readU8_writeU64_field_disj _ args 9 32 _ (by decide)
        (by have := hNW 40 (by omega); omega) (by have := hNW 40 (by omega); omega),
      hs14, readU8_writeU64_field_disj _ args 9 24 _ (by decide)
        (by have := hNW 40 (by omega); omega) (by have := hNW 40 (by omega); omega),
      hs13, readU8_writeU64_field_disj _ args 9 16 _ (by decide)
        (by have := hNW 40 (by omega); omega) (by have := hNW 40 (by omega); omega),
      hs12, readU8_writeU8_same]
  have hLen10 : 10 ≤ ix.len.toNat := by
    have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLen)
    have h10 : (10 : UInt64).toNat = 10 := rfl
    rwa [h10] at this
  have hSpA : s15.stackSp = args := by
    rw [hs15, sp64, hs14, sp64, hs13, sp64, hs12, sp8, hs11, sp64, hs10, sp64, hs9]
  have hM8 : s15.readU8 (args + 8) = s.readU8 (ix.ptr + 1) := by
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have e16 : (16 : UInt64).toNat = 16 := rfl
    have e24 : (24 : UInt64).toNat = 24 := rfl
    have e32' : (32 : UInt64).toNat = 32 := rfl
    have hne : args + 8 ≠ args + 9 := by
      intro hh
      have := congrArg UInt64.toNat hh
      have hN := hNW 40 (by omega)
      have hA := args.toNat_lt
      simp [UInt64.toNat_add] at this
      omega
    rw [hs15, readU8_writeU64_field_disj _ args 8 32 _ (by decide)
        (by have := hNW 40 (by omega); omega) (by have := hNW 40 (by omega); omega),
      hs14, readU8_writeU64_field_disj _ args 8 24 _ (by decide)
        (by have := hNW 40 (by omega); omega) (by have := hNW 40 (by omega); omega),
      hs13, readU8_writeU64_field_disj _ args 8 16 _ (by decide)
        (by have := hNW 40 (by omega); omega) (by have := hNW 40 (by omega); omega),
      hs12, readU8_writeU8_ne _ (args + 9) (args + 8) _ hne, hs11, readU8_writeU64_same']
    simp
  refine ⟨dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid, args, s15, hU, hLen10, hargs, ?_, hSpA, hM8,
    hW9, hQ16, by rw [hE24, hep], ?_⟩
  · rw [← hep]; exact of_decide_eq_true hMaxP
  · rcases ifRunT h with ⟨hm, h⟩ | ⟨hm, h⟩
    · exact Or.inl ⟨beq_iff_eq.mp hm, h⟩
    · exact Or.inr ⟨fun he => hm (beq_iff_eq.mpr he), h⟩


end TradeOps

/-! ### `tradeCore` open arm (`mode = 0`): the exec-price spread clamp -/

section TradeCoreBand

open Percolator.Verify.TypedTradeWire3 Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  Percolator.Verify.TypedKernelInvPfl LeanSVM.Verify.MathSpecs

set_option hygiene false in
local macro "pbd " h:ident v:rcasesPat s:rcasesPat h1:ident : tactic =>
  `(tactic| (have __tmp := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $h; clear $h
             rcases __tmp with ⟨$v, $s, $h1, $h⟩))

/-- The open-arm (`mode = 0`) spread facts of `tradeCore`, in terms of the compiled chain: the clock read,
the two leg allocations, the two settles (named by their execution equations), then the exec-price spread
step `applyExecSpread` (default clamp) on the market at the call state `s15`: either `execPrice = 0`
(no spread), `execPrice = markP`, or `|execPrice − markP| ≤ ⌊markP · (imBps − mmBps) / BPS_DEN⌋`. -/
def Mode0Spread (d m pL pS args : Ptr) (s : SvmState) : Prop :=
  ∃ (curSlot : UInt64) (sCk s12 s13 s14 s15 sS' : SvmState) (slotL slotS r1 r2 : UInt64),
    Percolator.Core.Kernels.getClockSlot s = .ok curSlot sCk ∧
    findOrAllocLegSlot pL (s.readU64 (args + TradeArgs.mktKeyOff)) (Market.read sCk m).marketId sCk =
      .ok slotL s12 ∧
    findOrAllocLegSlot pS (s.readU64 (args + TradeArgs.mktKeyOff)) (Market.read sCk m).marketId s12 =
      .ok slotS s13 ∧
    settleAndRefreshLeg d m pL slotL curSlot false s13 = .ok r1 s14 ∧
    settleAndRefreshLeg d m pS slotS curSlot false s14 = .ok r2 s15 ∧
    StackRoom s15 16 ∧
    applyExecSpread m pL pS (s.readU64 (args + TradeArgs.qtyOff))
      (s.readU64 (args + TradeArgs.execPriceOff)) true s15 = .ok () sS' ∧
    (s.readU64 (args + TradeArgs.execPriceOff) = 0 ∨
      s.readU64 (args + TradeArgs.execPriceOff) = (Market.read s15 m).markPrice ∨
      (if s.readU64 (args + TradeArgs.execPriceOff) > (Market.read s15 m).markPrice then
          s.readU64 (args + TradeArgs.execPriceOff) - (Market.read s15 m).markPrice
        else (Market.read s15 m).markPrice - s.readU64 (args + TradeArgs.execPriceOff)).toNat ≤
        (Market.read s15 m).markPrice.toNat *
          ((Market.read s15 m).imBps - (Market.read s15 m).mmBps).toNat / BPS_DEN.toNat)

/-- **F-12 (open arm of `tradeCore`).** For a successful compiled `tradeCore` with `mode = 0` on valid
accounts, the exec-price spread step is the default-clamped `applyExecSpread` on the market at the
call state `sS` (after both legs were allocated and settled): either `execPrice = 0` (no spread),
`execPrice = markP`, or `|execPrice − markP| ≤ ⌊markP · (imBps − mmBps) / BPS_DEN⌋`. -/
theorem tradeCore_mode0_spread_band {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (hSp : StackRoom s 800)
    (hMode : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore d m pL pS args s = .ok () s') :
    Mode0Spread d m pL pS args s := by
  unfold Mode0Spread
  unfold tradeCore at h
  pbd h mktKeyPtr s01 h1; obtain ⟨hmKp, hs01⟩ := (TradeArgs.get_mktKey_ok_iff _ _ _ _).mp h1; subst s01
  pbd h mode s02 h2; obtain ⟨hmode, hs02⟩ := (TradeArgs.get_mode_ok_iff _ _ _ _).mp h2; subst s02
  unfold TradeArgs.read at hmode hmKp; dsimp only at hmode hmKp
  pbd h allowWideClose s03 h3; obtain ⟨haw, hs03⟩ := (TradeArgs.get_allowWideClose_ok_iff _ _ _ _).mp h3; subst s03
  pbd h qty s04 h4; obtain ⟨hqty, hs04⟩ := (TradeArgs.get_qty_ok_iff _ _ _ _).mp h4; subst s04
  pbd h execPrice s05 h5; obtain ⟨hep, hs05⟩ := (TradeArgs.get_execPrice_ok_iff _ _ _ _).mp h5; subst s05
  unfold TradeArgs.read at hqty hep; dsimp only at hqty hep
  pbd h freshCtx s06 h6; obtain ⟨hfc, hs06⟩ := (TradeArgs.get_freshCtx_ok_iff _ _ _ _).mp h6; subst s06
  pbd h _ s07 h7; obtain ⟨_, hs07⟩ := (require_ok_iff _ _ _ _ _).mp h7; subst s07
  pbd h st s08 h8; obtain ⟨_, hs08⟩ := (Market.get_status_ok_iff _ _ _ _).mp h8; subst s08
  pbd h curSlot sClk hClk; obtain ⟨hCurEq, hStClk⟩ := getClockSlot_stepB (hSp.mono (by omega)) hClk
  have hSpClk : StackRoom sClk 760 := hStClk.1.room_after (need := 760) hSp
  pbd h mid s09 h9; obtain ⟨hmid, hs09⟩ := (Market.get_marketId_ok_iff _ _ _ _).mp h9; subst s09
  by_cases hm0 : (mode == 0) = true
  · simp only [hm0, ↓reduceIte] at h
    pbd h _ s10 h10; obtain ⟨_, hs10⟩ := (require_ok_iff _ _ _ _ _).mp h10; subst s10
    pbd h _ s11 h11; have hs11 : s11 = sClk := checkOracleFresh_pure _ _ sClk () s11 h11; subst s11
    pbd h slotL s12 hAllocL
    have ⟨hiL, hActL12, _, _, hPL12, hML12, sp12, sl12⟩ := findOrAllocLegSlot_pres qf.pfL mktKeyPtr mid hAllocL
    have hML12' : MemBelowSpOr sClk s12 (TriWall d m pL) :=
      hML12.weaken (Nat.le_refl _) (fun _ hm => Or.inr (Or.inr hm))
    have ⟨_, hLgS12, hPS12, _⟩ := pfl_unchanged_of_memBelowSpOr qf hSpClk.2 hML12'
    have hSp12 : StackRoom s12 760 := by unfold StackRoom at hSpClk ⊢; rw [sp12]; exact hSpClk
    pbd h slotS s13 hAllocS
    have ⟨hiS, hActS13, _, _, hPS13, hMS13, sp13, sl13⟩ := findOrAllocLegSlot_pres qf.pfS mktKeyPtr mid hAllocS
    have hMS13' : MemBelowSpOr s12 s13 (TriWall d m pS) :=
      hMS13.weaken (Nat.le_refl _) (fun _ hm => Or.inr (Or.inr hm))
    have ⟨_, hLgL13, hPL13, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hSp12.2 hMS13'
    have hSp13 : StackRoom s13 760 := by unfold StackRoom at hSp12 ⊢; rw [sp13]; exact hSp12
    pbd h _ s13a ha; obtain ⟨_, hsa⟩ := (Leg.get_side_ok_iff _ _ _ _).mp ha; subst s13a
    pbd h _ s13b hb; obtain ⟨_, hsb⟩ := (Leg.get_side_ok_iff _ _ _ _).mp hb; subst s13b
    pbd h _ s13c hc; obtain ⟨_, hsc⟩ := (require_ok_iff _ _ _ _ _).mp hc; subst s13c
    pbd h _ s13d hd; obtain ⟨_, hsd⟩ := (require_ok_iff _ _ _ _ _).mp hd; subst s13d
    pbd h r1 s14 hSetL
    have hActL13 : (Leg.read s13 (legPtrAt pL slotL)).active ≠ 0 := by rw [hLgL13 slotL hiL]; exact hActL12
    have ⟨hDP14, hMP14, hPL14, hAL14, _, hM14, hSt14, sl14⟩ :=
      settleAndRefreshLeg_pres qf.pfL hiL curSlot hActL13 (hSp13.mono (by omega)) hSetL
    have ⟨_, hLgS14, hPS14, _⟩ := pfl_unchanged_of_memBelowSpOr qf hSp13.2 hM14
    have hSp14 : StackRoom s14 704 := hSt14.room_after (need := 704) (k := 56) (hSp13.mono (by omega))
    pbd h r2 s15 hSetS
    have hActS14 : (Leg.read s14 (legPtrAt pS slotS)).active ≠ 0 := by rw [hLgS14 slotS hiS]; exact hActS13
    have ⟨hDP15, hMP15, hPS15, hAS15, _, hM15, hSt15, sl15⟩ :=
      settleAndRefreshLeg_pres qf.pfS hiS curSlot hActS14 (hSp14.mono (by omega)) hSetS
    have hSp15 : StackRoom s15 648 := hSt15.room_after (need := 648) (k := 56) (hSp14.mono (by omega))
    pbd h u16 s16 hSpr
    cases u16
    have hSpr' : applyExecSpread m pL pS (s.readU64 (args + TradeArgs.qtyOff))
        (s.readU64 (args + TradeArgs.execPriceOff)) true s15 = .ok () s16 := by
      rw [← hqty, ← hep]
      exact hSpr
    have hRoom16 : StackRoom s15 16 := hSp15.mono (by omega)
    have hMid' : mid = (Market.read sClk m).marketId := hmid
    rw [hmKp, hMid'] at hAllocL hAllocS
    exact ⟨curSlot, sClk, s12, s13, s14, s15, s16, slotL, slotS, r1, r2, hClk, hAllocL, hAllocS,
      hSetL, hSetS, hRoom16, hSpr', applyExecSpread_clamp_band m pL pS _ _ s15 s16
      (by have := hRoom16.1; omega) hSpr'⟩
  · exact absurd (hmode.trans hMode) (by simpa using hm0)

/-- **F-12 (Op 11, open arm end-to-end).** A successful compiled `handleTrade` with instruction mode `0`
on valid accounts (`hQF`) runs the open arm of `tradeCore` on the argument buffer it built (the `mode`
byte read back from the buffer is the instruction byte), so the exec-price spread band of
`Mode0Spread` holds: `execPrice = 0`, `execPrice = markP`, or the clamp
`|execPrice − markP| ≤ ⌊markP · (imBps − mmBps) / BPS_DEN⌋` at the `applyExecSpread` call state. -/
theorem handleTrade_open_arm_spread_band {input : Ptr} {s post : SvmState}
    (hLo : 1000 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hQF : ∀ (dex mkt pflL ownerL pflS ownerS : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s =
        .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid) s →
      QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
        (AccountView.dataPtr pflS))
    (h : Percolator.Core.TradeAndLiqOps.handleTrade input s = .ok () post) :
    ∃ (dex mkt pflL ownerL pflS ownerS : AccountView) (ix : LeanSVM.ByteSlice) (pid args : Ptr)
      (sA : SvmState),
      Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s =
        .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid) s ∧
      args = s.stackSp - 8 - 40 - 40 ∧ sA.readU8 (args + 8) = s.readU8 (ix.ptr + 1) ∧
      (s.readU8 (ix.ptr + 1) = 0 →
        Mode0Spread (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
          (AccountView.dataPtr pflS) args sA) := by
  obtain ⟨dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid, args, sA, hU, -, hargs, -, hSpA, hM8, -, -, -,
    hCore⟩ := handleTrade_arg_wiring (by omega) hHi h
  refine ⟨dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid, args, sA, hU, hargs, hM8, fun hmode => ?_⟩
  have hSp800 : StackRoom sA 800 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have e1 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h8]; omega)) |>.trans (by rw [h8])
    have e2 : (s.stackSp - 8 - 40).toNat = s.stackSp.toNat - 8 - 40 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e1, h40]; omega)) |>.trans
        (by rw [e1, h40])
    have e3 : (s.stackSp - 8 - 40 - 40).toNat = s.stackSp.toNat - 8 - 40 - 40 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e2, h40]; omega)) |>.trans
        (by rw [e2, h40])
    unfold StackRoom
    rw [hSpA, hargs, e3]
    constructor <;> omega
  rcases hCore with ⟨h4, -⟩ | ⟨-, hTC⟩
  · rw [hmode] at h4; exact absurd h4 (by decide)
  · exact tradeCore_mode0_spread_band (hQF dex mkt pflL ownerL pflS ownerS ix pid hU) hSp800
      (by rw [show args + TradeArgs.modeOff = args + 8 from rfl, hM8, hmode]) hTC


end TradeCoreBand

end Percolator.Verify.TypedCoreExactRules

/-! Hygiene (no unconstrained existentials, strictly standard axioms) for this file's namespace. -/
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreExactRules."

#print axioms Percolator.Verify.TypedCoreExactRules.handleLiquidate_trigger_and_exact_fee
#print axioms Percolator.Verify.TypedCoreExactRules.handleLiquidate_rejects_healthy_victim
#print axioms Percolator.Verify.TypedCoreExactRules.handleLiquidate_active_preserves_adl_min_or_winddown
#print axioms Percolator.Verify.TypedCoreExactRules.op12_anti_selective_sibling_fresh
#print axioms Percolator.Verify.TypedCoreExactRules.handleCreateMarket_birth_rules
#print axioms Percolator.Verify.TypedCoreExactRules.handleUpdateOracle_funding_and_snap
#print axioms Percolator.Verify.TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip
#print axioms Percolator.Verify.TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip_short
#print axioms Percolator.Verify.TypedCoreExactRules.compiled_applySidePay_reduced_bound
#print axioms Percolator.Verify.TypedCoreExactRules.compiled_applySidePay_reduced_bound_short
#print axioms Percolator.Verify.TypedCoreExactRules.handleTradeWithMatcher_binds_limit_and_buy
#print axioms Percolator.Verify.TypedCoreExactRules.settleMatcherOffersLoop_leg_step
#print axioms Percolator.Verify.TypedCoreExactRules.handleTrade_arg_wiring
#print axioms Percolator.Verify.TypedCoreExactRules.applyExecSpread_clamp_band
#print axioms Percolator.Verify.TypedCoreExactRules.computeMarginReq_exact
#print axioms Percolator.Verify.TypedCoreExactRules.tradeCore_mode0_spread_band
#print axioms Percolator.Verify.TypedCoreExactRules.handleTrade_open_arm_spread_band
