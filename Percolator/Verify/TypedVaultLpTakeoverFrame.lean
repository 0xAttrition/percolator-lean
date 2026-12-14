import Percolator.Verify.TypedVaultLpDeferredFrames

/-!
Outer-Vault memory-frame theorem for `handleVaultTakeoverLiquidate` under `deferredCoreCpiHandler`:
only stack memory + `vault.{totalTakeoverFees, totalTakeoverCount}` are modified, even when
`vaultPfl` is writable in `pvMetas` (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpTakeoverFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedVaultLpDeferredCpi
open Percolator.Verify.TypedVaultLpDeferredFrames

private theorem checkTakeoverFee_stack {fee : AccountView}
    {vData mid gap preFee preRaw postFee : UInt64} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvCheckTakeoverFee fee vData mid gap preFee preRaw s = .ok postFee t) :
    MemStackOr s t (fun _ => False) ∧ t.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    postFee = s.readU64 (AccountView.dataPtr fee + 64) := by
  haveI : ∀ d m i, SvmPeel.PureOp (pvLegRawByMid d m i) :=
    fun d m i => ⟨Percolator.Verify.TypedVaultAmmRewards.pure_pvLegRawByMid d m i⟩
  unfold pvCheckTakeoverFee pvTakeoverFeeCovers at run
  svm_symexec run
  exact ⟨hframe.to_memStackOr hi, Nat.le_trans hstack.2 hi, hret⟩

private theorem sysClock_cpi {p rc : UInt64} {s t : SvmState}
    (run : sysGetClock p s = .ok rc t) : t.cpiHandler = s.cpiHandler := by
  unfold sysGetClock at run
  split at run
  · cases run
    rfl
  · split at run
    · cases run
    · cases run
      rfl

private theorem mulDiv_cpi_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64 a b d s = .ok q u ∧ u.cpiHandler = s.cpiHandler ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rcases mulDiv64_state_eq _ _ _ _ _ _ head with rfl | rfl
  all_goals exact ⟨q, _, head, rfl, tail⟩

private theorem ceil_cpi_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64Ceil a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64Ceil a b d s = .ok q u ∧ u.cpiHandler = s.cpiHandler ∧
      f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have h : u.cpiHandler = s.cpiHandler := by
    unfold Math.mulDiv64Ceil at head
    svm_symexec +split head using [mulDiv_cpi_step]
    all_goals simp_all only
  exact ⟨q, u, head, h, tail⟩

private theorem spotGap_cpi {ammData mData : Ptr} {feed : AccountView} {mid gap : UInt64}
    {s t : SvmState} (room : 128 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvTakeoverSpotGap ammData mData feed mid s = .ok gap t) :
    t.cpiHandler = s.cpiHandler := by
  haveI : ∀ x y, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 x y) :=
    fun x y => ⟨by unfold OracleAdapter.scaleU64ToE6
                   exact SvmPeel.PureOp.pureM⟩
  haveI : ∀ x y, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6Ceil x y) :=
    fun x y => ⟨by unfold OracleAdapter.scaleU64ToE6Ceil
                   exact SvmPeel.PureOp.pureM⟩
  haveI : ∀ x y z, SvmPeel.PureOp (OracleAdapter.divU128By64 x y z) :=
    fun x y z => ⟨by unfold OracleAdapter.divU128By64
                     exact SvmPeel.PureOp.pureM⟩
  haveI : ∀ x y z, SvmPeel.PureOp (OracleAdapter.divU128By64Ceil x y z) :=
    fun x y z => ⟨by unfold OracleAdapter.divU128By64Ceil
                     exact SvmPeel.PureOp.pureM⟩
  haveI : ∀ x y z, SvmPeel.PureOp (OracleAdapter.scaleU128ToE6 x y z) :=
    fun x y z => ⟨by unfold OracleAdapter.scaleU128ToE6
                     exact SvmPeel.PureOp.pureM⟩
  haveI : ∀ d m i n, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d m i n) :=
    fun d m i n => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d m i n⟩
  haveI : ∀ a b c ft p q m cs ct,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) :=
    fun a b c ft p q m cs ct => ⟨by
      unfold OracleAdapter.parseOracleFeed
      dsimp only
      repeat'
        first
        | exact SvmPeel.PureOp.pureM
        | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
        | refine PureM.ite _ (fun _ => ?_) fun _ => ?_⟩
  unfold pvTakeoverSpotGap at run
  svm_symexec +split run using [OracleAdapter.getClockSlotAndTs, mulDiv_cpi_step, ceil_cpi_step]
  all_goals simp_all only [sysClock_cpi hclock, SymExec.withStackSp]

/-- Compiled `handleVaultTakeoverLiquidate` under `deferredCoreCpiHandler` writes ONLY stack plus
`vault.{totalTakeoverFees, totalTakeoverCount}` (never touching `vaultPfl`, `vault` header/magic/
`totalShares`, or any other LP's receipt, even when `vaultPfl` is writable in `pvMetas`). -/
theorem takeoverLiquidate_deferred_frame {input : Ptr} {s t : SvmState}
    (room : 2200 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHdl : s.cpiHandler = deferredCoreCpiHandler)
    (run : handleVaultTakeoverLiquidate input s = .ok () t)
    (hSpans : ∀ (n : UInt64) (vault ammCtx dex mkt victim fee : AccountView)
        (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s →
      vault.nextCursor s = .ok ammCtx s → ammCtx.nextCursor s = .ok dex s →
      dex.nextCursor s = .ok mkt s → mkt.nextCursor s = .ok victim s →
      victim.nextCursor s = .ok fee s →
      SpanValid vault.dataPtr PvOff.size ∧ SpanValid (AccountView.dataPtr fee) 72) :
    ∃ (vault : AccountView),
      (∃ n ix progId, Input.parseIxOnly input s = .ok (n, vault, ix, progId) s) ∧
      MemStackOr s t (inSpan (vault.dataPtr + PvOff.totalTakeoverFees) 16) := by
  haveI : ∀ d m i, SvmPeel.PureOp (pvLegRawByMid d m i) :=
    fun d m i => ⟨Percolator.Verify.TypedVaultAmmRewards.pure_pvLegRawByMid d m i⟩
  unfold handleVaultTakeoverLiquidate at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg,
    pvPubkeyIsZero]
  obtain ⟨gap, g, hGap, run⟩ := (bind_ok_iff ..).mp run
  have hGapEff := takeover_spot_stack (by omega) hi hGap
  have hGapCpi : g.cpiHandler = deferredCoreCpiHandler := (spotGap_cpi (by omega) hi hGap).trans hHdl
  have hSp := hSpans n vault ammCtx dex mkt victimPfl vaultFeeTok _ progId
    hparse hcursor hcursor_1 hcursor_2 hcursor_3 hcursor_4
  have hGapFr : MemStackOr s g (fun _ => False) := hGapEff.1.to_memStackOr hi
  have hPreFeeEq : g.readU64 (AccountView.dataPtr vaultFeeTok + 64) =
      s.readU64 (AccountView.dataPtr vaultFeeTok + 64) :=
    hGapFr.readU64_outside hSp.2 (off := 64) (by decide) (fun _ _ h => h)
  svm_symexec +split run
  all_goals
    obtain ⟨_, s1, hCpi1, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨postFee, s2, hFee, run⟩ := (bind_ok_iff ..).mp run
    have hCpiFr := cpiTakeoverLiquidateSigned_deferred_frame (by
        have := hGapEff.2.1
        have := hstack.1
        omega) (by
        have := hGapEff.2.2
        have := hstack.2
        omega) (by
        rw [hg₁₀, hg₉, hg₈, hg₇, hg₆, hg₅, hg₄, hg₃, hg₂, hg₁]
        simp only [writeU64_cpiHandler, SymExec.withStackSp]
        exact hGapCpi) hCpi1
    have h1928 : (1928 : UInt64).toNat = 1928 := rfl
    have hS1Rm : 8 ≤ s1.stackSp.toNat := by
      have := hGapEff.2.1
      have := hstack.1
      rw [hCpiFr.2.1, u64_sub_toNat_noWrap (by omega), h1928]
      omega
    have hF01 : MemStackOr s s1 (fun _ => False) :=
      MemStackOr.trans_same (by
        have := hGapEff.1
        svm_frame_close) hCpiFr.1
    obtain ⟨hFeeFr, hS2Hi, hPostFeeEq⟩ := checkTakeoverFee_stack hS1Rm
      (hCpiFr.2.1 ▸ hCpiFr.2.2.1) hFee
    have hFeeSame : postFee = g.readU64 (AccountView.dataPtr vaultFeeTok + 64) := by
      rw [hPostFeeEq, hPreFeeEq]
      exact hF01.readU64_outside hSp.2 (off := 64) (by decide) (fun _ _ h => h)
    have hNoSweep : ¬ (postFee > g.readU64 (AccountView.dataPtr vaultFeeTok + 64)) := by
      rw [hFeeSame]
      exact UInt64.lt_irrefl _
    simp only [hNoSweep, ↓reduceIte] at run
    have hTailFr : MemStackOr s2 t (inSpan (vault.dataPtr + PvOff.totalTakeoverFees) 16) := by
      svm_symexec +split run
      all_goals svm_frame_close
    exact ⟨vault, ⟨n, _, progId, hparse⟩, ((hF01.trans_same hFeeFr).trans_union hTailFr).weaken
      (fun _ h => h.elim False.elim id)⟩

#print axioms takeoverLiquidate_deferred_frame

end Percolator.Verify.TypedVaultLpTakeoverFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverFrame."
