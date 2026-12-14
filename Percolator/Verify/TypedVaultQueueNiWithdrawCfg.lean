import Percolator.Verify.TypedVaultQueueNiSteps
import LeanSVM.Verify.Hygiene

/-!
# `cpiHandler` Preservation Across Pre-CPI `WithdrawVault` Execution

Proves that every compiled pre-CPI stage of `PercolatorVault.handleWithdrawVault`
(`getClockSlot`, `loadFreshPvNav`, `pvCheckDepositSpotAligned`, `hwB1`,
`pvApplyWithdrawReceipt`) preserves `SvmState.cpiHandler`.
-/

namespace Percolator.Verify.TypedVaultQueueNiWithdrawCfg

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator PercolatorVault OracleAdapter

private theorem pure_scale64 (a b : UInt64) : PureM (scaleU64ToE6 a b) := by
  unfold scaleU64ToE6
  exact SvmPeel.PureOp.pureM

private theorem pure_scale64c (a b : UInt64) : PureM (scaleU64ToE6Ceil a b) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  unfold scaleU64ToE6Ceil
  exact SvmPeel.PureOp.pureM

private theorem pure_div128 (a b c : UInt64) : PureM (divU128By64 a b c) := by
  unfold divU128By64
  exact SvmPeel.PureOp.pureM

private theorem pure_div128c (a b c : UInt64) : PureM (divU128By64Ceil a b c) := by
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  unfold divU128By64Ceil
  exact SvmPeel.PureOp.pureM

private theorem pure_scale128 (a b c : UInt64) : PureM (scaleU128ToE6 a b c) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  unfold scaleU128ToE6
  exact SvmPeel.PureOp.pureM

private theorem pure_parse (feed : AccountView) (a b c : Ptr) (ft : UInt8)
    (p q : Bool) (m cs ct : UInt64) : PureM (parseOracleFeed feed a b c ft p q m cs ct) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6Ceil a b) := fun a b => ⟨pure_scale64c a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64Ceil a b c) := fun a b c => ⟨pure_div128c a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (scaleU128ToE6 a b c) := fun a b c => ⟨pure_scale128 a b c⟩
  unfold parseOracleFeed
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_

private theorem skip_pure (cur rem : UInt64) : PureM (pvSkipAccounts cur rem) := by
  intro s r t run
  unfold pvSkipAccounts at run
  split at run
  · obtain ⟨next, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have same := SvmPeel.PureOp.pureM s next u head
    subst u
    exact skip_pure next (rem - 1) s r t tail
  · exact ((pure_ok_iff ..).mp run).2
termination_by rem.toNat
decreasing_by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp (by assumption : rem > 0)
  rw [u64_sub_toNat_noWrap (by
    change 1 ≤ rem.toNat
    omega)]
  change rem.toNat - 1 < rem.toNat
  omega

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

theorem getClockSlot_cpi {slot : UInt64} {s t : SvmState}
    (room : 40 ≤ s.stackSp.toNat)
    (run : PercolatorVault.getClockSlot s = .ok slot t) : t.cpiHandler = s.cpiHandler := by
  unfold PercolatorVault.getClockSlot at run
  svm_symexec run
  exact (sysClock_cpi hclock).trans (by simp only [hs₁, SymExec.withStackSp])

private theorem mul_cpi_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64 a b d s = .ok q u ∧ u.cpiHandler = s.cpiHandler ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ head with rfl | rfl
  all_goals exact ⟨q, _, head, rfl, tail⟩

private theorem ceil_cpi_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64Ceil a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64Ceil a b d s = .ok q u ∧ u.cpiHandler = s.cpiHandler ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have h : u.cpiHandler = s.cpiHandler := by
    unfold Math.mulDiv64Ceil at head
    svm_symexec +split head using [mul_cpi_step]
    all_goals simp_all only
  exact ⟨q, u, head, h, tail⟩

private theorem margin_cpi_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {eff oi raw mark bps floor : UInt64} {s t : SvmState}
    (run : (pvComputeMarginWithAdlFloor eff oi raw mark bps floor >>= f) s = .ok r t) :
    ∃ q u, pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok q u ∧
      u.cpiHandler = s.cpiHandler ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have h : u.cpiHandler = s.cpiHandler := by
    unfold pvComputeMarginWithAdlFloor at head
    svm_symexec +split head using [ceil_cpi_step]
    all_goals simp_all only
  exact ⟨q, u, head, h, tail⟩

private theorem mkt_cpi {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (run : verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () t) :
    t.cpiHandler = s.cpiHandler := by
  unfold verifyLegMarketEntryKLoop at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, ceil_cpi_step, margin_cpi_step]
  all_goals
    first
    | exact mkt_cpi run
    | cases run
    | simp_all only
termination_by rem.toNat
decreasing_by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp (by assumption : rem > 0)
  rw [u64_sub_toNat_noWrap (by
    change 1 ≤ rem.toNat
    omega)]
  change rem.toNat - 1 < rem.toNat
  omega

private theorem mkt_cpi_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (run : (verifyLegMarketEntryKLoop mkt lp perc slot rem mode >>= f) s = .ok r t) :
    ∃ u, verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () u ∧
      u.cpiHandler = s.cpiHandler ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, mkt_cpi head, tail⟩

private theorem scan_cpi {data ctx slot idx acc q : UInt64} {mode : UInt8} {s t : SvmState}
    (run : scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q t) :
    t.cpiHandler = s.cpiHandler := by
  unfold scanPvPflPosPnlLoop at run
  svm_symexec +split run using [mkt_cpi_step]
  all_goals
    first
    | subst t
      rfl
    | have tail := scan_cpi run
      simp_all only
termination_by MAX_LEGS.toNat - idx.toNat
decreasing_by
  all_goals
    have less : idx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (by assumption : idx < MAX_LEGS)
    have next : (idx + 1).toNat = idx.toNat + 1 := by
      apply u64_add_toNat_noWrap
      change idx.toNat + 1 < 2 ^ 64
      change idx.toNat < 8 at less
      omega
    rw [next]
    omega

private theorem scan_cpi_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {data ctx slot idx acc : UInt64} {mode : UInt8} {s t : SvmState}
    (run : (scanPvPflPosPnlLoop data ctx slot idx acc mode >>= f) s = .ok r t) :
    ∃ q u, scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q u ∧
      u.cpiHandler = s.cpiHandler ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, scan_cpi head, tail⟩

theorem loadFreshPvNav_cpi {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8}
    {s t : SvmState} {q : UInt64 × UInt64}
    (run : loadFreshPvNav data pfl perc ctx slot mode s = .ok q t) :
    t.cpiHandler = s.cpiHandler := by
  unfold loadFreshPvNav at run
  svm_symexec run using [scan_cpi_step]
  assumption

private theorem pair_cpi {vData ammData : Ptr} {perc mkt feed : AccountView}
    {slot ts : UInt64} {isW : Bool} {s t : SvmState}
    (run : pvDepositPairAligned vData ammData perc mkt feed slot ts isW s = .ok () t) :
    t.cpiHandler = s.cpiHandler := by
  haveI : ∀ d mid i n, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
    fun d mid i n => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩
  haveI : ∀ feed a b c ft p q m cs ct,
      SvmPeel.PureOp (parseOracleFeed feed a b c ft p q m cs ct) :=
    fun feed a b c ft p q m cs ct => ⟨pure_parse feed a b c ft p q m cs ct⟩
  unfold pvDepositPairAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, mul_cpi_step]
  all_goals
    first
    | subst t
      rfl
    | simp_all only

private theorem pair_cpi_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {vData ammData : Ptr} {perc mkt feed : AccountView} {slot ts : UInt64} {isW : Bool}
    {s t : SvmState}
    (run : (pvDepositPairAligned vData ammData perc mkt feed slot ts isW >>= f) s = .ok r t) :
    ∃ u, pvDepositPairAligned vData ammData perc mkt feed slot ts isW s = .ok () u ∧
      u.cpiHandler = s.cpiHandler ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, pair_cpi head, tail⟩

private theorem pairs_cpi {vData ammData : Ptr} {perc : AccountView}
    {mc fc rem slot ts : UInt64} {isW : Bool} {s t : SvmState}
    (run : pvDepositPairsLoop vData ammData perc mc fc rem slot ts isW s = .ok () t) :
    t.cpiHandler = s.cpiHandler := by
  unfold pvDepositPairsLoop at run
  svm_symexec +split run using [pair_cpi_step]
  · exact (pairs_cpi run).trans (by simp_all only)
  · subst t
    rfl
termination_by rem.toNat
decreasing_by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp (by assumption : rem > 0)
  rw [u64_sub_toNat_noWrap (by
    change 1 ≤ rem.toNat
    omega)]
  change rem.toNat - 1 < rem.toNat
  omega

theorem spotAligned_cpi {vData ctx : Ptr} {pfl perc : AccountView} {isW : Bool} {s t : SvmState}
    (room : 40 ≤ s.stackSp.toNat)
    (run : pvCheckDepositSpotAligned vData pfl perc ctx isW s = .ok () t) :
    t.cpiHandler = s.cpiHandler := by
  haveI : ∀ cur rem, SvmPeel.PureOp (pvSkipAccounts cur rem) := fun cur rem => ⟨skip_pure cur rem⟩
  unfold pvCheckDepositSpotAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, OracleAdapter.getClockSlotAndTs]
  all_goals try exact room
  · exact (pairs_cpi run).trans ((sysClock_cpi hclock).trans (by simp only [hs₁, SymExec.withStackSp]))
  · subst t
    rfl

theorem applyWithdraw_cpi {receipt owner : AccountView} {rem burn : UInt64} {s t : SvmState}
    (run : pvApplyWithdrawReceipt receipt owner rem burn s = .ok () t) :
    t.cpiHandler = s.cpiHandler := by
  unfold pvApplyWithdrawReceipt pvCommitExitQueue at run
  svm_symexec +split run using [mul_cpi_step]
  · have hZ := (zeroWords_metaPres _ _ _).cpiHandler hzero
    simp_all only [writeU64_cpiHandler, writeU32_cpiHandler]
  · simp_all only [writeU64_cpiHandler]
  · simp_all only [writeU64_cpiHandler]
  · simp_all only [writeU64_cpiHandler]

#print axioms getClockSlot_cpi
#print axioms loadFreshPvNav_cpi
#print axioms spotAligned_cpi
#print axioms applyWithdraw_cpi

end Percolator.Verify.TypedVaultQueueNiWithdrawCfg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiWithdrawCfg."
