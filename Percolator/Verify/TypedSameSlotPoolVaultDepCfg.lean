import Percolator.Verify.TypedSameSlotPoolVaultPres

/-!
Pure `cpiHandler`/`linkedCalleeProgs` preservation and stack-frame specification
for `depositPrefix` (clock, NAV scan, and spot alignment) for `PercolatorVault`
Op 2 (`DepositVault`) in Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultDepCfg

open LeanSVM LeanSVM.Verify Percolator
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultDeposit

def DepCfg (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs

theorem dep_write64_linked (s : SvmState) (p v : UInt64) :
    (s.writeU64 p v).linkedCalleeProgs = s.linkedCalleeProgs := rfl

def depTable (a : DepositAccounts) : SolanaM Ptr := do
  let accs ← stackAlloc 56
  storeU64 accs 0 a.dex
  storeU64 accs 8 a.vaultPfl
  storeU64 accs 16 a.depositor
  storeU64 accs 24 a.depositorTok
  storeU64 accs 32 a.mint
  storeU64 accs 40 a.dexVault
  storeU64 accs 48 a.tokProg
  pure accs

theorem dep_table_spec {a : DepositAccounts} {accs : Ptr} {s t : SvmState}
    (room : MathSpecs.StackRoom s 56) (run : depTable a s = .ok accs t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 56 ∧ DepCfg s t ∧
      (t.readU64 (accs + 0) = a.dex ∧ t.readU64 (accs + 8) = a.vaultPfl ∧
        t.readU64 (accs + 16) = a.depositor ∧ t.readU64 (accs + 24) = a.depositorTok ∧
        t.readU64 (accs + 32) = a.mint ∧ t.readU64 (accs + 40) = a.dexVault ∧
        t.readU64 (accs + 48) = a.tokProg) := by
  obtain ⟨lo, hi⟩ := room
  unfold depTable at run
  svm_symexec run
  subst accs
  refine ⟨by svm_pres_close, hstack, ?_, ?_⟩
  · simp_all only [SymExec.withStackSp, DepCfg, writeU64_cpiHandler, dep_write64_linked, and_self]
  · exact ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close,
      by svm_pres_close, by svm_pres_close, by svm_pres_close⟩

private theorem scale_pure (a b : UInt64) : PureM (OracleAdapter.scaleU64ToE6 a b) := by
  unfold OracleAdapter.scaleU64ToE6
  exact SvmPeel.PureOp.pureM

private theorem scale_ceil_pure (a b : UInt64) : PureM (OracleAdapter.scaleU64ToE6Ceil a b) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) := fun a b => ⟨scale_pure a b⟩
  unfold OracleAdapter.scaleU64ToE6Ceil
  exact SvmPeel.PureOp.pureM

private theorem div_pure (a b c : UInt64) : PureM (OracleAdapter.divU128By64 a b c) := by
  unfold OracleAdapter.divU128By64
  exact SvmPeel.PureOp.pureM

private theorem div_ceil_pure (a b c : UInt64) : PureM (OracleAdapter.divU128By64Ceil a b c) := by
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) :=
    fun a b c => ⟨div_pure a b c⟩
  unfold OracleAdapter.divU128By64Ceil
  exact SvmPeel.PureOp.pureM

private theorem scale128_pure (a b c : UInt64) : PureM (OracleAdapter.scaleU128ToE6 a b c) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) := fun a b => ⟨scale_pure a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) :=
    fun a b c => ⟨div_pure a b c⟩
  unfold OracleAdapter.scaleU128ToE6
  exact SvmPeel.PureOp.pureM

private theorem parse_feed_pure (feed : AccountView) (a b c : Ptr) (ft : UInt8)
    (p q : Bool) (m cs ct : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) := fun a b => ⟨scale_pure a b⟩
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6Ceil a b) :=
    fun a b => ⟨scale_ceil_pure a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) :=
    fun a b c => ⟨div_pure a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64Ceil a b c) :=
    fun a b c => ⟨div_ceil_pure a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.scaleU128ToE6 a b c) :=
    fun a b c => ⟨scale128_pure a b c⟩
  unfold OracleAdapter.parseOracleFeed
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
  rw [u64_sub_toNat_noWrap (by change 1 ≤ rem.toNat
                               omega)]
  change rem.toNat - 1 < rem.toNat
  omega

private theorem mul_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64 a b d s = .ok q u ∧ DepCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have hcfg : DepCfg s u := by
    rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ head with rfl | rfl
    all_goals exact ⟨rfl, rfl⟩
  exact ⟨q, u, head, hcfg, tail⟩

private theorem ceil_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64Ceil a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64Ceil a b d s = .ok q u ∧ DepCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have hcfg : DepCfg s u := by
    unfold Math.mulDiv64Ceil at head
    svm_symexec +split head using [mul_step]
    all_goals simp_all only [DepCfg, and_self]
  exact ⟨q, u, head, hcfg, tail⟩

private theorem margin_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {eff oi raw mark bps floor : UInt64} {s t : SvmState}
    (run : (pvComputeMarginWithAdlFloor eff oi raw mark bps floor >>= f) s = .ok r t) :
    ∃ q u, pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok q u ∧
      DepCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have hcfg : DepCfg s u := by
    unfold pvComputeMarginWithAdlFloor at head
    svm_symexec +split head using [ceil_step]
    all_goals simp_all only [DepCfg, and_self]
  exact ⟨q, u, head, hcfg, tail⟩

private theorem mkt_cfg {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (run : verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () t) : DepCfg s t := by
  unfold verifyLegMarketEntryKLoop at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, ceil_step, margin_step]
  all_goals first | exact mkt_cfg run | cases run | simp_all only [DepCfg, and_self]
termination_by rem.toNat
decreasing_by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp (by assumption : rem > 0)
  rw [u64_sub_toNat_noWrap (by change 1 ≤ rem.toNat
                               omega)]
  change rem.toNat - 1 < rem.toNat
  omega

private theorem mkt_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (run : (verifyLegMarketEntryKLoop mkt lp perc slot rem mode >>= f) s = .ok r t) :
    ∃ u, verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () u ∧
      DepCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, mkt_cfg head, tail⟩

private theorem scan_cfg {data ctx slot idx acc q : UInt64} {mode : UInt8} {s t : SvmState}
    (run : scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q t) : DepCfg s t := by
  unfold scanPvPflPosPnlLoop at run
  svm_symexec +split run using [mkt_step]
  all_goals
    first
    | subst t
      exact ⟨rfl, rfl⟩
    | have tail := scan_cfg run
      simp_all only [DepCfg, and_self]
termination_by MAX_LEGS.toNat - idx.toNat
decreasing_by
  all_goals
    have less : idx.toNat < MAX_LEGS.toNat :=
      UInt64.lt_iff_toNat_lt.mp (by assumption : idx < MAX_LEGS)
    have next : (idx + 1).toNat = idx.toNat + 1 :=
      u64_add_toNat_noWrap (by change idx.toNat + 1 < 2 ^ 64
                               change idx.toNat < 8 at less
                               omega)
    rw [next]
    omega

private theorem scan_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {data ctx slot idx acc : UInt64} {mode : UInt8} {s t : SvmState}
    (run : (scanPvPflPosPnlLoop data ctx slot idx acc mode >>= f) s = .ok r t) :
    ∃ q u, scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q u ∧
      DepCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, scan_cfg head, tail⟩

theorem dep_nav_cfg {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8}
    {s t : SvmState} {q : UInt64 × UInt64}
    (run : loadFreshPvNav data pfl perc ctx slot mode s = .ok q t) : DepCfg s t := by
  unfold loadFreshPvNav at run
  svm_symexec run using [scan_step]
  assumption

private theorem pair_cfg {vData ammData : Ptr} {perc market feed : AccountView}
    {slot ts : UInt64} {isWithdraw : Bool} {s t : SvmState}
    (run : pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw s = .ok () t) :
    DepCfg s t := by
  haveI : ∀ d mid i n, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
    fun d mid i n => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩
  haveI : ∀ feed a b c ft p q m cs ct,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) :=
    fun feed a b c ft p q m cs ct => ⟨parse_feed_pure feed a b c ft p q m cs ct⟩
  unfold pvDepositPairAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, mul_step]
  all_goals
    first
    | assumption
    | subst t
      exact ⟨rfl, rfl⟩

private theorem pair_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {vData ammData : Ptr} {perc market feed : AccountView} {slot ts : UInt64} {isWithdraw : Bool}
    {s t : SvmState}
    (run : (pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw >>= f) s =
      .ok r t) :
    ∃ u, pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw s = .ok () u ∧
      DepCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, pair_cfg head, tail⟩

private theorem pairs_cfg {vData ammData : Ptr} {perc : AccountView}
    {mc fc rem slot ts : UInt64} {isWithdraw : Bool} {s t : SvmState}
    (run : pvDepositPairsLoop vData ammData perc mc fc rem slot ts isWithdraw s = .ok () t) :
    DepCfg s t := by
  unfold pvDepositPairsLoop at run
  svm_symexec +split run using [pair_step]
  · have tail := pairs_cfg run
    simp_all only [DepCfg, and_self]
  · subst t
    exact ⟨rfl, rfl⟩
termination_by rem.toNat
decreasing_by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp (by assumption : rem > 0)
  rw [u64_sub_toNat_noWrap (by change 1 ≤ rem.toNat
                               omega)]
  change rem.toNat - 1 < rem.toNat
  omega

theorem dep_clock_cfg {p rc : UInt64} {s t : SvmState}
    (run : sysGetClock p s = .ok rc t) : DepCfg s t := by
  unfold sysGetClock at run
  split at run
  · cases run
    exact ⟨rfl, rfl⟩
  · split at run
    · cases run
    · cases run
      exact ⟨rfl, rfl⟩

theorem dep_spot_cfg {vData ctx : Ptr} {isWithdraw : Bool} {pfl perc : AccountView}
    {s t : SvmState} (room : 40 ≤ s.stackSp.toNat)
    (run : pvCheckDepositSpotAligned vData pfl perc ctx isWithdraw s = .ok () t) : DepCfg s t := by
  haveI : ∀ cur rem, SvmPeel.PureOp (pvSkipAccounts cur rem) := fun cur rem => ⟨skip_pure cur rem⟩
  unfold pvCheckDepositSpotAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, OracleAdapter.getClockSlotAndTs]
  all_goals try exact room
  · have tail := pairs_cfg run
    have clock := dep_clock_cfg hclock
    simpa only [DepCfg, hs₁, SymExec.withStackSp] using
      And.intro (tail.1.trans clock.1) (tail.2.trans clock.2)
  · subst t
    exact ⟨rfl, rfl⟩

end Percolator.Verify.TypedSameSlotPoolVaultDepCfg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultDepCfg."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultDepCfg.dep_nav_cfg
#print axioms Percolator.Verify.TypedSameSlotPoolVaultDepCfg.dep_spot_cfg
