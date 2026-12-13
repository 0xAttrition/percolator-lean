import Percolator.Verify.TypedWindDownZeroOiDrain
import Percolator.Verify.TypedOiLeRawTrace

/-! Four-class wind-down drain plan (including zero-OI dead post-ADL legs) and
    `VaultScopedTrace` bridge for non-outflow permissionless ops (Issue #135). -/

namespace Percolator.Verify.TypedWindDownPlan

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify ChainLiveness TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto
open Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedMultiMarketOutageExit TypedWindDownLosingLeg
open TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain

/-- All four wind-down drain classes, including zero-OI dead post-ADL legs (`deadPostAdl`). -/
inductive FullDrainStep where
  | bankrupt (j : Jb) (bs : List Pb) (sols : List RefreshSol) (trailing : List Pubkey)
  | solventLoss (j : Jb)
  | notLosing (j : Jb)
  | deadPostAdl (j : Jb)

/-- Per-action preconditions checked against the current chain state. -/
def FullPre (E : Pr) (dk mk : Pubkey) (c : Chain) (d m : ChainAcct) : FullDrainStep → Prop
  | .bankrupt j bs sols trailing => LPre E dk mk c d m j bs sols trailing
  | .solventLoss j => SPre E dk mk c d m j ∧ ClearFitsAny E dk mk c d m j
  | .notLosing j => NPreAny E dk mk c d m j
  | .deadPostAdl j => ZPre E dk mk c d m j

/-- Single drain step retaining exact slot readbacks and progress witnesses. -/
inductive FullStep (E : Pr) (dk mk : Pubkey) (c : Chain) (d m : ChainAcct) :
    FullDrainStep → Chain → ChainAcct → ChainAcct → Prop where
  | bankrupt (j bs sols trailing c₁ c₂ d₂ m₂) :
      (StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c₁ ∧
        ExactTxs E ((bs.map fun b => (probeMetas dk b.mkt j.key, probeIx)) ++
          (sols.map fun s => (op17Metas dk s.mkt j.key, refreshSolIx))) c c₁) →
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧ ExactTx E (trailMetas dk mk j.key trailing) clearDeadIx c₁ c₂) →
      LPost E dk mk c d m j bs sols c₂ d₂ m₂ →
      FullStep E dk mk c d m (.bankrupt j bs sols trailing) c₂ d₂ m₂
  | solventLoss (j c₁ c₂ d₁ m₁ f₁ d₂ m₂ nM nI) :
      (StpOp E IxOp.refreshLeg c c₁ ∧ ExactTx E (op17Metas dk mk j.key) refreshSolIx c c₁) →
      c₁.accts j.key = some f₁ → SRead c d m j nM nI d₁ m₁ f₁ →
      NPreAny E dk mk c₁ d₁ m₁ { j with acct := f₁ } →
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧ ExactTx E (op17Metas dk mk j.key) clearDeadIx c₁ c₂) →
      TypedWindDownClearClaim.NPost E dk mk c₁ d₁ m₁ { j with acct := f₁ } c₂ d₂ m₂ →
      Progress (Market.readBytes m.data) (Market.readBytes m₂.data) →
      FullStep E dk mk c d m (.solventLoss j) c₂ d₂ m₂
  | notLosing (j c₂ d₂ m₂) :
      (StpOp E IxOp.clearDeadLeg c c₂ ∧ ExactTx E (op17Metas dk mk j.key) clearDeadIx c c₂) →
      TypedWindDownClearClaim.NPost E dk mk c d m j c₂ d₂ m₂ →
      Progress (Market.readBytes m.data) (Market.readBytes m₂.data) →
      FullStep E dk mk c d m (.notLosing j) c₂ d₂ m₂
  | deadPostAdl (j c₂ d₂ m₂) :
      (StpOp E IxOp.clearDeadLeg c c₂ ∧ ExactTx E (op17Metas dk mk j.key) clearDeadIx c c₂) →
      TypedWindDownClearClaim.NPost E dk mk c d m j c₂ d₂ m₂ →
      Progress (Market.readBytes m.data) (Market.readBytes m₂.data) →
      (if j.leg.side = SIDE_LONG then (Market.readBytes m₂.data).oiLong
        else (Market.readBytes m₂.data).oiShort) = 0 →
      FullStep E dk mk c d m (.deadPostAdl j) c₂ d₂ m₂

/-- Inductive multi-step drain trace retaining decoded slot readbacks at every step. -/
inductive FullDrainTrace (E : Pr) (dk mk : Pubkey) :
    List FullDrainStep → Chain → ChainAcct → ChainAcct → Chain → ChainAcct → ChainAcct → Prop where
  | nil (c d m) : FullDrainTrace E dk mk [] c d m c d m
  | cons {s ss c d m c₁ d₁ m₁ c₂ d₂ m₂} : FullStep E dk mk c d m s c₁ d₁ m₁ →
      FullDrainTrace E dk mk ss c₁ d₁ m₁ c₂ d₂ m₂ → FullDrainTrace E dk mk (s :: ss) c d m c₂ d₂ m₂

/-- Recursive four-class wind-down drain plan. -/
def FullPlan (E : Pr) (dk mk : Pubkey) (Q : Chain → ChainAcct → ChainAcct → Prop) :
    List FullDrainStep → Chain → ChainAcct → ChainAcct → Prop
  | [], c, d, m => (Market.readBytes m.data).rawBasisLong = 0 ∧
      (Market.readBytes m.data).rawBasisShort = 0 ∧ (Market.readBytes m.data).activeLegs = 0 ∧ Q c d m
  | s :: ss, c, d, m => FullPre E dk mk c d m s ∧
      ∀ c₁ d₁ m₁, FullStep E dk mk c d m s c₁ d₁ m₁ → FullPlan E dk mk Q ss c₁ d₁ m₁

theorem full_step_run (E : Pr) {dk mk : Pubkey} {c : Chain} {d m : ChainAcct} (s : FullDrainStep)
    (pre : FullPre E dk mk c d m s) : ∃ c₂ d₂ m₂, FullStep E dk mk c d m s c₂ d₂ m₂ := by
  cases s with
  | bankrupt j bs sols trailing =>
    obtain ⟨c₁, c₂, d₂, m₂, a, b, post⟩ := LPre.run pre
    exact ⟨c₂, d₂, m₂, .bankrupt j bs sols trailing c₁ c₂ d₂ m₂ a b post⟩
  | solventLoss j =>
    obtain ⟨c₁, c₂, d₁, m₁, f₁, d₂, m₂, nM, nI, a, hf, read, np, b, post, progress⟩ :=
      solvent_loss_anyOi_step E j pre.1 pre.2
    exact ⟨c₂, d₂, m₂, .solventLoss j c₁ c₂ d₁ m₁ f₁ d₂ m₂ nM nI a hf read np b post progress⟩
  | notLosing j =>
    obtain ⟨c₂, d₂, m₂, a, post, prog⟩ := nonLosing_anyOi_step E j pre
    exact ⟨c₂, d₂, m₂, .notLosing j c₂ d₂ m₂ a post prog⟩
  | deadPostAdl j =>
    obtain ⟨c₂, d₂, m₂, a, post, prog, h0⟩ := deadPostAdl_step E j pre
    exact ⟨c₂, d₂, m₂, .deadPostAdl j c₂ d₂ m₂ a post prog h0⟩

theorem full_step_invariant {E : Pr} {dk mk : Pubkey} {c c₂ : Chain} {d m d₂ m₂ : ChainAcct}
    {s : FullDrainStep} (pre : FullPre E dk mk c d m s) (step : FullStep E dk mk c d m s c₂ d₂ m₂)
    (hOi : OiLeRawMkt (Market.readBytes m.data)) :
    WdEnv E.pid dk mk c₂ d₂ m₂ ∧ OiLeRawMkt (Market.readBytes m₂.data) := by
  cases step with
  | bankrupt j bs sols trailing c₁ c₂ d₂ m₂ a b post =>
    refine ⟨post.1, ?_⟩
    rw [post.2.2.1]
    exact oiLeRaw_losingClearedM pre.hPostBounds.2.2.1 hOi
  | solventLoss j c₁ c₂ d₁ m₁ f₁ d₂ m₂ nM nI a hf read np b post _ =>
    have hOi1 : OiLeRawMkt (Market.readBytes m₁.data) := by
      rw [read.2.1]
      exact oiLeRaw_waterfallM _ _ _ hOi
    refine ⟨post.1, ?_⟩
    rw [post.2.2.1]
    exact oiLeRaw_solventM np.rawFits hOi1
  | notLosing j c₂ d₂ m₂ a post _ =>
    refine ⟨post.1, ?_⟩
    rw [post.2.2.1]
    exact oiLeRaw_solventM pre.rawFits hOi
  | deadPostAdl j c₂ d₂ m₂ a post _ _ =>
    refine ⟨post.1, ?_⟩
    rw [post.2.2.1]
    exact oiLeRaw_solventM pre.rawFits hOi

/-- All four classes (including zero-OI dead post-ADL legs) drain to zero OI & zero rawBasis. -/
theorem full_drain_with_slot_readback (E : Pr) {dk mk : Pubkey}
    {Q : Chain → ChainAcct → ChainAcct → Prop} (ds : List FullDrainStep) {c : Chain} {d m : ChainAcct}
    (en : WdEnv E.pid dk mk c d m) (hOi : OiLeRawMkt (Market.readBytes m.data))
    (plan : FullPlan E dk mk Q ds c d m) :
    ∃ c₁ d₁ m₁, FullDrainTrace E dk mk ds c d m c₁ d₁ m₁ ∧ WdEnv E.pid dk mk c₁ d₁ m₁ ∧
      OiLeRawMkt (Market.readBytes m₁.data) ∧
      (Market.readBytes m₁.data).oiLong = 0 ∧ (Market.readBytes m₁.data).oiShort = 0 ∧
      (Market.readBytes m₁.data).rawBasisLong = 0 ∧ (Market.readBytes m₁.data).rawBasisShort = 0 ∧
      (Market.readBytes m₁.data).activeLegs = 0 ∧ Q c₁ d₁ m₁ := by
  induction ds generalizing c d m with
  | nil =>
    have hr := hOi.toRawOi
    exact ⟨c, d, m, .nil c d m, en, hOi, hr.1 plan.1, hr.2 plan.2.1, plan⟩
  | cons s ss ih =>
    obtain ⟨c₁, d₁, m₁, step⟩ := full_step_run E s plan.1
    have inv := full_step_invariant plan.1 step hOi
    obtain ⟨c₂, d₂, m₂, tr, en₂, hOi₂, rest⟩ := ih inv.1 inv.2 (plan.2 c₁ d₁ m₁ step)
    exact ⟨c₂, d₂, m₂, .cons step tr, en₂, hOi₂, rest⟩

/-- Composed 4-class wind-down exit: `FullDrainTrace → ResolveMarket → ClaimResolved` for same-portfolio
    claimants (including drained zero-OI dead post-ADL legs). -/
theorem full_winddown_drain_resolve_claim (E : Pr) {dk mk : Pubkey} (ds : List FullDrainStep)
    (templates : List Jb) {c : Chain} {d m : ChainAcct} (en : WdEnv E.pid dk mk c d m)
    (hOi : OiLeRawMkt (Market.readBytes m.data))
    (plan : FullPlan E dk mk (ClaimReady E dk mk templates) ds c d m) :
    ∃ c₁ d₁ m₁ c₂ c₃ d₃ m₃,
      FullDrainTrace E dk mk ds c d m c₁ d₁ m₁ ∧
      (Market.readBytes m₁.data).oiLong = 0 ∧ (Market.readBytes m₁.data).oiShort = 0 ∧
      StpOp E IxOp.resolveMarket c₁ c₂ ∧
      StepsNOp E IxOp.claimResolved (templates.map (rebuild c₁)).length c₂ c₃ ∧
      (∀ j ∈ templates.map (rebuild c₁), ∃ f, c₃.accts j.key = some f ∧
        PortfolioHeader.readBytes f.data =
          { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (resolvedM (Market.readBytes m₁.data))) }) ∧
      Env E.pid dk mk (Market.readBytes m₃.data) c₃ d₃ m₃ ∧
      Done (resolvedM (Market.readBytes m₁.data)) (Dex.readBytes d₁.data)
        ((templates.map (rebuild c₁)).map (Jb.pay (resolvedM (Market.readBytes m₁.data)))).sum
        (Market.readBytes m₃.data) (Dex.readBytes d₃.data) := by
  obtain ⟨c₁, d₁, m₁, tr, en₁, _, ol, os, rl, rs, al, ready⟩ :=
    full_drain_with_slot_readback E ds en hOi plan
  let cs := templates.map (rebuild c₁)
  let R := resolvedM (Market.readBytes m₁.data)
  have nd := ready.distinct
  have ne : dk ≠ mk := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self ..)
  have hk : ∀ j ∈ cs, j.key ≠ dk ∧ j.key ≠ mk := by
    intro j hj
    have mem := List.mem_map_of_mem (f := Jb.key) hj
    exact ⟨fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ (h ▸ mem)),
      fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (h ▸ mem)⟩
  have hj : ∀ j ∈ cs, c₁.accts j.key = some j.acct := by
    intro j hj
    obtain ⟨j₀, hj₀, rfl⟩ := List.mem_map.mp hj
    obtain ⟨f, hf⟩ := ready.accounts j₀ hj₀
    simp [rebuild, hf]
  obtain ⟨c₂, d₂, m₂, resolve, en₂, rd, rm, fr⟩ :=
    resolve_step E en₁.toEnv ne en₁.winddown en₁.mdex ol os rl rs al ready.pnl
  have den : R.resolvedDen ≠ 0 := ready.pnl
  have denPos : 0 < R.resolvedDen.toNat :=
    Nat.pos_of_ne_zero fun h => den (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
  have payBound : (cs.map (Jb.pay R)).sum ≤ R.resolvedNum.toNat := by
    have h := TypedSequentialShortfall.map_div_sum_le (cs.map (·.leg.posPnl.toNat)) R.resolvedNum.toNat _ denPos
    rw [List.map_map] at h
    have full : (cs.map (·.leg.posPnl.toNat)).sum = R.resolvedDen.toNat := ready.full
    rw [full, Nat.mul_div_cancel_left _ denPos] at h
    exact h
  obtain ⟨c₃, d₃, m₃, claims, en₃, paid, -, -, done⟩ :=
    TypedWindDownMulti.claims_all E (M1 := R) (D1 := Dex.readBytes d₂.data) rfl en₁.mdex den rfl
      (UInt64.le_iff_toNat_le.mp (Std.min_le_left ..)) (rd ▸ ready.pool) (rd ▸ ready.cap) cs
      (env_self en₂) nd
      (fun j hj' => ⟨(fr _ (hk j hj').1 (hk j hj').2).trans (hj j hj'), ready.claims j hj'⟩)
      (cur_init rm rfl) payBound (Nat.le_of_eq ready.full)
      (fun _ => ⟨ready.insuranceAuth, ready.bufferAuth, ready.insurance, rd ▸ ready.totalInsurance⟩)
  refine ⟨c₁, d₁, m₁, c₂, c₃, d₃, m₃, tr, ol, os, resolve, claims, paid, en₃, ?_⟩
  have final := done ready.full
  rwa [rd] at final

/-! ### `StpOp` / `FullDrainTrace` → `VaultScopedTrace` bridge -/

def worldPr (w : TypedWorld) : Pr :=
  ⟨w.progId, w.isOffCurve, (· = w.vaultKey), w.allowedSigners, w.allowedInboundPdas, fun _ => True⟩

/-- Any non-outflow permissionless `StpOp (worldPr w)` lifts to a `VaultScopedStep w`. -/
theorem stpOp_to_vaultScopedStep (w : TypedWorld) {op : UInt8}
    (hNonOut : op ≠ 7 ∧ op ≠ 9 ∧ op ≠ 12 ∧ op ≠ 21 ∧ op ≠ 25)
    {c c' : AccountDb} (stp : StpOp (worldPr w) op c c') :
    ∃ h : w.Step c c' [], VaultScopedStep w h := by
  obtain ⟨_, metas, ix, t, bd, hsize, hop, ok, rfl⟩ := stp
  have hExec : executeChainTxn c w.progId Percolator.Core.dispatch metas [] ix = commitTx c metas [] t := by
    dsimp only [worldPr] at ok
    unfold executeChainTxn
    change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTx c metas [] ix w.progId) with
      | .ok () s' => commitTx c metas [] s' | .err _ _ => c) = commitTx c metas [] t
    rw [ok]
  have hScope : w.TxVaultScope c metas [] ix defaultCpiHandler := by
    intro o _ hcode _ hout
    have h0 : 0 < ix.data.size := hsize
    have hget : byteArrayRead ix 0 = ix.get! 0 := by
      unfold byteArrayRead ByteArray.get!
      simp only [show (0 : Nat) < ix.size from h0, ↓reduceDIte, getElem!_pos ix.data 0 h0]
      rfl
    have hOut := (LiveOp.isOutflow_iff o).mp hout
    rw [hcode.symm.trans (hget.trans hop)] at hOut
    rcases hOut with h | h | h | h | h
    · exact absurd h hNonOut.1
    · exact absurd h hNonOut.2.1
    · exact absurd h hNonOut.2.2.1
    · exact absurd h hNonOut.2.2.2.1
    · exact absurd h hNonOut.2.2.2.2
  rw [← hExec]
  exact ⟨ProgramAgaveStep.targetTx c metas [] ix bd (by simp), VaultScopedStep.targetTx bd (by simp) hScope⟩

theorem stpOp_extend_vaultScopedTrace (w : TypedWorld) {op : UInt8}
    (hNonOut : op ≠ 7 ∧ op ≠ 9 ∧ op ≠ 12 ∧ op ≠ 21 ∧ op ≠ 25)
    {c0 c1 c2 : AccountDb} {tr : w.AgaveTrace c0 c1} (sc : VaultScopedTrace w tr)
    (stp : StpOp (worldPr w) op c1 c2) :
    ∃ tr' : w.AgaveTrace c0 c2, VaultScopedTrace w tr' :=
  (stpOp_to_vaultScopedStep w hNonOut stp).elim fun h hs =>
    ⟨ProgramAgaveTrace.step tr h, VaultScopedTrace.step sc hs⟩

theorem stepsNOp_extend_vaultScopedTrace (w : TypedWorld) {op : UInt8}
    (hNonOut : op ≠ 7 ∧ op ≠ 9 ∧ op ≠ 12 ∧ op ≠ 21 ∧ op ≠ 25)
    {n : Nat} {c0 c1 c2 : AccountDb} {tr : w.AgaveTrace c0 c1} (sc : VaultScopedTrace w tr)
    (stps : StepsNOp (worldPr w) op n c1 c2) :
    ∃ tr' : w.AgaveTrace c0 c2, VaultScopedTrace w tr' := by
  induction n generalizing c1 with
  | zero =>
    cases stps
    exact ⟨tr, sc⟩
  | succ k ih =>
    obtain ⟨x, h1, h2⟩ := stps
    obtain ⟨tr1, sc1⟩ := stpOp_extend_vaultScopedTrace w hNonOut sc h1
    exact ih sc1 h2

theorem fullStep_extend_vaultScopedTrace (w : TypedWorld) {dk mk : Pubkey} {s : FullDrainStep}
    {c0 c1 c2 : AccountDb} {d1 m1 d2 m2 : ChainAcct}
    {tr : w.AgaveTrace c0 c1} (sc : VaultScopedTrace w tr)
    (step : FullStep (worldPr w) dk mk c1 d1 m1 s c2 d2 m2) :
    ∃ tr' : w.AgaveTrace c0 c2, VaultScopedTrace w tr' := by
  have h10 : IxOp.refreshLeg ≠ 7 ∧ IxOp.refreshLeg ≠ 9 ∧ IxOp.refreshLeg ≠ 12 ∧
      IxOp.refreshLeg ≠ 21 ∧ IxOp.refreshLeg ≠ 25 := by decide
  have h13 : IxOp.clearDeadLeg ≠ 7 ∧ IxOp.clearDeadLeg ≠ 9 ∧ IxOp.clearDeadLeg ≠ 12 ∧
      IxOp.clearDeadLeg ≠ 21 ∧ IxOp.clearDeadLeg ≠ 25 := by decide
  cases step with
  | bankrupt _ _ _ _ _ _ _ _ h1 h2 _ =>
    obtain ⟨tr1, sc1⟩ := stepsNOp_extend_vaultScopedTrace w h10 sc h1.1
    exact stpOp_extend_vaultScopedTrace w h13 sc1 h2.1
  | solventLoss _ _ _ _ _ _ _ _ _ _ h1 _ _ _ h2 _ _ =>
    obtain ⟨tr1, sc1⟩ := stpOp_extend_vaultScopedTrace w h10 sc h1.1
    exact stpOp_extend_vaultScopedTrace w h13 sc1 h2.1
  | notLosing _ _ _ _ h1 _ _ => exact stpOp_extend_vaultScopedTrace w h13 sc h1.1
  | deadPostAdl _ _ _ _ h1 _ _ _ => exact stpOp_extend_vaultScopedTrace w h13 sc h1.1

theorem fullDrainTrace_extend_vaultScopedTrace (w : TypedWorld) {dk mk : Pubkey}
    {ds : List FullDrainStep} {c0 c1 c2 : AccountDb} {d1 m1 d2 m2 : ChainAcct}
    {tr : w.AgaveTrace c0 c1} (sc : VaultScopedTrace w tr)
    (dtr : FullDrainTrace (worldPr w) dk mk ds c1 d1 m1 c2 d2 m2) :
    ∃ tr' : w.AgaveTrace c0 c2, VaultScopedTrace w tr' := by
  induction dtr with
  | nil => exact ⟨tr, sc⟩
  | cons st _ ih =>
    obtain ⟨tr1, sc1⟩ := fullStep_extend_vaultScopedTrace w sc st
    exact ih sc1

#print axioms full_drain_with_slot_readback
#print axioms full_winddown_drain_resolve_claim
#print axioms stpOp_to_vaultScopedStep
#print axioms fullDrainTrace_extend_vaultScopedTrace

end Percolator.Verify.TypedWindDownPlan

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownPlan."
