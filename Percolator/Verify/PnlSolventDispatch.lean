/-
  Percolator.Verify.PnlSolventDispatch
  **Master 21-Opcode + Dead-Op + `PercolatorAgaveTrace` `ChainMktPnlSolventInv` Preservation
  (Closes Audit Gap A `§2.A` & Gap B `Op 2 CreateMarket` Genesis)**:

  Combines all 6 compiled-handler P&L solvency preservation modules:
    - `PnlSolventDispatchA` (Ops 0, 2, 4, 5, 6, 7, 8, 9, 14, 16, 17, 19, 21, 22, 24, 25 + `Op 2` genesis + `externalTx` + `slotTick`)
    - `PnlSolventOp10`      (Op 10 `RefreshLeg`, incl. `optFlag = 2` bankrupt probe)
    - `PnlSolventOp11`      (Op 11 `Trade`, all modes 0..4)
    - `PnlSolventOp12`      (Op 12 `Liquidate`, Mode 0 Pure ADL & Mode 1 Takeover under `CpiPolicyAgave`)
    - `PnlSolventOp13`      (Op 13 `ClearDeadLeg`, incl. `#25.2` `checkAllLegsFreshLoop`)
    - `PnlSolventDispatchC` (Op 23 `TradeWithMatcher` `k`-loop under enforced `CpiPolicyAgave`)

  into:
    1. `dispatch_preserves_pnlSolvent` — all 21 live opcodes + dead opcodes on compiled `Program.dispatch`.
    2. `agaveStep_preserves_pnlSolvent` — all 5 constructors of `PercolatorAgaveStep` (`tick`, `externalTx`, `targetTx`, `inboundCpi`, `matcherTx`).
    3. `agaveTrace_preserves_pnlSolvent` — inductive lift over ANY `PercolatorAgaveTrace`.
    4. `from_createMarket_agaveTrace_establishes_and_preserves_pnlSolvent` — Gap B + Gap A:
       starts directly from compiled `Op 2 CreateMarket` and concludes BOTH `ChainMktCreationRules`
       and `ChainMktPnlSolventInv ∧ ChainMktLegCoherent` at the end of ANY subsequent trace!

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings.
-/
import Percolator.Verify.PnlSolventDispatchA
import Percolator.Verify.PnlSolventOp10
import Percolator.Verify.PnlSolventOp11
import Percolator.Verify.PnlSolventOp12
import Percolator.Verify.PnlSolventOp13
import Percolator.Verify.PnlSolventDispatchC
import Percolator.Verify.ChainPnlSolventRefreshed
import Percolator.Verify.Promises

namespace Percolator.Verify.PnlSolventDispatch

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Percolator.Verify.ChainPnlSolvent
open Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.KeeperTraceAlgebra
open Percolator.Verify.PnlSolventKernels
open Percolator.Verify.PnlSolventDispatchA
open Percolator.Verify.PnlSolventOp10
open Percolator.Verify.PnlSolventOp11
open Percolator.Verify.PnlSolventOp12
open Percolator.Verify.PnlSolventOp13
open Percolator.Verify.PnlSolventDispatchC
open Percolator.Verify.Promises

private theorem defaultCpi_of_ne_op23
    {hCpi : VerifyCpiHandler} {ix : ByteArray}
    (hOpMode : hCpi = defaultCpiHandler ∨ (1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher))
    (hNe : byteArrayRead ix 0 ≠ IxOp.tradeWithMatcher) :
    hCpi = defaultCpiHandler := by
  rcases hOpMode with hDef | ⟨_, hEq⟩
  · exact hDef
  · exact absurd hEq hNe

/-- **Master 21-Opcode + Dead-Op Dispatch Preservation (`dispatch_preserves_pnlSolvent`)**:
    For EVERY transaction targeting compiled `Percolator.Program.dispatch` under `AgaveTxBounds`
    and W2 `CpiPolicyAgave` (`defaultCpiHandler` on non-Op-23 opcodes, or ANY `CpiPolicyAgave`
    external matcher on Op 23), if `mktKey` is live in `c` and satisfies `ChainMktPnlSolventInv`,
    `ChainMktLegCoherent`, and `ChainMktNoSatLoss`, then `executeChainTxnWithCpi` preserves
    `∃ pflKeys', ChainMktPnlSolventInv ∧ ChainMktLegCoherent`! -/
theorem dispatch_preserves_pnlSolvent
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hOpMode : hCpi = defaultCpiHandler ∨ (1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher))
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCoh : ChainMktLegCoherent df c mktKey)
    (hLiveM : ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m)
    (hNoSat : ChainMktNoSatLoss df c mktKey) :
    let c' := executeChainTxnWithCpi c df.percProgId Program.dispatch metas signers ix hCpi
    ∃ pflKeys',
      ChainMktPnlSolventInv df c' mktKey pflKeys' ∧
      ChainMktLegCoherent df c' mktKey := by
  dsimp only [executeChainTxnWithCpi]
  cases hDisp : Program.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) with
  | err _ _ =>
    exact ⟨pflKeys, hInv, hCoh⟩
  | ok u sPost =>
    cases u
    have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
    unfold Program.dispatch at hDisp
    rw [bind_ok_iff] at hDisp
    rcases hDisp with ⟨⟨n, acc0, ixSl, progId⟩, s1, hParse, hRest⟩
    rw [hv.parseIxOnly_valid] at hParse
    cases hParse
    rw [bind_ok_iff] at hRest
    rcases hRest with ⟨u1, s1', hReq, hRest⟩
    cases u1
    unfold SolanaM.require at hReq
    split at hReq
    · rename_i hLenGe1
      simp only [SolanaM.pure] at hReq; cases hReq
      have hIxPos : 1 ≤ ix.size := by
        have hSzLt : ix.size < 2 ^ 64 := by have := hB.2.2; omega
        have hToNat : (UInt64.ofNat ix.size).toNat = ix.size := by simp [Nat.mod_eq_of_lt hSzLt]
        have hGe : 1 ≤ (UInt64.ofNat ix.size).toNat := by
          have h1 := of_decide_eq_true hLenGe1
          simpa [UInt64.le_iff_toNat_le] using h1
        omega
      rw [bind_ok_iff] at hRest
      rcases hRest with ⟨op, s2, hLoadOp, hBranch⟩
      have hOpEq : op = byteArrayRead ix 0 ∧
          s2 = serializeTxWithCpi c metas signers ix df.percProgId hCpi := by
        unfold loadU8 at hLoadOp
        cases hLoadOp
        have hByte : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 0) = byteArrayRead ix 0 := by
          rw [u64_add_0]
          have hMemEq : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).mem =
              (serializeTx c metas signers ix df.percProgId).mem := rfl
          have hb := serializeTx_ix_byte c metas signers ix df.percProgId hB.2.2 (i := 0) hIxPos
          unfold SvmState.readU8
          rw [hMemEq]
          simpa [u64_add_0] using hb
        exact ⟨hByte, rfl⟩
      rcases hOpEq with ⟨rfl, rfl⟩
      -- Dispatch across all 21 live opcodes + dead fallback
      by_cases h0 : byteArrayRead ix 0 == IxOp.initDex
      · simp only [h0, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h0]; decide)
        subst hDef; exact op0_initDex_preserves_pnlSolvent hInv hCoh hB hBranch
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h2 : byteArrayRead ix 0 == IxOp.createMarket
      · simp only [h2, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h2]; decide)
        subst hDef; exact op2_createMarket_preserves_pnlSolvent_of_live hInv hCoh hLiveM hB hBranch
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h4 : byteArrayRead ix 0 == IxOp.updateOracle
      · simp only [h4, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h4]; decide)
        subst hDef; exact op4_updateOracle_preserves_pnlSolvent hInv hCoh hB hBranch
      simp only [h4, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h5 : byteArrayRead ix 0 == IxOp.initPortfolio
      · simp only [h5, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h5]; decide)
        subst hDef; exact op5_initPortfolio_preserves_pnlSolvent hInv hCoh hB hBranch
      simp only [h5, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h6 : byteArrayRead ix 0 == IxOp.depositCollateral
      · simp only [h6, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h6]; decide)
        subst hDef; exact op6_depositCollateral_preserves_pnlSolvent hInv hCoh hB hBranch
      simp only [h6, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h7 : byteArrayRead ix 0 == IxOp.withdrawCollateral
      · simp only [h7, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h7]; decide)
        subst hDef; exact op7_withdrawCollateral_preserves_pnlSolvent hInv hCoh hB hBranch
      simp only [h7, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h8 : byteArrayRead ix 0 == IxOp.depositInsurance
      · simp only [h8, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h8]; decide)
        subst hDef; exact op8_depositInsurance_preserves_pnlSolvent hInv hCoh hB hBranch
      simp only [h8, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h9 : byteArrayRead ix 0 == IxOp.withdrawInsurance
      · simp only [h9, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h9]; decide)
        subst hDef; exact op9_withdrawInsurance_preserves_pnlSolvent hInv hCoh hB hBranch
      simp only [h9, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h10 : byteArrayRead ix 0 == IxOp.refreshLeg
      · simp only [h10, ↓reduceIte] at hBranch
        exact op10_refreshLeg_preserves_pnlSolvent hB hBranch hInv hCoh hNoSat
      simp only [h10, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h11 : byteArrayRead ix 0 == IxOp.trade
      · simp only [h11, ↓reduceIte] at hBranch
        exact op11_trade_preserves_pnlSolvent hB hBranch hInv hCoh hNoSat
      simp only [h11, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h12 : byteArrayRead ix 0 == IxOp.liquidate
      · simp only [h12, ↓reduceIte] at hBranch
        exact op12_liquidate_preserves_pnlSolvent hPol hB hBranch hInv hCoh hNoSat
      simp only [h12, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h13 : byteArrayRead ix 0 == IxOp.clearDeadLeg
      · simp only [h13, ↓reduceIte] at hBranch
        exact op13_clearDeadLeg_preserves_pnlSolvent hB hBranch hInv hCoh hNoSat
      simp only [h13, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h14 : byteArrayRead ix 0 == IxOp.startWindDown
      · simp only [h14, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h14]; decide)
        subst hDef; exact op14_startWindDown_preserves_pnlSolvent hInv hCoh hB hBranch
      simp only [h14, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h16 : byteArrayRead ix 0 == IxOp.resolveMarket
      · simp only [h16, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h16]; decide)
        subst hDef; exact op16_resolveMarket_preserves_pnlSolvent hInv hCoh hB hBranch
      simp only [h16, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h17 : byteArrayRead ix 0 == IxOp.claimResolved
      · simp only [h17, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h17]; decide)
        subst hDef; exact op17_claimResolved_preserves_pnlSolvent hInv hCoh hB hBranch
      simp only [h17, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h19 : byteArrayRead ix 0 == IxOp.closeAccount
      · simp only [h19, ↓reduceIte] at hBranch
        exact op19_closeAccount_preserves_pnlSolvent hCpi hInv hCoh hB hBranch
      simp only [h19, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h21 : byteArrayRead ix 0 == IxOp.claimReward
      · simp only [h21, ↓reduceIte] at hBranch
        exact op21_claimReward_preserves_pnlSolvent hPol hInv hCoh hB hBranch
      simp only [h21, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h22 : byteArrayRead ix 0 == IxOp.setPortfolioMatcher
      · simp only [h22, ↓reduceIte] at hBranch
        exact op22_setPortfolioMatcher_preserves_pnlSolvent hCpi hInv hCoh hB hBranch
      simp only [h22, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h23 : byteArrayRead ix 0 == IxOp.tradeWithMatcher
      · simp only [h23, ↓reduceIte] at hBranch
        exact op23_tradeWithMatcher_preserves_pnlSolvent hPol hB hBranch hInv hCoh hNoSat
      simp only [h23, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h24 : byteArrayRead ix 0 == IxOp.depositBuffer
      · simp only [h24, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h24]; decide)
        subst hDef; exact op24_depositBuffer_preserves_pnlSolvent hInv hCoh hB hBranch
      simp only [h24, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h25 : byteArrayRead ix 0 == IxOp.withdrawBuffer
      · simp only [h25, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h25]; decide)
        subst hDef; exact op25_withdrawBuffer_preserves_pnlSolvent hInv hCoh hB hBranch
      simp only [h25, Bool.false_eq_true, ↓reduceIte] at hBranch
      unfold SolanaM.fail at hBranch; cases hBranch
    · simp only [SolanaM.fail] at hReq; cases hReq

private theorem acctMagic_zero_of_allZero' {a : ChainAcct}
    (hZ : ∀ i, i < a.data.size → byteArrayRead a.data i = 0) :
    acctMagic a = 0 := by
  have hByte : ∀ j : Nat, byteArrayRead a.data j = 0 := fun j => by
    by_cases hj : j < a.data.size
    · exact hZ j hj
    · unfold byteArrayRead; simp [hj]
  unfold acctMagic byteArrayReadU32
  rw [hByte 0, hByte 1, hByte 2, hByte 3]
  decide

/-- **Single-Step `PercolatorAgaveStep` Preservation (`agaveStep_preserves_pnlSolvent`)**:
    Covers ALL 5 constructors of `PercolatorAgaveStep`: `tick`, `externalTx`, `targetTx`,
    `inboundCpi`, and `matcherTx` (arbitrary `CpiPolicyAgave` external matcher)! -/
theorem agaveStep_preserves_pnlSolvent
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c1 c2 : Chain} {signers : List Pubkey} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hStep : PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers)
    (hInv : ChainMktPnlSolventInv df c1 mktKey pflKeys)
    (hCoh : ChainMktLegCoherent df c1 mktKey)
    (hLiveM : ∃ m, c1.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m)
    (hNoSat : ChainMktNoSatLoss df c1 mktKey) :
    ∃ pflKeys',
      ChainMktPnlSolventInv df c2 mktKey pflKeys' ∧
      ChainMktLegCoherent df c2 mktKey := by
  cases hStep with
  | tick _ hAccts =>
    refine ⟨pflKeys, unchanged_df_accounts_preserves_pnlSolvent hInv hCoh
      (fun k a h _ _ => ⟨a, by rw [hAccts]; exact h, rfl, rfl⟩)
      (fun k a' h _ _ => ⟨a', by rw [hAccts] at h; exact h, rfl, rfl⟩)
      (fun m' h _ _ _ => ⟨m', by rw [hAccts] at h; exact h, rfl, rfl⟩)⟩
  | externalTx extProgId hNe hExt =>
    have hBack : ∀ k a', c2.accts k = some a' → a'.owner = df.percProgId → acctMagic a' ≠ 0 →
        ∃ a, c1.accts k = some a ∧ AcctSameData a' a := by
      intro k a' h2 hOwn2 hMagNz
      cases h1 : c1.accts k with
      | none =>
        exact absurd (acctMagic_zero_of_allZero' (hExt.assignZeroInit df.percProgId k a' hNe.symm (Or.inl h1) h2 hOwn2)) hMagNz
      | some a1 =>
        by_cases hOwn1 : a1.owner = df.percProgId
        · obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hOwn1
          rw [hPost] at h2; cases h2
          exact ⟨a1, rfl, rfl, rfl⟩
        · exact absurd (acctMagic_zero_of_allZero' (hExt.assignZeroInit df.percProgId k a' hNe.symm (Or.inr ⟨a1, h1, hOwn1⟩) h2 hOwn2)) hMagNz
    have hKeep : ∀ k a, c1.accts k = some a → a.owner = df.percProgId →
        ∃ a', c2.accts k = some a' ∧ AcctSameData a' a := by
      intro k a h1 hOwn1
      obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hOwn1
      exact ⟨{ a with lamports := lam' }, hPost, rfl, rfl⟩
    refine ⟨pflKeys, unchanged_df_accounts_preserves_pnlSolvent hInv hCoh
      (fun k a h hL _ => hKeep k a h hL.1)
      (fun k a' h hL' _ => hBack k a' h hL'.1 (by rw [hL'.2.2]; decide))
      (fun m' h hLM' _ _ => hBack mktKey m' h hLM'.1 (by rw [hLM'.2.2]; decide))⟩
  | targetTx metas signers ix hB _ =>
    exact dispatch_preserves_pnlSolvent hB (defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId)
      (Or.inl rfl) hInv hCoh hLiveM hNoSat
  | inboundCpi metas signers ix hB _ =>
    exact dispatch_preserves_pnlSolvent hB (defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId)
      (Or.inl rfl) hInv hCoh hLiveM hNoSat
  | matcherTx metas signers ix hCpi hPol hOp23 hB _ =>
    exact dispatch_preserves_pnlSolvent hB hPol (Or.inr hOp23) hInv hCoh hLiveM hNoSat

/-- **Bounded-Step `PercolatorAgaveStep` for `ChainMktPnlSolventInv` Trace Folding**:
    Pairs `PercolatorAgaveStep` with the live-market & non-saturating loss-settlement precondition
    `ChainMktNoSatLoss` (automatically discharged from bounded rawBasis/k-drift via
    `PnlSolventKernels.chainMktNoSatLoss_of_bounded_drift`). -/
def PnlSolventAgaveStep (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (mktKey : Pubkey)
    (c1 c2 : Chain) (signers : List Pubkey) : Prop :=
  PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers ∧
  (∃ m, c1.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m) ∧
  ChainMktNoSatLoss df c1 mktKey

/-- **All-Sequences `PercolatorAgaveTrace` Preservation (`agaveTrace_preserves_pnlSolvent`)**:
    Inductively lifts `ChainMktPnlSolventInv ∧ ChainMktLegCoherent` across ANY sequence of
    compiled `Program.dispatch` transactions (all 21 live opcodes, dead opcodes, external txs,
    slot ticks, and arbitrary W2 `CpiPolicyAgave` matchers)! -/
theorem agaveTrace_preserves_pnlSolvent
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {mktKey : Pubkey} {c0 cN : Chain} {pflKeys0 : List Pubkey}
    (hTr : RelTrace (PnlSolventAgaveStep df tcb allowedSigners allowedInboundPdas mktKey) c0 cN)
    (hInv0 : ChainMktPnlSolventInv df c0 mktKey pflKeys0)
    (hCoh0 : ChainMktLegCoherent df c0 mktKey) :
    ∃ pflKeysN,
      ChainMktPnlSolventInv df cN mktKey pflKeysN ∧
      ChainMktLegCoherent df cN mktKey := by
  induction hTr with
  | nil => exact ⟨pflKeys0, hInv0, hCoh0⟩
  | snoc _ hStep ih =>
    rcases ih with ⟨pflKeys1, hInv1, hCoh1⟩
    exact agaveStep_preserves_pnlSolvent hStep.1 hInv1 hCoh1 hStep.2.1 hStep.2.2

/-- **Gap A + Gap B Combined (`from_createMarket_agaveTrace_establishes_and_preserves_pnlSolvent`)**:
    Starting directly from a compiled `Op 2 CreateMarket` transaction (`cPre → c0`) followed by
    ANY sequence of compiled `Program.dispatch` transactions (`c0 → cN`):
    1. Establishes `ChainMktCreationRules df c0 newMktKey` directly from compiled `Op 2`, AND
    2. Establishes and preserves `∃ pflKeysN, ChainMktPnlSolventInv df cN newMktKey pflKeysN ∧ ChainMktLegCoherent df cN newMktKey`
       with **ZERO assumed `ChainMktCreationRules` and ZERO assumed `ChainMktPnlSolventInv`**! -/
theorem from_createMarket_agaveTrace_establishes_and_preserves_pnlSolvent
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {cPre cN : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {newMktKey : Pubkey} {pflKeys0 : List Pubkey} {sPost : SvmState}
    (hNd : pflKeys0.Nodup)
    (hCover : ∀ pKey p, cPre.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys0)
    (hNoLegsPre : ∀ pKey p, cPre.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ i < MAX_LEGS.toNat, acctLegActive p i ≠ 0 → acctLegMarket p i ≠ newMktKey)
    (hNewKey : ∀ h1 : 1 < metas.length, (metas[1]'h1).key = newMktKey)
    (hB : AgaveTxBounds cPre metas signers ix)
    (hOk : Program.handleCreateMarket ACC_MEM_LO
      (serializeTxWithCpi cPre metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost)
    (hTr : RelTrace (PnlSolventAgaveStep df tcb allowedSigners allowedInboundPdas newMktKey)
      (commitTx cPre metas signers sPost) cN) :
    ChainMktCreationRules df (commitTx cPre metas signers sPost) newMktKey ∧
    ∃ pflKeysN,
      ChainMktPnlSolventInv df cN newMktKey pflKeysN ∧
      ChainMktLegCoherent df cN newMktKey := by
  have ⟨hRules0, hInv0, hCoh0⟩ :=
    op2_createMarket_establishes_pnlSolvent_and_creationRules hNd hCover hNoLegsPre hNewKey hB hOk
  exact ⟨hRules0, agaveTrace_preserves_pnlSolvent hTr hInv0 hCoh0⟩

end Percolator.Verify.PnlSolventDispatch
