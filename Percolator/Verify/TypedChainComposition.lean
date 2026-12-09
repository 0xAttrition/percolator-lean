/-
  Percolator.Verify.TypedChainComposition

  Typed `AccountDb` / `ChainTrace` composition directly over the compiled
  `Percolator.Core.dispatch` / `Percolator.Core.entrypoint` under `CpiPolicyAgave`.

  1. Dispatch structure: `dispatch_invalid_opcodes_err`, `dispatch_empty_ix_err`,
     `dispatch_cases` (21 handlers of `SimpleOps` / `VaultOps` / `TradeAndLiqOps`).
  2. `TypedChainGlobalInv` (typed readers only: `Dex` / `Market` / `PortfolioHeader` /
     `portfolioLayout.readSlotBytes`), and two-state `AuthFrozen`.
  3. `tick` / `externalTx` steps are proved outright; the 21 live handlers enter through
     `WaveHandlers` (one `HandlerPres` per opcode, grouped by compiled module), so Wave 3A/3C/3D
     discharge them one line each. All trace theorems are CONDITIONAL on those obligations
     (plus `HandlerInsDeposit` for the Op 8 floor and `HandlerKRate` for the noSatLoss discharge).
     The Op 8 floor takes the fronting cap as a hypothesis: Core Op 9 may lower insurance below it,
     and Core Op 8 mints no shares (the LP share supply is an external quantity).
  4. `typedChainTrace_{preserves_globalInv, vault_never_insolvent, no_unauthorized_outflow,
     bounty_not_claimable, late_depositor_ins_floor, noSatLoss_discharge}`.
-/
import Percolator.Layout
import LeanSVM.Verify
import Percolator.Core.Dispatch

namespace Percolator.Verify.TypedChainComposition

open LeanSVM LeanSVM.Verify LeanSVM.Input
open Percolator

/-! ## 1. Dispatch-level structure of `Percolator.Core.dispatch` -/

inductive LiveOp where
  | initDex
  | createMarket
  | updateOracle
  | initPortfolio
  | depositCollateral
  | withdrawCollateral
  | depositInsurance
  | withdrawInsurance
  | refreshLeg
  | trade
  | liquidate
  | clearDeadLeg
  | startWindDown
  | resolveMarket
  | claimResolved
  | closeAccount
  | claimReward
  | setPortfolioMatcher
  | tradeWithMatcher
  | depositBuffer
  | withdrawBuffer
  deriving DecidableEq

def LiveOp.code : LiveOp → UInt8
  | .initDex => IxOp.initDex
  | .createMarket => IxOp.createMarket
  | .updateOracle => IxOp.updateOracle
  | .initPortfolio => IxOp.initPortfolio
  | .depositCollateral => IxOp.depositCollateral
  | .withdrawCollateral => IxOp.withdrawCollateral
  | .depositInsurance => IxOp.depositInsurance
  | .withdrawInsurance => IxOp.withdrawInsurance
  | .refreshLeg => IxOp.refreshLeg
  | .trade => IxOp.trade
  | .liquidate => IxOp.liquidate
  | .clearDeadLeg => IxOp.clearDeadLeg
  | .startWindDown => IxOp.startWindDown
  | .resolveMarket => IxOp.resolveMarket
  | .claimResolved => IxOp.claimResolved
  | .closeAccount => IxOp.closeAccount
  | .claimReward => IxOp.claimReward
  | .setPortfolioMatcher => IxOp.setPortfolioMatcher
  | .tradeWithMatcher => IxOp.tradeWithMatcher
  | .depositBuffer => IxOp.depositBuffer
  | .withdrawBuffer => IxOp.withdrawBuffer

def LiveOp.handler : LiveOp → Ptr → SolanaM Unit
  | .initDex => Percolator.Core.SimpleOps.handleInitDex
  | .createMarket => Percolator.Core.SimpleOps.handleCreateMarket
  | .updateOracle => Percolator.Core.SimpleOps.handleUpdateOracle
  | .initPortfolio => Percolator.Core.SimpleOps.handleInitPortfolio
  | .depositCollateral => Percolator.Core.VaultOps.handleDepositCollateral
  | .withdrawCollateral => Percolator.Core.VaultOps.handleWithdrawCollateral
  | .depositInsurance => Percolator.Core.VaultOps.handleDepositInsurance
  | .withdrawInsurance => Percolator.Core.VaultOps.handleWithdrawInsurance
  | .refreshLeg => Percolator.Core.TradeAndLiqOps.handleRefreshLeg
  | .trade => Percolator.Core.TradeAndLiqOps.handleTrade
  | .liquidate => Percolator.Core.TradeAndLiqOps.handleLiquidate
  | .clearDeadLeg => Percolator.Core.TradeAndLiqOps.handleClearDeadLeg
  | .startWindDown => Percolator.Core.SimpleOps.handleStartWindDown
  | .resolveMarket => Percolator.Core.SimpleOps.handleResolveMarket
  | .claimResolved => Percolator.Core.TradeAndLiqOps.handleClaimResolved
  | .closeAccount => Percolator.Core.SimpleOps.handleCloseAccount
  | .claimReward => Percolator.Core.VaultOps.handleClaimReward
  | .setPortfolioMatcher => Percolator.Core.SimpleOps.handleSetPortfolioMatcher
  | .tradeWithMatcher => Percolator.Core.TradeAndLiqOps.handleTradeWithMatcher
  | .depositBuffer => Percolator.Core.VaultOps.handleDepositBuffer
  | .withdrawBuffer => Percolator.Core.VaultOps.handleWithdrawBuffer

/-- The route table of `Core.dispatch`, factored out as a pure function of the opcode byte. -/
def route (o : UInt8) (input : Ptr) : SolanaM Unit :=
  if o == IxOp.initDex then Percolator.Core.SimpleOps.handleInitDex input
  else if o == IxOp.createMarket then Percolator.Core.SimpleOps.handleCreateMarket input
  else if o == IxOp.updateOracle then Percolator.Core.SimpleOps.handleUpdateOracle input
  else if o == IxOp.initPortfolio then Percolator.Core.SimpleOps.handleInitPortfolio input
  else if o == IxOp.depositCollateral then Percolator.Core.VaultOps.handleDepositCollateral input
  else if o == IxOp.withdrawCollateral then Percolator.Core.VaultOps.handleWithdrawCollateral input
  else if o == IxOp.depositInsurance then Percolator.Core.VaultOps.handleDepositInsurance input
  else if o == IxOp.withdrawInsurance then Percolator.Core.VaultOps.handleWithdrawInsurance input
  else if o == IxOp.refreshLeg then Percolator.Core.TradeAndLiqOps.handleRefreshLeg input
  else if o == IxOp.trade then Percolator.Core.TradeAndLiqOps.handleTrade input
  else if o == IxOp.liquidate then Percolator.Core.TradeAndLiqOps.handleLiquidate input
  else if o == IxOp.clearDeadLeg then Percolator.Core.TradeAndLiqOps.handleClearDeadLeg input
  else if o == IxOp.startWindDown then Percolator.Core.SimpleOps.handleStartWindDown input
  else if o == IxOp.resolveMarket then Percolator.Core.SimpleOps.handleResolveMarket input
  else if o == IxOp.claimResolved then Percolator.Core.TradeAndLiqOps.handleClaimResolved input
  else if o == IxOp.closeAccount then Percolator.Core.SimpleOps.handleCloseAccount input
  else if o == IxOp.claimReward then Percolator.Core.VaultOps.handleClaimReward input
  else if o == IxOp.setPortfolioMatcher then Percolator.Core.SimpleOps.handleSetPortfolioMatcher input
  else if o == IxOp.tradeWithMatcher then Percolator.Core.TradeAndLiqOps.handleTradeWithMatcher input
  else if o == IxOp.depositBuffer then Percolator.Core.VaultOps.handleDepositBuffer input
  else if o == IxOp.withdrawBuffer then Percolator.Core.VaultOps.handleWithdrawBuffer input
  else SolanaM.fail PErr.invalidInstruction

theorem route_cases {o : UInt8} {input : Ptr} {s s' : SvmState}
    (h : route o input s = .ok () s') :
    ∃ op : LiveOp, o = op.code ∧ op.handler input s = .ok () s' := by
  unfold route at h
  by_cases hinitDex : (o == IxOp.initDex) = true
  · simp only [hinitDex, ↓reduceIte] at h; exact ⟨.initDex, beq_iff_eq.mp hinitDex, h⟩
  have hinitDex' : (o == IxOp.initDex) = false := by simpa using hinitDex
  simp only [hinitDex', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hcreateMarket : (o == IxOp.createMarket) = true
  · simp only [hcreateMarket, ↓reduceIte] at h; exact ⟨.createMarket, beq_iff_eq.mp hcreateMarket, h⟩
  have hcreateMarket' : (o == IxOp.createMarket) = false := by simpa using hcreateMarket
  simp only [hcreateMarket', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hupdateOracle : (o == IxOp.updateOracle) = true
  · simp only [hupdateOracle, ↓reduceIte] at h; exact ⟨.updateOracle, beq_iff_eq.mp hupdateOracle, h⟩
  have hupdateOracle' : (o == IxOp.updateOracle) = false := by simpa using hupdateOracle
  simp only [hupdateOracle', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hinitPortfolio : (o == IxOp.initPortfolio) = true
  · simp only [hinitPortfolio, ↓reduceIte] at h; exact ⟨.initPortfolio, beq_iff_eq.mp hinitPortfolio, h⟩
  have hinitPortfolio' : (o == IxOp.initPortfolio) = false := by simpa using hinitPortfolio
  simp only [hinitPortfolio', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hdepositCollateral : (o == IxOp.depositCollateral) = true
  · simp only [hdepositCollateral, ↓reduceIte] at h; exact ⟨.depositCollateral, beq_iff_eq.mp hdepositCollateral, h⟩
  have hdepositCollateral' : (o == IxOp.depositCollateral) = false := by simpa using hdepositCollateral
  simp only [hdepositCollateral', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hwithdrawCollateral : (o == IxOp.withdrawCollateral) = true
  · simp only [hwithdrawCollateral, ↓reduceIte] at h; exact ⟨.withdrawCollateral, beq_iff_eq.mp hwithdrawCollateral, h⟩
  have hwithdrawCollateral' : (o == IxOp.withdrawCollateral) = false := by simpa using hwithdrawCollateral
  simp only [hwithdrawCollateral', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hdepositInsurance : (o == IxOp.depositInsurance) = true
  · simp only [hdepositInsurance, ↓reduceIte] at h; exact ⟨.depositInsurance, beq_iff_eq.mp hdepositInsurance, h⟩
  have hdepositInsurance' : (o == IxOp.depositInsurance) = false := by simpa using hdepositInsurance
  simp only [hdepositInsurance', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hwithdrawInsurance : (o == IxOp.withdrawInsurance) = true
  · simp only [hwithdrawInsurance, ↓reduceIte] at h; exact ⟨.withdrawInsurance, beq_iff_eq.mp hwithdrawInsurance, h⟩
  have hwithdrawInsurance' : (o == IxOp.withdrawInsurance) = false := by simpa using hwithdrawInsurance
  simp only [hwithdrawInsurance', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hrefreshLeg : (o == IxOp.refreshLeg) = true
  · simp only [hrefreshLeg, ↓reduceIte] at h; exact ⟨.refreshLeg, beq_iff_eq.mp hrefreshLeg, h⟩
  have hrefreshLeg' : (o == IxOp.refreshLeg) = false := by simpa using hrefreshLeg
  simp only [hrefreshLeg', Bool.false_eq_true, ↓reduceIte] at h
  by_cases htrade : (o == IxOp.trade) = true
  · simp only [htrade, ↓reduceIte] at h; exact ⟨.trade, beq_iff_eq.mp htrade, h⟩
  have htrade' : (o == IxOp.trade) = false := by simpa using htrade
  simp only [htrade', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hliquidate : (o == IxOp.liquidate) = true
  · simp only [hliquidate, ↓reduceIte] at h; exact ⟨.liquidate, beq_iff_eq.mp hliquidate, h⟩
  have hliquidate' : (o == IxOp.liquidate) = false := by simpa using hliquidate
  simp only [hliquidate', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hclearDeadLeg : (o == IxOp.clearDeadLeg) = true
  · simp only [hclearDeadLeg, ↓reduceIte] at h; exact ⟨.clearDeadLeg, beq_iff_eq.mp hclearDeadLeg, h⟩
  have hclearDeadLeg' : (o == IxOp.clearDeadLeg) = false := by simpa using hclearDeadLeg
  simp only [hclearDeadLeg', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hstartWindDown : (o == IxOp.startWindDown) = true
  · simp only [hstartWindDown, ↓reduceIte] at h; exact ⟨.startWindDown, beq_iff_eq.mp hstartWindDown, h⟩
  have hstartWindDown' : (o == IxOp.startWindDown) = false := by simpa using hstartWindDown
  simp only [hstartWindDown', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hresolveMarket : (o == IxOp.resolveMarket) = true
  · simp only [hresolveMarket, ↓reduceIte] at h; exact ⟨.resolveMarket, beq_iff_eq.mp hresolveMarket, h⟩
  have hresolveMarket' : (o == IxOp.resolveMarket) = false := by simpa using hresolveMarket
  simp only [hresolveMarket', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hclaimResolved : (o == IxOp.claimResolved) = true
  · simp only [hclaimResolved, ↓reduceIte] at h; exact ⟨.claimResolved, beq_iff_eq.mp hclaimResolved, h⟩
  have hclaimResolved' : (o == IxOp.claimResolved) = false := by simpa using hclaimResolved
  simp only [hclaimResolved', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hcloseAccount : (o == IxOp.closeAccount) = true
  · simp only [hcloseAccount, ↓reduceIte] at h; exact ⟨.closeAccount, beq_iff_eq.mp hcloseAccount, h⟩
  have hcloseAccount' : (o == IxOp.closeAccount) = false := by simpa using hcloseAccount
  simp only [hcloseAccount', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hclaimReward : (o == IxOp.claimReward) = true
  · simp only [hclaimReward, ↓reduceIte] at h; exact ⟨.claimReward, beq_iff_eq.mp hclaimReward, h⟩
  have hclaimReward' : (o == IxOp.claimReward) = false := by simpa using hclaimReward
  simp only [hclaimReward', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hsetPortfolioMatcher : (o == IxOp.setPortfolioMatcher) = true
  · simp only [hsetPortfolioMatcher, ↓reduceIte] at h; exact ⟨.setPortfolioMatcher, beq_iff_eq.mp hsetPortfolioMatcher, h⟩
  have hsetPortfolioMatcher' : (o == IxOp.setPortfolioMatcher) = false := by simpa using hsetPortfolioMatcher
  simp only [hsetPortfolioMatcher', Bool.false_eq_true, ↓reduceIte] at h
  by_cases htradeWithMatcher : (o == IxOp.tradeWithMatcher) = true
  · simp only [htradeWithMatcher, ↓reduceIte] at h; exact ⟨.tradeWithMatcher, beq_iff_eq.mp htradeWithMatcher, h⟩
  have htradeWithMatcher' : (o == IxOp.tradeWithMatcher) = false := by simpa using htradeWithMatcher
  simp only [htradeWithMatcher', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hdepositBuffer : (o == IxOp.depositBuffer) = true
  · simp only [hdepositBuffer, ↓reduceIte] at h; exact ⟨.depositBuffer, beq_iff_eq.mp hdepositBuffer, h⟩
  have hdepositBuffer' : (o == IxOp.depositBuffer) = false := by simpa using hdepositBuffer
  simp only [hdepositBuffer', Bool.false_eq_true, ↓reduceIte] at h
  by_cases hwithdrawBuffer : (o == IxOp.withdrawBuffer) = true
  · simp only [hwithdrawBuffer, ↓reduceIte] at h; exact ⟨.withdrawBuffer, beq_iff_eq.mp hwithdrawBuffer, h⟩
  have hwithdrawBuffer' : (o == IxOp.withdrawBuffer) = false := by simpa using hwithdrawBuffer
  simp only [hwithdrawBuffer', Bool.false_eq_true, ↓reduceIte] at h
  exact absurd h (by simp)

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s s1 : SvmState} (hm : m s = .ok a s1) : (m >>= f) s = f a s1 := by
  change SolanaM.bind m f s = f a s1; unfold SolanaM.bind; rw [hm]

/-- Deleted / unassigned instruction opcodes: `1`, `3`, `15`, `18`, `20`, and `op ≥ 26`. -/
def isDeadOp (op : UInt8) : Prop :=
  op = 1 ∨ op = 3 ∨ op = 15 ∨ op = 18 ∨ op = 20 ∨ 26 ≤ op.toNat

/-- Exact P&L fixed-point denominator `POS_SCALE * K_SCALE = 10^10`. -/
def chainPnlDenom : Nat := POS_SCALE.toNat * K_SCALE.toNat

private theorem dead_beq_false (op c : UInt8) (hDead : isDeadOp op)
    (hc : c ≠ 1 ∧ c ≠ 3 ∧ c ≠ 15 ∧ c ≠ 18 ∧ c ≠ 20 ∧ c.toNat < 26) : (op == c) = false := by
  rw [beq_eq_false_iff_ne]
  rintro rfl
  rcases hDead with rfl | rfl | rfl | rfl | rfl | hge
  · exact hc.1 rfl
  · exact hc.2.1 rfl
  · exact hc.2.2.1 rfl
  · exact hc.2.2.2.1 rfl
  · exact hc.2.2.2.2.1 rfl
  · exact Nat.not_lt.mpr hge hc.2.2.2.2.2

/-- `Core.dispatch` is `route` applied to the first instruction-data byte, once the
    (state-preserving) parse succeeds and the instruction is non-empty. -/
theorem dispatch_eq_route {input : Ptr} {s s1 : SvmState} {n : UInt64} {acc0 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1) (hLen : 1 ≤ ix.len.toNat) :
    Percolator.Core.dispatch input s = route (s.readU8 ix.ptr) input s := by
  have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hParse
  subst s1
  unfold Percolator.Core.dispatch
  rw [bind_ok hParse]; dsimp only
  have hGe : decide (ix.len ≥ 1) = true :=
    decide_eq_true ((UInt64.le_iff_toNat_le (a := 1) (b := ix.len)).mpr hLen)
  rw [bind_ok (require_succeeds _ _ s hGe)]
  have hLd : loadU8 ix.ptr 0 s = .ok (s.readU8 ix.ptr) s := by
    unfold loadU8; rw [u64_add_0]; rfl
  rw [bind_ok hLd]
  rfl

/-- **Dead / unassigned opcodes** (`1, 3, 15, 18, 20` and `op ≥ 26`) fail with
    `PErr.invalidInstruction` and leave the state untouched. -/
theorem dispatch_invalid_opcodes_err {input : Ptr} {s s1 : SvmState} {n : UInt64}
    {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat) (hDead : isDeadOp (s.readU8 ix.ptr)) :
    Percolator.Core.dispatch input s = .err PErr.invalidInstruction s := by
  rw [dispatch_eq_route hParse hLen]
  unfold route
  repeat (rw [dead_beq_false _ _ hDead (by decide)]; simp only [Bool.false_eq_true, ↓reduceIte])
  rfl

/-- Entry-point ABI form of `dispatch_invalid_opcodes_err`: exit code `123`, state unchanged. -/
theorem entrypoint_invalid_opcodes_err {input : Ptr} {s s1 : SvmState} {n : UInt64}
    {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat) (hDead : isDeadOp (s.readU8 ix.ptr)) :
    Percolator.Core.entrypoint input s = (PErr.invalidInstruction, s) := by
  unfold Percolator.Core.entrypoint SolanaM.runEntry
  rw [dispatch_invalid_opcodes_err hParse hLen hDead]

/-- **Empty instruction data** fails with `Err.invalidInstructionData`, state untouched. -/
theorem dispatch_empty_ix_err {input : Ptr} {s s1 : SvmState} {n : UInt64}
    {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hEmpty : ¬ 1 ≤ ix.len.toNat) :
    Percolator.Core.dispatch input s = .err Err.invalidInstructionData s := by
  have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hParse
  subst s1
  unfold Percolator.Core.dispatch
  rw [bind_ok hParse]; dsimp only
  have hLt : ¬ (decide (ix.len ≥ 1) = true) := fun h =>
    hEmpty (UInt64.le_iff_toNat_le.mp (of_decide_eq_true h))
  have hF : decide (ix.len ≥ 1) = false := by simpa using hLt
  unfold SolanaM.require; rw [hF]
  rfl

theorem entrypoint_empty_ix_err {input : Ptr} {s s1 : SvmState} {n : UInt64}
    {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hEmpty : ¬ 1 ≤ ix.len.toNat) :
    Percolator.Core.entrypoint input s = (Err.invalidInstructionData, s) := by
  unfold Percolator.Core.entrypoint SolanaM.runEntry
  rw [dispatch_empty_ix_err hParse hEmpty]

/-- Any successful dispatch runs exactly one of the 21 live handlers, selected by the first
    instruction byte, from the (unchanged) entry state. -/
theorem dispatch_ok_exists_op {input : Ptr} {s s' : SvmState}
    (hOk : Percolator.Core.dispatch input s = .ok () s') :
    ∃ op : LiveOp, ∃ (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s1 : SvmState),
      parseIxOnly input s = .ok (n, acc0, ix, progId) s1 ∧ 1 ≤ ix.len.toNat ∧
      s.readU8 ix.ptr = op.code ∧ op.handler input s = .ok () s' := by
  have hOk0 := hOk
  unfold Percolator.Core.dispatch at hOk0
  rw [bind_ok_iff] at hOk0
  obtain ⟨⟨n, acc0, ix, progId⟩, s1, hP, hK⟩ := hOk0
  have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hP
  subst s1
  dsimp only at hK
  rw [bind_ok_iff] at hK
  obtain ⟨u, s2, hReq, _⟩ := hK
  rw [require_ok_iff] at hReq
  have hLen : 1 ≤ ix.len.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hReq.1)
  rw [dispatch_eq_route hP hLen] at hOk
  obtain ⟨op, hCode, hH⟩ := route_cases hOk
  exact ⟨op, n, acc0, ix, progId, s, hP, hLen, hCode, hH⟩

/-- Entry-point ABI bridge: a successful `dispatch` is exit code `0` with the same state. -/
theorem entrypoint_of_dispatch_ok {input : Ptr} {s s' : SvmState}
    (hOk : Percolator.Core.dispatch input s = .ok () s') :
    Percolator.Core.entrypoint input s = (0, s') := by
  unfold Percolator.Core.entrypoint SolanaM.runEntry
  rw [hOk]

/-- **21-way case split** of a successful `Core.dispatch` into the exact 21 compiled handlers
    (`SimpleOps` / `VaultOps` / `TradeAndLiqOps`), each tagged with its opcode byte. -/
theorem dispatch_cases {input : Ptr} {s s' : SvmState}
    (hOk : Percolator.Core.dispatch input s = .ok () s') :
    ∃ (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, acc0, ix, progId) s ∧ 1 ≤ ix.len.toNat ∧
      ((s.readU8 ix.ptr = IxOp.initDex ∧ Percolator.Core.SimpleOps.handleInitDex input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.createMarket ∧ Percolator.Core.SimpleOps.handleCreateMarket input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.updateOracle ∧ Percolator.Core.SimpleOps.handleUpdateOracle input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.initPortfolio ∧ Percolator.Core.SimpleOps.handleInitPortfolio input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.depositCollateral ∧ Percolator.Core.VaultOps.handleDepositCollateral input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.withdrawCollateral ∧ Percolator.Core.VaultOps.handleWithdrawCollateral input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.depositInsurance ∧ Percolator.Core.VaultOps.handleDepositInsurance input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.withdrawInsurance ∧ Percolator.Core.VaultOps.handleWithdrawInsurance input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.refreshLeg ∧ Percolator.Core.TradeAndLiqOps.handleRefreshLeg input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.trade ∧ Percolator.Core.TradeAndLiqOps.handleTrade input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.liquidate ∧ Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.clearDeadLeg ∧ Percolator.Core.TradeAndLiqOps.handleClearDeadLeg input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.startWindDown ∧ Percolator.Core.SimpleOps.handleStartWindDown input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.resolveMarket ∧ Percolator.Core.SimpleOps.handleResolveMarket input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.claimResolved ∧ Percolator.Core.TradeAndLiqOps.handleClaimResolved input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.closeAccount ∧ Percolator.Core.SimpleOps.handleCloseAccount input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.claimReward ∧ Percolator.Core.VaultOps.handleClaimReward input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.setPortfolioMatcher ∧ Percolator.Core.SimpleOps.handleSetPortfolioMatcher input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.tradeWithMatcher ∧ Percolator.Core.TradeAndLiqOps.handleTradeWithMatcher input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.depositBuffer ∧ Percolator.Core.VaultOps.handleDepositBuffer input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.withdrawBuffer ∧ Percolator.Core.VaultOps.handleWithdrawBuffer input s = .ok () s')) := by
  obtain ⟨op, n, acc0, ix, progId, s1, hP, hLen, hCode, hH⟩ := dispatch_ok_exists_op hOk
  have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hP
  subst s1
  refine ⟨n, acc0, ix, progId, hP, hLen, ?_⟩
  cases op
  · exact Or.inl ⟨hCode, hH⟩
  · exact Or.inr (Or.inl ⟨hCode, hH⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCode, hH⟩)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hCode, hH⟩))))))))))))))))))))

/-! ## 2. Account database, typed readers, canonical global invariant -/

/-- The persistent account database of the chain model. -/
abbrev AccountDb := Chain

/-- Typed views of an account's bytes (no raw byte offsets: everything goes through the
    `svm_struct` codecs `Dex` / `Market` / `PortfolioHeader` / `portfolioLayout`). -/
def dexOf (a : ChainAcct) : Dex := Dex.readBytes a.data
def mktOf (a : ChainAcct) : Market := Market.readBytes a.data
def pflOf (a : ChainAcct) : PortfolioHeader := PortfolioHeader.readBytes a.data
def legOf (a : ChainAcct) (j : Nat) : Leg := portfolioLayout.readSlotBytes a.data j

def IsDexAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = Dex.size.toNat ∧ (dexOf a).magic = MAGIC_DEX
def IsMktAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = Market.size.toNat ∧ (mktOf a).magic = MAGIC_MARKET
def IsPflAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = portfolioLayout.totalSize.toNat ∧
    (pflOf a).magic = MAGIC_PORTFOLIO
/-- Tombstoned program-owned account (closed accounts never carry a live discriminator). -/
def IsRetiredAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ 4 ≤ a.data.size ∧ byteArrayReadU32 a.data 0 = MAGIC_CLOSED

/-- Sum of a per-leg `UInt64` field over the *active* leg slots of a portfolio
    (matching `Spec.PflTotalLockedMmExact` so `findOrAllocLegSlot` and `freeLegIfEmpty` preserve it). -/
def legSum (f : Leg → UInt64) (a : ChainAcct) : Nat :=
  ((List.range MAX_LEGS.toNat).map fun j =>
    if (legOf a j).active = 0 then 0 else (f (legOf a j)).toNat).sum

/-- Portfolio locked-MM exactness: `totalLockedMm` equals the exact sum of `lockedMm`
    across all active leg slots (matching `Promises.PflTotalLockedMmExact` 1:1). -/
def PflMmExact (a : ChainAcct) : Prop :=
  (pflOf a).totalLockedMm.toNat = legSum Leg.lockedMm a

/-- Dex bucket conservation `C + I + R + F + B = V`. -/
def DexBucketsConserved (d : Dex) : Prop :=
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat

/-- Per-market global invariant matching `Promises.ChainGlobalInv` (`Spec.ChainMktMaxFrontValid`):
    ADL factors bounded by `ADL_ONE`, `maxFrontBps ≤ BPS_DEN` (`10_000`), `realizedPool`/`insFronted` mutex,
    zero fronting when `maxFrontBps = 0`, and bounded pro-rata resolution ratio. -/
def MktGlobalInv (m : Market) : Prop :=
  m.adlLong ≤ ADL_ONE ∧ m.adlShort ≤ ADL_ONE ∧
  m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
  (m.realizedPool = 0 ∨ m.insFronted = 0) ∧
  (m.maxFrontBps = 0 → m.insFronted = 0) ∧
  (m.status = STATUS_RESOLVED → m.resolvedNum.toNat ≤ m.resolvedDen.toNat)

/-- The immutable authority keys of a market. -/
def mktAuthKeys (m : Market) : Pubkey × Pubkey × Pubkey × Pubkey :=
  (m.oracleAuth, m.insuranceAuth, m.bufferAuth, m.rewardRecipient)

/-- The 10 birth-frozen rule fields of a `Market`. -/
structure MarketRules where
  imBps : UInt64
  mmBps : UInt64
  liqFeeBps : UInt64
  tradeFeeBps : UInt64
  maxMoveBps : UInt64
  maxOi : UInt64
  minMm : UInt64
  fundingCfg : UInt64
  maxStaleness : UInt64
  maxFrontBps : UInt16
  deriving DecidableEq

def marketRules (m : Market) : MarketRules where
  imBps := m.imBps
  mmBps := m.mmBps
  liqFeeBps := m.liqFeeBps
  tradeFeeBps := m.tradeFeeBps
  maxMoveBps := m.maxMoveBps
  maxOi := m.maxOi
  minMm := m.minMm
  fundingCfg := m.fundingCfg
  maxStaleness := m.maxStaleness
  maxFrontBps := m.maxFrontBps

/-- The market fields preserved together by the handler and trace proofs. -/
def mktFrozenFields (m : Market) : (Pubkey × Pubkey × Pubkey × Pubkey) × MarketRules :=
  (mktAuthKeys m, marketRules m)

/-- **Canonical typed global invariant**, parameterised by the program id and the vault token
    account key (both are recovered existentially by `TypedChainGlobalInv`). -/
def TypedChainGlobalInvAt (progId vaultKey : Pubkey) (db : AccountDb) (dexKey : Pubkey) : Prop :=
  ∃ dA vA : ChainAcct,
    db.accts dexKey = some dA ∧ IsDexAcct progId dA ∧ (dexOf dA).vaultPda = vaultKey ∧
    DexBucketsConserved (dexOf dA) ∧
    db.accts vaultKey = some vA ∧ vA.isInitSplTokenV1 ∧ vA.splMint = (dexOf dA).quoteMint ∧
    vA.splOwner = vaultKey ∧ vA.splDelegateOpt = 0 ∧
    (dexOf dA).vaultBalance.toNat ≤ vA.splAmount.toNat ∧
    (∀ k a, db.accts k = some a → IsMktAcct progId a → (mktOf a).dex = dexKey →
      MktGlobalInv (mktOf a)) ∧
    (∀ k a, db.accts k = some a → IsPflAcct progId a → (pflOf a).dex = dexKey → PflMmExact a)

/-- `TypedChainGlobalInv db dexKey`: the global invariant of the Percolator DEX at `dexKey`. -/
def TypedChainGlobalInv (db : AccountDb) (dexKey : Pubkey) : Prop :=
  ∃ progId vaultKey, TypedChainGlobalInvAt progId vaultKey db dexKey

theorem TypedChainGlobalInvAt.toInv {progId vaultKey : Pubkey} {db : AccountDb} {dexKey : Pubkey}
    (h : TypedChainGlobalInvAt progId vaultKey db dexKey) : TypedChainGlobalInv db dexKey :=
  ⟨progId, vaultKey, h⟩

/-- Two-state immutability of the DEX authorities and the market authorities and rules.
    A live market keeps its birth fields or is retired. A retired account stays retired. -/
def AuthFrozen (progId dexKey : Pubkey) (c c' : AccountDb) : Prop :=
  (∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
    ∃ dA', c'.accts dexKey = some dA' ∧ IsDexAcct progId dA' ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧ (dexOf dA').vaultPda = (dexOf dA).vaultPda) ∧
  (∀ k a, c.accts k = some a → IsMktAcct progId a → (mktOf a).dex = dexKey →
    ∃ a', c'.accts k = some a' ∧
      ((IsMktAcct progId a' ∧ (mktOf a').dex = dexKey ∧ mktFrozenFields (mktOf a') = mktFrozenFields (mktOf a))
        ∨ IsRetiredAcct progId a')) ∧
  (∀ k a, c.accts k = some a → IsRetiredAcct progId a →
    ∃ a', c'.accts k = some a' ∧ IsRetiredAcct progId a')

theorem AuthFrozen.refl (progId dexKey : Pubkey) (c : AccountDb) : AuthFrozen progId dexKey c c :=
  ⟨fun dA h hl => ⟨dA, h, hl, rfl, rfl⟩,
   fun _ a h hl hd => ⟨a, h, Or.inl ⟨hl, hd, rfl⟩⟩,
   fun _ a h hr => ⟨a, h, hr⟩⟩

theorem AuthFrozen.trans {progId dexKey : Pubkey} {c1 c2 c3 : AccountDb}
    (h12 : AuthFrozen progId dexKey c1 c2) (h23 : AuthFrozen progId dexKey c2 c3) :
    AuthFrozen progId dexKey c1 c3 := by
  obtain ⟨d12, m12, r12⟩ := h12
  obtain ⟨d23, m23, r23⟩ := h23
  refine ⟨fun dA h hl => ?_, fun k a h hl hd => ?_, fun k a h hr => ?_⟩
  · obtain ⟨dA2, h2, hl2, q2, v2⟩ := d12 dA h hl
    obtain ⟨dA3, h3, hl3, q3, v3⟩ := d23 dA2 h2 hl2
    exact ⟨dA3, h3, hl3, q3.trans q2, v3.trans v2⟩
  · obtain ⟨a2, h2, hc⟩ := m12 k a h hl hd
    rcases hc with ⟨hl2, hd2, hk2⟩ | hr2
    · obtain ⟨a3, h3, hc3⟩ := m23 k a2 h2 hl2 hd2
      rcases hc3 with ⟨hl3, hd3, hk3⟩ | hr3
      · exact ⟨a3, h3, Or.inl ⟨hl3, hd3, hk3.trans hk2⟩⟩
      · exact ⟨a3, h3, Or.inr hr3⟩
    · obtain ⟨a3, h3, hr3⟩ := r23 k a2 h2 hr2
      exact ⟨a3, h3, Or.inr hr3⟩
  · obtain ⟨a2, h2, hr2⟩ := r12 k a h hr
    exact r23 k a2 h2 hr2

/-! ## 3. Typed world, ledger, and the per-handler obligation interface -/

/-- Deployment parameters of a typed chain trace over the compiled `Core.dispatch`
    (matching `Assumptions.PercolatorTCB` 1:1). -/
structure TypedWorld where
  progId : Pubkey
  dexKey : Pubkey
  vaultKey : Pubkey
  vaultBump : UInt8
  isOffCurve : IsOffCurvePda
  allowedSigners : Pubkey → Prop
  allowedInboundPdas : Pubkey → Prop
  /-- The vault token account key is an off-curve program PDA (nobody can sign for it). -/
  hVaultOff : isOffCurve vaultKey
  /-- No external caller program can produce an inbound CPI PDA signature for our own vault PDA. -/
  hVaultNotInbound : ¬ allowedInboundPdas vaultKey
  /-- The vault PDA is derived from `[TAG_DEX_VAULT, dexKey, vaultBump]` under `progId`. -/
  hVaultDerived :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump) (pubkeyToBytes progId) =
      pubkeyToBytes vaultKey
  /-- Cryptographic PDA target-seed uniqueness: no other `(otherDex, otherBump)` can derive `vaultKey`. -/
  hVaultUnique :
    PdaTargetSeedUnique vaultKey (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump)
      (pubkeyToBytes progId)

namespace TypedWorld
variable (w : TypedWorld)

/-- Derived 3-seed vault PDA uniqueness: any `TAG_DEX_VAULT` signing PDA equal to `w.vaultKey`
    must use `w.dexKey` and `w.vaultBump`. -/
theorem vaultPdaTargetSeedUnique (otherKey : Pubkey) (otherBump : UInt8)
    (hEq : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump) (pubkeyToBytes w.progId) =
           pubkeyToBytes w.vaultKey) :
    otherKey = w.dexKey ∧ otherBump = w.vaultBump := by
  have ⟨_, hKey, hBump⟩ := pda3_target_seed_unique w.hVaultUnique hEq
  exact ⟨hKey, hBump⟩

/-- Under `ExtendedSignerOk`, `w.vaultKey` can never appear in the transaction signer list
    (it is off-curve so no user keypair can sign for it, and not an external inbound CPI PDA). -/
theorem vaultKey_not_mem_signers {signers : List Pubkey}
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers) :
    w.vaultKey ∉ signers := by
  intro hMem
  rcases hSig w.vaultKey hMem with ⟨_, hOn⟩ | ⟨hIn, _⟩
  · exact hOn w.hVaultOff
  · exact w.hVaultNotInbound hIn

/-- The Agave chain step over the compiled `Percolator.Core.dispatch` (`CpiPolicyAgave` matchers). -/
abbrev Step : AccountDb → AccountDb → List Pubkey → Prop :=
  ProgramAgaveStep w.progId Percolator.Core.dispatch w.isOffCurve (fun k => k = w.vaultKey)
    w.allowedSigners w.allowedInboundPdas (fun _ => True)

abbrev Inv (c : AccountDb) : Prop := TypedChainGlobalInvAt w.progId w.vaultKey c w.dexKey
abbrev Frozen (c c' : AccountDb) : Prop := AuthFrozen w.progId w.dexKey c c'

/-- Dex-internal vault balance `V` and real SPL vault balance `S`. -/
def vaultBal (c : AccountDb) : Nat := (dexOf (c.acctOrEmpty w.dexKey)).vaultBalance.toNat
def splBal (c : AccountDb) : Nat := (c.acctOrEmpty w.vaultKey).splAmount.toNat
/-- `C + I + R + F + B` of the dex account. -/
def liabilities (c : AccountDb) : Nat :=
  let d := dexOf (c.acctOrEmpty w.dexKey)
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat
end TypedWorld

/-- Outflow-authorised opcodes: `7, 9, 12, 21, 25`. -/
def LiveOp.isOutflow : LiveOp → Bool
  | .withdrawCollateral | .withdrawInsurance | .liquidate | .claimReward | .withdrawBuffer => true
  | _ => false

theorem LiveOp.isOutflow_iff (o : LiveOp) :
    o.isOutflow = true ↔ (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25) := by
  cases o <;> simp [LiveOp.isOutflow, LiveOp.code, IxOp.initDex, IxOp.createMarket,
    IxOp.updateOracle, IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral,
    IxOp.depositInsurance, IxOp.withdrawInsurance, IxOp.refreshLeg, IxOp.trade, IxOp.liquidate,
    IxOp.clearDeadLeg, IxOp.startWindDown, IxOp.resolveMarket, IxOp.claimResolved,
    IxOp.closeAccount, IxOp.claimReward, IxOp.setPortfolioMatcher, IxOp.tradeWithMatcher,
    IxOp.depositBuffer, IxOp.withdrawBuffer]

/-- What a step of kind `k` is (an idle environment step, or a live handler run). -/
inductive StepKind where
  | idle
  | live (o : LiveOp)

def StepKind.isOutflow : StepKind → Bool
  | .idle => false
  | .live o => o.isOutflow

/-- Single-step summary: invariant, authority freezing, the ledger inequality
    `S + V' ≤ S' + V` (the SPL surplus `S - V` never shrinks), and no SPL debit unless the
    step is an authorised outflow opcode. -/
def StepFacts (w : TypedWorld) (k : StepKind) (c c' : AccountDb) : Prop :=
  w.Inv c' ∧ w.Frozen c c' ∧ w.splBal c + w.vaultBal c' ≤ w.splBal c' + w.vaultBal c ∧
  (k.isOutflow = false → w.splBal c ≤ w.splBal c')

/-- **Handler obligation** for one live opcode: a successful run of the *compiled handler*
    itself (not of `dispatch`) from a state satisfying the invariant yields `StepFacts`. -/
def HandlerPres (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    StepFacts w (.live o) c (commitTx c metas signers sPost)

/-- Wave 3A obligations (`Core.SimpleOps`, 8 opcodes). -/
structure SimpleOpsPres (w : TypedWorld) : Prop where
  initDex : HandlerPres w .initDex
  createMarket : HandlerPres w .createMarket
  updateOracle : HandlerPres w .updateOracle
  initPortfolio : HandlerPres w .initPortfolio
  startWindDown : HandlerPres w .startWindDown
  resolveMarket : HandlerPres w .resolveMarket
  closeAccount : HandlerPres w .closeAccount
  setPortfolioMatcher : HandlerPres w .setPortfolioMatcher

/-- Wave 3C obligations (`Core.VaultOps`, 7 opcodes). -/
structure VaultOpsPres (w : TypedWorld) : Prop where
  depositCollateral : HandlerPres w .depositCollateral
  withdrawCollateral : HandlerPres w .withdrawCollateral
  depositInsurance : HandlerPres w .depositInsurance
  withdrawInsurance : HandlerPres w .withdrawInsurance
  claimReward : HandlerPres w .claimReward
  depositBuffer : HandlerPres w .depositBuffer
  withdrawBuffer : HandlerPres w .withdrawBuffer

/-- Wave 3D obligations (`Core.TradeAndLiqOps`, 6 opcodes). -/
structure TradeOpsPres (w : TypedWorld) : Prop where
  refreshLeg : HandlerPres w .refreshLeg
  trade : HandlerPres w .trade
  liquidate : HandlerPres w .liquidate
  clearDeadLeg : HandlerPres w .clearDeadLeg
  claimResolved : HandlerPres w .claimResolved
  tradeWithMatcher : HandlerPres w .tradeWithMatcher

/-- All 21 handler obligations, grouped by compiled module. -/
structure WaveHandlers (w : TypedWorld) : Prop where
  simple : SimpleOpsPres w
  vault : VaultOpsPres w
  trade : TradeOpsPres w

theorem WaveHandlers.get {w : TypedWorld} (H : WaveHandlers w) (o : LiveOp) : HandlerPres w o := by
  cases o
  · exact H.simple.initDex
  · exact H.simple.createMarket
  · exact H.simple.updateOracle
  · exact H.simple.initPortfolio
  · exact H.vault.depositCollateral
  · exact H.vault.withdrawCollateral
  · exact H.vault.depositInsurance
  · exact H.vault.withdrawInsurance
  · exact H.trade.refreshLeg
  · exact H.trade.trade
  · exact H.trade.liquidate
  · exact H.trade.clearDeadLeg
  · exact H.simple.startWindDown
  · exact H.simple.resolveMarket
  · exact H.trade.claimResolved
  · exact H.simple.closeAccount
  · exact H.vault.claimReward
  · exact H.simple.setPortfolioMatcher
  · exact H.trade.tradeWithMatcher
  · exact H.vault.depositBuffer
  · exact H.vault.withdrawBuffer

/-! ## 4. Environment steps (`tick`, `externalTx`) preserve everything outright -/

private theorem magic_zero_of_allZero {a : ChainAcct}
    (hZ : ∀ i, i < a.data.size → byteArrayRead a.data i = 0) : byteArrayReadU32 a.data 0 = 0 := by
  have hByte : ∀ j : Nat, byteArrayRead a.data j = 0 := fun j => by
    by_cases hj : j < a.data.size
    · exact hZ j hj
    · unfold byteArrayRead; simp [hj]
  unfold byteArrayReadU32
  rw [hByte 0, hByte 1, hByte 2, hByte 3]
  decide

/-- A program-owned account with non-zero discriminator after an external step was already
    program-owned (with identical data) before it. -/
theorem ext_backtrack {w : TypedWorld} {ext : Pubkey} {c c' : AccountDb} (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c')
    {k : Pubkey} {a2 : ChainAcct} (h2 : c'.accts k = some a2) (hOwn2 : a2.owner = w.progId)
    (hMag : byteArrayReadU32 a2.data 0 ≠ 0) :
    ∃ a1 lam', c.accts k = some a1 ∧ a1.owner = w.progId ∧ a2 = { a1 with lamports := lam' } := by
  cases h1 : c.accts k with
  | none =>
    exact absurd (magic_zero_of_allZero (hExt.assignZeroInit w.progId k a2 hNe.symm (Or.inl h1) h2 hOwn2)) hMag
  | some a1 =>
    by_cases hOwn1 : a1.owner = w.progId
    · obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hOwn1
      rw [hPost] at h2; cases h2
      exact ⟨a1, lam', rfl, hOwn1, rfl⟩
    · exact absurd (magic_zero_of_allZero (hExt.assignZeroInit w.progId k a2 hNe.symm
        (Or.inr ⟨a1, h1, hOwn1⟩) h2 hOwn2)) hMag

private theorem acctOrEmpty_of_some {c : AccountDb} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty; rw [h]

/-- `tick` steps (identical account table) are `StepFacts` for the idle kind. -/
theorem stepFacts_of_accts_eq {w : TypedWorld} {c c' : AccountDb} (hAccts : c'.accts = c.accts)
    (hInv : w.Inv c) : StepFacts w .idle c c' := by
  have hAO : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k := fun k => by
    unfold Chain.acctOrEmpty; rw [hAccts]
  have hS : w.splBal c' = w.splBal c := by unfold TypedWorld.splBal; rw [hAO]
  have hV : w.vaultBal c' = w.vaultBal c := by unfold TypedWorld.vaultBal; rw [hAO]
  refine ⟨?_, ?_, by omega, fun _ => by omega⟩
  · unfold TypedWorld.Inv TypedChainGlobalInvAt at hInv ⊢; rw [hAccts]; exact hInv
  · rw [TypedWorld.Frozen]
    refine ⟨fun dA h hl => ⟨dA, by rw [hAccts]; exact h, hl, rfl, rfl⟩,
      fun _ a h hl hd => ⟨a, by rw [hAccts]; exact h, Or.inl ⟨hl, hd, rfl⟩⟩,
      fun _ a h hr => ⟨a, by rw [hAccts]; exact h, hr⟩⟩

theorem stepFacts_of_external {w : TypedWorld} {ext : Pubkey} {c c' : AccountDb}
    (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c')
    (hInv : w.Inv c) : StepFacts w .idle c c' := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, hMk, hPf⟩ := hInv
  have hEff := agaveExternalIxStep_to_agaveExternalEffects hNe hExt
  obtain ⟨lamD, _, hD'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt hD hDl.1
  obtain ⟨vA', hV', hVi', hMint', hOwn', hDel', _, hAmt⟩ :=
    hEff.2.2.1 w.vaultKey vA hV hVi (Or.inl ⟨by rw [hOwn]; exact w.hVaultOff, hOwn⟩) (Or.inl hDel)
  have hDe : c'.acctOrEmpty w.dexKey = { dA with lamports := lamD } := acctOrEmpty_of_some hD'
  have hVe : c'.acctOrEmpty w.vaultKey = vA' := acctOrEmpty_of_some hV'
  have hDe0 : c.acctOrEmpty w.dexKey = dA := acctOrEmpty_of_some hD
  have hVe0 : c.acctOrEmpty w.vaultKey = vA := acctOrEmpty_of_some hV
  have hVb : w.vaultBal c' = w.vaultBal c := by
    unfold TypedWorld.vaultBal; rw [hDe, hDe0]; rfl
  have hSb : w.splBal c' = vA'.splAmount.toNat := by unfold TypedWorld.splBal; rw [hVe]
  have hSb0 : w.splBal c = vA.splAmount.toNat := by unfold TypedWorld.splBal; rw [hVe0]
  have hmk : MAGIC_MARKET ≠ 0 := by decide
  have hpf : MAGIC_PORTFOLIO ≠ 0 := by decide
  refine ⟨⟨{ dA with lamports := lamD }, vA', hD', hDl, hVk, hBk, hV', hVi',
      hMint'.trans hMint, hOwn'.trans hOwn, hDel'.trans hDel, Nat.le_trans hBack hAmt, ?_, ?_⟩,
    ⟨fun dA2 h hl => ?_, fun k a h hl hd => ?_, fun k a h hr => ?_⟩, by omega, fun _ => by omega⟩
  · intro k a2 h2 hl hd
    obtain ⟨a1, lam', h1, hOwn1, rfl⟩ :=
      ext_backtrack hNe hExt h2 hl.1 (fun h => hmk (hl.2.2.symm.trans h))
    exact hMk k a1 h1 hl hd
  · intro k a2 h2 hl hd
    obtain ⟨a1, lam', h1, hOwn1, rfl⟩ :=
      ext_backtrack hNe hExt h2 hl.1 (fun h => hpf (hl.2.2.symm.trans h))
    exact hPf k a1 h1 hl hd
  · rw [hD] at h; cases h
    exact ⟨_, hD', hDl, rfl, rfl⟩
  · obtain ⟨lam, _, h'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h hl.1
    exact ⟨_, h', Or.inl ⟨hl, hd, rfl⟩⟩
  · obtain ⟨lam, _, h'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h hr.1
    exact ⟨_, h', hr⟩

/-! ## 5. Typed chain steps and the labelled multi-transaction trace -/

/-- One labelled world transition over the compiled `Core.dispatch`. -/
inductive TypedChainStep (w : TypedWorld) : StepKind → AccountDb → AccountDb → Prop where
  | tick {c c' : AccountDb} (hAccts : c'.accts = c.accts) : TypedChainStep w .idle c c'
  | external {c c' : AccountDb} (ext : Pubkey) (hNe : ext ≠ w.progId)
      (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c') :
      TypedChainStep w .idle c c'
  | failed (c : AccountDb) : TypedChainStep w .idle c c
  | live (o : LiveOp) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler) (sPost : SvmState)
      (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
      (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
      TypedChainStep w (.live o) c (commitTx c metas signers sPost)

/-- Every transaction run of `Core.dispatch` is a failed (reverted) run or a run of exactly one
    of the 21 live handlers. -/
theorem typed_of_exec (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers) :
    ∃ k, TypedChainStep w k c
      (executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi) := by
  unfold executeChainTxnWithCpi; dsimp only
  cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) with
  | err e s => exact ⟨.idle, .failed c⟩
  | ok u sPost =>
    cases u
    obtain ⟨op, _, _, _, _, _, _, _, _, hH⟩ := dispatch_ok_exists_op hR
    exact ⟨.live op, .live op c metas signers ix hCpi sPost hB hPol hSign hH⟩

/-- Completeness: every `ProgramAgaveStep` over `Core.dispatch` is a typed step. -/
theorem ProgramAgaveStep.typed {w : TypedWorld} {c c' : AccountDb} {signers : List Pubkey}
    (h : w.Step c c' signers) : ∃ k, TypedChainStep w k c c' := by
  cases h with
  | tick _ hAccts => exact ⟨.idle, .tick hAccts⟩
  | externalTx ext hNe hExt => exact ⟨.idle, .external ext hNe hExt⟩
  | targetTx metas signers ix hB hSign =>
    exact typed_of_exec w hB (defaultCpiHandler_satisfies_cpiPolicyAgave _) (fun k hk => Or.inl (hSign k hk))
  | inboundCpi metas signers ix hB hSign =>
    exact typed_of_exec w hB (defaultCpiHandler_satisfies_cpiPolicyAgave _) hSign
  | matcherTx metas signers ix hCpi hPol _ hB hSign => exact typed_of_exec w hB hPol hSign

/-- A single typed step yields `StepFacts` given the 21 handler obligations. -/
theorem TypedChainStep.facts {w : TypedWorld} (H : WaveHandlers w) {k : StepKind}
    {c c' : AccountDb} (h : TypedChainStep w k c c') (hInv : w.Inv c) : StepFacts w k c c' := by
  cases h with
  | tick hAccts => exact stepFacts_of_accts_eq hAccts hInv
  | external ext hNe hExt => exact stepFacts_of_external hNe hExt hInv
  | failed => exact stepFacts_of_accts_eq rfl hInv
  | live o c metas signers ix hCpi sPost hB hPol hSign hRun =>
    exact H.get o c metas signers ix hCpi sPost hB hInv hPol hSign hRun

/-- One recorded transition of a trace. -/
structure StepRec where
  kind : StepKind
  pre : AccountDb
  post : AccountDb

/-- **`TypedChainTrace`**: finite multi-transaction trace of typed steps, logging each step. -/
inductive TypedChainTrace (w : TypedWorld) : List StepRec → AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : TypedChainTrace w [] c c
  | step {log : List StepRec} {c0 c1 c2 : AccountDb} {k : StepKind}
      (tr : TypedChainTrace w log c0 c1) (h : TypedChainStep w k c1 c2) :
      TypedChainTrace w (log ++ [⟨k, c1, c2⟩]) c0 c2

/-- Raw `ProgramAgaveTrace` over the compiled dispatch is a `TypedChainTrace`. -/
theorem TypedChainTrace.of_programAgaveTrace {w : TypedWorld} {c0 cN : AccountDb}
    (h : ProgramAgaveTrace w.progId Percolator.Core.dispatch w.isOffCurve (fun k => k = w.vaultKey)
      w.allowedSigners w.allowedInboundPdas (fun _ => True) c0 cN) :
    ∃ log, TypedChainTrace w log c0 cN := by
  induction h with
  | refl => exact ⟨[], .refl _⟩
  | step _ hs ih =>
    obtain ⟨log, htr⟩ := ih
    obtain ⟨k, hk⟩ := ProgramAgaveStep.typed hs
    exact ⟨_, htr.step hk⟩

/-- Master induction: invariant, authority freezing, every logged step's `StepFacts`, and the
    cumulative surplus inequality. -/
theorem typedChainTrace_facts {w : TypedWorld} (H : WaveHandlers w) {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.Frozen c0 cN ∧ (∀ r ∈ log, w.Inv r.pre ∧ StepFacts w r.kind r.pre r.post) ∧
    w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 := by
  induction tr with
  | refl => exact ⟨h0, AuthFrozen.refl _ _ _, fun r hr => absurd hr (List.not_mem_nil), Nat.le_refl _⟩
  | step tr h ih =>
    obtain ⟨hI, hF, hL, hS⟩ := ih h0
    obtain ⟨hI', hF', hS', hO'⟩ := h.facts H hI
    refine ⟨hI', hF.trans hF', fun r hr => ?_, by omega⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hL r hr
    · rw [List.mem_singleton] at hr; subst hr; exact ⟨hI, hI', hF', hS', hO'⟩

/-! ## 6. Top-level protocol security theorems -/

theorem TypedWorld.inv_ledger {w : TypedWorld} {c : AccountDb} (h : w.Inv c) :
    w.liabilities c = w.vaultBal c ∧ w.vaultBal c ≤ w.splBal c := by
  obtain ⟨dA, vA, hD, _, _, hBk, hV, _, _, _, _, hBack, _, _⟩ := h
  have hDe : c.acctOrEmpty w.dexKey = dA := acctOrEmpty_of_some hD
  have hVe : c.acctOrEmpty w.vaultKey = vA := acctOrEmpty_of_some hV
  unfold TypedWorld.liabilities TypedWorld.vaultBal TypedWorld.splBal
  rw [hDe, hVe]
  exact ⟨hBk, hBack⟩

/-- **Global invariant + authority immutability across any typed trace.** -/
theorem typedChainTrace_preserves_globalInv {w : TypedWorld} (H : WaveHandlers w)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ TypedChainGlobalInv cN w.dexKey ∧ w.Frozen c0 cN :=
  let h := typedChainTrace_facts H tr h0
  ⟨h.1, h.1.toInv, h.2.1⟩

/-- Same statement directly over the raw Agave trace of the compiled `Core.dispatch`. -/
theorem programAgaveTrace_preserves_globalInv {w : TypedWorld} (H : WaveHandlers w)
    {c0 cN : AccountDb}
    (tr : ProgramAgaveTrace w.progId Percolator.Core.dispatch w.isOffCurve (fun k => k = w.vaultKey)
      w.allowedSigners w.allowedInboundPdas (fun _ => True) c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.Frozen c0 cN :=
  let ⟨_, htr⟩ := TypedChainTrace.of_programAgaveTrace tr
  let h := typedChainTrace_preserves_globalInv H htr h0
  ⟨h.1, h.2.2⟩

/-- **The vault is never insolvent**: `C + I + R + F + B = V ≤ SPL vault balance` at the end
    of every trace, and the SPL surplus `S - V` never shrinks along the trace. -/
theorem typedChainTrace_vault_never_insolvent {w : TypedWorld} (H : WaveHandlers w)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
    w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 :=
  let h := typedChainTrace_facts H tr h0
  ⟨(TypedWorld.inv_ledger h.1).1, (TypedWorld.inv_ledger h.1).2, h.2.2.2⟩

/-- **No unauthorised outflow**: the SPL vault balance decreases in a step only if that step is
    a live run of one of the opcodes `7, 9, 12, 21, 25`. -/
theorem typedChainTrace_no_unauthorized_outflow {w : TypedWorld} (H : WaveHandlers w)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    ∀ r ∈ log, w.splBal r.post < w.splBal r.pre →
      ∃ o : LiveOp, r.kind = .live o ∧
        (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25) := by
  intro r hr hlt
  have hF := ((typedChainTrace_facts H tr h0).2.2.1 r hr).2
  cases hk : r.kind with
  | idle => rw [hk] at hF; exact absurd (hF.2.2.2 rfl) (Nat.not_le.mpr hlt)
  | live o =>
    refine ⟨o, rfl, (LiveOp.isOutflow_iff o).mp ?_⟩
    by_cases ho : o.isOutflow = true
    · exact ho
    · rw [hk] at hF
      exact absurd (hF.2.2.2 (by simpa [StepKind.isOutflow] using ho)) (Nat.not_le.mpr hlt)

/-- Every logged record of a trace is a typed step. -/
theorem typedChainTrace_steps {w : TypedWorld} {log : List StepRec} {c0 cN : AccountDb}
    (tr : TypedChainTrace w log c0 cN) : ∀ r ∈ log, TypedChainStep w r.kind r.pre r.post := by
  induction tr with
  | refl => intro r hr; exact absurd hr List.not_mem_nil
  | step _ h ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih r hr
    · rw [List.mem_singleton] at hr; subst hr; exact h

/-- Per-record lift: a property of single typed steps (valid from an invariant state) holds
    for every record of every trace. -/
theorem typedChainTrace_forall_steps {w : TypedWorld} (H : WaveHandlers w)
    {P : StepKind → AccountDb → AccountDb → Prop}
    (hP : ∀ k c c', w.Inv c → TypedChainStep w k c c' → P k c c')
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    ∀ r ∈ log, P r.kind r.pre r.post := fun r hr =>
  hP _ _ _ ((typedChainTrace_facts H tr h0).2.2.1 r hr).1 (typedChainTrace_steps tr r hr)

/-! ### Closed ledger (`bounty_not_claimable`) -/

/-- SPL inflow / authorised outflow / unauthorised outflow of one recorded step. -/
def TypedWorld.recIn (w : TypedWorld) (r : StepRec) : Nat := w.splBal r.post - w.splBal r.pre
def TypedWorld.recAuth (w : TypedWorld) (r : StepRec) : Nat :=
  if r.kind.isOutflow then w.splBal r.pre - w.splBal r.post else 0
def TypedWorld.recUnauth (w : TypedWorld) (r : StepRec) : Nat :=
  if r.kind.isOutflow then 0 else w.splBal r.pre - w.splBal r.post

/-- The SPL balance telescopes exactly over the log. -/
theorem typedChainTrace_ledger_telescopes {w : TypedWorld} {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) :
    w.splBal cN + (log.map w.recAuth).sum + (log.map w.recUnauth).sum =
      w.splBal c0 + (log.map w.recIn).sum := by
  induction tr with
  | refl => simp
  | step _ _ ih =>
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, TypedWorld.recIn, TypedWorld.recAuth, TypedWorld.recUnauth] at ih ⊢
    split <;> omega

private theorem sum_eq_zero_of_forall {l : List Nat} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- **`bounty_not_claimable` (closed top-level conservation).** Over any typed trace:
    * the global invariant holds and `C + I + R + F + B = V ≤ SPL vault`;
    * the SPL balance telescopes: `S_N + authorisedOut + unauthorisedOut = S_0 + inflow`;
    * `unauthorisedOut = 0`;
    * `authorisedOut + V_N ≤ inflow + V_0` (value that left, plus every remaining liability,
      is covered by inflows and the opening liabilities), so from an empty genesis vault
      (`V_0 = 0`) the outflow plus all outstanding claims never exceed total deposits. -/
theorem typedChainTrace_bounty_not_claimable {w : TypedWorld} (H : WaveHandlers w)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
    w.splBal cN + (log.map w.recAuth).sum + (log.map w.recUnauth).sum =
      w.splBal c0 + (log.map w.recIn).sum ∧
    (log.map w.recUnauth).sum = 0 ∧
    (log.map w.recAuth).sum + w.vaultBal cN ≤ (log.map w.recIn).sum + w.vaultBal c0 ∧
    (w.vaultBal c0 = 0 → (log.map w.recAuth).sum + w.liabilities cN ≤ (log.map w.recIn).sum) := by
  obtain ⟨hI, _, hL, hS⟩ := typedChainTrace_facts H tr h0
  have hTel := typedChainTrace_ledger_telescopes tr
  have hUn : (log.map w.recUnauth).sum = 0 := by
    apply sum_eq_zero_of_forall
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have hf := (hL r hr).2.2.2.2
    unfold TypedWorld.recUnauth
    by_cases ho : r.kind.isOutflow = true
    · simp [ho]
    · have := hf (by simpa using ho)
      simp only [ho, Bool.false_eq_true, ↓reduceIte]; omega
  have hLed := TypedWorld.inv_ledger hI
  refine ⟨hI, hLed.1, hLed.2, hTel, hUn, by omega, fun hz => by omega⟩

/-- Late-depositor floor arithmetic (`T11` Issue-#35 argument, over `LeanSVM.Verify.ProRata`):
    minting `⌊amt · S / (I + F)⌋` shares against combined NAV keeps the fronting cap, cash
    backing, both NAVs, and the `(10⁴ − bps)/10⁴` immediate-cash floor. -/
theorem late_floor_arith (I F S amt bps minted S' I' : Nat)
    (hCap : F * 10_000 ≤ (I + F) * bps) (hS : 0 < S)
    (hm : minted = mulDivNat amt S (I + F)) (hS' : S' = S + minted) (hI' : I' = I + amt) :
    F * 10_000 ≤ (I' + F) * bps ∧ (I' + F) * (10_000 - bps) ≤ I' * 10_000 ∧
    (I + F) * S' ≤ (I' + F) * S ∧ I * S' ≤ I' * S ∧
    (minted * (I + F) * (10_000 - bps)) / (10_000 * S) ≤ (minted * I') / S' := by
  subst hI' hS'
  have hMul : minted * (I + F) ≤ amt * S := by rw [hm]; exact mulDivNat_mul_le amt S (I + F)
  have hMul' : (I + F) * minted ≤ amt * S := by rw [Nat.mul_comm]; exact hMul
  have hCap1 : F * 10_000 ≤ (I + amt + F) * bps :=
    Nat.le_trans hCap (Nat.mul_le_mul_right bps (by omega))
  have hFloor : (I + amt + F) * (10_000 - bps) ≤ (I + amt) * 10_000 := by
    rw [Nat.mul_sub]; omega
  have hComb : (I + F) * (S + minted) ≤ (I + amt + F) * S := by
    have h := share_deposit_nav_monotone amt (I + F) S
    dsimp only at h
    rw [← hm, show I + F + amt = I + amt + F by omega] at h
    exact h
  have hCash : I * (S + minted) ≤ (I + amt) * S := by
    have h1 : I * minted ≤ (I + F) * minted := Nat.mul_le_mul_right minted (by omega)
    have h3 : I * (S + minted) = I * S + I * minted := Nat.mul_add _ _ _
    have h4 : (I + amt) * S = I * S + amt * S := Nat.add_mul _ _ _
    omega
  have hS'Pos : 0 < S + minted := Nat.lt_of_lt_of_le hS (Nat.le_add_right S minted)
  have hMainMul : (10_000 - bps) * (minted * (I + F)) * (S + minted) ≤
      10_000 * (minted * (I + amt)) * S := by
    calc (10_000 - bps) * (minted * (I + F)) * (S + minted)
        = minted * ((I + F) * (S + minted)) * (10_000 - bps) := by ac_rfl
      _ ≤ minted * ((I + amt + F) * S) * (10_000 - bps) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hComb)
      _ = minted * S * ((I + amt + F) * (10_000 - bps)) := by ac_rfl
      _ ≤ minted * S * ((I + amt) * 10_000) := Nat.mul_le_mul_left _ hFloor
      _ = 10_000 * (minted * (I + amt)) * S := by ac_rfl
  have hDiv : (minted * (I + F) * (10_000 - bps)) / (10_000 * S) ≤
      (minted * (I + amt)) / (S + minted) := by
    calc (minted * (I + F) * (10_000 - bps)) / (10_000 * S)
        = (minted * (I + F) * (10_000 - bps) * (S + minted)) / ((10_000 * S) * (S + minted)) :=
          (Nat.mul_div_mul_right _ _ hS'Pos).symm
      _ ≤ (10_000 * (minted * (I + amt)) * S) / ((10_000 * S) * (S + minted)) :=
          Nat.div_le_div_right
            (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hMainMul)
      _ = (minted * (I + amt)) / (S + minted) := by
          rw [show 10_000 * (minted * (I + amt)) * S = (10_000 * S) * (minted * (I + amt)) by ac_rfl]
          exact Nat.mul_div_mul_left _ _ (by omega)
  exact ⟨hCap1, hFloor, hComb, hCash, hDiv⟩

/-! ### Late-depositor insurance floor (`T11` / `ProRata`) wired into the trace

    `Core` Op 8 only credits `Market.insurance`, `Dex.totalInsurance` and `Dex.vaultBalance`;
    LP shares live in the external insurance pool. So the Op 8 obligation is only the
    *cash-side* shape; the share supply `S` of the external pool is universally quantified and
    the fronting cap (an entry guard, which Op 9 may break) is a hypothesis of the floor. -/

/-- Wave 3C obligation shape of Op 8 on every market of the dex: insurance grows by some `amt`
    (zero for markets the tx does not touch); fronting, cap and status are untouched. -/
def InsDepositShape (w : TypedWorld) (c c' : AccountDb) : Prop :=
  ∀ k a a', c.accts k = some a → c'.accts k = some a' → IsMktAcct w.progId a →
    (mktOf a).dex = w.dexKey → IsMktAcct w.progId a' →
    ∃ amt : Nat,
      (mktOf a').insurance.toNat = (mktOf a).insurance.toNat + amt ∧
      (mktOf a').insFronted = (mktOf a).insFronted ∧
      (mktOf a').maxFrontBps = (mktOf a).maxFrontBps

/-- Wave 3C obligation for Op 8 (beyond `HandlerPres`). -/
def HandlerInsDeposit (w : TypedWorld) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    LiveOp.handler .depositInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    InsDepositShape w c (commitTx c metas signers sPost)

/-- The late-depositor cash floor: for any external LP share supply `S > 0` of a guarded pool
    (`F · 10⁴ ≤ (I + F) · bps`), minting `⌊amt · S / (I + F)⌋` shares at the Op 8 deposit keeps the
    cap and cash backing, never dilutes either NAV, and pays a late depositor immediate cash of at
    least the `(10⁴ − bps)/10⁴` fraction of his pro-rata claim. -/
def LateDepositorFloor (w : TypedWorld) (c c' : AccountDb) : Prop :=
  ∀ k a a', c.accts k = some a → c'.accts k = some a' → IsMktAcct w.progId a →
    (mktOf a).dex = w.dexKey → IsMktAcct w.progId a' →
    ∀ S : Nat, 0 < S →
    (mktOf a).insFronted.toNat * 10_000 ≤
      ((mktOf a).insurance.toNat + (mktOf a).insFronted.toNat) * (mktOf a).maxFrontBps.toNat →
    ∀ minted S' : Nat,
      minted = mulDivNat ((mktOf a').insurance.toNat - (mktOf a).insurance.toNat) S
        ((mktOf a).insurance.toNat + (mktOf a).insFronted.toNat) → S' = S + minted →
    let I := (mktOf a).insurance.toNat
    let F := (mktOf a).insFronted.toNat
    let I' := (mktOf a').insurance.toNat
    let bps := (mktOf a).maxFrontBps.toNat
    F * 10_000 ≤ (I' + F) * bps ∧ (I' + F) * (10_000 - bps) ≤ I' * 10_000 ∧
    (I + F) * S' ≤ (I' + F) * S ∧ I * S' ≤ I' * S ∧
    (minted * (I + F) * (10_000 - bps)) / (10_000 * S) ≤ (minted * I') / S'

theorem lateDepositorFloor_of_shape {w : TypedWorld} {c c' : AccountDb}
    (hShape : InsDepositShape w c c') : LateDepositorFloor w c c' := by
  intro k a a' hGet hGet' hL hD hL' S hS hCap minted S' hm hS'
  obtain ⟨amt, hI, _, _⟩ := hShape k a a' hGet hGet' hL hD hL'
  have hSub : (mktOf a').insurance.toNat - (mktOf a).insurance.toNat = amt := by omega
  rw [hSub] at hm
  exact late_floor_arith _ _ S amt _ minted S' _ hCap hS hm hS' hI

/-- **Late-depositor insurance floor along a trace**: every Op 8 step of every typed trace
    satisfies the unconditional cash floor of `T11`. -/
theorem typedChainTrace_late_depositor_ins_floor {w : TypedWorld} (H : WaveHandlers w)
    (hIns : HandlerInsDeposit w) {log : List StepRec} {c0 cN : AccountDb}
    (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    ∀ r ∈ log, r.kind = .live .depositInsurance → LateDepositorFloor w r.pre r.post := by
  have hP : ∀ k c c', w.Inv c → TypedChainStep w k c c' →
      k = .live .depositInsurance → LateDepositorFloor w c c' := by
    intro k c c' hInv hStep hk
    cases hStep with
    | tick _ => cases hk
    | external _ _ _ => cases hk
    | failed => cases hk
    | live o c metas signers ix hCpi sPost hB hPol hSign hRun =>
      cases hk
      exact lateDepositorFloor_of_shape (hIns c metas signers ix hCpi sPost hB hInv hPol hSign hRun)
  intro r hr hk
  exact typedChainTrace_forall_steps H (P := fun k c c' => k = .live .depositInsurance →
    LateDepositorFloor w c c') hP tr h0 r hr hk

/-! ## 7. Non-saturation of the biased `K_side` index under an honest keeper -/

/-- Biased K index of the side a leg is on. -/
def kSideOf (m : Market) (side : UInt8) : Nat :=
  if side == SIDE_LONG then m.kLong.toNat else m.kShort.toNat

/-- No-saturation-loss predicate (typed readers): whenever a leg's entry K sits above the
    market's current K, the PnL product `rawBasis · (entryK − K)` fits `u64 · D_PNL`. -/
def TypedNoSatLoss (w : TypedWorld) (c : AccountDb) : Prop :=
  ∀ k m, c.accts k = some m → IsMktAcct w.progId m → (mktOf m).dex = w.dexKey →
    (mktOf m).status = STATUS_ACTIVE →
    ∀ pk p j, c.accts pk = some p → IsPflAcct w.progId p → (pflOf p).dex = w.dexKey →
      j < MAX_LEGS.toNat → (legOf p j).active ≠ 0 → (legOf p j).market = k →
      (legOf p j).side ≠ SIDE_FLAT → 0 < (legOf p j).rawBasis.toNat →
      kSideOf (mktOf m) (legOf p j).side < (legOf p j).entryK.toNat →
      (legOf p j).rawBasis.toNat * ((legOf p j).entryK.toNat - kSideOf (mktOf m) (legOf p j).side)
        ≤ (UInt64.size - 1) * chainPnlDenom

/-- One biased-K update moves K by at most `delta` and stays in `[0, K_MAX]`. -/
theorem kUpdate64_move_le (k : UInt64) (isPos : Bool) (delta : UInt64)
    (hk : k.toNat ≤ K_MAX.toNat) :
    (kUpdate64 k isPos delta K_MAX).toNat ≤ K_MAX.toNat ∧
    k.toNat ≤ (kUpdate64 k isPos delta K_MAX).toNat + delta.toNat ∧
    (kUpdate64 k isPos delta K_MAX).toNat ≤ k.toNat + delta.toNat := by
  refine ⟨kUpdate64_in_bounds k isPos delta K_MAX hk, ?_⟩
  unfold kUpdate64
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte, kSubClamped64_toNat]; omega
  · simp only [↓reduceIte, kAddClamped64_toNat]; omega

/-- Replay of a list of signed K steps `(isPos, delta)` (the per-slot oracle / funding updates). -/
def kSeq (k0 : UInt64) (steps : List (Bool × UInt64)) : UInt64 :=
  steps.foldl (fun k s => kUpdate64 k s.1 s.2 K_MAX) k0

/-- **Bounded step rate ⇒ bounded drift**: with each step `≤ δ`, `n` steps keep K in
    `[0, K_MAX]` and move it by at most `n · δ` in either direction. -/
theorem kSeq_drift (δ : Nat) :
    ∀ (steps : List (Bool × UInt64)) (k0 : UInt64), k0.toNat ≤ K_MAX.toNat →
      (∀ s ∈ steps, s.2.toNat ≤ δ) →
      (kSeq k0 steps).toNat ≤ K_MAX.toNat ∧
      k0.toNat ≤ (kSeq k0 steps).toNat + steps.length * δ ∧
      (kSeq k0 steps).toNat ≤ k0.toNat + steps.length * δ := by
  intro steps
  induction steps with
  | nil => intro k0 hk _; exact ⟨hk, by simp [kSeq], by simp [kSeq]⟩
  | cons s t ih =>
    intro k0 hk hδ
    have hs := kUpdate64_move_le k0 s.1 s.2 hk
    have hsδ := hδ s (List.mem_cons_self ..)
    have hrec := ih (kUpdate64 k0 s.1 s.2 K_MAX) hs.1 (fun x hx => hδ x (List.mem_cons_of_mem _ hx))
    have hEq : kSeq k0 (s :: t) = kSeq (kUpdate64 k0 s.1 s.2 K_MAX) t := rfl
    rw [hEq, List.length_cons, Nat.add_mul, Nat.one_mul]
    obtain ⟨r1, r2, r3⟩ := hrec
    obtain ⟨_, s2, s3⟩ := hs
    exact ⟨r1, by omega, by omega⟩

/-- Leg-level predicate over the live, non-flat, funded legs of the ACTIVE markets of the dex. -/
def AllLegs (w : TypedWorld) (Q : Market → Leg → Prop) (c : AccountDb) : Prop :=
  ∀ k m, c.accts k = some m → IsMktAcct w.progId m → (mktOf m).dex = w.dexKey →
    (mktOf m).status = STATUS_ACTIVE →
    ∀ pk p j, c.accts pk = some p → IsPflAcct w.progId p → (pflOf p).dex = w.dexKey →
      j < MAX_LEGS.toNat → (legOf p j).active ≠ 0 → (legOf p j).market = k →
      (legOf p j).side ≠ SIDE_FLAT → 0 < (legOf p j).rawBasis.toNat →
      Q (mktOf m) (legOf p j)

/-- Bounded-drift form: `rawBasis ≤ MAX_OI` and entry K at most `B` above the side's K. -/
def TypedKDrift (w : TypedWorld) (B : Nat) : AccountDb → Prop :=
  AllLegs w fun m l => l.rawBasis.toNat ≤ MAX_OI.toNat ∧ l.entryK.toNat - kSideOf m l.side ≤ B

/-- **Honest-keeper rate form**: `rawBasis ≤ MAX_OI`, the leg's entry K is a valid biased index,
    and the market's K on the leg's side is the replay of at most `lag` signed K updates, each
    of size `≤ δ`, from that entry K (i.e. the keeper refreshed within `lag` steps). -/
def TypedKRate (w : TypedWorld) (lag δ : Nat) : AccountDb → Prop :=
  AllLegs w fun m l => l.rawBasis.toNat ≤ MAX_OI.toNat ∧ l.entryK.toNat ≤ K_MAX.toNat ∧
    ∃ steps : List (Bool × UInt64), steps.length ≤ lag ∧ (∀ s ∈ steps, s.2.toNat ≤ δ) ∧
      kSideOf m l.side = (kSeq l.entryK steps).toNat

theorem noSatLoss_arith {rawB diff : Nat} (hRaw : rawB ≤ MAX_OI.toNat)
    (hDiff : diff ≤ MAX_PRICE.toNat * K_SCALE.toNat) : rawB * diff ≤ (UInt64.size - 1) * chainPnlDenom := by
  have hO : MAX_OI.toNat = 10 ^ 13 := by decide
  have hP : MAX_PRICE.toNat = 10 ^ 12 := by decide
  have hK : K_SCALE.toNat = 10 ^ 4 := by decide
  have hD : chainPnlDenom = 10 ^ 10 := by decide
  have h19 : (10 ^ 19 : Nat) ≤ UInt64.size - 1 := by decide
  calc rawB * diff ≤ MAX_OI.toNat * (MAX_PRICE.toNat * K_SCALE.toNat) := Nat.mul_le_mul hRaw hDiff
    _ = 10 ^ 19 * chainPnlDenom := by rw [hO, hP, hK, hD]
    _ ≤ (UInt64.size - 1) * chainPnlDenom := Nat.mul_le_mul_right chainPnlDenom h19

theorem typedKDrift_noSatLoss {w : TypedWorld} {B : Nat} {c : AccountDb}
    (hB : B ≤ MAX_PRICE.toNat * K_SCALE.toNat) (h : TypedKDrift w B c) : TypedNoSatLoss w c :=
  fun k m hm hl hd hst pk p j hp hpl hpd hj hact hmk hside hraw _hlt =>
    let ⟨hR, hD⟩ := h k m hm hl hd hst pk p j hp hpl hpd hj hact hmk hside hraw
    noSatLoss_arith hR (Nat.le_trans hD hB)

/-- **Honest-keeper arithmetic core**: if a leg's entry K was snapshotted at a refresh and K has
    since moved by `≤ lag` per-step updates each `≤ δ` with `lag · δ ≤ MAX_PRICE · K_SCALE`,
    the PnL product cannot saturate. -/
theorem keeper_rate_noSatLoss {entryK : UInt64} {steps : List (Bool × UInt64)} {δ lag rawB : Nat}
    (hE : entryK.toNat ≤ K_MAX.toNat) (hδ : ∀ s ∈ steps, s.2.toNat ≤ δ)
    (hLen : steps.length ≤ lag) (hRate : lag * δ ≤ MAX_PRICE.toNat * K_SCALE.toNat)
    (hRaw : rawB ≤ MAX_OI.toNat) :
    rawB * (entryK.toNat - (kSeq entryK steps).toNat) ≤ (UInt64.size - 1) * chainPnlDenom := by
  obtain ⟨_, hDown, _⟩ := kSeq_drift δ steps entryK hE hδ
  apply noSatLoss_arith hRaw
  have : steps.length * δ ≤ lag * δ := Nat.mul_le_mul_right δ hLen
  omega

/-- The rate form implies the bounded-drift form with budget `lag · δ` (`kSeq_drift`). -/
theorem typedKRate_kDrift {w : TypedWorld} {lag δ : Nat} {c : AccountDb}
    (h : TypedKRate w lag δ c) : TypedKDrift w (lag * δ) c :=
  fun k m hm hl hd hst pk p j hp hpl hpd hj hact hmk hside hraw =>
    let ⟨hR, hE, steps, hLen, hStep, hK⟩ :=
      h k m hm hl hd hst pk p j hp hpl hpd hj hact hmk hside hraw
    let ⟨_, hDown, _⟩ := kSeq_drift δ steps _ hE hStep
    have : steps.length * δ ≤ lag * δ := Nat.mul_le_mul_right δ hLen
    ⟨hR, by rw [hK]; omega⟩

/-- Wave 3 obligation (honest keeper, rate form): a live handler run preserves `TypedKRate`. -/
def HandlerKRate (w : TypedWorld) (lag δ : Nat) (o : LiveOp) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    TypedKRate w lag δ c →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    TypedKRate w lag δ (commitTx c metas signers sPost)

theorem allLegs_of_accts_eq {w : TypedWorld} {Q : Market → Leg → Prop} {c c' : AccountDb}
    (hAccts : c'.accts = c.accts) (h : AllLegs w Q c) : AllLegs w Q c' := by
  unfold AllLegs at h ⊢; rw [hAccts]; exact h

theorem allLegs_of_external {w : TypedWorld} {Q : Market → Leg → Prop} {ext : Pubkey}
    {c c' : AccountDb} (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c')
    (h : AllLegs w Q c) : AllLegs w Q c' := by
  have hmk : MAGIC_MARKET ≠ 0 := by decide
  have hpf : MAGIC_PORTFOLIO ≠ 0 := by decide
  intro k m hm hl hd hst pk p j hp hpl hpd hj hact hmk' hside hraw
  obtain ⟨m1, lamM, h1m, _, rfl⟩ :=
    ext_backtrack hNe hExt hm hl.1 (fun h' => hmk (hl.2.2.symm.trans h'))
  obtain ⟨p1, lamP, h1p, _, rfl⟩ :=
    ext_backtrack hNe hExt hp hpl.1 (fun h' => hpf (hpl.2.2.symm.trans h'))
  exact h k m1 h1m hl hd hst pk p1 j h1p hpl hpd hj hact hmk' hside hraw

/-- **`noSatLoss` discharge along a trace**: from a rate-bounded genesis (`TypedKRate`), the
    keeper obligation on the live handlers and `lag · δ ≤ MAX_PRICE · K_SCALE`, every state
    reachable by a typed trace keeps the rate invariant and cannot saturate the biased-K PnL
    product (`TypedNoSatLoss`) — via `kSeq_drift` (built on `kUpdate64_in_bounds`) and
    `noSatLoss_arith`. Environment steps are proved outright. -/
theorem typedChainTrace_noSatLoss_discharge {w : TypedWorld} (H : WaveHandlers w) {lag δ : Nat}
    (hKeep : ∀ o, HandlerKRate w lag δ o) (hRate : lag * δ ≤ MAX_PRICE.toNat * K_SCALE.toNat)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN)
    (h0 : w.Inv c0) (hK0 : TypedKRate w lag δ c0) :
    TypedKRate w lag δ cN ∧ TypedNoSatLoss w cN := by
  suffices hS : ∀ {log : List StepRec} {c0 cN : AccountDb}, TypedChainTrace w log c0 cN →
      w.Inv c0 → TypedKRate w lag δ c0 → TypedKRate w lag δ cN from
    ⟨hS tr h0 hK0, typedKDrift_noSatLoss hRate (typedKRate_kDrift (hS tr h0 hK0))⟩
  intro log c0 cN tr
  induction tr with
  | refl => intro _ hk; exact hk
  | step tr' h ih =>
    intro hI hk
    have hK1 := ih hI hk
    have hI1 := (typedChainTrace_facts H tr' hI).1
    cases h with
    | tick hAccts => exact allLegs_of_accts_eq hAccts hK1
    | external ext hNe hExt => exact allLegs_of_external hNe hExt hK1
    | failed => exact hK1
    | live o c metas signers ix hCpi sPost hB' hPol hSign hRun =>
      exact hKeep o _ metas signers ix hCpi sPost hB' hI1 hPol hSign hK1 hRun

end Percolator.Verify.TypedChainComposition
