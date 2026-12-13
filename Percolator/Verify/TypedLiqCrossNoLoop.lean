/-
  Issue #137 P2 (Zero-Assumed-Frame Cross-Market No-Loop Theorem):
  Composes `TypedLiqCrossStep.other_market_liq_preserves_target` over an arbitrary finite sequence
  (`0, 1, 2, ...` calls) of compiled `handleLiquidate` transactions on other markets (same or
  different portfolio, victim or mode-1 taker, mode 0 or mode 1, classic SPL or Token-2022) after
  a partial liquidation, proving a retry on the original leg STILL returns an error with zero
  frame assumptions.
-/
import Percolator.Verify.TypedLiqCrossStep
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqPrefix
open Percolator.Verify.TypedLiqPartialRem Percolator.Verify.TypedLiqCrossState
open Percolator.Verify.TypedLiqCrossStep

namespace Percolator.Verify.TypedLiqCrossNoLoop

/-- A single compiled `handleLiquidate` transaction on another market `(key ≠ mktKey, mid ≠ targetMid)`. -/
structure OtherMktLiqStep (pid mktKey : Pubkey) (targetMid : UInt64) (c c' : Chain) : Type where
  metas   : List TxAccMeta
  sg      : List Pubkey
  ix      : ByteArray
  hCpi    : VerifyCpiHandler
  sPost   : SvmState
  hB      : AgaveTxBounds c metas sg ix
  hPol    : CpiPolicyAgave pid hCpi
  hRun    : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost
  hOther  : ∀ (h1 : 1 < metas.length), (metas[1]'h1).key ≠ mktKey ∧
    (mktOf (c.acctOrEmpty (metas[1]'h1).key)).marketId ≠ targetMid
  hCommit : c' = commitTx c metas sg sPost

/-- Arbitrary finite sequence (`0, 1, 2, ...` calls) of compiled `handleLiquidate` transactions
    on other markets. -/
inductive OtherMktLiqSeq (pid mktKey : Pubkey) (targetMid : UInt64) : Chain → Chain → Type where
  | nil (c : Chain) : OtherMktLiqSeq pid mktKey targetMid c c
  | cons {c0 c1 c2 : Chain} :
      OtherMktLiqStep pid mktKey targetMid c0 c1 →
      OtherMktLiqSeq pid mktKey targetMid c1 c2 →
      OtherMktLiqSeq pid mktKey targetMid c0 c2

theorem otherMktLiqSeq_preserves_target {pid mktKey pflKey : Pubkey} {tIdx : Nat} {M0 : Market}
    {L0 : Leg} {c0 c2 : Chain} (hNeSpl : pid ≠ splTokenProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (seq : OtherMktLiqSeq pid mktKey M0.marketId c0 c2)
    (hT : TargetLegState pid mktKey pflKey tIdx M0 L0 c0) :
    TargetLegState pid mktKey pflKey tIdx M0 L0 c2 := by
  induction seq with
  | nil _ => exact hT
  | cons st _ ih =>
    exact ih (st.hCommit ▸ other_market_liq_preserves_target st.hB st.hPol hNeSpl hNe22 st.hRun
      st.hOther hT)

/-- **Issue #137 P2 (Zero-Assumed-Frame Cross-Market No-Loop Theorem):**
    After any successful compiled partial `handleLiquidate` (`rawClose < rawB`) on leg `slotIdx`,
    followed by ANY finite sequence of compiled `handleLiquidate` transactions on other markets
    (same or different portfolio, victim or mode-1 taker, mode 0 or mode 1, SPL or Token-2022),
    any retry of `handleLiquidate` on `(b.key 1, b.key 2)` MUST return an error. -/
theorem handleLiquidate_partial_after_other_markets_errors {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hNeSpl : pid ≠ splTokenProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost) :
    ∃ (b : TxSlotBundle c metas sg ix pid 7) (slice : LeanSVM.ByteSlice) (mode side : UInt8)
      (reqQty rawB slotIdx curSlot mid shortfall : UInt64) (sIn sSettle : SvmState),
      LiqCallBound hCpi b slice mode side reqQty rawB slotIdx curSlot mid shortfall sIn sSettle ∧
      slotIdx.toNat < 8 ∧
      let rc := liqRawClose shortfall (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
          (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm reqQty rawB
      (rc.toNat < rawB.toNat →
        let c1 := commitTx c metas sg sPost
        ∀ {c2 : Chain},
          OtherMktLiqSeq pid (b.key 1) (mktOf (c1.acctOrEmpty (b.key 1))).marketId c1 c2 →
        ∀ {metas2 : List TxAccMeta} {sg2 : List Pubkey} {ix2 : ByteArray} {pid2 : Pubkey}
          {hCpi2 : VerifyCpiHandler},
          AgaveTxBounds c2 metas2 sg2 ix2 →
          (∀ (h1 : 1 < metas2.length) (h2 : 2 < metas2.length),
            (metas2[1]'h1).key = b.key 1 ∧ (metas2[2]'h2).key = b.key 2) →
          ∃ (code : UInt64) (st : SvmState),
            handleLiquidate ACC_MEM_LO
              (serializeTxWithCpi c2 metas2 sg2 ix2 pid2 hCpi2) = .err code st) := by
  obtain ⟨b, slice, mode, side, reqQty, rawB, slotIdx, curSlot, mid, shortfall, sIn, sSettle,
      hBind, hi, hPart⟩ := handleLiquidate_partial_post_healthy hB hPol hNe22 hRun
  have hLen := b.hLen
  obtain ⟨hIsM1, hIsP2⟩ := handleLiquidate_commit_isMkt_isPfl hB hPol hNeSpl hNe22 hRun
    (by omega) (by omega)
  refine ⟨b, slice, mode, side, reqQty, rawB, slotIdx, curSlot, mid, shortfall, sIn, sSettle,
    hBind, hi, fun hPartial {c2} seq {_ _ _ _ _} hB2 hKeys2 => ?_⟩
  obtain ⟨_, _, post⟩ := hPart hPartial
  have hRawPos : 0 < (legOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2))
      slotIdx.toNat).rawBasis.toNat := by
    rw [post.legEq, post.legRaw, MathAuto.toNat_sub_eq (Nat.le_of_lt post.partialLt)]
    omega
  have hT1 : TargetLegState pid (b.key 1) (b.key 2) slotIdx.toNat
      (mktOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 1)))
      (legOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)) slotIdx.toNat)
      (commitTx c metas sg sPost) :=
    ⟨post.hi, hIsM1, hIsP2, rfl, rfl,
      fun j hj => by
        rw [post.mktEq]
        exact post.firstLeg j hj,
      by
        rw [post.legEq, post.mktEq]
        exact post.legActive,
      by
        rw [post.legEq, post.legSide]
        exact post.openSide,
      hRawPos,
      by
        rw [post.legEq, post.legEntryK, post.legSide, post.mktEq],
      by
        rw [post.legEq, post.mktEq, ← post.mmSynced]
        exact post.firewallGe⟩
  exact targetLegState_errors_retry (otherMktLiqSeq_preserves_target hNeSpl hNe22 seq hT1) hB2 hKeys2

end Percolator.Verify.TypedLiqCrossNoLoop

#print axioms Percolator.Verify.TypedLiqCrossNoLoop.otherMktLiqSeq_preserves_target
#print axioms Percolator.Verify.TypedLiqCrossNoLoop.handleLiquidate_partial_after_other_markets_errors
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqCrossNoLoop."
