/-
  Issue #137 P2 (cross-market target leg state & commit-preservation helpers):
  Defines `TargetLegState` for a settled, firewall-healthy target leg at `(mktKey, pflKey, tIdx)`,
  proves that any `TargetLegState` forces any compiled `handleLiquidate` retry on `(mktKey, pflKey)`
  to error, and provides reusable size-distinctness and `commitTx` tail-preservation lemmas.
-/
import Percolator.Verify.TypedLiqNoLoop
import Percolator.Verify.TypedLiqCommitFrame
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedLiqPartialBase
open Percolator.Verify.TypedLiqFeeCpi Percolator.Verify.TypedLiqPrefix
open Percolator.Verify.TypedLiqNoLoop Percolator.Verify.TypedLiqCommitFrame

namespace Percolator.Verify.TypedLiqCrossState

/-- Chain-level state of a settled, firewall-healthy target leg at `(mktKey, pflKey, tIdx)`. -/
structure TargetLegState (pid mktKey pflKey : Pubkey) (tIdx : Nat) (M0 : Market) (L0 : Leg)
    (c : Chain) : Prop where
  ht8      : tIdx < 8
  mktEx    : ∃ aM, c.accts mktKey = some aM ∧ IsMktAcct pid aM
  pflEx    : ∃ aP, c.accts pflKey = some aP ∧ IsPflAcct pid aP
  mktEq    : mktOf (c.acctOrEmpty mktKey) = M0
  legEq    : legOf (c.acctOrEmpty pflKey) tIdx = L0
  firstLeg : ∀ j : Nat, j < tIdx →
    (legOf (c.acctOrEmpty pflKey) j).active = 0 ∨
    (legOf (c.acctOrEmpty pflKey) j).marketId ≠ M0.marketId
  active   : L0.active ≠ 0 ∧ L0.marketId = M0.marketId
  openSide : L0.side ≠ SIDE_FLAT
  rawPos   : 0 < L0.rawBasis.toNat
  settled  : L0.entryK = sideK L0.side M0
  firewall : newMarginNat L0 M0 M0.mmBps ≤ L0.lockedMm.toNat + L0.posPnl.toNat

/-- Any `TargetLegState` forces any compiled `handleLiquidate` targeting `(mktKey, pflKey)` to err. -/
theorem targetLegState_errors_retry {pid mktKey pflKey : Pubkey} {tIdx : Nat} {M0 : Market}
    {L0 : Leg} {c : Chain} (hT : TargetLegState pid mktKey pflKey tIdx M0 L0 c)
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid2 : Pubkey}
    {hCpi2 : VerifyCpiHandler} (hB2 : AgaveTxBounds c metas sg ix)
    (hKeys2 : ∀ (h1 : 1 < metas.length) (h2 : 2 < metas.length),
      (metas[1]'h1).key = mktKey ∧ (metas[2]'h2).key = pflKey) :
    ∃ (code : UInt64) (st : SvmState),
      handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid2 hCpi2) = .err code st := by
  refine handleLiquidate_errors_of_settled_healthy hB2 hT.ht8 hKeys2 ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hT.legEq, hT.mktEq]
    exact hT.active
  · rw [hT.mktEq]
    exact hT.firstLeg
  · rw [hT.legEq]
    exact hT.openSide
  · rw [hT.legEq]
    exact hT.rawPos
  · rw [hT.legEq, hT.mktEq]
    exact hT.settled
  · rw [hT.legEq, hT.mktEq]
    exact Nat.le_trans hT.firewall (by omega)

theorem key_ne_of_size_ne {c : Chain} {k1 k2 : Pubkey} {a1 a2 : ChainAcct} {n1 n2 : Nat}
    (h1 : c.accts k1 = some a1) (h2 : c.accts k2 = some a2)
    (hs1 : a1.data.size = n1) (hs2 : a2.data.size = n2) (hne : n1 ≠ n2) : k1 ≠ k2 := fun hEq => by
  rw [hEq, h2] at h1
  have hSz := congrArg (fun x => x.data.size) (Option.some.inj h1)
  rw [hs1, hs2] at hSz
  exact hne hSz.symm

theorem preserve_mkt_of_commit {c c' : Chain} {pid mktKey : Pubkey} {aM aM' : ChainAcct}
    {M0 : Market} (hOld : c.accts mktKey = some aM) (hIs : IsMktAcct pid aM)
    (hEq : mktOf (c.acctOrEmpty mktKey) = M0) (hNew : c'.accts mktKey = some aM')
    (hOwn : aM'.owner = aM.owner) (hData : aM'.data = aM.data) :
    (∃ a, c'.accts mktKey = some a ∧ IsMktAcct pid a) ∧ mktOf (c'.acctOrEmpty mktKey) = M0 := by
  have hIs' : IsMktAcct pid aM' := ⟨hOwn.trans hIs.1, hData ▸ hIs.2.1, by
    change (Market.readBytes aM'.data).magic = _
    rw [hData]
    exact hIs.2.2⟩
  refine ⟨⟨aM', hNew, hIs'⟩, ?_⟩
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup hNew]
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup hOld] at hEq
  change Market.readBytes aM'.data = M0
  rw [hData]
  exact hEq

theorem preserve_pfl_of_commit {c c' : Chain} {pid pflKey : Pubkey} {aP aP' : ChainAcct}
    (hOld : c.accts pflKey = some aP) (hIs : IsPflAcct pid aP)
    (hNew : c'.accts pflKey = some aP') (hOwn : aP'.owner = aP.owner) (hData : aP'.data = aP.data) :
    (∃ a, c'.accts pflKey = some a ∧ IsPflAcct pid a) ∧
    (∀ j : Nat, legOf (c'.acctOrEmpty pflKey) j = legOf (c.acctOrEmpty pflKey) j) := by
  have hIs' : IsPflAcct pid aP' := ⟨hOwn.trans hIs.1, hData ▸ hIs.2.1, by
    change (PortfolioHeader.readBytes aP'.data).magic = _
    rw [hData]
    exact hIs.2.2⟩
  refine ⟨⟨aP', hNew, hIs'⟩, fun j => ?_⟩
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup hNew, AgaveAuto.acctOrEmpty_eq_of_lookup hOld]
  unfold legOf
  rw [hData]

/-- Shared mode-0 / mode-1 `commitTx` tail preservation for `IsMktAcct`, `IsPflAcct`, and any
    other-market `TargetLegState`. -/
theorem tail_preserves_target {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas sg ix pid 7) (accounts : DMPCtx c metas sg ix pid)
    (hnd : ∀ i, b.nonDup i = true) (hNeSpl : pid ≠ splTokenProgId)
    {slotIdx mid freeCap legLock liqFee : UInt64} {sFeeIn sFee sPost : SvmState} {ex : List Nat}
    (feeOut : LiqFeeOut b hCpi slotIdx freeCap legLock liqFee sFeeIn sFee)
    (tailFoot : MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ ex)))
    (hAllMem : MemStackOr (b.sPreCpi hCpi) sPost
      (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots [5, 3] x) ∨
        x.toNat < ACC_MEM_LO.toNat))
    (hMidPre : mid = (mktOf (b.acct 1)).marketId)
    (hLPre : ∀ j : Nat, j < 8 →
      Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = legOf (b.acct 2) j)
    (hSlotMidPre : (Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) slotIdx)).marketId = mid)
    (hFeeOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
      Leg.read sFee (legPtrAt (b.dataPtr 2) j) =
        Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) j))
    (hFeeMid : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).marketId = mid)
    (hMagM : (Market.read sPost (b.dataPtr 1)).magic = MAGIC_MARKET)
    (hMagP : (PortfolioHeader.read sPost (b.dataPtr 2)).magic = MAGIC_PORTFOLIO)
    (hOthPost : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
      Leg.read sPost (legPtrAt (b.dataPtr 2) j) = Leg.read sFee (legPtrAt (b.dataPtr 2) j))
    (hSelfPost : (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).active = 0 ∨
      (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).marketId =
        (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).marketId)
    (hExMkt : ∀ {mktKey : Pubkey} {aM : ChainAcct}, c.accts mktKey = some aM → IsMktAcct pid aM →
      ∀ i (hi' : i < metas.length), i ∈ ex → (metas[i]'hi').key ≠ mktKey)
    (hExPfl : ∀ {mktKey pflKey : Pubkey} {tIdx : Nat} {M0 : Market} {L0 : Leg},
      mid ≠ M0.marketId → TargetLegState pid mktKey pflKey tIdx M0 L0 c → pflKey ≠ b.key 2 →
      (∃ i, ∃ hi' : i < metas.length, i ∈ ex ∧ (metas[i]'hi').key = pflKey) →
      (∃ aP', (commitTx c metas sg sPost).accts pflKey = some aP' ∧ IsPflAcct pid aP') ∧
      legOf ((commitTx c metas sg sPost).acctOrEmpty pflKey) tIdx = L0 ∧
      (∀ j : Nat, j < tIdx → (legOf ((commitTx c metas sg sPost).acctOrEmpty pflKey) j).active = 0 ∨
        (legOf ((commitTx c metas sg sPost).acctOrEmpty pflKey) j).marketId ≠ M0.marketId)) :
    (∀ (h1 : 1 < metas.length) (h2 : 2 < metas.length),
      (∃ aM', (commitTx c metas sg sPost).accts (metas[1]'h1).key = some aM' ∧ IsMktAcct pid aM') ∧
      (∃ aP', (commitTx c metas sg sPost).accts (metas[2]'h2).key = some aP' ∧ IsPflAcct pid aP')) ∧
    (∀ {mktKey pflKey : Pubkey} {tIdx : Nat} {M0 : Market} {L0 : Leg},
      (∀ (h1 : 1 < metas.length), (metas[1]'h1).key ≠ mktKey ∧
        (mktOf (c.acctOrEmpty (metas[1]'h1).key)).marketId ≠ M0.marketId) →
      TargetLegState pid mktKey pflKey tIdx M0 L0 c →
      TargetLegState pid mktKey pflKey tIdx M0 L0 (commitTx c metas sg sPost)) := by
  obtain ⟨hIsM1, hIsP2⟩ := commit_readback_isMkt_isPfl b accounts hnd hAllMem hMagM hMagP
  obtain ⟨_, _, hLegRd⟩ := commit_readback_mkt_pfl b accounts hnd hAllMem
  have hLen := b.hLen
  refine ⟨fun _ _ => ⟨hIsM1, hIsP2⟩, fun {mktKey pflKey tIdx M0 L0} hOther hT => ?_⟩
  obtain ⟨hKeyNe, hMidNe0⟩ := hOther (by omega)
  have hMidNe : mid ≠ M0.marketId := hMidPre ▸ hMidNe0
  obtain ⟨aM, hOldM, hIsM⟩ := hT.mktEx
  obtain ⟨aP, hOldP, hIsP⟩ := hT.pflEx
  have hCleanM : ∀ i (hi' : i < metas.length), i ∈ [0, 1, 2] ++ ex → (metas[i]'hi').key ≠ mktKey := by
    intro i hi' hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (rfl | rfl | rfl) | hInEx
    · exact key_ne_of_size_ne accounts.hD hOldM accounts.szD hIsM.2.1 (by decide)
    · exact hKeyNe
    · exact key_ne_of_size_ne accounts.hP hOldM accounts.szP hIsM.2.1 (by decide)
    · exact hExMkt hOldM hIsM i hi' hInEx
  obtain ⟨aM', hNewM, hOwnM, hDataM, _⟩ :=
    commit_preserves_prog_acct b hNeSpl feeOut tailFoot hAllMem hOldM hIsM.1 hCleanM
  obtain ⟨hMktEx', hMktEq'⟩ := preserve_mkt_of_commit hOldM hIsM hT.mktEq hNewM hOwnM hDataM
  by_cases hP2 : pflKey = b.key 2
  · subst hP2
    have htu : (UInt64.ofNat tIdx).toNat < 8 := Specs.ofNat_lt8 hT.ht8
    have hNeSlot : UInt64.ofNat tIdx ≠ slotIdx := fun hEq => by
      have h1 : (Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) (UInt64.ofNat tIdx))).marketId = mid :=
        hEq ▸ hSlotMidPre
      rw [congrArg Leg.marketId (hLPre tIdx hT.ht8)] at h1
      change (legOf (c.acctOrEmpty (b.key 2)) tIdx).marketId = mid at h1
      rw [hT.legEq, hT.active.2] at h1
      exact hMidNe h1.symm
    refine ⟨hT.ht8, hMktEx', hIsP2, hMktEq', ?_, fun j hj => ?_, hT.active, hT.openSide,
      hT.rawPos, hT.settled, hT.firewall⟩
    · rw [hLegRd tIdx hT.ht8, hOthPost _ htu hNeSlot, hFeeOth _ htu hNeSlot, hLPre tIdx hT.ht8]
      exact hT.legEq
    · have hj8 : j < 8 := Nat.lt_trans hj hT.ht8
      have hju : (UInt64.ofNat j).toNat < 8 := Specs.ofNat_lt8 hj8
      rw [hLegRd j hj8]
      by_cases hjs : UInt64.ofNat j = slotIdx
      · rw [hjs]
        exact hSelfPost.imp_right fun h => by
          rw [h, hFeeMid]
          exact hMidNe
      · rw [hOthPost _ hju hjs, hFeeOth _ hju hjs, hLPre j hj8]
        exact hT.firstLeg j hj
  · by_cases hHitEx : ∃ i, ∃ hi' : i < metas.length, i ∈ ex ∧ (metas[i]'hi').key = pflKey
    · obtain ⟨hPflEx', hLeg', hFirst'⟩ := hExPfl hMidNe hT hP2 hHitEx
      exact ⟨hT.ht8, hMktEx', hPflEx', hMktEq', hLeg', hFirst', hT.active, hT.openSide,
        hT.rawPos, hT.settled, hT.firewall⟩
    · have hCleanP : ∀ i (hi' : i < metas.length), i ∈ [0, 1, 2] ++ ex → (metas[i]'hi').key ≠ pflKey := by
        intro i hi' hm
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (rfl | rfl | rfl) | hInEx
        · exact key_ne_of_size_ne accounts.hD hOldP accounts.szD hIsP.2.1 (by decide)
        · exact key_ne_of_size_ne accounts.hM hOldP accounts.szM hIsP.2.1 (by decide)
        · exact fun h => hP2 h.symm
        · exact fun h => hHitEx ⟨i, hi', hInEx, h⟩
      obtain ⟨aP', hNewP, hOwnP, hDataP, _⟩ :=
        commit_preserves_prog_acct b hNeSpl feeOut tailFoot hAllMem hOldP hIsP.1 hCleanP
      obtain ⟨hPflEx', hLegEqSame⟩ := preserve_pfl_of_commit hOldP hIsP hNewP hOwnP hDataP
      exact ⟨hT.ht8, hMktEx', hPflEx', hMktEq', (hLegEqSame tIdx).trans hT.legEq,
        fun j hj => (hLegEqSame j).symm ▸ hT.firstLeg j hj, hT.active, hT.openSide,
        hT.rawPos, hT.settled, hT.firewall⟩

end Percolator.Verify.TypedLiqCrossState

#print axioms Percolator.Verify.TypedLiqCrossState.targetLegState_errors_retry
#print axioms Percolator.Verify.TypedLiqCrossState.tail_preserves_target
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqCrossState."
