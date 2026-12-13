import Percolator.Verify.TypedAdlNettedCore

/-!
General offer writes, quote leg validation, and `k ≥ 1` (`1 ≤ k ≤ 8`) multi-offer settlement loop
for Op 23 (`TradeWithMatcher`). Handles BOTH modes (`mode = 1` and `mode = 4`), BOTH taker
directions (taker-buys closing short AND taker-sells closing long), and ANY `limitPrice`
(including nonzero `limitPrice` setting `allowWideClose = 1`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedMatcherBatchLoop

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto Percolator Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedReduceOnlyOffMark
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedWindDownAndLiveness

/-- True iff the taker is economically buying (closing Short in mode 1/4, or opening Long). -/
def offerTakerBuys (mode takerIsLong : UInt8) : Bool :=
  (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)

/-- Long-holding portfolio passed to `tradeCore` (or `fSeller` in `tradeNettedCore`). -/
def offerLongPfl (taker lp : Ptr) (mode takerIsLong : UInt8) : Ptr :=
  if offerTakerBuys mode takerIsLong then lp else taker

/-- Short-holding portfolio passed to `tradeCore` (or `fBuyer` in `tradeNettedCore`). -/
def offerShortPfl (taker lp : Ptr) (mode takerIsLong : UInt8) : Ptr :=
  if offerTakerBuys mode takerIsLong then taker else lp

/-- Exact limit-price satisfaction condition checked by `validateMatcherLeg`. -/
def offerLimitOk (px limitPrice : UInt64) (mode takerIsLong : UInt8) : Prop :=
  limitPrice ≠ 0 →
    if offerTakerBuys mode takerIsLong then px ≤ limitPrice else limitPrice ≤ px

/-- Unified core trade dispatch for modes 1 and 4 in both taker directions. -/
def dispatchOfferCore (d m taker lp args : Ptr) (mode takerIsLong : UInt8) : SolanaM Unit :=
  if mode == 4 then
    tradeNettedCore d m (offerShortPfl taker lp mode takerIsLong)
      (offerLongPfl taker lp mode takerIsLong) args
  else
    tradeCore d m (offerLongPfl taker lp mode takerIsLong)
      (offerShortPfl taker lp mode takerIsLong) args

/-- On both reducing modes (`mode = 1` and `mode = 4`) and both taker directions, the
    `settleMatcherOffersLoop` core branch coincides with `dispatchOfferCore`. -/
theorem dispatchOfferCore_eq_branch (d m taker lp args : Ptr) (mode takerIsLong : UInt8)
    (hMode : mode = 1 ∨ mode = 4) :
    (let fL := if takerIsLong != 0 then taker else lp
     let fS := if takerIsLong != 0 then lp else taker
     if mode == 4 then tradeNettedCore d m fL fS args else tradeCore d m fL fS args) =
    dispatchOfferCore d m taker lp args mode takerIsLong := by
  rcases hMode with rfl | rfl
  all_goals by_cases hSide : takerIsLong = 0
  all_goals simp [dispatchOfferCore, offerLongPfl, offerShortPfl, offerTakerBuys, hSide]

private theorem readU8_writeU64_lowByte (s : SvmState) (p : Ptr) (m : UInt8) :
    (s.writeU64 p m.toUInt64).readU8 p = m := by
  have hNe (k : UInt64) (h0 : 0 < k.toNat) (h7 : k.toNat < 8) : (p == p + k) = false :=
    beq_eq_false_iff_ne.mpr fun e => by
      have h2 := congrArg UInt64.toNat e
      rw [UInt64.toNat_add] at h2
      have := p.toNat_lt
      omega
  have hEq (a b : UInt64) : p + a + b = p + (a + b) := UInt64.add_assoc p a b
  change (s.writeU64 p m.toUInt64).mem p = m
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [hEq, show (2 : UInt64) + 1 = 3 from rfl, show (4 : UInt64) + 1 = 5 from rfl,
    show (4 : UInt64) + 2 = 6 from rfl, show (6 : UInt64) + 1 = 7 from rfl,
    hNe 1 (by decide) (by decide), hNe 2 (by decide) (by decide), hNe 3 (by decide) (by decide),
    hNe 4 (by decide) (by decide), hNe 5 (by decide) (by decide), hNe 6 (by decide) (by decide),
    hNe 7 (by decide) (by decide), Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact UInt8.toNat_inj.mp (by
    rw [UInt16.toNat_toUInt8, UInt32.toNat_toUInt16, UInt64.toNat_toUInt32, UInt8.toNat_toUInt64,
      Nat.mod_eq_of_lt (Nat.lt_trans m.toNat_lt (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans m.toNat_lt (by decide)),
      Nat.mod_eq_of_lt m.toNat_lt])

/-- General `matcherOfferWrite` facts for ANY `o.mode` and ANY `o.limitPrice`. -/
theorem matcherOfferWrite_facts_general {o : MatcherOffer} {px fq : UInt64} {s t : SvmState}
    {bound : Nat} (fits : o.argsBuf.toNat + 40 ≤ bound) (hi : bound ≤ STACK_MEM_HI.toNat)
    (run : matcherOfferWrite o px fq s = .ok () t) :
    MemBelowBoundOr bound s t (fun _ => False) ∧
    t.stackSp = s.stackSp ∧ t.slot = s.slot ∧
    t.readU64 (o.argsBuf + TradeArgs.mktKeyOff) = AccountView.keyPtr o.mkt ∧
    t.readU8 (o.argsBuf + TradeArgs.modeOff) = o.mode ∧
    t.readU8 (o.argsBuf + TradeArgs.allowWideCloseOff) = (if o.limitPrice != 0 then 1 else 0) ∧
    t.readU64 (o.argsBuf + TradeArgs.qtyOff) = fq ∧
    t.readU64 (o.argsBuf + TradeArgs.execPriceOff) = px ∧
    t.readU64 (o.argsBuf + TradeArgs.freshCtxOff) = s.readU64 (o.argsBuf + TradeArgs.freshCtxOff) := by
  have nw : o.argsBuf.toNat + 40 ≤ 2 ^ 64 := Nat.le_trans (Nat.le_trans fits hi) (by decide)
  have hOk64 (c : UInt64) (hc : c.toNat + 8 ≤ 40) : o.argsBuf.toNat + c.toNat + 8 ≤ 2 ^ 64 := by omega
  have hOk8 (c : UInt64) (hc : c.toNat + 1 ≤ 40) : o.argsBuf.toNat + c.toNat + 1 ≤ 2 ^ 64 := by omega
  unfold matcherOfferWrite at run
  svm_symexec run
  subst_vars
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((below_writeU64_at (c := 0) (by decide) fits nw).trans_same
      (below_writeU64_at (c := 8) (by decide) fits nw)).trans_same
      (below_writeU8_at (c := 9) (by decide) fits nw)).trans_same
      (below_writeU64_at (c := 16) (by decide) fits nw)).trans_same
      (below_writeU64_at (c := 24) (by decide) fits nw)
  · simp only [TradeArgs.mktKeyOff]
    rw [readU64_writeU64_field_disj _ o.argsBuf 0 24 px (by decide) (hOk64 0 (by decide)) (hOk64 24 (by decide)),
      readU64_writeU64_field_disj _ o.argsBuf 0 16 fq (by decide) (hOk64 0 (by decide)) (hOk64 16 (by decide)),
      readU64_writeU8_field_disj _ o.argsBuf 0 9 _ (by decide) (hOk64 0 (by decide)) (hOk8 9 (by decide)),
      readU64_writeU64_field_disj _ o.argsBuf 0 8 o.mode.toUInt64 (by decide)
        (hOk64 0 (by decide)) (hOk64 8 (by decide))]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [TradeArgs.modeOff]
    rw [readU8_writeU64_field_disj _ o.argsBuf 8 24 px (by decide) (hOk8 8 (by decide)) (hOk64 24 (by decide)),
      readU8_writeU64_field_disj _ o.argsBuf 8 16 fq (by decide) (hOk8 8 (by decide)) (hOk64 16 (by decide))]
    have hNe89 : o.argsBuf + 8 ≠ o.argsBuf + 9 := fun e => by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h9 : (9 : UInt64).toNat = 9 := rfl
      have h1 := congrArg UInt64.toNat e
      rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at h1
      omega
    exact (mem_writeU8_ne _ (o.argsBuf + 9) (o.argsBuf + 8) _ hNe89).trans
      (readU8_writeU64_lowByte _ (o.argsBuf + 8) o.mode)
  · simp only [TradeArgs.allowWideCloseOff]
    rw [readU8_writeU64_field_disj _ o.argsBuf 9 24 px (by decide) (hOk8 9 (by decide)) (hOk64 24 (by decide)),
      readU8_writeU64_field_disj _ o.argsBuf 9 16 fq (by decide) (hOk8 9 (by decide)) (hOk64 16 (by decide))]
    exact mem_writeU8_same _ _ _
  · simp only [TradeArgs.qtyOff]
    rw [readU64_writeU64_field_disj _ o.argsBuf 16 24 px (by decide)
      (hOk64 16 (by decide)) (hOk64 24 (by decide))]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [TradeArgs.execPriceOff]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [TradeArgs.freshCtxOff]
    rw [readU64_writeU64_field_disj _ o.argsBuf 32 24 px (by decide) (hOk64 32 (by decide)) (hOk64 24 (by decide)),
      readU64_writeU64_field_disj _ o.argsBuf 32 16 fq (by decide) (hOk64 32 (by decide)) (hOk64 16 (by decide)),
      readU64_writeU8_field_disj _ o.argsBuf 32 9 _ (by decide) (hOk64 32 (by decide)) (hOk8 9 (by decide)),
      readU64_writeU64_field_disj _ o.argsBuf 32 8 o.mode.toUInt64 (by decide)
        (hOk64 32 (by decide)) (hOk64 8 (by decide)),
      readU64_writeU64_field_disj _ o.argsBuf 32 0 (AccountView.keyPtr o.mkt) (by decide)
        (hOk64 32 (by decide)) (hOk64 0 (by decide))]

/-- General `validateMatcherLeg` admission for ANY quote slot `i`, ANY `maxQty`, ANY `limitPrice`,
    ANY `mode`, and ANY `takerIsLong`. -/
theorem validateMatcherLeg_general {mcData maxQty limitPrice : UInt64} {mode takerIsLong : UInt8}
    {i : UInt64} {s : SvmState}
    (hPx : 0 < (s.readU64 (mcData + 16 + i * 16)).toNat ∧
      (s.readU64 (mcData + 16 + i * 16)).toNat ≤ MAX_PRICE.toNat)
    (hFq : 0 < (s.readU64 (mcData + 16 + i * 16 + 8)).toNat ∧
      (s.readU64 (mcData + 16 + i * 16 + 8)).toNat ≤ maxQty.toNat)
    (hLim : offerLimitOk (s.readU64 (mcData + 16 + i * 16)) limitPrice mode takerIsLong) :
    validateMatcherLeg (mcData + 16 + i * 16) maxQty limitPrice
      (if offerTakerBuys mode takerIsLong then 1 else 0) s =
      .ok (s.readU64 (mcData + 16 + i * 16), s.readU64 (mcData + 16 + i * 16 + 8)) s := by
  have hPtr : mcData + 16 + i * 16 = (mcData + i * 16) + OracleAmmMatcher.AmmOff.quotesBase := by
    change mcData + 16 + i * 16 = (mcData + i * 16) + 16
    rw [UInt64.add_assoc, UInt64.add_comm 16 (i * 16), ← UInt64.add_assoc]
  rw [hPtr] at hPx hFq hLim ⊢
  have hBase := validateMatcherLeg_of_oracleAmm (d := mcData + i * 16) (t := s) (maxQty := maxQty)
    (limitPrice := limitPrice) (takerIsBuying := if offerTakerBuys mode takerIsLong then 1 else 0)
    hPx (by simpa only [UInt64.add_assoc] using hFq) (fun hNe => by
      have hOk := hLim hNe
      cases hBuy : offerTakerBuys mode takerIsLong
      · simp only [hBuy, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        exact ⟨fun h => absurd rfl h, fun _ => hOk⟩
      · simp only [hBuy, ↓reduceIte] at hOk ⊢
        exact ⟨fun _ => hOk, fun h => absurd h (by decide)⟩)
  simpa only [UInt64.add_assoc] using hBase

/-- Base case of `settleMatcherOffersLoop` at `i = k`. -/
theorem settleMatcherOffersLoop_done {d taker lp ctx k : Ptr} {s : SvmState}
    (hRead : s.readU64 (ctx + 24) = k) :
    settleMatcherOffersLoop d taker lp ctx k s = .ok () s := by
  rw [settleMatcherOffersLoop]
  by_cases hlt : k < MAX_LEGS
  · simp only [hlt, ↓reduceDIte]
    refine bind_step (show loadU64 ctx 24 s = .ok k s from
      congrArg (fun x => SvmStep.ok x s) hRead) ?_
    simp only [UInt64.lt_irrefl, ↓reduceIte]
    rfl
  · simp only [hlt, ↓reduceDIte]
    rfl

private theorem bind_write_rest {argsBuf mktKey : Ptr} {mode : UInt8} {lim px fq : UInt64}
    {s u w : SvmState} {mRest : SolanaM Unit}
    (write : (do
        storeU64 argsBuf 0 mktKey
        storeU64 argsBuf 8 mode.toUInt64
        storeU8 argsBuf 9 (if lim != 0 then 1 else 0)
        storeU64 argsBuf 16 fq
        storeU64 argsBuf 24 px) s = .ok () u)
    (rest : mRest u = .ok () w) :
    (do
      storeU64 argsBuf 0 mktKey
      storeU64 argsBuf 8 mode.toUInt64
      storeU8 argsBuf 9 (if lim != 0 then 1 else 0)
      storeU64 argsBuf 16 fq
      storeU64 argsBuf 24 px
      mRest) s = .ok () w := by
  simpa only [bind_assoc] using (bind_step (k := fun _ => mRest) write rest)

/-- Single iteration `i < k ≤ 8` of `settleMatcherOffersLoop` for BOTH `mode = 1` and `mode = 4`,
    BOTH taker directions, and ANY `limitPrice`. -/
theorem settleMatcherOffersLoop_step {d taker lp ctx i : Ptr} {s u v w : SvmState}
    {o : MatcherOffer} {px fq : UInt64}
    (hi : i.toNat < o.k.toNat) (hk : o.k.toNat ≤ 8)
    (read : matcherOfferRead ctx i s = .ok o s)
    (hMode : o.mode = 1 ∨ o.mode = 4)
    (leg : validateMatcherLeg (o.mcData + 16 + i * 16) o.maxQty o.limitPrice
      (if offerTakerBuys o.mode o.takerIsLong then 1 else 0) s = .ok (px, fq) s)
    (write : matcherOfferWrite o px fq s = .ok () u)
    (core : dispatchOfferCore d (AccountView.dataPtr o.mkt) taker lp o.argsBuf
      o.mode o.takerIsLong u = .ok () v)
    (tail : settleMatcherOffersLoop d taker lp ctx (i + 1) v = .ok () w) :
    settleMatcherOffersLoop d taker lp ctx i s = .ok () w := by
  have hi8 : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by
    change i.toNat < 8
    omega)
  unfold matcherOfferRead at read
  svm_symexec read
  subst o
  dsimp only at hi hk hMode leg write core
  have hltK : i < s.readU64 (ctx + 24) := UInt64.lt_iff_toNat_lt.mpr hi
  unfold matcherOfferWrite at write
  rw [settleMatcherOffersLoop]
  simp only [hi8, ↓reduceDIte]
  refine bind_step rfl ?_
  simp only [hltK, ↓reduceIte]
  iterate 9 refine bind_step rfl ?_
  refine bind_step leg ?_
  have hBr := dispatchOfferCore_eq_branch d
    (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + i * 8))) taker lp
    (s.readU64 (ctx + 32)) (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18)))
    (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1))) hMode
  dsimp only at hBr ⊢
  refine bind_write_rest write ?_
  have hStep := bind_step (k := fun _ => settleMatcherOffersLoop d taker lp ctx (i + 1))
    (hBr.symm ▸ core) tail
  simpa only [TypedLiqPhases.ite_bind_solana] using hStep

/-- Full `k ≥ 1` (`1 ≤ k ≤ 8`) inductive settlement loop over a trace `st : Fin (k + 1) → SvmState`. -/
theorem settleMatcherOffersLoop_batch {d taker lp ctx k : Ptr} (hk : k.toNat ≤ 8)
    (st : Fin (k.toNat + 1) → SvmState)
    (hStep : ∀ (i : Fin k.toNat),
      ∃ (o : MatcherOffer) (px fq : UInt64) (u : SvmState),
        matcherOfferRead ctx (UInt64.ofNat i.val) (st ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          .ok o (st ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ∧
        o.k = k ∧ (o.mode = 1 ∨ o.mode = 4) ∧
        validateMatcherLeg (o.mcData + 16 + UInt64.ofNat i.val * 16) o.maxQty o.limitPrice
          (if offerTakerBuys o.mode o.takerIsLong then 1 else 0)
          (st ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          .ok (px, fq) (st ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ∧
        matcherOfferWrite o px fq (st ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = .ok () u ∧
        dispatchOfferCore d (AccountView.dataPtr o.mkt) taker lp o.argsBuf o.mode o.takerIsLong u =
          .ok () (st ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
    (hDone : (st ⟨k.toNat, Nat.lt_succ_self _⟩).readU64 (ctx + 24) = k) :
    settleMatcherOffersLoop d taker lp ctx 0 (st ⟨0, Nat.zero_lt_succ _⟩) =
      .ok () (st ⟨k.toNat, Nat.lt_succ_self _⟩) := by
  suffices h : ∀ (rem : Nat) (hrem : rem ≤ k.toNat),
      settleMatcherOffersLoop d taker lp ctx (UInt64.ofNat (k.toNat - rem))
        (st ⟨k.toNat - rem, by omega⟩) = .ok () (st ⟨k.toNat, Nat.lt_succ_self _⟩) by
    have h0 := h k.toNat (Nat.le_refl _)
    have hSub : k.toNat - k.toNat = 0 := Nat.sub_self _
    have hZ : UInt64.ofNat (k.toNat - k.toNat) = 0 := by
      rw [hSub]
      rfl
    rw [hZ] at h0
    simpa only [hSub] using h0
  intro rem
  induction rem with
  | zero =>
    intro _
    have hK : UInt64.ofNat (k.toNat - 0) = k := by
      rw [Nat.sub_zero]
      exact UInt64.ofNat_toNat
    rw [hK]
    simpa only [Nat.sub_zero] using settleMatcherOffersLoop_done hDone
  | succ r ih =>
    intro hrem
    let idx : Fin k.toNat := ⟨k.toNat - (r + 1), by omega⟩
    have hIdxVal : idx.val = k.toNat - (r + 1) := rfl
    obtain ⟨o, px, fq, u, hRd, hOk, hMd, hLeg, hWr, hCore⟩ := hStep idx
    have hI : (UInt64.ofNat idx.val).toNat = idx.val :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le idx.isLt (Nat.le_trans hk (by decide)))
    have hNext : UInt64.ofNat idx.val + 1 = UInt64.ofNat (k.toNat - r) :=
      UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_add, hI, show (1 : UInt64).toNat = 1 from rfl,
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega)
    have hTail := ih (by omega)
    have hIdxEq : idx.val + 1 = k.toNat - r := by omega
    refine settleMatcherOffersLoop_step (hI ▸ hOk ▸ idx.isLt) (hOk ▸ hk) hRd hMd hLeg hWr hCore ?_
    rw [hNext]
    simpa only [hIdxEq] using hTail

end Percolator.Verify.TypedMatcherBatchLoop

#print axioms Percolator.Verify.TypedMatcherBatchLoop.matcherOfferWrite_facts_general
#print axioms Percolator.Verify.TypedMatcherBatchLoop.validateMatcherLeg_general
#print axioms Percolator.Verify.TypedMatcherBatchLoop.settleMatcherOffersLoop_batch
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMatcherBatchLoop."
