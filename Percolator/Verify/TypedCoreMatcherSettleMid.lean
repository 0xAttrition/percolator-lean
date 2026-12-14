import Percolator.Verify.TypedCoreLiveOpsDischarge
import Percolator.Verify.TypedCoreMarketIdTrade

/-!
Inductive `Market.marketId` preservation across `settleMatcherOffersLoop` for all `k` settled
market slots `6 + j` (`j < k`).
-/
namespace Percolator.Verify.TypedCoreMatcherSettleMid

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreLiveOpsDischarge.FinancialTrade
open Percolator.Verify.TypedCoreMarketIdKernels Percolator.Verify.TypedCoreMarketIdTrade

/-- `settleMatcherOffersLoop` preserves `Market.marketId` on every settled market slot `6 + j`. -/
theorem settleMid {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (b : TxSlotBundle c metas sg ix pid metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat) (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat) (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k) (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    ∀ j : Nat, j < k.toNat → KeepsMid (b.dataPtr (6 + j)) s sEnd := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases TypedTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨_, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hCtx3 ▸ hik)
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      have market := hMkt i.toNat hikNat
      svm_peel_body hOk
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, -, -, -, -, -, -, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : TypedTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have qfBase := owned_quad dex market left right (by simp +arith) (by simp) (by simp) (by simp +arith)
        (by simp +arith) (by simp)
      have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase hArgs32Lt hPreMem16
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨q, hDisp⟩ := tradeDispatch_spec _ qfBase ⟨by omega, by omega⟩ run
      have hLegMid : KeepsMid (b.dataPtr (6 + i.toNat)) s₅ corePost := by
        have qfO : QuadFrame (b.dataPtr 0) (b.dataPtr (6 + i.toNat))
            (cond (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0) (b.dataPtr 1) (b.dataPtr 3))
            (cond (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0) (b.dataPtr 3) (b.dataPtr 1)) := by
          cases s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0
          · exact qfBase.swap
          · exact qfBase
        rcases hDisp with ⟨_, hNet, _⟩ | ⟨_, hCore, _⟩
        · exact tradeNettedCore_mid qfO ⟨by omega, by omega⟩ hNet
        · exact (tradeCore_mid qfO ⟨by omega, by omega⟩ hCore).2
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 3368
      have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (MemBelowBoundOr.weaken (by omega) (dataSlots_wall dex market left right) q.frame.mem)
      have hStackRd (p : UInt64) (off : Nat) (hLo : argsBuf.toNat + 32 ≤ p.toNat)
          (hHi : p.toNat + off + 8 ≤ STACK_MEM_HI.toNat) :
          corePost.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
        have hpo := u64_add_ofNat_toNat_noWrap (a := p) (k := off) (by omega)
        refine HandlerAuto.MemBelowBoundOr.readU64_eq_of_disj hTotMem (by omega) (by omega) fun x hx h => ?_
        obtain ⟨j, -, nd, hj⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
        have := (b.slot_info nd).1
        simp only [inSpan, UInt64.reduceToNat] at hx
        unfold inSlotFull inSpanNat at hj
        omega
      have recH := ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1)
        (Nat.le_trans q.frame.stack.2 (by omega)) ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
        ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
        ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right hMkt
        (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2)) hOk
      intro j hj
      have first : KeepsMid (b.dataPtr (6 + j)) s corePost := by
        by_cases eq : j = i.toNat
        · subst j
          exact KeepsMid.trans (congrArg Market.marketId hQuad16.2.1) hLegMid
        · have o := hMkt j hj
          have clean : ∀ x : Ptr, inSpanNat (b.dataPtr (6 + j)) Market.size.toNat x → corePost.mem x = s.mem x :=
            fun x hx => cleanSlotData b
              ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
              o.nd (by simp +arith [eq]) o.fits hx
          have ov := owned_valid o
          have hEqM : Market.read corePost (b.dataPtr (6 + j)) = Market.read s (b.dataPtr (6 + j)) :=
            Market.read_eq_of_mem_agree (s1 := s) (s2 := corePost) ov fun x hx => (clean x hx).symm
          exact congrArg Market.marketId hEqM
      exact first.trans (recH j hj)
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      intro _ _
      rfl
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    intro _ _
    rfl

#print axioms settleMid

end Percolator.Verify.TypedCoreMatcherSettleMid
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreMatcherSettleMid."
