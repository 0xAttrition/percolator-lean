import Percolator.Verify.TypedOiLeRawTradeCore
import Percolator.Verify.TypedMarketSumsT4

/-! Settlement loop `OiLeRawMkt` induction for Op 23 (`tradeWithMatcher`) (Issue #135). -/

namespace Percolator.Verify.TypedOiLeRawT4Loop

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition TypedTradeWire3 TypedMarketSumsT1 TypedMarketSumsT3
open TypedMarketSumsT4 TypedChainSums TypedMarketSumsTransport TxCommitFrame Classical
open TypedPoolBucketTradeRules TypedOiLeRawBase TypedOiLeRawTradeRules TypedOiLeRawTradeCore

theorem settleOiLeRaw {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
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
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd)
    (hPre : ∀ j : Nat, j < k.toNat → OiLeRawMkt (Market.read s (b.dataPtr (6 + j)))) :
    ∀ j : Nat, j < k.toNat → OiLeRawMkt (Market.read sEnd (b.dataPtr (6 + j))) := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases TypedTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨hik, hOk⟩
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
      obtain ⟨q, _⟩ := tradeDispatch_spec _ qfBase ⟨by omega, by omega⟩ run
      have oi := oi_dispatch _ qfBase (by omega) (by omega) run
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
      have hStep : ∀ j : Nat, j < k.toNat → OiLeRawMkt (Market.read corePost (b.dataPtr (6 + j))) := by
        intro j hj
        by_cases hji : j = i.toNat
        · subst j
          exact oi.1 (hQuad16.2.1.symm ▸ hPre i.toNat hikNat)
        · have o := hMkt j hj
          have clean : ∀ x : Ptr, inSpanNat (b.dataPtr (6 + j)) Market.size.toNat x → corePost.mem x = s.mem x :=
            fun x hx => cleanSlotData b
              ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
              o.nd (by simp +arith [hji]) o.fits hx
          have eq := Market.read_eq_of_mem_agree (s1 := s) (s2 := corePost) (owned_valid o) fun x hx =>
            (clean x hx).symm
          rw [eq]
          exact hPre j hj
      exact ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1)
        (Nat.le_trans q.frame.stack.2 (by omega)) ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
        ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
        ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right hMkt
        (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2)) hOk hStep
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      exact hPre
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    exact hPre

#print axioms settleOiLeRaw

/-- Op 23 multi-market commit transport for `AllMarketsOiLeRaw`. -/
theorem oi_commit_multi {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} {n : Nat}
    (b : TxSlotBundle c metas signers ix w.progId n) (k : Nat) (hk : 6 + k ≤ n)
    (i0 i1 i3 i5 : Fin n) (v0 : i0.val = 0) (v1 : i1.val = 1) (v3 : i3.val = 3) (v5 : i5.val = 5)
    (dex : Owned b i0 Dex.size MAGIC_DEX) (left : Owned b i1 PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b i3 PflOff.size MAGIC_PORTFOLIO)
    (mkt : ∀ j (hj : j < k), Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (h : AllMarketsOiLeRaw w.progId w.dexKey c)
    (mem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots [i5.val] x ∨
      b.inDirtyDataSlots (i0.val :: i1.val :: i3.val :: (List.range k).map (6 + ·)) x))
    (magic5 : ∀ a', (commitTx c metas signers sPost).accts (b.key i5) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET)
    (link : ∀ j, j < k → (Market.read b.sPre (b.dataPtr (6 + j))).dex = b.key i0)
    (mp : ∀ j, j < k → MktPres (Market.read b.sPre (b.dataPtr (6 + j)))
      (Market.read sPost (b.dataPtr (6 + j))))
    (oiPost : (∀ j, j < k → OiLeRawMkt (Market.read b.sPre (b.dataPtr (6 + j)))) →
      ∀ j, j < k → OiLeRawMkt (Market.read sPost (b.dataPtr (6 + j)))) :
    AllMarketsOiLeRaw w.progId w.dexKey (commitTx c metas signers sPost) := by
  classical
  let kf : Nat → Pubkey := fun j => if h : 6 + j < n then b.key ⟨6 + j, h⟩ else w.dexKey
  have hkf (j : Nat) (hj : j < k) : kf j = b.key ⟨6 + j, by omega⟩ := by
    simp only [kf, show 6 + j < n by omega, dite_true]
  have hdr {i : Fin n} {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) (ne : i.val ≠ i5.val) :
      AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88 :=
    hdr_unchanged_of_memStackOr_dirtyDataSlots b mem o.nd (by simpa using ne)
  let D : Pubkey → Prop := fun x => x = b.key i5 ∨ x = b.key i0 ∨ x = b.key i1 ∨ x = b.key i3 ∨
    x ∈ (List.range k).map kf
  have fr := TypedMarketSumsTransport.avoid_frame b.hB mem (SlotsAvoid.union
    (SlotsAvoid.of_dirtySlots (b := b) (dirty := D) (slots := [i5.val]) fun i hi =>
      Or.inl (congrArg b.key (Fin.ext (List.mem_singleton.mp hi))))
    (SlotsAvoid.of_dirtyDataSlots (b := b) (dirty := D)
      (slots := i0.val :: i1.val :: i3.val :: (List.range k).map (6 + ·)) fun i hi => by
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hi
      rcases hi with e | e | e | ⟨j, hj, e⟩
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext e)))
      · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e)))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩))))
        rw [hkf j hj]
        exact congrArg b.key (Fin.ext e)))
  have rd := (readback_of_header (b := b) ⟨dex.nd, dex.wr⟩ (hdr dex (by omega))).1
  have rl := (readback_of_header (b := b) ⟨left.nd, left.wr⟩ (hdr left (by omega))).1
  have rr := (readback_of_header (b := b) ⟨right.nd, right.wr⟩ (hdr right (by omega))).1
  intro x
  by_cases hM : x ∈ (List.range k).map kf
  · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hM
    have hj := List.mem_range.mp hjR
    rw [hkf j hj]
    intro a ha
    have rm := (readback_of_header (b := b) ⟨(mkt j hj).nd, (mkt j hj).wr⟩
      (hdr (mkt j hj) (by
        simp only [v5]
        omega))).1
    have postRd : mktOf a = Market.read sPost (b.dataPtr (6 + j)) := by
      have eqA : a = _ := Option.some.inj (ha.1.symm.trans rm.lookup)
      subst eqA
      exact rm.readStruct (svm_codec Market) (mkt j hj).fits
    have dexEq : b.key i0 = w.dexKey := by
      have hd := ha.2.2
      rw [postRd, (mp j hj).2.1, link j hj] at hd
      exact hd
    have hPreAll : ∀ j', j' < k → OiLeRawMkt (Market.read b.sPre (b.dataPtr (6 + j'))) := by
      intro j' hj'
      have pm := TxBuilderAuto.readStruct b (mkt j' hj').nd (svm_codec Market) (mkt j' hj').fits
      change Market.read b.sPre (b.dataPtr (6 + j')) = mktOf (b.acct ⟨6 + j', by omega⟩) at pm
      rw [pm]
      exact h _ _ ⟨(mkt j' hj').old, (mkt j' hj').is, (pm ▸ link j' hj').trans dexEq⟩
    rw [postRd]
    exact oiPost hPreAll j hj
  by_cases e0 : x = b.key i0
  · subst x
    exact oiKey_of_sized rd.lookup (rd.data_size_eq.trans dex.is.2.1) (by decide)
  by_cases e1 : x = b.key i1
  · subst x
    exact oiKey_of_sized rl.lookup (rl.data_size_eq.trans left.is.2.1) (by decide)
  by_cases e3 : x = b.key i3
  · subst x
    exact oiKey_of_sized rr.lookup (rr.data_size_eq.trans right.is.2.1) (by decide)
  by_cases e5 : x = b.key i5
  · subst x
    refine oiKey_of_nonlive fun a ha live => ?_
    rcases magic5 a ha with small | magic
    · have size := live.2.1
      change a.data.size = Market.size.toNat at size
      have := (by decide : 4 ≤ Market.size.toNat)
      omega
    · exact (by decide : MAGIC_MRET ≠ MAGIC_MARKET) (magic.symm.trans live.2.2)
  exact oiKey_of_framed h fr fun hD => hD.elim e5 fun hD => hD.elim e0 fun hD => hD.elim e1 fun hD => hD.elim e3 hM

#print axioms oi_commit_multi

end Percolator.Verify.TypedOiLeRawT4Loop

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOiLeRawT4Loop."
