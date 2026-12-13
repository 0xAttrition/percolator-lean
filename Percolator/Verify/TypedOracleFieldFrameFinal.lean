import Percolator.Verify.TypedOracleFieldFrameTrade

/-!
Op 23 (`tradeWithMatcher`) and complete dispatcher-level oracle-field frame for Issue #139:
across all 21 live operations of `Core.dispatch`, only op 2 (`createMarket`) and op 4
(`updateOracle`, op 3 retired) can modify a surviving market's `markPrice`, `kLong`, `kShort`,
or `lastOracleSlot`, and op 4 requires the `oracleAuth` signer and strict slot progression
(`lastOracleSlot < c.slot`).
-/

namespace Percolator.Verify.TypedOracleFieldFrameFinal

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedCoreLiveOpsDischarge Percolator.Verify.TypedOracleIdK
open Percolator.Verify.TypedOracleTradeIdK Percolator.Verify.TypedOracleFieldFrame
open Percolator.Verify.TypedOracleFieldFrameTrade Percolator.Verify.TypedTradeWire3
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.CpiInvokeAuto

private theorem rOracle_inSpan' {m : Ptr} (vm : SpanValid m Market.size) {x : Ptr} (hx : ROracle m x) :
    inSpan m Market.size x := by
  have nw80 := (vm.field_noWrap (off := 80) (w := 16) (by decide)).1
  have nw256 := (vm.field_noWrap (off := 256) (w := 16) (by decide)).1
  have c80 : (80 : UInt64).toNat = 80 := rfl
  have c256 : (256 : UInt64).toNat = 256 := rfl
  have c16 : (16 : UInt64).toNat = 16 := rfl
  have hSz : 272 ≤ Market.size.toNat := by decide
  rcases hx with h | h
  · have h1 := h.1
    have h2 := h.2
    rw [nw80, c80] at h1 h2
    rw [c16] at h2
    exact ⟨by omega, by omega⟩
  · have h1 := h.1
    have h2 := h.2
    rw [nw256, c256] at h1 h2
    rw [c16] at h2
    exact ⟨by omega, by omega⟩

private theorem ownedValid' {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {i : Fin n} {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) :
    SpanValid (b.dataPtr i.val) sz :=
  FrameAuto.slot_spanValid (FrameAuto.slot_data_span o.nd (Nat.le_add_right_of_le o.fits)) o.nd

private theorem dataSlots_frame' {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : Owned b d Dex.size MAGIC_DEX) (mkt : Owned b m Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (dm : d ≠ m) (dl : d ≠ l) (dr : d ≠ r) (ml : m ≠ l) (mr : m ≠ r) (lr : l ≠ r) :
    QuadFrame (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) := by
  have disj {i j : Fin n} {u v : UInt64} {p q : UInt32} (a : Owned b i u p) (z : Owned b j v q) (ne : i ≠ j) :=
    b.lift_disj_data ne a.nd z.nd a.fits z.fits
  exact ⟨⟨ownedValid' dex, ownedValid' mkt, ownedValid' left, disj dex mkt dm, disj dex left dl, disj mkt left ml⟩,
    ⟨ownedValid' dex, ownedValid' mkt, ownedValid' right, disj dex mkt dm, disj dex right dr, disj mkt right mr⟩,
    disj left right lr⟩

private theorem op23_setup' {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
    {f : Ptr → Ptr → Ptr → SolanaM α} (hSp : s.stackSp = STACK_MEM_HI)
    (h : (do
      let curSlot ← Core.Kernels.getClockSlot
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2
      storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← PortfolioHeader.get_capital lp)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 seq
      storeU64 ctxBuf 0 a0
      storeU64 ctxBuf 8 a1
      storeU64 ctxBuf 16 a2
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k8.toUInt64
      storeU64 ctxBuf 48 curSlot
      f mktArr reqBuf ctxBuf) s = .ok r t) :
    ∃ mktArr reqBuf ctxBuf u, f mktArr reqBuf ctxBuf u = .ok r t ∧
      u.stackSp = ctxBuf ∧ u.cpiHandler = s.cpiHandler ∧
      STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
      reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
      TypedTradeWire3.MemBelowBoundOr STACK_MEM_HI.toNat s u (fun _ => False) ∧ u.readU8 (reqBuf + 0) = 2 ∧
      u.readU64 (ctxBuf + 8) = a1 ∧ u.readU64 (ctxBuf + 24) = mktArr ∧ u.readU64 (ctxBuf + 32) = reqBuf ∧
      u.readU64 (ctxBuf + 40) = k8.toUInt64 := by
  have hRoom : StackRoom s 576 := by
    rw [StackRoom, hSp]
    decide
  obtain ⟨curSlot, sClk, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hClkSt, hClkMem, -⟩ := TypedTradeWire3.getClockSlot_stepB (hRoom.mono (by decide)) hClk
  have hClkCpi : sClk.cpiHandler = s.cpiHandler :=
    SvmMetaPres.getClockSlot.cpiHandler ((TypedTradeWire3.kernelClock_iff ..).mp hClk)
  have hRoom1 : StackRoom sClk 536 := StackStep.room_after (hRoom.mono (by decide)) hClkSt
  svm_symexec h
  have hsp : sClk₁₅.stackSp = ctxBuf ∧ sClk₁₅.cpiHandler = sClk.cpiHandler := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨mktArr, reqBuf, ctxBuf, sClk₁₅, h, hsp.1, hsp.2.trans hClkCpi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · have hM1 : TypedTradeWire3.MemBelowBoundOr STACK_MEM_HI.toNat s sClk (fun _ => False) := hSp ▸ hClkMem
    have hM2 : SymExec.MemBelowSpOr sClk sClk₁₅ (fun _ => False) := by svm_frame_close
    exact hM1.trans_same (TypedTradeWire3.MemBelowBoundOr.weaken (hSp ▸ hClkSt.2) (fun _ h => h) hM2)
  all_goals try svm_frame_close
  all_goals
    have h1 := hClkSt.1
    have h1u := hClkSt.2
    rw [hSp] at h1 h1u
    have hSp1 : sClk₁.stackSp = mktArr := congrArg SvmState.stackSp hsClk₁
    have hSp2 : sClk₂.stackSp = reqBuf := congrArg SvmState.stackSp hsClk₂
    have e1 : mktArr.toNat + 64 = sClk.stackSp.toNat := halloc
    have e2 : reqBuf.toNat + 416 = mktArr.toNat := hSp1 ▸ halloc_1
    have e3 : ctxBuf.toNat + 56 = reqBuf.toNat := hSp2 ▸ halloc_2
    clear hsClk₁ hsClk₂ hsClk₃ hsClk₄ hsClk₅ hsClk₆ hsClk₇ hsClk₈ hsClk₉ hsClk₁₀ hsClk₁₁ hsClk₁₂
      hsClk₁₃ hsClk₁₄ hsClk₁₅ hframe hstack hClkMem hClkCpi hClkSt hClk h
    omega

private theorem tradeDispatch_qoracle {d m pL pS args : Ptr} {mode : UInt8} (takerLong : Bool)
    (qf : QuadFrame d m pL pS) {s s' : SvmState} (room : StackRoom s 3368)
    (h : (if mode == 4 then tradeNettedCore d m (cond takerLong pL pS) (cond takerLong pS pL) args
          else tradeCore d m (cond takerLong pL pS) (cond takerLong pS pL) args) s = .ok () s') :
    QOracle m s s' := by
  cases takerLong
  · by_cases hm : (mode == 4) = true
    · simp only [hm, ↓reduceIte, Bool.cond_false] at h
      exact (tradeNettedCore_qoracle qf.pfS qf.pfL (room.mono (by omega)) h).1
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.cond_false] at h
      exact (tradeCore_qoracle qf.pfS qf.pfL (room.mono (by omega)) h).1
  · by_cases hm : (mode == 4) = true
    · simp only [hm, ↓reduceIte, Bool.cond_true] at h
      exact (tradeNettedCore_qoracle qf.pfL qf.pfS (room.mono (by omega)) h).1
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.cond_true] at h
      exact (tradeCore_qoracle qf.pfL qf.pfS (room.mono (by omega)) h).1

private theorem settleMatcherOffersLoop_qoracle
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX)
    (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    ∀ j : Nat, j < k.toNat → QOracle (b.dataPtr (6 + j)) s sEnd := by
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
      have qfBase := dataSlots_frame' dex market left right (by simp +arith) (by simp) (by simp)
        (by simp +arith) (by simp +arith) (by simp)
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨q, -⟩ := tradeDispatch_spec _ qfBase ⟨by omega, by omega⟩ run
      have hQi := tradeDispatch_qoracle _ qfBase ⟨by omega, by omega⟩ run
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 3368
      have hTotMem : TypedTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s corePost
          (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (TypedTradeWire3.MemBelowBoundOr.weaken (by omega) (dataSlots_wall dex market left right) q.frame.mem)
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
      have hRec := ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1)
        (Nat.le_trans q.frame.stack.2 (by omega))
        ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
        ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
        ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right
        hMkt (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2))
        hOk
      intro j hj1
      have hStepJ : QOracle (b.dataPtr (6 + j)) s corePost := by
        by_cases hji : j = i.toNat
        · subst hji
          have hPreQ : QOracle (b.dataPtr (6 + i.toNat)) s s₅ :=
            QOracle.of_stackOnly (ownedValid' market) (hPreMem16.to_memStackOr hArgs32Lt)
          exact fun x hx => (hQi x hx).trans (hPreQ x hx)
        · have other := hMkt j hj1
          intro x hx
          exact TypedTradeWire3.cleanSlotData b
            ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
            other.nd (by simp +arith [hji]) other.fits (rOracle_inSpan' (ownedValid' other) hx)
      exact fun x hx => (hRec j hj1 x hx).trans (hStepJ x hx)
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      intro _ _ _ _
      rfl
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    intro _ _ _ _
    rfl

/-- Op 23 (`tradeWithMatcher`) preserves all market oracle fields across every settled leg and CPI. -/
theorem keep_tradeWithMatcher (w : TypedWorld) : TypedOracleFieldFrame.Keeps w .tradeWithMatcher := by
  intro c c' hStep
  cases hStep with
  | live _ _ metas sg ix hCpi sPost hB hPol _ _ hRun _ =>
    have valid : ValidSerializedInput (serializeTxWithCpi c metas sg ix w.progId hCpi) ACC_MEM_LO
        (fullBundle hB w.progId).specs (UInt64.ofNat ix.size) := (fullBundle hB w.progId).validInputWithCpi hCpi
    have hSpLen : (fullBundle hB w.progId).specs.length = metas.length := txAccSpecs_length c metas sg
    unfold LiveOp.handler handleTradeWithMatcher at hRun
    svm_symexec hRun
    cases valid.parseIxOnly_valid.symm.trans hparse
    unfold TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
    rw [bind_assoc] at hRun
    svm_peel_prefix hRun with valid
    dsimp only at hRun hreq_1 hreq_2
    svm_symexec hRun 32 using [pubkeyIsZero]
    cases (valid.nextCursor_at (by omega)).symm.trans hcursor
    generalize (serializeTxWithCpi c metas sg ix w.progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
    simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
      serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
    have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
    have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
    have hB1 := hB.1
    have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
    simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
    have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
    let programSlot : Fin metas.length := ⟨4, by omega⟩
    let contextSlot : Fin metas.length := ⟨5, by omega⟩
    let b := fullBundle hB w.progId
    have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPre) fun _ _ => rfl
    have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
      .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
    have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
      .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
    have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
      .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
    have hNd4 := canonical programSlot h_nd_4
    have hNd5 := canonical contextSlot h_nd_5
    have hProg4Ne : b.key programSlot ≠ w.progId := fun hEq =>
      hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
    obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
    have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
      have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
        UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
      u64_arith
    obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
      Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
    have hMcOwnEq : mcAcct.owner = b.key programSlot := by
      rw [← show b.acct contextSlot = mcAcct from AgaveAuto.acctOrEmpty_eq_of_lookup hMcSome, ← hI5.2.2.1,
        ← b.lift_read_keyPtr hNd4]
      exact hkey_4
    rw [hSpLen] at hRun
    have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
    obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
      hBefMem, hReq, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup' (h := hRun) rfl
    obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
    obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
      prepMatcherOffersLoop_spec hB w.progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
        hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
    have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
    have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
      fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
        (hBefMem x fun h => hx (h.imp_right False.elim))
    have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
      (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
    obtain ⟨afterCpi, hTail, hCpiSp', hAfterMem, hAfterStack⟩ : ∃ sAfter,
        (_ : SolanaM Unit) sAfter = .ok () sPost ∧
        sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
        (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) := by
      rcases TypedTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
      · svm_symexec hBody using [@isNonDupAcc]
        obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
        have h6k := UInt64.le_iff_toNat_le.mp hExtra
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
        rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
        have hNdExtra := nonDup_of_marker_above hB w.progId (j := 6 + k8.toUInt64.toNat) (by omega)
          (fun x hx => hPrepMem x (by
            rintro (hStk | ⟨j, hjM, _, _⟩)
            · omega
            · cases hjM)) (by assumption)
        obtain ⟨h1, h2, h3, -⟩ := matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩
          ⟨3, by omega⟩ (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl)
          (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
        exact ⟨sAfter, hJp, h1, h2, h3⟩
      · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
        rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
        obtain ⟨h1, h2, h3, -⟩ := matcherCall_spec programSlot contextSlot contextSlot contextSlot (Or.inl rfl)
          hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq
          (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
        exact ⟨sAfter, hJp, h1, h2, h3⟩
    have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
      have : (256 : UInt64).toNat = 256 := rfl
      rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
      omega
    obtain ⟨-, -, -, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack, hSettleC1, hSettleC3,
      hSettleC4⟩ := op23_tail ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
    have hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5]) :=
      AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))
    have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
        settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
      have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
      refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
      unfold inSpanNat at hx
      exact (hSettleStack x (not_or_intro (by omega) id)).trans
        (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
    have hMkts : ∀ j : Nat, (hj : j < k8.toUInt64.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET :=
      fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2
    obtain ⟨-, -, -, -, hLoopMem, -, -⟩ :=
      settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64) (s := settlePre)
        (Nat.zero_le _) hk8Nat hMLen (by omega) (by omega) hMktHi
        (show (8 - 0) * 3368 ≤ _ by omega) (by omega)
        hSettleC1 hSettleC3 hSettleC4 dex taker lp hMkts (fun j _ => hSettleMktArr j) hTail
    have hLoopQ := settleMatcherOffersLoop_qoracle b (i := 0) (k := k8.toUInt64) (s := settlePre)
      (Nat.zero_le _) hk8Nat hMLen (by omega) (by omega) hMktHi
      (show (8 - 0) * 3368 ≤ _ by omega) (by omega)
      hSettleC1 hSettleC3 hSettleC4 dex taker lp hMkts (fun j _ => hSettleMktArr j) hTail
    have hLoopStack := TypedTradeWire3.MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
    have allMemory := hSettleMemPre.trans_union hLoopStack
    have ac : AccountFrame c (commitTx c metas sg sPost)
        (fun key => key = b.key contextSlot ∨
          ∃ i : Fin metas.length, i.val ∈ (0 :: 1 :: 3 :: (List.range k8.toUInt64.toNat).map (6 + ·)) ∧
            b.key i = key) := by
      apply accountFrame_of_avoid hB rfl allMemory
      apply SlotsAvoid.union
      · apply SlotsAvoid.of_dirtySlots
        intro i hi
        have eq : i = contextSlot := Fin.ext (List.mem_singleton.mp hi)
        subst i
        exact Or.inl rfl
      · apply SlotsAvoid.of_dirtyDataSlots
        intro i hi
        exact Or.inr ⟨i, hi, rfl⟩
    intro k a b' ha hma _ hb _
    by_cases hInMkt : ∃ j : Nat, ∃ hj : j < k8.toUInt64.toNat, b.key ⟨6 + j, by omega⟩ = k
    · obtain ⟨j, hj, rfl⟩ := hInMkt
      have market := hMkts j hj
      have hPreQ : QOracle (b.dataPtr (6 + j)) b.sPre settlePre := fun x hx =>
        TypedTradeWire3.cleanSlotData b hSettleMemPre market.nd (by simp +arith) market.fits
          (rOracle_inSpan' (ownedValid' market) hx)
      have hQAll : QOracle (b.dataPtr (6 + j)) b.sPre sPost :=
        fun x hx => (hLoopQ j hj x hx).trans (hPreQ x hx)
      have hEqJ := QOracle.toEq (ownedValid' market) hQAll
      have hHdrUnch : AccMemUnchanged b.sPre sPost (b.slotPtr (6 + j)) 88 := fun x hx =>
        (allMemory x (by
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have hx1 : (b.slotPtr (6 + j)).toNat ≤ x.toNat := hx.1
          have hx2 : x.toNat < (b.slotPtr (6 + j)).toNat + 88 := h88 ▸ hx.2
          have hSlotJ := b.slot_info market.nd
          dsimp only at hSlotJ
          rintro (hStk | hSlot5 | hDirty)
          · have hLo := hSlotJ.1
            have hGap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
            omega
          · obtain ⟨i5, hi5, nd5, hIn5⟩ := hSlot5
            have h5eq : i5 = contextSlot := Fin.ext (List.mem_singleton.mp hi5)
            subst h5eq
            have hne : (⟨6 + j, by omega⟩ : Fin metas.length) ≠ contextSlot := by
              intro hEq
              have := congrArg Fin.val hEq
              dsimp only [contextSlot] at this
              omega
            have hDisj := TxCommitFrame.slotDisjoint hne market.nd nd5
            unfold TxCommitFrame.SlotDisjoint at hDisj
            have hSlotEq : b.slotPtr (⟨6 + j, by omega⟩ : Fin metas.length).val = b.slotPtr (6 + j) := rfl
            rw [hSlotEq] at hDisj
            have hIn5_1 := hIn5.1
            have hIn5_2 := hIn5.2
            omega
          · obtain ⟨id, _, ndd, hInd⟩ := hDirty
            by_cases heq : id = ⟨6 + j, by omega⟩
            · subst heq
              have hInfo := hSlotJ.2.1
              have hdp : (b.dataPtr (6 + j)).toNat = (b.slotPtr (6 + j)).toNat + 88 :=
                dataPtr_toNat_of_lt (by omega)
              have hInd1 : (b.dataPtr (6 + j)).toNat ≤ x.toNat := hInd.1
              omega
            · have hDisj := TxCommitFrame.slotDisjoint heq ndd market.nd
              unfold TxCommitFrame.SlotDisjoint at hDisj
              have hSlotEq : b.slotPtr (⟨6 + j, by omega⟩ : Fin metas.length).val = b.slotPtr (6 + j) := rfl
              rw [hSlotEq] at hDisj
              have hInfo := (b.slot_info ndd).2.1
              have hdp : (b.dataPtr id.val).toNat = (b.slotPtr id.val).toNat + 88 :=
                dataPtr_toNat_of_lt (by omega)
              have hInd1 := hInd.1
              have hInd2 := hInd.2
              omega)).symm
      have rdJ := (TxCommitFrame.readback_of_header (b := b) (i := ⟨6 + j, by omega⟩)
        ⟨market.nd, market.wr⟩ hHdrUnch).1
      have hRdPost : mktOf ((commitTx c metas sg sPost).acctOrEmpty (b.key ⟨6 + j, by omega⟩)) =
          Market.read sPost (b.dataPtr (6 + j)) :=
        rdJ.readStruct (svm_codec Market) market.fits
      have hRdPre : mktOf (b.acct ⟨6 + j, by omega⟩) = Market.read b.sPre (b.dataPtr (6 + j)) :=
        (TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits).symm
      have haEq : a = b.acct ⟨6 + j, by omega⟩ := (AgaveAuto.acctOrEmpty_eq_of_lookup ha).symm
      have hPostEq : (commitTx c metas sg sPost).acctOrEmpty (b.key ⟨6 + j, by omega⟩) = b' := by
        simp [Chain.acctOrEmpty, hb]
      rw [haEq, hRdPre, ← hPostEq, hRdPost]
      exact hEqJ
    · have hClean : ¬ (k = b.key contextSlot ∨
          ∃ i : Fin metas.length, i.val ∈ (0 :: 1 :: 3 :: (List.range k8.toUInt64.toNat).map (6 + ·)) ∧
            b.key i = k) := by
        rintro (rfl | ⟨i, hi, rfl⟩)
        · have := Option.some.inj (ha.symm.trans hMcSome)
          exact hProg4Ne (hMcOwnEq.symm.trans (this ▸ hma.1))
        · simp only [List.mem_cons] at hi
          rcases hi with h0 | h1 | h3 | hM
          · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
            rw [hi0] at ha
            have := Option.some.inj (ha.symm.trans dex.old)
            exact absurd ((this ▸ hma.2.1).symm.trans dex.is.2.1) (by decide)
          · have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1
            rw [hi1] at ha
            have := Option.some.inj (ha.symm.trans taker.old)
            exact absurd ((this ▸ hma.2.1).symm.trans taker.is.2.1) (by decide)
          · have hi3 : i = ⟨3, by omega⟩ := Fin.ext h3
            rw [hi3] at ha
            have := Option.some.inj (ha.symm.trans lp.old)
            exact absurd ((this ▸ hma.2.1).symm.trans lp.is.2.1) (by decide)
          · obtain ⟨j, hjR, hjEq⟩ := List.mem_map.mp hM
            have hj := List.mem_range.mp hjR
            exact hInMkt ⟨j, hj, congrArg b.key (Fin.ext hjEq)⟩
      obtain ⟨b'', hb'', _, hdata, _⟩ := ac.present k a hClean ha
      have hbEq : b' = b'' := Option.some.inj (hb.symm.trans hb'')
      subst hbEq
      exact mktEq_of_data_eq hdata

/-- Complete dispatcher-level oracle-field frame (Issue #139):
    unconditionally over any `Chain` (classic SPL or Token-2022 DEXes alike, with no `w.Inv` premise),
    for any successful execution of `Core.dispatch`,
    - if the op is neither op 2 (`createMarket`) nor op 4 (`updateOracle`, op 3 retired), every
      surviving market belonging to `w.dexKey` has `markPrice`, `kLong`, `kShort`, and
      `lastOracleSlot` strictly preserved (`Frozen`).
    - if the op is op 4 (`updateOracle`), the target market's `oracleAuth` signed the tx and
      strict slot progression (`lastOracleSlot < c.slot`) holds (`UpdateOK`). -/
theorem dispatchFrame (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hRun : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () sPost)
    (hScope : ∀ op : LiveOp, byteArrayRead ix 0 = op.code → w.VaultSeedScope op metas) :
    ∃ op : LiveOp, byteArrayRead ix 0 = op.code ∧
      ((op ≠ .createMarket ∧ op ≠ .updateOracle → TypedOracleFieldFrame.Frozen w c (commitTx c metas sg sPost)) ∧
       (op = .updateOracle →
         ∃ (u : Lifecycle.UpdateOracleAccs.Bundle c metas sg ix w.progId) (a : ChainAcct),
           UpdateOK c sg u.mktKey a)) := by
  obtain ⟨op, hCode, hOp⟩ := routeOK hB hRun
  have hStep : TypedChainStep w (.live op) c (commitTx c metas sg sPost) :=
    .live op c metas sg ix hCpi sPost hB hPol h22 hSig hOp (hScope op hCode)
  refine ⟨op, hCode, ?_, ?_⟩
  · intro hNe
    cases op with
    | initDex => exact keep_initDex w c _ hStep
    | createMarket => exact absurd rfl hNe.1
    | updateOracle => exact absurd rfl hNe.2
    | initPortfolio => exact keep_initPortfolio w c _ hStep
    | depositCollateral => exact keep_depositCollateral w c _ hStep
    | withdrawCollateral => exact keep_withdrawCollateral w c _ hStep
    | depositInsurance => exact keep_depositInsurance w c _ hStep
    | withdrawInsurance => exact keep_withdrawInsurance w c _ hStep
    | depositBuffer => exact keep_depositBuffer w c _ hStep
    | withdrawBuffer => exact keep_withdrawBuffer w c _ hStep
    | trade => exact keep_trade w c _ hStep
    | liquidate => exact keep_liquidate w c _ hStep
    | clearDeadLeg => exact keep_clearDeadLeg w c _ hStep
    | startWindDown => exact keep_startWindDown w c _ hStep
    | resolveMarket => exact keep_resolveMarket w c _ hStep
    | claimResolved => exact keep_claimResolved w c _ hStep
    | claimReward => exact keep_claimReward w c _ hStep
    | closeAccount => exact keep_closeAccount w c _ hStep
    | setPortfolioMatcher => exact keep_setPortfolioMatcher w c _ hStep
    | refreshLeg => exact keep_refreshLeg w c _ hStep
    | tradeWithMatcher => exact keep_tradeWithMatcher w c _ hStep
  · intro hUpd
    subst hUpd
    exact update hB hOp

end Percolator.Verify.TypedOracleFieldFrameFinal

#print axioms Percolator.Verify.TypedOracleFieldFrameFinal.keep_tradeWithMatcher
#print axioms Percolator.Verify.TypedOracleFieldFrameFinal.dispatchFrame
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOracleFieldFrameFinal."
