import Percolator.Verify.TypedOracleFieldFrame
import Percolator.Verify.TypedTradeWire2
import Percolator.Verify.TypedTradeWire3

/-!
Trade, liquidation, matcher-trade, and full dispatcher-level oracle-field frame for Issue #139.
Together with `TypedOracleFieldFrame` and `TypedLiqMarginTrigger`, this proves that across
all 21 live ops of `Core.dispatch`, only op 2 (`createMarket`) and op 4 (`updateOracle`, op 3
retired) can move a surviving market's `markPrice`, `kLong`, `kShort`, or `lastOracleSlot`, and
op 4 requires the `oracleAuth` signer and strict slot progression (`lastOracleSlot < c.slot`).
-/

namespace Percolator.Verify.TypedOracleFieldFrameTrade

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedCoreLiveOpsDischarge Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedOracleIdK
open Percolator.Verify.TypedOracleTradeIdK Percolator.Verify.TypedOracleFieldFrame
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedTradeWire3
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto

private theorem qoracle_of_memBelowSpOr {m : Ptr} (vm : SpanValid m Market.size)
    {s t : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMem : TypedTradeWire3.MemBelowSpOr s t (fun _ => False)) :
    QOracle m s t :=
  QOracle.of_stackOnly vm (hMem.to_memStackOr hHi)

private theorem qoracle_of_memBelowBound {m : Ptr} (vm : SpanValid m Market.size)
    {bound : Nat} {s t : SvmState} (hHi : bound ≤ STACK_MEM_HI.toNat)
    (hMem : TypedTradeWire3.MemBelowBoundOr bound s t (fun _ => False)) :
    QOracle m s t :=
  QOracle.of_stackOnly vm (hMem.to_memStackOr hHi)

private theorem rOracle_inSpan {m : Ptr} (vm : SpanValid m Market.size) {x : Ptr} (hx : ROracle m x) :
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

private theorem ownedValid {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {i : Fin n} {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) :
    SpanValid (b.dataPtr i.val) sz :=
  FrameAuto.slot_spanValid (FrameAuto.slot_data_span o.nd (Nat.le_add_right_of_le o.fits)) o.nd

private theorem marketOracleFieldsEq_of_bytes {a b : ChainAcct}
    (hsa : a.data.size = Market.size.toNat) (hsb : b.data.size = Market.size.toNat)
    (h : ∀ off, off < Market.size.toNat → byteArrayRead b.data off = byteArrayRead a.data off) :
    MarketOracleFieldsEq (mktOf a) (mktOf b) := by
  have hEq : b.data = a.data := by
    apply ByteArray.ext
    apply Array.ext
    · exact hsb.trans hsa.symm
    · intro i hi1 hi2
      have hi1' : i < b.data.size := hi1
      have hi2' : i < a.data.size := hi2
      have hiM : i < Market.size.toNat := hsb ▸ hi1'
      have hb := h i hiM
      simp only [byteArrayRead, hi1', hi2', ↓reduceDIte] at hb
      exact hb
  exact mktEq_of_data_eq hEq

private theorem dataSlots_frame {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : Owned b d Dex.size MAGIC_DEX) (mkt : Owned b m Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (dm : d ≠ m) (dl : d ≠ l) (dr : d ≠ r) (ml : m ≠ l) (mr : m ≠ r) (lr : l ≠ r) :
    QuadFrame (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) := by
  have disj {i j : Fin n} {u v : UInt64} {p q : UInt32} (a : Owned b i u p) (z : Owned b j v q) (ne : i ≠ j) :=
    b.lift_disj_data ne a.nd z.nd a.fits z.fits
  exact ⟨⟨ownedValid dex, ownedValid mkt, ownedValid left, disj dex mkt dm, disj dex left dl, disj mkt left ml⟩,
    ⟨ownedValid dex, ownedValid mkt, ownedValid right, disj dex mkt dm, disj dex right dr, disj mkt right mr⟩,
    disj left right lr⟩

private theorem pure_ite_bind {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} [SvmPeel.PureOp a]
    [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right

private theorem tradeCore_qrule {d m pL pS args : Ptr} {s s' : SvmState} (qf : QuadFrame d m pL pS)
    (hlo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeCore d m pL pS args s = .ok () s') : QOracle m s s' :=
  (tradeCore_qoracle qf.pfL qf.pfS ⟨by omega, hHi⟩ h).1

private theorem tradeNetted_qrule {d m pL pS args : Ptr} {s s' : SvmState} (qf : QuadFrame d m pL pS)
    (hlo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeNettedCore d m pL pS args s = .ok () s') : QOracle m s s' :=
  (tradeNettedCore_qoracle qf.pfL qf.pfS ⟨by omega, hHi⟩ h).1

private theorem trade_core_qoracle {d m fL fS argsPtr : Ptr}
    (qf : QuadFrame d m fL fS) {mode : UInt8} {s t : SvmState}
    (room : StackRoom s 3368)
    (h : (if mode == 4 then tradeNettedCore d m fL fS argsPtr
          else tradeCore d m fL fS argsPtr) s = .ok () t) :
    QOracle m s t := by
  by_cases hm : (mode == 4) = true
  · simp only [hm, ↓reduceIte] at h
    exact (tradeNettedCore_qoracle qf.pfL qf.pfS (room.mono (by omega)) h).1
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
    exact (tradeCore_qoracle qf.pfL qf.pfS (room.mono (by omega)) h).1

private theorem mode1Rest_qoracle {dex mkt pfl lq : AccountView}
    {d m p l : Ptr} (pf : PFrame d m p) (pfL : PFrame d m l)
    (hdEq : AccountView.dataPtr dex = d) (hmEq : AccountView.dataPtr mkt = m)
    (hpEq : AccountView.dataPtr pfl = p) (hlEq : AccountView.dataPtr lq = l)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {side : UInt8} {rawClose curSlot mid freshCtx oi : UInt64}
    {s t : SvmState} (room : StackRoom s 456)
    (h : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi s = .ok () t) :
    QOracle m s t := by
  unfold mode1Rest debitFreeK at h
  rw [hdEq, hmEq, hpEq, hlEq] at h
  obtain ⟨_, h⟩ := bind_require_ok h
  obtain ⟨liqSlot, s1, hAlloc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hLiqLt, -, -, -, -, hAllocMem, hAllocSp, -⟩ :=
    TypedTradeWire3.findOrAllocLegSlot_pres pfL (AccountView.keyPtr mkt) mid hAlloc
  have hQ1 : QOracle m s s1 := by
    intro x hx
    have hInM : inSpan m Market.size x := rOracle_inSpan pf.vm hx
    apply hAllocMem x
    rintro (hLo | hInL)
    · have hM := pf.vm.1
      have hMx := hInM.1
      have hHi := room.2
      have hGap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    · rcases pfL.mp with h | h
      · have := hInM.1
        have := hInM.2
        have := hInL.1
        have := hInL.2
        omega
      · have := hInM.1
        have := hInM.2
        have := hInL.1
        have := hInL.2
        omega
  have room1 : StackRoom s1 456 := room.of_sp_eq hAllocSp
  svm_peel_all h
  obtain ⟨_, s2, hSet, h⟩ := (bind_ok_iff ..).mp h
  have hQ2 := IdK.run (settle_oracle_idk pfL hLiqLt curSlot false) (fun _ => room1.mono (by omega)) hSet
  have room2 : StackRoom s2 400 := StackStep.room_after (room1.mono (by omega)) hQ2.1
  obtain ⟨_, s3, hCred, h⟩ := (bind_ok_iff ..).mp h
  have hQ3 := IdK.run (credit_oracle_idk pfL hLiqLt)
    (fun _ => room2.mono (by omega)) hCred
  have room3 : StackRoom s3 360 := StackStep.room_after (room2.mono (by omega)) hQ3.1
  obtain ⟨_, s4, hIm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hImMem, hImSt⟩ := TypedLiqMode1.requirePortfolioIm_stack l freshCtx curSlot
    (room3.mono (by omega)) hIm
  have hQ4 : QOracle m s3 s4 := QOracle.of_stackOnly pf.vm hImMem
  have room4 : StackRoom s4 40 := StackStep.room_after (room3.mono (by omega)) hImSt
  obtain ⟨_, s5, hDeb, hFree⟩ := (bind_ok_iff ..).mp h
  have hQ5 := IdK.run (debit_oracle_idk pf hi)
    (fun _ => room4.mono (by omega)) hDeb
  have hQ6 := IdK.run (freeLegIfEmpty_oracle_idk pf hi)
    (fun hk => absurd hk (by omega)) hFree
  exact fun x hx =>
    (hQ6.2 x hx).trans ((hQ5.2 x hx).trans ((hQ4 x hx).trans ((hQ3.2 x hx).trans ((hQ2.2 x hx).trans (hQ1 x hx)))))

/-- Op 11 (`trade`) preserves all market oracle fields across the full chain commit. -/
theorem keep_trade (w : TypedWorld) : TypedOracleFieldFrame.Keeps w .trade := by
  intro c c' hStep
  cases hStep with
  | live _ _ metas sg ix hCpi sPost hB _ _ _ hRun _ =>
    let b := fullBundle hB w.progId
    obtain ⟨len, k, dex, market, left, right, body⟩ := TypedTradeWire3.handleTrade_core_spec w hB hRun
    have hQ : QOracle (b.dataPtr 1) (b.sPreCpi hCpi) sPost := by
      unfold LiveOp.handler Core.TradeAndLiqOps.handleTrade at hRun
      change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
      unfold handleTrade at hRun
      obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
      unfold TradeAndLiqOps.TradePrefixAccs.unpack at unpack
      obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
      obtain ⟨rfl, len0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
        (b.validInputWithCpi hCpi).parse6_ok parse
      rw [show b.specs.length = metas.length from txAccSpecs_length c metas sg] at len0
      svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
      obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
      obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
      svm_symexec hRun 12
      svm_peel_body hRun with guards
      have qf := dataSlots_frame dex market left right (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp)
      have hSp0 : StackRoom (b.sPreCpi hCpi) 3456 :=
        ⟨(by decide : 3456 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩
      obtain ⟨_, hRun⟩ := pure_ite_bind hRun
      svm_symexec +split hRun
      all_goals
        have hBelow : SymExec.MemBelowSpOr (b.sPreCpi hCpi) s₁₅ (fun _ => False) := by
          svm_frame_close
        have hQ1 : QOracle (b.dataPtr 1) (b.sPreCpi hCpi) s₁₅ :=
          QOracle.of_stackOnly (ownedValid market) (hBelow.to_memStackOr (Nat.le_refl _))
        have hSp15 : StackRoom s₁₅ 3368 := StackStep.room_after (hSp0.mono (by decide)) hstack
        have hQ2 : QOracle (b.dataPtr 1) s₁₅ sPost := by
          first
          | exact (tradeCore_qoracle qf.pfL qf.pfS (hSp15.mono (by decide))
              (show tradeCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4)
                  args s₁₅ = .ok () sPost from hRun)).1
          | exact (tradeNettedCore_qoracle qf.pfL qf.pfS (hSp15.mono (by decide))
              (show tradeNettedCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4)
                  args s₁₅ = .ok () sPost from hRun)).1
        exact fun x hx => (hQ2 x hx).trans (hQ1 x hx)
    have hEq1 : MarketOracleFieldsEq (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
        (Market.read sPost (b.dataPtr 1)) := QOracle.toEq (ownedValid market) hQ
    have memory : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2, 4]) :=
      (body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex market left right)
    have hs0 := serializeTxWithCpi_mem c metas sg ix w.progId hCpi
    let post := commitTx c metas sg sPost
    let wire : ChainWireEnv c w.progId (fun _ _ => .ok () sPost) metas sg ix metas.length post :=
      ⟨b, sPost, rfl, rfl⟩
    have effect : CommitEffect wire [0, 1, 2, 4] := ⟨fun x clean => memory x clean⟩
    have hMx := commit_mem_to_acct wire effect market.nd (Or.inl market.wr)
    have hRdM : mktOf (post.acctOrEmpty (b.key ⟨1, by omega⟩)) = Market.read sPost (b.dataPtr 1) :=
      hMx.struct (svm_codec Market) market.fits
    have hmPre : mktOf (b.acct ⟨1, by omega⟩) = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) := by
      have h1 : mktOf (b.acct ⟨1, by omega⟩) = Market.read b.sPre (b.dataPtr 1) :=
        (TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits).symm
      exact h1.trans (TypedTradeWire1.dmp_mkt_mem hs0 _).symm
    intro k a b' ha hma _ hb _
    by_cases hk1 : k = b.key ⟨1, by omega⟩
    · subst hk1
      have haEq : a = b.acct ⟨1, by omega⟩ := (AgaveAuto.acctOrEmpty_eq_of_lookup ha).symm
      subst haEq
      have hPost1 : post.acctOrEmpty (b.key ⟨1, by omega⟩) = b' := by
        simp [post, Chain.acctOrEmpty, hb]
      rw [hmPre, ← hPost1, hRdM]
      exact hEq1
    · have hkNe : ∀ i : Fin metas.length, i.val ∈ [0, 1, 2, 4] → b.key i ≠ k := by
        intro i hi heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h | h | h | h
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h
          rw [hi0] at heq
          have := Option.some.inj (dex.old.symm.trans (heq ▸ ha))
          exact absurd ((this ▸ dex.is.2.1).symm.trans hma.2.1) (by decide)
        · exact hk1 (heq.symm.trans (congrArg b.key (Fin.ext h)))
        · have hi2 : i = ⟨2, by omega⟩ := Fin.ext h
          rw [hi2] at heq
          have := Option.some.inj (left.old.symm.trans (heq ▸ ha))
          exact absurd ((this ▸ left.is.2.1).symm.trans hma.2.1) (by decide)
        · have hi4 : i = ⟨4, by omega⟩ := Fin.ext h
          rw [hi4] at heq
          have := Option.some.inj (right.old.symm.trans (heq ▸ ha))
          exact absurd ((this ▸ right.is.2.1).symm.trans hma.2.1) (by decide)
      have clean : CleanKey b [0, 1, 2, 4] k := CleanKey.of_key_ne hkNe
      have same : post.accts k = c.accts k := by svm_commit_wire with wire
      have hbEq : b' = a := Option.some.inj (hb.symm.trans (same.trans ha))
      subst hbEq
      exact mktEq_refl _

private theorem agree6_of_foot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {b : TxSlotBundle c metas sg ix progId 7} {hCpi : VerifyCpiHandler}
    {sFee : SvmState} {dsS : List Nat} (hnd : ∀ i, b.nonDup i = true)
    (hdsS : ∀ j ∈ dsS, j = 3 ∨ j = 5)
    (foot : MemStackOr (b.sPreCpi hCpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) : sFee.mem x = (b.sPreCpi hCpi).mem x := by
  have lt3 {j : Nat} (hj : j ∈ ([0, 1, 2] : List Nat)) : j < 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
  have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
      x.toNat < (b.slotPtr 6).toNat := by
    obtain ⟨j, mem, ndj, _, stop⟩ := hit
    have mono := TypedLiqEnv4.slotPtr_mono b (Nat.le_of_lt (earlier j mem))
      (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
    have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
    change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
    omega
  exact foot x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
    above), not_or.mpr ⟨fun hit => Nat.not_lt_of_ge hx (hit.elim
      (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => Nat.lt_trans (lt3 hj) (by decide))
        (b.inDirtyDataSlots_sub_inDirtySlots
          ⟨⟨j, Nat.lt_trans (lt3 mj) (by decide)⟩, mj, hnd _, hit⟩))
      (below fun j hj => (hdsS j hj).elim (fun h => h ▸ by decide) (fun h => h ▸ by decide))),
      Nat.not_lt_of_ge above⟩⟩)

/-- Op 12 (`liquidate`) preserves all market oracle fields across both modes and SPL/Token-2022 fees,
    with no `w.Inv` precondition (covering classic SPL and Token-2022 DEXes alike). -/
theorem keep_liquidate (w : TypedWorld) : TypedOracleFieldFrame.Keeps w .liquidate := by
  intro c c' hStep
  cases hStep with
  | live _ _ metas sg ix hCpi sPost hB hPol h22 hSig hRun hScope =>
    have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
      (k := 2048) (by omega)
    obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
        slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh, hP⟩ :=
      liq_prefix_state hSp0
        (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
          (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
    obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, -,
      liqFee, sFeeIn, sFee, hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
    obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
      liquidation_accounts hB hCpi hU hDMP hMD hPD
    have hSpIn : StackRoom sIn 128 :=
      StackStep.room_after (need := 128) (k := 40) (hSp0.mono (by omega)) hIn.2
    have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
    obtain ⟨c2, -, _⟩ := o13_settle_cert pf hi (hSpIn.mono (by omega)) hA hSettle
    have hMem0 : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
    obtain ⟨hHdr, hLeg⟩ := TypedLiqId.pfl_read_frame pf hMem0 (fun _ _ h => h)
    have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMem0)
    have room : StackRoom sFeeIn (448 + 456) :=
      StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
    have hQPre : QOracle (b.dataPtr 1) (b.sPreCpi hCpi) sFeeIn := by
      have hQ1 : QOracle (b.dataPtr 1) (b.sPreCpi hCpi) sIn := QOracle.of_stackOnly pf.vm hIn.1
      have hQ2 := (IdK.run (settle_oracle_idk pf hi curSlot (mode == 0))
        (fun _ => hSpIn.mono (by omega)) hSettle).2
      have hQ3 : QOracle (b.dataPtr 1) sSettle sFeeIn := QOracle.of_stackOnly pf.vm hMem0
      exact fun x hx => (hQ3 x hx).trans ((hQ2 x hx).trans (hQ1 x hx))
    have hFeeAll : ∃ (dsS : List Nat),
        (∀ j ∈ dsS, j = 3 ∨ j = 5) ∧
        MemStackOr (b.sPreCpi hCpi) sFee
          (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat) ∧
        StackRoom sFee 456 ∧
        MarketOracleFieldsEq (Market.read sFeeIn (b.dataPtr 1)) (Market.read sFee (b.dataPtr 1)) ∧
        (∀ j : Fin 7, j.val ∈ dsS → ∀ a : ChainAcct, c.accts (b.key j) = some a → IsMktAcct w.progId a →
          ∀ x, inSpanNat (b.dataPtr j.val) a.data.size x → sFee.mem x = (b.sPreCpi hCpi).mem x) := by
      have h1 := liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _
        (congrArg PortfolioHeader.capital hHdr) (congrArg Leg.lockedMm (hLeg slotIdx hi)) hLe hFeeBlk
      rcases h1 with ⟨-, rfl⟩ | ⟨_, sD, H, L, ctxD, _, _, _, _, _, _, _, _, runtime, hspD, hCPI⟩
      · have prefixFrame : MemStackOr b.sPre sFee (b.inDirtyDataSlots [0, 1, 2]) :=
          cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
        exact ⟨[], nofun, prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift),
          room.mono (by omega), mktEq_refl _, fun _ hj => nomatch hj⟩
      · have hM1 : Market.read sD (b.dataPtr 1) = Market.read sFeeIn (b.dataPtr 1) := ctxD.rm
        have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
          cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
        have frame : MemStackOr b.sPre sD (b.inDirtyDataSlots [0, 1, 2]) :=
          prefixFrame.trans_same ((ctxD.w.weaken fun _ h => TypedKernelInvPfl.wall_pflFoot pf hi h).weaken
            fun _ => pflFoot_inDirty b hnd accounts)
        have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := frame
        obtain ⟨hTok, hOwn5, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
        have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
          (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
        have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
        have hCallerD : sD.callerProgramId = pubkeyToBytes w.progId :=
          runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas sg ix w.progId).2.2.2.2)
        have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
          rwa [hCallerD, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
        have hdrU (i : Fin 7) := b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i)
        have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (hdrU i)
        have hPrivD : sD.callerSlotPrivileges = b.sPre.callerSlotPrivileges := runtime.3.trans hMP.3
        have hds53 : ∀ j ∈ ([5, 3] : List Nat), j = 3 ∨ j = 5 := fun j h =>
          (by simpa using h : j = 5 ∨ j = 3).symm
        have hClr1 : ∀ x, inSpan (b.dataPtr 1) Market.size x →
            ¬ (b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) := by
          intro x hx
          have r := FrameAuto.slot_data_span (b := b) (i := 1) (hnd 1)
            (Nat.le_add_right_of_le (TypedTradeWire2.size_le accounts.hM accounts.szM))
          exact fun h => TypedTradeWire2.slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le (by decide) b.hLen)
            (b.hNonDup 1 (hnd 1)) (by decide) ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩
            (Or.inl nofun) (Or.imp_left Or.inr h)
        rcases hTok with hTok | hTok22
        · let slots : TxCommitFrame.TransferSlots b :=
            ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, hTok⟩
          have ctx := TransferContext.of_bundle slots frameD
          obtain ⟨post, _, _, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
            (SplTransferAuto.TransferGeometry.of_context ctx).1
            (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
            (fun _ => ctx.disjoint) hCPI
          have cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
            fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) post.frame x
              (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
          have hM2 : Market.read sFee (b.dataPtr 1) = Market.read sD (b.dataPtr 1) :=
            Market.read_eq_of_memStackOr pf.vm cpiMem hClr1
          have hFeeRoom : StackRoom sFee 456 :=
            StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
              ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
                (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
                Nat.le_trans (Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
                  (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1)))) (Nat.sub_le _ _)⟩
          refine ⟨[5, 3], hds53,
            (frame.trans cpiMem).weaken fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr),
            hFeeRoom, ?_, fun j hj a ha hma _ _ => ?_⟩
          · rw [hM2, hM1]
            exact mktEq_refl _
          obtain ⟨_, _, _, _, lenSrc, lenDst, -⟩ := post.pre
          have hEqA : b.acct j = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
          rcases hds53 j.val hj with h3 | h5
          · have hj3 : j = 3 := Fin.ext h3
            subst hj3
            have z3 := (readAccDataLen_of_dataFrame frameD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
            exact absurd ((hEqA ▸ z3).symm.trans hma.2.1) (by decide)
          · have hj5 : j = 5 := Fin.ext h5
            subst hj5
            have z5 := (readAccDataLen_of_dataFrame frameD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
            exact absurd ((hEqA ▸ z5).symm.trans hma.2.1) (by decide)
        · obtain ⟨hstk, _, _, hFr22, hKeep, _, _⟩ := TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame
            b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide)
            (Or.inl rfl) hPol w.hProgNe2022 frameD (runtime.1.trans hMP.1) hCallerD hPrivD hb.1 hb.2
            (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
            ((hdr 6).1.trans hTok22) hCPI
          have cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
            fun x hx => hFr22 x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
          have hM2 : Market.read sFee (b.dataPtr 1) = Market.read sD (b.dataPtr 1) :=
            Market.read_eq_of_memStackOr pf.vm cpiMem hClr1
          have hFeeRoom : StackRoom sFee 456 :=
            StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
              ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
                (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
                Nat.le_trans (Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
                  (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1)))) (Nat.sub_le _ _)⟩
          refine ⟨[5, 3], hds53,
            (frame.trans cpiMem).weaken fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr),
            hFeeRoom, ?_, fun j hj a ha hma x hx => ?_⟩
          · rw [hM2, hM1]
            exact mktEq_refl _
          have hNe012 : j.val ∉ [0, 1, 2] := by
            intro h012
            rcases hds53 j.val hj with h3 | h5
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h012
              omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h012
              omega
          have hEqA : b.acct j = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
          have hOwnJ : accOwner sD (b.slotPtr j.val) ≠ splToken2022ProgId := by
            rw [(hdr j).2.1, hEqA, hma.1]
            exact w.hProgNe2022
          have hSlotInfo := serializeTx_slot_info c metas sg ix w.progId b.hB
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j))
          have hInfoBound := hSlotInfo.2.1
          have hsEq : b.slotPtr j.val = accPtr ACC_MEM_LO (txAccSpecs c metas sg) j.val := rfl
          have hdp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
            dataPtr_toNat_of_lt (by
              rw [hsEq]
              omega)
          have hdl : (b.slotPtr j.val + ABI.accDataLenOffset).toNat = (b.slotPtr j.val).toNat + 80 := by
            have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
            rw [UInt64.toNat_add, h80, Nat.mod_eq_of_lt (by
              rw [hsEq]
              omega)]
          have hKeepX : sFee.mem x = sD.mem x := hKeep j hOwnJ x (Or.inr (by
            unfold inSpanNat at hx ⊢
            rw [hEqA]
            omega))
          have hPreX : sD.mem x = (b.sPreCpi hCpi).mem x :=
            TypedTradeWire2.mem_clean (ds1 := [])
              (frame.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
              (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl hNe012)
              (Nat.le_refl _) (by
                unfold inSpanNat at hx ⊢
                have hKeyEq : b.key j = (metas[j.val]'(Nat.lt_of_lt_of_le j.isLt b.hLen)).key := rfl
                have hSzA : (c.acctOrEmpty (metas[j.val]'(Nat.lt_of_lt_of_le j.isLt b.hLen)).key).data.size =
                    a.data.size := by
                  rw [← hKeyEq]
                  exact congrArg (·.data.size) hEqA
                omega)
          exact hKeepX.trans hPreX
    obtain ⟨dsS, hdsS, feeFoot, feeRoom, hEqFee, hFeeMktUnch⟩ := hFeeAll
    have hL := b.hLen
    have nd (i : Nat) (hi7 : i < 7) : NdSlot c metas sg i (by omega) := b.hNonDup ⟨i, hi7⟩ (hnd ⟨i, hi7⟩)
    have feeHdr {j : Nat} (hj : j < metas.length) (ndj : NdSlot c metas sg j hj) (clean : j ∉ dsS) :
        AccMemUnchanged (b.sPreCpi hCpi) sFee (b.slotPtr j) 88 := fun _ hx =>
      (TypedTradeWire2.mem_clean feeFoot hj ndj clean (Or.inr rfl) (Nat.le_add_right 88 _) hx).symm
    suffices hTailRes : ∃ (ex : List Nat),
        MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ ex)) ∧
        (∀ j ∈ ex, j = 7) ∧
        (∀ j (hj : j < metas.length), j ∈ ex →
          (∀ a, c.accts (metas[j]'hj).key = some a → ¬ IsMktAcct w.progId a)) ∧
        QOracle (b.dataPtr 1) sFee sPost by
      obtain ⟨ex, tail, ex7, exNotMkt, hQTail⟩ := hTailRes
      have hEqAll : MarketOracleFieldsEq (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
          (Market.read sPost (b.dataPtr 1)) :=
        (QOracle.toEq pf.vm hQPre).trans (hEqFee.trans (QOracle.toEq pf.vm hQTail))
      have avoidDirty : SlotsAvoid c metas sg
          (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ dsS ∧ (metas[j]'hj).key = k)
          (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun j hj ndj clean x hx => TypedTradeWire2.slot_avoid b hj ndj
          (fun h => clean ⟨_, by omega, List.mem_append_right _ h, rfl⟩)
          (inSlotHeaderOrData_sub_inSlotFull
            (serializeTx_slot_info c metas sg ix w.progId b.hB hj ndj).2.1 hx)
          (Or.inl fun h => clean ⟨j, hj, List.mem_append_left _ h, rfl⟩)
      have hAllMem := (feeFoot.trans tail).weaken fun _ h => h.elim (Or.imp_left
        (Or.imp_left fun ⟨j, hj, m, n, s⟩ => ⟨j, hj, List.mem_append_left _ m, n, s⟩)) (Or.inl ∘ Or.inl)
      have ac := accountFrame_of_avoid (pid := w.progId) (s := b.sPreCpi hCpi) b.hB rfl hAllMem avoidDirty
      have preMem : (b.sPreCpi hCpi).mem = b.sPre.mem := rfl
      have marketRead : mktOf accounts.oM = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) :=
        accounts.rdM.trans (dmp_mkt_mem preMem (b.dataPtr 1)).symm
      have rd1 : TxCommitFrame.SlotReadback b sPost 1 :=
        (TxCommitFrame.readback_of_header (b := b) (i := 1) ⟨hnd 1, accounts.wM⟩ fun _ hx =>
          (TypedTradeWire2.mem_clean hAllMem (by omega) (nd 1 (by decide))
            (fun h => absurd (hdsS 1 h) (by decide)) (Or.inr rfl) (Nat.le_add_right 88 _) hx).symm).1
      have hRdM1 : mktOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 1)) =
          Market.read sPost (b.dataPtr 1) :=
        rd1.readStruct (svm_codec Market) (TypedTradeWire2.size_le accounts.hM accounts.szM)
      intro k a b' ha hma _ hb hmb
      by_cases hk1 : k = b.key 1
      · subst hk1
        have haEq : a = accounts.oM := Option.some.inj (ha.symm.trans accounts.hM)
        subst haEq
        have hPost1 : (commitTx c metas sg sPost).acctOrEmpty (b.key 1) = b' := by
          simp [Chain.acctOrEmpty, hb]
        rw [marketRead, ← hPost1, hRdM1]
        exact hEqAll
      · by_cases hInDs : ∃ j : Fin 7, j.val ∈ dsS ∧ b.key j = k
        · obtain ⟨j, hjDs, rfl⟩ := hInDs
          have hjLt : j.val < metas.length := Nat.lt_of_lt_of_le j.isLt b.hLen
          have hNotEx : j.val ∉ [0, 1, 2] ++ ex := by
            intro hm
            rcases List.mem_append.mp hm with h012 | hex
            · rcases hdsS j.val hjDs with h3 | h5
              all_goals
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h012
                omega
            · have := ex7 j.val hex
              rcases hdsS j.val hjDs with h3 | h5
              all_goals omega
          have hDataEq : ∀ off, off < a.data.size →
              sPost.mem (b.dataPtr j.val + UInt64.ofNat off) =
                (b.sPreCpi hCpi).mem (b.dataPtr j.val + UInt64.ofNat off) := by
            intro off hoff
            have hSlotInfo := serializeTx_slot_info c metas sg ix w.progId b.hB hjLt (b.hNonDup j (hnd j))
            have hInfoB := hSlotInfo.2.1
            have hsEq : b.slotPtr j.val = accPtr ACC_MEM_LO (txAccSpecs c metas sg) j.val := rfl
            have hdp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
              dataPtr_toNat_of_lt (by
                rw [hsEq]
                omega)
            have hEqA : b.acct j = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
            have hKeyEq : b.key j = (metas[j.val]'hjLt).key := rfl
            have hSzA : (c.acctOrEmpty (metas[j.val]'hjLt).key).data.size = a.data.size := by
              rw [← hKeyEq]
              exact congrArg (·.data.size) hEqA
            have hAdd : (b.dataPtr j.val + UInt64.ofNat off).toNat = (b.dataPtr j.val).toNat + off :=
              u64_add_ofNat_toNat_noWrap (by
                rw [hsEq] at hdp
                omega)
            have hTailEq : sPost.mem (b.dataPtr j.val + UInt64.ofNat off) =
                sFee.mem (b.dataPtr j.val + UInt64.ofNat off) :=
              TypedTradeWire2.mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
                hjLt (b.hNonDup j (hnd j)) nofun (Or.inl hNotEx) (Nat.le_refl _) (by
                  unfold inSpanNat
                  rw [hAdd, hdp, hSzA]
                  omega)
            exact hTailEq.trans (hFeeMktUnch j hjDs a ha hma _ (by
              unfold inSpanNat
              omega))
          have hPreByte : ∀ off, off < a.data.size →
              (b.sPreCpi hCpi).mem (b.dataPtr j.val + UInt64.ofNat off) = byteArrayRead a.data off := by
            intro off hoff
            have hEqA : b.acct j = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
            have hKeyEq : b.key j = (metas[j.val]'hjLt).key := rfl
            have hSzA : (c.acctOrEmpty (metas[j.val]'hjLt).key).data.size = a.data.size := by
              rw [← hKeyEq]
              exact congrArg (·.data.size) hEqA
            have hS := serializeTx_slot_readU8 c metas sg ix w.progId b.hB hjLt
              (b.hNonDup j (hnd j)) off (by omega)
            have hs0 := congrFun (serializeTxWithCpi_mem c metas sg ix w.progId hCpi)
              (b.dataPtr j.val + UInt64.ofNat off)
            have hEqA' : c.acctOrEmpty (metas[j.val]'hjLt).key = a := hKeyEq ▸ hEqA
            rw [hEqA'] at hS
            exact hs0.trans hS
          have hPostByte : ∀ off, off < Market.size.toNat →
              byteArrayRead b'.data off = byteArrayRead a.data off := by
            intro off hoff
            have hoffA : off < a.data.size := by
              rw [hma.2.1]
              exact hoff
            have hoffB : off < b'.data.size := by
              rw [hmb.2.1]
              exact hoff
            by_cases hw : metaIsWritable metas (b.key j) = true
            · have hcb := commitTx_slot_readU8 c metas sg sPost (j := j.val) hjLt rfl
                (b.hNonDup j (hnd j)) hw hb off hoffB
              exact hcb.trans ((hDataEq off hoffA).trans (hPreByte off hoffA))
            · have hRO : metaIsWritable metas (b.key j) = false := Bool.eq_false_iff.mpr hw
              have hcb := commitTx_readOnly_eq c metas sg sPost hRO
              have hbEq : b' = a := Option.some.inj (hb.symm.trans (hcb.trans ha))
              rw [hbEq]
          exact marketOracleFieldsEq_of_bytes hma.2.1 hmb.2.1 hPostByte
        · have hClean : ¬ (∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ dsS ∧ (metas[j]'hj).key = k) := by
            rintro ⟨j, hj, hmem, rfl⟩
            rcases List.mem_append.mp hmem with h12 | hds
            · rcases List.mem_append.mp h12 with h012 | hex
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h012
                rcases h012 with rfl | rfl | rfl
                · have := Option.some.inj (ha.symm.trans accounts.hD)
                  exact absurd ((this ▸ hma.2.1).symm.trans accounts.szD) (by decide)
                · exact hk1 rfl
                · have := Option.some.inj (ha.symm.trans accounts.hP)
                  exact absurd ((this ▸ hma.2.1).symm.trans accounts.szP) (by decide)
              · exact exNotMkt j hj hex a ha hma
            · rcases hdsS j hds with rfl | rfl
              · exact hInDs ⟨3, hds, rfl⟩
              · exact hInDs ⟨5, hds, rfl⟩
          obtain ⟨b'', hb'', _, hdata, _⟩ := ac.present k a hClean ha
          have hbEq : b' = b'' := Option.some.inj (hb.symm.trans hb'')
          subst hbEq
          exact mktEq_of_data_eq hdata
    · by_cases hm1 : mode = 1
      · subst hm1
        obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ :=
          liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
        have agree6 := agree6_of_foot hnd hdsS feeFoot
        obtain ⟨b8, rfl, ts⟩ := TypedLiqEnv4.takeover_accounts b.hB hCpi b hnd agree6
          (b.slot_hdr_info_of_unchanged (hnd 0) (feeHdr (by omega) (nd 0 (by decide))
            fun h => absurd (hdsS 0 h) (by decide))).1 hN hn9 pf
          (TypedTradeWire2.size_le accounts.hD accounts.szD)
          (TypedTradeWire2.size_le accounts.hM accounts.szM)
          (TypedTradeWire2.size_le accounts.hP accounts.szP) hlq hG
        have h8 := b8.hLen
        obtain ⟨oQ, eQ, typed, -, -⟩ := ts.account
        have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typed.2.1
        have hz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat :=
          acctOrEmpty_eq_of_lookup eQ ▸ zQ
        obtain ⟨hU2, -, -, -, -⟩ := TypedLiqId.mode1_rest pf hi ts.frame feeRoom rest
        have victim {x : Ptr} (h : TypedKernelInvPfl.PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
            DirtyData b [0, 1, 2, 7] x :=
          let ⟨j, hj, mem, nj, lo, hi'⟩ := dirty_lift (pflFoot_inDirty b hnd accounts h)
          ⟨j, hj, List.mem_append_left [7] mem, nj, lo, hi'⟩
        refine ⟨[7], hU2.2.2.2.weaken fun x hx => hx.elim victim fun h => h.elim (victim ∘ Or.inl) fun h =>
            h.elim (victim ∘ Or.inr ∘ Or.inl) (TypedTradeWire2.span7_dirty b8 ts.canonical hz7),
          fun _ => List.mem_singleton.mp, fun j hj mem a ha hma => ?_,
          mode1Rest_qoracle pf ts.frame.pf rfl rfl rfl rfl hi feeRoom rest⟩
        obtain rfl := List.mem_singleton.mp mem
        have haEq : a = oQ := Option.some.inj (ha.symm.trans eQ)
        exact not_mkt_of_pflSize (haEq ▸ zQ) hma
      · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
        obtain ⟨-, -, tMem, -, -⟩ := TypedLiqId.mode0_id_frame_gsum pf hi side _ curSlot (feeRoom.mono (by omega)) hTail
        refine ⟨[], tMem.weaken fun x h => dirty_lift (pflFoot_inDirty b hnd accounts h), nofun, nofun,
          (IdK.run (mode0Phase_oracle_idk pf hi side _ curSlot)
            (fun _ => feeRoom.mono (by omega)) hTail).2⟩

end Percolator.Verify.TypedOracleFieldFrameTrade

#print axioms Percolator.Verify.TypedOracleFieldFrameTrade.keep_trade
#print axioms Percolator.Verify.TypedOracleFieldFrameTrade.keep_liquidate
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOracleFieldFrameTrade."
