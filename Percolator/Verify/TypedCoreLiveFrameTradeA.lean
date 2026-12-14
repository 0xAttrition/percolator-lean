import Percolator.Verify.TypedCoreLiveFrameVault
import Percolator.Verify.TypedCoreMarketIdTrade

/-!
Account-data framing for initialized foreign accounts and `Market.marketId` preservation
on live markets across the 4 CPI-free TradeAndLiqOps (`refreshLeg`, `clearDeadLeg`,
`claimResolved`, `trade`).
-/
namespace Percolator.Verify.TypedCoreLiveFrameTradeA

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedCoreMarketIdKernels Percolator.Verify.TypedCoreMarketIdLiq
open Percolator.Verify.TypedCoreMarketIdTrade Percolator.Verify.TypedCoreLiveFrameVault

private theorem pure_ite_bind' {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    [SvmPeel.PureOp a] [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right

private theorem core_mid_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) {s s' : SvmState}
    (hlo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeCore d m pL pS args s = .ok () s') : StackStep s s' 3368 ∧ KeepsMid m s s' :=
  let c := tradeCore_mid qf ⟨by omega, hHi⟩ h
  ⟨c.1.mono (by decide), c.2⟩

private theorem netted_mid_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) {s s' : SvmState}
    (hlo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeNettedCore d m pL pS args s = .ok () s') : StackStep s s' 3368 ∧ KeepsMid m s s' :=
  ⟨(TypedCoreLiveOpsDischarge.FinancialTrade.netted_top qf hlo hHi h).1,
    tradeNettedCore_mid qf ⟨hlo, hHi⟩ h⟩

private theorem dmp_coreOpFrames {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (u : DMPCtx c metas sg ix pid)
    (hFoot : MemStackOr (u.b.sPreCpi hCpi) post (PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (hMid : KeepsMid (u.b.dataPtr 1) (u.b.sPreCpi hCpi) post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  have hDirty : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    fun x hx => (hFoot x fun h => hx (h.imp_right (dmp_foot_dirty u))).trans
      (congrFun (u.b.sPreCpi_mem hCpi) x)
  let D : Pubkey → Prop := fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2
  have hAF := TypedSimpleWire.accountFrame_of_avoid u.b.hB hDirty
    (SlotsAvoid.of_dirtyDataSlots (b := u.b) (dirty := D) (slots := [0, 1, 2]) fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h0 | h1 | h2
      · exact Or.inl (congrArg u.b.key (Fin.ext h0))
      · exact Or.inr (Or.inl (congrArg u.b.key (Fin.ext h1)))
      · exact Or.inr (Or.inr (congrArg u.b.key (Fin.ext h2))))
  refine frames_of_dirty_owned hAF (fun _ h _ ha => ?_) fun k h m1 m2 h1 h2 l1 _ => ?_
  · rcases h with rfl | rfl | rfl
    · exact Option.some.inj (ha.symm.trans u.hD) ▸ u.ownD
    · exact Option.some.inj (ha.symm.trans u.hM) ▸ u.ownM
    · exact Option.some.inj (ha.symm.trans u.hP) ▸ u.ownP
  · rcases h with rfl | rfl | rfl
    · exact absurd (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans u.hD) ▸ u.szD)) (by decide)
    · have hEq1 : u.oM = m1 := Option.some.inj (u.hM.symm.trans h1)
      obtain ⟨m', hm', -, -, -, hR⟩ := Market.readBytes_commitTx u.b rfl hDirty (u.hnd 1) u.hM
        (Nat.le_of_eq u.szM.symm) u.wM
      have hEq2 : m2 = m' := Option.some.inj (h2.symm.trans hm')
      subst hEq2
      have hPre := Market.readBytes_eq_read_pre u.b (u.hnd 1)
        (TypedSimpleWire.acct_eq u.b u.hM ▸ Nat.le_of_eq u.szM.symm)
      have hR' : Market.readBytes m2.data = Market.read post (u.b.dataPtr 1) := hR
      have hPre' : Market.readBytes (u.b.acct 1).data = Market.read u.b.sPre (u.b.dataPtr 1) := hPre
      have hMem := dmp_mkt_mem (u.b.sPreCpi_mem hCpi) (u.b.dataPtr 1)
      change (Market.readBytes m2.data).marketId = (Market.readBytes m1.data).marketId
      rw [hR', hMid, hMem, ← hPre', TypedSimpleWire.acct_eq u.b u.hM, hEq1]
    · exact absurd (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans u.hP) ▸ u.szP)) (by decide)

private theorem refreshLeg_frames {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hRun : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  obtain ⟨u0, cert0⟩ := TypedCoreLiveOpsDischarge.refreshLeg_cert hB hRun
  unfold handleRefreshLeg at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, parse, h⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s1, chk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, r1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, r2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB parse chk r1 r2
  have pf := u.pf
  refine dmp_coreOpFrames u cert0.1 ?_
  svm_peel_step h
  obtain ⟨slot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have hR0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix pid hCpi
    (k := 96) (by omega)
  obtain ⟨hClkM, hClkS⟩ := o13_clock (hR0.mono (by omega)) hClk
  have qClk := KeepsMid.of_memStackOr pf.vm hClkM fun _ _ hF => hF
  have hSp : StackRoom sC (40 + 8 + 8) := hClkS.room_after (need := 40 + 8 + 8) hR0
  svm_peel_all h
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  rw [TypedLiqMode1.findLegLoop_pureM _ _ _ _ _ _ hFind] at h
  obtain ⟨hLt, h⟩ := SvmPeel.bind_require_ok h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (by simpa only [decide_eq_true_eq] using hLt)
  obtain ⟨_, sReq, hReq, h⟩ := (bind_ok_iff ..).mp h
  rw [TypedLiqMode1.legRequireMarket_pure _ _ _ _ _ _ hReq] at h
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
    · svm_peel_step h
      rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, sM, hk, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hk
        have qM := KeepsMid.of_memStackOr pf.vm hstep.2.1 fun _ _ hF => hF
        svm_peel_all h
        exact qClk.trans (qM.trans (probeTail_mid pf hi h))
    · svm_peel_step h
      obtain ⟨_, s4, hSet, hFree⟩ := (bind_ok_iff ..).mp h
      exact qClk.trans (((settleAndRefreshLeg_idk pf hi slot false).run (fun _ => hSp) hSet).2.trans
        ((idk_freeLeg pf hi).run (fun k => absurd k (by omega)) hFree).2)

private theorem clearDeadLeg_frames (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hRun : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    CoreOpFrames w.progId c (commitTx c metas sg post) := by
  obtain ⟨u0, -, -, -, -, cert0⟩ := TypedTradeWire1.handleClearDeadLeg_core_spec w hB hRun
  unfold handleClearDeadLeg at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, parse, h⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s1, chk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, r1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, r2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB parse chk r1 r2
  have pf := u.pf
  refine dmp_coreOpFrames u cert0.1 ?_
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
    (k := 2048) (by omega)
  svm_peel_step h
  obtain ⟨slot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hClkM, hClkS⟩ := o13_clock (room.mono (by omega)) hClk
  have qClk := KeepsMid.of_memStackOr pf.vm hClkM fun _ _ hF => hF
  svm_peel_all h
  obtain ⟨idx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  rw [TypedLiqMode1.findLegLoop_pureM _ _ _ _ _ _ hFind] at h
  obtain ⟨hLt, h⟩ := SvmPeel.bind_require_ok h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (by simpa only [decide_eq_true_eq] using hLt)
  obtain ⟨_, sReq, hReq, h⟩ := (bind_ok_iff ..).mp h
  rw [TypedLiqMode1.legRequireMarket_pure _ _ _ _ _ _ hReq] at h
  svm_peel_all h
  obtain ⟨_, sSet, hSet, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stS, qS⟩ := (settleAndRefreshLeg_idk pf hi slot true).run
    (fun _ => o13_room room hClkS (by omega)) hSet
  obtain ⟨sFr, hFrM, hFrS, hRest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO)
    (mkt := u.b.slotPtr 1) (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr) (curSlot := slot)
    (o13_room room (hClkS.trans stS) (by omega)) h
  have qFr := KeepsMid.of_memStackOr pf.vm hFrM fun _ _ hF => hF
  exact ((qClk.trans qS).trans qFr).trans
    (clearTail_mid pf hi (o13_room room ((hClkS.trans stS).trans hFrS) (by omega)) hRest)
private theorem claimResolved_frames (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hRun : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    CoreOpFrames w.progId c (commitTx c metas sg post) := by
  obtain ⟨u0, cert0⟩ := TypedTradeWire1.handleClaimResolved_cert w hB hRun
  unfold handleClaimResolved at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, parse, h⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s1, chk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, r1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, r2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB parse chk r1 r2
  have pf := u.pf
  refine dmp_coreOpFrames u cert0.1 ?_
  svm_peel_all h
  obtain ⟨idx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  rw [TypedLiqMode1.findLegLoop_pureM _ _ _ _ _ _ hFind] at h
  obtain ⟨hLt, h⟩ := SvmPeel.bind_require_ok h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (by simpa only [decide_eq_true_eq] using hLt)
  obtain ⟨_, sReq, hReq, h⟩ := (bind_ok_iff ..).mp h
  rw [TypedLiqMode1.legRequireMarket_pure _ _ _ _ _ _ hReq] at h
  svm_peel_all h
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  · svm_peel_step h
    exact claimTail_mid pf hi h
  · obtain ⟨pay, st, hPay, h⟩ := (bind_ok_iff ..).mp h
    have hSp := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
      (k := 8) (by omega)
    exact (KeepsMid.of_memStackOr pf.vm (mulDiv64_step hSp hPay).2.2.2.1 fun _ _ hF => hF).trans
      (claimTail_mid pf hi h)

private theorem trade_frames (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    CoreOpFrames w.progId c (commitTx c metas sg post) := by
  obtain ⟨len, k, dex, market, left, right, body⟩ := handleTrade_core_spec w hB hRun
  let b := fullBundle hB w.progId
  have hMem : MemStackOr b.sPre post (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex market left right)
  let D : Pubkey → Prop := fun key =>
    key = b.key ⟨0, by omega⟩ ∨ key = b.key ⟨1, by omega⟩ ∨
    key = b.key ⟨2, by omega⟩ ∨ key = b.key ⟨4, by omega⟩
  have hAF := TypedSimpleWire.accountFrame_of_avoid hB hMem
    (SlotsAvoid.of_dirtyDataSlots (b := b) (dirty := D) (slots := [0, 1, 2, 4]) fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h0 | h1 | h2 | h4
      · exact Or.inl (congrArg b.key (Fin.ext h0))
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext h1)))
      · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext h2))))
      · exact Or.inr (Or.inr (Or.inr (congrArg b.key (Fin.ext h4)))))
  have qf := TypedCoreLiveOpsDischarge.FinancialTrade.owned_quad dex market left right
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hMid : KeepsMid (b.dataPtr 1) (b.sPreCpi hCpi) post := by
    change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () post at hRun
    unfold handleTrade at hRun
    obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
    unfold TradePrefixAccs.unpack at unpack
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
    obtain ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
    svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
    obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
    obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
    svm_symexec hRun 12
    svm_peel_body hRun with guards
    obtain ⟨_, hRun⟩ := pure_ite_bind' hRun
    have hLo : 3456 ≤ (b.sPreCpi hCpi).stackSp.toNat := (by decide : 3456 ≤ STACK_MEM_HI.toNat)
    have hHi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
    have qf' : QuadFrame (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 2))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 4)) := qf
    have qfS := qf'.swap
    svm_symexec +split hRun using [core_mid_top, netted_mid_top]
    all_goals
      have mem0 : SymExec.MemBelowSpOr (b.sPreCpi hCpi) s₁₅ (fun _ => False) := by svm_frame_close
      have q0 := KeepsMid.of_memStackOr qf'.pfL.vm (mem0.to_memStackOr hHi) fun _ _ hF => hF
      first
        | exact q0.trans htradeCore_1
        | exact q0.trans htradeNettedCore_1
  refine frames_of_dirty_owned hAF (fun _ h _ ha => ?_) fun k h m1 m2 h1 h2 l1 _ => ?_
  · rcases h with rfl | rfl | rfl | rfl
    · exact Option.some.inj (ha.symm.trans dex.old) ▸ dex.is.1
    · exact Option.some.inj (ha.symm.trans market.old) ▸ market.is.1
    · exact Option.some.inj (ha.symm.trans left.old) ▸ left.is.1
    · exact Option.some.inj (ha.symm.trans right.old) ▸ right.is.1
  · rcases h with rfl | rfl | rfl | rfl
    · exact absurd (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans dex.old) ▸ dex.is.2.1)) (by decide)
    · have hEq1 : b.acct ⟨1, by omega⟩ = m1 := Option.some.inj (market.old.symm.trans h1)
      obtain ⟨m', hm', -, -, -, hR⟩ := Market.readBytes_commitTx b rfl hMem market.nd market.old
        market.fits market.wr
      have hEq2 : m2 = m' := Option.some.inj (h2.symm.trans hm')
      subst hEq2
      have hPre := Market.readBytes_eq_read_pre b market.nd market.fits
      have hMemEq := dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)
      change (Market.readBytes m2.data).marketId = (Market.readBytes m1.data).marketId
      rw [hR, hMid, hMemEq, ← hPre, hEq1]
    · exact absurd (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans left.old) ▸ left.is.2.1)) (by decide)
    · exact absurd (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans right.old) ▸ right.is.2.1)) (by decide)

/-- All 4 CPI-free TradeAndLiqOps satisfy `CoreOpFrames`. -/
theorem cpiFreeTrade_coreOpFrames (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (op : LiveOp) (hScope : op ∈ [.refreshLeg, .clearDeadLeg, .claimResolved, .trade])
    (hB : AgaveTxBounds c metas sg ix)
    (hRun : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    CoreOpFrames w.progId c (commitTx c metas sg post) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hScope
  rcases hScope with rfl | rfl | rfl | rfl
  · exact refreshLeg_frames hB hRun
  · exact clearDeadLeg_frames w hB hRun
  · exact claimResolved_frames w hB hRun
  · exact trade_frames w hB hRun

#print axioms cpiFreeTrade_coreOpFrames
end Percolator.Verify.TypedCoreLiveFrameTradeA
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreLiveFrameTradeA."
