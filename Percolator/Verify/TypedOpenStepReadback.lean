import Percolator.Verify.TypedOpenStepMatcherLoop

namespace Percolator.Verify.TypedOpenStepReadback
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepMatcherLoop

theorem pre_portfolio_snap {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) (hFit : PflOff.size.toNat ≤ (b.acct i).data.size) :
    PortfolioSnap.ofAcct (b.acct i) = PortfolioSnap.ofState b.sPre (b.dataPtr i.val) := by
  have hFit' : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size := by
    simpa only [portfolioLayout_totalSize] using hFit
  obtain ⟨hHdr, hLegs, _⟩ := portfolioLayout.readBytes_pre b nd hFit'
  have hHdr' : pflOf (b.acct i) = PortfolioHeader.read b.sPre (b.dataPtr i.val) := hHdr
  have hLegs' : ∀ j : Nat, j < 8 →
      legOf (b.acct i) j = Leg.read b.sPre (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := hLegs
  have hLegsFun : (fun j : Fin 8 => legOf (b.acct i) j.val) =
      (fun j : Fin 8 => Leg.read b.sPre (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j.val))) :=
    funext fun j => hLegs' j.val j.isLt
  unfold PortfolioSnap.ofAcct PortfolioSnap.ofState
  rw [hHdr', hLegsFun]

theorem commit_portfolio_snap {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} {sPost : SvmState}
    (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true)
    (hFit : PflOff.size.toNat ≤ (b.acct i).data.size)
    (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) :
    ∃ a : ChainAcct,
      (commitTx c metas signers sPost).accts (b.key i) = some a ∧
      PortfolioSnap.ofAcct a = PortfolioSnap.ofState sPost (b.dataPtr i.val) ∧
      (PortfolioInactiveZeroPnl a ↔ InactiveLegsZeroPnl sPost (b.dataPtr i.val)) := by
  have hFit' : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size := by
    simpa only [portfolioLayout_totalSize] using hFit
  have hr := (TxCommitFrame.readback_of_header ⟨nd, wr⟩ hHdr).1
  obtain ⟨hPost, hLegs⟩ := hr.readArray portfolioLayout hFit'
  have hPost' : pflOf _ = PortfolioHeader.read sPost (b.dataPtr i.val) := hPost
  have hLegs' : ∀ j : Nat, j < 8 →
      legOf _ j = Leg.read sPost (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := hLegs
  have hLegsFun : (fun j : Fin 8 => legOf _ j.val) =
      (fun j : Fin 8 => Leg.read sPost (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j.val))) :=
    funext fun j => hLegs' j.val j.isLt
  refine ⟨_, hr.lookup, ?_, PortfolioInactiveZeroPnl.iff_state fun j => hLegs' j.val j.isLt⟩
  unfold PortfolioSnap.ofAcct PortfolioSnap.ofState
  rw [hPost', hLegsFun]

theorem pre_portfolio_read {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) (hFit : PflOff.size.toNat ≤ (b.acct i).data.size) :
    pflOf (b.acct i) = PortfolioHeader.read b.sPre (b.dataPtr i.val) ∧
    (∀ j : Nat, j < 8 → legOf (b.acct i) j = Leg.read b.sPre (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j))) ∧
    portfolioEquity (b.acct i) = portfolioEquityState b.sPre (b.dataPtr i.val) ∧
    (∀ j : Nat, j < 8 → legEquity (b.acct i) j = legEquityState b.sPre (b.dataPtr i.val) (UInt64.ofNat j)) ∧
    (PortfolioInactiveZeroPnl (b.acct i) ↔ InactiveLegsZeroPnl b.sPre (b.dataPtr i.val)) := by
  have hFit' : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size := by
    simpa only [portfolioLayout_totalSize] using hFit
  obtain ⟨hHdr, hLegs, _⟩ := portfolioLayout.readBytes_pre b nd hFit'
  have hHdr' : pflOf (b.acct i) = PortfolioHeader.read b.sPre (b.dataPtr i.val) := hHdr
  have hLegs' : ∀ j : Nat, j < 8 →
      legOf (b.acct i) j = Leg.read b.sPre (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := hLegs
  refine ⟨hHdr', hLegs', portfolioEquity_of_read hHdr' hLegs', fun j hj => ?_,
    PortfolioInactiveZeroPnl.iff_state fun j => hLegs' j.val j.isLt⟩
  unfold legEquity legEquityState
  rw [hHdr', hLegs' j hj]

theorem commit_portfolio_read {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} {sPost : SvmState}
    (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true)
    (hFit : PflOff.size.toNat ≤ (b.acct i).data.size)
    (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) :
    ∃ a : ChainAcct,
      (commitTx c metas signers sPost).accts (b.key i) = some a ∧
      a.owner = (b.acct i).owner ∧ a.data.size = (b.acct i).data.size ∧
      pflOf a = PortfolioHeader.read sPost (b.dataPtr i.val) ∧
      (∀ j : Nat, j < 8 → legOf a j = Leg.read sPost (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j))) ∧
      portfolioEquity a = portfolioEquityState sPost (b.dataPtr i.val) ∧
      (∀ j : Nat, j < 8 → legEquity a j = legEquityState sPost (b.dataPtr i.val) (UInt64.ofNat j)) ∧
      (PortfolioInactiveZeroPnl a ↔ InactiveLegsZeroPnl sPost (b.dataPtr i.val)) := by
  have hFit' : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size := by
    simpa only [portfolioLayout_totalSize] using hFit
  have hr := (TxCommitFrame.readback_of_header ⟨nd, wr⟩ hHdr).1
  obtain ⟨hPost, hLegs⟩ := hr.readArray portfolioLayout hFit'
  have hPost' : pflOf _ = PortfolioHeader.read sPost (b.dataPtr i.val) := hPost
  have hLegs' : ∀ j : Nat, j < 8 →
      legOf _ j = Leg.read sPost (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := hLegs
  refine ⟨_, hr.lookup, hr.owner_eq, hr.data_size_eq, hPost', hLegs',
    portfolioEquity_of_read hPost' hLegs', fun j hj => ?_,
    PortfolioInactiveZeroPnl.iff_state fun j => hLegs' j.val j.isLt⟩
  unfold legEquity legEquityState
  rw [hPost', hLegs' j hj]

theorem pre_market_read {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) (hFit : Market.size.toNat ≤ (b.acct i).data.size) :
    mktOf (b.acct i) = Market.read b.sPre (b.dataPtr i.val) :=
  Market.readBytes_eq_read_pre b nd hFit

theorem signed_slot_ne_open
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {n : Nat}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (hNoSign : ownerKey ∉ signers) (b : TxSlotBundle c metas signers ix w.progId n)
    {i authority : Fin n} (portfolio : Owned b i PflOff.size MAGIC_PORTFOLIO)
    (nd : b.nonDup authority = true)
    (owner : (PortfolioHeader.read b.sPre (b.dataPtr i.val)).owner =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr authority.val)))
    (signed : b.sPre.readU8 (b.slotPtr authority.val + ABI.accIsSignerOffset) ≠ 0) :
    b.key i ≠ pKey := by
  obtain ⟨a, lookup, _, _, own⟩ := hOpen
  have hdr := PortfolioHeader.readBytes_eq_read_pre b portfolio.nd
    (Nat.le_trans (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) portfolio.fits)
  intro eq
  have same := Option.some.inj (portfolio.old.symm.trans (eq ▸ lookup))
  have authorityEq := (congrArg PortfolioHeader.owner hdr).trans (owner.trans (b.lift_read_keyPtr nd))
  change (pflOf (b.acct i)).owner = b.key authority at authorityEq
  rw [same, own] at authorityEq
  exact hNoSign (authorityEq.symm ▸ (b.slot_info nd).2.2.2.2.2.2.2.1.mp signed)

theorem sized_slot_ne_open {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid dexKey ownerKey pKey : Pubkey} {n : Nat} {pre : ChainAcct}
    (hOpen : OpenPortfolioAt pid dexKey ownerKey c pKey) (lookup : c.accts pKey = some pre)
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} {size : UInt64} {magic : UInt32}
    (slot : Owned b i size magic) (ne : size.toNat ≠ portfolioLayout.totalSize.toNat) :
    b.key i ≠ pKey := by
  obtain ⟨old, oldLookup, live, _⟩ := hOpen
  cases Option.some.inj (oldLookup.symm.trans lookup)
  intro eq
  have same := Option.some.inj (slot.old.symm.trans (eq ▸ lookup))
  exact ne (slot.is.2.1.symm.trans (same ▸ live.2.1))

theorem handleTrade_unsigned_stutter
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {sPost : SvmState}
    {hCpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    (commitTx c metas signers sPost).accts pKey = some pre := by
  obtain ⟨len, _, dex, market, left, right, body⟩ := handleTrade_core_spec w hB hRun
  let b := fullBundle hB w.progId
  have hUnp := hRun
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hUnp
  unfold handleTrade at hUnp
  obtain ⟨accs, _, unpack, hUnp⟩ := (bind_ok_iff ..).mp hUnp
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, idx, hidx, _, rfl, ndx, _⟩ :=
    resolveDup_txAccSpecs_ok (s := b.sPreCpi hCpi) (progId := w.progId)
      (k := 5) (prev := 3) hB rfl (by omega) (by omega) dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hUnp 12
  svm_peel_body hUnp with guards
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPreCpi hCpi)
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have nd3 := canonical ⟨3, by omega⟩ hreq_3
  have ndIdx : b.nonDup ⟨idx, hidx⟩ = true := by
    change !((txAccSpecs c metas signers)[idx]'_).isDup = true
    rw [ndx]
    rfl
  rw [TypedTradeWire1.dmp_hdr_mem (b.sPreCpi_mem hCpi), TypedTradeWire1.dmp_rp_mem (b.sPreCpi_mem hCpi)]
    at hkey_3 hkey_4
  rw [b.sPreCpi_readU8] at hrequireSigner hrequireSigner_1
  have nl := signed_slot_ne_open hOpen hNoSign b left nd3 hkey_3 hrequireSigner
  have nr := signed_slot_ne_open hOpen hNoSign b right ndIdx hkey_4 hrequireSigner_1
  have frame := (body.frame.to_memStackOr (Nat.le_refl _)).weaken fun x hx =>
    dataSlots_wall dex market left right x hx
  have unchanged := b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken (fun _ => b.inDirtyDataSlots_sub_inDirtySlots))
    (fun i _ same mem => by
      have choices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using mem
      rcases choices with c0 | c1 | c2 | c4
      · exact sized_slot_ne_open hOpen lookup b dex (by decide) ((Fin.ext c0 : i = ⟨0, by omega⟩) ▸ same)
      · exact sized_slot_ne_open hOpen lookup b market (by decide) ((Fin.ext c1 : i = ⟨1, by omega⟩) ▸ same)
      · exact nl ((Fin.ext c2 : i = ⟨2, by omega⟩) ▸ same)
      · exact nr ((Fin.ext c4 : i = ⟨4, by omega⟩) ▸ same))
    (fun missing => by simp [lookup] at missing)
  exact unchanged.trans lookup

private theorem setupClock {α : Type} {k : UInt64 → SolanaM α} {s s' : SvmState} {r : α}
    (room : StackRoom s 41) (h : (Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have run := (kernelClock_iff ..).mp clock
  exact ⟨mid, SvmMetaPres.getClockSlot.cpiHandler run, SvmMetaPres.getClockSlot.callerProgramId run,
    ⟨mem, stack.2, slotEq⟩, stack, rest⟩

theorem matcherSetup_eq {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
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
  svm_symexec h using [setupClock]
  have hsp : s₁₆.stackSp = ctxBuf ∧ s₁₆.cpiHandler = s₁.cpiHandler := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨mktArr, reqBuf, ctxBuf, s₁₆, h, hsp.1, hsp.2.trans hgetClockSlot,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · rw [← hSp]
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals try svm_frame_close
  all_goals
    have e2 : s₂.stackSp.toNat = mktArr.toNat := congrArg (fun t => t.stackSp.toNat) hs₂
    have e3 : s₃.stackSp.toNat = reqBuf.toNat := congrArg (fun t => t.stackSp.toNat) hs₃
    have h1 := hSp ▸ hF₁.spLe
    have h2 := hstack.1
    rw [hsp.1, hSp] at h2
    omega

theorem matcherTail_eq {α : Type} {s t : SvmState} {r : α} {mc seq a0 mktArr k a3 a4 b0 ctxBuf : Ptr}
    {f : Ptr → SolanaM α} (hRoom : StackRoom s 80) (hCtx : s.stackSp.toNat + 256 = ctxBuf.toNat)
    (hHi : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (h : (do
      validateMatcherHeader mc seq
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 a0
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 k
      storeU64 freshCtx 24 a3
      storeU64 freshCtx 32 a4
      let argsBuf ← stackAlloc 40
      storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 b0
      storeU64 ctxBuf 8 mktArr
      storeU64 ctxBuf 16 mc
      storeU64 ctxBuf 24 k
      storeU64 ctxBuf 32 argsBuf
      f argsBuf) s = .ok r t) :
    ∃ argsBuf u, f argsBuf u = .ok r t ∧ u.stackSp.toNat = argsBuf.toNat ∧ argsBuf.toNat + 336 = ctxBuf.toNat ∧
      TypedTradeWire3.MemBelowBoundOr (ctxBuf.toNat + 40) s u (fun _ => False) ∧
      u.readU64 (ctxBuf + 0) = b0 ∧ u.readU64 (ctxBuf + 8) = mktArr ∧
      u.readU64 (ctxBuf + 24) = k ∧ u.readU64 (ctxBuf + 32) = argsBuf := by
  svm_symexec h using [validateMatcherHeader]
  have hSp : s₁₃.stackSp = argsBuf ∧ s₆.stackSp.toNat = freshCtx.toNat := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨argsBuf, s₁₃, h, by rw [hSp.1], by omega, ?_, ?_, ?_, ?_, ?_⟩
  · change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals svm_frame_close

#print axioms pre_portfolio_read
#print axioms commit_portfolio_read
#print axioms pre_market_read
#print axioms handleTrade_unsigned_stutter
#print axioms matcherSetup_eq
#print axioms matcherTail_eq
end Percolator.Verify.TypedOpenStepReadback

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepReadback."
