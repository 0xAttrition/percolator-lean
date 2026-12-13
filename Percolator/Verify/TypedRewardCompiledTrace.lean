import Percolator.Verify.TypedRewardTraceInv

/-!
Compiled initialization, settlement, and claim accounting discharge.

Settlement preserves epoch accounting words using its actual stores, independently of the
coarse whole-account footprint. Trace constructors contain no accounting-effect certificates.
Start and bid effect extraction remains open, so the trace currently covers initialization,
settlement, claims, transaction rollback, slot ticks, and unsolicited SPL donations.
-/
namespace Percolator.Verify.TypedRewardCompiledTrace

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedReduceOnlyForwardStep
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardModuleSpecs
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardClaimTail

/-- The actual handler selected by the compiled five-opcode dispatcher. -/
def compiledHandler (op : UInt8) (input : Ptr) : SolanaM Unit :=
  if op == 0 then handleInitReward input
  else if op == 1 then handleStartEpoch input
  else if op == 2 then handleSubmitBid input
  else if op == 3 then handleSettleEpoch input
  else if op == 4 then handleClaimQuote input
  else SolanaM.fail PErr.invalidInstruction

theorem dispatch_eq_compiledHandler {input : Ptr} {s : SvmState} {cfg : AccountView}
    {op : UInt8} (entry : DispatchAt input s cfg op) :
    RewardModule.dispatch input s = compiledHandler op input s := by
  unfold RewardModule.dispatch
  simp only [Bind.bind, SolanaM.bind, entry.parse]
  simp [SolanaM.require, entry.len, loadU8, rawLoadU8, SolanaM.pure,
    entry.op, compiledHandler]

theorem compiled_init_iff {input : Ptr} {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt input s cfg 0) :
    RewardModule.dispatch input s = .ok () t ↔ handleInitReward input s = .ok () t := by
  rw [dispatch_eq_compiledHandler entry]
  rfl

theorem compiled_start_iff {input : Ptr} {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt input s cfg 1) :
    RewardModule.dispatch input s = .ok () t ↔ handleStartEpoch input s = .ok () t := by
  rw [dispatch_eq_compiledHandler entry]
  rfl

theorem compiled_bid_iff {input : Ptr} {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt input s cfg 2) :
    RewardModule.dispatch input s = .ok () t ↔ handleSubmitBid input s = .ok () t := by
  rw [dispatch_eq_compiledHandler entry]
  rfl

theorem compiled_settle_iff {input : Ptr} {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt input s cfg 3) :
    RewardModule.dispatch input s = .ok () t ↔ handleSettleEpoch input s = .ok () t := by
  rw [dispatch_eq_compiledHandler entry]
  rfl

theorem compiled_claim_iff {input : Ptr} {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt input s cfg 4) :
    RewardModule.dispatch input s = .ok () t ↔ handleClaimQuote input s = .ok () t := by
  rw [dispatch_eq_compiledHandler entry]
  rfl

/-- Address conditions used by the existing initialization stamp theorem. -/
structure InitGeometry (cfg perc dex mkt : AccountView) : Prop where
  room : cfg.dataPtr.toNat + 400 < 2 ^ 64
  percDisjoint : spansDisjoint cfg.dataPtr 400 perc.keyPtr 32
  dexDisjoint : spansDisjoint cfg.dataPtr 400 dex.keyPtr 32
  mktDisjoint : spansDisjoint cfg.dataPtr 400 mkt.keyPtr 32
  percAccount : ACC_MEM_LO.toNat ≤ perc.keyPtr.toNat
  dexAccount : ACC_MEM_LO.toNat ≤ dex.keyPtr.toNat
  mktAccount : ACC_MEM_LO.toNat ≤ mkt.keyPtr.toNat
  percFits : perc.keyPtr.toNat + 32 ≤ 2 ^ 64
  dexFits : dex.keyPtr.toNat + 32 ≤ 2 ^ 64
  mktFits : mkt.keyPtr.toNat + 32 ≤ 2 ^ 64

/-- Initialization's three accounting zeros are derived from the compiled handler stamp. -/
theorem initStamp_effect {s t : SvmState} {l : Layout}
    {dex mkt perc pda qm : AccountView} {ix : LeanSVM.ByteSlice}
    (stamp : InitStamp s t l.cfg dex mkt perc pda qm ix)
    (geo : InitGeometry l.cfg perc dex mkt) : InitEffect l t := by
  rcases stamp with ⟨_, _, _, _, _, _, _, _, _, stamp⟩
  have fields := stamp geo.room geo.percDisjoint geo.dexDisjoint geo.mktDisjoint
    geo.percAccount geo.dexAccount geo.mktAccount geo.percFits geo.dexFits geo.mktFits
  rcases fields with ⟨_, _, _, _, _, _, active, rollover, pending, _, _⟩
  exact ⟨active, rollover, pending⟩

/-- Fresh initialization supplies the invariant, without assuming any accounting postcondition. -/
theorem compiled_init_establishes_inv {input : Ptr} {s t : SvmState} {l : Layout}
    (entry : DispatchAt input s l.cfg 0)
    (room : StackRoom s 144)
    (run : RewardModule.dispatch input s = .ok () t) :
    s.readU32 (l.cfg.dataPtr + 0) = 0 ∧
      ∃ dex mkt perc pda qm ix,
        ix = entry.ix ∧ InitStamp s t l.cfg dex mkt perc pda qm ix ∧
        (InitGeometry l.cfg perc dex mkt → RewardTraceInv l.init t) := by
  have handler := (compiled_init_iff entry).mp run
  obtain ⟨n, cfg, dex, mkt, perc, pda, qm, pid, ix, parse, _, _, _, fresh, stamp⟩ :=
    rewardModule_init_pins_authorities input s t room.1 room.2 handler
  have same := entry.parse.symm.trans parse
  cases same
  exact ⟨fresh, dex, mkt, perc, pda, qm, entry.ix, rfl, stamp,
    fun geo => init_preserves (initStamp_effect stamp geo)⟩

/-- An already initialized cfg cannot produce a successful opcode-zero dispatch. -/
theorem compiled_init_rejects_initialized {input : Ptr} {s : SvmState} {l : Layout}
    (entry : DispatchAt input s l.cfg 0) (room : StackRoom s 144)
    (initialized : s.readU32 (l.cfg.dataPtr + 0) ≠ 0) :
    ∃ code failed, RewardModule.dispatch input s = .err code failed := by
  cases run : RewardModule.dispatch input s with
  | ok value t =>
    cases value
    exact (initialized (compiled_init_establishes_inv entry room run).1).elim
  | err code failed => exact ⟨code, failed, rfl⟩

/-- Transaction rollback retains the original invariant even when execution changed a failed state. -/
theorem compiled_revert_preserves_inv {input : Ptr} {s failed : SvmState} {l : Layout}
    {code : UInt64} (h : RewardTraceInv l s)
    (run : RewardModule.dispatch input s = .err code failed) :
    RewardChainStep l s l s ∧ RewardTraceInv l s :=
  ⟨.revert input code run, rewardChainStep_preserves_inv h (.revert input code run)⟩

theorem compiled_initialized_preserves_inv {input : Ptr} {s : SvmState} {l : Layout}
    (h : RewardTraceInv l s) (entry : DispatchAt input s l.cfg 0) (room : StackRoom s 144)
    (initialized : s.readU32 (l.cfg.dataPtr + 0) ≠ 0) :
    ∃ code failed, RewardModule.dispatch input s = .err code failed ∧ RewardTraceInv l s := by
  obtain ⟨code, failed, run⟩ := compiled_init_rejects_initialized entry room initialized
  exact ⟨code, failed, run, (compiled_revert_preserves_inv h run).2⟩

/-- Invalid opcodes reject and are the identity after transaction rollback. -/
theorem compiled_invalid_preserves_inv {input : Ptr} {s : SvmState} {l : Layout}
    {n : UInt64} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (h : RewardTraceInv l s)
    (parse : parseIxOnly input s = .ok (n, l.cfg, ix, pid) s)
    (len : decide (ix.len ≥ 1) = true) (op : 5 ≤ (s.readU8 ix.ptr).toNat) :
    RewardModule.dispatch input s = .err PErr.invalidInstruction s ∧ RewardTraceInv l s := by
  have run := reward_dispatch_rejects_ge_five parse len op
  exact ⟨run, (compiled_revert_preserves_inv h run).2⟩

/-- A read lies outside the possible write footprint and does not wrap. -/
structure ReadOutside (W : Ptr → Prop) (p : Ptr) (size : Nat) : Prop where
  fits : p.toNat + size ≤ 2 ^ 64
  disjoint : ∀ x, Sp p size x → ¬ W x

theorem ReadOutside.read64 {W : Ptr → Prop} {p : Ptr} {s t : SvmState}
    (geo : ReadOutside W p 8) (frame : ∀ x, ¬ W x → t.mem x = s.mem x) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_mem_agree geo.fits fun x hx => frame x (geo.disjoint x hx)

/-- Pre-state address separation for every field represented by `readEpoch`. -/
structure EpochReadsOutside (W : Ptr → Prop) (ep : AccountView) (rs : List AccountView) : Prop where
  pot : ReadOutside W (ep.dataPtr + EpochOff.quotePot) 8
  total : ReadOutside W (ep.dataPtr + EpochOff.totalBids) 8
  virt : ReadOutside W (ep.dataPtr + EpochOff.virtBids) 8
  paid : ReadOutside W (ep.dataPtr + EpochOff.quotePaid) 8
  claimedBids : ReadOutside W (ep.dataPtr + EpochOff.claimedBids) 8
  claimedQuote : ReadOutside W (ep.dataPtr + EpochOff.claimedQuote) 8
  receipts : ∀ r ∈ rs, ReadOutside W (r.dataPtr + BidOff.amount) 8

theorem EpochReadsOutside.epoch_eq {W : Ptr → Prop} {ep : AccountView}
    {rs : List AccountView} {s t : SvmState} (geo : EpochReadsOutside W ep rs)
    (frame : ∀ x, ¬ W x → t.mem x = s.mem x) : readEpoch t ep rs = readEpoch s ep rs := by
  have receipts : rs.map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat) =
      rs.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat) := by
    apply List.map_congr_left
    intro r hr
    rw [(geo.receipts r hr).read64 frame]
  unfold readEpoch
  rw [geo.pot.read64 frame, geo.total.read64 frame, geo.virt.read64 frame,
    geo.paid.read64 frame, geo.claimedBids.read64 frame, geo.claimedQuote.read64 frame, receipts]

/-- The two ranges of epoch accounting words that settlement never writes. -/
abbrev PreservedEpochField (off : UInt64) : Prop :=
  (48 ≤ off.toNat ∧ off.toNat + 8 ≤ 72) ∨ (96 ≤ off.toNat ∧ off.toNat + 8 ≤ 112)

theorem settleWrites_preserves_epoch_field (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState) (W : Ptr → Prop)
    (qPot qp tot _virt r off : UInt64)
    (field : (48 ≤ off.toNat ∧ off.toNat + 8 ≤ 72) ∨
      (96 ≤ off.toNat ∧ off.toNat + 8 ≤ 112))
    (hFrW1 : FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x) :
    (settleWrites cfg ep t z1 qPot qp tot r).readU64 (ep.dataPtr + off) =
    t.readU64 (ep.dataPtr + off) := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ : (ep.dataPtr + off).toNat = ep.toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), dEp]
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  unfold settleWrites
  have h8eq : (z1.writeU8 (ep.dataPtr + EpochOff.settled) 1).readU64
      (ep.dataPtr + off) =
      z1.readU64 (ep.dataPtr + off) :=
    readU64_eq_of_mem_agree (by omega) fun x hx =>
      mem_writeU8_outside _ _ _ _ (by
        unfold inSpanNat at hx
        unfold inSpan
        omega)
  rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    h8eq]
  exact hFrW1.rd64 _ (by omega) (by
    intro x hx h
    rcases h with h | h
    · exact hWep x (by unfold Sp at hx ⊢
                       omega) h
    · unfold Sp at hx
      omega)

/-- The handler's epoch stores preserve the pot, virtual and real bids, and both claim counters. -/
def FineSettlePost (cfg ep esc tm sink : AccountView) (s t : SvmState) : Prop :=
  SettlePost cfg ep esc tm sink s t ∧
    ∀ off, PreservedEpochField off →
      t.readU64 (ep.dataPtr + off) = s.readU64 (ep.dataPtr + off)

theorem settleTail2_succeeds_fine (cfg ep esc tm tp au sink : AccountView)
    (epId qPot tot virt qp : UInt64) (t z : SvmState) (W : Ptr → Prop)
    (G : GeoS cfg ep au esc tm tp sink) (hFr : FrW t z W)
    (hWsub : ∀ x, W x → Wsettle cfg ep esc tm sink x)
    (hWcfg : ∀ x, Sp cfg.dataPtr 400 x → ¬ W x)
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x)
    (room8 : StackRoom z 8)
    (hQp : qPot = t.readU64 (ep.dataPtr + EpochOff.quotePot))
    (hTot : tot = t.readU64 (ep.dataPtr + EpochOff.totalBids))
    (hVirt : virt = t.readU64 (ep.dataPtr + EpochOff.virtBids))
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hLe : qp.toNat ≤ qPot.toNat)
    (hVirt3 : virt.toNat + 3 < 2 ^ 64)
    (rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot.toNat - qp.toNat) < 2 ^ 64)
    (pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64) :
    ∃ u, settleTail2 cfg ep epId qPot tot virt qp z = .ok () u ∧
      FineSettlePost cfg ep esc tm sink t u := by
  obtain ⟨u, hrun, r, z1, rfl, hrNat, hFrW1, hFrFin⟩ :=
    settleTail2_run cfg ep esc tm tp au sink epId qPot tot virt qp t z W G hFr hWsub hWcfg
      room8 hQp hTot hVirt hqp hLe hVirt3 rollFit pendFit
  have hQN : qPot.toNat = (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat :=
    congrArg UInt64.toNat hQp
  have hTN : tot.toNat = (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat :=
    congrArg UInt64.toNat hTot
  have hVN : virt.toNat = (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat :=
    congrArg UInt64.toNat hVirt
  have hRollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot - qp).toNat < 2 ^ 64 := by
    rw [u64_sub_toNat_noWrap hLe]
    exact rollFit
  refine ⟨_, hrun, (settlePost_of_writes cfg ep esc tm tp au sink G t z1 W qPot qp tot virt r
    hFrW1 hWep hLe hqp hQN hTN hVN hrNat hRollFit pendFit hFrFin).logs, ?_⟩
  intro off field
  exact settleWrites_preserves_epoch_field cfg ep esc tm tp au sink G t z1 W
    qPot qp tot virt r off field hFrW1 hWep


theorem settleSink_finish_fine (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t w : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink) (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hw : FrW t w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
      transferBalanceWrites esc sink x) ∧ StackRoom w 8) :
    ∃ u, settleTail2 cfg ep (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r w = .ok () u ∧
      FineSettlePost cfg ep esc tm sink t u := by
  have hG : GeoS cfg ep au esc tm tp sink := G
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have c64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have dCfg := hdp.dCfg
  have dEp := hdp.dEp
  have dEsc := hdp.dEsc
  have dSink := hdp.dSink
  have dEsc64 := hdp.dEsc64
  have dEscB := hdp.dEscB
  have dSinkB := hdp.dSinkB
  have h64n : (64 : UInt64).toNat = 64 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  refine settleTail2_succeeds_fine cfg ep esc tm tp au sink _ _ _ _ _ t w _ hG hw.1 ?_ ?_ ?_
    hw.2 rfl rfl rfl hrNat ?_ I.virt3 ?_ ?_
  · intro x hx
    rcases hx with h | h
    · exact Or.inl h
    · simp only [transferBalanceWrites, inSpan] at h
      rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by
          unfold Sp at ⊢
          omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
          unfold Sp at ⊢
          omega)))))
  · intro x hx h
    rcases h with h | h
    · unfold Sp at hx
      omega
    · simp only [transferBalanceWrites, inSpan] at h
      unfold Sp at hx
      rcases h with h | h
      · omega
      · omega
  · intro x hx h
    rcases h with h | h
    · unfold Sp at hx
      omega
    · simp only [transferBalanceWrites, inSpan] at h
      unfold Sp at hx
      rcases h with h | h
      · omega
      · omega
  · rw [hrNat]
    exact (epochQuotePaid_le_pot _ _ _).1
  · rw [hrNat]
    exact I.rollFit
  · rw [hrNat]
    exact I.pendFit


theorem settleSink_succeeds_fine (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hbN : t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0)
    (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ∃ u, settleSinkProg n cfg ep esc tm tp au sink
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧
      FineSettlePost cfg ep esc tm sink t u := by
  obtain ⟨SI, hn7, hRdTp8, hRdTp64, hRdSink8, hRdSinkPk, hRdBurnPk, hRdEscPk, hRdDec,
    hRdCfgKey, hRdBump, hRdAuKey, hTpS, hEscS, hTmS, hSinkS, hAuS, hSeedLo, hSeedHi⟩ :=
    settleSink_loads n cfg ep esc tm tp au sink t z2 G I hFrW2 htotN hbN
  unfold settleSinkProg
  refine seq_req (decide_eq_true hn7) ?_
  refine seq_ld (nextCursor_congr SI.sinkCursor hRdTp8 hRdTp64) ?_
  have hMem : z2.mem sink = ABI.nonDupMarker := by
    have h1 : (z2.readU8 sink == ABI.nonDupMarker) = true := by
      rw [hRdSink8]
      exact SI.sinkNonDup
    exact beq_iff_eq.mp h1
  refine seq_u (Q := fun w => w = z2) ⟨z2, ?_, rfl⟩ fun w hw => ?_
  · exact (AccountView.requireNonDup_ok_iff sink PErr.aliasedAccounts z2 z2).mpr
      ⟨hMem, rfl⟩
  rw [hw]
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hRdSinkPk, hRdBurnPk]
  refine seq_req SI.sinkKey ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hRdEscPk, hRdSinkPk]
  refine seq_req SI.escNeSink ?_
  refine seq_ld rfl ?_
  rw [hRdDec]
  refine seq_u (Q := fun w => FrW t w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
      transferBalanceWrites esc sink x) ∧ StackRoom w 8)
    (settleSink_transfer cfg ep esc tm tp au sink t z2 SI hFrW2 hMetaT2 hRoom2
      hRdCfgKey hRdBump hRdAuKey hTpS hEscS hTmS hSinkS hAuS hSeedLo hSeedHi)
    fun w hw => ?_
  exact settleSink_finish_fine n cfg ep esc tm tp au sink t w G I r hrNat hw


theorem settleBurn_succeeds_fine (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hb : t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0)
    (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ∃ u, settleBurnProg cfg ep esc tm tp au
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧
      FineSettlePost cfg ep esc tm sink t u := by
  have hG : GeoS cfg ep au esc tm tp sink := G
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have c64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have dCfg := hdp.dCfg
  have dEsc := hdp.dEsc
  have dEsc64 := hdp.dEsc64
  have dTm := hdp.dTm
  have c36 : (36 : UInt64).toNat = 36 := rfl
  have dTm36 : (tm.dataPtr + 36).toNat = tm.toNat + 88 + 36 := by
    rw [u64_add_toNat_noWrap (by omega), dTm]
    rfl
  have dEp := hdp.dEp
  unfold settleBurnProg
  obtain ⟨w, hrun, hroomw, hmetaw, hframew⟩ := I.burn htotN hb z2 hRoom2
    (fun x hx => hFrW2 x (by omega)) hMetaT2
  refine seq_u (Q := fun w => StackRoom w 8 ∧ TailMeta z2 w ∧
    (∀ x, ¬ (x.toNat < STACK_MEM_HI.toNat ∨
      Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) → w.mem x = z2.mem x))
    ⟨w, hrun, hroomw, hmetaw, hframew⟩ fun w hw => ?_
  have hFrW3 : FrW t w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
      Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) :=
    fun x hx => (hw.2.2 x hx).trans (hFrW2 x fun h => hx (Or.inl h))
  refine settleTail2_succeeds_fine cfg ep esc tm tp au sink _ _ _ _ _ t w _ hG hFrW3 ?_ ?_ ?_
    hw.1 rfl rfl rfl hrNat ?_ I.virt3 ?_ ?_
  · intro x hx
    rcases hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by
        unfold Sp at h ⊢
        omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        unfold Sp at h ⊢
        omega)))))
  · intro x hx h
    rcases h with h | h | h
    · unfold Sp at hx
      omega
    · unfold Sp at hx h
      omega
    · unfold Sp at hx h
      omega
  · intro x hx h
    rcases h with h | h | h
    · unfold Sp at hx
      omega
    · unfold Sp at hx h
      omega
    · unfold Sp at hx h
      omega
  · rw [hrNat]
    exact (epochQuotePaid_le_pot _ _ _).1
  · rw [hrNat]
    exact I.rollFit
  · rw [hrNat]
    exact I.pendFit


theorem settleZero_succeeds_fine (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hRoom1 : StackRoom z1 8)
    (htot0 : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat = 0) :
    ∃ u, settleTail2 cfg ep
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) 0 z1 = .ok () u ∧
      FineSettlePost cfg ep esc tm sink t u := by
  have hG : GeoS cfg ep au esc tm tp sink := G
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have dCfg := hdp.dCfg
  have dEp := hdp.dEp
  have hqp0 : epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat = 0 := by
    rw [htot0]
    unfold epochQuotePaidNat batchPayoutNat
    simp
  refine settleTail2_succeeds_fine cfg ep esc tm tp au sink _ _ _ _ _ t z1 _ hG hFrW1 ?_ ?_ ?_
    hRoom1 rfl rfl rfl ?_ ?_ I.virt3 ?_ ?_
  · intro x hx
    exact Or.inl hx
  · intro x hx hWx
    unfold Sp at hx
    omega
  · intro x hx hWx
    unfold Sp at hx
    omega
  · show (0 : UInt64).toNat = _
    rw [hqp0]
    rfl
  · exact Nat.zero_le _
  · have hh := I.rollFit
    rw [hqp0] at hh
    simpa using hh
  · have hh := I.pendFit
    rw [hqp0] at hh
    simpa using hh


theorem settleMid_succeeds_fine (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMeta1 : TailMeta t z1) (hRoom1 : StackRoom z1 8) (hRoom465 : StackRoom z1 465) :
    ∃ u, settleMid n cfg ep esc tm tp au z1 = .ok () u ∧
      FineSettlePost cfg ep esc tm sink t u := by
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ :=
    settleMid_loadsPk cfg ep esc tm tp au sink t z1 G hFrW1
  obtain ⟨hl7, hl8, hl9, hl10, hl11, hl12⟩ :=
    settleMid_loadsRd cfg ep esc tm tp au sink t z1 G hFrW1
  unfold settleMid
  dsimp only
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hl1, hl2]
  refine seq_req I.escKey ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hl3, hl4]
  refine seq_req I.tmKey ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hl5, hl6]
  refine seq_req I.tpKey ?_
  refine seq_ld rfl ?_
  rw [hl7]
  refine seq_ld rfl ?_
  rw [hl8]
  refine seq_ld rfl ?_
  rw [hl9]
  refine seq_ld rfl ?_
  rw [hl10]
  refine seq_ld rfl ?_
  rw [hl11]
  refine seq_ld rfl ?_
  rw [hl12]
  by_cases htot : (t.readU64 (ep.dataPtr + EpochOff.totalBids)) > 0
  · have htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat :=
      UInt64.lt_iff_toNat_lt.mp htot
    rw [ite_eq_left htot]
    have hDenomN : (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
        t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat =
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
          (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat :=
      u64_add_toNat_noWrap I.denomFit
    have hFloorEq : floorMulDiv (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
            t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat =
        epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
      rw [hDenomN]
      unfold epochQuotePaidNat batchPayoutNat floorMulDiv
      rw [ite_eq_right (by omega : ¬ ((t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat = 0))]
    have hBound : floorMulDiv (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
            t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 := by
      rw [hFloorEq]
      exact Nat.lt_of_le_of_lt ((epochQuotePaid_le_pot _ _ _).1)
        (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat_lt
    have hNz : (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
        t.readU64 (ep.dataPtr + EpochOff.virtBids)) ≠ 0 := by
      intro hzh
      have hh := congrArg UInt64.toNat hzh
      rw [hDenomN] at hh
      simp only [UInt64.toNat_zero] at hh
      omega
    refine seq_add I.denomFit ?_
    refine seq_mul_meta hNz hBound hRoom1 ?_
    intro r z2 hFr2 hMeta2 hrNat
    rw [hFloorEq] at hrNat
    have hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat) :=
      hFrW1.trans (FrW.ofFr hFr2)
    have hMetaT2 : TailMeta t z2 := hMeta1.trans hMeta2
    have hRoom2 : StackRoom z2 457 :=
      ⟨by have a1 := hFr2.1.1
          have a2 := hRoom465.1
          omega, Nat.le_trans hFr2.1.2 hRoom465.2⟩
    by_cases hb : t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hb)]
      exact settleBurn_succeeds_fine n cfg ep esc tm tp au sink t z2 G I hFrW2 hMetaT2 hRoom2
        htotN hb r hrNat
    · rw [ite_eq_right (by simp [beq_iff_eq, hb])]
      exact settleSink_succeeds_fine n cfg ep esc tm tp au sink t z2 G I hFrW2 hMetaT2
        hRoom2 htotN hb r hrNat
  · have htotN0 : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat = 0 := by
      have hh : ¬ 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat :=
        fun h => htot (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    rw [ite_eq_right htot]
    exact settleZero_succeeds_fine n cfg ep esc tm tp au sink t z1 G I hFrW1 hRoom1 htotN0


theorem settleTail_succeeds_fine (n : UInt64) (cfg ep esc tm tp au sink : AccountView) (t : SvmState)
    (G : GeoS cfg ep au esc tm tp sink) (I : SettleIn t n cfg ep esc tm tp au sink) :
    ∃ u, settleTail n cfg ep esc tm tp au t = .ok () u ∧ FineSettlePost cfg ep esc tm sink t u := by
  have hG : GeoS cfg ep au esc tm tp sink := G
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cEnd : EpochOff.endSlot.toNat = 88 := rfl
  have dEp := hdp.dEp
  have dEnd := hdp.dEnd
  unfold settleTail
  refine seq_ld rfl ?_
  refine seq_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr I.activePos)) ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  refine seq_req I.epKey ?_
  refine seq_ld rfl ?_
  have hSet : ((t.readU8 (ep.dataPtr + EpochOff.settled)) == 0) = true := by
    rw [I.settled0]
    decide
  refine seq_req hSet ?_
  refine seq_getSlot (I.room.mono (by omega)) I.align ?_
  intro z1 hFr1 hMeta1 _hSlot1
  have hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat) := FrW.ofFr hFr1
  have hRoom1 : StackRoom z1 8 :=
    ⟨by have a1 := hFr1.1.1
        have a2 := I.room.1
        omega, Nat.le_trans hFr1.1.2 I.room.2⟩
  have hRoom465 : StackRoom z1 465 :=
    ⟨by have a1 := hFr1.1.1
        have a2 := I.room.1
        omega, Nat.le_trans hFr1.1.2 I.room.2⟩
  refine seq_ld rfl ?_
  rw [hFrW1.rd64 _ (by omega) (by
    intro x hx hWx
    unfold Sp at hx
    omega)]
  refine seq_req (decide_eq_true (UInt64.le_iff_toNat_le.mpr I.slotGe)) ?_
  exact settleMid_succeeds_fine n cfg ep esc tm tp au sink t z1 hG I hFrW1 hMeta1 hRoom1 hRoom465


theorem handleSettleEpoch_exists_fine {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s)
    (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (inputs : SettleIn s n cfg ep esc tm tp au sink) :
    ∃ u, RewardModule.handleSettleEpoch input s = .ok () u ∧ FineSettlePost cfg ep esc tm sink s u ∧
      WritesWithinAt (Wsettle cfg ep esc tm sink) (RewardModule.handleSettleEpoch input) s := by
  have existsPost : ∃ u, RewardModule.handleSettleEpoch input s = .ok () u ∧
      FineSettlePost cfg ep esc tm sink s u := by
    obtain ⟨hn, n0, n1, n2, n3, n4, n5, w0, w1, o0, l0, m0, o1, l1, m1, k1⟩ := guards
    unfold RewardModule.handleSettleEpoch
    iterate 19 svm_fwd_step using [fwd_of_eq parse, fwd_of_eq c1, fwd_of_eq c2,
      fwd_of_eq c3, fwd_of_eq c4, fwd_of_eq c5]
    exact settleTail_succeeds_fine n cfg ep esc tm tp au sink s geo inputs

  obtain ⟨u, run, post⟩ := existsPost
  exact ⟨u, run, post, post.1.writesWithinAt run⟩


/-- Settlement layout assumptions concern addresses only, never the resulting account values. -/
structure SettleAccountGeometry (l : Layout) (ep tm sink : AccountView) : Prop where
  quote : ReadOutside (Wsettle l.cfg ep l.targetEscrow tm sink)
    (l.quoteVault.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  receipts : ∀ r ∈ l.activeReceipts,
    ReadOutside (Wsettle l.cfg ep l.targetEscrow tm sink) (r.dataPtr + BidOff.amount) 8
  oldData : ∀ p ∈ l.settledEpochs, EpochReadsOutside (Wsettle l.cfg ep l.targetEscrow tm sink) p.1 p.2
  oldFlags : ∀ p ∈ l.settledEpochs,
    ReadOutside (Wsettle l.cfg ep l.targetEscrow tm sink) (p.1.dataPtr + EpochOff.settled) 1

theorem SettleAccountGeometry.frame {l : Layout} {ep tm sink : AccountView} {s t : SvmState}
    (geo : SettleAccountGeometry l ep tm sink)
    (post : FineSettlePost l.cfg ep l.targetEscrow tm sink s t) :
    SettleFrame l ep s t := by
  have frame := post.1.2.2.2.2.2.2.2.2.2.2
  constructor
  · constructor
    · intro p hp
      exact (geo.oldData p hp).epoch_eq frame
    · intro p hp
      have flag := geo.oldFlags p hp
      exact frame _ (flag.disjoint _ ⟨Nat.le_refl _, by omega⟩)
  · exact geo.quote.read64 frame
  · exact post.2 _ (by decide)
  · exact post.2 _ (by decide)
  · exact post.2 _ (by decide)
  · intro r hr
    exact (geo.receipts r hr).read64 frame

/-- Successful compiled settlement discharges its accounting frame from actual handler stores. -/
theorem compiled_settle_discharge {input : Ptr} {s t : SvmState} {l : Layout}
    {ep au tm tp sink : AccountView}
    (h : RewardTraceInv l s) (entry : DispatchAt input s l.cfg 3)
    (active : l.activeEpoch = some ep)
    (c1 : AccountView.nextCursor l.cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok l.targetEscrow s)
    (c4 : AccountView.nextCursor l.targetEscrow s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s entry.n l.cfg ep au l.targetEscrow tm tp entry.pid)
    (geo : GeoS l.cfg ep au l.targetEscrow tm tp sink)
    (layout : SettleAccountGeometry l ep tm sink)
    (ready : SettleReady s entry.n l.cfg ep l.targetEscrow tm tp au sink)
    (run : RewardModule.dispatch input s = .ok () t) :
    SettlePost l.cfg ep l.targetEscrow tm sink s t ∧
      RewardChainStep l s (l.settle ep) t ∧ RewardTraceInv (l.settle ep) t := by
  obtain ⟨u, handler, post, _⟩ := handleSettleEpoch_exists_fine entry.parse c1 c2 c3 c4 c5
    guards geo (ready.to_inputs h active)
  have eq := handler.symm.trans ((compiled_settle_iff entry).mp run)
  cases eq
  have step : RewardChainStep l s (l.settle ep) t :=
    .settle input entry run active post.1 (layout.frame post)
  exact ⟨post.1, step, rewardChainStep_preserves_inv h step⟩

/-- Claim writes only receipt closure, accounting counters, stack, and token balances. -/
def Wclaim (cfg ep rc bd qv dt : AccountView) (x : Ptr) : Prop :=
  x.toNat < STACK_MEM_HI.toNat ∨ Wepoch cfg ep rc bd x ∨ transferBalanceWrites qv dt x

private theorem claimTail_acct_ok (cfg ep : AccountView) (payout : UInt64) (z : SvmState)
    (K : Unit → SolanaM Unit) (P : SvmState → Prop)
    (o0 : cfg.toNat + 488 ≤ ep.toNat) (_hi : STACK_MEM_HI.toNat ≤ cfg.toNat)
    (nw : ep.toNat + 200 < 2 ^ 64)
    (hCl : (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat ≤
      (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat)
    (hPd : payout.toNat ≤ (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat)
    (hK : ∀ z', TInv z (fun x => Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨
        Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x) z' →
      (z'.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat →
      (z'.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
        (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat - payout.toNat →
      ∃ u, K () z' = .ok () u ∧ P u) :
    ∃ u, (if payout > 0 then do
        let newClaimed ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.claimedQuote) payout
        let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
        SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
        storeU64 ep.dataPtr EpochOff.claimedQuote newClaimed
        let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) payout
          Err.arithmeticOverflow
        let __r ← storeU64 cfg.dataPtr RewOff.pendingClaims newPend
        K __r
      else K ()) z = .ok () u ∧ P u := by
  have cE : EpochOff.claimedQuote.toNat = 96 := rfl
  have cP : EpochOff.quotePaid.toNat = 72 := rfl
  have cC : RewOff.pendingClaims.toNat = 376 := rfl
  have hE := dp_add ep EpochOff.claimedQuote (by omega)
  have hP := dp_add ep EpochOff.quotePaid (by omega)
  have hC := dp_add cfg RewOff.pendingClaims (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  by_cases hc : payout > 0
  · rw [ite_eq_left hc]
    have pl := (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat_lt
    have nwCl : (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat < 2 ^ 64 :=
      by omega
    refine seq_ld rfl ?_
    refine seq_add nwCl ?_
    refine seq_ld rfl ?_
    refine seq_req (by
      have h1 := u64_add_toNat_noWrap nwCl
      simp only [decide_eq_true_eq]
      exact UInt64.le_iff_toNat_le.mpr (by omega)) ?_
    refine seq_w64 ?_
    have I1 : TInv z (fun x => Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x) _ :=
      (TInv.refl z _).w64 (ep.dataPtr + EpochOff.claimedQuote)
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote) + payout) (by omega) fun _ hx => hx
    have rC := I1.rd64 (cfg.dataPtr + RewOff.pendingClaims) (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
    refine seq_ld rfl ?_
    rw [rC]
    refine seq_sub hPd ?_
    refine seq_w64 ?_
    have I2 := (I1.mono fun _ h => Or.inl h).w64 (cfg.dataPtr + RewOff.pendingClaims)
      (z.readU64 (cfg.dataPtr + RewOff.pendingClaims) - payout) (by omega) fun _ hx => Or.inr hx
    refine hK _ I2 ?_ ?_
    · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega), readU64_writeU64_same' _ _ _, u64_add_toNat_noWrap nwCl]
    · rw [readU64_writeU64_same' _ _ _, u64_sub_toNat_noWrap hPd]
  · have hz : ¬ ((payout : UInt64) > 0) := hc
    have z0 : (0 : UInt64).toNat = 0 := rfl
    have p0 : payout.toNat = 0 := by
      have : ¬ 0 < payout.toNat := fun h => hc (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    rw [ite_eq_right hz]
    exact hK z (TInv.refl z _) (by omega) (by omega)

private theorem claimTail_sweep_ok (cfg ep : AccountView) (totBids newClaimedBids : UInt64)
    (z : SvmState) (K : Unit → SolanaM Unit) (P : SvmState → Prop)
    (o0 : cfg.toNat + 488 ≤ ep.toNat) (_hi : STACK_MEM_HI.toNat ≤ cfg.toNat)
    (nw : ep.toNat + 200 < 2 ^ 64)
    (hLe : (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat ≤
      (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat)
    (hPd : 0 < totBids.toNat → newClaimedBids = totBids →
      (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat ≤
        (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat)
    (hRl : 0 < totBids.toNat → newClaimedBids = totBids →
      (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        ((z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
          (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat) < 2 ^ 64)
    (hK : let isFinal := 0 < totBids.toNat ∧ newClaimedBids = totBids
      let dustNat := if isFinal then (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat else 0
      ∀ z', TInv z (fun x => Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨
          Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
          Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x) z' →
        (z'.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
          (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + dustNat →
        (z'.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
          (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat - dustNat →
        (z'.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
          (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + dustNat →
        ∃ u, K () z' = .ok () u ∧ P u) :
    ∃ u, (if totBids > 0 && newClaimedBids == totBids then do
        let curClaimedQ ← loadU64 ep.dataPtr EpochOff.claimedQuote
        let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
        let dust ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
        if dust > 0 then do
          let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) dust
            Err.arithmeticOverflow
          let newRoll ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.rolloverQuote) dust
          storeU64 cfg.dataPtr RewOff.pendingClaims newPend
          storeU64 cfg.dataPtr RewOff.rolloverQuote newRoll
          let __r ← storeU64 ep.dataPtr EpochOff.claimedQuote quotePaid
          K __r
        else K ()
      else K ()) z = .ok () u ∧ P u := by
  let isFinal := 0 < totBids.toNat ∧ newClaimedBids = totBids
  let dustNat := if isFinal then (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
    (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat else 0
  have cE : EpochOff.claimedQuote.toNat = 96 := rfl
  have cP : EpochOff.quotePaid.toNat = 72 := rfl
  have cC : RewOff.pendingClaims.toNat = 376 := rfl
  have cR : RewOff.rolloverQuote.toNat = 368 := rfl
  have hE := dp_add ep EpochOff.claimedQuote (by omega)
  have hP := dp_add ep EpochOff.quotePaid (by omega)
  have hC := dp_add cfg RewOff.pendingClaims (by omega)
  have hR := dp_add cfg RewOff.rolloverQuote (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have z0 : (0 : UInt64).toNat = 0 := rfl
  by_cases hf : (totBids > 0 && newClaimedBids == totBids) = true
  · obtain ⟨hb, he⟩ := Bool.and_eq_true_iff.mp hf
    have htb : 0 < totBids.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hb)
    have hcb : newClaimedBids = totBids := beq_iff_eq.mp he
    have hfProp : isFinal := ⟨htb, hcb⟩
    have hdust : dustNat = (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat := ite_eq_left hfProp
    rw [ite_eq_left hf]
    refine seq_ld rfl ?_
    refine seq_ld rfl ?_
    refine seq_sub hLe ?_
    let dust := z.readU64 (ep.dataPtr + EpochOff.quotePaid) -
      z.readU64 (ep.dataPtr + EpochOff.claimedQuote)
    have hdVal : dust.toNat = dustNat := by
      rw [hdust]
      exact u64_sub_toNat_noWrap hLe
    have hPdD : dust.toNat ≤ (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat := by
      rw [hdVal, hdust]
      exact hPd htb hcb
    have hRlD : (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + dust.toNat < 2 ^ 64 := by
      rw [hdVal, hdust]
      exact hRl htb hcb
    by_cases hdp : dust > 0
    · rw [ite_eq_left hdp]
      refine seq_ld rfl ?_
      refine seq_sub hPdD ?_
      refine seq_ld rfl ?_
      refine seq_add hRlD ?_
      refine seq_w64 ?_
      have I1 : TInv z (fun x => Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x) _ :=
        (TInv.refl z _).w64 (cfg.dataPtr + RewOff.pendingClaims)
          (z.readU64 (cfg.dataPtr + RewOff.pendingClaims) - dust) (by omega) fun _ hx => hx
      refine seq_w64 ?_
      have I2 : TInv z (fun x => Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
          Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x) _ :=
        (I1.mono fun _ h => Or.inl h).w64 (cfg.dataPtr + RewOff.rolloverQuote)
          (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + dust) (by omega) fun _ hx => Or.inr hx
      refine seq_w64 ?_
      have I3 := (I2.mono (fun x h => Or.inr h : ∀ x, Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
          Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x →
          Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨ Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
          Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x)).w64 (ep.dataPtr + EpochOff.claimedQuote)
        (z.readU64 (ep.dataPtr + EpochOff.quotePaid)) (by omega) fun _ hx => Or.inl hx
      refine hK _ I3 ?_ ?_ ?_
      · rw [readU64_writeU64_same' _ _ _, ite_eq_left hfProp]
        omega
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
          unfold spansDisjoint
          omega), readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
          unfold spansDisjoint
          omega), readU64_writeU64_same' _ _ _, u64_sub_toNat_noWrap hPdD, hdVal, hdust, ite_eq_left hfProp]
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
          unfold spansDisjoint
          omega), readU64_writeU64_same' _ _ _, u64_add_toNat_noWrap hRlD, hdVal, hdust, ite_eq_left hfProp]
    · have dz : dust.toNat = 0 := by
        have : ¬ 0 < dust.toNat := fun h => hdp (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      have hZero : (if 0 < totBids.toNat ∧ newClaimedBids = totBids then
          (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
            (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat else 0) = 0 := by
        rw [ite_eq_left hfProp, ← hdust, ← hdVal, dz]
      rw [ite_eq_right hdp]
      refine hK z (TInv.refl z _) ?_ ?_ ?_
      · rw [hZero]
        omega
      · rw [hZero]
        omega
      · rw [hZero]
        omega
  · have hnf : ¬ (0 < totBids.toNat ∧ newClaimedBids = totBids) := by
      rintro ⟨htb, hcb⟩
      exact hf (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mpr htb), beq_iff_eq.mpr hcb⟩)
    have hZero : (if 0 < totBids.toNat ∧ newClaimedBids = totBids then
        (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
          (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat else 0) = 0 :=
      ite_eq_right hnf
    rw [ite_eq_right hf]
    refine hK z (TInv.refl z _) ?_ ?_ ?_
    · rw [hZero]
      omega
    · rw [hZero]
      omega
    · rw [hZero]
      omega

private theorem nat_3bucket_conserve (pend roll pay dust : Nat) (h : pay + dust ≤ pend) :
    pend - (pay + dust) + (roll + dust) + pay = pend + roll := by omega

private theorem nat_final_claimed (cl pay paid : Nat) (h : cl + pay ≤ paid) :
    cl + pay + (paid - (cl + pay)) = paid := by omega

private theorem geo_claim_bounds {cfg ep rc bd au qv dt qm tp : AccountView}
    (G : Geo cfg ep rc bd au qv dt qm tp) :
    ((rc.dataPtr + BidOff.magic).toNat + 4 ≤ 2 ^ 64 ∧ STACK_MEM_HI.toNat ≤ (rc.dataPtr + BidOff.magic).toNat ∧
      (rc.dataPtr + BidOff.magic).toNat + 4 ≤ qv.toNat) ∧
    ((rc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧ STACK_MEM_HI.toNat ≤ (rc + ABI.accLamportsOffset).toNat ∧
      (rc + ABI.accLamportsOffset).toNat + 8 ≤ qv.toNat) ∧
    ((bd + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧ STACK_MEM_HI.toNat ≤ (bd + ABI.accLamportsOffset).toNat ∧
      (bd + ABI.accLamportsOffset).toNat + 8 ≤ qv.toNat) ∧
    ((ep.dataPtr + EpochOff.claimedBids).toNat + 8 ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (ep.dataPtr + EpochOff.claimedBids).toNat ∧
      (ep.dataPtr + EpochOff.claimedBids).toNat + 8 ≤ qv.toNat) ∧
    ((ep.dataPtr + EpochOff.claimedQuote).toNat + 8 ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (ep.dataPtr + EpochOff.claimedQuote).toNat ∧
      (ep.dataPtr + EpochOff.claimedQuote).toNat + 8 ≤ qv.toNat) ∧
    ((cfg.dataPtr + RewOff.pendingClaims).toNat + 8 ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (cfg.dataPtr + RewOff.pendingClaims).toNat ∧
      (cfg.dataPtr + RewOff.pendingClaims).toNat + 8 ≤ qv.toNat) ∧
    ((cfg.dataPtr + RewOff.rolloverQuote).toNat + 8 ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (cfg.dataPtr + RewOff.rolloverQuote).toNat ∧
      (cfg.dataPtr + RewOff.rolloverQuote).toNat + 8 ≤ qv.toNat) ∧
    (bd.keyPtr.toNat + 32 ≤ 2 ^ 64 ∧ STACK_MEM_HI.toNat ≤ bd.keyPtr.toNat ∧
      bd.keyPtr.toNat + 32 ≤ qv.toNat) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩ := G
  have lR := acc_lam rc (by omega)
  have lB := acc_lam bd (by omega)
  have mg : BidOff.magic.toNat = 0 := rfl
  have cB : EpochOff.claimedBids.toNat = 104 := rfl
  have cE : EpochOff.claimedQuote.toNat = 96 := rfl
  have cC : RewOff.pendingClaims.toNat = 376 := rfl
  have cR : RewOff.rolloverQuote.toNat = 368 := rfl
  have dpm := dp_add rc BidOff.magic (by omega)
  have hCB := dp_add ep EpochOff.claimedBids (by omega)
  have hE := dp_add ep EpochOff.claimedQuote (by omega)
  have hC := dp_add cfg RewOff.pendingClaims (by omega)
  have hR := dp_add cfg RewOff.rolloverQuote (by omega)
  have hKb : bd.keyPtr.toNat = bd.toNat + 8 := by
    have : ABI.accKeyOffset.toNat = 8 := rfl
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), this]
  omega
theorem claimTail_succeeds_framed (cfg ep rc bd au qv dt qm tp : AccountView)
    (epId totBids bidAmt payout : UInt64) (t : SvmState) (G : Geo cfg ep rc bd au qv dt qm tp)
    (hLam : (t.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (t.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (sw : SweepIn t cfg ep totBids bidAmt payout)
    (room : 0 < payout.toNat → StackRoom t 449) (hp : 0 < payout.toNat → PosIn t cfg ep au qv dt qm tp payout) :
    ∃ u, claimTail cfg ep rc bd au qv dt qm tp epId totBids bidAmt payout t = .ok () u ∧
      TailPost cfg ep rc bd qv dt t u totBids bidAmt payout ∧ FrW t u (Wclaim cfg ep rc bd qv dt) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩ := G
  have lR := acc_lam rc (by omega)
  have lB := acc_lam bd (by omega)
  have z0 : (0 : UInt64).toNat = 0 := rfl
  have hw : (BidOff.size >>> 3).toNat * 8 = 120 := rfl
  have dpR := dp_nat rc (by omega)
  have mg : BidOff.magic.toNat = 0 := rfl
  have dpm := dp_add rc BidOff.magic (by omega)
  have cB : EpochOff.claimedBids.toNat = 104 := rfl
  have cE : EpochOff.claimedQuote.toNat = 96 := rfl
  have cP : EpochOff.quotePaid.toNat = 72 := rfl
  have cC : RewOff.pendingClaims.toNat = 376 := rfl
  have cR : RewOff.rolloverQuote.toNat = 368 := rfl
  have hCB := dp_add ep EpochOff.claimedBids (by omega)
  have hE := dp_add ep EpochOff.claimedQuote (by omega)
  have hP := dp_add ep EpochOff.quotePaid (by omega)
  have hC := dp_add cfg RewOff.pendingClaims (by omega)
  have hR := dp_add cfg RewOff.rolloverQuote (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have sa : (64 : UInt64).toNat = 64 := rfl
  have hq := dp_add qv 64 (by omega)
  have hd := dp_add dt 64 (by omega)
  have hKb : bd.keyPtr.toNat = bd.toNat + 8 := by
    have : ABI.accKeyOffset.toNat = 8 := rfl
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), this]
  unfold claimTail
  refine good_have _ _ _ _ ?_
  intro jp hjp
  subst hjp
  obtain ⟨z, run, mt, sp⟩ := zeroWords_total rc.dataPtr (BidOff.size >>> 3).toNat 0 (BidOff.size >>> 3) t rfl
  obtain ⟨-, -, frame⟩ := CPI.zeroWords_exact rc.dataPtr 0 (BidOff.size >>> 3) t z (by omega) run
  have I0 : TInv t (Sp rc.dataPtr 120) z := ⟨mt, sp, fun x hx => frame x (by
    unfold Sp at hx
    omega)⟩
  refine seq_u ⟨z, run, I0⟩ fun zc I0 => seq_w32 ?_
  have I1 := I0.w32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED (by omega) (fun x hx => by
    unfold Sp at hx ⊢
    omega)
  have eR := I1.rd64 (rc + ABI.accLamportsOffset) (by omega) (fun x hx => by
    unfold Sp at hx ⊢
    omega)
  refine seq_lam ?_
  rw [eR]
  have eB := I1.rd64 (bd + ABI.accLamportsOffset) (by omega) (fun x hx => by
    unfold Sp at hx ⊢
    omega)
  refine seq_lam ?_
  rw [eB]
  refine seq_add hLam ?_
  refine seq_setl ?_
  have I2 := (I1.mono (fun x hx => Or.inl hx : ∀ x, Sp rc.dataPtr 120 x → Wclose rc bd x)).w64
    (bd + ABI.accLamportsOffset) (t.readU64 (bd + ABI.accLamportsOffset) +
      t.readU64 (rc + ABI.accLamportsOffset)) (by omega) (fun x hx => Or.inr (Or.inl hx))
  refine seq_setl ?_
  have I3 : TInv t (Wclose rc bd) _ :=
    I2.w64 (rc + ABI.accLamportsOffset) 0 (by omega) (fun x hx => Or.inr (Or.inr hx))
  have eCB := I3.rd64 (ep.dataPtr + EpochOff.claimedBids) (by omega) (fun x hx => by
    simp only [Wclose, Sp] at hx ⊢
    omega)
  refine seq_ld rfl ?_
  rw [eCB]
  have tbLt := totBids.toNat_lt
  have hBidsNW : (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt sw.bids tbLt
  refine seq_add hBidsNW ?_
  refine seq_req (by
    have h1 := u64_add_toNat_noWrap hBidsNW
    have hb := sw.bids
    simp only [decide_eq_true_eq]
    exact UInt64.le_iff_toNat_le.mpr (by omega)) ?_
  refine seq_w64 ?_
  let zCB :=
    (((zc.writeU32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED).writeU64 (bd + ABI.accLamportsOffset)
      (t.readU64 (bd + ABI.accLamportsOffset) + t.readU64 (rc + ABI.accLamportsOffset))).writeU64
      (rc + ABI.accLamportsOffset) 0).writeU64 (ep.dataPtr + EpochOff.claimedBids)
      (t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt)
  have I_CB : TInv t (fun x => Wclose rc bd x ∨ Sp (ep.dataPtr + EpochOff.claimedBids) 8 x) zCB :=
    (I3.mono fun _ h => Or.inl h).w64 (ep.dataPtr + EpochOff.claimedBids)
      (t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt) (by omega) fun _ hx => Or.inr hx
  have agCB {a : UInt64} (hm : a.toNat + 8 ≤ ep.toNat + 88 + 104 ∨ rc.toNat ≤ a.toNat)
      (nwA : a.toNat + 8 ≤ 2 ^ 64)
      (hc : ∀ x, Sp a 8 x → ¬ Wclose rc bd x) : zCB.readU64 a = t.readU64 a :=
    I_CB.rd64 a nwA fun x hx => by
      rintro (hw | hcb)
      · exact hc x hx hw
      · unfold Sp at hx hcb
        omega
  have zCB_cl : zCB.readU64 (ep.dataPtr + EpochOff.claimedQuote) =
      t.readU64 (ep.dataPtr + EpochOff.claimedQuote) :=
    agCB (Or.inl (by omega)) (by omega) fun x hx hw => by
      simp only [Wclose, Sp] at hx hw
      omega
  have zCB_qp : zCB.readU64 (ep.dataPtr + EpochOff.quotePaid) =
      t.readU64 (ep.dataPtr + EpochOff.quotePaid) :=
    agCB (Or.inl (by omega)) (by omega) fun x hx hw => by
      simp only [Wclose, Sp] at hx hw
      omega
  have zCB_pd : zCB.readU64 (cfg.dataPtr + RewOff.pendingClaims) =
      t.readU64 (cfg.dataPtr + RewOff.pendingClaims) :=
    agCB (Or.inl (by omega)) (by omega) fun x hx hw => by
      simp only [Wclose, Sp] at hx hw
      omega
  have zCB_rl : zCB.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
      t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) :=
    agCB (Or.inl (by omega)) (by omega) fun x hx hw => by
      simp only [Wclose, Sp] at hx hw
      omega
  have hPdBase : payout.toNat ≤ (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat :=
    Nat.le_trans (Nat.le_add_right _ _) sw.pend
  refine claimTail_acct_ok cfg ep payout zCB _ _ o0 hi (by omega)
    (by
      rw [zCB_cl, zCB_qp]
      exact sw.claim)
    (by
      rw [zCB_pd]
      exact hPdBase)
    fun zA IA clA pdA => ?_
  have IA_full : TInv t (Wepoch cfg ep rc bd) zA :=
    (I_CB.mono fun _ h => h.elim (fun w => Or.inl w) (fun c => Or.inr (Or.inl c))).trans
      (IA.mono fun _ h => h.elim (fun c => Or.inr (Or.inr (Or.inl c)))
        (fun p => Or.inr (Or.inr (Or.inr (Or.inl p)))))
  have zA_qp : zA.readU64 (ep.dataPtr + EpochOff.quotePaid) =
      t.readU64 (ep.dataPtr + EpochOff.quotePaid) := by
    rw [← zCB_qp]
    exact IA.rd64 _ (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
  have zA_rl : zA.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
      t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) := by
    rw [← zCB_rl]
    exact IA.rd64 _ (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
  have hFinEq : (t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt = totBids) ↔
      ((t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat) := by
    constructor
    · intro h
      have := congrArg UInt64.toNat h
      rwa [u64_add_toNat_noWrap hBidsNW] at this
    · intro h
      apply UInt64.toNat_inj.mp
      rwa [u64_add_toNat_noWrap hBidsNW]
  have hPdSweep : 0 < totBids.toNat →
      t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt = totBids →
      (zA.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (zA.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat ≤
        (zA.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat := by
    intro htb hcb
    have hcb' := hFinEq.mp hcb
    have hf : 0 < totBids.toNat ∧
        (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat :=
      ⟨htb, hcb'⟩
    have hpd' := sw.pend
    rw [ite_eq_left hf] at hpd'
    rw [zA_qp, clA, pdA, zCB_cl, zCB_pd]
    omega
  have hRlSweep : 0 < totBids.toNat →
      t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt = totBids →
      (zA.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        ((zA.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
          (zA.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat) < 2 ^ 64 := by
    intro htb hcb
    have hcb' := hFinEq.mp hcb
    rw [zA_rl, zA_qp, clA, zCB_cl]
    exact sw.roll htb hcb'
  refine claimTail_sweep_ok cfg ep totBids
    (t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt) zA _ _ o0 hi (by omega)
    (by
      rw [zA_qp, clA, zCB_cl]
      exact sw.claim)
    hPdSweep hRlSweep fun zS IS clS pdS rlS => ?_
  have IS_full : TInv t (Wepoch cfg ep rc bd) zS :=
    IA_full.trans (IS.mono fun _ h => h.elim (fun c => Or.inr (Or.inr (Or.inl c)))
      (fun h' => h'.elim (fun p => Or.inr (Or.inr (Or.inr (Or.inl p))))
        (fun r => Or.inr (Or.inr (Or.inr (Or.inr r))))))
  -- Close facts at zCB survive IA and IS
  obtain ⟨m3, r3, b3⟩ := close_facts zc rc bd (t.readU64 (bd + ABI.accLamportsOffset) +
    t.readU64 (rc + ABI.accLamportsOffset)) o2 (by omega)
  have zCB_magic : zCB.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED := by
    rw [← m3]
    exact readU32_eq_of_mem_agree (by omega) fun x hx =>
      CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by
        unfold inSpanNat at hx
        omega)
  have zCB_rcLam : zCB.readU64 (rc + ABI.accLamportsOffset) = 0 := by
    rw [← r3]
    exact readU64_eq_of_mem_agree (by omega) fun x hx =>
      CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by
        unfold inSpanNat at hx
        omega)
  have zCB_bdLam : zCB.readU64 (bd + ABI.accLamportsOffset) =
      t.readU64 (bd + ABI.accLamportsOffset) + t.readU64 (rc + ABI.accLamportsOffset) := by
    rw [← b3]
    exact readU64_eq_of_mem_agree (by omega) fun x hx =>
      CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by
        unfold inSpanNat at hx
        omega)
  have zCB_bids : zCB.readU64 (ep.dataPtr + EpochOff.claimedBids) =
      t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt :=
    readU64_writeU64_same' _ _ _
  have IA_IS : TInv zCB (fun x => Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨
      Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
      Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x) zS :=
    (IA.mono fun _ h => h.elim Or.inl (fun p => Or.inr (Or.inl p))).trans IS
  have zS_magic : zS.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED := by
    rw [← zCB_magic]
    exact IA_IS.rd32 _ (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
  have zS_rcLam : zS.readU64 (rc + ABI.accLamportsOffset) = 0 := by
    rw [← zCB_rcLam]
    exact IA_IS.rd64 _ (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
  have zS_bdLam : zS.readU64 (bd + ABI.accLamportsOffset) =
      t.readU64 (bd + ABI.accLamportsOffset) + t.readU64 (rc + ABI.accLamportsOffset) := by
    rw [← zCB_bdLam]
    exact IA_IS.rd64 _ (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
  have zS_bids : zS.readU64 (ep.dataPtr + EpochOff.claimedBids) =
      t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt := by
    rw [← zCB_bids]
    exact IA_IS.rd64 _ (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
  have zS_clNat : (zS.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
      (t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat +
        (if 0 < totBids.toNat ∧
            (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat
          then (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
            ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat)
          else 0) := by
    rw [clS, zA_qp, clA, zCB_cl]
    simp only [hFinEq]
  have zS_pdNat : (zS.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
      (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat -
        (payout.toNat + (if 0 < totBids.toNat ∧
            (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat
          then (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
            ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat)
          else 0)) := by
    rw [pdS, zA_qp, clA, pdA, zCB_cl, zCB_pd]
    simp only [hFinEq]
    omega
  have zS_rlNat : (zS.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (if 0 < totBids.toNat ∧
            (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat
          then (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
            ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat)
          else 0) := by
    rw [rlS, zA_rl, zA_qp, clA, zCB_cl]
    simp only [hFinEq]
  have zS_bkp : readPubkey zS bd.keyPtr = readPubkey t bd.keyPtr :=
    IS_full.rdPk bd.keyPtr (by omega) fun x hx => by
      simp only [Wepoch, Wclose, Sp] at hx ⊢
      omega
  have cA : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have dq := dp_add qv SPL_TOKEN_AMOUNT_OFF (by omega)
  have dd := dp_add dt SPL_TOKEN_AMOUNT_OFF (by omega)
  have zS_qv : splBalance zS qv = splBalance t qv := by
    unfold splBalance
    exact IS_full.rd64 _ (by omega) fun x hx => by
      simp only [Wepoch, Wclose, Sp] at hx ⊢
      omega
  have zS_dt : splBalance zS dt = splBalance t dt := by
    unfold splBalance
    exact IS_full.rd64 _ (by omega) fun x hx => by
      simp only [Wepoch, Wclose, Sp] at hx ⊢
      omega
  by_cases hc : payout > 0
  · rw [ite_eq_left hc]
    have hpos : 0 < payout.toNat := UInt64.lt_iff_toNat_lt.mp hc
    have R := hp hpos
    have cQ : RewOff.quoteDecimals.toNat = 6 := rfl
    have cB : RewOff.pdaBump.toNat = 4 := rfl
    have hQ := dp_add cfg RewOff.quoteDecimals (by omega)
    have hB := dp_add cfg RewOff.pdaBump (by omega)
    have hK : cfg.keyPtr.toNat = cfg.toNat + 8 := by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      unfold AccountView.keyPtr
      rw [u64_add_toNat_noWrap (by omega), this]
    have rQ := IS_full.rd8 (cfg.dataPtr + RewOff.quoteDecimals) fun x hx => by
      simp only [Wepoch, Wclose, Sp] at hx ⊢
      omega
    refine seq_ld rfl ?_
    rw [rQ]
    have rBp := IS_full.rd8 (cfg.dataPtr + RewOff.pdaBump) fun x hx => by
      simp only [Wepoch, Wclose, Sp] at hx ⊢
      omega
    refine seq_ld rfl ?_
    rw [rBp]
    have above : ∀ x : UInt64, au.toNat ≤ x.toNat → ¬ Wepoch cfg ep rc bd x := by
      intro x hx
      simp only [Wepoch, Wclose, Sp]
      omega
    have memS {a sz : UInt64} (h : au.toNat ≤ a.toNat) : memEqRange zS.mem t.mem a sz :=
      fun x hx => IS_full.2.2 x (above x (Nat.le_trans h hx.1))
    obtain ⟨kT, kV, kM, kD, kA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, bV, bD⟩ :=
      acct_reads (memS (a := tp) (by omega)) (memS (a := qv) (by omega)) (memS (a := qm) (by omega))
        (memS (a := dt) (by omega)) (memS (a := au) (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have spl := transfer_transport R.spl IS_full.1 R.base R.linked (memS (by omega))
      (memS (by omega)) (memS (by omega)) (memS (by omega)) (memS (by omega))
    have rK := IS_full.rdPk cfg.keyPtr (by omega) fun x hx => by
      simp only [Wepoch, Wclose, Sp] at hx ⊢
      omega
    obtain ⟨t1, run1, post⟩ := tokenTransferCheckedSigned_exec_ok_general (seed := cfg.keyPtr) spl
      ⟨IS_full.2.1 ▸ (room hpos).1, IS_full.2.1 ▸ (room hpos).2⟩ ⟨by omega, by omega⟩
      (IS_full.1.2.1 ▸ R.callerLen) (pda_transport IS_full cfg au rK kA _ R.pda) (kA ▸ R.off)
    refine seq_u ⟨t1, run1, post⟩ fun t2 post => seq_ld rfl ⟨_, rfl, ?_⟩
    have out64 (a : UInt64) (nwA : a.toNat + 8 ≤ 2 ^ 64) (hhi : STACK_MEM_HI.toNat ≤ a.toNat)
        (hlo : a.toNat + 8 ≤ qv.toNat) : t2.readU64 a = zS.readU64 a :=
      DoStep.readU64_eq_of_mem_eq_outside nwA post.memory fun x hx h => by
        simp only [stackOrRegion, transferBalanceWrites, inSpan, h8] at hx h
        omega
    have out32 (a : UInt64) (nwA : a.toNat + 4 ≤ 2 ^ 64) (hhi : STACK_MEM_HI.toNat ≤ a.toNat)
        (hlo : a.toNat + 4 ≤ qv.toNat) : t2.readU32 a = zS.readU32 a :=
      DoStep.readU32_eq_of_mem_eq_outside nwA post.memory fun x hx h => by
        simp only [stackOrRegion, transferBalanceWrites, inSpan, h4] at hx h
        omega
    have outPk (a : UInt64) (nwA : a.toNat + 32 ≤ 2 ^ 64) (hhi : STACK_MEM_HI.toNat ≤ a.toNat)
        (hlo : a.toNat + 32 ≤ qv.toNat) : readPubkey t2 a = readPubkey zS a :=
      DoStep.readPubkey_eq_of_mem_eq_outside nwA post.memory fun x hx h => by
        simp only [stackOrRegion, transferBalanceWrites, inSpan, h8, h32] at hx h
        omega
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := geo_claim_bounds ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩
    have eMagic := out32 (rc.dataPtr + BidOff.magic) b0.1 b0.2.1 b0.2.2
    have eRc := out64 (rc + ABI.accLamportsOffset) b1.1 b1.2.1 b1.2.2
    have eBd := out64 (bd + ABI.accLamportsOffset) b2.1 b2.2.1 b2.2.2
    have eBids := out64 (ep.dataPtr + EpochOff.claimedBids) b3.1 b3.2.1 b3.2.2
    have eCl := out64 (ep.dataPtr + EpochOff.claimedQuote) b4.1 b4.2.1 b4.2.2
    have ePd := out64 (cfg.dataPtr + RewOff.pendingClaims) b5.1 b5.2.1 b5.2.2
    have eRl := out64 (cfg.dataPtr + RewOff.rolloverQuote) b6.1 b6.2.1 b6.2.2
    have eBk := outPk bd.keyPtr b7.1 b7.2.1 b7.2.2
    constructor
    · apply TailPost.logs
      unfold TailPost
      refine ⟨eMagic.trans zS_magic, eRc.trans zS_rcLam, eBd.trans zS_bdLam, eBids.trans zS_bids,
        (congrArg UInt64.toNat eCl).trans zS_clNat, ?_, (congrArg UInt64.toNat ePd).trans zS_pdNat,
        (congrArg UInt64.toNat eRl).trans zS_rlNat, ?_, fun _ => ⟨?_, ?_⟩, fun hz => absurd hpos (by
          rw [hz]
          exact fun h => absurd h (by decide)), eBk.trans zS_bkp⟩
      · rw [ePd, eRl, zS_pdNat, zS_rlNat]
        exact nat_3bucket_conserve _ _ _ _ sw.pend
      · intro hfin
        apply UInt64.toNat_inj.mp
        change (t2.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
          (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat
        rw [eCl, zS_clNat, ite_eq_left hfin]
        exact nat_final_claimed _ _ _ sw.claim
      · show splBalance t2 qv = _
        rw [post.sourceBalance, bV]
      · show splBalance t2 dt = _
        rw [post.destBalance, bD]
    · intro x hx
      have outside : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ transferBalanceWrites qv dt x) := by
        intro hw
        exact hx (hw.elim Or.inl (fun h => Or.inr (Or.inr h)))
      have token := post.memory x outside
      exact token.trans (IS_full.2.2 x (fun hw => hx (Or.inr (Or.inl hw))))
  · have hz : ¬ ((payout : UInt64) > 0) := hc
    simp only [hz, ↓reduceIte]
    refine seq_ld rfl ?_
    have p0 : payout = 0 := by
      apply UInt64.toNat_inj.mp
      have : ¬ 0 < payout.toNat := fun h' => hc (UInt64.lt_iff_toNat_lt.mpr h')
      omega
    refine ⟨_, rfl, ?_⟩
    constructor
    · apply TailPost.logs
      unfold TailPost
      refine ⟨zS_magic, zS_rcLam, zS_bdLam, zS_bids, zS_clNat, ?_, zS_pdNat, zS_rlNat, ?_,
        fun h => absurd h (fun h' => hc (UInt64.lt_iff_toNat_lt.mpr h')),
        fun _ => ⟨zS_qv, zS_dt⟩, zS_bkp⟩
      · rw [zS_pdNat, zS_rlNat]
        exact nat_3bucket_conserve _ _ _ _ sw.pend
      · intro hfin
        apply UInt64.toNat_inj.mp
        rw [zS_clNat, ite_eq_left hfin]
        exact nat_final_claimed _ _ _ sw.claim

    · intro x hx
      exact IS_full.2.2 x (fun hw => hx (Or.inr (Or.inl hw)))

theorem handleClaimQuote_exists_framed {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {cfg ep rc bd au qv dt qm tp : AccountView}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : qv = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) cfg ep rc bd au qv dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat + (s.readU64 (rc + ABI.accLamportsOffset)).toNat <
      2 ^ 64)
    (sw0 : ¬ (0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat ∧
        0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) 0)
    (fit : 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat <
        2 ^ 64 ∧ floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
          (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat <
          2 ^ 64)
    (swPos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r)
    (pos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      0 < r.toNat → PosIn s cfg ep au qv dt qm tp r) :
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost cfg ep rc bd qv dt s u ∧
      FrW s u (Wclaim cfg ep rc bd qv dt) := by
  have nd : ∀ k, (hk : k < accs.length) → k < 9 → (accs[k]'hk).isDup = false := by
    intro k hk h9
    subst h0 h1 h2 h3 h4 h5 h6 h7 h8
    match k, hk with
    | 0, hk => exact nodup_of_guard valid hk G.nd0
    | 1, hk => exact nodup_of_guard valid hk G.nd1
    | 2, hk => exact nodup_of_guard valid hk G.nd2
    | 3, hk => exact nodup_of_guard valid hk G.nd3
    | 4, hk => exact nodup_of_guard valid hk G.nd4
    | 5, hk => exact nodup_of_guard valid hk G.nd5
    | 6, hk => exact nodup_of_guard valid hk G.nd6
    | 7, hk => exact nodup_of_guard valid hk G.nd7
    | 8, hk => exact nodup_of_guard valid hk G.nd8
    | k + 9, _ => omega
  have geo := geo_of_valid valid len nd
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8
  refine handleClaimQuote_reduces_to_tail valid.parseIxOnly_valid
    (valid.nextCursor_at (k := 0) (by omega)) (valid.nextCursor_at (k := 1) (by omega))
    (valid.nextCursor_at (k := 2) (by omega)) (valid.nextCursor_at (k := 3) (by omega))
    (valid.nextCursor_at (k := 4) (by omega)) (valid.nextCursor_at (k := 5) (by omega))
    (valid.nextCursor_at (k := 6) (by omega)) (valid.nextCursor_at (k := 7) (by omega)) G ?_ ?_
  · intro hz
    have hzNat : ¬ (0 < (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 2) + BidOff.amount)).toNat ∧
        0 < (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 1) + EpochOff.totalBids)).toNat) := fun h =>
      hz ⟨UInt64.lt_iff_toNat_lt.mpr h.1, UInt64.lt_iff_toNat_lt.mpr h.2⟩
    obtain ⟨u, run, hP, frame⟩ := claimTail_succeeds_framed _ _ _ _ _ _ _ _ _ _ _ _ 0 s geo lam
      (sw0 hzNat) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    exact ⟨u, run, ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2,
      fun a b => absurd ⟨UInt64.lt_iff_toNat_lt.mpr a, UInt64.lt_iff_toNat_lt.mpr b⟩ hz,
      fun _ => hP⟩, frame⟩
  · intro hA hB
    have ha := UInt64.lt_iff_toNat_lt.mp hA
    have hb := UInt64.lt_iff_toNat_lt.mp hB
    obtain ⟨hsum, hfl⟩ := fit ha hb
    refine ⟨hsum, hfl, room.mono (by decide), fun r t fr mt hr => ?_⟩
    obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩ := geo
    have hE := fr_agree fr.2
    have st1 := fr.1.1
    have st2 := fr.1.2
    have rm1 := room.1
    have rm2 := room.2
    have roomT : StackRoom t 449 := ⟨by omega, by omega⟩
    have lB := acc_lam (accPtr ACC_MEM_LO accs 3) (by omega)
    have lR := acc_lam (accPtr ACC_MEM_LO accs 2) (by omega)
    have agL (a : UInt64) (hlo : STACK_MEM_HI.toNat ≤ a.toNat) (n : a.toNat + 8 ≤ 2 ^ 64) :
        t.readU64 a = s.readU64 a :=
      readU64_eq_of_mem_agree n fun x hx => hE x (Nat.le_trans hlo hx.1)
    have lamT : (t.readU64 (accPtr ACC_MEM_LO accs 3 + ABI.accLamportsOffset)).toNat +
        (t.readU64 (accPtr ACC_MEM_LO accs 2 + ABI.accLamportsOffset)).toNat < 2 ^ 64 := by
      rw [agL _ (by omega) (by omega), agL _ (by omega) (by omega)]
      exact lam
    have geo' : Geo (accPtr ACC_MEM_LO accs 0) (accPtr ACC_MEM_LO accs 1) (accPtr ACC_MEM_LO accs 2)
        (accPtr ACC_MEM_LO accs 3) (accPtr ACC_MEM_LO accs 4) (accPtr ACC_MEM_LO accs 5)
        (accPtr ACC_MEM_LO accs 6) (accPtr ACC_MEM_LO accs 7) (accPtr ACC_MEM_LO accs 8) :=
      ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩
    have cA : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
    have cE : EpochOff.claimedQuote.toNat = 96 := rfl
    have cB : EpochOff.claimedBids.toNat = 104 := rfl
    have cP : EpochOff.quotePaid.toNat = 72 := rfl
    have cT : EpochOff.totalBids.toNat = 64 := rfl
    have cBa : BidOff.amount.toNat = 112 := rfl
    have cC : RewOff.pendingClaims.toNat = 376 := rfl
    have cR : RewOff.rolloverQuote.toNat = 368 := rfl
    have dq := dp_add (accPtr ACC_MEM_LO accs 5) SPL_TOKEN_AMOUNT_OFF (by omega)
    have dd := dp_add (accPtr ACC_MEM_LO accs 6) SPL_TOKEN_AMOUNT_OFF (by omega)
    have de := dp_add (accPtr ACC_MEM_LO accs 1) EpochOff.claimedQuote (by omega)
    have deb := dp_add (accPtr ACC_MEM_LO accs 1) EpochOff.claimedBids (by omega)
    have dep := dp_add (accPtr ACC_MEM_LO accs 1) EpochOff.quotePaid (by omega)
    have det := dp_add (accPtr ACC_MEM_LO accs 1) EpochOff.totalBids (by omega)
    have dba := dp_add (accPtr ACC_MEM_LO accs 2) BidOff.amount (by omega)
    have dc := dp_add (accPtr ACC_MEM_LO accs 0) RewOff.pendingClaims (by omega)
    have dcr := dp_add (accPtr ACC_MEM_LO accs 0) RewOff.rolloverQuote (by omega)
    have hKb : (AccountView.keyPtr (accPtr ACC_MEM_LO accs 3)).toNat = (accPtr ACC_MEM_LO accs 3).toNat + 8 := by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      unfold AccountView.keyPtr
      rw [u64_add_toNat_noWrap (by omega), this]
    have toS {u : SvmState} {r : UInt64} (h : TailPost (accPtr ACC_MEM_LO accs 0) (accPtr ACC_MEM_LO accs 1)
        (accPtr ACC_MEM_LO accs 2) (accPtr ACC_MEM_LO accs 3) (accPtr ACC_MEM_LO accs 5)
        (accPtr ACC_MEM_LO accs 6) t u
        (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 1) + EpochOff.totalBids))
        (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 2) + BidOff.amount)) r) :
        TailPost (accPtr ACC_MEM_LO accs 0) (accPtr ACC_MEM_LO accs 1) (accPtr ACC_MEM_LO accs 2)
          (accPtr ACC_MEM_LO accs 3) (accPtr ACC_MEM_LO accs 5) (accPtr ACC_MEM_LO accs 6) s u
          (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 1) + EpochOff.totalBids))
          (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 2) + BidOff.amount)) r :=
      TailPost.to_s (agL _ (by omega) (by omega)) (agL _ (by omega) (by omega))
        (agL _ (by omega) (by omega)) (agL _ (by omega) (by omega)) (agL _ (by omega) (by omega))
        (agL _ (by omega) (by omega)) (agL _ (by omega) (by omega)) (by
          unfold splBalance
          exact agL _ (by omega) (by omega)) (by
          unfold splBalance
          exact agL _ (by omega) (by omega))
        (readPubkey_eq_of_mem_agree (by omega) fun x hx => hE x (Nat.le_trans (by omega) hx.1)) h
    have swT := SweepIn.of_fr geo' fr.2 (swPos r ha hb hr)
    by_cases hr0 : 0 < r.toNat
    · obtain ⟨u, run, hP, frame⟩ := claimTail_succeeds_framed _ _ _ _ _ _ _ _ _ _ _ _ r t geo' lamT swT
        (fun _ => roomT) (fun _ => PosIn.of_fr geo' mt fr.2 (pos r ha hb hr hr0))
      have hS := toS hP
      have frameS := FrW.trans ((FrW.ofFr fr).mono (fun _ hx => Or.inl hx)) frame
      refine ⟨u, run, ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2, fun _ _ r' hr' => ?_,
        fun hh => absurd ⟨ha, hb⟩ hh⟩, frameS⟩
      have e : r' = r := UInt64.toNat_inj.mp (hr'.trans hr.symm)
      subst e
      exact hS
    · have z0 : (0 : UInt64).toNat = 0 := rfl
      have z : r = 0 := UInt64.toNat_inj.mp (by omega)
      subst z
      obtain ⟨u, run, hP, frame⟩ := claimTail_succeeds_framed _ _ _ _ _ _ _ _ _ _ _ _ 0 t geo' lamT swT
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      have hS := toS hP
      have frameS := FrW.trans ((FrW.ofFr fr).mono (fun _ hx => Or.inl hx)) frame
      refine ⟨u, run, ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2, fun _ _ r' hr' => ?_,
        fun hh => absurd ⟨ha, hb⟩ hh⟩, frameS⟩
      have e : r' = 0 := UInt64.toNat_inj.mp (by
        have := hr'.trans hr.symm
        omega)
      subst e
      exact hS


theorem handleClaimQuote_exists_from_inv_framed {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
    {ep rc bd au dt qm tp : AccountView} {rs : List AccountView}
    (epoch : (ep, rs) ∈ l.settledEpochs) (receipt : rc ∈ rs)
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : l.cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : l.quoteVault = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) l.cfg ep rc bd au l.quoteVault dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (s.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (denomFit : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (credit : (splBalance s dt).toNat + (readEpoch s ep rs).payout
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat < 2 ^ 64)
    (spl0 : ConstructiveAuto.TransferInputsGeneral s tp l.quoteVault qm dt au 0
      (s.readU8 (l.cfg.dataPtr + RewOff.quoteDecimals)))
    (base : s.cpiBaselineMem = none) (linked : s.linkedCalleeProgs = [])
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey s l.cfg.keyPtr)
      (s.readU8 (l.cfg.dataPtr + RewOff.pdaBump))) s.callerProgramId = pubkeyToBytes (accKey s au))
    (off : ConcreteIsOffCurvePda (accKey s au)) :
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost l.cfg ep rc bd l.quoteVault dt s u ∧
      FrW s u (Wclaim l.cfg ep rc bd l.quoteVault dt) := by
  let b := (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
  let e := readEpoch s ep rs
  have hb : b ∈ e.unclaimed := List.mem_map_of_mem receipt
  have bounds := h.claim_bounds epoch hb
  have payoutLt : e.payout b < 2 ^ 64 :=
    Nat.lt_of_le_of_lt bounds.2.2.2 (splBalance s l.quoteVault).toNat_lt
  have formula (ha : 0 < b) (ht : 0 < e.totalBids) :
      floorMulDiv e.quotePot b
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) +
          s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat = e.payout b := by
    rw [u64_add_toNat_noWrap denomFit]
    unfold floorMulDiv Epoch.payout batchPayoutNat
    rw [ite_eq_right (show e.totalBids + e.virtBids ≠ 0 by omega)]
    rfl
  have zeroPay (hz : ¬ (0 < b ∧ 0 < e.totalBids)) : e.payout b = 0 := by
    have bidBound : e.claimedBids + b ≤ e.totalBids := bounds.1
    have b0 : b = 0 := by omega
    simp [Epoch.payout, b0, batchPayoutNat]
  apply handleClaimQuote_exists_framed valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam
  · intro hz
    exact h.sweepIn epoch receipt 0 (by
      change 0 = e.payout b
      exact (zeroPay hz).symm)
  · intro ha ht
    refine ⟨denomFit, ?_⟩
    change floorMulDiv e.quotePot b
      (s.readU64 (ep.dataPtr + EpochOff.totalBids) +
        s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
    rw [formula ha ht]
    exact payoutLt
  · intro r ha ht hr
    exact h.sweepIn epoch receipt r (hr.trans (formula ha ht))
  · intro r ha ht hr _
    have pay : r.toNat = e.payout b := hr.trans (formula ha ht)
    refine ⟨base, linked, callerLen, ?_, ?_, ?_, pda, off⟩
    · rw [pay]
      exact bounds.2.1
    · rw [pay]
      exact bounds.2.2.1
    · exact spl0.reamount (pay ▸ bounds.2.2.2) (pay ▸ credit)


/-- Layout separation for the exact claim footprint, including all retained receipt amounts. -/
structure ClaimAccountGeometry (l : Layout) (ep rc bd dt : AccountView)
    (before after : List (AccountView × List AccountView)) (pre post : List AccountView) : Prop where
  split : l.settledEpochs = before ++ (ep, pre ++ rc :: post) :: after
  activeQuote : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (l.cfg.dataPtr + RewOff.activeQuote) 8
  target : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt)
    (l.targetEscrow.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  activeData : ∀ a, l.activeEpoch = some a →
    EpochReadsOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) a l.activeReceipts
  activeFlag : ∀ a, l.activeEpoch = some a →
    ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (a.dataPtr + EpochOff.settled) 1
  others : ∀ p ∈ before ++ after,
    EpochReadsOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) p.1 p.2
  flags : ∀ p ∈ before ++ after,
    ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (p.1.dataPtr + EpochOff.settled) 1
  pot : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (ep.dataPtr + EpochOff.quotePot) 8
  total : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (ep.dataPtr + EpochOff.totalBids) 8
  virt : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (ep.dataPtr + EpochOff.virtBids) 8
  paid : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (ep.dataPtr + EpochOff.quotePaid) 8
  flag : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (ep.dataPtr + EpochOff.settled) 1
  receipts : ∀ r ∈ pre ++ post,
    ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (r.dataPtr + BidOff.amount) 8

/-- Recover the accounting effect from the compiled tail postcondition and its byte frame. -/
theorem claimPost_effect {l : Layout} {ep rc bd dt : AccountView} {s t : SvmState}
    {before after : List (AccountView × List AccountView)} {pre post : List AccountView}
    (h : RewardTraceInv l s) (geo : ClaimAccountGeometry l ep rc bd dt before after pre post)
    (denomFit : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (result : ClaimPost l.cfg ep rc bd l.quoteVault dt s t)
    (frame : FrW s t (Wclaim l.cfg ep rc bd l.quoteVault dt)) :
    ∃ f : ClaimEffect l ep rc s t,
      f.layout = { l with settledEpochs := before ++ (ep, pre ++ post) :: after } := by
  let e := readEpoch s ep (pre ++ rc :: post)
  let b := (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
  have epoch : (ep, pre ++ rc :: post) ∈ l.settledEpochs := by
    rw [geo.split]
    exact List.mem_append_right _ List.mem_cons_self
  have receipt : rc ∈ pre ++ rc :: post := List.mem_append_right _ List.mem_cons_self
  have member : b ∈ e.unclaimed := List.mem_map_of_mem receipt
  have bounds := h.claim_bounds epoch member
  change e.claimedBids + b ≤ e.totalBids ∧ e.claimedQuote + e.payout b ≤ e.quotePaid ∧
    e.payout b ≤ (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat ∧
    e.payout b ≤ (splBalance s l.quoteVault).toNat at bounds
  have remaining := h.epoch_backing epoch
  change e.remaining ≤ (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat at remaining
  have payoutLt : e.payout b < 2 ^ 64 :=
    Nat.lt_of_le_of_lt bounds.2.2.2 (splBalance s l.quoteVault).toNat_lt
  let payout := UInt64.ofNat (e.payout b)
  have pay : payout.toNat = e.payout b := UInt64.toNat_ofNat_of_lt payoutLt
  have tail : TailPost l.cfg ep rc bd l.quoteVault dt s t
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU64 (rc.dataPtr + BidOff.amount)) payout := by
    by_cases positive : 0 < b ∧ 0 < e.totalBids
    · apply result.2.2.2.2.1 positive.1 positive.2
      rw [pay, u64_add_toNat_noWrap denomFit]
      unfold Epoch.payout batchPayoutNat floorMulDiv
      rw [ite_eq_right (by omega : e.totalBids + e.virtBids ≠ 0)]
      rfl
    · have zero : b = 0 := by
        have bound := bounds.1
        omega
      have payZero : payout = 0 := by
        apply UInt64.toNat_inj.mp
        rw [pay]
        simp [Epoch.payout, zero, batchPayoutNat]
      rw [payZero]
      exact result.2.2.2.2.2 positive
  rcases tail with ⟨closed, _, _, bids, claimed, _, pending, rollover, _, quotePos, quoteZero, _⟩
  have bidsFit : (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + b < 2 ^ 64 :=
    Nat.lt_of_le_of_lt bounds.1 (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat_lt
  have bidsNat : (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat = e.claimedBids + b := by
    rw [bids, u64_add_toNat_noWrap bidsFit]
    rfl
  have claimedNat : (t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
      if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.quotePaid
        else e.claimedQuote + e.payout b := by
    change _ = (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then _ else _)
    change _ = e.claimedQuote + payout.toNat +
      (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids
        then e.quotePaid - (e.claimedQuote + payout.toNat) else 0) at claimed
    rw [pay] at claimed
    split
    · rename_i last
      rw [ite_eq_left last] at claimed
      have bound := bounds.2.1
      omega
    · rename_i last
      rw [ite_eq_right last] at claimed
      omega
  have amounts : (pre ++ post).map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat) =
      (pre ++ post).map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat) := by
    apply List.map_congr_left
    intro r hr
    rw [(geo.receipts r hr).read64 frame]
  refine ⟨⟨before, after, pre, post, geo.split, geo.activeQuote.read64 frame,
    fun a ha => (geo.activeData a ha).epoch_eq frame, ?_, geo.target.read64 frame,
    fun p hp => (geo.others p hp).epoch_eq frame, ?_, ?_, ?_, closed, ?_, ?_, ?_⟩, rfl⟩
  · intro a ha
    have flag := geo.activeFlag a ha
    exact frame _ (flag.disjoint _ ⟨Nat.le_refl _, by omega⟩)
  · intro p hp
    have flag := geo.flags p hp
    exact frame _ (flag.disjoint _ ⟨Nat.le_refl _, by omega⟩)
  · unfold readEpoch Epoch.close
    rw [geo.pot.read64 frame, geo.total.read64 frame, geo.virt.read64 frame,
      geo.paid.read64 frame, bidsNat, claimedNat, amounts]
    rfl
  · exact (frame _ (geo.flag.disjoint _ ⟨Nat.le_refl _, by omega⟩)).trans (h.epochs _ epoch).2
  · by_cases positive : 0 < payout.toNat
    · have balance := (quotePos positive).1
      have debit : payout.toNat ≤ (splBalance s l.quoteVault).toNat := by
        rw [pay]
        exact bounds.2.2.2
      rw [balance, u64_sub_toNat_noWrap debit, pay]
      exact Nat.sub_add_cancel bounds.2.2.2
    · have zero : payout = 0 := UInt64.toNat_inj.mp (by
        change payout.toNat = 0
        omega)
      rw [(quoteZero zero).1]
      have p0 : e.payout b = 0 := by
        rw [← pay, zero]
        rfl
      change (splBalance s l.quoteVault).toNat + e.payout b = _
      rw [p0, Nat.add_zero]
  · change (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat + e.payout b +
      (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.remaining - e.payout b else 0) = _
    change (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat =
      (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat -
        (payout.toNat + (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids
          then e.quotePaid - (e.claimedQuote + payout.toNat) else 0)) at pending
    rw [pay] at pending
    unfold Epoch.remaining at *
    simp only [← Nat.sub_sub] at pending
    by_cases last : 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids
    · rw [ite_eq_left last] at pending ⊢
      omega
    · rw [ite_eq_right last] at pending ⊢
      omega
  · change (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.remaining - e.payout b else 0)
    change (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids
          then e.quotePaid - (e.claimedQuote + payout.toNat) else 0) at rollover
    rw [pay, ← Nat.sub_sub] at rollover
    exact rollover

/-- Serialized claim entry and pre-state runtime requirements, without an effect certificate. -/
structure CompiledClaimInput (s : SvmState) (l : Layout) (ep rc bd au dt qm tp : AccountView)
    (before after : List (AccountView × List AccountView)) (pre post : List AccountView) where
  accs : List SerializedAccSpec
  ixLen : UInt64
  valid : ValidSerializedInput s ACC_MEM_LO accs ixLen
  len : 9 ≤ accs.length
  h0 : l.cfg = accPtr ACC_MEM_LO accs 0
  h1 : ep = accPtr ACC_MEM_LO accs 1
  h2 : rc = accPtr ACC_MEM_LO accs 2
  h3 : bd = accPtr ACC_MEM_LO accs 3
  h4 : au = accPtr ACC_MEM_LO accs 4
  h5 : l.quoteVault = accPtr ACC_MEM_LO accs 5
  h6 : dt = accPtr ACC_MEM_LO accs 6
  h7 : qm = accPtr ACC_MEM_LO accs 7
  h8 : tp = accPtr ACC_MEM_LO accs 8
  G : ClaimGuards s (UInt64.ofNat accs.length) l.cfg ep rc bd au l.quoteVault dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen)
  room : StackRoom s 457
  lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (s.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64
  denomFit : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
  credit : (splBalance s dt).toNat + (readEpoch s ep (pre ++ rc :: post)).payout
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat < 2 ^ 64
  spl0 : ConstructiveAuto.TransferInputsGeneral s tp l.quoteVault qm dt au 0
      (s.readU8 (l.cfg.dataPtr + RewOff.quoteDecimals))
  base : s.cpiBaselineMem = none
  linked : s.linkedCalleeProgs = []
  callerLen : s.callerProgramId.length = 32
  pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey s l.cfg.keyPtr)
      (s.readU8 (l.cfg.dataPtr + RewOff.pdaBump))) s.callerProgramId = pubkeyToBytes (accKey s au)
  off : ConcreteIsOffCurvePda (accKey s au)
  entry : DispatchAt ACC_MEM_LO s l.cfg 4
  accounts : ClaimAccountGeometry l ep rc bd dt before after pre post

/-- Claim accounting is extracted from the successful compiled handler and its exact frame. -/
theorem compiled_claim_discharge {s t : SvmState} {l : Layout} {ep rc bd au dt qm tp : AccountView}
    {before after : List (AccountView × List AccountView)} {pre post : List AccountView}
    (h : RewardTraceInv l s) (inputs : CompiledClaimInput s l ep rc bd au dt qm tp before after pre post)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    RewardChainStep l s { l with settledEpochs := before ++ (ep, pre ++ post) :: after } t := by
  have epoch : (ep, pre ++ rc :: post) ∈ l.settledEpochs := by
    rw [inputs.accounts.split]
    exact List.mem_append_right _ List.mem_cons_self
  have receipt : rc ∈ pre ++ rc :: post := List.mem_append_right _ List.mem_cons_self
  obtain ⟨u, handler, postcondition, frame⟩ := handleClaimQuote_exists_from_inv_framed h epoch receipt
    inputs.valid inputs.len inputs.h0 inputs.h1 inputs.h2 inputs.h3 inputs.h4 inputs.h5 inputs.h6
    inputs.h7 inputs.h8 inputs.G inputs.room inputs.lam inputs.denomFit inputs.credit inputs.spl0
    inputs.base inputs.linked inputs.callerLen inputs.pda inputs.off
  have eq := handler.symm.trans ((compiled_claim_iff inputs.entry).mp run)
  cases eq
  obtain ⟨effect, layout⟩ := claimPost_effect h inputs.accounts inputs.denomFit postcondition frame
  rw [← layout]
  exact .claim ACC_MEM_LO inputs.entry run effect

/-- Account and runtime prerequisites for a settlement execution, with no accounting certificates. -/
structure CompiledSettleInput (input : Ptr) (s : SvmState) (l : Layout)
    (ep au tm tp sink : AccountView) where
  entry : DispatchAt input s l.cfg 3
  active : l.activeEpoch = some ep
  c1 : AccountView.nextCursor l.cfg s = .ok ep s
  c2 : AccountView.nextCursor ep s = .ok au s
  c3 : AccountView.nextCursor au s = .ok l.targetEscrow s
  c4 : AccountView.nextCursor l.targetEscrow s = .ok tm s
  c5 : AccountView.nextCursor tm s = .ok tp s
  guards : SettleGuards s entry.n l.cfg ep au l.targetEscrow tm tp entry.pid
  geometry : GeoS l.cfg ep au l.targetEscrow tm tp sink
  accounts : SettleAccountGeometry l ep tm sink
  ready : SettleReady s entry.n l.cfg ep l.targetEscrow tm tp au sink

/-- Compiled initialization, settlement, claims, rollback, slot ticks, and SPL donations.
Start and bid execution extraction remains to be added to this relation. -/
inductive CompiledRewardStep : Layout → SvmState → Layout → SvmState → Prop
  | init {input : Ptr} {s t : SvmState} {l : Layout}
      (entry : DispatchAt input s l.cfg 0) (room : StackRoom s 144)
      (accounts : ∀ dex mkt perc pda qm ix, InitStamp s t l.cfg dex mkt perc pda qm ix →
        InitGeometry l.cfg perc dex mkt)
      (run : RewardModule.dispatch input s = .ok () t) : CompiledRewardStep l s l.init t
  | settle {input : Ptr} {s t : SvmState} {l : Layout} {ep au tm tp sink : AccountView}
      (inputs : CompiledSettleInput input s l ep au tm tp sink)
      (run : RewardModule.dispatch input s = .ok () t) : CompiledRewardStep l s (l.settle ep) t
  | claim {s t : SvmState} {l : Layout} {ep rc bd au dt qm tp : AccountView}
      {before after : List (AccountView × List AccountView)} {pre post : List AccountView}
      (inputs : CompiledClaimInput s l ep rc bd au dt qm tp before after pre post)
      (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
      CompiledRewardStep l s { l with settledEpochs := before ++ (ep, pre ++ post) :: after } t
  | revert {l : Layout} {s failed : SvmState} (input : Ptr) (code : UInt64)
      (run : RewardModule.dispatch input s = .err code failed) : CompiledRewardStep l s l s
  | slot (l : Layout) (s : SvmState) (next : UInt64) (mono : s.slot ≤ next) :
      CompiledRewardStep l s l { s with slot := next }
  | donation {l : Layout} {s t : SvmState} (increase : Donation l s t) : CompiledRewardStep l s l t

inductive CompiledRewardTrace : Layout → SvmState → Layout → SvmState → Prop
  | refl (l : Layout) (s : SvmState) : CompiledRewardTrace l s l s
  | step {l₀ l₁ l₂ : Layout} {s t u : SvmState} :
      CompiledRewardTrace l₀ s l₁ t → CompiledRewardStep l₁ t l₂ u → CompiledRewardTrace l₀ s l₂ u

theorem compiledRewardStep_to_chain {l l' : Layout} {s t : SvmState}
    (h : RewardTraceInv l s) (step : CompiledRewardStep l s l' t) : RewardChainStep l s l' t := by
  cases step with
  | init entry room accounts run =>
    obtain ⟨_, dex, mkt, perc, pda, qm, ix, _, stamp, _⟩ :=
      compiled_init_establishes_inv entry room run
    exact .init _ entry run (initStamp_effect stamp (accounts dex mkt perc pda qm ix stamp))
  | settle inputs run =>
    exact (compiled_settle_discharge h inputs.entry inputs.active inputs.c1 inputs.c2 inputs.c3
      inputs.c4 inputs.c5 inputs.guards inputs.geometry inputs.accounts inputs.ready run).2.1
  | claim inputs run => exact compiled_claim_discharge h inputs run
  | revert input code run => exact .revert input code run
  | slot next mono => exact .slot _ _ _ (by assumption)
  | donation increase => exact .donation increase

theorem compiledRewardTrace_to_chain {l₀ l : Layout} {s₀ s : SvmState}
    (h0 : RewardTraceInv l₀ s₀) (trace : CompiledRewardTrace l₀ s₀ l s) :
    RewardChainTrace l₀ s₀ l s := by
  induction trace with
  | refl => exact .refl _ _
  | step trace step ih =>
    have previous := ih h0
    exact previous.step (compiledRewardStep_to_chain (rewardChainTrace_preserves_inv h0 previous) step)

theorem compiledRewardTrace_preserves_inv {l₀ l : Layout} {s₀ s : SvmState}
    (h0 : RewardTraceInv l₀ s₀) (trace : CompiledRewardTrace l₀ s₀ l s) : RewardTraceInv l s :=
  rewardChainTrace_preserves_inv h0 (compiledRewardTrace_to_chain h0 trace)

theorem compiled_reward_claimQuote_liveness {l₀ l : Layout} {start s : SvmState}
    (h0 : RewardTraceInv l₀ start) (trace : CompiledRewardTrace l₀ start l s)
    {ep rc bd au dt qm tp : AccountView} {rs : List AccountView}
    (epoch : (ep, rs) ∈ l.settledEpochs) (receipt : rc ∈ rs)
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (a0 : l.cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : l.quoteVault = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) l.cfg ep rc bd au l.quoteVault dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (s.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (denomFit : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (credit : (splBalance s dt).toNat + (readEpoch s ep rs).payout
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat < 2 ^ 64)
    (spl0 : ConstructiveAuto.TransferInputsGeneral s tp l.quoteVault qm dt au 0
      (s.readU8 (l.cfg.dataPtr + RewOff.quoteDecimals)))
    (base : s.cpiBaselineMem = none) (linked : s.linkedCalleeProgs = [])
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey s l.cfg.keyPtr)
      (s.readU8 (l.cfg.dataPtr + RewOff.pdaBump))) s.callerProgramId = pubkeyToBytes (accKey s au))
    (off : ConcreteIsOffCurvePda (accKey s au))
    (ixLenPos : 1 ≤ ixLen) (opcode : s.readU8 (afterAccsPtr ACC_MEM_LO accs + 8) = 4) :
    ∃ u, RewardModule.dispatch ACC_MEM_LO s = .ok () u ∧
      ClaimPost l.cfg ep rc bd l.quoteVault dt s u := by
  have h := compiledRewardTrace_preserves_inv h0 trace
  apply reward_claimQuote_dispatch_exists valid ixLenPos opcode
  exact handleClaimQuote_exists_from_inv h epoch receipt valid len a0 h1 h2 h3 h4 h5 h6 h7 h8
    G room lam denomFit credit spl0 base linked callerLen pda off


theorem compiled_reward_settleEpoch_liveness {l₀ l : Layout} {start s : SvmState}
    (h0 : RewardTraceInv l₀ start) (trace : CompiledRewardTrace l₀ start l s)
    {input : Ptr} {n : UInt64} {ep au tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (active : l.activeEpoch = some ep)
    (parse : parseIxOnly input s = .ok (n, l.cfg, ix, pid) s)
    (c1 : AccountView.nextCursor l.cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok l.targetEscrow s)
    (c4 : AccountView.nextCursor l.targetEscrow s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n l.cfg ep au l.targetEscrow tm tp pid)
    (geo : GeoS l.cfg ep au l.targetEscrow tm tp sink)
    (ready : SettleReady s n l.cfg ep l.targetEscrow tm tp au sink)
    (len : decide (ix.len ≥ 1) = true) (op : s.readU8 ix.ptr = 3) :
    ∃ u, RewardModule.dispatch input s = .ok () u ∧
      SettlePost l.cfg ep l.targetEscrow tm sink s u := by
  have h := compiledRewardTrace_preserves_inv h0 trace
  obtain ⟨u, run, post, _⟩ := reward_settleEpoch_dispatch_exists parse c1 c2 c3 c4 c5 guards geo
    (ready.to_inputs h active) len op
  exact ⟨u, run, post⟩


private theorem compiledWitness_initial : RewardTraceInv traceWitnessLayout traceWitnessBefore := by
  constructor
  · decide +kernel
  · intro ep hep
    have eq : ep = settleWitnessAccount 1 := Option.some.inj hep.symm
    subst ep
    decide +kernel
  · intro ep hep
    have eq : ep = settleWitnessAccount 1 := Option.some.inj hep.symm
    subst ep
    decide +kernel
  · intro ep hep
    have eq : ep = settleWitnessAccount 1 := Option.some.inj hep.symm
    subst ep
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro hn
    cases hn
  · intro p hp
    cases hp
  · decide +kernel

private theorem compiledWitness_skip_step {a b c : Ptr} {n : UInt64}
    (nz : n ≠ 0) (next : AccountView.nextCursor a traceWitnessBefore = .ok b traceWitnessBefore)
    (rest : skipAccounts b (n - 1) traceWitnessBefore = .ok c traceWitnessBefore) :
    skipAccounts a n traceWitnessBefore = .ok c traceWitnessBefore := by
  rw [skipAccounts, dite_eq_right nz, bind_ok_iff]
  exact ⟨b, traceWitnessBefore, next, rest⟩

private theorem compiledWitness_parse :
    parseIxOnly ACC_MEM_LO traceWitnessBefore =
      .ok (6, settleWitnessAccount 0, ⟨settleWitnessAccount 6 + 8, 1⟩,
        settleWitnessAccount 6 + 9) traceWitnessBefore := by
  have skip : skipAccounts (settleWitnessAccount 0) 6 traceWitnessBefore =
      .ok (settleWitnessAccount 6) traceWitnessBefore := by
    apply compiledWitness_skip_step (b := settleWitnessAccount 1) (by decide +kernel) (by rfl)
    apply compiledWitness_skip_step (b := settleWitnessAccount 2) (by decide +kernel) (by rfl)
    apply compiledWitness_skip_step (b := settleWitnessAccount 3) (by decide +kernel) (by rfl)
    apply compiledWitness_skip_step (b := settleWitnessAccount 4) (by decide +kernel) (by rfl)
    apply compiledWitness_skip_step (b := settleWitnessAccount 5) (by decide +kernel) (by rfl)
    apply compiledWitness_skip_step (b := settleWitnessAccount 6) (by decide +kernel) (by rfl)
    rw [skipAccounts, dite_eq_left (by decide +kernel)]
    rfl
  unfold parseIxOnly
  rw [bind_ok_iff]
  refine ⟨6, traceWitnessBefore, rfl, ?_⟩
  rw [bind_ok_iff]
  exact ⟨settleWitnessAccount 6, traceWitnessBefore, skip, rfl⟩

private theorem compiledWitness_ready :
    SettleReady traceWitnessBefore 6 (settleWitnessAccount 0) (settleWitnessAccount 1)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 5)
      (settleWitnessAccount 2) (settleWitnessAccount 6) := by
  have zero : (traceWitnessBefore.readU64
      ((settleWitnessAccount 1).dataPtr + EpochOff.totalBids)).toNat = 0 := by decide +kernel
  constructor
  all_goals first
    | decide +kernel
    | exact ⟨by decide +kernel, by decide +kernel⟩
    | intro pos
      rw [zero] at pos
      exact (Nat.lt_irrefl 0 pos).elim

/-- The replacement geometry holds on the concrete pre-settlement witness. -/
theorem compiledWitness_geometry :
    SettleAccountGeometry traceWitnessLayout (settleWitnessAccount 1)
      (settleWitnessAccount 4) (settleWitnessAccount 6) := by
  constructor
  · constructor
    · decide +kernel
    · intro x hx hw
      have stack : STACK_MEM_HI.toNat ≤
          (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat := by decide +kernel
      have cfg : (settleWitnessAccount 0).dataPtr.toNat + 400 ≤
          (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat := by decide +kernel
      have ep : (settleWitnessAccount 1).dataPtr.toNat + 112 ≤
          (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat := by decide +kernel
      have esc : (settleWitnessAccount 3).dataPtr.toNat + 165 ≤
          (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat := by decide +kernel
      have tm : (settleWitnessAccount 4).dataPtr.toNat + 82 ≤
          (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat := by decide +kernel
      have sink : (settleWitnessAccount 6).dataPtr.toNat + 165 ≤
          (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat := by decide +kernel
      change Sp (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x at hx
      change Wsettle (settleWitnessAccount 0) (settleWitnessAccount 1) (settleWitnessAccount 3)
        (settleWitnessAccount 4) (settleWitnessAccount 6) x at hw
      unfold Wsettle Sp at hw
      unfold Sp at hx
      rcases hw with hw | hw | hw | hw | hw | hw
      all_goals omega
  · intro r hr
    cases hr
  · intro p hp
    cases hp
  · intro p hp
    cases hp

/-- A real opcode-three execution on `traceWitnessBefore`, with satisfiable geometry. -/
theorem compiledRewardTrace_nonvacuity :
    RewardTraceInv traceWitnessLayout traceWitnessBefore ∧
      ∃ u, CompiledRewardTrace traceWitnessLayout traceWitnessBefore
          (traceWitnessLayout.settle (settleWitnessAccount 1)) u ∧
        RewardModule.dispatch ACC_MEM_LO traceWitnessBefore = .ok () u ∧
        RewardTraceInv (traceWitnessLayout.settle (settleWitnessAccount 1)) u := by
  let entry : DispatchAt ACC_MEM_LO traceWitnessBefore traceWitnessLayout.cfg 3 :=
    ⟨6, ⟨settleWitnessAccount 6 + 8, 1⟩, settleWitnessAccount 6 + 9,
      compiledWitness_parse, by decide +kernel, by decide +kernel⟩
  have inputs : CompiledSettleInput ACC_MEM_LO traceWitnessBefore traceWitnessLayout
      (settleWitnessAccount 1) (settleWitnessAccount 2) (settleWitnessAccount 4)
      (settleWitnessAccount 5) (settleWitnessAccount 6) := by
    refine ⟨entry, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, compiledWitness_geometry,
      compiledWitness_ready⟩
    · constructor
      all_goals decide +kernel
    · constructor
      all_goals decide +kernel
  obtain ⟨u, handler, _, _⟩ := handleSettleEpoch_exists_fine inputs.entry.parse inputs.c1 inputs.c2 inputs.c3
    inputs.c4 inputs.c5 inputs.guards inputs.geometry
    (inputs.ready.to_inputs compiledWitness_initial inputs.active)
  have run := (compiled_settle_iff inputs.entry).mpr handler
  have trace := (CompiledRewardTrace.refl _ _).step (.settle inputs run)
  exact ⟨compiledWitness_initial, u, trace, run,
    compiledRewardTrace_preserves_inv compiledWitness_initial trace⟩

end Percolator.Verify.TypedRewardCompiledTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardCompiledTrace."
