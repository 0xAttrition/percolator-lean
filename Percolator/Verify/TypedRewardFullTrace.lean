import Percolator.Verify.TypedRewardCompiledTrace
import LeanSVM.Verify.StructUpdateAuto
import LeanSVM.Verify.CpiStaging

/-!
Compiled start and bid execution decomposition. The start result reuses the public
resolved-market accounting theorem. The bid result exposes the actual measured transfer
and the two final accounting stores, independently of any accounting certificate.
-/
namespace Percolator.Verify.TypedRewardFullTrace

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardModuleSpecs
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace

theorem compiled_start_tail_accounting (s s' : SvmState) (entryCfg : AccountView)
    (entry : DispatchAt ACC_MEM_LO s entryCfg 1)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () s') :
    ∃ (n : UInt64) (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
        percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (stTail : SvmState) (pulled : UInt64),
      let mktIsLive := decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg)) &&
        s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size &&
        s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET
      let mktStatus := if mktIsLive then s.readU8 (dataPtr mkt + MktOff.status) else 0
      let mktTerminal := !mktIsLive || mktStatus == STATUS_RESOLVED
      let availMkt := if mktIsLive then s.readU64 (dataPtr mkt + MktOff.rewardAccrued) else 0
      let totalPot := stTail.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
      let minBatch := stTail.readU64 (dataPtr cfg + RewOff.minBatchQuote)
      parseIxOnly ACC_MEM_LO s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok epochAcc s ∧ nextCursor epochAcc s = .ok dex s ∧
      nextCursor dex s = .ok mkt s ∧ nextCursor mkt s = .ok rewAuthPda s ∧
      nextCursor rewAuthPda s = .ok quoteMint s ∧ nextCursor quoteMint s = .ok dexVault s ∧
      nextCursor dexVault s = .ok quoteVault s ∧ nextCursor quoteVault s = .ok quoteTokProg s ∧
      nextCursor quoteTokProg s = .ok percProg s ∧
      (availMkt = 0 → stTail = s ∧ pulled = 0) ∧
      (0 < availMkt →
        pulled = stTail.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64)) ∧
      startEpochTail cfg epochAcc mktTerminal pulled stTail = .ok () s' ∧
      (StackRoom stTail 57 →
        ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat →
        ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat →
        (dataPtr cfg).toNat + 400 < 2 ^ 64 →
        (dataPtr epochAcc).toNat + 112 < 2 ^ 64 →
        spansDisjoint (dataPtr cfg) 400 (dataPtr epochAcc) 112 →
        (totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)) ∧
        (totalPot < minBatch → mktTerminal = true ∧ 0 < totalPot) ∧
        s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = s'.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) + s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) =
          totalPot ∧
        (mktTerminal = true ∧ (totalPot < minBatch ∨ totalPot = 1) →
          0 < totalPot ∧
          s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
          s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
          s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
          s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
          ∀ B : Nat, 0 < B →
            epochQuotePaidNat totalPot.toNat B 0 = totalPot.toNat ∧
            epochRolloverNat totalPot.toNat B 0 = 0)) := by
  exact rewardModule_startEpoch_resolved_submin_clears ACC_MEM_LO s s'
    ((compiled_start_iff entry).mp run)

/-- The runtime continuation after receipt initialization or receipt validation. -/
def bidCreditTail (cfg ep rc bidder src esc mint tok : AccountView) (amount epId : UInt64) :
    SolanaM Unit := do
  let preBal ← loadU64 esc.dataPtr 64
  let dec ← loadU8 cfg.dataPtr RewOff.targetDecimals
  tokenTransferChecked tok src mint esc bidder amount dec
  let postBal ← loadU64 esc.dataPtr 64
  let received ← checkedSub64 postBal preBal Err.arithmeticOverflow
  SolanaM.require (received > 0) PErr.invalidParams
  let newTot ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.totalBids) received
  let virt ← loadU64 ep.dataPtr EpochOff.virtBids
  let _ ← checkedAdd64 newTot virt
  let newRec ← checkedAdd64 (← loadU64 rc.dataPtr BidOff.amount) received
  storeU64 ep.dataPtr EpochOff.totalBids newTot
  storeU64 rc.dataPtr BidOff.amount newRec
  log64 EVT_SUBMIT_BID epId received newRec newTot

/-- Exact measured credit and final stores of the shared bid continuation. -/
theorem bidCreditTail_spec {s t : SvmState} {cfg ep rc bidder src esc mint tok : AccountView}
    {amount epId : UInt64}
    (run : bidCreditTail cfg ep rc bidder src esc mint tok amount epId s = .ok () t) :
    ∃ post : SvmState, ∃ received newTot newRec : UInt64,
      tokenTransferChecked tok src mint esc bidder amount
          (s.readU8 (cfg.dataPtr + RewOff.targetDecimals)) s = .ok () post ∧
      received.toNat = (splBalance post esc).toNat - (splBalance s esc).toNat ∧
      0 < received.toNat ∧
      newTot.toNat = (post.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + received.toNat ∧
      newRec.toNat = (post.readU64 (rc.dataPtr + BidOff.amount)).toNat + received.toNat ∧
      newTot.toNat + (post.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 ∧
      t.mem = ((post.writeU64 (ep.dataPtr + EpochOff.totalBids) newTot).writeU64
        (rc.dataPtr + BidOff.amount) newRec).mem := by
  unfold bidCreditTail at run
  svm_symexec run 2
  obtain ⟨value, post, transfer, run⟩ := SymExec.step_bind run
  cases value
  svm_symexec run
  let received := post.readU64 (esc.dataPtr + 64) - s.readU64 (esc.dataPtr + 64)
  refine ⟨post, received, post.readU64 (ep.dataPtr + EpochOff.totalBids) + received,
    post.readU64 (rc.dataPtr + BidOff.amount) + received,
    transfer, ?_, ?_, ?_, ?_, hadd_1, ?_⟩
  · exact u64_sub_toNat_noWrap hsub
  · exact UInt64.lt_iff_toNat_lt.mp hreq
  · exact u64_add_toNat_noWrap hadd
  · exact u64_add_toNat_noWrap hadd_2
  · rw [hlog_1, hpost₂, hpost₁]

/-- Both compiled receipt branches reach the same measured-credit continuation. -/
theorem compiled_bid_credit_tail {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt ACC_MEM_LO s cfg 2)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    ∃ ep rc bidder src esc mint tok : AccountView, ∃ amount epId : UInt64, ∃ z : SvmState,
      bidCreditTail cfg ep rc bidder src esc mint tok amount epId z = .ok () t := by
  have h := (compiled_bid_iff entry).mp run
  unfold handleSubmitBid checkRewardCfg checkEpochAcc at h
  simp only [bind_assoc] at h
  svm_symexec h
  have same := entry.parse.symm.trans hparse
  cases same
  obtain ⟨slot, z, clock, h⟩ := SymExec.step_bind h
  svm_symexec h
  rcases (do_ite_ok_iff ..).mp h with ⟨fresh, h⟩ | ⟨topup, h⟩
  · iterate 8 obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
    exact ⟨_, _, _, _, _, _, _, _, _, _, h⟩
  · iterate 9 obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
    exact ⟨_, _, _, _, _, _, _, _, _, _, h⟩

/-- The accounting projection uses the runtime epoch offsets, including the two claim counters. -/
svm_struct StartEpochWords where
  settled : u8 @ 4
  quotePot : u64 @ 48
  virtBids : u64 @ 56
  totalBids : u64 @ 64
  quotePaid : u64 @ 72
  claimedQuote : u64 @ 96
  claimedBids : u64 @ 104

/-- The exact suffix of `startEpochTail`, after its arithmetic and clock calls. -/
def startEpochStores (cfg ep : AccountView) (slot endSlot newId pot roll virt : UInt64) :
    SolanaM Unit := do
  zeroWords ep.dataPtr 0 (EpochOff.size >>> 3)
  storeU32 ep.dataPtr EpochOff.magic MAGIC_EPOCH
  storeU8 ep.dataPtr EpochOff.settled 0
  pubkeyCopy (ep.dataPtr + EpochOff.cfg) cfg.keyPtr
  storeU64 ep.dataPtr EpochOff.epochId newId
  storeU64 ep.dataPtr EpochOff.quotePot pot
  storeU64 ep.dataPtr EpochOff.virtBids virt
  storeU64 ep.dataPtr EpochOff.startSlot slot
  storeU64 ep.dataPtr EpochOff.endSlot endSlot
  pubkeyCopy (cfg.dataPtr + RewOff.activeEpochAcc) ep.keyPtr
  storeU64 cfg.dataPtr RewOff.activeEpochId newId
  storeU64 cfg.dataPtr RewOff.activeQuote pot
  storeU64 cfg.dataPtr RewOff.rolloverQuote roll
  log64 EVT_EPOCH_START newId pot virt endSlot

/-- Start writes establish all epoch counters and preserve the pending-claims bucket exactly. -/
theorem startEpochStores_accounting {s t : SvmState} {cfg ep : AccountView}
    {slot endSlot newId pot roll virt : UInt64}
    (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (separate : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (run : startEpochStores cfg ep slot endSlot newId pot roll virt s = .ok () t) :
    readEpoch t ep [] = ⟨pot.toNat, 0, virt.toNat, 0, 0, 0, []⟩ ∧
    t.readU8 (ep.dataPtr + EpochOff.settled) = 0 ∧
    t.readU64 (cfg.dataPtr + RewOff.activeQuote) = pot ∧
    t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) = roll ∧
    t.readU64 (cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (cfg.dataPtr + RewOff.pendingClaims) := by
  unfold startEpochStores at run
  svm_symexec run
  have cleared := StartEpochWords.zeroWords_read ep.dataPtr epValid hzero
  have total : s₁.readU64 (ep.dataPtr + EpochOff.totalBids) = 0 :=
    congrArg StartEpochWords.totalBids cleared
  have paid : s₁.readU64 (ep.dataPtr + EpochOff.quotePaid) = 0 :=
    congrArg StartEpochWords.quotePaid cleared
  have claimedQuote : s₁.readU64 (ep.dataPtr + EpochOff.claimedQuote) = 0 :=
    congrArg StartEpochWords.claimedQuote cleared
  have claimedBids : s₁.readU64 (ep.dataPtr + EpochOff.claimedBids) = 0 :=
    congrArg StartEpochWords.claimedBids cleared
  have potT : t.readU64 (ep.dataPtr + EpochOff.quotePot) = pot := by svm_pres_close
  have virtT : t.readU64 (ep.dataPtr + EpochOff.virtBids) = virt := by svm_pres_close
  have totalT : t.readU64 (ep.dataPtr + EpochOff.totalBids) =
      s₁.readU64 (ep.dataPtr + EpochOff.totalBids) := by svm_pres_close
  have paidT : t.readU64 (ep.dataPtr + EpochOff.quotePaid) =
      s₁.readU64 (ep.dataPtr + EpochOff.quotePaid) := by svm_pres_close
  have claimedQuoteT : t.readU64 (ep.dataPtr + EpochOff.claimedQuote) =
      s₁.readU64 (ep.dataPtr + EpochOff.claimedQuote) := by svm_pres_close
  have claimedBidsT : t.readU64 (ep.dataPtr + EpochOff.claimedBids) =
      s₁.readU64 (ep.dataPtr + EpochOff.claimedBids) := by svm_pres_close
  constructor
  · unfold readEpoch
    rw [potT, virtT, totalT, paidT, claimedQuoteT, claimedBidsT, total, paid, claimedQuote, claimedBids]
    rfl
  · clear potT virtT totalT paidT claimedQuoteT claimedBidsT total paid claimedQuote claimedBids cleared
    refine ⟨?_, ?_, ?_, ?_⟩
    · svm_pres_close
    · have act := cfgValid.field_noWrap (off := RewOff.activeQuote) (w := 8) (by decide)
      have roll := cfgValid.field_noWrap (off := RewOff.rolloverQuote) (w := 8) (by decide)
      have reads : t.readU64 (cfg.dataPtr + RewOff.activeQuote) =
          s₁₃.readU64 (cfg.dataPtr + RewOff.activeQuote) :=
        readU64_eq_of_mem_eq fun _ _ => congrFun hlog_1 _
      rw [reads, hs₁₃, readU64_writeU64_disjoint_span _ _ _ _ roll.2.1 act.2.1 (by
        unfold spansDisjoint
        rw [act.1, roll.1]
        change _ + 368 + 8 ≤ _ + 360 ∨ _ + 360 + 8 ≤ _ + 368
        omega), hs₁₂, SvmState.readU64_writeU64_same]
    · have reads : t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
          s₁₃.readU64 (cfg.dataPtr + RewOff.rolloverQuote) :=
        readU64_eq_of_mem_eq fun _ _ => congrFun hlog_1 _
      rw [reads, hs₁₃, SvmState.readU64_writeU64_same]
    · svm_pres_close

/-- The start suffix writes only its new epoch, its cfg, and runtime stack scratch. -/
theorem startEpochStores_frame {s t : SvmState} {cfg ep : AccountView}
    {slot endSlot newId pot roll virt : UInt64}
    (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (run : startEpochStores cfg ep slot endSlot newId pot roll virt s = .ok () t) :
    MemStackOr s t (fun x => inSpan cfg.dataPtr 400 x ∨ inSpan ep.dataPtr 112 x) := by
  unfold startEpochStores at run
  svm_symexec run
  svm_pres_close

/-- The terminal-dust branch raises the effective cap to the whole measured available pot. -/
theorem startEpochPot_min (total cap : UInt64) (dust : Bool) :
    (if dust || total ≤ cap then total else cap).toNat =
      min total.toNat (if dust then total.toNat else cap.toNat) := by
  cases dust
  · by_cases h : total ≤ cap
    · simp only [Bool.false_or, decide_eq_true h, ↓reduceIte, Bool.false_eq_true]
      exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)).symm
    · have le : cap.toNat ≤ total.toNat := by
        have nh := mt UInt64.le_iff_toNat_le.mpr h
        omega
      simp only [Bool.false_or, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      exact (Nat.min_eq_right le).symm
  · simp

/-- Execution reaches the real stores with a capped pot and exact nonwrapping remainder. -/
theorem startEpochTail_store_decomposition {s t : SvmState} {cfg ep : AccountView}
    {terminal : Bool} {pulled : UInt64}
    (run : startEpochTail cfg ep terminal pulled s = .ok () t) :
    let available := (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + pulled.toNat
    let total := s.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + pulled
    let dust := terminal && (total < s.readU64 (cfg.dataPtr + RewOff.minBatchQuote) || total == 1)
    ∃ (cap : UInt64) (afterCap : SvmState) (pot roll virt slot endSlot newId : UInt64) (z : SvmState),
      maxEpochPotU64 (s.readU64 (cfg.dataPtr + RewOff.reserveRateE6)) s = .ok cap afterCap ∧
      pot.toNat = min available (if dust then available else cap.toNat) ∧
      roll.toNat = available - pot.toNat ∧
      startEpochStores cfg ep slot endSlot newId pot roll virt z = .ok () t := by
  unfold startEpochTail at run
  svm_symexec run
  obtain ⟨cap, afterCap, capRun, run⟩ := SymExec.step_bind run
  let total := s.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + pulled
  let dust := terminal && (total < s.readU64 (cfg.dataPtr + RewOff.minBatchQuote) || total == 1)
  let pot : UInt64 := if dust || total ≤ cap then total else cap
  have totalNat := u64_add_toNat_noWrap hadd
  have potNat : pot.toNat = min total.toNat (if dust then total.toNat else cap.toNat) :=
    startEpochPot_min total cap dust
  have potLe : pot.toNat ≤ total.toNat := by
    rw [potNat]
    exact Nat.min_le_left _ _
  have rollNat := u64_sub_toNat_noWrap (a := total) (b := pot) potLe
  rcases (do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨_, run⟩
  all_goals
    obtain ⟨virt, afterVirt, _, run⟩ := SymExec.step_bind run
    iterate 5 obtain ⟨_, _, _, run⟩ := SymExec.step_bind run
    refine ⟨cap, afterCap, pot, total - pot, virt, _, _, _, _, capRun, ?_, ?_, run⟩
    · simpa only [total, dust, totalNat] using potNat
    · simpa only [total, totalNat] using rollNat

/-- Read back both credited words and the precise two-store frame after the measured transfer. -/
theorem bidCreditTail_accounting {s t : SvmState} {cfg ep rc bidder src esc mint tok : AccountView}
    {amount epId : UInt64}
    (epValid : SpanValid ep.dataPtr 112) (rcValid : SpanValid rc.dataPtr 120)
    (separate : spansDisjoint ep.dataPtr 112 rc.dataPtr 120)
    (run : bidCreditTail cfg ep rc bidder src esc mint tok amount epId s = .ok () t) :
    ∃ (post : SvmState) (received : Nat),
      tokenTransferChecked tok src mint esc bidder amount
        (s.readU8 (cfg.dataPtr + RewOff.targetDecimals)) s = .ok () post ∧
      (splBalance post esc).toNat = (splBalance s esc).toNat + received ∧
      0 < received ∧
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat =
        (post.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + received ∧
      (t.readU64 (rc.dataPtr + BidOff.amount)).toNat =
        (post.readU64 (rc.dataPtr + BidOff.amount)).toNat + received ∧
      memEqOutside t.mem post.mem (fun x =>
        inSpan (ep.dataPtr + EpochOff.totalBids) 8 x ∨ inSpan (rc.dataPtr + BidOff.amount) 8 x) := by
  obtain ⟨post, received, newTot, newRec, transfer, delta, positive, total, receipt, _, finalMem⟩ :=
    bidCreditTail_spec run
  have epField := epValid.field_noWrap (off := EpochOff.totalBids) (w := 8) (by decide)
  have rcField := rcValid.field_noWrap (off := BidOff.amount) (w := 8) (by decide)
  have fields : spansDisjoint (rc.dataPtr + BidOff.amount) 8 (ep.dataPtr + EpochOff.totalBids) 8 := by
    unfold spansDisjoint at separate ⊢
    rw [epField.1, rcField.1]
    change ep.dataPtr.toNat + 112 ≤ rc.dataPtr.toNat ∨
      rc.dataPtr.toNat + 120 ≤ ep.dataPtr.toNat at separate
    change rc.dataPtr.toNat + 112 + 8 ≤ ep.dataPtr.toNat + 64 ∨
      ep.dataPtr.toNat + 64 + 8 ≤ rc.dataPtr.toNat + 112
    omega
  have reads (p : Ptr) : t.readU64 p =
      ((post.writeU64 (ep.dataPtr + EpochOff.totalBids) newTot).writeU64
        (rc.dataPtr + BidOff.amount) newRec).readU64 p :=
    readU64_eq_of_mem_eq fun _ _ => congrFun finalMem _
  refine ⟨post, received.toNat, transfer, ?_, positive, ?_, ?_, ?_⟩
  · omega
  · rw [reads, readU64_writeU64_disjoint_span _ _ _ _ rcField.2.1 epField.2.1 fields,
      SvmState.readU64_writeU64_same]
    exact total
  · rw [reads, SvmState.readU64_writeU64_same]
    exact receipt
  · intro x outside
    rw [congrFun finalMem x,
      mem_writeU64_outside_span _ _ _ _ rcField.2.1 (fun hx => outside (Or.inr hx)),
      mem_writeU64_outside_span _ _ _ _ epField.2.1 (fun hx => outside (Or.inl hx))]

/-- Both compiled receipt branches credit the measured delta, with no fixed-transfer-amount assumption. -/
theorem compiled_bid_measured_credit {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt ACC_MEM_LO s cfg 2)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    ∃ (ep rc bidder src esc mint tok : AccountView) (amount : UInt64)
      (before post : SvmState) (received newTot newRec : UInt64),
      tokenTransferChecked tok src mint esc bidder amount
        (before.readU8 (cfg.dataPtr + RewOff.targetDecimals)) before = .ok () post ∧
      received.toNat = (splBalance post esc).toNat - (splBalance before esc).toNat ∧
      0 < received.toNat ∧
      newTot.toNat = (post.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + received.toNat ∧
      newRec.toNat = (post.readU64 (rc.dataPtr + BidOff.amount)).toNat + received.toNat ∧
      newTot.toNat + (post.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 ∧
      t.mem = ((post.writeU64 (ep.dataPtr + EpochOff.totalBids) newTot).writeU64
        (rc.dataPtr + BidOff.amount) newRec).mem := by
  obtain ⟨ep, rc, bidder, src, esc, mint, tok, amount, epId, before, tail⟩ :=
    compiled_bid_credit_tail entry run
  obtain ⟨post, received, newTot, newRec, facts⟩ := bidCreditTail_spec tail
  exact ⟨ep, rc, bidder, src, esc, mint, tok, amount, before, post, received, newTot, newRec, facts⟩

/-- The actual start tail stores `min (rollover + pulled) cap`, including terminal dust. -/
theorem startEpochTail_capped_accounting {s t : SvmState} {cfg ep : AccountView}
    {terminal : Bool} {pulled : UInt64}
    (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (separate : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (run : startEpochTail cfg ep terminal pulled s = .ok () t) :
    let available := (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + pulled.toNat
    let total := s.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + pulled
    let dust := terminal && (total < s.readU64 (cfg.dataPtr + RewOff.minBatchQuote) || total == 1)
    ∃ (cap : UInt64) (afterCap : SvmState) (virt : UInt64),
      maxEpochPotU64 (s.readU64 (cfg.dataPtr + RewOff.reserveRateE6)) s = .ok cap afterCap ∧
      (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat =
        min available (if dust then available else cap.toNat) ∧
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
        available - (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat ∧
      readEpoch t ep [] =
        ⟨(t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat, 0, virt.toNat, 0, 0, 0, []⟩ ∧
      t.readU8 (ep.dataPtr + EpochOff.settled) = 0 := by
  obtain ⟨cap, afterCap, pot, roll, virt, slot, endSlot, newId, z, capRun, potNat, rollNat, stores⟩ :=
    startEpochTail_store_decomposition run
  obtain ⟨epoch, flag, active, rollover, _⟩ :=
    startEpochStores_accounting cfgValid epValid separate stores
  refine ⟨cap, afterCap, virt, capRun, ?_, ?_, ?_, flag⟩
  · rw [active]
    exact potNat
  · rw [active, rollover]
    exact rollNat
  · rw [active]
    exact epoch

/-- Address-only separation for every previously settled epoch and its remaining receipts. -/
structure StartStoreGeometry (l : Layout) (ep : AccountView) : Prop where
  data : ∀ p ∈ l.settledEpochs,
    EpochReadsOutside (stackOrRegion (fun x => inSpan l.cfg.dataPtr 400 x ∨ inSpan ep.dataPtr 112 x))
      p.1 p.2
  flags : ∀ p ∈ l.settledEpochs,
    ReadOutside (stackOrRegion (fun x => inSpan l.cfg.dataPtr 400 x ∨ inSpan ep.dataPtr 112 x))
      (p.1.dataPtr + EpochOff.settled) 1

/-- The start stores preserve every tracked settled epoch, without bounding their number. -/
theorem startEpochStores_settled_frame {s t : SvmState} {l : Layout} {ep : AccountView}
    {slot endSlot newId pot roll virt : UInt64}
    (cfgValid : SpanValid l.cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (geometry : StartStoreGeometry l ep)
    (run : startEpochStores l.cfg ep slot endSlot newId pot roll virt s = .ok () t) :
    SettledFrame l s t := by
  have frame := startEpochStores_frame cfgValid epValid run
  constructor
  · intro p member
    exact (geometry.data p member).epoch_eq frame
  · intro p member
    have flag := geometry.flags p member
    exact frame _ (flag.disjoint _ ⟨Nat.le_refl _, by omega⟩)

/-- The cap calculation touches only stack scratch and spends at most eight bytes. -/
theorem maxEpochPot_frame {r cap : UInt64} {s t : SvmState}
    (room : StackRoom s 8) (run : maxEpochPotU64 r s = .ok cap t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  unfold maxEpochPotU64 at run
  split at run
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    exact ⟨SymExec.SymFrame.refl _ _, StackStep.refl _ _⟩
  · dsimp only at run
    split at run
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
      exact ⟨SymExec.SymFrame.refl _ _, StackStep.refl _ _⟩
    · svm_symexec run
      exact ⟨hframe, hstack⟩

/-- Virtual-bid arithmetic touches only stack scratch and spends at most eight bytes. -/
theorem computeVirtBids_frame {q r v : UInt64} {s t : SvmState}
    (room : StackRoom s 8) (run : computeVirtBidsU64 q r s = .ok v t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  unfold computeVirtBidsU64 at run
  split at run
  all_goals
    svm_symexec run
    exact ⟨hframe, hstack⟩

/-- The compiled clock reader preserves account memory and spends forty stack bytes. -/
theorem getSlot_frame {s t : SvmState} {v : UInt64}
    (room : StackRoom s 41) (run : getSlot s = .ok v t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 40 := by
  unfold getSlot at run
  svm_symexec run
  refine ⟨?_, hstack⟩
  exact hframe.weaken_below (by
    intro x hx
    left
    have hi : s.stackSp.toNat < 2 ^ 64 := by
      have := room.2
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega
    have hx := (SymExec.WSpan.iff_inSpanNat (by omega)).mp hx
    exact Nat.lt_of_lt_of_le hx.2 (by omega))

/-- The entire start suffix preserves pending claims and frames all other account data. -/
theorem startEpochTail_framed {s t : SvmState} {cfg ep : AccountView}
    {terminal : Bool} {pulled : UInt64}
    (room : StackRoom s 57)
    (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (separate : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (run : startEpochTail cfg ep terminal pulled s = .ok () t) :
    MemStackOr s t (fun x => inSpan cfg.dataPtr 400 x ∨ inSpan ep.dataPtr 112 x) ∧
      t.readU64 (cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (cfg.dataPtr + RewOff.pendingClaims) := by
  unfold startEpochTail at run
  svm_symexec run
  obtain ⟨cap, afterCap, capRun, run⟩ := SymExec.step_bind run
  obtain ⟨capFrame, capStack⟩ := maxEpochPot_frame (room.mono (by decide)) capRun
  rcases (do_ite_ok_iff ..).mp run with ⟨dust, run⟩ | ⟨dust, run⟩
  all_goals
    obtain ⟨virt, afterVirt, virtRun, run⟩ := SymExec.step_bind run
    have capRoom : StackRoom afterCap 49 := by
      have := room.1
      have := room.2
      unfold StackStep at capStack
      constructor
      · omega
      · omega
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp virtRun
    svm_symexec run
    obtain ⟨slot, afterClock, clockRun, run⟩ := SymExec.step_bind run
    obtain ⟨clockFrame, clockStack⟩ := getSlot_frame (capRoom.mono (by decide)) clockRun
    svm_symexec run 3
    have suffix := startEpochStores_frame cfgValid epValid run
    obtain ⟨_, _, _, _, pending⟩ := startEpochStores_accounting cfgValid epValid separate run
    constructor
    · svm_pres_close
    · apply pending.trans
      svm_pres_close
  · obtain ⟨virtFrame, virtStack⟩ := computeVirtBids_frame (capRoom.mono (by decide)) virtRun
    have virtRoom : StackRoom afterVirt 41 := by
      have := capRoom.1
      have := capRoom.2
      unfold StackStep at virtStack
      constructor
      · omega
      · omega
    svm_symexec run
    obtain ⟨slot, afterClock, clockRun, run⟩ := SymExec.step_bind run
    obtain ⟨clockFrame, clockStack⟩ := getSlot_frame virtRoom clockRun
    svm_symexec run 3
    have suffix := startEpochStores_frame cfgValid epValid run
    obtain ⟨_, _, _, _, pending⟩ := startEpochStores_accounting cfgValid epValid separate run
    constructor
    · svm_pres_close
    · apply pending.trans
      svm_pres_close

/-- The complete start suffix preserves every previously settled epoch and receipt. -/
theorem startEpochTail_settled_frame {s t : SvmState} {l : Layout} {ep : AccountView}
    {terminal : Bool} {pulled : UInt64}
    (room : StackRoom s 57)
    (cfgValid : SpanValid l.cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (separate : spansDisjoint l.cfg.dataPtr 400 ep.dataPtr 112)
    (geometry : StartStoreGeometry l ep)
    (run : startEpochTail l.cfg ep terminal pulled s = .ok () t) : SettledFrame l s t := by
  have frame := (startEpochTail_framed room cfgValid epValid separate run).1
  constructor
  · intro p member
    exact (geometry.data p member).epoch_eq frame
  · intro p member
    have flag := geometry.flags p member
    exact frame _ (flag.disjoint _ ⟨Nat.le_refl _, by omega⟩)

/-- The complete start suffix preserves a quote-vault balance outside its two account spans. -/
theorem startEpochTail_quote_frame {s t : SvmState} {cfg ep quoteVault : AccountView}
    {terminal : Bool} {pulled : UInt64}
    (room : StackRoom s 57)
    (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (separate : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (quote : ReadOutside (stackOrRegion (fun x => inSpan cfg.dataPtr 400 x ∨ inSpan ep.dataPtr 112 x))
      (quoteVault.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8)
    (run : startEpochTail cfg ep terminal pulled s = .ok () t) :
    splBalance t quoteVault = splBalance s quoteVault :=
  quote.read64 (startEpochTail_framed room cfgValid epValid separate run).1

def claimEntries (dex mkt auth mint vault dest tok : AccountView) : List MetaEntry :=
  [(dex, 1, 0), (mkt, 1, 0), (auth, 0, 1), (mint, 0, 0), (vault, 1, 0), (dest, 1, 0), (tok, 0, 0)]

def claimMarshal (buf : Ptr) (prog dex mkt auth mint vault dest tok : AccountView) (amount : UInt64) :
    SolanaM Unit := do
  storeU8 (buf + 544) 0 IxOp.claimReward
  storeU64 (buf + 544) 1 amount
  writeMetasList (buf + 40) (claimEntries dex mkt auth mint vault dest tok)
  writeInfosList (buf + 152) [dex, mkt, auth, mint, vault, dest, tok]
  writeInstruction buf prog.keyPtr (buf + 40) 7 (buf + 544) 9

def claimBody (prog dex mkt auth mint vault dest tok : AccountView) (amount : UInt64)
    (cfg : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 632
  claimMarshal buf prog dex mkt auth mint vault dest tok amount
  let groups ← writeRewPdaSeeds (buf + 560) cfg bump
  let rc ← sysInvokeSignedC buf (buf + 152) 7 groups 1
  SolanaM.require (rc == 0) rc

theorem bind_load64 {α : Type} (p off : Ptr) (f : UInt64 → SolanaM α) (s : SvmState) :
    (loadU64 p off >>= f) s = f (s.readU64 (p + off)) s := rfl

theorem claimBody_eq (prog : AccountView) (table : Ptr) (amount : UInt64) (cfg : Ptr) (bump : UInt8)
    (s : SvmState) :
    cpiClaimReward prog table amount cfg bump s =
      claimBody prog (s.readU64 (table + 0)) (s.readU64 (table + 8)) (s.readU64 (table + 16))
        (s.readU64 (table + 24)) (s.readU64 (table + 32)) (s.readU64 (table + 40))
        (s.readU64 (table + 48)) amount cfg bump s := by
  unfold cpiClaimReward
  rw [bind_load64, bind_load64, bind_load64, bind_load64, bind_load64, bind_load64, bind_load64]
  simp only [claimBody, claimMarshal, claimEntries, writeMetasList, writeInfosList,
    bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd, UInt64.add_zero]

/-- Wire recovery for the actual seven-account reward-claim CPI. -/
theorem claimBody_wire {prog dex mkt auth mint vault dest tok : AccountView}
    {amount : UInt64} {cfg : Ptr} {bump : UInt8} {s t : SvmState}
    (room : StackRoom s 633)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], WireAuto.CpiBufAuto.inAccMem a 88)
    (run : claimBody prog dex mkt auth mint vault dest tok amount cfg bump s = .ok () t) :
    let buf := s.stackSp - 632
    let L := metasFirstLayout buf (claimEntries dex mkt auth mint vault dest tok)
      [dex, mkt, auth, mint, vault, dest, tok] (buf + 560 + 56) 1
    ∃ u, CpiInvokeSpec s u L.call prog ⟨buf + 544, 9⟩ L.entries L.views ∧
      SignedCpiCallSpec L.call u t ∧ AccountFrameAuto.StepFrame (writableByte L.call u) 632 s t := by
  intro buf L
  have bg : CpiScratchBudget s 632 buf :=
    ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr (by exact room.1), rfl⟩
  have fits : L.Fits buf s.stackSp :=
    bg.fits_metasFirst (by decide : 40 + 16 * 7 + 56 * 7 ≤ 632)
      (by
        change 7 ≤ 255
        decide) (by
        change 7 ≤ 255
        decide)
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, wire, scratch, _, metas, infos, hdr, _, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544) prog IxOp.claimReward amount bg
      fits mems rfl rfl rfl (by decide) (by
        change 40 + 16 * 7 ≤ 544
        decide) (by
        change 152 + 56 * 7 ≤ 544
        decide) (by decide)
  have marshal : claimMarshal buf prog dex mkt auth mint vault dest tok amount
      { s with stackSp := buf } = .ok () u := by
    obtain ⟨_, v, h1, h2⟩ := (bind_ok_iff ..).mp hOp
    exact (bind_ok_iff ..).mpr ⟨(), v, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2,
      (bind_ok_iff ..).mpr ⟨(), sM, hM, (bind_ok_iff ..).mpr ⟨(), sI, hI, hX⟩⟩⟩⟩
  unfold claimBody at run
  obtain ⟨b, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hb, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [show (((632 : UInt64) + 7) &&& 0xfffffffffffffff8) = 632 by decide] at hb
  subst b
  obtain ⟨_, actual, prep, run⟩ := (bind_ok_iff ..).mp run
  have eq := prep.symm.trans marshal
  cases eq
  obtain ⟨groups, z, seeds, run⟩ := (bind_ok_iff ..).mp run
  have seedRun : writePdaSigner3 (buf + 560) TAG_REW_AUTH cfg bump u = .ok groups z := seeds
  have seedEnd : (buf + 560).toNat + 72 ≤ 2 ^ 64 := by
    have := bg.fit0 (by decide : 632 ≤ 632)
    svm_frame_arith
  obtain ⟨groupsEq, sp, handler, caller, tx, slot, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 560) TAG_REW_AUTH cfg bump u z groups seedEnd seedRun
  subst groups
  have trace : z.cpiTrace = u.cpiTrace := by
    cases seeds
    rfl
  have priv : z.callerSlotPrivileges = u.callerSlotPrivileges := by
    cases seeds
    rfl
  have seedBounds : buf.toNat ≤ (buf + 560).toNat ∧
      (buf + 560).toNat + 72 ≤ s.stackSp.toNat := by
    have := bg.fit0 (by decide : 632 ≤ 632)
    svm_frame_arith
  have scratchZ := scratch.stepSpan seedBounds sp handler caller tx slot trace priv outside
  have wireZ : CpiInvokeSpec s z L.call prog ⟨buf + 544, 9⟩ L.entries L.views :=
    CpiInvokeSpec.of_slices scratchZ
      (metas.preserve outside (by
        intro x hx
        change inSpanNat (buf + 40) 112 x at hx
        svm_frame_arith))
      (infos.preserve outside (by
        intro x hx
        change inSpanNat (buf + 152) 392 x at hx
        svm_frame_arith))
      (hdr.preserve outside (by
        intro x hx
        svm_frame_arith))
  have signed : SignedCpiCallSpec L.call z t := signedCall_of_checked run
  refine ⟨z, wireZ, signed, ?_⟩
  constructor
  · intro x hx
    have above : s.stackSp.toNat ≤ x.toNat := Nat.le_of_not_gt fun h => hx (Or.inl h)
    exact (signed.frame.mem x (by
      intro h
      rcases h with h | h
      · rw [scratchZ.sp] at h
        have := bg.bNat
        exact hx (Or.inl (by omega))
      · exact hx (Or.inr h))).trans (wireZ.above x above)
  · have hs := signed.frame.stack
    unfold StackStep at hs ⊢
    rw [scratchZ.sp] at hs
    have hn := bg.bNat
    change buf.toNat = s.stackSp.toNat - 632 at hn
    omega
  · exact signed.frame.slotEq.trans scratchZ.slot

/-- Caller account bytes that any of the decoded CPI views may write, including realloc space. -/
def rewardCpiRegion (s : SvmState) (views : List AccountView) (x : Ptr) : Prop :=
  ∃ a ∈ views, a.toNat ≤ x.toNat ∧
    x.toNat < a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat

/-- Recover an account-region frame from the decoded wire, independently of the callee's proposal. -/
theorem rewardCpi_wire_frame {s u t : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {k : Nat}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (frame : AccountFrameAuto.StepFrame (writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ views, WireAuto.CpiBufAuto.inAccMem a 88)
    (limits : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) : MemStackOr s t (rewardCpiRegion s views) := by
  intro x outside
  have xHi : STACK_MEM_HI.toNat ≤ x.toNat :=
    Nat.le_of_not_gt fun h => outside (Or.inl h)
  have preserved := wire.preserve_account_span (p := x) (len := 1) frame hi
    (Nat.le_trans hi xHi) xHi mems (by
      intro a ha
      right
      refine ⟨limits a ha, ?_⟩
      have notIn : ¬ (a.toNat ≤ x.toNat ∧
          x.toNat < a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat) :=
        fun h => outside (Or.inr ⟨a, ha, h⟩)
      change x.toNat + 1 ≤ a.toNat ∨ _
      omega)
  exact (preserved x ⟨Nat.le_refl _, by
    change x.toNat < x.toNat + 1
    omega⟩).symm

/-- The outlined reward-claim CPI is framed by its actual seven decoded account views. -/
theorem cpiClaimReward_frame {prog : AccountView} {table amount cfg : Ptr} {bump : UInt8}
    {s t : SvmState}
    (room : StackRoom s 633)
    (mems : ∀ a : AccountView, a ∈ [s.readU64 (table + 0), s.readU64 (table + 8), s.readU64 (table + 16),
      s.readU64 (table + 24), s.readU64 (table + 32), s.readU64 (table + 40), s.readU64 (table + 48)] →
      WireAuto.CpiBufAuto.inAccMem a 88)
    (limits : ∀ a : AccountView, a ∈ [s.readU64 (table + 0), s.readU64 (table + 8), s.readU64 (table + 16),
      s.readU64 (table + 24), s.readU64 (table + 32), s.readU64 (table + 40), s.readU64 (table + 48)] →
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (run : cpiClaimReward prog table amount cfg bump s = .ok () t) :
    MemStackOr s t (rewardCpiRegion s [s.readU64 (table + 0), s.readU64 (table + 8),
      s.readU64 (table + 16), s.readU64 (table + 24), s.readU64 (table + 32),
      s.readU64 (table + 40), s.readU64 (table + 48)]) ∧ StackStep s t 632 ∧ t.slot = s.slot := by
  rw [claimBody_eq] at run
  obtain ⟨u, wire, _, frame⟩ := claimBody_wire room mems run
  exact ⟨rewardCpi_wire_frame wire frame room.2 mems limits, frame.stack, frame.slotEq⟩


/-- The runtime prefix either skips the claim or executes the seven-view CPI on stack scratch. -/
theorem compiled_start_prefix {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt ACC_MEM_LO s cfg 1) (room : StackRoom s 745)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    ∃ (ep dex mkt auth mint vault dest tok prog : AccountView) (z : SvmState)
      (pulled : UInt64) (terminal : Bool),
      nextCursor cfg s = .ok ep s ∧ nextCursor ep s = .ok dex s ∧
      nextCursor dex s = .ok mkt s ∧ nextCursor mkt s = .ok auth s ∧
      nextCursor auth s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧
      nextCursor vault s = .ok dest s ∧ nextCursor dest s = .ok tok s ∧
      nextCursor tok s = .ok prog s ∧
      startEpochTail cfg ep terminal pulled z = .ok () t ∧
      ((z = s ∧ pulled = 0) ∨
        ∃ (prep : SvmState) (table amount : UInt64) (bump : UInt8),
          MemStackOr s prep (fun _ => False) ∧ StackStep s prep 56 ∧
          [prep.readU64 (table + 0), prep.readU64 (table + 8), prep.readU64 (table + 16),
            prep.readU64 (table + 24), prep.readU64 (table + 32), prep.readU64 (table + 40),
            prep.readU64 (table + 48)] = [dex, mkt, auth, mint, vault, dest, tok] ∧
          cpiClaimReward prog table amount cfg.keyPtr bump prep = .ok () z ∧
          (splBalance z dest).toNat = (splBalance s dest).toNat + pulled.toNat) := by
  have h := (compiled_start_iff entry).mp run
  unfold handleStartEpoch checkRewardCfg at h
  simp only [bind_assoc] at h
  svm_symexec h
  have same := entry.parse.symm.trans hparse
  cases same
  rcases (do_ite_ok_iff ..).mp h with ⟨live, h⟩ | ⟨closed, h⟩
  · svm_symexec h
    rcases (do_ite_ok_iff ..).mp h with ⟨magic, h⟩ | ⟨tombstone, h⟩
    · svm_symexec h
      rcases (do_ite_ok_iff ..).mp h with ⟨accrued, h⟩ | ⟨empty, h⟩
      · svm_symexec h 10
        obtain ⟨_, z, claim, h⟩ := SymExec.step_bind h
        svm_symexec h 2
        refine ⟨_, _, _, _, _, _, _, _, _, z, _, _, hcursor, hcursor_1, hcursor_2,
          hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, h, Or.inr ?_⟩
        refine ⟨_, _, _, _, ?_, ?_, ?_, claim, ?_⟩
        · svm_pres_close
        · svm_pres_close
        · congr 1
          all_goals svm_pres_close
        · change (z.readU64 (dataPtr quoteVault + 64)).toNat =
            (s.readU64 (dataPtr quoteVault + 64)).toNat +
              (z.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64)).toNat
          rw [u64_sub_toNat_noWrap hsub]
          omega
      · refine ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2,
          hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, h, Or.inl ⟨rfl, rfl⟩⟩
    · svm_symexec h
      refine ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2,
        hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, h, Or.inl ⟨rfl, rfl⟩⟩
  · svm_symexec h
    refine ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2,
      hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, h, Or.inl ⟨rfl, rfl⟩⟩


/-- Address and layout prerequisites for start, independent of its accounting result. -/
structure CompiledStartInput (s : SvmState) (l : Layout)
    (ep dex mkt auth mint vault tok prog : AccountView) where
  entry : DispatchAt ACC_MEM_LO s l.cfg 1
  inactive : l.activeEpoch = none
  room : StackRoom s 745
  c1 : nextCursor l.cfg s = .ok ep s
  c2 : nextCursor ep s = .ok dex s
  c3 : nextCursor dex s = .ok mkt s
  c4 : nextCursor mkt s = .ok auth s
  c5 : nextCursor auth s = .ok mint s
  c6 : nextCursor mint s = .ok vault s
  c7 : nextCursor vault s = .ok l.quoteVault s
  c8 : nextCursor l.quoteVault s = .ok tok s
  c9 : nextCursor tok s = .ok prog s
  cfgValid : SpanValid l.cfg.dataPtr 400
  epValid : SpanValid ep.dataPtr 112
  separate : spansDisjoint l.cfg.dataPtr 400 ep.dataPtr 112
  stores : StartStoreGeometry l ep
  quote : ReadOutside
    (stackOrRegion (fun x => inSpan l.cfg.dataPtr 400 x ∨ inSpan ep.dataPtr 112 x))
    (l.quoteVault.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  mems : ∀ a ∈ [dex, mkt, auth, mint, vault, l.quoteVault, tok], WireAuto.CpiBufAuto.inAccMem a 88
  limits : ∀ a ∈ [dex, mkt, auth, mint, vault, l.quoteVault, tok],
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  rollover : ReadOutside
    (stackOrRegion (rewardCpiRegion s [dex, mkt, auth, mint, vault, l.quoteVault, tok]))
    (l.cfg.dataPtr + RewOff.rolloverQuote) 8
  pending : ReadOutside
    (stackOrRegion (rewardCpiRegion s [dex, mkt, auth, mint, vault, l.quoteVault, tok]))
    (l.cfg.dataPtr + RewOff.pendingClaims) 8
  epochs : ∀ p ∈ l.settledEpochs, EpochReadsOutside
    (stackOrRegion (rewardCpiRegion s [dex, mkt, auth, mint, vault, l.quoteVault, tok])) p.1 p.2
  flags : ∀ p ∈ l.settledEpochs, ReadOutside
    (stackOrRegion (rewardCpiRegion s [dex, mkt, auth, mint, vault, l.quoteVault, tok]))
    (p.1.dataPtr + EpochOff.settled) 1

/-- Compose the start suffix with a framed, measured incoming quote transfer. -/
theorem startEpochTail_effect {s z t : SvmState} {l : Layout} {ep : AccountView}
    {terminal : Bool} {pulled : UInt64}
    (inactive : l.activeEpoch = none) (room : StackRoom z 57)
    (cfgValid : SpanValid l.cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (separate : spansDisjoint l.cfg.dataPtr 400 ep.dataPtr 112)
    (geometry : StartStoreGeometry l ep)
    (quote : ReadOutside
      (stackOrRegion (fun x => inSpan l.cfg.dataPtr 400 x ∨ inSpan ep.dataPtr 112 x))
      (l.quoteVault.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8)
    (old : SettledFrame l s z)
    (rollover : z.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote) =
      s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote))
    (pending : z.readU64 (l.cfg.dataPtr + RewOff.pendingClaims) =
      s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims))
    (credit : (splBalance z l.quoteVault).toNat = (splBalance s l.quoteVault).toNat + pulled.toNat)
    (run : startEpochTail l.cfg ep terminal pulled z = .ok () t) : Nonempty (StartEffect l ep s t) := by
  obtain ⟨cap, afterCap, virt, _, pot, roll, epoch, flag⟩ :=
    startEpochTail_capped_accounting cfgValid epValid separate run
  have tailOld := startEpochTail_settled_frame room cfgValid epValid separate geometry run
  have tailQuote := startEpochTail_quote_frame room cfgValid epValid separate quote run
  have tailPending := (startEpochTail_framed room cfgValid epValid separate run).2
  let total := z.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote) + pulled
  let dust := terminal && (total < z.readU64 (l.cfg.dataPtr + RewOff.minBatchQuote) || total == 1)
  let bound := if dust then (z.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat + pulled.toNat
    else cap.toNat
  refine ⟨⟨pulled.toNat, bound, virt.toNat, inactive, ?_, ?_, ?_, ?_, tailPending.trans pending,
    epoch, flag⟩⟩
  · exact ⟨fun p hp => (tailOld.data p hp).trans (old.data p hp),
      fun p hp => (tailOld.flag p hp).trans (old.flag p hp)⟩
  · rw [tailQuote]
    exact credit
  · simpa only [bound, dust, total, rollover] using pot
  · simpa only [rollover] using roll

/-- Start's effect is extracted from the actual compiled prefix, CPI wire, and suffix stores. -/
theorem compiled_start_discharge {s t : SvmState} {l : Layout}
    {ep dex mkt auth mint vault tok prog : AccountView}
    (inputs : CompiledStartInput s l ep dex mkt auth mint vault tok prog)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    RewardChainStep l s (l.start ep) t := by
  obtain ⟨ep', dex', mkt', auth', mint', vault', dest', tok', prog', z, pulled, terminal,
    c1, c2, c3, c4, c5, c6, c7, c8, c9, tail, frontRun⟩ :=
    compiled_start_prefix inputs.entry inputs.room run
  cases inputs.c1.symm.trans c1
  cases inputs.c2.symm.trans c2
  cases inputs.c3.symm.trans c3
  cases inputs.c4.symm.trans c4
  cases inputs.c5.symm.trans c5
  cases inputs.c6.symm.trans c6
  cases inputs.c7.symm.trans c7
  cases inputs.c8.symm.trans c8
  cases inputs.c9.symm.trans c9
  have facts : StackRoom z 57 ∧ SettledFrame l s z ∧
      z.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote) =
        s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote) ∧
      z.readU64 (l.cfg.dataPtr + RewOff.pendingClaims) =
        s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims) ∧
      (splBalance z l.quoteVault).toNat = (splBalance s l.quoteVault).toNat + pulled.toNat := by
    rcases frontRun with ⟨rfl, rfl⟩ | ⟨prep, table, amount, bump, scratch, spent, tableEq, claim, credit⟩
    · exact ⟨inputs.room.mono (by decide), ⟨fun _ _ => rfl, fun _ _ => rfl⟩, rfl, rfl, by simp⟩
    · have prepRoom : StackRoom prep 689 := spent.room_after inputs.room
      have lengths (a : AccountView) (ha : a ∈ [dex, mkt, auth, mint, vault, l.quoteVault, tok]) :
          prep.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := by
        have valid : SpanValid a 88 := inputs.mems a ha
        have field := valid.field_noWrap (off := ABI.accDataLenOffset) (w := 8) (by decide)
        apply readU64_eq_of_mem_agree field.2.1
        intro x hx
        apply scratch
        simp only [stackOrRegion, or_false]
        have := valid.1
        unfold inSpanNat at hx
        rw [field.1] at hx
        omega
      have mems : ∀ a ∈ [prep.readU64 (table + 0), prep.readU64 (table + 8),
          prep.readU64 (table + 16), prep.readU64 (table + 24), prep.readU64 (table + 32),
          prep.readU64 (table + 40), prep.readU64 (table + 48)], WireAuto.CpiBufAuto.inAccMem a 88 := by
        rw [tableEq]
        exact inputs.mems
      have limits : ∀ a : AccountView, a ∈ [prep.readU64 (table + 0), prep.readU64 (table + 8),
          prep.readU64 (table + 16), prep.readU64 (table + 24), prep.readU64 (table + 32),
          prep.readU64 (table + 40), prep.readU64 (table + 48)] →
          a.dataPtr.toNat + (prep.readU64 (a + ABI.accDataLenOffset)).toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
        rw [tableEq]
        intro a ha
        rw [lengths a ha]
        exact inputs.limits a ha
      have frame := cpiClaimReward_frame (prepRoom.mono (by decide)) mems limits claim
      rw [tableEq] at frame
      have region : rewardCpiRegion prep [dex, mkt, auth, mint, vault, l.quoteVault, tok] =
          rewardCpiRegion s [dex, mkt, auth, mint, vault, l.quoteVault, tok] := by
        funext x
        apply propext
        constructor
        · rintro ⟨a, ha, lo, hi⟩
          exact ⟨a, ha, lo, by simpa only [lengths a ha] using hi⟩
        · rintro ⟨a, ha, lo, hi⟩
          exact ⟨a, ha, lo, by simpa only [lengths a ha] using hi⟩
      rw [region] at frame
      have front : MemStackOr s z (rewardCpiRegion s [dex, mkt, auth, mint, vault, l.quoteVault, tok]) := by
        intro x hx
        exact (frame.1 x hx).trans (scratch x (by
          intro h
          rcases h with h | h
          · exact hx (Or.inl h)
          · exact h.elim))
      refine ⟨frame.2.1.room_after prepRoom, ?_, inputs.rollover.read64 front,
        inputs.pending.read64 front, credit⟩
      constructor
      · intro p hp
        exact (inputs.epochs p hp).epoch_eq front
      · intro p hp
        exact front _ ((inputs.flags p hp).disjoint _ ⟨Nat.le_refl _, by omega⟩)
  obtain ⟨effect⟩ := startEpochTail_effect inputs.inactive facts.1 inputs.cfgValid inputs.epValid
    inputs.separate inputs.stores inputs.quote facts.2.1 facts.2.2.1 facts.2.2.2.1 facts.2.2.2.2 tail
  exact .start ACC_MEM_LO inputs.entry run effect


def bidTransferEntries (src mint dst auth : AccountView) : List MetaEntry :=
  [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]

def bidTransferMarshal (buf : Ptr) (tok src mint dst auth : AccountView)
    (amount : UInt64) (decimals : UInt8) : SolanaM Unit := do
  storeU8 (buf + 328) 0 12
  storeU64 (buf + 328) 1 amount
  storeU8 (buf + 328) 9 decimals
  writeMetasList (buf + 40) (bidTransferEntries src mint dst auth)
  writeInfosList (buf + 104) [src, mint, dst, auth]
  writeInstruction buf tok.keyPtr (buf + 40) 4 (buf + 328) 10

def bidTransferBody (tok src mint dst auth : AccountView) (amount : UInt64) (decimals : UInt8) :
    SolanaM Unit := do
  let buf ← stackAlloc 344
  bidTransferMarshal buf tok src mint dst auth amount decimals
  let rc ← sysInvokeSignedC buf (buf + 104) 4 0 0
  SolanaM.require (rc == 0) rc

/-- The unsigned SPL transfer body is framed by its four actual decoded account views. -/
theorem bidTransferBody_frame {s t : SvmState} {tok src mint dst auth : AccountView}
    {amount : UInt64} {decimals : UInt8}
    (room : StackRoom s 345)
    (mems : ∀ a ∈ [src, mint, dst, auth], WireAuto.CpiBufAuto.inAccMem a 88)
    (limits : ∀ a ∈ [src, mint, dst, auth],
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (run : bidTransferBody tok src mint dst auth amount decimals s = .ok () t) :
    MemStackOr s t (rewardCpiRegion s [src, mint, dst, auth]) ∧ StackStep s t 344 := by
  let buf := s.stackSp - 344
  let L := metasFirstLayout buf (bidTransferEntries src mint dst auth) [src, mint, dst, auth] 0 0
  have bg : CpiScratchBudget s 344 buf :=
    ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr room.1, rfl⟩
  have fits : L.Fits buf s.stackSp :=
    bg.fits_metasFirst (by decide : 40 + 16 * 4 + 56 * 4 ≤ 344)
      (by decide : 4 ≤ 255) (by decide : 4 ≤ 255)
  unfold bidTransferBody at run
  obtain ⟨b, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hb, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [show (((344 : UInt64) + 7) &&& 0xfffffffffffffff8) = 344 by decide] at hb
  subst b
  obtain ⟨_, u, marshal, run⟩ := (bind_ok_iff ..).mp run
  unfold bidTransferMarshal at marshal
  obtain ⟨_, s1, op, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨_, s2, amt, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨_, s3, dec, marshal⟩ := (bind_ok_iff ..).mp marshal
  have sc0 : CpiScratchFrame buf s.stackSp s { s with stackSp := buf } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have bounds := bg.fit0 (by decide : 344 ≤ 344)
  have b328 := bg.off_toNat (k := 328) (by decide)
  have b329 := bg.off_toNat (k := 329) (by decide)
  have b337 := bg.off_toNat (k := 337) (by decide)
  change (buf + 328).toNat = buf.toNat + 328 at b328
  change (buf + 329).toNat = buf.toNat + 329 at b329
  change (buf + 337).toNat = buf.toNat + 337 at b337
  have sc1 := sc0.step_storeU8 (by
    change buf.toNat ≤ (buf + 328 + 0).toNat ∧ (buf + 328 + 0).toNat + 1 ≤ s.stackSp.toNat
    simp only [UInt64.add_zero, b328]
    omega) op
  have sc2 := sc1.step_storeU64 (by
    change buf.toNat ≤ (buf + 328 + 1).toNat ∧ (buf + 328 + 1).toNat + 8 ≤ s.stackSp.toNat
    simp only [u64_add_assoc, UInt64.reduceAdd, b329]
    omega) amt
  have sc3 := sc2.step_storeU8 (by
    change buf.toNat ≤ (buf + 328 + 9).toNat ∧ (buf + 328 + 9).toNat + 1 ≤ s.stackSp.toNat
    simp only [u64_add_assoc, UInt64.reduceAdd, b337]
    omega) dec
  have staged : marshalLayout .metasFirst L tok ⟨buf + 328, 10⟩ s3 = .ok () u := marshal
  obtain ⟨wire, scratch⟩ := marshalLayout_spec fits sc3 (by omega)
    (fun a ha => AccWindow.of_inAccMem88 (mems a ha)) staged
  have signed : SignedCpiCallSpec L.call u t := signedCall_of_checked run
  have frame : AccountFrameAuto.StepFrame (writableByte L.call u) 344 s t := by
    constructor
    · intro x hx
      have above : s.stackSp.toNat ≤ x.toNat :=
        Nat.le_of_not_gt fun h => hx (Or.inl h)
      exact (signed.frame.mem x (by
        intro h
        rcases h with h | h
        · rw [scratch.sp] at h
          have := bg.bNat
          exact hx (Or.inl (by omega))
        · exact hx (Or.inr h))).trans (wire.above x above)
    · have hs := signed.frame.stack
      unfold StackStep at hs ⊢
      rw [scratch.sp] at hs
      have hn := bg.bNat
      change buf.toNat = s.stackSp.toNat - 344 at hn
      omega
    · exact signed.frame.slotEq.trans scratch.slot
  exact ⟨rewardCpi_wire_frame wire frame room.2 mems limits, frame.stack⟩


svm_struct BidReceiptWords where
  amount : u64 @ 112

/-- Receipt creation and validation both preserve accounting outside the receipt being edited. -/
theorem compiled_bid_prefix {s t : SvmState} {cfg ep rc : AccountView}
    (entry : DispatchAt ACC_MEM_LO s cfg 2)
    (c1 : nextCursor cfg s = .ok ep s) (c2 : nextCursor ep s = .ok rc s)
    (room : StackRoom s 417) (rcValid : SpanValid rc.dataPtr 120)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    ∃ (bidder src esc mint tok : AccountView) (amount epId : UInt64) (z : SvmState),
      nextCursor rc s = .ok bidder s ∧ nextCursor bidder s = .ok src s ∧
      nextCursor src s = .ok esc s ∧ nextCursor esc s = .ok mint s ∧
      nextCursor mint s = .ok tok s ∧
      bidCreditTail cfg ep rc bidder src esc mint tok amount epId z = .ok () t ∧
      MemStackOr s z (inSpan rc.dataPtr 120) ∧ StackRoom z 377 ∧
      ((s.readU32 (rc.dataPtr + BidOff.magic) = 0 ∧ z.readU64 (rc.dataPtr + BidOff.amount) = 0) ∨
        (s.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_BID ∧
          z.readU64 (rc.dataPtr + BidOff.amount) = s.readU64 (rc.dataPtr + BidOff.amount))) := by
  have h := (compiled_bid_iff entry).mp run
  unfold handleSubmitBid checkRewardCfg checkEpochAcc at h
  simp only [bind_assoc] at h
  svm_symexec h
  cases entry.parse.symm.trans hparse
  cases c1.symm.trans hcursor
  cases c2.symm.trans hcursor_1
  obtain ⟨slot, clockState, clock, h⟩ := SymExec.step_bind h
  obtain ⟨clockFrame, clockStack⟩ := getSlot_frame (room.mono (by decide)) clock
  have afterRoom : StackRoom clockState 377 := clockStack.room_after room
  svm_symexec h
  have magicEq : clockState.readU32 (rc.dataPtr + BidOff.magic) =
      s.readU32 (rc.dataPtr + BidOff.magic) := by svm_pres_close
  rcases (do_ite_ok_iff ..).mp h with ⟨fresh, h⟩ | ⟨topup, h⟩
  · svm_symexec h 8
    have zero := congrArg BidReceiptWords.amount (BidReceiptWords.zeroWords_read rc.dataPtr rcValid hzero)
    refine ⟨_, _, _, _, _, _, _, _, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6,
      h, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
    · svm_pres_close
    · have spent : StackStep clockState clockState₆ 0 := by svm_pres_close
      exact spent.room_after afterRoom
    · exact magicEq ▸ (eq_of_beq fresh)
    · apply Eq.trans _ zero
      change clockState₆.readU64 (rc.dataPtr + BidOff.amount) =
        clockState₁.readU64 (rc.dataPtr + BidOff.amount)
      svm_pres_close
  · svm_symexec h 9
    refine ⟨_, _, _, _, _, _, _, _, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6,
      h, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
    · svm_pres_close
    · exact afterRoom
    · have expected : clockState.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_BID := by
        assumption
      exact magicEq.symm.trans expected
    · svm_pres_close


theorem mirrorBidTransfer_eq (tok : AccountView) (table : Ptr) (amount : UInt64) (decimals : UInt8)
    (s : SvmState) :
    SplTokenSpecs.mirrorExecTransferChecked tok table amount decimals 0 s =
      bidTransferBody tok (s.readU64 (table + 0)) (s.readU64 (table + 8))
        (s.readU64 (table + 16)) (s.readU64 (table + 24)) amount decimals s := by
  unfold SplTokenSpecs.mirrorExecTransferChecked
  rw [bind_load64, bind_load64, bind_load64, bind_load64]
  simp only [bidTransferBody, bidTransferMarshal, bidTransferEntries, writeMetasList, writeInfosList,
    bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd, UInt64.add_zero, beq_self_eq_true,
    ↓reduceIte]

/-- Transfer framing uses the compiled unsigned wire, including Token-2022 transfers with fees. -/
theorem bidTransfer_frame {s t : SvmState} {tok src mint dst auth : AccountView}
    {amount : UInt64} {decimals : UInt8}
    (room : StackRoom s 377)
    (mems : ∀ a ∈ [src, mint, dst, auth], WireAuto.CpiBufAuto.inAccMem a 88)
    (limits : ∀ a ∈ [src, mint, dst, auth],
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (run : tokenTransferChecked tok src mint dst auth amount decimals s = .ok () t) :
    MemStackOr s t (rewardCpiRegion s [src, mint, dst, auth]) := by
  have definition : tokenTransferChecked tok src mint dst auth amount decimals =
      (do
        let table ← stackAlloc 32
        storeU64 table 0 src
        storeU64 table 8 mint
        storeU64 table 16 dst
        storeU64 table 24 auth
        SplTokenSpecs.mirrorExecTransferChecked tok table amount decimals 0) := rfl
  rw [definition] at run
  svm_symexec run 5
  rw [mirrorBidTransfer_eq] at run
  have a0 : s₅.readU64 (table + 0) = src := by svm_pres_close
  have a1 : s₅.readU64 (table + 8) = mint := by svm_pres_close
  have a2 : s₅.readU64 (table + 16) = dst := by svm_pres_close
  have a3 : s₅.readU64 (table + 24) = auth := by svm_pres_close
  rw [a0, a1, a2, a3] at run
  have scratch : MemStackOr s s₅ (fun _ => False) := by svm_pres_close
  have spent : StackStep s s₅ 32 := by svm_pres_close
  have lengths (a : AccountView) (ha : a ∈ [src, mint, dst, auth]) :
      s₅.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := by
    have valid : SpanValid a 88 := mems a ha
    have field := valid.field_noWrap (off := ABI.accDataLenOffset) (w := 8) (by decide)
    apply readU64_eq_of_mem_agree field.2.1
    intro x hx
    apply scratch
    simp only [stackOrRegion, or_false]
    unfold inSpanNat at hx
    rw [field.1] at hx
    have := valid.1
    omega
  have frame := bidTransferBody_frame (spent.room_after room) mems (by
    intro a ha
    rw [lengths a ha]
    exact limits a ha) run
  have region : rewardCpiRegion s₅ [src, mint, dst, auth] = rewardCpiRegion s [src, mint, dst, auth] := by
    funext x
    apply propext
    constructor
    · rintro ⟨a, ha, lo, hi⟩
      exact ⟨a, ha, lo, by simpa only [lengths a ha] using hi⟩
    · rintro ⟨a, ha, lo, hi⟩
      exact ⟨a, ha, lo, by simpa only [lengths a ha] using hi⟩
  rw [region] at frame
  intro x hx
  exact (frame.1 x hx).trans (scratch x (by
    intro h
    rcases h with h | h
    · exact hx (Or.inl h)
    · exact h.elim))


def bidStoresRegion (ep rc : AccountView) (x : Ptr) : Prop :=
  inSpan (ep.dataPtr + EpochOff.totalBids) 8 x ∨ inSpan (rc.dataPtr + BidOff.amount) 8 x

def bidWrites (s : SvmState) (ep rc bidder src esc mint : AccountView) (x : Ptr) : Prop :=
  inSpan rc.dataPtr 120 x ∨ rewardCpiRegion s [src, mint, esc, bidder] x ∨ bidStoresRegion ep rc x

def bidNextReceipts (s : SvmState) (l : Layout) (rc : AccountView) : List AccountView :=
  if s.readU32 (rc.dataPtr + BidOff.magic) = 0 then rc :: l.activeReceipts else l.activeReceipts

/-- Address-only separation for the accounting fields that a bid must preserve. -/
structure BidStoreGeometry (W : Ptr → Prop) (l : Layout) (ep rc : AccountView) : Prop where
  activeQuote : ReadOutside W (l.cfg.dataPtr + RewOff.activeQuote) 8
  rollover : ReadOutside W (l.cfg.dataPtr + RewOff.rolloverQuote) 8
  pending : ReadOutside W (l.cfg.dataPtr + RewOff.pendingClaims) 8
  quote : ReadOutside W (l.quoteVault.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  pot : ReadOutside W (ep.dataPtr + EpochOff.quotePot) 8
  virt : ReadOutside W (ep.dataPtr + EpochOff.virtBids) 8
  paid : ReadOutside W (ep.dataPtr + EpochOff.quotePaid) 8
  claimedBids : ReadOutside W (ep.dataPtr + EpochOff.claimedBids) 8
  claimedQuote : ReadOutside W (ep.dataPtr + EpochOff.claimedQuote) 8
  flag : ReadOutside W (ep.dataPtr + EpochOff.settled) 1
  epochs : ∀ p ∈ l.settledEpochs, EpochReadsOutside W p.1 p.2
  flags : ∀ p ∈ l.settledEpochs, ReadOutside W (p.1.dataPtr + EpochOff.settled) 1
  receipts : ∀ r ∈ l.activeReceipts, r ≠ rc → ReadOutside W (r.dataPtr + BidOff.amount) 8

/-- Bid prerequisites contain account geometry and receipt membership, without an effect certificate. -/
structure CompiledBidInput (s : SvmState) (l : Layout)
    (ep rc bidder src mint tok : AccountView) where
  entry : DispatchAt ACC_MEM_LO s l.cfg 2
  active : l.activeEpoch = some ep
  c1 : nextCursor l.cfg s = .ok ep s
  c2 : nextCursor ep s = .ok rc s
  c3 : nextCursor rc s = .ok bidder s
  c4 : nextCursor bidder s = .ok src s
  c5 : nextCursor src s = .ok l.targetEscrow s
  c6 : nextCursor l.targetEscrow s = .ok mint s
  c7 : nextCursor mint s = .ok tok s
  room : StackRoom s 417
  epValid : SpanValid ep.dataPtr 112
  rcValid : SpanValid rc.dataPtr 120
  separate : spansDisjoint ep.dataPtr 112 rc.dataPtr 120
  fresh : s.readU32 (rc.dataPtr + BidOff.magic) = 0 → rc ∉ l.activeReceipts
  topup : s.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_BID →
    ∃ pre post, l.activeReceipts = pre ++ rc :: post ∧ rc ∉ pre ++ post
  mems : ∀ a ∈ [src, mint, l.targetEscrow, bidder], WireAuto.CpiBufAuto.inAccMem a 88
  limits : ∀ a ∈ [src, mint, l.targetEscrow, bidder],
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  headers : ∀ a ∈ [src, mint, l.targetEscrow, bidder],
    ReadOutside (stackOrRegion (inSpan rc.dataPtr 120)) (a + ABI.accDataLenOffset) 8
  escrowPrefix : ReadOutside (stackOrRegion (inSpan rc.dataPtr 120))
    (l.targetEscrow.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  escrowStores : ReadOutside (bidStoresRegion ep rc) (l.targetEscrow.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  total : ReadOutside (stackOrRegion (fun x => inSpan rc.dataPtr 120 x ∨
    rewardCpiRegion s [src, mint, l.targetEscrow, bidder] x)) (ep.dataPtr + EpochOff.totalBids) 8
  receipt : ReadOutside (stackOrRegion (rewardCpiRegion s [src, mint, l.targetEscrow, bidder]))
    (rc.dataPtr + BidOff.amount) 8
  stores : BidStoreGeometry (stackOrRegion (bidWrites s ep rc bidder src l.targetEscrow mint)) l ep rc

/-- Both receipt branches yield a chain step from the measured compiled transfer and its two stores. -/
theorem compiled_bid_discharge {s t : SvmState} {l : Layout}
    {ep rc bidder src mint tok : AccountView}
    (inputs : CompiledBidInput s l ep rc bidder src mint tok)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    RewardChainStep l s { l with activeReceipts := bidNextReceipts s l rc } t := by
  obtain ⟨bidder', src', esc', mint', tok', amount, epId, z,
    c3, c4, c5, c6, c7, tail, prefixFrame, room, branch⟩ :=
    compiled_bid_prefix inputs.entry inputs.c1 inputs.c2 inputs.room inputs.rcValid run
  cases inputs.c3.symm.trans c3
  cases inputs.c4.symm.trans c4
  cases inputs.c5.symm.trans c5
  cases inputs.c6.symm.trans c6
  cases inputs.c7.symm.trans c7
  obtain ⟨post, received, transfer, delta, positive, total, receipt, stores⟩ :=
    bidCreditTail_accounting inputs.epValid inputs.rcValid inputs.separate tail
  have lengths (a : AccountView) (ha : a ∈ [src, mint, l.targetEscrow, bidder]) :
      z.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
    (inputs.headers a ha).read64 prefixFrame
  have cpiFrame := bidTransfer_frame room inputs.mems (by
    intro a ha
    rw [lengths a ha]
    exact inputs.limits a ha) transfer
  have region : rewardCpiRegion z [src, mint, l.targetEscrow, bidder] =
      rewardCpiRegion s [src, mint, l.targetEscrow, bidder] := by
    funext x
    apply propext
    constructor
    · rintro ⟨a, ha, lo, hi⟩
      exact ⟨a, ha, lo, by simpa only [lengths a ha] using hi⟩
    · rintro ⟨a, ha, lo, hi⟩
      exact ⟨a, ha, lo, by simpa only [lengths a ha] using hi⟩
  rw [region] at cpiFrame
  have front : MemStackOr s post (fun x => inSpan rc.dataPtr 120 x ∨
      rewardCpiRegion s [src, mint, l.targetEscrow, bidder] x) := by
    intro x hx
    exact (cpiFrame x (fun h => hx (by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)))).trans (prefixFrame x (fun h => hx (by
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h))))
  have frame : MemStackOr s t (bidWrites s ep rc bidder src l.targetEscrow mint) := by
    intro x hx
    apply (stores x (fun h => hx (Or.inr (Or.inr (Or.inr h))))).trans
    apply front
    intro h
    rcases h with h | h | h
    · exact hx (Or.inl h)
    · exact hx (Or.inr (Or.inl h))
    · exact hx (Or.inr (Or.inr (Or.inl h)))
  have totalEq := inputs.total.read64 front
  rw [totalEq] at total
  have receiptEq := inputs.receipt.read64 cpiFrame
  rw [receiptEq] at receipt
  have escrowPrefix := inputs.escrowPrefix.read64 prefixFrame
  have escrowStores := inputs.escrowStores.read64 stores
  have escrow : (splBalance t l.targetEscrow).toNat =
      (splBalance s l.targetEscrow).toNat + received := by
    change (t.readU64 (l.targetEscrow.dataPtr + SPL_TOKEN_AMOUNT_OFF)).toNat = _
    rw [escrowStores]
    change (splBalance post l.targetEscrow).toNat = _
    rw [delta]
    change (z.readU64 (l.targetEscrow.dataPtr + SPL_TOKEN_AMOUNT_OFF)).toNat + received = _
    rw [escrowPrefix]
    rfl
  have edit : ReceiptEdit s t received l.activeReceipts (bidNextReceipts s l rc) := by
    rcases branch with ⟨magic, zero⟩ | ⟨magic, previous⟩
    · have fresh := inputs.fresh magic
      rw [bidNextReceipts, ite_eq_left magic]
      apply ReceiptEdit.fresh _ _ magic fresh
      · simpa only [zero, UInt64.toNat_zero, Nat.zero_add] using receipt
      · intro r hr
        exact (inputs.stores.receipts r hr (fun eq => fresh (eq ▸ hr))).read64 frame
    · obtain ⟨pre, rest, split, unique⟩ := inputs.topup magic
      have nonzero : s.readU32 (rc.dataPtr + BidOff.magic) ≠ 0 := by
        rw [magic]
        decide
      rw [bidNextReceipts, ite_eq_right nonzero, split]
      apply ReceiptEdit.topup pre rest rc magic
      · simpa only [previous] using receipt
      · intro r hr
        have member : r ∈ l.activeReceipts := by
          rw [split]
          simpa only [List.mem_append, List.mem_cons] using
            (show r ∈ pre ∨ r = rc ∨ r ∈ rest from by
              rcases List.mem_append.mp hr with hr | hr
              · exact Or.inl hr
              · exact Or.inr (Or.inr hr))
        exact (inputs.stores.receipts r member (fun eq => unique (eq ▸ hr))).read64 frame
  refine .bid ACC_MEM_LO inputs.entry run ⟨received, positive, inputs.active, edit, ?_,
    inputs.stores.quote.read64 frame, escrow, inputs.stores.activeQuote.read64 frame,
    inputs.stores.rollover.read64 frame, inputs.stores.pending.read64 frame, ?_, ?_⟩
  · exact ⟨fun p hp => (inputs.stores.epochs p hp).epoch_eq frame,
      fun p hp => frame _ ((inputs.stores.flags p hp).disjoint _ ⟨Nat.le_refl _, by omega⟩)⟩
  · unfold readEpoch
    rw [inputs.stores.pot.read64 frame, inputs.stores.virt.read64 frame,
      inputs.stores.paid.read64 frame, inputs.stores.claimedBids.read64 frame,
      inputs.stores.claimedQuote.read64 frame, total]
  · exact frame _ (inputs.stores.flag.disjoint _ ⟨Nat.le_refl _, by omega⟩)


open Percolator.Verify.TypedRewardSettleAndTrace Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardClaimTail Percolator.Verify.TypedReduceOnlyForward

/-- All five compiled reward opcodes, transaction rollback, slot ticks, and unsolicited SPL donations.
Successful opcode constructors require runtime and address prerequisites, without accounting effects. -/
inductive FullCompiledRewardStep : Layout → SvmState → Layout → SvmState → Prop
  | init {input : Ptr} {s t : SvmState} {l : Layout}
      (entry : DispatchAt input s l.cfg 0) (room : StackRoom s 144)
      (accounts : ∀ dex mkt perc pda qm ix, InitStamp s t l.cfg dex mkt perc pda qm ix →
        InitGeometry l.cfg perc dex mkt)
      (run : RewardModule.dispatch input s = .ok () t) : FullCompiledRewardStep l s l.init t
  | start {s t : SvmState} {l : Layout} {ep dex mkt auth mint vault tok prog : AccountView}
      (inputs : CompiledStartInput s l ep dex mkt auth mint vault tok prog)
      (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) : FullCompiledRewardStep l s (l.start ep) t
  | bid {s t : SvmState} {l : Layout} {ep rc bidder src mint tok : AccountView}
      (inputs : CompiledBidInput s l ep rc bidder src mint tok)
      (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
      FullCompiledRewardStep l s { l with activeReceipts := bidNextReceipts s l rc } t
  | settle {input : Ptr} {s t : SvmState} {l : Layout} {ep au tm tp sink : AccountView}
      (inputs : CompiledSettleInput input s l ep au tm tp sink)
      (run : RewardModule.dispatch input s = .ok () t) : FullCompiledRewardStep l s (l.settle ep) t
  | claim {s t : SvmState} {l : Layout} {ep rc bd au dt qm tp : AccountView}
      {before after : List (AccountView × List AccountView)} {pre post : List AccountView}
      (inputs : CompiledClaimInput s l ep rc bd au dt qm tp before after pre post)
      (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
      FullCompiledRewardStep l s { l with settledEpochs := before ++ (ep, pre ++ post) :: after } t
  | revert {l : Layout} {s failed : SvmState} (input : Ptr) (code : UInt64)
      (run : RewardModule.dispatch input s = .err code failed) : FullCompiledRewardStep l s l s
  | slot (l : Layout) (s : SvmState) (next : UInt64) (mono : s.slot ≤ next) :
      FullCompiledRewardStep l s l { s with slot := next }
  | donation {l : Layout} {s t : SvmState} (increase : Donation l s t) : FullCompiledRewardStep l s l t

inductive FullCompiledRewardTrace : Layout → SvmState → Layout → SvmState → Prop
  | refl (l : Layout) (s : SvmState) : FullCompiledRewardTrace l s l s
  | step {l₀ l₁ l₂ : Layout} {s t u : SvmState} :
      FullCompiledRewardTrace l₀ s l₁ t → FullCompiledRewardStep l₁ t l₂ u → FullCompiledRewardTrace l₀ s l₂ u

theorem fullCompiledRewardStep_to_chain {l l' : Layout} {s t : SvmState}
    (h : RewardTraceInv l s) (step : FullCompiledRewardStep l s l' t) : RewardChainStep l s l' t := by
  cases step with
  | init entry room accounts run =>
    obtain ⟨_, dex, mkt, perc, pda, qm, ix, _, stamp, _⟩ :=
      compiled_init_establishes_inv entry room run
    exact .init _ entry run (initStamp_effect stamp (accounts dex mkt perc pda qm ix stamp))
  | start inputs run => exact compiled_start_discharge inputs run
  | bid inputs run => exact compiled_bid_discharge inputs run
  | settle inputs run =>
    exact (compiled_settle_discharge h inputs.entry inputs.active inputs.c1 inputs.c2 inputs.c3
      inputs.c4 inputs.c5 inputs.guards inputs.geometry inputs.accounts inputs.ready run).2.1
  | claim inputs run => exact compiled_claim_discharge h inputs run
  | revert input code run => exact .revert input code run
  | slot next mono => exact .slot _ _ _ (by assumption)
  | donation increase => exact .donation increase

theorem fullCompiledRewardTrace_to_chain {l₀ l : Layout} {s₀ s : SvmState}
    (h0 : RewardTraceInv l₀ s₀) (trace : FullCompiledRewardTrace l₀ s₀ l s) :
    RewardChainTrace l₀ s₀ l s := by
  induction trace with
  | refl => exact .refl _ _
  | step trace step ih =>
    have previous := ih h0
    exact previous.step (fullCompiledRewardStep_to_chain (rewardChainTrace_preserves_inv h0 previous) step)

theorem fullCompiledRewardTrace_preserves_inv {l₀ l : Layout} {s₀ s : SvmState}
    (h0 : RewardTraceInv l₀ s₀) (trace : FullCompiledRewardTrace l₀ s₀ l s) : RewardTraceInv l s :=
  rewardChainTrace_preserves_inv h0 (fullCompiledRewardTrace_to_chain h0 trace)

theorem fullCompiled_reward_claimQuote_liveness {l₀ l : Layout} {start s : SvmState}
    (h0 : RewardTraceInv l₀ start) (trace : FullCompiledRewardTrace l₀ start l s)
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
  have h := fullCompiledRewardTrace_preserves_inv h0 trace
  apply reward_claimQuote_dispatch_exists valid ixLenPos opcode
  exact handleClaimQuote_exists_from_inv h epoch receipt valid len a0 h1 h2 h3 h4 h5 h6 h7 h8
    G room lam denomFit credit spl0 base linked callerLen pda off


theorem fullCompiled_reward_settleEpoch_liveness {l₀ l : Layout} {start s : SvmState}
    (h0 : RewardTraceInv l₀ start) (trace : FullCompiledRewardTrace l₀ start l s)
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
  have h := fullCompiledRewardTrace_preserves_inv h0 trace
  obtain ⟨u, run, post, _⟩ := reward_settleEpoch_dispatch_exists parse c1 c2 c3 c4 c5 guards geo
    (ready.to_inputs h active) len op
  exact ⟨u, run, post⟩

/-- The earlier compiled relation embeds into the relation containing all five opcodes. -/
theorem compiledRewardTrace_to_full {l₀ l : Layout} {s₀ s : SvmState}
    (trace : CompiledRewardTrace l₀ s₀ l s) : FullCompiledRewardTrace l₀ s₀ l s := by
  induction trace with
  | refl => exact .refl _ _
  | step trace step ih =>
    apply ih.step
    cases step with
    | init entry room accounts run => exact .init entry room accounts run
    | settle inputs run => exact .settle inputs run
    | claim inputs run => exact .claim inputs run
    | revert input code run => exact .revert input code run
    | slot next mono => exact .slot _ _ _ (by assumption)
    | donation increase => exact .donation increase

/-- A real successful settlement dispatch witnesses the full compiled relation. -/
theorem fullCompiledRewardTrace_settle_witness :
    RewardTraceInv traceWitnessLayout traceWitnessBefore ∧
      ∃ u, FullCompiledRewardTrace traceWitnessLayout traceWitnessBefore
          (traceWitnessLayout.settle (settleWitnessAccount 1)) u ∧
        RewardModule.dispatch ACC_MEM_LO traceWitnessBefore = .ok () u ∧
        RewardTraceInv (traceWitnessLayout.settle (settleWitnessAccount 1)) u := by
  obtain ⟨initial, u, trace, run, final⟩ := compiledRewardTrace_nonvacuity
  exact ⟨initial, u, compiledRewardTrace_to_full trace, run, final⟩

end Percolator.Verify.TypedRewardFullTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardFullTrace."
