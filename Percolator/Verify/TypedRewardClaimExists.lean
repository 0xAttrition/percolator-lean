import LeanSVM.Verify.ConstructiveCpiFwd
import Percolator.Verify.TypedRewardModuleSpecs
import Percolator.Verify.TypedRewardExitLiveness
import Percolator.Verify.TypedReduceOnlyForward

/-!
Necessary compiled claim guards, a guard-prefix reduction, and the model-level solvency bridge.

This file proves: (1) `handleClaimQuote_required_guards` / `_unsettled_no_post` / `_closed_no_post`: a
successful run forces the settlement and live-receipt guards, so a closed receipt cannot claim again,
(2) `handleClaimQuote_reduces_to_tail`: a one-directional reduction of the guard prefix. When every guard
passes (`ClaimGuards`) and the caller supplies the arithmetic side conditions and a successful `claimTail`
at the exact floor payout (zero if `bidAmt = 0` or `totBids = 0`), the real handler succeeds with the same
post-state property. The tail itself is a hypothesis of that theorem. `TypedRewardClaimTail` discharges it,
(3) `reward_claim_model_enabled`: the model-level claim step and its payout, claimed and vault accounting.
It asserts no compiled existence on its own.
The actual slot order is cfg, epoch, receipt, owner, authority, vault, destination,
mint, token program. The real handler writes `claimedQuote` and `pendingClaims`, not `quotePaid`.
-/
namespace Percolator.Verify.TypedRewardClaimExists

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedReduceOnlyForwardStep

/-- The non-memory state fields the SPL CPI transfer contract reads. -/
def TailMeta (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
    t.txDataAllocated = s.txDataAllocated ∧ t.callerSlotPrivileges = s.callerSlotPrivileges ∧
    t.cpiBaselineMem = s.cpiBaselineMem ∧ t.linkedCalleeProgs = s.linkedCalleeProgs

/-- `mulDiv64` keeps the CPI metadata (it only allocates and writes eight stack bytes). -/
theorem seq_mul_meta {a b d : UInt64} {s : SvmState} {K : UInt64 → SolanaM Unit} {P : SvmState → Prop}
    (nz : d ≠ 0) (bound : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8)
    (h : ∀ r t, Fr s t 8 → TailMeta s t → r.toNat = floorMulDiv a.toNat b.toNat d.toNat →
      ∃ u, K r t = .ok () u ∧ P u) :
    ∃ u, (LeanSVM.Math.mulDiv64 a b d >>= K) s = .ok () u ∧ P u := by
  obtain ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64_succeeds_full a b d s nz bound room
  have mt : TailMeta s t := by
    rcases mulDiv64_state_eq a b d r s t run with e | e
    · rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact seq (Q := fun r t' => r.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧ Fr s t' 8 ∧ TailMeta s t')
    ⟨r, t, run, val, ⟨step, fun x hx => frame x fun h => hx (Or.inl h)⟩, mt⟩
    fun r t' q => h r t' q.2.1 q.2.2 q.1

/-- The handler remainder after every guard: receipt close, rent refund, accounting, dust sweep, SPL CPI, log. -/
def claimTail (cfg ep rc bd au qv dt qm tp : AccountView)
    (epId totBids bidAmt payout : UInt64) : SolanaM Unit := do
  CPI.zeroWords rc.dataPtr 0 (BidOff.size >>> 3)
  storeU32 rc.dataPtr BidOff.magic MAGIC_CLOSED
  let recLam ← rc.lamports
  let bidLam ← bd.lamports
  bd.setLamports (← checkedAdd64 bidLam recLam)
  rc.setLamports 0
  let newClaimedBids ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.claimedBids) bidAmt
  SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
  storeU64 ep.dataPtr EpochOff.claimedBids newClaimedBids
  if payout > 0 then
    let newClaimed ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.claimedQuote) payout
    let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
    SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
    storeU64 ep.dataPtr EpochOff.claimedQuote newClaimed
    let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) payout Err.arithmeticOverflow
    storeU64 cfg.dataPtr RewOff.pendingClaims newPend
  if totBids > 0 && newClaimedBids == totBids then
    let curClaimedQ ← loadU64 ep.dataPtr EpochOff.claimedQuote
    let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
    let dust ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
    if dust > 0 then
      let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) dust Err.arithmeticOverflow
      let newRoll ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.rolloverQuote) dust
      storeU64 cfg.dataPtr RewOff.pendingClaims newPend
      storeU64 cfg.dataPtr RewOff.rolloverQuote newRoll
      storeU64 ep.dataPtr EpochOff.claimedQuote quotePaid
  if payout > 0 then
    let qDec ← loadU8 cfg.dataPtr RewOff.quoteDecimals
    let bump ← loadU8 cfg.dataPtr RewOff.pdaBump
    CPI.tokenTransferCheckedSigned tp qv qm dt au payout qDec TAG_REW_AUTH cfg.keyPtr bump
  log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 ep.dataPtr EpochOff.claimedQuote)

/-- Every guard of `handleClaimQuote`, in the exact Boolean form the forward engine consumes. -/
structure ClaimGuards (s : SvmState) (n : UInt64) (cfg ep rc bd au qv dt qm tp : AccountView) (pid : Ptr) :
    Prop where
  nd0 : (s.readU8 cfg == ABI.nonDupMarker) = true
  nd1 : (s.readU8 ep == ABI.nonDupMarker) = true
  nd2 : (s.readU8 rc == ABI.nonDupMarker) = true
  nd3 : (s.readU8 bd == ABI.nonDupMarker) = true
  nd4 : (s.readU8 au == ABI.nonDupMarker) = true
  nd5 : (s.readU8 qv == ABI.nonDupMarker) = true
  nd6 : (s.readU8 dt == ABI.nonDupMarker) = true
  nd7 : (s.readU8 qm == ABI.nonDupMarker) = true
  nd8 : (s.readU8 tp == ABI.nonDupMarker) = true
  nine : (n ≥ 9) = true
  signer : (s.readU8 (bd + ABI.accIsSignerOffset) != 0) = true
  wCfg : (s.readU8 (cfg + ABI.accIsWritableOffset) != 0) = true
  wEp : (s.readU8 (ep + ABI.accIsWritableOffset) != 0) = true
  wRc : (s.readU8 (rc + ABI.accIsWritableOffset) != 0) = true
  wBd : (s.readU8 (bd + ABI.accIsWritableOffset) != 0) = true
  rcNeBd : (!decide (readPubkey s rc.keyPtr = readPubkey s bd.keyPtr)) = true
  cfgOwn : decide (readPubkey s cfg.ownerPtr = readPubkey s pid) = true
  cfgLen : (s.readU64 (cfg + ABI.accDataLenOffset) == RewOff.size) = true
  cfgMagic : (s.readU32 (cfg.dataPtr + RewOff.magic) == MAGIC_REWARD) = true
  epOwn : decide (readPubkey s ep.ownerPtr = readPubkey s pid) = true
  epLen : (s.readU64 (ep + ABI.accDataLenOffset) == EpochOff.size) = true
  epMagic : (s.readU32 (ep.dataPtr + EpochOff.magic) == MAGIC_EPOCH) = true
  epCfg : decide (readPubkey s (ep.dataPtr + EpochOff.cfg) = readPubkey s cfg.keyPtr) = true
  settled : (s.readU8 (ep.dataPtr + EpochOff.settled) == 1) = true
  rcOwn : decide (readPubkey s rc.ownerPtr = readPubkey s pid) = true
  rcLen : (s.readU64 (rc + ABI.accDataLenOffset) == BidOff.size) = true
  rcMagic : (s.readU32 (rc.dataPtr + BidOff.magic) == MAGIC_BID) = true
  rcCfg : decide (readPubkey s (rc.dataPtr + BidOff.cfg) = readPubkey s cfg.keyPtr) = true
  rcEp : decide (readPubkey s (rc.dataPtr + BidOff.epochAcc) = readPubkey s ep.keyPtr) = true
  rcBidder : decide (readPubkey s (rc.dataPtr + BidOff.bidder) = readPubkey s bd.keyPtr) = true
  rcEpoch : (s.readU64 (rc.dataPtr + BidOff.epochId) == s.readU64 (ep.dataPtr + EpochOff.epochId)) = true
  vault : decide (readPubkey s qv.keyPtr = readPubkey s (cfg.dataPtr + RewOff.quoteVault)) = true
  mint : decide (readPubkey s qm.keyPtr = readPubkey s (cfg.dataPtr + RewOff.quoteMint)) = true
  vaultNeDest : (!decide (readPubkey s qv.keyPtr = readPubkey s dt.keyPtr)) = true
  mintOwner : decide (readPubkey s qm.ownerPtr = readPubkey s tp.keyPtr) = true
  vaultOwner : decide (readPubkey s qv.ownerPtr = readPubkey s tp.keyPtr) = true
  tokProg : readPubkey s tp.keyPtr =
    { w0 := CPI.TOKEN_PROG_W0, w1 := CPI.TOKEN_PROG_W1, w2 := CPI.TOKEN_PROG_W2, w3 := CPI.TOKEN_PROG_W3 }

/-- Guard-prefix reduction (one direction only): with all guards passing, if the arithmetic side conditions
hold and `claimTail` succeeds at the exact floor payout (zero if `bidAmt = 0` or `totBids = 0`) with
post-state property `P`, then `handleClaimQuote` succeeds with `P`. It does not say the handler fails when
the tail fails. -/
theorem handleClaimQuote_reduces_to_tail {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg ep rc bd au qv dt qm tp : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr} {P : SvmState → Prop}
    (hParse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s) (c2 : AccountView.nextCursor ep s = .ok rc s)
    (c3 : AccountView.nextCursor rc s = .ok bd s) (c4 : AccountView.nextCursor bd s = .ok au s)
    (c5 : AccountView.nextCursor au s = .ok qv s) (c6 : AccountView.nextCursor qv s = .ok dt s)
    (c7 : AccountView.nextCursor dt s = .ok qm s) (c8 : AccountView.nextCursor qm s = .ok tp s)
    (G : ClaimGuards s n cfg ep rc bd au qv dt qm tp pid)
    (zero : ¬ (s.readU64 (rc.dataPtr + BidOff.amount) > 0 ∧ s.readU64 (ep.dataPtr + EpochOff.totalBids) > 0) →
      ∃ u, claimTail cfg ep rc bd au qv dt qm tp (s.readU64 (ep.dataPtr + EpochOff.epochId))
        (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU64 (rc.dataPtr + BidOff.amount)) 0 s = .ok () u ∧
        P u)
    (pos : s.readU64 (rc.dataPtr + BidOff.amount) > 0 → s.readU64 (ep.dataPtr + EpochOff.totalBids) > 0 →
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
          (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 ∧
        floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
          (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat <
          2 ^ 64 ∧ StackRoom s 8 ∧
        ∀ r t, Fr s t 8 → TailMeta s t → r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
          (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
          ∃ u, claimTail cfg ep rc bd au qv dt qm tp (s.readU64 (ep.dataPtr + EpochOff.epochId))
            (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU64 (rc.dataPtr + BidOff.amount)) r t = .ok () u ∧
            P u) :
    ∃ u, handleClaimQuote input s = .ok () u ∧ P u := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, hn, sg, w0, w1, w2, w3, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, i0, i1, i2, i3, i4, i5, i6, i7, mintOwner, vaultOwner, i8⟩ := G
  have tokFwd : LeanSVM.Token2022.checkTokenOr2022ProgWithErr tp PErr.invalidTokenProg s = .ok () s := by
    have hSpl : accKey s tp = splTokenProgId := i8
    exact (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff tp PErr.invalidTokenProg s s).mpr
      ⟨rfl, Or.inl hSpl⟩
  have mintFwd : requireKeyEq qm.ownerPtr tp.keyPtr PErr.invalidTokenProg s = .ok () s :=
    (requireKeyEq_ok_iff ..).mpr ⟨of_decide_eq_true mintOwner, rfl⟩
  have vaultFwd : requireKeyEq qv.ownerPtr tp.keyPtr PErr.invalidTokenProg s = .ok () s :=
    (requireKeyEq_ok_iff ..).mpr ⟨of_decide_eq_true vaultOwner, rfl⟩
  unfold handleClaimQuote
  show ∃ u, _ ∧ _
  iterate 63 svm_fwd_step using [fwd_of_eq hParse, fwd_of_eq c1, fwd_of_eq c2, fwd_of_eq c3, fwd_of_eq c4,
    fwd_of_eq c5, fwd_of_eq c6, fwd_of_eq c7, fwd_of_eq c8, fwd_of_eq tokFwd, fwd_of_eq mintFwd, fwd_of_eq vaultFwd]
  refine good_have _ _ _ _ ?_
  intro jp hjp
  by_cases hc : (decide (s.readU64 (rc.dataPtr + BidOff.amount) > 0) &&
      decide (s.readU64 (ep.dataPtr + EpochOff.totalBids) > 0)) = true
  · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hadd, fits, room, k⟩ := pos (of_decide_eq_true a) (of_decide_eq_true b)
    rw [ite_eq_left hc]
    refine seq_add hadd (seq_mul_meta (fun h => ?_) fits room k)
    have e := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap hadd] at e
    have hb := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true b)
    simp only [UInt64.toNat_zero] at hb e
    omega
  · simp only [eq_false hc, ↓reduceIte]
    subst hjp
    exact zero (fun h => hc (by simp [h.1, h.2]))

/-- Success identifies the parsed epoch and requires both settlement and a live receipt. -/
theorem handleClaimQuote_required_guards (input : Ptr) (s t : SvmState)
    (run : handleClaimQuote input s = .ok () t) :
    ∃ n cfg ix pid ep receipt,
      parseIxOnly input s = .ok (n, cfg, ix, pid) s ∧
      AccountView.nextCursor cfg s = .ok ep s ∧
      AccountView.nextCursor ep s = .ok receipt s ∧
      s.readU8 (AccountView.dataPtr ep + EpochOff.settled) = 1 ∧
      s.readU32 (AccountView.dataPtr receipt + BidOff.magic) = MAGIC_BID := by
  unfold handleClaimQuote at run
  unfold checkRewardCfg checkEpochAcc at run
  simp only [bind_assoc] at run
  svm_symexec run
  exact ⟨_, _, _, _, epochAcc, bidReceipt, hparse, hcursor, hcursor_1, by assumption, by assumption⟩

/-- End-slot information cannot bypass the compiled handler's settlement guard. -/
theorem handleClaimQuote_unsettled_no_post {s : SvmState}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (unsettled : s.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 1) + EpochOff.settled) ≠ 1) :
    ¬ ∃ t, handleClaimQuote ACC_MEM_LO s = .ok () t := by
  rintro ⟨t, run⟩
  obtain ⟨n, cfg, ix, pid, ep, receipt, parse, cursor, _, settled, _⟩ :=
    handleClaimQuote_required_guards ACC_MEM_LO s t run
  have parsed := valid.parseIxOnly_valid
  rw [parsed] at parse
  cases parse
  have next := valid.nextCursor_at (show 0 < accs.length by omega)
  rw [next] at cursor
  cases cursor
  exact unsettled settled

/-- A closed receipt cannot satisfy the live-magic guard of a second successful claim. -/
theorem handleClaimQuote_closed_no_post (input : Ptr) (s : SvmState)
    (closed : ∀ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (ep receipt : AccountView),
      parseIxOnly input s = .ok (n, cfg, ix, pid) s →
      AccountView.nextCursor cfg s = .ok ep s →
      AccountView.nextCursor ep s = .ok receipt s →
      s.readU32 (AccountView.dataPtr receipt + BidOff.magic) = MAGIC_CLOSED) :
    ¬ ∃ t, handleClaimQuote input s = .ok () t := by
  rintro ⟨t, run⟩
  obtain ⟨n, cfg, ix, pid, ep, receipt, parse, cursor, next, _, live⟩ :=
    handleClaimQuote_required_guards input s t run
  have stamped := closed n cfg ix pid ep receipt parse cursor next
  rw [stamped] at live
  contradiction

/-- Every receipt of a reachable model epoch is bounded by the epoch's total bids. -/
theorem reach_recs_le_tot {m : TypedRewardExitLiveness.St} (h : TypedRewardExitLiveness.Reach m) :
    ∀ r ∈ m.recs, r.amt ≤ m.tot := by
  induction h with
  | init Q V => simp [TypedRewardExitLiveness.St.init]
  | @step sg s t _ st ih =>
    cases st with
    | bidNew k x _ _ =>
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · simp
      · have := ih r hr
        simp only
        omega
    | bidTop pre post k a x _ _ sp =>
      intro r hr
      simp only [List.mem_append, List.mem_cons] at hr
      have hold := ih ⟨k, a, false⟩ (by simp [sp])
      simp only at hold ⊢
      rcases hr with hr | rfl | hr
      · have := ih r (by simp [sp, hr])
        omega
      · simp only
        omega
      · have := ih r (by simp [sp, hr])
        omega
    | settle _ => exact ih
    | claim pre post k a _ _ sp =>
      intro r hr
      simp only [TypedRewardExitLiveness.St.close, List.mem_append, List.mem_cons] at hr ⊢
      rcases hr with hr | rfl | hr
      · exact ih r (by simp [sp, hr])
      · exact ih ⟨k, a, false⟩ (by simp [sp])
      · exact ih r (by simp [sp, hr])

theorem reach_receipt_le_tot {m : TypedRewardExitLiveness.St} (h : TypedRewardExitLiveness.Reach m)
    (pre post : List TypedRewardExitLiveness.Rec) (owner amount : Nat)
    (receipt : m.recs = pre ++ ⟨owner, amount, false⟩ :: post) : amount ≤ m.tot :=
  reach_recs_le_tot h ⟨owner, amount, false⟩ (by simp [receipt])

/-- Reachability supplies the exact natural-number payout and both model accounting bounds.
This is a model step, not a compiled execution certificate. -/
theorem reward_claim_model_enabled {m : TypedRewardExitLiveness.St}
    (reachable : TypedRewardExitLiveness.Reach m) (settled : m.settled = true)
    (pre post : List TypedRewardExitLiveness.Rec) (owner amount : Nat)
    (receipt : m.recs = pre ++ ⟨owner, amount, false⟩ :: post) (denom : 0 < m.tot + m.virt) :
    let payout := m.pot * amount / (m.tot + m.virt)
    m.vault + m.claimed = m.pot ∧
    m.claimed + payout ≤ m.paid ∧ payout ≤ m.vault ∧
    ∃ t, TypedRewardExitLiveness.Reach t ∧
      TypedRewardExitLiveness.Step [owner] m t ∧ t.claimed = m.claimed + payout ∧
        t.vault = m.vault - payout := by
  have conservation := TypedRewardExitLiveness.reward_epoch_conserved reachable
  have enabled := TypedRewardExitLiveness.reward_claim_enabled reachable settled pre post owner amount receipt
  have exactPay : m.pay amount = m.pot * amount / (m.tot + m.virt) := by
    simp only [TypedRewardExitLiveness.St.pay, batchPayoutNat, show m.tot + m.virt ≠ 0 by omega,
      ↓reduceIte]
  rw [exactPay] at enabled
  have stp := TypedRewardExitLiveness.Step.claim m pre post owner amount (List.mem_singleton_self owner)
    settled receipt
  exact ⟨conservation.1, enabled.1, enabled.2.1, _, reachable.step stp, stp,
    by
      show m.claimed + m.pay amount = _
      rw [exactPay],
    by
      show m.vault - m.pay amount = _
      rw [exactPay]⟩

end Percolator.Verify.TypedRewardClaimExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardClaimExists."
