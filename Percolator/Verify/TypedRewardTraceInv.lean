import Percolator.Verify.TypedRewardModuleSpecs
import Percolator.Verify.TypedRewardSettleAndTrace
import Percolator.Verify.TypedRewardClaimTail

/-!
Receipt-sum accounting with the runtime payout and the final-receipt dust convention.
The chain relation below includes certified compiled dispatches, transaction rollback,
slot advances, and increases of SPL balances with accounting memory framed.

Accounting effects must be supplied for successful dispatches.
Their extraction from arbitrary runtime executions is not established in this module.
The layout changes when epochs start or settle and when receipts are created or closed.
The compiled dispatcher rejects every opcode above four, including opcode five.
-/
namespace Percolator.Verify.TypedRewardTraceInv

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardClaimTail
open Percolator.Verify.TypedRewardSettleAndTrace

/-- The two-receipt floor inequality, including the zero-denominator convention. -/
theorem floor_superadditive (Q a b D : Nat) :
    Q * a / D + Q * b / D ≤ Q * (a + b) / D := by
  by_cases hz : D = 0
  · simp [hz]
  · have hp : 0 < D := by omega
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem batchPayout_superadditive (Q a b B V : Nat) :
    batchPayoutNat Q a B V + batchPayoutNat Q b B V ≤ batchPayoutNat Q (a + b) B V := by
  unfold batchPayoutNat
  split
  · omega
  · exact floor_superadditive Q a b (B + V)

/-- This is an upper bound by the floor of the sum, never equality of individual floors. -/
theorem receipt_sum_le (Q B V : Nat) (bids : List Nat) :
    (bids.map (fun b => batchPayoutNat Q b B V)).sum ≤ batchPayoutNat Q bids.sum B V := by
  induction bids with
  | nil => simp [batchPayoutNat]
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (batchPayout_superadditive Q b bs.sum B V)

private theorem member_le_sum {a : Nat} {xs : List Nat} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

/-- A settled epoch retains only unclosed receipt amounts. `claimedQuote` includes swept dust. -/
structure Epoch where
  quotePot : Nat
  totalBids : Nat
  virtBids : Nat
  quotePaid : Nat
  claimedBids : Nat
  claimedQuote : Nat
  unclaimed : List Nat
  deriving DecidableEq

def Epoch.payout (e : Epoch) (b : Nat) : Nat :=
  batchPayoutNat e.quotePot b e.totalBids e.virtBids

def Epoch.remaining (e : Epoch) : Nat := e.quotePaid - e.claimedQuote

structure Epoch.Inv (e : Epoch) : Prop where
  paid : e.quotePaid = epochQuotePaidNat e.quotePot e.totalBids e.virtBids
  bids : e.claimedBids + e.unclaimed.sum = e.totalBids
  quotes : e.claimedQuote + (e.unclaimed.map e.payout).sum ≤ e.quotePaid

/-- Settlement creates receipt accounting by floor superadditivity over all committed bids. -/
theorem epoch_settle_inv (Q V : Nat) (bs : List Nat) :
    Epoch.Inv ⟨Q, bs.sum, V, epochQuotePaidNat Q bs.sum V, 0, 0, bs⟩ := by
  refine ⟨rfl, by simp, ?_⟩
  change 0 + (bs.map (fun b => batchPayoutNat Q b bs.sum V)).sum ≤ epochQuotePaidNat Q bs.sum V
  simpa only [Nat.zero_add] using (batch_solvency_all_bidders_claimable Q V bs).1

theorem Epoch.Inv.claim_bounds {e : Epoch} (h : e.Inv) {b : Nat} (hb : b ∈ e.unclaimed) :
    e.claimedBids + b ≤ e.totalBids ∧
      e.claimedQuote + e.payout b ≤ e.quotePaid ∧ e.payout b ≤ e.remaining := by
  have bids := member_le_sum hb
  have pay := member_le_sum (List.mem_map_of_mem (f := e.payout) hb)
  have sumBids := h.bids
  have sumQuotes := h.quotes
  unfold Epoch.remaining
  omega

/-- On the last positive-bid receipt, the runtime charges all residual rounding dust to claimedQuote. -/
def Epoch.close (e : Epoch) (b : Nat) (rest : List Nat) : Epoch :=
  { e with
    claimedBids := e.claimedBids + b
    claimedQuote := if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.quotePaid
      else e.claimedQuote + e.payout b
    unclaimed := rest }

theorem Epoch.close_inv {e : Epoch} (h : e.Inv) (pre post : List Nat) (b : Nat)
    (split : e.unclaimed = pre ++ b :: post) : (e.close b (pre ++ post)).Inv := by
  have hb : b ∈ e.unclaimed := by simp [split]
  have bounds := h.claim_bounds hb
  have bids := h.bids
  have quotes := h.quotes
  simp only [split, List.sum_append, List.sum_cons, List.map_append,
    List.map_cons] at bids quotes
  refine ⟨h.paid, ?_, ?_⟩
  · simp only [Epoch.close, List.sum_append]
    omega
  · by_cases last : 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids
    · have zero : pre.sum + post.sum = 0 := by omega
      have allZero : ∀ x ∈ pre ++ post, x = 0 := by
        intro x hx
        have bound := member_le_sum hx
        simp only [List.sum_append] at bound
        omega
      have paysZero : ((pre ++ post).map e.payout).sum = 0 := by
        have eq : (pre ++ post).map e.payout = (pre ++ post).map (fun _ => 0) := by
          apply List.map_congr_left
          intro x hx
          rw [allZero x hx]
          simp [Epoch.payout, batchPayoutNat]
        rw [eq]
        induction (pre ++ post) with
        | nil => rfl
        | cons x xs ih => simpa using ih
      change (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.quotePaid
        else e.claimedQuote + e.payout b) + ((pre ++ post).map e.payout).sum ≤ e.quotePaid
      rw [ite_eq_left last, paysZero, Nat.add_zero]
      exact Nat.le_refl _
    · simp only [Epoch.close, last, ↓reduceIte, List.map_append, List.sum_append, Epoch.payout]
      change e.claimedQuote + e.payout b +
        ((pre.map e.payout).sum + (post.map e.payout).sum) ≤ e.quotePaid
      omega

theorem Epoch.close_remaining {e : Epoch} (h : e.Inv) (pre post : List Nat) (b : Nat)
    (split : e.unclaimed = pre ++ b :: post) :
    (e.close b (pre ++ post)).remaining + e.payout b ≤ e.remaining := by
  have bound := h.claim_bounds (show b ∈ e.unclaimed by simp [split])
  change (e.quotePaid - (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids
    then e.quotePaid else e.claimedQuote + e.payout b)) + e.payout b ≤ e.remaining
  unfold Epoch.remaining at *
  split
  · omega
  · omega

/-- Account addresses and the complete list of unsettled receipts for each tracked settled epoch. -/
structure Layout where
  cfg : AccountView
  quoteVault : AccountView
  targetEscrow : AccountView
  activeEpoch : Option AccountView
  activeReceipts : List AccountView
  settledEpochs : List (AccountView × List AccountView)

def readEpoch (s : SvmState) (ep : AccountView) (rs : List AccountView) : Epoch :=
  ⟨(s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat,
    (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat,
    (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat,
    (s.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat,
    (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat,
    (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat,
    rs.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat)⟩

def Layout.epochs (l : Layout) (s : SvmState) : List Epoch :=
  l.settledEpochs.map (fun p => readEpoch s p.1 p.2)

def Layout.liability (l : Layout) (s : SvmState) : Nat :=
  ((l.epochs s).map Epoch.remaining).sum

/-- Memory-linked vault backing and the exact receipt-sum inequality for every settled epoch. -/
structure RewardTraceInv (l : Layout) (s : SvmState) : Prop where
  quoteBacking :
    (s.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat +
      (s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat ≤ (splBalance s l.quoteVault).toNat
  targetBacking : ∀ ep, l.activeEpoch = some ep →
    (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat ≤ (splBalance s l.targetEscrow).toNat
  activeOpen : ∀ ep, l.activeEpoch = some ep → s.readU8 (ep.dataPtr + EpochOff.settled) = 0
  activeAccounting : ∀ ep, l.activeEpoch = some ep →
    let e := readEpoch s ep l.activeReceipts
    e.quotePot = (s.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat ∧
      e.claimedBids = 0 ∧ e.claimedQuote = 0 ∧ e.unclaimed.sum = e.totalBids
  inactive : l.activeEpoch = none → s.readU64 (l.cfg.dataPtr + RewOff.activeQuote) = 0
  epochs : ∀ p ∈ l.settledEpochs,
    (readEpoch s p.1 p.2).Inv ∧ s.readU8 (p.1.dataPtr + EpochOff.settled) = 1
  pendingBacking : l.liability s ≤ (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat

/-- Global pending backing implies individual epoch backing, including its rounding reserve. -/
theorem RewardTraceInv.epoch_backing {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
    {p : AccountView × List AccountView} (hp : p ∈ l.settledEpochs) :
    (readEpoch s p.1 p.2).remaining ≤ (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat := by
  have mem : readEpoch s p.1 p.2 ∈ l.epochs s := List.mem_map_of_mem hp
  exact Nat.le_trans (member_le_sum (List.mem_map_of_mem mem)) h.pendingBacking

/-- Every tracked unclaimed receipt is fully backed by both pendingClaims and the SPL quote vault. -/
theorem RewardTraceInv.claim_bounds {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
    {p : AccountView × List AccountView} (hp : p ∈ l.settledEpochs)
    {b : Nat} (hb : b ∈ (readEpoch s p.1 p.2).unclaimed) :
    let e := readEpoch s p.1 p.2
    e.claimedBids + b ≤ e.totalBids ∧ e.claimedQuote + e.payout b ≤ e.quotePaid ∧
      e.payout b ≤ (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat ∧
      e.payout b ≤ (splBalance s l.quoteVault).toNat := by
  have bounds := (h.epochs p hp).1.claim_bounds hb
  have remaining := h.epoch_backing hp
  have vault := h.quoteBacking
  dsimp only
  exact ⟨bounds.1, bounds.2.1, by omega, by omega⟩

/-- The invariant supplies the entire claim-and-dust arithmetic contract, including rollover fit. -/
theorem RewardTraceInv.sweepIn {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
    {ep rc : AccountView} {rs : List AccountView} (hp : (ep, rs) ∈ l.settledEpochs)
    (hrc : rc ∈ rs) (payout : UInt64)
    (pay : payout.toNat = (readEpoch s ep rs).payout
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat) :
    SweepIn s l.cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
      (s.readU64 (rc.dataPtr + BidOff.amount)) payout := by
  have hb : (s.readU64 (rc.dataPtr + BidOff.amount)).toNat ∈ (readEpoch s ep rs).unclaimed :=
    List.mem_map_of_mem hrc
  have bounds := h.claim_bounds hp hb
  have remaining := h.epoch_backing hp
  have vault := h.quoteBacking
  have fit := (splBalance s l.quoteVault).toNat_lt
  dsimp only [readEpoch, Epoch.payout, Epoch.remaining] at bounds remaining pay
  refine ⟨bounds.1, ?_, ?_, ?_⟩
  · rw [pay]
    exact bounds.2.1
  · rw [pay]
    split
    · omega
    · exact bounds.2.2.1
  · intro _ _
    rw [pay]
    omega

/-- Constructive claim liveness from memory-linked receipt accounting, with no single-epoch
vault equality assumption. Unsolicited quote surplus is therefore permitted. -/
theorem handleClaimQuote_exists_from_inv {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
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
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost l.cfg ep rc bd l.quoteVault dt s u := by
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
  apply handleClaimQuote_exists valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam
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

/-- Donations preserve all accounting reads and settled/active flags, and only increase token balances. -/
structure Donation (l : Layout) (s t : SvmState) : Prop where
  active : t.readU64 (l.cfg.dataPtr + RewOff.activeQuote) = s.readU64 (l.cfg.dataPtr + RewOff.activeQuote)
  rollover : t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote) = s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)
  pending : t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)
  epochs : l.epochs t = l.epochs s
  activeData : ∀ ep, l.activeEpoch = some ep →
    readEpoch t ep l.activeReceipts = readEpoch s ep l.activeReceipts
  flags : ∀ ep : AccountView,
    l.activeEpoch = some ep ∨ (∃ rs, (ep, rs) ∈ l.settledEpochs) →
    t.readU8 (ep.dataPtr + EpochOff.settled) = s.readU8 (ep.dataPtr + EpochOff.settled)
  quote : (splBalance s l.quoteVault).toNat ≤ (splBalance t l.quoteVault).toNat
  target : (splBalance s l.targetEscrow).toNat ≤ (splBalance t l.targetEscrow).toNat
  frame : ∀ x, ¬ (Sp (l.quoteVault.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨
    Sp (l.targetEscrow.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x) → t.mem x = s.mem x
  context : { t with mem := s.mem } = s

theorem Donation.refl (l : Layout) (s : SvmState) : Donation l s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, rfl⟩

theorem donation_preserves {l : Layout} {s t : SvmState}
    (h : RewardTraceInv l s) (d : Donation l s t) : RewardTraceInv l t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d.active, d.rollover, d.pending]
    exact Nat.le_trans h.quoteBacking d.quote
  · intro ep hep
    have eq := congrArg Epoch.totalBids (d.activeData ep hep)
    change (readEpoch t ep l.activeReceipts).totalBids ≤ _
    rw [eq]
    exact Nat.le_trans (h.targetBacking ep hep) d.target
  · intro ep hep
    rw [d.flags ep (Or.inl hep)]
    exact h.activeOpen ep hep
  · intro ep hep
    change (readEpoch t ep l.activeReceipts).quotePot = _ ∧ _
    rw [d.activeData ep hep, d.active]
    exact h.activeAccounting ep hep
  · intro hn
    rw [d.active]
    exact h.inactive hn
  · intro p hp
    have all : ∀ e ∈ l.epochs s, e.Inv := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      exact (h.epochs p hp).1
    have mem : readEpoch t p.1 p.2 ∈ l.epochs t := List.mem_map_of_mem hp
    rw [d.epochs] at mem
    refine ⟨all _ mem, ?_⟩
    rw [d.flags p.1 (Or.inr ⟨p.2, hp⟩)]
    exact (h.epochs p hp).2
  · unfold Layout.liability
    rw [d.epochs, d.pending]
    exact h.pendingBacking

/-- Settlement changes the layout as well as the account bytes. -/
def Layout.settle (l : Layout) (ep : AccountView) : Layout :=
  { l with
    activeEpoch := none
    activeReceipts := []
    settledEpochs := (ep, l.activeReceipts) :: l.settledEpochs }

/-- Reads of previously settled epochs, including their receipt amounts, are framed. -/
structure SettledFrame (l : Layout) (s t : SvmState) : Prop where
  data : ∀ p ∈ l.settledEpochs, readEpoch t p.1 p.2 = readEpoch s p.1 p.2
  flag : ∀ p ∈ l.settledEpochs,
    t.readU8 (p.1.dataPtr + EpochOff.settled) = s.readU8 (p.1.dataPtr + EpochOff.settled)

theorem SettledFrame.epochs {l : Layout} {s t : SvmState} (f : SettledFrame l s t) :
    l.epochs t = l.epochs s := by
  apply List.map_congr_left
  exact f.data

theorem SettledFrame.liability {l : Layout} {s t : SvmState} (f : SettledFrame l s t) :
    l.liability t = l.liability s := by
  unfold Layout.liability
  rw [f.epochs]

/-- The exact settlement accounting reads needed in addition to `SettlePost`.
These are explicit framing obligations, not a post-state invariant. -/
structure SettleFrame (l : Layout) (ep : AccountView) (s t : SvmState) : Prop where
  old : SettledFrame l s t
  quote : splBalance t l.quoteVault = splBalance s l.quoteVault
  pot : t.readU64 (ep.dataPtr + EpochOff.quotePot) = s.readU64 (ep.dataPtr + EpochOff.quotePot)
  total : t.readU64 (ep.dataPtr + EpochOff.totalBids) = s.readU64 (ep.dataPtr + EpochOff.totalBids)
  virt : t.readU64 (ep.dataPtr + EpochOff.virtBids) = s.readU64 (ep.dataPtr + EpochOff.virtBids)
  receipts : ∀ r ∈ l.activeReceipts,
    t.readU64 (r.dataPtr + BidOff.amount) = s.readU64 (r.dataPtr + BidOff.amount)

private theorem settle_readEpoch {l : Layout} {ep esc tm sink : AccountView} {s t : SvmState}
    (post : SettlePost l.cfg ep esc tm sink s t) (f : SettleFrame l ep s t) :
    readEpoch t ep l.activeReceipts =
      { readEpoch s ep l.activeReceipts with
        quotePaid := epochQuotePaidNat (readEpoch s ep l.activeReceipts).quotePot
          (readEpoch s ep l.activeReceipts).totalBids (readEpoch s ep l.activeReceipts).virtBids } := by
  have rs : l.activeReceipts.map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat) =
      l.activeReceipts.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat) := by
    apply List.map_congr_left
    intro r hr
    rw [f.receipts r hr]
  unfold readEpoch
  rw [f.pot, f.total, f.virt, post.2.1, post.2.2.2.2.2.2.2.2.1,
    post.2.2.2.2.2.2.2.2.2.1, rs]

/-- Exact arithmetic and receipt accounting for the layout-changing settlement. -/
theorem settle_preserves {l : Layout} {ep esc tm sink : AccountView} {s t : SvmState}
    (h : RewardTraceInv l s) (active : l.activeEpoch = some ep)
    (post : SettlePost l.cfg ep esc tm sink s t) (f : SettleFrame l ep s t) :
    RewardTraceInv (l.settle ep) t := by
  have ac := h.activeAccounting ep active
  have eq := settle_readEpoch post f
  let e := readEpoch s ep l.activeReceipts
  let paid := epochQuotePaidNat e.quotePot e.totalBids e.virtBids
  have paidLe : paid ≤ e.quotePot := (epochQuotePaid_le_pot _ _ _).1
  have ei : (readEpoch t ep l.activeReceipts).Inv := by
    rw [eq]
    have sum : e.unclaimed.sum = e.totalBids := ac.2.2.2
    have bound := (batch_solvency_all_bidders_claimable e.quotePot e.virtBids e.unclaimed).1
    rw [sum] at bound
    refine ⟨rfl, ?_, ?_⟩
    · change e.claimedBids + e.unclaimed.sum = e.totalBids
      rw [ac.2.1, Nat.zero_add, sum]
    · change e.claimedQuote + (e.unclaimed.map e.payout).sum ≤ paid
      rw [ac.2.2.1, Nat.zero_add]
      exact bound
  have rem : (readEpoch t ep l.activeReceipts).remaining = paid := by
    rw [eq]
    change paid - e.claimedQuote = paid
    rw [ac.2.2.1, Nat.sub_zero]
  constructor
  · change (t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat +
        (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat ≤ (splBalance t l.quoteVault).toNat
    rw [post.2.2.1, post.2.2.2.1, post.2.2.2.2.1, f.quote]
    have q := h.quoteBacking
    have pot := ac.1
    dsimp only [e, paid, readEpoch] at paidLe
    dsimp only [readEpoch] at pot
    omega
  · intro a ha
    cases ha
  · intro a ha
    cases ha
  · intro a ha
    cases ha
  · intro _
    exact UInt64.toNat_inj.mp post.2.2.1
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨ei, post.1⟩
    · rw [f.old.data p hp, f.old.flag p hp]
      exact h.epochs p hp
  · change (readEpoch t ep l.activeReceipts).remaining + l.liability t ≤
      (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat
    rw [rem, f.old.liability, post.2.2.2.2.1]
    have old := h.pendingBacking
    change paid + l.liability s ≤
      (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat + paid
    omega

/-- The exact measured-delta start contract. In particular surplus is not allocated as rewards. -/
structure StartEffect (l : Layout) (ep : AccountView) (s t : SvmState) where
  pulled : Nat
  cap : Nat
  virt : Nat
  inactive : l.activeEpoch = none
  old : SettledFrame l s t
  quote : (splBalance t l.quoteVault).toNat = (splBalance s l.quoteVault).toNat + pulled
  pot : (t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat =
    min ((s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat + pulled) cap
  rollover : (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat =
    (s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat + pulled -
      (t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat
  pending : t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)
  epoch : readEpoch t ep [] =
    ⟨(t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat, 0, virt, 0, 0, 0, []⟩
  flag : t.readU8 (ep.dataPtr + EpochOff.settled) = 0

def Layout.start (l : Layout) (ep : AccountView) : Layout :=
  { l with activeEpoch := some ep, activeReceipts := [] }

theorem start_preserves {l : Layout} {ep : AccountView} {s t : SvmState}
    (h : RewardTraceInv l s) (f : StartEffect l ep s t) : RewardTraceInv (l.start ep) t := by
  constructor
  · change (t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat +
      (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat ≤ (splBalance t l.quoteVault).toNat
    rw [f.rollover, f.pending, f.quote]
    have bound := Nat.min_le_left
      ((s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat + f.pulled) f.cap
    rw [← f.pot] at bound
    have q := h.quoteBacking
    have inactive := h.inactive f.inactive
    rw [inactive] at q
    omega
  · intro a ha
    have same : a = ep := Option.some.inj ha.symm
    subst a
    have eq := congrArg Epoch.totalBids f.epoch
    change (readEpoch t ep []).totalBids ≤ _
    rw [eq]
    exact Nat.zero_le _
  · intro a ha
    have same : a = ep := Option.some.inj ha.symm
    subst a
    exact f.flag
  · intro a ha
    have same : a = ep := Option.some.inj ha.symm
    subst a
    change (readEpoch t ep []).quotePot = _ ∧
      (readEpoch t ep []).claimedBids = 0 ∧ (readEpoch t ep []).claimedQuote = 0 ∧
      (readEpoch t ep []).unclaimed.sum = (readEpoch t ep []).totalBids
    rw [f.epoch]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro ha
    cases ha
  · intro p hp
    rw [f.old.data p hp, f.old.flag p hp]
    exact h.epochs p hp
  · change l.liability t ≤ (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat
    rw [f.old.liability, f.pending]
    exact h.pendingBacking

/-- Account-level receipt creation and top-up. Only the measured escrow increase is credited. -/
inductive ReceiptEdit (s t : SvmState) (received : Nat) :
    List AccountView → List AccountView → Prop
  | fresh (rs : List AccountView) (rc : AccountView)
      (magic : s.readU32 (rc.dataPtr + BidOff.magic) = 0)
      (new : rc ∉ rs)
      (amount : (t.readU64 (rc.dataPtr + BidOff.amount)).toNat = received)
      (frame : ∀ r ∈ rs, t.readU64 (r.dataPtr + BidOff.amount) = s.readU64 (r.dataPtr + BidOff.amount)) :
      ReceiptEdit s t received rs (rc :: rs)
  | topup (pre post : List AccountView) (rc : AccountView)
      (magic : s.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_BID)
      (amount : (t.readU64 (rc.dataPtr + BidOff.amount)).toNat =
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat + received)
      (frame : ∀ r ∈ pre ++ post,
        t.readU64 (r.dataPtr + BidOff.amount) = s.readU64 (r.dataPtr + BidOff.amount)) :
      ReceiptEdit s t received (pre ++ rc :: post) (pre ++ rc :: post)

private theorem ReceiptEdit.sum {s t : SvmState} {received : Nat} {rs rs' : List AccountView}
    (edit : ReceiptEdit s t received rs rs') :
    (rs'.map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat)).sum =
      (rs.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat)).sum + received := by
  cases edit with
  | fresh rs rc _ _ amount frame =>
    have eq : rs.map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat) =
        rs.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat) := by
      apply List.map_congr_left
      intro r hr
      rw [frame r hr]
    simp only [List.map_cons, List.sum_cons, amount, eq]
    omega
  | topup pre post rc _ amount frame =>
    have eq (xs : List AccountView) (sub : ∀ r ∈ xs, r ∈ pre ++ post) :
        xs.map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat) =
        xs.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat) := by
      apply List.map_congr_left
      intro r hr
      rw [frame r (sub r hr)]
    have a := eq pre (fun _ hr => List.mem_append_left _ hr)
    have b := eq post (fun _ hr => List.mem_append_right _ hr)
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, amount, a, b]
    omega

structure BidEffect (l : Layout) (ep : AccountView) (rs : List AccountView) (s t : SvmState) where
  received : Nat
  positive : 0 < received
  active : l.activeEpoch = some ep
  receipts : ReceiptEdit s t received l.activeReceipts rs
  old : SettledFrame l s t
  quote : splBalance t l.quoteVault = splBalance s l.quoteVault
  escrow : (splBalance t l.targetEscrow).toNat = (splBalance s l.targetEscrow).toNat + received
  activeQuote : t.readU64 (l.cfg.dataPtr + RewOff.activeQuote) =
    s.readU64 (l.cfg.dataPtr + RewOff.activeQuote)
  rollover : t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote) = s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)
  pending : t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)
  epoch : readEpoch t ep rs =
    { readEpoch s ep l.activeReceipts with
      totalBids := (readEpoch s ep l.activeReceipts).totalBids + received
      unclaimed := rs.map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat) }
  flag : t.readU8 (ep.dataPtr + EpochOff.settled) = s.readU8 (ep.dataPtr + EpochOff.settled)

theorem bid_preserves {l : Layout} {ep : AccountView} {rs : List AccountView} {s t : SvmState}
    (h : RewardTraceInv l s) (f : BidEffect l ep rs s t) :
    RewardTraceInv { l with activeReceipts := rs } t := by
  have ac := h.activeAccounting ep f.active
  constructor
  · change (t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat +
      (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat ≤ (splBalance t l.quoteVault).toNat
    rw [f.activeQuote, f.rollover, f.pending, f.quote]
    exact h.quoteBacking
  · intro a ha
    have same : a = ep := Option.some.inj (ha.symm.trans f.active)
    subst a
    change (readEpoch t ep rs).totalBids ≤ _
    rw [f.epoch, f.escrow]
    exact Nat.add_le_add_right (h.targetBacking ep f.active) _
  · intro a ha
    have same : a = ep := Option.some.inj (ha.symm.trans f.active)
    subst a
    rw [f.flag]
    exact h.activeOpen ep f.active
  · intro a ha
    have same : a = ep := Option.some.inj (ha.symm.trans f.active)
    subst a
    change (readEpoch t ep rs).quotePot = _ ∧ _
    rw [f.epoch, f.activeQuote]
    refine ⟨ac.1, ac.2.1, ac.2.2.1, ?_⟩
    change _ = (readEpoch s ep l.activeReceipts).totalBids + f.received
    rw [f.receipts.sum]
    exact congrArg (fun n => n + f.received) ac.2.2.2
  · intro ha
    rw [f.active] at ha
    cases ha
  · intro p hp
    rw [f.old.data p hp, f.old.flag p hp]
    exact h.epochs p hp
  · change l.liability t ≤ (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat
    rw [f.old.liability, f.pending]
    exact h.pendingBacking

private theorem Epoch.close_charge {e : Epoch} (h : e.Inv) (pre post : List Nat) (b : Nat)
    (split : e.unclaimed = pre ++ b :: post) :
    (e.close b (pre ++ post)).remaining + e.payout b +
      (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids
        then e.remaining - e.payout b else 0) = e.remaining := by
  have bounds := h.claim_bounds (show b ∈ e.unclaimed by simp [split])
  change (e.quotePaid - (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids
    then e.quotePaid else e.claimedQuote + e.payout b)) + e.payout b + _ = e.remaining
  unfold Epoch.remaining at *
  split
  · omega
  · omega

/-- Claim removes one receipt, retains its settled epoch, and charges the exact final-claim dust. -/
structure ClaimEffect (l : Layout) (ep rc : AccountView) (s t : SvmState) where
  beforeEpochs : List (AccountView × List AccountView)
  afterEpochs : List (AccountView × List AccountView)
  beforeReceipts : List AccountView
  afterReceipts : List AccountView
  split : l.settledEpochs = beforeEpochs ++ (ep, beforeReceipts ++ rc :: afterReceipts) :: afterEpochs
  activeQuote : t.readU64 (l.cfg.dataPtr + RewOff.activeQuote) =
    s.readU64 (l.cfg.dataPtr + RewOff.activeQuote)
  activeData : ∀ a, l.activeEpoch = some a →
    readEpoch t a l.activeReceipts = readEpoch s a l.activeReceipts
  activeFlag : ∀ a, l.activeEpoch = some a →
    t.readU8 (a.dataPtr + EpochOff.settled) = s.readU8 (a.dataPtr + EpochOff.settled)
  target : splBalance t l.targetEscrow = splBalance s l.targetEscrow
  otherData : ∀ p ∈ beforeEpochs ++ afterEpochs, readEpoch t p.1 p.2 = readEpoch s p.1 p.2
  otherFlag : ∀ p ∈ beforeEpochs ++ afterEpochs,
    t.readU8 (p.1.dataPtr + EpochOff.settled) = s.readU8 (p.1.dataPtr + EpochOff.settled)
  epoch : readEpoch t ep (beforeReceipts ++ afterReceipts) =
    (readEpoch s ep (beforeReceipts ++ rc :: afterReceipts)).close
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
      ((beforeReceipts ++ afterReceipts).map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat))
  flag : t.readU8 (ep.dataPtr + EpochOff.settled) = 1
  closed : t.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED
  quote : (splBalance t l.quoteVault).toNat +
    (readEpoch s ep (beforeReceipts ++ rc :: afterReceipts)).payout
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat = (splBalance s l.quoteVault).toNat
  pending :
    let e := readEpoch s ep (beforeReceipts ++ rc :: afterReceipts)
    let b := (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
    (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat + e.payout b +
      (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.remaining - e.payout b else 0) =
        (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat
  rollover :
    let e := readEpoch s ep (beforeReceipts ++ rc :: afterReceipts)
    let b := (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
    (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.remaining - e.payout b else 0)

def ClaimEffect.layout {l : Layout} {ep rc : AccountView} {s t : SvmState}
    (f : ClaimEffect l ep rc s t) : Layout :=
  { l with settledEpochs :=
      f.beforeEpochs ++ (ep, f.beforeReceipts ++ f.afterReceipts) :: f.afterEpochs }

private theorem claim_liability {l : Layout} {ep rc : AccountView} {s t : SvmState}
    (f : ClaimEffect l ep rc s t) :
    f.layout.liability t +
      (readEpoch s ep (f.beforeReceipts ++ rc :: f.afterReceipts)).remaining =
    l.liability s + (readEpoch t ep (f.beforeReceipts ++ f.afterReceipts)).remaining := by
  have eq (xs : List (AccountView × List AccountView))
      (sub : ∀ p ∈ xs, p ∈ f.beforeEpochs ++ f.afterEpochs) :
      xs.map (fun p => (readEpoch t p.1 p.2).remaining) =
        xs.map (fun p => (readEpoch s p.1 p.2).remaining) := by
    apply List.map_congr_left
    intro p hp
    rw [f.otherData p (sub p hp)]
  have a := eq f.beforeEpochs (fun _ hp => List.mem_append_left _ hp)
  have b := eq f.afterEpochs (fun _ hp => List.mem_append_right _ hp)
  simp only [Layout.liability, Layout.epochs, ClaimEffect.layout, List.map_map,
    List.map_append, List.map_cons, List.sum_append, List.sum_cons, f.split]
  dsimp only [Function.comp_def] at a b ⊢
  rw [a, b]
  omega

theorem claim_preserves {l : Layout} {ep rc : AccountView} {s t : SvmState}
    (h : RewardTraceInv l s) (f : ClaimEffect l ep rc s t) : RewardTraceInv f.layout t := by
  let e := readEpoch s ep (f.beforeReceipts ++ rc :: f.afterReceipts)
  let b := (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
  have member : (ep, f.beforeReceipts ++ rc :: f.afterReceipts) ∈ l.settledEpochs := by
    rw [f.split]
    simp
  have inv : e.Inv := (h.epochs _ member).1
  have split : e.unclaimed =
      f.beforeReceipts.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat) ++ b ::
        f.afterReceipts.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat) := by
    simp [e, b, readEpoch]
  have closeInv := Epoch.close_inv inv _ _ b split
  have charge := Epoch.close_charge inv _ _ b split
  dsimp only [e, b] at charge
  have closeEq := f.epoch
  rw [List.map_append] at closeEq
  have liability := claim_liability f
  have pending := f.pending
  have rollover := f.rollover
  have quote := f.quote
  constructor
  · change (t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat +
      (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat ≤ (splBalance t l.quoteVault).toNat
    rw [f.activeQuote]
    have old := h.quoteBacking
    dsimp only at pending rollover
    omega
  · intro a ha
    have eq := congrArg Epoch.totalBids (f.activeData a ha)
    change (readEpoch t a l.activeReceipts).totalBids ≤ (splBalance t l.targetEscrow).toNat
    rw [eq, f.target]
    exact h.targetBacking a ha
  · intro a ha
    rw [f.activeFlag a ha]
    exact h.activeOpen a ha
  · intro a ha
    change (readEpoch t a l.activeReceipts).quotePot =
      (t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat ∧
      (readEpoch t a l.activeReceipts).claimedBids = 0 ∧
      (readEpoch t a l.activeReceipts).claimedQuote = 0 ∧
      (readEpoch t a l.activeReceipts).unclaimed.sum = (readEpoch t a l.activeReceipts).totalBids
    rw [f.activeData a ha, f.activeQuote]
    exact h.activeAccounting a ha
  · intro ha
    change t.readU64 (l.cfg.dataPtr + RewOff.activeQuote) = 0
    rw [f.activeQuote]
    exact h.inactive ha
  · intro p hp
    change p ∈ f.beforeEpochs ++ (ep, f.beforeReceipts ++ f.afterReceipts) :: f.afterEpochs at hp
    rcases List.mem_append.mp hp with hp | hp
    · rw [f.otherData p (List.mem_append_left _ hp), f.otherFlag p (List.mem_append_left _ hp)]
      exact h.epochs p (by
        rw [f.split]
        exact List.mem_append_left _ hp)
    · rcases List.mem_cons.mp hp with rfl | hp
      · rw [closeEq]
        exact ⟨closeInv, f.flag⟩
      · rw [f.otherData p (List.mem_append_right _ hp), f.otherFlag p (List.mem_append_right _ hp)]
        exact h.epochs p (by
          rw [f.split]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hp))
  · have old := h.pendingBacking
    rw [closeEq] at liability
    change f.layout.liability t ≤ (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat
    dsimp only at pending
    omega

structure InitEffect (l : Layout) (t : SvmState) : Prop where
  active : t.readU64 (l.cfg.dataPtr + RewOff.activeQuote) = 0
  rollover : t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote) = 0
  pending : t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims) = 0

def Layout.init (l : Layout) : Layout :=
  { l with activeEpoch := none, activeReceipts := [], settledEpochs := [] }

theorem init_preserves {l : Layout} {t : SvmState} (f : InitEffect l t) : RewardTraceInv l.init t := by
  constructor
  · change (t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat +
      (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat ≤ (splBalance t l.quoteVault).toNat
    rw [f.active, f.rollover, f.pending]
    exact Nat.zero_le _
  · intro ep hep
    cases hep
  · intro ep hep
    cases hep
  · intro ep hep
    cases hep
  · intro _
    exact f.active
  · intro p hp
    cases hp
  · exact Nat.zero_le _

/-- The parsed cfg identity and compiled opcode, recorded independently of the accounting effect. -/
structure DispatchAt (input : Ptr) (s : SvmState) (cfg : AccountView) (opcode : UInt8) where
  n : UInt64
  ix : LeanSVM.ByteSlice
  pid : Ptr
  parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s
  len : decide (ix.len ≥ 1) = true
  op : s.readU8 ix.ptr = opcode

/-- Certified compiled steps. Accounting effects are explicit proof obligations here.
No constructor assumes `RewardTraceInv` at either endpoint. -/
inductive RewardChainStep : Layout → SvmState → Layout → SvmState → Prop
  | init {l : Layout} {s t : SvmState} (input : Ptr)
      (entry : DispatchAt input s l.cfg 0) (run : RewardModule.dispatch input s = .ok () t)
      (effect : InitEffect l t) : RewardChainStep l s l.init t
  | start {l : Layout} {s t : SvmState} {ep : AccountView} (input : Ptr)
      (entry : DispatchAt input s l.cfg 1) (run : RewardModule.dispatch input s = .ok () t)
      (effect : StartEffect l ep s t) : RewardChainStep l s (l.start ep) t
  | bid {l : Layout} {s t : SvmState} {ep : AccountView} {rs : List AccountView} (input : Ptr)
      (entry : DispatchAt input s l.cfg 2) (run : RewardModule.dispatch input s = .ok () t)
      (effect : BidEffect l ep rs s t) : RewardChainStep l s { l with activeReceipts := rs } t
  | settle {l : Layout} {s t : SvmState} {ep tm sink : AccountView} (input : Ptr)
      (entry : DispatchAt input s l.cfg 3) (run : RewardModule.dispatch input s = .ok () t)
      (active : l.activeEpoch = some ep)
      (post : SettlePost l.cfg ep l.targetEscrow tm sink s t) (frame : SettleFrame l ep s t) :
      RewardChainStep l s (l.settle ep) t
  | claim {l : Layout} {s t : SvmState} {ep rc : AccountView} (input : Ptr)
      (entry : DispatchAt input s l.cfg 4) (run : RewardModule.dispatch input s = .ok () t)
      (effect : ClaimEffect l ep rc s t) : RewardChainStep l s effect.layout t
  | revert {l : Layout} {s failed : SvmState} (input : Ptr) (code : UInt64)
      (run : RewardModule.dispatch input s = .err code failed) : RewardChainStep l s l s
  | slot (l : Layout) (s : SvmState) (next : UInt64) (mono : s.slot ≤ next) :
      RewardChainStep l s l { s with slot := next }
  | donation {l : Layout} {s t : SvmState} (increase : Donation l s t) : RewardChainStep l s l t

inductive RewardChainTrace : Layout → SvmState → Layout → SvmState → Prop
  | refl (l : Layout) (s : SvmState) : RewardChainTrace l s l s
  | step {l₀ l₁ l₂ : Layout} {s t u : SvmState} :
      RewardChainTrace l₀ s l₁ t → RewardChainStep l₁ t l₂ u → RewardChainTrace l₀ s l₂ u

theorem slot_preserves {l : Layout} {s : SvmState} (h : RewardTraceInv l s) (next : UInt64) :
    RewardTraceInv l { s with slot := next } := by
  rcases h with ⟨q, t, a, ac, i, es, p⟩
  exact ⟨q, t, a, ac, i, es, p⟩

theorem rewardChainStep_preserves_inv {l l' : Layout} {s t : SvmState}
    (h : RewardTraceInv l s) (step : RewardChainStep l s l' t) : RewardTraceInv l' t := by
  cases step with
  | init _ _ _ effect => exact init_preserves effect
  | start _ _ _ effect => exact start_preserves h effect
  | bid _ _ _ effect => exact bid_preserves h effect
  | settle _ _ _ active post frame => exact settle_preserves h active post frame
  | claim _ _ _ effect => exact claim_preserves h effect
  | revert => exact h
  | slot next _ => exact slot_preserves h next
  | donation increase => exact donation_preserves h increase

theorem rewardChainTrace_preserves_inv {l₀ lN : Layout} {s₀ sN : SvmState}
    (h0 : RewardTraceInv l₀ s₀) (trace : RewardChainTrace l₀ s₀ lN sN) : RewardTraceInv lN sN := by
  induction trace with
  | refl => exact h0
  | step trace step ih => exact rewardChainStep_preserves_inv (ih h0) step

/-- Dispatch opcode 4 reuses the constructive handler result without changing its postcondition. -/
theorem reward_claimQuote_dispatch_exists {s : SvmState} {accs : List SerializedAccSpec}
    {ixLen : UInt64} {cfg ep rc bd qv dt : AccountView}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 1 ≤ ixLen)
    (op : s.readU8 (afterAccsPtr ACC_MEM_LO accs + 8) = 4)
    (claim : ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost cfg ep rc bd qv dt s u) :
    ∃ u, RewardModule.dispatch ACC_MEM_LO s = .ok () u ∧ ClaimPost cfg ep rc bd qv dt s u := by
  unfold RewardModule.dispatch
  refine seq_ld valid.parseIxOnly_valid ?_
  refine seq_req (decide_eq_true len) ?_
  refine seq_ld rfl ?_
  simp only [UInt64.add_zero, op]
  exact claim

/-- The backing invariant supplies both settlement bucket bounds and the escrow debit bound. -/
theorem RewardTraceInv.settle_bounds {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
    {ep : AccountView} (active : l.activeEpoch = some ep) :
    let e := readEpoch s ep l.activeReceipts
    (s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (e.quotePot - epochQuotePaidNat e.quotePot e.totalBids e.virtBids) < 2 ^ 64 ∧
      (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat +
        epochQuotePaidNat e.quotePot e.totalBids e.virtBids < 2 ^ 64 ∧
      e.totalBids ≤ (splBalance s l.targetEscrow).toNat := by
  have eq := (h.activeAccounting ep active).1
  have paid := (epochQuotePaid_le_pot (readEpoch s ep l.activeReceipts).quotePot
    (readEpoch s ep l.activeReceipts).totalBids (readEpoch s ep l.activeReceipts).virtBids).1
  have quote := h.quoteBacking
  have fit := (splBalance s l.quoteVault).toNat_lt
  dsimp only
  exact ⟨by omega, by omega, h.targetBacking ep active⟩

/-- Settlement prerequisites apart from the two bucket-overflow inequalities supplied by backing. -/
structure SettleReady (t : SvmState) (n : UInt64) (cfg ep esc tm tp au sink : AccountView) : Prop where
  activePos : 0 < (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat
  epKey : decide (readPubkey t ep.keyPtr =
      readPubkey t (cfg.dataPtr + RewOff.activeEpochAcc)) = true
  settled0 : t.readU8 (ep.dataPtr + EpochOff.settled) = 0
  slotGe : (t.readU64 (ep.dataPtr + EpochOff.endSlot)).toNat ≤ t.slot.toNat
  escKey : decide (readPubkey t esc.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetEscrow)) =
    true
  tmKey : decide (readPubkey t tm.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetMint)) = true
  tpKey : decide (readPubkey t tp.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetTokProg)) =
    true
  room : StackRoom t 520
  align : t.stackSp.toNat % 8 = 0
  virt3 : (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat + 3 < 2 ^ 64
  denomFit : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
    (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
  burn : (0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
    t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0 →
    ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = t.mem x) → TailMeta t z →
      ∃ w, tokenBurnSigned tp esc tm au (t.readU64 (ep.dataPtr + EpochOff.totalBids)) cfg.keyPtr
            (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z = .ok () w ∧
          StackRoom w 8 ∧ TailMeta z w ∧
          (∀ x, ¬ (x.toNat < STACK_MEM_HI.toNat ∨
            Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) → w.mem x = z.mem x)
  sink : (0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
    t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0 →
    SinkIn t cfg esc tm tp au sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)) ∧ n ≥ 7

theorem SettleReady.to_inputs {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
    {n : UInt64} {ep tm tp au sink : AccountView} (active : l.activeEpoch = some ep)
    (r : SettleReady s n l.cfg ep l.targetEscrow tm tp au sink) :
    SettleIn s n l.cfg ep l.targetEscrow tm tp au sink := by
  have bounds := h.settle_bounds active
  exact ⟨r.activePos, r.epKey, r.settled0, r.slotGe, r.escKey, r.tmKey, r.tpKey,
    r.room, r.align, r.virt3, r.denomFit, bounds.1, bounds.2.1, r.burn, r.sink⟩

/-- Constructive claim liveness from backing at the start of a certified chain trace. -/
theorem reward_claimQuote_trace_exists_from_start {l₀ l : Layout} {start s : SvmState}
    (h0 : RewardTraceInv l₀ start) (trace : RewardChainTrace l₀ start l s)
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
  have h := rewardChainTrace_preserves_inv h0 trace
  apply reward_claimQuote_dispatch_exists valid ixLenPos opcode
  exact handleClaimQuote_exists_from_inv h epoch receipt valid len a0 h1 h2 h3 h4 h5 h6 h7 h8
    G room lam denomFit credit spl0 base linked callerLen pda off

/-- Compiled settlement liveness with overflow bounds discharged by backing at the trace start. -/
theorem reward_settleEpoch_trace_exists_from_start {l₀ l : Layout} {start s : SvmState}
    (h0 : RewardTraceInv l₀ start) (trace : RewardChainTrace l₀ start l s)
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
  have h := rewardChainTrace_preserves_inv h0 trace
  obtain ⟨u, run, post, _⟩ := reward_settleEpoch_dispatch_exists parse c1 c2 c3 c4 c5 guards geo
    (ready.to_inputs h active) len op
  exact ⟨u, run, post⟩

/-- An extra quote account, disjoint from the six settlement accounts and instruction bytes. -/
def traceWitnessQuote : AccountView := ACC_MEM_LO + 100000

def traceWitnessLayout : Layout :=
  ⟨settleWitnessAccount 0, traceWitnessQuote, settleWitnessAccount 3,
    some (settleWitnessAccount 1), [], []⟩

def traceWitnessBefore : SvmState :=
  settleWitnessState.writeU64 (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF) 10

def traceWitnessDonated : SvmState :=
  settleWitnessState.writeU64 (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF) 11

private theorem traceWitness_initial : RewardTraceInv traceWitnessLayout traceWitnessBefore := by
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

private theorem traceWitness_donation : Donation traceWitnessLayout traceWitnessBefore traceWitnessDonated := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [Layout.epochs, traceWitnessLayout, List.map_nil]
  · intro ep hep
    have eq : ep = settleWitnessAccount 1 := Option.some.inj hep.symm
    subst ep
    apply Eq.trans (b := (⟨10, 0, 0, 0, 0, 0, []⟩ : Epoch))
    · decide +kernel
    · decide +kernel
  · intro ep hep
    rcases hep with hep | ⟨rs, hp⟩
    · have eq : ep = settleWitnessAccount 1 := Option.some.inj hep.symm
      subst ep
      decide +kernel
    · cases hp
  · decide +kernel
  · decide +kernel
  · intro x hx
    have outside : x.toNat < (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat ∨
        (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat + 8 ≤ x.toNat := by
      have hq : ¬ Sp (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x :=
        fun h => hx (Or.inl h)
      unfold Sp at hq
      omega
    unfold traceWitnessDonated traceWitnessBefore
    rw [CPI.mem_writeU64_outside_nat _ _ _ _ (by decide +kernel) outside,
      CPI.mem_writeU64_outside_nat _ _ _ _ (by decide +kernel) outside]
  · rfl

private theorem traceWitness_skip_step {a b c : Ptr} {n : UInt64}
    (nz : n ≠ 0) (next : AccountView.nextCursor a traceWitnessDonated = .ok b traceWitnessDonated)
    (rest : skipAccounts b (n - 1) traceWitnessDonated = .ok c traceWitnessDonated) :
    skipAccounts a n traceWitnessDonated = .ok c traceWitnessDonated := by
  rw [skipAccounts, dite_eq_right nz, bind_ok_iff]
  exact ⟨b, traceWitnessDonated, next, rest⟩

private theorem traceWitness_parse :
    parseIxOnly ACC_MEM_LO traceWitnessDonated =
      .ok (6, settleWitnessAccount 0, ⟨settleWitnessAccount 6 + 8, 1⟩,
        settleWitnessAccount 6 + 9) traceWitnessDonated := by
  have skip : skipAccounts (settleWitnessAccount 0) 6 traceWitnessDonated =
      .ok (settleWitnessAccount 6) traceWitnessDonated := by
    apply traceWitness_skip_step (b := settleWitnessAccount 1) (by decide +kernel) (by rfl)
    apply traceWitness_skip_step (b := settleWitnessAccount 2) (by decide +kernel) (by rfl)
    apply traceWitness_skip_step (b := settleWitnessAccount 3) (by decide +kernel) (by rfl)
    apply traceWitness_skip_step (b := settleWitnessAccount 4) (by decide +kernel) (by rfl)
    apply traceWitness_skip_step (b := settleWitnessAccount 5) (by decide +kernel) (by rfl)
    apply traceWitness_skip_step (b := settleWitnessAccount 6) (by decide +kernel) (by rfl)
    rw [skipAccounts, dite_eq_left (by decide +kernel)]
    rfl
  unfold parseIxOnly
  rw [bind_ok_iff]
  refine ⟨6, traceWitnessDonated, rfl, ?_⟩
  rw [bind_ok_iff]
  exact ⟨settleWitnessAccount 6, traceWitnessDonated, skip, rfl⟩

/-- Deterministic concrete result, used only to check the witness's untouched accounting reads. -/
def traceWitnessAfter : SvmState :=
  match RewardModule.dispatch ACC_MEM_LO traceWitnessDonated with
  | .ok _ u => u
  | .err _ _ => traceWitnessDonated

private theorem traceWitness_frame {u : SvmState}
    (run : RewardModule.dispatch ACC_MEM_LO traceWitnessDonated = .ok () u) :
    SettleFrame traceWitnessLayout (settleWitnessAccount 1) traceWitnessDonated u := by
  have eq : traceWitnessAfter = u := by
    unfold traceWitnessAfter
    rw [run]
  rw [← eq]
  constructor
  · constructor
    · intro p hp
      cases hp
    · intro p hp
      cases hp
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro r hr
    cases hr

private theorem traceWitness_ready :
    SettleReady traceWitnessDonated 6 (settleWitnessAccount 0) (settleWitnessAccount 1)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 5)
      (settleWitnessAccount 2) (settleWitnessAccount 6) := by
  have zero : (traceWitnessDonated.readU64
      ((settleWitnessAccount 1).dataPtr + EpochOff.totalBids)).toNat = 0 := by decide +kernel
  constructor
  all_goals first
    | decide +kernel
    | exact ⟨by decide +kernel, by decide +kernel⟩
    | intro pos
      rw [zero] at pos
      exact (Nat.lt_irrefl 0 pos).elim

/-- A strict unsolicited donation followed by compiled opcode 3, with invariant backing
at the resulting state and the epoch moved into the settled layout. -/
theorem rewardChainTrace_nonvacuity :
    RewardTraceInv traceWitnessLayout traceWitnessBefore ∧
    (splBalance traceWitnessBefore traceWitnessQuote).toNat = 10 ∧
    (splBalance traceWitnessDonated traceWitnessQuote).toNat = 11 ∧
    ∃ l₁ u, RewardChainTrace traceWitnessLayout traceWitnessBefore l₁ u ∧
      RewardModule.dispatch ACC_MEM_LO traceWitnessDonated = .ok () u ∧
      RewardTraceInv l₁ u ∧ l₁.activeEpoch = none ∧
      (settleWitnessAccount 1, []) ∈ l₁.settledEpochs := by
  refine ⟨traceWitness_initial, by decide +kernel, by decide +kernel, ?_⟩
  have before : RewardChainTrace traceWitnessLayout traceWitnessBefore
      traceWitnessLayout traceWitnessDonated :=
    (RewardChainTrace.refl _ _).step (.donation traceWitness_donation)
  obtain ⟨u, run, post⟩ := reward_settleEpoch_trace_exists_from_start traceWitness_initial before
    rfl traceWitness_parse
    (show AccountView.nextCursor (settleWitnessAccount 0) traceWitnessDonated =
      .ok (settleWitnessAccount 1) traceWitnessDonated from rfl)
    (show AccountView.nextCursor (settleWitnessAccount 1) traceWitnessDonated =
      .ok (settleWitnessAccount 2) traceWitnessDonated from rfl)
    (show AccountView.nextCursor (settleWitnessAccount 2) traceWitnessDonated =
      .ok (settleWitnessAccount 3) traceWitnessDonated from rfl)
    (show AccountView.nextCursor (settleWitnessAccount 3) traceWitnessDonated =
      .ok (settleWitnessAccount 4) traceWitnessDonated from rfl)
    (show AccountView.nextCursor (settleWitnessAccount 4) traceWitnessDonated =
      .ok (settleWitnessAccount 5) traceWitnessDonated from rfl)
    (by
      constructor
      all_goals decide +kernel)
    (by
      constructor
      all_goals decide +kernel) traceWitness_ready (by decide +kernel) (by decide +kernel)
  have entry : DispatchAt ACC_MEM_LO traceWitnessDonated traceWitnessLayout.cfg 3 :=
    ⟨6, ⟨settleWitnessAccount 6 + 8, 1⟩, settleWitnessAccount 6 + 9,
      traceWitness_parse, by decide +kernel, by decide +kernel⟩
  have trace := before.step (.settle ACC_MEM_LO entry run rfl post (traceWitness_frame run))
  exact ⟨_, u, trace, run, rewardChainTrace_preserves_inv traceWitness_initial trace,
    rfl, List.mem_cons_self⟩

/-- The compiled runtime has five handlers. In particular, opcode five cannot fund quote. -/
theorem reward_dispatch_rejects_ge_five {input : Ptr} {s : SvmState}
    {n : UInt64} {cfg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (len : decide (ix.len ≥ 1) = true) (op : 5 ≤ (s.readU8 ix.ptr).toNat) :
    RewardModule.dispatch input s = .err PErr.invalidInstruction s := by
  have ne0 : s.readU8 ix.ptr ≠ 0 := by
    intro eq
    rw [eq] at op
    contradiction
  have ne1 : s.readU8 ix.ptr ≠ 1 := by
    intro eq
    rw [eq] at op
    contradiction
  have ne2 : s.readU8 ix.ptr ≠ 2 := by
    intro eq
    rw [eq] at op
    contradiction
  have ne3 : s.readU8 ix.ptr ≠ 3 := by
    intro eq
    rw [eq] at op
    contradiction
  have ne4 : s.readU8 ix.ptr ≠ 4 := by
    intro eq
    rw [eq] at op
    contradiction
  unfold RewardModule.dispatch
  simp only [Bind.bind, SolanaM.bind, parse]
  simp [SolanaM.require, len, loadU8, rawLoadU8, SolanaM.pure,
    ne0, ne1, ne2, ne3, ne4, SolanaM.fail]


/-- Invalid compiled opcodes extend any certified trace by an unchanged state and layout. -/
theorem rewardChainTrace_invalid_extend {l₀ l : Layout} {s₀ s : SvmState}
    (trace : RewardChainTrace l₀ s₀ l s) {input : Ptr}
    {n : UInt64} {cfg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (len : decide (ix.len ≥ 1) = true) (op : 5 ≤ (s.readU8 ix.ptr).toNat) :
    RewardModule.dispatch input s = .err PErr.invalidInstruction s ∧ RewardChainTrace l₀ s₀ l s := by
  have run := reward_dispatch_rejects_ge_five parse len op
  exact ⟨run, trace.step (.revert input PErr.invalidInstruction run)⟩

end Percolator.Verify.TypedRewardTraceInv

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardTraceInv."
