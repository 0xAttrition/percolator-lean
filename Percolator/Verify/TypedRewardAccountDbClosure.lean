import Percolator.Verify.TypedRewardAccountDbTrace

/-!
Ownership and config binding rule out the original start/vault alias. A separate receipt-tracking
obligation remains: an existing on-chain bid receipt need not occur in the layout's active list.
A successful bid to that receipt inserts its old balance as well as the new deposit into the list,
whereas the epoch total increases only by the new deposit.
-/
namespace Percolator.Verify.TypedRewardAccountDbClosure

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardTraceInv

/-- The config can never be either token vault under the tightened ownership facts. -/
theorem rewardDbInv_cfg_not_vault {L : RewardDbLayout} {c : AccountDb} (inv : RewardDbInv L c) :
    L.cfgKey ≠ L.quoteVaultKey ∧ L.cfgKey ≠ L.targetEscrowKey :=
  inv.binding.not_vault inv.binding.cfgOwner

/-- In particular, the original active-epoch/quote-vault alias is excluded. -/
theorem rewardDbInv_active_not_vault {L : RewardDbLayout} {c : AccountDb}
    (inv : RewardDbInv L c) {ep : Pubkey} (active : L.activeEpoch? = some ep) :
    ep ≠ L.quoteVaultKey ∧ ep ≠ L.targetEscrowKey :=
  inv.binding.not_vault (inv.binding.activeOwner ep active)

/-- Settled epochs have the same ownership separation as the active epoch. -/
theorem rewardDbInv_settled_not_vault {L : RewardDbLayout} {c : AccountDb}
    (inv : RewardDbInv L c) {p : Pubkey × List Pubkey} (member : p ∈ L.settledEpochs) :
    p.1 ≠ L.quoteVaultKey ∧ p.1 ≠ L.targetEscrowKey :=
  inv.binding.not_vault (inv.binding.settledOwner p member)

/-- Receipt accounting bytes cannot be changed by writing either token vault. -/
theorem rewardDbInv_receipt_not_vault {L : RewardDbLayout} {c : AccountDb}
    (inv : RewardDbInv L c) {rc : Pubkey} (member : rc ∈ L.receipts) :
    rc ≠ L.quoteVaultKey ∧ rc ≠ L.targetEscrowKey :=
  inv.binding.not_vault (inv.binding.receiptOwner rc member)

private def key (n : Nat) : Pubkey := ⟨UInt64.ofNat n, 0, 0, 0⟩

private def bytes (size : Nat) (words : List (UInt64 × UInt64)) : ByteArray :=
  ⟨((List.range size).map fun i =>
    match words.find? (fun w => w.1.toNat ≤ i && i < w.1.toNat + 8) with
    | none => 0
    | some w => (w.2 >>> (UInt64.ofNat (i - w.1.toNat) * 8)).toUInt8).toArray⟩

private def cfg : ByteArray :=
  bytes 400
    [(0, MAGIC_REWARD.toUInt64), (RewOff.activeQuote, 10), (RewOff.activeEpochAcc, 2),
      (RewOff.targetEscrow, 4), (RewOff.targetMint, 5),
      (RewOff.targetTokProg, splTokenProgId.w0), (RewOff.targetTokProg + 8, splTokenProgId.w1),
      (RewOff.targetTokProg + 16, splTokenProgId.w2), (RewOff.targetTokProg + 24, splTokenProgId.w3),
      (RewOff.quoteVault, 8)]

private def receipt : ByteArray :=
  bytes 120 [(0, MAGIC_BID.toUInt64), (BidOff.cfg, 1), (BidOff.epochAcc, 2),
    (BidOff.bidder, 6), (BidOff.amount, 1)]

private def database : AccountDb :=
  { accts := fun k => some
      { key := k
        owner := if k = key 4 ∨ k = key 5 ∨ k = key 7 ∨ k = key 8 then splTokenProgId
          else Pubkey.zero
        lamports := 0
        data := if k = key 1 then cfg
          else if k = key 2 then bytes 112
            [(0, MAGIC_EPOCH.toUInt64), (EpochOff.cfg, 1), (EpochOff.quotePot, 10),
              (EpochOff.totalBids, 1), (EpochOff.endSlot, 1)]
          else if k = key 3 ∨ k = key 9 then receipt
          else if k = key 4 then bytes 165 [(0, 5), (64, 1), (108, 1)]
          else if k = key 5 then bytes 82 [(45, 1)]
          else if k = key 7 then bytes 165 [(0, 5), (32, 6), (64, 10), (108, 1)]
          else if k = key 8 then bytes 165 [(64, 10)]
          else ByteArray.empty }
    keysConsistent := by
      intro k acct same
      cases same
      rfl }

private def layout : RewardDbLayout :=
  { progId := Pubkey.zero
    cfgKey := key 1
    quoteVaultKey := key 8
    targetEscrowKey := key 4
    activeEpoch? := some (key 2)
    activeReceipts := [key 9]
    settledEpochs := [] }

private def transaction : RewardDbTxn :=
  { metas := [⟨key 1, false⟩, ⟨key 2, true⟩, ⟨key 3, true⟩, ⟨key 6, false⟩,
      ⟨key 7, true⟩, ⟨key 4, true⟩, ⟨key 5, false⟩, ⟨splTokenProgId, false⟩]
    signers := [key 6]
    ix := ⟨#[2, 1, 0, 0, 0, 0, 0, 0, 0]⟩ }

private def resultOk : SvmStep Unit → Bool
  | .ok () _ => true
  | .err _ _ => false

private theorem dispatch_ok :
    resultOk (RewardModule.dispatch ACC_MEM_LO (transaction.serialize layout database)) = true := by
  decide +kernel

private theorem initial_binding : RewardDbBinding layout database := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Or.inl (by decide +kernel)
  · intro ep active
    change some (key 2) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro p member
    cases member
  · intro rc member
    change rc ∈ [key 9] at member
    have eq := List.mem_singleton.mp member
    subst rc
    decide +kernel
  · decide +kernel
  · decide +kernel

private theorem initial_inv : RewardDbInv layout database := by
  constructor
  · decide +kernel
  · intro ep active
    change some (key 2) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro ep active
    change some (key 2) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro ep active
    change some (key 2) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro idle
    cases idle
  · intro p member
    cases member
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · intro idle
    cases idle
  · exact initial_binding

private theorem bound : transaction.Bound layout database := by
  constructor
  · unfold AgaveTxBounds
    refine ⟨by decide +kernel, ?_, by decide +kernel⟩
    intro m hm
    simp only [transaction, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _
    rfl
  · decide +kernel
  · decide +kernel
  · exact defaultCpiHandler_satisfies_cpiPolicyAgaveStrict _

private theorem succeeds :
    transaction.Succeeds layout database (transaction.execute layout database) := by
  have ok := dispatch_ok
  cases run : RewardModule.dispatch ACC_MEM_LO (transaction.serialize layout database) with
  | ok value post =>
    cases value
    have success : transaction.Succeeds layout database
        (commitTx database transaction.metas transaction.signers post) :=
      ⟨rfl, post, run, rfl⟩
    rw [success.execute]
    exact success
  | err code failed =>
    rw [run] at ok
    cases ok

private theorem final_epoch :
    dbEpoch (transaction.execute layout database) (key 2) [key 3, key 9] =
      ⟨10, 2, 0, 0, 0, 0, [2, 1]⟩ := by
  decide +kernel

/-- Ownership and vault binding alone do not make arbitrary receipt lists complete. -/
theorem rewardDbStep_receipt_tracking_counterexample :
    ∃ L c L' c', RewardDbStep L c L' c' ∧ RewardDbInv L c ∧ ¬ RewardDbInv L' c' := by
  refine ⟨layout, database, layout.bid (key 3), transaction.execute layout database, ?_, initial_inv, ?_⟩
  · exact .submitBid (tx := transaction) (key 2) (key 3) rfl rfl rfl rfl bound succeeds
  · intro inv
    have accounting := (inv.activeAccounting (key 2) rfl).2.2.2
    change (dbEpoch (transaction.execute layout database) (key 2) [key 3, key 9]).unclaimed.sum =
      (dbEpoch (transaction.execute layout database) (key 2) [key 3, key 9]).totalBids at accounting
    rw [final_epoch] at accounting
    change 3 = 2 at accounting
    omega

/-- Trace preservation needs a receipt-tracking condition in addition to ownership and key binding. -/
theorem rewardDbTrace_receipt_tracking_obstruction :
    ¬ (∀ {L c L' c'}, RewardDbInv L c → RewardDbTrace L c L' c' → RewardDbInv L' c') := by
  intro preserves
  obtain ⟨L, c, L', c', step, inv, fails⟩ := rewardDbStep_receipt_tracking_counterexample
  exact fails (preserves inv ((RewardDbTrace.refl L c).step step))

end Percolator.Verify.TypedRewardAccountDbClosure

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardAccountDbClosure."
