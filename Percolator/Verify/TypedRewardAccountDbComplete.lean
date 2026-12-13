import Percolator.Verify.TypedRewardAccountDbClosure

/-!
Exact persistent receipt tracking, including soundness of every tracked receipt.
The compiled config has no `hasActiveEpoch` field. Active binding uses its actual epoch pointer.
Both vaults are custodied by a fixed authority PDA without transaction signing privileges.
Mint identities and the target token program are bound to the persistent config.
-/
namespace Percolator.Verify.TypedRewardAccountDbComplete

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace

/-- A live receipt bound to the persistent config, epoch account, and epoch identifier. -/
def RewardReceiptBound (L : RewardDbLayout) (c : AccountDb)
    (rc ep : Pubkey) (epId : UInt64) : Prop :=
  dbOwner c rc = L.progId ∧
    (dbWord c rc BidOff.magic).toUInt32 = MAGIC_BID ∧
    dbPubkey c rc BidOff.cfg = L.cfgKey ∧
    dbPubkey c rc BidOff.epochAcc = ep ∧ dbWord c rc BidOff.epochId = epId

/-- Sound tracking at the current identifier, with coverage at every identifier. -/
structure RewardReceiptExact (L : RewardDbLayout) (c : AccountDb) : Prop where
  active : ∀ ep, L.activeEpoch? = some ep → ∀ rc,
    rc ∈ L.activeReceipts ↔ RewardReceiptBound L c rc ep (dbWord c ep EpochOff.epochId)
  activeComplete : ∀ ep, L.activeEpoch? = some ep → ∀ rc epId,
    RewardReceiptBound L c rc ep epId → rc ∈ L.activeReceipts
  inactive : L.activeEpoch? = none → L.activeReceipts = []
  settled : ∀ p ∈ L.settledEpochs, p.2.Nodup ∧ ∀ rc,
    rc ∈ p.2 ↔ RewardReceiptBound L c rc p.1 (dbWord c p.1 EpochOff.epochId)
  settledComplete : ∀ p ∈ L.settledEpochs, ∀ rc epId,
    RewardReceiptBound L c rc p.1 epId → rc ∈ p.2
  untracked : ∀ ep, L.activeEpoch? ≠ some ep → ep ∉ L.settledEpochs.map Prod.fst →
    ∀ rc epId, ¬ RewardReceiptBound L c rc ep epId

/-- Persistent epoch identity and config magic supplement the existing ownership bindings. -/
structure RewardEpochBinding (L : RewardDbLayout) (c : AccountDb) : Prop where
  cfgMagic : (dbWord c L.cfgKey RewOff.magic).toUInt32 = MAGIC_REWARD
  active : ∀ ep, L.activeEpoch? = some ep →
    dbOwner c ep = L.progId ∧
      (dbWord c ep EpochOff.magic).toUInt32 = MAGIC_EPOCH ∧
      dbPubkey c ep EpochOff.cfg = L.cfgKey ∧
      dbByte c ep EpochOff.settled = 0 ∧
      ep ∉ L.settledEpochs.map Prod.fst ∧
      dbPubkey c L.cfgKey RewOff.activeEpochAcc = ep
  settled : ∀ p ∈ L.settledEpochs,
    dbOwner c p.1 = L.progId ∧
      (dbWord c p.1 EpochOff.magic).toUInt32 = MAGIC_EPOCH ∧
      dbPubkey c p.1 EpochOff.cfg = L.cfgKey ∧ dbByte c p.1 EpochOff.settled ≠ 0
  settledDistinct : (L.settledEpochs.map Prod.fst).Nodup

/-- SPL custody fields checked by `checkInitializedTokAcc`, plus config mint/program binding.
The quote program is canonical SPL Token. `RewardCfg` has no quote-program pubkey field. -/
structure RewardDbCustody (authPda : Pubkey) (L : RewardDbLayout) (c : AccountDb) : Prop where
  derived : pdaDerive (pda3SeedsBytes TAG_REW_AUTH L.cfgKey (dbByte c L.cfgKey RewOff.pdaBump))
    (pubkeyToBytes L.progId) = pubkeyToBytes authPda
  offCurve : ConcreteIsOffCurvePda authPda
  quoteAuthority : dbPubkey c L.quoteVaultKey 32 = authPda
  targetAuthority : dbPubkey c L.targetEscrowKey 32 = authPda
  quoteDelegate : byteArrayReadU32 (dbData c L.quoteVaultKey) 72 = 0
  targetDelegate : byteArrayReadU32 (dbData c L.targetEscrowKey) 72 = 0
  quoteCloseAuthority : byteArrayReadU32 (dbData c L.quoteVaultKey) 129 = 0
  targetCloseAuthority : byteArrayReadU32 (dbData c L.targetEscrowKey) 129 = 0
  quoteInitialized : dbByte c L.quoteVaultKey 108 = 1
  targetInitialized : dbByte c L.targetEscrowKey 108 = 1
  distinct : L.quoteVaultKey ≠ L.targetEscrowKey
  quoteMint : dbPubkey c L.quoteVaultKey 0 = dbPubkey c L.cfgKey RewOff.quoteMint
  targetMint : dbPubkey c L.targetEscrowKey 0 = dbPubkey c L.cfgKey RewOff.targetMint
  targetProgram : dbOwner c L.targetEscrowKey = dbPubkey c L.cfgKey RewOff.targetTokProg

/-- Accounting, exact live receipt tracking, epoch/config binding, and PDA token custody. -/
structure CompleteRewardDbInv (authPda : Pubkey) (L : RewardDbLayout) (c : AccountDb) : Prop where
  accounting : RewardDbInv L c
  receipts : RewardReceiptExact L c
  epochs : RewardEpochBinding L c
  custody : RewardDbCustody authPda L c

/-- A successful compiled transaction with an authority that cannot sign an outer transaction. -/
inductive CompleteRewardDbStep (authPda : Pubkey) :
    RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | init {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn}
      (unsigned : authPda ∉ tx.signers)
      (opcode : byteArrayRead tx.ix 0 = 0) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      CompleteRewardDbStep authPda L c L.init d
  | startEpoch {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} (epKey : Pubkey)
      (unsigned : authPda ∉ tx.signers)
      (idle : L.activeEpoch? = none) (fresh : epKey ∉ L.settledEpochs.map Prod.fst)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (opcode : byteArrayRead tx.ix 0 = 1) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      CompleteRewardDbStep authPda L c (L.start epKey) d
  | submitBid {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn}
      (epKey rcKey : Pubkey) (unsigned : authPda ∉ tx.signers)
      (active : L.activeEpoch? = some epKey)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (receiptMeta : (tx.metas[2]?).map TxAccMeta.key = some rcKey)
      (opcode : byteArrayRead tx.ix 0 = 2) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      CompleteRewardDbStep authPda L c (L.bid rcKey) d
  | settleEpoch {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn}
      (epKey : Pubkey) (unsigned : authPda ∉ tx.signers)
      (active : L.activeEpoch? = some epKey)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (opcode : byteArrayRead tx.ix 0 = 3) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      CompleteRewardDbStep authPda L c (L.settle epKey) d
  | claimQuote {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} (epKey rcKey : Pubkey)
      (before after : List (Pubkey × List Pubkey)) (pre rest : List Pubkey)
      (unsigned : authPda ∉ tx.signers)
      (split : L.settledEpochs = before ++ (epKey, pre ++ rcKey :: rest) :: after)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (receiptMeta : (tx.metas[2]?).map TxAccMeta.key = some rcKey)
      (opcode : byteArrayRead tx.ix 0 = 4) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      CompleteRewardDbStep authPda L c { L with settledEpochs := before ++ (epKey, pre ++ rest) :: after } d
  | revert {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn} (code : UInt64) (failed : SvmState)
      (unsigned : authPda ∉ tx.signers) (bound : tx.Bound L c)
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .err code failed) :
      CompleteRewardDbStep authPda L c L c
  | slot (L : RewardDbLayout) (c : AccountDb) (next : UInt64) (mono : c.slot ≤ next) :
      CompleteRewardDbStep authPda L c L { c with slot := next }
  | donation {L : RewardDbLayout} {c d : AccountDb} (increase : RewardDbDonation L c d) :
      CompleteRewardDbStep authPda L c L d

/-- Freshly serialized compiled transactions, rollback, ticks, and vault donations. -/
inductive CompleteRewardDbTrace (authPda : Pubkey) :
    RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | refl (L : RewardDbLayout) (c : AccountDb) : CompleteRewardDbTrace authPda L c L c
  | step {L₀ L₁ L₂ : RewardDbLayout} {c d e : AccountDb} :
      CompleteRewardDbTrace authPda L₀ c L₁ d → CompleteRewardDbStep authPda L₁ d L₂ e →
        CompleteRewardDbTrace authPda L₀ c L₂ e

/-- Forgetting the PDA restriction recovers a genuine database step. -/
theorem CompleteRewardDbStep.to_rewardDbStep {authPda : Pubkey}
    {L L' : RewardDbLayout} {c d : AccountDb} (step : CompleteRewardDbStep authPda L c L' d) :
    RewardDbStep L c L' d := by
  cases step with
  | init unsigned opcode bound run => exact .init opcode bound run
  | startEpoch ep unsigned idle fresh epochMeta opcode bound run =>
    exact .startEpoch ep idle fresh epochMeta opcode bound run
  | submitBid ep rc unsigned active epochMeta receiptMeta opcode bound run =>
    exact .submitBid ep rc active epochMeta receiptMeta opcode bound run
  | settleEpoch ep unsigned active epochMeta opcode bound run =>
    exact .settleEpoch ep active epochMeta opcode bound run
  | claimQuote ep rc before after pre rest unsigned split epochMeta receiptMeta opcode bound run =>
    exact .claimQuote ep rc before after pre rest split epochMeta receiptMeta opcode bound run
  | revert code failed unsigned bound run => exact .revert code failed bound run
  | slot next mono => exact .slot _ _ next mono
  | donation increase => exact .donation increase

/-- Every complete trace executes the original compiled database relation. -/
theorem CompleteRewardDbTrace.to_rewardDbTrace {authPda : Pubkey}
    {L L' : RewardDbLayout} {c d : AccountDb} (trace : CompleteRewardDbTrace authPda L c L' d) :
    RewardDbTrace L c L' d := by
  induction trace with
  | refl => exact .refl _ _
  | step previous step ih => exact ih.step step.to_rewardDbStep

/-- Complete traces compose across fresh transaction serializations. -/
theorem CompleteRewardDbTrace.append {authPda : Pubkey} {L₀ L₁ L₂ : RewardDbLayout} {c d e : AccountDb}
    (first : CompleteRewardDbTrace authPda L₀ c L₁ d)
    (second : CompleteRewardDbTrace authPda L₁ d L₂ e) : CompleteRewardDbTrace authPda L₀ c L₂ e := by
  induction second with
  | refl => exact first
  | step previous step ih => exact (ih first).step step

/-- A tracked active receipt can no longer carry a phantom amount behind zero magic. -/
theorem CompleteRewardDbInv.active_receipt_magic {authPda : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    (inv : CompleteRewardDbInv authPda L c) {ep rc : Pubkey}
    (active : L.activeEpoch? = some ep) (tracked : rc ∈ L.activeReceipts) :
    (dbWord c rc BidOff.magic).toUInt32 = MAGIC_BID :=
  ((inv.receipts.active ep active rc).mp tracked).2.1

/-- A live receipt for a tracked epoch must have that epoch's current identifier. -/
theorem CompleteRewardDbInv.active_receipt_epochId {authPda : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    (inv : CompleteRewardDbInv authPda L c) {ep rc : Pubkey} {epId : UInt64}
    (active : L.activeEpoch? = some ep) (bound : RewardReceiptBound L c rc ep epId) :
    epId = dbWord c ep EpochOff.epochId := by
  have tracked := inv.receipts.activeComplete ep active rc epId bound
  have sound := (inv.receipts.active ep active rc).mp tracked
  exact bound.2.2.2.2.symm.trans sound.2.2.2.2

/-- Every settled receipt is live, rather than merely included in the accounting sum. -/
theorem CompleteRewardDbInv.settled_receipt_magic {authPda : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    (inv : CompleteRewardDbInv authPda L c) {p : Pubkey × List Pubkey} {rc : Pubkey}
    (epoch : p ∈ L.settledEpochs) (tracked : rc ∈ p.2) :
    (dbWord c rc BidOff.magic).toUInt32 = MAGIC_BID :=
  (((inv.receipts.settled p epoch).2 rc).mp tracked).2.1

/-- Both token vaults have owners distinct from the reward program. -/
theorem CompleteRewardDbInv.vault_owners {authPda : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    (inv : CompleteRewardDbInv authPda L c) :
    dbOwner c L.quoteVaultKey ≠ L.progId ∧ dbOwner c L.targetEscrowKey ≠ L.progId := by
  constructor
  · rw [inv.accounting.binding.quoteOwner]
    exact Ne.symm inv.accounting.binding.notToken
  · rcases inv.accounting.binding.targetOwner with token | token2022
    · rw [token]
      exact Ne.symm inv.accounting.binding.notToken
    · rw [token2022]
      exact Ne.symm inv.accounting.binding.notToken2022

/-- Clock ticks preserve exact tracking because account bytes and owners do not change. -/
theorem CompleteRewardDbInv.slot {authPda : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    (inv : CompleteRewardDbInv authPda L c) (next : UInt64) :
    CompleteRewardDbInv authPda L { c with slot := next } :=
  ⟨inv.accounting.slot next,
    ⟨inv.receipts.active, inv.receipts.activeComplete, inv.receipts.inactive,
      inv.receipts.settled, inv.receipts.settledComplete, inv.receipts.untracked⟩,
    ⟨inv.epochs.cfgMagic, inv.epochs.active, inv.epochs.settled, inv.epochs.settledDistinct⟩,
    ⟨inv.custody.derived, inv.custody.offCurve, inv.custody.quoteAuthority, inv.custody.targetAuthority,
      inv.custody.quoteDelegate, inv.custody.targetDelegate,
      inv.custody.quoteCloseAuthority, inv.custody.targetCloseAuthority,
      inv.custody.quoteInitialized, inv.custody.targetInitialized, inv.custody.distinct,
      inv.custody.quoteMint, inv.custody.targetMint, inv.custody.targetProgram⟩⟩

/-- Failed compiled dispatches preserve the full invariant through database rollback. -/
theorem completeRewardDb_revert_preserves_inv {authPda : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {tx : RewardDbTxn} {code : UInt64} {failed : SvmState}
    (inv : CompleteRewardDbInv authPda L c)
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .err code failed) :
    CompleteRewardDbInv authPda L (tx.execute L c) := by
  rw [RewardDbTxn.revert run]
  exact inv

private theorem donation_owned_data {L : RewardDbLayout} {c d : AccountDb}
    (inv : RewardDbInv L c) (increase : RewardDbDonation L c d)
    {key : Pubkey} (owner : dbOwner c key = L.progId) : dbData d key = dbData c key := by
  have different := inv.binding.not_vault owner
  exact increase.other key different.1 different.2

/-- Token metadata outside the amount field is unchanged by a vault donation. -/
private theorem donation_vault_pubkeys {L : RewardDbLayout} {c d : AccountDb}
    (increase : RewardDbDonation L c d) {key : Pubkey}
    (vault : key = L.quoteVaultKey ∨ key = L.targetEscrowKey) :
    dbPubkey d key 0 = dbPubkey c key 0 ∧ dbPubkey d key 32 = dbPubkey c key 32 := by
  constructor
  all_goals
    simp (disch := decide) only [dbPubkey, dbWord, byteArrayReadU64, byteArrayReadU32,
      UInt64.reduceAdd, UInt64.reduceToNat, increase.vaultData key vault]

/-- Custody survives donations, which only increase vault amount fields. -/
theorem RewardDbCustody.donation {authPda : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (custody : RewardDbCustody authPda L c) (inv : RewardDbInv L c)
    (increase : RewardDbDonation L c d) : RewardDbCustody authPda L d := by
  have quote := donation_vault_pubkeys increase (Or.inl rfl : L.quoteVaultKey = L.quoteVaultKey ∨ _)
  have target := donation_vault_pubkeys increase (Or.inr rfl : _ ∨ L.targetEscrowKey = L.targetEscrowKey)
  have cfgData := donation_owned_data inv increase inv.binding.cfgOwner
  have cfg (off : UInt64) : dbPubkey d L.cfgKey off = dbPubkey c L.cfgKey off := by
    simp only [dbPubkey, dbWord, cfgData]
  have delegate (key : Pubkey) (vault : key = L.quoteVaultKey ∨ key = L.targetEscrowKey) :
      byteArrayReadU32 (dbData d key) 72 = byteArrayReadU32 (dbData c key) 72 := by
    simp (disch := decide) only [byteArrayReadU32, increase.vaultData key vault]
  have close (key : Pubkey) (vault : key = L.quoteVaultKey ∨ key = L.targetEscrowKey) :
      byteArrayReadU32 (dbData d key) 129 = byteArrayReadU32 (dbData c key) 129 := by
    simp (disch := decide) only [byteArrayReadU32, increase.vaultData key vault]
  have initialized (key : Pubkey) (vault : key = L.quoteVaultKey ∨ key = L.targetEscrowKey) :
      dbByte d key 108 = dbByte c key 108 := by
    exact increase.vaultData key vault 108 (Or.inr (by decide))
  constructor
  · simpa only [dbByte, cfgData] using custody.derived
  · exact custody.offCurve
  · exact quote.2.trans custody.quoteAuthority
  · exact target.2.trans custody.targetAuthority
  · exact (delegate _ (Or.inl rfl)).trans custody.quoteDelegate
  · exact (delegate _ (Or.inr rfl)).trans custody.targetDelegate
  · exact (close _ (Or.inl rfl)).trans custody.quoteCloseAuthority
  · exact (close _ (Or.inr rfl)).trans custody.targetCloseAuthority
  · exact (initialized _ (Or.inl rfl)).trans custody.quoteInitialized
  · exact (initialized _ (Or.inr rfl)).trans custody.targetInitialized
  · exact custody.distinct
  · rw [quote.1, cfg]
    exact custody.quoteMint
  · rw [target.1, cfg]
    exact custody.targetMint
  · rw [increase.owners, cfg]
    exact custody.targetProgram

/-- Donations cannot create or erase reward receipts, including untracked receipts. -/
theorem RewardReceiptBound.donation_iff {L : RewardDbLayout} {c d : AccountDb}
    (inv : RewardDbInv L c) (increase : RewardDbDonation L c d) (rc ep : Pubkey) (epId : UInt64) :
    RewardReceiptBound L d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
  by_cases owner : dbOwner c rc = L.progId
  · have data := donation_owned_data inv increase owner
    simp only [RewardReceiptBound, dbPubkey, dbWord, data, increase.owners]
  · constructor
    · intro bound
      exact False.elim (owner ((increase.owners rc).symm.trans bound.1))
    · intro bound
      exact False.elim (owner bound.1)

/-- External vault donations preserve exact tracking and all epoch/config bindings. -/
theorem completeRewardDb_donation_preserves_inv {authPda : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv authPda L c) (increase : RewardDbDonation L c d) :
    CompleteRewardDbInv authPda L d := by
  have cfgData := donation_owned_data inv.accounting increase inv.accounting.binding.cfgOwner
  have activeData : ∀ ep, L.activeEpoch? = some ep → dbData d ep = dbData c ep := by
    intro ep active
    exact donation_owned_data inv.accounting increase (inv.accounting.binding.activeOwner ep active)
  have settledData : ∀ p ∈ L.settledEpochs, dbData d p.1 = dbData c p.1 := by
    intro p member
    exact donation_owned_data inv.accounting increase (inv.accounting.binding.settledOwner p member)
  refine ⟨increase.preserves_inv inv.accounting, ?_, ?_, ?_⟩
  · constructor
    · intro ep active rc
      have word : dbWord d ep EpochOff.epochId = dbWord c ep EpochOff.epochId := by
        simp only [dbWord, activeData ep active]
      rw [word, RewardReceiptBound.donation_iff inv.accounting increase]
      exact inv.receipts.active ep active rc
    · intro ep active rc epId bound
      exact inv.receipts.activeComplete ep active rc epId
        ((RewardReceiptBound.donation_iff inv.accounting increase rc ep epId).mp bound)
    · exact inv.receipts.inactive
    · intro p member
      refine ⟨(inv.receipts.settled p member).1, ?_⟩
      intro rc
      have word : dbWord d p.1 EpochOff.epochId = dbWord c p.1 EpochOff.epochId := by
        simp only [dbWord, settledData p member]
      rw [word, RewardReceiptBound.donation_iff inv.accounting increase]
      exact (inv.receipts.settled p member).2 rc
    · intro p member rc epId bound
      exact inv.receipts.settledComplete p member rc epId
        ((RewardReceiptBound.donation_iff inv.accounting increase rc p.1 epId).mp bound)
    · intro ep inactive untracked rc epId bound
      exact inv.receipts.untracked ep inactive untracked rc epId
        ((RewardReceiptBound.donation_iff inv.accounting increase rc ep epId).mp bound)
  · constructor
    · simpa only [dbWord, cfgData] using inv.epochs.cfgMagic
    · intro ep active
      simpa only [dbWord, dbByte, dbPubkey, activeData ep active, cfgData, increase.owners]
        using inv.epochs.active ep active
    · intro p member
      simpa only [dbWord, dbByte, dbPubkey, settledData p member, increase.owners]
        using inv.epochs.settled p member
    · exact inv.epochs.settledDistinct

  · exact inv.custody.donation inv.accounting increase

/-- The quote authority cannot authorize an outer SPL transfer. -/
theorem CompleteRewardDbInv.quote_authority_not_signer {authPda : Pubkey}
    {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (inv : CompleteRewardDbInv authPda L c) (unsigned : authPda ∉ tx.signers) :
    dbPubkey c L.quoteVaultKey 32 ∉ tx.signers := by
  rw [inv.custody.quoteAuthority]
  exact unsigned

/-- The target authority cannot authorize an outer SPL transfer. -/
theorem CompleteRewardDbInv.target_authority_not_signer {authPda : Pubkey}
    {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (inv : CompleteRewardDbInv authPda L c) (unsigned : authPda ∉ tx.signers) :
    dbPubkey c L.targetEscrowKey 32 ∉ tx.signers := by
  rw [inv.custody.targetAuthority]
  exact unsigned

open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardClaimTail

/-- A current complete invariant supplies claim arithmetic to the real compiled dispatcher. -/
theorem CompleteRewardDbInv.claimQuote_liveness {authPda : Pubkey}
    {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {ep rc bd au dt qm tp : AccountView}
    {before after : List (AccountView × List AccountView)} {pre rest : List AccountView}
    (inv : CompleteRewardDbInv authPda L c) (reads : RewardDbReadback L c view (tx.serialize L c))
    (cfgMeta : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view)
      ep rc bd au dt qm tp before after pre rest) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      tx.Succeeds L c (commitTx c tx.metas tx.signers post) ∧
      tx.execute L c = commitTx c tx.metas tx.signers post ∧
      ClaimPost (view L.cfgKey) ep rc bd (view L.quoteVaultKey) dt (tx.serialize L c) post := by
  exact rewardDbTrace_claimQuote_liveness inv.accounting reads cfgMeta inputs

end Percolator.Verify.TypedRewardAccountDbComplete

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardAccountDbComplete."
